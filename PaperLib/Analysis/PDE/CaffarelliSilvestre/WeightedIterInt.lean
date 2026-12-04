module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support

import PaperLib.Analysis.PDE.CaffarelliSilvestre.VerticalODE
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Weighted Double Integration and Bessel-Type Power Series

Analytical foundations for the weighted Liouville theorem under standard Lean axioms (`-1 < a < 1`):

1. One-dimensional even weighted double integration `weightedIterInt a f`, continuity,
   distributional integration by parts against `(|t|^a χ')'`, inhomogeneous weighted ODE
   uniqueness/representation, algebraic action on even monomials, and iterated supremum bounds.
2. Positive power-series coefficients `besselSeriesCoeff a k` and entire modified Bessel-type
   series `besselSeries a u = ∑' k, besselSeriesCoeff a k * u ^ k`, with `C^∞` regularity,
   termwise lower bounds, and uniform derivative-ratio bounds for `besselSeries a` and its
   reciprocal on `[0, ∞)`.

## Main definitions

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.weightedIterInt`: one-dimensional even weighted double
  integral `I_a(f)(t) = ∫ s in 0..|t|, s ^ (-a) * ∫ r in 0..s, r ^ a * f r`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.besselSeriesCoeff`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.besselSeries`: positive power-series coefficients
  `c_{a,k} = (∏_{j=1}^k 2j(2j - 1 + a))⁻¹` and entire Bessel-type series `Ψ_a(u) = ∑ c_{a,k} u^k`.

## Main results

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.weightedIterInt_def`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.weightedIterInt_zero`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.weightedIterInt_even`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.continuous_weightedIterInt`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.weightedIterInt_const_mul`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.weightedIterInt_add`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.weightedIterInt_pow_even`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.abs_weightedIterInt_iterate_le`,
  `eq_add_weightedIterInt_of_integral_weightedVerticalDiv`:
  inhomogeneous one-dimensional weighted ODE uniqueness, monomial action, and iterated bounds.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.besselSeriesCoeff_pos`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.contDiff_besselSeries`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.one_le_besselSeries`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.term_le_besselSeries`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.iteratedDeriv_besselSeries_le`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.exists_iteratedDeriv_inv_besselSeries_le`:
  analyticity, positivity, and uniform derivative-ratio bounds for `Ψ_a` and `Ψ_a⁻¹`.

## References

- L. A. Caffarelli, S. Salsa, and L. Silvestre, *Regularity estimates for the solution and the
  free boundary of the obstacle problem for the fractional Laplacian*, Invent. Math. **171**
  (2008), no. 2, 425–461, Lemma 2.7, DOI: `10.1007/s00222-007-0086-6`.
- L. Caffarelli and L. Silvestre, *An extension problem related to the fractional Laplacian*,
  Comm. Partial Differential Equations **32** (2007), no. 7–9, 1245–1260,
  DOI: `10.1080/03605300600987306`.
- E. B. Fabes, C. E. Kenig, and R. P. Serapioni, *The local regularity of solutions of degenerate
  elliptic equations*, Comm. Partial Differential Equations **7** (1982), no. 1, 77–116, §2,
  DOI: `10.1080/03605308208820218`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter MeasureTheory Metric Set
open scoped _root_.ContDiff Topology

/-! ### 1. One-Dimensional Weighted Double Integration -/

section WeightedIterInt

/-- One-dimensional even weighted double integral
`I_a(f)(t) = ∫ s in 0..|t|, s ^ (-a) * ∫ r in 0..s, r ^ a * f r`. -/
@[expose] def weightedIterInt (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..|t|, s ^ (-a) * ∫ r in (0 : ℝ)..s, r ^ a * f r

theorem weightedIterInt_def (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    weightedIterInt a f t = ∫ s in (0 : ℝ)..|t|, s ^ (-a) * ∫ r in (0 : ℝ)..s, r ^ a * f r := rfl

@[simp]
theorem weightedIterInt_zero (a : ℝ) (f : ℝ → ℝ) : weightedIterInt a f 0 = 0 := by
  simp [weightedIterInt_def]

theorem weightedIterInt_even (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    weightedIterInt a f (-t) = weightedIterInt a f t := by
  simp [weightedIterInt_def]

private lemma intervalIntegrable_rpow_mul_continuous {a : ℝ} (ha : -1 < a) {f : ℝ → ℝ}
    (hf : Continuous f) (s : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ r ^ a * f r) volume 0 s := by
  have hr : IntervalIntegrable (fun r : ℝ ↦ r ^ a) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' ha
  exact hr.mul_continuousOn hf.continuousOn

private lemma continuousOn_weightedInnerFlux {a : ℝ} (ha : -1 < a) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ContinuousOn (fun s : ℝ ↦ s ^ (-a) * ∫ r in (0 : ℝ)..s, r ^ a * f r) (Ici 0) := by
  intro s hs
  rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Icc (0 : ℝ) 1))
    have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 ⟨le_rfl, zero_le_one⟩)
    let δ : ℝ := min 1 (ε * (a + 1) / (M + 1))
    have ha1 : 0 < a + 1 := by linarith
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (mul_pos hε ha1) (by linarith))
    refine ⟨δ, hδ_pos, fun u hu hdist ↦ ?_⟩
    have hu0 : 0 ≤ u := mem_Ici.mp hu
    have hu_lt : u < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu0] at hdist; exact hdist
    have hu1 : u ≤ 1 := hu_lt.le.trans (min_le_left _ _)
    rw [Real.dist_eq]
    simp only [intervalIntegral.integral_same, mul_zero, sub_zero, abs_mul]
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · simpa using hε
    · have hint_bound : |∫ r in (0 : ℝ)..u, r ^ a * f r| ≤ M * (u ^ (a + 1) / (a + 1)) := by
        have h1 : ‖∫ r in (0 : ℝ)..u, r ^ a * f r‖ ≤ ∫ r in (0 : ℝ)..u, M * r ^ a := by
          refine intervalIntegral.norm_integral_le_of_norm_le hu0
            (Eventually.of_forall fun r hr ↦ ?_)
            ((intervalIntegral.intervalIntegrable_rpow' ha).const_mul M)
          have hr_nonneg : 0 ≤ r := hr.1.le
          have hr_le : r ≤ 1 := hr.2.trans hu1
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr_nonneg a), mul_comm]
          exact mul_le_mul_of_nonneg_right (hM r ⟨hr_nonneg, hr_le⟩)
            (Real.rpow_nonneg hr_nonneg a)
        rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl ha)] at h1
        simpa [Real.zero_rpow ha1.ne'] using h1
      have habs : |u ^ (-a)| = u ^ (-a) := abs_of_nonneg (Real.rpow_nonneg hu0 (-a))
      rw [habs]
      have hmul : u ^ (-a) * |∫ r in (0 : ℝ)..u, r ^ a * f r| ≤
          u ^ (-a) * (M * (u ^ (a + 1) / (a + 1))) :=
        mul_le_mul_of_nonneg_left hint_bound (Real.rpow_nonneg hu0 (-a))
      have hpow : u ^ (-a) * u ^ (a + 1) = u := by
        rw [← Real.rpow_add hu_pos]; simp
      have hsimpl : u ^ (-a) * (M * (u ^ (a + 1) / (a + 1))) = M * u / (a + 1) := by
        calc u ^ (-a) * (M * (u ^ (a + 1) / (a + 1)))
            = M * (u ^ (-a) * u ^ (a + 1)) / (a + 1) := by ring
          _ = M * u / (a + 1) := by rw [hpow]
      rw [hsimpl] at hmul
      have hu_lt2 : u < ε * (a + 1) / (M + 1) := hu_lt.trans_le (min_le_right _ _)
      have hstep : M * u / (a + 1) < (M + 1) * (ε * (a + 1) / (M + 1)) / (a + 1) := by
        gcongr
        nlinarith
      have heq : (M + 1) * (ε * (a + 1) / (M + 1)) / (a + 1) = ε := by
        field_simp [ha1.ne', (show (M + 1 : ℝ) ≠ 0 by linarith)]
      linarith
  · have h1 : ContinuousAt (fun u : ℝ ↦ u ^ (-a)) s :=
      Real.continuousAt_rpow_const s (-a) (Or.inl hs_pos.ne')
    have h2 : ContinuousAt (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, r ^ a * f r) s := by
      have hcont : ContinuousOn (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, r ^ a * f r) (Icc 0 (s + 1)) := by
        simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ s + 1)] using
          intervalIntegral.continuousOn_primitive_interval'
            (intervalIntegrable_rpow_mul_continuous ha hf (s + 1))
            (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
      exact hcont.continuousAt (Icc_mem_nhds hs_pos (by linarith))
    exact (h1.mul h2).continuousWithinAt

/-- For `-1 < a` and continuous `f : ℝ → ℝ`, `weightedIterInt a f` is continuous on `ℝ`. -/
theorem continuous_weightedIterInt {a : ℝ} (ha : -1 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (weightedIterInt a f) := by
  let G : ℝ → ℝ := fun s ↦ s ^ (-a) * ∫ r in (0 : ℝ)..s, r ^ a * f r
  have hG : ContinuousOn G (Ici 0) := continuousOn_weightedInnerFlux ha hf
  have hprim : ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, G s) (Ici 0) := by
    intro u hu
    have hu0 : 0 ≤ u := mem_Ici.mp hu
    have hIcc : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, G s) (Icc 0 (u + 1)) := by
      have hsubI : Icc (0 : ℝ) (u + 1) ⊆ Ici 0 := fun x hx ↦ hx.1
      simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ u + 1)] using
        intervalIntegral.continuousOn_primitive_interval'
          ((hG.mono hsubI).intervalIntegrable_of_Icc (by linarith))
          (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
    have hsub : Icc 0 (u + 1) ∈ 𝓝[Ici 0] u :=
      mem_nhdsWithin.mpr ⟨Iio (u + 1), isOpen_Iio, lt_add_one u, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
    exact hIcc.continuousWithinAt ⟨hu0, by linarith⟩ |>.mono_of_mem_nhdsWithin hsub
  exact hprim.comp_continuous continuous_abs fun t ↦ abs_nonneg t

private lemma hasDerivAt_weightedIterInt_pos {a : ℝ} (ha : -1 < a) {f : ℝ → ℝ}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (weightedIterInt a f) (t ^ (-a) * ∫ r in (0 : ℝ)..t, r ^ a * f r) t := by
  let G : ℝ → ℝ := fun s ↦ s ^ (-a) * ∫ r in (0 : ℝ)..s, r ^ a * f r
  have hG : ContinuousOn G (Ici 0) := continuousOn_weightedInnerFlux ha hf
  have hG_at : ContinuousAt G t := hG.continuousAt (Ici_mem_nhds ht)
  have hsubI : Icc (0 : ℝ) t ⊆ Ici 0 := fun x hx ↦ hx.1
  have hd : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, G s) (G t) t := by
    refine intervalIntegral.integral_hasDerivAt_right
      ((hG.mono hsubI).intervalIntegrable_of_Icc ht.le)
      ((hG.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht) hG_at
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  simp [weightedIterInt_def, G, abs_of_pos hu]

private lemma hasDerivAt_weightedIterInt_neg {a : ℝ} (ha : -1 < a) {f : ℝ → ℝ}
    (hf : Continuous f) {t : ℝ} (ht : t < 0) :
    HasDerivAt (weightedIterInt a f)
      (-((-t) ^ (-a) * ∫ r in (0 : ℝ)..(-t), r ^ a * f r)) t := by
  have hd := (hasDerivAt_weightedIterInt_pos ha hf (neg_pos.mpr ht)).comp t (hasDerivAt_neg t)
  have heq : (weightedIterInt a f ∘ Neg.neg) = weightedIterInt a f :=
    funext fun s ↦ weightedIterInt_even a f s
  rw [heq] at hd
  simpa [mul_neg_one] using hd

private lemma integral_weightedIterInt_mul_weightedVerticalDiv {a : ℝ} (ha : -1 < a)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_even : ∀ t, f (-t) = f t)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_c : HasCompactSupport χ) (hdχ0 : deriv χ 0 = 0) :
    ∫ t, weightedIterInt a f t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t =
      ∫ t, f t * (|t| ^ a * χ t) := by
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport χ ⊆ Ioo (-R) R := by
    obtain ⟨R₀, hR₀⟩ := hχ_c.isBounded.subset_ball (0 : ℝ)
    refine ⟨max R₀ 1, by positivity, fun t ht ↦ ?_⟩
    have hb : |t| < max R₀ 1 := by
      have h := hR₀ ht; rw [mem_ball_zero_iff, Real.norm_eq_abs] at h
      exact h.trans_le (le_max_left _ _)
    exact abs_lt.mp hb
  let F : ℝ → ℝ := weightedIterInt a f
  let H : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, r ^ a * f r
  let W : ℝ → ℝ := fun s ↦ |s| ^ a * deriv χ s
  have hF_cont : Continuous F := continuous_weightedIterInt ha hf_cont
  have hdχ_cd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ_cd).2
  have hχR : χ R = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl R (hR_sub h).2
  have hχnR : χ (-R) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl (-R) (hR_sub h).1
  have hdχ_supp : tsupport (deriv χ) ⊆ Ioo (-R) R :=
    (tsupport_deriv_subset (f := χ)).trans hR_sub
  have hdχR : deriv χ R = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl R (hdχ_supp h).2
  have hdχnR : deriv χ (-R) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl (-R) (hdχ_supp h).1
  have hW_R : W R = 0 := by simp [W, hdχR]
  have hW_nR : W (-R) = 0 := by simp [W, hdχnR]
  -- Split integrals on `(-R, R)` via `ε → 0+`
  have hL_int : Integrable (fun t : ℝ ↦ F t * deriv W t) volume := by
    have hW_int : Integrable (deriv W) volume :=
      (integral_weightedVerticalDiv_1d_zero ha hχ_cd hχ_c hdχ0).1
    have hsupp : tsupport (deriv W) ⊆ Icc (-R) R := by
      refine (tsupport_deriv_subset (f := W)).trans ?_
      exact (closure_mono fun s hs ↦ by
        by_contra hnot
        exact hs (by simp [W, image_eq_zero_of_notMem_tsupport (f := deriv χ) fun hm ↦
          hnot ⟨(hdχ_supp hm).1.le, (hdχ_supp hm).2.le⟩])).trans isClosed_Icc.closure_eq.subset
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hF_cont.continuousOn (s := Icc (-R) R))
    refine (hW_int.norm.const_mul (max M 0)).mono'
      (hF_cont.aestronglyMeasurable.mul hW_int.aestronglyMeasurable) ?_
    filter_upwards with t
    by_cases ht : t ∈ Icc (-R) R
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left _ _)) (norm_nonneg _)
    · have h0 : deriv W t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hsupp hm)
      simp [h0]
  have hR_int : Integrable (fun t : ℝ ↦ f t * (|t| ^ a * χ t)) volume := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume (-R) R := by
      have ha1 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume (-R) 0 := by
        have h : IntervalIntegrable (fun t : ℝ ↦ (-t) ^ a) volume (-R) 0 := by
          simpa using
            ((intervalIntegral.intervalIntegrable_rpow' ha (a := 0) (b := R)).comp_sub_left 0).symm
        refine h.congr fun t ht ↦ ?_
        rw [uIoc_of_le (by linarith)] at ht
        simp [abs_of_nonpos ht.2]
      have ha2 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume 0 R :=
        (intervalIntegral.intervalIntegrable_rpow' ha).congr fun t ht ↦ by
          rw [uIoc_of_le hR_pos.le] at ht
          simp [abs_of_pos ht.1]
      exact ha1.trans ha2
    have h2 : IntervalIntegrable (fun t : ℝ ↦ f t * χ t * |t| ^ a) volume (-R) R :=
      (h1.mul_continuousOn (hf_cont.mul hχ_cd.continuous).continuousOn).congr fun t _ ↦ by
        simp only [Pi.mul_apply]; ring
    have h3 : IntegrableOn (fun t : ℝ ↦ f t * (|t| ^ a * χ t)) (Ioc (-R) R) volume := by
      have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -R ≤ R)).mp h2
      exact this.congr_fun (fun t _ ↦ by ring) measurableSet_Ioc
    refine (integrableOn_univ.mp ?_)
    rw [← Set.union_compl_self (Ioc (-R) R)]
    refine h3.union (integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc.compl)
    have hχ0 : χ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      ht ⟨(hR_sub hm).1, (hR_sub hm).2.le⟩
    simp [hχ0]
  -- Evaluate both sides as limits over `[ε, R]` and `[-R, -ε]` as `ε → 0+`
  have hpos_ibp : ∀ ε : ℝ, 0 < ε → ε < R →
      ∫ t in ε..R, F t * deriv W t =
        -(F ε * W ε) + H ε * χ ε + ∫ t in ε..R, f t * (|t| ^ a * χ t) := by
    intro ε hε hεR
    have hW_diff : ∀ t ∈ uIcc ε R, HasDerivAt W (deriv W t) t := fun t ht ↦ by
      rw [uIcc_of_le hεR.le] at ht
      exact (differentiableAt_weightedFlux_1d hχ_cd (lt_of_lt_of_le hε ht.1).ne').hasDerivAt
    have hF_diff : ∀ t ∈ uIcc ε R, HasDerivAt F (t ^ (-a) * H t) t := fun t ht ↦ by
      rw [uIcc_of_le hεR.le] at ht
      exact hasDerivAt_weightedIterInt_pos ha hf_cont (lt_of_lt_of_le hε ht.1)
    have hW'_cont : ContinuousOn (deriv W) (Icc ε R) := by
      have hEq : Set.EqOn (deriv W)
          (fun t ↦ a * t ^ (a - 1) * deriv χ t + t ^ a * deriv (deriv χ) t) (Icc ε R) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
        have h1 : HasDerivAt (fun s : ℝ ↦ |s| ^ a) (a * t ^ (a - 1)) t :=
          (Real.hasDerivAt_rpow_const (p := a) (Or.inl ht_pos.ne')).congr_of_eventuallyEq
            (by filter_upwards [Ioi_mem_nhds ht_pos] with s hs; rw [abs_of_pos hs])
        have h2 : HasDerivAt (deriv χ) (deriv (deriv χ) t) t :=
          (hdχ_cd.differentiable (by simp) t).hasDerivAt
        have h3 := h1.fun_mul h2
        simpa [W, abs_of_pos ht_pos] using h3.deriv
      refine ContinuousOn.congr ?_ hEq
      have hp1 : ContinuousOn (fun t : ℝ ↦ t ^ (a - 1)) (Icc ε R) := fun t ht ↦
        (Real.continuousAt_rpow_const t (a - 1)
          (Or.inl (lt_of_lt_of_le hε ht.1).ne')).continuousWithinAt
      have hp2 : ContinuousOn (fun t : ℝ ↦ t ^ a) (Icc ε R) := fun t ht ↦
        (Real.continuousAt_rpow_const t a (Or.inl (lt_of_lt_of_le hε ht.1).ne')).continuousWithinAt
      exact ((continuousOn_const.mul hp1).mul hdχ_cd.continuous.continuousOn).add
        (hp2.mul (hdχ_cd.continuous_deriv (by simp)).continuousOn)
    have hF'_cont : ContinuousOn (fun t ↦ t ^ (-a) * H t) (Icc ε R) :=
      (continuousOn_weightedInnerFlux ha hf_cont).mono fun t ht ↦ (lt_of_lt_of_le hε ht.1).le
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF_diff hW_diff
      (hF'_cont.intervalIntegrable_of_Icc hεR.le) (hW'_cont.intervalIntegrable_of_Icc hεR.le)
    have hsimp : ∫ t in ε..R, (t ^ (-a) * H t) * W t = ∫ t in ε..R, H t * deriv χ t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hεR.le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
      dsimp only [W]
      rw [abs_of_pos ht_pos]
      calc t ^ (-a) * H t * (t ^ a * deriv χ t)
          = (t ^ (-a) * t ^ a) * (H t * deriv χ t) := by ring
        _ = H t * deriv χ t := by rw [← Real.rpow_add ht_pos]; simp
    have hH_diff : ∀ t ∈ uIcc ε R, HasDerivAt H (t ^ a * f t) t := fun t ht ↦ by
      rw [uIcc_of_le hεR.le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
      have hrp : ContinuousOn (fun r : ℝ ↦ r ^ a) (Ioi 0) := fun r hr ↦
        (Real.continuousAt_rpow_const r a (Or.inl (mem_Ioi.mp hr).ne')).continuousWithinAt
      have hcon : ContinuousOn (fun r : ℝ ↦ r ^ a * f r) (Ioi 0) := hrp.mul hf_cont.continuousOn
      exact intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_rpow_mul_continuous ha hf_cont t)
        (hcon.stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
        (hcon.continuousAt (Ioi_mem_nhds ht_pos))
    have hχ_diff : ∀ t ∈ uIcc ε R, HasDerivAt χ (deriv χ t) t := fun t _ ↦
      (hχ_cd.differentiable (by simp) t).hasDerivAt
    have hH'_cont : ContinuousOn (fun t ↦ t ^ a * f t) (Icc ε R) := by
      refine ContinuousOn.mul (fun t ht ↦ ?_) hf_cont.continuousOn
      exact (Real.continuousAt_rpow_const t a
        (Or.inl (lt_of_lt_of_le hε ht.1).ne')).continuousWithinAt
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hH_diff hχ_diff
      (hH'_cont.intervalIntegrable_of_Icc hεR.le)
      (hdχ_cd.continuous.continuousOn.intervalIntegrable_of_Icc hεR.le)
    have hRhs : ∫ t in ε..R, (t ^ a * f t) * χ t = ∫ t in ε..R, f t * (|t| ^ a * χ t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hεR.le] at ht
      rw [abs_of_pos (lt_of_lt_of_le hε ht.1)]; ring
    rw [hibp1, hW_R, mul_zero, zero_sub, hsimp, hibp2, hχR, mul_zero, zero_sub, hRhs]
    ring
  have hneg_ibp : ∀ ε : ℝ, 0 < ε → ε < R →
      ∫ t in (-R)..(-ε), F t * deriv W t =
        F (-ε) * W (-ε) + H ε * χ (-ε) + ∫ t in (-R)..(-ε), f t * (|t| ^ a * χ t) := by
    intro ε hε hεR
    have hW_diff : ∀ t ∈ uIcc (-R) (-ε), HasDerivAt W (deriv W t) t := fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      exact (differentiableAt_weightedFlux_1d hχ_cd
        (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε)).ne).hasDerivAt
    have hF_diff : ∀ t ∈ uIcc (-R) (-ε), HasDerivAt F (-((-t) ^ (-a) * H (-t))) t := fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      exact hasDerivAt_weightedIterInt_neg ha hf_cont (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε))
    have hW'_cont : ContinuousOn (deriv W) (Icc (-R) (-ε)) := by
      have hEq : Set.EqOn (deriv W)
          (fun t ↦ -(a * (-t) ^ (a - 1)) * deriv χ t + (-t) ^ a * deriv (deriv χ) t)
          (Icc (-R) (-ε)) := by
        intro t ht
        have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε)
        have ht_pos : 0 < -t := neg_pos.mpr ht_neg
        have h1 : HasDerivAt (fun s : ℝ ↦ |s| ^ a) (-(a * (-t) ^ (a - 1))) t := by
          have hc := (Real.hasDerivAt_rpow_const (p := a) (Or.inl ht_pos.ne')).comp t
            (hasDerivAt_neg t)
          simpa [mul_neg_one] using hc.congr_of_eventuallyEq
            (by filter_upwards [Iio_mem_nhds ht_neg] with s hs; simp [abs_of_neg hs])
        have h2 : HasDerivAt (deriv χ) (deriv (deriv χ) t) t :=
          (hdχ_cd.differentiable (by simp) t).hasDerivAt
        have h3 := h1.fun_mul h2
        simpa [W, abs_of_neg ht_neg] using h3.deriv
      refine ContinuousOn.congr ?_ hEq
      have hp1 : ContinuousOn (fun t : ℝ ↦ (-t) ^ (a - 1)) (Icc (-R) (-ε)) := fun t ht ↦
        ((Real.continuousAt_rpow_const (-t) (a - 1)
          (Or.inl (neg_pos.mpr (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε))).ne')).comp
          continuous_neg.continuousAt).continuousWithinAt
      have hp2 : ContinuousOn (fun t : ℝ ↦ (-t) ^ a) (Icc (-R) (-ε)) := fun t ht ↦
        ((Real.continuousAt_rpow_const (-t) a
          (Or.inl (neg_pos.mpr (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε))).ne')).comp
          continuous_neg.continuousAt).continuousWithinAt
      exact (((continuousOn_const.mul hp1).neg).mul hdχ_cd.continuous.continuousOn).add
        (hp2.mul (hdχ_cd.continuous_deriv (by simp)).continuousOn)
    have hF'_cont : ContinuousOn (fun t ↦ -((-t) ^ (-a) * H (-t))) (Icc (-R) (-ε)) :=
      ((continuousOn_weightedInnerFlux ha hf_cont).comp
        (s := Icc (-R) (-ε)) continuous_neg.continuousOn
        fun t ht ↦ neg_nonneg.mpr (ht.2.trans (neg_nonpos.mpr hε.le))).neg
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF_diff hW_diff
      (hF'_cont.intervalIntegrable_of_Icc (by linarith))
      (hW'_cont.intervalIntegrable_of_Icc (by linarith))
    have hsimp : ∫ t in (-R)..(-ε), (-((-t) ^ (-a) * H (-t))) * W t =
        ∫ t in (-R)..(-ε), (-H (-t)) * deriv χ t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith)] at ht
      have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε)
      have ht_pos : 0 < -t := neg_pos.mpr ht_neg
      dsimp only [W]
      rw [abs_of_neg ht_neg]
      calc -((-t) ^ (-a) * H (-t)) * ((-t) ^ a * deriv χ t)
          = -(((-t) ^ (-a) * (-t) ^ a) * (H (-t) * deriv χ t)) := by ring
        _ = (-H (-t)) * deriv χ t := by rw [← Real.rpow_add ht_pos]; simp
    have hH_diff : ∀ t ∈ uIcc (-R) (-ε), HasDerivAt (fun s ↦ -H (-s)) ((-t) ^ a * f (-t)) t := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have ht_pos : 0 < -t := neg_pos.mpr (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε))
      have hrp : ContinuousOn (fun r : ℝ ↦ r ^ a) (Ioi 0) := fun r hr ↦
        (Real.continuousAt_rpow_const r a (Or.inl (mem_Ioi.mp hr).ne')).continuousWithinAt
      have hcon : ContinuousOn (fun r : ℝ ↦ r ^ a * f r) (Ioi 0) := hrp.mul hf_cont.continuousOn
      have hd1 := intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_rpow_mul_continuous ha hf_cont (-t))
        (hcon.stronglyMeasurableAtFilter isOpen_Ioi (-t) ht_pos)
        (hcon.continuousAt (Ioi_mem_nhds ht_pos))
      have hd2 := (hd1.comp t (hasDerivAt_neg t)).fun_neg
      simpa [H, mul_neg_one, Function.comp_def] using hd2
    have hχ_diff : ∀ t ∈ uIcc (-R) (-ε), HasDerivAt χ (deriv χ t) t := fun t _ ↦
      (hχ_cd.differentiable (by simp) t).hasDerivAt
    have hH'_cont : ContinuousOn (fun t ↦ (-t) ^ a * f (-t)) (Icc (-R) (-ε)) := by
      refine ContinuousOn.mul (fun t ht ↦ ?_) (hf_cont.comp continuous_neg).continuousOn
      exact ((Real.continuousAt_rpow_const (-t) a
        (Or.inl (neg_pos.mpr (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε))).ne')).comp
        continuous_neg.continuousAt).continuousWithinAt
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hH_diff hχ_diff
      (hH'_cont.intervalIntegrable_of_Icc (by linarith))
      (hdχ_cd.continuous.continuousOn.intervalIntegrable_of_Icc (by linarith))
    have hRhs : ∫ t in (-R)..(-ε), ((-t) ^ a * f (-t)) * χ t =
        ∫ t in (-R)..(-ε), f t * (|t| ^ a * χ t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith)] at ht
      rw [abs_of_neg (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε)), hf_even t]; ring
    rw [hibp1, hW_nR, mul_zero, sub_zero, hsimp, hibp2, hχnR, mul_zero, sub_zero, neg_neg, hRhs]
    ring
  -- Pass to the limit `ε → 0+`
  have hneg0 : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 (0 : ℝ)) (𝓝 (-0 : ℝ)) := continuous_neg.tendsto 0
    rw [neg_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hLim_L : Tendsto (fun ε : ℝ ↦ (∫ t in (-R)..(-ε), F t * deriv W t) +
      ∫ t in ε..R, F t * deriv W t) (𝓝[>] 0) (𝓝 (∫ t, F t * deriv W t)) := by
    have h_eq_I : ∫ t, F t * deriv W t =
        (∫ t in (-R)..0, F t * deriv W t) + ∫ t in (0 : ℝ)..R, F t * deriv W t := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hL_int.intervalIntegrable) (hL_int.intervalIntegrable),
        intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      have hsupp : tsupport (deriv W) ⊆ Ioo (-R) R := by
        refine (tsupport_deriv_subset (f := W)).trans ?_
        have hsub : tsupport W ⊆ tsupport (deriv χ) := by
          refine closure_mono fun s hs ↦ ?_
          intro h0; exact hs (by simp [W, h0])
        exact hsub.trans hdχ_supp
      have h0 : deriv W t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        ht ⟨(hsupp hm).1, (hsupp hm).2.le⟩
      simp [h0]
    rw [h_eq_I]
    have h1 : Tendsto (fun ε : ℝ ↦ ∫ t in (-R)..(-ε), F t * deriv W t) (𝓝[>] 0)
        (𝓝 (∫ t in (-R)..0, F t * deriv W t)) :=
      ((intervalIntegral.continuous_primitive (fun a b ↦ hL_int.intervalIntegrable) (-R)).tendsto
        0).comp hneg0
    have h2 : Tendsto (fun ε : ℝ ↦ ∫ t in ε..R, F t * deriv W t) (𝓝[>] 0)
        (𝓝 (∫ t in (0 : ℝ)..R, F t * deriv W t)) := by
      have hc := (intervalIntegral.continuous_primitive (fun a b ↦ hL_int.intervalIntegrable) R)
      have heq : (fun ε : ℝ ↦ ∫ t in ε..R, F t * deriv W t) =
          fun ε ↦ -(∫ t in R..ε, F t * deriv W t) :=
        funext fun ε ↦ intervalIntegral.integral_symm R ε
      rw [heq, intervalIntegral.integral_symm R 0]
      exact (hc.neg.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h1.add h2
  have hLim_R : Tendsto (fun ε : ℝ ↦ (∫ t in (-R)..(-ε), f t * (|t| ^ a * χ t)) +
      ∫ t in ε..R, f t * (|t| ^ a * χ t)) (𝓝[>] 0) (𝓝 (∫ t, f t * (|t| ^ a * χ t))) := by
    have h_eq_I : ∫ t, f t * (|t| ^ a * χ t) =
        (∫ t in (-R)..0, f t * (|t| ^ a * χ t)) + ∫ t in (0 : ℝ)..R, f t * (|t| ^ a * χ t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hR_int.intervalIntegrable) (hR_int.intervalIntegrable),
        intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      have h0 : χ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        ht ⟨(hR_sub hm).1, (hR_sub hm).2.le⟩
      simp [h0]
    rw [h_eq_I]
    have h1 : Tendsto (fun ε : ℝ ↦ ∫ t in (-R)..(-ε), f t * (|t| ^ a * χ t)) (𝓝[>] 0)
        (𝓝 (∫ t in (-R)..0, f t * (|t| ^ a * χ t))) :=
      ((intervalIntegral.continuous_primitive (fun a b ↦ hR_int.intervalIntegrable) (-R)).tendsto
        0).comp hneg0
    have h2 : Tendsto (fun ε : ℝ ↦ ∫ t in ε..R, f t * (|t| ^ a * χ t)) (𝓝[>] 0)
        (𝓝 (∫ t in (0 : ℝ)..R, f t * (|t| ^ a * χ t))) := by
      have hc := (intervalIntegral.continuous_primitive (fun a b ↦ hR_int.intervalIntegrable) R)
      have heq : (fun ε : ℝ ↦ ∫ t in ε..R, f t * (|t| ^ a * χ t)) =
          fun ε ↦ -(∫ t in R..ε, f t * (|t| ^ a * χ t)) :=
        funext fun ε ↦ intervalIntegral.integral_symm R ε
      rw [heq, intervalIntegral.integral_symm R 0]
      exact (hc.neg.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h1.add h2
  have hW_lim : Tendsto W (𝓝 0) (𝓝 0) := by
    have hslope : Tendsto (fun t : ℝ ↦ deriv χ t / t) (𝓝[≠] 0) (𝓝 (deriv (deriv χ) 0)) := by
      have hd := (hdχ_cd.differentiable (by simp) 0).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      simpa [hdχ0, div_eq_inv_mul] using hd
    have hbdd : ∃ C > 0, ∀ᶠ t in 𝓝 (0 : ℝ), |deriv χ t| ≤ C * |t| := by
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
        (hslope.eventually (Metric.ball_mem_nhds _ zero_lt_one))
      refine ⟨|deriv (deriv χ) 0| + 1, by positivity, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
      rcases eq_or_ne t 0 with rfl | hne
      · simp [hdχ0]
      · have h1 : dist (deriv χ t / t) (deriv (deriv χ) 0) < 1 := hsub ⟨ht, hne⟩
        rw [Real.dist_eq] at h1
        have h2 : |deriv χ t / t| ≤ |deriv (deriv χ) 0| + 1 := by
          have := abs_sub_abs_le_abs_sub (deriv χ t / t) (deriv (deriv χ) 0)
          linarith
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)] at h2
        exact h2
    obtain ⟨C, hC, hEv⟩ := hbdd
    have ha1 : 0 < a + 1 := by linarith
    have hlim0 : Tendsto (fun t : ℝ ↦ C * |t| ^ (a + 1)) (𝓝 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const ha1.le).comp continuous_abs |>.tendsto 0).const_mul C
      simpa [Real.zero_rpow ha1.ne'] using h
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [hEv] with t ht
    rw [Real.norm_eq_abs]
    dsimp only [W]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) a)]
    rcases eq_or_ne t 0 with rfl | hne
    · simp [hdχ0, Real.zero_rpow ha1.ne']
    · calc |t| ^ a * |deriv χ t| ≤ |t| ^ a * (C * |t|) :=
            mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (abs_nonneg t) a)
        _ = C * (|t| ^ a * |t| ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = C * |t| ^ (a + 1) := by rw [← Real.rpow_add (abs_pos.mpr hne)]
  have hH_lim : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousOn H (Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval'
          (intervalIntegrable_rpow_mul_continuous ha hf_cont 1)
          (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    have h0 := hcont.continuousWithinAt ⟨le_rfl, zero_le_one⟩
    have hsub : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun x hx ↦ ⟨hx.2.le, hx.1.le⟩⟩
    simpa [H] using h0.tendsto.mono_left (nhdsWithin_le_iff.mpr hsub)
  have hbdry_lim : Tendsto (fun ε : ℝ ↦
      F (-ε) * W (-ε) - F ε * W ε + H ε * χ (-ε) + H ε * χ ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ F (-ε) * W (-ε)) (𝓝[>] 0) (𝓝 (F 0 * 0)) :=
      ((hF_cont.tendsto 0).comp hneg0).mul (hW_lim.comp hneg0)
    have h2 : Tendsto (fun ε : ℝ ↦ F ε * W ε) (𝓝[>] 0) (𝓝 (F 0 * 0)) :=
      (hF_cont.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul (hW_lim.mono_left nhdsWithin_le_nhds)
    have h3 : Tendsto (fun ε : ℝ ↦ H ε * χ (-ε)) (𝓝[>] 0) (𝓝 (0 * χ 0)) :=
      hH_lim.mul ((hχ_cd.continuous.tendsto 0).comp hneg0)
    have h4 : Tendsto (fun ε : ℝ ↦ H ε * χ ε) (𝓝[>] 0) (𝓝 (0 * χ 0)) :=
      hH_lim.mul (hχ_cd.continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    simpa using ((h1.sub h2).add h3).add h4
  have hLim_L' : Tendsto (fun ε : ℝ ↦ (∫ t in (-R)..(-ε), F t * deriv W t) +
      ∫ t in ε..R, F t * deriv W t) (𝓝[>] 0) (𝓝 (∫ t, f t * (|t| ^ a * χ t))) := by
    have hsum : Tendsto (fun ε : ℝ ↦
        (F (-ε) * W (-ε) - F ε * W ε + H ε * χ (-ε) + H ε * χ ε) +
        ((∫ t in (-R)..(-ε), f t * (|t| ^ a * χ t)) + ∫ t in ε..R, f t * (|t| ^ a * χ t)))
        (𝓝[>] 0) (𝓝 (∫ t, f t * (|t| ^ a * χ t))) := by
      simpa using hbdry_lim.add hLim_R
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR_pos)] with ε hε hεR
    rw [hneg_ibp ε hε hεR, hpos_ibp ε hε hεR]; ring
  exact tendsto_nhds_unique hLim_L hLim_L'

/-- **Inhomogeneous 1D weighted ODE representation** (`-1 < a < 1`): if `f, g : ℝ → ℝ` are
continuous and even and satisfy `∫ g (|t|^a χ')' = ∫ f |t|^a χ` for every smooth compactly
supported `χ` with `χ'(0) = 0`, then `g t = g 0 + weightedIterInt a f t` for all `t ∈ ℝ`. -/
theorem eq_add_weightedIterInt_of_integral_weightedVerticalDiv {a : ℝ} (ha_gt : -1 < a)
    (ha_lt : a < 1) {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_even : ∀ t, f (-t) = f t)
    (hg_cont : Continuous g) (hg_even : ∀ t, g (-t) = g t)
    (hint : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → deriv χ 0 = 0 →
      ∫ t, g t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t =
        ∫ t, f t * (|t| ^ a * χ t)) (t : ℝ) :
    g t = g 0 + weightedIterInt a f t := by
  let h : ℝ → ℝ := fun s ↦ g s - weightedIterInt a f s
  have hh_cont : Continuous h := hg_cont.sub (continuous_weightedIterInt ha_gt hf_cont)
  have hh_even : ∀ s, h (-s) = h s := fun s ↦ by
    dsimp [h]; rw [hg_even s, weightedIterInt_even]
  have hh_int : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → deriv χ 0 = 0 →
      ∫ s, h s * deriv (fun u : ℝ ↦ |u| ^ a * deriv χ u) s = 0 := by
    intro χ hχ_cd hχ_c hdχ0
    let dW : ℝ → ℝ := fun s ↦ deriv (fun u : ℝ ↦ |u| ^ a * deriv χ u) s
    have hdW_int : Integrable dW volume :=
      (integral_weightedVerticalDiv_1d_zero ha_gt hχ_cd hχ_c hdχ0).1
    have hcont_mul_int : ∀ u : ℝ → ℝ, Continuous u → Integrable (fun s ↦ u s * dW s) volume := by
      intro u hu
      obtain ⟨R, hR⟩ := hχ_c.isBounded.subset_closedBall (0 : ℝ)
      have hsupp : tsupport dW ⊆ closedBall 0 R := by
        refine (tsupport_deriv_subset (f := fun u : ℝ ↦ |u| ^ a * deriv χ u)).trans ?_
        have hsub : tsupport (fun u : ℝ ↦ |u| ^ a * deriv χ u) ⊆ tsupport (deriv χ) :=
          closure_mono fun s hs h0 ↦ hs (by simp [h0])
        exact hsub.trans ((tsupport_deriv_subset (f := χ)).trans hR)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) R).exists_bound_of_continuousOn
        (hu.continuousOn (s := closedBall (0 : ℝ) R))
      refine (hdW_int.norm.const_mul (max M 0)).mono'
        (hu.aestronglyMeasurable.mul hdW_int.aestronglyMeasurable) ?_
      filter_upwards with s
      by_cases hs : s ∈ closedBall (0 : ℝ) R
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left _ _)) (norm_nonneg _)
      · have h0 : dW s = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hsupp hm)
        simp [h0]
    have hrew : (fun s ↦ h s * dW s) = fun s ↦ g s * dW s - weightedIterInt a f s * dW s :=
      funext fun s ↦ by dsimp [h]; ring
    rw [hrew, integral_sub (hcont_mul_int g hg_cont)
      (hcont_mul_int (weightedIterInt a f) (continuous_weightedIterInt ha_gt hf_cont)),
      hint χ hχ_cd hχ_c hdχ0,
      integral_weightedIterInt_mul_weightedVerticalDiv ha_gt hf_cont hf_even hχ_cd hχ_c hdχ0,
      sub_self]
  have hconst := eq_const_of_even_of_integral_weightedVerticalDiv_eq_zero ha_lt hh_cont hh_even
    hh_int t
  dsimp [h] at hconst
  rw [weightedIterInt_zero, sub_zero] at hconst
  linarith

end WeightedIterInt

/-! ### 2. Entire Modified Bessel-Type Power Series -/

section BesselSeries

/-- Positive coefficients `c_{a,k} = (∏_{j=0}^{k-1} 2(j+1)(2(j+1) - 1 + a))⁻¹`. -/
@[expose] def besselSeriesCoeff (a : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (2 * ((j : ℝ) + 1)) * (2 * ((j : ℝ) + 1) - 1 + a))⁻¹

/-- Entire modified Bessel-type power series `Ψ_a(u) = ∑' k, besselSeriesCoeff a k * u ^ k`. -/
@[expose] def besselSeries (a : ℝ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, besselSeriesCoeff a k * u ^ k

theorem besselSeriesCoeff_zero (a : ℝ) : besselSeriesCoeff a 0 = 1 := by
  simp [besselSeriesCoeff]

theorem besselSeriesCoeff_succ (a : ℝ) (k : ℕ) :
    besselSeriesCoeff a (k + 1) =
      besselSeriesCoeff a k / ((2 * ((k : ℝ) + 1)) * (2 * ((k : ℝ) + 1) - 1 + a)) := by
  simp only [besselSeriesCoeff, Finset.prod_range_succ, mul_inv, div_eq_mul_inv]

/-- Every coefficient `besselSeriesCoeff a k` is strictly positive for `-1 < a`. -/
theorem besselSeriesCoeff_pos {a : ℝ} (ha : -1 < a) (k : ℕ) : 0 < besselSeriesCoeff a k := by
  induction k with
  | zero => rw [besselSeriesCoeff_zero]; exact zero_lt_one
  | succ k ih =>
    rw [besselSeriesCoeff_succ]
    refine div_pos ih (mul_pos (by positivity) (by linarith))

private lemma besselSeriesCoeff_succ_mul_le {a : ℝ} (ha : -1 < a) (k : ℕ) :
    ((k : ℝ) + 1) * besselSeriesCoeff a (k + 1) ≤ (2 * (1 + a))⁻¹ * besselSeriesCoeff a k := by
  rw [besselSeriesCoeff_succ]
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 2 * ((k : ℝ) + 1) - 1 + a := by linarith
  have h3 : 2 * (1 + a) ≤ 2 * (2 * ((k : ℝ) + 1) - 1 + a) := by linarith
  have heq : ((k : ℝ) + 1) *
      (besselSeriesCoeff a k / (2 * ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1) - 1 + a))) =
      (2 * (2 * ((k : ℝ) + 1) - 1 + a))⁻¹ * besselSeriesCoeff a k := by
    field_simp [h1.ne', h2.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (by linarith) h3) (besselSeriesCoeff_pos ha k).le

private lemma besselSeriesCoeff_descFactorial_le {a : ℝ} (ha : -1 < a) (k j : ℕ) :
    ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) ≤
      (2 * (1 + a))⁻¹ ^ j * besselSeriesCoeff a k := by
  have ha1 : 0 < 1 + a := by linarith
  induction j with
  | zero => simp
  | succ j ih =>
    have hdesc : (k + (j + 1)).descFactorial (j + 1) =
        (k + j + 1) * (k + j).descFactorial j := by
      rw [show k + (j + 1) = (k + j) + 1 by omega, Nat.succ_descFactorial_succ]
    rw [hdesc, Nat.cast_mul, mul_assoc, pow_succ', mul_assoc]
    have hstep := besselSeriesCoeff_succ_mul_le ha (k + j)
    rw [show k + (j + 1) = (k + j) + 1 by omega, Nat.cast_add, Nat.cast_one]
    calc (((k + j : ℕ) : ℝ) + 1) * (((k + j).descFactorial j : ℝ) *
          besselSeriesCoeff a (k + j + 1))
        = ((k + j).descFactorial j : ℝ) *
          ((((k + j : ℕ) : ℝ) + 1) * besselSeriesCoeff a (k + j + 1)) := by ring
      _ ≤ ((k + j).descFactorial j : ℝ) * ((2 * (1 + a))⁻¹ * besselSeriesCoeff a (k + j)) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (2 * (1 + a))⁻¹ * (((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j)) := by
          ring
      _ ≤ (2 * (1 + a))⁻¹ * ((2 * (1 + a))⁻¹ ^ j * besselSeriesCoeff a k) :=
          mul_le_mul_of_nonneg_left ih (by positivity)

private lemma besselSeriesCoeff_le_inv_factorial {a : ℝ} (ha : -1 < a) (k : ℕ) :
    besselSeriesCoeff a k ≤ (2 * (1 + a))⁻¹ ^ k / (k.factorial : ℝ) := by
  have h := besselSeriesCoeff_descFactorial_le ha 0 k
  simp only [zero_add, Nat.descFactorial_self, besselSeriesCoeff_zero, mul_one] at h
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm]
  exact h

private lemma summable_besselSeries_deriv_term {a : ℝ} (ha : -1 < a) (j : ℕ) (R : ℝ) :
    Summable fun k : ℕ ↦
      ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * |R| ^ k := by
  have ha1 : 0 < 1 + a := by linarith
  have hexp : Summable fun k : ℕ ↦
      (2 * (1 + a))⁻¹ ^ j * (((2 * (1 + a))⁻¹ * |R|) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((2 * (1 + a))⁻¹ * |R|)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ by
    have := besselSeriesCoeff_pos ha (k + j); positivity) (fun k ↦ ?_) hexp
  have h1 := besselSeriesCoeff_descFactorial_le ha k j
  have h2 := besselSeriesCoeff_le_inv_factorial ha k
  calc ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * |R| ^ k
      ≤ ((2 * (1 + a))⁻¹ ^ j * besselSeriesCoeff a k) * |R| ^ k :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg R) k)
    _ ≤ ((2 * (1 + a))⁻¹ ^ j * ((2 * (1 + a))⁻¹ ^ k / (k.factorial : ℝ))) * |R| ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by positivity) j))
          (pow_nonneg (abs_nonneg R) k)
    _ = (2 * (1 + a))⁻¹ ^ j * (((2 * (1 + a))⁻¹ * |R|) ^ k / (k.factorial : ℝ)) := by
        rw [mul_pow]; ring

private lemma summable_besselSeries_term {a : ℝ} (ha : -1 < a) (j : ℕ) (u : ℝ) :
    Summable fun k : ℕ ↦
      ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * u ^ k := by
  refine Summable.of_norm ?_
  have heq : (fun k : ℕ ↦ ‖((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * u ^ k‖) =
      fun k : ℕ ↦ ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * |u| ^ k :=
    funext fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (besselSeriesCoeff_pos ha (k + j)).le]
  rw [heq]
  exact summable_besselSeries_deriv_term ha j u

private lemma hasDerivAt_besselSeries_deriv {a : ℝ} (ha : -1 < a) (j : ℕ) (u : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∑' k : ℕ, ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * x ^ k)
      (∑' k : ℕ, ((k + (j + 1)).descFactorial (j + 1) : ℝ) *
        besselSeriesCoeff a (k + (j + 1)) * u ^ k) u := by
  let R : ℝ := |u| + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hu_mem : u ∈ ball (0 : ℝ) R := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]; dsimp [R]; linarith
  let g : ℕ → ℝ → ℝ := fun k x ↦
    ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * x ^ k
  let g' : ℕ → ℝ → ℝ := fun k x ↦
    ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * ((k : ℝ) * x ^ (k - 1))
  let bound : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else ((k + j).descFactorial (j + 1) : ℝ) * besselSeriesCoeff a (k + j) * R ^ (k - 1)
  have hbound_sum : Summable bound := by
    have hshift : Summable fun k : ℕ ↦ bound (k + 1) := by
      have heq : (fun k : ℕ ↦ bound (k + 1)) = fun k : ℕ ↦
          ((k + (j + 1)).descFactorial (j + 1) : ℝ) *
            besselSeriesCoeff a (k + (j + 1)) * |R| ^ k := funext fun k ↦ by
        simp only [bound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, abs_of_pos hR_pos, show k + 1 + j = k + (j + 1) by omega]
      rw [heq]
      exact summable_besselSeries_deriv_term ha (j + 1) R
    exact (summable_nat_add_iff 1).mp hshift
  have hder : HasDerivAt (fun x ↦ ∑' k, g k x) (∑' k, g' k u) u := by
    refine hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_ball
      (convex_ball (0 : ℝ) R).isPreconnected (fun k y _ ↦ ?_) (fun k y hy ↦ ?_)
      (mem_ball_self hR_pos) (summable_besselSeries_term ha j 0) hu_mem
    · exact (hasDerivAt_pow k y).const_mul _
    · rcases k with _ | k
      · simp [g', bound]
      · simp only [g', bound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hyR : |y| ≤ R := by
          rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy; exact hy.le
        have hdesc : (k + 1 + j).descFactorial (j + 1) =
            (k + 1 + j).descFactorial j * (k + 1) := by
          rw [Nat.descFactorial_succ, show k + 1 + j - j = k + 1 by omega, Nat.mul_comm]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (besselSeriesCoeff_pos ha _).le,
          abs_of_nonneg (Nat.cast_nonneg _), hdesc, Nat.cast_mul]
        have heq : ((k + 1 + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + 1 + j) *
            (((k + 1 : ℕ) : ℝ) * |y| ^ k) =
            ((k + 1 + j).descFactorial j : ℝ) * ((k + 1 : ℕ) : ℝ) *
              besselSeriesCoeff a (k + 1 + j) * |y| ^ k := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyR k) (by
          have := besselSeriesCoeff_pos ha (k + 1 + j); positivity)
  have htsum_eq : ∑' k, g' k u = ∑' k : ℕ, ((k + (j + 1)).descFactorial (j + 1) : ℝ) *
      besselSeriesCoeff a (k + (j + 1)) * u ^ k := by
    have hsum_g' : Summable (fun k ↦ g' k u) :=
      Summable.of_norm_bounded hbound_sum fun k ↦ by
        rcases k with _ | k
        · simp [g', bound]
        · simp only [g', bound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          have hdesc : (k + 1 + j).descFactorial (j + 1) =
              (k + 1 + j).descFactorial j * (k + 1) := by
            rw [Nat.descFactorial_succ, show k + 1 + j - j = k + 1 by omega, Nat.mul_comm]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (besselSeriesCoeff_pos ha _).le,
            abs_of_nonneg (Nat.cast_nonneg _), hdesc, Nat.cast_mul]
          have heq : ((k + 1 + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + 1 + j) *
              (((k + 1 : ℕ) : ℝ) * |u| ^ k) =
              ((k + 1 + j).descFactorial j : ℝ) * ((k + 1 : ℕ) : ℝ) *
                besselSeriesCoeff a (k + 1 + j) * |u| ^ k := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg u) (by dsimp [R]; linarith) k)
            (by have := besselSeriesCoeff_pos ha (k + 1 + j); positivity)
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [g', Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; ext k
    have hdesc : (k + (j + 1)).descFactorial (j + 1) =
        (k + 1 + j).descFactorial j * (k + 1) := by
      rw [show k + (j + 1) = k + 1 + j by omega, Nat.descFactorial_succ,
        show k + 1 + j - j = k + 1 by omega, Nat.mul_comm]
    rw [hdesc, Nat.cast_mul, show k + (j + 1) = k + 1 + j by omega]
    ring
  rwa [htsum_eq] at hder

private lemma iteratedDeriv_besselSeries_eq {a : ℝ} (ha : -1 < a) (j : ℕ) :
    iteratedDeriv j (besselSeries a) = fun u : ℝ ↦
      ∑' k : ℕ, ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * u ^ k := by
  induction j with
  | zero =>
    ext u; simp [iteratedDeriv_zero, besselSeries]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    ext u
    exact (hasDerivAt_besselSeries_deriv ha j u).deriv

/-- For `-1 < a`, `besselSeries a` is `C^∞` on `ℝ`. -/
theorem contDiff_besselSeries {a : ℝ} (ha : -1 < a) : ContDiff ℝ ∞ (besselSeries a) := by
  rw [contDiff_infty]
  intro n
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  rw [iteratedDeriv_besselSeries_eq ha m]
  exact fun u ↦ (hasDerivAt_besselSeries_deriv ha m u).differentiableAt

/-- For `-1 < a` and `0 ≤ u`, `1 ≤ besselSeries a u`. -/
theorem one_le_besselSeries {a : ℝ} (ha : -1 < a) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ besselSeries a u := by
  have hsum : Summable fun k : ℕ ↦ besselSeriesCoeff a k * u ^ k := by
    simpa using summable_besselSeries_term ha 0 u
  have hle := hsum.le_tsum 0 fun k _ ↦
    mul_nonneg (besselSeriesCoeff_pos ha k).le (pow_nonneg hu k)
  simpa [besselSeries, besselSeriesCoeff_zero] using hle

/-- Termwise lower bound: for `-1 < a`, `0 ≤ u`, and `K : ℕ`,
`besselSeriesCoeff a K * u ^ K ≤ besselSeries a u`. -/
theorem term_le_besselSeries {a : ℝ} (ha : -1 < a) {u : ℝ} (hu : 0 ≤ u) (K : ℕ) :
    besselSeriesCoeff a K * u ^ K ≤ besselSeries a u := by
  have hsum : Summable fun k : ℕ ↦ besselSeriesCoeff a k * u ^ k := by
    simpa using summable_besselSeries_term ha 0 u
  exact hsum.le_tsum K fun k _ ↦
    mul_nonneg (besselSeriesCoeff_pos ha k).le (pow_nonneg hu k)

/-- Uniform derivative-ratio bound: for `-1 < a` and `0 ≤ u`,
`0 ≤ iteratedDeriv j (besselSeries a) u ≤ (2 * (1 + a))⁻¹ ^ j * besselSeries a u`. -/
theorem iteratedDeriv_besselSeries_le {a : ℝ} (ha : -1 < a) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ iteratedDeriv j (besselSeries a) u ∧
      iteratedDeriv j (besselSeries a) u ≤ (2 * (1 + a))⁻¹ ^ j * besselSeries a u := by
  rw [iteratedDeriv_besselSeries_eq ha j]
  refine ⟨tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (besselSeriesCoeff_pos ha (k + j)).le)
      (pow_nonneg hu k), ?_⟩
  have hsum0 : Summable fun k : ℕ ↦ besselSeriesCoeff a k * u ^ k := by
    simpa using summable_besselSeries_term ha 0 u
  rw [besselSeries, ← tsum_mul_left]
  refine (summable_besselSeries_term ha j u).tsum_le_tsum (fun k ↦ ?_) (hsum0.mul_left _)
  calc ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * u ^ k
      ≤ ((2 * (1 + a))⁻¹ ^ j * besselSeriesCoeff a k) * u ^ k :=
        mul_le_mul_of_nonneg_right (besselSeriesCoeff_descFactorial_le ha k j) (pow_nonneg hu k)
    _ = (2 * (1 + a))⁻¹ ^ j * (besselSeriesCoeff a k * u ^ k) := by ring

/-- Reciprocal derivative bound on `[0, ∞)`: for `-1 < a` and every `j : ℕ`, there exists `B ≥ 0`
such that `|iteratedDerivWithin j (fun u ↦ (besselSeries a u)⁻¹) (Ici 0) u|` is bounded by
`B * (besselSeries a u)⁻¹` for all `u ≥ 0`. -/
theorem exists_iteratedDeriv_inv_besselSeries_le {a : ℝ} (ha : -1 < a) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 ≤ u →
      |iteratedDerivWithin j (fun x ↦ (besselSeries a x)⁻¹) (Ici 0) u| ≤
        B * (besselSeries a u)⁻¹ := by
  have ha1 : 0 < 1 + a := by linarith
  let g : ℝ → ℝ := fun x ↦ (besselSeries a x)⁻¹
  have hΨ_cd : ContDiff ℝ ∞ (besselSeries a) := contDiff_besselSeries ha
  have hg_cd : ContDiffOn ℝ ∞ g (Ici 0) :=
    hΨ_cd.contDiffOn.inv fun x hx ↦ (lt_of_lt_of_le zero_lt_one (one_le_besselSeries ha hx)).ne'
  have hmain : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ n, ∀ u : ℝ, 0 ≤ u →
      |iteratedDerivWithin i g (Ici 0) u| ≤ B * g u := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, zero_le_one, fun i hi u hu ↦ ?_⟩
      obtain rfl := Nat.eq_zero_of_le_zero hi
      have hpos : 0 < g u := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_besselSeries ha hu))
      simp [iteratedDerivWithin_zero, abs_of_pos hpos]
    | succ n ih =>
      obtain ⟨B, hB0, hB⟩ := ih
      let K : ℝ := (2 * (1 + a))⁻¹
      have hK0 : 0 ≤ K := by dsimp [K]; positivity
      let B' : ℝ := max B (∑ i ∈ Finset.range (n + 1),
        ((n + 1).choose i : ℝ) * B * K ^ (n + 1 - i))
      refine ⟨B', le_trans hB0 (le_max_left _ _), fun i hi u hu ↦ ?_⟩
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact (hB i (Nat.lt_succ_iff.mp hlt) u hu).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (inv_nonneg.mpr (le_trans zero_le_one (one_le_besselSeries ha hu))))
      · have hprod : Set.EqOn (g * besselSeries a) (fun _ ↦ (1 : ℝ)) (Ici 0) :=
          fun x hx ↦ inv_mul_cancel₀
            (lt_of_lt_of_le zero_lt_one (one_le_besselSeries ha hx)).ne'
        have hzero : iteratedDerivWithin (n + 1) (g * besselSeries a) (Ici 0) u = 0 := by
          rw [iteratedDerivWithin_congr hprod hu, iteratedDerivWithin_const]
          simp
        have hleib := iteratedDerivWithin_mul (n := n + 1) (s := Ici 0) (x := u) hu
          (uniqueDiffOn_Ici 0)
          ((hg_cd.contDiffWithinAt hu).of_le (by exact_mod_cast le_top))
          ((hΨ_cd.contDiffOn.contDiffWithinAt hu).of_le (by exact_mod_cast le_top))
        rw [hzero, Finset.sum_range_succ] at hleib
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          iteratedDerivWithin_zero] at hleib
        have hΨ_pos : 0 < besselSeries a u :=
          lt_of_lt_of_le zero_lt_one (one_le_besselSeries ha hu)
        have hval : iteratedDerivWithin (n + 1) g (Ici 0) u =
            -(∑ i ∈ Finset.range (n + 1), ((n + 1).choose i : ℝ) *
              iteratedDerivWithin i g (Ici 0) u *
              iteratedDerivWithin (n + 1 - i) (besselSeries a) (Ici 0) u) * g u := by
          have h1 : iteratedDerivWithin (n + 1) g (Ici 0) u * besselSeries a u =
              -(∑ i ∈ Finset.range (n + 1), ((n + 1).choose i : ℝ) *
                iteratedDerivWithin i g (Ici 0) u *
                iteratedDerivWithin (n + 1 - i) (besselSeries a) (Ici 0) u) := by linarith
          calc iteratedDerivWithin (n + 1) g (Ici 0) u
              = (iteratedDerivWithin (n + 1) g (Ici 0) u * besselSeries a u) * g u := by
                dsimp [g]; field_simp [hΨ_pos.ne']
            _ = _ := by rw [h1]
        have hg_pos : 0 < g u := inv_pos.mpr hΨ_pos
        rw [hval, abs_mul, abs_neg, abs_of_pos hg_pos]
        have hsum_le : |∑ i ∈ Finset.range (n + 1), ((n + 1).choose i : ℝ) *
            iteratedDerivWithin i g (Ici 0) u *
            iteratedDerivWithin (n + 1 - i) (besselSeries a) (Ici 0) u| ≤
            ∑ i ∈ Finset.range (n + 1),
              ((n + 1).choose i : ℝ) * B * K ^ (n + 1 - i) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hΨ_eq : iteratedDerivWithin (n + 1 - i) (besselSeries a) (Ici 0) u =
              iteratedDeriv (n + 1 - i) (besselSeries a) u :=
            iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
              (hΨ_cd.contDiffAt.of_le (by simp)) hu
          obtain ⟨hΨ_nn, hΨ_ub⟩ := iteratedDeriv_besselSeries_le ha (n + 1 - i) hu
          rw [hΨ_eq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hΨ_nn]
          calc ((n + 1).choose i : ℝ) * |iteratedDerivWithin i g (Ici 0) u| *
                iteratedDeriv (n + 1 - i) (besselSeries a) u
              ≤ ((n + 1).choose i : ℝ) * (B * g u) *
                (K ^ (n + 1 - i) * besselSeries a u) := by
                gcongr
                exact hB i hi_le u hu
            _ = ((n + 1).choose i : ℝ) * B * K ^ (n + 1 - i) * (g u * besselSeries a u) := by
                ring
            _ = ((n + 1).choose i : ℝ) * B * K ^ (n + 1 - i) := by
                have hgu : g u * besselSeries a u = 1 := hprod hu
                rw [hgu, mul_one]
        exact mul_le_mul_of_nonneg_right (hsum_le.trans (le_max_right _ _)) hg_pos.le
  obtain ⟨B, hB0, hB⟩ := hmain j
  exact ⟨B, hB0, fun u hu ↦ hB j le_rfl u hu⟩

/-- Scalar multiplication commutes with `weightedIterInt`. -/
theorem weightedIterInt_const_mul (a c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    weightedIterInt a (fun s ↦ c * f s) t = c * weightedIterInt a f t := by
  simp only [weightedIterInt_def]
  have h1 : ∀ s : ℝ, ∫ r in (0 : ℝ)..s, r ^ a * (c * f r) = c * ∫ r in (0 : ℝ)..s, r ^ a * f r :=
    fun s ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
  simp_rw [h1]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Additivity of `weightedIterInt` on continuous functions for `-1 < a`. -/
theorem weightedIterInt_add {a : ℝ} (ha : -1 < a) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (t : ℝ) :
    weightedIterInt a (fun s ↦ f s + g s) t = weightedIterInt a f t + weightedIterInt a g t := by
  simp only [weightedIterInt_def]
  have h1 : ∀ s : ℝ, ∫ r in (0 : ℝ)..s, r ^ a * (f r + g r) =
      (∫ r in (0 : ℝ)..s, r ^ a * f r) + ∫ r in (0 : ℝ)..s, r ^ a * g r := fun s ↦ by
    rw [← intervalIntegral.integral_add (intervalIntegrable_rpow_mul_continuous ha hf s)
      (intervalIntegrable_rpow_mul_continuous ha hg s)]
    refine intervalIntegral.integral_congr fun r _ ↦ by ring
  simp_rw [h1, mul_add]
  have hsubI : Icc (0 : ℝ) |t| ⊆ Ici 0 := fun x hx ↦ hx.1
  exact intervalIntegral.integral_add
    (((continuousOn_weightedInnerFlux ha hf).mono hsubI).intervalIntegrable_of_Icc (abs_nonneg t))
    (((continuousOn_weightedInnerFlux ha hg).mono hsubI).intervalIntegrable_of_Icc (abs_nonneg t))

/-- Action of `weightedIterInt a` on even monomials `t ↦ t ^ (2 * k)` for `-1 < a`. -/
theorem weightedIterInt_pow_even {a : ℝ} (ha : -1 < a) (k : ℕ) (t : ℝ) :
    weightedIterInt a (fun s ↦ s ^ (2 * k)) t =
      ((2 * ((k : ℝ) + 1)) * (2 * ((k : ℝ) + 1) - 1 + a))⁻¹ * t ^ (2 * (k + 1)) := by
  have hk1 : (0 : ℝ) < 2 * ((k : ℝ) + 1) - 1 + a := by linarith
  have hk2 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hpow_inner : ∀ s : ℝ, 0 ≤ s →
      ∫ r in (0 : ℝ)..s, r ^ a * r ^ (2 * k) =
        s ^ (a + (2 * k : ℕ) + 1) / (2 * ((k : ℝ) + 1) - 1 + a) := by
    intro s hs
    have heq : ∫ r in (0 : ℝ)..s, r ^ a * r ^ (2 * k) =
        ∫ r in (0 : ℝ)..s, r ^ (a + (2 * k : ℕ)) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs] at hr
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · rcases k with _ | k
        · simp
        · have hne : a + ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by push_cast; linarith
          rw [zero_pow (by omega), mul_zero, Real.zero_rpow hne]
      · rw [← Real.rpow_natCast r (2 * k), ← Real.rpow_add hr_pos]
    rw [heq, integral_rpow (Or.inl (by push_cast; linarith : -1 < a + ((2 * k : ℕ) : ℝ)))]
    have hexp : a + ((2 * k : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) - 1 + a := by push_cast; ring
    rw [Real.zero_rpow (by linarith), sub_zero, hexp]
  rw [weightedIterInt_def]
  have hout : ∫ s in (0 : ℝ)..|t|, s ^ (-a) * ∫ r in (0 : ℝ)..s, r ^ a * r ^ (2 * k) =
      (2 * ((k : ℝ) + 1) - 1 + a)⁻¹ * ∫ s in (0 : ℝ)..|t|, s ^ (2 * k + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (abs_nonneg t)] at hs
    rw [hpow_inner s hs.1]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hne : a + ((2 * k : ℕ) : ℝ) + 1 ≠ 0 := by push_cast; linarith
      rw [Real.zero_rpow hne, zero_div, mul_zero, zero_pow (by omega), mul_zero]
    · have hpow : s ^ (-a) * s ^ (a + ((2 * k : ℕ) : ℝ) + 1) = s ^ (2 * k + 1) := by
        rw [← Real.rpow_add hs_pos]
        have hcast : -a + (a + ((2 * k : ℕ) : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, Real.rpow_natCast]
      calc s ^ (-a) * (s ^ (a + ((2 * k : ℕ) : ℝ) + 1) / (2 * ((k : ℝ) + 1) - 1 + a))
          = (2 * ((k : ℝ) + 1) - 1 + a)⁻¹ * (s ^ (-a) * s ^ (a + ((2 * k : ℕ) : ℝ) + 1)) := by
            ring
        _ = (2 * ((k : ℝ) + 1) - 1 + a)⁻¹ * s ^ (2 * k + 1) := by rw [hpow]
  rw [hout, integral_pow]
  have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
  have hpow_abs : |t| ^ (2 * k + 1 + 1) = t ^ (2 * (k + 1)) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, sq_abs, ← pow_mul]
  rw [zero_pow (by omega), sub_zero, hcast, hpow_abs]
  field_simp [hk1.ne', hk2.ne']

/-- Iterated supremum bound for `weightedIterInt`: if `|f s| ≤ M` for all `|s| ≤ |t|`, then
`|(weightedIterInt a)^[n] f t| ≤ M * besselSeriesCoeff a n * t ^ (2 * n)`. -/
theorem abs_weightedIterInt_iterate_le {a : ℝ} (ha : -1 < a) {f : ℝ → ℝ}
    {M : ℝ} (n : ℕ) :
    ∀ t : ℝ, (∀ s : ℝ, |s| ≤ |t| → |f s| ≤ M) →
      |(weightedIterInt a)^[n] f t| ≤ M * besselSeriesCoeff a n * t ^ (2 * n) := by
  induction n with
  | zero =>
    intro t ht
    simpa [besselSeriesCoeff_zero] using ht t le_rfl
  | succ n ih =>
    intro t ht
    rw [Function.iterate_succ_apply']
    have hbd_s : ∀ s : ℝ, 0 ≤ s → s ≤ |t| →
        |s ^ (-a) * ∫ r in (0 : ℝ)..s, r ^ a * (weightedIterInt a)^[n] f r| ≤
          s ^ (-a) * ∫ r in (0 : ℝ)..s, r ^ a * (M * besselSeriesCoeff a n * r ^ (2 * n)) := by
      intro s hs hst
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs (-a))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs (-a))
      have hint_rhs : IntervalIntegrable
          (fun r : ℝ ↦ r ^ a * (M * besselSeriesCoeff a n * r ^ (2 * n))) volume 0 s :=
        intervalIntegrable_rpow_mul_continuous ha (by fun_prop) s
      have hle1 : ‖∫ r in (0 : ℝ)..s, r ^ a * (weightedIterInt a)^[n] f r‖ ≤
          ∫ r in (0 : ℝ)..s, r ^ a * (M * besselSeriesCoeff a n * r ^ (2 * n)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hs
          (Eventually.of_forall fun r hr ↦ ?_) hint_rhs
        have hr0 : 0 ≤ r := hr.1.le
        have hrt : |r| ≤ |t| := by rw [abs_of_nonneg hr0]; exact hr.2.trans hst
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0 a)]
        exact mul_le_mul_of_nonneg_left (ih r fun u hu ↦ ht u (hu.trans hrt))
          (Real.rpow_nonneg hr0 a)
      simpa only [Real.norm_eq_abs] using hle1
    have hsubI : Icc (0 : ℝ) |t| ⊆ Ici 0 := fun x hx ↦ hx.1
    have hint_outer : IntervalIntegrable
        (fun s : ℝ ↦ s ^ (-a) * ∫ r in (0 : ℝ)..s,
          r ^ a * (M * besselSeriesCoeff a n * r ^ (2 * n))) volume 0 |t| :=
      ((continuousOn_weightedInnerFlux ha (by fun_prop)).mono hsubI).intervalIntegrable_of_Icc
        (abs_nonneg t)
    have hle := intervalIntegral.norm_integral_le_of_norm_le (abs_nonneg t)
      (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hbd_s s hs.1.le hs.2)
      hint_outer
    rw [Real.norm_eq_abs] at hle
    have heq : (∫ s in (0 : ℝ)..|t|, s ^ (-a) * ∫ r in (0 : ℝ)..s,
          r ^ a * (M * besselSeriesCoeff a n * r ^ (2 * n))) =
        weightedIterInt a (fun s ↦ (M * besselSeriesCoeff a n) * s ^ (2 * n)) t := by
      rw [weightedIterInt_def]
    rw [weightedIterInt_def]
    refine hle.trans ?_
    rw [heq, weightedIterInt_const_mul, weightedIterInt_pow_even ha n t, besselSeriesCoeff_succ]
    ring_nf; rfl

/-- For `-1 < a` and any `R : ℝ`, `besselSeriesCoeff a n * R ^ n → 0` as `n → ∞`. -/
theorem tendsto_besselSeriesCoeff_mul_pow {a : ℝ} (ha : -1 < a) (R : ℝ) :
    Tendsto (fun n : ℕ ↦ besselSeriesCoeff a n * R ^ n) atTop (𝓝 0) := by
  have hsum : Summable fun n : ℕ ↦ besselSeriesCoeff a n * R ^ n := by
    simpa using summable_besselSeries_term ha 0 R
  exact hsum.tendsto_atTop_zero

private lemma iteratedDeriv_pow_eq (j k : ℕ) (u : ℝ) :
    iteratedDeriv j (fun x : ℝ ↦ x ^ k) u = (k.descFactorial j : ℝ) * u ^ (k - j) := by
  induction j generalizing k u with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun x : ℝ ↦ x ^ k) =
        fun x : ℝ ↦ (k.descFactorial j : ℝ) * x ^ (k - j) := funext fun x ↦ ih k x
    rw [hfun]
    have hd : HasDerivAt (fun x : ℝ ↦ (k.descFactorial j : ℝ) * x ^ (k - j))
        ((k.descFactorial j : ℝ) * ((k - j : ℕ) * u ^ (k - j - 1))) u :=
      (hasDerivAt_pow (k - j) u).const_mul _
    rw [hd.deriv, Nat.descFactorial_succ, Nat.cast_mul, show k - (j + 1) = k - j - 1 by omega]
    ring

/-- Uniform convergence of all derivatives of the partial sums of `besselSeries a` on `[0, U]`. -/
theorem tendsto_iteratedDeriv_besselSeries_sub_partialSum {a : ℝ} (ha : -1 < a) (j : ℕ)
    (U : ℝ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u : ℝ, 0 ≤ u → u ≤ U →
      |iteratedDeriv j (fun x : ℝ ↦ besselSeries a x -
        ∑ k ∈ Finset.range n, besselSeriesCoeff a k * x ^ k) u| ≤ ε := by
  intro ε hε
  let term : ℕ → ℝ → ℝ := fun k x ↦
    ((k + j).descFactorial j : ℝ) * besselSeriesCoeff a (k + j) * x ^ k
  have hsumU : Summable fun k : ℕ ↦ term k U := summable_besselSeries_term ha j U
  have htend : Tendsto (fun m : ℕ ↦ (∑' k, term k U) - ∑ k ∈ Finset.range m, term k U)
      atTop (𝓝 0) := by
    have h1 := hsumU.hasSum.tendsto_sum_nat
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, term k U)).sub h1
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨M + j, fun n hn u hu huU ↦ ?_⟩
  have hnj : j ≤ n := by omega
  have hsub_cd : ContDiff ℝ ∞ (fun x : ℝ ↦ ∑ k ∈ Finset.range n, besselSeriesCoeff a k * x ^ k) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)
  have hsub_eq : iteratedDeriv j (fun x : ℝ ↦ besselSeries a x -
      ∑ k ∈ Finset.range n, besselSeriesCoeff a k * x ^ k) u =
      iteratedDeriv j (besselSeries a) u -
      iteratedDeriv j (fun x : ℝ ↦ ∑ k ∈ Finset.range n, besselSeriesCoeff a k * x ^ k) u :=
    iteratedDeriv_sub ((contDiff_besselSeries ha).contDiffAt.of_le (by simp))
      (hsub_cd.contDiffAt.of_le (by simp))
  have hpoly_der : iteratedDeriv j (fun x : ℝ ↦ ∑ k ∈ Finset.range n,
      besselSeriesCoeff a k * x ^ k) u = ∑ k ∈ Finset.range (n - j), term k u := by
    have h1 : iteratedDeriv j (fun x : ℝ ↦ ∑ k ∈ Finset.range n,
        besselSeriesCoeff a k * x ^ k) u =
        ∑ k ∈ Finset.range n, iteratedDeriv j (fun x : ℝ ↦ besselSeriesCoeff a k * x ^ k) u := by
      have hfn : (fun x : ℝ ↦ ∑ k ∈ Finset.range n, besselSeriesCoeff a k * x ^ k) =
          ∑ k ∈ Finset.range n, fun x : ℝ ↦ besselSeriesCoeff a k * x ^ k := by ext x; simp
      rw [hfn]
      exact iteratedDeriv_sum (I := Finset.range n)
        (f := fun k (x : ℝ) ↦ besselSeriesCoeff a k * x ^ k)
        (fun k _ ↦ ((contDiff_const.mul (contDiff_id.pow k) :
          ContDiff ℝ ∞ (fun x : ℝ ↦ besselSeriesCoeff a k * x ^ k)).contDiffAt).of_le (by simp))
    rw [h1]
    have h2 : ∀ k : ℕ, iteratedDeriv j (fun x : ℝ ↦ besselSeriesCoeff a k * x ^ k) u =
        besselSeriesCoeff a k * ((k.descFactorial j : ℝ) * u ^ (k - j)) := fun k ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_eq]
    simp_rw [h2]
    have hsplit : ∑ k ∈ Finset.range n,
        besselSeriesCoeff a k * ((k.descFactorial j : ℝ) * u ^ (k - j)) =
        (∑ k ∈ Finset.range j,
          besselSeriesCoeff a k * ((k.descFactorial j : ℝ) * u ^ (k - j))) +
        ∑ k ∈ Finset.range (n - j),
          besselSeriesCoeff a (j + k) * (((j + k).descFactorial j : ℝ) * u ^ (j + k - j)) := by
      conv_lhs => rw [show n = j + (n - j) by omega]
      exact Finset.sum_range_add _ j (n - j)
    rw [hsplit]
    have hlow : ∑ k ∈ Finset.range j,
        besselSeriesCoeff a k * ((k.descFactorial j : ℝ) * u ^ (k - j)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk)]
        simp
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [term]
    rw [Nat.add_comm j k, Nat.add_sub_cancel]
    ring
  rw [hsub_eq, iteratedDeriv_besselSeries_eq ha j, hpoly_der]
  have hsumu : Summable fun k : ℕ ↦ term k u := summable_besselSeries_term ha j u
  have htail_u : (∑' k, term k u) - ∑ k ∈ Finset.range (n - j), term k u =
      ∑' k, term (k + (n - j)) u := by
    rw [← hsumu.sum_add_tsum_nat_add (n - j), add_sub_cancel_left]
  have htail_U : (∑' k, term k U) - ∑ k ∈ Finset.range (n - j), term k U =
      ∑' k, term (k + (n - j)) U := by
    rw [← hsumU.sum_add_tsum_nat_add (n - j), add_sub_cancel_left]
  have hterm_nn : ∀ k, 0 ≤ term k u := fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (besselSeriesCoeff_pos ha _).le) (pow_nonneg hu k)
  have hterm_le : ∀ k, term k u ≤ term k U := fun k ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huU k)
      (mul_nonneg (Nat.cast_nonneg _) (besselSeriesCoeff_pos ha _).le)
  rw [htail_u, abs_of_nonneg (tsum_nonneg fun k ↦ hterm_nn _)]
  have hle : (∑' k, term (k + (n - j)) u) ≤ ∑' k, term (k + (n - j)) U :=
    ((summable_nat_add_iff (n - j)).mpr hsumu).tsum_le_tsum (fun k ↦ hterm_le _)
      ((summable_nat_add_iff (n - j)).mpr hsumU)
  refine hle.trans ?_
  rw [← htail_U]
  have hM' := hM (n - j) (by omega)
  rw [Real.dist_eq, sub_zero] at hM'
  exact (le_abs_self _).trans hM'.le

end BesselSeries

end PaperLib.Analysis.PDE.CaffarelliSilvestre
