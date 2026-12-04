module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.MEstimator

/-!
# Uniformly Locally Asymptotically Quadratic Minimum-Distance Estimation

This module develops the measurability and asymptotic theory of one-dimensional minimum-distance
estimators under Koul's (2002, §5.4) uniformly locally asymptotically quadratic (ULAQ) conditions
across varying probability spaces `(Ω i, P i)` along a general filter `l`:

1. **Canonical leftmost minimizers and Carathéodory interval measurability**:
   `PaperLib.ProbabilityTheory.leftmostMinimizerOn` selects the greatest lower bound of the global
   minimizer set on `Set.Icc a b`, attaining `sInf (f '' Set.Icc a b)` whenever `a ≤ b` and `f` is
   continuous on `[a, b]`, agreeing with any strict unique minimizer, satisfying
   `sInf (f '' Set.Ioo a b) = sInf (f '' Set.Icc a b)` for `a < b`, and yielding Borel
   measurability of interval suprema, infima, and leftmost minimizers for Carathéodory functions on
   arbitrary measurable spaces.
2. **One-dimensional local quadratic perturbation**: `PaperLib.ProbabilityTheory.ulaqQuadratic`
   completes the square around `p₀ - S / W` (`PaperLib.ProbabilityTheory.ulaqQuadratic_sub_min_eq`)
   and bounds the squared deviation `2⁻¹ * W * (p_hat - (p₀ - S / W)) ^ 2 ≤ 2 * rem + η`
   (`PaperLib.ProbabilityTheory.sq_sub_minimizer_le_of_ulaq_approx`).
3. **Koul's ULAQ, tightness, outer-coercivity, and approximate-minimizer predicates**:
   `PaperLib.ProbabilityTheory.IsULAQOn` (with domain monotonicity and an `L¹`-supremum Markov
   sufficient condition on `[a, d]`), `PaperLib.ProbabilityTheory.IsTightOriginLoss`,
   `PaperLib.ProbabilityTheory.IsOuterCoerciveLoss` (with `[a, d]`-versus-`(a, d)` transfer for
   continuous criteria), and `PaperLib.ProbabilityTheory.IsApproxMinimizerOn`.
4. **Rate tightness, Bahadur linearization, asymptotic Gaussianity, and boundary sharpness**:
   `δ i`-rate tightness
   (`PaperLib.ProbabilityTheory.exists_eventually_measureReal_mul_abs_sub_le_of_ulaq`),
   Koul's ULAQ Bahadur representation
   (`PaperLib.ProbabilityTheory.tendsto_measureReal_ulaq_bahadur`),
   asymptotic Gaussianity `gaussianReal 0 (v / Γ ^ 2)` via Slutsky's theorem
   (`PaperLib.ProbabilityTheory.tendstoInDistribution_ulaq_gaussianReal`), and a Chernoff
   boundary-parameter sharpness counterexample at `p₀ = 0 ∈ ∂[0, 1]`
   (`PaperLib.ProbabilityTheory.counterexample_ulaq_boundary_parameter`).

## Main declarations

* `PaperLib.ProbabilityTheory.leftmostMinimizerOn`,
  `PaperLib.ProbabilityTheory.leftmostMinimizerOn_mem_Icc`,
  `PaperLib.ProbabilityTheory.apply_leftmostMinimizerOn_eq_sInf_Icc`,
  `PaperLib.ProbabilityTheory.isMinOn_Icc_leftmostMinimizerOn`,
  `PaperLib.ProbabilityTheory.leftmostMinimizerOn_eq_of_unique`,
  `PaperLib.ProbabilityTheory.sInf_image_Ioo_eq_sInf_image_Icc`,
  `PaperLib.ProbabilityTheory.measurable_sSup_image_Icc`,
  `PaperLib.ProbabilityTheory.measurable_sInf_image_Icc`,
  `PaperLib.ProbabilityTheory.measurable_leftmostMinimizerOn`.
* `PaperLib.ProbabilityTheory.ulaqQuadratic`,
  `PaperLib.ProbabilityTheory.ulaqQuadratic_sub_min_eq`,
  `PaperLib.ProbabilityTheory.sq_sub_minimizer_le_of_ulaq_approx`.
* `PaperLib.ProbabilityTheory.IsULAQOn`, `PaperLib.ProbabilityTheory.IsULAQOn.mono_set`,
  `PaperLib.ProbabilityTheory.isULAQOn_of_tendsto_integral_sSup`,
  `PaperLib.ProbabilityTheory.IsTightOriginLoss`,
  `PaperLib.ProbabilityTheory.IsOuterCoerciveLoss`,
  `PaperLib.ProbabilityTheory.isOuterCoerciveLoss_Icc_iff_Ioo`,
  `PaperLib.ProbabilityTheory.IsApproxMinimizerOn`,
  `PaperLib.ProbabilityTheory.isApproxMinimizerOn_of_isMinOn`.
* `PaperLib.ProbabilityTheory.exists_eventually_measureReal_mul_abs_sub_le_of_ulaq`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_ulaq_bahadur`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_ulaq_gaussianReal`.
* `PaperLib.ProbabilityTheory.counterexample_ulaq_boundary_parameter`.

## References

* H. L. Koul, *Weighted Empirical Processes in Dynamic Nonlinear Models*, Springer, 2002.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer, 1996.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Private measure-complement and zero-envelope helpers -/

private lemma probReal_add_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : NullMeasurableSet s μ) :
    μ.real s + μ.real sᶜ = 1 := by
  simp only [Measure.real]
  rw [← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ sᶜ),
    measure_add_measure_compl₀ hs, measure_univ, ENNReal.toReal_one]

private lemma probReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} {ε : ℝ} (hs : NullMeasurableSet s μ)
    (h : 1 - ε ≤ μ.real s) : μ.real sᶜ ≤ ε := by
  linarith [probReal_add_compl μ hs]

private lemma tendsto_measureReal_zero_envelope {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (l : Filter ι) (P : (i : ι) → Measure (Ω i))
    (η : (i : ι) → Ω i → ℝ) (hη : ∀ i ω, η i ω = 0) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun i ↦ (P i).real {ω : Ω i | c ≤ η i ω}) l (𝓝 0) := by
  have hemp : ∀ i, ({ω : Ω i | c ≤ η i ω} : Set (Ω i)) = ∅ := fun i ↦
    Set.eq_empty_of_forall_notMem fun ω h ↦ not_le_of_gt hc (hη i ω ▸ h)
  simp_rw [hemp, measureReal_empty]
  exact tendsto_const_nhds

/-! ### 1. Canonical Leftmost Minimizer and Carathéodory Interval Measurability -/

section LeftmostMinimizer

/-- The **canonical leftmost global minimizer** of `f : ℝ → ℝ` on `[a, b]`, defined as the greatest
lower bound of `{p ∈ Set.Icc a b | f p = sInf (f '' Set.Icc a b)}`. -/
noncomputable def leftmostMinimizerOn (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {p ∈ Set.Icc a b | f p = sInf (f '' Set.Icc a b)}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.leftmostMinimizerOn`. -/
theorem leftmostMinimizerOn_def (a b : ℝ) (f : ℝ → ℝ) :
    leftmostMinimizerOn a b f = sInf {p ∈ Set.Icc a b | f p = sInf (f '' Set.Icc a b)} := by
  rfl

private lemma leftmostMinimizerOn_mem_argminSet {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    leftmostMinimizerOn a b f ∈ {p ∈ Set.Icc a b | f p = sInf (f '' Set.Icc a b)} := by
  let S : Set ℝ := {p ∈ Set.Icc a b | f p = sInf (f '' Set.Icc a b)}
  have hIcc_ne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  have h_bdd_img : BddBelow (f '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf).bddBelow
  obtain ⟨p₁, hp₁_mem, hp₁_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hf
  have hp₁_eq : f p₁ = sInf (f '' Set.Icc a b) :=
    le_antisymm
      (le_csInf (hIcc_ne.image f) (by rintro _ ⟨q, hq, rfl⟩; exact hp₁_min hq))
      (csInf_le h_bdd_img ⟨p₁, hp₁_mem, rfl⟩)
  have hS_closed : IsClosed S := by
    have h_eq : S = Set.Icc a b ∩ f ⁻¹' {sInf (f '' Set.Icc a b)} := by ext p; simp [S]
    rw [h_eq]
    exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact hS_closed.csInf_mem ⟨p₁, hp₁_mem, hp₁_eq⟩ ⟨a, fun _ hp ↦ hp.1.1⟩

/-- Whenever `a ≤ b` and `f` is continuous on `[a, b]`, `leftmostMinimizerOn a b f` belongs to
`Set.Icc a b`. -/
theorem leftmostMinimizerOn_mem_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    leftmostMinimizerOn a b f ∈ Set.Icc a b :=
  (leftmostMinimizerOn_mem_argminSet hab hf).1

/-- Whenever `a ≤ b` and `f` is continuous on `[a, b]`, `f` attains `sInf (f '' Set.Icc a b)` at
`leftmostMinimizerOn a b f`. -/
theorem apply_leftmostMinimizerOn_eq_sInf_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    f (leftmostMinimizerOn a b f) = sInf (f '' Set.Icc a b) :=
  (leftmostMinimizerOn_mem_argminSet hab hf).2

/-- Whenever `a ≤ b` and `f` is continuous on `[a, b]`, `leftmostMinimizerOn a b f` is a global
minimizer of `f` on `Set.Icc a b`. -/
theorem isMinOn_Icc_leftmostMinimizerOn {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    IsMinOn f (Set.Icc a b) (leftmostMinimizerOn a b f) := fun p hp ↦ by
  rw [apply_leftmostMinimizerOn_eq_sInf_Icc hab hf]
  exact csInf_le (isCompact_Icc.image_of_continuousOn hf).bddBelow ⟨p, hp, rfl⟩

/-- Whenever `a ≤ b`, `f` is continuous on `[a, b]`, and `p ∈ Set.Icc a b` minimizes `f` on
`Set.Icc a b`, `leftmostMinimizerOn a b f ≤ p`. -/
theorem leftmostMinimizerOn_le_of_isMinOn {a b p : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hp : p ∈ Set.Icc a b)
    (hmin : IsMinOn f (Set.Icc a b) p) :
    leftmostMinimizerOn a b f ≤ p := by
  have h_bdd_img : BddBelow (f '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf).bddBelow
  have hp_eq : f p = sInf (f '' Set.Icc a b) :=
    le_antisymm
      (le_csInf ((Set.nonempty_Icc.mpr hab).image f) (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq))
      (csInf_le h_bdd_img ⟨p, hp, rfl⟩)
  have hS_bdd : BddBelow {q ∈ Set.Icc a b | f q = sInf (f '' Set.Icc a b)} :=
    ⟨a, fun _ hq ↦ hq.1.1⟩
  exact csInf_le hS_bdd ⟨hp, hp_eq⟩

/-- If `p₀ ∈ Set.Icc a b` is the strict unique global minimizer of `f` on `Set.Icc a b`
(`∀ p ∈ Set.Icc a b, p ≠ p₀ → f p₀ < f p`), then `leftmostMinimizerOn a b f = p₀`. -/
theorem leftmostMinimizerOn_eq_of_unique {a b p₀ : ℝ} {f : ℝ → ℝ} (hp₀ : p₀ ∈ Set.Icc a b)
    (huniq : ∀ p ∈ Set.Icc a b, p ≠ p₀ → f p₀ < f p) :
    leftmostMinimizerOn a b f = p₀ := by
  have hle : ∀ p ∈ Set.Icc a b, f p₀ ≤ f p := fun p hp ↦
    if hne : p = p₀ then hne ▸ le_rfl else (huniq p hp hne).le
  have h_inf : sInf (f '' Set.Icc a b) = f p₀ :=
    le_antisymm
      (csInf_le ⟨f p₀, by rintro _ ⟨p, hp, rfl⟩; exact hle p hp⟩ ⟨p₀, hp₀, rfl⟩)
      (le_csInf ⟨f p₀, p₀, hp₀, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hle p hp))
  have h_set : {p ∈ Set.Icc a b | f p = sInf (f '' Set.Icc a b)} = {p₀} := by
    ext p
    simp only [h_inf, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hp, hfp⟩ ↦ ?_, fun h ↦ ⟨h ▸ hp₀, congrArg f h⟩⟩
    by_contra hne
    exact (huniq p hp hne).ne' hfp
  rw [leftmostMinimizerOn_def, h_set, csInf_singleton]

/-- Whenever `a < b` and `f` is continuous on `Set.Icc a b`, the infimum of `f` over the open
interval `Set.Ioo a b` coincides with its infimum over the closed interval `Set.Icc a b`. -/
theorem sInf_image_Ioo_eq_sInf_image_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    sInf (f '' Set.Ioo a b) = sInf (f '' Set.Icc a b) := by
  have hIoo_ne : (Set.Ioo a b).Nonempty := Set.nonempty_Ioo.mpr hab
  have h_bdd_Icc : BddBelow (f '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf).bddBelow
  have h_bdd_Ioo : BddBelow (f '' Set.Ioo a b) :=
    h_bdd_Icc.mono (Set.image_mono Set.Ioo_subset_Icc_self)
  refine le_antisymm
    (le_csInf ((Set.nonempty_Icc.mpr hab.le).image f) ?_)
    (csInf_le_csInf h_bdd_Icc (hIoo_ne.image f) (Set.image_mono Set.Ioo_subset_Icc_self))
  rintro _ ⟨p, hp, rfl⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf p hp ε hε
  have h_step : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ_pos) (by linarith)
  let q : ℝ :=
    if p = a then a + min (δ / 2) ((b - a) / 2)
    else if p = b then b - min (δ / 2) ((b - a) / 2)
    else p
  have hq_Ioo : q ∈ Set.Ioo a b := by
    dsimp only [q]; split_ifs with hpa hpb
    · exact ⟨by linarith, by linarith [min_le_right (δ / 2) ((b - a) / 2)]⟩
    · exact ⟨by linarith [min_le_right (δ / 2) ((b - a) / 2)], by linarith⟩
    · exact ⟨lt_of_le_of_ne hp.1 (Ne.symm hpa), lt_of_le_of_ne hp.2 hpb⟩
  have hq_dist : dist q p < δ := by
    dsimp only [q]; split_ifs with hpa hpb
    · rw [hpa, Real.dist_eq, add_sub_cancel_left, abs_of_pos h_step]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    · rw [hpb, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos h_step]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    · simpa using hδ_pos
  have hfq : dist (f q) (f p) < ε := hδ q (Set.Ioo_subset_Icc_self hq_Ioo) hq_dist
  rw [Real.dist_eq] at hfq
  linarith [csInf_le h_bdd_Ioo ⟨q, hq_Ioo, rfl⟩, (abs_lt.mp hfq).2]

/-- Sublevel characterization of `leftmostMinimizerOn`: for `t ∈ Set.Icc a b` and `f` continuous on
`[a, b]`, `leftmostMinimizerOn a b f ≤ t ↔ sInf (f '' Set.Icc a t) ≤ sInf (f '' Set.Icc a b)`. -/
theorem leftmostMinimizerOn_le_iff_sInf_le {a b t : ℝ} {f : ℝ → ℝ} (ht : t ∈ Set.Icc a b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    leftmostMinimizerOn a b f ≤ t ↔
      sInf (f '' Set.Icc a t) ≤ sInf (f '' Set.Icc a b) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hf_at : ContinuousOn f (Set.Icc a t) := hf.mono (Set.Icc_subset_Icc_right ht.2)
  constructor
  · intro hle
    have hp_mem : leftmostMinimizerOn a b f ∈ Set.Icc a t :=
      ⟨(leftmostMinimizerOn_mem_Icc hab hf).1, hle⟩
    rw [← apply_leftmostMinimizerOn_eq_sInf_Icc hab hf]
    exact csInf_le (isCompact_Icc.image_of_continuousOn hf_at).bddBelow ⟨_, hp_mem, rfl⟩
  · intro h_inf_le
    let q := leftmostMinimizerOn a t f
    have hq_mem_at : q ∈ Set.Icc a t := leftmostMinimizerOn_mem_Icc ht.1 hf_at
    have hq_mem_ab : q ∈ Set.Icc a b := ⟨hq_mem_at.1, hq_mem_at.2.trans ht.2⟩
    have hfq : f q = sInf (f '' Set.Icc a b) :=
      le_antisymm
        ((apply_leftmostMinimizerOn_eq_sInf_Icc ht.1 hf_at).trans_le h_inf_le)
        (csInf_le (isCompact_Icc.image_of_continuousOn hf).bddBelow ⟨q, hq_mem_ab, rfl⟩)
    have hS_bdd : BddBelow {p ∈ Set.Icc a b | f p = sInf (f '' Set.Icc a b)} :=
      ⟨a, fun _ hp ↦ hp.1.1⟩
    exact (csInf_le hS_bdd ⟨hq_mem_ab, hfq⟩).trans hq_mem_at.2

private def denseRatIcc (a b : ℝ) : Set ℝ :=
  {a, b} ∪ (((↑) : ℚ → ℝ) '' {q : ℚ | a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b})

private lemma denseRatIcc_subset {a b : ℝ} (hab : a ≤ b) :
    denseRatIcc a b ⊆ Set.Icc a b := by
  rintro x (hxab | ⟨q, hq, rfl⟩)
  · rcases Set.mem_insert_iff.mp hxab with rfl | hxb
    · exact ⟨le_rfl, hab⟩
    · rw [Set.mem_singleton_iff.mp hxb]; exact ⟨hab, le_rfl⟩
  · exact hq

private lemma denseRatIcc_nonempty (a b : ℝ) : (denseRatIcc a b).Nonempty :=
  ⟨a, Or.inl (Set.mem_insert a {b})⟩

private lemma denseRatIcc_countable (a b : ℝ) : (denseRatIcc a b).Countable :=
  ((Set.countable_singleton b).insert a).union ((Set.to_countable _).image _)

private lemma sSup_image_Icc_eq_sSup_denseRatIcc {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    sSup (f '' Set.Icc a b) = sSup (f '' denseRatIcc a b) := by
  have hD_sub : denseRatIcc a b ⊆ Set.Icc a b := denseRatIcc_subset hab
  have h_bdd_Icc : BddAbove (f '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf).bddAbove
  have h_bdd_D : BddAbove (f '' denseRatIcc a b) := h_bdd_Icc.mono (Set.image_mono hD_sub)
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hab).image f) ?_)
    (csSup_le_csSup h_bdd_Icc ((denseRatIcc_nonempty a b).image f) (Set.image_mono hD_sub))
  rintro _ ⟨p, hp, rfl⟩
  by_cases hpa : p = a
  · rw [hpa]; exact le_csSup h_bdd_D ⟨a, Or.inl (Set.mem_insert a {b}), rfl⟩
  · by_cases hpb : p = b
    · rw [hpb]
      exact le_csSup h_bdd_D ⟨b, Or.inl (Set.mem_insert_of_mem a (Set.mem_singleton b)), rfl⟩
    · have hap : a < p := lt_of_le_of_ne hp.1 (Ne.symm hpa)
      have hpb' : p < b := lt_of_le_of_ne hp.2 hpb
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf p hp ε hε
      have hlt : max a (p - δ) < min b (p + δ) :=
        max_lt (lt_min (hap.trans hpb') (hap.trans (lt_add_of_pos_right p hδ_pos)))
          (lt_min ((sub_lt_self p hδ_pos).trans hpb') (by linarith))
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hlt
      have hq_D : (q : ℝ) ∈ denseRatIcc a b :=
        Or.inr ⟨q, ⟨(le_max_left _ _).trans hq_gt.le, hq_lt.le.trans (min_le_left _ _)⟩, rfl⟩
      have hq_dist : dist (q : ℝ) p < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right a (p - δ)], by linarith [min_le_right b (p + δ)]⟩
      have hfq : dist (f q) (f p) < ε := hδ q (hD_sub hq_D) hq_dist
      rw [Real.dist_eq] at hfq
      linarith [le_csSup h_bdd_D ⟨q, hq_D, rfl⟩, (abs_lt.mp hfq).1]

/-- **Carathéodory interval supremum measurability**: if `a ≤ b`, `p ↦ L ω p` is continuous on
`Set.Icc a b` for every `ω`, and `ω ↦ L ω p` is measurable for every `p ∈ Set.Icc a b`, then
`ω ↦ sSup (L ω '' Set.Icc a b)` is measurable. -/
theorem measurable_sSup_image_Icc {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} {L : Ω → ℝ → ℝ}
    (hab : a ≤ b) (hcont : ∀ ω, ContinuousOn (L ω) (Set.Icc a b))
    (hmeas : ∀ p ∈ Set.Icc a b, Measurable (fun ω ↦ L ω p)) :
    Measurable (fun ω ↦ sSup (L ω '' Set.Icc a b)) := by
  refine measurable_of_Iic fun c ↦ ?_
  change MeasurableSet {ω | sSup (L ω '' Set.Icc a b) ≤ c}
  have hD_sub : denseRatIcc a b ⊆ Set.Icc a b := denseRatIcc_subset hab
  have h_eq : {ω | sSup (L ω '' Set.Icc a b) ≤ c} =
      ⋂ d ∈ denseRatIcc a b, {ω | L ω d ≤ c} := by
    ext ω
    have h_bdd_D : BddAbove (L ω '' denseRatIcc a b) :=
      (isCompact_Icc.image_of_continuousOn (hcont ω)).bddAbove.mono (Set.image_mono hD_sub)
    rw [Set.mem_ofPred_eq, sSup_image_Icc_eq_sSup_denseRatIcc hab (hcont ω),
      csSup_le_iff h_bdd_D ((denseRatIcc_nonempty a b).image (L ω))]
    simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h_eq]
  exact MeasurableSet.biInter (denseRatIcc_countable a b) fun d hd ↦
    measurableSet_le (hmeas d (hD_sub hd)) measurable_const

/-- **Carathéodory interval infimum measurability**: if `a ≤ b`, `p ↦ L ω p` is continuous on
`Set.Icc a b` for every `ω`, and `ω ↦ L ω p` is measurable for every `p ∈ Set.Icc a b`, then
`ω ↦ sInf (L ω '' Set.Icc a b)` is measurable. -/
theorem measurable_sInf_image_Icc {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} {L : Ω → ℝ → ℝ}
    (hab : a ≤ b) (hcont : ∀ ω, ContinuousOn (L ω) (Set.Icc a b))
    (hmeas : ∀ p ∈ Set.Icc a b, Measurable (fun ω ↦ L ω p)) :
    Measurable (fun ω ↦ sInf (L ω '' Set.Icc a b)) := by
  have h_neg : ∀ ω, sInf (L ω '' Set.Icc a b) = -sSup ((fun p ↦ -L ω p) '' Set.Icc a b) := by
    intro ω
    have hIcc_ne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
    have h_bdd_inf : BddBelow (L ω '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn (hcont ω)).bddBelow
    have h_bdd_sup : BddAbove ((fun p ↦ -L ω p) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn (hcont ω).neg).bddAbove
    have h_le : -sSup ((fun p ↦ -L ω p) '' Set.Icc a b) ≤ sInf (L ω '' Set.Icc a b) :=
      le_csInf (hIcc_ne.image (L ω))
        (by rintro _ ⟨p, hp, rfl⟩; linarith [le_csSup h_bdd_sup ⟨p, hp, rfl⟩])
    have h_ge : sSup ((fun p ↦ -L ω p) '' Set.Icc a b) ≤ -sInf (L ω '' Set.Icc a b) :=
      csSup_le (hIcc_ne.image _)
        (by rintro _ ⟨p, hp, rfl⟩; linarith [csInf_le h_bdd_inf ⟨p, hp, rfl⟩])
    linarith
  simp_rw [h_neg]
  exact (measurable_sSup_image_Icc hab (fun ω ↦ (hcont ω).neg) fun p hp ↦ (hmeas p hp).neg).neg

/-- **Carathéodory measurability of the canonical leftmost minimizer**: if `a ≤ b`, `p ↦ L ω p` is
continuous on `Set.Icc a b` for every `ω`, and `ω ↦ L ω p` is measurable for every
`p ∈ Set.Icc a b`, then `ω ↦ leftmostMinimizerOn a b (L ω)` is measurable. -/
theorem measurable_leftmostMinimizerOn {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    {L : Ω → ℝ → ℝ} (hab : a ≤ b) (hcont : ∀ ω, ContinuousOn (L ω) (Set.Icc a b))
    (hmeas : ∀ p ∈ Set.Icc a b, Measurable (fun ω ↦ L ω p)) :
    Measurable (fun ω ↦ leftmostMinimizerOn a b (L ω)) := by
  refine measurable_of_Iic fun t ↦ ?_
  change MeasurableSet {ω | leftmostMinimizerOn a b (L ω) ≤ t}
  by_cases hta : t < a
  · rw [Set.eq_empty_of_forall_notMem (s := {ω | leftmostMinimizerOn a b (L ω) ≤ t})
      fun ω h ↦ not_lt_of_ge ((leftmostMinimizerOn_mem_Icc hab (hcont ω)).1.trans h) hta]
    exact MeasurableSet.empty
  · by_cases hbt : b ≤ t
    · rw [Set.eq_univ_of_forall (s := {ω | leftmostMinimizerOn a b (L ω) ≤ t})
        fun ω ↦ (leftmostMinimizerOn_mem_Icc hab (hcont ω)).2.trans hbt]
      exact MeasurableSet.univ
    · have ht_Icc : t ∈ Set.Icc a b := ⟨not_lt.mp hta, (not_le.mp hbt).le⟩
      have h_eq : {ω | leftmostMinimizerOn a b (L ω) ≤ t} =
          {ω | sInf (L ω '' Set.Icc a t) ≤ sInf (L ω '' Set.Icc a b)} :=
        Set.ext fun ω ↦ leftmostMinimizerOn_le_iff_sInf_le ht_Icc (hcont ω)
      rw [h_eq]
      exact measurableSet_le
        (measurable_sInf_image_Icc ht_Icc.1
          (fun ω ↦ (hcont ω).mono (Set.Icc_subset_Icc_right ht_Icc.2))
          fun p hp ↦ hmeas p ⟨hp.1, hp.2.trans ht_Icc.2⟩)
        (measurable_sInf_image_Icc hab hcont hmeas)

end LeftmostMinimizer

/-! ### 2. One-Dimensional Local Quadratic Approximation and Perturbation Bound -/

section QuadraticPerturbation

/-- One-dimensional local quadratic model `L₀ + (p - p₀) * S + 2⁻¹ * (p - p₀) ^ 2 * W` around
`p₀` with origin value `L₀`, linear slope `S`, and curvature `W`. -/
noncomputable def ulaqQuadratic (L₀ p₀ S W p : ℝ) : ℝ :=
  L₀ + (p - p₀) * S + 2⁻¹ * (p - p₀) ^ 2 * W

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ulaqQuadratic`. -/
theorem ulaqQuadratic_def (L₀ p₀ S W p : ℝ) :
    ulaqQuadratic L₀ p₀ S W p = L₀ + (p - p₀) * S + 2⁻¹ * (p - p₀) ^ 2 * W := by
  rfl

/-- Evaluating `PaperLib.ProbabilityTheory.ulaqQuadratic` at `p₀` recovers `L₀`. -/
@[simp, grind =]
theorem ulaqQuadratic_self (L₀ p₀ S W : ℝ) :
    ulaqQuadratic L₀ p₀ S W p₀ = L₀ := by
  simp [ulaqQuadratic]

/-- **Completing the square** for `PaperLib.ProbabilityTheory.ulaqQuadratic` around its stationary
point `p₀ - S / W` when `W ≠ 0`. -/
theorem ulaqQuadratic_sub_min_eq (L₀ p₀ S : ℝ) {W : ℝ} (hW : W ≠ 0) (p : ℝ) :
    ulaqQuadratic L₀ p₀ S W p - ulaqQuadratic L₀ p₀ S W (p₀ - S / W) =
      2⁻¹ * W * (p - (p₀ - S / W)) ^ 2 := by
  simp only [ulaqQuadratic]; field_simp [hW]; ring

/-- **Deterministic 1D ULAQ minimizer perturbation bound**: when `0 < W`, both `p₀ - S / W` and
`p_hat` belong to `Θ` within `R` of `p₀`, `L` stays within `rem` of
`ulaqQuadratic L₀ p₀ S W` on `{p ∈ Θ | |p - p₀| ≤ R}`, and `L p_hat ≤ L (p₀ - S / W) + η`, one has
`2⁻¹ * W * (p_hat - (p₀ - S / W)) ^ 2 ≤ 2 * rem + η`. -/
theorem sq_sub_minimizer_le_of_ulaq_approx {Θ : Set ℝ} {L₀ p₀ S W R rem η p_hat : ℝ}
    {L : ℝ → ℝ} (hW : 0 < W) (hp_star_mem : p₀ - S / W ∈ Θ)
    (hp_star_dist : |(p₀ - S / W) - p₀| ≤ R) (hp_hat_mem : p_hat ∈ Θ)
    (hp_hat_dist : |p_hat - p₀| ≤ R)
    (happrox : ∀ p ∈ Θ, |p - p₀| ≤ R → |L p - ulaqQuadratic L₀ p₀ S W p| ≤ rem)
    (hmin : L p_hat ≤ L (p₀ - S / W) + η) :
    2⁻¹ * W * (p_hat - (p₀ - S / W)) ^ 2 ≤ 2 * rem + η := by
  have h1 := (abs_le.mp (happrox p_hat hp_hat_mem hp_hat_dist)).1
  have h2 := (abs_le.mp (happrox (p₀ - S / W) hp_star_mem hp_star_dist)).2
  have hsq : ulaqQuadratic L₀ p₀ S W p_hat - ulaqQuadratic L₀ p₀ S W (p₀ - S / W) =
      W * (p_hat - (p₀ - S / W)) ^ 2 / 2 := by
    rw [ulaqQuadratic_sub_min_eq L₀ p₀ S hW.ne' p_hat]; ring
  have hgoal : W * (p_hat - (p₀ - S / W)) ^ 2 / 2 ≤ 2 * rem + η := by linarith
  calc
    2⁻¹ * W * (p_hat - (p₀ - S / W)) ^ 2 = W * (p_hat - (p₀ - S / W)) ^ 2 / 2 := by ring
    _ ≤ 2 * rem + η := hgoal

end QuadraticPerturbation

/-! ### 3. Koul's ULAQ, Tightness, Outer-Coercivity, and Approximate-Minimizer Predicates -/

section ULAQPredicates

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- Koul's **uniformly locally asymptotically quadratic (ULAQ)** condition on `Θ ⊆ ℝ` around `p₀`
at rate `δ` with score `S` and curvature `W` along `l`: for every radius `b > 0`, measurable
nonnegative envelopes `η i` tending to `0` in `(P i).real`-probability uniformly bound
`|L i ω p - ulaqQuadratic (L i ω p₀) p₀ (S i ω) (W i) p|` on `{p ∈ Θ | |δ i * (p - p₀)| ≤ b}`. -/
def IsULAQOn (l : Filter ι) (P : (i : ι) → Measure (Ω i)) (Θ : Set ℝ) (δ : ι → ℝ)
    (L : (i : ι) → Ω i → ℝ → ℝ) (p₀ : ℝ) (S : (i : ι) → Ω i → ℝ) (W : ι → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ η : (i : ι) → Ω i → ℝ,
    (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
    (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
    ∀ i ω, ∀ p ∈ Θ, |δ i * (p - p₀)| ≤ b →
      |L i ω p - ulaqQuadratic (L i ω p₀) p₀ (S i ω) (W i) p| ≤ η i ω

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsULAQOn`. -/
theorem isULAQOn_def (l : Filter ι) (P : (i : ι) → Measure (Ω i)) (Θ : Set ℝ) (δ : ι → ℝ)
    (L : (i : ι) → Ω i → ℝ → ℝ) (p₀ : ℝ) (S : (i : ι) → Ω i → ℝ) (W : ι → ℝ) :
    IsULAQOn l P Θ δ L p₀ S W =
      ∀ b : ℝ, 0 < b → ∃ η : (i : ι) → Ω i → ℝ,
        (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
        (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
        ∀ i ω, ∀ p ∈ Θ, |δ i * (p - p₀)| ≤ b →
          |L i ω p - ulaqQuadratic (L i ω p₀) p₀ (S i ω) (W i) p| ≤ η i ω := by
  rfl

/-- Equivalence unfolding of `PaperLib.ProbabilityTheory.IsULAQOn`. -/
theorem isULAQOn_iff {l : Filter ι} {P : (i : ι) → Measure (Ω i)} {Θ : Set ℝ} {δ : ι → ℝ}
    {L : (i : ι) → Ω i → ℝ → ℝ} {p₀ : ℝ} {S : (i : ι) → Ω i → ℝ} {W : ι → ℝ} :
    IsULAQOn l P Θ δ L p₀ S W ↔
      ∀ b : ℝ, 0 < b → ∃ η : (i : ι) → Ω i → ℝ,
        (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
        (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
        ∀ i ω, ∀ p ∈ Θ, |δ i * (p - p₀)| ≤ b →
          |L i ω p - ulaqQuadratic (L i ω p₀) p₀ (S i ω) (W i) p| ≤ η i ω := by
  rfl

/-- Parameter-domain monotonicity of `PaperLib.ProbabilityTheory.IsULAQOn`. -/
theorem IsULAQOn.mono_set {l : Filter ι} {P : (i : ι) → Measure (Ω i)} {Θ Θ' : Set ℝ}
    {δ : ι → ℝ} {L : (i : ι) → Ω i → ℝ → ℝ} {p₀ : ℝ} {S : (i : ι) → Ω i → ℝ} {W : ι → ℝ}
    (hsub : Θ' ⊆ Θ) (h : IsULAQOn l P Θ δ L p₀ S W) :
    IsULAQOn l P Θ' δ L p₀ S W := fun b hb ↦ by
  obtain ⟨η, hη_meas, hη_nn, hη_tend, hη_bd⟩ := h b hb
  exact ⟨η, hη_meas, hη_nn, hη_tend, fun i ω p hp hbp ↦ hη_bd i ω p (hsub hp) hbp⟩

/-- **Markov `L¹`-supremum sufficient condition for `IsULAQOn` on `Set.Icc a d`**: when
`p₀ ∈ Set.Icc a d`, `0 < δ i` eventually along `l`, `p ↦ L i ω p` is continuous on `[a, d]`,
`ω ↦ L i ω p` and `S i` are measurable, and the localized supremum remainder over
`Set.Icc (max a (p₀ - b / δ i)) (min d (p₀ + b / δ i))` is `(P i)`-integrable eventually and has
vanishing expectation along `l` for every `b > 0`, `IsULAQOn` holds on `Set.Icc a d`. -/
theorem isULAQOn_of_tendsto_integral_sSup {l : Filter ι} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] {a d p₀ : ℝ} {δ : ι → ℝ}
    {L : (i : ι) → Ω i → ℝ → ℝ} {S : (i : ι) → Ω i → ℝ} {W : ι → ℝ}
    (hp₀ : p₀ ∈ Set.Icc a d) (hδ : ∀ᶠ i in l, 0 < δ i)
    (hcont : ∀ i ω, ContinuousOn (L i ω) (Set.Icc a d))
    (hmeas_L : ∀ i, ∀ p ∈ Set.Icc a d, Measurable (fun ω ↦ L i ω p))
    (hmeas_S : ∀ i, Measurable (S i))
    (hint : ∀ b : ℝ, 0 < b → ∀ᶠ i in l,
      Integrable (fun ω ↦ sSup ((fun p ↦
        |L i ω p - ulaqQuadratic (L i ω p₀) p₀ (S i ω) (W i) p|) ''
          Set.Icc (max a (p₀ - b / δ i)) (min d (p₀ + b / δ i)))) (P i))
    (htend : ∀ b : ℝ, 0 < b →
      Tendsto (fun i ↦ ∫ ω, sSup ((fun p ↦
        |L i ω p - ulaqQuadratic (L i ω p₀) p₀ (S i ω) (W i) p|) ''
          Set.Icc (max a (p₀ - b / δ i)) (min d (p₀ + b / δ i))) ∂(P i)) l (𝓝 0)) :
    IsULAQOn l P (Set.Icc a d) δ L p₀ S W := by
  intro b hb
  have had : a ≤ d := hp₀.1.trans hp₀.2
  let rem (i : ι) (ω : Ω i) (p : ℝ) : ℝ :=
    |L i ω p - ulaqQuadratic (L i ω p₀) p₀ (S i ω) (W i) p|
  have hrem_cont (i : ι) (ω : Ω i) : ContinuousOn (rem i ω) (Set.Icc a d) := by
    refine ((hcont i ω).sub ?_).norm
    have hq : Continuous (ulaqQuadratic (L i ω p₀) p₀ (S i ω) (W i)) := by
      unfold ulaqQuadratic; fun_prop
    exact hq.continuousOn
  have hrem_meas (i : ι) (p : ℝ) (hp : p ∈ Set.Icc a d) : Measurable (fun ω ↦ rem i ω p) := by
    refine ((hmeas_L i p hp).sub ?_).norm
    unfold ulaqQuadratic
    exact ((hmeas_L i p₀ hp₀).add (measurable_const.mul (hmeas_S i))).add measurable_const
  let lo (i : ι) : ℝ := max a (p₀ - b / δ i)
  let hi (i : ι) : ℝ := min d (p₀ + b / δ i)
  let η (i : ι) (ω : Ω i) : ℝ :=
    if 0 < δ i then sSup (rem i ω '' Set.Icc (lo i) (hi i))
    else sSup (rem i ω '' Set.Icc a d)
  have hp₀_loc {i : ι} (hδi : 0 < δ i) : p₀ ∈ Set.Icc (lo i) (hi i) := by
    have hdiv : 0 < b / δ i := div_pos hb hδi
    exact ⟨max_le hp₀.1 (by linarith), le_min hp₀.2 (by linarith)⟩
  have hsub_loc (i : ι) : Set.Icc (lo i) (hi i) ⊆ Set.Icc a d :=
    fun _ hp ↦ ⟨(le_max_left _ _).trans hp.1, hp.2.trans (min_le_left _ _)⟩
  have hη_meas (i : ι) : Measurable (η i) := by
    by_cases hδi : 0 < δ i
    · simp_rw [η, ite_eq_left hδi]
      exact measurable_sSup_image_Icc ((hp₀_loc hδi).1.trans (hp₀_loc hδi).2)
        (fun ω ↦ (hrem_cont i ω).mono (hsub_loc i)) fun p hp ↦ hrem_meas i p (hsub_loc i hp)
    · simp_rw [η, ite_eq_right hδi]
      exact measurable_sSup_image_Icc had (hrem_cont i) (hrem_meas i)
  have hη_nn (i : ι) (ω : Ω i) : 0 ≤ η i ω := by
    have hrem0 : rem i ω p₀ = 0 := by simp [rem]
    dsimp only [η]; split_ifs with hδi
    · rw [← hrem0]
      exact le_csSup
        (isCompact_Icc.image_of_continuousOn ((hrem_cont i ω).mono (hsub_loc i))).bddAbove
        ⟨p₀, hp₀_loc hδi, rfl⟩
    · rw [← hrem0]
      exact le_csSup (isCompact_Icc.image_of_continuousOn (hrem_cont i ω)).bddAbove ⟨p₀, hp₀, rfl⟩
  have hη_bd (i : ι) (ω : Ω i) (p : ℝ) (hp : p ∈ Set.Icc a d)
      (hbp : |δ i * (p - p₀)| ≤ b) : rem i ω p ≤ η i ω := by
    dsimp only [η]; split_ifs with hδi
    · rw [abs_mul, abs_of_pos hδi] at hbp
      have hp_abs : |p - p₀| ≤ b / δ i := (le_div_iff₀' hδi).mpr hbp
      have hp_loc : p ∈ Set.Icc (lo i) (hi i) :=
        ⟨max_le hp.1 (by linarith [(abs_le.mp hp_abs).1]),
          le_min hp.2 (by linarith [(abs_le.mp hp_abs).2])⟩
      exact le_csSup
        (isCompact_Icc.image_of_continuousOn ((hrem_cont i ω).mono (hsub_loc i))).bddAbove
        ⟨p, hp_loc, rfl⟩
    · exact le_csSup (isCompact_Icc.image_of_continuousOn (hrem_cont i ω)).bddAbove ⟨p, hp, rfl⟩
  refine ⟨η, hη_meas, hη_nn, fun c hc ↦ ?_, hη_bd⟩
  have h_div : Tendsto (fun i ↦
      (∫ ω, sSup (rem i ω '' Set.Icc (lo i) (hi i)) ∂(P i)) / c) l (𝓝 0) := by
    simpa only [zero_div] using (htend b hb).div_const c
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_div
  filter_upwards [hδ, hint b hb] with i hδi hint_i
  have hη_eq : η i = fun ω ↦ sSup (rem i ω '' Set.Icc (lo i) (hi i)) := by
    funext ω; exact ite_eq_left hδi
  have hA_meas : MeasurableSet {ω | c ≤ η i ω} := measurableSet_Ici.preimage (hη_meas i)
  have hint_η : Integrable (η i) (P i) := hη_eq.symm ▸ hint_i
  refine (le_div_iff₀' hc).mpr ?_
  calc
    c * (P i).real {ω | c ≤ η i ω}
        = ∫ _ in {ω | c ≤ η i ω}, c ∂(P i) := by simp [integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in {ω | c ≤ η i ω}, η i ω ∂(P i) :=
          setIntegral_mono_on integrableOn_const hint_η.integrableOn hA_meas fun _ hω ↦ hω
    _ ≤ ∫ ω, η i ω ∂(P i) := setIntegral_le_integral hint_η (ae_of_all _ (hη_nn i))
    _ = ∫ ω, sSup (rem i ω '' Set.Icc (lo i) (hi i)) ∂(P i) := by rw [hη_eq]

/-- **Origin loss tightness** (Koul's condition `(a.2)`): `|L i ω p₀| = O_P(1)` along `l`. -/
def IsTightOriginLoss (l : Filter ι) (P : (i : ι) → Measure (Ω i))
    (L : (i : ι) → Ω i → ℝ → ℝ) (p₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ z : ℝ, 0 < z ∧
    ∀ᶠ i in l, 1 - ε ≤ (P i).real {ω | |L i ω p₀| ≤ z}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsTightOriginLoss`. -/
theorem isTightOriginLoss_def (l : Filter ι) (P : (i : ι) → Measure (Ω i))
    (L : (i : ι) → Ω i → ℝ → ℝ) (p₀ : ℝ) :
    IsTightOriginLoss l P L p₀ =
      ∀ ε : ℝ, 0 < ε → ∃ z : ℝ, 0 < z ∧
        ∀ᶠ i in l, 1 - ε ≤ (P i).real {ω | |L i ω p₀| ≤ z} := by
  rfl

/-- Equivalence unfolding of `PaperLib.ProbabilityTheory.IsTightOriginLoss`. -/
theorem isTightOriginLoss_iff {l : Filter ι} {P : (i : ι) → Measure (Ω i)}
    {L : (i : ι) → Ω i → ℝ → ℝ} {p₀ : ℝ} :
    IsTightOriginLoss l P L p₀ ↔
      ∀ ε : ℝ, 0 < ε → ∃ z : ℝ, 0 < z ∧
        ∀ᶠ i in l, 1 - ε ≤ (P i).real {ω | |L i ω p₀| ≤ z} := by
  rfl

/-- **Outer-shell loss coercivity** (Koul's condition `(a.3)`): for every `ε > 0` and `c > 0`,
there exists `b > 0` such that eventually along `l`, with `(P i).real`-probability at least
`1 - ε`, the outer shell `{p ∈ Θ | b < δ i * |p - p₀|}` is nonempty and the greatest lower bound
of `|L i ω p|` over that shell exceeds `c`. -/
def IsOuterCoerciveLoss (l : Filter ι) (P : (i : ι) → Measure (Ω i)) (Θ : Set ℝ) (δ : ι → ℝ)
    (L : (i : ι) → Ω i → ℝ → ℝ) (p₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → ∃ b : ℝ, 0 < b ∧
    ∀ᶠ i in l, 1 - ε ≤ (P i).real {ω |
      {p ∈ Θ | b < δ i * |p - p₀|}.Nonempty ∧
      c < sInf ((fun p ↦ |L i ω p|) '' {p ∈ Θ | b < δ i * |p - p₀|})}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsOuterCoerciveLoss`. -/
theorem isOuterCoerciveLoss_def (l : Filter ι) (P : (i : ι) → Measure (Ω i)) (Θ : Set ℝ)
    (δ : ι → ℝ) (L : (i : ι) → Ω i → ℝ → ℝ) (p₀ : ℝ) :
    IsOuterCoerciveLoss l P Θ δ L p₀ =
      ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → ∃ b : ℝ, 0 < b ∧
        ∀ᶠ i in l, 1 - ε ≤ (P i).real {ω |
          {p ∈ Θ | b < δ i * |p - p₀|}.Nonempty ∧
          c < sInf ((fun p ↦ |L i ω p|) '' {p ∈ Θ | b < δ i * |p - p₀|})} := by
  rfl

/-- Equivalence unfolding of `PaperLib.ProbabilityTheory.IsOuterCoerciveLoss`. -/
theorem isOuterCoerciveLoss_iff {l : Filter ι} {P : (i : ι) → Measure (Ω i)} {Θ : Set ℝ}
    {δ : ι → ℝ} {L : (i : ι) → Ω i → ℝ → ℝ} {p₀ : ℝ} :
    IsOuterCoerciveLoss l P Θ δ L p₀ ↔
      ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → ∃ b : ℝ, 0 < b ∧
        ∀ᶠ i in l, 1 - ε ≤ (P i).real {ω |
          {p ∈ Θ | b < δ i * |p - p₀|}.Nonempty ∧
          c < sInf ((fun p ↦ |L i ω p|) '' {p ∈ Θ | b < δ i * |p - p₀|})} := by
  rfl

/-- **Open-versus-closed interval outer-coercivity equivalence**: when `a < p₀ < d`, `δ i → +∞`
along `l`, and `p ↦ L i ω p` is continuous on `Set.Icc a d`, outer-shell coercivity on
`Set.Icc a d` is equivalent to outer-shell coercivity on `Set.Ioo a d`. -/
theorem isOuterCoerciveLoss_Icc_iff_Ioo {l : Filter ι} {P : (i : ι) → Measure (Ω i)}
    {a d p₀ : ℝ} {δ : ι → ℝ} {L : (i : ι) → Ω i → ℝ → ℝ} (ha : a < p₀) (hd : p₀ < d)
    (hδ_top : Tendsto δ l atTop)
    (hcont : ∀ i ω, ContinuousOn (L i ω) (Set.Icc a d)) :
    IsOuterCoerciveLoss l P (Set.Icc a d) δ L p₀ ↔
      IsOuterCoerciveLoss l P (Set.Ioo a d) δ L p₀ := by
  have hr₀ : 0 < min (p₀ - a) (d - p₀) := lt_min (sub_pos.mpr ha) (sub_pos.mpr hd)
  have h_event_eq (b : ℝ) (hb : 0 < b) (c : ℝ) :
      ∀ᶠ i in l,
        {ω | {p ∈ Set.Icc a d | b < δ i * |p - p₀|}.Nonempty ∧
            c < sInf ((fun p ↦ |L i ω p|) '' {p ∈ Set.Icc a d | b < δ i * |p - p₀|})} =
          {ω | {p ∈ Set.Ioo a d | b < δ i * |p - p₀|}.Nonempty ∧
            c < sInf ((fun p ↦ |L i ω p|) '' {p ∈ Set.Ioo a d | b < δ i * |p - p₀|})} := by
    filter_upwards [hδ_top.eventually (eventually_gt_atTop 0),
      hδ_top.eventually (eventually_gt_atTop (b / min (p₀ - a) (d - p₀)))] with i hδ_pos hδ_gt
    have hdiv_pos : 0 < b / δ i := div_pos hb hδ_pos
    have hb_lt : b / δ i < min (p₀ - a) (d - p₀) :=
      (div_lt_iff₀ hδ_pos).mpr ((div_lt_iff₀ hr₀).mp hδ_gt |>.trans_eq (mul_comm _ _))
    have ha_lt : a < p₀ - b / δ i := by linarith [hb_lt.trans_le (min_le_left _ _)]
    have hd_gt : p₀ + b / δ i < d := by linarith [hb_lt.trans_le (min_le_right _ _)]
    let S_cc : Set ℝ := {p ∈ Set.Icc a d | b < δ i * |p - p₀|}
    let S_oo : Set ℝ := {p ∈ Set.Ioo a d | b < δ i * |p - p₀|}
    have h_sub : S_oo ⊆ S_cc := fun _ ⟨hp, hbp⟩ ↦ ⟨Set.Ioo_subset_Icc_self hp, hbp⟩
    have h_ne_oo : S_oo.Nonempty := by
      refine ⟨(a + (p₀ - b / δ i)) / 2, ⟨⟨by linarith, by linarith⟩, ?_⟩⟩
      have h1 : b / δ i < |(a + (p₀ - b / δ i)) / 2 - p₀| := by
        rw [abs_of_neg (by linarith)]; linarith
      exact (div_lt_iff₀' hδ_pos).mp h1
    have h_ne_cc : S_cc.Nonempty := h_ne_oo.mono h_sub
    ext ω
    change (S_cc.Nonempty ∧ c < sInf ((fun p ↦ |L i ω p|) '' S_cc)) ↔
      (S_oo.Nonempty ∧ c < sInf ((fun p ↦ |L i ω p|) '' S_oo))
    have h_inf_eq : sInf ((fun p ↦ |L i ω p|) '' S_cc) =
        sInf ((fun p ↦ |L i ω p|) '' S_oo) := by
      let g : ℝ → ℝ := fun p ↦ |L i ω p|
      have hg_cont : ContinuousOn g (Set.Icc a d) := (hcont i ω).norm
      have h_bdd_cc : BddBelow (g '' S_cc) := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩
      have h_bdd_oo : BddBelow (g '' S_oo) := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩
      refine le_antisymm
        (csInf_le_csInf h_bdd_cc (h_ne_oo.image g) (Set.image_mono h_sub))
        (le_csInf (h_ne_cc.image g) ?_)
      rintro _ ⟨p, ⟨hp_Icc, hbp⟩, rfl⟩
      by_cases hp_Ioo : p ∈ Set.Ioo a d
      · exact csInf_le h_bdd_oo ⟨p, ⟨hp_Ioo, hbp⟩, rfl⟩
      · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        obtain ⟨r, hr_pos, hr⟩ := Metric.continuousOn_iff.mp hg_cont p hp_Icc η hη
        have hpa_or_d : p = a ∨ p = d := by
          by_contra! hne
          exact hp_Ioo ⟨lt_of_le_of_ne hp_Icc.1 (Ne.symm hne.1),
            lt_of_le_of_ne hp_Icc.2 hne.2⟩
        rcases hpa_or_d with hpa | hpd
        · let step : ℝ := min (r / 2) ((p₀ - b / δ i - a) / 2)
          have hstep_pos : 0 < step := lt_min (half_pos hr_pos) (by linarith)
          have hstep_le : step ≤ (p₀ - b / δ i - a) / 2 := min_le_right _ _
          let q : ℝ := a + step
          have hq_lt : q < p₀ - b / δ i := by dsimp [q]; linarith
          have hq_oo : q ∈ S_oo := ⟨⟨by dsimp [q]; linarith, by linarith⟩, by
            have h1 : b / δ i < |q - p₀| := by rw [abs_of_neg (by linarith)]; linarith
            exact (div_lt_iff₀' hδ_pos).mp h1⟩
          have hq_dist : dist q p < r := by
            rw [hpa]; dsimp [q]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hstep_pos]
            exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
          have hgq : dist (g q) (g p) < η := hr q (Set.Ioo_subset_Icc_self hq_oo.1) hq_dist
          rw [Real.dist_eq] at hgq
          linarith [csInf_le h_bdd_oo ⟨q, hq_oo, rfl⟩, (abs_lt.mp hgq).2]
        · let step : ℝ := min (r / 2) ((d - (p₀ + b / δ i)) / 2)
          have hstep_pos : 0 < step := lt_min (half_pos hr_pos) (by linarith)
          have hstep_le : step ≤ (d - (p₀ + b / δ i)) / 2 := min_le_right _ _
          let q : ℝ := d - step
          have hq_gt : p₀ + b / δ i < q := by dsimp [q]; linarith
          have hq_oo : q ∈ S_oo := ⟨⟨by linarith, by dsimp [q]; linarith⟩, by
            have h1 : b / δ i < |q - p₀| := by rw [abs_of_pos (by linarith)]; linarith
            exact (div_lt_iff₀' hδ_pos).mp h1⟩
          have hq_dist : dist q p < r := by
            rw [hpd]; dsimp [q]
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hstep_pos]
            exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
          have hgq : dist (g q) (g p) < η := hr q (Set.Ioo_subset_Icc_self hq_oo.1) hq_dist
          rw [Real.dist_eq] at hgq
          linarith [csInf_le h_bdd_oo ⟨q, hq_oo, rfl⟩, (abs_lt.mp hgq).2]
    exact ⟨fun ⟨_, hc⟩ ↦ ⟨h_ne_oo, h_inf_eq ▸ hc⟩, fun ⟨_, hc⟩ ↦ ⟨h_ne_cc, h_inf_eq.symm ▸ hc⟩⟩
  constructor
  · intro h ε hε c hc
    obtain ⟨b, hb, h_ev⟩ := h ε hε c hc
    refine ⟨b, hb, ?_⟩
    filter_upwards [h_ev, h_event_eq b hb c] with i hi heq; rwa [← heq]
  · intro h ε hε c hc
    obtain ⟨b, hb, h_ev⟩ := h ε hε c hc
    refine ⟨b, hb, ?_⟩
    filter_upwards [h_ev, h_event_eq b hb c] with i hi heq; rwa [heq]

/-- `p_hat` is an **approximate minimizer** of `L` on `Θ` along `l` under `P` if `p_hat i ω ∈ Θ`
everywhere and measurable nonnegative tolerances `η i` tending to `0` in `(P i).real`-probability
satisfy `L i ω (p_hat i ω) ≤ L i ω p + η i ω` for all `p ∈ Θ`. -/
def IsApproxMinimizerOn (l : Filter ι) (P : (i : ι) → Measure (Ω i)) (Θ : Set ℝ)
    (L : (i : ι) → Ω i → ℝ → ℝ) (p_hat : (i : ι) → Ω i → ℝ) : Prop :=
  (∀ i ω, p_hat i ω ∈ Θ) ∧
    ∃ η : (i : ι) → Ω i → ℝ, (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
      (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
      ∀ i ω, ∀ p ∈ Θ, L i ω (p_hat i ω) ≤ L i ω p + η i ω

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsApproxMinimizerOn`. -/
theorem isApproxMinimizerOn_def (l : Filter ι) (P : (i : ι) → Measure (Ω i)) (Θ : Set ℝ)
    (L : (i : ι) → Ω i → ℝ → ℝ) (p_hat : (i : ι) → Ω i → ℝ) :
    IsApproxMinimizerOn l P Θ L p_hat =
      ((∀ i ω, p_hat i ω ∈ Θ) ∧
        ∃ η : (i : ι) → Ω i → ℝ, (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
          (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
          ∀ i ω, ∀ p ∈ Θ, L i ω (p_hat i ω) ≤ L i ω p + η i ω) := by
  rfl

/-- Equivalence unfolding of `PaperLib.ProbabilityTheory.IsApproxMinimizerOn`. -/
theorem isApproxMinimizerOn_iff {l : Filter ι} {P : (i : ι) → Measure (Ω i)} {Θ : Set ℝ}
    {L : (i : ι) → Ω i → ℝ → ℝ} {p_hat : (i : ι) → Ω i → ℝ} :
    IsApproxMinimizerOn l P Θ L p_hat ↔
      (∀ i ω, p_hat i ω ∈ Θ) ∧
        ∃ η : (i : ι) → Ω i → ℝ, (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
          (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
          ∀ i ω, ∀ p ∈ Θ, L i ω (p_hat i ω) ≤ L i ω p + η i ω := by
  rfl

/-- Every exact global minimizer `p_hat i ω ∈ Θ` (`IsMinOn (L i ω) Θ (p_hat i ω)`) is an
approximate minimizer with zero tolerance `η = 0`. -/
theorem isApproxMinimizerOn_of_isMinOn (l : Filter ι) (P : (i : ι) → Measure (Ω i))
    {Θ : Set ℝ} {L : (i : ι) → Ω i → ℝ → ℝ} {p_hat : (i : ι) → Ω i → ℝ}
    (hp_hat : ∀ i ω, p_hat i ω ∈ Θ) (hmin : ∀ i ω, IsMinOn (L i ω) Θ (p_hat i ω)) :
    IsApproxMinimizerOn l P Θ L p_hat :=
  ⟨hp_hat, fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl,
    fun _ hc ↦ tendsto_measureReal_zero_envelope l P (fun _ _ ↦ 0) (fun _ _ ↦ rfl) hc,
    fun i ω _ hp ↦ by simpa using hmin i ω hp⟩

/-- For continuous criteria on `Set.Icc a b` (`a ≤ b`), `leftmostMinimizerOn a b (L i ω)` is an
approximate (in fact exact) minimizer on `Set.Icc a b`. -/
theorem isApproxMinimizerOn_leftmostMinimizerOn (l : Filter ι) (P : (i : ι) → Measure (Ω i))
    {a b : ℝ} {L : (i : ι) → Ω i → ℝ → ℝ} (hab : a ≤ b)
    (hcont : ∀ i ω, ContinuousOn (L i ω) (Set.Icc a b)) :
    IsApproxMinimizerOn l P (Set.Icc a b) L (fun i ω ↦ leftmostMinimizerOn a b (L i ω)) :=
  isApproxMinimizerOn_of_isMinOn l P
    (fun i ω ↦ leftmostMinimizerOn_mem_Icc hab (hcont i ω))
    fun i ω ↦ isMinOn_Icc_leftmostMinimizerOn hab (hcont i ω)

end ULAQPredicates

/-! ### 4. Rate Tightness, Koul's ULAQ Bahadur Linearization, and Asymptotic Normality -/

section MainTheorems

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **`δ i`-rate tightness under origin tightness and outer-shell coercivity**: for nonnegative
losses `0 ≤ L i ω p` on `Θ` with `p₀ ∈ Θ`, `(P i)`-a.e. measurable `L i · p₀`, tight origin loss,
outer-shell coercivity, and approximate minimizer `p_hat` on `Θ`, one has
`δ i * |p_hat i ω - p₀| = O_P(1)` along `l`. -/
theorem exists_eventually_measureReal_mul_abs_sub_le_of_ulaq
    {l : Filter ι} {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Θ : Set ℝ} {δ : ι → ℝ} {L : (i : ι) → Ω i → ℝ → ℝ} {p₀ : ℝ} {p_hat : (i : ι) → Ω i → ℝ}
    (hp₀ : p₀ ∈ Θ) (hL_nonneg : ∀ i ω, ∀ p ∈ Θ, 0 ≤ L i ω p)
    (hL₀_meas : ∀ i, AEMeasurable (fun ω ↦ L i ω p₀) (P i))
    (htight : IsTightOriginLoss l P L p₀)
    (hcoerc : IsOuterCoerciveLoss l P Θ δ L p₀)
    (hmin : IsApproxMinimizerOn l P Θ L p_hat)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in l, 1 - ε ≤ (P i).real {ω | δ i * |p_hat i ω - p₀| ≤ b} := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨z, hz_pos, hz_ev⟩ := htight (ε / 3) hε3
  obtain ⟨hp_hat_mem, η_min, _, _, hη_tend, hη_min⟩ := hmin
  obtain ⟨b, hb_pos, hb_ev⟩ := hcoerc (ε / 3) hε3 (z + 1) (by positivity)
  refine ⟨b, hb_pos, ?_⟩
  filter_upwards [hz_ev, (hη_tend 1 zero_lt_one).eventually (gt_mem_nhds hε3), hb_ev]
    with i hE₁ hE₂_lt hE₃
  let E₁ : Set (Ω i) := {ω | |L i ω p₀| ≤ z}
  let E₂ : Set (Ω i) := {ω | η_min i ω < 1}
  let E₃ : Set (Ω i) := {ω |
    {p ∈ Θ | b < δ i * |p - p₀|}.Nonempty ∧
    z + 1 < sInf ((fun p ↦ |L i ω p|) '' {p ∈ Θ | b < δ i * |p - p₀|})}
  let G : Set (Ω i) := {ω | δ i * |p_hat i ω - p₀| ≤ b}
  have hE₁_compl : (P i).real E₁ᶜ ≤ ε / 3 :=
    probReal_compl_le ((hL₀_meas i).norm.nullMeasurable measurableSet_Iic) hE₁
  have hE₂_compl : (P i).real E₂ᶜ ≤ ε / 3 := by
    have h_eq : E₂ᶜ = {ω | 1 ≤ η_min i ω} := by ext ω; simp [E₂, not_lt]
    rw [h_eq]; exact hE₂_lt.le
  have hsub : E₃ ⊆ (G ∪ E₁ᶜ) ∪ E₂ᶜ := by
    intro ω hω₃
    by_cases hω₁ : ω ∈ E₁
    · by_cases hω₂ : ω ∈ E₂
      · refine Or.inl (Or.inl ?_)
        change δ i * |p_hat i ω - p₀| ≤ b
        by_contra! hgt
        have h_in_shell : p_hat i ω ∈ {p ∈ Θ | b < δ i * |p - p₀|} := ⟨hp_hat_mem i ω, hgt⟩
        have h_bdd : BddBelow ((fun p ↦ |L i ω p|) '' {p ∈ Θ | b < δ i * |p - p₀|}) :=
          ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩
        have h_lo : z + 1 < |L i ω (p_hat i ω)| :=
          hω₃.2.trans_le (csInf_le h_bdd ⟨p_hat i ω, h_in_shell, rfl⟩)
        have h_hi : |L i ω (p_hat i ω)| < z + 1 := by
          rw [abs_of_nonneg (hL_nonneg i ω (p_hat i ω) (hp_hat_mem i ω))]
          have hL0 : L i ω p₀ ≤ z := (le_abs_self _).trans hω₁
          have hη1 : η_min i ω < 1 := hω₂
          linarith [hη_min i ω p₀ hp₀]
        exact h_lo.not_gt h_hi
      · exact Or.inr hω₂
    · exact Or.inl (Or.inr hω₁)
  have h_un : 1 - ε / 3 ≤ (P i).real G + (P i).real E₁ᶜ + (P i).real E₂ᶜ :=
    hE₃.trans <| (measureReal_mono hsub).trans <|
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  linarith

private theorem tendsto_measureReal_ulaq_bahadur_aux
    {l : Filter ι} {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Θ : Set ℝ} {δ : ι → ℝ} {L : (i : ι) → Ω i → ℝ → ℝ} {p₀ : ℝ}
    {S : (i : ι) → Ω i → ℝ} {W : ι → ℝ} {p_hat : (i : ι) → Ω i → ℝ}
    (hp₀ : p₀ ∈ interior Θ) (hδ_top : Tendsto δ l atTop)
    (hL_nonneg : ∀ i ω, ∀ p ∈ Θ, 0 ≤ L i ω p)
    (hL₀_meas : ∀ i, AEMeasurable (fun ω ↦ L i ω p₀) (P i))
    (hulaq : IsULAQOn l P Θ δ L p₀ S W)
    (htight : IsTightOriginLoss l P L p₀)
    (hcoerc : IsOuterCoerciveLoss l P Θ δ L p₀)
    (hmin : IsApproxMinimizerOn l P Θ L p_hat)
    (hS_tight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ i in l, 1 - ε ≤ (P i).real {ω | |(δ i)⁻¹ * S i ω| ≤ M})
    (hW_pos : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i in l, γ ≤ (δ i)⁻¹ ^ 2 * W i)
    (hp_hat_meas : ∀ i, AEMeasurable (p_hat i) (P i))
    (hS_scaled_meas : ∀ i, AEMeasurable (fun ω ↦ (δ i)⁻¹ * S i ω) (P i)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun i ↦ (P i).real
          {ω | ε ≤ |δ i * (p_hat i ω - p₀) - (-(((δ i)⁻¹ ^ 2 * W i)⁻¹ * ((δ i)⁻¹ * S i ω)))|})
        l (𝓝 0) := by
  intro ε hε
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  obtain ⟨γ, hγ_pos, hγ_ev⟩ := hW_pos
  rw [Metric.tendsto_nhds]
  intro α hα
  have hα4 : 0 < α / 4 := by positivity
  obtain ⟨b₁, hb₁_pos, hb₁_ev⟩ := exists_eventually_measureReal_mul_abs_sub_le_of_ulaq
    (interior_subset hp₀) hL_nonneg hL₀_meas htight hcoerc hmin hα4
  rcases hmin with ⟨hp_hat_mem, η_min, _, _, hη_min_tend, hη_min_bd⟩
  obtain ⟨M, hM_pos, hM_ev⟩ := hS_tight (α / 4) hα4
  let b : ℝ := max b₁ (M / γ)
  have hb_pos : 0 < b := lt_max_of_lt_left hb₁_pos
  obtain ⟨η_ulaq, _, _, hη_ulaq_tend, hη_ulaq_bd⟩ := hulaq b hb_pos
  let τ : ℝ := γ * ε ^ 2 / 6
  have hτ_pos : 0 < τ := by positivity
  filter_upwards [hδ_top.eventually (eventually_gt_atTop 0),
    hδ_top.eventually (eventually_gt_atTop (b / r₀)),
    hγ_ev, hb₁_ev, hM_ev,
    (hη_ulaq_tend τ hτ_pos).eventually (gt_mem_nhds hα4),
    (hη_min_tend τ hτ_pos).eventually (gt_mem_nhds hα4)]
    with i hδ_pos hδ_r₀ hγ_i hb₁_i hM_i hη_ulaq_i hη_min_i
  have hb_div_lt : b / δ i < r₀ :=
    (div_lt_iff₀ hδ_pos).mpr ((div_lt_iff₀ hr₀_pos).mp hδ_r₀ |>.trans_eq (mul_comm _ _))
  have hW_i_pos : 0 < W i :=
    pos_of_mul_pos_right (hγ_pos.trans_le hγ_i) (sq_nonneg _)
  let G₁ : Set (Ω i) := {ω | δ i * |p_hat i ω - p₀| ≤ b₁}
  let G₂ : Set (Ω i) := {ω | |(δ i)⁻¹ * S i ω| ≤ M}
  let G₃ : Set (Ω i) := {ω | η_ulaq i ω < τ}
  let G₄ : Set (Ω i) := {ω | η_min i ω < τ}
  let Bad : Set (Ω i) :=
    {ω | ε ≤ |δ i * (p_hat i ω - p₀) - (-(((δ i)⁻¹ ^ 2 * W i)⁻¹ * ((δ i)⁻¹ * S i ω)))|}
  have hG₁_compl : (P i).real G₁ᶜ ≤ α / 4 := probReal_compl_le
    ((aemeasurable_const.mul ((hp_hat_meas i).sub_const p₀).norm).nullMeasurable measurableSet_Iic)
    hb₁_i
  have hG₂_compl : (P i).real G₂ᶜ ≤ α / 4 :=
    probReal_compl_le ((hS_scaled_meas i).norm.nullMeasurable measurableSet_Iic) hM_i
  have hG₃_compl : (P i).real G₃ᶜ < α / 4 := by
    have h_eq : G₃ᶜ = {ω | τ ≤ η_ulaq i ω} := by ext ω; simp [G₃, not_lt]
    rwa [h_eq]
  have hG₄_compl : (P i).real G₄ᶜ < α / 4 := by
    have h_eq : G₄ᶜ = {ω | τ ≤ η_min i ω} := by ext ω; simp [G₄, not_lt]
    rwa [h_eq]
  have hBad_sub : Bad ⊆ ((G₁ᶜ ∪ G₂ᶜ) ∪ G₃ᶜ) ∪ G₄ᶜ := by
    intro ω hω_bad
    by_cases h₁ : ω ∈ G₁
    · by_cases h₂ : ω ∈ G₂
      · by_cases h₃ : ω ∈ G₃
        · by_cases h₄ : ω ∈ G₄
          · exfalso
            let p_star : ℝ := p₀ - S i ω / W i
            have h_lin : δ i * (p_star - p₀) =
                -(((δ i)⁻¹ ^ 2 * W i)⁻¹ * ((δ i)⁻¹ * S i ω)) := by
              dsimp only [p_star]; field_simp [hδ_pos.ne', hW_i_pos.ne']; ring
            have hp_star_scaled : δ i * |p_star - p₀| ≤ b := by
              have h_abs : |δ i * (p_star - p₀)| ≤ M / γ := by
                rw [h_lin, abs_neg, abs_mul, abs_inv, abs_of_pos (hγ_pos.trans_le hγ_i)]
                calc
                  ((δ i)⁻¹ ^ 2 * W i)⁻¹ * |(δ i)⁻¹ * S i ω|
                      ≤ γ⁻¹ * M := mul_le_mul (inv_anti₀ hγ_pos hγ_i) h₂ (abs_nonneg _)
                        (inv_nonneg.mpr hγ_pos.le)
                  _ = M / γ := by rw [inv_mul_eq_div]
              rw [abs_mul, abs_of_pos hδ_pos] at h_abs
              exact h_abs.trans (le_max_right _ _)
            have hp_star_dist : |p_star - p₀| ≤ b / δ i :=
              (le_div_iff₀' hδ_pos).mpr hp_star_scaled
            have hp_star_mem : p_star ∈ Θ := hr₀_ball <| by
              rw [Metric.mem_ball, Real.dist_eq]; exact hp_star_dist.trans_lt hb_div_lt
            have hp_hat_dist : |p_hat i ω - p₀| ≤ b / δ i :=
              (le_div_iff₀' hδ_pos).mpr (h₁.trans (le_max_left _ _))
            have h_pert := sq_sub_minimizer_le_of_ulaq_approx hW_i_pos hp_star_mem hp_star_dist
              (hp_hat_mem i ω) hp_hat_dist
              (fun p hp hp_le ↦ hη_ulaq_bd i ω p hp <| by
                rw [abs_mul, abs_of_pos hδ_pos]; exact (le_div_iff₀' hδ_pos).mp hp_le)
              (hη_min_bd i ω p_star hp_star_mem)
            have h_pert_div : W i * (p_hat i ω - p_star) ^ 2 / 2 ≤
                2 * η_ulaq i ω + η_min i ω := by
              calc
                W i * (p_hat i ω - p_star) ^ 2 / 2
                    = 2⁻¹ * W i * (p_hat i ω - p_star) ^ 2 := by ring
                _ ≤ 2 * η_ulaq i ω + η_min i ω := h_pert
            have h_sum_lt : 2 * η_ulaq i ω + η_min i ω < γ * ε ^ 2 / 2 := by
              have h₃' : η_ulaq i ω < γ * ε ^ 2 / 6 := h₃
              have h₄' : η_min i ω < γ * ε ^ 2 / 6 := h₄
              linarith
            have h_curv : γ * (δ i * (p_hat i ω - p_star)) ^ 2 / 2 ≤
                W i * (p_hat i ω - p_star) ^ 2 / 2 := by
              have h_id : ((δ i)⁻¹ ^ 2 * W i) * (δ i * (p_hat i ω - p_star)) ^ 2 / 2 =
                  W i * (p_hat i ω - p_star) ^ 2 / 2 := by
                field_simp [hδ_pos.ne']
              rw [← h_id]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hγ_i (sq_nonneg _)) zero_le_two
            have h_sq_lt : (δ i * (p_hat i ω - p_star)) ^ 2 < ε ^ 2 := by
              have h_lt := h_curv.trans_lt (h_pert_div.trans_lt h_sum_lt)
              nlinarith
            have h_abs_lt : |δ i * (p_hat i ω - p_star)| < ε := by
              simpa only [abs_of_pos hε] using sq_lt_sq.mp h_sq_lt
            have h_diff : δ i * (p_hat i ω - p_star) =
                δ i * (p_hat i ω - p₀) - (-(((δ i)⁻¹ ^ 2 * W i)⁻¹ * ((δ i)⁻¹ * S i ω))) := by
              rw [← h_lin]; ring
            rw [h_diff] at h_abs_lt
            exact not_le_of_gt h_abs_lt hω_bad
          · exact Or.inr h₄
        · exact Or.inl (Or.inr h₃)
      · exact Or.inl (Or.inl (Or.inr h₂))
    · exact Or.inl (Or.inl (Or.inl h₁))
  have hBad_lt : (P i).real Bad < α := by
    calc
      (P i).real Bad
          ≤ (P i).real (((G₁ᶜ ∪ G₂ᶜ) ∪ G₃ᶜ) ∪ G₄ᶜ) := measureReal_mono hBad_sub
      _ ≤ (P i).real ((G₁ᶜ ∪ G₂ᶜ) ∪ G₃ᶜ) + (P i).real G₄ᶜ := measureReal_union_le _ _
      _ ≤ (P i).real (G₁ᶜ ∪ G₂ᶜ) + (P i).real G₃ᶜ + (P i).real G₄ᶜ :=
            add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (P i).real G₁ᶜ + (P i).real G₂ᶜ + (P i).real G₃ᶜ + (P i).real G₄ᶜ :=
            add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
      _ < α := by linarith
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hBad_lt

/-- **Koul's ULAQ Bahadur asymptotic linearization** (Koul 2002, Theorem 5.4.1): when
`p₀ ∈ interior Θ`, `δ i → +∞`, `0 ≤ L i ω p` on `Θ`, `L` satisfies `IsULAQOn`,
`IsTightOriginLoss`, and `IsOuterCoerciveLoss` around `p₀`, `p_hat` is an approximate minimizer on
`Θ`, `(δ i)⁻¹ * S i = O_P(1)`, and `γ ≤ (δ i)⁻¹ ^ 2 * W i` eventually for some `γ > 0`, one has
`δ i * (p_hat i ω - p₀) = -(((δ i)⁻¹ ^ 2 * W i)⁻¹ * ((δ i)⁻¹ * S i ω)) + o_P(1)` along `l`. -/
theorem tendsto_measureReal_ulaq_bahadur
    {l : Filter ι} {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Θ : Set ℝ} {δ : ι → ℝ} {L : (i : ι) → Ω i → ℝ → ℝ} {p₀ : ℝ}
    {S : (i : ι) → Ω i → ℝ} {W : ι → ℝ} {p_hat : (i : ι) → Ω i → ℝ}
    (hp₀ : p₀ ∈ interior Θ) (hδ_top : Tendsto δ l atTop)
    (hL_nonneg : ∀ i ω, ∀ p ∈ Θ, 0 ≤ L i ω p)
    (hL₀_meas : ∀ i, AEMeasurable (fun ω ↦ L i ω p₀) (P i))
    (hulaq : IsULAQOn l P Θ δ L p₀ S W)
    (htight : IsTightOriginLoss l P L p₀)
    (hcoerc : IsOuterCoerciveLoss l P Θ δ L p₀)
    (hmin : IsApproxMinimizerOn l P Θ L p_hat)
    (hS_tight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ i in l, 1 - ε ≤ (P i).real {ω | |(δ i)⁻¹ * S i ω| ≤ M})
    (hW_pos : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i in l, γ ≤ (δ i)⁻¹ ^ 2 * W i)
    (hp_hat_meas : ∀ i, AEMeasurable (p_hat i) (P i))
    (hS_meas : ∀ i, AEMeasurable (S i) (P i)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun i ↦ (P i).real
          {ω | ε ≤ |δ i * (p_hat i ω - p₀) - (-(((δ i)⁻¹ ^ 2 * W i)⁻¹ * ((δ i)⁻¹ * S i ω)))|})
        l (𝓝 0) :=
  tendsto_measureReal_ulaq_bahadur_aux hp₀ hδ_top hL_nonneg hL₀_meas hulaq htight hcoerc hmin
    hS_tight hW_pos hp_hat_meas fun i ↦ aemeasurable_const.mul (hS_meas i)

/-- **Asymptotic Gaussianity of ULAQ minimum-distance estimators**: along a countably generated
filter `l`, if `(δ i)⁻¹ ^ 2 * W i → Γ > 0`, `(δ i)⁻¹ * S i` converges in distribution to a
centered Gaussian `Z₀` with law `gaussianReal 0 v`, and `Z` has law
`gaussianReal 0 (v / Γ ^ 2)`, then `δ i * (p_hat i ω - p₀)` converges in distribution to `Z`. -/
theorem tendstoInDistribution_ulaq_gaussianReal
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {l : Filter ι} [l.IsCountablyGenerated]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ : Set ℝ} {δ : ι → ℝ} {L : (i : ι) → Ω i → ℝ → ℝ} {p₀ Γ : ℝ} {v : ℝ≥0}
    {S : (i : ι) → Ω i → ℝ} {W : ι → ℝ} {p_hat : (i : ι) → Ω i → ℝ}
    {Z₀ : Ω' → ℝ} {Z : Ω'' → ℝ}
    (hp₀ : p₀ ∈ interior Θ) (hδ_top : Tendsto δ l atTop)
    (hL_nonneg : ∀ i ω, ∀ p ∈ Θ, 0 ≤ L i ω p)
    (hL₀_meas : ∀ i, AEMeasurable (fun ω ↦ L i ω p₀) (P i))
    (hulaq : IsULAQOn l P Θ δ L p₀ S W)
    (htight : IsTightOriginLoss l P L p₀)
    (hcoerc : IsOuterCoerciveLoss l P Θ δ L p₀)
    (hmin : IsApproxMinimizerOn l P Θ L p_hat)
    (hp_hat_meas : ∀ i, AEMeasurable (p_hat i) (P i))
    (hW_lim : Tendsto (fun i ↦ (δ i)⁻¹ ^ 2 * W i) l (𝓝 Γ)) (hΓ : 0 < Γ)
    (hS_dist : TendstoInDistribution (fun i ω ↦ (δ i)⁻¹ * S i ω) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 v) P')
    (hZ : HasLaw Z (gaussianReal 0 ⟨(v : ℝ) / Γ ^ 2, div_nonneg v.2 (sq_nonneg Γ)⟩) P'') :
    TendstoInDistribution (fun i ω ↦ δ i * (p_hat i ω - p₀)) l Z P P'' := by
  have hS_tight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ i in l, 1 - ε ≤ (P i).real {ω | |(δ i)⁻¹ * S i ω| ≤ M} := fun ε hε ↦ by
    obtain ⟨K, hK_one, hK_ev⟩ := hS_dist.exists_eventually_measureReal_norm_ge_lt hε
    refine ⟨K, zero_lt_one.trans_le hK_one, ?_⟩
    filter_upwards [hK_ev] with i hi
    have h_nm : NullMeasurableSet {ω | K ≤ ‖(δ i)⁻¹ * S i ω‖} (P i) :=
      (hS_dist.forall_aemeasurable i).norm.nullMeasurable measurableSet_Ici
    have h_compl : 1 - ε ≤ (P i).real {ω | K ≤ ‖(δ i)⁻¹ * S i ω‖}ᶜ := by
      linarith [probReal_add_compl (P i) h_nm]
    refine h_compl.trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.norm_eq_abs, not_le] at hω ⊢
    exact hω.le
  have hW_pos : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i in l, γ ≤ (δ i)⁻¹ ^ 2 * W i :=
    ⟨Γ / 2, half_pos hΓ, (hW_lim.eventually (lt_mem_nhds (half_lt_self hΓ))).mono fun _ h ↦ h.le⟩
  have h_bahadur := tendsto_measureReal_ulaq_bahadur_aux hp₀ hδ_top hL_nonneg hL₀_meas hulaq
    htight hcoerc hmin hS_tight hW_pos hp_hat_meas hS_dist.forall_aemeasurable
  have h_scale_tend : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω : Ω i | ε ≤ |(δ i)⁻¹ ^ 2 * W i - Γ|}) l (𝓝 0) :=
    fun ε hε ↦ tendsto_const_nhds.congr' <|
      (hW_lim.eventually (Metric.ball_mem_nhds Γ hε)).mono fun i hi ↦ by
        dsimp only
        rw [Set.eq_empty_of_forall_notMem
          (s := {ω : Ω i | ε ≤ |(δ i)⁻¹ ^ 2 * W i - Γ|})
          fun _ hge ↦ not_lt_of_ge hge (Real.dist_eq ((δ i)⁻¹ ^ 2 * W i) Γ ▸ hi),
          measureReal_empty]
  have h_lin_dist : TendstoInDistribution
      (fun i ω ↦ -(((δ i)⁻¹ ^ 2 * W i)⁻¹ * ((δ i)⁻¹ * S i ω))) l
      (fun ω' ↦ (-Γ⁻¹) * Z₀ ω') P P' := by
    have h_neg := (hS_dist.div_of_tendsto_measure_abs_sub_ge hΓ.ne'
      (fun _ ↦ aemeasurable_const) h_scale_tend).continuous_comp continuous_neg
    convert h_neg using 1
    · ext i ω; dsimp only [Function.comp_apply]; ring
    · ext ω'; dsimp only [Function.comp_apply]; ring
  have h_est_P' : TendstoInDistribution (fun i ω ↦ δ i * (p_hat i ω - p₀)) l
      (fun ω' ↦ (-Γ⁻¹) * Z₀ ω') P P' :=
    tendstoInDistribution_of_tendsto_measure_dist_ge h_lin_dist
      (fun i ↦ aemeasurable_const.mul ((hp_hat_meas i).sub_const p₀))
      fun ε hε ↦ by simpa only [Real.dist_eq] using h_bahadur ε hε
  have hZ_lim_law : HasLaw (fun ω' ↦ (-Γ⁻¹) * Z₀ ω')
      (gaussianReal 0 ⟨(v : ℝ) / Γ ^ 2, div_nonneg v.2 (sq_nonneg Γ)⟩) P' := by
    have h_mul := gaussianReal_const_mul hZ₀ (-Γ⁻¹)
    have h_var : NNReal.mk ((-Γ⁻¹) ^ 2) (sq_nonneg _) * v =
        ⟨(v : ℝ) / Γ ^ 2, div_nonneg v.2 (sq_nonneg Γ)⟩ :=
      Subtype.ext (by change (-Γ⁻¹) ^ 2 * (v : ℝ) = (v : ℝ) / Γ ^ 2; ring)
    rwa [mul_zero, h_var] at h_mul
  refine ⟨h_est_P'.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have hlim_eq :
      (⟨P'.map (fun ω' ↦ (-Γ⁻¹) * Z₀ ω'), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P''.map Z, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hZ_lim_law.map_eq.trans hZ.map_eq.symm)
  exact hlim_eq ▸ h_est_P'.tendsto

end MainTheorems

/-! ### 5. Non-Vacuity Interior Gaussian Witness and Boundary-Parameter Sharpness -/

section Witnesses

/-- **Active interior Gaussian ULAQ witness on `Set.Icc 0 1`**: around `p₀ = 1 / 2` in
`interior [0, 1]` under standard normal noise `gaussianReal 0 1` (`v = 1`, `Γ = 2`), there exist
genuinely random scores `S n ω` (`S n 1 ≠ S n 0`), positive rates `δ n → +∞`, curvatures `W n`,
nonnegative losses `L n`, and measurable leftmost minimizers `p_hat n` satisfying every hypothesis
of `PaperLib.ProbabilityTheory.tendstoInDistribution_ulaq_gaussianReal` and converging in
distribution to `gaussianReal 0 (1 / 4)`. -/
private theorem exists_ulaq_gaussianReal_witness :
    ∃ (δ : ℕ → ℝ) (L : ℕ → ℝ → ℝ → ℝ) (S : ℕ → ℝ → ℝ) (W : ℕ → ℝ) (p_hat : ℕ → ℝ → ℝ)
      (Z : ℝ → ℝ),
      (1 / 2 : ℝ) ∈ interior (Set.Icc (0 : ℝ) 1) ∧
      Tendsto δ atTop atTop ∧
      (∀ n, S n 1 ≠ S n 0) ∧
      (∀ n ω, ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L n ω p) ∧
      IsULAQOn atTop (fun _ ↦ (gaussianReal 0 1 : Measure ℝ)) (Set.Icc 0 1) δ L (1 / 2) S W ∧
      IsTightOriginLoss atTop (fun _ ↦ (gaussianReal 0 1 : Measure ℝ)) L (1 / 2) ∧
      IsOuterCoerciveLoss atTop (fun _ ↦ (gaussianReal 0 1 : Measure ℝ))
        (Set.Icc 0 1) δ L (1 / 2) ∧
      IsApproxMinimizerOn atTop (fun _ ↦ (gaussianReal 0 1 : Measure ℝ)) (Set.Icc 0 1) L p_hat ∧
      (∀ n, Measurable (p_hat n)) ∧
      Tendsto (fun n ↦ (δ n)⁻¹ ^ 2 * W n) atTop (𝓝 2) ∧
      TendstoInDistribution (fun n ω ↦ (δ n)⁻¹ * S n ω) atTop (id : ℝ → ℝ)
        (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) ∧
      HasLaw Z (gaussianReal 0 ⟨(1 : ℝ) / 2 ^ 2, div_nonneg zero_le_one (sq_nonneg 2)⟩)
        (gaussianReal 0 1) ∧
      TendstoInDistribution (fun n ω ↦ δ n * (p_hat n ω - 1 / 2)) atTop Z
        (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) := by
  let P : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let δ : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) + 1)
  let L : ℕ → ℝ → ℝ → ℝ := fun n ω p ↦ (δ n * (p - 1 / 2) + 2⁻¹ * ω) ^ 2
  let S : ℕ → ℝ → ℝ := fun n ω ↦ δ n * ω
  let W : ℕ → ℝ := fun n ↦ 2 * ((n : ℝ) + 1)
  let p_hat : ℕ → ℝ → ℝ := fun n ω ↦ leftmostMinimizerOn 0 1 (L n ω)
  let Z : ℝ → ℝ := fun ω ↦ 2⁻¹ * ω
  have hp₀ : (1 / 2 : ℝ) ∈ interior (Set.Icc (0 : ℝ) 1) := by
    rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩
  have hδ_pos (n : ℕ) : 0 < δ n := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq (n : ℕ) : δ n ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hδ_top : Tendsto δ atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hS_rand (n : ℕ) : S n 1 ≠ S n 0 := by dsimp [S]; simpa using (hδ_pos n).ne'
  have hL_nonneg (n : ℕ) (ω p : ℝ) (_ : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ L n ω p := sq_nonneg _
  have hL_cont (n : ℕ) (ω : ℝ) : ContinuousOn (L n ω) (Set.Icc 0 1) := by dsimp [L]; fun_prop
  have hL_meas (n : ℕ) (p : ℝ) (_ : p ∈ Set.Icc (0 : ℝ) 1) : Measurable (fun ω ↦ L n ω p) := by
    dsimp [L]; fun_prop
  have h_quad_eq (n : ℕ) (ω p : ℝ) :
      L n ω p = ulaqQuadratic (L n ω (1 / 2)) (1 / 2) (S n ω) (W n) p := by
    dsimp only [L, S, W, ulaqQuadratic]
    calc
      (δ n * (p - 1 / 2) + 2⁻¹ * ω) ^ 2
          = (δ n * (1 / 2 - 1 / 2) + 2⁻¹ * ω) ^ 2 + (p - 1 / 2) * (δ n * ω) +
              2⁻¹ * (p - 1 / 2) ^ 2 * (2 * δ n ^ 2) := by ring
      _ = (δ n * (1 / 2 - 1 / 2) + 2⁻¹ * ω) ^ 2 + (p - 1 / 2) * (δ n * ω) +
            2⁻¹ * (p - 1 / 2) ^ 2 * (2 * ((n : ℝ) + 1)) := by rw [hδ_sq n]
  have hulaq : IsULAQOn atTop P (Set.Icc 0 1) δ L (1 / 2) S W := fun _ _ ↦
    ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl,
      fun _ hc ↦ tendsto_measureReal_zero_envelope atTop P (fun _ _ ↦ 0) (fun _ _ ↦ rfl) hc,
      fun n ω p _ _ ↦ by rw [h_quad_eq n ω p, sub_self, abs_zero]⟩
  have h_id_dist : TendstoInDistribution (fun _ : ℕ ↦ (id : ℝ → ℝ)) atTop (id : ℝ → ℝ)
      P (gaussianReal 0 1) :=
    ⟨fun _ ↦ aemeasurable_id, aemeasurable_id, tendsto_const_nhds⟩
  have h_tail_compl {K ε : ℝ} {n : ℕ} (hn : (P n).real {ω : ℝ | K ≤ ‖ω‖} < ε) :
      1 - ε ≤ (P n).real {ω : ℝ | K ≤ ‖ω‖}ᶜ := by
    have h_nm : NullMeasurableSet {ω : ℝ | K ≤ ‖ω‖} (P n) :=
      aemeasurable_id.norm.nullMeasurable measurableSet_Ici
    linarith [probReal_add_compl (P n) h_nm]
  have htight : IsTightOriginLoss atTop P L (1 / 2) := fun ε hε ↦ by
    obtain ⟨K, hK_one, hK_ev⟩ := h_id_dist.exists_eventually_measureReal_norm_ge_lt hε
    refine ⟨K ^ 2, by positivity, ?_⟩
    filter_upwards [hK_ev] with n hn
    refine (h_tail_compl hn).trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.norm_eq_abs, not_le] at hω ⊢
    have hL0 : L n ω (1 / 2) = ω ^ 2 / 4 := by dsimp [L]; ring
    rw [hL0, abs_of_nonneg (by positivity)]
    have hsq : ω ^ 2 ≤ K ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ω) hω.le 2
    linarith [sq_nonneg ω]
  have hcoerc : IsOuterCoerciveLoss atTop P (Set.Icc 0 1) δ L (1 / 2) := fun ε hε c hc ↦ by
    obtain ⟨K, hK_one, hK_ev⟩ := h_id_dist.exists_eventually_measureReal_norm_ge_lt hε
    let b : ℝ := K + Real.sqrt c + 1
    refine ⟨b, by positivity, ?_⟩
    filter_upwards [hK_ev, hδ_top.eventually (eventually_gt_atTop (2 * b))] with n hn hδ_2b
    have h_shell_ne : {p ∈ Set.Icc (0 : ℝ) 1 | b < δ n * |p - 1 / 2|}.Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num; linarith⟩
    refine (h_tail_compl hn).trans (measureReal_mono fun ω hω ↦ ⟨h_shell_ne, ?_⟩)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.norm_eq_abs, not_le] at hω
    have h_inf_ge : c + 1 ≤
        sInf ((fun p ↦ |L n ω p|) '' {p ∈ Set.Icc (0 : ℝ) 1 | b < δ n * |p - 1 / 2|}) := by
      refine le_csInf (h_shell_ne.image _) ?_
      rintro _ ⟨p, ⟨_, hbp⟩, rfl⟩
      have h_tri : Real.sqrt c + 1 ≤ |δ n * (p - 1 / 2) + 2⁻¹ * ω| := by
        have h1 : |δ n * (p - 1 / 2)| - |2⁻¹ * ω| ≤ |δ n * (p - 1 / 2) + 2⁻¹ * ω| := by
          simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (δ n * (p - 1 / 2)) (-2⁻¹ * ω)
        rw [abs_mul, abs_of_pos (hδ_pos n), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h1
        have h_half : |ω| / 2 = (2⁻¹ : ℝ) * |ω| := by ring
        dsimp [b] at hbp
        linarith [abs_nonneg ω]
      have h_sq : (Real.sqrt c + 1) ^ 2 ≤ (δ n * (p - 1 / 2) + 2⁻¹ * ω) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h_tri 2
        rwa [sq_abs] at this
      have h_expand : c + 1 ≤ (Real.sqrt c + 1) ^ 2 := by
        nlinarith [Real.sq_sqrt hc.le, Real.sqrt_nonneg c]
      dsimp only [L]; rw [abs_of_nonneg (sq_nonneg _)]; exact h_expand.trans h_sq
    linarith
  have hp_hat_meas (n : ℕ) : Measurable (p_hat n) :=
    measurable_leftmostMinimizerOn zero_le_one (hL_cont n) (hL_meas n)
  have hmin : IsApproxMinimizerOn atTop P (Set.Icc 0 1) L p_hat :=
    isApproxMinimizerOn_leftmostMinimizerOn atTop P zero_le_one hL_cont
  have hW_lim : Tendsto (fun n ↦ (δ n)⁻¹ ^ 2 * W n) atTop (𝓝 2) := by
    have h_eq : (fun n : ℕ ↦ (δ n)⁻¹ ^ 2 * W n) = fun _ ↦ (2 : ℝ) := by
      funext n; dsimp only [W]; rw [inv_pow, hδ_sq n]
      field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    rw [h_eq]; exact tendsto_const_nhds
  have hS_dist : TendstoInDistribution (fun n ω ↦ (δ n)⁻¹ * S n ω) atTop (id : ℝ → ℝ)
      P (gaussianReal 0 1) := by
    have h_eq : (fun (n : ℕ) (ω : ℝ) ↦ (δ n)⁻¹ * S n ω) = fun _ ω ↦ ω := by
      funext n ω; dsimp only [S]; field_simp [(hδ_pos n).ne']
    rw [h_eq]; exact h_id_dist
  have hZ_law : HasLaw Z (gaussianReal 0 ⟨(1 : ℝ) / 2 ^ 2, by positivity⟩) (gaussianReal 0 1) := by
    have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (2⁻¹ : ℝ)
    have hv : NNReal.mk ((2⁻¹ : ℝ) ^ 2) (sq_nonneg _) * 1 =
        ⟨(1 : ℝ) / 2 ^ 2, by positivity⟩ :=
      Subtype.ext (by change (2⁻¹ : ℝ) ^ 2 * 1 = (1 : ℝ) / 2 ^ 2; norm_num)
    rwa [mul_zero, hv] at h
  have h_norm := tendstoInDistribution_ulaq_gaussianReal hp₀ hδ_top hL_nonneg
    (fun n ↦ (hL_meas n (1 / 2) ⟨by norm_num, by norm_num⟩).aemeasurable)
    hulaq htight hcoerc hmin (fun n ↦ (hp_hat_meas n).aemeasurable)
    hW_lim zero_lt_two hS_dist HasLaw.id hZ_law
  exact ⟨δ, L, S, W, p_hat, Z, hp₀, hδ_top, hS_rand, hL_nonneg, hulaq, htight, hcoerc, hmin,
    hp_hat_meas, hW_lim, hS_dist, hZ_law, h_norm⟩

/-- **Chernoff boundary-parameter sharpness counterexample**: on `Θ = Set.Icc 0 1` at the boundary
point `p₀ = 0 ∈ Θ \ interior Θ`, the criterion `L n ω p = 2⁻¹ * n * p ^ 2 + √n * p` (`δ n = √n`,
`S n ω = √n`, `W n = n`) satisfies every hypothesis of
`PaperLib.ProbabilityTheory.tendsto_measureReal_ulaq_bahadur` except `p₀ ∈ interior Θ`, yet its
unique minimizer `p_hat n ω = leftmostMinimizerOn 0 1 (L n ω) = 0` yields
`δ n * (p_hat n ω - 0) = 0`, refuting Bahadur convergence toward
`-(((δ n)⁻¹ ^ 2 * W n)⁻¹ * ((δ n)⁻¹ * S n ω)) = -1`. -/
theorem counterexample_ulaq_boundary_parameter :
    let P : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let δ : ℕ → ℝ := fun n ↦ Real.sqrt n
    let L : ℕ → ℝ → ℝ → ℝ := fun n _ p ↦ 2⁻¹ * (n : ℝ) * p ^ 2 + Real.sqrt n * p
    let S : ℕ → ℝ → ℝ := fun n _ ↦ Real.sqrt n
    let W : ℕ → ℝ := fun n ↦ n
    let p_hat : ℕ → ℝ → ℝ := fun n ω ↦ leftmostMinimizerOn 0 1 (L n ω)
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 : ℝ) ∉ interior (Set.Icc (0 : ℝ) 1) ∧
      Tendsto δ atTop atTop ∧
      (∀ n ω, ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L n ω p) ∧
      IsULAQOn atTop P (Set.Icc 0 1) δ L 0 S W ∧
      IsTightOriginLoss atTop P L 0 ∧
      IsOuterCoerciveLoss atTop P (Set.Icc 0 1) δ L 0 ∧
      IsApproxMinimizerOn atTop P (Set.Icc 0 1) L p_hat ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ n in atTop, 1 - ε ≤ (P n).real {ω | |(δ n)⁻¹ * S n ω| ≤ M}) ∧
      (∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, γ ≤ (δ n)⁻¹ ^ 2 * W n) ∧
      (∀ n ω, p_hat n ω = 0) ∧
      ¬ Tendsto (fun n ↦ (P n).real
          {ω | (1 / 2 : ℝ) ≤
            |δ n * (p_hat n ω - 0) - (-(((δ n)⁻¹ ^ 2 * W n)⁻¹ * ((δ n)⁻¹ * S n ω)))|})
        atTop (𝓝 0) := by
  intro P δ L S W p_hat
  have hp₀_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hp₀_not_int : (0 : ℝ) ∉ interior (Set.Icc (0 : ℝ) 1) := by rw [interior_Icc]; simp
  have hδ_top : Tendsto δ atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hL_nonneg (n : ℕ) (ω p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ L n ω p := by
    dsimp only [L]; exact add_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hp.1)
  have hL_cont (n : ℕ) (ω : ℝ) : ContinuousOn (L n ω) (Set.Icc 0 1) := by dsimp [L]; fun_prop
  have hulaq : IsULAQOn atTop P (Set.Icc 0 1) δ L 0 S W := fun _ _ ↦
    ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl,
      fun _ hc ↦ tendsto_measureReal_zero_envelope atTop P (fun _ _ ↦ 0) (fun _ _ ↦ rfl) hc,
      fun n ω p _ _ ↦ by
        dsimp only [L, S, W, ulaqQuadratic]
        have : (2⁻¹ * (n : ℝ) * p ^ 2 + Real.sqrt n * p) -
            ((2⁻¹ * (n : ℝ) * 0 ^ 2 + Real.sqrt n * 0) + (p - 0) * Real.sqrt n +
              2⁻¹ * (p - 0) ^ 2 * (n : ℝ)) = 0 := by ring
        rw [this, abs_zero]⟩
  have htight : IsTightOriginLoss atTop P L 0 := fun ε hε ↦
    ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ by
      have h_univ : {ω : ℝ | |L n ω 0| ≤ (1 : ℝ)} = Set.univ := by ext ω; simp [L]
      rw [h_univ, probReal_univ]; linarith⟩
  have hcoerc : IsOuterCoerciveLoss atTop P (Set.Icc 0 1) δ L 0 := fun ε hε c hc ↦ by
    refine ⟨c + 1, by positivity, ?_⟩
    filter_upwards [hδ_top.eventually (eventually_gt_atTop (c + 1))] with n hδn
    have h_shell_ne : {p ∈ Set.Icc (0 : ℝ) 1 | c + 1 < δ n * |p - 0|}.Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hδn⟩
    have h_inf : c + 1 ≤
        sInf ((fun p ↦ |L n (0 : ℝ) p|) '' {p ∈ Set.Icc (0 : ℝ) 1 | c + 1 < δ n * |p - 0|}) := by
      refine le_csInf (h_shell_ne.image _) ?_
      rintro _ ⟨p, ⟨hp, hbp⟩, rfl⟩
      rw [sub_zero, abs_of_nonneg hp.1] at hbp
      dsimp only [L, δ] at hbp ⊢
      rw [abs_of_nonneg (add_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hp.1))]
      have h_sq_nn : 0 ≤ (n : ℝ) * p ^ 2 / 2 := by positivity
      have h_eq_term : 2⁻¹ * (n : ℝ) * p ^ 2 = (n : ℝ) * p ^ 2 / 2 := by ring
      linarith
    have h_univ : {ω : ℝ | {p ∈ Set.Icc (0 : ℝ) 1 | c + 1 < δ n * |p - 0|}.Nonempty ∧
        c < sInf ((fun p ↦ |L n ω p|) '' {p ∈ Set.Icc (0 : ℝ) 1 | c + 1 < δ n * |p - 0|})} =
          Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨h_shell_ne, by linarith⟩
    rw [h_univ, probReal_univ]; linarith
  have hmin : IsApproxMinimizerOn atTop P (Set.Icc 0 1) L p_hat :=
    isApproxMinimizerOn_leftmostMinimizerOn atTop P zero_le_one hL_cont
  have hS_tight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, 1 - ε ≤ (P n).real {ω | |(δ n)⁻¹ * S n ω| ≤ M} := fun ε hε ↦
    ⟨1, zero_lt_one, (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have h_univ : {ω : ℝ | |(δ n)⁻¹ * S n ω| ≤ (1 : ℝ)} = Set.univ := by
        ext ω; simp [δ, S, inv_mul_cancel₀ hpos.ne']
      rw [h_univ, probReal_univ]; linarith⟩
  have hW_pos : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, γ ≤ (δ n)⁻¹ ^ 2 * W n :=
    ⟨1, zero_lt_one, (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp only [δ, W]
      rw [inv_pow, Real.sq_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne']⟩
  have hp_hat_zero (n : ℕ) (ω : ℝ) : p_hat n ω = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hL0 : L 0 ω = fun _ ↦ (0 : ℝ) := by funext p; simp [L]
      dsimp only [p_hat]
      rw [hL0, leftmostMinimizerOn_def]
      have h_img : ((fun _ : ℝ ↦ (0 : ℝ)) '' Set.Icc (0 : ℝ) 1) = {0} :=
        Set.Nonempty.image_const (Set.nonempty_Icc.mpr zero_le_one) 0
      rw [h_img, csInf_singleton]
      have h_set : {p ∈ Set.Icc (0 : ℝ) 1 | (0 : ℝ) = 0} = Set.Icc 0 1 := by ext p; simp
      rw [h_set, csInf_Icc zero_le_one]
    · refine leftmostMinimizerOn_eq_of_unique hp₀_mem fun p hp hne ↦ ?_
      have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hne)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      dsimp only [L]
      have h0 : 2⁻¹ * (n : ℝ) * (0 : ℝ) ^ 2 + Real.sqrt n * 0 = 0 := by ring
      rw [h0]; positivity
  have h_not_bahadur : ¬ Tendsto (fun n ↦ (P n).real
      {ω | (1 / 2 : ℝ) ≤
        |δ n * (p_hat n ω - 0) - (-(((δ n)⁻¹ ^ 2 * W n)⁻¹ * ((δ n)⁻¹ * S n ω)))|})
      atTop (𝓝 0) := by
    intro h_tend
    have h_eq_one : ∀ᶠ n in atTop,
        (P n).real {ω | (1 / 2 : ℝ) ≤
          |δ n * (p_hat n ω - 0) - (-(((δ n)⁻¹ ^ 2 * W n)⁻¹ * ((δ n)⁻¹ * S n ω)))|} = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have h_univ : {ω : ℝ | (1 / 2 : ℝ) ≤
          |δ n * (p_hat n ω - 0) - (-(((δ n)⁻¹ ^ 2 * W n)⁻¹ * ((δ n)⁻¹ * S n ω)))|} =
            Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hp_hat_zero n ω, sub_zero, mul_zero,
          δ, S, W, inv_pow, Real.sq_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne',
          inv_mul_cancel₀ hsqrt_pos.ne', inv_one, mul_one, zero_sub, neg_neg, abs_one]
        norm_num
      rw [h_univ, probReal_univ]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (h_tend.congr' h_eq_one))
  exact ⟨hp₀_mem, hp₀_not_int, hδ_top, hL_nonneg, hulaq, htight, hcoerc, hmin, hS_tight, hW_pos,
    hp_hat_zero, h_not_bahadur⟩

end Witnesses

end PaperLib.ProbabilityTheory
