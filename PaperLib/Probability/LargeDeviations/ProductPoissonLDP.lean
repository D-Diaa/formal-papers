module

public import PaperLib.Probability.LargeDeviations.SkellamRate
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Product-Space and Delayed-Poisson Large Deviation Principles

Large-deviation theory on finite product spaces and for continuous-time Poisson point processes
with random sojourn times: automatic exponential tightness from a good-rate LDP on proper metric
spaces, product good rate functions (`∑ i, I i (x i)`), preservation of exponential tightness and
`HasLDP` under finite products `Measure.pi`, continuous-speed product Poisson and Skellam LDPs,
product exponential equivalence, and exponential equivalence and LDP transfer for delayed Poisson
counts with finite mean sojourn time.

## Main declarations

- `ProbabilityTheory.isExponentiallyTight_of_hasLDP_of_isGoodRateFunction`
- `ProbabilityTheory.isGoodRateFunction_pi_sum`
- `ProbabilityTheory.isExponentiallyTight_pi`
- `ProbabilityTheory.hasLDP_pi_of_isExponentiallyTight`
- `ProbabilityTheory.hasLDP_pi_invSpeedReal`
- `ProbabilityTheory.hasLDP_pi_poissonMeasure_invSpeedReal`
- `ProbabilityTheory.hasLDP_pi_skellamMeasure_invSpeedReal`
- `ProbabilityTheory.areExponentiallyEquivalent_pi`
- `ProbabilityTheory.areExponentiallyEquivalent_delayedPoisson_invSpeedReal`
- `ProbabilityTheory.hasLDP_delayedPoisson_invSpeedReal`
- `ProbabilityTheory.hasLDP_pi_delayedPoisson_invSpeedReal`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open TauCeti (nnvolume nnvolume_Icc nnvolume_Iic)
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Private EReal and ENNReal helpers -/

private lemma coe_nnreal_mul_bot_of_pos {e : ℝ≥0} (he : 0 < e) : ((e : ℝ) : EReal) * ⊥ = ⊥ :=
  EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 he))

private lemma limsup_mul_bot_of_eventually_pos {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : ∀ᶠ i in l, 0 < ε i) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ⊥) l = ⊥ := by
  rw [limsup_congr (hε.mono fun _ hi ↦ coe_nnreal_mul_bot_of_pos hi), limsup_const_bot]

private lemma scaled_log_prob_nonpos {X : Type*} [MeasurableSpace X] (e : ℝ≥0) (ν : Measure X)
    [IsProbabilityMeasure ν] (S : Set X) :
    ((e : ℝ) : EReal) * ENNReal.log (ν S) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 e.2) (ENNReal.log_le_zero_iff.2 prob_le_one)

private lemma ennrealLog_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ENNReal.log (∏ i ∈ s, f i) = ∑ i ∈ s, ENNReal.log (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, ENNReal.log_mul_add, ih, Finset.sum_insert ha]

private lemma coe_mul_finset_sum (e : ℝ≥0) {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    ((e : ℝ) : EReal) * (∑ i ∈ s, f i) = ∑ i ∈ s, ((e : ℝ) : EReal) * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha,
      EReal.left_distrib_of_nonneg_of_ne_top (x := ((e : ℝ) : EReal))
        (EReal.coe_nonneg.2 e.2) (EReal.coe_ne_top _) (f a) (∑ i ∈ t, f i),
      ih, Finset.sum_insert ha]

private lemma coe_real_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma neg_coe_ennreal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    -((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ∑ i ∈ s, -(f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, EReal.coe_ennreal_add, EReal.neg_add, sub_eq_add_neg, ih,
      Finset.sum_insert ha]
    · left; exact EReal.coe_ennreal_ne_bot _
    · right; exact EReal.coe_ennreal_ne_bot _

private lemma sum_liminf_le_liminf_sum {ι κ : Type*} {l : Filter κ} (s : Finset ι)
    (u : ι → κ → EReal) :
    ∑ i ∈ s, liminf (u i) l ≤ liminf (fun j ↦ ∑ i ∈ s, u i j) l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_liminf_of_le (h := Eventually.of_forall fun _ ↦ le_rfl)
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    exact (add_le_add_right ih _).trans EReal.le_liminf_add

private lemma limsup_sum_le_sum_limsup_of_nonpos {ι κ : Type*} {l : Filter κ} (s : Finset ι)
    (u : ι → κ → EReal) (hu : ∀ i ∈ s, ∀ j, u i j ≤ 0) :
    limsup (fun j ↦ ∑ i ∈ s, u i j) l ≤ ∑ i ∈ s, limsup (u i) l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact limsup_le_of_le (h := Eventually.of_forall fun _ ↦ le_rfl)
  | @insert a t ha ih =>
    have hua : ∀ j, u a j ≤ 0 := hu a (Finset.mem_insert_self a t)
    have hut : ∀ i ∈ t, ∀ j, u i j ≤ 0 := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hsup_a : limsup (u a) l ≤ 0 := limsup_le_of_le (h := Eventually.of_forall hua)
    have hsup_t : limsup (fun j ↦ ∑ i ∈ t, u i j) l ≤ 0 :=
      limsup_le_of_le (h := Eventually.of_forall fun j ↦ Finset.sum_nonpos fun i hi ↦ hut i hi j)
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    refine (EReal.limsup_add_le ?_ ?_).trans (add_le_add_right (ih hut) _)
    · exact Or.inr (ne_top_of_le_ne_top EReal.zero_ne_top hsup_t)
    · exact Or.inl (ne_top_of_le_ne_top EReal.zero_ne_top hsup_a)

/-! ### 1. Exponential Tightness and Product Rate Functions -/

/-- On a proper pseudometric space, a full large deviation principle with a good rate function
implies exponential tightness whenever the inverse speed `ε` is eventually positive. -/
theorem isExponentiallyTight_of_hasLDP_of_isGoodRateFunction
    {ι X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) (hldp : HasLDP l ε μ I) :
    IsExponentiallyTight l ε μ := by
  rw [isExponentiallyTight_def]
  intro M
  rcases isEmpty_or_nonempty X with _ | hne
  · refine ⟨∅, isCompact_empty, ?_⟩
    have hcompl : (∅ : Set X)ᶜ = ∅ := Set.eq_empty_of_isEmpty _
    simp only [hcompl, measure_empty, ENNReal.log_zero,
      limsup_mul_bot_of_eventually_pos hε_pos, ← EReal.coe_neg]
    exact EReal.bot_lt_coe _
  · obtain ⟨x₀⟩ := hne
    obtain ⟨R, hSR⟩ := (hI.isCompact_sublevel ((M + 1 : ℝ≥0) : ℝ≥0∞)
      ENNReal.coe_ne_top).isBounded.subset_ball x₀
    refine ⟨Metric.closedBall x₀ R, isCompact_closedBall x₀ R, ?_⟩
    let F : Set X := (Metric.ball x₀ R)ᶜ
    have hsub : (Metric.closedBall x₀ R)ᶜ ⊆ F :=
      Set.compl_subset_compl.mpr Metric.ball_subset_closedBall
    have hF_le : ((M + 1 : ℝ≥0) : ℝ≥0∞) ≤ ⨅ y ∈ F, I y := le_iInf₂ fun y hy ↦ by
      by_contra hlt
      exact hy (hSR (lt_of_not_ge hlt).le)
    have hlim_mono :
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x₀ R)ᶜ)) l ≤
          limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l :=
      limsup_le_limsup (Eventually.of_forall fun i ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
          (EReal.coe_nonneg.2 (ε i).2))
    have hlt : -(((M + 1 : ℝ≥0) : ℝ≥0∞) : EReal) < -((M : ℝ) : EReal) := by
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
      push_cast; linarith
    exact (hlim_mono.trans (hldp.upper_bound F Metric.isOpen_ball.isClosed_compl)).trans_lt
      ((EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hF_le)).trans_lt hlt)

/-- The finite sum `(x : ∀ i, X i) ↦ ∑ i, I i (x i)` of good rate functions is a good rate
function on the product topology. -/
theorem isGoodRateFunction_pi_sum
    {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {I : ∀ i, X i → ℝ≥0∞} (hI : ∀ i, IsGoodRateFunction (I i)) :
    IsGoodRateFunction (fun x : ∀ i, X i ↦ ∑ i, I i (x i)) where
  lowerSemicontinuous :=
    lowerSemicontinuous_sum fun i _ ↦ (hI i).lowerSemicontinuous.comp (continuous_apply i)
  isCompact_sublevel α hα := by
    have hK : IsCompact (Set.univ.pi fun i ↦ {y : X i | I i y ≤ α}) :=
      isCompact_univ_pi fun i ↦ (hI i).isCompact_sublevel α hα
    refine hK.of_isClosed_subset ?_ fun x hx i _ ↦ ?_
    · exact (lowerSemicontinuous_sum fun i _ ↦
        (hI i).lowerSemicontinuous.comp (continuous_apply i)).isClosed_preimage α
    · exact (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans
        (show ∑ i, I i (x i) ≤ α from hx)

/-- Finite products of probability measures preserve exponential tightness whenever `ε → 0` and
`ε` is eventually positive along `l`. -/
theorem isExponentiallyTight_pi
    {ι ι' : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {l : Filter ι'} {ε : ι' → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ j in l, 0 < ε j)
    {μ : ∀ i, ι' → Measure (X i)} [∀ i j, IsProbabilityMeasure (μ i j)]
    (htight : ∀ i, IsExponentiallyTight l ε (μ i)) :
    IsExponentiallyTight l ε (fun j ↦ Measure.pi fun i ↦ μ i j) := by
  classical
  rw [isExponentiallyTight_def]
  intro M
  choose K hK_cpt hK_lim using fun i ↦ (isExponentiallyTight_def l ε (μ i)).1 (htight i) M
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK_cpt, ?_⟩
  let A : ι → Set (∀ i, X i) := fun i ↦ Function.eval i ⁻¹' (K i)ᶜ
  have hcompl : (Set.univ.pi K)ᶜ = ⋃ i ∈ (Finset.univ : Finset ι), A i := by
    ext x; simp [A, Set.mem_pi]
  have hmeas (i : ι) (j : ι') : (Measure.pi fun k ↦ μ k j) (A i) = μ i j (K i)ᶜ := by
    have hpre : A i = Set.univ.pi (Function.update (fun _ ↦ Set.univ) i (K i)ᶜ) := by
      rw [Set.univ_pi_update_univ]
    rw [hpre, Measure.pi_pi, Finset.prod_eq_single i]
    · simp
    · intro k _ hki; simp [Function.update, hki, measure_univ]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hcompl, limsup_mul_log_measure_biUnion_finset hε hε_pos
    (fun j ↦ Measure.pi fun i ↦ μ i j) Finset.univ A]
  simp_rw [hmeas]
  have hbot : (⊥ : EReal) < -((M : ℝ) : EReal) := by rw [← EReal.coe_neg]; exact EReal.bot_lt_coe _
  rw [Finset.sup_lt_iff hbot]
  exact fun i _ ↦ hK_lim i

/-! ### 2. Product Large Deviation Principles -/

private lemma pi_ball_scaled_log {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (e : ℝ≥0) (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (x : ∀ i, X i) {δ : ℝ} (hδ : 0 < δ) :
    ((e : ℝ) : EReal) * ENNReal.log ((Measure.pi ν) (Metric.ball x δ)) =
      ∑ i : ι, ((e : ℝ) : EReal) * ENNReal.log (ν i (Metric.ball (x i) δ)) := by
  rw [Measure.pi_ball ν x hδ, ennrealLog_finset_prod, coe_mul_finset_sum]

private lemma exists_ball_limsup_le_of_lt {ι' X : Type*} [MetricSpace X] [MeasurableSpace X]
    {l : Filter ι'} {ε : ι' → ℝ≥0} {μ : ι' → Measure X} {I : X → ℝ≥0∞}
    (hldp : HasLDP l ε μ I) {x : X} {b : ℝ} (hb0 : 0 ≤ b) (hb : ENNReal.ofReal b < I x) :
    ∃ δ : ℝ, 0 < δ ∧
      limsup (fun j ↦ ((ε j : ℝ) : EReal) * ENNReal.log (μ j (Metric.ball x δ))) l ≤
        ((-b : ℝ) : EReal) := by
  have hopen : IsOpen {y : X | ENNReal.ofReal b < I y} :=
    hldp.lowerSemicontinuous.isOpen_preimage _
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hopen x hb
  refine ⟨r / 2, half_pos hr_pos, ?_⟩
  have hclosed_sub : Metric.closedBall x (r / 2) ⊆ {y : X | ENNReal.ofReal b < I y} :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  have hinf_ge : ENNReal.ofReal b ≤ ⨅ y ∈ Metric.closedBall x (r / 2), I y :=
    le_iInf₂ fun y hy ↦ (hclosed_sub hy).le
  have hball_le :
      limsup (fun j ↦ ((ε j : ℝ) : EReal) * ENNReal.log (μ j (Metric.ball x (r / 2)))) l ≤
        limsup (fun j ↦ ((ε j : ℝ) : EReal) *
          ENNReal.log (μ j (Metric.closedBall x (r / 2)))) l :=
    limsup_le_limsup (Eventually.of_forall fun j ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono Metric.ball_subset_closedBall))
        (EReal.coe_nonneg.2 (ε j).2))
  refine (hball_le.trans (hldp.upper_bound _ Metric.isClosed_closedBall)).trans ?_
  refine (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf_ge)).trans ?_
  rw [EReal.coe_ennreal_ofReal, max_eq_left hb0, ← EReal.coe_neg]

/-- **Finite-product large deviation principle.** On a finite product of metric measurable spaces,
if `ε → 0`, `ε` is eventually positive, and each marginal probability family `(μ i)` is
exponentially tight and satisfies `HasLDP l ε (μ i) (I i)`, then the product measures
`Measure.pi (fun i ↦ μ i j)` satisfy `HasLDP` with rate `x ↦ ∑ i, I i (x i)`. -/
theorem hasLDP_pi_of_isExponentiallyTight
    {ι ι' : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {l : Filter ι'} {ε : ι' → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ j in l, 0 < ε j)
    {μ : ∀ i, ι' → Measure (X i)} [∀ i j, IsProbabilityMeasure (μ i j)]
    {I : ∀ i, X i → ℝ≥0∞}
    (ht : ∀ i, IsExponentiallyTight l ε (μ i))
    (hldp : ∀ i, HasLDP l ε (μ i) (I i)) :
    HasLDP l ε (fun j ↦ Measure.pi fun i ↦ μ i j) (fun x ↦ ∑ i, I i (x i)) := by
  classical
  refine hasLDP_of_ball_bounds_of_isExponentiallyTight hε hε_pos
    (lowerSemicontinuous_sum fun i _ ↦ (hldp i).lowerSemicontinuous.comp (continuous_apply i))
    (isExponentiallyTight_pi hε hε_pos ht) (fun x δ hδ ↦ ?_) (fun x ↦ ?_)
  · simp_rw [pi_ball_scaled_log _ _ x hδ]
    rw [neg_coe_ennreal_finset_sum]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (sum_liminf_le_liminf_sum _ _)
    exact (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (iInf₂_le (x i) (Metric.mem_ball_self hδ)))).trans
      ((hldp i).lower_bound (Metric.ball (x i) δ) Metric.isOpen_ball)
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases le_or_gt 0 z with hz0 | hzn
    · refine iInf₂_le_of_le 1 zero_lt_one ?_
      exact (limsup_le_of_le (h := Eventually.of_forall fun j ↦
        scaled_log_prob_nonpos (ε j) _ _)).trans (EReal.coe_nonneg.2 hz0)
    · let M : ℝ := -z
      have hM : 0 < M := neg_pos.2 hzn
      have hsum_gt : ENNReal.ofReal M < ∑ i : ι, I i (x i) := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hM.le,
          show (M : EReal) = -(z : EReal) from (EReal.coe_neg z).symm]
        exact EReal.neg_lt_neg_iff.1 (by simpa using hz)
      have hpi_sum_up (δ : ℝ) (hδ : 0 < δ) :
          limsup (fun j ↦ ((ε j : ℝ) : EReal) *
            ENNReal.log ((Measure.pi fun i ↦ μ i j) (Metric.ball x δ))) l ≤
            ∑ i : ι, limsup (fun j ↦ ((ε j : ℝ) : EReal) *
              ENNReal.log (μ i j (Metric.ball (x i) δ))) l := by
        simp_rw [pi_ball_scaled_log _ _ x hδ]
        exact limsup_sum_le_sum_limsup_of_nonpos Finset.univ _ fun i _ j ↦
          scaled_log_prob_nonpos (ε j) _ _
      by_cases htop : ∃ i₀ : ι, I i₀ (x i₀) = ∞
      · obtain ⟨i₀, hi₀⟩ := htop
        obtain ⟨δ, hδ_pos, hδ_up⟩ := exists_ball_limsup_le_of_lt (hldp i₀) (by linarith : 0 ≤ M + 1)
          (show ENNReal.ofReal (M + 1) < I i₀ (x i₀) by simp [hi₀])
        refine iInf₂_le_of_le δ hδ_pos ((hpi_sum_up δ hδ_pos).trans ?_)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        refine (add_le_of_nonpos_right (Finset.sum_nonpos fun i _ ↦
          limsup_le_of_le (h := Eventually.of_forall fun j ↦
            scaled_log_prob_nonpos (ε j) _ _))).trans ?_
        exact hδ_up.trans (EReal.coe_le_coe_iff.2 (by dsimp [M]; linarith))
      · push Not at htop
        have hne : (Finset.univ : Finset ι).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          have : ∑ i : ι, I i (x i) = 0 := by
            rw [← Finset.sum_empty (f := fun i ↦ I i (x i)), ← hem]
          rw [this] at hsum_gt
          exact not_lt_of_ge bot_le hsum_gt
        have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
          Nat.cast_pos.2 (Finset.Nonempty.card_pos hne)
        have hsum_real_gt : M < ∑ i : ι, (I i (x i)).toReal := by
          have hfin : ∑ i : ι, I i (x i) ≠ ∞ :=
            (ENNReal.sum_lt_top.mpr fun i _ ↦ lt_top_iff_ne_top.2 (htop i)).ne
          rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM.le] at hsum_gt
          simpa [ENNReal.toReal_sum fun i _ ↦ htop i] using hsum_gt
        let η : ℝ := (∑ i : ι, (I i (x i)).toReal - M) / (Fintype.card ι : ℝ)
        have hcoord : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧
            limsup (fun j ↦ ((ε j : ℝ) : EReal) *
              ENNReal.log (μ i j (Metric.ball (x i) δ))) l ≤
              ((-((I i (x i)).toReal - η) : ℝ) : EReal) := by
          intro i
          by_cases hneg : (I i (x i)).toReal - η ≤ 0
          · exact ⟨1, zero_lt_one, (limsup_le_of_le (h := Eventually.of_forall fun j ↦
              scaled_log_prob_nonpos (ε j) _ _)).trans (EReal.coe_nonneg.2 (neg_nonneg.2 hneg))⟩
          · have hpos : 0 < (I i (x i)).toReal - η := lt_of_not_ge hneg
            have hlt : ENNReal.ofReal ((I i (x i)).toReal - η) < I i (x i) := by
              conv_rhs => rw [← ENNReal.ofReal_toReal (htop i)]
              exact (ENNReal.ofReal_lt_ofReal_iff (by
                linarith [div_pos (sub_pos.2 hsum_real_gt) hcard_pos])).2
                (by linarith [div_pos (sub_pos.2 hsum_real_gt) hcard_pos])
            exact exists_ball_limsup_le_of_lt (hldp i) hpos.le hlt
        choose δ_i hδ_pos hδ_up using hcoord
        let δ : ℝ := Finset.univ.inf' hne δ_i
        have hδ_pos' : 0 < δ := (Finset.lt_inf'_iff hne).2 fun i _ ↦ hδ_pos i
        refine iInf₂_le_of_le δ hδ_pos' ((hpi_sum_up δ hδ_pos').trans ?_)
        have hterm (i : ι) :
            limsup (fun j ↦ ((ε j : ℝ) : EReal) *
              ENNReal.log (μ i j (Metric.ball (x i) δ))) l ≤
              ((-((I i (x i)).toReal - η) : ℝ) : EReal) :=
          (limsup_le_limsup (Eventually.of_forall fun j ↦ mul_le_mul_of_nonneg_left
            (ENNReal.log_monotone (measure_mono (Metric.ball_subset_ball
              (Finset.inf'_le δ_i (Finset.mem_univ i)))))
            (EReal.coe_nonneg.2 (ε j).2))).trans (hδ_up i)
        refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
        rw [← coe_real_finset_sum]
        congr 1
        simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have hcancel : (Fintype.card ι : ℝ) * η = ∑ i : ι, (I i (x i)).toReal - M := by
          dsimp [η]; field_simp [hcard_pos.ne']
        have hMz : M = -z := rfl
        linarith

/-- **Continuous-speed finite-product LDP.** On a finite product of proper metric measurable
spaces, if each marginal family `(μ i)` satisfies `HasLDP atTop invSpeedReal (μ i) (I i)` with a
good rate function `I i`, then `Measure.pi (fun i ↦ μ i T)` satisfies `HasLDP` at speed
`invSpeedReal` with rate `x ↦ ∑ i, I i (x i)`. -/
theorem hasLDP_pi_invSpeedReal
    {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, ℝ → Measure (X i)} [∀ i T, IsProbabilityMeasure (μ i T)]
    {I : ∀ i, X i → ℝ≥0∞}
    (hI : ∀ i, IsGoodRateFunction (I i))
    (hldp : ∀ i, HasLDP atTop invSpeedReal (μ i) (I i)) :
    HasLDP atTop invSpeedReal (fun T : ℝ ↦ Measure.pi fun i ↦ μ i T)
      (fun x ↦ ∑ i, I i (x i)) :=
  hasLDP_pi_of_isExponentiallyTight tendsto_invSpeedReal_zero eventually_invSpeedReal_pos
    (fun i ↦ isExponentiallyTight_of_hasLDP_of_isGoodRateFunction
      eventually_invSpeedReal_pos (hI i) (hldp i))
    hldp

/-! ### 3. Continuous-Speed Product Poisson and Skellam LDPs -/

/-- **Continuous-speed product Poisson LDP.** For any finite family of rates `r : ι → ℝ≥0`, the
rescaled product Poisson laws `(Measure.pi fun i ↦ poissonMeasure (Real.toNNReal (T * r i))).map
(fun k i ↦ (k i : ℝ) / T)` satisfy `HasLDP` at speed `invSpeedReal` with good rate function
`x ↦ ∑ i, poissonRate (x i) (r i)`. -/
theorem hasLDP_pi_poissonMeasure_invSpeedReal
    {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    HasLDP atTop invSpeedReal
      (fun T : ℝ ↦
        (Measure.pi fun i ↦ poissonMeasure (Real.toNNReal (T * r i))).map
          (fun k i ↦ (k i : ℝ) / T))
      (fun x : ι → ℝ ↦ ∑ i, poissonRate (x i) (r i)) := by
  have hprob (i : ι) (T : ℝ) : IsProbabilityMeasure
      ((poissonMeasure (Real.toNNReal (T * r i))).map (fun k : ℕ ↦ (k : ℝ) / T)) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete.aemeasurable)).2 inferInstance
  have hmap (T : ℝ) :
      (Measure.pi fun i ↦ poissonMeasure (Real.toNNReal (T * r i))).map
          (fun k i ↦ (k i : ℝ) / T) =
        Measure.pi fun i ↦
          (poissonMeasure (Real.toNNReal (T * r i))).map (fun k : ℕ ↦ (k : ℝ) / T) := by
    have _ := fun i ↦ hprob i T
    have hm : Measurable (fun k : ℕ ↦ (k : ℝ) / T) := Measurable.of_discrete
    exact Measure.pi_map_pi fun _ ↦ hm.aemeasurable
  simpa only [hmap] using hasLDP_pi_invSpeedReal
    (fun i ↦ isGoodRateFunction_poissonRate (r i).coe_nonneg)
    (fun i ↦ hasLDP_poissonMeasure_invSpeedReal (r i))

/-- **Continuous-speed product Skellam LDP.** For any finite families of rates `r₁ r₂ : ι → ℝ≥0`,
the rescaled product Skellam laws `(Measure.pi fun i ↦ skellamMeasure (Real.toNNReal (T * r₁ i))
(Real.toNNReal (T * r₂ i))).map (fun k i ↦ (k i : ℝ) / T)` satisfy `HasLDP` at speed
`invSpeedReal` with good rate function `x ↦ ∑ i, skellamRate (r₁ i) (r₂ i) (x i)`. -/
theorem hasLDP_pi_skellamMeasure_invSpeedReal
    {ι : Type*} [Fintype ι] (r₁ r₂ : ι → ℝ≥0) :
    HasLDP atTop invSpeedReal
      (fun T : ℝ ↦
        (Measure.pi fun i ↦
          skellamMeasure (Real.toNNReal (T * r₁ i)) (Real.toNNReal (T * r₂ i))).map
          (fun k i ↦ (k i : ℝ) / T))
      (fun x : ι → ℝ ↦ ∑ i, skellamRate (r₁ i) (r₂ i) (x i)) := by
  have hprob (i : ι) (T : ℝ) : IsProbabilityMeasure
      ((skellamMeasure (Real.toNNReal (T * r₁ i)) (Real.toNNReal (T * r₂ i))).map
        (fun k : ℤ ↦ (k : ℝ) / T)) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete.aemeasurable)).2 inferInstance
  have hmap (T : ℝ) :
      (Measure.pi fun i ↦
          skellamMeasure (Real.toNNReal (T * r₁ i)) (Real.toNNReal (T * r₂ i))).map
          (fun k i ↦ (k i : ℝ) / T) =
        Measure.pi fun i ↦
          (skellamMeasure (Real.toNNReal (T * r₁ i)) (Real.toNNReal (T * r₂ i))).map
            (fun k : ℤ ↦ (k : ℝ) / T) := by
    have _ := fun i ↦ hprob i T
    have hm : Measurable (fun k : ℤ ↦ (k : ℝ) / T) := Measurable.of_discrete
    exact Measure.pi_map_pi fun _ ↦ hm.aemeasurable
  simpa only [hmap] using hasLDP_pi_invSpeedReal
    (fun i ↦ isGoodRateFunction_skellamRate (r₁ i).coe_nonneg (r₂ i).coe_nonneg)
    (fun i ↦ hasLDP_skellamMeasure_invSpeedReal (r₁ i) (r₂ i))

/-! ### 4. Product Exponential Equivalence and Delayed Poisson Counts -/

/-- Coordinatewise exponential equivalence along `l` at speed `ε` (`ε → 0` and eventually
positive) implies exponential equivalence in the sup-metric product space `∀ i, X i`. -/
theorem areExponentiallyEquivalent_pi
    {ι ι' : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    {l : Filter ι'} {ε : ι' → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ j in l, 0 < ε j)
    {Ω : ι' → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)}
    {Y Z : ∀ j, Ω j → ∀ i, X i}
    (h : ∀ i, AreExponentiallyEquivalent l ε P (fun j ω ↦ Y j ω i) (fun j ω ↦ Z j ω i)) :
    AreExponentiallyEquivalent l ε P Y Z := by
  rw [areExponentiallyEquivalent_def]
  intro δ hδ
  have hsub (j : ι') :
      {ω : Ω j | δ < dist (Y j ω) (Z j ω)} =
        ⋃ i ∈ (Finset.univ : Finset ι), {ω : Ω j | δ < dist (Y j ω i) (Z j ω i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ]
    rw [← not_iff_not]
    simp [not_lt, dist_pi_le_iff hδ.le]
  have heq (j : ι') :
      P j {ω | δ < dist (Y j ω) (Z j ω)} ≤
        ∑ i : ι, P j {ω | δ < dist (Y j ω i) (Z j ω i)} := by
    rw [hsub j]
    exact measure_biUnion_finset_le _ _
  have hlim :
      limsup (fun j ↦ ((ε j : ℝ) : EReal) *
          ENNReal.log (∑ i ∈ (Finset.univ : Finset ι), P j {ω | δ < dist (Y j ω i) (Z j ω i)})) l =
        Finset.univ.sup (fun i ↦ limsup (fun j ↦ ((ε j : ℝ) : EReal) *
          ENNReal.log (P j {ω | δ < dist (Y j ω i) (Z j ω i)})) l) :=
    limsup_mul_log_finset_sum hε hε_pos Finset.univ _
  refine le_bot_iff.1 ((limsup_le_limsup (Eventually.of_forall fun j ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (heq j))
      (EReal.coe_nonneg.2 (ε j).2))).trans ?_)
  exact hlim.le.trans (Finset.sup_le fun i _ ↦
    ((areExponentiallyEquivalent_def _ _ _ _ _).1 (h i) δ hδ).le)

private lemma poissonMeasure_ge_le (lam : ℝ≥0) {θ A : ℝ} (hθ : 0 < θ) :
    poissonMeasure lam {k : ℕ | A ≤ (k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-θ * A + (lam : ℝ) * (Real.exp θ - 1))) := by
  let μ : Measure ℕ := poissonMeasure lam
  have hm : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hint : Integrable (fun k : ℕ ↦ Real.exp (θ * (k : ℝ))) μ := by
    have h1 := integrable_exp_mul_id_map_cast_poissonMeasure lam θ
    exact (integrable_map_measure h1.aestronglyMeasurable hm.aemeasurable).mp h1
  have hmeas : MeasurableSet {k : ℕ | A ≤ (k : ℝ)} := .of_discrete
  have hle_int :
      ∫ k : ℕ, Set.indicator {k : ℕ | A ≤ (k : ℝ)} (fun _ ↦ Real.exp (θ * A)) k ∂μ ≤
        ∫ k : ℕ, Real.exp (θ * (k : ℝ)) ∂μ :=
    integral_mono ((integrable_const (Real.exp (θ * A))).indicator hmeas) hint fun k ↦ by
      by_cases hk : A ≤ (k : ℝ)
      · simp only [Set.mem_ofPred_eq, hk, Set.indicator_of_mem]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hθ.le)
      · simp only [Set.mem_ofPred_eq, hk, not_false_eq_true, Set.indicator_of_notMem]
        positivity
  rw [integral_indicator_const _ hmeas, smul_eq_mul] at hle_int
  have hmgf : ∫ k : ℕ, Real.exp (θ * (k : ℝ)) ∂μ = Real.exp ((lam : ℝ) * (Real.exp θ - 1)) := by
    have h1 := congrFun (mgf_id_map_cast_poissonMeasure lam) θ
    rw [mgf, integral_map hm.aemeasurable (by fun_prop)] at h1
    exact h1
  rw [hmgf] at hle_int
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (Real.exp_pos (θ * A))).mpr hle_int |>.trans_eq ?_)
  rw [← Real.exp_sub]; congr 1; ring

private lemma prod_nnvolume_Iic_univ (r : ℝ≥0) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (u : ℝ≥0) :
    ((r • nnvolume).prod ν) (Set.Iic u ×ˢ Set.univ) = ((r * u : ℝ≥0) : ℝ≥0∞) := by
  rw [Measure.prod_prod]
  simp only [smul_apply, nnvolume_Iic, ENNReal.smul_def, smul_eq_mul, measure_univ, mul_one,
    ENNReal.coe_mul]

private lemma delayedPoisson_intensity_le (r : ℝ≥0) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (T : ℝ) :
    ((r • nnvolume).prod ν)
        ((Set.Iic (Real.toNNReal T) ×ˢ (Set.univ : Set ℝ≥0)) \
          {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ Real.toNNReal T}) ≤
      (r : ℝ≥0∞) * ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂ν := by
  let u : ℝ≥0 := Real.toNNReal T
  let A : Set (ℝ≥0 × ℝ≥0) := Set.Iic u ×ˢ Set.univ
  let B : Set (ℝ≥0 × ℝ≥0) := {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ u}
  have hAB : MeasurableSet (A \ B) := (measurableSet_Iic.prod MeasurableSet.univ).diff
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
  rw [Measure.prod_apply_symm hAB]
  calc ∫⁻ s : ℝ≥0, (r • nnvolume) ((fun t : ℝ≥0 ↦ (t, s)) ⁻¹' (A \ B)) ∂ν
      ≤ ∫⁻ s : ℝ≥0, (r • nnvolume) (Set.Icc (u - s) u) ∂ν := by
        refine lintegral_mono fun s ↦ measure_mono fun t ht ↦ ?_
        simp only [Set.mem_preimage, Set.mem_sdiff, A, B, Set.mem_prod, Set.mem_Iic,
          Set.mem_univ, and_true, Set.mem_ofPred_eq, not_le] at ht
        exact ⟨tsub_le_iff_right.mpr ht.2.le, ht.1⟩
    _ ≤ ∫⁻ s : ℝ≥0, (r : ℝ≥0∞) * (s : ℝ≥0∞) ∂ν := by
        refine lintegral_mono fun s ↦ ?_
        simp only [smul_apply, nnvolume_Icc, ENNReal.smul_def, smul_eq_mul]
        exact mul_le_mul_right (ENNReal.coe_le_coe.2 (tsub_le_iff_right.mpr le_add_tsub)) _
    _ = (r : ℝ≥0∞) * ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂ν :=
        lintegral_const_mul _ measurable_coe_nnreal_ennreal

/-- **Exponential equivalence of arrival and delayed-departure Poisson counts.** For a Poisson
random measure `M` on `ℝ≥0 × ℝ≥0` with intensity `(r • nnvolume).prod ν` where `ν` is a
probability distribution with finite mean `∫⁻ s, (s : ℝ≥0∞) ∂ν < ∞`, the rescaled arrival count
`N_T / T` on `[0, T]` and departure count `\tilde N_T / T` (`t + s ≤ T`) are exponentially
equivalent as `T → +∞` at speed `invSpeedReal`. -/
theorem areExponentiallyEquivalent_delayedPoisson_invSpeedReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (ℝ≥0 × ℝ≥0)} {r : ℝ≥0} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν]
    (hM : IsPoissonRandomMeasure P M ((r • nnvolume).prod ν))
    (hν : ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂ν < ∞) :
    AreExponentiallyEquivalent atTop invSpeedReal (fun _ : ℝ ↦ P)
      (fun T ω ↦ (⌊(M ω (Set.Iic (Real.toNNReal T) ×ˢ Set.univ)).toNNReal⌋₊ : ℝ) / T)
      (fun T ω ↦ (⌊(M ω {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ Real.toNNReal T}).toNNReal⌋₊ : ℝ) / T) := by
  let Λ : Measure (ℝ≥0 × ℝ≥0) := (r • nnvolume).prod ν
  let Λ₀ : ℝ≥0 := ((r : ℝ≥0∞) * ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂ν).toNNReal
  have hΛ₀_eq : (Λ₀ : ℝ≥0∞) = (r : ℝ≥0∞) * ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂ν :=
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hν.ne)
  rw [areExponentiallyEquivalent_def]
  intro δ hδ
  rw [eq_bot_iff]
  refine EReal.le_of_forall_lt_iff_le.1 fun B _ ↦ ?_
  let θ : ℝ := (max (-B) 0 + 2) / δ
  have hθ : 0 < θ := div_pos (by positivity) hδ
  refine limsup_mul_ennrealLog_le_of_eventually_le_exp eventually_invSpeedReal_pos ?_
  filter_upwards [eventually_ge_atTop (max 1 ((Λ₀ : ℝ) * (Real.exp θ - 1)))] with T hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hT)
  let A : Set (ℝ≥0 × ℝ≥0) := Set.Iic (Real.toNNReal T) ×ˢ Set.univ
  let C : Set (ℝ≥0 × ℝ≥0) := {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ Real.toNNReal T}
  have hCA : C ⊆ A := fun p hp ↦ ⟨le_trans (le_self_add : p.1 ≤ p.1 + p.2) hp, Set.mem_univ _⟩
  have hA_meas : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
  have hC_meas : MeasurableSet C :=
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hA_fin : Λ A < ∞ := (prod_nnvolume_Iic_univ r ν (Real.toNNReal T)).symm ▸ ENNReal.coe_lt_top
  have hC_fin : Λ C < ∞ := (measure_mono hCA).trans_lt hA_fin
  have hdiff_fin : Λ (A \ C) < ∞ := (measure_mono Set.sdiff_subset).trans_lt hA_fin
  have hdiff_le_Λ₀ : (Λ (A \ C)).toNNReal ≤ Λ₀ := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hdiff_fin.ne, hΛ₀_eq]
    exact delayedPoisson_intensity_le r ν T
  have hae : ∀ᵐ ω ∂P,
      dist ((⌊(M ω A).toNNReal⌋₊ : ℝ) / T) ((⌊(M ω C).toNNReal⌋₊ : ℝ) / T) =
        (⌊(M ω (A \ C)).toNNReal⌋₊ : ℝ) / T := by
    filter_upwards [hM.ae_exists_eq_natCast hA_meas hA_fin,
      hM.ae_exists_eq_natCast hC_meas hC_fin,
      hM.ae_exists_eq_natCast (hA_meas.diff hC_meas) hdiff_fin] with ω ⟨n, hn⟩ ⟨m, hm⟩ ⟨d, hd⟩
    have hadd : M ω (A \ C) + M ω C = M ω A := (measure_sdiff_add_inter A hC_meas).symm ▸ by
      rw [Set.inter_eq_right.mpr hCA]
    rw [hn, hm, hd] at hadd
    have hnat : d + m = n := by exact_mod_cast hadd
    rw [hn, hm, hd]
    simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast, Real.dist_eq]
    rw [show (n : ℝ) / T - (m : ℝ) / T = (d : ℝ) / T by
      have : (n : ℝ) = (d : ℝ) + (m : ℝ) := by exact_mod_cast hnat.symm
      rw [this]; ring]
    exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hT_pos.le)
  have hmono :
      P {ω | δ < dist ((⌊(M ω A).toNNReal⌋₊ : ℝ) / T) ((⌊(M ω C).toNNReal⌋₊ : ℝ) / T)} ≤
        P {ω | δ * T ≤ (⌊(M ω (A \ C)).toNNReal⌋₊ : ℝ)} := by
    refine measure_mono_ae (hae.mono fun ω hω hlt ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hlt ⊢
    rw [hω, lt_div_iff₀ hT_pos] at hlt
    exact hlt.le
  have hlaw := hM.hasLaw_natFloor (hA_meas.diff hC_meas) hdiff_fin
  have hM_diff : Measurable fun ω ↦ ⌊(M ω (A \ C)).toNNReal⌋₊ :=
    Nat.measurable_floor.comp
      (((Measure.measurable_coe (hA_meas.diff hC_meas)).comp hM.measurable).ennreal_toNNReal)
  have hpre :
      P {ω | δ * T ≤ (⌊(M ω (A \ C)).toNNReal⌋₊ : ℝ)} =
        poissonMeasure (Λ (A \ C)).toNNReal {k : ℕ | δ * T ≤ (k : ℝ)} := by
    rw [← hlaw.map_eq, Measure.map_apply hM_diff .of_discrete]; rfl
  refine hmono.trans ((hpre ▸ poissonMeasure_ge_le (Λ (A \ C)).toNNReal hθ).trans ?_)
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [coe_invSpeedReal_of_nonneg hT_pos.le, div_inv_eq_mul]
  have hlam_le : ((Λ (A \ C)).toNNReal : ℝ) * (Real.exp θ - 1) ≤ (Λ₀ : ℝ) * (Real.exp θ - 1) :=
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hdiff_le_Λ₀)
      (sub_nonneg.2 (Real.one_le_exp hθ.le))
  have hθδ : θ * δ = max (-B) 0 + 2 := by dsimp [θ]; field_simp [hδ.ne']
  have hT_Λ : (Λ₀ : ℝ) * (Real.exp θ - 1) ≤ T := le_trans (le_max_right _ _) hT
  nlinarith [le_max_left (-B) 0]

/-- **Continuous-speed delayed Poisson LDP.** For a Poisson random measure `M` on `ℝ≥0 × ℝ≥0`
with intensity `(r • nnvolume).prod ν` where `ν` is a probability distribution with finite mean,
the rescaled departure count `T⁻¹ M({t + s ≤ T})` satisfies `HasLDP` at speed `invSpeedReal`
with good rate function `x ↦ poissonRate x (r : ℝ)`. -/
theorem hasLDP_delayedPoisson_invSpeedReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (ℝ≥0 × ℝ≥0)} {r : ℝ≥0} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν]
    (hM : IsPoissonRandomMeasure P M ((r • nnvolume).prod ν))
    (hν : ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂ν < ∞) :
    HasLDP atTop invSpeedReal
      (fun T : ℝ ↦ P.map fun ω ↦
        (⌊(M ω {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ Real.toNNReal T}).toNNReal⌋₊ : ℝ) / T)
      (fun x ↦ poissonRate x (r : ℝ)) := by
  let Λ : Measure (ℝ≥0 × ℝ≥0) := (r • nnvolume).prod ν
  let A (T : ℝ) : Set (ℝ≥0 × ℝ≥0) := Set.Iic (Real.toNNReal T) ×ˢ Set.univ
  let C (T : ℝ) : Set (ℝ≥0 × ℝ≥0) := {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ Real.toNNReal T}
  let Y (T : ℝ) (ω : Ω) : ℝ := (⌊(M ω (A T)).toNNReal⌋₊ : ℝ) / T
  let Z (T : ℝ) (ω : Ω) : ℝ := (⌊(M ω (C T)).toNNReal⌋₊ : ℝ) / T
  have hA_meas (T : ℝ) : MeasurableSet (A T) := measurableSet_Iic.prod MeasurableSet.univ
  have hC_meas (T : ℝ) : MeasurableSet (C T) :=
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hY_meas (T : ℝ) : Measurable (Y T) :=
    (Measurable.of_discrete.comp (Nat.measurable_floor.comp
      ((Measure.measurable_coe (hA_meas T)).comp hM.measurable).ennreal_toNNReal)).div_const T
  have hZ_meas (T : ℝ) : Measurable (Z T) :=
    (Measurable.of_discrete.comp (Nat.measurable_floor.comp
      ((Measure.measurable_coe (hC_meas T)).comp hM.measurable).ennreal_toNNReal)).div_const T
  have hA_fin (T : ℝ) : Λ (A T) < ∞ :=
    (prod_nnvolume_Iic_univ r ν (Real.toNNReal T)).symm ▸ ENNReal.coe_lt_top
  have hY_law : (fun T : ℝ ↦ P.map (Y T)) =ᶠ[atTop]
      (fun T : ℝ ↦ (poissonMeasure (Real.toNNReal (T * r))).map (fun k : ℕ ↦ (k : ℝ) / T)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hlaw := (hM.hasLaw_natFloor (hA_meas T) (hA_fin T)).map_eq
    have hr_eq : (Λ (A T)).toNNReal = Real.toNNReal (T * r) := by
      ext
      rw [prod_nnvolume_Iic_univ r ν (Real.toNNReal T), ENNReal.toNNReal_coe, NNReal.coe_mul,
        Real.coe_toNNReal T hT, Real.coe_toNNReal (T * r) (mul_nonneg hT r.2), mul_comm]
    have hmA : Measurable fun ω ↦ ⌊(M ω (A T)).toNNReal⌋₊ :=
      Nat.measurable_floor.comp
        ((Measure.measurable_coe (hA_meas T)).comp hM.measurable).ennreal_toNNReal
    rw [← hr_eq, ← hlaw, Measure.map_map (Measurable.of_discrete.div_const T) hmA]; rfl
  have hY_ldp : HasLDP atTop invSpeedReal (fun T : ℝ ↦ P.map (Y T))
      (fun x ↦ poissonRate x (r : ℝ)) := by
    have h := hasLDP_poissonMeasure_invSpeedReal r
    refine ⟨h.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
    · refine (h.lower_bound G hG).trans_eq (liminf_congr (hY_law.mono fun T hT ↦ ?_))
      exact congrArg (fun ν : Measure ℝ ↦ ((invSpeedReal T : ℝ) : EReal) * ENNReal.log (ν G))
        hT.symm
    · refine (limsup_congr (hY_law.mono fun T hT ↦ ?_)).trans_le (h.upper_bound F hF)
      exact congrArg (fun ν : Measure ℝ ↦ ((invSpeedReal T : ℝ) : EReal) * ENNReal.log (ν F)) hT
  exact HasLDP.of_areExponentiallyEquivalent tendsto_invSpeedReal_zero hY_meas hZ_meas
    (areExponentiallyEquivalent_delayedPoisson_invSpeedReal hM hν)
    (isGoodRateFunction_poissonRate r.2) hY_ldp

/-- **Continuous-speed product delayed-Poisson LDP.** For an independent finite family `M` of
Poisson random measures on `ℝ≥0 × ℝ≥0` with intensities `(r i • nnvolume).prod (ν i)` where each
`ν i` is a probability distribution with finite mean, the joint rescaled departure vector satisfies
`HasLDP` at speed `invSpeedReal` with rate `x ↦ ∑ i, poissonRate (x i) (r i)`. -/
theorem hasLDP_pi_delayedPoisson_invSpeedReal
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {M : ι → Ω → Measure (ℝ≥0 × ℝ≥0)} {r : ι → ℝ≥0} {ν : ι → Measure ℝ≥0}
    [∀ i, IsProbabilityMeasure (ν i)]
    (hindep : iIndepFun M P)
    (hM : ∀ i, IsPoissonRandomMeasure P (M i) ((r i • nnvolume).prod (ν i)))
    (hν : ∀ i, ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂(ν i) < ∞) :
    HasLDP atTop invSpeedReal
      (fun T : ℝ ↦ P.map fun ω i ↦
        (⌊(M i ω {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ Real.toNNReal T}).toNNReal⌋₊ : ℝ) / T)
      (fun x : ι → ℝ ↦ ∑ i, poissonRate (x i) (r i)) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let C (T : ℝ) : Set (ℝ≥0 × ℝ≥0) := {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ Real.toNNReal T}
  have hC_meas (T : ℝ) : MeasurableSet (C T) :=
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
  let φ (T : ℝ) (μ : Measure (ℝ≥0 × ℝ≥0)) : ℝ := (⌊(μ (C T)).toNNReal⌋₊ : ℝ) / T
  have hφ_meas (T : ℝ) : Measurable (φ T) :=
    (Measurable.of_discrete.comp
      (Nat.measurable_floor.comp (Measure.measurable_coe (hC_meas T)).ennreal_toNNReal)).div_const T
  have hmap (T : ℝ) :
      (P.map fun ω i ↦ φ T (M i ω)) = Measure.pi fun i ↦ P.map fun ω ↦ φ T (M i ω) :=
    (hindep.comp (fun _ ↦ φ T) (fun _ ↦ hφ_meas T)).map_fun_eq_pi_map
      fun i ↦ ((hφ_meas T).comp (hM i).measurable).aemeasurable
  have _ (i : ι) (T : ℝ) : IsProbabilityMeasure (P.map fun ω ↦ φ T (M i ω)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((hφ_meas T).comp (hM i).measurable).aemeasurable).2 inferInstance
  convert hasLDP_pi_invSpeedReal
    (fun i ↦ isGoodRateFunction_poissonRate (r i).coe_nonneg)
    (fun i ↦ hasLDP_delayedPoisson_invSpeedReal (hM i) (hν i)) using 1
  funext T
  exact hmap T

end ProbabilityTheory

end
