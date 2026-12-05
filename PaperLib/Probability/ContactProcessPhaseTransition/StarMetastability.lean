module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonGraphical

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Basic
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Metastability and Communication of the Contact Process on Star Graphs

Finite-time metastability, center-survival, ignition, and star-to-vertex communication estimates
for the continuous-time contact process on canonical star graphs `SimpleGraph.starGraph none` on
`Option (Fin k)` and embedded stars inside countable graphs over `contactGraphicalMeasure`.

## Main declarations

* `starSurvivalAt`, `measurableSet_starSurvivalAt`, `starInfectedLeaves`,
  `measurable_starInfectedLeaves_card`, `starLeavesBeforeFirstRecovery`,
  `measurable_starLeavesBeforeFirstRecovery`, `starCenterInfectedTime`,
  `closedBallInfectedCard`, `closedBallInfectedCard_eq_card`.
* `mem_starInfectedLeaves_firstRecovery_iff`: exact pathwise characterization of the leaves
  infected at the center's first recovery time `R`.
* `exists_starLeavesBeforeFirstRecovery_tail_le`: universal lower-tail bound on the number of
  leaves infected at the center's first recovery time `R`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Canonical star contact process events and observables -/

section StarDefs

/-- Event that the star contact process started from `A` is nonempty at time `t`. -/
def starSurvivalAt (k : ℕ) (lam t : ℝ) (A : Set (Option (Fin k))) :
    Set (ContactGraphicalSample (Option (Fin k))) :=
  {ω | ((canonicalHarrisEnv lam ω).infectedSet
    (starGraph (none : Option (Fin k))) lam A t).Nonempty}

theorem starSurvivalAt_def (k : ℕ) (lam t : ℝ) (A : Set (Option (Fin k))) :
    starSurvivalAt k lam t A = {ω | ((canonicalHarrisEnv lam ω).infectedSet
      (starGraph (none : Option (Fin k))) lam A t).Nonempty} := rfl

@[simp, grind =]
theorem mem_starSurvivalAt {k : ℕ} {lam t : ℝ} {A : Set (Option (Fin k))}
    {ω : ContactGraphicalSample (Option (Fin k))} :
    ω ∈ starSurvivalAt k lam t A ↔
      ((canonicalHarrisEnv lam ω).infectedSet
        (starGraph (none : Option (Fin k))) lam A t).Nonempty :=
  Iff.rfl

theorem measurableSet_starSurvivalAt (k : ℕ) (lam t : ℝ) (A : Set (Option (Fin k))) :
    MeasurableSet (starSurvivalAt k lam t A) :=
  measurableSet_nonempty_infectedSet _ lam A (ft := fun _ ↦ t) measurable_const

/-- Finset of leaves `i : Fin k` infected at time `t` on `SimpleGraph.starGraph none`. -/
def starInfectedLeaves (k : ℕ) (lam t : ℝ) (A : Set (Option (Fin k)))
    (ω : ContactGraphicalSample (Option (Fin k))) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i ↦
    some i ∈ (canonicalHarrisEnv lam ω).infectedSet (starGraph (none : Option (Fin k))) lam A t

theorem starInfectedLeaves_def (k : ℕ) (lam t : ℝ) (A : Set (Option (Fin k)))
    (ω : ContactGraphicalSample (Option (Fin k))) [DecidablePred fun i : Fin k ↦
      some i ∈ (canonicalHarrisEnv lam ω).infectedSet (starGraph (none : Option (Fin k))) lam A t] :
    starInfectedLeaves k lam t A ω = Finset.univ.filter fun i ↦
      some i ∈ (canonicalHarrisEnv lam ω).infectedSet
        (starGraph (none : Option (Fin k))) lam A t := by ext i; simp [starInfectedLeaves]

@[simp, grind =]
theorem mem_starInfectedLeaves {k : ℕ} {lam t : ℝ} {A : Set (Option (Fin k))}
    {ω : ContactGraphicalSample (Option (Fin k))} {i : Fin k} :
    i ∈ starInfectedLeaves k lam t A ω ↔
      some i ∈ (canonicalHarrisEnv lam ω).infectedSet
        (starGraph (none : Option (Fin k))) lam A t := by classical simp [starInfectedLeaves]

private lemma measurable_starInfectedLeaves_card_at (k : ℕ) (lam : ℝ) (A : Set (Option (Fin k)))
    {ft : ContactGraphicalSample (Option (Fin k)) → ℝ} (hft : Measurable ft) :
    Measurable fun ω ↦ (starInfectedLeaves k lam (ft ω) A ω).card := by
  rw [show (fun ω ↦ (starInfectedLeaves k lam (ft ω) A ω).card) = fun ω ↦ ∑ i : Fin k,
      Set.indicator {ω' | some i ∈ (canonicalHarrisEnv lam ω').infectedSet
        (starGraph (none : Option (Fin k))) lam A (ft ω')} (fun _ ↦ (1 : ℕ)) ω from
    funext fun ω ↦ by
      classical rw [starInfectedLeaves, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : some i ∈ (canonicalHarrisEnv lam ω).infectedSet
          (starGraph (none : Option (Fin k))) lam A (ft ω)
      · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ _ from h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (show ω ∉ _ from h)]]
  exact Finset.measurable_sum _ fun i _ ↦
    measurable_const.indicator (measurableSet_mem_infectedSet _ lam A (some i) hft)

theorem measurable_starInfectedLeaves_card (k : ℕ) (lam t : ℝ) (A : Set (Option (Fin k))) :
    Measurable fun ω ↦ (starInfectedLeaves k lam t A ω).card :=
  measurable_starInfectedLeaves_card_at k lam A measurable_const

/-- Number of leaves infected at the first recovery time `R = recoveryArrival none 0 ω`. -/
def starLeavesBeforeFirstRecovery (k : ℕ) (lam : ℝ)
    (ω : ContactGraphicalSample (Option (Fin k))) : ℕ :=
  (starInfectedLeaves k lam (recoveryArrival (none : Option (Fin k)) 0 ω) {none} ω).card

theorem starLeavesBeforeFirstRecovery_def (k : ℕ) (lam : ℝ)
    (ω : ContactGraphicalSample (Option (Fin k))) :
    starLeavesBeforeFirstRecovery k lam ω =
      (starInfectedLeaves k lam (recoveryArrival (none : Option (Fin k)) 0 ω) {none} ω).card := rfl

theorem measurable_starLeavesBeforeFirstRecovery (k : ℕ) (lam : ℝ) :
    Measurable (starLeavesBeforeFirstRecovery k lam) :=
  measurable_starInfectedLeaves_card_at k lam {none} (measurable_recoveryArrival none 0)

/-- Total Lebesgue measure of times `t ∈ I` at which the star center `none` is infected. -/
def starCenterInfectedTime (k : ℕ) (lam : ℝ) (A : Set (Option (Fin k))) (I : Set ℝ)
    (ω : ContactGraphicalSample (Option (Fin k))) : ℝ≥0∞ :=
  volume {t ∈ I | (none : Option (Fin k)) ∈
    (canonicalHarrisEnv lam ω).infectedSet (starGraph (none : Option (Fin k))) lam A t}

theorem starCenterInfectedTime_def (k : ℕ) (lam : ℝ) (A : Set (Option (Fin k))) (I : Set ℝ)
    (ω : ContactGraphicalSample (Option (Fin k))) :
    starCenterInfectedTime k lam A I ω = volume {t ∈ I | (none : Option (Fin k)) ∈
      (canonicalHarrisEnv lam ω).infectedSet (starGraph (none : Option (Fin k))) lam A t} := rfl

/-- Number of vertices in the closed 1-ball `{x} ∪ N_G(x)` infected at time `t`. -/
def closedBallInfectedCard {V : Type*} (G : SimpleGraph V) (lam t : ℝ) (A : Set V)
    (x : V) (ω : ContactGraphicalSample V) : ℕ :=
  ((insert x (G.neighborSet x)) ∩ (canonicalHarrisEnv lam ω).infectedSet G lam A t).ncard

theorem closedBallInfectedCard_def {V : Type*} (G : SimpleGraph V) (lam t : ℝ) (A : Set V)
    (x : V) (ω : ContactGraphicalSample V) :
    closedBallInfectedCard G lam t A x ω =
      ((insert x (G.neighborSet x)) ∩ (canonicalHarrisEnv lam ω).infectedSet G lam A t).ncard := rfl

theorem closedBallInfectedCard_eq_card {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (lam t : ℝ) (A : Set V) (x : V) [Fintype (G.neighborSet x)] (ω : ContactGraphicalSample V)
    [DecidablePred fun v ↦ v ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t] :
    closedBallInfectedCard G lam t A x ω = ((insert x (G.neighborFinset x)).filter
      fun v ↦ v ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t).card := by
  rw [closedBallInfectedCard_def, ← Set.ncard_coe_finset]; congr 1; ext v; simp [mem_neighborFinset]

end StarDefs

/-! ### Analytic, product-measure, and Markov restart helpers -/

section Helpers

private lemma exp_neg_le_one_sub_add_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt g (-1 + x + Real.exp (-x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    convert (h1.fun_add h2).fun_sub h3 using 1; ring
  have h0 := (monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    fun x _ ↦ by rw [(hd x).deriv]; linarith [Real.add_one_le_exp (-x)])
    ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  simp [g] at h0; linarith

private lemma exp_neg_le_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1 / u := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ hu (by linarith [Real.add_one_le_exp u])

private lemma exp_neg_one_ge_third : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

private lemma measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω]
    {S : Finset ι} (hS : S.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable fun ω ↦ S.inf' hS (fun i ↦ f i ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hs : s.Nonempty
    · rw [show (fun ω ↦ (insert a s).inf' hS fun i ↦ f i ω) =
          fun ω ↦ min (f a ω) (s.inf' hs fun i ↦ f i ω) from funext fun ω ↦ Finset.inf'_insert hs _]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hs fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have hs' := Finset.not_nonempty_iff_eq_empty.mp hs; subst hs'
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma iIndepFun_eval_contactGraphicalMeasure (V : Type*) :
    iIndepFun (fun (i : ContactStreamIndex V) (ω : ContactGraphicalSample V) ↦ ω i)
      (contactGraphicalMeasure V) := by
  rw [contactGraphicalMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ w ↦ w) fun _ ↦ measurable_id

private lemma indepFun_restrict_sets {V : Type*} {S T : Set (ContactStreamIndex V)}
    (hST : Disjoint S T) :
    IndepFun (fun (ω : ContactGraphicalSample V) (i : S) ↦ ω i.1)
      (fun (ω : ContactGraphicalSample V) (j : T) ↦ ω j.1) (contactGraphicalMeasure V) :=
  (iIndepFun_eval_contactGraphicalMeasure V).indepFun_set S T hST fun _ ↦ measurable_pi_apply _

private lemma iIndepFun_restrict_pairwise_disjoint {V κ : Type*}
    {S : κ → Set (ContactStreamIndex V)} (hS : Pairwise (Disjoint on S)) :
    iIndepFun (fun (c : κ) (ω : ContactGraphicalSample V) (i : S c) ↦ ω i.1)
      (contactGraphicalMeasure V) := by
  classical
  have hcoord := iIndepFun_eval_contactGraphicalMeasure V
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro t E hE
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.set_biInter_insert]
    have hind := hcoord.indepFun_set (S a) (⋃ b ∈ s, S b)
      (Set.disjoint_iUnion₂_right.mpr fun b hb ↦ hS fun h ↦ ha (h ▸ hb))
      fun _ ↦ measurable_pi_apply _
    let B : Set ((⋃ b ∈ s, S b : Set (ContactStreamIndex V)) → ℕ → ℝ) :=
      ⋂ b : s, (fun g (i : S b.1) ↦ g ⟨i.1, Set.mem_iUnion₂.mpr ⟨b.1, b.2, i.2⟩⟩) ⁻¹' E b.1
    have hB : MeasurableSet B := MeasurableSet.iInter fun b ↦
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) (hE b.1 (Finset.mem_insert_of_mem b.2))
    have hpre : (fun (ω : ContactGraphicalSample V)
        (i : (⋃ b ∈ s, S b : Set (ContactStreamIndex V))) ↦ ω i.1) ⁻¹' B =
        ⋂ b ∈ s, (fun ω (i : S b) ↦ ω i.1) ⁻¹' E b := by ext ω; simp [B]
    rw [← hpre, hind.measure_inter_preimage_eq_mul (E a) B (hE a (Finset.mem_insert_self a s)) hB,
      hpre, ih fun b hb ↦ hE b (Finset.mem_insert_of_mem hb)]

private lemma measureReal_mem_prod_le_of_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    {E : Set (α × β)} (hE : MeasurableSet E) {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hbound : ∀ x, P.real {ω | (x, Y ω) ∈ E} ≤ f x) :
    P.real {ω | (X ω, Y ω) ∈ E} ≤ ∫ ω, f (X ω) ∂P := by
  have _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlhs : P {ω | (X ω, Y ω) ∈ E} = ∫⁻ x, (P.map Y) (Prod.mk x ⁻¹' E) ∂(P.map X) := by
    rw [show {ω | (X ω, Y ω) ∈ E} = (fun ω ↦ (X ω, Y ω)) ⁻¹' E from rfl,
      ← Measure.map_apply (hX.prodMk hY) hE,
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind,
      Measure.prod_apply hE]
  have hle : ∫⁻ x, (P.map Y) (Prod.mk x ⁻¹' E) ∂(P.map X) ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂(P.map X) := lintegral_mono fun x ↦ by
    rw [Measure.map_apply hY (hE.preimage measurable_prodMk_left),
      show Y ⁻¹' (Prod.mk x ⁻¹' E) = {ω | (x, Y ω) ∈ E} from rfl,
      ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hbound x)
  rw [measureReal_def, hlhs, ← show (∫⁻ x, ENNReal.ofReal (f x) ∂(P.map X)).toReal =
      ∫ ω, f (X ω) ∂P by
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable,
      integral_map hX.aemeasurable hf.aestronglyMeasurable]]
  exact ENNReal.toReal_mono
    ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hf1 x)).trans_lt (by simp)).ne hle

private lemma hasLaw_eval_poissonStream (k : ℕ) :
    HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure 1) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ⟨(measurable_pi_apply k).aemeasurable, by
    rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]⟩

private lemma hasLaw_coord_zero {V : Type*} (idx : ContactStreamIndex V) :
    HasLaw (fun ω : ContactGraphicalSample V ↦ ω idx 0) (expMeasure 1)
      (contactGraphicalMeasure V) :=
  (hasLaw_eval_poissonStream 0).comp ⟨(measurable_pi_apply _).aemeasurable, by
    rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval]⟩

private lemma hasLaw_recoveryArrival_zero {V : Type*} (u : V) :
    HasLaw (recoveryArrival u 0) (expMeasure 1) (contactGraphicalMeasure V) :=
  (hasLaw_coord_zero (.inl u)).congr <|
    (ae_pos_of_hasLaw_expMeasure (hasLaw_coord_zero (.inl u))).mono fun ω hω ↦ by
      simp [recoveryArrival_def, streamArrival_def, max_eq_left hω.le]

private lemma poissonStreamMeasure_real_firstArrival_gt {rate h : ℝ} (hr : 0 < rate) (hh : 0 ≤ h) :
    poissonStreamMeasure.real {w | h < streamArrival rate 0 w} = Real.exp (-rate * h) := by
  rw [show {w : ℕ → ℝ | h < streamArrival rate 0 w} = {w | rate * h < max (w 0) 0} by
    ext w; simp [streamArrival_def, hr, lt_div_iff₀ hr, mul_comm],
    poissonStreamMeasure_real_noMark hr hh]

private lemma poissonStreamMeasure_real_firstArrival_lt {rate h : ℝ} (hr : 0 < rate) (hh : 0 ≤ h) :
    poissonStreamMeasure.real {w | streamArrival rate 0 w < h} = 1 - Real.exp (-rate * h) := by
  have hnull : poissonStreamMeasure {w : ℕ → ℝ | max (w 0) 0 = rate * h} = 0 :=
    measure_mono_null (fun w hw ↦ by
      simp only [mem_ofPred_eq] at hw ⊢
      simp [streamArrival_def, hr, hw, mul_div_cancel_left₀ h hr.ne'])
      (poissonStreamMeasure_streamArrival_eq_zero hr 0 h)
  have h1 := probReal_compl_eq_one_sub (μ := poissonStreamMeasure)
    (measurableSet_lt (measurable_streamArrival rate 0) (measurable_const (a := h)))
  rw [show {w : ℕ → ℝ | streamArrival rate 0 w < h}ᶜ =
      {w | rate * h < max (w 0) 0} ∪ {w | max (w 0) 0 = rate * h} by
    ext w; simp only [mem_compl_iff, mem_union, mem_ofPred_eq, streamArrival_def, hr, ↓reduceIte,
      streamPartialSum_succ, streamPartialSum_zero, zero_add, div_lt_iff₀ hr, not_lt,
      le_iff_lt_or_eq, mul_comm, eq_comm],
    show poissonStreamMeasure.real ({w | rate * h < max (w 0) 0} ∪
      {w | max (w 0) 0 = rate * h}) = poissonStreamMeasure.real {w | rate * h < max (w 0) 0} by
      simp only [measureReal_def]; congr 1
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
        (measure_mono subset_union_left), poissonStreamMeasure_real_noMark hr hh] at h1
  linarith

/-! #### Stream and graphical sample restart helpers -/

private def stCoord (k : ℕ) (w : ℕ → ℝ) : ℝ≥0 := (w k).toNNReal

private def stBefore (t : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < renewalCountNat stCoord t w then (stCoord k w : ℝ) else (t : ℝ) + 1

private def stRestart (t : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) : ℝ := (renewalRestart stCoord t k w : ℝ)

private lemma measurable_stCoord (k : ℕ) : Measurable (stCoord k) :=
  (measurable_pi_apply k).real_toNNReal

private lemma streamPartialSum_eq_sum (n : ℕ) (w : ℕ → ℝ) :
    streamPartialSum n w = ∑ k ∈ Finset.range n, max (w k) 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [streamPartialSum_succ, ih, Finset.sum_range_succ]

private lemma coe_arrival_stCoord (n : ℕ) (w : ℕ → ℝ) :
    (arrival stCoord n w : ℝ) = streamPartialSum n w := by
  simp [arrival_def, stCoord, streamPartialSum_eq_sum, NNReal.coe_sum, Real.coe_toNNReal']

private lemma iIndepFun_stCoord : iIndepFun stCoord poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [poissonStreamMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ Real.toNNReal x) fun _ ↦ measurable_real_toNNReal

private lemma hasLaw_stCoord (k : ℕ) :
    HasLaw (fun w ↦ (stCoord k w : ℝ)) (expMeasure (1 : ℝ≥0)) poissonStreamMeasure :=
  (hasLaw_eval_poissonStream k).congr <|
    (ae_pos_of_hasLaw_expMeasure (hasLaw_eval_poissonStream k)).mono fun w hw ↦
      Real.coe_toNNReal (w k) hw.le

private lemma measurable_stBefore (t : ℝ≥0) : Measurable (stBefore t) :=
  measurable_pi_iff.mpr fun k ↦ Measurable.ite
    (measurableSet_lt measurable_const (measurable_renewalCountNat measurable_stCoord t))
    (measurable_stCoord k).coe_nnreal_real measurable_const

private lemma measurable_stRestart (t : ℝ≥0) : Measurable (stRestart t) :=
  measurable_pi_iff.mpr fun k ↦ (measurable_renewalRestart measurable_stCoord t k).coe_nnreal_real

private lemma mp_stRestart (t : ℝ≥0) :
    MeasurePreserving (stRestart t) poissonStreamMeasure poissonStreamMeasure where
  measurable := measurable_stRestart t
  map_eq := by
    have hcomp := (identDistrib_renewalRestart_of_expMeasure measurable_stCoord
      iIndepFun_stCoord hasLaw_stCoord t).comp
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).coe_nnreal_real)
    have hae : (fun (w : ℕ → ℝ) k ↦ (stCoord k w : ℝ)) =ᵐ[poissonStreamMeasure] id :=
      (ae_all_iff.mpr fun k ↦ ae_pos_of_hasLaw_expMeasure (hasLaw_eval_poissonStream k)).mono
        fun w hw ↦ funext fun k ↦ Real.coe_toNNReal (w k) (hw k).le
    exact hcomp.map_eq.trans (by
      change poissonStreamMeasure.map (fun w k ↦ (stCoord k w : ℝ)) = poissonStreamMeasure
      rw [Measure.map_congr hae, Measure.map_id])

private lemma indep_stBefore_stRestart (t : ℝ≥0) :
    IndepFun (stBefore t) (stRestart t) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ≥0)) := isProbabilityMeasure_expMeasure one_pos
  let L : Measure (ℝ × (ℕ → ℝ≥0)) := (expMeasure (1 : ℝ≥0)).prod
    (Measure.infinitePi fun _ : ℕ ↦ poissonStreamMeasure.map (stCoord 0))
  let join : ℝ × (ℕ → ℝ≥0) → ℕ → ℝ := fun p k ↦ match k with | 0 => p.1 | n + 1 => (p.2 n : ℝ)
  have hjoin : Measurable join := measurable_pi_iff.mpr fun k ↦ by
    cases k with
    | zero => exact measurable_fst
    | succ n => exact ((measurable_pi_apply n).comp measurable_snd).coe_nnreal_real
  have hrest_eq : stRestart t =
      join ∘ fun w ↦ ((renewalExcess stCoord t w : ℝ), renewalUnusedTail stCoord t w) := by
    funext w k; cases k with
    | zero => simp [join, stRestart, renewalRestart_zero]
    | succ n =>
      simp [join, stRestart, renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm]
  let extPref (n : ℕ) (u : Fin n → ℝ≥0) (k : ℕ) : ℝ :=
    if h : k < n then (u ⟨k, h⟩ : ℝ) else (t : ℝ) + 1
  have hextPref (n : ℕ) : Measurable (extPref n) := measurable_pi_iff.mpr fun k ↦ by
    by_cases h : k < n
    · simpa [extPref, h] using (measurable_pi_apply (⟨k, h⟩ : Fin n)).coe_nnreal_real
    · simp [extPref, h]
  have hfactor : ∀ {A C : Set (ℕ → ℝ)}, MeasurableSet A → MeasurableSet C →
      poissonStreamMeasure (stBefore t ⁻¹' A ∩ stRestart t ⁻¹' C) =
        poissonStreamMeasure (stBefore t ⁻¹' A) * L (join ⁻¹' C) := by
    intro A C hA hC
    let D (n : ℕ) : Set (ℕ → ℝ) :=
      {w | (fun i : Fin n ↦ stCoord i w) ∈ extPref n ⁻¹' A ∧ renewalCountNat stCoord t w = n}
    have hD_m (n : ℕ) : MeasurableSet (D n) :=
      ((measurable_pi_iff.mpr fun i : Fin n ↦ measurable_stCoord i) (hextPref n hA)).inter
        ((measurable_renewalCountNat measurable_stCoord t) (measurableSet_singleton n))
    have hD_d : Pairwise (Disjoint on D) := fun _ _ hij ↦
      disjoint_left.mpr fun _ hi hj ↦ hij (hi.2.symm.trans hj.2)
    have hpreA : stBefore t ⁻¹' A = ⋃ n, D n := by
      ext w; simp only [mem_preimage, mem_iUnion, D, mem_ofPred_eq]
      refine ⟨fun hw ↦ ⟨renewalCountNat stCoord t w, ?_, rfl⟩, fun ⟨n, hw, hn⟩ ↦ ?_⟩
      · rwa [show extPref (renewalCountNat stCoord t w) (fun i ↦ stCoord i w) = stBefore t w from
          funext fun k ↦ by simp only [extPref, stBefore]; split_ifs <;> rfl]
      · rwa [← show extPref n (fun i ↦ stCoord i w) = stBefore t w from
          funext fun k ↦ by simp only [extPref, stBefore, hn]; split_ifs <;> rfl]
    have hslice (n : ℕ) : poissonStreamMeasure (D n ∩ stRestart t ⁻¹' C) =
        poissonStreamMeasure (D n) * L (join ⁻¹' C) := by
      have hY : Measurable fun w ↦
          ((renewalExcess stCoord t w : ℝ), renewalUnusedTail stCoord t w) :=
        ((measurable_renewalExcess measurable_stCoord t).coe_nnreal_real).prodMk
          (measurable_renewalUnusedTail measurable_stCoord t)
      rw [show D n ∩ stRestart t ⁻¹' C = (fun w ↦ ((renewalExcess stCoord t w : ℝ),
            renewalUnusedTail stCoord t w)) ⁻¹' (join ⁻¹' C) ∩ D n by
          rw [inter_comm, hrest_eq, preimage_comp],
        ← Measure.restrict_apply (hY (hjoin hC)), ← Measure.map_apply hY (hjoin hC),
        map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
          measurable_stCoord iIndepFun_stCoord hasLaw_stCoord n (hextPref n hA) t,
        smul_apply, smul_eq_mul]
    rw [hpreA, iUnion_inter, measure_iUnion (fun i j hij ↦ (hD_d hij).mono inter_subset_left
        inter_subset_left) (fun n ↦ (hD_m n).inter (measurable_stRestart t hC)),
      tsum_congr hslice, ENNReal.tsum_mul_right, measure_iUnion hD_d hD_m]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A C hA hC
  rw [hfactor hA hC, ← show poissonStreamMeasure (stRestart t ⁻¹' C) = L (join ⁻¹' C) by
    simpa using hfactor MeasurableSet.univ hC]

private def smpBefore {V : Type*} (rate s : ℝ) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V
  | .inl u => stBefore s.toNNReal (ω (.inl u))
  | .inr (u, v) => stBefore (rate * s).toNNReal (ω (.inr (u, v)))

private def smpRestart {V : Type*} (rate s : ℝ) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V
  | .inl u => stRestart s.toNNReal (ω (.inl u))
  | .inr (u, v) => stRestart (rate * s).toNNReal (ω (.inr (u, v)))

private lemma measurable_smpBefore {V : Type*} (rate s : ℝ) :
    Measurable (smpBefore (V := V) rate s) := measurable_pi_iff.mpr fun i ↦ by
  rcases i with _ | ⟨_, _⟩ <;> exact (measurable_stBefore _).comp (measurable_pi_apply _)

private lemma mp_smpRestart {V : Type*} (rate s : ℝ) :
    MeasurePreserving (smpRestart (V := V) rate s)
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) where
  measurable := measurable_pi_iff.mpr fun i ↦ by
    rcases i with _ | ⟨_, _⟩ <;> exact (measurable_stRestart _).comp (measurable_pi_apply _)
  map_eq := by
    let g : ContactStreamIndex V → (ℕ → ℝ) → ℕ → ℝ
      | .inl _ => stRestart s.toNNReal | .inr _ => stRestart (rate * s).toNNReal
    rw [show smpRestart (V := V) rate s = fun ω i ↦ g i (ω i) by funext ω i; rcases i <;> rfl,
      contactGraphicalMeasure_def, Measure.infinitePi_map_pi _ fun i ↦ by
        rcases i with _ | ⟨_, _⟩ <;> exact measurable_stRestart _]
    simp_rw [show ∀ i, poissonStreamMeasure.map (g i) = poissonStreamMeasure from fun i ↦ by
      rcases i with _ | ⟨_, _⟩ <;> exact (mp_stRestart _).map_eq]

private lemma indep_smpBefore_smpRestart {V : Type*} (rate s : ℝ) :
    IndepFun (smpBefore (V := V) rate s) (smpRestart (V := V) rate s)
      (contactGraphicalMeasure V) := by
  let f : ContactStreamIndex V → (ℕ → ℝ) → ℕ → ℝ
    | .inl _ => stBefore s.toNNReal | .inr _ => stBefore (rate * s).toNNReal
  let g : ContactStreamIndex V → (ℕ → ℝ) → ℕ → ℝ
    | .inl _ => stRestart s.toNNReal | .inr _ => stRestart (rate * s).toNNReal
  have hf (i) : Measurable (f i) := by rcases i with _ | ⟨_, _⟩ <;> exact measurable_stBefore _
  have hg (i) : Measurable (g i) := by rcases i with _ | ⟨_, _⟩ <;> exact measurable_stRestart _
  have hfg (i) : IndepFun (f i) (g i) poissonStreamMeasure := by
    rcases i with _ | ⟨_, _⟩ <;> exact indep_stBefore_stRestart _
  rw [show smpBefore (V := V) rate s = fun ω i ↦ f i (ω i) by funext ω i; rcases i <;> rfl,
    show smpRestart (V := V) rate s = fun ω i ↦ g i (ω i) by funext ω i; rcases i <;> rfl,
    contactGraphicalMeasure_def]
  let X : ContactStreamIndex V → Bool → ContactGraphicalSample V → ℕ → ℝ :=
    fun i b ω ↦ if b then g i (ω i) else f i (ω i)
  have hXm (i b) : Measurable (X i b) := by
    cases b; exacts [(hf i).comp (measurable_pi_apply i), (hg i).comp (measurable_pi_apply i)]
  have h1 : iIndepFun (fun i ω ↦ (X i · ω)) (Measure.infinitePi fun _ ↦ poissonStreamMeasure) :=
    iIndepFun_infinitePi (X := fun i x (b : Bool) ↦ if b then g i x else f i x) fun i ↦
      measurable_pi_iff.mpr fun b ↦ by cases b; exacts [hf i, hg i]
  have h2 (i) : iIndepFun (X i) (Measure.infinitePi fun _ ↦ poissonStreamMeasure) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S E hE
    have hmp := measurePreserving_eval_infinitePi
      (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) i
    by_cases ht : true ∈ S <;> by_cases hf' : false ∈ S
    · have hS : S = {false, true} := by ext b; cases b <;> simp [ht, hf']
      subst hS; simp only [Finset.prod_pair (by decide : false ≠ true), Finset.mem_insert,
        Finset.mem_singleton, iInter_iInter_eq_or_left, iInter_iInter_eq_left, X,
        Bool.false_eq_true, ↓reduceIte]
      have hEf := hE false (by simp); have hEt := hE true (by simp)
      change Measure.infinitePi _ ((fun ω : ContactGraphicalSample V ↦ ω i) ⁻¹'
        (f i ⁻¹' E false ∩ g i ⁻¹' E true)) = _
      rw [hmp.measure_preimage ((hf i hEf).inter (hg i hEt)).nullMeasurableSet,
        (hfg i).measure_inter_preimage_eq_mul _ _ hEf hEt,
        ← hmp.measure_preimage (hf i hEf).nullMeasurableSet,
        ← hmp.measure_preimage (hg i hEt).nullMeasurableSet]; rfl
    · have hS : S = {true} := by ext b; cases b <;> simp [ht, hf']
      subst hS; simp
    · have hS : S = {false} := by ext b; cases b <;> simp [ht, hf']
      subst hS; simp
    · have hS : S = ∅ := by ext b; cases b <;> simp [ht, hf']
      subst hS; simp
  exact ((iIndepFun_uncurry' hXm h1 h2).indepFun_set {p | p.2 = false} {p | p.2 = true}
    (disjoint_left.mpr fun _ h1 h2 ↦ Bool.false_ne_true (h1.symm.trans h2))
    fun p ↦ hXm p.1 p.2).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply ⟨(i, false), rfl⟩)
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply ⟨(i, true), rfl⟩)

private lemma ae_nonexpl_graphical {V : Type*} [Countable V] :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ i : ContactStreamIndex V, Tendsto (fun n ↦ arrival stCoord n (ω i)) atTop atTop :=
  ae_all_iff.mpr fun i ↦ (measurePreserving_eval_infinitePi
    (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) i).quasiMeasurePreserving.ae
    (ae_tendsto_arrival_atTop_of_expMeasure iIndepFun_stCoord hasLaw_stCoord)

private lemma ae_noArr_at {V : Type*} [Countable V] {rate : ℝ} (hr : 0 < rate) (s : ℝ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      (∀ (u : V) (n : ℕ), recoveryArrival u n ω ≠ s) ∧
      (∀ (u v : V) (n : ℕ), streamArrival rate n (ω (.inr (u, v))) ≠ s) := by
  have hcoord (i : ContactStreamIndex V) {r : ℝ} (hpos : 0 < r) (n : ℕ) :
      ∀ᵐ ω ∂(contactGraphicalMeasure V), streamArrival r n (ω i) ≠ s := by
    have hmp := measurePreserving_eval_infinitePi
      (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) i
    rw [ae_iff, contactGraphicalMeasure_def,
      show {a : ContactGraphicalSample V | ¬ streamArrival r n (a i) ≠ s} =
        eval i ⁻¹' {w | streamArrival r n w = s} by ext a; simp,
      hmp.measure_preimage (measurableSet_eq_fun (measurable_streamArrival r n)
        measurable_const).nullMeasurableSet]
    exact poissonStreamMeasure_streamArrival_eq_zero hpos n s
  exact (ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun n ↦ hcoord (.inl u) one_pos n).and
    (ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ ae_all_iff.mpr fun n ↦ hcoord (.inr (u, v)) hr n)

private lemma exists_arr_stRestart_iff {r s τ : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hτ : 0 ≤ τ)
    {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival stCoord n w) atTop atTop)
    (hno : ∀ n : ℕ, streamArrival r n w ≠ s) :
    (∃ n : ℕ, streamArrival r n (stRestart (r * s).toNNReal w) = τ) ↔
      (∃ m : ℕ, streamArrival r m w = s + τ) := by
  let t : ℝ≥0 := (r * s).toNNReal
  have ht : (t : ℝ) = r * s := Real.coe_toNNReal (r * s) (mul_nonneg hr.le hs)
  let N := renewalCountNat stCoord t w
  have hshift (n : ℕ) : s + streamArrival r n (stRestart t w) = streamArrival r (N + n) w := by
    have hpart : streamPartialSum (n + 1) (stRestart t w) =
        (arrival (renewalRestart stCoord t) (n + 1) w : ℝ) := by
      simp only [streamPartialSum_eq_sum, arrival_def, NNReal.coe_sum, stRestart]
      exact Finset.sum_congr rfl fun _ _ ↦ max_eq_left (NNReal.coe_nonneg _)
    have hadd := congrArg NNReal.toReal (add_arrival_renewalRestart hlim t n)
    simp only [NNReal.coe_add, ht, coe_arrival_stCoord] at hadd
    simp only [streamArrival_def, hr, ↓reduceIte, hpart]
    rw [show s + (arrival (renewalRestart stCoord t) (n + 1) w : ℝ) / r =
        (r * s + (arrival (renewalRestart stCoord t) (n + 1) w : ℝ)) / r by field_simp, hadd]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨N + n, by rw [← hshift n, hn]⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  have hm_ge : N ≤ m := by
    by_contra hlt
    have harr : (arrival stCoord (m + 1) w : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (le_renewalCountNat_iff hlim).mp (not_le.mp hlt)
    have h1 : streamArrival r m w ≤ s := by
      rw [streamArrival_def, ite_eq_left hr, div_le_iff₀ hr, ← coe_arrival_stCoord]; linarith [ht]
    exact hno m (le_antisymm h1 (by linarith))
  refine ⟨m - N, ?_⟩
  have hEq := hshift (m - N); rw [Nat.add_sub_of_le hm_ge, hm] at hEq; linarith

private lemma exists_arr_stBefore_iff {r s τ : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hτ : τ ≤ s)
    {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival stCoord n w) atTop atTop) :
    (∃ n : ℕ, streamArrival r n (stBefore (r * s).toNNReal w) = τ) ↔
      (∃ n : ℕ, streamArrival r n w = τ) := by
  let t : ℝ≥0 := (r * s).toNNReal
  have ht : (t : ℝ) = r * s := Real.coe_toNNReal (r * s) (mul_nonneg hr.le hs)
  let N := renewalCountNat stCoord t w
  have hlt (n : ℕ) (hn : n < N) :
      streamPartialSum (n + 1) (stBefore t w) = streamPartialSum (n + 1) w := by
    rw [streamPartialSum_eq_sum, streamPartialSum_eq_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hkN : k < N := lt_of_lt_of_le (Finset.mem_range.mp hk) hn
      simp [stBefore, N, hkN, stCoord, Real.coe_toNNReal']
  have hge (n : ℕ) (hn : N ≤ n) : r * s < streamPartialSum (n + 1) (stBefore t w) := by
    have h1 := Finset.single_le_sum (f := fun k ↦ max (stBefore t w k) 0)
      (fun _ _ ↦ le_max_right _ 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have h2 : stBefore t w N = r * s + 1 := by simp [stBefore, N, ht]
    rw [streamPartialSum_eq_sum]; linarith [le_max_left (stBefore t w N) 0]
  constructor
  · rintro ⟨n, hn⟩
    have hnN : n < N := by
      by_contra hg; rw [streamArrival_def, ite_eq_left hr, div_eq_iff hr.ne'] at hn
      linarith [hge n (not_lt.mp hg), mul_le_mul_of_nonneg_left hτ hr.le]
    exact ⟨n, by
      rw [streamArrival_def, ite_eq_left hr, hlt n hnN] at hn
      rwa [streamArrival_def, ite_eq_left hr]⟩
  · rintro ⟨n, hn⟩
    have hnN : n < N := by
      rw [streamArrival_def, ite_eq_left hr, div_eq_iff hr.ne'] at hn
      refine Nat.lt_of_succ_le ((le_renewalCountNat_iff hlim).mpr ?_)
      exact_mod_cast (show (arrival stCoord (n + 1) w : ℝ) ≤ (t : ℝ) by
        rw [coe_arrival_stCoord, ht, hn]; nlinarith)
    exact ⟨n, by
      rw [streamArrival_def, ite_eq_left hr, hlt n hnN]
      rwa [streamArrival_def, ite_eq_left hr] at hn⟩

private lemma hasOpenPath_of_agree {V : Type*} {G : SimpleGraph V} {rate a b : ℝ}
    {E₁ E₂ : HarrisEnv V} {u v : V}
    (hrec : ∀ x τ, a ≤ τ → τ ≤ b → (τ ∈ E₁.recoveries x ↔ τ ∈ E₂.recoveries x))
    (harr : ∀ x y τ, a ≤ τ → τ ≤ b →
      (E₁.HasActiveArrow G rate x y τ ↔ E₂.HasActiveArrow G rate x y τ)) :
    E₁.HasOpenPath G rate a u b v ↔ E₂.HasOpenPath G rate a u b v := by
  have hdir : ∀ {E₁ E₂ : HarrisEnv V} {a b : ℝ} {u v : V},
      (∀ x τ, a ≤ τ → τ ≤ b → (τ ∈ E₁.recoveries x ↔ τ ∈ E₂.recoveries x)) →
      (∀ x y τ, a ≤ τ → τ ≤ b →
        (E₁.HasActiveArrow G rate x y τ ↔ E₂.HasActiveArrow G rate x y τ)) →
      E₁.HasOpenPath G rate a u b v → E₂.HasOpenPath G rate a u b v := by
    intro E₁ E₂ a b u v hr ha hp; induction hp with
    | residence h12 hf =>
      exact .residence h12 ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hm ↦
        (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf τ hτ ((hr _ τ hτ.1 hτ.2).mpr hm))
    | arrowStep h1τ hτ2 hf ha' _ ih =>
      refine .arrowStep h1τ hτ2 ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hm ↦
          (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf τ hτ ((hr _ τ hτ.1 (hτ.2.trans hτ2)).mpr hm))
        ((ha _ _ _ h1τ hτ2).mp ha') (ih (fun x τ h1 h2 ↦ hr x τ (h1τ.trans h1) h2)
          (fun x y τ h1 h2 ↦ ha x y τ (h1τ.trans h1) h2))
  exact ⟨hdir hrec harr, hdir (fun x τ h1 h2 ↦ (hrec x τ h1 h2).symm)
    (fun x y τ h1 h2 ↦ (harr x y τ h1 h2).symm)⟩

private lemma hasOpenPath_smpRestart_iff {V : Type*} {G : SimpleGraph V} {rate s a b : ℝ}
    (hr : 0 < rate) (hs : 0 ≤ s) (ha : 0 ≤ a) {u v : V} {ω : ContactGraphicalSample V}
    (hlim : ∀ i : ContactStreamIndex V, Tendsto (fun n ↦ arrival stCoord n (ω i)) atTop atTop)
    (hno_rec : ∀ (x : V) (n : ℕ), recoveryArrival x n ω ≠ s)
    (hno_arr : ∀ (x y : V) (n : ℕ), streamArrival rate n (ω (.inr (x, y))) ≠ s) :
    (canonicalHarrisEnv rate (smpRestart rate s ω)).HasOpenPath G rate a u b v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath G rate (s + a) u (s + b) v := by
  rw [← HarrisEnv.hasOpenPath_timeShift_iff]
  refine hasOpenPath_of_agree (fun x τ h1 _ ↦ ?_) (fun x y τ h1 _ ↦ ?_)
  · simpa [HarrisEnv.mem_recoveries_timeShift, mem_recoveries_canonicalHarrisEnv_iff,
      recoveryArrival_def, smpRestart, one_mul] using
      exists_arr_stRestart_iff one_pos hs (ha.trans h1) (hlim (.inl x)) (hno_rec x)
  · simp only [HarrisEnv.hasActiveArrow_timeShift_iff, hasActiveArrow_canonicalHarrisEnv_iff,
      smpRestart]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_arr_stRestart_iff hr hs (ha.trans h1) (hlim (.inr (x, y))) (hno_arr x y)

private lemma hasOpenPath_smpBefore_iff {V : Type*} {G : SimpleGraph V} {rate s a b : ℝ}
    (hr : 0 < rate) (hs : 0 ≤ s) (hb : b ≤ s) {u v : V} {ω : ContactGraphicalSample V}
    (hlim : ∀ i : ContactStreamIndex V, Tendsto (fun n ↦ arrival stCoord n (ω i)) atTop atTop) :
    (canonicalHarrisEnv rate (smpBefore rate s ω)).HasOpenPath G rate a u b v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath G rate a u b v :=
  hasOpenPath_of_agree
    (fun x τ _ h2 ↦ by
      simpa [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, smpBefore, one_mul] using
        exists_arr_stBefore_iff one_pos hs (h2.trans hb) (hlim (.inl x)))
    (fun x y τ _ h2 ↦ by
      simp only [hasActiveArrow_canonicalHarrisEnv_iff, smpBefore]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
        exists_arr_stBefore_iff hr hs (h2.trans hb) (hlim (.inr (x, y))))

end Helpers

/-! ### Characterization of `starLeavesBeforeFirstRecovery` and Lemma A.3 -/

section TailNR

/-- On a star graph started from `{none}`, a leaf `i` is infected at the center's first recovery
time `R = recoveryArrival none 0 ω` iff an active arrow `none → some i` occurs at some `τ ∈ [0, R)`
and `some i` has no recovery on `[τ, R]`. -/
theorem mem_starInfectedLeaves_firstRecovery_iff {k : ℕ} {lam : ℝ}
    {ω : ContactGraphicalSample (Option (Fin k))} {i : Fin k} :
    i ∈ starInfectedLeaves k lam (recoveryArrival (none : Option (Fin k)) 0 ω) {none} ω ↔
      ∃ τ : ℝ, 0 ≤ τ ∧ τ < recoveryArrival (none : Option (Fin k)) 0 ω ∧
        (canonicalHarrisEnv lam ω).HasActiveArrow
          (starGraph (none : Option (Fin k))) lam none (some i) τ ∧
        (canonicalHarrisEnv lam ω).IsRecoveryFree (some i) τ
          (recoveryArrival (none : Option (Fin k)) 0 ω) := by
  set G := starGraph (none : Option (Fin k)); set R := recoveryArrival (none : Option (Fin k)) 0 ω
  rw [mem_starInfectedLeaves, HarrisEnv.mem_infectedSet]
  constructor
  · rintro ⟨u, rfl, hp⟩
    have haux : ∀ {s t : ℝ} {a b : Option (Fin k)},
        (canonicalHarrisEnv lam ω).HasOpenPath G lam s a t b → t = R → b = some i →
        (a = some i ∧ (canonicalHarrisEnv lam ω).IsRecoveryFree (some i) s R) ∨
        ∃ τ : ℝ, s ≤ τ ∧ τ < R ∧ (canonicalHarrisEnv lam ω).HasActiveArrow G lam none (some i) τ ∧
          (canonicalHarrisEnv lam ω).IsRecoveryFree (some i) τ R := by
      intro s t a b hpath; induction hpath with
      | residence _ hf => rintro rfl rfl; exact Or.inl ⟨rfl, hf⟩
      | @arrowStep s m t u w v hsm hmt hfree harr _ ih =>
        rintro rfl rfl
        rcases ih rfl rfl with ⟨rfl, hfree_i⟩ | ⟨τ, hmτ, hτR, harr', hfree'⟩
        · have hu : u = none := (starGraph_adj.mp harr.adj).2.resolve_right (Option.some_ne_none i)
          subst hu
          have hne : m ≠ R := fun hmR ↦
            (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree m ⟨hsm, le_rfl⟩ (hmR ▸ ⟨0, rfl⟩)
          exact Or.inr ⟨m, hsm, lt_of_le_of_ne hmt hne, harr, hfree_i⟩
        · exact Or.inr ⟨τ, hsm.trans hmτ, hτR, harr', hfree'⟩
    exact (haux hp rfl rfl).resolve_left fun h ↦ (Option.some_ne_none i).symm h.1
  · rintro ⟨τ, h0τ, hτR, harr, hfree_i⟩
    refine ⟨none, rfl, .arrowStep h0τ hτR.le ?_ harr (.residence hτR.le hfree_i)⟩
    rw [HarrisEnv.isRecoveryFree_iff]; rintro σ ⟨_, hστ⟩ ⟨n, rfl⟩
    have hle : R ≤ recoveryArrival (none : Option (Fin k)) n ω :=
      monotone_streamArrival 1 _ (Nat.zero_le n)
    linarith

private lemma leaf_pair_indep_chernoff {k : ℕ} {lam s h : ℝ} (hlam0 : 0 < lam) (hh0 : 0 < h) :
    let P := contactGraphicalMeasure (Option (Fin k))
    let Y : Fin k → ContactGraphicalSample (Option (Fin k)) → ℝ := fun i ω ↦
      Set.indicator {ω' | streamArrival lam 0 (smpRestart lam s ω' (.inr (none, some i))) < h ∧
          h < recoveryArrival (some i) 0 (smpRestart lam s ω')} 1 ω
    iIndepFun Y P ∧ (∀ i, Measurable (Y i)) ∧
      ∀ i, ∫ ω, Y i ω ∂P = (1 - Real.exp (-lam * h)) * Real.exp (-h) := by
  intro P Y
  let Z : Fin k → ContactGraphicalSample (Option (Fin k)) → ℝ := fun i ω ↦
    Set.indicator {ω' | streamArrival lam 0 (ω' (.inr (none, some i))) < h ∧
        h < recoveryArrival (some i) 0 ω'} 1 ω
  have hZ_meas (i : Fin k) : Measurable (Z i) := measurable_const.indicator <|
    (measurableSet_lt ((measurable_streamArrival lam 0).comp (measurable_pi_apply _))
      measurable_const).inter
      (measurableSet_lt measurable_const (measurable_recoveryArrival (some i) 0))
  have hmp := mp_smpRestart (V := Option (Fin k)) lam s
  have hY_meas (i : Fin k) : Measurable (Y i) := (hZ_meas i).comp hmp.measurable
  have hY_indep : iIndepFun Y P := by
    let grp : Fin k → Set (ContactStreamIndex (Option (Fin k))) :=
      fun i ↦ {.inr (none, some i), .inl (some i)}
    have hZ_indep : iIndepFun Z P :=
      (iIndepFun_restrict_pairwise_disjoint (S := grp) fun i j hij ↦
        disjoint_left.mpr fun x h1 h2 ↦ by
          rcases h1 with rfl | rfl <;> rcases h2 with h1 | h2 <;> simp_all).comp
      (fun i g ↦ Set.indicator {g' : grp i → ℕ → ℝ |
        streamArrival lam 0 (g' ⟨.inr (none, some i), by simp [grp]⟩) < h ∧
        h < streamArrival 1 0 (g' ⟨.inl (some i), by simp [grp]⟩)} 1 g)
      (fun i ↦ measurable_const.indicator <|
        (measurableSet_lt ((measurable_streamArrival lam 0).comp (measurable_pi_apply _))
          measurable_const).inter
        (measurableSet_lt measurable_const
          ((measurable_streamArrival 1 0).comp (measurable_pi_apply _))))
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hY_meas]
    have h1 : P.map (fun ω i ↦ Y i ω) = P.map (fun ω i ↦ Z i ω) := by
      rw [show (fun ω i ↦ Y i ω) = (fun ω i ↦ Z i ω) ∘ smpRestart lam s from rfl,
        ← Measure.map_map (measurable_pi_iff.mpr hZ_meas) hmp.measurable, hmp.map_eq]
    have h2 (i : Fin k) : P.map (Y i) = P.map (Z i) := by
      rw [show Y i = Z i ∘ smpRestart lam s from rfl,
        ← Measure.map_map (hZ_meas i) hmp.measurable, hmp.map_eq]
    simp_rw [h1, h2]; exact (iIndepFun_iff_map_fun_eq_infinitePi_map hZ_meas).mp hZ_indep
  refine ⟨hY_indep, hY_meas, fun i ↦ ?_⟩
  let E₁ : Set (ℕ → ℝ) := {w | streamArrival lam 0 w < h}
  let E₂ : Set (ℕ → ℝ) := {w | h < streamArrival 1 0 w}
  have hE₁ : MeasurableSet E₁ := measurableSet_lt (measurable_streamArrival lam 0) measurable_const
  have hE₂ : MeasurableSet E₂ := measurableSet_lt measurable_const (measurable_streamArrival 1 0)
  have hint_eq : ∫ ω, Y i ω ∂P = ∫ ω, Z i ω ∂P := by
    have hmap := integral_map (μ := P) hmp.measurable.aemeasurable (hZ_meas i).aestronglyMeasurable
    rw [show P.map (smpRestart lam s) = P from hmp.map_eq] at hmap; exact hmap.symm
  have hind_pair := (iIndepFun_eval_contactGraphicalMeasure (Option (Fin k))).indepFun
    (i := .inr (none, some i)) (j := .inl (some i)) (by simp)
  have hev (idx : ContactStreamIndex (Option (Fin k))) {E : Set (ℕ → ℝ)} (hE : MeasurableSet E) :
      P.real ((fun ω ↦ ω idx) ⁻¹' E) = poissonStreamMeasure.real E := by
    simp only [P, contactGraphicalMeasure_def, measureReal_def]
    rw [(measurePreserving_eval_infinitePi
      (fun _ : ContactStreamIndex (Option (Fin k)) ↦ poissonStreamMeasure) idx).measure_preimage
      hE.nullMeasurableSet]
  rw [hint_eq, show Z i = Set.indicator ((fun ω ↦ ω (.inr (none, some i))) ⁻¹' E₁ ∩
      (fun ω ↦ ω (.inl (some i))) ⁻¹' E₂) 1 from rfl,
    integral_indicator_one ((hE₁.preimage (measurable_pi_apply _)).inter
      (hE₂.preimage (measurable_pi_apply _))),
    measureReal_def, hind_pair.measure_inter_preimage_eq_mul E₁ E₂ hE₁ hE₂, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, hev _ hE₁, hev _ hE₂,
    poissonStreamMeasure_real_firstArrival_lt hlam0 hh0.le,
    poissonStreamMeasure_real_firstArrival_gt one_pos hh0.le, neg_one_mul]

private def NonCenterSet (k : ℕ) : Set (ContactStreamIndex (Option (Fin k))) :=
  {idx | idx ≠ .inl none}

private def leafActivePair {k : ℕ} (lam : ℝ) (i : Fin k) :
    Set (ℝ × (NonCenterSet k → ℕ → ℝ)) :=
  {q | ∃ n : ℕ, 0 ≤ streamArrival lam n (q.2 ⟨.inr (none, some i), by simp [NonCenterSet]⟩) ∧
    streamArrival lam n (q.2 ⟨.inr (none, some i), by simp [NonCenterSet]⟩) < q.1 ∧
    ∀ j : ℕ, ¬ (streamArrival lam n (q.2 ⟨.inr (none, some i), by simp [NonCenterSet]⟩) ≤
        streamArrival 1 j (q.2 ⟨.inl (some i), by simp [NonCenterSet]⟩) ∧
      streamArrival 1 j (q.2 ⟨.inl (some i), by simp [NonCenterSet]⟩) ≤ q.1)}

private lemma measurableSet_leafActivePair {k : ℕ} (lam : ℝ) (i : Fin k) :
    MeasurableSet (leafActivePair lam i) := by
  have heq : leafActivePair lam i = ⋃ n : ℕ,
      {q : ℝ × (NonCenterSet k → ℕ → ℝ) |
        0 ≤ streamArrival lam n (q.2 ⟨.inr (none, some i), by simp [NonCenterSet]⟩)} ∩
      {q | streamArrival lam n (q.2 ⟨.inr (none, some i), by simp [NonCenterSet]⟩) < q.1} ∩
      ⋂ j : ℕ, ({q | streamArrival 1 j (q.2 ⟨.inl (some i), by simp [NonCenterSet]⟩) <
          streamArrival lam n (q.2 ⟨.inr (none, some i), by simp [NonCenterSet]⟩)} ∪
        {q | q.1 < streamArrival 1 j (q.2 ⟨.inl (some i), by simp [NonCenterSet]⟩)}) := by
    ext q
    simp only [leafActivePair, mem_iUnion, mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq]
    refine exists_congr fun n ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun j ↦ ?_⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun j _ ↦
        (h3 j).elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩⟩
    by_contra h'; push Not at h'; exact h3 j h'
  rw [heq]; refine MeasurableSet.iUnion fun n ↦ ?_
  have hA : Measurable fun q : ℝ × (NonCenterSet k → ℕ → ℝ) ↦
      streamArrival lam n (q.2 ⟨.inr (none, some i), by simp [NonCenterSet]⟩) :=
    (measurable_streamArrival lam n).comp ((measurable_pi_apply _).comp measurable_snd)
  have hR (j : ℕ) : Measurable fun q : ℝ × (NonCenterSet k → ℕ → ℝ) ↦
      streamArrival 1 j (q.2 ⟨.inl (some i), by simp [NonCenterSet]⟩) :=
    (measurable_streamArrival 1 j).comp ((measurable_pi_apply _).comp measurable_snd)
  exact ((measurableSet_le measurable_const hA).inter (measurableSet_lt hA measurable_fst)).inter
    (MeasurableSet.iInter fun j ↦
      (measurableSet_lt (hR j) hA).union (measurableSet_lt measurable_fst (hR j)))

private lemma leafActiveBefore_fixed_r_bound {k : ℕ} {lam r : ℝ} {m : ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hr : 0 < r)
    (hm : (m : ℝ) ≤ lam * (k : ℝ) * min r 1 / 12) :
    (contactGraphicalMeasure (Option (Fin k))).real
      {ω | (∑ i : Fin k, Set.indicator (leafActivePair lam i) (fun _ ↦ (1 : ℕ))
        (r, fun idx : NonCenterSet k ↦ ω idx.1)) < m} ≤
      Real.exp (-lam * (k : ℝ) * min r 1 / 48) := by
  let P := contactGraphicalMeasure (Option (Fin k))
  set s := max (r - 1) 0; set h := min r 1
  have hs0 : 0 ≤ s := le_max_right _ _; have hh0 : 0 < h := lt_min hr one_pos
  have hh1 : h ≤ 1 := min_le_right _ _
  have hsh : s + h = r := by
    simp only [s, h]; rcases le_total r 1 with h1 | h1
    · rw [max_eq_right (by linarith), min_eq_left h1, zero_add]
    · rw [max_eq_left (by linarith), min_eq_right h1]; ring
  obtain ⟨hZ_ind, hZ_meas, hZ_exp⟩ := leaf_pair_indep_chernoff (k := k) (s := s) hlam0 hh0
  let Z : Fin k → ContactGraphicalSample (Option (Fin k)) → ℝ := fun i ω ↦
    Set.indicator {ω' | streamArrival lam 0 (smpRestart lam s ω' (.inr (none, some i))) < h ∧
      h < recoveryArrival (some i) 0 (smpRestart lam s ω')} 1 ω
  have hsum_exp : lam * (k : ℝ) * h / 6 ≤ ∑ i : Fin k, ∫ ω, Z i ω ∂P := by
    calc lam * (k : ℝ) * h / 6 = ∑ _i : Fin k, (lam * h / 6) := by simp; ring
      _ ≤ ∑ i : Fin k, ∫ ω, Z i ω ∂P := Finset.sum_le_sum fun i _ ↦ by
          rw [hZ_exp i]; have h0 : 0 ≤ lam * h := mul_nonneg hlam0.le hh0.le
          have h1 : lam * h / 2 ≤ 1 - Real.exp (-lam * h) := by
            have := exp_neg_le_one_sub_add_sq h0; have : lam * h ≤ 1 := by nlinarith
            rw [neg_mul]; nlinarith
          have h2 : (1 / 3 : ℝ) ≤ Real.exp (-h) :=
            exp_neg_one_ge_third.trans (Real.exp_le_exp.mpr (by linarith))
          nlinarith
  have hae_sub : ∀ᵐ ω ∂P,
      (∑ i : Fin k, Set.indicator (leafActivePair lam i) (fun _ ↦ (1 : ℕ))
        (r, fun idx : NonCenterSet k ↦ ω idx.1)) < m →
      ∑ i : Fin k, Z i ω ≤ (1 - 1 / 2) * ∑ i : Fin k, ∫ ω', Z i ω' ∂P := by
    filter_upwards [ae_nonexpl_graphical (V := Option (Fin k)),
      ae_noArr_at (V := Option (Fin k)) hlam0 s] with ω hlim ⟨hno_rec, hno_arr⟩ hmem
    have hle_nat : ∑ i : Fin k, Z i ω ≤
        ((∑ i : Fin k, Set.indicator (leafActivePair lam i) (fun _ ↦ (1 : ℕ))
          (r, fun idx : NonCenterSet k ↦ ω idx.1) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases h1 : streamArrival lam 0 (smpRestart lam s ω (.inr (none, some i))) < h ∧
          h < recoveryArrival (some i) 0 (smpRestart lam s ω)
      · have hact : (r, fun idx : NonCenterSet k ↦ ω idx.1) ∈ leafActivePair lam i := by
          have hτ'0 : 0 ≤ streamArrival lam 0 (smpRestart lam s ω (.inr (none, some i))) := by
            simp only [streamArrival_def, hlam0, ↓reduceIte]
            exact div_nonneg (streamPartialSum_nonneg _ _) hlam0.le
          obtain ⟨n, hn⟩ := (exists_arr_stRestart_iff hlam0 hs0 hτ'0
            (hlim (.inr (none, some i))) (hno_arr none (some i))).mp ⟨0, rfl⟩
          refine ⟨n, by rw [hn]; linarith, by rw [hn]; linarith [h1.1, hsh], fun j ⟨hj1, hj2⟩ ↦ ?_⟩
          obtain ⟨j', hj'⟩ := (exists_arr_stRestart_iff one_pos hs0
            (by rw [hn] at hj1; linarith : 0 ≤ streamArrival 1 j (ω (.inl (some i))) - s)
            (hlim (.inl (some i))) (hno_rec (some i))).mpr ⟨j, by ring⟩
          rw [one_mul] at hj'
          have hle' : recoveryArrival (some i) 0 (smpRestart lam s ω) ≤
              streamArrival 1 j' (stRestart s.toNNReal (ω (.inl (some i)))) := by
            simpa [recoveryArrival_def, smpRestart] using
              monotone_streamArrival 1 _ (Nat.zero_le j')
          linarith [h1.2, hj', hj2, hsh]
        simp [Z, Set.indicator_apply, h1, hact]
      · simp only [Z, Set.indicator_apply, mem_ofPred_eq, h1, ↓reduceIte]; exact Nat.cast_nonneg _
    have hlt_m : ((∑ i : Fin k, Set.indicator (leafActivePair lam i) (fun _ ↦ (1 : ℕ))
        (r, fun idx : NonCenterSet k ↦ ω idx.1) : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmem.le
    linarith
  have hmono : P.real {ω | (∑ i : Fin k, Set.indicator (leafActivePair lam i) (fun _ ↦ (1 : ℕ))
        (r, fun idx : NonCenterSet k ↦ ω idx.1)) < m} ≤
      P.real {ω | ∑ i : Fin k, Z i ω ≤ (1 - 1 / 2) * ∑ i : Fin k, ∫ ω', Z i ω' ∂P} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  calc P.real _ ≤ _ := hmono
    _ ≤ Real.exp (-(∑ i : Fin k, ∫ ω', Z i ω' ∂P) * (1 / 2 : ℝ) ^ 2 / 2) :=
        hZ_ind.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
          (fun i _ ↦ (hZ_meas i).aemeasurable)
          (fun i _ ↦ ae_of_all _ fun ω ↦ by
            simp only [Set.indicator_apply, Pi.one_apply]; split_ifs <;> simp) (by norm_num)
    _ ≤ Real.exp (-lam * (k : ℝ) * h / 48) := Real.exp_le_exp.mpr (by linarith)

private lemma integral_exp_tail_bound {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hax : 1 ≤ a * x) :
    ∫ r, (if r ≤ 12 * x then (1 : ℝ) else Real.exp (-a * min r 1 / 48)) ∂(expMeasure 1) ≤
      108 * x := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set c := a / 48; have hc : 0 < c := by positivity
  have hinv : 1 / a ≤ x := (div_le_iff₀ ha).mpr (by linarith)
  have h48 : 1 / c ≤ 48 * x := by
    have h2 : 1 / c = 48 * (1 / a) := by simp only [c]; field_simp
    linarith [mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 48)]
  let f : ℝ → ℝ := fun r ↦ if r ≤ 12 * x then 1 else Real.exp (-a * min r 1 / 48)
  have hf_meas : Measurable f := Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const (((measurable_id.min measurable_const).const_mul _).div_const _).exp
  have hint_f : Integrable f (expMeasure 1) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 <| ae_of_all _ fun r ↦ by
      rw [Real.norm_of_nonneg (by simp only [f]; split_ifs <;> positivity)]
      simp only [f]; split_ifs with hr; · exact le_rfl
      · exact Real.exp_le_one_iff.mpr (by
          have := mul_nonneg ha.le (le_min (by linarith : (0 : ℝ) ≤ r) zero_le_one); linarith)
  let g₁ : ℝ → ℝ := Set.indicator (Ioc (0 : ℝ) (12 * x)) 1
  let g₂ : ℝ → ℝ := fun r ↦ Real.exp (-c * r)
  have hint1 : Integrable g₁ (expMeasure 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hint2 : Integrable g₂ (expMeasure 1) := by
    have : -c ∈ integrableExpSet id (expMeasure 1) := by
      rw [integrableExpSet_id_expMeasure one_pos]; exact mem_Iio.mpr (by linarith)
    exact this
  have hle_int : ∫ r, f r ∂(expMeasure 1) ≤
      (∫ r, g₁ r ∂(expMeasure 1)) + (∫ r, g₂ r ∂(expMeasure 1)) +
      ∫ _r, Real.exp (-c) ∂(expMeasure 1) := by
    calc ∫ r, f r ∂(expMeasure 1)
        ≤ ∫ r, ((g₁ r + g₂ r) + Real.exp (-c)) ∂(expMeasure 1) := by
          refine integral_mono_ae hint_f ((hint1.add hint2).add (integrable_const _)) ?_
          filter_upwards [ae_pos_expMeasure 1] with r hr0
          by_cases h1 : r ≤ 12 * x
          · have hm : r ∈ Ioc (0 : ℝ) (12 * x) := ⟨hr0, h1⟩
            simp only [f, g₁, g₂, h1, ↓reduceIte, Set.indicator_of_mem hm, Pi.one_apply]
            linarith [Real.exp_pos (-c * r), Real.exp_pos (-c)]
          · simp only [f, g₁, g₂, h1, ↓reduceIte,
              Set.indicator_of_notMem (fun h : r ∈ Ioc 0 (12 * x) ↦ h1 h.2), zero_add]
            rcases le_total r 1 with hr1 | hr1
            · rw [min_eq_left hr1, show -a * r / 48 = -c * r by simp only [c]; ring]
              linarith [Real.exp_pos (-c)]
            · rw [min_eq_right hr1, show -a * 1 / 48 = -c by simp only [c]; ring]
              linarith [Real.exp_pos (-c * r)]
      _ = (∫ r, (g₁ r + g₂ r) ∂(expMeasure 1)) + ∫ _r, Real.exp (-c) ∂(expMeasure 1) :=
          integral_add (hint1.add hint2) (integrable_const _)
      _ = _ := by rw [integral_add hint1 hint2]
  have hI1 : ∫ r, g₁ r ∂(expMeasure 1) ≤ 12 * x := by
    simp only [g₁, integral_indicator_one measurableSet_Ioc]
    have hle := measureReal_mono (μ := expMeasure 1)
      (show Ioc (0 : ℝ) (12 * x) ⊆ (Ioi (12 * x))ᶜ from fun _ hr ↦ by simp [hr.2])
    rw [probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_Ioi_expMeasure one_pos,
      ite_eq_left (by positivity : (0 : ℝ) ≤ 12 * x), one_mul] at hle
    linarith [Real.add_one_le_exp (-(12 * x))]
  have hI2 : ∫ r, g₂ r ∂(expMeasure 1) ≤ 48 * x := by
    have hmgf := mgf_id_expMeasure one_pos (t := -c) (by linarith)
    simp only [mgf, id] at hmgf; simp only [g₂]; rw [hmgf]
    exact (one_div_le_one_div_of_le hc (by linarith : c ≤ 1 - -c)).trans h48
  have hI3 : ∫ _r, Real.exp (-c) ∂(expMeasure 1) ≤ 48 * x := by
    rw [integral_const, probReal_univ, one_smul]; exact (exp_neg_le_inv hc).trans h48
  linarith

/-- **Lemma A.3 (`lem:tail_N_R`)**: There exists a universal constant `a ≥ 1` such that for all
`k : ℕ`, `0 < λ ≤ 1`, and `0 < x ≤ 1 / a`, the probability that strictly fewer than `⌊λ k x⌋₊`
leaves are infected at the center's first recovery time is at most `a * x`. -/
theorem exists_starLeavesBeforeFirstRecovery_tail_le :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (k : ℕ) (lam x : ℝ), 0 < lam → lam ≤ 1 → 0 < x → x ≤ 1 / a →
      (contactGraphicalMeasure (Option (Fin k))).real
        {ω | (starLeavesBeforeFirstRecovery k lam ω : ℝ) < ↑⌊lam * (k : ℝ) * x⌋₊} ≤ a * x := by
  refine ⟨108, by norm_num, fun k lam x hlam0 hlam1 hx0 hxa ↦ ?_⟩
  set m := ⌊lam * (k : ℝ) * x⌋₊
  by_cases hm0 : m = 0
  · rw [show {ω | (starLeavesBeforeFirstRecovery k lam ω : ℝ) < (m : ℝ)} = ∅ by ext ω; simp [hm0],
      measureReal_empty]; exact mul_nonneg (by norm_num) hx0.le
  have hlkx : 1 ≤ lam * (k : ℝ) * x :=
    le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0) (Nat.floor_le (by positivity))
  have hlk_pos : 0 < lam * (k : ℝ) := by
    by_contra h; push Not at h; linarith [mul_nonpos_of_nonpos_of_nonneg h hx0.le]
  let P := contactGraphicalMeasure (Option (Fin k))
  let X : ContactGraphicalSample (Option (Fin k)) → ℝ := recoveryArrival none 0
  let Y : ContactGraphicalSample (Option (Fin k)) → NonCenterSet k → ℕ → ℝ := fun ω i ↦ ω i.1
  have hX_meas : Measurable X := measurable_recoveryArrival none 0
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hind : IndepFun X Y P := by
    have hbase := indepFun_restrict_sets (V := Option (Fin k))
      (S := {.inl none}) (T := NonCenterSet k)
      (disjoint_left.mpr fun _ h1 h2 ↦ h2 (mem_singleton_iff.mp h1))
    have hcomp := hbase.comp ((measurable_streamArrival 1 0).comp
      (measurable_pi_apply (⟨.inl none, mem_singleton _⟩ :
        ({.inl none} : Set (ContactStreamIndex (Option (Fin k))))))) measurable_id
    exact hcomp
  let E : Set (ℝ × (NonCenterSet k → ℕ → ℝ)) :=
    {p | (∑ i : Fin k, Set.indicator (leafActivePair lam i) (fun _ ↦ (1 : ℕ)) p) < m}
  have hE_meas : MeasurableSet E := measurableSet_lt
    (Finset.measurable_sum _ fun i _ ↦
      measurable_const.indicator (measurableSet_leafActivePair lam i)) measurable_const
  have hpre : {ω | (starLeavesBeforeFirstRecovery k lam ω : ℝ) < ↑m} =
      {ω | (X ω, Y ω) ∈ E} := by
    ext ω; classical
    simp only [mem_ofPred_eq, Nat.cast_lt, starLeavesBeforeFirstRecovery_def,
      starInfectedLeaves, Finset.card_filter, E]
    refine Iff.of_eq (congrArg (· < m) (Finset.sum_congr rfl fun i _ ↦ ?_))
    have hiff : some i ∈ (canonicalHarrisEnv lam ω).infectedSet
          (starGraph (none : Option (Fin k))) lam {none} (X ω) ↔
        (X ω, Y ω) ∈ leafActivePair lam i := by
      rw [← mem_starInfectedLeaves, mem_starInfectedLeaves_firstRecovery_iff]
      simp only [X, Y, leafActivePair, mem_ofPred_eq, hasActiveArrow_canonicalHarrisEnv_iff,
        HarrisEnv.isRecoveryFree_iff, mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def,
        mem_Icc]
      constructor
      · rintro ⟨_, h0, hlt, ⟨_, _, n, rfl⟩, hf⟩
        exact ⟨n, h0, hlt, fun j hj ↦ hf _ hj ⟨j, rfl⟩⟩
      · rintro ⟨n, h0, hlt, hno⟩
        refine ⟨streamArrival lam n (ω (.inr (none, some i))), h0, hlt,
          ⟨starGraph_center_adj (Option.some_ne_none i).symm, hlam0, n, rfl⟩, ?_⟩
        rintro _ h1 ⟨j, rfl⟩; exact hno j h1
    by_cases h : (X ω, Y ω) ∈ leafActivePair lam i
    · rw [ite_eq_left (hiff.mpr h), Set.indicator_of_mem h]
    · rw [ite_eq_right (mt hiff.mp h), Set.indicator_of_notMem h]
  let f : ℝ → ℝ := fun r ↦ if r ≤ 12 * x then 1 else Real.exp (-lam * (k : ℝ) * min r 1 / 48)
  have hf_meas : Measurable f := Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const (((measurable_id.min measurable_const).const_mul _).div_const _).exp
  have hf0 : ∀ r, 0 ≤ f r := fun r ↦ by simp only [f]; split_ifs <;> positivity
  have hf1 : ∀ r, f r ≤ 1 := fun r ↦ by
    simp only [f]; split_ifs with hr; · exact le_rfl
    · exact Real.exp_le_one_iff.mpr (by
        have := mul_nonneg hlk_pos.le (le_min (by linarith : (0 : ℝ) ≤ r) zero_le_one); linarith)
  have hbound (r : ℝ) : P.real {ω | (r, Y ω) ∈ E} ≤ f r := by
    simp only [f]; split_ifs with hr; · exact measureReal_le_one
    · push Not at hr
      have hm_le : (m : ℝ) ≤ lam * (k : ℝ) * min r 1 / 12 := by
        have h1 : (m : ℝ) ≤ lam * (k : ℝ) * x := Nat.floor_le (by positivity)
        have h3 := mul_le_mul_of_nonneg_left (le_min hr.le (by linarith) : 12 * x ≤ min r 1)
          hlk_pos.le
        linarith
      exact leafActiveBefore_fixed_r_bound hlam0 hlam1 (by linarith) hm_le
  have hstep1 : P.real {ω | (starLeavesBeforeFirstRecovery k lam ω : ℝ) < ↑m} ≤
      ∫ r, f r ∂(expMeasure 1) := by
    rw [hpre]
    refine (measureReal_mem_prod_le_of_indepFun hX_meas hY_meas hind hE_meas
      hf_meas hf0 hf1 hbound).trans_eq ?_
    rw [← (hasLaw_recoveryArrival_zero (V := Option (Fin k)) none).map_eq,
      integral_map hX_meas.aemeasurable hf_meas.aestronglyMeasurable]
  exact hstep1.trans (by simpa only [f, neg_mul] using integral_exp_tail_bound hlk_pos hx0 hlkx)

end TailNR

/-! ### One-step star metastability (Lemma A.4) -/

section MetastableStep

private lemma poissonStreamMeasure_real_noArrival_Ioo_fin {lam : ℝ} (hlam : 0 < lam) :
    ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → Monotone a →
      (∀ (i : Fin n) (h : i.1 + 1 < n), b i ≤ a ⟨i.1 + 1, h⟩) →
      poissonStreamMeasure.real
        {w | ∀ i : Fin n, ∀ m : ℕ, ¬ (a i < streamArrival lam m w ∧ streamArrival lam m w < b i)} ≤
        Real.exp (-lam * ∑ i : Fin n, (b i - a i))
  | 0, _, _, _, _, _, _ => by simp
  | n + 1, a, b, ha0, hab, hma, hsep => by
    set s := b 0; have hs0 : 0 ≤ s := (ha0 0).trans (hab 0)
    let Eall := {w | ∀ i : Fin (n + 1), ∀ m : ℕ,
      ¬ (a i < streamArrival lam m w ∧ streamArrival lam m w < b i)}
    let E₁ := {w | ∀ m : ℕ, ¬ (a 0 < streamArrival lam m w ∧ streamArrival lam m w < b 0)}
    let E₂ := {w | ∀ i : Fin n, ∀ m : ℕ,
      ¬ (a i.succ - s < streamArrival lam m w ∧ streamArrival lam m w < b i.succ - s)}
    have hE_meas (u v : ℝ) : MeasurableSet
        {w | ∀ m : ℕ, ¬ (u < streamArrival lam m w ∧ streamArrival lam m w < v)} := by
      rw [show {w | ∀ m : ℕ, ¬ (u < streamArrival lam m w ∧ streamArrival lam m w < v)} =
          ⋂ m : ℕ, ({w | streamArrival lam m w ≤ u} ∪ {w | v ≤ streamArrival lam m w}) by
        ext w; simp only [mem_iInter, mem_union, mem_ofPred_eq]
        exact forall_congr' fun m ↦ ⟨fun h ↦ by by_contra h'; push Not at h'; exact h h',
          fun h ⟨_, _⟩ ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩]
      exact MeasurableSet.iInter fun m ↦
        (measurableSet_le (measurable_streamArrival lam m) measurable_const).union
        (measurableSet_le measurable_const (measurable_streamArrival lam m))
    have hE₂ : MeasurableSet E₂ := by
      rw [show E₂ = ⋂ i : Fin n, {w | ∀ m : ℕ,
          ¬ (a i.succ - s < streamArrival lam m w ∧ streamArrival lam m w < b i.succ - s)} by
        ext w; simp [E₂]]
      exact MeasurableSet.iInter fun i ↦ hE_meas _ _
    have hno (t : ℝ) : ∀ᵐ w ∂poissonStreamMeasure, ∀ m : ℕ, streamArrival lam m w ≠ t :=
      ae_all_iff.mpr fun m ↦ by
        rw [ae_iff]; simpa using poissonStreamMeasure_streamArrival_eq_zero hlam m t
    have hlim_ae := ae_tendsto_arrival_atTop_of_expMeasure iIndepFun_stCoord hasLaw_stCoord
    have ha'0 (i : Fin n) : 0 ≤ a i.succ - s := by
      have h1 := hsep 0 (Nat.succ_lt_succ (Nat.zero_lt_of_lt i.isLt))
      simp only [Fin.val_zero, zero_add] at h1
      have h2 := hma (a := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt i.isLt)⟩) (b := i.succ)
        (Nat.succ_le_succ (Nat.zero_le _))
      linarith
    have hae_sub : ∀ᵐ w ∂poissonStreamMeasure,
        w ∈ Eall → stBefore (lam * s).toNNReal w ∈ E₁ ∧ stRestart (lam * s).toNNReal w ∈ E₂ := by
      filter_upwards [hlim_ae, hno s] with w hlim hns hw
      refine ⟨fun m ⟨h1, h2⟩ ↦ ?_, fun i m ⟨h1, h2⟩ ↦ ?_⟩
      · obtain ⟨m', hm'⟩ := (exists_arr_stBefore_iff hlam hs0 h2.le hlim).mp ⟨m, rfl⟩
        exact hw 0 m' ⟨hm' ▸ h1, hm' ▸ h2⟩
      · obtain ⟨m', hm'⟩ := (exists_arr_stRestart_iff hlam hs0 ((ha'0 i).trans h1.le) hlim hns).mp
          ⟨m, rfl⟩
        exact hw i.succ m' ⟨by linarith, by linarith⟩
    have hstep1 : poissonStreamMeasure.real Eall ≤
        poissonStreamMeasure.real (stBefore (lam * s).toNNReal ⁻¹' E₁) *
        poissonStreamMeasure.real E₂ := by
      have h2 := (indep_stBefore_stRestart (lam * s).toNNReal).measure_inter_preimage_eq_mul
        E₁ E₂ (hE_meas _ _) hE₂
      have h3 := (mp_stRestart (lam * s).toNNReal).measure_preimage hE₂.nullMeasurableSet
      calc poissonStreamMeasure.real Eall
          ≤ poissonStreamMeasure.real (stBefore (lam * s).toNNReal ⁻¹' E₁ ∩
              stRestart (lam * s).toNNReal ⁻¹' E₂) :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
        _ = _ := by simp only [measureReal_def, h2, ENNReal.toReal_mul, h3]
    have hE₁_le : poissonStreamMeasure.real (stBefore (lam * s).toNNReal ⁻¹' E₁) ≤
        Real.exp (-lam * (b 0 - a 0)) := by
      have hpos0 : ∀ᵐ w ∂poissonStreamMeasure, 0 < streamArrival lam 0 w :=
        (ae_pos_of_hasLaw_expMeasure (hasLaw_eval_poissonStream 0)).mono fun w hw ↦ by
          simp only [streamArrival_def, hlam, ↓reduceIte, streamPartialSum_succ,
            streamPartialSum_zero, zero_add, max_eq_left hw.le]; exact div_pos hw hlam
      have hae1 : ∀ᵐ w ∂poissonStreamMeasure, stBefore (lam * s).toNNReal w ∈ E₁ →
          b 0 - a 0 ≤ streamArrival lam 0 (stRestart (lam * a 0).toNNReal w) := by
        filter_upwards [hlim_ae, hno (a 0),
          (mp_stRestart (lam * a 0).toNNReal).quasiMeasurePreserving.ae hpos0] with
          w hlim hna0 hpos hw
        by_contra hlt; push Not at hlt
        obtain ⟨m, hm⟩ := (exists_arr_stRestart_iff hlam (ha0 0) hpos.le hlim hna0).mp ⟨0, rfl⟩
        obtain ⟨m', hm'⟩ := (exists_arr_stBefore_iff hlam hs0 (by linarith) hlim).mpr ⟨m, hm⟩
        exact hw m' ⟨by linarith, by linarith⟩
      have hcompl := probReal_compl_eq_one_sub (μ := poissonStreamMeasure)
        (measurableSet_lt (measurable_streamArrival lam 0) (measurable_const (a := b 0 - a 0)))
      rw [show {w : ℕ → ℝ | streamArrival lam 0 w < b 0 - a 0}ᶜ =
          {w | b 0 - a 0 ≤ streamArrival lam 0 w} by ext w; simp,
        poissonStreamMeasure_real_firstArrival_lt hlam (sub_nonneg.mpr (hab 0))] at hcompl
      have hmp0 := (mp_stRestart (lam * a 0).toNNReal).measure_preimage
        (measurableSet_le (measurable_const (a := b 0 - a 0))
          (measurable_streamArrival lam 0)).nullMeasurableSet
      calc poissonStreamMeasure.real (stBefore (lam * s).toNNReal ⁻¹' E₁)
          ≤ poissonStreamMeasure.real (stRestart (lam * a 0).toNNReal ⁻¹'
              {w | b 0 - a 0 ≤ streamArrival lam 0 w}) :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae1)
        _ = Real.exp (-lam * (b 0 - a 0)) := by
            rw [measureReal_def, hmp0, ← measureReal_def]; linarith
    have hIH : poissonStreamMeasure.real E₂ ≤
        Real.exp (-lam * ∑ i : Fin n, (b i.succ - a i.succ)) := by
      simpa [E₂, sub_sub_sub_cancel_right] using
        poissonStreamMeasure_real_noArrival_Ioo_fin hlam n
          (fun i ↦ a i.succ - s) (fun i ↦ b i.succ - s) ha'0
          (fun i ↦ sub_le_sub_right (hab i.succ) s)
          (fun i j hij ↦ sub_le_sub_right (hma (Fin.succ_le_succ_iff.mpr hij)) s)
          (fun i hi ↦ sub_le_sub_right (hsep i.succ (Nat.succ_lt_succ hi)) s)
    calc poissonStreamMeasure.real Eall
        ≤ Real.exp (-lam * (b 0 - a 0)) * Real.exp (-lam * ∑ i : Fin n, (b i.succ - a i.succ)) :=
          hstep1.trans (mul_le_mul hE₁_le hIH measureReal_nonneg (Real.exp_pos _).le)
      _ = Real.exp (-lam * ∑ i : Fin (n + 1), (b i - a i)) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]; ring_nf

private def waitAfter (lam t d : ℝ) (w : ℕ → ℝ) : ℝ :=
  ⨅ n : ℕ, if t < streamArrival lam n w then min d (streamArrival lam n w - t) else d

private lemma waitAfter_bdd {lam t d : ℝ} (hd : 0 ≤ d) (w : ℕ → ℝ) :
    BddBelow (range fun n : ℕ ↦
      if t < streamArrival lam n w then min d (streamArrival lam n w - t) else d) :=
  ⟨0, forall_mem_range.mpr fun _ ↦ by split_ifs with h; exacts [le_min hd (by linarith), hd]⟩

private lemma waitAfter_le {lam t d : ℝ} (hd : 0 ≤ d) (w : ℕ → ℝ) : waitAfter lam t d w ≤ d :=
  (ciInf_le (waitAfter_bdd hd w) 0).trans (by split_ifs; exacts [min_le_left _ _, le_rfl])

private lemma waitAfter_nonneg {lam t d : ℝ} (hd : 0 ≤ d) (w : ℕ → ℝ) : 0 ≤ waitAfter lam t d w :=
  le_ciInf fun _ ↦ by split_ifs with h; exacts [le_min hd (by linarith), hd]

private lemma measurable_waitAfter (lam t d : ℝ) : Measurable (waitAfter lam t d) :=
  Measurable.iInf fun n ↦ Measurable.ite
    (measurableSet_lt measurable_const (measurable_streamArrival lam n))
    (measurable_const.min ((measurable_streamArrival lam n).sub measurable_const)) measurable_const

private lemma measurable_waitAfter_comp {α : Type*} [MeasurableSpace α] (lam : ℝ)
    {ft fd : α → ℝ} {fw : α → ℕ → ℝ} (hft : Measurable ft) (hfd : Measurable fd)
    (hfw : Measurable fw) : Measurable fun a ↦ waitAfter lam (ft a) (fd a) (fw a) :=
  Measurable.iInf fun n ↦ Measurable.ite
    (measurableSet_lt hft ((measurable_streamArrival lam n).comp hfw))
    (hfd.min (((measurable_streamArrival lam n).comp hfw).sub hft)) hfd

private lemma waitAfter_eq_min_stRestart {lam t d : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) (hd : 0 ≤ d)
    {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival stCoord n w) atTop atTop)
    (hno : ∀ m : ℕ, streamArrival lam m w ≠ t)
    (hpos : 0 < streamArrival lam 0 (stRestart (lam * t).toNNReal w)) :
    waitAfter lam t d w = min d (streamArrival lam 0 (stRestart (lam * t).toNNReal w)) := by
  apply le_antisymm
  · obtain ⟨n, hn⟩ := (exists_arr_stRestart_iff hlam ht hpos.le hlim hno).mp ⟨0, rfl⟩
    exact (ciInf_le (waitAfter_bdd hd w) n).trans
      (by rw [ite_eq_left (by linarith : t < streamArrival lam n w), hn, add_sub_cancel_left])
  · refine le_ciInf fun n ↦ ?_; split_ifs with hlt
    · refine min_le_min_left d ?_
      obtain ⟨m, hm⟩ := (exists_arr_stRestart_iff hlam ht (sub_nonneg.mpr hlt.le) hlim hno).mpr
        ⟨n, by ring⟩
      exact (monotone_streamArrival lam _ (Nat.zero_le m)).trans_eq hm
    · exact min_le_left _ _

private lemma waitAfter_stBefore_eq {lam t₀ t₁ : ℝ} (hlam : 0 < lam) (ht0 : 0 ≤ t₀) (h01 : t₀ ≤ t₁)
    {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival stCoord n w) atTop atTop) :
    waitAfter lam t₀ (t₁ - t₀) (stBefore (lam * t₁).toNNReal w) = waitAfter lam t₀ (t₁ - t₀) w := by
  have hd : 0 ≤ t₁ - t₀ := sub_nonneg.mpr h01; have ht1 : 0 ≤ t₁ := ht0.trans h01
  have hle_dir (u v : ℕ → ℝ)
      (hiff : ∀ τ ≤ t₁, (∃ n, streamArrival lam n u = τ) → ∃ m, streamArrival lam m v = τ) :
      waitAfter lam t₀ (t₁ - t₀) v ≤ waitAfter lam t₀ (t₁ - t₀) u := by
    refine le_ciInf fun n ↦ ?_; split_ifs with hlt
    · rcases le_total (streamArrival lam n u) t₁ with hle | hge
      · obtain ⟨m, hm⟩ := hiff _ hle ⟨n, rfl⟩
        exact (ciInf_le (waitAfter_bdd hd v) m).trans (by rw [hm, ite_eq_left hlt])
      · rw [min_eq_left (by linarith)]; exact waitAfter_le hd v
    · exact waitAfter_le hd v
  exact le_antisymm
    (hle_dir w _ fun τ hτ h ↦ (exists_arr_stBefore_iff hlam ht1 hτ hlim).mpr h)
    (hle_dir _ w fun τ hτ h ↦ (exists_arr_stBefore_iff hlam ht1 hτ hlim).mp h)

private lemma waitAfter_stRestart_eq {lam s t d : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) (hst : s ≤ t)
    (hd : 0 ≤ d) {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival stCoord n w) atTop atTop)
    (hno : ∀ m : ℕ, streamArrival lam m w ≠ s) :
    waitAfter lam (t - s) d (stRestart (lam * s).toNNReal w) = waitAfter lam t d w := by
  apply le_antisymm
  · refine le_ciInf fun n ↦ ?_; split_ifs with hlt
    · obtain ⟨m, hm⟩ := (exists_arr_stRestart_iff hlam hs
        (by linarith : 0 ≤ streamArrival lam n w - s) hlim hno).mpr ⟨n, by ring⟩
      refine (ciInf_le (waitAfter_bdd hd _) m).trans ?_
      rw [hm, ite_eq_left (by linarith), show streamArrival lam n w - s - (t - s) =
        streamArrival lam n w - t by ring]
    · exact waitAfter_le hd _
  · refine le_ciInf fun m ↦ ?_; split_ifs with hlt
    · obtain ⟨n, hn⟩ := (exists_arr_stRestart_iff hlam hs (by linarith) hlim hno).mp ⟨m, rfl⟩
      refine (ciInf_le (waitAfter_bdd hd _) n).trans ?_
      rw [hn, ite_eq_left (by linarith), show s + streamArrival lam m (stRestart _ w) - t =
        streamArrival lam m (stRestart _ w) - (t - s) by ring]
    · exact waitAfter_le hd _

private def waitStep {k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty) (lam u d : ℝ)
    (ω : ContactGraphicalSample (Option (Fin k))) : ℝ :=
  S.inf' hS fun i ↦ waitAfter lam u d (ω (.inr (some i, none)))

private lemma measurable_waitStep {k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty) (lam u d : ℝ) :
    Measurable (waitStep S hS lam u d) :=
  measurable_finset_inf' hS fun i _ ↦ (measurable_waitAfter lam u d).comp
    (measurable_pi_apply (Sum.inr (some i, none) : ContactStreamIndex (Option (Fin k))))

private lemma star_min_exp_lintegral {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((lam * (S.card : ℝ) / 2) *
      S.inf' hS fun i ↦ streamArrival lam 0 (ω (.inr (some i, none)))))
      ∂(contactGraphicalMeasure (Option (Fin k))) = 2 := by
  let P := contactGraphicalMeasure (Option (Fin k))
  have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have _ : Nonempty S := hS.to_subtype
  have hZ_law : HasLaw (fun ω ↦ Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr hS.to_subtype) (fun i : S ↦ ω (.inr (some i.1, none)) 0))
      (expMeasure ((S.card : ℝ) * 1)) P := by
    have hind : iIndepFun (fun (i : S) (ω : ContactGraphicalSample (Option (Fin k))) ↦
        ω (.inr (some i.1, none)) 0) P :=
      ((iIndepFun_eval_contactGraphicalMeasure (Option (Fin k))).precomp
        fun i j h ↦ Subtype.ext (Option.some_injective _ (Prod.mk.inj (Sum.inr.inj h)).1)).comp
        (fun _ w ↦ w 0) fun _ ↦ measurable_pi_apply 0
    simpa [Fintype.card_coe] using
      hasLaw_min_iid_expMeasure one_pos hind fun i : S ↦ hasLaw_coord_zero (.inr (some i.1, none))
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp ((lam * (S.card : ℝ) / 2) *
        S.inf' hS fun i ↦ streamArrival lam 0 (ω (.inr (some i, none))))) =
      ENNReal.ofReal (Real.exp (((S.card : ℝ) / 2) * Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr hS.to_subtype)
        (fun i : S ↦ ω (.inr (some i.1, none)) 0))) := by
    filter_upwards [ae_all_iff.mpr fun i : S ↦
      ae_pos_of_hasLaw_expMeasure (hasLaw_coord_zero (.inr (some i.1, none)))] with ω hpos
    congr 2
    have hinf : (S.inf' hS fun i ↦ streamArrival lam 0 (ω (.inr (some i, none)))) =
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hS.to_subtype)
          (fun i : S ↦ ω (.inr (some i.1, none)) 0)) / lam := by
      apply le_antisymm
      · rw [le_div_iff₀ hlam, Finset.le_inf'_iff]; intro i _
        have hi := Finset.inf'_le (f := fun j ↦ streamArrival lam 0 (ω (.inr (some j, none)))) i.2
        rw [show streamArrival lam 0 (ω (.inr (some i.1, none))) =
          ω (.inr (some i.1, none)) 0 / lam by
            simp [streamArrival_def, hlam, max_eq_left (hpos i).le]] at hi
        exact (le_div_iff₀ hlam).mp hi
      · rw [Finset.le_inf'_iff]; intro i hi
        have hi' := Finset.inf'_le (f := fun j : S ↦ ω (.inr (some j.1, none)) 0)
          (Finset.mem_univ ⟨i, hi⟩)
        rw [show streamArrival lam 0 (ω (.inr (some i, none))) =
          ω (.inr (some i, none)) 0 / lam by
            simp [streamArrival_def, hlam, max_eq_left (hpos ⟨i, hi⟩).le]]
        exact div_le_div_of_nonneg_right hi' hlam.le
    rw [hinf]; field_simp
  have hmem : Integrable (fun x : ℝ ↦ Real.exp (((S.card : ℝ) / 2) * x))
      (expMeasure ((S.card : ℝ) * 1)) := by
    have h : (S.card : ℝ) / 2 ∈ integrableExpSet id (expMeasure ((S.card : ℝ) * 1)) := by
      rw [integrableExpSet_id_expMeasure (by linarith)]; exact mem_Iio.mpr (by linarith)
    exact h
  have hfm : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (((S.card : ℝ) / 2) * x)) :=
    (measurable_const.mul measurable_id).exp.ennreal_ofReal
  rw [lintegral_congr_ae hae, ← lintegral_map' hfm.aemeasurable hZ_law.aemeasurable,
    hZ_law.map_eq, ← ofReal_integral_eq_lintegral_ofReal hmem
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hmgf := mgf_id_expMeasure (r := (S.card : ℝ) * 1) (t := (S.card : ℝ) / 2)
    (by linarith) (by linarith)
  simp only [mgf, id] at hmgf
  rw [hmgf, show (S.card : ℝ) * 1 / ((S.card : ℝ) * 1 - (S.card : ℝ) / 2) = 2 by field_simp; ring]
  simp

private lemma star_waiting_sum_lintegral_le {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ (n : ℕ) (s : Fin (n + 1) → ℝ), 0 ≤ s 0 → Monotone s →
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((lam * (S.card : ℝ) / 2) *
        ∑ j : Fin n, waitStep S hS lam (s j.castSucc) (s j.succ - s j.castSucc) ω))
        ∂(contactGraphicalMeasure (Option (Fin k))) ≤ 2 ^ n
  | 0, _, _, _ => by simp
  | n + 1, s, h0, hmono => by
    let P := contactGraphicalMeasure (Option (Fin k))
    set θ := lam * (S.card : ℝ) / 2; set t₁ := s 1
    have ht1 : 0 ≤ t₁ := h0.trans (hmono (Fin.zero_le _))
    let W0 := waitStep S hS lam (s 0) (t₁ - s 0)
    let Wtail : ContactGraphicalSample (Option (Fin k)) → ℝ := fun ω ↦
      ∑ j : Fin n, waitStep S hS lam (s j.succ.castSucc - t₁) (s j.succ.succ - s j.succ.castSucc) ω
    have hW0_m : Measurable W0 := measurable_waitStep S hS lam _ _
    have hWt_m : Measurable Wtail :=
      Finset.measurable_sum _ fun _ _ ↦ measurable_waitStep S hS lam _ _
    have hae_eq : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (θ *
          ∑ j : Fin (n + 1), waitStep S hS lam (s j.castSucc) (s j.succ - s j.castSucc) ω)) =
        ENNReal.ofReal (Real.exp (θ * W0 (smpBefore lam t₁ ω))) *
        ENNReal.ofReal (Real.exp (θ * Wtail (smpRestart lam t₁ ω))) := by
      filter_upwards [ae_nonexpl_graphical (V := Option (Fin k)),
        ae_noArr_at (V := Option (Fin k)) hlam t₁] with ω hlim ⟨_, hno⟩
      rw [Fin.sum_univ_succ, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      · congr 3; simp only [W0, waitStep, smpBefore]
        exact le_antisymm
          (Finset.le_inf' _ _ fun i hi ↦ (Finset.inf'_le _ hi).trans_eq
            (waitAfter_stBefore_eq hlam h0 (hmono (Fin.zero_le _)) (hlim _)).symm)
          (Finset.le_inf' _ _ fun i hi ↦ (Finset.inf'_le _ hi).trans_eq
            (waitAfter_stBefore_eq hlam h0 (hmono (Fin.zero_le _)) (hlim _)))
      · congr 3; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1j := hmono (Fin.succ_le_succ_iff.mpr (Fin.zero_le j.castSucc))
        have hd := sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j.succ))
        simp only [waitStep, smpRestart]
        exact le_antisymm
          (Finset.le_inf' _ _ fun i hi ↦ (Finset.inf'_le _ hi).trans_eq
            (waitAfter_stRestart_eq hlam ht1 h1j hd (hlim _) (hno _ _)).symm)
          (Finset.le_inf' _ _ fun i hi ↦ (Finset.inf'_le _ hi).trans_eq
            (waitAfter_stRestart_eq hlam ht1 h1j hd (hlim _) (hno _ _)))
    have hind := (indep_smpBefore_smpRestart (V := Option (Fin k)) lam t₁).comp
      (hW0_m.const_mul θ).exp.ennreal_ofReal (hWt_m.const_mul θ).exp.ennreal_ofReal
    have hsplit : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ *
          ∑ j : Fin (n + 1), waitStep S hS lam (s j.castSucc) (s j.succ - s j.castSucc) ω)) ∂P =
        (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * W0 (smpBefore lam t₁ ω))) ∂P) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Wtail (smpRestart lam t₁ ω))) ∂P) := by
      rw [lintegral_congr_ae hae_eq]
      exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        ((hW0_m.const_mul θ).exp.ennreal_ofReal.comp (measurable_smpBefore lam t₁))
        ((hWt_m.const_mul θ).exp.ennreal_ofReal.comp (mp_smpRestart lam t₁).measurable) hind
    have hfirst : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * W0 (smpBefore lam t₁ ω))) ∂P ≤ 2 := by
      have hmp := mp_smpRestart (V := Option (Fin k)) lam (s 0)
      have hae_le : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (θ * W0 (smpBefore lam t₁ ω))) ≤
          ENNReal.ofReal (Real.exp (θ * (S.inf' hS fun i ↦
            streamArrival lam 0 (smpRestart lam (s 0) ω (.inr (some i, none)))))) := by
        have hpos_s0 : ∀ᵐ ω ∂P, ∀ i : Fin k,
            0 < streamArrival lam 0 (smpRestart lam (s 0) ω (.inr (some i, none))) := by
          refine ae_all_iff.mpr fun i ↦ ?_
          have h0 : ∀ᵐ ω ∂P, 0 < streamArrival lam 0 (ω (.inr (some i, none))) :=
            (ae_pos_of_hasLaw_expMeasure (hasLaw_coord_zero (.inr (some i, none)))).mono
              fun ω hw ↦ by
                simp only [streamArrival_def, hlam, ↓reduceIte, streamPartialSum_succ,
                  streamPartialSum_zero, zero_add, max_eq_left hw.le]; exact div_pos hw hlam
          exact hmp.quasiMeasurePreserving.ae h0
        filter_upwards [ae_nonexpl_graphical (V := Option (Fin k)),
          ae_noArr_at (V := Option (Fin k)) hlam (s 0), hpos_s0] with ω hlim ⟨_, hno⟩ hpos
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
          (by positivity)))
        refine Finset.le_inf' _ _ fun i hi ↦ (Finset.inf'_le _ hi).trans ?_
        simp only [smpBefore]
        rw [waitAfter_stBefore_eq hlam h0 (hmono (Fin.zero_le _)) (hlim _),
          waitAfter_eq_min_stRestart hlam h0 (sub_nonneg.mpr (hmono (Fin.zero_le _)))
            (hlim _) (hno _ _) (hpos i)]
        exact min_le_right _ _
      have hm : Measurable fun ω : ContactGraphicalSample (Option (Fin k)) ↦
          ENNReal.ofReal (Real.exp (θ * S.inf' hS fun i ↦
            streamArrival lam 0 (ω (.inr (some i, none))))) :=
        ((measurable_finset_inf' hS fun i _ ↦ (measurable_streamArrival lam 0).comp
          (measurable_pi_apply _)).const_mul θ).exp.ennreal_ofReal
      calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * W0 (smpBefore lam t₁ ω))) ∂P
          ≤ _ := lintegral_mono_ae hae_le
        _ = 2 := by
            rw [← lintegral_map hm hmp.measurable, hmp.map_eq]
            exact star_min_exp_lintegral hS hlam
    have htail : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Wtail (smpRestart lam t₁ ω))) ∂P ≤ 2 ^ n := by
      have hmp := mp_smpRestart (V := Option (Fin k)) lam t₁
      rw [← lintegral_map (hWt_m.const_mul θ).exp.ennreal_ofReal hmp.measurable, hmp.map_eq]
      simpa [Wtail, θ, sub_sub_sub_cancel_right] using
        star_waiting_sum_lintegral_le hS hlam n (fun j ↦ s j.succ - t₁)
          (by simp [t₁]) (fun i j hij ↦ sub_le_sub_right (hmono (Fin.succ_le_succ_iff.mpr hij)) t₁)
    rw [hsplit, pow_succ']; exact mul_le_mul' hfirst htail

private lemma poissonStreamMeasure_real_arrival_le_one (K : ℕ) (hK : 1 ≤ K) :
    poissonStreamMeasure.real {w | streamArrival 1 (K - 1) w ≤ 1} ≤
      Real.exp 2 * (1 / 3 : ℝ) ^ K := by
  have hlaw := hasLaw_arrival_gammaMeasure iIndepFun_stCoord hasLaw_stCoord
    (Nat.one_le_iff_ne_zero.mp hK)
  rw [NNReal.coe_one] at hlaw
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have heq : {w : ℕ → ℝ | streamArrival 1 (K - 1) w ≤ 1} =
      {w | (arrival stCoord K w : ℝ) ≤ 1} := by
    ext w; simp [streamArrival_def, coe_arrival_stCoord, Nat.sub_add_cancel hK]
  have hmem : Integrable (fun x : ℝ ↦ Real.exp (-2 * x)) (gammaMeasure (K : ℝ) 1) := by
    have h : (-2 : ℝ) ∈ integrableExpSet id (gammaMeasure (K : ℝ) 1) := by
      rw [integrableExpSet_id_gammaMeasure hKpos one_pos]; exact mem_Iio.mpr (by norm_num)
    exact h
  have hfm : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-2 * x)) :=
    (measurable_const.mul measurable_id).exp.ennreal_ofReal
  have hmk : ENNReal.ofReal (Real.exp (-2)) *
      poissonStreamMeasure {w | (arrival stCoord K w : ℝ) ≤ 1} ≤
      ENNReal.ofReal ((1 / 3 : ℝ) ^ K) := by
    calc ENNReal.ofReal (Real.exp (-2)) * poissonStreamMeasure {w | (arrival stCoord K w : ℝ) ≤ 1}
        ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (-2 * (arrival stCoord K w : ℝ)))
            ∂poissonStreamMeasure := by
          have hsub : {w : ℕ → ℝ | (arrival stCoord K w : ℝ) ≤ 1} ⊆
              {w | ENNReal.ofReal (Real.exp (-2)) ≤
                ENNReal.ofReal (Real.exp (-2 * (arrival stCoord K w : ℝ)))} := fun w hw ↦
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
              simp only [mem_ofPred_eq] at hw; linarith))
          exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
            (mul_meas_ge_le_lintegral₀ (hfm.aemeasurable.comp_aemeasurable hlaw.aemeasurable) _)
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-2 * x)) ∂(gammaMeasure (K : ℝ) 1) := by
          rw [← lintegral_map' hfm.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
      _ = ENNReal.ofReal ((1 / 3 : ℝ) ^ K) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hmem (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
          have hg := mgf_id_gammaMeasure hKpos (r := 1) one_pos (t := -2) (by norm_num)
          simp only [mgf, id] at hg
          rw [hg, div_one, show (1 : ℝ) - (-2 : ℝ) = 3 by norm_num,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, inv_eq_one_div,
            one_div_pow]
  have hreal : Real.exp (-2) * poissonStreamMeasure.real {w | (arrival stCoord K w : ℝ) ≤ 1} ≤
      (1 / 3 : ℝ) ^ K := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmk
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hto
  rw [heq]
  calc poissonStreamMeasure.real {w | (arrival stCoord K w : ℝ) ≤ 1}
      = Real.exp 2 * (Real.exp (-2) *
          poissonStreamMeasure.real {w | (arrival stCoord K w : ℝ) ≤ 1}) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp 2 * (1 / 3 : ℝ) ^ K := mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le

end MetastableStep

end ProbabilityTheory
