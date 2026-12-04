module

public import PaperLib.Probability.InteractingParticleSystem.ColoredTASEP
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Finite-Interval Bond Folds, Markov Jump Semigroups, and Active-Jump Expectations

This module connects the graphical bond-word evolution (`ProbabilityTheory.intervalBondWord`) on
the canonical Poisson graphical space `(ContactGraphicalSample ℤ, contactGraphicalMeasure ℤ)`
to the analytic finite-state Markov jump operator semigroup (`ProbabilityTheory.jumpSemigroup`):

1. **Finite-interval bond folds and rate kernels**:
   `ProbabilityTheory.finiteBondFold` folds a bond-indexed transition map `step : ℤ → S → S` along
   `intervalBondWord (a - 1) (b + 1) t ω`, satisfying measurability and almost-sure past-future
   composition across `truncateSample` and `timeShiftSample`. Its induced rate kernel
   `ProbabilityTheory.finiteBondRate` satisfies `HasNonnegOffDiag` and generates
   `(L g)(s) = ∑ x ∈ Finset.Icc a b, (g (step x s) - g s)`.
2. **Semigroup expectation bridge**:
   `ProbabilityTheory.integral_finiteBondFold_eq_jumpSemigroup` proves that for every finite state
   space `S`, interval `[a, b]`, `0 ≤ t`, observable `f : S → ℝ`, and initial state `s₀ : S`,
   `∫ ω, f (finiteBondFold a b step t s₀ ω) ∂(contactGraphicalMeasure ℤ)` equals
   `jumpSemigroup (finiteBondRate a b step) t f s₀`.
3. **Active-jump counting and time-integrated Campbell formula**:
   `ProbabilityTheory.countActiveJumpsWord` and `ProbabilityTheory.countActiveJumps` count how many
   clock rings in `[a, b] ∩ ℤ` during `(0, t]` trigger an active state predicate
   `activePred : ℤ → S → Prop`, satisfying word-append additivity, integrability, and
   `ProbabilityTheory.integral_countActiveJumps_eq_setIntegral`:
   `∫ ω, (countActiveJumps a b step activePred t s₀ ω : ℝ) ∂(contactGraphicalMeasure ℤ) =
     ∫ u in Set.Icc 0 t, ∑ x ∈ Finset.Icc a b,
       (contactGraphicalMeasure ℤ).real {ω | activePred x (finiteBondFold a b step u s₀ ω)}`.

## Main declarations

* `ProbabilityTheory.finiteBondFold`, `ProbabilityTheory.measurable_finiteBondFold`,
  `ProbabilityTheory.ae_finiteBondFold_add`.
* `ProbabilityTheory.finiteBondRate`, `ProbabilityTheory.hasNonnegOffDiag_finiteBondRate`,
  `ProbabilityTheory.jumpGenerator_finiteBondRate`.
* `ProbabilityTheory.integral_finiteBondFold_eq_jumpSemigroup`.
* `ProbabilityTheory.countActiveJumpsWord`, `ProbabilityTheory.countActiveJumpsWord_append`,
  `ProbabilityTheory.countActiveJumps`, `ProbabilityTheory.measurable_countActiveJumps`,
  `ProbabilityTheory.ae_countActiveJumps_add`, `ProbabilityTheory.integrable_countActiveJumps`,
  `ProbabilityTheory.integral_countActiveJumps_eq_setIntegral`.
-/

public section
noncomputable section

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Finite-interval graphical bond folds and induced jump rate kernels -/

/-- Finite-interval graphical evolution on `[a, b] ∩ ℤ`, obtained by folding `step : ℤ → S → S`
left-to-right along `intervalBondWord (a - 1) (b + 1) t ω`. -/
def finiteBondFold {S : Type*} (a b : ℤ) (step : ℤ → S → S) (t : ℝ) (s₀ : S)
    (ω : ContactGraphicalSample ℤ) : S :=
  (intervalBondWord (a - 1) (b + 1) t ω).foldl (fun s x ↦ step x s) s₀

theorem finiteBondFold_def {S : Type*} (a b : ℤ) (step : ℤ → S → S) (t : ℝ) (s₀ : S)
    (ω : ContactGraphicalSample ℤ) :
    finiteBondFold a b step t s₀ ω =
      (intervalBondWord (a - 1) (b + 1) t ω).foldl (fun s x ↦ step x s) s₀ := by
  rfl

/-- On nonpositive horizons $t \le 0$, `finiteBondFold` fixes every initial state $s_0$. -/
@[simp, grind =] theorem finiteBondFold_of_nonpos {S : Type*} {t : ℝ} (ht : t ≤ 0) (a b : ℤ)
    (step : ℤ → S → S) (s₀ : S) (ω : ContactGraphicalSample ℤ) :
    finiteBondFold a b step t s₀ ω = s₀ := by
  simp [finiteBondFold, intervalBondWord_of_nonpos ht]

/-- `finiteBondFold a b step t s₀` is measurable into any measurable state space `S`. -/
theorem measurable_finiteBondFold {S : Type*} [MeasurableSpace S] (a b : ℤ) (step : ℤ → S → S)
    (t : ℝ) (s₀ : S) : Measurable (finiteBondFold a b step t s₀) :=
  measurable_comp_intervalBondWord (a - 1) (b + 1) t fun w ↦ w.foldl (fun s x ↦ step x s) s₀

/-- Almost-sure past-future composition of `finiteBondFold` across `truncateSample` and
`timeShiftSample` for $s, h \ge 0$. -/
theorem ae_finiteBondFold_add {S : Type*} (a b : ℤ) (step : ℤ → S → S) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) :
    ∀ᵐ ω ∂(contactGraphicalMeasure ℤ), ∀ s₀ : S,
      finiteBondFold a b step (s + h) s₀ ω =
        finiteBondFold a b step h
          (finiteBondFold a b step s s₀ (truncateSample 1 (Real.toNNReal s) ω))
          (timeShiftSample 1 (Real.toNNReal s) ω) := by
  filter_upwards [ae_intervalBondWord_add hs hh] with ω hω s₀
  simp only [finiteBondFold, hω (a - 1) (b + 1), List.foldl_append]

/-- Discrete Markov jump rate kernel on `S` induced by unit-rate Poisson clocks on
`Finset.Icc a b` acting via `step`. -/
def finiteBondRate {S : Type*} [DecidableEq S] (a b : ℤ) (step : ℤ → S → S) (s s' : S) : ℝ :=
  ∑ x ∈ Finset.Icc a b, if step x s = s' then 1 else 0

theorem finiteBondRate_def {S : Type*} [DecidableEq S] (a b : ℤ) (step : ℤ → S → S)
    (s s' : S) :
    finiteBondRate a b step s s' = ∑ x ∈ Finset.Icc a b, if step x s = s' then 1 else 0 := by
  rfl

/-- `finiteBondRate a b step` has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_finiteBondRate {S : Type*} [DecidableEq S] (a b : ℤ)
    (step : ℤ → S → S) : HasNonnegOffDiag (finiteBondRate a b step) :=
  hasNonnegOffDiag_of_nonneg fun s s' ↦ Finset.sum_nonneg fun x _ ↦ by
    by_cases h : step x s = s' <;> simp [h]

/-- Action of `jumpGenerator (finiteBondRate a b step)` as a sum of single-bond differences over
`Finset.Icc a b`. -/
theorem jumpGenerator_finiteBondRate {S : Type*} [Fintype S] [DecidableEq S]
    (a b : ℤ) (step : ℤ → S → S) (g : S → ℝ) (s : S) :
    jumpGenerator (finiteBondRate a b step) g s =
      ∑ x ∈ Finset.Icc a b, (g (step x s) - g s) := by
  rw [jumpGenerator_apply]
  simp_rw [finiteBondRate_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

/-! ### Renewal count moments and small-time three-region decomposition on `[a, b] ∩ ℤ` -/

section FinsetSumHelpers

private lemma integrable_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_sum' {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {D : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) D) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivWithinAt_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {D : Set ℝ} {u : ℝ} (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) D u) :
    HasDerivWithinAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) D u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const u D (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end FinsetSumHelpers

section SmallTimeAnalysis

private def bondCount (u : ℝ≥0) (x : ℤ) (ω : ContactGraphicalSample ℤ) : ℕ :=
  renewalCountNat streamNNReal u (ω (.inl x))

private lemma measurable_bondCount (u : ℝ≥0) (x : ℤ) : Measurable (bondCount u x) :=
  (measurable_renewalCountNat measurable_streamNNReal u).comp (measurable_pi_apply (Sum.inl x))

private lemma measurePreserving_eval_inl (x : ℤ) :
    MeasurePreserving (fun ω : ContactGraphicalSample ℤ ↦ ω (.inl x))
      (contactGraphicalMeasure ℤ) poissonStreamMeasure where
  measurable := measurable_pi_apply (Sum.inl x)
  map_eq := by rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval]

private lemma integrable_stream_renewalCountNat (u : ℝ≥0) :
    Integrable (fun w : ℕ → ℝ ↦ (renewalCountNat streamNNReal u w : ℝ))
      poissonStreamMeasure := by
  refine ⟨(measurable_from_top.comp
    (measurable_renewalCountNat measurable_streamNNReal u)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  calc ∫⁻ w, ‖(renewalCountNat streamNNReal u w : ℝ)‖ₑ ∂poissonStreamMeasure
      = ∫⁻ w, (renewalCountNat streamNNReal u w : ℝ≥0∞) ∂poissonStreamMeasure := by
        refine lintegral_congr fun w ↦ Real.eNorm_natCast _
    _ ≤ ∫⁻ w, renewalCount streamNNReal u w ∂poissonStreamMeasure :=
        lintegral_mono (natCast_renewalCountNat_le streamNNReal u)
    _ = (1 : ℝ≥0) * u :=
        lintegral_renewalCount_of_expMeasure iIndepFun_streamNNReal
          hasLaw_streamNNReal_expMeasure u
    _ < ⊤ := by simp

private lemma integrable_bondCount (u : ℝ≥0) (x : ℤ) :
    Integrable (fun ω ↦ (bondCount u x ω : ℝ)) (contactGraphicalMeasure ℤ) :=
  (measurePreserving_eval_inl x).integrable_comp_of_integrable
    (integrable_stream_renewalCountNat u)

private lemma integral_bondCount (u : ℝ≥0) (x : ℤ) :
    ∫ ω, (bondCount u x ω : ℝ) ∂(contactGraphicalMeasure ℤ) = (u : ℝ) := by
  have hmap : ∫ ω, (bondCount u x ω : ℝ) ∂(contactGraphicalMeasure ℤ) =
      ∫ w, (renewalCountNat streamNNReal u w : ℝ) ∂poissonStreamMeasure := by
    rw [← (measurePreserving_eval_inl x).map_eq,
      integral_map (measurable_pi_apply (Sum.inl x)).aemeasurable
        (measurable_from_top.comp
          (measurable_renewalCountNat measurable_streamNNReal u)).aestronglyMeasurable]
    rfl
  simpa using hmap.trans <|
    integral_renewalCountNat_of_expMeasure iIndepFun_streamNNReal
      hasLaw_streamNNReal_expMeasure u

private def totalBondCount (a b : ℤ) (u : ℝ≥0) (ω : ContactGraphicalSample ℤ) : ℕ :=
  ∑ x ∈ Finset.Icc a b, bondCount u x ω

private lemma integrable_totalBondCount (a b : ℤ) (u : ℝ≥0) :
    Integrable (fun ω ↦ (totalBondCount a b u ω : ℝ)) (contactGraphicalMeasure ℤ) := by
  have heq : (fun ω ↦ (totalBondCount a b u ω : ℝ)) =
      fun ω ↦ ∑ x ∈ Finset.Icc a b, (bondCount u x ω : ℝ) := by
    ext ω; simp [totalBondCount]
  rw [heq]
  exact integrable_sum' (Finset.Icc a b) fun x _ ↦ integrable_bondCount u x

private lemma integral_totalBondCount (a b : ℤ) (u : ℝ≥0) :
    ∫ ω, (totalBondCount a b u ω : ℝ) ∂(contactGraphicalMeasure ℤ) =
      ((Finset.Icc a b).card : ℝ) * (u : ℝ) := by
  have heq : (fun ω ↦ (totalBondCount a b u ω : ℝ)) =
      fun ω ↦ ∑ x ∈ Finset.Icc a b, (bondCount u x ω : ℝ) := by
    ext ω; simp [totalBondCount]
  rw [heq, integral_sum' (Finset.Icc a b) fun x _ ↦ integrable_bondCount u x]
  simp [integral_bondCount]

private def silentEvent (a b : ℤ) (u : ℝ≥0) : Set (ContactGraphicalSample ℤ) :=
  ⋂ x ∈ Finset.Icc a b, {ω | bondCount u x ω = 0}

private def singleRingEvent (a b : ℤ) (u : ℝ≥0) (x : ℤ) : Set (ContactGraphicalSample ℤ) :=
  {ω | bondCount u x ω = 1} ∩ ⋂ y ∈ (Finset.Icc a b).erase x, {ω | bondCount u y ω = 0}

private def multiRingEvent (a b : ℤ) (u : ℝ≥0) : Set (ContactGraphicalSample ℤ) :=
  (silentEvent a b u ∪ ⋃ x ∈ Finset.Icc a b, singleRingEvent a b u x)ᶜ

private lemma measurableSet_silentEvent (a b : ℤ) (u : ℝ≥0) :
    MeasurableSet (silentEvent a b u) :=
  Finset.measurableSet_biInter (Finset.Icc a b) fun x _ ↦
    measurableSet_eq_fun (measurable_bondCount u x) measurable_const

private lemma measurableSet_singleRingEvent (a b : ℤ) (u : ℝ≥0) (x : ℤ) :
    MeasurableSet (singleRingEvent a b u x) :=
  (measurableSet_eq_fun (measurable_bondCount u x) measurable_const).inter <|
    Finset.measurableSet_biInter ((Finset.Icc a b).erase x) fun y _ ↦
      measurableSet_eq_fun (measurable_bondCount u y) measurable_const

private lemma measurableSet_multiRingEvent (a b : ℤ) (u : ℝ≥0) :
    MeasurableSet (multiRingEvent a b u) :=
  ((measurableSet_silentEvent a b u).union <|
    Finset.measurableSet_biUnion (Finset.Icc a b) fun x _ ↦
      measurableSet_singleRingEvent a b u x).compl

private lemma disjoint_silent_singleRing (a b : ℤ) (u : ℝ≥0) {x : ℤ} (hx : x ∈ Finset.Icc a b) :
    Disjoint (silentEvent a b u) (singleRingEvent a b u x) := by
  refine Set.disjoint_left.mpr fun ω h0 h1 ↦ ?_
  have hx0 : bondCount u x ω = 0 := (Set.mem_iInter₂.mp h0) x hx
  have hx1 : bondCount u x ω = 1 := h1.1
  omega

private lemma pairwiseDisjoint_singleRingEvent (a b : ℤ) (u : ℝ≥0) :
    (↑(Finset.Icc a b) : Set ℤ).PairwiseDisjoint (singleRingEvent a b u) := by
  intro x hx y _hy hxy
  refine Set.disjoint_left.mpr fun ω hx1 hy1 ↦ ?_
  have hx_zero : bondCount u x ω = 0 :=
    (Set.mem_iInter₂.mp hy1.2) x (Finset.mem_erase.mpr ⟨hxy, hx⟩)
  have hx_one : bondCount u x ω = 1 := hx1.1
  omega

private lemma measureReal_inter_bondCount_eq (I : Finset ℤ) (u : ℝ≥0) (k : ℤ → ℕ) :
    (contactGraphicalMeasure ℤ).real (⋂ x ∈ I, {ω | bondCount u x ω = k x}) =
      ∏ x ∈ I, (Real.exp (-(u : ℝ)) * (u : ℝ) ^ (k x) / ((k x).factorial : ℝ)) := by
  let sets (x : ℤ) : Set (ℕ → ℝ) := {w | renewalCountNat streamNNReal u w = k x}
  have hsets (x : ℤ) : MeasurableSet (sets x) :=
    measurableSet_eq_fun (measurable_renewalCountNat measurable_streamNNReal u) measurable_const
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    iIndepFun_inl_contactGraphicalMeasure) I (sets := sets) fun x _ ↦ hsets x
  have hpre : (⋂ x ∈ I, (fun ω : ContactGraphicalSample ℤ ↦ ω (.inl x)) ⁻¹' sets x) =
      ⋂ x ∈ I, {ω | bondCount u x ω = k x} := rfl
  rw [hpre] at hind
  rw [Measure.real_def, hind, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hcoord : contactGraphicalMeasure ℤ
      ((fun ω : ContactGraphicalSample ℤ ↦ ω (.inl x)) ⁻¹' sets x) =
      poissonStreamMeasure (sets x) := by
    rw [← Measure.map_apply (measurable_pi_apply (Sum.inl x)) (hsets x),
      (measurePreserving_eval_inl x).map_eq]
  rw [hcoord, ← Measure.real_def]
  simpa [sets, one_mul] using measureReal_renewalCountNat_eq_of_expMeasure
    iIndepFun_streamNNReal hasLaw_streamNNReal_expMeasure u (k x)

private lemma measureReal_silentEvent (a b : ℤ) (u : ℝ≥0) :
    (contactGraphicalMeasure ℤ).real (silentEvent a b u) =
      Real.exp (-(((Finset.Icc a b).card : ℝ) * (u : ℝ))) := by
  rw [silentEvent, measureReal_inter_bondCount_eq (Finset.Icc a b) u (fun _ ↦ 0)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, Finset.prod_const]
  rw [← Real.exp_nat_mul]; ring_nf

private lemma measureReal_singleRingEvent (a b : ℤ) (u : ℝ≥0) {x : ℤ}
    (hx : x ∈ Finset.Icc a b) :
    (contactGraphicalMeasure ℤ).real (singleRingEvent a b u x) =
      (u : ℝ) * Real.exp (-(((Finset.Icc a b).card : ℝ) * (u : ℝ))) := by
  classical
  let k (y : ℤ) : ℕ := if y = x then 1 else 0
  have hev : singleRingEvent a b u x = ⋂ y ∈ Finset.Icc a b, {ω | bondCount u y ω = k y} := by
    ext ω
    simp only [singleRingEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Finset.mem_erase, k]
    refine ⟨fun ⟨hx1, hy0⟩ y hy ↦ ?_, fun hall ↦ ⟨?_, fun y ⟨hne, hy⟩ ↦ ?_⟩⟩
    · by_cases h : y = x
      · subst h; simpa using hx1
      · simpa [h] using hy0 y ⟨h, hy⟩
    · simpa using hall x hx
    · simpa [hne] using hall y hy
  rw [hev, measureReal_inter_bondCount_eq (Finset.Icc a b) u k,
    ← Finset.mul_prod_erase (Finset.Icc a b) _ hx]
  have herase : ∏ y ∈ (Finset.Icc a b).erase x,
      (Real.exp (-(u : ℝ)) * (u : ℝ) ^ k y / ((k y).factorial : ℝ)) =
      Real.exp (-((((Finset.Icc a b).erase x).card : ℝ) * (u : ℝ))) := by
    calc ∏ y ∈ (Finset.Icc a b).erase x,
          (Real.exp (-(u : ℝ)) * (u : ℝ) ^ k y / ((k y).factorial : ℝ))
        = ∏ _y ∈ (Finset.Icc a b).erase x, Real.exp (-(u : ℝ)) := by
          refine Finset.prod_congr rfl fun y hy ↦ ?_
          have hne : y ≠ x := (Finset.mem_erase.mp hy).1
          simp [k, hne]
      _ = Real.exp (-((((Finset.Icc a b).erase x).card : ℝ) * (u : ℝ))) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]; ring_nf
  rw [herase]
  simp only [k, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hcard : (((Finset.Icc a b).erase x).card : ℝ) + 1 = ((Finset.Icc a b).card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hx
  calc Real.exp (-(u : ℝ)) * (u : ℝ) *
        Real.exp (-((((Finset.Icc a b).erase x).card : ℝ) * (u : ℝ)))
      = (u : ℝ) * (Real.exp (-(u : ℝ)) *
          Real.exp (-((((Finset.Icc a b).erase x).card : ℝ) * (u : ℝ)))) := by ring
    _ = (u : ℝ) * Real.exp (-(u : ℝ) +
          -((((Finset.Icc a b).erase x).card : ℝ) * (u : ℝ))) := by rw [← Real.exp_add]
    _ = (u : ℝ) * Real.exp (-(((Finset.Icc a b).card : ℝ) * (u : ℝ))) := by
        congr 1; congr 1; rw [← hcard]; ring

private lemma setIntegral_totalBondCount_multiRingEvent (a b : ℤ) (u : ℝ≥0) :
    ∫ ω in multiRingEvent a b u, (totalBondCount a b u ω : ℝ) ∂(contactGraphicalMeasure ℤ) =
      ((Finset.Icc a b).card : ℝ) * (u : ℝ) *
        (1 - Real.exp (-(((Finset.Icc a b).card : ℝ) * (u : ℝ)))) := by
  let μ := contactGraphicalMeasure ℤ
  let E₀ := silentEvent a b u
  let E₁ := singleRingEvent a b u
  let U₁ := ⋃ x ∈ Finset.Icc a b, E₁ x
  let R := multiRingEvent a b u
  have hE₀ : MeasurableSet E₀ := measurableSet_silentEvent a b u
  have hU₁ : MeasurableSet U₁ :=
    Finset.measurableSet_biUnion (Finset.Icc a b) fun x _ ↦ measurableSet_singleRingEvent a b u x
  have hdisj₀₁ : Disjoint E₀ U₁ :=
    Set.disjoint_iUnion₂_right.mpr fun x hx ↦ disjoint_silent_singleRing a b u hx
  have hint := integrable_totalBondCount a b u
  have hsplit₁ := integral_add_compl (hE₀.union hU₁) hint
  change ∫ ω in E₀ ∪ U₁, (totalBondCount a b u ω : ℝ) ∂μ +
      ∫ ω in R, (totalBondCount a b u ω : ℝ) ∂μ =
      ∫ ω, (totalBondCount a b u ω : ℝ) ∂μ at hsplit₁
  rw [setIntegral_union hdisj₀₁ hU₁ hint.integrableOn hint.integrableOn] at hsplit₁
  have hzero_E₀ : ∫ ω in E₀, (totalBondCount a b u ω : ℝ) ∂μ = 0 := by
    have heq : Set.EqOn (fun ω ↦ (totalBondCount a b u ω : ℝ)) 0 E₀ := fun ω hω ↦ by
      simp only [Pi.zero_apply, Nat.cast_eq_zero, totalBondCount, Finset.sum_eq_zero_iff]
      exact fun x hx ↦ (Set.mem_iInter₂.mp hω) x hx
    rw [setIntegral_congr_fun hE₀ heq]
    simp only [Pi.zero_apply, integral_zero]
  have hint_U₁ : ∫ ω in U₁, (totalBondCount a b u ω : ℝ) ∂μ =
      ((Finset.Icc a b).card : ℝ) * (u : ℝ) *
        Real.exp (-(((Finset.Icc a b).card : ℝ) * (u : ℝ))) := by
    rw [integral_biUnion_finset (Finset.Icc a b)
      (fun x _ ↦ measurableSet_singleRingEvent a b u x)
      (pairwiseDisjoint_singleRingEvent a b u) fun x _ ↦ hint.integrableOn]
    have hterm : ∀ x ∈ Finset.Icc a b,
        ∫ ω in E₁ x, (totalBondCount a b u ω : ℝ) ∂μ =
          (u : ℝ) * Real.exp (-(((Finset.Icc a b).card : ℝ) * (u : ℝ))) := fun x hx ↦ by
      have heq : Set.EqOn (fun ω ↦ (totalBondCount a b u ω : ℝ)) (fun _ ↦ 1) (E₁ x) :=
          fun ω hω ↦ by
        have hsum : totalBondCount a b u ω = 1 := by
          rw [totalBondCount, ← Finset.add_sum_erase _ _ hx, hω.1,
            Finset.sum_eq_zero fun y hy ↦ (Set.mem_iInter₂.mp hω.2) y hy, add_zero]
        simp [hsum]
      rw [setIntegral_congr_fun (measurableSet_singleRingEvent a b u x) heq, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_singleRingEvent a b u hx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hzero_E₀, zero_add, hint_U₁, integral_totalBondCount a b u] at hsplit₁
  linarith

private lemma measureReal_multiRingEvent_le (a b : ℤ) (u : ℝ≥0) :
    (contactGraphicalMeasure ℤ).real (multiRingEvent a b u) ≤
      ((Finset.Icc a b).card : ℝ) * (u : ℝ) *
        (1 - Real.exp (-(((Finset.Icc a b).card : ℝ) * (u : ℝ)))) := by
  let μ := contactGraphicalMeasure ℤ
  let R := multiRingEvent a b u
  have hR : MeasurableSet R := measurableSet_multiRingEvent a b u
  have hone_le : ∀ ω ∈ R, (1 : ℝ) ≤ (totalBondCount a b u ω : ℝ) := fun ω hω ↦ by
    have hne0 : totalBondCount a b u ω ≠ 0 := fun h0 ↦ hω <| Or.inl <|
      Set.mem_iInter₂.mpr fun x hx ↦ (Finset.sum_eq_zero_iff.mp h0) x hx
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
  calc μ.real R = ∫ _ω in R, (1 : ℝ) ∂μ := by simp
    _ ≤ ∫ ω in R, (totalBondCount a b u ω : ℝ) ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top μ R))
          (integrable_totalBondCount a b u).integrableOn hR hone_le
    _ = ((Finset.Icc a b).card : ℝ) * (u : ℝ) *
          (1 - Real.exp (-(((Finset.Icc a b).card : ℝ) * (u : ℝ)))) :=
        setIntegral_totalBondCount_multiRingEvent a b u

/-! ### Linking `intervalBondWord (a - 1) (b + 1)` to `bondCount` on `goodBondSample` -/

private lemma nodup_iccList (a b : ℤ) :
    ((List.range ((b + 1) - (a - 1) - 1).toNat).map fun k : ℕ ↦ (a - 1) + 1 + (k : ℤ)).Nodup :=
  List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range

private lemma mem_iccList_iff (a b x : ℤ) :
    x ∈ ((List.range ((b + 1) - (a - 1) - 1).toNat).map fun k : ℕ ↦ (a - 1) + 1 + (k : ℤ)) ↔
      x ∈ Finset.Icc a b := by
  rw [List.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' := List.mem_range.mp hk
    omega
  · rintro ⟨hax, hxb⟩
    exact ⟨(x - a).toNat, List.mem_range.mpr (by omega), by omega⟩

private lemma list_sum_iccList (a b : ℤ) (g : ℤ → ℕ) :
    (((List.range ((b + 1) - (a - 1) - 1).toNat).map fun k : ℕ ↦ (a - 1) + 1 + (k : ℤ)).map
      g).sum = ∑ x ∈ Finset.Icc a b, g x := by
  let L := (List.range ((b + 1) - (a - 1) - 1).toNat).map fun k : ℕ ↦ (a - 1) + 1 + (k : ℤ)
  have hfin : L.toFinset = Finset.Icc a b := by
    ext x
    exact List.mem_toFinset.trans (mem_iccList_iff a b x)
  rw [← hfin, ← List.sum_toFinset _ (nodup_iccList a b)]

private lemma flatMap_eq_singleton_of_nodup {α β : Type*} {L : List α} (hnd : L.Nodup)
    {x₀ : α} (hx₀ : x₀ ∈ L) {p₀ : β} {φ : α → List β} (h₀ : φ x₀ = [p₀])
    (hne : ∀ y ∈ L, y ≠ x₀ → φ y = []) : L.flatMap φ = [p₀] := by
  induction L with
  | nil => cases hx₀
  | cons c tl ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · rw [List.flatMap_cons, h₀, List.singleton_append,
        List.flatMap_eq_nil_iff.mpr fun y hy ↦ hne y (List.mem_cons_of_mem _ hy)
          fun h ↦ hnd.1 (h ▸ hy)]
    · rw [List.flatMap_cons, hne c (List.mem_cons_self ..) (fun h ↦ hnd.1 (h ▸ hmem)),
        List.nil_append, ih hnd.2 hmem fun y hy ↦ hne y (List.mem_cons_of_mem _ hy)]

private lemma floor_renewalCount_eq_bondCount {h : ℝ} {ω : ContactGraphicalSample ℤ}
    (hω : ω ∈ goodBondSample h) (x : ℤ) :
    ⌊(renewalCount streamNNReal (Real.toNNReal h) (ω (.inl x))).toReal⌋₊ =
      bondCount (Real.toNNReal h) x ω := by
  rw [← natCast_renewalCountNat ((mem_goodBondSample_iff.mp hω).1 x).2,
    ENNReal.toReal_natCast, Nat.floor_natCast, bondCount]

private lemma length_intervalBondWord_le_totalBondCount (a b : ℤ) {h : ℝ}
    {ω : ContactGraphicalSample ℤ} (hω : ω ∈ goodBondSample h) :
    (intervalBondWord (a - 1) (b + 1) h ω).length ≤ totalBondCount a b (Real.toNNReal h) ω := by
  rw [intervalBondWord_def, List.length_map, List.length_mergeSort, List.length_flatMap]
  let L := (List.range ((b + 1) - (a - 1) - 1).toNat).map fun k : ℕ ↦ (a - 1) + 1 + (k : ℤ)
  have hle : (L.map fun x ↦ (((List.range
      ⌊(renewalCount streamNNReal (Real.toNNReal h) (ω (.inl x))).toReal⌋₊).map fun n ↦
        (recoveryArrival x n ω, x)).filter fun p ↦ decide (0 < p.1 ∧ p.1 ≤ h)).length).sum ≤
      (L.map fun x ↦ bondCount (Real.toNNReal h) x ω).sum := by
    refine List.sum_le_sum fun x _ ↦ ?_
    rw [floor_renewalCount_eq_bondCount hω x]
    exact (List.length_filter_le _ _).trans (by simp)
  exact hle.trans_eq (list_sum_iccList a b fun x ↦ bondCount (Real.toNNReal h) x ω)

private lemma intervalBondWord_eq_nil_of_silentEvent (a b : ℤ) {h : ℝ}
    {ω : ContactGraphicalSample ℤ} (hω : ω ∈ goodBondSample h)
    (hsil : ω ∈ silentEvent a b (Real.toNNReal h)) :
    intervalBondWord (a - 1) (b + 1) h ω = [] := by
  have hlen := length_intervalBondWord_le_totalBondCount a b hω
  have htot : totalBondCount a b (Real.toNNReal h) ω = 0 :=
    Finset.sum_eq_zero fun x hx ↦ (Set.mem_iInter₂.mp hsil) x hx
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (htot ▸ hlen))

private lemma intervalBondWord_eq_singleton_of_singleRingEvent (a b : ℤ) {h : ℝ} (hh : 0 < h)
    {x₀ : ℤ} (hx₀ : x₀ ∈ Finset.Icc a b) {ω : ContactGraphicalSample ℤ}
    (hω : ω ∈ goodBondSample h) (h1ring : ω ∈ singleRingEvent a b (Real.toNNReal h) x₀) :
    intervalBondWord (a - 1) (b + 1) h ω = [x₀] := by
  rw [intervalBondWord_def]
  let u := Real.toNNReal h
  let L := (List.range ((b + 1) - (a - 1) - 1).toNat).map fun k : ℕ ↦ (a - 1) + 1 + (k : ℤ)
  let φ (x : ℤ) : List (ℝ × ℤ) :=
    ((List.range ⌊(renewalCount streamNNReal u (ω (.inl x))).toReal⌋₊).map fun n ↦
      (recoveryArrival x n ω, x)).filter fun p ↦ decide (0 < p.1 ∧ p.1 ≤ h)
  have hφ₀ : φ x₀ = [(recoveryArrival x₀ 0 ω, x₀)] := by
    obtain ⟨h1, _⟩ := mem_goodBondSample_iff.mp hω
    have hcnt1 : bondCount u x₀ ω = 1 := h1ring.1
    have hpos : 0 < recoveryArrival x₀ 0 ω := by
      simp [recoveryArrival_def, streamArrival_def, streamPartialSum_succ,
        max_eq_left ((h1 x₀).1 0).le, (h1 x₀).1 0]
    have hle : recoveryArrival x₀ 0 ω ≤ h := by
      have hle_u : arrival streamNNReal 1 (ω (.inl x₀)) ≤ u :=
        (le_renewalCountNat_iff (h1 x₀).2).mp (by simpa [bondCount] using hcnt1.ge)
      have hreal : (arrival streamNNReal 1 (ω (.inl x₀)) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hle_u
      rw [arrival_streamNNReal_eq_streamPartialSum, Real.coe_toNNReal h hh.le] at hreal
      simpa [recoveryArrival_def, streamArrival_def] using hreal
    dsimp only [φ]
    rw [floor_renewalCount_eq_bondCount hω x₀, hcnt1]
    simp [hpos, hle]
  have hφ_ne : ∀ y ∈ L, y ≠ x₀ → φ y = [] := fun y hy hne ↦ by
    have hy_mem : y ∈ (Finset.Icc a b).erase x₀ :=
      Finset.mem_erase.mpr ⟨hne, (mem_iccList_iff a b y).mp hy⟩
    have hcnt0 : bondCount u y ω = 0 := (Set.mem_iInter₂.mp h1ring.2) y hy_mem
    dsimp only [φ]
    rw [floor_renewalCount_eq_bondCount hω y, hcnt0]; rfl
  have hflat : L.flatMap φ = [(recoveryArrival x₀ 0 ω, x₀)] :=
    flatMap_eq_singleton_of_nodup (nodup_iccList a b) ((mem_iccList_iff a b x₀).mpr hx₀)
      hφ₀ hφ_ne
  change ((L.flatMap φ).mergeSort _).map Prod.snd = [x₀]
  rw [hflat]; simp

end SmallTimeAnalysis

/-! ### Semigroup expectation bridge `integral_finiteBondFold_eq_jumpSemigroup` -/

section SemigroupBridge

private def bondExpect {S : Type*} (a b : ℤ) (step : ℤ → S → S) (u : ℝ) (g : S → ℝ) (s₀ : S) : ℝ :=
  ∫ ω, g (finiteBondFold a b step u s₀ ω) ∂(contactGraphicalMeasure ℤ)

private lemma integrable_comp_finiteBondFold {S : Type*} [Finite S] (a b : ℤ)
    (step : ℤ → S → S) (u : ℝ) (g : S → ℝ) (s₀ : S) :
    Integrable (fun ω ↦ g (finiteBondFold a b step u s₀ ω)) (contactGraphicalMeasure ℤ) := by
  cases nonempty_fintype S
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let C : ℝ := ∑ s : S, |g s|
  refine Integrable.of_bound
    ((measurable_of_countable g).comp
      (measurable_finiteBondFold a b step u s₀)).aestronglyMeasurable
    C (ae_of_all _ fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using Finset.single_le_sum (f := fun s : S ↦ |g s|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (finiteBondFold a b step u s₀ ω))

private lemma bondExpect_add {S : Type*} [Finite S] (a b : ℤ)
    (step : ℤ → S → S) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (g : S → ℝ) (s₀ : S) :
    bondExpect a b step (s + h) g s₀ = bondExpect a b step s (bondExpect a b step h g) s₀ := by
  cases nonempty_fintype S
  classical
  let μ := contactGraphicalMeasure ℤ
  let u := Real.toNNReal s
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hind := indepFun_truncateSample_timeShiftSample (V := ℤ) 1 u
  have hmp_shift := measurePreserving_timeShiftSample (V := ℤ) 1 u
  have hae : (fun ω ↦ g (finiteBondFold a b step (s + h) s₀ ω)) =ᵐ[μ]
      fun ω ↦ ∑ s₁ : S,
        ((if finiteBondFold a b step s s₀ (truncateSample 1 u ω) = s₁ then (1 : ℝ) else 0) *
          g (finiteBondFold a b step h s₁ (timeShiftSample 1 u ω))) := by
    filter_upwards [ae_finiteBondFold_add a b step hs hh] with ω hω
    rw [hω s₀]
    dsimp only [u]; simp
  have hmeas_X (s₁ : S) :
      Measurable fun v : ContactGraphicalSample ℤ ↦
        if finiteBondFold a b step s s₀ v = s₁ then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_eq_fun (measurable_finiteBondFold a b step s s₀) measurable_const)
      measurable_const measurable_const
  have hmeas_Y (s₁ : S) :
      Measurable fun v : ContactGraphicalSample ℤ ↦ g (finiteBondFold a b step h s₁ v) :=
    (measurable_of_countable g).comp (measurable_finiteBondFold a b step h s₁)
  have hint_prod (s₁ : S) :
      Integrable (fun ω ↦
        (if finiteBondFold a b step s s₀ (truncateSample 1 u ω) = s₁ then (1 : ℝ) else 0) *
          g (finiteBondFold a b step h s₁ (timeShiftSample 1 u ω))) μ := by
    let C : ℝ := ∑ r : S, |g r|
    refine Integrable.of_bound
      (((hmeas_X s₁).comp (measurable_truncateSample 1 u)).mul
        ((hmeas_Y s₁).comp (measurable_timeShiftSample 1 u))).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ ?_)
    have hle : |g (finiteBondFold a b step h s₁ (timeShiftSample 1 u ω))| ≤ C :=
      Finset.single_le_sum (f := fun r : S ↦ |g r|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    by_cases hcond : finiteBondFold a b step s s₀ (truncateSample 1 u ω) = s₁ <;>
      simp [hcond, Real.norm_eq_abs, hle,
        show (0 : ℝ) ≤ C from Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  rw [bondExpect, integral_congr_ae hae, integral_sum' Finset.univ fun s₁ _ ↦ hint_prod s₁]
  have hterm (s₁ : S) :
      ∫ ω, (if finiteBondFold a b step s s₀ (truncateSample 1 u ω) = s₁ then (1 : ℝ) else 0) *
          g (finiteBondFold a b step h s₁ (timeShiftSample 1 u ω)) ∂μ =
        (∫ ω, (if finiteBondFold a b step s s₀ ω = s₁ then (1 : ℝ) else 0) ∂μ) *
          bondExpect a b step h g s₁ := by
    have hind_s₁ : IndepFun
        (fun ω ↦ if finiteBondFold a b step s s₀ (truncateSample 1 u ω) = s₁ then (1 : ℝ) else 0)
        (fun ω ↦ g (finiteBondFold a b step h s₁ (timeShiftSample 1 u ω))) μ :=
      hind.comp (hmeas_X s₁) (hmeas_Y s₁)
    have hmul := hind_s₁.integral_mul_eq_mul_integral
      ((hmeas_X s₁).comp (measurable_truncateSample 1 u)).aestronglyMeasurable
      ((hmeas_Y s₁).comp (measurable_timeShiftSample 1 u)).aestronglyMeasurable
    refine hmul.trans ?_
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_mem_goodBondSample s] with ω hω
      rw [finiteBondFold, finiteBondFold, intervalBondWord_truncateSample s hω]
    · rw [bondExpect, ← hmp_shift.map_eq,
        integral_map (measurable_timeShiftSample 1 u).aemeasurable
          (hmeas_Y s₁).aestronglyMeasurable]
  simp_rw [hterm]
  have hrhs : bondExpect a b step s (bondExpect a b step h g) s₀ =
      ∑ s₁ : S, (∫ ω, (if finiteBondFold a b step s s₀ ω = s₁ then (1 : ℝ) else 0) ∂μ) *
        bondExpect a b step h g s₁ := by
    have hsum_fn : (fun ω ↦ bondExpect a b step h g (finiteBondFold a b step s s₀ ω)) =
        fun ω ↦ ∑ s₁ : S, (if finiteBondFold a b step s s₀ ω = s₁ then (1 : ℝ) else 0) *
          bondExpect a b step h g s₁ := by ext ω; simp
    rw [bondExpect, hsum_fn, integral_sum' Finset.univ fun s₁ _ ↦ ?_]
    · refine Finset.sum_congr rfl fun s₁ _ ↦ integral_mul_const _ _
    · refine (Integrable.of_bound (hmeas_X s₁).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
        ).mul_const _
      by_cases hc : finiteBondFold a b step s s₀ ω = s₁ <;> simp [hc]
  rw [hrhs]

private lemma abs_bondExpect_sub_self_le {S : Type*} [Fintype S] (a b : ℤ) (step : ℤ → S → S)
    {h : ℝ} (hh : 0 ≤ h) (g : S → ℝ) (s₀ : S) :
    |bondExpect a b step h g s₀ - g s₀| ≤
      2 * (∑ s : S, |g s|) *
        (1 - Real.exp (-(((Finset.Icc a b).card : ℝ) * h))) := by
  let μ := contactGraphicalMeasure ℤ
  let u := Real.toNNReal h
  have hu : (u : ℝ) = h := Real.coe_toNNReal h hh
  let E₀ := silentEvent a b u
  have hE₀ : MeasurableSet E₀ := measurableSet_silentEvent a b u
  let C : ℝ := ∑ s : S, |g s|
  have hint_diff : Integrable (fun ω ↦ g (finiteBondFold a b step h s₀ ω) - g s₀) μ :=
    (integrable_comp_finiteBondFold a b step h g s₀).sub (integrable_const _)
  have hdiff : bondExpect a b step h g s₀ - g s₀ =
      ∫ ω, (g (finiteBondFold a b step h s₀ ω) - g s₀) ∂μ := by
    rw [bondExpect, integral_sub (integrable_comp_finiteBondFold a b step h g s₀)
      (integrable_const _), integral_const, probReal_univ, one_smul]
  have hsplit := integral_add_compl hE₀ hint_diff
  have hE₀_zero : ∫ ω in E₀, (g (finiteBondFold a b step h s₀ ω) - g s₀) ∂μ = 0 := by
    have hae : ∀ᵐ ω ∂(μ.restrict E₀), g (finiteBondFold a b step h s₀ ω) - g s₀ = 0 := by
      rw [ae_restrict_iff' hE₀]
      filter_upwards [ae_mem_goodBondSample h] with ω hω hsil
      rw [finiteBondFold, intervalBondWord_eq_nil_of_silentEvent a b hω hsil]; simp
    rw [integral_congr_ae hae, integral_zero]
  rw [hdiff, ← hsplit, hE₀_zero, zero_add]
  have hbound : ∀ ω, ‖g (finiteBondFold a b step h s₀ ω) - g s₀‖ ≤ 2 * C := fun ω ↦ by
    rw [Real.norm_eq_abs]
    have h1 : |g (finiteBondFold a b step h s₀ ω)| ≤ C :=
      Finset.single_le_sum (f := fun s : S ↦ |g s|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    have h2 : |g s₀| ≤ C :=
      Finset.single_le_sum (f := fun s : S ↦ |g s|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    linarith [abs_sub (g (finiteBondFold a b step h s₀ ω)) (g s₀)]
  have hcompl : μ.real E₀ᶜ = 1 - Real.exp (-(((Finset.Icc a b).card : ℝ) * h)) := by
    rw [measureReal_compl hE₀, probReal_univ, measureReal_silentEvent a b u, hu]
  calc |∫ ω in E₀ᶜ, (g (finiteBondFold a b step h s₀ ω) - g s₀) ∂μ|
      = ‖∫ ω in E₀ᶜ, (g (finiteBondFold a b step h s₀ ω) - g s₀) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ (2 * C) * μ.real E₀ᶜ := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ E₀ᶜ)
        fun ω _ ↦ hbound ω
    _ = 2 * C * (1 - Real.exp (-(((Finset.Icc a b).card : ℝ) * h))) := by rw [hcompl]

private lemma continuousOn_bondExpect {S : Type*} [Finite S] (a b : ℤ)
    (step : ℤ → S → S) (g : S → ℝ) (s₀ : S) :
    ContinuousOn (fun u ↦ bondExpect a b step u g s₀) (Set.Ici 0) := by
  cases nonempty_fintype S
  let C : ℝ := ∑ s : S, |g s|
  let M : ℝ := (Finset.Icc a b).card
  have hstep_le {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hle : u₁ ≤ u₂) :
      |bondExpect a b step u₂ g s₀ - bondExpect a b step u₁ g s₀| ≤
        2 * C * (1 - Real.exp (-(M * (u₂ - u₁)))) := by
    have hh : 0 ≤ u₂ - u₁ := sub_nonneg.mpr hle
    have heq : u₂ = u₁ + (u₂ - u₁) := by ring
    conv_lhs => rw [heq, bondExpect_add a b step hu₁ hh]
    let d (s : S) : ℝ := bondExpect a b step (u₂ - u₁) g s - g s
    have hd (s : S) : |d s| ≤ 2 * C * (1 - Real.exp (-(M * (u₂ - u₁)))) :=
      abs_bondExpect_sub_self_le a b step hh g s
    have hdiff : bondExpect a b step u₁ (bondExpect a b step (u₂ - u₁) g) s₀ -
        bondExpect a b step u₁ g s₀ =
        ∫ ω, d (finiteBondFold a b step u₁ s₀ ω) ∂(contactGraphicalMeasure ℤ) := by
      rw [bondExpect, bondExpect, ← integral_sub
        (integrable_comp_finiteBondFold a b step u₁ _ s₀)
        (integrable_comp_finiteBondFold a b step u₁ g s₀)]
    rw [hdiff, ← Real.norm_eq_abs]
    have hle_norm := norm_integral_le_of_norm_le_const (μ := contactGraphicalMeasure ℤ)
      (f := fun ω ↦ d (finiteBondFold a b step u₁ s₀ ω))
      (C := 2 * C * (1 - Real.exp (-(M * (u₂ - u₁)))))
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hd _)
    simpa [probReal_univ] using hle_norm
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀ ε hε
  let φ (δ : ℝ) : ℝ := 2 * C * (1 - Real.exp (-(M * |δ|)))
  have hcont : Continuous φ := by fun_prop
  have h0 : φ 0 = 0 := by simp [φ]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ_pos, fun u hu hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlt : 2 * C * (1 - Real.exp (-(M * |u - u₀|))) < ε := by
    have h1 := @hδ (u - u₀) (by rw [Real.dist_eq, sub_zero]; exact hdist)
    rw [h0, Real.dist_eq, sub_zero] at h1
    exact (le_abs_self (φ (u - u₀))).trans_lt h1
  rcases le_total u₀ u with hle | hle
  · exact (hstep_le hu₀ hle).trans_lt (by simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hlt)
  · rw [abs_sub_comm]
    exact (hstep_le hu hle).trans_lt (by simpa [abs_of_nonpos (sub_nonpos.mpr hle)] using hlt)

private lemma tendsto_slope_bondExpect_zero {S : Type*} [Fintype S] [DecidableEq S] (a b : ℤ)
    (step : ℤ → S → S) (g : S → ℝ) (s₁ : S) :
    Tendsto (fun h : ℝ ↦ (bondExpect a b step h g s₁ - g s₁) / h)
      (𝓝[>] 0) (𝓝 (jumpGenerator (finiteBondRate a b step) g s₁)) := by
  let μ := contactGraphicalMeasure ℤ
  let I := Finset.Icc a b
  let M : ℝ := I.card
  let C : ℝ := ∑ s : S, |g s|
  let Lval : ℝ := ∑ x ∈ I, (g (step x s₁) - g s₁)
  rw [jumpGenerator_finiteBondRate]
  have hmain_tend : Tendsto (fun h : ℝ ↦ Real.exp (-(M * h)) * Lval) (𝓝[>] 0) (𝓝 Lval) := by
    have hc : Continuous fun h : ℝ ↦ Real.exp (-(M * h)) * Lval := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have herr_tend : Tendsto (fun h : ℝ ↦ 2 * C * M * (1 - Real.exp (-(M * h))))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ 2 * C * M * (1 - Real.exp (-(M * h))) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp hmain_tend) (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp herr_tend) (ε / 2) (half_pos hε)] with h hh h1 h2
  have hh_pos : 0 < h := hh
  let u := Real.toNNReal h
  have hu : (u : ℝ) = h := Real.coe_toNNReal h hh_pos.le
  let E₀ := silentEvent a b u
  let E₁ := singleRingEvent a b u
  let U₁ := ⋃ x ∈ I, E₁ x
  let R := multiRingEvent a b u
  have hE₀ : MeasurableSet E₀ := measurableSet_silentEvent a b u
  have hU₁ : MeasurableSet U₁ :=
    Finset.measurableSet_biUnion I fun x _ ↦ measurableSet_singleRingEvent a b u x
  have hdisj₀₁ : Disjoint E₀ U₁ :=
    Set.disjoint_iUnion₂_right.mpr fun x hx ↦ disjoint_silent_singleRing a b u hx
  let D (ω : ContactGraphicalSample ℤ) : ℝ := g (finiteBondFold a b step h s₁ ω) - g s₁
  have hint_D : Integrable D μ :=
    (integrable_comp_finiteBondFold a b step h g s₁).sub (integrable_const _)
  have hdiff : bondExpect a b step h g s₁ - g s₁ = ∫ ω, D ω ∂μ := by
    rw [bondExpect, integral_sub (integrable_comp_finiteBondFold a b step h g s₁)
      (integrable_const _), integral_const, probReal_univ, one_smul]
  have hsplit := integral_add_compl (hE₀.union hU₁) hint_D
  change ∫ ω in E₀ ∪ U₁, D ω ∂μ + ∫ ω in R, D ω ∂μ = ∫ ω, D ω ∂μ at hsplit
  rw [setIntegral_union hdisj₀₁ hU₁ hint_D.integrableOn hint_D.integrableOn] at hsplit
  have hint_E₀ : ∫ ω in E₀, D ω ∂μ = 0 := by
    have hae : ∀ᵐ ω ∂(μ.restrict E₀), D ω = 0 := by
      rw [ae_restrict_iff' hE₀]
      filter_upwards [ae_mem_goodBondSample h] with ω hω hsil
      simp [D, finiteBondFold, intervalBondWord_eq_nil_of_silentEvent a b hω hsil]
    rw [integral_congr_ae hae, integral_zero]
  have hint_U₁ : ∫ ω in U₁, D ω ∂μ = h * Real.exp (-(M * h)) * Lval := by
    rw [integral_biUnion_finset I (fun x _ ↦ measurableSet_singleRingEvent a b u x)
      (pairwiseDisjoint_singleRingEvent a b u) fun x _ ↦ hint_D.integrableOn]
    have hterm : ∀ x ∈ I, ∫ ω in E₁ x, D ω ∂μ =
        h * Real.exp (-(M * h)) * (g (step x s₁) - g s₁) := fun x hx ↦ by
      have hae : ∀ᵐ ω ∂(μ.restrict (E₁ x)), D ω = g (step x s₁) - g s₁ := by
        rw [ae_restrict_iff' (measurableSet_singleRingEvent a b u x)]
        filter_upwards [ae_mem_goodBondSample h] with ω hω h1ring
        simp [D, finiteBondFold,
          intervalBondWord_eq_singleton_of_singleRingEvent a b hh_pos hx hω h1ring]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul,
        measureReal_singleRingEvent a b u hx, hu]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hint_R_le : |∫ ω in R, D ω ∂μ| ≤ 2 * C * M * h * (1 - Real.exp (-(M * h))) := by
    have hD_le : ∀ ω, ‖D ω‖ ≤ 2 * C := fun ω ↦ by
      rw [Real.norm_eq_abs]
      have ha1 : |g (finiteBondFold a b step h s₁ ω)| ≤ C :=
        Finset.single_le_sum (f := fun s : S ↦ |g s|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
      have ha2 : |g s₁| ≤ C :=
        Finset.single_le_sum (f := fun s : S ↦ |g s|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
      linarith [abs_sub (g (finiteBondFold a b step h s₁ ω)) (g s₁)]
    have hC0 : 0 ≤ 2 * C := mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hm := measureReal_multiRingEvent_le a b u
    rw [hu] at hm
    calc |∫ ω in R, D ω ∂μ|
        = ‖∫ ω in R, D ω ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ (2 * C) * μ.real R :=
          norm_setIntegral_le_of_norm_le_const (measure_lt_top μ R) fun ω _ ↦ hD_le ω
      _ ≤ (2 * C) * (M * h * (1 - Real.exp (-(M * h)))) :=
          mul_le_mul_of_nonneg_left hm hC0
      _ = 2 * C * M * h * (1 - Real.exp (-(M * h))) := by ring
  have hquot : (bondExpect a b step h g s₁ - g s₁) / h =
      Real.exp (-(M * h)) * Lval + (∫ ω in R, D ω ∂μ) / h := by
    rw [hdiff, ← hsplit, hint_E₀, zero_add, hint_U₁, add_div,
      mul_assoc, mul_div_cancel_left₀ _ hh_pos.ne']
  have hR_div : |(∫ ω in R, D ω ∂μ) / h| ≤ 2 * C * M * (1 - Real.exp (-(M * h))) := by
    rw [abs_div, abs_of_pos hh_pos]
    exact (div_le_iff₀ hh_pos).mpr (by linarith)
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [sub_zero] at h2
  have h2' : |(∫ ω in R, D ω ∂μ) / h| < ε / 2 := hR_div.trans_lt ((le_abs_self _).trans_lt h2)
  change |(bondExpect a b step h g s₁ - g s₁) / h - Lval| < ε
  rw [hquot, show Real.exp (-(M * h)) * Lval + (∫ ω in R, D ω ∂μ) / h - Lval =
    (Real.exp (-(M * h)) * Lval - Lval) + (∫ ω in R, D ω ∂μ) / h by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma hasDerivWithinAt_bondExpect_Ici {S : Type*} [Fintype S] [DecidableEq S] (a b : ℤ)
    (step : ℤ → S → S) {u : ℝ} (hu : 0 ≤ u) (g : S → ℝ) (s₀ : S) :
    HasDerivWithinAt (fun τ ↦ bondExpect a b step τ g s₀)
      (bondExpect a b step u (jumpGenerator (finiteBondRate a b step) g) s₀) (Set.Ici u) u := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ τ ∈ Set.Ici u \ {u},
      slope (fun r ↦ bondExpect a b step r g s₀) u τ =
        ∑ s₁ : S, bondExpect a b step u (fun r ↦ if r = s₁ then 1 else 0) s₀ *
          ((bondExpect a b step (τ - u) g s₁ - g s₁) / (τ - u)) := by
    intro τ hτ
    have hgt : u < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ.2)
    have hh : 0 < τ - u := sub_pos.mpr hgt
    have hτ_eq : τ = u + (τ - u) := by ring
    rw [slope_def_field]
    conv_lhs => rw [hτ_eq, bondExpect_add a b step hu hh.le g s₀]
    have hlin : ∀ φ : S → ℝ, bondExpect a b step u φ s₀ =
        ∑ s₁ : S, bondExpect a b step u (fun r ↦ if r = s₁ then 1 else 0) s₀ * φ s₁ := fun φ ↦ by
      have hfn : (fun ω ↦ φ (finiteBondFold a b step u s₀ ω)) =
          fun ω ↦ ∑ s₁ : S, (if finiteBondFold a b step u s₀ ω = s₁ then (1 : ℝ) else 0) *
            φ s₁ := by ext ω; simp
      rw [bondExpect, hfn, integral_sum' Finset.univ fun s₁ _ ↦ ?_]
      · exact Finset.sum_congr rfl fun s₁ _ ↦ integral_mul_const _ _
      · exact (integrable_comp_finiteBondFold a b step u
          (fun r ↦ if r = s₁ then (1 : ℝ) else 0) s₀).mul_const _
    rw [hlin (bondExpect a b step (τ - u) g), hlin g, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; ring
  have htarget : bondExpect a b step u (jumpGenerator (finiteBondRate a b step) g) s₀ =
      ∑ s₁ : S, bondExpect a b step u (fun r ↦ if r = s₁ then 1 else 0) s₀ *
        jumpGenerator (finiteBondRate a b step) g s₁ := by
    have hfn : (fun ω ↦ jumpGenerator (finiteBondRate a b step) g
        (finiteBondFold a b step u s₀ ω)) =
        fun ω ↦ ∑ s₁ : S, (if finiteBondFold a b step u s₀ ω = s₁ then (1 : ℝ) else 0) *
          jumpGenerator (finiteBondRate a b step) g s₁ := by ext ω; simp
    rw [bondExpect, hfn, integral_sum' Finset.univ fun s₁ _ ↦
      (integrable_comp_finiteBondFold a b step u
        (fun r ↦ if r = s₁ then (1 : ℝ) else 0) s₀).mul_const _]
    exact Finset.sum_congr rfl fun s₁ _ ↦ integral_mul_const _ _
  rw [htarget]
  have hsub_tend : Tendsto (fun τ : ℝ ↦ τ - u) (𝓝[Set.Ici u \ {u}] u) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun τ : ℝ ↦ τ - u := by fun_prop
      simpa using (hc.continuousAt (x := u)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact sub_pos.mpr (lt_of_le_of_ne hτ.1 (Ne.symm hτ.2))
  have hsum_tend : Tendsto
      (fun τ : ℝ ↦ ∑ s₁ : S, bondExpect a b step u (fun r ↦ if r = s₁ then 1 else 0) s₀ *
        ((bondExpect a b step (τ - u) g s₁ - g s₁) / (τ - u)))
      (𝓝[Set.Ici u \ {u}] u)
      (𝓝 (∑ s₁ : S, bondExpect a b step u (fun r ↦ if r = s₁ then 1 else 0) s₀ *
        jumpGenerator (finiteBondRate a b step) g s₁)) :=
    tendsto_sum' Finset.univ fun s₁ _ ↦
      ((tendsto_slope_bondExpect_zero a b step g s₁).comp hsub_tend).const_mul _
  exact hsum_tend.congr' (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hslope_eq τ hτ).symm)

/-- **Semigroup Expectation Bridge**: for any finite state space `S`, integer interval `[a, b]`,
`0 ≤ t`, observable `f : S → ℝ`, and initial state `s₀ : S`, the graphical expectation of
`f (finiteBondFold a b step t s₀ ω)` equals `jumpSemigroup (finiteBondRate a b step) t f s₀`. -/
theorem integral_finiteBondFold_eq_jumpSemigroup {S : Type*} [Fintype S] [DecidableEq S]
    (a b : ℤ) (step : ℤ → S → S) {t : ℝ} (ht : 0 ≤ t) (f : S → ℝ) (s₀ : S) :
    ∫ ω, f (finiteBondFold a b step t s₀ ω) ∂(contactGraphicalMeasure ℤ) =
      jumpSemigroup (finiteBondRate a b step) t f s₀ := by
  let q := finiteBondRate a b step
  change bondExpect a b step t f s₀ = jumpSemigroup q t f s₀
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [bondExpect]
  · let p (u : ℝ) (s₁ : S) : ℝ := bondExpect a b step u (fun r ↦ if r = s₁ then 1 else 0) s₀
    let Ψ (u : ℝ) : ℝ := ∑ s₁ : S, p u s₁ * jumpSemigroup q (t - u) f s₁
    have hlin (u : ℝ) (φ : S → ℝ) :
        bondExpect a b step u φ s₀ = ∑ s₁ : S, p u s₁ * φ s₁ := by
      have hfn : (fun ω ↦ φ (finiteBondFold a b step u s₀ ω)) =
          fun ω ↦ ∑ s₁ : S, (if finiteBondFold a b step u s₀ ω = s₁ then (1 : ℝ) else 0) *
            φ s₁ := by ext ω; simp
      rw [bondExpect, hfn, integral_sum' Finset.univ fun s₁ _ ↦
        (integrable_comp_finiteBondFold a b step u
          (fun r ↦ if r = s₁ then (1 : ℝ) else 0) s₀).mul_const _]
      exact Finset.sum_congr rfl fun s₁ _ ↦ integral_mul_const _ _
    have hcont : ContinuousOn Ψ (Set.Icc 0 t) :=
      continuousOn_sum' Finset.univ fun s₁ _ ↦
        ((continuousOn_bondExpect a b step _ s₀).mono Set.Icc_subset_Ici_self).mul
          (((continuous_jumpSemigroup_eval q f s₁).comp (continuous_const.sub continuous_id)
            ).continuousOn)
    have hderiv_zero : ∀ u ∈ Set.Ico 0 t, HasDerivWithinAt Ψ 0 (Set.Ici u) u := by
      intro u hu
      have hd_sum : HasDerivWithinAt Ψ
          (∑ s₁ : S, (bondExpect a b step u (jumpGenerator q (fun r ↦ if r = s₁ then 1 else 0)) s₀ *
              jumpSemigroup q (t - u) f s₁ +
            p u s₁ * (-jumpGenerator q (jumpSemigroup q (t - u) f) s₁)))
          (Set.Ici u) u := by
        refine hasDerivWithinAt_sum' Finset.univ fun s₁ _ ↦ ?_
        have hd1 := hasDerivWithinAt_bondExpect_Ici a b step hu.1
          (fun r ↦ if r = s₁ then 1 else 0) s₀
        have hd2 : HasDerivAt (fun τ ↦ jumpSemigroup q (t - τ) f s₁)
            (-jumpGenerator q (jumpSemigroup q (t - u) f) s₁) u :=
          ((hasDerivAt_jumpSemigroup q f s₁ (t - u)).comp u
            ((hasDerivAt_const u t).sub (hasDerivAt_id u))).congr_deriv (by simp)
        exact hd1.mul hd2.hasDerivWithinAt
      have hcancel : (∑ s₁ : S,
          (bondExpect a b step u (jumpGenerator q (fun r ↦ if r = s₁ then 1 else 0)) s₀ *
              jumpSemigroup q (t - u) f s₁ +
            p u s₁ * (-jumpGenerator q (jumpSemigroup q (t - u) f) s₁))) = 0 := by
        let g := jumpSemigroup q (t - u) f
        have hdecomp_g : g = ∑ s₁ : S, g s₁ • (fun r : S ↦ if r = s₁ then (1 : ℝ) else 0) := by
          ext r; simp [Finset.sum_apply]
        have hL_lin : jumpGenerator q g =
            ∑ s₁ : S, g s₁ • jumpGenerator q (fun r : S ↦ if r = s₁ then 1 else 0) := by
          conv_lhs => rw [hdecomp_g]
          have hind (F : Finset S) :
              jumpGenerator q (∑ s₁ ∈ F, g s₁ • (fun r : S ↦ if r = s₁ then (1 : ℝ) else 0)) =
                ∑ s₁ ∈ F, g s₁ • jumpGenerator q (fun r : S ↦ if r = s₁ then 1 else 0) := by
            induction F using Finset.induction_on with
            | empty => simp [jumpGenerator_zero]
            | insert c F hc ih =>
              rw [Finset.sum_insert hc, jumpGenerator_add, jumpGenerator_smul, ih,
                Finset.sum_insert hc]
          exact hind Finset.univ
        have hsum1 : ∑ s₁ : S,
            bondExpect a b step u (jumpGenerator q (fun r ↦ if r = s₁ then 1 else 0)) s₀ * g s₁ =
            bondExpect a b step u (jumpGenerator q g) s₀ := by
          rw [hlin u (jumpGenerator q g), hL_lin]
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
          rw [hlin u (jumpGenerator q (fun r ↦ if r = s₁ then 1 else 0)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun s₂ _ ↦ by ring
        have hsum2 : ∑ s₁ : S, p u s₁ * (-jumpGenerator q g s₁) =
            -bondExpect a b step u (jumpGenerator q g) s₀ := by
          rw [hlin u (jumpGenerator q g), ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun s₁ _ ↦ by ring
        rw [Finset.sum_add_distrib]
        change (∑ s₁ : S, bondExpect a b step u
            (jumpGenerator q (fun r ↦ if r = s₁ then 1 else 0)) s₀ * g s₁) +
          ∑ s₁ : S, p u s₁ * (-jumpGenerator q g s₁) = 0
        rw [hsum1, hsum2, add_neg_cancel]
      rwa [hcancel] at hd_sum
    have hconst := constant_of_has_deriv_right_zero hcont hderiv_zero t ⟨ht, le_rfl⟩
    have hΨ_t : Ψ t = bondExpect a b step t f s₀ := by
      simp only [Ψ, sub_self, jumpSemigroup_zero_apply, ← hlin t f]
    have hΨ_0 : Ψ 0 = jumpSemigroup q t f s₀ := by
      dsimp only [Ψ]; simp_rw [sub_zero]
      rw [← hlin 0 (jumpSemigroup q t f)]
      simp [bondExpect]
    linarith

end SemigroupBridge

/-! ### Active-jump word counters and time-integrated Campbell formula -/

/-- Number of active transitions executed along a deterministic bond word `w : List ℤ` starting from
`s₀ : S`, counting letters `x` encountered in a state `s` satisfying `activePred x s`. -/
def countActiveJumpsWord {S : Type*} (step : ℤ → S → S) (activePred : ℤ → S → Prop)
    [∀ x s, Decidable (activePred x s)] (w : List ℤ) (s₀ : S) : ℕ :=
  (w.foldl (fun (p : S × ℕ) x ↦ (step x p.1, p.2 + if activePred x p.1 then 1 else 0)) (s₀, 0)).2

theorem countActiveJumpsWord_def {S : Type*} (step : ℤ → S → S) (activePred : ℤ → S → Prop)
    [∀ x s, Decidable (activePred x s)] (w : List ℤ) (s₀ : S) :
    countActiveJumpsWord step activePred w s₀ =
      (w.foldl (fun (p : S × ℕ) x ↦
        (step x p.1, p.2 + if activePred x p.1 then 1 else 0)) (s₀, 0)).2 := by
  rfl

@[simp, grind =] theorem countActiveJumpsWord_nil {S : Type*} (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (s₀ : S) :
    countActiveJumpsWord step activePred [] s₀ = 0 := by
  rfl

private lemma foldl_state_count_eq {S : Type*} (step : ℤ → S → S) (activePred : ℤ → S → Prop)
    [∀ x s, Decidable (activePred x s)] (w : List ℤ) (s₀ : S) (c₀ : ℕ) :
    w.foldl (fun (p : S × ℕ) x ↦ (step x p.1, p.2 + if activePred x p.1 then 1 else 0)) (s₀, c₀) =
      (w.foldl (fun s x ↦ step x s) s₀, c₀ + countActiveJumpsWord step activePred w s₀) := by
  induction w generalizing s₀ c₀ with
  | nil => simp [countActiveJumpsWord]
  | cons x ws ih =>
    rw [List.foldl_cons, List.foldl_cons, countActiveJumpsWord, List.foldl_cons]
    dsimp only
    rw [ih, ih]
    ext <;> [rfl; omega]

@[simp, grind =] theorem countActiveJumpsWord_cons {S : Type*} (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (x : ℤ) (w : List ℤ)
    (s₀ : S) :
    countActiveJumpsWord step activePred (x :: w) s₀ =
      (if activePred x s₀ then 1 else 0) + countActiveJumpsWord step activePred w (step x s₀) := by
  rw [countActiveJumpsWord, List.foldl_cons, zero_add, foldl_state_count_eq]

/-- Word-concatenation additivity of `countActiveJumpsWord`. -/
@[simp, grind =] theorem countActiveJumpsWord_append {S : Type*} (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (w₁ w₂ : List ℤ) (s₀ : S) :
    countActiveJumpsWord step activePred (w₁ ++ w₂) s₀ =
      countActiveJumpsWord step activePred w₁ s₀ +
        countActiveJumpsWord step activePred w₂ (w₁.foldl (fun s x ↦ step x s) s₀) := by
  rw [countActiveJumpsWord, List.foldl_append, foldl_state_count_eq, foldl_state_count_eq]
  dsimp only; omega

private lemma countActiveJumpsWord_le_length {S : Type*} (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (w : List ℤ) (s₀ : S) :
    countActiveJumpsWord step activePred w s₀ ≤ w.length := by
  induction w generalizing s₀ with
  | nil => simp
  | cons x ws ih =>
    rw [countActiveJumpsWord_cons, List.length_cons]
    have h1 : (if activePred x s₀ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    exact Nat.add_le_add h1 (ih (step x s₀)) |>.trans_eq (Nat.add_comm _ _)

/-- Graphical active-jump count on `[a, b] ∩ ℤ` over `(0, t]`, counting Poisson bond rings along
`intervalBondWord (a - 1) (b + 1) t ω` that satisfy `activePred`. -/
def countActiveJumps {S : Type*} (a b : ℤ) (step : ℤ → S → S) (activePred : ℤ → S → Prop)
    [∀ x s, Decidable (activePred x s)] (t : ℝ) (s₀ : S) (ω : ContactGraphicalSample ℤ) : ℕ :=
  countActiveJumpsWord step activePred (intervalBondWord (a - 1) (b + 1) t ω) s₀

theorem countActiveJumps_def {S : Type*} (a b : ℤ) (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (t : ℝ) (s₀ : S)
    (ω : ContactGraphicalSample ℤ) :
    countActiveJumps a b step activePred t s₀ ω =
      countActiveJumpsWord step activePred (intervalBondWord (a - 1) (b + 1) t ω) s₀ := by
  rfl

/-- On nonpositive horizons $t \le 0$, `countActiveJumps` is identically zero. -/
@[simp, grind =] theorem countActiveJumps_of_nonpos {S : Type*} {t : ℝ} (ht : t ≤ 0) (a b : ℤ)
    (step : ℤ → S → S) (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (s₀ : S)
    (ω : ContactGraphicalSample ℤ) :
    countActiveJumps a b step activePred t s₀ ω = 0 := by
  simp [countActiveJumps, intervalBondWord_of_nonpos ht]

/-- `countActiveJumps a b step activePred t s₀` is a measurable `ℕ`-valued random variable. -/
theorem measurable_countActiveJumps {S : Type*} (a b : ℤ) (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (t : ℝ) (s₀ : S) :
    Measurable (countActiveJumps a b step activePred t s₀) :=
  measurable_comp_intervalBondWord (a - 1) (b + 1) t fun w ↦
    countActiveJumpsWord step activePred w s₀

/-- Almost-sure past-future additivity of `countActiveJumps` across `truncateSample` and
`timeShiftSample` for $s, h \ge 0$. -/
theorem ae_countActiveJumps_add {S : Type*} (a b : ℤ) (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) :
    ∀ᵐ ω ∂(contactGraphicalMeasure ℤ), ∀ s₀ : S,
      countActiveJumps a b step activePred (s + h) s₀ ω =
        countActiveJumps a b step activePred s s₀ (truncateSample 1 (Real.toNNReal s) ω) +
          countActiveJumps a b step activePred h
            (finiteBondFold a b step s s₀ (truncateSample 1 (Real.toNNReal s) ω))
            (timeShiftSample 1 (Real.toNNReal s) ω) := by
  filter_upwards [ae_intervalBondWord_add hs hh] with ω hω s₀
  simp only [countActiveJumps, finiteBondFold, hω (a - 1) (b + 1), countActiveJumpsWord_append]

private lemma ae_countActiveJumps_le_totalBondCount {S : Type*} (a b : ℤ) (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (t : ℝ) (s₀ : S) :
    ∀ᵐ ω ∂(contactGraphicalMeasure ℤ),
      countActiveJumps a b step activePred t s₀ ω ≤
        totalBondCount a b (Real.toNNReal t) ω := by
  filter_upwards [ae_mem_goodBondSample t] with ω hω
  exact (countActiveJumpsWord_le_length step activePred _ s₀).trans
    (length_intervalBondWord_le_totalBondCount a b hω)

/-- `countActiveJumps` is integrable under `contactGraphicalMeasure ℤ` at every horizon
$t \in \mathbb{R}$. -/
theorem integrable_countActiveJumps {S : Type*} (a b : ℤ) (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (t : ℝ) (s₀ : S) :
    Integrable (fun ω ↦ (countActiveJumps a b step activePred t s₀ ω : ℝ))
      (contactGraphicalMeasure ℤ) := by
  refine (integrable_totalBondCount a b (Real.toNNReal t)).mono
    (measurable_from_top.comp (measurable_countActiveJumps a b step activePred t s₀)
      ).aestronglyMeasurable ?_
  filter_upwards [ae_countActiveJumps_le_totalBondCount a b step activePred t s₀] with ω hω
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hω

section CampbellProof

private def activeExpect {S : Type*} (a b : ℤ) (step : ℤ → S → S) (activePred : ℤ → S → Prop)
    [∀ x s, Decidable (activePred x s)] (u : ℝ) (s₀ : S) : ℝ :=
  ∫ ω, (countActiveJumps a b step activePred u s₀ ω : ℝ) ∂(contactGraphicalMeasure ℤ)

private lemma activeExpect_le_mul {S : Type*} (a b : ℤ) (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] {h : ℝ} (hh : 0 ≤ h)
    (s₀ : S) :
    activeExpect a b step activePred h s₀ ≤ ((Finset.Icc a b).card : ℝ) * h := by
  calc activeExpect a b step activePred h s₀
      ≤ ∫ ω, (totalBondCount a b (Real.toNNReal h) ω : ℝ) ∂(contactGraphicalMeasure ℤ) := by
        refine integral_mono_ae (integrable_countActiveJumps a b step activePred h s₀)
          (integrable_totalBondCount a b (Real.toNNReal h)) ?_
        filter_upwards [ae_countActiveJumps_le_totalBondCount a b step activePred h s₀] with ω hω
        exact_mod_cast hω
    _ = ((Finset.Icc a b).card : ℝ) * h := by
        rw [integral_totalBondCount, Real.coe_toNNReal h hh]

private lemma activeExpect_nonneg {S : Type*} (a b : ℤ) (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (u : ℝ) (s₀ : S) :
    0 ≤ activeExpect a b step activePred u s₀ :=
  integral_nonneg fun _ω ↦ Nat.cast_nonneg _

private lemma activeExpect_add {S : Type*} [Fintype S] (a b : ℤ)
    (step : ℤ → S → S) (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)]
    {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) (s₀ : S) :
    activeExpect a b step activePred (u + h) s₀ =
      activeExpect a b step activePred u s₀ +
        ∑ s₁ : S, (contactGraphicalMeasure ℤ).real {ω | finiteBondFold a b step u s₀ ω = s₁} *
          activeExpect a b step activePred h s₁ := by
  classical
  let μ := contactGraphicalMeasure ℤ
  let v := Real.toNNReal u
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hind := indepFun_truncateSample_timeShiftSample (V := ℤ) 1 v
  have hmp_shift := measurePreserving_timeShiftSample (V := ℤ) 1 v
  have hae : (fun ω ↦ (countActiveJumps a b step activePred (u + h) s₀ ω : ℝ)) =ᵐ[μ]
      fun ω ↦ (countActiveJumps a b step activePred u s₀ (truncateSample 1 v ω) : ℝ) +
        ∑ s₁ : S,
          (if finiteBondFold a b step u s₀ (truncateSample 1 v ω) = s₁ then (1 : ℝ) else 0) *
            (countActiveJumps a b step activePred h s₁ (timeShiftSample 1 v ω) : ℝ) := by
    filter_upwards [ae_countActiveJumps_add a b step activePred hu hh] with ω hω
    rw [hω s₀, Nat.cast_add]; dsimp only [v]; simp
  have hmeas_X (s₁ : S) :
      Measurable fun ω' : ContactGraphicalSample ℤ ↦
        if finiteBondFold a b step u s₀ ω' = s₁ then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_eq_fun (measurable_finiteBondFold a b step u s₀) measurable_const)
      measurable_const measurable_const
  have hmeas_Y (s₁ : S) :
      Measurable fun ω' : ContactGraphicalSample ℤ ↦
        (countActiveJumps a b step activePred h s₁ ω' : ℝ) :=
    measurable_from_top.comp (measurable_countActiveJumps a b step activePred h s₁)
  have hint_first :
      Integrable (fun ω ↦ (countActiveJumps a b step activePred u s₀ (truncateSample 1 v ω) : ℝ))
        μ := by
    refine (integrable_countActiveJumps a b step activePred u s₀).congr ?_
    filter_upwards [ae_mem_goodBondSample u] with ω hω
    simp only [countActiveJumps, v, intervalBondWord_truncateSample u hω]
  have hint_shift (s₁ : S) :
      Integrable (fun ω ↦ (countActiveJumps a b step activePred h s₁ (timeShiftSample 1 v ω) : ℝ))
        μ :=
    hmp_shift.integrable_comp_of_integrable (integrable_countActiveJumps a b step activePred h s₁)
  have hint_term (s₁ : S) :
      Integrable (fun ω ↦
        (if finiteBondFold a b step u s₀ (truncateSample 1 v ω) = s₁ then (1 : ℝ) else 0) *
          (countActiveJumps a b step activePred h s₁ (timeShiftSample 1 v ω) : ℝ)) μ := by
    refine (hint_shift s₁).mono
      (((hmeas_X s₁).comp (measurable_truncateSample 1 v)).mul
        ((hmeas_Y s₁).comp (measurable_timeShiftSample 1 v))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hc : finiteBondFold a b step u s₀ (truncateSample 1 v ω) = s₁ <;> simp [hc]
  rw [activeExpect, integral_congr_ae hae,
    integral_add hint_first (integrable_sum' Finset.univ fun s₁ _ ↦ hint_term s₁),
    integral_sum' Finset.univ fun s₁ _ ↦ hint_term s₁]
  have hfirst_eq :
      ∫ ω, (countActiveJumps a b step activePred u s₀ (truncateSample 1 v ω) : ℝ) ∂μ =
        activeExpect a b step activePred u s₀ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_goodBondSample u] with ω hω
    simp only [countActiveJumps, v, intervalBondWord_truncateSample u hω]
  rw [hfirst_eq]
  congr 1
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  have hind_s₁ : IndepFun
      (fun ω ↦ if finiteBondFold a b step u s₀ (truncateSample 1 v ω) = s₁ then (1 : ℝ) else 0)
      (fun ω ↦ (countActiveJumps a b step activePred h s₁ (timeShiftSample 1 v ω) : ℝ)) μ :=
    hind.comp (hmeas_X s₁) (hmeas_Y s₁)
  have hmul := hind_s₁.integral_mul_eq_mul_integral
    ((hmeas_X s₁).comp (measurable_truncateSample 1 v)).aestronglyMeasurable
    ((hmeas_Y s₁).comp (measurable_timeShiftSample 1 v)).aestronglyMeasurable
  refine hmul.trans ?_
  congr 1
  · have htrunc_eq :
        ∫ ω, (if finiteBondFold a b step u s₀ (truncateSample 1 v ω) = s₁ then (1 : ℝ) else 0) ∂μ =
          ∫ ω, (if finiteBondFold a b step u s₀ ω = s₁ then (1 : ℝ) else 0) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_goodBondSample u] with ω hω
      rw [finiteBondFold, finiteBondFold, intervalBondWord_truncateSample u hω]
    rw [htrunc_eq]
    have hindic : (fun ω ↦ if finiteBondFold a b step u s₀ ω = s₁ then (1 : ℝ) else 0) =
        {ω | finiteBondFold a b step u s₀ ω = s₁}.indicator 1 := by
      ext ω; simp [Set.indicator]
    rw [hindic, integral_indicator_one
      (measurableSet_eq_fun (measurable_finiteBondFold a b step u s₀) measurable_const)]
  · rw [activeExpect, ← hmp_shift.map_eq,
      integral_map (measurable_timeShiftSample 1 v).aemeasurable
        (hmeas_Y s₁).aestronglyMeasurable]

private lemma continuousOn_activeExpect {S : Type*} [Finite S] (a b : ℤ)
    (step : ℤ → S → S) (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (s₀ : S) :
    ContinuousOn (fun u ↦ activeExpect a b step activePred u s₀) (Set.Ici 0) := by
  cases nonempty_fintype S
  classical
  let μ := contactGraphicalMeasure ℤ
  let M : ℝ := (Finset.Icc a b).card
  have hprob_sum (u : ℝ) :
      ∑ s₁ : S, μ.real {ω | finiteBondFold a b step u s₀ ω = s₁} = 1 := by
    let _ : MeasurableSpace S := ⊤
    have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
    have huniv : (⋃ s₁ ∈ (Finset.univ : Finset S), {ω | finiteBondFold a b step u s₀ ω = s₁}) =
        Set.univ := by ext ω; simp
    have hdisj : (↑(Finset.univ : Finset S) : Set S).PairwiseDisjoint
        fun s₁ ↦ {ω | finiteBondFold a b step u s₀ ω = s₁} :=
      fun s₁ _ s₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← measureReal_biUnion_finset hdisj fun s₁ _ ↦
      measurableSet_eq_fun (measurable_finiteBondFold a b step u s₀) measurable_const,
      huniv, probReal_univ]
  have hstep_le {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hle : u₁ ≤ u₂) :
      |activeExpect a b step activePred u₂ s₀ - activeExpect a b step activePred u₁ s₀| ≤
        M * (u₂ - u₁) := by
    have hh : 0 ≤ u₂ - u₁ := sub_nonneg.mpr hle
    have heq : u₂ = u₁ + (u₂ - u₁) := by ring
    conv_lhs => rw [heq, activeExpect_add a b step activePred hu₁ hh s₀, add_sub_cancel_left]
    rw [abs_of_nonneg (Finset.sum_nonneg fun s₁ _ ↦ mul_nonneg measureReal_nonneg
      (activeExpect_nonneg a b step activePred _ s₁))]
    calc ∑ s₁ : S, μ.real {ω | finiteBondFold a b step u₁ s₀ ω = s₁} *
          activeExpect a b step activePred (u₂ - u₁) s₁
        ≤ ∑ s₁ : S, μ.real {ω | finiteBondFold a b step u₁ s₀ ω = s₁} * (M * (u₂ - u₁)) :=
          Finset.sum_le_sum fun s₁ _ ↦ mul_le_mul_of_nonneg_left
            (activeExpect_le_mul a b step activePred hh s₁) measureReal_nonneg
      _ = M * (u₂ - u₁) := by rw [← Finset.sum_mul, hprob_sum u₁, one_mul]
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀ ε hε
  refine ⟨ε / (M + 1), div_pos hε (by positivity), fun u hu hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hM_lt : M * |u - u₀| < ε := by
    have hM0 : 0 ≤ M := Nat.cast_nonneg _
    have h1 : M * |u - u₀| ≤ (M + 1) * |u - u₀| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 : (M + 1) * |u - u₀| < ε := by
      have hp : 0 < M + 1 := by positivity
      rwa [lt_div_iff₀ hp, mul_comm] at hdist
    exact h1.trans_lt h2
  rcases le_total u₀ u with hle | hle
  · exact (hstep_le hu₀ hle).trans_lt (by simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hM_lt)
  · rw [abs_sub_comm]
    exact (hstep_le hu hle).trans_lt (by simpa [abs_of_nonpos (sub_nonpos.mpr hle)] using hM_lt)

private lemma tendsto_div_activeExpect_zero {S : Type*} (a b : ℤ) (step : ℤ → S → S)
    (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)] (s₁ : S) :
    Tendsto (fun h : ℝ ↦ activeExpect a b step activePred h s₁ / h) (𝓝[>] 0)
      (𝓝 (∑ x ∈ Finset.Icc a b, if activePred x s₁ then (1 : ℝ) else 0)) := by
  let μ := contactGraphicalMeasure ℤ
  let I := Finset.Icc a b
  let M : ℝ := I.card
  let Aval : ℝ := ∑ x ∈ I, if activePred x s₁ then (1 : ℝ) else 0
  have hmain_tend : Tendsto (fun h : ℝ ↦ Real.exp (-(M * h)) * Aval) (𝓝[>] 0) (𝓝 Aval) := by
    have hc : Continuous fun h : ℝ ↦ Real.exp (-(M * h)) * Aval := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have herr_tend : Tendsto (fun h : ℝ ↦ M * (1 - Real.exp (-(M * h)))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ M * (1 - Real.exp (-(M * h))) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp hmain_tend) (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp herr_tend) (ε / 2) (half_pos hε)] with h hh h1 h2
  have hh_pos : 0 < h := hh
  let u := Real.toNNReal h
  have hu : (u : ℝ) = h := Real.coe_toNNReal h hh_pos.le
  let E₀ := silentEvent a b u
  let E₁ := singleRingEvent a b u
  let U₁ := ⋃ x ∈ I, E₁ x
  let R := multiRingEvent a b u
  have hE₀ : MeasurableSet E₀ := measurableSet_silentEvent a b u
  have hU₁ : MeasurableSet U₁ :=
    Finset.measurableSet_biUnion I fun x _ ↦ measurableSet_singleRingEvent a b u x
  have hR : MeasurableSet R := measurableSet_multiRingEvent a b u
  have hdisj₀₁ : Disjoint E₀ U₁ :=
    Set.disjoint_iUnion₂_right.mpr fun x hx ↦ disjoint_silent_singleRing a b u hx
  let J (ω : ContactGraphicalSample ℤ) : ℝ :=
    (countActiveJumps a b step activePred h s₁ ω : ℝ)
  have hint_J : Integrable J μ := integrable_countActiveJumps a b step activePred h s₁
  have hsplit := integral_add_compl (hE₀.union hU₁) hint_J
  change ∫ ω in E₀ ∪ U₁, J ω ∂μ + ∫ ω in R, J ω ∂μ = activeExpect a b step activePred h s₁ at hsplit
  rw [setIntegral_union hdisj₀₁ hU₁ hint_J.integrableOn hint_J.integrableOn] at hsplit
  have hint_E₀ : ∫ ω in E₀, J ω ∂μ = 0 := by
    have hae : ∀ᵐ ω ∂(μ.restrict E₀), J ω = 0 := by
      rw [ae_restrict_iff' hE₀]
      filter_upwards [ae_mem_goodBondSample h] with ω hω hsil
      simp [J, countActiveJumps, intervalBondWord_eq_nil_of_silentEvent a b hω hsil]
    rw [integral_congr_ae hae, integral_zero]
  have hint_U₁ : ∫ ω in U₁, J ω ∂μ = h * Real.exp (-(M * h)) * Aval := by
    rw [integral_biUnion_finset I (fun x _ ↦ measurableSet_singleRingEvent a b u x)
      (pairwiseDisjoint_singleRingEvent a b u) fun x _ ↦ hint_J.integrableOn]
    have hterm : ∀ x ∈ I, ∫ ω in E₁ x, J ω ∂μ =
        h * Real.exp (-(M * h)) * (if activePred x s₁ then (1 : ℝ) else 0) := fun x hx ↦ by
      have hae : ∀ᵐ ω ∂(μ.restrict (E₁ x)), J ω = if activePred x s₁ then (1 : ℝ) else 0 := by
        rw [ae_restrict_iff' (measurableSet_singleRingEvent a b u x)]
        filter_upwards [ae_mem_goodBondSample h] with ω hω h1ring
        simp only [J, countActiveJumps,
          intervalBondWord_eq_singleton_of_singleRingEvent a b hh_pos hx hω h1ring,
          countActiveJumpsWord_cons, countActiveJumpsWord_nil, add_zero]
        split_ifs <;> simp
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul,
        measureReal_singleRingEvent a b u hx, hu]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hint_R_nonneg : 0 ≤ ∫ ω in R, J ω ∂μ :=
    setIntegral_nonneg hR fun _ω _ ↦ Nat.cast_nonneg _
  have hint_R_le : ∫ ω in R, J ω ∂μ ≤ M * h * (1 - Real.exp (-(M * h))) := by
    have hm := setIntegral_totalBondCount_multiRingEvent a b u
    rw [hu] at hm
    calc ∫ ω in R, J ω ∂μ
        ≤ ∫ ω in R, (totalBondCount a b u ω : ℝ) ∂μ := by
          refine setIntegral_mono_ae hint_J.integrableOn
            (integrable_totalBondCount a b u).integrableOn ?_
          filter_upwards [ae_countActiveJumps_le_totalBondCount a b step activePred h s₁] with ω hω
          dsimp only [J, u]; exact_mod_cast hω
      _ = M * h * (1 - Real.exp (-(M * h))) := hm
  have hquot : activeExpect a b step activePred h s₁ / h =
      Real.exp (-(M * h)) * Aval + (∫ ω in R, J ω ∂μ) / h := by
    rw [← hsplit, hint_E₀, zero_add, hint_U₁, add_div, mul_assoc,
      mul_div_cancel_left₀ _ hh_pos.ne']
  have hR_div : |(∫ ω in R, J ω ∂μ) / h| ≤ M * (1 - Real.exp (-(M * h))) := by
    rw [abs_of_nonneg (div_nonneg hint_R_nonneg hh_pos.le)]
    exact (div_le_iff₀ hh_pos).mpr (by linarith)
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [sub_zero] at h2
  have h2' : |(∫ ω in R, J ω ∂μ) / h| < ε / 2 := hR_div.trans_lt ((le_abs_self _).trans_lt h2)
  change |activeExpect a b step activePred h s₁ / h - Aval| < ε
  rw [hquot, show Real.exp (-(M * h)) * Aval + (∫ ω in R, J ω ∂μ) / h - Aval =
    (Real.exp (-(M * h)) * Aval - Aval) + (∫ ω in R, J ω ∂μ) / h by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma hasDerivWithinAt_activeExpect_Ioi {S : Type*} [Finite S]
    (a b : ℤ) (step : ℤ → S → S) (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)]
    {u : ℝ} (hu : 0 ≤ u) (s₀ : S) :
    HasDerivWithinAt (fun τ ↦ activeExpect a b step activePred τ s₀)
      (∑ x ∈ Finset.Icc a b,
        (contactGraphicalMeasure ℤ).real {ω | activePred x (finiteBondFold a b step u s₀ ω)})
      (Set.Ioi u) u := by
  cases nonempty_fintype S
  classical
  let μ := contactGraphicalMeasure ℤ
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ τ ∈ Set.Ioi u \ {u},
      slope (fun r ↦ activeExpect a b step activePred r s₀) u τ =
        ∑ s₁ : S, μ.real {ω | finiteBondFold a b step u s₀ ω = s₁} *
          (activeExpect a b step activePred (τ - u) s₁ / (τ - u)) := by
    intro τ hτ
    have hh : 0 < τ - u := sub_pos.mpr hτ.1
    have hτ_eq : τ = u + (τ - u) := by ring
    rw [slope_def_field]
    conv_lhs => rw [hτ_eq, activeExpect_add a b step activePred hu hh.le s₀]
    rw [add_sub_cancel_left, Finset.sum_div]
    exact Finset.sum_congr rfl fun s₁ _ ↦ by ring
  have htarget :
      (∑ x ∈ Finset.Icc a b, μ.real {ω | activePred x (finiteBondFold a b step u s₀ ω)}) =
        ∑ s₁ : S, μ.real {ω | finiteBondFold a b step u s₀ ω = s₁} *
          ∑ x ∈ Finset.Icc a b, if activePred x s₁ then (1 : ℝ) else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    let Aset : Finset S := Finset.univ.filter fun s₁ ↦ activePred x s₁
    have hev : {ω | activePred x (finiteBondFold a b step u s₀ ω)} =
        ⋃ s₁ ∈ Aset, {ω | finiteBondFold a b step u s₀ ω = s₁} := by
      ext ω; simp [Aset]
    have hdisj : (↑Aset : Set S).PairwiseDisjoint
        fun s₁ ↦ {ω | finiteBondFold a b step u s₀ ω = s₁} :=
      fun s₁ _ s₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hev, measureReal_biUnion_finset hdisj fun s₁ _ ↦
      measurableSet_eq_fun (measurable_finiteBondFold a b step u s₀) measurable_const,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    split_ifs <;> ring
  rw [htarget]
  have hsub_tend : Tendsto (fun τ : ℝ ↦ τ - u) (𝓝[Set.Ioi u \ {u}] u) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun τ : ℝ ↦ τ - u := by fun_prop
      simpa using (hc.continuousAt (x := u)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact sub_pos.mpr hτ.1
  have hsum_tend : Tendsto
      (fun τ : ℝ ↦ ∑ s₁ : S, μ.real {ω | finiteBondFold a b step u s₀ ω = s₁} *
        (activeExpect a b step activePred (τ - u) s₁ / (τ - u)))
      (𝓝[Set.Ioi u \ {u}] u)
      (𝓝 (∑ s₁ : S, μ.real {ω | finiteBondFold a b step u s₀ ω = s₁} *
        ∑ x ∈ Finset.Icc a b, if activePred x s₁ then (1 : ℝ) else 0)) :=
    tendsto_sum' Finset.univ fun s₁ _ ↦
      ((tendsto_div_activeExpect_zero a b step activePred s₁).comp hsub_tend).const_mul _
  exact hsum_tend.congr' (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hslope_eq τ hτ).symm)

end CampbellProof

/-- **Time-Integrated Active-Jump Expectation Formula**: for any finite state space `S`, interval
`[a, b]`, `0 ≤ t`, and initial state `s₀ : S`, the expected number of active jumps in `(0, t]`
equals the time integral over `[0, t]` of the instantaneous active-bond probability sum. -/
theorem integral_countActiveJumps_eq_setIntegral {S : Type*} [Finite S]
    (a b : ℤ) (step : ℤ → S → S) (activePred : ℤ → S → Prop) [∀ x s, Decidable (activePred x s)]
    {t : ℝ} (ht : 0 ≤ t) (s₀ : S) :
    ∫ ω, (countActiveJumps a b step activePred t s₀ ω : ℝ) ∂(contactGraphicalMeasure ℤ) =
      ∫ u in Set.Icc 0 t, ∑ x ∈ Finset.Icc a b,
        (contactGraphicalMeasure ℤ).real {ω | activePred x (finiteBondFold a b step u s₀ ω)} := by
  cases nonempty_fintype S
  classical
  let μ := contactGraphicalMeasure ℤ
  let rateFn (u : ℝ) : ℝ :=
    ∑ x ∈ Finset.Icc a b, μ.real {ω | activePred x (finiteBondFold a b step u s₀ ω)}
  have hrate_eq : ∀ u ∈ Set.Icc 0 t,
      rateFn u = ∑ x ∈ Finset.Icc a b,
        jumpSemigroup (finiteBondRate a b step) u
          (fun s ↦ if activePred x s then (1 : ℝ) else 0) s₀ := by
    intro u hu
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← integral_finiteBondFold_eq_jumpSemigroup a b step hu.1
      (fun s ↦ if activePred x s then (1 : ℝ) else 0) s₀]
    let _ : MeasurableSpace S := ⊤
    have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
    have hindic : (fun ω ↦ if activePred x (finiteBondFold a b step u s₀ ω) then (1 : ℝ) else 0) =
        {ω | activePred x (finiteBondFold a b step u s₀ ω)}.indicator 1 := by
      ext ω; simp [Set.indicator]
    have hmeas : MeasurableSet {ω | activePred x (finiteBondFold a b step u s₀ ω)} := by
      have heq : {ω | activePred x (finiteBondFold a b step u s₀ ω)} =
          {ω | decide (activePred x (finiteBondFold a b step u s₀ ω)) = true} := by
        ext ω; simp
      rw [heq]
      exact measurableSet_eq_fun
        ((measurable_of_countable fun s ↦ decide (activePred x s)).comp
          (measurable_finiteBondFold a b step u s₀)) measurable_const
    rw [hindic, integral_indicator_one hmeas]
  have hcont_rate : ContinuousOn rateFn (Set.Icc 0 t) := by
    refine ContinuousOn.congr ?_ hrate_eq
    exact continuousOn_sum' (Finset.Icc a b) fun x _ ↦
      (continuous_jumpSemigroup_eval (finiteBondRate a b step)
        (fun s ↦ if activePred x s then (1 : ℝ) else 0) s₀).continuousOn
  have hint_rate : IntervalIntegrable rateFn volume 0 t :=
    hcont_rate.intervalIntegrable_of_Icc ht
  have hcont_F : ContinuousOn (fun u ↦ activeExpect a b step activePred u s₀) (Set.Icc 0 t) :=
    (continuousOn_activeExpect a b step activePred s₀).mono Set.Icc_subset_Ici_self
  have hderiv : ∀ u ∈ Set.Ioo 0 t,
      HasDerivWithinAt (fun τ ↦ activeExpect a b step activePred τ s₀) (rateFn u) (Set.Ioi u) u :=
    fun u hu ↦ hasDerivWithinAt_activeExpect_Ioi a b step activePred hu.1.le s₀
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont_F hderiv hint_rate
  have hF0 : activeExpect a b step activePred 0 s₀ = 0 := by simp [activeExpect]
  rw [hF0, sub_zero, intervalIntegral.integral_of_le ht,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hftc
  exact hftc.symm

end ProbabilityTheory
