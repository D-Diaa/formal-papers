module

public import PaperLib.Probability.ContactProcessPhaseTransition.PlanarBarrier
public import PaperLib.Probability.ContactProcessPhaseTransition.InfectionRay
public import PaperLib.Probability.ContactProcessPhaseTransition.SurvivalEvents

public import Mathlib.Analysis.Subadditive
import Mathlib.Probability.StrongLaw

/-!
# Half-Line Right Edge, Subadditive Speed, and $L^1$ Convergence

This module constructs the half-line right-edge process
`ProbabilityTheory.halfLineRightEdge` for the one-dimensional contact process on
`SimpleGraph.intLineGraph`, establishes its two-sided exponential-tail domination and
integrability, proves subadditivity via the measure-preserving edge-shift operator
`ProbabilityTheory.edgeShiftSample`, shows nonnegativity of the expected right edge in the
supercritical regime, and proves $L^1$ and in-probability convergence to the asymptotic
edge speed `ProbabilityTheory.edgeSpeed`.

## Main declarations
* `ProbabilityTheory.halfLineInfected`, `ProbabilityTheory.halfLineRightEdge`,
  `ProbabilityTheory.halfLineRightEdge_add`, `ProbabilityTheory.measurable_halfLineRightEdge`.
* `ProbabilityTheory.dryLeftRecovDist`, `ProbabilityTheory.ae_halfLineRightEdge_bounds`,
  `ProbabilityTheory.integrable_halfLineRightEdge`.
* `ProbabilityTheory.edgeShiftSample`, `ProbabilityTheory.measurePreserving_edgeShiftSample`,
  `ProbabilityTheory.indepFun_truncateSample_edgeShiftSample`,
  `ProbabilityTheory.ae_halfLineRightEdge_mul_add_le`.
* `ProbabilityTheory.subadditive_integral_halfLineRightEdge`,
  `ProbabilityTheory.integral_halfLineRightEdge_nonneg_of_pos_theta`,
  `ProbabilityTheory.edgeSpeed`, `ProbabilityTheory.tendsto_integral_halfLineRightEdge_div`,
  `ProbabilityTheory.tendsto_integral_abs_halfLineRightEdge_div_sub`,
  `ProbabilityTheory.tendsto_measureReal_abs_halfLineRightEdge_div_sub_gt`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Half-line infected set and right-edge process -/

section HalfLineEdge

/-- Set of vertices infected at time `t` from the half-line `(-∞, x]` starting at time `s`. -/
def halfLineInfected (rate s t : ℝ) (x : ℤ) (ω : ContactGraphicalSample ℤ) : Set ℤ :=
  {v | ∃ u ≤ x, (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate s u t v}

@[simp] theorem mem_halfLineInfected_iff {rate s t : ℝ} {x v : ℤ} {ω : ContactGraphicalSample ℤ} :
    v ∈ halfLineInfected rate s t x ω ↔
      ∃ u ≤ x, (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate s u t v := Iff.rfl

/-- Guarded half-line right edge $\sup \xi_{s, t}^{(-\infty, x]}(\omega)$, falling back to `x`
when the half-line infected set is empty or unbounded above. -/
def halfLineRightEdge (rate s t : ℝ) (x : ℤ) (ω : ContactGraphicalSample ℤ) : ℤ :=
  @ite _ ((halfLineInfected rate s t x ω).Nonempty ∧ BddAbove (halfLineInfected rate s t x ω))
    (Classical.propDecidable _) (sSup (halfLineInfected rate s t x ω)) x

theorem halfLineRightEdge_def (rate s t : ℝ) (x : ℤ) (ω : ContactGraphicalSample ℤ) :
    halfLineRightEdge rate s t x ω =
      @ite _ ((halfLineInfected rate s t x ω).Nonempty ∧ BddAbove (halfLineInfected rate s t x ω))
        (Classical.propDecidable _) (sSup (halfLineInfected rate s t x ω)) x := rfl

theorem halfLineRightEdge_of_nonempty_bddAbove {rate s t : ℝ} {x : ℤ}
    {ω : ContactGraphicalSample ℤ}
    (hne : (halfLineInfected rate s t x ω).Nonempty)
    (hbdd : BddAbove (halfLineInfected rate s t x ω)) :
    halfLineRightEdge rate s t x ω = sSup (halfLineInfected rate s t x ω) :=
  ite_eq_left ⟨hne, hbdd⟩

theorem mem_halfLineInfected_halfLineRightEdge {rate s t : ℝ} {x : ℤ}
    {ω : ContactGraphicalSample ℤ}
    (hne : (halfLineInfected rate s t x ω).Nonempty)
    (hbdd : BddAbove (halfLineInfected rate s t x ω)) :
    halfLineRightEdge rate s t x ω ∈ halfLineInfected rate s t x ω ∧
      ∀ v ∈ halfLineInfected rate s t x ω, v ≤ halfLineRightEdge rate s t x ω := by
  rw [halfLineRightEdge_of_nonempty_bddAbove hne hbdd]
  exact ⟨Int.csSup_mem hne hbdd, fun _ hv ↦ le_csSup hbdd hv⟩

theorem halfLineInfected_mono {rate s t : ℝ} {x y : ℤ} (hxy : x ≤ y)
    (ω : ContactGraphicalSample ℤ) :
    halfLineInfected rate s t x ω ⊆ halfLineInfected rate s t y ω :=
  fun _ ⟨u, hu, hp⟩ ↦ ⟨u, hu.trans hxy, hp⟩

theorem halfLineInfected_add (rate s t : ℝ) (x a : ℤ) (ω : ContactGraphicalSample ℤ) :
    halfLineInfected rate s t (x + a) ω =
      (· + a) '' halfLineInfected rate s t x (comapGraphicalSample (· + a) ω) := by
  ext v
  simp only [mem_halfLineInfected_iff, Set.mem_image]
  constructor
  · rintro ⟨u, hu, hp⟩
    refine ⟨v - a, ⟨u - a, by omega, ?_⟩, by omega⟩
    rw [hasOpenPath_comap_add_iff]
    simpa [sub_add_cancel] using hp
  · rintro ⟨w, ⟨u, hu, hp⟩, rfl⟩
    rw [hasOpenPath_comap_add_iff] at hp
    exact ⟨u + a, by omega, hp⟩

private theorem csSup_image_add_int {S : Set ℤ} (hne : S.Nonempty) (hbdd : BddAbove S) (a : ℤ) :
    sSup ((· + a) '' S) = sSup S + a := by
  have hne' : ((· + a) '' S).Nonempty := hne.image _
  have hbdd' : BddAbove ((· + a) '' S) := by
    rcases hbdd with ⟨B, hB⟩
    exact ⟨B + a, by rintro _ ⟨y, hy, rfl⟩; linarith [hB hy]⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne' ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [le_csSup hbdd hy]
  · have hmem : sSup S ∈ S := Int.csSup_mem hne hbdd
    exact le_csSup hbdd' ⟨sSup S, hmem, rfl⟩

@[simp] theorem halfLineRightEdge_add (rate s t : ℝ) (x a : ℤ) (ω : ContactGraphicalSample ℤ) :
    halfLineRightEdge rate s t (x + a) ω =
      halfLineRightEdge rate s t x (comapGraphicalSample (· + a) ω) + a := by
  rw [halfLineRightEdge_def, halfLineRightEdge_def, halfLineInfected_add]
  have hcond :
      (((· + a) '' halfLineInfected rate s t x (comapGraphicalSample (· + a) ω)).Nonempty ∧
        BddAbove ((· + a) '' halfLineInfected rate s t x (comapGraphicalSample (· + a) ω))) ↔
      ((halfLineInfected rate s t x (comapGraphicalSample (· + a) ω)).Nonempty ∧
        BddAbove (halfLineInfected rate s t x (comapGraphicalSample (· + a) ω))) := by
    constructor
    · rintro ⟨⟨_, y, hy, rfl⟩, ⟨B, hB⟩⟩
      exact ⟨⟨y, hy⟩, ⟨B - a, fun z hz ↦ by
        have hza : z + a ≤ B := hB ⟨z, hz, rfl⟩
        omega⟩⟩
    · rintro ⟨hne, ⟨B, hB⟩⟩
      exact ⟨hne.image _, ⟨B + a, by rintro _ ⟨y, hy, rfl⟩; linarith [hB hy]⟩⟩
  by_cases h : (halfLineInfected rate s t x (comapGraphicalSample (· + a) ω)).Nonempty ∧
      BddAbove (halfLineInfected rate s t x (comapGraphicalSample (· + a) ω))
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
    exact csSup_image_add_int h.1 h.2 a
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

theorem measurableSet_mem_halfLineInfected (rate s t : ℝ) (x v : ℤ) :
    MeasurableSet {ω | v ∈ halfLineInfected rate s t x ω} := by
  have heq : {ω | v ∈ halfLineInfected rate s t x ω} =
      ⋃ u : {u : ℤ // u ≤ x},
        {ω | (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate s u.1 t v} := by
    ext ω
    simp [Set.mem_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun u ↦
    measurableSet_hasOpenPath intLineGraph rate u.1 v measurable_const measurable_const

theorem measurable_halfLineRightEdge (rate s t : ℝ) (x : ℤ) :
    Measurable (halfLineRightEdge rate s t x) := by
  classical
  refine measurable_to_countable' fun z ↦ ?_
  let ξ_mem : ℤ → Set (ContactGraphicalSample ℤ) := fun y ↦
    {ω | y ∈ halfLineInfected rate s t x ω}
  have hm_ξ (y : ℤ) : MeasurableSet (ξ_mem y) := measurableSet_mem_halfLineInfected rate s t x y
  let Good : Set (ContactGraphicalSample ℤ) :=
    (⋃ y : ℤ, ξ_mem y) ∩ (⋃ B : ℤ, ⋂ y : {y : ℤ // B < y}, (ξ_mem y.1)ᶜ)
  have hGood_eq : Good = {ω | (halfLineInfected rate s t x ω).Nonempty ∧
      BddAbove (halfLineInfected rate s t x ω)} := by
    ext ω
    simp only [Good, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff,
      Subtype.forall, ξ_mem, Set.mem_ofPred_eq, Set.Nonempty, BddAbove, upperBounds]
    refine and_congr Iff.rfl ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun y hy ↦ not_lt.mp fun hlt ↦ hB y hlt hy⟩,
      fun ⟨B, hB⟩ ↦ ⟨B, fun y hlt hy ↦ not_le_of_gt hlt (hB hy)⟩⟩
  have hm_Good : MeasurableSet Good :=
    (MeasurableSet.iUnion hm_ξ).inter
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun y ↦ (hm_ξ y.1).compl)
  let SupEq : ℤ → Set (ContactGraphicalSample ℤ) := fun k ↦
    Good ∩ ξ_mem k ∩ (⋂ y : {y : ℤ // k < y}, (ξ_mem y.1)ᶜ)
  have hm_SupEq (k : ℤ) : MeasurableSet (SupEq k) :=
    (hm_Good.inter (hm_ξ k)).inter (MeasurableSet.iInter fun y ↦ (hm_ξ y.1).compl)
  have hpre : halfLineRightEdge rate s t x ⁻¹' {z} =
      if z = x then SupEq x ∪ Goodᶜ else SupEq z := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hG : ω ∈ Good
    · have hG' : (halfLineInfected rate s t x ω).Nonempty ∧
          BddAbove (halfLineInfected rate s t x ω) := by rw [hGood_eq] at hG; exact hG
      have hval : halfLineRightEdge rate s t x ω = sSup (halfLineInfected rate s t x ω) :=
        halfLineRightEdge_of_nonempty_bddAbove hG'.1 hG'.2
      have hSup_iff : ∀ k : ℤ, ω ∈ SupEq k ↔ sSup (halfLineInfected rate s t x ω) = k := fun k ↦ by
        simp only [SupEq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Subtype.forall,
          ξ_mem, Set.mem_ofPred_eq, hG, true_and]
        constructor
        · rintro ⟨hk, hgt⟩
          exact le_antisymm (csSup_le hG'.1 fun y hy ↦ not_lt.mp fun hlt ↦ hgt y hlt hy)
            (le_csSup hG'.2 hk)
        · rintro rfl
          exact ⟨Int.csSup_mem hG'.1 hG'.2, fun y hlt hy ↦ not_le_of_gt hlt (le_csSup hG'.2 hy)⟩
      split_ifs with hzx
      · subst hzx
        simp only [Set.mem_union, Set.mem_compl_iff, hG, not_true_eq_false, or_false, hSup_iff,
          hval]
      · simp only [hSup_iff, hval]
    · have hG' : ¬ ((halfLineInfected rate s t x ω).Nonempty ∧
          BddAbove (halfLineInfected rate s t x ω)) := by rw [hGood_eq] at hG; exact hG
      have hval : halfLineRightEdge rate s t x ω = x := ite_eq_right hG'
      split_ifs with hzx
      · subst hzx
        simp [hval, hG]
      · simp only [hval, eq_comm (a := x), hzx, SupEq, Set.mem_inter_iff, hG, false_and]
  rw [hpre]
  split_ifs
  · exact (hm_SupEq x).union hm_Good.compl
  · exact hm_SupEq z

theorem ae_halfLineRightEdge_zero_eq (rate : ℝ) (x : ℤ) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ, halfLineRightEdge rate 0 0 x ω = x := by
  filter_upwards [ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate le_rfl] with ω hno
  have hset : halfLineInfected rate 0 0 x ω = Set.Iic x := by
    ext v
    simp only [mem_halfLineInfected_iff, Set.mem_Iic]
    constructor
    · rintro ⟨u, hu, hp⟩
      cases hp with
      | residence => exact hu
      | @arrowStep _ m _ _ w _ h0m hm0 _ harrow _ =>
        have hm : m = 0 := le_antisymm hm0 h0m
        subst hm
        rw [hasActiveArrow_canonicalHarrisEnv_iff] at harrow
        rcases harrow with ⟨_, _, n, hn⟩
        exact False.elim (hno.2 u w ⟨n, by
          dsimp only
          rw [arrowArrival_def]
          exact Prod.ext hn rfl⟩)
    · intro hv
      refine ⟨v, hv, .residence le_rfl ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
        fun τ hτ hmem ↦ ?_)⟩
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0
      exact hno.1 v hmem
  have hne : (halfLineInfected rate 0 0 x ω).Nonempty := by
    rw [hset]; exact ⟨x, Set.mem_Iic.mpr le_rfl⟩
  have hbdd : BddAbove (halfLineInfected rate 0 0 x ω) := by
    rw [hset]; exact ⟨x, fun _ hy ↦ hy⟩
  rw [halfLineRightEdge_of_nonempty_bddAbove hne hbdd, hset]
  exact le_antisymm (csSup_le ⟨x, Set.mem_Iic.mpr le_rfl⟩ fun _ hy ↦ hy)
    (le_csSup ⟨x, fun _ hy ↦ hy⟩ (Set.mem_Iic.mpr le_rfl))

theorem halfLineRightEdge_truncateSample_eq {rate : ℝ} (hrate : 0 < rate)
    {t : ℝ≥0} {ω : ContactGraphicalSample ℤ} (hω : ω ∈ goodGraphicalSet ℤ)
    {s t' : ℝ} (ht' : t' ≤ (t : ℝ)) (x : ℤ) :
    halfLineRightEdge rate s t' x (truncateSample rate t ω) = halfLineRightEdge rate s t' x ω := by
  have hset : halfLineInfected rate s t' x (truncateSample rate t ω) =
      halfLineInfected rate s t' x ω := by
    ext v
    simp only [mem_halfLineInfected_iff]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦
      hasOpenPath_truncateSample_iff hrate hω ht'
  rw [halfLineRightEdge_def, halfLineRightEdge_def, hset]

theorem halfLineRightEdge_timeShiftSample_eq {rate : ℝ} (hrate : 0 < rate)
    {t : ℝ≥0} {ω : ContactGraphicalSample ℤ} (hω : ω ∈ goodGraphicalSet ℤ)
    (hno : (∀ u : ℤ, (t : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
      (∀ u v : ℤ, ((t : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows u v))
    {s s' : ℝ} (hs : 0 ≤ s) (x : ℤ) :
    halfLineRightEdge rate s s' x (timeShiftSample rate t ω) =
      halfLineRightEdge rate ((t : ℝ) + s) ((t : ℝ) + s') x ω := by
  have hset : halfLineInfected rate s s' x (timeShiftSample rate t ω) =
      halfLineInfected rate ((t : ℝ) + s) ((t : ℝ) + s') x ω := by
    ext v
    simp only [mem_halfLineInfected_iff]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦
      hasOpenPath_timeShiftSample_iff hrate hω hno hs
  rw [halfLineRightEdge_def, halfLineRightEdge_def, hset]

end HalfLineEdge

/-! ### Left recovery-free barrier and two-sided exponential-tail domination -/

section LeftRecoveryBarrier

/-- Event that vertex `y` experiences a recovery mark in `(0, T]`. -/
def hasRecovIn (T : ℝ) (y : ℤ) (ω : ContactGraphicalSample ℤ) : Prop :=
  ∃ n : ℕ, streamArrival 1 n (ω (.inl y)) ∈ Set.Ioc 0 T

theorem hasRecovIn_iff (T : ℝ) (y : ℤ) (ω : ContactGraphicalSample ℤ) :
    hasRecovIn T y ω ↔ ∃ n : ℕ, streamArrival 1 n (ω (.inl y)) ∈ Set.Ioc 0 T := Iff.rfl

theorem measurableSet_hasRecovIn (T : ℝ) (y : ℤ) :
    MeasurableSet {ω | hasRecovIn T y ω} := by
  have heq : {ω | hasRecovIn T y ω} =
      ⋃ n : ℕ, (fun ω : ContactGraphicalSample ℤ ↦ streamArrival 1 n (ω (.inl y))) ⁻¹'
        Set.Ioc 0 T := by
    ext ω; simp [hasRecovIn_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    measurableSet_Ioc.preimage ((measurable_streamArrival 1 n).comp (measurable_pi_apply _))

/-- Distance to the nearest recovery-free site at or to the left of `x` on `(0, T]`. -/
def dryLeftRecovDist (T : ℝ) (x : ℤ) (ω : ContactGraphicalSample ℤ) : ℕ :=
  sInf {k : ℕ | ¬ hasRecovIn T (x - (k : ℤ)) ω}

theorem dryLeftRecovDist_eq_of_mem {T : ℝ} {x : ℤ} {ω : ContactGraphicalSample ℤ} {k : ℕ}
    (hprev : ∀ j < k, hasRecovIn T (x - (j : ℤ)) ω)
    (hcur : ¬ hasRecovIn T (x - (k : ℤ)) ω) :
    dryLeftRecovDist T x ω = k := by
  refine le_antisymm (Nat.sInf_le hcur) ?_
  by_contra hlt
  push Not at hlt
  exact (Nat.sInf_mem (s := {j : ℕ | ¬ hasRecovIn T (x - (j : ℤ)) ω}) ⟨k, hcur⟩)
    (hprev (dryLeftRecovDist T x ω) hlt)

theorem measurable_dryLeftRecovDist (T : ℝ) (x : ℤ) :
    Measurable (dryLeftRecovDist T x) := by
  refine measurable_to_countable' fun k ↦ ?_
  cases k with
  | zero =>
    have hset : dryLeftRecovDist T x ⁻¹' {0} =
        {ω | ¬ hasRecovIn T x ω} ∪ (⋂ j : ℕ, {ω | hasRecovIn T (x - (j : ℤ)) ω}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_iInter]
      constructor
      · intro h0
        by_cases hex : ∃ j : ℕ, ¬ hasRecovIn T (x - (j : ℤ)) ω
        · left
          have hmem := Nat.sInf_mem (s := {j : ℕ | ¬ hasRecovIn T (x - (j : ℤ)) ω}) hex
          rw [show sInf {j : ℕ | ¬ hasRecovIn T (x - (j : ℤ)) ω} = 0 from h0] at hmem
          simpa using hmem
        · right
          push Not at hex
          exact hex
      · rintro (h0 | hall)
        · exact dryLeftRecovDist_eq_of_mem (fun _ hj ↦ False.elim (Nat.not_lt_zero _ hj))
            (by simpa using h0)
        · have hemp : {j : ℕ | ¬ hasRecovIn T (x - (j : ℤ)) ω} = ∅ := by
            ext j; simp [hall j]
          change sInf {j : ℕ | ¬ hasRecovIn T (x - (j : ℤ)) ω} = 0
          rw [hemp, Nat.sInf_empty]
    rw [hset]
    exact (measurableSet_hasRecovIn T x).compl.union
      (MeasurableSet.iInter fun j ↦ measurableSet_hasRecovIn T (x - (j : ℤ)))
  | succ k =>
    have hset : dryLeftRecovDist T x ⁻¹' {k + 1} =
        (⋂ j ∈ Finset.range (k + 1), {ω | hasRecovIn T (x - (j : ℤ)) ω}) ∩
          {ω | ¬ hasRecovIn T (x - ((k + 1 : ℕ) : ℤ)) ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_ofPred_eq]
      constructor
      · intro hk
        have hex : ( {j : ℕ | ¬ hasRecovIn T (x - (j : ℤ)) ω} ).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have : dryLeftRecovDist T x ω = 0 := by
            change sInf {j : ℕ | ¬ hasRecovIn T (x - (j : ℤ)) ω} = 0
            rw [hemp, Nat.sInf_empty]
          omega
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · by_contra hno
          have hle : dryLeftRecovDist T x ω ≤ j := Nat.sInf_le hno
          omega
        · have hmem := Nat.sInf_mem hex
          rwa [show sInf {j : ℕ | ¬ hasRecovIn T (x - (j : ℤ)) ω} = k + 1 from hk] at hmem
      · rintro ⟨hprev, hcur⟩
        exact dryLeftRecovDist_eq_of_mem hprev hcur
    rw [hset]
    exact (MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet fun j _ ↦
        measurableSet_hasRecovIn T (x - (j : ℤ))).inter
      (measurableSet_hasRecovIn T (x - ((k + 1 : ℕ) : ℤ))).compl

theorem poissonStreamMeasure_noArrival_Ioc {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) :
    poissonStreamMeasure {w : ℕ → ℝ | ¬ ∃ n : ℕ, streamArrival rate n w ∈ Set.Ioc 0 T} =
      ENNReal.ofReal (Real.exp (-rate * T)) := by
  have hae : {w : ℕ → ℝ | ¬ ∃ n : ℕ, streamArrival rate n w ∈ Set.Ioc 0 T} =ᵐ[poissonStreamMeasure]
      {w : ℕ → ℝ | rate * T < max (w 0) 0} := by
    filter_upwards [ae_pos_poissonStreamMeasure] with w hw
    have hpos : ∀ n : ℕ, 0 < streamArrival rate n w := fun n ↦ by
      rw [streamArrival_def, ite_eq_left hrate]
      have h0 : 0 < streamPartialSum 1 w := by
        rw [streamPartialSum_succ, streamPartialSum_zero, zero_add, max_eq_left (hw 0).le]
        exact hw 0
      exact div_pos (h0.trans_le (monotone_streamPartialSum w (Nat.succ_le_succ (Nat.zero_le n))))
        hrate
    have h0_eq : streamArrival rate 0 w = max (w 0) 0 / rate := by
      rw [streamArrival_def, ite_eq_left hrate, streamPartialSum_succ, streamPartialSum_zero,
        zero_add]
    constructor
    · intro hno
      have hnot : ¬ streamArrival rate 0 w ≤ T := fun hle ↦ hno ⟨0, hpos 0, hle⟩
      have hlt : T < max (w 0) 0 / rate := by rwa [← h0_eq, ← not_le]
      have := (lt_div_iff₀ hrate).mp hlt
      linarith
    · rintro hgt ⟨n, _, hle⟩
      have h0_le : streamArrival rate 0 w ≤ streamArrival rate n w :=
        monotone_streamArrival rate w (Nat.zero_le n)
      have hlt : T < max (w 0) 0 / rate := (lt_div_iff₀ hrate).mpr (by linarith)
      linarith [h0_eq ▸ h0_le]
  rw [measure_congr hae]
  have hreal := poissonStreamMeasure_real_noMark hrate hT
  rw [measureReal_def] at hreal
  rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem poissonStreamMeasure_hasRecovIn_compl {T : ℝ} (hT : 0 ≤ T) :
    poissonStreamMeasure {w : ℕ → ℝ | ¬ ∃ n : ℕ, streamArrival 1 n w ∈ Set.Ioc 0 T} =
      ENNReal.ofReal (Real.exp (-T)) := by
  simpa only [neg_one_mul] using poissonStreamMeasure_noArrival_Ioc one_pos hT

private theorem poissonStreamMeasure_hasRecovIn {T : ℝ} (hT : 0 ≤ T) :
    poissonStreamMeasure {w : ℕ → ℝ | ∃ n : ℕ, streamArrival 1 n w ∈ Set.Ioc 0 T} =
      ENNReal.ofReal (1 - Real.exp (-T)) := by
  have hm : MeasurableSet {w : ℕ → ℝ | ∃ n : ℕ, streamArrival 1 n w ∈ Set.Ioc 0 T} := by
    have heq : {w : ℕ → ℝ | ∃ n : ℕ, streamArrival 1 n w ∈ Set.Ioc 0 T} =
        ⋃ n : ℕ, (streamArrival 1 n) ⁻¹' Set.Ioc 0 T := by
      ext w; simp
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_Ioc.preimage (measurable_streamArrival 1 n)
  have hcompl := prob_compl_eq_one_sub (μ := poissonStreamMeasure) hm
  have hc : {w : ℕ → ℝ | ∃ n : ℕ, streamArrival 1 n w ∈ Set.Ioc 0 T}ᶜ =
      {w : ℕ → ℝ | ¬ ∃ n : ℕ, streamArrival 1 n w ∈ Set.Ioc 0 T} := rfl
  rw [hc, poissonStreamMeasure_hasRecovIn_compl hT] at hcompl
  have hsub := congrArg (1 - ·) hcompl
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at hsub
  rw [← hsub, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]

theorem ae_exists_not_hasRecovIn {T : ℝ} (hT : 0 ≤ T) (x : ℤ) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ, ∃ k : ℕ, ¬ hasRecovIn T (x - (k : ℤ)) ω := by
  rw [ae_iff]
  have hsub : {ω | ¬ ∃ k : ℕ, ¬ hasRecovIn T (x - (k : ℤ)) ω} =
      ⋂ k : ℕ, {ω | hasRecovIn T (x - (k : ℤ)) ω} := by
    ext ω; simp
  rw [hsub]
  have hbound : ∀ m : ℕ, (contactGraphicalMeasure ℤ)
      (⋂ k : ℕ, {ω | hasRecovIn T (x - (k : ℤ)) ω}) ≤
      ENNReal.ofReal ((1 - Real.exp (-T)) ^ m) := fun m ↦ by
    let idx : ℕ → ContactStreamIndex ℤ := fun j ↦ Sum.inl (x - (j : ℤ))
    have hinj : Function.Injective idx := fun i j hij ↦ by
      have := Sum.inl.inj hij
      omega
    let S : Finset (ContactStreamIndex ℤ) := (Finset.range m).image idx
    let A : Set (ℕ → ℝ) := {w | ∃ n : ℕ, streamArrival 1 n w ∈ Set.Ioc 0 T}
    have hA : MeasurableSet A := by
      have heq : A = ⋃ n : ℕ, (streamArrival 1 n) ⁻¹' Set.Ioc 0 T := by ext w; simp [A]
      rw [heq]
      exact MeasurableSet.iUnion fun n ↦ measurableSet_Ioc.preimage (measurable_streamArrival 1 n)
    have hle : (⋂ k : ℕ, {ω | hasRecovIn T (x - (k : ℤ)) ω}) ⊆
        (S : Set (ContactStreamIndex ℤ)).pi (fun _ ↦ A) := fun ω hω i hi ↦ by
      simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_range] at hi
      rcases hi with ⟨j, _, rfl⟩
      exact (Set.mem_iInter.mp hω j)
    refine (measure_mono hle).trans ?_
    rw [contactGraphicalMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ hA),
      Finset.prod_const, Finset.card_image_of_injective _ hinj, Finset.card_range,
      poissonStreamMeasure_hasRecovIn hT, ENNReal.ofReal_pow (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (by linarith)))]
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-T)) ^ m)) atTop (𝓝 0) := by
    have hlt : 1 - Real.exp (-T) < 1 := by linarith [Real.exp_pos (-T)]
    have hnn : 0 ≤ 1 - Real.exp (-T) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    change Tendsto (ENNReal.ofReal ∘ fun m : ℕ ↦ (1 - Real.exp (-T)) ^ m) atTop (𝓝 0)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt)
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hbound)) bot_le

theorem measure_dryLeftRecovDist_eq {T : ℝ} (hT : 0 ≤ T) (x : ℤ) (k : ℕ) :
    (contactGraphicalMeasure ℤ) {ω | dryLeftRecovDist T x ω = k} =
      ENNReal.ofReal (Real.exp (-T) * (1 - Real.exp (-T)) ^ k) := by
  let A : Set (ℕ → ℝ) := {w | ∃ n : ℕ, streamArrival 1 n w ∈ Set.Ioc 0 T}
  have hA : MeasurableSet A := by
    have heq : A = ⋃ n : ℕ, (streamArrival 1 n) ⁻¹' Set.Ioc 0 T := by ext w; simp [A]
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_Ioc.preimage (measurable_streamArrival 1 n)
  let idx : ℕ → ContactStreamIndex ℤ := fun j ↦ Sum.inl (x - (j : ℤ))
  have hinj : Function.Injective idx := fun i j hij ↦ by
    have := Sum.inl.inj hij
    omega
  let S : Finset (ContactStreamIndex ℤ) := (Finset.range (k + 1)).image idx
  let B : ContactStreamIndex ℤ → Set (ℕ → ℝ) := fun i ↦ if i = idx k then Aᶜ else A
  have hB : ∀ i ∈ S, MeasurableSet (B i) := fun i _ ↦ by
    dsimp [B]; split_ifs <;> [exact hA.compl; exact hA]
  have hae : {ω | dryLeftRecovDist T x ω = k} =ᵐ[contactGraphicalMeasure ℤ]
      (S : Set (ContactStreamIndex ℤ)).pi B := by
    filter_upwards [ae_exists_not_hasRecovIn hT x] with ω hex
    simp only [Set.mem_pi, Finset.mem_coe, S, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hk i hi
      rcases hi with ⟨j, hj, rfl⟩
      dsimp only [B]
      split_ifs with hjk
      · have hjk' : j = k := hinj hjk
        subst hjk'
        have hmem := Nat.sInf_mem (s := {m : ℕ | ¬ hasRecovIn T (x - (m : ℤ)) ω}) hex
        rwa [show sInf {m : ℕ | ¬ hasRecovIn T (x - (m : ℤ)) ω} = j from hk] at hmem
      · have hne : j ≠ k := fun h ↦ hjk (congrArg idx h)
        have hlt : j < k := by omega
        by_contra hno
        have hle : dryLeftRecovDist T x ω ≤ j := Nat.sInf_le hno
        omega
    · intro hpi
      refine dryLeftRecovDist_eq_of_mem (fun j hj ↦ ?_) ?_
      · have h := hpi (idx j) ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        have hne : idx j ≠ idx k := fun heq ↦ hj.ne (hinj heq)
        rw [hasRecovIn_iff]
        simpa [B, hne, A, idx] using h
      · have h := hpi (idx k) ⟨k, Nat.lt_succ_self k, rfl⟩
        rw [hasRecovIn_iff]
        simpa [B, A, idx] using h
  rw [measure_congr hae, contactGraphicalMeasure_def, Measure.infinitePi_pi _ hB,
    Finset.prod_image (fun _ _ _ _ h ↦ hinj h), Finset.prod_range_succ]
  have hprev : ∏ j ∈ Finset.range k, poissonStreamMeasure (B (idx j)) =
      (ENNReal.ofReal (1 - Real.exp (-T))) ^ k := by
    calc ∏ j ∈ Finset.range k, poissonStreamMeasure (B (idx j))
        = ∏ _j ∈ Finset.range k, poissonStreamMeasure A := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : idx j ≠ idx k := fun h ↦ (Finset.mem_range.mp hj).ne (hinj h)
          simp [B, hne]
      _ = (ENNReal.ofReal (1 - Real.exp (-T))) ^ k := by
          rw [Finset.prod_const, Finset.card_range, poissonStreamMeasure_hasRecovIn hT]
  rw [hprev]
  have hlast : poissonStreamMeasure (B (idx k)) = ENNReal.ofReal (Real.exp (-T)) := by
    simp only [B, ↓reduceIte]
    exact poissonStreamMeasure_hasRecovIn_compl hT
  rw [hlast, mul_comm,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem lintegral_exp_mul_dryLeftRecovDist_le {T : ℝ} (hT : 0 ≤ T) (x : ℤ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (barrierExpRate 1 T * (dryLeftRecovDist T x ω : ℝ)))
      ∂(contactGraphicalMeasure ℤ) ≤ 2 := by
  let θ := barrierExpRate 1 T
  let p := Real.exp (-T)
  let q := 1 - p
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hpart : ∀ ω : ContactGraphicalSample ℤ,
      ENNReal.ofReal (Real.exp (θ * (dryLeftRecovDist T x ω : ℝ))) =
        ∑' k : ℕ, (dryLeftRecovDist T x ⁻¹' {k}).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (θ * (k : ℝ)))) ω := fun ω ↦ by
    rw [tsum_eq_single (dryLeftRecovDist T x ω)]
    · rw [Set.indicator_of_mem rfl]
    · intro k hk
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hk) _
  rw [lintegral_congr hpart, lintegral_tsum fun k ↦ (measurable_const.indicator
    (measurable_dryLeftRecovDist T x (measurableSet_singleton k))).aemeasurable]
  have hterm : ∀ k : ℕ,
      ∫⁻ ω, (dryLeftRecovDist T x ⁻¹' {k}).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (θ * (k : ℝ)))) ω ∂(contactGraphicalMeasure ℤ) =
        ENNReal.ofReal p * (ENNReal.ofReal (Real.exp θ * q)) ^ k := fun k ↦ by
    rw [lintegral_indicator_const (measurable_dryLeftRecovDist T x (measurableSet_singleton k)),
      show dryLeftRecovDist T x ⁻¹' {k} = {ω' | dryLeftRecovDist T x ω' = k} from rfl,
      measure_dryLeftRecovDist_eq hT x k,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_pow (mul_nonneg (Real.exp_nonneg _) hq0),
      ← ENNReal.ofReal_mul hp0.le]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) θ]
    simp only [p, q]
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hexpθ : Real.exp θ = 1 + p / 2 := by
    have hθ : θ = Real.log (1 + p / 2) := by
      change Real.log (1 + Real.exp (-1 * T) / 2) = Real.log (1 + Real.exp (-T) / 2)
      rw [neg_one_mul]
    rw [hθ, Real.exp_log (by linarith)]
  have hr_le : Real.exp θ * q ≤ 1 - p / 2 := by
    rw [hexpθ]; dsimp [q]; nlinarith
  have hsub_le : ENNReal.ofReal (p / 2) ≤ 1 - ENNReal.ofReal (Real.exp θ * q) := by
    have h1 : 1 - ENNReal.ofReal (1 - p / 2) = ENNReal.ofReal (p / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1; ring
    rw [← h1]
    exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hr_le) 1
  have hinv_le : (1 - ENNReal.ofReal (Real.exp θ * q))⁻¹ ≤ (ENNReal.ofReal (p / 2))⁻¹ :=
    ENNReal.inv_le_inv.mpr hsub_le
  calc ENNReal.ofReal p * (1 - ENNReal.ofReal (Real.exp θ * q))⁻¹
      ≤ ENNReal.ofReal p * (ENNReal.ofReal (p / 2))⁻¹ := by gcongr
    _ = ENNReal.ofReal (p / (p / 2)) := by
        rw [div_eq_mul_inv p (p / 2), ENNReal.ofReal_mul hp0.le,
          ENNReal.ofReal_inv_of_pos (half_pos hp0)]
    _ = 2 := by
        have h2 : p / (p / 2) = 2 := by field_simp [hp0.ne']
        rw [h2, ENNReal.ofReal_ofNat]

theorem ae_halfLineRightEdge_bounds {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) (x : ℤ) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ,
      (halfLineInfected rate 0 T x ω).Nonempty ∧
      BddAbove (halfLineInfected rate 0 T x ω) ∧
      x - (dryLeftRecovDist T x ω : ℤ) ≤ halfLineRightEdge rate 0 T x ω ∧
      halfLineRightEdge rate 0 T x ω ≤ x + (dryRightDistIn rate 0 T x ω : ℤ) := by
  filter_upwards [ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate le_rfl,
    ae_exists_not_hasRecovIn hT x,
    ae_hasOpenPath_le_add_dryRightDistIn hrate hT x] with ω hno0 hexL hright
  have hmemL : x - (dryLeftRecovDist T x ω : ℤ) ∈ halfLineInfected rate 0 T x ω := by
    refine ⟨x - (dryLeftRecovDist T x ω : ℤ), by omega, .residence hT ?_⟩
    rw [HarrisEnv.isRecoveryFree_iff]
    intro τ hτ hrec
    rw [mem_recoveries_canonicalHarrisEnv_iff] at hrec
    rcases hrec with ⟨n, hn⟩
    rcases hτ.1.eq_or_lt with rfl | hpos
    · exact hno0.1 _ ⟨n, hn⟩
    · have hcur : ¬ hasRecovIn T (x - (dryLeftRecovDist T x ω : ℤ)) ω :=
        Nat.sInf_mem (s := {k : ℕ | ¬ hasRecovIn T (x - (k : ℤ)) ω}) hexL
      rw [recoveryArrival_def] at hn
      exact hcur ⟨n, hn.symm ▸ hpos, hn.symm ▸ hτ.2⟩
  have hne : (halfLineInfected rate 0 T x ω).Nonempty := ⟨_, hmemL⟩
  have hbdd : BddAbove (halfLineInfected rate 0 T x ω) :=
    ⟨x + (dryRightDistIn rate 0 T x ω : ℤ), fun v ⟨u, hu, hp⟩ ↦
      hright T ⟨hT, le_rfl⟩ u hu v hp⟩
  refine ⟨hne, hbdd, ?_, ?_⟩
  · rw [halfLineRightEdge_of_nonempty_bddAbove hne hbdd]
    exact le_csSup hbdd hmemL
  · rw [halfLineRightEdge_of_nonempty_bddAbove hne hbdd]
    exact csSup_le hne fun v ⟨u, hu, hp⟩ ↦ hright T ⟨hT, le_rfl⟩ u hu v hp

theorem integrable_natCast_of_lintegral_exp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {D : α → ℕ} (hD : Measurable D) {θ : ℝ} (hθ : 0 < θ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmgf : ∫⁻ a, ENNReal.ofReal (Real.exp (θ * (D a : ℝ))) ∂μ ≤ C) :
    Integrable (fun a ↦ (D a : ℝ)) μ := by
  have hm : Measurable (fun a ↦ (D a : ℝ)) := (measurable_of_countable _).comp hD
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ a, ‖(D a : ℝ)‖ₑ ≤
      ENNReal.ofReal (1 / θ) * ENNReal.ofReal (Real.exp (θ * (D a : ℝ))) := fun a ↦ by
    rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : θ * (D a : ℝ) + 1 ≤ Real.exp (θ * (D a : ℝ)) := Real.add_one_le_exp _
    rw [one_div_mul_eq_div, le_div_iff₀ hθ]
    linarith
  calc ∫⁻ a, ‖(D a : ℝ)‖ₑ ∂μ
      ≤ ∫⁻ a, ENNReal.ofReal (1 / θ) * ENNReal.ofReal (Real.exp (θ * (D a : ℝ))) ∂μ :=
        lintegral_mono hle
    _ = ENNReal.ofReal (1 / θ) * ∫⁻ a, ENNReal.ofReal (Real.exp (θ * (D a : ℝ))) ∂μ :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul hm)))
    _ ≤ ENNReal.ofReal (1 / θ) * C := by gcongr
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hC)

theorem integrable_halfLineRightEdge {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) (x : ℤ) :
    Integrable (fun ω ↦ (halfLineRightEdge rate 0 T x ω : ℝ)) (contactGraphicalMeasure ℤ) := by
  have hL : Integrable (fun ω ↦ (dryLeftRecovDist T x ω : ℝ)) (contactGraphicalMeasure ℤ) :=
    integrable_natCast_of_lintegral_exp_le (measurable_dryLeftRecovDist T x)
      (barrierExpRate_pos 1 T) ENNReal.ofNat_ne_top (lintegral_exp_mul_dryLeftRecovDist_le hT x)
  have hR : Integrable (fun ω ↦ (dryRightDistIn rate 0 T x ω : ℝ)) (contactGraphicalMeasure ℤ) :=
    integrable_natCast_of_lintegral_exp_le (measurable_dryRightDistIn rate 0 T x)
      (barrierExpRate_pos rate T) ENNReal.ofNat_ne_top
      (lintegral_exp_mul_dryRightDistIn_le hrate hT x)
  have hbound : Integrable (fun ω ↦
      |(x : ℝ)| + (dryLeftRecovDist T x ω : ℝ) + (dryRightDistIn rate 0 T x ω : ℝ))
      (contactGraphicalMeasure ℤ) := ((integrable_const _).add hL).add hR
  refine hbound.mono' (((measurable_of_countable _).comp
    (measurable_halfLineRightEdge rate 0 T x)).aestronglyMeasurable) ?_
  filter_upwards [ae_halfLineRightEdge_bounds hrate hT x] with ω ⟨_, _, hlo, hhi⟩
  rw [Real.norm_eq_abs, abs_le]
  have hloR : (x : ℝ) - (dryLeftRecovDist T x ω : ℝ) ≤ (halfLineRightEdge rate 0 T x ω : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (halfLineRightEdge rate 0 T x ω : ℝ) ≤ (x : ℝ) + (dryRightDistIn rate 0 T x ω : ℝ) :=
    by exact_mod_cast hhi
  have hDL : (0 : ℝ) ≤ (dryLeftRecovDist T x ω : ℝ) := Nat.cast_nonneg _
  have hDR : (0 : ℝ) ≤ (dryRightDistIn rate 0 T x ω : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [neg_abs_le (x : ℝ), le_abs_self (x : ℝ)]

theorem memLp_one_halfLineRightEdge {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) (x : ℤ) :
    MemLp (fun ω ↦ (halfLineRightEdge rate 0 T x ω : ℝ)) 1 (contactGraphicalMeasure ℤ) :=
  (memLp_one_iff_integrable).mpr (integrable_halfLineRightEdge hrate hT x)

private theorem integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (hf.map_eq ▸ hg)]

private theorem integrable_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

theorem integral_halfLineRightEdge_add {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) (x : ℤ) :
    ∫ ω, (halfLineRightEdge rate 0 T x ω : ℝ) ∂(contactGraphicalMeasure ℤ) =
      (∫ ω, (halfLineRightEdge rate 0 T 0 ω : ℝ) ∂(contactGraphicalMeasure ℤ)) + (x : ℝ) := by
  have heq : (fun ω ↦ (halfLineRightEdge rate 0 T x ω : ℝ)) =
      fun ω ↦ (halfLineRightEdge rate 0 T 0 (comapGraphicalSample (· + x) ω) : ℝ) + (x : ℝ) := by
    funext ω
    have h := halfLineRightEdge_add rate 0 T 0 x ω
    rw [zero_add] at h
    exact_mod_cast h
  have hint0 := integrable_halfLineRightEdge hrate hT 0
  have hint_shift : Integrable
      (fun ω ↦ (halfLineRightEdge rate 0 T 0 (comapGraphicalSample (· + x) ω) : ℝ))
      (contactGraphicalMeasure ℤ) :=
    (measurePreserving_comap_add x).integrable_comp_of_integrable hint0
  rw [heq, integral_add hint_shift (integrable_const _),
    integral_comp_measurePreserving (measurePreserving_comap_add x) hint0.aestronglyMeasurable]
  simp

end LeftRecoveryBarrier

/-! ### Edge-shift operator, subadditivity, and nonnegative speed -/

section EdgeShiftSubadditivity

/-- Space-time shift moving the origin to `(s, halfLineRightEdge rate 0 s 0 ω)`. -/
def edgeShiftSample (rate : ℝ) (s : ℝ≥0) (ω : ContactGraphicalSample ℤ) :
    ContactGraphicalSample ℤ :=
  comapGraphicalSample (· + halfLineRightEdge rate 0 (s : ℝ) 0 ω) (timeShiftSample rate s ω)

private theorem measurable_comap_add_comp {α : Type*} [MeasurableSpace α]
    {f : α → ℤ} {g : α → ContactGraphicalSample ℤ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ comapGraphicalSample (· + f a) (g a) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  intro A hA
  have hpre : (fun a ↦ comapGraphicalSample (· + f a) (g a) i) ⁻¹' A =
      ⋃ z : ℤ, (f ⁻¹' {z}) ∩ (g ⁻¹' ((fun ω ↦ comapGraphicalSample (· + z) ω i) ⁻¹' A)) := by
    ext a
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun z ↦
    (hf (measurableSet_singleton z)).inter
      (hg (((measurable_pi_apply i).comp (measurable_comapGraphicalSample (· + z))) hA))

theorem measurable_edgeShiftSample (rate : ℝ) (s : ℝ≥0) :
    Measurable (edgeShiftSample rate s) :=
  measurable_comap_add_comp (measurable_halfLineRightEdge rate 0 (s : ℝ) 0)
    (measurable_timeShiftSample rate s)

theorem measure_inter_truncateSample_edgeShiftSample {rate : ℝ} (hrate : 0 < rate) (s : ℝ≥0)
    {A B : Set (ContactGraphicalSample ℤ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (contactGraphicalMeasure ℤ)
        (truncateSample rate s ⁻¹' A ∩ edgeShiftSample rate s ⁻¹' B) =
      (contactGraphicalMeasure ℤ) (truncateSample rate s ⁻¹' A) *
        (contactGraphicalMeasure ℤ) B := by
  let P := contactGraphicalMeasure ℤ
  let X := truncateSample (V := ℤ) rate s
  let Z := timeShiftSample (V := ℤ) rate s
  have hX : Measurable X := measurable_truncateSample rate s
  have hZ : Measurable Z := measurable_timeShiftSample rate s
  let Ψ : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → ContactGraphicalSample ℤ :=
    fun p ↦ comapGraphicalSample (· + halfLineRightEdge rate 0 (s : ℝ) 0 p.1) p.2
  have hΨ : Measurable Ψ :=
    measurable_comap_add_comp ((measurable_halfLineRightEdge rate 0 (s : ℝ) 0).comp measurable_fst)
      measurable_snd
  have hae : (truncateSample rate s ⁻¹' A ∩ edgeShiftSample rate s ⁻¹' B) =ᵐ[P]
      (fun ω ↦ (X ω, Z ω)) ⁻¹' {p | p.1 ∈ A ∧ Ψ p ∈ B} := by
    filter_upwards [ae_mem_goodGraphicalSet (V := ℤ)] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Ψ, X, Z, edgeShiftSample]
    rw [halfLineRightEdge_truncateSample_eq hrate hω le_rfl 0]
  have hAB : MeasurableSet {p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ |
      p.1 ∈ A ∧ Ψ p ∈ B} := (hA.preimage measurable_fst).inter (hB.preimage hΨ)
  rw [measure_congr hae, ← Measure.map_apply (hX.prodMk hZ) hAB,
    (indepFun_truncateSample_timeShiftSample rate s).map_prod_eq_prod_map_map
      hX.aemeasurable hZ.aemeasurable,
    (measurePreserving_timeShiftSample rate s).map_eq,
    Measure.prod_apply hAB]
  have hsec : ∀ u : ContactGraphicalSample ℤ,
      P (Prod.mk u ⁻¹' {p | p.1 ∈ A ∧ Ψ p ∈ B}) = A.indicator (fun _ ↦ P B) u := fun u ↦ by
    by_cases hu : u ∈ A
    · rw [Set.indicator_of_mem hu]
      have hpre : Prod.mk u ⁻¹' {p | p.1 ∈ A ∧ Ψ p ∈ B} =
          comapGraphicalSample (· + halfLineRightEdge rate 0 (s : ℝ) 0 u) ⁻¹' B := by
        ext v; simp [Ψ, hu]
      rw [hpre, (measurePreserving_comap_add _).measure_preimage hB.nullMeasurableSet]
    · rw [Set.indicator_of_notMem hu]
      have hpre : Prod.mk u ⁻¹' {p | p.1 ∈ A ∧ Ψ p ∈ B} = ∅ := by
        ext v; simp [hu]
      rw [hpre, measure_empty]
  rw [lintegral_congr hsec, lintegral_indicator_const hA, Measure.map_apply hX hA, mul_comm]

theorem measurePreserving_edgeShiftSample {rate : ℝ} (hrate : 0 < rate) (s : ℝ≥0) :
    MeasurePreserving (edgeShiftSample rate s)
      (contactGraphicalMeasure ℤ) (contactGraphicalMeasure ℤ) where
  measurable := measurable_edgeShiftSample rate s
  map_eq := by
    ext B hB
    rw [Measure.map_apply (measurable_edgeShiftSample rate s) hB]
    have h := measure_inter_truncateSample_edgeShiftSample hrate s MeasurableSet.univ hB
    rw [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul] at h
    exact h

theorem indepFun_truncateSample_edgeShiftSample {rate : ℝ} (hrate : 0 < rate) (s : ℝ≥0) :
    IndepFun (truncateSample (V := ℤ) rate s) (edgeShiftSample rate s)
      (contactGraphicalMeasure ℤ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  rw [measure_inter_truncateSample_edgeShiftSample hrate s hA hB,
    (measurePreserving_edgeShiftSample hrate s).measure_preimage hB.nullMeasurableSet]

theorem ae_halfLineRightEdge_add_le {rate : ℝ} (hrate : 0 < rate) (s : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ,
      halfLineRightEdge rate 0 ((s : ℝ) + t) 0 ω ≤
        halfLineRightEdge rate 0 (s : ℝ) 0 ω +
          halfLineRightEdge rate 0 t 0 (edgeShiftSample rate s ω) := by
  have hmp := measurePreserving_edgeShiftSample hrate s
  filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
    ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate s.coe_nonneg,
    ae_halfLineRightEdge_bounds hrate s.coe_nonneg 0,
    ae_halfLineRightEdge_bounds hrate (add_nonneg s.coe_nonneg ht) 0,
    hmp.quasiMeasurePreserving.ae (ae_halfLineRightEdge_bounds hrate ht 0)]
      with ω hω hno hs hst hsh
  rw [halfLineRightEdge_of_nonempty_bddAbove hst.1 hst.2.1]
  refine csSup_le hst.1 ?_
  rintro v ⟨u, hu, hp⟩
  obtain ⟨w, hsw, hwt⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid s.coe_nonneg
    (by linarith : (s : ℝ) ≤ (s : ℝ) + t)).mp hp
  have hw_le : w ≤ halfLineRightEdge rate 0 (s : ℝ) 0 ω :=
    (mem_halfLineInfected_halfLineRightEdge hs.1 hs.2.1).2 w ⟨u, hu, hsw⟩
  let x := halfLineRightEdge rate 0 (s : ℝ) 0 ω
  have hsh_path : (canonicalHarrisEnv rate (edgeShiftSample rate s ω)).HasOpenPath
      intLineGraph rate 0 (w - x) t (v - x) := by
    rw [edgeShiftSample, hasOpenPath_comap_add_iff, sub_add_cancel, sub_add_cancel,
      hasOpenPath_timeShiftSample_iff hrate hω hno le_rfl, add_zero]
    exact hwt
  have hv_mem : v - x ∈ halfLineInfected rate 0 t 0 (edgeShiftSample rate s ω) :=
    ⟨w - x, by omega, hsh_path⟩
  have hv_le := (mem_halfLineInfected_halfLineRightEdge hsh.1 hsh.2.1).2 (v - x) hv_mem
  omega

theorem ae_halfLineRightEdge_mul_add_le {rate : ℝ} (hrate : 0 < rate) (m : ℕ) :
    ∀ (q r : ℕ), ∀ᵐ ω ∂contactGraphicalMeasure ℤ,
      halfLineRightEdge rate 0 ((q * m + r : ℕ) : ℝ) 0 ω ≤
        (∑ j ∈ Finset.range q,
          halfLineRightEdge rate 0 (m : ℝ) 0 ((edgeShiftSample rate (m : ℝ≥0))^[j] ω)) +
        halfLineRightEdge rate 0 (r : ℝ) 0 ((edgeShiftSample rate (m : ℝ≥0))^[q] ω) := by
  intro q r
  let Φ := edgeShiftSample rate (m : ℝ≥0)
  have hmp : MeasurePreserving Φ (contactGraphicalMeasure ℤ) (contactGraphicalMeasure ℤ) :=
    measurePreserving_edgeShiftSample hrate (m : ℝ≥0)
  induction q with
  | zero =>
    filter_upwards with ω
    simp
  | succ q ih =>
    have hstep := ae_halfLineRightEdge_add_le hrate (m : ℝ≥0)
      (t := ((q * m + r : ℕ) : ℝ)) (Nat.cast_nonneg _)
    have hih_pull := hmp.quasiMeasurePreserving.ae ih
    filter_upwards [hstep, hih_pull] with ω h1 h2
    have htime : (((q + 1) * m + r : ℕ) : ℝ) = ((m : ℝ≥0) : ℝ) + ((q * m + r : ℕ) : ℝ) := by
      push_cast; ring
    rw [htime]
    have hsum : (∑ j ∈ Finset.range (q + 1), halfLineRightEdge rate 0 (m : ℝ) 0 (Φ^[j] ω)) =
        halfLineRightEdge rate 0 (m : ℝ) 0 ω +
          ∑ j ∈ Finset.range q, halfLineRightEdge rate 0 (m : ℝ) 0 (Φ^[j] (Φ ω)) := by
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
      ring
    have hiter : Φ^[q + 1] ω = Φ^[q] (Φ ω) := Function.iterate_succ_apply Φ q ω
    change halfLineRightEdge rate 0 (((m : ℝ≥0) : ℝ) + ((q * m + r : ℕ) : ℝ)) 0 ω ≤
      (∑ j ∈ Finset.range (q + 1), halfLineRightEdge rate 0 (m : ℝ) 0 (Φ^[j] ω)) +
        halfLineRightEdge rate 0 (r : ℝ) 0 (Φ^[q + 1] ω)
    rw [NNReal.coe_natCast] at h1 ⊢
    rw [hsum, hiter]
    linarith

private theorem indepFun_comp_measurePreserving {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {T : α → α} {f : α → β} {g : α → γ}
    (hT : MeasurePreserving T μ μ) (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g μ) :
    IndepFun (f ∘ T) (g ∘ T) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have h1 : (f ∘ T) ⁻¹' s ∩ (g ∘ T) ⁻¹' t = T ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := rfl
  have h2 : (f ∘ T) ⁻¹' s = T ⁻¹' (f ⁻¹' s) := rfl
  have h3 : (g ∘ T) ⁻¹' t = T ⁻¹' (g ⁻¹' t) := rfl
  rw [h1, h2, h3,
    hT.measure_preimage ((hs.preimage hf).inter (ht.preimage hg)).nullMeasurableSet,
    hT.measure_preimage (hs.preimage hf).nullMeasurableSet,
    hT.measure_preimage (ht.preimage hg).nullMeasurableSet,
    h s t hs ht]

theorem pairwise_indepFun_edgeShift_steps {rate : ℝ} (hrate : 0 < rate) (m : ℕ) :
    Pairwise (Function.onFun (· ⟂ᵢ[contactGraphicalMeasure ℤ] ·)
      fun j ω ↦ (halfLineRightEdge rate 0 (m : ℝ) 0
        ((edgeShiftSample rate (m : ℝ≥0))^[j] ω) : ℝ)) := by
  let P := contactGraphicalMeasure ℤ
  let Φ := edgeShiftSample rate (m : ℝ≥0)
  let f : ContactGraphicalSample ℤ → ℝ := fun ω ↦ (halfLineRightEdge rate 0 (m : ℝ) 0 ω : ℝ)
  have hf : Measurable f :=
    (measurable_of_countable _).comp (measurable_halfLineRightEdge rate 0 (m : ℝ) 0)
  have hmp : MeasurePreserving Φ P P := measurePreserving_edgeShiftSample hrate (m : ℝ≥0)
  have hstep0 : ∀ d : ℕ, IndepFun f (f ∘ Φ^[d + 1]) P := fun d ↦ by
    have hind : IndepFun (f ∘ truncateSample rate (m : ℝ≥0)) ((f ∘ Φ^[d]) ∘ Φ) P :=
      (indepFun_truncateSample_edgeShiftSample hrate (m : ℝ≥0)).comp hf
        (hf.comp (hmp.measurable.iterate d))
    have hae : (f ∘ truncateSample rate (m : ℝ≥0)) =ᵐ[P] f := by
      filter_upwards [ae_mem_goodGraphicalSet (V := ℤ)] with ω hω
      simp only [Function.comp_apply, f]
      congr 1
      exact halfLineRightEdge_truncateSample_eq hrate hω le_rfl 0
    have hcomp_eq : ((f ∘ Φ^[d]) ∘ Φ) = (f ∘ Φ^[d + 1]) := by
      funext ω
      simp
    rw [hcomp_eq] at hind
    exact hind.congr hae Filter.EventuallyEq.rfl
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have h1 := indepFun_comp_measurePreserving (hmp.iterate i) hf
      (hf.comp (hmp.measurable.iterate (d + 1))) (hstep0 d)
    have heq : (f ∘ Φ^[d + 1]) ∘ Φ^[i] = f ∘ Φ^[i + (d + 1)] := by
      funext ω
      simp only [Function.comp_apply, ← Function.iterate_add_apply, add_comm]
    rw [heq] at h1
    exact h1
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = j + (d + 1) := ⟨i - j - 1, by omega⟩
    have h1 := indepFun_comp_measurePreserving (hmp.iterate j) hf
      (hf.comp (hmp.measurable.iterate (d + 1))) (hstep0 d)
    have heq : (f ∘ Φ^[d + 1]) ∘ Φ^[j] = f ∘ Φ^[j + (d + 1)] := by
      funext ω
      simp only [Function.comp_apply, ← Function.iterate_add_apply, add_comm]
    rw [heq] at h1
    exact h1.symm

theorem identDistrib_edgeShift_steps {rate : ℝ} (hrate : 0 < rate) (m j : ℕ) :
    IdentDistrib
      (fun ω ↦ (halfLineRightEdge rate 0 (m : ℝ) 0 ((edgeShiftSample rate (m : ℝ≥0))^[j] ω) : ℝ))
      (fun ω ↦ (halfLineRightEdge rate 0 (m : ℝ) 0 ω : ℝ))
      (contactGraphicalMeasure ℤ) (contactGraphicalMeasure ℤ) := by
  let f : ContactGraphicalSample ℤ → ℝ := fun ω ↦ (halfLineRightEdge rate 0 (m : ℝ) 0 ω : ℝ)
  have hf : Measurable f :=
    (measurable_of_countable _).comp (measurable_halfLineRightEdge rate 0 (m : ℝ) 0)
  have hmp := (measurePreserving_edgeShiftSample hrate (m : ℝ≥0)).iterate j
  exact ⟨(hf.comp hmp.measurable).aemeasurable, hf.aemeasurable, by
    change Measure.map (f ∘ _) _ = _
    rw [← Measure.map_map hf hmp.measurable, hmp.map_eq]⟩

theorem subadditive_integral_halfLineRightEdge {rate : ℝ} (hrate : 0 < rate) :
    Subadditive fun n : ℕ ↦
      ∫ ω, (halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) ∂(contactGraphicalMeasure ℤ) := by
  intro m n
  let P := contactGraphicalMeasure ℤ
  have hle := ae_halfLineRightEdge_add_le hrate (m : ℝ≥0) (t := (n : ℝ)) (Nat.cast_nonneg n)
  have hleR : (fun ω ↦ (halfLineRightEdge rate 0 ((m + n : ℕ) : ℝ) 0 ω : ℝ)) ≤ᵐ[P]
      fun ω ↦ (halfLineRightEdge rate 0 (m : ℝ) 0 ω : ℝ) +
        (halfLineRightEdge rate 0 (n : ℝ) 0 (edgeShiftSample rate (m : ℝ≥0) ω) : ℝ) := by
    filter_upwards [hle] with ω hω
    have hcast : ((m + n : ℕ) : ℝ) = ((m : ℝ≥0) : ℝ) + (n : ℝ) := by push_cast; rfl
    rw [hcast]
    exact_mod_cast hω
  have hi1 := integrable_halfLineRightEdge hrate (Nat.cast_nonneg (m + n)) 0
  have hi2 := integrable_halfLineRightEdge hrate (Nat.cast_nonneg m) 0
  have hi3 := (measurePreserving_edgeShiftSample hrate (m : ℝ≥0)).integrable_comp_of_integrable
    (integrable_halfLineRightEdge hrate (Nat.cast_nonneg n) 0)
  calc ∫ ω, (halfLineRightEdge rate 0 ((m + n : ℕ) : ℝ) 0 ω : ℝ) ∂P
      ≤ ∫ ω, ((halfLineRightEdge rate 0 (m : ℝ) 0 ω : ℝ) +
          (halfLineRightEdge rate 0 (n : ℝ) 0 (edgeShiftSample rate (m : ℝ≥0) ω) : ℝ)) ∂P :=
        integral_mono_ae hi1 (hi2.add hi3) hleR
    _ = (∫ ω, (halfLineRightEdge rate 0 (m : ℝ) 0 ω : ℝ) ∂P) +
          ∫ ω, (halfLineRightEdge rate 0 (n : ℝ) 0 (edgeShiftSample rate (m : ℝ≥0) ω) : ℝ) ∂P :=
        integral_add hi2 hi3
    _ = (∫ ω, (halfLineRightEdge rate 0 (m : ℝ) 0 ω : ℝ) ∂P) +
          ∫ ω, (halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) ∂P := by
        congr 1
        exact integral_comp_measurePreserving (measurePreserving_edgeShiftSample hrate (m : ℝ≥0))
          (integrable_halfLineRightEdge hrate (Nat.cast_nonneg n) 0).aestronglyMeasurable

theorem integral_halfLineRightEdge_nonneg_of_pos_theta {rate : ℝ} (hrate : 0 < rate)
    (hpos : 0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0}))
    (m : ℕ) :
    0 ≤ ∫ ω, (halfLineRightEdge rate 0 (m : ℝ) 0 ω : ℝ) ∂(contactGraphicalMeasure ℤ) := by
  let P := contactGraphicalMeasure ℤ
  rcases eq_or_ne m 0 with rfl | hm0
  · have h0 : (fun ω ↦ (halfLineRightEdge rate 0 (0 : ℝ) 0 ω : ℝ)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_halfLineRightEdge_zero_eq rate 0] with ω hω
      simp [hω]
    rw [Nat.cast_zero, integral_congr_ae h0, integral_zero]
  by_contra hlt
  push Not at hlt
  let Y : ℕ → ContactGraphicalSample ℤ → ℝ := fun j ω ↦
    (halfLineRightEdge rate 0 (m : ℝ) 0 ((edgeShiftSample rate (m : ℝ≥0))^[j] ω) : ℝ)
  have hslln := strong_law_ae_real Y (integrable_halfLineRightEdge hrate (Nat.cast_nonneg m) 0)
    (pairwise_indepFun_edgeShift_steps hrate m) (identDistrib_edgeShift_steps hrate m)
  have htele : ∀ᵐ ω ∂P, ∀ k : ℕ,
      (halfLineRightEdge rate 0 ((k * m : ℕ) : ℝ) 0 ω : ℝ) ≤
        ∑ j ∈ Finset.range k, Y j ω := by
    rw [ae_all_iff]
    intro k
    have hkm := ae_halfLineRightEdge_mul_add_le hrate m k 0
    have hzero := ((measurePreserving_edgeShiftSample hrate
        (m : ℝ≥0)).iterate k).quasiMeasurePreserving.ae (ae_halfLineRightEdge_zero_eq rate 0)
    filter_upwards [hkm, hzero] with ω h1 h2
    simp only [add_zero, Nat.cast_zero] at h1
    rw [h2, add_zero] at h1
    dsimp only [Y]
    exact_mod_cast h1
  have hev_neg : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      halfLineRightEdge rate 0 ((k * m : ℕ) : ℝ) 0 ω < 0 := by
    filter_upwards [hslln, htele] with ω hlim hle
    have hlt_ev : ∀ᶠ k : ℕ in atTop, (∑ j ∈ Finset.range k, Y j ω) / (k : ℝ) < 0 :=
      hlim.eventually (Iio_mem_nhds hlt)
    filter_upwards [hlt_ev, eventually_gt_atTop 0] with k hk hk0
    have hsum_neg : ∑ j ∈ Finset.range k, Y j ω < 0 := by
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
      rwa [div_lt_iff₀ hkR, zero_mul] at hk
    have hr_neg : (halfLineRightEdge rate 0 ((k * m : ℕ) : ℝ) 0 ω : ℝ) < 0 :=
      lt_of_le_of_lt (hle k) hsum_neg
    exact_mod_cast hr_neg
  have hev_neg_ref : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      halfLineRightEdge rate 0 ((k * m : ℕ) : ℝ) 0 (comapGraphicalSample Neg.neg ω) < 0 :=
    measurePreserving_comap_neg.quasiMeasurePreserving.ae hev_neg
  have hbdd_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
      BddAbove (halfLineInfected rate 0 ((k * m : ℕ) : ℝ) 0 ω) ∧
      (halfLineInfected rate 0 ((k * m : ℕ) : ℝ) 0 ω).Nonempty ∧
      BddAbove (halfLineInfected rate 0 ((k * m : ℕ) : ℝ) 0 (comapGraphicalSample Neg.neg ω)) ∧
      (halfLineInfected rate 0 ((k * m : ℕ) : ℝ) 0 (comapGraphicalSample Neg.neg ω)).Nonempty := by
    rw [ae_all_iff]
    intro k
    filter_upwards [ae_halfLineRightEdge_bounds hrate (Nat.cast_nonneg (k * m)) 0,
      measurePreserving_comap_neg.quasiMeasurePreserving.ae
        (ae_halfLineRightEdge_bounds hrate (Nat.cast_nonneg (k * m)) 0)] with ω h1 h2
    exact ⟨h1.2.1, h1.1, h2.2.1, h2.1⟩
  have hbad_ae : ∀ᵐ ω ∂P, ω ∉ globalSurvivalEvent intLineGraph rate {0} := by
    filter_upwards [hev_neg, hev_neg_ref, hbdd_all] with ω hR hL hB hsurv
    obtain ⟨k, hkR, hkL⟩ := (hR.and hL).exists
    have hne := mem_globalSurvivalEvent_iff.mp hsurv ((k * m : ℕ) : ℝ) (Nat.cast_nonneg _)
    rcases hne with ⟨v, hv⟩
    rw [HarrisEnv.mem_infectedSet] at hv
    rcases hv with ⟨u, hu, hp⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    have hv_le : v ≤ halfLineRightEdge rate 0 ((k * m : ℕ) : ℝ) 0 ω :=
      (mem_halfLineInfected_halfLineRightEdge (hB k).2.1 (hB k).1).2 v ⟨0, le_rfl, hp⟩
    have hnv_le : -v ≤ halfLineRightEdge rate 0 ((k * m : ℕ) : ℝ) 0
        (comapGraphicalSample Neg.neg ω) := by
      refine (mem_halfLineInfected_halfLineRightEdge (hB k).2.2.2 (hB k).2.2.1).2 (-v)
        ⟨0, le_rfl, ?_⟩
      rw [hasOpenPath_comap_neg_iff, neg_zero, neg_neg]
      exact hp
    omega
  have hzero : P (globalSurvivalEvent intLineGraph rate {0}) = 0 := by
    rw [ae_iff] at hbad_ae
    simp only [not_not] at hbad_ae
    exact hbad_ae
  have hreal0 : P.real (globalSurvivalEvent intLineGraph rate {0}) = 0 := by
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  exact hpos.ne' hreal0

end EdgeShiftSubadditivity

/-! ### Asymptotic edge speed and $L^1$ / in-probability convergence -/

section EdgeSpeedLimit

/-- Asymptotic half-line right-edge speed $\alpha(\lambda) = \inf_{n \ge 1} \mathbb{E}[r_n] / n$. -/
def edgeSpeed (rate : ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦
    (∫ ω, (halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) ∂(contactGraphicalMeasure ℤ)) / (n : ℝ)) ''
      Set.Ioi 0)

theorem edgeSpeed_def (rate : ℝ) :
    edgeSpeed rate =
      sInf ((fun n : ℕ ↦
        (∫ ω, (halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) ∂(contactGraphicalMeasure ℤ)) /
          (n : ℝ)) '' Set.Ioi 0) := rfl

theorem edgeSpeed_nonneg_of_pos_theta {rate : ℝ} (hrate : 0 < rate)
    (hpos : 0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0})) :
    0 ≤ edgeSpeed rate := by
  rw [edgeSpeed_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨n, hn, rfl⟩
  exact div_nonneg (integral_halfLineRightEdge_nonneg_of_pos_theta hrate hpos n)
    (Nat.cast_nonneg n)

theorem edgeSpeed_le_div_of_pos_theta {rate : ℝ} (hrate : 0 < rate)
    (hpos : 0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0}))
    {n : ℕ} (hn : 0 < n) :
    edgeSpeed rate ≤
      (∫ ω, (halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) ∂(contactGraphicalMeasure ℤ)) / (n : ℝ) := by
  rw [edgeSpeed_def]
  refine csInf_le ⟨0, ?_⟩ ⟨n, hn, rfl⟩
  rintro _ ⟨k, _, rfl⟩
  exact div_nonneg (integral_halfLineRightEdge_nonneg_of_pos_theta hrate hpos k)
    (Nat.cast_nonneg k)

theorem tendsto_integral_halfLineRightEdge_div {rate : ℝ} (hrate : 0 < rate)
    (hpos : 0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0})) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, (halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) ∂(contactGraphicalMeasure ℤ)) / (n : ℝ))
      atTop (𝓝 (edgeSpeed rate)) := by
  have hsub := subadditive_integral_halfLineRightEdge hrate
  have hbdd : BddBelow (Set.range fun n : ℕ ↦
      (∫ ω, (halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) ∂(contactGraphicalMeasure ℤ)) / (n : ℝ)) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (integral_halfLineRightEdge_nonneg_of_pos_theta hrate hpos n)
        (Nat.cast_nonneg n)⟩
  have hlim_eq : hsub.lim = edgeSpeed rate := by
    rw [Subadditive.lim, edgeSpeed_def]
    congr 2
  rw [← hlim_eq]
  exact hsub.tendsto_lim hbdd

theorem tendsto_integral_abs_halfLineRightEdge_div_sub {rate : ℝ} (hrate : 0 < rate)
    (hpos : 0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0})) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) / (n : ℝ) - edgeSpeed rate|
        ∂(contactGraphicalMeasure ℤ))
      atTop (𝓝 0) := by
  let P := contactGraphicalMeasure ℤ
  let α := edgeSpeed rate
  let a : ℕ → ℝ := fun n ↦ ∫ ω, (halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) ∂P
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := integral_halfLineRightEdge_nonneg_of_pos_theta hrate hpos
  have ha_lim : Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 α) :=
    tendsto_integral_halfLineRightEdge_div hrate hpos
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm1, hma⟩ : ∃ m : ℕ, 0 < m ∧ a m / (m : ℝ) < α + ε / 6 := by
    have hev := (ha_lim.eventually (gt_mem_nhds (by linarith : α < α + ε / 6))).and
      (eventually_gt_atTop 0)
    obtain ⟨m, hm1, hm2⟩ := hev.exists
    exact ⟨m, hm2, hm1⟩
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hα_le : α ≤ a m / (m : ℝ) := edgeSpeed_le_div_of_pos_theta hrate hpos hm1
  let Φ := edgeShiftSample rate (m : ℝ≥0)
  have hmp : MeasurePreserving Φ P P := measurePreserving_edgeShiftSample hrate (m : ℝ≥0)
  let Y : ℕ → ContactGraphicalSample ℤ → ℝ := fun j ω ↦
    (halfLineRightEdge rate 0 (m : ℝ) 0 (Φ^[j] ω) : ℝ)
  have hslln_L1 := strong_law_Lp (p := 1) le_rfl ENNReal.one_ne_top Y
    (memLp_one_halfLineRightEdge hrate (Nat.cast_nonneg m) 0)
    (pairwise_indepFun_edgeShift_steps hrate m) (identDistrib_edgeShift_steps hrate m)
  have hL1_real : Tendsto (fun q : ℕ ↦
      ∫ ω, |(q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m| ∂P) atTop (𝓝 0) := by
    have hY0 : ∫ ω, Y 0 ω ∂P = a m := by
      simp only [Y, Function.iterate_zero, id_eq, a]
    have heq : ∀ q : ℕ,
        (∫ ω, |(q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m| ∂P) =
          (eLpNorm (fun ω ↦ (q : ℝ)⁻¹ • (∑ j ∈ Finset.range q, Y j ω) - P[Y 0]) 1 P).toReal := by
      intro q
      have hmeas : Integrable (fun ω ↦ (q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m) P := by
        have hY : ∀ j : ℕ, Integrable (Y j) P := fun j ↦
          (hmp.iterate j).integrable_comp_of_integrable
            (integrable_halfLineRightEdge hrate (Nat.cast_nonneg m) 0)
        exact ((integrable_sum _ fun j _ ↦ hY j).const_mul _).sub (integrable_const _)
      simp_rw [smul_eq_mul, hY0]
      rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hmeas,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      · simp only [Real.norm_eq_abs]
      · exact hmeas.aestronglyMeasurable
    simp_rw [heq]
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hslln_L1
    rw [ENNReal.toReal_zero] at ht
    exact ht
  let M_rem : ℝ := ∑ r ∈ Finset.range m,
    ∫ ω, |(halfLineRightEdge rate 0 (r : ℝ) 0 ω : ℝ)| ∂P
  have hM_nn : 0 ≤ M_rem :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hq_tend : Tendsto (fun n : ℕ ↦ n / m) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨B * m, fun n hn ↦ (Nat.le_div_iff_mul_le hm1).mpr hn⟩
  have h1_ev : ∀ᶠ n : ℕ in atTop,
      (∫ ω, |((n / m : ℕ) : ℝ)⁻¹ * (∑ j ∈ Finset.range (n / m), Y j ω) - a m| ∂P) / (m : ℝ) <
        ε / 6 :=
    ((hL1_real.comp hq_tend).div_const (m : ℝ)).eventually
      (gt_mem_nhds (by rw [zero_div]; linarith))
  have h2_ev : ∀ᶠ n : ℕ in atTop, α - ε / 6 < a n / (n : ℝ) :=
    ha_lim.eventually (lt_mem_nhds (by linarith))
  have h3_ev : ∀ᶠ n : ℕ in atTop, 2 * M_rem / (n : ℝ) < ε / 6 := by
    have ht : Tendsto (fun n : ℕ ↦ 2 * M_rem / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact ht.eventually (gt_mem_nhds (by linarith))
  have h4_ev : ∀ᶠ n : ℕ in atTop, (m : ℝ) * (a m / (m : ℝ)) / (n : ℝ) < ε / 6 := by
    have ht : Tendsto (fun n : ℕ ↦ (m : ℝ) * (a m / (m : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact ht.eventually (gt_mem_nhds (by linarith))
  have hall := ((((h1_ev.and h2_ev).and h3_ev).and h4_ev).and (eventually_ge_atTop m))
  rw [eventually_atTop] at hall
  rcases hall with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hnm⟩
  have hn0 : 0 < n := lt_of_lt_of_le hm1 hnm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  let q := n / m
  let s := n % m
  have hqs : q * m + s = n := by
    dsimp only [q, s]
    rw [mul_comm]
    exact Nat.div_add_mod n m
  have hs_lt : s < m := Nat.mod_lt n hm1
  have hq0 : 0 < q := Nat.div_pos hnm hm1
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  let Xn : ContactGraphicalSample ℤ → ℝ := fun ω ↦
    (halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) / (n : ℝ)
  let Rn : ContactGraphicalSample ℤ → ℝ := fun ω ↦
    (halfLineRightEdge rate 0 (s : ℝ) 0 (Φ^[q] ω) : ℝ)
  let Un : ContactGraphicalSample ℤ → ℝ := fun ω ↦
    ((∑ j ∈ Finset.range q, Y j ω) + Rn ω) / (n : ℝ)
  have hX_int : Integrable Xn P :=
    (integrable_halfLineRightEdge hrate (Nat.cast_nonneg n) 0).div_const _
  have hR_int : Integrable Rn P :=
    (hmp.iterate q).integrable_comp_of_integrable
      (integrable_halfLineRightEdge hrate (Nat.cast_nonneg s) 0)
  have hY_int : ∀ j : ℕ, Integrable (Y j) P := fun j ↦
    (hmp.iterate j).integrable_comp_of_integrable
      (integrable_halfLineRightEdge hrate (Nat.cast_nonneg m) 0)
  have hU_int : Integrable Un P :=
    ((integrable_sum _ fun j _ ↦ hY_int j).add hR_int).div_const _
  have hXU : Xn ≤ᵐ[P] Un := by
    filter_upwards [ae_halfLineRightEdge_mul_add_le hrate m q s] with ω hω
    dsimp only [Xn, Un, Rn, Y]
    rw [hqs] at hω
    refine div_le_div_of_nonneg_right ?_ hnR.le
    exact_mod_cast hω
  have hpt : (fun ω ↦ |Xn ω - α|) ≤ᵐ[P] fun ω ↦ (Un ω - Xn ω) + |Un ω - α| := by
    filter_upwards [hXU] with ω hω
    have hdiff : |Xn ω - α| ≤ |Xn ω - Un ω| + |Un ω - α| := by
      have : Xn ω - α = (Xn ω - Un ω) + (Un ω - α) := by ring
      rw [this]
      exact abs_add_le _ _
    rw [abs_sub_comm (Xn ω) (Un ω), abs_of_nonneg (sub_nonneg.mpr hω)] at hdiff
    exact hdiff
  have hint_UX : ∫ ω, (Un ω - Xn ω) ∂P =
      ((q : ℝ) * a m + a s) / (n : ℝ) - a n / (n : ℝ) := by
    rw [integral_sub hU_int hX_int]
    congr 1
    · dsimp only [Un]
      rw [integral_div, integral_add (integrable_sum _ fun j _ ↦ hY_int j) hR_int,
        integral_sum _ fun j _ ↦ hY_int j]
      have hsum_eq : ∑ j ∈ Finset.range q, ∫ ω, Y j ω ∂P = (q : ℝ) * a m := by
        have hterm : ∀ j ∈ Finset.range q, ∫ ω, Y j ω ∂P = a m := fun j _ ↦
          integral_comp_measurePreserving (hmp.iterate j)
            (integrable_halfLineRightEdge hrate (Nat.cast_nonneg m) 0).aestronglyMeasurable
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hR_eq : ∫ ω, Rn ω ∂P = a s :=
        integral_comp_measurePreserving (hmp.iterate q)
          (integrable_halfLineRightEdge hrate (Nat.cast_nonneg s) 0).aestronglyMeasurable
      rw [hsum_eq, hR_eq]
    · exact integral_div _ _
  have hRem_abs : ∫ ω, |Rn ω| ∂P ≤ M_rem := by
    have heq : ∫ ω, |Rn ω| ∂P = ∫ ω, |(halfLineRightEdge rate 0 (s : ℝ) 0 ω : ℝ)| ∂P :=
      integral_comp_measurePreserving (hmp.iterate q)
        (integrable_halfLineRightEdge hrate (Nat.cast_nonneg s) 0).abs.aestronglyMeasurable
    rw [heq]
    dsimp only [M_rem]
    exact Finset.single_le_sum
      (f := fun r : ℕ ↦ ∫ ω, |(halfLineRightEdge rate 0 (r : ℝ) 0 ω : ℝ)| ∂P)
      (fun r _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_range.mpr hs_lt)
  have ha_s_le : a s ≤ M_rem := by
    refine le_trans ?_ hRem_abs
    have heq : ∫ ω, |Rn ω| ∂P = ∫ ω, |(halfLineRightEdge rate 0 (s : ℝ) 0 ω : ℝ)| ∂P :=
      integral_comp_measurePreserving (hmp.iterate q)
        (integrable_halfLineRightEdge hrate (Nat.cast_nonneg s) 0).abs.aestronglyMeasurable
    rw [heq]
    exact integral_mono (integrable_halfLineRightEdge hrate (Nat.cast_nonneg s) 0)
      (integrable_halfLineRightEdge hrate (Nat.cast_nonneg s) 0).abs fun _ ↦ le_abs_self _
  have hqm_le : (q : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have : q * m ≤ n := by omega
    exact_mod_cast this
  have hqm_ge : (n : ℝ) - (m : ℝ) ≤ (q : ℝ) * (m : ℝ) := by
    have : n ≤ q * m + m := by omega
    have hR : (n : ℝ) ≤ (q : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast this
    linarith
  have hterm_UX : ∫ ω, (Un ω - Xn ω) ∂P < ε / 2 := by
    rw [hint_UX, add_div]
    have hq_div : (q : ℝ) * a m / (n : ℝ) ≤ a m / (m : ℝ) := by
      have h1 : (q : ℝ) * a m / (n : ℝ) = ((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) := by
        field_simp [hmR.ne', hnR.ne']
      rw [h1]
      have hfrac : (q : ℝ) * (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr hqm_le
      nlinarith [div_nonneg (ha_nn m) hmR.le]
    have hs_div : a s / (n : ℝ) ≤ M_rem / (n : ℝ) := div_le_div_of_nonneg_right ha_s_le hnR.le
    have hM_half : M_rem / (n : ℝ) ≤ 2 * M_rem / (n : ℝ) := by
      refine div_le_div_of_nonneg_right (by linarith) hnR.le
    linarith
  have hUn_decomp : ∀ ω, |Un ω - α| ≤
      (1 / (m : ℝ)) * |(q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m| +
      |((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) - α| +
      |Rn ω| / (n : ℝ) := fun ω ↦ by
    have hEq : Un ω - α =
        ((q : ℝ) * (m : ℝ) / (n : ℝ)) * ((1 / (m : ℝ)) *
          ((q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m)) +
        (((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) - α) +
        Rn ω / (n : ℝ) := by
      dsimp only [Un]
      field_simp [hqR.ne', hmR.ne', hnR.ne']
      ring
    rw [hEq]
    have htri : |((q : ℝ) * (m : ℝ) / (n : ℝ)) * ((1 / (m : ℝ)) *
          ((q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m)) +
        (((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) - α) + Rn ω / (n : ℝ)| ≤
        |((q : ℝ) * (m : ℝ) / (n : ℝ)) * ((1 / (m : ℝ)) *
          ((q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m))| +
        |((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) - α| + |Rn ω / (n : ℝ)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hfac1 : |((q : ℝ) * (m : ℝ) / (n : ℝ)) * ((1 / (m : ℝ)) *
        ((q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m))| ≤
        (1 / (m : ℝ)) * |(q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) * (m : ℝ) / (n : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
      have hfrac : (q : ℝ) * (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr hqm_le
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
        (abs_nonneg ((q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m))]
    have hfac3 : |Rn ω / (n : ℝ)| = |Rn ω| / (n : ℝ) := by
      rw [abs_div, abs_of_pos hnR]
    linarith
  have hconst_abs : |((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) - α| < ε / 6 := by
    have hfrac_le : (q : ℝ) * (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr hqm_le
    have hfrac_ge : 1 - (m : ℝ) / (n : ℝ) ≤ (q : ℝ) * (m : ℝ) / (n : ℝ) := by
      rw [sub_div' hnR.ne', one_mul]
      exact div_le_div_of_nonneg_right hqm_ge hnR.le
    have ham_nn : 0 ≤ a m / (m : ℝ) := div_nonneg (ha_nn m) hmR.le
    rw [abs_lt]
    constructor
    · have hlow : (1 - (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) ≤
          ((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hfrac_ge ham_nn
      have hmul : (m : ℝ) / (n : ℝ) * (a m / (m : ℝ)) = (m : ℝ) * (a m / (m : ℝ)) / (n : ℝ) := by
        ring
      linarith
    · have hhi : ((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) ≤ a m / (m : ℝ) := by
        nlinarith
      linarith
  have hL1_int : Integrable (fun ω ↦ |(q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m|) P :=
    (((integrable_sum _ fun j _ ↦ hY_int j).const_mul _).sub (integrable_const _)).abs
  have hterm_U : ∫ ω, |Un ω - α| ∂P < ε / 2 := by
    have h12 : Integrable (fun ω ↦
        (1 / (m : ℝ)) * |(q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m| +
        |((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) - α|) P :=
      (hL1_int.const_mul (1 / (m : ℝ))).add
        (integrable_const |((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) - α|)
    have hle := integral_mono (hU_int.sub (integrable_const α)).abs
      (h12.add (hR_int.abs.div_const (n : ℝ))) hUn_decomp
    have hsum1 : ∫ ω, (((1 / (m : ℝ)) * |(q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m| +
        |((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) - α|) + |Rn ω| / (n : ℝ)) ∂P =
        (∫ ω, (1 / (m : ℝ)) * |(q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Y j ω) - a m| ∂P) +
        (∫ _ω, |((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) - α| ∂P) +
        (∫ ω, |Rn ω| / (n : ℝ) ∂P) := by
      rw [integral_add h12 (hR_int.abs.div_const _),
        integral_add (hL1_int.const_mul _) (integrable_const _)]
    simp only [Pi.add_apply, Pi.sub_apply] at hle
    rw [hsum1, integral_const_mul, integral_const, integral_div] at hle
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      one_div_mul_eq_div] at hle
    have hR_div : (∫ ω, |Rn ω| ∂P) / (n : ℝ) ≤ M_rem / (n : ℝ) :=
      div_le_div_of_nonneg_right hRem_abs hnR.le
    have hM_half : M_rem / (n : ℝ) ≤ 2 * M_rem / (n : ℝ) := by
      refine div_le_div_of_nonneg_right (by linarith) hnR.le
    linarith
  have htot : ∫ ω, |Xn ω - α| ∂P < ε := by
    have hle := integral_mono_ae (hX_int.sub (integrable_const α)).abs
      ((hU_int.sub hX_int).add (hU_int.sub (integrable_const α)).abs) hpt
    have hsum2 : ∫ ω, ((Un ω - Xn ω) + |Un ω - α|) ∂P =
        (∫ ω, (Un ω - Xn ω) ∂P) + ∫ ω, |Un ω - α| ∂P :=
      integral_add (hU_int.sub hX_int) (hU_int.sub (integrable_const α)).abs
    simp only [Pi.add_apply, Pi.sub_apply] at hle
    rw [hsum2] at hle
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact htot

theorem tendsto_measureReal_abs_halfLineRightEdge_div_sub_gt {rate : ℝ} (hrate : 0 < rate)
    (hpos : 0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0}))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (contactGraphicalMeasure ℤ).real
      {ω | ε < |(halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) / (n : ℝ) - edgeSpeed rate|})
      atTop (𝓝 0) := by
  let P := contactGraphicalMeasure ℤ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa [zero_div] using
      (tendsto_integral_abs_halfLineRightEdge_div_sub hrate hpos).div_const ε)
  let f : ContactGraphicalSample ℤ → ℝ := fun ω ↦
    |(halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) / (n : ℝ) - edgeSpeed rate|
  have hf_int : Integrable f P :=
    (((integrable_halfLineRightEdge hrate (Nat.cast_nonneg n) 0).div_const _).sub
      (integrable_const _)).abs
  have hmeas_set : MeasurableSet {ω | ε < f ω} := by
    have hm : Measurable f :=
      continuous_abs.measurable.comp
        ((((measurable_of_countable _).comp
          (measurable_halfLineRightEdge rate 0 (n : ℝ) 0)).div_const _).sub measurable_const)
    exact measurableSet_lt measurable_const hm
  have hle : ε * P.real {ω | ε < f ω} ≤ ∫ ω, f ω ∂P := by
    calc ε * P.real {ω | ε < f ω}
        = ∫ _ in {ω | ε < f ω}, ε ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | ε < f ω}, f ω ∂P := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hf_int.integrableOn hmeas_set fun ω hω ↦ le_of_lt hω
      _ ≤ ∫ ω, f ω ∂P :=
          setIntegral_le_integral hf_int (ae_of_all _ fun _ ↦ abs_nonneg _)
  exact (le_div_iff₀' hε).mpr hle

end EdgeSpeedLimit

end ProbabilityTheory
