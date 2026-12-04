module

public import PaperLib.Probability.ContactProcessPhaseTransition.ClusterDecay
public import PaperLib.Probability.ContactProcessPhaseTransition.KuczekRenewal

/-!
# Kuczek First-Renewal Step, Excursion Radius, Trial Sequence, and Measurability

This module under standard Lean axioms constructs the first space-time renewal step of Kuczek
(1989) for the
supercritical one-dimensional contact process on `SimpleGraph.intLineGraph` and establishes its
measurability and truncation-shift properties:

1. **Space-time shifts (`ProbabilityTheory.spaceTimeShift`)**: combining integer time shift
   `timeShiftSample` with spatial translation `comapGraphicalSample (· + x)`, proving
   measurability, measure preservation, independence from `truncateSample`, and open-path /
   global-survival transport.
2. **Right-edge identification on global survival**: showing that on `globalSurvivalEvent`, the
   singleton right edge `contactRightEdge` agrees with `halfLineRightEdge` and is reached by an
   open path from `(0, 0)`.
3. **Rational-time excursion radius (`ProbabilityTheory.excursionUpTo`)**: measurable excursion
   radius over rational times in `[0, k]` that is invariant under `truncateSample`, bounded by
   planar barriers, and simultaneously upper-bounds and attains the real-time excursion on
   `goodGraphicalSet ℤ`.
4. **Kuczek trial sequence & first renewal**: defining the trial epochs `trialTime`, positions
   `trialPos`, exact trace events `trialStrictAt`, extinction-duration partition `extDurEvent`,
   first-renewal maps `(firstRenewTime, firstRenewPos, firstRenewExcursion, firstRenewShift,
   firstRenewVec)`, and the pre-renewal base event `renewBaseEvent`.

## Main declarations

* `ProbabilityTheory.spaceTimeShift`, `ProbabilityTheory.measurable_spaceTimeShift`,
  `ProbabilityTheory.measurePreserving_spaceTimeShift`,
  `ProbabilityTheory.indepFun_truncateSample_spaceTimeShift`,
  `ProbabilityTheory.hasOpenPath_spaceTimeShift_iff`,
  `ProbabilityTheory.mem_globalSurvivalEvent_spaceTimeShift_iff`.
* `ProbabilityTheory.contactRightEdge_eq_halfLineRightEdge_of_globalSurvival`,
  `ProbabilityTheory.hasOpenPath_halfLineRightEdge_of_globalSurvival`.
* `ProbabilityTheory.reachRatSet`, `ProbabilityTheory.excursionUpTo`,
  `ProbabilityTheory.measurable_excursionUpTo`,
  `ProbabilityTheory.excursionUpTo_truncateSample_eq`,
  `ProbabilityTheory.natAbs_mem_reachRatSet_of_hasOpenPath`.
* `ProbabilityTheory.trialTime`, `ProbabilityTheory.trialPos`, `ProbabilityTheory.trialStrictAt`,
  `ProbabilityTheory.extDurEvent`, `ProbabilityTheory.firstRenewTime`,
  `ProbabilityTheory.firstRenewPos`, `ProbabilityTheory.firstRenewExcursion`,
  `ProbabilityTheory.firstRenewShift`, `ProbabilityTheory.firstRenewVec`,
  `ProbabilityTheory.renewBaseEvent`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Supercritical rate positivity helper -/

section SupercriticalBasics

/-- Every supercritical infection rate on `SimpleGraph.intLineGraph` is strictly positive. -/
theorem rate_pos_of_contactCritRate_intLineGraph_lt {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) : 0 < rate := by
  have hlt_top := contactCritRate_intLineGraph_lt_top 0
  have hhalf := half_le_contactCritRate_intLineGraph 0
  have h1 : (contactCritRate intLineGraph 0).toReal < rate :=
    (ENNReal.lt_ofReal_iff_toReal_lt hlt_top.ne).mp hrate
  have h2 : (1 : ℝ) / 2 ≤ (contactCritRate intLineGraph 0).toReal := by
    simpa using ENNReal.toReal_mono hlt_top.ne hhalf
  linarith

/-- Positive global-survival probability on `SimpleGraph.intLineGraph` for supercritical rates. -/
theorem pos_globalSurvival_of_contactCritRate_intLineGraph_lt {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0}) := by
  have hrate_pos := rate_pos_of_contactCritRate_intLineGraph_lt hrate
  rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
  exact contactThetaVert_pos_of_contactCritRate_lt intLineGraph hrate_pos.le hrate

end SupercriticalBasics

/-! ### Space-time shifts on `ContactGraphicalSample ℤ` -/

section SpaceTimeShift

/-- Space-time shift moving origin `(0, 0)` to integer time `k : ℕ` and site `x : ℤ`. -/
def spaceTimeShift (rate : ℝ) (k : ℕ) (x : ℤ) (ω : ContactGraphicalSample ℤ) :
    ContactGraphicalSample ℤ :=
  comapGraphicalSample (· + x) (timeShiftSample rate (k : ℝ≥0) ω)

/-- Definitional expansion of `spaceTimeShift`. -/
@[simp]
theorem spaceTimeShift_def (rate : ℝ) (k : ℕ) (x : ℤ) (ω : ContactGraphicalSample ℤ) :
    spaceTimeShift rate k x ω =
      comapGraphicalSample (· + x) (timeShiftSample rate (k : ℝ≥0) ω) := rfl

/-- Measurability of `spaceTimeShift rate k x`. -/
theorem measurable_spaceTimeShift (rate : ℝ) (k : ℕ) (x : ℤ) :
    Measurable (spaceTimeShift rate k x) :=
  (measurable_comapGraphicalSample (· + x)).comp (measurable_timeShiftSample rate (k : ℝ≥0))

/-- `spaceTimeShift rate k x` preserves `contactGraphicalMeasure ℤ`. -/
theorem measurePreserving_spaceTimeShift (rate : ℝ) (k : ℕ) (x : ℤ) :
    MeasurePreserving (spaceTimeShift rate k x)
      (contactGraphicalMeasure ℤ) (contactGraphicalMeasure ℤ) :=
  (measurePreserving_comapGraphicalSample (add_left_injective x)).comp
    (measurePreserving_timeShiftSample rate (k : ℝ≥0))

/-- Past graphical sample up to time `k` is independent of `spaceTimeShift rate k x`. -/
theorem indepFun_truncateSample_spaceTimeShift (rate : ℝ) (k : ℕ) (x : ℤ) :
    IndepFun (truncateSample rate (k : ℝ≥0)) (spaceTimeShift rate k x)
      (contactGraphicalMeasure ℤ) :=
  (indepFun_truncateSample_timeShiftSample rate (k : ℝ≥0)).comp
    measurable_id (measurable_comapGraphicalSample (· + x))

/-- Open-path equivalence under `spaceTimeShift rate k x` on `goodGraphicalSet ℤ` with no mark at
time `k`. -/
theorem hasOpenPath_spaceTimeShift_iff {rate : ℝ} (hrate : 0 < rate) {k : ℕ} {x : ℤ}
    {ω : ContactGraphicalSample ℤ} (hgood : ω ∈ goodGraphicalSet ℤ)
    (hno : (∀ u : ℤ, (k : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
      (∀ u v : ℤ, ((k : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows u v))
    {s t : ℝ} (hs : 0 ≤ s) {u v : ℤ} :
    (canonicalHarrisEnv rate (spaceTimeShift rate k x ω)).HasOpenPath
        intLineGraph rate s u t v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath
        intLineGraph rate ((k : ℝ) + s) (u + x) ((k : ℝ) + t) (v + x) := by
  have hno' : (∀ u : ℤ, ((k : ℝ≥0) : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
      (∀ u v : ℤ, (((k : ℝ≥0) : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows u v) := by
    simpa using hno
  rw [spaceTimeShift_def, hasOpenPath_comap_add_iff,
    hasOpenPath_timeShiftSample_iff hrate hgood hno' hs]
  simp

/-- Global survival of `spaceTimeShift rate k x ω` from `{0}` is equivalent to survival of the
unshifted cluster from `(k, x)` at every integer time `m > k`. -/
theorem mem_globalSurvivalEvent_spaceTimeShift_iff {rate : ℝ} (hrate : 0 < rate)
    {k : ℕ} {x : ℤ} {ω : ContactGraphicalSample ℤ} (hgood : ω ∈ goodGraphicalSet ℤ)
    (hno : (∀ u : ℤ, (k : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
      (∀ u v : ℤ, ((k : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows u v)) :
    spaceTimeShift rate k x ω ∈ globalSurvivalEvent intLineGraph rate {0} ↔
      ∀ m : ℕ, k < m → ∃ v : ℤ,
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (k : ℝ) x (m : ℝ) v := by
  constructor
  · intro hsurv m hm
    have hd_pos : 0 ≤ ((m - k : ℕ) : ℝ) := Nat.cast_nonneg _
    obtain ⟨v, u, hu, hp⟩ := hsurv ((m - k : ℕ) : ℝ) hd_pos
    rw [Set.mem_singleton_iff] at hu; subst hu
    rw [hasOpenPath_spaceTimeShift_iff hrate hgood hno le_rfl] at hp
    have hkm : (k : ℝ) + ((m - k : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hm.le
    rw [add_zero, zero_add, hkm] at hp
    exact ⟨v + x, hp⟩
  · intro hall t ht
    obtain ⟨d, hd⟩ := exists_nat_ge t
    let m : ℕ := k + d + 1
    have hkm : k < m := by omega
    obtain ⟨v, hp⟩ := hall m hkm
    have h1 : (k : ℝ) ≤ (k : ℝ) + t := le_add_of_nonneg_right ht
    have h2 : (k : ℝ) + t ≤ (m : ℝ) := by
      have : (m : ℝ) = (k : ℝ) + (d : ℝ) + 1 := by dsimp [m]; push_cast; ring
      linarith
    obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid h1 h2).mp hp
    refine ⟨w - x, 0, Set.mem_singleton 0, ?_⟩
    rw [hasOpenPath_spaceTimeShift_iff hrate hgood hno le_rfl]
    simpa [add_zero, zero_add, sub_add_cancel] using hpw

end SpaceTimeShift

/-! ### Identification of `contactRightEdge` and `halfLineRightEdge` on global survival -/

section RightEdgeIdentification

/-- On `globalSurvivalEvent`, when `halfLineInfected rate 0 t 0 ω` is bounded above (`t ≥ 0`),
there is an open path from `(0, 0)` to `(t, halfLineRightEdge rate 0 t 0 ω)`. -/
theorem hasOpenPath_halfLineRightEdge_of_globalSurvival {rate t : ℝ} (ht : 0 ≤ t)
    {ω : ContactGraphicalSample ℤ} (hsurv : ω ∈ globalSurvivalEvent intLineGraph rate {0})
    (hbdd : BddAbove (halfLineInfected rate 0 t 0 ω)) :
    (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 0 t
      (halfLineRightEdge rate 0 t 0 ω) := by
  obtain ⟨y₀, u₀, hu₀, hp₀⟩ := hsurv t ht
  rw [Set.mem_singleton_iff] at hu₀; subst hu₀
  have hne_h : (halfLineInfected rate 0 t 0 ω).Nonempty :=
    ⟨y₀, (mem_halfLineInfected_iff).mpr ⟨0, le_rfl, hp₀⟩⟩
  have hmem := mem_halfLineInfected_halfLineRightEdge hne_h hbdd
  obtain ⟨u, hu, hpu⟩ := (mem_halfLineInfected_iff).mp hmem.1
  have hy₀_le : y₀ ≤ halfLineRightEdge rate 0 t 0 ω :=
    hmem.2 y₀ ((mem_halfLineInfected_iff).mpr ⟨0, le_rfl, hp₀⟩)
  exact (hasOpenPath_cross_left_right hpu hp₀ hu hy₀_le).2

/-- On `globalSurvivalEvent`, when `halfLineInfected rate 0 t 0 ω` is bounded above (`t ≥ 0`),
`contactRightEdge rate t ω = halfLineRightEdge rate 0 t 0 ω`. -/
theorem contactRightEdge_eq_halfLineRightEdge_of_globalSurvival {rate t : ℝ} (ht : 0 ≤ t)
    {ω : ContactGraphicalSample ℤ} (hsurv : ω ∈ globalSurvivalEvent intLineGraph rate {0})
    (hbdd : BddAbove (halfLineInfected rate 0 t 0 ω)) :
    contactRightEdge rate t ω = halfLineRightEdge rate 0 t 0 ω := by
  have hsub : (canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t ⊆
      halfLineInfected rate 0 t 0 ω := by
    rintro v ⟨u, hu, hp⟩
    rw [Set.mem_singleton_iff] at hu; subst hu
    exact (mem_halfLineInfected_iff).mpr ⟨0, le_rfl, hp⟩
  have hne0 : ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty :=
    hsurv t ht
  have hbdd0 : BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t) :=
    hbdd.mono hsub
  have hne_h : (halfLineInfected rate 0 t 0 ω).Nonempty := hne0.mono hsub
  have hmem_c := mem_infectedSet_contactRightEdge hne0 hbdd0
  have hmem_h := mem_halfLineInfected_halfLineRightEdge hne_h hbdd
  have hp_h := hasOpenPath_halfLineRightEdge_of_globalSurvival ht hsurv hbdd
  have hmem0_h : halfLineRightEdge rate 0 t 0 ω ∈
      (canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t :=
    ⟨0, Set.mem_singleton 0, hp_h⟩
  exact le_antisymm (hmem_h.2 _ (hsub hmem_c.1)) (hmem_c.2 _ hmem0_h)

/-- Almost surely under `contactGraphicalMeasure ℤ`, for every `t ≥ 0`,
`halfLineInfected rate 0 t 0 ω` is bounded above. -/
theorem ae_forall_bddAbove_halfLineInfected {rate : ℝ} (hrate : 0 < rate) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ, ∀ t : ℝ, 0 ≤ t →
      BddAbove (halfLineInfected rate 0 t 0 ω) := by
  have hae : ∀ᵐ ω ∂contactGraphicalMeasure ℤ, ∀ m : ℕ,
      ∀ t ∈ Set.Icc (0 : ℝ) (m : ℝ), ∀ u ≤ (0 : ℤ), ∀ v : ℤ,
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v →
          v ≤ (iterBarrierRight rate m ω : ℤ) :=
    ae_all_iff.mpr fun m ↦ ae_hasOpenPath_le_iterBarrierRight hrate m
  filter_upwards [hae] with ω hω t ht
  obtain ⟨m, hm⟩ := exists_nat_ge t
  refine ⟨(iterBarrierRight rate m ω : ℤ), fun v hv ↦ ?_⟩
  obtain ⟨u, hu, hp⟩ := (mem_halfLineInfected_iff).mp hv
  exact hω m t ⟨ht, hm⟩ u hu v hp

end RightEdgeIdentification

/-! ### Rational-time excursion radius -/

section ExcursionRadius

/-- Set of absolute displacements `|x|` reachable from `(0, 0)` at rational times `q ∈ [0, k]`. -/
def reachRatSet (rate : ℝ) (k : ℕ) (ω : ContactGraphicalSample ℤ) : Set ℕ :=
  {n : ℕ | ∃ x : ℤ, x.natAbs = n ∧ ∃ q : ℚ,
    0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (k : ℝ) ∧
    (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 0 (q : ℝ) x}

/-- Membership characterization of `reachRatSet`. -/
@[simp]
theorem mem_reachRatSet_iff {rate : ℝ} {k n : ℕ} {ω : ContactGraphicalSample ℤ} :
    n ∈ reachRatSet rate k ω ↔
      ∃ x : ℤ, x.natAbs = n ∧ ∃ q : ℚ,
        0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (k : ℝ) ∧
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 0 (q : ℝ) x := Iff.rfl

/-- Guarded supremum of `reachRatSet rate k ω` (returning `0` when unbounded). -/
def excursionUpTo (rate : ℝ) (k : ℕ) (ω : ContactGraphicalSample ℤ) : ℕ :=
  @ite _ (BddAbove (reachRatSet rate k ω)) (Classical.propDecidable _)
    (sSup (reachRatSet rate k ω)) 0

/-- Definitional expansion of `excursionUpTo`. -/
theorem excursionUpTo_def (rate : ℝ) (k : ℕ) (ω : ContactGraphicalSample ℤ) :
    excursionUpTo rate k ω =
      @ite _ (BddAbove (reachRatSet rate k ω)) (Classical.propDecidable _)
        (sSup (reachRatSet rate k ω)) 0 := rfl

/-- Exact evaluation of `excursionUpTo` when `reachRatSet` is bounded above. -/
theorem excursionUpTo_of_bddAbove {rate : ℝ} {k : ℕ} {ω : ContactGraphicalSample ℤ}
    (hbdd : BddAbove (reachRatSet rate k ω)) :
    excursionUpTo rate k ω = sSup (reachRatSet rate k ω) :=
  ite_eq_left hbdd

/-- `reachRatSet rate k ω` is monotone in the horizon `k`. -/
theorem reachRatSet_mono {rate : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (ω : ContactGraphicalSample ℤ) :
    reachRatSet rate k₁ ω ⊆ reachRatSet rate k₂ ω := by
  rintro n ⟨x, hx, q, hq0, hqk, hp⟩
  exact ⟨x, hx, q, hq0, hqk.trans (by exact_mod_cast hk), hp⟩

private theorem measurable_to_countable_of_preimage_singleton {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Countable α] {f : Ω → α}
    (hf : ∀ a : α, MeasurableSet (f ⁻¹' {a})) : Measurable f := by
  intro s _
  rw [show f ⁻¹' s = ⋃ a ∈ s, f ⁻¹' {a} by ext ω; simp]
  exact MeasurableSet.biUnion s.to_countable fun a _ ↦ hf a

/-- Measurability of `excursionUpTo rate k`. -/
theorem measurable_excursionUpTo (rate : ℝ) (k : ℕ) : Measurable (excursionUpTo rate k) := by
  have hmem : ∀ n : ℕ, MeasurableSet {ω | n ∈ reachRatSet rate k ω} := fun n ↦ by
    have heq : {ω | n ∈ reachRatSet rate k ω} =
        ⋃ x : ℤ, ⋃ (_ : x.natAbs = n), ⋃ q : ℚ,
          ⋃ (_ : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (k : ℝ)),
            {ω | (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 0 (q : ℝ) x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_reachRatSet_iff, Set.mem_iUnion]
      constructor
      · rintro ⟨x, hx, q, hq0, hqk, hp⟩; exact ⟨x, hx, q, ⟨hq0, hqk⟩, hp⟩
      · rintro ⟨x, hx, q, ⟨hq0, hqk⟩, hp⟩; exact ⟨x, hx, q, hq0, hqk, hp⟩
    rw [heq]
    refine MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact measurableSet_hasOpenPath intLineGraph rate 0 x measurable_const measurable_const
  have hbdd : MeasurableSet {ω | BddAbove (reachRatSet rate k ω)} := by
    have heq : {ω | BddAbove (reachRatSet rate k ω)} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N < n), {ω | n ∈ reachRatSet rate k ω}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro ⟨N, hN⟩
        exact ⟨N, fun n hNn hn ↦ not_le_of_gt hNn (hN hn)⟩
      · rintro ⟨N, hN⟩
        exact ⟨N, fun n hn ↦ not_lt.mp fun hlt ↦ hN n hlt hn⟩
    rw [heq]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ (hmem n).compl
  refine measurable_to_countable_of_preimage_singleton fun m ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    have heq : excursionUpTo rate k ⁻¹' {0} =
        {ω | BddAbove (reachRatSet rate k ω)}ᶜ ∪
        ⋂ n : ℕ, ⋂ (_ : 0 < n), {ω | n ∈ reachRatSet rate k ω}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h0
        by_cases hb : BddAbove (reachRatSet rate k ω)
        · right
          rw [excursionUpTo_of_bddAbove hb] at h0
          intro n hn0 hn
          have hle : n ≤ 0 := h0 ▸ le_csSup hb hn
          omega
        · exact Or.inl hb
      · rintro (hnb | hnone)
        · exact ite_eq_right hnb
        · by_cases hb : BddAbove (reachRatSet rate k ω)
          · rw [excursionUpTo_of_bddAbove hb]
            rcases (reachRatSet rate k ω).eq_empty_or_nonempty with hemp | hne
            · rw [hemp]; exact csSup_empty
            · exact Nat.eq_zero_of_le_zero (csSup_le hne fun n hn ↦ by
                by_contra hpos; exact hnone n (Nat.pos_of_ne_zero (by omega)) hn)
          · exact ite_eq_right hb
    rw [heq]
    exact hbdd.compl.union (MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (hmem n).compl)
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have heq : excursionUpTo rate k ⁻¹' {m} =
        {ω | m ∈ reachRatSet rate k ω} ∩
        ⋂ n : ℕ, ⋂ (_ : m < n), {ω | n ∈ reachRatSet rate k ω}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro hm_eq
        have hb : BddAbove (reachRatSet rate k ω) := by
          by_contra hnb
          have h0 : excursionUpTo rate k ω = 0 := ite_eq_right hnb
          omega
        rw [excursionUpTo_of_bddAbove hb] at hm_eq
        have hne : (reachRatSet rate k ω).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, csSup_empty, Nat.bot_eq_zero] at hm_eq
          omega
        refine ⟨hm_eq ▸ Nat.sSup_mem hne hb, fun n hmn hn ↦ ?_⟩
        have hle : n ≤ m := hm_eq ▸ le_csSup hb hn
        omega
      · rintro ⟨hm_in, hnone⟩
        have hb : BddAbove (reachRatSet rate k ω) :=
          ⟨m, fun n hn ↦ not_lt.mp fun hlt ↦ hnone n hlt hn⟩
        rw [excursionUpTo_of_bddAbove hb]
        refine le_antisymm ?_ (le_csSup hb hm_in)
        exact csSup_le ⟨m, hm_in⟩ fun n hn ↦ not_lt.mp fun hlt ↦ hnone n hlt hn
    rw [heq]
    exact (hmem m).inter (MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (hmem n).compl)

/-- Truncation invariance of `excursionUpTo rate k` on `goodGraphicalSet ℤ`. -/
theorem excursionUpTo_truncateSample_eq {rate : ℝ} (hrate : 0 < rate) {k K : ℕ} (hkK : k ≤ K)
    {ω : ContactGraphicalSample ℤ} (hgood : ω ∈ goodGraphicalSet ℤ) :
    excursionUpTo rate k (truncateSample rate (K : ℝ≥0) ω) = excursionUpTo rate k ω := by
  have hset : reachRatSet rate k (truncateSample rate (K : ℝ≥0) ω) =
      reachRatSet rate k ω := by
    ext n
    simp only [mem_reachRatSet_iff]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ exists_congr fun q ↦
      and_congr_right fun _ ↦ and_congr_right fun hqk ↦ ?_
    have hqK : (q : ℝ) ≤ ((K : ℝ≥0) : ℝ) := by
      simpa using hqk.trans (by exact_mod_cast hkK : (k : ℝ) ≤ (K : ℝ))
    exact hasOpenPath_truncateSample_iff hrate hgood hqK
  rw [excursionUpTo_def, excursionUpTo_def, hset]

/-- On `goodGraphicalSet ℤ`, every real-time open path from `(0, 0)` to `(t, x)` (`t ∈ [0, k]`)
places `x.natAbs` into `reachRatSet rate k ω`. -/
theorem natAbs_mem_reachRatSet_of_hasOpenPath {rate : ℝ} {k : ℕ} {t : ℝ} {x : ℤ}
    {ω : ContactGraphicalSample ℤ} (hgood : ω ∈ goodGraphicalSet ℤ)
    (ht : t ∈ Set.Icc (0 : ℝ) (k : ℝ))
    (hp : (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 0 t x) :
    x.natAbs ∈ reachRatSet rate k ω := by
  rcases eq_or_lt_of_le ht.2 with rfl | htk
  · exact ⟨x, rfl, (k : ℚ), by simp, by simp, by simpa using hp⟩
  · have hrec_t : t ∉ (canonicalHarrisEnv rate ω).recoveries x := hp.not_mem_recoveries_right
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (tendsto_atTop.mp (hgood (.inl x)).2 ((k : ℝ≥0) + 1))
    have hN_gt : ∀ n ≥ N, (k : ℝ) < recoveryArrival x n ω := fun n hn ↦ by
      have h1 : (k : ℝ≥0) + 1 ≤
          TauCeti.Probability.arrival streamNNReal (n + 1) (ω (.inl x)) :=
        hN (n + 1) (Nat.le_trans hn (Nat.le_succ n))
      have h2 : ((k : ℝ≥0) + 1 : ℝ) ≤
          (TauCeti.Probability.arrival streamNNReal (n + 1) (ω (.inl x)) : ℝ) := by
        exact_mod_cast h1
      rw [arrival_streamNNReal_eq_streamPartialSum] at h2
      have h3 : recoveryArrival x n ω = streamPartialSum (n + 1) (ω (.inl x)) := by
        simp [recoveryArrival_def, streamArrival_def]
      rw [h3]
      push_cast at h2
      linarith
    have hex_gap : ∀ M : ℕ, ∃ δ : ℝ, t < δ ∧ δ ≤ (k : ℝ) ∧
        ∀ n < M, recoveryArrival x n ω ∉ Set.Ico t δ := by
      intro M
      induction M with
      | zero => exact ⟨(k : ℝ), htk, le_rfl, fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
      | succ M ih =>
        obtain ⟨δ, htδ, hδk, hM⟩ := ih
        by_cases hgt : t < recoveryArrival x M ω
        · refine ⟨min δ (recoveryArrival x M ω), lt_min htδ hgt, (min_le_left _ _).trans hδk,
            fun n hn hmem ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · exact hM n hlt ⟨hmem.1, lt_of_lt_of_le hmem.2 (min_le_left _ _)⟩
          · exact (not_lt_of_ge (min_le_right _ _)) hmem.2
        · refine ⟨δ, htδ, hδk, fun n hn hmem ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · exact hM n hlt hmem
          · have hne : recoveryArrival x n ω ≠ t := fun heq ↦ hrec_t ⟨n, heq⟩
            exact hne (le_antisymm (not_lt.mp hgt) hmem.1)
    obtain ⟨δ, htδ, hδk, hgap⟩ := hex_gap N
    obtain ⟨q, htq, hqδ⟩ := exists_rat_btwn htδ
    have hfree : (canonicalHarrisEnv rate ω).IsRecoveryFree x t (q : ℝ) := by
      rw [HarrisEnv.isRecoveryFree_iff]
      rintro τ ⟨htτ, hτq⟩ ⟨n, rfl⟩
      by_cases hn : n < N
      · exact hgap n hn ⟨htτ, hτq.trans_lt hqδ⟩
      · have := hN_gt n (not_lt.mp hn)
        linarith
    exact ⟨x, rfl, q, ht.1.trans htq.le, hqδ.le.trans hδk, hp.trans (.residence htq.le hfree)⟩

/-- Almost surely under `contactGraphicalMeasure ℤ`, for every `k : ℕ`, `reachRatSet rate k ω`
is bounded above by `max (iterBarrierLeft rate k ω) (iterBarrierRight rate k ω)` and is
nonempty (containing `0`). -/
theorem ae_forall_reachRatSet_bounds {rate : ℝ} (hrate : 0 < rate) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ, ∀ k : ℕ,
      (0 ∈ reachRatSet rate k ω) ∧
      (∀ n ∈ reachRatSet rate k ω,
        n ≤ max (iterBarrierLeft rate k ω) (iterBarrierRight rate k ω)) := by
  have haeR : ∀ᵐ ω ∂contactGraphicalMeasure ℤ, ∀ k : ℕ,
      ∀ t ∈ Set.Icc (0 : ℝ) (k : ℝ), ∀ u ≤ (0 : ℤ), ∀ v : ℤ,
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v →
          v ≤ (iterBarrierRight rate k ω : ℤ) :=
    ae_all_iff.mpr fun k ↦ ae_hasOpenPath_le_iterBarrierRight hrate k
  have haeL : ∀ᵐ ω ∂contactGraphicalMeasure ℤ, ∀ k : ℕ,
      ∀ t ∈ Set.Icc (0 : ℝ) (k : ℝ), ∀ u ≥ (0 : ℤ), ∀ v : ℤ,
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v →
          -(iterBarrierLeft rate k ω : ℤ) ≤ v :=
    ae_all_iff.mpr fun k ↦ ae_neg_iterBarrierLeft_le_hasOpenPath hrate k
  filter_upwards [haeR, haeL, ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate le_rfl] with
    ω hR hL hno0 k
  refine ⟨?_, ?_⟩
  · refine ⟨0, rfl, 0, by simp, by simp, .residence (by simp) ?_⟩
    rw [HarrisEnv.isRecoveryFree_iff]
    rintro τ ⟨h1, h2⟩ hrec
    have hτ0 : τ = 0 := le_antisymm (by simpa using h2) h1
    subst hτ0
    exact hno0.1 0 hrec
  · rintro n ⟨x, rfl, q, hq0, hqk, hp⟩
    have hvR := hR k (q : ℝ) ⟨hq0, hqk⟩ 0 le_rfl x hp
    have hvL := hL k (q : ℝ) ⟨hq0, hqk⟩ 0 le_rfl x hp
    omega

end ExcursionRadius

/-! ### Kuczek trial sequence, exact trace events, and first renewal -/

section TrialSequence

/-- Predicate that the cluster from `(s, x)` goes extinct at some integer time `m > s`. -/
def trialFailsAt (rate : ℝ) (s : ℕ) (x : ℤ) (ω : ContactGraphicalSample ℤ) : Prop :=
  ∃ m : ℕ, s < m ∧ ∀ v : ℤ,
    ¬ (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (s : ℝ) x (m : ℝ) v

/-- Least integer `m > s` where the cluster from `(s, x)` is empty, or `s` if it survives. -/
def nextTrialTime (rate : ℝ) (s : ℕ) (x : ℤ) (ω : ContactGraphicalSample ℤ) : ℕ :=
  @dite _ (trialFailsAt rate s x ω) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ s)

/-- `j`-th Kuczek trial epoch, starting at `1` and advancing to the first integer extinction time
of the cluster started from the previous right edge. -/
def trialTime (rate : ℝ) : ℕ → ContactGraphicalSample ℤ → ℕ
  | 0, _ => 1
  | j + 1, ω =>
      let s := trialTime rate j ω
      nextTrialTime rate s (halfLineRightEdge rate 0 (s : ℝ) 0 ω) ω

/-- `j`-th Kuczek trial spatial position `halfLineRightEdge rate 0 (trialTime rate j ω) 0 ω`. -/
def trialPos (rate : ℝ) (j : ℕ) (ω : ContactGraphicalSample ℤ) : ℤ :=
  halfLineRightEdge rate 0 (trialTime rate j ω : ℝ) 0 ω

@[simp]
theorem trialTime_zero (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    trialTime rate 0 ω = 1 := rfl

@[simp]
theorem trialPos_def (rate : ℝ) (j : ℕ) (ω : ContactGraphicalSample ℤ) :
    trialPos rate j ω = halfLineRightEdge rate 0 (trialTime rate j ω : ℝ) 0 ω := rfl

/-- Monotonicity of `trialTime` in `j`. -/
theorem trialTime_le_succ (rate : ℝ) (j : ℕ) (ω : ContactGraphicalSample ℤ) :
    trialTime rate j ω ≤ trialTime rate (j + 1) ω := by
  change trialTime rate j ω ≤
    nextTrialTime rate (trialTime rate j ω) (trialPos rate j ω) ω
  by_cases hf : trialFailsAt rate (trialTime rate j ω) (trialPos rate j ω) ω
  · rw [nextTrialTime, dite_eq_left hf]
    exact (@Nat.find_spec _ (Classical.decPred _) hf).1.le
  · rw [nextTrialTime, dite_eq_right hf]

/-- Every trial epoch is at least `1`. -/
theorem one_le_trialTime (rate : ℝ) (j : ℕ) (ω : ContactGraphicalSample ℤ) :
    1 ≤ trialTime rate j ω := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (trialTime_le_succ rate j ω)

/-- Strict advance of `trialTime` at step `j` is equivalent to `trialFailsAt`. -/
theorem trialTime_lt_succ_iff (rate : ℝ) (j : ℕ) (ω : ContactGraphicalSample ℤ) :
    trialTime rate j ω < trialTime rate (j + 1) ω ↔
      trialFailsAt rate (trialTime rate j ω) (trialPos rate j ω) ω := by
  change trialTime rate j ω <
      nextTrialTime rate (trialTime rate j ω) (trialPos rate j ω) ω ↔ _
  by_cases hf : trialFailsAt rate (trialTime rate j ω) (trialPos rate j ω) ω
  · rw [nextTrialTime, dite_eq_left hf]
    exact ⟨fun _ ↦ hf, fun _ ↦ (@Nat.find_spec _ (Classical.decPred _) hf).1⟩
  · rw [nextTrialTime, dite_eq_right hf]
    exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h hf⟩

/-- Predicate that all first `j` trials strictly failed (`trialTime i < trialTime (i + 1)`). -/
def trialStrict (rate : ℝ) (j : ℕ) (ω : ContactGraphicalSample ℤ) : Prop :=
  ∀ i < j, trialTime rate i ω < trialTime rate (i + 1) ω

/-- Predicate that trial `j` is the first surviving trial. -/
def trialDoneAt (rate : ℝ) (j : ℕ) (ω : ContactGraphicalSample ℤ) : Prop :=
  trialStrict rate j ω ∧ ¬ trialFailsAt rate (trialTime rate j ω) (trialPos rate j ω) ω

/-- Predicate that the Kuczek trial sequence terminates at some finite step `j`. -/
def trialDone (rate : ℝ) (ω : ContactGraphicalSample ℤ) : Prop :=
  ∃ j : ℕ, trialDoneAt rate j ω

theorem trialStrict_zero (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    trialStrict rate 0 ω := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

theorem trialStrict_succ_iff (rate : ℝ) (j : ℕ) (ω : ContactGraphicalSample ℤ) :
    trialStrict rate (j + 1) ω ↔
      trialStrict rate j ω ∧
        trialFailsAt rate (trialTime rate j ω) (trialPos rate j ω) ω := by
  constructor
  · intro h
    exact ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi),
      (trialTime_lt_succ_iff rate j ω).mp (h j (Nat.lt_succ_self j))⟩
  · rintro ⟨hj, hf⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hj i hlt
    · exact (trialTime_lt_succ_iff rate i ω).mpr hf

theorem trialDoneAt_unique {rate : ℝ} {j₁ j₂ : ℕ} {ω : ContactGraphicalSample ℤ}
    (h1 : trialDoneAt rate j₁ ω) (h2 : trialDoneAt rate j₂ ω) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h1.2 ((trialTime_lt_succ_iff rate j₁ ω).mp (h2.1 j₁ hlt))
  · exact h2.2 ((trialTime_lt_succ_iff rate j₂ ω).mp (h1.1 j₂ hgt))

theorem not_trialDone_iff_forall_trialStrict (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    ¬ trialDone rate ω ↔ ∀ j : ℕ, trialStrict rate j ω := by
  constructor
  · intro hnd j
    induction j with
    | zero => exact trialStrict_zero rate ω
    | succ j ih =>
      rw [trialStrict_succ_iff]
      refine ⟨ih, ?_⟩
      by_contra hnf
      exact hnd ⟨j, ih, hnf⟩
  · rintro hall ⟨j, _, hnf⟩
    exact hnf ((trialStrict_succ_iff rate j ω).mp (hall (j + 1))).2

/-- Exact trace event that all first `j` trials fail and `(trialTime j, trialPos j) = (k, x)`. -/
def trialStrictAt (rate : ℝ) (j k : ℕ) (x : ℤ) : Set (ContactGraphicalSample ℤ) :=
  {ω | trialStrict rate j ω ∧ trialTime rate j ω = k ∧ trialPos rate j ω = x}

@[simp]
theorem mem_trialStrictAt_iff {rate : ℝ} {j k : ℕ} {x : ℤ} {ω : ContactGraphicalSample ℤ} :
    ω ∈ trialStrictAt rate j k x ↔
      trialStrict rate j ω ∧ trialTime rate j ω = k ∧ trialPos rate j ω = x := Iff.rfl

theorem mem_trialStrictAt_zero_iff (rate : ℝ) (k : ℕ) (x : ℤ)
    (ω : ContactGraphicalSample ℤ) :
    ω ∈ trialStrictAt rate 0 k x ↔ k = 1 ∧ halfLineRightEdge rate 0 1 0 ω = x := by
  simp only [trialStrictAt, Set.mem_ofPred_eq, trialStrict_zero, true_and, trialTime_zero,
    trialPos_def, Nat.cast_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩

theorem mem_trialStrictAt_succ_iff (rate : ℝ) (j k : ℕ) (x : ℤ)
    (ω : ContactGraphicalSample ℤ) :
    ω ∈ trialStrictAt rate (j + 1) k x ↔
      ∃ s : ℕ, s < k ∧ ∃ y : ℤ, ω ∈ trialStrictAt rate j s y ∧
        (∀ m : ℕ, s < m → m < k → ∃ v : ℤ,
          (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (s : ℝ) y (m : ℝ) v) ∧
        (∀ v : ℤ,
          ¬ (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (s : ℝ) y (k : ℝ) v) ∧
        halfLineRightEdge rate 0 (k : ℝ) 0 ω = x := by
  constructor
  · rintro ⟨hs, hk, hx⟩
    rw [trialStrict_succ_iff] at hs
    have hk_find : @Nat.find _ (Classical.decPred _) hs.2 = k := by
      have : trialTime rate (j + 1) ω =
          nextTrialTime rate (trialTime rate j ω) (trialPos rate j ω) ω := rfl
      rw [nextTrialTime, dite_eq_left hs.2] at this
      exact this.symm.trans hk
    refine ⟨trialTime rate j ω, ?_, trialPos rate j ω, ⟨hs.1, rfl, rfl⟩, ?_, ?_, ?_⟩
    · rw [← hk]; exact (trialTime_lt_succ_iff rate j ω).mpr hs.2
    · intro m hsm hmk
      have hmin := @Nat.find_min _ (Classical.decPred _) hs.2 m (hk_find.symm ▸ hmk)
      by_contra hno
      push Not at hno
      exact hmin ⟨hsm, hno⟩
    · have hspec := (@Nat.find_spec _ (Classical.decPred _) hs.2).2
      rwa [hk_find] at hspec
    · simpa [trialPos_def, hk] using hx
  · rintro ⟨s, hsk, y, ⟨hsj, htj, hpj⟩, hmin, hfail, hx⟩
    have hf : trialFailsAt rate (trialTime rate j ω) (trialPos rate j ω) ω := by
      rw [htj, hpj]; exact ⟨k, hsk, hfail⟩
    have hfind : @Nat.find _ (Classical.decPred _) hf = k := by
      refine le_antisymm ?_ ?_
      · exact @Nat.find_min' _ (Classical.decPred _) hf k
          (by rw [htj, hpj]; exact ⟨hsk, hfail⟩)
      · by_contra hlt
        push Not at hlt
        let m₀ : ℕ := @Nat.find _ (Classical.decPred _) hf
        have hspec : trialTime rate j ω < m₀ ∧ ∀ v : ℤ,
            ¬ (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
              (trialTime rate j ω : ℝ) (trialPos rate j ω) (m₀ : ℝ) v :=
          @Nat.find_spec _ (Classical.decPred _) hf
        rw [htj, hpj] at hspec
        obtain ⟨v, hp⟩ := hmin m₀ hspec.1 hlt
        exact hspec.2 v hp
    have htj1 : trialTime rate (j + 1) ω = k := by
      change nextTrialTime rate (trialTime rate j ω) (trialPos rate j ω) ω = k
      rw [nextTrialTime, dite_eq_left hf, hfind]
    refine ⟨(trialStrict_succ_iff rate j ω).mpr ⟨hsj, hf⟩, htj1, ?_⟩
    rw [trialPos_def, htj1]
    exact hx

/-- Measurability of `trialStrictAt rate j k x`. -/
theorem measurableSet_trialStrictAt (rate : ℝ) (j k : ℕ) (x : ℤ) :
    MeasurableSet (trialStrictAt rate j k x) := by
  induction j generalizing k x with
  | zero =>
    have heq : trialStrictAt rate 0 k x =
        {ω | k = 1} ∩ (halfLineRightEdge rate 0 1 0 ⁻¹' {x}) := by
      ext ω; exact mem_trialStrictAt_zero_iff rate k x ω
    rw [heq]
    exact (MeasurableSet.const _).inter
      (measurable_halfLineRightEdge rate 0 1 0 (measurableSet_singleton x))
  | succ j ih =>
    have heq : trialStrictAt rate (j + 1) k x =
        ⋃ s : ℕ, ⋃ (_ : s < k), ⋃ y : ℤ,
          trialStrictAt rate j s y ∩
          (⋂ m : ℕ, ⋂ (_ : s < m), ⋂ (_ : m < k), ⋃ v : ℤ,
            {ω | (canonicalHarrisEnv rate ω).HasOpenPath
              intLineGraph rate (s : ℝ) y (m : ℝ) v}) ∩
          (⋂ v : ℤ,
            {ω | (canonicalHarrisEnv rate ω).HasOpenPath
              intLineGraph rate (s : ℝ) y (k : ℝ) v}ᶜ) ∩
          (halfLineRightEdge rate 0 (k : ℝ) 0 ⁻¹' {x}) := by
      ext ω
      simp only [mem_trialStrictAt_succ_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, hsk, y, h1, h2, h3, h4⟩
        exact ⟨s, hsk, y, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      · rintro ⟨s, hsk, y, ⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨s, hsk, y, h1, h2, h3, h4⟩
    rw [heq]
    refine MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun y ↦ (((ih s y).inter ?_).inter ?_).inter ?_
    · exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun v ↦
          measurableSet_hasOpenPath intLineGraph rate y v measurable_const measurable_const
    · exact MeasurableSet.iInter fun v ↦
        (measurableSet_hasOpenPath intLineGraph rate y v measurable_const measurable_const).compl
    · exact measurable_halfLineRightEdge rate 0 (k : ℝ) 0 (measurableSet_singleton x)

/-- Truncation invariance of `trialStrictAt rate j k x` on `goodGraphicalSet ℤ` for `k ≤ K`. -/
theorem mem_trialStrictAt_truncateSample_iff {rate : ℝ} (hrate : 0 < rate) {j k K : ℕ}
    (hkK : k ≤ K) (x : ℤ) {ω : ContactGraphicalSample ℤ}
    (hgood : ω ∈ goodGraphicalSet ℤ) :
    truncateSample rate (K : ℝ≥0) ω ∈ trialStrictAt rate j k x ↔
      ω ∈ trialStrictAt rate j k x := by
  induction j generalizing k x with
  | zero =>
    rw [mem_trialStrictAt_zero_iff, mem_trialStrictAt_zero_iff]
    refine and_congr_right fun hk1 ↦ ?_
    subst hk1
    rw [halfLineRightEdge_truncateSample_eq hrate hgood (by simpa using (by exact_mod_cast hkK :
      (1 : ℝ) ≤ (K : ℝ))) 0]
  | succ j ih =>
    rw [mem_trialStrictAt_succ_iff, mem_trialStrictAt_succ_iff]
    refine exists_congr fun s ↦ and_congr_right fun hsk ↦ exists_congr fun y ↦
      and_congr (ih (hsk.le.trans hkK) y) (and_congr ?_ (and_congr ?_ ?_))
    · refine forall₂_congr fun m _ ↦ forall_congr' fun hmk ↦ exists_congr fun v ↦ ?_
      have hmK : (m : ℝ) ≤ ((K : ℝ≥0) : ℝ) := by
        simpa using (by exact_mod_cast (hmk.le.trans hkK) : (m : ℝ) ≤ (K : ℝ))
      exact hasOpenPath_truncateSample_iff hrate hgood hmK
    · refine forall_congr' fun v ↦ not_congr ?_
      have hkK' : (k : ℝ) ≤ ((K : ℝ≥0) : ℝ) := by
        simpa using (by exact_mod_cast hkK : (k : ℝ) ≤ (K : ℝ))
      exact hasOpenPath_truncateSample_iff hrate hgood hkK'
    · have hkK' : (k : ℝ) ≤ ((K : ℝ≥0) : ℝ) := by
        simpa using (by exact_mod_cast hkK : (k : ℝ) ≤ (K : ℝ))
      rw [halfLineRightEdge_truncateSample_eq hrate hgood hkK' 0]

/-- Event that the cluster started from `(0, 0)` first becomes empty at integer time `d ≥ 1`. -/
def extDurEvent (rate : ℝ) (d : ℕ) : Set (ContactGraphicalSample ℤ) :=
  {η | 1 ≤ d ∧
    (∀ m : ℕ, 0 < m → m < d → ∃ v : ℤ,
      (canonicalHarrisEnv rate η).HasOpenPath intLineGraph rate 0 0 (m : ℝ) v) ∧
    (∀ v : ℤ, ¬ (canonicalHarrisEnv rate η).HasOpenPath intLineGraph rate 0 0 (d : ℝ) v)}

@[simp]
theorem mem_extDurEvent_iff {rate : ℝ} {d : ℕ} {η : ContactGraphicalSample ℤ} :
    η ∈ extDurEvent rate d ↔
      1 ≤ d ∧
        (∀ m : ℕ, 0 < m → m < d → ∃ v : ℤ,
          (canonicalHarrisEnv rate η).HasOpenPath intLineGraph rate 0 0 (m : ℝ) v) ∧
        (∀ v : ℤ, ¬ (canonicalHarrisEnv rate η).HasOpenPath
          intLineGraph rate 0 0 (d : ℝ) v) := Iff.rfl

theorem measurableSet_extDurEvent (rate : ℝ) (d : ℕ) : MeasurableSet (extDurEvent rate d) := by
  have heq : extDurEvent rate d =
      {η | 1 ≤ d} ∩
      (⋂ m : ℕ, ⋂ (_ : 0 < m), ⋂ (_ : m < d), ⋃ v : ℤ,
        {η | (canonicalHarrisEnv rate η).HasOpenPath intLineGraph rate 0 0 (m : ℝ) v}) ∩
      (⋂ v : ℤ,
        {η | (canonicalHarrisEnv rate η).HasOpenPath intLineGraph rate 0 0 (d : ℝ) v}ᶜ) := by
    ext η
    simp only [extDurEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  rw [heq]
  exact ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun v ↦
        measurableSet_hasOpenPath intLineGraph rate 0 v measurable_const measurable_const)).inter
    (MeasurableSet.iInter fun v ↦
      (measurableSet_hasOpenPath intLineGraph rate 0 v measurable_const measurable_const).compl)

theorem pairwise_disjoint_extDurEvent (rate : ℝ) :
    Pairwise fun d₁ d₂ ↦ Disjoint (extDurEvent rate d₁) (extDurEvent rate d₂) := by
  intro d₁ d₂ hne
  refine Set.disjoint_left.mpr fun η h1 h2 ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨v, hp⟩ := h2.2.1 d₁ (Nat.lt_of_lt_of_le Nat.zero_lt_one h1.1) hlt
    exact h1.2.2 v hp
  · obtain ⟨v, hp⟩ := h1.2.1 d₂ (Nat.lt_of_lt_of_le Nat.zero_lt_one h2.1) hgt
    exact h2.2.2 v hp

theorem iUnion_extDurEvent_eq_compl_globalSurvival (rate : ℝ) :
    (⋃ d : ℕ, extDurEvent rate d) = (globalSurvivalEvent intLineGraph rate {0})ᶜ := by
  ext η
  simp only [Set.mem_iUnion, Set.mem_compl_iff, mem_globalSurvivalEvent_iff]
  constructor
  · rintro ⟨d, _, _, hfail⟩ hsurv
    obtain ⟨v, u, hu, hp⟩ := hsurv (d : ℝ) (Nat.cast_nonneg d)
    rw [Set.mem_singleton_iff] at hu; subst hu
    exact hfail v hp
  · intro hnsurv
    push Not at hnsurv
    obtain ⟨t, ht, hemp⟩ := hnsurv
    have hex : ∃ m : ℕ, 1 ≤ m ∧ ∀ v : ℤ,
        ¬ (canonicalHarrisEnv rate η).HasOpenPath intLineGraph rate 0 0 (m : ℝ) v := by
      obtain ⟨N, hN⟩ := exists_nat_ge t
      refine ⟨N + 1, Nat.succ_pos N, fun v hp ↦ ?_⟩
      have hN1 : t ≤ ((N + 1 : ℕ) : ℝ) := hN.trans (by exact_mod_cast Nat.le_succ N)
      obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht hN1).mp hp
      exact Set.eq_empty_iff_forall_notMem.mp hemp w ⟨0, Set.mem_singleton 0, hpw⟩
    let d : ℕ := @Nat.find _ (Classical.decPred _) hex
    have hspec := @Nat.find_spec _ (Classical.decPred _) hex
    refine ⟨d, hspec.1, fun m hm0 hmd ↦ ?_, hspec.2⟩
    have hmin := @Nat.find_min _ (Classical.decPred _) hex m hmd
    by_contra hno
    push Not at hno
    exact hmin ⟨hm0, hno⟩

/-- First renewal trial index `j` (or `0` on the null event `¬ trialDone`). -/
def firstRenewIndex (rate : ℝ) (ω : ContactGraphicalSample ℤ) : ℕ :=
  @dite _ (trialDone rate ω) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- First Kuczek renewal epoch `τ₁(ω) : ℕ`. -/
def firstRenewTime (rate : ℝ) (ω : ContactGraphicalSample ℤ) : ℕ :=
  trialTime rate (firstRenewIndex rate ω) ω

/-- First Kuczek renewal spatial position `ξ₁(ω) : ℤ`. -/
def firstRenewPos (rate : ℝ) (ω : ContactGraphicalSample ℤ) : ℤ :=
  trialPos rate (firstRenewIndex rate ω) ω

/-- First Kuczek renewal excursion radius `M₀(ω) : ℕ`. -/
def firstRenewExcursion (rate : ℝ) (ω : ContactGraphicalSample ℤ) : ℕ :=
  excursionUpTo rate (firstRenewTime rate ω) ω

/-- Space-time shift to the first renewal point `(τ₁(ω), ξ₁(ω))`. -/
def firstRenewShift (rate : ℝ) (ω : ContactGraphicalSample ℤ) : ContactGraphicalSample ℤ :=
  spaceTimeShift rate (firstRenewTime rate ω) (firstRenewPos rate ω) ω

/-- Joint first-renewal increment vector `(τ₁(ω), ξ₁(ω), M₀(ω))`. -/
def firstRenewVec (rate : ℝ) (ω : ContactGraphicalSample ℤ) : ℝ × ℤ × ℕ :=
  ((firstRenewTime rate ω : ℝ), firstRenewPos rate ω, firstRenewExcursion rate ω)

@[simp]
theorem firstRenewTime_def (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    firstRenewTime rate ω = trialTime rate (firstRenewIndex rate ω) ω := rfl

@[simp]
theorem firstRenewPos_def (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    firstRenewPos rate ω = trialPos rate (firstRenewIndex rate ω) ω := rfl

@[simp]
theorem firstRenewExcursion_def (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    firstRenewExcursion rate ω = excursionUpTo rate (firstRenewTime rate ω) ω := rfl

@[simp]
theorem firstRenewVec_def (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    firstRenewVec rate ω =
      ((firstRenewTime rate ω : ℝ), firstRenewPos rate ω, firstRenewExcursion rate ω) := rfl

@[simp]
theorem firstRenewShift_def (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    firstRenewShift rate ω =
      spaceTimeShift rate (firstRenewTime rate ω) (firstRenewPos rate ω) ω := rfl

theorem one_le_firstRenewTime (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    1 ≤ firstRenewTime rate ω :=
  one_le_trialTime rate _ ω

theorem firstRenewIndex_eq_of_trialDoneAt {rate : ℝ} {j : ℕ} {ω : ContactGraphicalSample ℤ}
    (h : trialDoneAt rate j ω) : firstRenewIndex rate ω = j := by
  have hd : trialDone rate ω := ⟨j, h⟩
  rw [firstRenewIndex, dite_eq_left hd]
  exact trialDoneAt_unique (@Nat.find_spec _ (Classical.decPred _) hd) h

theorem trialDoneAt_firstRenewIndex {rate : ℝ} {ω : ContactGraphicalSample ℤ}
    (hd : trialDone rate ω) : trialDoneAt rate (firstRenewIndex rate ω) ω := by
  rw [firstRenewIndex, dite_eq_left hd]
  exact @Nat.find_spec _ (Classical.decPred _) hd

private theorem measurableSet_not_trialFailsAt (rate : ℝ) (k : ℕ) (x : ℤ) :
    MeasurableSet {ω | ¬ trialFailsAt rate k x ω} := by
  have heq : {ω | ¬ trialFailsAt rate k x ω} =
      ⋂ m : ℕ, ⋂ (_ : k < m), ⋃ v : ℤ,
        {ω | (canonicalHarrisEnv rate ω).HasOpenPath
          intLineGraph rate (k : ℝ) x (m : ℝ) v} := by
    ext ω
    simp only [trialFailsAt, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    push Not
    rfl
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun v ↦
    measurableSet_hasOpenPath intLineGraph rate x v measurable_const measurable_const

theorem measurableSet_trialDone (rate : ℝ) : MeasurableSet {ω | trialDone rate ω} := by
  have heq : {ω | trialDone rate ω} =
      ⋃ j : ℕ, ⋃ k : ℕ, ⋃ x : ℤ,
        trialStrictAt rate j k x ∩ {ω | ¬ trialFailsAt rate k x ω} := by
    ext ω
    simp only [trialDone, trialDoneAt, trialStrictAt, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨j, hs, hnf⟩
      exact ⟨j, trialTime rate j ω, trialPos rate j ω, ⟨hs, rfl, rfl⟩, hnf⟩
    · rintro ⟨j, k, x, ⟨hs, hk, hx⟩, hnf⟩
      exact ⟨j, hs, by rwa [hk, hx]⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun x ↦
    (measurableSet_trialStrictAt rate j k x).inter (measurableSet_not_trialFailsAt rate k x)

theorem measurable_firstRenewTime (rate : ℝ) : Measurable (firstRenewTime rate) := by
  refine measurable_to_countable_of_preimage_singleton fun k ↦ ?_
  have heq : firstRenewTime rate ⁻¹' {k} =
      (⋃ j : ℕ, ⋃ x : ℤ,
        trialStrictAt rate j k x ∩ {ω | ¬ trialFailsAt rate k x ω}) ∪
      ({ω | trialDone rate ω}ᶜ ∩ {ω | k = 1}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro hk
      by_cases hd : trialDone rate ω
      · left
        have hda := trialDoneAt_firstRenewIndex hd
        refine ⟨firstRenewIndex rate ω, firstRenewPos rate ω, ⟨hda.1, hk, rfl⟩, ?_⟩
        have hnf : ¬ trialFailsAt rate (firstRenewTime rate ω) (firstRenewPos rate ω) ω := hda.2
        rwa [hk] at hnf
      · right
        have hi0 : firstRenewIndex rate ω = 0 := dite_eq_right hd
        rw [firstRenewTime, hi0, trialTime_zero] at hk
        exact ⟨hd, hk.symm⟩
    · rintro (⟨j, x, ⟨hs, htj, hpj⟩, hnf⟩ | ⟨hnd, rfl⟩)
      · have hda : trialDoneAt rate j ω := ⟨hs, by rwa [htj, hpj]⟩
        rw [firstRenewTime, firstRenewIndex_eq_of_trialDoneAt hda, htj]
      · have hi0 : firstRenewIndex rate ω = 0 := dite_eq_right hnd
        rw [firstRenewTime, hi0, trialTime_zero]
  rw [heq]
  exact (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun x ↦
    (measurableSet_trialStrictAt rate j k x).inter (measurableSet_not_trialFailsAt rate k x)).union
    ((measurableSet_trialDone rate).compl.inter (MeasurableSet.const _))

theorem measurable_firstRenewPos (rate : ℝ) : Measurable (firstRenewPos rate) := by
  refine measurable_to_countable_of_preimage_singleton fun x ↦ ?_
  have heq : firstRenewPos rate ⁻¹' {x} =
      (⋃ j : ℕ, ⋃ k : ℕ,
        trialStrictAt rate j k x ∩ {ω | ¬ trialFailsAt rate k x ω}) ∪
      ({ω | trialDone rate ω}ᶜ ∩ (halfLineRightEdge rate 0 1 0 ⁻¹' {x})) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      by_cases hd : trialDone rate ω
      · left
        have hda := trialDoneAt_firstRenewIndex hd
        refine ⟨firstRenewIndex rate ω, firstRenewTime rate ω, ⟨hda.1, rfl, hx⟩, ?_⟩
        have hnf : ¬ trialFailsAt rate (firstRenewTime rate ω) (firstRenewPos rate ω) ω := hda.2
        rwa [hx] at hnf
      · right
        have hi0 : firstRenewIndex rate ω = 0 := dite_eq_right hd
        rw [firstRenewPos, hi0, trialPos_def, trialTime_zero, Nat.cast_one] at hx
        exact ⟨hd, hx⟩
    · rintro (⟨j, k, ⟨hs, htj, hpj⟩, hnf⟩ | ⟨hnd, hx⟩)
      · have hda : trialDoneAt rate j ω := ⟨hs, by rwa [htj, hpj]⟩
        rw [firstRenewPos, firstRenewIndex_eq_of_trialDoneAt hda, hpj]
      · have hi0 : firstRenewIndex rate ω = 0 := dite_eq_right hnd
        rw [firstRenewPos, hi0, trialPos_def, trialTime_zero, Nat.cast_one]
        exact hx
  rw [heq]
  exact (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦
    (measurableSet_trialStrictAt rate j k x).inter (measurableSet_not_trialFailsAt rate k x)).union
    ((measurableSet_trialDone rate).compl.inter
      (measurable_halfLineRightEdge rate 0 1 0 (measurableSet_singleton x)))

theorem measurable_firstRenewExcursion (rate : ℝ) : Measurable (firstRenewExcursion rate) := by
  refine measurable_to_countable_of_preimage_singleton fun m ↦ ?_
  have heq : firstRenewExcursion rate ⁻¹' {m} =
      ⋃ k : ℕ, (firstRenewTime rate ⁻¹' {k}) ∩ (excursionUpTo rate k ⁻¹' {m}) := by
    ext ω
    simp [firstRenewExcursion]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (measurable_firstRenewTime rate (measurableSet_singleton k)).inter
      (measurable_excursionUpTo rate k (measurableSet_singleton m))

theorem measurable_firstRenewVec (rate : ℝ) : Measurable (firstRenewVec rate) :=
  ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
    (measurable_firstRenewTime rate)).prodMk
    ((measurable_firstRenewPos rate).prodMk (measurable_firstRenewExcursion rate))

theorem measurable_firstRenewShift (rate : ℝ) : Measurable (firstRenewShift rate) := by
  intro E hE
  have heq : firstRenewShift rate ⁻¹' E =
      ⋃ k : ℕ, ⋃ x : ℤ,
        (firstRenewTime rate ⁻¹' {k}) ∩ (firstRenewPos rate ⁻¹' {x}) ∩
          (spaceTimeShift rate k x ⁻¹' E) := by
    ext ω
    simp [firstRenewShift_def]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun x ↦
    ((measurable_firstRenewTime rate (measurableSet_singleton k)).inter
      (measurable_firstRenewPos rate (measurableSet_singleton x))).inter
      (measurable_spaceTimeShift rate k x hE)

/-- Pre-renewal base event determined solely by the graphical realization up to time `k`. -/
def renewBaseEvent (rate : ℝ) (k : ℕ) (x : ℤ) (m : ℕ) : Set (ContactGraphicalSample ℤ) :=
  (⋃ j : ℕ, trialStrictAt rate j k x) ∩
    {ω | (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 0 (k : ℝ) x} ∩
    (excursionUpTo rate k ⁻¹' {m})

@[simp]
theorem mem_renewBaseEvent_iff {rate : ℝ} {k : ℕ} {x : ℤ} {m : ℕ}
    {ω : ContactGraphicalSample ℤ} :
    ω ∈ renewBaseEvent rate k x m ↔
      (∃ j : ℕ, ω ∈ trialStrictAt rate j k x) ∧
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 0 (k : ℝ) x ∧
        excursionUpTo rate k ω = m := by
  simp [renewBaseEvent, and_assoc]

theorem measurableSet_renewBaseEvent (rate : ℝ) (k : ℕ) (x : ℤ) (m : ℕ) :
    MeasurableSet (renewBaseEvent rate k x m) :=
  ((MeasurableSet.iUnion fun j ↦ measurableSet_trialStrictAt rate j k x).inter
    (measurableSet_hasOpenPath intLineGraph rate 0 x measurable_const measurable_const)).inter
    (measurable_excursionUpTo rate k (measurableSet_singleton m))

theorem mem_renewBaseEvent_truncateSample_iff {rate : ℝ} (hrate : 0 < rate) {k : ℕ} {x : ℤ}
    {m : ℕ} {ω : ContactGraphicalSample ℤ} (hgood : ω ∈ goodGraphicalSet ℤ) :
    truncateSample rate (k : ℝ≥0) ω ∈ renewBaseEvent rate k x m ↔
      ω ∈ renewBaseEvent rate k x m := by
  simp only [mem_renewBaseEvent_iff]
  refine and_congr (exists_congr fun j ↦
    mem_trialStrictAt_truncateSample_iff hrate le_rfl x hgood) (and_congr ?_ ?_)
  · exact hasOpenPath_truncateSample_iff hrate hgood (by simp)
  · rw [excursionUpTo_truncateSample_eq hrate le_rfl hgood]

end TrialSequence

end ProbabilityTheory

end
