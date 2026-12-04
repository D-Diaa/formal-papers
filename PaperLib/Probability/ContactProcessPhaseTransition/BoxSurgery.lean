module

public import PaperLib.Probability.ContactProcessPhaseTransition.BoxOccupation

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Finite-Box Events, Time Grids, and Killing Surgery

This module establishes the finite-box event framework and killing/surgery lemma for the
Bezuidenhout–Grimmett (1990) renormalization on `SimpleGraph.intLatticeGraph d` ($d \ge 1$):

* `boxTopEvent`, `boxTopProb`, `boxSideFaces`, `boxSideEvent`, `boxSideProb`: top and side
  renormalization events inside `boxSubgraph d (L + 2 * n + 1)`.
* `diffsFrom`, `add_cumulativeTimes_diffsFrom`, `boxMultiExpect_indicator_eq_measureReal`: finite
  time-grid machinery connecting `contactMultiExpect` on the induced box graph to
  `contactGraphicalMeasure`.
* `ae_pastTruncStream_arrivals_iff`, `hasFiniteBoxArrivals_of_pastTrunc`,
  `measurableSet_hasFiniteBoxArrivals`: past-truncation arrival equivalence and measurability.
* `exists_box_lowCount_lt`: large-`(L₁, T₁)` killing/surgery bound showing that global survival
  with simultaneously small top cardinality and small boundary occupation has arbitrarily small
  probability.
-/

open Combinatorics.Grid Finset Filter MeasureTheory Measure SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

@[expose] public section

noncomputable section

/-! ### Top/Side Box Events and Finite Time-Grid Helpers -/

section BoxEvents

/-- Top renormalization event: at time `T`, some `n`-ball centered in `intLInfBall 0 L` is fully
infected inside `boxSubgraph d (L + 2 * n + 1)` starting from `intLInfBall 0 n`. -/
def boxTopEvent (d n L : ℕ) (rate T : ℝ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
  {ω | ∃ z ∈ intLInfBall (0 : Fin d → ℤ) L,
    (intLInfBall z n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (L + 2 * n + 1)) rate
        (intLInfBall (0 : Fin d → ℤ) n : Set _) T}

/-- Probability of `boxTopEvent d n L rate T`. -/
def boxTopProb (d n L : ℕ) (rate T : ℝ) : ℝ :=
  (contactGraphicalMeasure (Fin d → ℤ)).real (boxTopEvent d n L rate T)

/-- Membership characterization for `boxTopEvent`. -/
theorem mem_boxTopEvent {d n L : ℕ} {rate T : ℝ} {ω : ContactGraphicalSample (Fin d → ℤ)} :
    ω ∈ boxTopEvent d n L rate T ↔
      ∃ z ∈ intLInfBall (0 : Fin d → ℤ) L,
        (intLInfBall z n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (L + 2 * n + 1)) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _) T := Iff.rfl

/-- Definitional expansion of `boxTopProb`. -/
theorem boxTopProb_def (d n L : ℕ) (rate T : ℝ) :
    boxTopProb d n L rate T =
      (contactGraphicalMeasure (Fin d → ℤ)).real (boxTopEvent d n L rate T) := rfl

/-- Side-face centers for outward `n`-balls around `intLInfBall 0 L`: vertices with one coordinate
at `±(L + n + 1)` and all other coordinates in `[-L, L]`. -/
def boxSideFaces (d n L : ℕ) : Finset (Fin d → ℤ) :=
  (intLInfBall (0 : Fin d → ℤ) (L + n + 1)).filter fun z ↦
    ∃ i : Fin d, (z i).natAbs = L + n + 1 ∧ ∀ j : Fin d, j ≠ i → (z j).natAbs ≤ L

/-- Membership characterization for `boxSideFaces`. -/
@[simp] theorem mem_boxSideFaces {d n L : ℕ} {z : Fin d → ℤ} :
    z ∈ boxSideFaces d n L ↔
      ∃ i : Fin d, (z i).natAbs = L + n + 1 ∧ ∀ j : Fin d, j ≠ i → (z j).natAbs ≤ L := by
  simp only [boxSideFaces, Finset.mem_filter, mem_intLInfBall, intLInfDist_le_iff,
    Pi.zero_apply, zero_sub, Int.natAbs_neg, and_iff_right_iff_imp]
  rintro ⟨i, hi, hrest⟩ j
  by_cases hj : j = i
  · subst hj; omega
  · have := hrest j hj; omega

/-- Every `outwardCenter hd n L u` for `u ∈ boxBoundary d L` (`1 ≤ L`) belongs to
`boxSideFaces d n L`. -/
theorem outwardCenter_mem_boxSideFaces {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {u : Fin d → ℤ} (hu : u ∈ boxBoundary d L) :
    outwardCenter hd n L u ∈ boxSideFaces d n L := by
  rw [mem_boxSideFaces]
  have hf := outwardCenter_face hd n hL hu
  refine ⟨boundaryAxis hd L u, ?_, hf.2⟩
  rw [hf.1]
  rcases boundarySign_eq_one_or_neg_one hd L u with hs | hs <;>
    rw [hs] <;> simp only [one_mul, neg_one_mul, Int.natAbs_neg, Int.natAbs_natCast]

/-- Every `n`-ball centered in `boxSideFaces d n L` lies inside `intLInfBall 0 (L + 2 * n + 1)`. -/
theorem intLInfBall_subset_bigBall_of_mem_boxSideFaces {d n L : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ boxSideFaces d n L) :
    intLInfBall z n ⊆ intLInfBall (0 : Fin d → ℤ) (L + 2 * n + 1) := by
  intro v hv
  have hz_ball : intLInfDist 0 z ≤ L + n + 1 := mem_intLInfBall.mp (Finset.mem_filter.mp hz).1
  have hv_z : intLInfDist z v ≤ n := mem_intLInfBall.mp hv
  exact mem_intLInfBall.mpr ((intLInfDist_triangle 0 z v).trans (by omega))

/-- Every `n`-ball centered in `intLInfBall 0 L` lies inside `intLInfBall 0 (L + 2 * n + 1)`. -/
theorem intLInfBall_subset_bigBall_of_mem_ball {d n L : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ intLInfBall (0 : Fin d → ℤ) L) :
    intLInfBall z n ⊆ intLInfBall (0 : Fin d → ℤ) (L + 2 * n + 1) := by
  intro v hv
  have hz_ball : intLInfDist 0 z ≤ L := mem_intLInfBall.mp hz
  have hv_z : intLInfDist z v ≤ n := mem_intLInfBall.mp hv
  exact mem_intLInfBall.mpr ((intLInfDist_triangle 0 z v).trans (by omega))

/-- Side renormalization event: at some integer time `k + 2` (`k < ⌈T⌉₊`), some outward `n`-ball
centered in `boxSideFaces d n L` is fully infected inside `boxSubgraph d (L + 2 * n + 1)`. -/
def boxSideEvent (d n L : ℕ) (rate T : ℝ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
  {ω | ∃ k ∈ Finset.range ⌈T⌉₊, ∃ z ∈ boxSideFaces d n L,
    (intLInfBall z n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (L + 2 * n + 1)) rate
        (intLInfBall (0 : Fin d → ℤ) n : Set _) ((k : ℝ) + 2)}

/-- Probability of `boxSideEvent d n L rate T`. -/
def boxSideProb (d n L : ℕ) (rate T : ℝ) : ℝ :=
  (contactGraphicalMeasure (Fin d → ℤ)).real (boxSideEvent d n L rate T)

/-- Membership characterization for `boxSideEvent`. -/
theorem mem_boxSideEvent {d n L : ℕ} {rate T : ℝ} {ω : ContactGraphicalSample (Fin d → ℤ)} :
    ω ∈ boxSideEvent d n L rate T ↔
      ∃ k ∈ Finset.range ⌈T⌉₊, ∃ z ∈ boxSideFaces d n L,
        (intLInfBall z n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (L + 2 * n + 1)) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _) ((k : ℝ) + 2) := Iff.rfl

/-- Definitional expansion of `boxSideProb`. -/
theorem boxSideProb_def (d n L : ℕ) (rate T : ℝ) :
    boxSideProb d n L rate T =
      (contactGraphicalMeasure (Fin d → ℤ)).real (boxSideEvent d n L rate T) := rfl

/-- Measurability of `boxTopEvent`. -/
theorem measurableSet_boxTopEvent (d n L : ℕ) (rate T : ℝ) :
    MeasurableSet (boxTopEvent d n L rate T) := by
  have heq : boxTopEvent d n L rate T =
      ⋃ z ∈ (intLInfBall (0 : Fin d → ℤ) L : Set (Fin d → ℤ)),
        ⋂ v ∈ (intLInfBall z n : Set (Fin d → ℤ)),
          {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (L + 2 * n + 1)) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _) T} := by
    ext ω; simp [boxTopEvent, Set.subset_def]
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun z _ ↦
    MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
      measurableSet_mem_infectedSet (boxSubgraph d (L + 2 * n + 1)) rate _ v measurable_const

/-- Measurability of `boxSideEvent`. -/
theorem measurableSet_boxSideEvent (d n L : ℕ) (rate T : ℝ) :
    MeasurableSet (boxSideEvent d n L rate T) := by
  have heq : boxSideEvent d n L rate T =
      ⋃ k ∈ (Finset.range ⌈T⌉₊ : Set ℕ),
        ⋃ z ∈ (boxSideFaces d n L : Set (Fin d → ℤ)),
          ⋂ v ∈ (intLInfBall z n : Set (Fin d → ℤ)),
            {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (L + 2 * n + 1)) rate
              (intLInfBall (0 : Fin d → ℤ) n : Set _) ((k : ℝ) + 2)} := by
    ext ω; simp [boxSideEvent, Set.subset_def]
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.range ⌈T⌉₊)) fun k _ ↦
    MeasurableSet.biUnion (Finset.countable_toSet (boxSideFaces d n L)) fun z _ ↦
      MeasurableSet.biInter (Finset.countable_toSet (intLInfBall z n)) fun v _ ↦
        measurableSet_mem_infectedSet (boxSubgraph d (L + 2 * n + 1)) rate _ v measurable_const

/-- Successive differences of a sorted list starting from `prev`. -/
def diffsFrom (prev : ℝ) : List ℝ → List ℝ
  | [] => []
  | x :: rest => (x - prev) :: diffsFrom x rest

/-- Length of `diffsFrom prev l` equals `l.length`. -/
@[simp] theorem diffsFrom_length (prev : ℝ) : ∀ l : List ℝ, (diffsFrom prev l).length = l.length
  | [] => rfl
  | _ :: rest => by simp [diffsFrom, diffsFrom_length _ rest]

/-- All increments in `diffsFrom prev l` are nonnegative when `l` is sorted and bounded below by
`prev`. -/
theorem diffsFrom_nonneg :
    ∀ {prev : ℝ} {l : List ℝ}, l.Pairwise (· ≤ ·) → (∀ x ∈ l, prev ≤ x) →
      ∀ Δ ∈ diffsFrom prev l, 0 ≤ Δ
  | _, [], _, _, _, h => by simp [diffsFrom] at h
  | prev, x :: rest, hl, hprev, Δ, hΔ => by
    have hpw := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hΔ with rfl | hrest
    · exact sub_nonneg.mpr (hprev x (List.mem_cons_self ..))
    · exact diffsFrom_nonneg hpw.2 hpw.1 Δ hrest

/-- Cumulative sums of `diffsFrom prev l` shift `prev` to the exact entries of `l`. -/
theorem add_cumulativeTimes_diffsFrom :
    ∀ (prev : ℝ) (l : List ℝ) (i : Fin (diffsFrom prev l).length),
      prev + cumulativeTimes (diffsFrom prev l) i = l[i.1]'(by simpa using i.2)
  | _, [], i => i.elim0
  | prev, x :: rest, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [diffsFrom, cumulativeTimes_cons]
    · simp only [diffsFrom, cumulativeTimes_cons, Fin.cons_succ]
      have ih := add_cumulativeTimes_diffsFrom x rest j
      have hcast : (x :: rest)[j.succ.1]'(by simpa using j.succ.2) =
          rest[j.1]'(by simpa using j.2) := rfl
      rw [hcast]
      linarith

/-- Infected vertices inside `boxSubgraph d R` viewed as a finite subset of the subtype
`↥(intLInfBall 0 R : Set (Fin d → ℤ))`. -/
def boxInducedInfected {d : ℕ} (n R : ℕ) (rate t : ℝ)
    (ω : ContactGraphicalSample (Fin d → ℤ)) :
    Finset ↥(intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ)) :=
  (intLInfBall (0 : Fin d → ℤ) R).attach.filter fun v ↦
    @decide (v.1 ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d R) rate
      (intLInfBall (0 : Fin d → ℤ) n : Set _) t) (Classical.propDecidable _)

/-- Membership characterization for `boxInducedInfected`. -/
@[simp] theorem mem_boxInducedInfected {d n R : ℕ} {rate t : ℝ}
    {ω : ContactGraphicalSample (Fin d → ℤ)}
    {v : ↥(intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ))} :
    v ∈ boxInducedInfected n R rate t ω ↔
      v.1 ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d R) rate
        (intLInfBall (0 : Fin d → ℤ) n : Set _) t := by
  simp only [boxInducedInfected, Finset.mem_filter, decide_eq_true_iff, and_iff_right_iff_imp]
  intro _
  exact Finset.mem_attach _ v

/-- Initial `n`-ball embedded into `Finset ↥(intLInfBall 0 R : Set (Fin d → ℤ))`. -/
def boxInducedInit {d n R : ℕ} (hnR : n ≤ R) :
    Finset ↥(intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ)) :=
  (intLInfBall (0 : Fin d → ℤ) n).attach.map
    ⟨fun x ↦ ⟨x.1, mem_intLInfBall.mpr ((mem_intLInfBall.mp x.2).trans hnR)⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩

/-- Membership characterization for `boxInducedInit`. -/
theorem mem_boxInducedInit {d n R : ℕ} (hnR : n ≤ R)
    (v : ↥(intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ))) :
    v ∈ boxInducedInit hnR ↔ v.1 ∈ intLInfBall (0 : Fin d → ℤ) n := by
  simp only [boxInducedInit, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hv ↦ ⟨v.1, hv, rfl⟩⟩

/-- On `boxSubgraph d R` with `n ≤ R`, `contactMultiExpect` of a boolean indicator on the induced
finite graph equals the graphical probability of the corresponding `boxSubgraph` event. -/
theorem boxMultiExpect_indicator_eq_measureReal {d : ℕ} {n R : ℕ} (hnR : n ≤ R)
    {rate : ℝ} (hr : 0 ≤ rate) (Δs : List ℝ) (hΔs : ∀ Δ ∈ Δs, 0 ≤ Δ)
    (P : (Fin Δs.length → Finset ↥(intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ))) → Prop)
    [DecidablePred P] :
    contactMultiExpect ((intLatticeGraph d).induce (intLInfBall (0 : Fin d → ℤ) R : Set _))
        rate Δs (fun x ↦ if P x then (1 : ℝ) else 0) (boxInducedInit hnR) =
      (contactGraphicalMeasure (Fin d → ℤ)).real
        {ω | P (fun i ↦ boxInducedInfected n R rate (cumulativeTimes Δs i) ω)} := by
  classical
  let B : Finset (Fin d → ℤ) := intLInfBall (0 : Fin d → ℤ) R
  let H : SimpleGraph ↥(B : Set (Fin d → ℤ)) := (intLatticeGraph d).induce (B : Set _)
  let ξ₀ : Finset ↥(B : Set (Fin d → ℤ)) := boxInducedInit hnR
  let f : ContactGraphicalSample (Fin d → ℤ) → ContactGraphicalSample ↥(B : Set (Fin d → ℤ)) :=
    comapGraphicalSample (Subtype.val : ↥(B : Set (Fin d → ℤ)) → (Fin d → ℤ))
  have hmp : MeasurePreserving f (contactGraphicalMeasure (Fin d → ℤ))
      (contactGraphicalMeasure ↥(B : Set (Fin d → ℤ))) :=
    measurePreserving_comapGraphicalSample Subtype.val_injective
  let E_B : Set (ContactGraphicalSample ↥(B : Set (Fin d → ℤ))) :=
    {ωB | P (fun i ↦ graphInfectedFinset H rate ξ₀ (cumulativeTimes Δs i) ωB)}
  have hE_B_meas : MeasurableSet E_B := by
    let g : ContactGraphicalSample ↥(B : Set (Fin d → ℤ)) →
        (Fin Δs.length → Finset ↥(B : Set (Fin d → ℤ))) :=
      fun ωB i ↦ graphInfectedFinset H rate ξ₀ (cumulativeTimes Δs i) ωB
    have hg : Measurable g :=
      measurable_pi_iff.mpr fun i ↦ measurable_graphInfectedFinset H rate ξ₀ (cumulativeTimes Δs i)
    exact hg (MeasurableSet.of_discrete (s := {x | P x}))
  have hEq_int : contactMultiExpect H rate Δs (fun x ↦ if P x then (1 : ℝ) else 0) ξ₀ =
      (contactGraphicalMeasure ↥(B : Set (Fin d → ℤ))).real E_B := by
    rw [← integral_contactMultiExpect_eq H hr Δs hΔs _ ξ₀]
    have hfun : (fun ωB ↦ if P (fun i ↦ graphInfectedFinset H rate ξ₀ (cumulativeTimes Δs i) ωB)
        then (1 : ℝ) else 0) =
        E_B.indicator (1 : ContactGraphicalSample ↥(B : Set (Fin d → ℤ)) → ℝ) := by
      ext ωB
      by_cases h : P (fun i ↦ graphInfectedFinset H rate ξ₀ (cumulativeTimes Δs i) ωB) <;>
        simp [E_B, Set.indicator, h]
    rw [hfun, integral_indicator_one hE_B_meas]
  have hfin_eq (ω : ContactGraphicalSample (Fin d → ℤ)) (t : ℝ) :
      graphInfectedFinset H rate ξ₀ t (f ω) = boxInducedInfected n R rate t ω := by
    ext v
    rw [mem_graphInfectedFinset, mem_boxInducedInfected, HarrisEnv.mem_infectedSet]
    constructor
    · rintro ⟨u, hu, hp⟩
      have hu0 : u.1 ∈ intLInfBall (0 : Fin d → ℤ) n :=
        (mem_boxInducedInit hnR u).mp (Finset.mem_coe.mp hu)
      exact ⟨u.1, Finset.mem_coe.mpr hu0,
        (hasOpenPath_boxSubgraph_iff_induce u.2 v.2).mpr hp⟩
    · rintro ⟨u0, hu0, hp⟩
      have hu0_ball : u0 ∈ intLInfBall (0 : Fin d → ℤ) n := Finset.mem_coe.mp hu0
      have huB : u0 ∈ B := mem_intLInfBall.mpr ((mem_intLInfBall.mp hu0_ball).trans hnR)
      exact ⟨⟨u0, huB⟩, Finset.mem_coe.mpr ((mem_boxInducedInit hnR ⟨u0, huB⟩).mpr hu0_ball),
        (hasOpenPath_boxSubgraph_iff_induce huB v.2).mp hp⟩
  have hpre : f ⁻¹' E_B =
      {ω | P (fun i ↦ boxInducedInfected n R rate (cumulativeTimes Δs i) ω)} := by
    ext ω
    simp only [Set.mem_preimage, E_B, Set.mem_ofPred_eq]
    have hfun : (fun i ↦ graphInfectedFinset H rate ξ₀ (cumulativeTimes Δs i) (f ω)) =
        (fun i ↦ boxInducedInfected n R rate (cumulativeTimes Δs i) ω) :=
      funext fun i ↦ hfin_eq ω (cumulativeTimes Δs i)
    rw [hfun]
  rw [hEq_int, measureReal_def, ← hmp.measure_preimage hE_B_meas.nullMeasurableSet, hpre,
    ← measureReal_def]

end BoxEvents

/-! ### Past-Truncation Arrival Equivalence and Killing Surgery -/

section KillingSurgery

private lemma arrival_streamGapNNReal_coe (n : ℕ) (w : ℕ → ℝ) :
    (arrival streamGapNNReal n w : ℝ) = streamPartialSum n w := by
  induction n with
  | zero => simp [arrival_def]
  | succ n ih =>
    rw [arrival_def, Finset.sum_range_succ, NNReal.coe_add, ← arrival_def, ih,
      streamPartialSum_succ]
    exact congrArg (streamPartialSum n w + ·) (Real.coe_toNNReal' (w n))

/-- Almost surely under `poissonStreamMeasure`, arrivals in `[0, T]` of a rate-`rate` stream agree
with those of `pastTruncStream (Real.toNNReal rate * Real.toNNReal T)`. -/
theorem ae_pastTruncStream_arrivals_iff {rate T : ℝ} (hr : 0 < rate) (hT : 0 ≤ T) :
    ∀ᵐ w ∂poissonStreamMeasure, ∀ τ : ℝ, τ ≤ T →
      ((∃ k : ℕ, streamArrival rate k
          (pastTruncStream (Real.toNNReal rate * Real.toNNReal T) w) = τ) ↔
        (∃ k : ℕ, streamArrival rate k w = τ)) := by
  let u : ℝ≥0 := Real.toNNReal rate * Real.toNNReal T
  have hu_coe : (u : ℝ) = rate * T := by
    simp only [u, NNReal.coe_mul, Real.coe_toNNReal rate hr.le, Real.coe_toNNReal T hT]
  filter_upwards [ae_streamPartialSum_unbounded] with w hw τ hτ
  have hnonexp : Tendsto (fun n ↦ arrival streamGapNNReal n w) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    obtain ⟨N, hN⟩ := hw (M : ℝ)
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
    rw [← NNReal.coe_le_coe, arrival_streamGapNNReal_coe]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact (hN k (by omega)).le
  let N := renewalCountNat streamGapNNReal u w
  have hsum_le (k : ℕ) (hk : k ≤ N) :
      streamPartialSum k (pastTruncStream u w) = streamPartialSum k w := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < N := hk
      rw [streamPartialSum_succ, streamPartialSum_succ, ih (Nat.le_of_lt hklt)]
      simp only [pastTruncStream_def, N, hklt, ↓reduceIte, max_eq_left (le_max_right _ _)]
  have hsum_gt (k : ℕ) (hk : N ≤ k) : (u : ℝ) < streamPartialSum (k + 1) (pastTruncStream u w) := by
    have hstep : (u : ℝ) + 1 ≤ streamPartialSum (N + 1) (pastTruncStream u w) := by
      rw [streamPartialSum_succ]
      have h1 : 0 ≤ streamPartialSum N (pastTruncStream u w) := streamPartialSum_nonneg _ _
      have h2 : pastTruncStream u w N = (u : ℝ) + 1 := by simp [pastTruncStream_def, N]
      rw [h2, max_eq_left (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
      linarith
    have hmono := monotone_streamPartialSum (pastTruncStream u w) (Nat.succ_le_succ hk)
    linarith
  have hmul : ∀ w' : ℕ → ℝ, (∃ k : ℕ, streamArrival rate k w' = τ) ↔
      (∃ k : ℕ, streamPartialSum (k + 1) w' = rate * τ) := fun w' ↦
    exists_congr fun k ↦ by simp [streamArrival_def, hr, div_eq_iff hr.ne', mul_comm]
  rw [hmul, hmul]
  have hle_u : rate * τ ≤ (u : ℝ) := by rw [hu_coe]; exact mul_le_mul_of_nonneg_left hτ hr.le
  constructor
  · rintro ⟨k, hk⟩
    by_cases hlt : k < N
    · exact ⟨k, (hsum_le (k + 1) hlt).symm.trans hk⟩
    · exfalso; linarith [hsum_gt k (not_lt.mp hlt)]
  · rintro ⟨k, hk⟩
    have hlt : k < N := by
      by_contra hge
      have hlt_u : (u : ℝ) < (arrival streamGapNNReal (N + 1) w : ℝ) :=
        NNReal.coe_lt_coe.mpr (lt_arrival_renewalCountNat_succ hnonexp u)
      rw [arrival_streamGapNNReal_coe] at hlt_u
      have hmono := monotone_streamPartialSum w (Nat.succ_le_succ (not_lt.mp hge))
      linarith
    exact ⟨k, (hsum_le (k + 1) hlt).trans hk⟩

/-- Every `pastTruncSample rate T ω` (extended arbitrarily outside `ballStreams 0 L`) has finite
box arrivals on `[0, T]` whenever `0 < rate` and `0 ≤ T`. -/
theorem hasFiniteBoxArrivals_of_pastTrunc {d L : ℕ} {rate T : ℝ} (hr : 0 < rate) (hT : 0 ≤ T)
    (ω : ContactGraphicalSample (Fin d → ℤ)) (η : ContactGraphicalSample (Fin d → ℤ))
    (hagree : ∀ idx ∈ ballStreams (0 : Fin d → ℤ) L, η idx = pastTruncSample rate T ω idx) :
    HasFiniteBoxArrivals d L rate T η := by
  have hgt (u : ℝ≥0) (w : ℕ → ℝ) :
      ∃ N : ℕ, ∀ k ≥ N, (u : ℝ) < streamPartialSum (k + 1) (pastTruncStream u w) := by
    let N := renewalCountNat streamGapNNReal u w
    refine ⟨N, fun k hk ↦ ?_⟩
    have hstep : (u : ℝ) + 1 ≤ streamPartialSum (N + 1) (pastTruncStream u w) := by
      rw [streamPartialSum_succ]
      have h1 : 0 ≤ streamPartialSum N (pastTruncStream u w) := streamPartialSum_nonneg _ _
      have h2 : pastTruncStream u w N = (u : ℝ) + 1 := by simp [pastTruncStream_def, N]
      rw [h2, max_eq_left (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
      linarith
    have hmono := monotone_streamPartialSum (pastTruncStream u w) (Nat.succ_le_succ hk)
    linarith
  refine ⟨fun v hv ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hgt (1 * Real.toNNReal T) (ω (.inl v))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [recoveryArrival_def, hagree (.inl v) (mem_ballStreams.mpr hv), pastTruncSample_def,
      streamClockRate_inl, streamArrival_def]
    simp only [one_pos, ↓reduceIte, div_one]
    have h1 := hN k hk
    simpa only [one_mul, Real.coe_toNNReal T hT] using h1
  · obtain ⟨N, hN⟩ := hgt (Real.toNNReal rate * Real.toNNReal T) (ω (.inr (x, y)))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [hagree (.inr (x, y)) (mem_ballStreams.mpr ⟨hx, hy⟩), pastTruncSample_def,
      streamClockRate_inr, streamArrival_def]
    simp only [hr, ↓reduceIte, lt_div_iff₀ hr]
    have h1 := hN k hk
    rw [NNReal.coe_mul, Real.coe_toNNReal rate hr.le, Real.coe_toNNReal T hT] at h1
    linarith

/-- If a realization `ω'` has no active outward arrow from `boxBoundary d L` during `[0, T]` while
its source vertex is in `boxInfected`, then any open path in `intLatticeGraph d` from `B(0, n)`
staying in `[0, T]` remains inside `boxSubgraph d L`. -/
private lemma hasOpenPath_boxSubgraph_of_no_outArrow {d n L : ℕ} (hnL : n ≤ L)
    {rate T : ℝ} {ω' : ContactGraphicalSample (Fin d → ℤ)}
    (hno : ∀ a ∈ boxBoundary d L, ∀ b ∈ intLatticeNeighbors a,
      b ∉ intLInfBall (0 : Fin d → ℤ) L → ∀ k : ℕ,
        streamArrival rate k (ω' (.inr (a, b))) ≤ T →
        a ∉ (canonicalHarrisEnv rate ω').infectedSet (boxSubgraph d L) rate
          (intLInfBall (0 : Fin d → ℤ) n : Set _) (streamArrival rate k (ω' (.inr (a, b)))))
    {s₁ s₂ : ℝ} {x y : Fin d → ℤ}
    (hp : (canonicalHarrisEnv rate ω').HasOpenPath (intLatticeGraph d) rate s₁ x s₂ y)
    (hs₂ : s₂ ≤ T)
    (hx : x ∈ (canonicalHarrisEnv rate ω').infectedSet (boxSubgraph d L) rate
      (intLInfBall (0 : Fin d → ℤ) n : Set _) s₁) :
    y ∈ (canonicalHarrisEnv rate ω').infectedSet (boxSubgraph d L) rate
      (intLInfBall (0 : Fin d → ℤ) n : Set _) s₂ := by
  induction hp with
  | @residence r₁ r₂ u hle hf =>
    obtain ⟨u0, hu0, hpu⟩ := (HarrisEnv.mem_infectedSet ..).mp hx
    exact (HarrisEnv.mem_infectedSet ..).mpr ⟨u0, hu0, hpu.trans (.residence hle hf)⟩
  | @arrowStep r₁ m r₂ u w v hsm hmt hf ha hrest ih =>
    obtain ⟨u0, hu0, hpu⟩ := (HarrisEnv.mem_infectedSet ..).mp hx
    have hu_m : u ∈ (canonicalHarrisEnv rate ω').infectedSet (boxSubgraph d L) rate
        (intLInfBall (0 : Fin d → ℤ) n : Set _) m :=
      (HarrisEnv.mem_infectedSet ..).mpr ⟨u0, hu0, hpu.trans (.residence hsm hf)⟩
    have hu_ball : u ∈ intLInfBall (0 : Fin d → ℤ) L :=
      hasOpenPath_boxSubgraph_mem_ball
        (mem_intLInfBall.mpr ((mem_intLInfBall.mp (Finset.mem_coe.mp hu0)).trans hnL))
        (hpu.trans (.residence hsm hf))
    have hw_ball : w ∈ intLInfBall (0 : Fin d → ℤ) L := by
      by_contra hw_out
      have hu_bnd : u ∈ boxBoundary d L := by
        rw [mem_boxBoundary]
        have hu_le : intLInfDist 0 u ≤ L := mem_intLInfBall.mp hu_ball
        have hw_gt : L < intLInfDist 0 w := not_le.mp (fun h ↦ hw_out (mem_intLInfBall.mpr h))
        have huw : intLInfDist u w ≤ 1 := by
          rw [intLInfDist_le_iff]
          intro i
          have hsum := intLatticeGraph_adj.mp ha.1
          have hle : |u i - w i| ≤ ∑ j : Fin d, |u j - w j| :=
            Finset.single_le_sum (f := fun j : Fin d ↦ |u j - w j|)
              (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
          have hle1 : |u i - w i| ≤ 1 := hle.trans hsum.le
          exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hle1)
        have htri := intLInfDist_triangle 0 u w
        omega
      obtain ⟨hadj, _, k, hk⟩ := (hasActiveArrow_canonicalHarrisEnv_iff ..).mp ha
      have hw_nb : w ∈ intLatticeNeighbors u := mem_intLatticeNeighbors.mpr hadj
      exact hno u hu_bnd w hw_nb hw_out k (hk.symm ▸ hmt.trans hs₂) (hk.symm ▸ hu_m)
    have ha_box : (canonicalHarrisEnv rate ω').HasActiveArrow (boxSubgraph d L) rate u w m := by
      rw [hasActiveArrow_canonicalHarrisEnv_iff] at ha ⊢
      exact ⟨⟨hu_ball, hw_ball, ha.1⟩, ha.2⟩
    have hrf_w : (canonicalHarrisEnv rate ω').IsRecoveryFree w m m :=
      (HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦ by
        rw [le_antisymm hτ.2 hτ.1]; exact hrest.not_mem_recoveries_left
    have hw_m : w ∈ (canonicalHarrisEnv rate ω').infectedSet (boxSubgraph d L) rate
        (intLInfBall (0 : Fin d → ℤ) n : Set _) m :=
      (HarrisEnv.mem_infectedSet ..).mpr
        ⟨u0, hu0, hpu.trans (.arrowStep hsm le_rfl hf ha_box (.residence le_rfl hrf_w))⟩
    exact ih hs₂ hw_m

/-- Measurability of `HasFiniteBoxArrivals d L rate T`. -/
theorem measurableSet_hasFiniteBoxArrivals (d L : ℕ) (rate T : ℝ) :
    MeasurableSet {ω | HasFiniteBoxArrivals d L rate T ω} := by
  let B := intLInfBall (0 : Fin d → ℤ) L
  have h1 : MeasurableSet
      {ω : ContactGraphicalSample (Fin d → ℤ) |
        ∀ v ∈ B, ∃ N : ℕ, ∀ k ≥ N, T < recoveryArrival v k ω} := by
    have heq : {ω : ContactGraphicalSample (Fin d → ℤ) |
          ∀ v ∈ B, ∃ N : ℕ, ∀ k ≥ N, T < recoveryArrival v k ω} =
        ⋂ v ∈ (B : Set (Fin d → ℤ)), ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k),
          {ω : ContactGraphicalSample (Fin d → ℤ) | T < recoveryArrival v k ω} := by
      ext ω; simp
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
      MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact ((measurable_streamArrival 1 k).comp
      (measurable_pi_apply (Sum.inl v : ContactStreamIndex (Fin d → ℤ)))) measurableSet_Ioi
  have h2 : MeasurableSet
      {ω : ContactGraphicalSample (Fin d → ℤ) | ∀ u ∈ B, ∀ v ∈ B,
        ∃ N : ℕ, ∀ k ≥ N, T < streamArrival rate k (ω (.inr (u, v)))} := by
    have heq : {ω : ContactGraphicalSample (Fin d → ℤ) | ∀ u ∈ B, ∀ v ∈ B,
          ∃ N : ℕ, ∀ k ≥ N, T < streamArrival rate k (ω (.inr (u, v)))} =
        ⋂ u ∈ (B : Set (Fin d → ℤ)), ⋂ v ∈ (B : Set (Fin d → ℤ)),
          ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k),
            {ω : ContactGraphicalSample (Fin d → ℤ) |
              T < streamArrival rate k (ω (.inr (u, v)))} := by
      ext ω; simp
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun u _ ↦
      MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
      MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact ((measurable_streamArrival rate k).comp
      (measurable_pi_apply (Sum.inr (u, v) : ContactStreamIndex (Fin d → ℤ)))) measurableSet_Ioi
  exact h1.inter h2

private lemma hasOpenPath_boxSubgraph_of_no_escape {d n L : ℕ}
    {rate T₁ : ℝ} {ω : ContactGraphicalSample (Fin d → ℤ)}
    (hno : ∀ u ∈ intLInfBall (0 : Fin d → ℤ) n, ∀ v : Fin d → ℤ,
      L + 1 ≤ intLInfDist 0 v → ∀ t ∈ Set.Icc (0 : ℝ) T₁,
        ¬ (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate 0 u t v)
    {u0 : Fin d → ℤ} (hu0 : u0 ∈ intLInfBall (0 : Fin d → ℤ) n)
    {s₁ s₂ : ℝ} {x y : Fin d → ℤ} (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ T₁)
    (hp0 : (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate 0 u0 s₁ x)
    (hp : (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate s₁ x s₂ y) :
    (canonicalHarrisEnv rate ω).HasOpenPath (boxSubgraph d L) rate s₁ x s₂ y := by
  induction hp with
  | residence hle hf => exact .residence hle hf
  | @arrowStep r₁ m r₂ a b c hsm hmt hf ha hrest ih =>
    have hpa : (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate 0 u0 m a :=
      hp0.trans (.residence hsm hf)
    have hrf_b : (canonicalHarrisEnv rate ω).IsRecoveryFree b m m :=
      (HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦ by
        rw [le_antisymm hτ.2 hτ.1]; exact hrest.not_mem_recoveries_left
    have hpb : (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate 0 u0 m b :=
      hp0.trans (.arrowStep hsm le_rfl hf ha (.residence le_rfl hrf_b))
    have hm_mem : m ∈ Set.Icc (0 : ℝ) T₁ := ⟨hs₁.trans hsm, hmt.trans hs₂⟩
    have ha_ball : a ∈ intLInfBall (0 : Fin d → ℤ) L := by
      rw [mem_intLInfBall]; by_contra hgt; exact hno u0 hu0 a (by omega) m hm_mem hpa
    have hb_ball : b ∈ intLInfBall (0 : Fin d → ℤ) L := by
      rw [mem_intLInfBall]; by_contra hgt; exact hno u0 hu0 b (by omega) m hm_mem hpb
    have ha_box : (canonicalHarrisEnv rate ω).HasActiveArrow (boxSubgraph d L) rate a b m := by
      rw [hasActiveArrow_canonicalHarrisEnv_iff] at ha ⊢
      exact ⟨⟨ha_ball, hb_ball, ha.1⟩, ha.2⟩
    exact .arrowStep hsm hmt hf ha_box (ih (hs₁.trans hsm) hs₂ hpb)

private lemma killUnitProb_le_one {d : ℕ} {rate : ℝ} (hr : 0 ≤ rate) :
    killUnitProb d rate ≤ 1 := by
  rw [killUnitProb_def]
  have h1 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1 : ℝ)]
  have h2 : Real.exp (-(2 * d : ℝ) * rate) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  have h1_nn : 0 ≤ 1 - Real.exp (-1) := by
    linarith [Real.exp_le_one_iff.mpr (show (-1 : ℝ) ≤ 0 by norm_num)]
  calc (1 - Real.exp (-1)) * Real.exp (-(2 * d : ℝ) * rate)
      ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- **Killing / Surgery Lemma**: for every `n, K` and `M ≥ 0`, `δ > 0`, there exist `L₁ ≥ n + 1`
and `T₁ ≥ 1` such that for all `L ≥ L₁` and `T ≥ T₁`, global survival from `B(0, n)` while both
top count `< K` and boundary occupation `< M` has probability `< δ`. -/
theorem exists_box_lowCount_lt {d : ℕ} (hd : 1 ≤ d) {rate : ℝ} (hr : 0 < rate)
    (n K : ℕ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ L₁ T₁ : ℕ, 1 ≤ T₁ ∧ n + 1 ≤ L₁ ∧
      ∀ L ≥ L₁, ∀ T : ℝ, (T₁ : ℝ) ≤ T →
        (contactGraphicalMeasure (Fin d → ℤ)).real
          (globalSurvivalEvent (intLatticeGraph d) rate (intLInfBall (0 : Fin d → ℤ) n : Set _) ∩
            {ω | (boxInfected n L rate T ω).card < K} ∩
            {ω | boxSideOcc n L rate T ω < M}) < δ := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  let B₀ : Set (Fin d → ℤ) := (intLInfBall (0 : Fin d → ℤ) n : Set _)
  let Sglob := globalSurvivalEvent G rate B₀
  have hSglob_meas : MeasurableSet Sglob := measurableSet_globalSurvivalEvent G rate B₀
  let q : ℝ := (killUnitProb d rate) ^ K * Real.exp (-2 * (d : ℝ) * rate * M)
  have hq_pos : 0 < q := mul_pos (pow_pos (killUnitProb_pos d rate) K) (Real.exp_pos _)
  have hq_le_one : q ≤ 1 := by
    have h1 : (killUnitProb d rate) ^ K ≤ 1 :=
      pow_le_one₀ (killUnitProb_pos d rate).le (killUnitProb_le_one hr.le)
    have h2 : Real.exp (-2 * (d : ℝ) * rate * M) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ 2 * (d : ℝ) * rate * M := by positivity
        linarith)
    calc q ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  let ε : ℝ := δ * q / 2
  have hε_pos : 0 < ε := by positivity
  -- Step 1: Choose T₁ ≥ 1 so ℙ({ξ_{T₁} ≠ ∅} \ S_global) < ε.
  let survN (N : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate B₀ (N : ℝ)).Nonempty}
  have hsurvN_meas (N : ℕ) : MeasurableSet (survN N) := by
    have heq : survN N = ⋃ v : Fin d → ℤ,
        {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate B₀ (N : ℝ)} := by
      ext ω; simp [survN, Set.Nonempty]
    rw [heq]
    exact MeasurableSet.iUnion fun v ↦ measurableSet_mem_infectedSet G rate B₀ v measurable_const
  have hSglob_eq : Sglob = ⋂ N : ℕ, survN N := by
    ext ω
    simp only [Sglob, mem_globalSurvivalEvent_iff, Set.mem_iInter, survN]
    constructor
    · intro h N; exact h (N : ℝ) (Nat.cast_nonneg N)
    · intro h t ht
      obtain ⟨v, u, hu, hp⟩ := h ⌈t⌉₊
      obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht (Nat.le_ceil t)).mp hp
      exact ⟨w, u, hu, hpw⟩
  have hsurvN_anti : Antitone survN := fun m k hmk ω hω ↦ by
    obtain ⟨v, u, hu, hp⟩ := hω
    obtain ⟨w, hpw, _⟩ :=
      (HarrisEnv.hasOpenPath_iff_exists_mid (Nat.cast_nonneg m) (Nat.cast_le.mpr hmk)).mp hp
    exact ⟨w, u, hu, hpw⟩
  have htend_surv : Tendsto (fun N : ℕ ↦ μ.real (survN N)) atTop (𝓝 (μ.real Sglob)) := by
    have ht := tendsto_measure_iInter_atTop (fun N ↦ (hsurvN_meas N).nullMeasurableSet)
      hsurvN_anti ⟨0, measure_ne_top μ _⟩
    rw [← hSglob_eq] at ht
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ Sglob)).tendsto.comp ht
  have htend_diff : Tendsto (fun N : ℕ ↦ μ.real (survN N \ Sglob)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ μ.real (survN N \ Sglob)) =
        fun N ↦ μ.real (survN N) - μ.real Sglob := by
      funext N
      have hsub : Sglob ⊆ survN N := by rw [hSglob_eq]; exact Set.iInter_subset survN N
      exact measureReal_sdiff hsub hSglob_meas
    rw [heq]
    simpa only [sub_self] using htend_surv.sub (tendsto_const_nhds (x := μ.real Sglob))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_diff ε hε_pos)
  let T₁ : ℕ := max 1 N₁
  have hT₁_ge1 : 1 ≤ T₁ := le_max_left _ _
  have hdiff_T₁ : μ.real (survN T₁ \ Sglob) < ε := by
    have h := hN₁ T₁ (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  -- Step 2: Choose L₁ ≥ n + 1 so ℙ(Escape(n, L₁ + 1, T₁)) < ε.
  have htend_esc := tendsto_escape_intLInfBall_zero (d := d) hr (Nat.cast_nonneg T₁) n
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp htend_esc ε hε_pos)
  let L₁ : ℕ := max (n + 1) R₁
  have hL₁_ge : n + 1 ≤ L₁ := le_max_left _ _
  let Esc := {ω | ∃ u ∈ intLInfBall (0 : Fin d → ℤ) n, ∃ v : Fin d → ℤ,
    L₁ + 1 ≤ intLInfDist 0 v ∧ ∃ t ∈ Set.Icc (0 : ℝ) (T₁ : ℝ),
      (canonicalHarrisEnv rate ω).HasOpenPath G rate 0 u t v}
  have hEsc_lt : μ.real Esc < ε := by
    have h := hR₁ (L₁ + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  -- Step 3: Prove the bound for arbitrary L ≥ L₁ and T ≥ T₁.
  refine ⟨L₁, T₁, hT₁_ge1, hL₁_ge, fun L hL T hT ↦ ?_⟩
  have hnL : n ≤ L := by omega
  have hT_nn : 0 ≤ T := le_trans (Nat.cast_nonneg T₁) hT
  let I_in : Set (ContactStreamIndex (Fin d → ℤ)) := (ballStreams (0 : Fin d → ℤ) L : Set _)
  let X₁ : ContactGraphicalSample (Fin d → ℤ) → (I_in → ℕ → ℝ) :=
    fun ω i ↦ pastTruncSample rate T ω i.1
  let X₂ : ContactGraphicalSample (Fin d → ℤ) → ((I_inᶜ : Set _) → ℕ → ℝ) :=
    fun ω i ↦ pastTruncSample rate T ω i.1
  let X₃ : ContactGraphicalSample (Fin d → ℤ) → ContactGraphicalSample (Fin d → ℤ) :=
    bgmeShiftSample rate T
  have hX₁_m : Measurable X₁ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp (measurable_pastTruncSample rate T)
  have hX₂_m : Measurable X₂ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp (measurable_pastTruncSample rate T)
  let extendIn (x₁ : I_in → ℕ → ℝ) : ContactGraphicalSample (Fin d → ℤ) :=
    joinSample I_in (x₁, fun _ _ ↦ 0)
  have hextend_m : Measurable extendIn :=
    (measurable_joinSample I_in).comp (measurable_id.prodMk measurable_const)
  -- Past event A on I_in: alive inside box at T₁, top count < K, side occupation < M.
  let A : Set (I_in → ℕ → ℝ) :=
    {x₁ | (boxInfected n L rate (T₁ : ℝ) (extendIn x₁)).Nonempty ∧
      (boxInfected n L rate T (extendIn x₁)).card < K ∧
      boxSideOcc n L rate T (extendIn x₁) < M}
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet
        {ω : ContactGraphicalSample (Fin d → ℤ) | (boxInfected n L rate (T₁ : ℝ) ω).Nonempty} := by
      have heq : {ω : ContactGraphicalSample (Fin d → ℤ) |
            (boxInfected n L rate (T₁ : ℝ) ω).Nonempty} =
          ⋃ v ∈ (intLInfBall (0 : Fin d → ℤ) L : Set _),
            {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet
              (boxSubgraph d L) rate B₀ (T₁ : ℝ)} := by
        ext ω
        simp only [Finset.Nonempty, Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨v, hv⟩
          exact ⟨v, boxInfected_subset_ball n L rate (T₁ : ℝ) ω hv, (mem_boxInfected hnL ..).mp hv⟩
        · rintro ⟨v, _, hv⟩
          exact ⟨v, (mem_boxInfected hnL ..).mpr hv⟩
      rw [heq]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ ↦
        measurableSet_mem_infectedSet (boxSubgraph d L) rate B₀ v measurable_const
    have h2 : MeasurableSet
        {ω : ContactGraphicalSample (Fin d → ℤ) | (boxInfected n L rate T ω).card < K} :=
      measurableSet_card_boxInfected_lt hnL rate T K
    have h3 : MeasurableSet
        {ω : ContactGraphicalSample (Fin d → ℤ) | boxSideOcc n L rate T ω < M} :=
      (measurable_boxSideOcc n L rate T) measurableSet_Iio
    exact hextend_m (h1.inter (h2.inter h3))
  -- Outward-blocking event B on (I_in, I_inᶜ).
  let OutEdges : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
    (boxBoundary d L).biUnion fun a ↦
      ((intLatticeNeighbors a).filter fun b ↦ b ∉ intLInfBall (0 : Fin d → ℤ) L).image
        fun b ↦ (a, b)
  let B : Set ((I_in → ℕ → ℝ) × ((I_inᶜ : Set _) → ℕ → ℝ)) :=
    {p | ∀ e ∈ OutEdges, ∀ k : ℕ,
      streamArrival rate k (joinSample I_in p (.inr e)) ≤ T →
      e.1 ∉ (canonicalHarrisEnv rate (joinSample I_in p)).infectedSet (boxSubgraph d L) rate B₀
        (streamArrival rate k (joinSample I_in p (.inr e)))}
  have hB_meas : MeasurableSet B := by
    have heq : B = ⋂ e ∈ (OutEdges : Set _), ⋂ k : ℕ,
        (joinSample I_in ⁻¹' {ω | streamArrival rate k (ω (.inr e)) ≤ T})ᶜ ∪
        (joinSample I_in ⁻¹' {ω | e.1 ∈ (canonicalHarrisEnv rate ω).infectedSet
          (boxSubgraph d L) rate B₀ (streamArrival rate k (ω (.inr e)))})ᶜ := by
      ext p
      simp only [B, Set.mem_iInter, Finset.mem_coe, Set.mem_union, Set.mem_compl_iff,
        Set.mem_preimage, Set.mem_ofPred_eq]
      exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ imp_iff_not_or
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun e _ ↦
      MeasurableSet.iInter fun k ↦
        ((measurable_joinSample I_in)
          (((measurable_streamArrival rate k).comp (measurable_pi_apply _))
            measurableSet_Iic)).compl.union
        ((measurable_joinSample I_in)
          (measurableSet_mem_infectedSet (boxSubgraph d L) rate B₀ e.1
            ((measurable_streamArrival rate k).comp (measurable_pi_apply _)))).compl
  -- Future killing event C on (I_in, ContactGraphicalSample).
  let C : Set ((I_in → ℕ → ℝ) × ContactGraphicalSample (Fin d → ℤ)) :=
    {p | (canonicalHarrisEnv rate p.2).infectedSet G rate
      (boxInfected n L rate T (extendIn p.1) : Set _) 1 = ∅}
  have hC_meas : MeasurableSet C := by
    let P_fin := (intLInfBall (0 : Fin d → ℤ) L).powerset
    have heq : C = ⋃ S ∈ (P_fin : Set _),
        ({x₁ | boxInfected n L rate T (extendIn x₁) = S} ×ˢ
          {ω' | (canonicalHarrisEnv rate ω').infectedSet G rate (S : Set _) 1 = ∅}) := by
      ext ⟨x₁, ω'⟩
      simp only [C, Set.mem_iUnion, Finset.mem_coe, Set.mem_prod, Set.mem_ofPred_eq, P_fin,
        Finset.mem_powerset]
      constructor
      · intro h
        exact ⟨boxInfected n L rate T (extendIn x₁),
          boxInfected_subset_ball n L rate T (extendIn x₁), rfl, h⟩
      · rintro ⟨S, _, rfl, h⟩; exact h
    rw [heq]
    refine MeasurableSet.biUnion (Finset.countable_toSet _) fun S hS ↦ ?_
    have hS_sub : S ⊆ intLInfBall (0 : Fin d → ℤ) L :=
      Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
    have h1 : MeasurableSet {x₁ | boxInfected n L rate T (extendIn x₁) = S} := by
      have hset : {ω | boxInfected n L rate T ω = S} =
          (⋂ v ∈ (S : Set (Fin d → ℤ)),
            {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate B₀ T}) ∩
          (⋂ v ∈ ((intLInfBall (0 : Fin d → ℤ) L \ S : Finset _) : Set (Fin d → ℤ)),
            {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate B₀ T}ᶜ) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe, Set.mem_compl_iff,
          Set.mem_ofPred_eq, Finset.mem_sdiff, Finset.ext_iff, mem_boxInfected hnL]
        constructor
        · intro h
          refine ⟨fun v hv ↦ (h v).mpr hv, fun v ⟨_, hvS⟩ hinf ↦ hvS ((h v).mp hinf)⟩
        · rintro ⟨h1, h2⟩ v
          refine ⟨fun hinf ↦ ?_, fun hv ↦ h1 v hv⟩
          by_contra hvS
          have hvB : v ∈ intLInfBall (0 : Fin d → ℤ) L :=
            boxInfected_subset_ball n L rate T ω ((mem_boxInfected hnL ..).mpr hinf)
          exact h2 v ⟨hvB, hvS⟩ hinf
      exact hextend_m (hset ▸ (MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
        measurableSet_mem_infectedSet (boxSubgraph d L) rate B₀ v measurable_const).inter
        (MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
          (measurableSet_mem_infectedSet (boxSubgraph d L) rate B₀ v measurable_const).compl))
    have h2 : MeasurableSet
        {ω' | (canonicalHarrisEnv rate ω').infectedSet G rate (S : Set _) 1 = ∅} := by
      have hset : {ω' | (canonicalHarrisEnv rate ω').infectedSet G rate (S : Set _) 1 = ∅} =
          ⋂ v : Fin d → ℤ,
            ({ω' | v ∈ (canonicalHarrisEnv rate ω').infectedSet G rate (S : Set _) 1})ᶜ := by
        ext ω'; simp [Set.eq_empty_iff_forall_notMem]
      rw [hset]
      exact MeasurableSet.iInter fun v ↦
        (measurableSet_mem_infectedSet G rate (S : Set _) v measurable_const).compl
    exact h1.prod h2
  -- Section bounds for B and C at a.e. x₁ ∈ A.
  have hsec_ae : ∀ᵐ x₁ ∂(μ.map X₁), x₁ ∈ A →
      Real.exp (-2 * (d : ℝ) * rate * M) ≤ (μ.map X₂).real {x₂ | (x₁, x₂) ∈ B} ∧
      (killUnitProb d rate) ^ K ≤ μ.real {x₃ | (x₁, x₃) ∈ C} := by
    have hfin_ae : ∀ᵐ x₁ ∂(μ.map X₁), HasFiniteBoxArrivals d L rate T (extendIn x₁) :=
      (ae_map_iff hX₁_m.aemeasurable
        (hextend_m (measurableSet_hasFiniteBoxArrivals d L rate T))).mpr <|
        Eventually.of_forall fun ω ↦ hasFiniteBoxArrivals_of_pastTrunc hr hT_nn ω _ fun i hi ↦
          joinSample_of_mem (X₁ ω, fun _ _ ↦ 0) hi
    filter_upwards [hfin_ae] with x₁ hfin hx₁A
    refine ⟨?_, ?_⟩
    · -- Section lower bound for outward blocking B.
      have hsecB_meas : MeasurableSet {x₂ | (x₁, x₂) ∈ B} :=
        (measurable_const.prodMk measurable_id) hB_meas
      rw [measureReal_def, Measure.map_apply hX₂_m hsecB_meas, ← measureReal_def]
      have hint_ex (a : Fin d → ℤ) : ∃ (E : Finset ℝ) (I : List (ℝ × ℝ)),
          IsSortedDisjointIntervals 0 I ∧
          (∀ p ∈ I, 0 ≤ p.1 ∧ p.2 ≤ T) ∧
          boxOccInterval n L rate 0 T a (extendIn x₁) = (I.map fun p ↦ p.2 - p.1).sum ∧
          (∀ τ ∈ Set.Ioc 0 T, τ ∉ E →
            (a ∈ boxInfected n L rate τ (extendIn x₁) ↔ ∃ p ∈ I, τ ∈ Set.Ioc p.1 p.2)) :=
        exists_sortedIntervals_boxOccInterval hnL le_rfl hT_nn a hfin
      choose Ea Ia hsortIa hbdIa hsumIa hiffIa using hint_ex
      let coordSet : ContactStreamIndex (Fin d → ℤ) → Set (ℕ → ℝ)
        | .inl _ => Set.univ
        | .inr (a, _) => {w | ∀ p ∈ Ia a, ∀ k : ℕ, streamArrival rate k w ∉ Set.Ioc p.1 p.2}
      have hcoord_meas (idx : ContactStreamIndex (Fin d → ℤ)) : MeasurableSet (coordSet idx) := by
        rcases idx with _ | ⟨a, b⟩
        · exact MeasurableSet.univ
        · have heq : coordSet (.inr (a, b)) =
              ⋂ p ∈ ((Ia a).toFinset : Set (ℝ × ℝ)), ⋂ k : ℕ,
                (streamArrival rate k ⁻¹' Set.Ioc p.1 p.2)ᶜ := by
            ext w; simp [coordSet]
          rw [heq]
          exact MeasurableSet.biInter (Finset.countable_toSet (Ia a).toFinset) fun p _ ↦
            MeasurableSet.iInter fun k ↦ ((measurable_streamArrival rate k) measurableSet_Ioc).compl
      let R_out : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        Set.pi ((OutEdges.image Sum.inr : Finset (ContactStreamIndex (Fin d → ℤ))) : Set _) coordSet
      have hR_prob : μ.real R_out =
          ∏ e ∈ OutEdges, Real.exp (-rate * boxOccInterval n L rate 0 T e.1 (extendIn x₁)) := by
        rw [measureReal_def, show μ = Measure.infinitePi (fun _ ↦ poissonStreamMeasure) from
          contactGraphicalMeasure_def _,
          Measure.infinitePi_pi _ fun i _ ↦ hcoord_meas i, ENNReal.toReal_prod,
          Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        rw [← measureReal_def, show coordSet (.inr e) =
            {w | ∀ p ∈ Ia e.1, ∀ k : ℕ, streamArrival rate k w ∉ Set.Ioc p.1 p.2} from rfl,
          poissonStreamMeasure_real_noArrival_sortedIoc hr (Ia e.1) (hsortIa e.1), hsumIa e.1]
      have hsum_le : ∑ e ∈ OutEdges, rate * boxOccInterval n L rate 0 T e.1 (extendIn x₁) ≤
          2 * (d : ℝ) * rate * M := by
        have hpart : ∑ e ∈ OutEdges, rate * boxOccInterval n L rate 0 T e.1 (extendIn x₁) =
            ∑ a ∈ boxBoundary d L,
              ((((intLatticeNeighbors a).filter fun b ↦
                b ∉ intLInfBall (0 : Fin d → ℤ) L).card : ℝ) *
                (rate * boxOccInterval n L rate 0 T a (extendIn x₁))) := by
          have hdisj : (boxBoundary d L : Set (Fin d → ℤ)).PairwiseDisjoint
              (fun a ↦ ((intLatticeNeighbors a).filter fun b ↦
                b ∉ intLInfBall (0 : Fin d → ℤ) L).image fun b ↦ (a, b)) := by
            intro a₁ _ a₂ _ hne
            refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
            simp only [Finset.mem_image] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
            exact hne (Prod.mk.inj h).1.symm
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
          simp [nsmul_eq_mul]
        have hstep1 : ∑ a ∈ boxBoundary d L,
            ((((intLatticeNeighbors a).filter fun b ↦
              b ∉ intLInfBall (0 : Fin d → ℤ) L).card : ℝ) *
              (rate * boxOccInterval n L rate 0 T a (extendIn x₁))) ≤
            ∑ a ∈ boxBoundary d L,
              ((2 * d : ℕ) : ℝ) * (rate * boxOccInterval n L rate 0 T a (extendIn x₁)) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_
            (mul_nonneg hr.le (boxOccInterval_bounds n L rate hT_nn a (extendIn x₁)).1)
          have hle : ((intLatticeNeighbors a).filter fun b ↦
              b ∉ intLInfBall (0 : Fin d → ℤ) L).card ≤ 2 * d :=
            (Finset.card_filter_le _ _).trans_eq (card_intLatticeNeighbors a)
          exact_mod_cast hle
        calc ∑ e ∈ OutEdges, rate * boxOccInterval n L rate 0 T e.1 (extendIn x₁)
            = _ := hpart
          _ ≤ ∑ a ∈ boxBoundary d L,
              ((2 * d : ℕ) : ℝ) * (rate * boxOccInterval n L rate 0 T a (extendIn x₁)) := hstep1
          _ = 2 * (d : ℝ) * rate * boxSideOcc n L rate T (extendIn x₁) := by
              rw [boxSideOcc_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              push_cast; ring
          _ ≤ 2 * (d : ℝ) * rate * M :=
              mul_le_mul_of_nonneg_left hx₁A.2.2.le (by positivity)
      have hexp_le : Real.exp (-2 * (d : ℝ) * rate * M) ≤ μ.real R_out := by
        rw [hR_prob, ← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        have hneg : ∑ e ∈ OutEdges, (-rate * boxOccInterval n L rate 0 T e.1 (extendIn x₁)) =
            -(∑ e ∈ OutEdges, rate * boxOccInterval n L rate 0 T e.1 (extendIn x₁)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ by ring
        linarith
      -- Show R_out ⊆ᵐ[μ] X₂ ⁻¹' {x₂ | (x₁, x₂) ∈ B}.
      have hcoord_good (e : (Fin d → ℤ) × (Fin d → ℤ)) :
          ∀ᵐ ω ∂μ,
            (∀ τ ≤ T, (∃ k : ℕ, streamArrival rate k (pastTruncSample rate T ω (.inr e)) = τ) ↔
              (∃ k : ℕ, streamArrival rate k (ω (.inr e)) = τ)) ∧
            (∀ k : ℕ, 0 < streamArrival rate k (ω (.inr e))) ∧
            (∀ t ∈ Ea e.1, ∀ k : ℕ, streamArrival rate k (ω (.inr e)) ≠ t) := by
        have hmp : MeasurePreserving (fun ω : ContactGraphicalSample (Fin d → ℤ) ↦ ω (.inr e))
            μ poissonStreamMeasure := by
          rw [show μ = Measure.infinitePi (fun _ ↦ poissonStreamMeasure) from
            contactGraphicalMeasure_def _]
          exact measurePreserving_eval_infinitePi (fun _ ↦ poissonStreamMeasure)
            (.inr e : ContactStreamIndex (Fin d → ℤ))
        have h1 : ∀ᵐ w ∂poissonStreamMeasure, ∀ τ ≤ T,
            (∃ k : ℕ, streamArrival rate k
              (pastTruncStream (Real.toNNReal rate * Real.toNNReal T) w) = τ) ↔
            (∃ k : ℕ, streamArrival rate k w = τ) := ae_pastTruncStream_arrivals_iff hr hT_nn
        have h2 : ∀ᵐ w ∂poissonStreamMeasure, ∀ k : ℕ, 0 < streamArrival rate k w := by
          filter_upwards [ae_pos_of_hasLaw_expMeasure (hasLaw_poissonStreamMeasure_eval 0)]
            with w hw k
          simp only [streamArrival_def, hr, ↓reduceIte]
          have hpos : 0 < streamPartialSum (k + 1) w := by
            have h1 := monotone_streamPartialSum w (Nat.succ_le_succ (Nat.zero_le k))
            have h0 : streamPartialSum 1 w = max (w 0) 0 := by
              rw [streamPartialSum_succ, streamPartialSum_zero, zero_add]
            linarith [le_max_left (w 0) 0]
          exact div_pos hpos hr
        have h3 : ∀ᵐ w ∂poissonStreamMeasure,
            ∀ t ∈ Ea e.1, ∀ k : ℕ, streamArrival rate k w ≠ t :=
          (ae_ball_iff (Finset.countable_toSet _)).mpr fun t _ ↦
            ae_all_iff.mpr fun k ↦ by
              have h0 := poissonStreamMeasure_streamArrival_eq_zero hr k t
              simpa [ae_iff] using h0
        filter_upwards [hmp.quasiMeasurePreserving.ae (h1.and (h2.and h3))] with ω ⟨h1ω, h2ω, h3ω⟩
        exact ⟨fun τ hτ ↦ by
          simpa only [pastTruncSample_def, streamClockRate_inr] using h1ω τ hτ, h2ω, h3ω⟩
      have hall_good : ∀ᵐ ω ∂μ, ∀ e ∈ OutEdges,
          (∀ τ ≤ T, (∃ k : ℕ, streamArrival rate k (pastTruncSample rate T ω (.inr e)) = τ) ↔
            (∃ k : ℕ, streamArrival rate k (ω (.inr e)) = τ)) ∧
          (∀ k : ℕ, 0 < streamArrival rate k (ω (.inr e))) ∧
          (∀ t ∈ Ea e.1, ∀ k : ℕ, streamArrival rate k (ω (.inr e)) ≠ t) :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun e _ ↦ hcoord_good e
      have hsub_ae : R_out ≤ᵐ[μ] X₂ ⁻¹' {x₂ | (x₁, x₂) ∈ B} := by
        filter_upwards [hall_good] with ω hgood hR
        intro e he k hk
        have he_mem : e.1 ∈ boxBoundary d L ∧ e.2 ∉ intLInfBall (0 : Fin d → ℤ) L := by
          simp only [OutEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at he
          obtain ⟨a, ha, b, ⟨_, hb⟩, rfl⟩ := he
          exact ⟨ha, hb⟩
        have he_notIn : (.inr e : ContactStreamIndex (Fin d → ℤ)) ∉ I_in := by
          simp only [I_in, Finset.mem_coe, mem_ballStreams]
          exact fun h ↦ he_mem.2 h.2
        have hjoin_e : joinSample I_in (x₁, X₂ ω) (.inr e) = pastTruncSample rate T ω (.inr e) :=
          joinSample_of_notMem (x₁, X₂ ω) he_notIn
        rw [hjoin_e] at hk ⊢
        set τ := streamArrival rate k (pastTruncSample rate T ω (.inr e))
        obtain ⟨k', hk'⟩ := ((hgood e he).1 τ hk).mp ⟨k, rfl⟩
        have hτ_pos : 0 < τ := hk' ▸ (hgood e he).2.1 k'
        have hτ_notE : τ ∉ Ea e.1 := fun hmem ↦ (hgood e he).2.2 τ hmem k' hk'
        have hτ_notI : ∀ p ∈ Ia e.1, τ ∉ Set.Ioc p.1 p.2 := fun p hp ↦ by
          have hmem_R := hR (.inr e) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he))
          exact hk' ▸ hmem_R p hp k'
        have ha_notBox : e.1 ∉ boxInfected n L rate τ (extendIn x₁) := by
          rw [hiffIa e.1 τ ⟨hτ_pos, hk⟩ hτ_notE]
          rintro ⟨p, hp, hτp⟩
          exact hτ_notI p hp hτp
        have hcongr : boxInfected n L rate τ (joinSample I_in (x₁, X₂ ω)) =
            boxInfected n L rate τ (extendIn x₁) :=
          boxInfected_congr_ballStreams hnL rate τ fun idx hidx ↦ by
            have h1 := joinSample_of_mem (x₁, X₂ ω) (Finset.mem_coe.mpr hidx)
            have h2 := joinSample_of_mem (x₁, fun _ _ ↦ 0) (Finset.mem_coe.mpr hidx)
            exact h1.trans h2.symm
        intro hmem_inf
        exact ha_notBox (hcongr ▸ (mem_boxInfected hnL rate τ _ e.1).mpr hmem_inf)
      exact hexp_le.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae))
    · -- Section lower bound for future killing C.
      have hkill := contactGraphicalMeasure_real_kill_finset
        (boxInfected n L rate T (extendIn x₁)) hr
      have hpow : (killUnitProb d rate) ^ K ≤
          (killUnitProb d rate) ^ (boxInfected n L rate T (extendIn x₁)).card :=
        pow_le_pow_of_le_one (killUnitProb_pos d rate).le (killUnitProb_le_one hr.le)
          hx₁A.2.1.le
      exact hpow.trans hkill
  -- Apply the 3-way Fubini lower bound.
  have hfub := measureReal_pastIn_out_future_ge rate T I_in A hA_meas B hB_meas C hC_meas
    (Real.exp_pos _).le (pow_pos (killUnitProb_pos d rate) K).le hsec_ae
  let D : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | X₁ ω ∈ A ∧ (X₁ ω, X₂ ω) ∈ B ∧ (X₁ ω, X₃ ω) ∈ C}
  have hD_ge : q * μ.real (X₁ ⁻¹' A) ≤ μ.real D := by
    have hcomm : Real.exp (-2 * (d : ℝ) * rate * M) * (killUnitProb d rate) ^ K = q := mul_comm _ _
    simpa only [D, hcomm] using hfub
  -- Show D ⊆ᵐ[μ] survN T₁ \ Sglob.
  have hD_sub : D ≤ᵐ[μ] survN T₁ \ Sglob := by
    filter_upwards [ae_pastTruncSample_hasOpenPath_iff G rate hT_nn,
      ae_pastTruncSample_hasOpenPath_iff (boxSubgraph d L) rate hT_nn,
      ae_timeShiftSample_hasOpenPath_iff G rate hT_nn] with ω hpG hpB htG hωD
    rcases hωD with ⟨hAω, hBω, hCω⟩
    have hjoin_eq : joinSample I_in (X₁ ω, X₂ ω) = pastTruncSample rate T ω := by
      funext idx
      by_cases hi : idx ∈ I_in
      · exact joinSample_of_mem (X₁ ω, X₂ ω) hi
      · exact joinSample_of_notMem (X₁ ω, X₂ ω) hi
    have hcongr_t (t : ℝ) : boxInfected n L rate t (extendIn (X₁ ω)) =
        boxInfected n L rate t (pastTruncSample rate T ω) :=
      boxInfected_congr_ballStreams hnL rate t fun idx hidx ↦
        joinSample_of_mem (X₁ ω, fun _ _ ↦ 0) (Finset.mem_coe.mpr hidx)
    refine ⟨?_, ?_⟩
    · -- ω ∈ survN T₁
      obtain ⟨v, hv⟩ := hAω.1
      rw [hcongr_t (T₁ : ℝ), mem_boxInfected hnL, HarrisEnv.mem_infectedSet] at hv
      obtain ⟨u, hu, hpu⟩ := hv
      have hpu_ω := (hpB hT).mp hpu
      exact ⟨v, (HarrisEnv.mem_infectedSet ..).mpr
        ⟨u, hu, hpu_ω.mono (boxSubgraph_le_intLatticeGraph d L) le_rfl⟩⟩
    · -- ω ∉ Sglob (dead at time T + 1)
      intro hglob
      obtain ⟨y, hy⟩ := (mem_globalSurvivalEvent_iff ..).mp hglob (T + 1) (by linarith)
      obtain ⟨u, hu, hpu⟩ := (HarrisEnv.mem_infectedSet ..).mp hy
      obtain ⟨x, hp1, hp2⟩ :=
        (HarrisEnv.hasOpenPath_iff_exists_mid hT_nn (by linarith : T ≤ T + 1)).mp hpu
      have hp1_pt := (hpG le_rfl).mpr hp1
      have hno_pt : ∀ a ∈ boxBoundary d L, ∀ b ∈ intLatticeNeighbors a,
          b ∉ intLInfBall (0 : Fin d → ℤ) L → ∀ k : ℕ,
            streamArrival rate k (pastTruncSample rate T ω (.inr (a, b))) ≤ T →
            a ∉ (canonicalHarrisEnv rate (pastTruncSample rate T ω)).infectedSet
              (boxSubgraph d L) rate B₀
              (streamArrival rate k (pastTruncSample rate T ω (.inr (a, b)))) := by
        intro a ha b hb hb_out k hk
        have hab_mem : (a, b) ∈ OutEdges := Finset.mem_biUnion.mpr
          ⟨a, ha, Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hb_out⟩, rfl⟩⟩
        have h := hBω (a, b) hab_mem k
        rw [hjoin_eq] at h
        exact h hk
      have hrf_u0 : (canonicalHarrisEnv rate (pastTruncSample rate T ω)).IsRecoveryFree u 0 0 :=
        (HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦ by
          rw [le_antisymm hτ.2 hτ.1]; exact hp1_pt.not_mem_recoveries_left
      have hu_inf0 : u ∈ (canonicalHarrisEnv rate (pastTruncSample rate T ω)).infectedSet
          (boxSubgraph d L) rate B₀ 0 :=
        (HarrisEnv.mem_infectedSet ..).mpr ⟨u, hu, .residence le_rfl hrf_u0⟩
      have hx_box : x ∈ (canonicalHarrisEnv rate (pastTruncSample rate T ω)).infectedSet
          (boxSubgraph d L) rate B₀ T :=
        hasOpenPath_boxSubgraph_of_no_outArrow hnL hno_pt hp1_pt le_rfl hu_inf0
      have hx_fin : x ∈ boxInfected n L rate T (extendIn (X₁ ω)) := by
        rw [hcongr_t T, mem_boxInfected hnL]; exact hx_box
      have hp2_ts : (canonicalHarrisEnv rate (X₃ ω)).HasOpenPath G rate 0 x 1 y :=
        (htG (s₁ := 0) (s₂ := 1) (u := x) (v := y) le_rfl).mpr (by simpa only [add_zero] using hp2)
      have hy_inf : y ∈ (canonicalHarrisEnv rate (X₃ ω)).infectedSet G rate
          (boxInfected n L rate T (extendIn (X₁ ω)) : Set _) 1 :=
        (HarrisEnv.mem_infectedSet ..).mpr ⟨x, Finset.mem_coe.mpr hx_fin, hp2_ts⟩
      rw [hCω] at hy_inf
      exact hy_inf
  have hX₁A_lt : μ.real (X₁ ⁻¹' A) < δ / 2 := by
    have hD_lt : μ.real D < ε :=
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hD_sub)).trans_lt hdiff_T₁
    have hmul_lt : q * μ.real (X₁ ⁻¹' A) < q * (δ / 2) := by
      have heq : q * (δ / 2) = ε := by simp only [ε]; ring
      linarith
    exact lt_of_mul_lt_mul_left hmul_lt hq_pos.le
  -- Show target event ⊆ᵐ[μ] (X₁ ⁻¹' A) ∪ Esc.
  have htarget_sub :
      Sglob ∩ {ω | (boxInfected n L rate T ω).card < K} ∩ {ω | boxSideOcc n L rate T ω < M} ≤ᵐ[μ]
        (X₁ ⁻¹' A) ∪ Esc := by
    filter_upwards [ae_pastTruncSample_hasOpenPath_iff (boxSubgraph d L) rate hT_nn]
      with ω hpB ⟨⟨hglob, hcard⟩, hocc⟩
    by_cases hEscω : ω ∈ Esc
    · exact Or.inr hEscω
    · left
      have hbox_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
          boxInfected n L rate t (extendIn (X₁ ω)) = boxInfected n L rate t ω := by
        have h1 : boxInfected n L rate t (extendIn (X₁ ω)) =
            boxInfected n L rate t (pastTruncSample rate T ω) :=
          boxInfected_congr_ballStreams hnL rate t fun idx hidx ↦
            joinSample_of_mem (X₁ ω, fun _ _ ↦ 0) (Finset.mem_coe.mpr hidx)
        rw [h1]
        ext v
        rw [mem_boxInfected hnL, mem_boxInfected hnL, HarrisEnv.mem_infectedSet,
          HarrisEnv.mem_infectedSet]
        exact exists_congr fun u ↦ and_congr_right fun _ ↦ hpB ht.2
      have hocc_eq : boxSideOcc n L rate T (extendIn (X₁ ω)) = boxSideOcc n L rate T ω :=
        boxSideOcc_congr_boxInfected hnL hT_nn hbox_eq
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨v, hv⟩ := (mem_globalSurvivalEvent_iff ..).mp hglob (T₁ : ℝ) (Nat.cast_nonneg T₁)
        obtain ⟨u, hu, hpu⟩ := (HarrisEnv.mem_infectedSet ..).mp hv
        have hno_L : ∀ u' ∈ intLInfBall (0 : Fin d → ℤ) n, ∀ v' : Fin d → ℤ,
            L + 1 ≤ intLInfDist 0 v' → ∀ t ∈ Set.Icc (0 : ℝ) (T₁ : ℝ),
              ¬ (canonicalHarrisEnv rate ω).HasOpenPath G rate 0 u' t v' := by
          intro u' hu' v' hv' t ht hp'
          exact hEscω ⟨u', hu', v', by omega, t, ht, hp'⟩
        have hrf_u0 : (canonicalHarrisEnv rate ω).IsRecoveryFree u 0 0 :=
          (HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦ by
            rw [le_antisymm hτ.2 hτ.1]; exact hpu.not_mem_recoveries_left
        have hpu_box := hasOpenPath_boxSubgraph_of_no_escape hno_L (Finset.mem_coe.mp hu)
          le_rfl le_rfl (.residence le_rfl hrf_u0) hpu
        refine ⟨v, ?_⟩
        rw [hbox_eq (T₁ : ℝ) ⟨Nat.cast_nonneg T₁, hT⟩, mem_boxInfected hnL,
          HarrisEnv.mem_infectedSet]
        exact ⟨u, hu, hpu_box⟩
      · rwa [hbox_eq T ⟨hT_nn, le_rfl⟩]
      · rwa [hocc_eq]
  have hfinal : μ.real (Sglob ∩ {ω | (boxInfected n L rate T ω).card < K} ∩
      {ω | boxSideOcc n L rate T ω < M}) ≤ μ.real (X₁ ⁻¹' A) + μ.real Esc :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae htarget_sub)).trans
      (measureReal_union_le _ _)
  have hε_le : ε ≤ δ / 2 := by
    have : δ * q ≤ δ * 1 := mul_le_mul_of_nonneg_left hq_le_one hδ.le
    simp only [ε]; linarith
  linarith

end KillingSurgery


end

end

end ProbabilityTheory
