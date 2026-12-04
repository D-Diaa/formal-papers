module

public import PaperLib.Dynamics.Ergodic.SkewShiftMixing
public import PaperLib.Probability.RandomWalk.RandomEnvironment.Basic
public import Mathlib.Data.ENat.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Coordinate Slab Regeneration and Half-Space Factorization for RWRE

Without any ellipticity or irreducibility assumptions on the single-site environment law `ν`,
nearest-neighbor random walks in i.i.d. random environments on `ℤ^d` satisfy a half-space Markov
factorization at every coordinate record time (Sznitman–Zerner 1999; Zerner 2002;
Holmes–Salisbury 2014). Because every nearest-neighbor step changes coordinate `i` by at most `1`,
the first arrival at a strict coordinate record `l` queries only local environments strictly behind
the hyperplane `{z | z i = l}`, while non-backtracking events of the post-hit trajectory query only
`{z | l ≤ z i}`.

## Main declarations

- `ProbabilityTheory.RWRE.IsNearestNeighborPath`, `ProbabilityTheory.RWRE.pathDelta`,
  `ProbabilityTheory.RWRE.prependWord`, `ProbabilityTheory.RWRE.wordPrefix`,
  `ProbabilityTheory.RWRE.wordEnd`, `ProbabilityTheory.RWRE.wordWeight`,
  `ProbabilityTheory.RWRE.quenchedPathLaw_eq_sum_word`,
  `ProbabilityTheory.RWRE.quenchedPathLaw_prefix_inter_pathDelta`,
  `ProbabilityTheory.RWRE.annealed_preimage_pathDelta_eq_zero`
- `ProbabilityTheory.RWRE.quenchedPathLaw_prefix_congr_of_nonneg`,
  `ProbabilityTheory.RWRE.quenchedPathLaw_inter_nonneg_congr`,
  `ProbabilityTheory.RWRE.annealedPathLaw_prefix_inter_of_nonneg_local`,
  `ProbabilityTheory.RWRE.annealedPathLaw_prefix_gap_le_of_nonneg_local`
- `ProbabilityTheory.RWRE.hitLevel`, `ProbabilityTheory.RWRE.backtrackTime`,
  `ProbabilityTheory.RWRE.quenchedPathLaw_inter_backtrackTime_eq_top_congr`,
  `ProbabilityTheory.RWRE.quenchedPathLaw_hitLevel_lt_backtrackTime_congr`,
  `ProbabilityTheory.RWRE.regenStage`, `ProbabilityTheory.RWRE.firstRegenTime`,
  `ProbabilityTheory.RWRE.firstRegenTime_detOrbit_const`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Topology

namespace ProbabilityTheory.RWRE

/-! ### 1. Multi-Step Word Prepending and Quenched Cylinder Factorization -/

/-- Predicate asserting that a lattice trajectory `x : ℕ → Site d` starts at `0` and takes only
unit nearest-neighbor steps `stepVec d e`. -/
def IsNearestNeighborPath {d : ℕ} (x : ℕ → Site d) : Prop :=
  x 0 = 0 ∧ ∀ n : ℕ, ∃ e : Step d, x (n + 1) = x n + stepVec d e

/-- Unfolding characterization of `IsNearestNeighborPath`. -/
theorem isNearestNeighborPath_iff {d : ℕ} (x : ℕ → Site d) :
    IsNearestNeighborPath x ↔ x 0 = 0 ∧ ∀ n : ℕ, ∃ e : Step d, x (n + 1) = x n + stepVec d e :=
  Iff.rfl

/-- Coordinate increment of a nearest-neighbor trajectory changes by at most `1` per step. -/
theorem abs_sub_coord_le_one_of_isNearestNeighborPath {d : ℕ} {x : ℕ → Site d}
    (hx : IsNearestNeighborPath x) (n : ℕ) (i : Fin d) :
    |x (n + 1) i - x n i| ≤ 1 := by
  obtain ⟨e, he⟩ := hx.2 n
  rw [he, Pi.add_apply, add_sub_cancel_left, stepVec_apply]
  split_ifs <;> simp

/-- Measurability of `IsNearestNeighborPath` on trajectory space. -/
theorem measurableSet_isNearestNeighborPath {d : ℕ} :
    MeasurableSet {x : ℕ → Site d | IsNearestNeighborPath x} := by
  have hset : {x : ℕ → Site d | IsNearestNeighborPath x} =
      {x | x 0 = 0} ∩ ⋂ n : ℕ, ⋃ e : Step d, {x | x (n + 1) = x n + stepVec d e} := by
    ext x; simp [IsNearestNeighborPath]
  rw [hset]
  have : MeasurableAdd₂ (Site d) := ⟨Measurable.of_discrete⟩
  refine ((measurable_pi_apply 0) (measurableSet_singleton 0)).inter ?_
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun e ↦ ?_
  have hn : Measurable (fun x : ℕ → Site d ↦ x n) := measurable_pi_apply n
  exact measurableSet_eq_fun (measurable_pi_apply (n + 1)) (hn.add_const (stepVec d e))

/-- Centered trajectory shifted forward by `t` steps: `(pathDelta t x) n = x (t + n) - x t`. -/
def pathDelta {d : ℕ} (t : ℕ) (x : ℕ → Site d) : ℕ → Site d :=
  fun n ↦ x (t + n) - x t

@[simp] theorem pathDelta_zero {d : ℕ} (x : ℕ → Site d) :
    pathDelta 0 x = fun n ↦ x n - x 0 := by ext n; simp [pathDelta]

@[simp] theorem pathDelta_apply {d : ℕ} (t : ℕ) (x : ℕ → Site d) (n : ℕ) :
    pathDelta t x n = x (t + n) - x t := (rfl)

/-- Every centered trajectory `pathDelta t x` starts at `0`. -/
theorem pathDelta_apply_zero {d : ℕ} (t : ℕ) (x : ℕ → Site d) :
    pathDelta t x 0 = 0 := by simp [pathDelta]

/-- Iterating `pathDelta` composes additively in the time shift. -/
theorem pathDelta_pathDelta {d : ℕ} (s t : ℕ) (x : ℕ → Site d) :
    pathDelta s (pathDelta t x) = pathDelta (t + s) x := by
  ext n j; simp only [pathDelta_apply, Pi.sub_apply, add_assoc]; ring

/-- Shifting any nearest-neighbor path via `pathDelta t` yields a nearest-neighbor path. -/
theorem isNearestNeighborPath_pathDelta {d : ℕ} {x : ℕ → Site d}
    (hx : IsNearestNeighborPath x) (t : ℕ) :
    IsNearestNeighborPath (pathDelta t x) := by
  refine ⟨by simp, fun n ↦ ?_⟩
  obtain ⟨e, he⟩ := hx.2 (t + n)
  refine ⟨e, ?_⟩
  ext j
  simp only [pathDelta_apply, show t + (n + 1) = t + n + 1 by omega, he, Pi.sub_apply,
    Pi.add_apply]
  ring

/-- `pathDelta t` is measurable on trajectory space. -/
@[fun_prop] theorem measurable_pathDelta {d : ℕ} (t : ℕ) :
    Measurable (pathDelta t : (ℕ → Site d) → ℕ → Site d) := by
  have : MeasurableSub₂ (Site d) := ⟨Measurable.of_discrete⟩
  refine measurable_pi_iff.2 fun n ↦ ?_
  have htn : Measurable (fun x : ℕ → Site d ↦ x (t + n)) := measurable_pi_apply (t + n)
  have ht : Measurable (fun x : ℕ → Site d ↦ x t) := measurable_pi_apply t
  exact htn.sub ht

private def stepCons {d : ℕ} (e : Step d) (y : ℕ → Site d) : ℕ → Site d
  | 0 => 0
  | k + 1 => stepVec d e + y k

@[fun_prop] private theorem measurable_stepCons {d : ℕ} (e : Step d) :
    Measurable (stepCons e : (ℕ → Site d) → ℕ → Site d) := by
  have : MeasurableAdd₂ (Site d) := ⟨Measurable.of_discrete⟩
  refine measurable_pi_iff.2 fun n ↦ ?_
  cases n with
  | zero => exact measurable_const
  | succ k =>
    have hk : Measurable (fun y : ℕ → Site d ↦ y k) := measurable_pi_apply k
    exact hk.const_add (stepVec d e)

/-- Trajectory obtained by prepending a finite step word `u : Fin t → Step d` from `0` in front
of a continuation trajectory `y`. -/
def prependWord {d : ℕ} : ∀ {t : ℕ}, (Fin t → Step d) → (ℕ → Site d) → ℕ → Site d
  | 0, _, y => y
  | _ + 1, u, y => stepCons (u 0) (prependWord (Fin.tail u) y)

/-- Finite prefix positions `(0, u_0, u_0 + u_1, …)` generated by a step word
`u : Fin t → Step d`. -/
def wordPrefix {d : ℕ} : ∀ {t : ℕ}, (Fin t → Step d) → Fin (t + 1) → Site d
  | 0, _ => fun _ ↦ 0
  | _ + 1, u => Fin.cons 0 fun j ↦ stepVec d (u 0) + wordPrefix (Fin.tail u) j

/-- Terminal lattice position reached from `0` after executing `u : Fin t → Step d`. -/
def wordEnd {d t : ℕ} (u : Fin t → Step d) : Site d :=
  wordPrefix u (Fin.last t)

@[simp] theorem wordPrefix_zero {d t : ℕ} (u : Fin t → Step d) :
    wordPrefix u 0 = 0 := by cases t <;> rfl

/-- One-step recursion along `wordPrefix u`. -/
theorem wordPrefix_succ_eq_add_stepVec {d t : ℕ} (u : Fin t → Step d) (j : Fin t) :
    wordPrefix u j.succ = wordPrefix u j.castSucc + stepVec d (u j) := by
  induction t with
  | zero => exact Fin.elim0 j
  | succ t ih =>
    refine Fin.cases (by simp [wordPrefix]) (fun k ↦ ?_) j
    simp only [wordPrefix, Fin.cons_succ, Fin.castSucc_succ, ih (Fin.tail u) k, Fin.tail]
    abel

/-- Prepending a finite step word `u` is measurable on trajectory space. -/
@[fun_prop] theorem measurable_prependWord {d t : ℕ} (u : Fin t → Step d) :
    Measurable (prependWord u : (ℕ → Site d) → ℕ → Site d) := by
  induction t with
  | zero => exact measurable_id
  | succ _ ih => exact (measurable_stepCons (u 0)).comp (ih (Fin.tail u))

/-- Before time `t`, `prependWord u y` depends only on `u` via `wordPrefix u`. -/
theorem prependWord_apply_lt {d t : ℕ} (u : Fin t → Step d) (y : ℕ → Site d)
    {k : ℕ} (hk : k < t) :
    prependWord u y k = wordPrefix u ⟨k, Nat.lt_succ_of_lt hk⟩ := by
  induction t generalizing k with
  | zero => omega
  | succ _ ih =>
    cases k with
    | zero => rfl
    | succ m =>
      have hm : m < _ := Nat.lt_of_succ_lt_succ hk
      exact congrArg (stepVec d (u 0) + ·) (ih (Fin.tail u) hm)

/-- At time `t + m`, `prependWord u y` equals `wordEnd u + y m`. -/
theorem prependWord_add {d t : ℕ} (u : Fin t → Step d) (y : ℕ → Site d) (m : ℕ) :
    prependWord u y (t + m) = wordEnd u + y m := by
  induction t with
  | zero => simp [prependWord, wordEnd, wordPrefix]
  | succ _ ih =>
    rw [Nat.succ_add, prependWord, stepCons, ih (Fin.tail u)]
    change stepVec d (u 0) + (wordEnd (Fin.tail u) + y m) =
      (stepVec d (u 0) + wordEnd (Fin.tail u)) + y m
    abel

/-- When `y 0 = 0`, `prependWord u y` agrees with `wordPrefix u` on `0, …, t`. -/
theorem prependWord_apply_le {d t : ℕ} (u : Fin t → Step d) {y : ℕ → Site d} (hy0 : y 0 = 0)
    (j : Fin (t + 1)) :
    prependWord u y j.1 = wordPrefix u j := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hlt | heq
  · exact prependWord_apply_lt u y hlt
  · have hj : j = Fin.last t := Fin.ext heq
    rw [hj]
    simpa [hy0, wordEnd] using prependWord_add u y 0

/-- Shifting `prependWord u y` by `t` steps recovers `y` whenever `y 0 = 0`. -/
theorem pathDelta_prependWord {d t : ℕ} (u : Fin t → Step d) {y : ℕ → Site d} (hy0 : y 0 = 0) :
    pathDelta t (prependWord u y) = y := by
  ext m
  rw [pathDelta_apply, prependWord_add u y m]
  have h0 := prependWord_add u y 0
  rw [add_zero, hy0, add_zero] at h0
  rw [h0, add_sub_cancel_left]

private def canonicalCont {d : ℕ} [NeZero d] : ℕ → Site d :=
  fun n ↦ (n : ℤ) • stepVec d ((0 : Fin d), true)

private theorem canonicalCont_zero {d : ℕ} [NeZero d] : canonicalCont (d := d) 0 = 0 := by
  simp [canonicalCont]

private theorem isNearestNeighborPath_prependWord_canonicalCont {d t : ℕ} [NeZero d]
    (u : Fin t → Step d) :
    IsNearestNeighborPath (prependWord u canonicalCont) := by
  refine ⟨(prependWord_apply_le u canonicalCont_zero 0).trans (wordPrefix_zero u), fun n ↦ ?_⟩
  rcases lt_or_ge n t with hlt | hge
  · refine ⟨u ⟨n, hlt⟩, ?_⟩
    have h1 := prependWord_apply_le u canonicalCont_zero ⟨n, Nat.lt_succ_of_lt hlt⟩
    have h2 := prependWord_apply_le u canonicalCont_zero ⟨n + 1, Nat.succ_lt_succ hlt⟩
    dsimp only at h1 h2; rw [h1, h2]
    exact wordPrefix_succ_eq_add_stepVec u ⟨n, hlt⟩
  · refine ⟨((0 : Fin d), true), ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [prependWord_add u canonicalCont m, show t + m + 1 = t + (m + 1) by omega,
      prependWord_add u canonicalCont (m + 1)]
    dsimp [canonicalCont]; rw [add_smul, one_smul]; abel

/-- Quenched transition weight of executing the finite step word `u : Fin t → Step d` from `0` in
environment `ω`. -/
def wordWeight {d : ℕ} (ω : Env d) {t : ℕ} (u : Fin t → Step d) : ℝ≥0∞ :=
  ∏ j : Fin t, (ω (wordPrefix u j.castSucc) : Measure (Step d)) {u j}

@[simp] theorem wordWeight_zero {d : ℕ} (ω : Env d) (u : Fin 0 → Step d) :
    wordWeight ω u = 1 := by simp [wordWeight]

/-- First-step factorization of `wordWeight ω u` for a nonempty word. -/
theorem wordWeight_succ {d t : ℕ} (ω : Env d) (u : Fin (t + 1) → Step d) :
    wordWeight ω u = (ω 0 : Measure (Step d)) {u 0} *
      wordWeight (coordShift (· + stepVec d (u 0)) ω) (Fin.tail u) := by
  rw [wordWeight, Fin.prod_univ_succ, Fin.castSucc_zero, wordPrefix_zero]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [coordShift_apply, wordPrefix, Fin.castSucc_succ, Fin.cons_succ, Fin.tail]
  rw [add_comm]

/-- Every quenched word transition weight is bounded above by `1`. -/
theorem wordWeight_le_one {d t : ℕ} (ω : Env d) (u : Fin t → Step d) :
    wordWeight ω u ≤ 1 :=
  Finset.prod_le_one fun _ _ ↦ le_trans (measure_mono (Set.subset_univ _)) (by simp)

private theorem quenchedPathLaw_eq_sum_one {d : ℕ} (ω : Env d) :
    quenchedPathLaw ω = ∑ e : Step d, ((ω 0 : Measure (Step d)) {e}) •
      (quenchedPathLaw (coordShift (· + stepVec d e) ω)).map (stepCons e) := by
  symm
  let M : Measure (ℕ → Site d) := ∑ e : Step d, ((ω 0 : Measure (Step d)) {e}) •
      (quenchedPathLaw (coordShift (· + stepVec d e) ω)).map (stepCons e)
  have : IsProbabilityMeasure M := ⟨by
    simp only [M, sum_apply, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_stepCons _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one, sum_measure_singleton, Finset.coe_univ]⟩
  have hlaw : HasLaw (fun x n ↦ x n) (quenchedPathLaw ω) M := by
    rw [quenchedPathLaw_def, TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (Measure.dirac (0 : Site d)) (rwreKernel ω) (fun n ↦ (measurable_pi_apply n).aemeasurable)]
    intro n w
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
      (fun k ↦ (measurable_pi_apply k).aemeasurable) w]
    simp only [M, sum_apply, smul_apply, smul_eq_mul]
    have hmeas_cyl (k : ℕ) (u : Fin (k + 1) → Site d) :
        MeasurableSet {x : ℕ → Site d | ∀ i : Fin (k + 1), x i.1 = u i} := by
      have hset : {x : ℕ → Site d | ∀ i : Fin (k + 1), x i.1 = u i} =
          ⋂ i : Fin (k + 1), (fun x : ℕ → Site d ↦ x i.1) ⁻¹' {u i} := by ext x; simp
      rw [hset]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (measurableSet_singleton (u i))
    cases n with
    | zero =>
      have h0 : ∀ e : Step d, ((quenchedPathLaw (coordShift (· + stepVec d e) ω)).map (stepCons e))
          {x : ℕ → Site d | ∀ i : Fin 1, x i.1 = w i} = Measure.dirac (0 : Site d) {w 0} := by
        intro e
        rw [Measure.map_apply (measurable_stepCons e) (hmeas_cyl 0 w)]
        by_cases hw0 : w 0 = 0
        · have huniv : stepCons e ⁻¹' {x : ℕ → Site d | ∀ i : Fin 1, x i.1 = w i} = Set.univ := by
            ext y; simp [Fin.forall_fin_one, stepCons, hw0]
          rw [huniv, measure_univ, hw0]; simp
        · have hemp : stepCons e ⁻¹' {x : ℕ → Site d | ∀ i : Fin 1, x i.1 = w i} = ∅ := by
            ext y; simp [Fin.forall_fin_one, stepCons, Ne.symm hw0]
          rw [hemp, measure_empty, Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hw0))]
      simp_rw [h0, ← Finset.sum_mul, sum_measure_singleton, Finset.coe_univ, measure_univ,
        one_mul, Fin.prod_univ_zero, mul_one]
    | succ m =>
      by_cases hw0 : w 0 = 0
      · rw [Measure.dirac_apply_of_mem (Set.mem_singleton_iff.mpr hw0.symm), one_mul,
          Fin.prod_univ_succ, Fin.castSucc_zero, hw0, rwreKernel_apply_singleton, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [zero_add, Measure.map_apply (measurable_stepCons e) (hmeas_cyl (m + 1) w)]
        let w' : Fin (m + 1) → Site d := fun j ↦ w j.succ - stepVec d e
        have hpre : stepCons e ⁻¹' {x : ℕ → Site d | ∀ i : Fin (m + 2), x i.1 = w i} =
            {y : ℕ → Site d | ∀ j : Fin (m + 1), y j.1 = w' j} := by
          ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, w']
          refine ⟨fun h j ↦ eq_sub_of_add_eq' (h j.succ), fun h i ↦ ?_⟩
          refine Fin.cases hw0.symm (fun j ↦ ?_) i; simp [stepCons, h j]
        have hpref := quenchedPathLaw_prefixLaw_singleton (coordShift (· + stepVec d e) ω) m w'
        rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
          (fun k ↦ (measurable_pi_apply k).aemeasurable) w'] at hpref
        rw [hpre, hpref]
        have h1eq : Fin.succ (0 : Fin (m + 1)) = 1 := rfl
        rw [h1eq]
        by_cases hw1 : stepVec d e = w 1
        · simp only [hw1, ↓reduceIte]
          have hw'0 : w' 0 = 0 := by dsimp [w']; rw [← hw1, sub_self]
          rw [Measure.dirac_apply_of_mem (Set.mem_singleton_iff.mpr hw'0.symm), one_mul]
          congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← stepLaw_apply_singleton_eq_rwreKernel, ← stepLaw_apply_singleton_eq_rwreKernel,
            coordShift_apply]
          dsimp [w']; rw [← hw1, sub_add_cancel]; congr 2; abel
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw1, zero_mul]
          have hw'0 : w' 0 ≠ 0 := fun h0 ↦ hw1 (eq_of_sub_eq_zero h0).symm
          rw [Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hw'0)),
            zero_mul, mul_zero]
      · rw [Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hw0)), zero_mul]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [Measure.map_apply (measurable_stepCons e) (hmeas_cyl (m + 1) w)]
        have hemp : stepCons e ⁻¹' {x : ℕ → Site d | ∀ i : Fin (m + 2), x i.1 = w i} = ∅ := by
          ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h; exact hw0 (h 0).symm
        rw [hemp, measure_empty, mul_zero]
  simpa using hlaw.map_eq

private theorem map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

/-- **`t`-step Markov decomposition of `quenchedPathLaw`**: decomposing `quenchedPathLaw ω` over all
initial words `u : Fin t → Step d` of length `t`. -/
theorem quenchedPathLaw_eq_sum_word {d : ℕ} (ω : Env d) (t : ℕ) :
    quenchedPathLaw ω = ∑ u : Fin t → Step d, wordWeight ω u •
      (quenchedPathLaw (coordShift (· + wordEnd u) ω)).map (prependWord u) := by
  induction t generalizing ω with
  | zero =>
    rw [Finset.univ_unique, Finset.sum_singleton]
    have h0 : wordEnd (default : Fin 0 → Step d) = 0 := rfl
    have hshift : coordShift (· + (0 : Site d)) ω = ω := by ext x : 1; simp [coordShift_apply]
    rw [h0, hshift]; simp [wordWeight_zero, prependWord]
  | succ t ih =>
    rw [quenchedPathLaw_eq_sum_one ω]
    have hbij : ∑ u : Fin (t + 1) → Step d, wordWeight ω u •
        (quenchedPathLaw (coordShift (· + wordEnd u) ω)).map (prependWord u) =
        ∑ e : Step d, ∑ v : Fin t → Step d, wordWeight ω (Fin.cons e v) •
          (quenchedPathLaw (coordShift (· + wordEnd (Fin.cons e v)) ω)).map
            (prependWord (Fin.cons e v)) := by
      rw [← (Fin.consEquiv fun _ : Fin (t + 1) ↦ Step d).sum_comp]
      exact Finset.sum_product (s := (Finset.univ : Finset (Step d)))
        (t := (Finset.univ : Finset (Fin t → Step d)))
        (f := fun p : Step d × (Fin t → Step d) ↦ wordWeight ω (Fin.cons p.1 p.2) •
          (quenchedPathLaw (coordShift (· + wordEnd (Fin.cons p.1 p.2)) ω)).map
            (prependWord (Fin.cons p.1 p.2)))
    rw [hbij]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ih (coordShift (· + stepVec d e) ω), map_finset_sum _ _ (measurable_stepCons e),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Measure.map_smul, smul_smul,
      Measure.map_map (measurable_stepCons e) (measurable_prependWord v)]
    · have hw : ((ω 0 : Measure (Step d)) {e}) *
          wordWeight (coordShift (· + stepVec d e) ω) v = wordWeight ω (Fin.cons e v) := by
        simpa [Fin.cons_zero, Fin.tail_cons] using (wordWeight_succ ω (Fin.cons e v)).symm
      have hshift : coordShift (· + wordEnd v) (coordShift (· + stepVec d e) ω) =
          coordShift (· + wordEnd (Fin.cons e v)) ω := by
        ext x : 1; simp only [coordShift_apply]
        have hend : wordEnd (Fin.cons e v) = stepVec d e + wordEnd v := rfl
        rw [hend]; congr 1; abel
      have hprep : (stepCons e ∘ prependWord v) = prependWord (Fin.cons e v) := by
        ext y n; simp [prependWord, Fin.tail_cons]
      rw [hw, hshift, hprep]
    · exact (measurable_stepCons e).aemeasurable

/-- Under `quenchedPathLaw ω`, almost every trajectory starts at the origin `0`. -/
theorem ae_apply_zero_quenchedPathLaw {d : ℕ} (ω : Env d) :
    ∀ᵐ x ∂quenchedPathLaw ω, x 0 = 0 := by
  by_cases hd : d = 0
  · subst hd; exact Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
  · have : NeZero d := ⟨hd⟩
    rw [ae_iff, quenchedPathLaw_eq_sum_one ω, sum_apply]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hms : MeasurableSet {x : ℕ → Site d | ¬ x 0 = 0} :=
      ((measurable_pi_apply 0) (measurableSet_singleton 0)).compl
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_stepCons e) hms]
    have hemp : stepCons e ⁻¹' {x : ℕ → Site d | ¬ x 0 = 0} = ∅ := by ext y; simp [stepCons]
    simp [hemp]

/-- Under `quenchedPathLaw ω`, almost every trajectory is a nearest-neighbor path started at `0`. -/
theorem ae_isNearestNeighborPath_quenchedPathLaw {d : ℕ} (ω : Env d) :
    ∀ᵐ x ∂quenchedPathLaw ω, IsNearestNeighborPath x := by
  have hstep : ∀ n : ℕ, ∀ᵐ x ∂quenchedPathLaw ω, ∃ e : Step d, x (n + 1) = x n + stepVec d e := by
    intro n
    have hms : MeasurableSet {x : ℕ → Site d | ¬ ∃ e : Step d, x (n + 1) = x n + stepVec d e} := by
      have : MeasurableAdd₂ (Site d) := ⟨Measurable.of_discrete⟩
      have hn : Measurable (fun x : ℕ → Site d ↦ x n) := measurable_pi_apply n
      have hset : {x : ℕ → Site d | ¬ ∃ e : Step d, x (n + 1) = x n + stepVec d e} =
          (⋃ e : Step d, {x | x (n + 1) = x n + stepVec d e})ᶜ := by ext x; simp
      rw [hset]
      exact (MeasurableSet.iUnion fun e ↦ measurableSet_eq_fun (measurable_pi_apply (n + 1))
        (hn.add_const (stepVec d e))).compl
    rw [ae_iff, quenchedPathLaw_eq_sum_word ω (n + 1), sum_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_prependWord u) hms]
    have hae0 : ∀ᵐ y ∂quenchedPathLaw (coordShift (· + wordEnd u) ω), y 0 = 0 :=
      ae_apply_zero_quenchedPathLaw _
    have hsub : prependWord u ⁻¹'
        {x : ℕ → Site d | ¬ ∃ e : Step d, x (n + 1) = x n + stepVec d e} ⊆
        {y : ℕ → Site d | ¬ y 0 = 0} := by
      intro y hy hy0; apply hy; refine ⟨u (Fin.last n), ?_⟩
      have h1 := prependWord_apply_le u hy0 ⟨n, by omega⟩
      have h2 := prependWord_apply_le u hy0 (Fin.last (n + 1))
      dsimp only [Fin.val_last] at h1 h2; rw [h1, h2]
      exact wordPrefix_succ_eq_add_stepVec u (Fin.last n)
    rw [measure_mono_null hsub (ae_iff.mp hae0), mul_zero]
  filter_upwards [ae_apply_zero_quenchedPathLaw ω, ae_all_iff.mpr hstep] with _ hx0 hxs
  exact ⟨hx0, hxs⟩

/-- Under `annealedPathLaw Q`, almost every trajectory is a nearest-neighbor path started at `0`. -/
theorem ae_isNearestNeighborPath_annealedPathLaw {d : ℕ} (Q : Measure (Env d)) :
    ∀ᵐ x ∂annealedPathLaw Q, IsNearestNeighborPath x :=
  (annealedPathLaw_ae_iff Q measurableSet_isNearestNeighborPath).mpr
    (Eventually.of_forall ae_isNearestNeighborPath_quenchedPathLaw)

/-- Any trajectory predicate depending only on `(x 0, …, x t)` is automatically measurable. -/
theorem measurableSet_of_prefix_congr {d : ℕ} (t : ℕ) {P : (ℕ → Site d) → Prop}
    (hP : ∀ x y : ℕ → Site d, (∀ j ≤ t, x j = y j) → (P x ↔ P y)) :
    MeasurableSet {x : ℕ → Site d | P x} := by
  let proj : (ℕ → Site d) → (Fin (t + 1) → Site d) := fun x j ↦ x j.1
  let Qp : (Fin (t + 1) → Site d) → Prop :=
    fun w ↦ P (fun n ↦ if h : n < t + 1 then w ⟨n, h⟩ else 0)
  have hproj : Measurable proj := measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1
  have hQp : MeasurableSet {w : Fin (t + 1) → Site d | Qp w} := (Set.to_countable _).measurableSet
  have heq : {x : ℕ → Site d | P x} = proj ⁻¹' {w | Qp w} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, proj, Qp]
    exact hP x _ fun j hj ↦ by simp [Nat.lt_succ_of_le hj]
  rw [heq]; exact hproj hQp

/-- Exact quenched factorization of the intersection of a `t`-prefix event with a shifted tail
event `pathDelta t ⁻¹' C`. -/
theorem quenchedPathLaw_prefix_inter_pathDelta {d : ℕ} (ω : Env d) (t : ℕ)
    {P : (ℕ → Site d) → Prop}
    (hP : ∀ x y : ℕ → Site d, (∀ j ≤ t, x j = y j) → (P x ↔ P y))
    {C : Set (ℕ → Site d)} (hC : MeasurableSet C) :
    quenchedPathLaw ω {x | P x ∧ pathDelta t x ∈ C} =
      ∑ u : Fin t → Step d,
        {u | P (prependWord u 0)}.indicator
          (fun u ↦ wordWeight ω u * quenchedPathLaw (coordShift (· + wordEnd u) ω) C) u := by
  have hms : MeasurableSet {x : ℕ → Site d | P x ∧ pathDelta t x ∈ C} :=
    (measurableSet_of_prefix_congr t hP).inter ((measurable_pathDelta t) hC)
  rw [quenchedPathLaw_eq_sum_word ω t, sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_prependWord u) hms]
  let μu := quenchedPathLaw (coordShift (· + wordEnd u) ω)
  have hae0 : ∀ᵐ y ∂μu, y 0 = 0 := ae_apply_zero_quenchedPathLaw _
  have hz0 : (0 : ℕ → Site d) 0 = 0 := rfl
  by_cases hPu : P (prependWord u 0)
  · rw [Set.indicator_of_mem (show u ∈ {u | P (prependWord u 0)} from hPu)]
    congr 1
    refine measure_congr (hae0.mono fun y hy0 ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, pathDelta_prependWord u hy0]
    refine ⟨fun h ↦ h.2, fun hCy ↦ ⟨?_, hCy⟩⟩
    refine (hP _ (prependWord u 0) fun j hj ↦ ?_).mpr hPu
    rw [prependWord_apply_le u hy0 ⟨j, Nat.lt_succ_of_le hj⟩,
      prependWord_apply_le u hz0 ⟨j, Nat.lt_succ_of_le hj⟩]
  · rw [Set.indicator_of_notMem (show u ∉ {u | P (prependWord u 0)} from hPu)]
    have hnull : μu (prependWord u ⁻¹' {x | P x ∧ pathDelta t x ∈ C}) = 0 := by
      refine measure_mono_null (s := prependWord u ⁻¹' {x | P x ∧ pathDelta t x ∈ C})
        (t := {y | ¬ y 0 = 0}) (fun y hy hy0 ↦ hPu ?_) (ae_iff.mp hae0)
      refine (hP (prependWord u 0) _ fun j hj ↦ ?_).mpr hy.1
      rw [prependWord_apply_le u hz0 ⟨j, Nat.lt_succ_of_le hj⟩,
        prependWord_apply_le u hy0 ⟨j, Nat.lt_succ_of_le hj⟩]
    rw [hnull, mul_zero]

private theorem lintegral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem measurable_wordWeight {d t : ℕ} (u : Fin t → Step d) :
    Measurable fun ω : Env d ↦ wordWeight ω u :=
  Finset.measurable_prod Finset.univ fun j _ ↦
    ((Measure.measurable_coe (measurableSet_singleton (u j))).comp
      measurable_subtype_coe).comp (measurable_pi_apply _)

/-- Under an i.i.d. product environment law, any measurable trajectory event of annealed measure `0`
pulling back along `pathDelta t` also has annealed measure `0`. -/
theorem annealed_preimage_pathDelta_eq_zero {d : ℕ}
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] (t : ℕ)
    {C : Set (ℕ → Site d)} (hC : MeasurableSet C)
    (h0 : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) C = 0) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) (pathDelta t ⁻¹' C) = 0 := by
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  have hmC : Measurable fun ω : Env d ↦ quenchedPathLaw ω C :=
    (Measure.measurable_coe hC).comp measurable_quenchedPathLaw
  have hQ_zero : ∀ᵐ ω ∂Q, quenchedPathLaw ω C = 0 := by
    rwa [annealedPathLaw_apply Q hC, lintegral_eq_zero_iff hmC] at h0
  have hm : MeasurableSet (pathDelta t ⁻¹' C) := (measurable_pathDelta t) hC
  rw [annealedPathLaw_apply Q hm]
  have h1 : ∀ ω : Env d, quenchedPathLaw ω (pathDelta t ⁻¹' C) =
      ∑ u : Fin t → Step d, wordWeight ω u *
        quenchedPathLaw (coordShift (· + wordEnd u) ω) C := fun ω ↦ by
    have h := quenchedPathLaw_prefix_inter_pathDelta ω t (P := fun _ ↦ True)
      (fun _ _ _ ↦ Iff.rfl) hC
    have hset : {x : ℕ → Site d | True ∧ pathDelta t x ∈ C} = pathDelta t ⁻¹' C := by ext x; simp
    rw [hset] at h; simpa using h
  simp_rw [h1]
  have hm_term (u : Fin t → Step d) : Measurable fun ω : Env d ↦
      wordWeight ω u * quenchedPathLaw (coordShift (· + wordEnd u) ω) C := by
    have hq : Measurable fun ω : Env d ↦ quenchedPathLaw (coordShift (· + wordEnd u) ω) C :=
      hmC.comp (measurable_coordShift (· + wordEnd u))
    exact (measurable_wordWeight u).mul hq
  rw [lintegral_sum_finset Q _ fun u _ ↦ hm_term u]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hmp : MeasurePreserving (coordShift (· + wordEnd u)) Q Q :=
    measurePreserving_coordShift_infinitePi ν (add_left_injective (wordEnd u))
  have hae_u : ∀ᵐ ω ∂Q, quenchedPathLaw (coordShift (· + wordEnd u) ω) C = 0 :=
    hmp.quasiMeasurePreserving.ae hQ_zero
  exact (lintegral_eq_zero_iff (hm_term u)).mpr (hae_u.mono fun _ hω ↦ by simp [hω])

/-! ### 2. Half-Space Quenched Locality and Annealed `infinitePi` Factorizations -/

private def clampEnv {d : ℕ} (i : Fin d) (l : ℤ) (μ₀ : LocalEnv d) (ω : Env d) : Env d :=
  fun z ↦ if l ≤ z i then ω z else μ₀

private theorem measurable_blockSigma_wordWeight {d t : ℕ} (i : Fin d) (l : ℤ)
    (u : Fin t → Step d) (hlt : ∀ j : Fin t, wordPrefix u j.castSucc i < l) :
    Measurable[TauCeti.Probability.blockSigma (fun (z : Site d) (ω : Env d) ↦ ω z)
      {z : Site d | z i < l}] (fun ω : Env d ↦ wordWeight ω u) := by
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  have hmem : wordPrefix u j.castSucc ∈ {z : Site d | z i < l} := hlt j
  have hm1 : Measurable[TauCeti.Probability.blockSigma (fun (z : Site d) (ω : Env d) ↦ ω z)
      {z : Site d | z i < l}] (fun ω : Env d ↦ ω (wordPrefix u j.castSucc)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (z : Site d) (ω : Env d) ↦ ω z) hmem
  exact ((Measure.measurable_coe (measurableSet_singleton (u j))).comp measurable_subtype_coe).comp
    hm1

private theorem measurable_blockSigma_clampEnv {d : ℕ} (i : Fin d) (l : ℤ) (μ₀ : LocalEnv d) :
    Measurable[TauCeti.Probability.blockSigma (fun (z : Site d) (ω : Env d) ↦ ω z)
      {z : Site d | l ≤ z i}] (clampEnv i l μ₀) := by
  let mS : MeasurableSpace (Env d) :=
    TauCeti.Probability.blockSigma (fun (z : Site d) (ω : Env d) ↦ ω z) {z : Site d | l ≤ z i}
  refine @measurable_pi_iff (Env d) (Site d) (fun _ ↦ LocalEnv d) mS _ |>.2 fun z ↦ ?_
  by_cases hz : l ≤ z i
  · have hfun : (fun ω : Env d ↦ clampEnv i l μ₀ ω z) = fun ω ↦ ω z := by ext ω; simp [clampEnv, hz]
    rw [hfun]
    exact TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (w : Site d) (ω : Env d) ↦ ω w) hz
  · have hfun : (fun ω : Env d ↦ clampEnv i l μ₀ ω z) = fun _ ↦ μ₀ := by ext ω; simp [clampEnv, hz]
    rw [hfun]; exact @measurable_const (LocalEnv d) (Env d) _ mS μ₀

/-- Quenched cylinder probability of a `t`-prefix event staying in `{z | 0 ≤ z i}` before `t`
depends only on `(ω z)_{0 ≤ z i}`. -/
theorem quenchedPathLaw_prefix_congr_of_nonneg {d : ℕ} [NeZero d] {ω₁ ω₂ : Env d} {i : Fin d}
    (hω : ∀ z : Site d, 0 ≤ z i → ω₁ z = ω₂ z) (t : ℕ) {P : (ℕ → Site d) → Prop}
    (hP : ∀ x y : ℕ → Site d, (∀ j ≤ t, x j = y j) → (P x ↔ P y))
    (hnonneg : ∀ x : ℕ → Site d, IsNearestNeighborPath x → P x → ∀ j < t, 0 ≤ x j i) :
    quenchedPathLaw ω₁ {x | P x} = quenchedPathLaw ω₂ {x | P x} := by
  have h1 := quenchedPathLaw_prefix_inter_pathDelta ω₁ t hP MeasurableSet.univ
  have h2 := quenchedPathLaw_prefix_inter_pathDelta ω₂ t hP MeasurableSet.univ
  have huniv : {x : ℕ → Site d | P x ∧ pathDelta t x ∈ Set.univ} = {x | P x} := by ext x; simp
  rw [huniv] at h1 h2; rw [h1, h2]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hPu : P (prependWord u 0)
  · rw [Set.indicator_of_mem (show u ∈ {u | P (prependWord u 0)} from hPu),
      Set.indicator_of_mem (show u ∈ {u | P (prependWord u 0)} from hPu),
      measure_univ, measure_univ, mul_one, mul_one]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hz0 : (0 : ℕ → Site d) 0 = 0 := rfl
    have hPu' : P (prependWord u canonicalCont) :=
      (hP (prependWord u canonicalCont) (prependWord u 0) fun k hk ↦ by
        rw [prependWord_apply_le u canonicalCont_zero ⟨k, Nat.lt_succ_of_le hk⟩,
          prependWord_apply_le u hz0 ⟨k, Nat.lt_succ_of_le hk⟩]).mpr hPu
    have hnn := hnonneg (prependWord u canonicalCont)
      (isNearestNeighborPath_prependWord_canonicalCont u) hPu' j.1 j.2
    have hcast := prependWord_apply_le u canonicalCont_zero j.castSucc
    dsimp only [Fin.val_castSucc] at hcast; rw [hcast] at hnn; rw [hω _ hnn]
  · rw [Set.indicator_of_notMem (show u ∉ {u | P (prependWord u 0)} from hPu),
      Set.indicator_of_notMem (show u ∉ {u | P (prependWord u 0)} from hPu)]

/-- Quenched probability of any measurable subset of `{y | ∀ n, 0 ≤ y n i}` depends only on
`(ω z)_{0 ≤ z i}`. -/
theorem quenchedPathLaw_inter_nonneg_congr {d : ℕ} [NeZero d] {ω₁ ω₂ : Env d} {i : Fin d}
    (hω : ∀ z : Site d, 0 ≤ z i → ω₁ z = ω₂ z) {C : Set (ℕ → Site d)} (hC : MeasurableSet C) :
    quenchedPathLaw ω₁ (C ∩ {y | ∀ n : ℕ, 0 ≤ y n i}) =
      quenchedPathLaw ω₂ (C ∩ {y | ∀ n : ℕ, 0 ≤ y n i}) := by
  let S : Set (ℕ → Site d) := {y | ∀ n : ℕ, 0 ≤ y n i}
  suffices hrest : (quenchedPathLaw ω₁).restrict S = (quenchedPathLaw ω₂).restrict S by
    simpa only [Measure.restrict_apply hC] using
      congrArg (fun μ : Measure (ℕ → Site d) ↦ μ C) hrest
  have hfin (ω : Env d) (B : Set (ℕ → Site d)) (N : ℕ)
      (hB : ∀ x y : ℕ → Site d, (∀ j ≤ N, x j = y j) → (x ∈ B ↔ y ∈ B)) :
      ((quenchedPathLaw ω).restrict S) B =
        ⨅ n : ℕ, quenchedPathLaw ω {y | y ∈ B ∧ ∀ m ≤ N + n, 0 ≤ y m i} := by
    have hBm : MeasurableSet B := measurableSet_of_prefix_congr N hB
    rw [Measure.restrict_apply hBm]
    let seq : ℕ → Set (ℕ → Site d) := fun n ↦ {y | y ∈ B ∧ ∀ m ≤ N + n, 0 ≤ y m i}
    have hseq_anti : Antitone seq := fun _ _ hab _ hy ↦ ⟨hy.1, fun m hm ↦ hy.2 m (by omega)⟩
    have hseq_meas : ∀ n, NullMeasurableSet (seq n) (quenchedPathLaw ω) := fun n ↦
      (measurableSet_of_prefix_congr (N + n) fun x y hxy ↦
        and_congr (hB x y fun j hj ↦ hxy j (by omega))
          (forall₂_congr fun m hm ↦ by rw [hxy m hm])).nullMeasurableSet
    have hinter : B ∩ S = ⋂ n : ℕ, seq n := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_iInter, seq, S, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hyB, hyS⟩ _ ↦ ⟨hyB, fun m _ ↦ hyS m⟩,
        fun h ↦ ⟨(h 0).1, fun m ↦ (h m).2 m (by omega)⟩⟩
    rw [hinter, MeasureTheory.measure_iInter_eq_iInf_measure_iInter_le hseq_meas
      ⟨0, measure_ne_top _ _⟩]
    refine iInf_congr fun n ↦ congrArg (quenchedPathLaw ω) ?_
    exact Set.Subset.antisymm (fun _ hy ↦ Set.mem_iInter₂.mp hy n le_rfl)
      (Set.subset_iInter₂ fun _ hj ↦ hseq_anti hj)
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders fun _ : ℕ ↦ Site d)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun B hB ↦ ?_) ?_
  · obtain ⟨J, A, -, rfl⟩ := (mem_measurableCylinders B).mp hB
    let N := J.sup id
    have hJ : ∀ m ∈ J, m ≤ N := fun _ hm ↦ Finset.le_sup (f := id) hm
    have hB_congr : ∀ x y : ℕ → Site d, (∀ j ≤ N, x j = y j) →
        (x ∈ cylinder J A ↔ y ∈ cylinder J A) := fun x y hxy ↦ by
      simp only [cylinder, Set.mem_preimage]
      rw [show J.restrict x = J.restrict y from funext fun m ↦ hxy m.1 (hJ m.1 m.2)]
    rw [hfin ω₁ _ N hB_congr, hfin ω₂ _ N hB_congr]
    refine iInf_congr fun n ↦ quenchedPathLaw_prefix_congr_of_nonneg hω (N + n)
      (fun x y hxy ↦ and_congr (hB_congr x y fun j hj ↦ hxy j (by omega))
        (forall₂_congr fun m hm ↦ by rw [hxy m hm]))
      (fun _ _ hx j hj ↦ hx.2 j (by omega))
  · rw [hfin ω₁ Set.univ 0 (fun _ _ _ ↦ Iff.rfl), hfin ω₂ Set.univ 0 (fun _ _ _ ↦ Iff.rfl)]
    refine iInf_congr fun n ↦ quenchedPathLaw_prefix_congr_of_nonneg hω n
      (fun x y hxy ↦ by
        simp only [zero_add, Set.mem_univ, true_and]
        exact forall₂_congr fun m hm ↦ by rw [hxy m hm])
      (fun _ _ hx j hj ↦ hx.2 j (by omega))

private theorem lintegral_wordWeight_mul_nonneg_local {d t : ℕ} [NeZero d] (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] (u : Fin t → Step d) (a : Site d)
    (hlt : ∀ j : Fin t, wordPrefix u j.castSucc i < a i)
    {C : Set (ℕ → Site d)} (hC : MeasurableSet C)
    (hCloc : ∀ ω₁ ω₂ : Env d, (∀ z : Site d, 0 ≤ z i → ω₁ z = ω₂ z) →
      quenchedPathLaw ω₁ C = quenchedPathLaw ω₂ C) :
    ∫⁻ ω, wordWeight ω u * quenchedPathLaw (coordShift (· + a) ω) C
      ∂(Measure.infinitePi fun _ : Site d ↦ ν) =
      (∫⁻ ω, wordWeight ω u ∂(Measure.infinitePi fun _ : Site d ↦ ν)) *
        annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) C := by
  let Q : Measure (Env d) := Measure.infinitePi fun _ : Site d ↦ ν
  let μ₀ : LocalEnv d := diracStep ((0 : Fin d), true)
  let l : ℤ := a i
  have hmC : Measurable fun ω : Env d ↦ quenchedPathLaw ω C :=
    (Measure.measurable_coe hC).comp measurable_quenchedPathLaw
  let g_clamp : Env d → ℝ≥0∞ := fun ω ↦
    quenchedPathLaw (coordShift (· + a) (clampEnv i l μ₀ ω)) C
  have hg_eq : ∀ ω : Env d,
      quenchedPathLaw (coordShift (· + a) ω) C = g_clamp ω := fun ω ↦ by
    refine hCloc _ _ fun z hz ↦ ?_
    have hzl : l ≤ (z + a) i := by dsimp [l]; omega
    simp only [coordShift_apply, clampEnv, hzl, ↓reduceIte]
  simp_rw [hg_eq]
  let Z : Site d → Env d → LocalEnv d := fun z ω ↦ ω z
  have hZ_indep : iIndepFun Z Q :=
    iIndepFun_infinitePi (P := fun _ : Site d ↦ ν) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hdisj : Disjoint {z : Site d | z i < l} {z : Site d | l ≤ z i} :=
    Set.disjoint_left.mpr fun _ (h1 : _ < l) (h2 : l ≤ _) ↦ not_le_of_gt h1 h2
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep
    (fun z ↦ measurable_pi_apply z) hdisj
  have hg_meas : Measurable[TauCeti.Probability.blockSigma Z {z : Site d | l ≤ z i}] g_clamp :=
    (hmC.comp (measurable_coordShift (· + a))).comp (measurable_blockSigma_clampEnv i l μ₀)
  rw [ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (TauCeti.Probability.blockSigma_le _ fun z _ ↦ measurable_pi_apply z)
    (TauCeti.Probability.blockSigma_le _ fun z _ ↦ measurable_pi_apply z)
    hind (measurable_blockSigma_wordWeight i l u hlt) hg_meas]
  congr 1
  simp_rw [← hg_eq]
  have hmp : MeasurePreserving (coordShift (· + a)) Q Q :=
    measurePreserving_coordShift_infinitePi ν (add_left_injective a)
  exact (hmp.lintegral_comp hmC).trans (annealedPathLaw_apply Q hC).symm

private theorem annealedPathLaw_prefix_eq_sum {d : ℕ} (Q : Measure (Env d)) (t : ℕ)
    {P : (ℕ → Site d) → Prop}
    (hP : ∀ x y : ℕ → Site d, (∀ j ≤ t, x j = y j) → (P x ↔ P y)) :
    annealedPathLaw Q {x | P x} =
      ∑ u : Fin t → Step d, {u | P (prependWord u 0)}.indicator
        (fun u ↦ ∫⁻ ω, wordWeight ω u ∂Q) u := by
  rw [annealedPathLaw_apply Q (measurableSet_of_prefix_congr t hP)]
  have hP_sum : ∀ ω : Env d, quenchedPathLaw ω {x | P x} =
      ∑ u : Fin t → Step d, {u | P (prependWord u 0)}.indicator (fun u ↦ wordWeight ω u) u := by
    intro ω
    have h := quenchedPathLaw_prefix_inter_pathDelta ω t hP MeasurableSet.univ
    have huniv : {x : ℕ → Site d | P x ∧ pathDelta t x ∈ Set.univ} = {x | P x} := by ext x; simp
    rw [huniv] at h; rw [h]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hPu : P (prependWord u 0)
    · simp [Set.indicator_of_mem (show u ∈ {u | P (prependWord u 0)} from hPu)]
    · simp [Set.indicator_of_notMem (show u ∉ {u | P (prependWord u 0)} from hPu)]
  simp_rw [hP_sum]
  rw [lintegral_sum_finset Q _ fun u _ ↦ by
    by_cases hPu : P (prependWord u 0)
    · simp_rw [Set.indicator_of_mem (show u ∈ {u | P (prependWord u 0)} from hPu)]
      exact measurable_wordWeight u
    · simp_rw [Set.indicator_of_notMem (show u ∉ {u | P (prependWord u 0)} from hPu)]
      exact measurable_const]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hPu : P (prependWord u 0)
  · simp [Set.indicator_of_mem (show u ∈ {u | P (prependWord u 0)} from hPu)]
  · simp [Set.indicator_of_notMem (show u ∉ {u | P (prependWord u 0)} from hPu)]

/-- **Master Half-Space Annealed Factorization**: under an i.i.d. product environment law
`Q = Measure.infinitePi (fun _ ↦ ν)`, if `quenchedPathLaw ω C` depends only on `(ω z)_{0 ≤ z i}`,
then for every `t`-prefix event `P` whose nearest-neighbor trajectories stay strictly below `x t i`
before time `t`, the annealed probability of `{x | P x ∧ pathDelta t x ∈ C}` factors as a
product. -/
theorem annealedPathLaw_prefix_inter_of_nonneg_local {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] (t : ℕ)
    {P : (ℕ → Site d) → Prop}
    (hP : ∀ x y : ℕ → Site d, (∀ j ≤ t, x j = y j) → (P x ↔ P y))
    (hstrict : ∀ x : ℕ → Site d, IsNearestNeighborPath x → P x → ∀ j < t, x j i < x t i)
    {C : Set (ℕ → Site d)} (hC : MeasurableSet C)
    (hCloc : ∀ ω₁ ω₂ : Env d, (∀ z : Site d, 0 ≤ z i → ω₁ z = ω₂ z) →
      quenchedPathLaw ω₁ C = quenchedPathLaw ω₂ C) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) {x | P x ∧ pathDelta t x ∈ C} =
      annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) {x | P x} *
        annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) C := by
  have : NeZero d := neZero_of_measure_localEnv ν
  let Q : Measure (Env d) := Measure.infinitePi fun _ : Site d ↦ ν
  have hms_inter : MeasurableSet {x : ℕ → Site d | P x ∧ pathDelta t x ∈ C} :=
    (measurableSet_of_prefix_congr t hP).inter ((measurable_pathDelta t) hC)
  rw [annealedPathLaw_apply Q hms_inter, annealedPathLaw_prefix_eq_sum Q t hP, Finset.sum_mul]
  simp_rw [quenchedPathLaw_prefix_inter_pathDelta _ t hP hC]
  have hm_q (u : Fin t → Step d) :
      Measurable fun ω : Env d ↦ quenchedPathLaw (coordShift (· + wordEnd u) ω) C :=
    ((Measure.measurable_coe hC).comp measurable_quenchedPathLaw).comp (measurable_coordShift _)
  rw [lintegral_sum_finset Q _ fun u _ ↦ by
    by_cases hPu : P (prependWord u 0)
    · simp_rw [Set.indicator_of_mem (show u ∈ {u | P (prependWord u 0)} from hPu)]
      exact (measurable_wordWeight u).mul (hm_q u)
    · simp_rw [Set.indicator_of_notMem (show u ∉ {u | P (prependWord u 0)} from hPu)]
      exact measurable_const]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hPu : P (prependWord u 0)
  · simp_rw [Set.indicator_of_mem (show u ∈ {u | P (prependWord u 0)} from hPu)]
    have hz0 : (0 : ℕ → Site d) 0 = 0 := rfl
    have hPu' : P (prependWord u canonicalCont) :=
      (hP (prependWord u canonicalCont) (prependWord u 0) fun k hk ↦ by
        rw [prependWord_apply_le u canonicalCont_zero ⟨k, Nat.lt_succ_of_le hk⟩,
          prependWord_apply_le u hz0 ⟨k, Nat.lt_succ_of_le hk⟩]).mpr hPu
    have hlt : ∀ j : Fin t, wordPrefix u j.castSucc i < wordEnd u i := fun j ↦ by
      have hs := hstrict (prependWord u canonicalCont)
        (isNearestNeighborPath_prependWord_canonicalCont u) hPu' j.1 j.2
      have h1 := prependWord_apply_le u canonicalCont_zero j.castSucc
      have h2 := prependWord_apply_le u canonicalCont_zero (Fin.last t)
      dsimp only [Fin.val_castSucc, Fin.val_last] at h1 h2; rwa [h1, h2] at hs
    exact lintegral_wordWeight_mul_nonneg_local i ν u (wordEnd u) hlt hC hCloc
  · simp_rw [Set.indicator_of_notMem (show u ∉ {u | P (prependWord u 0)} from hPu)]; simp

/-- **Half-Space Annealed Gap Upper Bound**: allowing `r` unconstrained intermediate steps between
a strict coordinate record `t` and a `{z | 0 ≤ z i}`-local tail event at time `t + r` with
`x t i ≤ x (t + r) i` multiplies the annealed product bound by at most `(2d)^r`. -/
theorem annealedPathLaw_prefix_gap_le_of_nonneg_local {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] (t r : ℕ)
    {P : (ℕ → Site d) → Prop}
    (hP : ∀ x y : ℕ → Site d, (∀ j ≤ t, x j = y j) → (P x ↔ P y))
    (hstrict : ∀ x : ℕ → Site d, IsNearestNeighborPath x → P x → ∀ j < t, x j i < x t i)
    {C : Set (ℕ → Site d)} (hC : MeasurableSet C)
    (hCloc : ∀ ω₁ ω₂ : Env d, (∀ z : Site d, 0 ≤ z i → ω₁ z = ω₂ z) →
      quenchedPathLaw ω₁ C = quenchedPathLaw ω₂ C) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
        {x | P x ∧ x t i ≤ x (t + r) i ∧ pathDelta (t + r) x ∈ C} ≤
      ((Fintype.card (Step d) : ℝ≥0∞) ^ r) *
        annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) {x | P x} *
        annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) C := by
  have : NeZero d := neZero_of_measure_localEnv ν
  let Q : Measure (Env d) := Measure.infinitePi fun _ : Site d ↦ ν
  let E : Set (ℕ → Site d) := {x | P x ∧ x t i ≤ x (t + r) i ∧ pathDelta (t + r) x ∈ C}
  let Tail : Set (ℕ → Site d) := {y | 0 ≤ y r i ∧ pathDelta r y ∈ C}
  have hTail_meas : MeasurableSet Tail :=
    (measurableSet_of_prefix_congr r fun x y hxy ↦ by rw [hxy r le_rfl]).inter
      ((measurable_pathDelta r) hC)
  have hE_eq : E = {x | P x ∧ pathDelta t x ∈ Tail} := by
    ext x
    simp only [E, Tail, Set.mem_ofPred_eq, pathDelta_apply, Pi.sub_apply, sub_nonneg,
      pathDelta_pathDelta]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact (measurableSet_of_prefix_congr t hP).inter ((measurable_pathDelta t) hTail_meas)
  have hTail_le (ω : Env d) (u₁ : Fin t → Step d) :
      quenchedPathLaw (coordShift (· + wordEnd u₁) ω) Tail ≤
        ∑ u₂ : Fin r → Step d,
          {u₂ | 0 ≤ wordEnd u₂ i}.indicator
            (fun u₂ ↦ quenchedPathLaw (coordShift (· + (wordEnd u₁ + wordEnd u₂)) ω) C) u₂ := by
    have h := quenchedPathLaw_prefix_inter_pathDelta (coordShift (· + wordEnd u₁) ω) r
      (P := fun y ↦ 0 ≤ y r i) (fun x y hxy ↦ by rw [hxy r le_rfl]) hC
    change quenchedPathLaw (coordShift (· + wordEnd u₁) ω)
        {y | 0 ≤ y r i ∧ pathDelta r y ∈ C} ≤ _
    rw [h]
    refine Finset.sum_le_sum fun u₂ _ ↦ ?_
    have hr0 : prependWord u₂ (0 : ℕ → Site d) r = wordEnd u₂ := by
      simpa using prependWord_add u₂ 0 0
    have hsh : coordShift (· + wordEnd u₂) (coordShift (· + wordEnd u₁) ω) =
        coordShift (· + (wordEnd u₁ + wordEnd u₂)) ω := by
      ext z : 1; simp only [coordShift_apply]; congr 1; abel
    by_cases hu₂ : 0 ≤ wordEnd u₂ i
    · have hu₂' : 0 ≤ prependWord u₂ (0 : ℕ → Site d) r i := by rwa [hr0]
      rw [Set.indicator_of_mem (show u₂ ∈ {u₂ | 0 ≤ prependWord u₂ 0 r i} from hu₂'),
        Set.indicator_of_mem (show u₂ ∈ {u₂ | 0 ≤ wordEnd u₂ i} from hu₂), hsh]
      exact mul_le_of_le_one_left' (wordWeight_le_one _ u₂)
    · have hu₂' : ¬ 0 ≤ prependWord u₂ (0 : ℕ → Site d) r i := by rwa [hr0]
      rw [Set.indicator_of_notMem (show u₂ ∉ {u₂ | 0 ≤ prependWord u₂ 0 r i} from hu₂'),
        Set.indicator_of_notMem (show u₂ ∉ {u₂ | 0 ≤ wordEnd u₂ i} from hu₂)]
  have hQ_pointwise (ω : Env d) :
      quenchedPathLaw ω E ≤
        ∑ u₁ : Fin t → Step d, ∑ u₂ : Fin r → Step d,
          {u₁ | P (prependWord u₁ 0)}.indicator (fun u₁ ↦
            {u₂ | 0 ≤ wordEnd u₂ i}.indicator (fun u₂ ↦
              wordWeight ω u₁ *
                quenchedPathLaw (coordShift (· + (wordEnd u₁ + wordEnd u₂)) ω) C) u₂) u₁ := by
    rw [hE_eq, quenchedPathLaw_prefix_inter_pathDelta ω t hP hTail_meas]
    refine Finset.sum_le_sum fun u₁ _ ↦ ?_
    by_cases hPu₁ : P (prependWord u₁ 0)
    · rw [Set.indicator_of_mem (show u₁ ∈ {u₁ | P (prependWord u₁ 0)} from hPu₁)]
      simp_rw [Set.indicator_of_mem (show u₁ ∈ {u₁ | P (prependWord u₁ 0)} from hPu₁)]
      calc wordWeight ω u₁ * quenchedPathLaw (coordShift (· + wordEnd u₁) ω) Tail
          ≤ wordWeight ω u₁ * ∑ u₂ : Fin r → Step d,
              {u₂ | 0 ≤ wordEnd u₂ i}.indicator
                (fun u₂ ↦ quenchedPathLaw (coordShift (· + (wordEnd u₁ + wordEnd u₂)) ω) C) u₂ :=
            mul_le_mul_right (hTail_le ω u₁) _
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
            by_cases hu₂ : 0 ≤ wordEnd u₂ i
            · simp [Set.indicator_of_mem (show u₂ ∈ {u₂ | 0 ≤ wordEnd u₂ i} from hu₂)]
            · simp [Set.indicator_of_notMem (show u₂ ∉ {u₂ | 0 ≤ wordEnd u₂ i} from hu₂)]
    · rw [Set.indicator_of_notMem (show u₁ ∉ {u₁ | P (prependWord u₁ 0)} from hPu₁)]; simp
  have hm_q (a : Site d) :
      Measurable fun ω : Env d ↦ quenchedPathLaw (coordShift (· + a) ω) C :=
    ((Measure.measurable_coe hC).comp measurable_quenchedPathLaw).comp (measurable_coordShift _)
  have hm_inner (u₁ : Fin t → Step d) (u₂ : Fin r → Step d) :
      Measurable fun ω : Env d ↦
        {u₁ | P (prependWord u₁ 0)}.indicator (fun u₁ ↦
          {u₂ | 0 ≤ wordEnd u₂ i}.indicator (fun u₂ ↦
            wordWeight ω u₁ *
              quenchedPathLaw (coordShift (· + (wordEnd u₁ + wordEnd u₂)) ω) C) u₂) u₁ := by
    by_cases hPu₁ : P (prependWord u₁ 0)
    · simp_rw [Set.indicator_of_mem (show u₁ ∈ {u₁ | P (prependWord u₁ 0)} from hPu₁)]
      by_cases hu₂ : 0 ≤ wordEnd u₂ i
      · simp_rw [Set.indicator_of_mem (show u₂ ∈ {u₂ | 0 ≤ wordEnd u₂ i} from hu₂)]
        exact (measurable_wordWeight u₁).mul (hm_q _)
      · simp_rw [Set.indicator_of_notMem (show u₂ ∉ {u₂ | 0 ≤ wordEnd u₂ i} from hu₂)]
        exact measurable_const
    · simp_rw [Set.indicator_of_notMem (show u₁ ∉ {u₁ | P (prependWord u₁ 0)} from hPu₁)]
      exact measurable_const
  rw [annealedPathLaw_apply Q hE_meas]
  calc ∫⁻ ω, quenchedPathLaw ω E ∂Q
      ≤ ∫⁻ ω, ∑ u₁ : Fin t → Step d, ∑ u₂ : Fin r → Step d,
          {u₁ | P (prependWord u₁ 0)}.indicator (fun u₁ ↦
            {u₂ | 0 ≤ wordEnd u₂ i}.indicator (fun u₂ ↦
              wordWeight ω u₁ *
                quenchedPathLaw (coordShift (· + (wordEnd u₁ + wordEnd u₂)) ω) C) u₂) u₁ ∂Q :=
        lintegral_mono hQ_pointwise
    _ = ∑ u₁ : Fin t → Step d, ∑ u₂ : Fin r → Step d, ∫⁻ ω,
          {u₁ | P (prependWord u₁ 0)}.indicator (fun u₁ ↦
            {u₂ | 0 ≤ wordEnd u₂ i}.indicator (fun u₂ ↦
              wordWeight ω u₁ *
                quenchedPathLaw (coordShift (· + (wordEnd u₁ + wordEnd u₂)) ω) C) u₂) u₁ ∂Q := by
        rw [lintegral_sum_finset Q _ fun u₁ _ ↦
          Finset.measurable_sum Finset.univ fun u₂ _ ↦ hm_inner u₁ u₂]
        exact Finset.sum_congr rfl fun u₁ _ ↦
          lintegral_sum_finset Q _ fun u₂ _ ↦ hm_inner u₁ u₂
    _ ≤ ∑ u₁ : Fin t → Step d, ∑ _u₂ : Fin r → Step d,
          ({u₁ | P (prependWord u₁ 0)}.indicator
            (fun u₁ ↦ ∫⁻ ω, wordWeight ω u₁ ∂Q) u₁) * annealedPathLaw Q C := by
        refine Finset.sum_le_sum fun u₁ _ ↦ Finset.sum_le_sum fun u₂ _ ↦ ?_
        by_cases hPu₁ : P (prependWord u₁ 0)
        · simp_rw [Set.indicator_of_mem (show u₁ ∈ {u₁ | P (prependWord u₁ 0)} from hPu₁)]
          by_cases hu₂ : 0 ≤ wordEnd u₂ i
          · simp_rw [Set.indicator_of_mem (show u₂ ∈ {u₂ | 0 ≤ wordEnd u₂ i} from hu₂)]
            have hz0 : (0 : ℕ → Site d) 0 = 0 := rfl
            have hPu₁' : P (prependWord u₁ canonicalCont) :=
              (hP (prependWord u₁ canonicalCont) (prependWord u₁ 0) fun k hk ↦ by
                rw [prependWord_apply_le u₁ canonicalCont_zero ⟨k, Nat.lt_succ_of_le hk⟩,
                  prependWord_apply_le u₁ hz0 ⟨k, Nat.lt_succ_of_le hk⟩]).mpr hPu₁
            have hlt : ∀ j : Fin t,
                wordPrefix u₁ j.castSucc i < (wordEnd u₁ + wordEnd u₂) i := fun j ↦ by
              have hs := hstrict (prependWord u₁ canonicalCont)
                (isNearestNeighborPath_prependWord_canonicalCont u₁) hPu₁' j.1 j.2
              have h1 := prependWord_apply_le u₁ canonicalCont_zero j.castSucc
              have h2 := prependWord_apply_le u₁ canonicalCont_zero (Fin.last t)
              dsimp only [Fin.val_castSucc, Fin.val_last] at h1 h2
              rw [h1, h2] at hs
              change wordPrefix u₁ j.castSucc i < wordPrefix u₁ (Fin.last t) i + wordEnd u₂ i
              omega
            exact le_of_eq (lintegral_wordWeight_mul_nonneg_local i ν u₁
              (wordEnd u₁ + wordEnd u₂) hlt hC hCloc)
          · simp_rw [Set.indicator_of_notMem (show u₂ ∉ {u₂ | 0 ≤ wordEnd u₂ i} from hu₂)]; simp
        · simp_rw [Set.indicator_of_notMem (show u₁ ∉ {u₁ | P (prependWord u₁ 0)} from hPu₁)]; simp
    _ = ((Fintype.card (Step d) : ℝ≥0∞) ^ r) *
          annealedPathLaw Q {x | P x} * annealedPathLaw Q C := by
        have hcard : (Fintype.card (Fin r → Step d) : ℝ≥0∞) =
            (Fintype.card (Step d) : ℝ≥0∞) ^ r := by simp
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
          annealedPathLaw_prefix_eq_sum Q t hP, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-! ### 3. Hitting Levels, Backtrack Times, and Slab Regeneration Stages -/

/-- First time `n : ℕ` at which coordinate `i` reaches `m ≤ x n i` (`⊤` if never). -/
def hitLevel {d : ℕ} (i : Fin d) (m : ℤ) (x : ℕ → Site d) : ℕ∞ :=
  by classical exact if h : ∃ n : ℕ, m ≤ x n i then (Nat.find h : ℕ∞) else ⊤

/-- First time `n : ℕ` at which coordinate `i` drops strictly below `x 0 i` (`⊤` if never). -/
def backtrackTime {d : ℕ} (i : Fin d) (x : ℕ → Site d) : ℕ∞ :=
  by classical exact if h : ∃ n : ℕ, x n i < x 0 i then (Nat.find h : ℕ∞) else ⊤

theorem hitLevel_eq_top_iff {d : ℕ} (i : Fin d) (m : ℤ) (x : ℕ → Site d) :
    hitLevel i m x = ⊤ ↔ ∀ n : ℕ, x n i < m := by
  classical
  simp only [hitLevel, dite_eq_right_iff, ENat.natCast_ne_top, imp_false, not_exists, not_le]

theorem hitLevel_ne_top_iff {d : ℕ} (i : Fin d) (m : ℤ) (x : ℕ → Site d) :
    hitLevel i m x ≠ ⊤ ↔ ∃ n : ℕ, m ≤ x n i := by
  rw [ne_eq, hitLevel_eq_top_iff]; push Not; rfl

theorem hitLevel_eq_coe_iff {d : ℕ} (i : Fin d) (m : ℤ) (x : ℕ → Site d) (t : ℕ) :
    hitLevel i m x = (t : ℕ∞) ↔ m ≤ x t i ∧ ∀ k < t, x k i < m := by
  classical
  simp only [hitLevel]
  split_ifs with h
  · rw [ENat.natCast_inj, Nat.find_eq_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ not_le
  · refine ⟨fun ht ↦ absurd ht.symm (ENat.natCast_ne_top t), ?_⟩
    rintro ⟨hmt, -⟩; exact absurd ⟨t, hmt⟩ h

/-- `hitLevel i m x = (t : ℕ∞)` depends only on `(x 0, …, x t)`. -/
theorem hitLevel_prefix_congr {d : ℕ} (i : Fin d) (m : ℤ) (t : ℕ)
    {x y : ℕ → Site d} (hxy : ∀ j ≤ t, x j = y j) :
    hitLevel i m x = (t : ℕ∞) ↔ hitLevel i m y = (t : ℕ∞) := by
  rw [hitLevel_eq_coe_iff, hitLevel_eq_coe_iff, hxy t le_rfl]
  exact and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ by rw [hxy k (Nat.le_of_lt hk)]

/-- Measurability of `{x | hitLevel i m x = (t : ℕ∞)}`. -/
theorem measurableSet_hitLevel_eq_coe {d : ℕ} (i : Fin d) (m : ℤ) (t : ℕ) :
    MeasurableSet {x : ℕ → Site d | hitLevel i m x = (t : ℕ∞)} :=
  measurableSet_of_prefix_congr t fun _ _ hxy ↦ hitLevel_prefix_congr i m t hxy

/-- Measurability of `{x | hitLevel i m x ≠ ⊤}`. -/
theorem measurableSet_hitLevel_ne_top {d : ℕ} (i : Fin d) (m : ℤ) :
    MeasurableSet {x : ℕ → Site d | hitLevel i m x ≠ ⊤} := by
  have heq : {x : ℕ → Site d | hitLevel i m x ≠ ⊤} =
      ⋃ t : ℕ, {x | hitLevel i m x = (t : ℕ∞)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨(hitLevel i m x).toNat, (ENat.natCast_toNat h).symm⟩,
      fun ⟨t, ht⟩ ↦ ht ▸ ENat.natCast_ne_top t⟩
  rw [heq]; exact MeasurableSet.iUnion (measurableSet_hitLevel_eq_coe i m)

/-- Measurability of `{x | hitLevel i m x = ⊤}`. -/
theorem measurableSet_hitLevel_eq_top {d : ℕ} (i : Fin d) (m : ℤ) :
    MeasurableSet {x : ℕ → Site d | hitLevel i m x = ⊤} := by
  have heq : {x : ℕ → Site d | hitLevel i m x = ⊤} =
      {x : ℕ → Site d | hitLevel i m x ≠ ⊤}ᶜ := by ext x; simp
  rw [heq]; exact (measurableSet_hitLevel_ne_top i m).compl

theorem backtrackTime_eq_top_iff {d : ℕ} (i : Fin d) (x : ℕ → Site d) :
    backtrackTime i x = ⊤ ↔ ∀ n : ℕ, x 0 i ≤ x n i := by
  classical
  simp only [backtrackTime, dite_eq_right_iff, ENat.natCast_ne_top, imp_false, not_exists, not_lt]

theorem backtrackTime_eq_coe_iff {d : ℕ} (i : Fin d) (x : ℕ → Site d) (t : ℕ) :
    backtrackTime i x = (t : ℕ∞) ↔ x t i < x 0 i ∧ ∀ k < t, x 0 i ≤ x k i := by
  classical
  simp only [backtrackTime]
  split_ifs with h
  · rw [ENat.natCast_inj, Nat.find_eq_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ not_lt
  · refine ⟨fun ht ↦ absurd ht.symm (ENat.natCast_ne_top t), ?_⟩
    rintro ⟨ht, -⟩; exact absurd ⟨t, ht⟩ h

/-- `backtrackTime i x = (t : ℕ∞)` depends only on `(x 0, …, x t)`. -/
theorem backtrackTime_prefix_congr {d : ℕ} (i : Fin d) (t : ℕ)
    {x y : ℕ → Site d} (hxy : ∀ j ≤ t, x j = y j) :
    backtrackTime i x = (t : ℕ∞) ↔ backtrackTime i y = (t : ℕ∞) := by
  rw [backtrackTime_eq_coe_iff, backtrackTime_eq_coe_iff, hxy t le_rfl, hxy 0 (Nat.zero_le t)]
  exact and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ by rw [hxy k (Nat.le_of_lt hk)]

/-- Measurability of `{x | backtrackTime i x = ⊤}`. -/
theorem measurableSet_backtrackTime_eq_top {d : ℕ} (i : Fin d) :
    MeasurableSet {x : ℕ → Site d | backtrackTime i x = ⊤} := by
  have heq : {x : ℕ → Site d | backtrackTime i x = ⊤} =
      ⋂ n : ℕ, {x : ℕ → Site d | x 0 i ≤ x n i} := by ext x; simp [backtrackTime_eq_top_iff]
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ ?_
  have hp : Measurable (fun x : ℕ → Site d ↦ (x 0, x n)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply n)
  exact hp ((Set.to_countable {p : Site d × Site d | p.1 i ≤ p.2 i}).measurableSet)

/-- Quenched probability of `C ∩ {y | backtrackTime i y = ⊤}` depends only on `(ω z)_{0 ≤ z i}`. -/
theorem quenchedPathLaw_inter_backtrackTime_eq_top_congr {d : ℕ} [NeZero d] {ω₁ ω₂ : Env d}
    {i : Fin d} (hω : ∀ z : Site d, 0 ≤ z i → ω₁ z = ω₂ z) {C : Set (ℕ → Site d)}
    (hC : MeasurableSet C) :
    quenchedPathLaw ω₁ (C ∩ {y | backtrackTime i y = ⊤}) =
      quenchedPathLaw ω₂ (C ∩ {y | backtrackTime i y = ⊤}) := by
  have hcongr (ω : Env d) :
      quenchedPathLaw ω (C ∩ {y | backtrackTime i y = ⊤}) =
        quenchedPathLaw ω (C ∩ {y | ∀ n : ℕ, 0 ≤ y n i}) :=
    measure_congr ((ae_apply_zero_quenchedPathLaw ω).mono fun y hy0 ↦ by
      simp [backtrackTime_eq_top_iff, hy0])
  rw [hcongr ω₁, hcongr ω₂]
  exact quenchedPathLaw_inter_nonneg_congr hω hC

theorem hitLevel_lt_backtrackTime_iff {d : ℕ} (i : Fin d) (m : ℤ) (y : ℕ → Site d) :
    hitLevel i m y < backtrackTime i y ↔
      ∃ t : ℕ, hitLevel i m y = (t : ℕ∞) ∧ ∀ k ≤ t, y 0 i ≤ y k i := by
  constructor
  · intro hlt
    have hne : hitLevel i m y ≠ ⊤ := ne_top_of_lt hlt
    set t := (hitLevel i m y).toNat
    have ht : hitLevel i m y = (t : ℕ∞) := (ENat.natCast_toNat hne).symm
    refine ⟨t, ht, fun k hk ↦ ?_⟩
    rw [ht] at hlt
    rcases eq_or_ne (backtrackTime i y) ⊤ with hbtop | hbne
    · exact (backtrackTime_eq_top_iff i y).mp hbtop k
    · set r := (backtrackTime i y).toNat
      have hr : backtrackTime i y = (r : ℕ∞) := (ENat.natCast_toNat hbne).symm
      rw [hr, ENat.natCast_lt_natCast] at hlt
      exact ((backtrackTime_eq_coe_iff i y r).mp hr).2 k (Nat.lt_of_le_of_lt hk hlt)
  · rintro ⟨t, ht, hnn⟩
    rw [ht]
    rcases eq_or_ne (backtrackTime i y) ⊤ with hbtop | hbne
    · rw [hbtop]; exact ENat.natCast_lt_top t
    · set r := (backtrackTime i y).toNat
      have hr : backtrackTime i y = (r : ℕ∞) := (ENat.natCast_toNat hbne).symm
      rw [hr, ENat.natCast_lt_natCast]
      by_contra! hle
      exact not_lt_of_ge (hnn r hle) ((backtrackTime_eq_coe_iff i y r).mp hr).1

/-- Measurability of `{y | hitLevel i m y < backtrackTime i y}`. -/
theorem measurableSet_hitLevel_lt_backtrackTime {d : ℕ} (i : Fin d) (m : ℤ) :
    MeasurableSet {y : ℕ → Site d | hitLevel i m y < backtrackTime i y} := by
  have heq : {y : ℕ → Site d | hitLevel i m y < backtrackTime i y} =
      ⋃ t : ℕ, {y | hitLevel i m y = (t : ℕ∞) ∧ ∀ k ≤ t, y 0 i ≤ y k i} := by
    ext y; simp [hitLevel_lt_backtrackTime_iff]
  rw [heq]
  refine MeasurableSet.iUnion fun t ↦ measurableSet_of_prefix_congr t fun x y hxy ↦ ?_
  refine and_congr (hitLevel_prefix_congr i m t hxy) (forall₂_congr fun k hk ↦ ?_)
  rw [hxy 0 (Nat.zero_le t), hxy k hk]

/-- Quenched probability of `{y | hitLevel i m y < backtrackTime i y}` depends only on
`(ω z)_{0 ≤ z i}`. -/
theorem quenchedPathLaw_hitLevel_lt_backtrackTime_congr {d : ℕ} [NeZero d] {ω₁ ω₂ : Env d}
    {i : Fin d} (hω : ∀ z : Site d, 0 ≤ z i → ω₁ z = ω₂ z) (m : ℤ) :
    quenchedPathLaw ω₁ {y | hitLevel i m y < backtrackTime i y} =
      quenchedPathLaw ω₂ {y | hitLevel i m y < backtrackTime i y} := by
  let S (t : ℕ) : Set (ℕ → Site d) :=
    {y | y 0 = 0 ∧ hitLevel i m y = (t : ℕ∞) ∧ ∀ k ≤ t, 0 ≤ y k i}
  have hS_meas (t : ℕ) : MeasurableSet (S t) :=
    measurableSet_of_prefix_congr t fun x y hxy ↦ by
      rw [hxy 0 (Nat.zero_le t)]
      exact and_congr_right fun _ ↦ and_congr (hitLevel_prefix_congr i m t hxy)
        (forall₂_congr fun k hk ↦ by rw [hxy k hk])
  have hS_disj : Pairwise fun t₁ t₂ ↦ Disjoint (S t₁) (S t₂) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ (hy1 : _ ∧ _ = _ ∧ _) (hy2 : _ ∧ _ = _ ∧ _) ↦
      hne (ENat.natCast_inj.mp (hy1.2.1.symm.trans hy2.2.1))
  have hdecomp (ω : Env d) :
      quenchedPathLaw ω {y | hitLevel i m y < backtrackTime i y} =
        ∑' t : ℕ, quenchedPathLaw ω (S t) := by
    have hcongr : quenchedPathLaw ω {y | hitLevel i m y < backtrackTime i y} =
        quenchedPathLaw ω (⋃ t : ℕ, S t) :=
      measure_congr ((ae_apply_zero_quenchedPathLaw ω).mono fun y hy0 ↦ by
        simp [S, hy0, hitLevel_lt_backtrackTime_iff])
    rw [hcongr, measure_iUnion hS_disj hS_meas]
  rw [hdecomp ω₁, hdecomp ω₂]
  refine tsum_congr fun t ↦ quenchedPathLaw_prefix_congr_of_nonneg hω t
    (fun x y hxy ↦ by
      rw [hxy 0 (Nat.zero_le t)]
      exact and_congr_right fun _ ↦ and_congr (hitLevel_prefix_congr i m t hxy)
        (forall₂_congr fun k hk ↦ by rw [hxy k hk]))
    (fun _ _ hy j hj ↦ hy.2.2 j (Nat.le_of_lt hj))

/-- Stage `k` trial pair `(S_k, R_k)` starting at threshold `x 0 i + m₀`. -/
def regenStage {d : ℕ} (i : Fin d) (m₀ : ℤ) : ℕ → (ℕ → Site d) → ℕ∞ × ℕ∞
  | 0, x =>
    let s := hitLevel i (x 0 i + m₀) x
    let r := match s with
      | ⊤ => ⊤
      | (t : ℕ) => (t : ℕ∞) + backtrackTime i (pathDelta t x)
    (s, r)
  | k + 1, x =>
    match (regenStage i m₀ k x).2 with
    | ⊤ => (⊤, ⊤)
    | (r : ℕ) =>
      let M := ((Finset.range (r + 1)).image (fun j ↦ x j i)).max' (by simp)
      let s := hitLevel i (M + 1) x
      let r' := match s with
        | ⊤ => ⊤
        | (t : ℕ) => (t : ℕ∞) + backtrackTime i (pathDelta t x)
      (s, r')

@[simp] theorem regenStage_zero_fst {d : ℕ} (i : Fin d) (m₀ : ℤ) (x : ℕ → Site d) :
    (regenStage i m₀ 0 x).1 = hitLevel i (x 0 i + m₀) x := (rfl)

/-- If stage `k` never backtracks (`R_k = ⊤`), stage `k + 1` arrival is `⊤`. -/
theorem regenStage_succ_fst_of_snd_eq_top {d : ℕ} (i : Fin d) (m₀ : ℤ) (k : ℕ)
    {x : ℕ → Site d} (hr : (regenStage i m₀ k x).2 = ⊤) :
    (regenStage i m₀ (k + 1) x).1 = ⊤ := by
  dsimp only [regenStage]; rw [hr]; rfl

/-- If stage `k` backtracks at finite time `r`, stage `k + 1` arrives at the first hit of
`1 + max_{j ≤ r} x j i`. -/
theorem regenStage_succ_fst_of_snd_eq_coe {d : ℕ} (i : Fin d) (m₀ : ℤ) (k r : ℕ)
    {x : ℕ → Site d} (hr : (regenStage i m₀ k x).2 = (r : ℕ∞)) :
    (regenStage i m₀ (k + 1) x).1 =
      hitLevel i (((Finset.range (r + 1)).image (fun j ↦ x j i)).max' (by simp) + 1) x := by
  dsimp only [regenStage]; rw [hr]

/-- Formula expressing `R_k` in terms of `S_k` and `backtrackTime i (pathDelta S_k x)`. -/
theorem regenStage_snd_eq {d : ℕ} (i : Fin d) (m₀ : ℤ) (k : ℕ) (x : ℕ → Site d) :
    (regenStage i m₀ k x).2 =
      match (regenStage i m₀ k x).1 with
      | ⊤ => ⊤
      | (t : ℕ) => (t : ℕ∞) + backtrackTime i (pathDelta t x) := by
  cases k with
  | zero => rfl
  | succ k => dsimp only [regenStage]; cases (regenStage i m₀ k x).2 <;> rfl

theorem regenStage_snd_eq_coe_iff {d : ℕ} (i : Fin d) (m₀ : ℤ) (k : ℕ)
    (x : ℕ → Site d) (r : ℕ) :
    (regenStage i m₀ k x).2 = (r : ℕ∞) ↔
      ∃ s : ℕ, s ≤ r ∧ (regenStage i m₀ k x).1 = (s : ℕ∞) ∧
        backtrackTime i (pathDelta s x) = ((r - s : ℕ) : ℕ∞) := by
  rw [regenStage_snd_eq]
  cases hs : (regenStage i m₀ k x).1 with
  | top =>
    exact ⟨fun h ↦ absurd h.symm (ENat.natCast_ne_top r),
      fun ⟨s, _, htop, _⟩ ↦ absurd htop.symm (ENat.natCast_ne_top s)⟩
  | coe s =>
    dsimp only
    cases hb : backtrackTime i (pathDelta s x) with
    | top =>
      rw [add_top]
      refine ⟨fun h ↦ absurd h.symm (ENat.natCast_ne_top r), fun ⟨s', _, hss', htop⟩ ↦ ?_⟩
      cases ENat.natCast_inj.mp hss'
      exact absurd (hb.symm.trans htop).symm (ENat.natCast_ne_top _)
    | coe b =>
      rw [← ENat.natCast_add, ENat.natCast_inj]
      constructor
      · rintro rfl
        exact ⟨s, Nat.le_add_right s b, rfl, by simp [hb]⟩
      · rintro ⟨s', _, hss', hb'⟩
        cases ENat.natCast_inj.mp hss'
        have hbeq : b = r - s := ENat.natCast_inj.mp (hb.symm.trans hb')
        omega

/-- Every finite arrival `S_{k+1} = t` strictly exceeds the preceding failure time `R_k = r`. -/
theorem regenStage_snd_lt_succ_fst {d : ℕ} (i : Fin d) (m₀ : ℤ) (k r t : ℕ)
    {x : ℕ → Site d} (hr : (regenStage i m₀ k x).2 = (r : ℕ∞))
    (ht : (regenStage i m₀ (k + 1) x).1 = (t : ℕ∞)) :
    r < t := by
  rw [regenStage_succ_fst_of_snd_eq_coe i m₀ k r hr] at ht
  by_contra! htr
  have hmem : x t i ∈ (Finset.range (r + 1)).image (fun j ↦ x j i) :=
    Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
  have hle := Finset.le_max' _ _ hmem
  have hge := ((hitLevel_eq_coe_iff _ _ x t).mp ht).1
  omega

/-- Prefix locality and strict record property of stage `k` arrival times `S_k = (t : ℕ∞)`. -/
theorem regenStage_props {d : ℕ} (i : Fin d) {m₀ : ℤ} (hm₀ : 1 ≤ m₀) (k : ℕ) :
    (∀ (t : ℕ) (x y : ℕ → Site d), (∀ j ≤ t, x j = y j) →
      ((regenStage i m₀ k x).1 = (t : ℕ∞) ↔ (regenStage i m₀ k y).1 = (t : ℕ∞))) ∧
    (∀ (t : ℕ) (x : ℕ → Site d), (regenStage i m₀ k x).1 = (t : ℕ∞) →
      1 ≤ t ∧ x 0 i + m₀ + (k : ℤ) ≤ x t i ∧ ∀ j < t, x j i < x t i) := by
  induction k with
  | zero =>
    refine ⟨fun t x y hxy ↦ ?_, fun t x ht ↦ ?_⟩
    · dsimp only [regenStage]
      rw [hxy 0 (Nat.zero_le t)]
      exact hitLevel_prefix_congr i (y 0 i + m₀) t hxy
    · dsimp only [regenStage] at ht
      obtain ⟨hge, hlt⟩ := (hitLevel_eq_coe_iff i (x 0 i + m₀) x t).mp ht
      have ht1 : 1 ≤ t := by by_contra! ht0; interval_cases t; omega
      exact ⟨ht1, by push_cast; omega, fun j hj ↦ lt_of_lt_of_le (hlt j hj) hge⟩
  | succ k ih =>
    obtain ⟨ih_congr, ih_rec⟩ := ih
    have hR_congr : ∀ (r : ℕ) (x y : ℕ → Site d), (∀ j ≤ r, x j = y j) →
        ((regenStage i m₀ k x).2 = (r : ℕ∞) ↔ (regenStage i m₀ k y).2 = (r : ℕ∞)) := by
      intro r x y hxy
      rw [regenStage_snd_eq_coe_iff, regenStage_snd_eq_coe_iff]
      refine exists_congr fun s ↦ and_congr_right fun hsr ↦ and_congr
        (ih_congr s x y fun j hj ↦ hxy j (le_trans hj hsr)) ?_
      exact backtrackTime_prefix_congr i (r - s) fun j hj ↦ by
        simp only [pathDelta_apply, hxy (s + j) (by omega), hxy s hsr]
    refine ⟨fun t x y hxy ↦ ?_, fun t x ht ↦ ?_⟩
    · have hiff (x y : ℕ → Site d) (hxy : ∀ j ≤ t, x j = y j) :
          (regenStage i m₀ (k + 1) x).1 = (t : ℕ∞) →
            (regenStage i m₀ (k + 1) y).1 = (t : ℕ∞) := by
        cases hr : (regenStage i m₀ k x).2 with
        | top =>
          rw [regenStage_succ_fst_of_snd_eq_top i m₀ k hr]
          exact fun htop ↦ absurd htop.symm (ENat.natCast_ne_top t)
        | coe r =>
          intro hhit
          have hrt : r < t := regenStage_snd_lt_succ_fst i m₀ k r t hr hhit
          have hry : (regenStage i m₀ k y).2 = (r : ℕ∞) :=
            (hR_congr r x y fun j hj ↦ hxy j (by omega)).mp hr
          rw [regenStage_succ_fst_of_snd_eq_coe i m₀ k r hr] at hhit
          rw [regenStage_succ_fst_of_snd_eq_coe i m₀ k r hry]
          have himg : (Finset.range (r + 1)).image (fun j ↦ x j i) =
              (Finset.range (r + 1)).image (fun j ↦ y j i) :=
            Finset.image_congr fun j hj ↦ by
              have hjr := Finset.mem_range.mp hj
              rw [hxy j (by omega)]
          simp_rw [himg] at hhit
          exact (hitLevel_prefix_congr i _ t hxy).mp hhit
      exact ⟨hiff x y hxy, hiff y x fun j hj ↦ (hxy j hj).symm⟩
    · cases hr : (regenStage i m₀ k x).2 with
      | top =>
        rw [regenStage_succ_fst_of_snd_eq_top i m₀ k hr] at ht
        exact absurd ht.symm (ENat.natCast_ne_top t)
      | coe r =>
        rw [regenStage_succ_fst_of_snd_eq_coe i m₀ k r hr] at ht
        obtain ⟨s, hsr, hs_eq, -⟩ := (regenStage_snd_eq_coe_iff i m₀ k x r).mp hr
        obtain ⟨_, hs_low, -⟩ := ih_rec s x hs_eq
        have hs_mem : x s i ∈ (Finset.range (r + 1)).image (fun j ↦ x j i) :=
          Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩
        have hs_le_max : x s i ≤ ((Finset.range (r + 1)).image (fun j ↦ x j i)).max' (by simp) :=
          Finset.le_max' _ _ hs_mem
        obtain ⟨hge, hlt⟩ := (hitLevel_eq_coe_iff _ _ x t).mp ht
        have hlow : x 0 i + m₀ + ((k + 1 : ℕ) : ℤ) ≤ x t i := by push_cast; omega
        have ht1 : 1 ≤ t := by by_contra! ht0; interval_cases t; omega
        exact ⟨ht1, hlow, fun j hj ↦ lt_of_lt_of_le (hlt j hj) hge⟩

/-- Measurability of `{x | (regenStage i m₀ k x).1 = (t : ℕ∞)}`. -/
theorem measurableSet_regenStage_fst_eq_coe {d : ℕ} (i : Fin d) {m₀ : ℤ} (hm₀ : 1 ≤ m₀)
    (k t : ℕ) :
    MeasurableSet {x : ℕ → Site d | (regenStage i m₀ k x).1 = (t : ℕ∞)} :=
  measurableSet_of_prefix_congr t ((regenStage_props i hm₀ k).1 t)

/-- Measurability of `{x | (regenStage i m₀ k x).1 ≠ ⊤}`. -/
theorem measurableSet_regenStage_fst_ne_top {d : ℕ} (i : Fin d) {m₀ : ℤ} (hm₀ : 1 ≤ m₀)
    (k : ℕ) :
    MeasurableSet {x : ℕ → Site d | (regenStage i m₀ k x).1 ≠ ⊤} := by
  have heq : {x : ℕ → Site d | (regenStage i m₀ k x).1 ≠ ⊤} =
      ⋃ t : ℕ, {x | (regenStage i m₀ k x).1 = (t : ℕ∞)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨((regenStage i m₀ k x).1).toNat, (ENat.natCast_toNat h).symm⟩,
      fun ⟨t, ht⟩ ↦ ht ▸ ENat.natCast_ne_top t⟩
  rw [heq]; exact MeasurableSet.iUnion (measurableSet_regenStage_fst_eq_coe i hm₀ k)

theorem regenStage_snd_eq_top_iff_of_fst_eq_coe {d : ℕ} (i : Fin d) (m₀ : ℤ) (k t : ℕ)
    {x : ℕ → Site d} (ht : (regenStage i m₀ k x).1 = (t : ℕ∞)) :
    (regenStage i m₀ k x).2 = ⊤ ↔ backtrackTime i (pathDelta t x) = ⊤ := by
  rw [regenStage_snd_eq, ht]; dsimp only
  cases backtrackTime i (pathDelta t x) with
  | top => simp [add_top]
  | coe b => rw [← ENat.natCast_add]; simp [ENat.natCast_ne_top]

/-- Measurability of `{x | (regenStage i m₀ k x).1 ≠ ⊤ ∧ (regenStage i m₀ k x).2 ≠ ⊤}`. -/
theorem measurableSet_regenStage_both_ne_top {d : ℕ} (i : Fin d) {m₀ : ℤ} (hm₀ : 1 ≤ m₀)
    (k : ℕ) :
    MeasurableSet {x : ℕ → Site d | (regenStage i m₀ k x).1 ≠ ⊤ ∧ (regenStage i m₀ k x).2 ≠ ⊤} := by
  have heq : {x : ℕ → Site d | (regenStage i m₀ k x).1 ≠ ⊤ ∧ (regenStage i m₀ k x).2 ≠ ⊤} =
      ⋃ t : ℕ, ({x | (regenStage i m₀ k x).1 = (t : ℕ∞)} ∩
        pathDelta t ⁻¹' {y | backtrackTime i y ≠ ⊤}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      have ht : (regenStage i m₀ k x).1 = (((regenStage i m₀ k x).1).toNat : ℕ∞) :=
        (ENat.natCast_toNat h1).symm
      exact ⟨((regenStage i m₀ k x).1).toNat, ht,
        fun hb ↦ h2 ((regenStage_snd_eq_top_iff_of_fst_eq_coe i m₀ k _ ht).mpr hb)⟩
    · rintro ⟨t, ht, hb⟩
      exact ⟨ht ▸ ENat.natCast_ne_top t,
        fun hr ↦ hb ((regenStage_snd_eq_top_iff_of_fst_eq_coe i m₀ k t ht).mp hr)⟩
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦ (measurableSet_regenStage_fst_eq_coe i hm₀ k t).inter
    ((measurable_pathDelta t) (measurableSet_backtrackTime_eq_top i).compl)

/-- First slab regeneration time in direction `+e_i`: the earliest stage `S_k` (`m₀ = 1`) whose
post-`S_k` trajectory never drops strictly below `x (S_k) i` (`⊤` if none). -/
def firstRegenTime {d : ℕ} (i : Fin d) (x : ℕ → Site d) : ℕ∞ :=
  by classical exact
    if h : ∃ k : ℕ, (regenStage i 1 k x).1 ≠ ⊤ ∧ (regenStage i 1 k x).2 = ⊤
    then (regenStage i 1 (Nat.find h) x).1
    else ⊤

private theorem regenStage_fst_eq_top_of_lt_of_snd_eq_top {d : ℕ} (i : Fin d) (m₀ : ℤ)
    {j k : ℕ} {x : ℕ → Site d} (hjk : j < k) (hr : (regenStage i m₀ j x).2 = ⊤) :
    (regenStage i m₀ k x).1 = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  clear hjk
  induction m with
  | zero => exact regenStage_succ_fst_of_snd_eq_top i m₀ j hr
  | succ m ih =>
    have hprev : (regenStage i m₀ (j + m + 1) x).2 = ⊤ := by rw [regenStage_snd_eq, ih]; rfl
    exact regenStage_succ_fst_of_snd_eq_top i m₀ (j + m + 1) hprev

theorem firstRegenTime_eq_coe_iff {d : ℕ} (i : Fin d) (x : ℕ → Site d) (t : ℕ) :
    firstRegenTime i x = (t : ℕ∞) ↔
      ∃ k : ℕ, (regenStage i 1 k x).1 = (t : ℕ∞) ∧ backtrackTime i (pathDelta t x) = ⊤ := by
  classical
  simp only [firstRegenTime]
  split_ifs with h
  · constructor
    · intro ht
      have hspec := Nat.find_spec h
      exact ⟨Nat.find h, ht,
        (regenStage_snd_eq_top_iff_of_fst_eq_coe i 1 (Nat.find h) t ht).mp hspec.2⟩
    · rintro ⟨k, hkt, hbt⟩
      have hkr : (regenStage i 1 k x).2 = ⊤ :=
        (regenStage_snd_eq_top_iff_of_fst_eq_coe i 1 k t hkt).mpr hbt
      have hk_eq : k = Nat.find h := by
        rcases lt_trichotomy k (Nat.find h) with hlt | rfl | hgt
        · exact absurd ⟨hkt ▸ ENat.natCast_ne_top t, hkr⟩ (Nat.find_min h hlt)
        · rfl
        · have htop := regenStage_fst_eq_top_of_lt_of_snd_eq_top i 1 hgt (Nat.find_spec h).2
          exact absurd (hkt.symm.trans htop) (ENat.natCast_ne_top t)
      rwa [← hk_eq]
  · refine ⟨fun htop ↦ absurd htop.symm (ENat.natCast_ne_top t), ?_⟩
    rintro ⟨k, hkt, hbt⟩
    exact False.elim (h ⟨k, hkt ▸ ENat.natCast_ne_top t,
      (regenStage_snd_eq_top_iff_of_fst_eq_coe i 1 k t hkt).mpr hbt⟩)

theorem firstRegenTime_eq_top_iff {d : ℕ} (i : Fin d) (x : ℕ → Site d) :
    firstRegenTime i x = ⊤ ↔
      ∀ k : ℕ, (regenStage i 1 k x).1 ≠ ⊤ → (regenStage i 1 k x).2 ≠ ⊤ := by
  classical
  simp only [firstRegenTime]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := Nat.find_spec h
    exact ⟨fun htop ↦ absurd htop h1, fun hall ↦ absurd h2 (hall (Nat.find h) h1)⟩
  · push Not at h; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Measurability of `{x | firstRegenTime i x = (t : ℕ∞)}`. -/
theorem measurableSet_firstRegenTime_eq_coe {d : ℕ} (i : Fin d) (t : ℕ) :
    MeasurableSet {x : ℕ → Site d | firstRegenTime i x = (t : ℕ∞)} := by
  have heq : {x : ℕ → Site d | firstRegenTime i x = (t : ℕ∞)} =
      ⋃ k : ℕ, ({x | (regenStage i 1 k x).1 = (t : ℕ∞)} ∩
        pathDelta t ⁻¹' {y | backtrackTime i y = ⊤}) := by ext x; simp [firstRegenTime_eq_coe_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (measurableSet_regenStage_fst_eq_coe i le_rfl k t).inter
      ((measurable_pathDelta t) (measurableSet_backtrackTime_eq_top i))

/-- Measurability of `{x | firstRegenTime i x ≠ ⊤}`. -/
theorem measurableSet_firstRegenTime_ne_top {d : ℕ} (i : Fin d) :
    MeasurableSet {x : ℕ → Site d | firstRegenTime i x ≠ ⊤} := by
  have heq : {x : ℕ → Site d | firstRegenTime i x ≠ ⊤} =
      ⋃ t : ℕ, {x | firstRegenTime i x = (t : ℕ∞)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨(firstRegenTime i x).toNat, (ENat.natCast_toNat h).symm⟩,
      fun ⟨t, ht⟩ ↦ ht ▸ ENat.natCast_ne_top t⟩
  rw [heq]; exact MeasurableSet.iUnion (measurableSet_firstRegenTime_eq_coe i)

/-- Deterministic base-case witness: along the constant ballistic orbit in direction `(i, true)`,
the first slab regeneration time equals `1`. -/
theorem firstRegenTime_detOrbit_const {d : ℕ} (i : Fin d) :
    firstRegenTime i (detOrbit fun _ : Site d ↦ (i, true)) = 1 := by
  let x := detOrbit fun _ : Site d ↦ (i, true)
  have hxcoord : ∀ n : ℕ, x n i = (n : ℤ) := by
    intro n; induction n with
    | zero => simp [x]
    | succ n ih => simp [x, detOrbit_succ, ih]
  change firstRegenTime i x = ((1 : ℕ) : ℕ∞)
  rw [firstRegenTime_eq_coe_iff]
  refine ⟨0, ?_, ?_⟩
  · rw [regenStage_zero_fst, hitLevel_eq_coe_iff]
    refine ⟨by simp [hxcoord], fun k hk ↦ ?_⟩
    interval_cases k; simp [hxcoord]
  · rw [backtrackTime_eq_top_iff]; intro n; simp [pathDelta_apply, hxcoord]

end ProbabilityTheory.RWRE

end

end
