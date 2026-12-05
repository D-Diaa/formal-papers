module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Optimization.Scheduling.StepDeterioration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cheng–Ding Paired-Job Reduction from Partition to Step-Deteriorating $\sum C_j$

Combinatorial construction and exact membership equivalence for the paired-job reduction
`Scheduling.partitionToStepDetCompletion` from positive binary `Partition`
(`Computability.posPartitionLanguage`) to single-machine step-deteriorating total completion time
(`Scheduling.stepDetCompletionLanguage`), following Cheng and Ding (2001).

For a valid positive even-sum list `ds = [d₀, ..., d_{m-1}]` with `2 ≤ m`, total sum `S`, half-sum
`B = S / 2`, and `Z = m!`, each item `i` generates a heavy–light job pair `(J_{i,0}, J_{i,1})` at
geometric base scale `M_i = 4^i * G`, common deteriorating threshold
`H_i = ∑_{k < i} M_k + Z * S`, and pair penalty dominated by `P_pair = C_0 + 1`, calibrated with
`Q_i = (m + 2) * (Z / (m - i))` so that scheduling `J_{i,0}` early (undeteriorated) and `J_{i,1}`
late (deteriorated) saves `Z * d_i` in total completion time relative to the reverse choice. A final
enforcer job `J_enf` at scale `M_m`, threshold `∑_{k < m} M_k + Z * B`, and penalty `K + 1`
prevents early total size from exceeding `B` while the completion-time threshold
`K = C_allB - Z * B` forces early total size to be at least `B`.

## Main declarations

- `Scheduling.partitionToStepDetCompletion`: paired-job reduction mapping `List ℕ` to
  `Scheduling.StepDetCompletionDecision`.
- `Scheduling.partitionToStepDetCompletion_def`: definitional unfolding of
  `partitionToStepDetCompletion`.
- `Scheduling.partitionToStepDetCompletion_mem_iff`: exact decision equivalence
  `partitionToStepDetCompletion ds ∈ stepDetCompletionLanguage ↔ ds ∈ posPartitionLanguage`.
- `Scheduling.partitionToStepDetCompletion_yes_mem` and
  `Scheduling.partitionToStepDetCompletion_no_notMem`: concrete yes/no witnesses on `[5, 5, 2, 2]`
  and `[4, 3, 3]`.
-/

public section

namespace Scheduling

open Computability

/-! ### Paired-Job Reduction Definition -/

/-- Paired-job reduction from positive `Partition` (`List ℕ`) to single-machine step-deteriorating
total completion time (`StepDetCompletionDecision`). Invalid lists (fewer than two items, a zero
item, or odd total sum) map to the canonical one-job no-instance `⟨[(1, 0, 0)], 0⟩`. -/
def partitionToStepDetCompletion (ds : List ℕ) : StepDetCompletionDecision :=
  let m := ds.length
  let S := ((List.range m).map fun i ↦ ds.getD i 0).sum
  let valid := decide (2 ≤ m) && (List.range m).all (fun i ↦ decide (1 ≤ ds.getD i 0)) &&
    decide (S % 2 = 0)
  if valid then
    let B := S / 2
    let Z := ((List.range m).map (· + 1)).prod
    let R (i : ℕ) := ((List.range m).map fun k ↦ if k + 1 = m - i then 1 else k + 1).prod
    let Q (i : ℕ) := (m + 2) * R i
    let G := (m + 3) * (m + 3) * Z * S + 1
    let M (k : ℕ) := 4 ^ k * G
    let H (i : ℕ) := ((List.range i).map M).sum + Z * S
    let hEnf := ((List.range m).map M).sum + Z * B
    let c0 := ((List.range m).map fun i ↦
      (2 * m + 1 - i) * M i + (m - i) * M i + (m - i) * (Z + Q i) * ds.getD i 0).sum +
      (m + 1) * M m
    let wLate := ((List.range m).map fun i ↦ m - i).sum
    let pPair := c0 + 1
    let cAllB := c0 + wLate * pPair
    let K := cAllB - Z * B
    let pEnf := K + 1
    let jobs := ((List.range m).flatMap fun i ↦
      [(M i + Z * ds.getD i 0, pPair + Q i * ds.getD i 0, H i),
       (M i, pPair, H i)]) ++ [(M m, pEnf, hEnf)]
    ⟨jobs, K⟩
  else
    ⟨[(1, 0, 0)], 0⟩

/-- Definitional unfolding of `Scheduling.partitionToStepDetCompletion`. -/
lemma partitionToStepDetCompletion_def (ds : List ℕ) :
    partitionToStepDetCompletion ds =
      let m := ds.length
      let S := ((List.range m).map fun i ↦ ds.getD i 0).sum
      let valid := decide (2 ≤ m) && (List.range m).all (fun i ↦ decide (1 ≤ ds.getD i 0)) &&
        decide (S % 2 = 0)
      if valid then
        let B := S / 2
        let Z := ((List.range m).map (· + 1)).prod
        let R (i : ℕ) := ((List.range m).map fun k ↦ if k + 1 = m - i then 1 else k + 1).prod
        let Q (i : ℕ) := (m + 2) * R i
        let G := (m + 3) * (m + 3) * Z * S + 1
        let M (k : ℕ) := 4 ^ k * G
        let H (i : ℕ) := ((List.range i).map M).sum + Z * S
        let hEnf := ((List.range m).map M).sum + Z * B
        let c0 := ((List.range m).map fun i ↦
          (2 * m + 1 - i) * M i + (m - i) * M i + (m - i) * (Z + Q i) * ds.getD i 0).sum +
          (m + 1) * M m
        let wLate := ((List.range m).map fun i ↦ m - i).sum
        let pPair := c0 + 1
        let cAllB := c0 + wLate * pPair
        let K := cAllB - Z * B
        let pEnf := K + 1
        let jobs := ((List.range m).flatMap fun i ↦
          [(M i + Z * ds.getD i 0, pPair + Q i * ds.getD i 0, H i),
           (M i, pPair, H i)]) ++ [(M m, pEnf, hEnf)]
        ⟨jobs, K⟩
      else
        ⟨[(1, 0, 0)], 0⟩ := by rfl

section AlgebraicSoundness

private def cdSum (ds : List ℕ) : ℕ :=
  ((List.range ds.length).map fun i ↦ ds.getD i 0).sum

private def cdValid (ds : List ℕ) : Bool :=
  decide (2 ≤ ds.length) &&
    (List.range ds.length).all (fun i ↦ decide (1 ≤ ds.getD i 0)) &&
    decide (cdSum ds % 2 = 0)

private def cdB (ds : List ℕ) : ℕ := cdSum ds / 2

private def cdZ (ds : List ℕ) : ℕ := ((List.range ds.length).map (· + 1)).prod

private def cdR (ds : List ℕ) (i : ℕ) : ℕ :=
  ((List.range ds.length).map fun k ↦ if k + 1 = ds.length - i then 1 else k + 1).prod

private def cdQ (ds : List ℕ) (i : ℕ) : ℕ := (ds.length + 2) * cdR ds i

private def cdG (ds : List ℕ) : ℕ :=
  (ds.length + 3) * (ds.length + 3) * cdZ ds * cdSum ds + 1

private def cdM (ds : List ℕ) (k : ℕ) : ℕ := 4 ^ k * cdG ds

private def cdH (ds : List ℕ) (i : ℕ) : ℕ :=
  ((List.range i).map (cdM ds)).sum + cdZ ds * cdSum ds

private def cdHEnf (ds : List ℕ) : ℕ :=
  ((List.range ds.length).map (cdM ds)).sum + cdZ ds * cdB ds

private def cdC0 (ds : List ℕ) : ℕ :=
  ((List.range ds.length).map fun i ↦
    (2 * ds.length + 1 - i) * cdM ds i + (ds.length - i) * cdM ds i +
      (ds.length - i) * (cdZ ds + cdQ ds i) * ds.getD i 0).sum +
    (ds.length + 1) * cdM ds ds.length

private def cdWLate (ds : List ℕ) : ℕ := ((List.range ds.length).map fun i ↦ ds.length - i).sum

private def cdPPair (ds : List ℕ) : ℕ := cdC0 ds + 1

private def cdCAllB (ds : List ℕ) : ℕ := cdC0 ds + cdWLate ds * cdPPair ds

private def cdK (ds : List ℕ) : ℕ := cdCAllB ds - cdZ ds * cdB ds

private def cdPEnf (ds : List ℕ) : ℕ := cdK ds + 1

private def cdHeavy (ds : List ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  (cdM ds i + cdZ ds * ds.getD i 0, cdPPair ds + cdQ ds i * ds.getD i 0, cdH ds i)

private def cdLight (ds : List ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  (cdM ds i, cdPPair ds, cdH ds i)

private def cdEnf (ds : List ℕ) : ℕ × ℕ × ℕ :=
  (cdM ds ds.length, cdPEnf ds, cdHEnf ds)

private def cdJobs (ds : List ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range ds.length).flatMap fun i ↦ [cdHeavy ds i, cdLight ds i]) ++ [cdEnf ds]

private lemma partitionToStepDetCompletion_eq (ds : List ℕ) :
    partitionToStepDetCompletion ds =
      if cdValid ds then ⟨cdJobs ds, cdK ds⟩ else ⟨[(1, 0, 0)], 0⟩ := rfl

private lemma cdSum_eq_sum (ds : List ℕ) : cdSum ds = ds.sum := by
  dsimp only [cdSum]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.getD_cons_zero,
      List.map_map]
    exact congrArg (d + ·) ih

private lemma list_sum_map_range_eq_finset {n : ℕ} (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private lemma cdValid_eq_true_iff (ds : List ℕ) :
    cdValid ds = true ↔ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 := by
  simp only [cdValid, cdSum_eq_sum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h d hd ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    have h1 := h i hi
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact h ds[i] (List.getElem_mem hi)

private lemma mul_prod_erase_eq (n x : ℕ) (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    x * ((List.range n).map fun k ↦ if k + 1 = x then 1 else k + 1).prod =
      ((List.range n).map (· + 1)).prod := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    by_cases h : n + 1 = x
    · subst h
      have hmap : ((List.range n).map fun k ↦ if k + 1 = n + 1 then 1 else k + 1) =
          (List.range n).map (· + 1) :=
        List.map_congr_left fun k hk ↦ ite_eq_right (by have := List.mem_range.mp hk; omega)
      rw [hmap, ite_eq_left rfl]; ring
    · rw [ite_eq_right h, ← mul_assoc, ih (by omega)]

private lemma cdZ_pos (ds : List ℕ) : 1 ≤ cdZ ds := by
  dsimp only [cdZ]
  have haux : ∀ n, 1 ≤ ((List.range n).map (· + 1)).prod := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      exact Nat.le_mul_of_pos_right _ (by omega) |>.trans' ih
  exact haux ds.length

private lemma mul_cdR_eq_cdZ (ds : List ℕ) {i : ℕ} (hi : i < ds.length) :
    (ds.length - i) * cdR ds i = cdZ ds :=
  mul_prod_erase_eq ds.length (ds.length - i) (by omega) (by omega)

private lemma cdR_le_cdZ (ds : List ℕ) (i : ℕ) : cdR ds i ≤ cdZ ds := by
  dsimp only [cdR, cdZ]
  have haux : ∀ n, ((List.range n).map fun k ↦ if k + 1 = ds.length - i then 1 else k + 1).prod ≤
      ((List.range n).map (· + 1)).prod := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, List.map_singleton, List.prod_singleton]
      split_ifs <;> exact Nat.mul_le_mul ih (by omega)
  exact haux ds.length

private lemma mul_cdZ_add_cdQ (ds : List ℕ) {i : ℕ} (hi : i < ds.length) :
    (ds.length - i) * (cdZ ds + cdQ ds i) = (2 * ds.length + 1 - i) * cdZ ds + cdZ ds := by
  dsimp only [cdQ]
  calc (ds.length - i) * (cdZ ds + (ds.length + 2) * cdR ds i)
      = (ds.length - i) * cdZ ds + (ds.length + 2) * ((ds.length - i) * cdR ds i) := by ring
    _ = (ds.length - i + (ds.length + 2)) * cdZ ds := by rw [mul_cdR_eq_cdZ ds hi]; ring
    _ = ((2 * ds.length + 1 - i) + 1) * cdZ ds := by
        congr 1; omega
    _ = (2 * ds.length + 1 - i) * cdZ ds + cdZ ds := by ring

private lemma cdZ_add_cdQ_le (ds : List ℕ) (i : ℕ) :
    cdZ ds + cdQ ds i ≤ (ds.length + 3) * cdZ ds := by
  dsimp only [cdQ]
  have hle := Nat.mul_le_mul_left (ds.length + 2) (cdR_le_cdZ ds i)
  calc cdZ ds + (ds.length + 2) * cdR ds i
      ≤ cdZ ds + (ds.length + 2) * cdZ ds := by omega
    _ = (ds.length + 3) * cdZ ds := by ring

private lemma three_mul_sum_cdM_add_cdG (ds : List ℕ) (k : ℕ) :
    3 * ((List.range k).map (cdM ds)).sum + cdG ds = cdM ds k := by
  induction k with
  | zero => simp [cdM]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hnext : cdM ds (k + 1) = 4 * cdM ds k := by dsimp only [cdM]; rw [pow_succ']; ring
    rw [hnext]; linarith

private lemma cdZ_mul_cdSum_lt_cdG (ds : List ℕ) : cdZ ds * cdSum ds < cdG ds := by
  dsimp only [cdG]
  have hsq : 1 ≤ (ds.length + 3) * (ds.length + 3) := by nlinarith
  have h1 : 1 * (cdZ ds * cdSum ds) ≤
      ((ds.length + 3) * (ds.length + 3)) * (cdZ ds * cdSum ds) :=
    Nat.mul_le_mul_right _ hsq
  linarith

private lemma cdH_lt_cdM (ds : List ℕ) (i : ℕ) : cdH ds i < cdM ds i := by
  dsimp only [cdH]
  have h1 := three_mul_sum_cdM_add_cdG ds i
  have h2 := cdZ_mul_cdSum_lt_cdG ds
  omega

private lemma cdHEnf_lt_cdM (ds : List ℕ) : cdHEnf ds < cdM ds ds.length := by
  dsimp only [cdHEnf, cdB]
  have h1 := three_mul_sum_cdM_add_cdG ds ds.length
  have h2 := cdZ_mul_cdSum_lt_cdG ds
  have h3 : cdZ ds * (cdSum ds / 2) ≤ cdZ ds * cdSum ds :=
    Nat.mul_le_mul_left _ (Nat.div_le_self _ 2)
  omega

private lemma cdM_gap_succ (ds : List ℕ) (k : ℕ) : cdM ds k + cdG ds ≤ cdM ds (k + 1) := by
  have h1 : cdG ds ≤ cdM ds k := by
    dsimp only [cdM]
    exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow k 4 (by decide))
  have h2 : cdM ds (k + 1) = 4 * cdM ds k := by dsimp only [cdM]; rw [pow_succ']; ring
  omega

private lemma cdM_mono (ds : List ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) : cdM ds k₁ ≤ cdM ds k₂ :=
  Nat.mul_le_mul_right (cdG ds) (Nat.pow_le_pow_right (by decide) hle)

private lemma cdZ_mul_cdB_le_cdCAllB (ds : List ℕ) : cdZ ds * cdB ds ≤ cdCAllB ds := by
  have hsub : cdZ ds * cdSum ds ≤ cdC0 ds := by
    dsimp only [cdC0]
    rw [list_sum_map_range_eq_finset, cdSum, list_sum_map_range_eq_finset, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (Nat.le_add_right _ _)
    rw [mul_cdZ_add_cdQ ds i.2]
    calc cdZ ds * ds.getD i.1 0
        ≤ ((2 * ds.length + 1 - i.1) * cdZ ds + cdZ ds) * ds.getD i.1 0 :=
          Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      _ ≤ (2 * ds.length + 1 - i.1) * cdM ds i.1 + (ds.length - i.1) * cdM ds i.1 +
          ((2 * ds.length + 1 - i.1) * cdZ ds + cdZ ds) * ds.getD i.1 0 :=
          Nat.le_add_left _ _
  have hB : cdZ ds * cdB ds ≤ cdZ ds * cdSum ds :=
    Nat.mul_le_mul_left _ (Nat.div_le_self _ 2)
  dsimp only [cdCAllB]
  omega

private lemma length_cdJobs_prefix (ds : List ℕ) (n : ℕ) :
    ((List.range n).flatMap fun i ↦ [cdHeavy ds i, cdLight ds i]).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih]; omega

private lemma length_cdJobs (ds : List ℕ) : (cdJobs ds).length = 2 * ds.length + 1 := by
  dsimp only [cdJobs]
  rw [List.length_append, length_cdJobs_prefix, List.length_singleton]

private lemma getElem_cdJobs (ds : List ℕ) :
    (∀ (i : ℕ) (hi : i < ds.length),
      (cdJobs ds)[2 * i]'(by rw [length_cdJobs]; omega) = cdHeavy ds i ∧
      (cdJobs ds)[2 * i + 1]'(by rw [length_cdJobs]; omega) = cdLight ds i) ∧
    (cdJobs ds)[2 * ds.length]'(by rw [length_cdJobs]; omega) = cdEnf ds := by
  have hpre : ∀ (n i : ℕ) (hi : i < n),
      ((List.range n).flatMap fun k ↦ [cdHeavy ds k, cdLight ds k])[2 * i]'(by
        rw [length_cdJobs_prefix]; omega) = cdHeavy ds i ∧
      ((List.range n).flatMap fun k ↦ [cdHeavy ds k, cdLight ds k])[2 * i + 1]'(by
        rw [length_cdJobs_prefix]; omega) = cdLight ds i := by
    intro n
    induction n with
    | zero => intro _ h; exact (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro i hi
      have hlen := length_cdJobs_prefix ds n
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hin : i < n
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact ih i hin
      · obtain rfl : i = n := by omega
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [hlen]
  have hlen := length_cdJobs_prefix ds ds.length
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · change (((List.range ds.length).flatMap fun k ↦ [cdHeavy ds k, cdLight ds k]) ++
        [cdEnf ds])[2 * i]'(by rw [List.length_append, hlen]; simp; omega) = cdHeavy ds i ∧
      (((List.range ds.length).flatMap fun k ↦ [cdHeavy ds k, cdLight ds k]) ++
        [cdEnf ds])[2 * i + 1]'(by rw [List.length_append, hlen]; simp; omega) = cdLight ds i
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact hpre ds.length i hi
  · change (((List.range ds.length).flatMap fun k ↦ [cdHeavy ds k, cdLight ds k]) ++
        [cdEnf ds])[2 * ds.length]'(by rw [List.length_append, hlen]; simp) = cdEnf ds
    rw [List.getElem_append_right (by omega)]
    simp [hlen]

/-! ### Positional Formulas and Rearrangement Gap Lemma -/

private lemma stepTotalCompletionTimeAux_eq_sum_fin {J : Type*} (a b h : J → ℕ) (t : ℕ)
    (π : List J) :
    stepTotalCompletionTimeAux a b h t π =
      π.length * t + ∑ p : Fin π.length,
        (π.length - p.1) * stepProcTime a b h π[p.1]
          ((stepStartTimesAux a b h t π)[p.1]'(by rw [length_stepStartTimesAux]; exact p.2)) := by
  induction π generalizing t with
  | nil => simp
  | cons j js ih =>
    let τ := stepProcTime a b h j t
    rw [stepTotalCompletionTimeAux_cons, ih (t + τ)]
    have hsum := Fin.sum_univ_succ (n := js.length) fun p : Fin (js.length + 1) ↦
      (js.length + 1 - p.1) * stepProcTime a b h (j :: js)[p.1]
        ((stepStartTimesAux a b h t (j :: js))[p.1]'(by
          rw [length_stepStartTimesAux, List.length_cons]; exact p.2))
    simp only [List.length_cons]
    rw [hsum]
    simp only [Fin.val_zero, Nat.sub_zero, List.getElem_cons_zero, stepStartTimesAux_cons,
      Fin.val_succ, Nat.add_sub_add_right, List.getElem_cons_succ]
    change (t + τ) + (js.length * (t + τ) + _) = _
    ring

private lemma stepTotalCompletionTime_eq_sum_fin {J : Type*} (a b h : J → ℕ) (π : List J) :
    stepTotalCompletionTime a b h π =
      ∑ p : Fin π.length,
        (π.length - p.1) * stepProcTime a b h π[p.1]
          ((stepStartTimes a b h π)[p.1]'(by rw [length_stepStartTimes]; exact p.2)) := by
  simpa [stepTotalCompletionTime_def, stepStartTimes_def] using
    stepTotalCompletionTimeAux_eq_sum_fin a b h 0 π

private lemma getElem_stepStartTimesAux_eq_sum_fin {J : Type*} (a b h : J → ℕ) (t : ℕ)
    (π : List J) (q : Fin π.length) :
    (stepStartTimesAux a b h t π)[q.1]'(by rw [length_stepStartTimesAux]; exact q.2) =
      t + ∑ p : Fin π.length,
        if p.1 < q.1 then
          stepProcTime a b h π[p.1]
            ((stepStartTimesAux a b h t π)[p.1]'(by rw [length_stepStartTimesAux]; exact p.2))
        else 0 := by
  induction π generalizing t with
  | nil => exact q.elim0
  | cons j js ih =>
    let τ := stepProcTime a b h j t
    cases q using Fin.cases with
    | zero => simp
    | succ q' =>
      have hsum := Fin.sum_univ_succ (n := js.length) fun p : Fin (js.length + 1) ↦
        if p.1 < (q'.succ).1 then
          stepProcTime a b h (j :: js)[p.1]
            ((stepStartTimesAux a b h t (j :: js))[p.1]'(by
              rw [length_stepStartTimesAux, List.length_cons]; exact p.2))
        else 0
      simp only [List.length_cons]
      rw [hsum]
      simp only [stepStartTimesAux_cons, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
        List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_lt_add_iff_right]
      rw [ih (t + τ) q']
      change t + τ + _ = t + (τ + _)
      ring

private lemma getElem_stepStartTimes_eq_sum_fin {J : Type*} (a b h : J → ℕ) (π : List J)
    (q : Fin π.length) :
    (stepStartTimes a b h π)[q.1]'(by rw [length_stepStartTimes]; exact q.2) =
      ∑ p : Fin π.length,
        if p.1 < q.1 then
          stepProcTime a b h π[p.1]
            ((stepStartTimes a b h π)[p.1]'(by rw [length_stepStartTimes]; exact p.2))
        else 0 := by
  simpa [stepStartTimes_def] using getElem_stepStartTimesAux_eq_sum_fin a b h 0 π q

private lemma stepProcTime_le_start_of_lt {J : Type*} (a b h : J → ℕ) (π : List J)
    {p q : Fin π.length} (hpq : p.1 < q.1) :
    stepProcTime a b h π[p.1]
      ((stepStartTimes a b h π)[p.1]'(by rw [length_stepStartTimes]; exact p.2)) ≤
      (stepStartTimes a b h π)[q.1]'(by rw [length_stepStartTimes]; exact q.2) := by
  rw [getElem_stepStartTimes_eq_sum_fin a b h π q]
  have hmem : p ∈ (Finset.univ : Finset (Fin π.length)) := Finset.mem_univ p
  have hle := Finset.single_le_sum (f := fun r : Fin π.length ↦
    if r.1 < q.1 then stepProcTime a b h π[r.1]
      ((stepStartTimes a b h π)[r.1]'(by rw [length_stepStartTimes]; exact r.2)) else 0)
    (fun _ _ ↦ Nat.zero_le _) hmem
  simpa [hpq] using hle

private lemma strictMono_fin_eq_id {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) (x : Fin n) :
    g x = x := by
  have hlow : ∀ {m : ℕ} {f : Fin m → Fin m}, StrictMono f → ∀ y : Fin m, y.1 ≤ (f y).1 := by
    intro m f hf ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (by change k < k + 1; omega)
      change (f ⟨k, _⟩).1 < (f ⟨k + 1, hk⟩).1 at hlt
      have hih : k ≤ (f ⟨k, by omega⟩).1 := ih (by omega)
      change k + 1 ≤ (f ⟨k + 1, hk⟩).1; omega
  have h1 : x.1 ≤ (g x).1 := hlow hg x
  let g' : Fin n → Fin n := fun y ↦ ⟨n - 1 - (g ⟨n - 1 - y.1, by omega⟩).1, by omega⟩
  have hg' : StrictMono g' := fun y₁ y₂ hy ↦ by
    change y₁.1 < y₂.1 at hy
    have hlt : g ⟨n - 1 - y₂.1, by omega⟩ < g ⟨n - 1 - y₁.1, by omega⟩ :=
      hg (by change n - 1 - y₂.1 < n - 1 - y₁.1; omega)
    change n - 1 - (g ⟨n - 1 - y₁.1, _⟩).1 < n - 1 - (g ⟨n - 1 - y₂.1, _⟩).1
    have := (g ⟨n - 1 - y₁.1, by omega⟩).2
    change (g ⟨n - 1 - y₂.1, _⟩).1 < (g ⟨n - 1 - y₁.1, _⟩).1 at hlt
    omega
  have hx_lt := x.2
  have hgx_lt := (g x).2
  have h2 := hlow hg' ⟨n - 1 - x.1, by omega⟩
  have hx_round : (⟨n - 1 - (n - 1 - x.1), by omega⟩ : Fin n) = x :=
    Fin.ext (by dsimp only; omega)
  have h2' : n - 1 - x.1 ≤ n - 1 - (g x).1 := by simpa [g', hx_round] using h2
  ext; omega

private lemma rearrangement_gap {m G : ℕ} (g : ℕ → ℕ) (hgap : ∀ k, g k + G ≤ g (k + 1)) :
    ∀ σ : Fin m ≃ Fin m,
      (∑ i : Fin m, (m - i.1) * g i.1 ≤ ∑ r : Fin m, (m - r.1) * g (σ r).1) ∧
      ((∃ r : Fin m, σ r ≠ r) →
        ∑ i : Fin m, (m - i.1) * g i.1 + G ≤ ∑ r : Fin m, (m - r.1) * g (σ r).1) := by
  induction m generalizing g with
  | zero =>
    intro σ; exact ⟨le_rfl, fun ⟨r, _⟩ ↦ r.elim0⟩
  | succ m ih =>
    intro σ
    have hmono : ∀ a d, g a ≤ g (a + d) := fun a d ↦ by
      induction d with
      | zero => simp
      | succ d ih' => exact ih'.trans ((Nat.le_add_right _ _).trans (hgap (a + d)))
    have hfix : ∀ τ : Fin (m + 1) ≃ Fin (m + 1), τ 0 = 0 →
        (∑ i : Fin (m + 1), (m + 1 - i.1) * g i.1 ≤
          ∑ r : Fin (m + 1), (m + 1 - r.1) * g (τ r).1) ∧
        ((∃ r : Fin (m + 1), τ r ≠ r) →
          ∑ i : Fin (m + 1), (m + 1 - i.1) * g i.1 + G ≤
            ∑ r : Fin (m + 1), (m + 1 - r.1) * g (τ r).1) := by
      intro τ hτ0
      let toSub : ∀ x : Fin m, τ x.succ ≠ 0 := fun x hx ↦
        Fin.succ_ne_zero x (τ.injective (hx.trans hτ0.symm))
      let toInv : ∀ x : Fin m, τ.symm x.succ ≠ 0 := fun x hx ↦ by
        have := congrArg τ hx
        simp [hτ0] at this
      let τ' : Fin m ≃ Fin m :=
        { toFun := fun x ↦ (τ x.succ).pred (toSub x)
          invFun := fun x ↦ (τ.symm x.succ).pred (toInv x)
          left_inv := fun x ↦ by simp [Fin.succ_pred]
          right_inv := fun x ↦ by simp [Fin.succ_pred] }
      have hval : ∀ x : Fin m, (τ x.succ).1 = (τ' x).1 + 1 := fun x ↦ by
        have := Fin.succ_pred (τ x.succ) (toSub x)
        exact congrArg Fin.val this.symm
      have hih := ih (fun k ↦ g (k + 1)) (fun k ↦ hgap (k + 1)) τ'
      have hL := Fin.sum_univ_succ (n := m) fun i : Fin (m + 1) ↦ (m + 1 - i.1) * g i.1
      have hR := Fin.sum_univ_succ (n := m) fun r : Fin (m + 1) ↦ (m + 1 - r.1) * g (τ r).1
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_add_right, hτ0, hval]
        at hL hR
      rw [hL, hR]
      refine ⟨by linarith [hih.1], fun ⟨r, hr⟩ ↦ ?_⟩
      cases r using Fin.cases with
      | zero => exact (hr hτ0).elim
      | succ x =>
        have hx : τ' x ≠ x := fun heq ↦ hr <| by
          ext; simp [hval x, congrArg Fin.val heq]
        linarith [hih.2 ⟨x, hx⟩]
    by_cases h0 : σ 0 = 0
    · exact hfix σ h0
    · let r₀ : Fin (m + 1) := σ.symm 0
      have hr0_ne : r₀ ≠ 0 := fun heq ↦ h0 (by simpa [r₀] using (congrArg σ heq).symm)
      have hr0_pos : 1 ≤ r₀.1 := Nat.pos_of_ne_zero fun hv ↦ hr0_ne (Fin.ext hv)
      let τ : Fin (m + 1) ≃ Fin (m + 1) := σ.trans (Equiv.swap (σ 0) 0)
      have hτ0 : τ 0 = 0 := by simp [τ]
      have hτ_le := (hfix τ hτ0).1
      have h1_le : 1 ≤ (σ 0).1 := Nat.pos_of_ne_zero fun hv ↦ h0 (Fin.ext hv)
      have hg_gap : g 0 + G ≤ g (σ 0).1 :=
        (hgap 0).trans (by simpa [Nat.add_sub_of_le h1_le] using hmono 1 ((σ 0).1 - 1))
      let S : Finset (Fin (m + 1)) := {0, r₀}
      have hdisj : (0 : Fin (m + 1)) ≠ r₀ := hr0_ne.symm
      have hS_τ : ∑ r : Fin (m + 1), (m + 1 - r.1) * g (τ r).1 =
          ((m + 1) * g 0 + (m + 1 - r₀.1) * g (σ 0).1) +
            ∑ r ∈ Sᶜ, (m + 1 - r.1) * g (τ r).1 := by
        rw [← Finset.sum_add_sum_compl S]; congr 1
        rw [Finset.sum_pair hdisj]
        have hτr0 : τ r₀ = σ 0 := by simp [τ, r₀]
        simp [hτ0, hτr0]
      have hS_σ : ∑ r : Fin (m + 1), (m + 1 - r.1) * g (σ r).1 =
          ((m + 1) * g (σ 0).1 + (m + 1 - r₀.1) * g 0) +
            ∑ r ∈ Sᶜ, (m + 1 - r.1) * g (σ r).1 := by
        rw [← Finset.sum_add_sum_compl S]; congr 1
        rw [Finset.sum_pair hdisj]
        have hσr0 : σ r₀ = 0 := by simp [r₀]
        simp [hσr0]
      have hcompl_eq : ∑ r ∈ Sᶜ, (m + 1 - r.1) * g (τ r).1 =
          ∑ r ∈ Sᶜ, (m + 1 - r.1) * g (σ r).1 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have hne1 : σ r ≠ σ 0 := fun h ↦ hr.1 (σ.injective h)
        have hne2 : σ r ≠ 0 := fun h ↦ hr.2 (by simpa [r₀] using congrArg σ.symm h)
        simp [τ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hpair_gap : (m + 1) * g 0 + (m + 1 - r₀.1) * g (σ 0).1 + G ≤
          (m + 1) * g (σ 0).1 + (m + 1 - r₀.1) * g 0 := by
        have hsub : (m + 1 - r₀.1) + r₀.1 = m + 1 := by have := r₀.2; omega
        nlinarith [hsub, hr0_pos, hg_gap]
      have htot : ∑ i : Fin (m + 1), (m + 1 - i.1) * g i.1 + G ≤
          ∑ r : Fin (m + 1), (m + 1 - r.1) * g (σ r).1 := by
        rw [hS_σ, ← hcompl_eq]
        linarith [hτ_le, hS_τ, hpair_gap]
      exact ⟨by omega, fun _ ↦ htot⟩

/-! ### Forward and Backward Soundness of `partitionToStepDetCompletion` -/

private lemma maskedSum_true_eq_sum_fin (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) :
    maskedSum ds mask true =
      ∑ i : Fin ds.length, if mask.getD i.1 false then ds.getD i.1 0 else 0 := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      rw [maskedSum_cons, ih bs (by simpa using hlen)]
      symm
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp

private def cdSchedFun (m : ℕ) (mask : List Bool) (p : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if _ : p.1 < m then
    if mask.getD p.1 false then ⟨2 * p.1, by omega⟩ else ⟨2 * p.1 + 1, by omega⟩
  else if _ : p.1 = m then
    ⟨2 * m, by omega⟩
  else
    let i := p.1 - (m + 1)
    if mask.getD i false then ⟨2 * i + 1, by omega⟩ else ⟨2 * i, by omega⟩

private lemma val_cdSchedFun (m : ℕ) (mask : List Bool) (p : Fin (2 * m + 1)) :
    (cdSchedFun m mask p).1 =
      if p.1 < m then
        if mask.getD p.1 false then 2 * p.1 else 2 * p.1 + 1
      else if p.1 = m then 2 * m
      else
        let i := p.1 - (m + 1)
        if mask.getD i false then 2 * i + 1 else 2 * i := by
  dsimp only [cdSchedFun]
  split_ifs <;> rfl

private lemma cdSchedFun_injective (m : ℕ) (mask : List Bool) :
    Function.Injective (cdSchedFun m mask) := by
  intro p q heq
  have hv := congrArg Fin.val heq
  rw [val_cdSchedFun, val_cdSchedFun] at hv
  dsimp only at hv
  have hp := p.2
  have hq := q.2
  by_cases hp1 : p.1 < m <;> by_cases hq1 : q.1 < m
  · simp only [hp1, hq1, ↓reduceIte] at hv
    split_ifs at hv <;> ext <;> omega
  · by_cases hq2 : q.1 = m
    · simp only [hp1, hq2, ↓reduceIte] at hv
      split_ifs at hv <;> omega
    · simp only [hp1, hq1, hq2, ↓reduceIte] at hv
      have hidx : p.1 = q.1 - (m + 1) := by split_ifs at hv <;> omega
      rw [← hidx] at hv
      split_ifs at hv <;> omega
  · by_cases hp2 : p.1 = m
    · simp only [hp2, hq1, ↓reduceIte] at hv
      split_ifs at hv <;> omega
    · simp only [hp1, hp2, hq1, ↓reduceIte] at hv
      have hidx : p.1 - (m + 1) = q.1 := by split_ifs at hv <;> omega
      rw [hidx] at hv
      split_ifs at hv <;> omega
  · simp only [hp1, hq1, ↓reduceIte] at hv
    split_ifs at hv <;> ext <;> omega

private lemma sum_fin_split_two_mul_add_one {m : ℕ} (F : Fin (2 * m + 1) → ℕ) :
    (∑ p : Fin (2 * m + 1), F p) =
      (∑ i : Fin m, F ⟨i.1, by omega⟩) + F ⟨m, by omega⟩ +
        ∑ i : Fin m, F ⟨m + 1 + i.1, by omega⟩ := by
  let e1 : Fin ((m + 1) + m) ≃ Fin (2 * m + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e1 F, Fin.sum_univ_add, Fin.sum_univ_castSucc]
  rfl

private abbrev cdJobA (ds : List ℕ) (j : Fin (cdJobs ds).length) : ℕ := ((cdJobs ds)[j]).1

private abbrev cdJobB (ds : List ℕ) (j : Fin (cdJobs ds).length) : ℕ := ((cdJobs ds)[j]).2.1

private abbrev cdJobH (ds : List ℕ) (j : Fin (cdJobs ds).length) : ℕ := ((cdJobs ds)[j]).2.2

private lemma cdJobs_props (ds : List ℕ) (j : Fin (cdJobs ds).length) :
    cdM ds (j.1 / 2) ≤ cdJobA ds j ∧
    (j.1 < 2 * ds.length → cdPPair ds ≤ cdJobB ds j ∧ cdJobH ds j = cdH ds (j.1 / 2)) ∧
    (j.1 = 2 * ds.length → cdJobB ds j = cdPEnf ds ∧ cdJobH ds j = cdHEnf ds) ∧
    cdJobH ds j < cdM ds (j.1 / 2) := by
  rcases j with ⟨jv, hjv⟩
  have hjobs := getElem_cdJobs ds
  have hj_lt : jv < 2 * ds.length + 1 := by rw [length_cdJobs] at hjv; exact hjv
  change cdM ds (jv / 2) ≤ ((cdJobs ds)[jv]'hjv).1 ∧
    (jv < 2 * ds.length → cdPPair ds ≤ ((cdJobs ds)[jv]'hjv).2.1 ∧
      ((cdJobs ds)[jv]'hjv).2.2 = cdH ds (jv / 2)) ∧
    (jv = 2 * ds.length → ((cdJobs ds)[jv]'hjv).2.1 = cdPEnf ds ∧
      ((cdJobs ds)[jv]'hjv).2.2 = cdHEnf ds) ∧
    ((cdJobs ds)[jv]'hjv).2.2 < cdM ds (jv / 2)
  by_cases hlt : jv < 2 * ds.length
  · rcases Nat.even_or_odd' jv with ⟨i, rfl | rfl⟩
    · have hi : i < ds.length := by omega
      rw [(hjobs.1 i hi).1, show 2 * i / 2 = i by omega]; dsimp only [cdHeavy]
      exact ⟨Nat.le_add_right _ _, fun _ ↦ ⟨Nat.le_add_right _ _, rfl⟩,
        fun _ ↦ by omega, cdH_lt_cdM ds i⟩
    · have hi : i < ds.length := by omega
      rw [(hjobs.1 i hi).2, show (2 * i + 1) / 2 = i by omega]; dsimp only [cdLight]
      exact ⟨le_rfl, fun _ ↦ ⟨le_rfl, rfl⟩, fun _ ↦ by omega, cdH_lt_cdM ds i⟩
  · obtain rfl : jv = 2 * ds.length := by omega
    rw [hjobs.2, show 2 * ds.length / 2 = ds.length by omega]; dsimp only [cdEnf]
    exact ⟨le_rfl, fun _ ↦ by omega, fun _ ↦ ⟨rfl, rfl⟩, cdHEnf_lt_cdM ds⟩

private lemma cdC0_lt_sum_cdM_add_cdG (ds : List ℕ) :
    cdC0 ds <
      (∑ i : Fin ds.length,
        ((2 * ds.length + 1 - i.1) * cdM ds i.1 + (ds.length - i.1) * cdM ds i.1)) +
        (ds.length + 1) * cdM ds ds.length + cdG ds := by
  dsimp only [cdC0]
  rw [list_sum_map_range_eq_finset]
  have hd_ub : (∑ i : Fin ds.length,
      (ds.length - i.1) * (cdZ ds + cdQ ds i.1) * ds.getD i.1 0) < cdG ds := by
    have h1 : (∑ i : Fin ds.length,
        (ds.length - i.1) * (cdZ ds + cdQ ds i.1) * ds.getD i.1 0) ≤
        ∑ i : Fin ds.length, ((ds.length + 3) * ((ds.length + 3) * cdZ ds)) * ds.getD i.1 0 :=
      Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by omega) (cdZ_add_cdQ_le ds i.1))
    rw [← Finset.mul_sum, ← list_sum_map_range_eq_finset (fun k ↦ ds.getD k 0)] at h1
    dsimp only [cdG, cdSum]
    calc (∑ i : Fin ds.length, (ds.length - i.1) * (cdZ ds + cdQ ds i.1) * ds.getD i.1 0)
        ≤ (ds.length + 3) * ((ds.length + 3) * cdZ ds) *
            ((List.range ds.length).map fun i ↦ ds.getD i 0).sum := h1
      _ = (ds.length + 3) * (ds.length + 3) * cdZ ds *
            ((List.range ds.length).map fun i ↦ ds.getD i 0).sum := by ring
      _ < (ds.length + 3) * (ds.length + 3) * cdZ ds *
            ((List.range ds.length).map fun i ↦ ds.getD i 0).sum + 1 := Nat.lt_succ_self _
  have hsplit : (∑ i : Fin ds.length,
      ((2 * ds.length + 1 - i.1) * cdM ds i.1 + (ds.length - i.1) * cdM ds i.1 +
        (ds.length - i.1) * (cdZ ds + cdQ ds i.1) * ds.getD i.1 0)) =
      (∑ i : Fin ds.length,
        ((2 * ds.length + 1 - i.1) * cdM ds i.1 + (ds.length - i.1) * cdM ds i.1)) +
        ∑ i : Fin ds.length, (ds.length - i.1) * (cdZ ds + cdQ ds i.1) * ds.getD i.1 0 :=
    Finset.sum_add_distrib
  linarith [hsplit, hd_ub]

private lemma eval_canonical_schedule (ds : List ℕ) (mask : List Bool)
    (hmask : mask.length = ds.length) (π : List (Fin (cdJobs ds).length))
    (hlen : π.length = 2 * ds.length + 1)
    (hslots : ∀ p : Fin (2 * ds.length + 1),
      (π[p.1]'(by omega)).1 = (cdSchedFun ds.length mask p).1)
    (hundet : ∀ p : Fin (2 * ds.length + 1), p.1 ≤ ds.length →
      (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
        rw [length_stepStartTimes, hlen]; exact p.2) ≤ cdJobH ds (π[p.1]'(by omega)))
    (hdet : ∀ p : Fin (2 * ds.length + 1), ds.length < p.1 →
      cdJobH ds (π[p.1]'(by omega)) <
        (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
          rw [length_stepStartTimes, hlen]; exact p.2)) :
    (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[ds.length]'(by
        rw [length_stepStartTimes, hlen]; omega) =
      ((List.range ds.length).map (cdM ds)).sum + cdZ ds * maskedSum ds mask true ∧
    stepTotalCompletionTime (cdJobA ds) (cdJobB ds) (cdJobH ds) π +
        cdZ ds * maskedSum ds mask true = cdCAllB ds := by
  have hjobs := getElem_cdJobs ds
  let τ : Fin (2 * ds.length + 1) → ℕ := fun p ↦
    stepProcTime (cdJobA ds) (cdJobB ds) (cdJobH ds) (π[p.1]'(by omega))
      ((stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
        rw [length_stepStartTimes, hlen]; exact p.2))
  have hτ_early : ∀ i : Fin ds.length, τ ⟨i.1, by omega⟩ =
      cdM ds i.1 + if mask.getD i.1 false then cdZ ds * ds.getD i.1 0 else 0 := fun i ↦ by
    dsimp only [τ]
    rw [stepProcTime_of_le (hundet ⟨i.1, by omega⟩ (by dsimp only; omega))]
    have hsl := hslots ⟨i.1, by omega⟩; rw [val_cdSchedFun] at hsl
    simp only [i.2, ↓reduceIte] at hsl
    change ((cdJobs ds)[(π[i.1]'(by omega)).1]).1 = _
    cases hm : mask.getD i.1 false <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
    · simp [hsl, (hjobs.1 i.1 i.2).2, cdLight]
    · simp [hsl, (hjobs.1 i.1 i.2).1, cdHeavy]
  have hτ_enf : τ ⟨ds.length, by omega⟩ = cdM ds ds.length := by
    dsimp only [τ]; rw [stepProcTime_of_le (hundet ⟨ds.length, by omega⟩ le_rfl)]
    have hsl := hslots ⟨ds.length, by omega⟩; rw [val_cdSchedFun] at hsl
    simp only [lt_irrefl, ↓reduceIte] at hsl
    change ((cdJobs ds)[(π[ds.length]'(by omega)).1]).1 = _
    simp [hsl, hjobs.2, cdEnf]
  have hτ_late : ∀ i : Fin ds.length, τ ⟨ds.length + 1 + i.1, by omega⟩ =
      cdM ds i.1 + cdPPair ds +
        if mask.getD i.1 false then 0 else (cdZ ds + cdQ ds i.1) * ds.getD i.1 0 := fun i ↦ by
    dsimp only [τ]
    rw [stepProcTime_of_gt (hdet ⟨ds.length + 1 + i.1, by omega⟩ (by dsimp only; omega))]
    have hsl := hslots ⟨ds.length + 1 + i.1, by omega⟩; rw [val_cdSchedFun] at hsl
    simp only [show ¬ ds.length + 1 + i.1 < ds.length by omega,
      show ¬ ds.length + 1 + i.1 = ds.length by omega,
      show ds.length + 1 + i.1 - (ds.length + 1) = i.1 by omega, ↓reduceIte] at hsl
    change ((cdJobs ds)[(π[ds.length + 1 + i.1]'(by omega)).1]).1 +
      ((cdJobs ds)[(π[ds.length + 1 + i.1]'(by omega)).1]).2.1 = _
    cases hm : mask.getD i.1 false <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
    · simp only [hsl, (hjobs.1 i.1 i.2).1, cdHeavy]; ring
    · simp only [hsl, (hjobs.1 i.1 i.2).2, cdLight]; ring
  let e : Fin (2 * ds.length + 1) ≃ Fin π.length := finCongr hlen.symm
  have hstart_m :
      (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[ds.length]'(by
        rw [length_stepStartTimes, hlen]; omega) =
      ((List.range ds.length).map (cdM ds)).sum + cdZ ds * maskedSum ds mask true := by
    have hq :=
      getElem_stepStartTimes_eq_sum_fin (cdJobA ds) (cdJobB ds) (cdJobH ds) π ⟨ds.length, by omega⟩
    simp only at hq; rw [hq, ← Equiv.sum_comp e, sum_fin_split_two_mul_add_one]
    have hmid : (if (e ⟨ds.length, by omega⟩).1 < ds.length then τ ⟨ds.length, by omega⟩ else 0) =
        0 := by simp [e]
    have hright : (∑ i : Fin ds.length, if (e ⟨ds.length + 1 + i.1, by omega⟩).1 < ds.length then
        τ ⟨ds.length + 1 + i.1, by omega⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [e, show ¬ ds.length + 1 + i.1 < ds.length by omega]
    have hleft : (∑ i : Fin ds.length, if (e ⟨i.1, by omega⟩).1 < ds.length then
        τ ⟨i.1, by omega⟩ else 0) = ∑ i : Fin ds.length,
          (cdM ds i.1 + if mask.getD i.1 false then cdZ ds * ds.getD i.1 0 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        change (if i.1 < ds.length then τ ⟨i.1, by omega⟩ else 0) = _
        rw [ite_eq_left i.2, hτ_early i]
    change (∑ i : Fin ds.length,
        if (e ⟨i.1, by omega⟩).1 < ds.length then τ ⟨i.1, by omega⟩ else 0) +
      (if (e ⟨ds.length, by omega⟩).1 < ds.length then τ ⟨ds.length, by omega⟩ else 0) +
      (∑ i : Fin ds.length, if (e ⟨ds.length + 1 + i.1, by omega⟩).1 < ds.length then
        τ ⟨ds.length + 1 + i.1, by omega⟩ else 0) = _
    rw [hleft, hmid, hright, add_zero, add_zero, Finset.sum_add_distrib,
      ← list_sum_map_range_eq_finset, maskedSum_true_eq_sum_fin ds mask hmask, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  refine ⟨hstart_m, ?_⟩
  rw [stepTotalCompletionTime_eq_sum_fin, ← Equiv.sum_comp e, sum_fin_split_two_mul_add_one]
  change (∑ i : Fin ds.length, (π.length - i.1) * τ ⟨i.1, by omega⟩) +
    (π.length - ds.length) * τ ⟨ds.length, by omega⟩ +
    (∑ i : Fin ds.length, (π.length - (ds.length + 1 + i.1)) * τ ⟨ds.length + 1 + i.1, by omega⟩) +
    cdZ ds * maskedSum ds mask true = _
  rw [hlen, show 2 * ds.length + 1 - ds.length = ds.length + 1 by omega, hτ_enf,
    maskedSum_true_eq_sum_fin ds mask hmask, Finset.mul_sum]
  have hcomb : (∑ i : Fin ds.length, (2 * ds.length + 1 - i.1) * τ ⟨i.1, by omega⟩) +
      (∑ i : Fin ds.length,
        (2 * ds.length + 1 - (ds.length + 1 + i.1)) * τ ⟨ds.length + 1 + i.1, by omega⟩) +
      (∑ i : Fin ds.length, cdZ ds * if mask.getD i.1 false then ds.getD i.1 0 else 0) =
      (∑ i : Fin ds.length, ((2 * ds.length + 1 - i.1) * cdM ds i.1 +
        (ds.length - i.1) * cdM ds i.1 +
        (ds.length - i.1) * (cdZ ds + cdQ ds i.1) * ds.getD i.1 0)) +
      (∑ i : Fin ds.length, (ds.length - i.1) * cdPPair ds) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show 2 * ds.length + 1 - (ds.length + 1 + i.1) = ds.length - i.1 by omega,
      hτ_early i, hτ_late i]
    have hZQ := mul_cdZ_add_cdQ ds i.2
    cases mask.getD i.1 false
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero]; ring
    · simp only [↓reduceIte, add_zero]
      calc (2 * ds.length + 1 - i.1) * (cdM ds i.1 + cdZ ds * ds.getD i.1 0) +
            (ds.length - i.1) * (cdM ds i.1 + cdPPair ds) + cdZ ds * ds.getD i.1 0
          = (2 * ds.length + 1 - i.1) * cdM ds i.1 + (ds.length - i.1) * cdM ds i.1 +
              ((2 * ds.length + 1 - i.1) * cdZ ds + cdZ ds) * ds.getD i.1 0 +
              (ds.length - i.1) * cdPPair ds := by ring
        _ = (2 * ds.length + 1 - i.1) * cdM ds i.1 + (ds.length - i.1) * cdM ds i.1 +
              (ds.length - i.1) * (cdZ ds + cdQ ds i.1) * ds.getD i.1 0 +
              (ds.length - i.1) * cdPPair ds := by rw [← hZQ]
  dsimp only [cdCAllB, cdC0, cdWLate]
  rw [list_sum_map_range_eq_finset, list_sum_map_range_eq_finset, Finset.sum_mul]
  linarith [hcomb]

private lemma canonical_early_undet (ds : List ℕ) (mask : List Bool)
    (π : List (Fin (cdJobs ds).length)) (hπ_len : π.length = 2 * ds.length + 1)
    (hslots : ∀ p : Fin (2 * ds.length + 1),
      (π[p.1]'(by omega)).1 = (cdSchedFun ds.length mask p).1) :
    ∀ k ≤ ds.length, ∀ p : Fin (2 * ds.length + 1), p.1 < k →
      (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
        rw [length_stepStartTimes, hπ_len]; exact p.2) ≤ cdJobH ds (π[p.1]'(by omega)) ∧
      stepProcTime (cdJobA ds) (cdJobB ds) (cdJobH ds) (π[p.1]'(by omega))
        ((stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
          rw [length_stepStartTimes, hπ_len]; exact p.2)) =
        cdM ds p.1 + if mask.getD p.1 false then cdZ ds * ds.getD p.1 0 else 0 := by
  have hjobs := getElem_cdJobs ds
  intro k
  induction k with
  | zero => intro _ _ hp; exact (Nat.not_lt_zero _ hp).elim
  | succ k ih =>
    intro hk p hp
    by_cases hpk : p.1 < k
    · exact ih (by omega) p hpk
    · have hp_eq : p.1 = k := by omega
      have hlt_m : p.1 < ds.length := by omega
      have hsl := hslots p; rw [val_cdSchedFun] at hsl; simp only [hlt_m, ↓reduceIte] at hsl
      have hjob_ah : cdJobA ds (π[p.1]'(by omega)) =
            cdM ds p.1 + (if mask.getD p.1 false then cdZ ds * ds.getD p.1 0 else 0) ∧
          cdJobH ds (π[p.1]'(by omega)) = cdH ds p.1 := by
        change ((cdJobs ds)[(π[p.1]'(by omega)).1]).1 = _ ∧
          ((cdJobs ds)[(π[p.1]'(by omega)).1]).2.2 = _
        cases hm : mask.getD p.1 false <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
        · simp [hsl, (hjobs.1 p.1 hlt_m).2, cdLight]
        · simp [hsl, (hjobs.1 p.1 hlt_m).1, cdHeavy]
      have hst : (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
          rw [length_stepStartTimes, hπ_len]; exact p.2) ≤ cdH ds p.1 := by
        have hq :=
          getElem_stepStartTimes_eq_sum_fin (cdJobA ds) (cdJobB ds) (cdJobH ds) π ⟨p.1, by omega⟩
        simp only at hq; rw [hq]
        let eN : Fin k ↪ Fin π.length := ⟨fun r ↦ ⟨r.1, by omega⟩,
          fun r₁ r₂ hr ↦ Fin.ext (by simpa using congrArg Fin.val hr)⟩
        have hsub : (∑ q : Fin π.length, if q.1 < p.1 then
              stepProcTime (cdJobA ds) (cdJobB ds) (cdJobH ds) π[q.1]
                ((stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[q.1]'(by
                  rw [length_stepStartTimes]; exact q.2)) else 0) =
            ∑ r : Fin k,
              (cdM ds r.1 + if mask.getD r.1 false then cdZ ds * ds.getD r.1 0 else 0) := by
          calc (∑ q : Fin π.length, if q.1 < p.1 then
                  stepProcTime (cdJobA ds) (cdJobB ds) (cdJobH ds) π[q.1]
                    ((stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[q.1]'(by
                      rw [length_stepStartTimes]; exact q.2)) else 0)
              = ∑ q ∈ Finset.univ.map eN, if q.1 < p.1 then
                  stepProcTime (cdJobA ds) (cdJobB ds) (cdJobH ds) π[q.1]
                    ((stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[q.1]'(by
                      rw [length_stepStartTimes]; exact q.2)) else 0 := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun q _ hnot ↦ ?_
                have hge : k ≤ q.1 := by
                  by_contra hlt
                  exact hnot (Finset.mem_map.mpr ⟨⟨q.1, by omega⟩, Finset.mem_univ _, rfl⟩)
                simp [hp_eq, show ¬ q.1 < k by omega]
            _ = _ := by
                rw [Finset.sum_map]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                have hrk := r.2
                have hev : (eN r).1 = r.1 := rfl
                simp only [hev, hp_eq, hrk, ↓reduceIte]
                exact (ih (by omega) ⟨r.1, by omega⟩ hrk).2
        rw [hsub, Finset.sum_add_distrib, hp_eq, ← list_sum_map_range_eq_finset, cdH]
        refine Nat.add_le_add_left ?_ _
        let emb : Fin k ↪ Fin ds.length := ⟨fun r ↦ ⟨r.1, by omega⟩,
          fun r₁ r₂ hr ↦ Fin.ext (by simpa using congrArg Fin.val hr)⟩
        have hd_le : (∑ r : Fin k, if mask.getD r.1 false then cdZ ds * ds.getD r.1 0 else 0) ≤
            ∑ i : Fin ds.length, cdZ ds * ds.getD i.1 0 :=
          calc (∑ r : Fin k, if mask.getD r.1 false then cdZ ds * ds.getD r.1 0 else 0)
              ≤ ∑ r : Fin k, cdZ ds * ds.getD r.1 0 :=
                Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
            _ = ∑ i ∈ Finset.univ.map emb, cdZ ds * ds.getD i.1 0 :=
                (Finset.sum_map Finset.univ emb (fun i ↦ cdZ ds * ds.getD i.1 0)).symm
            _ ≤ ∑ i : Fin ds.length, cdZ ds * ds.getD i.1 0 :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rwa [← Finset.mul_sum, ← list_sum_map_range_eq_finset (fun i ↦ ds.getD i 0)] at hd_le
      have hle_h : (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
          rw [length_stepStartTimes, hπ_len]; exact p.2) ≤ cdJobH ds (π[p.1]'(by omega)) :=
        hjob_ah.2 ▸ hst
      exact ⟨hle_h, (stepProcTime_of_le hle_h).trans hjob_ah.1⟩

private lemma forward_mem_stepDetCompletionLanguage {ds : List ℕ}
    (hmem : ds ∈ posPartitionLanguage) :
    partitionToStepDetCompletion ds ∈ stepDetCompletionLanguage := by
  obtain ⟨hm2, hpos, hpart⟩ := (mem_posPartitionLanguage_iff ds).mp hmem
  obtain ⟨mask, hmlen, hmeq⟩ := (mem_partitionLanguage_iff ds).mp hpart
  have hsum2 := maskedSum_true_add_false ds mask hmlen
  have heven : ds.sum % 2 = 0 := by omega
  have hB : maskedSum ds mask true = cdB ds := by dsimp only [cdB]; rw [cdSum_eq_sum]; omega
  have hval : cdValid ds = true := (cdValid_eq_true_iff ds).mpr ⟨hm2, hpos, heven⟩
  rw [partitionToStepDetCompletion_eq, ite_eq_left hval, mem_stepDetCompletionLanguage_iff]
  have hjobs := getElem_cdJobs ds
  set m := ds.length with hm_def
  have hjobs_enf : (cdJobs ds)[2 * m]'(by rw [length_cdJobs]; omega) = cdEnf ds := by
    simpa only [← hm_def] using hjobs.2
  let N := 2 * m + 1
  have hN : (cdJobs ds).length = N := length_cdJobs ds
  let f : Fin N → Fin (cdJobs ds).length := fun p ↦ Fin.cast hN.symm (cdSchedFun m mask p)
  have hf_inj : Function.Injective f := fun p q hpq ↦
    cdSchedFun_injective m mask (by simpa [f] using hpq)
  let f' : Fin (cdJobs ds).length → Fin (cdJobs ds).length := fun j ↦ f (Fin.cast hN j)
  have hf'_inj : Function.Injective f' := fun j₁ j₂ h12 ↦ Fin.cast_injective hN (hf_inj h12)
  have hf'_bij : Function.Bijective f' := Finite.injective_iff_bijective.mp hf'_inj
  let π : List (Fin (cdJobs ds).length) := (List.finRange (cdJobs ds).length).map f'
  have hperm : π.Perm (List.finRange (cdJobs ds).length) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hf'_inj)
      (List.nodup_finRange _)).mpr fun j ↦ ⟨fun _ ↦ List.mem_finRange j, fun _ ↦ by
        obtain ⟨x, rfl⟩ := hf'_bij.2 j; exact List.mem_map_of_mem (List.mem_finRange x)⟩
  have hπ_len : π.length = N := by simp [π, hN]
  have hslots : ∀ p : Fin N, (π[p.1]'(by omega)).1 = (cdSchedFun m mask p).1 := fun p ↦ by
    simp [π, f', f]
  let a := cdJobA ds; let b := cdJobB ds; let h := cdJobH ds
  have hearly_undet := canonical_early_undet ds mask π hπ_len hslots
  have hundet_m : (stepStartTimes a b h π)[m]'(by
      rw [length_stepStartTimes, hπ_len]; omega) ≤ h (π[m]'(by omega)) := by
    have hsl := hslots ⟨m, by omega⟩; rw [val_cdSchedFun] at hsl
    dsimp only at hsl; simp only [lt_irrefl, ↓reduceIte] at hsl
    have hh_enf : h (π[m]'(by omega)) = cdHEnf ds := by
      change ((cdJobs ds)[(π[m]'(by omega)).1]).2.2 = _; simp [hsl, hjobs_enf, cdEnf]
    rw [hh_enf]
    have hq := getElem_stepStartTimes_eq_sum_fin a b h π ⟨m, by omega⟩
    simp only at hq; rw [hq]
    let e : Fin N ≃ Fin π.length := finCongr hπ_len.symm
    rw [← Equiv.sum_comp e, sum_fin_split_two_mul_add_one]
    have hmid : (if (e ⟨m, by omega⟩).1 < m then stepProcTime a b h π[(e ⟨m, by omega⟩).1]
        ((stepStartTimes a b h π)[(e ⟨m, by omega⟩).1]'(by
          rw [length_stepStartTimes]; exact (e _).2)) else 0) = 0 := by simp [e]
    have hright : (∑ i : Fin m, if (e ⟨m + 1 + i.1, by omega⟩).1 < m then
        stepProcTime a b h π[(e ⟨m + 1 + i.1, by omega⟩).1]
          ((stepStartTimes a b h π)[(e ⟨m + 1 + i.1, by omega⟩).1]'(by
            rw [length_stepStartTimes]; exact (e _).2)) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [e, show ¬ m + 1 + i.1 < m by omega]
    have hleft : (∑ i : Fin m, if (e ⟨i.1, by omega⟩).1 < m then
        stepProcTime a b h π[(e ⟨i.1, by omega⟩).1]
          ((stepStartTimes a b h π)[(e ⟨i.1, by omega⟩).1]'(by
            rw [length_stepStartTimes]; exact (e _).2)) else 0) =
        ∑ i : Fin m, (cdM ds i.1 + if mask.getD i.1 false then cdZ ds * ds.getD i.1 0 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        change (if i.1 < m then stepProcTime a b h (π[i.1]'(by omega))
          ((stepStartTimes a b h π)[i.1]'(by rw [length_stepStartTimes, hπ_len]; omega)) else 0) = _
        rw [ite_eq_left i.2]; exact (hearly_undet m le_rfl ⟨i.1, by omega⟩ i.2).2
    change (∑ i : Fin m, if (e ⟨i.1, by omega⟩).1 < m then _ else 0) +
      (if (e ⟨m, by omega⟩).1 < m then _ else 0) +
      (∑ i : Fin m, if (e ⟨m + 1 + i.1, by omega⟩).1 < m then _ else 0) ≤ _
    rw [hleft, hmid, hright, add_zero, add_zero, Finset.sum_add_distrib,
      ← list_sum_map_range_eq_finset, cdHEnf, ← hB, maskedSum_true_eq_sum_fin ds mask hmlen,
      Finset.mul_sum]
    exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring))
  have hundet : ∀ p : Fin N, p.1 ≤ m →
      (stepStartTimes a b h π)[p.1]'(by rw [length_stepStartTimes, hπ_len]; exact p.2) ≤
        h (π[p.1]'(by omega)) := fun p hp ↦
    (lt_or_eq_of_le hp).elim (fun hlt ↦ (hearly_undet m le_rfl p hlt).1)
      (fun heq ↦ by simpa only [heq] using hundet_m)
  have hdet : ∀ p : Fin N, m < p.1 → h (π[p.1]'(by omega)) <
      (stepStartTimes a b h π)[p.1]'(by rw [length_stepStartTimes, hπ_len]; exact p.2) :=
    fun p hp ↦ by
      have htau_le := stepProcTime_le_start_of_lt a b h π
        (p := ⟨m, by omega⟩) (q := ⟨p.1, by omega⟩) hp
      dsimp only at htau_le
      have htau_enf : stepProcTime a b h (π[m]'(by omega))
          ((stepStartTimes a b h π)[m]'(by rw [length_stepStartTimes, hπ_len]; omega)) =
          cdM ds m := by
        rw [stepProcTime_of_le hundet_m]
        have hsl := hslots ⟨m, by omega⟩; rw [val_cdSchedFun] at hsl
        dsimp only at hsl; simp only [lt_irrefl, ↓reduceIte] at hsl
        change ((cdJobs ds)[(π[m]'(by omega)).1]).1 = _
        simp [hsl, hjobs_enf, cdEnf, ← hm_def]
      have hh_late : h (π[p.1]'(by omega)) = cdH ds (p.1 - (m + 1)) := by
        have hsl := hslots p; rw [val_cdSchedFun] at hsl
        simp only [show ¬ p.1 < m by omega, show ¬ p.1 = m by omega, ↓reduceIte] at hsl
        have hi : p.1 - (m + 1) < m := by have := p.2; omega
        change ((cdJobs ds)[(π[p.1]'(by omega)).1]).2.2 = _
        cases hm : mask.getD (p.1 - (m + 1)) false <;>
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
        · simp [hsl, (hjobs.1 _ hi).1, cdHeavy]
        · simp [hsl, (hjobs.1 _ hi).2, cdLight]
      rw [hh_late]
      have hlt1 := cdH_lt_cdM ds (p.1 - (m + 1))
      have hle2 := cdM_mono ds (show p.1 - (m + 1) ≤ m by have := p.2; omega)
      omega
  have heval := eval_canonical_schedule ds mask hmlen π hπ_len hslots hundet hdet
  refine ⟨π, hperm, ?_⟩
  change stepTotalCompletionTime (cdJobA ds) (cdJobB ds) (cdJobH ds) π ≤ cdK ds
  dsimp only [cdK]; rw [hB] at heval; omega

private lemma sum_slot_procTime_le_cdK (ds : List ℕ) (π : List (Fin (cdJobs ds).length))
    (hπ_len : π.length = 2 * ds.length + 1)
    (hcost : stepTotalCompletionTime (cdJobA ds) (cdJobB ds) (cdJobH ds) π ≤ cdK ds) :
    (∑ p : Fin (2 * ds.length + 1),
      (2 * ds.length + 1 - p.1) *
        stepProcTime (cdJobA ds) (cdJobB ds) (cdJobH ds) (π[p.1]'(by omega))
          ((stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
            rw [length_stepStartTimes, hπ_len]; exact p.2))) ≤ cdK ds := by
  rw [stepTotalCompletionTime_eq_sum_fin] at hcost
  let e : Fin (2 * ds.length + 1) ≃ Fin π.length := finCongr hπ_len.symm
  rw [← Equiv.sum_comp e] at hcost
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_)) hcost
  have hp : (e p).1 = p.1 := rfl
  exact congrArg (· * _) (by rw [hp, hπ_len])

private lemma eq_late_finset_of_card_of_weight (ds : List ℕ)
    (D : Finset (Fin (2 * ds.length + 1))) (hD_card : ds.length ≤ D.card)
    (hD_weight : (∑ p ∈ D, (2 * ds.length + 1 - p.1)) ≤ cdWLate ds) :
    D = Finset.univ.filter fun p : Fin (2 * ds.length + 1) ↦ decide (ds.length < p.1) := by
  let m := ds.length
  let N := 2 * m + 1
  let Late : Finset (Fin N) := Finset.univ.filter fun p ↦ decide (m < p.1)
  change D = Late
  have hLate_props : Late.card = m ∧ (∑ p ∈ Late, (N - p.1)) = cdWLate ds := by
    let emb : Fin m ↪ Fin N := ⟨fun i ↦ ⟨m + 1 + i.1, by omega⟩,
      fun i₁ i₂ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)⟩
    have hemb : ∀ i : Fin m, (emb i).1 = m + 1 + i.1 := fun _ ↦ rfl
    have hLate_eq : Late = Finset.univ.map emb := by
      ext p; simp only [Late, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_map]
      exact ⟨fun hp ↦ ⟨⟨p.1 - (m + 1), by have := p.2; omega⟩,
          Fin.ext (by rw [hemb]; dsimp only; omega)⟩,
        fun ⟨i, hi⟩ ↦ by have := congrArg Fin.val hi; rw [hemb] at this; omega⟩
    rw [hLate_eq, Finset.card_map, Finset.card_fin, Finset.sum_map]
    refine ⟨rfl, ?_⟩
    rw [cdWLate, list_sum_map_range_eq_finset]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hemb]; have := i.2; dsimp only [N]; omega
  let k := (Late \ D).card
  let r := (D \ Late).card
  have hcard_D : D.card = (D ∩ Late).card + r := (Finset.card_inter_add_card_sdiff D Late).symm
  have hcard_L : Late.card = (D ∩ Late).card + k := by
    rw [Finset.inter_comm]; exact (Finset.card_inter_add_card_sdiff Late D).symm
  have hrk : k ≤ r := by omega
  have hsum_D : (∑ p ∈ D, (N - p.1)) =
      (∑ p ∈ D \ Late, (N - p.1)) + ∑ p ∈ D ∩ Late, (N - p.1) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter D Late), Finset.sdiff_union_inter]
  have hsum_L : (∑ p ∈ Late, (N - p.1)) =
      (∑ p ∈ Late \ D, (N - p.1)) + ∑ p ∈ D ∩ Late, (N - p.1) := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter Late D),
      Finset.sdiff_union_inter]
  have hLD_ub : (∑ p ∈ Late \ D, (N - p.1)) ≤ k * m := by
    simpa [k] using Finset.sum_le_card_nsmul (Late \ D) (fun p ↦ N - p.1) m fun p hp ↦ by
      have hm_lt : m < p.1 := by
        simpa [Late] using (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      dsimp only [N]; omega
  have hDL_lb : r * (m + 1) ≤ ∑ p ∈ D \ Late, (N - p.1) := by
    simpa [r] using Finset.card_nsmul_le_sum (D \ Late) (fun p ↦ N - p.1) (m + 1) fun p hp ↦ by
      have hm_le : p.1 ≤ m := by
        have hnot := (Finset.mem_sdiff.mp hp).2
        simpa [Late] using hnot
      dsimp only [N]; omega
  have hr0 : r = 0 := by
    have hkm_le : k * m ≤ r * m := Nat.mul_le_mul_right m hrk
    have hrm : r * (m + 1) = r * m + r := by ring
    linarith [hD_weight, hLate_props.2, hsum_D, hsum_L, hLD_ub, hDL_lb, hkm_le, hrm]
  have hsub : D ⊆ Late := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hr0)
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

private lemma backward_undet_and_det (ds : List ℕ) (π : List (Fin (cdJobs ds).length))
    (hperm : π.Perm (List.finRange (cdJobs ds).length))
    (hπ_len : π.length = 2 * ds.length + 1)
    (hcost : stepTotalCompletionTime (cdJobA ds) (cdJobB ds) (cdJobH ds) π ≤ cdK ds) :
    (∀ p : Fin (2 * ds.length + 1), p.1 ≤ ds.length →
      (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
        rw [length_stepStartTimes, hπ_len]; exact p.2) ≤ cdJobH ds (π[p.1]'(by omega))) ∧
    (∀ p : Fin (2 * ds.length + 1), ds.length < p.1 →
      cdJobH ds (π[p.1]'(by omega)) <
        (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
          rw [length_stepStartTimes, hπ_len]; exact p.2)) := by
  let m := ds.length
  let N := 2 * m + 1
  have hjobs_len : (cdJobs ds).length = N := length_cdJobs ds
  let f : Fin N → Fin N := fun p ↦ Fin.cast hjobs_len (π[p.1]'(by omega))
  have hf_inj : Function.Injective f := fun p q hpq ↦ Fin.ext <|
    (hperm.nodup_iff.mpr (List.nodup_finRange _)).getElem_inj_iff.mp
      (Fin.cast_injective hjobs_len hpq)
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  let s : Fin N → ℕ := fun p ↦
    (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
      rw [length_stepStartTimes, hπ_len]; exact p.2)
  let τ : Fin N → ℕ := fun p ↦ stepProcTime (cdJobA ds) (cdJobB ds) (cdJobH ds)
    (π[p.1]'(by omega)) (s p)
  have hsum_le : (∑ p : Fin N, (N - p.1) * τ p) ≤ cdK ds :=
    sum_slot_procTime_le_cdK ds π hπ_len hcost
  obtain ⟨pEnf, hpEnf⟩ := hf_bij.2 ⟨2 * m, by omega⟩
  have hpEnf_val : (π[pEnf.1]'(by omega)).1 = 2 * m := congrArg Fin.val hpEnf
  have henf_undet : s pEnf ≤ cdJobH ds (π[pEnf.1]'(by omega)) := by
    by_contra hgt; push Not at hgt
    have hτ_enf : cdPEnf ds ≤ τ pEnf := by
      dsimp only [τ]
      rw [stepProcTime_of_gt hgt, ((cdJobs_props ds (π[pEnf.1]'(by omega))).2.2.1 hpEnf_val).1]
      exact Nat.le_add_left _ _
    have h1 : 1 * cdPEnf ds ≤ (N - pEnf.1) * τ pEnf :=
      Nat.mul_le_mul (by have := pEnf.2; omega) hτ_enf
    have h2 := Finset.single_le_sum (f := fun p : Fin N ↦ (N - p.1) * τ p)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ pEnf)
    dsimp only [cdPEnf] at h1; omega
  have hpair_ord : ∀ (i : Fin m) (p q : Fin N), p.1 < q.1 →
      (π[p.1]'(by omega)).1 / 2 = i.1 → (π[q.1]'(by omega)).1 / 2 = i.1 →
      cdJobH ds (π[q.1]'(by omega)) < s q := fun i p q hpq hp_div hq_div ↦ by
    have hst := stepProcTime_le_start_of_lt (cdJobA ds) (cdJobB ds) (cdJobH ds) π
      (p := ⟨p.1, by omega⟩) (q := ⟨q.1, by omega⟩) hpq
    have ha_le : cdM ds i.1 ≤ τ p :=
      (hp_div ▸ (cdJobs_props ds (π[p.1]'(by omega))).1).trans (le_stepProcTime (Nat.zero_le _) _)
    have hhq : cdJobH ds (π[q.1]'(by omega)) < cdM ds i.1 :=
      hq_div ▸ (cdJobs_props ds (π[q.1]'(by omega))).2.2.2
    exact lt_of_lt_of_le hhq (ha_le.trans hst)
  have hpair_det : ∀ i : Fin m, ∃ q : Fin N, (f q).1 / 2 = i.1 ∧
      cdJobH ds (π[q.1]'(by omega)) < s q := fun i ↦ by
    obtain ⟨p₀, hp₀⟩ := hf_bij.2 ⟨2 * i.1, by omega⟩
    obtain ⟨p₁, hp₁⟩ := hf_bij.2 ⟨2 * i.1 + 1, by omega⟩
    have hv₀ : (π[p₀.1]'(by omega)).1 = 2 * i.1 := congrArg Fin.val hp₀
    have hv₁ : (π[p₁.1]'(by omega)).1 = 2 * i.1 + 1 := congrArg Fin.val hp₁
    rcases lt_trichotomy p₀.1 p₁.1 with h01 | heq | h10
    · exact ⟨p₁, by simp [hp₁]; omega, hpair_ord i p₀ p₁ h01 (by omega) (by omega)⟩
    · obtain rfl : p₀ = p₁ := Fin.ext heq; omega
    · exact ⟨p₀, by simp [hp₀], hpair_ord i p₁ p₀ h10 (by omega) (by omega)⟩
  let D : Finset (Fin N) := Finset.univ.filter fun p ↦ decide (cdJobH ds (π[p.1]'(by omega)) < s p)
  have hD_card : m ≤ D.card := by
    choose g hg_div hg_det using hpair_det
    have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦ Fin.ext <| by
      rw [← hg_div i₁, ← hg_div i₂, heq]
    have hsub : Finset.univ.map ⟨g, hg_inj⟩ ⊆ D := fun p hp ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp; simp [D, hg_det i]
    simpa using Finset.card_le_card hsub
  have hD_weight : (∑ p ∈ D, (N - p.1)) ≤ cdWLate ds := by
    have hmul : (∑ p ∈ D, (N - p.1)) * cdPPair ds ≤ ∑ p : Fin N, (N - p.1) * τ p := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ D))
      have hgt : cdJobH ds (π[p.1]'(by omega)) < s p := by
        simpa [D] using (Finset.mem_filter.mp hp).2
      have hne_enf : p ≠ pEnf := fun heq ↦ not_le.mpr hgt (heq ▸ henf_undet)
      have hj_lt : (π[p.1]'(by omega)).1 < 2 * m := by
        have hne_val : (f p).1 ≠ 2 * m := fun hv ↦
          hne_enf (hf_inj (Fin.ext (hv.trans (congrArg Fin.val hpEnf.symm))))
        have := (f p).2; change (π[p.1]'(by omega)).1 ≠ 2 * m at hne_val; omega
      have hb_le := ((cdJobs_props ds (π[p.1]'(by omega))).2.1 hj_lt).1
      have hτ_ge : cdPPair ds ≤ τ p := by dsimp only [τ]; rw [stepProcTime_of_gt hgt]; omega
      exact Nat.mul_le_mul_left _ hτ_ge
    have hK_lt : cdK ds < (cdWLate ds + 1) * cdPPair ds :=
      calc cdK ds
          ≤ cdCAllB ds := Nat.sub_le _ _
        _ < cdPPair ds + cdWLate ds * cdPPair ds := Nat.add_lt_add_right (Nat.lt_succ_self _) _
        _ = (cdWLate ds + 1) * cdPPair ds := by ring
    by_contra hgt; push Not at hgt
    have hgt' : cdWLate ds + 1 ≤ ∑ p ∈ D, (N - p.1) := hgt
    have hge := Nat.mul_le_mul_right (cdPPair ds) hgt'
    omega
  have hD_eq := eq_late_finset_of_card_of_weight ds D hD_card hD_weight
  have hdet_iff : ∀ p : Fin N, cdJobH ds (π[p.1]'(by omega)) < s p ↔ m < p.1 := fun p ↦ by
    have hmem_eq : p ∈ D ↔ p ∈ Finset.univ.filter (fun q : Fin N ↦ decide (m < q.1)) := by
      rw [hD_eq]
    simpa [D] using hmem_eq
  exact ⟨fun p hp ↦ not_lt.mp fun hlt ↦ not_lt.mpr hp ((hdet_iff p).mp hlt),
    fun p hp ↦ (hdet_iff p).mpr hp⟩

private lemma backward_early_and_late_levels (ds : List ℕ) (π : List (Fin (cdJobs ds).length))
    (hperm : π.Perm (List.finRange (cdJobs ds).length))
    (hπ_len : π.length = 2 * ds.length + 1)
    (hcost : stepTotalCompletionTime (cdJobA ds) (cdJobB ds) (cdJobH ds) π ≤ cdK ds)
    (hundet : ∀ p : Fin (2 * ds.length + 1), p.1 ≤ ds.length →
      (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
        rw [length_stepStartTimes, hπ_len]; exact p.2) ≤ cdJobH ds (π[p.1]'(by omega)))
    (hdet : ∀ p : Fin (2 * ds.length + 1), ds.length < p.1 →
      cdJobH ds (π[p.1]'(by omega)) <
        (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
          rw [length_stepStartTimes, hπ_len]; exact p.2)) :
    (∀ q : Fin (ds.length + 1), (π[q.1]'(by omega)).1 / 2 = q.1) ∧
    (∀ r : Fin ds.length, (π[ds.length + 1 + r.1]'(by omega)).1 / 2 = r.1) := by
  let m := ds.length
  let N := 2 * m + 1
  have hjobs_len : (cdJobs ds).length = N := length_cdJobs ds
  let f : Fin N → Fin N := fun p ↦ Fin.cast hjobs_len (π[p.1]'(by omega))
  have hf_inj : Function.Injective f := fun p q hpq ↦ Fin.ext <|
    (hperm.nodup_iff.mpr (List.nodup_finRange _)).getElem_inj_iff.mp
      (Fin.cast_injective hjobs_len hpq)
  let s : Fin N → ℕ := fun p ↦
    (stepStartTimes (cdJobA ds) (cdJobB ds) (cdJobH ds) π)[p.1]'(by
      rw [length_stepStartTimes, hπ_len]; exact p.2)
  let τ : Fin N → ℕ := fun p ↦ stepProcTime (cdJobA ds) (cdJobB ds) (cdJobH ds)
    (π[p.1]'(by omega)) (s p)
  have hsum_le : (∑ p : Fin N, (N - p.1) * τ p) ≤ cdK ds :=
    sum_slot_procTime_le_cdK ds π hπ_len hcost
  let earlyLvl : Fin (m + 1) → Fin (m + 1) :=
    fun q ↦ ⟨(f ⟨q.1, by omega⟩).1 / 2, by have := (f ⟨q.1, by omega⟩).2; omega⟩
  have hearly_mono : StrictMono earlyLvl := fun q₁ q₂ hq ↦ by
    change q₁.1 < q₂.1 at hq
    let p₁ : Fin N := ⟨q₁.1, by omega⟩; let p₂ : Fin N := ⟨q₂.1, by omega⟩
    have hu₂ : s p₂ ≤ cdJobH ds (π[p₂.1]'(by omega)) :=
      hundet p₂ (by have := q₂.2; dsimp only [p₂]; omega)
    have hst : τ p₁ ≤ s p₂ := stepProcTime_le_start_of_lt (cdJobA ds) (cdJobB ds) (cdJobH ds) π
      (p := ⟨q₁.1, by omega⟩) (q := ⟨q₂.1, by omega⟩) hq
    have ha₁ : cdM ds (earlyLvl q₁).1 ≤ τ p₁ :=
      (cdJobs_props ds (π[p₁.1]'(by omega))).1.trans (le_stepProcTime (Nat.zero_le _) _)
    have hh₂ : cdJobH ds (π[p₂.1]'(by omega)) < cdM ds (earlyLvl q₂).1 :=
      (cdJobs_props ds (π[p₂.1]'(by omega))).2.2.2
    by_contra hnot; push Not at hnot
    have hle_M := cdM_mono ds hnot; omega
  have hearly_id : ∀ q : Fin (m + 1), (f ⟨q.1, by omega⟩).1 / 2 = q.1 :=
    fun q ↦ congrArg Fin.val (strictMono_fin_eq_id hearly_mono q)
  have hf_m : (f ⟨m, by omega⟩).1 = 2 * m := by
    have h1 := hearly_id ⟨m, by omega⟩; dsimp only at h1; have h2 := (f ⟨m, by omega⟩).2; omega
  have hlate_lt : ∀ r : Fin m, (f ⟨m + 1 + r.1, by omega⟩).1 < 2 * m := fun r ↦ by
    have hne : f ⟨m + 1 + r.1, by omega⟩ ≠ f ⟨m, by omega⟩ := fun heq ↦ by
      have := congrArg Fin.val (hf_inj heq); dsimp only at this; omega
    have hne_val : (f ⟨m + 1 + r.1, by omega⟩).1 ≠ 2 * m := fun hv ↦
      hne (Fin.ext (hv.trans hf_m.symm))
    have := (f ⟨m + 1 + r.1, by omega⟩).2; omega
  let lateLvl : Fin m → Fin m :=
    fun r ↦ ⟨(f ⟨m + 1 + r.1, by omega⟩).1 / 2, by have := hlate_lt r; omega⟩
  have hlate_inj : Function.Injective lateLvl := fun r₁ r₂ heq ↦ by
    let i := (lateLvl r₁).1
    have hi : i < m := (lateLvl r₁).2
    have hv₀ : (f ⟨i, by omega⟩).1 / 2 = i := hearly_id ⟨i, by omega⟩
    have hv₁ : (f ⟨m + 1 + r₁.1, by omega⟩).1 / 2 = i := rfl
    have hv₂ : (f ⟨m + 1 + r₂.1, by omega⟩).1 / 2 = i := congrArg Fin.val heq.symm
    have hlt₀ : (f ⟨i, by omega⟩).1 < 2 * m := by omega
    have hlt₁ := hlate_lt r₁; have hlt₂ := hlate_lt r₂
    have hne₀₁ : (f ⟨i, by omega⟩).1 ≠ (f ⟨m + 1 + r₁.1, by omega⟩).1 := fun h1 ↦ by
      have := congrArg Fin.val (hf_inj (Fin.ext h1)); dsimp only at this; omega
    have hne₀₂ : (f ⟨i, by omega⟩).1 ≠ (f ⟨m + 1 + r₂.1, by omega⟩).1 := fun h1 ↦ by
      have := congrArg Fin.val (hf_inj (Fin.ext h1)); dsimp only at this; omega
    have h12 : (f ⟨m + 1 + r₁.1, by omega⟩).1 = (f ⟨m + 1 + r₂.1, by omega⟩).1 := by omega
    have hr := congrArg Fin.val (hf_inj (Fin.ext h12))
    dsimp only at hr; ext; omega
  let σ : Fin m ≃ Fin m := Equiv.ofBijective lateLvl (Finite.injective_iff_bijective.mp hlate_inj)
  have hσ_id : ∀ r : Fin m, σ r = r := by
    by_contra hnot; push Not at hnot
    have hrg := (rearrangement_gap (cdM ds) (cdM_gap_succ ds) σ).2 hnot
    have hcost_lb : (∑ i : Fin m, ((2 * m + 1 - i.1) * cdM ds i.1 + (m - i.1) * cdM ds i.1)) +
        (m + 1) * cdM ds m + cdG ds + cdWLate ds * cdPPair ds ≤
        ∑ p : Fin N, (N - p.1) * τ p := by
      rw [sum_fin_split_two_mul_add_one]
      have hleft_lb : (∑ i : Fin m, (2 * m + 1 - i.1) * cdM ds i.1) ≤
          ∑ i : Fin m, (N - i.1) * τ ⟨i.1, by omega⟩ :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ <|
          ((hearly_id ⟨i.1, by omega⟩) ▸ (cdJobs_props ds (π[i.1]'(by omega))).1).trans
            (le_stepProcTime (Nat.zero_le _) _)
      have hmid_lb : (m + 1) * cdM ds m ≤ (N - m) * τ ⟨m, by omega⟩ := by
        rw [show N - m = m + 1 by dsimp only [N]; omega]
        exact Nat.mul_le_mul_left _ <|
          ((hearly_id ⟨m, by omega⟩) ▸ (cdJobs_props ds (π[m]'(by omega))).1).trans
            (le_stepProcTime (Nat.zero_le _) _)
      have hright_lb : (∑ r : Fin m, (m - r.1) * cdM ds (σ r).1) + cdWLate ds * cdPPair ds ≤
          ∑ r : Fin m, (N - (m + 1 + r.1)) * τ ⟨m + 1 + r.1, by omega⟩ := by
        rw [cdWLate, list_sum_map_range_eq_finset, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [show N - (m + 1 + r.1) = m - r.1 by dsimp only [N]; omega, ← Nat.mul_add]
        refine Nat.mul_le_mul_left _ ?_
        dsimp only [τ]
        rw [stepProcTime_of_gt (hdet ⟨m + 1 + r.1, by omega⟩ (by dsimp only; omega))]
        exact Nat.add_le_add (cdJobs_props ds (π[m + 1 + r.1]'(by omega))).1
          (((cdJobs_props ds (π[m + 1 + r.1]'(by omega))).2.1 (hlate_lt r)).1)
      rw [Finset.sum_add_distrib]
      linarith [hleft_lb, hmid_lb, hright_lb, hrg]
    have hK_le : cdK ds ≤ cdC0 ds + cdWLate ds * cdPPair ds := Nat.sub_le _ _
    linarith [hsum_le, hcost_lb, cdC0_lt_sum_cdM_add_cdG ds, hK_le]
  exact ⟨hearly_id, fun r ↦ congrArg Fin.val (hσ_id r)⟩

private lemma backward_mem_posPartitionLanguage {ds : List ℕ}
    (hmem : partitionToStepDetCompletion ds ∈ stepDetCompletionLanguage) :
    ds ∈ posPartitionLanguage := by
  rw [partitionToStepDetCompletion_eq] at hmem
  cases hv : cdValid ds
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, mem_stepDetCompletionLanguage_iff] at hmem
    obtain ⟨π, hperm, hle⟩ := hmem
    obtain rfl : π = [0] := List.perm_singleton.mp hperm
    simp [stepTotalCompletionTime_cons] at hle
  · obtain ⟨hm2, hpos, heven⟩ := (cdValid_eq_true_iff ds).mp hv
    simp only [hv, ↓reduceIte, mem_stepDetCompletionLanguage_iff] at hmem
    obtain ⟨π, hperm, hcost⟩ := hmem
    let m := ds.length
    let N := 2 * m + 1
    have hjobs_len : (cdJobs ds).length = N := length_cdJobs ds
    have hπ_len : π.length = N := by simpa [hjobs_len] using hperm.length_eq
    let f : Fin N → Fin N := fun p ↦ Fin.cast hjobs_len (π[p.1]'(by omega))
    have hf_inj : Function.Injective f := fun p q hpq ↦ Fin.ext <|
      (hperm.nodup_iff.mpr (List.nodup_finRange _)).getElem_inj_iff.mp
        (Fin.cast_injective hjobs_len hpq)
    obtain ⟨hundet, hdet⟩ := backward_undet_and_det ds π hperm hπ_len hcost
    obtain ⟨hearly_id, hlate_id⟩ :=
      backward_early_and_late_levels ds π hperm hπ_len hcost hundet hdet
    have hf_m : (f ⟨m, by omega⟩).1 = 2 * m := by
      have h1 := hearly_id ⟨m, by omega⟩; have h2 := (f ⟨m, by omega⟩).2
      change (f ⟨m, by omega⟩).1 / 2 = m at h1; omega
    let mask : List Bool := (List.finRange m).map fun i ↦ decide ((f ⟨i.1, by omega⟩).1 = 2 * i.1)
    have hmlen : mask.length = m := by simp [mask]
    have hget_mask : ∀ i : Fin m,
        mask.getD i.1 false = decide ((f ⟨i.1, by omega⟩).1 = 2 * i.1) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]; simp [mask]
    have hslots : ∀ p : Fin N, (π[p.1]'(by omega)).1 = (cdSchedFun m mask p).1 := fun p ↦ by
      change (f p).1 = (cdSchedFun m mask p).1
      rw [val_cdSchedFun]; dsimp only
      by_cases hp1 : p.1 < m
      · have hgm := hget_mask ⟨p.1, hp1⟩; dsimp only at hgm
        have hfp : (⟨p.1, by omega⟩ : Fin N) = p := Fin.ext rfl
        rw [hfp] at hgm; simp only [hp1, ↓reduceIte, hgm]
        have hdiv : (f p).1 / 2 = p.1 := hearly_id ⟨p.1, by omega⟩
        by_cases heq2 : (f p).1 = 2 * p.1
        · simp [heq2]
        · simp only [decide_eq_false heq2, Bool.false_eq_true, ↓reduceIte]; omega
      · by_cases hp2 : p.1 = m
        · simp [show p = ⟨m, by omega⟩ from Fin.ext hp2, hf_m]
        · simp only [hp1, hp2, ↓reduceIte]
          let i : Fin m := ⟨p.1 - (m + 1), by have := p.2; omega⟩
          have hp_eq : p = ⟨m + 1 + i.1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
          change (f p).1 = if mask.getD i.1 false then 2 * i.1 + 1 else 2 * i.1
          rw [hp_eq, hget_mask i]
          have hi_lt := i.2
          have hdiv_e : (f ⟨i.1, by omega⟩).1 / 2 = i.1 := hearly_id ⟨i.1, by omega⟩
          have hdiv_l : (f ⟨m + 1 + i.1, by omega⟩).1 / 2 = i.1 := hlate_id i
          have hne_el : (f ⟨i.1, by omega⟩).1 ≠ (f ⟨m + 1 + i.1, by omega⟩).1 := fun h1 ↦ by
            have := congrArg Fin.val (hf_inj (Fin.ext h1)); dsimp only at this; omega
          by_cases heq2 : (f ⟨i.1, by omega⟩).1 = 2 * i.1
          · simp only [decide_eq_true heq2, ↓reduceIte]; omega
          · simp only [decide_eq_false heq2, Bool.false_eq_true, ↓reduceIte]; omega
    have heval := eval_canonical_schedule ds mask hmlen π hπ_len hslots hundet hdet
    have hm_ub : maskedSum ds mask true ≤ cdB ds := by
      have hu_m := hundet ⟨m, by omega⟩ le_rfl
      have hh_m : cdJobH ds (π[m]'(by omega)) = cdHEnf ds :=
        ((cdJobs_props ds (π[m]'(by omega))).2.2.1 hf_m).2
      dsimp only at hu_m; rw [heval.1, hh_m, cdHEnf] at hu_m
      exact Nat.le_of_mul_le_mul_left (by omega : cdZ ds * maskedSum ds mask true ≤ cdZ ds * cdB ds)
        (cdZ_pos ds)
    have hm_lb : cdB ds ≤ maskedSum ds mask true := by
      have hK_def : cdK ds + cdZ ds * cdB ds = cdCAllB ds := by
        have := cdZ_mul_cdB_le_cdCAllB ds; dsimp only [cdK]; omega
      exact Nat.le_of_mul_le_mul_left
        (by linarith [hcost, heval.2, hK_def] : cdZ ds * cdB ds ≤ cdZ ds * maskedSum ds mask true)
        (cdZ_pos ds)
    have hm_eq : maskedSum ds mask true = cdB ds := le_antisymm hm_ub hm_lb
    have hcomp := maskedSum_true_add_false ds mask hmlen
    refine (mem_posPartitionLanguage_iff ds).mpr
      ⟨hm2, hpos, (mem_partitionLanguage_iff ds).mpr ⟨mask, hmlen, ?_⟩⟩
    dsimp only [cdB] at hm_eq; rw [cdSum_eq_sum] at hm_eq; omega

/-- Exact membership equivalence for `partitionToStepDetCompletion`:
`partitionToStepDetCompletion ds` belongs to `stepDetCompletionLanguage` if and only if `ds`
belongs to `posPartitionLanguage`. -/
theorem partitionToStepDetCompletion_mem_iff (ds : List ℕ) :
    partitionToStepDetCompletion ds ∈ stepDetCompletionLanguage ↔ ds ∈ posPartitionLanguage := by
  exact ⟨backward_mem_posPartitionLanguage, forward_mem_stepDetCompletionLanguage⟩

/-- Concrete yes-instance witness: the balanced positive partition instance `[5, 5, 2, 2]` maps to
a yes-instance of `stepDetCompletionLanguage`. -/
theorem partitionToStepDetCompletion_yes_mem :
    partitionToStepDetCompletion [5, 5, 2, 2] ∈ stepDetCompletionLanguage := by
  exact (partitionToStepDetCompletion_mem_iff [5, 5, 2, 2]).mpr partition_witness_5522.2.2.1

/-- Concrete no-instance witness: the unbalanced positive list `[4, 3, 3]` maps to a no-instance of
`stepDetCompletionLanguage`. -/
theorem partitionToStepDetCompletion_no_notMem :
    partitionToStepDetCompletion [4, 3, 3] ∉ stepDetCompletionLanguage := by
  rw [partitionToStepDetCompletion_mem_iff, mem_posPartitionLanguage_iff]
  rintro ⟨_, _, h⟩
  exact partition_witness_433.2.2.1 h

end AlgebraicSoundness

end Scheduling
