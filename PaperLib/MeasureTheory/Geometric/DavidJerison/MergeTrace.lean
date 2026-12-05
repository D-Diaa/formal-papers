/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Alternating Step Functions and Merge-Trace Lipschitz Stability

This module develops the one-dimensional combinatorial merge-trace construction used in the
David--Jerison theorem (1990) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. Alternating step functions `PaperLib.MeasureTheory.altStep` associated with strictly
   increasing jump lists `J : List ℝ`.
2. Minimal-gap selection `PaperLib.MeasureTheory.minGapIdx`, adjacent-jump cancellation
   `PaperLib.MeasureTheory.mergeStep`, surviving jump `PaperLib.MeasureTheory.survivingJump`,
   merge traces `PaperLib.MeasureTheory.mergeTrace`, and the finite trace code set
   `PaperLib.MeasureTheory.validMergeTraces`.
3. Pointwise difference identity and single-jump $L^1$ norm
   (`PaperLib.MeasureTheory.altStep_singleton_l1_eq`,
   `PaperLib.MeasureTheory.altStep_mergeStep_sub`,
   `PaperLib.MeasureTheory.altStep_mergeStep_l1_eq`).
4. Close-$L^1$ rigid localization of jumps
   (`PaperLib.MeasureTheory.abs_getElem_sub_le_of_altStep_l1_lt`).
5. Single merge step $L^1$-stability and trace-fiber Lipschitz bound
   (`PaperLib.MeasureTheory.altStep_mergeStep_l1_le`,
   `PaperLib.MeasureTheory.abs_survivingJump_sub_le`).

## Main definitions

- `PaperLib.MeasureTheory.altStep`
- `PaperLib.MeasureTheory.minGapIdx`, `PaperLib.MeasureTheory.mergeStep`,
  `PaperLib.MeasureTheory.survivingJump`, `PaperLib.MeasureTheory.mergeTrace`,
  `PaperLib.MeasureTheory.validMergeTraces`

## Main results

- `PaperLib.MeasureTheory.altStep_singleton_l1_eq`
- `PaperLib.MeasureTheory.altStep_mergeStep_sub`,
  `PaperLib.MeasureTheory.altStep_mergeStep_l1_eq`
- `PaperLib.MeasureTheory.abs_getElem_sub_le_of_altStep_l1_lt`
- `PaperLib.MeasureTheory.altStep_mergeStep_l1_le`,
  `PaperLib.MeasureTheory.abs_survivingJump_sub_le`

## References

- G. David and D. Jerison, "Lipschitz approximation to hypersurfaces, harmonic measure, and
  singular integrals", *Indiana Univ. Math. J.* **39** (1990), no. 3, 831–845.
- G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Mathematical Surveys
  and Monographs **38**, American Mathematical Society (1993), `doi:10.1090/surv/038`.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace PaperLib.MeasureTheory

/-! ### Alternating Step Functions -/

section AltStep

/-- Alternating `{0, 1}`-valued step function `ψ_J` associated with a list `J : List ℝ`:
`altStep J t = 0` when `# {i | J[i] < t}` is even, and `1` when it is odd. -/
@[expose]
noncomputable def altStep (J : List ℝ) (t : ℝ) : ℝ :=
  if (J.countP (· < t)) % 2 = 0 then 0 else 1

/-- Definitional unfolding of `altStep`. -/
theorem altStep_def (J : List ℝ) (t : ℝ) :
    altStep J t = if (J.countP (· < t)) % 2 = 0 then 0 else 1 :=
  rfl

/-- `altStep [] t = 0`. -/
@[simp]
theorem altStep_nil (t : ℝ) : altStep [] t = 0 := by
  simp [altStep]

/-- Cons recurrence for `altStep`. -/
theorem altStep_cons (a : ℝ) (J : List ℝ) (t : ℝ) :
    altStep (a :: J) t = if a < t then 1 - altStep J t else altStep J t := by
  by_cases ha : a < t
  · have hmod := Nat.mod_two_eq_zero_or_one (J.countP (· < t))
    rcases hmod with h | h <;> simp [altStep, ha, h, Nat.add_mod]
  · simp [altStep, ha]

/-- `altStep` takes values in `{0, 1}`. -/
theorem altStep_eq_zero_or_one (J : List ℝ) (t : ℝ) :
    altStep J t = 0 ∨ altStep J t = 1 := by
  simp only [altStep]
  split_ifs <;> simp

/-- Nonnegativity of `altStep`. -/
theorem altStep_nonneg (J : List ℝ) (t : ℝ) : 0 ≤ altStep J t := by
  rcases altStep_eq_zero_or_one J t with h | h
  · rw [h]
  · rw [h]; norm_num

/-- Upper bound `altStep J t ≤ 1`. -/
theorem altStep_le_one (J : List ℝ) (t : ℝ) : altStep J t ≤ 1 := by
  rcases altStep_eq_zero_or_one J t with h | h
  · rw [h]; norm_num
  · rw [h]

/-- Absolute difference of two `altStep` functions is at most `1`. -/
theorem abs_altStep_sub_le_one (J₁ J₂ : List ℝ) (t : ℝ) :
    |altStep J₁ t - altStep J₂ t| ≤ 1 := by
  rcases altStep_eq_zero_or_one J₁ t with h1 | h1 <;>
    rcases altStep_eq_zero_or_one J₂ t with h2 | h2 <;>
    (rw [h1, h2]; norm_num)

/-- Borel measurability of `altStep J`. -/
theorem measurable_altStep (J : List ℝ) : Measurable (altStep J) := by
  induction J with
  | nil =>
    have h : altStep [] = fun _ ↦ (0 : ℝ) := funext altStep_nil
    rw [h]
    exact measurable_const
  | cons a J ih =>
    have h : altStep (a :: J) = fun t ↦ if a < t then 1 - altStep J t else altStep J t :=
      funext (altStep_cons a J)
    rw [h]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.sub ih) ih

/-- `AEStronglyMeasurable` for `altStep J` with respect to any measure. -/
theorem aestronglyMeasurable_altStep (J : List ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (altStep J) μ :=
  (measurable_altStep J).aestronglyMeasurable

/-- Singleton evaluation of `altStep`. -/
theorem altStep_singleton (a t : ℝ) : altStep [a] t = if a < t then 1 else 0 := by
  rw [altStep_cons, altStep_nil]
  split_ifs <;> norm_num

/-- If `t ≤ x` for all `x ∈ J`, then `altStep J t = 0`. -/
theorem altStep_eq_zero_of_forall_le {J : List ℝ} {t : ℝ} (hJ : ∀ x ∈ J, t ≤ x) :
    altStep J t = 0 := by
  have hcnt : J.countP (· < t) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    simp [hJ x hx]
  simp [altStep, hcnt]

/-- If `x < t` for all `x ∈ J` and `J.length` is odd, then `altStep J t = 1`. -/
theorem altStep_eq_one_of_forall_lt {J : List ℝ} {t : ℝ} (hodd : J.length % 2 = 1)
    (hJ : ∀ x ∈ J, x < t) : altStep J t = 1 := by
  have hcnt : J.countP (· < t) = J.length := by
    rw [List.countP_eq_length]
    intro x hx
    simpa using hJ x hx
  simp only [altStep, hcnt, hodd]
  norm_num

private theorem countP_lt_eq_of_pairwise {J : List ℝ}
    {t : ℝ} (k : ℕ) (hk : k ≤ J.length)
    (hlo : ∀ i : ℕ, (hi : i < k) → J[i] < t)
    (hhi : ∀ i : ℕ, (hi : k ≤ i) → (hi' : i < J.length) → t ≤ J[i]) :
    J.countP (· < t) = k := by
  induction J generalizing k with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hk
    subst hk; simp
  | cons a J ih =>
    rcases k with _ | k
    · have ha : t ≤ a := hhi 0 (Nat.zero_le 0) (by simp)
      have hrest : ∀ x ∈ J, t ≤ x := by
        intro x hx
        rw [List.mem_iff_getElem] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        exact hhi (j + 1) (Nat.zero_le _) (by simpa using Nat.succ_lt_succ hj)
      have hc0 : J.countP (· < t) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simp [hrest x hx]
      simp [ha, hc0]
    · have ha : a < t := hlo 0 (Nat.succ_pos k)
      have hk' : k ≤ J.length := by simpa using hk
      have ih_res := ih k hk'
        (fun i hi ↦ by simpa using hlo (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi hi' ↦ by simpa using hhi (i + 1) (Nat.succ_le_succ hi) (Nat.succ_lt_succ hi'))
      simp [ha, ih_res]

/-- Exact count of jumps strictly below `t` on the interval `(J[k], J[k+1]]` for a strictly
increasing list `J`. -/
theorem countP_lt_on_Ioc {J : List ℝ} (hJ : J.Pairwise (· < ·)) {k : ℕ}
    (hk : k + 1 < J.length) {t : ℝ} (ht1 : J[k] < t) (ht2 : t ≤ J[k + 1]) :
    J.countP (· < t) = k + 1 := by
  refine countP_lt_eq_of_pairwise (k + 1) (by omega) ?_ ?_
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · exact (List.pairwise_iff_getElem.mp hJ i k (by omega) (by omega) hik).trans ht1
    · exact ht1
  · intro i hi hi'
    rcases Nat.eq_or_lt_of_le hi with rfl | hki
    · exact ht2
    · exact ht2.trans
        (List.pairwise_iff_getElem.mp hJ (k + 1) i hk hi' hki).le

/-- Exact value of `altStep J t` on `(J[k], J[k+1]]` for a strictly increasing list `J`. -/
theorem altStep_on_Ioc {J : List ℝ} (hJ : J.Pairwise (· < ·)) {k : ℕ}
    (hk : k + 1 < J.length) {t : ℝ} (ht1 : J[k] < t) (ht2 : t ≤ J[k + 1]) :
    altStep J t = if (k + 1) % 2 = 0 then 0 else 1 := by
  simp [altStep, countP_lt_on_Ioc hJ hk ht1 ht2]

/-- Exact count of jumps strictly below `t` before `J[0]` is `0`. -/
theorem countP_lt_of_le_first {J : List ℝ} (hJ : J.Pairwise (· < ·)) (hpos : 0 < J.length)
    {t : ℝ} (ht : t ≤ J[0]) : J.countP (· < t) = 0 := by
  refine countP_lt_eq_of_pairwise 0 (Nat.zero_le _) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) ?_
  intro i _ hi'
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact ht
  · exact ht.trans (List.pairwise_iff_getElem.mp hJ 0 i hpos hi' hi0).le

/-- Exact count of jumps strictly below `t` after `J[J.length - 1]` is `J.length`. -/
theorem countP_lt_of_last_lt {J : List ℝ} (hJ : J.Pairwise (· < ·)) (hpos : 0 < J.length)
    {t : ℝ} (ht : J[J.length - 1] < t) : J.countP (· < t) = J.length := by
  refine countP_lt_eq_of_pairwise J.length le_rfl ?_ (fun i hi hi' ↦ absurd hi (not_le.mpr hi'))
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hi) with hil | hil
  · exact (List.pairwise_iff_getElem.mp hJ i (J.length - 1) hi (by omega) hil).trans ht
  · simpa [hil] using ht

end AltStep

/-! ### Minimal-Gap Selection, Merge Steps, and Merge Traces -/

section MergeOperations

private noncomputable def minGapAux (J : List ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let best := minGapAux J k
    if _h1 : k + 2 < J.length then
      if _h2 : best + 1 < J.length then
        if J[k + 2] - J[k + 1] < J[best + 1] - J[best] then k + 1 else best
      else best
    else best

private theorem minGapAux_le (J : List ℝ) (m : ℕ) : minGapAux J m ≤ m := by
  induction m with
  | zero => simp [minGapAux]
  | succ m ih =>
    simp only [minGapAux]
    split_ifs <;> omega

private theorem minGapAux_min (J : List ℝ) (m : ℕ) (hm : m + 1 < J.length) :
    ∀ i : ℕ, (hi : i ≤ m) →
      J[minGapAux J m + 1]'(by have := minGapAux_le J m; omega) -
        J[minGapAux J m]'(by have := minGapAux_le J m; omega) ≤
      J[i + 1]'(by omega) - J[i]'(by omega) := by
  induction m with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [minGapAux]
  | succ m ih =>
    have ih' := ih (by omega)
    intro i hi
    set best := minGapAux J m
    have hbm : best ≤ m := minGapAux_le J m
    have h1 : m + 2 < J.length := by omega
    have h2 : best + 1 < J.length := by omega
    have hstep : minGapAux J (m + 1) =
        if J[m + 2] - J[m + 1] < J[best + 1] - J[best] then m + 1 else best := by
      change (if h1' : m + 2 < J.length then
        if h2' : best + 1 < J.length then
          if J[m + 2] - J[m + 1] < J[best + 1] - J[best] then m + 1 else best
        else best else best) = _
      simp only [h1, h2, ↓reduceDIte]
    split_ifs at hstep with hlt
    · have hgap_eq : J[minGapAux J (m + 1) + 1]'(by have := minGapAux_le J (m + 1); omega) -
          J[minGapAux J (m + 1)]'(by have := minGapAux_le J (m + 1); omega) =
          J[m + 2] - J[m + 1] := by
        simp [hstep]
      rw [hgap_eq]
      rcases Nat.lt_or_eq_of_le hi with him | rfl
      · exact hlt.le.trans (ih' i (Nat.lt_succ_iff.mp him))
      · exact le_rfl
    · have hgap_eq : J[minGapAux J (m + 1) + 1]'(by have := minGapAux_le J (m + 1); omega) -
          J[minGapAux J (m + 1)]'(by have := minGapAux_le J (m + 1); omega) =
          J[best + 1] - J[best] := by
        simp [hstep]
      rw [hgap_eq]
      rcases Nat.lt_or_eq_of_le hi with him | rfl
      · exact ih' i (Nat.lt_succ_iff.mp him)
      · exact not_lt.mp hlt

/-- Smallest `0`-based index `k < J.length - 1` minimizing the gap `J[k + 1] - J[k]`. -/
noncomputable def minGapIdx (J : List ℝ) : ℕ :=
  minGapAux J (J.length - 2)

/-- For `2 ≤ J.length`, `minGapIdx J + 1 < J.length`. -/
theorem minGapIdx_add_one_lt {J : List ℝ} (hJ : 2 ≤ J.length) : minGapIdx J + 1 < J.length := by
  have h := minGapAux_le J (J.length - 2)
  unfold minGapIdx
  omega

/-- Minimal-gap property of `minGapIdx J`. -/
theorem minGapIdx_le {J : List ℝ} (hJ : 2 ≤ J.length) {i : ℕ} (hi : i + 1 < J.length) :
    J[minGapIdx J + 1]'(minGapIdx_add_one_lt hJ) -
      J[minGapIdx J]'(by have := minGapIdx_add_one_lt hJ; omega) ≤
    J[i + 1] - J[i] := by
  exact minGapAux_min J (J.length - 2) (by omega) i (by omega)

/-- Single merge step deleting the two adjacent minimal-gap entries `J[k]` and `J[k + 1]`
where `k = minGapIdx J`. -/
noncomputable def mergeStep (J : List ℝ) : List ℝ :=
  let k := minGapIdx J
  J.take k ++ J.drop (k + 2)

/-- Length of `mergeStep J` when `2 ≤ J.length`. -/
theorem length_mergeStep {J : List ℝ} (hJ : 2 ≤ J.length) :
    (mergeStep J).length = J.length - 2 := by
  have hk := minGapIdx_add_one_lt hJ
  simp only [mergeStep, List.length_append, List.length_take, List.length_drop]
  omega

/-- `mergeStep J` is a sublist of `J`. -/
theorem mergeStep_sublist (J : List ℝ) : List.Sublist (mergeStep J) J := by
  unfold mergeStep
  set k := minGapIdx J
  have htake : List.Sublist (J.take k) (J.take (k + 2)) :=
    List.take_sublist_take_left (l := J) (by omega)
  have h1 : List.Sublist (J.take k ++ J.drop (k + 2)) (J.take (k + 2) ++ J.drop (k + 2)) :=
    htake.append (List.Sublist.refl _)
  simpa [List.take_append_drop] using h1

/-- Membership in `mergeStep J` implies membership in `J`. -/
theorem mem_of_mem_mergeStep {J : List ℝ} {t : ℝ} (ht : t ∈ mergeStep J) : t ∈ J :=
  (mergeStep_sublist J).mem ht

/-- `mergeStep` preserves strict monotonicity (`Pairwise (· < ·)`). -/
theorem pairwise_mergeStep {J : List ℝ} (hJ : J.Pairwise (· < ·)) :
    (mergeStep J).Pairwise (· < ·) :=
  hJ.sublist (mergeStep_sublist J)

/-- Iterated `mergeStep` preserves strict monotonicity. -/
theorem pairwise_iterate_mergeStep (r : ℕ) {J : List ℝ} (hJ : J.Pairwise (· < ·)) :
    (mergeStep^[r] J).Pairwise (· < ·) := by
  induction r generalizing J with
  | zero => simpa using hJ
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih (pairwise_mergeStep hJ)

/-- Length of `mergeStep^[j] J` when `J.length = 2 * r + 1` and `j ≤ r`. -/
theorem length_iterate_mergeStep {r j : ℕ} {J : List ℝ} (hJ : J.length = 2 * r + 1) (hj : j ≤ r) :
    (mergeStep^[j] J).length = 2 * (r - j) + 1 := by
  induction j generalizing J r with
  | zero => simpa using hJ
  | succ j ih =>
    have hr : 1 ≤ r := by omega
    have h2 : 2 ≤ J.length := by omega
    have hm : (mergeStep J).length = 2 * (r - 1) + 1 := by
      rw [length_mergeStep h2, hJ]
      omega
    rw [Function.iterate_succ_apply]
    have := ih hm (by omega)
    rwa [show r - 1 - j = r - (j + 1) by omega] at this

/-- Unique surviving jump `t*(J)` obtained after `(J.length - 1) / 2` merge steps. -/
noncomputable def survivingJump (J : List ℝ) : ℝ :=
  (mergeStep^[((J.length - 1) / 2)] J).headI

/-- For a list `J` of odd length `2 * r + 1`, `mergeStep^[r] J = [survivingJump J]`. -/
theorem iterate_mergeStep_eq_singleton {r : ℕ} {J : List ℝ} (hJ : J.length = 2 * r + 1) :
    mergeStep^[r] J = [survivingJump J] := by
  have hlen : (mergeStep^[r] J).length = 1 := by
    simpa using length_iterate_mergeStep hJ le_rfl
  have hdiv : (J.length - 1) / 2 = r := by rw [hJ]; omega
  rw [survivingJump, hdiv]
  cases h : mergeStep^[r] J with
  | nil => simp [h] at hlen
  | cons a l =>
    simp only [h, List.length_cons] at hlen
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst hl
    simp

/-- `survivingJump J` belongs to `J` whenever `J.length = 2 * r + 1`. -/
theorem survivingJump_mem {r : ℕ} {J : List ℝ} (hJ : J.length = 2 * r + 1) :
    survivingJump J ∈ J := by
  have hsub : List.Sublist (mergeStep^[r] J) J := by
    clear hJ
    induction r generalizing J with
    | zero => simp [List.Sublist.refl]
    | succ r ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (J := mergeStep J)).trans (mergeStep_sublist J)
  have hmem : survivingJump J ∈ mergeStep^[r] J := by
    rw [iterate_mergeStep_eq_singleton hJ]
    simp
  exact hsub.mem hmem

/-- Merge trace `mergeTrace J = [k₁, ..., kᵣ]` recording the minimal-gap index at each of the
`r = (J.length - 1) / 2` merge steps. -/
noncomputable def mergeTrace (J : List ℝ) : List ℕ :=
  (List.range ((J.length - 1) / 2)).map (fun j ↦ minGapIdx (mergeStep^[j] J))

/-- Length of `mergeTrace J` when `J.length = 2 * r + 1`. -/
theorem length_mergeTrace {r : ℕ} {J : List ℝ} (hJ : J.length = 2 * r + 1) :
    (mergeTrace J).length = r := by
  simp [mergeTrace, hJ]

/-- Entries of `mergeTrace J` satisfy `σ[j] < 2 * (r - j)`. -/
theorem getElem_mergeTrace_lt {r : ℕ} {J : List ℝ} (hJ : J.length = 2 * r + 1)
    {j : ℕ} (hj : j < (mergeTrace J).length) :
    (mergeTrace J)[j] < 2 * (r - j) := by
  have hjr : j < r := by simpa [length_mergeTrace hJ] using hj
  have hdiv : (J.length - 1) / 2 = r := by rw [hJ]; omega
  simp only [mergeTrace, hdiv, List.getElem_map, List.getElem_range]
  have hlen := length_iterate_mergeStep hJ hjr.le
  have h2 : 2 ≤ (mergeStep^[j] J).length := by omega
  have hlt := minGapIdx_add_one_lt h2
  omega

/-- Valid merge traces of length `r`: lists `σ : List ℕ` of length `r` with `σ[j] < 2 * (r - j)`. -/
def validTracesOfRank : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | r + 1 =>
    (Finset.range (2 * (r + 1))).biUnion fun k ↦
      (validTracesOfRank r).image (fun σ ↦ k :: σ)

/-- Membership characterization for `validTracesOfRank`. -/
theorem mem_validTracesOfRank {r : ℕ} {σ : List ℕ} :
    σ ∈ validTracesOfRank r ↔
      σ.length = r ∧ ∀ (j : ℕ) (hj : j < σ.length), σ[j] < 2 * (r - j) := by
  induction r generalizing σ with
  | zero =>
    simp only [validTracesOfRank, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun j hj ↦ absurd hj (by simp)⟩
    · rintro ⟨h, _⟩; exact h
  | succ r ih =>
    simp only [validTracesOfRank, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, τ, hτ, rfl⟩
      rw [ih] at hτ
      refine ⟨by simp [hτ.1], fun j hj ↦ ?_⟩
      cases j with
      | zero => simpa using hk
      | succ j =>
        have hj' : j < τ.length := by simpa using hj
        simpa [show r + 1 - (j + 1) = r - j by omega] using hτ.2 j hj'
    · rintro ⟨hlen, hbd⟩
      cases σ with
      | nil => simp at hlen
      | cons k τ =>
        have hk0 : k < 2 * (r + 1) := by
          have := hbd 0 (by simp)
          simpa using this
        refine ⟨k, hk0, τ, ?_, rfl⟩
        rw [ih]
        refine ⟨by simpa using hlen, fun j hj ↦ ?_⟩
        have := hbd (j + 1) (by simpa using Nat.succ_lt_succ hj)
        simpa [show r + 1 - (j + 1) = r - j by omega] using this

/-- Finite set `𝒯_{N₀}` of all merge traces of odd length `2 * r + 1 ≤ N₀`. -/
def validMergeTraces (N₀ : ℕ) : Finset (List ℕ) :=
  (Finset.range ((N₀ + 1) / 2)).biUnion validTracesOfRank

/-- If `1 ≤ N₀`, then `validMergeTraces N₀` is nonempty (containing `[]`). -/
theorem validMergeTraces_nonempty {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    (validMergeTraces N₀).Nonempty := by
  refine ⟨[], Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩⟩
  simp [validTracesOfRank]

/-- Every list `J` of odd length `2 * r + 1 ≤ N₀` has `mergeTrace J ∈ validMergeTraces N₀`. -/
theorem mergeTrace_mem_validMergeTraces {N₀ r : ℕ} {J : List ℝ} (hJ : J.length = 2 * r + 1)
    (hN₀ : J.length ≤ N₀) : mergeTrace J ∈ validMergeTraces N₀ := by
  refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
  rw [mem_validTracesOfRank]
  exact ⟨length_mergeTrace hJ, fun j hj ↦ getElem_mergeTrace_lt hJ hj⟩

/-- `mergeTrace` decomposition on `mergeStep J` when `J.length = 2 * (r + 1) + 1`. -/
theorem mergeTrace_eq_cons {r : ℕ} {J : List ℝ} (hJ : J.length = 2 * (r + 1) + 1) :
    mergeTrace J = minGapIdx J :: mergeTrace (mergeStep J) := by
  have hm : (mergeStep J).length = 2 * r + 1 := by
    rw [length_mergeStep (by omega), hJ]; omega
  have hdiv1 : (J.length - 1) / 2 = r + 1 := by rw [hJ]; omega
  have hdiv2 : ((mergeStep J).length - 1) / 2 = r := by rw [hm]; omega
  simp only [mergeTrace, hdiv1, hdiv2, List.range_succ_eq_map, List.map_cons,
    Function.iterate_zero, id_eq, List.map_map]
  rfl

end MergeOperations

/-! ### Pointwise Difference Identity and Single-Jump $L^1$ Norm -/

section MergeIdentity

private theorem setIntegral_indicator_Ioc_sub {a₀ b₀ c d : ℝ} (hac : a₀ ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b₀) :
    ∫ t in Set.Icc a₀ b₀, Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℝ)) t = d - c := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  have hinter : Set.Icc a₀ b₀ ∩ Set.Ioc c d = Set.Ioc c d :=
    Set.inter_eq_right.mpr fun t ⟨ht1, ht2⟩ ↦ ⟨hac.trans ht1.le, ht2.trans hdb⟩
  rw [hinter, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hcd]

/-- Pointwise absolute difference for two singleton alternating step functions. -/
theorem abs_altStep_singleton_sub (t₁ t₂ t : ℝ) :
    |altStep [t₁] t - altStep [t₂] t| =
      Set.indicator (Set.Ioc (min t₁ t₂) (max t₁ t₂)) (fun _ ↦ (1 : ℝ)) t := by
  rw [altStep_singleton, altStep_singleton, Set.indicator_apply]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [min_eq_left h12, max_eq_right h12]
    by_cases ht1 : t₁ < t <;> by_cases ht2 : t₂ < t
    · have hnot : t ∉ Set.Ioc t₁ t₂ := fun h ↦ not_lt.mpr h.2 ht2
      simp [ht1, ht2, hnot]
    · have hmem : t ∈ Set.Ioc t₁ t₂ := ⟨ht1, not_lt.mp ht2⟩
      simp [ht1, ht2, hmem]
    · exact absurd (h12.trans_lt ht2) ht1
    · have hnot : t ∉ Set.Ioc t₁ t₂ := fun h ↦ ht1 h.1
      simp [ht1, ht2, hnot]
  · rw [min_eq_right h21, max_eq_left h21]
    by_cases ht1 : t₁ < t <;> by_cases ht2 : t₂ < t
    · have hnot : t ∉ Set.Ioc t₂ t₁ := fun h ↦ not_lt.mpr h.2 ht1
      simp [ht1, ht2, hnot]
    · exact absurd (h21.trans_lt ht1) ht2
    · have hmem : t ∈ Set.Ioc t₂ t₁ := ⟨ht2, not_lt.mp ht1⟩
      simp [ht1, ht2, hmem]
    · have hnot : t ∉ Set.Ioc t₂ t₁ := fun h ↦ ht2 h.1
      simp [ht1, ht2, hnot]

/-- Single-jump $L^1$ norm: $L^1$ distance on `Icc a₀ b₀` between two singleton alternating step
functions with jumps in `Icc a₀ b₀` equals `|t₁ - t₂|`. -/
theorem altStep_singleton_l1_eq {a₀ b₀ t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a₀ b₀)
    (ht₂ : t₂ ∈ Set.Icc a₀ b₀) :
    ∫ t in Set.Icc a₀ b₀, |altStep [t₁] t - altStep [t₂] t| = |t₁ - t₂| := by
  simp_rw [abs_altStep_singleton_sub]
  rw [setIntegral_indicator_Ioc_sub (le_min ht₁.1 ht₂.1) min_le_max (max_le ht₁.2 ht₂.2),
    max_sub_min_eq_abs, abs_sub_comm]

/-- Pointwise cancellation identity for a single merge step:
`altStep (mergeStep J) t - altStep J t = (-1) ^ (k + 1) * 1_{(J[k], J[k+1]]}(t)`. -/
theorem altStep_mergeStep_sub {J : List ℝ} (hJ : J.Pairwise (· < ·)) (hlen : 2 ≤ J.length)
    (t : ℝ) :
    altStep (mergeStep J) t - altStep J t =
      (-1 : ℝ) ^ (minGapIdx J + 1) *
        Set.indicator (Set.Ioc (J[minGapIdx J]'(by have := minGapIdx_add_one_lt hlen; omega))
          (J[minGapIdx J + 1]'(minGapIdx_add_one_lt hlen))) (fun _ ↦ (1 : ℝ)) t := by
  set k := minGapIdx J
  have hk_def : minGapIdx J = k := rfl
  have hk1 : k + 1 < J.length := minGapIdx_add_one_lt hlen
  have hk0 : k < J.length := by omega
  have hJk_lt : J[k] < J[k + 1] := List.pairwise_iff_getElem.mp hJ k (k + 1) hk0 hk1 (by omega)
  have hcount_split : ∀ t' : ℝ,
      J.countP (· < t') =
        (mergeStep J).countP (· < t') +
          ((if J[k] < t' then 1 else 0) + (if J[k + 1] < t' then 1 else 0)) := by
    intro t'
    have hsplit : J = J.take k ++ [J[k], J[k + 1]] ++ J.drop (k + 2) := by
      have h1 : J.take k ++ [J[k]] = J.take (k + 1) := by
        simp
      have h2 : J.take (k + 1) ++ [J[k + 1]] = J.take (k + 2) := by
        simp
      calc
        J = J.take (k + 2) ++ J.drop (k + 2) := (List.take_append_drop (k + 2) J).symm
        _ = (J.take (k + 1) ++ [J[k + 1]]) ++ J.drop (k + 2) := by rw [h2]
        _ = ((J.take k ++ [J[k]]) ++ [J[k + 1]]) ++ J.drop (k + 2) := by rw [← h1]
        _ = J.take k ++ [J[k], J[k + 1]] ++ J.drop (k + 2) := by simp [List.append_assoc]
    have hm_eq : mergeStep J = J.take k ++ J.drop (k + 2) := rfl
    conv_lhs => rw [hsplit]
    rw [hm_eq]
    simp only [List.countP_append, List.countP_cons, List.countP_nil, decide_eq_true_eq]
    omega
  by_cases ht1 : t ≤ J[k]
  · have ht2 : ¬ J[k + 1] < t := not_lt.mpr (ht1.trans hJk_lt.le)
    have ht1' : ¬ J[k] < t := not_lt.mpr ht1
    have hc : J.countP (· < t) = (mergeStep J).countP (· < t) := by
      have := hcount_split t
      simp only [ht1', ht2, ↓reduceIte, add_zero] at this
      exact this
    have hnot : t ∉ Set.Ioc J[k] J[k + 1] := by simp [Set.mem_Ioc, ht1]
    simp only [hk_def]
    simp [altStep, hc, hnot]
  · rw [not_le] at ht1
    by_cases ht2 : t ≤ J[k + 1]
    · have hmem : t ∈ Set.Ioc J[k] J[k + 1] := ⟨ht1, ht2⟩
      have hcntJ := countP_lt_on_Ioc hJ hk1 ht1 ht2
      have hcnt_split := hcount_split t
      have hnt2 : ¬ J[k + 1] < t := not_lt.mpr ht2
      simp only [ht1, hnt2, ↓reduceIte, add_zero] at hcnt_split
      have hcntJ' : (mergeStep J).countP (· < t) = k := by omega
      simp only [hk_def, altStep, hcntJ, hcntJ', Set.indicator_of_mem hmem, mul_one]
      have hpar : k % 2 = 0 ∧ (k + 1) % 2 = 1 ∨ k % 2 = 1 ∧ (k + 1) % 2 = 0 := by omega
      rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp only [h0, h1, ↓reduceIte, one_ne_zero]
        have hodd : Odd (k + 1) := Nat.odd_iff.mpr h1
        rw [hodd.neg_one_pow]
        norm_num
      · simp only [h0, h1, ↓reduceIte, one_ne_zero]
        have hev : Even (k + 1) := Nat.even_iff.mpr h1
        rw [hev.neg_one_pow]
        norm_num
    · rw [not_le] at ht2
      have hnt2 : J[k + 1] < t := ht2
      have hc := hcount_split t
      simp only [ht1, hnt2, ↓reduceIte] at hc
      have hpar : (mergeStep J).countP (· < t) % 2 = J.countP (· < t) % 2 := by omega
      have hnot : t ∉ Set.Ioc J[k] J[k + 1] := by simp [Set.mem_Ioc, ht2]
      simp only [hk_def]
      simp [altStep, hpar, hnot]

/-- Single merge step $L^1$ norm: $L^1$ norm of a single merge step difference equals
`J[k + 1] - J[k]`. -/
theorem altStep_mergeStep_l1_eq {a₀ b₀ : ℝ} {J : List ℝ} (hJ : J.Pairwise (· < ·))
    (hlen : 2 ≤ J.length) (hsub : ∀ x ∈ J, x ∈ Set.Icc a₀ b₀) :
    ∫ t in Set.Icc a₀ b₀, |altStep (mergeStep J) t - altStep J t| =
      J[minGapIdx J + 1]'(minGapIdx_add_one_lt hlen) -
        J[minGapIdx J]'(by have := minGapIdx_add_one_lt hlen; omega) := by
  set k := minGapIdx J
  have hk1 : k + 1 < J.length := minGapIdx_add_one_lt hlen
  have hk0 : k < J.length := by omega
  have hJk_lt : J[k] ≤ J[k + 1] :=
    (List.pairwise_iff_getElem.mp hJ k (k + 1) hk0 hk1 (by omega)).le
  have hk0_mem := hsub J[k] (List.getElem_mem hk0)
  have hk1_mem := hsub J[k + 1] (List.getElem_mem hk1)
  have hpt : ∀ t : ℝ, |altStep (mergeStep J) t - altStep J t| =
      Set.indicator (Set.Ioc J[k] J[k + 1]) (fun _ ↦ (1 : ℝ)) t := by
    intro t
    rw [altStep_mergeStep_sub hJ hlen t, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Set.indicator_apply]
    split_ifs <;> norm_num
  simp_rw [hpt]
  exact setIntegral_indicator_Ioc_sub hk0_mem.1 hJk_lt hk1_mem.2

end MergeIdentity

/-! ### Close-$L^1$ Rigid Localization and Merge-Step Stability -/

section MergeStability

/-- `|altStep J₁ t - altStep J₂ t|` is integrable on any finite-measure set `s : Set ℝ`. -/
theorem integrableOn_abs_altStep_sub (J₁ J₂ : List ℝ) {s : Set ℝ} (hs : volume s < ⊤) :
    IntegrableOn (fun t ↦ |altStep J₁ t - altStep J₂ t|) s volume := by
  refine (integrableOn_const (C := (1 : ℝ)) hs.ne).mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · exact ((measurable_altStep J₁).sub (measurable_altStep J₂)).norm.aestronglyMeasurable
  · simpa [Real.norm_eq_abs, abs_abs] using abs_altStep_sub_le_one J₁ J₂ t

private theorem indicator_Ioc_eq_altStep_sub {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    Set.indicator (Set.Ioc a b) (fun _ ↦ (1 : ℝ)) t = altStep [a] t - altStep [b] t := by
  simp only [Set.indicator_apply, Set.mem_Ioc, altStep_singleton]
  by_cases ha : a < t <;> by_cases hb : b < t
  · have : ¬ t ≤ b := not_le.mpr hb
    simp [ha, hb, this]
  · have ht : t ≤ b := not_lt.mp hb
    simp [ha, hb, ht]
  · exact absurd (hab.trans_lt (not_le.mp (fun h ↦ ha (hb.trans_le' h)))) (lt_irrefl _)
  · simp [ha, hb]

private theorem strictMono_fin_eq_id {N : ℕ} {φ : Fin N → Fin N} (hφ : StrictMono φ)
    (i : Fin N) : φ i = i := by
  have h1 : i ≤ φ i := hφ.id_le i
  have h2 : ∀ k : ℕ, (hk : i.1 + k < N) → (φ i).1 + k ≤ (φ ⟨i.1 + k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : i.1 + k < N := by omega
      have hlt : φ ⟨i.1 + k, hk'⟩ < φ ⟨i.1 + (k + 1), hk⟩ :=
        hφ (Fin.mk_lt_mk.mpr (by omega))
      have := ih hk'
      have hlt' : (φ ⟨i.1 + k, hk'⟩).1 < (φ ⟨i.1 + (k + 1), hk⟩).1 := hlt
      omega
  have htop := h2 (N - 1 - i.1) (by omega)
  have hltN : (φ ⟨i.1 + (N - 1 - i.1), by omega⟩).1 < N := (φ _).isLt
  have hle : (φ i).1 ≤ i.1 := by omega
  exact Fin.ext (le_antisymm hle h1)

/-- Close-$L^1$ rigid localization of jumps: if `J` and `Jtilde` are strictly increasing lists of
the same odd length `2 * r + 1` with `Jtilde` in `(tMinus, tPlus) ⊆ [a₀, b₀]`,
`a₀ ≤ tMinus - ρ / 2`, `tPlus + ρ / 2 ≤ b₀`, and `d₀ < mTilde / 2` where `mTilde ≤ ρ / 2` and
`mTilde ≤ Jtilde[i+1] - Jtilde[i]`, then `|J[i] - Jtilde[i]| ≤ d₀` for every index `i`. -/
theorem abs_getElem_sub_le_of_altStep_l1_lt {tMinus tPlus ρ a₀ b₀ : ℝ}
    (ha₀ : a₀ ≤ tMinus - ρ / 2) (hb₀ : tPlus + ρ / 2 ≤ b₀)
    {r : ℕ} {J Jtilde : List ℝ} (hJ : J.Pairwise (· < ·)) (hJt : Jtilde.Pairwise (· < ·))
    (hJlen : J.length = 2 * r + 1) (hJtlen : Jtilde.length = 2 * r + 1)
    (hJtmem : ∀ x ∈ Jtilde, x ∈ Set.Ioo tMinus tPlus)
    {mTilde : ℝ} (hm_le_rho : mTilde ≤ ρ / 2)
    (hm_le_gap : ∀ (i : ℕ) (hi : i + 1 < Jtilde.length), mTilde ≤ Jtilde[i + 1] - Jtilde[i])
    (hd : ∫ t in Set.Icc a₀ b₀, |altStep J t - altStep Jtilde t| < mTilde / 2) :
    ∀ (i : ℕ) (hi : i < 2 * r + 1),
      |J[i]'(by omega) - Jtilde[i]'(by omega)| ≤
        ∫ t in Set.Icc a₀ b₀, |altStep J t - altStep Jtilde t| := by
  set I₀ := Set.Icc a₀ b₀
  set d₀ := ∫ t in I₀, |altStep J t - altStep Jtilde t|
  have hd₀_nonneg : 0 ≤ d₀ :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  have hm_pos : 0 < mTilde := by linarith
  have hint_I₀ : IntegrableOn (fun t ↦ |altStep J t - altStep Jtilde t|) I₀ volume :=
    integrableOn_abs_altStep_sub J Jtilde measure_Icc_lt_top
  have hstep_eta : ∀ η : ℝ, d₀ < η → η < mTilde / 2 →
      ∀ (i : ℕ) (hi : i < 2 * r + 1),
        |J[i]'(by omega) - Jtilde[i]'(by omega)| < η := by
    intro η hdη hηm
    have hη_pos : 0 < η := hd₀_nonneg.trans_lt hdη
    have hex_witness : ∀ i : Fin (2 * r + 1),
        (∃ xM ∈ Set.Ioo (Jtilde[i.1]'(by omega) - η) (Jtilde[i.1]'(by omega)),
          altStep J xM = if i.1 % 2 = 0 then 0 else 1) ∧
        (∃ xP ∈ Set.Ioo (Jtilde[i.1]'(by omega)) (Jtilde[i.1]'(by omega) + η),
          altStep J xP = if (i.1 + 1) % 2 = 0 then 0 else 1) := by
      intro i
      have hi_mem := hJtmem (Jtilde[i.1]'(by omega)) (List.getElem_mem (by omega))
      have hleft_gap : η < Jtilde[i.1]'(by omega) -
          (if h0 : i.1 = 0 then a₀ else Jtilde[i.1 - 1]'(by omega)) := by
        split_ifs with h0
        · have : tMinus < Jtilde[i.1]'(by omega) := hi_mem.1
          linarith
        · have hgap := hm_le_gap (i.1 - 1) (by omega)
          simp only [show i.1 - 1 + 1 = i.1 by omega] at hgap
          linarith
      have hright_gap : η <
          (if hlast : i.1 + 1 = 2 * r + 1 then b₀ else Jtilde[i.1 + 1]'(by omega)) -
            Jtilde[i.1]'(by omega) := by
        split_ifs with hlast
        · have : Jtilde[i.1]'(by omega) < tPlus := hi_mem.2
          linarith
        · have hgap := hm_le_gap i.1 (by omega)
          linarith
      have hA_minus_sub : Set.Ioo (Jtilde[i.1]'(by omega) - η) (Jtilde[i.1]'(by omega)) ⊆ I₀ := by
        intro x hx
        have h1 : a₀ ≤ Jtilde[i.1]'(by omega) - η := by
          split_ifs at hleft_gap with h0
          · linarith
          · have h0_mem := hJtmem (Jtilde[0]'(by omega)) (List.getElem_mem (by omega))
            have h0_le : Jtilde[0]'(by omega) ≤ Jtilde[i.1 - 1]'(by omega) := by
              rcases Nat.eq_zero_or_pos (i.1 - 1) with h' | h'
              · simp [h']
              · exact (List.pairwise_iff_getElem.mp hJt 0 (i.1 - 1) (by omega) (by omega) h').le
            linarith [h0_mem.1]
        have h2 : Jtilde[i.1]'(by omega) ≤ b₀ := by linarith [hi_mem.2]
        exact ⟨h1.trans hx.1.le, hx.2.le.trans h2⟩
      have hA_plus_sub : Set.Ioo (Jtilde[i.1]'(by omega)) (Jtilde[i.1]'(by omega) + η) ⊆ I₀ := by
        intro x hx
        have h1 : a₀ ≤ Jtilde[i.1]'(by omega) := by linarith [hi_mem.1]
        have h2 : Jtilde[i.1]'(by omega) + η ≤ b₀ := by
          split_ifs at hright_gap with hlast
          · linarith
          · have hlast_mem := hJtmem (Jtilde[2 * r]'(by omega)) (List.getElem_mem (by omega))
            have hle_last : Jtilde[i.1 + 1]'(by omega) ≤ Jtilde[2 * r]'(by omega) := by
              rcases Nat.lt_or_eq_of_le (by omega : i.1 + 1 ≤ 2 * r) with hlt | heq
              · exact (List.pairwise_iff_getElem.mp hJt (i.1 + 1) (2 * r)
                  (by omega) (by omega) hlt).le
              · simp [heq]
            linarith [hlast_mem.2]
        exact ⟨h1.trans hx.1.le, hx.2.le.trans h2⟩
      have halt_minus : ∀ x ∈ Set.Ioo (Jtilde[i.1]'(by omega) - η) (Jtilde[i.1]'(by omega)),
          altStep Jtilde x = if i.1 % 2 = 0 then 0 else 1 := by
        intro x hx
        have hcnt : Jtilde.countP (· < x) = i.1 := by
          refine countP_lt_eq_of_pairwise i.1 (by omega) ?_ ?_
          · intro j hj
            have hj_le : Jtilde[j]'(by omega) ≤ Jtilde[i.1 - 1]'(by omega) := by
              rcases Nat.lt_or_eq_of_le (by omega : j ≤ i.1 - 1) with hlt | heq
              · exact (List.pairwise_iff_getElem.mp hJt j (i.1 - 1)
                  (by omega) (by omega) hlt).le
              · simp [heq]
            have hne0 : i.1 ≠ 0 := by omega
            simp only [hne0, ↓reduceDIte] at hleft_gap
            linarith [hx.1]
          · intro j hj hj'
            rcases Nat.eq_or_lt_of_le hj with rfl | hlt
            · exact hx.2.le
            · exact hx.2.le.trans
                (List.pairwise_iff_getElem.mp hJt i.1 j (by omega) hj' hlt).le
        simp [altStep, hcnt]
      have halt_plus : ∀ x ∈ Set.Ioo (Jtilde[i.1]'(by omega)) (Jtilde[i.1]'(by omega) + η),
          altStep Jtilde x = if (i.1 + 1) % 2 = 0 then 0 else 1 := by
        intro x hx
        have hcnt : Jtilde.countP (· < x) = i.1 + 1 := by
          refine countP_lt_eq_of_pairwise (i.1 + 1) (by omega) ?_ ?_
          · intro j hj
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · exact (List.pairwise_iff_getElem.mp hJt j i.1
                (by omega) (by omega) hlt).trans hx.1
            · exact hx.1
          · intro j hj hj'
            have hnelast : i.1 + 1 ≠ 2 * r + 1 := by omega
            simp only [hnelast, ↓reduceDIte] at hright_gap
            have hle : Jtilde[i.1 + 1]'(by omega) ≤ Jtilde[j]'(by omega) := by
              rcases Nat.eq_or_lt_of_le hj with rfl | hlt
              · exact le_rfl
              · exact (List.pairwise_iff_getElem.mp hJt (i.1 + 1) j (by omega) hj' hlt).le
            linarith [hx.2]
        simp [altStep, hcnt]
      constructor
      · by_contra hno
        push Not at hno
        have heq1 : ∀ x ∈ Set.Ioo (Jtilde[i.1]'(by omega) - η) (Jtilde[i.1]'(by omega)),
            |altStep J x - altStep Jtilde x| = 1 := by
          intro x hx
          have hne := hno x hx
          rw [halt_minus x hx]
          rcases altStep_eq_zero_or_one J x with h0 | h1
          · rw [h0] at hne ⊢
            split_ifs at hne ⊢
            · exact absurd rfl hne
            · norm_num
          · rw [h1] at hne ⊢
            split_ifs at hne ⊢
            · norm_num
            · exact absurd rfl hne
        have hvol_eq : ∫ x in Set.Ioo (Jtilde[i.1]'(by omega) - η) (Jtilde[i.1]'(by omega)),
            |altStep J x - altStep Jtilde x| = η := by
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq1,
            MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Ioo_of_le (by linarith)]
          ring
        have hle_d₀ : ∫ x in Set.Ioo (Jtilde[i.1]'(by omega) - η) (Jtilde[i.1]'(by omega)),
            |altStep J x - altStep Jtilde x| ≤ d₀ :=
          MeasureTheory.setIntegral_mono_set hint_I₀
            (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall fun _ hx ↦ hA_minus_sub hx)
        linarith
      · by_contra hno
        push Not at hno
        have heq1 : ∀ x ∈ Set.Ioo (Jtilde[i.1]'(by omega)) (Jtilde[i.1]'(by omega) + η),
            |altStep J x - altStep Jtilde x| = 1 := by
          intro x hx
          have hne := hno x hx
          rw [halt_plus x hx]
          rcases altStep_eq_zero_or_one J x with h0 | h1
          · rw [h0] at hne ⊢
            split_ifs at hne ⊢
            · exact absurd rfl hne
            · norm_num
          · rw [h1] at hne ⊢
            split_ifs at hne ⊢
            · norm_num
            · exact absurd rfl hne
        have hvol_eq : ∫ x in Set.Ioo (Jtilde[i.1]'(by omega)) (Jtilde[i.1]'(by omega) + η),
            |altStep J x - altStep Jtilde x| = η := by
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq1,
            MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Ioo_of_le (by linarith)]
          ring
        have hle_d₀ : ∫ x in Set.Ioo (Jtilde[i.1]'(by omega)) (Jtilde[i.1]'(by omega) + η),
            |altStep J x - altStep Jtilde x| ≤ d₀ :=
          MeasureTheory.setIntegral_mono_set hint_I₀
            (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall fun _ hx ↦ hA_plus_sub hx)
        linarith
    choose xMinus hxMinus using fun i ↦ (hex_witness i).1
    choose xPlus hxPlus using fun i ↦ (hex_witness i).2
    have hex_jump : ∀ i : Fin (2 * r + 1),
        ∃ k : Fin (2 * r + 1), (xMinus i) ≤ J[k.1]'(by omega) ∧ J[k.1]'(by omega) < xPlus i := by
      intro i
      have hxm := (hxMinus i).1
      have hxp := (hxPlus i).1
      have hxm_eq := (hxMinus i).2
      have hxp_eq := (hxPlus i).2
      have hne_step : altStep J (xMinus i) ≠ altStep J (xPlus i) := by
        rw [hxm_eq, hxp_eq]
        split_ifs <;> first | omega | norm_num
      have hne_cnt : J.countP (· < xMinus i) ≠ J.countP (· < xPlus i) := by
        intro heq
        apply hne_step
        simp [altStep, heq]
      by_contra hno
      push Not at hno
      apply hne_cnt
      refine List.countP_congr fun t ht ↦ ?_
      rw [List.mem_iff_getElem] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      have hj' : j < 2 * r + 1 := by omega
      have hlt_x : xMinus i < xPlus i := hxm.2.trans hxp.1
      constructor
      · intro ht1; exact decide_eq_true ((of_decide_eq_true ht1).trans hlt_x)
      · intro ht2
        have h1 : J[j] < xPlus i := of_decide_eq_true ht2
        by_contra hnot
        have hle : xMinus i ≤ J[j] := not_lt.mp (by simpa using hnot)
        exact not_lt_of_ge (hno ⟨j, hj'⟩ hle) h1
    choose φ hφ using hex_jump
    have hφ_strict : StrictMono φ := by
      intro i j hij
      have hgap : mTilde ≤ Jtilde[i.1 + 1]'(by omega) - Jtilde[i.1]'(by omega) :=
        hm_le_gap i.1 (by omega)
      have hle_j : Jtilde[i.1 + 1]'(by omega) ≤ Jtilde[j.1]'(by omega) := by
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with heq | hlt
        · have heq' : (⟨i.1 + 1, by omega⟩ : Fin (2 * r + 1)) = ⟨j.1, by omega⟩ := Fin.ext heq
          exact le_of_eq (congrArg (fun idx : Fin (2 * r + 1) ↦ Jtilde[idx.1]'(by omega)) heq')
        · exact (List.pairwise_iff_getElem.mp hJt (i.1 + 1) j.1
            (by omega) (by omega) hlt).le
      have hxp := (hxPlus i).1
      have hxm := (hxMinus j).1
      have hJ_lt : J[(φ i).1]'(by omega) < J[(φ j).1]'(by omega) := by
        have h1 : J[(φ i).1]'(by omega) < xPlus i := (hφ i).2
        have h2 : xMinus j ≤ J[(φ j).1]'(by omega) := (hφ j).1
        linarith [hxp.2, hxm.1]
      by_contra hnot
      rw [not_lt] at hnot
      rcases eq_or_lt_of_le hnot with heq | hlt
      · have heq' : J[(φ j).1]'(by omega) = J[(φ i).1]'(by omega) := by
          congr 1; exact congrArg Fin.val heq
        linarith
      · have := List.pairwise_iff_getElem.mp hJ (φ j).1 (φ i).1 (by omega) (by omega) hlt
        linarith
    intro i hi
    have hφ_id := strictMono_fin_eq_id hφ_strict ⟨i, hi⟩
    have hmem := hφ ⟨i, hi⟩
    rw [hφ_id] at hmem
    have hxm := (hxMinus ⟨i, hi⟩).1
    have hxp := (hxPlus ⟨i, hi⟩).1
    rw [abs_lt]
    constructor <;> linarith [hmem.1, hmem.2, hxm.1, hxp.2]
  intro i hi
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : min (d₀ + ε / 2) (d₀ + (mTilde / 2 - d₀) / 2) < mTilde / 2 :=
    (min_le_right _ _).trans_lt (by linarith)
  have hgt : d₀ < min (d₀ + ε / 2) (d₀ + (mTilde / 2 - d₀) / 2) :=
    lt_min (by linarith) (by linarith)
  have hres := hstep_eta _ hgt hlt i hi
  exact hres.trans_le ((min_le_left _ _).trans (by linarith))

/-- Single merge step $L^1$-stability bound with factor `8 / c`. -/
theorem altStep_mergeStep_l1_le {c R tMinus tPlus : ℝ} (hc0 : 0 < c) (hc_half : c ≤ 1 / 2)
    (hR : 0 < R) (ht_lt : tPlus - tMinus < R)
    {r : ℕ} (hr : 1 ≤ r) {J Jtilde : List ℝ}
    (hJ : J.Pairwise (· < ·)) (hJt : Jtilde.Pairwise (· < ·))
    (hJlen : J.length = 2 * r + 1) (hJtlen : Jtilde.length = 2 * r + 1)
    (hJmem : ∀ x ∈ J, x ∈ Set.Ioo tMinus tPlus)
    (hJtmem : ∀ x ∈ Jtilde, x ∈ Set.Ioo tMinus tPlus)
    (hk_eq : minGapIdx J = minGapIdx Jtilde) :
    ∫ t in Set.Icc (tMinus - (c * R / 2) / 2) (tPlus + (c * R / 2) / 2),
        |altStep (mergeStep J) t - altStep (mergeStep Jtilde) t| ≤
      (8 / c) *
        ∫ t in Set.Icc (tMinus - (c * R / 2) / 2) (tPlus + (c * R / 2) / 2),
          |altStep J t - altStep Jtilde t| := by
  set ρ := c * R / 2
  set a₀ := tMinus - ρ / 2
  set b₀ := tPlus + ρ / 2
  set I₀ := Set.Icc a₀ b₀
  set J' := mergeStep J
  set Jtilde' := mergeStep Jtilde
  set d₀ := ∫ t in I₀, |altStep J t - altStep Jtilde t|
  set d₁ := ∫ t in I₀, |altStep J' t - altStep Jtilde' t|
  have hρ : 0 < ρ := by positivity
  have hc8 : 5 ≤ 8 / c := (le_div_iff₀ hc0).mpr (by linarith)
  have ht_le : tMinus ≤ tPlus := by
    have hmem0 := hJmem (J[0]'(by omega)) (List.getElem_mem (by omega))
    exact (hmem0.1.trans hmem0.2).le
  have hsub_J : ∀ x ∈ J, x ∈ I₀ := fun x hx ↦ by
    dsimp [I₀, a₀, b₀]
    exact ⟨by linarith [(hJmem x hx).1], by linarith [(hJmem x hx).2]⟩
  have hsub_Jt : ∀ x ∈ Jtilde, x ∈ I₀ := fun x hx ↦ by
    dsimp [I₀, a₀, b₀]
    exact ⟨by linarith [(hJtmem x hx).1], by linarith [(hJtmem x hx).2]⟩
  have hlenJ2 : 2 ≤ J.length := by omega
  have hlenJt2 : 2 ≤ Jtilde.length := by omega
  by_cases hcase1 : ρ / 4 ≤ d₀
  · have hJ'_len : J'.length = 2 * (r - 1) + 1 := by
      rw [length_mergeStep hlenJ2, hJlen]; omega
    have hJt'_len : Jtilde'.length = 2 * (r - 1) + 1 := by
      rw [length_mergeStep hlenJt2, hJtlen]; omega
    have hJ'_mem : ∀ x ∈ J', x ∈ Set.Ioo tMinus tPlus :=
      fun x hx ↦ hJmem x (mem_of_mem_mergeStep hx)
    have hJt'_mem : ∀ x ∈ Jtilde', x ∈ Set.Ioo tMinus tPlus :=
      fun x hx ↦ hJtmem x (mem_of_mem_mergeStep hx)
    have hpt : ∀ t : ℝ, |altStep J' t - altStep Jtilde' t| ≤
        Set.indicator (Set.Ioc tMinus tPlus) (fun _ ↦ (1 : ℝ)) t := by
      intro t
      by_cases ht1 : t ≤ tMinus
      · have h0 : altStep J' t = 0 := altStep_eq_zero_of_forall_le fun x hx ↦
          ht1.trans (hJ'_mem x hx).1.le
        have h0' : altStep Jtilde' t = 0 := altStep_eq_zero_of_forall_le fun x hx ↦
          ht1.trans (hJt'_mem x hx).1.le
        rw [h0, h0', sub_self, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
      · rw [not_le] at ht1
        by_cases ht2 : t ≤ tPlus
        · rw [Set.indicator_of_mem (⟨ht1, ht2⟩ : t ∈ Set.Ioc tMinus tPlus)]
          exact abs_altStep_sub_le_one J' Jtilde' t
        · rw [not_le] at ht2
          have h1 : altStep J' t = 1 :=
            altStep_eq_one_of_forall_lt (by rw [hJ'_len]; omega) fun x hx ↦
              (hJ'_mem x hx).2.trans ht2
          have h1' : altStep Jtilde' t = 1 :=
            altStep_eq_one_of_forall_lt (by rw [hJt'_len]; omega) fun x hx ↦
              (hJt'_mem x hx).2.trans ht2
          rw [h1, h1', sub_self, abs_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
    have hint1 : IntegrableOn (fun t ↦ |altStep J' t - altStep Jtilde' t|) I₀ volume :=
      integrableOn_abs_altStep_sub J' Jtilde' measure_Icc_lt_top
    have hint2 : IntegrableOn (Set.indicator (Set.Ioc tMinus tPlus) (fun _ ↦ (1 : ℝ)))
        I₀ volume := by
      refine IntegrableOn.indicator (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Ioc
    calc
      d₁ ≤ ∫ t in I₀, Set.indicator (Set.Ioc tMinus tPlus) (fun _ ↦ (1 : ℝ)) t :=
        MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Icc fun t _ ↦ hpt t
      _ = tPlus - tMinus := by
        refine setIntegral_indicator_Ioc_sub ?_ ht_le ?_
        · dsimp [a₀]; linarith
        · dsimp [b₀]; linarith
      _ ≤ R := ht_lt.le
      _ = (8 / c) * (ρ / 4) := by dsimp [ρ]; field_simp [hc0.ne']; norm_num
      _ ≤ (8 / c) * d₀ := mul_le_mul_of_nonneg_left hcase1 (by positivity)
  · rw [not_le] at hcase1
    set k := minGapIdx J
    have hk1 : k + 1 < J.length := minGapIdx_add_one_lt hlenJ2
    have hkt1 : minGapIdx Jtilde + 1 < Jtilde.length := minGapIdx_add_one_lt hlenJt2
    have hk_lt : k + 1 < 2 * r + 1 := by omega
    set Δ := J[k + 1] - J[k]'(by omega)
    set Δtilde := Jtilde[minGapIdx Jtilde + 1] - Jtilde[minGapIdx Jtilde]'(by omega)
    by_cases hcase2 : max Δ Δtilde ≤ 2 * d₀
    · have hintJ : IntegrableOn (fun t ↦ |altStep J' t - altStep J t|) I₀ volume :=
        integrableOn_abs_altStep_sub J' J measure_Icc_lt_top
      have hint0 : IntegrableOn (fun t ↦ |altStep J t - altStep Jtilde t|) I₀ volume :=
        integrableOn_abs_altStep_sub J Jtilde measure_Icc_lt_top
      have hintJt : IntegrableOn (fun t ↦ |altStep Jtilde t - altStep Jtilde' t|) I₀ volume :=
        integrableOn_abs_altStep_sub Jtilde Jtilde' measure_Icc_lt_top
      have hint_sum : IntegrableOn (fun t ↦ |altStep J' t - altStep J t| +
          (|altStep J t - altStep Jtilde t| + |altStep Jtilde t - altStep Jtilde' t|))
          I₀ volume := hintJ.add (hint0.add hintJt)
      have hint_lhs : IntegrableOn (fun t ↦ |altStep J' t - altStep Jtilde' t|) I₀ volume :=
        integrableOn_abs_altStep_sub J' Jtilde' measure_Icc_lt_top
      have htri : ∀ t : ℝ, |altStep J' t - altStep Jtilde' t| ≤
          |altStep J' t - altStep J t| +
            (|altStep J t - altStep Jtilde t| + |altStep Jtilde t - altStep Jtilde' t|) := by
        intro t
        calc |altStep J' t - altStep Jtilde' t|
            = |(altStep J' t - altStep J t) +
                ((altStep J t - altStep Jtilde t) + (altStep Jtilde t - altStep Jtilde' t))| := by
              ring_nf
          _ ≤ |altStep J' t - altStep J t| +
                |(altStep J t - altStep Jtilde t) + (altStep Jtilde t - altStep Jtilde' t)| :=
              abs_add_le _ _
          _ ≤ |altStep J' t - altStep J t| +
                (|altStep J t - altStep Jtilde t| + |altStep Jtilde t - altStep Jtilde' t|) := by
              gcongr
              exact abs_add_le _ _
      have hI1 : ∫ t in I₀, |altStep J' t - altStep J t| = Δ :=
        altStep_mergeStep_l1_eq hJ hlenJ2 hsub_J
      have hI2 : ∫ t in I₀, |altStep Jtilde t - altStep Jtilde' t| = Δtilde := by
        have hcomm : (fun t ↦ |altStep Jtilde t - altStep Jtilde' t|) =
            fun t ↦ |altStep Jtilde' t - altStep Jtilde t| := funext fun t ↦ abs_sub_comm _ _
        rw [hcomm]
        exact altStep_mergeStep_l1_eq hJt hlenJt2 hsub_Jt
      have hd₀_nonneg : 0 ≤ d₀ :=
        MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
      have hadd_sum : ∫ t in I₀, (|altStep J' t - altStep J t| +
            (|altStep J t - altStep Jtilde t| + |altStep Jtilde t - altStep Jtilde' t|)) =
          Δ + (d₀ + Δtilde) := by
        have h1 := MeasureTheory.integral_add hintJ (hint0.add hintJt)
        have h2 := MeasureTheory.integral_add hint0 hintJt
        simp only [Pi.add_apply] at h1 h2
        rw [h1, h2, hI1, hI2]
      calc
        d₁ ≤ ∫ t in I₀, (|altStep J' t - altStep J t| +
              (|altStep J t - altStep Jtilde t| + |altStep Jtilde t - altStep Jtilde' t|)) :=
            MeasureTheory.setIntegral_mono_on hint_lhs hint_sum measurableSet_Icc
              fun t _ ↦ htri t
        _ = Δ + (d₀ + Δtilde) := hadd_sum
        _ ≤ 5 * d₀ := by linarith [le_max_left Δ Δtilde, le_max_right Δ Δtilde]
        _ ≤ (8 / c) * d₀ := mul_le_mul_of_nonneg_right hc8 hd₀_nonneg
    · rw [not_le] at hcase2
      have hrig : |J[k]'(by omega) - Jtilde[k]'(by omega)| ≤ d₀ ∧
          |J[k + 1] - Jtilde[k + 1]'(by omega)| ≤ d₀ := by
        have hloc_aux : ∀ {A B : List ℝ}, A.Pairwise (· < ·) → B.Pairwise (· < ·) →
            (hAlen : A.length = 2 * r + 1) → (hBlen : B.length = 2 * r + 1) →
            (∀ x ∈ B, x ∈ Set.Ioo tMinus tPlus) →
            minGapIdx B = k →
            ∫ t in I₀, |altStep A t - altStep B t| < ρ / 4 →
            2 * ∫ t in I₀, |altStep A t - altStep B t| <
              B[k + 1]'(by omega) - B[k]'(by omega) →
            |A[k]'(by omega) - B[k]'(by omega)| ≤
                ∫ t in I₀, |altStep A t - altStep B t| ∧
              |A[k + 1]'(by omega) - B[k + 1]'(by omega)| ≤
                ∫ t in I₀, |altStep A t - altStep B t| := by
          intro A B hA hB hAlen hBlen hBmem hkB hrho hBgap
          set mB := min (ρ / 2) (B[k + 1]'(by omega) - B[k]'(by omega))
          have hm_lt : ∫ t in I₀, |altStep A t - altStep B t| < mB / 2 := by
            dsimp [mB]
            rw [lt_div_iff₀ zero_lt_two, lt_min_iff]
            exact ⟨by linarith, by linarith⟩
          have hgapB : ∀ (i : ℕ) (hi : i + 1 < B.length), mB ≤ B[i + 1] - B[i] := by
            intro i hi
            have hmin := minGapIdx_le (J := B) (by omega) hi
            have hmin' : B[k + 1]'(by omega) - B[k]'(by omega) ≤ B[i + 1] - B[i] := by
              have hkB' : minGapIdx B = k := hkB
              have h1 : B[minGapIdx B + 1]'(minGapIdx_add_one_lt (by omega)) =
                  B[k + 1]'(by omega) := by congr 1; exact congrArg (· + 1) hkB'
              have h2 : B[minGapIdx B]'(by have := minGapIdx_add_one_lt (by omega); omega) =
                  B[k]'(by omega) := by congr 1
              linarith
            exact (min_le_right _ _).trans hmin'
          have hloc := abs_getElem_sub_le_of_altStep_l1_lt (a₀ := a₀) (b₀ := b₀)
            le_rfl le_rfl hA hB hAlen hBlen hBmem (min_le_left _ _) hgapB hm_lt
          exact ⟨hloc k (by omega), hloc (k + 1) hk_lt⟩
        rcases lt_max_iff.mp hcase2 with hlt_J | hlt_Jt
        · have hsymm : ∫ t in I₀, |altStep Jtilde t - altStep J t| = d₀ := by
            have hcomm : (fun t ↦ |altStep Jtilde t - altStep J t|) =
                fun t ↦ |altStep J t - altStep Jtilde t| := funext fun t ↦ abs_sub_comm _ _
            rw [hcomm]
          have hcase1' : ∫ t in I₀, |altStep Jtilde t - altStep J t| < ρ / 4 := by
            dsimp [d₀] at hcase1
            simpa [hsymm] using hcase1
          have hlt_J' : 2 * ∫ t in I₀, |altStep Jtilde t - altStep J t| <
              J[k + 1] - J[k]'(by omega) := by
            dsimp [d₀, Δ] at hlt_J
            simpa [hsymm] using hlt_J
          have hloc := hloc_aux hJt hJ hJtlen hJlen hJmem rfl hcase1' hlt_J'
          exact ⟨by simpa [abs_sub_comm] using hloc.1, by simpa [abs_sub_comm] using hloc.2⟩
        · have hcase1' : ∫ t in I₀, |altStep J t - altStep Jtilde t| < ρ / 4 := by
            simpa [d₀] using hcase1
          have hlt_Jt' : 2 * ∫ t in I₀, |altStep J t - altStep Jtilde t| <
              Jtilde[k + 1]'(by omega) - Jtilde[k]'(by omega) := by
            dsimp [d₀, Δtilde] at hlt_Jt
            simpa [hk_eq] using hlt_Jt
          have hloc := hloc_aux hJ hJt hJlen hJtlen hJtmem hk_eq.symm hcase1' hlt_Jt'
          exact ⟨hloc.1, by simpa [hk_eq] using hloc.2⟩
      have hJk_le : J[k]'(by omega) ≤ J[k + 1] :=
        (List.pairwise_iff_getElem.mp hJ k (k + 1) (by omega) hk1 (by omega)).le
      have hJtk_le : Jtilde[k]'(by omega) ≤ Jtilde[k + 1]'(by omega) :=
        (List.pairwise_iff_getElem.mp hJt k (k + 1) (by omega) (by omega) (by omega)).le
      have hpt : ∀ t : ℝ, |altStep J' t - altStep Jtilde' t| ≤
          |altStep J t - altStep Jtilde t| +
            (|altStep [J[k]'(by omega)] t - altStep [Jtilde[k]'(by omega)] t| +
              |altStep [J[k + 1]] t - altStep [Jtilde[k + 1]'(by omega)] t|) := by
        intro t
        have h1 := altStep_mergeStep_sub hJ hlenJ2 t
        have h2 := altStep_mergeStep_sub hJt hlenJt2 t
        simp only [← hk_eq] at h2
        have hdiff : altStep J' t - altStep Jtilde' t =
            (altStep J t - altStep Jtilde t) +
              (-1 : ℝ) ^ (k + 1) *
                ((altStep [J[k]'(by omega)] t - altStep [Jtilde[k]'(by omega)] t) -
                  (altStep [J[k + 1]] t - altStep [Jtilde[k + 1]'(by omega)] t)) := by
          have h1' : altStep J' t = altStep J t + (-1 : ℝ) ^ (k + 1) *
              (altStep [J[k]'(by omega)] t - altStep [J[k + 1]] t) := by
            rw [← indicator_Ioc_eq_altStep_sub hJk_le t]
            linarith [h1]
          have h2' : altStep Jtilde' t = altStep Jtilde t + (-1 : ℝ) ^ (k + 1) *
              (altStep [Jtilde[k]'(by omega)] t - altStep [Jtilde[k + 1]'(by omega)] t) := by
            rw [← indicator_Ioc_eq_altStep_sub hJtk_le t]
            linarith [h2]
          rw [h1', h2']
          ring
        rw [hdiff]
        calc
          |(altStep J t - altStep Jtilde t) + (-1 : ℝ) ^ (k + 1) *
              ((altStep [J[k]'(by omega)] t - altStep [Jtilde[k]'(by omega)] t) -
                (altStep [J[k + 1]] t - altStep [Jtilde[k + 1]'(by omega)] t))|
              ≤ |altStep J t - altStep Jtilde t| + |(-1 : ℝ) ^ (k + 1) *
                  ((altStep [J[k]'(by omega)] t - altStep [Jtilde[k]'(by omega)] t) -
                    (altStep [J[k + 1]] t - altStep [Jtilde[k + 1]'(by omega)] t))| :=
                abs_add_le _ _
          _ = |altStep J t - altStep Jtilde t| +
                |(altStep [J[k]'(by omega)] t - altStep [Jtilde[k]'(by omega)] t) -
                  (altStep [J[k + 1]] t - altStep [Jtilde[k + 1]'(by omega)] t)| := by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          _ ≤ |altStep J t - altStep Jtilde t| +
                (|altStep [J[k]'(by omega)] t - altStep [Jtilde[k]'(by omega)] t| +
                  |altStep [J[k + 1]] t - altStep [Jtilde[k + 1]'(by omega)] t|) := by
                gcongr
                exact abs_sub _ _
      have hint_lhs := integrableOn_abs_altStep_sub J' Jtilde' (s := I₀) measure_Icc_lt_top
      have hint0 := integrableOn_abs_altStep_sub J Jtilde (s := I₀) measure_Icc_lt_top
      have hint_a := integrableOn_abs_altStep_sub [J[k]'(by omega)] [Jtilde[k]'(by omega)]
        (s := I₀) measure_Icc_lt_top
      have hint_b := integrableOn_abs_altStep_sub [J[k + 1]] [Jtilde[k + 1]'(by omega)]
        (s := I₀) measure_Icc_lt_top
      have hIa : ∫ t in I₀, |altStep [J[k]'(by omega)] t - altStep [Jtilde[k]'(by omega)] t| =
          |J[k]'(by omega) - Jtilde[k]'(by omega)| :=
        altStep_singleton_l1_eq (hsub_J _ (List.getElem_mem (by omega)))
          (hsub_Jt _ (List.getElem_mem (by omega)))
      have hIb : ∫ t in I₀, |altStep [J[k + 1]] t - altStep [Jtilde[k + 1]'(by omega)] t| =
          |J[k + 1] - Jtilde[k + 1]'(by omega)| :=
        altStep_singleton_l1_eq (hsub_J _ (List.getElem_mem hk1))
          (hsub_Jt _ (List.getElem_mem (by omega)))
      have hd₀_nonneg : 0 ≤ d₀ :=
        MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
      have hadd_sum : ∫ t in I₀, (|altStep J t - altStep Jtilde t| +
            (|altStep [J[k]'(by omega)] t - altStep [Jtilde[k]'(by omega)] t| +
              |altStep [J[k + 1]] t - altStep [Jtilde[k + 1]'(by omega)] t|)) =
          d₀ + (|J[k]'(by omega) - Jtilde[k]'(by omega)| +
            |J[k + 1] - Jtilde[k + 1]'(by omega)|) := by
        have h1 := MeasureTheory.integral_add hint0 (hint_a.add hint_b)
        have h2 := MeasureTheory.integral_add hint_a hint_b
        simp only [Pi.add_apply] at h1 h2
        rw [h1, h2, hIa, hIb]
      calc
        d₁ ≤ ∫ t in I₀, (|altStep J t - altStep Jtilde t| +
              (|altStep [J[k]'(by omega)] t - altStep [Jtilde[k]'(by omega)] t| +
                |altStep [J[k + 1]] t - altStep [Jtilde[k + 1]'(by omega)] t|)) :=
            MeasureTheory.setIntegral_mono_on hint_lhs (hint0.add (hint_a.add hint_b))
              measurableSet_Icc fun t _ ↦ hpt t
        _ = d₀ + (|J[k]'(by omega) - Jtilde[k]'(by omega)| +
              |J[k + 1] - Jtilde[k + 1]'(by omega)|) := hadd_sum
        _ ≤ 3 * d₀ := by linarith [hrig.1, hrig.2]
        _ ≤ 5 * d₀ := by linarith
        _ ≤ (8 / c) * d₀ := mul_le_mul_of_nonneg_right hc8 hd₀_nonneg

/-- Trace-fiber Lipschitz bound for `survivingJump`. -/
theorem abs_survivingJump_sub_le {c R tMinus tPlus : ℝ} (hc0 : 0 < c) (hc_half : c ≤ 1 / 2)
    (hR : 0 < R) (ht_lt : tPlus - tMinus < R) {N₀ : ℕ} {J Jtilde : List ℝ}
    (hJ : J.Pairwise (· < ·)) (hJt : Jtilde.Pairwise (· < ·))
    (hJodd : J.length % 2 = 1) (hJtodd : Jtilde.length % 2 = 1)
    (hJN₀ : J.length ≤ N₀)
    (hJmem : ∀ x ∈ J, x ∈ Set.Ioo tMinus tPlus)
    (hJtmem : ∀ x ∈ Jtilde, x ∈ Set.Ioo tMinus tPlus)
    (htrace : mergeTrace J = mergeTrace Jtilde) :
    |survivingJump J - survivingJump Jtilde| ≤
      (8 / c) ^ N₀ *
        ∫ t in Set.Icc (tMinus - (c * R / 2) / 2) (tPlus + (c * R / 2) / 2),
          |altStep J t - altStep Jtilde t| := by
  set r := (J.length - 1) / 2
  set rtilde := (Jtilde.length - 1) / 2
  have hJlen : J.length = 2 * r + 1 := by omega
  have hJtlen' : Jtilde.length = 2 * rtilde + 1 := by omega
  have hr_eq : r = rtilde := by
    have := congrArg List.length htrace
    rwa [length_mergeTrace hJlen, length_mergeTrace hJtlen'] at this
  have hJtlen : Jtilde.length = 2 * r + 1 := by rw [hr_eq]; exact hJtlen'
  set ρ := c * R / 2
  set a₀ := tMinus - ρ / 2
  set b₀ := tPlus + ρ / 2
  set I₀ := Set.Icc a₀ b₀
  have hiter : ∀ (m : ℕ) (A B : List ℝ), A.Pairwise (· < ·) → B.Pairwise (· < ·) →
      A.length = 2 * m + 1 → B.length = 2 * m + 1 →
      (∀ x ∈ A, x ∈ Set.Ioo tMinus tPlus) → (∀ x ∈ B, x ∈ Set.Ioo tMinus tPlus) →
      mergeTrace A = mergeTrace B →
      ∫ t in I₀, |altStep (mergeStep^[m] A) t - altStep (mergeStep^[m] B) t| ≤
        (8 / c) ^ m * ∫ t in I₀, |altStep A t - altStep B t| := by
    intro m
    induction m with
    | zero =>
      intro A B _ _ _ _ _ _ _
      simp
    | succ m ih =>
      intro A B hA hB hAlen hBlen hAmem hBmem htr
      rw [mergeTrace_eq_cons hAlen, mergeTrace_eq_cons hBlen, List.cons.injEq] at htr
      have hk_eq : minGapIdx A = minGapIdx B := htr.1
      have htr' : mergeTrace (mergeStep A) = mergeTrace (mergeStep B) := htr.2
      have hA'_len : (mergeStep A).length = 2 * m + 1 := by
        rw [length_mergeStep (by omega), hAlen]; omega
      have hB'_len : (mergeStep B).length = 2 * m + 1 := by
        rw [length_mergeStep (by omega), hBlen]; omega
      have hih := ih (mergeStep A) (mergeStep B) (pairwise_mergeStep hA) (pairwise_mergeStep hB)
        hA'_len hB'_len (fun x hx ↦ hAmem x (mem_of_mem_mergeStep hx))
        (fun x hx ↦ hBmem x (mem_of_mem_mergeStep hx)) htr'
      have hstep := altStep_mergeStep_l1_le hc0 hc_half hR ht_lt (r := m + 1) (by omega)
        hA hB hAlen hBlen hAmem hBmem hk_eq
      have hpow : (0 : ℝ) ≤ (8 / c) ^ m := by positivity
      calc
        ∫ t in I₀, |altStep (mergeStep^[m + 1] A) t - altStep (mergeStep^[m + 1] B) t|
            = ∫ t in I₀, |altStep (mergeStep^[m] (mergeStep A)) t -
                altStep (mergeStep^[m] (mergeStep B)) t| := by
              simp [Function.iterate_succ_apply]
        _ ≤ (8 / c) ^ m * ∫ t in I₀, |altStep (mergeStep A) t - altStep (mergeStep B) t| := hih
        _ ≤ (8 / c) ^ m * ((8 / c) * ∫ t in I₀, |altStep A t - altStep B t|) :=
            mul_le_mul_of_nonneg_left hstep hpow
        _ = (8 / c) ^ (m + 1) * ∫ t in I₀, |altStep A t - altStep B t| := by
            rw [pow_succ]; ring
  have hmain := hiter r J Jtilde hJ hJt hJlen hJtlen hJmem hJtmem htrace
  rw [iterate_mergeStep_eq_singleton hJlen, iterate_mergeStep_eq_singleton hJtlen] at hmain
  have ht1_mem := hJmem (survivingJump J) (survivingJump_mem hJlen)
  have ht2_mem := hJtmem (survivingJump Jtilde) (survivingJump_mem hJtlen)
  have hρ : 0 < ρ := by positivity
  have h1_mem : survivingJump J ∈ I₀ := by
    dsimp [I₀, a₀, b₀]
    exact ⟨by linarith [ht1_mem.1], by linarith [ht1_mem.2]⟩
  have h2_mem : survivingJump Jtilde ∈ I₀ := by
    dsimp [I₀, a₀, b₀]
    exact ⟨by linarith [ht2_mem.1], by linarith [ht2_mem.2]⟩
  have hsing := altStep_singleton_l1_eq h1_mem h2_mem
  rw [hsing] at hmain
  have hc8_ge1 : 1 ≤ 8 / c := (le_div_iff₀ hc0).mpr (by linarith)
  have hd₀_nonneg : 0 ≤ ∫ t in I₀, |altStep J t - altStep Jtilde t| :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc8_ge1 (by omega : r ≤ N₀)) hd₀_nonneg)

end MergeStability

end PaperLib.MeasureTheory
