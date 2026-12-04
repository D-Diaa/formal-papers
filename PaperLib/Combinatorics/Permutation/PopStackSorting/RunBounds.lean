module

public import PaperLib.Combinatorics.Permutation.PopStackSorting.Basic
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic

/-!
# Avis–Newborn's Run-Length Bound, Right-to-Left Minima, and Defant's Conjecture

Second-step combinatorial invariants of pop-stack sorting and random-permutation asymptotics,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Avis–Newborn's maximum run-length theorem**
   (`PaperLib.List.length_le_three_of_mem_decreasingRuns_popStackSort`,
   `PaperLib.Equiv.Perm.length_le_three_of_mem_decreasingRuns_popStackSort`): every decreasing run
   in the image of `popStackSort` has length at most `3` (equivalently, no four consecutive
   positions are strictly decreasing), yielding the stepwise position displacement bound `≤ 2` for
   all iterates `t ≥ 1`.
2. **Right-to-left minimum values** (`PaperLib.Equiv.Perm.rightToLeftMinValues`): value-level
   right-to-left minima persist under `popStackSort`
   (`PaperLib.Equiv.Perm.mem_rightToLeftMinValues_popStackSort_of_mem`) and move monotonically to
   the left (`PaperLib.Equiv.Perm.symm_popStackSort_le_of_mem_rightToLeftMinValues`).
3. **Defant's asymptotic pop-stack sorting conjecture**
   (`PaperLib.Equiv.Perm.DefantPopStackConjecture`): concentration of `popStackSortingTime σ / n`
   around `1` under `Equiv.Perm.uniformMeasure (Fin n)` (Defant 2021 Conjecture 4.3; Defant 2022
   PhD Thesis Conjecture 10.32), together with its strict `1 / 2`-barrier corollary
   (`PaperLib.Equiv.Perm.exists_gt_half_tendsto_of_defantPopStackConjecture`).

## Main definitions

- `PaperLib.Equiv.Perm.rightToLeftMinValues`: the finset of right-to-left minimum values of
  `p : Equiv.Perm (Fin n)`.
- `PaperLib.Equiv.Perm.DefantPopStackConjecture`: Defant's open conjecture that
  `popStackSortingTime σ / n → 1` in probability under `Equiv.Perm.uniformMeasure (Fin n)`.

## Main results

- **Avis–Newborn run-length-3 theorem and iterated displacement**:
  `PaperLib.List.length_le_three_of_mem_decreasingRuns_popStackSort`,
  `PaperLib.List.not_four_consecutive_gt_popStackSort`,
  `PaperLib.Equiv.Perm.length_le_three_of_mem_decreasingRuns_popStackSort`,
  `PaperLib.Equiv.Perm.not_four_consecutive_gt_popStackSort`,
  `PaperLib.Equiv.Perm.abs_symm_popStackSort_popStackSort_sub_le_two`,
  `PaperLib.Equiv.Perm.abs_symm_iterate_succ_popStackSort_sub_le_two`,
  `PaperLib.Equiv.Perm.abs_symm_iterate_add_popStackSort_sub_le_two_mul`.
- **Right-to-left minima**:
  `PaperLib.Equiv.Perm.rightToLeftMinValues_def`,
  `PaperLib.Equiv.Perm.mem_rightToLeftMinValues`,
  `PaperLib.Equiv.Perm.lt_apply_of_mem_rightToLeftMinValues`,
  `PaperLib.Equiv.Perm.le_apply_of_mem_rightToLeftMinValues`,
  `PaperLib.Equiv.Perm.mem_rightToLeftMinValues_iff_symm_lt`,
  `PaperLib.Equiv.Perm.mem_rightToLeftMinValues_of_symm_eq_sub_one`,
  `PaperLib.Equiv.Perm.apply_last_mem_rightToLeftMinValues`,
  `PaperLib.Equiv.Perm.mem_rightToLeftMinValues_one`,
  `PaperLib.Equiv.Perm.rightToLeftMinValues_one`,
  `PaperLib.Equiv.Perm.mem_rightToLeftMinValues_popStackSort_of_mem`,
  `PaperLib.Equiv.Perm.rightToLeftMinValues_subset_popStackSort`,
  `PaperLib.Equiv.Perm.mem_rightToLeftMinValues_iterate_popStackSort_of_mem`,
  `PaperLib.Equiv.Perm.symm_popStackSort_le_of_mem_rightToLeftMinValues`,
  `PaperLib.Equiv.Perm.symm_iterate_popStackSort_le_of_mem_rightToLeftMinValues`,
  `PaperLib.Equiv.Perm.symm_iterate_popStackSort_le_of_le_of_mem_rightToLeftMinValues`.
- **Defant's open conjecture**:
  `PaperLib.Equiv.Perm.defantPopStackConjecture_def`,
  `PaperLib.Equiv.Perm.defantPopStackConjecture_iff`,
  `PaperLib.Equiv.Perm.exists_gt_half_tendsto_of_defantPopStackConjecture`.

## References

- D. Avis and M. Newborn, *On pop-stacks in series*, Utilitas Math. **19** (1981), 129–140.
- P. Ungar, *2N noncollinear points determine at least 2N directions*, J. Combin. Theory Ser. A
  **33** (1982), 343–347, DOI `10.1016/0097-3165(82)90045-0`.
- A. Claesson and B. Á. Guðmundsson, *Enumerating permutations sortable by k passes through a
  pop-stack*, Adv. in Appl. Math. **108** (2019), 79–96, DOI `10.1016/j.aam.2019.04.002`.
- C. Defant, *Fertility monotonicity and average complexity of the stack-sorting map*, European J.
  Combin. **93** (2021), 103276, DOI `10.1016/j.ejc.2020.103276`.
- A. Claesson, B. Á. Guðmundsson, and J. Pantone, *Counting pop-stacked permutations in polynomial
  time*, Experiment. Math. (2021), DOI `10.1080/10586458.2021.1926001`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2011,
  DOI `10.1017/cbo9781139058520`.
- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics
  **231**, Springer, 2005, DOI `10.1007/3-540-27596-7`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 1. Avis–Newborn's maximum run-length-3 theorem -/

namespace PaperLib.List

section MaxRunLengthThree

variable {α : Type*} [LinearOrder α]

private lemma eq_singleton_of_flatten_eq_cons_cons {u : List α} {us' : List (List α)}
    {z₀ z₁ : α} {rest : List α} (hu_ne : u ≠ []) (hu_pw : u.Pairwise (· < ·)) (hgt : z₁ < z₀)
    (heq : (u :: us').flatten = z₀ :: z₁ :: rest) :
    u = [z₀] ∧ us'.flatten = z₁ :: rest := by
  cases u with
  | nil => exact absurd rfl hu_ne
  | cons x u' =>
    simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at heq
    obtain ⟨hx, heq'⟩ := heq
    cases hx.symm
    cases u' with
    | nil => exact ⟨rfl, heq'⟩
    | cons y u'' =>
      simp only [List.cons_append, List.cons.injEq] at heq'
      obtain ⟨hy, _⟩ := heq'
      cases hy.symm
      have hlt : z₀ < z₁ := (List.pairwise_cons.mp hu_pw).1 z₁ List.mem_cons_self
      exact absurd hlt hgt.not_gt

private lemma not_flatten_eq_append_four_gt {us : List (List α)}
    (hne : ∀ u ∈ us, u ≠ [])
    (hpw : ∀ u ∈ us, u.Pairwise (· < ·))
    (hchain : us.IsChain fun u₁ u₂ ↦
      ∀ (h₁ : u₁ ≠ []) (h₂ : u₂ ≠ []), u₁.head h₁ ≤ u₂.getLast h₂)
    {z₀ z₁ z₂ z₃ : α} (h01 : z₁ < z₀) (h12 : z₂ < z₁) (h23 : z₃ < z₂) :
    ∀ p q : List α, us.flatten ≠ p ++ [z₀, z₁, z₂, z₃] ++ q := by
  induction us with
  | nil =>
    intro p q heq
    cases p <;> simp at heq
  | cons u us' ih =>
    intro p q heq
    have hu_ne : u ≠ [] := hne u List.mem_cons_self
    have hu_pw : u.Pairwise (· < ·) := hpw u List.mem_cons_self
    have hchain' : us'.IsChain fun u₁ u₂ ↦
        ∀ (h₁ : u₁ ≠ []) (h₂ : u₂ ≠ []), u₁.head h₁ ≤ u₂.getLast h₂ := by
      cases us' with
      | nil => simp
      | cons _ _ => exact (List.isChain_cons_cons.mp hchain).2
    have ih' := ih (fun v hv ↦ hne v (List.mem_cons_of_mem u hv))
      (fun v hv ↦ hpw v (List.mem_cons_of_mem u hv)) hchain'
    rw [List.flatten_cons, List.append_assoc] at heq
    rcases List.append_eq_append_iff.mp heq with ⟨p', _, hus'⟩ | ⟨c, hu_eq, hc_eq⟩
    · exact ih' p' q (by simpa [List.append_assoc] using hus')
    · cases c with
      | nil =>
        exact ih' [] q (by simpa using hc_eq.symm)
      | cons x c' =>
        simp only [List.cons_append, List.cons.injEq] at hc_eq
        obtain ⟨hx, hc'⟩ := hc_eq
        cases hx.symm
        cases c' with
        | cons y c'' =>
          simp only [List.cons_append, List.cons.injEq] at hc'
          obtain ⟨hy, _⟩ := hc'
          cases hy.symm
          have hsub : [z₀, z₁].Sublist u := by
            rw [hu_eq]
            exact (List.cons_sublist_cons.mpr
              (List.cons_sublist_cons.mpr (List.nil_sublist c''))).trans
              (List.sublist_append_right p _)
          have hxy : z₀ < z₁ := (List.pairwise_cons.mp (hu_pw.sublist hsub)).1 z₁ List.mem_cons_self
          exact h01.not_gt hxy
        | nil =>
          simp only [List.nil_append] at hc'
          have hus1 : us'.flatten = z₁ :: z₂ :: z₃ :: q := hc'.symm
          cases us' with
          | nil => simp at hus1
          | cons u₁ us'' =>
            have hu₁_ne : u₁ ≠ [] := hne u₁ (List.mem_cons_of_mem u List.mem_cons_self)
            have hu₁_pw : u₁.Pairwise (· < ·) :=
              hpw u₁ (List.mem_cons_of_mem u List.mem_cons_self)
            obtain ⟨hu₁_eq, hus2⟩ :=
              eq_singleton_of_flatten_eq_cons_cons hu₁_ne hu₁_pw h12 hus1
            cases us'' with
            | nil => simp at hus2
            | cons u₂ us''' =>
              have hu₂_ne : u₂ ≠ [] :=
                hne u₂ (List.mem_cons_of_mem u (List.mem_cons_of_mem u₁ List.mem_cons_self))
              have hu₂_pw : u₂.Pairwise (· < ·) :=
                hpw u₂ (List.mem_cons_of_mem u (List.mem_cons_of_mem u₁ List.mem_cons_self))
              obtain ⟨hu₂_eq, _⟩ :=
                eq_singleton_of_flatten_eq_cons_cons hu₂_ne hu₂_pw h23 hus2
              obtain ⟨hrel, _⟩ := List.isChain_cons_cons.mp hchain'
              subst hu₁_eq hu₂_eq
              have hle : z₁ ≤ z₂ :=
                hrel (List.cons_ne_nil z₁ []) (List.cons_ne_nil z₂ [])
              exact hle.not_gt h12

private lemma not_popStackSort_eq_append_four_gt (l : List α) {z₀ z₁ z₂ z₃ : α}
    (h01 : z₁ < z₀) (h12 : z₂ < z₁) (h23 : z₃ < z₂) (p q : List α) :
    popStackSort l ≠ p ++ [z₀, z₁, z₂, z₃] ++ q := by
  rw [popStackSort_def]
  refine not_flatten_eq_append_four_gt ?_ ?_ ?_ h01 h12 h23 p q
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    simp [ne_nil_of_mem_decreasingRuns hr]
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    rw [List.pairwise_reverse]
    exact pairwise_gt_of_mem_decreasingRuns hr
  · rw [List.isChain_map]
    refine (isChain_decreasingRuns l).imp fun r₁ r₂ hrel h₁ h₂ ↦ ?_
    have hr₁ : r₁ ≠ [] := by simpa using h₁
    have hr₂ : r₂ ≠ [] := by simpa using h₂
    simpa [List.head_reverse, List.getLast_reverse] using hrel hr₁ hr₂

/-- **Avis–Newborn theorem (list level)**: every decreasing run in `popStackSort l` has length at
most `3`. -/
theorem length_le_three_of_mem_decreasingRuns_popStackSort (l : List α) {r : List α}
    (hr : r ∈ decreasingRuns (popStackSort l)) : r.length ≤ 3 := by
  by_contra hgt
  have hpw : r.Pairwise (· > ·) := pairwise_gt_of_mem_decreasingRuns hr
  obtain ⟨A, B, hAB⟩ := List.mem_iff_append.mp hr
  have hflat : popStackSort l = A.flatten ++ r ++ B.flatten := by
    conv_lhs => rw [← flatten_decreasingRuns (popStackSort l), hAB]
    simp [List.flatten_append, List.append_assoc]
  match r, hgt, hpw, hflat with
  | [], hgt, _, _ => simp at hgt
  | [_], hgt, _, _ => simp at hgt
  | [_, _], hgt, _, _ => simp at hgt
  | [_, _, _], hgt, _, _ => simp at hgt
  | z₀ :: z₁ :: z₂ :: z₃ :: r', _, hpw, hflat =>
    obtain ⟨hz₀, hpw₁⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hz₁, hpw₂⟩ := List.pairwise_cons.mp hpw₁
    obtain ⟨hz₂, _⟩ := List.pairwise_cons.mp hpw₂
    have h01 : z₁ < z₀ := hz₀ z₁ List.mem_cons_self
    have h12 : z₂ < z₁ := hz₁ z₂ List.mem_cons_self
    have h23 : z₃ < z₂ := hz₂ z₃ List.mem_cons_self
    refine not_popStackSort_eq_append_four_gt l h01 h12 h23 A.flatten (r' ++ B.flatten) ?_
    simpa [List.append_assoc] using hflat

/-- In `popStackSort l`, no four consecutive entries are strictly decreasing. -/
theorem not_four_consecutive_gt_popStackSort (l : List α) {i : ℕ}
    (hi : i + 3 < (popStackSort l).length) :
    ¬ ((popStackSort l)[i + 3] < (popStackSort l)[i + 2] ∧
       (popStackSort l)[i + 2] < (popStackSort l)[i + 1] ∧
       (popStackSort l)[i + 1] < (popStackSort l)[i]) := by
  rintro ⟨h23, h12, h01⟩
  set w := popStackSort l
  have hsplit : w = w.take i ++ [w[i], w[i + 1], w[i + 2], w[i + 3]] ++ w.drop (i + 4) := by
    calc
      w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
      _ = w.take i ++ (w[i] :: w.drop (i + 1)) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      _ = w.take i ++ (w[i] :: w[i + 1] :: w.drop (i + 2)) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      _ = w.take i ++ (w[i] :: w[i + 1] :: w[i + 2] :: w.drop (i + 3)) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      _ = w.take i ++ [w[i], w[i + 1], w[i + 2], w[i + 3]] ++ w.drop (i + 4) := by
        rw [List.drop_eq_getElem_cons hi]
        simp [List.append_assoc]
  exact not_popStackSort_eq_append_four_gt l h01 h12 h23 (w.take i) (w.drop (i + 4)) hsplit

end MaxRunLengthThree

end PaperLib.List

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

section PermMaxRunLengthThree

/-- **Avis–Newborn theorem (`Perm (Fin n)` level)**: every decreasing run of `popStackSort σ` has
length at most `3`. -/
theorem length_le_three_of_mem_decreasingRuns_popStackSort {n : ℕ} (σ : Perm (Fin n))
    {r : List (Fin n)} (hr : r ∈ PaperLib.List.decreasingRuns (List.ofFn (popStackSort σ))) :
    r.length ≤ 3 := by
  rw [ofFn_popStackSort] at hr
  exact PaperLib.List.length_le_three_of_mem_decreasingRuns_popStackSort (List.ofFn σ) hr

/-- For `π = popStackSort σ`, there is no index `i` with `i + 3 < n` and
`π ⟨i, _⟩ > π ⟨i + 1, _⟩ > π ⟨i + 2, _⟩ > π ⟨i + 3, _⟩`. -/
theorem not_four_consecutive_gt_popStackSort {n : ℕ} (σ : Perm (Fin n)) {i : ℕ}
    (hi : i + 3 < n) :
    ¬ (popStackSort σ ⟨i + 3, hi⟩ < popStackSort σ ⟨i + 2, by omega⟩ ∧
       popStackSort σ ⟨i + 2, by omega⟩ < popStackSort σ ⟨i + 1, by omega⟩ ∧
       popStackSort σ ⟨i + 1, by omega⟩ < popStackSort σ ⟨i, by omega⟩) := by
  have hlen : i + 3 < (PaperLib.List.popStackSort (List.ofFn σ)).length := by simpa using hi
  have h := PaperLib.List.not_four_consecutive_gt_popStackSort (List.ofFn σ) hlen
  have hget : ∀ (j : ℕ) (hj : j < n),
      (PaperLib.List.popStackSort (List.ofFn σ))[j]'(by simpa using hj) =
        popStackSort σ ⟨j, hj⟩ := by
    intro j hj
    have hj' : j < (PaperLib.List.popStackSort (List.ofFn σ)).length := by simpa using hj
    have hof := congrArg (fun l : List (Fin n) ↦ l[j]?) (ofFn_popStackSort σ)
    rw [List.getElem?_ofFn, List.getElem?_eq_getElem hj'] at hof
    simpa [hj] using hof.symm
  simpa [hget i (by omega), hget (i + 1) (by omega), hget (i + 2) (by omega),
    hget (i + 3) hi] using h

/- Sharpness witness for Avis–Newborn's run bound: `σ = (5, 2, 3, 4, 1)` on `Fin 5` maps under
`popStackSort` to `(2, 5, 3, 1, 4)`, whose decreasing run `(5, 3, 1)` attains length `3`. -/
example :
    let σ := ofFinList ([4, 1, 2, 3, 0] : List (Fin 5)) (by decide)
    ∃ r ∈ PaperLib.List.decreasingRuns (List.ofFn (popStackSort σ)), r.length = 3 := by
  decide

/-- From the second pass onward, a single step of `popStackSort` moves every entry by at most `2`
positions. -/
theorem abs_symm_popStackSort_popStackSort_sub_le_two {n : ℕ} (σ : Perm (Fin n)) (k : Fin n) :
    |(((popStackSort (popStackSort σ)).symm k : ℕ) : ℤ) - ((popStackSort σ).symm k : ℕ)| ≤ 2 := by
  have h := abs_symm_popStackSort_sub_le (popStackSort σ)
    (L := 3) (fun _ hr ↦ length_le_three_of_mem_decreasingRuns_popStackSort σ hr) k
  norm_num at h
  exact h

/-- **Iterated displacement bound**: for every `σ : Perm (Fin n)`, `t ≥ 1`, and `k : Fin n`,
`|(((popStackSort^[t + 1] σ).symm k : ℕ) : ℤ) - ((popStackSort^[t] σ).symm k : ℕ)| ≤ 2`. -/
theorem abs_symm_iterate_succ_popStackSort_sub_le_two {n : ℕ} (σ : Perm (Fin n)) {t : ℕ}
    (ht : 1 ≤ t) (k : Fin n) :
    |(((popStackSort^[t + 1] σ).symm k : ℕ) : ℤ) - ((popStackSort^[t] σ).symm k : ℕ)| ≤ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [Function.iterate_succ_apply' popStackSort (m + 1) σ,
    Function.iterate_succ_apply' popStackSort m σ]
  exact abs_symm_popStackSort_popStackSort_sub_le_two (popStackSort^[m] σ) k

/-- Multi-step displacement bound from time `t ≥ 1`: over `s` additional steps, every entry `k`
moves by at most `2 * s` positions. -/
theorem abs_symm_iterate_add_popStackSort_sub_le_two_mul {n : ℕ} (σ : Perm (Fin n)) {t : ℕ}
    (ht : 1 ≤ t) (s : ℕ) (k : Fin n) :
    |(((popStackSort^[t + s] σ).symm k : ℕ) : ℤ) - ((popStackSort^[t] σ).symm k : ℕ)| ≤
      2 * (s : ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := abs_symm_iterate_succ_popStackSort_sub_le_two σ (t := t + s) (by omega) k
    have heq : t + (s + 1) = (t + s) + 1 := by omega
    rw [heq]
    rw [abs_le] at ih hstep ⊢
    constructor <;> omega

end PermMaxRunLengthThree

/-! ### 2. Right-to-left minima persistence and leftward monotonicity -/

section RightToLeftMinima

/-- The finset of right-to-left minimum values of `p : Perm (Fin n)`: values `s : Fin n` strictly
smaller than every entry appearing to the right of `s` in `p`. -/
def rightToLeftMinValues {n : ℕ} (p : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun s ↦ ∀ j : Fin n, p.symm s < j → s < p j

/-- Definitional unfolding of `PaperLib.Equiv.Perm.rightToLeftMinValues`. -/
theorem rightToLeftMinValues_def {n : ℕ} (p : Perm (Fin n)) :
    rightToLeftMinValues p = Finset.univ.filter fun s ↦ ∀ j : Fin n, p.symm s < j → s < p j := by
  rw [rightToLeftMinValues]

/-- Membership characterization for `PaperLib.Equiv.Perm.rightToLeftMinValues`. -/
@[simp, grind =]
theorem mem_rightToLeftMinValues {n : ℕ} {p : Perm (Fin n)} {s : Fin n} :
    s ∈ rightToLeftMinValues p ↔ ∀ j : Fin n, p.symm s < j → s < p j := by
  simp [rightToLeftMinValues_def]

/-- Strict right-of-position inequality for `s ∈ rightToLeftMinValues p`. -/
theorem lt_apply_of_mem_rightToLeftMinValues {n : ℕ} {p : Perm (Fin n)} {s j : Fin n}
    (hs : s ∈ rightToLeftMinValues p) (hj : p.symm s < j) : s < p j :=
  mem_rightToLeftMinValues.mp hs j hj

/-- Weak right-of-position inequality for `s ∈ rightToLeftMinValues p`. -/
theorem le_apply_of_mem_rightToLeftMinValues {n : ℕ} {p : Perm (Fin n)} {s j : Fin n}
    (hs : s ∈ rightToLeftMinValues p) (hj : p.symm s ≤ j) : s ≤ p j := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · simp
  · exact (lt_apply_of_mem_rightToLeftMinValues hs hlt).le

/-- Inverse-position characterization: `s ∈ rightToLeftMinValues p` iff every value `x < s`
appears strictly to the left of `s` in `p`. -/
theorem mem_rightToLeftMinValues_iff_symm_lt {n : ℕ} {p : Perm (Fin n)} {s : Fin n} :
    s ∈ rightToLeftMinValues p ↔ ∀ x : Fin n, x < s → p.symm x < p.symm s := by
  rw [mem_rightToLeftMinValues]
  constructor
  · intro hs x hxs
    by_contra hnot
    have hle : p.symm s ≤ p.symm x := not_lt.mp hnot
    have hlt : p.symm s < p.symm x := lt_of_le_of_ne hle (p.symm.injective.ne hxs.ne')
    exact (hs (p.symm x) hlt).not_gt (by simpa using hxs)
  · intro hx j hj
    by_contra hnot
    have hle : p j ≤ s := not_lt.mp hnot
    have hne : p j ≠ s := fun heq ↦ hj.ne (p.symm_apply_eq.mpr heq.symm)
    have hlt : p j < s := lt_of_le_of_ne hle hne
    exact (hx (p j) hlt).not_gt (by simpa using hj)

/-- Any value `s` occupying the final position `n - 1` of `p` belongs to
`rightToLeftMinValues p`. -/
theorem mem_rightToLeftMinValues_of_symm_eq_sub_one {n : ℕ} {p : Perm (Fin n)} {s : Fin n}
    (h : (p.symm s : ℕ) = n - 1) : s ∈ rightToLeftMinValues p :=
  mem_rightToLeftMinValues.mpr fun j hj ↦ absurd (Fin.lt_def.mp hj) (by omega)

/-- The last entry `p (Fin.last n)` of `p : Perm (Fin (n + 1))` is always a right-to-left
minimum. -/
theorem apply_last_mem_rightToLeftMinValues {n : ℕ} (p : Perm (Fin (n + 1))) :
    p (Fin.last n) ∈ rightToLeftMinValues p :=
  mem_rightToLeftMinValues_of_symm_eq_sub_one (by simp)

/-- Every value `s : Fin n` is a right-to-left minimum of the identity permutation `1`. -/
theorem mem_rightToLeftMinValues_one {n : ℕ} (s : Fin n) :
    s ∈ rightToLeftMinValues (1 : Perm (Fin n)) := by
  rw [mem_rightToLeftMinValues]
  exact fun _ hj ↦ hj

@[simp, grind =]
theorem rightToLeftMinValues_one (n : ℕ) :
    rightToLeftMinValues (1 : Perm (Fin n)) = Finset.univ := by
  ext s
  simp only [mem_rightToLeftMinValues_one, Finset.mem_univ]

/-- **Persistence of right-to-left minima**: if `s ∈ rightToLeftMinValues p`, then
`s ∈ rightToLeftMinValues (popStackSort p)`. -/
theorem mem_rightToLeftMinValues_popStackSort_of_mem {n : ℕ} {p : Perm (Fin n)} {s : Fin n}
    (hs : s ∈ rightToLeftMinValues p) : s ∈ rightToLeftMinValues (popStackSort p) := by
  rw [mem_rightToLeftMinValues_iff_symm_lt] at hs ⊢
  exact fun x hxs ↦ symm_popStackSort_lt_of_lt_of_symm_lt hxs (hs x hxs)

/-- Finset inclusion form of right-to-left minima persistence under `popStackSort`. -/
theorem rightToLeftMinValues_subset_popStackSort {n : ℕ} (p : Perm (Fin n)) :
    rightToLeftMinValues p ⊆ rightToLeftMinValues (popStackSort p) :=
  fun _ hs ↦ mem_rightToLeftMinValues_popStackSort_of_mem hs

/-- Right-to-left minima persist across all iterates `popStackSort^[t] p`. -/
theorem mem_rightToLeftMinValues_iterate_popStackSort_of_mem {n : ℕ} {p : Perm (Fin n)}
    {s : Fin n} (hs : s ∈ rightToLeftMinValues p) (t : ℕ) :
    s ∈ rightToLeftMinValues (popStackSort^[t] p) := by
  induction t with
  | zero => exact hs
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact mem_rightToLeftMinValues_popStackSort_of_mem ih

private lemma idxOf_flatten_reverse_le_of_rlMin {α : Type*} [LinearOrder α]
    {rs : List (List α)} (hnodup : rs.flatten.Nodup) (hpw : ∀ r ∈ rs, r.Pairwise (· > ·))
    {s : α} (hs : s ∈ rs.flatten)
    (hmin : ∀ y ∈ rs.flatten, rs.flatten.idxOf s < rs.flatten.idxOf y → s < y) :
    (rs.map List.reverse).flatten.idxOf s ≤ rs.flatten.idxOf s := by
  induction rs with
  | nil => simp at hs
  | cons r rs' ih =>
    simp only [List.flatten_cons, List.map_cons] at hnodup hs hmin ⊢
    obtain ⟨hr_nodup, hrs'_nodup, hdisj⟩ := List.nodup_append.mp hnodup
    rcases List.mem_append.mp hs with hsr | hsrest
    · obtain ⟨u, v, hr_eq⟩ := List.mem_iff_append.mp hsr
      cases v with
      | nil =>
        have hrev : r.reverse = s :: u.reverse := by simp [hr_eq]
        have hs_rev : s ∈ r.reverse := List.mem_reverse.mpr hsr
        rw [List.idxOf_append_of_mem hs_rev, hrev, List.idxOf_cons_self]
        exact Nat.zero_le _
      | cons y v' =>
        exfalso
        have hr_pw : r.Pairwise (· > ·) := hpw r List.mem_cons_self
        have hsub : [s, y].Sublist r := by
          rw [hr_eq]
          exact (List.cons_sublist_cons.mpr
            (List.cons_sublist_cons.mpr (List.nil_sublist v'))).trans
            (List.sublist_append_right u _)
        have hys : y < s := (List.pairwise_cons.mp (hr_pw.sublist hsub)).1 y List.mem_cons_self
        have hyr : y ∈ r := by simp [hr_eq]
        have hnodup_uv : (u ++ s :: y :: v').Nodup := hr_eq ▸ hr_nodup
        obtain ⟨_, _, hdisj_u⟩ := List.nodup_append.mp hnodup_uv
        have hs_not_u : s ∉ u := fun hsu ↦ hdisj_u s hsu s List.mem_cons_self rfl
        have hy_not_u : y ∉ u :=
          fun hyu ↦ hdisj_u y hyu y (List.mem_cons_of_mem s List.mem_cons_self) rfl
        have hne_ys : y ≠ s := hys.ne
        have hidx_s : r.idxOf s = u.length := by
          rw [hr_eq, List.idxOf_append_of_notMem hs_not_u, List.idxOf_cons_self, Nat.add_zero]
        have hidx_y : r.idxOf y = u.length + 1 := by
          rw [hr_eq, List.idxOf_append_of_notMem hy_not_u, List.idxOf_cons_ne _ hne_ys.symm,
            List.idxOf_cons_self]
        have hlt_idx : (r ++ rs'.flatten).idxOf s < (r ++ rs'.flatten).idxOf y := by
          rw [List.idxOf_append_of_mem hsr, List.idxOf_append_of_mem hyr, hidx_s, hidx_y]
          omega
        exact hys.not_gt (hmin y (List.mem_append_left _ hyr) hlt_idx)
    · have hs_not_r : s ∉ r := fun hsr ↦ hdisj s hsr s hsrest rfl
      have hs_not_rev : s ∉ r.reverse := by simpa using hs_not_r
      rw [List.idxOf_append_of_notMem hs_not_rev, List.idxOf_append_of_notMem hs_not_r,
        List.length_reverse]
      have hmin' : ∀ y ∈ rs'.flatten, rs'.flatten.idxOf s < rs'.flatten.idxOf y → s < y := by
        intro y hy hlt
        have hy_not_r : y ∉ r := fun hyr ↦ hdisj y hyr y hy rfl
        refine hmin y (List.mem_append_right _ hy) ?_
        rw [List.idxOf_append_of_notMem hs_not_r, List.idxOf_append_of_notMem hy_not_r]
        omega
      have ih_le := ih hrs'_nodup (fun q hq ↦ hpw q (List.mem_cons_of_mem r hq)) hsrest hmin'
      omega

/-- **Leftward monotonicity of right-to-left minima**: if `s ∈ rightToLeftMinValues p`, then
`(popStackSort p).symm s ≤ p.symm s`. -/
theorem symm_popStackSort_le_of_mem_rightToLeftMinValues {n : ℕ} {p : Perm (Fin n)} {s : Fin n}
    (hs : s ∈ rightToLeftMinValues p) : (popStackSort p).symm s ≤ p.symm s := by
  have hflat : (PaperLib.List.decreasingRuns (List.ofFn p)).flatten = List.ofFn p :=
    PaperLib.List.flatten_decreasingRuns (List.ofFn p)
  have hmin : ∀ y ∈ List.ofFn p, (List.ofFn p).idxOf s < (List.ofFn p).idxOf y → s < y := by
    intro y _ hlt
    rw [idxOf_ofFn, idxOf_ofFn] at hlt
    have hlt_fin : p.symm s < p.symm y := Fin.lt_def.mpr hlt
    simpa using lt_apply_of_mem_rightToLeftMinValues hs hlt_fin
  have h := idxOf_flatten_reverse_le_of_rlMin
    (by rw [hflat]; exact List.nodup_ofFn.mpr p.injective)
    (fun _ hr ↦ PaperLib.List.pairwise_gt_of_mem_decreasingRuns hr)
    (by rw [hflat]; exact List.mem_ofFn.mpr ⟨p.symm s, p.apply_symm_apply s⟩)
    (by simpa [hflat] using hmin)
  rw [← PaperLib.List.popStackSort_def, hflat, ← val_symm_popStackSort, idxOf_ofFn] at h
  exact Fin.le_def.mpr h

/-- The position of any `s ∈ rightToLeftMinValues p` after `t` steps is at most its initial
position `p.symm s`. -/
theorem symm_iterate_popStackSort_le_of_mem_rightToLeftMinValues {n : ℕ} {p : Perm (Fin n)}
    {s : Fin n} (hs : s ∈ rightToLeftMinValues p) (t : ℕ) :
    (popStackSort^[t] p).symm s ≤ p.symm s := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (symm_popStackSort_le_of_mem_rightToLeftMinValues
      (mem_rightToLeftMinValues_iterate_popStackSort_of_mem hs t)).trans ih

/-- Along the orbit `t ↦ popStackSort^[t] p`, the position of any `s ∈ rightToLeftMinValues p`
is antitone in `t`. -/
theorem symm_iterate_popStackSort_le_of_le_of_mem_rightToLeftMinValues {n : ℕ} {p : Perm (Fin n)}
    {s : Fin n} (hs : s ∈ rightToLeftMinValues p) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (popStackSort^[t₂] p).symm s ≤ (popStackSort^[t₁] p).symm s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm t₁ d, Function.iterate_add_apply]
  exact symm_iterate_popStackSort_le_of_mem_rightToLeftMinValues
    (mem_rightToLeftMinValues_iterate_popStackSort_of_mem hs t₁) d

end RightToLeftMinima

/-! ### 3. Defant's asymptotic pop-stack sorting conjecture -/

section DefantConjecture

/-- Discrete measurable space `⊤` on `Perm (Fin n)` for finite uniform permutation laws. -/
local instance instMeasurableSpacePermFinPopStack (n : ℕ) : MeasurableSpace (Perm (Fin n)) := ⊤

/-- Discrete measurable singleton structure on `Perm (Fin n)` under `⊤`. -/
local instance instDiscreteMeasurableSpacePermFinPopStack (n : ℕ) :
    DiscreteMeasurableSpace (Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-- **Defant's Pop-Stack Sorting Conjecture** (Colin Defant, *Fertility monotonicity and average
complexity of the stack-sorting map*, European J. Combin. **93** (2021), 103276, Conjecture 4.3;
Colin Defant, *Stack-Sorting and Beyond*, PhD Thesis, Princeton University, 2022, Conjecture 10.32):
for a uniformly chosen permutation `σ ∈ Perm (Fin n)`, `popStackSortingTime σ / n → 1` in
probability as `n → ∞`. -/
def DefantPopStackConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n : ℕ ↦
    (uniformMeasure (Fin n)).real
      {σ : Perm (Fin n) | (1 - ε) * (n : ℝ) ≤ (popStackSortingTime σ : ℝ) ∧
        (popStackSortingTime σ : ℝ) ≤ (1 + ε) * (n : ℝ)})
    Filter.atTop (nhds 1)

/-- Definitional equation for `PaperLib.Equiv.Perm.DefantPopStackConjecture`. -/
theorem defantPopStackConjecture_def :
    DefantPopStackConjecture =
      ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n : ℕ ↦
        (uniformMeasure (Fin n)).real
          {σ : Perm (Fin n) | (1 - ε) * (n : ℝ) ≤ (popStackSortingTime σ : ℝ) ∧
            (popStackSortingTime σ : ℝ) ≤ (1 + ε) * (n : ℝ)})
        Filter.atTop (nhds 1) := by
  rw [DefantPopStackConjecture]

/-- Logical unfolding equivalence for `PaperLib.Equiv.Perm.DefantPopStackConjecture`. -/
@[grind =]
theorem defantPopStackConjecture_iff :
    DefantPopStackConjecture ↔
      ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n : ℕ ↦
        (uniformMeasure (Fin n)).real
          {σ : Perm (Fin n) | (1 - ε) * (n : ℝ) ≤ (popStackSortingTime σ : ℝ) ∧
            (popStackSortingTime σ : ℝ) ≤ (1 + ε) * (n : ℝ)})
        Filter.atTop (nhds 1) := by
  rw [DefantPopStackConjecture]

/-- Conditional consequence of `DefantPopStackConjecture` (Defant's Banff threshold question,
resolved unconditionally by Lichev): there exists a constant `c > 1 / 2` such that a uniform
random permutation `σ : Perm (Fin n)` satisfies `c * n ≤ popStackSortingTime σ` with probability
tending to `1` as `n → ∞`. -/
theorem exists_gt_half_tendsto_of_defantPopStackConjecture
    (hconj : DefantPopStackConjecture) :
    ∃ c : ℝ, 1 / 2 < c ∧ Filter.Tendsto (fun n : ℕ ↦
      (uniformMeasure (Fin n)).real
        {σ : Perm (Fin n) | c * (n : ℝ) ≤ (popStackSortingTime σ : ℝ)})
      Filter.atTop (nhds 1) := by
  refine ⟨3 / 4, by norm_num, ?_⟩
  have hquarter := defantPopStackConjecture_iff.mp hconj (1 / 4) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hquarter tendsto_const_nhds ?_ ?_
  · intro n
    refine measureReal_mono (fun σ hσ ↦ ?_) (measure_ne_top _ _)
    rcases hσ with ⟨h1, _⟩
    change (3 / 4 : ℝ) * (n : ℝ) ≤ (popStackSortingTime σ : ℝ)
    linarith
  · intro n
    dsimp only
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

end DefantConjecture

end PaperLib.Equiv.Perm
