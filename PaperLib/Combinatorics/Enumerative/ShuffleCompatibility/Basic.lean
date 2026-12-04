module

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Word Statistics, Biruns, and Shuffles

Foundational theory of word shuffles, descent and major-index statistics, interior and exterior
peak statistics, maximal monotone runs (biruns), boundary indicators (`PaperLib.List.chiPlus`,
`PaperLib.List.chiMinus`), and up-down runs on finite lists over a linear order, reusing
`List.IsPeakAt` and `List.peakWord` from `PaperLib.Combinatorics.PermutationPattern.TopStatistics`.

## Main definitions

- `PaperLib.List.shufflesCons`, `PaperLib.List.shuffles`: interleavings (shuffles) of two words.
- `PaperLib.List.descentSet`, `PaperLib.List.descentCount`, `PaperLib.List.majorIndex`,
  `PaperLib.List.peakSet`, `PaperLib.List.peakCount`, `PaperLib.List.extPeakCount`: descent,
  major-index, interior peak, and exterior peak statistics.
- `PaperLib.List.birunLengthsAux`, `PaperLib.List.birunLengths`, `PaperLib.List.birunCount`,
  `PaperLib.List.upDownRunCount`, `PaperLib.List.chiPlus`, `PaperLib.List.chiMinus`: biruns,
  up-down runs, and endpoint boundary indicators.

## Main results

- **Shuffles**: `PaperLib.List.shuffles_nil_left`, `PaperLib.List.shuffles_nil_right`,
  `PaperLib.List.shuffles_cons_cons`, `PaperLib.List.length_mem_shuffles`,
  `PaperLib.List.sublist_left_of_mem_shuffles`, `PaperLib.List.sublist_right_of_mem_shuffles`,
  `PaperLib.List.perm_append_of_mem_shuffles`, `PaperLib.List.mem_shuffles_iff`,
  `PaperLib.List.mem_shuffles_iff_perm`, `PaperLib.List.nodup_shuffles`,
  `PaperLib.List.nodup_of_mem_shuffles`, `PaperLib.List.shuffles_perm_comm`,
  `PaperLib.List.shuffles_map`, `PaperLib.List.length_shuffles`.
- **Descents, peaks, exterior peaks**: `PaperLib.List.peakSet_eq_filter_descentSet`,
  `PaperLib.List.peakCount_eq_length_peakWord`, `PaperLib.List.extPeakCount_nat_eq`,
  `PaperLib.List.extPeakCount_eq_of_two_le`, `*_map_of_strictMono`.
- **Biruns & up-down runs**: `PaperLib.List.two_le_of_mem_birunLengths`,
  `PaperLib.List.birunLengths_ne_nil`, `PaperLib.List.sum_birunLengths`,
  `PaperLib.List.length_eq_of_birunLengths_eq`, `PaperLib.List.upDownRunCount_nat_eq`,
  `PaperLib.List.birunLengths_eq_of_descentSet_eq`,
  `PaperLib.List.descentSet_eq_of_birunLengths_eq`, `PaperLib.List.upDownRunCount_eq_of_two_le`,
  `PaperLib.List.upDownRunCount_singleton`,
  `PaperLib.List.two_mul_peakCount_add_chiPlus_add_chiMinus`,
  `PaperLib.List.peakCount_eq_birunCount`, `PaperLib.List.descentCount_eq_sum_birunLengths`,
  `PaperLib.List.two_mul_descentCount_sub_eq_alt_sum`.

## References

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, CUP, 1997, `doi:10.1017/cbo9780511805967`.
- J. R. Stembridge, *Enriched $P$-Partitions*, Trans. Amer. Math. Soc. **349** (1997), 763–788,
  `doi:10.1090/s0002-9947-97-01804-7`.
- J. Fulman, *Applications of the Brauer Complex: Card Shuffling, Permutation Statistics, and
  Dynamical Systems*, J. Algebra **243** (2001), 96–122, `doi:10.1006/jabr.2001.8814`.
- M. Lothaire, *Algebraic Combinatorics on Words*, CUP, 2002, `doi:10.1017/cbo9781107326019`.
- T. K. Petersen, *Eulerian Numbers*, Springer, 2015, `doi:10.1007/978-1-4939-3091-3`.
-/

public section

namespace PaperLib.List

open _root_.List

/-! ### 1. Word Shuffles -/

section Shuffles

variable {α : Type*}

/-- Structural helper for `PaperLib.List.shuffles`, interleaving `a :: u` (whose tail shuffles
are given by `su`) with the second word `v`. -/
@[expose] def shufflesCons (a : α) (u : List α) (su : List α → List (List α)) :
    List α → List (List α)
  | [] => [a :: u]
  | b :: v => (su (b :: v)).map (a :: ·) ++ (shufflesCons a u su v).map (b :: ·)

/-- The list of all interleavings (shuffles) of two words `u` and `v`, preserving the internal
order of both `u` and `v`. -/
@[expose] def shuffles : List α → List α → List (List α)
  | [], v => [v]
  | a :: u, v => shufflesCons a u (shuffles u) v

@[simp, grind =] theorem shuffles_nil_left (v : List α) : shuffles [] v = [v] := rfl
@[simp, grind =] theorem shuffles_nil_right (u : List α) : shuffles u [] = [u] := by
  cases u <;> rfl
@[simp, grind =] theorem shuffles_cons_cons (a : α) (u : List α) (b : α) (v : List α) :
    shuffles (a :: u) (b :: v) =
      (shuffles u (b :: v)).map (a :: ·) ++ (shuffles (a :: u) v).map (b :: ·) := rfl

/-- The list `shuffles u v` is always nonempty. -/
theorem shuffles_ne_nil : ∀ (u v : List α), shuffles u v ≠ []
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: u, b :: v => by simp [shuffles_ne_nil u (b :: v)]

/-- Every shuffle of `u` and `v` has length `u.length + v.length`. -/
theorem length_mem_shuffles :
    ∀ {u v w : List α}, w ∈ shuffles u v → w.length = u.length + v.length
  | [], _, _, hw => by simp only [shuffles_nil_left, mem_singleton] at hw; subst hw; simp
  | _ :: _, [], _, hw => by simp only [shuffles_nil_right, mem_singleton] at hw; subst hw; simp
  | a :: u, b :: v, _, hw => by
    rw [shuffles_cons_cons, mem_append, mem_map, mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩ <;>
      · have ih := length_mem_shuffles hw'; simp only [length_cons] at ih ⊢; omega

/-- The first input word is a sublist of every shuffle in `shuffles u v`. -/
theorem sublist_left_of_mem_shuffles : ∀ {u v w : List α}, w ∈ shuffles u v → u <+ w
  | [], _, w, _ => nil_sublist w
  | _ :: _, [], _, hw => by
    simp only [shuffles_nil_right, mem_singleton] at hw; subst hw; exact Sublist.refl _
  | a :: u, b :: v, _, hw => by
    rw [shuffles_cons_cons, mem_append, mem_map, mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩ <;>
      [exact Sublist.cons_cons a (sublist_left_of_mem_shuffles hw');
       exact Sublist.cons b (sublist_left_of_mem_shuffles hw')]

/-- The second input word is a sublist of every shuffle in `shuffles u v`. -/
theorem sublist_right_of_mem_shuffles : ∀ {u v w : List α}, w ∈ shuffles u v → v <+ w
  | [], _, _, hw => by
    simp only [shuffles_nil_left, mem_singleton] at hw; subst hw; exact Sublist.refl _
  | _ :: _, [], w, _ => nil_sublist w
  | a :: u, b :: v, _, hw => by
    rw [shuffles_cons_cons, mem_append, mem_map, mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩ <;>
      [exact Sublist.cons a (sublist_right_of_mem_shuffles hw');
       exact Sublist.cons_cons b (sublist_right_of_mem_shuffles hw')]

/-- Every shuffle of `u` and `v` is a list permutation of `u ++ v`. -/
theorem perm_append_of_mem_shuffles : ∀ {u v w : List α}, w ∈ shuffles u v → w.Perm (u ++ v)
  | [], _, _, hw => by simp only [shuffles_nil_left, mem_singleton] at hw; subst hw; simp
  | _ :: _, [], _, hw => by simp only [shuffles_nil_right, mem_singleton] at hw; subst hw; simp
  | a :: u, b :: v, _, hw => by
    rw [shuffles_cons_cons, mem_append, mem_map, mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · exact (perm_append_of_mem_shuffles hw').cons a
    · exact ((perm_append_of_mem_shuffles hw').cons b).trans
        ((Perm.swap a b (u ++ v)).trans (perm_middle.symm.cons a))

private lemma length_add_length_le_of_sublist_of_disjoint :
    ∀ {w u v : List α}, u <+ w → v <+ w → u.Disjoint v → u.length + v.length ≤ w.length
  | [], _, _, hu, hv, _ => by
    obtain rfl := eq_nil_of_sublist_nil hu; obtain rfl := eq_nil_of_sublist_nil hv; simp
  | c :: _, _, _, hu, hv, huv => by
    cases hu with
    | cons _ hu' =>
      cases hv with
      | cons _ hv' =>
        have ih := length_add_length_le_of_sublist_of_disjoint hu' hv' huv
        simp only [length_cons]; omega
      | cons_cons _ hv' =>
        have ih := length_add_length_le_of_sublist_of_disjoint hu' hv'
          (fun x hxu hxv ↦ huv hxu (mem_cons_of_mem c hxv))
        simp only [length_cons]; omega
    | cons_cons _ hu' =>
      cases hv with
      | cons _ hv' =>
        have ih := length_add_length_le_of_sublist_of_disjoint hu' hv'
          (fun x hxu hxv ↦ huv (mem_cons_of_mem c hxu) hxv)
        simp only [length_cons]; omega
      | cons_cons _ _ => exact absurd mem_cons_self (huv mem_cons_self)

private lemma mem_shuffles_mpr :
    ∀ {u v w : List α}, u.Disjoint v → u <+ w → v <+ w → w.length = u.length + v.length →
      w ∈ shuffles u v
  | [], v, w, _, _, hv, hlen => by
    simp only [shuffles_nil_left, mem_singleton]
    exact (hv.eq_of_length (by simpa using hlen.symm)).symm
  | a :: u, [], w, _, hu, _, hlen => by
    simp only [shuffles_nil_right, mem_singleton]
    exact (hu.eq_of_length (by simpa using hlen.symm)).symm
  | _ :: _, _ :: _, [], _, _, _, hlen => by simp only [length_nil, length_cons] at hlen; omega
  | a :: u, b :: v, _ :: w', huv, hu, hv, hlen => by
    rw [shuffles_cons_cons, mem_append, mem_map, mem_map]
    cases hu with
    | cons _ hu' =>
      cases hv with
      | cons _ hv' =>
        have hle := length_add_length_le_of_sublist_of_disjoint hu' hv' huv
        simp only [length_cons] at hle hlen; omega
      | cons_cons _ hv' =>
        have hlen' : w'.length = (a :: u).length + v.length := by
          simp only [length_cons] at hlen ⊢; omega
        exact Or.inr ⟨w', mem_shuffles_mpr
          (fun x hxu hxv ↦ huv hxu (mem_cons_of_mem b hxv)) hu' hv' hlen', rfl⟩
    | cons_cons _ hu' =>
      cases hv with
      | cons _ hv' =>
        have hlen' : w'.length = u.length + (b :: v).length := by
          simp only [length_cons] at hlen ⊢; omega
        exact Or.inl ⟨w', mem_shuffles_mpr
          (fun x hxu hxv ↦ huv (mem_cons_of_mem a hxu) hxv) hu' hv' hlen', rfl⟩
      | cons_cons _ _ => exact absurd mem_cons_self (huv mem_cons_self)

/-- When `u` and `v` are disjoint, `w` is a shuffle of `u` and `v` iff `u` and `v` are both
sublists of `w` and `w.length = u.length + v.length`. -/
theorem mem_shuffles_iff {u v : List α} (huv : u.Disjoint v) (w : List α) :
    w ∈ shuffles u v ↔ u <+ w ∧ v <+ w ∧ w.length = u.length + v.length :=
  ⟨fun hw ↦ ⟨sublist_left_of_mem_shuffles hw, sublist_right_of_mem_shuffles hw,
      length_mem_shuffles hw⟩,
    fun ⟨hu, hv, hlen⟩ ↦ mem_shuffles_mpr huv hu hv hlen⟩

/-- Permutation characterization of `shuffles u v` for disjoint words `u` and `v`. -/
theorem mem_shuffles_iff_perm {u v : List α} (huv : u.Disjoint v) (w : List α) :
    w ∈ shuffles u v ↔ u <+ w ∧ v <+ w ∧ w.Perm (u ++ v) :=
  ⟨fun hw ↦ ⟨sublist_left_of_mem_shuffles hw, sublist_right_of_mem_shuffles hw,
      perm_append_of_mem_shuffles hw⟩,
    fun ⟨hu, hv, hp⟩ ↦ (mem_shuffles_iff huv w).mpr
      ⟨hu, hv, hp.length_eq.trans (length_append ..)⟩⟩

/-- When `u` and `v` are disjoint, `shuffles u v` has no duplicate words. -/
theorem nodup_shuffles : ∀ {u v : List α}, u.Disjoint v → (shuffles u v).Nodup
  | [], v, _ => nodup_singleton v
  | a :: u, [], _ => nodup_singleton (a :: u)
  | a :: u, b :: v, huv => by
    rw [shuffles_cons_cons, nodup_append]
    refine ⟨(nodup_shuffles fun x hxu hxv ↦ huv (mem_cons_of_mem a hxu) hxv).map
        (cons_injective (a := a)),
      (nodup_shuffles fun x hxu hxv ↦ huv hxu (mem_cons_of_mem b hxv)).map
        (cons_injective (a := b)), ?_⟩
    intro x hx y hy heq
    simp only [mem_map] at hx hy
    rcases hx with ⟨w₁, _, rfl⟩; rcases hy with ⟨w₂, _, rfl⟩
    exact huv mem_cons_self ((cons.inj heq).1 ▸ mem_cons_self)

/-- Every shuffle of two disjoint duplicate-free words is duplicate-free. -/
theorem nodup_of_mem_shuffles {u v w : List α} (hu : u.Nodup) (hv : v.Nodup)
    (huv : u.Disjoint v) (hw : w ∈ shuffles u v) : w.Nodup :=
  (perm_append_of_mem_shuffles hw).nodup_iff.mpr
    (nodup_append.mpr ⟨hu, hv, fun _ hx _ hy hxy ↦ huv hx (hxy ▸ hy)⟩)

/-- Shuffling is commutative up to list permutation. -/
theorem shuffles_perm_comm : ∀ (u v : List α), (shuffles u v).Perm (shuffles v u)
  | [], v => by rw [shuffles_nil_left, shuffles_nil_right]
  | a :: u, [] => by rw [shuffles_nil_right, shuffles_nil_left]
  | a :: u, b :: v => by
    rw [shuffles_cons_cons, shuffles_cons_cons]
    exact (((shuffles_perm_comm u (b :: v)).map (a :: ·)).append
      ((shuffles_perm_comm (a :: u) v).map (b :: ·))).trans perm_append_comm

/-- Mapping a function over every word in `shuffles u v` yields `shuffles (u.map f) (v.map f)`. -/
theorem shuffles_map {β : Type*} (f : α → β) :
    ∀ (u v : List α), (shuffles u v).map (_root_.List.map f) = shuffles (u.map f) (v.map f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by
    simp only [shuffles_cons_cons, map_cons, map_append]; congr 1
    · rw [map_map, show _root_.List.map f ∘ (a :: ·) = (f a :: ·) ∘ _root_.List.map f from rfl,
        ← map_map, shuffles_map f u (b :: v)]; simp only [map_cons]
    · rw [map_map, show _root_.List.map f ∘ (b :: ·) = (f b :: ·) ∘ _root_.List.map f from rfl,
        ← map_map, shuffles_map f (a :: u) v]; simp only [map_cons]

/-- The number of shuffles of words of lengths `u.length` and `v.length` is
`Nat.choose (u.length + v.length) u.length`. -/
theorem length_shuffles :
    ∀ (u v : List α), (shuffles u v).length = (u.length + v.length).choose u.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: u, b :: v => by
    rw [shuffles_cons_cons, length_append, length_map, length_map,
      length_shuffles u (b :: v), length_shuffles (a :: u) v]
    simp only [length_cons]
    have hc := Nat.choose_succ_succ (u.length + v.length + 1) u.length
    simp only [Nat.succ_eq_add_one] at hc
    rw [show u.length + 1 + (v.length + 1) = u.length + v.length + 1 + 1 by omega,
      show u.length + (v.length + 1) = u.length + v.length + 1 by omega,
      show u.length + 1 + v.length = u.length + v.length + 1 by omega]; omega

/-- When `u` and `v` are disjoint over an alphabet with decidable equality, the finset of
shuffles has cardinality `(u.length + v.length).choose u.length`. -/
theorem card_toFinset_shuffles [DecidableEq α] {u v : List α} (huv : u.Disjoint v) :
    (shuffles u v).toFinset.card = (u.length + v.length).choose u.length := by
  rw [_root_.List.toFinset_card_of_nodup (nodup_shuffles huv), length_shuffles]

end Shuffles

/-! ### 2. Descent, Major Index, Peak, and Exterior Peak Statistics -/

section WordStatistics

variable {α : Type*} [LinearOrder α]

/-- The `0`-indexed descent set `{i | i + 1 < w.length ∧ w[i + 1] < w[i]}` of `w`. -/
@[expose] def descentSet (w : List α) : Finset ℕ :=
  (Finset.range (w.length - 1)).filter fun i ↦ ∃ h : i + 1 < w.length, w[i + 1] < w[i]'(by omega)

theorem descentSet_def (w : List α) :
    descentSet w =
      (Finset.range (w.length - 1)).filter fun i ↦
        ∃ h : i + 1 < w.length, w[i + 1] < w[i]'(by omega) := rfl

/-- Membership in `w.descentSet` holds iff `i + 1 < w.length` and `w[i + 1] < w[i]`. -/
theorem mem_descentSet_iff (w : List α) (i : ℕ) :
    i ∈ descentSet w ↔ ∃ h : i + 1 < w.length, w[i + 1] < w[i]'(by omega) := by
  simp only [descentSet_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h, hlt⟩ ↦ ⟨by omega, ⟨h, hlt⟩⟩⟩

@[simp, grind =] theorem descentSet_nil : descentSet ([] : List α) = ∅ := by
  ext i; simp [mem_descentSet_iff]
@[simp, grind =] theorem descentSet_singleton (a : α) : descentSet [a] = ∅ := by
  ext i; simp only [mem_descentSet_iff, length_singleton, Finset.notMem_empty, iff_false,
    not_exists]
  intro h; omega

/-- Every index in `w.descentSet` satisfies `i + 1 < w.length`. -/
theorem succ_lt_length_of_mem_descentSet {w : List α} {i : ℕ} (hi : i ∈ descentSet w) :
    i + 1 < w.length := ((mem_descentSet_iff w i).mp hi).1

/-- Shifting a descent position under `cons`. -/
theorem succ_mem_descentSet_cons (a : α) (w : List α) (i : ℕ) :
    i + 1 ∈ descentSet (a :: w) ↔ i ∈ descentSet w := by
  simp only [mem_descentSet_iff, length_cons, Nat.add_lt_add_iff_right, getElem_cons_succ]

/-- Position `0` is a descent of `a :: b :: w` iff `b < a`. -/
theorem zero_mem_descentSet_cons_cons (a b : α) (w : List α) :
    0 ∈ descentSet (a :: b :: w) ↔ b < a := by
  simp only [mem_descentSet_iff, length_cons, Nat.zero_add]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

/-- Any strictly monotone map preserves the descent set of a word. -/
theorem descentSet_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : descentSet (w.map f) = descentSet w := by
  ext i; simp only [mem_descentSet_iff, length_map]
  exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h, hf.lt_iff_lt.mp (by simpa only [getElem_map] using hlt)⟩,
    fun ⟨h, hlt⟩ ↦ ⟨h, by simp only [getElem_map]; exact hf hlt⟩⟩

/-- The descent count `|w.descentSet|` of `w`. -/
@[expose] def descentCount (w : List α) : ℕ := (descentSet w).card

theorem descentCount_def (w : List α) : descentCount w = (descentSet w).card := rfl
@[simp, grind =] theorem descentCount_nil : descentCount ([] : List α) = 0 := by
  simp [descentCount_def]
@[simp, grind =] theorem descentCount_singleton (a : α) : descentCount [a] = 0 := by
  simp [descentCount_def]

/-- The descent count of `w` is at most `w.length - 1`. -/
theorem descentCount_le_pred (w : List α) : descentCount w ≤ w.length - 1 := by
  rw [descentCount_def, descentSet_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- Any strictly monotone map preserves the descent count of a word. -/
theorem descentCount_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : descentCount (w.map f) = descentCount w := by
  rw [descentCount_def, descentSet_map_of_strictMono hf, descentCount_def]

/-- The major index `∑ i ∈ w.descentSet, (i + 1)` of `w`, summing `1`-indexed descent
positions. -/
@[expose] def majorIndex (w : List α) : ℕ := ∑ i ∈ descentSet w, (i + 1)

theorem majorIndex_def (w : List α) : majorIndex w = ∑ i ∈ descentSet w, (i + 1) := rfl
@[simp, grind =] theorem majorIndex_nil : majorIndex ([] : List α) = 0 := by simp [majorIndex_def]
@[simp, grind =] theorem majorIndex_singleton (a : α) : majorIndex [a] = 0 := by
  simp [majorIndex_def]

/-- Any strictly monotone map preserves the major index of a word. -/
theorem majorIndex_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : majorIndex (w.map f) = majorIndex w := by
  rw [majorIndex_def, descentSet_map_of_strictMono hf, majorIndex_def]

/-- The `0`-indexed finset `{i < w.length | w.IsPeakAt i}` of peak positions of `w`. -/
@[expose] def peakSet (w : List α) : Finset ℕ := (Finset.range w.length).filter w.IsPeakAt

theorem peakSet_def (w : List α) : peakSet w = (Finset.range w.length).filter w.IsPeakAt := rfl

@[simp, grind =] theorem mem_peakSet_iff (w : List α) (i : ℕ) :
    i ∈ peakSet w ↔ w.IsPeakAt i := by
  simp only [peakSet_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with ⟨_, h2, _⟩; omega, h⟩⟩

@[simp, grind =] theorem peakSet_nil : peakSet ([] : List α) = ∅ := by
  ext i; simp only [mem_peakSet_iff, isPeakAt_def, length_nil, Finset.notMem_empty, iff_false]
  rintro ⟨_, h, _⟩; omega
@[simp, grind =] theorem peakSet_singleton (a : α) : peakSet [a] = ∅ := by
  ext i; simp only [mem_peakSet_iff, isPeakAt_def, length_singleton, Finset.notMem_empty,
    iff_false]; rintro ⟨_, h, _⟩; omega
@[simp, grind =] theorem peakSet_pair (a b : α) : peakSet [a, b] = ∅ := by
  ext i; simp only [mem_peakSet_iff, isPeakAt_def, length_cons, length_nil, Finset.notMem_empty,
    iff_false]; rintro ⟨_, h, _⟩; omega

/-- Position `0` is never in `w.peakSet`. -/
theorem zero_notMem_peakSet (w : List α) : 0 ∉ peakSet w := by simp

/-- In a duplicate-free word, peak positions are precisely positive descent positions not
immediately preceded by another descent. -/
theorem peakSet_eq_filter_descentSet {w : List α} (hw : w.Nodup) :
    peakSet w = (descentSet w).filter fun i ↦ 0 < i ∧ i - 1 ∉ descentSet w := by
  ext i
  simp only [mem_peakSet_iff, isPeakAt_def, Finset.mem_filter, mem_descentSet_iff]
  constructor
  · rintro ⟨h1, h2, hlt1, hlt2⟩
    refine ⟨⟨h2, hlt2⟩, h1, fun ⟨_, hlt⟩ ↦ ?_⟩
    simp only [show (i - 1) + 1 = i by omega] at hlt; exact lt_asymm hlt hlt1
  · rintro ⟨⟨h2, hlt2⟩, h1, hno⟩
    have hi : (i - 1) + 1 = i := Nat.sub_add_cancel h1
    have hle : w[i - 1] ≤ w[i] := not_lt.mp fun hlt ↦
      hno ⟨by omega, by simpa only [hi] using hlt⟩
    have hne : w[i - 1] ≠ w[i] := fun heq ↦ by have := hw.getElem_inj_iff.mp heq; omega
    exact ⟨h1, h2, lt_of_le_of_ne hle hne, hlt2⟩

/-- Equal descent sets on duplicate-free words force equal peak sets. -/
theorem peakSet_eq_of_descentSet_eq {u v : List α} (hu : u.Nodup) (hv : v.Nodup)
    (hdes : descentSet u = descentSet v) : peakSet u = peakSet v := by
  rw [peakSet_eq_filter_descentSet hu, peakSet_eq_filter_descentSet hv, hdes]

/-- Any strictly monotone map preserves `List.IsPeakAt`. -/
theorem isPeakAt_map_iff_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) (i : ℕ) : (w.map f).IsPeakAt i ↔ w.IsPeakAt i := by
  simp only [isPeakAt_def, length_map]
  exact ⟨fun ⟨h1, h2, hlt1, hlt2⟩ ↦
      ⟨h1, h2, hf.lt_iff_lt.mp (by simpa only [getElem_map] using hlt1),
        hf.lt_iff_lt.mp (by simpa only [getElem_map] using hlt2)⟩,
    fun ⟨h1, h2, hlt1, hlt2⟩ ↦
      ⟨h1, h2, by simp only [getElem_map]; exact hf hlt1,
        by simp only [getElem_map]; exact hf hlt2⟩⟩

/-- Any strictly monotone map preserves `PaperLib.List.peakSet`. -/
theorem peakSet_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : peakSet (w.map f) = peakSet w := by
  ext i; simp only [mem_peakSet_iff, isPeakAt_map_iff_of_strictMono hf]

/-- The interior peak count `|w.peakSet|` of `w`. -/
@[expose] def peakCount (w : List α) : ℕ := (peakSet w).card

theorem peakCount_def (w : List α) : peakCount w = (peakSet w).card := rfl
@[simp, grind =] theorem peakCount_nil : peakCount ([] : List α) = 0 := by simp [peakCount_def]
@[simp, grind =] theorem peakCount_singleton (a : α) : peakCount [a] = 0 := by
  simp [peakCount_def]
@[simp, grind =] theorem peakCount_pair (a b : α) : peakCount [a, b] = 0 := by
  simp [peakCount_def]

/-- `w.peakCount` equals the length of `w.peakWord`. -/
theorem peakCount_eq_length_peakWord (w : List α) : peakCount w = w.peakWord.length := by
  rw [peakCount_def, peakWord_def, length_map,
    ← _root_.List.toFinset_card_of_nodup ((nodup_finRange w.length).filter _), eq_comm]
  refine Finset.card_bij (fun i _ ↦ i.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro i hi; simp only [mem_toFinset, mem_filter, mem_finRange, decide_eq_true_eq,
      true_and] at hi
    exact (mem_peakSet_iff w i.val).mpr hi
  · intro k hk; have hk' := (mem_peakSet_iff w k).mp hk
    have hklt : k < w.length := by rcases hk' with ⟨_, h2, _⟩; omega
    refine ⟨⟨k, hklt⟩, ?_, rfl⟩
    simp only [mem_toFinset, mem_filter, mem_finRange, decide_eq_true_eq, true_and]; exact hk'

/-- Any strictly monotone map preserves `PaperLib.List.peakCount`. -/
theorem peakCount_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : peakCount (w.map f) = peakCount w := by
  rw [peakCount_def, peakSet_map_of_strictMono hf, peakCount_def]

/-- Equal descent sets on duplicate-free words force equal peak counts. -/
theorem peakCount_eq_of_descentSet_eq {u v : List α} (hu : u.Nodup) (hv : v.Nodup)
    (hdes : descentSet u = descentSet v) : peakCount u = peakCount v := by
  rw [peakCount_def, peakSet_eq_of_descentSet_eq hu hv hdes, peakCount_def]

/-- The exterior peak count of `w`, defined as the peak count of `⊥ :: w.map WithBot.some ++ [⊥]`
in `WithBot α`. -/
@[expose] def extPeakCount (w : List α) : ℕ := peakCount (⊥ :: w.map WithBot.some ++ [⊥])

theorem extPeakCount_def (w : List α) :
    extPeakCount w = peakCount (⊥ :: w.map WithBot.some ++ [⊥]) := rfl

@[simp, grind =] theorem extPeakCount_nil : extPeakCount ([] : List α) = 0 := by
  rw [extPeakCount_def, map_nil, cons_append, nil_append, peakCount_pair]

@[simp, grind =] theorem extPeakCount_singleton (a : α) : extPeakCount [a] = 1 := by
  rw [extPeakCount_def, peakCount_def]
  have hset : peakSet (⊥ :: [a].map WithBot.some ++ [⊥]) = {1} := by
    ext i; simp only [mem_peakSet_iff, isPeakAt_def, Finset.mem_singleton, map_cons, map_nil,
      cons_append, nil_append, length_cons, length_nil]
    constructor
    · rintro ⟨h1, h2, _⟩; omega
    · rintro rfl; exact ⟨by decide, by decide, WithBot.bot_lt_coe a, WithBot.bot_lt_coe a⟩
  rw [hset, Finset.card_singleton]

private def withBotLift {α β : Type*} (f : α → β) : WithBot α → WithBot β
  | ⊥ => ⊥ | (a : α) => WithBot.some (f a)

private lemma strictMono_withBotLift {β : Type*} [LinearOrder β]
    {f : α → β} (hf : StrictMono f) : StrictMono (withBotLift f) := by
  intro x y hxy; cases x <;> cases y
  · exact absurd hxy (lt_irrefl _)
  · exact WithBot.bot_lt_coe _
  · exact absurd hxy (not_lt_of_ge bot_le)
  · exact WithBot.coe_lt_coe.mpr (hf (WithBot.coe_lt_coe.mp hxy))

private def natToWithBot : ℕ → WithBot ℕ | 0 => ⊥ | n + 1 => WithBot.some (n + 1)

private lemma strictMono_natToWithBot : StrictMono natToWithBot := by
  intro x y hxy; cases x <;> cases y <;> try omega
  · exact WithBot.bot_lt_coe _
  · exact WithBot.coe_lt_coe.mpr hxy

private lemma map_natToWithBot_of_pos {w : List ℕ} (hw : ∀ x ∈ w, 0 < x) :
    w.map natToWithBot = w.map WithBot.some := by
  refine map_congr_left fun x hx ↦ ?_
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hw x hx)) with ⟨m, rfl⟩; rfl

/-- Any strictly monotone map preserves `PaperLib.List.extPeakCount`. -/
theorem extPeakCount_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : extPeakCount (w.map f) = extPeakCount w := by
  rw [extPeakCount_def, extPeakCount_def]
  have hmap : ⊥ :: (w.map f).map WithBot.some ++ [⊥] =
      (⊥ :: w.map WithBot.some ++ [⊥]).map (withBotLift f) := by simp [withBotLift, map_map]
  rw [hmap, peakCount_map_of_strictMono (strictMono_withBotLift hf)]

/-- On lists of positive natural numbers, `w.extPeakCount` coincides with
`(0 :: w ++ [0]).peakCount`. -/
theorem extPeakCount_nat_eq {w : List ℕ} (hw : ∀ x ∈ w, 0 < x) :
    extPeakCount w = peakCount (0 :: w ++ [0]) := by
  rw [extPeakCount_def]
  have hmap : (0 :: w ++ [0]).map natToWithBot = ⊥ :: w.map WithBot.some ++ [⊥] := by
    simp only [map_append, map_cons, map_nil, natToWithBot, map_natToWithBot_of_pos hw]
  rw [← hmap, peakCount_map_of_strictMono strictMono_natToWithBot]

end WordStatistics

/-! ### 3. Biruns, Boundary Indicators, and Up-Down Runs -/

section BirunsAndUpDownRuns

variable {α : Type*} [LinearOrder α]

/-- Auxiliary accumulator for `PaperLib.List.birunLengths`: given current monotonicity `inc`
(`true` for strictly increasing, `false` for strictly decreasing), current run length `len`, and
previous element `prev`, computes the remaining birun lengths over the tail. -/
@[expose] def birunLengthsAux (inc : Bool) (len : ℕ) (prev : α) : List α → List ℕ
  | [] => [len]
  | x :: xs =>
    if inc then
      if prev < x then birunLengthsAux true (len + 1) x xs else len :: birunLengthsAux false 2 x xs
    else
      if x < prev then birunLengthsAux false (len + 1) x xs else len :: birunLengthsAux true 2 x xs

/-- The list of maximal monotone run (birun) lengths of `w`, returning `[]` for `[]` and `[1]`
for `[a]`. -/
@[expose] def birunLengths : List α → List ℕ
  | [] => []
  | [_] => [1]
  | a :: b :: t =>
    if a < b then birunLengthsAux true 2 b t else birunLengthsAux false 2 b t

@[simp, grind =] theorem birunLengths_nil : birunLengths ([] : List α) = [] := rfl
@[simp, grind =] theorem birunLengths_singleton (a : α) : birunLengths [a] = [1] := rfl
theorem birunLengths_cons_cons (a b : α) (t : List α) :
    birunLengths (a :: b :: t) =
      if a < b then birunLengthsAux true 2 b t else birunLengthsAux false 2 b t := rfl

private lemma two_le_of_mem_birunLengthsAux :
    ∀ {inc : Bool} {len : ℕ} {prev : α} {xs : List α},
      2 ≤ len → ∀ {t : ℕ}, t ∈ birunLengthsAux inc len prev xs → 2 ≤ t
  | _, _, _, [], hlen, _, ht => by simp only [birunLengthsAux, mem_singleton] at ht; omega
  | true, _, _, _ :: _, hlen, _, ht => by
    simp only [birunLengthsAux, ↓reduceIte] at ht; split_ifs at ht
    · exact two_le_of_mem_birunLengthsAux (by omega) ht
    · rcases mem_cons.mp ht with rfl | ht'
      · exact hlen
      · exact two_le_of_mem_birunLengthsAux (by omega) ht'
  | false, _, _, _ :: _, hlen, _, ht => by
    simp only [birunLengthsAux, Bool.false_eq_true, ↓reduceIte] at ht; split_ifs at ht
    · exact two_le_of_mem_birunLengthsAux (by omega) ht
    · rcases mem_cons.mp ht with rfl | ht'
      · exact hlen
      · exact two_le_of_mem_birunLengthsAux (by omega) ht'

/-- Every birun of a word of length at least `2` has length at least `2`. -/
theorem two_le_of_mem_birunLengths {w : List α} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : t ∈ birunLengths w) : 2 ≤ t := by
  rcases w with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · simp at hw
  · simp at hw
  · rw [birunLengths_cons_cons] at ht; split_ifs at ht <;>
      exact two_le_of_mem_birunLengthsAux (by omega) ht

private lemma birunLengthsAux_ne_nil :
    ∀ (inc : Bool) (len : ℕ) (prev : α) (xs : List α), birunLengthsAux inc len prev xs ≠ []
  | _, _, _, [] => by simp [birunLengthsAux]
  | true, len, prev, x :: xs => by
    simp only [birunLengthsAux, ↓reduceIte]; split_ifs
    · exact birunLengthsAux_ne_nil true (len + 1) x xs
    · simp
  | false, len, prev, x :: xs => by
    simp only [birunLengthsAux, Bool.false_eq_true, ↓reduceIte]; split_ifs
    · exact birunLengthsAux_ne_nil false (len + 1) x xs
    · simp

/-- Any nonempty word has a nonempty list of birun lengths. -/
theorem birunLengths_ne_nil {w : List α} (hw : w ≠ []) : birunLengths w ≠ [] := by
  rcases w with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · exact absurd rfl hw
  · simp
  · rw [birunLengths_cons_cons]; split_ifs <;> exact birunLengthsAux_ne_nil _ 2 b xs

/-- The number of biruns `w.birunLengths.length` of `w`. -/
@[expose] def birunCount (w : List α) : ℕ := (birunLengths w).length

theorem birunCount_def (w : List α) : birunCount w = (birunLengths w).length := rfl
@[simp, grind =] theorem birunCount_nil : birunCount ([] : List α) = 0 := rfl
@[simp, grind =] theorem birunCount_singleton (a : α) : birunCount [a] = 1 := rfl

/-- Any nonempty word has positive birun count. -/
theorem birunCount_pos {w : List α} (hw : w ≠ []) : 0 < birunCount w :=
  _root_.List.length_pos_of_ne_nil (birunLengths_ne_nil hw)

private lemma sum_birunLengthsAux_add_one :
    ∀ (inc : Bool) (len : ℕ) (prev : α) (xs : List α),
      (birunLengthsAux inc len prev xs).sum + 1 =
        len + xs.length + (birunLengthsAux inc len prev xs).length
  | _, _, _, [] => by simp [birunLengthsAux]
  | true, len, prev, x :: xs => by
    simp only [birunLengthsAux, ↓reduceIte, length_cons]; split_ifs
    · have ih := sum_birunLengthsAux_add_one true (len + 1) x xs; omega
    · have ih := sum_birunLengthsAux_add_one false 2 x xs; simp only [sum_cons, length_cons]; omega
  | false, len, prev, x :: xs => by
    simp only [birunLengthsAux, Bool.false_eq_true, ↓reduceIte, length_cons]; split_ifs
    · have ih := sum_birunLengthsAux_add_one false (len + 1) x xs; omega
    · have ih := sum_birunLengthsAux_add_one true 2 x xs; simp only [sum_cons, length_cons]; omega

/-- For every nonempty word `w`, the sum of its birun lengths equals
`w.length + w.birunCount - 1`. -/
theorem sum_birunLengths {w : List α} (hw : w ≠ []) :
    (birunLengths w).sum = w.length + birunCount w - 1 := by
  rcases w with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · exact absurd rfl hw
  · simp
  · rw [birunCount_def, birunLengths_cons_cons]; split_ifs
    · have h := sum_birunLengthsAux_add_one true 2 b xs; simp only [length_cons] at h ⊢; omega
    · have h := sum_birunLengthsAux_add_one false 2 b xs; simp only [length_cons] at h ⊢; omega

/-- Equal `birunLengths` lists force equal word lengths. -/
theorem length_eq_of_birunLengths_eq {u v : List α} (h : birunLengths u = birunLengths v) :
    u.length = v.length := by
  by_cases hu : u = []
  · subst hu; by_cases hv : v = []
    · subst hv; rfl
    · exact absurd h.symm (birunLengths_ne_nil hv)
  · by_cases hv : v = []
    · subst hv; exact absurd h (birunLengths_ne_nil hu)
    · have hsu := sum_birunLengths hu; have hsv := sum_birunLengths hv
      have hcu := birunCount_pos hu; have hlu := length_pos_of_ne_nil hu
      have hlv := length_pos_of_ne_nil hv
      have hbc : birunCount u = birunCount v := congrArg _root_.List.length h
      rw [h, hsv, ← hbc] at hsu; omega

private lemma birunLengthsAux_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) :
    ∀ (inc : Bool) (len : ℕ) (prev : α) (xs : List α),
      birunLengthsAux inc len (f prev) (xs.map f) = birunLengthsAux inc len prev xs
  | _, _, _, [] => rfl
  | true, len, _, x :: xs => by
    simp only [map_cons, birunLengthsAux, ↓reduceIte, hf.lt_iff_lt]; split_ifs
    · exact birunLengthsAux_map_of_strictMono hf true (len + 1) x xs
    · exact congrArg (len :: ·) (birunLengthsAux_map_of_strictMono hf false 2 x xs)
  | false, len, _, x :: xs => by
    simp only [map_cons, birunLengthsAux, Bool.false_eq_true, ↓reduceIte, hf.lt_iff_lt]; split_ifs
    · exact birunLengthsAux_map_of_strictMono hf false (len + 1) x xs
    · exact congrArg (len :: ·) (birunLengthsAux_map_of_strictMono hf true 2 x xs)

/-- Any strictly monotone map preserves `PaperLib.List.birunLengths`. -/
theorem birunLengths_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : birunLengths (w.map f) = birunLengths w := by
  rcases w with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · rfl
  · rfl
  · simp only [map_cons, birunLengths_cons_cons, hf.lt_iff_lt]
    split_ifs <;> exact birunLengthsAux_map_of_strictMono hf _ 2 b xs

/-- Any strictly monotone map preserves `PaperLib.List.birunCount`. -/
theorem birunCount_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : birunCount (w.map f) = birunCount w := by
  rw [birunCount_def, birunLengths_map_of_strictMono hf, birunCount_def]

/-- The up-down run count of `w`, defined as the number of biruns of `⊥ :: w.map WithBot.some`. -/
@[expose] def upDownRunCount (w : List α) : ℕ := birunCount (⊥ :: w.map WithBot.some)

theorem upDownRunCount_def (w : List α) :
    upDownRunCount w = birunCount (⊥ :: w.map WithBot.some) := rfl
@[simp, grind =] theorem upDownRunCount_nil : upDownRunCount ([] : List α) = 1 := rfl
@[simp, grind =] theorem upDownRunCount_singleton (a : α) : upDownRunCount [a] = 1 := by
  rw [upDownRunCount_def, map_cons, map_nil, birunCount_def, birunLengths_cons_cons,
    ite_eq_left (WithBot.bot_lt_coe a)]; rfl

/-- Any strictly monotone map preserves `PaperLib.List.upDownRunCount`. -/
theorem upDownRunCount_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : upDownRunCount (w.map f) = upDownRunCount w := by
  rw [upDownRunCount_def, upDownRunCount_def]
  have hmap : ⊥ :: (w.map f).map WithBot.some =
      (⊥ :: w.map WithBot.some).map (withBotLift f) := by simp [withBotLift, map_map]
  rw [hmap, birunCount_map_of_strictMono (strictMono_withBotLift hf)]

/-- On lists of positive natural numbers, `w.upDownRunCount` equals `(0 :: w).birunCount`. -/
theorem upDownRunCount_nat_eq {w : List ℕ} (hw : ∀ x ∈ w, 0 < x) :
    upDownRunCount w = birunCount (0 :: w) := by
  rw [upDownRunCount_def]
  have hmap : (0 :: w).map natToWithBot = ⊥ :: w.map WithBot.some := by
    simp only [map_cons, natToWithBot, map_natToWithBot_of_pos hw]
  rw [← hmap, birunCount_map_of_strictMono strictMono_natToWithBot]

/-- The left boundary descent indicator `χ⁺(w)`: `1` if `2 ≤ w.length` and `w[1] < w[0]`, and
`0` otherwise. -/
@[expose] def chiPlus (w : List α) : ℕ :=
  if h : 2 ≤ w.length then if w[1] < w[0] then 1 else 0 else 0

/-- The right boundary ascent indicator `χ⁻(w)`: `1` if `2 ≤ w.length` and
`w[w.length - 2] < w[w.length - 1]`, and `0` otherwise. -/
@[expose] def chiMinus (w : List α) : ℕ :=
  if h : 2 ≤ w.length then if w[w.length - 2] < w[w.length - 1] then 1 else 0 else 0

theorem chiPlus_def (w : List α) :
    chiPlus w = if h : 2 ≤ w.length then if w[1] < w[0] then 1 else 0 else 0 := rfl
theorem chiMinus_def (w : List α) :
    chiMinus w =
      if h : 2 ≤ w.length then if w[w.length - 2] < w[w.length - 1] then 1 else 0 else 0 := rfl
@[simp, grind =] theorem chiPlus_nil : chiPlus ([] : List α) = 0 := rfl
@[simp, grind =] theorem chiPlus_singleton (a : α) : chiPlus [a] = 0 := rfl
@[simp, grind =] theorem chiMinus_nil : chiMinus ([] : List α) = 0 := rfl
@[simp, grind =] theorem chiMinus_singleton (a : α) : chiMinus [a] = 0 := rfl
theorem chiPlus_le_one (w : List α) : chiPlus w ≤ 1 := by rw [chiPlus_def]; split_ifs <;> omega
theorem chiMinus_le_one (w : List α) : chiMinus w ≤ 1 := by rw [chiMinus_def]; split_ifs <;> omega
theorem chiPlus_cons_cons (a b : α) (t : List α) :
    chiPlus (a :: b :: t) = if b < a then 1 else 0 := by
  rw [chiPlus_def, dite_eq_left (by simp)]; rfl

/-- `w.chiPlus` is `1` iff `0 ∈ w.descentSet`. -/
theorem chiPlus_eq_ite_zero_mem_descentSet (w : List α) :
    chiPlus w = if 0 ∈ descentSet w then 1 else 0 := by
  rw [chiPlus_def]
  by_cases h2 : 2 ≤ w.length
  · rw [dite_eq_left h2]
    have h0 : 0 ∈ descentSet w ↔ w[1] < w[0] :=
      ⟨fun h ↦ ((mem_descentSet_iff w 0).mp h).2,
        fun h ↦ (mem_descentSet_iff w 0).mpr ⟨by omega, h⟩⟩
    split_ifs with hlt <;> simp_all
  · rw [dite_eq_right h2, ite_eq_right]
    exact fun h0 ↦ h2 (succ_lt_length_of_mem_descentSet h0)

/-- In a duplicate-free word of length at least `2`, `w.chiMinus` is `1` iff
`w.length - 2 ∉ w.descentSet`. -/
theorem chiMinus_eq_ite_mem_descentSet {w : List α} (hw : w.Nodup) (h2 : 2 ≤ w.length) :
    chiMinus w = if w.length - 2 ∈ descentSet w then 0 else 1 := by
  rw [chiMinus_def, dite_eq_left h2]
  have hmem : w.length - 2 ∈ descentSet w ↔ w[w.length - 1] < w[w.length - 2] := by
    rw [mem_descentSet_iff]
    refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hlt ↦ ⟨by omega, ?_⟩⟩
    · simp only [show w.length - 2 + 1 = w.length - 1 by omega] at hlt; exact hlt
    · simp only [show w.length - 2 + 1 = w.length - 1 by omega]; exact hlt
  have hne : w[w.length - 2] ≠ w[w.length - 1] := fun heq ↦ by
    have := hw.getElem_inj_iff.mp heq; omega
  by_cases hlt : w[w.length - 2] < w[w.length - 1]
  · rw [ite_eq_left hlt, ite_eq_right (fun hdes ↦ lt_asymm hlt (hmem.mp hdes))]
  · rw [ite_eq_right hlt, ite_eq_left (hmem.mpr (lt_of_le_of_ne (not_lt.mp hlt) hne.symm))]

/-- Any strictly monotone map preserves `PaperLib.List.chiPlus`. -/
theorem chiPlus_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : chiPlus (w.map f) = chiPlus w := by
  rw [chiPlus_eq_ite_zero_mem_descentSet, chiPlus_eq_ite_zero_mem_descentSet,
    descentSet_map_of_strictMono hf]

/-- Any strictly monotone map preserves `PaperLib.List.chiMinus`. -/
theorem chiMinus_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : chiMinus (w.map f) = chiMinus w := by
  rw [chiMinus_def, chiMinus_def]
  by_cases h2 : 2 ≤ w.length
  · have h2' : 2 ≤ (w.map f).length := by simpa using h2
    rw [dite_eq_left h2', dite_eq_left h2]
    simp only [length_map, getElem_map, hf.lt_iff_lt]
  · have h2' : ¬ 2 ≤ (w.map f).length := by simpa using h2
    rw [dite_eq_right h2', dite_eq_right h2]

omit [LinearOrder α] in
private lemma extWord_getElem (w : List α) {i : ℕ} (hi : i < w.length + 2) :
    (⊥ :: w.map WithBot.some ++ [⊥])[i]'(by simp; omega) =
      if h0 : i = 0 then ⊥
      else if h1 : i - 1 < w.length then WithBot.some w[i - 1]
      else ⊥ := by
  rcases i with _ | j
  · simp
  · by_cases hj : j < w.length
    · have h1 : j + 1 < (⊥ :: w.map WithBot.some).length := by simp; omega
      rw [dite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, dite_eq_left hj,
        getElem_append_left h1]
      simp
    · have hj' : j = w.length := by omega
      subst hj'
      have h1 : (⊥ :: w.map WithBot.some).length ≤ w.length + 1 := by simp
      rw [dite_eq_right (Nat.succ_ne_zero w.length), Nat.add_sub_cancel,
        dite_eq_right (lt_irrefl _), getElem_append_right h1]
      simp

omit [LinearOrder α] in
private lemma extWord_getElem_inner (w : List α) {i : ℕ} (hi0 : 0 < i) (hi1 : i - 1 < w.length) :
    (⊥ :: w.map WithBot.some ++ [⊥])[i]'(by simp; omega) = WithBot.some w[i - 1] := by
  rw [extWord_getElem w (by omega), dite_eq_right (by omega), dite_eq_left hi1]

omit [LinearOrder α] in
private lemma extWord_getElem_last (w : List α) :
    (⊥ :: w.map WithBot.some ++ [⊥])[w.length + 1]'(by simp) = ⊥ := by
  rw [extWord_getElem w (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

private lemma extPeakAt_iff (w : List α) (hw : 2 ≤ w.length) (k : ℕ) :
    (⊥ :: w.map WithBot.some ++ [⊥]).IsPeakAt k ↔
      (k = 1 ∧ w[1] < w[0]) ∨ (k = w.length ∧ w[w.length - 2] < w[w.length - 1]) ∨
        (∃ j : ℕ, k = j + 1 ∧ w.IsPeakAt j) := by
  have h0 : (⊥ :: w.map WithBot.some ++ [⊥])[0]'(by simp) = ⊥ := rfl
  have h1 : (⊥ :: w.map WithBot.some ++ [⊥])[1]'(by simp) = WithBot.some w[0] :=
    extWord_getElem_inner w (by omega) (by omega)
  have h2 : (⊥ :: w.map WithBot.some ++ [⊥])[2]'(by simp; omega) = WithBot.some w[1] :=
    extWord_getElem_inner w (by omega) (by omega)
  rcases k with _ | _ | k
  · simp only [not_isPeakAt_zero, false_iff]
    rintro (⟨h, _⟩ | ⟨hk, _⟩ | ⟨j, hjk, _⟩) <;> omega
  · constructor
    · rintro ⟨_, _, _, hlt2⟩
      rw [h2, h1, WithBot.coe_lt_coe] at hlt2
      exact Or.inl ⟨rfl, hlt2⟩
    · rintro (⟨_, hlt⟩ | ⟨hk, _⟩ | ⟨j, hjk, hj⟩)
      · refine ⟨Nat.one_pos, by simp; omega, ?_, ?_⟩
        · simpa only [Nat.add_sub_cancel, h0, h1] using WithBot.bot_lt_coe w[0]
        · rw [h2, h1, WithBot.coe_lt_coe]; exact hlt
      · omega
      · obtain rfl : j = 0 := by omega
        exact absurd hj (not_isPeakAt_zero w)
  · constructor
    · rintro ⟨_, hlen, hlt1, hlt2⟩
      simp only [length_append, length_cons, length_map, length_nil] at hlen
      have hi1 : (⊥ :: w.map WithBot.some ++ [⊥])[k + 1]'(by simp; omega) = WithBot.some w[k] :=
        extWord_getElem_inner w (by omega) (by omega)
      have hi2 : (⊥ :: w.map WithBot.some ++ [⊥])[k + 2]'(by simp; omega) =
          WithBot.some w[k + 1] := extWord_getElem_inner w (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hlt1
      rw [hi1, hi2, WithBot.coe_lt_coe] at hlt1
      by_cases hk : k + 2 = w.length
      · refine Or.inr (Or.inl ⟨hk, ?_⟩)
        have he1 : w[k]'(by omega) = w[w.length - 2]'(by omega) := getElem_congr_idx (by omega)
        have he2 : w[k + 1]'(by omega) = w[w.length - 1]'(by omega) := getElem_congr_idx (by omega)
        rw [he1, he2] at hlt1; exact hlt1
      · have hi3 : (⊥ :: w.map WithBot.some ++ [⊥])[k + 3]'(by simp; omega) =
            WithBot.some w[k + 2] := extWord_getElem_inner w (by omega) (by omega)
        rw [hi3, hi2, WithBot.coe_lt_coe] at hlt2
        exact Or.inr (Or.inr ⟨k + 1, rfl, Nat.succ_pos k, by omega, hlt1, hlt2⟩)
    · rintro (⟨h1, _⟩ | ⟨hk, hlt⟩ | ⟨j, hjk, hj1, hj2, hlt1, hlt2⟩)
      · omega
      · have hi1 : (⊥ :: w.map WithBot.some ++ [⊥])[k + 1]'(by simp; omega) = WithBot.some w[k] :=
          extWord_getElem_inner w (by omega) (by omega)
        have hi2 : (⊥ :: w.map WithBot.some ++ [⊥])[k + 2]'(by simp; omega) =
            WithBot.some w[k + 1] := extWord_getElem_inner w (by omega) (by omega)
        have hi3 : (⊥ :: w.map WithBot.some ++ [⊥])[k + 3]'(by simp; omega) = ⊥ := by
          simpa only [← hk] using extWord_getElem_last w
        have he1 : w[k]'(by omega) = w[w.length - 2]'(by omega) := getElem_congr_idx (by omega)
        have he2 : w[k + 1]'(by omega) = w[w.length - 1]'(by omega) := getElem_congr_idx (by omega)
        refine ⟨Nat.succ_pos _, by simp; omega, ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]; rw [hi1, hi2, WithBot.coe_lt_coe, he1, he2]; exact hlt
        · rw [hi3, hi2]; exact WithBot.bot_lt_coe _
      · obtain rfl : j = k + 1 := by omega
        have hi1 : (⊥ :: w.map WithBot.some ++ [⊥])[k + 1]'(by simp; omega) = WithBot.some w[k] :=
          extWord_getElem_inner w (by omega) (by omega)
        have hi2 : (⊥ :: w.map WithBot.some ++ [⊥])[k + 2]'(by simp; omega) =
            WithBot.some w[k + 1] := extWord_getElem_inner w (by omega) (by omega)
        have hi3 : (⊥ :: w.map WithBot.some ++ [⊥])[k + 3]'(by simp; omega) =
            WithBot.some w[k + 2] := extWord_getElem_inner w (by omega) (by omega)
        refine ⟨Nat.succ_pos _, by simp; omega, ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]; rw [hi1, hi2, WithBot.coe_lt_coe]; exact hlt1
        · rw [hi3, hi2, WithBot.coe_lt_coe]; exact hlt2

/-- For every word of length at least `2`, `w.extPeakCount = w.peakCount + w.chiPlus + w.chiMinus`.
-/
theorem extPeakCount_eq_of_two_le (w : List α) (hw : 2 ≤ w.length) :
    extPeakCount w = peakCount w + chiPlus w + chiMinus w := by
  let S₁ : Finset ℕ := (peakSet w).image (· + 1)
  let S₂ : Finset ℕ := if w[1] < w[0] then {1} else ∅
  let S₃ : Finset ℕ := if w[w.length - 2] < w[w.length - 1] then {w.length} else ∅
  have hset : peakSet (⊥ :: w.map WithBot.some ++ [⊥]) = S₁ ∪ S₂ ∪ S₃ := by
    ext k; simp only [mem_peakSet_iff, extPeakAt_iff w hw, Finset.mem_union, Finset.mem_image,
      S₁, S₂, S₃]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨j, rfl, hj⟩) <;> [exact Or.inl (Or.inr (by simp [h]));
        exact Or.inr (by simp [h]); exact Or.inl (Or.inl ⟨j, hj, rfl⟩)]
    · rintro ((⟨j, hj, rfl⟩ | h2) | h3)
      · exact Or.inr (Or.inr ⟨j, rfl, hj⟩)
      · split_ifs at h2 with hlt <;> [exact Or.inl ⟨(Finset.mem_singleton.mp h2), hlt⟩; simp at h2]
      · split_ifs at h3 with hlt <;>
          [exact Or.inr (Or.inl ⟨(Finset.mem_singleton.mp h3), hlt⟩); simp at h3]
  have hd12 : _root_.Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rcases Finset.mem_image.mp hk1 with ⟨j, hj, rfl⟩
    rcases (mem_peakSet_iff w j).mp hj with ⟨hj1, _⟩
    dsimp [S₂] at hk2; split_ifs at hk2 <;> [exact absurd (Finset.mem_singleton.mp hk2) (by omega);
      simp at hk2]
  have hd123 : _root_.Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]; intro k hk12 hk3
    dsimp [S₃] at hk3; split_ifs at hk3
    · rw [Finset.mem_singleton] at hk3; subst hk3
      rcases Finset.mem_union.mp hk12 with hk1 | hk2
      · rcases Finset.mem_image.mp hk1 with ⟨j, hj, _⟩
        rcases (mem_peakSet_iff w j).mp hj with ⟨_, hj2, _⟩; omega
      · dsimp [S₂] at hk2; split_ifs at hk2 <;>
          [exact absurd (Finset.mem_singleton.mp hk2) (by omega); simp at hk2]
    · simp at hk3
  rw [extPeakCount_def, peakCount_def, hset, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12, Finset.card_image_of_injective _ Nat.succ_injective]
  have hc2 : S₂.card = chiPlus w := by
    rw [chiPlus_def, dite_eq_left hw]; dsimp [S₂]; split_ifs <;> simp
  have hc3 : S₃.card = chiMinus w := by
    rw [chiMinus_def, dite_eq_left hw]; dsimp [S₃]; split_ifs <;> simp
  rw [← peakCount_def, hc2, hc3]

/-- Equal descent sets force equal `chiPlus`. -/
theorem chiPlus_eq_of_descentSet_eq {u v : List α} (hdes : descentSet u = descentSet v) :
    chiPlus u = chiPlus v := by
  rw [chiPlus_eq_ite_zero_mem_descentSet, chiPlus_eq_ite_zero_mem_descentSet, hdes]

/-- Equal descent sets and lengths on duplicate-free words force equal `chiMinus`. -/
theorem chiMinus_eq_of_descentSet_eq {u v : List α} (hu : u.Nodup) (hv : v.Nodup)
    (hlen : u.length = v.length) (hdes : descentSet u = descentSet v) :
    chiMinus u = chiMinus v := by
  by_cases h2 : 2 ≤ u.length
  · rw [chiMinus_eq_ite_mem_descentSet hu h2, chiMinus_eq_ite_mem_descentSet hv (hlen ▸ h2),
      hlen, hdes]
  · rw [chiMinus_def, chiMinus_def, dite_eq_right h2, dite_eq_right (hlen ▸ h2)]

/-- Equal descent sets and lengths on duplicate-free words force equal exterior peak counts. -/
theorem extPeakCount_eq_of_descentSet_eq {u v : List α} (hu : u.Nodup) (hv : v.Nodup)
    (hlen : u.length = v.length) (hdes : descentSet u = descentSet v) :
    extPeakCount u = extPeakCount v := by
  by_cases h2 : 2 ≤ u.length
  · rw [extPeakCount_eq_of_two_le u h2, extPeakCount_eq_of_two_le v (hlen ▸ h2),
      peakCount_eq_of_descentSet_eq hu hv hdes, chiPlus_eq_of_descentSet_eq hdes,
      chiMinus_eq_of_descentSet_eq hu hv hlen hdes]
  · rcases u with _ | ⟨a, _ | ⟨b, _⟩⟩
    · rcases v with _ | _ <;> simp_all
    · rcases v with _ | ⟨c, _ | _⟩ <;> simp_all
    · simp at h2

/-! #### Boolean-flag bridge for biruns, peaks, descents, and up-down runs -/

private def descFlags : List α → List Bool
  | [] => []
  | [_] => []
  | a :: b :: t => decide (b < a) :: descFlags (b :: t)

private lemma length_descFlags : ∀ w : List α, (descFlags w).length = w.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: t => by simp only [descFlags, length_cons, length_descFlags (b :: t)]; omega

private lemma descFlags_ne_nil {w : List α} (hw : 2 ≤ w.length) : descFlags w ≠ [] := by
  intro h
  have hlen := congrArg _root_.List.length h
  rw [length_descFlags, length_nil] at hlen; omega

private lemma descFlags_eq_map_range :
    ∀ w : List α,
      descFlags w = (_root_.List.range (w.length - 1)).map (fun i ↦ decide (i ∈ descentSet w))
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := descFlags_eq_map_range (b :: t)
    simp only [descFlags, length_cons, Nat.add_sub_cancel]
    rw [show t.length + 1 = 1 + t.length by omega, _root_.List.range_add, _root_.List.range_one,
      _root_.List.map_append, _root_.List.map_singleton, _root_.List.singleton_append]
    congr 1
    · simp [zero_mem_descentSet_cons_cons]
    · simp only [ih, length_cons, Nat.add_sub_cancel, _root_.List.map_map, Function.comp_def,
        Nat.add_comm 1, succ_mem_descentSet_cons]

private lemma descFlags_eq_of_descentSet_eq {u v : List α} (hlen : u.length = v.length)
    (hdes : descentSet u = descentSet v) : descFlags u = descFlags v := by
  rw [descFlags_eq_map_range, descFlags_eq_map_range, hlen, hdes]

private lemma descentSet_eq_of_descFlags_eq {u v : List α} (h : descFlags u = descFlags v) :
    descentSet u = descentSet v := by
  have hlen : u.length - 1 = v.length - 1 := by rw [← length_descFlags u, ← length_descFlags v, h]
  ext i; by_cases hi : i < u.length - 1
  · have hi' : i < v.length - 1 := hlen ▸ hi
    have hget := congrArg (fun l : List Bool ↦ l[i]?) h
    rw [descFlags_eq_map_range, descFlags_eq_map_range,
      getElem?_eq_getElem (by simpa using hi), getElem?_eq_getElem (by simpa using hi')] at hget
    simp only [getElem_map, getElem_range, Option.some.injEq, decide_eq_decide] at hget; exact hget
  · constructor <;> intro hm <;> exact absurd (succ_lt_length_of_mem_descentSet hm) (by omega)

private lemma count_true_descFlags (w : List α) : (descFlags w).count true = descentCount w := by
  rw [descFlags_eq_map_range, descentCount_def, _root_.List.count_eq_length_filter]
  have hcard :
      (((_root_.List.range (w.length - 1)).map
          (fun i ↦ decide (i ∈ descentSet w))).filter (fun b ↦ b == true)).length =
        ((_root_.List.range (w.length - 1)).filter (fun i ↦ decide (i ∈ descentSet w))).length := by
    rw [_root_.List.filter_map]; simp [Function.comp_def]
  rw [hcard,
    ← _root_.List.toFinset_card_of_nodup ((_root_.List.nodup_range (n := w.length - 1)).filter _)]
  have hflt : ((_root_.List.range (w.length - 1)).filter
      (fun i ↦ decide (i ∈ descentSet w))).toFinset = descentSet w := by
    ext i; simp only [mem_toFinset, mem_filter, mem_range, decide_eq_true_eq]
    exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨by have := succ_lt_length_of_mem_descentSet hm; omega, hm⟩⟩
  rw [hflt]

private lemma getLast_descFlags {w : List α} (hw : w.Nodup) (h2 : 2 ≤ w.length) :
    ((descFlags w).getLast (descFlags_ne_nil h2)).toNat + chiMinus w = 1 := by
  have hne := descFlags_ne_nil h2
  have hi : w.length - 2 < (descFlags w).length := by rw [length_descFlags]; omega
  have hget := congrArg (fun l : List Bool ↦ l[w.length - 2]?) (descFlags_eq_map_range w)
  have hi' : w.length - 2 < ((_root_.List.range (w.length - 1)).map
      (fun i ↦ decide (i ∈ descentSet w))).length := by simp; omega
  rw [getElem?_eq_getElem hi, getElem?_eq_getElem hi'] at hget
  simp only [getElem_map, getElem_range, Option.some.injEq] at hget
  have hlast : (descFlags w).getLast hne = (descFlags w)[w.length - 2]'hi := by
    rw [getLast_eq_getElem]; exact getElem_congr_idx (by rw [length_descFlags]; omega)
  rw [hlast, hget, chiMinus_eq_ite_mem_descentSet hw h2]
  by_cases hm : w.length - 2 ∈ descentSet w <;> simp [hm]

private def boolRunLengthsAux (cur : Bool) (len : ℕ) : List Bool → List ℕ
  | [] => [len]
  | b :: bs =>
    if b = cur then boolRunLengthsAux cur (len + 1) bs else len :: boolRunLengthsAux b 2 bs

private lemma birunLengthsAux_eq_boolRunLengthsAux :
    ∀ (cur : Bool) (len : ℕ) (prev : α) (xs : List α), (prev :: xs).Nodup →
      birunLengthsAux (!cur) len prev xs = boolRunLengthsAux cur len (descFlags (prev :: xs))
  | _, _, _, [], _ => rfl
  | false, len, prev, x :: xs, hnd => by
    have hne : prev ≠ x := fun h ↦ (nodup_cons.mp hnd).1 (h ▸ mem_cons_self)
    have ih := birunLengthsAux_eq_boolRunLengthsAux false (len + 1) x xs (nodup_cons.mp hnd).2
    have ih' := birunLengthsAux_eq_boolRunLengthsAux true 2 x xs (nodup_cons.mp hnd).2
    simp only [Bool.not_false, Bool.not_true] at ih ih' ⊢
    simp only [birunLengthsAux, ↓reduceIte, descFlags, boolRunLengthsAux]
    by_cases hlt : prev < x
    · simp [hlt, lt_asymm hlt, ih]
    · simp [hlt, lt_of_le_of_ne (not_lt.mp hlt) hne.symm, ih']
  | true, len, prev, x :: xs, hnd => by
    have ih := birunLengthsAux_eq_boolRunLengthsAux true (len + 1) x xs (nodup_cons.mp hnd).2
    have ih' := birunLengthsAux_eq_boolRunLengthsAux false 2 x xs (nodup_cons.mp hnd).2
    simp only [Bool.not_true, Bool.not_false] at ih ih' ⊢
    simp only [birunLengthsAux, Bool.false_eq_true, ↓reduceIte, descFlags, boolRunLengthsAux]
    by_cases hlt : x < prev <;> simp [hlt, ih, ih']

private lemma birunLengths_eq_boolRunLengthsAux {a b : α} {t : List α}
    (hnd : (a :: b :: t).Nodup) :
    birunLengths (a :: b :: t) =
      boolRunLengthsAux (decide (b < a)) 2 (descFlags (b :: t)) := by
  have hne : a ≠ b := fun h ↦ (nodup_cons.mp hnd).1 (h ▸ mem_cons_self)
  have hnd' : (b :: t).Nodup := (nodup_cons.mp hnd).2
  rw [birunLengths_cons_cons]
  by_cases hlt : a < b
  · simpa [hlt, lt_asymm hlt] using birunLengthsAux_eq_boolRunLengthsAux false 2 b t hnd'
  · simpa [hlt, lt_of_le_of_ne (not_lt.mp hlt) hne.symm] using
      birunLengthsAux_eq_boolRunLengthsAux true 2 b t hnd'

omit [LinearOrder α] in
private lemma nodup_withBot_cons {w : List α} (hw : w.Nodup) :
    (⊥ :: w.map WithBot.some).Nodup :=
  nodup_cons.mpr ⟨by simp, hw.map (fun _ _ h ↦ WithBot.coe_injective h)⟩

private lemma birunLengths_withBot_cons {w : List α} (hw : w.Nodup) (hne : w ≠ []) :
    birunLengths (⊥ :: w.map WithBot.some) = boolRunLengthsAux false 2 (descFlags w) := by
  rcases w with _ | ⟨a, t⟩
  · exact absurd rfl hne
  · have hnd := nodup_withBot_cons hw
    rw [map_cons, birunLengths_cons_cons, ite_eq_left (WithBot.bot_lt_coe a)]
    have h1 := birunLengthsAux_eq_boolRunLengthsAux false 2 (WithBot.some a) (t.map WithBot.some)
      (nodup_cons.mp hnd).2
    simp only [Bool.not_false] at h1
    have hflags : ∀ (x : α) (xs : List α),
        descFlags (WithBot.some x :: xs.map WithBot.some) = descFlags (x :: xs) := by
      intro x xs; induction xs generalizing x with
      | nil => rfl
      | cons y ys ih => simp only [map_cons, descFlags, WithBot.coe_lt_coe]; congr 1; exact ih y
    rw [h1, hflags]

private lemma boolRunLengthsAux_ne_nil :
    ∀ (cur : Bool) (len : ℕ) (bs : List Bool), boolRunLengthsAux cur len bs ≠ []
  | _, _, [] => by simp [boolRunLengthsAux]
  | cur, len, b :: bs => by
    simp only [boolRunLengthsAux]; split_ifs
    · exact boolRunLengthsAux_ne_nil cur (len + 1) bs
    · simp

private lemma head_le_of_mem_boolRunLengthsAux :
    ∀ {cur : Bool} {len : ℕ} {bs : List Bool},
      len ≤ (boolRunLengthsAux cur len bs).head (boolRunLengthsAux_ne_nil cur len bs)
  | _, _, [] => le_rfl
  | cur, len, b :: bs => by
    simp only [boolRunLengthsAux]; split_ifs
    · exact Nat.le_trans (Nat.le_succ _) head_le_of_mem_boolRunLengthsAux
    · exact le_rfl

private lemma boolRunLengthsAux_inj :
    ∀ {bs₁ bs₂ : List Bool} {cur : Bool} {len : ℕ},
      boolRunLengthsAux cur len bs₁ = boolRunLengthsAux cur len bs₂ → bs₁ = bs₂
  | [], [], _, _, _ => rfl
  | [], b :: bs₂, cur, len, h => by
    simp only [boolRunLengthsAux] at h; split_ifs at h with hb
    · have hh := congrArg (fun l : List ℕ ↦ l.head?) h
      have hge := head_le_of_mem_boolRunLengthsAux (cur := cur) (len := len + 1) (bs := bs₂)
      rw [head?_cons, head?_eq_some_head (boolRunLengthsAux_ne_nil _ _ _),
        Option.some.injEq] at hh; omega
    · have hl := congrArg _root_.List.length h
      have hp := length_pos_of_ne_nil (boolRunLengthsAux_ne_nil b 2 bs₂)
      simp only [length_cons, length_nil] at hl; omega
  | _ :: _, [], _, _, h => (boolRunLengthsAux_inj h.symm).symm
  | a :: bs₁, b :: bs₂, cur, len, h => by
    simp only [boolRunLengthsAux] at h; split_ifs at h with ha hb hb
    · rw [ha, hb]; exact congrArg (cur :: ·) (boolRunLengthsAux_inj h)
    · have hh := congrArg (fun l : List ℕ ↦ l.head?) h
      have hge := head_le_of_mem_boolRunLengthsAux (cur := cur) (len := len + 1) (bs := bs₁)
      rw [head?_eq_some_head (boolRunLengthsAux_ne_nil _ _ _), head?_cons,
        Option.some.injEq] at hh; omega
    · have hh := congrArg (fun l : List ℕ ↦ l.head?) h
      have hge := head_le_of_mem_boolRunLengthsAux (cur := cur) (len := len + 1) (bs := bs₂)
      rw [head?_cons, head?_eq_some_head (boolRunLengthsAux_ne_nil _ _ _),
        Option.some.injEq] at hh; omega
    · have htl := congrArg _root_.List.tail h
      simp only [tail_cons] at htl
      rw [Bool.eq_not_of_ne ha, Bool.eq_not_of_ne hb] at htl ⊢
      exact congrArg ((!cur) :: ·) (boolRunLengthsAux_inj htl)

private def falseTrueCount (prev : Bool) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if !prev && b then 1 else 0) + falseTrueCount b bs

private lemma length_boolRunLengthsAux_add_getLast :
    ∀ (cur : Bool) (len : ℕ) (bs : List Bool),
      (boolRunLengthsAux cur len bs).length + ((cur :: bs).getLast (cons_ne_nil _ _)).toNat =
        2 * falseTrueCount cur bs + cur.toNat + 1
  | cur, _, [] => by cases cur <;> simp [boolRunLengthsAux, falseTrueCount]
  | cur, len, b :: bs => by
    simp only [boolRunLengthsAux, falseTrueCount]
    by_cases hb : b = cur
    · subst hb
      have ih := length_boolRunLengthsAux_add_getLast b (len + 1) bs
      simp only [↓reduceIte, getLast_cons (cons_ne_nil _ _)] at ih ⊢; cases b <;> simp_all
    · have ih := length_boolRunLengthsAux_add_getLast b 2 bs
      simp only [hb, ↓reduceIte, length_cons, getLast_cons (cons_ne_nil _ _)] at ih ⊢
      cases cur <;> cases b <;> simp_all <;> omega

private lemma peakCount_cons_cons_cons (a b c : α) (t : List α) :
    peakCount (a :: b :: c :: t) =
      (if a < b ∧ c < b then 1 else 0) + peakCount (b :: c :: t) := by
  let S : Finset ℕ := if a < b ∧ c < b then {1} else ∅
  have hset : peakSet (a :: b :: c :: t) = S ∪ (peakSet (b :: c :: t)).image (· + 1) := by
    ext i; simp only [mem_peakSet_iff, isPeakAt_def, Finset.mem_union, Finset.mem_image, S]
    constructor
    · rintro ⟨h1, h2, hlt1, hlt2⟩
      by_cases hi1 : i = 1
      · subst hi1; have h1' : a < b := hlt1; have h2' : c < b := hlt2; left; simp [h1', h2']
      · right; refine ⟨i - 1, ⟨by omega, by simp only [length_cons] at h2 ⊢; omega, ?_, ?_⟩,
          by omega⟩ <;> (rcases i with _ | _ | k; omega; omega; assumption)
    · rintro (hiS | ⟨j, ⟨hj1, hj2, hlt1, hlt2⟩, rfl⟩)
      · split_ifs at hiS with hp
        · rw [Finset.mem_singleton] at hiS; subst hiS; exact ⟨by omega, by simp, hp.1, hp.2⟩
        · simp at hiS
      · refine ⟨by omega, by simp only [length_cons] at hj2 ⊢; omega, ?_, hlt2⟩
        rcases j with _ | k <;> [omega; exact hlt1]
  have hdisj : _root_.Disjoint S ((peakSet (b :: c :: t)).image (· + 1)) := by
    rw [Finset.disjoint_left]; intro i hiS hiImg
    rcases Finset.mem_image.mp hiImg with ⟨j, hj, rfl⟩
    rcases (mem_peakSet_iff (b :: c :: t) j).mp hj with ⟨hj1, _⟩
    dsimp [S] at hiS; split_ifs at hiS
    · rw [Finset.mem_singleton] at hiS; omega
    · simp at hiS
  rw [peakCount_def, hset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Nat.succ_injective, ← peakCount_def]
  have hS : S.card = if a < b ∧ c < b then 1 else 0 := by dsimp [S]; split_ifs <;> simp
  rw [hS]

private lemma falseTrueCount_descFlags :
    ∀ (a b : α) (t : List α), (a :: b :: t).Nodup →
      falseTrueCount (decide (b < a)) (descFlags (b :: t)) = peakCount (a :: b :: t)
  | _, _, [], _ => by simp [descFlags, falseTrueCount]
  | a, b, c :: t, hnd => by
    have hne : a ≠ b := fun h ↦ (nodup_cons.mp hnd).1 (h ▸ mem_cons_self)
    have ih := falseTrueCount_descFlags b c t (nodup_cons.mp hnd).2
    rw [descFlags, falseTrueCount, ih, peakCount_cons_cons_cons]
    by_cases hab : a < b
    · have hba : ¬ b < a := lt_asymm hab; by_cases hcb : c < b <;> simp [hab, hba, hcb]
    · simp [hab, lt_of_le_of_ne (not_lt.mp hab) hne.symm]

private lemma sum_fin_congr {β : Type*} [AddCommMonoid β] {l₁ l₂ : List ℕ}
    (h : l₁ = l₂) (f : ℕ → ℕ → β) :
    (∑ i : Fin l₁.length, f i.val l₁[i]) = ∑ i : Fin l₂.length, f i.val l₂[i] := by subst h; rfl

private lemma sum_fin_singleton {β : Type*} [AddCommMonoid β] {a : ℕ} (f : ℕ → ℕ → β) :
    (∑ i : Fin [a].length, f i.val [a][i]) = f 0 a := Fin.sum_univ_one _

private lemma sum_fin_cons {β : Type*} [AddCommMonoid β] {a : ℕ} {l : List ℕ} (f : ℕ → ℕ → β) :
    (∑ i : Fin (a :: l).length, f i.val (a :: l)[i]) =
      f 0 a + ∑ j : Fin l.length, f (j.val + 1) l[j] := Fin.sum_univ_succ _

private lemma neg_one_pow_eq_of_mod_two {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : ℤ) ^ m = (-1 : ℤ) ^ n := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have _hm : (k + k) % 2 = 0 := by omega
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩; simp [pow_mul]
  · have _hm : (2 * k + 1) % 2 = 1 := by omega
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩; simp [pow_add, pow_mul]

private lemma sum_boolRunLengthsAux_parity :
    ∀ (cur : Bool) (len : ℕ) (bs : List Bool), 1 ≤ len →
      (if cur then len - 1 else 0) + bs.count true =
        ∑ i : Fin (boolRunLengthsAux cur len bs).length,
          if (i.val + cur.toNat) % 2 = 1 then (boolRunLengthsAux cur len bs)[i] - 1 else 0
  | false, len, [], _ => by
    rw [sum_fin_congr (show boolRunLengthsAux false len [] = [len] from rfl)
        (fun i v ↦ if (i + false.toNat) % 2 = 1 then v - 1 else 0),
      sum_fin_singleton (fun i v ↦ if (i + false.toNat) % 2 = 1 then v - 1 else 0)]; simp
  | true, len, [], _ => by
    rw [sum_fin_congr (show boolRunLengthsAux true len [] = [len] from rfl)
        (fun i v ↦ if (i + true.toNat) % 2 = 1 then v - 1 else 0),
      sum_fin_singleton (fun i v ↦ if (i + true.toNat) % 2 = 1 then v - 1 else 0)]; simp
  | cur, len, b :: bs, _ => by
    by_cases hb : b = cur
    · subst hb
      have hdef : boolRunLengthsAux b len (b :: bs) = boolRunLengthsAux b (len + 1) bs := by
        simp [boolRunLengthsAux]
      rw [sum_fin_congr hdef (fun i v ↦ if (i + b.toNat) % 2 = 1 then v - 1 else 0),
        ← sum_boolRunLengthsAux_parity b (len + 1) bs (by omega), count_cons]
      cases b <;> simp; omega
    · have hdef : boolRunLengthsAux cur len (b :: bs) = len :: boolRunLengthsAux b 2 bs := by
        simp [boolRunLengthsAux, hb]
      rw [sum_fin_congr hdef (fun i v ↦ if (i + cur.toNat) % 2 = 1 then v - 1 else 0),
        sum_fin_cons (fun i v ↦ if (i + cur.toNat) % 2 = 1 then v - 1 else 0)]
      have hsum :
          (∑ j : Fin (boolRunLengthsAux b 2 bs).length,
            if (j.val + 1 + cur.toNat) % 2 = 1
            then (boolRunLengthsAux b 2 bs)[j] - 1 else 0) =
            ∑ j : Fin (boolRunLengthsAux b 2 bs).length,
              if (j.val + b.toNat) % 2 = 1 then (boolRunLengthsAux b 2 bs)[j] - 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmod : (j.val + 1 + cur.toNat) % 2 = (j.val + b.toNat) % 2 := by
          cases cur <;> cases b <;> simp_all; omega
        rw [hmod]
      rw [hsum, ← sum_boolRunLengthsAux_parity b 2 bs (by omega), count_cons]
      cases cur <;> cases b <;> simp_all; omega

private lemma alt_sum_boolRunLengthsAux :
    ∀ (cur : Bool) (len : ℕ) (bs : List Bool), 1 ≤ len →
      2 * ((if cur then (len : ℤ) - 1 else 0) + (bs.count true : ℤ)) -
          (((len : ℤ) - 1) + (bs.length : ℤ)) =
        ∑ i : Fin (boolRunLengthsAux cur len bs).length,
          (-1 : ℤ) ^ (i.val + cur.toNat + 1) * (((boolRunLengthsAux cur len bs)[i] : ℤ) - 1)
  | false, len, [], _ => by
    rw [sum_fin_congr (show boolRunLengthsAux false len [] = [len] from rfl)
        (fun i v ↦ (-1 : ℤ) ^ (i + false.toNat + 1) * ((v : ℤ) - 1)),
      sum_fin_singleton (fun i v ↦ (-1 : ℤ) ^ (i + false.toNat + 1) * ((v : ℤ) - 1))]; simp
  | true, len, [], _ => by
    rw [sum_fin_congr (show boolRunLengthsAux true len [] = [len] from rfl)
        (fun i v ↦ (-1 : ℤ) ^ (i + true.toNat + 1) * ((v : ℤ) - 1)),
      sum_fin_singleton (fun i v ↦ (-1 : ℤ) ^ (i + true.toNat + 1) * ((v : ℤ) - 1))]; simp; ring
  | cur, len, b :: bs, _ => by
    by_cases hb : b = cur
    · subst hb
      have hdef : boolRunLengthsAux b len (b :: bs) = boolRunLengthsAux b (len + 1) bs := by
        simp [boolRunLengthsAux]
      rw [sum_fin_congr hdef (fun i v ↦ (-1 : ℤ) ^ (i + b.toNat + 1) * ((v : ℤ) - 1)),
        ← alt_sum_boolRunLengthsAux b (len + 1) bs (by omega), count_cons, length_cons]
      cases b <;> simp
    · have hdef : boolRunLengthsAux cur len (b :: bs) = len :: boolRunLengthsAux b 2 bs := by
        simp [boolRunLengthsAux, hb]
      rw [sum_fin_congr hdef (fun i v ↦ (-1 : ℤ) ^ (i + cur.toNat + 1) * ((v : ℤ) - 1)),
        sum_fin_cons (fun i v ↦ (-1 : ℤ) ^ (i + cur.toNat + 1) * ((v : ℤ) - 1))]
      have hsum :
          (∑ j : Fin (boolRunLengthsAux b 2 bs).length,
            (-1 : ℤ) ^ (j.val + 1 + cur.toNat + 1) *
              (((boolRunLengthsAux b 2 bs)[j] : ℤ) - 1)) =
            ∑ j : Fin (boolRunLengthsAux b 2 bs).length,
              (-1 : ℤ) ^ (j.val + b.toNat + 1) * (((boolRunLengthsAux b 2 bs)[j] : ℤ) - 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpar : (j.val + 1 + cur.toNat + 1) % 2 = (j.val + b.toNat + 1) % 2 := by
          cases cur <;> cases b <;> simp_all; omega
        rw [neg_one_pow_eq_of_mod_two hpar]
      rw [hsum, ← alt_sum_boolRunLengthsAux b 2 bs (by omega), count_cons, length_cons]
      cases cur <;> cases b
      · simp at hb
      · simp; ring
      · simp; ring
      · simp at hb

/-- Equal descent sets and lengths on duplicate-free words force identical birun length lists. -/
theorem birunLengths_eq_of_descentSet_eq {u v : List α} (hu : u.Nodup) (hv : v.Nodup)
    (hlen : u.length = v.length) (hdes : descentSet u = descentSet v) :
    birunLengths u = birunLengths v := by
  rcases u with _ | ⟨a, _ | ⟨b, us⟩⟩
  · have hv0 : v = [] := length_eq_zero_iff.mp hlen.symm; subst hv0; rfl
  · have hv1 : v.length = 1 := hlen.symm
    rcases v with _ | ⟨c, _ | ⟨d, vs⟩⟩ <;> simp at hv1 ⊢
  · rcases v with _ | ⟨c, _ | ⟨d, vs⟩⟩
    · simp at hlen
    · simp at hlen
    · rw [birunLengths_eq_boolRunLengthsAux hu, birunLengths_eq_boolRunLengthsAux hv]
      have hflag := descFlags_eq_of_descentSet_eq hlen hdes
      simp only [descFlags, cons.injEq] at hflag; rw [hflag.1, hflag.2]

/-- Equal descent sets and lengths on duplicate-free words force equal birun counts. -/
theorem birunCount_eq_of_descentSet_eq {u v : List α} (hu : u.Nodup) (hv : v.Nodup)
    (hlen : u.length = v.length) (hdes : descentSet u = descentSet v) :
    birunCount u = birunCount v := by
  rw [birunCount_def, birunLengths_eq_of_descentSet_eq hu hv hlen hdes, birunCount_def]

/-- Equal descent sets and lengths on duplicate-free words force equal up-down run counts. -/
theorem upDownRunCount_eq_of_descentSet_eq {u v : List α} (hu : u.Nodup) (hv : v.Nodup)
    (hlen : u.length = v.length) (hdes : descentSet u = descentSet v) :
    upDownRunCount u = upDownRunCount v := by
  by_cases hu0 : u = []
  · subst hu0; have hv0 : v = [] := length_eq_zero_iff.mp hlen.symm; subst hv0; rfl
  · have hv0 : v ≠ [] := fun h ↦ hu0 (length_eq_zero_iff.mp (by rw [hlen, h]; rfl))
    rw [upDownRunCount_def, upDownRunCount_def, birunCount_def, birunCount_def,
      birunLengths_withBot_cons hu hu0, birunLengths_withBot_cons hv hv0,
      descFlags_eq_of_descentSet_eq hlen hdes]

/-- Duplicate-free words with the same birun length list and the same `chiPlus` have the same
descent set (note `u.length = v.length` follows automatically from `u.birunLengths = v.birunLengths`
via `PaperLib.List.length_eq_of_birunLengths_eq`). -/
theorem descentSet_eq_of_birunLengths_eq {u v : List α} (hu : u.Nodup) (hv : v.Nodup)
    (hchi : chiPlus u = chiPlus v) (hbir : birunLengths u = birunLengths v) :
    descentSet u = descentSet v := by
  have hlen : u.length = v.length := length_eq_of_birunLengths_eq hbir
  rcases u with _ | ⟨a, _ | ⟨b, us⟩⟩
  · have hv0 : v = [] := length_eq_zero_iff.mp hlen.symm; subst hv0; rfl
  · have hv1 : v.length = 1 := hlen.symm
    rcases v with _ | ⟨c, _ | ⟨d, vs⟩⟩ <;> simp at hv1 ⊢
  · rcases v with _ | ⟨c, _ | ⟨d, vs⟩⟩
    · simp at hlen
    · simp at hlen
    · rw [birunLengths_eq_boolRunLengthsAux hu, birunLengths_eq_boolRunLengthsAux hv] at hbir
      rw [chiPlus_cons_cons, chiPlus_cons_cons] at hchi
      have hb : decide (b < a) = decide (d < c) := by
        by_cases hba : b < a <;> by_cases hdc : d < c <;> simp [hba, hdc] at hchi ⊢
      rw [hb] at hbir
      exact descentSet_eq_of_descFlags_eq (by simp [descFlags, hb, boolRunLengthsAux_inj hbir])

/-- Characterization of `(u.descentSet = v.descentSet ∧ u.length = v.length)` via
`(u.birunLengths = v.birunLengths ∧ u.chiPlus = v.chiPlus)` on duplicate-free words. -/
theorem descentSet_and_length_eq_iff_birunLengths_and_chiPlus_eq {u v : List α}
    (hu : u.Nodup) (hv : v.Nodup) :
    (descentSet u = descentSet v ∧ u.length = v.length) ↔
      (birunLengths u = birunLengths v ∧ chiPlus u = chiPlus v) :=
  ⟨fun ⟨hdes, hlen⟩ ↦
      ⟨birunLengths_eq_of_descentSet_eq hu hv hlen hdes, chiPlus_eq_of_descentSet_eq hdes⟩,
    fun ⟨hbir, hchi⟩ ↦
      ⟨descentSet_eq_of_birunLengths_eq hu hv hchi hbir, length_eq_of_birunLengths_eq hbir⟩⟩

/-- For a duplicate-free word of length at least `2`,
`u.upDownRunCount = 2 * u.peakCount + 2 * u.chiPlus + u.chiMinus`. -/
theorem upDownRunCount_eq_of_two_le {u : List α} (hu : u.Nodup) (h2 : 2 ≤ u.length) :
    upDownRunCount u = 2 * peakCount u + 2 * chiPlus u + chiMinus u := by
  rcases u with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h2
  · simp at h2
  · rw [upDownRunCount_def, birunCount_def, birunLengths_withBot_cons hu (cons_ne_nil _ _)]
    have hlen := length_boolRunLengthsAux_add_getLast false 2 (descFlags (a :: b :: t))
    have hlast := getLast_descFlags hu h2
    have hft : falseTrueCount false (descFlags (a :: b :: t)) =
        peakCount (a :: b :: t) + chiPlus (a :: b :: t) := by
      rw [descFlags, falseTrueCount, falseTrueCount_descFlags a b t hu, chiPlus_cons_cons]
      by_cases hba : b < a <;> simp [hba, Nat.add_comm]
    rw [getLast_cons (descFlags_ne_nil h2), hft] at hlen
    simp only [Bool.toNat_false] at hlen; omega

/-- For any nonempty duplicate-free word `u`, `u.upDownRunCount = u.birunCount + u.chiPlus`. -/
theorem upDownRunCount_eq_birunCount_add_chiPlus {u : List α} (hu : u.Nodup) (hne : u ≠ []) :
    upDownRunCount u = birunCount u + chiPlus u := by
  rcases u with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd rfl hne
  · simp
  · have h2 : 2 ≤ (a :: b :: t).length := by simp
    have hlen := length_boolRunLengthsAux_add_getLast (decide (b < a)) 2 (descFlags (b :: t))
    have hft := falseTrueCount_descFlags a b t hu
    have hlast := getLast_descFlags hu h2; have hud := upDownRunCount_eq_of_two_le hu h2
    have hbir : birunCount (a :: b :: t) =
        (boolRunLengthsAux (decide (b < a)) 2 (descFlags (b :: t))).length := by
      rw [birunCount_def, birunLengths_eq_boolRunLengthsAux hu]
    have hgl : (decide (b < a) :: descFlags (b :: t)).getLast (cons_ne_nil _ _) =
        (descFlags (a :: b :: t)).getLast (descFlags_ne_nil h2) := rfl
    have hchi : (decide (b < a)).toNat = chiPlus (a :: b :: t) := by
      rw [chiPlus_cons_cons]; by_cases hba : b < a <;> simp [hba]
    rw [← hbir, hgl, hft, hchi] at hlen; omega

/-- For a duplicate-free word of length at least `2`,
`2 * u.peakCount + u.chiPlus + u.chiMinus = u.birunCount`. -/
theorem two_mul_peakCount_add_chiPlus_add_chiMinus {u : List α} (hu : u.Nodup)
    (h2 : 2 ≤ u.length) : 2 * peakCount u + chiPlus u + chiMinus u = birunCount u := by
  have h1 := upDownRunCount_eq_of_two_le hu h2
  have h2' := upDownRunCount_eq_birunCount_add_chiPlus hu
    (fun h ↦ by rw [h, length_nil] at h2; omega)
  omega

/-- Peak count expressed in terms of birun count and boundary indicators `chiPlus`, `chiMinus`
for duplicate-free words of length at least `2`. -/
theorem peakCount_eq_birunCount {u : List α} (hu : u.Nodup) (h2 : 2 ≤ u.length) :
    peakCount u = (birunCount u - chiPlus u - chiMinus u) / 2 := by
  have h := two_mul_peakCount_add_chiPlus_add_chiMinus hu h2; omega

/-- Descent count of a duplicate-free word as the sum of `(t - 1)` over descending biruns. -/
theorem descentCount_eq_sum_birunLengths {u : List α} (hu : u.Nodup) :
    descentCount u =
      ∑ i : Fin (birunLengths u).length,
        if (i.val + chiPlus u) % 2 = 1 then (birunLengths u)[i] - 1 else 0 := by
  rcases u with _ | ⟨a, _ | ⟨b, t⟩⟩
  · rw [descentCount_nil, sum_fin_congr (birunLengths_nil)
        (fun i v ↦ if (i + chiPlus ([] : List α)) % 2 = 1 then v - 1 else 0)]; simp
  · rw [descentCount_singleton, sum_fin_congr (birunLengths_singleton a)
        (fun i v ↦ if (i + chiPlus [a]) % 2 = 1 then v - 1 else 0),
      sum_fin_singleton (fun i v ↦ if (i + chiPlus [a]) % 2 = 1 then v - 1 else 0)]; simp
  · have hpar := sum_boolRunLengthsAux_parity (decide (b < a)) 2 (descFlags (b :: t)) (by omega)
    have hbir := birunLengths_eq_boolRunLengthsAux hu
    have hchi : (decide (b < a)).toNat = chiPlus (a :: b :: t) := by
      rw [chiPlus_cons_cons]; by_cases hba : b < a <;> simp [hba]
    have hcnt : descentCount (a :: b :: t) =
        (if decide (b < a) then 2 - 1 else 0) + (descFlags (b :: t)).count true := by
      rw [← count_true_descFlags (a :: b :: t), descFlags, count_cons]
      by_cases hba : b < a <;> simp [hba, Nat.add_comm]
    rw [hcnt, hpar, ← hchi]
    exact sum_fin_congr hbir.symm
      (fun i v ↦ if (i + (decide (b < a)).toNat) % 2 = 1 then v - 1 else 0)

/-- Signed alternating sum identity relating `2 * u.descentCount - (u.length - 1)` to the
alternating sum of `(t - 1)` over `u.birunLengths` for any nonempty duplicate-free word `u`. -/
theorem two_mul_descentCount_sub_eq_alt_sum {u : List α} (hu : u.Nodup) (hne : u ≠ []) :
    (2 * descentCount u : ℤ) - ((u.length : ℤ) - 1) =
      ∑ i : Fin (birunLengths u).length,
        (-1 : ℤ) ^ (i.val + chiPlus u + 1) * (((birunLengths u)[i] : ℤ) - 1) := by
  rcases u with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd rfl hne
  · rw [descentCount_singleton, length_singleton, sum_fin_congr (birunLengths_singleton a)
        (fun i v ↦ (-1 : ℤ) ^ (i + chiPlus [a] + 1) * ((v : ℤ) - 1)),
      sum_fin_singleton (fun i v ↦ (-1 : ℤ) ^ (i + chiPlus [a] + 1) * ((v : ℤ) - 1))]; simp
  · have halt := alt_sum_boolRunLengthsAux (decide (b < a)) 2 (descFlags (b :: t)) (by omega)
    have hbir := birunLengths_eq_boolRunLengthsAux hu
    have hchi : (decide (b < a)).toNat = chiPlus (a :: b :: t) := by
      rw [chiPlus_cons_cons]; by_cases hba : b < a <;> simp [hba]
    have hcnt : (descentCount (a :: b :: t) : ℤ) =
        (if decide (b < a) then ((2 : ℕ) : ℤ) - 1 else 0) +
          ((descFlags (b :: t)).count true : ℤ) := by
      have h0 : descentCount (a :: b :: t) =
          (if decide (b < a) then 1 else 0) + (descFlags (b :: t)).count true := by
        rw [← count_true_descFlags (a :: b :: t), descFlags, count_cons]
        by_cases hba : b < a <;> simp [hba, Nat.add_comm]
      rw [h0]; split_ifs <;> norm_num
    have hlen : ((a :: b :: t).length : ℤ) - 1 =
        (((2 : ℕ) : ℤ) - 1) + ((descFlags (b :: t)).length : ℤ) := by
      rw [length_descFlags]; simp only [length_cons]; omega
    rw [hcnt, hlen, halt, ← hchi]
    exact sum_fin_congr hbir.symm
      (fun i v ↦ (-1 : ℤ) ^ (i + (decide (b < a)).toNat + 1) * ((v : ℤ) - 1))

end BirunsAndUpDownRuns

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

-- Concrete shuffle evaluation on `[3, 1]` and `[2, 4]` with positive and negative checks.
example :
    shuffles ([3, 1] : List ℕ) [2, 4] =
      [[3, 1, 2, 4], [3, 2, 1, 4], [3, 2, 4, 1], [2, 3, 1, 4], [2, 3, 4, 1], [2, 4, 3, 1]] ∧
      [3, 2, 1, 4] ∈ shuffles ([3, 1] : List ℕ) [2, 4] ∧
      [1, 3, 2, 4] ∉ shuffles ([3, 1] : List ℕ) [2, 4] := by decide

-- Concrete evaluation of biruns, up-down runs, descents, peaks, and boundary indicators.
example :
    birunLengths ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = [3, 4, 2] ∧
      birunCount ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = 3 ∧
      upDownRunCount ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = 4 ∧
      descentSet ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = {0, 1, 5} ∧
      descentCount ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = 3 ∧
      majorIndex ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = 9 ∧
      peakSet ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = {5} ∧
      peakCount ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = 1 ∧
      extPeakCount ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = 2 ∧
      chiPlus ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = 1 ∧
      chiMinus ([6, 5, 3, 4, 7, 9, 2] : List ℕ) = 0 ∧
      descentSet ([1, 2, 3] : List ℕ) = ∅ := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide,
    ?_, by decide, by decide, by decide⟩
  · rw [upDownRunCount_nat_eq (by decide)]; decide
  · rw [extPeakCount_nat_eq (by decide)]; decide

-- Sharpness witnesses for `chiPlus` and `Nodup`.
example :
    (birunLengths ([1, 2] : List ℕ) = birunLengths ([2, 1] : List ℕ) ∧
      chiPlus ([1, 2] : List ℕ) ≠ chiPlus ([2, 1] : List ℕ) ∧
      descentSet ([1, 2] : List ℕ) ≠ descentSet ([2, 1] : List ℕ)) ∧
    (descentSet ([1, 1, 2] : List ℕ) = descentSet ([1, 2, 3] : List ℕ) ∧
      birunLengths ([1, 1, 2] : List ℕ) ≠ birunLengths ([1, 2, 3] : List ℕ)) ∧
    (birunLengths ([1, 2, 2] : List ℕ) = birunLengths ([1, 3, 2] : List ℕ) ∧
      chiPlus ([1, 2, 2] : List ℕ) = chiPlus ([1, 3, 2] : List ℕ) ∧
      descentSet ([1, 2, 2] : List ℕ) ≠ descentSet ([1, 3, 2] : List ℕ)) := by decide

end Witnesses

end PaperLib.List
