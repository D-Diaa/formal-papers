module

public import PaperLib.Combinatorics.Young.KnuthEquivalence

/-!
# Tableau Readings and Knuth's Equivalence Theorem

This module defines the French row reading (`List.rowReading`) and column reading
(`List.colReading`) of a tableau represented as a list of rows (`List.IsTableauRows`), proves
that Schensted insertion recovers `T` from both `T.rowReading` and `T.colReading`, and establishes
**Knuth's theorem**:
`FreeMonoid.knuthCon α u v ↔ (robinsonSchensted u.toList).1 = (robinsonSchensted v.toList).1`.

## Main declarations

* `List.rowReading`, `List.rowReading_def`, `List.colAt`, `List.colAt_def`, `List.colReading`,
  `List.colReading_def`: French row reading (rows read top-to-bottom, left-to-right) and column
  reading (columns read left-to-right, top-to-bottom).
* `List.IsTableauRows.rowInsertWord_rowReading`, `List.IsTableauRows.robinsonSchensted_rowReading`,
  `List.IsTableauRows.rowInsertWord_colReading`, `List.IsTableauRows.robinsonSchensted_colReading`:
  Schensted insertion recovers any valid tableau from its row reading and from its column reading.
* `FreeMonoid.KnuthRel.knuthCon_rowReading_append_singleton`,
  `FreeMonoid.KnuthRel.knuthCon_rowReading_robinsonSchensted`,
  `FreeMonoid.KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq`,
  `FreeMonoid.KnuthRel.knuthCon_rowReading_colReading`: **Knuth's theorem** characterizing Knuth
  equivalence by equality of Schensted insertion tableaux, and Knuth equivalence of row and column
  readings.
* `List.IsTableauRows.rowReading_perm_flatten`, `List.IsTableauRows.colReading_perm_flatten`,
  `List.IsTableauRows.rowReading_eq_iff`, `List.IsTableauRows.colReading_eq_iff`,
  `List.IsTableauRows.knuthCon_rowReading_iff`, `List.IsTableauRows.knuthCon_colReading_iff`:
  permutation conservation and normal-form uniqueness of row and column readings.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and its
  Applications 90, Cambridge University Press (2002), Chapter 5.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Chapters 1--2.
-/

public section

universe u

open List TauCeti FreeMonoid
open KnuthRel

/-! ### 1. Row and Column Readings of Tableaux -/

namespace List

section Readings

variable {α : Type u}

/-- The French **row reading** of a tableau `T : List (List α)` (whose rows are ordered bottom-to-
top): concatenating rows from top to bottom (`T.reverse.flatten`). -/
@[expose] def rowReading (T : List (List α)) : List α :=
  T.reverse.flatten

/-- Definitional unfolding of `List.rowReading`. -/
theorem rowReading_def (T : List (List α)) : T.rowReading = T.reverse.flatten := rfl

/-- The row reading of the empty tableau is the empty word. -/
@[simp]
theorem rowReading_nil : ([] : List (List α)).rowReading = [] := rfl

/-- The row reading of `r :: T` appends `r` to the row reading of `T`. -/
@[simp]
theorem rowReading_cons (r : List α) (T : List (List α)) :
    (r :: T).rowReading = T.rowReading ++ r := by
  simp [rowReading]

/-- The row reading of `T` is a permutation of `T.flatten`. -/
theorem rowReading_perm_flatten (T : List (List α)) : T.rowReading.Perm T.flatten := by
  induction T with
  | nil => simp
  | cons r T ih =>
    simp only [rowReading_cons, flatten_cons]
    exact (ih.append_right r).trans perm_append_comm

/-- The `j`-th column of a tableau `T : List (List α)`, read from top to bottom. -/
@[expose] def colAt (T : List (List α)) (j : ℕ) : List α :=
  T.reverse.filterMap (·[j]?)

/-- Definitional unfolding of `List.colAt`. -/
theorem colAt_def (T : List (List α)) (j : ℕ) : T.colAt j = T.reverse.filterMap (·[j]?) := rfl

/-- Any column of the empty tableau is empty. -/
@[simp]
theorem colAt_nil (j : ℕ) : ([] : List (List α)).colAt j = [] := rfl

/-- The French **column reading** of a tableau `T : List (List α)`: reading columns from left to
right, each column top-to-bottom. -/
@[expose] def colReading (T : List (List α)) : List α :=
  (List.range (T.headD []).length).flatMap (colAt T)

/-- Definitional unfolding of `List.colReading`. -/
theorem colReading_def (T : List (List α)) :
    T.colReading = (List.range (T.headD []).length).flatMap (colAt T) := rfl

/-- The column reading of the empty tableau is the empty word. -/
@[simp]
theorem colReading_nil : ([] : List (List α)).colReading = [] := rfl

end Readings

/-! ### 2. Recovering a Tableau from Its Row Reading -/

section RowReadingRecovery

variable {α : Type u} [LinearOrder α]

private lemma isRowAbove_drop {q s : List α} (hqs : q.IsRowAbove s) (k : ℕ) :
    (q.drop k).IsRowAbove (s.drop k) := by
  refine ⟨by simpa using Nat.sub_le_sub_right hqs.length_le k, fun j hu hl => ?_⟩
  simp only [length_drop] at hu hl
  rw [getElem_drop, getElem_drop]
  exact hqs.getElem_lt (k + j) (by omega) (by omega)

private lemma rowInsertWord_prefix_step {T'' : List (List α)}
    {p q b s : List α} (hpq : (p ++ q).SortedLE) (hqs : q.IsRowAbove s) :
    rowInsertWord ((p ++ s) :: rowInsertWord T'' b) q =
      (p ++ q) :: rowInsertWord T'' (b ++ s) := by
  induction q generalizing p b s with
  | nil =>
    have hs : s = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hqs.length_le)
    subst hs
    simp
  | cons x q' ih =>
    have hpx : ∀ z ∈ p, z ≤ x := fun z hz =>
      (List.sortedLE_append.mp hpq).2.2 z hz x (by simp)
    have hpx' : (p ++ [x]).SortedLE := by
      have hp : p.SortedLE := (List.sortedLE_append.mp hpq).1
      exact List.sortedLE_append.mpr
        ⟨hp, List.sortedLE_cons.mpr ⟨by simp, List.sortedLE_nil⟩, by simpa using hpx⟩
    have hpxq' : ((p ++ [x]) ++ q').SortedLE := by simpa [List.append_assoc] using hpq
    cases s with
    | nil =>
      have hbump : rowBump x p = (p ++ [x], none) := rowBump_of_forall_le x p hpx
      have hins : rowInsert x (p :: rowInsertWord T'' b) =
          (p ++ [x]) :: rowInsertWord T'' b := by
        rw [rowInsert_cons_of_eq_none _ (congrArg Prod.snd hbump), hbump]
      rw [List.append_nil] at ⊢
      rw [rowInsertWord_cons, hins]
      simpa [List.append_assoc] using ih (b := b) hpxq' (isRowAbove_nil q')
    | cons y s' =>
      have hxy : x < y := hqs.getElem_lt 0 (by simp) (by simp)
      have hbump : rowBump x (p ++ y :: s') = (p ++ [x] ++ s', some y) := by
        rw [rowBump_append x p (y :: s') hpx, rowBump_cons_of_lt s' hxy]
        simp [List.append_assoc]
      have hins : rowInsert x ((p ++ y :: s') :: rowInsertWord T'' b) =
          ((p ++ [x]) ++ s') :: rowInsertWord T'' (b ++ [y]) := by
        rw [rowInsert_cons_of_eq_some _ (congrArg Prod.snd hbump), hbump, rowInsertWord_append]
        simp [List.append_assoc]
      rw [rowInsertWord_cons, hins]
      have hqs' : q'.IsRowAbove s' := by simpa using isRowAbove_drop hqs 1
      simpa [List.append_assoc] using ih (b := b ++ [y]) hpxq' hqs'

private lemma rowInsertWord_row_above : ∀ (T : List (List α)), T.IsTableauRows →
    ∀ r : List α, (r :: T).IsTableauRows → rowInsertWord T r = r :: T
  | [], _, r, hrT => by
    have hrne : r ≠ [] := (isTableauRows_cons.mp hrT).1
    have hr : r.SortedLE := (isTableauRows_cons.mp hrT).2.1
    clear hrT
    induction r using List.reverseRecOn with
    | nil => exact absurd rfl hrne
    | append_singleton r' x ih =>
      have hr' : r'.SortedLE := (List.sortedLE_append.mp hr).1
      have hrx : ∀ z ∈ r', z ≤ x := fun z hz => (List.sortedLE_append.mp hr).2.2 z hz x (by simp)
      cases r' with
      | nil => simp [rowInsert_nil]
      | cons a r'' =>
        rw [rowInsertWord_append, ih (List.cons_ne_nil a r'') hr', rowInsertWord_cons,
          rowInsertWord_nil, rowInsert_of_forall_le (by simpa using hrx), appendToRow_zero_cons]
  | r' :: T'', hT', r, hrT => by
    obtain ⟨_, hr, habove, _⟩ := isTableauRows_cons.mp hrT
    have hrec : rowInsertWord T'' r' = r' :: T'' := rowInsertWord_row_above T'' hT'.tail r' hT'
    simpa [hrec] using rowInsertWord_prefix_step (T'' := T'') (p := []) (q := r) (b := [])
      (s := r') hr habove

/-- Iterated row insertion starting from the empty tableau recovers `T` from `T.rowReading`. -/
theorem IsTableauRows.rowInsertWord_rowReading {T : List (List α)} (hT : T.IsTableauRows) :
    rowInsertWord [] T.rowReading = T := by
  induction T with
  | nil => simp
  | cons r T ih =>
    rw [rowReading_cons, rowInsertWord_append, ih hT.tail]
    exact rowInsertWord_row_above T hT.tail r hT

/-- Applying `TauCeti.robinsonSchensted` to `T.rowReading` yields insertion tableau `T`. -/
theorem IsTableauRows.robinsonSchensted_rowReading {T : List (List α)} (hT : T.IsTableauRows) :
    (robinsonSchensted T.rowReading).1 = T := by
  rw [← rowInsertWord_nil_eq_robinsonSchensted, hT.rowInsertWord_rowReading]

end RowReadingRecovery

end List

/-! ### 3. Knuth's Equivalence Theorem -/

namespace FreeMonoid.KnuthRel

section KnuthTheorem

variable {α : Type u} [LinearOrder α]

private lemma knuthCon_move_y_left_before (before : List α) {x y : α}
    (hb_sorted : before.SortedLE) (hb_le : ∀ z ∈ before, z ≤ x) (hxy : x < y) :
    knuthCon α (FreeMonoid.ofList (before ++ [y, x]))
      (FreeMonoid.ofList ([y] ++ before ++ [x])) := by
  induction before using List.reverseRecOn generalizing x with
  | nil => exact (knuthCon α).refl _
  | append_singleton b' a ih =>
    have hb'_sorted : b'.SortedLE := (List.sortedLE_append.mp hb_sorted).1
    have hb'_le : ∀ z ∈ b', z ≤ a := fun z hz =>
      (List.sortedLE_append.mp hb_sorted).2.2 z hz a (by simp)
    have ha : a ≤ x := hb_le a (by simp)
    have hstep1 : knuthCon α (FreeMonoid.ofList ((b' ++ [a]) ++ [y, x]))
        (FreeMonoid.ofList (b' ++ [y, a, x])) := by
      have hrel : KnuthRel α (FreeMonoid.ofList [a, y, x]) (FreeMonoid.ofList [y, a, x]) := by
        simpa [FreeMonoid.ofList, mul_assoc] using KnuthRel.xzy ha hxy
      simpa [List.append_assoc, FreeMonoid.ofList_append] using
        (knuthCon α).mul ((knuthCon α).refl (FreeMonoid.ofList b')) hrel.to_knuthCon
    have hay : a < y := ha.trans_lt hxy
    have hstep2 : knuthCon α (FreeMonoid.ofList (b' ++ [y, a, x]))
        (FreeMonoid.ofList (([y] ++ b') ++ [a, x])) := by
      have ih' := ih hb'_sorted hb'_le hay
      have hmul := (knuthCon α).mul ih' ((knuthCon α).refl (FreeMonoid.ofList [x]))
      simpa [List.append_assoc, FreeMonoid.ofList_append, mul_assoc] using hmul
    exact (knuthCon α).trans hstep1 (by simpa [List.append_assoc] using hstep2)

private lemma knuthCon_move_x_left_after (after : List α) {x y : α}
    (ha_sorted : (y :: after).SortedLE) (hxy : x < y) :
    knuthCon α (FreeMonoid.ofList (y :: after ++ [x]))
      (FreeMonoid.ofList ([y, x] ++ after)) := by
  induction after using List.reverseRecOn with
  | nil => exact (knuthCon α).refl _
  | append_singleton a' c ih =>
    have ha'_sorted : (y :: a').SortedLE := by
      rw [show y :: (a' ++ [c]) = (y :: a') ++ [c] by simp] at ha_sorted
      exact (List.sortedLE_append.mp ha_sorted).1
    cases a' using List.reverseRecOn with
    | nil =>
      have hyc : y ≤ c := (List.sortedLE_cons.mp ha_sorted).1 c (by simp)
      have hrel : KnuthRel α (FreeMonoid.ofList [y, x, c]) (FreeMonoid.ofList [y, c, x]) := by
        simpa [FreeMonoid.ofList, mul_assoc] using KnuthRel.yxz hxy hyc
      exact (knuthCon α).symm hrel.to_knuthCon
    | append_singleton a'' d =>
      have hd_mem : d ∈ (a'' ++ [d]) ++ [c] := by simp
      have hyd : y ≤ d := (List.sortedLE_cons.mp ha_sorted).1 d hd_mem
      have hxd : x < d := hxy.trans_le hyd
      have hdc : d ≤ c := by
        have htail := (List.sortedLE_cons.mp ha_sorted).2
        exact (List.sortedLE_append.mp htail).2.2 d (by simp) c (by simp)
      have hstep1 : knuthCon α (FreeMonoid.ofList (y :: ((a'' ++ [d]) ++ [c]) ++ [x]))
          (FreeMonoid.ofList ((y :: (a'' ++ [d])) ++ [x, c])) := by
        have hrel : KnuthRel α (FreeMonoid.ofList [d, x, c]) (FreeMonoid.ofList [d, c, x]) := by
          simpa [FreeMonoid.ofList, mul_assoc] using KnuthRel.yxz hxd hdc
        have hmul := (knuthCon α).mul
          ((knuthCon α).refl (FreeMonoid.ofList (y :: a''))) ((knuthCon α).symm hrel.to_knuthCon)
        simpa [List.append_assoc, FreeMonoid.ofList_append, mul_assoc] using hmul
      have hstep2 : knuthCon α (FreeMonoid.ofList ((y :: (a'' ++ [d])) ++ [x, c]))
          (FreeMonoid.ofList ([y, x] ++ ((a'' ++ [d]) ++ [c]))) := by
        have ih' := ih ha'_sorted
        have hmul := (knuthCon α).mul ih' ((knuthCon α).refl (FreeMonoid.ofList [c]))
        simpa [List.append_assoc, FreeMonoid.ofList_append, mul_assoc] using hmul
      exact (knuthCon α).trans hstep1 hstep2

private lemma knuthCon_row_append_singleton {r : List α} (hr : r.SortedLE) (x : α) :
    knuthCon α (FreeMonoid.ofList (r ++ [x]))
      (FreeMonoid.ofList ((rowBump x r).2.toList ++ (rowBump x r).1)) := by
  cases h : (rowBump x r).2 with
  | none =>
    have hle := (rowBump_snd_eq_none_iff x r).mp h
    rw [rowBump_of_forall_le x r hle]
    simp [(knuthCon α).refl]
  | some y =>
    obtain ⟨before, after, rfl, hout, hbx, hxy⟩ :=
      (rowBump_eq_some_iff x y r (rowBump x r).1).mp (Prod.ext rfl h)
    rw [hout]
    simp only [Option.toList_some, List.cons_append, List.nil_append]
    have hya_sorted : (y :: after).SortedLE := (List.sortedLE_append.mp hr).2.1
    have hbefore_sorted : before.SortedLE := (List.sortedLE_append.mp hr).1
    have h1 := (knuthCon α).mul ((knuthCon α).refl (FreeMonoid.ofList before))
      (knuthCon_move_x_left_after after hya_sorted hxy)
    have h2 := (knuthCon α).mul (knuthCon_move_y_left_before before hbefore_sorted hbx hxy)
      ((knuthCon α).refl (FreeMonoid.ofList after))
    have h1' : knuthCon α (FreeMonoid.ofList ((before ++ y :: after) ++ [x]))
        (FreeMonoid.ofList ((before ++ [y, x]) ++ after)) := by
      simpa [List.append_assoc, FreeMonoid.ofList_append] using h1
    have h2' : knuthCon α (FreeMonoid.ofList ((before ++ [y, x]) ++ after))
        (FreeMonoid.ofList (y :: (before ++ x :: after))) := by
      simpa [List.append_assoc, FreeMonoid.ofList_append, mul_assoc] using h2
    exact (knuthCon α).trans h1' h2'

/-- Appending a letter `x` to the row reading of a tableau `T` is Knuth-equivalent to the row
reading of `rowInsert x T`. -/
theorem knuthCon_rowReading_append_singleton {T : List (List α)} (hT : T.IsTableauRows)
    (x : α) :
    knuthCon α (FreeMonoid.ofList (T.rowReading ++ [x]))
      (FreeMonoid.ofList (rowInsert x T).rowReading) := by
  induction T generalizing x with
  | nil => simp [rowInsert_nil, (knuthCon α).refl]
  | cons r T ih =>
    have hr : r.SortedLE := hT.sortedLE r List.mem_cons_self
    have hstep1 : knuthCon α (FreeMonoid.ofList ((T.rowReading ++ r) ++ [x]))
        (FreeMonoid.ofList (T.rowReading ++ ((rowBump x r).2.toList ++ (rowBump x r).1))) := by
      have hmul := (knuthCon α).mul ((knuthCon α).refl (FreeMonoid.ofList T.rowReading))
        (knuthCon_row_append_singleton hr x)
      simpa [List.append_assoc, FreeMonoid.ofList_append] using hmul
    rw [rowReading_cons]
    cases hb : (rowBump x r).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none T hb, rowReading_cons]
      simpa [hb, List.append_assoc] using hstep1
    | some y =>
      rw [rowInsert_cons_of_eq_some T hb, rowReading_cons]
      have hstep2 : knuthCon α
          (FreeMonoid.ofList (T.rowReading ++ ([y] ++ (rowBump x r).1)))
          (FreeMonoid.ofList ((rowInsert y T).rowReading ++ (rowBump x r).1)) := by
        have hmul := (knuthCon α).mul (ih hT.tail y)
          ((knuthCon α).refl (FreeMonoid.ofList (rowBump x r).1))
        simpa [List.append_assoc, FreeMonoid.ofList_append, mul_assoc] using hmul
      exact (knuthCon α).trans (by simpa [hb] using hstep1) hstep2

/-- Every word `u : FreeMonoid α` is Knuth-equivalent to the row reading of its Schensted
insertion tableau. -/
theorem knuthCon_rowReading_robinsonSchensted (u : FreeMonoid α) :
    knuthCon α u (FreeMonoid.ofList (robinsonSchensted u.toList).1.rowReading) := by
  rcases u with ⟨l⟩
  induction l using List.reverseRecOn with
  | nil => simp [robinsonSchensted_nil, (knuthCon α).refl]
  | append_singleton l x ih =>
    have hmul : knuthCon α (FreeMonoid.ofList (l ++ [x]))
        (FreeMonoid.ofList ((robinsonSchensted l).1.rowReading ++ [x])) := by
      have h := (knuthCon α).mul ih ((knuthCon α).refl (FreeMonoid.ofList [x]))
      simpa [FreeMonoid.ofList_append] using h
    have hstep := knuthCon_rowReading_append_singleton
      (isTableauRows_robinsonSchensted_fst l) x
    rw [robinsonSchensted_append_singleton]
    exact (knuthCon α).trans hmul hstep

/-- **Knuth's theorem**: two words over a linearly ordered alphabet are Knuth-equivalent if and
only if they have the same Schensted insertion tableau. -/
theorem knuthCon_iff_robinsonSchensted_fst_eq {u v : FreeMonoid α} :
    knuthCon α u v ↔ (robinsonSchensted u.toList).1 = (robinsonSchensted v.toList).1 := by
  refine ⟨robinsonSchensted_fst_eq_of_knuthCon, fun h => ?_⟩
  have hu := knuthCon_rowReading_robinsonSchensted u
  have hv := knuthCon_rowReading_robinsonSchensted v
  rw [h] at hu
  exact (knuthCon α).trans hu ((knuthCon α).symm hv)

end KnuthTheorem

end FreeMonoid.KnuthRel

namespace List

section RowReadingNormalForm

variable {α : Type u} [LinearOrder α]

/-- Two valid tableaux have equal row readings if and only if they are equal. -/
theorem IsTableauRows.rowReading_eq_iff {T₁ T₂ : List (List α)} (hT₁ : T₁.IsTableauRows)
    (hT₂ : T₂.IsTableauRows) : T₁.rowReading = T₂.rowReading ↔ T₁ = T₂ := by
  refine ⟨fun h => ?_, congrArg rowReading⟩
  rw [← hT₁.robinsonSchensted_rowReading, ← hT₂.robinsonSchensted_rowReading, h]

/-- Two valid tableaux have Knuth-equivalent row readings if and only if they are equal. -/
theorem IsTableauRows.knuthCon_rowReading_iff {T₁ T₂ : List (List α)} (hT₁ : T₁.IsTableauRows)
    (hT₂ : T₂.IsTableauRows) :
    knuthCon α (FreeMonoid.ofList T₁.rowReading) (FreeMonoid.ofList T₂.rowReading) ↔ T₁ = T₂ := by
  rw [KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq]
  change (robinsonSchensted T₁.rowReading).1 = (robinsonSchensted T₂.rowReading).1 ↔ T₁ = T₂
  rw [hT₁.robinsonSchensted_rowReading, hT₂.robinsonSchensted_rowReading]

end RowReadingNormalForm

/-! ### 4. Column Reading Recovery and Equivalence with Row Reading -/

section ColumnReadingRecovery

variable {α : Type u} [LinearOrder α]

private def takeCols (j : ℕ) (T : List (List α)) : List (List α) :=
  (T.map (·.take j)).filter (· ≠ [])

private def zipAppend : List (List α) → List α → List (List α)
  | Ts, [] => Ts
  | [], b :: bs => [b] :: zipAppend [] bs
  | r :: Ts, b :: bs => (r ++ [b]) :: zipAppend Ts bs

omit [LinearOrder α] in
private lemma takeCols_zero (T : List (List α)) : takeCols 0 T = [] := by
  induction T with
  | nil => rfl
  | cons r T ih => simp [takeCols]

omit [LinearOrder α] in
private lemma take_succ_eq_append {l : List α} {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]

private lemma takeCols_of_ge_headD {T : List (List α)} (hT : T.IsTableauRows) {j : ℕ}
    (hj : (T.headD []).length ≤ j) : takeCols j T = T := by
  induction T with
  | nil => rfl
  | cons r T ih =>
    simp only [headD_cons] at hj
    have hrne : r ≠ [] := (isTableauRows_cons.mp hT).1
    have hT' : ∀ r' ∈ T, r'.length ≤ r.length := by
      have hs := hT.sortedGE_map_length
      intro r' hr'
      exact (List.sortedGE_cons.mp hs).1 r'.length (List.mem_map.mpr ⟨r', hr', rfl⟩)
    have hr_take : r.take j = r := List.take_of_length_le hj
    have hT_map : T.map (·.take j) = T := by
      simpa using List.map_congr_left fun r' hr' => List.take_of_length_le ((hT' r' hr').trans hj)
    rw [takeCols, List.map_cons, hr_take, hT_map, List.filter_cons,
      ite_eq_left (decide_eq_true hrne)]
    congr 1
    rw [List.filter_eq_self]
    intro r' hr'
    exact decide_eq_true (fun h => hT.tail.nil_notMem (h ▸ hr'))

private lemma takeCols_succ {T : List (List α)} (hT : T.IsTableauRows) (j : ℕ) :
    takeCols (j + 1) T = zipAppend (takeCols j T) (T.filterMap (·[j]?)) := by
  induction T with
  | nil => simp [takeCols, zipAppend]
  | cons r T ih =>
    have hTtail := hT.tail
    have ih' := ih hTtail
    by_cases hjr : j < r.length
    · have hj1 : r.take (j + 1) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        omega
      have hsplit : r.take (j + 1) = r.take j ++ [r[j]] := take_succ_eq_append hjr
      have hfm : (r :: T).filterMap (·[j]?) = r[j] :: T.filterMap (·[j]?) := by
        rw [List.filterMap_cons, List.getElem?_eq_getElem hjr]
      rw [hfm]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · have h0 : takeCols 0 (r :: T) = [] := takeCols_zero _
        have h0T : takeCols 0 T = [] := takeCols_zero _
        rw [h0]
        rw [h0T] at ih'
        have htake1 : r.take 1 = [r[0]] := by
          simpa using take_succ_eq_append hjr
        rw [takeCols, List.map_cons, htake1, List.filter_cons,
          ite_eq_left (decide_eq_true (List.cons_ne_nil r[0] []))]
        change [r[0]] :: takeCols 1 T = [r[0]] :: zipAppend [] (T.filterMap (·[0]?))
        rw [ih']
      · have hjne : r.take j ≠ [] := by
          intro h
          have := congrArg List.length h
          simp only [List.length_take, List.length_nil] at this
          omega
        change ((r.take (j + 1) :: T.map (·.take (j + 1))).filter (· ≠ [])) =
          zipAppend ((r.take j :: T.map (·.take j)).filter (· ≠ []))
            (r[j] :: T.filterMap (·[j]?))
        rw [List.filter_cons, ite_eq_left (decide_eq_true hj1),
          List.filter_cons, ite_eq_left (decide_eq_true hjne)]
        change r.take (j + 1) :: takeCols (j + 1) T =
          (r.take j ++ [r[j]]) :: zipAppend (takeCols j T) (T.filterMap (·[j]?))
        rw [← hsplit, ih']
    · have hjr' : r.length ≤ j := Nat.le_of_not_lt hjr
      have hall : ∀ r' ∈ T, r'.length ≤ j := fun r' hr' =>
        ((List.sortedGE_cons.mp hT.sortedGE_map_length).1 r'.length
          (List.mem_map.mpr ⟨r', hr', rfl⟩)).trans hjr'
      have hT_nil : T.filterMap (·[j]?) = [] :=
        List.filterMap_eq_nil_iff.mpr fun r' hr' => List.getElem?_eq_none (hall r' hr')
      have hfm : (r :: T).filterMap (·[j]?) = [] := by
        rw [List.filterMap_cons, List.getElem?_eq_none hjr', hT_nil]
      rw [hfm]
      simp only [zipAppend, takeCols, List.map_cons, List.take_of_length_le hjr',
        List.take_of_length_le (Nat.le_succ_of_le hjr')]
      congr 2
      refine List.map_congr_left fun r' hr' => ?_
      rw [List.take_of_length_le (hall r' hr'),
        List.take_of_length_le (Nat.le_succ_of_le (hall r' hr'))]

private lemma rowInsert_zipAppend {S : List (List α)} {x : α} {suff : List α}
    (hx : ∀ z ∈ S.headD [], z ≤ x) (hsuff : (x :: suff).SortedLT)
    (hS : ∀ (i : ℕ) (_ : i < suff.length), ∀ z ∈ S.getD (i + 1) [], z ≤ suff[i]) :
    rowInsert x (zipAppend S suff) = zipAppend S (x :: suff) := by
  induction suff generalizing S x with
  | nil =>
    cases S with
    | nil => simp [zipAppend, rowInsert_nil]
    | cons r S' =>
      simp only [headD_cons] at hx
      simp [zipAppend, rowInsert_cons_of_eq_none, rowBump_of_forall_le x r hx]
  | cons y suff' ih =>
    have hxy : x < y := (List.sortedLT_cons.mp hsuff).1 y (by simp)
    have hys : (y :: suff').SortedLT := (List.sortedLT_cons.mp hsuff).2
    cases S with
    | nil =>
      simp only [zipAppend]
      have hbump : rowBump x [y] = ([x], some y) := by simp [hxy]
      rw [rowInsert_cons_of_eq_some _ (congrArg Prod.snd hbump), hbump]
      have ih' := ih (S := []) (x := y) (by simp) hys (by simp)
      simpa [zipAppend] using ih'
    | cons r S' =>
      simp only [headD_cons] at hx
      simp only [zipAppend]
      have hbump : rowBump x (r ++ [y]) = (r ++ [x], some y) := by
        rw [rowBump_append x r [y] hx, rowBump_cons_of_lt [] hxy]
      rw [rowInsert_cons_of_eq_some _ (congrArg Prod.snd hbump), hbump]
      have hy0 : ∀ z ∈ S'.headD [], z ≤ y := by
        cases S' with
        | nil => simp
        | cons r' S'' => exact hS 0 (Nat.zero_lt_succ _)
      have hS' : ∀ (i : ℕ) (_ : i < suff'.length), ∀ z ∈ S'.getD (i + 1) [], z ≤ suff'[i] := by
        intro i hi z hz
        simpa using hS (i + 1) (Nat.succ_lt_succ hi) z hz
      rw [ih hy0 hys hS']

private lemma rowInsertWord_zipAppend_reverse {S : List (List α)} {pref suff : List α}
    (hsorted : (pref ++ suff).SortedLT)
    (hS : ∀ (i : ℕ) (hi : i < (pref ++ suff).length),
      ∀ z ∈ S.getD i [], z ≤ (pref ++ suff)[i]) :
    rowInsertWord (zipAppend S suff) pref.reverse = zipAppend S (pref ++ suff) := by
  induction pref using List.reverseRecOn generalizing suff with
  | nil => simp
  | append_singleton pref' x ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, rowInsertWord_cons]
    have hsorted' : (pref' ++ x :: suff).SortedLT := by simpa [List.append_assoc] using hsorted
    have hS' : ∀ (i : ℕ) (hi : i < (pref' ++ x :: suff).length),
        ∀ z ∈ S.getD i [], z ≤ (pref' ++ x :: suff)[i] := by
      intro i hi z hz
      simpa [List.append_assoc] using hS i (by simpa [List.append_assoc] using hi) z hz
    have h0 : ∀ z ∈ S.headD [], z ≤ x := by
      intro z hz
      have hlt : 0 < (pref' ++ x :: suff).length := by simp; omega
      have hz' : z ∈ S.getD 0 [] := by
        cases S with
        | nil => simp at hz
        | cons _ _ => simpa using hz
      have hz0 := hS' 0 hlt z hz'
      have h0le : (pref' ++ x :: suff)[0] ≤ (pref' ++ x :: suff)[pref'.length] :=
        hsorted'.sortedLE.getElem_le_getElem_of_le (Nat.zero_le _)
      simpa using hz0.trans h0le
    have hsuff' : (x :: suff).SortedLT := (List.sortedLT_append.mp hsorted').2.1
    have hSx : ∀ (i : ℕ) (_ : i < suff.length), ∀ z ∈ S.getD (i + 1) [], z ≤ suff[i] := by
      intro i hi z hz
      have hi1 : i + 1 < (pref' ++ x :: suff).length := by simp; omega
      have hi2 : pref'.length + 1 + i < (pref' ++ x :: suff).length := by simp; omega
      have hz1 := hS' (i + 1) hi1 z hz
      have hle : (pref' ++ x :: suff)[i + 1] ≤ (pref' ++ x :: suff)[pref'.length + 1 + i] :=
        hsorted'.sortedLE.getElem_le_getElem_of_le (by omega)
      have hget : (pref' ++ x :: suff)[pref'.length + 1 + i] = suff[i] := by
        rw [List.getElem_append_right (by omega)]
        have : pref'.length + 1 + i - pref'.length = i + 1 := by omega
        simp [this]
      exact hz1.trans (hle.trans_eq hget)
    rw [rowInsert_zipAppend h0 hsuff' hSx]
    simpa [List.append_assoc] using ih hsorted' hS'

private lemma sortedLT_filterMap_getElem {T : List (List α)} (hT : T.IsTableauRows) (j : ℕ) :
    (T.filterMap (·[j]?)).SortedLT := by
  induction T with
  | nil => exact List.sortedLT_nil
  | cons r T ih =>
    by_cases hjr : j < r.length
    · rw [List.filterMap_cons, List.getElem?_eq_getElem hjr]
      rw [List.sortedLT_cons]
      refine ⟨fun b hb => ?_, ih hT.tail⟩
      obtain ⟨r', hr', hb'⟩ := List.mem_filterMap.mp hb
      have h_above : r.IsRowAbove r' := by
        clear ih hb hb' hjr
        revert hT
        induction T generalizing r with
        | nil => simp at hr'
        | cons r₀ T' ihT =>
          intro hT
          obtain ⟨-, -, h0, hT0⟩ := isTableauRows_cons.mp hT
          rcases List.mem_cons.mp hr' with rfl | hr''
          · exact h0
          · exact h0.trans (ihT r₀ hr'' hT0)
      by_cases hjr' : j < r'.length
      · rw [List.getElem?_eq_getElem hjr', Option.some.injEq] at hb'
        subst hb'
        exact h_above.getElem_lt j hjr hjr'
      · simp [List.getElem?_eq_none (Nat.le_of_not_lt hjr')] at hb'
    · rw [List.filterMap_cons, List.getElem?_eq_none (Nat.le_of_not_lt hjr)]
      exact ih hT.tail

private lemma getD_takeCols_le_filterMap {T : List (List α)} (hT : T.IsTableauRows) (j : ℕ) :
    ∀ (i : ℕ) (hi : i < (T.filterMap (·[j]?)).length),
      ∀ z ∈ (takeCols j T).getD i [], z ≤ (T.filterMap (·[j]?))[i] := by
  induction T generalizing j with
  | nil => simp
  | cons r T ih =>
    intro i hi z hz
    by_cases hjr : j < r.length
    · have hfm : (r :: T).filterMap (·[j]?) = r[j] :: T.filterMap (·[j]?) := by
        rw [List.filterMap_cons, List.getElem?_eq_getElem hjr]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [takeCols_zero] at hz
      · have hjne : r.take j ≠ [] := by
          intro h
          have := congrArg List.length h
          simp only [List.length_take, List.length_nil] at this
          omega
        have htc : takeCols j (r :: T) = r.take j :: takeCols j T := by
          simp [takeCols, hjne]
        rw [htc] at hz
        cases i with
        | zero =>
          simp only [List.getD_cons_zero] at hz
          have hr_sorted : r.SortedLE := hT.sortedLE r List.mem_cons_self
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
          have hk' : k < j := by
            simp only [List.length_take] at hk
            omega
          simp only [List.getElem_take]
          have hget : ((r :: T).filterMap (·[j]?))[0] = r[j] := by simp [hfm]
          rw [hget]
          exact hr_sorted.getElem_le_getElem_of_le hk'.le
        | succ i' =>
          simp only [List.getD_cons_succ] at hz
          have hi' : i' < (T.filterMap (·[j]?)).length := by
            simp only [hfm, List.length_cons] at hi
            omega
          have hget : ((r :: T).filterMap (·[j]?))[i' + 1] = (T.filterMap (·[j]?))[i'] := by
            simp [hfm]
          rw [hget]
          exact ih hT.tail j i' hi' z hz
    · have hall : ∀ r' ∈ T, r'.length ≤ j := fun r' hr' =>
        ((List.sortedGE_cons.mp hT.sortedGE_map_length).1 r'.length
          (List.mem_map.mpr ⟨r', hr', rfl⟩)).trans (Nat.le_of_not_lt hjr)
      have hfm : (r :: T).filterMap (·[j]?) = [] := by
        rw [List.filterMap_cons, List.getElem?_eq_none (Nat.le_of_not_lt hjr)]
        exact List.filterMap_eq_nil_iff.mpr fun r' hr' => List.getElem?_eq_none (hall r' hr')
      simp [hfm] at hi

private lemma rowInsertWord_colReading_prefix {T : List (List α)} (hT : T.IsTableauRows) (k : ℕ) :
    rowInsertWord [] ((List.range k).flatMap (colAt T)) = takeCols k T := by
  induction k with
  | zero => simp [takeCols_zero]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, rowInsertWord_append, ih,
      takeCols_succ hT k]
    have hcol : colAt T k = (T.filterMap (·[k]?)).reverse := by
      simp [colAt, List.filterMap_reverse]
    rw [hcol]
    simpa [zipAppend] using rowInsertWord_zipAppend_reverse (S := takeCols k T)
      (pref := T.filterMap (·[k]?)) (suff := [])
      (by simpa using sortedLT_filterMap_getElem hT k)
      (by simpa using getD_takeCols_le_filterMap hT k)

/-- Iterated row insertion starting from the empty tableau recovers `T` from `T.colReading`. -/
theorem IsTableauRows.rowInsertWord_colReading {T : List (List α)} (hT : T.IsTableauRows) :
    rowInsertWord [] T.colReading = T := by
  rw [colReading, rowInsertWord_colReading_prefix hT]
  exact takeCols_of_ge_headD hT le_rfl

/-- Applying `TauCeti.robinsonSchensted` to `T.colReading` yields insertion tableau `T`. -/
theorem IsTableauRows.robinsonSchensted_colReading {T : List (List α)} (hT : T.IsTableauRows) :
    (robinsonSchensted T.colReading).1 = T := by
  rw [← rowInsertWord_nil_eq_robinsonSchensted, hT.rowInsertWord_colReading]

/-- The column reading of a valid tableau is a permutation of its flattening `T.flatten`. -/
theorem IsTableauRows.colReading_perm_flatten {T : List (List α)} (hT : T.IsTableauRows) :
    T.colReading.Perm T.flatten := by
  have hperm := flatten_robinsonSchensted_fst_perm T.colReading
  rw [hT.robinsonSchensted_colReading] at hperm
  exact hperm.symm

/-- Two valid tableaux have equal column readings if and only if they are equal. -/
theorem IsTableauRows.colReading_eq_iff {T₁ T₂ : List (List α)} (hT₁ : T₁.IsTableauRows)
    (hT₂ : T₂.IsTableauRows) : T₁.colReading = T₂.colReading ↔ T₁ = T₂ := by
  refine ⟨fun h => ?_, congrArg colReading⟩
  rw [← hT₁.robinsonSchensted_colReading, ← hT₂.robinsonSchensted_colReading, h]

/-- Two valid tableaux have Knuth-equivalent column readings if and only if they are equal. -/
theorem IsTableauRows.knuthCon_colReading_iff {T₁ T₂ : List (List α)} (hT₁ : T₁.IsTableauRows)
    (hT₂ : T₂.IsTableauRows) :
    knuthCon α (FreeMonoid.ofList T₁.colReading) (FreeMonoid.ofList T₂.colReading) ↔ T₁ = T₂ := by
  rw [KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq]
  change (robinsonSchensted T₁.colReading).1 = (robinsonSchensted T₂.colReading).1 ↔ T₁ = T₂
  rw [hT₁.robinsonSchensted_colReading, hT₂.robinsonSchensted_colReading]

end ColumnReadingRecovery

end List

namespace FreeMonoid.KnuthRel

/-- For any valid tableau `T`, its French row reading and column reading are Knuth-equivalent. -/
theorem knuthCon_rowReading_colReading {α : Type u} [LinearOrder α] {T : List (List α)}
    (hT : T.IsTableauRows) :
    knuthCon α (FreeMonoid.ofList T.rowReading) (FreeMonoid.ofList T.colReading) := by
  rw [KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq]
  change (robinsonSchensted T.rowReading).1 = (robinsonSchensted T.colReading).1
  rw [hT.robinsonSchensted_rowReading, hT.robinsonSchensted_colReading]

end FreeMonoid.KnuthRel
