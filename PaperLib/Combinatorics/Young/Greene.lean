module

public import PaperLib.Combinatorics.Young.KnuthEquiv

/-!
# The Knuth--Schensted Theorem and Greene's Theorem

This module establishes the Knuth--Schensted equivalence for duplicate-free words and Greene's
theorem relating the $k$-chain union invariants `List.maxIncUnion` and `List.maxDecUnion` to the
shape of the Robinson--Schensted insertion tableau:

1. **Row-reading words (`List.rowWordOfRows`)**: the row word `rows.reverse.flatten` obtained by
   reading the rows of a tableau from bottom to top and left to right, with evaluation, length,
   permutation, and duplicate-freedom APIs.
2. **Knuth--Schensted theorem**: single-row bumping (`List.knuthEquiv_rowBump_eq_some`), multi-row
   insertion (`List.knuthEquiv_rowWordOfRows_rowInsert`), and iteration along any duplicate-free
   word (`List.knuthEquiv_rowWordOfRows_robinsonSchensted`).
3. **Greene's theorem on tableaux (`List.maxIncUnion_rowWordOfRows`,
   `List.maxDecUnion_rowWordOfRows`)**: any increasing position chain of `List.rowWordOfRows rows`
   meets each column at most once and any decreasing position chain meets each row at most once,
   identifying `List.maxIncUnion k (List.rowWordOfRows rows)` with the sum of the first `k` row
   lengths and `List.maxDecUnion k (List.rowWordOfRows rows)` with the sum of the first `k` column
   lengths.
4. **Greene's theorem for words, Young diagrams, and permutations**: Knuth transport yields
   `List.maxIncUnion_robinsonSchensted`, `List.maxIncUnion_eq_sum_rowLen`,
   `List.maxDecUnion_robinsonSchensted`, `List.maxDecUnion_eq_sum_colLen`, the row- and
   column-length difference formulas (`List.rowLen_tableauShape_robinsonSchensted`,
   `List.colLen_tableauShape_robinsonSchensted`), `Equiv.Perm` specializations for `TauCeti.rsk`,
   and concrete witnesses.

## Main declarations

- `List.rowWordOfRows`, `List.rowWordOfRows_def`, `List.rowWordOfRows_nil`,
  `List.rowWordOfRows_cons`, `List.rowWordOfRows_append_singleton`, `List.length_rowWordOfRows`,
  `List.rowWordOfRows_perm_flatten`, `List.rowWordOfRows_nodup_iff`: row-reading word of a list
  of rows.
- `List.knuthEquiv_rowBump_eq_some`, `List.knuthEquiv_rowWordOfRows_rowInsert`,
  `List.knuthEquiv_rowWordOfRows_robinsonSchensted`: Knuth--Schensted equivalence for
  duplicate-free words.
- `List.maxIncUnion_rowWordOfRows`, `List.maxDecUnion_rowWordOfRows`,
  `List.maxIncUnion_robinsonSchensted`, `List.maxIncUnion_eq_sum_rowLen`,
  `List.maxDecUnion_robinsonSchensted`, `List.maxDecUnion_eq_sum_colLen`,
  `List.rowLen_tableauShape_robinsonSchensted`, `List.colLen_tableauShape_robinsonSchensted`,
  `List.maxDecUnion_one_eq_length_robinsonSchensted`: Greene's theorem on tableaux and words.
- `Equiv.Perm.ofPartition_rsk_fst_eq_tableauShape`, `Equiv.Perm.sum_range_rowLen_ofPartition_rsk`,
  `Equiv.Perm.sum_range_colLen_ofPartition_rsk`, `Equiv.Perm.rowLen_ofPartition_rsk`,
  `Equiv.Perm.colLen_ofPartition_rsk`: permutation specializations for `TauCeti.rsk`.
- `List.greene_witness_threeOneFourTwo`, `List.greene_witness_twoFourOneFiveThree`,
  `Equiv.Perm.greene_witness_finFour`: concrete nontrivial witnesses.
-/

@[expose] public section

namespace List

/-! ### Row-Reading Words of Tableaux -/

section RowWordOfRows

variable {α : Type*}

/-- The **row-reading word** (row word) of a list of rows `rows`, obtained by concatenating the
rows from bottom to top (`rows.reverse.flatten`). -/
def rowWordOfRows (rows : List (List α)) : List α :=
  rows.reverse.flatten

/-- Defining expression for `List.rowWordOfRows`. -/
theorem rowWordOfRows_def (rows : List (List α)) :
    rowWordOfRows rows = rows.reverse.flatten :=
  rfl

@[simp]
theorem rowWordOfRows_nil : rowWordOfRows ([] : List (List α)) = [] := by
  simp [rowWordOfRows_def]

@[simp]
theorem rowWordOfRows_cons (row : List α) (rows : List (List α)) :
    rowWordOfRows (row :: rows) = rowWordOfRows rows ++ row := by
  simp [rowWordOfRows_def]

@[simp]
theorem rowWordOfRows_append_singleton (rows : List (List α)) (row : List α) :
    rowWordOfRows (rows ++ [row]) = row ++ rowWordOfRows rows := by
  simp [rowWordOfRows_def]

/-- The row-reading word is a permutation of the flattening of the rows. -/
theorem rowWordOfRows_perm_flatten (rows : List (List α)) :
    (rowWordOfRows rows).Perm rows.flatten := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    rw [rowWordOfRows_cons, flatten_cons]
    exact (ih.append_right row).trans perm_append_comm

@[simp]
theorem length_rowWordOfRows (rows : List (List α)) :
    (rowWordOfRows rows).length = (rows.map length).sum := by
  rw [(rowWordOfRows_perm_flatten rows).length_eq, length_flatten]

/-- The row-reading word is duplicate-free if and only if the flattened rows are duplicate-free. -/
theorem rowWordOfRows_nodup_iff (rows : List (List α)) :
    (rowWordOfRows rows).Nodup ↔ rows.flatten.Nodup :=
  (rowWordOfRows_perm_flatten rows).nodup_iff

/-- Membership in `List.rowWordOfRows` coincides with membership in the flattened rows. -/
theorem mem_rowWordOfRows_iff {rows : List (List α)} {x : α} :
    x ∈ rowWordOfRows rows ↔ x ∈ rows.flatten :=
  (rowWordOfRows_perm_flatten rows).mem_iff

end RowWordOfRows

/-! ### The Knuth--Schensted Theorem -/

section KnuthSchensted

variable {α : Type*} [LinearOrder α]

private theorem knuthEquiv_insert_left_step {y : α} :
    ∀ {p : List α} {b : α} (t : List α),
      (p ++ [b]).SortedLT → b < y → KnuthEquiv (p ++ [y, b] ++ t) (y :: p ++ [b] ++ t) := by
  intro p
  induction p using reverseRecOn with
  | nil =>
    intro b t _ _
    exact knuthEquiv_refl _
  | append_singleton p a ih =>
    intro b t hpab hby
    have hpab' : ((p ++ [a]) ++ [b]).SortedLT := hpab
    have hpair := pairwise_append.mp (sortedLT_iff_pairwise.mp hpab')
    have hpa : (p ++ [a]).SortedLT := sortedLT_iff_pairwise.mpr hpair.1
    have hab : a < b := hpair.2.2 a (by simp) b (by simp)
    have hay : a < y := hab.trans hby
    have hstep : KnuthEquiv ((p ++ [a]) ++ [y, b] ++ t) (p ++ [y, a] ++ (b :: t)) := by
      simpa only [append_assoc, cons_append, nil_append] using
        (IsKnuthStep.swap₁ p t hab hby).knuthEquiv
    have hrest : KnuthEquiv (p ++ [y, a] ++ (b :: t)) (y :: (p ++ [a]) ++ [b] ++ t) := by
      simpa only [append_assoc, cons_append, nil_append] using ih (b :: t) hpa hay
    exact hstep.trans hrest

private theorem knuthEquiv_move_right_lt {y x : α} :
    ∀ {t : List α}, (y :: t).SortedLT → (∀ z ∈ y :: t, x < z) →
      KnuthEquiv (y :: t ++ [x]) (y :: x :: t) := by
  intro t
  induction t using reverseRecOn with
  | nil =>
    intro _ _
    exact knuthEquiv_refl [y, x]
  | append_singleton t c ih =>
    intro hytc hlt
    have hyt : (y :: t).SortedLT := sortedLT_iff_pairwise.mpr
      ((sortedLT_iff_pairwise.mp hytc).sublist (Sublist.cons_cons y (prefix_append t [c]).sublist))
    have hlt' : ∀ z ∈ y :: t, x < z := fun z hz ↦ by
      apply hlt
      rcases mem_cons.mp hz with rfl | hzt
      · exact mem_cons_self
      · exact mem_cons_of_mem y (mem_append_left [c] hzt)
    let q := (y :: t).dropLast
    let b := (y :: t).getLast (cons_ne_nil y t)
    have hqb : q ++ [b] = y :: t := dropLast_concat_getLast (cons_ne_nil y t)
    have hbc : b < c := by
      have hytc' : (q ++ [b, c]).SortedLT := by
        rw [← cons_append, ← hqb, append_assoc] at hytc
        exact hytc
      have hpair := pairwise_append.mp (sortedLT_iff_pairwise.mp hytc')
      exact (pairwise_cons.mp hpair.2.1).1 c (mem_singleton.mpr rfl)
    have hxb : x < b := hlt' b (getLast_mem (cons_ne_nil y t))
    have hstep : KnuthEquiv (y :: (t ++ [c]) ++ [x]) ((y :: t ++ [x]) ++ [c]) := by
      have h1 : (y :: (t ++ [c])) ++ [x] = q ++ [b, c, x] ++ [] := by
        rw [← cons_append, ← hqb]
        simp only [append_assoc, cons_append, nil_append]
      have h2 : ((y :: t) ++ [x]) ++ [c] = q ++ [b, x, c] ++ [] := by
        rw [← hqb]
        simp only [append_assoc, cons_append, nil_append]
      rw [h1, h2]
      exact (IsKnuthStep.swap₂ q [] hxb hbc).knuthEquiv_symm
    have hrest : KnuthEquiv ((y :: t ++ [x]) ++ [c]) (y :: x :: (t ++ [c])) := by
      simpa only [cons_append, append_assoc] using (ih hyt hlt').append_right [c]
    exact hstep.trans hrest

/-- **Single-row insertion Knuth equivalence**: if inserting `x ∉ row` into a strictly
increasing row `row` bumps `y`, then `row ++ [x]` is Knuth-equivalent to
`y :: (TauCeti.rowBump x row).1`. -/
theorem knuthEquiv_rowBump_eq_some {row : List α} (hrow : row.SortedLT) {x y : α}
    (hx : x ∉ row) (hb : (TauCeti.rowBump x row).2 = some y) :
    KnuthEquiv (row ++ [x]) (y :: (TauCeti.rowBump x row).1) := by
  obtain ⟨before, after, hrow_eq, hres_eq, hle, hxy⟩ :=
    (TauCeti.rowBump_eq_some_iff x y row (TauCeti.rowBump x row).1).mp (Prod.ext rfl hb)
  rw [hres_eq, hrow_eq]
  rw [hrow_eq] at hrow hx
  have hbefore : before.SortedLT := sortedLT_iff_pairwise.mpr
    ((sortedLT_iff_pairwise.mp hrow).sublist (prefix_append before (y :: after)).sublist)
  have hya : (y :: after).SortedLT := sortedLT_iff_pairwise.mpr
    ((sortedLT_iff_pairwise.mp hrow).sublist (suffix_append before (y :: after)).sublist)
  have hlt_ya : ∀ z ∈ y :: after, x < z := by
    intro z hz
    rcases mem_cons.mp hz with rfl | hza
    · exact hxy
    · have hpair := sortedLT_iff_pairwise.mp hya
      exact hxy.trans ((pairwise_cons.mp hpair).1 z hza)
  have hlt_before : ∀ z ∈ before, z < x := fun z hz ↦
    lt_of_le_of_ne (hle z hz) fun hzx ↦ hx (mem_append_left _ (hzx ▸ hz))
  have hstage1 : KnuthEquiv (before ++ y :: after ++ [x]) (before ++ [y, x] ++ after) := by
    simpa only [append_assoc, cons_append, nil_append] using
      (knuthEquiv_move_right_lt hya hlt_ya).append_left before
  have hstage2 : KnuthEquiv (before ++ [y, x] ++ after) (y :: before ++ x :: after) := by
    obtain rfl | ⟨p, b, rfl⟩ := before.eq_nil_or_concat'
    · exact knuthEquiv_refl _
    · have hbx : b < x := hlt_before b (by simp)
      have hby : b < y := hbx.trans hxy
      have hstep : KnuthEquiv ((p ++ [b]) ++ [y, x] ++ after) (p ++ [y, b] ++ (x :: after)) := by
        simpa only [append_assoc, cons_append, nil_append] using
          (IsKnuthStep.swap₁ p after hbx hxy).knuthEquiv
      have hrest : KnuthEquiv (p ++ [y, b] ++ (x :: after)) (y :: (p ++ [b]) ++ x :: after) := by
        simpa only [append_assoc, cons_append, nil_append] using
          knuthEquiv_insert_left_step (x :: after) hbefore hby
      exact hstep.trans hrest
  exact hstage1.trans hstage2

/-- **Multi-row insertion Knuth equivalence**: for a duplicate-free tableau `rows` and a fresh
letter `x ∉ rows.flatten`, appending `x` to `rowWordOfRows rows` is Knuth-equivalent to
`rowWordOfRows (TauCeti.rowInsert x rows)`. -/
theorem knuthEquiv_rowWordOfRows_rowInsert {rows : List (List α)} (hrows : rows.IsTableauRows)
    (hnodup : rows.flatten.Nodup) {x : α} (hx : x ∉ rows.flatten) :
    KnuthEquiv (rowWordOfRows rows ++ [x]) (rowWordOfRows (TauCeti.rowInsert x rows)) := by
  induction rows generalizing x with
  | nil => simp [TauCeti.rowInsert_nil, knuthEquiv_refl]
  | cons row rows ih =>
    have hrow_le : row.SortedLE := (isTableauRows_cons.mp hrows).2.1
    rw [flatten_cons, nodup_append] at hnodup
    obtain ⟨hrow_nd, hrows_nd, hdisj⟩ := hnodup
    have hrow_lt : row.SortedLT := hrow_le.sortedLT_of_nodup hrow_nd
    rw [flatten_cons, mem_append, not_or] at hx
    obtain ⟨hx_row, hx_rows⟩ := hx
    cases hb : (TauCeti.rowBump x row).2 with
    | none =>
      have hrow_app : (TauCeti.rowBump x row).1 = row ++ [x] :=
        congrArg Prod.fst
          (TauCeti.rowBump_of_forall_le x row ((TauCeti.rowBump_snd_eq_none_iff x row).mp hb))
      rw [TauCeti.rowInsert_cons_of_eq_none rows hb, rowWordOfRows_cons, rowWordOfRows_cons,
        hrow_app, append_assoc]
    | some y =>
      have hy_row : y ∈ row := TauCeti.mem_of_rowBump_snd_eq_some hb
      have hy_rows : y ∉ rows.flatten := fun hy ↦ hdisj y hy_row y hy rfl
      have h1 : KnuthEquiv (rowWordOfRows (row :: rows) ++ [x])
          (rowWordOfRows rows ++ (y :: (TauCeti.rowBump x row).1)) := by
        rw [rowWordOfRows_cons, append_assoc]
        exact (knuthEquiv_rowBump_eq_some hrow_lt hx_row hb).append_left (rowWordOfRows rows)
      have h2 : KnuthEquiv (rowWordOfRows rows ++ (y :: (TauCeti.rowBump x row).1))
          (rowWordOfRows (TauCeti.rowInsert y rows) ++ (TauCeti.rowBump x row).1) := by
        have hcat : rowWordOfRows rows ++ (y :: (TauCeti.rowBump x row).1) =
            (rowWordOfRows rows ++ [y]) ++ (TauCeti.rowBump x row).1 := by
          simp only [append_assoc, singleton_append]
        rw [hcat]
        exact (ih hrows.tail hrows_nd hy_rows).append_right (TauCeti.rowBump x row).1
      rw [TauCeti.rowInsert_cons_of_eq_some rows hb]
      simpa only [rowWordOfRows_cons] using h1.trans h2

/-- **Knuth--Schensted theorem**: any duplicate-free word `w` is Knuth-equivalent to the row
word of its Robinson--Schensted insertion tableau `(TauCeti.robinsonSchensted w).1`. -/
theorem knuthEquiv_rowWordOfRows_robinsonSchensted {w : List α} (hw : w.Nodup) :
    KnuthEquiv w (rowWordOfRows (TauCeti.robinsonSchensted w).1) := by
  induction w using reverseRecOn with
  | nil => simp [TauCeti.robinsonSchensted_nil, knuthEquiv_refl]
  | append_singleton w x ih =>
    rw [nodup_append] at hw
    obtain ⟨hw_nd, _, hdisj⟩ := hw
    have hxw : x ∉ w := fun hx ↦ hdisj x hx x (mem_singleton.mpr rfl) rfl
    have hperm := TauCeti.flatten_robinsonSchensted_fst_perm w
    have htab := TauCeti.isTableauRows_robinsonSchensted_fst w
    have hflat_nd : (TauCeti.robinsonSchensted w).1.flatten.Nodup := hperm.nodup_iff.mpr hw_nd
    have hx_flat : x ∉ (TauCeti.robinsonSchensted w).1.flatten := fun hx ↦ hxw (hperm.subset hx)
    rw [TauCeti.robinsonSchensted_append_singleton]
    exact ((ih hw_nd).append_right [x]).trans
      (knuthEquiv_rowWordOfRows_rowInsert htab hflat_nd hx_flat)

end KnuthSchensted

/-! ### Tableau Coordinates and Greene's Theorem on Tableaux -/

section GreeneTableaux

variable {α : Type*}

private def coordOfPos : (rows : List (List α)) → Fin (rowWordOfRows rows).length → ℕ × ℕ
  | [], p => Fin.elim0 (p.cast (by simp))
  | row :: rows, p =>
    if hp : p.val < (rowWordOfRows rows).length then
      let rc := coordOfPos rows ⟨p.val, hp⟩
      (rc.1 + 1, rc.2)
    else
      (0, p.val - (rowWordOfRows rows).length)

private theorem coordOfPos_fst_lt (rows : List (List α))
    (p : Fin (rowWordOfRows rows).length) :
    (coordOfPos rows p).1 < rows.length := by
  induction rows with
  | nil => exact Fin.elim0 (p.cast (by simp))
  | cons row rows ih =>
    dsimp only [coordOfPos]
    split_ifs with hp
    · exact Nat.succ_lt_succ (ih ⟨p.val, hp⟩)
    · exact Nat.zero_lt_succ _

private theorem coordOfPos_snd_lt (rows : List (List α))
    (p : Fin (rowWordOfRows rows).length) :
    (coordOfPos rows p).2 < (rows.getD (coordOfPos rows p).1 []).length := by
  induction rows with
  | nil => exact Fin.elim0 (p.cast (by simp))
  | cons row rows ih =>
    dsimp only [coordOfPos]
    split_ifs with hp
    · simpa [getD_cons_succ] using ih ⟨p.val, hp⟩
    · have hlen := p.isLt
      simp only [rowWordOfRows_cons, length_append] at hlen
      simp only [getD_cons_zero]
      omega

private theorem getElem_rowWordOfRows_eq (rows : List (List α))
    (p : Fin (rowWordOfRows rows).length) {r c : ℕ}
    (hc : c < (rows.getD r []).length) (hrc : coordOfPos rows p = (r, c)) :
    (rowWordOfRows rows)[p] = (rows.getD r [])[c]'hc := by
  induction rows generalizing r c with
  | nil => exact Fin.elim0 (p.cast (by simp))
  | cons row rows ih =>
    dsimp only [coordOfPos] at hrc
    by_cases hp : p.val < (rowWordOfRows rows).length
    · simp only [hp, ↓reduceDIte] at hrc
      have hr_eq : (coordOfPos rows ⟨p.val, hp⟩).1 + 1 = r := congrArg Prod.fst hrc
      have hc_eq : (coordOfPos rows ⟨p.val, hp⟩).2 = c := congrArg Prod.snd hrc
      subst hr_eq hc_eq
      have hleft : (rowWordOfRows (row :: rows))[p] = (rowWordOfRows rows)[p.val]'hp := by
        have hlen : p.val < (rowWordOfRows rows ++ row).length := by
          simpa [rowWordOfRows_cons] using p.isLt
        calc
          (rowWordOfRows (row :: rows))[p] = (rowWordOfRows rows ++ row)[p.val]'hlen := by
            simp [rowWordOfRows_cons]
          _ = (rowWordOfRows rows)[p.val]'hp := getElem_append_left hp
      rw [hleft]
      simpa [getD_cons_succ] using ih ⟨p.val, hp⟩ (by simpa [getD_cons_succ] using hc) rfl
    · simp only [hp, ↓reduceDIte] at hrc
      have hr_eq : 0 = r := congrArg Prod.fst hrc
      have hc_eq : p.val - (rowWordOfRows rows).length = c := congrArg Prod.snd hrc
      subst hr_eq hc_eq
      have hlen : p.val < (rowWordOfRows rows ++ row).length := by
        simpa [rowWordOfRows_cons] using p.isLt
      calc
        (rowWordOfRows (row :: rows))[p] = (rowWordOfRows rows ++ row)[p.val]'hlen := by
          simp [rowWordOfRows_cons]
        _ = row[p.val - (rowWordOfRows rows).length]'(by
              simp only [length_append] at hlen; omega) :=
          getElem_append_right (Nat.le_of_not_lt hp)
        _ = ((row :: rows).getD 0 [])[p.val - (rowWordOfRows rows).length]'hc := by
          simp

private theorem coordOfPos_lt_iff (rows : List (List α))
    (p₁ p₂ : Fin (rowWordOfRows rows).length) :
    p₁ < p₂ ↔
      (coordOfPos rows p₂).1 < (coordOfPos rows p₁).1 ∨
        ((coordOfPos rows p₁).1 = (coordOfPos rows p₂).1 ∧
          (coordOfPos rows p₁).2 < (coordOfPos rows p₂).2) := by
  induction rows with
  | nil => exact Fin.elim0 (p₁.cast (by simp))
  | cons row rows ih =>
    dsimp only [coordOfPos]
    by_cases hp₁ : p₁.val < (rowWordOfRows rows).length <;>
      by_cases hp₂ : p₂.val < (rowWordOfRows rows).length
    · simp only [hp₁, hp₂, ↓reduceDIte]
      simpa only [Fin.lt_def, Nat.add_lt_add_iff_right, add_left_inj] using
        ih ⟨p₁.val, hp₁⟩ ⟨p₂.val, hp₂⟩
    · simp only [hp₁, hp₂, ↓reduceDIte]
      have hlt : p₁ < p₂ := Fin.lt_def.mpr (by omega)
      simp only [hlt, true_iff]
      exact Or.inl (Nat.zero_lt_succ _)
    · simp only [hp₁, hp₂, ↓reduceDIte]
      have hnlt : ¬ p₁ < p₂ := Fin.not_lt.mpr (Fin.le_def.mpr (by omega))
      simp only [hnlt, false_iff, not_or, not_and, not_lt]
      exact ⟨Nat.zero_le _, fun h ↦ absurd h (Nat.zero_ne_add_one _)⟩
    · simp only [hp₁, hp₂, ↓reduceDIte, lt_self_iff_false, true_and, false_or]
      rw [Fin.lt_def]
      omega

private theorem coordOfPos_injective (rows : List (List α)) :
    Function.Injective (coordOfPos rows) := by
  intro p₁ p₂ h
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · have hord := (coordOfPos_lt_iff rows p₁ p₂).mp hlt
    rw [h] at hord
    omega
  · rfl
  · have hord := (coordOfPos_lt_iff rows p₂ p₁).mp hgt
    rw [h] at hord
    omega

private theorem exists_coordOfPos_eq (rows : List (List α)) {r c : ℕ}
    (hr : r < rows.length) (hc : c < (rows.getD r []).length) :
    ∃ p : Fin (rowWordOfRows rows).length, coordOfPos rows p = (r, c) := by
  induction rows generalizing r c with
  | nil => simp at hr
  | cons row rows ih =>
    cases r with
    | zero =>
      simp only [getD_cons_zero] at hc
      let p : Fin (rowWordOfRows (row :: rows)).length :=
        ⟨(rowWordOfRows rows).length + c, by simp; omega⟩
      refine ⟨p, ?_⟩
      dsimp only [coordOfPos]
      have hnp : ¬ p.val < (rowWordOfRows rows).length := by dsimp [p]; omega
      simp only [hnp, ↓reduceDIte]
      simp [p]
    | succ r =>
      simp only [length_cons, Nat.succ_lt_succ_iff] at hr
      simp only [getD_cons_succ] at hc
      obtain ⟨p', hp'⟩ := ih hr hc
      let p : Fin (rowWordOfRows (row :: rows)).length :=
        ⟨p'.val, by
          simp only [rowWordOfRows_cons, length_append]
          exact p'.isLt.trans_le (Nat.le_add_right _ _)⟩
      refine ⟨p, ?_⟩
      dsimp only [coordOfPos]
      simp only [p, p'.isLt, ↓reduceDIte, hp']

private theorem rowLen_tableauShape [Preorder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) (i : ℕ) :
    (tableauShape rows hrows).rowLen i = (rows.getD i []).length := by
  rw [← _root_.YoungDiagram.getD_rowLens, rowLens_tableauShape]
  by_cases hi : i < rows.length
  · rw [getD_eq_getElem _ _ (by simpa using hi), getD_eq_getElem _ _ hi, getElem_map]
  · rw [getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hi),
      getD_eq_default _ _ (Nat.le_of_not_lt hi), length_nil]

private theorem mem_tableauShape_iff [Preorder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) {r c : ℕ} :
    (r, c) ∈ tableauShape rows hrows ↔ r < rows.length ∧ c < (rows.getD r []).length := by
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_tableauShape]
  constructor
  · intro hc
    refine ⟨?_, hc⟩
    by_contra hr
    rw [getD_eq_default _ _ (Nat.le_of_not_lt hr), length_nil] at hc
    exact Nat.not_lt_zero c hc
  · exact And.right

private theorem countP_eq_card_filter_fin (l : List (List α)) (p : List α → Bool) :
    l.countP p = (Finset.univ.filter fun i : Fin l.length ↦ p l[i] = true).card := by
  induction l with
  | nil => simp
  | cons row rows ih =>
    rw [countP_cons, ih, Finset.card_filter, Finset.card_filter]
    simp only [length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero, getElem_cons_zero,
      Fin.val_succ, getElem_cons_succ, Nat.add_comm]
    congr 1

private theorem colLen_tableauShape [Preorder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) (j : ℕ) :
    (tableauShape rows hrows).colLen j = rows.countP fun row ↦ j < row.length := by
  let μ := tableauShape rows hrows
  rw [μ.colLen_eq_card, countP_eq_card_filter_fin]
  symm
  refine Finset.card_nbij (fun i : Fin rows.length ↦ ((i : ℕ), j))
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (congrArg Prod.fst h)) (fun c hc ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq] at hi
    rw [Finset.mem_coe, YoungDiagram.mem_col_iff, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_tableauShape]
    refine ⟨?_, rfl⟩
    rw [getD_eq_getElem _ _ i.isLt]
    exact hi
  · rw [Finset.mem_coe, YoungDiagram.mem_col_iff] at hc
    obtain ⟨hmem, rfl⟩ := hc
    obtain ⟨hr, hlen⟩ := (mem_tableauShape_iff hrows).mp hmem
    refine ⟨⟨c.1, hr⟩, ?_, rfl⟩
    rw [getD_eq_getElem _ _ hr] at hlen
    simpa [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      using hlen

private theorem sum_range_rowLen_eq_sum_min_colLen (μ : YoungDiagram) (k : ℕ) :
    ∑ i ∈ Finset.range k, μ.rowLen i =
      ∑ j ∈ Finset.range (μ.rowLen 0), min k (μ.colLen j) := by
  rw [_root_.YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
  have hmaps : ∀ c ∈ μ.cells.filter fun c ↦ c.1 < k, c.2 ∈ Finset.range (μ.rowLen 0) := by
    intro c hc
    rw [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hc
    exact Finset.mem_range.mpr (hc.1.trans_le (μ.rowLen_anti 0 c.1 c.1.zero_le))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact _root_.YoungDiagram.card_filter_fst_lt_filter_snd_eq μ k j

private theorem sum_range_colLen_eq_sum_min_rowLen (μ : YoungDiagram) (k : ℕ) :
    ∑ j ∈ Finset.range k, μ.colLen j =
      ∑ i ∈ Finset.range (μ.colLen 0), min k (μ.rowLen i) := by
  simpa only [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose] using
    sum_range_rowLen_eq_sum_min_colLen μ.transpose k

private theorem card_le_sum_min_of_fiber {w : List α} {k : ℕ}
    {U : Finset (Fin w.length)} {C : Fin k → Finset (Fin w.length)}
    (hU : U = Finset.univ.biUnion C)
    (proj : Fin w.length → ℕ) (M : ℕ) (hM : ∀ p ∈ U, proj p < M)
    (cap : ℕ → ℕ)
    (hpart : ∀ t j, ((C t).filter fun p ↦ proj p = j).card ≤ 1)
    (hcap : ∀ j, (U.filter fun p ↦ proj p = j).card ≤ cap j) :
    U.card ≤ ∑ j ∈ Finset.range M, min k (cap j) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.range M)
    fun p hp ↦ Finset.mem_range.mpr (hM p hp)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine le_min ?_ (hcap j)
  have hsub : U.filter (fun p ↦ proj p = j) ⊆
      Finset.univ.biUnion fun t : Fin k ↦ (C t).filter fun p ↦ proj p = j := by
    intro p hp
    rw [Finset.mem_filter, hU, Finset.mem_biUnion] at hp
    obtain ⟨⟨t, _, hpt⟩, hpj⟩ := hp
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpt, hpj⟩⟩
  calc
    (U.filter fun p ↦ proj p = j).card
        ≤ (Finset.univ.biUnion fun t : Fin k ↦ (C t).filter fun p ↦ proj p = j).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ t : Fin k, ((C t).filter fun p ↦ proj p = j).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin k, 1 := Finset.sum_le_sum fun t _ ↦ hpart t j
    _ = k := by simp

private theorem getElem_lt_of_isTableauRows_col [Preorder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) {r₁ r₂ c : ℕ} (hr : r₂ < r₁) (hr₁ : r₁ < rows.length)
    (hc : c < (rows.getD r₁ []).length) :
    (rows.getD r₂ [])[c]'(by
      have hr₂ : r₂ < rows.length := hr.trans hr₁
      have habove := (pairwise_iff_getElem.mp hrows.isChain.pairwise) r₂ r₁ hr₂ hr₁ hr
      rw [getD_eq_getElem _ _ hr₂]
      rw [getD_eq_getElem _ _ hr₁] at hc
      exact hc.trans_le habove.length_le) <
      (rows.getD r₁ [])[c]'hc := by
  have hr₂ : r₂ < rows.length := hr.trans hr₁
  have habove := (pairwise_iff_getElem.mp hrows.isChain.pairwise) r₂ r₁ hr₂ hr₁ hr
  simp only [getD_eq_getElem _ _ hr₁, getD_eq_getElem _ _ hr₂] at hc ⊢
  exact habove.getElem_lt c (hc.trans_le habove.length_le) hc

private theorem getElem_le_of_isTableauRows_row [Preorder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) {r c₁ c₂ : ℕ} (hr : r < rows.length) (hc : c₁ < c₂)
    (hc₂ : c₂ < (rows.getD r []).length) :
    (rows.getD r [])[c₁]'(hc.trans hc₂) ≤ (rows.getD r [])[c₂]'hc₂ := by
  have hle := sortedLE_iff_pairwise.mp (hrows.sortedLE _ (getElem_mem hr))
  rw [pairwise_iff_getElem] at hle
  simp only [getD_eq_getElem _ _ hr] at hc₂ ⊢
  exact hle c₁ c₂ (hc.trans hc₂) hc₂ hc

private theorem getElem_lt_of_isTableauRows_nodup_row [PartialOrder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) (hnodup : rows.flatten.Nodup) {r c₁ c₂ : ℕ}
    (hr : r < rows.length) (hc : c₁ < c₂) (hc₂ : c₂ < (rows.getD r []).length) :
    (rows.getD r [])[c₁]'(hc.trans hc₂) < (rows.getD r [])[c₂]'hc₂ := by
  have hnd : rows[r].Nodup := (nodup_flatten.mp hnodup).1 _ (getElem_mem hr)
  have hlt := (hrows.sortedLE _ (getElem_mem hr)).sortedLT_of_nodup hnd
  have hpair := sortedLT_iff_pairwise.mp hlt
  rw [pairwise_iff_getElem] at hpair
  simp only [getD_eq_getElem _ _ hr] at hc₂ ⊢
  exact hpair c₁ c₂ (hc.trans hc₂) hc₂ hc

variable [LinearOrder α]

private theorem isIncPosChain_rowWordOfRows_col_ne_of_lt {rows : List (List α)}
    (hrows : rows.IsTableauRows) {S : Finset (Fin (rowWordOfRows rows).length)}
    (hS : IsIncPosChain (rowWordOfRows rows) S) {p₁ p₂ : Fin (rowWordOfRows rows).length}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hlt : p₁ < p₂)
    (hcol : (coordOfPos rows p₁).2 = (coordOfPos rows p₂).2) : False := by
  rcases h1 : coordOfPos rows p₁ with ⟨r₁, c₁⟩
  rcases h2 : coordOfPos rows p₂ with ⟨r₂, c₂⟩
  rw [h1, h2] at hcol
  dsimp only at hcol
  subst c₂
  have hr₁ : r₁ < rows.length := by simpa [h1] using coordOfPos_fst_lt rows p₁
  have hc₁ : c₁ < (rows.getD r₁ []).length := by simpa [h1] using coordOfPos_snd_lt rows p₁
  have hc₂ : c₁ < (rows.getD r₂ []).length := by simpa [h2] using coordOfPos_snd_lt rows p₂
  have hrow : r₂ < r₁ := by
    rcases (coordOfPos_lt_iff rows p₁ p₂).mp hlt with h | ⟨_, hcol_lt⟩
    · simpa [h1, h2] using h
    · simp only [h1, h2] at hcol_lt
      exact absurd hcol_lt (lt_irrefl _)
  have hval := getElem_lt_of_isTableauRows_col hrows hrow hr₁ hc₁
  have hinc := hS hp₁ hp₂ hlt
  rw [getElem_rowWordOfRows_eq rows p₁ hc₁ h1, getElem_rowWordOfRows_eq rows p₂ hc₂ h2] at hinc
  exact absurd (hval.trans hinc) (lt_irrefl _)

private theorem isIncPosChain_rowWordOfRows_col_inj {rows : List (List α)}
    (hrows : rows.IsTableauRows) {S : Finset (Fin (rowWordOfRows rows).length)}
    (hS : IsIncPosChain (rowWordOfRows rows) S) {p₁ p₂ : Fin (rowWordOfRows rows).length}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hcol : (coordOfPos rows p₁).2 = (coordOfPos rows p₂).2) :
    p₁ = p₂ := by
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact absurd hlt (fun h ↦ isIncPosChain_rowWordOfRows_col_ne_of_lt hrows hS hp₁ hp₂ h hcol)
  · rfl
  · exact absurd hgt (fun h ↦
      isIncPosChain_rowWordOfRows_col_ne_of_lt hrows hS hp₂ hp₁ h hcol.symm)

private theorem isDecPosChain_rowWordOfRows_row_ne_of_lt {rows : List (List α)}
    (hrows : rows.IsTableauRows) {S : Finset (Fin (rowWordOfRows rows).length)}
    (hS : IsDecPosChain (rowWordOfRows rows) S) {p₁ p₂ : Fin (rowWordOfRows rows).length}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hlt : p₁ < p₂)
    (hrow : (coordOfPos rows p₁).1 = (coordOfPos rows p₂).1) : False := by
  rcases h1 : coordOfPos rows p₁ with ⟨r₁, c₁⟩
  rcases h2 : coordOfPos rows p₂ with ⟨r₂, c₂⟩
  rw [h1, h2] at hrow
  dsimp only at hrow
  subst r₂
  have hr : r₁ < rows.length := by simpa [h1] using coordOfPos_fst_lt rows p₁
  have hc₁ : c₁ < (rows.getD r₁ []).length := by simpa [h1] using coordOfPos_snd_lt rows p₁
  have hc₂ : c₂ < (rows.getD r₁ []).length := by simpa [h2] using coordOfPos_snd_lt rows p₂
  have hcol : c₁ < c₂ := by
    rcases (coordOfPos_lt_iff rows p₁ p₂).mp hlt with h | ⟨_, hcol_lt⟩
    · simp only [h1, h2] at h
      exact absurd h (lt_irrefl _)
    · simpa [h1, h2] using hcol_lt
  have hval := getElem_le_of_isTableauRows_row hrows hr hcol hc₂
  have hdec := hS hp₁ hp₂ hlt
  rw [getElem_rowWordOfRows_eq rows p₁ hc₁ h1, getElem_rowWordOfRows_eq rows p₂ hc₂ h2] at hdec
  exact absurd (hdec.trans_le hval) (lt_irrefl _)

private theorem isDecPosChain_rowWordOfRows_row_inj {rows : List (List α)}
    (hrows : rows.IsTableauRows) {S : Finset (Fin (rowWordOfRows rows).length)}
    (hS : IsDecPosChain (rowWordOfRows rows) S) {p₁ p₂ : Fin (rowWordOfRows rows).length}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hrow : (coordOfPos rows p₁).1 = (coordOfPos rows p₂).1) :
    p₁ = p₂ := by
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact absurd hlt (fun h ↦ isDecPosChain_rowWordOfRows_row_ne_of_lt hrows hS hp₁ hp₂ h hrow)
  · rfl
  · exact absurd hgt (fun h ↦
      isDecPosChain_rowWordOfRows_row_ne_of_lt hrows hS hp₂ hp₁ h hrow.symm)

/-- **Greene's theorem on a tableau (increasing chains)**: for a duplicate-free tableau `rows`,
the maximum cardinality of a union of `k` strictly increasing subsequences of
`List.rowWordOfRows rows` equals the sum of the lengths of its first `k` rows. -/
theorem maxIncUnion_rowWordOfRows {rows : List (List α)} (hrows : rows.IsTableauRows)
    (hnodup : rows.flatten.Nodup) (k : ℕ) :
    maxIncUnion k (rowWordOfRows rows) = ∑ i ∈ Finset.range k, (rows.getD i []).length := by
  let μ := tableauShape rows hrows
  have hsum_rows : ∑ i ∈ Finset.range k, (rows.getD i []).length =
      ∑ i ∈ Finset.range k, μ.rowLen i :=
    Finset.sum_congr rfl fun i _ ↦ (rowLen_tableauShape hrows i).symm
  rw [hsum_rows]
  refine le_antisymm ?_ ?_
  · obtain ⟨U, ⟨C, hC, hU⟩, hcard⟩ := exists_isIncUnion_card_eq_maxIncUnion k (rowWordOfRows rows)
    rw [← hcard, sum_range_rowLen_eq_sum_min_colLen μ k]
    refine card_le_sum_min_of_fiber hU (fun p ↦ (coordOfPos rows p).2) (μ.rowLen 0)
      (fun p _ ↦ ?_) μ.colLen (fun t j ↦ ?_) (fun j ↦ ?_)
    · have hmem : coordOfPos rows p ∈ μ := (mem_tableauShape_iff hrows).mpr
        ⟨coordOfPos_fst_lt rows p, coordOfPos_snd_lt rows p⟩
      exact (YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le (μ.rowLen_anti 0 _ (Nat.zero_le _))
    · refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      rw [Finset.mem_filter] at hp₁ hp₂
      exact isIncPosChain_rowWordOfRows_col_inj hrows (hC t) hp₁.1 hp₂.1 (hp₁.2.trans hp₂.2.symm)
    · rw [μ.colLen_eq_card]
      refine Finset.card_le_card_of_injOn (coordOfPos rows) (fun p hp ↦ ?_)
        (coordOfPos_injective rows).injOn
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe, YoungDiagram.mem_col_iff]
      exact ⟨(mem_tableauShape_iff hrows).mpr
        ⟨coordOfPos_fst_lt rows p, coordOfPos_snd_lt rows p⟩, hp.2⟩
  · let C : Fin k → Finset (Fin (rowWordOfRows rows).length) := fun t ↦
      Finset.univ.filter fun p ↦ (coordOfPos rows p).1 = t.val
    have hC : ∀ t, IsIncPosChain (rowWordOfRows rows) (C t) := by
      intro t p₁ p₂ hp₁ hp₂ hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, C] at hp₁ hp₂
      rcases h1 : coordOfPos rows p₁ with ⟨r₁, c₁⟩
      rcases h2 : coordOfPos rows p₂ with ⟨r₂, c₂⟩
      rw [h1] at hp₁
      rw [h2] at hp₂
      dsimp only at hp₁ hp₂
      rw [hp₁] at h1
      rw [hp₂] at h2
      have hcol : c₁ < c₂ := by
        rcases (coordOfPos_lt_iff rows p₁ p₂).mp hlt with h | ⟨_, hcol_lt⟩
        · simp only [h1, h2] at h
          exact absurd h (lt_irrefl _)
        · simpa [h1, h2] using hcol_lt
      have ht_lt : t.val < rows.length := by simpa [h1] using coordOfPos_fst_lt rows p₁
      have hc₁ : c₁ < (rows.getD t.val []).length := by simpa [h1] using coordOfPos_snd_lt rows p₁
      have hc₂ : c₂ < (rows.getD t.val []).length := by simpa [h2] using coordOfPos_snd_lt rows p₂
      rw [getElem_rowWordOfRows_eq rows p₁ hc₁ h1, getElem_rowWordOfRows_eq rows p₂ hc₂ h2]
      exact getElem_lt_of_isTableauRows_nodup_row hrows hnodup ht_lt hcol hc₂
    let U := Finset.univ.biUnion C
    have hU : IsIncUnion k (rowWordOfRows rows) U := ⟨C, hC, rfl⟩
    have hcard_eq : ∑ i ∈ Finset.range k, μ.rowLen i = U.card := by
      rw [_root_.YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
      symm
      refine Finset.card_nbij (coordOfPos rows) (fun p hp ↦ ?_)
        (coordOfPos_injective rows).injOn (fun c hc ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter, U, C] at hp
        obtain ⟨t, ht⟩ := hp
        rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells, mem_tableauShape_iff]
        exact ⟨⟨coordOfPos_fst_lt rows p, coordOfPos_snd_lt rows p⟩, ht ▸ t.isLt⟩
      · rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells, mem_tableauShape_iff] at hc
        obtain ⟨⟨hr, hlen⟩, hck⟩ := hc
        obtain ⟨p, hp⟩ := exists_coordOfPos_eq rows hr hlen
        refine ⟨p, ?_, hp⟩
        simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter, U, C]
        exact ⟨⟨c.1, hck⟩, by rw [hp]⟩
    rw [hcard_eq]
    exact hU.card_le_maxIncUnion

/-- **Greene's theorem on a tableau (decreasing chains)**: for any semistandard tableau `rows`,
the maximum cardinality of a union of `k` strictly decreasing subsequences of
`List.rowWordOfRows rows` equals the sum of the lengths of its first `k` columns. -/
theorem maxDecUnion_rowWordOfRows {rows : List (List α)} (hrows : rows.IsTableauRows) (k : ℕ) :
    maxDecUnion k (rowWordOfRows rows) =
      ∑ j ∈ Finset.range k, rows.countP fun row ↦ j < row.length := by
  let μ := tableauShape rows hrows
  have hsum_cols : ∑ j ∈ Finset.range k, rows.countP (fun row ↦ j < row.length) =
      ∑ j ∈ Finset.range k, μ.colLen j :=
    Finset.sum_congr rfl fun j _ ↦ (colLen_tableauShape hrows j).symm
  rw [hsum_cols]
  refine le_antisymm ?_ ?_
  · obtain ⟨U, ⟨C, hC, hU⟩, hcard⟩ := exists_isDecUnion_card_eq_maxDecUnion k (rowWordOfRows rows)
    rw [← hcard, sum_range_colLen_eq_sum_min_rowLen μ k]
    refine card_le_sum_min_of_fiber hU (fun p ↦ (coordOfPos rows p).1) (μ.colLen 0)
      (fun p _ ↦ ?_) μ.rowLen (fun t r ↦ ?_) (fun r ↦ ?_)
    · have hmem : coordOfPos rows p ∈ μ := (mem_tableauShape_iff hrows).mpr
        ⟨coordOfPos_fst_lt rows p, coordOfPos_snd_lt rows p⟩
      exact (YoungDiagram.mem_iff_lt_colLen.mp hmem).trans_le (μ.colLen_anti 0 _ (Nat.zero_le _))
    · refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      rw [Finset.mem_filter] at hp₁ hp₂
      exact isDecPosChain_rowWordOfRows_row_inj hrows (hC t) hp₁.1 hp₂.1 (hp₁.2.trans hp₂.2.symm)
    · rw [μ.rowLen_eq_card]
      refine Finset.card_le_card_of_injOn (coordOfPos rows) (fun p hp ↦ ?_)
        (coordOfPos_injective rows).injOn
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe, YoungDiagram.mem_row_iff]
      exact ⟨(mem_tableauShape_iff hrows).mpr
        ⟨coordOfPos_fst_lt rows p, coordOfPos_snd_lt rows p⟩, hp.2⟩
  · let C : Fin k → Finset (Fin (rowWordOfRows rows).length) := fun t ↦
      Finset.univ.filter fun p ↦ (coordOfPos rows p).2 = t.val
    have hC : ∀ t, IsDecPosChain (rowWordOfRows rows) (C t) := by
      intro t p₁ p₂ hp₁ hp₂ hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, C] at hp₁ hp₂
      rcases h1 : coordOfPos rows p₁ with ⟨r₁, c₁⟩
      rcases h2 : coordOfPos rows p₂ with ⟨r₂, c₂⟩
      rw [h1] at hp₁
      rw [h2] at hp₂
      dsimp only at hp₁ hp₂
      rw [hp₁] at h1
      rw [hp₂] at h2
      have hrow : r₂ < r₁ := by
        rcases (coordOfPos_lt_iff rows p₁ p₂).mp hlt with h | ⟨_, hcol_lt⟩
        · simpa [h1, h2] using h
        · simp only [h1, h2] at hcol_lt
          exact absurd hcol_lt (lt_irrefl _)
      have hr₁ : r₁ < rows.length := by simpa [h1] using coordOfPos_fst_lt rows p₁
      have hc₁ : t.val < (rows.getD r₁ []).length := by simpa [h1] using coordOfPos_snd_lt rows p₁
      have hc₂ : t.val < (rows.getD r₂ []).length := by simpa [h2] using coordOfPos_snd_lt rows p₂
      rw [getElem_rowWordOfRows_eq rows p₁ hc₁ h1, getElem_rowWordOfRows_eq rows p₂ hc₂ h2]
      exact getElem_lt_of_isTableauRows_col hrows hrow hr₁ hc₁
    let U := Finset.univ.biUnion C
    have hU : IsDecUnion k (rowWordOfRows rows) U := ⟨C, hC, rfl⟩
    have hcard_eq : ∑ j ∈ Finset.range k, μ.colLen j = U.card := by
      have htr : ∑ j ∈ Finset.range k, μ.colLen j =
          (μ.transpose.cells.filter fun c ↦ c.1 < k).card := by
        rw [← _root_.YoungDiagram.sum_range_rowLen_eq_card_filter_fst μ.transpose k]
        exact Finset.sum_congr rfl fun j _ ↦ (μ.rowLen_transpose j).symm
      rw [htr]
      symm
      refine Finset.card_nbij (fun p ↦ (coordOfPos rows p).swap) (fun p hp ↦ ?_) ?_ (fun c hc ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter, U, C] at hp
        obtain ⟨t, ht⟩ := hp
        rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
          Prod.swap_swap, mem_tableauShape_iff]
        refine ⟨⟨coordOfPos_fst_lt rows p, coordOfPos_snd_lt rows p⟩, ?_⟩
        change (coordOfPos rows p).2 < k
        rw [ht]
        exact t.isLt
      · intro p₁ _ p₂ _ h
        exact coordOfPos_injective rows (Prod.swap_injective h)
      · rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
          mem_tableauShape_iff] at hc
        obtain ⟨⟨hr, hlen⟩, hck⟩ := hc
        obtain ⟨p, hp⟩ := exists_coordOfPos_eq rows hr hlen
        refine ⟨p, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_filter, U, C]
          refine ⟨⟨c.1, hck⟩, ?_⟩
          have h2 : (coordOfPos rows p).2 = c.1 := by rw [hp]; rfl
          exact h2
        · dsimp only
          rw [hp]
          rfl
    rw [hcard_eq]
    exact hU.card_le_maxDecUnion

end GreeneTableaux

/-! ### Greene's Theorem for Words and Young Diagrams -/

section GreeneWords

variable {α : Type*} [LinearOrder α]

/-- **Greene's theorem (increasing part)**: for a duplicate-free word `w`, the maximum
cardinality of a union of `k` strictly increasing subsequences of `w` equals the sum of the
lengths of the first `k` rows of `(TauCeti.robinsonSchensted w).1`. -/
theorem maxIncUnion_robinsonSchensted (k : ℕ) {w : List α} (hw : w.Nodup) :
    maxIncUnion k w =
      ∑ i ∈ Finset.range k, ((TauCeti.robinsonSchensted w).1.getD i []).length := by
  rw [(knuthEquiv_rowWordOfRows_robinsonSchensted hw).maxIncUnion_eq]
  exact maxIncUnion_rowWordOfRows (TauCeti.isTableauRows_robinsonSchensted_fst w)
    ((TauCeti.flatten_robinsonSchensted_fst_perm w).nodup_iff.mpr hw) k

/-- **Greene's theorem in `YoungDiagram` form (row lengths)**: for a duplicate-free word `w`,
`List.maxIncUnion k w` equals the sum of the first `k` row lengths of the shape of
`(TauCeti.robinsonSchensted w).1`. -/
theorem maxIncUnion_eq_sum_rowLen (k : ℕ) {w : List α} (hw : w.Nodup) :
    maxIncUnion k w =
      ∑ i ∈ Finset.range k,
        (tableauShape (TauCeti.robinsonSchensted w).1
          (TauCeti.isTableauRows_robinsonSchensted_fst w)).rowLen i := by
  rw [maxIncUnion_robinsonSchensted k hw]
  exact Finset.sum_congr rfl fun i _ ↦
    (rowLen_tableauShape (TauCeti.isTableauRows_robinsonSchensted_fst w) i).symm

/-- **Greene's theorem (decreasing part)**: for a duplicate-free word `w`, the maximum
cardinality of a union of `k` strictly decreasing subsequences of `w` equals the sum of the
lengths of the first `k` columns of `(TauCeti.robinsonSchensted w).1`. -/
theorem maxDecUnion_robinsonSchensted (k : ℕ) {w : List α} (hw : w.Nodup) :
    maxDecUnion k w =
      ∑ j ∈ Finset.range k,
        ((TauCeti.robinsonSchensted w).1.countP fun row ↦ j < row.length) := by
  rw [(knuthEquiv_rowWordOfRows_robinsonSchensted hw).maxDecUnion_eq]
  exact maxDecUnion_rowWordOfRows (TauCeti.isTableauRows_robinsonSchensted_fst w) k

/-- **Greene's theorem in `YoungDiagram` form (column lengths)**: for a duplicate-free word `w`,
`List.maxDecUnion k w` equals the sum of the first `k` column lengths of the shape of
`(TauCeti.robinsonSchensted w).1`. -/
theorem maxDecUnion_eq_sum_colLen (k : ℕ) {w : List α} (hw : w.Nodup) :
    maxDecUnion k w =
      ∑ j ∈ Finset.range k,
        (tableauShape (TauCeti.robinsonSchensted w).1
          (TauCeti.isTableauRows_robinsonSchensted_fst w)).colLen j := by
  rw [maxDecUnion_robinsonSchensted k hw]
  exact Finset.sum_congr rfl fun j _ ↦
    (colLen_tableauShape (TauCeti.isTableauRows_robinsonSchensted_fst w) j).symm

/-- **Row-length difference formula**: for a duplicate-free word `w`, the `k`-th row length of
the insertion tableau shape equals `List.maxIncUnion (k + 1) w - List.maxIncUnion k w`. -/
theorem rowLen_tableauShape_robinsonSchensted (k : ℕ) {w : List α} (hw : w.Nodup) :
    (tableauShape (TauCeti.robinsonSchensted w).1
      (TauCeti.isTableauRows_robinsonSchensted_fst w)).rowLen k =
        maxIncUnion (k + 1) w - maxIncUnion k w := by
  rw [maxIncUnion_eq_sum_rowLen (k + 1) hw, maxIncUnion_eq_sum_rowLen k hw,
    Finset.sum_range_succ, Nat.add_sub_cancel_left]

/-- **Column-length difference formula**: for a duplicate-free word `w`, the `k`-th column length
of the insertion tableau shape equals `List.maxDecUnion (k + 1) w - List.maxDecUnion k w`. -/
theorem colLen_tableauShape_robinsonSchensted (k : ℕ) {w : List α} (hw : w.Nodup) :
    (tableauShape (TauCeti.robinsonSchensted w).1
      (TauCeti.isTableauRows_robinsonSchensted_fst w)).colLen k =
        maxDecUnion (k + 1) w - maxDecUnion k w := by
  rw [maxDecUnion_eq_sum_colLen (k + 1) hw, maxDecUnion_eq_sum_colLen k hw,
    Finset.sum_range_succ, Nat.add_sub_cancel_left]

/-- Dual `k = 1` specialization of Greene's theorem: for a duplicate-free word `w`, the longest
strictly decreasing subsequence length `List.maxDecUnion 1 w` equals the number of rows of
`(TauCeti.robinsonSchensted w).1`. -/
theorem maxDecUnion_one_eq_length_robinsonSchensted {w : List α} (hw : w.Nodup) :
    maxDecUnion 1 w = (TauCeti.robinsonSchensted w).1.length := by
  rw [maxDecUnion_robinsonSchensted 1 hw, Finset.sum_range_one, countP_eq_length]
  intro row hrow
  exact decide_eq_true
    (length_pos_iff.mpr fun hnil ↦ (TauCeti.isTableauRows_robinsonSchensted_fst w).nil_notMem
      (hnil ▸ hrow))

end GreeneWords

end List

/-! ### Permutation Specializations for `TauCeti.rsk` -/

namespace Equiv.Perm

open List TauCeti

/-- The Young diagram of the Robinson--Schensted shape partition `(TauCeti.rsk n σ).1` agrees
with `List.tableauShape` of the word-level insertion tableau
`(TauCeti.robinsonSchensted (List.ofFn σ)).1`. -/
theorem ofPartition_rsk_fst_eq_tableauShape {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    YoungDiagram.ofPartition (TauCeti.rsk n σ).1 =
      List.tableauShape (TauCeti.robinsonSchensted (List.ofFn σ)).1
        (TauCeti.isTableauRows_robinsonSchensted_fst (List.ofFn σ)) := by
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLens =
    (List.tableauShape (TauCeti.robinsonSchensted (List.ofFn σ)).1
      (TauCeti.isTableauRows_robinsonSchensted_fst (List.ofFn σ))).rowLens
  rw [rowLens_ofPartition_rsk_apply σ, List.rowLens_tableauShape]

/-- For any permutation `σ : Equiv.Perm (Fin n)`, the sum of the first `k` row lengths of its RSK
shape equals `List.maxIncUnion k (List.ofFn σ)`. -/
theorem sum_range_rowLen_ofPartition_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ∑ i ∈ Finset.range k, (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen i =
      List.maxIncUnion k (List.ofFn σ) := by
  rw [ofPartition_rsk_fst_eq_tableauShape σ]
  exact (List.maxIncUnion_eq_sum_rowLen k (List.nodup_ofFn.mpr σ.injective)).symm

/-- For any permutation `σ : Equiv.Perm (Fin n)`, the sum of the first `k` column lengths of its
RSK shape equals `List.maxDecUnion k (List.ofFn σ)`. -/
theorem sum_range_colLen_ofPartition_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ∑ j ∈ Finset.range k, (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).colLen j =
      List.maxDecUnion k (List.ofFn σ) := by
  rw [ofPartition_rsk_fst_eq_tableauShape σ]
  exact (List.maxDecUnion_eq_sum_colLen k (List.nodup_ofFn.mpr σ.injective)).symm

/-- For any permutation `σ : Equiv.Perm (Fin n)`, the `i`-th row length of its RSK shape equals
`List.maxIncUnion (i + 1) (List.ofFn σ) - List.maxIncUnion i (List.ofFn σ)`. -/
theorem rowLen_ofPartition_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen i =
      List.maxIncUnion (i + 1) (List.ofFn σ) - List.maxIncUnion i (List.ofFn σ) := by
  rw [ofPartition_rsk_fst_eq_tableauShape σ]
  exact List.rowLen_tableauShape_robinsonSchensted i (List.nodup_ofFn.mpr σ.injective)

/-- For any permutation `σ : Equiv.Perm (Fin n)`, the `j`-th column length of its RSK shape equals
`List.maxDecUnion (j + 1) (List.ofFn σ) - List.maxDecUnion j (List.ofFn σ)`. -/
theorem colLen_ofPartition_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).colLen j =
      List.maxDecUnion (j + 1) (List.ofFn σ) - List.maxDecUnion j (List.ofFn σ) := by
  rw [ofPartition_rsk_fst_eq_tableauShape σ]
  exact List.colLen_tableauShape_robinsonSchensted j (List.nodup_ofFn.mpr σ.injective)

end Equiv.Perm

/-! ### Concrete Witnesses -/

section Witnesses

private theorem robinsonSchensted_fst_append_singleton {α : Type*} [LinearOrder α]
    (w : List α) (x : α) :
    (TauCeti.robinsonSchensted (w ++ [x])).1 =
      TauCeti.rowInsert x (TauCeti.robinsonSchensted w).1 :=
  congrArg Prod.fst (TauCeti.robinsonSchensted_append_singleton w x)

private theorem robinsonSchensted_fst_singleton {α : Type*} [LinearOrder α] (x : α) :
    (TauCeti.robinsonSchensted [x]).1 = [[x]] := by
  rw [show [x] = [] ++ [x] from rfl, robinsonSchensted_fst_append_singleton,
    congrArg Prod.fst TauCeti.robinsonSchensted_nil, TauCeti.rowInsert_nil]
  rfl

private theorem rowInsert_cons_none_eq {α : Type*} [LinearOrder α] {x : α} {row : List α}
    (rows : List (List α)) (h : ∀ z ∈ row, z ≤ x) :
    TauCeti.rowInsert x (row :: rows) = (row ++ [x]) :: rows := by
  have hb := TauCeti.rowBump_of_forall_le x row h
  rw [TauCeti.rowInsert_cons_of_eq_none rows (by rw [hb]), congrArg Prod.fst hb]

private theorem rowInsert_cons_some_eq {α : Type*} [LinearOrder α] {x y : α}
    {row row' : List α} (rows : List (List α)) (hb : TauCeti.rowBump x row = (row', some y)) :
    TauCeti.rowInsert x (row :: rows) = row' :: TauCeti.rowInsert y rows := by
  rw [TauCeti.rowInsert_cons_of_eq_some rows (by rw [hb]), congrArg Prod.fst hb]

namespace List

/-- Concrete witness of Knuth--Schensted and Greene's theorem on `w = [3, 1, 4, 2]`:
its insertion tableau is `[[1, 2], [3, 4]]` (shape `(2, 2)`), `w` is Knuth-equivalent to the
row word `[3, 4, 1, 2]`, and `maxIncUnion` / `maxDecUnion` take values `(2, 4)` and `(2, 4)` at
`k = 1, 2`. -/
theorem greene_witness_threeOneFourTwo :
    (TauCeti.robinsonSchensted ([3, 1, 4, 2] : List ℕ)).1 = [[1, 2], [3, 4]] ∧
      KnuthEquiv ([3, 1, 4, 2] : List ℕ) [3, 4, 1, 2] ∧
      maxIncUnion 1 ([3, 1, 4, 2] : List ℕ) = 2 ∧
      maxIncUnion 2 ([3, 1, 4, 2] : List ℕ) = 4 ∧
      maxDecUnion 1 ([3, 1, 4, 2] : List ℕ) = 2 ∧
      maxDecUnion 2 ([3, 1, 4, 2] : List ℕ) = 4 := by
  have hnodup : ([3, 1, 4, 2] : List ℕ).Nodup := by decide
  have h1 := robinsonSchensted_fst_singleton (3 : ℕ)
  have h2 : (TauCeti.robinsonSchensted ([3, 1] : List ℕ)).1 = [[1], [3]] := by
    rw [show ([3, 1] : List ℕ) = [3] ++ [1] from rfl, robinsonSchensted_fst_append_singleton,
      h1, rowInsert_cons_some_eq _ (TauCeti.rowBump_cons_of_lt [] (by decide)),
      TauCeti.rowInsert_nil]
  have h3 : (TauCeti.robinsonSchensted ([3, 1, 4] : List ℕ)).1 = [[1, 4], [3]] := by
    rw [show ([3, 1, 4] : List ℕ) = [3, 1] ++ [4] from rfl,
      robinsonSchensted_fst_append_singleton, h2, rowInsert_cons_none_eq _ (by decide)]
    rfl
  have hrs : (TauCeti.robinsonSchensted ([3, 1, 4, 2] : List ℕ)).1 = [[1, 2], [3, 4]] := by
    have hb0 : TauCeti.rowBump (2 : ℕ) [1, 4] = ([1, 2], some 4) := by
      rw [TauCeti.rowBump_cons_of_le [4] (by decide), TauCeti.rowBump_cons_of_lt [] (by decide)]
    rw [show ([3, 1, 4, 2] : List ℕ) = [3, 1, 4] ++ [2] from rfl,
      robinsonSchensted_fst_append_singleton, h3, rowInsert_cons_some_eq _ hb0,
      rowInsert_cons_none_eq _ (by decide)]
    rfl
  have hknuth : KnuthEquiv ([3, 1, 4, 2] : List ℕ) [3, 4, 1, 2] := by
    simpa [hrs, rowWordOfRows_def] using knuthEquiv_rowWordOfRows_robinsonSchensted hnodup
  refine ⟨hrs, hknuth, ?_, ?_, ?_, ?_⟩
  · rw [maxIncUnion_robinsonSchensted 1 hnodup, hrs]; decide
  · rw [maxIncUnion_robinsonSchensted 2 hnodup, hrs]; decide
  · rw [maxDecUnion_robinsonSchensted 1 hnodup, hrs]; decide
  · rw [maxDecUnion_robinsonSchensted 2 hnodup, hrs]; decide

/-- Asymmetric concrete witness on `w = [2, 4, 1, 5, 3]`: its insertion tableau is
`[[1, 3, 5], [2, 4]]` (shape `(3, 2)` with conjugate `(2, 2, 1)`), separating the increasing-union
profile `(3, 5)` from the decreasing-union profile `(2, 4, 5)`. -/
theorem greene_witness_twoFourOneFiveThree :
    (TauCeti.robinsonSchensted ([2, 4, 1, 5, 3] : List ℕ)).1 = [[1, 3, 5], [2, 4]] ∧
      maxIncUnion 1 ([2, 4, 1, 5, 3] : List ℕ) = 3 ∧
      maxIncUnion 2 ([2, 4, 1, 5, 3] : List ℕ) = 5 ∧
      maxDecUnion 1 ([2, 4, 1, 5, 3] : List ℕ) = 2 ∧
      maxDecUnion 2 ([2, 4, 1, 5, 3] : List ℕ) = 4 ∧
      maxDecUnion 3 ([2, 4, 1, 5, 3] : List ℕ) = 5 := by
  have hnodup : ([2, 4, 1, 5, 3] : List ℕ).Nodup := by decide
  have h1 := robinsonSchensted_fst_singleton (2 : ℕ)
  have h2 : (TauCeti.robinsonSchensted ([2, 4] : List ℕ)).1 = [[2, 4]] := by
    rw [show ([2, 4] : List ℕ) = [2] ++ [4] from rfl, robinsonSchensted_fst_append_singleton,
      h1, rowInsert_cons_none_eq _ (by decide)]
  have h3 : (TauCeti.robinsonSchensted ([2, 4, 1] : List ℕ)).1 = [[1, 4], [2]] := by
    rw [show ([2, 4, 1] : List ℕ) = [2, 4] ++ [1] from rfl,
      robinsonSchensted_fst_append_singleton, h2,
      rowInsert_cons_some_eq _ (TauCeti.rowBump_cons_of_lt [4] (by decide)),
      TauCeti.rowInsert_nil]
  have h4 : (TauCeti.robinsonSchensted ([2, 4, 1, 5] : List ℕ)).1 = [[1, 4, 5], [2]] := by
    rw [show ([2, 4, 1, 5] : List ℕ) = [2, 4, 1] ++ [5] from rfl,
      robinsonSchensted_fst_append_singleton, h3, rowInsert_cons_none_eq _ (by decide)]
    rfl
  have hrs : (TauCeti.robinsonSchensted ([2, 4, 1, 5, 3] : List ℕ)).1 = [[1, 3, 5], [2, 4]] := by
    have hb0 : TauCeti.rowBump (3 : ℕ) [1, 4, 5] = ([1, 3, 5], some 4) := by
      rw [TauCeti.rowBump_cons_of_le [4, 5] (by decide),
        TauCeti.rowBump_cons_of_lt [5] (by decide)]
    rw [show ([2, 4, 1, 5, 3] : List ℕ) = [2, 4, 1, 5] ++ [3] from rfl,
      robinsonSchensted_fst_append_singleton, h4, rowInsert_cons_some_eq _ hb0,
      rowInsert_cons_none_eq _ (by decide)]
    rfl
  refine ⟨hrs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [maxIncUnion_robinsonSchensted 1 hnodup, hrs]; decide
  · rw [maxIncUnion_robinsonSchensted 2 hnodup, hrs]; decide
  · rw [maxDecUnion_robinsonSchensted 1 hnodup, hrs]; decide
  · rw [maxDecUnion_robinsonSchensted 2 hnodup, hrs]; decide
  · rw [maxDecUnion_robinsonSchensted 3 hnodup, hrs]; decide

end List

namespace Equiv.Perm

/-- Concrete permutation witness in `Equiv.Perm (Fin 4)`: for the 4-cycle
`σ = Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1` (with one-line notation `[2, 0, 3, 1]`),
its RSK Young diagram has row lengths `rowLen 0 = 2`, `rowLen 1 = 2` and column lengths
`colLen 0 = 2`, `colLen 1 = 2`. -/
theorem greene_witness_finFour :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1
    (YoungDiagram.ofPartition (TauCeti.rsk 4 σ).1).rowLen 0 = 2 ∧
      (YoungDiagram.ofPartition (TauCeti.rsk 4 σ).1).rowLen 1 = 2 ∧
      (YoungDiagram.ofPartition (TauCeti.rsk 4 σ).1).colLen 0 = 2 ∧
      (YoungDiagram.ofPartition (TauCeti.rsk 4 σ).1).colLen 1 = 2 := by
  intro σ
  have hσ : List.ofFn σ = [2, 0, 3, 1] := by decide
  have h1 := robinsonSchensted_fst_singleton (2 : Fin 4)
  have h2 : (TauCeti.robinsonSchensted ([2, 0] : List (Fin 4))).1 = [[0], [2]] := by
    rw [show ([2, 0] : List (Fin 4)) = [2] ++ [0] from rfl,
      robinsonSchensted_fst_append_singleton, h1,
      rowInsert_cons_some_eq _ (TauCeti.rowBump_cons_of_lt [] (by decide)),
      TauCeti.rowInsert_nil]
  have h3 : (TauCeti.robinsonSchensted ([2, 0, 3] : List (Fin 4))).1 = [[0, 3], [2]] := by
    rw [show ([2, 0, 3] : List (Fin 4)) = [2, 0] ++ [3] from rfl,
      robinsonSchensted_fst_append_singleton, h2, rowInsert_cons_none_eq _ (by decide)]
    rfl
  have hrs : (TauCeti.robinsonSchensted (List.ofFn σ)).1 = [[0, 1], [2, 3]] := by
    have hb0 : TauCeti.rowBump (1 : Fin 4) [0, 3] = ([0, 1], some 3) := by
      rw [TauCeti.rowBump_cons_of_le [3] (by decide), TauCeti.rowBump_cons_of_lt [] (by decide)]
    rw [hσ, show ([2, 0, 3, 1] : List (Fin 4)) = [2, 0, 3] ++ [1] from rfl,
      robinsonSchensted_fst_append_singleton, h3, rowInsert_cons_some_eq _ hb0,
      rowInsert_cons_none_eq _ (by decide)]
    rfl
  have hnd : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rowLen_ofPartition_rsk, List.maxIncUnion_robinsonSchensted 1 hnd,
      List.maxIncUnion_zero, hrs]
    decide
  · rw [rowLen_ofPartition_rsk, List.maxIncUnion_robinsonSchensted 2 hnd,
      List.maxIncUnion_robinsonSchensted 1 hnd, hrs]
    decide
  · rw [colLen_ofPartition_rsk, List.maxDecUnion_robinsonSchensted 1 hnd,
      List.maxDecUnion_zero, hrs]
    decide
  · rw [colLen_ofPartition_rsk, List.maxDecUnion_robinsonSchensted 2 hnd,
      List.maxDecUnion_robinsonSchensted 1 hnd, hrs]
    decide

end Equiv.Perm

end Witnesses
