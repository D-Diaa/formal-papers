module

public import PaperLib.Combinatorics.Young.GrowthLocalRule
public import TauCeti.Combinatorics.Young.LongestSubsequence
public import TauCeti.Combinatorics.Young.Schensted.Shape
public import TauCeti.Combinatorics.Young.VerticalStrip

import TauCeti.Combinatorics.Young.Schensted.Bumping

/-!
# Rectangular 01-Grid Growth Diagrams and Chain Characterizations

This module proves Fomin–Krattenthaler's theorem identifying rectangular `01`-grid growth diagrams
with Robinson–Schensted insertion tableau shapes and characterizes the first row length and first
column height via north-east and south-east chains.

## Main declarations

* `YoungDiagram.rectGrowth`, `YoungDiagram.rectGrowth_zero_left`,
  `YoungDiagram.rectGrowth_zero_right`, `YoungDiagram.rectGrowth_succ_succ`,
  `YoungDiagram.interlacedBy_rectGrowth`, `YoungDiagram.isVerticalStrip_rectGrowth`.
* `YoungDiagram.rectRowWord`, `YoungDiagram.rectRowWord_def`, `YoungDiagram.rectRowWord_zero_right`,
  `YoungDiagram.rectRowWord_succ_right`,
  `YoungDiagram.rectGrowth_eq_tableauShape_robinsonSchensted`.
* `YoungDiagram.IsRectNEChain`, `YoungDiagram.isRectNEChain_def`, `YoungDiagram.isRectNEChain_iff`,
  `YoungDiagram.IsRectSEChain`, `YoungDiagram.isRectSEChain_def`, `YoungDiagram.isRectSEChain_iff`.
* `YoungDiagram.exists_isRectNEChain_length_iff_le_rowLen_rectGrowth`,
  `YoungDiagram.exists_isRectSEChain_length_iff_le_colLen_rectGrowth`.
-/

public section

namespace YoungDiagram

section RectangularGrowth

/-- Rectangular growth diagram on `ℕ × ℕ` generated from `⊥` on the axes by `growthForward`. -/
noncomputable def rectGrowth (M : ℕ → ℕ → ℕ) : ℕ → ℕ → YoungDiagram
  | 0, _ => ⊥
  | _ + 1, 0 => ⊥
  | x + 1, y + 1 =>
      growthForward (rectGrowth M x y) (rectGrowth M (x + 1) y) (rectGrowth M x (y + 1)) (M x y)

/-- `YoungDiagram.rectGrowth` vanishes on the left boundary `x = 0`. -/
@[simp]
theorem rectGrowth_zero_left (M : ℕ → ℕ → ℕ) (y : ℕ) : rectGrowth M 0 y = ⊥ := by
  cases y <;> rw [rectGrowth]

/-- `YoungDiagram.rectGrowth` vanishes on the bottom boundary `y = 0`. -/
@[simp]
theorem rectGrowth_zero_right (M : ℕ → ℕ → ℕ) (x : ℕ) : rectGrowth M x 0 = ⊥ := by
  cases x <;> rw [rectGrowth]

/-- Recursive step of `YoungDiagram.rectGrowth` at interior corner `(x + 1, y + 1)`. -/
@[simp]
theorem rectGrowth_succ_succ (M : ℕ → ℕ → ℕ) (x y : ℕ) :
    rectGrowth M (x + 1) (y + 1) =
      growthForward (rectGrowth M x y) (rectGrowth M (x + 1) y)
        (rectGrowth M x (y + 1)) (M x y) := by rw [rectGrowth]

private lemma rectGrowth_invariants {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1) :
    ∀ y x : ℕ, (rectGrowth M (x + 1) y).InterlacedBy (rectGrowth M x y) ∧
      (rectGrowth M x (y + 1)).IsVerticalStrip (rectGrowth M x y) := by
  have hinter : ∀ y x : ℕ, (rectGrowth M (x + 1) y).InterlacedBy (rectGrowth M x y) := by
    intro y; induction y with
    | zero => intro x; simp [interlacedBy_iff]
    | succ y ihy =>
      have hboth : ∀ x : ℕ, (rectGrowth M x (y + 1)).IsVerticalStrip (rectGrowth M x y) ∧
          (0 < x → (rectGrowth M x (y + 1)).InterlacedBy (rectGrowth M (x - 1) (y + 1))) := by
        intro x; induction x with
        | zero => simp [isVerticalStrip_iff]
        | succ x ihx =>
          rw [rectGrowth_succ_succ]
          exact ⟨isVerticalStrip_growthForward (ihy x) ihx.1 (hM x y),
            fun _ ↦ interlacedBy_growthForward (M x y) (ihy x) ihx.1⟩
      exact fun x ↦ (hboth (x + 1)).2 (Nat.succ_pos x)
  intro y x; refine ⟨hinter y x, ?_⟩
  induction x with
  | zero => simp [isVerticalStrip_iff]
  | succ x ihx =>
    rw [rectGrowth_succ_succ]; exact isVerticalStrip_growthForward (hinter y x) ihx (hM x y)

/-- Horizontal interlacing along every step `(x, y) → (x + 1, y)` of a `01`-grid. -/
theorem interlacedBy_rectGrowth {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1) (x y : ℕ) :
    (rectGrowth M (x + 1) y).InterlacedBy (rectGrowth M x y) :=
  (rectGrowth_invariants hM y x).1

/-- Vertical-strip growth along every step `(x, y) → (x, y + 1)` of a `01`-grid. -/
theorem isVerticalStrip_rectGrowth {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1) (x y : ℕ) :
    (rectGrowth M x (y + 1)).IsVerticalStrip (rectGrowth M x y) :=
  (rectGrowth_invariants hM y x).2

/-- Row reading word of `M` on `[0, X) × [0, Y)`, scanning `y = 0, …, Y - 1` and decreasing
`x`. -/
def rectRowWord (M : ℕ → ℕ → ℕ) (X Y : ℕ) : List ℕ :=
  (List.range Y).flatMap fun y ↦ ((List.range X).reverse.filter fun x ↦ M x y = 1)

/-- Explicit formula for `YoungDiagram.rectRowWord`. -/
theorem rectRowWord_def (M : ℕ → ℕ → ℕ) (X Y : ℕ) :
    rectRowWord M X Y =
      (List.range Y).flatMap fun y ↦ ((List.range X).reverse.filter fun x ↦ M x y = 1) := by rfl

/-- The row reading word of an empty-height rectangle is `[]`. -/
@[simp]
theorem rectRowWord_zero_right (M : ℕ → ℕ → ℕ) (X : ℕ) : rectRowWord M X 0 = [] := by rfl

/-- Extending the height of `YoungDiagram.rectRowWord` appends the `Y`-th row scan. -/
theorem rectRowWord_succ_right (M : ℕ → ℕ → ℕ) (X Y : ℕ) :
    rectRowWord M X (Y + 1) =
      rectRowWord M X Y ++ ((List.range X).reverse.filter fun x ↦ M x Y = 1) := by
  simp [rectRowWord, List.range_succ]

private lemma sortedLE_split_lt (x : ℕ) {row : List ℕ} (hrow : row.SortedLE) :
    row = row.filter (· < x) ++ row.filter (fun a ↦ ¬ a < x) := by
  induction row with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨hhead, htail⟩ := List.sortedLE_cons.mp hrow
    by_cases hax : a < x
    · rw [List.filter_cons, List.filter_cons, decide_eq_true hax,
        decide_eq_false (not_not.mpr hax)]
      exact congrArg (a :: ·) (ih htail)
    · have hall : ∀ b ∈ rest, ¬ b < x := fun b hb hbx ↦ hax (lt_of_le_of_lt (hhead b hb) hbx)
      have hflt : rest.filter (· < x) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb ↦ by simpa using hall b hb
      have hfge : rest.filter (fun b ↦ ¬ b < x) = rest :=
        List.filter_eq_self.mpr fun b hb ↦ decide_eq_true (hall b hb)
      rw [List.filter_cons, List.filter_cons, decide_eq_false hax, decide_eq_true hax, hflt, hfge]
      rfl

private lemma getD_rowInsert_nil_of_forall_nil (a : ℕ) {Q : List (List ℕ)}
    (hQ : ∀ i, Q.getD i [] = []) (i : ℕ) :
    (TauCeti.rowInsert a Q).getD i [] = (TauCeti.rowInsert a []).getD i [] := by
  cases Q with
  | nil => rfl
  | cons q Q' =>
    have hq : q = [] := hQ 0; subst hq
    rw [TauCeti.rowInsert_nil,
      TauCeti.rowInsert_cons_of_eq_none _ (by simp [TauCeti.rowBump_nil]), TauCeti.rowBump_nil]
    cases i with | zero => rfl | succ i => simpa using hQ (i + 1)

private lemma getD_rowInsert_congr (a : ℕ) {P Q : List (List ℕ)}
    (hPQ : ∀ i, P.getD i [] = Q.getD i []) (i : ℕ) :
    (TauCeti.rowInsert a P).getD i [] = (TauCeti.rowInsert a Q).getD i [] := by
  induction P generalizing a Q i with
  | nil => exact (getD_rowInsert_nil_of_forall_nil a (fun j ↦ (hPQ j).symm) i).symm
  | cons p P' ih =>
    cases Q with
    | nil => exact getD_rowInsert_nil_of_forall_nil a hPQ i
    | cons q Q' =>
      have hpq : p = q := hPQ 0; subst hpq
      cases hb : (TauCeti.rowBump a p).2 with
      | none =>
        rw [TauCeti.rowInsert_cons_of_eq_none _ hb, TauCeti.rowInsert_cons_of_eq_none _ hb]
        cases i with | zero => rfl | succ i => exact hPQ (i + 1)
      | some b =>
        rw [TauCeti.rowInsert_cons_of_eq_some _ hb, TauCeti.rowInsert_cons_of_eq_some _ hb]
        cases i with | zero => rfl | succ i => exact ih b (fun j ↦ hPQ (j + 1)) i

private lemma filter_lt_rowBump_of_le {x a : ℕ} (hxa : x ≤ a) {row : List ℕ}
    (hrow : row.SortedLE) :
    (TauCeti.rowBump a row).1.filter (· < x) = row.filter (· < x) := by
  let low := row.filter (· < x)
  let high := row.filter (fun z ↦ ¬ z < x)
  have hsplit : row = low ++ high := sortedLE_split_lt x hrow
  have hlow_le : ∀ z ∈ low, z ≤ a := fun z hz ↦
    le_of_lt (lt_of_lt_of_le (by simpa using (List.mem_filter.mp hz).2) hxa)
  have hhigh_ge : ∀ z ∈ high, x ≤ z := fun z hz ↦
    not_lt.mp (by simpa using (List.mem_filter.mp hz).2)
  have hbump : TauCeti.rowBump a row =
      (low ++ (TauCeti.rowBump a high).1, (TauCeti.rowBump a high).2) := by
    conv_lhs => rw [hsplit]
    exact TauCeti.rowBump_append a low high hlow_le
  have hb1_flt : (TauCeti.rowBump a high).1.filter (· < x) = [] := by
    rw [List.filter_eq_nil_iff]; intro z hz
    rcases List.mem_cons.mp ((TauCeti.rowBump_perm a high).subset
      (List.mem_append_left _ hz)) with rfl | hz_high
    · simpa using hxa
    · simpa using hhigh_ge z hz_high
  have hlow_flt : low.filter (· < x) = low :=
    List.filter_eq_self.mpr fun z hz ↦ (List.mem_filter.mp hz).2
  rw [congrArg Prod.fst hbump, List.filter_append, hlow_flt, hb1_flt, List.append_nil]

private lemma filter_lt_getD_rowInsert_of_le {x a : ℕ} (hxa : x ≤ a) {rows : List (List ℕ)}
    (hrows : ∀ r ∈ rows, r.SortedLE) (i : ℕ) :
    ((TauCeti.rowInsert a rows).getD i []).filter (· < x) = (rows.getD i []).filter (· < x) := by
  induction rows generalizing a i with
  | nil =>
    rw [TauCeti.rowInsert_nil]
    cases i with | zero => simp [not_lt.mpr hxa] | succ _ => rfl
  | cons row rest ih =>
    have hrow := hrows row (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, r.SortedLE := fun r hr ↦ hrows r (List.mem_cons_of_mem row hr)
    cases hb : (TauCeti.rowBump a row).2 with
    | none =>
      rw [TauCeti.rowInsert_cons_of_eq_none _ hb]
      cases i with | zero => exact filter_lt_rowBump_of_le hxa hrow | succ _ => rfl
    | some b =>
      rw [TauCeti.rowInsert_cons_of_eq_some _ hb]
      cases i with
      | zero => exact filter_lt_rowBump_of_le hxa hrow
      | succ i => exact ih (hxa.trans (TauCeti.lt_of_rowBump_snd_eq_some hb).le) hrest i

private lemma getD_map_filter_lt (x : ℕ) (rows : List (List ℕ)) (i : ℕ) :
    (rows.map (List.filter (· < x))).getD i [] = (rows.getD i []).filter (· < x) := by
  induction rows generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ i => exact ih i

private lemma filter_lt_getD_rowInsert_of_lt {x a : ℕ} (hax : a < x) {rows : List (List ℕ)}
    (hrows : ∀ r ∈ rows, r.SortedLE) (i : ℕ) :
    ((TauCeti.rowInsert a rows).getD i []).filter (· < x) =
      (TauCeti.rowInsert a (rows.map (List.filter (· < x)))).getD i [] := by
  induction rows generalizing a i with
  | nil =>
    rw [List.map_nil, TauCeti.rowInsert_nil]
    cases i with | zero => simp [hax] | succ _ => rfl
  | cons row rest ih =>
    have hrow := hrows row (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, r.SortedLE := fun r hr ↦ hrows r (List.mem_cons_of_mem row hr)
    let low := row.filter (· < x)
    let high := row.filter (fun z ↦ ¬ z < x)
    have hsplit : row = low ++ high := sortedLE_split_lt x hrow
    have hhigh_ge : ∀ z ∈ high, x ≤ z := fun z hz ↦
      not_lt.mp (by simpa using (List.mem_filter.mp hz).2)
    have hlow_flt : low.filter (· < x) = low :=
      List.filter_eq_self.mpr fun z hz ↦ (List.mem_filter.mp hz).2
    have hhigh_flt : high.filter (· < x) = [] :=
      List.filter_eq_nil_iff.mpr fun z hz ↦ by simpa using hhigh_ge z hz
    rw [List.map_cons]
    change _ = (TauCeti.rowInsert a (low :: rest.map (List.filter (· < x)))).getD i []
    cases hblow : (TauCeti.rowBump a low).2 with
    | some b =>
      have hbx : b < x := by
        simpa using (List.mem_filter.mp (TauCeti.mem_of_rowBump_snd_eq_some hblow)).2
      have hb_row : TauCeti.rowBump a row = ((TauCeti.rowBump a low).1 ++ high, some b) := by
        conv_lhs => rw [hsplit]
        exact TauCeti.rowBump_append_of_snd_eq_some hblow high
      have hb1_flt : (TauCeti.rowBump a low).1.filter (· < x) = (TauCeti.rowBump a low).1 := by
        rw [List.filter_eq_self]; intro z hz
        rcases List.mem_cons.mp ((TauCeti.rowBump_perm a low).subset
          (List.mem_append_left _ hz)) with rfl | hz_low
        · exact decide_eq_true hax
        · exact (List.mem_filter.mp hz_low).2
      rw [TauCeti.rowInsert_cons_of_eq_some _ (congrArg Prod.snd hb_row),
        TauCeti.rowInsert_cons_of_eq_some _ hblow, congrArg Prod.fst hb_row]
      cases i with
      | zero => simp [List.filter_append, hb1_flt, hhigh_flt]
      | succ i => exact ih hbx hrest i
    | none =>
      have hlow_le := (TauCeti.rowBump_snd_eq_none_iff a low).mp hblow
      have hblow_eq := TauCeti.rowBump_of_forall_le a low hlow_le
      rw [TauCeti.rowInsert_cons_of_eq_none _ hblow, congrArg Prod.fst hblow_eq]
      cases hhigh : high with
      | nil =>
        have hrow_eq : row = low := by simpa [hhigh] using hsplit
        rw [hrow_eq, TauCeti.rowInsert_cons_of_eq_none _ hblow, congrArg Prod.fst hblow_eq]
        cases i with
        | zero => simp [List.filter_append, hlow_flt, hax]
        | succ i => exact (getD_map_filter_lt x rest i).symm
      | cons h high' =>
        have hxh : x ≤ h := hhigh_ge h (hhigh ▸ List.mem_cons_self ..)
        have hah : a < h := lt_of_lt_of_le hax hxh
        have hb_row : TauCeti.rowBump a row = (low ++ a :: high', some h) := by
          conv_lhs => rw [hsplit, hhigh]
          rw [TauCeti.rowBump_append a low (h :: high') hlow_le,
            TauCeti.rowBump_cons_of_lt _ hah]
        rw [TauCeti.rowInsert_cons_of_eq_some _ (congrArg Prod.snd hb_row),
          congrArg Prod.fst hb_row]
        cases i with
        | zero =>
          have hhigh'_flt : high'.filter (· < x) = [] :=
            List.filter_eq_nil_iff.mpr fun z hz ↦ by
              simpa using hhigh_ge z (hhigh ▸ List.mem_cons_of_mem h hz)
          simp [List.filter_append, hlow_flt, decide_eq_true hax, hhigh'_flt]
        | succ i =>
          rw [List.getD_cons_succ, List.getD_cons_succ,
            filter_lt_getD_rowInsert_of_le hxh hrest i]
          exact (getD_map_filter_lt x rest i).symm

private lemma filter_lt_getD_robinsonSchensted (x : ℕ) (w : List ℕ) (i : ℕ) :
    ((TauCeti.robinsonSchensted w).1.getD i []).filter (· < x) =
      (TauCeti.robinsonSchensted (w.filter (· < x))).1.getD i [] := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp [TauCeti.robinsonSchensted_nil]
  | append_singleton w a ih =>
    have hsort := (TauCeti.isTableauRows_robinsonSchensted_fst w).sortedLE
    rw [TauCeti.robinsonSchensted_append_singleton, List.filter_append, List.filter_singleton]
    by_cases hax : a < x
    · rw [decide_eq_true hax, Bool.cond_true, TauCeti.robinsonSchensted_append_singleton,
        filter_lt_getD_rowInsert_of_lt hax hsort i]
      exact getD_rowInsert_congr a (fun j ↦ (getD_map_filter_lt x _ j).trans (ih j)) i
    · rw [decide_eq_false hax, Bool.cond_false, List.append_nil,
        filter_lt_getD_rowInsert_of_le (not_lt.mp hax) hsort i, ih i]

private def rsShape (w : List ℕ) : YoungDiagram :=
  List.tableauShape (TauCeti.robinsonSchensted w).1
    (TauCeti.isTableauRows_robinsonSchensted_fst w)

private lemma rowLen_rsShape (w : List ℕ) (i : ℕ) :
    (rsShape w).rowLen i = ((TauCeti.robinsonSchensted w).1.getD i []).length :=
  List.rowLen_tableauShape _ _ i

private lemma interlacedBy_rsShape_filter_lt {x : ℕ} {w : List ℕ} (hw : ∀ z ∈ w, z ≤ x) :
    (rsShape w).InterlacedBy (rsShape (w.filter (· < x))) := by
  have hflat : ∀ z ∈ (TauCeti.robinsonSchensted w).1.flatten, z ≤ x := fun z hz ↦
    hw z ((TauCeti.flatten_robinsonSchensted_fst_perm w).subset hz)
  have ht := TauCeti.isTableauRows_robinsonSchensted_fst w
  rw [interlacedBy_iff]; intro i
  rw [rowLen_rsShape, rowLen_rsShape, rowLen_rsShape, ← filter_lt_getD_robinsonSchensted]
  refine ⟨?_, List.length_filter_le _ _⟩
  let u := (TauCeti.robinsonSchensted w).1.getD i []
  let l := (TauCeti.robinsonSchensted w).1.getD (i + 1) []
  change l.length ≤ (u.filter (· < x)).length
  by_contra hlt; push Not at hlt
  let j := (u.filter (· < x)).length
  have habove : u.IsRowAbove l := ht.isRowAbove_getD i
  have hj_u : j < u.length := lt_of_lt_of_le hlt habove.length_le
  have hu_sort : u.SortedLE := by
    by_cases hi : i < (TauCeti.robinsonSchensted w).1.length
    · exact ht.sortedLE _ (by simp [u, List.getD_eq_getElem?_getD, hi])
    · simp [u, List.getD_eq_getElem?_getD, Nat.not_lt.mp hi, List.sortedLE_nil]
  have hsplit := sortedLE_split_lt x hu_sort
  have hu_ge : ¬ u[j] < x := by
    cases hhigh : u.filter (fun a ↦ ¬ a < x) with
    | nil =>
      rw [hhigh, List.append_nil] at hsplit; have := congrArg List.length hsplit; omega
    | cons h high' =>
      have hopt : u[j]? = some h := by
        conv_lhs => rw [hsplit]
        rw [hhigh, List.getElem?_append_right (le_refl j)]; simp [j]
      have hujeq : u[j] = h := Option.some.inj ((List.getElem?_eq_getElem hj_u).symm.trans hopt)
      have hhmem : h ∈ u.filter (fun a ↦ ¬ a < x) := hhigh ▸ List.mem_cons_self ..
      rw [hujeq]; simpa using (List.mem_filter.mp hhmem).2
  have hi1 : i + 1 < (TauCeti.robinsonSchensted w).1.length := by
    by_contra hge; simp [l, List.getD_eq_getElem?_getD, Nat.not_lt.mp hge] at hlt
  have hl_mem : l[j] ∈ (TauCeti.robinsonSchensted w).1.flatten := by
    refine List.mem_flatten.mpr ⟨(TauCeti.robinsonSchensted w).1[i + 1], List.getElem_mem hi1, ?_⟩
    have hgd : l = (TauCeti.robinsonSchensted w).1[i + 1] := by
      simp [l, List.getD_eq_getElem?_getD, hi1]
    exact hgd ▸ List.getElem_mem hlt
  exact hu_ge (lt_of_lt_of_le (habove.getElem_lt j hj_u hlt) (hflat _ hl_mem))

private def carryFn (r m_row u : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => min (m_row i + carryFn r m_row u m i) (u i) - r i

private lemma growthCarry_eq_carryFn (ρ μ υ : YoungDiagram) (m i : ℕ) :
    growthCarry ρ μ υ m i = carryFn ρ.rowLen μ.rowLen υ.rowLen m i := by
  induction i with
  | zero => rw [growthCarry_zero]; rfl
  | succ i ih => rw [growthCarry_succ, carryFn, ih]

private lemma carryFn_succ_shift (r m_row u : ℕ → ℕ) (m k : ℕ) :
    carryFn r m_row u m (k + 1) =
      carryFn (fun i ↦ r (i + 1)) (fun i ↦ m_row (i + 1)) (fun i ↦ u (i + 1))
        (carryFn r m_row u m 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [carryFn, ih]
    rfl

private lemma carryFn_eq_zero_of_eq (r m_row u : ℕ → ℕ) (m k : ℕ)
    (hru : r k = u k) (hle : r k ≤ m_row k) : carryFn r m_row u m (k + 1) = 0 := by
  rw [carryFn, ← hru]; omega

private lemma rowInsert_lt_length_eq_max_carryFn {x a : ℕ} (hax : a < x)
    {rows : List (List ℕ)} (hsort : ∀ r ∈ rows, r.SortedLE)
    (hle : ∀ z ∈ rows.flatten, z ≤ x) (j : ℕ) :
    let r k := ((rows.getD k []).filter (· < x)).length
    let m_row k := (rows.getD k []).length
    let u k := (((TauCeti.rowInsert a rows).getD k []).filter (· < x)).length
    ((TauCeti.rowInsert a rows).getD j []).length =
      max (m_row j + carryFn r m_row u 0 j) (u j) := by
  induction rows generalizing a j with
  | nil =>
    rw [TauCeti.rowInsert_nil]
    cases j with | zero => simp [carryFn, hax] | succ j => cases j <;> simp [carryFn]
  | cons row rest ih =>
    have hrow_sort := hsort row (List.mem_cons_self ..)
    have hrest_sort : ∀ r ∈ rest, r.SortedLE := fun r hr ↦ hsort r (List.mem_cons_of_mem row hr)
    have hrow_le : ∀ z ∈ row, z ≤ x := fun z hz ↦
      hle z (List.mem_flatten.mpr ⟨row, List.mem_cons_self .., hz⟩)
    have hrest_le : ∀ z ∈ rest.flatten, z ≤ x := fun z hz ↦ by
      obtain ⟨r', hr', hzr'⟩ := List.mem_flatten.mp hz
      exact hle z (List.mem_flatten.mpr ⟨r', List.mem_cons_of_mem row hr', hzr'⟩)
    let low := row.filter (· < x)
    let high := row.filter (fun z ↦ ¬ z < x)
    have hsplit : row = low ++ high := sortedLE_split_lt x hrow_sort
    have hhigh_eq : ∀ z ∈ high, z = x := fun z hz ↦ by
      have hge : x ≤ z := not_lt.mp (by simpa using (List.mem_filter.mp hz).2)
      have hle_z : z ≤ x := hrow_le z (hsplit ▸ List.mem_append_right _ hz)
      omega
    have hμ0 : row.length = low.length + high.length := by
      conv_lhs => rw [hsplit]
      exact List.length_append
    let rF m := (((row :: rest).getD m []).filter (· < x)).length
    let mF m := ((row :: rest).getD m []).length
    let uF m := (((TauCeti.rowInsert a (row :: rest)).getD m []).filter (· < x)).length
    let restF := rest.map (List.filter (· < x))
    cases hblow : (TauCeti.rowBump a low).2 with
    | some b =>
      have hbx : b < x := by
        simpa using (List.mem_filter.mp (TauCeti.mem_of_rowBump_snd_eq_some hblow)).2
      have hb_row : TauCeti.rowBump a row = ((TauCeti.rowBump a low).1 ++ high, some b) := by
        conv_lhs => rw [hsplit]
        exact TauCeti.rowBump_append_of_snd_eq_some hblow high
      have hb1_len : (TauCeti.rowBump a low).1.length = low.length := by
        have hlen := TauCeti.length_rowBump a low; rw [hblow] at hlen; simpa using hlen
      have hins : TauCeti.rowInsert a (row :: rest) =
          ((TauCeti.rowBump a low).1 ++ high) :: TauCeti.rowInsert b rest := by
        rw [TauCeti.rowInsert_cons_of_eq_some _ (congrArg Prod.snd hb_row),
          congrArg Prod.fst hb_row]
      have hu0 : uF 0 = low.length := by
        dsimp only [uF]
        rw [filter_lt_getD_rowInsert_of_lt hax hsort 0, List.map_cons]
        change ((TauCeti.rowInsert a (low :: restF)).getD 0 []).length = _
        rw [TauCeti.rowInsert_cons_of_eq_some _ hblow]; exact hb1_len
      cases j with
      | zero =>
        change _ = max (mF 0 + carryFn rF mF uF 0 0) (uF 0)
        rw [hu0, hins]; simp [mF, carryFn, List.length_append, hb1_len, hμ0]
      | succ j =>
        change _ = max (mF (j + 1) + carryFn rF mF uF 0 (j + 1)) (uF (j + 1))
        rw [carryFn_succ_shift, carryFn_eq_zero_of_eq rF mF uF 0 0 hu0.symm
          (List.length_filter_le _ _)]
        have hfun : (fun i ↦ uF (i + 1)) =
            fun i ↦ (((TauCeti.rowInsert b rest).getD i []).filter (· < x)).length := by
          ext i; dsimp only [uF]; rw [hins]; rfl
        have hr_shift : (fun i ↦ rF (i + 1)) =
            fun i ↦ ((rest.getD i []).filter (· < x)).length := rfl
        have hm_shift : (fun i ↦ mF (i + 1)) = fun i ↦ (rest.getD i []).length := rfl
        have hmj : mF (j + 1) = (rest.getD j []).length := rfl
        have huj : uF (j + 1) =
            (((TauCeti.rowInsert b rest).getD j []).filter (· < x)).length :=
          congrFun hfun j
        rw [hfun, hr_shift, hm_shift, hmj, huj, hins, List.getD_cons_succ]
        exact ih hbx hrest_sort hrest_le j
    | none =>
      have hlow_le := (TauCeti.rowBump_snd_eq_none_iff a low).mp hblow
      have hblow_eq := TauCeti.rowBump_of_forall_le a low hlow_le
      have hu0 : uF 0 = low.length + 1 := by
        dsimp only [uF]
        rw [filter_lt_getD_rowInsert_of_lt hax hsort 0, List.map_cons]
        change ((TauCeti.rowInsert a (low :: restF)).getD 0 []).length = _
        rw [TauCeti.rowInsert_cons_of_eq_none _ hblow, congrArg Prod.fst hblow_eq]; simp
      have hu_succ : ∀ k, uF (k + 1) = ((rest.getD k []).filter (· < x)).length := fun k ↦ by
        dsimp only [uF]
        rw [filter_lt_getD_rowInsert_of_lt hax hsort (k + 1), List.map_cons]
        change ((TauCeti.rowInsert a (low :: restF)).getD (k + 1) []).length = _
        rw [TauCeti.rowInsert_cons_of_eq_none _ hblow, List.getD_cons_succ, getD_map_filter_lt]
      have hc2_all : ∀ k, carryFn rF mF uF 0 (k + 2) = 0 := fun k ↦
        carryFn_eq_zero_of_eq rF mF uF 0 (k + 1) (hu_succ k).symm (List.length_filter_le _ _)
      have hc1_eq : carryFn rF mF uF 0 1 = min row.length (low.length + 1) - low.length := by
        rw [carryFn, carryFn, hu0]; rfl
      cases hhigh : high with
      | nil =>
        have hrow_eq : row = low := by simpa [hhigh] using hsplit
        have hins : TauCeti.rowInsert a (row :: rest) = (low ++ [a]) :: rest := by
          rw [hrow_eq, TauCeti.rowInsert_cons_of_eq_none _ hblow, congrArg Prod.fst hblow_eq]
        cases j with
        | zero =>
          change _ = max (mF 0 + carryFn rF mF uF 0 0) (uF 0)
          rw [hu0, hins]; simp [mF, carryFn, hrow_eq]
        | succ j =>
          change _ = max (mF (j + 1) + carryFn rF mF uF 0 (j + 1)) (uF (j + 1))
          have hc_z : carryFn rF mF uF 0 (j + 1) = 0 := by
            cases j with
            | zero => rw [hc1_eq, hrow_eq]; omega
            | succ k => exact hc2_all k
          rw [hc_z, hu_succ j, hins, List.getD_cons_succ, add_zero]
          dsimp only [mF]; rw [List.getD_cons_succ]
          have := List.length_filter_le (· < x) (rest.getD j []); omega
      | cons h high' =>
        have hhx : h = x := hhigh_eq h (hhigh ▸ List.mem_cons_self ..)
        have hb_row : TauCeti.rowBump a row = (low ++ a :: high', some x) := by
          conv_lhs => rw [hsplit, hhigh]
          rw [TauCeti.rowBump_append a low (h :: high') hlow_le,
            TauCeti.rowBump_cons_of_lt _ (hhx ▸ hax), hhx]
        have hrest_x : TauCeti.rowInsert x rest = TauCeti.appendToRow x 0 rest :=
          TauCeti.rowInsert_of_forall_le fun z hz ↦ by
            cases rest with
            | nil => simp at hz
            | cons r0 rs =>
              exact hrest_le z (List.mem_flatten.mpr ⟨r0, List.mem_cons_self .., hz⟩)
        have hins : TauCeti.rowInsert a (row :: rest) =
            (low ++ a :: high') :: TauCeti.appendToRow x 0 rest := by
          rw [TauCeti.rowInsert_cons_of_eq_some _ (congrArg Prod.snd hb_row),
            congrArg Prod.fst hb_row, hrest_x]
        have hc1 : carryFn rF mF uF 0 1 = 1 := by
          rw [hc1_eq, hμ0, hhigh, List.length_cons]; omega
        cases j with
        | zero =>
          change _ = max (mF 0 + carryFn rF mF uF 0 0) (uF 0)
          rw [hu0, hins]; simp only [mF, List.getD_cons_zero, carryFn, add_zero, hμ0, hhigh,
            List.length_append, List.length_cons]; omega
        | succ j =>
          change _ = max (mF (j + 1) + carryFn rF mF uF 0 (j + 1)) (uF (j + 1))
          dsimp only [mF]
          rw [hu_succ j, hins, List.getD_cons_succ, List.getD_cons_succ,
            TauCeti.getD_appendToRow x (Nat.zero_le _) j]
          have := List.length_filter_le (· < x) (rest.getD j [])
          cases j with
          | zero =>
            rw [hc1]
            simp only [↓reduceIte, List.length_append, List.length_singleton]
            omega
          | succ k => rw [hc2_all k]; simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]; omega

private lemma growthForward_self_right {ρ μ : YoungDiagram} {m : ℕ}
    (hμ : μ.InterlacedBy ρ) {lam : YoungDiagram}
    (h0 : lam.rowLen 0 = μ.rowLen 0 + m)
    (hsucc : ∀ i, lam.rowLen (i + 1) = μ.rowLen (i + 1)) :
    lam = growthForward ρ μ ρ m := by
  apply rowLen_injective; ext i; rw [rowLen_growthForward ρ m hμ i]
  cases i with
  | zero => rw [growthCarry_zero, h0]; have := hμ.rowLen_le 0; omega
  | succ i =>
    rw [growthCarry_eq_carryFn, carryFn_eq_zero_of_eq _ _ _ m i rfl (hμ.rowLen_le i), hsucc i]
    have := hμ.rowLen_le (i + 1); omega

private lemma growthForward_comp_of_split {ρ μ υ₁ υ₂ : YoungDiagram} {m K : ℕ}
    (hμ : μ.InterlacedBy ρ) (hυ₁ : υ₁.IsVerticalStrip ρ)
    (hlow : ∀ i < K, υ₂.rowLen i = υ₁.rowLen i)
    (hhigh : ∀ i, K ≤ i → υ₁.rowLen i = ρ.rowLen i) :
    growthForward υ₁ (growthForward ρ μ υ₁ m) υ₂ 0 = growthForward ρ μ υ₂ m := by
  let L1 := growthForward ρ μ υ₁ m
  have hL1_int : L1.InterlacedBy υ₁ := interlacedBy_growthForward m hμ hυ₁
  have hlow_carry : ∀ i ≤ K,
      growthCarry υ₁ L1 υ₂ 0 i = 0 ∧ growthCarry ρ μ υ₁ m i = growthCarry ρ μ υ₂ m i := by
    intro i hi; induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hi)
      rw [growthCarry_succ, growthCarry_succ, growthCarry_succ, ih1, ih2, hlow i hi,
        rowLen_growthForward υ₁ m hμ i, ih2]; omega
  have hhigh_carry : ∀ d : ℕ,
      growthCarry ρ μ υ₁ m (K + d) + growthCarry υ₁ L1 υ₂ 0 (K + d) =
        growthCarry ρ μ υ₂ m (K + d) := by
    intro d; induction d with
    | zero => obtain ⟨hc2, hc1⟩ := hlow_carry K le_rfl; simp [hc2, hc1]
    | succ d ih =>
      have hV1 := hhigh (K + d) (Nat.le_add_right K d)
      have := hμ.rowLen_le (K + d)
      rw [Nat.add_succ, growthCarry_succ, growthCarry_succ, growthCarry_succ,
        rowLen_growthForward υ₁ m hμ (K + d), hV1]; omega
  apply rowLen_injective; ext i
  rw [rowLen_growthForward υ₂ 0 hL1_int i, rowLen_growthForward υ₁ m hμ i,
    rowLen_growthForward υ₂ m hμ i]
  by_cases hi : i < K
  · obtain ⟨hc2, hc1⟩ := hlow_carry i (le_of_lt hi); rw [hc2, hc1, hlow i hi]; omega
  · push Not at hi
    obtain ⟨d, rfl⟩ : ∃ d, i = K + d := ⟨i - K, by omega⟩
    have := hhigh_carry d; have hV1 := hhigh (K + d) (Nat.le_add_right K d)
    have := hμ.rowLen_le (K + d); rw [hV1]; omega

private lemma rowInsert_sortedGT_split {P₀ : List (List ℕ)} {u : List ℕ}
    (hu : u.SortedGT) (b : ℕ) (hbu : ∀ a ∈ u, b < a) :
    let P₁ := u.foldl (fun r a ↦ TauCeti.rowInsert a r) P₀
    let K := TauCeti.rowInsertIndex b P₁
    (∀ i < K, ((TauCeti.rowInsert b P₁).getD i []).length = (P₁.getD i []).length) ∧
      (∀ i, K ≤ i → (P₁.getD i []).length = (P₀.getD i []).length) := by
  induction u using List.reverseRecOn generalizing b with
  | nil =>
    refine ⟨fun i hi ↦ ?_, fun _ _ ↦ rfl⟩
    rw [List.foldl_nil] at hi ⊢
    rw [TauCeti.length_getD_rowInsert]
    simp [Nat.ne_of_lt hi]
  | append_singleton u₀ c ih =>
    have hu₀ : u₀.SortedGT := (List.pairwise_append.mp hu.pairwise).1.sortedGT
    have hcu : ∀ a ∈ u₀, c < a := fun a ha ↦
      (List.pairwise_append.mp hu.pairwise).2.2 a ha c (List.mem_singleton_self c)
    have hbc : b < c := hbu c (List.mem_append_right _ (List.mem_singleton_self c))
    let P_u₀ := u₀.foldl (fun r a ↦ TauCeti.rowInsert a r) P₀
    have hlt_idx := TauCeti.rowInsertIndex_lt_of_lt (rows := P_u₀) hbc
    obtain ⟨_, hhigh_u₀⟩ := ih hu₀ c hcu
    dsimp only; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (∀ i < TauCeti.rowInsertIndex b (TauCeti.rowInsert c P_u₀),
        ((TauCeti.rowInsert b (TauCeti.rowInsert c P_u₀)).getD i []).length =
          ((TauCeti.rowInsert c P_u₀).getD i []).length) ∧
      ∀ i, TauCeti.rowInsertIndex b (TauCeti.rowInsert c P_u₀) ≤ i →
        ((TauCeti.rowInsert c P_u₀).getD i []).length = (P₀.getD i []).length
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [TauCeti.length_getD_rowInsert]; simp [Nat.ne_of_lt hi]
    · rw [TauCeti.length_getD_rowInsert]
      have hci : TauCeti.rowInsertIndex c P_u₀ < i := lt_of_lt_of_le hlt_idx hi
      simp only [Nat.ne_of_gt hci, ↓reduceIte, add_zero]
      exact hhigh_u₀ i (le_of_lt hci)

private lemma robinsonSchensted_fst_append_eq_foldl (w u : List ℕ) :
    (TauCeti.robinsonSchensted (w ++ u)).1 =
      u.foldl (fun r a ↦ TauCeti.rowInsert a r) (TauCeti.robinsonSchensted w).1 := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [← List.append_assoc, TauCeti.robinsonSchensted_append_singleton, ih, List.foldl_append]
    rfl

private lemma rsShape_append_singleton_lt {x b : ℕ} (hbx : b < x)
    {w₁ : List ℕ} (hw₁ : ∀ z ∈ w₁, z ≤ x) :
    rsShape (w₁ ++ [b]) =
      growthForward (rsShape (w₁.filter (· < x))) (rsShape w₁)
        (rsShape ((w₁ ++ [b]).filter (· < x))) 0 := by
  have hμ := interlacedBy_rsShape_filter_lt hw₁
  have hsort := (TauCeti.isTableauRows_robinsonSchensted_fst w₁).sortedLE
  have hflat : ∀ z ∈ (TauCeti.robinsonSchensted w₁).1.flatten, z ≤ x := fun z hz ↦
    hw₁ z ((TauCeti.flatten_robinsonSchensted_fst_perm w₁).subset hz)
  apply rowLen_injective; ext i
  rw [rowLen_growthForward _ 0 hμ i, growthCarry_eq_carryFn, rowLen_rsShape,
    TauCeti.robinsonSchensted_append_singleton]
  have hr_eq : (rsShape (w₁.filter (· < x))).rowLen =
      fun k ↦ (((TauCeti.robinsonSchensted w₁).1.getD k []).filter (· < x)).length := by
    ext k; rw [rowLen_rsShape, ← filter_lt_getD_robinsonSchensted]
  have hu_eq : (rsShape ((w₁ ++ [b]).filter (· < x))).rowLen =
      fun k ↦ (((TauCeti.rowInsert b (TauCeti.robinsonSchensted w₁).1).getD k []).filter
        (· < x)).length := by
    ext k; rw [rowLen_rsShape, ← filter_lt_getD_robinsonSchensted,
      TauCeti.robinsonSchensted_append_singleton]
  rw [hr_eq, funext (rowLen_rsShape w₁), hu_eq]
  exact rowInsert_lt_length_eq_max_carryFn hbx hsort hflat i

private lemma isVerticalStrip_rsShape_append_sortedGT {w : List ℕ} {u : List ℕ}
    (hu : u.SortedGT) : (rsShape (w ++ u)).IsVerticalStrip (rsShape w) := by
  rw [isVerticalStrip_iff]; intro i
  rw [rowLen_rsShape, rowLen_rsShape, robinsonSchensted_fst_append_eq_foldl]
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u₀ c ih =>
    have hu₀ : u₀.SortedGT := (List.pairwise_append.mp hu.pairwise).1.sortedGT
    have hcu : ∀ a ∈ u₀, c < a := fun a ha ↦
      (List.pairwise_append.mp hu.pairwise).2.2 a ha c (List.mem_singleton_self c)
    obtain ⟨_, hhigh⟩ :=
      rowInsert_sortedGT_split (P₀ := (TauCeti.robinsonSchensted w).1) hu₀ c hcu
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, TauCeti.length_getD_rowInsert]
    by_cases hic : i = TauCeti.rowInsertIndex c
        (u₀.foldl (fun r a ↦ TauCeti.rowInsert a r) (TauCeti.robinsonSchensted w).1)
    · subst hic; simp only [↓reduceIte]; rw [hhigh _ le_rfl]; omega
    · simp only [hic, ↓reduceIte, add_zero]; exact ih hu₀

private lemma rsShape_append_sortedGT {x m : ℕ} (hm : m ≤ 1)
    {w₀ : List ℕ} (hw₀ : ∀ z ∈ w₀, z ≤ x)
    (v_eq : List ℕ) (hv_eq : v_eq = if m = 1 then [x] else [])
    (u : List ℕ) (hu_sort : u.SortedGT) (hu_lt : ∀ a ∈ u, a < x) :
    rsShape (w₀ ++ v_eq ++ u) =
      growthForward (rsShape (w₀.filter (· < x))) (rsShape w₀)
        (rsShape ((w₀ ++ v_eq ++ u).filter (· < x))) m := by
  have hμ_int := interlacedBy_rsShape_filter_lt hw₀
  have hveq_flt : v_eq.filter (· < x) = [] := by subst hv_eq; split_ifs <;> simp
  induction u using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil, List.filter_append, hveq_flt]; subst hv_eq
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp only [zero_ne_one, ↓reduceIte, List.append_nil]
      exact growthForward_self_right hμ_int (by simp) (fun _ ↦ rfl)
    · simp only [↓reduceIte]
      have hflat : ∀ z ∈ (TauCeti.robinsonSchensted w₀).1.flatten, z ≤ x := fun z hz ↦
        hw₀ z ((TauCeti.flatten_robinsonSchensted_fst_perm w₀).subset hz)
      have hins : (TauCeti.robinsonSchensted (w₀ ++ [x])).1 =
          TauCeti.appendToRow x 0 (TauCeti.robinsonSchensted w₀).1 := by
        rw [TauCeti.robinsonSchensted_append_singleton, TauCeti.rowInsert_of_forall_le]
        intro z hz
        cases hP : (TauCeti.robinsonSchensted w₀).1 with
        | nil => rw [hP] at hz; simp at hz
        | cons r0 rs =>
          rw [hP] at hz
          exact hflat z (hP ▸ List.mem_flatten.mpr ⟨r0, List.mem_cons_self .., hz⟩)
      refine growthForward_self_right hμ_int ?_ ?_
      · rw [rowLen_rsShape, rowLen_rsShape, hins, TauCeti.getD_appendToRow x (Nat.zero_le _) 0]
        simp
      · intro i
        rw [rowLen_rsShape, rowLen_rsShape, hins,
          TauCeti.getD_appendToRow x (Nat.zero_le _) (i + 1)]; simp
  | append_singleton u₀ b ih =>
    have hu₀_sort : u₀.SortedGT := (List.pairwise_append.mp hu_sort.pairwise).1.sortedGT
    have hu₀_lt : ∀ a ∈ u₀, a < x := fun a ha ↦ hu_lt a (List.mem_append_left _ ha)
    have hbx : b < x := hu_lt b (List.mem_append_right _ (List.mem_singleton_self b))
    have hbu₀ : ∀ a ∈ u₀, b < a := fun a ha ↦
      (List.pairwise_append.mp hu_sort.pairwise).2.2 a ha b (List.mem_singleton_self b)
    let w₁ := w₀ ++ v_eq ++ u₀
    have hw₁_le : ∀ z ∈ w₁, z ≤ x := by
      intro z hz; simp only [w₁, List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      · exact hw₀ z hz
      · subst hv_eq; split_ifs at hz <;> simp at hz; omega
      · exact le_of_lt (hu₀_lt z hz)
    have hflt_w₁ : w₁.filter (· < x) = w₀.filter (· < x) ++ u₀ := by
      have hu₀_flt : u₀.filter (· < x) = u₀ :=
        List.filter_eq_self.mpr fun a ha ↦ decide_eq_true (hu₀_lt a ha)
      simp [w₁, List.filter_append, hveq_flt, hu₀_flt]
    have hflt_w₁b : (w₁ ++ [b]).filter (· < x) = w₀.filter (· < x) ++ (u₀ ++ [b]) := by
      change (w₁ ++ [b]).filter (· < x) = _
      rw [List.filter_append, hflt_w₁, List.filter_singleton, decide_eq_true hbx, Bool.cond_true,
        List.append_assoc]
    let P₀ := (TauCeti.robinsonSchensted (w₀.filter (· < x))).1
    obtain ⟨hsplit_low, hsplit_high⟩ := rowInsert_sortedGT_split (P₀ := P₀) hu₀_sort b hbu₀
    have hυ₁_vs :
        (rsShape (w₁.filter (· < x))).IsVerticalStrip (rsShape (w₀.filter (· < x))) := by
      rw [hflt_w₁]; exact isVerticalStrip_rsShape_append_sortedGT hu₀_sort
    have hcomp :=
      growthForward_comp_of_split (m := m) (υ₂ := rsShape ((w₁ ++ [b]).filter (· < x)))
        (K := TauCeti.rowInsertIndex b (u₀.foldl (fun r a ↦ TauCeti.rowInsert a r) P₀))
        hμ_int hυ₁_vs
        (fun i hi ↦ by
          rw [hflt_w₁, hflt_w₁b, rowLen_rsShape, rowLen_rsShape,
            robinsonSchensted_fst_append_eq_foldl, robinsonSchensted_fst_append_eq_foldl,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact hsplit_low i hi)
        (fun i hi ↦ by
          rw [hflt_w₁, rowLen_rsShape, rowLen_rsShape, robinsonSchensted_fst_append_eq_foldl]
          exact hsplit_high i hi)
    have hassoc : w₀ ++ v_eq ++ (u₀ ++ [b]) = w₁ ++ [b] := by simp [w₁, List.append_assoc]
    rw [hassoc, rsShape_append_singleton_lt hbx hw₁_le, ih hu₀_sort hu₀_lt, hcomp]

private lemma sortedGT_reverse_range (n : ℕ) : (List.range n).reverse.SortedGT := by
  have hrange : (List.range n).SortedLT :=
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by simpa using hij).sortedLT
  rw [List.sortedGT_iff_pairwise, List.pairwise_reverse]; exact hrange.pairwise

private lemma filter_lt_reverse_range (M : ℕ → ℕ → ℕ) (x d Y : ℕ) :
    ((List.range (x + d)).reverse.filter fun a ↦ M a Y = 1).filter (· < x) =
      (List.range x).reverse.filter fun a ↦ M a Y = 1 := by
  induction d with
  | zero =>
    rw [Nat.add_zero, List.filter_eq_self]; intro a ha
    have hmem := (List.mem_filter.mp ha).1
    rw [List.mem_reverse, List.mem_range] at hmem; exact decide_eq_true hmem
  | succ d ihd =>
    rw [Nat.add_succ, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.filter_append, List.filter_append]
    have hdrop : (([x + d].filter fun a ↦ M a Y = 1).filter (· < x)) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha
      rcases List.mem_singleton.mp (List.mem_filter.mp ha).1 with rfl; simp
    rw [hdrop, List.nil_append, ihd]

private lemma filter_lt_rectRowWord (M : ℕ → ℕ → ℕ) {x X : ℕ} (hx : x ≤ X) (Y : ℕ) :
    (rectRowWord M X Y).filter (· < x) = rectRowWord M x Y := by
  induction Y with
  | zero => rfl
  | succ Y ih =>
    rw [rectRowWord_succ_right, rectRowWord_succ_right, List.filter_append, ih]
    obtain ⟨d, rfl⟩ : ∃ d, X = x + d := ⟨X - x, by omega⟩
    rw [filter_lt_reverse_range]

/-- Fomin–Krattenthaler rectangular growth theorem: for any `01`-grid `M`, `rectGrowth M X Y`
equals the Robinson–Schensted insertion tableau shape of `rectRowWord M X Y`. -/
theorem rectGrowth_eq_tableauShape_robinsonSchensted {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) (X Y : ℕ) :
    rectGrowth M X Y =
      List.tableauShape (TauCeti.robinsonSchensted (rectRowWord M X Y)).1
        (TauCeti.isTableauRows_robinsonSchensted_fst (rectRowWord M X Y)) := by
  change rectGrowth M X Y = rsShape (rectRowWord M X Y)
  induction Y generalizing X with
  | zero =>
    apply rowLen_injective; ext i
    simp [rsShape, TauCeti.robinsonSchensted_nil, List.rowLen_tableauShape]
  | succ Y ihY =>
    induction X with
    | zero =>
      apply rowLen_injective; ext i
      have hw0 : rectRowWord M 0 (Y + 1) = [] := by simp [rectRowWord]
      simp [rsShape, hw0, TauCeti.robinsonSchensted_nil, List.rowLen_tableauShape]
    | succ x ihx =>
      rw [rectGrowth_succ_succ, ihY x, ihY (x + 1), ihx]
      let w₀ := rectRowWord M (x + 1) Y
      let v_eq : List ℕ := if M x Y = 1 then [x] else []
      let u := (List.range x).reverse.filter fun a ↦ M a Y = 1
      have hw_split : rectRowWord M (x + 1) (Y + 1) = w₀ ++ v_eq ++ u := by
        rw [rectRowWord_succ_right, List.range_succ, List.reverse_append, List.reverse_singleton,
          List.filter_append, List.append_assoc]
        congr 2; simp [v_eq, List.filter_singleton]
      have hw₀_le : ∀ z ∈ w₀, z ≤ x := by
        intro z hz
        simp only [w₀, rectRowWord, List.mem_flatMap, List.mem_filter, List.mem_reverse,
          List.mem_range] at hz
        obtain ⟨_, _, hz_lt, _⟩ := hz; omega
      have hu_sort : u.SortedGT := ((sortedGT_reverse_range x).pairwise.filter _).sortedGT
      have hu_lt : ∀ a ∈ u, a < x := fun a ha ↦ by
        have hmem := (List.mem_filter.mp ha).1
        rw [List.mem_reverse, List.mem_range] at hmem; exact hmem
      have hflt0 := filter_lt_rectRowWord M (Nat.le_succ x) Y
      have hflt1 : (w₀ ++ v_eq ++ u).filter (· < x) = rectRowWord M x (Y + 1) := by
        rw [← hw_split]; exact filter_lt_rectRowWord M (Nat.le_succ x) (Y + 1)
      rw [hw_split, ← hflt0, ← hflt1]
      exact (rsShape_append_sortedGT (hM x Y) hw₀_le v_eq rfl u hu_sort hu_lt).symm

/-- A north-east (`NE`) chain of `1`-cells in `[0, X) × [0, Y)` has `x₁ ≤ x₂` and `y₁ < y₂`. -/
def IsRectNEChain (M : ℕ → ℕ → ℕ) (X Y : ℕ) (c : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ c, p.1 < X ∧ p.2 < Y ∧ M p.1 p.2 = 1) ∧ c.IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 < q.2

/-- Explicit formula for `YoungDiagram.IsRectNEChain`. -/
theorem isRectNEChain_def (M : ℕ → ℕ → ℕ) (X Y : ℕ) (c : List (ℕ × ℕ)) :
    IsRectNEChain M X Y c = ((∀ p ∈ c, p.1 < X ∧ p.2 < Y ∧ M p.1 p.2 = 1) ∧
      c.IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 < q.2) := by rfl

/-- Characterization of `YoungDiagram.IsRectNEChain`. -/
@[simp]
theorem isRectNEChain_iff {M : ℕ → ℕ → ℕ} {X Y : ℕ} {c : List (ℕ × ℕ)} :
    IsRectNEChain M X Y c ↔ (∀ p ∈ c, p.1 < X ∧ p.2 < Y ∧ M p.1 p.2 = 1) ∧
      c.IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 < q.2 := Iff.rfl

/-- A south-east (`SE`) chain of `1`-cells in `[0, X) × [0, Y)` has `x₁ < x₂` and `y₂ ≤ y₁`. -/
def IsRectSEChain (M : ℕ → ℕ → ℕ) (X Y : ℕ) (c : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ c, p.1 < X ∧ p.2 < Y ∧ M p.1 p.2 = 1) ∧ c.IsChain fun p q ↦ p.1 < q.1 ∧ q.2 ≤ p.2

/-- Explicit formula for `YoungDiagram.IsRectSEChain`. -/
theorem isRectSEChain_def (M : ℕ → ℕ → ℕ) (X Y : ℕ) (c : List (ℕ × ℕ)) :
    IsRectSEChain M X Y c = ((∀ p ∈ c, p.1 < X ∧ p.2 < Y ∧ M p.1 p.2 = 1) ∧
      c.IsChain fun p q ↦ p.1 < q.1 ∧ q.2 ≤ p.2) := by rfl

/-- Characterization of `YoungDiagram.IsRectSEChain`. -/
@[simp]
theorem isRectSEChain_iff {M : ℕ → ℕ → ℕ} {X Y : ℕ} {c : List (ℕ × ℕ)} :
    IsRectSEChain M X Y c ↔ (∀ p ∈ c, p.1 < X ∧ p.2 < Y ∧ M p.1 p.2 = 1) ∧
      c.IsChain fun p q ↦ p.1 < q.1 ∧ q.2 ≤ p.2 := Iff.rfl

private def rectCells (M : ℕ → ℕ → ℕ) (X Y : ℕ) : List (ℕ × ℕ) :=
  (List.range Y).flatMap fun y ↦
    ((List.range X).reverse.filter fun x ↦ M x y = 1).map fun x ↦ (x, y)

private lemma map_fst_rectCells (M : ℕ → ℕ → ℕ) (X Y : ℕ) :
    (rectCells M X Y).map Prod.fst = rectRowWord M X Y := by
  simp [rectCells, rectRowWord, List.map_flatMap, Function.comp_def]

private lemma mem_rectCells_iff {M : ℕ → ℕ → ℕ} {X Y : ℕ} {p : ℕ × ℕ} :
    p ∈ rectCells M X Y ↔ p.1 < X ∧ p.2 < Y ∧ M p.1 p.2 = 1 := by
  rcases p with ⟨x, y⟩; simp [rectCells, and_comm, and_left_comm, and_assoc]

private def rectReadOrder (p q : ℕ × ℕ) : Prop := p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1)

private lemma rectReadOrder_asym : ∀ a b, rectReadOrder a b → ¬ rectReadOrder b a := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩) <;> omega

private lemma pairwise_rectCells (M : ℕ → ℕ → ℕ) (X Y : ℕ) :
    (rectCells M X Y).Pairwise rectReadOrder := by
  induction Y with
  | zero => simp [rectCells]
  | succ Y ih =>
    simp only [rectCells, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine List.pairwise_append.mpr ⟨ih, List.pairwise_map.mpr ?_, fun p hp q hq ↦ ?_⟩
    · exact ((sortedGT_reverse_range X).pairwise.filter _).imp fun hgt ↦ Or.inr ⟨rfl, hgt⟩
    · simp only [List.mem_map] at hq; obtain ⟨_, _, rfl⟩ := hq
      exact Or.inl (mem_rectCells_iff.mp hp).2.1

private lemma sublist_of_pairwise_of_subset {β : Type*} {R : β → β → Prop}
    (hasym : ∀ a b, R a b → ¬ R b a)
    {c L : List β} (hc : c.Pairwise R) (hL : L.Pairwise R) (hsub : ∀ x ∈ c, x ∈ L) :
    List.Sublist c L := by
  induction L generalizing c with
  | nil =>
    cases c with
    | nil => exact List.Sublist.slnil
    | cons x _ => exact False.elim (List.not_mem_nil (hsub x (List.mem_cons_self ..)))
  | cons a L' ih =>
    obtain ⟨haL', hL'p⟩ := List.pairwise_cons.mp hL
    cases c with
    | nil => exact List.nil_sublist _
    | cons x c' =>
      obtain ⟨hxc', hc'p⟩ := List.pairwise_cons.mp hc
      rcases List.mem_cons.mp (hsub x (List.mem_cons_self ..)) with hxa | hxL'
      · subst a
        refine List.Sublist.cons_cons x (ih hc'p hL'p fun y hy ↦ ?_)
        rcases List.mem_cons.mp (hsub y (List.mem_cons_of_mem x hy)) with hyx | hyL'
        · subst y; exact False.elim (hasym x x (hxc' x hy) (hxc' x hy))
        · exact hyL'
      · refine List.Sublist.cons a (ih hc hL'p fun y hy ↦ ?_)
        rcases List.mem_cons.mp (hsub y hy) with hya | hyL'
        · subst y; rcases List.mem_cons.mp hy with hyx | hyc'
          · exact hyx ▸ hxL'
          · exact False.elim (hasym a x (haL' x hxL') (hxc' a hyc'))
        · exact hyL'

private lemma isChain_iff_pairwise_of_trans {β : Type*} {R : β → β → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) (L : List β) : L.IsChain R ↔ L.Pairwise R := by
  have : IsTrans β R := ⟨htrans⟩
  exact List.isChain_iff_pairwise

/-- First half of Krattenthaler's rectangular chain theorem: a `01`-grid `M` admits a north-east
chain in `[0, X) × [0, Y)` of length `n` if and only if `n ≤ (rectGrowth M X Y).rowLen 0`. -/
theorem exists_isRectNEChain_length_iff_le_rowLen_rectGrowth
    {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1) (X Y n : ℕ) :
    (∃ c, IsRectNEChain M X Y c ∧ c.length = n) ↔ n ≤ (rectGrowth M X Y).rowLen 0 := by
  rw [rectGrowth_eq_tableauShape_robinsonSchensted hM X Y, List.rowLen_zero_tableauShape,
    ← TauCeti.exists_sortedLE_sublist_length_iff_le_length_headD_robinsonSchensted_fst]
  have hiff := isChain_iff_pairwise_of_trans (β := ℕ × ℕ) (R := fun p q ↦ p.1 ≤ q.1 ∧ p.2 < q.2)
    fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  constructor
  · rintro ⟨c, ⟨hmem, hchain⟩, hlen⟩
    have hpair := (hiff c).mp hchain
    have hc_sub : List.Sublist c (rectCells M X Y) :=
      sublist_of_pairwise_of_subset rectReadOrder_asym (hpair.imp fun h ↦ Or.inl h.2)
        (pairwise_rectCells M X Y) (fun p hp ↦ mem_rectCells_iff.mpr (hmem p hp))
    refine ⟨c.map Prod.fst, ?_, (List.pairwise_map.mpr (hpair.imp fun h ↦ h.1)).sortedLE,
      by simp [hlen]⟩
    rw [← map_fst_rectCells]; exact hc_sub.map Prod.fst
  · rintro ⟨s, hs, hsort, hlen⟩
    rw [← map_fst_rectCells] at hs
    obtain ⟨c, hc_sub, rfl⟩ := List.sublist_map_iff.mp hs
    refine ⟨c, ⟨fun p hp ↦ mem_rectCells_iff.mp (hc_sub.subset hp), (hiff c).mpr ?_⟩,
      by simpa using hlen⟩
    have hc_ord := (pairwise_rectCells M X Y).sublist hc_sub
    have hc_le : c.Pairwise (fun p q ↦ p.1 ≤ q.1) := List.pairwise_map.mp hsort.pairwise
    exact (hc_ord.and hc_le).imp fun {a b} ⟨hord, hle⟩ ↦
      ⟨hle, by rcases hord with hy | ⟨_, hx⟩ <;> omega⟩

/-- Second half of Krattenthaler's rectangular chain theorem: a `01`-grid `M` admits a south-east
chain in `[0, X) × [0, Y)` of length `n` if and only if `n ≤ (rectGrowth M X Y).colLen 0`. -/
theorem exists_isRectSEChain_length_iff_le_colLen_rectGrowth
    {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1) (X Y n : ℕ) :
    (∃ c, IsRectSEChain M X Y c ∧ c.length = n) ↔ n ≤ (rectGrowth M X Y).colLen 0 := by
  rw [rectGrowth_eq_tableauShape_robinsonSchensted hM X Y, List.colLen_zero_tableauShape,
    ← List.exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst']
  have hiff := isChain_iff_pairwise_of_trans (β := ℕ × ℕ) (R := fun p q ↦ p.1 < q.1 ∧ q.2 ≤ p.2)
    fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  constructor
  · rintro ⟨c, ⟨hmem, hchain⟩, hlen⟩
    have hpair := (hiff c).mp hchain
    have hrev_pair : c.reverse.Pairwise (fun a b ↦ b.1 < a.1 ∧ a.2 ≤ b.2) := by
      rw [List.pairwise_reverse]; exact hpair
    have hc_sub : List.Sublist c.reverse (rectCells M X Y) :=
      sublist_of_pairwise_of_subset rectReadOrder_asym
        (hrev_pair.imp fun h ↦
          (lt_or_eq_of_le h.2).elim Or.inl (fun heq ↦ Or.inr ⟨heq, h.1⟩))
        (pairwise_rectCells M X Y)
        (fun p hp ↦ mem_rectCells_iff.mpr (hmem p (List.mem_reverse.mp hp)))
    refine ⟨c.reverse.map Prod.fst, ?_,
      (List.pairwise_map.mpr (hrev_pair.imp fun h ↦ h.1)).sortedGT, by simp [hlen]⟩
    rw [← map_fst_rectCells]; exact hc_sub.map Prod.fst
  · rintro ⟨s, hs, hsort, hlen⟩
    rw [← map_fst_rectCells] at hs
    obtain ⟨c', hc'_sub, rfl⟩ := List.sublist_map_iff.mp hs
    refine ⟨c'.reverse, ⟨fun p hp ↦
      mem_rectCells_iff.mp (hc'_sub.subset (List.mem_reverse.mp hp)), (hiff _).mpr ?_⟩,
      by simpa using hlen⟩
    have hc'_ord := (pairwise_rectCells M X Y).sublist hc'_sub
    have hc'_gt : c'.Pairwise (fun a b ↦ b.1 < a.1) := List.pairwise_map.mp hsort.pairwise
    rw [List.pairwise_reverse]
    exact (hc'_ord.and hc'_gt).imp fun {a b} ⟨hord, hgt⟩ ↦
      ⟨hgt, by rcases hord with hlt | ⟨heq, _⟩ <;> omega⟩

end RectangularGrowth

end YoungDiagram
