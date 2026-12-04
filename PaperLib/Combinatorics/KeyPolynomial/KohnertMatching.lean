module

public import PaperLib.Combinatorics.KeyPolynomial.Kohnert

/-!
# Adjacent-Row Parenthesis Pairing and Crystal Strings on Diagrams

This module develops balanced parenthesis matching on two adjacent rows `strand r` and
`strandSucc r` of a cell diagram `D : Diagram n`, together with the mutually inverse raising and
lowering crystal operators `kohnertRaise r` and `kohnertLower r` and the induced `r`-string
decomposition.

Columns with a cell only in `strand r` act as opening parentheses `'('` (`IsOpenCol`), and columns
with a cell only in `strandSucc r` act as closing parentheses `')'` (`IsCloseCol`). Matching pairs
left-to-right leaves a list `unmatchedClose r D` of unmatched closing columns strictly to the left
of a list `unmatchedOpen r D` of unmatched opening columns.

## Main declarations

- `KeyPolynomial.IsOpenCol`, `KeyPolynomial.IsCloseCol`, `KeyPolynomial.rPairingStep`,
  `KeyPolynomial.rPairingFold`, `KeyPolynomial.rBound`, `KeyPolynomial.rPairing`,
  `KeyPolynomial.unmatchedClose`, `KeyPolynomial.unmatchedOpen`: adjacent-row parenthesis matching.
- `KeyPolynomial.mem_unmatchedClose_isCloseCol`, `KeyPolynomial.mem_unmatchedOpen_isOpenCol`,
  `KeyPolynomial.unmatchedClose_lt_unmatchedOpen`,
  `KeyPolynomial.diagramRowWeight_add_length_unmatchedClose`: structural invariants and row-weight
  difference identity.
- `KeyPolynomial.not_isCloseCol_after_head_close`, `KeyPolynomial.not_isOpenCol_before_last_open`,
  `KeyPolynomial.not_isCloseCol_of_unmatchedClose_nil`: gap lemmas used for Kohnert placement
  closure.
- `KeyPolynomial.kohnertRaise`, `KeyPolynomial.kohnertLower`, `KeyPolynomial.kohnertRaiseIter`,
  `KeyPolynomial.kohnertLowerIter`, `KeyPolynomial.rStringHead`,
  `KeyPolynomial.rPairing_kohnertRaise`, `KeyPolynomial.rPairing_kohnertLower`,
  `KeyPolynomial.kohnertLower_kohnertRaise`, `KeyPolynomial.kohnertRaise_kohnertLower`,
  `KeyPolynomial.lengths_kohnertRaiseIter`, `KeyPolynomial.lengths_kohnertLowerIter`,
  `KeyPolynomial.kohnertLowerIter_kohnertRaiseIter`,
  `KeyPolynomial.kohnertRaiseIter_kohnertLowerIter`,
  `KeyPolynomial.unmatchedClose_rStringHead`, `KeyPolynomial.kohnertLowerIter_rStringHead`,
  `KeyPolynomial.rStringHead_kohnertLowerIter`, `KeyPolynomial.diagramRowWeight_kohnertLowerIter`:
  crystal operators, string-head navigation, and weight-shift formulas along `r`-strings.
-/

@[expose] public section

namespace KeyPolynomial

open TauCeti.BraidGroup

section CrystalPairing

variable {n : ℕ}

/-- Column `c` is an open-parenthesis column of `D` at `r` (`strand r`-only). -/
def IsOpenCol (D : Diagram n) (r : Fin (n - 1)) (c : ℕ) : Prop :=
  (strand r, c) ∈ D ∧ (strandSucc r, c) ∉ D

/-- Defining equivalence for `IsOpenCol`. -/
theorem isOpenCol_def (D : Diagram n) (r : Fin (n - 1)) (c : ℕ) :
    IsOpenCol D r c ↔ (strand r, c) ∈ D ∧ (strandSucc r, c) ∉ D := Iff.rfl

/-- Decidability of `IsOpenCol`. -/
instance instDecidableIsOpenCol (D : Diagram n) (r : Fin (n - 1)) (c : ℕ) :
    Decidable (IsOpenCol D r c) :=
  inferInstanceAs (Decidable ((strand r, c) ∈ D ∧ (strandSucc r, c) ∉ D))

/-- Column `c` is a close-parenthesis column of `D` at `r` (`strandSucc r`-only). -/
def IsCloseCol (D : Diagram n) (r : Fin (n - 1)) (c : ℕ) : Prop :=
  (strand r, c) ∉ D ∧ (strandSucc r, c) ∈ D

/-- Defining equivalence for `IsCloseCol`. -/
theorem isCloseCol_def (D : Diagram n) (r : Fin (n - 1)) (c : ℕ) :
    IsCloseCol D r c ↔ (strand r, c) ∉ D ∧ (strandSucc r, c) ∈ D := Iff.rfl

/-- Decidability of `IsCloseCol`. -/
instance instDecidableIsCloseCol (D : Diagram n) (r : Fin (n - 1)) (c : ℕ) :
    Decidable (IsCloseCol D r c) :=
  inferInstanceAs (Decidable ((strand r, c) ∉ D ∧ (strandSucc r, c) ∈ D))

/-- One left-to-right parenthesis-matching step at column `c`, maintaining `(unmatchedClose,
unmatchedOpen)` with the rightmost unmatched column at the head of each list. -/
def rPairingStep (D : Diagram n) (r : Fin (n - 1)) (st : List ℕ × List ℕ) (c : ℕ) :
    List ℕ × List ℕ :=
  if IsOpenCol D r c then (st.1, c :: st.2)
  else if IsCloseCol D r c then
    match st.2 with
    | _ :: rest => (st.1, rest)
    | [] => (c :: st.1, [])
  else st

/-- Defining equation for `rPairingStep`. -/
theorem rPairingStep_def (D : Diagram n) (r : Fin (n - 1)) (st : List ℕ × List ℕ) (c : ℕ) :
    rPairingStep D r st c =
      if IsOpenCol D r c then (st.1, c :: st.2)
      else if IsCloseCol D r c then
        match st.2 with
        | _ :: rest => (st.1, rest)
        | [] => (c :: st.1, [])
      else st := rfl

/-- Fold `rPairingStep` over a list of column indices. -/
def rPairingFold (D : Diagram n) (r : Fin (n - 1)) (cs : List ℕ) (st : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  cs.foldl (rPairingStep D r) st

/-- Defining equation for `rPairingFold`. -/
theorem rPairingFold_def (D : Diagram n) (r : Fin (n - 1)) (cs : List ℕ) (st : List ℕ × List ℕ) :
    rPairingFold D r cs st = cs.foldl (rPairingStep D r) st := rfl

@[simp]
lemma rPairingFold_nil (D : Diagram n) (r : Fin (n - 1)) (st : List ℕ × List ℕ) :
    rPairingFold D r [] st = st := rfl

@[simp]
lemma rPairingFold_cons (D : Diagram n) (r : Fin (n - 1)) (c : ℕ) (cs : List ℕ)
    (st : List ℕ × List ℕ) :
    rPairingFold D r (c :: cs) st = rPairingFold D r cs (rPairingStep D r st c) := rfl

private lemma rPairingFold_append (D : Diagram n) (r : Fin (n - 1)) (cs₁ cs₂ : List ℕ)
    (st : List ℕ × List ℕ) :
    rPairingFold D r (cs₁ ++ cs₂) st = rPairingFold D r cs₂ (rPairingFold D r cs₁ st) :=
  List.foldl_append

/-- A canonical strict upper bound on all column indices appearing in `D`. -/
def rBound (D : Diagram n) : ℕ :=
  (D.image Prod.snd).sup id + 1

/-- Every cell of `D` has column index strictly below `rBound D`. -/
theorem col_lt_rBound {D : Diagram n} {p : Fin n × ℕ} (hp : p ∈ D) : p.2 < rBound D := by
  have hle : p.2 ≤ (D.image Prod.snd).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  simp only [rBound]; omega

/-- The unmatched `(close, open)` column lists of `D` at adjacent rows `strand r, strandSucc r`. -/
def rPairing (r : Fin (n - 1)) (D : Diagram n) : List ℕ × List ℕ :=
  rPairingFold D r (List.range (rBound D)) ([], [])

/-- Defining equation for `rPairing`. -/
theorem rPairing_def (r : Fin (n - 1)) (D : Diagram n) :
    rPairing r D = rPairingFold D r (List.range (rBound D)) ([], []) := rfl

/-- The list of unmatched `strandSucc r`-only columns of `D` (rightmost first). -/
def unmatchedClose (r : Fin (n - 1)) (D : Diagram n) : List ℕ := (rPairing r D).1

/-- The list of unmatched `strand r`-only columns of `D` (rightmost first, leftmost last). -/
def unmatchedOpen (r : Fin (n - 1)) (D : Diagram n) : List ℕ := (rPairing r D).2

private lemma rPairingStep_of_ge_rBound {D : Diagram n} (r : Fin (n - 1))
    (st : List ℕ × List ℕ) {c : ℕ} (hc : rBound D ≤ c) :
    rPairingStep D r st c = st := by
  have h1 : (strand r, c) ∉ D := fun h ↦ by have := col_lt_rBound h; omega
  have h2 : (strandSucc r, c) ∉ D := fun h ↦ by have := col_lt_rBound h; omega
  simp [rPairingStep_def, isOpenCol_def, isCloseCol_def, h1, h2]

private lemma rPairingFold_range_eq_of_ge {D : Diagram n} (r : Fin (n - 1)) {M : ℕ}
    (hM : rBound D ≤ M) :
    rPairingFold D r (List.range M) ([], []) = rPairing r D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero => simp [rPairing_def]
  | succ k ih =>
    rw [show rBound D + (k + 1) = (rBound D + k) + 1 by omega, List.range_succ,
      rPairingFold_append, ih (by omega), rPairingFold_cons, rPairingFold_nil,
      rPairingStep_of_ge_rBound r _ (by omega)]

private lemma rPairingFold_congr {D₁ D₂ : Diagram n} (r : Fin (n - 1)) {cs : List ℕ}
    (h : ∀ c ∈ cs, ((strand r, c) ∈ D₁ ↔ (strand r, c) ∈ D₂) ∧
      ((strandSucc r, c) ∈ D₁ ↔ (strandSucc r, c) ∈ D₂))
    (st : List ℕ × List ℕ) :
    rPairingFold D₁ r cs st = rPairingFold D₂ r cs st := by
  induction cs generalizing st with
  | nil => rfl
  | cons c cs ih =>
    rcases h c (List.mem_cons_self ..) with ⟨hi, hj⟩
    have hstep : rPairingStep D₁ r st c = rPairingStep D₂ r st c := by
      simp only [rPairingStep_def, isOpenCol_def, isCloseCol_def, hi, hj]
    simp only [rPairingFold_cons, hstep]
    exact ih (fun c' hc' ↦ h c' (List.mem_cons_of_mem c hc')) _

private lemma rPairingFold_close_len_ge (D : Diagram n) (r : Fin (n - 1)) (cs : List ℕ)
    (st : List ℕ × List ℕ) :
    st.1.length ≤ (rPairingFold D r cs st).1.length := by
  induction cs generalizing st with
  | nil => exact le_rfl
  | cons c cs ih =>
    refine le_trans ?_ (ih _)
    simp only [rPairingStep_def]
    split_ifs
    · exact le_rfl
    · cases st.2 with
      | nil => simp
      | cons _ _ => exact le_rfl
    · exact le_rfl

private lemma rPairingFold_mem_close_or (D : Diagram n) (r : Fin (n - 1)) (cs : List ℕ)
    (st : List ℕ × List ℕ) {x : ℕ} (hx : x ∈ (rPairingFold D r cs st).1) :
    x ∈ st.1 ∨ (x ∈ cs ∧ IsCloseCol D r x) := by
  induction cs generalizing st with
  | nil => exact Or.inl hx
  | cons c cs ih =>
    rcases ih _ hx with h1 | ⟨hmem, hcl⟩
    · simp only [rPairingStep_def] at h1
      split_ifs at h1 with ho hc
      · exact Or.inl h1
      · cases h2 : st.2 with
        | nil =>
          rw [h2] at h1
          rcases List.mem_cons.mp h1 with rfl | hrest
          · exact Or.inr ⟨List.mem_cons_self .., hc⟩
          · exact Or.inl hrest
        | cons _ _ => rw [h2] at h1; exact Or.inl h1
      · exact Or.inl h1
    · exact Or.inr ⟨List.mem_cons_of_mem c hmem, hcl⟩

private lemma rPairingFold_mem_open_or (D : Diagram n) (r : Fin (n - 1)) (cs : List ℕ)
    (st : List ℕ × List ℕ) {x : ℕ} (hx : x ∈ (rPairingFold D r cs st).2) :
    x ∈ st.2 ∨ (x ∈ cs ∧ IsOpenCol D r x) := by
  induction cs generalizing st with
  | nil => exact Or.inl hx
  | cons c cs ih =>
    rcases ih _ hx with h1 | ⟨hmem, hop⟩
    · simp only [rPairingStep_def] at h1
      split_ifs at h1 with ho hc
      · rcases List.mem_cons.mp h1 with rfl | hrest
        · exact Or.inr ⟨List.mem_cons_self .., ho⟩
        · exact Or.inl hrest
      · cases h2 : st.2 with
        | nil => rw [h2] at h1; simp at h1
        | cons a rest =>
          rw [h2] at h1
          exact Or.inl (h2 ▸ List.mem_cons_of_mem a h1)
      · exact Or.inl h1
    · exact Or.inr ⟨List.mem_cons_of_mem c hmem, hop⟩

private lemma rPairingFold_close_prefix (D : Diagram n) (r : Fin (n - 1)) (cs : List ℕ)
    (st : List ℕ × List ℕ) :
    ∃ pfx : List ℕ, (rPairingFold D r cs st).1 = pfx ++ st.1 := by
  induction cs generalizing st with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    rcases ih (rPairingStep D r st c) with ⟨pfx, hpfx⟩
    rw [rPairingFold_cons, hpfx]
    simp only [rPairingStep_def]
    split_ifs
    · exact ⟨pfx, rfl⟩
    · cases st.2 with
      | nil => exact ⟨pfx ++ [c], by simp⟩
      | cons _ _ => exact ⟨pfx, rfl⟩
    · exact ⟨pfx, rfl⟩

private lemma rPairingFold_range_invariants (D : Diagram n) (r : Fin (n - 1)) (M : ℕ) :
    let st := rPairingFold D r (List.range M) ([], [])
    (∀ x ∈ st.1, x < M ∧ IsCloseCol D r x) ∧
    (∀ x ∈ st.2, x < M ∧ IsOpenCol D r x) ∧
    st.1.Pairwise (· > ·) ∧
    st.2.Pairwise (· > ·) ∧
    (∀ d ∈ st.1, ∀ c ∈ st.2, d < c) ∧
    ((Finset.range M).filter (fun c ↦ (strand r, c) ∈ D)).card + st.1.length =
      ((Finset.range M).filter (fun c ↦ (strandSucc r, c) ∈ D)).card + st.2.length := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases ih with ⟨h1, h2, hp1, hp2, hlt, hwt⟩
    set st := rPairingFold D r (List.range M) ([], [])
    have hstep_eq : rPairingFold D r (List.range (M + 1)) ([], []) = rPairingStep D r st M := by
      rw [List.range_succ, rPairingFold_append, rPairingFold_cons, rPairingFold_nil]
    have hcard : ∀ s : Fin n, ((Finset.range (M + 1)).filter (fun c ↦ (s, c) ∈ D)).card =
        ((Finset.range M).filter (fun c ↦ (s, c) ∈ D)).card + if (s, M) ∈ D then 1 else 0 := by
      intro s; rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> [rw [Finset.card_insert_of_notMem (by simp)]; simp]
    dsimp only; rw [hstep_eq, rPairingStep_def]
    split_ifs with ho hc
    · refine ⟨fun x hx ↦ ⟨Nat.lt_succ_of_lt (h1 x hx).1, (h1 x hx).2⟩, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun hxm ↦ ⟨hxm ▸ Nat.lt_succ_self M, hxm ▸ ho⟩)
          (fun hr ↦ ⟨Nat.lt_succ_of_lt (h2 x hr).1, (h2 x hr).2⟩),
        hp1, List.pairwise_cons.mpr ⟨fun y hy ↦ (h2 y hy).1, hp2⟩, fun d hd c hc' ↦
        (List.mem_cons.mp hc').elim (fun hcm ↦ hcm ▸ (h1 d hd).1) (hlt d hd c), ?_⟩
      rw [hcard, hcard]; simp only [ho.1, ho.2, ite_true, ite_false, List.length_cons]; omega
    · cases hop : st.2 with
      | nil =>
        refine ⟨fun x hx ↦ (List.mem_cons.mp hx).elim
          (fun hxm ↦ ⟨hxm ▸ Nat.lt_succ_self M, hxm ▸ hc⟩)
          (fun hr ↦ ⟨Nat.lt_succ_of_lt (h1 x hr).1, (h1 x hr).2⟩),
          by simp, List.pairwise_cons.mpr ⟨fun y hy ↦ (h1 y hy).1, hp1⟩, by simp, by simp, ?_⟩
        rw [hcard, hcard]; rw [hop] at hwt
        simp only [hc.1, hc.2, ite_true, ite_false, List.length_cons, List.length_nil] at hwt ⊢
        omega
      | cons a rest =>
        refine ⟨fun x hx ↦ ⟨Nat.lt_succ_of_lt (h1 x hx).1, (h1 x hx).2⟩,
          fun x hx ↦ ⟨Nat.lt_succ_of_lt (h2 x (hop ▸ List.mem_cons_of_mem a hx)).1,
            (h2 x (hop ▸ List.mem_cons_of_mem a hx)).2⟩,
          hp1, (List.pairwise_cons.mp (hop ▸ hp2)).2,
          fun d hd c hc' ↦ hlt d hd c (hop ▸ List.mem_cons_of_mem a hc'), ?_⟩
        rw [hcard, hcard]; rw [hop] at hwt
        simp only [hc.1, hc.2, ite_true, ite_false, List.length_cons] at hwt ⊢; omega
    · refine ⟨fun x hx ↦ ⟨Nat.lt_succ_of_lt (h1 x hx).1, (h1 x hx).2⟩,
        fun x hx ↦ ⟨Nat.lt_succ_of_lt (h2 x hx).1, (h2 x hx).2⟩, hp1, hp2, hlt, ?_⟩
      rw [hcard, hcard]
      have hiff : (strand r, M) ∈ D ↔ (strandSucc r, M) ∈ D := by
        simp only [isOpenCol_def, isCloseCol_def] at ho hc; tauto
      by_cases hi : (strand r, M) ∈ D
      · simp only [hi, hiff.mp hi, ite_true]; omega
      · simp only [hi, mt hiff.mpr hi, ite_false]; omega

/-- Every element of `unmatchedClose r D` is a close-parenthesis column of `D`. -/
theorem mem_unmatchedClose_isCloseCol {r : Fin (n - 1)} {D : Diagram n} {d : ℕ}
    (hd : d ∈ unmatchedClose r D) : IsCloseCol D r d :=
  ((rPairingFold_range_invariants D r (rBound D)).1 d hd).2

/-- Every element of `unmatchedOpen r D` is an open-parenthesis column of `D`. -/
theorem mem_unmatchedOpen_isOpenCol {r : Fin (n - 1)} {D : Diagram n} {c : ℕ}
    (hc : c ∈ unmatchedOpen r D) : IsOpenCol D r c :=
  ((rPairingFold_range_invariants D r (rBound D)).2.1 c hc).2

/-- Every unmatched close column lies strictly to the left of every unmatched open column. -/
theorem unmatchedClose_lt_unmatchedOpen {r : Fin (n - 1)} {D : Diagram n} {d c : ℕ}
    (hd : d ∈ unmatchedClose r D) (hc : c ∈ unmatchedOpen r D) : d < c :=
  (rPairingFold_range_invariants D r (rBound D)).2.2.2.2.1 d hd c hc

/-- Weight-difference invariant of the `r`-pairing:
`w_i + |unmatchedClose| = w_j + |unmatchedOpen|`. -/
theorem diagramRowWeight_add_length_unmatchedClose (r : Fin (n - 1)) (D : Diagram n) :
    diagramRowWeight D (strand r) + (unmatchedClose r D).length =
      diagramRowWeight D (strandSucc r) + (unmatchedOpen r D).length := by
  have hwt := (rPairingFold_range_invariants D r (rBound D)).2.2.2.2.2
  have hrow : ∀ s : Fin n,
      ((Finset.range (rBound D)).filter (fun c ↦ (s, c) ∈ D)).card = diagramRowWeight D s := by
    intro s
    rw [← card_diagramRowSet]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_range, mem_diagramRowSet_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨col_lt_rBound h, h⟩⟩
  rw [hrow (strand r), hrow (strandSucc r)] at hwt
  exact hwt

/-! ### Stack-Shift Lemmas and Gap Lemmas -/

private lemma exists_append_singleton_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ l₁ : List α, ∃ a : α, l = l₁ ++ [a] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

private lemma rPairingFold_append_bot (D : Diagram n) (r : Fin (n - 1)) (cs : List ℕ)
    (cl cl₂ op bot : List ℕ)
    (hno : (rPairingFold D r cs (cl, op)).1.length = cl.length) :
    rPairingFold D r cs (cl₂, op ++ bot) =
      (cl₂, (rPairingFold D r cs (cl, op)).2 ++ bot) := by
  induction cs generalizing op with
  | nil => rfl
  | cons c cs ih =>
    simp only [rPairingFold_cons, rPairingStep_def] at hno ⊢
    split_ifs at hno ⊢ with ho hc
    · exact ih (c :: op) hno
    · cases op with
      | nil =>
        dsimp only at hno
        have hge := rPairingFold_close_len_ge D r cs (c :: cl, [])
        simp only [List.length_cons] at hge; omega
      | cons _ rest => exact ih rest hno
    · exact ih op hno

private lemma rPairingFold_strip_bot (D : Diagram n) (r : Fin (n - 1)) (cs : List ℕ)
    (cl cl₂ op : List ℕ) (c₀ : ℕ)
    (hnot_cs : c₀ ∉ cs) (hnot_op : c₀ ∉ op)
    (hmem : c₀ ∈ (rPairingFold D r cs (cl, op ++ [c₀])).2) :
    (rPairingFold D r cs (cl, op ++ [c₀])).1 = cl ∧
    (rPairingFold D r cs (cl, op ++ [c₀])).2 =
      (rPairingFold D r cs (cl₂, op)).2 ++ [c₀] ∧
    (rPairingFold D r cs (cl₂, op)).1 = cl₂ := by
  induction cs generalizing op with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons c cs ih =>
    have hc_ne : c ≠ c₀ := fun h ↦ hnot_cs (h ▸ List.mem_cons_self ..)
    have hnot_cs' : c₀ ∉ cs := fun h ↦ hnot_cs (List.mem_cons_of_mem c h)
    simp only [rPairingFold_cons, rPairingStep_def] at hmem ⊢
    split_ifs at hmem ⊢ with ho hc
    · exact ih (c :: op) hnot_cs'
        (fun h ↦ (List.mem_cons.mp h).elim (fun heq ↦ hc_ne heq.symm) hnot_op) hmem
    · cases op with
      | nil =>
        simp only [List.nil_append] at hmem
        rcases rPairingFold_mem_open_or D r cs (cl, []) hmem with h1 | ⟨h2, _⟩
        · simp at h1
        · exact absurd h2 hnot_cs'
      | cons a rest =>
        exact ih rest hnot_cs' (fun h ↦ hnot_op (List.mem_cons_of_mem a h)) hmem
    · exact ih op hnot_cs' hnot_op hmem

private lemma rPairingFold_bot_survives (D : Diagram n) (r : Fin (n - 1)) (cs : List ℕ)
    (cl l₁ : List ℕ) (c₀ k : ℕ)
    (hnot_cs : c₀ ∉ cs) (hc₀ : c₀ ∈ l₁)
    (hmem : c₀ ∈ (rPairingFold D r cs (cl, l₁ ++ [k])).2) :
    k ∈ (rPairingFold D r cs (cl, l₁ ++ [k])).2 := by
  induction cs generalizing l₁ with
  | nil => simp
  | cons c cs ih =>
    have hnot_cs' : c₀ ∉ cs := fun h ↦ hnot_cs (List.mem_cons_of_mem c h)
    simp only [rPairingFold_cons, rPairingStep_def] at hmem ⊢
    split_ifs at hmem ⊢ with ho hc
    · exact ih (c :: l₁) hnot_cs' (List.mem_cons_of_mem c hc₀) hmem
    · cases l₁ with
      | nil => simp at hc₀
      | cons a rest =>
        by_cases hrest : c₀ ∈ rest
        · exact ih rest hnot_cs' hrest hmem
        · by_cases hkc : k = c₀
          · subst hkc; exact hmem
          · exfalso
            rcases rPairingFold_mem_open_or D r cs (cl, rest ++ [k]) hmem with h1 | ⟨h2, _⟩
            · rcases List.mem_append.mp h1 with h3 | h3
              · exact hrest h3
              · exact hkc (List.mem_singleton.mp h3).symm
            · exact hnot_cs' h2
    · exact ih l₁ hnot_cs' hc₀ hmem

private lemma range_split {M c : ℕ} (hc : c < M) :
    List.range M = List.range c ++ c :: (List.range (M - c - 1)).map (· + (c + 1)) := by
  refine List.ext_getElem (by simp; omega) (fun i h1 h2 ↦ ?_)
  have hi : i < M := by simpa using h1
  simp only [List.getElem_range]
  by_cases hic : i < c
  · rw [List.getElem_append_left (by simp [hic])]; simp
  · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_range]
    by_cases heq : i = c
    · subst heq; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show c + 1 ≤ i by omega)
      have hsub : i - c = m + 1 := by omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega

private lemma rPairing_state_at_head_close {D : Diagram n} {r : Fin (n - 1)} {d : ℕ}
    {cl_tail : List ℕ} (hhead : unmatchedClose r D = d :: cl_tail) :
    let M := rBound D
    d < M ∧
    (rPairingFold D r (List.range d) ([], [])).1 = cl_tail ∧
    (rPairingFold D r (List.range d) ([], [])).2 = [] ∧
    IsCloseCol D r d ∧
    (rPairingFold D r ((List.range (M - d - 1)).map (· + (d + 1))) (d :: cl_tail, [])).1 =
      d :: cl_tail := by
  have hinv := rPairingFold_range_invariants D r (rBound D)
  have hd_mem : d ∈ unmatchedClose r D := hhead ▸ List.mem_cons_self ..
  have hd_lt : d < rBound D := (hinv.1 d hd_mem).1
  have hd_cl : IsCloseCol D r d := (hinv.1 d hd_mem).2
  set suf := (List.range (rBound D - d - 1)).map (· + (d + 1))
  set pre := rPairingFold D r (List.range d) ([], [])
  have hfull : rPairing r D = rPairingFold D r suf (rPairingStep D r pre d) := by
    rw [rPairing_def, range_split hd_lt, rPairingFold_append, rPairingFold_cons]
  have hpre2_nil : pre.2 = [] := by
    by_contra hne
    rcases List.exists_cons_of_ne_nil hne with ⟨a, rest, hpre2⟩
    have hstep : rPairingStep D r pre d = (pre.1, rest) := by
      simp [rPairingStep_def, isOpenCol_def, hd_cl.1, hd_cl, hpre2]
    have hmem_d : d ∈ (rPairingFold D r suf (pre.1, rest)).1 := by
      rw [← hstep, ← hfull]; exact hd_mem
    rcases rPairingFold_mem_close_or D r suf (pre.1, rest) hmem_d with h1 | ⟨h2, _⟩
    · have := ((rPairingFold_range_invariants D r d).1 d h1).1; omega
    · rcases List.mem_map.mp h2 with ⟨_, _, heq⟩; omega
  have hstep : rPairingStep D r pre d = (d :: pre.1, []) := by
    simp [rPairingStep_def, isOpenCol_def, hd_cl.1, hd_cl, hpre2_nil]
  rcases rPairingFold_close_prefix D r suf (d :: pre.1, []) with ⟨pfx, hpfx⟩
  have hfull1 : d :: cl_tail = pfx ++ (d :: pre.1) := by
    rw [← hhead, unmatchedClose, hfull, hstep, hpfx]
  have hpfx_nil : pfx = [] := by
    cases pfx with
    | nil => rfl
    | cons x pfx' =>
      exfalso
      have hd_in : d ∈ cl_tail := by
        rw [(List.cons.inj hfull1).2]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      have hpw : (d :: cl_tail).Pairwise (· > ·) := by
        rw [← hhead]; exact hinv.2.2.1
      exact Nat.lt_irrefl d ((List.pairwise_cons.mp hpw).1 d hd_in)
  rw [hpfx_nil, List.nil_append] at hfull1 hpfx
  have hpre1 : pre.1 = cl_tail := (List.cons.inj hfull1).2.symm
  refine ⟨hd_lt, hpre1, hpre2_nil, hd_cl, ?_⟩
  rw [← hpre1]; exact hpfx

private lemma rPairing_state_at_last_open {D : Diagram n} {r : Fin (n - 1)} {c₀ : ℕ}
    {op_init : List ℕ} (hlast : unmatchedOpen r D = op_init ++ [c₀]) :
    let M := rBound D
    c₀ < M ∧
    (rPairingFold D r (List.range c₀) ([], [])).1 = unmatchedClose r D ∧
    (rPairingFold D r (List.range c₀) ([], [])).2 = [] ∧
    IsOpenCol D r c₀ ∧
    rPairingFold D r ((List.range (M - c₀ - 1)).map (· + (c₀ + 1))) (unmatchedClose r D, []) =
      (unmatchedClose r D, op_init) := by
  have hinv := rPairingFold_range_invariants D r (rBound D)
  have hc_mem : c₀ ∈ unmatchedOpen r D :=
    hlast ▸ List.mem_append_right _ (List.mem_singleton_self _)
  have hc_lt : c₀ < rBound D := (hinv.2.1 c₀ hc_mem).1
  have hc_op : IsOpenCol D r c₀ := (hinv.2.1 c₀ hc_mem).2
  set suf := (List.range (rBound D - c₀ - 1)).map (· + (c₀ + 1))
  set pre := rPairingFold D r (List.range c₀) ([], [])
  have hfull : rPairing r D = rPairingFold D r suf (rPairingStep D r pre c₀) := by
    rw [rPairing_def, range_split hc_lt, rPairingFold_append, rPairingFold_cons]
  have hstep : rPairingStep D r pre c₀ = (pre.1, c₀ :: pre.2) := by
    simp [rPairingStep_def, hc_op]
  have hnot_suf : c₀ ∉ suf := by
    intro hm; rcases List.mem_map.mp hm with ⟨_, _, heq⟩; omega
  have hpre2_nil : pre.2 = [] := by
    by_contra hne
    obtain ⟨l₁, k, hpre2⟩ := exists_append_singleton_of_ne_nil hne
    have hk_lt : k < c₀ :=
      ((rPairingFold_range_invariants D r c₀).2.1 k (hpre2 ▸ List.mem_append_right _
        (List.mem_singleton_self _))).1
    have hc_in : c₀ ∈ (rPairingFold D r suf (pre.1, (c₀ :: l₁) ++ [k])).2 := by
      have : (c₀ :: l₁) ++ [k] = c₀ :: pre.2 := by rw [hpre2]; simp
      rw [this, ← hstep, ← hfull]; exact hc_mem
    have hk_in : k ∈ unmatchedOpen r D := by
      have hsurv := rPairingFold_bot_survives D r suf pre.1 (c₀ :: l₁) c₀ k hnot_suf
        (List.mem_cons_self ..) hc_in
      have : (c₀ :: l₁) ++ [k] = c₀ :: pre.2 := by rw [hpre2]; simp
      rw [this, ← hstep, ← hfull] at hsurv
      exact hsurv
    rw [hlast] at hk_in
    rcases List.mem_append.mp hk_in with hk_init | hk_eq
    · have hpw : (op_init ++ [c₀]).Pairwise (· > ·) := by
        rw [← hlast]; exact hinv.2.2.2.1
      have hgt : k > c₀ :=
        (List.pairwise_append.mp hpw).2.2 k hk_init c₀ (List.mem_singleton_self _)
      omega
    · exact hk_lt.ne (List.mem_singleton.mp hk_eq)
  have hstrip := rPairingFold_strip_bot D r suf pre.1 (unmatchedClose r D) [] c₀ hnot_suf
    List.not_mem_nil (by rw [List.nil_append, ← hpre2_nil, ← hstep, ← hfull]; exact hc_mem)
  have hcl_eq : pre.1 = unmatchedClose r D := by
    rw [unmatchedClose, hfull, hstep, hpre2_nil]; exact hstrip.1.symm
  have hop_eq : (rPairingFold D r suf (unmatchedClose r D, [])).2 = op_init := by
    have h2 : unmatchedOpen r D = (rPairingFold D r suf (unmatchedClose r D, [])).2 ++ [c₀] := by
      rw [unmatchedOpen, hfull, hstep, hpre2_nil]; exact hstrip.2.1
    rw [hlast] at h2
    exact (List.append_inj_left' h2 rfl).symm
  refine ⟨hc_lt, hcl_eq, hpre2_nil, hc_op, Prod.ext hstrip.2.2 hop_eq⟩

/-- Gap lemma for `kohnertRaise`: if `d` is the rightmost unmatched closing column and no column in
`(d, c)` is an opening column, then column `c` cannot be a closing column. -/
theorem not_isCloseCol_after_head_close {D : Diagram n} {r : Fin (n - 1)} {d c : ℕ}
    {cl_tail : List ℕ} (hhead : unmatchedClose r D = d :: cl_tail)
    (hdc : d < c) (hno_open : ∀ k : ℕ, d < k → k < c → ¬ IsOpenCol D r k) :
    ¬ IsCloseCol D r c := by
  intro hc_cl
  have hst := rPairing_state_at_head_close hhead
  have hc_lt : c < rBound D := col_lt_rBound hc_cl.2
  have hlen : (rPairingFold D r ((List.range (rBound D - d - 1)).map (· + (d + 1)))
      (d :: cl_tail, [])).1.length = (d :: cl_tail).length := by rw [hst.2.2.2.2]
  have hsplit : (List.range (rBound D - d - 1)).map (· + (d + 1)) =
      (List.range (c - d - 1)).map (· + (d + 1)) ++
      c :: (List.range (rBound D - c - 1)).map (· + (c + 1)) := by
    have hs := range_split (M := rBound D - d - 1) (c := c - d - 1) (by omega)
    rw [hs, List.map_append, List.map_cons, List.map_map]
    congr 1
    · congr 1
      · omega
      · rw [show rBound D - d - 1 - (c - d - 1) - 1 = rBound D - c - 1 by omega]
        apply List.map_congr_left
        intro x _; dsimp only [Function.comp_apply]; omega
  rw [hsplit, rPairingFold_append, rPairingFold_cons] at hlen
  have hmid_nil : (rPairingFold D r ((List.range (c - d - 1)).map (· + (d + 1)))
      (d :: cl_tail, [])).2 = [] := by
    by_contra hne
    rcases List.exists_cons_of_ne_nil hne with ⟨x, _, hx⟩
    rcases rPairingFold_mem_open_or D r _ (d :: cl_tail, []) (hx ▸ List.mem_cons_self ..) with
      h1 | ⟨h2, hop⟩
    · simp at h1
    · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
      rw [List.mem_range] at hy
      exact hno_open (y + (d + 1)) (by omega) (by omega) hop
  set mid := rPairingFold D r ((List.range (c - d - 1)).map (· + (d + 1))) (d :: cl_tail, [])
  have hstep_c : (rPairingStep D r mid c).1.length = mid.1.length + 1 := by
    simp [rPairingStep_def, isOpenCol_def, hc_cl.1, hc_cl, hmid_nil]
  have hge1 : (d :: cl_tail).length ≤ mid.1.length :=
    rPairingFold_close_len_ge D r ((List.range (c - d - 1)).map (· + (d + 1))) (d :: cl_tail, [])
  have hge2 := rPairingFold_close_len_ge D r ((List.range (rBound D - c - 1)).map (· + (c + 1)))
    (rPairingStep D r mid c)
  omega

/-- Gap lemma for `kohnertLower`: if `c₀` is the leftmost unmatched opening column and no column in
`(k, c₀)` is a closing column, then column `k` cannot be an opening column. -/
theorem not_isOpenCol_before_last_open {D : Diagram n} {r : Fin (n - 1)} {k c₀ : ℕ}
    {op_init : List ℕ} (hlast : unmatchedOpen r D = op_init ++ [c₀])
    (hkc : k < c₀) (hno_close : ∀ m : ℕ, k < m → m < c₀ → ¬ IsCloseCol D r m) :
    ¬ IsOpenCol D r k := by
  intro hk_op
  have hst := rPairing_state_at_last_open hlast
  have hnil : (rPairingFold D r (List.range c₀) ([], [])).2 = [] := hst.2.2.1
  rw [range_split hkc, rPairingFold_append, rPairingFold_cons] at hnil
  set pre_k := rPairingFold D r (List.range k) ([], [])
  have hstep_k : rPairingStep D r pre_k k = (pre_k.1, k :: pre_k.2) := by
    simp [rPairingStep_def, hk_op]
  rw [hstep_k] at hnil
  have hstay : ∀ (cs : List ℕ) (st : List ℕ × List ℕ),
      (∀ m ∈ cs, ¬ IsCloseCol D r m) → k ∈ st.2 → k ∈ (rPairingFold D r cs st).2 := by
    intro cs
    induction cs with
    | nil => intro _ _ hk; exact hk
    | cons m cs ih =>
      intro st hnc hk
      rw [rPairingFold_cons]
      refine ih _ (fun x hx ↦ hnc x (List.mem_cons_of_mem m hx)) ?_
      simp only [rPairingStep_def]
      split_ifs with ho hc
      · exact List.mem_cons_of_mem m hk
      · exact absurd hc (hnc m (List.mem_cons_self ..))
      · exact hk
  have hk_mem := hstay ((List.range (c₀ - k - 1)).map (· + (k + 1))) (pre_k.1, k :: pre_k.2)
    (fun m hm ↦ by
      rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
      rw [List.mem_range] at hy
      exact hno_close (y + (k + 1)) (by omega) (by omega))
    (List.mem_cons_self ..)
  rw [hnil] at hk_mem
  simp at hk_mem

/-- Gap lemma for string heads: if `unmatchedClose r D = []` and no column `< c₀` is an opening
column, then column `c₀` cannot be a closing column. -/
theorem not_isCloseCol_of_unmatchedClose_nil {D : Diagram n} {r : Fin (n - 1)} {c₀ : ℕ}
    (hcl : unmatchedClose r D = []) (hno_open : ∀ k : ℕ, k < c₀ → ¬ IsOpenCol D r k) :
    ¬ IsCloseCol D r c₀ := by
  intro hc_cl
  have hlt_b : c₀ < rBound D := col_lt_rBound hc_cl.2
  have hnil : (rPairingFold D r (List.range c₀) ([], [])).2 = [] := by
    by_contra hne
    rcases List.exists_cons_of_ne_nil hne with ⟨x, _, hx⟩
    rcases rPairingFold_mem_open_or D r (List.range c₀) ([], [])
      (hx ▸ List.mem_cons_self ..) with h1 | ⟨h2, hop⟩
    · simp at h1
    · exact hno_open x (List.mem_range.mp h2) hop
  have hlen : (unmatchedClose r D).length = 0 := by rw [hcl]; rfl
  rw [unmatchedClose, rPairing_def, range_split hlt_b, rPairingFold_append,
    rPairingFold_cons] at hlen
  have hstep_c₀ :
      1 ≤ (rPairingStep D r (rPairingFold D r (List.range c₀) ([], [])) c₀).1.length := by
    simp [rPairingStep_def, isOpenCol_def, hc_cl.1, hc_cl, hnil]
  have hge := rPairingFold_close_len_ge D r
    ((List.range (rBound D - c₀ - 1)).map (· + (c₀ + 1)))
    (rPairingStep D r (rPairingFold D r (List.range c₀) ([], [])) c₀)
  omega

/-! ### Raising and Lowering Crystal Operators -/

/-- The crystal raising operator `e_r` on diagrams: moves the rightmost unmatched
`strandSucc r`-only cell down to row `strand r`, or returns `none` if `unmatchedClose r D` is
empty. -/
def kohnertRaise (r : Fin (n - 1)) (D : Diagram n) : Option (Diagram n) :=
  match unmatchedClose r D with
  | [] => none
  | d :: _ => some (kohnertMove D (strandSucc r) (strand r) d)

/-- Defining equation for `kohnertRaise`. -/
theorem kohnertRaise_def (r : Fin (n - 1)) (D : Diagram n) :
    kohnertRaise r D = match unmatchedClose r D with
      | [] => none
      | d :: _ => some (kohnertMove D (strandSucc r) (strand r) d) := rfl

/-- The crystal lowering operator `f_r` on diagrams: moves the leftmost unmatched `strand r`-only
cell up to row `strandSucc r`, or returns `none` if `unmatchedOpen r D` is empty. -/
def kohnertLower (r : Fin (n - 1)) (D : Diagram n) : Option (Diagram n) :=
  match (unmatchedOpen r D).getLast? with
  | none => none
  | some c => some (kohnertMove D (strand r) (strandSucc r) c)

/-- Defining equation for `kohnertLower`. -/
theorem kohnertLower_def (r : Fin (n - 1)) (D : Diagram n) :
    kohnertLower r D = match (unmatchedOpen r D).getLast? with
      | none => none
      | some c => some (kohnertMove D (strand r) (strandSucc r) c) := rfl

private lemma rBound_kohnertMove_le {D : Diagram n} {a b : Fin n} {c : ℕ} (ha : (a, c) ∈ D) :
    rBound (kohnertMove D a b c) ≤ rBound D := by
  refine Nat.add_le_add_right (Finset.sup_mono fun k hk ↦ ?_) 1
  rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
  rcases (mem_kohnertMove_iff ..).mp hp with rfl | ⟨_, hpD⟩
  · exact Finset.mem_image.mpr ⟨(a, c), ha, rfl⟩
  · exact Finset.mem_image.mpr ⟨p, hpD, rfl⟩

private lemma rPairingFold_congr_kohnertMove {D : Diagram n} (r : Fin (n - 1)) {a b : Fin n}
    {c₀ : ℕ} {cs : List ℕ} (hnot : c₀ ∉ cs) (st : List ℕ × List ℕ) :
    rPairingFold (kohnertMove D a b c₀) r cs st = rPairingFold D r cs st :=
  rPairingFold_congr r (fun c hc ↦ by
    have hne : c ≠ c₀ := fun h ↦ hnot (h ▸ hc)
    simp [mem_kohnertMove_iff, hne]) st

private lemma kohnertMove_kohnertMove_self {D : Diagram n} {a b : Fin n} {c : ℕ}
    (hab : a ≠ b) (ha : (a, c) ∈ D) (hb : (b, c) ∉ D) :
    kohnertMove (kohnertMove D a b c) b a c = D := by
  ext p
  rw [mem_kohnertMove_iff, mem_kohnertMove_iff]
  by_cases h1 : p = (a, c)
  · rw [h1]; simp [ha]
  · by_cases h2 : p = (b, c)
    · rw [h2]; simp [hb, hab.symm]
    · simp [h1, h2]

/-- Effect of `kohnertRaise` on `rPairing`: drops the head of `unmatchedClose` and appends it to
the end of `unmatchedOpen`. -/
theorem rPairing_kohnertRaise {r : Fin (n - 1)} {D D' : Diagram n} {d : ℕ} {cl_tail : List ℕ}
    (hhead : unmatchedClose r D = d :: cl_tail)
    (hD' : D' = kohnertMove D (strandSucc r) (strand r) d) :
    rPairing r D' = (cl_tail, unmatchedOpen r D ++ [d]) := by
  subst hD'
  have hst := rPairing_state_at_head_close hhead
  have hd_lt : d < rBound D := hst.1
  have hd_cl : IsCloseCol D r d := hst.2.2.2.1
  rw [← rPairingFold_range_eq_of_ge r (rBound_kohnertMove_le hd_cl.2), range_split hd_lt,
    rPairingFold_append, rPairingFold_cons,
    rPairingFold_congr_kohnertMove (cs := List.range d) r (by simp)]
  set pre := rPairingFold D r (List.range d) ([], [])
  have hop_d : IsOpenCol (kohnertMove D (strandSucc r) (strand r) d) r d := by
    simp only [isOpenCol_def, mem_kohnertMove_iff, true_or, true_and]
    rintro (heq | ⟨hneq, _⟩)
    · exact (strand_ne_strandSucc r).symm (Prod.mk.inj heq).1
    · exact hneq rfl
  have hstep_d : rPairingStep (kohnertMove D (strandSucc r) (strand r) d) r pre d =
      (cl_tail, [d]) := by
    simp [rPairingStep_def, hop_d, hst.2.1, hst.2.2.1]
  rw [hstep_d]
  set suf := (List.range (rBound D - d - 1)).map (· + (d + 1))
  rw [rPairingFold_congr_kohnertMove (cs := suf) r
    (fun h ↦ by rcases List.mem_map.mp h with ⟨_, _, heq⟩; omega)]
  have hshift := rPairingFold_append_bot D r suf (d :: cl_tail) cl_tail [] [d]
    (by rw [hst.2.2.2.2])
  have hop_eq : (rPairingFold D r suf (d :: cl_tail, [])).2 = unmatchedOpen r D := by
    rw [unmatchedOpen, rPairing_def, range_split hd_lt, rPairingFold_append, rPairingFold_cons]
    have hs : rPairingStep D r pre d = (d :: cl_tail, []) := by
      simp [rPairingStep_def, isOpenCol_def, hd_cl.1, hd_cl, hst.2.1, hst.2.2.1]
    rw [hs]
  simpa only [List.nil_append, hop_eq] using hshift

/-- Effect of `kohnertLower` on `rPairing`: drops the last element of `unmatchedOpen` and prepends
it to `unmatchedClose`. -/
theorem rPairing_kohnertLower {r : Fin (n - 1)} {D D' : Diagram n} {c₀ : ℕ} {op_init : List ℕ}
    (hlast : unmatchedOpen r D = op_init ++ [c₀])
    (hD' : D' = kohnertMove D (strand r) (strandSucc r) c₀) :
    rPairing r D' = (c₀ :: unmatchedClose r D, op_init) := by
  subst hD'
  have hst := rPairing_state_at_last_open hlast
  have hc_lt : c₀ < rBound D := hst.1
  have hc_op : IsOpenCol D r c₀ := hst.2.2.2.1
  rw [← rPairingFold_range_eq_of_ge r (rBound_kohnertMove_le hc_op.1), range_split hc_lt,
    rPairingFold_append, rPairingFold_cons,
    rPairingFold_congr_kohnertMove (cs := List.range c₀) r (by simp)]
  set pre := rPairingFold D r (List.range c₀) ([], [])
  have hcl_c : IsCloseCol (kohnertMove D (strand r) (strandSucc r) c₀) r c₀ := by
    simp only [isCloseCol_def, mem_kohnertMove_iff, true_or, and_true]
    rintro (heq | ⟨hneq, _⟩)
    · exact strand_ne_strandSucc r (Prod.mk.inj heq).1
    · exact hneq rfl
  have hstep_c : rPairingStep (kohnertMove D (strand r) (strandSucc r) c₀) r pre c₀ =
      (c₀ :: unmatchedClose r D, []) := by
    simp [rPairingStep_def, isOpenCol_def, hcl_c.1, hcl_c, hst.2.1, hst.2.2.1]
  rw [hstep_c]
  set suf := (List.range (rBound D - c₀ - 1)).map (· + (c₀ + 1))
  rw [rPairingFold_congr_kohnertMove (cs := suf) r
    (fun h ↦ by rcases List.mem_map.mp h with ⟨_, _, heq⟩; omega)]
  have hshift := rPairingFold_append_bot D r suf (unmatchedClose r D) (c₀ :: unmatchedClose r D)
    [] [] (by rw [hst.2.2.2.2])
  have h2 : (rPairingFold D r suf (unmatchedClose r D, [])).2 = op_init :=
    congrArg Prod.snd hst.2.2.2.2
  simpa only [List.append_nil, h2] using hshift

/-- `kohnertLower r` is a left inverse to `kohnertRaise r`. -/
theorem kohnertLower_kohnertRaise {r : Fin (n - 1)} {D D' : Diagram n}
    (h : kohnertRaise r D = some D') : kohnertLower r D' = some D := by
  rw [kohnertRaise_def] at h; cases hcl : unmatchedClose r D with
  | nil => simp [hcl] at h
  | cons d cl_tail =>
    simp only [hcl, Option.some.injEq] at h
    have hd_cl : IsCloseCol D r d := mem_unmatchedClose_isCloseCol (hcl ▸ List.mem_cons_self ..)
    have hopen : unmatchedOpen r D' = unmatchedOpen r D ++ [d] :=
      congrArg Prod.snd (rPairing_kohnertRaise hcl h.symm)
    rw [kohnertLower_def, hopen, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d [])]
    simp only [List.getLast?_singleton, Option.some.injEq, ← h]
    exact kohnertMove_kohnertMove_self (strand_ne_strandSucc r).symm hd_cl.2 hd_cl.1

/-- `kohnertRaise r` is a left inverse to `kohnertLower r`. -/
theorem kohnertRaise_kohnertLower {r : Fin (n - 1)} {D D' : Diagram n}
    (h : kohnertLower r D = some D') : kohnertRaise r D' = some D := by
  rw [kohnertLower_def] at h; cases hlast : (unmatchedOpen r D).getLast? with
  | none => simp [hlast] at h
  | some c₀ =>
    simp only [hlast, Option.some.injEq] at h
    obtain ⟨op_init, c₁, hop⟩ :=
      exists_append_singleton_of_ne_nil (l := unmatchedOpen r D) fun heq ↦ by simp [heq] at hlast
    have hc_eq : c₁ = c₀ := Option.some.inj (by simpa [hop] using hlast); subst hc_eq
    have hc_op : IsOpenCol D r c₁ :=
      mem_unmatchedOpen_isOpenCol (hop ▸ List.mem_append_right _ (List.mem_singleton_self _))
    have hcl : unmatchedClose r D' = c₁ :: unmatchedClose r D :=
      congrArg Prod.fst (rPairing_kohnertLower hop h.symm)
    rw [kohnertRaise_def, hcl]; simp only [Option.some.injEq, ← h]
    exact kohnertMove_kohnertMove_self (strand_ne_strandSucc r) hc_op.1 hc_op.2

/-- Iterate `kohnertRaise r` `k` times (stopping early if `none` is reached). -/
def kohnertRaiseIter (r : Fin (n - 1)) : ℕ → Diagram n → Diagram n
  | 0, D => D
  | k + 1, D => match kohnertRaise r D with | some D' => kohnertRaiseIter r k D' | none => D

/-- Iterate `kohnertLower r` `k` times (stopping early if `none` is reached). -/
def kohnertLowerIter (r : Fin (n - 1)) : ℕ → Diagram n → Diagram n
  | 0, D => D
  | k + 1, D => match kohnertLower r D with | some D' => kohnertLowerIter r k D' | none => D

/-- The highest-weight diagram at the head of the `r`-string of `D`. -/
def rStringHead (r : Fin (n - 1)) (D : Diagram n) : Diagram n :=
  kohnertRaiseIter r (unmatchedClose r D).length D

/-- Defining equation for `rStringHead`. -/
theorem rStringHead_def (r : Fin (n - 1)) (D : Diagram n) :
    rStringHead r D = kohnertRaiseIter r (unmatchedClose r D).length D := rfl

/-- Zero iterations of `kohnertRaise` act as the identity. -/
@[simp] theorem kohnertRaiseIter_zero (r : Fin (n - 1)) (D : Diagram n) :
    kohnertRaiseIter r 0 D = D := rfl

/-- One step of `kohnertRaiseIter`. -/
@[simp] theorem kohnertRaiseIter_succ (r : Fin (n - 1)) (k : ℕ) (D : Diagram n) :
    kohnertRaiseIter r (k + 1) D =
      match kohnertRaise r D with | some D' => kohnertRaiseIter r k D' | none => D := rfl

/-- Zero iterations of `kohnertLower` act as the identity. -/
@[simp] theorem kohnertLowerIter_zero (r : Fin (n - 1)) (D : Diagram n) :
    kohnertLowerIter r 0 D = D := rfl

/-- One step of `kohnertLowerIter`. -/
@[simp] theorem kohnertLowerIter_succ (r : Fin (n - 1)) (k : ℕ) (D : Diagram n) :
    kohnertLowerIter r (k + 1) D =
      match kohnertLower r D with | some D' => kohnertLowerIter r k D' | none => D := rfl

private lemma kohnertRaise_eq_some_of_cons {r : Fin (n - 1)} {D : Diagram n} {d : ℕ}
    {cl : List ℕ} (h : unmatchedClose r D = d :: cl) :
    kohnertRaise r D = some (kohnertMove D (strandSucc r) (strand r) d) := by
  rw [kohnertRaise_def, h]

private lemma kohnertLower_eq_some_of_concat {r : Fin (n - 1)} {D : Diagram n} {c₀ : ℕ}
    {op : List ℕ} (h : unmatchedOpen r D = op ++ [c₀]) :
    kohnertLower r D = some (kohnertMove D (strand r) (strandSucc r) c₀) := by
  rw [kohnertLower_def, h]; simp

private lemma kohnertLowerIter_succ_right (r : Fin (n - 1)) (m : ℕ) (E : Diagram n) :
    kohnertLowerIter r (m + 1) E =
      (kohnertLower r (kohnertLowerIter r m E)).getD (kohnertLowerIter r m E) := by
  induction m generalizing E with
  | zero => simp only [kohnertLowerIter_zero, kohnertLowerIter_succ]; cases kohnertLower r E <;> rfl
  | succ m ih =>
    simp only [kohnertLowerIter_succ]; cases hE : kohnertLower r E with
    | none => simp [hE]
    | some E₁ => exact ih E₁

private lemma kohnertRaiseIter_succ_right (r : Fin (n - 1)) (m : ℕ) (E : Diagram n) :
    kohnertRaiseIter r (m + 1) E =
      (kohnertRaise r (kohnertRaiseIter r m E)).getD (kohnertRaiseIter r m E) := by
  induction m generalizing E with
  | zero => simp only [kohnertRaiseIter_zero, kohnertRaiseIter_succ]; cases kohnertRaise r E <;> rfl
  | succ m ih =>
    simp only [kohnertRaiseIter_succ]; cases hE : kohnertRaise r E with
    | none => simp [hE]
    | some E₁ => exact ih E₁

/-- Unmatched close/open lengths after `k` applications of `kohnertRaise`. -/
theorem lengths_kohnertRaiseIter (r : Fin (n - 1)) :
    ∀ (k : ℕ) (D : Diagram n), k ≤ (unmatchedClose r D).length →
      (unmatchedClose r (kohnertRaiseIter r k D)).length = (unmatchedClose r D).length - k ∧
      (unmatchedOpen r (kohnertRaiseIter r k D)).length = (unmatchedOpen r D).length + k := by
  intro k; induction k with
  | zero => intro D _; simp
  | succ k ih =>
    intro D hk; cases hcl : unmatchedClose r D with
    | nil => simp [hcl] at hk
    | cons d cl_tail =>
      have hraise := kohnertRaise_eq_some_of_cons hcl
      have hpair := rPairing_kohnertRaise hcl rfl
      set D' := kohnertMove D (strandSucc r) (strand r) d
      have hcl' : unmatchedClose r D' = cl_tail := congrArg Prod.fst hpair
      have hop' : unmatchedOpen r D' = unmatchedOpen r D ++ [d] := congrArg Prod.snd hpair
      rw [kohnertRaiseIter_succ, hraise]; dsimp only
      rcases ih D' (by rw [hcl']; rw [hcl, List.length_cons] at hk; omega) with ⟨h1, h2⟩
      rw [hcl'] at h1; rw [hop', List.length_append, List.length_singleton] at h2
      rw [List.length_cons]; omega

/-- Unmatched close/open lengths after `k` applications of `kohnertLower`. -/
theorem lengths_kohnertLowerIter (r : Fin (n - 1)) :
    ∀ (k : ℕ) (D : Diagram n), k ≤ (unmatchedOpen r D).length →
      (unmatchedClose r (kohnertLowerIter r k D)).length = (unmatchedClose r D).length + k ∧
      (unmatchedOpen r (kohnertLowerIter r k D)).length = (unmatchedOpen r D).length - k := by
  intro k; induction k with
  | zero => intro D _; simp
  | succ k ih =>
    intro D hk
    obtain ⟨op_init, c₀, hop⟩ :=
      exists_append_singleton_of_ne_nil (l := unmatchedOpen r D) (fun h ↦ by simp [h] at hk)
    have hlow := kohnertLower_eq_some_of_concat hop
    have hpair := rPairing_kohnertLower hop rfl
    set D' := kohnertMove D (strand r) (strandSucc r) c₀
    have hcl' : unmatchedClose r D' = c₀ :: unmatchedClose r D := congrArg Prod.fst hpair
    have hop' : unmatchedOpen r D' = op_init := congrArg Prod.snd hpair
    rw [kohnertLowerIter_succ, hlow]; dsimp only
    rcases ih D' (by rw [hop']; rw [hop, List.length_append, List.length_singleton] at hk; omega)
      with ⟨h1, h2⟩
    rw [hcl', List.length_cons] at h1; rw [hop'] at h2
    rw [hop, List.length_append, List.length_singleton]; omega

/-- `kohnertLowerIter` cancels `kohnertRaiseIter` when `k ≤ (unmatchedClose r D).length`. -/
theorem kohnertLowerIter_kohnertRaiseIter (r : Fin (n - 1)) :
    ∀ (k : ℕ) (D : Diagram n), k ≤ (unmatchedClose r D).length →
      kohnertLowerIter r k (kohnertRaiseIter r k D) = D := by
  intro k; induction k with
  | zero => intro D _; rfl
  | succ k ih =>
    intro D hk; cases hcl : unmatchedClose r D with
    | nil => simp [hcl] at hk
    | cons d cl_tail =>
      have hraise := kohnertRaise_eq_some_of_cons hcl
      set D' := kohnertMove D (strandSucc r) (strand r) d
      have hcl' : unmatchedClose r D' = cl_tail := congrArg Prod.fst (rPairing_kohnertRaise hcl rfl)
      rw [kohnertRaiseIter_succ, hraise]; dsimp only
      rw [kohnertLowerIter_succ_right,
        ih D' (by rw [hcl']; rw [hcl, List.length_cons] at hk; omega),
        kohnertLower_kohnertRaise hraise]; rfl

/-- `kohnertRaiseIter` cancels `kohnertLowerIter` when `k ≤ (unmatchedOpen r D).length`. -/
theorem kohnertRaiseIter_kohnertLowerIter (r : Fin (n - 1)) :
    ∀ (k : ℕ) (D : Diagram n), k ≤ (unmatchedOpen r D).length →
      kohnertRaiseIter r k (kohnertLowerIter r k D) = D := by
  intro k; induction k with
  | zero => intro D _; rfl
  | succ k ih =>
    intro D hk
    obtain ⟨op_init, c₀, hop⟩ :=
      exists_append_singleton_of_ne_nil (l := unmatchedOpen r D) (fun h ↦ by simp [h] at hk)
    have hlow := kohnertLower_eq_some_of_concat hop
    set D' := kohnertMove D (strand r) (strandSucc r) c₀
    have hop' : unmatchedOpen r D' = op_init := congrArg Prod.snd (rPairing_kohnertLower hop rfl)
    rw [kohnertLowerIter_succ, hlow]; dsimp only
    rw [kohnertRaiseIter_succ_right,
      ih D' (by rw [hop']; rw [hop, List.length_append, List.length_singleton] at hk; omega),
      kohnertRaise_kohnertLower hlow]; rfl

/-- The string head `rStringHead r D` has no unmatched closing columns. -/
theorem unmatchedClose_rStringHead (r : Fin (n - 1)) (D : Diagram n) :
    unmatchedClose r (rStringHead r D) = [] := by
  have h := (lengths_kohnertRaiseIter r (unmatchedClose r D).length D le_rfl).1
  rw [Nat.sub_self, List.length_eq_zero_iff] at h; exact h

/-- `kohnertLowerIter` from `rStringHead r D` recovers `D`. -/
theorem kohnertLowerIter_rStringHead (r : Fin (n - 1)) (D : Diagram n) :
    kohnertLowerIter r (unmatchedClose r D).length (rStringHead r D) = D :=
  kohnertLowerIter_kohnertRaiseIter r (unmatchedClose r D).length D le_rfl

/-- Every diagram obtained by `k` lowering steps from a head `D₀` has string head `D₀`. -/
theorem rStringHead_kohnertLowerIter {r : Fin (n - 1)} {D₀ : Diagram n}
    (h0 : unmatchedClose r D₀ = []) {k : ℕ} (hk : k ≤ (unmatchedOpen r D₀).length) :
    rStringHead r (kohnertLowerIter r k D₀) = D₀ := by
  rw [rStringHead_def]; have hlen := (lengths_kohnertLowerIter r k D₀ hk).1
  rw [h0, List.length_nil, Nat.zero_add] at hlen; rw [hlen]
  exact kohnertRaiseIter_kohnertLowerIter r k D₀ hk

/-- Row-weight update formula for `kohnertLowerIter` starting from a diagram `D`. -/
theorem diagramRowWeight_kohnertLowerIter (r : Fin (n - 1)) :
    ∀ (k : ℕ) (D : Diagram n), k ≤ (unmatchedOpen r D).length →
      diagramRowWeight (kohnertLowerIter r k D) =
        Function.update
          (Function.update (diagramRowWeight D) (strand r) (diagramRowWeight D (strand r) - k))
          (strandSucc r) (diagramRowWeight D (strandSucc r) + k) := by
  intro k; induction k with
  | zero =>
    intro D _; ext s
    simp only [kohnertLowerIter_zero, Nat.sub_zero, Nat.add_zero, Function.update_apply]
    split_ifs <;> subst_vars <;> rfl
  | succ k ih =>
    intro D hk
    obtain ⟨op_init, c₀, hop⟩ :=
      exists_append_singleton_of_ne_nil (l := unmatchedOpen r D) (fun h ↦ by simp [h] at hk)
    have hc_op : IsOpenCol D r c₀ :=
      mem_unmatchedOpen_isOpenCol (hop ▸ List.mem_append_right _ (List.mem_singleton_self _))
    have hlow := kohnertLower_eq_some_of_concat hop
    set D' := kohnertMove D (strand r) (strandSucc r) c₀
    have hop' : unmatchedOpen r D' = op_init := congrArg Prod.snd (rPairing_kohnertLower hop rfl)
    rw [kohnertLowerIter_succ, hlow]; dsimp only
    rw [ih D' (by rw [hop']; rw [hop, List.length_append, List.length_singleton] at hk; omega),
      diagramRowWeight_kohnertMove (strand_ne_strandSucc r).symm hc_op.1 hc_op.2]
    ext s; simp only [Function.update_apply]
    by_cases h2 : s = strandSucc r
    · subst h2; simp; omega
    · by_cases h1 : s = strand r
      · subst h1; simp [h2]; omega
      · simp [h1, h2]

end CrystalPairing

end KeyPolynomial
