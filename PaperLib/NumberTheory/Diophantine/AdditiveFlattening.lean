module

public import PaperLib.NumberTheory.Diophantine.QFArith

/-!
# Primitive-Recursive Additive Flattening of Quantifier-Free Arithmetic

This module defines **additive flattening** for quantifier-free arithmetic formulas
(`QFArithFormula`), eliminating all multiplication nodes (`QFArithTerm.mul`) by introducing
three contiguous blocks of auxiliary variables (`s_i`, `t_i`, `z_i` for `i < Q.mulCount`) and
conjoining additive linking equations:

- `QFArithFormula.flattenCombine k m x s t z`: combines an assignment `x` on `[0, k)` with the
  three auxiliary multiplication witness blocks `s` on `[k, k + m)`, `t` on `[k + m, k + 2 * m)`,
  and `z` on `[k + 2 * m, k + 3 * m)`.
- `QFArithFormula.flatten Q k`: produces an additive (`IsAdditive`) formula with variables bounded
  by `k + 3 * Q.mulCount` whose satisfaction under `flattenCombine k Q.mulCount x s t z` (with
  `z i = s i * t i` for all `i < Q.mulCount`) is equivalent to `Q.Eval x`.

## Main declarations

- `QFArithFormula.flattenCombine`, `QFArithFormula.flattenCombine_def`,
  `QFArithFormula.flattenCombine_var`, `QFArithFormula.flattenCombine_s`,
  `QFArithFormula.flattenCombine_t`, `QFArithFormula.flattenCombine_z`.
- `QFArithFormula.flatten`, `QFArithFormula.isAdditive_flatten`,
  `QFArithFormula.boundedVars_flatten`, `QFArithFormula.isSatisfiable_iff_flatten`,
  `QFArithFormula.isUnsatisfiable_iff_flatten`, `QFArithFormula.primrec₂_flatten`,
  `QFArithFormula.primrec_flatten`.
-/

public section

namespace QFArithFormula

/-- Combine an original variable assignment `x` on `[0, k)` with auxiliary multiplication witness
blocks `s` on `[k, k + m)`, `t` on `[k + m, k + 2 * m)`, and `z` on `[k + 2 * m, k + 3 * m)`. -/
@[expose] def flattenCombine (k m : ℕ) (x s t z : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < k then x j
  else if j - k < m then s (j - k)
  else if j - (k + m) < m then t (j - (k + m))
  else if j - (k + 2 * m) < m then z (j - (k + 2 * m))
  else 0

/-- Definitional unfolding of `QFArithFormula.flattenCombine`. -/
theorem flattenCombine_def (k m : ℕ) (x s t z : ℕ → ℕ) (j : ℕ) :
    flattenCombine k m x s t z j =
      if j < k then x j
      else if j - k < m then s (j - k)
      else if j - (k + m) < m then t (j - (k + m))
      else if j - (k + 2 * m) < m then z (j - (k + 2 * m))
      else 0 := rfl

/-- On an original variable index `i < k`, `flattenCombine` returns `x i`. -/
@[simp, grind =]
theorem flattenCombine_var {k m : ℕ} (x s t z : ℕ → ℕ) {i : ℕ} (hi : i < k) :
    flattenCombine k m x s t z i = x i := by
  simp [flattenCombine, hi]

/-- On a left-factor slot `k + i` (`i < m`), `flattenCombine` returns `s i`. -/
@[simp, grind =]
theorem flattenCombine_s {k m : ℕ} (x s t z : ℕ → ℕ) {i : ℕ} (hi : i < m) :
    flattenCombine k m x s t z (k + i) = s i := by
  simp only [flattenCombine]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

/-- On a right-factor slot `k + m + i` (`i < m`), `flattenCombine` returns `t i`. -/
@[simp, grind =]
theorem flattenCombine_t {k m : ℕ} (x s t z : ℕ → ℕ) {i : ℕ} (hi : i < m) :
    flattenCombine k m x s t z (k + m + i) = t i := by
  simp only [flattenCombine]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

/-- On a product slot `k + 2 * m + i` (`i < m`), `flattenCombine` returns `z i`. -/
@[simp, grind =]
theorem flattenCombine_z {k m : ℕ} (x s t z : ℕ → ℕ) {i : ℕ} (hi : i < m) :
    flattenCombine k m x s t z (k + 2 * m + i) = z i := by
  simp only [flattenCombine]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  simp

private def shiftSlotsTerm (k d : ℕ) : QFArithTerm → QFArithTerm
  | .var i => if i < k then .var i else .var (i + d)
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (shiftSlotsTerm k d t₁) (shiftSlotsTerm k d t₂)
  | .mul t₁ t₂ => .mul (shiftSlotsTerm k d t₁) (shiftSlotsTerm k d t₂)

private def shiftSlotsForm (k d : ℕ) : QFArithFormula → QFArithFormula
  | .eq t₁ t₂ => .eq (shiftSlotsTerm k d t₁) (shiftSlotsTerm k d t₂)
  | .le t₁ t₂ => .le (shiftSlotsTerm k d t₁) (shiftSlotsTerm k d t₂)
  | .not φ => .not (shiftSlotsForm k d φ)
  | .and φ₁ φ₂ => .and (shiftSlotsForm k d φ₁) (shiftSlotsForm k d φ₂)
  | .or φ₁ φ₂ => .or (shiftSlotsForm k d φ₁) (shiftSlotsForm k d φ₂)

private def flattenTermAux (k m : ℕ) : QFArithTerm → QFArithTerm × QFArithFormula
  | .var i => (.var i, .eq .zero .zero)
  | .zero => (.zero, .eq .zero .zero)
  | .one => (.one, .eq .zero .zero)
  | .add t₁ t₂ =>
    let p₁ := flattenTermAux k m t₁
    let p₂ := flattenTermAux k m t₂
    (.add p₁.1 (shiftSlotsTerm k t₁.mulCount p₂.1),
      .and p₁.2 (shiftSlotsForm k t₁.mulCount p₂.2))
  | .mul t₁ t₂ =>
    let p₁ := flattenTermAux k m t₁
    let p₂ := flattenTermAux k m t₂
    let a₂ := shiftSlotsTerm k t₁.mulCount p₂.1
    let c₂ := shiftSlotsForm k t₁.mulCount p₂.2
    let j := t₁.mulCount + t₂.mulCount
    (.var (k + 2 * m + j),
      .and (.and p₁.2 c₂) (.and (.eq (.var (k + j)) p₁.1) (.eq (.var (k + m + j)) a₂)))

private def flattenFormulaAux (k m : ℕ) : QFArithFormula → QFArithFormula × QFArithFormula
  | .eq t₁ t₂ =>
    let p₁ := flattenTermAux k m t₁
    let p₂ := flattenTermAux k m t₂
    (.eq p₁.1 (shiftSlotsTerm k t₁.mulCount p₂.1),
      .and p₁.2 (shiftSlotsForm k t₁.mulCount p₂.2))
  | .le t₁ t₂ =>
    let p₁ := flattenTermAux k m t₁
    let p₂ := flattenTermAux k m t₂
    (.le p₁.1 (shiftSlotsTerm k t₁.mulCount p₂.1),
      .and p₁.2 (shiftSlotsForm k t₁.mulCount p₂.2))
  | .not φ =>
    let p := flattenFormulaAux k m φ
    (.not p.1, p.2)
  | .and φ₁ φ₂ =>
    let p₁ := flattenFormulaAux k m φ₁
    let p₂ := flattenFormulaAux k m φ₂
    (.and p₁.1 (shiftSlotsForm k φ₁.mulCount p₂.1),
      .and p₁.2 (shiftSlotsForm k φ₁.mulCount p₂.2))
  | .or φ₁ φ₂ =>
    let p₁ := flattenFormulaAux k m φ₁
    let p₂ := flattenFormulaAux k m φ₂
    (.or p₁.1 (shiftSlotsForm k φ₁.mulCount p₂.1),
      .and p₁.2 (shiftSlotsForm k φ₁.mulCount p₂.2))

/-- Additive flattening of a quantifier-free arithmetic formula `Q` relative to variable bound `k`:
replaces all `Q.mulCount` multiplication subterms by auxiliary variables in
`[k, k + 3 * Q.mulCount)` and conjoins the additive linking equations. -/
def flatten (Q : QFArithFormula) (k : ℕ) : QFArithFormula :=
  let p := flattenFormulaAux k Q.mulCount Q
  .and p.2 p.1

private def TermSlots (k m r : ℕ) : QFArithTerm → Prop
  | .var j => j < k ∨ (k ≤ j ∧ j < k + r) ∨
      (k + m ≤ j ∧ j < k + m + r) ∨ (k + 2 * m ≤ j ∧ j < k + 2 * m + r)
  | .zero => True
  | .one => True
  | .add t₁ t₂ => TermSlots k m r t₁ ∧ TermSlots k m r t₂
  | .mul t₁ t₂ => TermSlots k m r t₁ ∧ TermSlots k m r t₂

private def FormSlots (k m r : ℕ) : QFArithFormula → Prop
  | .eq t₁ t₂ => TermSlots k m r t₁ ∧ TermSlots k m r t₂
  | .le t₁ t₂ => TermSlots k m r t₁ ∧ TermSlots k m r t₂
  | .not φ => FormSlots k m r φ
  | .and φ₁ φ₂ => FormSlots k m r φ₁ ∧ FormSlots k m r φ₂
  | .or φ₁ φ₂ => FormSlots k m r φ₁ ∧ FormSlots k m r φ₂

private lemma termSlots_mono {k m r r' : ℕ} {a : QFArithTerm}
    (h : TermSlots k m r a) (hr : r ≤ r') : TermSlots k m r' a := by
  induction a with
  | var j =>
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩))
  | zero | one => trivial
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private lemma formSlots_mono {k m r r' : ℕ} {φ : QFArithFormula}
    (h : FormSlots k m r φ) (hr : r ≤ r') : FormSlots k m r' φ := by
  induction φ with
  | eq _ _ | le _ _ => exact ⟨termSlots_mono h.1 hr, termSlots_mono h.2 hr⟩
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private lemma termSlots_shiftSlotsTerm {k m d r : ℕ} {a : QFArithTerm}
    (h : TermSlots k m r a) : TermSlots k m (d + r) (shiftSlotsTerm k d a) := by
  induction a with
  | var j =>
    dsimp only [shiftSlotsTerm]
    split_ifs with hjk
    · exact Or.inl hjk
    · rcases h with hj | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  | zero | one => trivial
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private lemma formSlots_shiftSlotsForm {k m d r : ℕ} {φ : QFArithFormula}
    (h : FormSlots k m r φ) : FormSlots k m (d + r) (shiftSlotsForm k d φ) := by
  induction φ with
  | eq _ _ | le _ _ => exact ⟨termSlots_shiftSlotsTerm h.1, termSlots_shiftSlotsTerm h.2⟩
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private lemma boundedVars_of_termSlots {k m r : ℕ} {a : QFArithTerm}
    (h : TermSlots k m r a) (hr : r ≤ m) : a.BoundedVars (k + 3 * m) := by
  induction a with
  | var j => rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp <;> omega
  | zero | one => trivial
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private lemma boundedVars_of_formSlots {k m r : ℕ} {φ : QFArithFormula}
    (h : FormSlots k m r φ) (hr : r ≤ m) : φ.BoundedVars (k + 3 * m) := by
  induction φ with
  | eq _ _ | le _ _ => exact ⟨boundedVars_of_termSlots h.1 hr, boundedVars_of_termSlots h.2 hr⟩
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private lemma isAdditive_shiftSlotsTerm (k d : ℕ) {a : QFArithTerm} (h : a.IsAdditive) :
    (shiftSlotsTerm k d a).IsAdditive := by
  induction a with
  | var j => dsimp only [shiftSlotsTerm]; split_ifs <;> trivial
  | zero | one => trivial
  | add _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul _ _ => exact h.elim

private lemma isAdditive_shiftSlotsForm (k d : ℕ) {φ : QFArithFormula} (h : φ.IsAdditive) :
    (shiftSlotsForm k d φ).IsAdditive := by
  induction φ with
  | eq _ _ | le _ _ => exact ⟨isAdditive_shiftSlotsTerm k d h.1, isAdditive_shiftSlotsTerm k d h.2⟩
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private lemma flattenTermAux_isAdditive (k m : ℕ) (t : QFArithTerm) :
    (flattenTermAux k m t).1.IsAdditive ∧ (flattenTermAux k m t).2.IsAdditive := by
  induction t with
  | var _ | zero | one => exact ⟨trivial, ⟨trivial, trivial⟩⟩
  | add t₁ _ ih₁ ih₂ =>
    exact ⟨⟨ih₁.1, isAdditive_shiftSlotsTerm k t₁.mulCount ih₂.1⟩,
      ⟨ih₁.2, isAdditive_shiftSlotsForm k t₁.mulCount ih₂.2⟩⟩
  | mul t₁ _ ih₁ ih₂ =>
    exact ⟨trivial, ⟨⟨ih₁.2, isAdditive_shiftSlotsForm k t₁.mulCount ih₂.2⟩,
      ⟨⟨trivial, ih₁.1⟩, ⟨trivial, isAdditive_shiftSlotsTerm k t₁.mulCount ih₂.1⟩⟩⟩⟩

private lemma flattenFormulaAux_isAdditive (k m : ℕ) (Q : QFArithFormula) :
    (flattenFormulaAux k m Q).1.IsAdditive ∧ (flattenFormulaAux k m Q).2.IsAdditive := by
  induction Q with
  | eq t₁ t₂ | le t₁ t₂ =>
    have h₁ := flattenTermAux_isAdditive k m t₁
    have h₂ := flattenTermAux_isAdditive k m t₂
    exact ⟨⟨h₁.1, isAdditive_shiftSlotsTerm k t₁.mulCount h₂.1⟩,
      ⟨h₁.2, isAdditive_shiftSlotsForm k t₁.mulCount h₂.2⟩⟩
  | not _ ih => exact ⟨ih.1, ih.2⟩
  | and φ₁ _ ih₁ ih₂ | or φ₁ _ ih₁ ih₂ =>
    exact ⟨⟨ih₁.1, isAdditive_shiftSlotsForm k φ₁.mulCount ih₂.1⟩,
      ⟨ih₁.2, isAdditive_shiftSlotsForm k φ₁.mulCount ih₂.2⟩⟩

/-- Every flattened formula `Q.flatten k` is additive (contains no `mul`). -/
theorem isAdditive_flatten (k : ℕ) (Q : QFArithFormula) : (Q.flatten k).IsAdditive :=
  ⟨(flattenFormulaAux_isAdditive k Q.mulCount Q).2,
    (flattenFormulaAux_isAdditive k Q.mulCount Q).1⟩

private lemma flattenTermAux_slots {k m : ℕ} {t : QFArithTerm} (hb : t.BoundedVars k) :
    TermSlots k m t.mulCount (flattenTermAux k m t).1 ∧
      FormSlots k m t.mulCount (flattenTermAux k m t).2 := by
  induction t with
  | var i => exact ⟨Or.inl hb, ⟨trivial, trivial⟩⟩
  | zero | one => exact ⟨trivial, ⟨trivial, trivial⟩⟩
  | add t₁ t₂ ih₁ ih₂ =>
    have h₁ := ih₁ hb.1; have h₂ := ih₂ hb.2
    exact ⟨⟨termSlots_mono h₁.1 (Nat.le_add_right _ _), termSlots_shiftSlotsTerm h₂.1⟩,
      ⟨formSlots_mono h₁.2 (Nat.le_add_right _ _), formSlots_shiftSlotsForm h₂.2⟩⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    have h₁ := ih₁ hb.1; have h₂ := ih₂ hb.2
    have hle1 : t₁.mulCount ≤ t₁.mulCount + t₂.mulCount + 1 := by omega
    have hle2 : t₁.mulCount + t₂.mulCount ≤ t₁.mulCount + t₂.mulCount + 1 := by omega
    simp only [flattenTermAux, QFArithTerm.mulCount_mul, TermSlots, FormSlots]
    exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)),
      ⟨⟨formSlots_mono h₁.2 hle1, formSlots_mono (formSlots_shiftSlotsForm h₂.2) hle2⟩,
        ⟨⟨Or.inr (Or.inl ⟨by omega, by omega⟩), termSlots_mono h₁.1 hle1⟩,
         ⟨Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)),
          termSlots_mono (termSlots_shiftSlotsTerm h₂.1) hle2⟩⟩⟩⟩

private lemma flattenFormulaAux_slots {k m : ℕ} {Q : QFArithFormula} (hb : Q.BoundedVars k) :
    FormSlots k m Q.mulCount (flattenFormulaAux k m Q).1 ∧
      FormSlots k m Q.mulCount (flattenFormulaAux k m Q).2 := by
  induction Q with
  | eq t₁ t₂ | le t₁ t₂ =>
    have h₁ := flattenTermAux_slots (m := m) hb.1
    have h₂ := flattenTermAux_slots (m := m) hb.2
    exact ⟨⟨termSlots_mono h₁.1 (Nat.le_add_right _ _), termSlots_shiftSlotsTerm h₂.1⟩,
      ⟨formSlots_mono h₁.2 (Nat.le_add_right _ _), formSlots_shiftSlotsForm h₂.2⟩⟩
  | not _ ih => exact ih hb
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    have h₁ := ih₁ hb.1; have h₂ := ih₂ hb.2
    exact ⟨⟨formSlots_mono h₁.1 (Nat.le_add_right _ _), formSlots_shiftSlotsForm h₂.1⟩,
      ⟨formSlots_mono h₁.2 (Nat.le_add_right _ _), formSlots_shiftSlotsForm h₂.2⟩⟩

/-- Variable bound preservation under additive flattening: if `Q.BoundedVars k`, then
`(Q.flatten k).BoundedVars (k + 3 * Q.mulCount)`. -/
theorem boundedVars_flatten {k : ℕ} {Q : QFArithFormula} (h : Q.BoundedVars k) :
    (Q.flatten k).BoundedVars (k + 3 * Q.mulCount) :=
  have hs := flattenFormulaAux_slots (m := Q.mulCount) h
  ⟨boundedVars_of_formSlots hs.2 le_rfl, boundedVars_of_formSlots hs.1 le_rfl⟩

private lemma eval_shiftSlotsTerm {k m d r : ℕ} (x s t z : ℕ → ℕ)
    {a : QFArithTerm} (ha : TermSlots k m r a) (hdr : d + r ≤ m) :
    (shiftSlotsTerm k d a).eval (flattenCombine k m x s t z) =
      a.eval (flattenCombine k m x
        (fun i ↦ s (i + d)) (fun i ↦ t (i + d)) (fun i ↦ z (i + d))) := by
  induction a with
  | var j =>
    dsimp only [shiftSlotsTerm]
    split_ifs with hjk
    · simp [hjk]
    · rcases ha with hj | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · have hje : j = k + (j - k) := by omega
        have hjd : j + d = k + (j - k + d) := by omega
        simp only [QFArithTerm.eval_var]
        rw [hjd, flattenCombine_s x s t z (by omega)]
        conv_rhs => rw [hje]
        rw [flattenCombine_s _ _ _ _ (by omega)]
      · have hje : j = k + m + (j - (k + m)) := by omega
        have hjd : j + d = k + m + (j - (k + m) + d) := by omega
        simp only [QFArithTerm.eval_var]
        rw [hjd, flattenCombine_t x s t z (by omega)]
        conv_rhs => rw [hje]
        rw [flattenCombine_t _ _ _ _ (by omega)]
      · have hje : j = k + 2 * m + (j - (k + 2 * m)) := by omega
        have hjd : j + d = k + 2 * m + (j - (k + 2 * m) + d) := by omega
        simp only [QFArithTerm.eval_var]
        rw [hjd, flattenCombine_z x s t z (by omega)]
        conv_rhs => rw [hje]
        rw [flattenCombine_z _ _ _ _ (by omega)]
  | zero | one => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [shiftSlotsTerm, ih₁ ha.1, ih₂ ha.2]

private lemma eval_shiftSlotsForm {k m d r : ℕ} (x s t z : ℕ → ℕ)
    {φ : QFArithFormula} (hφ : FormSlots k m r φ) (hdr : d + r ≤ m) :
    (shiftSlotsForm k d φ).Eval (flattenCombine k m x s t z) ↔
      φ.Eval (flattenCombine k m x
        (fun i ↦ s (i + d)) (fun i ↦ t (i + d)) (fun i ↦ z (i + d))) := by
  induction φ with
  | eq _ _ | le _ _ =>
    simp [shiftSlotsForm, eval_shiftSlotsTerm x s t z hφ.1 hdr,
      eval_shiftSlotsTerm x s t z hφ.2 hdr]
  | not _ ih => exact not_congr (ih hφ)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hφ.1) (ih₂ hφ.2)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hφ.1) (ih₂ hφ.2)

private lemma eval_term_congr_slots {k m r : ℕ} (x s₁ t₁ z₁ s₂ t₂ z₂ : ℕ → ℕ)
    {a : QFArithTerm} (ha : TermSlots k m r a) (hrm : r ≤ m)
    (hs : ∀ i < r, s₁ i = s₂ i) (ht : ∀ i < r, t₁ i = t₂ i) (hz : ∀ i < r, z₁ i = z₂ i) :
    a.eval (flattenCombine k m x s₁ t₁ z₁) = a.eval (flattenCombine k m x s₂ t₂ z₂) := by
  induction a with
  | var j =>
    simp only [QFArithTerm.eval_var]
    rcases ha with hj | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hj]
    · have hje : j = k + (j - k) := by omega
      rw [hje, flattenCombine_s _ _ _ _ (by omega), flattenCombine_s _ _ _ _ (by omega),
        hs _ (by omega)]
    · have hje : j = k + m + (j - (k + m)) := by omega
      rw [hje, flattenCombine_t _ _ _ _ (by omega), flattenCombine_t _ _ _ _ (by omega),
        ht _ (by omega)]
    · have hje : j = k + 2 * m + (j - (k + 2 * m)) := by omega
      rw [hje, flattenCombine_z _ _ _ _ (by omega), flattenCombine_z _ _ _ _ (by omega),
        hz _ (by omega)]
  | zero | one => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [ih₁ ha.1, ih₂ ha.2]

private lemma eval_form_congr_slots {k m r : ℕ} (x s₁ t₁ z₁ s₂ t₂ z₂ : ℕ → ℕ)
    {φ : QFArithFormula} (hφ : FormSlots k m r φ) (hrm : r ≤ m)
    (hs : ∀ i < r, s₁ i = s₂ i) (ht : ∀ i < r, t₁ i = t₂ i) (hz : ∀ i < r, z₁ i = z₂ i) :
    φ.Eval (flattenCombine k m x s₁ t₁ z₁) ↔ φ.Eval (flattenCombine k m x s₂ t₂ z₂) := by
  induction φ with
  | eq _ _ | le _ _ =>
    simp [eval_term_congr_slots x s₁ t₁ z₁ s₂ t₂ z₂ hφ.1 hrm hs ht hz,
      eval_term_congr_slots x s₁ t₁ z₁ s₂ t₂ z₂ hφ.2 hrm hs ht hz]
  | not _ ih => exact not_congr (ih hφ)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hφ.1) (ih₂ hφ.2)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hφ.1) (ih₂ hφ.2)

private lemma splice_witness {k m r₁ r₂ : ℕ} {c₁ c₂ : QFArithFormula}
    (hs₁ : FormSlots k m r₁ c₁) (hs₂ : FormSlots k m r₂ c₂) (hdr : r₁ + r₂ ≤ m)
    {x : ℕ → ℕ}
    (hw₁ : ∃ s t' z : ℕ → ℕ, (∀ i < r₁, z i = s i * t' i) ∧ c₁.Eval (flattenCombine k m x s t' z))
    (hw₂ : ∃ s t' z : ℕ → ℕ, (∀ i < r₂, z i = s i * t' i) ∧ c₂.Eval (flattenCombine k m x s t' z)) :
    ∃ s t' z : ℕ → ℕ, (∀ i < r₁ + r₂, z i = s i * t' i) ∧
      (c₁.and (shiftSlotsForm k r₁ c₂)).Eval (flattenCombine k m x s t' z) := by
  obtain ⟨s₁, t₁', z₁, hz₁, hc₁⟩ := hw₁
  obtain ⟨s₂, t₂', z₂, hz₂, hc₂⟩ := hw₂
  let s : ℕ → ℕ := fun i ↦ if i < r₁ then s₁ i else s₂ (i - r₁)
  let t' : ℕ → ℕ := fun i ↦ if i < r₁ then t₁' i else t₂' (i - r₁)
  let z : ℕ → ℕ := fun i ↦ if i < r₁ then z₁ i else z₂ (i - r₁)
  refine ⟨s, t', z, fun i hi ↦ ?_, ?_, ?_⟩
  · simp only [s, t', z]
    split_ifs with hlt
    · exact hz₁ i hlt
    · exact hz₂ (i - r₁) (by omega)
  · exact (eval_form_congr_slots x s₁ t₁' z₁ s t' z hs₁ (by omega)
      (fun i hi ↦ by simp [s, hi]) (fun i hi ↦ by simp [t', hi])
      (fun i hi ↦ by simp [z, hi])).mp hc₁
  · rw [eval_shiftSlotsForm x s t' z hs₂ hdr]
    exact (eval_form_congr_slots x s₂ t₂' z₂ (fun i ↦ s (i + r₁)) (fun i ↦ t' (i + r₁))
      (fun i ↦ z (i + r₁)) hs₂ (by omega)
      (fun i _ ↦ by simp [s]) (fun i _ ↦ by simp [t']) (fun i _ ↦ by simp [z])).mp hc₂

private lemma flattenTermAux_sound {k m : ℕ} {t : QFArithTerm} (hb : t.BoundedVars k)
    (hm : t.mulCount ≤ m) (x s t' z : ℕ → ℕ)
    (hz : ∀ i < t.mulCount, z i = s i * t' i)
    (hc : (flattenTermAux k m t).2.Eval (flattenCombine k m x s t' z)) :
    (flattenTermAux k m t).1.eval (flattenCombine k m x s t' z) = t.eval x := by
  induction t generalizing s t' z with
  | var i => exact flattenCombine_var x s t' z hb
  | zero | one => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    have hs₂ := flattenTermAux_slots (m := m) hb.2
    have hshift_c : (flattenTermAux k m t₂).2.Eval
        (flattenCombine k m x (fun i ↦ s (i + t₁.mulCount)) (fun i ↦ t' (i + t₁.mulCount))
          (fun i ↦ z (i + t₁.mulCount))) :=
      (eval_shiftSlotsForm x s t' z hs₂.2 (by simp at hm; omega)).mp hc.2
    have h1 := ih₁ hb.1 (by simp at hm; omega) s t' z (fun i hi ↦ hz i (by simp; omega)) hc.1
    have h2 := ih₂ hb.2 (by simp at hm; omega) (fun i ↦ s (i + t₁.mulCount))
      (fun i ↦ t' (i + t₁.mulCount)) (fun i ↦ z (i + t₁.mulCount))
      (fun i hi ↦ hz (i + t₁.mulCount) (by simp; omega)) hshift_c
    simp only [flattenTermAux, QFArithTerm.eval_add]
    rw [h1, eval_shiftSlotsTerm x s t' z hs₂.1 (by simp at hm; omega), h2]
  | mul t₁ t₂ ih₁ ih₂ =>
    have hs₂ := flattenTermAux_slots (m := m) hb.2
    have hdr : t₁.mulCount + t₂.mulCount ≤ m := by simp at hm; omega
    have hjm : t₁.mulCount + t₂.mulCount < m := by simp at hm; omega
    have hshift_c : (flattenTermAux k m t₂).2.Eval
        (flattenCombine k m x (fun i ↦ s (i + t₁.mulCount)) (fun i ↦ t' (i + t₁.mulCount))
          (fun i ↦ z (i + t₁.mulCount))) :=
      (eval_shiftSlotsForm x s t' z hs₂.2 hdr).mp hc.1.2
    have h1 := ih₁ hb.1 (by omega) s t' z (fun i hi ↦ hz i (by simp; omega)) hc.1.1
    have h2 := ih₂ hb.2 (by omega) (fun i ↦ s (i + t₁.mulCount)) (fun i ↦ t' (i + t₁.mulCount))
      (fun i ↦ z (i + t₁.mulCount)) (fun i hi ↦ hz (i + t₁.mulCount) (by simp; omega)) hshift_c
    have h_sj : s (t₁.mulCount + t₂.mulCount) = t₁.eval x := by
      have h := hc.2.1
      simp only [eval_eq, QFArithTerm.eval_var, flattenCombine_s x s t' z hjm] at h
      exact h.trans h1
    have h_tj : t' (t₁.mulCount + t₂.mulCount) = t₂.eval x := by
      have h := hc.2.2
      simp only [eval_eq, QFArithTerm.eval_var, flattenCombine_t x s t' z hjm] at h
      rw [eval_shiftSlotsTerm x s t' z hs₂.1 hdr] at h
      exact h.trans h2
    simp only [flattenTermAux, QFArithTerm.eval_var, QFArithTerm.eval_mul,
      flattenCombine_z x s t' z hjm]
    rw [hz (t₁.mulCount + t₂.mulCount) (by simp), h_sj, h_tj]

private lemma flattenTermAux_witness {k m : ℕ} {t : QFArithTerm} (hb : t.BoundedVars k)
    (hm : t.mulCount ≤ m) (x : ℕ → ℕ) :
    ∃ s t' z : ℕ → ℕ, (∀ i < t.mulCount, z i = s i * t' i) ∧
      (flattenTermAux k m t).2.Eval (flattenCombine k m x s t' z) := by
  induction t with
  | var _ | zero | one =>
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ h ↦ by simp at h, rfl⟩
  | add t₁ t₂ ih₁ ih₂ =>
    exact splice_witness (flattenTermAux_slots (m := m) hb.1).2
      (flattenTermAux_slots (m := m) hb.2).2 hm
      (ih₁ hb.1 (by simp at hm; omega)) (ih₂ hb.2 (by simp at hm; omega))
  | mul t₁ t₂ ih₁ ih₂ =>
    have hm1 : t₁.mulCount ≤ m := by simp at hm; omega
    have hm2 : t₂.mulCount ≤ m := by simp at hm; omega
    have hdr : t₁.mulCount + t₂.mulCount ≤ m := by simp at hm; omega
    have hjm : t₁.mulCount + t₂.mulCount < m := by simp at hm; omega
    obtain ⟨s₁, t₁', z₁, hz₁, hc₁⟩ := ih₁ hb.1 hm1
    obtain ⟨s₂, t₂', z₂, hz₂, hc₂⟩ := ih₂ hb.2 hm2
    let j := t₁.mulCount + t₂.mulCount
    let s : ℕ → ℕ := fun i ↦
      if i < t₁.mulCount then s₁ i else if i < j then s₂ (i - t₁.mulCount) else t₁.eval x
    let t' : ℕ → ℕ := fun i ↦
      if i < t₁.mulCount then t₁' i else if i < j then t₂' (i - t₁.mulCount) else t₂.eval x
    let z : ℕ → ℕ := fun i ↦
      if i < t₁.mulCount then z₁ i
      else if i < j then z₂ (i - t₁.mulCount) else t₁.eval x * t₂.eval x
    have hs₁ := flattenTermAux_slots (m := m) hb.1
    have hs₂ := flattenTermAux_slots (m := m) hb.2
    have hmul : ∀ i < t₁.mulCount + t₂.mulCount + 1, z i = s i * t' i := by
      intro i hi; simp only [s, t', z]
      split_ifs with h1 h2
      · exact hz₁ i h1
      · exact hz₂ (i - t₁.mulCount) (by omega)
      · rfl
    have hc₁' : (flattenTermAux k m t₁).2.Eval (flattenCombine k m x s t' z) :=
      (eval_form_congr_slots x s₁ t₁' z₁ s t' z hs₁.2 hm1
        (fun i hi ↦ by simp [s, hi]) (fun i hi ↦ by simp [t', hi])
        (fun i hi ↦ by simp [z, hi])).mp hc₁
    have hc₂' : (shiftSlotsForm k t₁.mulCount (flattenTermAux k m t₂).2).Eval
        (flattenCombine k m x s t' z) := by
      rw [eval_shiftSlotsForm x s t' z hs₂.2 hdr]
      have hge (i : ℕ) : ¬ i + t₁.mulCount < t₁.mulCount := by omega
      have hlt {i : ℕ} (hi : i < t₂.mulCount) : i + t₁.mulCount < t₁.mulCount + t₂.mulCount := by
        omega
      exact (eval_form_congr_slots x s₂ t₂' z₂ (fun i ↦ s (i + t₁.mulCount))
        (fun i ↦ t' (i + t₁.mulCount)) (fun i ↦ z (i + t₁.mulCount)) hs₂.2 hm2
        (fun i hi ↦ by simp [s, j, hge i, hlt hi])
        (fun i hi ↦ by simp [t', j, hge i, hlt hi])
        (fun i hi ↦ by simp [z, j, hge i, hlt hi])).mp hc₂
    have hev₁ : (flattenTermAux k m t₁).1.eval (flattenCombine k m x s t' z) = t₁.eval x :=
      flattenTermAux_sound hb.1 hm1 x s t' z (fun i hi ↦ hmul i (by omega)) hc₁'
    have hev₂ : (shiftSlotsTerm k t₁.mulCount (flattenTermAux k m t₂).1).eval
        (flattenCombine k m x s t' z) = t₂.eval x := by
      rw [eval_shiftSlotsTerm x s t' z hs₂.1 hdr]
      exact flattenTermAux_sound hb.2 hm2 x _ _ _
        (fun i hi ↦ hmul (i + t₁.mulCount) (by omega))
        ((eval_shiftSlotsForm x s t' z hs₂.2 hdr).mp hc₂')
    refine ⟨s, t', z, hmul, ⟨hc₁', hc₂'⟩, ?_, ?_⟩
    · simp only [eval_eq, QFArithTerm.eval_var, flattenCombine_s x s t' z hjm, hev₁, s, j]
      simp [show ¬ t₁.mulCount + t₂.mulCount < t₁.mulCount by omega]
    · simp only [eval_eq, QFArithTerm.eval_var, flattenCombine_t x s t' z hjm, hev₂, t', j]
      simp [show ¬ t₁.mulCount + t₂.mulCount < t₁.mulCount by omega]

private lemma flattenFormulaAux_sound {k m : ℕ} {Q : QFArithFormula} (hb : Q.BoundedVars k)
    (hm : Q.mulCount ≤ m) (x s t' z : ℕ → ℕ)
    (hz : ∀ i < Q.mulCount, z i = s i * t' i)
    (hc : (flattenFormulaAux k m Q).2.Eval (flattenCombine k m x s t' z)) :
    (flattenFormulaAux k m Q).1.Eval (flattenCombine k m x s t' z) ↔ Q.Eval x := by
  induction Q generalizing s t' z with
  | eq t₁ t₂ | le t₁ t₂ =>
    have hs₂ := flattenTermAux_slots (m := m) hb.2
    have hdr : t₁.mulCount + t₂.mulCount ≤ m := by simp at hm; omega
    have h1 := flattenTermAux_sound hb.1 (by omega) x s t' z (fun i hi ↦ hz i (by simp; omega)) hc.1
    have h2 := flattenTermAux_sound hb.2 (by omega) x (fun i ↦ s (i + t₁.mulCount))
      (fun i ↦ t' (i + t₁.mulCount)) (fun i ↦ z (i + t₁.mulCount))
      (fun i hi ↦ hz (i + t₁.mulCount) (by simp; omega))
      ((eval_shiftSlotsForm x s t' z hs₂.2 hdr).mp hc.2)
    simp only [flattenFormulaAux, eval_eq, eval_le, h1, eval_shiftSlotsTerm x s t' z hs₂.1 hdr, h2]
  | not φ ih => exact not_congr (ih hb hm s t' z hz hc)
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    have hs₂ := flattenFormulaAux_slots (m := m) hb.2
    have hdr : φ₁.mulCount + φ₂.mulCount ≤ m := by simp at hm; omega
    have h1 := ih₁ hb.1 (by omega) s t' z (fun i hi ↦ hz i (by simp; omega)) hc.1
    have h2 := ih₂ hb.2 (by omega) (fun i ↦ s (i + φ₁.mulCount)) (fun i ↦ t' (i + φ₁.mulCount))
      (fun i ↦ z (i + φ₁.mulCount)) (fun i hi ↦ hz (i + φ₁.mulCount) (by simp; omega))
      ((eval_shiftSlotsForm x s t' z hs₂.2 hdr).mp hc.2)
    simp only [flattenFormulaAux, eval_and, eval_or, eval_shiftSlotsForm x s t' z hs₂.1 hdr]
    first | exact and_congr h1 h2 | exact or_congr h1 h2

private lemma flattenFormulaAux_witness {k m : ℕ} {Q : QFArithFormula} (hb : Q.BoundedVars k)
    (hm : Q.mulCount ≤ m) (x : ℕ → ℕ) :
    ∃ s t' z : ℕ → ℕ, (∀ i < Q.mulCount, z i = s i * t' i) ∧
      (flattenFormulaAux k m Q).2.Eval (flattenCombine k m x s t' z) := by
  induction Q with
  | eq t₁ t₂ | le t₁ t₂ =>
    exact splice_witness (flattenTermAux_slots (m := m) hb.1).2
      (flattenTermAux_slots (m := m) hb.2).2 hm
      (flattenTermAux_witness hb.1 (by simp at hm; omega) x)
      (flattenTermAux_witness hb.2 (by simp at hm; omega) x)
  | not _ ih => exact ih hb hm
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    exact splice_witness (flattenFormulaAux_slots (m := m) hb.1).2
      (flattenFormulaAux_slots (m := m) hb.2).2 hm
      (ih₁ hb.1 (by simp at hm; omega)) (ih₂ hb.2 (by simp at hm; omega))

/-- **Satisfiability Equivalence of Additive Flattening**: if `Q.BoundedVars k`, then `Q` is
satisfiable over `ℕ` if and only if there exist `x, s, t, z : ℕ → ℕ` with
`z i = s i * t i` for all `i < Q.mulCount` satisfying `Q.flatten k` under
`flattenCombine k Q.mulCount x s t z`. -/
theorem isSatisfiable_iff_flatten {k : ℕ} {Q : QFArithFormula} (h : Q.BoundedVars k) :
    Q.IsSatisfiable ↔
      ∃ x s t z : ℕ → ℕ, (∀ i < Q.mulCount, z i = s i * t i) ∧
        (Q.flatten k).Eval (flattenCombine k Q.mulCount x s t z) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, t, z, hmul, hc⟩ := flattenFormulaAux_witness (m := Q.mulCount) h le_rfl x
    have hbody := (flattenFormulaAux_sound (m := Q.mulCount) h le_rfl x s t z hmul hc).mpr hx
    exact ⟨x, s, t, z, hmul, hc, hbody⟩
  · rintro ⟨x, s, t, z, hmul, hc, hbody⟩
    exact ⟨x, (flattenFormulaAux_sound (m := Q.mulCount) h le_rfl x s t z hmul hc).mp hbody⟩

/-- **Unsatisfiability Equivalence of Additive Flattening**: if `Q.BoundedVars k`, then `Q` is
unsatisfiable over `ℕ` if and only if for all `x, s, t, z : ℕ → ℕ` with `z i = s i * t i` for all
`i < Q.mulCount`, `Q.flatten k` fails at `flattenCombine k Q.mulCount x s t z`. -/
theorem isUnsatisfiable_iff_flatten {k : ℕ} {Q : QFArithFormula} (h : Q.BoundedVars k) :
    Q.IsUnsatisfiable ↔
      ∀ x s t z : ℕ → ℕ, (∀ i < Q.mulCount, z i = s i * t i) →
        ¬ (Q.flatten k).Eval (flattenCombine k Q.mulCount x s t z) := by
  rw [isUnsatisfiable_def, isSatisfiable_iff_flatten h]
  push Not
  rfl

private lemma primrec_shiftSlotsTerm :
    Primrec fun p : (ℕ × ℕ) × QFArithTerm ↦ shiftSlotsTerm p.1.1 p.1.2 p.2 := by
  have hvar : Primrec₂ fun (p : (ℕ × ℕ) × QFArithTerm) (i : ℕ) ↦
      if i < p.1.1 then QFArithTerm.var i else QFArithTerm.var (i + p.1.2) :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (QFArithTerm.primrec_var.comp Primrec.snd)
      (QFArithTerm.primrec_var.comp
        (Primrec.nat_add.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  have hadd : Primrec₂ fun (_ : (ℕ × ℕ) × QFArithTerm)
      (q : (QFArithTerm × QFArithTerm) × (QFArithTerm × QFArithTerm)) ↦ q.2.1.add q.2.2 :=
    QFArithTerm.primrec₂_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hmul : Primrec₂ fun (_ : (ℕ × ℕ) × QFArithTerm)
      (q : (QFArithTerm × QFArithTerm) × (QFArithTerm × QFArithTerm)) ↦ q.2.1.mul q.2.2 :=
    QFArithTerm.primrec₂_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (QFArithTerm.primrec_recOn Primrec.snd hvar
    (Primrec.const QFArithTerm.zero) (Primrec.const QFArithTerm.one) hadd hmul).of_eq fun p ↦ ?_
  rcases p with ⟨⟨k, d⟩, t⟩
  dsimp only [QFArithTerm.recOn]
  induction t <;> simp [shiftSlotsTerm, *]

private lemma primrec_shiftSlotsForm :
    Primrec fun p : (ℕ × ℕ) × QFArithFormula ↦ shiftSlotsForm p.1.1 p.1.2 p.2 := by
  have hatom (op : QFArithTerm → QFArithTerm → QFArithFormula) (hop : Primrec₂ op) :
      Primrec₂ fun (p : (ℕ × ℕ) × QFArithFormula) (q : QFArithTerm × QFArithTerm) ↦
        op (shiftSlotsTerm p.1.1 p.1.2 q.1) (shiftSlotsTerm p.1.1 p.1.2 q.2) :=
    hop.comp
      (primrec_shiftSlotsTerm.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd)))
      (primrec_shiftSlotsTerm.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)))
  have hbin (op : QFArithFormula → QFArithFormula → QFArithFormula) (hop : Primrec₂ op) :
      Primrec₂ fun (_ : (ℕ × ℕ) × QFArithFormula)
          (q : (QFArithFormula × QFArithFormula) × (QFArithFormula × QFArithFormula)) ↦
        op q.2.1 q.2.2 :=
    hop.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (primrec_recOn Primrec.snd
    (hatom QFArithFormula.eq primrec₂_eq)
    (hatom QFArithFormula.le primrec₂_le)
    (show Primrec₂ fun (_ : (ℕ × ℕ) × QFArithFormula) (q : QFArithFormula × QFArithFormula) ↦
        q.2.not from primrec_not.comp (Primrec.snd.comp Primrec.snd))
    (hbin QFArithFormula.and primrec₂_and)
    (hbin QFArithFormula.or primrec₂_or)).of_eq fun p ↦ ?_
  rcases p with ⟨⟨k, d⟩, Q⟩
  dsimp only [QFArithFormula.recOn]
  induction Q <;> simp [shiftSlotsForm, *]

private lemma primrec_flattenTermAux :
    Primrec fun p : (ℕ × ℕ) × QFArithTerm ↦ flattenTermAux p.1.1 p.1.2 p.2 := by
  let S := ((ℕ × ℕ) × QFArithTerm) ×
    ((QFArithTerm × QFArithTerm) ×
      ((QFArithTerm × QFArithFormula) × (QFArithTerm × QFArithFormula)))
  have pK : Primrec fun x : S ↦ x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pM : Primrec fun x : S ↦ x.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pM1 : Primrec fun x : S ↦ x.2.1.1.mulCount :=
    QFArithTerm.primrec_mulCount.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have pM2 : Primrec fun x : S ↦ x.2.1.2.mulCount :=
    QFArithTerm.primrec_mulCount.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have pA1 : Primrec fun x : S ↦ x.2.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have pC1 : Primrec fun x : S ↦ x.2.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have pA2 : Primrec fun x : S ↦ shiftSlotsTerm x.1.1.1 x.2.1.1.mulCount x.2.2.2.1 :=
    primrec_shiftSlotsTerm.comp (Primrec.pair (Primrec.pair pK pM1)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have pC2 : Primrec fun x : S ↦ shiftSlotsForm x.1.1.1 x.2.1.1.mulCount x.2.2.2.2 :=
    primrec_shiftSlotsForm.comp (Primrec.pair (Primrec.pair pK pM1)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have pJ : Primrec fun x : S ↦ x.2.1.1.mulCount + x.2.1.2.mulCount := Primrec.nat_add.comp pM1 pM2
  have hvar : Primrec₂ fun (_ : (ℕ × ℕ) × QFArithTerm) (i : ℕ) ↦
      (QFArithTerm.var i, QFArithFormula.eq QFArithTerm.zero QFArithTerm.zero) :=
    Primrec.pair (QFArithTerm.primrec_var.comp Primrec.snd)
      (Primrec.const (QFArithFormula.eq QFArithTerm.zero QFArithTerm.zero))
  have hadd : Primrec₂ fun (p : (ℕ × ℕ) × QFArithTerm)
      (q : (QFArithTerm × QFArithTerm) ×
        ((QFArithTerm × QFArithFormula) × (QFArithTerm × QFArithFormula))) ↦
      (q.2.1.1.add (shiftSlotsTerm p.1.1 q.1.1.mulCount q.2.2.1),
        q.2.1.2.and (shiftSlotsForm p.1.1 q.1.1.mulCount q.2.2.2)) :=
    Primrec.pair (QFArithTerm.primrec₂_add.comp pA1 pA2) (primrec₂_and.comp pC1 pC2)
  have hmul : Primrec₂ fun (p : (ℕ × ℕ) × QFArithTerm)
      (q : (QFArithTerm × QFArithTerm) ×
        ((QFArithTerm × QFArithFormula) × (QFArithTerm × QFArithFormula))) ↦
      let j := q.1.1.mulCount + q.1.2.mulCount
      (QFArithTerm.var (p.1.1 + 2 * p.1.2 + j),
        QFArithFormula.and (q.2.1.2.and (shiftSlotsForm p.1.1 q.1.1.mulCount q.2.2.2))
          (QFArithFormula.and (QFArithFormula.eq (QFArithTerm.var (p.1.1 + j)) q.2.1.1)
            (QFArithFormula.eq (QFArithTerm.var (p.1.1 + p.1.2 + j))
              (shiftSlotsTerm p.1.1 q.1.1.mulCount q.2.2.1)))) :=
    Primrec.pair
      (QFArithTerm.primrec_var.comp
        (Primrec.nat_add.comp (Primrec.nat_add.comp pK (Primrec.nat_mul.comp (Primrec.const 2) pM))
          pJ))
      (primrec₂_and.comp (primrec₂_and.comp pC1 pC2)
        (primrec₂_and.comp
          (primrec₂_eq.comp (QFArithTerm.primrec_var.comp (Primrec.nat_add.comp pK pJ)) pA1)
          (primrec₂_eq.comp (QFArithTerm.primrec_var.comp
            (Primrec.nat_add.comp (Primrec.nat_add.comp pK pM) pJ)) pA2)))
  refine (QFArithTerm.primrec_recOn Primrec.snd hvar
    (Primrec.const (QFArithTerm.zero, QFArithFormula.eq QFArithTerm.zero QFArithTerm.zero))
    (Primrec.const (QFArithTerm.one, QFArithFormula.eq QFArithTerm.zero QFArithTerm.zero))
    hadd hmul).of_eq fun p ↦ ?_
  rcases p with ⟨⟨k, m⟩, t⟩
  dsimp only [QFArithTerm.recOn]
  induction t <;> simp [flattenTermAux, *]

private lemma primrec_flattenFormulaAux :
    Primrec fun p : (ℕ × ℕ) × QFArithFormula ↦ flattenFormulaAux p.1.1 p.1.2 p.2 := by
  have pAtom (op : QFArithTerm → QFArithTerm → QFArithFormula) (hop : Primrec₂ op) :
      Primrec₂ fun (p : (ℕ × ℕ) × QFArithFormula) (q : QFArithTerm × QFArithTerm) ↦
        let p₁ := flattenTermAux p.1.1 p.1.2 q.1
        let p₂ := flattenTermAux p.1.1 p.1.2 q.2
        (op p₁.1 (shiftSlotsTerm p.1.1 q.1.mulCount p₂.1),
         QFArithFormula.and p₁.2 (shiftSlotsForm p.1.1 q.1.mulCount p₂.2)) := by
    let T := ((ℕ × ℕ) × QFArithFormula) × (QFArithTerm × QFArithTerm)
    have pKM : Primrec fun x : T ↦ x.1.1 := Primrec.fst.comp Primrec.fst
    have pK : Primrec fun x : T ↦ x.1.1.1 := Primrec.fst.comp pKM
    have pT1 : Primrec fun x : T ↦ x.2.1 := Primrec.fst.comp Primrec.snd
    have pT2 : Primrec fun x : T ↦ x.2.2 := Primrec.snd.comp Primrec.snd
    have p1 := primrec_flattenTermAux.comp (Primrec.pair pKM pT1)
    have p2 := primrec_flattenTermAux.comp (Primrec.pair pKM pT2)
    have pM1 := QFArithTerm.primrec_mulCount.comp pT1
    exact Primrec.pair
      (hop.comp (Primrec.fst.comp p1)
        (primrec_shiftSlotsTerm.comp (Primrec.pair (Primrec.pair pK pM1) (Primrec.fst.comp p2))))
      (primrec₂_and.comp (Primrec.snd.comp p1)
        (primrec_shiftSlotsForm.comp (Primrec.pair (Primrec.pair pK pM1) (Primrec.snd.comp p2))))
  have pBin (op : QFArithFormula → QFArithFormula → QFArithFormula) (hop : Primrec₂ op) :
      Primrec₂ fun (p : (ℕ × ℕ) × QFArithFormula)
          (q : (QFArithFormula × QFArithFormula) ×
            ((QFArithFormula × QFArithFormula) × (QFArithFormula × QFArithFormula))) ↦
        (op q.2.1.1 (shiftSlotsForm p.1.1 q.1.1.mulCount q.2.2.1),
         QFArithFormula.and q.2.1.2 (shiftSlotsForm p.1.1 q.1.1.mulCount q.2.2.2)) := by
    let U := ((ℕ × ℕ) × QFArithFormula) ×
      ((QFArithFormula × QFArithFormula) ×
        ((QFArithFormula × QFArithFormula) × (QFArithFormula × QFArithFormula)))
    have pK : Primrec fun x : U ↦ x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have pM1 : Primrec fun x : U ↦ x.2.1.1.mulCount :=
      primrec_mulCount.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    exact Primrec.pair
      (hop.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (primrec_shiftSlotsForm.comp (Primrec.pair (Primrec.pair pK pM1)
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
      (primrec₂_and.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (primrec_shiftSlotsForm.comp (Primrec.pair (Primrec.pair pK pM1)
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  refine (primrec_recOn Primrec.snd
    (pAtom QFArithFormula.eq primrec₂_eq)
    (pAtom QFArithFormula.le primrec₂_le)
    (show Primrec₂ fun (_ : (ℕ × ℕ) × QFArithFormula)
        (q : QFArithFormula × (QFArithFormula × QFArithFormula)) ↦ (q.2.1.not, q.2.2) from
      Primrec.pair (primrec_not.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (pBin QFArithFormula.and primrec₂_and)
    (pBin QFArithFormula.or primrec₂_or)).of_eq fun p ↦ ?_
  rcases p with ⟨⟨k, m⟩, Q⟩
  dsimp only [QFArithFormula.recOn]
  induction Q <;> simp [flattenFormulaAux, *]

/-- Binary primitive recursiveness of `QFArithFormula.flatten`. -/
theorem primrec₂_flatten : Primrec₂ flatten := by
  have hp : Primrec fun p : QFArithFormula × ℕ ↦
      flattenFormulaAux p.2 p.1.mulCount p.1 :=
    primrec_flattenFormulaAux.comp
      (Primrec.pair (Primrec.pair Primrec.snd (primrec_mulCount.comp Primrec.fst)) Primrec.fst)
  exact primrec₂_and.comp (Primrec.snd.comp hp) (Primrec.fst.comp hp)

/-- Primitive recursiveness of canonical additive flattening `Q ↦ Q.flatten Q.varBound`. -/
theorem primrec_flatten : Primrec fun Q : QFArithFormula ↦ Q.flatten Q.varBound :=
  primrec₂_flatten.comp Primrec.id primrec_varBound

end QFArithFormula

end
