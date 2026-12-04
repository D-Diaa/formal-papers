/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import Mathlib.Data.List.GetD

/-!
# Common-Prefix Lexicographical Comparison and Big-Endian Radix Evaluation

This module develops strict common-prefix lexicographical comparison on arbitrary lists
(`PaperLib.Data.List.lexLtBy`), its fast computable specialization to lists of natural numbers
(`PaperLib.Data.List.lexLt`), and big-endian positional radix-`b` evaluation on `List ℕ`
(`PaperLib.Data.List.radixValBE`).

Unlike `List.Lex`, common-prefix comparison returns `false` whenever either list is empty (and in
particular when one list is a strict prefix of the other). For equal-length lists of base-`b`
digits, `PaperLib.Data.List.lexLt_iff_radixValBE_lt` proves that strict lexicographical
comparison agrees with strict arithmetic inequality of `PaperLib.Data.List.radixValBE`. All results
are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Data.List.lexLtBy`: strict common-prefix lexicographical comparison parameterized by
  Boolean strict-order and equality predicates.
- `PaperLib.Data.List.lexLt`: direct computable specialization for `List ℕ`.
- `PaperLib.Data.List.radixValBE`: big-endian positional radix-`b` evaluation on `List ℕ`.

## Main results

- `PaperLib.Data.List.lexLtBy_nil_left`, `PaperLib.Data.List.lexLtBy_nil_right`,
  `PaperLib.Data.List.lexLtBy_cons_cons`: defining equations for `lexLtBy`.
- `PaperLib.Data.List.lexLtBy_of_take`, `PaperLib.Data.List.lexLtBy_of_first_diff`,
  `PaperLib.Data.List.lexLtBy_iff_exists_first_diff`: prefix monotonicity, first-difference
  sufficiency, and first-difference characterization up to `min a.length b.length`.
- `PaperLib.Data.List.lexLtBy_irrefl`, `PaperLib.Data.List.lexLtBy_asymm`,
  `PaperLib.Data.List.lexLtBy_trans`: strict partial order laws for `lexLtBy`.
- `PaperLib.Data.List.lexLt_nil_left`, `PaperLib.Data.List.lexLt_nil_right`,
  `PaperLib.Data.List.lexLt_cons_cons`, `PaperLib.Data.List.lexLt_eq_lexLtBy`:
  defining equations for `lexLt` and equivalence with `lexLtBy`.
- `PaperLib.Data.List.lexLt_of_take`, `PaperLib.Data.List.lexLt_of_first_diff`,
  `PaperLib.Data.List.lexLt_iff_exists_first_diff`: prefix monotonicity, first-difference
  sufficiency, and first-difference characterization for `lexLt`.
- `PaperLib.Data.List.lexLt_irrefl`, `PaperLib.Data.List.lexLt_asymm`,
  `PaperLib.Data.List.lexLt_trans`: strict partial order laws for `lexLt`.
- `PaperLib.Data.List.radixValBE_nil`, `PaperLib.Data.List.radixValBE_cons`,
  `PaperLib.Data.List.radixValBE_append`, `PaperLib.Data.List.radixValBE_lt`,
  `PaperLib.Data.List.lexLt_iff_radixValBE_lt`: positional range bound `< b ^ xs.length` and
  order equivalence between `lexLt` and `radixValBE`.

## References

- Ronald L. Graham, Donald E. Knuth, and Oren Patashnik, *Concrete Mathematics: A Foundation for
  Computer Science*, 2nd ed., Addison-Wesley, 1994, `ISBN 978-0-201-55802-9`, `Zbl 0836.00001`.
- M. Lothaire, *Combinatorics on Words*, Cambridge Mathematical Library, Cambridge University
  Press, 1997, `doi:10.1017/cbo9780511566097`, `ISBN 978-0-521-59924-5`.
-/

namespace PaperLib.Data.List

section LexLtBy

universe u

/-- Strict common-prefix lexicographical comparison of two lists parameterized by Boolean
strict-order predicate `lt` and equality predicate `beq`. Returns `false` if either list is
empty. -/
@[expose] public def lexLtBy {α : Type u} (lt beq : α → α → Bool) : List α → List α → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs =>
    if lt a b then true else if beq a b then lexLtBy lt beq as bs else false

/-- Common-prefix lexicographical comparison with an empty left list is `false`. -/
@[simp] public theorem lexLtBy_nil_left {α : Type u} (lt beq : α → α → Bool) (b : List α) :
    lexLtBy lt beq [] b = false :=
  rfl

/-- Common-prefix lexicographical comparison with an empty right list is `false`. -/
@[simp] public theorem lexLtBy_nil_right {α : Type u} (lt beq : α → α → Bool) (a : List α) :
    lexLtBy lt beq a [] = false := by
  cases a <;> rfl

/-- Recursive step equation for `PaperLib.Data.List.lexLtBy` on nonempty lists. -/
@[simp] public theorem lexLtBy_cons_cons {α : Type u} (lt beq : α → α → Bool) (a b : α)
    (as bs : List α) :
    lexLtBy lt beq (a :: as) (b :: bs) =
      if lt a b then true else if beq a b then lexLtBy lt beq as bs else false :=
  rfl

/-- If the length-`k` prefixes satisfy `lexLtBy`, then the full lists satisfy `lexLtBy`. -/
public theorem lexLtBy_of_take {α : Type u} {lt beq : α → α → Bool} {a b : List α} {k : ℕ}
    (h : lexLtBy lt beq (a.take k) (b.take k) = true) :
    lexLtBy lt beq a b = true := by
  induction k generalizing a b with
  | zero => simp at h
  | succ k ih =>
    cases a with
    | nil => simp at h
    | cons x as =>
      cases b with
      | nil => simp at h
      | cons y bs =>
        simp only [List.take_succ_cons, lexLtBy_cons_cons] at h ⊢
        by_cases hlt : lt x y = true
        · simp [hlt]
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hbeq : beq x y = true
          · simp only [hbeq, ↓reduceIte] at h ⊢
            exact ih h
          · simp [hbeq] at h

/-- If two lists agree on `getD i dflt` for all `i < p` and `lt (a.getD p dflt) (b.getD p dflt)`
holds at index `p < min a.length b.length`, then `lexLtBy lt beq a b = true` whenever `beq` is
reflexive. -/
public theorem lexLtBy_of_first_diff {α : Type u} {lt beq : α → α → Bool}
    (hbeq : ∀ x, beq x x = true) {a b : List α} {p : ℕ} {dflt : α}
    (hpa : p < a.length) (hpb : p < b.length)
    (heq : ∀ i, i < p → a.getD i dflt = b.getD i dflt)
    (hlt : lt (a.getD p dflt) (b.getD p dflt) = true) :
    lexLtBy lt beq a b = true := by
  induction p generalizing a b with
  | zero =>
    cases a with
    | nil => simp at hpa
    | cons x as =>
      cases b with
      | nil => simp at hpb
      | cons y bs =>
        simp only [List.getD_cons_zero] at hlt
        simp [hlt]
  | succ p ih =>
    cases a with
    | nil => simp at hpa
    | cons x as =>
      cases b with
      | nil => simp at hpb
      | cons y bs =>
        have hxy : x = y := by
          simpa using heq 0 (Nat.zero_lt_succ p)
        simp only [lexLtBy_cons_cons]
        by_cases hlt_xy : lt x y = true
        · simp [hlt_xy]
        · simp only [hlt_xy]
          rw [hxy]
          simp only [hbeq y, ite_true]
          apply ih (Nat.lt_of_succ_lt_succ hpa) (Nat.lt_of_succ_lt_succ hpb)
          · intro i hi
            simpa using heq (i + 1) (Nat.succ_lt_succ hi)
          · simpa using hlt

/-- Characterization of `PaperLib.Data.List.lexLtBy` via existence of a first differing common
index `p < min a.length b.length`. -/
public theorem lexLtBy_iff_exists_first_diff {α : Type u} {lt beq : α → α → Bool}
    (hbeq : ∀ x y, beq x y = true ↔ x = y) (hlt_irrefl : ∀ x, lt x x = false)
    (a b : List α) :
    lexLtBy lt beq a b = true ↔
      ∃ (p : ℕ) (hp : p < min a.length b.length),
        (∀ i (hi : i < p), a[i] = b[i]) ∧ a[p] ≠ b[p] ∧ lt a[p] b[p] = true := by
  constructor
  · intro h
    induction a generalizing b with
    | nil => simp at h
    | cons x as ih =>
      cases b with
      | nil => simp at h
      | cons y bs =>
        simp only [lexLtBy_cons_cons] at h
        by_cases hlt_xy : lt x y = true
        · refine ⟨0, by simp, fun i hi ↦ False.elim (Nat.not_lt_zero i hi), ?_, ?_⟩
          · intro hxy
            simp only [List.getElem_cons_zero] at hxy
            rw [hxy, hlt_irrefl] at hlt_xy
            exact Bool.false_ne_true hlt_xy
          · simpa using hlt_xy
        · simp only [hlt_xy] at h
          by_cases hbeq_xy : beq x y = true
          · simp only [hbeq_xy, ite_true] at h
            have hxy : x = y := (hbeq x y).mp hbeq_xy
            obtain ⟨p, hp, hpref, hne, hltp⟩ := ih bs h
            refine ⟨p + 1, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero => simpa using hxy
              | succ j => exact hpref j (Nat.lt_of_succ_lt_succ hi)
            · simpa using hne
            · simpa using hltp
          · simp [hbeq_xy] at h
  · rintro ⟨p, hp, hpref, _, hltp⟩
    have hpa : p < a.length := Nat.lt_of_lt_of_le hp (Nat.min_le_left _ _)
    have hpb : p < b.length := Nat.lt_of_lt_of_le hp (Nat.min_le_right _ _)
    have hbeq_refl : ∀ x, beq x x = true := fun x ↦ (hbeq x x).mpr rfl
    apply lexLtBy_of_first_diff hbeq_refl hpa hpb (dflt := a[p])
    · intro i hi
      have hia : i < a.length := Nat.lt_trans hi hpa
      have hib : i < b.length := Nat.lt_trans hi hpb
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib]
      exact hpref i hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpa,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpb]
      exact hltp

/-- Irreflexivity of `PaperLib.Data.List.lexLtBy` when `lt` is irreflexive. -/
public theorem lexLtBy_irrefl {α : Type u} {lt beq : α → α → Bool}
    (hlt_irrefl : ∀ x, lt x x = false) (a : List α) :
    lexLtBy lt beq a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [lexLtBy_cons_cons, hlt_irrefl x, Bool.false_eq_true, ite_false]
    by_cases h : beq x x = true
    · simp [h, ih]
    · simp [h]

/-- Asymmetry of `PaperLib.Data.List.lexLtBy`. -/
public theorem lexLtBy_asymm {α : Type u} {lt beq : α → α → Bool}
    (hbeq : ∀ x y, beq x y = true → x = y)
    (hlt_asymm : ∀ x y, lt x y = true → lt y x = false)
    {a b : List α} (hab : lexLtBy lt beq a b = true) :
    lexLtBy lt beq b a = false := by
  induction a generalizing b with
  | nil => simp at hab
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      simp only [lexLtBy_cons_cons] at hab ⊢
      by_cases hlt_xy : lt x y = true
      · have hlt_yx : lt y x = false := hlt_asymm x y hlt_xy
        simp only [hlt_yx, Bool.false_eq_true, ite_false]
        by_cases hbeq_yx : beq y x = true
        · have hyx : y = x := hbeq y x hbeq_yx
          subst hyx
          rw [hlt_yx] at hlt_xy
          exact absurd hlt_xy Bool.false_ne_true
        · simp [hbeq_yx]
      · simp only [hlt_xy] at hab
        by_cases hbeq_xy : beq x y = true
        · simp only [hbeq_xy, ite_true] at hab
          have hxy : x = y := hbeq x y hbeq_xy
          subst hxy
          have hlt_xx : lt x x = false := Bool.eq_false_iff.mpr hlt_xy
          simp only [hlt_xx, Bool.false_eq_true, ite_false]
          by_cases h : beq x x = true
          · simp [h, ih hab]
          · simp [h]
        · simp [hbeq_xy] at hab

/-- Transitivity of `PaperLib.Data.List.lexLtBy`. -/
public theorem lexLtBy_trans {α : Type u} {lt beq : α → α → Bool}
    (hbeq : ∀ x y, beq x y = true → x = y)
    (hlt_trans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true)
    {a b c : List α} (hab : lexLtBy lt beq a b = true) (hbc : lexLtBy lt beq b c = true) :
    lexLtBy lt beq a c = true := by
  induction a generalizing b c with
  | nil => simp at hab
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases c with
      | nil => simp at hbc
      | cons z zs =>
        simp only [lexLtBy_cons_cons] at hab hbc ⊢
        by_cases hlt_xy : lt x y = true
        · by_cases hlt_yz : lt y z = true
          · simp [hlt_trans x y z hlt_xy hlt_yz]
          · simp only [hlt_yz] at hbc
            by_cases hbeq_yz : beq y z = true
            · have hyz : y = z := hbeq y z hbeq_yz
              subst hyz
              simp [hlt_xy]
            · simp [hbeq_yz] at hbc
        · simp only [hlt_xy] at hab
          by_cases hbeq_xy : beq x y = true
          · simp only [hbeq_xy, ite_true] at hab
            have hxy : x = y := hbeq x y hbeq_xy
            subst hxy
            by_cases hlt_yz : lt x z = true
            · simp [hlt_yz]
            · simp only [hlt_yz] at hbc ⊢
              by_cases hbeq_yz : beq x z = true
              · simp only [hbeq_yz, ite_true] at hbc ⊢
                exact ih hab hbc
              · simp [hbeq_yz] at hbc
          · simp [hbeq_xy] at hab

end LexLtBy

section ListLexLt

/-- Direct fast computable common-prefix lexicographical comparison on `List ℕ`. Returns `false`
when either list is empty. -/
@[expose] public def listLexLt : List ℕ → List ℕ → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => if a < b then true else if a == b then listLexLt as bs else false

/-- `listLexLt` with an empty left list returns `false`. -/
@[simp] public theorem listLexLt_nil_left (b : List ℕ) : listLexLt [] b = false :=
  rfl

/-- `listLexLt` with an empty right list returns `false`. -/
@[simp] public theorem listLexLt_nil_right (a : List ℕ) : listLexLt a [] = false := by
  cases a <;> rfl

/-- Recursive step equation for `PaperLib.Data.List.listLexLt` on nonempty lists. -/
@[simp] public theorem listLexLt_cons_cons (a b : ℕ) (as bs : List ℕ) :
    listLexLt (a :: as) (b :: bs) =
      if a < b then true else if a == b then listLexLt as bs else false :=
  rfl

/-- Equivalence between `PaperLib.Data.List.listLexLt` and the generic comparison
`PaperLib.Data.List.lexLtBy`. -/
public theorem listLexLt_eq_lexLtBy (a b : List ℕ) :
    listLexLt a b = lexLtBy (fun x y ↦ decide (x < y)) (· == ·) a b := by
  induction a generalizing b with
  | nil => simp
  | cons x as ih =>
    cases b with
    | nil => simp
    | cons y bs =>
      simp only [listLexLt_cons_cons, lexLtBy_cons_cons, ih]
      by_cases hlt : x < y <;> simp [hlt]

/-- If the length-`k` prefixes satisfy `listLexLt`, then the full lists satisfy `listLexLt`. -/
public theorem listLexLt_of_take {a b : List ℕ} {k : ℕ}
    (h : listLexLt (a.take k) (b.take k) = true) :
    listLexLt a b = true := by
  rw [listLexLt_eq_lexLtBy] at h ⊢
  exact lexLtBy_of_take h

/-- If two equal-length lists of natural numbers agree on `getD i 0` for all `i < p` and satisfy
`a.getD p 0 < b.getD p 0` at index `p < a.length`, then `listLexLt a b = true`. -/
public theorem listLexLt_of_first_diff {a b : List ℕ} {p : ℕ} (hp : p < a.length)
    (hlen : a.length = b.length) (heq : ∀ i, i < p → a.getD i 0 = b.getD i 0)
    (hlt : a.getD p 0 < b.getD p 0) :
    listLexLt a b = true := by
  rw [listLexLt_eq_lexLtBy]
  refine lexLtBy_of_first_diff (fun x ↦ beq_self_eq_true x) hp (hlen ▸ hp) heq ?_
  exact decide_eq_true hlt

/-- Characterization of `PaperLib.Data.List.listLexLt` via existence of a first differing common
index `p < min a.length b.length`. -/
public theorem listLexLt_iff_exists_first_diff (a b : List ℕ) :
    listLexLt a b = true ↔
      ∃ (p : ℕ) (hp : p < min a.length b.length),
        (∀ i (hi : i < p), a[i] = b[i]) ∧ a[p] < b[p] := by
  rw [listLexLt_eq_lexLtBy,
    lexLtBy_iff_exists_first_diff (fun _ _ ↦ beq_iff_eq) (fun _ ↦ by simp)]
  constructor
  · rintro ⟨p, hp, hpref, _, hlt⟩
    exact ⟨p, hp, hpref, of_decide_eq_true hlt⟩
  · rintro ⟨p, hp, hpref, hlt⟩
    exact ⟨p, hp, hpref, Nat.ne_of_lt hlt, decide_eq_true hlt⟩

/-- Irreflexivity of `PaperLib.Data.List.listLexLt`. -/
public theorem listLexLt_irrefl (a : List ℕ) : listLexLt a a = false := by
  rw [listLexLt_eq_lexLtBy]
  exact lexLtBy_irrefl (fun _ ↦ by simp) a

/-- Asymmetry of `PaperLib.Data.List.listLexLt`. -/
public theorem listLexLt_asymm {a b : List ℕ} (hab : listLexLt a b = true) :
    listLexLt b a = false := by
  rw [listLexLt_eq_lexLtBy] at hab ⊢
  refine lexLtBy_asymm (fun _ _ h ↦ beq_iff_eq.mp h) ?_ hab
  intro x y hxy
  have hlt : x < y := of_decide_eq_true hxy
  simp [Nat.not_lt_of_gt hlt]

/-- Transitivity of `PaperLib.Data.List.listLexLt`. -/
public theorem listLexLt_trans {a b c : List ℕ}
    (hab : listLexLt a b = true) (hbc : listLexLt b c = true) :
    listLexLt a c = true := by
  rw [listLexLt_eq_lexLtBy] at hab hbc ⊢
  refine lexLtBy_trans (fun _ _ h ↦ beq_iff_eq.mp h) ?_ hab hbc
  intro x y z hxy hyz
  exact decide_eq_true (Nat.lt_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz))

end ListLexLt

section RadixValBE

/-- Big-endian positional radix-`b` evaluation of a digit list `List ℕ`. -/
@[expose] public def radixValBE (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * b ^ xs.length + radixValBE b xs

/-- Big-endian radix evaluation of the empty digit list is `0`. -/
@[simp] public theorem radixValBE_nil (b : ℕ) : radixValBE b [] = 0 :=
  rfl

/-- Step equation for big-endian radix-`b` evaluation on `x :: xs`. -/
@[simp] public theorem radixValBE_cons (b x : ℕ) (xs : List ℕ) :
    radixValBE b (x :: xs) = x * b ^ xs.length + radixValBE b xs :=
  rfl

/-- Concatenation law for big-endian positional radix-`b` evaluation. -/
public theorem radixValBE_append (b : ℕ) (a c : List ℕ) :
    radixValBE b (a ++ c) = radixValBE b a * b ^ c.length + radixValBE b c := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, radixValBE_cons, List.length_append, ih, Nat.add_mul,
      Nat.pow_add, Nat.mul_assoc, Nat.add_assoc]

/-- Any list `xs : List ℕ` whose entries are strictly bounded by `b` evaluates under `radixValBE b`
to a natural number strictly smaller than `b ^ xs.length`. -/
public theorem radixValBE_lt {b : ℕ} (xs : List ℕ) (hxs : ∀ x ∈ xs, x < b) :
    radixValBE b xs < b ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x < b := hxs x (by simp)
    have htail : radixValBE b xs < b ^ xs.length := ih fun y hy ↦ hxs y (by simp [hy])
    calc
      radixValBE b (x :: xs)
        = x * b ^ xs.length + radixValBE b xs := rfl
      _ < x * b ^ xs.length + b ^ xs.length := Nat.add_lt_add_left htail _
      _ = (x + 1) * b ^ xs.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ b * b ^ xs.length := Nat.mul_le_mul_right _ hx
      _ = b ^ (x :: xs).length := by rw [List.length_cons, Nat.pow_succ']

/-- On equal-length base-`b` digit lists, common-prefix lexicographical order `listLexLt` is
equivalent to strict arithmetic order on big-endian positional values `radixValBE b`. -/
public theorem listLexLt_iff_radixValBE_lt {b : ℕ} (a c : List ℕ) (hlen : a.length = c.length)
    (ha : ∀ x ∈ a, x < b) (hc : ∀ x ∈ c, x < b) :
    listLexLt a c = true ↔ radixValBE b a < radixValBE b c := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases c with
    | nil => simp at hlen
    | cons y ys =>
      have hlen_tail : xs.length = ys.length := by simpa using hlen
      have hx : x < b := ha x (by simp)
      have hy : y < b := hc y (by simp)
      have hxs : ∀ z ∈ xs, z < b := fun z hz ↦ ha z (by simp [hz])
      have hys : ∀ z ∈ ys, z < b := fun z hz ↦ hc z (by simp [hz])
      have hval_xs : radixValBE b xs < b ^ xs.length := radixValBE_lt xs hxs
      have hval_ys : radixValBE b ys < b ^ ys.length := radixValBE_lt ys hys
      simp only [listLexLt_cons_cons, radixValBE_cons, hlen_tail]
      rcases Nat.lt_trichotomy x y with hxy | rfl | hyx
      · have hlt_val : x * b ^ ys.length + radixValBE b xs <
            y * b ^ ys.length + radixValBE b ys := by
          calc
            x * b ^ ys.length + radixValBE b xs
              < x * b ^ ys.length + b ^ ys.length :=
                Nat.add_lt_add_left (hlen_tail ▸ hval_xs) _
            _ = (x + 1) * b ^ ys.length := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ y * b ^ ys.length := Nat.mul_le_mul_right _ hxy
            _ ≤ y * b ^ ys.length + radixValBE b ys := Nat.le_add_right _ _
        simp [hxy, hlt_val]
      · simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, Nat.add_lt_add_iff_left]
        exact ih ys hlen_tail hxs hys
      · have hnot_xy : ¬ x < y := Nat.not_lt_of_gt hyx
        have hne_xy : (x == y) = false := beq_false_of_ne (Nat.ne_of_gt hyx)
        have hgt_val : y * b ^ ys.length + radixValBE b ys <
            x * b ^ ys.length + radixValBE b xs := by
          calc
            y * b ^ ys.length + radixValBE b ys
              < y * b ^ ys.length + b ^ ys.length := Nat.add_lt_add_left hval_ys _
            _ = (y + 1) * b ^ ys.length := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ x * b ^ ys.length := Nat.mul_le_mul_right _ hyx
            _ ≤ x * b ^ ys.length + radixValBE b xs := Nat.le_add_right _ _
        simp [hnot_xy, hne_xy, Nat.not_lt_of_gt hgt_val]

end RadixValBE

/-! ### Non-Vacuity and Boundary Examples -/

example : lexLtBy (fun x y : ℕ ↦ decide (x < y)) (· == ·) [1, 2] [1, 2, 0] = false := by
  decide

example : lexLtBy (fun x y : ℕ ↦ decide (x < y)) (· == ·) [1, 2, 0] [1, 2] = false := by
  decide

example : listLexLt [0, 9, 9] [1, 0, 0] = true := by
  decide

example : radixValBE 10 [0, 9, 9] = 99 ∧ radixValBE 10 [1, 0, 0] = 100 := by
  decide

end PaperLib.Data.List
