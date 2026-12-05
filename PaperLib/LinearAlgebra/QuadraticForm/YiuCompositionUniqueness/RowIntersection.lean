module

public import PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix

import PaperLib.LinearAlgebra.QuadraticForm.YiuCompositionUniqueness.TwoRowNormalization
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Three-Row Orbit Normalization of `10 × 10` Intercalate Matrices in `Fin 16`

Building on `TwoRowNormalization`, every `10 × 10` intercalate matrix over `Fin 16` can be carried
by row, column, and color permutations onto one of ten canonical three-row configurations while
maintaining the global pairwise row-intersection bound `2k ∈ {6, 8, 10}`.

## Main declarations

* `Matrix.exists_canonical_three_rows_ten_sixteen`: normalizes any `10 × 10` intercalate matrix
  over `Fin 16` onto one of `10` canonical `(Row 0, Row 1, Row 2)` representatives.

## Source notes

None.
-/

public section

namespace Matrix

section RowIntersection
private inductive C17 where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13 | c14 | c15 | none

private def C17.toNat : C17 → Nat
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3 | .c4 => 4 | .c5 => 5 | .c6 => 6 | .c7 => 7 | .c8 => 8
  | .c9 => 9 | .c10 => 10 | .c11 => 11 | .c12 => 12 | .c13 => 13 | .c14 => 14 | .c15 => 15 | _ => 16

private def C17.ofNat16 : Nat → C17
  | 0 => .c0 | 1 => .c1 | 2 => .c2 | 3 => .c3 | 4 => .c4 | 5 => .c5 | 6 => .c6 | 7 => .c7 | 8 => .c8
  | 9 => .c9 | 10 => .c10 | 11 => .c11 | 12 => .c12 | 13 => .c13 | 14 => .c14 | 15 => .c15
  | _ => .none

private def c17ToFin : C17 → Fin 17
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3 | .c4 => 4 | .c5 => 5 | .c6 => 6 | .c7 => 7 | .c8 => 8
  | .c9 => 9 | .c10 => 10 | .c11 => 11 | .c12 => 12 | .c13 => 13 | .c14 => 14 | .c15 => 15 | _ => 16

private theorem c17_ofNat16_toFin : ∀ c : C17, C17.ofNat16 (c17ToFin c).val = c
  | .c0 | .c1 | .c2 | .c3 | .c4 | .c5 | .c6 | .c7 | .c8 | .c9 | .c10 | .c11 => rfl
  | .c12 | .c13 | .c14 | .c15 | .none => rfl

private theorem c17ToFin_inj {a b : C17} (h : c17ToFin a = c17ToFin b) : a = b := by
  rw [← c17_ofNat16_toFin a, ← c17_ofNat16_toFin b, h]

private local instance instDecidableEqC17 : DecidableEq C17 := fun a b ↦
  if h : c17ToFin a = c17ToFin b then isTrue (c17ToFin_inj h) else isFalse (mt (congrArg _) h)

private def allC16 : List C17 :=
  [.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9, .c10, .c11, .c12, .c13, .c14, .c15]

private def allC17 : List C17 := allC16 ++ [.none]

private theorem mem_allC17 (c : C17) : c ∈ allC17 := by
  have heq : allC17 = (List.finRange 17).map (fun i ↦ C17.ofNat16 i.val) := rfl
  rw [heq, ← c17_ofNat16_toFin c]
  exact List.mem_map_of_mem (List.mem_finRange (c17ToFin c))

private def C17.beq : C17 → C17 → Bool
  | .c0, .c0 | .c1, .c1 | .c2, .c2 | .c3, .c3 | .c4, .c4 | .c5, .c5 | .c6, .c6 | .c7, .c7
  | .c8, .c8 | .c9, .c9 | .c10, .c10 | .c11, .c11 | .c12, .c12 | .c13, .c13 | .c14, .c14
  | .c15, .c15 | .none, .none => true | _, _ => false

private def checkBeqC17 : Bool :=
  allC17.all fun a ↦ allC17.all fun b ↦ a.beq b == (c17ToFin a == c17ToFin b)

private theorem checkBeqC17_true : checkBeqC17 = true := rfl

private theorem C17.beq_iff {a b : C17} : a.beq b = true ↔ a = b := by
  have hc := checkBeqC17_true
  simp only [checkBeqC17, List.all_eq_true, beq_iff_eq] at hc
  rw [hc a (mem_allC17 a) b (mem_allC17 b), beq_iff_eq]
  exact ⟨c17ToFin_inj, congrArg c17ToFin⟩

private theorem C17.beq_eq_false_iff {a b : C17} : a.beq b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, C17.beq_iff]

private def mk4C : Bool → Bool → Bool → Bool → C17
  | false, false, false, false => .c0 | true, false, false, false => .c1
  | false, true, false, false => .c2  | true, true, false, false => .c3
  | false, false, true, false => .c4  | true, false, true, false => .c5
  | false, true, true, false => .c6   | true, true, true, false => .c7
  | false, false, false, true => .c8  | true, false, false, true => .c9
  | false, true, false, true => .c10  | true, true, false, true => .c11
  | false, false, true, true => .c12  | true, false, true, true => .c13
  | false, true, true, true => .c14   | true, true, true, true => .c15

private def natMod16C (n : Nat) : C17 :=
  mk4C (n.testBit 0) (n.testBit 1) (n.testBit 2) (n.testBit 3)

private inductive UFuel | z | s (k : UFuel)

private def uAdd : UFuel → UFuel → UFuel | .z, b => b | .s a, b => .s (uAdd a b)

private def uf4 : UFuel := .s (.s (.s (.s .z)))

private def uf8 : UFuel := uAdd uf4 uf4

private def uf16 : UFuel := uAdd uf8 uf8

private def uf28 : UFuel := uAdd uf16 (uAdd uf8 uf4)

private def unpackC17 : UFuel → Nat → List C17
  | .z, _ => [] | .s k, n => natMod16C n :: unpackC17 k (n / 16)

private def allJ10 : List C17 := [.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9]

private def C17.lt10 : C17 → Bool
  | .c0 | .c1 | .c2 | .c3 | .c4 | .c5 | .c6 | .c7 | .c8 | .c9 => true | _ => false

private def C17.ofFin16 (x : Fin 16) : C17 := C17.ofNat16 x.val

private def C17.toFin16 : C17 → Fin 16
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3 | .c4 => 4 | .c5 => 5 | .c6 => 6 | .c7 => 7 | .c8 => 8
  | .c9 => 9 | .c10 => 10 | .c11 => 11 | .c12 => 12 | .c13 => 13 | .c14 => 14 | .c15 => 15 | _ => 0

private def C17.ofFin10 (j : Fin 10) : C17 := C17.ofNat16 j.val

private def C17.toFin10 : C17 → Fin 10
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3 | .c4 => 4 | .c5 => 5 | .c6 => 6 | .c7 => 7 | .c8 => 8
  | .c9 => 9 | _ => 0

private def checkC17Fin16 : Bool :=
  (List.finRange 16).all fun x ↦ !(C17.ofFin16 x).beq .none && ((C17.ofFin16 x).toFin16 == x) &&
    Nat.beq (C17.ofFin16 x).toNat x.val &&
    (!(C17.ofFin16 x).lt10 || Nat.beq (C17.ofFin16 x).toFin10.val x.val)

private theorem checkC17Fin16_true : checkC17Fin16 = true := rfl

private theorem c17_fin16_props (x : Fin 16) :
    ((C17.ofFin16 x ≠ .none ∧ (C17.ofFin16 x).toFin16 = x) ∧ (C17.ofFin16 x).toNat = x.val) ∧
      ((C17.ofFin16 x).lt10 = false ∨ ((C17.ofFin16 x).toFin10).val = x.val) := by
  have hc := checkC17Fin16_true
  simp only [checkC17Fin16, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', C17.beq_eq_false_iff, beq_iff_eq, Nat.beq_eq, forall_true_left] at hc
  exact hc x

private theorem C17.ofFin16_ne_none (x : Fin 16) : C17.ofFin16 x ≠ .none :=
  (c17_fin16_props x).1.1.1

private theorem C17.toFin16_ofFin16 (x : Fin 16) : (C17.ofFin16 x).toFin16 = x :=
  (c17_fin16_props x).1.1.2

private theorem C17.toNat_ofFin16 (x : Fin 16) : (C17.ofFin16 x).toNat = x.val :=
  (c17_fin16_props x).1.2

private theorem C17.toFin10_ofFin16 {x : Fin 16} (hx : (C17.ofFin16 x).lt10 = true) :
    ((C17.ofFin16 x).toFin10).val = x.val :=
  (c17_fin16_props x).2.resolve_left (by simp [hx])

private def checkC17Fin10 : Bool :=
  (List.finRange 10).all fun j ↦ (C17.ofFin10 j).lt10 && ((C17.ofFin10 j).toFin10 == j)

private theorem checkC17Fin10_true : checkC17Fin10 = true := rfl

private theorem c17_fin10_props (j : Fin 10) :
    (C17.ofFin10 j).lt10 = true ∧ (C17.ofFin10 j).toFin10 = j := by
  have hc := checkC17Fin10_true
  simp only [checkC17Fin10, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, beq_iff_eq,
    forall_true_left] at hc
  exact hc j

private theorem C17.lt10_ofFin10 (j : Fin 10) : (C17.ofFin10 j).lt10 = true := (c17_fin10_props j).1

private theorem C17.toFin10_ofFin10 (j : Fin 10) : (C17.ofFin10 j).toFin10 = j :=
  (c17_fin10_props j).2

private theorem C17.ofFin16_coe10 (j : Fin 10) :
    C17.ofFin16 ⟨j.val, by omega⟩ = C17.ofFin10 j := rfl

@[elab_as_elim] private theorem fin10_cases {P : Fin 10 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) :
    (j : Fin 10) → P j
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7 | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9
  | ⟨_ + 10, h⟩ => absurd h (by omega)

@[elab_as_elim] private theorem c17_lt10_cases {P : C17 → Prop} (h0 : P .c0) (h1 : P .c1)
    (h2 : P .c2) (h3 : P .c3) (h4 : P .c4) (h5 : P .c5) (h6 : P .c6) (h7 : P .c7) (h8 : P .c8)
    (h9 : P .c9) : {c : C17} → c.lt10 = true → P c
  | .c0, _ => h0 | .c1, _ => h1 | .c2, _ => h2 | .c3, _ => h3 | .c4, _ => h4
  | .c5, _ => h5 | .c6, _ => h6 | .c7, _ => h7 | .c8, _ => h8 | .c9, _ => h9
  | .c10, h | .c11, h | .c12, h | .c13, h | .c14, h | .c15, h | .none, h => nomatch h

private def checkC17All : Bool := allC17.all fun c ↦
  ((allC16.any fun y ↦ c.beq y) == !c.beq .none) && ((allJ10.any fun y ↦ c.beq y) == c.lt10) &&
  (c.beq .none || ((C17.ofFin16 c.toFin16).beq c && (C17.ofNat16 c.toNat).beq c)) &&
  (!c.lt10 || ((C17.ofFin10 c.toFin10).beq c && Nat.blt c.toNat 10))

private theorem checkC17All_true : checkC17All = true := rfl

private theorem c17_all_props (c : C17) :
    (((c ∈ allC16 ↔ c ≠ .none) ∧ (c ∈ allJ10 ↔ c.lt10 = true)) ∧
      (c = .none ∨ C17.ofFin16 c.toFin16 = c ∧ C17.ofNat16 c.toNat = c)) ∧
      (c.lt10 = false ∨ C17.ofFin10 c.toFin10 = c ∧ c.toNat < 10) := by
  have hc := (List.all_eq_true.mp checkC17All_true) c (mem_allC17 c)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    C17.beq_iff, Nat.blt_eq] at hc
  have h1 := congrArg (· = true) hc.1.1.1
  have h2 := congrArg (· = true) hc.1.1.2
  simp only [eq_iff_iff, List.any_eq_true, Bool.not_eq_true', C17.beq_iff,
    C17.beq_eq_false_iff, exists_eq_right'] at h1 h2
  exact ⟨⟨⟨h1, h2⟩, hc.1.2⟩, hc.2⟩

private theorem C17.ofFin16_toFin16 {c : C17} (hc : c ≠ .none) : C17.ofFin16 c.toFin16 = c :=
  ((c17_all_props c).1.2.resolve_left hc).1

private theorem C17.ofNat16_toNat {c : C17} (hc : c ≠ .none) : C17.ofNat16 c.toNat = c :=
  ((c17_all_props c).1.2.resolve_left hc).2

private theorem C17.mem_allC16_iff (c : C17) : c ∈ allC16 ↔ c ≠ .none := (c17_all_props c).1.1.1

private theorem C17.mem_allJ10_iff (c : C17) : c ∈ allJ10 ↔ c.lt10 = true := (c17_all_props c).1.1.2

private theorem C17.ofFin10_toFin10 {c : C17} (hc : c.lt10 = true) : C17.ofFin10 c.toFin10 = c :=
  ((c17_all_props c).2.resolve_left (by simp [hc])).1

private theorem C17.toNat_lt_of_lt10 {c : C17} (hc : c.lt10 = true) : c.toNat < 10 :=
  ((c17_all_props c).2.resolve_left (by simp [hc])).2

private structure Row10 where (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : C17)

private def Row10.get (r : Row10) : C17 → C17
  | .c0 => r.x0 | .c1 => r.x1 | .c2 => r.x2 | .c3 => r.x3 | .c4 => r.x4
  | .c5 => r.x5 | .c6 => r.x6 | .c7 => r.x7 | .c8 => r.x8 | _ => r.x9

private def Row10.set (r : Row10) (j v : C17) : Row10 :=
  ⟨cond (j.beq .c0) v r.x0, cond (j.beq .c1) v r.x1, cond (j.beq .c2) v r.x2,
   cond (j.beq .c3) v r.x3, cond (j.beq .c4) v r.x4, cond (j.beq .c5) v r.x5,
   cond (j.beq .c6) v r.x6, cond (j.beq .c7) v r.x7, cond (j.beq .c8) v r.x8,
   cond (!j.beq .c0 && !j.beq .c1 && !j.beq .c2 && !j.beq .c3 && !j.beq .c4 &&
     !j.beq .c5 && !j.beq .c6 && !j.beq .c7 && !j.beq .c8) v r.x9⟩

private def Row10.ofFn (f : Fin 10 → C17) : Row10 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9⟩

private def Row10.beq (a b : Row10) : Bool :=
  a.x0.beq b.x0 && a.x1.beq b.x1 && a.x2.beq b.x2 && a.x3.beq b.x3 && a.x4.beq b.x4 &&
  a.x5.beq b.x5 && a.x6.beq b.x6 && a.x7.beq b.x7 && a.x8.beq b.x8 && a.x9.beq b.x9

private theorem Row10.beq_iff {a b : Row10} : a.beq b = true ↔ a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  simp only [Row10.beq, Bool.and_eq_true, C17.beq_iff, Row10.mk.injEq, and_assoc]

private theorem Row10.get_ofFn (f : Fin 10 → C17) :
    ∀ j : Fin 10, (Row10.ofFn f).get (C17.ofFin10 j) = f j
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  | ⟨_ + 10, hj⟩ => absurd hj (by omega)

private theorem Row10.ext_get {a b : Row10}
    (h : ∀ j : Fin 10, a.get (C17.ofFin10 j) = b.get (C17.ofFin10 j)) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  exact congrArg (Row10.mk a0 a1 a2 a3 a4 a5 a6 a7 a8) (h 9) ▸
    (Row10.mk.injEq ..).mpr ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, rfl⟩

private theorem Row10.get_set (r : Row10) (v : C17) : ∀ {j j' : C17},
    j.lt10 = true → j'.lt10 = true → (r.set j v).get j' = cond (j.beq j') v (r.get j') := by
  intro j j' hj hj'
  match j, hj with
  | .c0, _ | .c1, _ | .c2, _ | .c3, _ | .c4, _ | .c5, _ | .c6, _ | .c7, _ | .c8, _ | .c9, _ =>
    match j', hj' with
    | .c0, _ | .c1, _ | .c2, _ | .c3, _ | .c4, _ | .c5, _ | .c6, _ | .c7, _ | .c8, _ | .c9, _ => rfl
    | .c10, h | .c11, h | .c12, h | .c13, h | .c14, h | .c15, h | .none, h => nomatch h
  | .c10, h | .c11, h | .c12, h | .c13, h | .c14, h | .c15, h | .none, h => nomatch h

private theorem Row10.get_set_eq {r : Row10} {j v : C17} (hj : j.lt10 = true) :
    (r.set j v).get j = v := by rw [Row10.get_set r v hj hj, C17.beq_iff.mpr rfl, Bool.cond_true]

private theorem Row10.get_set_ne {r : Row10} {j j' v : C17} (hj : j.lt10 = true)
    (hj' : j'.lt10 = true) (hne : j' ≠ j) : (r.set j v).get j' = r.get j' := by
  rw [Row10.get_set r v hj hj', C17.beq_eq_false_iff.mpr hne.symm, Bool.cond_false]

private structure Tab16 (α : Type) where
  (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : α)

private def Tab16.get {α : Type} (t : Tab16 α) (d : α) : C17 → α
  | .c0 => t.v0 | .c1 => t.v1 | .c2 => t.v2 | .c3 => t.v3 | .c4 => t.v4 | .c5 => t.v5
  | .c6 => t.v6 | .c7 => t.v7 | .c8 => t.v8 | .c9 => t.v9 | .c10 => t.v10 | .c11 => t.v11
  | .c12 => t.v12 | .c13 => t.v13 | .c14 => t.v14 | .c15 => t.v15 | .none => d

private def Tab16.set {α : Type} (t : Tab16 α) (k : C17) (v : α) : Tab16 α :=
  ⟨cond (k.beq .c0) v t.v0, cond (k.beq .c1) v t.v1, cond (k.beq .c2) v t.v2,
   cond (k.beq .c3) v t.v3, cond (k.beq .c4) v t.v4, cond (k.beq .c5) v t.v5,
   cond (k.beq .c6) v t.v6, cond (k.beq .c7) v t.v7, cond (k.beq .c8) v t.v8,
   cond (k.beq .c9) v t.v9, cond (k.beq .c10) v t.v10, cond (k.beq .c11) v t.v11,
   cond (k.beq .c12) v t.v12, cond (k.beq .c13) v t.v13, cond (k.beq .c14) v t.v14,
   cond (k.beq .c15) v t.v15⟩

private theorem Tab16.get_set {α : Type} (t : Tab16 α) (d : α) (k : C17) (v : α) :
    ∀ k' : C17, (t.set k v).get d k' = cond (k'.beq .none) d (cond (k.beq k') v (t.get d k'))
  | .c0 | .c1 | .c2 | .c3 | .c4 | .c5 | .c6 | .c7 | .c8 | .c9 | .c10 | .c11 => rfl
  | .c12 | .c13 | .c14 | .c15 | .none => rfl

private theorem Tab16.get_set_eq {α : Type} {t : Tab16 α} {d : α} {k : C17} {v : α}
    (hk : k ≠ .none) : (t.set k v).get d k = v := by
  rw [Tab16.get_set, C17.beq_eq_false_iff.mpr hk, C17.beq_iff.mpr rfl, Bool.cond_false,
    Bool.cond_true]

private theorem Tab16.get_set_ne {α : Type} {t : Tab16 α} {d : α} {k k' : C17} {v : α}
    (hne : k' ≠ k) : (t.set k v).get d k' = t.get d k' := by
  rw [Tab16.get_set, C17.beq_eq_false_iff.mpr hne.symm, Bool.cond_false]
  cases hk' : k'.beq .none
  · rfl
  · rw [C17.beq_iff.mp hk']
    rfl

private def emptyRow : Row10 :=
  ⟨.none, .none, .none, .none, .none, .none, .none, .none, .none, .none⟩

private def noneTab : Tab16 C17 := ⟨.none, .none, .none, .none, .none, .none, .none, .none,
  .none, .none, .none, .none, .none, .none, .none, .none⟩

private def falseTab : Tab16 Bool := ⟨false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false⟩

private def emptyNatBkt : Tab16 (List Nat) :=
  ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

private def invRow (r : Row10) : Tab16 C17 :=
  (((((((((noneTab.set r.x0 .c0).set r.x1 .c1).set r.x2 .c2).set r.x3 .c3).set r.x4 .c4).set
    r.x5 .c5).set r.x6 .c6).set r.x7 .c7).set r.x8 .c8).set r.x9 .c9

private theorem invRow_step {f : Fin 10 → Fin 16} {t : Tab16 C17}
    (ht : ∀ c : C17, (t.get .none c).lt10 = true → C17.ofFin16 (f (t.get .none c).toFin10) = c)
    (j₀ : Fin 10) (c : C17)
    (hc : ((t.set (C17.ofFin16 (f j₀)) (C17.ofFin10 j₀)).get .none c).lt10 = true) :
    C17.ofFin16 (f ((t.set (C17.ofFin16 (f j₀)) (C17.ofFin10 j₀)).get .none c).toFin10) = c := by
  by_cases heq : c = C17.ofFin16 (f j₀)
  · subst heq
    rw [Tab16.get_set_eq (C17.ofFin16_ne_none _), C17.toFin10_ofFin10]
  · rw [Tab16.get_set_ne heq] at hc ⊢
    exact ht c hc

private theorem invRow_sound {f : Fin 10 → Fin 16} {c : C17}
    (hc : ((invRow (Row10.ofFn fun j ↦ C17.ofFin16 (f j))).get .none c).lt10 = true) :
    C17.ofFin16 (f ((invRow (Row10.ofFn fun j ↦ C17.ofFin16 (f j))).get .none c).toFin10) = c := by
  dsimp only [invRow, Row10.ofFn] at hc ⊢
  refine invRow_step (invRow_step (invRow_step (invRow_step (invRow_step ?_ 4) 5) 6) 7) 8 |>
    fun h ↦ invRow_step h 9 c hc
  refine invRow_step (invRow_step (invRow_step (invRow_step (fun x hx ↦ ?_) 0) 1) 2) 3
  exact nomatch (match x with
    | .c0 | .c1 | .c2 | .c3 | .c4 | .c5 | .c6 | .c7 | .c8 | .c9 | .c10 | .c11
    | .c12 | .c13 | .c14 | .c15 | .none => rfl : (noneTab.get .none x).lt10 = false).symm.trans hx

private def r0C : Row10 := ⟨.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9⟩

private def r1C6 : Row10 := ⟨.c1, .c0, .c3, .c2, .c5, .c4, .c10, .c11, .c12, .c13⟩

private def r1C8 : Row10 := ⟨.c1, .c0, .c3, .c2, .c5, .c4, .c7, .c6, .c10, .c11⟩

private def r1C10 : Row10 := ⟨.c1, .c0, .c3, .c2, .c5, .c4, .c7, .c6, .c9, .c8⟩

private def r1For : Nat → Row10 | 6 => r1C6 | 8 => r1C8 | _ => r1C10

private inductive PropRes | ok (cur : Row10) (used : Tab16 Bool) | incon | outOfFuel

private def prop2C (r1 : Row10) (r1I : Tab16 C17) :
    UFuel → List (C17 × C17) → Row10 → Tab16 Bool → PropRes
  | .z, [], cur, used | .s _, [], cur, used => .ok cur used
  | .z, _ :: _, _, _ => .outOfFuel
  | .s fuel, (col, val) :: rest, cur, used =>
    let ex := cur.get col
    if !ex.beq .none then
      if ex.beq val then prop2C r1 r1I fuel rest cur used else .incon
    else if val.beq col || val.beq (r1.get col) || used.get false val then .incon
    else
      let cur' := cur.set col val
      let used' := used.set val true
      let rest1 := if val.lt10 then (val, col) :: rest else rest
      let col1 := r1I.get .none val
      let rest2 := if col1.lt10 then (col1, r1.get col) :: rest1 else rest1
      prop2C r1 r1I fuel rest2 cur' used'

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def sharedCntC (u : Tab16 Bool) (r : Row10) : Nat :=
  b2n (u.get false r.x0) + b2n (u.get false r.x1) + b2n (u.get false r.x2) +
  b2n (u.get false r.x3) + b2n (u.get false r.x4) + b2n (u.get false r.x5) +
  b2n (u.get false r.x6) + b2n (u.get false r.x7) + b2n (u.get false r.x8) +
  b2n (u.get false r.x9)

private def orbitTwoK : C17 → Nat
  | .c0 | .c1 | .c2 => 6 | .c3 | .c4 | .c5 | .c6 | .c7 => 8 | .c8 | .c9 => 10 | _ => 0

private def orbitRep : C17 → Row10
  | .c0 => ⟨.c2, .c3, .c0, .c1, .c14, .c15, .c7, .c6, .c13, .c12⟩
  | .c1 => ⟨.c6, .c10, .c7, .c11, .c8, .c12, .c0, .c2, .c4, .c14⟩
  | .c2 => ⟨.c6, .c10, .c7, .c11, .c14, .c15, .c0, .c2, .c9, .c8⟩
  | .c3 => ⟨.c2, .c3, .c0, .c1, .c6, .c7, .c4, .c5, .c12, .c13⟩
  | .c4 => ⟨.c2, .c3, .c0, .c1, .c8, .c10, .c9, .c11, .c4, .c6⟩
  | .c5 => ⟨.c2, .c3, .c0, .c1, .c8, .c10, .c12, .c13, .c4, .c14⟩
  | .c6 => ⟨.c2, .c3, .c0, .c1, .c12, .c13, .c14, .c15, .c9, .c8⟩
  | .c7 => ⟨.c8, .c10, .c9, .c11, .c12, .c13, .c14, .c15, .c0, .c2⟩
  | .c8 => ⟨.c2, .c3, .c0, .c1, .c6, .c7, .c4, .c5, .c10, .c11⟩
  | .c9 => ⟨.c2, .c3, .c0, .c1, .c10, .c11, .c12, .c13, .c14, .c15⟩
  | _ => emptyRow

private def applyWitRow (q : Row10) (sig : Tab16 C17) (r : Row10) : Row10 :=
  ⟨sig.get .none (r.get q.x0), sig.get .none (r.get q.x1), sig.get .none (r.get q.x2),
   sig.get .none (r.get q.x3), sig.get .none (r.get q.x4), sig.get .none (r.get q.x5),
   sig.get .none (r.get q.x6), sig.get .none (r.get q.x7), sig.get .none (r.get q.x8),
   sig.get .none (r.get q.x9)⟩

private def checkWitMetaNat (twoK : Nat) (n : Nat) : Bool :=
  match unpackC17 uf28 n with
  | [oid, sw, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9,
     s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] =>
    let r1 := r1For twoK
    let swap01 := sw.beq .c1
    let q : Row10 := ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩
    let sig : Tab16 C17 := ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩
    let qL := [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9]
    let sL := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
    (orbitTwoK oid == twoK) && oid.lt10 &&
    qL.all C17.lt10 && (sL.all fun c ↦ !c.beq .none) &&
    (allJ10.all fun j ↦ qL.any (·.beq j)) &&
    (allC16.all fun c ↦ sL.any (·.beq c)) &&
    (applyWitRow q sig (if swap01 then r1 else r0C)).beq r0C &&
    (applyWitRow q sig (if swap01 then r0C else r1)).beq r1
  | _ => false

private def checkWitMapsNat (n : Nat) (r : Row10) : Bool :=
  match unpackC17 uf28 n with
  | [oid, _, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9,
     s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] =>
    let q : Row10 := ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩
    let sig : Tab16 C17 := ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩
    (applyWitRow q sig r).beq (orbitRep oid)
  | _ => false

private def witTab6 : Tab16 (Tab16 (List Nat)) :=
  ⟨emptyNatBkt, emptyNatBkt, ⟨[0xfedcba9876543210987654321000, 0xfedbca9786543210978654321000,
   0xfebdca7986543210879654321000, 0xfebadc7698543210769854321000, 0xfebdac7968543210869754321000,
   0xfedbac9768543210968754321000], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
   emptyNatBkt, ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [],
   [0xfedcba9876325410987632541000, 0xfedbca9786325410978632541000, 0xfebdca7986325410879632541000,
   0xfebadc7698325410769832541000, 0xfebdac7968325410869732541000, 0xfedbac9768325410968732541000],
   []⟩, emptyNatBkt, ⟨[], [], [], [], [], [], [], [0xfedcba9876543210987654321001,
   0xfecdba8976543210897654321001, 0xfedcba9876453210987645321001, 0xfecdba8976453210897645321001,
   0xfedcba9876543210987654321002, 0xfe9876dcba453210987654230112], [0xfedbca9786543210978654321001,
   0xfecbda8796543210798654321001, 0xfedbca9786453210978645321001, 0xfecbda8796453210798645321001,
   0xfedbca9786543210978654321002, 0xfe9786dbca453210978654230112], [0xfebdca7986543210879654321001,
   0xfebcda7896543210789654321001, 0xfebdca7986453210879645321001, 0xfebcda7896453210789645321001,
   0xfebdca7986543210879654321002, 0xfe7986bdca453210879654230112], [],
   [0xfedcba9876542310987654231001, 0xfecdba8976542310897654231001, 0xfedcba9876452310987645231001,
   0xfecdba8976452310897645231001, 0xfedcba9876542310987654231002, 0xfe9876dcba452310987654320112],
   [0xfedbca9786542310978654231001, 0xfecbda8796542310798654231001, 0xfedbca9786452310978645231001,
   0xfecbda8796452310798645231001, 0xfedbca9786542310978654231002, 0xfe9786dbca452310978654320112],
   [0xfebdca7986542310879654231001, 0xfebcda7896542310789654231001, 0xfebdca7986452310879645231001,
   0xfebcda7896452310789645231001, 0xfebdca7986542310879654231002, 0xfe7986bdca452310879654320112],
   [0xfedcba9876325410987632541002, 0xfe9876dcba324510987632450112, 0xfedbca9786325410978632541002,
   0xfe9786dbca324510978632450112, 0xfebdca7986325410879632541002, 0xfe7986bdca324510879632450112,
   0xfedcba9876235410987632451002, 0xfe9876dcba234510987632540112, 0xfedbca9786235410978632451002,
   0xfe9786dbca234510978632540112, 0xfebdca7986235410879632451002, 0xfe7986bdca234510879632540112],
   []⟩, ⟨[], [], [], [], [], [], [0xfedcab9867543210986754321001, 0xfecdab8967543210896754321001,
   0xfedcab9867453210986745321001, 0xfecdab8967453210896745321001, 0xfedcab9867543210986754321002,
   0xfe9867dcab453210986754230112], [], [0xfedbac9768543210968754321001,
   0xfecbad8769543210698754321001, 0xfedbac9768453210968745321001, 0xfecbad8769453210698745321001,
   0xfedbac9768543210968754321002, 0xfe9768dbac453210968754230112], [0xfebdac7968543210869754321001,
   0xfebcad7869543210689754321001, 0xfebdac7968453210869745321001, 0xfebcad7869453210689745321001,
   0xfebdac7968543210869754321002, 0xfe7968bdac453210869754230112], [0xfedcab9867542310986754231001,
   0xfecdab8967542310896754231001, 0xfedcab9867452310986745231001, 0xfecdab8967452310896745231001,
   0xfedcab9867542310986754231002, 0xfe9867dcab452310986754320112], [],
   [0xfedbac9768542310968754231001, 0xfecbad8769542310698754231001, 0xfedbac9768452310968745231001,
   0xfecbad8769452310698745231001, 0xfedbac9768542310968754231002, 0xfe9768dbac452310968754320112],
   [0xfebdac7968542310869754231001, 0xfebcad7869542310689754231001, 0xfebdac7968452310869745231001,
   0xfebcad7869452310689745231001, 0xfebdac7968542310869754231002, 0xfe7968bdac452310869754320112],
   [0xfedcab9867325410986732541002, 0xfe9867dcab324510986732450112, 0xfedbac9768325410968732541002,
   0xfe9768dbac324510968732450112, 0xfebdac7968325410869732541002, 0xfe7968bdac324510869732450112,
   0xfedcab9867235410986732451002, 0xfe9867dcab234510986732540112, 0xfedbac9768235410968732451002,
   0xfe9768dbac234510968732540112, 0xfebdac7968235410869732451002, 0xfe7968bdac234510869732540112],
   []⟩, ⟨[], [], [], [], [], [], [0xfedacb9687543210976854321001, 0xfecadb8697543210796854321001,
   0xfedacb9687453210976845321001, 0xfecadb8697453210796845321001, 0xfedacb9687543210976854321002,
   0xfe9687dacb453210976854230112], [0xfedabc9678543210967854321001, 0xfecabd8679543210697854321001,
   0xfedabc9678453210967845321001, 0xfecabd8679453210697845321001, 0xfedabc9678543210967854321002,
   0xfe9678dabc453210967854230112], [], [0xfebadc7698543210769854321001,
   0xfebacd7689543210679854321001, 0xfebadc7698453210769845321001, 0xfebacd7689453210679845321001,
   0xfebadc7698543210769854321002, 0xfe7698badc453210769854230112], [0xfedacb9687542310976854231001,
   0xfecadb8697542310796854231001, 0xfedacb9687452310976845231001, 0xfecadb8697452310796845231001,
   0xfedacb9687542310976854231002, 0xfe9687dacb452310976854320112], [0xfedabc9678542310967854231001,
   0xfecabd8679542310697854231001, 0xfedabc9678452310967845231001, 0xfecabd8679452310697845231001,
   0xfedabc9678542310967854231002, 0xfe9678dabc452310967854320112], [],
   [0xfebadc7698542310769854231001, 0xfebacd7689542310679854231001, 0xfebadc7698452310769845231001,
   0xfebacd7689452310679845231001, 0xfebadc7698542310769854231002, 0xfe7698badc452310769854320112],
   [0xfedacb9687325410976832541002, 0xfe9687dacb324510976832450112, 0xfedabc9678325410967832541002,
   0xfe9678dabc324510967832450112, 0xfebadc7698325410769832541002, 0xfe7698badc324510769832450112,
   0xfedacb9687235410976832451002, 0xfe9687dacb234510976832540112, 0xfedabc9678235410967832451002,
   0xfe9678dabc234510967832540112, 0xfebadc7698235410769832451002, 0xfe7698badc234510769832540112],
   []⟩, ⟨[], [], [], [], [], [], [0xfeadcb6987543210876954321001, 0xfeacdb6897543210786954321001,
   0xfeadcb6987453210876945321001, 0xfeacdb6897453210786945321001, 0xfeadcb6987543210876954321002,
   0xfe6987adcb453210876954230112], [0xfeadbc6978543210867954321001, 0xfeacbd6879543210687954321001,
   0xfeadbc6978453210867945321001, 0xfeacbd6879453210687945321001, 0xfeadbc6978543210867954321002,
   0xfe6978adbc453210867954230112], [0xfeabdc6798543210768954321001, 0xfeabcd6789543210678954321001,
   0xfeabdc6798453210768945321001, 0xfeabcd6789453210678945321001, 0xfeabdc6798543210768954321002,
   0xfe6798abdc453210768954230112], [], [0xfeadcb6987542310876954231001,
   0xfeacdb6897542310786954231001, 0xfeadcb6987452310876945231001, 0xfeacdb6897452310786945231001,
   0xfeadcb6987542310876954231002, 0xfe6987adcb452310876954320112], [0xfeadbc6978542310867954231001,
   0xfeacbd6879542310687954231001, 0xfeadbc6978452310867945231001, 0xfeacbd6879452310687945231001,
   0xfeadbc6978542310867954231002, 0xfe6978adbc452310867954320112], [0xfeabdc6798542310768954231001,
   0xfeabcd6789542310678954231001, 0xfeabdc6798452310768945231001, 0xfeabcd6789452310678945231001,
   0xfeabdc6798542310768954231002, 0xfe6798abdc452310768954320112], [],
   [0xfeadcb6987325410876932541002, 0xfe6987adcb324510876932450112, 0xfeadbc6978325410867932541002,
   0xfe6978adbc324510867932450112, 0xfeabdc6798325410768932541002, 0xfe6798abdc324510768932450112,
   0xfeadcb6987235410876932451002, 0xfe6987adcb234510876932540112, 0xfeadbc6978235410867932451002,
   0xfe6978adbc234510867932540112, 0xfeabdc6798235410768932451002, 0xfe6798abdc234510768932540112],
   []⟩, emptyNatBkt, emptyNatBkt, emptyNatBkt, emptyNatBkt, ⟨[], [], [], [],
   [0xfedcba9876321054987610543200, 0xfedbca9786321054978610543200, 0xfebdca7986321054879610543200,
   0xfebadc7698321054769810543200, 0xfebdac7968321054869710543200, 0xfedbac9768321054968710543200],
   [0xfedcba9876231054987610453200, 0xfedbca9786231054978610453200, 0xfebdca7986231054879610453200,
   0xfebadc7698231054769810453200, 0xfebdac7968231054869710453200, 0xfedbac9768231054968710453200],
   [0xfedcba9876321054987610543202, 0xfe9876dcba321045987610452312, 0xfedbca9786321054978610543202,
   0xfe9786dbca321045978610452312, 0xfebdca7986321054879610543202, 0xfe7986bdca321045879610452312,
   0xfedcba9876231054987610453202, 0xfe9876dcba231045987610542312, 0xfedbca9786231054978610453202,
   0xfe9786dbca231045978610542312, 0xfebdca7986231054879610453202, 0xfe7986bdca231045879610542312],
   [0xfedcab9867321054986710543202, 0xfe9867dcab321045986710452312, 0xfedbac9768321054968710543202,
   0xfe9768dbac321045968710452312, 0xfebdac7968321054869710543202, 0xfe7968bdac321045869710452312,
   0xfedcab9867231054986710453202, 0xfe9867dcab231045986710542312, 0xfedbac9768231054968710453202,
   0xfe9768dbac231045968710542312, 0xfebdac7968231054869710453202, 0xfe7968bdac231045869710542312],
   [0xfedacb9687321054976810543202, 0xfe9687dacb321045976810452312, 0xfedabc9678321054967810543202,
   0xfe9678dabc321045967810452312, 0xfebadc7698321054769810543202, 0xfe7698badc321045769810452312,
   0xfedacb9687231054976810453202, 0xfe9687dacb231045976810542312, 0xfedabc9678231054967810453202,
   0xfe9678dabc231045967810542312, 0xfebadc7698231054769810453202, 0xfe7698badc231045769810542312],
   [0xfeadcb6987321054876910543202, 0xfe6987adcb321045876910452312, 0xfeadbc6978321054867910543202,
   0xfe6978adbc321045867910452312, 0xfeabdc6798321054768910543202, 0xfe6798abdc321045768910452312,
   0xfeadcb6987231054876910453202, 0xfe6987adcb231045876910542312, 0xfeadbc6978231054867910453202,
   0xfe6978adbc231045867910542312, 0xfeabdc6798231054768910453202, 0xfe6798abdc231045768910542312],
   [0xfedcba9876320154987610542302, 0xfe9876dcba320145987610453212, 0xfedbca9786320154978610542302,
   0xfe9786dbca320145978610453212, 0xfebdca7986320154879610542302, 0xfe7986bdca320145879610453212,
   0xfedcba9876230154987610452302, 0xfe9876dcba230145987610543212, 0xfedbca9786230154978610452302,
   0xfe9786dbca230145978610543212, 0xfebdca7986230154879610452302, 0xfe7986bdca230145879610543212],
   [0xfedcab9867320154986710542302, 0xfe9867dcab320145986710453212, 0xfedbac9768320154968710542302,
   0xfe9768dbac320145968710453212, 0xfebdac7968320154869710542302, 0xfe7968bdac320145869710453212,
   0xfedcab9867230154986710452302, 0xfe9867dcab230145986710543212, 0xfedbac9768230154968710452302,
   0xfe9768dbac230145968710543212, 0xfebdac7968230154869710452302, 0xfe7968bdac230145869710543212],
   [0xfedacb9687320154976810542302, 0xfe9687dacb320145976810453212, 0xfedabc9678320154967810542302,
   0xfe9678dabc320145967810453212, 0xfebadc7698320154769810542302, 0xfe7698badc320145769810453212,
   0xfedacb9687230154976810452302, 0xfe9687dacb230145976810543212, 0xfedabc9678230154967810452302,
   0xfe9678dabc230145967810543212, 0xfebadc7698230154769810452302, 0xfe7698badc230145769810543212],
   [0xfeadcb6987320154876910542302, 0xfe6987adcb320145876910453212, 0xfeadbc6978320154867910542302,
   0xfe6978adbc320145867910453212, 0xfeabdc6798320154768910542302, 0xfe6798abdc320145768910453212,
   0xfeadcb6987230154876910452302, 0xfe6987adcb230145876910543212, 0xfeadbc6978230154867910452302,
   0xfe6978adbc230145867910543212, 0xfeabdc6798230154768910452302, 0xfe6798abdc230145768910543212],
   [], []⟩, emptyNatBkt⟩

private def witTab8 : Tab16 (Tab16 (List Nat)) :=
  ⟨emptyNatBkt, emptyNatBkt, ⟨[0xfedcba9876543210987654321003, 0xfedcba9867543210986754321003,
   0xfedcba9876543210987654321004, 0xfedcba9867543210986754321004, 0xfedcba9876543210987654321005,
   0xfedcab8976543210897654321004, 0xfedcab8967543210896754321004, 0xfedcab8976543210897654321005,
   0xfedcba9876453210987645321004, 0xfedcba9867453210986745321004, 0xfedcba9876453210987645321005,
   0xfedcab8976453210897645321004, 0xfedcab8967453210896745321004, 0xfedcab8976453210897645321005,
   0xfedcba9854763210985476321005, 0xfedcab8954763210895476321005, 0xfedcba9845763210985467321005,
   0xfedcab8945763210895467321005, 0xfedcba9876543210987654321006, 0xfedc98ba67453201987654231016],
   [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩, emptyNatBkt, ⟨[], [], [], [], [],
   [], [0xfedcba9876325410987632541003], [0xfedcba9867325410986732541003],
   [0xfedcba9876325410987632541004, 0xfedcba9867325410986732541004, 0xfedcba9876325410987632541005],
   [0xfedcab8976325410897632541004, 0xfedcab8967325410896732541004, 0xfedcab8976325410897632541005],
   [0xfedcba9876324510987623541004, 0xfedcba9867324510986723541004, 0xfedcba9876324510987623541005],
   [0xfedcab8976324510897623541004, 0xfedcab8967324510896723541004, 0xfedcab8976324510897623541005],
   [0xfedcba9854327610983276541005, 0xfedcab8954327610893276541005, 0xfedcba9845327610983267541005,
   0xfedcab8945327610893267541005, 0xfedcba9876325410987632541006, 0xfedc98ba67324501987632451016],
   [], [], []⟩, emptyNatBkt, ⟨[], [], [], [], [0xfedcba9832765410985432761003],
   [0xfedcba9832675410984532761003], [], [], [0xfedcba9832765410985432761004,
   0xfedcba9832675410984532761004, 0xfedcba9832765410985432761005], [0xfedcab8932765410895432761004,
   0xfedcab8932675410894532761004, 0xfedcab8932765410895432761005], [0xfedcba9832764510985423761004,
   0xfedcba9832674510984523761004, 0xfedcba9832764510985423761005], [0xfedcab8932764510895423761004,
   0xfedcab8932674510894523761004, 0xfedcab8932764510895423761005], [0xfedcba9832547610983254761005,
   0xfedcab8932547610893254761005, 0xfedcba9832457610983245761005, 0xfedcab8932457610893245761005,
   0xfedcba9832765410985432761006, 0xfedc98ba32674501985432671016], [], [], []⟩, emptyNatBkt, ⟨[],
   [], [], [], [0xfedcba9876321054987610543204, 0xfedcba9867321054986710543204,
   0xfedcba9876321054987610543205], [0xfedcba9876231054987610453204, 0xfedcba9867231054986710453204,
   0xfedcba9876231054987610453205], [0xfedcba9832761054985410763204, 0xfedcba9832671054984510763204,
   0xfedcba9832761054985410763205], [0xfedcba9823761054985410673204, 0xfedcba9823671054984510673204,
   0xfedcba9823761054985410673205], [], [0xfedcba9832107654983210765404,
   0xfedcba9823107654983210675404, 0xfedcba9876543210987654321007], [],
   [0xfedcba9832106754982310765404, 0xfedcba9823106754982310675404, 0xfedcba9876542310987654231007],
   [0xfedcba9832107654983210765405, 0xfedcba9823107654983210675405, 0xfedcba9876325410987632541007,
   0xfedcba9876235410987632451007, 0xfedcba9832765410985432761007, 0xfedcba9823765410985432671007],
   [], [], []⟩, ⟨[], [], [], [], [0xfedcab8976321054897610543204, 0xfedcab8967321054896710543204,
   0xfedcab8976321054897610543205], [0xfedcab8976231054897610453204, 0xfedcab8967231054896710453204,
   0xfedcab8976231054897610453205], [0xfedcab8932761054895410763204, 0xfedcab8932671054894510763204,
   0xfedcab8932761054895410763205], [0xfedcab8923761054895410673204, 0xfedcab8923671054894510673204,
   0xfedcab8923761054895410673205], [0xfedcab8932107654893210765404, 0xfedcab8923107654893210675404,
   0xfedcab8976543210897654321007], [], [0xfedcab8932106754892310765404,
   0xfedcab8923106754892310675404, 0xfedcab8976542310897654231007], [],
   [0xfedcab8932107654893210765405, 0xfedcab8923107654893210675405, 0xfedcab8976325410897632541007,
   0xfedcab8976235410897632451007, 0xfedcab8932765410895432761007, 0xfedcab8923765410895432671007],
   [], [], []⟩, emptyNatBkt, emptyNatBkt, ⟨[], [], [], [], [0xfedcba9854321076981076543205,
   0xfedcab8954321076891076543205, 0xfedcba9845321076981067543205, 0xfedcab8945321076891067543205,
   0xfedcba9876321054987610543206, 0xfedc98ba67320145987610453216], [0xfedcba9854231076981076453205,
   0xfedcab8954231076891076453205, 0xfedcba9845231076981067453205, 0xfedcab8945231076891067453205,
   0xfedcba9876231054987610453206, 0xfedc98ba67230145987610543216], [0xfedcba9832541076981054763205,
   0xfedcab8932541076891054763205, 0xfedcba9832451076981045763205, 0xfedcab8932451076891045763205,
   0xfedcba9832761054985410763206, 0xfedc98ba32670145985410673216], [0xfedcba9823541076981054673205,
   0xfedcab8923541076891054673205, 0xfedcba9823451076981045673205, 0xfedcab8923451076891045673205,
   0xfedcba9823761054985410673206, 0xfedc98ba23670145985410763216], [0xfedcba9832105476981032765405,
   0xfedcba9823105476981032675405, 0xfedcba9876321054987610543207, 0xfedcba9876231054987610453207,
   0xfedcba9832761054985410763207, 0xfedcba9823761054985410673207], [0xfedcab8932105476891032765405,
   0xfedcab8923105476891032675405, 0xfedcab8976321054897610543207, 0xfedcab8976231054897610453207,
   0xfedcab8932761054895410763207, 0xfedcab8923761054895410673207], [0xfedcba9832104576981023765405,
   0xfedcba9823104576981023675405, 0xfedcba9876320154987610542307, 0xfedcba9876230154987610452307,
   0xfedcba9832760154985410762307, 0xfedcba9823760154985410672307], [0xfedcab8932104576891023765405,
   0xfedcab8923104576891023675405, 0xfedcab8976320154897610542307, 0xfedcab8976230154897610452307,
   0xfedcab8932760154895410762307, 0xfedcab8923760154895410672307], [], [],
   [0xfedcba9832107654983210765406, 0xfedc98ba32016745983210675416, 0xfedcba9823107654983210675406,
   0xfedc98ba23016745983210765416, 0xfedcba9832107654983210765407, 0xfedcba9823107654983210675407,
   0xfedcab8932107654893210765407, 0xfedcab8923107654893210675407, 0xfedcba9832017654983210764507,
   0xfedcba9823017654983210674507, 0xfedcab8932017654893210764507, 0xfedcab8923017654893210674507],
   []⟩, emptyNatBkt, emptyNatBkt, emptyNatBkt⟩

private def witTab10 : Tab16 (Tab16 (List Nat)) :=
  ⟨emptyNatBkt, emptyNatBkt, ⟨[0xfedcba9876543210987654321008, 0xfedcba9867543210986754321008,
   0xfedcba7698543210769854321008, 0xfedcba6798543210768954321008, 0xfedcba7654983210549876321008,
   0xfedcba6754983210548976321008, 0xfedcba9876543210987654321009], [], [], [], [], [], [], [], [],
   [], [], [], [], [], [], []⟩, emptyNatBkt, ⟨[], [], [], [], [], [],
   [0xfedcba9876325410987632541008], [0xfedcba9867325410986732541008],
   [0xfedcba7698325410769832541008], [0xfedcba6798325410768932541008],
   [0xfedcba7654329810329876541008, 0xfedcba6754329810328976541008, 0xfedcba9876325410987632541009],
   [], [], [], [], []⟩, emptyNatBkt, ⟨[], [], [], [], [0xfedcba9832765410985432761008],
   [0xfedcba9832675410984532761008], [], [], [0xfedcba7632985410549832761008],
   [0xfedcba6732985410548932761008], [0xfedcba7632549810329854761008,
   0xfedcba6732549810328954761008, 0xfedcba9832765410985432761009], [], [], [], [], []⟩,
   emptyNatBkt, ⟨[], [], [], [], [0xfedcba3298765410765432981008], [0xfedcba3298675410764532981008],
   [0xfedcba3276985410547632981008], [0xfedcba3267985410546732981008], [], [],
   [0xfedcba3276549810327654981008, 0xfedcba3267549810326754981008, 0xfedcba3298765410765432981009],
   [], [], [], [], []⟩, emptyNatBkt, ⟨[], [], [], [], [0xfedcba7654321098109876543208,
   0xfedcba6754321098108976543208, 0xfedcba9876321054987610543209], [0xfedcba7654231098109876453208,
   0xfedcba6754231098108976453208, 0xfedcba9876231054987610453209], [0xfedcba7632541098109854763208,
   0xfedcba6732541098108954763208, 0xfedcba9832761054985410763209], [0xfedcba7623541098109854673208,
   0xfedcba6723541098108954673208, 0xfedcba9823761054985410673209], [0xfedcba3276541098107654983208,
   0xfedcba3267541098106754983208, 0xfedcba3298761054765410983209], [0xfedcba2376541098107654893208,
   0xfedcba2367541098106754893208, 0xfedcba2398761054765410893209], [], [],
   [0xfedcba9832107654983210765409, 0xfedcba9823107654983210675409, 0xfedcba3298107654763210985409,
   0xfedcba2398107654763210895409, 0xfedcba3210987654543210987609, 0xfedcba2310987654543210897609],
   [], [], []⟩, emptyNatBkt, emptyNatBkt, emptyNatBkt, emptyNatBkt, emptyNatBkt⟩

private def checkWitMetaRange (twoK : Nat) (tab : Tab16 (Tab16 (List Nat)))
    (xs : List C17) : Bool :=
  xs.all fun x0 ↦ allC16.all fun x2 ↦
    ((tab.get emptyNatBkt x0).get [] x2).all (checkWitMetaNat twoK)

private def dfsRow2 (twoK minU : Nat) (r1 : Row10) (r1I : Tab16 C17)
    (tab : Tab16 (Tab16 (List Nat))) : List C17 → Row10 → Tab16 Bool → Nat → Bool
  | [], cur, used, _ =>
    if Nat.ble (sharedCntC used r0C) twoK && Nat.ble (sharedCntC used r1) twoK then
      let bkt := (tab.get emptyNatBkt cur.x0).get [] cur.x2
      bkt.any fun w ↦ checkWitMapsNat w cur
    else true
  | j :: js, cur, used, nextU =>
    if j.beq .c2 && Nat.ble cur.x1.toNat cur.x0.toNat then true
    else if !(cur.get j).beq .none then
      dfsRow2 twoK minU r1 r1I tab js cur used nextU
    else
      let cands := (allC16.filter fun c ↦ Nat.blt c.toNat minU) ++
        (if Nat.blt nextU 16 then [C17.ofNat16 nextU] else [])
      cands.all fun c ↦
        if c.beq j || c.beq (r1.get j) || used.get false c then true
        else
          match prop2C r1 r1I uf16 [(j, c)] cur used with
          | .outOfFuel => false | .incon => true | .ok cur' used' =>
            dfsRow2 twoK minU r1 r1I tab js cur' used'
              (if c.toNat == nextU then nextU + 1 else nextU)

private def dfsRow2Range (twoK minU : Nat) (r1 : Row10) (tab : Tab16 (Tab16 (List Nat)))
    (c0s : List C17) : Bool :=
  let r1I := invRow r1
  c0s.all fun c ↦
    if c.beq .c0 || c.beq r1.x0 then true
    else
      match prop2C r1 r1I uf16 [(.c0, c)] emptyRow falseTab with
      | .outOfFuel => false | .incon => true | .ok cur' used' =>
        dfsRow2 twoK minU r1 r1I tab allJ10.tail cur' used'
          (if c.toNat == minU then minU + 1 else minU)

private theorem meta6a_ok :
    checkWitMetaRange 6 witTab6 [.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7] = true := rfl

private theorem meta6b_ok :
    checkWitMetaRange 6 witTab6 [.c8, .c9, .c10, .c11, .c12, .c13, .c14, .c15] = true := rfl

private theorem meta8_ok : checkWitMetaRange 8 witTab8 allC16 = true := rfl

private theorem meta10_ok : checkWitMetaRange 10 witTab10 allC16 = true := rfl

private theorem row2_6_ok : dfsRow2Range 6 14 r1C6 witTab6
    [.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9, .c10, .c11, .c12, .c13, .c14] = true := rfl

private theorem row2_8_ok : dfsRow2Range 8 12 r1C8 witTab8
    [.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9, .c10, .c11, .c12] = true := rfl

private theorem row2_10_ok : dfsRow2Range 10 10 r1C10 witTab10
    [.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9, .c10] = true := rfl

/-! ### Row-intersection invariance, tail canonicalization, and DFS soundness -/

private def rowInter (M : Matrix (Fin 10) (Fin 10) (Fin 16)) (i₁ i₂ : Fin 10) : ℕ :=
  (Finset.univ.image (M i₁) ∩ Finset.univ.image (M i₂)).card

private theorem rowInter_submatrix (M : Matrix (Fin 10) (Fin 10) (Fin 16))
    (p q : Equiv.Perm (Fin 10)) (i₁ i₂ : Fin 10) :
    rowInter (M.submatrix p q) i₁ i₂ = rowInter M (p i₁) (p i₂) := by
  dsimp [rowInter]
  have himg : ∀ i : Fin 10, Finset.univ.image ((M.submatrix p q) i) =
      Finset.univ.image (M (p i)) := fun i ↦ by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Matrix.submatrix_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨q j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨q.symm j, by simp [hj]⟩⟩
  rw [himg i₁, himg i₂]

private theorem rowInter_map (M : Matrix (Fin 10) (Fin 10) (Fin 16))
    (σ : Equiv.Perm (Fin 16)) (i₁ i₂ : Fin 10) :
    rowInter (M.map σ) i₁ i₂ = rowInter M i₁ i₂ := by
  dsimp [rowInter]
  have himg : (Finset.univ.image ((M.map σ) i₁) ∩ Finset.univ.image ((M.map σ) i₂)) =
      (Finset.univ.image (M i₁) ∩ Finset.univ.image (M i₂)).image σ := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Matrix.map_apply]
    exact ⟨fun ⟨⟨j₁, h₁⟩, ⟨j₂, h₂⟩⟩ ↦
        ⟨M i₁ j₁, ⟨⟨j₁, rfl⟩, ⟨j₂, σ.injective (h₂.trans h₁.symm)⟩⟩, h₁⟩,
      fun ⟨d, ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩, hd⟩ ↦
        ⟨⟨j₁, (congrArg σ hj₁).trans hd⟩, ⟨j₂, (congrArg σ hj₂).trans hd⟩⟩⟩
  rw [himg, Finset.card_image_of_injective _ σ.injective]

private theorem prop2C_sound {twoK n : ℕ} (htwoK : twoK = 6 ∨ twoK = 8 ∨ twoK = 10)
    {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hM : M.IsIntercalate)
    (hr0 : ∀ j : Fin 10, (M 0 j).val = j.val)
    (hr1 : ∀ j : Fin 10, C17.ofFin16 (M 1 j) = (r1For twoK).get (C17.ofFin10 j))
    (fuel : UFuel) (q : List (C17 × C17)) (cur : Row10) (used : Tab16 Bool)
    (hcur : ∀ j : C17, j.lt10 = true →
      cur.get j = .none ∨ cur.get j = C17.ofFin16 (M 2 j.toFin10))
    (hused : ∀ c : C17, c ≠ .none →
      (used.get false c = true ↔ ∃ j : C17, j.lt10 = true ∧ cur.get j = c))
    (hprev : ∀ j : Fin 10, j.val < n + 1 →
      cur.get (C17.ofFin10 j) ≠ .none ∨ (C17.ofFin10 j, C17.ofFin16 (M 2 j)) ∈ q)
    (hafter : ∀ j : Fin 10, n + 1 ≤ j.val → cur.get (C17.ofFin10 j) ≠ .none →
      (cur.get (C17.ofFin10 j)).toNat < 20 - twoK)
    (hq : ∀ p ∈ q, p.1.lt10 = true ∧ p.2 = C17.ofFin16 (M 2 p.1.toFin10) ∧
      (n + 1 ≤ p.1.toFin10.val → p.2.toNat < 20 - twoK)) :
    prop2C (r1For twoK) (invRow (r1For twoK)) fuel q cur used ≠ .incon ∧
      ∀ cur' used',
        prop2C (r1For twoK) (invRow (r1For twoK)) fuel q cur used = .ok cur' used' →
        (∀ j : C17, j.lt10 = true →
          cur'.get j = .none ∨ cur'.get j = C17.ofFin16 (M 2 j.toFin10)) ∧
        (∀ c : C17, c ≠ .none →
          (used'.get false c = true ↔ ∃ j : C17, j.lt10 = true ∧ cur'.get j = c)) ∧
        (∀ j : Fin 10, j.val < n + 1 → cur'.get (C17.ofFin10 j) = C17.ofFin16 (M 2 j)) ∧
        (∀ j : Fin 10, n + 1 ≤ j.val → cur'.get (C17.ofFin10 j) ≠ .none →
          (cur'.get (C17.ofFin10 j)).toNat < 20 - twoK) := by
  have hr1_ofFn : Row10.ofFn (fun j ↦ C17.ofFin16 (M 1 j)) = r1For twoK :=
    Row10.ext_get fun j ↦ by rw [Row10.get_ofFn, hr1]
  have hr1_lt : ∀ col : C17, col.lt10 = true → ((r1For twoK).get col).toNat < 20 - twoK := by
    have hc : ([6, 8, 10] : List Nat).all (fun tk ↦
        allJ10.all fun col ↦ Nat.blt ((r1For tk).get col).toNat (20 - tk)) = true := rfl
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      C17.mem_allJ10_iff, Nat.blt_eq] at hc
    exact fun col hcol ↦ hc twoK htwoK col hcol
  induction fuel generalizing q cur used with
  | z =>
    cases q with
    | nil =>
      exact ⟨PropRes.noConfusion, fun _ _ h ↦ (PropRes.ok.inj h).1 ▸ (PropRes.ok.inj h).2 ▸
        ⟨hcur, hused, fun j hj ↦ ((hcur _ (C17.lt10_ofFin10 j)).resolve_left
          ((hprev j hj).resolve_right List.not_mem_nil)).trans (by rw [C17.toFin10_ofFin10]),
        hafter⟩⟩
    | cons _ _ => exact ⟨PropRes.noConfusion, fun _ _ h ↦ PropRes.noConfusion h⟩
  | s fuel ih =>
    cases q with
    | nil =>
      exact ⟨PropRes.noConfusion, fun _ _ h ↦ (PropRes.ok.inj h).1 ▸ (PropRes.ok.inj h).2 ▸
        ⟨hcur, hused, fun j hj ↦ ((hcur _ (C17.lt10_ofFin10 j)).resolve_left
          ((hprev j hj).resolve_right List.not_mem_nil)).trans (by rw [C17.toFin10_ofFin10]),
        hafter⟩⟩
    | cons hd rest =>
      rcases hd with ⟨col, val⟩
      rcases hq (col, val) List.mem_cons_self with ⟨hcol_lt, hval_eq, hval_aft⟩
      change col.lt10 = true at hcol_lt
      change val = C17.ofFin16 (M 2 col.toFin10) at hval_eq
      change n + 1 ≤ col.toFin10.val → val.toNat < 20 - twoK at hval_aft
      dsimp only [prop2C]
      by_cases hex_none : (cur.get col).beq .none = true
      · rw [hex_none]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcur_col : cur.get col = .none := C17.beq_iff.mp hex_none
        have hne_col : val.beq col = false := C17.beq_eq_false_iff.mpr fun heq ↦ by
          have hm : M 2 col.toFin10 = M 0 col.toFin10 := Fin.ext (by
            have h1 := congrArg C17.toNat (hval_eq.symm.trans heq)
            have h2 : (C17.ofFin10 col.toFin10).toNat = col.toFin10.val := by
              rw [← C17.ofFin16_coe10, C17.toNat_ofFin16]
            rw [C17.toNat_ofFin16] at h1
            rw [C17.ofFin10_toFin10 hcol_lt] at h2
            rw [hr0]
            omega)
          exact nomatch hM.inj_col col.toFin10 hm
        have hne_r1 : val.beq ((r1For twoK).get col) = false :=
          C17.beq_eq_false_iff.mpr fun heq ↦ by
            have h1 : C17.ofFin16 (M 2 col.toFin10) = C17.ofFin16 (M 1 col.toFin10) := by
              rw [← hval_eq, heq, hr1, C17.ofFin10_toFin10 hcol_lt]
            have hm : M 2 col.toFin10 = M 1 col.toFin10 := by
              simpa [C17.toFin16_ofFin16] using congrArg C17.toFin16 h1
            exact nomatch hM.inj_col col.toFin10 hm
        have hv_ne : val ≠ .none := hval_eq ▸ C17.ofFin16_ne_none _
        have hnot_used : used.get false val = false := Bool.eq_false_iff.mpr fun hu ↦ by
          obtain ⟨j', hj'_lt, hj'_eq⟩ := (hused val hv_ne).mp hu
          rcases hcur j' hj'_lt with hj'_none | hj'_tgt
          · exact hv_ne (hj'_eq ▸ hj'_none)
          · have hm_eq : M 2 j'.toFin10 = M 2 col.toFin10 := by
              simpa [C17.toFin16_ofFin16] using
                congrArg C17.toFin16 (hj'_tgt.symm.trans (hj'_eq.trans hval_eq))
            have hj'_col : j' = col := by
              rw [← C17.ofFin10_toFin10 hj'_lt, ← C17.ofFin10_toFin10 hcol_lt, hM.inj_row 2 hm_eq]
            exact hv_ne ((hj'_col ▸ hj'_eq).symm.trans hcur_col)
        rw [hne_col, hne_r1, hnot_used]
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        let cur' := cur.set col val
        let used' := used.set val true
        let rest1 := if val.lt10 then (val, col) :: rest else rest
        let col1 := (invRow (r1For twoK)).get .none val
        let rest2 := if col1.lt10 then (col1, (r1For twoK).get col) :: rest1 else rest1
        have hcur' : ∀ j : C17, j.lt10 = true →
            cur'.get j = .none ∨ cur'.get j = C17.ofFin16 (M 2 j.toFin10) := fun j hj ↦
          if hjc : j = col then Or.inr (hjc ▸ (Row10.get_set_eq hcol_lt).trans hval_eq)
          else (Row10.get_set_ne hcol_lt hj hjc).symm ▸ hcur j hj
        have hused' : ∀ c : C17, c ≠ .none →
            (used'.get false c = true ↔ ∃ j : C17, j.lt10 = true ∧ cur'.get j = c) := fun c hc ↦ by
          by_cases hcv : c = val
          · rw [hcv, Tab16.get_set_eq hv_ne]
            exact ⟨fun _ ↦ ⟨col, hcol_lt, Row10.get_set_eq hcol_lt⟩, fun _ ↦ rfl⟩
          · rw [Tab16.get_set_ne hcv, hused c hc]
            exact ⟨fun ⟨j, hj, hjc⟩ ↦ ⟨j, hj, (Row10.get_set_ne hcol_lt hj fun h ↦
                hc (hjc.symm.trans (h ▸ hcur_col))).trans hjc⟩,
              fun ⟨j, hj, hjc⟩ ↦ ⟨j, hj, (Row10.get_set_ne hcol_lt hj fun h ↦
                hcv (hjc.symm.trans (h ▸ Row10.get_set_eq hcol_lt))) ▸ hjc⟩⟩
        have hite : ∀ {p : C17 × C17} (b : Bool) (x : C17 × C17) (l : List (C17 × C17)),
            p ∈ l → p ∈ (if b then x :: l else l)
          | _, false, _, _, h => h | _, true, _, _, h => List.mem_cons_of_mem _ h
        have hsub_rest : ∀ p ∈ rest, p ∈ rest2 := fun _ hp ↦ hite _ _ _ (hite _ _ _ hp)
        have hprev' : ∀ j : Fin 10, j.val < n + 1 → cur'.get (C17.ofFin10 j) ≠ .none ∨
            (C17.ofFin10 j, C17.ofFin16 (M 2 j)) ∈ rest2 := fun j hj ↦
          (hprev j hj).elim
            (fun hne ↦ Or.inl (if hjc : C17.ofFin10 j = col then
              fun h0 ↦ hv_ne ((Row10.get_set_eq hcol_lt).symm.trans (hjc ▸ h0))
            else fun h0 ↦ hne ((Row10.get_set_ne hcol_lt (C17.lt10_ofFin10 j) hjc).symm.trans h0)))
            (fun hmem ↦ (List.mem_cons.mp hmem).elim
              (fun heq ↦ Or.inl fun h0 ↦
                hv_ne ((Row10.get_set_eq hcol_lt).symm.trans ((Prod.mk.inj heq).1 ▸ h0)))
              (fun htl ↦ Or.inr (hsub_rest _ htl)))
        have hafter' : ∀ j : Fin 10, n + 1 ≤ j.val → cur'.get (C17.ofFin10 j) ≠ .none →
            (cur'.get (C17.ofFin10 j)).toNat < 20 - twoK := fun j hj hne ↦ by
          by_cases hjc : C17.ofFin10 j = col
          · rw [hjc, Row10.get_set_eq hcol_lt]
            exact hval_aft (by rwa [← hjc, C17.toFin10_ofFin10])
          · rw [Row10.get_set_ne hcol_lt (C17.lt10_ofFin10 j) hjc] at hne ⊢
            exact hafter j hj hne
        have hq' : ∀ p ∈ rest2, p.1.lt10 = true ∧ p.2 = C17.ofFin16 (M 2 p.1.toFin10) ∧
            (n + 1 ≤ p.1.toFin10.val → p.2.toNat < 20 - twoK) := by
          have hq1 : ∀ p ∈ rest1, p.1.lt10 = true ∧ p.2 = C17.ofFin16 (M 2 p.1.toFin10) ∧
              (n + 1 ≤ p.1.toFin10.val → p.2.toNat < 20 - twoK) := by
            intro p hp
            dsimp only [rest1] at hp
            cases hv1 : val.lt10
            · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at hp
              exact hq p (List.mem_cons_of_mem _ hp)
            · simp only [hv1, ↓reduceIte] at hp
              rcases List.mem_cons.mp hp with rfl | htl
              · refine ⟨hv1, ?_, fun _ ↦ lt_of_lt_of_le (C17.toNat_lt_of_lt10 hcol_lt) (by omega)⟩
                change col = C17.ofFin16 (M 2 val.toFin10)
                have hm0 : M 2 col.toFin10 = M 0 val.toFin10 := Fin.ext (by
                  rw [hr0]
                  exact (hval_eq ▸ C17.toFin10_ofFin16 (hval_eq ▸ hv1)).symm)
                rw [← C17.ofFin10_toFin10 hcol_lt, ← C17.ofFin16_coe10]
                exact congrArg C17.ofFin16 (Fin.ext (by rw [hM.intercalate hm0, hr0]))
              · exact hq p (List.mem_cons_of_mem _ htl)
          intro p hp
          dsimp only [rest2] at hp
          cases hc1 : col1.lt10
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hp
            exact hq1 p hp
          · simp only [hc1, ↓reduceIte] at hp
            rcases List.mem_cons.mp hp with rfl | htl
            · refine ⟨hc1, ?_, fun _ ↦ hr1_lt col hcol_lt⟩
              change (r1For twoK).get col = C17.ofFin16 (M 2 col1.toFin10)
              have hinv_eq : C17.ofFin16 (M 1 col1.toFin10) = val := by
                dsimp only [col1] at hc1 ⊢
                rw [← hr1_ofFn] at hc1 ⊢
                exact invRow_sound hc1
              have hm1 : M 2 col.toFin10 = M 1 col1.toFin10 := by
                simpa [C17.toFin16_ofFin16] using
                  congrArg C17.toFin16 (hval_eq.symm.trans hinv_eq.symm)
              rw [← C17.ofFin10_toFin10 hcol_lt, ← hr1, hM.intercalate hm1]
            · exact hq1 p htl
        exact ih rest2 cur' used' hcur' hused' hprev' hafter' hq'
      · have hex_f : (cur.get col).beq .none = false := Bool.eq_false_iff.mpr hex_none
        have hcur_ne : cur.get col ≠ .none := C17.beq_eq_false_iff.mp hex_f
        have hcur_eq : cur.get col = val :=
          ((hcur col hcol_lt).resolve_left hcur_ne).trans hval_eq.symm
        rw [hex_f, C17.beq_iff.mpr hcur_eq]
        simp only [Bool.not_false, ↓reduceIte]
        exact ih rest cur used hcur hused (fun j hj ↦ (hprev j hj).elim Or.inl fun hmem ↦
          (List.mem_cons.mp hmem).elim (fun heq ↦ Or.inl ((Prod.mk.inj heq).1 ▸ hcur_ne)) Or.inr)
          hafter (fun p hp ↦ hq p (List.mem_cons_of_mem _ hp))

private theorem sum_fin10 (h : Fin 10 → ℕ) :
    Finset.univ.sum h = h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
  have hu : (Finset.univ : Finset (Fin 10)) = (List.finRange 10).toFinset :=
    Finset.ext fun x ↦ by simp
  have hl : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  rw [hu, List.sum_toFinset _ (List.nodup_finRange 10), hl]
  dsimp only [List.map, List.sum_cons, List.sum_nil]
  omega

private theorem sharedCntC_eq_rowInter {M : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hM : M.IsIntercalate) {used : Tab16 Bool}
    (hused : ∀ c : C17, c ≠ .none →
      (used.get false c = true ↔ ∃ j : Fin 10, C17.ofFin16 (M 2 j) = c)) (i : Fin 10) :
    sharedCntC used (Row10.ofFn fun j ↦ C17.ofFin16 (M i j)) = rowInter M 2 i := by
  dsimp [rowInter]
  have hbij : (Finset.univ.filter fun j : Fin 10 ↦ M i j ∈ Finset.univ.image (M 2)).card =
      (Finset.univ.image (M 2) ∩ Finset.univ.image (M i)).card := by
    refine Finset.card_bij (fun j _ ↦ M i j)
      (fun j hj ↦ Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hj).2, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      (fun _ _ _ _ h ↦ hM.inj_row i h) fun c hc ↦ ?_
    rcases Finset.mem_inter.mp hc with ⟨hc₂, hc₁⟩
    rcases Finset.mem_image.mp hc₁ with ⟨j, _, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc₂⟩, rfl⟩
  rw [← hbij, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hterm : ∀ j : Fin 10, (if M i j ∈ Finset.univ.image (M 2) then 1 else 0) =
      b2n (used.get false (C17.ofFin16 (M i j))) := fun j ↦ by
    have hu := hused (C17.ofFin16 (M i j)) (C17.ofFin16_ne_none _)
    by_cases hm : M i j ∈ Finset.univ.image (M 2)
    · rcases Finset.mem_image.mp hm with ⟨j', _, hj'⟩
      simp [hm, hu.mpr ⟨j', congrArg C17.ofFin16 hj'⟩, b2n]
    · have hfalse : used.get false (C17.ofFin16 (M i j)) = false := Bool.eq_false_iff.mpr fun hb ↦
        let ⟨j', hj'⟩ := hu.mp hb
        hm (Finset.mem_image.mpr ⟨j', Finset.mem_univ _,
          by simpa [C17.toFin16_ofFin16] using congrArg C17.toFin16 hj'⟩)
      simp [hm, hfalse, b2n]
  simp only [hterm, sum_fin10]
  rfl

private theorem dfsRow2_sound {twoK : ℕ} (htwoK : twoK = 6 ∨ twoK = 8 ∨ twoK = 10)
    {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hM : M.IsIntercalate)
    (hmax : ∀ i i' : Fin 10, i ≠ i' → rowInter M i i' ≤ twoK)
    (hr0 : ∀ j : Fin 10, (M 0 j).val = j.val)
    (hr1 : ∀ j : Fin 10, C17.ofFin16 (M 1 j) = (r1For twoK).get (C17.ofFin10 j))
    (hlt01 : (M 2 0).val < (M 2 1).val)
    (hord : ∀ j : Fin 10, 20 - twoK ≤ (M 2 j).val →
      (M 2 j).val = 20 - twoK ∨
        ∃ j' : Fin 10, j'.val < j.val ∧ (M 2 j).val = (M 2 j').val + 1)
    (tab : Tab16 (Tab16 (List Nat))) :
    ∀ (n : ℕ) (_hn : n ≤ 10) (cur : Row10) (used : Tab16 Bool) (nextU : ℕ),
      (∀ j : C17, j.lt10 = true →
        cur.get j = .none ∨ cur.get j = C17.ofFin16 (M 2 j.toFin10)) →
      (∀ c : C17, c ≠ .none →
        (used.get false c = true ↔ ∃ j : C17, j.lt10 = true ∧ cur.get j = c)) →
      (∀ j : Fin 10, j.val < n → cur.get (C17.ofFin10 j) = C17.ofFin16 (M 2 j)) →
      (∀ j : Fin 10, n ≤ j.val → cur.get (C17.ofFin10 j) ≠ .none →
        (cur.get (C17.ofFin10 j)).toNat < 20 - twoK) →
      20 - twoK ≤ nextU →
      (∀ m : ℕ, 20 - twoK ≤ m → m < nextU → ∃ j : Fin 10, j.val < n ∧ (M 2 j).val = m) →
      (∀ j : Fin 10, j.val < n → 20 - twoK ≤ (M 2 j).val → (M 2 j).val < nextU) →
      dfsRow2 twoK (20 - twoK) (r1For twoK) (invRow (r1For twoK)) tab
        (allJ10.drop n) cur used nextU = true →
      ∃ w ∈ (tab.get emptyNatBkt (C17.ofFin16 (M 2 0))).get [] (C17.ofFin16 (M 2 2)),
        checkWitMapsNat w (Row10.ofFn fun j ↦ C17.ofFin16 (M 2 j)) = true := by
  intro n hn
  induction hrem : 10 - n generalizing n with
  | zero =>
    have hn10 : n = 10 := by omega
    subst hn10
    intro cur used nextU hcur hused hprev _ _ _ _ hdfs
    change dfsRow2 _ _ _ _ _ [] cur used nextU = true at hdfs
    dsimp only [dfsRow2] at hdfs
    have hcur_eq : cur = Row10.ofFn fun j ↦ C17.ofFin16 (M 2 j) :=
      Row10.ext_get fun j ↦ by rw [hprev j j.isLt, Row10.get_ofFn]
    have hused2 : ∀ c : C17, c ≠ .none →
        (used.get false c = true ↔ ∃ j : Fin 10, C17.ofFin16 (M 2 j) = c) := fun c hc ↦ by
      rw [hused c hc]
      exact ⟨fun ⟨j, hj, hjc⟩ ↦ ⟨j.toFin10, by
          rw [← hprev j.toFin10 j.toFin10.isLt, C17.ofFin10_toFin10 hj, hjc]⟩,
        fun ⟨j, hj⟩ ↦ ⟨C17.ofFin10 j, C17.lt10_ofFin10 j, (hprev j j.isLt).trans hj⟩⟩
    have hr0_ofFn : Row10.ofFn (fun j ↦ C17.ofFin16 (M 0 j)) = r0C :=
      Row10.ext_get fun j ↦ by
        have h0j : M 0 j = ⟨j.val, by omega⟩ := Fin.ext (hr0 j)
        rw [Row10.get_ofFn, h0j, C17.ofFin16_coe10]
        exact fin10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j
    have hr1_ofFn : Row10.ofFn (fun j ↦ C17.ofFin16 (M 1 j)) = r1For twoK :=
      Row10.ext_get fun j ↦ by rw [Row10.get_ofFn, hr1]
    have hs0 : Nat.ble (sharedCntC used r0C) twoK = true := by
      rw [← hr0_ofFn, sharedCntC_eq_rowInter hM hused2 0, Nat.ble_eq]
      exact hmax 2 0 (fun h ↦ nomatch h)
    have hs1 : Nat.ble (sharedCntC used (r1For twoK)) twoK = true := by
      rw [← hr1_ofFn, sharedCntC_eq_rowInter hM hused2 1, Nat.ble_eq]
      exact hmax 2 1 (fun h ↦ nomatch h)
    rw [hs0, hs1] at hdfs
    simp only [Bool.and_self, ↓reduceIte] at hdfs
    rw [hcur_eq] at hdfs
    exact List.any_eq_true.mp hdfs
  | succ rem ih =>
    have hn_lt : n < 10 := by omega
    intro cur used nextU hcur hused hprev hafter hmin hsurj hub hdfs
    let j₀ : Fin 10 := ⟨n, hn_lt⟩
    have hj₀_val : j₀.val = n := rfl
    have hdrop : allJ10.drop j₀.val = C17.ofFin10 j₀ :: allJ10.drop (j₀.val + 1) :=
      fin10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j₀
    rw [hdrop] at hdfs
    dsimp only [dfsRow2] at hdfs
    have hguard_f : ((C17.ofFin10 j₀).beq .c2 && Nat.ble cur.x1.toNat cur.x0.toNat) = false := by
      by_cases hn2 : n = 2
      · subst hn2
        have hx0 : cur.x0 = C17.ofFin16 (M 2 0) := hprev 0 (by omega)
        have hx1 : cur.x1 = C17.ofFin16 (M 2 1) := hprev 1 (by omega)
        rw [hx0, hx1, C17.toNat_ofFin16, C17.toNat_ofFin16]
        have hnb : Nat.ble (M 2 1).val (M 2 0).val = false := by
          cases hb : Nat.ble (M 2 1).val (M 2 0).val
          · rfl
          · have := Nat.ble_eq.mp hb
            omega
        rw [hnb, Bool.and_false]
      · have hne2 : (C17.ofFin10 j₀).beq .c2 = false := by
          rw [C17.beq_eq_false_iff]
          intro h
          have hv := congrArg (fun x ↦ x.toFin10.val) h
          rw [C17.toFin10_ofFin10] at hv
          dsimp [j₀, C17.toFin10] at hv
          omega
        rw [hne2, Bool.false_and]
    rw [hguard_f] at hdfs
    simp only [Bool.false_eq_true, ↓reduceIte] at hdfs
    by_cases hex : (cur.get (C17.ofFin10 j₀)).beq .none = true
    · rw [hex] at hdfs
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdfs
      have hcur_j₀ : cur.get (C17.ofFin10 j₀) = .none := C17.beq_iff.mp hex
      let c := C17.ofFin16 (M 2 j₀)
      have h_eq_next : 20 - twoK ≤ (M 2 j₀).val → (M 2 j₀).val = nextU := fun hge_m ↦ by
        have hge_next : nextU ≤ (M 2 j₀).val := by
          by_contra hlt_n
          obtain ⟨j', hj'n, hj'eq⟩ := hsurj (M 2 j₀).val hge_m (by omega)
          have hv := congrArg Fin.val (hM.inj_row 2 (Fin.ext hj'eq))
          rw [hj₀_val] at hv
          omega
        by_cases h_gt : 20 - twoK < (M 2 j₀).val
        · rcases hord j₀ hge_m with _ | ⟨j', hj'lt, hj'eq⟩
          · omega
          · have := hub j' (by rwa [hj₀_val] at hj'lt) (by omega)
            omega
        · omega
      have hc_mem : c ∈ (allC16.filter fun x ↦ Nat.blt x.toNat (20 - twoK)) ++
          (if Nat.blt nextU 16 then [C17.ofNat16 nextU] else []) ∧
          (c.toNat == nextU) = ((M 2 j₀).val == nextU) := by
        refine ⟨?_, by rw [C17.toNat_ofFin16]⟩
        by_cases hlt_m : (M 2 j₀).val < 20 - twoK
        · exact List.mem_append_left _ (List.mem_filter.mpr
            ⟨(C17.mem_allC16_iff c).mpr (C17.ofFin16_ne_none _),
              by simpa only [c, C17.toNat_ofFin16, Nat.blt_eq] using hlt_m⟩)
        · have heq := h_eq_next (by omega)
          have hn16 : Nat.blt nextU 16 = true := Nat.blt_eq.mpr (heq ▸ (M 2 j₀).isLt)
          simp only [hn16, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_singleton.mpr (heq ▸ rfl))
      have hc_branch := (List.all_eq_true.mp hdfs) c hc_mem.1
      have hne_col : c.beq (C17.ofFin10 j₀) = false := C17.beq_eq_false_iff.mpr fun heq ↦ by
        have hm : M 2 j₀ = M 0 j₀ := Fin.ext (by
          have h1 := congrArg C17.toNat heq
          rw [hr0]
          rwa [C17.toNat_ofFin16, ← C17.ofFin16_coe10, C17.toNat_ofFin16] at h1)
        exact nomatch hM.inj_col j₀ hm
      have hne_r1 : c.beq ((r1For twoK).get (C17.ofFin10 j₀)) = false :=
        C17.beq_eq_false_iff.mpr fun heq ↦ by
          have hm : M 2 j₀ = M 1 j₀ := by
            simpa [c, C17.toFin16_ofFin16] using congrArg C17.toFin16 (heq.trans (hr1 j₀).symm)
          exact nomatch hM.inj_col j₀ hm
      have hnot_used : used.get false c = false := by
        cases hu : used.get false c
        · rfl
        · obtain ⟨j', hj'_lt, hj'_eq⟩ := (hused c (C17.ofFin16_ne_none _)).mp hu
          rcases hcur j' hj'_lt with hj'_none | hj'_tgt
          · rw [hj'_eq] at hj'_none
            exact absurd hj'_none (C17.ofFin16_ne_none _)
          · have hm_eq : M 2 j'.toFin10 = M 2 j₀ := by
              simpa [c, C17.toFin16_ofFin16] using congrArg C17.toFin16 (hj'_tgt.symm.trans hj'_eq)
            have hj'_eq_j₀ : j' = C17.ofFin10 j₀ := by
              rw [← C17.ofFin10_toFin10 hj'_lt, hM.inj_row 2 hm_eq]
            rw [hj'_eq_j₀, hcur_j₀] at hj'_eq
            exact absurd hj'_eq.symm (C17.ofFin16_ne_none _)
      rw [hne_col, hne_r1, hnot_used] at hc_branch
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hc_branch
      have hp_snd := prop2C_sound htwoK hM hr0 hr1 uf16 [(C17.ofFin10 j₀, c)] cur used
        hcur hused
        (fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
          (fun hlt ↦ Or.inl (hprev j hlt ▸ C17.ofFin16_ne_none _))
          (fun heq ↦ Or.inr (List.mem_singleton.mpr (Prod.ext
            (congrArg C17.ofFin10 (Fin.ext heq))
            (congrArg (fun k ↦ C17.ofFin16 (M 2 k)) (Fin.ext heq))))))
        (fun j hj ↦ hafter j (by omega))
        (fun p hp ↦ List.mem_singleton.mp hp ▸ ⟨C17.lt10_ofFin10 j₀,
          by rw [C17.toFin10_ofFin10], fun hge ↦ by
            rw [C17.toFin10_ofFin10] at hge
            exact absurd hge (Nat.not_le_of_gt (Nat.lt_succ_self n))⟩)
      cases hp_res : prop2C (r1For twoK) (invRow (r1For twoK)) uf16
          [(C17.ofFin10 j₀, c)] cur used with
      | outOfFuel =>
        rw [hp_res] at hc_branch
        contradiction
      | incon => exact absurd hp_res hp_snd.1
      | ok cur' used' =>
        rw [hp_res] at hc_branch
        obtain ⟨hcur', hused', hprev', hafter'⟩ := hp_snd.2 cur' used' hp_res
        refine ih (n + 1) (by omega) (by omega) cur' used'
          (if c.toNat == nextU then nextU + 1 else nextU)
          hcur' hused' hprev' hafter' ?_ ?_ ?_ hc_branch
        · split
          exacts [by omega, by omega]
        · intro m hm1 hm2
          rw [hc_mem.2] at hm2
          by_cases heq_n : (M 2 j₀).val = nextU
          · simp only [beq_iff_eq.mpr heq_n, ↓reduceIte] at hm2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | rfl
            · obtain ⟨j', hj'n, hj'eq⟩ := hsurj m hm1 hlt
              exact ⟨j', by omega, hj'eq⟩
            · exact ⟨j₀, Nat.lt_succ_self _, heq_n⟩
          · simp only [beq_eq_false_iff_ne.mpr heq_n, Bool.false_eq_true, ↓reduceIte] at hm2
            obtain ⟨j', hj'n, hj'eq⟩ := hsurj m hm1 hm2
            exact ⟨j', by omega, hj'eq⟩
        · intro j hj hge_j
          rw [hc_mem.2]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · have h1 := hub j hlt hge_j
            split
            exacts [by omega, by omega]
          · have hjeq : j = j₀ := Fin.ext heq
            subst hjeq
            simp only [beq_iff_eq.mpr (h_eq_next hge_j), ↓reduceIte]
            omega
    · have hex_f : (cur.get (C17.ofFin10 j₀)).beq .none = false := Bool.eq_false_iff.mpr hex
      rw [hex_f] at hdfs
      simp only [Bool.not_false, ↓reduceIte] at hdfs
      have hcur_ne : cur.get (C17.ofFin10 j₀) ≠ .none := C17.beq_eq_false_iff.mp hex_f
      have hcur_eq0 : cur.get (C17.ofFin10 j₀) = C17.ofFin16 (M 2 j₀) := by
        simpa only [C17.toFin10_ofFin10] using
          (hcur (C17.ofFin10 j₀) (C17.lt10_ofFin10 j₀)).resolve_left hcur_ne
      have hlt_min : (M 2 j₀).val < 20 - twoK := by
        simpa only [hcur_eq0, C17.toNat_ofFin16] using hafter j₀ le_rfl hcur_ne
      refine ih (n + 1) (by omega) (by omega) cur used nextU hcur hused
        (fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hprev j) fun heq ↦
          (Fin.ext heq : j = j₀) ▸ hcur_eq0)
        (fun j hj ↦ hafter j (by omega)) hmin
        (fun m hm1 hm2 ↦ let ⟨j', _, hj'eq⟩ := hsurj m hm1 hm2
          ⟨j', by omega, hj'eq⟩)
        (fun j hj hge_j ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun hlt ↦ hub j hlt hge_j)
          fun heq ↦ absurd ((Fin.ext heq : j = j₀) ▸ hge_j) (not_le_of_gt hlt_min))
        hdfs

private theorem wit_exists_of_canon {k : ℕ} (hk : k = 3 ∨ k = 4 ∨ k = 5)
    {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hM : M.IsIntercalate)
    (hmax : ∀ i i' : Fin 10, i ≠ i' → rowInter M i i' ≤ 2 * k)
    (hr0 : ∀ j : Fin 10, (M 0 j).val = j.val)
    (hr1 : ∀ j : Fin 10, C17.ofFin16 (M 1 j) = (r1For (2 * k)).get (C17.ofFin10 j))
    (hlt01 : (M 2 0).val < (M 2 1).val)
    (hord : ∀ j : Fin 10, 20 - 2 * k ≤ (M 2 j).val →
      (M 2 j).val = 20 - 2 * k ∨
        ∃ j' : Fin 10, j'.val < j.val ∧ (M 2 j).val = (M 2 j').val + 1) :
    ∃ w : Nat, checkWitMetaNat (2 * k) w = true ∧
      checkWitMapsNat w (Row10.ofFn fun j ↦ C17.ofFin16 (M 2 j)) = true := by
  let twoK := 2 * k
  have htwoK : twoK = 6 ∨ twoK = 8 ∨ twoK = 10 := by
    dsimp only [twoK]
    omega
  let tab := if k = 3 then witTab6 else if k = 4 then witTab8 else witTab10
  have hmeta_all : ∀ x0 x2 : C17, x0 ≠ .none → x2 ≠ .none →
      ∀ w ∈ (tab.get emptyNatBkt x0).get [] x2, checkWitMetaNat twoK w = true := by
    intro x0 x2 hx0 hx2 w hw
    rcases hk with rfl | rfl | rfl
    · dsimp only [tab, twoK, ↓reduceIte] at hw ⊢
      have hm6 : x0 ∈ ([.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7] : List C17) ∨
          x0 ∈ ([.c8, .c9, .c10, .c11, .c12, .c13, .c14, .c15] : List C17) :=
        List.mem_append.mp ((C17.mem_allC16_iff x0).mpr hx0)
      rcases hm6 with h1 | h2
      · exact List.all_eq_true.mp ((List.all_eq_true.mp (List.all_eq_true.mp meta6a_ok x0 h1)) x2
          ((C17.mem_allC16_iff x2).mpr hx2)) w hw
      · exact List.all_eq_true.mp ((List.all_eq_true.mp (List.all_eq_true.mp meta6b_ok x0 h2)) x2
          ((C17.mem_allC16_iff x2).mpr hx2)) w hw
    · dsimp only [tab, twoK] at hw ⊢
      exact List.all_eq_true.mp ((List.all_eq_true.mp (List.all_eq_true.mp meta8_ok x0
        ((C17.mem_allC16_iff x0).mpr hx0))) x2 ((C17.mem_allC16_iff x2).mpr hx2)) w hw
    · dsimp only [tab, twoK] at hw ⊢
      exact List.all_eq_true.mp ((List.all_eq_true.mp (List.all_eq_true.mp meta10_ok x0
        ((C17.mem_allC16_iff x0).mpr hx0))) x2 ((C17.mem_allC16_iff x2).mpr hx2)) w hw
  let v0c := C17.ofFin16 (M 2 0)
  have hc0_le : (M 2 0).val ≤ 20 - twoK := by
    by_cases hge : 20 - twoK ≤ (M 2 0).val
    · rcases hord 0 hge with heq | ⟨_, hj', _⟩
      · omega
      · exact absurd hj' (Nat.not_lt_zero _)
    · omega
  have hbranch : (if v0c.beq .c0 || v0c.beq (r1For twoK).x0 then true
      else match prop2C (r1For twoK) (invRow (r1For twoK)) uf16 [(.c0, v0c)] emptyRow falseTab with
        | .outOfFuel => false | .incon => true
        | .ok cur' used' =>
          dfsRow2 twoK (20 - twoK) (r1For twoK) (invRow (r1For twoK)) tab allJ10.tail cur' used'
            (if v0c.toNat == 20 - twoK then (20 - twoK) + 1 else 20 - twoK)) = true := by
    have hmem_prefix : ∀ (bd : Nat) (cs : List C17),
        ((List.finRange 16).all fun y ↦ !Nat.ble y.val bd || cs.any (C17.beq (C17.ofFin16 y))) =
          true → (M 2 0).val ≤ bd → v0c ∈ cs := fun bd cs hok hle ↦ by
      simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, List.any_eq_true,
        C17.beq_iff, exists_eq_right', forall_true_left] at hok
      exact (hok (M 2 0)).resolve_left (by simp [Nat.ble_eq.mpr hle])
    rcases hk with rfl | rfl | rfl
    · simp only [tab, twoK, ↓reduceIte]
      exact List.all_eq_true.mp row2_6_ok v0c (hmem_prefix 14 _ rfl hc0_le)
    · dsimp only [tab, twoK]
      exact List.all_eq_true.mp row2_8_ok v0c (hmem_prefix 12 _ rfl hc0_le)
    · dsimp only [tab, twoK]
      exact List.all_eq_true.mp row2_10_ok v0c (hmem_prefix 10 _ rfl hc0_le)
  have hc0_ne0 : v0c.beq .c0 = false := C17.beq_eq_false_iff.mpr fun heq ↦ by
    have hm : M 2 0 = M 0 0 := Fin.ext (by
      have h1 := congrArg C17.toNat heq
      simp only [v0c, hr0 0, C17.toNat_ofFin16] at h1 ⊢
      exact h1)
    exact nomatch hM.inj_col 0 hm
  have hc0_ner1 : v0c.beq (r1For twoK).x0 = false := C17.beq_eq_false_iff.mpr fun heq ↦ by
    have h0 : v0c = C17.ofFin16 (M 1 0) := heq.trans (hr1 0).symm
    have hm : M 2 0 = M 1 0 := by simpa [v0c, C17.toFin16_ofFin16] using congrArg C17.toFin16 h0
    exact nomatch hM.inj_col 0 hm
  rw [hc0_ne0, hc0_ner1] at hbranch
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hbranch
  have hemp : ∀ j : C17, emptyRow.get j = .none
    | .c0 | .c1 | .c2 | .c3 | .c4 | .c5 | .c6 | .c7 | .c8 | .c9 | .c10 | .c11 | .c12 | .c13
    | .c14 | .c15 | .none => rfl
  have hfls : ∀ c : C17, falseTab.get false c = false
    | .c0 | .c1 | .c2 | .c3 | .c4 | .c5 | .c6 | .c7 | .c8 | .c9 | .c10 | .c11 | .c12 | .c13
    | .c14 | .c15 | .none => rfl
  have hp0 := prop2C_sound (n := 0) htwoK hM hr0 hr1 uf16 [(.c0, v0c)] emptyRow falseTab
    (fun j _ ↦ Or.inl (hemp j))
    (fun c hc ↦ ⟨fun h ↦ absurd ((hfls c).symm.trans h) Bool.false_ne_true,
      fun ⟨j, _, hj⟩ ↦ absurd (hj.symm.trans (hemp j)) hc⟩)
    (fun j hj ↦ (Fin.ext (Nat.lt_one_iff.mp hj) : j = 0) ▸ Or.inr (List.mem_singleton_self _))
    (fun j _ hne ↦ absurd (fin10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) hne)
    (fun p hp ↦ by
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, rfl, fun h ↦ absurd h (Nat.not_succ_le_zero 0)⟩)
  cases hp_res : prop2C (r1For twoK) (invRow (r1For twoK)) uf16 [(.c0, v0c)] emptyRow falseTab with
  | outOfFuel =>
    rw [hp_res] at hbranch
    contradiction
  | incon => exact absurd hp_res hp0.1
  | ok cur' used' =>
    rw [hp_res] at hbranch
    obtain ⟨hcur', hused', hprev', hafter'⟩ := hp0.2 cur' used' hp_res
    obtain ⟨w, hw_mem, hw_maps⟩ := dfsRow2_sound htwoK hM hmax hr0 hr1 hlt01 hord tab 1 (by omega)
      cur' used' (if v0c.toNat == 20 - twoK then (20 - twoK) + 1 else 20 - twoK)
      hcur' hused' hprev' hafter'
      (by split
          exacts [by omega, by omega])
      (fun m hm1 hm2 ↦ by
        rw [C17.toNat_ofFin16] at hm2
        by_cases h : (M 2 0).val = 20 - twoK
        · simp only [beq_iff_eq.mpr h, ↓reduceIte] at hm2
          exact ⟨0, by omega, by omega⟩
        · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte] at hm2
          omega)
      (fun j hj _ ↦ by
        have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
        subst hj0
        have heq0 : (M 2 0).val = 20 - twoK := by omega
        simp only [v0c, C17.toNat_ofFin16, beq_iff_eq.mpr heq0, ↓reduceIte]
        omega)
      hbranch
    exact ⟨w, hmeta_all _ _ (C17.ofFin16_ne_none _) (C17.ofFin16_ne_none _) w hw_mem, hw_maps⟩

private theorem applyWitRow_get (q : Row10) (sig : Tab16 C17) (r : Row10) :
    ∀ j : Fin 10, (applyWitRow q sig r).get (C17.ofFin10 j) =
      sig.get .none (r.get (q.get (C17.ofFin10 j)))
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  | ⟨_ + 10, hj⟩ => absurd hj (by omega)

/-- Every `10 × 10` intercalate matrix with entries in `Fin 16` is equivalent under row, column,
and color permutations to a matrix whose maximal pairwise row intersection lies in `{6, 8, 10}`
and whose first three rows coincide with one of `10` canonical representatives. -/
theorem exists_canonical_three_rows_ten_sixteen
    (N : Matrix (Fin 10) (Fin 10) (Fin 16)) (hI : N.IsIntercalate) :
    ∃ (oid : Fin 10) (p q : Equiv.Perm (Fin 10)) (σ : Equiv.Perm (Fin 16)),
      (∀ i₁ i₂ : Fin 10, i₁ ≠ i₂ →
        (Finset.univ.image (((N.submatrix p q).map σ) i₁) ∩
          Finset.univ.image (((N.submatrix p q).map σ) i₂)).card ≤
            if oid.val < 3 then 6 else if oid.val < 8 then 8 else 10) ∧
      (∀ j : Fin 10, (((N.submatrix p q).map σ) 0 j).val = j.val) ∧
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map fun j : Fin 10 ↦
          (((N.submatrix p q).map σ) 1 j).val) =
        (if oid.val < 3 then [1, 0, 3, 2, 5, 4, 10, 11, 12, 13]
         else if oid.val < 8 then [1, 0, 3, 2, 5, 4, 7, 6, 10, 11]
         else [1, 0, 3, 2, 5, 4, 7, 6, 9, 8]) ∧
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map fun j : Fin 10 ↦
          (((N.submatrix p q).map σ) 2 j).val) =
        match oid.val with
        | 0 => [2, 3, 0, 1, 14, 15, 7, 6, 13, 12] | 1 => [6, 10, 7, 11, 8, 12, 0, 2, 4, 14]
        | 2 => [6, 10, 7, 11, 14, 15, 0, 2, 9, 8] | 3 => [2, 3, 0, 1, 6, 7, 4, 5, 12, 13]
        | 4 => [2, 3, 0, 1, 8, 10, 9, 11, 4, 6]   | 5 => [2, 3, 0, 1, 8, 10, 12, 13, 4, 14]
        | 6 => [2, 3, 0, 1, 12, 13, 14, 15, 9, 8] | 7 => [8, 10, 9, 11, 12, 13, 14, 15, 0, 2]
        | 8 => [2, 3, 0, 1, 6, 7, 4, 5, 10, 11]   | _ => [2, 3, 0, 1, 10, 11, 12, 13, 14, 15] := by
  obtain ⟨k, p₁, q₁, σ₁, hk, hmax₄, hr0₄, hr1_list, hlt01, hord₄⟩ :=
    exists_canonical_two_rows_ten_sixteen N hI
  let M₄ := (N.submatrix p₁ q₁).map σ₁
  have hM₄ : M₄.IsIntercalate := (hI.submatrix p₁.injective q₁.injective).map σ₁.injective
  have hr1₄ : ∀ j : Fin 10, C17.ofFin16 (M₄ 1 j) = (r1For (2 * k)).get (C17.ofFin10 j) := fun j ↦ by
    have hj := congrArg (fun L : List C17 ↦ L.getD j.val .none)
      (congrArg (List.map C17.ofNat16) hr1_list)
    have hl : (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map fun i : Fin 10 ↦ (M₄ 1 i).val).map
        C17.ofNat16).getD j.val .none = C17.ofFin16 (M₄ 1 j) :=
      fin10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j
    rw [hl] at hj
    rw [hj]
    rcases hk with rfl | rfl | rfl
    exacts [fin10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j,
      fin10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j,
      fin10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j]
  obtain ⟨w, hw_meta, hw_maps⟩ := wit_exists_of_canon hk hM₄ hmax₄ hr0₄ hr1₄ hlt01 hord₄
  dsimp only [checkWitMetaNat, checkWitMapsNat] at hw_meta hw_maps
  obtain ⟨oid, sw, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9,
      s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, hunp⟩ :
      ∃ oid sw q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15,
        unpackC17 uf28 w = [oid, sw, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9,
          s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rw [hunp] at hw_meta hw_maps
  simp only [Bool.and_eq_true, beq_iff_eq, Row10.beq_iff] at hw_meta
  rcases hw_meta with ⟨⟨⟨⟨⟨⟨⟨hoid_2k, hoid_lt⟩, hq_lt⟩, hs_nn⟩, hq_surj⟩, hs_surj⟩, hw_r0⟩, hw_r1⟩
  rw [Row10.beq_iff] at hw_maps
  let qR : Row10 := ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩
  let sT : Tab16 C17 := ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩
  have hq_get_lt : ∀ j : Fin 10, (qR.get (C17.ofFin10 j)).lt10 = true := fun j ↦ by
    have hm : qR.get (C17.ofFin10 j) ∈ allJ10.map qR.get :=
      List.mem_map_of_mem ((C17.mem_allJ10_iff _).mpr (C17.lt10_ofFin10 j))
    exact (List.all_eq_true.mp hq_lt) _ hm
  have hs_get_nn : ∀ c : Fin 16, sT.get .none (C17.ofFin16 c) ≠ .none := fun c ↦ by
    have hm : sT.get .none (C17.ofFin16 c) ∈ allC16.map (sT.get .none) :=
      List.mem_map_of_mem ((C17.mem_allC16_iff _).mpr (C17.ofFin16_ne_none c))
    have hb := (List.all_eq_true.mp hs_nn) _ hm
    cases hx : (sT.get .none (C17.ofFin16 c)).beq .none
    · exact C17.beq_eq_false_iff.mp hx
    · rw [hx] at hb
      contradiction
  let q_fn : Fin 10 → Fin 10 := fun j ↦ (qR.get (C17.ofFin10 j)).toFin10
  have hq_fn_surj : Function.Surjective q_fn := fun y ↦ by
    have hm_q : [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9] = allJ10.map qR.get := rfl
    rw [hm_q] at hq_surj
    have hy := (List.all_eq_true.mp hq_surj) (C17.ofFin10 y)
      ((C17.mem_allJ10_iff _).mpr (C17.lt10_ofFin10 y))
    rcases List.any_eq_true.mp hy with ⟨z, hz_mem, hz_eq⟩
    rcases List.mem_map.mp hz_mem with ⟨w, hw_mem, rfl⟩
    have hw_lt : w.lt10 = true := (C17.mem_allJ10_iff w).mp hw_mem
    refine ⟨w.toFin10, ?_⟩
    dsimp only [q_fn]
    rw [C17.ofFin10_toFin10 hw_lt, C17.beq_iff.mp hz_eq, C17.toFin10_ofFin10]
  let q₂ : Equiv.Perm (Fin 10) :=
    Equiv.ofBijective q_fn (Finite.surjective_iff_bijective.mp hq_fn_surj)
  let s_fn : Fin 16 → Fin 16 := fun c ↦ (sT.get .none (C17.ofFin16 c)).toFin16
  have hs_fn_surj : Function.Surjective s_fn := fun y ↦ by
    have hm_s : [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] =
        allC16.map (sT.get .none) := rfl
    rw [hm_s] at hs_surj
    have hy := (List.all_eq_true.mp hs_surj) (C17.ofFin16 y)
      ((C17.mem_allC16_iff _).mpr (C17.ofFin16_ne_none y))
    rcases List.any_eq_true.mp hy with ⟨z, hz_mem, hz_eq⟩
    rcases List.mem_map.mp hz_mem with ⟨w, hw_mem, rfl⟩
    have hw_nn : w ≠ .none := (C17.mem_allC16_iff w).mp hw_mem
    refine ⟨w.toFin16, ?_⟩
    dsimp only [s_fn]
    rw [C17.ofFin16_toFin16 hw_nn, C17.beq_iff.mp hz_eq, C17.toFin16_ofFin16]
  let σ₂ : Equiv.Perm (Fin 16) :=
    Equiv.ofBijective s_fn (Finite.surjective_iff_bijective.mp hs_fn_surj)
  let p₂ : Equiv.Perm (Fin 10) := if sw.beq .c1 then Equiv.swap 0 1 else Equiv.refl _
  let p_tot : Equiv.Perm (Fin 10) := p₂.trans p₁
  let q_tot : Equiv.Perm (Fin 10) := q₂.trans q₁
  let σ_tot : Equiv.Perm (Fin 16) := σ₁.trans σ₂
  have hmat_eq : ∀ i j : Fin 10,
      ((N.submatrix p_tot q_tot).map σ_tot) i j = σ₂ (M₄ (p₂ i) (q₂ j)) := fun _ _ ↦ rfl
  have h2k_oid : (if oid.toFin10.val < 3 then 6 else if oid.toFin10.val < 8 then 8 else 10) =
      2 * k := by
    rw [← hoid_2k]
    exact c17_lt10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hoid_lt
  have hr0_ofFn : Row10.ofFn (fun j ↦ C17.ofFin16 (M₄ 0 j)) = r0C :=
    Row10.ext_get fun j ↦ by
      have h0j : M₄ 0 j = ⟨j.val, by omega⟩ := Fin.ext (hr0₄ j)
      rw [Row10.get_ofFn, h0j, C17.ofFin16_coe10]
      exact fin10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j
  have hr1_ofFn : Row10.ofFn (fun j ↦ C17.ofFin16 (M₄ 1 j)) = r1For (2 * k) :=
    Row10.ext_get fun j ↦ by rw [Row10.get_ofFn, hr1₄]
  have hrow_apply : ∀ (i₀ : Fin 10) (rTarget : Row10),
      applyWitRow qR sT (Row10.ofFn fun j ↦ C17.ofFin16 (M₄ i₀ j)) = rTarget →
      ∀ j : Fin 10, (σ₂ (M₄ i₀ (q₂ j))).val = (rTarget.get (C17.ofFin10 j)).toNat :=
    fun i₀ rTarget h_eq j ↦ by
      have h1 := congrArg (fun r : Row10 ↦ r.get (C17.ofFin10 j)) h_eq
      rw [applyWitRow_get, ← C17.ofFin10_toFin10 (hq_get_lt j)] at h1
      change sT.get .none ((Row10.ofFn fun j' ↦ C17.ofFin16 (M₄ i₀ j')).get
        (C17.ofFin10 (q₂ j))) = _ at h1
      rw [Row10.get_ofFn] at h1
      have h2 : C17.ofFin16 (σ₂ (M₄ i₀ (q₂ j))) = rTarget.get (C17.ofFin10 j) :=
        (C17.ofFin16_toFin16 (hs_get_nn (M₄ i₀ (q₂ j)))).trans h1
      rw [← C17.toNat_ofFin16, h2]
  refine ⟨oid.toFin10, p_tot, q_tot, σ_tot, fun i₁ i₂ hne ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · rw [h2k_oid]
    have heq_sub : (N.submatrix p_tot q_tot).map σ_tot = (M₄.submatrix p₂ q₂).map σ₂ :=
      Matrix.ext hmat_eq
    change rowInter ((N.submatrix p_tot q_tot).map σ_tot) i₁ i₂ ≤ 2 * k
    rw [heq_sub, rowInter_map, rowInter_submatrix]
    exact hmax₄ (p₂ i₁) (p₂ i₂) (p₂.injective.ne hne)
  · rw [hmat_eq]
    have hr0_val : (r0C.get (C17.ofFin10 j)).toNat = j.val :=
      fin10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j
    cases hsw : sw.beq .c1
    · have hp0 : p₂ 0 = 0 := by simp [p₂, hsw]
      rw [hsw] at hw_r0
      rw [hp0, hrow_apply 0 r0C (hr0_ofFn.symm ▸ hw_r0) j, hr0_val]
    · have hp0 : p₂ 0 = 1 := by simp [p₂, hsw]
      rw [hsw] at hw_r0
      rw [hp0, hrow_apply 1 r0C (hr1_ofFn.symm ▸ hw_r0) j, hr0_val]
  · have hj_eq : ∀ j : Fin 10, (σ₂ (M₄ (p₂ 1) (q₂ j))).val =
        ((r1For (orbitTwoK oid)).get (C17.ofFin10 j)).toNat := by
      rw [hoid_2k]
      cases hsw : sw.beq .c1
      · have hp1 : p₂ 1 = 1 := by simp [p₂, hsw]
        rw [hsw] at hw_r1
        rw [hp1]
        exact hrow_apply 1 (r1For (2 * k)) (hr1_ofFn.symm ▸ hw_r1)
      · have hp1 : p₂ 1 = 0 := by simp [p₂, hsw]
        rw [hsw] at hw_r1
        rw [hp1]
        exact hrow_apply 0 (r1For (2 * k)) (hr0_ofFn.symm ▸ hw_r1)
    dsimp only [List.map]
    simp only [hmat_eq, hj_eq]
    exact c17_lt10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hoid_lt
  · have hp2 : p₂ 2 = 2 := by
      dsimp only [p₂]
      cases sw.beq .c1
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)
    have hj_eq := hrow_apply 2 (orbitRep oid) hw_maps
    dsimp only [List.map]
    simp only [hmat_eq, hp2, hj_eq]
    exact c17_lt10_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hoid_lt
end RowIntersection
end Matrix
end
