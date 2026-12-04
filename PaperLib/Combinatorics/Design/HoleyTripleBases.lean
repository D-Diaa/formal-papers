module

public import PaperLib.Combinatorics.Design.TwofoldTripleFrame
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Explicit Cyclic Holey Base Cases `HRTS(3k; 3)` for $3 \le k \le 13$

Computable `Bool` verifier and soundness proof for cyclic $\mathbb{Z}/k\mathbb{Z}$-developed
simple $\mathrm{HRTS}(3k; 3)$ systems on `(Fin 3 × ZMod k) ⊕ Fin 3`, providing all 11 cyclic base
orders $k \in \{3, \dots, 13\}$ ($g \in \{9, 12, \dots, 39\}$).

## Main declarations

- `PaperLib.BlockDesign.existsHRTS3_nine` through `PaperLib.BlockDesign.existsHRTS3_thirtyNine`:
  explicit cyclic simple $\mathrm{HRTS}(3k; 3)$ base cases for $3 \le k \le 13$.

## References

- R. Rees and D. R. Stinson, "On resolvable group-divisible designs with block size $3$,"
  *Ars Combin.* **23** (1987), 107--120.
- H. Shen, "Resolvable twofold triple systems without repeated blocks," *Kexue Tongbao* **32**
  (1987), 1441--1442.
- C. J. Colbourn and A. Rosa, *Triple Systems*, Oxford Mathematical Monographs, Oxford University
  Press, Oxford, 1999, DOI: `10.1093/oso/9780198535768.001.0001`.
-/

open Finset
open _root_.BlockDesign (IsParallelClass)

public section

namespace PaperLib.BlockDesign

/-! ### Cyclic Verifier for Simple `HRTS(3k; 3)` -/

section CyclicHRTS

private abbrev HrtsTriple := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private def allNatH : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allNatH k f

private lemma allNatH_eq_true {n : ℕ} {f : ℕ → Bool} (h : allNatH n f = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allNatH, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

private lemma zmod_sub_valH {m : ℕ} {x y : ℕ} (hx : x < m) :
    ((y : ZMod m) - (x : ZMod m)).val = (y + m - x) % m := by
  have hle : x ≤ y + m := by omega
  have heq : (y : ZMod m) - (x : ZMod m) = ((y + m - x : ℕ) : ZMod m) := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [heq, ZMod.val_natCast]

private lemma zmod_add_valH {m : ℕ} (x d : ℕ) :
    ((x : ZMod m) + (d : ZMod m)).val = (x + d) % m := by
  rw [← Nat.cast_add, ZMod.val_natCast]

private def shiftPt (k d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 < 3 then (p.1, (p.2 + d) % k) else p

private def hrtsTripleEq (k d : ℕ) (t1 t2 : HrtsTriple) : Bool :=
  let a := shiftPt k d t2.1
  let b := shiftPt k d t2.2.1
  let c := shiftPt k d t2.2.2
  (t1.1 == a || t1.1 == b || t1.1 == c) &&
  (t1.2.1 == a || t1.2.1 == b || t1.2.1 == c) &&
  (t1.2.2 == a || t1.2.2 == b || t1.2.2 == c)

private def hasHrtsPt (p : ℕ × ℕ) : List HrtsTriple → Bool
  | [] => false
  | (a, b, c) :: rest => p == a || p == b || p == c || hasHrtsPt p rest

private def checkHrtsClass (k : ℕ) (cls : List HrtsTriple) : Bool :=
  (cls.length == k + 1) &&
  cls.all (fun t ↦
    let ok (p : ℕ × ℕ) := (p.1 < 3 && p.2 < k) || (p.1 == 3 && p.2 < 3)
    ok t.1 && ok t.2.1 && ok t.2.2 && t.1.1 < 3 && t.2.1.1 < 3) &&
  allNatH 3 (fun t ↦ allNatH k (fun x ↦ hasHrtsPt (t, x) cls)) &&
  allNatH 3 (fun h ↦ hasHrtsPt (3, h) cls)

private def checkHrtsDistAux (k : ℕ) (t1 : HrtsTriple) (i1 : ℕ) :
    ℕ → List HrtsTriple → Bool
  | _, [] => true
  | i2, t2 :: rest =>
    let ok (u2 : ℕ × ℕ) : Bool :=
      if u2.1 == t1.1.1 then
        let d := (t1.1.2 + k - u2.2) % k
        (d == 0 && i1 == i2) || !hrtsTripleEq k d t1 t2
      else true
    ok t2.1 && ok t2.2.1 && ok t2.2.2 && checkHrtsDistAux k t1 i1 (i2 + 1) rest

private def checkHrtsDist (k : ℕ) (allSt : List HrtsTriple) :
    ℕ → List HrtsTriple → Bool
  | _, [] => true
  | i1, t1 :: rest =>
    checkHrtsDistAux k t1 i1 0 allSt && checkHrtsDist k allSt (i1 + 1) rest

private def countHrtsHolePair (t h : ℕ) (u v : ℕ × ℕ) : ℕ :=
  if u.1 == t && v.1 == 3 && v.2 == h then 1 else 0

private def countHrtsHole (t h : ℕ) : List HrtsTriple → ℕ
  | [] => 0
  | (a, b, c) :: rest =>
    countHrtsHolePair t h a b + countHrtsHolePair t h b a +
    countHrtsHolePair t h a c + countHrtsHolePair t h c a +
    countHrtsHolePair t h b c + countHrtsHolePair t h c b +
    countHrtsHole t h rest

private def countHrtsNhPair (k t1 t2 d : ℕ) (u v : ℕ × ℕ) : ℕ :=
  if u.1 == t1 && v.1 == t2 && (v.2 + k - u.2) % k == d then 1 else 0

private def countHrtsNh (k t1 t2 d : ℕ) : List HrtsTriple → ℕ
  | [] => 0
  | (a, b, c) :: rest =>
    countHrtsNhPair k t1 t2 d a b + countHrtsNhPair k t1 t2 d b a +
    countHrtsNhPair k t1 t2 d a c + countHrtsNhPair k t1 t2 d c a +
    countHrtsNhPair k t1 t2 d b c + countHrtsNhPair k t1 t2 d c b +
    countHrtsNh k t1 t2 d rest

private def checkHrts (k : ℕ) (c0 c1 c2 : List HrtsTriple) : Bool :=
  let allSt := c0 ++ c1 ++ c2 ++ [((0, 0), (1, 0), (2, 0)), ((0, 0), (1, 1), (2, 2))]
  decide (3 ≤ k) &&
  checkHrtsClass k c0 && checkHrtsClass k c1 && checkHrtsClass k c2 &&
  checkHrtsDist k allSt 0 allSt &&
  allNatH 3 (fun t ↦ allNatH 3 (fun h ↦ countHrtsHole t h allSt == 2)) &&
  allNatH 3 (fun t1 ↦ allNatH 3 (fun t2 ↦ allNatH k (fun d ↦
    (t1 == t2 && d == 0) || countHrtsNh k t1 t2 d allSt == 2)))

private def hrtsEntry (t : HrtsTriple) : Fin 3 → ℕ × ℕ
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2

private def isValidHrtsPt (k : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1 < 3 ∧ p.2 < k) ∨ (p.1 = 3 ∧ p.2 < 3)

private def decodeHrtsPt (k : ℕ) (p : ℕ × ℕ) : (Fin 3 × ZMod k) ⊕ Fin 3 :=
  if h : p.1 < 3 then Sum.inl (⟨p.1, h⟩, (p.2 : ZMod k))
  else Sum.inr ⟨p.2 % 3, Nat.mod_lt _ (by decide)⟩

private def shiftHrtsPt {k : ℕ} (g : ZMod k) :
    (Fin 3 × ZMod k) ⊕ Fin 3 → (Fin 3 × ZMod k) ⊕ Fin 3
  | Sum.inl (t, x) => Sum.inl (t, x + g)
  | Sum.inr h => Sum.inr h

private lemma shiftHrtsPt_add {k : ℕ} (g₁ g₂ : ZMod k) (x : (Fin 3 × ZMod k) ⊕ Fin 3) :
    shiftHrtsPt g₁ (shiftHrtsPt g₂ x) = shiftHrtsPt (g₂ + g₁) x := by
  rcases x with ⟨t, a⟩ | h
  · simp [shiftHrtsPt, add_assoc]
  · rfl

private lemma shiftHrtsPt_zero {k : ℕ} (x : (Fin 3 × ZMod k) ⊕ Fin 3) :
    shiftHrtsPt (0 : ZMod k) x = x := by
  rcases x with ⟨t, a⟩ | h <;> simp [shiftHrtsPt]

private lemma shiftHrtsPt_bij {k : ℕ} (g : ZMod k) :
    Function.Bijective (shiftHrtsPt g) := by
  refine ⟨fun x y h ↦ ?_, fun x ↦ ⟨shiftHrtsPt (-g) x, ?_⟩⟩
  · rcases x with ⟨t₁, a₁⟩ | h₁ <;> rcases y with ⟨t₂, a₂⟩ | h₂
    · simp only [shiftHrtsPt, Sum.inl.injEq, Prod.mk.injEq] at h
      exact congrArg Sum.inl (Prod.ext h.1 (add_right_cancel h.2))
    · exact nomatch h
    · exact nomatch h
    · exact h
  · rw [shiftHrtsPt_add, neg_add_cancel, shiftHrtsPt_zero]

private lemma decodeHrtsPt_shiftPt {k : ℕ} (d : ℕ) {p : ℕ × ℕ}
    (hp : isValidHrtsPt k p) :
    decodeHrtsPt k (shiftPt k d p) = shiftHrtsPt (d : ZMod k) (decodeHrtsPt k p) := by
  rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩
  · simp only [shiftPt, h1, ↓reduceIte, decodeHrtsPt, ↓reduceDIte, shiftHrtsPt, Sum.inl.injEq,
      Prod.mk.injEq, true_and]
    rw [ZMod.natCast_mod, Nat.cast_add]
  · have hlt : ¬p.1 < 3 := by omega
    simp only [shiftPt, hlt, ↓reduceIte, decodeHrtsPt, ↓reduceDIte, shiftHrtsPt]

private lemma decodeHrtsPt_inj {k : ℕ} {p q : ℕ × ℕ}
    (hp : isValidHrtsPt k p) (hq : isValidHrtsPt k q)
    (h : decodeHrtsPt k p = decodeHrtsPt k q) : p = q := by
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;> rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
  · simp only [decodeHrtsPt, hp1, hq1, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq,
      Fin.mk.injEq] at h
    have hv := congrArg ZMod.val h.2
    rw [ZMod.val_natCast_of_lt hp2, ZMod.val_natCast_of_lt hq2] at hv
    exact Prod.ext h.1 hv
  · have hqlt : ¬q.1 < 3 := by omega
    simp only [decodeHrtsPt, hp1, hqlt, ↓reduceDIte] at h
    exact nomatch h
  · have hplt : ¬p.1 < 3 := by omega
    simp only [decodeHrtsPt, hplt, hq1, ↓reduceDIte] at h
    exact nomatch h
  · have hplt : ¬p.1 < 3 := by omega
    have hqlt : ¬q.1 < 3 := by omega
    simp only [decodeHrtsPt, hplt, hqlt, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at h
    rw [Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] at h
    exact Prod.ext (hp1.trans hq1.symm) h

private lemma hasHrtsPt_eq_true {p : ℕ × ℕ} {cls : List HrtsTriple}
    (h : hasHrtsPt p cls = true) :
    ∃ (i : Fin cls.length) (r : Fin 3), p = hrtsEntry (cls.get i) r := by
  induction cls with
  | nil => simp [hasHrtsPt] at h
  | cons t rest ih =>
    simp only [hasHrtsPt, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | rfl) | hrest
    · exact ⟨⟨0, Nat.succ_pos _⟩, 0, rfl⟩
    · exact ⟨⟨0, Nat.succ_pos _⟩, 1, rfl⟩
    · exact ⟨⟨0, Nat.succ_pos _⟩, 2, rfl⟩
    · obtain ⟨i, r, hr⟩ := ih hrest
      exact ⟨i.succ, r, hr⟩

private lemma checkHrtsDistAux_eq_true {k : ℕ} {t1 : HrtsTriple} {i1 : ℕ} :
    ∀ {idx : ℕ} {l : List HrtsTriple},
      checkHrtsDistAux k t1 i1 idx l = true →
      ∀ (j : Fin l.length) (r : Fin 3),
        (hrtsEntry (l.get j) r).1 = t1.1.1 →
          ((t1.1.2 + k - (hrtsEntry (l.get j) r).2) % k = 0 ∧ i1 = idx + j.1) ∨
          hrtsTripleEq k ((t1.1.2 + k - (hrtsEntry (l.get j) r).2) % k) t1 (l.get j) = false := by
  intro idx l h
  induction l generalizing idx with
  | nil => intro j; exact Fin.elim0 j
  | cons t2 rest ih =>
    simp only [checkHrtsDistAux, Bool.and_eq_true] at h
    intro j r
    cases j using Fin.cases with
    | zero =>
      fin_cases r
      · intro hu
        have h' := h.1.1.1
        change t2.1.1 = t1.1.1 at hu
        simp only [hu, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq, Bool.not_eq_true'] at h'
        simpa [hrtsEntry] using h'
      · intro hu
        have h' := h.1.1.2
        change t2.2.1.1 = t1.1.1 at hu
        simp only [hu, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq, Bool.not_eq_true'] at h'
        simpa [hrtsEntry] using h'
      · intro hu
        have h' := h.1.2
        change t2.2.2.1 = t1.1.1 at hu
        simp only [hu, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq, Bool.not_eq_true'] at h'
        simpa [hrtsEntry] using h'
    | succ j' =>
      intro hu
      have hres := ih h.2 j' r hu
      simpa [Nat.add_assoc, Nat.add_comm 1 j'.1] using hres

private lemma checkHrtsDist_eq_true {k : ℕ} {allSt : List HrtsTriple} :
    ∀ {idx : ℕ} {l : List HrtsTriple},
      checkHrtsDist k allSt idx l = true →
      ∀ (i : Fin l.length) (j : Fin allSt.length) (r : Fin 3),
        (hrtsEntry (allSt.get j) r).1 = (l.get i).1.1 →
          (((l.get i).1.2 + k - (hrtsEntry (allSt.get j) r).2) % k = 0 ∧ idx + i.1 = j.1) ∨
          hrtsTripleEq k (((l.get i).1.2 + k - (hrtsEntry (allSt.get j) r).2) % k)
            (l.get i) (allSt.get j) = false := by
  intro idx l h
  induction l generalizing idx with
  | nil => intro i; exact Fin.elim0 i
  | cons t1 rest ih =>
    simp only [checkHrtsDist, Bool.and_eq_true] at h
    intro i j r
    cases i using Fin.cases with
    | zero =>
      intro hu
      have hres := checkHrtsDistAux_eq_true h.1 j r hu
      simpa using hres
    | succ i' =>
      intro hu
      have hres := ih h.2 i' j r hu
      simpa [Nat.add_assoc, Nat.add_comm 1 i'.1] using hres

private lemma countHrtsHole_eq_card (t h : ℕ) (l : List HrtsTriple) :
    countHrtsHole t h l =
      #((Finset.univ : Finset (Fin l.length × Fin 3 × Fin 3)).filter fun p ↦
        p.2.1 ≠ p.2.2 ∧
        (hrtsEntry (l.get p.1) p.2.1).1 = t ∧
        (hrtsEntry (l.get p.1) p.2.2).1 = 3 ∧
        (hrtsEntry (l.get p.1) p.2.2).2 = h) := by
  induction l with
  | nil => simp [countHrtsHole]
  | cons tr rest ih =>
    rcases tr with ⟨a, b, c⟩
    simp only [countHrtsHole, ih]
    have hsplit :
        #((Finset.univ : Finset (Fin ((a, b, c) :: rest).length × Fin 3 × Fin 3)).filter fun p ↦
          p.2.1 ≠ p.2.2 ∧
          (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.1).1 = t ∧
          (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.2).1 = 3 ∧
          (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.2).2 = h) =
        #((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun uv ↦
          uv.1 ≠ uv.2 ∧
          (hrtsEntry (a, b, c) uv.1).1 = t ∧
          (hrtsEntry (a, b, c) uv.2).1 = 3 ∧
          (hrtsEntry (a, b, c) uv.2).2 = h) +
        #((Finset.univ : Finset (Fin rest.length × Fin 3 × Fin 3)).filter fun p ↦
          p.2.1 ≠ p.2.2 ∧
          (hrtsEntry (rest.get p.1) p.2.1).1 = t ∧
          (hrtsEntry (rest.get p.1) p.2.2).1 = 3 ∧
          (hrtsEntry (rest.get p.1) p.2.2).2 = h) := by
      have h1 :
          #((Finset.univ : Finset (Fin ((a, b, c) :: rest).length × Fin 3 × Fin 3)).filter fun p ↦
            p.2.1 ≠ p.2.2 ∧
            (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.1).1 = t ∧
            (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.2).1 = 3 ∧
            (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.2).2 = h) =
          ∑ i : Fin (rest.length + 1),
            #((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun uv ↦
              uv.1 ≠ uv.2 ∧
              (hrtsEntry (((a, b, c) :: rest).get i) uv.1).1 = t ∧
              (hrtsEntry (((a, b, c) :: rest).get i) uv.2).1 = 3 ∧
              (hrtsEntry (((a, b, c) :: rest).get i) uv.2).2 = h) := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter]
      have h2 :
          #((Finset.univ : Finset (Fin rest.length × Fin 3 × Fin 3)).filter fun p ↦
            p.2.1 ≠ p.2.2 ∧
            (hrtsEntry (rest.get p.1) p.2.1).1 = t ∧
            (hrtsEntry (rest.get p.1) p.2.2).1 = 3 ∧
            (hrtsEntry (rest.get p.1) p.2.2).2 = h) =
          ∑ i : Fin rest.length,
            #((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun uv ↦
              uv.1 ≠ uv.2 ∧
              (hrtsEntry (rest.get i) uv.1).1 = t ∧
              (hrtsEntry (rest.get i) uv.2).1 = 3 ∧
              (hrtsEntry (rest.get i) uv.2).2 = h) := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter]
      rw [h1, Fin.sum_univ_succ, h2]
      rfl
    rw [hsplit]
    congr 1
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hrtsEntry, countHrtsHolePair, ne_eq, not_true_eq_false,
      false_and, ↓reduceIte, Fin.reduceEq, not_false_eq_true, true_and, Bool.and_eq_true,
      beq_iff_eq, and_assoc]
    omega

private lemma countHrtsNh_eq_card (k t1 t2 d : ℕ) (l : List HrtsTriple) :
    countHrtsNh k t1 t2 d l =
      #((Finset.univ : Finset (Fin l.length × Fin 3 × Fin 3)).filter fun p ↦
        p.2.1 ≠ p.2.2 ∧
        (hrtsEntry (l.get p.1) p.2.1).1 = t1 ∧
        (hrtsEntry (l.get p.1) p.2.2).1 = t2 ∧
        ((hrtsEntry (l.get p.1) p.2.2).2 + k - (hrtsEntry (l.get p.1) p.2.1).2) % k = d) := by
  induction l with
  | nil => simp [countHrtsNh]
  | cons tr rest ih =>
    rcases tr with ⟨a, b, c⟩
    simp only [countHrtsNh, ih]
    have hsplit :
        #((Finset.univ : Finset (Fin ((a, b, c) :: rest).length × Fin 3 × Fin 3)).filter fun p ↦
          p.2.1 ≠ p.2.2 ∧
          (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.1).1 = t1 ∧
          (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.2).1 = t2 ∧
          ((hrtsEntry (((a, b, c) :: rest).get p.1) p.2.2).2 + k -
            (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.1).2) % k = d) =
        #((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun uv ↦
          uv.1 ≠ uv.2 ∧
          (hrtsEntry (a, b, c) uv.1).1 = t1 ∧
          (hrtsEntry (a, b, c) uv.2).1 = t2 ∧
          ((hrtsEntry (a, b, c) uv.2).2 + k - (hrtsEntry (a, b, c) uv.1).2) % k = d) +
        #((Finset.univ : Finset (Fin rest.length × Fin 3 × Fin 3)).filter fun p ↦
          p.2.1 ≠ p.2.2 ∧
          (hrtsEntry (rest.get p.1) p.2.1).1 = t1 ∧
          (hrtsEntry (rest.get p.1) p.2.2).1 = t2 ∧
          ((hrtsEntry (rest.get p.1) p.2.2).2 + k -
            (hrtsEntry (rest.get p.1) p.2.1).2) % k = d) := by
      have h1 :
          #((Finset.univ : Finset (Fin ((a, b, c) :: rest).length × Fin 3 × Fin 3)).filter fun p ↦
            p.2.1 ≠ p.2.2 ∧
            (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.1).1 = t1 ∧
            (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.2).1 = t2 ∧
            ((hrtsEntry (((a, b, c) :: rest).get p.1) p.2.2).2 + k -
              (hrtsEntry (((a, b, c) :: rest).get p.1) p.2.1).2) % k = d) =
          ∑ i : Fin (rest.length + 1),
            #((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun uv ↦
              uv.1 ≠ uv.2 ∧
              (hrtsEntry (((a, b, c) :: rest).get i) uv.1).1 = t1 ∧
              (hrtsEntry (((a, b, c) :: rest).get i) uv.2).1 = t2 ∧
              ((hrtsEntry (((a, b, c) :: rest).get i) uv.2).2 + k -
                (hrtsEntry (((a, b, c) :: rest).get i) uv.1).2) % k = d) := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter]
      have h2 :
          #((Finset.univ : Finset (Fin rest.length × Fin 3 × Fin 3)).filter fun p ↦
            p.2.1 ≠ p.2.2 ∧
            (hrtsEntry (rest.get p.1) p.2.1).1 = t1 ∧
            (hrtsEntry (rest.get p.1) p.2.2).1 = t2 ∧
            ((hrtsEntry (rest.get p.1) p.2.2).2 + k -
              (hrtsEntry (rest.get p.1) p.2.1).2) % k = d) =
          ∑ i : Fin rest.length,
            #((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun uv ↦
              uv.1 ≠ uv.2 ∧
              (hrtsEntry (rest.get i) uv.1).1 = t1 ∧
              (hrtsEntry (rest.get i) uv.2).1 = t2 ∧
              ((hrtsEntry (rest.get i) uv.2).2 + k -
                (hrtsEntry (rest.get i) uv.1).2) % k = d) := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter]
      rw [h1, Fin.sum_univ_succ, h2]
      rfl
    rw [hsplit]
    congr 1
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hrtsEntry, countHrtsNhPair, ne_eq, not_true_eq_false,
      false_and, ↓reduceIte, Fin.reduceEq, not_false_eq_true, true_and, Bool.and_eq_true,
      beq_iff_eq, and_assoc]
    omega

/-- Transport of an `HRTS(g; 3)` structure along a bijection `α ≃ Fin g`. -/
private theorem existsHRTS3_of_equiv {α : Type*} [Fintype α] [DecidableEq α] {g : ℕ}
    (e : α ≃ Fin g)
    (fullC : α → Finset (Finset (α ⊕ Fin 3)))
    (pureC : Fin 2 → Finset (Finset α))
    (hfull : ∀ a : α, IsParallelClass (fullC a) ∧ ∀ B ∈ fullC a, #B = 3)
    (hpure : ∀ j : Fin 2, IsParallelClass (pureC j) ∧ ∀ B ∈ pureC j, #B = 3)
    (hdisj : ∀ k₁ k₂ : α ⊕ Fin 2, k₁ ≠ k₂ →
      Disjoint
        (Sum.elim fullC
          (fun j ↦ (pureC j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding) k₁)
        (Sum.elim fullC
          (fun j ↦ (pureC j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding) k₂))
    (hpair : ∀ x y : α ⊕ Fin 3, x ≠ y →
      #(((Finset.univ : Finset (α ⊕ Fin 2)).biUnion
          (Sum.elim fullC fun j ↦
            (pureC j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)).filter
          fun B ↦ x ∈ B ∧ y ∈ B) =
        match x, y with
        | Sum.inr _, Sum.inr _ => 0
        | _, _ => 2) :
    ExistsHRTS3 g := by
  let E : α ⊕ Fin 3 ≃ Fin g ⊕ Fin 3 := Equiv.sumCongr e (Equiv.refl (Fin 3))
  let fullC' : Fin g → Finset (Finset (Fin g ⊕ Fin 3)) := fun i ↦
    (fullC (e.symm i)).map (Finset.mapEmbedding E.toEmbedding).toEmbedding
  let pureC' : Fin 2 → Finset (Finset (Fin g)) := fun j ↦
    (pureC j).map (Finset.mapEmbedding e.toEmbedding).toEmbedding
  have hpure_comm (j : Fin 2) :
      (pureC' j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding =
      ((pureC j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding).map
        (Finset.mapEmbedding E.toEmbedding).toEmbedding := by
    ext B
    simp only [pureC', mem_mapBlocks]
    constructor
    · rintro ⟨A, ⟨C, hC, rfl⟩, rfl⟩
      refine ⟨C.map Function.Embedding.inl, ⟨C, hC, rfl⟩, ?_⟩
      ext (a | h) <;> simp [E]
    · rintro ⟨A, ⟨C, hC, rfl⟩, rfl⟩
      refine ⟨C.map e.toEmbedding, ⟨C, hC, rfl⟩, ?_⟩
      ext (a | h) <;> simp [E]
  refine (existsHRTS3_iff g).mpr
    ⟨fullC', pureC', (isHRTS3_iff g fullC' pureC').mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    refine ⟨?_, ?_⟩
    · have hpar := (hfull (e.symm i)).1
      exact isPartitionOf_univ_iff.mp
        (by
          have h1 := isPartitionOf_map E.toEmbedding (isPartitionOf_univ_iff.mpr hpar)
          have hU : (Finset.univ : Finset (α ⊕ Fin 3)).map E.toEmbedding = Finset.univ := by
            ext z; simp only [mem_map, mem_univ, true_and, iff_true]
            exact ⟨E.symm z, E.apply_symm_apply z⟩
          rwa [hU] at h1)
    · intro B hB
      rcases (mem_mapBlocks E.toEmbedding).mp hB with ⟨A, hA, rfl⟩
      rw [card_map]
      exact (hfull (e.symm i)).2 A hA
  · intro j
    refine ⟨?_, ?_⟩
    · have hpar := (hpure j).1
      exact isPartitionOf_univ_iff.mp
        (by
          have h1 := isPartitionOf_map e.toEmbedding (isPartitionOf_univ_iff.mpr hpar)
          have hU : (Finset.univ : Finset α).map e.toEmbedding = Finset.univ := by
            ext z; simp only [mem_map, mem_univ, true_and, iff_true]
            exact ⟨e.symm z, e.apply_symm_apply z⟩
          rwa [hU] at h1)
    · intro B hB
      rcases (mem_mapBlocks e.toEmbedding).mp hB with ⟨A, hA, rfl⟩
      rw [card_map]
      exact (hpure j).2 A hA
  · intro k₁ k₂ hne
    let eK : α ⊕ Fin 2 ≃ Fin g ⊕ Fin 2 := Equiv.sumCongr e (Equiv.refl (Fin 2))
    have hcls (k : Fin g ⊕ Fin 2) :
        Sum.elim fullC'
          (fun j ↦ (pureC' j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding) k =
        (Sum.elim fullC
          (fun j ↦ (pureC j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)
          (eK.symm k)).map (Finset.mapEmbedding E.toEmbedding).toEmbedding := by
      rcases k with i | j
      · rfl
      · exact hpure_comm j
    rw [hcls k₁, hcls k₂, disjoint_left]
    intro B hB₁ hB₂
    rcases (mem_mapBlocks E.toEmbedding).mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases (mem_mapBlocks E.toEmbedding).mp hB₂ with ⟨A₂, hA₂, hEq⟩
    have hAeq : A₁ = A₂ := (Finset.mapEmbedding E.toEmbedding).injective hEq.symm
    exact disjoint_left.mp (hdisj (eK.symm k₁) (eK.symm k₂) (eK.symm.injective.ne hne))
      hA₁ (hAeq ▸ hA₂)
  · intro x y hxy
    let blocks := (Finset.univ : Finset (α ⊕ Fin 2)).biUnion
      (Sum.elim fullC fun j ↦
        (pureC j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)
    let blocks' := (Finset.univ : Finset (Fin g ⊕ Fin 2)).biUnion
      (Sum.elim fullC' fun j ↦
        (pureC' j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)
    have hbeq : blocks' = blocks.map (Finset.mapEmbedding E.toEmbedding).toEmbedding := by
      ext B
      simp only [blocks', blocks, mem_biUnion, mem_univ, true_and, mem_mapBlocks]
      constructor
      · rintro ⟨i | j, hB⟩
        · rcases (mem_mapBlocks E.toEmbedding).mp hB with ⟨A, hA, rfl⟩
          exact ⟨A, ⟨Sum.inl (e.symm i), hA⟩, rfl⟩
        · dsimp only [Sum.elim_inr] at hB
          rw [hpure_comm j] at hB
          rcases (mem_mapBlocks E.toEmbedding).mp hB with ⟨A, hA, rfl⟩
          exact ⟨A, ⟨Sum.inr j, hA⟩, rfl⟩
      · rintro ⟨A, ⟨a | j, hA⟩, rfl⟩
        · exact ⟨Sum.inl (e a), (mem_mapBlocks E.toEmbedding).mpr ⟨A, by simpa using hA, rfl⟩⟩
        · refine ⟨Sum.inr j, ?_⟩
          dsimp only [Sum.elim_inr]
          rw [hpure_comm j]
          exact (mem_mapBlocks E.toEmbedding).mpr ⟨A, hA, rfl⟩
    change #{B ∈ blocks' | x ∈ B ∧ y ∈ B} = _
    rw [hbeq, card_filter_mapBlocks]
    have hcnt : #(blocks.filter fun A ↦
        x ∈ A.map E.toEmbedding ∧ y ∈ A.map E.toEmbedding) =
        #(blocks.filter fun A ↦ E.symm x ∈ A ∧ E.symm y ∈ A) := by
      congr 1
      ext A
      simp only [mem_filter, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hA, ⟨a, ha, hax⟩, ⟨b, hb, hby⟩⟩
        exact ⟨hA, by simpa [← hax] using ha, by simpa [← hby] using hb⟩
      · rintro ⟨hA, hx, hy⟩
        exact ⟨hA, ⟨E.symm x, hx, E.apply_symm_apply x⟩, ⟨E.symm y, hy, E.apply_symm_apply y⟩⟩
    rw [hcnt, hpair (E.symm x) (E.symm y) (E.symm.injective.ne hxy)]
    rcases x with a | h₁ <;> rcases y with b | h₂ <;> rfl

private def hrtsMkBlock {k : ℕ} (g : ZMod k) (t : HrtsTriple) :
    Finset ((Fin 3 × ZMod k) ⊕ Fin 3) :=
  {shiftHrtsPt g (decodeHrtsPt k (hrtsEntry t 0)),
   shiftHrtsPt g (decodeHrtsPt k (hrtsEntry t 1)),
   shiftHrtsPt g (decodeHrtsPt k (hrtsEntry t 2))}

private lemma mem_hrtsMkBlock {k : ℕ} (g : ZMod k) (t : HrtsTriple)
    (x : (Fin 3 × ZMod k) ⊕ Fin 3) :
    x ∈ hrtsMkBlock g t ↔ ∃ r : Fin 3, x = shiftHrtsPt g (decodeHrtsPt k (hrtsEntry t r)) := by
  simp only [hrtsMkBlock, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨r, rfl⟩
    fin_cases r
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private lemma checkHrtsClass_spec {k : ℕ} [NeZero k] (cls : List HrtsTriple)
    (hc : checkHrtsClass k cls = true) :
    cls.length = k + 1 ∧
    (∀ (i : Fin cls.length) (r : Fin 3), isValidHrtsPt k (hrtsEntry (cls.get i) r)) ∧
    (∀ (i : Fin cls.length), (cls.get i).1.1 < 3 ∧ (cls.get i).2.1.1 < 3) ∧
    Function.Bijective (fun p : Fin cls.length × Fin 3 ↦
      decodeHrtsPt k (hrtsEntry (cls.get p.1) p.2)) := by
  simp only [checkHrtsClass, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨hclen, hcvalid⟩, hcovNH⟩, hcovH⟩
  have hval : ∀ (i : Fin cls.length) (r : Fin 3), isValidHrtsPt k (hrtsEntry (cls.get i) r) := by
    intro i r
    have h := hcvalid (cls.get i) (List.get_mem cls i)
    fin_cases r
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
  have hfirst2 : ∀ i : Fin cls.length, (cls.get i).1.1 < 3 ∧ (cls.get i).2.1.1 < 3 := by
    intro i
    have h := hcvalid (cls.get i) (List.get_mem cls i)
    exact ⟨h.1.2, h.2⟩
  refine ⟨hclen, hval, hfirst2, ?_⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun x ↦ ?_, by simp [Fintype.card_prod, ZMod.card, hclen]; omega⟩
  rcases x with ⟨t, a⟩ | h
  · have hpt := allNatH_eq_true (allNatH_eq_true hcovNH t.1 t.2) a.val (ZMod.val_lt a)
    obtain ⟨i, r, hr⟩ := hasHrtsPt_eq_true hpt
    refine ⟨(i, r), ?_⟩
    dsimp only
    rw [← hr]
    simp [decodeHrtsPt, t.2]
  · have hpt := allNatH_eq_true hcovH h.1 h.2
    obtain ⟨i, r, hr⟩ := hasHrtsPt_eq_true hpt
    refine ⟨(i, r), ?_⟩
    dsimp only
    rw [← hr]
    simp [decodeHrtsPt, Nat.mod_eq_of_lt h.2]

private lemma hrts_block_inj {k : ℕ} [NeZero k] (allSt : List HrtsTriple)
    (hdist : checkHrtsDist k allSt 0 allSt = true)
    (hallSt_val : ∀ (i : Fin allSt.length) (r : Fin 3),
      isValidHrtsPt k (hrtsEntry (allSt.get i) r))
    (hallSt_f2 : ∀ i : Fin allSt.length,
      (allSt.get i).1.1 < 3 ∧ (allSt.get i).2.1.1 < 3) :
    Function.Injective (fun p : Fin allSt.length × ZMod k ↦ hrtsMkBlock p.2 (allSt.get p.1)) := by
  rintro ⟨i₁, g₁⟩ ⟨i₂, g₂⟩ hEq
  dsimp only at hEq
  have hmem0 : shiftHrtsPt g₁ (decodeHrtsPt k (hrtsEntry (allSt.get i₁) 0)) ∈
      hrtsMkBlock g₂ (allSt.get i₂) := hEq ▸ (mem_hrtsMkBlock g₁ _ _).mpr ⟨0, rfl⟩
  rcases (mem_hrtsMkBlock g₂ _ _).mp hmem0 with ⟨r, hr⟩
  have hf1 : (hrtsEntry (allSt.get i₁) 0).1 < 3 := (hallSt_f2 i₁).1
  have hv1 := hallSt_val i₁ 0
  have hv2 := hallSt_val i₂ r
  rcases hv1 with ⟨_, h12⟩ | ⟨hno, _⟩
  · rcases hv2 with ⟨h21, h22⟩ | ⟨h2no, _⟩
    · simp only [decodeHrtsPt, hf1, h21, ↓reduceDIte, shiftHrtsPt, Sum.inl.injEq,
        Prod.mk.injEq, Fin.mk.injEq] at hr
      have ht_eq : (hrtsEntry (allSt.get i₂) r).1 = (allSt.get i₁).1.1 := hr.1.symm
      let d : ZMod k := g₂ - g₁
      have hd_eq :
          d = ((allSt.get i₁).1.2 : ZMod k) - ((hrtsEntry (allSt.get i₂) r).2 : ZMod k) := by
        have hr2 : ((allSt.get i₁).1.2 : ZMod k) + g₁ =
            ((hrtsEntry (allSt.get i₂) r).2 : ZMod k) + g₂ := hr.2
        dsimp [d]; linear_combination -hr2
      have hd_val : d.val = ((allSt.get i₁).1.2 + k - (hrtsEntry (allSt.get i₂) r).2) % k := by
        rw [hd_eq, zmod_sub_valH h22]
      have hteq : hrtsTripleEq k d.val (allSt.get i₁) (allSt.get i₂) = true := by
        have hmemr : ∀ s : Fin 3,
            hrtsEntry (allSt.get i₁) s = shiftPt k d.val (allSt.get i₂).1 ∨
            hrtsEntry (allSt.get i₁) s = shiftPt k d.val (allSt.get i₂).2.1 ∨
            hrtsEntry (allSt.get i₁) s = shiftPt k d.val (allSt.get i₂).2.2 := by
          intro s
          have hms : shiftHrtsPt g₁ (decodeHrtsPt k (hrtsEntry (allSt.get i₁) s)) ∈
              hrtsMkBlock g₂ (allSt.get i₂) := hEq ▸ (mem_hrtsMkBlock g₁ _ _).mpr ⟨s, rfl⟩
          rcases (mem_hrtsMkBlock g₂ _ _).mp hms with ⟨q, hq⟩
          have hshift : decodeHrtsPt k (hrtsEntry (allSt.get i₁) s) =
              decodeHrtsPt k (shiftPt k d.val (hrtsEntry (allSt.get i₂) q)) := by
            rw [decodeHrtsPt_shiftPt d.val (hallSt_val i₂ q), ZMod.natCast_zmod_val]
            have h0 := congrArg (shiftHrtsPt (-g₁)) hq
            rw [shiftHrtsPt_add, add_neg_cancel, shiftHrtsPt_zero, shiftHrtsPt_add] at h0
            simpa [d, sub_eq_add_neg] using h0
          have hval_sh : isValidHrtsPt k (shiftPt k d.val (hrtsEntry (allSt.get i₂) q)) := by
            rcases hallSt_val i₂ q with ⟨ha, _⟩ | ⟨ha, hb⟩
            · left
              simp only [shiftPt, ha, ↓reduceIte, true_and]
              exact Nat.mod_lt _ (NeZero.pos k)
            · right
              have hlt : ¬(hrtsEntry (allSt.get i₂) q).1 < 3 := by omega
              simp only [shiftPt, hlt, ↓reduceIte]
              exact ⟨ha, hb⟩
          have hpeq := decodeHrtsPt_inj (hallSt_val i₁ s) hval_sh hshift
          fin_cases q
          · exact Or.inl hpeq
          · exact Or.inr (Or.inl hpeq)
          · exact Or.inr (Or.inr hpeq)
        have h0 := hmemr 0
        have h1 := hmemr 1
        have h2 := hmemr 2
        simp only [hrtsTripleEq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rcases h0 with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rcases h1 with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rcases h2 with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      have hchk := checkHrtsDist_eq_true hdist i₁ i₂ r ht_eq
      rw [← hd_val] at hchk
      rcases hchk with ⟨hd0, hi⟩ | hfalse
      · have hg : g₁ = g₂ := by
          have hd0' : d = 0 := by rw [← ZMod.natCast_zmod_val d, hd0, Nat.cast_zero]
          dsimp [d] at hd0'
          exact (sub_eq_zero.mp hd0').symm
        exact Prod.ext (Fin.ext (by simpa using hi)) hg
      · exact absurd hteq (by rw [hfalse]; decide)
    · have h2lt : ¬(hrtsEntry (allSt.get i₂) r).1 < 3 := by omega
      simp only [decodeHrtsPt, hf1, h2lt, ↓reduceDIte, shiftHrtsPt] at hr
      exact nomatch hr
  · omega

private lemma hrts_pair_nh_hole {k : ℕ} [NeZero k] (allSt : List HrtsTriple)
    (hhole : allNatH 3 (fun t ↦ allNatH 3 (fun h ↦ countHrtsHole t h allSt == 2)) = true)
    (hallSt_val : ∀ (i : Fin allSt.length) (r : Fin 3),
      isValidHrtsPt k (hrtsEntry (allSt.get i) r))
    (hallSt_distinct : ∀ (i : Fin allSt.length) (r₁ r₂ : Fin 3), r₁ ≠ r₂ →
      decodeHrtsPt k (hrtsEntry (allSt.get i) r₁) ≠
        decodeHrtsPt k (hrtsEntry (allSt.get i) r₂))
    (t : Fin 3) (x₀ : ZMod k) (h : Fin 3) :
    #((Finset.univ : Finset (Fin allSt.length × ZMod k)).filter fun p ↦
      Sum.inl (t, x₀) ∈ hrtsMkBlock p.2 (allSt.get p.1) ∧
      Sum.inr h ∈ hrtsMkBlock p.2 (allSt.get p.1)) = 2 := by
  let S := (Finset.univ : Finset (Fin allSt.length × Fin 3 × Fin 3)).filter fun p ↦
    p.2.1 ≠ p.2.2 ∧
    (hrtsEntry (allSt.get p.1) p.2.1).1 = t.1 ∧
    (hrtsEntry (allSt.get p.1) p.2.2).1 = 3 ∧
    (hrtsEntry (allSt.get p.1) p.2.2).2 = h.1
  have hbijS :
      #((Finset.univ : Finset (Fin allSt.length × ZMod k)).filter fun p ↦
        Sum.inl (t, x₀) ∈ hrtsMkBlock p.2 (allSt.get p.1) ∧
        Sum.inr h ∈ hrtsMkBlock p.2 (allSt.get p.1)) = #S := by
    refine (Finset.card_bij
      (fun q _ ↦ (q.1, x₀ - ((hrtsEntry (allSt.get q.1) q.2.1).2 : ZMod k)))
      ?_ ?_ ?_).symm
    · rintro ⟨i, r₁, r₂⟩ hq
      simp only [S, mem_filter, mem_univ, true_and] at hq
      rcases hq with ⟨_, ht1, ht2, hh⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · refine (mem_hrtsMkBlock _ _ _).mpr ⟨r₁, ?_⟩
        simp only [decodeHrtsPt, ht1, t.2, ↓reduceDIte, shiftHrtsPt, Sum.inl.injEq,
          Prod.mk.injEq, true_and]
        ring
      · refine (mem_hrtsMkBlock _ _ _).mpr ⟨r₂, ?_⟩
        have hlt : ¬(hrtsEntry (allSt.get i) r₂).1 < 3 := by omega
        simp only [decodeHrtsPt, hlt, ↓reduceDIte, shiftHrtsPt, hh, Nat.mod_eq_of_lt h.2]
    · rintro ⟨i₁, a₁, b₁⟩ h1 ⟨i₂, a₂, b₂⟩ h2 hEq
      have hi : i₁ = i₂ := congrArg Prod.fst hEq
      subst hi
      have hg : x₀ - ((hrtsEntry (allSt.get i₁) a₁).2 : ZMod k) =
          x₀ - ((hrtsEntry (allSt.get i₁) a₂).2 : ZMod k) := congrArg Prod.snd hEq
      have ha_z : ((hrtsEntry (allSt.get i₁) a₁).2 : ZMod k) =
          ((hrtsEntry (allSt.get i₁) a₂).2 : ZMod k) := by linear_combination -hg
      simp only [S, mem_filter, mem_univ, true_and] at h1 h2
      have ha_eq : decodeHrtsPt k (hrtsEntry (allSt.get i₁) a₁) =
          decodeHrtsPt k (hrtsEntry (allSt.get i₁) a₂) := by
        simp only [decodeHrtsPt, h1.2.1, h2.2.1, t.2, ↓reduceDIte, Sum.inl.injEq,
          Prod.mk.injEq, true_and]
        exact ha_z
      have ha : a₁ = a₂ := by
        by_contra hne; exact hallSt_distinct i₁ a₁ a₂ hne ha_eq
      subst ha
      have hb_eq : decodeHrtsPt k (hrtsEntry (allSt.get i₁) b₁) =
          decodeHrtsPt k (hrtsEntry (allSt.get i₁) b₂) := by
        have hlt1 : ¬(hrtsEntry (allSt.get i₁) b₁).1 < 3 := by omega
        have hlt2 : ¬(hrtsEntry (allSt.get i₁) b₂).1 < 3 := by omega
        simp only [decodeHrtsPt, hlt1, hlt2, ↓reduceDIte, h1.2.2.2, h2.2.2.2]
      have hb : b₁ = b₂ := by
        by_contra hne; exact hallSt_distinct i₁ b₁ b₂ hne hb_eq
      subst hb
      rfl
    · rintro ⟨i, g⟩ hp
      rcases mem_filter.mp hp with ⟨_, h1, h2⟩
      rcases (mem_hrtsMkBlock g _ _).mp h1 with ⟨r₁, hr₁⟩
      rcases (mem_hrtsMkBlock g _ _).mp h2 with ⟨r₂, hr₂⟩
      have hrne : r₁ ≠ r₂ := by
        rintro rfl
        exact nomatch (hr₁.trans hr₂.symm)
      rcases hallSt_val i r₁ with ⟨h11, _⟩ | ⟨h1no, _⟩
      · rcases hallSt_val i r₂ with ⟨h21, _⟩ | ⟨h2eq, h2lt⟩
        · simp only [decodeHrtsPt, h21, ↓reduceDIte, shiftHrtsPt] at hr₂
          exact nomatch hr₂
        · have h2nlt : ¬(hrtsEntry (allSt.get i) r₂).1 < 3 := by omega
          simp only [decodeHrtsPt, h11, h2nlt, ↓reduceDIte, shiftHrtsPt, Sum.inl.injEq,
            Sum.inr.injEq, Prod.mk.injEq, Nat.mod_eq_of_lt h2lt] at hr₁ hr₂
          exact ⟨(i, r₁, r₂),
            mem_filter.mpr ⟨mem_univ _, hrne, congrArg Fin.val hr₁.1.symm, h2eq,
              congrArg Fin.val hr₂.symm⟩,
            Prod.ext rfl (by linear_combination hr₁.2)⟩
      · have h1nlt : ¬(hrtsEntry (allSt.get i) r₁).1 < 3 := by omega
        simp only [decodeHrtsPt, h1nlt, ↓reduceDIte, shiftHrtsPt] at hr₁
        exact nomatch hr₁
  rw [hbijS, ← countHrtsHole_eq_card]
  have hchk := allNatH_eq_true (allNatH_eq_true hhole t.1 t.2) h.1 h.2
  exact beq_iff_eq.mp hchk

private lemma hrts_pair_nh_nh {k : ℕ} [NeZero k] (allSt : List HrtsTriple)
    (hnh : allNatH 3 (fun t1 ↦ allNatH 3 (fun t2 ↦ allNatH k (fun d ↦
      (t1 == t2 && d == 0) || (countHrtsNh k t1 t2 d allSt == 2)))) = true)
    (hallSt_val : ∀ (i : Fin allSt.length) (r : Fin 3),
      isValidHrtsPt k (hrtsEntry (allSt.get i) r))
    (hallSt_distinct : ∀ (i : Fin allSt.length) (r₁ r₂ : Fin 3), r₁ ≠ r₂ →
      decodeHrtsPt k (hrtsEntry (allSt.get i) r₁) ≠
        decodeHrtsPt k (hrtsEntry (allSt.get i) r₂))
    (t₁ t₂ : Fin 3) (x₁ x₂ : ZMod k)
    (hxy : (Sum.inl (t₁, x₁) : (Fin 3 × ZMod k) ⊕ Fin 3) ≠ Sum.inl (t₂, x₂)) :
    #((Finset.univ : Finset (Fin allSt.length × ZMod k)).filter fun p ↦
      Sum.inl (t₁, x₁) ∈ hrtsMkBlock p.2 (allSt.get p.1) ∧
      Sum.inl (t₂, x₂) ∈ hrtsMkBlock p.2 (allSt.get p.1)) = 2 := by
  let d : ℕ := (x₂ - x₁).val
  have hd_ne : ¬(t₁.1 = t₂.1 ∧ d = 0) := by
    rintro ⟨ht, hd0⟩
    have hx : x₁ = x₂ := by
      have h0 : x₂ - x₁ = 0 := by
        rw [← ZMod.natCast_zmod_val (x₂ - x₁)]
        change (d : ZMod k) = 0
        rw [hd0, Nat.cast_zero]
      exact (sub_eq_zero.mp h0).symm
    exact hxy (congrArg Sum.inl (Prod.ext (Fin.ext ht) hx))
  let S := (Finset.univ : Finset (Fin allSt.length × Fin 3 × Fin 3)).filter fun p ↦
    p.2.1 ≠ p.2.2 ∧
    (hrtsEntry (allSt.get p.1) p.2.1).1 = t₁.1 ∧
    (hrtsEntry (allSt.get p.1) p.2.2).1 = t₂.1 ∧
    ((hrtsEntry (allSt.get p.1) p.2.2).2 + k - (hrtsEntry (allSt.get p.1) p.2.1).2) % k = d
  have hbijS :
      #((Finset.univ : Finset (Fin allSt.length × ZMod k)).filter fun p ↦
        Sum.inl (t₁, x₁) ∈ hrtsMkBlock p.2 (allSt.get p.1) ∧
        Sum.inl (t₂, x₂) ∈ hrtsMkBlock p.2 (allSt.get p.1)) = #S := by
    refine (Finset.card_bij
      (fun q _ ↦ (q.1, x₁ - ((hrtsEntry (allSt.get q.1) q.2.1).2 : ZMod k)))
      ?_ ?_ ?_).symm
    · rintro ⟨i, r₁, r₂⟩ hq
      simp only [S, mem_filter, mem_univ, true_and] at hq
      rcases hq with ⟨_, ht1, ht2, hdiff⟩
      have hv1 : (hrtsEntry (allSt.get i) r₁).2 < k := by
        rcases hallSt_val i r₁ with ⟨_, hlt⟩ | ⟨h3, _⟩
        · exact hlt
        · omega
      have hsub : ((hrtsEntry (allSt.get i) r₂).2 : ZMod k) -
          ((hrtsEntry (allSt.get i) r₁).2 : ZMod k) = x₂ - x₁ := by
        rw [← ZMod.natCast_zmod_val (((hrtsEntry (allSt.get i) r₂).2 : ZMod k) - _),
          zmod_sub_valH hv1, hdiff, ZMod.natCast_zmod_val]
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · refine (mem_hrtsMkBlock _ _ _).mpr ⟨r₁, ?_⟩
        simp only [decodeHrtsPt, ht1, t₁.2, ↓reduceDIte, shiftHrtsPt, Sum.inl.injEq,
          Prod.mk.injEq, true_and]
        ring
      · refine (mem_hrtsMkBlock _ _ _).mpr ⟨r₂, ?_⟩
        simp only [decodeHrtsPt, ht2, t₂.2, ↓reduceDIte, shiftHrtsPt, Sum.inl.injEq,
          Prod.mk.injEq, true_and]
        linear_combination -hsub
    · rintro ⟨i₁, a₁, b₁⟩ h1 ⟨i₂, a₂, b₂⟩ h2 hEq
      have hi : i₁ = i₂ := congrArg Prod.fst hEq
      subst hi
      have hg : x₁ - ((hrtsEntry (allSt.get i₁) a₁).2 : ZMod k) =
          x₁ - ((hrtsEntry (allSt.get i₁) a₂).2 : ZMod k) := congrArg Prod.snd hEq
      have ha_z : ((hrtsEntry (allSt.get i₁) a₁).2 : ZMod k) =
          ((hrtsEntry (allSt.get i₁) a₂).2 : ZMod k) := by linear_combination -hg
      simp only [S, mem_filter, mem_univ, true_and] at h1 h2
      have ha_eq : decodeHrtsPt k (hrtsEntry (allSt.get i₁) a₁) =
          decodeHrtsPt k (hrtsEntry (allSt.get i₁) a₂) := by
        simp only [decodeHrtsPt, h1.2.1, h2.2.1, t₁.2, ↓reduceDIte, Sum.inl.injEq,
          Prod.mk.injEq, true_and]
        exact ha_z
      have ha : a₁ = a₂ := by
        by_contra hne; exact hallSt_distinct i₁ a₁ a₂ hne ha_eq
      subst ha
      have hv1 : (hrtsEntry (allSt.get i₁) a₁).2 < k := by
        rcases hallSt_val i₁ a₁ with ⟨_, hlt⟩ | ⟨h3, _⟩
        · exact hlt
        · omega
      have hb_z : ((hrtsEntry (allSt.get i₁) b₁).2 : ZMod k) =
          ((hrtsEntry (allSt.get i₁) b₂).2 : ZMod k) := by
        have hd1 : ((hrtsEntry (allSt.get i₁) b₁).2 : ZMod k) -
            ((hrtsEntry (allSt.get i₁) a₁).2 : ZMod k) =
            ((hrtsEntry (allSt.get i₁) b₂).2 : ZMod k) -
            ((hrtsEntry (allSt.get i₁) a₁).2 : ZMod k) := by
          rw [← ZMod.natCast_zmod_val (((hrtsEntry (allSt.get i₁) b₁).2 : ZMod k) - _),
            ← ZMod.natCast_zmod_val (((hrtsEntry (allSt.get i₁) b₂).2 : ZMod k) - _),
            zmod_sub_valH hv1, zmod_sub_valH hv1, h1.2.2.2, h2.2.2.2]
        linear_combination hd1
      have hb_eq : decodeHrtsPt k (hrtsEntry (allSt.get i₁) b₁) =
          decodeHrtsPt k (hrtsEntry (allSt.get i₁) b₂) := by
        simp only [decodeHrtsPt, h1.2.2.1, h2.2.2.1, t₂.2, ↓reduceDIte, Sum.inl.injEq,
          Prod.mk.injEq, true_and]
        exact hb_z
      have hb : b₁ = b₂ := by
        by_contra hne; exact hallSt_distinct i₁ b₁ b₂ hne hb_eq
      subst hb
      rfl
    · rintro ⟨i, g⟩ hp
      rcases mem_filter.mp hp with ⟨_, h1, h2⟩
      rcases (mem_hrtsMkBlock g _ _).mp h1 with ⟨r₁, hr₁⟩
      rcases (mem_hrtsMkBlock g _ _).mp h2 with ⟨r₂, hr₂⟩
      have hrne : r₁ ≠ r₂ := by
        rintro rfl
        exact hxy (hr₁.trans hr₂.symm)
      rcases hallSt_val i r₁ with ⟨h11, h12⟩ | ⟨h1no, _⟩
      · rcases hallSt_val i r₂ with ⟨h21, h22⟩ | ⟨h2no, _⟩
        · simp only [decodeHrtsPt, h11, h21, ↓reduceDIte, shiftHrtsPt, Sum.inl.injEq,
            Prod.mk.injEq] at hr₁ hr₂
          refine ⟨(i, r₁, r₂),
            mem_filter.mpr ⟨mem_univ _, hrne, congrArg Fin.val hr₁.1.symm,
              congrArg Fin.val hr₂.1.symm, ?_⟩,
            Prod.ext rfl (by linear_combination hr₁.2)⟩
          rw [← zmod_sub_valH h12]
          have hsub : ((hrtsEntry (allSt.get i) r₂).2 : ZMod k) -
              ((hrtsEntry (allSt.get i) r₁).2 : ZMod k) = x₂ - x₁ := by
            linear_combination -hr₂.2 + hr₁.2
          rw [hsub]
        · have h2lt : ¬(hrtsEntry (allSt.get i) r₂).1 < 3 := by omega
          simp only [decodeHrtsPt, h2lt, ↓reduceDIte, shiftHrtsPt] at hr₂
          exact nomatch hr₂
      · have h1lt : ¬(hrtsEntry (allSt.get i) r₁).1 < 3 := by omega
        simp only [decodeHrtsPt, h1lt, ↓reduceDIte, shiftHrtsPt] at hr₁
        exact nomatch hr₁
  rw [hbijS, ← countHrtsNh_eq_card]
  have hchk := allNatH_eq_true (allNatH_eq_true (allNatH_eq_true hnh t₁.1 t₁.2) t₂.1 t₂.2)
    d (ZMod.val_lt _)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
  exact hchk.resolve_left hd_ne

/-- Soundness of `checkHrts`: passing cyclic starter classes on `(Fin 3 × ZMod k) ⊕ Fin 3`
yields a simple holey resolvable twofold triple system $\mathrm{HRTS}(3k; 3)$. -/
private theorem existsHRTS3_of_cyclicStarter (k : ℕ) (c0 c1 c2 : List HrtsTriple)
    (hcheck : checkHrts k c0 c1 c2 = true) : ExistsHRTS3 (3 * k) := by
  let allSt : List HrtsTriple :=
    c0 ++ c1 ++ c2 ++ [((0, 0), (1, 0), (2, 0)), ((0, 0), (1, 1), (2, 2))]
  simp only [checkHrts, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨hk3, hc0⟩, hc1⟩, hc2⟩, hdist⟩, hhole⟩, hnh⟩
  have : NeZero k := ⟨by omega⟩
  obtain ⟨hc0_len, hc0_val, hc0_f2, hc0_bij⟩ := checkHrtsClass_spec c0 hc0
  obtain ⟨hc1_len, hc1_val, hc1_f2, hc1_bij⟩ := checkHrtsClass_spec c1 hc1
  obtain ⟨hc2_len, hc2_val, hc2_f2, hc2_bij⟩ := checkHrtsClass_spec c2 hc2
  let clsOf : Fin 3 → List HrtsTriple := ![c0, c1, c2]
  have hcls_bij (c : Fin 3) :
      Function.Bijective (fun p : Fin (clsOf c).length × Fin 3 ↦
        decodeHrtsPt k (hrtsEntry ((clsOf c).get p.1) p.2)) := by
    fin_cases c <;> assumption
  have hallSt_val : ∀ (i : Fin allSt.length) (r : Fin 3),
      isValidHrtsPt k (hrtsEntry (allSt.get i) r) := by
    intro i r
    have hmem : allSt.get i ∈ allSt := List.get_mem allSt i
    simp only [allSt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((h | h) | h) | (hEq | hEq)
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h; rw [← hj]; exact hc0_val j r
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h; rw [← hj]; exact hc1_val j r
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h; rw [← hj]; exact hc2_val j r
    · rw [hEq]; fin_cases r <;> left <;> simp [hrtsEntry] <;> omega
    · rw [hEq]; fin_cases r <;> left <;> simp [hrtsEntry] <;> omega
  have hallSt_f2 : ∀ i : Fin allSt.length, (allSt.get i).1.1 < 3 ∧ (allSt.get i).2.1.1 < 3 := by
    intro i
    have hmem : allSt.get i ∈ allSt := List.get_mem allSt i
    simp only [allSt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((h | h) | h) | (hEq | hEq)
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h; rw [← hj]; exact hc0_f2 j
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h; rw [← hj]; exact hc1_f2 j
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h; rw [← hj]; exact hc2_f2 j
    · rw [hEq]; exact ⟨by decide, by decide⟩
    · rw [hEq]; exact ⟨by decide, by decide⟩
  have hallSt_distinct : ∀ (i : Fin allSt.length) (r₁ r₂ : Fin 3), r₁ ≠ r₂ →
      decodeHrtsPt k (hrtsEntry (allSt.get i) r₁) ≠
        decodeHrtsPt k (hrtsEntry (allSt.get i) r₂) := by
    intro i r₁ r₂ hne
    have hmem : allSt.get i ∈ allSt := List.get_mem allSt i
    simp only [allSt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((h | h) | h) | (hEq | hEq)
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h; rw [← hj]
      intro h0
      exact hne (congrArg Prod.snd (hc0_bij.1 (a₁ := (j, r₁)) (a₂ := (j, r₂)) h0))
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h; rw [← hj]
      intro h0
      exact hne (congrArg Prod.snd (hc1_bij.1 (a₁ := (j, r₁)) (a₂ := (j, r₂)) h0))
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h; rw [← hj]
      intro h0
      exact hne (congrArg Prod.snd (hc2_bij.1 (a₁ := (j, r₁)) (a₂ := (j, r₂)) h0))
    · rw [hEq]
      fin_cases r₁ <;> fin_cases r₂ <;> simp [hrtsEntry, decodeHrtsPt] at hne ⊢
    · rw [hEq]
      fin_cases r₁ <;> fin_cases r₂ <;> simp [hrtsEntry, decodeHrtsPt] at hne ⊢
  have hblock_inj := hrts_block_inj allSt hdist hallSt_val hallSt_f2
  let fullC : Fin 3 × ZMod k → Finset (Finset ((Fin 3 × ZMod k) ⊕ Fin 3)) := fun ⟨c, g⟩ ↦
    (Finset.univ : Finset (Fin (clsOf c).length)).image fun j ↦ hrtsMkBlock g ((clsOf c).get j)
  let pureBlock0 (g : ZMod k) : Finset (Fin 3 × ZMod k) := {(0, g), (1, g), (2, g)}
  let pureBlock1 (g : ZMod k) : Finset (Fin 3 × ZMod k) := {(0, g), (1, g + 1), (2, g + 2)}
  let pureC : Fin 2 → Finset (Finset (Fin 3 × ZMod k)) := fun j ↦
    match j with
    | ⟨0, _⟩ => (Finset.univ : Finset (ZMod k)).image pureBlock0
    | ⟨1, _⟩ => (Finset.univ : Finset (ZMod k)).image pureBlock1
  have hpure0_map (g : ZMod k) :
      (pureBlock0 g).map Function.Embedding.inl =
        hrtsMkBlock g ((0, 0), (1, 0), (2, 0)) := by
    ext x
    have h0 : (0 : ℕ) < 3 := by decide
    have h1 : (1 : ℕ) < 3 := by decide
    have h2 : (2 : ℕ) < 3 := by decide
    simp only [pureBlock0, hrtsMkBlock, hrtsEntry, decodeHrtsPt, h0, h1, h2, ↓reduceDIte,
      shiftHrtsPt, mem_map, mem_insert, mem_singleton, Function.Embedding.inl_apply,
      Nat.cast_zero, zero_add]
    constructor
    · rintro ⟨a, (rfl | rfl | rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨(0, g), Or.inl rfl, rfl⟩
      · exact ⟨(1, g), Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨(2, g), Or.inr (Or.inr rfl), rfl⟩
  have hpure1_map (g : ZMod k) :
      (pureBlock1 g).map Function.Embedding.inl =
        hrtsMkBlock g ((0, 0), (1, 1), (2, 2)) := by
    ext x
    have h0 : (0 : ℕ) < 3 := by decide
    have h1 : (1 : ℕ) < 3 := by decide
    have h2 : (2 : ℕ) < 3 := by decide
    simp only [pureBlock1, hrtsMkBlock, hrtsEntry, decodeHrtsPt, h0, h1, h2, ↓reduceDIte,
      shiftHrtsPt, mem_map, mem_insert, mem_singleton, Function.Embedding.inl_apply,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]
    constructor
    · rintro ⟨a, (rfl | rfl | rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp [add_comm]))
      · exact Or.inr (Or.inr (by simp [add_comm]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨(0, g), Or.inl rfl, rfl⟩
      · exact ⟨(1, g + 1), Or.inr (Or.inl rfl), by simp [add_comm]⟩
      · exact ⟨(2, g + 2), Or.inr (Or.inr rfl), by simp [add_comm]⟩
  have hallSt_len : allSt.length = c0.length + c1.length + c2.length + 2 := by
    simp [allSt]; omega
  let idxOfFull (c : Fin 3) (j : Fin (clsOf c).length) : Fin allSt.length :=
    match c with
    | ⟨0, _⟩ => ⟨j.1, by simp [allSt]; have := j.2; simp [clsOf] at this; omega⟩
    | ⟨1, _⟩ => ⟨c0.length + j.1, by simp [allSt]; have := j.2; simp [clsOf] at this; omega⟩
    | ⟨2, _⟩ => ⟨c0.length + c1.length + j.1,
        by simp [allSt]; have := j.2; simp [clsOf] at this; omega⟩
  let idxOfPure (u : Fin 2) : Fin allSt.length :=
    match u with
    | ⟨0, _⟩ => ⟨c0.length + c1.length + c2.length, by omega⟩
    | ⟨1, _⟩ => ⟨c0.length + c1.length + c2.length + 1, by omega⟩
  have hget_full (c : Fin 3) (j : Fin (clsOf c).length) :
      allSt.get (idxOfFull c j) = (clsOf c).get j := by
    fin_cases c
    · simp only [allSt, idxOfFull, clsOf, List.get_eq_getElem]
      have hj : j.1 < c0.length := j.2
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left hj]
      rfl
    · simp only [allSt, idxOfFull, clsOf, List.get_eq_getElem]
      have hj : j.1 < c1.length := j.2
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rfl
    · simp only [allSt, idxOfFull, clsOf, List.get_eq_getElem]
      have hj : j.1 < c2.length := j.2
      rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp)]
      simp only [List.length_append, Nat.add_sub_cancel_left]
      rfl
  have hget_pure0 : allSt.get (idxOfPure 0) = ((0, 0), (1, 0), (2, 0)) := by
    simp only [allSt, idxOfPure, List.get_eq_getElem]
    rw [List.getElem_append_right (by simp; omega)]
    have hsub : c0.length + c1.length + c2.length - (c0 ++ c1 ++ c2).length = 0 := by simp; omega
    simp only [hsub, List.getElem_cons_zero]
  have hget_pure1 : allSt.get (idxOfPure 1) = ((0, 0), (1, 1), (2, 2)) := by
    simp only [allSt, idxOfPure, List.get_eq_getElem]
    rw [List.getElem_append_right (by simp; omega)]
    have hsub : c0.length + c1.length + c2.length + 1 - (c0 ++ c1 ++ c2).length = 1 := by
      simp; omega
    simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
  have hblocks_eq :
      (Finset.univ : Finset ((Fin 3 × ZMod k) ⊕ Fin 2)).biUnion
        (Sum.elim fullC fun j ↦
          (pureC j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding) =
      (Finset.univ : Finset (Fin allSt.length × ZMod k)).image
        fun p ↦ hrtsMkBlock p.2 (allSt.get p.1) := by
    ext B
    simp only [mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨⟨c, g⟩ | u, hB⟩
      · rcases mem_image.mp hB with ⟨j, _, rfl⟩
        exact ⟨(idxOfFull c j, g), by rw [hget_full]⟩
      · rcases (mem_mapBlocks Function.Embedding.inl).mp hB with ⟨A, hA, rfl⟩
        fin_cases u
        · rcases mem_image.mp hA with ⟨g, _, rfl⟩
          exact ⟨(idxOfPure 0, g), by rw [hget_pure0, hpure0_map]⟩
        · rcases mem_image.mp hA with ⟨g, _, rfl⟩
          exact ⟨(idxOfPure 1, g), by rw [hget_pure1, hpure1_map]⟩
    · rintro ⟨⟨i, g⟩, rfl⟩
      by_cases h0 : i.1 < c0.length
      · refine ⟨Sum.inl (0, g), mem_image.mpr ⟨⟨i.1, h0⟩, mem_univ _, ?_⟩⟩
        rw [← hget_full 0 ⟨i.1, h0⟩]
      · by_cases h1 : i.1 < c0.length + c1.length
        · have hj1 : i.1 - c0.length < (clsOf 1).length := by simp [clsOf]; omega
          refine ⟨Sum.inl (1, g), mem_image.mpr ⟨⟨i.1 - c0.length, hj1⟩, mem_univ _, ?_⟩⟩
          rw [← hget_full 1 ⟨i.1 - c0.length, hj1⟩]
          congr 2; apply Fin.ext; dsimp [idxOfFull]; omega
        · by_cases h2 : i.1 < c0.length + c1.length + c2.length
          · have hj2 : i.1 - (c0.length + c1.length) < (clsOf 2).length := by simp [clsOf]; omega
            refine ⟨Sum.inl (2, g), mem_image.mpr
              ⟨⟨i.1 - (c0.length + c1.length), hj2⟩, mem_univ _, ?_⟩⟩
            rw [← hget_full 2 ⟨i.1 - (c0.length + c1.length), hj2⟩]
            congr 2; apply Fin.ext; dsimp [idxOfFull]; omega
          · by_cases h3 : i.1 = c0.length + c1.length + c2.length
            · refine ⟨Sum.inr 0, (mem_mapBlocks Function.Embedding.inl).mpr
                ⟨pureBlock0 g, mem_image_of_mem _ (mem_univ g), ?_⟩⟩
              rw [hpure0_map, ← hget_pure0]
              congr 2; apply Fin.ext; dsimp [idxOfPure]; omega
            · refine ⟨Sum.inr 1, (mem_mapBlocks Function.Embedding.inl).mpr
                ⟨pureBlock1 g, mem_image_of_mem _ (mem_univ g), ?_⟩⟩
              rw [hpure1_map, ← hget_pure1]
              congr 2; apply Fin.ext; dsimp [idxOfPure]; omega
  let eNH : Fin 3 × ZMod k ≃ Fin (3 * k) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, ZMod.card])
  refine existsHRTS3_of_equiv eNH fullC pureC ?_ ?_ ?_ ?_
  · rintro ⟨c, g⟩
    have hcardB (j : Fin (clsOf c).length) : #(hrtsMkBlock g ((clsOf c).get j)) = 3 := by
      rw [← hget_full c j]
      have hne : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
          shiftHrtsPt g (decodeHrtsPt k (hrtsEntry (allSt.get (idxOfFull c j)) r₁)) ≠
            shiftHrtsPt g (decodeHrtsPt k (hrtsEntry (allSt.get (idxOfFull c j)) r₂)) :=
        fun r₁ r₂ h hEq ↦ hallSt_distinct (idxOfFull c j) r₁ r₂ h ((shiftHrtsPt_bij g).1 hEq)
      rw [hrtsMkBlock, card_insert_of_notMem, card_pair (hne 1 2 (by decide))]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩
    refine ⟨_root_.BlockDesign.isParallelClass_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro B hB
      rcases mem_image.mp hB with ⟨j, _, rfl⟩
      exact card_pos.mp (by rw [hcardB]; omega)
    · intro B₁ hB₁ B₂ hB₂ hne
      rcases mem_image.mp (mem_coe.mp hB₁) with ⟨j₁, _, rfl⟩
      rcases mem_image.mp (mem_coe.mp hB₂) with ⟨j₂, _, rfl⟩
      simp only [Function.onFun, id_eq, disjoint_left]
      intro x hx₁ hx₂
      rcases (mem_hrtsMkBlock g _ x).mp hx₁ with ⟨r₁, rfl⟩
      rcases (mem_hrtsMkBlock g _ _).mp hx₂ with ⟨r₂, hr₂⟩
      have hdec := (shiftHrtsPt_bij g).1 hr₂
      have hj := congrArg Prod.fst ((hcls_bij c).1 (a₁ := (j₁, r₁)) (a₂ := (j₂, r₂)) hdec)
      exact hne (congrArg (fun j ↦ hrtsMkBlock g ((clsOf c).get j)) hj)
    · intro x
      obtain ⟨⟨j, r⟩, hjr⟩ := (hcls_bij c).2 (shiftHrtsPt (-g) x)
      dsimp only at hjr
      refine ⟨hrtsMkBlock g ((clsOf c).get j), mem_image_of_mem _ (mem_univ j),
        (mem_hrtsMkBlock g _ x).mpr ⟨r, ?_⟩⟩
      rw [hjr, shiftHrtsPt_add, neg_add_cancel, shiftHrtsPt_zero]
    · intro B hB
      rcases mem_image.mp hB with ⟨j, _, rfl⟩
      exact hcardB j
  · intro u
    fin_cases u
    · have hcard0 (g : ZMod k) : #(pureBlock0 g) = 3 := by
        rw [card_insert_of_notMem, card_pair] <;> simp
      refine ⟨_root_.BlockDesign.isParallelClass_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro B hB
        rcases mem_image.mp hB with ⟨g, _, rfl⟩
        exact card_pos.mp (by rw [hcard0]; omega)
      · intro B₁ hB₁ B₂ hB₂ hne
        rcases mem_image.mp (mem_coe.mp hB₁) with ⟨g₁, _, rfl⟩
        rcases mem_image.mp (mem_coe.mp hB₂) with ⟨g₂, _, rfl⟩
        simp only [Function.onFun, id_eq, disjoint_left]
        intro ⟨t, x⟩ hx₁ hx₂
        simp only [pureBlock0, mem_insert, mem_singleton, Prod.mk.injEq] at hx₁ hx₂
        have hg1 : x = g₁ := by rcases hx₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        have hg2 : x = g₂ := by rcases hx₂ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        exact hne (congrArg pureBlock0 (hg1.symm.trans hg2))
      · rintro ⟨t, x⟩
        refine ⟨pureBlock0 x, mem_image_of_mem _ (mem_univ x), ?_⟩
        fin_cases t <;> simp [pureBlock0]
      · intro B hB
        rcases mem_image.mp hB with ⟨g, _, rfl⟩
        exact hcard0 g
    · have hcard1 (g : ZMod k) : #(pureBlock1 g) = 3 := by
        rw [card_insert_of_notMem, card_pair] <;> simp
      refine ⟨_root_.BlockDesign.isParallelClass_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro B hB
        rcases mem_image.mp hB with ⟨g, _, rfl⟩
        exact card_pos.mp (by rw [hcard1]; omega)
      · intro B₁ hB₁ B₂ hB₂ hne
        rcases mem_image.mp (mem_coe.mp hB₁) with ⟨g₁, _, rfl⟩
        rcases mem_image.mp (mem_coe.mp hB₂) with ⟨g₂, _, rfl⟩
        simp only [Function.onFun, id_eq, disjoint_left]
        intro ⟨t, x⟩ hx₁ hx₂
        simp only [pureBlock1, mem_insert, mem_singleton, Prod.mk.injEq] at hx₁ hx₂
        have hgeq : g₁ = g₂ := by
          rcases hx₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
            rcases hx₂ with ⟨ht, h2⟩ | ⟨ht, h2⟩ | ⟨ht, h2⟩ <;>
            first | exact absurd ht (by decide) | (linear_combination h2 - h1)
        exact hne (congrArg pureBlock1 hgeq)
      · rintro ⟨t, x⟩
        fin_cases t
        · exact ⟨pureBlock1 x, mem_image_of_mem _ (mem_univ _), by simp [pureBlock1]⟩
        · exact ⟨pureBlock1 (x - 1), mem_image_of_mem _ (mem_univ _), by simp [pureBlock1]⟩
        · exact ⟨pureBlock1 (x - 2), mem_image_of_mem _ (mem_univ _), by simp [pureBlock1]⟩
      · intro B hB
        rcases mem_image.mp hB with ⟨g, _, rfl⟩
        exact hcard1 g
  · intro k₁ k₂ hne
    rw [disjoint_left]
    intro B hB₁ hB₂
    have hidx_ne_full (c₁ c₂ : Fin 3) (j₁ : Fin (clsOf c₁).length) (j₂ : Fin (clsOf c₂).length)
        (hc : c₁ ≠ c₂) : idxOfFull c₁ j₁ ≠ idxOfFull c₂ j₂ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      have hj1 := j₁.2; have hj2 := j₂.2
      fin_cases c₁ <;> fin_cases c₂ <;> simp [idxOfFull, clsOf] at hc hv hj1 hj2 <;> omega
    have hidx_full_ne_pure (c : Fin 3) (j : Fin (clsOf c).length) (u : Fin 2) :
        idxOfFull c j ≠ idxOfPure u := by
      intro hEq
      have hv := congrArg Fin.val hEq
      have hj := j.2
      fin_cases c <;> fin_cases u <;> simp [idxOfFull, idxOfPure, clsOf] at hv hj <;> omega
    rcases k₁ with ⟨c₁, g₁⟩ | u₁ <;> rcases k₂ with ⟨c₂, g₂⟩ | u₂
    · rcases mem_image.mp hB₁ with ⟨j₁, _, rfl⟩
      rcases mem_image.mp hB₂ with ⟨j₂, _, hEq⟩
      rw [← hget_full c₁ j₁, ← hget_full c₂ j₂] at hEq
      have hp := hblock_inj (a₁ := (idxOfFull c₁ j₁, g₁)) (a₂ := (idxOfFull c₂ j₂, g₂)) hEq.symm
      have hi : idxOfFull c₁ j₁ = idxOfFull c₂ j₂ := congrArg Prod.fst hp
      have hg : g₁ = g₂ := congrArg Prod.snd hp
      have hc : c₁ = c₂ := by
        by_contra hnc; exact hidx_ne_full c₁ c₂ j₁ j₂ hnc hi
      exact hne (congrArg Sum.inl (Prod.ext hc hg))
    · rcases mem_image.mp hB₁ with ⟨j₁, _, rfl⟩
      rcases (mem_mapBlocks Function.Embedding.inl).mp hB₂ with ⟨A, hA, hEq⟩
      fin_cases u₂
      · rcases mem_image.mp hA with ⟨g₂, _, rfl⟩
        rw [hpure0_map, ← hget_pure0, ← hget_full c₁ j₁] at hEq
        have hp := hblock_inj (a₁ := (idxOfFull c₁ j₁, g₁)) (a₂ := (idxOfPure 0, g₂)) hEq.symm
        exact hidx_full_ne_pure c₁ j₁ 0 (congrArg Prod.fst hp)
      · rcases mem_image.mp hA with ⟨g₂, _, rfl⟩
        rw [hpure1_map, ← hget_pure1, ← hget_full c₁ j₁] at hEq
        have hp := hblock_inj (a₁ := (idxOfFull c₁ j₁, g₁)) (a₂ := (idxOfPure 1, g₂)) hEq.symm
        exact hidx_full_ne_pure c₁ j₁ 1 (congrArg Prod.fst hp)
    · rcases (mem_mapBlocks Function.Embedding.inl).mp hB₁ with ⟨A, hA, rfl⟩
      rcases mem_image.mp hB₂ with ⟨j₂, _, hEq⟩
      fin_cases u₁
      · rcases mem_image.mp hA with ⟨g₁, _, rfl⟩
        rw [hpure0_map, ← hget_pure0, ← hget_full c₂ j₂] at hEq
        have hp := hblock_inj (a₁ := (idxOfFull c₂ j₂, g₂)) (a₂ := (idxOfPure 0, g₁)) hEq
        exact hidx_full_ne_pure c₂ j₂ 0 (congrArg Prod.fst hp)
      · rcases mem_image.mp hA with ⟨g₁, _, rfl⟩
        rw [hpure1_map, ← hget_pure1, ← hget_full c₂ j₂] at hEq
        have hp := hblock_inj (a₁ := (idxOfFull c₂ j₂, g₂)) (a₂ := (idxOfPure 1, g₁)) hEq
        exact hidx_full_ne_pure c₂ j₂ 1 (congrArg Prod.fst hp)
    · rcases (mem_mapBlocks Function.Embedding.inl).mp hB₁ with ⟨A₁, hA₁, rfl⟩
      rcases (mem_mapBlocks Function.Embedding.inl).mp hB₂ with ⟨A₂, hA₂, hEq⟩
      fin_cases u₁ <;> fin_cases u₂
      · exact hne rfl
      · rcases mem_image.mp hA₁ with ⟨g₁, _, rfl⟩
        rcases mem_image.mp hA₂ with ⟨g₂, _, rfl⟩
        rw [hpure0_map, hpure1_map, ← hget_pure0, ← hget_pure1] at hEq
        have hp := hblock_inj (a₁ := (idxOfPure 0, g₁)) (a₂ := (idxOfPure 1, g₂)) hEq.symm
        have hv := congrArg (fun p : Fin allSt.length × ZMod k ↦ p.1.1) hp
        dsimp [idxOfPure] at hv; omega
      · rcases mem_image.mp hA₁ with ⟨g₁, _, rfl⟩
        rcases mem_image.mp hA₂ with ⟨g₂, _, rfl⟩
        rw [hpure0_map, hpure1_map, ← hget_pure0, ← hget_pure1] at hEq
        have hp := hblock_inj (a₁ := (idxOfPure 0, g₂)) (a₂ := (idxOfPure 1, g₁)) hEq
        have hv := congrArg (fun p : Fin allSt.length × ZMod k ↦ p.1.1) hp
        dsimp [idxOfPure] at hv; omega
      · exact hne rfl
  · intro x y hxy
    rw [hblocks_eq, Finset.filter_image, Finset.card_image_of_injective _ hblock_inj]
    rcases x with ⟨t₁, x₁⟩ | h₁ <;> rcases y with ⟨t₂, x₂⟩ | h₂
    · exact hrts_pair_nh_nh allSt hnh hallSt_val hallSt_distinct t₁ t₂ x₁ x₂ hxy
    · exact hrts_pair_nh_hole allSt hhole hallSt_val hallSt_distinct t₁ x₁ h₂
    · have hcomm :
          ((Finset.univ : Finset (Fin allSt.length × ZMod k)).filter fun p ↦
            Sum.inr h₁ ∈ hrtsMkBlock p.2 (allSt.get p.1) ∧
            Sum.inl (t₂, x₂) ∈ hrtsMkBlock p.2 (allSt.get p.1)) =
          ((Finset.univ : Finset (Fin allSt.length × ZMod k)).filter fun p ↦
            Sum.inl (t₂, x₂) ∈ hrtsMkBlock p.2 (allSt.get p.1) ∧
            Sum.inr h₁ ∈ hrtsMkBlock p.2 (allSt.get p.1)) := by
        ext p; simp only [mem_filter]
        exact ⟨fun ⟨hm, ha, hb⟩ ↦ ⟨hm, hb, ha⟩, fun ⟨hm, ha, hb⟩ ↦ ⟨hm, hb, ha⟩⟩
      rw [hcomm]
      exact hrts_pair_nh_hole allSt hhole hallSt_val hallSt_distinct t₂ x₂ h₁
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, g⟩ _ ⟨h1, h2⟩
      rcases (mem_hrtsMkBlock g _ _).mp h1 with ⟨r₁, hr₁⟩
      rcases (mem_hrtsMkBlock g _ _).mp h2 with ⟨r₂, hr₂⟩
      have hf2 := hallSt_f2 i
      have hnot0 : ∀ r : Fin 3, ∀ h : Fin 3,
          Sum.inr h = shiftHrtsPt g (decodeHrtsPt k (hrtsEntry (allSt.get i) r)) → r = 2 := by
        intro r h hr
        fin_cases r
        · simp only [hrtsEntry, decodeHrtsPt, hf2.1, ↓reduceDIte, shiftHrtsPt] at hr
          exact nomatch hr
        · simp only [hrtsEntry, decodeHrtsPt, hf2.2, ↓reduceDIte, shiftHrtsPt] at hr
          exact nomatch hr
        · rfl
      have hr1 : r₁ = 2 := hnot0 r₁ h₁ hr₁
      have hr2 : r₂ = 2 := hnot0 r₂ h₂ hr₂
      subst hr1; subst hr2
      exact hxy (hr₁.trans hr₂.symm)

/-- Base case $g = 9$ ($k = 3$): cyclic simple $\mathrm{HRTS}(9; 3)$. -/
theorem existsHRTS3_nine : ExistsHRTS3 9 :=
  existsHRTS3_of_cyclicStarter 3
    [((1, 0), (1, 1), (3, 0)), ((1, 2), (2, 0), (3, 1)),
     ((2, 2), (0, 1), (3, 2)), ((2, 1), (0, 2), (0, 0))]
    [((0, 2), (0, 0), (3, 0)), ((0, 1), (1, 1), (3, 1)),
     ((1, 2), (2, 1), (3, 2)), ((2, 0), (2, 2), (1, 0))]
    [((2, 0), (2, 2), (3, 0)), ((0, 1), (2, 1), (3, 1)),
     ((1, 2), (0, 0), (3, 2)), ((1, 1), (1, 0), (0, 2))] rfl

/-- Base case $g = 12$ ($k = 4$): cyclic simple $\mathrm{HRTS}(12; 3)$. -/
theorem existsHRTS3_twelve : ExistsHRTS3 12 :=
  existsHRTS3_of_cyclicStarter 4
    [((0, 2), (1, 1), (3, 0)), ((0, 3), (2, 2), (3, 1)), ((1, 2), (2, 0), (3, 2)),
     ((1, 3), (0, 1), (0, 0)), ((1, 0), (2, 3), (2, 1))]
    [((2, 0), (1, 0), (3, 0)), ((0, 2), (1, 3), (3, 1)), ((1, 2), (2, 1), (3, 2)),
     ((2, 3), (0, 0), (2, 2)), ((0, 1), (0, 3), (1, 1))]
    [((2, 2), (0, 1), (3, 0)), ((2, 3), (1, 1), (3, 1)), ((0, 3), (0, 2), (3, 2)),
     ((0, 0), (2, 1), (2, 0)), ((1, 3), (1, 0), (1, 2))] rfl

/-- Base case $g = 15$ ($k = 5$): cyclic simple $\mathrm{HRTS}(15; 3)$. -/
theorem existsHRTS3_fifteen : ExistsHRTS3 15 :=
  existsHRTS3_of_cyclicStarter 5
    [((0, 2), (2, 3), (3, 0)), ((1, 3), (2, 1), (3, 1)), ((0, 4), (1, 4), (3, 2)),
     ((0, 0), (0, 1), (2, 4)), ((1, 1), (1, 2), (2, 0)), ((2, 2), (1, 0), (0, 3))]
    [((1, 1), (1, 4), (3, 0)), ((0, 2), (0, 0), (3, 1)), ((1, 2), (2, 2), (3, 2)),
     ((1, 3), (0, 1), (1, 0)), ((0, 3), (2, 1), (0, 4)), ((2, 0), (2, 3), (2, 4))]
    [((0, 0), (2, 0), (3, 0)), ((2, 4), (1, 3), (3, 1)), ((0, 1), (2, 2), (3, 2)),
     ((1, 2), (1, 1), (0, 3)), ((0, 4), (1, 0), (0, 2)), ((2, 3), (2, 1), (1, 4))] rfl

/-- Base case $g = 18$ ($k = 6$): cyclic simple $\mathrm{HRTS}(18; 3)$. -/
theorem existsHRTS3_eighteen : ExistsHRTS3 18 :=
  existsHRTS3_of_cyclicStarter 6
    [((1, 0), (0, 1), (3, 0)), ((2, 3), (1, 4), (3, 1)), ((1, 5), (2, 2), (3, 2)),
     ((2, 5), (0, 2), (2, 0)), ((1, 2), (1, 3), (2, 1)), ((1, 1), (0, 4), (0, 5)),
     ((2, 4), (0, 0), (0, 3))]
    [((2, 5), (2, 1), (3, 0)), ((1, 4), (0, 4), (3, 1)), ((0, 0), (0, 1), (3, 2)),
     ((1, 0), (0, 2), (2, 4)), ((2, 0), (2, 3), (1, 3)), ((0, 5), (2, 2), (0, 3)),
     ((1, 1), (1, 5), (1, 2))]
    [((0, 3), (1, 4), (3, 0)), ((0, 1), (2, 1), (3, 1)), ((2, 5), (1, 3), (3, 2)),
     ((1, 2), (1, 0), (0, 4)), ((2, 3), (1, 1), (2, 2)), ((0, 5), (2, 4), (2, 0)),
     ((1, 5), (0, 0), (0, 2))] rfl

/-- Base case $g = 21$ ($k = 7$): cyclic simple $\mathrm{HRTS}(21; 3)$. -/
theorem existsHRTS3_twentyOne : ExistsHRTS3 21 :=
  existsHRTS3_of_cyclicStarter 7
    [((2, 0), (0, 3), (3, 0)), ((2, 2), (1, 6), (3, 1)), ((0, 6), (1, 3), (3, 2)),
     ((2, 6), (2, 3), (0, 1)), ((2, 5), (1, 4), (1, 0)), ((1, 5), (0, 2), (1, 1)),
     ((0, 0), (0, 5), (2, 1)), ((2, 4), (0, 4), (1, 2))]
    [((0, 1), (1, 3), (3, 0)), ((2, 1), (0, 0), (3, 1)), ((2, 2), (2, 6), (3, 2)),
     ((0, 2), (0, 6), (2, 5)), ((1, 6), (1, 4), (1, 5)), ((1, 0), (2, 3), (2, 4)),
     ((1, 2), (2, 0), (0, 3)), ((0, 5), (0, 4), (1, 1))]
    [((1, 6), (2, 5), (3, 0)), ((0, 6), (1, 4), (3, 1)), ((0, 0), (1, 1), (3, 2)),
     ((1, 3), (1, 5), (0, 3)), ((2, 4), (0, 5), (2, 3)), ((2, 0), (2, 2), (1, 0)),
     ((0, 2), (0, 4), (0, 1)), ((1, 2), (2, 6), (2, 1))] rfl

/-- Base case $g = 24$ ($k = 8$): cyclic simple $\mathrm{HRTS}(24; 3)$. -/
theorem existsHRTS3_twentyFour : ExistsHRTS3 24 :=
  existsHRTS3_of_cyclicStarter 8
    [((1, 4), (0, 7), (3, 0)), ((1, 0), (2, 1), (3, 1)), ((0, 6), (1, 7), (3, 2)),
     ((2, 0), (2, 4), (2, 3)), ((0, 1), (0, 3), (0, 5)), ((2, 5), (2, 7), (0, 4)),
     ((1, 6), (0, 2), (1, 1)), ((0, 0), (1, 2), (2, 6)), ((1, 5), (1, 3), (2, 2))]
    [((2, 6), (0, 2), (3, 0)), ((1, 6), (0, 3), (3, 1)), ((2, 0), (2, 2), (3, 2)),
     ((2, 1), (1, 1), (2, 4)), ((1, 2), (0, 6), (0, 7)), ((1, 3), (0, 5), (2, 7)),
     ((1, 4), (2, 3), (0, 4)), ((2, 5), (0, 0), (0, 1)), ((1, 0), (1, 7), (1, 5))]
    [((1, 3), (2, 5), (3, 0)), ((2, 1), (0, 4), (3, 1)), ((1, 7), (0, 2), (3, 2)),
     ((2, 7), (2, 6), (0, 7)), ((1, 2), (2, 0), (1, 6)), ((1, 4), (2, 2), (1, 5)),
     ((0, 5), (0, 0), (2, 3)), ((0, 3), (2, 4), (1, 1)), ((0, 6), (1, 0), (0, 1))] rfl

/-- Base case $g = 27$ ($k = 9$): cyclic simple $\mathrm{HRTS}(27; 3)$. -/
theorem existsHRTS3_twentySeven : ExistsHRTS3 27 :=
  existsHRTS3_of_cyclicStarter 9
    [((0, 0), (1, 2), (3, 0)), ((2, 3), (1, 8), (3, 1)), ((1, 5), (2, 6), (3, 2)),
     ((2, 2), (1, 4), (0, 1)), ((0, 3), (2, 1), (2, 8)), ((0, 2), (2, 0), (1, 7)),
     ((0, 7), (1, 6), (2, 4)), ((0, 4), (1, 1), (0, 5)), ((2, 5), (0, 6), (2, 7)),
     ((1, 0), (1, 3), (0, 8))]
    [((1, 1), (2, 6), (3, 0)), ((0, 0), (2, 8), (3, 1)), ((1, 7), (0, 1), (3, 2)),
     ((2, 2), (2, 1), (0, 6)), ((2, 3), (1, 4), (2, 7)), ((1, 3), (2, 5), (1, 8)),
     ((1, 0), (1, 2), (0, 7)), ((0, 2), (0, 4), (0, 5)), ((2, 0), (1, 5), (2, 4)),
     ((0, 3), (1, 6), (0, 8))]
    [((2, 2), (0, 7), (3, 0)), ((0, 8), (1, 8), (3, 1)), ((0, 1), (2, 4), (3, 2)),
     ((2, 6), (2, 7), (0, 4)), ((0, 5), (1, 3), (1, 4)), ((1, 5), (2, 1), (1, 1)),
     ((1, 7), (1, 6), (1, 0)), ((2, 5), (1, 2), (2, 8)), ((0, 0), (0, 6), (0, 2)),
     ((2, 3), (2, 0), (0, 3))] rfl

/-- Base case $g = 30$ ($k = 10$): cyclic simple $\mathrm{HRTS}(30; 3)$. -/
theorem existsHRTS3_thirty : ExistsHRTS3 30 :=
  existsHRTS3_of_cyclicStarter 10
    [((2, 2), (2, 0), (3, 0)), ((0, 2), (1, 8), (3, 1)), ((1, 4), (2, 7), (3, 2)),
     ((1, 1), (1, 3), (1, 7)), ((0, 4), (2, 9), (0, 8)), ((2, 6), (2, 5), (1, 0)),
     ((2, 3), (2, 8), (2, 4)), ((0, 7), (0, 9), (0, 5)), ((1, 9), (2, 1), (1, 2)),
     ((0, 6), (1, 5), (0, 3)), ((0, 1), (1, 6), (0, 0))]
    [((1, 8), (0, 1), (3, 0)), ((2, 7), (1, 5), (3, 1)), ((1, 9), (0, 6), (3, 2)),
     ((0, 8), (2, 9), (2, 5)), ((2, 1), (0, 7), (1, 4)), ((0, 2), (0, 9), (1, 0)),
     ((2, 3), (2, 6), (0, 4)), ((2, 8), (0, 5), (0, 0)), ((2, 4), (2, 2), (1, 1)),
     ((1, 7), (0, 3), (1, 2)), ((1, 6), (2, 0), (1, 3))]
    [((0, 9), (1, 3), (3, 0)), ((0, 5), (2, 4), (3, 1)), ((0, 2), (2, 5), (3, 2)),
     ((0, 1), (2, 7), (0, 0)), ((1, 6), (1, 7), (0, 4)), ((2, 0), (1, 2), (1, 4)),
     ((2, 3), (0, 7), (1, 5)), ((2, 1), (2, 8), (0, 3)), ((1, 1), (0, 6), (2, 6)),
     ((2, 9), (1, 9), (1, 0)), ((2, 2), (0, 8), (1, 8))] rfl

/-- Base case $g = 33$ ($k = 11$): cyclic simple $\mathrm{HRTS}(33; 3)$. -/
theorem existsHRTS3_thirtyThree : ExistsHRTS3 33 :=
  existsHRTS3_of_cyclicStarter 11
    [((0, 9), (2, 7), (3, 0)), ((1, 9), (2, 0), (3, 1)), ((0, 10), (0, 5), (3, 2)),
     ((0, 2), (0, 3), (2, 3)), ((0, 6), (1, 10), (1, 0)), ((0, 1), (2, 6), (0, 4)),
     ((1, 5), (1, 1), (2, 8)), ((1, 7), (2, 5), (2, 9)), ((1, 8), (1, 6), (1, 3)),
     ((2, 1), (2, 2), (2, 4)), ((0, 7), (1, 2), (2, 10)), ((0, 8), (0, 0), (1, 4))]
    [((1, 1), (2, 8), (3, 0)), ((2, 3), (1, 0), (3, 1)), ((1, 3), (2, 7), (3, 2)),
     ((0, 7), (2, 6), (2, 4)), ((1, 6), (1, 10), (0, 8)), ((0, 6), (0, 4), (2, 0)),
     ((1, 2), (0, 10), (0, 5)), ((1, 8), (1, 9), (0, 1)), ((2, 1), (0, 3), (2, 9)),
     ((0, 2), (1, 4), (2, 5)), ((1, 5), (1, 7), (2, 2)), ((0, 9), (0, 0), (2, 10))]
    [((1, 4), (0, 6), (3, 0)), ((0, 5), (0, 9), (3, 1)), ((2, 1), (1, 2), (3, 2)),
     ((0, 8), (2, 3), (1, 3)), ((1, 7), (0, 4), (2, 0)), ((1, 6), (1, 9), (2, 4)),
     ((0, 2), (1, 1), (2, 6)), ((0, 7), (1, 8), (0, 3)), ((2, 10), (1, 0), (1, 5)),
     ((1, 10), (0, 0), (0, 10)), ((2, 7), (2, 2), (2, 8)), ((2, 5), (0, 1), (2, 9))] rfl

/-- Base case $g = 36$ ($k = 12$): cyclic simple $\mathrm{HRTS}(36; 3)$. -/
theorem existsHRTS3_thirtySix : ExistsHRTS3 36 :=
  existsHRTS3_of_cyclicStarter 12
    [((2, 3), (0, 7), (3, 0)), ((2, 1), (1, 4), (3, 1)), ((2, 2), (2, 7), (3, 2)),
     ((1, 3), (2, 6), (2, 0)), ((1, 10), (1, 9), (2, 9)), ((0, 3), (1, 2), (2, 4)),
     ((0, 4), (1, 11), (0, 9)), ((1, 0), (1, 8), (2, 10)), ((0, 0), (0, 10), (0, 6)),
     ((0, 8), (1, 5), (0, 11)), ((1, 6), (1, 7), (2, 11)), ((0, 2), (2, 5), (0, 1)),
     ((0, 5), (1, 1), (2, 8))]
    [((1, 3), (2, 7), (3, 0)), ((0, 8), (1, 1), (3, 1)), ((0, 10), (1, 11), (3, 2)),
     ((0, 2), (1, 7), (1, 5)), ((1, 4), (1, 10), (0, 6)), ((2, 9), (2, 8), (2, 0)),
     ((0, 9), (2, 6), (1, 0)), ((0, 11), (0, 7), (0, 0)), ((1, 6), (2, 1), (2, 4)),
     ((1, 8), (0, 1), (2, 2)), ((1, 9), (2, 5), (0, 3)), ((1, 2), (2, 3), (0, 4)),
     ((2, 10), (0, 5), (2, 11))]
    [((0, 0), (1, 8), (3, 0)), ((2, 11), (0, 3), (3, 1)), ((1, 4), (0, 4), (3, 2)),
     ((2, 1), (2, 5), (0, 6)), ((1, 9), (1, 2), (0, 5)), ((0, 8), (2, 6), (2, 8)),
     ((1, 0), (0, 1), (0, 10)), ((1, 5), (1, 7), (2, 10)), ((1, 1), (1, 10), (2, 9)),
     ((1, 3), (1, 11), (1, 6)), ((0, 11), (0, 9), (2, 3)), ((2, 2), (2, 4), (0, 7)),
     ((2, 0), (0, 2), (2, 7))] rfl

/-- Base case $g = 39$ ($k = 13$): cyclic simple $\mathrm{HRTS}(39; 3)$. -/
theorem existsHRTS3_thirtyNine : ExistsHRTS3 39 :=
  existsHRTS3_of_cyclicStarter 13
    [((1, 6), (2, 11), (3, 0)), ((1, 12), (2, 2), (3, 1)), ((0, 1), (1, 0), (3, 2)),
     ((0, 4), (1, 2), (1, 9)), ((1, 5), (0, 3), (0, 7)), ((2, 7), (0, 10), (2, 0)),
     ((2, 6), (1, 8), (0, 11)), ((1, 11), (0, 8), (0, 6)), ((0, 0), (2, 10), (1, 3)),
     ((0, 12), (2, 1), (0, 5)), ((2, 8), (0, 9), (2, 3)), ((2, 5), (2, 9), (1, 10)),
     ((2, 4), (1, 7), (2, 12)), ((1, 4), (0, 2), (1, 1))]
    [((0, 7), (1, 3), (3, 0)), ((0, 12), (0, 0), (3, 1)), ((2, 5), (1, 8), (3, 2)),
     ((2, 10), (2, 7), (1, 6)), ((1, 7), (1, 0), (1, 5)), ((0, 3), (1, 10), (1, 11)),
     ((1, 1), (2, 12), (0, 1)), ((2, 11), (0, 4), (2, 0)), ((0, 5), (2, 6), (2, 9)),
     ((1, 4), (2, 8), (1, 9)), ((1, 2), (0, 8), (1, 12)), ((0, 6), (0, 9), (2, 1)),
     ((0, 10), (0, 11), (0, 2)), ((2, 3), (2, 2), (2, 4))]
    [((2, 8), (0, 9), (3, 0)), ((1, 7), (2, 0), (3, 1)), ((0, 5), (2, 10), (3, 2)),
     ((1, 2), (1, 11), (2, 5)), ((2, 3), (1, 3), (2, 12)), ((0, 8), (1, 1), (2, 9)),
     ((1, 8), (2, 4), (0, 11)), ((0, 2), (0, 4), (0, 12)), ((2, 6), (1, 4), (0, 3)),
     ((0, 7), (0, 0), (2, 11)), ((2, 7), (0, 1), (2, 1)), ((0, 6), (1, 10), (1, 12)),
     ((1, 9), (1, 0), (2, 2)), ((0, 10), (1, 5), (1, 6))] rfl

end CyclicHRTS

end PaperLib.BlockDesign
