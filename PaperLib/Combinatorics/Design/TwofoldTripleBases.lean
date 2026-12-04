module

public import PaperLib.Combinatorics.Design.TwofoldTripleFrame
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Explicit Base Cases for Simple Resolvable Twofold Triple Systems and `HRTS(3k; 3)`

Computable `Bool` verifiers and soundness proofs for:
1. 1-rotational simple resolvable twofold triple systems $\mathrm{RTS}(3n, 2)$ on
   `Option (ZMod (3 * n - 1))`, providing all 18 base orders
   $n \in \{4, \dots, 16, 18, 22, 27, 28, 30\}$ ($v \in \{12, \dots, 48, 54, 66, 81, 84, 90\}$);
2. An explicit $9$-point simple $\mathrm{HRTS}(6; 3)$ and cyclic $\mathbb{Z}/k\mathbb{Z}$-developed
   simple $\mathrm{HRTS}(3k; 3)$ systems on `(Fin 3 × ZMod k) ⊕ Fin 3`, providing all 12 base orders
   $k \in \{2, \dots, 13\}$ ($g \in \{6, 9, \dots, 39\}$).

## Main declarations

- `PaperLib.BlockDesign.existsRTS2_twelve` through `PaperLib.BlockDesign.existsRTS2_ninety`:
  explicit 1-rotational simple $\mathrm{RTS}(3n, 2)$ base cases.
- `PaperLib.BlockDesign.existsHRTS3_six` through `PaperLib.BlockDesign.existsHRTS3_thirtyNine`:
  explicit simple $\mathrm{HRTS}(3k; 3)$ base cases for $2 \le k \le 13$.

## References

- H. Hanani, "On resolvable balanced incomplete block designs," *Journal of Combinatorial Theory,
  Series A* **17** (1974), no. 3, 275--289.
- R. Rees and D. R. Stinson, "On resolvable group-divisible designs with block size $3$,"
  *Ars Combin.* **23** (1987), 107--120.
- H. Shen, "Resolvable twofold triple systems without repeated blocks," *Kexue Tongbao* **32**
  (1987), 1441--1442.
- C. J. Colbourn and A. Rosa, *Triple Systems*, Oxford Mathematical Monographs, Oxford University
  Press, Oxford, 1999, DOI: `10.1093/oso/9780198535768.001.0001`.
-/

open Finset
open _root_.BlockDesign (IsParallelClass IsResolution IsResolvable IsTripleSystem)

public section

namespace PaperLib.BlockDesign

/-! ### Section 1: Shared Arithmetic and Bounded-Loop Helpers -/

section Helpers

private def allNat : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allNat k f

private lemma allNat_eq_true {n : ℕ} {f : ℕ → Bool} (h : allNat n f = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

private lemma zmod_sub_val {m : ℕ} {x y : ℕ} (hx : x < m) :
    ((y : ZMod m) - (x : ZMod m)).val = (y + m - x) % m := by
  have hle : x ≤ y + m := by omega
  have heq : (y : ZMod m) - (x : ZMod m) = ((y + m - x : ℕ) : ZMod m) := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [heq, ZMod.val_natCast]

private lemma zmod_add_val {m : ℕ} (x d : ℕ) :
    ((x : ZMod m) + (d : ZMod m)).val = (x + d) % m := by
  rw [← Nat.cast_add, ZMod.val_natCast]

private lemma natCast_zmod_eq_iff {m : ℕ} {a b : ℕ} (ha : a < m) (hb : b < m) :
    (a : ZMod m) = (b : ZMod m) ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  · rintro rfl; rfl

end Helpers

/-! ### Section 2: 1-Rotational Verifier for Simple `RTS(3n, 2)` -/

section OneRotationalRTS

private def countDiffTriple (m d : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (x, y, z) :: rest =>
    (if (y + m - x) % m == d then 1 else 0) +
    (if (x + m - y) % m == d then 1 else 0) +
    (if (z + m - x) % m == d then 1 else 0) +
    (if (x + m - z) % m == d then 1 else 0) +
    (if (z + m - y) % m == d then 1 else 0) +
    (if (y + m - z) % m == d then 1 else 0) +
    countDiffTriple m d rest

private def countDiffOneRot (m d : ℕ) (infP : ℕ × ℕ) (tr : List (ℕ × ℕ × ℕ)) : ℕ :=
  (if (infP.2 + m - infP.1) % m == d then 1 else 0) +
  (if (infP.1 + m - infP.2) % m == d then 1 else 0) +
  countDiffTriple m d tr

private def tripleEqMod (m d : ℕ) (t1 t2 : ℕ × ℕ × ℕ) : Bool :=
  let a := (t2.1 + d) % m
  let b := (t2.2.1 + d) % m
  let c := (t2.2.2 + d) % m
  (t1.1 == a || t1.1 == b || t1.1 == c) &&
  (t1.2.1 == a || t1.2.1 == b || t1.2.1 == c) &&
  (t1.2.2 == a || t1.2.2 == b || t1.2.2 == c)

private def hasPt (x : ℕ) (infP : ℕ × ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => x == infP.1 || x == infP.2
  | (a, b, c) :: rest => x == a || x == b || x == c || hasPt x infP rest

private def checkDistinctAux (m : ℕ) (t1 : ℕ × ℕ × ℕ) (i1 : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | i2, t2 :: rest =>
    let ok (u2 : ℕ) : Bool :=
      let d := (t1.1 + m - u2) % m
      (d == 0 && i1 == i2) || !tripleEqMod m d t1 t2
    ok t2.1 && ok t2.2.1 && ok t2.2.2 && checkDistinctAux m t1 i1 (i2 + 1) rest

private def checkDistinct (m : ℕ) (allTr : List (ℕ × ℕ × ℕ)) :
    ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | i1, t1 :: rest =>
    checkDistinctAux m t1 i1 0 allTr && checkDistinct m allTr (i1 + 1) rest

private def checkOneRot (m : ℕ) (infP : ℕ × ℕ) (tr : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (2 ≤ m) &&
  (3 * tr.length + 2 == m) &&
  (infP.1 < m && infP.2 < m) &&
  tr.all (fun t ↦ t.1 < m && t.2.1 < m && t.2.2 < m) &&
  allNat m (fun x ↦ hasPt x infP tr) &&
  ((2 * (infP.2 + m - infP.1)) % m != 0) &&
  checkDistinct m tr 0 tr &&
  allNat (m - 1) (fun j ↦ countDiffOneRot m (j + 1) infP tr == 2)

private def tripleEntry (t : ℕ × ℕ × ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2

private lemma hasPt_eq_true {x : ℕ} {infP : ℕ × ℕ} {tr : List (ℕ × ℕ × ℕ)}
    (h : hasPt x infP tr = true) :
    x = infP.1 ∨ x = infP.2 ∨ ∃ (i : Fin tr.length) (k : Fin 3), x = tripleEntry (tr.get i) k := by
  induction tr with
  | nil =>
    simp only [hasPt, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | cons t rest ih =>
    simp only [hasPt, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | rfl) | hrest
    · exact Or.inr (Or.inr ⟨⟨0, Nat.succ_pos _⟩, 0, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨0, Nat.succ_pos _⟩, 1, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨0, Nat.succ_pos _⟩, 2, rfl⟩)
    · rcases ih hrest with h1 | h2 | ⟨i, k, hk⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨i.succ, k, hk⟩)

private lemma checkDistinctAux_eq_true {m : ℕ} {t1 : ℕ × ℕ × ℕ} {i1 : ℕ} :
    ∀ {k : ℕ} {l : List (ℕ × ℕ × ℕ)},
      checkDistinctAux m t1 i1 k l = true →
      ∀ (j : Fin l.length) (r : Fin 3),
        let t2 := l.get j
        let d := (t1.1 + m - tripleEntry t2 r) % m
        (d = 0 ∧ i1 = k + j.1) ∨ tripleEqMod m d t1 t2 = false := by
  intro k l h
  induction l generalizing k with
  | nil => intro j; exact Fin.elim0 j
  | cons t2 rest ih =>
    simp only [checkDistinctAux, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h
    intro j r
    cases j using Fin.cases with
    | zero =>
      fin_cases r
      · simpa [tripleEntry] using h.1.1.1
      · simpa [tripleEntry] using h.1.1.2
      · simpa [tripleEntry] using h.1.2
    | succ j' =>
      have hres := ih h.2 j' r
      simpa [Nat.add_assoc, Nat.add_comm 1 j'.1] using hres

private lemma checkDistinct_eq_true {m : ℕ} {allTr : List (ℕ × ℕ × ℕ)} :
    ∀ {k : ℕ} {l : List (ℕ × ℕ × ℕ)},
      checkDistinct m allTr k l = true →
      ∀ (i : Fin l.length) (j : Fin allTr.length) (r : Fin 3),
        let t1 := l.get i
        let t2 := allTr.get j
        let d := (t1.1 + m - tripleEntry t2 r) % m
        (d = 0 ∧ k + i.1 = j.1) ∨ tripleEqMod m d t1 t2 = false := by
  intro k l h
  induction l generalizing k with
  | nil => intro i; exact Fin.elim0 i
  | cons t1 rest ih =>
    simp only [checkDistinct, Bool.and_eq_true] at h
    intro i j r
    cases i using Fin.cases with
    | zero =>
      have hres := checkDistinctAux_eq_true h.1 j r
      simpa using hres
    | succ i' =>
      have hres := ih h.2 i' j r
      simpa [Nat.add_assoc, Nat.add_comm 1 i'.1] using hres

private lemma countDiffTriple_eq_card {m : ℕ} (d : ℕ) (tr : List (ℕ × ℕ × ℕ))
    (hlt : ∀ t ∈ tr, t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m) :
    countDiffTriple m d tr =
      #((Finset.univ : Finset (Fin tr.length × Fin 3 × Fin 3)).filter fun p ↦
        p.2.1 ≠ p.2.2 ∧
        ((tripleEntry (tr.get p.1) p.2.2 : ZMod m) -
          (tripleEntry (tr.get p.1) p.2.1 : ZMod m)).val = d) := by
  induction tr with
  | nil => simp [countDiffTriple]
  | cons t rest ih =>
    have ht : t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m := hlt t (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u.1 < m ∧ u.2.1 < m ∧ u.2.2 < m :=
      fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu)
    rcases t with ⟨x, y, z⟩
    dsimp only at ht
    simp only [countDiffTriple, ih hrest]
    have hsplit :
        #((Finset.univ : Finset (Fin ((x, y, z) :: rest).length × Fin 3 × Fin 3)).filter fun p ↦
          p.2.1 ≠ p.2.2 ∧
          ((tripleEntry (((x, y, z) :: rest).get p.1) p.2.2 : ZMod m) -
            (tripleEntry (((x, y, z) :: rest).get p.1) p.2.1 : ZMod m)).val = d) =
        #((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun ab ↦
          ab.1 ≠ ab.2 ∧
          ((tripleEntry (x, y, z) ab.2 : ZMod m) -
            (tripleEntry (x, y, z) ab.1 : ZMod m)).val = d) +
        #((Finset.univ : Finset (Fin rest.length × Fin 3 × Fin 3)).filter fun p ↦
          p.2.1 ≠ p.2.2 ∧
          ((tripleEntry (rest.get p.1) p.2.2 : ZMod m) -
            (tripleEntry (rest.get p.1) p.2.1 : ZMod m)).val = d) := by
      have hcard_sum :
          #((Finset.univ : Finset (Fin ((x, y, z) :: rest).length × Fin 3 × Fin 3)).filter fun p ↦
            p.2.1 ≠ p.2.2 ∧
            ((tripleEntry (((x, y, z) :: rest).get p.1) p.2.2 : ZMod m) -
              (tripleEntry (((x, y, z) :: rest).get p.1) p.2.1 : ZMod m)).val = d) =
          ∑ i : Fin (rest.length + 1),
            #((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun ab ↦
              ab.1 ≠ ab.2 ∧
              ((tripleEntry (((x, y, z) :: rest).get i) ab.2 : ZMod m) -
                (tripleEntry (((x, y, z) :: rest).get i) ab.1 : ZMod m)).val = d) := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter]
      have hcard_rest :
          #((Finset.univ : Finset (Fin rest.length × Fin 3 × Fin 3)).filter fun p ↦
            p.2.1 ≠ p.2.2 ∧
            ((tripleEntry (rest.get p.1) p.2.2 : ZMod m) -
              (tripleEntry (rest.get p.1) p.2.1 : ZMod m)).val = d) =
          ∑ i : Fin rest.length,
            #((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun ab ↦
              ab.1 ≠ ab.2 ∧
              ((tripleEntry (rest.get i) ab.2 : ZMod m) -
                (tripleEntry (rest.get i) ab.1 : ZMod m)).val = d) := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter]
      rw [hcard_sum, Fin.sum_univ_succ, hcard_rest]
      rfl
    rw [hsplit]
    congr 1
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, tripleEntry, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
      Fin.reduceEq, not_false_eq_true, true_and, zmod_sub_val ht.1, zmod_sub_val ht.2.1,
      zmod_sub_val ht.2.2, beq_iff_eq]
    omega

/-- Soundness of `checkOneRot`: a passing 1-rotational starter on `Option (ZMod m)` yields a
simple resolvable twofold triple system $\mathrm{TS}(m + 1, 2)$. -/
private theorem existsRTS2_of_oneRotStarter (m : ℕ) (infP : ℕ × ℕ) (tr : List (ℕ × ℕ × ℕ))
    (hcheck : checkOneRot m infP tr = true) : ExistsRTS2 (m + 1) := by
  simp only [checkOneRot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true] at hcheck
  rcases hcheck with
    ⟨⟨⟨⟨⟨⟨⟨hm, hlen⟩, hinf1, hinf2⟩, htrLt⟩, hcov⟩, h2ne⟩, hdist⟩, hdiffs⟩
  have : NeZero m := ⟨by omega⟩
  have htrLt' : ∀ t ∈ tr, t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m := by
    intro t ht
    have h := htrLt t ht
    exact ⟨h.1.1, h.1.2, h.2⟩
  have htrEntryLt : ∀ (i : Fin tr.length) (k : Fin 3), tripleEntry (tr.get i) k < m := by
    intro i k
    have h := htrLt' (tr.get i) (List.get_mem tr i)
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  let toZMod : Fin 2 ⊕ (Fin tr.length × Fin 3) → ZMod m :=
    Sum.elim (fun b ↦ if b = 0 then (infP.1 : ZMod m) else (infP.2 : ZMod m))
      (fun p ↦ (tripleEntry (tr.get p.1) p.2 : ZMod m))
  have hbij : Function.Bijective toZMod := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun u ↦ ?_, by simp [ZMod.card]; omega⟩
    have hpt := allNat_eq_true hcov u.val (ZMod.val_lt u)
    rcases hasPt_eq_true hpt with h1 | h2 | ⟨i, k, hk⟩
    · refine ⟨Sum.inl 0, ?_⟩
      dsimp only [toZMod, Sum.elim_inl]
      simp only [↓reduceIte]
      rw [← h1, ZMod.natCast_zmod_val]
    · refine ⟨Sum.inl 1, ?_⟩
      dsimp only [toZMod, Sum.elim_inl]
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [← h2, ZMod.natCast_zmod_val]
    · refine ⟨Sum.inr (i, k), ?_⟩
      dsimp only [toZMod, Sum.elim_inr]
      rw [← hk, ZMod.natCast_zmod_val]
  have hinfNe : (infP.1 : ZMod m) ≠ (infP.2 : ZMod m) := by
    intro h
    have hinj := hbij.1 (a₁ := Sum.inl 0) (a₂ := Sum.inl 1) (by simpa [toZMod] using h)
    exact absurd (Sum.inl.inj hinj) (by decide)
  let X := Option (ZMod m)
  let blockInf (g : ZMod m) : Finset X :=
    {none, some ((infP.1 : ZMod m) + g), some ((infP.2 : ZMod m) + g)}
  let blockFin (g : ZMod m) (i : Fin tr.length) : Finset X :=
    {some ((tripleEntry (tr.get i) 0 : ZMod m) + g),
     some ((tripleEntry (tr.get i) 1 : ZMod m) + g),
     some ((tripleEntry (tr.get i) 2 : ZMod m) + g)}
  have hblockFin_mem (g : ZMod m) (i : Fin tr.length) (x : X) :
      x ∈ blockFin g i ↔ ∃ k : Fin 3, x = some ((tripleEntry (tr.get i) k : ZMod m) + g) := by
    simp only [blockFin, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hblockInf_mem (g : ZMod m) (x : X) :
      x ∈ blockInf g ↔
        x = none ∨ ∃ b : Fin 2, x = some (toZMod (Sum.inl b) + g) := by
    simp only [blockInf, toZMod, mem_insert, mem_singleton, Fin.exists_fin_two, Sum.elim_inl,
      ↓reduceIte, Fin.reduceEq]
  have hcardInf (g : ZMod m) : #(blockInf g) = 3 := by
    rw [card_insert_of_notMem, card_pair]
    · intro h
      exact hinfNe (add_right_cancel (Option.some.inj h))
    · simp
  have hcardFin (g : ZMod m) (i : Fin tr.length) : #(blockFin g i) = 3 := by
    have hne : ∀ a b : Fin 3, a ≠ b →
        (some ((tripleEntry (tr.get i) a : ZMod m) + g) : X) ≠
          some ((tripleEntry (tr.get i) b : ZMod m) + g) := by
      intro a b hab h
      have h1 := add_right_cancel (Option.some.inj h)
      have h2 := hbij.1 (a₁ := Sum.inr (i, a)) (a₂ := Sum.inr (i, b)) (by simpa [toZMod] using h1)
      exact hab (congrArg Prod.snd (Sum.inr.inj h2))
    rw [card_insert_of_notMem, card_pair (hne 1 2 (by decide))]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩
  have hinf_ne_fin (g₁ g₂ : ZMod m) (i : Fin tr.length) : blockInf g₁ ≠ blockFin g₂ i := by
    intro h
    have hmem : (none : X) ∈ blockFin g₂ i := h ▸ mem_insert_self _ _
    rcases (hblockFin_mem g₂ i none).mp hmem with ⟨_, hk⟩
    exact nomatch hk
  have hinf_inj : Function.Injective blockInf := by
    intro g₁ g₂ hEq
    by_contra hne
    have h1 : some ((infP.1 : ZMod m) + g₁) ∈ blockInf g₂ := hEq ▸ by simp [blockInf]
    have h2 : some ((infP.2 : ZMod m) + g₁) ∈ blockInf g₂ := hEq ▸ by simp [blockInf]
    simp only [blockInf, mem_insert, mem_singleton, reduceCtorEq, Option.some.injEq, false_or]
      at h1 h2
    rcases h1 with h1a | h1b
    · exact hne (add_left_cancel h1a)
    · rcases h2 with h2a | h2b
      · have hzero : (2 : ZMod m) * ((infP.2 : ZMod m) - (infP.1 : ZMod m)) = 0 := by
          have hd1 : (infP.2 : ZMod m) - (infP.1 : ZMod m) = g₁ - g₂ := by
            linear_combination -h1b
          have hd2 : (infP.1 : ZMod m) - (infP.2 : ZMod m) = g₁ - g₂ := by
            linear_combination -h2a
          linear_combination hd1 - hd2
        have hval : ((2 * (infP.2 + m - infP.1) : ℕ) : ZMod m) = 0 := by
          have hle : infP.1 ≤ infP.2 + m := by omega
          rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
          simpa using hzero
        have hv0 := congrArg ZMod.val hval
        rw [ZMod.val_natCast, ZMod.val_zero] at hv0
        exact h2ne hv0
      · exact hne (add_left_cancel h2b)
  have hfin_inj : Function.Injective (fun p : ZMod m × Fin tr.length ↦ blockFin p.1 p.2) := by
    rintro ⟨g₁, i₁⟩ ⟨g₂, i₂⟩ hEq
    dsimp only at hEq
    have hmem0 : some ((tripleEntry (tr.get i₁) 0 : ZMod m) + g₁) ∈ blockFin g₂ i₂ :=
      hEq ▸ by simp [blockFin]
    rcases (hblockFin_mem g₂ i₂ _).mp hmem0 with ⟨r, hr⟩
    have hr' : (tripleEntry (tr.get i₁) 0 : ZMod m) + g₁ =
        (tripleEntry (tr.get i₂) r : ZMod m) + g₂ := Option.some.inj hr
    let d : ZMod m := g₂ - g₁
    have hd_eq : d = (tripleEntry (tr.get i₁) 0 : ZMod m) - (tripleEntry (tr.get i₂) r : ZMod m) :=
      by dsimp [d]; linear_combination -hr'
    have hd_val : d.val = ((tr.get i₁).1 + m - tripleEntry (tr.get i₂) r) % m := by
      rw [hd_eq, zmod_sub_val (htrEntryLt i₂ r)]
      rfl
    have hteq : tripleEqMod m d.val (tr.get i₁) (tr.get i₂) = true := by
      have hmemk : ∀ k : Fin 3,
          tripleEntry (tr.get i₁) k = ((tr.get i₂).1 + d.val) % m ∨
          tripleEntry (tr.get i₁) k = ((tr.get i₂).2.1 + d.val) % m ∨
          tripleEntry (tr.get i₁) k = ((tr.get i₂).2.2 + d.val) % m := by
        intro k
        have hmk : some ((tripleEntry (tr.get i₁) k : ZMod m) + g₁) ∈ blockFin g₂ i₂ :=
          hEq ▸ (hblockFin_mem g₁ i₁ _).mpr ⟨k, rfl⟩
        rcases (hblockFin_mem g₂ i₂ _).mp hmk with ⟨s, hs⟩
        have hs' : (tripleEntry (tr.get i₁) k : ZMod m) =
            (tripleEntry (tr.get i₂) s : ZMod m) + (d.val : ZMod m) := by
          have h0 := Option.some.inj hs
          rw [ZMod.natCast_zmod_val]
          dsimp [d]
          linear_combination h0
        have hsv : tripleEntry (tr.get i₁) k = (tripleEntry (tr.get i₂) s + d.val) % m := by
          have hv := congrArg ZMod.val hs'
          rw [ZMod.val_natCast_of_lt (htrEntryLt i₁ k), zmod_add_val] at hv
          exact hv
        fin_cases s
        · exact Or.inl hsv
        · exact Or.inr (Or.inl hsv)
        · exact Or.inr (Or.inr hsv)
      have h0 := hmemk 0
      have h1 := hmemk 1
      have h2 := hmemk 2
      simp only [tripleEqMod, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases h0 with h | h | h <;> simp [tripleEntry] at h <;> tauto
      · rcases h1 with h | h | h <;> simp [tripleEntry] at h <;> tauto
      · rcases h2 with h | h | h <;> simp [tripleEntry] at h <;> tauto
    have hcheckD := checkDistinct_eq_true hdist i₁ i₂ r
    dsimp only at hcheckD
    rw [← hd_val] at hcheckD
    rcases hcheckD with ⟨hd0, hi⟩ | hfalse
    · have hg : g₁ = g₂ := by
        have hd0' : d = 0 := by rw [← ZMod.natCast_zmod_val d, hd0, Nat.cast_zero]
        dsimp [d] at hd0'
        exact (sub_eq_zero.mp hd0').symm
      exact Prod.ext hg (Fin.ext (by simpa using hi))
    · exact absurd hteq (by rw [hfalse]; decide)
  let P (g : ZMod m) : Finset (Finset X) :=
    insert (blockInf g) ((Finset.univ : Finset (Fin tr.length)).image (blockFin g))
  have hP_par (g : ZMod m) : IsParallelClass (P g) ∧ ∀ B ∈ P g, #B = 3 := by
    refine ⟨_root_.BlockDesign.isParallelClass_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB'
      · exact card_pos.mp (by rw [hcardInf]; omega)
      · rcases mem_image.mp hB' with ⟨i, _, rfl⟩
        exact card_pos.mp (by rw [hcardFin]; omega)
    · intro B₁ hB₁ B₂ hB₂ hne
      rw [Function.onFun, id_eq, disjoint_left]
      intro x hx₁ hx₂
      rcases mem_insert.mp (mem_coe.mp hB₁) with rfl | hB₁'
      · rcases mem_insert.mp (mem_coe.mp hB₂) with rfl | hB₂'
        · exact hne rfl
        · rcases mem_image.mp hB₂' with ⟨i₂, _, rfl⟩
          rcases (hblockInf_mem g x).mp hx₁ with rfl | ⟨b, rfl⟩
          · rcases (hblockFin_mem g i₂ none).mp hx₂ with ⟨_, hk⟩
            exact nomatch hk
          · rcases (hblockFin_mem g i₂ _).mp hx₂ with ⟨k, hk⟩
            have heq := add_right_cancel (Option.some.inj hk)
            have hinj := hbij.1 (a₁ := Sum.inl b) (a₂ := Sum.inr (i₂, k)) heq
            exact nomatch hinj
      · rcases mem_image.mp hB₁' with ⟨i₁, _, rfl⟩
        rcases mem_insert.mp (mem_coe.mp hB₂) with rfl | hB₂'
        · rcases (hblockInf_mem g x).mp hx₂ with rfl | ⟨b, rfl⟩
          · rcases (hblockFin_mem g i₁ none).mp hx₁ with ⟨_, hk⟩
            exact nomatch hk
          · rcases (hblockFin_mem g i₁ _).mp hx₁ with ⟨k, hk⟩
            have heq := add_right_cancel (Option.some.inj hk)
            have hinj := hbij.1 (a₁ := Sum.inl b) (a₂ := Sum.inr (i₁, k)) heq
            exact nomatch hinj
        · rcases mem_image.mp hB₂' with ⟨i₂, _, rfl⟩
          rcases (hblockFin_mem g i₁ x).mp hx₁ with ⟨k₁, rfl⟩
          rcases (hblockFin_mem g i₂ _).mp hx₂ with ⟨k₂, hk₂⟩
          have heq := add_right_cancel (Option.some.inj hk₂)
          have hinj := hbij.1 (a₁ := Sum.inr (i₁, k₁)) (a₂ := Sum.inr (i₂, k₂)) heq
          have hi : i₁ = i₂ := congrArg Prod.fst (Sum.inr.inj hinj)
          exact hne (congrArg (blockFin g) hi)
    · intro x
      rcases x with _ | u
      · exact ⟨blockInf g, mem_insert_self _ _, mem_insert_self _ _⟩
      · obtain ⟨idx, hidx⟩ := hbij.2 (u - g)
        have hu : u = toZMod idx + g := by rw [hidx, sub_add_cancel]
        rcases idx with b | ⟨i, k⟩
        · exact ⟨blockInf g, mem_insert_self _ _,
            (hblockInf_mem g _).mpr (Or.inr ⟨b, congrArg some hu⟩)⟩
        · exact ⟨blockFin g i, mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)),
            (hblockFin_mem g i _).mpr ⟨k, congrArg some hu⟩⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB'
      · exact hcardInf g
      · rcases mem_image.mp hB' with ⟨i, _, rfl⟩
        exact hcardFin g i
  have hP_disj : ∀ g₁ g₂ : ZMod m, g₁ ≠ g₂ → Disjoint (P g₁) (P g₂) := by
    intro g₁ g₂ hne
    rw [disjoint_left]
    intro B hB₁ hB₂
    rcases mem_insert.mp hB₁ with rfl | hB₁'
    · rcases mem_insert.mp hB₂ with hEq | hB₂'
      · exact hne (hinf_inj hEq)
      · rcases mem_image.mp hB₂' with ⟨i₂, _, hEq⟩
        exact hinf_ne_fin g₁ g₂ i₂ hEq.symm
    · rcases mem_image.mp hB₁' with ⟨i₁, _, rfl⟩
      rcases mem_insert.mp hB₂ with hEq | hB₂'
      · exact hinf_ne_fin g₂ g₁ i₁ hEq.symm
      · rcases mem_image.mp hB₂' with ⟨i₂, _, hEq⟩
        exact hne (congrArg Prod.fst (hfin_inj (a₁ := (g₁, i₁)) (a₂ := (g₂, i₂)) hEq.symm))
  have hP_inj : Function.Injective P := by
    intro g₁ g₂ hEq
    by_contra hne
    exact disjoint_left.mp (hP_disj g₁ g₂ hne) (mem_insert_self _ _)
      (hEq ▸ mem_insert_self _ _)
  let R : Finset (Finset (Finset X)) := (Finset.univ : Finset (ZMod m)).image P
  let blocks : Finset (Finset X) := R.biUnion id
  have hmem_blocks (B : Finset X) :
      B ∈ blocks ↔ (∃ g : ZMod m, B = blockInf g) ∨
        (∃ (g : ZMod m) (i : Fin tr.length), B = blockFin g i) := by
    simp only [blocks, R, mem_biUnion, mem_image, mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, hB⟩
      rcases mem_insert.mp hB with rfl | hB'
      · exact Or.inl ⟨g, rfl⟩
      · rcases mem_image.mp hB' with ⟨i, _, rfl⟩
        exact Or.inr ⟨g, i, rfl⟩
    · rintro (⟨g, rfl⟩ | ⟨g, i, rfl⟩)
      · exact ⟨P g, ⟨g, rfl⟩, mem_insert_self _ _⟩
      · exact ⟨P g, ⟨g, rfl⟩, mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))⟩
  have hres : IsResolvable blocks := by
    refine ⟨R, _root_.BlockDesign.isResolution_iff.mpr ⟨?_, ?_, ?_, rfl⟩⟩
    · exact (Finset.univ_nonempty (α := ZMod m)).image P
    · intro C hC
      rcases mem_image.mp hC with ⟨g, _, rfl⟩
      exact (hP_par g).1
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases mem_image.mp (mem_coe.mp hC₁) with ⟨g₁, _, rfl⟩
      rcases mem_image.mp (mem_coe.mp hC₂) with ⟨g₂, _, rfl⟩
      exact hP_disj g₁ g₂ (fun h ↦ hne (congrArg P h))
  have hts : IsTripleSystem (m + 1) 2 blocks := by
    rw [_root_.BlockDesign.isTripleSystem_iff]
    refine ⟨by simp [X, ZMod.card], ?_, ?_⟩
    · intro B hB
      rcases (hmem_blocks B).mp hB with ⟨g, rfl⟩ | ⟨g, i, rfl⟩
      · exact hcardInf g
      · exact hcardFin g i
    · intro S hS
      obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hS
      have hfilt : (blocks.filter fun B ↦ {p, q} ⊆ B) = blocks.filter fun B ↦ p ∈ B ∧ q ∈ B := by
        ext B; simp [insert_subset_iff]
      rw [hfilt]
      cases p with
      | none =>
        cases q with
        | none => exact absurd rfl hpq
        | some u =>
          have hset : (blocks.filter fun B ↦ none ∈ B ∧ some u ∈ B) =
              {blockInf (u - (infP.1 : ZMod m)), blockInf (u - (infP.2 : ZMod m))} := by
            ext B
            simp only [mem_filter, hmem_blocks, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨g, rfl⟩ | ⟨g, i, rfl⟩, hnone, hu⟩
              · rcases (hblockInf_mem g (some u)).mp hu with hno | ⟨b, hb⟩
                · exact nomatch hno
                · fin_cases b
                  · left; congr 1
                    have h0 := Option.some.inj hb
                    dsimp [toZMod] at h0
                    linear_combination -h0
                  · right; congr 1
                    have h0 := Option.some.inj hb
                    dsimp [toZMod] at h0
                    linear_combination -h0
              · rcases (hblockFin_mem g i none).mp hnone with ⟨_, hk⟩
                exact nomatch hk
            · rintro (rfl | rfl)
              · exact ⟨Or.inl ⟨_, rfl⟩, mem_insert_self _ _, by simp [blockInf]⟩
              · exact ⟨Or.inl ⟨_, rfl⟩, mem_insert_self _ _, by simp [blockInf]⟩
          rw [hset, card_pair]
          intro h
          have hg := hinf_inj h
          exact hinfNe (by linear_combination -hg)
      | some u =>
        cases q with
        | none =>
          have hset : (blocks.filter fun B ↦ some u ∈ B ∧ none ∈ B) =
              {blockInf (u - (infP.1 : ZMod m)), blockInf (u - (infP.2 : ZMod m))} := by
            ext B
            simp only [mem_filter, hmem_blocks, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨g, rfl⟩ | ⟨g, i, rfl⟩, hu, hnone⟩
              · rcases (hblockInf_mem g (some u)).mp hu with hno | ⟨b, hb⟩
                · exact nomatch hno
                · fin_cases b
                  · left; congr 1
                    have h0 := Option.some.inj hb
                    dsimp [toZMod] at h0
                    linear_combination -h0
                  · right; congr 1
                    have h0 := Option.some.inj hb
                    dsimp [toZMod] at h0
                    linear_combination -h0
              · rcases (hblockFin_mem g i none).mp hnone with ⟨_, hk⟩
                exact nomatch hk
            · rintro (rfl | rfl)
              · exact ⟨Or.inl ⟨_, rfl⟩, by simp [blockInf], mem_insert_self _ _⟩
              · exact ⟨Or.inl ⟨_, rfl⟩, by simp [blockInf], mem_insert_self _ _⟩
          rw [hset, card_pair]
          intro h
          have hg := hinf_inj h
          exact hinfNe (by linear_combination -hg)
        | some w =>
          have huw : u ≠ w := fun h ↦ hpq (congrArg some h)
          let d : ℕ := (w - u).val
          have hd_pos : 0 < d := by
            by_contra h0
            have hv0 : (w - u).val = 0 := by omega
            have hwu : w - u = 0 := by rw [← ZMod.natCast_zmod_val (w - u), hv0, Nat.cast_zero]
            exact huw (sub_eq_zero.mp hwu).symm
          have hd_lt : d < m := ZMod.val_lt (w - u)
          let S_inf : Finset (Fin 2) := (Finset.univ : Finset (Fin 2)).filter fun b ↦
            (toZMod (Sum.inl (1 - b)) - toZMod (Sum.inl b)).val = d
          let S_fin : Finset (Fin tr.length × Fin 3 × Fin 3) :=
            (Finset.univ : Finset (Fin tr.length × Fin 3 × Fin 3)).filter fun p ↦
              p.2.1 ≠ p.2.2 ∧
              ((tripleEntry (tr.get p.1) p.2.2 : ZMod m) -
                (tripleEntry (tr.get p.1) p.2.1 : ZMod m)).val = d
          have hbij_card : #(blocks.filter fun B ↦ some u ∈ B ∧ some w ∈ B) =
              #(S_inf.disjSum S_fin) := by
            refine (Finset.card_bij
              (fun idx _ ↦ Sum.elim
                (fun b ↦ blockInf (u - toZMod (Sum.inl b)))
                (fun p ↦ blockFin (u - (tripleEntry (tr.get p.1) p.2.1 : ZMod m)) p.1) idx)
              ?_ ?_ ?_).symm
            · rintro (b | ⟨i, a, b⟩) hidx
              · simp only [inl_mem_disjSum, S_inf, mem_filter, mem_univ, true_and] at hidx
                have hdiff : toZMod (Sum.inl (1 - b)) - toZMod (Sum.inl b) = w - u := by
                  rw [← ZMod.natCast_zmod_val (toZMod (Sum.inl (1 - b)) - toZMod (Sum.inl b)),
                    hidx, ZMod.natCast_zmod_val]
                refine mem_filter.mpr ⟨(hmem_blocks _).mpr (Or.inl ⟨_, rfl⟩), ?_, ?_⟩
                · exact (hblockInf_mem _ _).mpr (Or.inr ⟨b, by simp⟩)
                · refine (hblockInf_mem _ _).mpr (Or.inr ⟨1 - b, congrArg some ?_⟩)
                  linear_combination -hdiff
              · simp only [inr_mem_disjSum, S_fin, mem_filter, mem_univ, true_and] at hidx
                have hdiff : (tripleEntry (tr.get i) b : ZMod m) -
                    (tripleEntry (tr.get i) a : ZMod m) = w - u := by
                  rw [← ZMod.natCast_zmod_val ((tripleEntry (tr.get i) b : ZMod m) -
                    (tripleEntry (tr.get i) a : ZMod m)), hidx.2, ZMod.natCast_zmod_val]
                refine mem_filter.mpr ⟨(hmem_blocks _).mpr (Or.inr ⟨_, i, rfl⟩), ?_, ?_⟩
                · exact (hblockFin_mem _ _ _).mpr ⟨a, by simp⟩
                · refine (hblockFin_mem _ _ _).mpr ⟨b, congrArg some ?_⟩
                  linear_combination -hdiff
            · rintro (b₁ | ⟨i₁, a₁, b₁⟩) h1 (b₂ | ⟨i₂, a₂, b₂⟩) h2 hEq
              · simp only [Sum.elim_inl] at hEq
                have hg := hinf_inj hEq
                have heq : toZMod (Sum.inl b₁) = toZMod (Sum.inl b₂) := by linear_combination -hg
                exact congrArg Sum.inl (Sum.inl.inj (hbij.1 heq))
              · exact (hinf_ne_fin _ _ _ hEq).elim
              · exact (hinf_ne_fin _ _ _ hEq.symm).elim
              · simp only [Sum.elim_inr] at hEq
                have hpair := hfin_inj (a₁ := (_, i₁)) (a₂ := (_, i₂)) hEq
                have hi : i₁ = i₂ := congrArg Prod.snd hpair
                subst hi
                have hg : u - (tripleEntry (tr.get i₁) a₁ : ZMod m) =
                    u - (tripleEntry (tr.get i₁) a₂ : ZMod m) := congrArg Prod.fst hpair
                have ha_eq : (tripleEntry (tr.get i₁) a₁ : ZMod m) =
                    (tripleEntry (tr.get i₁) a₂ : ZMod m) := by linear_combination -hg
                have ha : a₁ = a₂ := congrArg Prod.snd (Sum.inr.inj
                  (hbij.1 (a₁ := Sum.inr (i₁, a₁)) (a₂ := Sum.inr (i₁, a₂)) ha_eq))
                subst ha
                simp only [inr_mem_disjSum, S_fin, mem_filter, mem_univ, true_and] at h1 h2
                have hd1 : (tripleEntry (tr.get i₁) b₁ : ZMod m) -
                    (tripleEntry (tr.get i₁) a₁ : ZMod m) =
                    (tripleEntry (tr.get i₁) b₂ : ZMod m) -
                    (tripleEntry (tr.get i₁) a₁ : ZMod m) := by
                  rw [← ZMod.natCast_zmod_val ((tripleEntry (tr.get i₁) b₁ : ZMod m) - _),
                    ← ZMod.natCast_zmod_val ((tripleEntry (tr.get i₁) b₂ : ZMod m) - _),
                    h1.2, h2.2]
                have hb_eq : (tripleEntry (tr.get i₁) b₁ : ZMod m) =
                    (tripleEntry (tr.get i₁) b₂ : ZMod m) := by linear_combination hd1
                have hb : b₁ = b₂ := congrArg Prod.snd (Sum.inr.inj
                  (hbij.1 (a₁ := Sum.inr (i₁, b₁)) (a₂ := Sum.inr (i₁, b₂)) hb_eq))
                subst hb
                rfl
            · intro B hB
              rcases mem_filter.mp hB with ⟨hBm, huB, hwB⟩
              rcases (hmem_blocks B).mp hBm with ⟨g, rfl⟩ | ⟨g, i, rfl⟩
              · rcases (hblockInf_mem g (some u)).mp huB with hno | ⟨a, ha⟩
                · exact nomatch hno
                · rcases (hblockInf_mem g (some w)).mp hwB with hno | ⟨b, hb⟩
                  · exact nomatch hno
                  · have ha' := Option.some.inj ha
                    have hb' := Option.some.inj hb
                    have hab : a ≠ b := by
                      rintro rfl
                      exact huw (by rw [ha', hb'])
                    have hb_eq : b = 1 - a := by
                      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl
                    subst hb_eq
                    refine ⟨Sum.inl a, inl_mem_disjSum.mpr ?_, ?_⟩
                    · simp only [S_inf, mem_filter, mem_univ, true_and]
                      have hsub : toZMod (Sum.inl (1 - a)) - toZMod (Sum.inl a) = w - u := by
                        linear_combination -hb' + ha'
                      rw [hsub]
                    · simp only [Sum.elim_inl]
                      congr 1; linear_combination ha'
              · rcases (hblockFin_mem g i (some u)).mp huB with ⟨a, ha⟩
                rcases (hblockFin_mem g i (some w)).mp hwB with ⟨b, hb⟩
                have ha' := Option.some.inj ha
                have hb' := Option.some.inj hb
                have hab : a ≠ b := by
                  rintro rfl
                  exact huw (by rw [ha', hb'])
                refine ⟨Sum.inr (i, a, b), inr_mem_disjSum.mpr ?_, ?_⟩
                · simp only [S_fin, mem_filter, mem_univ, true_and]
                  refine ⟨hab, ?_⟩
                  have hsub : (tripleEntry (tr.get i) b : ZMod m) -
                      (tripleEntry (tr.get i) a : ZMod m) = w - u := by
                    linear_combination -hb' + ha'
                  rw [hsub]
                · simp only [Sum.elim_inr]
                  congr 1; linear_combination ha'
          rw [hbij_card, card_disjSum]
          have hSinf : #S_inf =
              (if (infP.2 + m - infP.1) % m == d then 1 else 0) +
              (if (infP.1 + m - infP.2) % m == d then 1 else 0) := by
            rw [Finset.card_filter, Fin.sum_univ_two]
            simp only [toZMod, Sum.elim_inl, ↓reduceIte, Fin.reduceEq, sub_zero, sub_self,
              zmod_sub_val hinf1, zmod_sub_val hinf2, beq_iff_eq]
          rw [hSinf, ← countDiffTriple_eq_card d tr htrLt']
          change countDiffOneRot m d infP tr = 2
          have hd_chk := allNat_eq_true hdiffs (d - 1) (by omega)
          simp only [beq_iff_eq] at hd_chk
          simpa [show d - 1 + 1 = d by omega] using hd_chk
  exact (exists_rts2_of_card_eq_iff (X := X) (v := m + 1) (by simp [X, ZMod.card])).mp
    ⟨blocks, hts, hres⟩

/-- Base case $v = 12$ ($n = 4$): 1-rotational simple $\mathrm{RTS}(12, 2)$. -/
theorem existsRTS2_twelve : ExistsRTS2 12 :=
  existsRTS2_of_oneRotStarter 11 (2, 10) [(8, 7, 1), (6, 3, 4), (5, 9, 0)] rfl


/-- Base case $v = 15$ ($n = 5$): 1-rotational simple $\mathrm{RTS}(15, 2)$. -/
theorem existsRTS2_fifteen : ExistsRTS2 15 :=
  existsRTS2_of_oneRotStarter 14 (10, 9)
    [(13, 0, 5), (6, 2, 8), (12, 3, 1), (4, 11, 7)] rfl

/-- Base case $v = 18$ ($n = 6$): 1-rotational simple $\mathrm{RTS}(18, 2)$. -/
theorem existsRTS2_eighteen : ExistsRTS2 18 :=
  existsRTS2_of_oneRotStarter 17 (5, 11)
    [(14, 1, 6), (9, 10, 3), (0, 15, 8), (2, 7, 4), (12, 13, 16)] rfl

/-- Base case $v = 21$ ($n = 7$): 1-rotational simple $\mathrm{RTS}(21, 2)$. -/
theorem existsRTS2_twentyOne : ExistsRTS2 21 :=
  existsRTS2_of_oneRotStarter 20 (9, 1)
    [(0, 2, 4), (11, 18, 3), (12, 7, 13), (16, 15, 6), (14, 17, 10), (5, 19, 8)] rfl

/-- Base case $v = 24$ ($n = 8$): 1-rotational simple $\mathrm{RTS}(24, 2)$. -/
theorem existsRTS2_twentyFour : ExistsRTS2 24 :=
  existsRTS2_of_oneRotStarter 23 (6, 12)
    [(16, 22, 2), (0, 18, 19), (3, 14, 4), (11, 7, 9), (5, 20, 15), (13, 10, 21), (8, 17, 1)] rfl

/-- Base case $v = 27$ ($n = 9$): 1-rotational simple $\mathrm{RTS}(27, 2)$. -/
theorem existsRTS2_twentySeven : ExistsRTS2 27 :=
  existsRTS2_of_oneRotStarter 26 (20, 5)
    [(25, 2, 1), (8, 4, 15), (0, 13, 3), (24, 18, 10), (21, 12, 16), (23, 6, 22), (17, 11, 9),
     (7, 14, 19)] rfl

/-- Base case $v = 30$ ($n = 10$): 1-rotational simple $\mathrm{RTS}(30, 2)$. -/
theorem existsRTS2_thirty : ExistsRTS2 30 :=
  existsRTS2_of_oneRotStarter 29 (16, 6)
    [(1, 26, 15), (20, 3, 11), (24, 27, 0), (7, 14, 13), (17, 10, 25), (23, 5, 21),
     (19, 2, 22), (4, 9, 8), (18, 12, 28)] rfl

/-- Base case $v = 33$ ($n = 11$): 1-rotational simple $\mathrm{RTS}(33, 2)$. -/
theorem existsRTS2_thirtyThree : ExistsRTS2 33 :=
  existsRTS2_of_oneRotStarter 32 (3, 15)
    [(6, 30, 25), (16, 13, 12), (19, 18, 4), (20, 8, 11), (0, 9, 7), (5, 31, 21), (23, 28, 17),
     (22, 26, 1), (10, 2, 24), (29, 27, 14)] rfl

/-- Base case $v = 36$ ($n = 12$): 1-rotational simple $\mathrm{RTS}(36, 2)$. -/
theorem existsRTS2_thirtySix : ExistsRTS2 36 :=
  existsRTS2_of_oneRotStarter 35 (17, 28)
    [(15, 32, 16), (0, 30, 11), (2, 9, 27), (21, 29, 6), (8, 12, 34), (22, 25, 24),
     (10, 20, 13), (19, 4, 33), (18, 23, 31), (5, 14, 26), (1, 3, 7)] rfl

/-- Base case $v = 39$ ($n = 13$): 1-rotational simple $\mathrm{RTS}(39, 2)$. -/
theorem existsRTS2_thirtyNine : ExistsRTS2 39 :=
  existsRTS2_of_oneRotStarter 38 (13, 24)
    [(11, 37, 6), (27, 18, 3), (14, 17, 25), (30, 34, 9), (32, 8, 7), (15, 33, 12), (36, 5, 4),
     (26, 20, 28), (21, 31, 16), (2, 0, 22), (29, 1, 10), (23, 19, 35)] rfl

/-- Base case $v = 42$ ($n = 14$): 1-rotational simple $\mathrm{RTS}(42, 2)$. -/
theorem existsRTS2_fortyTwo : ExistsRTS2 42 :=
  existsRTS2_of_oneRotStarter 41 (18, 27)
    [(28, 14, 22), (30, 11, 16), (9, 6, 39), (7, 20, 0), (21, 38, 12), (26, 5, 23),
     (24, 37, 36), (35, 10, 33), (31, 29, 19), (25, 1, 32), (17, 2, 13), (8, 3, 4),
     (34, 15, 40)] rfl

/-- Base case $v = 45$ ($n = 15$): 1-rotational simple $\mathrm{RTS}(45, 2)$. -/
theorem existsRTS2_fortyFive : ExistsRTS2 45 :=
  existsRTS2_of_oneRotStarter 44 (37, 17)
    [(7, 14, 18), (35, 41, 6), (9, 40, 27), (26, 10, 33), (20, 1, 5), (19, 8, 24),
     (12, 34, 22), (32, 29, 15), (43, 23, 42), (36, 30, 38), (28, 11, 16), (0, 2, 3),
     (25, 39, 4), (21, 13, 31)] rfl

/-- Base case $v = 48$ ($n = 16$): 1-rotational simple $\mathrm{RTS}(48, 2)$. -/
theorem existsRTS2_fortyEight : ExistsRTS2 48 :=
  existsRTS2_of_oneRotStarter 47 (28, 31)
    [(27, 43, 32), (2, 17, 11), (5, 19, 12), (16, 26, 7), (18, 10, 23), (3, 24, 46),
     (38, 8, 14), (34, 15, 33), (0, 25, 45), (39, 29, 21), (41, 6, 42), (35, 1, 4),
     (40, 13, 36), (30, 9, 44), (22, 37, 20)] rfl

/-- Base case $v = 54$ ($n = 18$): 1-rotational simple $\mathrm{RTS}(54, 2)$. -/
theorem existsRTS2_fiftyFour : ExistsRTS2 54 :=
  existsRTS2_of_oneRotStarter 53 (46, 6)
    [(42, 28, 45), (52, 14, 25), (23, 32, 22), (40, 20, 34), (15, 11, 17), (9, 30, 2),
     (0, 8, 41), (26, 19, 4), (31, 21, 50), (16, 27, 51), (5, 7, 37), (43, 44, 39),
     (29, 3, 48), (38, 10, 1), (36, 49, 33), (18, 35, 13), (47, 24, 12)] rfl

/-- Base case $v = 66$ ($n = 22$): 1-rotational simple $\mathrm{RTS}(66, 2)$. -/
theorem existsRTS2_sixtySix : ExistsRTS2 66 :=
  existsRTS2_of_oneRotStarter 65 (44, 39)
    [(0, 19, 51), (47, 4, 32), (45, 50, 37), (14, 8, 30), (24, 10, 6), (7, 55, 53),
     (23, 43, 52), (11, 21, 17), (42, 60, 2), (16, 54, 31), (49, 48, 18), (61, 27, 35),
     (26, 46, 59), (33, 34, 36), (41, 20, 58), (1, 56, 12), (25, 22, 13), (15, 64, 40),
     (3, 29, 57), (38, 9, 62), (5, 28, 63)] rfl

/-- Base case $v = 81$ ($n = 27$): 1-rotational simple $\mathrm{RTS}(81, 2)$. -/
theorem existsRTS2_eightyOne : ExistsRTS2 81 :=
  existsRTS2_of_oneRotStarter 80 (65, 3)
    [(39, 78, 5), (44, 14, 58), (55, 53, 56), (59, 16, 38), (26, 46, 2), (15, 25, 4),
     (27, 31, 43), (61, 30, 10), (63, 41, 24), (72, 32, 60), (45, 13, 18), (71, 33, 75),
     (51, 57, 42), (29, 64, 77), (70, 40, 23), (28, 62, 54), (22, 47, 36), (8, 9, 79),
     (52, 49, 0), (35, 20, 12), (74, 19, 17), (11, 67, 48), (1, 7, 34), (69, 50, 76),
     (6, 68, 73), (21, 66, 37)] rfl

/-- Base case $v = 84$ ($n = 28$): 1-rotational simple $\mathrm{RTS}(84, 2)$. -/
theorem existsRTS2_eightyFour : ExistsRTS2 84 :=
  existsRTS2_of_oneRotStarter 83 (62, 16)
    [(70, 1, 14), (6, 32, 20), (47, 27, 37), (9, 77, 71), (29, 61, 42), (53, 78, 54),
     (19, 23, 11), (26, 8, 55), (82, 60, 65), (74, 48, 73), (59, 51, 21), (18, 34, 25),
     (39, 43, 75), (49, 31, 58), (50, 4, 7), (44, 41, 0), (68, 15, 46), (76, 81, 36),
     (80, 52, 63), (72, 57, 13), (28, 12, 35), (56, 33, 22), (3, 66, 24), (5, 38, 40),
     (45, 64, 10), (30, 79, 2), (17, 69, 67)] rfl

/-- Base case $v = 90$ ($n = 30$): 1-rotational simple $\mathrm{RTS}(90, 2)$. -/
theorem existsRTS2_ninety : ExistsRTS2 90 :=
  existsRTS2_of_oneRotStarter 89 (88, 34)
    [(71, 86, 1), (22, 53, 69), (49, 77, 37), (84, 60, 12), (51, 0, 31), (65, 43, 79),
     (29, 56, 30), (32, 26, 39), (6, 52, 78), (3, 62, 35), (61, 67, 23), (57, 64, 24),
     (68, 54, 21), (7, 16, 25), (36, 46, 66), (15, 38, 82), (63, 87, 8), (50, 13, 11),
     (9, 17, 14), (4, 2, 72), (83, 40, 5), (18, 75, 59), (19, 85, 48), (73, 58, 76),
     (28, 20, 41), (74, 70, 10), (27, 80, 55), (47, 42, 81), (33, 45, 44)] rfl

end OneRotationalRTS

end PaperLib.BlockDesign
