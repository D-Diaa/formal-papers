/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Geometry.SchottkySurface.SymbolicCoding

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Finset.Sym

/-!
# Pair-Step Forest Euler Characteristic and the Diop–Gaye Bound

Forest Euler characteristic of the deck-transformation equivalence relation `pairStep` on unordered
pairs of distinct lifts of a nonempty cyclically reduced primitive word in `FreeGroup (Fin 2)` and
sharp Diop–Gaye quadratic self-intersection upper bounds.

## Main declarations

- `SymbolicCoding.letterCountA`, `SymbolicCoding.letterCountB`,
  `SymbolicCoding.letterCountA_add_letterCountB`: generator counts of `0` ($a^{\pm 1}$) and `1`
  ($b^{\pm 1}$) in a signed word, with `@[simp]` evaluation and `Finset.card` equivalences.
- `SymbolicCoding.pairStepGraph`, `SymbolicCoding.isAcyclic_pairStepGraph`,
  `SymbolicCoding.ncard_edgeSet_pairStepGraph`, `SymbolicCoding.card_pairEquiv_quotient`:
  undirected simple graph of `pairStep`, proof that it has no self-loops, no duplicate edges, and
  no cycles, and Euler characteristic count $V - E = n_a n_b$ for the `pairEquiv` quotient.
- `SymbolicCoding.wordSelfIntersection_le_length_mul_pred_div_two`,
  `SymbolicCoding.curveSelfIntersection_le_combinatorialLength_mul_pred_div_two`,
  `SymbolicCoding.wordSelfIntersection_le_mul_counts`,
  `SymbolicCoding.wordSelfIntersection_le_sq_div_four`,
  `SymbolicCoding.curveSelfIntersection_le_diop_gaye`,
  `SymbolicCoding.curveSelfIntersection_le_diop_gaye_even`,
  `SymbolicCoding.curveSelfIntersection_le_diop_gaye_odd`: universal $\binom{L}{2}$ bound and
  primitive $n_a n_b \le \lfloor L^2 / 4 \rfloor$ Diop–Gaye bounds.
-/

@[expose] public section

namespace SymbolicCoding

open FreeGroup
open FreeGroup.SignedGen (bar bar_bar bar_fst bar_snd bar_mk bar_ne_self fst_eq_iff_eq_or_eq_bar)

/-! ### Generator Letter Counts on Signed Words -/

section LetterCounts

/-- Count of signed letters with generator index `0` ($a$ or $\bar{a}$) in `w`. -/
def letterCountA (w : List (Fin 2 × Bool)) : ℕ :=
  w.countP (fun x ↦ x.1 == 0)

/-- Count of signed letters with generator index `1` ($b$ or $\bar{b}$) in `w`. -/
def letterCountB (w : List (Fin 2 × Bool)) : ℕ :=
  w.countP (fun x ↦ x.1 == 1)

lemma letterCountA_def (w : List (Fin 2 × Bool)) :
    letterCountA w = w.countP (fun x ↦ x.1 == 0) := rfl

lemma letterCountB_def (w : List (Fin 2 × Bool)) :
    letterCountB w = w.countP (fun x ↦ x.1 == 1) := rfl

@[simp, grind =] lemma letterCountA_nil : letterCountA [] = 0 := rfl

@[simp, grind =] lemma letterCountB_nil : letterCountB [] = 0 := rfl

@[simp, grind =] lemma letterCountA_cons (x : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    letterCountA (x :: w) = (if x.1 = 0 then 1 else 0) + letterCountA w := by
  rw [letterCountA_def, List.countP_cons, Nat.add_comm, ← letterCountA_def]
  by_cases h : x.1 = 0 <;> simp [h]

@[simp, grind =] lemma letterCountB_cons (x : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    letterCountB (x :: w) = (if x.1 = 1 then 1 else 0) + letterCountB w := by
  rw [letterCountB_def, List.countP_cons, Nat.add_comm, ← letterCountB_def]
  by_cases h : x.1 = 1 <;> simp [h]

@[simp, grind =] lemma letterCountA_append (u v : List (Fin 2 × Bool)) :
    letterCountA (u ++ v) = letterCountA u + letterCountA v := by
  simp [letterCountA, List.countP_append]

@[simp, grind =] lemma letterCountB_append (u v : List (Fin 2 × Bool)) :
    letterCountB (u ++ v) = letterCountB u + letterCountB v := by
  simp [letterCountB, List.countP_append]

@[simp, grind =] lemma letterCountA_replicate (n : ℕ) (x : Fin 2 × Bool) :
    letterCountA (List.replicate n x) = if x.1 = 0 then n else 0 := by
  simp [letterCountA, List.countP_replicate]

@[simp, grind =] lemma letterCountB_replicate (n : ℕ) (x : Fin 2 × Bool) :
    letterCountB (List.replicate n x) = if x.1 = 1 then n else 0 := by
  simp [letterCountB, List.countP_replicate]

lemma letterCountA_map_of_fst_eq {f : Fin 2 × Bool → Fin 2 × Bool} (hf : ∀ x, (f x).1 = x.1)
    (w : List (Fin 2 × Bool)) : letterCountA (w.map f) = letterCountA w := by
  simp [letterCountA, List.countP_map, Function.comp_def, hf]

lemma letterCountB_map_of_fst_eq {f : Fin 2 × Bool → Fin 2 × Bool} (hf : ∀ x, (f x).1 = x.1)
    (w : List (Fin 2 × Bool)) : letterCountB (w.map f) = letterCountB w := by
  simp [letterCountB, List.countP_map, Function.comp_def, hf]

lemma letterCountA_perm {u v : List (Fin 2 × Bool)} (h : u.Perm v) :
    letterCountA u = letterCountA v :=
  h.countP_eq _

lemma letterCountB_perm {u v : List (Fin 2 × Bool)} (h : u.Perm v) :
    letterCountB u = letterCountB v :=
  h.countP_eq _

@[simp, grind =] lemma letterCountA_rotate (w : List (Fin 2 × Bool)) (r : ℕ) :
    letterCountA (w.rotate r) = letterCountA w :=
  letterCountA_perm (List.rotate_perm w r)

@[simp, grind =] lemma letterCountB_rotate (w : List (Fin 2 × Bool)) (r : ℕ) :
    letterCountB (w.rotate r) = letterCountB w :=
  letterCountB_perm (List.rotate_perm w r)

@[simp, grind =] lemma letterCountA_invWord (w : List (Fin 2 × Bool)) :
    letterCountA (invWord w) = letterCountA w := by
  simp [letterCountA, invWord_def, Function.comp_def]

@[simp, grind =] lemma letterCountB_invWord (w : List (Fin 2 × Bool)) :
    letterCountB (invWord w) = letterCountB w := by
  simp [letterCountB, invWord_def, Function.comp_def]

lemma letterCountA_genA : letterCountA [genA] = 1 := rfl

lemma letterCountA_genABar : letterCountA [genABar] = 1 := rfl

lemma letterCountA_genB : letterCountA [genB] = 0 := rfl

lemma letterCountA_genBBar : letterCountA [genBBar] = 0 := rfl

lemma letterCountB_genA : letterCountB [genA] = 0 := rfl

lemma letterCountB_genABar : letterCountB [genABar] = 0 := rfl

lemma letterCountB_genB : letterCountB [genB] = 1 := rfl

lemma letterCountB_genBBar : letterCountB [genBBar] = 1 := rfl

/-- Partition of word length into generator-`0` and generator-`1` letter counts. -/
theorem letterCountA_add_letterCountB (w : List (Fin 2 × Bool)) :
    letterCountA w + letterCountB w = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [letterCountA_cons, letterCountB_cons, List.length_cons]
    have hx : x.1 = 0 ∨ x.1 = 1 := by
      rcases x with ⟨⟨_ | ⟨_ | _⟩, h⟩, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hx with h | h <;> simp only [h, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] <;> omega

private lemma countP_eq_card_filter_fin {α : Type*} (w : List α) (p : α → Bool) :
    w.countP p = ({i : Fin w.length | p w[i.val] = true} : Finset (Fin w.length)).card := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ih]
    have hbij : ({i : Fin (x :: xs).length | p (x :: xs)[i.val] = true} : Finset _) =
        (if p x then {0} else ∅) ∪
          ({i : Fin xs.length | p xs[i.val] = true} : Finset _).map
            ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · by_cases hp : p x = true <;> simp [hp]
      · by_cases hp : p x = true <;> simp [hp]
    rw [hbij, Finset.card_union_of_disjoint]
    · rw [Finset.card_map, Nat.add_comm]; by_cases hp : p x = true <;> simp [hp]
    · by_cases hp : p x = true <;> simp [hp]

/-- `Finset.card` characterization of `SymbolicCoding.letterCountA` over `Fin w.length`. -/
theorem card_filter_fst_eq_zero (w : List (Fin 2 × Bool)) :
    ({i : Fin w.length | w[i.val].1 = 0} : Finset (Fin w.length)).card = letterCountA w := by
  rw [letterCountA_def, countP_eq_card_filter_fin]; simp

/-- `Finset.card` characterization of `SymbolicCoding.letterCountB` over `Fin w.length`. -/
theorem card_filter_fst_eq_one (w : List (Fin 2 × Bool)) :
    ({i : Fin w.length | w[i.val].1 = 1} : Finset (Fin w.length)).card = letterCountB w := by
  rw [letterCountB_def, countP_eq_card_filter_fin]; simp

end LetterCounts

/-! ### Cardinality of Unordered Pairs of Distinct Indices -/

section DistinctPairCard

/-- Exact cardinality $\binom{L}{2} = L(L - 1)/2$ of `DistinctPair L`. -/
theorem card_distinctPair (L : ℕ) : Nat.card (DistinctPair L) = L * (L - 1) / 2 := by
  classical
  let U : Finset (Fin L) := Finset.univ
  have heqv : DistinctPair L ≃ {z : Sym2 (Fin L) // ¬ z.IsDiag} := Equiv.refl _
  have hcard : Nat.card (DistinctPair L) = Fintype.card (Sym2 (Fin L)) -
      Fintype.card {z : Sym2 (Fin L) // z.IsDiag} := by
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hsym2 : Fintype.card (Sym2 (Fin L)) = L * (L + 1) / 2 := by
    have hu : U.sym2 = Finset.univ := by ext z; simp [U]
    rw [← Finset.card_univ, ← hu, Finset.card_sym2, show U.card = L by simp [U],
      Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  have hdiag : Fintype.card {z : Sym2 (Fin L) // z.IsDiag} = L := by
    have hinj : Function.Injective (fun i : Fin L ↦ (⟨s(i, i), Sym2.mk_isDiag_iff.mpr rfl⟩ :
        {z : Sym2 (Fin L) // z.IsDiag})) := fun a b h ↦ by
      simpa using Sym2.eq_iff.mp (Subtype.ext_iff.mp h)
    have hsurj : Function.Surjective (fun i : Fin L ↦ (⟨s(i, i), Sym2.mk_isDiag_iff.mpr rfl⟩ :
        {z : Sym2 (Fin L) // z.IsDiag})) := fun ⟨z, hz⟩ ↦ by
      induction z using Sym2.ind with
      | _ a b => exact ⟨a, Subtype.ext (congrArg (s(a, ·)) (Sym2.mk_isDiag_iff.mp hz))⟩
    simpa using (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm
  have hmul : L * (L - 1) / 2 + L = L * (L + 1) / 2 := by
    rcases L with _ | m
    · simp
    · obtain ⟨k, hk⟩ := Nat.even_mul_pred_self (m + 1)
      have h1 : (m + 1) * m = 2 * k := by simpa [two_mul] using hk
      have h2 : (m + 1) * (m + 2) = 2 * (k + m + 1) := by
        rw [show m + 2 = m + 1 + 1 from rfl, mul_add (m + 1) (m + 1) 1, mul_add (m + 1) m 1, h1]
        omega
      simp only [Nat.add_sub_cancel, h1, show m + 1 + 1 = m + 2 from rfl, h2]; omega
  omega

end DistinctPairCard

/-! ### Pair-Step Forest Euler Characteristic -/

section PairStepForest

/-- Undirected simple graph on `DistinctPair w.length` generated by `SymbolicCoding.pairStep`. -/
def pairStepGraph {α : Type*} (w : List (α × Bool)) : SimpleGraph (DistinctPair w.length) :=
  SimpleGraph.fromRel (pairStep w)

lemma pairStepGraph_def {α : Type*} (w : List (α × Bool)) :
    pairStepGraph w = SimpleGraph.fromRel (pairStep w) := rfl

private lemma not_length_two_eq_of_primitive {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    (hl : w.length = 2) {k m : Fin w.length} (hkm : k ≠ m)
    (hwkm : w[k.val] = w[m.val]) : False := by
  have hpos := List.length_pos_iff.mpr hne
  have h01 : w[0]'(by omega) = w[1]'(by omega) := by
    have hk01 : k.val = 0 ∧ m.val = 1 ∨ k.val = 1 ∧ m.val = 0 := by
      have := k.isLt; have := m.isLt; have : k.val ≠ m.val := fun h ↦ hkm (Fin.ext h); omega
    rcases hk01 with ⟨hk0, hm1⟩ | ⟨hk1, hm0⟩
    · simpa [hk0, hm1] using hwkm
    · simpa [hk1, hm0] using hwkm.symm
  refine shiftInt_periodicBiWord_ne_of_not_isProperPower hne hcr hprim Nat.zero_lt_one (by omega)
    (BiInfiniteReducedWord.ext fun n ↦ ?_)
  simp only [shiftInt_apply, periodicBiWord_apply]
  have hm1 : ((n + 1) % (w.length : ℤ)).toNat < 2 := hl ▸ mod_toNat_lt hpos (n + 1)
  have hm0 : (n % (w.length : ℤ)).toNat < 2 := hl ▸ mod_toNat_lt hpos n
  have ha : ((n + 1) % (w.length : ℤ)).toNat = 0 ∨ ((n + 1) % (w.length : ℤ)).toNat = 1 := by omega
  have hb : (n % (w.length : ℤ)).toNat = 0 ∨ (n % (w.length : ℤ)).toNat = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, h01]

private lemma finNext_eq_self_imp_one {L : ℕ} {k : Fin L} (hk : k = finNext k) : L = 1 := by
  have h := congrArg Fin.val hk.symm; rw [finNext_val] at h
  by_cases hlt : k.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · rw [show k.val + 1 = L by have := k.isLt; omega, Nat.mod_self] at h; omega

/-- No `pairStep` transition is a self-loop when `w` is cyclically reduced and primitive. -/
theorem pairStep_irrefl {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    (p : DistinctPair w.length) : ¬ pairStep w p p := by
  intro hstep
  rw [pairStep_def] at hstep
  rcases hstep with ⟨k, m, hkm, hwkm, hp, hq⟩ | ⟨k, m, hkm_ne, hkm, hp, hq⟩
  · rcases Sym2.eq_iff.mp (hp.symm.trans hq) with ⟨hk, _⟩ | ⟨hkm1, hmk1⟩
    · have hl1 := finNext_eq_self_imp_one hk
      exact hkm (Fin.ext (by have := k.isLt; have := m.isLt; omega))
    · have h2 : w.length = 2 := by
        have hfk := congrArg Fin.val hkm1.symm; have hfm := congrArg Fin.val hmk1.symm
        rw [finNext_val] at hfk hfm
        have := k.isLt; have := m.isLt; have : k.val ≠ m.val := fun h ↦ hkm (Fin.ext h)
        by_cases hk1 : k.val + 1 < w.length <;> by_cases hm1 : m.val + 1 < w.length
        · rw [Nat.mod_eq_of_lt hm1] at hfk; rw [Nat.mod_eq_of_lt hk1] at hfm; omega
        · rw [show m.val + 1 = w.length by omega, Nat.mod_self] at hfk
          rw [Nat.mod_eq_of_lt hk1] at hfm; omega
        · rw [Nat.mod_eq_of_lt hm1] at hfk
          rw [show k.val + 1 = w.length by omega, Nat.mod_self] at hfm; omega
        · omega
      exact not_length_two_eq_of_primitive hne hcr hprim h2 hkm hwkm
  · rcases Sym2.eq_iff.mp (hp.symm.trans hq) with ⟨hkk, _⟩ | ⟨hk, _⟩
    · have hl1 := finNext_eq_self_imp_one hkk
      have hmk : m.val = k.val := by have := k.isLt; have := m.isLt; omega
      exact bar_ne_self w[k.val] (by simpa [hmk] using hkm.symm)
    · exact hkm_ne hk

@[simp] lemma pairStepGraph_adj {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    (p q : DistinctPair w.length) :
    (pairStepGraph w).Adj p q ↔ pairStep w p q ∨ pairStep w q p := by
  rw [pairStepGraph_def, SimpleGraph.fromRel_adj, and_iff_right_iff_imp]
  rintro (h | h) rfl <;> exact pairStep_irrefl hne hcr hprim p h

/-- Connected components of `pairStepGraph w` coincide with `Quotient (pairEquivSetoid w)`. -/
def pairStepComponentEquiv {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) :
    (pairStepGraph w).ConnectedComponent ≃ Quotient (pairEquivSetoid w) := by
  have hrel (p q : DistinctPair w.length) :
      (pairStepGraph w).Reachable p q ↔ pairEquiv w p q := by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => exact .refl _
      | tail _ hadj ih =>
        rcases (pairStepGraph_adj hne hcr hprim _ _).mp hadj with hs | hs
        · exact .trans _ _ _ ih (.rel _ _ hs)
        · exact .trans _ _ _ ih (.symm _ _ (.rel _ _ hs))
    · induction h with
      | rel _ _ hs =>
        exact Relation.ReflTransGen.single ((pairStepGraph_adj hne hcr hprim _ _).mpr (Or.inl hs))
      | refl _ => exact .refl
      | symm _ _ _ ih =>
        exact (SimpleGraph.reachable_iff_reflTransGen _ _).mp
          ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr ih).symm
      | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  exact @Quotient.congr _ _ (pairStepGraph w).reachableSetoid (pairEquivSetoid w)
    (Equiv.refl _) hrel

/-- Unordered pairs of distinct indices in `Fin w.length` sharing the same generator letter. -/
def SameGenPair {α : Type*} (w : List (α × Bool)) : Type :=
  {p : DistinctPair w.length // Sym2.lift ⟨fun i j ↦ w[i.val].1 = w[j.val].1,
    fun _ _ ↦ propext eq_comm⟩ p.val}

instance {α : Type*} (w : List (α × Bool)) : Finite (SameGenPair w) := Subtype.finite

private def finGet {β : Type*} (w : List β) (i : Fin w.length) : β := w[i.val]

private lemma finGet_eq {β : Type*} (w : List β) (i : Fin w.length) : finGet w i = w[i.val] := rfl

private abbrev dpVal {L : ℕ} (p : DistinctPair L) : Sym2 (Fin L) := p.val

private lemma dpVal_injective {L : ℕ} : Function.Injective (dpVal (L := L)) := fun _ _ ↦ Subtype.ext

private noncomputable def rawEdgeSym2 {α : Type*} (w : List (α × Bool)) :
    Sym2 (Fin w.length) → Sym2 (Sym2 (Fin w.length)) := by
  classical
  refine Sym2.lift ⟨fun k m ↦ if w[k.val].2 = w[m.val].2 then s(s(k, m), s(finNext k, finNext m))
    else s(s(k, finNext m), s(finNext k, m)), fun k m ↦ ?_⟩
  by_cases hs : w[k.val].2 = w[m.val].2
  · simp only [hs, ↓reduceIte]; congr 1 <;> exact Sym2.eq_swap
  · simp only [hs, Ne.symm hs, ↓reduceIte]; rw [Sym2.eq_swap]; congr 1 <;> exact Sym2.eq_swap

private lemma rawEdgeSym2_mk {α : Type*} (w : List (α × Bool)) (k m : Fin w.length) :
    rawEdgeSym2 w s(k, m) = if w[k.val].2 = w[m.val].2 then s(s(k, m), s(finNext k, finNext m))
      else s(s(k, finNext m), s(finNext k, m)) := rfl

private lemma rawEdgeSym2_mem_edgeSet {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    (x : SameGenPair w) :
    ∃ e : (pairStepGraph w).edgeSet, Sym2.map dpVal e.1 = rawEdgeSym2 w x.1.val := by
  rcases x with ⟨⟨z, hz⟩, hfst⟩
  induction z using Sym2.ind with
  | _ k m =>
    have hkm : k ≠ m := Sym2.mk_isDiag_iff.not.mp hz
    dsimp only [Sym2.lift_mk] at hfst
    rcases (fst_eq_iff_eq_or_eq_bar w[k.val] w[m.val]).mp hfst with heq | hbar
    · let p : DistinctPair w.length := mkPair hkm
      let q : DistinctPair w.length := mkPair (fun h ↦ hkm (finNext_injective h))
      refine ⟨⟨s(p, q), (pairStepGraph_adj hne hcr hprim p q).mpr
        (Or.inl (Or.inl ⟨k, m, hkm, heq, rfl, rfl⟩))⟩, ?_⟩
      simp [rawEdgeSym2_mk, congrArg Prod.snd heq, p, q, dpVal]
    · have hsnd : w[k.val].2 ≠ w[m.val].2 := by rw [hbar, bar_snd]; cases w[m.val].2 <;> decide
      have hcr_fin (i : Fin w.length) : finGet w (finNext i) ≠ bar (finGet w i) :=
        (isCyclicallyReduced_iff_forall_fin w).mp hcr i
      have hknm : k ≠ finNext m := fun h ↦ hcr_fin m (by rw [← h]; exact hbar)
      have hnkm : finNext k ≠ m :=
        fun h ↦ hcr_fin k (by rw [h, finGet_eq, finGet_eq, hbar, bar_bar])
      let p : DistinctPair w.length := mkPair hknm
      let q : DistinctPair w.length := mkPair hnkm
      refine ⟨⟨s(p, q), (pairStepGraph_adj hne hcr hprim p q).mpr
        (Or.inl (Or.inr ⟨k, m, hkm, hbar, rfl, rfl⟩))⟩, ?_⟩
      simp [rawEdgeSym2_mk, hsnd, p, q, dpVal]

private noncomputable def edgeOfSameGenPair {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    (x : SameGenPair w) : (pairStepGraph w).edgeSet :=
  (rawEdgeSym2_mem_edgeSet hne hcr hprim x).choose

private lemma edgeOfSameGenPair_map_val {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) (x : SameGenPair w) :
    Sym2.map dpVal (edgeOfSameGenPair hne hcr hprim x).1 = rawEdgeSym2 w x.1.val :=
  (rawEdgeSym2_mem_edgeSet hne hcr hprim x).choose_spec

private lemma three_le_length_of_eq_and_bar {α : Type*} {w : List (α × Bool)}
    {k m k' m' : Fin w.length}
    (hkm : k ≠ m) (heq : finGet w k = finGet w m) (hbar : finGet w k' = bar (finGet w m')) :
    3 ≤ w.length := by
  by_contra hlt
  have hl2 : w.length = 2 := by
    have := k.isLt; have := m.isLt; have : k.val ≠ m.val := fun h ↦ hkm (Fin.ext h); omega
  have h01 : w[0]'(by omega) = w[1]'(by omega) := by
    have hk01 : k.val = 0 ∧ m.val = 1 ∨ k.val = 1 ∧ m.val = 0 := by
      have := k.isLt; have := m.isLt; have : k.val ≠ m.val := fun h ↦ hkm (Fin.ext h); omega
    rcases hk01 with ⟨hk0, hm1⟩ | ⟨hk1, hm0⟩
    · simpa [finGet, hk0, hm1] using heq
    · simpa [finGet, hk1, hm0] using heq.symm
  have hk' : k'.val = 0 ∨ k'.val = 1 := by have := k'.isLt; omega
  have hm' : m'.val = 0 ∨ m'.val = 1 := by have := m'.isLt; omega
  have hself : w[0]'(by omega) = bar (w[0]'(by omega)) := by
    rcases hk' with hk0 | hk1 <;> rcases hm' with hm0 | hm1
    · simpa [finGet, hk0, hm0] using hbar
    · simpa [finGet, hk0, hm1, ← h01] using hbar
    · simpa [finGet, hk1, hm0, ← h01] using hbar
    · simpa [finGet, hk1, hm1, ← h01] using hbar
  exact bar_ne_self _ hself.symm

private lemma finNext_finNext_eq_self_imp_two {L : ℕ} (h2 : 2 ≤ L) {i : Fin L}
    (hii : finNext (finNext i) = i) : L = 2 := by
  have hi := i.isLt
  have h2v : (i.val + 2) % L = i.val := by
    simpa [finNext_val, Nat.mod_add_mod, Nat.add_assoc] using congrArg Fin.val hii
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (by omega : i.val ≤ i.val + 2)).mp
    (by rw [h2v, Nat.mod_eq_of_lt hi] : i.val % L = (i.val + 2) % L)
  have hdvd : L ∣ 2 := ⟨q, by omega⟩
  have := Nat.le_of_dvd (by decide) hdvd; omega

private lemma finNext_finNext_ne_of_three_le {L : ℕ} (h3 : 3 ≤ L) (i : Fin L) :
    finNext (finNext i) ≠ i :=
  fun h ↦ absurd (finNext_finNext_eq_self_imp_two (by omega) h) (by omega)

private lemma finNext_finNext_eq_of_two_le {L : ℕ} (h2 : 2 ≤ L) {i j : Fin L}
    (hij : finNext (finNext i) = j) (hji : finNext (finNext j) = i) :
    (L = 2 ∧ i = j) ∨ (L = 4 ∧ (i.val + 2) % 4 = j.val ∧ i ≠ j) := by
  have hi := i.isLt; have hj := j.isLt
  have hij_v : (i.val + 2) % L = j.val := by
    simpa [finNext_val, Nat.mod_add_mod, Nat.add_assoc] using congrArg Fin.val hij
  have h4 : (i.val + 4) % L = i.val := by
    have hv := congrArg Fin.val (show finNext (finNext (finNext (finNext i))) = i by rw [hij, hji])
    simpa [finNext_val, Nat.mod_add_mod, Nat.add_assoc] using hv
  have hdvd : L ∣ 4 := by
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (by omega : i.val ≤ i.val + 4)).mp
      (by rw [h4, Nat.mod_eq_of_lt hi] : i.val % L = (i.val + 4) % L)
    exact ⟨q, by omega⟩
  have hle4 := Nat.le_of_dvd (by decide) hdvd
  have hcases : L = 2 ∨ L = 3 ∨ L = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, Fin.ext (by omega)⟩
  · exfalso; obtain ⟨q, hq⟩ := hdvd; omega
  · refine Or.inr ⟨rfl, hij_v, fun heq ↦ ?_⟩
    have := hij_v.trans (congrArg Fin.val heq).symm; omega

private lemma eq_of_fst_snd_eq {α : Type*} {a b : α × Bool} (h1 : a.1 = b.1) (h2 : a.2 = b.2) :
    a = b := Prod.ext h1 h2

private lemma bar_of_fst_eq_snd_ne {α : Type*} {a b : α × Bool} (h1 : a.1 = b.1) (h2 : a.2 ≠ b.2) :
    a = bar b :=
  ((fst_eq_iff_eq_or_eq_bar a b).mp h1).resolve_left (fun h ↦ h2 (congrArg Prod.snd h))

private lemma sym2_eq_of_length_two {L : ℕ} (hl : L = 2) {a b c d : Fin L}
    (hab : a ≠ b) (hcd : c ≠ d) : s(a, b) = s(c, d) := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  have : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have : c.val ≠ d.val := fun h ↦ hcd (Fin.ext h)
  by_cases hac : a.val = c.val
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hac, Fin.ext (by omega)⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)

private lemma not_fwd_eq_rev_edge {α : Type*} {w : List (α × Bool)}
    (hcr : IsCyclicallyReduced w) {k₁ m₁ k₂ m₂ : Fin w.length}
    (hkm₁ : k₁ ≠ m₁) (heq₁ : finGet w k₁ = finGet w m₁)
    (hbar₂ : finGet w k₂ = bar (finGet w m₂))
    (hraw : s(s(k₁, m₁), s(finNext k₁, finNext m₁)) =
      s(s(k₂, finNext m₂), s(finNext k₂, m₂))) : False := by
  have hcr_fin (i : Fin w.length) : finGet w (finNext i) ≠ bar (finGet w i) :=
    (isCyclicallyReduced_iff_forall_fin w).mp hcr i
  have hbar₂' : finGet w m₂ = bar (finGet w k₂) := by rw [hbar₂, bar_bar]
  have h3 := three_le_length_of_eq_and_bar hkm₁ heq₁ hbar₂
  simp only [Sym2.eq_iff] at hraw
  rcases hraw with ⟨⟨hk1, hm1⟩ | ⟨hk1, hm1⟩, ⟨hk2, hm2⟩ | ⟨hk2, hm2⟩⟩ |
      ⟨⟨hk1, hm1⟩ | ⟨hk1, hm1⟩, ⟨hk2, hm2⟩ | ⟨hk2, hm2⟩⟩
  · exact finNext_finNext_ne_of_three_le h3 m₂ (by rw [← hm1, hm2])
  · exact hcr_fin k₁ (by rw [hk2, hbar₂', ← hk1])
  · exact hcr_fin m₂ (by rw [← hk1, heq₁, hm1, hbar₂])
  · exact finNext_finNext_ne_of_three_le h3 m₂ ((congrArg finNext hk1).symm.trans hk2)
  · exact finNext_finNext_ne_of_three_le h3 k₂ (by rw [← hk1, hk2])
  · exact hcr_fin k₂ (by rw [← hk1, heq₁, hm1, hbar₂'])
  · exact hcr_fin k₂ (by rw [← hm1, ← heq₁, hk1, hbar₂'])
  · exact finNext_finNext_ne_of_three_le h3 k₂ ((congrArg finNext hm1).symm.trans hm2)

private def intFin {L : ℕ} (hpos : 0 < L) (a : ℤ) : Fin L :=
  ⟨(a % (L : ℤ)).toNat, mod_toNat_lt hpos a⟩

private lemma intFin_coe {L : ℕ} (hpos : 0 < L) (i : Fin L) : intFin hpos i.val = i := by
  apply Fin.ext
  simp [intFin, Int.emod_eq_of_lt (Int.natCast_nonneg i.val) (Nat.cast_lt.mpr i.isLt)]

private lemma intFin_add_one {L : ℕ} (hpos : 0 < L) (a : ℤ) :
    intFin hpos (a + 1) = finNext (intFin hpos a) := by
  apply Fin.ext; rw [finNext_val]
  have hpz : (0 : ℤ) < L := Nat.cast_pos.mpr hpos
  have h1 := Int.emod_nonneg a (ne_of_gt hpz); have := Int.emod_nonneg (a + 1) (ne_of_gt hpz)
  have heqz : ((((intFin hpos a).val + 1) % L : ℕ) : ℤ) = (a + 1) % (L : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_add, Nat.cast_one]; dsimp [intFin]
    rw [Int.toNat_of_nonneg h1, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have := Nat.mod_lt ((intFin hpos a).val + 1) hpos; have := Int.emod_lt_of_pos (a + 1) hpz
  change ((a + 1) % (L : ℤ)).toNat = ((intFin hpos a).val + 1) % L; omega

private lemma edgeOfSameGenPair_bijective {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) :
    Function.Bijective (edgeOfSameGenPair hne hcr hprim) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hraw : rawEdgeSym2 w x₁.1.val = rawEdgeSym2 w x₂.1.val := by
      rw [← edgeOfSameGenPair_map_val hne hcr hprim x₁,
        ← edgeOfSameGenPair_map_val hne hcr hprim x₂, h]
    rcases x₁ with ⟨⟨z₁, hz₁⟩, hf₁⟩; rcases x₂ with ⟨⟨z₂, hz₂⟩, hf₂⟩
    induction z₁ using Sym2.ind with | _ k₁ m₁ => induction z₂ using Sym2.ind with | _ k₂ m₂ =>
      apply Subtype.ext; apply Subtype.ext
      dsimp only [Sym2.lift_mk] at hraw hf₁ hf₂ ⊢
      have hkm₁ : k₁ ≠ m₁ := Sym2.mk_isDiag_iff.not.mp hz₁
      have hkm₂ : k₂ ≠ m₂ := Sym2.mk_isDiag_iff.not.mp hz₂
      have hl2 : 2 ≤ w.length := by
        have := k₁.isLt; have := m₁.isLt; have : k₁.val ≠ m₁.val := fun hv ↦ hkm₁ (Fin.ext hv)
        omega
      rw [rawEdgeSym2_mk, rawEdgeSym2_mk] at hraw
      by_cases hs₁ : w[k₁.val].2 = w[m₁.val].2 <;> by_cases hs₂ : w[k₂.val].2 = w[m₂.val].2
      · simp only [hs₁, hs₂, ↓reduceIte, Sym2.eq_iff] at hraw
        have heq₁ : finGet w k₁ = finGet w m₁ := eq_of_fst_snd_eq hf₁ hs₁
        have heq₂ : finGet w k₂ = finGet w m₂ := eq_of_fst_snd_eq hf₂ hs₂
        rcases hraw with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr h1
        · exfalso
          have hff : finNext (finNext k₁) = k₁ ∧ finNext (finNext m₁) = m₁ ∨
              finNext (finNext k₁) = m₁ ∧ finNext (finNext m₁) = k₁ := by
            rcases h1 with ⟨hk1, hm1⟩ | ⟨hk1, hm1⟩ <;> rcases h2 with ⟨hk2, hm2⟩ | ⟨hk2, hm2⟩
            · exact Or.inl ⟨by rw [hk2, ← hk1], by rw [hm2, ← hm1]⟩
            · exact Or.inr ⟨by rw [hk2, ← hm1], by rw [hm2, ← hk1]⟩
            · exact Or.inr ⟨by rw [hk2, ← hm1], by rw [hm2, ← hk1]⟩
            · exact Or.inl ⟨by rw [hk2, ← hk1], by rw [hm2, ← hm1]⟩
          rcases hff with ⟨haa, _⟩ | ⟨hab2, hba2⟩
          · exact not_length_two_eq_of_primitive hne hcr hprim
              (finNext_finNext_eq_self_imp_two hl2 haa) hkm₁ heq₁
          · rcases finNext_finNext_eq_of_two_le hl2 hab2 hba2 with ⟨_, heq_km⟩ | ⟨hl4, hij_v, _⟩
            · exact hkm₁ heq_km
            · have hw_next : finGet w (finNext k₁) = finGet w (finNext m₁) := by
                rcases h2 with ⟨hk2, hm2⟩ | ⟨hk2, hm2⟩ <;> rw [hk2, hm2]
                · exact heq₂
                · exact heq₂.symm
              have hper2 (i : Fin w.length) : finGet w (finNext (finNext i)) = finGet w i := by
                have := i.isLt; have := k₁.isLt; have := m₁.isLt
                have : (finNext k₁).val = (k₁.val + 1) % 4 := by simp [finNext_val, hl4]
                have : (finNext m₁).val = (m₁.val + 1) % 4 := by simp [finNext_val, hl4]
                have hcases : i = k₁ ∨ i = m₁ ∨ i = finNext k₁ ∨ i = finNext m₁ := by
                  apply Or.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext Fin.ext)); omega
                rcases hcases with rfl | rfl | rfl | rfl
                · rw [hab2]; exact heq₁.symm
                · rw [hba2]; exact heq₁
                · rw [hab2]; exact hw_next.symm
                · rw [hba2]; exact hw_next
              have hp0 : 0 < w.length := by omega
              refine shiftInt_periodicBiWord_ne_of_not_isProperPower hne hcr hprim
                (by decide : 0 < 2) (by omega) (BiInfiniteReducedWord.ext fun n ↦ ?_)
              have hn2 : intFin hp0 (n + 2) = finNext (finNext (intFin hp0 n)) := by
                rw [show n + 2 = (n + 1) + 1 by omega, intFin_add_one, intFin_add_one]
              simpa [shiftInt_apply, periodicBiWord_apply, intFin, finGet] using
                (congrArg (finGet w) hn2).trans (hper2 (intFin hp0 n))
      · simp only [hs₁, hs₂, ↓reduceIte] at hraw
        exact (not_fwd_eq_rev_edge hcr hkm₁ (eq_of_fst_snd_eq hf₁ hs₁)
          (bar_of_fst_eq_snd_ne hf₂ hs₂) hraw).elim
      · simp only [hs₁, hs₂, ↓reduceIte] at hraw
        exact (not_fwd_eq_rev_edge hcr hkm₂ (eq_of_fst_snd_eq hf₂ hs₂)
          (bar_of_fst_eq_snd_ne hf₁ hs₁) hraw.symm).elim
      · simp only [hs₁, hs₂, ↓reduceIte, Sym2.eq_iff] at hraw
        by_cases h3 : 3 ≤ w.length
        · rcases hraw with ⟨⟨hk1, hm1⟩ | ⟨hk1, hm1⟩, ⟨hk2, hm2⟩ | ⟨hk2, hm2⟩⟩ |
              ⟨⟨hk1, hm1⟩ | ⟨hk1, hm1⟩, ⟨hk2, hm2⟩ | ⟨hk2, hm2⟩⟩
          · rw [hk1, finNext_injective hm1]
          · rw [← hk2, hm2, hk1]
          · rw [← hm2, finNext_injective hk2]
          · exact (finNext_finNext_ne_of_three_le h3 m₂ (by rw [← hk1, hk2])).elim
          · exact (finNext_finNext_ne_of_three_le h3 k₂ (by rw [← hk1, hk2])).elim
          · rw [← hm1, hm2, hk1, Sym2.eq_swap]
          · rw [← hk2, hm2, hk1, Sym2.eq_swap]
          · rw [hk1, hm2, Sym2.eq_swap]
        · exact sym2_eq_of_length_two (by omega) hkm₁ hkm₂
  · induction e using Sym2.ind with
    | _ p q =>
      have mk_pre {u v : DistinctPair w.length} (hs : pairStep w u v) :
          ∃ x : SameGenPair w, rawEdgeSym2 w x.1.val = s(dpVal u, dpVal v) := by
        rcases hs with ⟨k, m, hkm, heq, hu, hv⟩ | ⟨k, m, hkm, hbar, hu, hv⟩
        · exact ⟨⟨mkPair hkm, by dsimp; rw [heq]⟩,
            by simp [rawEdgeSym2_mk, congrArg Prod.snd heq, dpVal, hu, hv]⟩
        · have hsnd : w[k.val].2 ≠ w[m.val].2 := by rw [hbar, bar_snd]; cases w[m.val].2 <;> decide
          exact ⟨⟨mkPair hkm, by dsimp; rw [hbar, bar_fst]⟩,
            by simp [rawEdgeSym2_mk, hsnd, dpVal, hu, hv]⟩
      rcases (pairStepGraph_adj hne hcr hprim p q).mp he with hs | hs
      · obtain ⟨x, hx⟩ := mk_pre hs
        exact ⟨x, Subtype.ext (Sym2.map.injective dpVal_injective
          (by rw [edgeOfSameGenPair_map_val, hx, Sym2.map_mk]))⟩
      · obtain ⟨x, hx⟩ := mk_pre hs
        exact ⟨x, Subtype.ext (Sym2.map.injective dpVal_injective
          (by rw [edgeOfSameGenPair_map_val, hx, Sym2.map_mk, Sym2.eq_swap]))⟩

private lemma periodicBiWord_eq_finGet {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (a : ℤ) :
    periodicBiWord w hne hcr a = finGet w (intFin (List.length_pos_iff.mpr hne) a) := rfl

private lemma periodicBiWord_add_mul_len {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (a k : ℤ) :
    periodicBiWord w hne hcr (a + k * w.length) = periodicBiWord w hne hcr a := by
  simp [periodicBiWord_apply, Int.add_mul_emod_self_right]

private def isFwdAdj {α : Type*} (w : List (α × Bool)) (p q : DistinctPair w.length) : Prop :=
  (∃ k m : Fin w.length, k ≠ m ∧ w[k.val] = w[m.val] ∧
      p.val = s(k, m) ∧ q.val = s(finNext k, finNext m)) ∨
    (∃ k m : Fin w.length, k ≠ m ∧ w[k.val] = w[m.val] ∧
      q.val = s(k, m) ∧ p.val = s(finNext k, finNext m))

private def isRevAdj {α : Type*} (w : List (α × Bool)) (p q : DistinctPair w.length) : Prop :=
  (∃ k m : Fin w.length, k ≠ m ∧ w[k.val] = bar w[m.val] ∧
      p.val = s(k, finNext m) ∧ q.val = s(finNext k, m)) ∨
    (∃ k m : Fin w.length, k ≠ m ∧ w[k.val] = bar w[m.val] ∧
      q.val = s(k, finNext m) ∧ p.val = s(finNext k, m))

private lemma adj_iff_fwd_or_rev {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    (p q : DistinctPair w.length) :
    (pairStepGraph w).Adj p q ↔ isFwdAdj w p q ∨ isRevAdj w p q := by
  rw [pairStepGraph_adj hne hcr hprim, pairStep_def, pairStep_def, isFwdAdj, isRevAdj]
  exact or_or_or_comm

private lemma not_isFwdAdj_and_isRevAdj {α : Type*} {w : List (α × Bool)}
    (hcr : IsCyclicallyReduced w) {p q r : DistinctPair w.length}
    (hf : isFwdAdj w p q) (hr : isRevAdj w p r) : False := by
  have hcr_fin (i : Fin w.length) : finGet w (finNext i) ≠ bar (finGet w i) :=
    (isCyclicallyReduced_iff_forall_fin w).mp hcr i
  obtain ⟨k', m', hb, hp_r⟩ : ∃ k' m' : Fin w.length, finGet w k' = bar (finGet w m') ∧
      p.val = s(k', finNext m') := by
    rcases hr with ⟨k', m', _, hb, hp, _⟩ | ⟨k', m', _, hb, _, hp⟩
    · exact ⟨k', m', hb, hp⟩
    · exact ⟨m', k', by change w[m'.val] = bar w[k'.val]; rw [hb, bar_bar], hp.trans Sym2.eq_swap⟩
  rcases hf with ⟨k, m, _, heq, hp_f, _⟩ | ⟨k, m, _, heq, _, hp_f⟩
  · have heq' : finGet w k = finGet w m := heq
    rcases Sym2.eq_iff.mp (hp_f.symm.trans hp_r) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcr_fin m' (by rw [← heq', hb])
    · exact hcr_fin m' (by rw [heq', hb])
  · have heq' : finGet w k = finGet w m := heq
    rcases Sym2.eq_iff.mp (hp_f.symm.trans hp_r) with ⟨hk, hm⟩ | ⟨hk, hm⟩
    · exact hcr_fin k (by rw [hk, hb, ← finNext_injective hm, ← heq'])
    · exact hcr_fin m (by rw [hm, hb, ← finNext_injective hk, heq'])

private lemma fwd_step_from_int {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) {p q : DistinctPair w.length}
    {a b : ℤ} (hf : isFwdAdj w p q)
    (hp : p.val = s(intFin (List.length_pos_iff.mpr hne) a,
      intFin (List.length_pos_iff.mpr hne) b)) :
    let hpos := List.length_pos_iff.mpr hne
    let W := periodicBiWord w hne hcr
    (W a = W b ∧ q.val = s(intFin hpos (a + 1), intFin hpos (b + 1))) ∨
      (W (a - 1) = W (b - 1) ∧ q.val = s(intFin hpos (a - 1), intFin hpos (b - 1))) := by
  have hpos := List.length_pos_iff.mpr hne
  rcases hf with ⟨k, m, _, heq, hp', hq⟩ | ⟨k, m, _, heq, hq, hp'⟩
  · left
    rcases Sym2.eq_iff.mp (hp.symm.trans hp') with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨by simpa [periodicBiWord_eq_finGet, ha, hb, finGet_eq] using heq,
        by rw [hq, intFin_add_one, intFin_add_one, ha, hb]⟩
    · exact ⟨by simpa [periodicBiWord_eq_finGet, ha, hb, finGet_eq] using heq.symm,
        by rw [hq, intFin_add_one, intFin_add_one, ha, hb, Sym2.eq_swap]⟩
  · right
    have ha1 : intFin hpos a = finNext (intFin hpos (a - 1)) := by
      simpa using intFin_add_one hpos (a - 1)
    have hb1 : intFin hpos b = finNext (intFin hpos (b - 1)) := by
      simpa using intFin_add_one hpos (b - 1)
    rcases Sym2.eq_iff.mp (hp.symm.trans hp') with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' := finNext_injective (ha1.symm.trans ha)
      have hb' := finNext_injective (hb1.symm.trans hb)
      exact ⟨by simpa [periodicBiWord_eq_finGet, ha', hb', finGet_eq] using heq,
        by rw [hq, ha', hb']⟩
    · have ha' := finNext_injective (ha1.symm.trans ha)
      have hb' := finNext_injective (hb1.symm.trans hb)
      exact ⟨by simpa [periodicBiWord_eq_finGet, ha', hb', finGet_eq] using heq.symm,
        by rw [hq, ha', hb', Sym2.eq_swap]⟩

private lemma rev_step_from_int {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) {p q : DistinctPair w.length}
    {a b : ℤ} (hr : isRevAdj w p q)
    (hp : p.val = s(intFin (List.length_pos_iff.mpr hne) a,
      intFin (List.length_pos_iff.mpr hne) b)) :
    let hpos := List.length_pos_iff.mpr hne
    let W := periodicBiWord w hne hcr
    (W a = bar (W (b - 1)) ∧ q.val = s(intFin hpos (a + 1), intFin hpos (b - 1))) ∨
      (W (a - 1) = bar (W b) ∧ q.val = s(intFin hpos (a - 1), intFin hpos (b + 1))) := by
  have hpos := List.length_pos_iff.mpr hne
  have ha1 : intFin hpos a = finNext (intFin hpos (a - 1)) := by
    simpa using intFin_add_one hpos (a - 1)
  have hb1 : intFin hpos b = finNext (intFin hpos (b - 1)) := by
    simpa using intFin_add_one hpos (b - 1)
  obtain ⟨k, m, hb, hp', hq⟩ : ∃ k m : Fin w.length, finGet w k = bar (finGet w m) ∧
      p.val = s(k, finNext m) ∧ q.val = s(finNext k, m) := by
    rcases hr with ⟨k, m, _, hb, hp', hq⟩ | ⟨k, m, _, hb, hq, hp'⟩
    · exact ⟨k, m, hb, hp', hq⟩
    · exact ⟨m, k, by change w[m.val] = bar w[k.val]; rw [hb, bar_bar],
        hp'.trans Sym2.eq_swap, hq.trans Sym2.eq_swap⟩
  rcases Sym2.eq_iff.mp (hp.symm.trans hp') with ⟨ha, hbm⟩ | ⟨ha, hbm⟩
  · have hb' := finNext_injective (hb1.symm.trans hbm)
    exact Or.inl ⟨by simpa [periodicBiWord_eq_finGet, ha, hb'] using hb,
      by rw [hq, intFin_add_one, ha, hb']⟩
  · have ha' := finNext_injective (ha1.symm.trans ha)
    exact Or.inr ⟨by simp only [periodicBiWord_eq_finGet, ha', hbm]; rw [hb, bar_bar],
      by rw [hq, intFin_add_one, ha', hbm, Sym2.eq_swap]⟩

private lemma intFin_eq_iff_dvd {L : ℕ} (hpos : 0 < L) (a b : ℤ) :
    intFin hpos a = intFin hpos b ↔ (L : ℤ) ∣ (b - a) := by
  have hpz : (0 : ℤ) < L := Nat.cast_pos.mpr hpos
  have := Int.emod_nonneg a (ne_of_gt hpz); have := Int.emod_nonneg b (ne_of_gt hpz)
  refine ⟨fun h ↦ ?_, fun hdvd ↦ ?_⟩
  · have hv := congrArg Fin.val h; dsimp [intFin] at hv
    exact Int.ModEq.dvd (by omega : a % (L : ℤ) = b % (L : ℤ))
  · have hmod : a % (L : ℤ) = b % (L : ℤ) := Int.modEq_iff_dvd.mpr hdvd
    apply Fin.ext; simp [intFin, hmod]

private lemma fwd_cycle_pos_step {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) {u : DistinctPair w.length}
    (c : (pairStepGraph w).Walk u u) (hc : c.IsCycle)
    (hall : ∀ i < c.length, isFwdAdj w (c.getVert i) (c.getVert (i + 1)))
    (a₀ b₀ : ℤ)
    (hp0 : (c.getVert 0).val = s(intFin (List.length_pos_iff.mpr hne) a₀,
      intFin (List.length_pos_iff.mpr hne) b₀))
    (hp1 : (c.getVert 1).val = s(intFin (List.length_pos_iff.mpr hne) (a₀ + 1),
      intFin (List.length_pos_iff.mpr hne) (b₀ + 1)))
    (hw0 : periodicBiWord w hne hcr a₀ = periodicBiWord w hne hcr b₀) :
    ∀ r ≤ c.length,
      (c.getVert r).val = s(intFin (List.length_pos_iff.mpr hne) (a₀ + r),
        intFin (List.length_pos_iff.mpr hne) (b₀ + r)) ∧
      (0 < r → (c.getVert (r - 1)).val =
        s(intFin (List.length_pos_iff.mpr hne) (a₀ + (r - 1 : ℕ)),
          intFin (List.length_pos_iff.mpr hne) (b₀ + (r - 1 : ℕ)))) ∧
      (r < c.length → periodicBiWord w hne hcr (a₀ + r) = periodicBiWord w hne hcr (b₀ + r)) := by
  let hpos := List.length_pos_iff.mpr hne
  intro r hr; induction r with
  | zero =>
    simp only [Nat.cast_zero, add_zero, lt_self_iff_false, IsEmpty.forall_iff, true_and]
    exact ⟨hp0, fun _ ↦ hw0⟩
  | succ r ih =>
    obtain ⟨hvr, hprev_r, _⟩ := ih (by omega)
    have hvr1 : (c.getVert (r + 1)).val =
        s(intFin hpos (a₀ + ↑(r + 1)), intFin hpos (b₀ + ↑(r + 1))) := by
      rcases r with _ | r'
      · simpa using hp1
      · rcases fwd_step_from_int hne hcr (hall (r' + 1) (by omega)) hvr with ⟨_, hq⟩ | ⟨_, hback⟩
        · simpa [Nat.cast_add, add_assoc] using hq
        · exfalso
          have hp_prev : (c.getVert r').val =
              s(intFin hpos (a₀ + ↑r'), intFin hpos (b₀ + ↑r')) := by
            simpa using hprev_r (Nat.succ_pos r')
          rw [show a₀ + ↑(r' + 1) - 1 = a₀ + ↑r' by omega,
            show b₀ + ↑(r' + 1) - 1 = b₀ + ↑r' by omega] at hback
          exact hc.getVert_sub_one_ne_getVert_add_one (i := r' + 1) (by omega)
            (Subtype.ext (hp_prev.trans hback.symm))
    refine ⟨hvr1, fun _ ↦ hvr, fun hr1 ↦ ?_⟩
    rcases fwd_step_from_int hne hcr (hall (r + 1) hr1) hvr1 with ⟨hw1, _⟩ | ⟨_, hback⟩
    · exact hw1
    · rw [show a₀ + ↑(r + 1) - 1 = a₀ + ↑r by omega,
        show b₀ + ↑(r + 1) - 1 = b₀ + ↑r by omega] at hback
      exact (hc.getVert_sub_one_ne_getVert_add_one (i := r + 1) (by omega)
        (Subtype.ext (hvr.trans hback.symm))).elim

private lemma fwd_cycle_pos_contra {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    {u : DistinctPair w.length} (c : (pairStepGraph w).Walk u u) (hc : c.IsCycle)
    (a₀ b₀ : ℤ) (hab : intFin (List.length_pos_iff.mpr hne) a₀ ≠
      intFin (List.length_pos_iff.mpr hne) b₀)
    (htraj : ∀ r ≤ c.length,
      (c.getVert r).val = s(intFin (List.length_pos_iff.mpr hne) (a₀ + r),
        intFin (List.length_pos_iff.mpr hne) (b₀ + r)) ∧
      (r < c.length → periodicBiWord w hne hcr (a₀ + r) = periodicBiWord w hne hcr (b₀ + r))) :
    False := by
  have hpos := List.length_pos_iff.mpr hne
  have hLp : (0 : ℤ) < w.length := Nat.cast_pos.mpr hpos
  let W := periodicBiWord w hne hcr
  have hlen3 := hc.three_le_length
  have hclose : s(intFin hpos a₀, intFin hpos b₀) =
      s(intFin hpos (a₀ + c.length), intFin hpos (b₀ + c.length)) := by
    have h0 := (htraj 0 (by omega)).1; have ht := (htraj c.length le_rfl).1
    simp only [Nat.cast_zero, add_zero, SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_length] at h0 ht
    exact h0.symm.trans ht
  have full_period_contra (hcl : w.length ≤ c.length) : False := by
    have hW_eq (n : ℤ) : W (n + (b₀ - a₀)) = W n := by
      let r : ℕ := ((n - a₀) % (w.length : ℤ)).toNat
      have hr_nn := Int.emod_nonneg (n - a₀) (ne_of_gt hLp)
      have hr_lt : r < w.length := mod_toNat_lt hpos (n - a₀)
      have hwr : W (a₀ + r) = W (b₀ + r) := (htraj r (by omega)).2 (by omega)
      obtain ⟨ka, hka⟩ : (w.length : ℤ) ∣ (n - (a₀ + r)) := by
        have := Int.toNat_of_nonneg hr_nn
        rw [show n - (a₀ + (r : ℤ)) = (n - a₀) - (n - a₀) % (w.length : ℤ) by omega]
        exact Int.dvd_self_sub_emod
      rw [show n + (b₀ - a₀) = (b₀ + r) + ka * w.length by rw [Int.mul_comm]; omega,
        periodicBiWord_add_mul_len, show n = (a₀ + r) + ka * w.length by rw [Int.mul_comm]; omega,
        periodicBiWord_add_mul_len, hwr]
    let d : ℕ := ((b₀ - a₀) % (w.length : ℤ)).toNat
    have hd_nn := Int.emod_nonneg (b₀ - a₀) (ne_of_gt hLp)
    have hd_pos : 0 < d := by
      by_contra hd0
      have hmod0 : (b₀ - a₀) % (w.length : ℤ) = 0 := by have := Int.toNat_of_nonneg hd_nn; omega
      exact hab ((intFin_eq_iff_dvd hpos a₀ b₀).mpr (Int.dvd_of_emod_eq_zero hmod0))
    refine shiftInt_periodicBiWord_ne_of_not_isProperPower hne hcr hprim hd_pos
      (mod_toNat_lt hpos (b₀ - a₀)) (BiInfiniteReducedWord.ext fun n ↦ ?_)
    simp only [shiftInt_apply]
    obtain ⟨kd, hkd⟩ : (w.length : ℤ) ∣ ((b₀ - a₀) - d) := by
      rw [Int.toNat_of_nonneg hd_nn]; exact Int.dvd_self_sub_emod
    have h1 := hW_eq n
    rwa [show b₀ - a₀ = (d : ℤ) + kd * w.length by rw [Int.mul_comm]; omega,
      ← add_assoc, periodicBiWord_add_mul_len] at h1
  rcases Sym2.eq_iff.mp hclose with ⟨ha_t, _⟩ | ⟨hab_t, hba_t⟩
  · obtain ⟨q, hq⟩ := (intFin_eq_iff_dvd hpos a₀ (a₀ + c.length)).mp ha_t
    exact full_period_contra
      (Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp ⟨q, by omega⟩))
  · obtain ⟨kx, hkx⟩ := (intFin_eq_iff_dvd hpos b₀ (a₀ + c.length)).mp hba_t
    obtain ⟨ky, hky⟩ := (intFin_eq_iff_dvd hpos a₀ (b₀ + c.length)).mp hab_t
    have hdvd2 : w.length ∣ 2 * c.length :=
      Int.natCast_dvd_natCast.mp ⟨kx + ky, by push_cast; rw [Int.mul_add]; omega⟩
    have hl_le := Nat.le_of_dvd (by omega) hdvd2
    by_cases hcl : w.length ≤ c.length
    · exact full_period_contra hcl
    · have hL2 : w.length = 2 * c.length := by
        obtain ⟨_ | _ | q', hq2⟩ := hdvd2 <;> try omega
        have := Nat.mul_le_mul_left w.length (by omega : 2 ≤ q' + 2)
        rw [Nat.mul_comm w.length 2, ← hq2] at this; omega
      refine shiftInt_periodicBiWord_ne_of_not_isProperPower hne hcr hprim
        (by omega : 0 < c.length) (by omega : c.length < w.length)
        (BiInfiniteReducedWord.ext fun n ↦ ?_)
      simp only [shiftInt_apply]
      let r : ℕ := ((n - a₀) % (w.length : ℤ)).toNat
      have hr_nn := Int.emod_nonneg (n - a₀) (ne_of_gt hLp)
      have hr_lt : r < w.length := mod_toNat_lt hpos (n - a₀)
      obtain ⟨ka, hka⟩ : (w.length : ℤ) ∣ (n - (a₀ + r)) := by
        rw [Int.toNat_of_nonneg hr_nn, show n - (a₀ + (n - a₀) % (w.length : ℤ)) =
          (n - a₀) - (n - a₀) % (w.length : ℤ) by omega]; exact Int.dvd_self_sub_emod
      by_cases hrc : r < c.length
      · rw [show n + (c.length : ℤ) = (b₀ + r) + (ka + kx) * w.length by
            rw [Int.add_mul, Int.mul_comm ka, Int.mul_comm kx]; omega,
          periodicBiWord_add_mul_len,
          show n = (a₀ + r) + ka * w.length by rw [Int.mul_comm]; omega,
          periodicBiWord_add_mul_len, (htraj r (by omega)).2 hrc]
      · let s := r - c.length
        have hL2z : (w.length : ℤ) = 2 * c.length := by exact_mod_cast hL2
        rw [show n + (c.length : ℤ) = (a₀ + s) + (ka + 1) * w.length by
            rw [Int.add_mul, Int.one_mul, Int.mul_comm ka]; omega,
          periodicBiWord_add_mul_len,
          show n = (b₀ + s) + (ka + kx) * w.length by
            rw [Int.add_mul, Int.mul_comm ka, Int.mul_comm kx]; omega,
          periodicBiWord_add_mul_len, (htraj s (by omega)).2 (by omega)]

private lemma walk_fwd_contra {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w))
    {u : DistinctPair w.length} (c : (pairStepGraph w).Walk u u) (hc : c.IsCycle)
    (hall : ∀ i < c.length, isFwdAdj w (c.getVert i) (c.getVert (i + 1))) : False := by
  have hpos := List.length_pos_iff.mpr hne; have hlen3 := hc.three_le_length
  obtain ⟨i₀, j₀, hij, hu_eq⟩ : ∃ i₀ j₀ : Fin w.length, i₀ ≠ j₀ ∧ u.val = s(i₀, j₀) := by
    rcases u with ⟨z, hz⟩; induction z using Sym2.ind with
    | _ i₀ j₀ => exact ⟨i₀, j₀, Sym2.mk_isDiag_iff.not.mp hz, rfl⟩
  have hp0 : (c.getVert 0).val = s(intFin hpos i₀.val, intFin hpos j₀.val) := by
    rw [SimpleGraph.Walk.getVert_zero, hu_eq, intFin_coe, intFin_coe]
  have hab : intFin hpos i₀.val ≠ intFin hpos j₀.val := by rwa [intFin_coe, intFin_coe]
  rcases fwd_step_from_int hne hcr (hall 0 (by omega)) hp0 with ⟨hw0, hp1⟩ | ⟨_, hp1_c⟩
  · have hstep := fwd_cycle_pos_step hne hcr c hc hall i₀.val j₀.val hp0 hp1 hw0
    exact fwd_cycle_pos_contra hne hcr hprim c hc i₀.val j₀.val hab
      (fun r hr ↦ ⟨(hstep r hr).1, (hstep r hr).2.2⟩)
  · have hall_rev : ∀ i < c.reverse.length,
        isFwdAdj w (c.reverse.getVert i) (c.reverse.getVert (i + 1)) := by
      intro i hi; rw [SimpleGraph.Walk.length_reverse] at hi
      rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse,
        show c.length - i = (c.length - 1 - i) + 1 by omega,
        show c.length - (i + 1) = c.length - 1 - i by omega]
      exact (hall (c.length - 1 - i) (by omega)).symm
    have hp0_rev : (c.reverse.getVert 0).val = s(intFin hpos i₀.val, intFin hpos j₀.val) := by
      rw [SimpleGraph.Walk.getVert_zero, hu_eq, intFin_coe, intFin_coe]
    rcases fwd_step_from_int hne hcr
        (hall_rev 0 (by rw [SimpleGraph.Walk.length_reverse]; omega)) hp0_rev
        with ⟨hw0_r, hp1_r⟩ | ⟨_, hp1_neg⟩
    · have hstep := fwd_cycle_pos_step hne hcr c.reverse hc.reverse hall_rev
        i₀.val j₀.val hp0_rev hp1_r hw0_r
      exact fwd_cycle_pos_contra hne hcr hprim c.reverse hc.reverse i₀.val j₀.val hab
        (fun r hr ↦ ⟨(hstep r hr).1, (hstep r hr).2.2⟩)
    · have heq_sp : c.getVert 1 = c.getVert (c.length - 1) := Subtype.ext
        (hp1_c.trans (hp1_neg.symm.trans (congrArg Subtype.val (c.getVert_reverse 1))))
      have := hc.getVert_injOn (by simp; omega) (by simp; omega) heq_sp; omega

private lemma rev_cycle_pos_step {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) {u : DistinctPair w.length}
    (c : (pairStepGraph w).Walk u u) (hc : c.IsCycle)
    (hall : ∀ i < c.length, isRevAdj w (c.getVert i) (c.getVert (i + 1)))
    (a₀ b₀ : ℤ)
    (hp0 : (c.getVert 0).val = s(intFin (List.length_pos_iff.mpr hne) a₀,
      intFin (List.length_pos_iff.mpr hne) b₀))
    (hp1 : (c.getVert 1).val = s(intFin (List.length_pos_iff.mpr hne) (a₀ + 1),
      intFin (List.length_pos_iff.mpr hne) (b₀ - 1)))
    (hw0 : periodicBiWord w hne hcr a₀ = bar (periodicBiWord w hne hcr (b₀ - 1))) :
    ∀ r ≤ c.length,
      (c.getVert r).val = s(intFin (List.length_pos_iff.mpr hne) (a₀ + r),
        intFin (List.length_pos_iff.mpr hne) (b₀ - r)) ∧
      (0 < r → (c.getVert (r - 1)).val =
        s(intFin (List.length_pos_iff.mpr hne) (a₀ + (r - 1 : ℕ)),
          intFin (List.length_pos_iff.mpr hne) (b₀ - (r - 1 : ℕ)))) ∧
      (r < c.length →
        periodicBiWord w hne hcr (a₀ + r) = bar (periodicBiWord w hne hcr (b₀ - 1 - r))) := by
  let hpos := List.length_pos_iff.mpr hne
  intro r hr; induction r with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_zero, lt_self_iff_false, IsEmpty.forall_iff, true_and]
    exact ⟨hp0, fun _ ↦ hw0⟩
  | succ r ih =>
    obtain ⟨hvr, hprev_r, _⟩ := ih (by omega)
    have hvr1 : (c.getVert (r + 1)).val =
        s(intFin hpos (a₀ + ↑(r + 1)), intFin hpos (b₀ - ↑(r + 1))) := by
      rcases r with _ | r'
      · simpa using hp1
      · rcases rev_step_from_int hne hcr (hall (r' + 1) (by omega)) hvr with ⟨_, hq⟩ | ⟨_, hback⟩
        · rwa [show a₀ + ↑(r' + 1) + 1 = a₀ + ↑(r' + 2) by omega,
            show b₀ - ↑(r' + 1) - 1 = b₀ - ↑(r' + 2) by omega] at hq
        · exfalso
          have hp_prev : (c.getVert r').val =
              s(intFin hpos (a₀ + ↑r'), intFin hpos (b₀ - ↑r')) := by
            simpa using hprev_r (Nat.succ_pos r')
          rw [show a₀ + ↑(r' + 1) - 1 = a₀ + ↑r' by omega,
            show b₀ - ↑(r' + 1) + 1 = b₀ - ↑r' by omega] at hback
          exact hc.getVert_sub_one_ne_getVert_add_one (i := r' + 1) (by omega)
            (Subtype.ext (hp_prev.trans hback.symm))
    refine ⟨hvr1, fun _ ↦ hvr, fun hr1 ↦ ?_⟩
    rcases rev_step_from_int hne hcr (hall (r + 1) hr1) hvr1 with ⟨hw1, _⟩ | ⟨_, hback⟩
    · rwa [show b₀ - ↑(r + 1) - 1 = b₀ - 1 - ↑(r + 1) by omega] at hw1
    · rw [show a₀ + ↑(r + 1) - 1 = a₀ + ↑r by omega,
        show b₀ - ↑(r + 1) + 1 = b₀ - ↑r by omega] at hback
      exact (hc.getVert_sub_one_ne_getVert_add_one (i := r + 1) (by omega)
        (Subtype.ext (hvr.trans hback.symm))).elim

private lemma walk_rev_contra {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) {u : DistinctPair w.length}
    (c : (pairStepGraph w).Walk u u) (hc : c.IsCycle)
    (hall : ∀ i < c.length, isRevAdj w (c.getVert i) (c.getVert (i + 1))) : False := by
  have hpos := List.length_pos_iff.mpr hne
  have hLp : (0 : ℤ) < w.length := Nat.cast_pos.mpr hpos
  let W := periodicBiWord w hne hcr
  have hlen3 := hc.three_le_length
  obtain ⟨i₀, j₀, hij, hu_eq⟩ : ∃ i₀ j₀ : Fin w.length, i₀ ≠ j₀ ∧ u.val = s(i₀, j₀) := by
    rcases u with ⟨z, hz⟩; induction z using Sym2.ind with
    | _ i₀ j₀ => exact ⟨i₀, j₀, Sym2.mk_isDiag_iff.not.mp hz, rfl⟩
  have hp0_ij : (c.getVert 0).val = s(intFin hpos i₀.val, intFin hpos j₀.val) := by
    rw [SimpleGraph.Walk.getVert_zero, hu_eq, intFin_coe, intFin_coe]
  obtain ⟨a₀, b₀, hab, hp0, hp1, hw0⟩ : ∃ a₀ b₀ : ℤ, intFin hpos a₀ ≠ intFin hpos b₀ ∧
      (c.getVert 0).val = s(intFin hpos a₀, intFin hpos b₀) ∧
      (c.getVert 1).val = s(intFin hpos (a₀ + 1), intFin hpos (b₀ - 1)) ∧
      W a₀ = bar (W (b₀ - 1)) := by
    rcases rev_step_from_int hne hcr (hall 0 (by omega)) hp0_ij with ⟨hw0, hp1⟩ | ⟨hw0, hp1⟩
    · exact ⟨i₀.val, j₀.val, by rwa [intFin_coe, intFin_coe], hp0_ij, hp1, hw0⟩
    · exact ⟨j₀.val, i₀.val, by rw [intFin_coe, intFin_coe]; exact hij.symm,
        hp0_ij.trans Sym2.eq_swap, hp1.trans Sym2.eq_swap, by rw [hw0, bar_bar]⟩
  have hstep := rev_cycle_pos_step hne hcr c hc hall a₀ b₀ hp0 hp1 hw0
  have hclose : s(intFin hpos a₀, intFin hpos b₀) =
      s(intFin hpos (a₀ + c.length), intFin hpos (b₀ - c.length)) := by
    have ht := (hstep c.length le_rfl).1
    rw [SimpleGraph.Walk.getVert_zero] at hp0; rw [SimpleGraph.Walk.getVert_length] at ht
    exact hp0.symm.trans ht
  rcases Sym2.eq_iff.mp hclose with ⟨ha_t, _⟩ | ⟨_, hba_t⟩
  · obtain ⟨q, hq⟩ := (intFin_eq_iff_dvd hpos a₀ (a₀ + c.length)).mp ha_t
    have hle : w.length ≤ c.length :=
      Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp ⟨q, by omega⟩)
    refine no_rev_shift_eq W (a₀ + b₀ - 1) (fun m ↦ ?_)
    let r : ℕ := ((m - a₀) % (w.length : ℤ)).toNat
    have hr_nn := Int.emod_nonneg (m - a₀) (ne_of_gt hLp)
    have hr_lt : r < w.length := mod_toNat_lt hpos (m - a₀)
    obtain ⟨ka, hka⟩ : (w.length : ℤ) ∣ (m - (a₀ + r)) := by
      rw [Int.toNat_of_nonneg hr_nn,
        show m - (a₀ + (m - a₀) % (w.length : ℤ)) = (m - a₀) - (m - a₀) % (w.length : ℤ) by omega]
      exact Int.dvd_self_sub_emod
    change bar (periodicBiWord w hne hcr (a₀ + b₀ - 1 - m)) = periodicBiWord w hne hcr m
    rw [show a₀ + b₀ - 1 - m = (b₀ - 1 - r) + (-ka) * w.length by
        rw [Int.neg_mul, Int.mul_comm ka]; omega,
      periodicBiWord_add_mul_len,
      show m = (a₀ + r) + ka * w.length by rw [Int.mul_comm ka]; omega,
      periodicBiWord_add_mul_len]
    exact ((hstep r (by omega)).2.2 (by omega)).symm
  · let d : ℕ := ((b₀ - a₀) % (w.length : ℤ)).toNat
    have hd_nn := Int.emod_nonneg (b₀ - a₀) (ne_of_gt hLp)
    have hd_lt : d < w.length := mod_toNat_lt hpos (b₀ - a₀)
    have hd_pos : 0 < d := by
      by_contra hd0
      have hmod0 : (b₀ - a₀) % (w.length : ℤ) = 0 := by have := Int.toNat_of_nonneg hd_nn; omega
      exact hab ((intFin_eq_iff_dvd hpos a₀ b₀).mpr (Int.dvd_of_emod_eq_zero hmod0))
    have hd_le : d ≤ c.length := by
      obtain ⟨q, hq⟩ := (intFin_eq_iff_dvd hpos b₀ (a₀ + c.length)).mp hba_t
      have hmod_d : (c.length : ℤ) % (w.length : ℤ) = (b₀ - a₀) % (w.length : ℤ) := by
        rw [show (c.length : ℤ) = (b₀ - a₀) + q * w.length by rw [Int.mul_comm]; omega,
          Int.add_mul_emod_self_right]
      have := Int.toNat_of_nonneg hd_nn
      have := Int.mul_ediv_add_emod (c.length : ℤ) (w.length : ℤ)
      have hdiv_nn := Int.ediv_nonneg (Int.natCast_nonneg c.length) (le_of_lt hLp)
      have := Int.mul_nonneg (le_of_lt hLp) hdiv_nn
      omega
    obtain ⟨kd, hkd⟩ : (w.length : ℤ) ∣ ((b₀ - a₀) - d) := by
      rw [Int.toNat_of_nonneg hd_nn]; exact Int.dvd_self_sub_emod
    rcases Nat.even_or_odd' d with ⟨s, hs | hs⟩
    · have hws := (hstep (s - 1) (by omega)).2.2 (by omega)
      have hw_red : W (b₀ - 1 - ↑(s - 1)) = W (a₀ + ↑(s - 1) + 1) := by
        change periodicBiWord w hne hcr _ = _
        rw [show b₀ - 1 - ((s - 1 : ℕ) : ℤ) = (a₀ + ↑(s - 1) + 1) + kd * w.length by
          rw [Int.mul_comm kd]; omega, periodicBiWord_add_mul_len]
      exact W.reduced (a₀ + ↑(s - 1)) (by rw [← hw_red, hws, bar_bar])
    · have hws := (hstep s (by omega)).2.2 (by omega)
      have hw_eq : W (b₀ - 1 - s) = W (a₀ + s) := by
        change periodicBiWord w hne hcr _ = _
        rw [show b₀ - 1 - (s : ℤ) = (a₀ + s) + kd * w.length by rw [Int.mul_comm kd]; omega,
          periodicBiWord_add_mul_len]
      exact bar_ne_self (W (a₀ + s)) (by rw [hw_eq] at hws; exact hws.symm)

/-- For any nonempty cyclically reduced primitive word `w`, `pairStepGraph w` is a forest
(acyclic simple graph). -/
theorem isAcyclic_pairStepGraph {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) :
    (pairStepGraph w).IsAcyclic := by
  intro u c hc
  have hlen := hc.three_le_length
  rcases (adj_iff_fwd_or_rev hne hcr hprim _ _).mp (c.adj_getVert_succ (i := 0) (by omega)) with
      hf0 | hr0
  · refine walk_fwd_contra hne hcr hprim c hc fun i hi ↦ ?_
    induction i with
    | zero => exact hf0
    | succ i ih =>
      exact ((adj_iff_fwd_or_rev hne hcr hprim _ _).mp
        (c.adj_getVert_succ (i := i + 1) hi)).resolve_right
        fun hr1 ↦ not_isFwdAdj_and_isRevAdj hcr (ih (by omega)).symm hr1
  · refine walk_rev_contra hne hcr c hc fun i hi ↦ ?_
    induction i with
    | zero => exact hr0
    | succ i ih =>
      exact ((adj_iff_fwd_or_rev hne hcr hprim _ _).mp
        (c.adj_getVert_succ (i := i + 1) hi)).resolve_left
        fun hf1 ↦ not_isFwdAdj_and_isRevAdj hcr hf1 (ih (by omega)).symm

/-- Number of undirected edges of `pairStepGraph w` equals `Nat.card (SameGenPair w)`. -/
theorem ncard_edgeSet_pairStepGraph {α : Type*} {w : List (α × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) :
    (pairStepGraph w).edgeSet.ncard = Nat.card (SameGenPair w) := by
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective _ (edgeOfSameGenPair_bijective hne hcr hprim))).symm

private noncomputable def embGenPair {w : List (Fin 2 × Bool)} (g : Fin 2)
    (S : Finset (Fin w.length)) (hmem : ∀ x, x ∈ S ↔ (finGet w x).1 = g) :
    DistinctPair S.card ↪ SameGenPair w :=
  let e : Fin S.card ≃ {i : Fin w.length // i ∈ S} := (Finset.equivFin S).symm
  have hinj : Function.Injective (fun x : Fin S.card ↦ (e x).1) :=
    Subtype.val_injective.comp e.injective
  ⟨fun p ↦ ⟨⟨Sym2.map (fun x ↦ (e x).1) p.val, fun hd ↦ p.2 <| by
      rcases p with ⟨z, _⟩; induction z using Sym2.ind with
      | _ a b => simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢; exact hinj hd⟩, by
      rcases p with ⟨z, _⟩; induction z using Sym2.ind with
      | _ a b => dsimp; exact ((hmem _).mp (e a).2).trans ((hmem _).mp (e b).2).symm⟩,
    fun p₁ p₂ h ↦ Subtype.ext (Sym2.map.injective hinj (congrArg (fun x ↦ x.1.val) h))⟩

private lemma card_sameGenPair_fin2 (w : List (Fin 2 × Bool)) :
    Nat.card (SameGenPair w) =
      letterCountA w * (letterCountA w - 1) / 2 +
      letterCountB w * (letterCountB w - 1) / 2 := by
  classical
  let SA : Finset (Fin w.length) := {i : Fin w.length | w[i.val].1 = 0}
  let SB : Finset (Fin w.length) := {i : Fin w.length | w[i.val].1 = 1}
  have hmemA (x : Fin w.length) : x ∈ SA ↔ (finGet w x).1 = 0 := by simp [SA, finGet]
  have hmemB (x : Fin w.length) : x ∈ SB ↔ (finGet w x).1 = 1 := by simp [SB, finGet]
  let embA := embGenPair 0 SA hmemA
  let embB := embGenPair 1 SB hmemB
  have hdisj (p : DistinctPair SA.card) (q : DistinctPair SB.card) : embA p ≠ embB q := by
    intro h
    let eA : Fin SA.card ≃ {i : Fin w.length // i ∈ SA} := (Finset.equivFin SA).symm
    let eB : Fin SB.card ≃ {i : Fin w.length // i ∈ SB} := (Finset.equivFin SB).symm
    rcases p with ⟨zp, _⟩; rcases q with ⟨zq, _⟩
    induction zp using Sym2.ind with | _ a _ => induction zq using Sym2.ind with | _ c d =>
      have hsym : s((eA a).1, _) = s((eB c).1, (eB d).1) := congrArg (fun x ↦ x.1.val) h
      have ha0 := (hmemA _).mp (eA a).2
      rcases Sym2.eq_iff.mp hsym with ⟨hac, _⟩ | ⟨had, _⟩
      · rw [hac] at ha0; exact absurd (ha0.symm.trans ((hmemB _).mp (eB c).2)) (by decide)
      · rw [had] at ha0; exact absurd (ha0.symm.trans ((hmemB _).mp (eB d).2)) (by decide)
  have hbij : Function.Bijective (Sum.elim embA embB) := by
    refine ⟨?_, ?_⟩
    · rintro (p | p) (q | q) h
      · exact congrArg Sum.inl (embA.injective h)
      · exact (hdisj p q h).elim
      · exact (hdisj q p h.symm).elim
      · exact congrArg Sum.inr (embB.injective h)
    · rintro ⟨⟨z, hz⟩, hf⟩
      induction z using Sym2.ind with | _ i j =>
        have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp hz
        dsimp at hf
        have hi01 : w[i.val].1 = 0 ∨ w[i.val].1 = 1 := by
          rcases w[i.val].1 with ⟨_ | ⟨_ | _⟩, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]
        rcases hi01 with hi0 | hi1
        · let eA : Fin SA.card ≃ {k : Fin w.length // k ∈ SA} := (Finset.equivFin SA).symm
          have hiA : i ∈ SA := by simp [SA, hi0]
          have hjA : j ∈ SA := by simp [SA, ← hf, hi0]
          have hij_a : eA.symm ⟨i, hiA⟩ ≠ eA.symm ⟨j, hjA⟩ :=
            fun heq ↦ hij (congrArg Subtype.val (eA.symm.injective heq))
          refine ⟨Sum.inl (mkPair hij_a), Subtype.ext (Subtype.ext ?_)⟩
          rw [Sum.elim_inl]
          change Sym2.map (fun x ↦ (eA x).1) s(eA.symm ⟨i, hiA⟩, eA.symm ⟨j, hjA⟩) = s(i, j)
          rw [Sym2.map_mk]
          exact congrArg₂ (s(·, ·)) (congrArg Subtype.val (eA.apply_symm_apply ⟨i, hiA⟩))
            (congrArg Subtype.val (eA.apply_symm_apply ⟨j, hjA⟩))
        · let eB : Fin SB.card ≃ {k : Fin w.length // k ∈ SB} := (Finset.equivFin SB).symm
          have hiB : i ∈ SB := by simp [SB, hi1]
          have hjB : j ∈ SB := by simp [SB, ← hf, hi1]
          have hij_b : eB.symm ⟨i, hiB⟩ ≠ eB.symm ⟨j, hjB⟩ :=
            fun heq ↦ hij (congrArg Subtype.val (eB.symm.injective heq))
          refine ⟨Sum.inr (mkPair hij_b), Subtype.ext (Subtype.ext ?_)⟩
          rw [Sum.elim_inr]
          change Sym2.map (fun x ↦ (eB x).1) s(eB.symm ⟨i, hiB⟩, eB.symm ⟨j, hjB⟩) = s(i, j)
          rw [Sym2.map_mk]
          exact congrArg₂ (s(·, ·)) (congrArg Subtype.val (eB.apply_symm_apply ⟨i, hiB⟩))
            (congrArg Subtype.val (eB.apply_symm_apply ⟨j, hjB⟩))
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_sum, card_distinctPair,
    card_distinctPair, card_filter_fst_eq_zero, card_filter_fst_eq_one]

private lemma choose_two_succ (n : ℕ) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  simpa [Nat.choose_two_right, Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ n 1

private lemma choose_two_add_choose_two_add_mul (a b : ℕ) :
    a * (a - 1) / 2 + b * (b - 1) / 2 + a * b = (a + b) * (a + b - 1) / 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_sub_cancel, choose_two_succ b, show a + (b + 1) = a + b + 1 by omega,
      Nat.add_sub_cancel, choose_two_succ (a + b), Nat.mul_add, Nat.mul_one]; omega

/-- **Forest Euler characteristic theorem**: for any nonempty cyclically reduced primitive word `w`
in `FreeGroup (Fin 2)`, the `pairEquiv` quotient on `DistinctPair w.length` has cardinality
`letterCountA w * letterCountB w`. -/
theorem card_pairEquiv_quotient {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) :
    Nat.card (Quotient (pairEquivSetoid w)) = letterCountA w * letterCountB w := by
  have heuler := (isAcyclic_pairStepGraph hne hcr hprim).ncard_edgeSet_add_card_connectedComponent
  rw [ncard_edgeSet_pairStepGraph hne hcr hprim, card_sameGenPair_fin2,
    Nat.card_congr (pairStepComponentEquiv hne hcr hprim), card_distinctPair] at heuler
  have hrhs : w.length * (w.length - 1) / 2 =
      (letterCountA w + letterCountB w) * (letterCountA w + letterCountB w - 1) / 2 := by
    rw [letterCountA_add_letterCountB w]
  have := choose_two_add_choose_two_add_mul (letterCountA w) (letterCountB w); omega

end PairStepForest

/-! ### Universal Quadratic Bound and Diop–Gaye Bound -/

section DiopGayeBound

private lemma card_subtype_le_nat_card {β : Type*} [Finite β] (P : β → Prop) :
    Nat.card {x : β // P x} ≤ Nat.card β := by
  classical
  have := Fintype.ofFinite β
  simp only [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le P

/-- Universal $\binom{L}{2}$ upper bound on `wordSelfIntersection` for any half-edge order `ord`
and any word `w` (no primitivity hypothesis needed). -/
theorem wordSelfIntersection_le_length_mul_pred_div_two
    (ord : Fin 2 × Bool ≃ Fin 4) (w : List (Fin 2 × Bool)) :
    wordSelfIntersection ord w ≤ w.length * (w.length - 1) / 2 := by
  classical
  by_cases h : w ≠ [] ∧ IsCyclicallyReduced w
  · rw [wordSelfIntersection_eq ord h.1 h.2, ← card_distinctPair]
    have := Fintype.ofFinite (DistinctPair w.length)
    have := Fintype.ofFinite (Quotient (pairEquivSetoid w))
    refine (card_subtype_le_nat_card _).trans ?_
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective (Quotient.mk (pairEquivSetoid w)) Quotient.mk_surjective
  · have h0 : wordSelfIntersection ord w = 0 := by
      change (if hw : w ≠ [] ∧ IsCyclicallyReduced w then
        Nat.card {c : Quotient (pairEquivSetoid w) // isLinkingClass ord w hw.1 hw.2 c} else 0) = 0
      simp [h]
    rw [h0]; exact Nat.zero_le _

/-- Universal $\binom{L}{2}$ upper bound on `curveSelfIntersection` in terms of
`combinatorialLength` for any unoriented curve class `γ`. -/
theorem curveSelfIntersection_le_combinatorialLength_mul_pred_div_two
    (ord : Fin 2 × Bool ≃ Fin 4) (γ : UnorientedCurve (FreeGroup (Fin 2))) :
    curveSelfIntersection ord γ ≤ combinatorialLength γ * (combinatorialLength γ - 1) / 2 := by
  induction γ using Quotient.inductionOn with
  | _ x =>
    change wordSelfIntersection ord (reduceCyclically x.toWord) ≤
      x.cyclicNorm * (x.cyclicNorm - 1) / 2
    rw [cyclicNorm_eq_length_reduceCyclically]
    exact wordSelfIntersection_le_length_mul_pred_div_two ord (reduceCyclically x.toWord)

/-- For any nonempty cyclically reduced primitive word `w`, `wordSelfIntersection ord w` is at most
`letterCountA w * letterCountB w` for every cyclic half-edge order `ord`. -/
theorem wordSelfIntersection_le_mul_counts (ord : Fin 2 × Bool ≃ Fin 4)
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (hprim : ¬ Group.IsProperPower (mk w)) :
    wordSelfIntersection ord w ≤ letterCountA w * letterCountB w := by
  rw [wordSelfIntersection_eq ord hne hcr, ← card_pairEquiv_quotient hne hcr hprim]
  exact card_subtype_le_nat_card _

private lemma add_add_sq_eq (a d : ℕ) : (a + (a + d)) ^ 2 = 4 * (a * (a + d)) + d ^ 2 := by
  calc
    (a + (a + d)) ^ 2 = (2 * a + d) * (2 * a + d) := by rw [pow_two, two_mul, Nat.add_assoc]
    _ = 2 * a * (2 * a) + 2 * a * d + (d * (2 * a) + d * d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    _ = 4 * (a * a) + 4 * (a * d) + d ^ 2 := by
      rw [pow_two, Nat.mul_comm d (2 * a), show 2 * a * (2 * a) = 4 * (a * a) by
        rw [Nat.mul_assoc 2 a, ← Nat.mul_assoc a 2 a, Nat.mul_comm a 2,
          Nat.mul_assoc 2 a a, ← Nat.mul_assoc 2 2], Nat.mul_assoc 2 a d]; omega
    _ = 4 * (a * (a + d)) + d ^ 2 := by rw [Nat.mul_add, Nat.mul_add]

private lemma four_mul_le_sq_and_odd (a b : ℕ) :
    4 * (a * b) ≤ (a + b) ^ 2 ∧ (Odd (a + b) → 4 * (a * b) ≤ (a + b) ^ 2 - 1) := by
  have aux {x y : ℕ} (hxy : x ≤ y) :
      4 * (x * y) ≤ (x + y) ^ 2 ∧ (Odd (x + y) → 4 * (x * y) ≤ (x + y) ^ 2 - 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have hexp := add_add_sq_eq x d
    refine ⟨by omega, fun ⟨k, hk⟩ ↦ ?_⟩
    have hd_pos : 0 < d := by rcases d with _ | _ <;> omega
    have : 1 ≤ d ^ 2 := by rw [pow_two]; exact Nat.mul_pos hd_pos hd_pos
    omega
  by_cases hab : a ≤ b
  · exact aux hab
  · rw [Nat.add_comm a b, Nat.mul_comm a b]; exact aux (Nat.le_of_not_le hab)

/-- Diop–Gaye word bound: for a nonempty cyclically reduced primitive word `w`,
`4 * wordSelfIntersection ord w ≤ w.length ^ 2` (and `≤ w.length ^ 2 - 1` when `Odd w.length`),
hence `wordSelfIntersection ord w ≤ w.length ^ 2 / 4` (and `≤ (w.length ^ 2 - 1) / 4` when odd). -/
theorem wordSelfIntersection_le_sq_div_four (ord : Fin 2 × Bool ≃ Fin 4)
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (hprim : ¬ Group.IsProperPower (mk w)) :
    wordSelfIntersection ord w ≤ w.length ^ 2 / 4 ∧
      4 * wordSelfIntersection ord w ≤ w.length ^ 2 ∧
      (Odd w.length →
        wordSelfIntersection ord w ≤ (w.length ^ 2 - 1) / 4 ∧
          4 * wordSelfIntersection ord w ≤ w.length ^ 2 - 1) := by
  have hmul := wordSelfIntersection_le_mul_counts ord hne hcr hprim
  obtain ⟨h4, h4o⟩ := four_mul_le_sq_and_odd (letterCountA w) (letterCountB w)
  rw [letterCountA_add_letterCountB w] at h4 h4o
  exact ⟨by omega, by omega, fun hodd ↦ by specialize h4o hodd; exact ⟨by omega, by omega⟩⟩

private lemma curve_rep_primitive {γ : UnorientedCurve (FreeGroup (Fin 2))}
    (hprim : IsPrimitiveCurve γ) :
    ∃ w : List (Fin 2 × Bool), w ≠ [] ∧ IsCyclicallyReduced w ∧
      ¬ Group.IsProperPower (mk w) ∧ mkCurve (mk w) = γ ∧
      combinatorialLength γ = w.length := by
  induction γ using Quotient.inductionOn with
  | _ x =>
    let w := reduceCyclically x.toWord
    have hcr : IsCyclicallyReduced w := reduceCyclically.isCyclicallyReduced isReduced_toWord
    have hconj : IsConj (mk w) x := by
      have hc := (isConj_mk_reduceCyclically x.toWord).symm; rwa [mk_toWord] at hc
    have hprim_w : ¬ Group.IsProperPower (mk w) := by
      obtain ⟨g, hg⟩ := isConj_iff.mp hconj.symm
      rw [← hg, Group.isProperPower_conj_iff]; exact hprim
    have hne : w ≠ [] :=
      fun h0 ↦ Group.ne_one_of_not_isProperPower hprim_w (by rw [h0, ← one_eq_mk])
    exact ⟨w, hne, hcr, hprim_w, (mkCurve_eq_iff _ _).mpr (Or.inl hconj),
      cyclicNorm_eq_length_reduceCyclically x⟩

/-- **Diop–Gaye self-intersection bound**: for any primitive unoriented curve class `γ` in
`FreeGroup (Fin 2)` and any cyclic half-edge order `ord`,
`curveSelfIntersection ord γ ≤ combinatorialLength γ ^ 2 / 4` and
`4 * curveSelfIntersection ord γ ≤ combinatorialLength γ ^ 2`. -/
theorem curveSelfIntersection_le_diop_gaye (ord : Fin 2 × Bool ≃ Fin 4)
    {γ : UnorientedCurve (FreeGroup (Fin 2))} (hprim : IsPrimitiveCurve γ) :
    curveSelfIntersection ord γ ≤ combinatorialLength γ ^ 2 / 4 ∧
      4 * curveSelfIntersection ord γ ≤ combinatorialLength γ ^ 2 := by
  obtain ⟨w, hne, hcr, hpw, rfl, hlen⟩ := curve_rep_primitive hprim
  rw [curveSelfIntersection_mk_of_isCyclicallyReduced ord hcr, hlen]
  exact ⟨(wordSelfIntersection_le_sq_div_four ord hne hcr hpw).1,
    (wordSelfIntersection_le_sq_div_four ord hne hcr hpw).2.1⟩

/-- Even-length Diop–Gaye bound for primitive curves: if `combinatorialLength γ = 2 * k`, then
`curveSelfIntersection ord γ ≤ k ^ 2` and `curveSelfIntersection ord γ ≤ L(γ)^2 / 4`. -/
theorem curveSelfIntersection_le_diop_gaye_even (ord : Fin 2 × Bool ≃ Fin 4)
    {γ : UnorientedCurve (FreeGroup (Fin 2))} (hprim : IsPrimitiveCurve γ)
    (heven : Even (combinatorialLength γ)) :
    curveSelfIntersection ord γ ≤ combinatorialLength γ ^ 2 / 4 ∧
      curveSelfIntersection ord γ ≤ (combinatorialLength γ / 2) ^ 2 := by
  obtain ⟨k, hk⟩ := heven
  have h4 := (curveSelfIntersection_le_diop_gaye ord hprim).2
  refine ⟨(curveSelfIntersection_le_diop_gaye ord hprim).1, ?_⟩
  rw [show combinatorialLength γ / 2 = k by omega]
  have hsq : combinatorialLength γ ^ 2 = 4 * k ^ 2 := by
    rw [hk, pow_two, pow_two, Nat.add_mul, Nat.mul_add]; omega
  omega

/-- Odd-length Diop–Gaye bound for primitive curves: `i(γ, γ) ≤ (L(γ)^2 - 1) / 4` and
`4 * i(γ, γ) ≤ L(γ)^2 - 1`. -/
theorem curveSelfIntersection_le_diop_gaye_odd (ord : Fin 2 × Bool ≃ Fin 4)
    {γ : UnorientedCurve (FreeGroup (Fin 2))} (hprim : IsPrimitiveCurve γ)
    (hodd : Odd (combinatorialLength γ)) :
    curveSelfIntersection ord γ ≤ (combinatorialLength γ ^ 2 - 1) / 4 ∧
      4 * curveSelfIntersection ord γ ≤ combinatorialLength γ ^ 2 - 1 := by
  obtain ⟨w, hne, hcr, hpw, rfl, hlen⟩ := curve_rep_primitive hprim
  rw [curveSelfIntersection_mk_of_isCyclicallyReduced ord hcr, hlen]
  rw [hlen] at hodd
  exact (wordSelfIntersection_le_sq_div_four ord hne hcr hpw).2.2 hodd

end DiopGayeBound

end SymbolicCoding
