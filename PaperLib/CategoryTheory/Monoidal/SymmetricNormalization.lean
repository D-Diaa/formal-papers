/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.SymmetricInsertion

import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup

/-!
# Permutation Realization and Mac Lane's Symmetric Coherence Theorem

This module constructs the canonical symmetric isomorphism `ofPerm p : ofList L₁ ≅ ofList L₂`
and `isoOfPerm p : X ≅ Y` realizing any label-preserving bijection `p : PermHom L₁ L₂`, proves
functoriality and compatibility with whiskering and block swaps, and deduces Mac Lane's Symmetric
Coherence Theorem: parallel morphisms in `FreeSymmetricMonoidalCategory C` are equal if and only
if they induce the same underlying permutation `toPerm`.

## Main declarations

* `CategoryTheory.FreeSymmetricMonoidalCategory.ofPerm`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.ofPerm_id`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.ofPerm_eqToHom`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.ofPerm_comp`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.ofPerm_whiskerLeft`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.ofPerm_swap`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.ofPerm_whiskerRight`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.isoOfPerm`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.isoOfPerm_def`: canonical symmetric isomorphisms
  induced by label-preserving permutations.
* `CategoryTheory.FreeSymmetricMonoidalCategory.toPerm_faithful`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.toPerm_eq_iff`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.subsingleton_hom_of_nodup`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.isoOfPerm_hom_eq_of_nodup`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.project_map_eq_of_toPerm_eq`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.project_map_eq_of_nodup`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.braiding_of_true_ne_id`: Mac Lane's symmetric
  coherence theorem, `Nodup` thinness, universal projection coherence, and a non-thinness
  sharpness witness on `Bool`.

## References

* Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998,
  Chapter XI, §1, Theorem 1.
* André Joyal and Ross Street, *Braided tensor categories*, Advances in Mathematics 102 (1993),
  20–78.
* Ilya Beylin and Peter Dybjer, *Extracting a proof of coherence for monoidal categories from a
  proof of normalization for monoids*, Types for Proofs and Programs (TYPES 1995), Lecture Notes
  in Computer Science 1158, Springer, 1996, 47–61.
-/

public section

universe u u' v'

namespace CategoryTheory

open MonoidalCategory BraidedCategory

namespace FreeSymmetricMonoidalCategory

local notation "FS" => FreeSymmetricMonoidalCategory

section PermutationRealization

variable {C : Type u}

private lemma zero_lt_length_cons (a : C) (L : List C) : 0 < (a :: L).length := by simp

private def succAboveNat (k i : ℕ) : ℕ := if i < k then i else i + 1

private lemma succAboveNat_inj (k : ℕ) {i₁ i₂ : ℕ}
    (h : succAboveNat k i₁ = succAboveNat k i₂) : i₁ = i₂ := by
  dsimp only [succAboveNat] at h; split_ifs at h <;> omega

private lemma succAboveNat_fin_val {n : ℕ} (a : Fin (n + 1)) (i : Fin n) :
    (a.succAbove i : ℕ) = succAboveNat a.1 i.1 := by
  by_cases hi : i.1 < a.1
  · rw [Fin.succAbove_of_castSucc_lt _ _ hi]; simp [succAboveNat, hi]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.not_lt.mp hi)]; simp [succAboveNat, hi]

private def equivRemove {m n : ℕ} (a : Fin (m + 1)) (b : Fin (n + 1))
    (e : Fin (m + 1) ≃ Fin (n + 1)) (hab : e a = b) : Fin m ≃ Fin n :=
  (finSuccAboveEquiv a).trans
    (({ toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective (h.trans hab.symm))⟩
        invFun := fun y ↦ ⟨e.symm y.1, fun h ↦
          y.2 ((e.apply_symm_apply y.1).symm.trans ((congrArg e h).trans hab))⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) } :
      { x : Fin (m + 1) // x ≠ a } ≃ { y : Fin (n + 1) // y ≠ b }).trans
    (finSuccAboveEquiv b).symm)

private lemma equivRemove_succAbove {m n : ℕ} (a : Fin (m + 1)) (b : Fin (n + 1))
    (e : Fin (m + 1) ≃ Fin (n + 1)) (hab : e a = b) (i : Fin m) :
    b.succAbove (equivRemove a b e hab i) = e (a.succAbove i) :=
  congrArg Subtype.val (Equiv.apply_symm_apply (finSuccAboveEquiv b)
    ⟨e (a.succAbove i), fun h ↦ (a.succAbove_ne i) (e.injective (h.trans hab.symm))⟩)

private lemma fin_length_eq : ∀ {m n : ℕ}, (Fin m ≃ Fin n) → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, e => (e.symm 0).elim0
  | _ + 1, 0, e => (e 0).elim0
  | _ + 1, _ + 1, e => congrArg Nat.succ (fin_length_eq (equivRemove 0 (e 0) e rfl))

private lemma getElem_succAbove_eraseIdx {L : List C} {k : ℕ} (hk : k < L.length)
    (i : ℕ) (hi : i < (L.eraseIdx k).length) :
    (L.eraseIdx k)[i]'hi = L[succAboveNat k i]'(by
      rw [List.length_eraseIdx_of_lt hk] at hi
      dsimp only [succAboveNat]; split_ifs <;> omega) := by
  dsimp only [succAboveNat]
  split_ifs with hlt
  · exact List.getElem_eraseIdx_of_lt hi hlt
  · exact List.getElem_eraseIdx_of_ge hi (Nat.not_lt.mp hlt)

private def eraseAtPerm {L₁ L₂ : List C} (k : ℕ) (hk : k < L₁.length) (p : PermHom L₁ L₂) :
    PermHom (L₁.eraseIdx k) (L₂.eraseIdx (p.equiv ⟨k, hk⟩).1) :=
  let j := (p.equiv ⟨k, hk⟩).1
  have hj : j < L₂.length := (p.equiv ⟨k, hk⟩).2
  let m := (L₁.eraseIdx k).length
  let n := (L₂.eraseIdx j).length
  have hm : L₁.length = m + 1 := by simp [m, List.length_eraseIdx_of_lt hk]; omega
  have hn : L₂.length = n + 1 := by simp [n, List.length_eraseIdx_of_lt hj]; omega
  let e : Fin (m + 1) ≃ Fin (n + 1) := (finCongr hm.symm).trans (p.equiv.trans (finCongr hn))
  let a : Fin (m + 1) := ⟨k, by omega⟩
  let b : Fin (n + 1) := ⟨j, by omega⟩
  have hab : e a = b := Fin.ext rfl
  let eqv := equivRemove a b e hab
  { equiv := eqv
    map_get := fun i ↦ by
      have hi_m : i.1 < L₁.length - 1 := by simpa [List.length_eraseIdx_of_lt hk] using i.2
      have hsucc : succAboveNat j (eqv i).1 = (p.equiv ⟨succAboveNat k i.1, by
          dsimp only [succAboveNat]; split_ifs <;> omega⟩ : ℕ) := by
        have h1 := congrArg Fin.val (equivRemove_succAbove a b e hab i)
        have ha : a.succAbove i = ⟨succAboveNat k i.1, by
            dsimp only [succAboveNat, a]; split_ifs <;> omega⟩ :=
          Fin.ext (succAboveNat_fin_val a i)
        rw [succAboveNat_fin_val, ha] at h1
        exact h1
      have hg1 := getElem_succAbove_eraseIdx hk i.1 i.2
      have hg2 := getElem_succAbove_eraseIdx hj (eqv i).1 (eqv i).2
      simp only [Fin.getElem_fin] at *
      rw [hg1, hg2]
      have hi_n : (eqv i).1 < L₂.length - 1 := by
        simpa [n, List.length_eraseIdx_of_lt hj] using (eqv i).2
      have hidx : (⟨succAboveNat j (eqv i).1, by
            dsimp only [succAboveNat]; split_ifs <;> omega⟩ : Fin L₂.length) =
          p.equiv ⟨succAboveNat k i.1, by
            dsimp only [succAboveNat]; split_ifs <;> omega⟩ := Fin.ext hsucc
      exact (congrArg (fun idx ↦ L₂[idx]) hidx).trans (p.map_get _) }

private lemma eraseAtPerm_succAbove {L₁ L₂ : List C} (k : ℕ) (hk : k < L₁.length)
    (p : PermHom L₁ L₂) (i : Fin (L₁.eraseIdx k).length) :
    succAboveNat (p.equiv ⟨k, hk⟩).1 ((eraseAtPerm k hk p).equiv i : ℕ) =
      (p.equiv ⟨succAboveNat k i.1, by
        have hi : i.1 < L₁.length - 1 := by simpa [List.length_eraseIdx_of_lt hk] using i.2
        dsimp only [succAboveNat]; split_ifs <;> omega⟩ : ℕ) := by
  let j := (p.equiv ⟨k, hk⟩).1
  have hj : j < L₂.length := (p.equiv ⟨k, hk⟩).2
  let m := (L₁.eraseIdx k).length
  let n := (L₂.eraseIdx j).length
  have hm : L₁.length = m + 1 := by simp [m, List.length_eraseIdx_of_lt hk]; omega
  have hn : L₂.length = n + 1 := by simp [n, List.length_eraseIdx_of_lt hj]; omega
  let e : Fin (m + 1) ≃ Fin (n + 1) := (finCongr hm.symm).trans (p.equiv.trans (finCongr hn))
  let a : Fin (m + 1) := ⟨k, by omega⟩
  let b : Fin (n + 1) := ⟨j, by omega⟩
  have hab : e a = b := Fin.ext rfl
  have h := congrArg Fin.val (equivRemove_succAbove a b e hab i)
  have ha : a.succAbove i = ⟨succAboveNat k i.1, by
      have hi : i.1 < L₁.length - 1 := by simpa [List.length_eraseIdx_of_lt hk] using i.2
      dsimp only [succAboveNat, a]; split_ifs <;> omega⟩ :=
    Fin.ext (succAboveNat_fin_val a i)
  rw [succAboveNat_fin_val, ha] at h
  exact h

private lemma eqToHom_comp_equiv_val {L₁ L₁' L₂ : List C} (h : L₁ = L₁')
    (q : PermHom L₁' L₂) (i : Fin L₁.length) :
    (((PermHom.eqToHom h).comp q).equiv i : ℕ) =
      (q.equiv ⟨i.1, h ▸ i.2⟩ : ℕ) := by
  rw [PermHom.comp_equiv_apply]
  exact congrArg (fun j ↦ (q.equiv j : ℕ)) (Fin.ext (PermHom.eqToHom_equiv_val h i))

private def eraseHeadPerm {c : C} {L₁' L₂ : List C} (p : PermHom (c :: L₁') L₂) :
    PermHom L₁' (L₂.eraseIdx (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1) :=
  let j := (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1
  have hj : j < L₂.length := (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).2
  let m := L₁'.length
  let n := (L₂.eraseIdx j).length
  have hm : (c :: L₁').length = m + 1 := rfl
  have hn : L₂.length = n + 1 := by simp [n, List.length_eraseIdx_of_lt hj]; omega
  let e : Fin (m + 1) ≃ Fin (n + 1) := (finCongr hm.symm).trans (p.equiv.trans (finCongr hn))
  let a : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  let b : Fin (n + 1) := ⟨j, by omega⟩
  have hab : e a = b := Fin.ext rfl
  let eqv := equivRemove a b e hab
  { equiv := eqv
    map_get := fun i ↦ by
      have hsucc : succAboveNat j (eqv i).1 = (p.equiv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : ℕ) := by
        have h1 := congrArg Fin.val (equivRemove_succAbove a b e hab i)
        have ha : a.succAbove i = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ :=
          Fin.ext (by rw [succAboveNat_fin_val]; simp [succAboveNat, a])
        rw [succAboveNat_fin_val, ha] at h1
        exact h1
      have hg2 := getElem_succAbove_eraseIdx hj (eqv i).1 (eqv i).2
      simp only [Fin.getElem_fin] at *
      rw [hg2]
      have hi_n : (eqv i).1 < L₂.length - 1 := by
        simpa [n, List.length_eraseIdx_of_lt hj] using (eqv i).2
      have hidx : (⟨succAboveNat j (eqv i).1, by
            dsimp only [succAboveNat]; split_ifs <;> omega⟩ : Fin L₂.length) =
          p.equiv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := Fin.ext hsucc
      exact (congrArg (fun idx ↦ L₂[idx]) hidx).trans (p.map_get _) }

private lemma eraseHeadPerm_val {c : C} {L₁' L₂ : List C} (p : PermHom (c :: L₁') L₂)
    (i : Fin L₁'.length) :
    succAboveNat (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1 ((eraseHeadPerm p).equiv i : ℕ) =
      (p.equiv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : ℕ) := by
  let j := (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1
  have hj : j < L₂.length := (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).2
  let m := L₁'.length
  let n := (L₂.eraseIdx j).length
  have hm : (c :: L₁').length = m + 1 := rfl
  have hn : L₂.length = n + 1 := by simp [n, List.length_eraseIdx_of_lt hj]; omega
  let e : Fin (m + 1) ≃ Fin (n + 1) := (finCongr hm.symm).trans (p.equiv.trans (finCongr hn))
  let a : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  let b : Fin (n + 1) := ⟨j, by omega⟩
  have hab : e a = b := Fin.ext rfl
  have h := congrArg Fin.val (equivRemove_succAbove a b e hab i)
  have ha : a.succAbove i = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ :=
    Fin.ext (by rw [succAboveNat_fin_val]; simp [succAboveNat, a])
  rw [succAboveNat_fin_val, ha] at h
  exact h

private lemma getElem_insertAt_self (c : C) :
    ∀ (k : ℕ) (L : List C) (hk : k ≤ L.length),
      (insertAt c k L)[k]'(by rw [length_insertAt hk]; omega) = c
  | 0, _, _ => rfl
  | _ + 1, [], hk => False.elim (Nat.not_succ_le_zero _ hk)
  | k + 1, _ :: L, hk => getElem_insertAt_self c k L (Nat.le_of_succ_le_succ hk)

private lemma insertAt_eraseIdx_getElem {L : List C} {c : C} {j : ℕ}
    (hj : j < L.length) (hget : L[j] = c) :
    insertAt c j (L.eraseIdx j) = L := by
  rw [insertAt_def, ← hget]; exact List.insertIdx_eraseIdx_getElem hj

private lemma permHead_le_eraseIdx {c : C} {L₁' L₂ : List C} (p : PermHom (c :: L₁') L₂) :
    (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1 ≤
      (L₂.eraseIdx (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1).length := by
  have hk : (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1 < L₂.length :=
    (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).2
  rw [List.length_eraseIdx_of_lt hk]; exact Nat.le_pred_of_lt hk

private lemma permHead_insertAt_eraseIdx {c : C} {L₁' L₂ : List C} (p : PermHom (c :: L₁') L₂) :
    insertAt c (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1
      (L₂.eraseIdx (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1) = L₂ :=
  insertAt_eraseIdx_getElem (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).2
    (p.map_get ⟨0, zero_lt_length_cons c L₁'⟩)

/-- Realize a label-preserving permutation `p : PermHom L₁ L₂` as a canonical isomorphism
`ofList L₁ ≅ ofList L₂` in `FreeSymmetricMonoidalCategory C`. -/
def ofPerm : ∀ {L₁ L₂ : List C}, PermHom L₁ L₂ → (ofList L₁ ≅ ofList L₂)
  | [], _, p =>
    eqToIso (congrArg ofList (List.eq_nil_of_length_eq_zero (fin_length_eq p.equiv).symm).symm)
  | c :: L₁', L₂, p =>
    let k := (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1
    whiskerLeftIso (of c) (ofPerm (eraseHeadPerm p)) ≪≫
      insertIso c (L₂.eraseIdx k) k (permHead_le_eraseIdx p) ≪≫
      eqToIso (congrArg ofList (permHead_insertAt_eraseIdx p))

private lemma ofPerm_eq_of_eq {L₁ L₂ : List C} {p q : PermHom L₁ L₂} (h : p = q) :
    (ofPerm p).hom = (ofPerm q).hom :=
  congrArg (fun x ↦ (ofPerm x).hom) h

private lemma ofPerm_nil {L₂ : List C} (p : PermHom ([] : List C) L₂) :
    ofPerm p = eqToIso
      (congrArg ofList (List.eq_nil_of_length_eq_zero (fin_length_eq p.equiv).symm).symm) := by
  conv_lhs => unfold ofPerm

private lemma ofPerm_cons (c : C) (L₁' L₂ : List C) (p : PermHom (c :: L₁') L₂) :
    let k := (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1
    ofPerm p =
      whiskerLeftIso (of c) (ofPerm (eraseHeadPerm p)) ≪≫
        insertIso c (L₂.eraseIdx k) k (permHead_le_eraseIdx p) ≪≫
        eqToIso (congrArg ofList (permHead_insertAt_eraseIdx p)) := by
  intro k
  conv_lhs => unfold ofPerm
  rfl

private lemma ofPerm_eqToHom_comp {L₁ L₂ L₃ : List C} (h : L₁ = L₂) (q : PermHom L₂ L₃) :
    eqToHom (congrArg ofList h) ≫ (ofPerm q).hom =
      (ofPerm ((PermHom.eqToHom h).comp q)).hom := by
  subst h; simp

private lemma ofPerm_comp_eqToHom {L₁ L₂ L₃ : List C} (p : PermHom L₁ L₂) (h : L₂ = L₃) :
    (ofPerm p).hom ≫ eqToHom (congrArg ofList h) =
      (ofPerm (p.comp (PermHom.eqToHom h))).hom := by
  subst h; simp

private lemma ofPerm_cons_hom (c : C) (L₁' L₂ : List C) (p : PermHom (c :: L₁') L₂) :
    let k := (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1
    (ofPerm p).hom =
      eqToHom (ofList_cons c L₁') ≫
        (of c ◁ (ofPerm (eraseHeadPerm p)).hom) ≫
        (insertIso c (L₂.eraseIdx k) k (permHead_le_eraseIdx p)).hom ≫
        eqToHom (congrArg ofList (permHead_insertAt_eraseIdx p)) := by
  intro k
  have h := iso_heq_hom (ofList_cons c L₁') rfl (heq_of_eq (ofPerm_cons c L₁' L₂ p))
  simp only [Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom, eqToHom_refl, Category.comp_id] at h
  exact h

private lemma ofPerm_cast_lists {L₁ L₁' L₂ L₂' : List C} (h₁ : L₁ = L₁') (h₂ : L₂ = L₂')
    (p : PermHom L₁ L₂) (q : PermHom L₁' L₂')
    (hpq : ∀ i : Fin L₁.length, (p.equiv i : ℕ) =
      (q.equiv (Fin.cast (congrArg List.length h₁) i) : ℕ)) :
    (ofPerm p).hom =
      eqToHom (congrArg ofList h₁) ≫ (ofPerm q).hom ≫ eqToHom (congrArg ofList h₂.symm) := by
  subst h₁ h₂
  have h : p = q := PermHom.ext_val hpq
  subst h; simp

private lemma succAboveNat_zero_succ (k x : ℕ) :
    succAboveNat (k + 1) (succAboveNat 0 x) = succAboveNat 0 (succAboveNat k x) := by
  dsimp only [succAboveNat]; split_ifs <;> omega

private lemma succAboveNat_comm_lt {i j : ℕ} (hij : j < i) (x : ℕ) :
    succAboveNat j (succAboveNat (i - 1) x) = succAboveNat i (succAboveNat j x) := by
  dsimp only [succAboveNat]; split_ifs <;> omega

private lemma eraseIdx_comm_lt {L : List C} {i j : ℕ} (hj : j < i) (hi : i < L.length) :
    (L.eraseIdx j).eraseIdx (i - 1) = (L.eraseIdx i).eraseIdx j := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases j with
    | zero => cases i with | zero => omega | succ _ => rfl
    | succ j' =>
      cases i with
      | zero => omega
      | succ i' =>
        simp only [List.eraseIdx_cons_succ]
        rw [show i' + 1 - 1 = (i' - 1) + 1 by omega, List.eraseIdx_cons_succ]
        exact congrArg (x :: ·) (ih (by omega) (Nat.lt_of_succ_lt_succ hi))

private lemma length_eraseIdx_eraseIdx_lt {L : List C} {i j : ℕ} (hji : j < i)
    (hi : i < L.length) : ((L.eraseIdx i).eraseIdx j).length = L.length - 2 := by
  have hj' : j < (L.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
  rw [List.length_eraseIdx_of_lt hj', List.length_eraseIdx_of_lt hi]; omega

private lemma length_eraseIdx_eraseIdx_lt' {L : List C} {i j : ℕ} (hji : j < i)
    (hi : i < L.length) : ((L.eraseIdx j).eraseIdx (i - 1)).length = L.length - 2 := by
  have hi' : i - 1 < (L.eraseIdx j).length := by
    rw [List.length_eraseIdx_of_lt (lt_trans hji hi)]; omega
  rw [List.length_eraseIdx_of_lt hi', List.length_eraseIdx_of_lt (lt_trans hji hi)]; omega

private lemma swapMiddle_of_ofList_hom (c a : C) (L : List C) :
    (swapMiddle (of c) (of a) (ofList L)).hom =
      (α_ (of c) (of a) (ofList L)).inv ≫
        ((β_ (of c) (of a)).hom ▷ ofList L) ≫
        (α_ (of a) (of c) (ofList L)).hom := by
  have h1 : (insertIso c (a :: L) 1 (by simp)).hom =
      (of c ◁ eqToHom (ofList_cons a L)) ≫
        ((α_ (of c) (of a) (ofList L)).inv ≫
          ((β_ (of c) (of a)).hom ▷ ofList L) ≫
          (α_ (of a) (of c) (ofList L)).hom) ≫
        (of a ◁ (insertIso c L 0 (Nat.zero_le _)).hom) ≫
        eqToHom ((ofList_cons a (insertAt c 0 L)).symm.trans
          (congrArg ofList (insertAt_succ_cons c a 0 L).symm)) := by
    have hy : ofList (insertAt c 1 (a :: L)) = of a ⊗ ofList (insertAt c 0 L) :=
      (congrArg ofList (insertAt_succ_cons c a 0 L)).trans (ofList_cons a (insertAt c 0 L))
    have h := iso_heq_hom (congrArg (of c ⊗ ·) (ofList_cons a L)) hy
      (heq_of_eq (insertIso_succ_cons c a L 0 (by simp)))
    rw [eqToHom_tensor_right] at h
    simpa only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc] using h
  have h2 := (insertIso_succ_cons_hom c a L 0 (by simp)).symm.trans h1
  rw [insertIso_eq_of_zero c (Nat.zero_le L.length) rfl] at h2
  simp only [← eqToHom_tensor_right (of a), Category.assoc, eqToHom_trans] at h2
  have h3 := congrArg (fun k ↦ (of c ◁ eqToHom (ofList_cons a L).symm) ≫ k ≫
    eqToHom ((congrArg (of a ⊗ ·) ((ofList_cons c L).symm.trans
      (congrArg ofList (insertAt_zero c L).symm))).trans
      ((ofList_cons a (insertAt c 0 L)).symm.trans
        (congrArg ofList (insertAt_succ_cons c a 0 L).symm))).symm) h2
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, eqToHom_trans, eqToHom_refl,
    whiskerLeft_id, Category.id_comp, Category.comp_id] at h3
  exact h3

private lemma swapMiddle_of_ofList_symm (c a : C) (L : List C) :
    (swapMiddle (of c) (of a) (ofList L)).hom ≫
      (swapMiddle (of a) (of c) (ofList L)).hom =
      𝟙 (of c ⊗ (of a ⊗ ofList L)) := by
  rw [swapMiddle_of_ofList_hom, swapMiddle_of_ofList_hom]
  simp [Category.assoc, ← comp_whiskerRight_assoc]

private lemma swapMiddle_of_ofList_natural (c a : C) {L₁ L₂ : List C} (f : ofList L₁ ⟶ ofList L₂) :
    (of c ◁ (of a ◁ f)) ≫ (swapMiddle (of c) (of a) (ofList L₂)).hom =
      (swapMiddle (of c) (of a) (ofList L₁)).hom ≫ (of a ◁ (of c ◁ f)) := by
  rw [swapMiddle_of_ofList_hom, swapMiddle_of_ofList_hom]
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc]
  slice_lhs 2 3 => rw [whisker_exchange]
  simp only [Category.assoc, associator_naturality_right]

private lemma insertIso_congr_idx_list (c : C) {L₁ L₂ : List C} {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (hL : L₁ = L₂) (h₁ : k₁ ≤ L₁.length) (h₂ : k₂ ≤ L₂.length) :
    (of c ◁ eqToHom (congrArg ofList hL)) ≫ (insertIso c L₂ k₂ h₂).hom =
      (insertIso c L₁ k₁ h₁).hom ≫
        eqToHom (congrArg ofList (congrArg₂ (insertAt c) hk hL)) := by
  subst hk; subst hL; simp

private lemma insertIso_comm_lt {L₃ : List C} (c a : C) {m j : ℕ}
    (hjm : j ≤ m) (hm : m + 1 < L₃.length)
    (hi' : m + 1 ≤ (L₃.eraseIdx (m + 1)).length)
    (hj' : j ≤ (L₃.eraseIdx j).length)
    (hins_a : insertAt a (m + 1) (L₃.eraseIdx (m + 1)) = L₃)
    (hins_c : insertAt c j (L₃.eraseIdx j) = L₃)
    (hins_c₁ : insertAt c j ((L₃.eraseIdx (m + 1)).eraseIdx j) = L₃.eraseIdx (m + 1))
    (hins_a₁ : insertAt a m ((L₃.eraseIdx j).eraseIdx m) = L₃.eraseIdx j) :
    let L₀ := (L₃.eraseIdx (m + 1)).eraseIdx j
    let L₀' := (L₃.eraseIdx j).eraseIdx m
    have hL₀ : L₀ = L₀' := (eraseIdx_comm_lt (Nat.lt_succ_of_le hjm) hm).symm
    have hjL : j ≤ L₀.length := by
      rw [length_eraseIdx_eraseIdx_lt (Nat.lt_succ_of_le hjm) hm]; omega
    have hiL' : m ≤ L₀'.length := by
      simpa only [Nat.add_sub_cancel] using
        show m ≤ ((L₃.eraseIdx j).eraseIdx ((m + 1) - 1)).length by
          rw [length_eraseIdx_eraseIdx_lt' (Nat.lt_succ_of_le hjm) hm]; omega
    (swapMiddle (of c) (of a) (ofList L₀)).hom ≫
      (of a ◁ (insertIso c L₀ j hjL).hom) ≫
      (of a ◁ eqToHom (congrArg ofList hins_c₁)) ≫
      (insertIso a (L₃.eraseIdx (m + 1)) (m + 1) hi').hom ≫ eqToHom (congrArg ofList hins_a) =
    (of c ◁ (of a ◁ eqToHom (congrArg ofList hL₀))) ≫
      (of c ◁ (insertIso a L₀' m hiL').hom) ≫
      (of c ◁ eqToHom (congrArg ofList hins_a₁)) ≫
      (insertIso c (L₃.eraseIdx j) j hj').hom ≫ eqToHom (congrArg ofList hins_c) := by
  intro L₀ L₀' hL₀ hjL hiL'
  have hiL : m ≤ L₀.length := hL₀ ▸ hiL'
  have hcm := insertIso_comm_le c a (L := L₀) hjL hiL hjm
  have hswA : (of c ◁ (of a ◁ eqToHom (congrArg ofList hL₀))) ≫
      (of c ◁ (insertIso a L₀' m hiL').hom) =
      (of c ◁ (insertIso a L₀ m hiL).hom) ≫
        (of c ◁ eqToHom (congrArg ofList (congrArg (insertAt a m) hL₀))) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, insertIso_eqToHom_list a hL₀ m hiL hiL']
  have hswA2 : (of c ◁ eqToHom (congrArg ofList (congrArg (insertAt a m) hL₀))) ≫
      (of c ◁ eqToHom (congrArg ofList hins_a₁)) =
      of c ◁ eqToHom (congrArg ofList ((congrArg (insertAt a m) hL₀).trans hins_a₁)) := by
    rw [← whiskerLeft_comp, eqToHom_trans]
  have hswC1 : (of c ◁ eqToHom (congrArg ofList ((congrArg (insertAt a m) hL₀).trans hins_a₁))) ≫
      (insertIso c (L₃.eraseIdx j) j hj').hom =
      (insertIso c (insertAt a m L₀) j (by rw [length_insertAt hiL]; omega)).hom ≫
        eqToHom (congrArg ofList (congrArg (insertAt c j)
          ((congrArg (insertAt a m) hL₀).trans hins_a₁))) :=
    insertIso_eqToHom_list c ((congrArg (insertAt a m) hL₀).trans hins_a₁) j _ hj'
  have hswA3 : (of a ◁ eqToHom (congrArg ofList hins_c₁)) ≫
      (insertIso a (L₃.eraseIdx (m + 1)) (m + 1) hi').hom =
      (insertIso a (insertAt c j L₀) (m + 1) (by rw [length_insertAt hjL]; omega)).hom ≫
        eqToHom (congrArg ofList (congrArg (insertAt a (m + 1)) hins_c₁)) :=
    insertIso_eqToHom_list a hins_c₁ (m + 1) (by rw [length_insertAt hjL]; omega) hi'
  slice_lhs 3 4 => rw [hswA3]
  slice_rhs 1 2 => rw [hswA]
  slice_rhs 2 3 => rw [hswA2]
  slice_rhs 2 3 => rw [hswC1]
  slice_rhs 1 2 => rw [hcm]
  simp only [Category.assoc, eqToHom_trans]

private lemma insertIso_comm_gt {L₃ : List C} (c a : C) {i m : ℕ}
    (him : i ≤ m) (hm : m + 1 < L₃.length)
    (hi' : i ≤ (L₃.eraseIdx i).length)
    (hj' : m + 1 ≤ (L₃.eraseIdx (m + 1)).length)
    (hins_a : insertAt a i (L₃.eraseIdx i) = L₃)
    (hins_c : insertAt c (m + 1) (L₃.eraseIdx (m + 1)) = L₃)
    (hins_c₁ : insertAt c m ((L₃.eraseIdx i).eraseIdx m) = L₃.eraseIdx i)
    (hins_a₁ : insertAt a i ((L₃.eraseIdx (m + 1)).eraseIdx i) = L₃.eraseIdx (m + 1)) :
    let L₀ := (L₃.eraseIdx i).eraseIdx m
    let L₀' := (L₃.eraseIdx (m + 1)).eraseIdx i
    have hL₀ : L₀ = L₀' := eraseIdx_comm_lt (Nat.lt_succ_of_le him) hm
    have hiL : i ≤ L₀.length := by
      dsimp only [L₀]
      simpa only [Nat.add_sub_cancel] using
        show i ≤ ((L₃.eraseIdx i).eraseIdx ((m + 1) - 1)).length by
          rw [length_eraseIdx_eraseIdx_lt' (Nat.lt_succ_of_le him) hm]; omega
    have hjL : m ≤ L₀.length := by
      dsimp only [L₀]
      simpa only [Nat.add_sub_cancel] using
        show m ≤ ((L₃.eraseIdx i).eraseIdx ((m + 1) - 1)).length by
          rw [length_eraseIdx_eraseIdx_lt' (Nat.lt_succ_of_le him) hm]; omega
    have hiL' : i ≤ L₀'.length := hL₀ ▸ hiL
    (swapMiddle (of c) (of a) (ofList L₀)).hom ≫
      (of a ◁ (insertIso c L₀ m hjL).hom) ≫
      (of a ◁ eqToHom (congrArg ofList hins_c₁)) ≫
      (insertIso a (L₃.eraseIdx i) i hi').hom ≫ eqToHom (congrArg ofList hins_a) =
    (of c ◁ (of a ◁ eqToHom (congrArg ofList hL₀))) ≫
      (of c ◁ (insertIso a L₀' i hiL').hom) ≫
      (of c ◁ eqToHom (congrArg ofList hins_a₁)) ≫
      (insertIso c (L₃.eraseIdx (m + 1)) (m + 1) hj').hom ≫ eqToHom (congrArg ofList hins_c) := by
  intro L₀ L₀' hL₀ hiL hjL hiL'
  have hlt := insertIso_comm_lt a c him hm hj' hi' hins_c hins_a hins_a₁ hins_c₁
  have h := congrArg ((of c ◁ (of a ◁ eqToHom (congrArg ofList hL₀))) ≫
    (swapMiddle (of c) (of a) (ofList L₀')).hom ≫ ·) hlt
  have hnat1 : (of c ◁ (of a ◁ eqToHom (congrArg ofList hL₀))) ≫
      (swapMiddle (of c) (of a) (ofList L₀')).hom =
      (swapMiddle (of c) (of a) (ofList L₀)).hom ≫
        (of a ◁ (of c ◁ eqToHom (congrArg ofList hL₀))) :=
    swapMiddle_of_ofList_natural c a (eqToHom (congrArg ofList hL₀))
  have hnat2 : (of a ◁ (of c ◁ eqToHom (congrArg ofList hL₀))) ≫
      (swapMiddle (of a) (of c) (ofList L₀')).hom =
      (swapMiddle (of a) (of c) (ofList L₀)).hom ≫
        (of c ◁ (of a ◁ eqToHom (congrArg ofList hL₀))) :=
    swapMiddle_of_ofList_natural a c (eqToHom (congrArg ofList hL₀))
  have hc1 : (swapMiddle (of c) (of a) (ofList L₀)).hom ≫
      (swapMiddle (of a) (of c) (ofList L₀)).hom = 𝟙 _ := swapMiddle_of_ofList_symm c a L₀
  have hc2 : (of a ◁ (of c ◁ eqToHom (congrArg ofList hL₀))) ≫
      (of a ◁ (of c ◁ eqToHom (congrArg ofList hL₀.symm))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, eqToHom_trans, eqToHom_refl, whiskerLeft_id,
      whiskerLeft_id]
  conv_lhs at h =>
    rw [← Category.assoc (of c ◁ (of a ◁ _)) (swapMiddle (of c) (of a) _).hom, hnat1,
      Category.assoc, ← Category.assoc (of a ◁ (of c ◁ _)) (swapMiddle (of a) (of c) _).hom,
      hnat2, Category.assoc,
      ← Category.assoc (swapMiddle (of c) (of a) _).hom (swapMiddle (of a) (of c) _).hom,
      hc1, Category.id_comp]
  conv_rhs at h =>
    rw [← Category.assoc (of c ◁ (of a ◁ _)) (swapMiddle (of c) (of a) _).hom, hnat1,
      Category.assoc, ← Category.assoc (of a ◁ (of c ◁ _)) (of a ◁ (of c ◁ _)), hc2,
      Category.id_comp]
  exact h.symm

private lemma insertIso_comm_lt_wrap {L₃ : List C} (c a : C) {i j j₁ i₁ : ℕ}
    (hji : j < i) (hi : i < L₃.length)
    (hj₁_val : j₁ = j) (hi₁_val : i₁ = i - 1)
    (hi' : i ≤ (L₃.eraseIdx i).length) (hj' : j ≤ (L₃.eraseIdx j).length)
    (hj₁' : j₁ ≤ ((L₃.eraseIdx i).eraseIdx j₁).length)
    (hi₁' : i₁ ≤ ((L₃.eraseIdx j).eraseIdx i₁).length)
    (hins_a : insertAt a i (L₃.eraseIdx i) = L₃)
    (hins_c : insertAt c j (L₃.eraseIdx j) = L₃)
    (hins_c₁ : insertAt c j₁ ((L₃.eraseIdx i).eraseIdx j₁) = L₃.eraseIdx i)
    (hins_a₁ : insertAt a i₁ ((L₃.eraseIdx j).eraseIdx i₁) = L₃.eraseIdx j)
    (hL₀ : (L₃.eraseIdx i).eraseIdx j₁ = (L₃.eraseIdx j).eraseIdx i₁) :
    (swapMiddle (of c) (of a) (ofList ((L₃.eraseIdx i).eraseIdx j₁))).hom ≫
      (of a ◁ (insertIso c ((L₃.eraseIdx i).eraseIdx j₁) j₁ hj₁').hom) ≫
      (of a ◁ eqToHom (congrArg ofList hins_c₁)) ≫
      (insertIso a (L₃.eraseIdx i) i hi').hom ≫ eqToHom (congrArg ofList hins_a) =
    (of c ◁ (of a ◁ eqToHom (congrArg ofList hL₀))) ≫
      (of c ◁ (insertIso a ((L₃.eraseIdx j).eraseIdx i₁) i₁ hi₁').hom) ≫
      (of c ◁ eqToHom (congrArg ofList hins_a₁)) ≫
      (insertIso c (L₃.eraseIdx j) j hj').hom ≫ eqToHom (congrArg ofList hins_c) := by
  subst j₁; subst i₁
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact insertIso_comm_lt c a (by omega : j ≤ m) hi hi' hj' hins_a hins_c hins_c₁ hins_a₁

private lemma insertIso_comm_gt_wrap {L₃ : List C} (c a : C) {i j j₁ i₁ : ℕ}
    (hij : i < j) (hj : j < L₃.length)
    (hj₁_val : j₁ = j - 1) (hi₁_val : i₁ = i)
    (hi' : i ≤ (L₃.eraseIdx i).length) (hj' : j ≤ (L₃.eraseIdx j).length)
    (hj₁' : j₁ ≤ ((L₃.eraseIdx i).eraseIdx j₁).length)
    (hi₁' : i₁ ≤ ((L₃.eraseIdx j).eraseIdx i₁).length)
    (hins_a : insertAt a i (L₃.eraseIdx i) = L₃)
    (hins_c : insertAt c j (L₃.eraseIdx j) = L₃)
    (hins_c₁ : insertAt c j₁ ((L₃.eraseIdx i).eraseIdx j₁) = L₃.eraseIdx i)
    (hins_a₁ : insertAt a i₁ ((L₃.eraseIdx j).eraseIdx i₁) = L₃.eraseIdx j)
    (hL₀ : (L₃.eraseIdx i).eraseIdx j₁ = (L₃.eraseIdx j).eraseIdx i₁) :
    (swapMiddle (of c) (of a) (ofList ((L₃.eraseIdx i).eraseIdx j₁))).hom ≫
      (of a ◁ (insertIso c ((L₃.eraseIdx i).eraseIdx j₁) j₁ hj₁').hom) ≫
      (of a ◁ eqToHom (congrArg ofList hins_c₁)) ≫
      (insertIso a (L₃.eraseIdx i) i hi').hom ≫ eqToHom (congrArg ofList hins_a) =
    (of c ◁ (of a ◁ eqToHom (congrArg ofList hL₀))) ≫
      (of c ◁ (insertIso a ((L₃.eraseIdx j).eraseIdx i₁) i₁ hi₁').hom) ≫
      (of c ◁ eqToHom (congrArg ofList hins_a₁)) ≫
      (insertIso c (L₃.eraseIdx j) j hj').hom ≫ eqToHom (congrArg ofList hins_c) := by
  subst j₁; subst i₁
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact insertIso_comm_gt c a (by omega : i ≤ m) hj hi' hj' hins_a hins_c hins_c₁ hins_a₁

private lemma insertIso_comp_ofPerm :
    ∀ {M L₃ : List C} (c : C) (k : ℕ) (hk : k ≤ M.length) (q : PermHom (insertAt c k M) L₃),
      let j := (q.equiv ⟨k, by rw [length_insertAt hk]; omega⟩).1
      have hj : j < L₃.length := (q.equiv ⟨k, by rw [length_insertAt hk]; omega⟩).2
      have hj' : j ≤ (L₃.eraseIdx j).length := by
        rw [List.length_eraseIdx_of_lt hj]; exact Nat.le_pred_of_lt hj
      have hins : insertAt c j (L₃.eraseIdx j) = L₃ :=
        insertAt_eraseIdx_getElem hj
          ((q.map_get ⟨k, by rw [length_insertAt hk]; omega⟩).trans
            (getElem_insertAt_self c k M hk))
      let hM : (insertAt c k M).eraseIdx k = M := List.eraseIdx_insertIdx_self c
      let q' : PermHom M (L₃.eraseIdx j) :=
        (PermHom.eqToHom hM.symm).comp (eraseAtPerm k (by rw [length_insertAt hk]; omega) q)
      (insertIso c M k hk).hom ≫ (ofPerm q).hom =
        (of c ◁ (ofPerm q').hom) ≫ (insertIso c (L₃.eraseIdx j) j hj').hom ≫
          eqToHom (congrArg ofList hins)
  | M, L₃, c, 0, hk, q => by
    intro j hj hj' hins hM q'
    let q₀ : PermHom (c :: M) L₃ := (PermHom.eqToHom (insertAt_zero c M).symm).comp q
    have hq₀_eq : q = (PermHom.eqToHom (insertAt_zero c M)).comp q₀ := by
      dsimp only [q₀]
      rw [← PermHom.comp_assoc, PermHom.eqToHom_trans, PermHom.eqToHom_refl, PermHom.id_comp]
    have hq₀ : (ofPerm q).hom =
        eqToHom (congrArg ofList (insertAt_zero c M)) ≫ (ofPerm q₀).hom :=
      (congrArg (fun p ↦ (ofPerm p).hom) hq₀_eq).trans
        (ofPerm_eqToHom_comp (insertAt_zero c M) q₀).symm
    have hj0 : (q₀.equiv ⟨0, zero_lt_length_cons c M⟩).1 = j := by
      dsimp only [q₀, j]
      exact eqToHom_comp_equiv_val (insertAt_zero c M).symm q ⟨0, zero_lt_length_cons c M⟩
    have hq' : q' = (eraseHeadPerm q₀).comp (PermHom.eqToHom (congrArg L₃.eraseIdx hj0)) := by
      apply PermHom.ext_val; intro i
      have h1 := eraseAtPerm_succAbove 0 (by rw [length_insertAt hk]; omega) q
        ⟨i.1, by rw [insertAt_zero, List.eraseIdx_cons_zero]; exact i.2⟩
      have h2 := eraseHeadPerm_val q₀ i
      dsimp only [q']; rw [eqToHom_comp_equiv_val, PermHom.comp_equiv_apply,
        PermHom.eqToHom_equiv_val]
      have h_eq : succAboveNat j ((eraseAtPerm 0 (by rw [length_insertAt hk]; omega) q).equiv
          ⟨i.1, by rw [insertAt_zero, List.eraseIdx_cons_zero]; exact i.2⟩ : ℕ) =
          succAboveNat j ((eraseHeadPerm q₀).equiv i : ℕ) := by
        rw [h1, ← hj0, h2]
        dsimp only [q₀]
        exact (eqToHom_comp_equiv_val (insertAt_zero c M).symm q
          ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).symm
      exact succAboveNat_inj j h_eq
    rw [insertIso_eq_of_zero c hk rfl, hq₀, ofPerm_cons_hom c M L₃ q₀,
      ofPerm_eq_of_eq hq', ← ofPerm_comp_eqToHom, whiskerLeft_comp]
    simp only [Category.assoc]
    have hpre : eqToHom ((ofList_cons c M).symm.trans (congrArg ofList (insertAt_zero c M).symm)) ≫
        eqToHom (congrArg ofList (insertAt_zero c M)) ≫ eqToHom (ofList_cons c M) =
        𝟙 (of c ⊗ ofList M) := by
      rw [← Category.assoc, eqToHom_trans, eqToHom_trans, eqToHom_refl _ rfl]
    slice_lhs 1 3 => rw [hpre]
    simp only [Category.id_comp, Category.assoc]
    have hk_lt_j : (q₀.equiv ⟨0, zero_lt_length_cons c M⟩).1 ≤
        (L₃.eraseIdx (q₀.equiv ⟨0, zero_lt_length_cons c M⟩).1).length := by
      rw [hj0]; exact hj'
    have hsw := insertIso_congr_idx_list c hj0 (congrArg L₃.eraseIdx hj0) hk_lt_j hj'
    refine congrArg ((of c ◁ (ofPerm (eraseHeadPerm q₀)).hom) ≫ ·) ?_
    rw [← Category.assoc (of c ◁ _), hsw, Category.assoc, eqToHom_trans]
  | [], L₃, c, _ + 1, hk, _ => False.elim (Nat.not_succ_le_zero _ hk)
  | a :: M₀, L₃, c, k + 1, hk, q => by
    intro j hj hj' hins hM q'
    have hk₀ : k ≤ M₀.length := Nat.le_of_succ_le_succ hk
    have hlen_ins : (insertAt c (k + 1) (a :: M₀)).length = M₀.length + 2 := by
      rw [length_insertAt hk]; simp
    have h0_ins : 0 < (insertAt c (k + 1) (a :: M₀)).length := by omega
    let q₀ : PermHom (a :: insertAt c k M₀) L₃ :=
      (PermHom.eqToHom (insertAt_succ_cons c a k M₀).symm).comp q
    have hq₀_eq : q = (PermHom.eqToHom (insertAt_succ_cons c a k M₀)).comp q₀ := by
      dsimp only [q₀]
      rw [← PermHom.comp_assoc, PermHom.eqToHom_trans, PermHom.eqToHom_refl, PermHom.id_comp]
    have hq₀ : (ofPerm q).hom =
        eqToHom (congrArg ofList (insertAt_succ_cons c a k M₀)) ≫ (ofPerm q₀).hom :=
      (congrArg (fun p ↦ (ofPerm p).hom) hq₀_eq).trans
        (ofPerm_eqToHom_comp (insertAt_succ_cons c a k M₀) q₀).symm
    let i := (q₀.equiv ⟨0, zero_lt_length_cons a (insertAt c k M₀)⟩).1
    have hi : i < L₃.length := (q₀.equiv ⟨0, zero_lt_length_cons a (insertAt c k M₀)⟩).2
    have hi' : i ≤ (L₃.eraseIdx i).length := by
      rw [List.length_eraseIdx_of_lt hi]; exact Nat.le_pred_of_lt hi
    have hins_a : insertAt a i (L₃.eraseIdx i) = L₃ := by
      have hget : L₃[i] = a := q₀.map_get ⟨0, zero_lt_length_cons a (insertAt c k M₀)⟩
      rw [insertAt_def, ← hget]; exact List.insertIdx_eraseIdx_getElem hi
    let q₁ : PermHom (insertAt c k M₀) (L₃.eraseIdx i) := eraseHeadPerm q₀
    have hofPerm_q : (ofPerm q).hom =
        eqToHom (congrArg ofList (insertAt_succ_cons c a k M₀)) ≫
          eqToHom (ofList_cons a (insertAt c k M₀)) ≫
          (of a ◁ (ofPerm q₁).hom) ≫ (insertIso a (L₃.eraseIdx i) i hi').hom ≫
          eqToHom (congrArg ofList hins_a) := by
      rw [hq₀, ofPerm_cons_hom a (insertAt c k M₀) L₃ q₀]
    have ih := insertIso_comp_ofPerm (M := M₀) (L₃ := L₃.eraseIdx i) c k hk₀ q₁
    let j₁ := (q₁.equiv ⟨k, by rw [length_insertAt hk₀]; omega⟩).1
    have hj₁ : j₁ < (L₃.eraseIdx i).length :=
      (q₁.equiv ⟨k, by rw [length_insertAt hk₀]; omega⟩).2
    have hj₁' : j₁ ≤ ((L₃.eraseIdx i).eraseIdx j₁).length := by
      rw [List.length_eraseIdx_of_lt hj₁]; exact Nat.le_pred_of_lt hj₁
    have hins_c₁ : insertAt c j₁ ((L₃.eraseIdx i).eraseIdx j₁) = L₃.eraseIdx i :=
      insertAt_eraseIdx_getElem hj₁
        ((q₁.map_get ⟨k, by rw [length_insertAt hk₀]; omega⟩).trans
          (getElem_insertAt_self c k M₀ hk₀))
    have hM₀ : (insertAt c k M₀).eraseIdx k = M₀ := List.eraseIdx_insertIdx_self c
    let q₁' : PermHom M₀ ((L₃.eraseIdx i).eraseIdx j₁) :=
      (PermHom.eqToHom hM₀.symm).comp (eraseAtPerm k (by rw [length_insertAt hk₀]; omega) q₁)
    let i₁ := (q'.equiv ⟨0, zero_lt_length_cons a M₀⟩).1
    have hi₁ : i₁ < (L₃.eraseIdx j).length := (q'.equiv ⟨0, zero_lt_length_cons a M₀⟩).2
    have hi₁' : i₁ ≤ ((L₃.eraseIdx j).eraseIdx i₁).length := by
      rw [List.length_eraseIdx_of_lt hi₁]; exact Nat.le_pred_of_lt hi₁
    have hins_a₁ : insertAt a i₁ ((L₃.eraseIdx j).eraseIdx i₁) = L₃.eraseIdx j := by
      have hget : (L₃.eraseIdx j)[i₁] = a := q'.map_get ⟨0, zero_lt_length_cons a M₀⟩
      rw [insertAt_def, ← hget]; exact List.insertIdx_eraseIdx_getElem hi₁
    let q'₁ : PermHom M₀ ((L₃.eraseIdx j).eraseIdx i₁) := eraseHeadPerm q'
    have hofPerm_q' : (ofPerm q').hom =
        eqToHom (ofList_cons a M₀) ≫ (of a ◁ (ofPerm q'₁).hom) ≫
          (insertIso a ((L₃.eraseIdx j).eraseIdx i₁) i₁ hi₁').hom ≫
          eqToHom (congrArg ofList hins_a₁) :=
      ofPerm_cons_hom a M₀ (L₃.eraseIdx j) q'
    have hiq : i = (q.equiv ⟨0, h0_ins⟩).1 :=
      eqToHom_comp_equiv_val (insertAt_succ_cons c a k M₀).symm q ⟨0, _⟩
    have hji_ne : j ≠ i := fun hjeq ↦ by
      have h_eq : (q.equiv ⟨k + 1, by rw [length_insertAt hk]; omega⟩ : ℕ) =
          (q.equiv ⟨0, h0_ins⟩ : ℕ) := hjeq.trans hiq
      have hinj := q.equiv.injective (Fin.ext h_eq)
      have hv := congrArg Fin.val hinj; simp at hv
    have hj₁_eq : succAboveNat i j₁ = j := by
      have hs := eraseHeadPerm_val q₀ ⟨k, by rw [length_insertAt hk₀]; omega⟩
      refine hs.trans ?_
      exact eqToHom_comp_equiv_val (insertAt_succ_cons c a k M₀).symm q ⟨k + 1, _⟩
    have hi₁_eq : succAboveNat j i₁ = i := by
      have hk_len : k + 1 < (insertAt c (k + 1) (a :: M₀)).length := by omega
      have h0_lt : 0 < ((insertAt c (k + 1) (a :: M₀)).eraseIdx (k + 1)).length := by
        rw [List.length_eraseIdx_of_lt hk_len, hlen_ins]; omega
      have hs := eraseAtPerm_succAbove (k + 1) hk_len q ⟨0, h0_lt⟩
      have hq'0 : i₁ = ((eraseAtPerm (k + 1) hk_len q).equiv ⟨0, h0_lt⟩ : ℕ) := by
        dsimp only [i₁, q']; exact eqToHom_comp_equiv_val hM.symm _ ⟨0, zero_lt_length_cons a M₀⟩
      rw [hq'0]
      have h_zero : (⟨succAboveNat (k + 1) 0, by
            rw [hlen_ins]; dsimp only [succAboveNat]; split_ifs <;> omega⟩ :
          Fin (insertAt c (k + 1) (a :: M₀)).length) = ⟨0, h0_ins⟩ := by
        apply Fin.ext; dsimp only [succAboveNat]; simp
      rw [h_zero] at hs
      exact hs.trans hiq.symm
    rw [insertIso_succ_cons_hom, hofPerm_q, hofPerm_q']
    simp only [whiskerLeft_comp, Category.assoc]
    have hmid_eq :
        eqToHom ((ofList_cons a (insertAt c k M₀)).symm.trans
          (congrArg ofList (insertAt_succ_cons c a k M₀).symm)) ≫
        eqToHom (congrArg ofList (insertAt_succ_cons c a k M₀)) ≫
        eqToHom (ofList_cons a (insertAt c k M₀)) =
        𝟙 (of a ⊗ ofList (insertAt c k M₀)) := by
      rw [← Category.assoc, eqToHom_trans, eqToHom_trans, eqToHom_refl _ rfl]
    slice_lhs 4 6 => rw [hmid_eq]
    simp only [Category.id_comp]
    slice_lhs 3 4 => rw [← whiskerLeft_comp, ih]
    simp only [whiskerLeft_comp, Category.assoc]
    slice_lhs 2 3 => rw [← swapMiddle_of_ofList_natural]
    simp only [Category.assoc]
    have h_comm :
        ∀ (hL₀ : (L₃.eraseIdx i).eraseIdx j₁ = (L₃.eraseIdx j).eraseIdx i₁)
          (hq_rel : q'₁ = q₁'.comp (PermHom.eqToHom hL₀)),
        (swapMiddle (of c) (of a) (ofList ((L₃.eraseIdx i).eraseIdx j₁))).hom ≫
          (of a ◁ (insertIso c ((L₃.eraseIdx i).eraseIdx j₁) j₁ hj₁').hom) ≫
          (of a ◁ eqToHom (congrArg ofList hins_c₁)) ≫
          (insertIso a (L₃.eraseIdx i) i hi').hom ≫ eqToHom (congrArg ofList hins_a) =
        (of c ◁ (of a ◁ eqToHom (congrArg ofList hL₀))) ≫
          (of c ◁ (insertIso a ((L₃.eraseIdx j).eraseIdx i₁) i₁ hi₁').hom) ≫
          (of c ◁ eqToHom (congrArg ofList hins_a₁)) ≫
          (insertIso c (L₃.eraseIdx j) j hj').hom ≫ eqToHom (congrArg ofList hins) →
        (of c ◁ eqToHom (ofList_cons a M₀)) ≫
          (of c ◁ (of a ◁ (ofPerm q₁').hom)) ≫
          (swapMiddle (of c) (of a) (ofList ((L₃.eraseIdx i).eraseIdx j₁))).hom ≫
          (of a ◁ (insertIso c ((L₃.eraseIdx i).eraseIdx j₁) j₁ hj₁').hom) ≫
          (of a ◁ eqToHom (congrArg ofList hins_c₁)) ≫
          (insertIso a (L₃.eraseIdx i) i hi').hom ≫ eqToHom (congrArg ofList hins_a) =
        (of c ◁ eqToHom (ofList_cons a M₀)) ≫
          (of c ◁ (of a ◁ (ofPerm q'₁).hom)) ≫
          (of c ◁ (insertIso a ((L₃.eraseIdx j).eraseIdx i₁) i₁ hi₁').hom) ≫
          (of c ◁ eqToHom (congrArg ofList hins_a₁)) ≫
          (insertIso c (L₃.eraseIdx j) j hj').hom ≫ eqToHom (congrArg ofList hins) := by
      intro hL₀ hq_rel hdiag
      congr 1
      rw [hq_rel, ← ofPerm_comp_eqToHom, whiskerLeft_comp, whiskerLeft_comp]
      simp only [Category.assoc] at hdiag ⊢
      rw [hdiag]
    have hq_common : ∀ x : Fin M₀.length,
        succAboveNat j (succAboveNat i₁ (q'₁.equiv x : ℕ)) =
          succAboveNat i (succAboveNat j₁ (q₁'.equiv x : ℕ)) := fun x ↦ by
      have hs₁ := eraseHeadPerm_val q' x
      have hk_len : k + 1 < (insertAt c (k + 1) (a :: M₀)).length := by omega
      have h0_lt : succAboveNat 0 x.1 <
          ((insertAt c (k + 1) (a :: M₀)).eraseIdx (k + 1)).length := by
        rw [List.length_eraseIdx_of_lt hk_len, hlen_ins]
        have hx := x.2; dsimp only [succAboveNat]; split_ifs <;> omega
      have hs₂ := eraseAtPerm_succAbove (k + 1) hk_len q ⟨succAboveNat 0 x.1, h0_lt⟩
      have hs₃ := eraseAtPerm_succAbove k (by rw [length_insertAt hk₀]; omega) q₁
        ⟨x.1, by
          rw [List.length_eraseIdx_of_lt (by rw [length_insertAt hk₀]; omega),
            length_insertAt hk₀]; omega⟩
      have hs₄ := eraseHeadPerm_val q₀ ⟨succAboveNat k x.1, by
        have hx := x.2; rw [length_insertAt hk₀]; dsimp only [succAboveNat]; split_ifs <;> omega⟩
      have hLHS : succAboveNat j (succAboveNat i₁ (q'₁.equiv x : ℕ)) =
          (q.equiv ⟨succAboveNat (k + 1) (succAboveNat 0 x.1), by
            have hx := x.2; rw [hlen_ins]; dsimp only [succAboveNat]
            split_ifs <;> omega⟩ : ℕ) := by
        rw [hs₁, show (q'.equiv ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩ : ℕ) =
          ((eraseAtPerm (k + 1) hk_len q).equiv ⟨succAboveNat 0 x.1, h0_lt⟩ : ℕ) from by
          dsimp only [q']; exact eqToHom_comp_equiv_val hM.symm _ ⟨x.1 + 1, _⟩]
        exact hs₂
      have hRHS : succAboveNat i (succAboveNat j₁ (q₁'.equiv x : ℕ)) =
          (q.equiv ⟨succAboveNat 0 (succAboveNat k x.1), by
            have hx := x.2; rw [hlen_ins]; dsimp only [succAboveNat]
            split_ifs <;> omega⟩ : ℕ) := by
        have h' : (q₁'.equiv x : ℕ) =
            ((eraseAtPerm k (by rw [length_insertAt hk₀]; omega) q₁).equiv ⟨x.1, by
              rw [List.length_eraseIdx_of_lt (by rw [length_insertAt hk₀]; omega),
                length_insertAt hk₀]; omega⟩ : ℕ) := by
          dsimp only [q₁']; exact eqToHom_comp_equiv_val hM₀.symm _ x
        rw [h', hs₃]
        have hsub0 : succAboveNat k x.1 + 1 = succAboveNat 0 (succAboveNat k x.1) := rfl
        have hs4' := hs₄.trans (eqToHom_comp_equiv_val (insertAt_succ_cons c a k M₀).symm q _)
        exact hs4'
      rw [hLHS, hRHS]
      exact congrArg Fin.val (congrArg q.equiv (Fin.ext (succAboveNat_zero_succ k x.1)))
    rcases lt_or_gt_of_ne hji_ne with hji | hij
    · have hj₁_val : j₁ = j := by dsimp only [succAboveNat] at hj₁_eq; split_ifs at hj₁_eq <;> omega
      have hi₁_val : i₁ = i - 1 := by
        dsimp only [succAboveNat] at hi₁_eq; split_ifs at hi₁_eq <;> omega
      have hL₀ : (L₃.eraseIdx i).eraseIdx j₁ = (L₃.eraseIdx j).eraseIdx i₁ := by
        rw [hj₁_val, hi₁_val, eraseIdx_comm_lt hji hi]
      refine h_comm hL₀ (PermHom.ext_val fun x ↦ ?_) ?_
      · rw [PermHom.comp_equiv_apply, PermHom.eqToHom_equiv_val]
        have hqeq := (congrArg (fun t ↦ succAboveNat j (succAboveNat t (q'₁.equiv x : ℕ)))
          hi₁_val.symm).trans ((hq_common x).trans
          (congrArg (fun t ↦ succAboveNat i (succAboveNat t (q₁'.equiv x : ℕ))) hj₁_val))
        rw [succAboveNat_comm_lt hji] at hqeq
        exact succAboveNat_inj j (succAboveNat_inj i hqeq)
      · exact insertIso_comm_lt_wrap c a hji hi hj₁_val hi₁_val hi' hj' hj₁' hi₁'
          hins_a hins hins_c₁ hins_a₁ hL₀
    · have hj₁_val : j₁ = j - 1 := by
        dsimp only [succAboveNat] at hj₁_eq; split_ifs at hj₁_eq <;> omega
      have hi₁_val : i₁ = i := by dsimp only [succAboveNat] at hi₁_eq; split_ifs at hi₁_eq <;> omega
      have hL₀ : (L₃.eraseIdx i).eraseIdx j₁ = (L₃.eraseIdx j).eraseIdx i₁ := by
        rw [hj₁_val, hi₁_val, eraseIdx_comm_lt hij hj]
      refine h_comm hL₀ (PermHom.ext_val fun x ↦ ?_) ?_
      · rw [PermHom.comp_equiv_apply, PermHom.eqToHom_equiv_val]
        have hqeq := (congrArg (fun t ↦ succAboveNat j (succAboveNat t (q'₁.equiv x : ℕ)))
          hi₁_val.symm).trans ((hq_common x).trans
          (congrArg (fun t ↦ succAboveNat i (succAboveNat t (q₁'.equiv x : ℕ))) hj₁_val))
        rw [← succAboveNat_comm_lt hij] at hqeq
        exact (succAboveNat_inj (j - 1) (succAboveNat_inj i hqeq.symm)).symm
      · exact insertIso_comm_gt_wrap c a hij hj hj₁_val hi₁_val hi' hj' hj₁' hi₁'
          hins_a hins hins_c₁ hins_a₁ hL₀

private lemma ofPerm_cons_eq {a : C} {L₁ L₂ R₂ : List C} (p : PermHom (a :: L₁) L₂)
    {m : ℕ} (h0 : (p.equiv ⟨0, zero_lt_length_cons a L₁⟩).1 = m)
    (hm : L₂.eraseIdx m = R₂) (hm_ins : insertAt a m R₂ = L₂)
    (hm_le : m ≤ R₂.length) (q : PermHom L₁ R₂)
    (hq : ∀ i : Fin L₁.length,
      succAboveNat m (q.equiv i : ℕ) = (p.equiv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : ℕ)) :
    (ofPerm p).hom =
      eqToHom (ofList_cons a L₁) ≫ (of a ◁ (ofPerm q).hom) ≫
        (insertIso a R₂ m hm_le).hom ≫ eqToHom (congrArg ofList hm_ins) := by
  have hR : R₂ = L₂.eraseIdx (p.equiv ⟨0, zero_lt_length_cons a L₁⟩).1 :=
    hm.symm.trans (congrArg L₂.eraseIdx h0.symm)
  have h1 : eraseHeadPerm p = q.comp (PermHom.eqToHom hR) := by
    apply PermHom.ext_val; intro i
    have hs := eraseHeadPerm_val p i
    have hsucc : succAboveNat m ((eraseHeadPerm p).equiv i : ℕ) =
        succAboveNat m (q.equiv i : ℕ) := by
      conv_lhs => rw [← h0, hs]
      exact (hq i).symm
    have hq_val : ((q.comp (PermHom.eqToHom hR)).equiv i : ℕ) = (q.equiv i : ℕ) :=
      PermHom.comp_equiv_apply q (PermHom.eqToHom hR) i ▸ PermHom.eqToHom_equiv_val hR (q.equiv i)
    exact (succAboveNat_inj m hsucc).trans hq_val.symm
  have h2 : (ofPerm (eraseHeadPerm p)).hom = (ofPerm q).hom ≫ eqToHom (congrArg ofList hR) := by
    rw [ofPerm_eq_of_eq h1, ofPerm_comp_eqToHom]
  have hk_lt_R : (p.equiv ⟨0, zero_lt_length_cons a L₁⟩).1 ≤
      (L₂.eraseIdx (p.equiv ⟨0, zero_lt_length_cons a L₁⟩).1).length := by
    rw [h0, hm]; exact hm_le
  have hsw := insertIso_congr_idx_list a h0.symm hR hm_le hk_lt_R
  rw [ofPerm_cons_hom a L₁ L₂ p, h2, whiskerLeft_comp, Category.assoc]
  refine congrArg (fun k ↦ eqToHom (ofList_cons a L₁) ≫ (of a ◁ (ofPerm q).hom) ≫ k) ?_
  rw [← Category.assoc, hsw, Category.assoc, eqToHom_trans]

/-- `ofPerm (PermHom.id L) = Iso.refl (ofList L)`. -/
@[simp]
theorem ofPerm_id : ∀ (L : List C), ofPerm (PermHom.id L) = Iso.refl (ofList L)
  | [] => by
    apply Iso.ext; rw [ofPerm_nil, eqToIso.hom, eqToHom_refl]
    exact (Iso.refl_hom (ofList ([] : List C))).symm
  | c :: L' => by
    apply Iso.ext
    have h0 : ((PermHom.id (c :: L')).equiv ⟨0, zero_lt_length_cons c L'⟩).1 = 0 :=
      congrArg Fin.val (PermHom.id_equiv_apply (c :: L') _)
    have hq : ∀ i : Fin L'.length, succAboveNat 0 ((PermHom.id L').equiv i : ℕ) =
        ((PermHom.id (c :: L')).equiv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : ℕ) := fun i ↦ by
      rw [PermHom.id_equiv_apply, PermHom.id_equiv_apply]
      simp [succAboveNat]
    rw [ofPerm_cons_eq (R₂ := L') (PermHom.id (c :: L')) h0 rfl
      (insertAt_zero c L') (Nat.zero_le _) (PermHom.id L') hq,
      ofPerm_id L', Iso.refl_hom, whiskerLeft_id, Category.id_comp,
      insertIso_eq_of_zero c _ rfl]
    simp only [eqToHom_trans]
    exact eqToHom_refl _ rfl

/-- `ofPerm (PermHom.eqToHom h) = eqToIso (congrArg ofList h)`. -/
@[simp]
theorem ofPerm_eqToHom {L₁ L₂ : List C} (h : L₁ = L₂) :
    ofPerm (PermHom.eqToHom h) = eqToIso (congrArg ofList h) := by
  subst h; simp

/-- `ofPerm` preserves composition of label-preserving permutations. -/
theorem ofPerm_comp :
    ∀ {L₁ L₂ L₃ : List C} (p : PermHom L₁ L₂) (q : PermHom L₂ L₃),
      ofPerm (p.comp q) = ofPerm p ≪≫ ofPerm q
  | [], L₂, L₃, p, q => by
    apply Iso.ext
    have h12 : ([] : List C) = L₂ :=
      (List.eq_nil_of_length_eq_zero (fin_length_eq p.equiv).symm).symm
    have h23 : L₂ = L₃ :=
      h12.symm.trans (List.eq_nil_of_length_eq_zero (fin_length_eq (p.comp q).equiv).symm).symm
    subst h12; subst h23
    have hp : p = PermHom.id [] := PermHom.ext_val fun i ↦ Fin.elim0 i
    have hq : q = PermHom.id [] := PermHom.ext_val fun i ↦ Fin.elim0 i
    subst hp; subst hq; simp
  | c :: L₁', L₂, L₃, p, q => by
    apply Iso.ext
    let k := (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).1
    have hk : k < L₂.length := (p.equiv ⟨0, zero_lt_length_cons c L₁'⟩).2
    have hk' : k ≤ (L₂.eraseIdx k).length := permHead_le_eraseIdx p
    have hins : insertAt c k (L₂.eraseIdx k) = L₂ := permHead_insertAt_eraseIdx p
    let q₀ : PermHom (insertAt c k (L₂.eraseIdx k)) L₃ := (PermHom.eqToHom hins).comp q
    have hq₀ : (ofPerm q₀).hom = eqToHom (congrArg ofList hins) ≫ (ofPerm q).hom :=
      (ofPerm_eqToHom_comp hins q).symm
    have hcomm := insertIso_comp_ofPerm (M := L₂.eraseIdx k) (L₃ := L₃) c k hk' q₀
    rw [Iso.trans_hom, ofPerm_cons_hom c L₁' L₃ (p.comp q), ofPerm_cons_hom c L₁' L₂ p]
    simp only [Category.assoc]
    rw [← hq₀, hcomm]
    slice_rhs 2 3 => rw [← whiskerLeft_comp, ← Iso.trans_hom, ← ofPerm_comp]
    let j_q₀ := (q₀.equiv ⟨k, by rw [length_insertAt hk']; omega⟩).1
    let j_pq := ((p.comp q).equiv ⟨0, zero_lt_length_cons c L₁'⟩).1
    have hj_eq : j_q₀ = j_pq := by
      dsimp only [j_q₀, j_pq, q₀]
      rw [eqToHom_comp_equiv_val hins q]
      exact (congrArg (fun i : Fin L₂.length ↦ (q.equiv i : ℕ)) (Fin.ext rfl)).trans
        (congrArg Fin.val (PermHom.comp_equiv_apply p q ⟨0, zero_lt_length_cons c L₁'⟩)).symm
    have hM₂ : (insertAt c k (L₂.eraseIdx k)).eraseIdx k = L₂.eraseIdx k :=
      List.eraseIdx_insertIdx_self c
    have hpq_comp : (eraseHeadPerm p).comp
          ((PermHom.eqToHom hM₂.symm).comp
            (eraseAtPerm k (by rw [length_insertAt hk']; omega) q₀)) =
        (eraseHeadPerm (p.comp q)).comp
          (PermHom.eqToHom (congrArg L₃.eraseIdx hj_eq.symm)) := by
      apply PermHom.ext_val; intro x
      simp only [PermHom.comp_equiv_apply, PermHom.eqToHom_equiv_val]
      have h1 := eraseAtPerm_succAbove k (by rw [length_insertAt hk']; omega) q₀
        ((PermHom.eqToHom hM₂.symm).equiv ((eraseHeadPerm p).equiv x))
      have h2 := eraseHeadPerm_val p x
      have h3 := eraseHeadPerm_val (p.comp q) x
      have hRHS : succAboveNat j_pq ((eraseHeadPerm (p.comp q)).equiv x : ℕ) =
          (q.equiv (p.equiv ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩) : ℕ) :=
        h3.trans (congrArg Fin.val (PermHom.comp_equiv_apply p q ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩))
      have hLHS : succAboveNat j_q₀ ((eraseAtPerm k (by rw [length_insertAt hk']; omega) q₀).equiv
            ((PermHom.eqToHom hM₂.symm).equiv ((eraseHeadPerm p).equiv x)) : ℕ) =
          (q.equiv (p.equiv ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩) : ℕ) := by
        rw [h1]
        exact (eqToHom_comp_equiv_val hins q _).trans
          (congrArg Fin.val (congrArg q.equiv (Fin.ext
            ((congrArg (succAboveNat k)
              (PermHom.eqToHom_equiv_val hM₂.symm ((eraseHeadPerm p).equiv x))).trans h2))))
      rw [hj_eq] at hLHS
      exact succAboveNat_inj j_pq (hLHS.trans hRHS.symm)
    have hL : (ofPerm (eraseHeadPerm (p.comp q))).hom ≫
          eqToHom (congrArg ofList (congrArg L₃.eraseIdx hj_eq.symm)) =
        (ofPerm ((eraseHeadPerm (p.comp q)).comp
          (PermHom.eqToHom (congrArg L₃.eraseIdx hj_eq.symm)))).hom :=
      ofPerm_comp_eqToHom _ _
    rw [ofPerm_eq_of_eq hpq_comp, ← hL, whiskerLeft_comp]
    simp only [Category.assoc]
    have hj_pq_le : j_pq ≤ (L₃.eraseIdx j_pq).length := by
      rw [List.length_eraseIdx_of_lt ((p.comp q).equiv ⟨0, zero_lt_length_cons c L₁'⟩).2]
      exact Nat.le_pred_of_lt ((p.comp q).equiv ⟨0, zero_lt_length_cons c L₁'⟩).2
    have hj_q0_le : j_q₀ ≤ (L₃.eraseIdx j_q₀).length := by rw [hj_eq]; exact hj_pq_le
    have hsw := insertIso_congr_idx_list c hj_eq.symm (congrArg L₃.eraseIdx hj_eq.symm)
      hj_pq_le hj_q0_le
    refine congrArg (fun k ↦ eqToHom (ofList_cons c L₁') ≫
      (of c ◁ (ofPerm (eraseHeadPerm (p.comp q))).hom) ≫ k) ?_
    rw [← Category.assoc (of c ◁ _), hsw, Category.assoc, eqToHom_trans]

/-- `ofPerm` is compatible with left whiskering and `appendIso`. -/
theorem ofPerm_whiskerLeft (L : List C) {R₁ R₂ : List C} (q : PermHom R₁ R₂) :
    (ofPerm (PermHom.whiskerLeft L q)).hom =
      (appendIso L R₁).inv ≫ (ofList L ◁ (ofPerm q).hom) ≫ (appendIso L R₂).hom := by
  induction L with
  | nil =>
    have hq : PermHom.whiskerLeft ([] : List C) q = q := by
      apply PermHom.ext_val; intro i
      exact (PermHom.whiskerLeft_val_of_ge [] q i i (by simp)).trans (Nat.zero_add _)
    rw [hq, appendIso_nil_inv R₁, appendIso_nil_hom R₂,
      eqToHom_tensor_left (ofList R₁) (ofList_nil (C := C)).symm,
      eqToHom_tensor_left (ofList R₂) (ofList_nil (C := C))]
    simp only [Category.assoc]
    slice_rhs 2 3 => rw [← whisker_exchange]
    slice_rhs 3 4 => rw [← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight]
    simp
  | cons a L ih =>
    have h0 : ((PermHom.whiskerLeft (a :: L) q).equiv
        ⟨0, zero_lt_length_cons a (L ++ R₁)⟩).1 = 0 :=
      PermHom.whiskerLeft_val_of_lt (a :: L) q ⟨0, zero_lt_length_cons a (L ++ R₁)⟩
        (Nat.zero_lt_succ _)
    have hq : ∀ i : Fin (L ++ R₁).length,
        succAboveNat 0 ((PermHom.whiskerLeft L q).equiv i : ℕ) =
        ((PermHom.whiskerLeft (a :: L) q).equiv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : ℕ) := fun i ↦ by
      rcases Nat.lt_or_ge i.1 L.length with hi | hi
      · rw [PermHom.whiskerLeft_val_of_lt L q i hi,
          PermHom.whiskerLeft_val_of_lt (a :: L) q _ (Nat.succ_lt_succ hi)]
        rfl
      · have hj : i.1 - L.length < R₁.length := by
          have hl := i.2; simp only [List.length_append] at hl; omega
        let j : Fin R₁.length := ⟨i.1 - L.length, hj⟩
        rw [PermHom.whiskerLeft_val_of_ge L q i j (by simp [j]; omega),
          PermHom.whiskerLeft_val_of_ge (a :: L) q _ j (by simp [List.length_cons, j]; omega)]
        simp only [succAboveNat, List.length_cons]; split_ifs <;> omega
    have hL : (ofPerm (PermHom.whiskerLeft (a :: L) q)).hom =
        eqToHom (ofList_cons a (L ++ R₁)) ≫
          (of a ◁ (ofPerm (PermHom.whiskerLeft L q)).hom) ≫
          eqToHom (ofList_cons a (L ++ R₂)).symm := by
      rw [ofPerm_cons_eq (R₂ := L ++ R₂) (PermHom.whiskerLeft (a :: L) q) h0 rfl
        (insertAt_zero a (L ++ R₂)) (Nat.zero_le _) (PermHom.whiskerLeft L q) hq,
        insertIso_eq_of_zero a _ rfl]
      simp only [eqToHom_trans]
    rw [hL, ih, appendIso_cons_inv a L R₁, appendIso_cons_hom a L R₂,
      eqToHom_tensor_left (ofList R₂) (ofList_cons a L),
      eqToHom_tensor_left (ofList R₁) (ofList_cons a L).symm]
    simp only [whiskerLeft_comp, Category.assoc]
    congr 1
    slice_rhs 3 5 => rw [whisker_exchange, ← comp_whiskerRight_assoc, eqToHom_trans, eqToHom_refl,
      id_whiskerRight, Category.id_comp]
    simp only [Category.assoc]
    slice_rhs 3 4 => rw [associator_naturality_right]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

private lemma eraseIdx_append_length (c : C) :
    ∀ (L₂ L₁ : List C), (L₂ ++ c :: L₁).eraseIdx L₂.length = L₂ ++ L₁
  | [], _ => rfl
  | _ :: L₂', L₁ => congrArg (_ :: ·) (eraseIdx_append_length c L₂' L₁)

private lemma insertIdx_append_length (c : C) :
    ∀ (L₂ L₁ : List C), insertAt c L₂.length (L₂ ++ L₁) = L₂ ++ c :: L₁
  | [], _ => rfl
  | _ :: L₂', L₁ => congrArg (_ :: ·) (insertIdx_append_length c L₂' L₁)

private lemma insertIso_append_length (c : C) :
    ∀ (L₂ L₁ : List C),
      (insertIso c (L₂ ++ L₁) L₂.length (by simp)).hom =
        (of c ◁ (appendIso L₂ L₁).inv) ≫ (α_ (of c) (ofList L₂) (ofList L₁)).inv ≫
          ((β_ (of c) (ofList L₂)).hom ▷ ofList L₁) ≫
          (α_ (ofList L₂) (of c) (ofList L₁)).hom ≫
          (ofList L₂ ◁ eqToHom (ofList_cons c L₁).symm) ≫
          (appendIso L₂ (c :: L₁)).hom ≫
          eqToHom (congrArg ofList (insertIdx_append_length c L₂ L₁).symm)
  | [], L₁ => by
    have hfin : (of c ◁ (λ_ (ofList L₁)).inv) ≫ (α_ (of c) (𝟙_ (FS C)) (ofList L₁)).inv ≫
        ((β_ (of c) (𝟙_ (FS C))).hom ▷ ofList L₁) ≫ (α_ (𝟙_ (FS C)) (of c) (ofList L₁)).hom ≫
        (λ_ (of c ⊗ ofList L₁)).hom = 𝟙 (of c ⊗ ofList L₁) := by
      rw [braiding_tensorUnit_right]; monoidal
    have hnil_eq : ofList ([] : List C) = 𝟙_ (FS C) := ofList_nil
    have hk0 : (([] : List C).length : ℕ) = 0 := rfl
    rw [insertIso_eq_of_zero c (by simp) hk0, appendIso_nil_inv L₁, appendIso_nil_hom (c :: L₁),
      eqToHom_tensor_left (ofList L₁) hnil_eq.symm,
      eqToHom_tensor_left (ofList (c :: L₁)) hnil_eq]
    simp only [whiskerLeft_comp, Category.assoc]
    slice_rhs 2 3 => rw [associator_inv_naturality_middle]
    slice_rhs 3 4 => rw [← comp_whiskerRight, braiding_naturality_right, comp_whiskerRight]
    slice_rhs 4 5 => rw [associator_naturality_left]
    slice_rhs 5 6 => rw [← whisker_exchange (eqToHom hnil_eq.symm)
      (eqToHom (ofList_cons c L₁).symm)]
    slice_rhs 6 7 => rw [← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight]
    simp only [Category.id_comp]
    slice_rhs 5 6 => rw [leftUnitor_naturality (eqToHom (ofList_cons c L₁).symm)]
    simp only [Category.assoc] at hfin ⊢
    slice_rhs 1 5 => rw [hfin]
    simp only [Category.assoc, eqToHom_trans]
    erw [Category.id_comp]
  | a :: L₂', L₁ => by
    have ih := insertIso_append_length c L₂' L₁
    have hsuc : (insertIso c (a :: (L₂' ++ L₁)) (L₂'.length + 1) (by simp)).hom =
        (of c ◁ eqToHom (ofList_cons a (L₂' ++ L₁))) ≫
          (α_ (of c) (of a) (ofList (L₂' ++ L₁))).inv ≫
          ((β_ (of c) (of a)).hom ▷ ofList (L₂' ++ L₁)) ≫
          (α_ (of a) (of c) (ofList (L₂' ++ L₁))).hom ≫
          (of a ◁ (insertIso c (L₂' ++ L₁) L₂'.length (by simp)).hom) ≫
          eqToHom ((ofList_cons a (insertAt c L₂'.length (L₂' ++ L₁))).symm.trans
            (congrArg ofList (insertAt_succ_cons c a L₂'.length (L₂' ++ L₁)).symm)) := by
      have hy : ofList (insertAt c (L₂'.length + 1) (a :: (L₂' ++ L₁))) =
          of a ⊗ ofList (insertAt c L₂'.length (L₂' ++ L₁)) :=
        (congrArg ofList (insertAt_succ_cons c a L₂'.length (L₂' ++ L₁))).trans
          (ofList_cons a (insertAt c L₂'.length (L₂' ++ L₁)))
      have h := iso_heq_hom (congrArg (of c ⊗ ·) (ofList_cons a (L₂' ++ L₁))) hy
        (heq_of_eq (insertIso_succ_cons c a (L₂' ++ L₁) L₂'.length (by simp)))
      rw [eqToHom_tensor_right] at h
      simpa only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Category.assoc] using h
    have hbr : (β_ (of c) (of a ⊗ ofList L₂')).hom =
        (α_ (of c) (of a) (ofList L₂')).inv ≫ ((β_ (of c) (of a)).hom ▷ ofList L₂') ≫
          (α_ (of a) (of c) (ofList L₂')).hom ≫ (of a ◁ (β_ (of c) (ofList L₂')).hom) ≫
          (α_ (of a) (ofList L₂') (of c)).inv := by
      have h := congrArg ((α_ (of c) (of a) (ofList L₂')).inv ≫ · ≫
        (α_ (of a) (ofList L₂') (of c)).inv) (hexagon_forward (of c) (of a) (ofList L₂'))
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h
    have hbr_conj : (β_ (of c) (ofList (a :: L₂'))).hom =
        (of c ◁ eqToHom (ofList_cons a L₂')) ≫ (β_ (of c) (of a ⊗ ofList L₂')).hom ≫
          (eqToHom (ofList_cons a L₂').symm ▷ of c) := by
      rw [← Category.assoc, braiding_naturality_right, Category.assoc, ← comp_whiskerRight,
        eqToHom_trans, eqToHom_refl, id_whiskerRight, Category.comp_id]
    have hR_prefix :
        (of c ◁ eqToHom (ofList_cons a (L₂' ++ L₁))) ≫
        (of c ◁ (of a ◁ (appendIso L₂' L₁).inv)) ≫
        (of c ◁ (α_ (of a) (ofList L₂') (ofList L₁)).inv) ≫
        (of c ◁ (eqToHom (ofList_cons a L₂').symm ▷ ofList L₁)) ≫
        (α_ (of c) (ofList (a :: L₂')) (ofList L₁)).inv ≫
        ((of c ◁ eqToHom (ofList_cons a L₂')) ▷ ofList L₁) =
        (of c ◁ eqToHom (ofList_cons a (L₂' ++ L₁))) ≫
        (of c ◁ (of a ◁ (appendIso L₂' L₁).inv)) ≫
        (of c ◁ (α_ (of a) (ofList L₂') (ofList L₁)).inv) ≫
        (α_ (of c) (of a ⊗ ofList L₂') (ofList L₁)).inv := by
      congr 3
      rw [← associator_inv_naturality_middle, ← Category.assoc, ← whiskerLeft_comp,
        ← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight, whiskerLeft_id,
        Category.id_comp]
    have hR_mid :
        ((eqToHom (ofList_cons a L₂').symm ▷ of c) ▷ ofList L₁) ≫
          (α_ (ofList (a :: L₂')) (of c) (ofList L₁)).hom ≫
          (ofList (a :: L₂') ◁ eqToHom (ofList_cons c L₁).symm) ≫
          (eqToHom (ofList_cons a L₂') ▷ ofList (c :: L₁)) =
        (α_ (of a ⊗ ofList L₂') (of c) (ofList L₁)).hom ≫
          ((of a ⊗ ofList L₂') ◁ eqToHom (ofList_cons c L₁).symm) := by
      slice_lhs 3 4 => rw [whisker_exchange (eqToHom (ofList_cons a L₂'))
        (eqToHom (ofList_cons c L₁).symm)]
      slice_lhs 1 2 => rw [associator_naturality_left]
      slice_lhs 2 3 => rw [← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight]
      simp only [Category.id_comp]
    have hm_full :
        (of c ◁ (α_ (of a) (ofList L₂') (ofList L₁)).inv) ≫
          (α_ (of c) (of a ⊗ ofList L₂') (ofList L₁)).inv ≫
          ((α_ (of c) (of a) (ofList L₂')).inv ▷ ofList L₁) ≫
          (((β_ (of c) (of a)).hom ▷ ofList L₂') ▷ ofList L₁) ≫
          ((α_ (of a) (of c) (ofList L₂')).hom ▷ ofList L₁) ≫
          ((of a ◁ (β_ (of c) (ofList L₂')).hom) ▷ ofList L₁) ≫
          ((α_ (of a) (ofList L₂') (of c)).inv ▷ ofList L₁) ≫
          (α_ (of a ⊗ ofList L₂') (of c) (ofList L₁)).hom =
        (α_ (of c) (of a) (ofList L₂' ⊗ ofList L₁)).inv ≫
          ((β_ (of c) (of a)).hom ▷ (ofList L₂' ⊗ ofList L₁)) ≫
          (α_ (of a) (of c) (ofList L₂' ⊗ ofList L₁)).hom ≫
          (of a ◁ (α_ (of c) (ofList L₂') (ofList L₁)).inv) ≫
          (of a ◁ ((β_ (of c) (ofList L₂')).hom ▷ ofList L₁)) ≫
          (of a ◁ (α_ (ofList L₂') (of c) (ofList L₁)).hom) ≫
          (α_ (of a) (ofList L₂') (of c ⊗ ofList L₁)).inv := by
      monoidal
    have h_app_move :
        (of a ◁ (ofList L₂' ◁ eqToHom (ofList_cons c L₁).symm)) ≫
          (of a ◁ (appendIso L₂' (c :: L₁)).hom) =
        (α_ (of a) (ofList L₂') (of c ⊗ ofList L₁)).inv ≫
          ((of a ⊗ ofList L₂') ◁ eqToHom (ofList_cons c L₁).symm) ≫
          (α_ (of a) (ofList L₂') (ofList (c :: L₁))).hom ≫
          (of a ◁ (appendIso L₂' (c :: L₁)).hom) := by
      slice_rhs 1 2 => rw [← associator_inv_naturality_right]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have htail :
        (of a ◁ eqToHom (congrArg ofList (insertIdx_append_length c L₂' L₁).symm)) ≫
          eqToHom ((ofList_cons a (insertAt c L₂'.length (L₂' ++ L₁))).symm.trans
            (congrArg ofList (insertAt_succ_cons c a L₂'.length (L₂' ++ L₁)).symm)) =
        eqToHom (ofList_cons a (L₂' ++ c :: L₁)).symm ≫
          eqToHom (congrArg ofList (insertIdx_append_length c (a :: L₂') L₁).symm) := by
      rw [← eqToHom_tensor_right, eqToHom_trans, eqToHom_trans]
    change (insertIso c (a :: (L₂' ++ L₁)) (L₂'.length + 1) (by simp)).hom = _
    rw [hsuc, ih, appendIso_cons_inv a L₂' L₁, appendIso_cons_hom a L₂' (c :: L₁),
      eqToHom_tensor_left (ofList L₁) (ofList_cons a L₂').symm,
      eqToHom_tensor_left (ofList (c :: L₁)) (ofList_cons a L₂')]
    simp only [whiskerLeft_comp, Category.assoc]
    slice_lhs 4 5 => rw [← associator_naturality_right]
    slice_lhs 3 4 => rw [← whisker_exchange]
    slice_lhs 2 3 => rw [← associator_inv_naturality_right]
    simp only [Category.assoc]
    rw [hbr_conj]
    simp only [comp_whiskerRight, Category.assoc]
    slice_rhs 1 6 => rw [hR_prefix]
    simp only [Category.assoc]
    slice_rhs 6 9 => rw [hR_mid]
    rw [hbr]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 9 10 => rw [h_app_move]
    simp only [Category.assoc]
    slice_rhs 3 10 => rw [hm_full]
    simp only [Category.assoc]
    slice_lhs 13 14 => rw [htail]

/-- `ofPerm` realizes `PermHom.swap` via `appendIso` and the symmetry braiding `β_`. -/
theorem ofPerm_swap (L₁ L₂ : List C) :
    (ofPerm (PermHom.swap L₁ L₂)).hom =
      (appendIso L₁ L₂).inv ≫ (β_ (ofList L₁) (ofList L₂)).hom ≫ (appendIso L₂ L₁).hom := by
  induction L₁ generalizing L₂ with
  | nil =>
    have hsw : PermHom.swap ([] : List C) L₂ = PermHom.eqToHom (List.append_nil L₂).symm := by
      apply PermHom.ext_val; intro i
      rw [PermHom.swap_val_of_ge [] L₂ i (Nat.zero_le _), PermHom.eqToHom_equiv_val]; simp
    rw [ofPerm_eq_of_eq hsw, ofPerm_eqToHom, eqToIso.hom, appendIso_nil_inv, appendIso_nil_right,
      eqToHom_tensor_left (ofList L₂) (ofList_nil (C := C)).symm]
    simp only [Category.assoc]
    slice_rhs 2 3 => rw [braiding_naturality_left]
    slice_rhs 3 4 => rw [← whiskerLeft_comp, eqToHom_trans, eqToHom_refl, whiskerLeft_id]
    simp only [Category.id_comp]
    slice_rhs 2 3 => rw [braiding_tensorUnit_left]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  | cons c L₁' ih =>
    have h0 : ((PermHom.swap (c :: L₁') L₂).equiv
        ⟨0, zero_lt_length_cons c (L₁' ++ L₂)⟩).1 = L₂.length :=
      PermHom.swap_val_of_lt (c :: L₁') L₂ ⟨0, zero_lt_length_cons c (L₁' ++ L₂)⟩
        (Nat.zero_lt_succ _)
    have hq : ∀ i : Fin (L₁' ++ L₂).length,
        succAboveNat L₂.length ((PermHom.swap L₁' L₂).equiv i : ℕ) =
        ((PermHom.swap (c :: L₁') L₂).equiv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : ℕ) := fun i ↦ by
      rcases Nat.lt_or_ge i.1 L₁'.length with hi | hi
      · rw [PermHom.swap_val_of_lt L₁' L₂ i hi,
          PermHom.swap_val_of_lt (c :: L₁') L₂ _ (Nat.succ_lt_succ hi)]
        dsimp only [succAboveNat]; split_ifs <;> omega
      · have hl := i.2
        rw [PermHom.swap_val_of_ge L₁' L₂ i hi,
          PermHom.swap_val_of_ge (c :: L₁') L₂ _ (Nat.succ_le_succ hi)]
        simp only [List.length_cons, List.length_append] at hl ⊢
        dsimp only [succAboveNat]; split_ifs <;> omega
    have hL : (ofPerm (PermHom.swap (c :: L₁') L₂)).hom =
        eqToHom (ofList_cons c (L₁' ++ L₂)) ≫
          (of c ◁ (ofPerm (PermHom.swap L₁' L₂)).hom) ≫
          (insertIso c (L₂ ++ L₁') L₂.length (by simp)).hom ≫
          eqToHom (congrArg ofList (insertIdx_append_length c L₂ L₁')) :=
      ofPerm_cons_eq (R₂ := L₂ ++ L₁') (PermHom.swap (c :: L₁') L₂) h0
        (eraseIdx_append_length c L₂ L₁') (insertIdx_append_length c L₂ L₁') (by simp)
        (PermHom.swap L₁' L₂) hq
    have hbr : (β_ (ofList (c :: L₁')) (ofList L₂)).hom =
        (eqToHom (ofList_cons c L₁') ▷ ofList L₂) ≫
          (β_ (of c ⊗ ofList L₁') (ofList L₂)).hom ≫
          (ofList L₂ ◁ eqToHom (ofList_cons c L₁').symm) := by
      rw [← Category.assoc, braiding_naturality_left, Category.assoc, ← whiskerLeft_comp,
        eqToHom_trans, eqToHom_refl, whiskerLeft_id, Category.comp_id]
    have hbr2 : (β_ (of c ⊗ ofList L₁') (ofList L₂)).hom =
        (α_ (of c) (ofList L₁') (ofList L₂)).hom ≫
          (of c ◁ (β_ (ofList L₁') (ofList L₂)).hom) ≫
          (α_ (of c) (ofList L₂) (ofList L₁')).inv ≫
          ((β_ (of c) (ofList L₂)).hom ▷ ofList L₁') ≫
          (α_ (ofList L₂) (of c) (ofList L₁')).hom := by
      have h := congrArg ((α_ (of c) (ofList L₁') (ofList L₂)).hom ≫ · ≫
        (α_ (ofList L₂) (of c) (ofList L₁')).hom) (hexagon_reverse (of c) (ofList L₁') (ofList L₂))
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h
    rw [hL, ih L₂, insertIso_append_length c L₂ L₁', appendIso_cons_inv c L₁' L₂, hbr, hbr2,
      eqToHom_tensor_left (ofList L₂) (ofList_cons c L₁').symm]
    simp only [whiskerLeft_comp, Category.assoc]
    slice_lhs 4 5 => rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
    simp only [Category.id_comp]
    slice_lhs 9 10 => rw [eqToHom_trans, eqToHom_refl]
    simp only [Category.comp_id]
    slice_rhs 4 5 => rw [← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight]
    simp only [Category.id_comp]
    slice_rhs 3 4 => rw [Iso.inv_hom_id]
    simp only [Category.id_comp, Category.assoc]

/-- `ofPerm` is compatible with right whiskering and `appendIso`. -/
theorem ofPerm_whiskerRight {L₁ L₂ : List C} (p : PermHom L₁ L₂) (R : List C) :
    (ofPerm (PermHom.whiskerRight p R)).hom =
      (appendIso L₁ R).inv ≫ ((ofPerm p).hom ▷ ofList R) ≫ (appendIso L₂ R).hom := by
  have hdec : PermHom.whiskerRight p R =
      (PermHom.swap L₁ R).comp ((PermHom.whiskerLeft R p).comp (PermHom.swap R L₂)) := by
    apply PermHom.ext_val; intro i
    simp only [PermHom.comp_equiv_apply]
    rcases Nat.lt_or_ge i.1 L₁.length with h₁ | h₁
    · have hs : ((PermHom.swap L₁ R).equiv i : ℕ) = R.length + i.1 :=
        PermHom.swap_val_of_lt L₁ R i h₁
      let j : Fin L₁.length := ⟨i.1, h₁⟩
      have hw : ((PermHom.whiskerLeft R p).equiv
          ⟨R.length + j.1, by simp [List.length_append, j]; omega⟩ : ℕ) =
          R.length + (p.equiv j : ℕ) := PermHom.whiskerLeft_val_of_ge R p _ j rfl
      rw [PermHom.whiskerRight_val_of_lt p R i j rfl]
      have hsw : ((PermHom.swap L₁ R).equiv i) =
          ⟨R.length + j.1, by simp [List.length_append, j]; omega⟩ := Fin.ext hs
      rw [PermHom.swap_val_of_ge R L₂ _ (by rw [hsw, hw]; omega), hsw, hw]; omega
    · have hi : i.1 - L₁.length < R.length := by
        have hlen := i.2; simp only [List.length_append] at hlen; omega
      let j : Fin R.length := ⟨i.1 - L₁.length, hi⟩
      have hs : ((PermHom.swap L₁ R).equiv i : ℕ) = j.1 := PermHom.swap_val_of_ge L₁ R i h₁
      have hw : ((PermHom.whiskerLeft R p).equiv ((PermHom.swap L₁ R).equiv i) : ℕ) = j.1 :=
        (PermHom.whiskerLeft_val_of_lt R p _ (by rw [hs]; exact j.2)).trans hs
      rw [PermHom.whiskerRight_val_of_ge p R i j (by simp [j]; omega),
        PermHom.swap_val_of_lt R L₂ _ (by rw [hw]; exact j.2), hw]
  rw [hdec, ofPerm_comp, Iso.trans_hom, ofPerm_comp, Iso.trans_hom, ofPerm_swap L₁ R,
    ofPerm_whiskerLeft R p, ofPerm_swap R L₂]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hb : (β_ (ofList L₁) (ofList R)).hom ≫ (ofList R ◁ (ofPerm p).hom) ≫
      (β_ (ofList R) (ofList L₂)).hom = ((ofPerm p).hom ▷ ofList R) := by
    rw [← braiding_naturality_left_assoc]; simp
  slice_lhs 2 4 => rw [hb]

/-- Canonical symmetric isomorphism `X ≅ Y` induced by `p : PermHom (toList X) (toList Y)`. -/
def isoOfPerm {X Y : FS C} (p : PermHom (toList X) (toList Y)) : X ≅ Y :=
  normIso X ≪≫ ofPerm p ≪≫ (normIso Y).symm

/-- Definitional formula for `isoOfPerm`. -/
theorem isoOfPerm_def {X Y : FS C} (p : PermHom (toList X) (toList Y)) :
    isoOfPerm p = normIso X ≪≫ ofPerm p ≪≫ (normIso Y).symm := by
  conv_lhs => unfold isoOfPerm

end PermutationRealization

section Coherence

variable {C : Type u}

private lemma isoOfPerm_eqToHom_hom {X Y : FS C} (f : X ⟶ Y) {hl : toList X = toList Y}
    (hperm : toPerm f = PermHom.eqToHom hl)
    (hnat : f ≫ (normIso Y).hom = (normIso X).hom ≫ eqToHom (congrArg ofList hl)) :
    f = (isoOfPerm (toPerm f)).hom := by
  rw [isoOfPerm_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    ofPerm_eq_of_eq hperm, ofPerm_eqToHom, eqToIso.hom,
    ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma isoOfPerm_eqToHom_inv {X Y : FS C} (e : X ≅ Y) {hl : toList Y = toList X}
    (hperm : toPerm e.inv = PermHom.eqToHom hl)
    (hnat : e.hom ≫ (normIso Y).hom = (normIso X).hom ≫ eqToHom (congrArg ofList hl.symm)) :
    e.inv = (isoOfPerm (toPerm e.inv)).hom := by
  have hnat_inv : e.inv ≫ (normIso X).hom = (normIso Y).hom ≫ eqToHom (congrArg ofList hl) := by
    have h := congrArg (fun k ↦ e.inv ≫ k ≫ eqToHom (congrArg ofList hl)) hnat
    simp only [Category.assoc] at h
    rw [eqToHom_trans, eqToHom_refl, Category.comp_id, ← Category.assoc e.inv e.hom,
      Iso.inv_hom_id, Category.id_comp] at h
    exact h.symm
  exact isoOfPerm_eqToHom_hom e.inv hperm hnat_inv

private lemma normIso_tensor_hom (X Y : FS C) :
    (normIso (X ⊗ Y)).hom =
      ((normIso X).hom ⊗ₘ (normIso Y).hom) ≫ (appendIso (toList X) (toList Y)).hom ≫
        eqToHom (congrArg ofList (toList_tensor X Y).symm) := by
  simpa only [eqToHom_refl, Category.id_comp, Iso.trans_hom, tensorIso_hom, Category.assoc] using
    iso_heq_hom rfl (congrArg ofList (toList_tensor X Y)) (heq_of_eq (normIso_tensor X Y))

private lemma normIso_tensor_inv (X Y : FS C) :
    (normIso (X ⊗ Y)).inv =
      eqToHom (congrArg ofList (toList_tensor X Y)) ≫ (appendIso (toList X) (toList Y)).inv ≫
        ((normIso X).inv ⊗ₘ (normIso Y).inv) := by
  simpa only [eqToHom_refl, Category.comp_id, Iso.trans_inv, tensorIso_inv, Category.assoc] using
    iso_heq_inv rfl (congrArg ofList (toList_tensor X Y)) (heq_of_eq (normIso_tensor X Y))

private lemma hom_eq_isoOfPerm_toPerm {X Y : FS C} (f : X ⟶ Y) :
    f = (isoOfPerm (toPerm f)).hom := by
  induction f using Hom.inductionOn with
  | id X => simp [isoOfPerm_def]
  | α_hom X Y Z =>
    exact isoOfPerm_eqToHom_hom (α_ X Y Z).hom (toPerm_α_hom X Y Z) (normIso_α_hom X Y Z)
  | α_inv X Y Z =>
    exact isoOfPerm_eqToHom_inv (α_ X Y Z) (toPerm_α_inv X Y Z) (normIso_α_hom X Y Z)
  | l_hom X => exact isoOfPerm_eqToHom_hom (λ_ X).hom (toPerm_l_hom X) (normIso_l_hom X)
  | l_inv X => exact isoOfPerm_eqToHom_inv (λ_ X) (toPerm_l_inv X) (normIso_l_hom X)
  | ρ_hom X => exact isoOfPerm_eqToHom_hom (ρ_ X).hom (toPerm_ρ_hom X) (normIso_ρ_hom X)
  | ρ_inv X => exact isoOfPerm_eqToHom_inv (ρ_ X) (toPerm_ρ_inv X) (normIso_ρ_hom X)
  | β_hom X Y =>
    rw [isoOfPerm_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
    have hswap := ofPerm_cast_lists (toList_tensor X Y) (toList_tensor Y X)
      (toPerm (β_ X Y).hom) (PermHom.swap (toList X) (toList Y))
      (fun i ↦ by rw [toPerm_β_hom]; rfl)
    rw [hswap, ofPerm_swap, normIso_tensor_hom X Y, normIso_tensor_inv Y X]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    slice_rhs 2 3 => rw [Iso.hom_inv_id]
    simp only [Category.id_comp, Category.assoc]
    slice_rhs 3 4 => rw [Iso.hom_inv_id]
    simp only [Category.id_comp]
    slice_rhs 1 2 => rw [braiding_naturality]
    simp [MonoidalCategory.tensorHom_comp_tensorHom]
  | comp f g ihf ihg =>
    rw [isoOfPerm_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
      ofPerm_eq_of_eq (toPerm_comp f g), ofPerm_comp, Iso.trans_hom]
    conv_lhs => rw [ihf, ihg]
    simp [isoOfPerm_def, Category.assoc]
  | whiskerLeft X f ih =>
    have hih : (normIso _).hom ≫ (ofPerm (toPerm f)).hom ≫ (normIso _).inv = f := by
      simpa only [isoOfPerm_def, Iso.trans_hom, Iso.symm_hom, Category.assoc] using ih.symm
    rw [isoOfPerm_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
    have hwl := ofPerm_cast_lists (toList_tensor X _) (toList_tensor X _)
      (toPerm (X ◁ f)) (PermHom.whiskerLeft (toList X) (toPerm f))
      (fun i ↦ by rw [toPerm_whiskerLeft]; rfl)
    rw [hwl, ofPerm_whiskerLeft, normIso_tensor_hom X _, normIso_tensor_inv X _]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    slice_rhs 2 3 => rw [Iso.hom_inv_id]
    simp only [Category.id_comp, Category.assoc]
    slice_rhs 3 4 => rw [Iso.hom_inv_id]
    simp only [Category.id_comp]
    rw [← id_tensorHom (ofList (toList X)),
      ← Category.assoc ((normIso X).hom ⊗ₘ (normIso _).hom),
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
      MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.assoc (normIso _).hom,
      hih, id_tensorHom]
  | whiskerRight f Y ih =>
    have hih : (normIso _).hom ≫ (ofPerm (toPerm f)).hom ≫ (normIso _).inv = f := by
      simpa only [isoOfPerm_def, Iso.trans_hom, Iso.symm_hom, Category.assoc] using ih.symm
    rw [isoOfPerm_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
    have hwr := ofPerm_cast_lists (toList_tensor _ Y) (toList_tensor _ Y)
      (toPerm (f ▷ Y)) (PermHom.whiskerRight (toPerm f) (toList Y))
      (fun i ↦ by rw [toPerm_whiskerRight]; rfl)
    rw [hwr, ofPerm_whiskerRight, normIso_tensor_hom _ Y, normIso_tensor_inv _ Y]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    slice_rhs 2 3 => rw [Iso.hom_inv_id]
    simp only [Category.id_comp, Category.assoc]
    slice_rhs 3 4 => rw [Iso.hom_inv_id]
    simp only [Category.id_comp]
    rw [← tensorHom_id (ofPerm (toPerm f)).hom (ofList (toList Y)),
      ← Category.assoc ((normIso _).hom ⊗ₘ (normIso Y).hom),
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
      MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.assoc (normIso _).hom,
      hih, tensorHom_id]

/-- **Mac Lane's Symmetric Coherence Theorem**: parallel morphisms in
`FreeSymmetricMonoidalCategory C` are equal if they induce the same underlying generator-preserving
permutation `toPerm`. -/
theorem toPerm_faithful {X Y : FS C} {f g : X ⟶ Y} (h : toPerm f = toPerm g) : f = g :=
  (hom_eq_isoOfPerm_toPerm f).trans
    ((congrArg (fun p ↦ (isoOfPerm p).hom) h).trans (hom_eq_isoOfPerm_toPerm g).symm)

/-- Parallel morphisms in `FreeSymmetricMonoidalCategory C` are equal if and only if their induced
permutations `toPerm` are equal. -/
theorem toPerm_eq_iff {X Y : FS C} (f g : X ⟶ Y) : toPerm f = toPerm g ↔ f = g :=
  ⟨toPerm_faithful, fun h ↦ congrArg toPerm h⟩

/-- When the flattened generator list `(toList X)` has no duplicates, `Hom X Y` is a
`Subsingleton`. -/
theorem subsingleton_hom_of_nodup {X Y : FS C} (hX : (toList X).Nodup) :
    Subsingleton (X ⟶ Y) where
  allEq f g := by
    apply toPerm_faithful; apply PermHom.ext_val; intro i
    let p := toPerm f; let q := toPerm g
    have hp : (toList X)[(p.equiv.symm (q.equiv i) : ℕ)]'(p.equiv.symm (q.equiv i)).2 =
        (toList X)[i.1]'i.2 := by
      have h1 := p.map_get (p.equiv.symm (q.equiv i)); have h2 := q.map_get i
      simp only [Fin.getElem_fin, Equiv.apply_symm_apply] at h1 h2
      exact h1.symm.trans h2
    exact congrArg Fin.val
      ((p.equiv.symm_apply_eq.mp (List.nodup_iff_injective_getElem.mp hX hp)).symm)

/-- When `(toList X).Nodup` holds, every morphism `f : X ⟶ Y` agrees with `(isoOfPerm p).hom`
for any generator-preserving permutation `p : PermHom (toList X) (toList Y)`. -/
theorem isoOfPerm_hom_eq_of_nodup {X Y : FS C} (hX : (toList X).Nodup)
    (p : PermHom (toList X) (toList Y)) (f : X ⟶ Y) : f = (isoOfPerm p).hom :=
  (subsingleton_hom_of_nodup hX).elim f (isoOfPerm p).hom

/-- Universal projection coherence: parallel morphisms in `FreeSymmetricMonoidalCategory C` with
the same `toPerm` map to equal morphisms in any symmetric monoidal category `D`. -/
theorem project_map_eq_of_toPerm_eq {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [SymmetricCategory D] (φ : C → D) {X Y : FS C} {f g : X ⟶ Y} (h : toPerm f = toPerm g) :
    (project φ).map f = (project φ).map g :=
  congrArg (project φ).map (toPerm_faithful h)

/-- When `(toList X).Nodup` holds, any two parallel morphisms `f g : X ⟶ Y` map to equal
morphisms under `(project φ).map` in any symmetric monoidal category `D`. -/
theorem project_map_eq_of_nodup {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [SymmetricCategory D] (φ : C → D) {X Y : FS C} (hX : (toList X).Nodup) (f g : X ⟶ Y) :
    (project φ).map f = (project φ).map g :=
  congrArg (project φ).map ((subsingleton_hom_of_nodup hX).elim f g)

/-- Non-thinness sharpness witness: `FreeSymmetricMonoidalCategory Bool` is not thin, since the
braiding on `of true ⊗ of true` is distinct from the identity morphism. -/
theorem braiding_of_true_ne_id :
    (β_ (of true) (of true)).hom ≠ 𝟙 (of true ⊗ of true) := by
  intro h
  have h0 : 0 < (toList (of true ⊗ of true)).length := by simp [toList_tensor, toList_of]
  have hp := congrArg (fun k ↦ ((toPerm k).equiv ⟨0, h0⟩ : ℕ)) h
  have hL : ((toPerm (β_ (of true) (of true)).hom).equiv ⟨0, h0⟩ : ℕ) = 1 := by
    rw [toPerm_β_hom]
    exact PermHom.swap_val_of_lt [true] [true] ⟨0, by simp⟩ (by simp)
  have hR : ((toPerm (𝟙 (of true ⊗ of true))).equiv ⟨0, h0⟩ : ℕ) = 0 := by
    rw [toPerm_id, PermHom.id_equiv_apply]
  omega

end Coherence

end FreeSymmetricMonoidalCategory

end CategoryTheory
