/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Plactic.Knuth
public import PaperLib.Combinatorics.Young.TransposeInsert
public import PaperLib.RepresentationTheory.Crystal.RowInsertion
public import TauCeti.Combinatorics.Young.RSK
public import Mathlib.Data.Fin.Rev
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import TauCeti.Combinatorics.Young.Schensted.Symmetry

/-!
# Antitone Reversal, Evacuation, and RSK Symmetries

Develops antitone Knuth invariance (`RobinsonSchensted.KnuthEquiv.map_antitone`), monotone word
functoriality and antitone shape transposition (`rowLens_robinsonSchensted_map`,
`rowLens_robinsonSchensted_reverse_map`), Schützenberger evacuation
(`TauCeti.StandardYoungTableau.evacuation`), and the `Fin.revPerm` symmetries of `TauCeti.rsk`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, CUP (1999), A1.2.10--A1.2.11;
  B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203 (2001), Sections 3.7--3.9;
  W. Fulton, *Young Tableaux*, CUP (1997), Sections 1.2 and 4.1.
-/

public section

namespace RobinsonSchensted

open List Plactic TauCeti

/-! ### Antitone Knuth invariance and shape transposition -/

/-- Mapping a strictly antitone function preserves Knuth equivalence on duplicate-free words. -/
theorem KnuthEquiv.map_antitone {α β : Type*} [LinearOrder α] [LinearOrder β] (φ : α → β)
    {u v : List α} (hnd : u.Nodup) (hφ : ∀ x ∈ u, ∀ y ∈ u, x < y → φ y < φ x)
    (h : KnuthEquiv u v) : KnuthEquiv (u.map φ) (v.map φ) := by
  suffices key : ∀ x y : List α, Relation.EqvGen KnuthStep x y → x.Nodup →
      (∀ a ∈ x, ∀ b ∈ x, a < b → φ b < φ a) → KnuthEquiv (x.map φ) (y.map φ) from
    key u v ((knuthEquiv_def u v).mp h) hnd hφ
  intro x y hxy hnx hxφ
  induction hxy with
  | refl _ => exact knuthEquiv_refl _
  | symm _ _ hab ih =>
    have hp := Plactic.KnuthEquiv.perm ((knuthEquiv_def _ _).mpr hab)
    exact (ih (hp.symm.nodup_iff.mp hnx)
      fun a ha b hb => hxφ a (hp.subset ha) b (hp.subset hb)).symm
  | trans _ _ _ hab _ ih₁ ih₂ =>
    have hp := Plactic.KnuthEquiv.perm ((knuthEquiv_def _ _).mpr hab)
    exact (ih₁ hnx hxφ).trans (ih₂ (hp.nodup_iff.mp hnx)
      fun a ha b hb => hxφ a (hp.symm.subset ha) b (hp.symm.subset hb))
  | rel _ _ hstep =>
    have hnd3 : ∀ {p l q : List α}, (p ++ l ++ q).Nodup → l.Nodup :=
      fun h => (List.nodup_append.mp (List.nodup_append.mp h).1).2.1
    cases hstep with
    | acb_cab p q hab hbc =>
      simpa [List.append_assoc] using (KnuthStep.acb_cab (p.map φ) (q.map φ)
        (hxφ _ (by simp) _ (by simp) hbc).le
        (hxφ _ (by simp) _ (by simp) (lt_of_le_of_ne hab fun e => by
          have := hnd3 hnx; simp [e] at this))).knuthEquiv.symm
    | bac_bca p q hab hbc =>
      simpa [List.append_assoc] using (KnuthStep.bac_bca (p.map φ) (q.map φ)
        (hxφ _ (by simp) _ (by simp) (lt_of_le_of_ne hbc fun e => by
          have := hnd3 hnx; simp [e] at this))
        (hxφ _ (by simp) _ (by simp) hab).le).knuthEquiv.symm

private theorem rowBump_map {α β : Type*} [LinearOrder α] [LinearOrder β] (f : α → β)
    (x : α) (row : List α) (hf : ∀ a ∈ x :: row, ∀ b ∈ x :: row, a < b → f a < f b) :
    (rowBump (f x) (row.map f)).1 = (rowBump x row).1.map f ∧
      (rowBump (f x) (row.map f)).2 = (rowBump x row).2.map f := by
  induction row with
  | nil => simp
  | cons b bs ih =>
    by_cases hxb : x < b
    · rw [List.map_cons, rowBump_cons_of_lt _ (hf x List.mem_cons_self b (by simp) hxb),
        rowBump_cons_of_lt _ hxb]; simp
    · have hbx := not_lt.mp hxb
      have hfbx : f b ≤ f x := hbx.lt_or_eq.elim
        (fun h => (hf b (by simp) x List.mem_cons_self h).le) (· ▸ le_rfl)
      obtain ⟨ih1, ih2⟩ := ih fun a ha c hc => hf a (by rcases List.mem_cons.mp ha with rfl | h <;>
        simp [*]) c (by rcases List.mem_cons.mp hc with rfl | h <;> simp [*])
      rw [List.map_cons, rowBump_cons_of_le _ hfbx, rowBump_cons_of_le _ hbx, ih1, ih2]
      exact ⟨rfl, rfl⟩

private theorem rowInsert_map {α β : Type*} [LinearOrder α] [LinearOrder β] (f : α → β)
    (x : α) (T : List (List α))
    (hf : ∀ a ∈ x :: T.flatten, ∀ b ∈ x :: T.flatten, a < b → f a < f b) :
    rowInsert (f x) (T.map (List.map f)) = (rowInsert x T).map (List.map f) := by
  induction T generalizing x with
  | nil => simp
  | cons r rs ih =>
    have hf1 : ∀ a ∈ x :: r, ∀ b ∈ x :: r, a < b → f a < f b := fun a ha b hb =>
      hf a (by rcases List.mem_cons.mp ha with rfl | h <;> simp [*])
        b (by rcases List.mem_cons.mp hb with rfl | h <;> simp [*])
    obtain ⟨hb1, hb2⟩ := rowBump_map f x r hf1
    cases hopt : (rowBump x r).2 with
    | none =>
      rw [List.map_cons, rowInsert_cons_of_eq_none _ (by simp [hb2, hopt]),
        rowInsert_cons_of_eq_none _ hopt, hb1, List.map_cons]
    | some y =>
      have hy_mem : y ∈ r := mem_of_rowBump_snd_eq_some hopt
      rw [List.map_cons, rowInsert_cons_of_eq_some _ (show (rowBump (f x) (r.map f)).2 =
          some (f y) by rw [hb2, hopt]; rfl), rowInsert_cons_of_eq_some _ hopt, hb1, List.map_cons]
      exact congrArg _ (ih y fun a ha b hb => hf a (by rcases List.mem_cons.mp ha with rfl | h <;>
        simp [*]) b (by rcases List.mem_cons.mp hb with rfl | h <;> simp [*]))

/-- Applying a strictly monotone function to the letters of a word commutes with building its
Robinson--Schensted insertion tableau. -/
theorem robinsonSchensted_fst_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (u : List α) (f : α → β) (hf : ∀ x ∈ u, ∀ y ∈ u, x < y → f x < f y) :
    (robinsonSchensted (u.map f)).1 = (robinsonSchensted u).1.map (List.map f) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u x ih =>
    have hperm := flatten_robinsonSchensted_fst_perm u
    rw [List.map_append, List.map_singleton, robinsonSchensted_append_singleton,
      robinsonSchensted_append_singleton, ih fun a ha b hb => hf a (by simp [ha]) b (by simp [hb])]
    exact rowInsert_map f x _ fun a ha b hb => hf a
      ((List.mem_cons.mp ha).elim (fun h => h ▸ by simp) (fun h => by simp [hperm.subset h])) b
      ((List.mem_cons.mp hb).elim (fun h => h ▸ by simp) (fun h => by simp [hperm.subset h]))

private theorem map_length_transposeRows {α : Type*} [Preorder α] {P : List (List α)}
    (hP : P.IsTableauRows) :
    (transposeRows P).map List.length = (List.range ((P.map List.length).headD 0)).map fun j =>
      (P.map List.length).countP (fun l => decide (j < l)) := by
  have hhd : (P.headD []).length = (P.map List.length).headD 0 := by cases P <;> simp
  refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range,
    length_transposeRows hP, hhd]) fun j hj1 _ => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [← List.getD_eq_getElem _ [] (by simpa using hj1),
    length_getD_transposeRows hP, List.countP_map]; rfl

private theorem ofFn_revPerm_mul_inv {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    List.ofFn ⇑((Fin.revPerm * τ : Equiv.Perm (Fin m))⁻¹) = (List.ofFn ⇑τ⁻¹).reverse :=
  List.ext_getElem (by simp) fun i _ _ => by
    simp only [List.getElem_ofFn, mul_inv_rev, Equiv.Perm.mul_apply, List.getElem_reverse,
      List.length_ofFn]; congr 1; ext; simp [Fin.revPerm_apply, Fin.rev]; omega

private theorem rsk_revPerm_mul_rowLens {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    ((robinsonSchensted ((List.ofFn ⇑τ).map Fin.rev)).1).map List.length =
      (transposeRows (robinsonSchensted (List.ofFn ⇑τ)).1).map List.length := by
  have h1 : (List.ofFn ⇑τ).map Fin.rev = List.ofFn ⇑(Fin.revPerm * τ : Equiv.Perm (Fin m)) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [h1, ← Equiv.Perm.rowLens_ofPartition_rsk_apply,
    ← congrArg Sigma.fst (Equiv.Perm.rsk_inv (Fin.revPerm * τ)),
    Equiv.Perm.rowLens_ofPartition_rsk_apply, ofFn_revPerm_mul_inv τ,
    robinsonSchensted_reverse_fst (List.nodup_ofFn.mpr τ⁻¹.injective),
    map_length_transposeRows (isTableauRows_robinsonSchensted_fst _),
    map_length_transposeRows (isTableauRows_robinsonSchensted_fst _),
    ← Equiv.Perm.rowLens_ofPartition_rsk_apply τ⁻¹, congrArg Sigma.fst (Equiv.Perm.rsk_inv τ),
    Equiv.Perm.rowLens_ofPartition_rsk_apply τ]

/-- Applying a strictly antitone map to a duplicate-free word transposes the shape of its
Robinson--Schensted insertion tableau. -/
theorem rowLens_robinsonSchensted_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} (hw : w.Nodup) (φ : α → β) (hφ : ∀ x ∈ w, ∀ y ∈ w, x < y → φ y < φ x) :
    ((robinsonSchensted (w.map φ)).1).map List.length =
      (transposeRows (robinsonSchensted w).1).map List.length := by
  set m := w.toFinset.card
  let e : Fin m ≃o w.toFinset := w.toFinset.orderIsoOfFin rfl
  let f : Fin m → α := fun i => (e i).1
  let u : List (Fin m) := w.attach.map fun x => e.symm ⟨x.1, List.mem_toFinset.mpr x.2⟩
  have hu_map : u.map f = w := by simp [u, f, List.map_map, Function.comp_def]
  have hu_mem : ∀ i : Fin m, i ∈ u := fun i =>
    List.mem_map.mpr ⟨⟨(e i).1, List.mem_toFinset.mp (e i).2⟩, List.mem_attach _ _, by simp⟩
  obtain ⟨τ, hτ⟩ := (TauCeti.permutationWordEquiv m).surjective ⟨u,
    (List.subperm_of_subset (List.nodup_finRange m) fun i _ => hu_mem i).perm_of_length_le
      (by simp [u, m, List.toFinset_card_of_nodup hw]) |>.symm⟩
  have hu_ofFn : List.ofFn ⇑τ = u := by
    simpa [TauCeti.permutationWordEquiv_apply_coe] using congrArg Subtype.val hτ
  have hw_eq : w = (List.ofFn ⇑τ).map f := by rw [hu_ofFn, hu_map]
  have hL : (robinsonSchensted (w.map φ)).1.map List.length =
      (robinsonSchensted ((List.ofFn ⇑τ).map Fin.rev)).1.map List.length := by
    rw [show w.map φ = ((List.ofFn ⇑τ).map Fin.rev).map fun i => φ (f i.rev) by
        rw [hw_eq, List.map_map, List.map_map]; simp [Function.comp_def],
      robinsonSchensted_fst_map _ _ fun x _ y _ hxy => hφ (f y.rev)
        (hu_map ▸ List.mem_map_of_mem (hu_ofFn ▸ hu_mem y.rev)) (f x.rev)
        (hu_map ▸ List.mem_map_of_mem (hu_ofFn ▸ hu_mem x.rev))
        (e.strictMono (Fin.rev_strictAnti hxy)), List.map_map]; simp [Function.comp_def]
  have hR1 : (robinsonSchensted w).1 = (robinsonSchensted (List.ofFn ⇑τ)).1.map (List.map f) := by
    conv_lhs => rw [hw_eq]
    exact robinsonSchensted_fst_map _ f fun x _ y _ hxy => e.strictMono hxy
  rw [hL, rsk_revPerm_mul_rowLens τ, hR1, transposeRows_map, List.map_map]; simp [Function.comp_def]

/-- Reversing a duplicate-free word and applying a strictly antitone map preserves the row lengths
of the Robinson--Schensted insertion tableau. -/
theorem rowLens_robinsonSchensted_reverse_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} (hw : w.Nodup) (φ : α → β) (hφ : ∀ x ∈ w, ∀ y ∈ w, x < y → φ y < φ x) :
    ((robinsonSchensted (w.reverse.map φ)).1).map List.length =
      (robinsonSchensted w).1.map List.length := by
  rw [rowLens_robinsonSchensted_map (List.nodup_reverse.mpr hw) φ
      (fun x hx y hy => hφ x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)),
    robinsonSchensted_reverse_fst hw, transposeRows_transposeRows
      (isTableauRows_robinsonSchensted_fst w)
      ((flatten_robinsonSchensted_fst_perm w).nodup_iff.mpr hw)]

end RobinsonSchensted

/-! ### Evacuation and RSK `Fin.revPerm` symmetries -/

private theorem rowsReadingWord_perm {α : Type*} (P : List (List α)) :
    (TauCeti.rowsReadingWord P).Perm P.flatten := by
  induction P with | nil => simp | cons r rs ih =>
    rw [TauCeti.rowsReadingWord_cons, List.flatten_cons]; exact (List.reverse_perm r).append ih

private theorem rowsReadingWord_map {α β : Type*} (f : α → β) (P : List (List α)) :
    TauCeti.rowsReadingWord (P.map (List.map f)) = (TauCeti.rowsReadingWord P).map f := by
  induction P with | nil => simp | cons _ _ ih => simp [TauCeti.rowsReadingWord_cons, ih]

private theorem rowsReadingWord_eq_reverse_rowReadingWord {α : Type*} (P : List (List α)) :
    TauCeti.rowsReadingWord P = (Plactic.rowReadingWord P).reverse := by
  induction P with
  | nil => simp
  | cons r rs ih => simp [Plactic.rowReadingWord_cons, ih]

private theorem robinsonSchensted_fst_rowsReadingWord {α : Type*} [LinearOrder α]
    {P : List (List α)} (hP : P.IsTableauRows) (hnd : P.flatten.Nodup) :
    (TauCeti.robinsonSchensted (TauCeti.rowsReadingWord P)).1 =
      RobinsonSchensted.transposeRows P := by
  rw [rowsReadingWord_eq_reverse_rowReadingWord, ← Plactic.insertionTableau_def]
  exact Plactic.insertionTableau_reverse_rowReadingWord hP hnd

private theorem knuthEquiv_reverse_rowsReadingWord {α : Type*} [LinearOrder α] (w : List α) :
    Plactic.KnuthEquiv w
      (TauCeti.rowsReadingWord (TauCeti.robinsonSchensted w).1).reverse := by
  rw [rowsReadingWord_eq_reverse_rowReadingWord, List.reverse_reverse,
    ← Plactic.insertionTableau_def]
  exact Plactic.knuthEquiv_rowReadingWord_insertionTableau w

private theorem isTableauRows_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) {T : List (List α)} (hT : T.IsTableauRows) :
    (T.map (List.map f)).IsTableauRows :=
  ⟨by simp [hT.nil_notMem], fun _ hr => by
    obtain ⟨_, hrow, rfl⟩ := List.mem_map.mp hr
    exact List.sortedLE_iff_pairwise.mpr
      ((hT.sortedLE _ hrow).pairwise.map f fun _ _ h => hf.monotone h),
    List.isChain_map_of_isChain (List.map f) (fun _ _ hab => ⟨by simpa using hab.length_le,
      fun j hu hl => by simpa using hf (hab.getElem_lt j (by simpa using hu) (by simpa using hl))⟩)
      hT.isChain⟩

private theorem map_sub_nodup_of_lt {n : ℕ} {l : List ℕ} (hnd : l.Nodup)
    (hlt : ∀ k ∈ l, k < n) : (l.map fun k => n - 1 - k).Nodup :=
  hnd.map_on fun a ha b hb _ => by have := hlt a ha; have := hlt b hb; omega

namespace TauCeti.StandardYoungTableau

open List Plactic RobinsonSchensted YoungDiagram

private theorem flatten_map_val_nodup {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    (T.toRows.map (List.map Fin.val)).flatten.Nodup := by
  rw [← List.map_flatten]
  exact (T.flatten_toRows_perm.map Fin.val).nodup_iff.mpr
    ((List.nodup_finRange μ.card).map Fin.val_injective)

/-- Transposing a standard Young tableau transposes its `ℕ`-valued row lists. -/
theorem map_val_toRows_transpose {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.transpose.toRows.map (List.map Fin.val) =
      transposeRows (T.toRows.map (List.map Fin.val)) := by
  have hT0 := isTableauRows_map_of_strictMono Fin.val_strictMono T.isTableauRows_toRows
  refine eq_of_getElem?_getD_eq
    (isTableauRows_map_of_strictMono Fin.val_strictMono T.transpose.isTableauRows_toRows)
    (isTableauRows_transposeRows hT0 T.flatten_map_val_nodup) fun j i => ?_
  rw [getElem?_getD_transposeRows hT0 i j]
  by_cases hc : (i, j) ∈ μ
  · have hct : (j, i) ∈ μ.transpose := YoungDiagram.mem_transpose.mpr hc
    rw [List.getD_eq_getElem _ _ (by simpa using μ.transpose.lt_colLen_zero_of_mem hct),
      List.getD_eq_getElem _ _ (by simpa using μ.lt_colLen_zero_of_mem hc)]
    simp [YoungDiagram.mem_iff_lt_colLen.mp hc, YoungDiagram.mem_iff_lt_rowLen.mp hc]
  · have hnone : ∀ {ν : YoungDiagram} (S : StandardYoungTableau ν) (r c : ℕ), (r, c) ∉ ν →
        ((S.toRows.map (List.map Fin.val)).getD r [])[c]? = none := fun S r c hrc => by
      rw [List.getElem?_eq_none_iff]
      by_cases hr : r < S.toRows.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map, List.length_map,
          getElem_toRows, List.length_ofFn]
        exact not_lt.mp fun hc' => hrc (YoungDiagram.mem_iff_lt_rowLen.mpr hc')
      · rw [List.getD_eq_default _ _ (by simpa using hr)]; simp
    exact (hnone T.transpose j i (fun h => hc (YoungDiagram.mem_transpose.mp h))).trans
      (hnone T i j hc).symm

private theorem evacuation_props {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    let w := (rowsReadingWord T.toRows).map Fin.rev
    (robinsonSchensted w).1.IsTableauRows ∧ (robinsonSchensted w).1.map List.length = μ.rowLens ∧
      (robinsonSchensted w).1.flatten.Perm (finRange μ.card) := by
  have hndT : T.toRows.flatten.Nodup := T.flatten_toRows_perm.nodup_iff.mpr (nodup_finRange _)
  have hnd : (rowsReadingWord T.toRows).Nodup := (rowsReadingWord_perm T.toRows).nodup_iff.mpr hndT
  refine ⟨isTableauRows_robinsonSchensted_fst _, ?_,
    (flatten_robinsonSchensted_fst_perm _).trans ?_⟩
  · rw [rowLens_robinsonSchensted_map hnd Fin.rev (fun _ _ _ _ h => Fin.rev_strictAnti h),
      robinsonSchensted_fst_rowsReadingWord T.isTableauRows_toRows hndT,
      transposeRows_transposeRows T.isTableauRows_toRows hndT, T.map_length_toRows]
  · refine (List.Perm.map Fin.rev ((rowsReadingWord_perm T.toRows).trans
      T.flatten_toRows_perm)).trans (List.perm_iff_count.mpr fun x => ?_)
    conv_lhs => rw [← Fin.rev_rev x]
    rw [List.count_map_of_injective _ _ Fin.rev_injective, List.count_finRange, List.count_finRange]

/-- **Schützenberger evacuation** on standard Young tableaux, defined via Robinson--Schensted
insertion of the order-reversed reading word. -/
noncomputable def evacuation {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    StandardYoungTableau μ :=
  (rowsEquiv μ).symm ⟨(robinsonSchensted ((rowsReadingWord T.toRows).map Fin.rev)).1,
    evacuation_props T⟩

/-- The row list of `T.evacuation` is the insertion tableau of
`(rowsReadingWord T.toRows).map Fin.rev`. -/
@[simp]
theorem toRows_evacuation {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.evacuation.toRows = (robinsonSchensted ((rowsReadingWord T.toRows).map Fin.rev)).1 :=
  toRows_rowsEquiv_symm ⟨_, evacuation_props T⟩

private theorem map_val_toRows_evacuation {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {m : ℕ} (hm : μ.card = m) :
    T.evacuation.toRows.map (List.map Fin.val) = (robinsonSchensted
      ((rowsReadingWord (T.toRows.map (List.map Fin.val))).map fun k => m - 1 - k)).1 := by
  subst hm; rw [toRows_evacuation, ← robinsonSchensted_fst_map _ Fin.val
      (fun _ _ _ _ h => Fin.val_strictMono h), rowsReadingWord_map, List.map_map, List.map_map]
  exact congrArg (fun w => (robinsonSchensted w).1)
    (List.map_congr_left fun z _ => by simp [Fin.val_rev]; omega)

/-- Evacuation commutes with tableau transposition. -/
theorem evacuation_transpose {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.transpose.evacuation = T.evacuation.transpose := by
  apply toRows_injective
  refine List.map_injective_iff.mpr (List.map_injective_iff.mpr Fin.val_injective) ?_
  let φ : ℕ → ℕ := fun k => μ.card - 1 - k
  have hP0_tab := isTableauRows_map_of_strictMono Fin.val_strictMono T.isTableauRows_toRows
  have ht_nd : (transposeRows (T.toRows.map (List.map Fin.val))).flatten.Nodup :=
    (flatten_transposeRows_perm _).nodup_iff.mpr T.flatten_map_val_nodup
  have h_knuth : KnuthEquiv (rowsReadingWord (transposeRows (T.toRows.map (List.map Fin.val))))
      (rowsReadingWord (T.toRows.map (List.map Fin.val))).reverse := by
    have h := knuthEquiv_reverse_rowsReadingWord
      (rowsReadingWord (transposeRows (T.toRows.map (List.map Fin.val))))
    rwa [robinsonSchensted_fst_rowsReadingWord
        (isTableauRows_transposeRows hP0_tab T.flatten_map_val_nodup) ht_nd,
      transposeRows_transposeRows hP0_tab T.flatten_map_val_nodup] at h
  have h_lt : ∀ k ∈ rowsReadingWord (T.toRows.map (List.map Fin.val)), k < μ.card := fun k hk => by
    have hk' := (rowsReadingWord_perm _).subset hk
    rw [← List.map_flatten] at hk'; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hk'; exact z.isLt
  have hnd_φ := map_sub_nodup_of_lt ((rowsReadingWord_perm _).nodup_iff.mpr T.flatten_map_val_nodup)
    h_lt
  rw [map_val_toRows_evacuation _ μ.card_transpose, map_val_toRows_transpose,
    map_val_toRows_transpose, map_val_toRows_evacuation _ rfl,
    ← robinsonSchensted_reverse_fst hnd_φ, ← List.map_reverse]
  exact knuthEquiv_imp_insertionTableau_eq (RobinsonSchensted.KnuthEquiv.map_antitone φ
    ((rowsReadingWord_perm _).nodup_iff.mpr ht_nd) (fun a _ b hb _ => by
      have := h_lt b ((rowsReadingWord_perm _).symm.subset
        ((flatten_transposeRows_perm _).subset ((rowsReadingWord_perm _).subset hb)))
      simp only [φ]; omega) h_knuth)

/-- Evacuation is an involution on standard Young tableaux. -/
theorem evacuation_evacuation {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.evacuation.evacuation = T := by
  apply toRows_injective
  have hndT : T.toRows.flatten.Nodup := T.flatten_toRows_perm.nodup_iff.mpr (nodup_finRange _)
  have hnd : (rowsReadingWord T.toRows).Nodup := (rowsReadingWord_perm T.toRows).nodup_iff.mpr hndT
  have h_knuth : KnuthEquiv ((rowsReadingWord T.toRows).map Fin.rev)
      (rowsReadingWord T.evacuation.toRows).reverse := by
    rw [toRows_evacuation]; exact knuthEquiv_reverse_rowsReadingWord _
  have hnd_e : ((rowsReadingWord T.evacuation.toRows).map Fin.rev).Nodup :=
    (((rowsReadingWord_perm T.evacuation.toRows).trans
      T.evacuation.flatten_toRows_perm).map Fin.rev).nodup_iff.mpr
        ((List.nodup_finRange _).map Fin.rev_injective)
  have h1 := congrArg transposeRows (by
    simpa only [insertionTableau_def] using knuthEquiv_imp_insertionTableau_eq
      (RobinsonSchensted.KnuthEquiv.map_antitone Fin.rev (hnd.map Fin.rev_injective)
        (fun _ _ _ _ h => Fin.rev_strictAnti h) h_knuth))
  rw [show (((rowsReadingWord T.toRows).map Fin.rev).map Fin.rev) = rowsReadingWord T.toRows by
      simp [List.map_map, Function.comp_def],
    robinsonSchensted_fst_rowsReadingWord T.isTableauRows_toRows hndT,
    transposeRows_transposeRows T.isTableauRows_toRows hndT, List.map_reverse,
    robinsonSchensted_reverse_fst hnd_e, transposeRows_transposeRows
      (isTableauRows_robinsonSchensted_fst _)
      ((flatten_robinsonSchensted_fst_perm _).nodup_iff.mpr hnd_e), ← toRows_evacuation] at h1
  exact h1.symm

end TauCeti.StandardYoungTableau

namespace Equiv.Perm

open List Plactic RobinsonSchensted TauCeti TauCeti.StandardYoungTableau

/-- Multiplying a permutation on the left by `Fin.revPerm` conjugates the RSK shape, evacuates and
transposes the insertion tableau, and transposes the recording tableau. -/
theorem rsk_revPerm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (rsk n (Fin.revPerm * σ)).1 = (rsk n σ).1.conjugate ∧
    (rsk n (Fin.revPerm * σ)).2.1.toRows.map (List.map Fin.val) =
      (rsk n σ).2.1.evacuation.transpose.toRows.map (List.map Fin.val) ∧
    (rsk n (Fin.revPerm * σ)).2.2.toRows.map (List.map Fin.val) =
      (rsk n σ).2.2.transpose.toRows.map (List.map Fin.val) := by
  have hnd_σ : (List.ofFn ⇑σ).Nodup := List.nodup_ofFn.mpr σ.injective
  have hP : (rsk n (Fin.revPerm * σ)).2.1.toRows.map (List.map Fin.val) =
      (rsk n σ).2.1.evacuation.transpose.toRows.map (List.map Fin.val) := by
    let φ : Fin n → ℕ := fun x => n - 1 - x.val
    have hnd_rs : ((robinsonSchensted (List.ofFn ⇑σ)).1.map (List.map Fin.val)).flatten.Nodup := by
      rw [← List.map_flatten]
      exact ((flatten_robinsonSchensted_fst_perm _).nodup_iff.mpr hnd_σ).map Fin.val_injective
    have hnd_ψ := map_sub_nodup_of_lt ((rowsReadingWord_perm _).nodup_iff.mpr hnd_rs)
      fun t ht => by
        have ht' := (rowsReadingWord_perm _).subset ht; rw [← List.map_flatten] at ht'
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht'; exact x.isLt
    have hL : (rsk n (Fin.revPerm * σ)).2.1.toRows.map (List.map Fin.val) =
        (robinsonSchensted ((List.ofFn ⇑σ).map φ)).1 := by
      rw [map_val_toRows_rsk_apply, ← robinsonSchensted_fst_map _ Fin.val
        (fun _ _ _ _ h => Fin.val_strictMono h)]
      exact congrArg (fun w => (robinsonSchensted w).1) (List.ext_getElem (by simp) fun i _ _ => by
        simp [Fin.revPerm_apply, Fin.val_rev, φ]; omega)
    have hR : (rsk n σ).2.1.evacuation.transpose.toRows.map (List.map Fin.val) = (robinsonSchensted
        ((rowsReadingWord (robinsonSchensted (List.ofFn ⇑σ)).1).reverse.map φ)).1 := by
      rw [map_val_toRows_transpose, map_val_toRows_evacuation _ (YoungDiagram.card_ofPartition _),
        map_val_toRows_rsk_apply σ, ← robinsonSchensted_reverse_fst hnd_ψ, List.map_reverse,
        rowsReadingWord_map, List.map_map]; rfl
    rw [hL, hR]
    exact knuthEquiv_imp_insertionTableau_eq (RobinsonSchensted.KnuthEquiv.map_antitone φ hnd_σ
      (fun x _ y _ h => by simp only [φ]; omega) (knuthEquiv_reverse_rowsReadingWord _))
  have hQ : (rsk n (Fin.revPerm * σ)).2.2.toRows.map (List.map Fin.val) =
      (rsk n σ).2.2.transpose.toRows.map (List.map Fin.val) := by
    have hinvL :=
      congrArg (fun x => x.2.1.toRows.map (List.map Fin.val)) (rsk_inv (Fin.revPerm * σ))
    have hinvR := congrArg (fun x => x.2.1.toRows.map (List.map Fin.val)) (rsk_inv σ)
    rw [← hinvL, map_val_toRows_rsk_apply, ofFn_revPerm_mul_inv σ,
      robinsonSchensted_reverse_fst (List.nodup_ofFn.mpr σ⁻¹.injective), ← transposeRows_map,
      ← map_val_toRows_rsk_apply σ⁻¹, hinvR, map_val_toRows_transpose]
  refine ⟨YoungDiagram.ofPartition_injective (YoungDiagram.equivListRowLens.injective
    (Subtype.ext ?_)), hP, hQ⟩
  have h1 := congrArg (List.map List.length) hQ
  simp only [List.map_map, Function.comp_def, List.length_map, map_length_toRows] at h1
  simpa [YoungDiagram.ofPartition_conjugate] using h1

/-- Multiplying a permutation on the right by `Fin.revPerm` conjugates the RSK shape, transposes
the insertion tableau, and evacuates and transposes the recording tableau. -/
theorem rsk_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (rsk n (σ * Fin.revPerm)).1 = (rsk n σ).1.conjugate ∧
    (rsk n (σ * Fin.revPerm)).2.1.toRows.map (List.map Fin.val) =
      (rsk n σ).2.1.transpose.toRows.map (List.map Fin.val) ∧
    (rsk n (σ * Fin.revPerm)).2.2.toRows.map (List.map Fin.val) =
      (rsk n σ).2.2.evacuation.transpose.toRows.map (List.map Fin.val) := by
  have hinv_perm : (σ * Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm * σ⁻¹ := by
    rw [mul_inv_rev]; congr 1
  obtain ⟨h1, h2, h3⟩ := rsk_revPerm_mul σ⁻¹
  have hL := rsk_inv (σ * Fin.revPerm); rw [hinv_perm] at hL; have hR := rsk_inv σ
  refine ⟨by rw [← congrArg Sigma.fst hL, ← congrArg Sigma.fst hR]; exact h1, ?_, ?_⟩
  · rw [← congrArg (fun x => x.2.2.toRows.map (List.map Fin.val)) hL, h3,
      map_val_toRows_transpose, congrArg (fun x => x.2.2.toRows.map (List.map Fin.val)) hR,
      map_val_toRows_transpose]
  · rw [← congrArg (fun x => x.2.1.toRows.map (List.map Fin.val)) hL, h2,
      map_val_toRows_transpose, map_val_toRows_transpose,
      map_val_toRows_evacuation _ (YoungDiagram.card_ofPartition _),
      map_val_toRows_evacuation _ (YoungDiagram.card_ofPartition _),
      congrArg (fun x => x.2.1.toRows.map (List.map Fin.val)) hR]

/-- Conjugating a permutation by `Fin.revPerm` preserves the RSK shape and evacuates both
tableaux. -/
theorem rsk_revPerm_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rsk n (Fin.revPerm * σ * Fin.revPerm) =
      ⟨(rsk n σ).1, (rsk n σ).2.1.evacuation, (rsk n σ).2.2.evacuation⟩ := by
  obtain ⟨h1a, h2a, h3a⟩ := rsk_mul_revPerm (Fin.revPerm * σ)
  obtain ⟨h1b, h2b, h3b⟩ := rsk_revPerm_mul σ
  have hμ : (rsk n (Fin.revPerm * σ * Fin.revPerm)).1 = (rsk n σ).1 := by
    rw [h1a, h1b, Nat.Partition.conjugate_conjugate]
  have hP : (rsk n (Fin.revPerm * σ * Fin.revPerm)).2.1.toRows.map (List.map Fin.val) =
      (rsk n σ).2.1.evacuation.toRows.map (List.map Fin.val) := by
    rw [h2a, map_val_toRows_transpose, h2b, map_val_toRows_transpose, transposeRows_transposeRows
      (isTableauRows_map_of_strictMono Fin.val_strictMono
        (rsk n σ).2.1.evacuation.isTableauRows_toRows)
      (rsk n σ).2.1.evacuation.flatten_map_val_nodup]
  have hQ : (rsk n (Fin.revPerm * σ * Fin.revPerm)).2.2.toRows.map (List.map Fin.val) =
      (rsk n σ).2.2.evacuation.toRows.map (List.map Fin.val) := by
    have hcs : (YoungDiagram.ofPartition (rsk n (Fin.revPerm * σ)).1).card =
        (YoungDiagram.ofPartition (rsk n σ).1).transpose.card := by
      rw [YoungDiagram.card_ofPartition, YoungDiagram.card_transpose, YoungDiagram.card_ofPartition]
    rw [h3a, map_val_toRows_transpose, map_val_toRows_evacuation _ hcs, h3b,
      ← map_val_toRows_evacuation _ rfl,
      congrArg (fun S ↦ S.toRows.map (List.map Fin.val)) (evacuation_transpose (rsk n σ).2.2),
      map_val_toRows_transpose,
      transposeRows_transposeRows (isTableauRows_map_of_strictMono Fin.val_strictMono
        (rsk n σ).2.2.evacuation.isTableauRows_toRows)
        (rsk n σ).2.2.evacuation.flatten_map_val_nodup]
  rcases hLHS : rsk n (Fin.revPerm * σ * Fin.revPerm) with ⟨μ₁, P₁, Q₁⟩
  rcases hRHS : rsk n σ with ⟨μ₂, P₂, Q₂⟩
  rw [hLHS] at hμ hP hQ; rw [hRHS] at hμ hP hQ; dsimp only at hμ hP hQ; subst hμ
  have hinj : Function.Injective (List.map (List.map Fin.val) :
      List (List (Fin (YoungDiagram.ofPartition μ₁).card)) → List (List ℕ)) :=
    List.map_injective_iff.mpr (List.map_injective_iff.mpr Fin.val_injective)
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using
    Prod.ext (toRows_injective (hinj hP)) (toRows_injective (hinj hQ))

end Equiv.Perm
