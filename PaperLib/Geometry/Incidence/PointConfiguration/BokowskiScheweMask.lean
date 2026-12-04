/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.List.LexOrder
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweTypes

import PaperLib.Combinatorics.Permutation.ListPerm

/-!
# Witnessed Stage-2 (`M`-Tuple) Enumeration for `(16_4)` and `(17_4)`

Given a canonical `E`-type (`em = emOfHlist M E hlist`, `E = 3` for `n = 16`, `E = 4` for `n = 17`),
this module implements the witnessed DFS checker `checkAllM` enumerating lexicographically minimal
missing-point patterns `pm : Fin M → Fin 16` modulo `Aut(E) × S_4` and block-preserving point
permutations. Taking a `radixValBE 16`-minimal representative in the `(πM, σE, σF)`-orbit of any
`DecompGood` configuration with `List.ofFn d.em = em`, `exists_canonM` proves under standard Lean
axioms that it survives all constraints and witnessed prunes, hence belongs to `canonMs`.

## Main definitions

- `PaperLib.PointConfiguration.isAutE`, `PaperLib.PointConfiguration.pickBucket`,
  `PaperLib.PointConfiguration.applyAutFull`: `E`-type automorphism check and bucketed action.
- `PaperLib.PointConfiguration.subsOfPop`, `PaperLib.PointConfiguration.rgStep`,
  `PaperLib.PointConfiguration.s4Step`, `PaperLib.PointConfiguration.deadLineHitMask`,
  `PaperLib.PointConfiguration.deadLhMask`, `PaperLib.PointConfiguration.buildEmInfo`,
  `PaperLib.PointConfiguration.updLineHitMask`, `PaperLib.PointConfiguration.updLh`,
  `PaperLib.PointConfiguration.permsE`: restricted-growth and bitmask filters.
- `PaperLib.PointConfiguration.checkMLeaf`, `PaperLib.PointConfiguration.checkAfterH`,
  `PaperLib.PointConfiguration.checkMSubs`, `PaperLib.PointConfiguration.checkMLoop`,
  `PaperLib.PointConfiguration.checkAllM`, `PaperLib.PointConfiguration.MStateMatch`:
  witnessed DFS checker and prefix state invariant.

## Main results

- `PaperLib.PointConfiguration.perm_zip_applyAutFull`,
  `PaperLib.PointConfiguration.exists_relabel_applyAutFull`,
  `PaperLib.PointConfiguration.take_applyAutFull`: orbit action and prefix invariance laws.
- `PaperLib.PointConfiguration.mStateMatch_step`,
  `PaperLib.PointConfiguration.checkMLoop_mem_of_min`,
  `PaperLib.PointConfiguration.exists_min_pm`, `PaperLib.PointConfiguration.exists_canonM`:
  step invariants and Stage-2 completeness reducing `DecompGood` to `canonMs`.

## References

- J. Bokowski and L. Schewe, *There are no realizable `15_4`- and `16_4`-configurations*,
  Rev. Roumaine Math. Pures Appl. **50** (2005), 483–493.
- J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations `(n_4)`*,
  Computational Geometry **46** (2013), 532–540, DOI `10.1016/j.comgeo.2011.11.001`.
-/

namespace PaperLib.PointConfiguration

open PaperLib.Data.List (listLexLt listLexLt_of_take listLexLt_of_first_diff radixValBE
  listLexLt_iff_radixValBE_lt)
open PaperLib.Combinatorics.Permutation (equivPerm_of_list_perm_ofFn)

/-! ### 1. Automorphism Action on `pm` Lists -/

/-- Check whether `lp` is a permutation of `0..E-1` preserving the multiset `em`. -/
@[expose] public def isAutE (E : ℕ) (em lp : List ℕ) : Bool :=
  isPermOf E lp && (sortNatList (em.map (permMask E lp)) == sortNatList em)

/-- Sorted list of mapped `pm` values landing in `em`-bucket `v`. -/
@[expose] public def pickBucket (v : ℕ) (pairs : List (ℕ × ℕ)) : List ℕ :=
  sortNatList ((pairs.filter fun x ↦ x.1 == v).map Prod.snd)

/-- Auxiliary walk building `applyAutFull` by indexing into each sorted `em`-bucket. -/
@[expose] public def applyAutGo (pairs : List (ℕ × ℕ)) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | e :: rest, seen =>
    (pickBucket e pairs).getD (seen.count e) 0 :: applyAutGo pairs rest (e :: seen)

/-- Apply `(lp, fp)` to `(em, pm)` and sort `pm` ascending within each equal-`em` block. -/
@[expose] public def applyAutFull (E : ℕ) (em lp fp pm : List ℕ) : List ℕ :=
  let pairs := (em.zip pm).map fun x ↦ (permMask E lp x.1, permMask 4 fp x.2)
  applyAutGo pairs em []

private lemma applyAutGo_length (pairs : List (ℕ × ℕ)) :
    ∀ (es seen : List ℕ), (applyAutGo pairs es seen).length = es.length
  | [], _ => rfl
  | _ :: rest, seen => by simp [applyAutGo, applyAutGo_length pairs rest]

/-- Length preservation of `applyAutFull`. -/
public theorem applyAutFull_length (E : ℕ) (em lp fp pm : List ℕ) :
    (applyAutFull E em lp fp pm).length = em.length :=
  applyAutGo_length _ em []

/-- Bucket `v` of `es.zip (applyAutGo pairs es seen)` gives the `seen.count v` slice. -/
private lemma filter_zip_applyAutGo (pairs : List (ℕ × ℕ)) (v : ℕ) :
    ∀ (es seen : List ℕ),
      seen.count v + es.count v ≤ (pickBucket v pairs).length →
      ((es.zip (applyAutGo pairs es seen)).filter fun x ↦ x.1 == v).map Prod.snd =
      ((pickBucket v pairs).drop (seen.count v)).take (es.count v)
  | [], _, _ => by simp [applyAutGo]
  | e :: rest, seen, hle => by
    simp only [applyAutGo, List.zip_cons_cons, List.filter_cons]
    by_cases hev : e = v
    · subst hev
      have hlt : seen.count e < (pickBucket e pairs).length := by
        simp only [List.count_cons_self] at hle; omega
      have ih := filter_zip_applyAutGo pairs e rest (e :: seen) (by
        simp only [List.count_cons_self] at hle ⊢; omega)
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, ih, List.count_cons_self]
      rw [list_getD_eq_getElem _ _ hlt, List.drop_eq_getElem_cons hlt, List.take_succ_cons]
    · have hcnt : (e :: seen).count v = seen.count v := List.count_cons_of_ne hev
      have hcnt2 : (e :: rest).count v = rest.count v := List.count_cons_of_ne hev
      simp only [beq_false_of_ne hev, Bool.false_eq_true, ↓reduceIte, hcnt2, ← hcnt]
      exact filter_zip_applyAutGo pairs v rest (e :: seen) (by rw [hcnt]; rwa [hcnt2] at hle)

/-- `em.zip (applyAutFull E em lp fp pm)` permutes mapped `(em, pm)` when `isAutE E em lp`. -/
public theorem perm_zip_applyAutFull {E : ℕ} {em lp fp pm : List ℕ}
    (hlen : em.length = pm.length) (haut : isAutE E em lp = true) :
    ((em.zip pm).map fun x ↦ (permMask E lp x.1, permMask 4 fp x.2)).Perm
      (em.zip (applyAutFull E em lp fp pm)) := by
  set pairs := (em.zip pm).map fun x ↦ (permMask E lp x.1, permMask 4 fp x.2)
  have haut' : sortNatList (em.map (permMask E lp)) = sortNatList em := by
    simp only [isAutE, Bool.and_eq_true, beq_iff_eq] at haut; exact haut.2
  have hperm_em : (em.map (permMask E lp)).Perm em :=
    (sortNatList_perm _).symm.trans (haut' ▸ sortNatList_perm em)
  have hpairs_fst : pairs.map Prod.fst = em.map (permMask E lp) := by
    simp only [pairs, List.map_map]
    rw [show (Prod.fst ∘ fun x : ℕ × ℕ ↦ (permMask E lp x.1, permMask 4 fp x.2)) =
        (permMask E lp ∘ Prod.fst) from rfl, ← List.map_map, List.map_fst_zip (le_of_eq hlen)]
  have hbuck_len : ∀ v : ℕ, (pickBucket v pairs).length = em.count v := fun v ↦ by
    rw [pickBucket, (sortNatList_perm _).length_eq, List.length_map,
      ← List.countP_eq_length_filter, ← hperm_em.count_eq, ← hpairs_fst, List.count_eq_countP]
    simp only [pairs, List.countP_map]; rfl
  refine List.perm_iff_count.mpr fun ⟨v, w⟩ ↦ ?_
  have hcnt_filter : ∀ (L : List (ℕ × ℕ)),
      L.count (v, w) = ((L.filter fun x ↦ x.1 == v).map Prod.snd).count w := fun L ↦ by
    induction L with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨a, b⟩
      by_cases h1 : a = v <;> by_cases h2 : b = w <;> simp [h1, h2, ih]
  rw [hcnt_filter pairs, hcnt_filter (em.zip (applyAutFull E em lp fp pm))]
  have hflt := filter_zip_applyAutGo pairs v em [] (by simp [hbuck_len v])
  simp only [List.count_nil, List.drop_zero, ← hbuck_len v, List.take_length] at hflt
  rw [show applyAutFull E em lp fp pm = applyAutGo pairs em [] from rfl, hflt]
  exact (sortNatList_perm _).symm.count_eq w

/-- Applying `(lp, fp)` via `applyAutFull` corresponds to an actual `Decomp.relabel`
preserving `em` and producing `applyAutFull E em lp fp (List.ofFn d.pm)`. -/
public theorem exists_relabel_applyAutFull {M E : ℕ} {d : Decomp M E}
    {em lp fp : List ℕ} (hem : List.ofFn d.em = em)
    (haut : isAutE E em lp = true) (hfp : isPermOf 4 fp = true) :
    ∃ (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E)) (σF : Equiv.Perm (Fin 4)),
      let d' := d.relabel πM σE σF (fun _ ↦ Equiv.refl _)
      List.ofFn d'.em = em ∧
      List.ofFn d'.pm = applyAutFull E em lp fp (List.ofFn d.pm) := by
  have hlp : isPermOf E lp = true := by
    simp only [isAutE, Bool.and_eq_true] at haut; exact haut.1
  let σE := permOfList lp hlp
  let σF := permOfList fp hfp
  have hperm := perm_zip_applyAutFull (by rw [← hem]; simp : em.length = (List.ofFn d.pm).length)
    haut (fp := fp)
  set f : Fin M → ℕ × ℕ := fun q ↦ (permMask E lp (d.em q), permMask 4 fp (d.pm q))
  have hof : List.ofFn f =
      ((em.zip (List.ofFn d.pm)).map fun x ↦ (permMask E lp x.1, permMask 4 fp x.2)) := by
    rw [← hem]; refine List.ext_getElem (by simp) fun i _ _ ↦ by simp [f]
  rw [← hof] at hperm
  obtain ⟨πM, hπM⟩ := equivPerm_of_list_perm_ofFn hperm
  refine ⟨πM, σE, σF, ?_, ?_⟩
  · refine List.ext_getElem (by rw [← hem]; simp) fun i hi₁ _ ↦ ?_
    have hq := congrArg Prod.fst (hπM ⟨i, by simpa using hi₁⟩)
    simp only [f, List.getElem_zip, List.getElem_ofFn, Decomp.relabel_em] at hq ⊢
    rw [← permMask_eq_permBits lp hlp (d.em_lt _)]; exact hq
  · refine List.ext_getElem (by rw [applyAutFull_length, ← hem]; simp) fun i hi₁ _ ↦ ?_
    have hq := congrArg Prod.snd (hπM ⟨i, by simpa using hi₁⟩)
    simp only [f, List.getElem_zip, List.getElem_ofFn, Decomp.relabel_pm] at hq ⊢
    rw [← permMask_eq_permBits fp hfp (d.pm_lt _)]; exact hq

private lemma permBits_refl (n x : ℕ) (hx : x < 2 ^ n) :
    permBits n (Equiv.refl (Fin n)) x = x := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < n
  · exact testBit_permBits n (Equiv.refl _) x ⟨b, hb⟩
  · have hle : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (permBits_lt n _ _) hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle)]

private lemma permBits_trans (n : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin n)) (x : ℕ) :
    permBits n (σ₁.trans σ₂) x = permBits n σ₂ (permBits n σ₁ x) := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < n
  · rw [testBit_permBits n _ _ ⟨b, hb⟩, testBit_permBits n _ _ ⟨b, hb⟩,
      testBit_permBits n _ _ (σ₂.symm ⟨b, hb⟩)]; rfl
  · have hle : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (permBits_lt n _ _) hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (permBits_lt n _ _) hle)]

/-- If `em.take H` has `pop4 ≥ 2` and `em.drop H` has `pop4 < 2`, then the first `H` entries of
`applyAutFull E em lp fp pm` equal `applyAutFull E (em.take H) lp fp (pm.take H)`. -/
public theorem take_applyAutFull {E H : ℕ} {em lp fp pm : List ℕ}
    (hH : H ≤ em.length) (hlen : em.length = pm.length)
    (hlp : isPermOf E lp = true)
    (hhi : ∀ x ∈ em.take H, 2 ≤ pop4 x) (hlo : ∀ x ∈ em.drop H, pop4 x < 2)
    (he_lt : ∀ x ∈ em, x < 2 ^ E) (hE : E ≤ 4) :
    (applyAutFull E em lp fp pm).take H =
      applyAutFull E (em.take H) lp fp (pm.take H) := by
  let σE := permOfList lp hlp
  have hpop_pres : ∀ x < 2 ^ E, pop4 (permMask E lp x) = pop4 x := fun x hx ↦ by
    rw [permMask_eq_permBits lp hlp hx, pop4_eq_card hE (permBits_lt E σE x), pop4_eq_card hE hx]
    refine Finset.card_bij (fun i _ ↦ σE.symm i)
      (fun i hi ↦ by simpa [testBit_permBits] using hi)
      (fun _ _ _ _ h ↦ σE.symm.injective h)
      (fun i hi ↦ ⟨σE i, by simpa [testBit_permBits] using hi, Equiv.symm_apply_apply _ _⟩)
  set pairsFull := (em.zip pm).map fun x ↦ (permMask E lp x.1, permMask 4 fp x.2)
  set pairsPref :=
    ((em.take H).zip (pm.take H)).map fun x ↦ (permMask E lp x.1, permMask 4 fp x.2)
  have hsplit : em.zip pm = (em.take H).zip (pm.take H) ++ (em.drop H).zip (pm.drop H) := by
    refine List.ext_getElem (by
      simp only [List.length_zip, hlen, min_self, List.length_append, List.length_take,
        List.length_drop]; omega) fun i hi₁ _ ↦ ?_
    have hi_em : i < em.length := by simp only [List.length_zip, hlen, min_self] at hi₁; omega
    have hlen_t : ((em.take H).zip (pm.take H)).length = H := by
      simp only [List.length_zip, List.length_take, hlen, min_self]; omega
    rw [List.getElem_append]
    by_cases hiH : i < H
    · simp [hlen_t, hiH]
    · simp [hlen_t, hiH, Nat.add_sub_cancel' (show H ≤ i by omega)]
  have hbuck_eq : ∀ v ∈ em.take H, pickBucket v pairsFull = pickBucket v pairsPref := by
    intro v hv
    have hv2 : 2 ≤ pop4 v := hhi v hv
    simp only [pickBucket, pairsFull, pairsPref, hsplit, List.map_append, List.filter_append]
    have hdrop_nil :
        (((em.drop H).zip (pm.drop H)).map
          fun x ↦ (permMask E lp x.1, permMask 4 fp x.2)).filter (fun x ↦ x.1 == v) = [] := by
      refine List.filter_eq_nil_iff.mpr fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
      have hpa : pop4 (permMask E lp a) < 2 := by
        rw [hpop_pres a (he_lt a (List.mem_of_mem_drop (List.of_mem_zip hab).1))]
        exact hlo a (List.of_mem_zip hab).1
      simp only [beq_iff_eq]; intro heq; rw [heq] at hpa; omega
    rw [hdrop_nil, List.map_nil, List.append_nil]
  have hgo : ∀ (a b seen : List ℕ),
      (∀ v ∈ a, pickBucket v pairsFull = pickBucket v pairsPref) →
      (applyAutGo pairsFull (a ++ b) seen).take a.length = applyAutGo pairsPref a seen := by
    intro a b; induction a with
    | nil => intro _ _; simp [applyAutGo]
    | cons e rest ih =>
      intro seen hEq
      simp only [List.cons_append, applyAutGo, List.length_cons, List.take_succ_cons]
      rw [hEq e List.mem_cons_self, ih (e :: seen) (fun v hv ↦ hEq v (List.mem_cons_of_mem _ hv))]
  simpa [applyAutFull, show (em.take H).length = H by simp [hH], List.take_append_drop] using
    hgo (em.take H) (em.drop H) [] hbuck_eq

/-! ### 2. Witnessed Stage-2 DFS Checker (`K = 4` Families on `L_0`) -/

/-- All 4-bit subsets of `{0, 1, 2, 3}` of popcount `d` (enumerating candidate missing-family
masks for the `4` line families of `Decomp M E`). -/
@[expose] public def subsOfPop : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1, 2, 4, 8]
  | 2 => [3, 5, 6, 9, 10, 12]
  | 3 => [7, 11, 13, 14]
  | 4 => [15]
  | _ => []

private lemma mem_subsOfPop {s : ℕ} (hs : s < 16) : s ∈ subsOfPop (pop4 s) := by
  have : ∀ x : Fin 16, x.1 ∈ subsOfPop (pop4 x.1) := by decide
  exact this ⟨s, hs⟩

/-- Restricted-growth check for one family bit `F` of a family bitmask `s` given active frontier
`nu`: if `s` contains `F`, require `F ≤ nu` and advance `nu` to `nu + 1` when `F = nu`. -/
@[expose] public def rgBit (s F nu : ℕ) : Option ℕ :=
  if s.testBit F then
    if F > nu then none
    else some (if F == nu then nu + 1 else nu)
  else some nu

/-- Auxiliary loop for `rgStep`, checking family indices `i, i + 1, ..., i + rem - 1`. -/
@[expose] public def rgStepGo (s : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | _, 0, nu => some nu
  | i, rem + 1, nu =>
    match rgBit s i nu with
    | none => none
    | some nu' => rgStepGo s (i + 1) rem nu'

/-- Restricted-growth check across `K` line families `F = 0, ..., K - 1` of bitmask `s`. -/
@[expose] public def rgStep (K s nu : ℕ) : Option ℕ :=
  rgStepGo s 0 K nu

/-- Restricted-growth check across the `4` line families `F = 0, 1, 2, 3` of a `Decomp M E`
(`4` points on the base line `L_0`); equals `rgStep 4` (unrolled for kernel reduction). -/
@[expose] public def s4Step (s nu : ℕ) : Option ℕ :=
  match rgBit s 0 nu with
  | none => none
  | some nu1 =>
    match rgBit s 1 nu1 with
    | none => none
    | some nu2 =>
      match rgBit s 2 nu2 with
      | none => none
      | some nu3 => rgBit s 3 nu3

/-- Equivalence between the unrolled `s4Step` and `rgStep 4`. -/
public theorem s4Step_eq_rgStep (s nu : ℕ) : s4Step s nu = rgStep 4 s nu := by
  simp only [s4Step, rgStep, rgStepGo, Nat.zero_add]
  cases rgBit s 0 nu <;> [rfl; dsimp only]
  cases rgBit s 1 _ <;> [rfl; dsimp only]
  cases rgBit s 2 _ <;> [rfl; dsimp only]
  cases rgBit s 3 _ <;> rfl

private lemma rgStepGo_some_spec (s : ℕ) : ∀ (i rem nu nu' : ℕ),
    nu ≤ i + rem → rgStepGo s i rem nu = some nu' →
    nu ≤ nu' ∧ nu' ≤ i + rem ∧
      ∀ F, F < i + rem → (F < nu' ↔ F < nu ∨ (i ≤ F ∧ s.testBit F = true))
  | i, 0, nu, nu', hnu, h => by
    simp only [rgStepGo, Option.some.injEq] at h; subst h
    exact ⟨le_rfl, hnu, fun _ _ ↦ ⟨Or.inl, by rintro (hF | ⟨_, _⟩) <;> [exact hF; omega]⟩⟩
  | i, rem + 1, nu, nu', hnu, h => by
    simp only [rgStepGo] at h
    cases hbit : s.testBit i
    · simp only [rgBit, hbit, Bool.false_eq_true, ↓reduceIte] at h
      have ih := rgStepGo_some_spec s (i + 1) rem nu nu' (by omega) h
      refine ⟨ih.1, by omega, fun F hF ↦ ?_⟩
      rw [ih.2.2 F (by omega)]
      by_cases hFi : F = i
      · subst hFi; simp [hbit]
      · exact ⟨by rintro (h1 | ⟨_, h2⟩) <;> [exact Or.inl h1; exact Or.inr ⟨by omega, h2⟩],
          by rintro (h1 | ⟨_, h2⟩) <;> [exact Or.inl h1; exact Or.inr ⟨by omega, h2⟩]⟩
    · by_cases hgt : i > nu
      · simp [rgBit, hbit, hgt] at h
      · obtain ⟨nu1, h1_eq, h1_le, h1_bound, h1_iff⟩ : ∃ nu1,
            rgBit s i nu = some nu1 ∧ nu ≤ nu1 ∧ nu1 ≤ i + 1 + rem ∧
              ∀ F, F < nu1 ↔ F < nu ∨ F = i := by
          by_cases heq : i = nu
          · subst heq
            exact ⟨i + 1, by simp [rgBit, hbit], by omega, by omega, fun _ ↦ by omega⟩
          · exact ⟨nu, by simp [rgBit, hbit, hgt, beq_false_of_ne heq],
              le_rfl, by omega, fun _ ↦ by omega⟩
        rw [h1_eq] at h
        have ih := rgStepGo_some_spec s (i + 1) rem nu1 nu' (by omega) h
        refine ⟨le_trans h1_le ih.1, by omega, fun F hF ↦ ?_⟩
        rw [ih.2.2 F (by omega), h1_iff F]
        by_cases hFi : F = i
        · subst hFi; simp [hbit]
        · exact ⟨by rintro ((h1 | h1) | ⟨_, h2⟩) <;>
              [exact Or.inl h1; exact absurd h1 hFi; exact Or.inr ⟨by omega, h2⟩],
            by rintro (h1 | ⟨_, h2⟩) <;> [exact Or.inl (Or.inl h1); exact Or.inr ⟨by omega, h2⟩]⟩

private lemma rgStep_some_spec {K s nu nu' : ℕ} (hnu : nu ≤ K)
    (h : rgStep K s nu = some nu') :
    nu ≤ nu' ∧ nu' ≤ K ∧
      ∀ F : Fin K, F.1 < nu' ↔ F.1 < nu ∨ s.testBit F.1 = true := by
  have h1 := rgStepGo_some_spec s 0 K nu nu' (by omega) h
  refine ⟨h1.1, by omega, fun F ↦ ?_⟩
  simpa using h1.2.2 F.1 (by omega)

private lemma rgStepGo_none_spec (s : ℕ) : ∀ (i rem nu₀ nu : ℕ),
    nu₀ ≤ nu → (∀ x, nu ≤ x → x < i → s.testBit x = false) →
    rgStepGo s i rem nu = none →
    ∃ a b : ℕ, nu₀ ≤ a ∧ a < b ∧ b < i + rem ∧
      s.testBit a = false ∧ s.testBit b = true
  | i, 0, _, _, _, _, h => by simp [rgStepGo] at h
  | i, rem + 1, nu₀, nu, hle, hzero, h => by
    simp only [rgStepGo] at h
    cases hbit : s.testBit i
    · simp only [rgBit, hbit, Bool.false_eq_true, ↓reduceIte] at h
      have hzero' : ∀ x, nu ≤ x → x < i + 1 → s.testBit x = false := fun x hx1 hx2 ↦ by
        by_cases hxi : x = i
        · subst hxi; exact hbit
        · exact hzero x hx1 (by omega)
      obtain ⟨a, b, ha, hab, hb, h1, h2⟩ :=
        rgStepGo_none_spec s (i + 1) rem nu₀ nu hle hzero' h
      exact ⟨a, b, ha, hab, by omega, h1, h2⟩
    · by_cases hgt : i > nu
      · exact ⟨nu, i, hle, hgt, by omega, hzero nu le_rfl hgt, hbit⟩
      · by_cases heq : i = nu
        · subst heq
          simp only [rgBit, hbit, ↓reduceIte, gt_iff_lt, lt_irrefl, beq_self_eq_true] at h
          obtain ⟨a, b, ha, hab, hb, h1, h2⟩ :=
            rgStepGo_none_spec s (i + 1) rem nu₀ (i + 1) (by omega) (fun _ _ _ ↦ by omega) h
          exact ⟨a, b, ha, hab, by omega, h1, h2⟩
        · simp only [rgBit, hbit, ↓reduceIte, hgt, beq_false_of_ne heq] at h
          obtain ⟨a, b, ha, hab, hb, h1, h2⟩ :=
            rgStepGo_none_spec s (i + 1) rem nu₀ nu hle (fun _ _ _ ↦ by omega) h
          exact ⟨a, b, ha, hab, by omega, h1, h2⟩

private lemma rgStep_none_spec {K s nu : ℕ} (h : rgStep K s nu = none) :
    ∃ a b : Fin K,
      nu ≤ a.1 ∧ a.1 < b.1 ∧ s.testBit a.1 = false ∧ s.testBit b.1 = true := by
  obtain ⟨a, b, ha, hab, _, hsa, hsb⟩ :=
    rgStepGo_none_spec s 0 K nu nu le_rfl (fun _ _ hx ↦ absurd hx (Nat.not_lt_zero _)) h
  exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ha, hab, hsa, hsb⟩

private lemma s4Step_some_spec {s nu nu' : ℕ} (_hs : s < 16) (hnu : nu ≤ 4)
    (h : s4Step s nu = some nu') :
    nu ≤ nu' ∧ nu' ≤ 4 ∧
      ∀ F : Fin 4, F.1 < nu' ↔ F.1 < nu ∨ s.testBit F.1 = true :=
  rgStep_some_spec (K := 4) hnu ((s4Step_eq_rgStep s nu).symm.trans h)

private lemma s4Step_none_spec {s nu : ℕ} (_hs : s < 16) (_hnu : nu ≤ 4)
    (h : s4Step s nu = none) :
    ∃ a b : Fin 4,
      nu ≤ a.1 ∧ a.1 < b.1 ∧ s.testBit a.1 = false ∧ s.testBit b.1 = true :=
  rgStep_none_spec (K := 4) ((s4Step_eq_rgStep s nu).symm.trans h)

/-- Bitwise OR of all masks in a list. -/
@[expose] public def emOrMask : List ℕ → ℕ
  | [] => 0
  | e :: rest => e ||| emOrMask rest

private lemma testBit_emOrMask (r : ℕ) : ∀ (L : List ℕ),
    (emOrMask L).testBit r = true ↔ ∃ e ∈ L, e.testBit r = true
  | [] => by simp [emOrMask]
  | e :: rest => by
    simp only [emOrMask, Nat.testBit_or, Bool.or_eq_true, testBit_emOrMask r rest,
      List.mem_cons, exists_eq_or_imp]

/-- Auxiliary accumulator loop for `deadLineHitMask`, marking `E`-line slots `0, ..., r - 1`
of family stride `K` absent from `remOr`. -/
@[expose] public def deadLineHitMaskGo (K remOr : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc =>
    let acc' := if !remOr.testBit r then acc ||| (((1 <<< K) - 1) <<< (K * r)) else acc
    deadLineHitMaskGo K remOr r acc'

/-- Packed `(E, K)`-bit mask of `(r, F)` slots (`r < E`, `F < K`) at family stride `K` whose
`E`-line `r` never appears again in `remOr`. -/
@[expose] public def deadLineHitMask (E K remOr : ℕ) : ℕ :=
  deadLineHitMaskGo K remOr E 0

/-- `16`-bit mask of `(r, F)` slots (`r < E ≤ 4`, `K = 4` families on `L_0`) whose `E`-line `r`
never appears again in `remOr`; equals `deadLineHitMask E 4` (unrolled for kernel reduction). -/
@[expose] public def deadLhMask (E remOr : ℕ) : ℕ :=
  (if 0 < E && !remOr.testBit 0 then 15 else 0) |||
  (if 1 < E && !remOr.testBit 1 then 15 <<< 4 else 0) |||
  (if 2 < E && !remOr.testBit 2 then 15 <<< 8 else 0) |||
  (if 3 < E && !remOr.testBit 3 then 15 <<< 12 else 0)

/-- Precompute `(e, remNonZeroAfter, deadLhMaskAfter)` for each step of `em`
(for `E ≤ 4` and `K = 4` families, matching `deadLhMask`). -/
@[expose] public def buildEmInfo (E : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | e :: rest =>
    (e, rest.countP (fun x ↦ x != 0), deadLhMask E (emOrMask rest)) :: buildEmInfo E rest

/-- Base case of `buildEmInfo`. -/
@[simp] public theorem buildEmInfo_nil (E : ℕ) : buildEmInfo E [] = [] := rfl

/-- Recursive step of `buildEmInfo`. -/
@[simp] public theorem buildEmInfo_cons (E e : ℕ) (rest : List ℕ) :
    buildEmInfo E (e :: rest) =
      (e, rest.countP (fun x ↦ x != 0), deadLhMask E (emOrMask rest)) :: buildEmInfo E rest := rfl

/-- Auxiliary accumulator loop for `updLineHitMask`, updating `E`-line slots `0, ..., r - 1`
of family stride `K`. -/
@[expose] public def updLineHitMaskGo (K e s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc =>
    let acc' := if e.testBit r then acc ||| (s <<< (K * r)) else acc
    updLineHitMaskGo K e s r acc'

/-- Update a packed `(E, K)`-bit `line_hit` bitmask (where family `F < K` on `E`-line `r < E`
occupies bit `K * r + F`) with a single `(e, s)` incidence pair. -/
@[expose] public def updLineHitMask (E K lh e s : ℕ) : ℕ :=
  updLineHitMaskGo K e s E lh

/-- Update the `16`-bit `line_hit` bitmask (`E ≤ 4`, `K = 4` families on `L_0`) with a single
`(e, s)` pair; equals `updLineHitMask 4 4` (unrolled for kernel reduction). -/
@[expose] public def updLh (lh e s : ℕ) : ℕ :=
  lh |||
  (if e.testBit 0 then s else 0) |||
  (if e.testBit 1 then s <<< 4 else 0) |||
  (if e.testBit 2 then s <<< 8 else 0) |||
  (if e.testBit 3 then s <<< 12 else 0)

/-- Equivalence between the unrolled `updLh` and `updLineHitMask 4 4`. -/
public theorem updLh_eq_updLineHitMask (lh e s : ℕ) :
    updLh lh e s = updLineHitMask 4 4 lh e s := by
  have hgo : ∀ r acc, updLineHitMaskGo 4 e s (r + 1) acc =
      updLineHitMaskGo 4 e s r (acc ||| if e.testBit r then s <<< (4 * r) else 0) :=
    fun r acc ↦ by simp only [updLineHitMaskGo]; split_ifs <;> simp [Nat.or_zero]
  have h40 : 4 * 0 = 0 := rfl; have h41 : 4 * 1 = 4 := rfl
  have h42 : 4 * 2 = 8 := rfl; have h43 : 4 * 3 = 12 := rfl
  rw [updLineHitMask, hgo, hgo, hgo, hgo, updLineHitMaskGo]
  simp only [updLh, Nat.shiftLeft_zero, h40, h41, h42, h43]
  ac_rfl

private lemma testBit_updLineHitMaskGo_ge (K e s : ℕ) (hs : s < 2 ^ K) :
    ∀ (E acc i : ℕ), K * E ≤ i →
      (updLineHitMaskGo K e s E acc).testBit i = acc.testBit i
  | 0, _, _, _ => rfl
  | E + 1, acc, i, hi => by
    simp only [updLineHitMaskGo]
    rw [testBit_updLineHitMaskGo_ge K e s hs E _ i (by nlinarith)]
    by_cases hbit : e.testBit E
    · have hKE : K * E + K ≤ i := by nlinarith
      have hsub : i - K * E ≥ K := by omega
      have hshift : (s <<< (K * E)).testBit i = false := by
        rw [Nat.testBit_shiftLeft, decide_eq_true (show i ≥ K * E by omega), Bool.true_and]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hsub))
      simp [hbit, hshift]
    · simp [hbit]

private lemma testBit_updLineHitMaskGo (K e s : ℕ) (hs : s < 2 ^ K) :
    ∀ (E acc r F : ℕ), r < E → F < K →
      (updLineHitMaskGo K e s E acc).testBit (K * r + F) =
        (acc.testBit (K * r + F) || (e.testBit r && s.testBit F))
  | 0, _, r, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | E + 1, acc, r, F, hr, hF => by
    simp only [updLineHitMaskGo]
    by_cases hrE : r = E
    · subst hrE
      rw [testBit_updLineHitMaskGo_ge K e s hs r _ (K * r + F) (by nlinarith)]
      by_cases hbit : e.testBit r
      · simp [hbit, Nat.testBit_shiftLeft, show K * r + F ≥ K * r by omega]
      · simp [hbit]
    · have hr' : r < E := by omega
      rw [testBit_updLineHitMaskGo K e s hs E _ r F hr' hF]
      by_cases hbit : e.testBit E
      · have hnge : ¬(K * r + F ≥ K * E) := by have : r + 1 ≤ E := hr'; nlinarith
        simp [hbit, Nat.testBit_shiftLeft, hnge]
      · simp [hbit]

private lemma testBit_updLh {lh e s : ℕ} (hs : s < 16) (r F : Fin 4) :
    (updLh lh e s).testBit (4 * r.1 + F.1) =
      (lh.testBit (4 * r.1 + F.1) || (e.testBit r.1 && s.testBit F.1)) := by
  rw [updLh_eq_updLineHitMask]
  exact testBit_updLineHitMaskGo 4 e s hs 4 lh r.1 F.1 r.2 F.2

private lemma deadLineHitMaskGo_eq_or (K remOr : ℕ) :
    ∀ (E acc : ℕ),
      deadLineHitMaskGo K remOr E acc = acc ||| deadLineHitMaskGo K remOr E 0
  | 0, acc => by simp [deadLineHitMaskGo]
  | E + 1, acc => by
    simp only [deadLineHitMaskGo]
    rw [deadLineHitMaskGo_eq_or K remOr E _,
      deadLineHitMaskGo_eq_or K remOr E
        (if !remOr.testBit E then 0 ||| (((1 <<< K) - 1) <<< (K * E)) else 0)]
    split_ifs <;> simp [Nat.or_assoc]

/-- Equivalence between the unrolled `deadLhMask` and `deadLineHitMask E 4` for `E ≤ 4`. -/
public theorem deadLhMask_eq_deadLineHitMask {E : ℕ} (hE : E ≤ 4) (remOr : ℕ) :
    deadLhMask E remOr = deadLineHitMask E 4 remOr := by
  have hgo : ∀ r acc, deadLineHitMaskGo 4 remOr (r + 1) acc =
      (acc ||| if !remOr.testBit r then 15 <<< (4 * r) else 0) |||
        deadLineHitMaskGo 4 remOr r 0 := fun r acc ↦ by
    simp only [deadLineHitMaskGo]; rw [deadLineHitMaskGo_eq_or 4 remOr r]
    split_ifs <;> simp [Nat.or_zero, Nat.or_assoc]
  have h40 : 4 * 0 = 0 := rfl; have h41 : 4 * 1 = 4 := rfl
  have h42 : 4 * 2 = 8 := rfl; have h43 : 4 * 3 = 12 := rfl
  rcases (by omega : E = 0 ∨ E = 1 ∨ E = 2 ∨ E = 3 ∨ E = 4) with rfl | rfl | rfl | rfl | rfl
  · simp [deadLhMask, deadLineHitMask, deadLineHitMaskGo]
  · simp only [deadLhMask, deadLineHitMask]; rw [hgo, deadLineHitMaskGo]; simp [h40]
  · simp only [deadLhMask, deadLineHitMask]; rw [hgo, hgo, deadLineHitMaskGo]
    simp only [Nat.zero_or, Nat.or_zero, Nat.shiftLeft_zero, h40, h41, Nat.reduceLT, decide_true,
      decide_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ac_rfl
  · simp only [deadLhMask, deadLineHitMask]; rw [hgo, hgo, hgo, deadLineHitMaskGo]
    simp only [Nat.zero_or, Nat.or_zero, Nat.shiftLeft_zero, h40, h41, h42, Nat.reduceLT,
      decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    ac_rfl
  · simp only [deadLhMask, deadLineHitMask]; rw [hgo, hgo, hgo, hgo, deadLineHitMaskGo]
    simp only [Nat.zero_or, Nat.or_zero, Nat.shiftLeft_zero, h40, h41, h42, h43, Nat.reduceLT,
      decide_true, Bool.true_and]; ac_rfl

private lemma deadLineHitMaskGo_zero_lt (K remOr : ℕ) :
    ∀ E : ℕ, deadLineHitMaskGo K remOr E 0 < 2 ^ (K * E)
  | 0 => by simp [deadLineHitMaskGo]
  | E + 1 => by
    simp only [deadLineHitMaskGo]
    rw [deadLineHitMaskGo_eq_or K remOr E]
    have hrec : deadLineHitMaskGo K remOr E 0 < 2 ^ (K * (E + 1)) := lt_of_lt_of_le
      (deadLineHitMaskGo_zero_lt K remOr E)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left K (Nat.le_succ E)))
    have hf : (1 <<< K) - 1 < 2 ^ K := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) Nat.zero_lt_one
    have hshift : (((1 <<< K) - 1) <<< (K * E)) < 2 ^ (K * (E + 1)) := by
      rw [Nat.shiftLeft_eq, mul_add, mul_one, pow_add, mul_comm (2 ^ (K * E)) (2 ^ K)]
      exact Nat.mul_lt_mul_of_pos_right hf (by positivity)
    split_ifs <;> simp only [Nat.zero_or] <;> [exact Nat.or_lt_two_pow hshift hrec; exact hrec]

private lemma deadLineHitMask_lt (E K remOr : ℕ) :
    deadLineHitMask E K remOr < 2 ^ (K * E) :=
  deadLineHitMaskGo_zero_lt K remOr E

private lemma testBit_deadLineHitMaskGo (K remOr : ℕ) :
    ∀ (E r F : ℕ), F < K →
      (deadLineHitMaskGo K remOr E 0).testBit (K * r + F) =
        (decide (r < E) && !remOr.testBit r)
  | 0, _, _, _ => by simp [deadLineHitMaskGo]
  | E + 1, r, F, hF => by
    simp only [deadLineHitMaskGo]
    rw [deadLineHitMaskGo_eq_or K remOr E, Nat.testBit_or,
      testBit_deadLineHitMaskGo K remOr E r F hF]
    have hlt_pow : (1 <<< K) - 1 = 2 ^ K - 1 := by simp [Nat.shiftLeft_eq]
    by_cases hrE : r < E
    · have hge : ¬(K * r + F ≥ K * E) := by nlinarith
      split_ifs <;> simp [Nat.testBit_shiftLeft, hrE, show r < E + 1 by omega, hge]
    · by_cases heq : r = E
      · subst heq
        have hlt_r1 : r < r + 1 := Nat.lt_succ_self r
        have hge : K * r + F ≥ K * r := by omega
        split_ifs with hrem
        · simp only [Nat.zero_or, Nat.testBit_shiftLeft, decide_eq_true hge, Bool.true_and,
            Nat.add_sub_cancel_left, hlt_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hF,
            Nat.lt_irrefl, decide_eq_true hlt_r1, Bool.true_and]
          exact hrem.symm
        · simp [hlt_r1, hrem]
      · have hKE : K * E + K ≤ K * r + F := by
          have h1 := Nat.mul_le_mul_left K (show E + 1 ≤ r by omega)
          rw [Nat.mul_add, Nat.mul_one] at h1; omega
        split_ifs <;> simp [Nat.testBit_shiftLeft, hrE, show ¬(r < E + 1) by omega,
          hlt_pow, Nat.testBit_two_pow_sub_one, show ¬(K * r + F - K * E < K) by omega]

private lemma testBit_deadLhMask {E remOr : ℕ} (hE : E ≤ 4) (r F : Fin 4) :
    (deadLhMask E remOr).testBit (4 * r.1 + F.1) =
      (decide (r.1 < E) && !remOr.testBit r.1) := by
  rw [deadLhMask_eq_deadLineHitMask hE remOr]
  exact testBit_deadLineHitMaskGo 4 remOr E r.1 F.1 F.2

/-- Permutation list of `Fin E` for the supported `E`-line counts `E = 3` and `E = 4`
(returns `[]` outside `{3, 4}`). -/
@[expose] public def permsE : ℕ → List (List ℕ)
  | 3 => perms3
  | 4 => perms4
  | _ => []

/-- Defining equation for `permsE 3`. -/
@[simp] public theorem permsE_three : permsE 3 = perms3 := rfl

/-- Defining equation for `permsE 4`. -/
@[simp] public theorem permsE_four : permsE 4 = perms4 := rfl

/-- Check one witnessed leaf (`p = M`): either consume a symmetry-pruning witness `w > 0`
proving `fullPm` is not lex-min, or (`w = 0`) pop and match the next expected canonical `pm`. -/
@[expose] public def checkMLeaf (E : ℕ) (em fullPm : List ℕ)
    (st : List (List ℕ) × List ℕ) : Option (List (List ℕ) × List ℕ) :=
  match st.2 with
  | [] => none
  | w :: wits' =>
    if w == 0 then
      match st.1 with
      | [] => none
      | expected :: canon' => if fullPm == expected then some (canon', wits') else none
    else
      let code := w - 1
      let lp := (permsE E).getD (code / 24) []
      let fp := perms4.getD (code % 24) []
      if isAutE E em lp && isPermOf 4 fp &&
          listLexLt (applyAutFull E em lp fp fullPm) fullPm then
        some (st.1, wits')
      else none

/-- Prefix symmetry-pruning check at position `p = H > 0`. Returns `some (true, st')` to
continue descending, `some (false, st')` if pruned by a verified witness, or `none` on failure. -/
@[expose] public def checkAfterH (E H : ℕ) (em emPref : List ℕ) (p : ℕ) (revPref : List ℕ)
    (st : List (List ℕ) × List ℕ) : Option (Bool × (List (List ℕ) × List ℕ)) :=
  if p == H && 0 < H then
    match st.2 with
    | [] => none
    | w :: wits' =>
      if w == 0 then some (true, (st.1, wits'))
      else
        let code := w - 1
        let lp := (permsE E).getD (code / 24) []
        let fp := perms4.getD (code % 24) []
        let pref := revPref.reverse
        if isAutE E em lp && isPermOf 4 fp &&
            listLexLt (applyAutFull E emPref lp fp pref) pref then
          some (false, (st.1, wits'))
        else none
  else some (true, st)

/-- Indicator `0`/`1` of bit `k` in `s`. -/
@[expose] public def bit01 (s k : ℕ) : ℕ := if s.testBit k then 1 else 0

/-- Iterate over candidate subsets `ss` for point `p`, calling `recStep` on each valid branch. -/
@[expose] public def checkMSubs (E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh : ℕ)
    (recStep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ) × List ℕ →
      Option (List (List ℕ) × List ℕ)) :
    List ℕ → List (List ℕ) × List ℕ → Option (List (List ℕ) × List ℕ)
  | [], cur => some cur
  | s :: ss', cur =>
    if s < minS then checkMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss' cur
    else
      match s4Step s nu with
      | none => checkMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss' cur
      | some nu' =>
        let nc0 := fc0 + bit01 s 0
        let nc1 := fc1 + bit01 s 1
        let nc2 := fc2 + bit01 s 2
        let nc3 := fc3 + bit01 s 3
        let fcOk :=
          nc0 ≤ E && E ≤ nc0 + remNZ && nc1 ≤ E && E ≤ nc1 + remNZ &&
          nc2 ≤ E && E ≤ nc2 + remNZ && nc3 ≤ E && E ≤ nc3 + remNZ
        if !fcOk then checkMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss' cur
        else
          let lh' := updLh lh e s
          if (lh' &&& deadLh) != deadLh then
            checkMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss' cur
          else
            match recStep s nu' nc0 nc1 nc2 nc3 lh' cur with
            | none => none
            | some cur' =>
              checkMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss' cur'

/-- Recursive witnessed Stage-2 DFS over `emInfo`. -/
@[expose] public def checkMLoop (E H : ℕ) (em emPref : List ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    ℕ → List ℕ → List (List ℕ) × List ℕ → Option (List (List ℕ) × List ℕ)
  | [], p, _, _, _, fc0, fc1, fc2, fc3, lh, revPref, st =>
    match checkAfterH E H em emPref p revPref st with
    | none => none
    | some (false, st') => some st'
    | some (true, st1) =>
      let fullLh := (1 <<< (4 * E)) - 1
      if fc0 == E && fc1 == E && fc2 == E && fc3 == E && (lh &&& fullLh) == fullLh then
        checkMLeaf E em revPref.reverse st1
      else some st1
  | (e, remNZ, deadLh) :: rest, p, prevE, prevS, nu, fc0, fc1, fc2, fc3, lh, revPref, st =>
    match checkAfterH E H em emPref p revPref st with
    | none => none
    | some (false, st') => some st'
    | some (true, st1) =>
      let d := pop4 e
      if d == 0 then
        let fullLh := (1 <<< (4 * E)) - 1
        if fc0 == E && fc1 == E && fc2 == E && fc3 == E && (lh &&& fullLh) == fullLh then
          let fullPm := revPref.reverse ++ List.replicate (1 + rest.length) 0
          checkMLeaf E em fullPm st1
        else some st1
      else
        let minS := if e == prevE then prevS else 0
        checkMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh
          (fun s nu' nc0 nc1 nc2 nc3 lh' cur ↦
            checkMLoop E H em emPref rest (p + 1) e s nu' nc0 nc1 nc2 nc3 lh' (s :: revPref) cur)
          (subsOfPop d) st1

/-- Check that `em` has all zeros grouped at the tail. -/
@[expose] public def zeroTailOk : List ℕ → Bool
  | [] => true
  | e :: rest => if e == 0 then rest.all (· == 0) else zeroTailOk rest

/-- Top-level witnessed Stage-2 checker for a single canonical `E`-type `em` (`E ∈ {3, 4}`). -/
@[expose] public def checkAllM (E H : ℕ) (em : List ℕ)
    (canonMs : List (List ℕ)) (wits : List ℕ) : Bool :=
  (E == 3 || E == 4) &&
  H ≤ em.length &&
  (em.take H).all (fun e ↦ 2 ≤ pop4 e) &&
  (em.drop H).all (fun e ↦ pop4 e < 2) &&
  zeroTailOk em &&
  match checkMLoop E H em (em.take H) (buildEmInfo E em) 0 999 0 0 0 0 0 0 0 []
      (canonMs, wits) with
  | some ([], []) => true
  | _ => false

/-! ### 3. Soundness of `checkAllM` -/

private lemma zeroTailOk_drop : ∀ {em : List ℕ}, zeroTailOk em = true →
    ∀ p, zeroTailOk (em.drop p) = true
  | [], _, _ => by simp [zeroTailOk]
  | _ :: _, h, 0 => h
  | e :: rest, h, p' + 1 => by
    simp only [List.drop_succ_cons]
    simp only [zeroTailOk] at h
    by_cases he : e = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte, List.all_eq_true, beq_iff_eq] at h
      have hdrop : ∀ x ∈ rest.drop p', x = 0 := fun x hx ↦ h x (List.mem_of_mem_drop hx)
      cases hL : rest.drop p' with
      | nil => rfl
      | cons y _ =>
        simp only [hL] at hdrop
        simp only [zeroTailOk, hdrop y List.mem_cons_self, beq_self_eq_true, ↓reduceIte,
          List.all_eq_true, beq_iff_eq]
        exact fun z hz ↦ hdrop z (List.mem_cons_of_mem _ hz)
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at h
      exact zeroTailOk_drop h p'

/-- Predicate stating that `pm` (length `M`) matches the DFS state at prefix length `p`. -/
public structure MStateMatch (M E : ℕ) (em pm : List ℕ)
    (p prevE prevS nu fc0 fc1 fc2 fc3 lh : ℕ) (revPref : List ℕ) : Prop where
  /-- Current DFS prefix length `p ≤ M`. -/
  hp : p ≤ M
  /-- `revPref.reverse` equals the length-`p` prefix of `pm`. -/
  hrev : revPref.reverse = pm.take p
  /-- When `p > 0`, `prevE` and `prevS` record `em[p - 1]` and `pm[p - 1]`. -/
  hprev : p > 0 → prevE = em.getD (p - 1) 0 ∧ prevS = pm.getD (p - 1) 0
  /-- At depth `0`, `prevE` is initialized to sentinel `999`. -/
  hprev0 : p = 0 → prevE = 999
  /-- Active family frontier `nu ≤ 4`. -/
  hnu_le : nu ≤ 4
  /-- Family `F` lies below `nu` iff it already appeared in the first `p` entries of `pm`. -/
  hnu : ∀ F : Fin 4, F.1 < nu ↔ ∃ i < p, (pm.getD i 0).testBit F.1 = true
  /-- Count of family `0` missing occurrences in `pm.take p`. -/
  hfc0 : fc0 = ((pm.take p).filter fun s ↦ s.testBit 0).length
  /-- Count of family `1` missing occurrences in `pm.take p`. -/
  hfc1 : fc1 = ((pm.take p).filter fun s ↦ s.testBit 1).length
  /-- Count of family `2` missing occurrences in `pm.take p`. -/
  hfc2 : fc2 = ((pm.take p).filter fun s ↦ s.testBit 2).length
  /-- Count of family `3` missing occurrences in `pm.take p`. -/
  hfc3 : fc3 = ((pm.take p).filter fun s ↦ s.testBit 3).length
  /-- Packed `(r, F)` hit-mask invariant over the prefix `< p`. -/
  hlh : ∀ r F : Fin 4,
    lh.testBit (4 * r.1 + F.1) = true ↔
      ∃ i < p, (em.getD i 0).testBit r.1 = true ∧ (pm.getD i 0).testBit F.1 = true

private lemma length_filter_take_succ (pm : List ℕ) (p : ℕ) (hp : p < pm.length)
    (P : ℕ → Bool) :
    ((pm.take (p + 1)).filter P).length =
      ((pm.take p).filter P).length + (if P (pm.getD p 0) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hp, List.filter_append, List.length_append,
    list_getD_eq_getElem _ _ hp]
  simp only [List.filter_cons, List.filter_nil]
  cases P pm[p] <;> simp

private lemma fam_miss_count {M E : ℕ} (hME : M = 9 + E) (d : Decomp M E) (F : Fin 4) :
    ((List.ofFn d.pm).filter fun s ↦ s.testBit F.1).length = E := by
  rw [← List.countP_eq_length_filter, List.ofFn_eq_map, List.countP_map,
    List.countP_eq_length_filter]
  have hnd := (List.nodup_finRange M).filter ((fun s ↦ s.testBit F.1) ∘ d.pm)
  rw [← List.toFinset_card_of_nodup hnd]
  have hts : ((List.finRange M).filter ((fun s ↦ s.testBit F.1) ∘ d.pm)).toFinset =
      Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = true := by ext q; simp
  rw [hts]
  exact d.fam_miss_card hME F

private lemma lh_full_ok {E lh : ℕ}
    (h : ∀ r : Fin E, ∀ F : Fin 4, lh.testBit (4 * r.1 + F.1) = true) :
    (lh &&& ((1 <<< (4 * E)) - 1)) = (1 <<< (4 * E)) - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (1 <<< (4 * E)) - 1 = 2 ^ (4 * E) - 1 by simp [Nat.shiftLeft_eq],
    Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 4 * E
  · have heq : 4 * (i / 4) + (i % 4) = i := by omega
    simp only [decide_eq_true hi, Bool.and_true]
    rw [← heq]
    exact h ⟨i / 4, by omega⟩ ⟨i % 4, by omega⟩
  · simp [hi]

private lemma countP_testBit_le_countP_ne_zero (F : Fin 4) :
    ∀ (a b : List ℕ) (hl : a.length = b.length),
      (∀ i (hi : i < a.length), (b[i]'(by omega)).testBit F.1 = true →
        (a[i]'hi != 0) = true) →
      b.countP (fun x ↦ x.testBit F.1) ≤ a.countP (fun x ↦ x != 0)
  | [], b, hl, _ => by cases b <;> simp at hl ⊢
  | _ :: xs, b, hl, himp => by
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.countP_cons]
      have h1 := countP_testBit_le_countP_ne_zero F xs ys (by simpa using hl)
        (fun i hi hy ↦ himp (i + 1) (Nat.succ_lt_succ hi) hy)
      cases hy : y.testBit F.1
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      · have hx := himp 0 (Nat.zero_lt_succ _) hy
        simp only [List.getElem_cons_zero] at hx; simp only [hx, ↓reduceIte]; omega

private lemma checkMLeaf_sub {E : ℕ} {em fullPm : List ℕ} {st st' : List (List ℕ) × List ℕ}
    (h : checkMLeaf E em fullPm st = some st') : ∀ x ∈ st'.1, x ∈ st.1 := by
  rcases st with ⟨cs, ws⟩
  cases ws with
  | nil => simp [checkMLeaf] at h
  | cons w ws' =>
    simp only [checkMLeaf] at h
    split at h
    · cases cs <;> [simp at h; skip]
      simp only at h; split at h <;> [cases h; cases h]; exact fun _ hx ↦ List.mem_cons_of_mem _ hx
    · split at h <;> [cases h; cases h]; exact fun _ hx ↦ hx

private lemma checkMLeaf_mem_of_min {M E : ℕ} {d : Decomp M E}
    {em : List ℕ} (hem : List.ofFn d.em = em)
    (hmin : ∀ (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E)) (σF : Equiv.Perm (Fin 4)),
      let d' := d.relabel πM σE σF (fun _ ↦ Equiv.refl _)
      List.ofFn d'.em = em → listLexLt (List.ofFn d'.pm) (List.ofFn d.pm) = false)
    {st st' : List (List ℕ) × List ℕ}
    (h : checkMLeaf E em (List.ofFn d.pm) st = some st') :
    List.ofFn d.pm ∈ st.1 := by
  rcases st with ⟨cs, ws⟩
  cases ws with
  | nil => simp [checkMLeaf] at h
  | cons w ws' =>
    simp only [checkMLeaf] at h
    by_cases hw : w = 0
    · subst hw; simp only [beq_self_eq_true, ↓reduceIte] at h
      cases cs with
      | nil => simp at h
      | cons c _ =>
        simp only at h
        by_cases heq : (List.ofFn d.pm == c) = true
        · rw [beq_iff_eq] at heq; rw [heq]; exact List.mem_cons_self
        · simp [heq] at h
    · simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨haut, hfp⟩, hlt⟩ := hcond
        obtain ⟨πM, σE, σF, hem', hpm'⟩ := exists_relabel_applyAutFull hem haut hfp
        have hfalse := hmin πM σE σF hem'
        rw [hpm'] at hfalse; rw [hfalse] at hlt; cases hlt
      · cases h

private lemma checkAfterH_sub {E H : ℕ} {em emPref : List ℕ} {p : ℕ} {revPref : List ℕ}
    {st st' : List (List ℕ) × List ℕ} {b : Bool}
    (h : checkAfterH E H em emPref p revPref st = some (b, st')) :
    ∀ x ∈ st'.1, x ∈ st.1 := by
  simp only [checkAfterH] at h
  split at h
  · cases hws : st.2 with
    | nil => simp [hws] at h
    | cons _ _ =>
      simp only [hws] at h
      split at h
      · cases h; exact fun _ hx ↦ hx
      · split at h <;> cases h; exact fun _ hx ↦ hx
  · cases h; exact fun _ hx ↦ hx

private lemma checkAfterH_not_false {M E H : ℕ} {d : Decomp M E} {em : List ℕ}
    (hem : List.ofFn d.em = em) (hH : H ≤ em.length) (hE4 : E ≤ 4)
    (hhi : ∀ x ∈ em.take H, 2 ≤ pop4 x) (hlo : ∀ x ∈ em.drop H, pop4 x < 2)
    (hmin : ∀ (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E)) (σF : Equiv.Perm (Fin 4)),
      let d' := d.relabel πM σE σF (fun _ ↦ Equiv.refl _)
      List.ofFn d'.em = em → listLexLt (List.ofFn d'.pm) (List.ofFn d.pm) = false)
    {p : ℕ} {revPref : List ℕ} (hrev : revPref.reverse = (List.ofFn d.pm).take p)
    {st st1 : List (List ℕ) × List ℕ}
    (h : checkAfterH E H em (em.take H) p revPref st = some (false, st1)) : False := by
  have hlen_em : em.length = M := by rw [← hem]; simp
  have hlen_pm : (List.ofFn d.pm).length = M := by simp
  have he_lt : ∀ x ∈ em, x < 2 ^ E := fun x hx ↦ by
    rw [← hem, List.mem_ofFn] at hx; rcases hx with ⟨q, rfl⟩; exact d.em_lt q
  simp only [checkAfterH] at h
  split at h
  · rename_i hcond
    have hpH : p = H := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1
    cases hws : st.2 with
    | nil => simp [hws] at h
    | cons w ws' =>
      simp only [hws] at h
      split at h
      · cases h
      · split at h
        · rename_i hcf
          simp only [Bool.and_eq_true] at hcf
          obtain ⟨⟨haut, hfp⟩, hlt⟩ := hcf
          have hlp : isPermOf E ((permsE E).getD ((w - 1) / 24) []) = true := by
            simp only [isAutE, Bool.and_eq_true] at haut; exact haut.1
          obtain ⟨πM, σE, σF, hem', hpm'⟩ := exists_relabel_applyAutFull hem haut hfp
          have htake := take_applyAutFull hH (by omega) hlp hhi hlo he_lt hE4
            (fp := perms4.getD ((w - 1) % 24) []) (pm := List.ofFn d.pm)
          have hrev_eq : revPref.reverse = (List.ofFn d.pm).take H := by rw [hrev, hpH]
          rw [hrev_eq, ← htake] at hlt
          have hfalse := hmin πM σE σF hem'
          rw [hpm', listLexLt_of_take hlt] at hfalse; cases hfalse
        · cases h
  · cases h

private lemma checkMSubs_sub {E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh : ℕ}
    {recStep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ) × List ℕ →
      Option (List (List ℕ) × List ℕ)}
    (hrec_sub : ∀ s nu' nc0 nc1 nc2 nc3 lh' cur cur',
      recStep s nu' nc0 nc1 nc2 nc3 lh' cur = some cur' → ∀ x ∈ cur'.1, x ∈ cur.1) :
    ∀ (ss : List ℕ) (cur cur' : List (List ℕ) × List ℕ),
      checkMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss cur = some cur' →
      ∀ x ∈ cur'.1, x ∈ cur.1
  | [], cur, _, hl => by
    simp only [checkMSubs, Option.some.injEq] at hl; subst hl; exact fun _ hx ↦ hx
  | s :: ss', cur, cur', hl => by
    simp only [checkMSubs] at hl
    split at hl <;> [exact checkMSubs_sub hrec_sub ss' cur cur' hl; skip]
    split at hl
    · exact checkMSubs_sub hrec_sub ss' cur cur' hl
    · rename_i nu' _
      split at hl <;> [exact checkMSubs_sub hrec_sub ss' cur cur' hl; skip]
      split at hl <;> [exact checkMSubs_sub hrec_sub ss' cur cur' hl; skip]
      cases hstep : recStep s nu' (fc0 + bit01 s 0) (fc1 + bit01 s 1)
          (fc2 + bit01 s 2) (fc3 + bit01 s 3) (updLh lh e s) cur with
      | none => simp [hstep] at hl
      | some cur1 =>
        simp only [hstep] at hl
        exact fun x hx ↦ hrec_sub _ _ _ _ _ _ _ cur cur1 hstep x
          (checkMSubs_sub hrec_sub ss' cur1 cur' hl x hx)

private lemma checkMLoop_sub (E H : ℕ) (em emPref : List ℕ) :
    ∀ (emInfo : List (ℕ × ℕ × ℕ)) (p prevE prevS nu fc0 fc1 fc2 fc3 lh : ℕ)
      (revPref : List ℕ) (st st' : List (List ℕ) × List ℕ),
      checkMLoop E H em emPref emInfo p prevE prevS nu fc0 fc1 fc2 fc3 lh revPref st = some st' →
      ∀ x ∈ st'.1, x ∈ st.1
  | [], p, _, _, _, fc0, fc1, fc2, fc3, lh, revPref, st, st', h => by
    simp only [checkMLoop] at h
    cases haH : checkAfterH E H em emPref p revPref st with
    | none => simp [haH] at h
    | some res =>
      rcases res with ⟨_ | _, st1⟩
      · simp only [haH] at h; cases h; exact checkAfterH_sub haH
      · simp only [haH] at h
        split at h
        · exact fun x hx ↦ checkAfterH_sub haH x (checkMLeaf_sub h x hx)
        · cases h; exact checkAfterH_sub haH
  | (e, remNZ, deadLh) :: rest, p, prevE, prevS, nu, fc0, fc1, fc2, fc3, lh, revPref, st, st',
      h => by
    simp only [checkMLoop] at h
    cases haH : checkAfterH E H em emPref p revPref st with
    | none => simp [haH] at h
    | some res =>
      rcases res with ⟨_ | _, st1⟩
      · simp only [haH] at h; cases h; exact checkAfterH_sub haH
      · simp only [haH] at h
        split at h
        · split at h
          · exact fun x hx ↦ checkAfterH_sub haH x (checkMLeaf_sub h x hx)
          · cases h; exact checkAfterH_sub haH
        · refine fun x hx ↦ checkAfterH_sub haH x (checkMSubs_sub (fun s nu' nc0 nc1 nc2 nc3 lh'
              cur cur' hstep ↦
            checkMLoop_sub E H em emPref rest (p + 1) e s nu' nc0 nc1 nc2 nc3 lh'
              (s :: revPref) cur cur' hstep) _ st1 st' h x hx)

/-- One-step transition of `MStateMatch`: for a lexicographically minimal `d` with
`List.ofFn d.em = em`, at any step `p < M`, `s = d.pm ⟨p, hp_lt⟩` satisfies all `checkMSubs` filters
and yields `MStateMatch` at step `p + 1`. -/
public theorem mStateMatch_step {M E : ℕ} {hME : M = 9 + E} (hE : E = 3 ∨ E = 4)
    {d : Decomp M E} (hg : DecompGood hME d) {em : List ℕ} (hem : List.ofFn d.em = em)
    (hmin : ∀ (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E)) (σF : Equiv.Perm (Fin 4)),
      let d' := d.relabel πM σE σF (fun _ ↦ Equiv.refl _)
      List.ofFn d'.em = em → listLexLt (List.ofFn d'.pm) (List.ofFn d.pm) = false)
    {p prevE prevS nu fc0 fc1 fc2 fc3 lh : ℕ} {revPref : List ℕ}
    (hp_lt : p < M)
    (hm : MStateMatch M E em (List.ofFn d.pm) p prevE prevS nu fc0 fc1 fc2 fc3 lh revPref) :
    let e := em[p]'(by rw [← hem]; simp [hp_lt])
    let s := d.pm ⟨p, hp_lt⟩
    let remNZ := (em.drop (p + 1)).countP (fun x ↦ x != 0)
    let deadLh := deadLhMask E (emOrMask (em.drop (p + 1)))
    ∃ nu',
      s ∈ subsOfPop (pop4 e) ∧
      ¬(s < if e == prevE then prevS else 0) ∧
      s4Step s nu = some nu' ∧
      (fc0 + bit01 s 0 ≤ E && E ≤ fc0 + bit01 s 0 + remNZ &&
       fc1 + bit01 s 1 ≤ E && E ≤ fc1 + bit01 s 1 + remNZ &&
       fc2 + bit01 s 2 ≤ E && E ≤ fc2 + bit01 s 2 + remNZ &&
       fc3 + bit01 s 3 ≤ E && E ≤ fc3 + bit01 s 3 + remNZ) = true ∧
      ((updLh lh e s &&& deadLh) != deadLh) = false ∧
      MStateMatch M E em (List.ofFn d.pm) (p + 1) e s nu'
        (fc0 + bit01 s 0) (fc1 + bit01 s 1) (fc2 + bit01 s 2) (fc3 + bit01 s 3)
        (updLh lh e s) (s :: revPref) := by
  have hE4 : E ≤ 4 := by omega
  have hlen_em : em.length = M := by rw [← hem]; simp
  have hem_get : ∀ i (hi : i < M), em.getD i 0 = d.em ⟨i, hi⟩ := fun i hi ↦ by
    rw [← hem, list_getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  have hpm_get : ∀ i (hi : i < M), (List.ofFn d.pm).getD i 0 = d.pm ⟨i, hi⟩ := fun i hi ↦ by
    rw [list_getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  dsimp only
  set e := em[p]'(by omega)
  set s := d.pm ⟨p, hp_lt⟩
  have he_eq : d.em ⟨p, hp_lt⟩ = e := by
    have := hem_get p hp_lt
    rw [list_getD_eq_getElem _ _ (by omega)] at this; exact this.symm
  have hpop_eq : pop4 s = pop4 e := by
    rw [← he_eq]; exact d.pm_popcount_eq_em_popcount hE4 hg.1 ⟨p, hp_lt⟩
  have hs_mem : s ∈ subsOfPop (pop4 e) := hpop_eq ▸ mem_subsOfPop (d.pm_lt ⟨p, hp_lt⟩)
  have hs_minS : ¬(s < if e == prevE then prevS else 0) := by
    by_cases heq : e = prevE
    · have hp0 : p > 0 := Nat.pos_of_ne_zero fun hp0' ↦ by
        have h999 := hm.hprev0 hp0'
        have he16 : e < 16 :=
          lt_of_lt_of_le (he_eq ▸ d.em_lt _) (Nat.pow_le_pow_right (by omega) hE4)
        omega
      obtain ⟨hpe, hps⟩ := hm.hprev hp0
      simp only [heq, beq_self_eq_true, ↓reduceIte]
      intro hlt
      let q1 : Fin M := ⟨p - 1, by omega⟩
      let q2 : Fin M := ⟨p, hp_lt⟩
      let πM : Equiv.Perm (Fin M) := Equiv.swap q1 q2
      have hem_eq : d.em q1 = d.em q2 := by
        have h1 := hem_get (p - 1) (by omega); rw [he_eq, heq, hpe]; exact h1.symm
      have hem' : List.ofFn (d.relabel πM (Equiv.refl _) (Equiv.refl _)
          (fun _ ↦ Equiv.refl _)).em = em := by
        rw [← hem]; refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
        have hiM : i < M := by simpa using hi₁
        simp only [List.getElem_ofFn, Decomp.relabel_em, permBits_refl E _ (d.em_lt _)]
        by_cases h1 : (⟨i, hiM⟩ : Fin M) = q1
        · simp [πM, h1, hem_eq]
        · by_cases h2 : (⟨i, hiM⟩ : Fin M) = q2
          · simp [πM, h2, hem_eq]
          · simp [πM, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hlex : listLexLt (List.ofFn (d.relabel πM (Equiv.refl _) (Equiv.refl _)
          (fun _ ↦ Equiv.refl _)).pm) (List.ofFn d.pm) = true := by
        refine listLexLt_of_first_diff (p := p - 1)
          (by simp only [List.length_ofFn]; omega) (by simp) (fun i hi ↦ ?_) ?_
        · rw [list_getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega),
            list_getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega)]
          simp only [List.getElem_ofFn, Decomp.relabel_pm, permBits_refl 4 _ (d.pm_lt _)]
          have hne1 : (⟨i, by omega⟩ : Fin M) ≠ q1 := mt (congrArg Fin.val) (by dsimp [q1]; omega)
          have hne2 : (⟨i, by omega⟩ : Fin M) ≠ q2 := mt (congrArg Fin.val) (by dsimp [q2]; omega)
          simp [πM, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · rw [list_getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega),
            list_getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega)]
          simp only [List.getElem_ofFn, Decomp.relabel_pm, permBits_refl 4 _ (d.pm_lt _)]
          rw [show πM.symm ⟨p - 1, by omega⟩ = q2 by simp [πM, q1]]
          rw [hpm_get (p - 1) (by omega)] at hps; rw [← hps]; exact hlt
      have hfalse := hmin πM (Equiv.refl _) (Equiv.refl _) hem'
      rw [hlex] at hfalse; cases hfalse
    · simp [beq_false_of_ne heq]
  have hs4_ne : s4Step s nu ≠ none := by
    intro hnone
    obtain ⟨a, b, ha_ge, hab, hsa, hsb⟩ := s4Step_none_spec (d.pm_lt _) hm.hnu_le hnone
    let σF : Equiv.Perm (Fin 4) := Equiv.swap a b
    have hem' : List.ofFn (d.relabel (Equiv.refl _) (Equiv.refl _) σF
        (fun _ ↦ Equiv.refl _)).em = em := by
      rw [← hem]; refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
      simp only [List.getElem_ofFn, Decomp.relabel_em, Equiv.refl_symm, Equiv.refl_apply,
        permBits_refl E _ (d.em_lt _)]
    have hlex : listLexLt (List.ofFn (d.relabel (Equiv.refl _) (Equiv.refl _) σF
        (fun _ ↦ Equiv.refl _)).pm) (List.ofFn d.pm) = true := by
      refine listLexLt_of_first_diff (p := p) (by simp [hp_lt]) (by simp) (fun i hi ↦ ?_) ?_
      · rw [list_getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega),
          list_getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega)]
        simp only [List.getElem_ofFn, Decomp.relabel_pm, Equiv.refl_symm, Equiv.refl_apply]
        apply Nat.eq_of_testBit_eq; intro bit
        by_cases hbit : bit < 4
        · rw [testBit_permBits 4 σF _ ⟨bit, hbit⟩]
          have hno : ∀ c : Fin 4, nu ≤ c.1 → (d.pm ⟨i, by omega⟩).testBit c.1 = false :=
            fun c hc ↦ Bool.eq_false_iff.mpr fun htb ↦ by
              have := (hm.hnu c).mpr ⟨i, hi, by rw [hpm_get i (by omega)]; exact htb⟩; omega
          by_cases h1 : (⟨bit, hbit⟩ : Fin 4) = a
          · have h1v : bit = a.1 := congrArg Fin.val h1
            rw [h1, h1v, Equiv.symm_swap, Equiv.swap_apply_left, hno b (by omega), hno a ha_ge]
          · by_cases h2 : (⟨bit, hbit⟩ : Fin 4) = b
            · have h2v : bit = b.1 := congrArg Fin.val h2
              rw [h2, h2v, Equiv.symm_swap, Equiv.swap_apply_right, hno a ha_ge, hno b (by omega)]
            · simp [σF, Equiv.swap_apply_of_ne_of_ne h1 h2]
        · have hle4 : 2 ^ 4 ≤ 2 ^ bit := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (permBits_lt 4 _ _) hle4),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (d.pm_lt _) hle4)]
      · rw [list_getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega),
          list_getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega)]
        simp only [List.getElem_ofFn, Decomp.relabel_pm, Equiv.refl_symm, Equiv.refl_apply]
        have hdec : ∀ (x : Fin 16) (a0 b0 : Fin 4),
            a0.1 < b0.1 → x.1.testBit a0.1 = false → x.1.testBit b0.1 = true →
            permBits 4 (Equiv.swap a0 b0) x.1 < x.1 := by decide
        exact hdec ⟨s, d.pm_lt _⟩ a b hab hsa hsb
    have hfalse := hmin (Equiv.refl _) (Equiv.refl _) σF hem'
    rw [hlex] at hfalse; cases hfalse
  rcases Option.ne_none_iff_exists'.mp hs4_ne with ⟨nu', hs4_eq⟩
  obtain ⟨_, hnu'_le, hnu'_iff⟩ := s4Step_some_spec (d.pm_lt _) hm.hnu_le hs4_eq
  set remNZ := (em.drop (p + 1)).countP (fun x ↦ x != 0)
  have hfc_bound : ∀ (F : Fin 4) (fc : ℕ),
      fc = (((List.ofFn d.pm).take p).filter fun x ↦ x.testBit F.1).length →
      let nc := fc + (if s.testBit F.1 then 1 else 0)
      nc ≤ E ∧ E ≤ nc + remNZ := fun F fc hfc ↦ by
    have hnc : fc + (if s.testBit F.1 then 1 else 0) =
        (((List.ofFn d.pm).take (p + 1)).filter fun x ↦ x.testBit F.1).length := by
      rw [hfc, length_filter_take_succ (List.ofFn d.pm) p (by simp [hp_lt]), hpm_get p hp_lt]
    have hsplit : E = (((List.ofFn d.pm).take (p + 1)).filter fun x ↦ x.testBit F.1).length +
        (((List.ofFn d.pm).drop (p + 1)).filter fun x ↦ x.testBit F.1).length := by
      conv_lhs => rw [← fam_miss_count hME d F,
        ← List.take_append_drop (p + 1) (List.ofFn d.pm), List.filter_append, List.length_append]
    have hdrop_le :
        (((List.ofFn d.pm).drop (p + 1)).filter fun x ↦ x.testBit F.1).length ≤ remNZ := by
      rw [← List.countP_eq_length_filter]
      refine countP_testBit_le_countP_ne_zero F (em.drop (p + 1)) ((List.ofFn d.pm).drop (p + 1))
        (by simp [hlen_em]) fun i hi htb ↦ ?_
      have hiM : p + 1 + i < M := by simp only [List.length_drop, hlen_em] at hi; omega
      simp only [List.getElem_drop, List.getElem_ofFn, bne_iff_ne] at htb ⊢
      intro h0
      have h0' : d.em ⟨p + 1 + i, hiM⟩ = 0 := by
        have := hem_get (p + 1 + i) hiM
        rw [list_getD_eq_getElem _ _ (by omega)] at this; rw [← this, h0]
      have hp0 : pop4 (d.pm ⟨p + 1 + i, hiM⟩) = 0 := by
        rw [d.pm_popcount_eq_em_popcount hE4 hg.1, h0']; rfl
      have hpm0 : d.pm ⟨p + 1 + i, hiM⟩ = 0 :=
        (by decide : ∀ x : Fin 16, pop4 x.1 = 0 → x.1 = 0) ⟨d.pm ⟨p + 1 + i, hiM⟩, d.pm_lt _⟩ hp0
      rw [hpm0] at htb; simp at htb
    dsimp only; omega
  obtain ⟨hnc0_le, hnc0_ge⟩ := hfc_bound 0 fc0 hm.hfc0
  obtain ⟨hnc1_le, hnc1_ge⟩ := hfc_bound 1 fc1 hm.hfc1
  obtain ⟨hnc2_le, hnc2_ge⟩ := hfc_bound 2 fc2 hm.hfc2
  obtain ⟨hnc3_le, hnc3_ge⟩ := hfc_bound 3 fc3 hm.hfc3
  set lh' := updLh lh e s
  set deadLh := deadLhMask E (emOrMask (em.drop (p + 1)))
  have hlh'_iff : ∀ r F : Fin 4,
      lh'.testBit (4 * r.1 + F.1) = true ↔
        ∃ i < p + 1, (em.getD i 0).testBit r.1 = true ∧
          ((List.ofFn d.pm).getD i 0).testBit F.1 = true := fun r F ↦ by
    rw [testBit_updLh (d.pm_lt _) r F, Bool.or_eq_true, Bool.and_eq_true, hm.hlh r F]
    constructor
    · rintro (⟨i, hi, h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨i, by omega, h1, h2⟩
      · exact ⟨p, Nat.lt_succ_self p, by rw [hem_get p hp_lt, he_eq]; exact h1,
          by rw [hpm_get p hp_lt]; exact h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      by_cases hip : i < p
      · exact Or.inl ⟨i, hip, h1, h2⟩
      · rw [show i = p by omega] at h1 h2
        rw [hem_get p hp_lt, he_eq] at h1; rw [hpm_get p hp_lt] at h2; exact Or.inr ⟨h1, h2⟩
  have hdead_ok : (lh' &&& deadLh) = deadLh := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi16 : i < 16
    · have heq : 4 * (i / 4) + (i % 4) = i := by omega
      rw [← heq, testBit_deadLhMask hE4 ⟨i / 4, by omega⟩ ⟨i % 4, by omega⟩]
      cases hb : (decide (i / 4 < E) && !(emOrMask (em.drop (p + 1))).testBit (i / 4))
      · simp
      · simp only [Bool.and_true]
        rw [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true'] at hb
        rw [(hlh'_iff ⟨i / 4, by omega⟩ ⟨i % 4, by omega⟩).mpr]
        obtain ⟨q, hq1, hq2⟩ := d.line_hit_exists ⟨i / 4, hb.1⟩ ⟨i % 4, by omega⟩
        have hq_lt : q.1 < p + 1 := by
          by_contra hge
          have hidx : q.1 - (p + 1) < (em.drop (p + 1)).length := by
            simp only [List.length_drop, hlen_em]; omega
          have hmem : em[q.1]'(by omega) ∈ em.drop (p + 1) := by
            simpa [Nat.add_sub_cancel' (show p + 1 ≤ q.1 by omega)] using List.getElem_mem hidx
          have htb : (emOrMask (em.drop (p + 1))).testBit (i / 4) = true := by
            rw [testBit_emOrMask]
            exact ⟨em[q.1]'(by omega), hmem, by
              have := hem_get q.1 q.2; rw [list_getD_eq_getElem _ _ (by omega)] at this
              rw [this]; exact hq1⟩
          rw [htb] at hb; cases hb.2
        exact ⟨q.1, hq_lt, by rw [hem_get q.1 q.2]; exact hq1, by rw [hpm_get q.1 q.2]; exact hq2⟩
    · have hdlt : deadLh < 2 ^ i := lt_of_lt_of_le
        (deadLhMask_eq_deadLineHitMask hE4 _ ▸ deadLineHitMask_lt E 4 _)
        (Nat.pow_le_pow_right (by omega) (by omega))
      simp [Nat.testBit_lt_two_pow hdlt]
  refine ⟨nu', hs_mem, hs_minS, hs4_eq, ?_, ?_, ?_⟩
  · simp only [bit01, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨decide_eq_true hnc0_le, decide_eq_true hnc0_ge⟩, decide_eq_true hnc1_le⟩,
      decide_eq_true hnc1_ge⟩, decide_eq_true hnc2_le⟩, decide_eq_true hnc2_ge⟩,
      decide_eq_true hnc3_le⟩, decide_eq_true hnc3_ge⟩
  · simp [hdead_ok]
  · exact {
      hp := by omega
      hrev := by
        rw [List.reverse_cons, hm.hrev, List.take_succ_eq_append_getElem (by simp [hp_lt]),
          List.getElem_ofFn]
      hprev := fun _ ↦ ⟨by rw [Nat.add_sub_cancel, hem_get p hp_lt, he_eq],
        by rw [Nat.add_sub_cancel, hpm_get p hp_lt]⟩
      hprev0 := fun h0 ↦ by omega
      hnu_le := hnu'_le
      hnu := fun F ↦ by
        rw [hnu'_iff F, hm.hnu F]
        constructor
        · rintro (⟨i, hi, htb⟩ | htb)
          · exact ⟨i, by omega, htb⟩
          · exact ⟨p, Nat.lt_succ_self p, by rw [hpm_get p hp_lt]; exact htb⟩
        · rintro ⟨i, hi, htb⟩
          by_cases hip : i < p
          · exact Or.inl ⟨i, hip, htb⟩
          · rw [show i = p by omega, hpm_get p hp_lt] at htb; exact Or.inr htb
      hfc0 := by rw [hm.hfc0, length_filter_take_succ _ p (by simp [hp_lt]), hpm_get p hp_lt]; rfl
      hfc1 := by rw [hm.hfc1, length_filter_take_succ _ p (by simp [hp_lt]), hpm_get p hp_lt]; rfl
      hfc2 := by rw [hm.hfc2, length_filter_take_succ _ p (by simp [hp_lt]), hpm_get p hp_lt]; rfl
      hfc3 := by rw [hm.hfc3, length_filter_take_succ _ p (by simp [hp_lt]), hpm_get p hp_lt]; rfl
      hlh := hlh'_iff
    }

/-- Key lemma: if `d` is lexicographically minimal in its `(πM, σE, σF)`-orbit fixing `em` and
`checkMLoop` succeeds from a matching state `MStateMatch`, then `List.ofFn d.pm ∈ st.1`. -/
public theorem checkMLoop_mem_of_min {M E H : ℕ} {hME : M = 9 + E} (hE : E = 3 ∨ E = 4)
    {d : Decomp M E} (hg : DecompGood hME d) {em : List ℕ} (hem : List.ofFn d.em = em)
    (hH : H ≤ em.length)
    (hhi : ∀ x ∈ em.take H, 2 ≤ pop4 x) (hlo : ∀ x ∈ em.drop H, pop4 x < 2)
    (hzt : zeroTailOk em = true)
    (hmin : ∀ (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E)) (σF : Equiv.Perm (Fin 4)),
      let d' := d.relabel πM σE σF (fun _ ↦ Equiv.refl _)
      List.ofFn d'.em = em → listLexLt (List.ofFn d'.pm) (List.ofFn d.pm) = false) :
    ∀ (p prevE prevS nu fc0 fc1 fc2 fc3 lh : ℕ) (revPref : List ℕ)
      (st st' : List (List ℕ) × List ℕ),
      MStateMatch M E em (List.ofFn d.pm) p prevE prevS nu fc0 fc1 fc2 fc3 lh revPref →
      checkMLoop E H em (em.take H) (buildEmInfo E (em.drop p))
        p prevE prevS nu fc0 fc1 fc2 fc3 lh revPref st = some st' →
      List.ofFn d.pm ∈ st.1 := by
  have hE4 : E ≤ 4 := by omega
  have hlen_em : em.length = M := by rw [← hem]; simp
  have hem_get : ∀ i (hi : i < M), em.getD i 0 = d.em ⟨i, hi⟩ := fun i hi ↦ by
    rw [← hem, list_getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  have hpm_get : ∀ i (hi : i < M), (List.ofFn d.pm).getD i 0 = d.pm ⟨i, hi⟩ := fun i hi ↦ by
    rw [list_getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  intro p
  induction hrem : M - p generalizing p with
  | zero =>
    intro prevE prevS nu fc0 fc1 fc2 fc3 lh revPref st st' hm h
    have hpM : p = M := by have := hm.hp; omega
    subst p
    rw [List.drop_of_length_le (by omega)] at h
    simp only [buildEmInfo, checkMLoop] at h
    cases haH : checkAfterH E H em (em.take H) M revPref st with
    | none => simp [haH] at h
    | some res =>
      rcases res with ⟨_ | _, st1⟩
      · exact absurd haH (checkAfterH_not_false hem hH hE4 hhi hlo hmin hm.hrev)
      · simp only [haH] at h
        have htakeM : (List.ofFn d.pm).take M = List.ofFn d.pm := List.take_of_length_le (by simp)
        have hfc0 : fc0 = E := by rw [hm.hfc0, htakeM]; exact fam_miss_count hME d 0
        have hfc1 : fc1 = E := by rw [hm.hfc1, htakeM]; exact fam_miss_count hME d 1
        have hfc2 : fc2 = E := by rw [hm.hfc2, htakeM]; exact fam_miss_count hME d 2
        have hfc3 : fc3 = E := by rw [hm.hfc3, htakeM]; exact fam_miss_count hME d 3
        have hlh_ok : (lh &&& ((1 <<< (4 * E)) - 1)) = (1 <<< (4 * E)) - 1 :=
          lh_full_ok fun r F ↦ by
            rw [(hm.hlh ⟨r.1, by omega⟩ F).mpr]
            obtain ⟨q, hq1, hq2⟩ := d.line_hit_exists r F
            exact ⟨q.1, q.2, by rw [hem_get q.1 q.2]; exact hq1, by rw [hpm_get q.1 q.2]; exact hq2⟩
        simp only [hfc0, hfc1, hfc2, hfc3, hlh_ok, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          hm.hrev, htakeM] at h
        exact checkAfterH_sub haH _ (checkMLeaf_mem_of_min hem hmin h)
  | succ k ih =>
    intro prevE prevS nu fc0 fc1 fc2 fc3 lh revPref st st' hm h
    have hp_lt : p < M := by omega
    have hdrop_cons : em.drop p = em[p]'(by omega) :: em.drop (p + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop_cons] at h
    simp only [buildEmInfo, checkMLoop] at h
    obtain ⟨st1, haH⟩ : ∃ st1, checkAfterH E H em (em.take H) p revPref st = some (true, st1) := by
      cases hc : checkAfterH E H em (em.take H) p revPref st with
      | none => simp [hc] at h
      | some res =>
        rcases res with ⟨_ | _, st1⟩
        · exact absurd hc (checkAfterH_not_false hem hH hE4 hhi hlo hmin hm.hrev)
        · exact ⟨st1, rfl⟩
    simp only [haH] at h
    have hsub1 := checkAfterH_sub haH
    set e := em[p]'(by omega)
    set s := d.pm ⟨p, hp_lt⟩
    have he_eq : d.em ⟨p, hp_lt⟩ = e := by
      have := hem_get p hp_lt
      rw [list_getD_eq_getElem _ _ (by omega)] at this; exact this.symm
    by_cases hd0 : pop4 e = 0
    · have hzero16 : ∀ x : Fin 16, pop4 x.1 = 0 → x.1 = 0 := by decide
      have he0 : e = 0 :=
        hzero16 ⟨e, lt_of_lt_of_le (he_eq ▸ d.em_lt _) (Nat.pow_le_pow_right (by omega) hE4)⟩ hd0
      have hzt_p := zeroTailOk_drop hzt p
      rw [hdrop_cons] at hzt_p
      simp only [zeroTailOk, he0, beq_self_eq_true, ↓reduceIte, List.all_eq_true,
        beq_iff_eq] at hzt_p
      have htail_em0 : ∀ i (hi : i < M), p ≤ i → d.em ⟨i, hi⟩ = 0 := fun i hi hpi ↦ by
        by_cases hpe : i = p
        · subst hpe; rw [he_eq, he0]
        · have hidx : i - (p + 1) < (em.drop (p + 1)).length := by
            simp only [List.length_drop]; omega
          have hmem : em[i]'(by omega) ∈ em.drop (p + 1) := by
            simpa [Nat.add_sub_cancel' (show p + 1 ≤ i by omega)] using List.getElem_mem hidx
          have := hem_get i hi; rw [list_getD_eq_getElem _ _ (by omega)] at this
          rw [← this, hzt_p _ hmem]
      have htail_pm0 : ∀ i (hi : i < M), p ≤ i → d.pm ⟨i, hi⟩ = 0 := fun i hi hpi ↦
        hzero16 ⟨d.pm ⟨i, hi⟩, d.pm_lt _⟩ (by
          rw [d.pm_popcount_eq_em_popcount hE4 hg.1, htail_em0 i hi hpi]; rfl)
      have hfull_eq :
          revPref.reverse ++ List.replicate (1 + (buildEmInfo E (em.drop (p + 1))).length) 0 =
            List.ofFn d.pm := by
        have hblen : ∀ L : List ℕ, (buildEmInfo E L).length = L.length := fun L ↦ by
          induction L <;> simp [buildEmInfo, *]
        rw [hm.hrev, hblen, List.length_drop, hlen_em]
        refine List.ext_getElem (by
          simp only [List.length_append, List.length_take, List.length_ofFn,
            List.length_replicate]; omega) fun i hi₁ hi₂ ↦ ?_
        have hiM : i < M := by simpa using hi₂
        rw [List.getElem_ofFn]
        by_cases hip : i < p
        · rw [List.getElem_append_left (by simp only [List.length_take, List.length_ofFn]; omega),
            List.getElem_take, List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp only [List.length_take, List.length_ofFn]; omega),
            List.getElem_replicate]
          exact (htail_pm0 i hiM (by omega)).symm
      have hsub_fc : ∀ k : ℕ, ((List.ofFn d.pm).take p).filter (fun x ↦ x.testBit k) =
          (List.ofFn d.pm).filter (fun x ↦ x.testBit k) := fun k ↦ by
        conv_rhs => rw [← List.take_append_drop p (List.ofFn d.pm), List.filter_append]
        have hnil : ((List.ofFn d.pm).drop p).filter (fun x ↦ x.testBit k) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx ↦ by
            rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
            simp only [List.getElem_drop, List.getElem_ofFn]
            rw [htail_pm0 (p + j) (by simp only [List.length_drop, List.length_ofFn] at hj; omega)
              (by omega)]; simp
        rw [hnil, List.append_nil]
      have hfc0 : fc0 = E := by rw [hm.hfc0, hsub_fc 0]; exact fam_miss_count hME d 0
      have hfc1 : fc1 = E := by rw [hm.hfc1, hsub_fc 1]; exact fam_miss_count hME d 1
      have hfc2 : fc2 = E := by rw [hm.hfc2, hsub_fc 2]; exact fam_miss_count hME d 2
      have hfc3 : fc3 = E := by rw [hm.hfc3, hsub_fc 3]; exact fam_miss_count hME d 3
      have hlh_ok : (lh &&& ((1 <<< (4 * E)) - 1)) = (1 <<< (4 * E)) - 1 := lh_full_ok fun r F ↦ by
        rw [(hm.hlh ⟨r.1, by omega⟩ F).mpr]
        obtain ⟨q, hq1, hq2⟩ := d.line_hit_exists r F
        have hqp : q.1 < p := by
          by_contra hge; rw [htail_em0 q.1 q.2 (by omega)] at hq1; simp at hq1
        exact ⟨q.1, hqp, by rw [hem_get q.1 q.2]; exact hq1, by rw [hpm_get q.1 q.2]; exact hq2⟩
      simp only [hd0, beq_self_eq_true, ↓reduceIte, hfc0, hfc1, hfc2, hfc3, hlh_ok,
        Bool.and_self, hfull_eq] at h
      exact hsub1 _ (checkMLeaf_mem_of_min hem hmin h)
    · simp only [beq_false_of_ne hd0, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨nu', hs_mem, hs_minS, hs4_eq, hfc_true, hdead_false, hm'⟩ :=
        mStateMatch_step (hME := hME) hE hg hem hmin hp_lt hm
      set remNZ := (em.drop (p + 1)).countP (fun x ↦ x != 0)
      set deadLh := deadLhMask E (emOrMask (em.drop (p + 1)))
      set minS := if e == prevE then prevS else 0
      suffices hwalk : ∀ (ss : List ℕ) (cur cur' : List (List ℕ) × List ℕ), s ∈ ss →
          checkMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh
            (fun s1 nu1 nc0 nc1 nc2 nc3 lh1 cur1 ↦
              checkMLoop E H em (em.take H) (buildEmInfo E (em.drop (p + 1)))
                (p + 1) e s1 nu1 nc0 nc1 nc2 nc3 lh1 (s1 :: revPref) cur1)
            ss cur = some cur' →
          List.ofFn d.pm ∈ cur.1 by
        exact hsub1 _ (hwalk (subsOfPop (pop4 e)) st1 st' hs_mem h)
      intro ss
      induction ss with
      | nil => intro _ _ hmem _; cases hmem
      | cons s0 ss' ihs =>
        intro cur cur' hmem hl
        simp only [checkMSubs] at hl
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hs_minS), hs4_eq] at hl
          dsimp only at hl; rw [hfc_true, hdead_false] at hl
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
          cases hrec : checkMLoop E H em (em.take H) (buildEmInfo E (em.drop (p + 1)))
              (p + 1) e s nu' (fc0 + bit01 s 0) (fc1 + bit01 s 1)
              (fc2 + bit01 s 2) (fc3 + bit01 s 3) (updLh lh e s) (s :: revPref) cur with
          | none => simp [hrec] at hl
          | some cur1 =>
            exact ih (p + 1) (by omega) e s nu' _ _ _ _ _ (s :: revPref) cur cur1 hm' hrec
        · split at hl <;> [exact ihs cur cur' hmem' hl; skip]
          split at hl
          · exact ihs cur cur' hmem' hl
          · rename_i nu0 _
            split at hl <;> [exact ihs cur cur' hmem' hl; skip]
            split at hl <;> [exact ihs cur cur' hmem' hl; skip]
            cases hrec : checkMLoop E H em (em.take H) (buildEmInfo E (em.drop (p + 1)))
                (p + 1) e s0 nu0 (fc0 + bit01 s0 0) (fc1 + bit01 s0 1)
                (fc2 + bit01 s0 2) (fc3 + bit01 s0 3) (updLh lh e s0) (s0 :: revPref) cur with
            | none => simp [hrec] at hl
            | some cur1 =>
              simp only [hrec] at hl
              exact checkMLoop_sub E H em (em.take H) (buildEmInfo E (em.drop (p + 1)))
                (p + 1) e s0 nu0 _ _ _ _ _ (s0 :: revPref) cur cur1 hrec _
                (ihs cur1 cur' hmem' hl)

/-- Every `DecompGood` configuration `d` with `List.ofFn d.em = em` relabels to a
lexicographically minimal representative `d0` in its `(πM, σE, σF)`-orbit fixing `em`. -/
public theorem exists_min_pm {M E : ℕ} {hME : M = 9 + E} {em : List ℕ}
    {d : Decomp M E} (hg : DecompGood hME d) (hem : List.ofFn d.em = em) :
    ∃ d0 : Decomp M E, DecompGood hME d0 ∧ List.ofFn d0.em = em ∧
      ∀ (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E)) (σF : Equiv.Perm (Fin 4)),
        let d' := d0.relabel πM σE σF (fun _ ↦ Equiv.refl _)
        List.ofFn d'.em = em → listLexLt (List.ofFn d'.pm) (List.ofFn d0.pm) = false := by
  let P : ℕ → Prop := fun v ↦
    ∃ (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E)) (σF : Equiv.Perm (Fin 4)),
      let d1 := d.relabel πM σE σF (fun _ ↦ Equiv.refl _)
      List.ofFn d1.em = em ∧ radixValBE 16 (List.ofFn d1.pm) = v
  have hne : ∃ v, P v := by
    refine ⟨radixValBE 16 (List.ofFn d.pm), Equiv.refl _, Equiv.refl _, Equiv.refl _, ?_, ?_⟩
    · rw [← hem]; refine List.ext_getElem (by simp) fun i _ _ ↦ by
        simp [Decomp.relabel_em, permBits_refl E _ (d.em_lt _)]
    · congr 1; refine List.ext_getElem (by simp) fun i _ _ ↦ by
        simp [Decomp.relabel_pm, permBits_refl 4 _ (d.pm_lt _)]
  classical
  obtain ⟨πM0, σE0, σF0, hem0, hv0⟩ := Nat.find_spec hne
  refine ⟨d.relabel πM0 σE0 σF0 (fun _ ↦ Equiv.refl _),
    hg.relabel πM0 σE0 σF0 (fun _ ↦ Equiv.refl _), hem0, ?_⟩
  intro πM σE σF d' hem'
  cases hlex : listLexLt (List.ofFn d'.pm)
      (List.ofFn (d.relabel πM0 σE0 σF0 (fun _ ↦ Equiv.refl _)).pm)
  · rfl
  · exfalso
    have hlt : radixValBE 16 (List.ofFn d'.pm) <
        radixValBE 16 (List.ofFn (d.relabel πM0 σE0 σF0 (fun _ ↦ Equiv.refl _)).pm) :=
      (listLexLt_iff_radixValBE_lt (b := 16) _ _ (by simp)
        (fun x hx ↦ by rw [List.mem_ofFn] at hx; rcases hx with ⟨q, rfl⟩; exact d'.pm_lt q)
        (fun x hx ↦ by
          rw [List.mem_ofFn] at hx; rcases hx with ⟨q, rfl⟩
          exact (d.relabel _ _ _ _).pm_lt q)).mp hlex
    rw [hv0] at hlt
    have hcomp : ∃ (πM1 : Equiv.Perm (Fin M)) (σE1 : Equiv.Perm (Fin E))
        (σF1 : Equiv.Perm (Fin 4)),
        let d1 := d.relabel πM1 σE1 σF1 (fun _ ↦ Equiv.refl _)
        List.ofFn d1.em = List.ofFn d'.em ∧ List.ofFn d1.pm = List.ofFn d'.pm := by
      refine ⟨πM0.trans πM, σE0.trans σE, σF0.trans σF, ?_, ?_⟩ <;>
        refine List.ext_getElem (by simp) fun i _ _ ↦ by
          simp [d', Decomp.relabel_em, Decomp.relabel_pm, permBits_trans]
    obtain ⟨πM1, σE1, σF1, hem1, hpm1⟩ := hcomp
    exact Nat.find_min hne hlt ⟨πM1, σE1, σF1, hem1.trans hem', by rw [hpm1]⟩

/-- **Stage-2 Completeness Theorem**: if `checkAllM E H em canonMs wits = true`, then any
`DecompGood` configuration `d` with `List.ofFn d.em = em` can be relabeled (fixing line `0`
and keeping `List.ofFn d'.em = em`) so that `List.ofFn d'.pm ∈ canonMs`. -/
public theorem exists_canonM {M E H : ℕ} {hME : M = 9 + E} (hE : E = 3 ∨ E = 4)
    {em : List ℕ} {canonMs : List (List ℕ)} {wits : List ℕ}
    (hchk : checkAllM E H em canonMs wits = true)
    {d : Decomp M E} (hg : DecompGood hME d) (hem : List.ofFn d.em = em) :
    ∃ d' : Decomp M E, DecompGood hME d' ∧
      List.ofFn d'.em = em ∧ List.ofFn d'.pm ∈ canonMs := by
  simp only [checkAllM, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, hH⟩, hhi⟩, hlo⟩, hzt⟩, hloop⟩
  cases hres : checkMLoop E H em (em.take H) (buildEmInfo E em) 0 999 0 0 0 0 0 0 0 []
      (canonMs, wits) with
  | none => simp [hres] at hloop
  | some st' =>
    rcases st' with ⟨c', w'⟩
    obtain ⟨d0, hg0, hem0, hmin0⟩ := exists_min_pm hg hem
    have hm0 : MStateMatch M E em (List.ofFn d0.pm) 0 999 0 0 0 0 0 0 0 [] :=
      ⟨Nat.zero_le M, rfl, fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ rfl, by omega,
        fun F ↦ by simp, rfl, rfl, rfl, rfl, fun r F ↦ by simp⟩
    exact ⟨d0, hg0, hem0, checkMLoop_mem_of_min (hME := hME) hE hg0 hem0 hH hhi hlo hzt hmin0
      0 999 0 0 0 0 0 0 0 [] (canonMs, wits) (c', w') hm0 (by simpa using hres)⟩

end PaperLib.PointConfiguration
