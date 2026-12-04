/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweMask

import PaperLib.Data.List.LexOrder

/-!
# Depth-Split Stage-2 (`M`-Tuple) Enumeration Soundness

When the Stage-2 search tree of `PaperLib.PointConfiguration.checkAllM` branches too broadly for a
single evaluation pass, expanding its first `D` steps into explicit depth-`D` state snapshots
(`MState`) allows each resulting subtree to be verified independently via `checkMLoop`. This module
defines the `K = 4`, `E ≤ 4` depth-`D` prefix enumerator (`expandMSubs`, `expandMLoop`) and proves
the split completeness theorem `exists_canonM_split`. All results are proved under standard Lean
axioms.

## Main definitions

- `PaperLib.PointConfiguration.MState`: snapshot of the `K = 4` Stage-2 DFS state at depth `D`.
- `PaperLib.PointConfiguration.expandMSubs`: step-wise candidate collector filtering by `s ≥ minS`,
  `s4Step`, family-count window, and `deadLhMask` coverage (assuming `K = 4`, `E ≤ 4`).
- `PaperLib.PointConfiguration.expandMLoop`: depth-`D` prefix enumerator over `buildEmInfo E em`.

## Main results

- `PaperLib.PointConfiguration.expandMSubs_nil`: base equation of `expandMSubs` on `[]`.
- `PaperLib.PointConfiguration.exists_canonM_split`: soundness of verifying `checkMLoop`
  independently on every depth-`D` state produced by `expandMLoop`.

## References

- J. Bokowski and L. Schewe, *There are no realizable `15_4`- and `16_4`-configurations*,
  Rev. Roumaine Math. Pures Appl. **50** (2005), 483–493.
- J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations `(n_4)`*,
  Computational Geometry **46** (2013), 532–540, DOI `10.1016/j.comgeo.2011.11.001`.
-/

namespace PaperLib.PointConfiguration

/-- Snapshot of the Stage-2 DFS state (`K = 4` families) at a prefix split depth `D`. -/
public structure MState where
  /-- Previous `em` mask (`999` at depth `0`). -/
  prevE : ℕ
  /-- Previous `pm` mask (`0` at depth `0`). -/
  prevS : ℕ
  /-- Number of distinct family indices introduced so far (`≤ 4`). -/
  nu : ℕ
  /-- Count of family `0` missing-point occurrences so far. -/
  fc0 : ℕ
  /-- Count of family `1` missing-point occurrences so far. -/
  fc1 : ℕ
  /-- Count of family `2` missing-point occurrences so far. -/
  fc2 : ℕ
  /-- Count of family `3` missing-point occurrences so far. -/
  fc3 : ℕ
  /-- Packed `16`-bit mask of `(E-line, family)` incidences seen so far. -/
  lh : ℕ
  /-- Reversed prefix `[pm (D - 1), ..., pm 0]`. -/
  revPref : List ℕ
  deriving DecidableEq

/-- Collect all states produced by `recStep` on candidate subsets `ss` passing the Stage-2 filters
(`s ≥ minS`, `s4Step`, family-count window, and `updLh`/`deadLh` coverage). Assumes `K = 4`
families on line `0` and `E ≤ 4` auxiliary lines. -/
@[expose] public def expandMSubs (E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh : ℕ)
    (recStep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List MState) : List ℕ → List MState
  | [] => []
  | s :: ss' =>
    if s < minS then expandMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss'
    else
      match s4Step s nu with
      | none => expandMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss'
      | some nu' =>
        let nc0 := fc0 + bit01 s 0
        let nc1 := fc1 + bit01 s 1
        let nc2 := fc2 + bit01 s 2
        let nc3 := fc3 + bit01 s 3
        let fcOk :=
          nc0 ≤ E && E ≤ nc0 + remNZ && nc1 ≤ E && E ≤ nc1 + remNZ &&
          nc2 ≤ E && E ≤ nc2 + remNZ && nc3 ≤ E && E ≤ nc3 + remNZ
        if !fcOk then expandMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss'
        else
          let lh' := updLh lh e s
          if (lh' &&& deadLh) != deadLh then
            expandMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss'
          else
            recStep s nu' nc0 nc1 nc2 nc3 lh' ++
              expandMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss'

/-- Base case of `expandMSubs` on an empty subset list. -/
@[simp] public theorem expandMSubs_nil (E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh : ℕ)
    (recStep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List MState) :
    expandMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep [] = [] := rfl

/-- Expand the first `depth` steps of the Stage-2 DFS constraints (`K = 4` families, `E ≤ 4`
auxiliary lines, `pop4` popcounts) along `buildEmInfo E em` into a list of `MState`s. -/
@[expose] public def expandMLoop (E : ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → List MState
  | _, prevE, prevS, nu, fc0, fc1, fc2, fc3, lh, revPref, 0 =>
    [⟨prevE, prevS, nu, fc0, fc1, fc2, fc3, lh, revPref⟩]
  | [], _, _, _, _, _, _, _, _, _, _ + 1 => []
  | (e, remNZ, deadLh) :: rest, prevE, prevS, nu, fc0, fc1, fc2, fc3, lh, revPref, k + 1 =>
    let minS := if e == prevE then prevS else 0
    expandMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh
      (fun s nu' nc0 nc1 nc2 nc3 lh' ↦
        expandMLoop E rest e s nu' nc0 nc1 nc2 nc3 lh' (s :: revPref) k)
      (subsOfPop (pop4 e))

private lemma expandMSubs_mem {E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh s nu' : ℕ}
    {recStep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List MState}
    {ss : List ℕ} {st : MState}
    (hs_mem : s ∈ ss)
    (hs_minS : ¬(s < minS))
    (hs4 : s4Step s nu = some nu')
    (hfc : (fc0 + bit01 s 0 ≤ E && E ≤ fc0 + bit01 s 0 + remNZ &&
            fc1 + bit01 s 1 ≤ E && E ≤ fc1 + bit01 s 1 + remNZ &&
            fc2 + bit01 s 2 ≤ E && E ≤ fc2 + bit01 s 2 + remNZ &&
            fc3 + bit01 s 3 ≤ E && E ≤ fc3 + bit01 s 3 + remNZ) = true)
    (hdead : ((updLh lh e s &&& deadLh) != deadLh) = false)
    (hst : st ∈ recStep s nu' (fc0 + bit01 s 0) (fc1 + bit01 s 1)
      (fc2 + bit01 s 2) (fc3 + bit01 s 3) (updLh lh e s)) :
    st ∈ expandMSubs E e remNZ deadLh minS nu fc0 fc1 fc2 fc3 lh recStep ss := by
  induction ss with
  | nil => cases hs_mem
  | cons s0 ss' ih =>
    simp only [expandMSubs]
    rcases List.mem_cons.mp hs_mem with rfl | hs'
    · simp only [hs_minS, ↓reduceIte, hs4]
      rw [hfc]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdead]
      exact List.mem_append_left _ hst
    · split
      · exact ih hs'
      · split
        · exact ih hs'
        · split
          · exact ih hs'
          · split
            · exact ih hs'
            · exact List.mem_append_right _ (ih hs')

private lemma expandMLoop_mem {M E : ℕ} {hME : M = 9 + E} (hE : E = 3 ∨ E = 4)
    {d : Decomp M E} (hg : DecompGood hME d) {em : List ℕ} (hem : List.ofFn d.em = em)
    (hmin : ∀ (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E)) (σF : Equiv.Perm (Fin 4)),
      let d' := d.relabel πM σE σF (fun _ ↦ Equiv.refl _)
      List.ofFn d'.em = em →
        PaperLib.Data.List.listLexLt (List.ofFn d'.pm) (List.ofFn d.pm) = false) :
    ∀ (k p prevE prevS nu fc0 fc1 fc2 fc3 lh : ℕ) (revPref : List ℕ),
      p + k ≤ M →
      MStateMatch M E em (List.ofFn d.pm) p prevE prevS nu fc0 fc1 fc2 fc3 lh revPref →
      ∃ st ∈ expandMLoop E (buildEmInfo E (em.drop p))
          prevE prevS nu fc0 fc1 fc2 fc3 lh revPref k,
        MStateMatch M E em (List.ofFn d.pm) (p + k)
          st.prevE st.prevS st.nu st.fc0 st.fc1 st.fc2 st.fc3 st.lh st.revPref := by
  have hlen_em : em.length = M := by rw [← hem]; simp
  intro k
  induction k with
  | zero =>
    intro p prevE prevS nu fc0 fc1 fc2 fc3 lh revPref _ hm
    exact ⟨⟨prevE, prevS, nu, fc0, fc1, fc2, fc3, lh, revPref⟩, by simp [expandMLoop], hm⟩
  | succ k ih =>
    intro p prevE prevS nu fc0 fc1 fc2 fc3 lh revPref hpk hm
    have hp_lt : p < M := by omega
    have hdrop_cons : em.drop p = em[p]'(by omega) :: em.drop (p + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop_cons]
    simp only [buildEmInfo_cons, expandMLoop]
    obtain ⟨nu', hs_mem, hs_minS, hs4_eq, hfc_true, hdead_false, hm'⟩ :=
      mStateMatch_step (hME := hME) hE hg hem hmin hp_lt hm
    obtain ⟨st, hst_mem, hst_match⟩ :=
      ih (p + 1) (em[p]'(by omega)) (d.pm ⟨p, hp_lt⟩) nu'
        (fc0 + bit01 (d.pm ⟨p, hp_lt⟩) 0) (fc1 + bit01 (d.pm ⟨p, hp_lt⟩) 1)
        (fc2 + bit01 (d.pm ⟨p, hp_lt⟩) 2) (fc3 + bit01 (d.pm ⟨p, hp_lt⟩) 3)
        (updLh lh (em[p]'(by omega)) (d.pm ⟨p, hp_lt⟩)) (d.pm ⟨p, hp_lt⟩ :: revPref)
        (by omega) hm'
    refine ⟨st, expandMSubs_mem hs_mem hs_minS hs4_eq hfc_true hdead_false hst_mem, ?_⟩
    rwa [show p + (k + 1) = p + 1 + k by omega]

/-- **Split Stage-2 Completeness Theorem**: if every depth-`D` state produced by `expandMLoop`
has a verified `checkMLoop` certificate whose canonical list is contained in `canonMs`, then any
`DecompGood` configuration `d` with `List.ofFn d.em = em` relabels to one with
`List.ofFn d'.pm ∈ canonMs`. -/
public theorem exists_canonM_split {M E H D : ℕ} {hME : M = 9 + E} (hE : E = 3 ∨ E = 4)
    {em : List ℕ} {canonMs : List (List ℕ)}
    (hH : H ≤ em.length) (hD : D ≤ em.length)
    (hhi : (em.take H).all (fun e ↦ 2 ≤ pop4 e) = true)
    (hlo : (em.drop H).all (fun e ↦ pop4 e < 2) = true)
    (hzt : zeroTailOk em = true)
    (hsplit : ∀ st ∈ expandMLoop E (buildEmInfo E em) 999 0 0 0 0 0 0 0 [] D,
      ∃ cs ws, (∀ x ∈ cs, x ∈ canonMs) ∧
        (checkMLoop E H em (em.take H) (buildEmInfo E (em.drop D)) D
          st.prevE st.prevS st.nu st.fc0 st.fc1 st.fc2 st.fc3 st.lh st.revPref
          (cs, ws)).isSome = true)
    {d : Decomp M E} (hg : DecompGood hME d) (hem : List.ofFn d.em = em) :
    ∃ d' : Decomp M E, DecompGood hME d' ∧
      List.ofFn d'.em = em ∧ List.ofFn d'.pm ∈ canonMs := by
  have hlen_em : em.length = M := by rw [← hem]; simp
  obtain ⟨d0, hg0, hem0, hmin0⟩ := exists_min_pm hg hem
  have hm0 : MStateMatch M E em (List.ofFn d0.pm) 0 999 0 0 0 0 0 0 0 [] :=
    ⟨Nat.zero_le M, rfl, fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ rfl, by omega,
      fun F ↦ by simp, rfl, rfl, rfl, rfl, fun r F ↦ by simp⟩
  obtain ⟨st, hst_mem, hst_match⟩ :=
    expandMLoop_mem (hME := hME) hE hg0 hem0 hmin0 D 0 999 0 0 0 0 0 0 0 [] (by omega) hm0
  simp only [List.drop_zero, Nat.zero_add] at hst_mem hst_match
  obtain ⟨cs, ws, hsub, hsome⟩ := hsplit st hst_mem
  obtain ⟨st', hres⟩ := Option.isSome_iff_exists.mp hsome
  have hhi' : ∀ x ∈ em.take H, 2 ≤ pop4 x := by
    simpa [List.all_eq_true, decide_eq_true_eq] using hhi
  have hlo' : ∀ x ∈ em.drop H, pop4 x < 2 := by
    simpa [List.all_eq_true, decide_eq_true_eq] using hlo
  have hmem := checkMLoop_mem_of_min (hME := hME) hE hg0 hem0 hH hhi' hlo' hzt hmin0
    D st.prevE st.prevS st.nu st.fc0 st.fc1 st.fc2 st.fc3 st.lh st.revPref
    (cs, ws) st' hst_match hres
  exact ⟨d0, hg0, hem0, hsub _ hmem⟩

end PaperLib.PointConfiguration
