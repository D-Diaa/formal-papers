module

public import PaperLib.Computability.ProofComplexity.MergeResolution.PolyTime
import Mathlib.Data.List.GetD
import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Basic

/-!
# Soundness of Merge Resolution (`M-Res`)

This module proves structural and evaluation properties of `MergeMap` and `mergeStepB`, and
establishes refutational soundness of general and regular Merge Resolution under all four
weakening modes (`M-Res`, `M-ResW_∃`, `M-ResW_∀`, `M-ResW_{∃∀}`), all under standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.MergeMap.eval_mergeStepB`: evaluation and well-formedness preservation for
  `MergeMap.mergeStepB`.
* `PaperLib.PrenexQBF.sound_checkMResDerivB`,
  `PaperLib.PrenexQBF.sound_checkMResRegularB`: refutational soundness of general and regular
  Merge Resolution under any `MResMode`.

## References

* O. Beyersdorff, J. Blinkhorn, and M. Mahajan, "Building strategies into QBF proofs",
  *Journal of Automated Reasoning* 64(1):125–145, 2020, doi:10.1007/s10817-019-09513-3.
* M. Mahajan and G. Sood, "QBF Merge Resolution is powerful but unnatural", *Logical Methods in
  Computer Science* 20(3):22:1–22:25, 2024, doi:10.46298/lmcs-20(3:22)2024.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Structural properties of `MergeMap` and `M-Res` derivations -/

namespace MergeMap

/-- `mergeSortedNodes` equals its recursive specification `mergeSortedNodesRec`. -/
theorem mergeSortedNodes_eq_rec (ns₁ ns₂ : List (ℕ × MergeNode)) :
    mergeSortedNodes ns₁ ns₂ = mergeSortedNodesRec ns₁ ns₂ := by
  suffices ∀ (k : ℕ) (l₁ l₂ acc : List (ℕ × MergeNode)), l₁.length + l₂.length ≤ k →
      (mergeSortedStep^[k] (l₁, l₂, acc)).2.2 = acc ++ mergeSortedNodesRec l₁ l₂ by
    rw [mergeSortedNodes_eq]
    simpa using this (ns₁.length + ns₂.length) ns₁ ns₂ [] le_rfl
  intro k
  induction k with
  | zero =>
    intro l₁ l₂ acc hk
    have h1 : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1 h2; simp
  | succ k ih =>
    intro l₁ l₂ acc hk
    rw [Function.iterate_succ_apply]
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil =>
        have hk' : ([] : List (ℕ × MergeNode)).length + ([] : List (ℕ × MergeNode)).length ≤ k := by
          simp
        simpa using ih [] [] acc hk'
      | cons b t₂ =>
        have hk' : ([] : List (ℕ × MergeNode)).length + t₂.length ≤ k := by
          simp only [List.length_nil, List.length_cons, Nat.zero_add] at hk ⊢; omega
        simpa [List.append_assoc] using ih [] t₂ (acc ++ [b]) hk'
    | cons a t₁ =>
      cases l₂ with
      | nil =>
        have hk' : t₁.length + ([] : List (ℕ × MergeNode)).length ≤ k := by
          simp only [List.length_nil, List.length_cons, Nat.add_zero] at hk ⊢; omega
        have hstep := ih t₁ [] (acc ++ [a]) hk'
        rw [mergeSortedNodesRec_nil_right] at hstep ⊢
        rw [mergeSortedStep_cons_nil]
        simpa [List.append_assoc] using hstep
      | cons b t₂ =>
        have hk1 : t₁.length + (b :: t₂).length ≤ k := by simp at hk ⊢; omega
        have hk2 : (a :: t₁).length + t₂.length ≤ k := by simp at hk ⊢; omega
        have hk3 : t₁.length + t₂.length ≤ k := by simp at hk ⊢; omega
        rw [mergeSortedStep_cons_cons, mergeSortedNodesRec_cons_cons]
        split_ifs
        · simpa [List.append_assoc] using ih t₁ (b :: t₂) (acc ++ [a]) hk1
        · simpa [List.append_assoc] using ih (a :: t₁) t₂ (acc ++ [b]) hk2
        · simpa [List.append_assoc] using ih t₁ t₂ (acc ++ [a]) hk3

/-- Reflexivity of `MergeMap.isIsoB` on well-formed merge-maps. -/
theorem isIsoB_refl {Φ : PCNF} {u idBound : ℕ} {M : MergeMap}
    (hwf : M.wfB Φ u idBound = true) : M.isIsoB M = true := by
  cases M with
  | trivial => rfl
  | dag r ns =>
    obtain ⟨hs, ⟨ndR, hndR⟩, hall⟩ := wfB_dag_iff.1 hwf
    have hdiag : ∀ t, ∀ p ∈ (isoExpandStep ns ns)^[t] [(r, r)],
        p.1 = p.2 ∧ (∃ nd, (p.1, nd) ∈ ns) := by
      intro t
      induction t with
      | zero =>
        intro p hp; simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hp
        subst hp; exact ⟨rfl, ndR, hndR⟩
      | succ t ih =>
        intro p hp
        rw [Function.iterate_succ_apply'] at hp
        by_cases hlt : ns.length < ((isoExpandStep ns ns)^[t] [(r, r)]).length
        · rw [isoExpandStep_of_lt hlt] at hp; exact ih p hp
        · rw [isoExpandStep_of_le (not_lt.1 hlt), mem_eraseDupsBy_beq, List.mem_append] at hp
          rcases hp with hA | hB
          · exact ih p hA
          · obtain ⟨q, hq, hqp⟩ := List.mem_flatMap.1 hB
            obtain ⟨hqEq, nd, hnd⟩ := ih q hq
            have hlu := (nodeLookup_eq_some_iff_of_sorted hs).2 hnd
            rw [← hqEq, hlu] at hqp
            cases hnd' : nd with
            | const _ => simp [hnd'] at hqp
            | branch x a b =>
              rw [hnd'] at hnd hqp
              obtain ⟨_, _, _, _, _, hma, hmb⟩ := hall _ hnd
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
              rcases hqp with rfl | rfl
              · exact ⟨rfl, hma⟩
              · exact ⟨rfl, hmb⟩
    have hR := hdiag (ns.length + 1)
    have hndR' : (isoRel r r ns ns).Nodup := by
      have hsub : ∀ t, ((isoExpandStep ns ns)^[t] [(r, r)]).Nodup := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          by_cases hlt : ns.length < ((isoExpandStep ns ns)^[t] [(r, r)]).length
          · rw [isoExpandStep_of_lt hlt]; exact ih
          · rw [isoExpandStep_of_le (not_lt.1 hlt)]; exact nodup_eraseDupsBy_beq _
      rw [isoRel_eq_iterate]; exact hsub (ns.length + 1)
    have hndFst : ((isoRel r r ns ns).map Prod.fst).Nodup := by
      rw [List.nodup_iff_injective_getElem] at hndR' ⊢
      intro i j hij
      have hi : i.val < (isoRel r r ns ns).length := by simpa using i.isLt
      have hj : j.val < (isoRel r r ns ns).length := by simpa using j.isLt
      simp only [List.getElem_map] at hij
      have h1 := (hR _ (List.getElem_mem hi)).1
      have h2 := (hR _ (List.getElem_mem hj)).1
      have hpair : (isoRel r r ns ns)[i.val]'hi = (isoRel r r ns ns)[j.val]'hj :=
        Prod.ext hij (h1.symm.trans (hij.trans h2))
      have hEq : (⟨i.val, hi⟩ : Fin (isoRel r r ns ns).length) = ⟨j.val, hj⟩ := hndR' hpair
      exact Fin.ext (Fin.mk.inj hEq)
    have hlen : (isoRel r r ns ns).length ≤ ns.length := by
      have hsub : ((isoRel r r ns ns).map Prod.fst).toFinset ⊆ (ns.map Prod.fst).toFinset := by
        intro u hu
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hu)
        obtain ⟨_, nd, hnd⟩ := hR p hp
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨(p.1, nd), hnd, rfl⟩)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hndFst] at hcard
      have h2 := (List.toFinset_card_le (ns.map Prod.fst))
      have h3 := hcard.trans h2
      simpa using h3
    rw [isIsoB_dag_iff]
    refine ⟨hlen, fun p hp ↦ ?_, hndFst, ?_⟩
    · obtain ⟨heq, nd, hnd⟩ := hR p hp
      rw [nodeMatchB_eq, ← heq, (nodeLookup_eq_some_iff_of_sorted hs).2 hnd]
      cases nd <;> simp
    · have : (isoRel r r ns ns).map Prod.snd = (isoRel r r ns ns).map Prod.fst :=
        List.map_congr_left fun p hp ↦ (hR p hp).1.symm
      rw [this]; exact hndFst

/-- `isTrivOrConst` is preserved under `MergeMap.isIsoB`. -/
theorem isTrivOrConst_iff_of_isIsoB {M₁ M₂ : MergeMap} (hiso : M₁.isIsoB M₂ = true) :
    M₁.isTrivOrConst = M₂.isTrivOrConst := by
  cases M₁ with
  | trivial =>
    cases M₂ with
    | trivial => rfl
    | dag _ _ => simp at hiso
  | dag r₁ ns₁ =>
    cases M₂ with
    | trivial => simp at hiso
    | dag r₂ ns₂ =>
      have hm := ((isIsoB_dag_iff r₁ r₂ ns₁ ns₂).1 hiso).2.1 (r₁, r₂)
        (root_mem_isoRel r₁ r₂ ns₁ ns₂)
      rw [nodeMatchB_eq] at hm
      rw [isTrivOrConst_dag, isTrivOrConst_dag]
      cases h1 : nodeLookup ns₁ r₁ <;> cases h2 : nodeLookup ns₂ r₂ <;>
        rw [h1, h2] at hm <;> try (simp at hm)
      rename_i nd₁ nd₂; cases nd₁ <;> cases nd₂ <;> simp at hm ⊢

/-- `isConstVal` is preserved under `MergeMap.isIsoB`. -/
theorem isConstVal_iff_of_isIsoB {M₁ M₂ : MergeMap} (hiso : M₁.isIsoB M₂ = true) (b : Bool) :
    M₁.isConstVal b = M₂.isConstVal b := by
  cases M₁ with
  | trivial =>
    cases M₂ with
    | trivial => rfl
    | dag _ _ => simp at hiso
  | dag r₁ ns₁ =>
    cases M₂ with
    | trivial => simp at hiso
    | dag r₂ ns₂ =>
      have hm := ((isIsoB_dag_iff r₁ r₂ ns₁ ns₂).1 hiso).2.1 (r₁, r₂)
        (root_mem_isoRel r₁ r₂ ns₁ ns₂)
      rw [nodeMatchB_eq] at hm
      rw [isConstVal_dag, isConstVal_dag]
      cases h1 : nodeLookup ns₁ r₁ <;> cases h2 : nodeLookup ns₂ r₂ <;>
        rw [h1, h2] at hm <;> try (simp at hm)
      rename_i nd₁ nd₂
      cases nd₁ <;> cases nd₂ <;> simp only [beq_iff_eq] at hm
      · subst hm; rfl
      · simp at hm
      · simp at hm
      · rfl

/-- Membership characterization of `mergeSortedNodes` under `idsSortedB` and `compatNodesB`. -/
theorem mem_mergeSortedNodes_iff {ns₁ ns₂ : List (ℕ × MergeNode)}
    (hs₁ : idsSortedB ns₁ = true) (hs₂ : idsSortedB ns₂ = true)
    (hcompat : compatNodesB ns₁ ns₂ = true) (p : ℕ × MergeNode) :
    p ∈ mergeSortedNodes ns₁ ns₂ ↔ p ∈ ns₁ ∨ p ∈ ns₂ := by
  rw [mergeSortedNodes_eq_rec]
  induction ns₁ generalizing ns₂ with
  | nil => simp
  | cons a t₁ ih =>
    induction ns₂ with
    | nil => simp
    | cons b t₂ ih₂ =>
      have h1 := idsSortedB_eq_true_iff.1 hs₁
      have h2 := idsSortedB_eq_true_iff.1 hs₂
      simp only [List.map_cons, List.pairwise_cons] at h1 h2
      have hcHead : ∀ nd, (a.1, nd) ∈ b :: t₂ → nd = a.2 := fun nd hmem ↦
        compatNodesB_eq_true_iff.1 hcompat a (by simp) nd
          ((nodeLookup_eq_some_iff_of_sorted (idsSortedB_eq_true_iff.2 (by simpa using h2))).2 hmem)
      have hcTail : compatNodesB t₁ (b :: t₂) = true :=
        compatNodesB_eq_true_iff.2 fun q hq ↦
          compatNodesB_eq_true_iff.1 hcompat q (List.mem_cons_of_mem _ hq)
      have hcSub : compatNodesB (a :: t₁) t₂ = true := by
        refine compatNodesB_eq_true_iff.2 fun q hq nd hl ↦ ?_
        have hmem2 := (nodeLookup_eq_some_iff_of_sorted (idsSortedB_eq_true_iff.2 h2.2)).1 hl
        have hmemB := (nodeLookup_eq_some_iff_of_sorted
          (idsSortedB_eq_true_iff.2 (by simpa using h2))).2 (List.mem_cons_of_mem _ hmem2)
        exact compatNodesB_eq_true_iff.1 hcompat q hq nd hmemB
      have hcBoth : compatNodesB t₁ t₂ = true :=
        compatNodesB_eq_true_iff.2 fun q hq ↦
          compatNodesB_eq_true_iff.1 hcSub q (List.mem_cons_of_mem _ hq)
      rw [mergeSortedNodesRec_cons_cons]
      split_ifs with hlt1 hlt2
      · rw [List.mem_cons,
          ih (idsSortedB_eq_true_iff.2 h1.2) (idsSortedB_eq_true_iff.2 (by simpa using h2)) hcTail]
        simp [or_assoc]
      · rw [List.mem_cons, ih₂ (idsSortedB_eq_true_iff.2 h2.2) hcSub]
        simp only [List.mem_cons]; tauto
      · have hab : a.1 = b.1 := by omega
        have heq : a = b := Prod.ext hab (hcHead b.2 (by simp [hab])).symm
        subst heq
        rw [List.mem_cons,
          ih (idsSortedB_eq_true_iff.2 h1.2) (idsSortedB_eq_true_iff.2 h2.2) hcBoth]
        simp only [List.mem_cons]; tauto

/-- `mergeSortedNodes` preserves `idsSortedB` (strict ascending ID order). -/
theorem idsSortedB_mergeSortedNodes {ns₁ ns₂ : List (ℕ × MergeNode)}
    (hs₁ : idsSortedB ns₁ = true) (hs₂ : idsSortedB ns₂ = true)
    (hcompat : compatNodesB ns₁ ns₂ = true) :
    idsSortedB (mergeSortedNodes ns₁ ns₂) = true := by
  have hsub : ∀ (u v : List (ℕ × MergeNode)) (q : ℕ × MergeNode),
      q ∈ mergeSortedNodesRec u v → q ∈ u ∨ q ∈ v := by
    intro u
    induction u with
    | nil => intro v q hq; rw [mergeSortedNodesRec_nil_left] at hq; exact Or.inr hq
    | cons c u' ihu =>
      intro v
      induction v with
      | nil => intro q hq; rw [mergeSortedNodesRec_nil_right] at hq; exact Or.inl hq
      | cons d v' ihv =>
        intro q hq; rw [mergeSortedNodesRec_cons_cons] at hq
        split_ifs at hq
        · rcases List.mem_cons.1 hq with rfl | hq'
          · exact Or.inl (by simp)
          · rcases ihu _ _ hq' with hA | hB
            · exact Or.inl (List.mem_cons_of_mem _ hA)
            · exact Or.inr hB
        · rcases List.mem_cons.1 hq with rfl | hq'
          · exact Or.inr (by simp)
          · rcases ihv _ hq' with hA | hB
            · exact Or.inl hA
            · exact Or.inr (List.mem_cons_of_mem _ hB)
        · rcases List.mem_cons.1 hq with rfl | hq'
          · exact Or.inl (by simp)
          · rcases ihu _ _ hq' with hA | hB
            · exact Or.inl (List.mem_cons_of_mem _ hA)
            · exact Or.inr (List.mem_cons_of_mem _ hB)
  have hmemRec : ∀ (l₁ l₂ : List (ℕ × MergeNode)) (x : ℕ),
      x ∈ (mergeSortedNodesRec l₁ l₂).map Prod.fst →
        x ∈ l₁.map Prod.fst ∨ x ∈ l₂.map Prod.fst := by
    intro l₁ l₂ x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (hsub l₁ l₂ p hp).imp List.mem_map_of_mem List.mem_map_of_mem
  rw [mergeSortedNodes_eq_rec, idsSortedB_eq_true_iff]
  induction ns₁ generalizing ns₂ with
  | nil => simpa using idsSortedB_eq_true_iff.1 hs₂
  | cons a t₁ ih =>
    induction ns₂ with
    | nil => simpa using idsSortedB_eq_true_iff.1 hs₁
    | cons b t₂ ih₂ =>
      have h1 := idsSortedB_eq_true_iff.1 hs₁
      have h2 := idsSortedB_eq_true_iff.1 hs₂
      simp only [List.map_cons, List.pairwise_cons] at h1 h2
      have hcSub : compatNodesB (a :: t₁) t₂ = true := by
        refine compatNodesB_eq_true_iff.2 fun q hq nd hl ↦ ?_
        have hm2 := (nodeLookup_eq_some_iff_of_sorted (idsSortedB_eq_true_iff.2 h2.2)).1 hl
        have hmB := (nodeLookup_eq_some_iff_of_sorted
          (idsSortedB_eq_true_iff.2 (by simpa using h2))).2 (List.mem_cons_of_mem _ hm2)
        exact compatNodesB_eq_true_iff.1 hcompat q hq nd hmB
      rw [mergeSortedNodesRec_cons_cons]
      split_ifs with hlt1 hlt2
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_,
          ih (idsSortedB_eq_true_iff.2 h1.2) (idsSortedB_eq_true_iff.2 (by simpa using h2))
            (compatNodesB_eq_true_iff.2 fun q hq ↦
              compatNodesB_eq_true_iff.1 hcompat q (List.mem_cons_of_mem _ hq))⟩
        rcases hmemRec t₁ (b :: t₂) x hx with hA | hB
        · exact h1.1 x hA
        · rcases List.mem_cons.1 hB with rfl | hB'
          · exact hlt1
          · exact hlt1.trans (h2.1 x hB')
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, ih₂ (idsSortedB_eq_true_iff.2 h2.2) hcSub⟩
        rcases hmemRec (a :: t₁) t₂ x hx with hA | hB
        · rcases List.mem_cons.1 hA with rfl | hA'
          · exact hlt2
          · exact hlt2.trans (h1.1 x hA')
        · exact h2.1 x hB
      · have hab : a.1 = b.1 := by omega
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_,
          ih (idsSortedB_eq_true_iff.2 h1.2) (idsSortedB_eq_true_iff.2 h2.2)
            (compatNodesB_eq_true_iff.2 fun q hq ↦
              compatNodesB_eq_true_iff.1 hcSub q (List.mem_cons_of_mem _ hq))⟩
        rcases hmemRec t₁ t₂ x hx with hA | hB
        · exact h1.1 x hA
        · exact hab ▸ h2.1 x hB

end MergeMap

/-- Appending a valid step preserves `IsMResDeriv`. -/
theorem IsMResDeriv.append_step {mode : MResMode} {Φ : PCNF} {ls : List (MResLine × MResStep)}
    (h : IsMResDeriv mode Φ ls) {entry : MResLine × MResStep}
    (hstep : checkMResStepB mode Φ (ls ++ [entry]) ls.length entry = true) :
    IsMResDeriv mode Φ (ls ++ [entry]) := by
  have step_mono : ∀ (i : ℕ) (e : MResLine × MResStep), i < ls.length →
      checkMResStepB mode Φ ls i e = true → checkMResStepB mode Φ (ls ++ [entry]) i e = true := by
    intro i e hi hs
    rcases e with ⟨L, s⟩
    cases s with
    | axiomIdx _ => exact hs
    | res i₁ i₂ piv =>
      rw [checkMResStepB_res] at hs ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
      have h1 : i₁ < ls.length := hs.2.1.1.1.1.1.1.trans hi
      have h2 : i₂ < ls.length := hs.2.1.1.1.1.1.2.trans hi
      have h1' : i₁ < (ls ++ [entry]).length := by simp; omega
      have h2' : i₂ < (ls ++ [entry]).length := by simp; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2',
        Option.getD_some, List.getElem_append_left h1, List.getElem_append_left h2] at hs ⊢
      exact hs
    | existWeak j x b =>
      rw [checkMResStepB_existWeak] at hs ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
      have hj : j < ls.length := hs.2.1.1.1.1.2.trans hi
      have hj' : j < (ls ++ [entry]).length := by simp; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_append_left hj] at hs ⊢
      exact hs
    | univWeak j u b =>
      rw [checkMResStepB_univWeak] at hs ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
      have hj : j < ls.length := hs.2.1.1.1.1.2.trans hi
      have hj' : j < (ls ++ [entry]).length := by simp; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_append_left hj] at hs ⊢
      exact hs
  intro p hp
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
  obtain ⟨hi, hpi⟩ := hp
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | heq
  · have hmem : (ls[p.2], p.2) ∈ ls.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hlt]
    rw [show p.1 = ls[p.2] by rw [List.getElem_append_left hlt] at hpi; exact hpi.symm]
    exact step_mono p.2 ls[p.2] hlt (h _ hmem)
  · have hpe : p.1 = entry := by
      rcases p with ⟨e, k⟩
      dsimp only at heq hpi ⊢
      subst heq
      simpa using hpi.symm
    rw [hpe, heq]
    exact hstep

/-- Mode monotonicity for `checkMResDerivB`. -/
theorem checkMResDerivB_mono {m₁ m₂ : MResMode}
    (hE : m₁.allowsExistWeak = true → m₂.allowsExistWeak = true)
    (hU : m₁.allowsUnivWeak = true → m₂.allowsUnivWeak = true)
    {Φ : PCNF} {ls : List (MResLine × MResStep)}
    (h : checkMResDerivB m₁ Φ ls = true) : checkMResDerivB m₂ Φ ls = true := by
  rw [checkMResDerivB_eq_true_iff] at h ⊢
  refine ⟨h.1, h.2.1, fun p hp ↦ ?_, h.2.2.2⟩
  have hs := h.2.2.1 p hp
  rcases p with ⟨⟨L, s⟩, idx⟩
  cases s with
  | axiomIdx _ | res _ _ _ => exact hs
  | existWeak _ _ _ =>
    rw [checkMResStepB_existWeak] at hs ⊢
    simp only [Bool.and_eq_true] at hs ⊢
    exact ⟨hs.1, ⟨⟨⟨⟨⟨hE hs.2.1.1.1.1.1, hs.2.1.1.1.1.2⟩, hs.2.1.1.1.2⟩, hs.2.1.1.2⟩,
      hs.2.1.2⟩, hs.2.2⟩⟩
  | univWeak _ _ _ =>
    rw [checkMResStepB_univWeak] at hs ⊢
    simp only [Bool.and_eq_true] at hs ⊢
    exact ⟨hs.1, ⟨⟨⟨⟨⟨hU hs.2.1.1.1.1.1, hs.2.1.1.1.1.2⟩, hs.2.1.1.1.2⟩, hs.2.1.1.2⟩,
      hs.2.1.2⟩, hs.2.2⟩⟩

/-! ### Evaluation and soundness of `mergeStepB` -/

/-- `mergeSortedNodes` preserves `evalFuel` and well-formedness for `mergeStepB`. -/
theorem MergeMap.eval_mergeStepB {Φ : PCNF} {u piv newId : ℕ} {M₁ M₂ M₃ : MergeMap}
    (hpiv : piv ∈ Φ.existVars)
    (hwf₁ : M₁.wfB Φ u newId = true) (hwf₂ : M₂.wfB Φ u newId = true)
    (hm : MergeMap.mergeStepB Φ u piv newId M₁ M₂ = some M₃) (α : ℕ → Bool) :
    (M₁ ≠ .trivial → M₂ ≠ .trivial →
      M₃.eval α = if α piv then M₂.eval α else M₁.eval α) ∧
    (M₁ = .trivial → M₃ = M₂) ∧
    (M₂ = .trivial → M₃ = M₁) ∧
    M₃.wfB Φ u (newId + 1) = true := by
  cases M₁ with
  | trivial =>
    rw [MergeMap.mergeStepB_trivial_left, Option.some.injEq] at hm; subst hm
    exact ⟨fun h _ ↦ absurd rfl h, fun _ ↦ rfl, fun h ↦ by simp [h],
      MergeMap.wfB_mono (Nat.le_succ _) hwf₂⟩
  | dag r₁ ns₁ =>
    cases M₂ with
    | trivial =>
      rw [MergeMap.mergeStepB_trivial_right, Option.some.injEq] at hm; subst hm
      exact ⟨fun _ h ↦ absurd rfl h, (fun h ↦ by cases h), fun _ ↦ rfl,
        MergeMap.wfB_mono (Nat.le_succ _) hwf₁⟩
    | dag r₂ ns₂ =>
      rw [MergeMap.mergeStepB_dag_dag] at hm
      split_ifs at hm with hiso hle hcond
      · simp only [Option.some.injEq] at hm; subst hm
        have heq := MergeMap.eval_eq_of_isIsoB hwf₁ hwf₂ hiso α
        refine ⟨fun _ _ ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h),
          MergeMap.wfB_mono (Nat.le_succ _) hwf₁⟩
        split_ifs <;> simp [heq]
      · simp only [Option.some.injEq] at hm; subst hm
        have heq := MergeMap.eval_eq_of_isIsoB hwf₁ hwf₂ hiso α
        refine ⟨fun _ _ ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h),
          MergeMap.wfB_mono (Nat.le_succ _) hwf₂⟩
        split_ifs <;> simp [heq]
      · simp only [Option.some.injEq] at hm; subst hm
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨hpr, hcompat⟩ := hcond
        obtain ⟨hs₁, ⟨nd₁, hr₁⟩, hall₁⟩ := MergeMap.wfB_dag_iff.1 hwf₁
        obtain ⟨hs₂, ⟨nd₂, hr₂⟩, hall₂⟩ := MergeMap.wfB_dag_iff.1 hwf₂
        have hmemM := MergeMap.mem_mergeSortedNodes_iff hs₁ hs₂ hcompat
        have hsM := MergeMap.idsSortedB_mergeSortedNodes hs₁ hs₂ hcompat
        set nsM := MergeMap.mergeSortedNodes ns₁ ns₂ ++ [(newId, .branch piv r₁ r₂)]
        have hwfM : (MergeMap.dag newId nsM).wfB Φ u (newId + 1) = true := by
          rw [MergeMap.wfB_dag_iff]
          refine ⟨?_, ⟨.branch piv r₁ r₂, by simp [nsM]⟩, fun p hp ↦ ?_⟩
          · rw [MergeMap.idsSortedB_eq_true_iff, List.map_append, List.pairwise_append]
            refine ⟨MergeMap.idsSortedB_eq_true_iff.1 hsM, by simp, fun x hx y hy ↦ ?_⟩
            simp only [List.map_singleton, List.mem_singleton] at hy; subst hy
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
            rcases (hmemM q).1 hq with hA | hB
            · exact (hall₁ q hA).1
            · exact (hall₂ q hB).1
          · rcases List.mem_append.1 hp with hA | hB
            · rcases (hmemM p).1 hA with h1 | h2
              · obtain ⟨hlt, hm'⟩ := hall₁ p h1
                refine ⟨by omega, ?_⟩
                cases hnd : p.2 with
                | const _ => trivial
                | branch x a b =>
                  rw [hnd] at hm'
                  exact ⟨hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2.1,
                    ⟨hm'.2.2.2.2.1.choose, List.mem_append_left _
                      ((hmemM _).2 (Or.inl hm'.2.2.2.2.1.choose_spec))⟩,
                    ⟨hm'.2.2.2.2.2.choose, List.mem_append_left _
                      ((hmemM _).2 (Or.inl hm'.2.2.2.2.2.choose_spec))⟩⟩
              · obtain ⟨hlt, hm'⟩ := hall₂ p h2
                refine ⟨by omega, ?_⟩
                cases hnd : p.2 with
                | const _ => trivial
                | branch x a b =>
                  rw [hnd] at hm'
                  exact ⟨hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2.1,
                    ⟨hm'.2.2.2.2.1.choose, List.mem_append_left _
                      ((hmemM _).2 (Or.inr hm'.2.2.2.2.1.choose_spec))⟩,
                    ⟨hm'.2.2.2.2.2.choose, List.mem_append_left _
                      ((hmemM _).2 (Or.inr hm'.2.2.2.2.2.choose_spec))⟩⟩
            · simp only [List.mem_singleton] at hB; subst hB
              exact ⟨Nat.lt_succ_self _, hpiv, (PCNF.precedesB_eq_true_iff Φ piv u).1 hpr,
                (hall₁ _ hr₁).1, (hall₂ _ hr₂).1,
                ⟨nd₁, List.mem_append_left _ ((hmemM _).2 (Or.inl hr₁))⟩,
                ⟨nd₂, List.mem_append_left _ ((hmemM _).2 (Or.inr hr₂))⟩⟩
        have hsM' : MergeMap.idsSortedB nsM = true := (MergeMap.wfB_dag_iff.1 hwfM).1
        have hevalSide : ∀ (ns : List (ℕ × MergeNode)) (r : ℕ)
            (hwf : (MergeMap.dag r ns).wfB Φ u newId = true)
            (hsub : ∀ p ∈ ns, p ∈ nsM) (id : ℕ), (∃ nd, (id, nd) ∈ ns) →
            MergeMap.evalFuel nsM α (id + 1) id = MergeMap.evalFuel ns α (id + 1) id := by
          intro ns r hwf hsub id
          obtain ⟨hs, -, hall⟩ := MergeMap.wfB_dag_iff.1 hwf
          induction id using Nat.strongRecOn with
          | ind id ih =>
            rintro ⟨nd, hnd⟩
            have hlu := (MergeMap.nodeLookup_eq_some_iff_of_sorted hs).2 hnd
            have hluM := (MergeMap.nodeLookup_eq_some_iff_of_sorted hsM').2 (hsub _ hnd)
            rw [MergeMap.evalFuel_succ, MergeMap.evalFuel_succ, hlu, hluM]
            cases hnd' : nd with
            | const _ => rfl
            | branch x a b =>
              rw [hnd'] at hnd
              obtain ⟨_, _, _, ha, hb, hma, hmb⟩ := hall _ hnd
              dsimp only at ha hb ⊢
              have hmaM : ∃ nd', (a, nd') ∈ nsM := ⟨hma.choose, hsub _ hma.choose_spec⟩
              have hmbM : ∃ nd', (b, nd') ∈ nsM := ⟨hmb.choose, hsub _ hmb.choose_spec⟩
              split_ifs
              · rw [MergeMap.evalFuel_eq_of_lt hwfM α hmbM hb (Nat.lt_succ_self b),
                  MergeMap.evalFuel_eq_of_lt hwf α hmb hb (Nat.lt_succ_self b)]
                exact ih b hb hmb
              · rw [MergeMap.evalFuel_eq_of_lt hwfM α hmaM ha (Nat.lt_succ_self a),
                  MergeMap.evalFuel_eq_of_lt hwf α hma ha (Nat.lt_succ_self a)]
                exact ih a ha hma
        refine ⟨fun _ _ ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h), hwfM⟩
        rw [MergeMap.eval_dag_branch hwfM (x := piv) (a := r₁) (b := r₂) (by simp [nsM]) α,
          MergeMap.eval_dag, MergeMap.eval_dag]
        cases α piv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hevalSide ns₁ r₁ hwf₁ (fun p hp ↦ List.mem_append_left _ ((hmemM p).2 (Or.inl hp)))
            r₁ ⟨nd₁, hr₁⟩
        · simp only [↓reduceIte]
          exact hevalSide ns₂ r₂ hwf₂ (fun p hp ↦ List.mem_append_left _ ((hmemM p).2 (Or.inr hp)))
            r₂ ⟨nd₂, hr₂⟩

/-! ### Refutational soundness of `M-Res` (all four weakening modes) -/

/-- Soundness invariant and refutational soundness of `checkMResDerivB mode`. -/
theorem sound_checkMResDerivB (mode : MResMode) (Φ : PCNF) (ls : List (MResLine × MResStep))
    (h : checkMResDerivB mode Φ ls = true) : Φ ∈ FalsePCNF := by
  rw [checkMResDerivB_eq_true_iff] at h
  obtain ⟨hwf, hne, hderiv, hlast⟩ := h
  refine ⟨hwf, (PCNF.isFalse_iff_exists_herbrandStrategy hwf).2 ?_⟩
  have hunivNodup : Φ.univVars.Nodup := by
    refine hwf.2.2.1.sublist ?_
    rw [PCNF.univVars_of_qprefix_eq rfl, PCNF.vars_of_qprefix_eq rfl]
    induction Φ.qprefix with
    | nil => simp
    | cons b bs ih =>
      cases hb : b.1
      · simp only [hb, Bool.not_false, List.filter_cons, ↓reduceIte, List.flatMap_cons]
        exact List.Sublist.append (List.Sublist.refl b.2) ih
      · simp only [hb, Bool.not_true, List.filter_cons, Bool.false_eq_true, ↓reduceIte,
          List.flatMap_cons]
        exact List.Sublist.append (List.nil_sublist b.2) ih
  have hinv : ∀ (k : ℕ) (hk : k < ls.length) (α β : ℕ → Bool),
      (∀ l ∈ (ls[k]).1.1, α l.1 ≠ l.2) →
      (∀ p ∈ (ls[k]).1.2, p.2 ≠ .trivial → β p.1 = p.2.eval α) →
      Φ.matrix.eval (fun v ↦ if v ∈ Φ.existVars then α v else β v) = false := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk α β hα hβ
      have hmem : (ls[k], k) ∈ ls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk]
      have hs := hderiv _ hmem
      rcases hlk : ls[k] with ⟨L, step⟩
      rw [hlk] at hs hα hβ
      cases step with
      | axiomIdx aIdx =>
        rw [checkMResStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨haLt, hAnt⟩, hLeq⟩ := hs
        set A := Φ.matrix[aIdx]
        rw [List.getD_eq_getElem _ _ haLt] at hAnt hLeq
        rw [Bool.eq_false_iff, ne_eq, CNF.eval_eq_true_iff]; push Not
        refine ⟨A, List.getElem_mem haLt, ?_⟩
        rw [ne_eq, Clause.eval_eq_true_iff]; push Not
        intro l hl
        have hlv : l.1 ∈ Φ.vars :=
          hwf.2.2.2 l.1 (CNF.mem_vars.2 ⟨A, List.getElem_mem haLt, l.2, hl⟩)
        rcases PCNF.mem_vars_iff_exist_or_univ.1 hlv with hlE | hlU
        · simp only [hlE, ↓reduceIte]
          have hlC : l ∈ L.1 := by
            rw [hLeq, axiomMResLine_fst]
            exact mem_eraseDupsBy_beq.2 (List.mem_filter.2 ⟨hl, decide_eq_true hlE⟩)
          have := hα l hlC
          cases h1 : α l.1 <;> cases h2 : l.2 <;> simp_all
        · have hlNotE : l.1 ∉ Φ.existVars := fun hE ↦ hwf.disjoint_exist_univ hE hlU
          simp only [hlNotE, ↓reduceIte]
          have hnt : ∀ l' ∈ A, (l'.1, !l'.2) ∉ A := mresClauseNonTautB_eq_true_iff.1 hAnt
          rcases l with ⟨lv, lb⟩
          dsimp only at hl ⊢
          have hmap : (lv, MergeMap.mkConst (!lb)) ∈ L.2 := by
            rw [hLeq, axiomMResLine_snd]
            refine List.mem_map.2 ⟨lv, hlU, ?_⟩
            cases lb
            · have hnot : (lv, true) ∉ Φ.matrix[aIdx] := fun ht ↦ hnt (lv, true) ht hl
              have hl' : (lv, false) ∈ Φ.matrix[aIdx] := hl
              simp [hnot, hl']
            · have hl' : (lv, true) ∈ Φ.matrix[aIdx] := hl
              simp [hl']
          have hβl := hβ (lv, MergeMap.mkConst (!lb)) hmap (MergeMap.mkConst_ne_trivial (!lb))
          rw [MergeMap.eval_mkConst] at hβl
          rw [hβl]; cases lb <;> simp
      | res i₁ i₂ piv =>
        rw [checkMResStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨hwfL, ⟨⟨⟨⟨⟨⟨h1k, h2k⟩, hpivE⟩, hp1⟩, hp2⟩, hCeq⟩, hM⟩⟩ := hs
        have h1 : i₁ < ls.length := h1k.trans hk
        have h2 : i₂ < ls.length := h2k.trans hk
        rw [List.getD_eq_getElem _ _ h1] at hp1 hCeq hM
        rw [List.getD_eq_getElem _ _ h2] at hp2 hCeq hM
        rw [beq_iff_eq] at hM
        obtain ⟨hlen12, hlen31, hspec⟩ := mergeMapsListsB_eq_some_iff.1 hM
        have hwfL1 := hderiv.lineWfB h1
        have hwfL2 := hderiv.lineWfB h2
        have hmaps1 : ∀ (j : ℕ) (hj1 : j < (ls[i₁]).1.2.length),
            ((ls[i₁]).1.2[j]).2.wfB Φ ((ls[i₁]).1.2[j]).1 (k + 2) = true := fun j hj1 ↦
          MergeMap.wfB_mono (by omega)
            ((mresLineWfB_eq_true_iff.1 hwfL1).2.2.2 _ (List.getElem_mem hj1))
        have hmaps2 : ∀ (j : ℕ) (hj2 : j < (ls[i₂]).1.2.length),
            ((ls[i₂]).1.2[j]).2.wfB Φ ((ls[i₂]).1.2[j]).1 (k + 2) = true := fun j hj2 ↦
          MergeMap.wfB_mono (by omega)
            ((mresLineWfB_eq_true_iff.1 hwfL2).2.2.2 _ (List.getElem_mem hj2))
        cases hpv : α piv
        · -- `α piv = false`: descend to `i₁`!
          refine ih i₁ h1k h1 α β (fun l hl ↦ ?_) (fun p hp hpnt ↦ ?_)
          · by_cases hlp : l = (piv, true)
            · rw [hlp, hpv]; simp
            · exact hα l (by rw [hCeq]; exact mem_eraseDupsBy_beq.2 (List.mem_append_left _
                (List.mem_filter.2 ⟨hl, bne_iff_ne.2 hlp⟩)))
          · obtain ⟨j, hj1, rfl⟩ := List.getElem_of_mem hp
            have hj2 : j < (ls[i₂]).1.2.length := by omega
            have hj3 : j < L.2.length := by omega
            obtain ⟨hu12, hu31, hstepM⟩ := hspec j hj1 hj2 hj3
            obtain ⟨hboth, -, htriv2, -⟩ :=
              MergeMap.eval_mergeStepB hpivE (hmaps1 j hj1) (hu12 ▸ hmaps2 j hj2) hstepM α
            have hnt3 : (L.2[j]).2 ≠ .trivial := fun ht3 ↦
              hpnt (MergeMap.mergeStepB_eq_some_trivial_iff.1 (ht3 ▸ hstepM)).1
            have hβ3 := hβ (L.2[j]) (List.getElem_mem hj3) hnt3
            rw [hu31] at hβ3
            by_cases ht2 : ((ls[i₂]).1.2[j]).2 = .trivial
            · rw [htriv2 ht2] at hβ3; exact hβ3
            · simp only [hboth hpnt ht2, hpv, Bool.false_eq_true, ↓reduceIte] at hβ3; exact hβ3
        · -- `α piv = true`: descend to `i₂`!
          refine ih i₂ h2k h2 α β (fun l hl ↦ ?_) (fun p hp hpnt ↦ ?_)
          · by_cases hlp : l = (piv, false)
            · rw [hlp, hpv]; simp
            · exact hα l (by rw [hCeq]; exact mem_eraseDupsBy_beq.2 (List.mem_append_right _
                (List.mem_filter.2 ⟨hl, bne_iff_ne.2 hlp⟩)))
          · obtain ⟨j, hj2, rfl⟩ := List.getElem_of_mem hp
            have hj1 : j < (ls[i₁]).1.2.length := by omega
            have hj3 : j < L.2.length := by omega
            obtain ⟨hu12, hu31, hstepM⟩ := hspec j hj1 hj2 hj3
            obtain ⟨hboth, htriv1, -, -⟩ :=
              MergeMap.eval_mergeStepB hpivE (hmaps1 j hj1) (hu12 ▸ hmaps2 j hj2) hstepM α
            have hnt3 : (L.2[j]).2 ≠ .trivial := fun ht3 ↦
              hpnt (MergeMap.mergeStepB_eq_some_trivial_iff.1 (ht3 ▸ hstepM)).2
            have hβ3 := hβ (L.2[j]) (List.getElem_mem hj3) hnt3
            rw [hu31, hu12] at hβ3
            by_cases ht1 : ((ls[i₁]).1.2[j]).2 = .trivial
            · rw [htriv1 ht1] at hβ3; exact hβ3
            · simp only [hboth ht1 hpnt, hpv, ↓reduceIte] at hβ3; exact hβ3
      | existWeak i x b =>
        rw [checkMResStepB_existWeak] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨_, hik⟩, _⟩, _⟩, hCeq⟩, hMeq⟩⟩ := hs
        have hi : i < ls.length := hik.trans hk
        rw [List.getD_eq_getElem _ _ hi] at hCeq hMeq
        refine ih i hik hi α β (fun l hl ↦ hα l ?_) (fun p hp ↦ hβ p (hMeq ▸ hp))
        rw [hCeq]; exact mem_eraseDupsBy_beq.2 (List.mem_append_left _ hl)
      | univWeak i u b =>
        rw [checkMResStepB_univWeak] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨_, hik⟩, _⟩, hCeq⟩, hAny⟩, hMeq⟩⟩ := hs
        have hi : i < ls.length := hik.trans hk
        rw [List.getD_eq_getElem _ _ hi] at hCeq hAny hMeq
        refine ih i hik hi α β (fun l hl ↦ hα l (hCeq ▸ hl)) (fun p hp hpnt ↦ ?_)
        have hmemL : p ∈ L.2 := by
          rw [hMeq]; refine List.mem_map.2 ⟨p, hp, ?_⟩
          by_cases hpu : p.1 = u
          · have hwfL1 := hderiv.lineWfB hi
            have hkeys : (ls[i]).1.2.map Prod.fst = Φ.univVars :=
              (mresLineWfB_eq_true_iff.1 hwfL1).2.2.1
            have hndK : ((ls[i]).1.2.map Prod.fst).Nodup := hkeys ▸ hunivNodup
            obtain ⟨q, hq, hqCond⟩ := List.any_eq_true.1 hAny
            obtain ⟨hqu, hqtriv⟩ := Eq.mp (Bool.and_eq_true _ _) hqCond
            have hqp : q = p := by
              obtain ⟨j₁, hj₁, hej₁⟩ := List.getElem_of_mem hq
              obtain ⟨j₂, hj₂, hej₂⟩ := List.getElem_of_mem hp
              have hjj : j₁ = j₂ := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hndK)
                (a₁ := ⟨j₁, by simpa using hj₁⟩) (a₂ := ⟨j₂, by simpa using hj₂⟩)
                (by simp [hej₁, hej₂, beq_iff_eq.1 hqu, hpu]))
              subst hjj; rw [hej₁] at hej₂; exact hej₂
            rw [← hqp] at hpnt
            exact absurd (beq_iff_eq.1 hqtriv) hpnt
          · simp [hpu]
        exact hβ p hmemL hpnt
  -- Extract the Herbrand countermodel from the final empty-clause line!
  have hlastLt : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  set lastL := (ls[ls.length - 1]).1
  have hlastC : lastL.1 = [] := by
    dsimp only [lastL]; rw [← List.getD_eq_getElem _ _ hlastLt]; exact hlast
  have hwfLast := hderiv.lineWfB hlastLt
  have hkeysLast : lastL.2.map Prod.fst = Φ.univVars :=
    of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _) (Eq.mp (Bool.and_eq_true _ _) hwfLast).1).2
  have hndLast : (lastL.2.map Prod.fst).Nodup := hkeysLast ▸ hunivNodup
  let S : ℕ → (ℕ → Bool) → Bool := fun u α ↦
    match lastL.2.find? fun p ↦ p.1 == u with
    | some p => p.2.eval α
    | none => false
  refine ⟨S, fun u hu α β hαβ ↦ ?_, fun α ↦ ?_⟩
  · dsimp only [S]
    cases hf : lastL.2.find? (fun p ↦ p.1 == u) with
    | none => rfl
    | some p =>
      have hpMem := List.mem_of_find?_eq_some hf
      have hpu : p.1 = u := beq_iff_eq.1 (by simpa using List.find?_some hf)
      have hpwf := List.all_eq_true.1 (Eq.mp (Bool.and_eq_true _ _) hwfLast).2 p hpMem
      exact MergeMap.eval_congr_of_wfB (hpu ▸ hpwf) hαβ
  · have hstep := hinv (ls.length - 1) hlastLt α (fun u ↦ S u α)
      (fun l hl ↦ by rw [hlastC] at hl; simp at hl)
      (fun p hp _ ↦ by
        dsimp only [S]
        have hf : lastL.2.find? (fun q ↦ q.1 == p.1) = some p := by
          cases hf' : lastL.2.find? (fun q ↦ q.1 == p.1) with
          | none =>
            have := (List.find?_eq_none.1 hf') p hp; simp at this
          | some q =>
            have hqMem := List.mem_of_find?_eq_some hf'
            have hqp : q.1 = p.1 := beq_iff_eq.1 (by simpa using List.find?_some hf')
            obtain ⟨j₁, hj₁, hej₁⟩ := List.getElem_of_mem hqMem
            obtain ⟨j₂, hj₂, hej₂⟩ := List.getElem_of_mem hp
            have hjj : j₁ = j₂ := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hndLast)
              (a₁ := ⟨j₁, by simpa using hj₁⟩) (a₂ := ⟨j₂, by simpa using hj₂⟩)
              (by dsimp only [lastL] at hej₁ ⊢; simp [hej₁, hej₂, hqp]))
            subst hjj; rw [hej₁] at hej₂; exact hej₂ ▸ rfl
        rw [hf])
    rw [← hstep]
    refine CNF.eval_congr fun v hvm ↦ ?_
    have hvv := hwf.2.2.2 v hvm
    rcases PCNF.mem_vars_iff_exist_or_univ.1 hvv with hE | hU
    · have hnotU : v ∉ Φ.univVars := fun hU' ↦ hwf.disjoint_exist_univ hE hU'
      simp [hE, hnotU]
    · have hnotE : v ∉ Φ.existVars := fun hE' ↦ hwf.disjoint_exist_univ hE' hU
      simp [hU, hnotE]

/-- Refutational soundness of regular `M-Res` under any `MResMode`. -/
theorem sound_checkMResRegularB (mode : MResMode) (Φ : PCNF) (ls : List (MResLine × MResStep))
    (h : checkMResRegularB mode Φ ls = true) : Φ ∈ FalsePCNF :=
  sound_checkMResDerivB mode Φ ls (Eq.mp (Bool.and_eq_true _ _) h).1

end PrenexQBF
end PaperLib
