module

public import PaperLib.Computability.ProofComplexity.MergeResolution.Soundness
import Mathlib.Data.List.GetD
import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Basic

/-!
# Regular Completeness of Merge Resolution (`M-Res`)

This module proves refutational completeness of regular base Merge Resolution (`Reg-M-Res`) on
`FalsePCNF`, and deduces completeness of `M-Res` and `Reg-M-Res` under every `MResMode`, all under
standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.complete_regMRes`: refutational completeness of `Reg-M-Res` on
  `FalsePCNF`.
* `PaperLib.PrenexQBF.complete_checkMResDerivB`,
  `PaperLib.PrenexQBF.complete_checkMResRegularB`: completeness of `M-Res` and `Reg-M-Res`
  under any `MResMode`.

## References

* O. Beyersdorff, J. Blinkhorn, and M. Mahajan, "Building strategies into QBF proofs",
  *Journal of Automated Reasoning* 64(1):125–145, 2020, doi:10.1007/s10817-019-09513-3.
* M. Mahajan and G. Sood, "QBF Merge Resolution is powerful but unnatural", *Logical Methods in
  Computer Science* 20(3):22:1–22:25, 2024, doi:10.46298/lmcs-20(3:22)2024.
-/

public section

namespace PaperLib
namespace PrenexQBF

private theorem eraseDupsBy_sublist_aux {α : Type*} {r : α → α → Bool} {l : List α} :
    (l.eraseDupsBy r).Sublist l := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons] at hn
      rw [List.eraseDupsBy_cons]
      have hlt : (t.filter fun b ↦ decide (r b a = false)).length < n :=
        (List.length_filter_le _ _).trans_lt (by omega)
      exact ((ih _ hlt rfl).trans List.filter_sublist).cons_cons a

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Regular completeness of `M-Res` -/

/-- Shift non-constant branch node IDs (`≥ 2`) in a `MergeNode` by `off` (leaving constants `0, 1`
unchanged). -/
private def shiftMergeNode (off : ℕ) : MergeNode → MergeNode
  | .const b => .const b
  | .branch x a b => .branch x (if a < 2 then a else a + off) (if b < 2 then b else b + off)

/-- Shift non-constant branch node IDs (`≥ 2`) in a `MergeMap` by `off`. -/
private def shiftMergeMap (off : ℕ) : MergeMap → MergeMap
  | .trivial => .trivial
  | .dag r ns =>
    .dag (if r < 2 then r else r + off)
      (ns.map fun p ↦ (if p.1 < 2 then p.1 else p.1 + off, shiftMergeNode off p.2))

private theorem univVars_nodup_of_wf {Φ : PCNF} (hwf : Φ.WellFormed) : Φ.univVars.Nodup := by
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

private theorem wfB_lift_restrict {Φ : PCNF} {ρ : ℕ → Option Bool} {u k₁ k₂ : ℕ}
    {M : MergeMap} (hE : ∀ x ∈ (Φ.restrict ρ).existVars, x ∈ Φ.existVars) (hk : k₁ ≤ k₂)
    (hm : M.wfB (Φ.restrict ρ) u k₁ = true) : M.wfB Φ u k₂ = true := by
  cases M with
  | trivial => rfl
  | dag r ns =>
    rw [MergeMap.wfB_dag_iff] at hm ⊢
    refine ⟨hm.1, hm.2.1, fun q hq ↦ ?_⟩
    obtain ⟨hlt, hmq⟩ := hm.2.2 q hq
    refine ⟨by omega, ?_⟩
    cases hnd : q.2 with
    | const _ => trivial
    | branch x a' b' =>
      rw [hnd] at hmq
      exact ⟨hE x hmq.1, (PCNF.precedes_of_precedes_restrict hmq.2.1).1, hmq.2.2⟩

private theorem shiftMergeMap_wfB {Φ : PCNF} {u idB off : ℕ} {M : MergeMap}
    (hwf : M.wfB Φ u idB = true) :
    (shiftMergeMap off M).wfB Φ u (idB + off) = true := by
  cases M with
  | trivial => rfl
  | dag r ns =>
    dsimp only [shiftMergeMap]
    rw [MergeMap.wfB_dag_iff] at hwf ⊢
    obtain ⟨hs, ⟨ndR, hndR⟩, hall⟩ := hwf
    let sh (id : ℕ) : ℕ := if id < 2 then id else id + off
    have hshMono : ∀ {a b : ℕ}, a < b → sh a < sh b := fun hab ↦ by
      dsimp only [sh]; split_ifs <;> omega
    refine ⟨?_, ⟨shiftMergeNode off ndR, List.mem_map.2 ⟨(r, ndR), hndR, rfl⟩⟩, fun p hp ↦ ?_⟩
    · rw [MergeMap.idsSortedB_eq_true_iff] at hs ⊢
      have hm : ((ns.map fun p ↦ (sh p.1, shiftMergeNode off p.2)).map Prod.fst) =
          (ns.map Prod.fst).map sh := by rw [List.map_map, List.map_map]; rfl
      rw [hm]
      exact List.pairwise_map.2 (hs.imp fun h ↦ hshMono h)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hlt, hmq⟩ := hall q hq
      refine ⟨by dsimp only [sh]; split_ifs <;> omega, ?_⟩
      cases hnd : q.2 with
      | const _ => trivial
      | branch x a b =>
        rw [hnd] at hmq
        obtain ⟨h1, h2, h3, h4, ⟨nda, ha⟩, ⟨ndb, hb⟩⟩ := hmq
        exact ⟨h1, h2, hshMono h3, hshMono h4,
          ⟨shiftMergeNode off nda, List.mem_map.2 ⟨(a, nda), ha, rfl⟩⟩,
          ⟨shiftMergeNode off ndb, List.mem_map.2 ⟨(b, ndb), hb, rfl⟩⟩⟩

private theorem nodeLookup_shift (off : ℕ) (ns : List (ℕ × MergeNode)) (id : ℕ) :
    MergeMap.nodeLookup (ns.map fun p ↦ (if p.1 < 2 then p.1 else p.1 + off,
      shiftMergeNode off p.2)) (if id < 2 then id else id + off) =
      (MergeMap.nodeLookup ns id).map (shiftMergeNode off) := by
  induction ns with
  | nil => rfl
  | cons p t ih =>
    have hEq : ((if p.1 < 2 then p.1 else p.1 + off) = (if id < 2 then id else id + off)) ↔
        p.1 = id :=
      ⟨fun h ↦ by split_ifs at h <;> omega, fun h ↦ h ▸ rfl⟩
    simp only [List.map_cons, MergeMap.nodeLookup_cons, hEq]
    by_cases hp : p.1 = id
    · simp only [hp, ↓reduceIte, Option.map_some]
    · simp only [hp, ↓reduceIte, ih]

private theorem shiftMergeMap_isIsoB {off : ℕ} {M₁ M₂ : MergeMap} :
    (shiftMergeMap off M₁).isIsoB (shiftMergeMap off M₂) = M₁.isIsoB M₂ := by
  -- Helper: `sh` is injective on `ℕ`, so `isoExpandStep` commutes with `(sh, sh)`.
  let sh (id : ℕ) : ℕ := if id < 2 then id else id + off
  have hshInj : Function.Injective sh :=
    fun a b h ↦ by dsimp only [sh] at h; split_ifs at h <;> omega
  have hmapLookup : ∀ (ns : List (ℕ × MergeNode)) (id : ℕ),
      MergeMap.nodeLookup (ns.map fun p ↦ (sh p.1, shiftMergeNode off p.2)) (sh id) =
        (MergeMap.nodeLookup ns id).map (shiftMergeNode off) := nodeLookup_shift off
  have hshiftRel : ∀ (r₁ r₂ : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode)) (t : ℕ),
      (MergeMap.isoExpandStep (ns₁.map fun p ↦ (sh p.1, shiftMergeNode off p.2))
        (ns₂.map fun p ↦ (sh p.1, shiftMergeNode off p.2)))^[t] [(sh r₁, sh r₂)] =
      ((MergeMap.isoExpandStep ns₁ ns₂)^[t] [(r₁, r₂)]).map fun q ↦ (sh q.1, sh q.2) := by
    intro r₁ r₂ ns₁ ns₂ t
    have hpairInj : Function.Injective (fun q : ℕ × ℕ ↦ (sh q.1, sh q.2)) :=
      fun a b h ↦ Prod.ext (hshInj (congrArg Prod.fst h)) (hshInj (congrArg Prod.snd h))
    have herase : ∀ l : List (ℕ × ℕ),
        (l.map fun q ↦ (sh q.1, sh q.2)).eraseDupsBy (· == ·) =
          (l.eraseDupsBy (· == ·)).map fun q ↦ (sh q.1, sh q.2) := by
      intro l
      induction hl : l.length using Nat.strongRecOn generalizing l with
      | ind n ih =>
        cases l with
        | nil => simp
        | cons a t =>
          simp only [List.length_cons] at hl
          rw [List.map_cons, List.eraseDupsBy_cons, List.eraseDupsBy_cons, List.map_cons]
          congr 1
          rw [List.filter_map]
          have hfeq : ((fun b ↦ decide ((b == (sh a.1, sh a.2)) = false)) ∘
              fun q : ℕ × ℕ ↦ (sh q.1, sh q.2)) =
              (fun b ↦ decide ((b == a) = false)) := by
            funext q; dsimp only [Function.comp_apply]
            apply Bool.eq_iff_iff.2
            simp only [decide_eq_true_eq, beq_eq_false_iff_ne, ne_eq]
            exact ⟨fun h heq ↦ h (heq ▸ rfl), fun h heq ↦ h (hpairInj heq)⟩
          rw [hfeq]
          exact ih _ ((List.length_filter_le _ _).trans_lt (by omega)) _ rfl
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      by_cases hlt : ns₁.length < ((MergeMap.isoExpandStep ns₁ ns₂)^[t] [(r₁, r₂)]).length
      · rw [MergeMap.isoExpandStep_of_lt (by simpa using hlt), MergeMap.isoExpandStep_of_lt hlt]
      · rw [MergeMap.isoExpandStep_of_le (by simpa using not_lt.1 hlt),
          MergeMap.isoExpandStep_of_le (not_lt.1 hlt), ← herase]
        congr 1
        rw [List.map_append]; congr 1
        rw [List.flatMap_map, List.map_flatMap]
        refine List.flatMap_congr fun q _ ↦ ?_
        dsimp only
        rw [hmapLookup ns₁ q.1, hmapLookup ns₂ q.2]
        cases MergeMap.nodeLookup ns₁ q.1 with
        | none => simp
        | some nd₁ =>
          cases MergeMap.nodeLookup ns₂ q.2 with
          | none => cases nd₁ <;> simp [shiftMergeNode]
          | some nd₂ => cases nd₁ <;> cases nd₂ <;> simp [shiftMergeNode, sh]
  cases M₁ with
  | trivial => cases M₂ <;> rfl
  | dag r₁ ns₁ =>
    cases M₂ with
    | trivial => rfl
    | dag r₂ ns₂ =>
      dsimp only [shiftMergeMap]
      rw [MergeMap.isIsoB_dag_eq, MergeMap.isIsoB_dag_eq, MergeMap.isoRel_eq_iterate,
        MergeMap.isoRel_eq_iterate, List.length_map, hshiftRel r₁ r₂ ns₁ ns₂ (ns₁.length + 1)]
      set R := (MergeMap.isoExpandStep ns₁ ns₂)^[ns₁.length + 1] [(r₁, r₂)]
      simp only [List.length_map, List.all_map, List.map_map]
      have hmatchEq : (fun q : ℕ × ℕ ↦ MergeMap.nodeMatchB
          (ns₁.map fun p ↦ (sh p.1, shiftMergeNode off p.2))
          (ns₂.map fun p ↦ (sh p.1, shiftMergeNode off p.2)) (sh q.1) (sh q.2)) =
          (fun q : ℕ × ℕ ↦ MergeMap.nodeMatchB ns₁ ns₂ q.1 q.2) := by
        funext q; rw [MergeMap.nodeMatchB_eq, MergeMap.nodeMatchB_eq]
        rw [hmapLookup ns₁ q.1, hmapLookup ns₂ q.2]
        cases MergeMap.nodeLookup ns₁ q.1 with
        | none => rfl
        | some nd₁ =>
          cases MergeMap.nodeLookup ns₂ q.2 with
          | none => cases nd₁ <;> rfl
          | some nd₂ => cases nd₁ <;> cases nd₂ <;> rfl
      have hnd1 : PCNF.nodupNatB (R.map (fun q ↦ sh q.1)) = PCNF.nodupNatB (R.map Prod.fst) := by
        apply Bool.eq_iff_iff.2; simp only [PCNF.nodupNatB_eq_true_iff]
        have : R.map (fun q ↦ sh q.1) = (R.map Prod.fst).map sh := by rw [List.map_map]; rfl
        rw [this]; exact List.nodup_map_iff hshInj
      have hnd2 : PCNF.nodupNatB (R.map (fun q ↦ sh q.2)) = PCNF.nodupNatB (R.map Prod.snd) := by
        apply Bool.eq_iff_iff.2; simp only [PCNF.nodupNatB_eq_true_iff]
        have : R.map (fun q ↦ sh q.2) = (R.map Prod.snd).map sh := by rw [List.map_map]; rfl
        rw [this]; exact List.nodup_map_iff hshInj
      change (decide (R.length ≤ ns₁.length) &&
          (R.all fun q ↦ MergeMap.nodeMatchB (ns₁.map fun p ↦ (sh p.1, shiftMergeNode off p.2))
            (ns₂.map fun p ↦ (sh p.1, shiftMergeNode off p.2)) (sh q.1) (sh q.2)) &&
          PCNF.nodupNatB (R.map fun q ↦ sh q.1) && PCNF.nodupNatB (R.map fun q ↦ sh q.2)) = _
      rw [hmatchEq, hnd1, hnd2]

private theorem shiftMergeMap_mergeStepB {Φ : PCNF} {u piv k off : ℕ} {M₁ M₂ M₃ : MergeMap}
    (hm : MergeMap.mergeStepB Φ u piv (k + 2) M₁ M₂ = some M₃) :
    MergeMap.mergeStepB Φ u piv (k + off + 2) (shiftMergeMap off M₁) (shiftMergeMap off M₂) =
      some (shiftMergeMap off M₃) := by
  let sh (id : ℕ) : ℕ := if id < 2 then id else id + off
  have hshInj : Function.Injective sh :=
    fun a b h ↦ by dsimp only [sh] at h; split_ifs at h <;> omega
  cases M₁ with
  | trivial =>
    rw [MergeMap.mergeStepB_trivial_left, Option.some.injEq] at hm
    subst hm; rfl
  | dag r₁ ns₁ =>
    cases M₂ with
    | trivial =>
      rw [MergeMap.mergeStepB_trivial_right, Option.some.injEq] at hm
      subst hm; rfl
    | dag r₂ ns₂ =>
      dsimp only [shiftMergeMap]
      rw [MergeMap.mergeStepB_dag_dag] at hm ⊢
      change (if (shiftMergeMap off (.dag r₁ ns₁)).isIsoB (shiftMergeMap off (.dag r₂ ns₂)) then _
        else _) = _
      rw [shiftMergeMap_isIsoB]
      by_cases hiso : (MergeMap.dag r₁ ns₁).isIsoB (.dag r₂ ns₂) = true
      · simp only [hiso, ↓reduceIte, Option.some.injEq] at hm ⊢
        have hleIff : (if r₁ < 2 then r₁ else r₁ + off) ≤ (if r₂ < 2 then r₂ else r₂ + off) ↔
            r₁ ≤ r₂ := by split_ifs <;> omega
        by_cases hle : r₁ ≤ r₂
        · simp only [hle, hleIff.2 hle, ↓reduceIte] at hm ⊢; subst hm; rfl
        · simp only [hle, hleIff.not.2 hle, ↓reduceIte] at hm ⊢; subst hm; rfl
      · simp only [hiso, Bool.false_eq_true, ↓reduceIte] at hm ⊢
        by_cases hcond : (Φ.precedesB piv u && MergeMap.compatNodesB ns₁ ns₂) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at hm; subst hm
          obtain ⟨hpr, hcomp⟩ := Eq.mp (Bool.and_eq_true _ _) hcond
          have hcompS : MergeMap.compatNodesB
              (ns₁.map fun p ↦ (sh p.1, shiftMergeNode off p.2))
              (ns₂.map fun p ↦ (sh p.1, shiftMergeNode off p.2)) = true := by
            rw [MergeMap.compatNodesB_eq_true_iff] at hcomp ⊢
            intro p hp nd hlu
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
            dsimp only at hlu
            rw [nodeLookup_shift off ns₂ q.1] at hlu
            cases hl : MergeMap.nodeLookup ns₂ q.1 with
            | none => simp [hl] at hlu
            | some nd' =>
              rw [hl] at hlu
              simp only [Option.map_some, Option.some.injEq] at hlu
              rw [← hlu, hcomp q hq nd' hl]
          dsimp only [sh] at hcompS
          have hcondS : (Φ.precedesB piv u && MergeMap.compatNodesB
              (ns₁.map fun p ↦ (if p.1 < 2 then p.1 else p.1 + off, shiftMergeNode off p.2))
              (ns₂.map fun p ↦ (if p.1 < 2 then p.1 else p.1 + off, shiftMergeNode off p.2))) =
              true := Eq.mpr (Bool.and_eq_true _ _) ⟨hpr, hcompS⟩
          simp only [hcondS, ↓reduceIte, Option.some.injEq]
          have hmergeEq : MergeMap.mergeSortedNodes
              (ns₁.map fun p ↦ (sh p.1, shiftMergeNode off p.2))
              (ns₂.map fun p ↦ (sh p.1, shiftMergeNode off p.2)) =
              (MergeMap.mergeSortedNodes ns₁ ns₂).map fun p ↦ (sh p.1, shiftMergeNode off p.2) := by
            clear hiso hcond hpr hcomp hcompS hcondS
            rw [MergeMap.mergeSortedNodes_eq_rec, MergeMap.mergeSortedNodes_eq_rec]
            induction ns₁ generalizing ns₂ with
            | nil => simp
            | cons a t₁ ih =>
              induction ns₂ with
              | nil => simp
              | cons b t₂ ih₂ =>
                rw [List.map_cons, List.map_cons, MergeMap.mergeSortedNodesRec_cons_cons,
                  MergeMap.mergeSortedNodesRec_cons_cons]
                have hlt1 : (sh a.1 < sh b.1) ↔ (a.1 < b.1) := by
                  dsimp only [sh]; split_ifs <;> omega
                have hlt2 : (sh b.1 < sh a.1) ↔ (b.1 < a.1) := by
                  dsimp only [sh]; split_ifs <;> omega
                by_cases h1 : a.1 < b.1
                · simp only [hlt1.2 h1, h1, ↓reduceIte, List.map_cons]
                  congr 1; exact ih (b :: t₂)
                · simp only [hlt1.not.2 h1, h1, ↓reduceIte]
                  by_cases h2 : b.1 < a.1
                  · simp only [hlt2.2 h2, h2, ↓reduceIte, List.map_cons]
                    exact congrArg ((sh b.1, shiftMergeNode off b.2) :: ·) ih₂
                  · simp only [hlt2.not.2 h2, h2, ↓reduceIte, List.map_cons]
                    congr 1; exact ih t₂
          have hk2 : ¬ (k + 2 < 2) := by omega
          dsimp only [sh] at hmergeEq
          rw [hmergeEq]
          simp only [hk2, ↓reduceIte, List.map_append, List.map_singleton,
            shiftMergeNode, show k + 2 + off = k + off + 2 by omega]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hm; cases hm

/-- Every valid `M-Res` derivation stores canonical constant leaves `(0, const false)` and
`(1, const true)` at node IDs `< 2`, and uses only branch node IDs `≥ 2`. -/
private theorem isMResDeriv_canonical_leaves {mode : MResMode} {Φ : PCNF}
    {ls : List (MResLine × MResStep)} (h : IsMResDeriv mode Φ ls) :
    ∀ (k : ℕ) (hk : k < ls.length), ∀ p ∈ (ls[k]).1.2,
      match p.2 with
      | .trivial => True
      | .dag _ ns => ∀ q ∈ ns,
          (q.1 = 0 → q.2 = .const false) ∧ (q.1 = 1 → q.2 = .const true) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk p hp
    have hmem : (ls[k], k) ∈ ls.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk]
    have hs := h _ hmem
    rcases hlk : ls[k] with ⟨L, step⟩
    rw [hlk] at hs hp
    cases step with
    | axiomIdx aIdx =>
      rw [checkMResStepB_axiomIdx] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [hs.2.2] at hp
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 hp
      split_ifs <;> simp
    | existWeak i _ _ =>
      rw [checkMResStepB_existWeak] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have hi : i < ls.length := hs.2.1.1.1.1.2.trans hk
      rw [List.getD_eq_getElem _ _ hi] at hs
      exact ih i hs.2.1.1.1.1.2 hi p (hs.2.2 ▸ hp)
    | univWeak i u b =>
      rw [checkMResStepB_univWeak] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have hi : i < ls.length := hs.2.1.1.1.1.2.trans hk
      rw [List.getD_eq_getElem _ _ hi] at hs
      rw [hs.2.2] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      split_ifs
      · cases b <;> simp
      · exact ih i hs.2.1.1.1.1.2 hi q hq
    | res i₁ i₂ piv =>
      rw [checkMResStepB_res] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have h1k := hs.2.1.1.1.1.1.1
      have h2k := hs.2.1.1.1.1.1.2
      have h1 : i₁ < ls.length := h1k.trans hk
      have h2 : i₂ < ls.length := h2k.trans hk
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, beq_iff_eq] at hs
      obtain ⟨hlen12, hlen31, hspec⟩ := mergeMapsListsB_eq_some_iff.1 hs.2.2
      obtain ⟨j, hj3, rfl⟩ := List.getElem_of_mem hp
      dsimp only at hj3 ⊢
      have hj1 : j < (ls[i₁]).1.2.length := by omega
      have hj2 : j < (ls[i₂]).1.2.length := by omega
      obtain ⟨-, -, hstepM⟩ := hspec j hj1 hj2 hj3
      have hc1 := ih i₁ h1k h1 _ (List.getElem_mem hj1)
      have hc2 := ih i₂ h2k h2 _ (List.getElem_mem hj2)
      cases hm1 : ((ls[i₁]).1.2[j]).2 with
      | trivial =>
        rw [hm1, MergeMap.mergeStepB_trivial_left, Option.some.injEq] at hstepM
        rw [← hstepM]; exact hc2
      | dag r₁ ns₁ =>
        cases hm2 : ((ls[i₂]).1.2[j]).2 with
        | trivial =>
          rw [hm1, hm2, MergeMap.mergeStepB_trivial_right, Option.some.injEq] at hstepM
          rw [← hstepM]; rw [hm1] at hc1; exact hc1
        | dag r₂ ns₂ =>
          rw [hm1, hm2] at hstepM; rw [hm1] at hc1; rw [hm2] at hc2
          rw [MergeMap.mergeStepB_dag_dag] at hstepM
          by_cases hiso : (MergeMap.dag r₁ ns₁).isIsoB (.dag r₂ ns₂) = true
          · simp only [hiso, ↓reduceIte, Option.some.injEq] at hstepM
            by_cases hle : r₁ ≤ r₂
            · simp only [hle, ↓reduceIte] at hstepM; rw [← hstepM]; exact hc1
            · simp only [hle, ↓reduceIte] at hstepM; rw [← hstepM]; exact hc2
          · simp only [hiso, Bool.false_eq_true, ↓reduceIte] at hstepM
            by_cases hcond :
                (Φ.precedesB piv ((ls[i₁]).1.2[j]).1 && MergeMap.compatNodesB ns₁ ns₂) = true
            · simp only [hcond, ↓reduceIte, Option.some.injEq] at hstepM
              rw [← hstepM]; dsimp only
              have hwf1 := h.lineWfB h1; have hwf2 := h.lineWfB h2
              have hs1 : MergeMap.idsSortedB ns₁ = true :=
                (MergeMap.wfB_dag_iff.1 (hm1 ▸ List.all_eq_true.1
                  (Eq.mp (Bool.and_eq_true _ _) hwf1).2 _ (List.getElem_mem hj1))).1
              have hs2 : MergeMap.idsSortedB ns₂ = true :=
                (MergeMap.wfB_dag_iff.1 (hm2 ▸ List.all_eq_true.1
                  (Eq.mp (Bool.and_eq_true _ _) hwf2).2 _ (List.getElem_mem hj2))).1
              intro q hq
              rcases List.mem_append.1 hq with hA | hB
              · rcases (MergeMap.mem_mergeSortedNodes_iff hs1 hs2
                  (Eq.mp (Bool.and_eq_true _ _) hcond).2 q).1 hA with hq1 | hq2
                · exact hc1 q hq1
                · exact hc2 q hq2
              · simp only [List.mem_singleton] at hB; subst hB; exact ⟨by omega, by omega⟩
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstepM; cases hstepM

/-- Every variable in `(regularTraceB ls).1` occurs as a resolution pivot in `ls`. -/
private theorem mem_regularTraceB_imp_pivot (ls : List (MResLine × MResStep)) :
    (regularTraceB ls).1.length = ls.length ∧
    ∀ r ∈ (regularTraceB ls).1, ∀ v ∈ r, ∃ e ∈ ls, ∃ i₁ i₂, e.2 = .res i₁ i₂ v := by
  induction ls using List.reverseRecOn with
  | nil => exact ⟨rfl, fun _ h ↦ by simp at h⟩
  | append_singleton l e ih =>
    obtain ⟨hlen, hmem⟩ := ih
    rw [regularTraceB_append_singleton]
    set st := regularTraceB l
    rcases e with ⟨L, s⟩
    cases s with
    | axiomIdx _ =>
      refine ⟨by simp [hlen], fun r hr v hv ↦ ?_⟩
      rcases List.mem_append.1 hr with h1 | h2
      · obtain ⟨e', he', rest⟩ := hmem r h1 v hv; exact ⟨e', List.mem_append_left _ he', rest⟩
      · simp only [List.mem_singleton] at h2; subst h2; simp at hv
    | existWeak i _ _ | univWeak i _ _ =>
      refine ⟨by simp [hlen], fun r hr v hv ↦ ?_⟩
      rcases List.mem_append.1 hr with h1 | h2
      · obtain ⟨e', he', rest⟩ := hmem r h1 v hv; exact ⟨e', List.mem_append_left _ he', rest⟩
      · simp only [List.mem_singleton] at h2; subst h2
        by_cases hi : i < st.1.length
        · rw [List.getD_eq_getElem _ _ hi] at hv
          obtain ⟨e', he', rest⟩ := hmem _ (List.getElem_mem hi) v hv
          exact ⟨e', List.mem_append_left _ he', rest⟩
        · rw [List.getD_eq_default _ _ (by omega)] at hv; simp at hv
    | res i₁ i₂ piv =>
      refine ⟨by simp [hlen], fun r hr v hv ↦ ?_⟩
      rcases List.mem_append.1 hr with h1 | h2
      · obtain ⟨e', he', rest⟩ := hmem r h1 v hv; exact ⟨e', List.mem_append_left _ he', rest⟩
      · simp only [List.mem_singleton] at h2; subst h2
        rcases List.mem_cons.1 (eraseDupsBy_sublist_aux.subset hv) with rfl | hrest
        · exact ⟨(L, .res i₁ i₂ v), by simp, i₁, i₂, rfl⟩
        · rcases List.mem_append.1 hrest with hA | hB
          · by_cases hi : i₁ < st.1.length
            · rw [List.getD_eq_getElem _ _ hi] at hA
              obtain ⟨e', he', rest⟩ := hmem _ (List.getElem_mem hi) v hA
              exact ⟨e', List.mem_append_left _ he', rest⟩
            · rw [List.getD_eq_default _ _ (by omega)] at hA; simp at hA
          · by_cases hi : i₂ < st.1.length
            · rw [List.getD_eq_getElem _ _ hi] at hB
              obtain ⟨e', he', rest⟩ := hmem _ (List.getElem_mem hi) v hB
              exact ⟨e', List.mem_append_left _ he', rest⟩
            · rw [List.getD_eq_default _ _ (by omega)] at hB; simp at hB

private theorem regularTraceB_same_steps {l₁ l₂ : List (MResLine × MResStep)}
    (hlen : l₁.length = l₂.length)
    (hsteps : ∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
      match (l₁[i]).2, (l₂[i]).2 with
      | .axiomIdx _, .axiomIdx _ => True
      | .res a₁ b₁ p₁, .res a₂ b₂ p₂ => a₁ = a₂ ∧ b₁ = b₂ ∧ p₁ = p₂
      | .existWeak a₁ _ _, .existWeak a₂ _ _ => a₁ = a₂
      | .univWeak a₁ _ _, .univWeak a₂ _ _ => a₁ = a₂
      | _, _ => False) :
    regularTraceB l₁ = regularTraceB l₂ := by
  induction l₁ using List.reverseRecOn generalizing l₂ with
  | nil =>
    have hnil : l₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hnil; rfl
  | append_singleton t₁ e₁ ih =>
    cases l₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton t₂ e₂ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      have hsub := ih hlen fun i h1 h2 ↦ by
        have := hsteps i (by simp; omega) (by simp; omega)
        simpa [List.getElem_append_left h1, List.getElem_append_left h2] using this
      rw [regularTraceB_append_singleton, regularTraceB_append_singleton, hsub]
      have hlast := hsteps t₁.length (by simp) (by simp [hlen])
      simp only [List.getElem_append_right le_rfl, List.getElem_append_right hlen.symm.le, ← hlen,
        Nat.sub_self, List.getElem_cons_zero] at hlast
      rcases e₁ with ⟨_, s₁⟩; rcases e₂ with ⟨_, s₂⟩
      cases s₁ <;> cases s₂ <;> first
        | exact False.elim hlast
        | rfl
        | (obtain ⟨rfl, rfl, rfl⟩ := hlast; rfl)

/-- Lift a regular base `M-Res` refutation of `Φ.restrictVar u b` (outermost universal `u`) to `Φ`.
-/
private theorem lift_regMRes_univ {Φ : PCNF} (hwf : Φ.WellFormed)
    {u : ℕ} {Z : List ℕ} {rest : List (Bool × List ℕ)}
    (hqp : Φ.qprefix = (false, u :: Z) :: rest) (b : Bool)
    {ls : List (MResLine × MResStep)} (h : checkMResRegularB .base (Φ.restrictVar u b) ls = true) :
    ∃ ls' : List (MResLine × MResStep), checkMResRegularB .base Φ ls' = true := by
  obtain ⟨hd, hreg⟩ := Eq.mp (Bool.and_eq_true _ _) h
  rw [checkMResDerivB_eq_true_iff] at hd
  obtain ⟨hwfR, hne, hderiv, hlast⟩ := hd
  have huInU : u ∈ Φ.univVars := PCNF.mem_univVars_iff.2 ⟨u :: Z, by simp [hqp], by simp⟩
  have hExEq : (Φ.restrictVar u b).existVars = Φ.existVars := by
    rw [PCNF.restrictVar_eq_restrict, PCNF.existVars_restrict, List.filter_eq_self]
    intro x hx; have : x ≠ u := fun heq ↦ hwf.disjoint_exist_univ (heq ▸ hx) huInU; simp [this]
  have hUnEq : Φ.univVars = u :: (Φ.restrictVar u b).univVars := by
    rw [PCNF.restrictVar_eq_restrict, PCNF.univVars_restrict]
    have h1 : Φ.univVars = u :: (Z ++ (rest.filter fun p ↦ !p.1).flatMap Prod.snd) := by
      rw [PCNF.univVars_of_qprefix_eq hqp]; simp
    have hnd := univVars_nodup_of_wf hwf
    rw [h1, List.nodup_cons] at hnd
    rw [h1, List.filter_cons_of_neg (by simp)]
    congr 1; symm; rw [List.filter_eq_self]
    intro v hv; simp [show v ≠ u from fun heq ↦ hnd.1 (heq ▸ hv)]
  have hprefix : ∀ (k : ℕ) (hk : k ≤ ls.length),
      ∃ out : List (MResLine × MResStep),
        IsMResDeriv .base Φ out ∧ ∃ (houtLen : out.length = k),
        (∀ (i : ℕ) (hi : i < k),
          let D := (ls[i]'(hi.trans_le hk)).1
          let L := (out[i]'(houtLen ▸ hi)).1
          L.1 = D.1 ∧
            ∃ Mu, L.2 = (u, Mu) :: D.2 ∧ (Mu = .trivial ∨ Mu = MergeMap.mkConst b)) ∧
        (∀ (i : ℕ) (hi : i < k),
          match (ls[i]'(hi.trans_le hk)).2, (out[i]'(houtLen ▸ hi)).2 with
          | .axiomIdx _, .axiomIdx _ => True
          | .res a₁ b₁ p₁, .res a₂ b₂ p₂ => a₁ = a₂ ∧ b₁ = b₂ ∧ p₁ = p₂
          | _, _ => False) := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨[], fun _ hp ↦ by simp at hp, rfl, fun _ hi ↦ by omega, fun _ hi ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨out, hout, houtLen, hspec, hst⟩ := ih (Nat.le_of_succ_le hk)
      have hkLt : k < ls.length := hk
      have hmem : (ls[k], k) ∈ ls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkLt]
      have hs := hderiv _ hmem
      rcases hlk : ls[k] with ⟨D, s⟩
      rw [hlk] at hs
      cases s with
      | existWeak _ _ _ => rw [checkMResStepB_existWeak] at hs; simp at hs
      | univWeak _ _ _ => rw [checkMResStepB_univWeak] at hs; simp at hs
      | axiomIdx aIdx =>
        rw [checkMResStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨haLt, hAnt⟩, hDax⟩ := hs
        have hmemR : (Φ.restrictVar u b).matrix[aIdx] ∈ Φ.matrix.restrictBy
            (fun w ↦ if w = u then some b else none) := List.getElem_mem haLt
        obtain ⟨A, hA, hAunsat, hAeq⟩ := CNF.mem_restrictBy.1 hmemR
        obtain ⟨a₀, ha₀, hA0⟩ := List.getElem_of_mem hA
        have hAnotB : (u, b) ∉ A := fun hm ↦ hAunsat (u, b) hm (by simp)
        have hAntA : mresClauseNonTautB A = true := by
          rw [mresClauseNonTautB_eq_true_iff] at hAnt ⊢
          intro l hl hneg
          by_cases hlu : l.1 = u
          · rcases l with ⟨v, lb⟩; dsimp only at hlu; subst hlu
            cases lb <;> cases b <;> first | exact hAnotB hl | exact hAnotB hneg
          · rw [List.getD_eq_getElem _ _ haLt] at hAnt
            exact hAnt l (by rw [← hAeq, List.mem_filter]; exact ⟨hl, by simp [hlu]⟩)
              (by rw [← hAeq, List.mem_filter]; exact ⟨hneg, by simp [hlu]⟩)
        set L := axiomMResLine Φ A
        have hL1 : L.1 = D.1 := by
          rw [hDax, List.getD_eq_getElem _ _ haLt]
          dsimp only [L]; rw [axiomMResLine_fst, axiomMResLine_fst]
          rw [hExEq, ← hAeq, List.filter_filter]
          congr 1; refine List.filter_congr fun l _ ↦ ?_
          by_cases hle : l.1 ∈ Φ.existVars
          · have : l.1 ≠ u := fun heq ↦ hwf.disjoint_exist_univ (heq ▸ hle) huInU; simp [hle, this]
          · simp [hle]
        have hL2 : ∃ Mu, L.2 = (u, Mu) :: D.2 ∧ (Mu = .trivial ∨ Mu = MergeMap.mkConst b) := by
          rw [hDax, List.getD_eq_getElem _ _ haLt]
          dsimp only [L]; rw [axiomMResLine_snd, axiomMResLine_snd]
          rw [hUnEq, List.map_cons]
          refine ⟨if (u, true) ∈ A then MergeMap.mkConst false
            else if (u, false) ∈ A then MergeMap.mkConst true else .trivial, ?_, ?_⟩
          · congr 1
            · simp only [MergeMap.mkConst_false, MergeMap.mkConst_true, decide_eq_true_eq]
              split_ifs <;> rfl
            · refine List.map_congr_left fun v hv ↦ ?_
              have hvu : v ≠ u := by
                have hnd := univVars_nodup_of_wf hwf; rw [hUnEq, List.nodup_cons] at hnd
                exact fun heq ↦ hnd.1 (heq ▸ hv)
              have hmT : ((v, true) ∈ (Φ.restrictVar u b).matrix[aIdx]) ↔ ((v, true) ∈ A) := by
                rw [← hAeq, List.mem_filter]; simp [hvu]
              have hmF : ((v, false) ∈ (Φ.restrictVar u b).matrix[aIdx]) ↔ ((v, false) ∈ A) := by
                rw [← hAeq, List.mem_filter]; simp [hvu]
              simp only [hmT, hmF]
          · cases b
            · simp [hAnotB]; by_cases hm : (u, true) ∈ A <;> simp [hm]
            · simp [hAnotB]; by_cases hm : (u, false) ∈ A <;> simp [hm]
        have hLwf : mresLineWfB Φ out.length L = true := by
          have hDwf := hderiv.lineWfB hkLt; rw [hlk] at hDwf
          rw [mresLineWfB_eq_true_iff] at hDwf ⊢
          obtain ⟨hDe, hDnt, hDk, hDm⟩ := hDwf
          obtain ⟨Mu, hMuEq, hMuV⟩ := hL2
          refine ⟨fun l hl ↦ hExEq ▸ hDe l (hL1 ▸ hl), hL1 ▸ hDnt, ?_, ?_⟩
          · rw [hMuEq, List.map_cons, hDk, hUnEq]
          · rw [hMuEq]; intro p hp
            rcases List.mem_cons.1 hp with rfl | hpt
            · rcases hMuV with rfl | rfl
              · rfl
              · exact MergeMap.wfB_mkConst Φ u b (by omega)
            · exact wfB_lift_restrict (fun x hx ↦ hExEq ▸ hx) (by omega) (hDm p hpt)
        have hstep : checkMResStepB .base Φ (out ++ [(L, .axiomIdx a₀)]) out.length
            (L, .axiomIdx a₀) = true := by
          rw [checkMResStepB_axiomIdx]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hLwf, true_and]
          rw [List.getD_eq_getElem _ _ ha₀, hA0]
          exact ⟨⟨ha₀, hAntA⟩, rfl⟩
        refine ⟨out ++ [(L, .axiomIdx a₀)], hout.append_step hstep, by simp [houtLen],
          fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · simpa [List.getElem_append_left (by omega : i < out.length)] using hspec i hlt
          · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
              List.getElem_cons_zero, hlk]
            exact ⟨hL1, hL2⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · simpa [List.getElem_append_left (by omega : i < out.length)] using hst i hlt
          · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
              List.getElem_cons_zero, hlk]
      | res i₁ i₂ piv =>
        rw [checkMResStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨⟨h1k, h2k⟩, hpivE⟩, hp1⟩, hp2⟩, hDeq⟩, hM⟩⟩ := hs
        have h1Out : i₁ < out.length := by omega
        have h2Out : i₂ < out.length := by omega
        obtain ⟨hL1e, Mu1, hL1m, hMu1⟩ := hspec i₁ h1k
        obtain ⟨hL2e, Mu2, hL2m, hMu2⟩ := hspec i₂ h2k
        rw [List.getD_eq_getElem _ _ (h1k.trans hkLt)] at hp1 hDeq hM
        rw [List.getD_eq_getElem _ _ (h2k.trans hkLt)] at hp2 hDeq hM
        rw [beq_iff_eq] at hM
        have hMu3 : ∃ Mu3, MergeMap.mergeStepB Φ u piv (out.length + 2) Mu1 Mu2 = some Mu3 ∧
            (Mu3 = .trivial ∨ Mu3 = MergeMap.mkConst b) := by
          rcases hMu1 with rfl | rfl <;> rcases hMu2 with rfl | rfl
          · exact ⟨.trivial, rfl, Or.inl rfl⟩
          · exact ⟨MergeMap.mkConst b, by cases b <;> rfl, Or.inr rfl⟩
          · exact ⟨MergeMap.mkConst b, by cases b <;> rfl, Or.inr rfl⟩
          · refine ⟨MergeMap.mkConst b, ?_, Or.inr rfl⟩
            have hwfC := MergeMap.wfB_mkConst Φ u b (by omega : 2 ≤ out.length + 2)
            have hiso := MergeMap.isIsoB_refl hwfC
            cases b
            · rw [MergeMap.mkConst_false] at hiso ⊢
              rw [MergeMap.mergeStepB_dag_of_isIsoB hiso]; simp
            · rw [MergeMap.mkConst_true] at hiso ⊢
              rw [MergeMap.mergeStepB_dag_of_isIsoB hiso]; simp
        obtain ⟨Mu3, hMu3Step, hMu3V⟩ := hMu3
        set L : MResLine := (D.1, (u, Mu3) :: D.2)
        have hMΦ : mergeMapsListsB Φ piv out.length (out[i₁]).1.2 (out[i₂]).1.2 = some L.2 := by
          rw [mergeMapsListsB_eq_some_iff] at hM ⊢
          obtain ⟨hlen12, hlen31, hms⟩ := hM
          rw [hL1m, hL2m]
          refine ⟨by simp [hlen12], by simp [L, hlen31], fun j hj1 hj2 hj3 ↦ ?_⟩
          cases j with
          | zero => exact ⟨rfl, rfl, hMu3Step⟩
          | succ j =>
            simp only [List.getElem_cons_succ, L]
            have hj1' : j < (ls[i₁]).1.2.length := by simpa using hj1
            obtain ⟨hu, hu3, hstepM⟩ := hms j hj1' (by simpa using hj2)
              (by simpa [L] using hj3)
            refine ⟨hu, hu3, ?_⟩
            -- `mergeStepB` on `u' ≠ u` depends only on `precedesB piv u'`, which matches in `Φ`!
            have hwf1 := hderiv.lineWfB (h1k.trans hkLt)
            have hu'InU : ((ls[i₁]).1.2[j]).1 ∈ (Φ.restrictVar u b).univVars := by
              have hkeys : (ls[i₁]).1.2.map Prod.fst = (Φ.restrictVar u b).univVars :=
                (mresLineWfB_eq_true_iff.1 hwf1).2.2.1
              rw [← hkeys]; exact List.mem_map_of_mem (List.getElem_mem hj1')
            have hu'Φ : ((ls[i₁]).1.2[j]).1 ∈ Φ.univVars := by
              rw [hUnEq]; exact List.mem_cons_of_mem _ hu'InU
            have hprEq : Φ.precedesB piv ((ls[i₁]).1.2[j]).1 =
                (Φ.restrictVar u b).precedesB piv ((ls[i₁]).1.2[j]).1 := by
              apply Bool.eq_iff_iff.2; simp only [PCNF.precedesB_eq_true_iff]
              have hne1 : piv ≠ u :=
                fun heq ↦ hwf.disjoint_exist_univ (heq ▸ (hExEq ▸ hpivE)) huInU
              have hne2 : ((ls[i₁]).1.2[j]).1 ≠ u := by
                have hnd := univVars_nodup_of_wf hwf; rw [hUnEq, List.nodup_cons] at hnd
                exact fun heq ↦ hnd.1 (heq ▸ hu'InU)
              exact ⟨fun hp ↦ PCNF.precedes_restrict_of_opposite (by simp [hne1]) (by simp [hne2])
                (Or.inl ⟨hExEq ▸ hpivE, hu'Φ⟩) hwf hp,
                fun hp ↦ (PCNF.precedes_of_precedes_restrict hp).1⟩
            simp only [← houtLen] at hstepM
            cases hm1 : ((ls[i₁]).1.2[j]).2 <;> cases hm2 : ((ls[i₂]).1.2[j]).2 <;>
              rw [hm1, hm2] at hstepM
            · exact hstepM
            · exact hstepM
            · exact hstepM
            · rw [MergeMap.mergeStepB_dag_dag] at hstepM ⊢; rwa [hprEq]
        have hLwf : mresLineWfB Φ out.length L = true := by
          have hDwf := hderiv.lineWfB hkLt; rw [hlk] at hDwf
          rw [mresLineWfB_eq_true_iff] at hDwf ⊢
          obtain ⟨hDe, hDnt, hDk, hDm⟩ := hDwf
          refine ⟨fun l hl ↦ hExEq ▸ hDe l hl, hDnt, by simp only [L, List.map_cons, hDk, ← hUnEq],
            ?_⟩
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hpt
          · rcases hMu3V with rfl | rfl
            · rfl
            · exact MergeMap.wfB_mkConst Φ u b (by omega)
          · exact wfB_lift_restrict (fun x hx ↦ hExEq ▸ hx) (by omega) (hDm p hpt)
        have hstep : checkMResStepB .base Φ (out ++ [(L, MResStep.res i₁ i₂ piv)]) out.length
            (L, MResStep.res i₁ i₂ piv) = true := by
          rw [checkMResStepB_res]; simp only [Bool.and_eq_true, decide_eq_true_eq, hLwf, true_and]
          rw [List.getD_eq_getElem (out ++ [(L, MResStep.res i₁ i₂ piv)]) _ (n := i₁)
              (by rw [List.length_append]; omega), List.getElem_append_left h1Out,
            List.getD_eq_getElem (out ++ [(L, MResStep.res i₁ i₂ piv)]) _ (n := i₂)
              (by rw [List.length_append]; omega), List.getElem_append_left h2Out, hL1e, hL2e]
          exact ⟨⟨⟨⟨⟨⟨h1Out, h2Out⟩, hExEq ▸ hpivE⟩, hp1⟩, hp2⟩, hDeq⟩, beq_iff_eq.2 hMΦ⟩
        refine ⟨out ++ [(L, .res i₁ i₂ piv)], hout.append_step hstep, by simp [houtLen],
          fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · simpa [List.getElem_append_left (by omega : i < out.length)] using hspec i hlt
          · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
              List.getElem_cons_zero, hlk]
            dsimp only [L]
            exact ⟨rfl, Mu3, rfl, hMu3V⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · simpa [List.getElem_append_left (by omega : i < out.length)] using hst i hlt
          · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
              List.getElem_cons_zero, hlk]
            exact ⟨trivial, trivial, trivial⟩
  obtain ⟨out, hout, houtLen, hspec, hst⟩ := hprefix ls.length le_rfl
  have hlastIdx : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hlastOut : ls.length - 1 < out.length := by omega
  have hlastEq : (out[ls.length - 1]).1.1 = [] := by
    rw [(hspec (ls.length - 1) hlastIdx).1, ← List.getD_eq_getElem _ _ hlastIdx]; exact hlast
  have hregOut : (regularTraceB out).2 = true := by
    rw [← regularTraceB_same_steps houtLen.symm fun i h1 h2 ↦ by
      have h := hst i h1
      rcases h1' : (ls[i]).2 with _ | _ | _ | _ <;> rcases h2' : (out[i]).2 with _ | _ | _ | _ <;>
        simp only [h1', h2'] at h ⊢; exact h]
    exact hreg
  refine ⟨out, Eq.mpr (Bool.and_eq_true _ _) ⟨checkMResDerivB_eq_true_iff.2 ⟨hwf,
    fun hn ↦ by rw [hn] at houtLen; exact hne (List.eq_nil_of_length_eq_zero houtLen.symm),
    hout, by rw [houtLen, List.getD_eq_getElem _ _ hlastOut]; exact hlastEq⟩, hregOut⟩⟩

/-- Lift a regular base `M-Res` refutation of `Φ.restrictVar x b` (outermost existential `x`) to a
regular base `M-Res` derivation of `[]` or `[(x, !b)]` in `Φ`. -/
private theorem lift_regMRes_exist {Φ : PCNF} (hwf : Φ.WellFormed)
    {x : ℕ} {Z : List ℕ} {rest : List (Bool × List ℕ)}
    (hqp : Φ.qprefix = (true, x :: Z) :: rest) (b : Bool)
    {ls : List (MResLine × MResStep)} (h : checkMResRegularB .base (Φ.restrictVar x b) ls = true) :
    ∃ out : List (MResLine × MResStep),
      IsMResDeriv .base Φ out ∧ out ≠ [] ∧ (regularTraceB out).2 = true ∧
      (∀ e ∈ out, ∀ i₁ i₂ piv, e.2 = .res i₁ i₂ piv → piv ≠ x) ∧
      ((out.getD (out.length - 1) dummyMResEntry).1.1 = [] ∨
        (out.getD (out.length - 1) dummyMResEntry).1.1 = [(x, !b)]) := by
  obtain ⟨hd, hreg⟩ := Eq.mp (Bool.and_eq_true _ _) h
  rw [checkMResDerivB_eq_true_iff] at hd
  obtain ⟨hwfR, hne, hderiv, hlast⟩ := hd
  have hxInE : x ∈ Φ.existVars := PCNF.mem_existVars_iff.2 ⟨x :: Z, by simp [hqp], by simp⟩
  have hUnEq : (Φ.restrictVar x b).univVars = Φ.univVars := by
    rw [PCNF.restrictVar_eq_restrict, PCNF.univVars_restrict, List.filter_eq_self]
    intro u hu; have : u ≠ x := fun heq ↦ hwf.disjoint_exist_univ hxInE (heq ▸ hu); simp [this]
  have hExEq : (Φ.restrictVar x b).existVars = Φ.existVars.filter (· ≠ x) := by
    rw [PCNF.restrictVar_eq_restrict, PCNF.existVars_restrict]; congr 1
    funext w; by_cases hw : w = x <;> simp [hw]
  have hprefix : ∀ (k : ℕ) (hk : k ≤ ls.length),
      ∃ out : List (MResLine × MResStep),
        IsMResDeriv .base Φ out ∧ ∃ (houtLen : out.length = k),
        (∀ (i : ℕ) (hi : i < k),
          let D := (ls[i]'(hi.trans_le hk)).1
          let L := (out[i]'(houtLen ▸ hi)).1
          L.2 = D.2 ∧ (L.1.filter fun l ↦ l != (x, !b)) = D.1 ∧
            (∀ l ∈ L.1, l.1 = x → l.2 = !b) ∧ L.1.Nodup) ∧
        (∀ (i : ℕ) (hi : i < k),
          match (ls[i]'(hi.trans_le hk)).2, (out[i]'(houtLen ▸ hi)).2 with
          | .axiomIdx _, .axiomIdx _ => True
          | .res a₁ b₁ p₁, .res a₂ b₂ p₂ => a₁ = a₂ ∧ b₁ = b₂ ∧ p₁ = p₂
          | _, _ => False) := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨[], fun _ hp ↦ by simp at hp, rfl, fun _ hi ↦ by omega, fun _ hi ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨out, hout, houtLen, hspec, hst⟩ := ih (Nat.le_of_succ_le hk)
      have hkLt : k < ls.length := hk
      have hmem : (ls[k], k) ∈ ls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkLt]
      have hs := hderiv _ hmem
      rcases hlk : ls[k] with ⟨D, s⟩
      rw [hlk] at hs
      cases s with
      | existWeak _ _ _ => rw [checkMResStepB_existWeak] at hs; simp at hs
      | univWeak _ _ _ => rw [checkMResStepB_univWeak] at hs; simp at hs
      | axiomIdx aIdx =>
        rw [checkMResStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨haLt, hAnt⟩, hDax⟩ := hs
        have hmemR : (Φ.restrictVar x b).matrix[aIdx] ∈ Φ.matrix.restrictBy
            (fun w ↦ if w = x then some b else none) := List.getElem_mem haLt
        obtain ⟨A, hA, hAunsat, hAeq⟩ := CNF.mem_restrictBy.1 hmemR
        obtain ⟨a₀, ha₀, hA0⟩ := List.getElem_of_mem hA
        have hAnotB : (x, b) ∉ A := fun hm ↦ hAunsat (x, b) hm (by simp)
        have hAntA : mresClauseNonTautB A = true := by
          rw [mresClauseNonTautB_eq_true_iff] at hAnt ⊢
          intro l hl hneg
          by_cases hlx : l.1 = x
          · rcases l with ⟨v, lb⟩; dsimp only at hlx; subst hlx; cases lb <;> cases b <;> simp_all
          · rw [List.getD_eq_getElem _ _ haLt] at hAnt
            exact hAnt l (by rw [← hAeq, List.mem_filter]; exact ⟨hl, by simp [hlx]⟩)
              (by rw [← hAeq, List.mem_filter]; exact ⟨hneg, by simp [hlx]⟩)
        set L := axiomMResLine Φ A
        have hL2 : L.2 = D.2 := by
          rw [hDax, List.getD_eq_getElem _ _ haLt]
          dsimp only [L]; rw [axiomMResLine_snd, axiomMResLine_snd, hUnEq]
          refine List.map_congr_left fun u hu ↦ ?_
          have hux : u ≠ x := fun heq ↦ hwf.disjoint_exist_univ hxInE (heq ▸ hu)
          have hmT : ((u, true) ∈ (Φ.restrictVar x b).matrix[aIdx]) ↔ ((u, true) ∈ A) := by
            rw [← hAeq, List.mem_filter]; simp [hux]
          have hmF : ((u, false) ∈ (Φ.restrictVar x b).matrix[aIdx]) ↔ ((u, false) ∈ A) := by
            rw [← hAeq, List.mem_filter]; simp [hux]
          simp only [hmT, hmF]
        have hL1 : (L.1.filter fun l ↦ l != (x, !b)) = D.1 := by
          rw [hDax, List.getD_eq_getElem _ _ haLt]
          dsimp only [L]; rw [axiomMResLine_fst, axiomMResLine_fst]
          have hfe := filter_eraseDupsBy_key (id : Literal ℕ → Literal ℕ) (fun l ↦ l != (x, !b))
            (l := A.filter fun l ↦ decide (l.1 ∈ Φ.existVars))
          dsimp only [id_eq] at hfe
          rw [hfe, hExEq, ← hAeq, List.filter_filter, List.filter_filter]
          congr 1; refine List.filter_congr fun l hl ↦ ?_
          by_cases hle : l.1 ∈ Φ.existVars <;> by_cases hlx : l.1 = x
          · rcases l with ⟨lv, lb⟩; dsimp only at hlx ⊢; subst hlx
            have hlb : lb = !b := by cases lb <;> cases b <;> simp_all
            subst hlb; simp
          · have : (l != (x, !b)) = true := bne_iff_ne.2 fun heq ↦ hlx (congrArg Prod.fst heq)
            simp [hle, hlx, this]
          · simp [hle]
          · simp [hle]
        have hLval : ∀ l ∈ L.1, l.1 = x → l.2 = !b := fun l hl hlx ↦ by
          dsimp only [L] at hl; rw [axiomMResLine_fst] at hl
          have h1 := List.mem_of_mem_filter (mem_eraseDupsBy_beq.1 hl)
          rcases l with ⟨lv, lb⟩; dsimp only at h1 hlx ⊢; subst hlx
          cases lb <;> cases b <;> simp_all
        have hLwf : mresLineWfB Φ out.length L = true := by
          have hDwf := hderiv.lineWfB hkLt; rw [hlk] at hDwf
          rw [mresLineWfB_eq_true_iff] at hDwf ⊢
          obtain ⟨_, _, hDk, hDm⟩ := hDwf
          refine ⟨fun l hl ↦ of_decide_eq_true (List.mem_filter.1
            (mem_eraseDupsBy_beq.1 hl)).2, ?_, hL2 ▸ hUnEq ▸ hDk, ?_⟩
          · rw [mresClauseNonTautB_eq_true_iff]
            intro l hl hneg
            rw [mresClauseNonTautB_eq_true_iff] at hAntA
            exact hAntA l (List.mem_of_mem_filter (mem_eraseDupsBy_beq.1 hl))
              (List.mem_of_mem_filter (mem_eraseDupsBy_beq.1 hneg))
          · rw [hL2]; intro p hp
            exact wfB_lift_restrict (fun v hv ↦ (List.mem_filter.1 (hExEq ▸ hv)).1)
              (by omega) (hDm p hp)
        have hstep : checkMResStepB .base Φ (out ++ [(L, .axiomIdx a₀)]) out.length
            (L, .axiomIdx a₀) = true := by
          rw [checkMResStepB_axiomIdx]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hLwf, true_and]
          rw [List.getD_eq_getElem _ _ ha₀, hA0]
          exact ⟨⟨ha₀, hAntA⟩, rfl⟩
        refine ⟨out ++ [(L, .axiomIdx a₀)], hout.append_step hstep, by simp [houtLen],
          fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · simpa [List.getElem_append_left (by omega : i < out.length)] using hspec i hlt
          · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
              List.getElem_cons_zero, hlk]
            exact ⟨hL2, hL1, hLval, nodup_eraseDupsBy_beq _⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · simpa [List.getElem_append_left (by omega : i < out.length)] using hst i hlt
          · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
              List.getElem_cons_zero, hlk]
      | res i₁ i₂ piv =>
        rw [checkMResStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨⟨h1k, h2k⟩, hpivE⟩, hp1⟩, hp2⟩, hDeq⟩, hM⟩⟩ := hs
        have h1Out : i₁ < out.length := by omega
        have h2Out : i₂ < out.length := by omega
        obtain ⟨hL1m, hL1e, hL1v, _⟩ := hspec i₁ h1k
        obtain ⟨hL2m, hL2e, hL2v, _⟩ := hspec i₂ h2k
        rw [List.getD_eq_getElem _ _ (h1k.trans hkLt)] at hp1 hDeq hM
        rw [List.getD_eq_getElem _ _ (h2k.trans hkLt)] at hp2 hDeq hM
        rw [beq_iff_eq] at hM
        have hpivMem : piv ∈ Φ.existVars.filter (· ≠ x) := hExEq ▸ hpivE
        have hpivEΦ : piv ∈ Φ.existVars := (List.mem_filter.1 hpivMem).1
        have hpivNeX : piv ≠ x := of_decide_eq_true (List.mem_filter.1 hpivMem).2
        set C := ((out[i₁]).1.1.filter (· != (piv, true)) ++
          (out[i₂]).1.1.filter (· != (piv, false))).eraseDupsBy (· == ·)
        set L : MResLine := (C, D.2)
        have hL1 : (L.1.filter fun l ↦ l != (x, !b)) = D.1 := by
          rw [hDeq, ← hL1e, ← hL2e]
          dsimp only [L, C]
          have hfe := filter_eraseDupsBy_key (id : Literal ℕ → Literal ℕ) (fun l ↦ l != (x, !b))
            (l := (out[i₁]).1.1.filter (· != (piv, true)) ++
              (out[i₂]).1.1.filter (· != (piv, false)))
          dsimp only [id_eq] at hfe
          rw [hfe, List.filter_append, List.filter_filter, List.filter_filter, List.filter_filter,
            List.filter_filter]
          congr 1; congr 1
          · congr 1; funext l; exact Bool.and_comm _ _
          · congr 1; funext l; exact Bool.and_comm _ _
        have hLval : ∀ l ∈ L.1, l.1 = x → l.2 = !b := fun l hl hlx ↦ by
          rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_filter, List.mem_filter] at hl
          rcases hl with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hL1v l h1 hlx
          · exact hL2v l h2 hlx
        have hMΦ : mergeMapsListsB Φ piv out.length (out[i₁]).1.2 (out[i₂]).1.2 = some L.2 := by
          rw [hL1m, hL2m]
          simp only [← houtLen] at hM
          rw [mergeMapsListsB_eq_some_iff] at hM ⊢
          obtain ⟨hlen12, hlen31, hms⟩ := hM
          refine ⟨hlen12, hlen31, fun j hj1 hj2 hj3 ↦ ?_⟩
          obtain ⟨hu, hu3, hstepM⟩ := hms j hj1 hj2 hj3
          refine ⟨hu, hu3, ?_⟩
          have hwf1 := hderiv.lineWfB (h1k.trans hkLt)
          have hu'InU : ((ls[i₁]).1.2[j]).1 ∈ Φ.univVars := by
            have hkeys : (ls[i₁]).1.2.map Prod.fst = (Φ.restrictVar x b).univVars :=
              (mresLineWfB_eq_true_iff.1 hwf1).2.2.1
            rw [← hUnEq, ← hkeys]; exact List.mem_map_of_mem (List.getElem_mem _)
          have hprEq : Φ.precedesB piv ((ls[i₁]).1.2[j]).1 =
              (Φ.restrictVar x b).precedesB piv ((ls[i₁]).1.2[j]).1 := by
            apply Bool.eq_iff_iff.2; simp only [PCNF.precedesB_eq_true_iff]
            have hne2 : ((ls[i₁]).1.2[j]).1 ≠ x := fun heq ↦
              hwf.disjoint_exist_univ hxInE (heq ▸ hu'InU)
            exact ⟨fun hp ↦ PCNF.precedes_restrict_of_opposite (by simp [hpivNeX]) (by simp [hne2])
              (Or.inl ⟨hpivEΦ, hu'InU⟩) hwf hp,
              fun hp ↦ (PCNF.precedes_of_precedes_restrict hp).1⟩
          cases hm1 : ((ls[i₁]).1.2[j]).2 <;> cases hm2 : ((ls[i₂]).1.2[j]).2 <;>
            rw [hm1, hm2] at hstepM
          · exact hstepM
          · exact hstepM
          · exact hstepM
          · rw [MergeMap.mergeStepB_dag_dag] at hstepM ⊢; rwa [hprEq]
        have hLwf : mresLineWfB Φ out.length L = true := by
          have hDwf := hderiv.lineWfB hkLt; rw [hlk] at hDwf
          have hwf1 := hout.lineWfB h1Out; have hwf2 := hout.lineWfB h2Out
          rw [mresLineWfB_eq_true_iff] at hDwf hwf1 hwf2 ⊢
          refine ⟨fun l hl ↦ ?_, ?_, hUnEq ▸ hDwf.2.2.1, ?_⟩
          · rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_filter, List.mem_filter] at hl
            rcases hl with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hwf1.1 l h1
            · exact hwf2.1 l h2
          · rw [mresClauseNonTautB_eq_true_iff]
            intro l hl hneg
            by_cases hlx : l.1 = x
            · have h1 := hLval l hl hlx
              have h2 := hLval (l.1, !l.2) hneg hlx
              rw [h1] at h2; cases b <;> cases h2
            · have hne1 : (l != (x, !b)) = true :=
              bne_iff_ne.2 fun heq ↦ hlx (congrArg Prod.fst heq)
              have hne2 : ((l.1, !l.2) != (x, !b)) = true :=
                bne_iff_ne.2 fun heq ↦ hlx (congrArg Prod.fst heq)
              have hm1 : l ∈ D.1 := by rw [← hL1, List.mem_filter]; exact ⟨hl, hne1⟩
              have hm2 : (l.1, !l.2) ∈ D.1 := by rw [← hL1, List.mem_filter]; exact ⟨hneg, hne2⟩
              exact mresClauseNonTautB_eq_true_iff.1 hDwf.2.1 l hm1 hm2
          · intro p hp
            exact wfB_lift_restrict (fun v hv ↦ (List.mem_filter.1 (hExEq ▸ hv)).1)
              (by omega) (hDwf.2.2.2 p hp)
        have hstep : checkMResStepB .base Φ (out ++ [(L, MResStep.res i₁ i₂ piv)]) out.length
            (L, MResStep.res i₁ i₂ piv) = true := by
          rw [checkMResStepB_res]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hLwf, true_and]
          rw [List.getD_eq_getElem (out ++ [(L, MResStep.res i₁ i₂ piv)]) _ (n := i₁)
              (by rw [List.length_append]; omega),
            List.getElem_append_left h1Out,
            List.getD_eq_getElem (out ++ [(L, MResStep.res i₁ i₂ piv)]) _ (n := i₂)
              (by rw [List.length_append]; omega),
            List.getElem_append_left h2Out]
          refine ⟨⟨⟨⟨⟨⟨h1Out, h2Out⟩, hpivEΦ⟩, ?_⟩, ?_⟩, rfl⟩, beq_iff_eq.2 hMΦ⟩
          · rw [← hL1e, List.mem_filter] at hp1; exact hp1.1
          · rw [← hL2e, List.mem_filter] at hp2; exact hp2.1
        refine ⟨out ++ [(L, .res i₁ i₂ piv)], hout.append_step hstep, by simp [houtLen],
          fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · simpa [List.getElem_append_left (by omega : i < out.length)] using hspec i hlt
          · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
              List.getElem_cons_zero, hlk]
            exact ⟨rfl, hL1, hLval, nodup_eraseDupsBy_beq _⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · simpa [List.getElem_append_left (by omega : i < out.length)] using hst i hlt
          · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
              List.getElem_cons_zero, hlk]
            exact ⟨trivial, trivial, trivial⟩
  obtain ⟨out, hout, houtLen, hspec, hst⟩ := hprefix ls.length le_rfl
  have hlastIdx : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hlastOut : ls.length - 1 < out.length := by omega
  obtain ⟨-, hCe, hCv, hnd⟩ := hspec (ls.length - 1) hlastIdx
  have hCeNil : ((out[ls.length - 1]).1.1.filter fun l ↦ l != (x, !b)) = [] := by
    rw [hCe, ← List.getD_eq_getElem _ _ hlastIdx]; exact hlast
  have hallEq : ∀ l ∈ (out[ls.length - 1]).1.1, l = (x, !b) := fun l hl ↦ by
    by_contra hne'
    have hmem' : l ∈ (out[ls.length - 1]).1.1.filter (fun l ↦ l != (x, !b)) :=
      List.mem_filter.2 ⟨hl, bne_iff_ne.2 hne'⟩
    rw [hCeNil] at hmem'; simp at hmem'
  have hregOut : (regularTraceB out).2 = true := by
    rw [← regularTraceB_same_steps houtLen.symm fun i h1 h2 ↦ by
      have h := hst i h1
      rcases h1' : (ls[i]).2 with _ | _ | _ | _ <;> rcases h2' : (out[i]).2 with _ | _ | _ | _ <;>
        simp only [h1', h2'] at h ⊢; exact h]
    exact hreg
  have hnoX : ∀ e ∈ out, ∀ i₁ i₂ piv, e.2 = .res i₁ i₂ piv → piv ≠ x := by
    intro e he i₁ i₂ piv hres
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hjL : j < ls.length := by omega
    have hstJ := hst j hjL
    rw [hres] at hstJ
    cases hs : (ls[j]).2 with
    | res a b p =>
      rw [hs] at hstJ
      obtain ⟨_, _, rfl⟩ := hstJ
      have hm : (ls[j], j) ∈ ls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hjL]
      have hstep := hderiv _ hm
      rw [show ls[j] = ((ls[j]).1, .res a b p) from Prod.ext rfl hs, checkMResStepB_res] at hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
      have hpMem : p ∈ Φ.existVars.filter (· ≠ x) := hExEq ▸ hstep.2.1.1.1.1.2
      exact of_decide_eq_true (List.mem_filter.1 hpMem).2
    | axiomIdx _ | existWeak _ _ _ | univWeak _ _ _ => rw [hs] at hstJ; exact absurd hstJ id
  refine ⟨out, hout,
    fun hn ↦ by rw [hn] at houtLen; exact hne (List.eq_nil_of_length_eq_zero houtLen.symm),
    hregOut, hnoX, ?_⟩
  rw [houtLen, List.getD_eq_getElem _ _ hlastOut]
  rcases he : (out[ls.length - 1]).1.1 with _ | ⟨l, tail⟩
  · exact Or.inl rfl
  · right
    have hlEq : l = (x, !b) := hallEq l (by simp [he])
    have htail : tail = [] := List.eq_nil_iff_forall_not_mem.2 fun l' hl' ↦ by
      have hnd' : (l :: tail).Nodup := he ▸ hnd
      rw [List.nodup_cons] at hnd'
      exact hnd'.1 ((hallEq l' (by simp [he, hl'])).trans hlEq.symm ▸ hl')
    rw [hlEq, htail]

/-- Refutational completeness of regular `M-Res` (`.base` mode) on `FalsePCNF`. -/
theorem complete_regMRes (Φ : PCNF) (hΦ : Φ ∈ FalsePCNF) :
    ∃ ls : List (MResLine × MResStep), checkMResRegularB .base Φ ls = true := by
  obtain ⟨hwf, hf⟩ := hΦ
  suffices ∀ (n : ℕ) (Ψ : PCNF), Ψ.vars.length = n → Ψ.WellFormed → Ψ.IsFalse →
      ∃ ls, checkMResRegularB .base Ψ ls = true from
    this Φ.vars.length Φ rfl hwf hf
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Ψ hlen hwfΨ hfΨ
    rcases hqp : Ψ.qprefix with _ | ⟨⟨q, Z⟩, rest⟩
    · rw [PCNF.isFalse_iff_eval_false_of_qprefix_nil hqp, Bool.eq_false_iff, ne_eq,
        CNF.eval_eq_true_iff] at hfΨ
      push Not at hfΨ
      obtain ⟨A, hA, _⟩ := hfΨ
      have hAnil : A = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl ↦ by
        have := hwfΨ.2.2.2 l.1 (CNF.mem_vars.2 ⟨A, hA, l.2, hl⟩)
        rw [PCNF.vars_eq_nil_of_qprefix_nil hqp] at this; simp at this
      subst hAnil
      obtain ⟨aIdx, haLt, haEq⟩ := List.getElem_of_mem hA
      refine ⟨[(([], []), .axiomIdx aIdx)], ?_⟩
      refine Eq.mpr (Bool.and_eq_true _ _) ⟨checkMResDerivB_eq_true_iff.2
        ⟨hwfΨ, by simp, fun p hp ↦ ?_, rfl⟩, rfl⟩
      simp only [List.zipIdx_singleton, List.mem_singleton] at hp; subst hp
      rw [checkMResStepB_axiomIdx]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem _ _ haLt, haEq]
      have huNil := PCNF.univVars_eq_nil_of_qprefix_nil hqp
      exact ⟨mresLineWfB_eq_true_iff.2 ⟨by simp, mresClauseNonTautB_nil, by simp [huNil], by simp⟩,
        ⟨haLt, mresClauseNonTautB_nil⟩,
        Prod.ext (by simp) (by simp [huNil])⟩
    · have hZne : Z ≠ [] := hwfΨ.2.1 (q, Z) (by simp [hqp])
      rcases hZ : Z with _ | ⟨v, Z'⟩
      · exact absurd hZ hZne
      · subst hZ
        have hlenDrop : ∀ b : Bool, (Ψ.restrictVar v b).vars.length < n := fun b ↦ by
          rw [← hlen, PCNF.restrictVar_eq_restrict, PCNF.vars_restrict]
          have hvMem : v ∈ Ψ.vars := PCNF.mem_vars_iff.2 ⟨(q, v :: Z'), by simp [hqp], by simp⟩
          suffices ∀ l : List ℕ, v ∈ l →
              (l.filter fun w ↦ (if w = v then some b else none).isNone).length < l.length from
            this Ψ.vars hvMem
          intro l; induction l with
          | nil => intro hm; simp at hm
          | cons a t iht =>
            intro hm; by_cases hav : a = v
            · subst hav; have := List.length_filter_le
                (fun w ↦ (if w = a then some b else none).isNone) t
              simp only [List.filter_cons, ↓reduceIte, Option.isNone_some, Bool.false_eq_true,
                List.length_cons]; omega
            · rcases List.mem_cons.1 hm with rfl | ht
              · exact absurd rfl hav
              · have := iht ht; simp only [List.filter_cons, hav, ↓reduceIte, Option.isNone_none,
                  List.length_cons]; omega
        cases q
        · obtain ⟨b, hb⟩ := (PCNF.isFalse_head_univ_iff hwfΨ hqp).1 hfΨ
          obtain ⟨ls, hls⟩ := ih _ (hlenDrop b) _ rfl (hwfΨ.restrict _) hb
          exact lift_regMRes_univ hwfΨ hqp b hls
        · have hρ : ∀ b : Bool, Ψ.IsExistRestriction (fun w ↦ if w = v then some b else none) :=
            fun b w hw ↦ by
              by_cases hwv : w = v
              · subst w; exact PCNF.mem_existVars_iff.2 ⟨v :: Z', by simp [hqp], by simp⟩
              · simp [hwv] at hw
          obtain ⟨ls0, hls0⟩ := ih _ (hlenDrop false) _ rfl (hwfΨ.restrict _)
            (hfΨ.restrict hwfΨ (hρ false))
          obtain ⟨ls1, hls1⟩ := ih _ (hlenDrop true) _ rfl (hwfΨ.restrict _)
            (hfΨ.restrict hwfΨ (hρ true))
          obtain ⟨out0, hout0, hout0Ne, hreg0, hnoX0, h0⟩ := lift_regMRes_exist hwfΨ hqp false hls0
          obtain ⟨out1, hout1, hout1Ne, hreg1, hnoX1, h1⟩ := lift_regMRes_exist hwfΨ hqp true hls1
          rcases h0 with h0 | h0
          · exact ⟨out0, Eq.mpr (Bool.and_eq_true _ _)
              ⟨checkMResDerivB_eq_true_iff.2 ⟨hwfΨ, hout0Ne, hout0, h0⟩, hreg0⟩⟩
          · rcases h1 with h1 | h1
            · exact ⟨out1, Eq.mpr (Bool.and_eq_true _ _)
                ⟨checkMResDerivB_eq_true_iff.2 ⟨hwfΨ, hout1Ne, hout1, h1⟩, hreg1⟩⟩
            · -- Shift `out1` by `out0.length` (preserving `compatNodesB` and regularity!) and
              -- resolve `[(v, true)]` with `[(v, false)]` on `v`!
              let shiftStep (off : ℕ) : MResStep → MResStep
                | .axiomIdx a => .axiomIdx a
                | .res i₁ i₂ p => .res (i₁ + off) (i₂ + off) p
                | .existWeak i x b => .existWeak (i + off) x b
                | .univWeak i u b => .univWeak (i + off) u b
              let off := out0.length
              let out1S := out1.map fun e ↦
                ((e.1.1, e.1.2.map fun p ↦ (p.1, shiftMergeMap off p.2)), shiftStep off e.2)
              have hcomb : IsMResDeriv .base Ψ (out0 ++ out1S) := by
                intro p hp
                rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
                obtain ⟨hi, hpi⟩ := hp
                by_cases hlt : p.2 < off
                · have hpe : p.1 = out0[p.2] := by
                    rw [List.getElem_append_left hlt] at hpi; exact hpi.symm
                  have h0m := hout0 (out0[p.2], p.2)
                    (by rw [List.mem_zipIdx_iff_getElem?,
                      List.getElem?_eq_getElem hlt])
                  rw [hpe]
                  rcases h0e : out0[p.2] with ⟨L, s⟩; rw [h0e] at h0m
                  cases s with
                  | axiomIdx _ => exact h0m
                  | existWeak _ _ _ => rw [checkMResStepB_existWeak] at h0m; simp at h0m
                  | univWeak _ _ _ => rw [checkMResStepB_univWeak] at h0m; simp at h0m
                  | res i₁ i₂ piv =>
                    rw [checkMResStepB_res] at h0m ⊢
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0m ⊢
                    have hj1 : i₁ < off := h0m.2.1.1.1.1.1.1.trans hlt
                    have hj2 : i₂ < off := h0m.2.1.1.1.1.1.2.trans hlt
                    rw [List.getD_eq_getElem (out0 ++ out1S) _ (n := i₁)
                        (by rw [List.length_append]; omega),
                      List.getElem_append_left hj1,
                      List.getD_eq_getElem (out0 ++ out1S) _ (n := i₂)
                        (by rw [List.length_append]; omega),
                      List.getElem_append_left hj2,
                      ← List.getD_eq_getElem _ _ hj1, ← List.getD_eq_getElem _ _ hj2]
                    exact h0m
                · push Not at hlt
                  set idx1 := p.2 - off
                  have hidx1 : idx1 < out1.length := by
                    simp only [List.length_append, List.length_map, out1S, off] at hi; omega
                  have hpe : p.1 = ((out1[idx1].1.1,
                      out1[idx1].1.2.map fun q ↦ (q.1, shiftMergeMap off q.2)),
                      shiftStep off out1[idx1].2) := by
                    rw [List.getElem_append_right hlt] at hpi; simpa [out1S] using hpi.symm
                  have h1m := hout1 (out1[idx1], idx1)
                    (by rw [List.mem_zipIdx_iff_getElem?,
                      List.getElem?_eq_getElem hidx1])
                  have hwf0 := hout1.lineWfB hidx1
                  rw [hpe]
                  rcases h1e : out1[idx1] with ⟨L, s⟩; rw [h1e] at h1m hwf0
                  have hwfS : mresLineWfB Ψ p.2 (L.1, L.2.map fun q ↦ (q.1,
                    shiftMergeMap off q.2)) = true := by
                    rw [mresLineWfB_eq_true_iff] at hwf0 ⊢
                    refine ⟨hwf0.1, hwf0.2.1, by rw [List.map_map]; exact hwf0.2.2.1, fun q hq ↦ ?_⟩
                    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
                    have := shiftMergeMap_wfB (off := off) (hwf0.2.2.2 r hr)
                    simpa [show idx1 + 3 + off = p.2 + 3 by omega] using this
                  cases s with
                  | axiomIdx aIdx =>
                    rw [checkMResStepB_axiomIdx] at h1m
                    dsimp only [shiftStep]; rw [checkMResStepB_axiomIdx]
                    simp only [Bool.and_eq_true, decide_eq_true_eq, hwfS, true_and] at h1m ⊢
                    refine ⟨h1m.2.1, ?_⟩
                    have hLeq := h1m.2.2; rw [hLeq]
                    refine Prod.ext rfl (by
                      rw [axiomMResLine_snd, List.map_map]
                      refine List.map_congr_left fun u _ ↦ ?_
                      dsimp only [Function.comp_apply]
                      split_ifs <;> simp [shiftMergeMap, shiftMergeNode])
                  | existWeak _ _ _ => rw [checkMResStepB_existWeak] at h1m; simp at h1m
                  | univWeak _ _ _ => rw [checkMResStepB_univWeak] at h1m; simp at h1m
                  | res i₁ i₂ piv =>
                    rw [checkMResStepB_res] at h1m
                    dsimp only [shiftStep]; rw [checkMResStepB_res]
                    simp only [Bool.and_eq_true, decide_eq_true_eq, hwfS, true_and] at h1m ⊢
                    obtain ⟨-, ⟨⟨⟨⟨⟨⟨h1lt, h2lt⟩, hpiv1⟩, hp1⟩, hp2⟩, hDeq1⟩, hM1⟩⟩ := h1m
                    have hj1 : i₁ < out1.length := h1lt.trans hidx1
                    have hj2 : i₂ < out1.length := h2lt.trans hidx1
                    rw [List.getD_eq_getElem (out0 ++ out1S) _ (n := i₁ + off)
                        (by simp [out1S, off]; omega),
                      List.getElem_append_right (by omega),
                      List.getD_eq_getElem (out0 ++ out1S) _ (n := i₂ + off)
                        (by simp [out1S, off]; omega),
                      List.getElem_append_right (by omega)]
                    simp only [out1S, off, Nat.add_sub_cancel, List.getElem_map]
                    rw [← List.getD_eq_getElem _ _ hj1, ← List.getD_eq_getElem _ _ hj2]
                    rw [beq_iff_eq] at hM1 ⊢
                    refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hpiv1⟩, hp1⟩, hp2⟩, hDeq1⟩, ?_⟩
                    rw [mergeMapsListsB_eq_some_iff] at hM1 ⊢
                    obtain ⟨hl12, hl31, hms⟩ := hM1
                    refine ⟨by simpa using hl12, by simpa using hl31, fun j h1' h2' h3' ↦ ?_⟩
                    obtain ⟨hu, hu3, hstM⟩ := hms j (by simpa using h1') (by simpa using h2')
                      (by simpa using h3')
                    simp only [List.getElem_map]
                    refine ⟨hu, hu3, ?_⟩
                    have hsh := shiftMergeMap_mergeStepB (off := off) hstM
                    rwa [show idx1 + off + 2 = p.2 + 2 by omega] at hsh
              -- Build the final merged maps and resolution step on `v`
              set j0 := off - 1
              set j1 := off + (out1.length - 1)
              have hj0 : j0 < off := Nat.sub_lt (List.length_pos_of_ne_nil hout0Ne) Nat.zero_lt_one
              have hj1 : out1.length - 1 < out1.length :=
                Nat.sub_lt (List.length_pos_of_ne_nil hout1Ne) Nat.zero_lt_one
              have hvE : v ∈ Ψ.existVars :=
                PCNF.mem_existVars_iff.2 ⟨v :: Z', by simp [hqp], by simp⟩
              have hvPrecAll : ∀ u ∈ Ψ.univVars, Ψ.Precedes v u := by
                intro u hu
                obtain ⟨Zu, hZu, hvu⟩ := PCNF.mem_univVars_iff.1 hu
                obtain ⟨ju, hju, heju⟩ := List.getElem_of_mem hZu
                have hjuPos : 0 < ju := by
                  rcases Nat.eq_zero_or_pos ju with rfl | hpos
                  · simp only [hqp, List.getElem_cons_zero] at heju; cases heju
                  · exact hpos
                exact ⟨0, ju, by simp [hqp], hju, hjuPos, by simp [hqp], by simp [heju, hvu]⟩
              set maps0 := (out0[j0]).1.2
              set maps1 := (out1[out1.length - 1]).1.2.map fun q ↦ (q.1, shiftMergeMap off q.2)
              have hwf0 := hout0.lineWfB hj0
              have hwf1 := hout1.lineWfB hj1
              have hkeys0 : maps0.map Prod.fst = Ψ.univVars :=
                of_decide_eq_true
                  (Eq.mp (Bool.and_eq_true _ _) (Eq.mp (Bool.and_eq_true _ _) hwf0).1).2
              have hkeys1 : maps1.map Prod.fst = Ψ.univVars := by
                have h1k : (out1[out1.length - 1]).1.2.map Prod.fst = Ψ.univVars :=
                  of_decide_eq_true
                  (Eq.mp (Bool.and_eq_true _ _) (Eq.mp (Bool.and_eq_true _ _) hwf1).1).2
                dsimp only [maps1]; rw [List.map_map]; exact h1k
              have hlen01 : maps0.length = maps1.length := by
                have := congrArg List.length (hkeys0.trans hkeys1.symm); simpa using this
              have hcan0 := isMResDeriv_canonical_leaves hout0 j0 hj0
              have hcan1 := isMResDeriv_canonical_leaves hout1 (out1.length - 1) hj1
              have hcompat01 : ∀ (j : ℕ) (h1' : j < maps0.length) (h2' : j < maps1.length),
                  ∃ M₃, MergeMap.mergeStepB Ψ (maps0[j]).1 v ((out0 ++ out1S).length + 2)
                    (maps0[j]).2 (maps1[j]).2 = some M₃ ∧
                    M₃.wfB Ψ (maps0[j]).1 ((out0 ++ out1S).length + 3) = true := by
                intro j h1' h2'
                have huMem : (maps0[j]).1 ∈ Ψ.univVars := by
                  rw [← hkeys0]; exact List.mem_map_of_mem (List.getElem_mem h1')
                have hwfM0 : (maps0[j]).2.wfB Ψ (maps0[j]).1 ((out0 ++ out1S).length + 2) =
                  true := by
                  have h0 := List.all_eq_true.1
                    (Eq.mp (Bool.and_eq_true _ _) hwf0).2 _ (List.getElem_mem h1')
                  cases hm : (maps0[j]).2 with
                  | trivial => rfl
                  | dag r ns =>
                    rw [hm] at h0; rw [MergeMap.wfB_dag_iff] at h0 ⊢
                    exact ⟨h0.1, h0.2.1, fun q hq ↦
                      ⟨by
                        have := (h0.2.2 q hq).1; simp [out1S, off] at *; omega,
                        (h0.2.2 q hq).2⟩⟩
                have hwfM1 : (maps1[j]).2.wfB Ψ (maps0[j]).1 ((out0 ++ out1S).length + 2) =
                  true := by
                  have huEq : (maps1[j]).1 = (maps0[j]).1 := by
                    have := congrArg (·[j]?) (hkeys1.trans hkeys0.symm)
                    simpa [List.getElem?_eq_getElem, h1', h2'] using this
                  have h1m := List.all_eq_true.1 (Eq.mp (Bool.and_eq_true _ _) hwf1).2
                    ((out1[out1.length - 1]).1.2[j]'(by simpa [maps1] using h2'))
                    (List.getElem_mem _)
                  have hsh := shiftMergeMap_wfB (off := off) h1m
                  have huEq' : ((out1[out1.length - 1]).1.2[j]'(by simpa [maps1] using h2')).1 =
                      (maps0[j]).1 := by simpa [maps1] using huEq
                  have hsh' : (maps1[j]).2.wfB Ψ (maps0[j]).1 (out1.length - 1 + 3 + off) =
                    true := by simpa [maps1, huEq'] using hsh
                  cases hm : (maps1[j]).2 with
                  | trivial => rfl
                  | dag r ns =>
                    rw [hm] at hsh'; rw [MergeMap.wfB_dag_iff] at hsh' ⊢
                    exact ⟨hsh'.1, hsh'.2.1, fun q hq ↦ ⟨by
                      have := (hsh'.2.2 q hq).1; simp [out1S, off] at *; omega,
                      (hsh'.2.2 q hq).2⟩⟩
                cases hm0 : (maps0[j]).2 with
                | trivial =>
                  exact ⟨(maps1[j]).2, rfl, by
                    cases hm1 : (maps1[j]).2 with
                    | trivial => rfl
                    | dag r ns =>
                      rw [hm1] at hwfM1; rw [MergeMap.wfB_dag_iff] at hwfM1 ⊢
                      exact ⟨hwfM1.1, hwfM1.2.1, fun q hq ↦ ⟨by have := (hwfM1.2.2 q hq).1; omega,
                        (hwfM1.2.2 q hq).2⟩⟩⟩
                | dag r₀ ns₀ =>
                  cases hm1 : (maps1[j]).2 with
                  | trivial =>
                    exact ⟨.dag r₀ ns₀, rfl, by
                      rw [hm0] at hwfM0; rw [MergeMap.wfB_dag_iff] at hwfM0 ⊢
                      exact ⟨hwfM0.1, hwfM0.2.1, fun q hq ↦ ⟨by have := (hwfM0.2.2 q hq).1; omega,
                        (hwfM0.2.2 q hq).2⟩⟩⟩
                  | dag r₁ ns₁ =>
                    have hcomp : MergeMap.compatNodesB ns₀ ns₁ = true := by
                      refine List.all_eq_true.2 fun q hq ↦ ?_
                      have hwf0q := List.all_eq_true.1 (Eq.mp (Bool.and_eq_true _ _) hwf0).2 _
                        (List.getElem_mem h1')
                      rw [hm0, MergeMap.wfB_dag_iff] at hwf0q
                      have hqlt : q.1 < off + 2 := by
                        have := (hwf0q.2.2 q hq).1; dsimp only [j0] at this; omega
                      -- Look up `q.1` in `ns₁`: if `q.1 ≥ 2`, `ns₁` has only IDs `≥ off + 2`, so
                      -- `none`!
                      have h1orig := List.getElem_mem (show j < (out1[out1.length -
                        1]).1.2.length by
                        simpa [maps1] using h2')
                      have hcan0q := hcan0 _ (List.getElem_mem h1'); rw [hm0] at hcan0q
                      have hcan1q := hcan1 _ h1orig
                      cases hlu : MergeMap.nodeLookup ns₁ q.1 with
                      | none => rfl
                      | some nd =>
                        have hwf1d := (MergeMap.wfB_dag_iff.1 (hm1 ▸ hwfM1)).1
                        have hmem1 := (MergeMap.nodeLookup_eq_some_iff_of_sorted hwf1d).1 hlu
                        simp only [maps1, List.getElem_map] at hm1
                        cases horig : ((out1[out1.length -
                          1]).1.2[j]'(by simpa [maps1] using h2')).2 with
                        | trivial => simp [horig, shiftMergeMap] at hm1
                        | dag r₁' ns₁' =>
                          rw [horig, shiftMergeMap] at hm1
                          cases hm1
                          obtain ⟨q', hq', hq'eq⟩ := List.mem_map.1 hmem1
                          have hq1 : (if q'.1 < 2 then q'.1 else q'.1 + off) = q.1 :=
                            congrArg Prod.fst hq'eq
                          have hq2 : shiftMergeNode off q'.2 = nd := congrArg Prod.snd hq'eq
                          have hq'lt : q'.1 < 2 := by
                            by_contra hge
                            simp only [hge, ↓reduceIte] at hq1
                            omega
                          simp only [hq'lt, ↓reduceIte] at hq1
                          rw [horig] at hcan1q
                          rcases (by omega : q'.1 = 0 ∨ q'.1 = 1) with h0' | h1'
                          · have hc0 := (hcan0q q hq).1 (hq1.symm.trans h0')
                            have hc1 := (hcan1q q' hq').1 h0'
                            rw [hc0, ← hq2, hc1]; simp [shiftMergeNode]
                          · have hc0 := (hcan0q q hq).2 (hq1.symm.trans h1')
                            have hc1 := (hcan1q q' hq').2 h1'
                            rw [hc0, ← hq2, hc1]; simp [shiftMergeNode]
                    have hstepDef : MergeMap.mergeStepB Ψ (maps0[j]).1 v
                        ((out0 ++ out1S).length + 2) (MergeMap.dag r₀ ns₀) (MergeMap.dag r₁ ns₁) =
                        some (if (MergeMap.dag r₀ ns₀).isIsoB (MergeMap.dag r₁ ns₁) then
                            (if r₀ ≤ r₁ then MergeMap.dag r₀ ns₀ else MergeMap.dag r₁ ns₁)
                          else MergeMap.dag ((out0 ++ out1S).length + 2)
                            (MergeMap.mergeSortedNodes ns₀ ns₁ ++
                              [((out0 ++ out1S).length + 2, MergeNode.branch v r₀ r₁)])) := by
                      rw [MergeMap.mergeStepB_dag_dag]
                      by_cases hiso : (MergeMap.dag r₀ ns₀).isIsoB (MergeMap.dag r₁ ns₁) = true
                      · simp only [hiso, ↓reduceIte]
                      · have hcond : (Ψ.precedesB v (maps0[j]).1 &&
                            MergeMap.compatNodesB ns₀ ns₁) = true :=
                          Eq.mpr (Bool.and_eq_true _ _)
                            ⟨(PCNF.precedesB_eq_true_iff _ _ _).2 (hvPrecAll _ huMem), hcomp⟩
                        simp only [hiso, Bool.false_eq_true, ↓reduceIte, hcond]
                    refine ⟨_, hstepDef, ?_⟩
                    exact (MergeMap.eval_mergeStepB hvE (hm0 ▸ hwfM0) (hm1 ▸ hwfM1) hstepDef
                      (fun _ ↦ false)).2.2.2
              choose M3f hM3f hM3wf using hcompat01
              let maps3 : List (ℕ × MergeMap) :=
                (List.finRange maps0.length).map fun j ↦
                  ((maps0[j.val]).1, M3f j.val j.isLt (hlen01 ▸ j.isLt))
              have hM3ok : mergeMapsListsB Ψ v (out0 ++ out1S).length maps0 maps1 = some maps3 := by
                rw [mergeMapsListsB_eq_some_iff]
                refine ⟨hlen01, by simp [maps3], fun j hj1 hj2 hj3 ↦ ?_⟩
                have huEq : (maps1[j]).1 = (maps0[j]).1 := by
                  have := congrArg (·[j]?) (hkeys1.trans hkeys0.symm)
                  simpa [List.getElem?_eq_getElem, hj1, hj2] using this
                simp only [maps3, List.getElem_map, List.getElem_finRange]
                exact ⟨huEq.symm, rfl, hM3f j hj1 hj2⟩
              have hwf3 : mresLineWfB Ψ (out0 ++ out1S).length ([], maps3) = true := by
                rw [mresLineWfB_eq_true_iff]
                refine ⟨by simp, mresClauseNonTautB_nil, ?_, fun p hp ↦ ?_⟩
                · rw [← hkeys0]
                  refine List.ext_getElem (by simp [maps3]) fun j hj1 hj2 ↦ ?_
                  simp [maps3]
                · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
                  exact hM3wf j.val j.isLt (hlen01 ▸ j.isLt)
              set lsF : List (MResLine × MResStep) :=
                (out0 ++ out1S) ++ [(([], maps3), MResStep.res j0 j1 v)]
              have hstepFinal : checkMResStepB .base Ψ lsF (out0 ++ out1S).length
                  (([], maps3), MResStep.res j0 j1 v) = true := by
                rw [checkMResStepB_res]
                simp only [Bool.and_eq_true, decide_eq_true_eq, hwf3, true_and]
                rw [List.getD_eq_getElem lsF _ (n := j0) (by simp [lsF, out1S, off]; omega),
                  List.getElem_append_left (by simp [out1S, off]; omega),
                  List.getElem_append_left hj0,
                  List.getD_eq_getElem lsF _ (n := j1) (by simp [lsF, out1S, off]; omega),
                  List.getElem_append_left (by simp [out1S, off]; omega),
                  List.getElem_append_right (by omega),
                  ← List.getD_eq_getElem _ _ hj0, h0]
                simp only [j1, out1S, off, Nat.add_sub_cancel_left, List.getElem_map]
                rw [← List.getD_eq_getElem _ _ hj1, h1]
                refine ⟨⟨⟨⟨⟨⟨by
                    simp [off, j0]; omega,
                  by simp; omega⟩,
                  hvE⟩, by simp⟩, by simp⟩, by simp⟩, beq_iff_eq.2 ?_⟩
                rw [List.getD_eq_getElem _ _ hj0, List.getD_eq_getElem _ _ hj1]
                simpa [maps0, maps1, out1S, off] using hM3ok
              -- Regularity of `lsF`
              have hregFinal : (regularTraceB lsF).2 = true := by
                have hregComb : (regularTraceB (out0 ++ out1S)).2 = true ∧
                    ∀ r ∈ (regularTraceB (out0 ++ out1S)).1, v ∉ r := by
                  have hfold : ∀ (l : List (MResLine × MResStep)),
                      (∀ e ∈ l, ∀ i₁ i₂ piv, e.2 = .res i₁ i₂ piv → piv ≠ v) →
                      (regularTraceB l).2 = true →
                      (regularTraceB (out0 ++ l.map fun e ↦
                        ((e.1.1, e.1.2.map fun p ↦ (p.1, shiftMergeMap off p.2)),
                          shiftStep off e.2))).1 =
                        (regularTraceB out0).1 ++ (regularTraceB l).1 ∧
                      (regularTraceB (out0 ++ l.map fun e ↦
                        ((e.1.1, e.1.2.map fun p ↦ (p.1, shiftMergeMap off p.2)),
                          shiftStep off e.2))).2 = true := by
                    intro l
                    induction l using List.reverseRecOn with
                    | nil =>
                      intro _ _
                      exact ⟨by simp, by simpa using hreg0⟩
                    | append_singleton t e ih =>
                      intro hnov hregL
                      have hregT : (regularTraceB t).2 = true := by
                        rw [regularTraceB_append_singleton] at hregL
                        rcases e with ⟨L, s⟩; cases s <;> simp_all
                      obtain ⟨h1', h2'⟩ := ih (fun e' he' ↦ hnov e' (List.mem_append_left _ he'))
                        hregT
                      have hlen0 : (regularTraceB out0).1.length = off :=
                        (mem_regularTraceB_imp_pivot out0).1
                      have hgetD : ∀ k, ((regularTraceB out0).1 ++ (regularTraceB t).1).getD
                          (k + off) [] = (regularTraceB t).1.getD k [] := fun k ↦ by
                        by_cases hk : k < (regularTraceB t).1.length
                        · rw [List.getD_eq_getElem _ _ (by simp [hlen0]; omega),
                            List.getElem_append_right (by omega), List.getD_eq_getElem _ _ hk]
                          simp only [hlen0, Nat.add_sub_cancel]
                        · rw [List.getD_eq_default _ _ (by simp [hlen0]; omega),
                            List.getD_eq_default _ _ (by omega)]
                      rw [List.map_append, List.map_singleton, ← List.append_assoc,
                        regularTraceB_append_singleton, regularTraceB_append_singleton]
                      rw [regularTraceB_append_singleton] at hregL
                      rcases e with ⟨L, s⟩
                      cases s with
                      | axiomIdx _ => simp [shiftStep, h1', h2', List.append_assoc]
                      | existWeak i _ _ | univWeak i _ _ =>
                        simp only [shiftStep, h1', h2', hgetD, List.append_assoc, and_self]
                      | res i₁ i₂ piv =>
                        simp only [shiftStep, h1', h2', hgetD, Bool.true_and, List.append_assoc]
                        exact ⟨trivial, (Eq.mp (Bool.and_eq_true _ _) hregL).2⟩
                  obtain ⟨h1', h2'⟩ := hfold out1 hnoX1 hreg1
                  refine ⟨h2', fun r hr hv ↦ ?_⟩
                  rw [h1', List.mem_append] at hr
                  rcases hr with hr0 | hr1
                  · obtain ⟨e, he, i₁, i₂, hes⟩ := (mem_regularTraceB_imp_pivot out0).2 r hr0 v hv
                    exact hnoX0 e he i₁ i₂ v hes rfl
                  · obtain ⟨e, he, i₁, i₂, hes⟩ := (mem_regularTraceB_imp_pivot out1).2 r hr1 v hv
                    exact hnoX1 e he i₁ i₂ v hes rfl
                have hlenC := (mem_regularTraceB_imp_pivot (out0 ++ out1S)).1
                have hj0' : j0 < (regularTraceB (out0 ++ out1S)).1.length := by
                  rw [hlenC]; simp [out1S, off, j0]; omega
                have hj1' : j1 < (regularTraceB (out0 ++ out1S)).1.length := by
                  rw [hlenC]; simp [out1S, off, j1]; omega
                dsimp only [lsF]
                rw [regularTraceB_append_singleton]
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                  hregComb.1, true_and]
                rw [List.getD_eq_getElem _ _ hj0', List.getD_eq_getElem _ _ hj1']
                exact ⟨hregComb.2 _ (List.getElem_mem hj0'), hregComb.2 _ (List.getElem_mem hj1')⟩
              exact ⟨lsF, Eq.mpr (Bool.and_eq_true _ _) ⟨checkMResDerivB_eq_true_iff.2
                ⟨hwfΨ, by simp [lsF], hcomb.append_step hstepFinal, by simp [lsF]⟩, hregFinal⟩⟩

/-- Refutational completeness of `checkMResDerivB mode` on `FalsePCNF`. -/
theorem complete_checkMResDerivB (mode : MResMode) (Φ : PCNF) (hΦ : Φ ∈ FalsePCNF) :
    ∃ ls : List (MResLine × MResStep), checkMResDerivB mode Φ ls = true := by
  obtain ⟨ls, hls⟩ := complete_regMRes Φ hΦ
  exact ⟨ls, checkMResDerivB_mono (by simp) (by simp) (Eq.mp (Bool.and_eq_true _ _) hls).1⟩

/-- Refutational completeness of `checkMResRegularB mode` on `FalsePCNF`. -/
theorem complete_checkMResRegularB (mode : MResMode) (Φ : PCNF) (hΦ : Φ ∈ FalsePCNF) :
    ∃ ls : List (MResLine × MResStep), checkMResRegularB mode Φ ls = true := by
  obtain ⟨ls, hls⟩ := complete_regMRes Φ hΦ
  obtain ⟨hd, hreg⟩ := Eq.mp (Bool.and_eq_true _ _) hls
  exact ⟨ls, Eq.mpr (Bool.and_eq_true _ _) ⟨checkMResDerivB_mono (by simp) (by simp) hd, hreg⟩⟩

end PrenexQBF
end PaperLib
