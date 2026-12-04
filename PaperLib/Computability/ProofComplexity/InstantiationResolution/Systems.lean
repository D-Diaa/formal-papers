module

public import PaperLib.Computability.ProofComplexity.InstantiationResolution.Refinement
import Mathlib.Data.List.GetD
import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Systems

/-!
# Soundness, Completeness, and Naturalness of `IRM`

This module proves refutational soundness, refutational completeness (via a step-by-step simulation
of `Q-Res`), and existential restriction closure (naturalness) of the `IRM` QBF proof calculus
(Beyersdorff, Chew, and Janota, *ACM TOCT* 2019), packaging it as a Cook–Reckhow `QBFProofSystem`
`PaperLib.PrenexQBF.irm`, all under standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.evalIRMLit`, `PaperLib.PrenexQBF.evalIRMClause`: Skolem-strategy
  semantics of annotated `IRM` literals and clauses.
* `PaperLib.PrenexQBF.AnnRefinesStrict`: strict annotation refinement ordering preserving
  `*`-free entries and allowing arbitrary refinement beneath `*`.
* `PaperLib.PrenexQBF.irm`: the Cook–Reckhow QBF refutation system `IRM`.

## Main results

* `PaperLib.PrenexQBF.sound_checkIRMDerivB`: refutational soundness of `IRM`.
* `PaperLib.PrenexQBF.complete_irm`: refutational completeness of `IRM` on `FalsePCNF`.
* `PaperLib.PrenexQBF.exists_restrict_irmDeriv_poly`: polynomial bit-length bound for
  existential restriction of `IRM` refutations.
* `PaperLib.PrenexQBF.isNatural_irm`: `IRM` is natural (closed under existential
  restrictions).

## References

* O. Beyersdorff, L. Chew, and M. Janota, "New resolution-based QBF calculi and their proof
  complexity", *ACM Transactions on Computation Theory* 11(4):26:1–26:42, 2019,
  doi:10.1145/3352155.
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

/-! ### Semantic soundness of `IRM` -/

/-- Skolem-strategy evaluation of an `IRM` literal `p = (l, ξ)` under strategy `S` and universal
assignment `β`: there exists an assignment `β'` agreeing with all constant entries of `ξ`, agreeing
with `β` outside `dom(ξ)`, and satisfying `S l.1 β' = l.2`. -/
def evalIRMLit (S : ℕ → (ℕ → Bool) → Bool) (β : ℕ → Bool) (p : IRMLit) : Prop :=
  ∃ β' : ℕ → Bool,
    (∀ q ∈ p.2, ∀ c : Bool, q.2 = .const c → β' q.1 = c) ∧
    (∀ u : ℕ, (∀ v : AnnVal, (u, v) ∉ p.2) → β' u = β u) ∧
    S p.1.1 β' = p.1.2

/-- Skolem-strategy evaluation of an `IRM` clause `C`. -/
def evalIRMClause (S : ℕ → (ℕ → Bool) → Bool) (β : ℕ → Bool) (C : IRMClause) : Prop :=
  ∃ p ∈ C, evalIRMLit S β p

/-- The empty `IRM` clause is never satisfied by any Skolem strategy. -/
@[simp]
theorem not_evalIRMClause_nil (S : ℕ → (ℕ → Bool) → Bool) (β : ℕ → Bool) :
    ¬ evalIRMClause S β [] := by
  rintro ⟨p, hp, _⟩; exact List.not_mem_nil hp

/-- Skolem-strategy evaluation of a cons `IRM` clause. -/
@[simp]
theorem evalIRMClause_cons (S : ℕ → (ℕ → Bool) → Bool) (β : ℕ → Bool)
    (p : IRMLit) (C : IRMClause) :
    evalIRMClause S β (p :: C) ↔ evalIRMLit S β p ∨ evalIRMClause S β C := by
  simp [evalIRMClause]

private theorem evalIRMLit_axiom {Φ : PCNF} {S : ℕ → (ℕ → Bool) → Bool}
    (hS : Φ.IsSkolemStrategy S) (hwf : Φ.WellFormed) {A : Clause ℕ}
    (hA : A ∈ Φ.matrix) (hnt : irmClauseNonTautB A = true) (β : ℕ → Bool) :
    evalIRMClause S β (axiomIRMClause Φ A) := by
  let β' : ℕ → Bool := fun u ↦
    match (A.filter fun l ↦ decide (l.1 ∈ Φ.univVars)).find? fun l ↦ l.1 == u with
    | some l => !l.2
    | none => β u
  have hAt : A.eval (fun v ↦ if v ∈ Φ.existVars then S v β' else β' v) = true := by
    have := (CNF.eval_eq_true_iff _ _).1 (hS.2 β') A hA
    exact this
  rw [Clause.eval_eq_true_iff] at hAt
  obtain ⟨l, hlA, hlsat⟩ := hAt
  have hntProp : ∀ l' ∈ A, (l'.1, !l'.2) ∉ A := irmClauseNonTautB_eq_true_iff.1 hnt
  have hlNotU : l.1 ∉ Φ.univVars := by
    intro hlU
    have hlNotE : l.1 ∉ Φ.existVars := fun hE ↦ hwf.disjoint_exist_univ hE hlU
    simp only [hlNotE, ↓reduceIte] at hlsat
    have hmemF : l ∈ A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars) :=
      List.mem_filter.2 ⟨hlA, decide_eq_true hlU⟩
    cases hf : (A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).find? (fun l' ↦ l'.1 == l.1) with
    | none =>
      have := (List.find?_eq_none.1 hf) l hmemF
      simp at this
    | some l' =>
      have hl'Mem := List.mem_filter.1 (List.mem_of_find?_eq_some hf)
      have hl'1 : l'.1 = l.1 := beq_iff_eq.1 (by simpa using List.find?_some hf)
      have hl'2 : l'.2 = l.2 := by
        cases h1 : l'.2 <;> cases h2 : l.2
        · rfl
        · have hEqL' : l' = (l'.1, false) := Prod.ext rfl h1
          exact absurd (show (l.1, !l.2) ∈ A by
            rw [h2, ← hl'1, Bool.not_true, ← hEqL']; exact hl'Mem.1)
            (hntProp l hlA)
        · have hEqL' : l' = (l'.1, true) := Prod.ext rfl h1
          exact absurd (show (l.1, !l.2) ∈ A by
            rw [h2, ← hl'1, Bool.not_false, ← hEqL']; exact hl'Mem.1)
            (hntProp l hlA)
        · rfl
      dsimp only [β'] at hlsat
      rw [hf] at hlsat
      dsimp only at hlsat
      rw [hl'2] at hlsat
      cases h2 : l.2 <;> simp [h2] at hlsat
  have hlE : l.1 ∈ Φ.existVars := by
    have hlv : l.1 ∈ Φ.vars := hwf.2.2.2 l.1 (CNF.mem_vars.2 ⟨A, hA, l.2, hlA⟩)
    rcases (PCNF.mem_vars_iff_exist_or_univ).1 hlv with hE | hU
    · exact hE
    · exact absurd hU hlNotU
  simp only [hlE, ↓reduceIte] at hlsat
  let uMap : Ann :=
    ((A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map fun l' ↦
      (l'.1, AnnVal.const (!l'.2))).eraseDupsBy (fun a b ↦ a.1 == b.1)
  let ξ : Ann := uMap.filter fun q ↦ Φ.precedesB q.1 l.1
  have hmemC : (l, ξ) ∈ axiomIRMClause Φ A :=
    mem_axiomIRMClause_iff.2 ⟨hlA, hlE, rfl⟩
  refine ⟨(l, ξ), hmemC, ?_⟩
  let β'' : ℕ → Bool := fun u ↦ if ξ.any (fun q ↦ q.1 == u) then β' u else β u
  have hξ_mem : ∀ q ∈ ξ, q.1 ∈ Φ.univVars ∧ (q.1, match q.2 with | .const c => !c | .star => false)
      ∈ A ∧ q.2 ≠ .star := by
    intro q hq
    have hqU := (List.mem_filter.1 hq).1
    have hsub := eraseDupsBy_sublist_aux (r := fun a b ↦ a.1 == b.1)
      (l := (A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map fun l' ↦
        (l'.1, AnnVal.const (!l'.2)))
    obtain ⟨l', hl', hle⟩ := List.mem_map.1 (hsub.subset hqU)
    rw [List.mem_filter] at hl'
    rw [← hle]
    exact ⟨of_decide_eq_true hl'.2, by simpa using hl'.1, by simp⟩
  refine ⟨β'', fun q hq c hqc ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · have hany : ξ.any (fun r ↦ r.1 == q.1) = true := List.any_eq_true.2 ⟨q, hq, by simp⟩
    simp only [β'', hany, ↓reduceIte]
    obtain ⟨hqU, hqA, -⟩ := hξ_mem q hq
    rw [hqc] at hqA
    have hmemF : (q.1, !c) ∈ A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars) :=
      List.mem_filter.2 ⟨hqA, decide_eq_true hqU⟩
    dsimp only [β']
    cases hf : (A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).find? (fun l' ↦ l'.1 == q.1) with
    | none =>
      have := (List.find?_eq_none.1 hf) (q.1, !c) hmemF
      simp at this
    | some l' =>
      have hl'Mem := List.mem_filter.1 (List.mem_of_find?_eq_some hf)
      have hl'1 : l'.1 = q.1 := beq_iff_eq.1 (by simpa using List.find?_some hf)
      have hl'2 : l'.2 = !c := by
        by_contra hne
        have hne' : l'.2 = c := by cases h1 : l'.2 <;> cases c <;> simp_all
        exact hntProp (q.1, !c) hqA (by rw [Bool.not_not, ← hl'1, ← hne']; exact hl'Mem.1)
      dsimp only; rw [hl'2, Bool.not_not]
  · have hany : ξ.any (fun r ↦ r.1 == u) = false :=
      List.any_eq_false.2 fun r hr ↦ by
        simp only [beq_iff_eq]
        rintro rfl
        exact hu r.2 hr
    simp [β'', hany]
  · rw [← hlsat]
    refine hS.1 l.1 hlE β'' β' fun u huU hpr ↦ ?_
    by_cases hmemA : ∃ b : Bool, (u, b) ∈ A
    · obtain ⟨b, hb⟩ := hmemA
      have huMap : ∃ v, (u, v) ∈ uMap := by
        have h1 : (u, AnnVal.const (!b)) ∈
            (A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map
              fun l' ↦ (l'.1, AnnVal.const (!l'.2)) :=
          List.mem_map.2 ⟨(u, b), List.mem_filter.2 ⟨hb, decide_eq_true huU⟩, rfl⟩
        obtain ⟨q, hq, hqu⟩ := List.mem_map.1 ((mem_map_eraseDupsBy_key Prod.fst _ u).2
          (List.mem_map.2 ⟨_, h1, rfl⟩))
        exact ⟨q.2, hqu ▸ hq⟩
      obtain ⟨v, hv⟩ := huMap
      have hqξ : (u, v) ∈ ξ := List.mem_filter.2 ⟨hv, (PCNF.precedesB_eq_true_iff Φ u l.1).2 hpr⟩
      have hany : ξ.any (fun r ↦ r.1 == u) = true := List.any_eq_true.2 ⟨(u, v), hqξ, by simp⟩
      simp [β'', hany]
    · push Not at hmemA
      have hnone : (A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).find?
          (fun l' ↦ l'.1 == u) = none :=
        List.find?_eq_none.2 fun l' hl' ↦ by
          simp only [beq_iff_eq]
          rintro rfl
          exact hmemA l'.2 (List.mem_filter.1 hl').1
      have hany : ξ.any (fun r ↦ r.1 == u) = false :=
        List.any_eq_false.2 fun r hr ↦ by
          simp only [beq_iff_eq]
          rintro rfl
          obtain ⟨_, hrA, _⟩ := hξ_mem r hr
          exact hmemA _ hrA
      simp only [β'', hany, Bool.false_eq_true, ↓reduceIte]; dsimp only [β']; rw [hnone]

/-- Refutational soundness of `IRM`: if `checkIRMDerivB Φ ls = true`, then `Φ ∈ FalsePCNF`. -/
theorem sound_checkIRMDerivB (Φ : PCNF) (ls : List (IRMClause × IRMStep))
    (h : checkIRMDerivB Φ ls = true) : Φ ∈ FalsePCNF := by
  rw [checkIRMDerivB_eq_true_iff] at h
  obtain ⟨hwf, hne, hderiv, hlast⟩ := h
  refine ⟨hwf, (PCNF.isFalse_iff_not_isTrue Φ).2 ?_⟩
  intro htrue
  obtain ⟨S, hS⟩ := (PCNF.isTrue_iff_exists_skolemStrategy hwf).1 htrue
  have hsat : ∀ (k : ℕ) (hk : k < ls.length) (β : ℕ → Bool), evalIRMClause S β (ls[k]).1 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk β
      have hmem : (ls[k], k) ∈ ls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk]
      have hs := hderiv _ hmem
      have hwfK := hderiv.clauseWfB hk
      rcases hlk : ls[k] with ⟨C, step⟩
      rw [hlk] at hs
      cases step with
      | axiomIdx aIdx =>
        rw [checkIRMStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨haLt, hAnt⟩, rfl⟩ := hs
        rw [List.getD_eq_getElem _ _ haLt] at hAnt ⊢
        exact evalIRMLit_axiom hS hwf (List.getElem_mem haLt) hAnt β
      | inst i τ =>
        rw [checkIRMStepB_inst] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨hik, hτwf⟩, rfl⟩ := hs
        have hi : i < ls.length := hik.trans hk
        rw [List.getD_eq_getElem _ _ hi]
        set C₁ := (ls[i]).1
        let τAnn : Ann := τ.map fun q ↦ (q.1, AnnVal.const q.2)
        have hndτ : (τ.map Prod.fst).Nodup := (irmTauWfB_eq_true_iff.1 hτwf).2
        let β₁ : ℕ → Bool := fun u ↦
          match τ.find? fun q ↦ q.1 == u with
          | some q => q.2
          | none => β u
        obtain ⟨p, hpC1, β', hβ'c, hβ'u, hβ'S⟩ := ih i hik hi β₁
        have hwfC1 := hderiv.clauseWfB hi
        have hpE : p.1.1 ∈ Φ.existVars := (irmClauseWfB_eq_true_iff.1 hwfC1 p hpC1).1
        let ξ' := annInstAux Φ p.1.1 p.2 τAnn
        refine ⟨(p.1, ξ'), (mem_eraseDupsBy_beq).2 (List.mem_map.2 ⟨p, hpC1, rfl⟩), ?_⟩
        let β'' : ℕ → Bool := fun u ↦ if ξ'.any (fun q ↦ q.1 == u) then β' u else β u
        refine ⟨β'', fun q hq c hqc ↦ ?_, fun u hu ↦ ?_, ?_⟩
        · have hany : ξ'.any (fun r ↦ r.1 == q.1) = true := List.any_eq_true.2 ⟨q, hq, by simp⟩
          simp only [β'', hany, ↓reduceIte]
          rcases mem_annInstAux_iff.1 hq with h1 | ⟨h1, _, _, hnot⟩
          · exact hβ'c q h1 c hqc
          · rw [hβ'u q.1 hnot]
            obtain ⟨r, hr, hreq⟩ := List.mem_map.1 h1
            have hr1 : r.1 = q.1 := congrArg Prod.fst hreq
            have hr2 : r.2 = c := by
              have := (congrArg Prod.snd hreq).trans hqc
              exact AnnVal.const.inj this
            dsimp only [β₁]
            cases hf : τ.find? (fun s ↦ s.1 == q.1) with
            | none =>
              have := (List.find?_eq_none.1 hf) r hr
              simp [hr1] at this
            | some s =>
              have hsMem := List.mem_of_find?_eq_some hf
              have hs1 : s.1 = q.1 := beq_iff_eq.1 (by simpa using List.find?_some hf)
              obtain ⟨i₁, hi₁, hei₁⟩ := List.getElem_of_mem hr
              obtain ⟨i₂, hi₂, hei₂⟩ := List.getElem_of_mem hsMem
              have hi12 : i₁ = i₂ := by
                have hinj := List.nodup_iff_injective_getElem.1 hndτ
                exact congrArg Fin.val (hinj (a₁ := ⟨i₁, by simpa using hi₁⟩)
                  (a₂ := ⟨i₂, by simpa using hi₂⟩) (by simp [hei₁, hei₂, hr1, hs1]))
              subst hi12
              rw [hei₁] at hei₂
              dsimp only; rw [← hei₂, hr2]
        · have hany : ξ'.any (fun r ↦ r.1 == u) = false :=
            List.any_eq_false.2 fun r hr ↦ by
              simp only [beq_iff_eq]
              rintro rfl; exact hu r.2 hr
          simp [β'', hany]
        · rw [← hβ'S]
          refine hS.1 p.1.1 hpE β'' β' fun u huU hpr ↦ ?_
          by_cases h1 : ∃ v, (u, v) ∈ p.2
          · obtain ⟨v, hv⟩ := h1
            have hmem' : (u, v) ∈ ξ' := mem_annInstAux_iff.2 (Or.inl hv)
            have hany : ξ'.any (fun r ↦ r.1 == u) = true :=
              List.any_eq_true.2 ⟨(u, v), hmem', by simp⟩
            simp [β'', hany]
          · push Not at h1
            by_cases h2 : ∃ b, (u, b) ∈ τ
            · obtain ⟨b, hb⟩ := h2
              have hmem' : (u, AnnVal.const b) ∈ ξ' :=
                mem_annInstAux_iff.2 (Or.inr ⟨List.mem_map.2 ⟨(u, b), hb, rfl⟩, huU, hpr, h1⟩)
              have hany : ξ'.any (fun r ↦ r.1 == u) = true :=
                List.any_eq_true.2 ⟨(u, AnnVal.const b), hmem', by simp⟩
              simp [β'', hany]
            · push Not at h2
              have hnone : τ.find? (fun s ↦ s.1 == u) = none :=
                List.find?_eq_none.2 fun s hs ↦ by
                  simp only [beq_iff_eq]; rintro rfl; exact h2 s.2 hs
              have hany : ξ'.any (fun r ↦ r.1 == u) = false :=
                List.any_eq_false.2 fun r hr ↦ by
                  simp only [beq_iff_eq]; rintro rfl
                  rcases mem_annInstAux_iff.1 hr with hA | ⟨hB, _, _, _⟩
                  · exact h1 r.2 hA
                  · obtain ⟨s, hs, hse⟩ := List.mem_map.1 hB
                    exact h2 s.2 ((congrArg Prod.fst hse) ▸ hs)
              simp [β'', hany, hβ'u u h1, β₁, hnone]
      | merge i j₁ j₂ =>
        rw [checkIRMStepB_merge] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨hik, hj1⟩, hj2⟩, hne12⟩, hl12⟩, rfl⟩⟩ := hs
        have hi : i < ls.length := hik.trans hk
        rw [List.getD_eq_getElem _ _ hi] at hj1 hj2 hl12 ⊢
        set C₁ := (ls[i]).1
        have hwfC1 := hderiv.clauseWfB hi
        obtain ⟨p, hpC1, β', hβ'c, hβ'u, hβ'S⟩ := ih i hik hi β
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpC1
        by_cases hjj : j ≠ j₁ ∧ j ≠ j₂
        · refine ⟨C₁[j], (mem_eraseDupsBy_beq).2 (List.mem_append_left _
            (mem_removeAtTwoIdx_iff.2 ⟨j, hj, hjj.1, hjj.2, rfl⟩)), β', hβ'c, hβ'u, hβ'S⟩
        · have hnd1 : ((C₁[j₁]).2.map Prod.fst).Nodup :=
            (annWfB_eq_true_iff.1 (irmClauseWfB_eq_true_iff.1 hwfC1 _ (List.getElem_mem hj1)).2).2
          have hnd2 : ((C₁[j₂]).2.map Prod.fst).Nodup :=
            (annWfB_eq_true_iff.1 (irmClauseWfB_eq_true_iff.1 hwfC1 _ (List.getElem_mem hj2)).2).2
          set p₁ := C₁[j₁]
          set p₂ := C₁[j₂]
          rw [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2] at hl12 ⊢
          have hlitEq : (C₁[j]).1 = p₁.1 := by
            by_cases h1 : j = j₁
            · subst h1; rfl
            · have h2 : j = j₂ := by omega
              subst h2; exact hl12.symm
          refine ⟨(p₁.1, annMergeAux p₁.2 p₂.2), (mem_eraseDupsBy_beq).2 (List.mem_append_right _
            (by simp [p₁, p₂])), β', fun q hq c hqc ↦ ?_, fun u hu ↦ ?_,
            by rw [← hlitEq]; exact hβ'S⟩
          · have hq' : (q.1, AnnVal.const c) ∈ annMergeAux p₁.2 p₂.2 := by
              rcases q with ⟨qu, qv⟩; dsimp only at hqc hq; subst hqc; exact hq
            rcases (mem_annMergeAux_iff hnd1 hnd2).1 hq' with
              ⟨v₁, hv₁, ⟨v₂, hv₂, hmv⟩ | ⟨_, hmv⟩⟩ | ⟨_, _, hmv⟩
            · have h12 : v₁ = .const c ∧ v₂ = .const c := by
                cases v₁ <;> cases v₂
                · rename_i b₁ b₂
                  by_cases hbb : b₁ = b₂
                  · subst hbb; simp at hmv
                    exact ⟨congrArg AnnVal.const hmv.symm, congrArg AnnVal.const hmv.symm⟩
                  · simp [hbb] at hmv
                · simp at hmv
                · simp at hmv
                · simp at hmv
              by_cases h1 : j = j₁
              · subst h1; exact hβ'c (q.1, v₁) hv₁ c h12.1
              · have h2 : j = j₂ := by omega
                subst h2; exact hβ'c (q.1, v₂) hv₂ c h12.2
            · cases hmv
            · cases hmv
          · refine hβ'u u fun v hv ↦ ?_
            by_cases h1 : j = j₁
            · subst h1
              by_cases h2 : ∃ v₂, (u, v₂) ∈ p₂.2
              · obtain ⟨v₂, hv₂⟩ := h2
                exact hu (v.merge v₂)
                  ((mem_annMergeAux_iff hnd1 hnd2).2 (Or.inl ⟨v, hv, Or.inl ⟨v₂, hv₂, rfl⟩⟩))
              · push Not at h2
                exact hu .star
                  ((mem_annMergeAux_iff hnd1 hnd2).2 (Or.inl ⟨v, hv, Or.inr ⟨h2, rfl⟩⟩))
            · have h2 : j = j₂ := by omega
              subst h2
              by_cases h1' : ∃ v₁, (u, v₁) ∈ p₁.2
              · obtain ⟨v₁, hv₁⟩ := h1'
                exact hu (v₁.merge v)
                  ((mem_annMergeAux_iff hnd1 hnd2).2 (Or.inl ⟨v₁, hv₁, Or.inl ⟨v, hv, rfl⟩⟩))
              · push Not at h1'
                exact hu .star
                  ((mem_annMergeAux_iff hnd1 hnd2).2 (Or.inr ⟨h1', ⟨v, hv⟩, rfl⟩))
      | res i₁ i₂ j₁ j₂ =>
        rw [checkIRMStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨⟨hi1k, hi2k⟩, hj1⟩, hj2⟩, hvar⟩, ht1⟩, hf2⟩, hite⟩ := hs
        have hi1 : i₁ < ls.length := hi1k.trans hk
        have hi2 : i₂ < ls.length := hi2k.trans hk
        rw [List.getD_eq_getElem _ _ hi1] at hj1 hvar ht1 hite
        rw [List.getD_eq_getElem _ _ hi2] at hj2 hvar hf2 hite
        set C₁ := (ls[i₁]).1
        set C₂ := (ls[i₂]).1
        set p₁ := C₁[j₁]
        set p₂ := C₂[j₂]
        rw [List.getD_eq_getElem _ _ hj1] at hvar ht1 hite
        rw [List.getD_eq_getElem _ _ hj2] at hvar hf2 hite
        have hwfC1 := hderiv.clauseWfB hi1
        have hwfC2 := hderiv.clauseWfB hi2
        have hnd1 : (p₁.2.map Prod.fst).Nodup :=
          (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
            (List.all_eq_true.1 hwfC1 _ (List.getElem_mem hj1))).2).2
        have hnd2 : (p₂.2.map Prod.fst).Nodup :=
          (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
            (List.all_eq_true.1 hwfC2 _ (List.getElem_mem hj2))).2).2
        have hxE : p₁.1.1 ∈ Φ.existVars :=
          of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _)
            (List.all_eq_true.1 hwfC1 _ (List.getElem_mem hj1))).1
        rcases Eq.mp (Bool.or_eq_true _ _) hite with hbr1 | hbr2
        · -- Branch 1: `p₂.2` is `*`-free and `p₂.2 ⊆ p₁.2`
          obtain ⟨hc1, hite⟩ := Eq.mp (Bool.and_eq_true _ _) hbr1
          rw [decide_eq_true_eq] at hite
          subst hite
          obtain ⟨hsf2, hsub21⟩ := Eq.mp (Bool.and_eq_true _ _) hc1
          obtain ⟨q₁, hq1C1, β₁, hβ1c, hβ1u, hβ1S⟩ := ih i₁ hi1k hi1 β
          obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hq1C1
          by_cases hk1ne : k₁ ≠ j₁
          · exact ⟨C₁[k₁], (mem_eraseDupsBy_beq).2 (List.mem_append_left _
              (mem_removeAtIdx_iff.2 ⟨k₁, hk₁, hk1ne, rfl⟩)), β₁, hβ1c, hβ1u, hβ1S⟩
          · push Not at hk1ne; subst hk1ne
            obtain ⟨q₂, hq2C2, β₂, hβ2c, hβ2u, hβ2S⟩ := ih i₂ hi2k hi2 β₁
            obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hq2C2
            by_cases hk2ne : k₂ ≠ j₂
            · have hq2E : (C₂[k₂]).1.1 ∈ Φ.existVars :=
                of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _)
                  (List.all_eq_true.1 hwfC2 _ (List.getElem_mem hk₂))).1
              let ξ' := annInstAux Φ (C₂[k₂]).1.1 (C₂[k₂]).2 p₁.2
              refine ⟨((C₂[k₂]).1, ξ'), (mem_eraseDupsBy_beq).2 (List.mem_append_right _
                (List.mem_map.2 ⟨C₂[k₂], mem_removeAtIdx_iff.2 ⟨k₂, hk₂, hk2ne, rfl⟩, rfl⟩)), ?_⟩
              let βs : ℕ → Bool := fun u ↦ if ξ'.any (fun r ↦ r.1 == u) then β₂ u else β u
              refine ⟨βs, fun q hq c hqc ↦ ?_, fun u hu ↦ ?_, ?_⟩
              · have hany : ξ'.any (fun r ↦ r.1 == q.1) = true :=
                  List.any_eq_true.2 ⟨q, hq, by simp⟩
                simp only [βs, hany, ↓reduceIte]
                rcases mem_annInstAux_iff.1 hq with hA | ⟨hB, _, _, hnot⟩
                · exact hβ2c q hA c hqc
                · rw [hβ2u q.1 hnot]
                  exact hβ1c q hB c hqc
              · have hany : ξ'.any (fun r ↦ r.1 == u) = false :=
                  List.any_eq_false.2 fun r hr ↦ by
                    simp only [beq_iff_eq]; rintro rfl; exact hu r.2 hr
                simp [βs, hany]
              · rw [← hβ2S]
                refine hS.1 _ hq2E βs β₂ fun u huU hpr ↦ ?_
                by_cases h1 : ∃ v, (u, v) ∈ (C₂[k₂]).2
                · obtain ⟨v, hv⟩ := h1
                  have hany : ξ'.any (fun r ↦ r.1 == u) = true :=
                    List.any_eq_true.2 ⟨(u, v), mem_annInstAux_iff.2 (Or.inl hv), by simp⟩
                  simp [βs, hany]
                · push Not at h1
                  by_cases h2 : ∃ v, (u, v) ∈ p₁.2
                  · obtain ⟨v, hv⟩ := h2
                    have hany : ξ'.any (fun r ↦ r.1 == u) = true :=
                      List.any_eq_true.2 ⟨(u, v),
                        mem_annInstAux_iff.2 (Or.inr ⟨hv, huU, hpr, h1⟩), by simp⟩
                    simp [βs, hany]
                  · push Not at h2
                    have hany : ξ'.any (fun r ↦ r.1 == u) = false :=
                      List.any_eq_false.2 fun r hr ↦ by
                        simp only [beq_iff_eq]; rintro rfl
                        rcases mem_annInstAux_iff.1 hr with hA | ⟨hB, _, _, _⟩
                        · exact h1 r.2 hA
                        · exact h2 r.2 hB
                    simp [βs, hany, hβ2u u h1, hβ1u u h2]
            · push Not at hk2ne; subst hk2ne
              have hSeq : S p₁.1.1 β₂ = S p₁.1.1 β₁ := by
                refine hS.1 p₁.1.1 hxE β₂ β₁ fun u huU hpr ↦ ?_
                by_cases h2 : ∃ v, (u, v) ∈ p₂.2
                · obtain ⟨v, hv⟩ := h2
                  have hneStar : v ≠ .star := by
                    have := List.all_eq_true.1 hsf2 (u, v) hv
                    simpa using this
                  rcases hvC : v with c | _
                  · have hsub1 : (u, AnnVal.const c) ∈ p₁.2 := by
                      have hlu := beq_iff_eq.1 (List.all_eq_true.1 hsub21 (u, AnnVal.const c)
                        (hvC ▸ hv))
                      exact (annLookup_eq_some_iff_of_nodup hnd1).1 hlu
                    rw [hβ2c (u, .const c) (hvC ▸ hv) c rfl, hβ1c (u, .const c) hsub1 c rfl]
                  · exact absurd hvC hneStar
                · push Not at h2
                  exact hβ2u u h2
              dsimp only [C₁, C₂, p₁, p₂] at *
              rw [← hvar, hSeq, hβ1S, ht1] at hβ2S
              rw [hf2] at hβ2S
              exact absurd hβ2S (by decide)
        · -- Branch 2: `p₁.2` is `*`-free and `p₁.2 ⊆ p₂.2`
          obtain ⟨hc2, hite⟩ := Eq.mp (Bool.and_eq_true _ _) hbr2
          rw [decide_eq_true_eq] at hite
          subst hite
          obtain ⟨hsf1, hsub12⟩ := Eq.mp (Bool.and_eq_true _ _) hc2
          obtain ⟨q₂, hq2C2, β₂, hβ2c, hβ2u, hβ2S⟩ := ih i₂ hi2k hi2 β
          obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hq2C2
          by_cases hk2ne : k₂ ≠ j₂
          · exact ⟨C₂[k₂], (mem_eraseDupsBy_beq).2 (List.mem_append_right _
              (mem_removeAtIdx_iff.2 ⟨k₂, hk₂, hk2ne, rfl⟩)), β₂, hβ2c, hβ2u, hβ2S⟩
          · push Not at hk2ne; subst hk2ne
            obtain ⟨q₁, hq1C1, β₁, hβ1c, hβ1u, hβ1S⟩ := ih i₁ hi1k hi1 β₂
            obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hq1C1
            by_cases hk1ne : k₁ ≠ j₁
            · have hq1E : (C₁[k₁]).1.1 ∈ Φ.existVars :=
                of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _)
                  (List.all_eq_true.1 hwfC1 _ (List.getElem_mem hk₁))).1
              let ξ' := annInstAux Φ (C₁[k₁]).1.1 (C₁[k₁]).2 p₂.2
              refine ⟨((C₁[k₁]).1, ξ'), (mem_eraseDupsBy_beq).2 (List.mem_append_left _
                (List.mem_map.2 ⟨C₁[k₁], mem_removeAtIdx_iff.2 ⟨k₁, hk₁, hk1ne, rfl⟩, rfl⟩)), ?_⟩
              let βs : ℕ → Bool := fun u ↦ if ξ'.any (fun r ↦ r.1 == u) then β₁ u else β u
              refine ⟨βs, fun q hq c hqc ↦ ?_, fun u hu ↦ ?_, ?_⟩
              · have hany : ξ'.any (fun r ↦ r.1 == q.1) = true :=
                  List.any_eq_true.2 ⟨q, hq, by simp⟩
                simp only [βs, hany, ↓reduceIte]
                rcases mem_annInstAux_iff.1 hq with hA | ⟨hB, _, _, hnot⟩
                · exact hβ1c q hA c hqc
                · rw [hβ1u q.1 hnot]
                  exact hβ2c q hB c hqc
              · have hany : ξ'.any (fun r ↦ r.1 == u) = false :=
                  List.any_eq_false.2 fun r hr ↦ by
                    simp only [beq_iff_eq]; rintro rfl; exact hu r.2 hr
                simp [βs, hany]
              · rw [← hβ1S]
                refine hS.1 _ hq1E βs β₁ fun u huU hpr ↦ ?_
                by_cases h1 : ∃ v, (u, v) ∈ (C₁[k₁]).2
                · obtain ⟨v, hv⟩ := h1
                  have hany : ξ'.any (fun r ↦ r.1 == u) = true :=
                    List.any_eq_true.2 ⟨(u, v), mem_annInstAux_iff.2 (Or.inl hv), by simp⟩
                  simp [βs, hany]
                · push Not at h1
                  by_cases h2 : ∃ v, (u, v) ∈ p₂.2
                  · obtain ⟨v, hv⟩ := h2
                    have hany : ξ'.any (fun r ↦ r.1 == u) = true :=
                      List.any_eq_true.2 ⟨(u, v),
                        mem_annInstAux_iff.2 (Or.inr ⟨hv, huU, hpr, h1⟩), by simp⟩
                    simp [βs, hany]
                  · push Not at h2
                    have hany : ξ'.any (fun r ↦ r.1 == u) = false :=
                      List.any_eq_false.2 fun r hr ↦ by
                        simp only [beq_iff_eq]; rintro rfl
                        rcases mem_annInstAux_iff.1 hr with hA | ⟨hB, _, _, _⟩
                        · exact h1 r.2 hA
                        · exact h2 r.2 hB
                    simp [βs, hany, hβ1u u h1, hβ2u u h2]
            · push Not at hk1ne; subst hk1ne
              have hSeq : S p₁.1.1 β₁ = S p₁.1.1 β₂ := by
                refine hS.1 p₁.1.1 hxE β₁ β₂ fun u huU hpr ↦ ?_
                by_cases h1 : ∃ v, (u, v) ∈ p₁.2
                · obtain ⟨v, hv⟩ := h1
                  have hneStar : v ≠ .star := by
                    have := List.all_eq_true.1 hsf1 (u, v) hv
                    simpa using this
                  rcases hvC : v with c | _
                  · have hsub2 : (u, AnnVal.const c) ∈ p₂.2 := by
                      have hlu := beq_iff_eq.1 (List.all_eq_true.1 hsub12 (u, AnnVal.const c)
                        (hvC ▸ hv))
                      exact (annLookup_eq_some_iff_of_nodup hnd2).1 hlu
                    rw [hβ1c (u, .const c) (hvC ▸ hv) c rfl, hβ2c (u, .const c) hsub2 c rfl]
                  · exact absurd hvC hneStar
                · push Not at h1
                  exact hβ1u u h1
              dsimp only [C₁, C₂, p₁, p₂] at *
              rw [hSeq, hvar, hβ2S, hf2] at hβ1S
              rw [ht1] at hβ1S
              exact absurd hβ1S (by decide)
  have hlastLt : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have h0 := hsat (ls.length - 1) hlastLt (fun _ ↦ false)
  rw [← List.getD_eq_getElem _ _ hlastLt, hlast] at h0
  obtain ⟨p, hp, _⟩ := h0
  simp at hp

/-! ### Refutational completeness of `IRM` (via `Q-Res`) -/

/-- Helper: merge any two entries in `out[idx]` sharing the same existential literal `l` while
preserving `Ann` key-value equivalence (hence zero `*` entries and preserving the exact literal
set).
-/
private theorem dedupFstByMerge {Φ : PCNF} (_hwf : Φ.WellFormed)
    (out : List (IRMClause × IRMStep)) (hout : IsIRMDeriv Φ out) (idx : ℕ) (hidx : idx < out.length)
    (hstar : ∀ p ∈ (out[idx]).1, ∀ q ∈ p.2, q.2 ≠ .star)
    (hsame : ∀ p₁ ∈ (out[idx]).1, ∀ p₂ ∈ (out[idx]).1, p₁.1 = p₂.1 →
      ∀ u v, (u, v) ∈ p₁.2 ↔ (u, v) ∈ p₂.2) :
    ∃ out' : List (IRMClause × IRMStep),
      IsIRMDeriv Φ out' ∧ ∃ hlen : out.length ≤ out'.length,
      (∀ (i : ℕ) (hi : i < out.length), out'[i]'(hi.trans_le hlen) = out[i]) ∧
      (((out'[out'.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)).1).map Prod.fst).Nodup ∧
      (∀ p ∈ (out'[out'.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)).1,
        ∃ p₀ ∈ (out[idx]).1, p.1 = p₀.1 ∧ ∀ u v, (u, v) ∈ p.2 ↔ (u, v) ∈ p₀.2) ∧
      (∀ p₀ ∈ (out[idx]).1,
        ∃ p ∈ (out'[out'.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)).1, p.1 = p₀.1) := by
  suffices ∀ (m : ℕ) (out : List (IRMClause × IRMStep)) (hout : IsIRMDeriv Φ out)
      (idx : ℕ) (hidx : idx < out.length), (out[idx]).1.length = m →
      (∀ p ∈ (out[idx]).1, ∀ q ∈ p.2, q.2 ≠ .star) →
      (∀ p₁ ∈ (out[idx]).1, ∀ p₂ ∈ (out[idx]).1, p₁.1 = p₂.1 →
        ∀ u v, (u, v) ∈ p₁.2 ↔ (u, v) ∈ p₂.2) →
      ∃ out' : List (IRMClause × IRMStep),
        IsIRMDeriv Φ out' ∧ ∃ hlen : out.length ≤ out'.length,
        (∀ (i : ℕ) (hi : i < out.length), out'[i]'(hi.trans_le hlen) = out[i]) ∧
        (((out'[out'.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)).1).map Prod.fst).Nodup ∧
        (∀ p ∈ (out'[out'.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)).1,
          ∃ p₀ ∈ (out[idx]).1, p.1 = p₀.1 ∧ ∀ u v, (u, v) ∈ p.2 ↔ (u, v) ∈ p₀.2) ∧
        (∀ p₀ ∈ (out[idx]).1,
          ∃ p ∈ (out'[out'.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)).1, p.1 = p₀.1) from
    this (out[idx]).1.length out hout idx hidx rfl hstar hsame
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro out hout idx hidx hm hstar hsame
    set D := (out[idx]).1
    by_cases hnd : (D.map Prod.fst).Nodup
    · -- Already `Nodup` on `Prod.fst`: append a dummy `inst` with `τ = []` to place `D` at the end
      let D' := (D.map fun p ↦ (p.1, annInstAux Φ p.1.1 p.2 [])).eraseDupsBy (· == ·)
      have hmapId : (D.map fun p ↦ (p.1, annInstAux Φ p.1.1 p.2 [])) = D := by
        simp
      have hD'sub : D'.Sublist D := hmapId ▸ eraseDupsBy_sublist_aux
      have hD'mem : ∀ p, p ∈ D' ↔ p ∈ D := fun p ↦ by rw [mem_eraseDupsBy_beq, hmapId]
      have hwfD := hout.clauseWfB hidx
      have hwfD' : irmClauseWfB Φ D' = true := by
        rw [irmClauseWfB_eq_true_iff] at hwfD ⊢
        exact fun p hp ↦ hwfD p ((hD'mem p).1 hp)
      have hstep : checkIRMStepB Φ (out ++ [(D', .inst idx [])]) out.length
          (D', .inst idx []) = true := by
        rw [checkIRMStepB_inst]
        simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD', true_and]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx]
        exact ⟨⟨hidx, irmTauWfB_nil Φ⟩, rfl⟩
      refine ⟨out ++ [(D', .inst idx [])], hout.append_step hstep, by simp,
        fun i hi ↦ List.getElem_append_left hi, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
          List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        exact hnd.sublist (hD'sub.map Prod.fst)
      · intro p hp
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
          List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hp
        exact ⟨p, (hD'mem p).1 hp, rfl, fun _ _ ↦ Iff.rfl⟩
      · intro p₀ hp₀
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
          List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        exact ⟨p₀, (hD'mem p₀).2 hp₀, rfl⟩
    · -- Not `Nodup`: find two distinct indices with equal `Prod.fst` and merge them!
      have hex : ∃ (j₁ j₂ : ℕ) (hj1 : j₁ < D.length) (hj2 : j₂ < D.length), j₁ ≠ j₂ ∧
        (D[j₁]).1 = (D[j₂]).1 := by
        by_contra hall
        push Not at hall
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        simp only [List.getElem_map] at hab
        by_contra hne
        exact hall a.val b.val (by simpa using a.isLt) (by simpa using b.isLt)
          (fun heq ↦ hne (Fin.ext heq)) hab
      obtain ⟨j₁, j₂, hj1, hj2, hne12, hl12⟩ := hex
      set p₁ := D[j₁]
      set p₂ := D[j₂]
      set D₁ := (removeAtTwoIdx D j₁ j₂ ++ [(p₁.1, annMergeAux p₁.2 p₂.2)]).eraseDupsBy (· == ·)
      have hwfD := hout.clauseWfB hidx
      have hwfP1 : annWfB Φ p₁.1.1 p₁.2 = true :=
        (Eq.mp (Bool.and_eq_true _ _) (List.all_eq_true.1 hwfD _ (List.getElem_mem hj1))).2
      have hwfP2 : annWfB Φ p₁.1.1 p₂.2 = true := by
        rw [hl12]
        exact (Eq.mp (Bool.and_eq_true _ _) (List.all_eq_true.1 hwfD _ (List.getElem_mem hj2))).2
      have hnd1 : (p₁.2.map Prod.fst).Nodup := (annWfB_eq_true_iff.1 hwfP1).2
      have hnd2 : (p₂.2.map Prod.fst).Nodup := (annWfB_eq_true_iff.1 hwfP2).2
      have hmergeSame : ∀ u v, (u, v) ∈ annMergeAux p₁.2 p₂.2 ↔ (u, v) ∈ p₁.2 := by
        intro u v
        have h12 := hsame p₁ (List.getElem_mem hj1) p₂ (List.getElem_mem hj2) hl12
        rw [mem_annMergeAux_iff hnd1 hnd2]
        constructor
        · rintro (⟨v₁, hv₁, ⟨v₂, hv₂, rfl⟩ | ⟨hnot2, rfl⟩⟩ | ⟨hnot1, ⟨v₂, hv₂⟩, rfl⟩)
          · have hveq : v₁ = v₂ := by
              have h2' := (h12 u v₂).2 hv₂
              obtain ⟨i₁, hi₁, hei₁⟩ := List.getElem_of_mem hv₁
              obtain ⟨i₂, hi₂, hei₂⟩ := List.getElem_of_mem h2'
              have hi12 : i₁ = i₂ := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnd1)
                (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
                (by simp [hei₁, hei₂]))
              subst hi12; rw [hei₁] at hei₂; exact congrArg Prod.snd hei₂
            subst hveq
            have hns := hstar p₁ (List.getElem_mem hj1) (u, v₁) hv₁
            have : v₁.merge v₁ = v₁ := by cases v₁ <;> simp at hns ⊢
            rwa [this]
          · exact absurd ((h12 u v₁).1 hv₁) (hnot2 v₁)
          · exact absurd ((h12 u v₂).2 hv₂) (hnot1 v₂)
        · intro hv
          have hns := hstar p₁ (List.getElem_mem hj1) (u, v) hv
          have hm' : v.merge v = v := by cases v <;> simp at hns ⊢
          exact Or.inl ⟨v, hv, Or.inl ⟨v, (h12 u v).1 hv, hm'.symm⟩⟩
      have hwfD1 : irmClauseWfB Φ D₁ = true := by
        rw [irmClauseWfB_eq_true_iff]
        intro p hp
        rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hp
        rcases hp with hrem | rfl
        · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
          exact irmClauseWfB_eq_true_iff.1 hwfD _ (List.getElem_mem hj)
        · exact ⟨(irmClauseWfB_eq_true_iff.1 hwfD _ (List.getElem_mem hj1)).1,
            annWfB_annMergeAux hwfP1 hwfP2⟩
      have hstep : checkIRMStepB Φ (out ++ [(D₁, .merge idx j₁ j₂)]) out.length
          (D₁, .merge idx j₁ j₂) = true := by
        rw [checkIRMStepB_merge]
        simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD1, true_and]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx,
          List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2]
        exact ⟨⟨⟨⟨⟨hidx, hj1⟩, hj2⟩, hne12⟩, hl12⟩, rfl⟩
      have hD1len : D₁.length < m := by
        have h1 : D₁.length ≤ (removeAtTwoIdx D j₁ j₂ ++ [(p₁.1, annMergeAux p₁.2 p₂.2)]).length :=
          eraseDupsBy_sublist_aux.length_le
        have hremLen := length_removeAtTwoIdx_add_two_le hj1 hj2 hne12
        simp only [List.length_append, List.length_singleton] at h1
        omega
      have hD1star : ∀ p ∈ D₁, ∀ q ∈ p.2, q.2 ≠ .star := by
        intro p hp q hq
        rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hp
        rcases hp with hrem | rfl
        · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
          exact hstar _ (List.getElem_mem hj) q hq
        · exact hstar p₁ (List.getElem_mem hj1) q ((hmergeSame q.1 q.2).1 hq)
      have hD1same : ∀ r₁ ∈ D₁, ∀ r₂ ∈ D₁, r₁.1 = r₂.1 → ∀ u v, (u, v) ∈ r₁.2 ↔ (u, v) ∈ r₂.2 := by
        intro r₁ hr₁ r₂ hr₂ heq u v
        have hlift : ∀ r ∈ D₁, ∃ p₀ ∈ D, r.1 = p₀.1 ∧ ∀ u' v', (u', v') ∈ r.2 ↔
          (u', v') ∈ p₀.2 := by
          intro r hr
          rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hr
          rcases hr with hrem | rfl
          · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
            exact ⟨D[j], List.getElem_mem hj, rfl, fun _ _ ↦ Iff.rfl⟩
          · exact ⟨p₁, List.getElem_mem hj1, rfl, hmergeSame⟩
        obtain ⟨q₁, hq1, he1, hs1⟩ := hlift r₁ hr₁
        obtain ⟨q₂, hq2, he2, hs2⟩ := hlift r₂ hr₂
        rw [hs1, hs2]
        exact hsame q₁ hq1 q₂ hq2 (he1.symm.trans (heq.trans he2)) u v
      obtain ⟨out', hout', hlen', hpre', hnd', hback', hfwd'⟩ :=
        ih D₁.length hD1len (out ++ [(D₁, .merge idx j₁ j₂)]) (hout.append_step hstep)
          out.length (by simp) (by simp) (by simpa using hD1star) (by simpa using hD1same)
      refine ⟨out', hout', (Nat.le_succ _).trans (by simpa using hlen'), fun i hi ↦ ?_, hnd',
        fun p hp ↦ ?_, fun p₀ hp₀ ↦ ?_⟩
      · have := hpre' i (by simp; omega)
        simpa [List.getElem_append_left hi] using this
      · obtain ⟨r, hr, hpr, hsr⟩ := hback' p hp
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hr
        rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hr
        rcases hr with hrem | rfl
        · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
          exact ⟨D[j], List.getElem_mem hj, hpr, hsr⟩
        · exact ⟨p₁, List.getElem_mem hj1, hpr, fun u v ↦ (hsr u v).trans (hmergeSame u v)⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp₀
        by_cases hjj : j ≠ j₁ ∧ j ≠ j₂
        · have hr : D[j] ∈ D₁ := (mem_eraseDupsBy_beq).2 (List.mem_append_left _
            (mem_removeAtTwoIdx_iff.2 ⟨j, hj, hjj.1, hjj.2, rfl⟩))
          exact hfwd' (D[j]) (by simpa using hr)
        · have hlit : (D[j]).1 = p₁.1 := by
            by_cases h1 : j = j₁
            · subst h1; rfl
            · have h2 : j = j₂ := by omega
              subst h2; exact hl12.symm
          have hr : (p₁.1, annMergeAux p₁.2 p₂.2) ∈ D₁ :=
            (mem_eraseDupsBy_beq).2 (List.mem_append_right _ (by simp))
          obtain ⟨p, hp, hpe⟩ := hfwd' _ (by simpa using hr)
          exact ⟨p, hp, hpe.trans hlit.symm⟩

/-- Refutational completeness of `IRM` on `FalsePCNF` (by simulating a `Q-Res` refutation). -/
theorem complete_irm (Φ : PCNF) (hΦ : Φ ∈ FalsePCNF) :
    ∃ ls : List (IRMClause × IRMStep), checkIRMDerivB Φ ls = true := by
  obtain ⟨qls, hqls⟩ := complete_qRes Φ hΦ
  rw [checkLDDerivB_eq_true_iff] at hqls
  obtain ⟨hwf, hqne, hqderiv, hqlast⟩ := hqls
  -- Translate each `Q-Res` line into an `IRM` line with identical existential literals and exact
  -- universal annotation set `{ (u, const (e == .neg)) | (u, e) ∈ C.uLits ∧ u ≺ l.1 }`.
  let equivC (C : LDClause) (D : IRMClause) : Prop :=
    (D.map Prod.fst).Nodup ∧
    (∀ p ∈ D, p.1 ∈ C.eLits ∧
      ∀ u v, (u, v) ∈ p.2 ↔ ∃ e, (u, e) ∈ C.uLits ∧ Φ.Precedes u p.1.1 ∧
        v = .const (e == .neg)) ∧
    (∀ l ∈ C.eLits, ∃ p ∈ D, p.1 = l)
  -- First note no `Q-Res` line contains a `.merged` universal entry.
  have hqNoMerged : ∀ (k : ℕ) (hk : k < qls.length) (p : ℕ × UnivEntry),
      p ∈ (qls[k]).1.uLits → p.2 ≠ .merged := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk p hp
      have hmem : (qls[k], k) ∈ qls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk]
      have hs := hqderiv _ hmem
      rcases hlk : qls[k] with ⟨C, step⟩
      rw [hlk] at hs hp
      cases step with
      | axiomIdx aIdx =>
        rw [checkLDStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        rw [hs.2.2, axiomLDClause_uLits] at hp
        have hsub := eraseDupsBy_sublist_aux (r := fun a b ↦ a.1 == b.1)
          (l := ((Φ.matrix.getD aIdx []).filter fun l ↦ decide (l.1 ∈ Φ.univVars)).map
            fun l ↦ (l.1, if l.2 then UnivEntry.pos else UnivEntry.neg))
        obtain ⟨l, _, hle⟩ := List.mem_map.1 (hsub.subset hp)
        rw [← hle]; cases l.2 <;> simp
      | univRed i u =>
        rw [checkLDStepB_univRed] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        have hi : i < qls.length := hs.2.1.1.1.1.1.trans hk
        rw [hs.2.2, List.getD_eq_getElem _ _ hi] at hp
        exact ih i hs.2.1.1.1.1.1 hi p (List.mem_of_mem_filter hp)
      | res i₁ i₂ piv =>
        rw [checkLDStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨h1k, h2k⟩, hres⟩ := hs
        have h1 : i₁ < qls.length := h1k.trans hk
        have h2 : i₂ < qls.length := h2k.trans hk
        split_ifs at hres with hpiv
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
          obtain ⟨⟨⟨⟨_, _⟩, _⟩, hok⟩, hDu⟩ := hres
          rw [hDu, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hp
          have hwf1 := hqderiv.clauseWfB h1
          have hwf2 := hqderiv.clauseWfB h2
          have hnd1 := (uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwf1).2.2).2
          have hnd2 := (uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwf2).2.2).2
          rcases p with ⟨pu, pe⟩
          rcases (mem_mergeULitsResult_iff hnd1 hnd2).1 hp with
            ⟨e₁, he₁, ⟨e₂, he₂, hcomb⟩ | ⟨_, hcomb⟩⟩ | ⟨_, he₂⟩
          · subst hcomb
            have hss := List.all_eq_true.1 hok (pu, e₁)
              (by rw [List.getD_eq_getElem _ _ h1]; exact he₁)
            have hf2 : (qls[i₂]).1.uLits.find? (fun q ↦ q.1 == pu) = some (pu, e₂) :=
              LDClause.find?_eq_some_of_uLookup_eq_some ((uLookup_eq_some_iff_of_nodup hnd2).2 he₂)
            rw [List.getD_eq_getElem _ _ h2, hf2] at hss
            have hne1 := ih i₁ h1k h1 (pu, e₁) he₁
            have hne2 := ih i₂ h2k h2 (pu, e₂) he₂
            cases e₁ <;> cases e₂ <;> simp at hss hne1 hne2 ⊢
          · subst hcomb
            exact ih i₁ h1k h1 (pu, pe) he₁
          · exact ih i₂ h2k h2 (pu, pe) he₂
        · simp at hres
  have hprefix : ∀ (k : ℕ) (hk : k ≤ qls.length),
      ∃ (out : List (IRMClause × IRMStep)) (idxOf : ℕ → ℕ),
        IsIRMDeriv Φ out ∧
        ∀ (i : ℕ) (hi : i < k),
          ∃ hiO : idxOf i < out.length, equivC (qls[i]'(hi.trans_le hk)).1
            (out[idxOf i]'hiO).1 := by
    intro k hk
    induction k with
    | zero => exact ⟨[], fun _ ↦ 0, fun _ hp ↦ by simp at hp, fun _ hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨out, idxOf, hout, hspec⟩ := ih (Nat.le_of_succ_le hk)
      have hkLt : k < qls.length := hk
      have hmem : (qls[k], k) ∈ qls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkLt]
      have hs := hqderiv _ hmem
      have hwfK := hqderiv.clauseWfB hkLt
      rcases hlk : qls[k] with ⟨C, step⟩
      rw [hlk] at hs
      cases step with
      | axiomIdx aIdx =>
        rw [checkLDStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨haLt, hAnt⟩, hCax⟩ := hs
        set A := Φ.matrix.getD aIdx []
        set D := axiomIRMClause Φ A
        have hDwf : irmClauseWfB Φ D = true := irmClauseWfB_axiomIRMClause Φ A
        have hstep : checkIRMStepB Φ (out ++ [(D, .axiomIdx aIdx)]) out.length
            (D, .axiomIdx aIdx) = true := by
          rw [checkIRMStepB_axiomIdx]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hDwf, true_and]
          exact ⟨⟨haLt, hAnt⟩, rfl⟩
        have hEquiv : equivC C D := by
          have hntProp : ∀ l' ∈ A, (l'.1, !l'.2) ∉ A := (clauseNonTautB_eq_true_iff A).1 hAnt
          refine ⟨?_, ?_, ?_⟩
          · -- `D.map Prod.fst` is `Nodup`
            have hndD : D.Nodup := nodup_axiomIRMClause Φ A
            rw [List.nodup_iff_injective_getElem] at hndD ⊢
            intro a b hab
            simp only [List.getElem_map] at hab
            have haLtD : a.val < D.length := by simpa using a.isLt
            have hbLtD : b.val < D.length := by simpa using b.isLt
            have ha := mem_axiomIRMClause_iff.1 (List.getElem_mem haLtD)
            have hb := mem_axiomIRMClause_iff.1 (List.getElem_mem hbLtD)
            have hle : (D[a.val]'haLtD).1 = (D[b.val]'hbLtD).1 := hab
            have hsnd : (D[a.val]'haLtD).2 = (D[b.val]'hbLtD).2 := by
              rw [ha.2.2, hb.2.2, hle]
            have heqD : D[a.val]'haLtD = D[b.val]'hbLtD := Prod.ext hle hsnd
            have hfeq : (⟨a.val, haLtD⟩ : Fin D.length) = ⟨b.val, hbLtD⟩ := hndD heqD
            exact Fin.ext (congrArg (Fin.val : Fin D.length → ℕ) hfeq)
          · intro p hp
            obtain ⟨hlA, hlE, hp2⟩ := mem_axiomIRMClause_iff.1 hp
            refine ⟨by
              rw [hCax, axiomLDClause_eLits]
              exact mem_eraseDupsBy_beq.2 (List.mem_filter.2 ⟨hlA, decide_eq_true hlE⟩),
              fun u v ↦ ?_⟩
            rw [hp2, List.mem_filter, PCNF.precedesB_eq_true_iff]
            constructor
            · rintro ⟨hu, hpr⟩
              have hsub := eraseDupsBy_sublist_aux (r := fun a b ↦ a.1 == b.1)
                (l := (A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map fun l' ↦
                  (l'.1, AnnVal.const (!l'.2)))
              obtain ⟨l', hl', hle⟩ := List.mem_map.1 (hsub.subset hu)
              have huU : l'.1 = u := congrArg Prod.fst hle
              have hvC : v = AnnVal.const (!l'.2) := (congrArg Prod.snd hle).symm
              subst huU hvC
              have hmemU : (l'.1, if l'.2 then UnivEntry.pos else UnivEntry.neg) ∈ C.uLits := by
                rw [hCax, axiomLDClause_uLits]
                have hml : (l'.1, if l'.2 then UnivEntry.pos else UnivEntry.neg) ∈
                    (A.filter fun l'' ↦ decide (l''.1 ∈ Φ.univVars)).map (fun l'' ↦
                      (l''.1, if l''.2 then UnivEntry.pos else UnivEntry.neg)) :=
                  List.mem_map.2 ⟨l', hl', rfl⟩
                obtain ⟨q, hq, hqu⟩ := List.mem_map.1 ((mem_map_eraseDupsBy_key Prod.fst _ l'.1).2
                  (List.mem_map.2 ⟨(l'.1, if l'.2 then UnivEntry.pos else UnivEntry.neg),
                    hml, rfl⟩))
                have hsub2 := eraseDupsBy_sublist_aux (r := fun a b ↦ a.1 == b.1)
                  (l := (A.filter fun l'' ↦ decide (l''.1 ∈ Φ.univVars)).map fun l'' ↦
                    (l''.1, if l''.2 then UnivEntry.pos else UnivEntry.neg))
                obtain ⟨l'', hl'', hle''⟩ := List.mem_map.1 (hsub2.subset hq)
                have hl''1 : l''.1 = l'.1 := (congrArg Prod.fst hle'').trans hqu
                have hl''2 : l''.2 = l'.2 := by
                  by_contra hne
                  have hne' : l''.2 = !l'.2 := by cases h1 : l''.2 <;> cases h2 : l'.2 <;> simp_all
                  exact hntProp l' (List.mem_filter.1 hl').1
                    (by rw [← hl''1, ← hne']; exact (List.mem_filter.1 hl'').1)
                rw [← hl''1, ← hl''2, hle'']; exact hq
              exact ⟨if l'.2 then .pos else .neg, hmemU, hpr, by cases l'.2 <;> rfl⟩
            · rintro ⟨e, he, hpr, rfl⟩
              refine ⟨?_, hpr⟩
              rw [hCax, axiomLDClause_uLits] at he
              have hsub := eraseDupsBy_sublist_aux (r := fun a b ↦ a.1 == b.1)
                (l := (A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map fun l' ↦
                  (l'.1, if l'.2 then UnivEntry.pos else UnivEntry.neg))
              obtain ⟨l', hl', hle⟩ := List.mem_map.1 (hsub.subset he)
              have hu1 : l'.1 = u := congrArg Prod.fst hle
              have he1 : (if l'.2 then UnivEntry.pos else UnivEntry.neg) = e :=
                congrArg Prod.snd hle
              subst hu1 he1
              have hml : (l'.1, AnnVal.const (!l'.2)) ∈
                  (A.filter fun l'' ↦ decide (l''.1 ∈ Φ.univVars)).map (fun l'' ↦
                    (l''.1, AnnVal.const (!l''.2))) :=
                List.mem_map.2 ⟨l', hl', rfl⟩
              obtain ⟨q, hq, hqu⟩ := List.mem_map.1 ((mem_map_eraseDupsBy_key Prod.fst _ l'.1).2
                (List.mem_map.2 ⟨(l'.1, AnnVal.const (!l'.2)), hml, rfl⟩))
              have hsub2 := eraseDupsBy_sublist_aux (r := fun a b ↦ a.1 == b.1)
                (l := (A.filter fun l'' ↦ decide (l''.1 ∈ Φ.univVars)).map fun l'' ↦
                  (l''.1, AnnVal.const (!l''.2)))
              obtain ⟨l'', hl'', hle''⟩ := List.mem_map.1 (hsub2.subset hq)
              have hl''1 : l''.1 = l'.1 := (congrArg Prod.fst hle'').trans hqu
              have hl''2 : l''.2 = l'.2 := by
                by_contra hne
                have hne' : l''.2 = !l'.2 := by cases h1 : l''.2 <;> cases h2 : l'.2 <;> simp_all
                exact hntProp l' (List.mem_filter.1 hl').1
                  (by rw [← hl''1, ← hne']; exact (List.mem_filter.1 hl'').1)
              have hqeq : q =
                (l'.1, AnnVal.const ((if l'.2 then UnivEntry.pos else UnivEntry.neg) ==
                  .neg)) := by
                rw [← hle'', hl''1, hl''2]; cases l'.2 <;> rfl
              exact hqeq ▸ hq
          · intro l hl
            rw [hCax, axiomLDClause_eLits, mem_eraseDupsBy_beq, List.mem_filter,
              decide_eq_true_eq] at hl
            let ann := List.filter (fun q ↦ Φ.precedesB q.1 l.1)
              (List.eraseDupsBy (fun a b ↦ a.1 == b.1)
                (List.map (fun l' ↦ (l'.1, AnnVal.const (!l'.2)))
                  (List.filter (fun l' ↦ decide (l'.1 ∈ Φ.univVars)) A)))
            exact ⟨(l, ann), mem_axiomIRMClause_iff.2 ⟨hl.1, hl.2, rfl⟩, rfl⟩
        refine ⟨out ++ [(D, .axiomIdx aIdx)], fun i ↦ if i = k then out.length else idxOf i,
          hout.append_step hstep, fun i hi ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · obtain ⟨hiO, hEq⟩ := hspec i hlt
          simp only [Nat.ne_of_lt hlt, ↓reduceIte]
          exact ⟨by simp; omega, by simpa [List.getElem_append_left hiO] using hEq⟩
        · simp [hlk, hEquiv]
      | univRed i u =>
        rw [checkLDStepB_univRed] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨hik, _⟩, _⟩, hprec⟩, hCe⟩, hCu⟩⟩ := hs
        obtain ⟨hiO, hndD, hmemD, hcovD⟩ := hspec i hik
        have hEquiv : equivC C (out[idxOf i]).1 := by
          refine ⟨hndD, fun p hp ↦ ?_, fun l hl ↦ ?_⟩
          · obtain ⟨hl1, hann1⟩ := hmemD p hp
            refine ⟨by rw [hCe, List.getD_eq_getElem _ _ (hik.trans hkLt)]; exact hl1,
              fun w v ↦ ?_⟩
            rw [hann1, hCu, List.getD_eq_getElem _ _ (hik.trans hkLt)]
            constructor
            · rintro ⟨e, he, hpr, rfl⟩
              have hwu : w ≠ u := by
                rintro rfl
                have := (List.all_eq_true.1 hprec) p.1
                  (by rw [List.getD_eq_getElem _ _ (hik.trans hkLt)]; exact hl1)
                simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
                  PCNF.precedesB_eq_true_iff] at this
                exact this hpr
              exact ⟨e, List.mem_filter.2 ⟨he, bne_iff_ne.2 hwu⟩, hpr, rfl⟩
            · rintro ⟨e, he, hpr, rfl⟩
              exact ⟨e, List.mem_of_mem_filter he, hpr, rfl⟩
          · rw [hCe, List.getD_eq_getElem _ _ (hik.trans hkLt)] at hl
            exact hcovD l hl
        refine ⟨out, fun j ↦ if j = k then idxOf i else idxOf j, hout, fun j hj ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · simp only [Nat.ne_of_lt hlt, ↓reduceIte]; exact hspec j hlt
        · simp [hlk, hiO, hEquiv]
      | res i₁ i₂ piv =>
        rw [checkLDStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨h1k, h2k⟩, hres⟩ := hs
        split_ifs at hres with hpivE
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
          obtain ⟨⟨⟨⟨hp1, hp2⟩, hCe⟩, hok⟩, hCu⟩ := hres
          have h1Lt : i₁ < qls.length := h1k.trans hkLt
          have h2Lt : i₂ < qls.length := h2k.trans hkLt
          rw [List.getD_eq_getElem _ _ h1Lt] at hp1 hCe hok hCu
          rw [List.getD_eq_getElem _ _ h2Lt] at hp2 hCe hok hCu
          obtain ⟨hi1O, hnd1, hmem1, hcov1⟩ := hspec i₁ h1k
          obtain ⟨hi2O, hnd2, hmem2, hcov2⟩ := hspec i₂ h2k
          set C₁ := (qls[i₁]).1
          set C₂ := (qls[i₂]).1
          set D₁ := (out[idxOf i₁]).1
          set D₂ := (out[idxOf i₂]).1
          have hwfC1 := hqderiv.clauseWfB h1Lt
          have hwfC2 := hqderiv.clauseWfB h2Lt
          have hndU1 := (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfC1).2).2
          have hndU2 := (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfC2).2).2
          -- Step 1: instantiate `D₁` by `τ₁` (from `C₂.uLits`) and `D₂` by `τ₂` (from `C₁.uLits`)
          let τ₁ : List (ℕ × Bool) := C₂.uLits.map fun q ↦ (q.1, q.2 == .neg)
          let τ₂ : List (ℕ × Bool) := C₁.uLits.map fun q ↦ (q.1, q.2 == .neg)
          let τ₁Ann : Ann := τ₁.map fun q ↦ (q.1, AnnVal.const q.2)
          let τ₂Ann : Ann := τ₂.map fun q ↦ (q.1, AnnVal.const q.2)
          set D₁' := (D₁.map fun p ↦ (p.1, annInstAux Φ p.1.1 p.2 τ₁Ann)).eraseDupsBy (· == ·)
          set D₂' := (D₂.map fun p ↦ (p.1, annInstAux Φ p.1.1 p.2 τ₂Ann)).eraseDupsBy (· == ·)
          have hτ1wf : irmTauWfB Φ τ₁ = true := by
            rw [irmTauWfB_eq_true_iff]
            have h1 := uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwfC2).2.2
            exact ⟨fun q hq ↦ by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact h1.1 r hr,
              by simp only [τ₁, List.map_map]; exact h1.2⟩
          have hτ2wf : irmTauWfB Φ τ₂ = true := by
            rw [irmTauWfB_eq_true_iff]
            have h1 := uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwfC1).2.2
            exact ⟨fun q hq ↦ by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact h1.1 r hr,
              by simp only [τ₂, List.map_map]; exact h1.2⟩
          have hwfD1 := hout.clauseWfB hi1O
          have hwfD2 := hout.clauseWfB hi2O
          have hwfD1' : irmClauseWfB Φ D₁' = true := by
            rw [irmClauseWfB_eq_true_iff] at hwfD1 ⊢
            intro p hp
            obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hp)
            exact ⟨(hwfD1 r hr).1, annWfB_annInstAux (hwfD1 r hr).2 (by
              have := (irmTauWfB_eq_true_iff.1 hτ1wf).2
              simpa [τ₁Ann, List.map_map, Function.comp_def] using this)⟩
          have hwfD2' : irmClauseWfB Φ D₂' = true := by
            rw [irmClauseWfB_eq_true_iff] at hwfD2 ⊢
            intro p hp
            obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hp)
            exact ⟨(hwfD2 r hr).1, annWfB_annInstAux (hwfD2 r hr).2 (by
              have := (irmTauWfB_eq_true_iff.1 hτ2wf).2
              simpa [τ₂Ann, List.map_map, Function.comp_def] using this)⟩
          let idx1' := out.length
          let idx2' := out.length + 1
          let out1 := out ++ [(D₁', .inst (idxOf i₁) τ₁)]
          have hstep1 : checkIRMStepB Φ out1 out.length (D₁', .inst (idxOf i₁) τ₁) = true := by
            rw [checkIRMStepB_inst]
            simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD1', true_and]
            rw [List.getD_eq_getElem _ _ (by simp [out1]; omega),
              List.getElem_append_left hi1O]
            exact ⟨⟨hi1O, hτ1wf⟩, rfl⟩
          have hout1 : IsIRMDeriv Φ out1 := hout.append_step hstep1
          let out2 := out1 ++ [(D₂', .inst (idxOf i₂) τ₂)]
          have hstep2 : checkIRMStepB Φ out2 out1.length (D₂', .inst (idxOf i₂) τ₂) = true := by
            rw [checkIRMStepB_inst]
            simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD2', true_and]
            have hi2' : idxOf i₂ < out1.length := by simp [out1]; omega
            rw [List.getD_eq_getElem _ _ (by simp [out2]; omega),
              List.getElem_append_left hi2', List.getElem_append_left hi2O]
            exact ⟨⟨hi2', hτ2wf⟩, rfl⟩
          have hout2 : IsIRMDeriv Φ out2 := hout1.append_step hstep2
          -- Exact annotation property of `D₁'` and `D₂'`
          have hAgree : ∀ u e₁ e₂, (u, e₁) ∈ C₁.uLits → (u, e₂) ∈ C₂.uLits → e₁ = e₂ := by
            intro u e₁ e₂ he₁ he₂
            have hss := List.all_eq_true.1 hok (u, e₁) he₁
            have hf2 : C₂.uLits.find? (fun q ↦ q.1 == u) = some (u, e₂) :=
              LDClause.find?_eq_some_of_uLookup_eq_some ((uLookup_eq_some_iff_of_nodup hndU2).2 he₂)
            rw [hf2] at hss
            have hne1 := hqNoMerged i₁ h1Lt (u, e₁) he₁
            have hne2 := hqNoMerged i₂ h2Lt (u, e₂) he₂
            cases e₁ <;> cases e₂ <;> simp at hss hne1 hne2 ⊢
          have hAnn1' : ∀ p ∈ D₁', p.1 ∈ C₁.eLits ∧
              ∀ u v, (u, v) ∈ p.2 ↔ ∃ e, (u, e) ∈ C.uLits ∧ Φ.Precedes u p.1.1 ∧
                v = .const (e == .neg) := by
            intro p hp
            obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hp)
            obtain ⟨hrE, hrAnn⟩ := hmem1 r hr
            refine ⟨hrE, fun u v ↦ ?_⟩
            rw [mem_annInstAux_iff, hrAnn]
            constructor
            · rintro (⟨e, he, hpr, rfl⟩ | ⟨hτ, huU, hpr, hnot⟩)
              · refine ⟨e, ?_, hpr, rfl⟩
                rw [hCu]
                by_cases h2 : ∃ e₂, (u, e₂) ∈ C₂.uLits
                · obtain ⟨e₂, he₂⟩ := h2
                  have heq := hAgree u e e₂ he he₂; subst heq
                  have hns := hqNoMerged i₁ h1Lt (u, e) he
                  have hcomb : e.combine e = e := by cases e <;> simp at hns ⊢
                  exact (mem_mergeULitsResult_iff hndU1 hndU2).2
                    (Or.inl ⟨e, he, Or.inl ⟨e, he₂, hcomb.symm⟩⟩)
                · push Not at h2
                  exact (mem_mergeULitsResult_iff hndU1 hndU2).2
                    (Or.inl ⟨e, he, Or.inr ⟨h2, rfl⟩⟩)
              · obtain ⟨⟨u', b⟩, hmemτ, heq⟩ := List.mem_map.1 hτ
                obtain ⟨⟨u'', e⟩, he₂, heq2⟩ := List.mem_map.1 hmemτ
                have huEq : u'' = u := (congrArg Prod.fst heq2).trans (congrArg Prod.fst heq)
                have hvEq : v = .const (e == .neg) :=
                  (congrArg Prod.snd heq).symm.trans (by rw [← congrArg Prod.snd heq2])
                subst huEq hvEq
                refine ⟨e, ?_, hpr, rfl⟩
                rw [hCu]
                have hnot1 : ∀ e₁, (u'', e₁) ∉ C₁.uLits := fun e₁ he₁ ↦
                  hnot (.const (e₁ == .neg)) ((hrAnn u'' _).2 ⟨e₁, he₁, hpr, rfl⟩)
                exact (mem_mergeULitsResult_iff hndU1 hndU2).2 (Or.inr ⟨hnot1, he₂⟩)
            · rintro ⟨e, he, hpr, rfl⟩
              rw [hCu] at he
              rcases (mem_mergeULitsResult_iff hndU1 hndU2).1 he with
                ⟨e₁, he₁, ⟨e₂, he₂, hcomb⟩ | ⟨_, hcomb⟩⟩ | ⟨hnot1, he₂⟩
              · have heq := hAgree u e₁ e₂ he₁ he₂; subst heq
                have hns := hqNoMerged i₁ h1Lt (u, e₁) he₁
                have hcomb1 : e₁.combine e₁ = e₁ := by
                  cases e₁ <;> simp at hns ⊢
                exact Or.inl ⟨e₁, he₁, hpr, by rw [hcomb, hcomb1]⟩
              · exact Or.inl ⟨e₁, he₁, hpr, by rw [hcomb]⟩
              · refine Or.inr ⟨List.mem_map.2 ⟨(u, e == .neg), List.mem_map.2 ⟨(u, e), he₂, rfl⟩,
                  rfl⟩, (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfC2).2).1 _ he₂,
                  hpr, fun v' hv' ↦ ?_⟩
                obtain ⟨e₁, he₁, _, _⟩ := (hrAnn u v').1 hv'
                exact hnot1 e₁ he₁
          have hAnn2' : ∀ p ∈ D₂', p.1 ∈ C₂.eLits ∧
              ∀ u v, (u, v) ∈ p.2 ↔ ∃ e, (u, e) ∈ C.uLits ∧ Φ.Precedes u p.1.1 ∧
                v = .const (e == .neg) := by
            intro p hp
            obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hp)
            obtain ⟨hrE, hrAnn⟩ := hmem2 r hr
            refine ⟨hrE, fun u v ↦ ?_⟩
            rw [mem_annInstAux_iff, hrAnn]
            constructor
            · rintro (⟨e, he, hpr, rfl⟩ | ⟨hτ, huU, hpr, hnot⟩)
              · refine ⟨e, ?_, hpr, rfl⟩
                rw [hCu]
                by_cases h1 : ∃ e₁, (u, e₁) ∈ C₁.uLits
                · obtain ⟨e₁, he₁⟩ := h1
                  have heq := hAgree u e₁ e he₁ he; subst heq
                  have hns := hqNoMerged i₁ h1Lt (u, e₁) he₁
                  have hcomb : e₁.combine e₁ = e₁ := by
                    cases e₁ <;> simp at hns ⊢
                  exact (mem_mergeULitsResult_iff hndU1 hndU2).2
                    (Or.inl ⟨e₁, he₁, Or.inl ⟨e₁, he, hcomb.symm⟩⟩)
                · push Not at h1
                  exact (mem_mergeULitsResult_iff hndU1 hndU2).2 (Or.inr ⟨h1, he⟩)
              · obtain ⟨⟨u', b⟩, hmemτ, heq⟩ := List.mem_map.1 hτ
                obtain ⟨⟨u'', e⟩, he₁, heq2⟩ := List.mem_map.1 hmemτ
                have huEq : u'' = u := (congrArg Prod.fst heq2).trans (congrArg Prod.fst heq)
                have hvEq : v = .const (e == .neg) :=
                  (congrArg Prod.snd heq).symm.trans (by rw [← congrArg Prod.snd heq2])
                subst huEq hvEq
                refine ⟨e, ?_, hpr, rfl⟩
                rw [hCu]
                have hnot2 : ∀ e₂, (u'', e₂) ∉ C₂.uLits := fun e₂ he₂ ↦
                  hnot (.const (e₂ == .neg)) ((hrAnn u'' _).2 ⟨e₂, he₂, hpr, rfl⟩)
                exact (mem_mergeULitsResult_iff hndU1 hndU2).2
                  (Or.inl ⟨e, he₁, Or.inr ⟨hnot2, rfl⟩⟩)
            · rintro ⟨e, he, hpr, rfl⟩
              rw [hCu] at he
              rcases (mem_mergeULitsResult_iff hndU1 hndU2).1 he with
                ⟨e₁, he₁, ⟨e₂, he₂, hcomb⟩ | ⟨hnot2, hcomb⟩⟩ | ⟨_, he₂⟩
              · have heq := hAgree u e₁ e₂ he₁ he₂; subst heq
                have hns := hqNoMerged i₁ h1Lt (u, e₁) he₁
                have hcomb1 : e₁.combine e₁ = e₁ := by
                  cases e₁ <;> simp at hns ⊢
                exact Or.inl ⟨e₁, he₂, hpr, by rw [hcomb, hcomb1]⟩
              · rw [hcomb]
                refine Or.inr ⟨List.mem_map.2 ⟨(u, e₁ == .neg), List.mem_map.2 ⟨(u, e₁), he₁, rfl⟩,
                  rfl⟩, (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfC1).2).1 _ he₁,
                  hpr, fun v' hv' ↦ ?_⟩
                obtain ⟨e₂, he₂, _, _⟩ := (hrAnn u v').1 hv'
                exact hnot2 e₂ he₂
              · exact Or.inl ⟨e, he₂, hpr, rfl⟩
          -- Step 2: resolve `D₁'` and `D₂'` on `(piv, true)` and `(piv, false)`
          obtain ⟨p₁0, hp10, hp10eq⟩ := hcov1 (piv, true) hp1
          obtain ⟨p₂0, hp20, hp20eq⟩ := hcov2 (piv, false) hp2
          have hmemP1' : (p₁0.1, annInstAux Φ p₁0.1.1 p₁0.2 τ₁Ann) ∈ D₁' :=
            mem_eraseDupsBy_beq.2 (List.mem_map.2 ⟨p₁0, hp10, rfl⟩)
          have hmemP2' : (p₂0.1, annInstAux Φ p₂0.1.1 p₂0.2 τ₂Ann) ∈ D₂' :=
            mem_eraseDupsBy_beq.2 (List.mem_map.2 ⟨p₂0, hp20, rfl⟩)
          obtain ⟨j₁, hj₁, hej₁⟩ := List.getElem_of_mem hmemP1'
          obtain ⟨j₂, hj₂, hej₂⟩ := List.getElem_of_mem hmemP2'
          have hndD1' : (D₁'.map Prod.fst).Nodup := by
            have hsub : D₁'.Sublist (D₁.map fun p ↦ (p.1, annInstAux Φ p.1.1 p.2 τ₁Ann)) :=
              eraseDupsBy_sublist_aux
            have hm : ((D₁.map fun p ↦ (p.1, annInstAux Φ p.1.1 p.2 τ₁Ann)).map Prod.fst) =
                D₁.map Prod.fst := by rw [List.map_map]; rfl
            exact (hm ▸ hnd1).sublist (hsub.map Prod.fst)
          have hndD2' : (D₂'.map Prod.fst).Nodup := by
            have hsub : D₂'.Sublist (D₂.map fun p ↦ (p.1, annInstAux Φ p.1.1 p.2 τ₂Ann)) :=
              eraseDupsBy_sublist_aux
            have hm : ((D₂.map fun p ↦ (p.1, annInstAux Φ p.1.1 p.2 τ₂Ann)).map Prod.fst) =
                D₂.map Prod.fst := by rw [List.map_map]; rfl
            exact (hm ▸ hnd2).sublist (hsub.map Prod.fst)
          have hsf2' : annStarFreeB (D₂'[j₂]).2 = true := by
            refine List.all_eq_true.2 fun q hq ↦ ?_
            obtain ⟨e, _, _, hq2⟩ := ((hAnn2' _ (List.getElem_mem hj₂)).2 q.1 q.2).1 hq
            rw [hq2]; simp
          have hsub21' : annSubB (D₂'[j₂]).2 (D₁'[j₁]).2 = true := by
            have hndA1 : ((D₁'[j₁]).2.map Prod.fst).Nodup :=
              (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                (List.all_eq_true.1 hwfD1' _ (List.getElem_mem hj₁))).2).2
            refine List.all_eq_true.2 fun q hq ↦ ?_
            rw [beq_iff_eq, annLookup_eq_some_iff_of_nodup hndA1]
            have h1 := ((hAnn2' _ (List.getElem_mem hj₂)).2 q.1 q.2).1 hq
            rw [hej₂, hp20eq] at h1
            apply ((hAnn1' _ (List.getElem_mem hj₁)).2 q.1 q.2).2
            rw [hej₁, hp10eq]
            exact h1
          set D_raw := (removeAtIdx D₁' j₁ ++ (removeAtIdx D₂' j₂).map fun q ↦
            (q.1, annInstAux Φ q.1.1 q.2 (D₁'[j₁]).2)).eraseDupsBy (· == ·)
          have hwfDraw : irmClauseWfB Φ D_raw = true := by
            rw [irmClauseWfB_eq_true_iff]
            intro p hp
            rw [mem_eraseDupsBy_beq, List.mem_append] at hp
            rcases hp with hA | hB
            · obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hA
              exact irmClauseWfB_eq_true_iff.1 hwfD1' _ (List.getElem_mem hj)
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hB
              obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hq
              have hqwf := irmClauseWfB_eq_true_iff.1 hwfD2' _ (List.getElem_mem hj)
              have hndA1 : ((D₁'[j₁]).2.map Prod.fst).Nodup :=
                (annWfB_eq_true_iff.1
                  (irmClauseWfB_eq_true_iff.1 hwfD1' _ (List.getElem_mem hj₁)).2).2
              exact ⟨hqwf.1, annWfB_annInstAux hqwf.2 hndA1⟩
          have hstep3 : checkIRMStepB Φ (out2 ++ [(D_raw, .res idx1' idx2' j₁ j₂)]) out2.length
              (D_raw, .res idx1' idx2' j₁ j₂) = true := by
            rw [checkIRMStepB_res]
            have hlenOut2 : out2.length = out.length + 2 := by simp [out2, out1]
            have h1lt2 : idx1' < out2.length := by omega
            have h2lt2 : idx2' < out2.length := by omega
            have hget1 : (out2 ++ [(D_raw, IRMStep.res idx1' idx2' j₁ j₂)]).getD idx1'
                ([], .axiomIdx 0) = (D₁', .inst (idxOf i₁) τ₁) := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h1lt2]
              simp [out2, out1, idx1']
            have hget2 : (out2 ++ [(D_raw, IRMStep.res idx1' idx2' j₁ j₂)]).getD idx2'
                ([], .axiomIdx 0) = (D₂', .inst (idxOf i₂) τ₂) := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h2lt2]
              simp [out2, out1, idx2']
            simp only [Bool.and_eq_true, decide_eq_true_eq, hwfDraw, true_and]
            rw [hget1, hget2]; dsimp only
            rw [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂]
            have hlt1 : idx1' < out2.length := h1lt2
            have hlt2 : idx2' < out2.length := h2lt2
            have hvar : (D₁'[j₁]).1.1 = (D₂'[j₂]).1.1 := by rw [hej₁, hej₂, hp10eq, hp20eq]
            have ht1 : (D₁'[j₁]).1.2 = true := by rw [hej₁, hp10eq]
            have hf2 : (D₂'[j₂]).1.2 = false := by rw [hej₂, hp20eq]
            have hresEq : ((annStarFreeB (D₂'[j₂]).2 && annSubB (D₂'[j₂]).2 (D₁'[j₁]).2 &&
                decide (D_raw = (removeAtIdx D₁' j₁ ++ (removeAtIdx D₂' j₂).map fun q ↦
                  (q.1, annInstAux Φ q.1.1 q.2 (D₁'[j₁]).2)).eraseDupsBy (· == ·))) ||
                (annStarFreeB (D₁'[j₁]).2 && annSubB (D₁'[j₁]).2 (D₂'[j₂]).2 &&
                decide (D_raw = ((removeAtIdx D₁' j₁).map (fun q ↦
                  (q.1, annInstAux Φ q.1.1 q.2 (D₂'[j₂]).2)) ++ removeAtIdx D₂' j₂).eraseDupsBy
                  (· == ·)))) = true :=
              Eq.mpr (Bool.or_eq_true _ _) (Or.inl (Eq.mpr (Bool.and_eq_true _ _)
                ⟨Eq.mpr (Bool.and_eq_true _ _) ⟨hsf2', hsub21'⟩, by simp [D_raw]⟩))
            exact ⟨⟨⟨⟨⟨⟨⟨hlt1, hlt2⟩, hj₁⟩, hj₂⟩, hvar⟩, ht1⟩, hf2⟩, hresEq⟩
          let out3 := out2 ++ [(D_raw, .res idx1' idx2' j₁ j₂)]
          have hout3 : IsIRMDeriv Φ out3 := hout2.append_step hstep3
          have hrawAnn : ∀ p ∈ D_raw, p.1 ∈ C.eLits ∧
              ∀ u v, (u, v) ∈ p.2 ↔ ∃ e, (u, e) ∈ C.uLits ∧ Φ.Precedes u p.1.1 ∧
                v = .const (e == .neg) := by
            intro p hp
            rw [mem_eraseDupsBy_beq, List.mem_append] at hp
            rcases hp with hA | hB
            · obtain ⟨j, hj, hne, rfl⟩ := mem_removeAtIdx_iff.1 hA
              obtain ⟨hE, hAnn⟩ := hAnn1' _ (List.getElem_mem hj)
              refine ⟨?_, hAnn⟩
              rw [hCe, mem_eraseDupsBy_beq]
              refine List.mem_append_left _ (List.mem_filter.2 ⟨hE, bne_iff_ne.2 fun heq ↦ hne ?_⟩)
              have hinj := List.nodup_iff_injective_getElem.1 hndD1'
              exact congrArg Fin.val (hinj (a₁ := ⟨j, by simpa using hj⟩)
                (a₂ := ⟨j₁, by simpa using hj₁⟩) (by simpa [hej₁, hp10eq] using heq))
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hB
              obtain ⟨j, hj, hne, rfl⟩ := mem_removeAtIdx_iff.1 hq
              obtain ⟨hE, hAnn⟩ := hAnn2' _ (List.getElem_mem hj)
              refine ⟨?_, fun u v ↦ ?_⟩
              · rw [hCe, mem_eraseDupsBy_beq]
                refine List.mem_append_right _ (List.mem_filter.2 ⟨hE,
                  bne_iff_ne.2 fun heq ↦ hne ?_⟩)
                have hinj := List.nodup_iff_injective_getElem.1 hndD2'
                exact congrArg Fin.val (hinj (a₁ := ⟨j, by simpa using hj⟩)
                  (a₂ := ⟨j₂, by simpa using hj₂⟩) (by simpa [hej₂, hp20eq] using heq))
              · rw [mem_annInstAux_iff, hAnn]
                constructor
                · rintro (h | ⟨h1, _, hpr, _⟩)
                  · exact h
                  · have h1' := ((hAnn1' _ (List.getElem_mem hj₁)).2 u v).1 h1
                    exact ⟨h1'.choose, h1'.choose_spec.1, hpr, h1'.choose_spec.2.2⟩
                · exact Or.inl
          have hrawCov : ∀ l ∈ C.eLits, ∃ p ∈ D_raw, p.1 = l := by
            intro l hl
            rw [hCe, mem_eraseDupsBy_beq, List.mem_append, List.mem_filter, List.mem_filter] at hl
            rcases hl with ⟨hl1, hlne⟩ | ⟨hl2, hlne⟩
            · obtain ⟨p0, hp0, rfl⟩ := hcov1 l hl1
              let p' := (p0.1, annInstAux Φ p0.1.1 p0.2 τ₁Ann)
              have hp' : p' ∈ D₁' := mem_eraseDupsBy_beq.2 (List.mem_map.2 ⟨p0, hp0, rfl⟩)
              obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hp'
              have hne : j ≠ j₁ := by
                rintro rfl
                have : p0.1 = (piv, true) := by
                  have := congrArg Prod.fst (hej.symm.trans hej₁); exact this.trans hp10eq
                exact (bne_iff_ne.1 hlne) this
              exact ⟨p', mem_eraseDupsBy_beq.2 (List.mem_append_left _
                (mem_removeAtIdx_iff.2 ⟨j, hj, hne, hej⟩)), rfl⟩
            · obtain ⟨p0, hp0, rfl⟩ := hcov2 l hl2
              let p' := (p0.1, annInstAux Φ p0.1.1 p0.2 τ₂Ann)
              have hp' : p' ∈ D₂' := mem_eraseDupsBy_beq.2 (List.mem_map.2 ⟨p0, hp0, rfl⟩)
              obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hp'
              have hne : j ≠ j₂ := by
                rintro rfl
                have : p0.1 = (piv, false) := by
                  have := congrArg Prod.fst (hej.symm.trans hej₂); exact this.trans hp20eq
                exact (bne_iff_ne.1 hlne) this
              exact ⟨(p'.1, annInstAux Φ p'.1.1 p'.2 (D₁'[j₁]).2),
                mem_eraseDupsBy_beq.2 (List.mem_append_right _ (List.mem_map.2 ⟨p',
                  mem_removeAtIdx_iff.2 ⟨j, hj, hne, hej⟩, rfl⟩)), rfl⟩
          -- Step 3: merge duplicate existential literals (preserving exact key-value sets!)
          obtain ⟨out4, hout4, hlen4, hpre4, hnd4, hback4, hfwd4⟩ :=
            dedupFstByMerge hwf out3 hout3 (out2.length) (by simp [out3])
              (fun p hp q hq ↦ by
                have hp' : p ∈ D_raw := by simpa [out3] using hp
                obtain ⟨e, _, _, hq2⟩ := ((hrawAnn p hp').2 q.1 q.2).1 hq
                rw [hq2]; simp)
              (fun r₁ hr₁ r₂ hr₂ heq u v ↦ by
                have hr₁' : r₁ ∈ D_raw := by simpa [out3] using hr₁
                have hr₂' : r₂ ∈ D_raw := by simpa [out3] using hr₂
                rw [(hrawAnn r₁ hr₁').2, (hrawAnn r₂ hr₂').2, heq])
          have hEquiv4 : equivC C (out4[out4.length - 1]'(Nat.sub_lt (by
              have : out3.length ≤ out4.length := hlen4; simp [out3] at this; omega)
              Nat.zero_lt_one)).1 := by
            refine ⟨hnd4, fun p hp ↦ ?_, fun l hl ↦ ?_⟩
            · obtain ⟨p₀, hp₀, hpe, hps⟩ := hback4 p hp
              have hp₀' : p₀ ∈ D_raw := by simpa [out3] using hp₀
              obtain ⟨hE, hA⟩ := hrawAnn p₀ hp₀'
              exact ⟨hpe ▸ hE, fun u v ↦ (hps u v).trans (by rw [hpe]; exact hA u v)⟩
            · obtain ⟨p₀, hp₀, rfl⟩ := hrawCov l hl
              obtain ⟨p, hp, hpe⟩ := hfwd4 p₀ (by simpa [out3] using hp₀)
              exact ⟨p, hp, hpe⟩
          refine ⟨out4, fun j ↦ if j = k then out4.length - 1 else idxOf j, hout4,
            fun j hj ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · obtain ⟨hjO, hEq⟩ := hspec j hlt
            simp only [Nat.ne_of_lt hlt, ↓reduceIte]
            have hj1 : idxOf j < out1.length := by simp [out1]; omega
            have hj2 : idxOf j < out2.length := by simp [out2]; omega
            have hj3 : idxOf j < out3.length := by simp [out3]; omega
            refine ⟨hj3.trans_le hlen4, ?_⟩
            have heqEntry := hpre4 (idxOf j) hj3
            rw [heqEntry]
            simpa [out3, out2, out1, List.getElem_append_left hj2,
              List.getElem_append_left hj1, List.getElem_append_left hjO] using hEq
          · have hpos4 : 0 < out4.length := by
              have : out3.length ≤ out4.length := hlen4; simp [out3] at this; omega
            simp only [↓reduceIte, hlk]
            exact ⟨Nat.sub_lt hpos4 Nat.zero_lt_one, hEquiv4⟩
        · simp at hres
  obtain ⟨out, idxOf, hout, hspec⟩ := hprefix qls.length le_rfl
  have hlastIdx : qls.length - 1 < qls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hqne) Nat.zero_lt_one
  obtain ⟨hlastO, -, hmemLast, -⟩ := hspec (qls.length - 1) hlastIdx
  have hnil : (out[idxOf (qls.length - 1)]).1 = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun p hp ↦ ?_
    have h1 := (hmemLast p hp).1
    rw [← List.getD_eq_getElem _ _ hlastIdx, hqlast] at h1
    simp at h1
  -- Ensure the empty clause sits at the final position `out'.length - 1`
  let out' := out ++ [([], .inst (idxOf (qls.length - 1)) [])]
  have hstepLast : checkIRMStepB Φ out' out.length ([], .inst (idxOf (qls.length - 1)) []) =
      true := by
    rw [checkIRMStepB_inst]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [List.getD_eq_getElem _ _ (by simp [out']; omega), List.getElem_append_left hlastO, hnil]
    exact ⟨irmClauseWfB_nil Φ, ⟨hlastO, irmTauWfB_nil Φ⟩, rfl⟩
  refine ⟨out', checkIRMDerivB_eq_true_iff.2 ⟨hwf, by simp [out'], hout.append_step hstepLast,
    by simp [out']⟩⟩

/-! ### Cook–Reckhow proof system `irm` and naturalness -/

/-- Beyersdorff–Chew–Janota Instantiation Resolution with Merging (`IRM`) as a Cook–Reckhow QBF
refutation system. -/
@[expose]
def irm : QBFProofSystem :=
  ofCertChecker pcnfDecoder (Decoder.list irmEntryDecoder)
    (fun p ↦ checkIRMDerivB p.1 p.2) computableInPolyTime_checkIRMDerivB
    sound_checkIRMDerivB complete_irm falseEmptyPCNF_mem_FalsePCNF


end PrenexQBF
end PaperLib
