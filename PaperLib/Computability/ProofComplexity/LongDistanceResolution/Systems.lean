module

public import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Soundness
import Mathlib.Data.List.GetD

/-!
# Completeness, Simulations, and Naturalness of `Q-Res` through `LQU⁺-Res`

This module proves refutational completeness of `Q-Res` (and hence all five `LDMode` calculi),
packages `Q-Res`, `QU-Res`, `LD-Q-Res`, `LQU-Res`, and `LQU⁺-Res` as Cook–Reckhow
`QBFProofSystem`s, and establishes the canonical p-simulation hierarchy and Beame–Kautz–Sabharwal
naturalness, all under standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.ldProofSystem`: Cook–Reckhow QBF refutation system for any `LDMode`.
* `PaperLib.PrenexQBF.qRes`, `PaperLib.PrenexQBF.quRes`,
  `PaperLib.PrenexQBF.ldQRes`, `PaperLib.PrenexQBF.lquRes`,
  `PaperLib.PrenexQBF.lquPlusRes`: the five canonical reduction-based QBF proof systems.

## Main results

* `PaperLib.PrenexQBF.complete_qRes`, `PaperLib.PrenexQBF.complete_checkLDDerivB`:
  refutational completeness.
* `PaperLib.PrenexQBF.psimulates_quRes_qRes`,
  `PaperLib.PrenexQBF.psimulates_ldQRes_qRes`,
  `PaperLib.PrenexQBF.psimulates_lquRes_quRes`,
  `PaperLib.PrenexQBF.psimulates_lquRes_ldQRes`,
  `PaperLib.PrenexQBF.psimulates_lquPlusRes_lquRes`: canonical p-simulations.
* `PaperLib.PrenexQBF.isNatural_qRes`, `PaperLib.PrenexQBF.isNatural_quRes`,
  `PaperLib.PrenexQBF.isNatural_ldQRes`, `PaperLib.PrenexQBF.isNatural_lquRes`,
  `PaperLib.PrenexQBF.isNatural_lquPlusRes`: naturalness of all five calculi.

## References

* H. Kleine Büning, M. Karpinski, and A. Flögel, "Resolution for quantified Boolean formulas",
  *Information and Computation* 117(1):12–18, 1995, doi:10.1006/inco.1995.1025.
* V. Balabanov, M. Widmer, and J.-H. R. Jiang, "QBF resolution systems and their proof
  complexities", *Theory and Applications of Satisfiability Testing (SAT 2014)*, LNCS 8561,
  pp. 154–170, 2014, doi:10.1007/978-3-319-09284-3_12.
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

/-! ### Refutational completeness via `Q-Res` -/

/-- Lift a `Q-Res` refutation of `Φ.restrictVar u b` (for outermost universal `u`) to `Φ`. -/
private theorem lift_qRes_univ {Φ : PCNF} (hwf : Φ.WellFormed)
    {u : ℕ} {Z : List ℕ} {rest : List (Bool × List ℕ)}
    (hqp : Φ.qprefix = (false, u :: Z) :: rest) (b : Bool)
    {ls : List (LDClause × LDStep)} (h : checkLDDerivB .qRes (Φ.restrictVar u b) ls = true) :
    ∃ ls' : List (LDClause × LDStep), checkLDDerivB .qRes Φ ls' = true := by
  rw [checkLDDerivB_eq_true_iff] at h
  obtain ⟨hwfR, hne, hderiv, hlast⟩ := h
  set uEntry : UnivEntry := if b then .neg else .pos
  have huInU : u ∈ Φ.univVars := PCNF.mem_univVars_iff.2 ⟨u :: Z, by simp [hqp], by simp⟩
  have hExEq : (Φ.restrictVar u b).existVars = Φ.existVars := by
    rw [PCNF.restrictVar_eq_restrict, PCNF.existVars_restrict, List.filter_eq_self]
    intro x hx
    have hne' : x ≠ u := fun heq ↦ hwf.disjoint_exist_univ (heq ▸ hx) huInU
    simp [hne']
  have hUnEq : (Φ.restrictVar u b).univVars = Φ.univVars.filter (· ≠ u) := by
    rw [PCNF.restrictVar_eq_restrict, PCNF.univVars_restrict]
    congr 1; funext w; by_cases hw : w = u <;> simp [hw]
  have hprefix : ∀ (k : ℕ) (hk : k ≤ ls.length),
      ∃ out : List (LDClause × LDStep),
        IsLDDeriv .qRes Φ out ∧
        ∃ (houtLen : out.length = k),
        ∀ (i : ℕ) (hi : i < k),
          let D := (ls[i]'(hi.trans_le hk)).1
          let C := (out[i]'(houtLen ▸ hi)).1
          C.eLits = D.eLits ∧
            (C.uLits.filter fun p ↦ p.1 != u) = D.uLits ∧
            (∀ p ∈ C.uLits, p.1 = u → p.2 = uEntry) := by
    intro k hk
    induction k with
    | zero => exact ⟨[], fun _ hp ↦ by simp at hp, rfl, fun _ hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨out, houtD, houtLen, houtSpec⟩ := ih (Nat.le_of_succ_le hk)
      have hkLt : k < ls.length := hk
      have hmem : (ls[k], k) ∈ ls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkLt]
      have hs := hderiv _ hmem
      have hwfD := hderiv.clauseWfB hkLt
      set D := (ls[k]).1
      have huDnot : ∀ p ∈ D.uLits, p.1 ≠ u := by
        intro p hp heq
        have hw := (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD).2).1 p hp
        rw [hUnEq, List.mem_filter] at hw
        simp [heq] at hw
      rcases hlk : ls[k] with ⟨D₀, s⟩
      have hDeq : D₀ = D := congrArg Prod.fst hlk.symm
      subst hDeq
      rw [hlk] at hs
      cases s with
      | axiomIdx aIdx =>
        rw [checkLDStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨haLt, hAnt⟩, hDax⟩ := hs
        have hmemR : (Φ.restrictVar u b).matrix[aIdx] ∈ Φ.matrix.restrictBy
            (fun w ↦ if w = u then some b else none) := List.getElem_mem haLt
        obtain ⟨A, hA, hAunsat, hAeq⟩ := CNF.mem_restrictBy.1 hmemR
        obtain ⟨a₀, ha₀, hA0⟩ := List.getElem_of_mem hA
        have hAnotB : (u, b) ∉ A := fun hmem' ↦ hAunsat (u, b) hmem' (by simp)
        have hAnotTaut : clauseNonTautB A = true := by
          rw [clauseNonTautB_eq_true_iff]
          intro l hl hneg
          by_cases hlu : l.1 = u
          · rcases l with ⟨v, lb⟩
            dsimp only at hlu; subst hlu
            cases lb
            · cases b
              · exact hAnotB hl
              · exact hAnotB hneg
            · cases b
              · exact hAnotB hneg
              · exact hAnotB hl
          · have h1 : l ∈ (Φ.restrictVar u b).matrix[aIdx] := by
              rw [← hAeq, List.mem_filter]; exact ⟨hl, by simp [hlu]⟩
            have h2 : (l.1, !l.2) ∈ (Φ.restrictVar u b).matrix[aIdx] := by
              rw [← hAeq, List.mem_filter]; exact ⟨hneg, by simp [hlu]⟩
            rw [List.getD_eq_getElem _ _ haLt] at hAnt
            exact (clauseNonTautB_eq_true_iff _).1 hAnt l h1 h2
        set C := axiomLDClause Φ A
        have hCe : C.eLits = D.eLits := by
          rw [hDax, List.getD_eq_getElem _ _ haLt]
          dsimp only [C]
          rw [axiomLDClause_eLits, axiomLDClause_eLits, hExEq, ← hAeq, List.filter_filter]
          congr 1; refine List.filter_congr fun l _ ↦ ?_
          by_cases hle : l.1 ∈ Φ.existVars
          · have hne' : l.1 ≠ u := fun heq ↦ hwf.disjoint_exist_univ (heq ▸ hle) huInU
            simp [hle, hne']
          · simp [hle]
        have hCu : (C.uLits.filter fun p ↦ p.1 != u) = D.uLits := by
          rw [hDax, List.getD_eq_getElem _ _ haLt]
          dsimp only [C]
          rw [axiomLDClause_uLits, axiomLDClause_uLits,
            filter_eraseDupsBy_key Prod.fst (fun w ↦ w != u), hUnEq, ← hAeq]
          congr 1
          have hfm : ∀ (l : List (Literal ℕ)),
              ((l.filter fun a ↦ decide (a.1 ∈ Φ.univVars)).map fun a ↦
                (a.1, if a.2 then UnivEntry.pos else UnivEntry.neg)).filter (fun p ↦ p.1 != u) =
              (l.filter fun a ↦ decide (a.1 ∈ Φ.univVars) && (a.1 != u)).map fun a ↦
                (a.1, if a.2 then UnivEntry.pos else UnivEntry.neg) := by
            intro l; induction l with
            | nil => rfl
            | cons a t ih =>
              by_cases h1 : a.1 ∈ Φ.univVars
              · by_cases h2 : a.1 = u
                · rw [List.filter_cons, decide_eq_true h1]
                  simp only [↓reduceIte, List.map_cons, List.filter_cons, h2, bne_self_eq_false,
                    Bool.and_false, Bool.false_eq_true, ih]
                · simp only [List.filter_cons, h1, decide_true, ↓reduceIte, List.map_cons,
                    bne_iff_ne.2 h2, Bool.true_and, ih]
              · simp only [List.filter_cons, h1, decide_false, Bool.false_eq_true, ↓reduceIte,
                  Bool.false_and, ih]
          rw [hfm, List.filter_filter]; congr 1
          refine List.filter_congr fun l _ ↦ ?_
          by_cases hlu : l.1 ∈ Φ.univVars <;> by_cases heq : l.1 = u <;> simp [hlu, heq]
        have hCuVal : ∀ p ∈ C.uLits, p.1 = u → p.2 = uEntry := by
          intro p hp hpu
          have hsub := eraseDupsBy_sublist_aux (r := fun a c ↦ a.1 == c.1)
            (l := (A.filter fun l ↦ decide (l.1 ∈ Φ.univVars)).map
              fun l ↦ (l.1, if l.2 then UnivEntry.pos else UnivEntry.neg))
          obtain ⟨l, hl, hle⟩ := List.mem_map.1 (hsub.subset hp)
          rw [List.mem_filter] at hl
          have hlu : l.1 = u := (congrArg Prod.fst hle).trans hpu
          have hlb : l.2 = !b := by
            rcases l with ⟨l1, l2⟩; dsimp only at hlu ⊢; subst hlu
            cases l2 <;> cases b <;> simp_all
          dsimp only [uEntry]
          rw [← hle, hlb]
          cases b <;> rfl
        have hCwf : ldClauseWfB Φ C = true := by
          rw [ldClauseWfB_eq_true_iff]
          refine ⟨fun l hl ↦ by
            have := (List.mem_filter.1 (mem_eraseDupsBy_beq.1 hl)).2; simpa using this,
            by rw [hCe]; exact (ldClauseWfB_eq_true_iff.1 hwfD).2.1, ?_⟩
          rw [uLitsWfB_eq_true_iff]
          refine ⟨fun p hp ↦ ?_, nodup_map_eraseDupsBy_key Prod.fst _⟩
          have hsub := eraseDupsBy_sublist_aux (r := fun a c ↦ a.1 == c.1)
            (l := (A.filter fun l ↦ decide (l.1 ∈ Φ.univVars)).map
              fun l ↦ (l.1, if l.2 then UnivEntry.pos else UnivEntry.neg))
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (hsub.subset hp)
          exact of_decide_eq_true (List.mem_filter.1 hl).2
        have hstep : checkLDStepB .qRes Φ (out ++ [(C, .axiomIdx a₀)]) out.length
            (C, .axiomIdx a₀) = true := by
          rw [checkLDStepB_axiomIdx]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hCwf, true_and]
          rw [List.getD_eq_getElem _ _ ha₀, hA0]
          exact ⟨⟨ha₀, hAnotTaut⟩, rfl⟩
        refine ⟨out ++ [(C, .axiomIdx a₀)], houtD.append_step hstep, by simp [houtLen],
          fun i hi ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · simpa [List.getElem_append_left (by omega : i < out.length)] using houtSpec i hlt
        · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
            List.getElem_cons_zero]
          exact ⟨hCe, hCu, hCuVal⟩
      | univRed i v =>
        rw [checkLDStepB_univRed] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨hik, hvU⟩, hvAny⟩, hprec⟩, hDe⟩, hDu⟩⟩ := hs
        have hiOut : i < out.length := by omega
        obtain ⟨hCe1, hCu1, hCu1Val⟩ := houtSpec i hik
        set C₁ := (out[i]).1
        set C : LDClause := ⟨C₁.eLits, C₁.uLits.filter fun p ↦ p.1 != v⟩
        have hvu : v ≠ u := by
          rw [hUnEq, List.mem_filter] at hvU; simpa using hvU.2
        have hwfC1 := houtD.clauseWfB hiOut
        have hCwf : ldClauseWfB Φ C = true := by
          have hwf1 := ldClauseWfB_eq_true_iff.1 hwfC1
          have hu1 := uLitsWfB_eq_true_iff.1 hwf1.2.2
          exact ldClauseWfB_eq_true_iff.2 ⟨hwf1.1, hwf1.2.1, uLitsWfB_eq_true_iff.2
            ⟨fun p hp ↦ hu1.1 p (List.mem_of_mem_filter hp),
              hu1.2.sublist (List.filter_sublist.map Prod.fst)⟩⟩
        have hstep : checkLDStepB .qRes Φ (out ++ [(C, .univRed i v)]) out.length
            (C, .univRed i v) = true := by
          rw [checkLDStepB_univRed]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hCwf, true_and]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hiOut]
          refine ⟨⟨⟨⟨⟨hiOut, (List.mem_filter.1 (hUnEq ▸ hvU)).1⟩, ?_⟩, ?_⟩, rfl⟩, rfl⟩
          · obtain ⟨p, hp, hpv⟩ := List.any_eq_true.1 hvAny
            rw [List.getD_eq_getElem _ _ (hik.trans hkLt), ← hCu1, List.mem_filter] at hp
            exact List.any_eq_true.2 ⟨p, hp.1, hpv⟩
          · rw [List.all_eq_true]
            intro l hl
            simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, PCNF.precedesB_eq_true_iff]
            intro hpr
            have hle : l.1 ∈ Φ.existVars := (ldClauseWfB_eq_true_iff.1 hwfC1).1 l hl
            have hne' : l.1 ≠ u := fun heq ↦ hwf.disjoint_exist_univ (heq ▸ hle) huInU
            have hpr' : (Φ.restrictVar u b).Precedes v l.1 :=
              PCNF.precedes_restrict_of_opposite (by simp [hvu]) (by simp [hne'])
                (Or.inr ⟨(List.mem_filter.1 (hUnEq ▸ hvU)).1, hle⟩) hwf hpr
            have := (List.all_eq_true.1 hprec) l (by
              rw [List.getD_eq_getElem _ _ (hik.trans hkLt), ← hCe1]; exact hl)
            simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
              PCNF.precedesB_eq_true_iff] at this
            exact this hpr'
        refine ⟨out ++ [(C, .univRed i v)], houtD.append_step hstep, by simp [houtLen],
          fun j hj ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · simpa [List.getElem_append_left (by omega : j < out.length)] using houtSpec j hlt
        · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
            List.getElem_cons_zero]
          refine ⟨by rw [hDe, List.getD_eq_getElem _ _ (hik.trans hkLt)]; exact hCe1, ?_,
            fun p hp hpu ↦ hCu1Val p (List.mem_of_mem_filter hp) hpu⟩
          rw [hDu, List.getD_eq_getElem _ _ (hik.trans hkLt), ← hCu1, List.filter_filter,
            List.filter_filter]
          congr 1; funext p; exact Bool.and_comm _ _
      | res i₁ i₂ pivot =>
        rw [checkLDStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨h1k, h2k⟩, hres⟩ := hs
        have h1Out : i₁ < out.length := by omega
        have h2Out : i₂ < out.length := by omega
        obtain ⟨hCe1, hCu1, hCu1Val⟩ := houtSpec i₁ h1k
        obtain ⟨hCe2, hCu2, hCu2Val⟩ := houtSpec i₂ h2k
        set C₁ := (out[i₁]).1
        set C₂ := (out[i₂]).1
        split_ifs at hres with hpivE
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
          obtain ⟨⟨⟨⟨hp1, hp2⟩, hDe⟩, hok⟩, hDu⟩ := hres
          have hpivEΦ : pivot ∈ Φ.existVars := hExEq ▸ hpivE
          set Ce := (C₁.eLits.filter (· != (pivot, true)) ++
            C₂.eLits.filter (· != (pivot, false))).eraseDupsBy (· == ·)
          set Cu := mergeULitsResult C₁.uLits C₂.uLits
          set C : LDClause := ⟨Ce, Cu⟩
          have hCe : C.eLits = D.eLits := by
            rw [hDe, List.getD_eq_getElem _ _ (h1k.trans hkLt),
              List.getD_eq_getElem _ _ (h2k.trans hkLt), ← hCe1, ← hCe2]
          have hwfC1 := houtD.clauseWfB h1Out
          have hwfC2 := houtD.clauseWfB h2Out
          have hndC1 : (C₁.uLits.map Prod.fst).Nodup :=
            (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfC1).2).2
          have hndC2 : (C₂.uLits.map Prod.fst).Nodup :=
            (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfC2).2).2
          have hCuVal : ∀ p ∈ C.uLits, p.1 = u → p.2 = uEntry := by
            intro p hp hpu
            rcases (mem_mergeULitsResult_iff hndC1 hndC2).1 hp with
              ⟨e₁, he₁, ⟨e₂, he₂, hp2⟩ | ⟨-, hp2⟩⟩ | ⟨-, he₂⟩
            · have h1 := hCu1Val (p.1, e₁) he₁ hpu
              have h2 := hCu2Val (p.1, e₂) he₂ hpu
              dsimp only at h1 h2
              rw [hp2, h1, h2]
              dsimp only [uEntry]
              cases b <;> rfl
            · rw [hp2]; exact hCu1Val (p.1, e₁) he₁ hpu
            · exact hCu2Val p he₂ hpu
          have hCu : (C.uLits.filter fun p ↦ p.1 != u) = D.uLits := by
            rw [hDu, List.getD_eq_getElem _ _ (h1k.trans hkLt),
              List.getD_eq_getElem _ _ (h2k.trans hkLt), ← hCu1, ← hCu2]
            dsimp only [C, Cu]
            rw [mergeULitsResult_eq, mergeULitsResult_eq, List.filter_append, List.filter_map]
            congr 1
            · rw [show List.filter _ C₁.uLits = C₁.uLits.filter (fun p ↦ p.1 != u) from
                List.filter_congr fun p _ ↦ by
                  dsimp only [Function.comp_apply]
                  cases C₂.uLits.find? (fun q ↦ q.1 == p.1) <;> rfl]
              refine List.map_congr_left fun p hp ↦ ?_
              have hpne : p.1 ≠ u := bne_iff_ne.1 (List.mem_filter.1 hp).2
              have hfindEq : (C₂.uLits.filter fun q ↦ q.1 != u).find? (fun q ↦ q.1 == p.1) =
                  C₂.uLits.find? (fun q ↦ q.1 == p.1) := by
                clear hp
                induction C₂.uLits with
                | nil => rfl
                | cons q t iht =>
                  by_cases hqu : q.1 = u
                  · rw [List.filter_cons_of_neg (by simp [hqu]), List.find?_cons_of_neg
                      (by simp [hqu, Ne.symm hpne]), iht]
                  · rw [List.filter_cons_of_pos (by simp [hqu]), List.find?_cons,
                      List.find?_cons]
                    cases q.1 == p.1 <;> simp [iht]
              rw [hfindEq]
            · rw [List.filter_filter, List.filter_filter]
              refine List.filter_congr fun q _ ↦ ?_
              by_cases hqu : q.1 = u
              · simp [hqu]
              · have hanyEq : (C₁.uLits.filter fun p ↦ p.1 != u).any (fun p ↦ p.1 == q.1) =
                    C₁.uLits.any (fun p ↦ p.1 == q.1) := by
                  apply Bool.eq_iff_iff.2
                  simp only [List.any_eq_true, List.mem_filter, bne_iff_ne, beq_iff_eq]
                  constructor
                  · rintro ⟨p, ⟨hp, _⟩, hpq⟩; exact ⟨p, hp, hpq⟩
                  · rintro ⟨p, hp, hpq⟩; exact ⟨p, ⟨hp, hpq ▸ hqu⟩, hpq⟩
                rw [hanyEq, Bool.and_comm]
          have hokΦ : mergeULitsOkB false (fun w ↦ Φ.precedesB pivot w) C₁.uLits C₂.uLits =
            true := by
            rw [mergeULitsOkB_eq_true_iff] at hok ⊢
            intro p hp q hf
            have hqMem := List.mem_of_find?_eq_some hf
            have hqp : q.1 = p.1 := beq_iff_eq.1 (by simpa using List.find?_some hf)
            by_cases hpu : p.1 = u
            · have h1 := hCu1Val p hp hpu
              have h2 := hCu2Val q hqMem (hqp.trans hpu)
              rw [h1, h2]
              dsimp only [uEntry]
              cases b <;> simp
            · have hp1 : p ∈ (ls[i₁]'(h1k.trans hkLt)).1.uLits := by
                rw [← hCu1, List.mem_filter]; exact ⟨hp, bne_iff_ne.2 hpu⟩
              have hqMem' : (p.1, q.2) ∈ C₂.uLits :=
                (Prod.ext hqp.symm rfl : (p.1, q.2) = q) ▸ hqMem
              have hf' := LDClause.find?_eq_some_of_uLookup_eq_some
                ((uLookup_eq_some_iff_of_nodup (C := ⟨[], C₂.uLits.filter fun r ↦ r.1 != u⟩)
                  (hndC2.sublist (List.filter_sublist.map Prod.fst))).2
                  (List.mem_filter.2 ⟨hqMem', bne_iff_ne.2 hpu⟩))
              have hreq : (p.1, q.2) = q := Prod.ext hqp.symm rfl
              rw [hreq] at hf'
              rw [List.getD_eq_getElem _ _ (h1k.trans hkLt),
                List.getD_eq_getElem _ _ (h2k.trans hkLt), ← hCu2] at hok
              exact (hok p hp1 q hf').imp_right fun ⟨h, _⟩ ↦ by simp at h
          have hCwf : ldClauseWfB Φ C = true := by
            rw [ldClauseWfB_eq_true_iff]
            refine ⟨fun l hl ↦ by
              rw [hCe] at hl; rw [← hExEq]
              exact (ldClauseWfB_eq_true_iff.1 hwfD).1 l hl,
              by rw [hCe]; exact (ldClauseWfB_eq_true_iff.1 hwfD).2.1,
              uLitsWfB_mergeULitsResult (ldClauseWfB_eq_true_iff.1 hwfC1).2.2
                (ldClauseWfB_eq_true_iff.1 hwfC2).2.2⟩
          have hstep : checkLDStepB .qRes Φ (out ++ [(C, .res i₁ i₂ pivot)]) out.length
              (C, .res i₁ i₂ pivot) = true := by
            rw [checkLDStepB_res]; dsimp only
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h1Out,
              List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h2Out]
            simp only [Bool.and_eq_true, decide_eq_true_eq, hCwf, true_and, hpivEΦ, ↓reduceIte]
            refine ⟨⟨h1Out, h2Out⟩, ⟨⟨⟨⟨?_, ?_⟩, rfl⟩, hokΦ⟩, rfl⟩⟩
            · rw [hCe1, ← List.getD_eq_getElem _ _ (h1k.trans hkLt)]; exact hp1
            · rw [hCe2, ← List.getD_eq_getElem _ _ (h2k.trans hkLt)]; exact hp2
          refine ⟨out ++ [(C, .res i₁ i₂ pivot)], houtD.append_step hstep, by simp [houtLen],
            fun j hj ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · simpa [List.getElem_append_left (by omega : j < out.length)] using houtSpec j hlt
          · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
              List.getElem_cons_zero]
            exact ⟨hCe, hCu, hCuVal⟩
        · simp at hres
  obtain ⟨out, houtD, houtLen, houtSpec⟩ := hprefix ls.length le_rfl
  have hlastIdx : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hlastOut : ls.length - 1 < out.length := by omega
  obtain ⟨hCe, -, -⟩ := houtSpec (ls.length - 1) hlastIdx
  have hDe : (out[ls.length - 1]).1.eLits = [] := by
    rw [hCe, ← List.getD_eq_getElem _ _ hlastIdx, hlast]; rfl
  obtain ⟨ls', hls'D, hls'Ne, -, -, hls'Last⟩ := houtD.reduce_to_empty hlastOut hDe
  exact ⟨ls', checkLDDerivB_eq_true_iff.2 ⟨hwf, hls'Ne, hls'D, hls'Last⟩⟩

/-- Lift a `Q-Res` refutation of `Φ.restrictVar x b` (for outermost existential `x`) to a `Q-Res`
derivation of either `LDClause.empty` or `⟨[(x, !b)], []⟩` in `Φ`. -/
private theorem lift_qRes_exist {Φ : PCNF} (hwf : Φ.WellFormed)
    {x : ℕ} {Z : List ℕ} {rest : List (Bool × List ℕ)}
    (hqp : Φ.qprefix = (true, x :: Z) :: rest) (b : Bool)
    {ls : List (LDClause × LDStep)} (h : checkLDDerivB .qRes (Φ.restrictVar x b) ls = true) :
    ∃ out : List (LDClause × LDStep),
      IsLDDeriv .qRes Φ out ∧ out ≠ [] ∧
      ((out.getD (out.length - 1) (LDClause.empty, .axiomIdx 0)).1 = LDClause.empty ∨
        (out.getD (out.length - 1) (LDClause.empty, .axiomIdx 0)).1 = ⟨[(x, !b)], []⟩) := by
  rw [checkLDDerivB_eq_true_iff] at h
  obtain ⟨hwfR, hne, hderiv, hlast⟩ := h
  have hxInE : x ∈ Φ.existVars := PCNF.mem_existVars_iff.2 ⟨x :: Z, by simp [hqp], by simp⟩
  have hxBlock0 : Φ.blockOf x = some 0 :=
    (hwf.blockOf_eq_some_iff).2 ⟨by simp [hqp], by simp [hqp]⟩
  have hnoPrecX : ∀ u : ℕ, ¬ Φ.Precedes u x := by
    intro u hpr
    obtain ⟨i, j, hi, hj, hij⟩ := hwf.precedes_iff_blockOf.1 hpr
    rw [hxBlock0] at hj; cases hj; omega
  have hUnEq : (Φ.restrictVar x b).univVars = Φ.univVars := by
    rw [PCNF.restrictVar_eq_restrict, PCNF.univVars_restrict, List.filter_eq_self]
    intro u hu
    have hne' : u ≠ x := fun heq ↦ hwf.disjoint_exist_univ hxInE (heq ▸ hu)
    simp [hne']
  have hExEq : (Φ.restrictVar x b).existVars = Φ.existVars.filter (· ≠ x) := by
    rw [PCNF.restrictVar_eq_restrict, PCNF.existVars_restrict]
    congr 1; funext w; by_cases hw : w = x <;> simp [hw]
  have hprefix : ∀ (k : ℕ) (hk : k ≤ ls.length),
      ∃ out : List (LDClause × LDStep),
        IsLDDeriv .qRes Φ out ∧
        ∃ (houtLen : out.length = k),
        ∀ (i : ℕ) (hi : i < k),
          let D := (ls[i]'(hi.trans_le hk)).1
          let C := (out[i]'(houtLen ▸ hi)).1
          C.uLits = D.uLits ∧
            (C.eLits.filter fun l ↦ l != (x, !b)) = D.eLits ∧
            (∀ l ∈ C.eLits, l.1 = x → l.2 = !b) ∧
            C.eLits.Nodup := by
    intro k hk
    induction k with
    | zero => exact ⟨[], fun _ hp ↦ by simp at hp, rfl, fun _ hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨out, houtD, houtLen, houtSpec⟩ := ih (Nat.le_of_succ_le hk)
      have hkLt : k < ls.length := hk
      have hmem : (ls[k], k) ∈ ls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkLt]
      have hs := hderiv _ hmem
      have hwfD := hderiv.clauseWfB hkLt
      set D := (ls[k]).1
      have hxDnot : ∀ l ∈ D.eLits, l.1 ≠ x := by
        intro l hl heq
        have hw := (ldClauseWfB_eq_true_iff.1 hwfD).1 l hl
        rw [hExEq, List.mem_filter] at hw
        simp [heq] at hw
      rcases hlk : ls[k] with ⟨D₀, s⟩
      have hDeq : D₀ = D := congrArg Prod.fst hlk.symm
      subst hDeq
      rw [hlk] at hs
      cases s with
      | axiomIdx aIdx =>
        rw [checkLDStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨haLt, hAnt⟩, hDax⟩ := hs
        have hmemR : (Φ.restrictVar x b).matrix[aIdx] ∈ Φ.matrix.restrictBy
            (fun w ↦ if w = x then some b else none) := List.getElem_mem haLt
        obtain ⟨A, hA, hAunsat, hAeq⟩ := CNF.mem_restrictBy.1 hmemR
        obtain ⟨a₀, ha₀, hA0⟩ := List.getElem_of_mem hA
        have hAnotB : (x, b) ∉ A := fun hmem' ↦ hAunsat (x, b) hmem' (by simp)
        have hAnotTaut : clauseNonTautB A = true := by
          rw [clauseNonTautB_eq_true_iff]
          intro l hl hneg
          by_cases hlx : l.1 = x
          · rcases l with ⟨v, lb⟩
            dsimp only at hlx; subst hlx
            cases lb <;> cases b <;> first | exact hAnotB hl | exact hAnotB hneg
          · have h1 : l ∈ (Φ.restrictVar x b).matrix[aIdx] := by
              rw [← hAeq, List.mem_filter]; exact ⟨hl, by simp [hlx]⟩
            have h2 : (l.1, !l.2) ∈ (Φ.restrictVar x b).matrix[aIdx] := by
              rw [← hAeq, List.mem_filter]; exact ⟨hneg, by simp [hlx]⟩
            rw [List.getD_eq_getElem _ _ haLt] at hAnt
            exact (clauseNonTautB_eq_true_iff _).1 hAnt l h1 h2
        set C := axiomLDClause Φ A
        have hCu : C.uLits = D.uLits := by
          rw [hDax, List.getD_eq_getElem _ _ haLt]
          dsimp only [C]
          rw [axiomLDClause_uLits, axiomLDClause_uLits, hUnEq, ← hAeq, List.filter_filter]
          congr 1; congr 1; refine List.filter_congr fun l _ ↦ ?_
          by_cases hlu : l.1 ∈ Φ.univVars
          · have hne' : l.1 ≠ x := fun heq ↦ hwf.disjoint_exist_univ hxInE (heq ▸ hlu)
            simp [hlu, hne']
          · simp [hlu]
        have hCe : (C.eLits.filter fun l ↦ l != (x, !b)) = D.eLits := by
          rw [hDax, List.getD_eq_getElem _ _ haLt]
          dsimp only [C]
          rw [axiomLDClause_eLits, axiomLDClause_eLits]
          have hfe := filter_eraseDupsBy_key (id : Literal ℕ → Literal ℕ)
            (fun l ↦ l != (x, !b)) (l := A.filter fun l ↦ decide (l.1 ∈ Φ.existVars))
          dsimp only [id_eq] at hfe
          rw [hfe, hExEq, ← hAeq, List.filter_filter, List.filter_filter]
          congr 1; refine List.filter_congr fun l hl ↦ ?_
          by_cases hle : l.1 ∈ Φ.existVars <;> by_cases hlx : l.1 = x
          · rcases l with ⟨lv, lb⟩; dsimp only at hl hlx ⊢; subst hlx
            have hlb : lb = !b := by
              cases lb <;> cases b <;> first | rfl | exact absurd hl hAnotB
            subst hlb; simp
          · have hne' : (l != (x, !b)) = true := bne_iff_ne.2 fun heq ↦ hlx (congrArg Prod.fst heq)
            simp [hle, hlx, hne']
          · simp [hle]
          · simp [hle]
        have hCeVal : ∀ l ∈ C.eLits, l.1 = x → l.2 = !b := by
          intro l hl hlx
          dsimp only [C] at hl; rw [axiomLDClause_eLits] at hl
          have h1 := List.mem_of_mem_filter (mem_eraseDupsBy_beq.1 hl)
          rcases l with ⟨lv, lb⟩; dsimp only at h1 hlx ⊢; subst hlx
          cases lb <;> cases b <;> first | rfl | exact absurd h1 hAnotB
        have hCwf : ldClauseWfB Φ C = true := by
          rw [ldClauseWfB_eq_true_iff]
          refine ⟨fun l hl ↦ by
            have := (List.mem_filter.1 (mem_eraseDupsBy_beq.1 hl)).2; simpa using this,
            ?_, by
            rw [hCu, uLitsWfB_congr_univVars hUnEq.symm]
            exact (ldClauseWfB_eq_true_iff.1 hwfD).2.2⟩
          rw [clauseNonTautB_eq_true_iff]
          intro l hl hneg
          exact (clauseNonTautB_eq_true_iff A).1 hAnotTaut l
            (List.mem_of_mem_filter (mem_eraseDupsBy_beq.1 hl))
            (List.mem_of_mem_filter (mem_eraseDupsBy_beq.1 hneg))
        have hstep : checkLDStepB .qRes Φ (out ++ [(C, .axiomIdx a₀)]) out.length
            (C, .axiomIdx a₀) = true := by
          rw [checkLDStepB_axiomIdx]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hCwf, true_and]
          rw [List.getD_eq_getElem _ _ ha₀, hA0]
          exact ⟨⟨ha₀, hAnotTaut⟩, rfl⟩
        refine ⟨out ++ [(C, .axiomIdx a₀)], houtD.append_step hstep, by simp [houtLen],
          fun i hi ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · simpa [List.getElem_append_left (by omega : i < out.length)] using houtSpec i hlt
        · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
            List.getElem_cons_zero]
          exact ⟨hCu, hCe, hCeVal, nodup_eraseDupsBy_beq _⟩
      | univRed i v =>
        rw [checkLDStepB_univRed] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨hik, hvU⟩, hvAny⟩, hprec⟩, hDe⟩, hDu⟩⟩ := hs
        have hiOut : i < out.length := by omega
        obtain ⟨hCu1, hCe1, hCe1Val, hnd1⟩ := houtSpec i hik
        set C₁ := (out[i]).1
        set C : LDClause := ⟨C₁.eLits, C₁.uLits.filter fun p ↦ p.1 != v⟩
        have hwfC1 := houtD.clauseWfB hiOut
        have hCwf : ldClauseWfB Φ C = true := by
          have hwf1 := ldClauseWfB_eq_true_iff.1 hwfC1
          have hu1 := uLitsWfB_eq_true_iff.1 hwf1.2.2
          exact ldClauseWfB_eq_true_iff.2 ⟨hwf1.1, hwf1.2.1, uLitsWfB_eq_true_iff.2
            ⟨fun p hp ↦ hu1.1 p (List.mem_of_mem_filter hp),
              hu1.2.sublist (List.filter_sublist.map Prod.fst)⟩⟩
        have hstep : checkLDStepB .qRes Φ (out ++ [(C, .univRed i v)]) out.length
            (C, .univRed i v) = true := by
          rw [checkLDStepB_univRed]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hCwf, true_and]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hiOut]
          refine ⟨⟨⟨⟨⟨hiOut, hUnEq ▸ hvU⟩, ?_⟩, ?_⟩, rfl⟩, rfl⟩
          · rwa [hCu1, ← List.getD_eq_getElem _ _ (hik.trans hkLt)]
          · rw [List.all_eq_true]
            intro l hl
            simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, PCNF.precedesB_eq_true_iff]
            intro hpr
            by_cases hlx : l.1 = x
            · exact hnoPrecX v (hlx ▸ hpr)
            · have hle : l.1 ∈ Φ.existVars := (ldClauseWfB_eq_true_iff.1 hwfC1).1 l hl
              have hvx : v ≠ x := fun heq ↦ hwf.disjoint_exist_univ hxInE (heq ▸ (hUnEq ▸ hvU))
              have hpr' : (Φ.restrictVar x b).Precedes v l.1 :=
                PCNF.precedes_restrict_of_opposite (by simp [hvx])
                  (by simp [hlx]) (Or.inr ⟨hUnEq ▸ hvU, hle⟩) hwf hpr
              have hlD : l ∈ (ls[i]'(hik.trans hkLt)).1.eLits := by
                rw [← hCe1, List.mem_filter]
                exact ⟨hl, bne_iff_ne.2 fun heq ↦ hlx (congrArg Prod.fst heq)⟩
              have := (List.all_eq_true.1 hprec) l (by
                rw [List.getD_eq_getElem _ _ (hik.trans hkLt)]; exact hlD)
              simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
                PCNF.precedesB_eq_true_iff] at this
              exact this hpr'
        refine ⟨out ++ [(C, .univRed i v)], houtD.append_step hstep, by simp [houtLen],
          fun j hj ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · simpa [List.getElem_append_left (by omega : j < out.length)] using houtSpec j hlt
        · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
            List.getElem_cons_zero]
          refine ⟨by rw [hDu, List.getD_eq_getElem _ _ (hik.trans hkLt), ← hCu1],
            by rw [hDe, List.getD_eq_getElem _ _ (hik.trans hkLt)]; exact hCe1,
            hCe1Val, hnd1⟩
      | res i₁ i₂ pivot =>
        rw [checkLDStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨h1k, h2k⟩, hres⟩ := hs
        have h1Out : i₁ < out.length := by omega
        have h2Out : i₂ < out.length := by omega
        obtain ⟨hCu1, hCe1, hCe1Val, hnd1⟩ := houtSpec i₁ h1k
        obtain ⟨hCu2, hCe2, hCe2Val, hnd2⟩ := houtSpec i₂ h2k
        set C₁ := (out[i₁]).1
        set C₂ := (out[i₂]).1
        split_ifs at hres with hpivE
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
          obtain ⟨⟨⟨⟨hp1, hp2⟩, hDe⟩, hok⟩, hDu⟩ := hres
          have hpivEΦ : pivot ∈ Φ.existVars := (List.mem_filter.1 (hExEq ▸ hpivE)).1
          have hpivNeX : pivot ≠ x := by
            have := (List.mem_filter.1 (hExEq ▸ hpivE)).2; simpa using this
          set Ce := (C₁.eLits.filter (· != (pivot, true)) ++
            C₂.eLits.filter (· != (pivot, false))).eraseDupsBy (· == ·)
          set Cu := mergeULitsResult C₁.uLits C₂.uLits
          set C : LDClause := ⟨Ce, Cu⟩
          have hCu : C.uLits = D.uLits := by
            rw [hDu, List.getD_eq_getElem _ _ (h1k.trans hkLt),
              List.getD_eq_getElem _ _ (h2k.trans hkLt), ← hCu1, ← hCu2]
          have hCe : (C.eLits.filter fun l ↦ l != (x, !b)) = D.eLits := by
            rw [hDe, List.getD_eq_getElem _ _ (h1k.trans hkLt),
              List.getD_eq_getElem _ _ (h2k.trans hkLt), ← hCe1, ← hCe2]
            dsimp only [C, Ce]
            have hfe := filter_eraseDupsBy_key (id : Literal ℕ → Literal ℕ) (fun l ↦ l != (x, !b))
              (l := C₁.eLits.filter (· != (pivot, true)) ++ C₂.eLits.filter (· != (pivot, false)))
            dsimp only [id_eq] at hfe
            rw [hfe, List.filter_append, List.filter_filter, List.filter_filter, List.filter_filter,
              List.filter_filter]
            congr 1; congr 1
            · congr 1; funext l; exact Bool.and_comm _ _
            · congr 1; funext l; exact Bool.and_comm _ _
          have hCeVal : ∀ l ∈ C.eLits, l.1 = x → l.2 = !b := by
            intro l hl hlx
            rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_filter, List.mem_filter] at hl
            rcases hl with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hCe1Val l h1 hlx
            · exact hCe2Val l h2 hlx
          have hwfC1 := houtD.clauseWfB h1Out
          have hwfC2 := houtD.clauseWfB h2Out
          have hCwf : ldClauseWfB Φ C = true := by
            rw [ldClauseWfB_eq_true_iff]
            refine ⟨fun l hl ↦ by
              rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_filter, List.mem_filter] at hl
              rcases hl with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact (ldClauseWfB_eq_true_iff.1 hwfC1).1 l h1
              · exact (ldClauseWfB_eq_true_iff.1 hwfC2).1 l h2,
              ?_,
              uLitsWfB_mergeULitsResult (ldClauseWfB_eq_true_iff.1 hwfC1).2.2
                (ldClauseWfB_eq_true_iff.1 hwfC2).2.2⟩
            rw [clauseNonTautB_eq_true_iff]
            intro l hl hneg
            by_cases hlx : l.1 = x
            · have h1 := hCeVal l hl hlx
              have h2 := hCeVal (l.1, !l.2) hneg hlx
              rw [h1] at h2; cases b <;> cases h2
            · have hne1 : (l != (x, !b)) = true :=
              bne_iff_ne.2 fun heq ↦ hlx (congrArg Prod.fst heq)
              have hne2 : ((l.1, !l.2) != (x, !b)) = true :=
                bne_iff_ne.2 fun heq ↦ hlx (congrArg Prod.fst heq)
              have h1 : l ∈ D.eLits := by rw [← hCe, List.mem_filter]; exact ⟨hl, hne1⟩
              have h2 : (l.1, !l.2) ∈ D.eLits := by rw [← hCe, List.mem_filter]; exact ⟨hneg, hne2⟩
              exact (clauseNonTautB_eq_true_iff D.eLits).1
                (ldClauseWfB_eq_true_iff.1 hwfD).2.1 l h1 h2
          have hstep : checkLDStepB .qRes Φ (out ++ [(C, .res i₁ i₂ pivot)]) out.length
              (C, .res i₁ i₂ pivot) = true := by
            rw [checkLDStepB_res]; dsimp only
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h1Out,
              List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h2Out]
            simp only [Bool.and_eq_true, decide_eq_true_eq, hCwf, true_and, hpivEΦ, ↓reduceIte]
            refine ⟨⟨h1Out, h2Out⟩, ⟨⟨⟨⟨?_, ?_⟩, rfl⟩, ?_⟩, rfl⟩⟩
            · rw [List.getD_eq_getElem _ _ (h1k.trans hkLt), ← hCe1, List.mem_filter] at hp1
              exact hp1.1
            · rw [List.getD_eq_getElem _ _ (h2k.trans hkLt), ← hCe2, List.mem_filter] at hp2
              exact hp2.1
            · rw [hCu1, hCu2, ← List.getD_eq_getElem _ _ (h1k.trans hkLt),
                ← List.getD_eq_getElem _ _ (h2k.trans hkLt)]
              exact hok
          refine ⟨out ++ [(C, .res i₁ i₂ pivot)], houtD.append_step hstep, by simp [houtLen],
            fun j hj ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · simpa [List.getElem_append_left (by omega : j < out.length)] using houtSpec j hlt
          · simp only [List.getElem_append_right houtLen.le, houtLen, Nat.sub_self,
              List.getElem_cons_zero]
            exact ⟨hCu, hCe, hCeVal, nodup_eraseDupsBy_beq _⟩
        · simp at hres
  obtain ⟨out, houtD, houtLen, houtSpec⟩ := hprefix ls.length le_rfl
  have hlastIdx : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hlastOut : ls.length - 1 < out.length := by omega
  obtain ⟨hCu, hCe, hCeVal, hnd⟩ := houtSpec (ls.length - 1) hlastIdx
  have hDu : (out[ls.length - 1]).1.uLits = [] := by
    rw [hCu, ← List.getD_eq_getElem _ _ hlastIdx, hlast]; rfl
  have hDeFilt : ((out[ls.length - 1]).1.eLits.filter fun l ↦ l != (x, !b)) = [] := by
    rw [hCe, ← List.getD_eq_getElem _ _ hlastIdx, hlast]; rfl
  have hallEq : ∀ l ∈ (out[ls.length - 1]).1.eLits, l = (x, !b) := by
    intro l hl
    by_contra hne'
    have hmem' : l ∈ (out[ls.length - 1]).1.eLits.filter fun l ↦ l != (x, !b) :=
      List.mem_filter.2 ⟨hl, bne_iff_ne.2 hne'⟩
    rw [hDeFilt] at hmem'; simp at hmem'
  refine ⟨out, houtD,
    by intro hn; rw [hn] at houtLen; exact hne (List.eq_nil_of_length_eq_zero houtLen.symm), ?_⟩
  rw [houtLen, List.getD_eq_getElem _ _ hlastOut]
  rcases he : (out[ls.length - 1]).1.eLits with _ | ⟨l, rest⟩
  · left; exact LDClause.ext he hDu
  · right
    have hlEq : l = (x, !b) := hallEq l (by simp [he])
    have hrestNil : rest = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun l' hl' ↦ ?_
      have hnd' : (l :: rest).Nodup := he ▸ hnd
      rw [List.nodup_cons] at hnd'
      exact hnd'.1 ((hallEq l' (by simp [he, hl'])).trans hlEq.symm ▸ hl')
    subst hlEq hrestNil
    exact LDClause.ext he hDu

/-- Refutational completeness of `Q-Res` on `FalsePCNF`. -/
theorem complete_qRes (Φ : PCNF) (hΦ : Φ ∈ FalsePCNF) :
    ∃ ls : List (LDClause × LDStep), checkLDDerivB .qRes Φ ls = true := by
  obtain ⟨hwf, hf⟩ := hΦ
  suffices ∀ (n : ℕ) (Ψ : PCNF), Ψ.vars.length = n → Ψ.WellFormed → Ψ.IsFalse →
      ∃ ls, checkLDDerivB .qRes Ψ ls = true from
    this Φ.vars.length Φ rfl hwf hf
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Ψ hlen hwfΨ hfΨ
    rcases hqp : Ψ.qprefix with _ | ⟨⟨q, Z⟩, rest⟩
    · -- Base case: empty prefix; matrix contains `[]`.
      rw [PCNF.isFalse_iff_eval_false_of_qprefix_nil hqp, Bool.eq_false_iff, ne_eq,
        CNF.eval_eq_true_iff] at hfΨ
      push Not at hfΨ
      obtain ⟨A, hA, hAfalse⟩ := hfΨ
      have hAnil : A = [] := by
        refine List.eq_nil_iff_forall_not_mem.2 fun l hl ↦ ?_
        have := hwfΨ.2.2.2 l.1 (CNF.mem_vars.2 ⟨A, hA, l.2, hl⟩)
        rw [PCNF.vars_eq_nil_of_qprefix_nil hqp] at this; simp at this
      subst hAnil
      obtain ⟨aIdx, haLt, haEq⟩ := List.getElem_of_mem hA
      refine ⟨[(LDClause.empty, .axiomIdx aIdx)], ?_⟩
      rw [checkLDDerivB_eq_true_iff]
      refine ⟨hwfΨ, by simp, fun p hp ↦ ?_, rfl⟩
      simp only [List.zipIdx_singleton, List.mem_singleton] at hp
      subst hp
      rw [checkLDStepB_axiomIdx]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem _ _ haLt, haEq]
      exact ⟨ldClauseWfB_empty _, ⟨haLt, clauseNonTautB_nil⟩, (axiomLDClause_nil _).symm⟩
    · have hZne : Z ≠ [] := hwfΨ.2.1 (q, Z) (by simp [hqp])
      rcases hZ : Z with _ | ⟨v, Z'⟩
      · exact absurd hZ hZne
      · subst hZ
        have hlenDrop : ∀ b : Bool, (Ψ.restrictVar v b).vars.length < n := by
          intro b
          rw [← hlen, PCNF.restrictVar_eq_restrict, PCNF.vars_restrict]
          have hvMem : v ∈ Ψ.vars := PCNF.mem_vars_iff.2 ⟨(q, v :: Z'), by simp [hqp], by simp⟩
          have hfilt : ∀ (l : List ℕ), v ∈ l →
              (l.filter fun w ↦ (if w = v then some b else none).isNone).length < l.length := by
            intro l
            induction l with
            | nil => intro h; simp at h
            | cons a t ih =>
              intro hm
              by_cases hav : a = v
              · subst hav
                have hle :=
                  List.length_filter_le (fun w ↦ (if w = a then some b else none).isNone) t
                simp only [List.filter_cons, ↓reduceIte, Option.isNone_some, Bool.false_eq_true,
                  List.length_cons]
                omega
              · rcases List.mem_cons.1 hm with rfl | ht
                · exact absurd rfl hav
                · have := ih ht
                  simp only [List.filter_cons, hav, ↓reduceIte, Option.isNone_none,
                    List.length_cons]
                  omega
          exact hfilt Ψ.vars hvMem
        cases q
        · obtain ⟨b, hb⟩ := (PCNF.isFalse_head_univ_iff hwfΨ hqp).1 hfΨ
          obtain ⟨ls, hls⟩ := ih _ (hlenDrop b) _ rfl (hwfΨ.restrict _) hb
          exact lift_qRes_univ hwfΨ hqp b hls
        · have hρ : ∀ b : Bool, Ψ.IsExistRestriction (fun w ↦ if w = v then some b else none) :=
            fun b w hw ↦ by
              by_cases hwv : w = v
              · subst w; exact PCNF.mem_existVars_iff.2 ⟨v :: Z', by simp [hqp], by simp⟩
              · simp [hwv] at hw
          obtain ⟨ls0, hls0⟩ := ih _ (hlenDrop false) _ rfl (hwfΨ.restrict _)
            (hfΨ.restrict hwfΨ (hρ false))
          obtain ⟨ls1, hls1⟩ := ih _ (hlenDrop true) _ rfl (hwfΨ.restrict _)
            (hfΨ.restrict hwfΨ (hρ true))
          obtain ⟨out0, hout0D, hout0Ne, h0⟩ := lift_qRes_exist hwfΨ hqp false hls0
          obtain ⟨out1, hout1D, hout1Ne, h1⟩ := lift_qRes_exist hwfΨ hqp true hls1
          rcases h0 with h0 | h0
          · exact ⟨out0, checkLDDerivB_eq_true_iff.2 ⟨hwfΨ, hout0Ne, hout0D, h0⟩⟩
          · rcases h1 with h1 | h1
            · exact ⟨out1, checkLDDerivB_eq_true_iff.2 ⟨hwfΨ, hout1Ne, hout1D, h1⟩⟩
            · -- Shift `out1` indices by `out0.length` and append a single resolution on `v`!
              let shiftStep (off : ℕ) : LDStep → LDStep
                | .axiomIdx a => .axiomIdx a
                | .univRed i u => .univRed (i + off) u
                | .res i₁ i₂ p => .res (i₁ + off) (i₂ + off) p
              let out1S := out1.map fun e ↦ (e.1, shiftStep out0.length e.2)
              have hcomb : IsLDDeriv .qRes Ψ (out0 ++ out1S) := by
                intro p hp
                rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
                obtain ⟨hi, hpi⟩ := hp
                by_cases hlt : p.2 < out0.length
                · have hpe : p.1 = out0[p.2] := by
                    rw [List.getElem_append_left hlt] at hpi; exact hpi.symm
                  have h0m := hout0D (out0[p.2], p.2)
                    (by rw [List.mem_zipIdx_iff_getElem?,
                      List.getElem?_eq_getElem hlt])
                  rw [hpe]
                  rcases h0e : out0[p.2] with ⟨C, s⟩
                  rw [h0e] at h0m
                  cases s with
                  | axiomIdx _ => exact h0m
                  | univRed j u =>
                    rw [checkLDStepB_univRed] at h0m ⊢
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0m ⊢
                    have hj : j < out0.length := h0m.2.1.1.1.1.1.trans hlt
                    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj,
                      ← List.getD_eq_getElem _ _ hj]
                    exact h0m
                  | res i₁ i₂ piv =>
                    rw [checkLDStepB_res] at h0m ⊢
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0m ⊢
                    have hj1 : i₁ < out0.length := h0m.2.1.1.trans hlt
                    have hj2 : i₂ < out0.length := h0m.2.1.2.trans hlt
                    rw [List.getD_eq_getElem (out0 ++ out1S) _ (n := i₁)
                        (by rw [List.length_append]; omega),
                      List.getElem_append_left hj1,
                      List.getD_eq_getElem (out0 ++ out1S) _ (n := i₂)
                        (by rw [List.length_append]; omega),
                      List.getElem_append_left hj2,
                      ← List.getD_eq_getElem _ _ hj1, ← List.getD_eq_getElem _ _ hj2]
                    exact h0m
                · push Not at hlt
                  set idx1 := p.2 - out0.length
                  have hidx1 : idx1 < out1.length := by
                    simp only [List.length_append, List.length_map, out1S] at hi; omega
                  have hpe : p.1 = (out1[idx1].1, shiftStep out0.length out1[idx1].2) := by
                    rw [List.getElem_append_right hlt] at hpi
                    simpa [out1S] using hpi.symm
                  have h1m := hout1D (out1[idx1], idx1)
                    (by rw [List.mem_zipIdx_iff_getElem?,
                      List.getElem?_eq_getElem hidx1])
                  rw [hpe]
                  rcases h1e : out1[idx1] with ⟨C, s⟩
                  rw [h1e] at h1m
                  cases s with
                  | axiomIdx _ => exact h1m
                  | univRed j u =>
                    rw [checkLDStepB_univRed] at h1m ⊢
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1m ⊢
                    have hj : j < out1.length := h1m.2.1.1.1.1.1.trans hidx1
                    rw [List.getD_eq_getElem (out0 ++ out1S) _ (by simp [out1S]; omega),
                      List.getElem_append_right (by omega)]
                    simp only [out1S, Nat.add_sub_cancel, List.getElem_map]
                    rw [← List.getD_eq_getElem _ _ hj]
                    exact ⟨h1m.1, ⟨⟨⟨⟨⟨by omega, h1m.2.1.1.1.1.2⟩, h1m.2.1.1.1.2⟩, h1m.2.1.1.2⟩,
                      h1m.2.1.2⟩, h1m.2.2⟩⟩
                  | res i₁ i₂ piv =>
                    rw [checkLDStepB_res] at h1m ⊢
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1m ⊢
                    have hj1 : i₁ < out1.length := h1m.2.1.1.trans hidx1
                    have hj2 : i₂ < out1.length := h1m.2.1.2.trans hidx1
                    rw [List.getD_eq_getElem (out0 ++ out1S) _ (n := i₁ + out0.length)
                        (by simp [out1S]; omega),
                      List.getElem_append_right (by omega),
                      List.getD_eq_getElem (out0 ++ out1S) _ (n := i₂ + out0.length)
                        (by simp [out1S]; omega),
                      List.getElem_append_right (by omega)]
                    simp only [out1S, Nat.add_sub_cancel, List.getElem_map]
                    rw [← List.getD_eq_getElem _ _ hj1, ← List.getD_eq_getElem _ _ hj2]
                    exact ⟨h1m.1, ⟨by omega, by omega⟩, h1m.2.2⟩
              set j0 := out0.length - 1
              set j1 := out0.length + (out1.length - 1)
              have hj0 : j0 < out0.length :=
                Nat.sub_lt (List.length_pos_of_ne_nil hout0Ne) Nat.zero_lt_one
              have hj1 : out1.length - 1 < out1.length :=
                Nat.sub_lt (List.length_pos_of_ne_nil hout1Ne) Nat.zero_lt_one
              set lsF : List (LDClause × LDStep) :=
                (out0 ++ out1S) ++ [(LDClause.empty, LDStep.res j0 j1 v)]
              have hstep : checkLDStepB .qRes Ψ lsF (out0 ++ out1S).length
                  (LDClause.empty, LDStep.res j0 j1 v) = true := by
                have hvE : v ∈ Ψ.existVars :=
                  PCNF.mem_existVars_iff.2 ⟨v :: Z', by simp [hqp], by simp⟩
                rw [checkLDStepB_res]
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨ldClauseWfB_empty _, ?_⟩
                rw [List.getD_eq_getElem lsF _ (n := j0) (by simp [lsF, out1S]; omega),
                  List.getElem_append_left (by simp [out1S]; omega),
                  List.getElem_append_left hj0,
                  List.getD_eq_getElem lsF _ (n := j1) (by simp [lsF, out1S]; omega),
                  List.getElem_append_left (by simp [out1S]; omega),
                  List.getElem_append_right (by omega),
                  ← List.getD_eq_getElem _ _ hj0, h0]
                simp only [j1, out1S, Nat.add_sub_cancel_left, List.getElem_map]
                rw [← List.getD_eq_getElem _ _ hj1, h1]
                simp only [hvE, ↓reduceIte]
                simp [j0, mergeULitsOkB_nil_left, mergeULitsResult_nil_left]
                omega
              refine ⟨lsF,
                checkLDDerivB_eq_true_iff.2 ⟨hwfΨ, by simp [lsF], hcomb.append_step hstep,
                  by simp [lsF]⟩⟩

/-- Refutational completeness of every `LDMode` calculus on `FalsePCNF`. -/
theorem complete_checkLDDerivB (mode : LDMode) (Φ : PCNF) (hΦ : Φ ∈ FalsePCNF) :
    ∃ ls : List (LDClause × LDStep), checkLDDerivB mode Φ ls = true := by
  obtain ⟨ls, hls⟩ := complete_qRes Φ hΦ
  exact ⟨ls, checkLDDerivB_mono (by simp) (by simp) (by simp) hls⟩

/-! ### Cook–Reckhow proof systems, p-simulations, and naturalness -/

/-- The Cook–Reckhow QBF refutation system corresponding to `mode : LDMode`. -/
@[expose]
def ldProofSystem (mode : LDMode) : QBFProofSystem :=
  ofCertChecker pcnfDecoder (Decoder.list ldEntryDecoder)
    (fun p ↦ checkLDDerivB mode p.1 p.2) (computableInPolyTime_checkLDDerivB mode)
    (sound_checkLDDerivB mode) (complete_checkLDDerivB mode) falseEmptyPCNF_mem_FalsePCNF

/-- Kleine Büning–Karpinski–Flögel `Q-Res` as a Cook–Reckhow QBF proof system. -/
@[expose]
def qRes : QBFProofSystem := ldProofSystem .qRes

/-- `qRes` equals `ldProofSystem .qRes`. -/
@[simp] theorem qRes_eq : qRes = ldProofSystem .qRes := rfl

/-- Van Gelder `QU-Res` as a Cook–Reckhow QBF proof system. -/
@[expose]
def quRes : QBFProofSystem := ldProofSystem .quRes

/-- `quRes` equals `ldProofSystem .quRes`. -/
@[simp] theorem quRes_eq : quRes = ldProofSystem .quRes := rfl

/-- Balabanov–Jiang `LD-Q-Res` as a Cook–Reckhow QBF proof system. -/
@[expose]
def ldQRes : QBFProofSystem := ldProofSystem .ldQRes

/-- `ldQRes` equals `ldProofSystem .ldQRes`. -/
@[simp] theorem ldQRes_eq : ldQRes = ldProofSystem .ldQRes := rfl

/-- Balabanov–Widmer–Jiang `LQU-Res` as a Cook–Reckhow QBF proof system. -/
@[expose]
def lquRes : QBFProofSystem := ldProofSystem .lquRes

/-- `lquRes` equals `ldProofSystem .lquRes`. -/
@[simp] theorem lquRes_eq : lquRes = ldProofSystem .lquRes := rfl

/-- Balabanov–Widmer–Jiang `LQU⁺-Res` as a Cook–Reckhow QBF proof system. -/
@[expose]
def lquPlusRes : QBFProofSystem := ldProofSystem .lquPlusRes

/-- `lquPlusRes` equals `ldProofSystem .lquPlusRes`. -/
@[simp] theorem lquPlusRes_eq : lquPlusRes = ldProofSystem .lquPlusRes := rfl

/-- `QU-Res` p-simulates `Q-Res`. -/
theorem psimulates_quRes_qRes : quRes.PSimulates qRes :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list ldEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ checkLDDerivB_mono (by simp) (by simp) (by simp) h

/-- `LD-Q-Res` p-simulates `Q-Res`. -/
theorem psimulates_ldQRes_qRes : ldQRes.PSimulates qRes :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list ldEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ checkLDDerivB_mono (by simp) (by simp) (by simp) h

/-- `LQU-Res` p-simulates `QU-Res`. -/
theorem psimulates_lquRes_quRes : lquRes.PSimulates quRes :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list ldEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ checkLDDerivB_mono (by simp) (by simp) (by simp) h

/-- `LQU-Res` p-simulates `LD-Q-Res`. -/
theorem psimulates_lquRes_ldQRes : lquRes.PSimulates ldQRes :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list ldEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ checkLDDerivB_mono (by simp) (by simp) (by simp) h

/-- `LQU⁺-Res` p-simulates `LQU-Res`. -/
theorem psimulates_lquPlusRes_lquRes : lquPlusRes.PSimulates lquRes :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list ldEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ checkLDDerivB_mono (by simp) (by simp) (by simp) h

/-- Every reduction-based calculus `ldProofSystem mode` is closed under existential restrictions
(hence natural). -/
theorem isNatural_ldProofSystem (mode : LDMode) : IsNatural (ldProofSystem mode) :=
  closedUnderRestrictions_ofCertChecker (Decoder.list ldEntryDecoder) _ _ _ _
    (exists_restrict_ldDeriv_poly mode)

/-- `Q-Res` is natural (closed under existential restrictions). -/
theorem isNatural_qRes : IsNatural qRes := isNatural_ldProofSystem .qRes

/-- `QU-Res` is natural (closed under existential restrictions). -/
theorem isNatural_quRes : IsNatural quRes := isNatural_ldProofSystem .quRes

/-- `LD-Q-Res` is natural (closed under existential restrictions). -/
theorem isNatural_ldQRes : IsNatural ldQRes := isNatural_ldProofSystem .ldQRes

/-- `LQU-Res` is natural (closed under existential restrictions). -/
theorem isNatural_lquRes : IsNatural lquRes := isNatural_ldProofSystem .lquRes

/-- `LQU⁺-Res` is natural (closed under existential restrictions). -/
theorem isNatural_lquPlusRes : IsNatural lquPlusRes := isNatural_ldProofSystem .lquPlusRes

end PrenexQBF
end PaperLib
