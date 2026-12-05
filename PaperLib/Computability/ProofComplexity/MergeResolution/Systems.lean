module

public import PaperLib.Computability.ProofComplexity.MergeResolution.Completeness
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Data.List.GetD

/-!
# Merge Resolution Proof Systems, P-Simulations, and Propositional Projection

This module packages `M-Res`, `M-ResW_∃`, `M-ResW_∀`, `M-ResW_{∃∀}`, `Reg-M-Res`, and
`Reg-M-ResW_∀` as Cook–Reckhow QBF refutation systems, establishes their canonical p-simulations,
and proves the line-preserving propositional projection from `M-ResW_{∃∀}` to propositional
resolution (`CNF.RefutableInSize`), all under standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.mResProofSystem`, `PaperLib.PrenexQBF.regMResProofSystem`:
  Cook–Reckhow QBF refutation systems for general and regular Merge Resolution under any `MResMode`.
* `PaperLib.PrenexQBF.mRes`, `PaperLib.PrenexQBF.mResWE`,
  `PaperLib.PrenexQBF.mResWU`, `PaperLib.PrenexQBF.mResWEU`,
  `PaperLib.PrenexQBF.regMRes`, `PaperLib.PrenexQBF.regMResWU`:
  the six Merge Resolution proof systems.

## Main results

* `PaperLib.PrenexQBF.psimulates_mResWE_mRes`,
  `PaperLib.PrenexQBF.psimulates_mResWU_mRes`,
  `PaperLib.PrenexQBF.psimulates_mResWEU_mResWE`,
  `PaperLib.PrenexQBF.psimulates_mResWEU_mResWU`,
  `PaperLib.PrenexQBF.psimulates_regMResWU_regMRes`,
  `PaperLib.PrenexQBF.psimulates_mRes_regMRes`,
  `PaperLib.PrenexQBF.psimulates_mResWU_regMResWU`: canonical p-simulations.
* `PaperLib.PrenexQBF.refutableInSize_of_checkMResDerivB_univVars_nil`: on purely
  existential formulas (`Φ.univVars = []`), `M-ResW_{∃∀}` projects line-for-line to propositional
  resolution (`CNF.RefutableInSize`).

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

/-! ### Cook–Reckhow proof systems and canonical p-simulations -/

/-- The Cook–Reckhow QBF refutation system for Merge Resolution under `mode`. -/
@[expose]
def mResProofSystem (mode : MResMode) : QBFProofSystem :=
  ofCertChecker pcnfDecoder (Decoder.list mresEntryDecoder)
    (fun p ↦ checkMResDerivB mode p.1 p.2) (computableInPolyTime_checkMResDerivB mode)
    (sound_checkMResDerivB mode) (complete_checkMResDerivB mode) falseEmptyPCNF_mem_FalsePCNF

/-- The Cook–Reckhow QBF refutation system for regular Merge Resolution under `mode`. -/
@[expose]
def regMResProofSystem (mode : MResMode) : QBFProofSystem :=
  ofCertChecker pcnfDecoder (Decoder.list mresEntryDecoder)
    (fun p ↦ checkMResRegularB mode p.1 p.2) (computableInPolyTime_checkMResRegularB mode)
    (sound_checkMResRegularB mode) (complete_checkMResRegularB mode) falseEmptyPCNF_mem_FalsePCNF

/-- Base Merge Resolution (`M-Res`) as a Cook–Reckhow QBF proof system. -/
@[expose]
def mRes : QBFProofSystem := mResProofSystem .base

/-- Merge Resolution with existential clause weakening (`M-ResW_∃`). -/
@[expose]
def mResWE : QBFProofSystem := mResProofSystem .existWeak

/-- Merge Resolution with universal strategy weakening (`M-ResW_∀`). -/
@[expose]
def mResWU : QBFProofSystem := mResProofSystem .univWeak

/-- Merge Resolution with both existential and strategy weakening (`M-ResW_{∃∀}`). -/
@[expose]
def mResWEU : QBFProofSystem := mResProofSystem .bothWeak

/-- Regular Merge Resolution (`Reg-M-Res`). -/
@[expose]
def regMRes : QBFProofSystem := regMResProofSystem .base

/-- Regular Merge Resolution with strategy weakening (`Reg-M-ResW_∀`). -/
@[expose]
def regMResWU : QBFProofSystem := regMResProofSystem .univWeak

/-- `mResProofSystem .base` is `mRes`. -/
@[simp] theorem mResProofSystem_base : mResProofSystem .base = mRes := rfl

/-- `mResProofSystem .existWeak` is `mResWE`. -/
@[simp] theorem mResProofSystem_existWeak : mResProofSystem .existWeak = mResWE := rfl

/-- `mResProofSystem .univWeak` is `mResWU`. -/
@[simp] theorem mResProofSystem_univWeak : mResProofSystem .univWeak = mResWU := rfl

/-- `mResProofSystem .bothWeak` is `mResWEU`. -/
@[simp] theorem mResProofSystem_bothWeak : mResProofSystem .bothWeak = mResWEU := rfl

/-- `regMResProofSystem .base` is `regMRes`. -/
@[simp] theorem regMResProofSystem_base : regMResProofSystem .base = regMRes := rfl

/-- `regMResProofSystem .univWeak` is `regMResWU`. -/
@[simp] theorem regMResProofSystem_univWeak : regMResProofSystem .univWeak = regMResWU := rfl

/-- `M-ResW_∃` p-simulates `M-Res`. -/
theorem psimulates_mResWE_mRes : mResWE.PSimulates mRes :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list mresEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ checkMResDerivB_mono (by simp) (by simp) h

/-- `M-ResW_∀` p-simulates `M-Res`. -/
theorem psimulates_mResWU_mRes : mResWU.PSimulates mRes :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list mresEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ checkMResDerivB_mono (by simp) (by simp) h

/-- `M-ResW_{∃∀}` p-simulates `M-ResW_∃`. -/
theorem psimulates_mResWEU_mResWE : mResWEU.PSimulates mResWE :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list mresEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ checkMResDerivB_mono (by simp) (by simp) h

/-- `M-ResW_{∃∀}` p-simulates `M-ResW_∀`. -/
theorem psimulates_mResWEU_mResWU : mResWEU.PSimulates mResWU :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list mresEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ checkMResDerivB_mono (by simp) (by simp) h

/-- `Reg-M-ResW_∀` p-simulates `Reg-M-Res`. -/
theorem psimulates_regMResWU_regMRes : regMResWU.PSimulates regMRes :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list mresEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ by
      obtain ⟨hd, hreg⟩ := checkMResRegularB_eq_true_iff.1 h
      exact checkMResRegularB_eq_true_iff.2 ⟨checkMResDerivB_mono (by simp) (by simp) hd, hreg⟩

/-- `M-Res` p-simulates `Reg-M-Res`. -/
theorem psimulates_mRes_regMRes : mRes.PSimulates regMRes :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list mresEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ (Eq.mp (Bool.and_eq_true _ _) h).1

/-- `M-ResW_∀` p-simulates `Reg-M-ResW_∀`. -/
theorem psimulates_mResWU_regMResWU : mResWU.PSimulates regMResWU :=
  psimulates_ofCertChecker_of_imp pcnfDecoder (Decoder.list mresEntryDecoder) _ _ _ _ _ _ _ _ _
    fun _ _ h ↦ (Eq.mp (Bool.and_eq_true _ _) h).1

/-! ### Propositional projection (`Φ.univVars = []`) -/

private theorem mem_eraseDupsBy_beq {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    a ∈ l.eraseDupsBy (· == ·) ↔ a ∈ l := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons x t =>
      simp only [List.eraseDupsBy_cons, List.mem_cons]
      have hsub : (t.filter fun b ↦ decide ((b == x) = false)).length < n :=
        Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by simp [← hn])
      rw [ih _ hsub rfl, List.mem_filter]
      by_cases hax : a = x
      · subst hax; simp
      · simp [hax]

/-- On purely existential formulas (`Φ.univVars = []`), any `M-ResW_{∃∀}` refutation of `ls.length`
lines projects to a propositional resolution refutation (`CNF.RefutableInSize`) of at most
`ls.length` lines, via standard subsumption elimination of clause weakening. -/
theorem refutableInSize_of_checkMResDerivB_univVars_nil {mode : MResMode} {Φ : PCNF}
    (hU : Φ.univVars = []) {ls : List (MResLine × MResStep)}
    (h : checkMResDerivB mode Φ ls = true) :
    Φ.matrix.RefutableInSize ls.length := by
  rw [checkMResDerivB_eq_true_iff] at h
  obtain ⟨hwf, hne, hderiv, hlast⟩ := h
  have hprefix : ∀ (k : ℕ) (hk : k ≤ ls.length),
      ∃ (P : List (Clause ℕ)) (D : ℕ → Clause ℕ),
        Φ.matrix.IsProof P ∧ P.length ≤ k ∧
        ∀ (i : ℕ) (hi : i < k), D i ∈ P ∧ ∀ l ∈ D i, l ∈ (ls[i]'(hi.trans_le hk)).1.1
    := by
    intro k hk
    induction k with
    | zero => exact ⟨[], fun _ ↦ [], .nil, le_rfl, fun _ hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨P, D, hP, hPlen, hD⟩ := ih (Nat.le_of_succ_le hk)
      have hkLt : k < ls.length := hk
      have hmem : (ls[k], k) ∈ ls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkLt]
      have hs := hderiv _ hmem
      rcases hlk : ls[k] with ⟨L, step⟩
      rw [hlk] at hs
      cases step with
      | axiomIdx aIdx =>
        rw [checkMResStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨haLt, _⟩, hLeq⟩ := hs
        set A := Φ.matrix[aIdx]
        rw [List.getD_eq_getElem _ _ haLt] at hLeq
        refine ⟨A :: P, fun i ↦ if i = k then A else D i, hP.mem (List.getElem_mem haLt),
          by simp; omega, fun i hi ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · simp only [Nat.ne_of_lt hlt, ↓reduceIte]
          exact ⟨List.mem_cons_of_mem _ (hD i hlt).1, (hD i hlt).2⟩
        · simp only [↓reduceIte, hlk, List.mem_cons, true_or, true_and]
          intro l hl
          have hlv := hwf.2.2.2 l.1 (CNF.mem_vars.2 ⟨A, List.getElem_mem haLt, l.2, hl⟩)
          have hlE : l.1 ∈ Φ.existVars := by
            rcases PCNF.mem_vars_iff_exist_or_univ.1 hlv with hE | hU'
            · exact hE
            · rw [hU] at hU'; simp at hU'
          rw [hLeq, axiomMResLine_fst]
          exact mem_eraseDupsBy_beq.2 (List.mem_filter.2 ⟨hl, decide_eq_true hlE⟩)
      | res i₁ i₂ piv =>
        rw [checkMResStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨⟨h1k, h2k⟩, _⟩, _⟩, _⟩, hCeq⟩, _⟩⟩ := hs
        rw [List.getD_eq_getElem _ _ (h1k.trans hkLt), List.getD_eq_getElem _ _ (h2k.trans hkLt)]
          at hCeq
        obtain ⟨hD1P, hD1sub⟩ := hD i₁ h1k
        obtain ⟨hD2P, hD2sub⟩ := hD i₂ h2k
        by_cases hp1 : (piv, true) ∈ D i₁
        · by_cases hp2 : (piv, false) ∈ D i₂
          · let R := (D i₁).resolvent (D i₂) piv
            refine ⟨R :: P, fun i ↦ if i = k then R else D i,
              hP.resolvent piv hD1P hD2P hp1 hp2, by simp; omega, fun i hi ↦ ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
            · simp only [Nat.ne_of_lt hlt, ↓reduceIte]
              exact ⟨List.mem_cons_of_mem _ (hD i hlt).1, (hD i hlt).2⟩
            · simp only [↓reduceIte, hlk, List.mem_cons, true_or, true_and]
              intro l hl
              rw [hCeq, mem_eraseDupsBy_beq, List.mem_append, List.mem_filter, List.mem_filter]
              rcases (Clause.mem_resolvent).1 hl with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
              · exact Or.inl ⟨hD1sub l hl1, bne_iff_ne.2 hne1⟩
              · exact Or.inr ⟨hD2sub l hl2, bne_iff_ne.2 hne2⟩
          · refine ⟨P, fun i ↦ if i = k then D i₂ else D i, hP, by omega, fun i hi ↦ ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
            · simp only [Nat.ne_of_lt hlt, ↓reduceIte]; exact hD i hlt
            · simp only [↓reduceIte, hlk, hD2P, true_and]
              intro l hl
              rw [hCeq, mem_eraseDupsBy_beq, List.mem_append, List.mem_filter, List.mem_filter]
              exact Or.inr ⟨hD2sub l hl, bne_iff_ne.2 fun heq ↦ hp2 (heq ▸ hl)⟩
        · refine ⟨P, fun i ↦ if i = k then D i₁ else D i, hP, by omega, fun i hi ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · simp only [Nat.ne_of_lt hlt, ↓reduceIte]; exact hD i hlt
          · simp only [↓reduceIte, hlk, hD1P, true_and]
            intro l hl
            rw [hCeq, mem_eraseDupsBy_beq, List.mem_append, List.mem_filter]
            exact Or.inl ⟨hD1sub l hl, bne_iff_ne.2 fun heq ↦ hp1 (heq ▸ hl)⟩
      | existWeak i x b =>
        rw [checkMResStepB_existWeak] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨⟨⟨⟨⟨_, hik⟩, _⟩, _⟩, hCeq⟩, _⟩⟩ := hs
        rw [List.getD_eq_getElem _ _ (hik.trans hkLt)] at hCeq
        refine ⟨P, fun j ↦ if j = k then D i else D j, hP, by omega, fun j hj ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · simp only [Nat.ne_of_lt hlt, ↓reduceIte]; exact hD j hlt
        · simp only [↓reduceIte, hlk]
          refine ⟨(hD i hik).1, fun l hl ↦ ?_⟩
          rw [hCeq, mem_eraseDupsBy_beq]; exact List.mem_append_left _ ((hD i hik).2 l hl)
      | univWeak _ u _ =>
        rw [checkMResStepB_univWeak] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        rw [hU] at hs; simp at hs
  obtain ⟨P, D, hP, hPlen, hD⟩ := hprefix ls.length le_rfl
  have hlastLt : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  obtain ⟨hmemP, hsubLast⟩ := hD (ls.length - 1) hlastLt
  have hnil : D (ls.length - 1) = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun l hl ↦ ?_
    have := hsubLast l hl
    rw [← List.getD_eq_getElem _ _ hlastLt, hlast] at this
    simp at this
  exact ⟨P, hP, hnil ▸ hmemP, hPlen⟩

end PrenexQBF
end PaperLib
