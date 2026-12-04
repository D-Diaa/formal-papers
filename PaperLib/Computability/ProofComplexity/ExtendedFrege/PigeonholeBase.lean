module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.Systems
public import CslibFrontier.Logics.Propositional.Resolution.Pigeonhole
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `PHP^{n+1}_n` Encoding, `M-ResW_{∃∀}` Lower Bound, and Cook Stage Base

This module defines the purely existential `PCNF` encoding `phpPCNF` of `PHP^{n+1}_n`, derives
an exponential `2 ^ (n / 24)` lower bound for `M-ResW_{∃∀}` via Haken's theorem, establishes
universal formula-size and encoding-length bounds for `QBF-eFrege`, proves variable and size
preservation for the Frege implication combinators, and constructs the stage-0 base state and
stage-extension step (`phpStageExt`) for Cook's polynomial-size `QBF-eFrege` refutation, all under
standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.phpVar`, `PaperLib.PrenexQBF.phpPCNF`: purely existential `PCNF`
  encoding of `PHP^{n+1}_n`.
* `PaperLib.PrenexQBF.schemaExtNeg1`, `PaperLib.PrenexQBF.schemaExtNeg2`,
  `PaperLib.PrenexQBF.schemaOrElimDef`, `PaperLib.PrenexQBF.schemaPHPHoleA`,
  `PaperLib.PrenexQBF.schemaPHPHoleBC`: verified propositional schemas for Cook's stage reduction.
* `PaperLib.PrenexQBF.stageVar`,
  `PaperLib.PrenexQBF.phpPigeonFormula`, `PaperLib.PrenexQBF.phpHoleFormula`,
  `PaperLib.PrenexQBF.PHPStageState`: Cook's stage-reduction formulas and invariant.

## Main results

* `PaperLib.PrenexQBF.phpPCNF_mem_FalsePCNF`: `phpPCNF n ∈ FalsePCNF`.
* `PaperLib.PrenexQBF.two_pow_le_mRes_phpPCNF`: `2 ^ (n / 24)` lower bound for `M-ResW_{∃∀}`.
* `PaperLib.PrenexQBF.checkSchemaB_schemaExtNeg1`, `PaperLib.PrenexQBF.checkSchemaB_schemaExtNeg2`,
  `PaperLib.PrenexQBF.checkSchemaB_schemaOrElimDef`,
  `PaperLib.PrenexQBF.checkSchemaB_schemaPHPHoleA`,
  `PaperLib.PrenexQBF.checkSchemaB_schemaPHPHoleBC`: verification of Cook's stage-reduction schemas.
* `PaperLib.PrenexQBF.phpStageState_zero`, `PaperLib.PrenexQBF.phpStageExt`:
  stage-0 initialization and stage-`s` extension-variable introduction.

## References

* S. A. Cook, "A short proof of the pigeon hole principle using extended resolution",
  *ACM SIGACT News* 8(4):28–32, 1976, doi:10.1145/1008335.1008338.
* A. Haken, "The intractability of resolution", *Theoretical Computer Science* 39:297–308, 1985,
  doi:10.1016/0304-3975(85)90144-6.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Turing.MultiTapeTM
open Computability.ProofComplexity.ExtendedFrege

/-- `formulaVars` on `⊥` (`Bot.bot`). -/
@[simp] theorem formulaVars_bot : formulaVars (⊥ : Formula ℕ) = [] := rfl

/-- `formulaSize` on `⊥` (`Bot.bot`). -/
@[simp] theorem formulaSize_bot : formulaSize (⊥ : Formula ℕ) = 1 := rfl

/-! ### Purely existential `PCNF` encoding of `PHP^{n+1}_n` and `M-ResW_{∃∀}` lower bound -/

/-- Variable ID for pigeon `i` and hole `j` in `PHP^{n+1}_n`. -/
@[expose] def phpVar (n i j : ℕ) : ℕ := i * n + j

/-- Purely existential `PCNF` encoding of `PHP^{n+1}_n` via `Cslib.Logic.PL.CNF.pigeonhole`. -/
@[expose] def phpPCNF (n : ℕ) : PCNF where
  qprefix := if n = 0 then [] else [(true, List.range ((n + 1) * n))]
  matrix := (CNF.pigeonhole (n + 1) n).relabel (fun p ↦ phpVar n p.1.val p.2.val)

/-- Quantifier prefix of `phpPCNF n`. -/
@[simp] theorem phpPCNF_qprefix (n : ℕ) :
    (phpPCNF n).qprefix = if n = 0 then [] else [(true, List.range ((n + 1) * n))] := rfl

/-- Clause matrix of `phpPCNF n`. -/
@[simp] theorem phpPCNF_matrix (n : ℕ) :
    (phpPCNF n).matrix =
      (CNF.pigeonhole (n + 1) n).relabel (fun p ↦ phpVar n p.1.val p.2.val) := rfl

/-- Upper bound on `phpVar n i j`. -/
theorem phpVar_lt {n i j : ℕ} (hi : i < n + 1) (hj : j < n) : phpVar n i j < (n + 1) * n := by
  unfold phpVar
  have h1 : i * n + j < (i + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact h1.trans_le (Nat.mul_le_mul_right n hi)

/-- Variable list of `phpPCNF n` for `n ≠ 0`. -/
theorem phpPCNF_vars_of_pos {n : ℕ} (hn : n ≠ 0) :
    (phpPCNF n).vars = List.range ((n + 1) * n) := by
  rw [PCNF.vars_of_qprefix_eq (qs := [(true, List.range ((n + 1) * n))]) (by simp [hn])]; simp

/-- `phpVar n` is injective on `Fin (n + 1) × Fin n`. -/
theorem phpVar_injective (n : ℕ) :
    Function.Injective (fun p : Fin (n + 1) × Fin n ↦ phpVar n p.1.val p.2.val) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  dsimp only [phpVar] at h
  have hi : i₁.val = i₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : i₁.val * n + j₁.val < (i₁.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have : (i₁.val + 1) * n ≤ i₂.val * n := Nat.mul_le_mul_right n hlt
      omega
    · have : i₂.val * n + j₂.val < (i₂.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have : (i₂.val + 1) * n ≤ i₁.val * n := Nat.mul_le_mul_right n hgt
      omega
  have hj : j₁.val = j₂.val := by rw [hi] at h; omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- `phpPCNF n` has no universal variables. -/
@[simp] theorem phpPCNF_univVars (n : ℕ) : (phpPCNF n).univVars = [] := by
  rw [PCNF.univVars_of_qprefix_eq (phpPCNF_qprefix n)]
  split_ifs <;> simp

/-- `phpPCNF n` is well-formed for every `n`. -/
theorem phpPCNF_wellFormed (n : ℕ) : (phpPCNF n).WellFormed := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨by simp, by simp,
      by rw [PCNF.vars_eq_nil_of_qprefix_nil (by simp)]; exact List.nodup_nil, fun v hv ↦ ?_⟩
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.1 hv
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
    obtain ⟨⟨⟨i, j⟩, _⟩, -, -⟩ := List.mem_map.1 hb
    exact Fin.elim0 j
  · have hpos : 0 < (n + 1) * n := Nat.mul_pos (Nat.succ_pos n) (Nat.pos_of_ne_zero hn)
    refine ⟨by simp [hn], fun blk hblk ↦ ?_,
      by rw [phpPCNF_vars_of_pos hn]; exact List.nodup_range, fun v hv ↦ ?_⟩
    · simp only [phpPCNF_qprefix, hn, ↓reduceIte, List.mem_singleton] at hblk; subst hblk
      exact List.ne_nil_of_length_pos (by simp; omega)
    · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.1 hv
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
      obtain ⟨⟨⟨i, j⟩, b'⟩, _, heq⟩ := List.mem_map.1 hb
      simp only [Prod.map, id, Prod.mk.injEq] at heq
      rw [← heq.1, phpPCNF_vars_of_pos hn, List.mem_range]
      exact phpVar_lt i.isLt j.isLt

/-- `phpPCNF n` is a well-formed false QBF for every `n`. -/
theorem phpPCNF_mem_FalsePCNF (n : ℕ) : phpPCNF n ∈ FalsePCNF := by
  refine ⟨phpPCNF_wellFormed n, ?_⟩
  rw [PCNF.isFalse_iff_not_isTrue]
  intro hTrue
  obtain ⟨S, hS⟩ := (PCNF.isTrue_iff_exists_skolemStrategy (phpPCNF_wellFormed n)).1 hTrue
  have hsat : (CNF.pigeonhole (n + 1) n).Satisfiable := by
    let α : ℕ → Bool := fun _ ↦ false
    let σ : ℕ → Bool := fun v ↦
      if v ∈ (phpPCNF n).existVars then S v α else false
    refine ⟨fun p ↦ σ (phpVar n p.1.val p.2.val), ?_⟩
    have hmat := hS.2 α
    have hrel : ((CNF.pigeonhole (n + 1) n).relabel (fun p ↦ phpVar n p.1.val p.2.val)).eval
        (fun v ↦ if v ∈ (phpPCNF n).existVars then S v α else α v) = true := hmat
    have heq : ((CNF.pigeonhole (n + 1) n).relabel (fun p ↦ phpVar n p.1.val p.2.val)).eval σ =
        ((CNF.pigeonhole (n + 1) n).relabel (fun p ↦ phpVar n p.1.val p.2.val)).eval
          (fun v ↦ if v ∈ (phpPCNF n).existVars then S v α else α v) := by
      refine CNF.eval_congr fun v hv ↦ ?_
      have hvE : v ∈ (phpPCNF n).existVars := by
        have hvv := (phpPCNF_wellFormed n).2.2.2 v hv
        rcases PCNF.mem_vars_iff_exist_or_univ.1 hvv with hE | hU
        · exact hE
        · rw [phpPCNF_univVars] at hU; simp at hU
      simp [σ, hvE]
    rw [← heq] at hrel
    rw [CNF.eval_relabel] at hrel
    exact hrel
  exact CNF.not_satisfiable_pigeonhole (Nat.lt_succ_self n) hsat

/-- Every `M-ResW_{∃∀}` (hence any `M-Res` variant) refutation of `phpPCNF n` has at least
`2 ^ (n / 24)` lines. -/
theorem two_pow_le_mRes_phpPCNF (mode : MResMode) (n : ℕ) {ls : List (MResLine × MResStep)}
    (h : checkMResDerivB mode (phpPCNF n) ls = true) :
    2 ^ (n / 24) ≤ ls.length := by
  have hres := refutableInSize_of_checkMResDerivB_univVars_nil (phpPCNF_univVars n) h
  have hphp : (CNF.pigeonhole (n + 1) n).RefutableInSize ls.length :=
    hres.of_relabel (phpVar_injective n)
  exact CNF.two_pow_le_of_refutableInSize_pigeonhole hphp

/-! ### Formula-size and encoding-length bounds for `QBF-eFrege` derivations -/

/-- Bit-encoding length bound for `Formula ℕ` in terms of `formulaSize` and max variable. -/
theorem length_encFormula_le {φ : Formula ℕ} {V : ℕ}
    (hV : ∀ v ∈ formulaVars φ, v ≤ V) :
    (encFormula φ).length ≤ formulaSize φ * (2 * V + 20) := by
  have htok : ∀ t ∈ formulaToTokens φ, (encFormulaTok t).length ≤ V + 5 := by
    induction φ with
    | atom x =>
      intro t ht; simp only [formulaToTokens_atom, List.mem_singleton] at ht; subst ht
      have hx : x ≤ V := hV x (by simp)
      have h1 := (length_encNat_le x).trans hx
      rw [length_encFormulaTok_inl]; omega
    | falsum =>
      intro t ht; simp only [formulaToTokens_falsum, List.mem_singleton] at ht; subst ht
      rw [length_encFormulaTok_inr]; omega
    | and a b iha ihb =>
      intro t ht
      simp only [formulaToTokens_and, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ha | hb
      · rw [length_encFormulaTok_inr]; omega
      · exact iha (fun v hv ↦ hV v (by simp [hv])) t ha
      · exact ihb (fun v hv ↦ hV v (by simp [hv])) t hb
    | or a b iha ihb =>
      intro t ht
      simp only [formulaToTokens_or, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ha | hb
      · rw [length_encFormulaTok_inr]; omega
      · exact iha (fun v hv ↦ hV v (by simp [hv])) t ha
      · exact ihb (fun v hv ↦ hV v (by simp [hv])) t hb
    | imp a b iha ihb =>
      intro t ht
      simp only [formulaToTokens_imp, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ha | hb
      · rw [length_encFormulaTok_inr]; omega
      · exact iha (fun v hv ↦ hV v (by simp [hv])) t ha
      · exact ihb (fun v hv ↦ hV v (by simp [hv])) t hb
  have hlist : ∀ l : List FormulaTok, (∀ t ∈ l, (encFormulaTok t).length ≤ V + 5) →
      (encList encFormulaTok l).length ≤ l.length * (2 * V + 20) := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons t ts ih =>
      have ht := hl t (by simp)
      have hts := ih fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)
      simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      omega
  change (encList encFormulaTok (formulaToTokens φ)).length ≤ _
  rw [← length_formulaToTokens_eq φ]
  exact hlist _ htok

/-- Bit-encoding length bound for Frege axiom steps. -/
theorem length_encQBFeFregeStep_ax_le (tag : FregeAxiomTag) {V S : ℕ}
    (hV : ∀ v ∈ formulaVars tag.formula, v ≤ V) (hS : formulaSize tag.formula ≤ S) :
    (encQBFeFregeStep (.ax tag)).length ≤ 10 * S * (2 * V + 20) + 30 := by
  have h1 := length_encQBFeFregeStep_ax_le_of_bound tag (B := S * (2 * V + 20)) fun a ha hsa ↦ by
    rw [length_formulaToTokens_eq, length_formulaToTokens_eq] at hsa
    exact (length_encFormula_le fun v hv ↦ hV v (ha v hv)).trans
      (Nat.mul_le_mul_right _ (hsa.trans hS))
  have h10 : 10 * S * (2 * V + 20) = 10 * (S * (2 * V + 20)) := by ring
  omega

/-- Universal bit-encoding length bound for universal-reduction-free `QBF-eFrege` derivations. -/
theorem length_encList_of_isQBFeFregeDeriv {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (hd : IsQBFeFregeDeriv Φ ls) {V S : ℕ}
    (hV : ∀ e ∈ ls, ∀ v ∈ formulaVars e.1, v ≤ V)
    (hS : ∀ e ∈ ls, formulaSize e.1 ≤ S)
    (hNoUR : ∀ e ∈ ls, ∀ i u b, e.2 ≠ .univRed i u b)
    (hExtLv : ∀ e ∈ ls, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) :
    (encList encQBFeFregeEntry ls).length ≤
      ls.length * (2 * (12 * S * (2 * V + 20) + 3 * ls.length + Φ.matrix.length + 40) + 1) := by
  have hentry : ∀ e ∈ ls,
      (encQBFeFregeEntry e).length ≤
        12 * S * (2 * V + 20) + 3 * ls.length + Φ.matrix.length + 40 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hstep := hd (ls[k], k) (by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk])
    have hF : (encFormula (ls[k]).1).length ≤ S * (2 * V + 20) :=
      (length_encFormula_le (hV _ he)).trans (Nat.mul_le_mul_right _ (hS _ he))
    have hpair : (encQBFeFregeEntry ls[k]).length =
        2 * (encFormula (ls[k]).1).length + 1 + (encQBFeFregeStep (ls[k]).2).length :=
      length_encPair (ls[k])
    have hS1 : 1 ≤ S := (formulaSize_pos _).trans (hS _ he)
    have hVle : 2 * V + 20 ≤ S * (2 * V + 20) := Nat.le_mul_of_pos_left _ hS1
    have h12 : 12 * S * (2 * V + 20) = 12 * (S * (2 * V + 20)) := by ring
    have hstep' : checkQBFeFregeStepB Φ ls k ((ls[k]).1, (ls[k]).2) = true := hstep
    cases hst : (ls[k]).2 with
    | hyp aIdx =>
      rw [hst, checkQBFeFregeStepB_hyp] at hstep'
      have haLt : aIdx < Φ.matrix.length := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep'; exact hstep'.1
      have h1 := (length_encNat_le aIdx).trans (le_of_lt haLt)
      rw [hpair, hst]
      have hhyp : (encQBFeFregeStep (.hyp aIdx)).length = (encNat aIdx).length + 1 := rfl
      rw [hhyp]; omega
    | ax tag =>
      rw [hst, checkQBFeFregeStepB_ax] at hstep'
      have hφ : (ls[k]).1 = tag.formula := of_decide_eq_true hstep'
      have h1 := length_encQBFeFregeStep_ax_le tag (hφ ▸ hV _ he) (hφ ▸ hS _ he)
      have h10 : 10 * S * (2 * V + 20) = 10 * (S * (2 * V + 20)) := by ring
      rw [hpair, hst]; omega
    | mp i j =>
      rw [hst, checkQBFeFregeStepB_mp] at hstep'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep'
      have hi := (length_encNat_le i).trans (le_of_lt (hstep'.1.1.trans hk))
      have hj := (length_encNat_le j).trans (le_of_lt (hstep'.1.2.trans hk))
      rw [hpair, hst]
      have hmp : (encQBFeFregeStep (.mp i j)).length =
          (encPair encNat encNat (i, j)).length + 3 := rfl
      rw [hmp, length_encPair]; dsimp only; omega
    | ext x lv θ =>
      rw [hst, checkQBFeFregeStepB_ext] at hstep'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep'
      have hφ : (ls[k]).1 = formulaIff (.atom x) θ := hstep'.2
      have hlv : lv ≤ 1 := hExtLv _ he x lv θ hst
      have hlvE : (encNat lv).length ≤ 1 := (length_encNat_le lv).trans hlv
      have hxV : x ≤ V := hV _ he x (by rw [hφ]; simp)
      have hxE : (encNat x).length ≤ V := (length_encNat_le x).trans hxV
      have hθS : formulaSize θ ≤ S := by
        have hs := hS _ he; rw [hφ] at hs; simp only [formulaSize_formulaIff] at hs; omega
      have hθE : (encFormula θ).length ≤ S * (2 * V + 20) :=
        (length_encFormula_le fun v hv ↦ hV _ he v (by rw [hφ]; simp [hv])).trans
          (Nat.mul_le_mul_right _ hθS)
      rw [hpair, hst]
      have hext : (encQBFeFregeStep (.ext x lv θ)).length =
          (encPair (encPair encNat encNat) encFormula ((x, lv), θ)).length + 4 := rfl
      rw [hext, length_encPair, length_encPair]; dsimp only; omega
    | univRed i u b => exact absurd hst (hNoUR _ he i u b)
  have hlist : ∀ (m : List (Formula ℕ × QBFeFregeStep)),
      (∀ e ∈ m, (encQBFeFregeEntry e).length ≤
        12 * S * (2 * V + 20) + 3 * ls.length + Φ.matrix.length + 40) →
      (encList encQBFeFregeEntry m).length ≤
        m.length * (2 * (12 * S * (2 * V + 20) + 3 * ls.length + Φ.matrix.length + 40) + 1) := by
    intro m hm; induction m with
    | nil => simp
    | cons a t ih =>
      have ha := hm a (by simp)
      have ht := ih fun x hx ↦ hm x (List.mem_cons_of_mem _ hx)
      simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      omega
  exact hlist ls hentry

/-- Variable and size bounds for `instSchema`. -/
theorem formulaVars_instSchema {k : ℕ} {sc : List (SchemaFormula k × SchemaStep k)}
    {env : Fin k → Formula ℕ} {off : ℕ} {e : Formula ℕ × QBFeFregeStep}
    (he : e ∈ instSchema sc env off) {V M : ℕ}
    (hV : ∀ i, ∀ v ∈ formulaVars (env i), v < V)
    (hM : ∀ i, formulaSize (env i) ≤ M) :
    (∀ v ∈ formulaVars e.1, v < V) ∧
    formulaSize e.1 ≤
      (sc.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum * (M + 1) + 1 := by
  have h1 : ∀ (φ : SchemaFormula k),
      (∀ v ∈ formulaVars (φ.inst env), v < V) ∧
      formulaSize (φ.inst env) ≤ formulaSize (φ.inst fun _ ↦ .falsum) * (M + 1) := fun φ ↦ by
    induction φ with
    | var i =>
      refine ⟨hV i, ?_⟩
      simp only [SchemaFormula.inst_var, formulaSize_falsum, Nat.one_mul]
      have := hM i; omega
    | falsum => exact ⟨fun _ h ↦ by simp at h, by simp⟩
    | and a b iha ihb =>
      refine ⟨fun v hv ↦ ?_, ?_⟩
      · simp only [SchemaFormula.inst_and, formulaVars_and, List.mem_append] at hv
        rcases hv with h | h
        · exact iha.1 v h
        · exact ihb.1 v h
      · simp only [SchemaFormula.inst_and, formulaSize_and, Nat.add_mul, Nat.one_mul]
        have := iha.2; have := ihb.2; omega
    | or a b iha ihb =>
      refine ⟨fun v hv ↦ ?_, ?_⟩
      · simp only [SchemaFormula.inst_or, formulaVars_or, List.mem_append] at hv
        rcases hv with h | h
        · exact iha.1 v h
        · exact ihb.1 v h
      · simp only [SchemaFormula.inst_or, formulaSize_or, Nat.add_mul, Nat.one_mul]
        have := iha.2; have := ihb.2; omega
    | imp a b iha ihb =>
      refine ⟨fun v hv ↦ ?_, ?_⟩
      · simp only [SchemaFormula.inst_imp, formulaVars_imp, List.mem_append] at hv
        rcases hv with h | h
        · exact iha.1 v h
        · exact ihb.1 v h
      · simp only [SchemaFormula.inst_imp, formulaSize_imp, Nat.add_mul, Nat.one_mul]
        have := iha.2; have := ihb.2; omega
  obtain ⟨p, hp, rfl⟩ := mem_instSchema_iff.1 he
  obtain ⟨hv, hs⟩ := h1 p.1
  have hsum : formulaSize (p.1.inst fun _ ↦ .falsum) ≤
      (sc.map fun q ↦ formulaSize (q.1.inst fun _ ↦ .falsum)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hp)
  exact ⟨hv, hs.trans (by nlinarith)⟩

/-! ### Cook stage-reduction propositional schemas -/

private theorem validRaw_nil {k : ℕ} (Γ : List (SchemaFormula k)) : ValidRaw Γ [] :=
  fun _ h ↦ absurd h (Nat.not_lt_zero _)

private theorem rHyp_spec {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    (φ : SchemaFormula k) (hv : ValidRaw Γ st) (hmem : φ ∈ Γ) :
    ValidRaw Γ (rHyp st φ).fst ∧ RawHas (rHyp st φ).fst (rHyp st φ).snd φ ∧
      ∀ r χ, RawHas st r χ → RawHas (rHyp st φ).fst r χ :=
  ⟨validRaw_rHyp hmem hv, rawHas_rHyp_new, fun _ _ hr ↦ rawHas_append_left hr⟩

private theorem rMp_spec {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k} {i j : ℕ}
    {A B : SchemaFormula k} (hv : ValidRaw Γ st) (hA : RawHas st i A)
    (hAB : RawHas st j (.imp A B)) :
    ValidRaw Γ (rMp st i j).fst ∧ RawHas (rMp st i j).fst (rMp st i j).snd B ∧
      (rMp st i j).snd = (rMp st i j).fst.length - 1 ∧
      ∀ r χ, RawHas st r χ → RawHas (rMp st i j).fst r χ :=
  ⟨validRaw_rMp hv hA hAB, rawHas_rMp_new hAB, rMp_snd_eq, fun _ _ hr ↦ rawHas_append_left hr⟩

private def rAxMp {k : ℕ} (st : RawProof k) (t : SchemaAxiom k) (i : ℕ) : RawProof k × ℕ :=
  let p := rAx st t
  rMp p.fst i p.snd

private theorem rAxMp_spec {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    (t : SchemaAxiom k) {i : ℕ} {A B : SchemaFormula k}
    (hv : ValidRaw Γ st) (hA : RawHas st i A) (ht : t.formula = .imp A B) :
    ValidRaw Γ (rAxMp st t i).fst ∧ RawHas (rAxMp st t i).fst (rAxMp st t i).snd B ∧
      (rAxMp st t i).snd = (rAxMp st t i).fst.length - 1 ∧
      ∀ r χ, RawHas st r χ → RawHas (rAxMp st t i).fst r χ := by
  unfold rAxMp
  have hax : RawHas (rAx st t).fst (rAx st t).snd (.imp A B) := ht ▸ rawHas_rAx_new
  exact ⟨validRaw_rMp (validRaw_rAx hv) (rawHas_append_left hA) hax,
    rawHas_rMp_new hax, rMp_snd_eq, fun _ _ hr ↦ rawHas_append_left (rawHas_append_left hr)⟩

private def rAxMp2 {k : ℕ} (st : RawProof k) (t : SchemaAxiom k) (i j : ℕ) : RawProof k × ℕ :=
  let p1 := rAxMp st t i
  rMp p1.fst j p1.snd

private theorem rAxMp2_spec {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    (t : SchemaAxiom k) {i j : ℕ} {A B C : SchemaFormula k}
    (hv : ValidRaw Γ st) (hA : RawHas st i A) (hB : RawHas st j B)
    (ht : t.formula = .imp A (.imp B C)) :
    ValidRaw Γ (rAxMp2 st t i j).fst ∧ RawHas (rAxMp2 st t i j).fst (rAxMp2 st t i j).snd C ∧
      (rAxMp2 st t i j).snd = (rAxMp2 st t i j).fst.length - 1 ∧
      ∀ r χ, RawHas st r χ → RawHas (rAxMp2 st t i j).fst r χ := by
  unfold rAxMp2
  obtain ⟨hv1, h1, _, hk1⟩ := rAxMp_spec t hv hA ht
  exact ⟨validRaw_rMp hv1 (hk1 _ _ hB) h1, rawHas_rMp_new h1, rMp_snd_eq,
    fun _ _ hr ↦ rawHas_append_left (hk1 _ _ hr)⟩

private def rawExtNeg1 : RawProof 4 :=
  let e : SchemaFormula 4 := .var 0; let a : SchemaFormula 4 := .var 1
  let b : SchemaFormula 4 := .var 2; let c : SchemaFormula 4 := .var 3
  let rhs : SchemaFormula 4 := .or a (.and b c)
  let p1 := rHyp [] (SchemaFormula.iff e rhs)
  let p2 := rHyp p1.fst e.neg
  let p3 := rHyp p2.fst a
  let p4 := rAxMp p3.fst (.andElimR (.imp e rhs) (.imp rhs e)) p1.snd
  let p5 := rAxMp p4.fst (.orIntroL a (.and b c)) p3.snd
  let p6 := rMp p5.fst p5.snd p4.snd
  (rMp p6.fst p6.snd p2.snd).fst

private theorem provesRaw_rawExtNeg1 :
    ProvesRaw
      [.var 1, SchemaFormula.neg (.var 0),
        SchemaFormula.iff (.var 0) (.or (.var 1) (.and (.var 2) (.var 3)))]
      rawExtNeg1 .falsum := by
  unfold rawExtNeg1
  set e : SchemaFormula 4 := .var 0; set a : SchemaFormula 4 := .var 1
  set b : SchemaFormula 4 := .var 2; set c : SchemaFormula 4 := .var 3
  set rhs : SchemaFormula 4 := .or a (.and b c)
  set Γ := [a, e.neg, SchemaFormula.iff e rhs]
  obtain ⟨hv1, h1, _⟩ := rHyp_spec (SchemaFormula.iff e rhs) (validRaw_nil Γ) (by simp [Γ])
  obtain ⟨hv2, h2, hk2⟩ := rHyp_spec e.neg hv1 (by simp [Γ])
  obtain ⟨hv3, h3, hk3⟩ := rHyp_spec a hv2 (by simp [Γ])
  obtain ⟨hv4, h4, _, hk4⟩ :=
    rAxMp_spec (.andElimR (.imp e rhs) (.imp rhs e)) hv3 (hk3 _ _ (hk2 _ _ h1)) rfl
  obtain ⟨hv5, h5, _, hk5⟩ := rAxMp_spec (.orIntroL a (.and b c)) hv4 (hk4 _ _ h3) rfl
  obtain ⟨hv6, h6, _, hk6⟩ := rMp_spec hv5 h5 (hk5 _ _ h4)
  obtain ⟨hv7, h7, heq7, _⟩ := rMp_spec hv6 h6 (hk6 _ _ (hk5 _ _ (hk4 _ _ (hk3 _ _ h2))))
  exact provesRaw_of_has hv7 (heq7 ▸ h7)

/-- Verified schema for `(e ↔ (a ∨ (b ∧ c))) → ¬e → ¬a`. -/
def schemaExtNeg1 : List (SchemaFormula 4 × SchemaStep 4) :=
  finalizeRaw (rDeduct (SchemaFormula.iff (.var 0) (.or (.var 1) (.and (.var 2) (.var 3))))
    (rDeduct (SchemaFormula.neg (.var 0)) (rDeduct (.var 1) rawExtNeg1)))

/-- Verification of `schemaExtNeg1`. -/
theorem checkSchemaB_schemaExtNeg1 :
    checkSchemaB schemaExtNeg1
      (.imp (SchemaFormula.iff (.var 0) (.or (.var 1) (.and (.var 2) (.var 3))))
        (.imp (SchemaFormula.neg (.var 0)) (SchemaFormula.neg (.var 1)))) = true :=
  checkSchemaB_finalizeRaw (provesRaw_rDeduct (provesRaw_rDeduct (provesRaw_rDeduct
    provesRaw_rawExtNeg1)))

private def rawExtNeg2 : RawProof 4 :=
  let e : SchemaFormula 4 := .var 0; let a : SchemaFormula 4 := .var 1
  let b : SchemaFormula 4 := .var 2; let c : SchemaFormula 4 := .var 3
  let rhs : SchemaFormula 4 := .or a (.and b c)
  let p1 := rHyp [] (SchemaFormula.iff e rhs)
  let p2 := rHyp p1.fst e.neg
  let p3 := rHyp p2.fst b
  let p4 := rHyp p3.fst c
  let p5 := rAxMp p4.fst (.andElimR (.imp e rhs) (.imp rhs e)) p1.snd
  let p6 := rAxMp2 p5.fst (.andIntro b c) p3.snd p4.snd
  let p7 := rAxMp p6.fst (.orIntroR a (.and b c)) p6.snd
  let p8 := rMp p7.fst p7.snd p5.snd
  (rMp p8.fst p8.snd p2.snd).fst

private theorem provesRaw_rawExtNeg2 :
    ProvesRaw
      [.var 3, .var 2, SchemaFormula.neg (.var 0),
        SchemaFormula.iff (.var 0) (.or (.var 1) (.and (.var 2) (.var 3)))]
      rawExtNeg2 .falsum := by
  unfold rawExtNeg2
  set e : SchemaFormula 4 := .var 0; set a : SchemaFormula 4 := .var 1
  set b : SchemaFormula 4 := .var 2; set c : SchemaFormula 4 := .var 3
  set rhs : SchemaFormula 4 := .or a (.and b c)
  set Γ := [c, b, e.neg, SchemaFormula.iff e rhs]
  obtain ⟨hv1, h1, _⟩ := rHyp_spec (SchemaFormula.iff e rhs) (validRaw_nil Γ) (by simp [Γ])
  obtain ⟨hv2, h2, hk2⟩ := rHyp_spec e.neg hv1 (by simp [Γ])
  obtain ⟨hv3, h3, hk3⟩ := rHyp_spec b hv2 (by simp [Γ])
  obtain ⟨hv4, h4, hk4⟩ := rHyp_spec c hv3 (by simp [Γ])
  obtain ⟨hv5, h5, _, hk5⟩ :=
    rAxMp_spec (.andElimR (.imp e rhs) (.imp rhs e)) hv4 (hk4 _ _ (hk3 _ _ (hk2 _ _ h1))) rfl
  obtain ⟨hv6, h6, _, hk6⟩ :=
    rAxMp2_spec (.andIntro b c) hv5 (hk5 _ _ (hk4 _ _ h3)) (hk5 _ _ h4) rfl
  obtain ⟨hv7, h7, _, hk7⟩ := rAxMp_spec (.orIntroR a (.and b c)) hv6 h6 rfl
  obtain ⟨hv8, h8, _, hk8⟩ := rMp_spec hv7 h7 (hk7 _ _ (hk6 _ _ h5))
  obtain ⟨hv9, h9, heq9, _⟩ :=
    rMp_spec hv8 h8 (hk8 _ _ (hk7 _ _ (hk6 _ _ (hk5 _ _ (hk4 _ _ (hk3 _ _ h2))))))
  exact provesRaw_of_has hv9 (heq9 ▸ h9)

/-- Verified schema for `(e ↔ (a ∨ (b ∧ c))) → ¬e → b → ¬c`. -/
def schemaExtNeg2 : List (SchemaFormula 4 × SchemaStep 4) :=
  finalizeRaw (rDeduct (SchemaFormula.iff (.var 0) (.or (.var 1) (.and (.var 2) (.var 3))))
    (rDeduct (SchemaFormula.neg (.var 0)) (rDeduct (.var 2) (rDeduct (.var 3) rawExtNeg2))))

/-- Verification of `schemaExtNeg2`. -/
theorem checkSchemaB_schemaExtNeg2 :
    checkSchemaB schemaExtNeg2
      (.imp (SchemaFormula.iff (.var 0) (.or (.var 1) (.and (.var 2) (.var 3))))
        (.imp (SchemaFormula.neg (.var 0)) (.imp (.var 2) (SchemaFormula.neg (.var 3))))) = true :=
  checkSchemaB_finalizeRaw (provesRaw_rDeduct (provesRaw_rDeduct (provesRaw_rDeduct
    (provesRaw_rDeduct provesRaw_rawExtNeg2))))

private def rawOrElimDef : RawProof 4 :=
  let e : SchemaFormula 4 := .var 0; let a : SchemaFormula 4 := .var 1
  let b : SchemaFormula 4 := .var 2; let d : SchemaFormula 4 := .var 3
  let p1 := rHyp [] (SchemaFormula.iff e (.or a b))
  let p2 := rHyp p1.fst (.imp a d)
  let p3 := rHyp p2.fst (.imp b d)
  let p4 := rHyp p3.fst e
  let p5 := rAxMp p4.fst (.andElimL (.imp e (.or a b)) (.imp (.or a b) e)) p1.snd
  let p6 := rMp p5.fst p4.snd p5.snd
  let p7 := rAxMp2 p6.fst (.orElim a b d) p2.snd p3.snd
  (rMp p7.fst p6.snd p7.snd).fst

private theorem provesRaw_rawOrElimDef :
    ProvesRaw
      [.var 0, .imp (.var 2) (.var 3), .imp (.var 1) (.var 3),
        SchemaFormula.iff (.var 0) (.or (.var 1) (.var 2))]
      rawOrElimDef (.var 3) := by
  unfold rawOrElimDef
  set e : SchemaFormula 4 := .var 0; set a : SchemaFormula 4 := .var 1
  set b : SchemaFormula 4 := .var 2; set d : SchemaFormula 4 := .var 3
  set Γ := [e, .imp b d, .imp a d, SchemaFormula.iff e (.or a b)]
  obtain ⟨hv1, h1, _⟩ := rHyp_spec (SchemaFormula.iff e (.or a b)) (validRaw_nil Γ) (by simp [Γ])
  obtain ⟨hv2, h2, hk2⟩ := rHyp_spec (.imp a d) hv1 (by simp [Γ])
  obtain ⟨hv3, h3, hk3⟩ := rHyp_spec (.imp b d) hv2 (by simp [Γ])
  obtain ⟨hv4, h4, hk4⟩ := rHyp_spec e hv3 (by simp [Γ])
  obtain ⟨hv5, h5, _, hk5⟩ :=
    rAxMp_spec (.andElimL (.imp e (.or a b)) (.imp (.or a b) e)) hv4
      (hk4 _ _ (hk3 _ _ (hk2 _ _ h1))) rfl
  obtain ⟨hv6, h6, _, hk6⟩ := rMp_spec hv5 (hk5 _ _ h4) h5
  obtain ⟨hv7, h7, _, hk7⟩ :=
    rAxMp2_spec (.orElim a b d) hv6 (hk6 _ _ (hk5 _ _ (hk4 _ _ (hk3 _ _ h2))))
      (hk6 _ _ (hk5 _ _ (hk4 _ _ h3))) rfl
  obtain ⟨hv8, h8, heq8, _⟩ := rMp_spec hv7 (hk7 _ _ h6) h7
  exact provesRaw_of_has hv8 (heq8 ▸ h8)

/-- Verified schema for `(e ↔ (a ∨ b)) → (a → d) → (b → d) → e → d`. -/
def schemaOrElimDef : List (SchemaFormula 4 × SchemaStep 4) :=
  finalizeRaw (rDeduct (SchemaFormula.iff (.var 0) (.or (.var 1) (.var 2)))
    (rDeduct (.imp (.var 1) (.var 3))
      (rDeduct (.imp (.var 2) (.var 3)) (rDeduct (.var 0) rawOrElimDef))))

/-- Verification of `schemaOrElimDef`. -/
theorem checkSchemaB_schemaOrElimDef :
    checkSchemaB schemaOrElimDef
      (.imp (SchemaFormula.iff (.var 0) (.or (.var 1) (.var 2)))
        (.imp (.imp (.var 1) (.var 3))
          (.imp (.imp (.var 2) (.var 3)) (.imp (.var 0) (.var 3))))) = true :=
  checkSchemaB_finalizeRaw (provesRaw_rDeduct (provesRaw_rDeduct (provesRaw_rDeduct
    (provesRaw_rDeduct provesRaw_rawOrElimDef))))

private def rawImpAndElimR {k : ℕ} (A B C : SchemaFormula k) : RawProof k :=
  let p1 := rHyp [] (.imp A (.imp C .falsum))
  let p2 := rHyp p1.fst A
  let p3 := rHyp p2.fst (.and B C)
  let p4 := rMp p3.fst p2.snd p1.snd
  let p5 := rAxMp p4.fst (.andElimR B C) p3.snd
  (rMp p5.fst p5.snd p4.snd).fst

private theorem provesRaw_rawImpAndElimR {k : ℕ} {Γ : List (SchemaFormula k)}
    {A B C : SchemaFormula k}
    (h1 : .imp A (.imp C .falsum) ∈ Γ) (h2 : A ∈ Γ) (h3 : .and B C ∈ Γ) :
    ProvesRaw Γ (rawImpAndElimR A B C) .falsum := by
  unfold rawImpAndElimR
  obtain ⟨hv1, r1, _⟩ := rHyp_spec (.imp A (.imp C .falsum)) (validRaw_nil Γ) h1
  obtain ⟨hv2, r2, hk2⟩ := rHyp_spec A hv1 h2
  obtain ⟨hv3, r3, hk3⟩ := rHyp_spec (.and B C) hv2 h3
  obtain ⟨hv4, r4, _, hk4⟩ := rMp_spec hv3 (hk3 _ _ r2) (hk3 _ _ (hk2 _ _ r1))
  obtain ⟨hv5, r5, _, hk5⟩ := rAxMp_spec (.andElimR B C) hv4 (hk4 _ _ r3) rfl
  obtain ⟨hv6, r6, heq6, _⟩ := rMp_spec hv5 r5 (hk5 _ _ r4)
  exact provesRaw_of_has hv6 (heq6 ▸ r6)

private def rawPHPHoleAL : RawProof 4 :=
  let p1 := rHyp [] (.imp (.var 0) (.imp (.var 1) .falsum))
  let p2 := rHyp p1.fst (.var 0)
  (rMp p2.fst p2.snd p1.snd).fst

private theorem provesRaw_rawPHPHoleAL :
    ProvesRaw
      [.var 0, .imp (.var 0) (.imp (.var 3) .falsum), .imp (.var 0) (.imp (.var 1) .falsum)]
      rawPHPHoleAL (.imp (.var 1) .falsum) := by
  unfold rawPHPHoleAL
  set Γ : List (SchemaFormula 4) :=
    [.var 0, .imp (.var 0) (.imp (.var 3) .falsum), .imp (.var 0) (.imp (.var 1) .falsum)]
  obtain ⟨hv1, h1, _⟩ := rHyp_spec (.imp (.var 0) (.imp (.var 1) .falsum))
    (validRaw_nil Γ) (by simp [Γ])
  obtain ⟨hv2, h2, hk2⟩ := rHyp_spec (.var 0) hv1 (by simp [Γ])
  obtain ⟨hv3, h3, heq3, _⟩ := rMp_spec hv2 h2 (hk2 _ _ h1)
  exact provesRaw_of_has hv3 (heq3 ▸ h3)

/-- Verified schema for `(a₁ → a₂ → ⊥) → (a₁ → c → ⊥) → a₁ → (a₂ ∨ (b₂ ∧ c)) → ⊥`. -/
def schemaPHPHoleA : List (SchemaFormula 4 × SchemaStep 4) :=
  finalizeRaw (rDeduct (.imp (.var 0) (.imp (.var 1) .falsum))
    (rDeduct (.imp (.var 0) (.imp (.var 3) .falsum))
      (rDeduct (.var 0)
        (rawOrElimAppend (.var 1) (.and (.var 2) (.var 3)) .falsum
          rawPHPHoleAL
          (rDeduct (.and (.var 2) (.var 3)) (rawImpAndElimR (.var 0) (.var 2) (.var 3)))))))

/-- Verification of `schemaPHPHoleA`. -/
theorem checkSchemaB_schemaPHPHoleA :
    checkSchemaB schemaPHPHoleA
      (.imp (.imp (.var 0) (.imp (.var 1) .falsum))
        (.imp (.imp (.var 0) (.imp (.var 3) .falsum))
          (.imp (.var 0) (.imp (.or (.var 1) (.and (.var 2) (.var 3))) .falsum)))) = true :=
  checkSchemaB_finalizeRaw (provesRaw_rDeduct (provesRaw_rDeduct (provesRaw_rDeduct
    (provesRaw_orElim_append provesRaw_rawPHPHoleAL
      (provesRaw_rDeduct (provesRaw_rawImpAndElimR (by simp) (by simp) (by simp)))))))

private def rawPHPHoleBCR : RawProof 4 :=
  let b₁ : SchemaFormula 4 := .var 1; let b₂ : SchemaFormula 4 := .var 2
  let c : SchemaFormula 4 := .var 3
  let p1 := rHyp [] (.imp b₁ (.imp b₂ .falsum))
  let p2 := rHyp p1.fst (.and b₁ c)
  let p3 := rHyp p2.fst (.and b₂ c)
  let p4 := rAxMp p3.fst (.andElimL b₁ c) p2.snd
  let p5 := rMp p4.fst p4.snd p1.snd
  let p6 := rAxMp p5.fst (.andElimL b₂ c) p3.snd
  (rMp p6.fst p6.snd p5.snd).fst

private theorem provesRaw_rawPHPHoleBCR :
    ProvesRaw
      [.and (.var 2) (.var 3), .and (.var 1) (.var 3), .imp (.var 1) (.imp (.var 2) .falsum),
        .imp (.var 0) (.imp (.var 3) .falsum)]
      rawPHPHoleBCR .falsum := by
  unfold rawPHPHoleBCR
  set b₁ : SchemaFormula 4 := .var 1; set b₂ : SchemaFormula 4 := .var 2
  set c : SchemaFormula 4 := .var 3
  set Γ : List (SchemaFormula 4) :=
    [.and b₂ c, .and b₁ c, .imp b₁ (.imp b₂ .falsum), .imp (.var 0) (.imp c .falsum)]
  obtain ⟨hv1, h1, _⟩ := rHyp_spec (.imp b₁ (.imp b₂ .falsum)) (validRaw_nil Γ) (by simp [Γ])
  obtain ⟨hv2, h2, hk2⟩ := rHyp_spec (.and b₁ c) hv1 (by simp [Γ])
  obtain ⟨hv3, h3, hk3⟩ := rHyp_spec (.and b₂ c) hv2 (by simp [Γ])
  obtain ⟨hv4, h4, _, hk4⟩ := rAxMp_spec (.andElimL b₁ c) hv3 (hk3 _ _ h2) rfl
  obtain ⟨hv5, h5, _, hk5⟩ := rMp_spec hv4 h4 (hk4 _ _ (hk3 _ _ (hk2 _ _ h1)))
  obtain ⟨hv6, h6, _, hk6⟩ := rAxMp_spec (.andElimL b₂ c) hv5 (hk5 _ _ (hk4 _ _ h3)) rfl
  obtain ⟨hv7, h7, heq7, _⟩ := rMp_spec hv6 h6 (hk6 _ _ h5)
  exact provesRaw_of_has hv7 (heq7 ▸ h7)

/-- Verified schema for `(a₂ → c → ⊥) → (b₁ → b₂ → ⊥) → (b₁ ∧ c) → (a₂ ∨ (b₂ ∧ c)) → ⊥`. -/
def schemaPHPHoleBC : List (SchemaFormula 4 × SchemaStep 4) :=
  finalizeRaw (rDeduct (.imp (.var 0) (.imp (.var 3) .falsum))
    (rDeduct (.imp (.var 1) (.imp (.var 2) .falsum))
      (rDeduct (.and (.var 1) (.var 3))
        (rawOrElimAppend (.var 0) (.and (.var 2) (.var 3)) .falsum
          (rDeduct (.var 0) (rawImpAndElimR (.var 0) (.var 1) (.var 3)))
          (rDeduct (.and (.var 2) (.var 3)) rawPHPHoleBCR)))))

/-- Verification of `schemaPHPHoleBC`. -/
theorem checkSchemaB_schemaPHPHoleBC :
    checkSchemaB schemaPHPHoleBC
      (.imp (.imp (.var 0) (.imp (.var 3) .falsum))
        (.imp (.imp (.var 1) (.imp (.var 2) .falsum))
          (.imp (.and (.var 1) (.var 3))
            (.imp (.or (.var 0) (.and (.var 2) (.var 3))) .falsum)))) = true :=
  checkSchemaB_finalizeRaw (provesRaw_rDeduct (provesRaw_rDeduct (provesRaw_rDeduct
    (provesRaw_orElim_append
      (provesRaw_rDeduct (provesRaw_rawImpAndElimR (by simp) (by simp) (by simp)))
      (provesRaw_rDeduct provesRaw_rawPHPHoleBCR)))))

/-! ### Cook's stage-reduction `QBF-eFrege` refutation of `PHP^{n+1}_n` -/

/-- Symbolic upper bound on the token-size sum of any schema used in Cook's PHP refutation. -/
abbrev phpMaxSchemaTok : ℕ :=
  (schemaExtNeg1.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum +
  (schemaExtNeg2.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum +
  (schemaPHPHoleA.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum +
  (schemaPHPHoleBC.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum +
  (schemaOrElimDef.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum +
  (schemaContraSymm.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum +
  (schemaIffMpL.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum + 100

/-- Symbolic upper bound on the line count of any schema used in Cook's PHP refutation. -/
abbrev phpMaxSchemaLen : ℕ :=
  schemaExtNeg1.length + schemaExtNeg2.length + schemaPHPHoleA.length +
  schemaPHPHoleBC.length + schemaOrElimDef.length + schemaContraSymm.length +
  schemaIffMpL.length + 50

/-- `phpMaxSchemaTok` is at least `100`. -/
theorem phpMaxSchemaTok_ge : 100 ≤ phpMaxSchemaTok := by
  dsimp only [phpMaxSchemaTok]; omega

/-- `phpMaxSchemaLen` is at least `50`. -/
theorem phpMaxSchemaLen_ge : 50 ≤ phpMaxSchemaLen := by
  dsimp only [phpMaxSchemaLen]; omega

/-- Token-sum bound for `schemaExtNeg1`. -/
theorem phpTok_schemaExtNeg1_le :
    (schemaExtNeg1.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum ≤ phpMaxSchemaTok := by
  dsimp only [phpMaxSchemaTok]; omega

/-- Token-sum bound for `schemaExtNeg2`. -/
theorem phpTok_schemaExtNeg2_le :
    (schemaExtNeg2.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum ≤ phpMaxSchemaTok := by
  dsimp only [phpMaxSchemaTok]; omega

/-- Token-sum bound for `schemaPHPHoleA`. -/
theorem phpTok_schemaPHPHoleA_le :
    (schemaPHPHoleA.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum ≤ phpMaxSchemaTok := by
  dsimp only [phpMaxSchemaTok]; omega

/-- Token-sum bound for `schemaPHPHoleBC`. -/
theorem phpTok_schemaPHPHoleBC_le :
    (schemaPHPHoleBC.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum ≤ phpMaxSchemaTok := by
  dsimp only [phpMaxSchemaTok]; omega

/-- Token-sum bound for `schemaOrElimDef`. -/
theorem phpTok_schemaOrElimDef_le :
    (schemaOrElimDef.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum ≤ phpMaxSchemaTok := by
  dsimp only [phpMaxSchemaTok]; omega

/-- Token-sum bound for `schemaContraSymm`. -/
theorem phpTok_schemaContraSymm_le :
    (schemaContraSymm.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum ≤
      phpMaxSchemaTok := by
  dsimp only [phpMaxSchemaTok]; omega

/-- Token-sum bound for `schemaIffMpL`. -/
theorem phpTok_schemaIffMpL_le :
    (schemaIffMpL.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum ≤ phpMaxSchemaTok := by
  dsimp only [phpMaxSchemaTok]; omega

/-- Line-count bound for `instSchema schemaExtNeg1`. -/
theorem length_instSchema_schemaExtNeg1_le (env : Fin 4 → Formula ℕ) (off : ℕ) :
    (instSchema schemaExtNeg1 env off).length ≤ phpMaxSchemaLen := by
  rw [length_instSchema]; dsimp only [phpMaxSchemaLen]; omega

/-- Line-count bound for `instSchema schemaExtNeg2`. -/
theorem length_instSchema_schemaExtNeg2_le (env : Fin 4 → Formula ℕ) (off : ℕ) :
    (instSchema schemaExtNeg2 env off).length ≤ phpMaxSchemaLen := by
  rw [length_instSchema]; dsimp only [phpMaxSchemaLen]; omega

/-- Line-count bound for `instSchema schemaPHPHoleA`. -/
theorem length_instSchema_schemaPHPHoleA_le (env : Fin 4 → Formula ℕ) (off : ℕ) :
    (instSchema schemaPHPHoleA env off).length ≤ phpMaxSchemaLen := by
  rw [length_instSchema]; dsimp only [phpMaxSchemaLen]; omega

/-- Line-count bound for `instSchema schemaPHPHoleBC`. -/
theorem length_instSchema_schemaPHPHoleBC_le (env : Fin 4 → Formula ℕ) (off : ℕ) :
    (instSchema schemaPHPHoleBC env off).length ≤ phpMaxSchemaLen := by
  rw [length_instSchema]; dsimp only [phpMaxSchemaLen]; omega

/-- Line-count bound for `instSchema schemaOrElimDef`. -/
theorem length_instSchema_schemaOrElimDef_le (env : Fin 4 → Formula ℕ) (off : ℕ) :
    (instSchema schemaOrElimDef env off).length ≤ phpMaxSchemaLen := by
  rw [length_instSchema]; dsimp only [phpMaxSchemaLen]; omega

/-- Line-count bound for `instSchema schemaContraSymm`. -/
theorem length_instSchema_schemaContraSymm_le (env : Fin 2 → Formula ℕ) (off : ℕ) :
    (instSchema schemaContraSymm env off).length ≤ phpMaxSchemaLen := by
  rw [length_instSchema]; dsimp only [phpMaxSchemaLen]; omega

/-- Line-count bound for `instSchema schemaIffMpL`. -/
theorem length_instSchema_schemaIffMpL_le (env : Fin 2 → Formula ℕ) (off : ℕ) :
    (instSchema schemaIffMpL env off).length ≤ phpMaxSchemaLen := by
  rw [length_instSchema]; dsimp only [phpMaxSchemaLen]; omega

/-- Uniform formula-size upper bound for Cook's stage-reduction formulas. -/
abbrev phpSizeBound (n : ℕ) : ℕ :=
  (500 + 7 * phpMaxSchemaTok) * (n + 1) + 500 + 7 * phpMaxSchemaTok

/-- Lower bound `1200 * (n + 1) + 1200 ≤ phpSizeBound n`. -/
theorem phpSizeBound_ge_1200 (n : ℕ) : 1200 * (n + 1) + 1200 ≤ phpSizeBound n := by
  have hTok := phpMaxSchemaTok_ge
  change 1200 * (n + 1) + 1200 ≤ (500 + 7 * phpMaxSchemaTok) * (n + 1) + 500 + 7 * phpMaxSchemaTok
  nlinarith

/-- Lower bound `500 * (n + 1) + 500 ≤ phpSizeBound n`. -/
theorem phpSizeBound_ge_500 (n : ℕ) : 500 * (n + 1) + 500 ≤ phpSizeBound n := by
  have := phpSizeBound_ge_1200 n; omega

/-- Per-pigeon line-count upper bound in Step B of Cook's stage reduction. -/
abbrev phpPigeonStepBound (n : ℕ) : ℕ :=
  (80 + 2 * phpMaxSchemaLen) * (n + 1) ^ 2 + (120 + 2 * phpMaxSchemaLen) * (n + 1)

/-- Lower bound on `phpPigeonStepBound n`. -/
theorem phpPigeonStepBound_ge (n : ℕ) :
    180 * (n + 1) ^ 2 + 120 * (n + 1) + 2 * (n + 1) * phpMaxSchemaLen ≤
      phpPigeonStepBound n := by
  have hMS := phpMaxSchemaLen_ge
  change _ ≤ (80 + 2 * phpMaxSchemaLen) * (n + 1) ^ 2 + (120 + 2 * phpMaxSchemaLen) * (n + 1)
  generalize phpMaxSchemaLen = K at hMS ⊢
  nlinarith

/-- Per-triple line-count upper bound in Step C of Cook's stage reduction. -/
abbrev phpHoleStepBound : ℕ := 140 + 6 * phpMaxSchemaLen

/-- Per-stage line-count coefficient in Cook's stage reduction. -/
abbrev phpStageStepBound : ℕ := 400 + 10 * phpMaxSchemaLen

/-- Variable ID for stage `s`, pigeon `i`, hole `j` in Cook's reduction (`s = 0` is `phpVar`). -/
@[expose] def stageVar (n s i j : ℕ) : ℕ := s * ((n + 1) * n) + i * n + j

/-- Stage-0 variables coincide with `phpVar`. -/
@[simp] theorem stageVar_zero (n i j : ℕ) : stageVar n 0 i j = phpVar n i j := by
  simp [stageVar, phpVar]

/-- Stage-`s` pigeon formula for pigeon `i` (`m = n - s` remaining holes). -/
@[expose] def phpPigeonFormula (n s i : ℕ) : Formula ℕ :=
  imps ((List.range (n - s)).map fun j ↦ Proposition.neg (.atom (stageVar n s i j))) .falsum

/-- At stage `n`, every pigeon formula collapses to `⊥`. -/
@[simp] theorem phpPigeonFormula_self (n i : ℕ) : phpPigeonFormula n n i = .falsum := by
  simp [phpPigeonFormula]

/-- Stage-`(s + 1)` pigeon formula written with antecedent count `n - s - 1`. -/
theorem phpPigeonFormula_succ_eq (n s i : ℕ) :
    phpPigeonFormula n (s + 1) i =
      imps ((List.range (n - s - 1)).map fun j ↦
        Proposition.neg (.atom (stageVar n (s + 1) i j))) .falsum := rfl

/-- Stage-`s` hole formula for pigeons `i < i'` and hole `j`. -/
@[expose] def phpHoleFormula (n s i i' j : ℕ) : Formula ℕ :=
  .imp (.atom (stageVar n s i j)) (.imp (.atom (stageVar n s i' j)) .falsum)

/-- Upper bound on `stageVar n s i j`. -/
theorem stageVar_lt {n s i j : ℕ} (hi : i < n + 1) (hj : j < n) :
    stageVar n s i j < (s + 1) * ((n + 1) * n) := by
  unfold stageVar
  have h1 : i * n + j < (i + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (i + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right n hi
  have h3 : (s + 1) * ((n + 1) * n) = s * ((n + 1) * n) + (n + 1) * n := by ring
  omega

/-- Formula-size sum of `t` negated stage variables. -/
theorem sum_neg_stageVar (n s i t : ℕ) :
    (((List.range t).map fun j ↦
      Proposition.neg (.atom (stageVar n s i j))).map formulaSize).sum = 3 * t := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, iht,
      List.map_singleton, List.map_singleton, List.sum_cons, List.sum_nil]
    have h3 : formulaSize (Proposition.neg (.atom (stageVar n s i t))) = 3 := rfl
    rw [h3]; omega

/-- Formula-size upper bound for `phpPigeonFormula n s i`. -/
theorem formulaSize_phpPigeonFormula (n s i : ℕ) :
    formulaSize (phpPigeonFormula n s i) ≤ 4 * (n - s) + 1 := by
  unfold phpPigeonFormula
  rw [formulaSize_imps, List.length_map, List.length_range, sum_neg_stageVar]
  simp only [formulaSize_falsum]; omega

/-- Variable upper bound for `phpPigeonFormula n s i`. -/
theorem formulaVars_phpPigeonFormula {n s i : ℕ} (hi : i < n + 1) :
    ∀ v ∈ formulaVars (phpPigeonFormula n s i), v < (s + 2) * ((n + 1) * n) := by
  intro v hv
  unfold phpPigeonFormula at hv
  rw [formulaVars_imps] at hv
  rcases List.mem_append.1 hv with hL | hR
  · obtain ⟨_, hf, hvf⟩ := List.mem_flatMap.1 hL
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    simp only [List.mem_range] at hj
    simp only [formulaVars_neg, formulaVars_atom, List.mem_singleton] at hvf
    subst hvf
    exact (stageVar_lt (n := n) (s := s) hi (by omega)).trans
      (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega)))
  · simp at hR

/-- Inductive stage invariant for Cook's `QBF-eFrege` refutation of `phpPCNF n`. -/
structure PHPStageState (n s : ℕ) (ls : List (Formula ℕ × QBFeFregeStep)) : Prop where
  deriv : IsQBFeFregeDeriv (phpPCNF n) ls
  varsLt : ∀ e ∈ ls, ∀ v ∈ formulaVars e.1, v < (s + 1) * ((n + 1) * n)
  extsLt : ∀ p ∈ extVarsBefore ls ls.length, p.1 < (s + 1) * ((n + 1) * n)
  sizeLt : ∀ e ∈ ls, formulaSize e.1 ≤ phpSizeBound n
  noUR : ∀ e ∈ ls, ∀ i u b, e.2 ≠ .univRed i u b
  extLv : ∀ e ∈ ls, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1
  defined : ∀ s' ≤ s, ∀ i < n - s' + 1, ∀ j < n - s',
    varDefinedWithExtB (phpPCNF n) (extVarsBefore ls ls.length) (stageVar n s' i j) = true ∧
    varLevelWithExt (phpPCNF n) (extVarsBefore ls ls.length) (stageVar n s' i j) ≤ 1
  pigeon : ∀ i < n - s + 1, ∃ idx < ls.length,
    (ls.getD idx (.falsum, .hyp 0)).1 = phpPigeonFormula n s i
  hole : ∀ i i' j, i < i' → i' < n - s + 1 → j < n - s → ∃ idx < ls.length,
    (ls.getD idx (.falsum, .hyp 0)).1 = phpHoleFormula n s i i' j
  lenBound : ls.length ≤ (n + 1) ^ 3 + s * (phpStageStepBound * (n + 1) ^ 3)

/-- Helper: append a verified schema instance preserving all `PHPStageState` side conditions. -/
theorem append_instSchema_php {n s : ℕ} {ls : List (Formula ℕ × QBFeFregeStep)}
    {k : ℕ} {sc : List (SchemaFormula k × SchemaStep k)} {goal : SchemaFormula k}
    (hd : IsQBFeFregeDeriv (phpPCNF n) ls)
    (hsc : checkSchemaB sc goal = true) (env : Fin k → Formula ℕ)
    (hV : ∀ i, ∀ v ∈ formulaVars (env i), v < (s + 1) * ((n + 1) * n))
    (hSz : ∀ i, formulaSize (env i) ≤ 8)
    (hScSz : (sc.map fun p ↦ formulaSize (p.1.inst fun _ ↦ .falsum)).sum ≤ phpMaxSchemaTok) :
    let ls' := ls ++ instSchema sc env ls.length
    IsQBFeFregeDeriv (phpPCNF n) ls' ∧
      (ls'.getD (ls'.length - 1) (.falsum, .hyp 0)).1 = goal.inst env ∧
      (∀ e ∈ instSchema sc env ls.length, ∀ v ∈ formulaVars e.1, v < (s + 1) * ((n + 1) * n)) ∧
      (∀ e ∈ instSchema sc env ls.length, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ instSchema sc env ls.length, ∀ i u b, e.2 ≠ .univRed i u b) ∧
      (∀ e ∈ instSchema sc env ls.length, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore ls' ls'.length = extVarsBefore ls ls.length := by
  obtain ⟨hd', hlast⟩ := isQBFeFregeDeriv_append_instSchema hd hsc env
  refine ⟨hd', hlast,
    fun e he ↦ (formulaVars_instSchema he hV hSz).1,
    fun e he ↦ (formulaVars_instSchema he hV hSz).2.trans (by
      have h9 := Nat.mul_le_mul_right 9 hScSz
      change _ ≤ (500 + 7 * phpMaxSchemaTok) * (n + 1) + 500 + 7 * phpMaxSchemaTok
      generalize phpMaxSchemaTok = K at h9 ⊢
      nlinarith),
    fun e he i u b ↦ (step_clean_instSchema he).1 i u b,
    fun e he x lv θ h ↦ absurd h ((step_clean_instSchema he).2 x lv θ),
    extVarsBefore_append_of_no_ext fun e he ↦ (step_clean_instSchema he).2⟩

/-- Helper: 5-line transitivity `(a → b) → (b → c) → (a → c)` in `QBF-eFrege`. -/
@[expose] def chunkTrans (a b c : Formula ℕ) (iAB iBC off : ℕ) :
    List (Formula ℕ × QBFeFregeStep) :=
  [(.imp (.imp b c) (.imp a (.imp b c)), .ax (.k (.imp b c) a)),
   (.imp a (.imp b c), .mp iBC off),
   (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)), .ax (.s a b c)),
   (.imp (.imp a b) (.imp a c), .mp (off + 1) (off + 2)),
   (.imp a c, .mp iAB (off + 3))]

/-- Line count of `chunkTrans`. -/
@[simp] theorem length_chunkTrans (a b c : Formula ℕ) (iAB iBC off : ℕ) :
    (chunkTrans a b c iAB iBC off).length = 5 := rfl

/-- Variable upper bound for `chunkTrans`. -/
theorem formulaVars_chunkTrans {a b c : Formula ℕ} {iAB iBC off B : ℕ}
    (ha : ∀ v ∈ formulaVars a, v < B) (hb : ∀ v ∈ formulaVars b, v < B)
    (hc : ∀ v ∈ formulaVars c, v < B) :
    ∀ e ∈ chunkTrans a b c iAB iBC off, ∀ v ∈ formulaVars e.1, v < B := by
  have impLt {x y} (hx : ∀ v ∈ formulaVars x, v < B) (hy : ∀ v ∈ formulaVars y, v < B) :
      ∀ v ∈ formulaVars (.imp x y), v < B := fun v hv ↦
    (List.mem_append.1 (by simpa using hv)).elim (hx v) (hy v)
  intro e he
  simp only [chunkTrans, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact impLt (impLt hb hc) (impLt ha (impLt hb hc))
  · exact impLt ha (impLt hb hc)
  · exact impLt (impLt ha (impLt hb hc)) (impLt (impLt ha hb) (impLt ha hc))
  · exact impLt (impLt ha hb) (impLt ha hc)
  · exact impLt ha hc

/-- Formula-size upper bound for `chunkTrans`. -/
theorem formulaSize_chunkTrans {a b c : Formula ℕ} {iAB iBC off : ℕ}
    {e : Formula ℕ × QBFeFregeStep} (he : e ∈ chunkTrans a b c iAB iBC off) :
    formulaSize e.1 ≤ 6 + 3 * formulaSize a + 2 * formulaSize b + 2 * formulaSize c := by
  simp only [chunkTrans, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    simp only [formulaSize_imp] <;> omega

/-- `chunkTrans` contains neither universal reductions nor extension steps. -/
theorem step_clean_chunkTrans {a b c : Formula ℕ} {iAB iBC off : ℕ}
    {e : Formula ℕ × QBFeFregeStep} (he : e ∈ chunkTrans a b c iAB iBC off) :
    (∀ i u b', e.2 ≠ .univRed i u b') ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := by
  simp only [chunkTrans, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

/-- Soundness and length of `chunkTrans`. -/
theorem isQBFeFregeDeriv_append_chunkTrans {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (hd : IsQBFeFregeDeriv Φ ls)
    (a b c : Formula ℕ) {iAB iBC : ℕ} (h1 : iAB < ls.length) (h2 : iBC < ls.length)
    (hAB : (ls.getD iAB (.falsum, .hyp 0)).1 = .imp a b)
    (hBC : (ls.getD iBC (.falsum, .hyp 0)).1 = .imp b c) :
    let ls' := ls ++ chunkTrans a b c iAB iBC ls.length
    IsQBFeFregeDeriv Φ ls' ∧ (chunkTrans a b c iAB iBC ls.length).length = 5 ∧
      (ls'.getD (ls'.length - 1) (.falsum, .hyp 0)).1 = .imp a c := by
  obtain ⟨hd0, hg0⟩ := isQBFeFregeDeriv_append_ax hd (.k (.imp b c) a)
  obtain ⟨hd1, hg1⟩ := isQBFeFregeDeriv_append_mp hd0 (i := iBC) (j := ls.length)
    (by simp; omega) (by simp) (by rw [getD_append_left h2]; exact hBC) hg0
  have hl1 : (ls ++ [((FregeAxiomTag.k (.imp b c) a).formula,
      QBFeFregeStep.ax (.k (.imp b c) a))]).length = ls.length + 1 := by simp
  rw [hl1] at hg1
  obtain ⟨hd2, hg2⟩ := isQBFeFregeDeriv_append_ax hd1 (.s a b c)
  have hl2 : (ls ++ [((FregeAxiomTag.k (.imp b c) a).formula,
        QBFeFregeStep.ax (.k (.imp b c) a))] ++
      [(Formula.imp a (.imp b c), QBFeFregeStep.mp iBC ls.length)]).length = ls.length + 2 := by
    simp
  rw [hl2] at hg2
  obtain ⟨hd3, hg3⟩ := isQBFeFregeDeriv_append_mp hd2 (i := ls.length + 1) (j := ls.length + 2)
    (by simp) (by simp) (by rw [getD_append_left (by simp)]; exact hg1) hg2
  have hl3 : (ls ++ [((FregeAxiomTag.k (.imp b c) a).formula,
        QBFeFregeStep.ax (.k (.imp b c) a))] ++
      [(Formula.imp a (.imp b c), QBFeFregeStep.mp iBC ls.length)] ++
      [((FregeAxiomTag.s a b c).formula,
        QBFeFregeStep.ax (.s a b c))]).length = ls.length + 3 := by simp
  rw [hl3] at hg3
  obtain ⟨hd4, hg4⟩ := isQBFeFregeDeriv_append_mp hd3 (i := iAB) (j := ls.length + 3)
    (by simp; omega) (by simp)
    (by rw [getD_append_left (by simp; omega), getD_append_left (by simp; omega),
      getD_append_left (by simp; omega), getD_append_left h1]; exact hAB) hg3
  have heq : ls ++ chunkTrans a b c iAB iBC ls.length =
      ls ++ [((FregeAxiomTag.k (.imp b c) a).formula, .ax (.k (.imp b c) a))] ++
        [(.imp a (.imp b c), .mp iBC ls.length)] ++
        [((FregeAxiomTag.s a b c).formula, .ax (.s a b c))] ++
        [(.imp (.imp a b) (.imp a c), .mp (ls.length + 1) (ls.length + 2))] ++
        [(.imp a c, .mp iAB (ls.length + 3))] := by
    simp [chunkTrans, List.append_assoc]
  rw [heq]
  refine ⟨hd4, rfl, ?_⟩
  simp [List.length_append]

/-- Stage 0 base case: load all axioms of `phpPCNF n` via `.hyp` steps. -/
theorem phpStageState_zero (n : ℕ) (hn : 1 ≤ n) :
    ∃ ls, PHPStageState n 0 ls := by
  let ls : List (Formula ℕ × QBFeFregeStep) :=
    ((phpPCNF n).matrix.zipIdx).map fun p ↦ (clauseToFormula p.1, .hyp p.2)
  have hlen : ls.length = (phpPCNF n).matrix.length := by simp [ls]
  have hd : IsQBFeFregeDeriv (phpPCNF n) ls := by
    intro item hitem
    obtain ⟨_, hk, hget⟩ := List.mem_zipIdx hitem
    simp only [Nat.zero_add] at hk
    simp only [Nat.sub_zero] at hget
    have hkM : item.2 < (phpPCNF n).matrix.length := by rw [← hlen]; exact hk
    have hlk : ls[item.2] = (clauseToFormula ((phpPCNF n).matrix[item.2]), .hyp item.2) := by
      simp [ls, List.getElem_zipIdx]
    have hitemEq : item = (ls[item.2], item.2) := Prod.ext hget rfl
    rw [hitemEq, hlk, checkQBFeFregeStepB_hyp, List.getD_eq_getElem _ _ hkM]
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true hkM, decide_eq_true rfl⟩
  have hExts : extVarsBefore ls ls.length = [] :=
    extVarsBefore_eq_nil_of_no_ext fun e he ↦ by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take he); simp
  have hmemMat : ∀ e ∈ ls, ∃ c ∈ (phpPCNF n).matrix, e.1 = clauseToFormula c := fun e he ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨_, hlt, hpeq⟩ := List.mem_zipIdx hp
    simp only [Nat.zero_add] at hlt
    simp only [Nat.sub_zero] at hpeq
    exact ⟨p.1, hpeq ▸ List.getElem_mem hlt, rfl⟩
  have hvars : ∀ e ∈ ls, ∀ v ∈ formulaVars e.1, v < (n + 1) * n := fun e he v hv ↦ by
    obtain ⟨c, hc, hce⟩ := hmemMat e he
    rw [hce] at hv
    have hvC : v ∈ (phpPCNF n).matrix.vars := by
      obtain ⟨b, hb⟩ := mem_formulaVars_clauseToFormula.1 hv
      exact CNF.mem_vars.2 ⟨c, hc, b, hb⟩
    have hvΦ := (phpPCNF_wellFormed n).2.2.2 v hvC
    rwa [phpPCNF_vars_of_pos (by omega), List.mem_range] at hvΦ
  have hsz : ∀ e ∈ ls, formulaSize e.1 ≤ phpSizeBound n := fun e he ↦ by
    obtain ⟨c, hc, hce⟩ := hmemMat e he; rw [hce]
    have htok := length_formulaToTokens_clauseToFormula_le c
    rw [length_formulaToTokens_eq] at htok
    have hc' : ∃ d ∈ CNF.pigeonhole (n + 1) n,
        c = d.relabel (fun p ↦ phpVar n p.1.val p.2.val) := by
      simp only [phpPCNF_matrix, CNF.relabel] at hc
      obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hc; exact ⟨d, hd', rfl⟩
    obtain ⟨d, hd', rfl⟩ := hc'
    have hcl : (d.relabel (fun p ↦ phpVar n p.1.val p.2.val)).length ≤ max n 2 := by
      simpa using CNF.length_le_of_mem_pigeonhole hd'
    have hM : max n 2 ≤ n + 2 := max_le (by omega) (by omega)
    have hPB : 500 * (n + 1) ≤ phpSizeBound n := by
      have := phpSizeBound_ge_500 n; omega
    omega
  refine ⟨ls, ⟨hd, fun e he v hv ↦ by simpa using hvars e he v hv,
    fun p hp ↦ by rw [hExts] at hp; simp at hp,
    hsz,
    fun e he i u b ↦ by obtain ⟨p, _, rfl⟩ := List.mem_map.1 he; simp,
    fun e he x lv θ h ↦ by obtain ⟨p, _, rfl⟩ := List.mem_map.1 he; simp at h,
    fun s' hs' i hi j hj ↦ ?_,
    fun i hi ↦ ?_,
    fun i i' j hii' hi' hj ↦ ?_,
    ?_⟩⟩
  · have hs0 : s' = 0 := Nat.eq_zero_of_le_zero hs'
    subst hs0; simp only [Nat.sub_zero] at hi hj
    have hn0 : n ≠ 0 := by omega
    have hv : stageVar n 0 i j ∈ (phpPCNF n).vars := by
      rw [phpPCNF_vars_of_pos hn0, List.mem_range]
      simpa using stageVar_lt (s := 0) hi hj
    have hlv : pcnfVarLevel (phpPCNF n) (stageVar n 0 i j) = 1 := by
      have h0 : 0 < (phpPCNF n).qprefix.length := by simp [hn0]
      have hmem0 : stageVar n 0 i j ∈ ((phpPCNF n).qprefix[0]).2 := by
        simpa [phpPCNF_qprefix, hn0] using
          (show stageVar n 0 i j ∈ List.range ((n + 1) * n) by rwa [← phpPCNF_vars_of_pos hn0])
      exact pcnfVarLevel_eq_of_mem_block (phpPCNF_wellFormed n) h0 hmem0
    rw [hExts, varDefinedWithExtB_nil, varLevelWithExt_nil, hlv]
    exact ⟨decide_eq_true hv, le_rfl⟩
  · simp only [Nat.sub_zero] at hi
    let fi : Fin (n + 1) := ⟨i, hi⟩
    have hcMem : (CNF.pigeonClause n fi).relabel (fun p ↦ phpVar n p.1.val p.2.val) ∈
        (phpPCNF n).matrix :=
      List.mem_map.2 ⟨CNF.pigeonClause n fi, CNF.mem_pigeonhole.2 (Or.inl ⟨fi, rfl⟩), rfl⟩
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hcMem
    refine ⟨k, by rw [hlen]; exact hk, ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
    simp only [ls, List.getElem_map, List.getElem_zipIdx, hget]
    have hnd : ((CNF.pigeonClause n fi).relabel (fun p ↦ phpVar n p.1.val p.2.val)).Nodup := by
      have h1 : (CNF.pigeonClause n fi).Nodup :=
        (List.nodup_finRange n).map fun a b h ↦ by simpa using h
      exact h1.map fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h ↦ by
        simp only [Prod.map, id, Prod.mk.injEq] at h
        exact Prod.ext (phpVar_injective n h.1) h.2
    rw [clauseToFormula_eq_of_nodup hnd]
    unfold phpPigeonFormula
    congr 1
    simp only [CNF.pigeonClause, Clause.relabel, List.map_map, Function.comp_def, Nat.sub_zero]
    refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
    simp [stageVar, phpVar, fi, Literal.negFormula, List.getElem_finRange]
  · simp only [Nat.sub_zero] at hi' hj
    let fi : Fin (n + 1) := ⟨i, hii'.trans hi'⟩
    let fi' : Fin (n + 1) := ⟨i', hi'⟩
    let fj : Fin n := ⟨j, hj⟩
    have hcMem : (CNF.holeClause fi fi' fj).relabel (fun p ↦ phpVar n p.1.val p.2.val) ∈
        (phpPCNF n).matrix :=
      List.mem_map.2 ⟨CNF.holeClause fi fi' fj,
        CNF.mem_pigeonhole.2 (Or.inr ⟨fi, fi', fj, hii', rfl⟩), rfl⟩
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hcMem
    refine ⟨k, by rw [hlen]; exact hk, ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
    simp only [ls, List.getElem_map, List.getElem_zipIdx, hget]
    have hne : phpVar n i j ≠ phpVar n i' j := fun heq ↦ by
      have := phpVar_injective n (a₁ := (fi, fj)) (a₂ := (fi', fj)) heq
      exact absurd (congrArg (fun p ↦ p.1.val) this) (Nat.ne_of_lt hii')
    rw [clauseToFormula_eq_of_nodup (by simp [CNF.holeClause, Clause.relabel, fi, fi', fj, hne])]
    unfold phpHoleFormula CNF.holeClause Clause.relabel
    simp [Literal.negFormula, stageVar, phpVar, fi, fi', fj]
    rfl
  · rw [hlen, Nat.zero_mul, Nat.add_zero]
    have h1 : (phpPCNF n).matrix.length = (CNF.pigeonhole (n + 1) n).length := by
      simp [phpPCNF_matrix, CNF.relabel]
    rw [h1]
    have h2 := CNF.length_pigeonhole_le (n + 1) n
    nlinarith

private theorem phpStageExt_preserve_defined {n s s' i j : ℕ}
    {ls ext : List (Formula ℕ × QBFeFregeStep)}
    (hd0 : varDefinedWithExtB (phpPCNF n) (extVarsBefore ls ls.length) (stageVar n s' i j) = true)
    (hlv0 : varLevelWithExt (phpPCNF n) (extVarsBefore ls ls.length) (stageVar n s' i j) ≤ 1)
    (hs' : s' ≤ s) (hi : i < n + 1) (hj : j < n)
    (hext : ∀ p ∈ extVarsBefore ext ext.length, (s + 1) * ((n + 1) * n) ≤ p.1) :
    varDefinedWithExtB (phpPCNF n) (extVarsBefore (ls ++ ext) (ls ++ ext).length)
      (stageVar n s' i j) = true ∧
    varLevelWithExt (phpPCNF n) (extVarsBefore (ls ++ ext) (ls ++ ext).length)
      (stageVar n s' i j) ≤ 1 := by
  rw [extVarsBefore_append_full]
  refine ⟨varDefinedWithExtB_append_left hd0, ?_⟩
  rw [varLevelWithExt_append_left]
  · exact hlv0
  · intro p hp heq
    have hlt := stageVar_lt (n := n) (s := s') hi hj
    have hle : (s' + 1) * ((n + 1) * n) ≤ (s + 1) * ((n + 1) * n) :=
      Nat.mul_le_mul_right _ (by omega)
    have := hext p hp; omega

/-- Step A of Cook's stage reduction: introduce extension variables `stageVar n (s + 1) i j` for
all `i < n - s` and `j < n - s - 1`. -/
theorem phpStageExt {n s : ℕ} (hs : s < n) {ls : List (Formula ℕ × QBFeFregeStep)}
    (hSt : PHPStageState n s ls) :
    let m := n - s
    let m' := m - 1
    let extSpec (i j : ℕ) : Formula ℕ × QBFeFregeStep :=
      let e := stageVar n (s + 1) i j
      let θ := Proposition.or (.atom (stageVar n s i j))
        (.and (.atom (stageVar n s i m')) (.atom (stageVar n s m j)))
      (formulaIff (.atom e) θ, .ext e 1 θ)
    let extPairs : List (ℕ × ℕ) :=
      (List.range m).flatMap fun i ↦ (List.range m').map fun j ↦ (i, j)
    let lsA : List (Formula ℕ × QBFeFregeStep) := ls ++ extPairs.map fun p ↦ extSpec p.1 p.2
    IsQBFeFregeDeriv (phpPCNF n) lsA ∧
    (∀ e ∈ lsA, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
    (∀ p ∈ extVarsBefore lsA lsA.length, p.1 < (s + 2) * ((n + 1) * n)) ∧
    (∀ e ∈ lsA, formulaSize e.1 ≤ phpSizeBound n) ∧
    (∀ e ∈ lsA, ∀ i u b, e.2 ≠ .univRed i u b) ∧
    (∀ e ∈ lsA, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
    (∀ s' ≤ s + 1, ∀ i < n - s' + 1, ∀ j < n - s',
      varDefinedWithExtB (phpPCNF n) (extVarsBefore lsA lsA.length) (stageVar n s' i j) = true ∧
      varLevelWithExt (phpPCNF n) (extVarsBefore lsA lsA.length) (stageVar n s' i j) ≤ 1) ∧
    (∀ i < m, ∀ j < m', ∃ idx < lsA.length,
      (lsA.getD idx (.falsum, .hyp 0)).1 =
        formulaIff (.atom (stageVar n (s + 1) i j))
          (.or (.atom (stageVar n s i j))
            (.and (.atom (stageVar n s i m')) (.atom (stageVar n s m j))))) ∧
    lsA.length ≤ ls.length + (n + 1) ^ 2 := by
  set m := n - s
  have hmPos : 1 ≤ m := by omega
  set m' := m - 1
  have hmEq : m = m' + 1 := by omega
  have hsubSucc : n - (s + 1) = m' := by omega
  -- Step A: introduce `m * m'` extension variables `stageVar n (s + 1) i j` (`i < m, j < m'`).
  let extSpec (i j : ℕ) : Formula ℕ × QBFeFregeStep :=
    let e := stageVar n (s + 1) i j
    let θ := Proposition.or (.atom (stageVar n s i j))
      (.and (.atom (stageVar n s i m')) (.atom (stageVar n s m j)))
    (formulaIff (.atom e) θ, .ext e 1 θ)
  let extPairs : List (ℕ × ℕ) :=
    (List.range m).flatMap fun i ↦ (List.range m').map fun j ↦ (i, j)
  let lsA : List (Formula ℕ × QBFeFregeStep) := ls ++ extPairs.map fun p ↦ extSpec p.1 p.2
  have hpw : ∀ (k : ℕ) (hk : k ≤ extPairs.length),
    let cur := ls ++ (extPairs.take k).map fun p ↦ extSpec p.1 p.2
    IsQBFeFregeDeriv (phpPCNF n) cur ∧
    (∀ e ∈ cur, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
    (∀ p ∈ extVarsBefore cur cur.length, p.1 < (s + 2) * ((n + 1) * n)) ∧
    (∀ e ∈ cur, formulaSize e.1 ≤ phpSizeBound n) ∧
    (∀ e ∈ cur, ∀ i u b, e.2 ≠ .univRed i u b) ∧
    (∀ e ∈ cur, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
    (∀ r (hr : r < k),
      let p := extPairs[r]'(Nat.lt_of_lt_of_le hr hk)
      (stageVar n (s + 1) p.1 p.2, 1) ∈ extVarsBefore cur cur.length) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simpa using hSt.deriv,
        fun e he v hv ↦ (hSt.varsLt e (by simpa using he) v hv).trans
          (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega))),
        fun p hp ↦ (hSt.extsLt p (by simpa using hp)).trans
          (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega))),
        fun e he ↦ hSt.sizeLt e (by simpa using he),
        fun e he ↦ hSt.noUR e (by simpa using he),
        fun e he ↦ hSt.extLv e (by simpa using he),
        fun r hr ↦ by omega⟩
    | succ k ih =>
      obtain ⟨hdC, hvC, heC, hsC, hnuC, helC, hprev⟩ := ih (Nat.le_of_succ_le hk)
      have hkLt : k < extPairs.length := hk
      set cur := ls ++ (extPairs.take k).map fun p ↦ extSpec p.1 p.2
      set pk := extPairs[k]
      have htake : extPairs.take (k + 1) = extPairs.take k ++ [pk] :=
        List.take_succ_eq_append_getElem hkLt
      have hcurSucc : ls ++ (extPairs.take (k + 1)).map (fun p ↦ extSpec p.1 p.2) =
          cur ++ [extSpec pk.1 pk.2] := by simp [cur, htake, List.append_assoc]
      have hpkMem : pk ∈ extPairs := List.getElem_mem hkLt
      have hpkBounds : pk.1 < m ∧ pk.2 < m' := by
        simp only [extPairs, List.mem_flatMap, List.mem_map, List.mem_range] at hpkMem
        obtain ⟨i, hi, j, hj, heq⟩ := hpkMem
        have := Prod.mk.inj heq; exact ⟨this.1 ▸ hi, this.2 ▸ hj⟩
      have hpkLt : ∀ r (hr : r < k),
          stageVar n (s + 1) (extPairs[r]'(hr.trans hkLt)).1 (extPairs[r]'(hr.trans hkLt)).2 <
            stageVar n (s + 1) pk.1 pk.2 := fun r hr ↦ by
        have hex : ∀ (a b : ℕ) (ha : a < extPairs.length) (hb : b < extPairs.length), a < b →
            (extPairs[a]).1 < (extPairs[b]).1 ∨
              ((extPairs[a]).1 = (extPairs[b]).1 ∧ (extPairs[a]).2 < (extPairs[b]).2) := by
          intro a b ha hb hab
          have hget : ∀ c (hc : c < extPairs.length),
              extPairs[c] = (c / m', c % m') := fun c hc ↦ by
            have hm'pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by
              rw [h0] at hpkBounds; omega
            have hlenE : extPairs.length = m * m' := by
              simp only [extPairs, List.length_flatMap,
                List.length_map, List.length_range, List.map_const', List.sum_replicate,
                smul_eq_mul]
            have hdiv : c / m' < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
            have hmod : c % m' < m' := Nat.mod_lt c hm'pos
            have heqC : c = (c / m') * m' + c % m' := by
              rw [Nat.mul_comm (c / m') m']; exact (Nat.div_add_mod c m').symm
            -- Direct characterization of flatMap indexing
            have haux : ∀ (M : ℕ) (c : ℕ), c < M * m' →
                ((List.range M).flatMap fun i ↦ (List.range m').map fun j ↦ (i, j)).getD c (0, 0) =
                  (c / m', c % m') := fun M ↦ by
              induction M with
              | zero => intro c hc0; simp at hc0
              | succ M ihM =>
                intro c hcM
                rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
                have hlenM : ((List.range M).flatMap fun i ↦
                    (List.range m').map fun j ↦ (i, j)).length = M * m' := by
                  simp only [List.length_flatMap, List.length_map, List.length_range,
                    List.map_const', List.sum_replicate, smul_eq_mul]
                by_cases hlt : c < M * m'
                · rw [List.getD_eq_getElem _ _ (by
                      simp only [List.length_append, hlenM, List.length_map, List.length_range];
                      rw [Nat.add_mul, Nat.one_mul] at hcM; exact hcM),
                    List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
                  exact ihM c hlt
                · rw [List.getD_eq_getElem _ _ (by
                      simp only [List.length_append, hlenM, List.length_map, List.length_range];
                      rw [Nat.add_mul, Nat.one_mul] at hcM; exact hcM),
                    List.getElem_append_right (by omega)]
                  simp only [hlenM, List.getElem_map, List.getElem_range]
                  have hq : c / m' = M := by
                    have h1 : M ≤ c / m' := (Nat.le_div_iff_mul_le hm'pos).2 (by omega)
                    have h2 : c / m' < M + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
                    omega
                  have hr' : c % m' = c - M * m' := by
                    have := Nat.div_add_mod c m'; rw [hq, mul_comm m' M] at this; omega
                  exact Prod.ext hq.symm hr'.symm
            rw [← List.getD_eq_getElem _ _ hc]
            exact haux m c (hlenE ▸ hc)
          rw [hget a ha, hget b hb]
          have hm'pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hpkBounds; omega
          rcases Nat.lt_or_eq_of_le (Nat.div_le_div_right (le_of_lt hab) (c := m')) with h1 | h2
          · exact Or.inl h1
          · right; refine ⟨h2, ?_⟩
            have ha' := Nat.div_add_mod a m'
            have hb' := Nat.div_add_mod b m'
            rw [h2] at ha'; omega
        rcases hex r k (hr.trans hkLt) hkLt hr with h1 | ⟨h1, h2⟩
        · unfold stageVar
          have hlt1 : (extPairs[r]).1 * n + (extPairs[r]).2 < ((extPairs[r]).1 + 1) * n := by
            have hrb : (extPairs[r]).2 < m' := by
              have hm := List.getElem_mem (hr.trans hkLt)
              simp only [extPairs, List.mem_flatMap, List.mem_map, List.mem_range] at hm
              obtain ⟨_, _, j, hj, heq⟩ := hm; exact (Prod.mk.inj heq).2 ▸ hj
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hle2 : ((extPairs[r]).1 + 1) * n ≤ pk.1 * n := Nat.mul_le_mul_right n h1
          rw [Nat.add_mul, Nat.one_mul] at hlt1 hle2; omega
        · unfold stageVar; rw [h1]; exact Nat.add_lt_add_left h2 _
      have hFresh : stageVar n (s + 1) pk.1 pk.2 ∉ (phpPCNF n).vars ∧
          (∀ p ∈ extVarsBefore cur cur.length, p.1 ≠ stageVar n (s + 1) pk.1 pk.2) ∧
          (∀ e ∈ cur, stageVar n (s + 1) pk.1 pk.2 ∉ formulaVars e.1) := by
        have hge : (s + 1) * ((n + 1) * n) ≤ stageVar n (s + 1) pk.1 pk.2 := by
          unfold stageVar; omega
        have hnotV : stageVar n (s + 1) pk.1 pk.2 ∉ (phpPCNF n).vars := by
          rw [phpPCNF_vars_of_pos (by omega), List.mem_range]
          have : (n + 1) * n ≤ (s + 1) * ((n + 1) * n) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
          omega
        have hnotPrev : ∀ e ∈ cur, stageVar n (s + 1) pk.1 pk.2 ∉ formulaVars e.1 :=
          fun e he hmem ↦ by
          rcases List.mem_append.1 he with hOld | hExt
          · have := hSt.varsLt e hOld _ hmem; omega
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hExt
            obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hp
            rw [List.length_take_of_le (Nat.le_of_succ_le hk)] at hr
            rw [List.getElem_take] at hreq; subst hreq
            have hlt := hpkLt r hr
            simp only [extSpec, formulaVars_formulaIff, formulaVars_atom, formulaVars_or,
              formulaVars_and, List.mem_append, List.mem_singleton] at hmem
            have hrb : (extPairs[r]).1 < m ∧ (extPairs[r]).2 < m' := by
              have hm := List.getElem_mem (hr.trans hkLt)
              simp only [extPairs, List.mem_flatMap, List.mem_map, List.mem_range] at hm
              obtain ⟨i, hi, j, hj, heq⟩ := hm
              exact ⟨(Prod.mk.inj heq).1 ▸ hi, (Prod.mk.inj heq).2 ▸ hj⟩
            have h0 := stageVar_lt (n := n) (s := s) (i := (extPairs[r]).1) (j := (extPairs[r]).2)
              (by omega) (by omega)
            have h1 := stageVar_lt (n := n) (s := s) (i := (extPairs[r]).1) (j := m')
              (by omega) (by omega)
            have h2 := stageVar_lt (n := n) (s := s) (i := m) (j := (extPairs[r]).2)
              (by omega) (by omega)
            rcases hmem with ((heq | (heq | heq | heq)) | ((heq | heq | heq) | heq)) <;> omega
        have hnotExt : ∀ p ∈ extVarsBefore cur cur.length,
            p.1 ≠ stageVar n (s + 1) pk.1 pk.2 := fun ⟨p1, p2⟩ hp heq ↦ by
          obtain ⟨e, he, θ, hst⟩ := mem_extVarsBefore_iff.1 hp
          have he' := List.mem_of_mem_take he
          rcases List.mem_append.1 he' with hOld | hExt
          · have := hSt.extsLt (p1, p2) (mem_extVarsBefore_iff.2
              ⟨e, by rw [List.take_length]; exact hOld, θ, hst⟩)
            dsimp only at this; omega
          · obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hExt
            obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hq
            rw [List.length_take_of_le (Nat.le_of_succ_le hk)] at hr
            rw [List.getElem_take] at hreq; subst hreq
            have hp1 : p1 = stageVar n (s + 1) (extPairs[r]).1 (extPairs[r]).2 := by
              have := congrArg Prod.snd hqe; rw [hst] at this
              exact (QBFeFregeStep.ext.inj this).1.symm
            have hlt := hpkLt r hr; omega
        exact ⟨hnotV, hnotExt, hnotPrev⟩
      have hstepOk : IsQBFeFregeDeriv (phpPCNF n) (cur ++ [extSpec pk.1 pk.2]) := by
        refine hdC.append_step ?_
        have hextsEq : extVarsBefore (cur ++ [extSpec pk.1 pk.2]) cur.length =
            extVarsBefore cur cur.length :=
          extVarsBefore_append_of_le cur [extSpec pk.1 pk.2] le_rfl
        dsimp only [extSpec]
        rw [checkQBFeFregeStepB_ext, hextsEq]
        simp only [List.take_append_of_le_length le_rfl, List.take_length, Bool.and_eq_true,
          Bool.not_eq_true', List.any_eq_false, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
        have hpk1 : pk.1 < n + 1 := by omega
        have hpk2 : pk.2 < n := by omega
        have h0 := stageVar_lt (n := n) (s := s) (i := pk.1) (j := pk.2) hpk1 hpk2
        have h1 := stageVar_lt (n := n) (s := s) (i := pk.1) (j := m') hpk1 (by omega)
        have h2 := stageVar_lt (n := n) (s := s) (i := m) (j := pk.2) (by omega) hpk2
        have hge : (s + 1) * ((n + 1) * n) ≤ stageVar n (s + 1) pk.1 pk.2 := by
          unfold stageVar; omega
        have hDef : ∀ i < m + 1, ∀ j < m,
            varDefinedWithExtB (phpPCNF n) (extVarsBefore cur cur.length) (stageVar n s i j) =
              true ∧
            varLevelWithExt (phpPCNF n) (extVarsBefore cur cur.length) (stageVar n s i j) ≤
              1 := fun i hi j hj ↦ by
          obtain ⟨hd0, hlv0⟩ := hSt.defined s le_rfl i (by omega) j (by omega)
          refine phpStageExt_preserve_defined hd0 hlv0 le_rfl (by omega) (by omega) fun q hq ↦ ?_
          obtain ⟨e, he, θ, hst⟩ := mem_extVarsBefore_iff.1 hq
          obtain ⟨u, _, hqe⟩ := List.mem_map.1 (List.mem_of_mem_take he)
          have hq1 : q.1 = stageVar n (s + 1) u.1 u.2 := by
            have := congrArg Prod.snd hqe; rw [hst] at this
            exact (QBFeFregeStep.ext.inj this).1.symm
          rw [hq1]; unfold stageVar; omega
        refine ⟨⟨⟨⟨⟨hFresh.1, hFresh.2.1⟩, hFresh.2.2⟩, ?_⟩, ?_⟩, trivial⟩
        · simp only [formulaVars_or, formulaVars_and, formulaVars_atom, List.mem_append,
            List.mem_singleton]
          rintro (heq | heq | heq) <;> omega
        · intro v hv
          simp only [formulaVars_or, formulaVars_and, formulaVars_atom, List.mem_append,
            List.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact hDef pk.1 (by omega) pk.2 (by omega)
          · exact hDef pk.1 (by omega) m' (by omega)
          · exact hDef m (by omega) pk.2 (by omega)
      rw [hcurSucc]
      refine ⟨hstepOk, fun e he v hv ↦ ?_, fun p hp ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_,
        fun e he ↦ ?_, fun r hr ↦ ?_⟩
      · rcases List.mem_append.1 he with hOld | hNew
        · exact hvC e hOld v hv
        · simp only [List.mem_singleton] at hNew; subst hNew
          have hpk1 : pk.1 < n + 1 := by omega
          have hpk2 : pk.2 < n := by omega
          have h0 := stageVar_lt (n := n) (s := s) (i := pk.1) (j := pk.2) hpk1 hpk2
          have h1 := stageVar_lt (n := n) (s := s) (i := pk.1) (j := m') hpk1 (by omega)
          have h2 := stageVar_lt (n := n) (s := s) (i := m) (j := pk.2) (by omega) hpk2
          have h3 := stageVar_lt (n := n) (s := s + 1) (i := pk.1) (j := pk.2) hpk1 hpk2
          have hleS : (s + 1) * ((n + 1) * n) ≤ (s + 2) * ((n + 1) * n) :=
            Nat.mul_le_mul_right _ (by omega)
          have heqS : (s + 1 + 1) * ((n + 1) * n) = (s + 2) * ((n + 1) * n) := by ring
          simp only [extSpec, formulaVars_formulaIff, formulaVars_atom, formulaVars_or,
            formulaVars_and, List.mem_append, List.mem_singleton] at hv
          rcases hv with ((rfl | (rfl | rfl | rfl)) | ((rfl | rfl | rfl) | rfl)) <;> omega
      · rw [extVarsBefore_append_full, List.length_singleton] at hp
        dsimp only [extSpec] at hp
        rw [extVarsBefore_singleton_ext] at hp
        rcases List.mem_append.1 hp with hOld | hNew
        · exact heC p hOld
        · simp only [List.mem_singleton] at hNew; subst hNew
          exact stageVar_lt (by omega) (by omega)
      · rcases List.mem_append.1 he with hOld | hNew
        · exact hsC e hOld
        · simp only [List.mem_singleton] at hNew; subst hNew
          have hPB : 500 ≤ phpSizeBound n := by have := phpSizeBound_ge_500 n; omega
          refine le_trans ?_ hPB
          simp only [extSpec, formulaSize_formulaIff, formulaSize_atom, formulaSize_or,
            formulaSize_and]; omega
      · rcases List.mem_append.1 he with hOld | hNew
        · exact hnuC e hOld
        · simp only [List.mem_singleton] at hNew; subst hNew; simp [extSpec]
      · rcases List.mem_append.1 he with hOld | hNew
        · exact helC e hOld
        · simp only [List.mem_singleton] at hNew; subst hNew
          intro x lv θ h; simp only [extSpec, QBFeFregeStep.ext.injEq] at h
          rw [h.2.1]
      · rw [extVarsBefore_append_full, List.length_singleton]
        dsimp only [extSpec]
        rw [extVarsBefore_singleton_ext]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
        · exact List.mem_append_left _ (hprev r hlt)
        · exact List.mem_append_right _ (by simp [pk])
  have hfull := hpw extPairs.length le_rfl
  rw [List.take_length] at hfull
  obtain ⟨hdA, hvA, heA, hsA, hnuA, helA, hmemExtA⟩ := hfull
  refine ⟨hdA, hvA, heA, hsA, hnuA, helA, ?_, ?_, ?_⟩
  · intro s' hs' i hi j hj
    rcases Nat.lt_or_eq_of_le hs' with hlt | rfl
    · obtain ⟨hd0, hlv0⟩ := hSt.defined s' (Nat.le_of_lt_succ hlt) i hi j hj
      refine phpStageExt_preserve_defined hd0 hlv0 (Nat.le_of_lt_succ hlt) (by omega) (by omega)
        fun q hq ↦ ?_
      obtain ⟨e, he, θ, hst⟩ := mem_extVarsBefore_iff.1 hq
      obtain ⟨u, _, hqe⟩ := List.mem_map.1 (List.mem_of_mem_take he)
      have hq1 : q.1 = stageVar n (s + 1) u.1 u.2 := by
        have := congrArg Prod.snd hqe; rw [hst] at this
        exact (QBFeFregeStep.ext.inj this).1.symm
      rw [hq1]; unfold stageVar; omega
    · have hmemP : (i, j) ∈ extPairs := by
        simp only [extPairs, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨i, by omega, j, by omega, rfl⟩
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmemP
      have hmemEx := hmemExtA r hr
      rw [hget] at hmemEx
      refine ⟨?_, ?_⟩
      · rw [varDefinedWithExtB_eq_true_iff]
        exact Or.inr ⟨_, hmemEx, rfl⟩
      · cases hf : (extVarsBefore lsA lsA.length).find?
            (fun p ↦ p.1 == stageVar n (s + 1) i j) with
        | none =>
          have := (List.find?_eq_none.1 hf) _ hmemEx; simp at this
        | some p =>
          rw [varLevelWithExt_eq_of_find?_eq_some hf]
          have hpMem := List.mem_of_find?_eq_some hf
          rcases p with ⟨p1, p2⟩
          obtain ⟨e, he, θ, hst⟩ := mem_extVarsBefore_iff.1 hpMem
          exact helA e (List.mem_of_mem_take he) p1 p2 θ hst
  · intro i hi j hj
    have hmemP : (i, j) ∈ extPairs := by
      simp only [extPairs, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, hi, j, hj, rfl⟩
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmemP
    refine ⟨ls.length + r, by
      simp only [List.length_append, List.length_map]; exact Nat.add_lt_add_left hr _, ?_⟩
    rw [List.getD_eq_getElem _ _ (by
      simp only [List.length_append, List.length_map]; exact Nat.add_lt_add_left hr _)]
    dsimp only [lsA]
    rw [List.getElem_append_right (Nat.le_add_right ls.length r)]
    simp only [List.getElem_map, Nat.add_sub_cancel_left]
    rw [hget]
  · simp only [List.length_append, List.length_map]
    have hlenE : extPairs.length = m * m' := by
      simp only [extPairs, List.length_flatMap,
        List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [hlenE]
    have hmm : m * m' ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

end PrenexQBF
end PaperLib
