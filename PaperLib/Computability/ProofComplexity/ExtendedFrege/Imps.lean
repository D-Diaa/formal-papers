module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.Basic
import Mathlib.Data.List.GetD

/-!
# Soundness and Executable Linear-Size `imps`-Prefix Frege Combinators

This module proves refutational soundness of `QBF-eFrege` (`sound_checkQBFeFregeDerivB`), provides
structural size and variable-set APIs (`formulaSize`, `imps_append`, `formulaVars_imps`), and
implements executable `imps`-prefix Frege proof chunks (`chunkImpsLift`, `chunkImpImpsSelf`,
`chunkImpsMem`, `chunkImpsDist`, `chunkImpsMp`, `chunkImpsElim`) with their derivation soundness,
variable/size preservation, and step cleanliness, all under standard Lean axioms. Polynomial-time
computability is established in `PaperLib.Computability.ProofComplexity.ExtendedFrege.ImpsPolyTime`.

## Main definitions

* `PaperLib.PrenexQBF.formulaSize`: structural token size of a propositional `Formula ℕ`.
* `PaperLib.PrenexQBF.chunkImpsLift`, `PaperLib.PrenexQBF.chunkImpsLiftIdx`:
  lift an earlier line `φ` to `imps Δ φ` in `2 * Δ.length` lines.
* `PaperLib.PrenexQBF.chunkImpImpsSelf`: prove `a → imps Δ a` in `5 + 6 * Δ.length` lines.
* `PaperLib.PrenexQBF.chunkImpsMem`: prove `imps Δ Δ[k]` in `O(Δ.length)` lines.
* `PaperLib.PrenexQBF.chunkImpsDist`: prove `imps Δ (φ → ψ) → imps Δ φ → imps Δ ψ` in
  `5 + 10 * Δ.length` lines.
* `PaperLib.PrenexQBF.chunkImpsMp`: derive `imps Δ ψ` from `imps Δ (φ → ψ)` and `imps Δ φ`
  in `7 + 10 * Δ.length` lines.
* `PaperLib.PrenexQBF.chunkImpsElim`, `PaperLib.PrenexQBF.chunkImpsElimIdx`:
  detach a list of antecedents `Δ` from `imps Γ (imps Δ φ)` in
  `Δ.length * (7 + 10 * Γ.length)` lines.

## Main results

* `PaperLib.PrenexQBF.sound_checkQBFeFregeDerivB`: refutational soundness of `QBF-eFrege`.
* `PaperLib.PrenexQBF.imps_append`, `PaperLib.PrenexQBF.formulaVars_imps`,
  `PaperLib.PrenexQBF.formulaSize_imps`: structural laws for implication chains.
* `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkImpsLift`,
  `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkImpImpsSelf`,
  `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkImpsMem`,
  `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkImpsDist`,
  `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkImpsMp`,
  `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkImpsElim`: `QBF-eFrege` soundness.

## References

* S. A. Cook and R. A. Reckhow, "The relative efficiency of propositional proof systems",
  *Journal of Symbolic Logic* 44(1):36–50, 1979, doi:10.2307/2273702.
* O. Beyersdorff, I. Bonacina, L. Chew, and J. Pich, "Frege systems for quantified Boolean logic",
  *Journal of the ACM* 67(2):9:1–9:36, 2020, doi:10.1145/3381881.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Turing.MultiTapeTM

/-! ### Refutational soundness of `QBF-eFrege` -/

/-- Refutational soundness of `QBF-eFrege`: any accepted derivation proves `Φ ∈ FalsePCNF`. -/
theorem sound_checkQBFeFregeDerivB (Φ : PCNF) (ls : List (Formula ℕ × QBFeFregeStep))
    (h : checkQBFeFregeDerivB Φ ls = true) : Φ ∈ FalsePCNF := by
  rw [checkQBFeFregeDerivB_eq_true_iff] at h
  obtain ⟨hwf, hne, hderiv, hlast⟩ := h
  refine ⟨hwf, ?_⟩
  rw [PCNF.isFalse_iff_not_isTrue, PCNF.isTrue_iff_exists_skolemStrategy hwf]
  rintro ⟨S, hS⟩
  have hExtStrat : ∀ (k : ℕ) (hk : k ≤ ls.length),
      ∃ Sk : ℕ → (ℕ → Bool) → Bool,
        (∀ v ∈ Φ.vars, ∀ α, Sk v α = if v ∈ Φ.existVars then S v α else α v) ∧
        (∀ v, ∀ (lv : ℕ), (v, lv) ∈ extVarsBefore ls k → ∀ α β,
          (∀ u ∈ Φ.univVars, pcnfVarLevel Φ u ≤ lv → α u = β u) → Sk v α = Sk v β) ∧
        (∀ (i : ℕ) (hi : i < k), ∀ α : ℕ → Bool,
          (ls[i]'(hi.trans_le hk)).1.eval (fun v ↦ Sk v α) = true) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun v α ↦ if v ∈ Φ.existVars then S v α else α v, fun _ _ _ ↦ rfl,
        fun _ _ hmem ↦ by simp at hmem, fun _ hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨Sk, hSkOrig, hSkDep, hSkEval⟩ := ih (Nat.le_of_succ_le hk)
      have hkLt : k < ls.length := hk
      have hs := hderiv (ls[k], k)
        (by rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkLt])
      have hExtsSucc := extVarsBefore_succ hkLt
      have hSkDepOrig : ∀ v ∈ Φ.vars, ∀ α β,
          (∀ u ∈ Φ.univVars, pcnfVarLevel Φ u ≤ pcnfVarLevel Φ v → α u = β u) →
          Sk v α = Sk v β := fun v hv α β hαβ ↦ by
        rw [hSkOrig v hv α, hSkOrig v hv β]
        by_cases hE : v ∈ Φ.existVars
        · simp only [hE, ↓reduceIte]
          exact hS.1 v hE α β fun u hu hpr ↦
            hαβ u hu (le_of_lt (pcnfVarLevel_lt_of_precedes hwf hpr))
        · simp only [hE, ↓reduceIte]
          exact hαβ v ((PCNF.mem_vars_iff_exist_or_univ.1 hv).resolve_left hE) le_rfl
      have hSkDepAll : ∀ v, varDefinedWithExtB Φ (extVarsBefore ls k) v = true → ∀ α β,
          (∀ u ∈ Φ.univVars, pcnfVarLevel Φ u ≤ varLevelWithExt Φ (extVarsBefore ls k) v →
            α u = β u) → Sk v α = Sk v β := fun v hv α β hαβ ↦ by
        cases hf : (extVarsBefore ls k).find? (fun p ↦ p.1 == v) with
        | some p =>
          rw [varLevelWithExt_eq_of_find?_eq_some hf] at hαβ
          have hpv : p.1 = v := beq_iff_eq.1 (by simpa using List.find?_some hf)
          exact hSkDep v p.2 (hpv ▸ List.mem_of_find?_eq_some hf) α β hαβ
        | none =>
          have hnm : ∀ p ∈ extVarsBefore ls k, p.1 ≠ v := fun p hp heq ↦ by
            have := (List.find?_eq_none.1 hf) p hp; simp [heq] at this
          rw [varLevelWithExt_eq_of_not_mem hnm] at hαβ
          have hvOrig : v ∈ Φ.vars := (varDefinedWithExtB_eq_true_iff.1 hv).resolve_right
            fun ⟨p, hp, hpe⟩ ↦ hnm p hp hpe
          exact hSkDepOrig v hvOrig α β hαβ
      rcases hlk : ls[k] with ⟨φ, step⟩
      rw [hlk] at hs hExtsSucc
      cases step with
      | hyp aIdx =>
        rw [checkQBFeFregeStepB_hyp] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        refine ⟨Sk, hSkOrig, fun v lv hmv ↦ hSkDep v lv (by simpa [hExtsSucc] using hmv),
          fun i hi α ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl; · exact hSkEval i hlt α
        rw [hlk, hs.2, eval_clauseToFormula, List.getD_eq_getElem _ _ hs.1]
        have hA := (CNF.eval_eq_true_iff _ _).1 (hS.2 α) _ (List.getElem_mem hs.1)
        rw [← hA]; simp only [Clause.eval]; exact Bool.eq_iff_iff.2 (by
          simp only [List.any_eq_true]; refine exists_congr fun l ↦ and_congr_right fun hl ↦ ?_
          have hlv := hwf.2.2.2 l.1 (CNF.mem_vars.2 ⟨_, List.getElem_mem hs.1, ⟨l.2, hl⟩⟩)
          simp [Literal.eval, hSkOrig l.1 hlv α])
      | ax tag =>
        rw [checkQBFeFregeStepB_ax, decide_eq_true_eq] at hs
        refine ⟨Sk, hSkOrig, fun v lv hmv ↦ hSkDep v lv (by simpa [hExtsSucc] using hmv),
          fun i hi α ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl; · exact hSkEval i hlt α
        rw [hlk, hs]; exact tag.isAxiom.eval _
      | mp i j =>
        rw [checkQBFeFregeStepB_mp] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨h1i, h2j⟩, h2eq⟩ := hs
        refine ⟨Sk, hSkOrig, fun v lv hmv ↦ hSkDep v lv (by simpa [hExtsSucc] using hmv),
          fun m hm α ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl; · exact hSkEval m hlt α
        rw [hlk]; have h1 := hSkEval i h1i α; have h2 := hSkEval j h2j α
        rw [List.getD_eq_getElem _ _ (h1i.trans hkLt),
          List.getD_eq_getElem _ _ (h2j.trans hkLt)] at h2eq
        rw [h2eq, Proposition.eval_imp_bool, h1] at h2; simpa using h2
      | ext e lv θ =>
        rw [checkQBFeFregeStepB_ext] at hs
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq,
          List.all_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨⟨⟨⟨heNotV, heNotExt⟩, heNotPrev⟩, heNotθ⟩, hθOk⟩, hφEq⟩ := hs
        let Sk' : ℕ → (ℕ → Bool) → Bool := fun v α ↦
          if v == e then θ.eval (fun w ↦ Sk w α) else Sk v α
        have hSk'Eq : ∀ v, v ≠ e → ∀ α, Sk' v α = Sk v α := fun v hne α ↦ by simp [Sk', hne]
        have hθEq : ∀ α, θ.eval (fun v ↦ Sk' v α) = θ.eval (fun v ↦ Sk v α) := fun α ↦
          eval_congr_formulaVars fun v hv ↦ hSk'Eq v (fun heq ↦ heNotθ (heq ▸ hv)) α
        refine ⟨Sk', fun v hv α ↦ ?_, fun v lv' hmv α β hαβ ↦ ?_, fun i hi α ↦ ?_⟩
        · rw [hSk'Eq v (fun heq ↦ heNotV (heq ▸ hv)) α, hSkOrig v hv α]
        · rw [hExtsSucc, List.mem_append, List.mem_singleton] at hmv
          rcases hmv with hOld | hNew
          · have hne : v ≠ e := fun heq ↦ heNotExt (v, lv') hOld heq
            rw [hSk'Eq v hne α, hSk'Eq v hne β]; exact hSkDep v lv' hOld α β hαβ
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hNew
            simp only [Sk', beq_self_eq_true, ↓reduceIte]
            refine eval_congr_formulaVars fun w hw ↦ ?_
            obtain ⟨hwDef, hwLv⟩ := hθOk w hw
            exact hSkDepAll w hwDef α β fun u hu hul ↦ hαβ u hu (hul.trans hwLv)
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · have hOld : ∀ w ∈ formulaVars (ls[i]).1, w ≠ e := fun w hw heq ↦
              heNotPrev _ (by
                simpa [List.getElem_take] using List.getElem_mem (show i < (ls.take k).length by
                  rw [List.length_take_of_le (Nat.le_of_succ_le hk)]; exact hlt)) (heq ▸ hw)
            rw [eval_congr_formulaVars fun w hw ↦ hSk'Eq w (hOld w hw) α]; exact hSkEval i hlt α
          · rw [hlk, hφEq, eval_formulaIff, hθEq α]
            simp only [Proposition.eval_atom_bool, Sk', beq_self_eq_true, ↓reduceIte]
      | univRed i u b =>
        rw [checkQBFeFregeStepB_univRed] at hs
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨⟨hi, huU⟩, hvars⟩, hφEq⟩ := hs
        rw [List.getD_eq_getElem _ _ (hi.trans hkLt)] at hvars
        refine ⟨Sk, hSkOrig, fun v lv hmv ↦ hSkDep v lv (by simpa [hExtsSucc] using hmv),
          fun m hm α ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl; · exact hSkEval m hlt α
        rw [hlk, hφEq, List.getD_eq_getElem _ _ (hi.trans hkLt), eval_substAtomBool,
          ← hSkEval i hi (Function.update α u b)]
        refine eval_congr_formulaVars fun v hv ↦ ?_
        rcases hvars v hv with (rfl | hvU) | ⟨hvDef, hvLv⟩
        · have hne : v ∉ Φ.existVars := fun hE ↦ hwf.disjoint_exist_univ hE huU
          rw [hSkOrig v (PCNF.mem_vars_iff_exist_or_univ.2 (Or.inr huU)) (Function.update α v b)]
          simp [hne]
        · have hne : v ∉ Φ.existVars := fun hE ↦ hwf.disjoint_exist_univ hE hvU
          rw [hSkOrig v (PCNF.mem_vars_iff_exist_or_univ.2 (Or.inr hvU)) (Function.update α u b)]
          by_cases hvu : v = u
          · subst hvu; simp [hne]
          · rw [Function.update_of_ne hvu,
              hSkOrig v (PCNF.mem_vars_iff_exist_or_univ.2 (Or.inr hvU)) α]; simp [hne, hvu]
        · by_cases hvu : v = u
          · subst hvu; have hne : v ∉ Φ.existVars := fun hE ↦ hwf.disjoint_exist_univ hE huU
            rw [hSkOrig v (PCNF.mem_vars_iff_exist_or_univ.2 (Or.inr huU))
              (Function.update α v b)]; simp [hne]
          · rw [Function.update_of_ne hvu]
            exact (hSkDepAll v hvDef (Function.update α u b) α fun u' hu' hu'Lv ↦ by
              have hne : u' ≠ u := by rintro rfl; omega
              simp [hne]).symm
  obtain ⟨Sk, _, _, hSkEval⟩ := hExtStrat ls.length le_rfl
  have hlastLt : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hbot := hSkEval (ls.length - 1) hlastLt (fun _ ↦ false)
  rw [← List.getD_eq_getElem _ _ hlastLt, hlast] at hbot; simp at hbot

/-! ### Structural laws for `imps` and `formulaSize` -/

/-- `imps` distributes over list append. -/
theorem imps_append (l₁ l₂ : List (Formula ℕ)) (φ : Formula ℕ) :
    imps (l₁ ++ l₂) φ = imps l₁ (imps l₂ φ) := by
  induction l₁ with | nil => rfl | cons a t ih => simp [imps_cons, ih]

/-- Variables occurring in `imps Δ φ`. -/
theorem formulaVars_imps (Δ : List (Formula ℕ)) (φ : Formula ℕ) :
    formulaVars (imps Δ φ) = Δ.flatMap formulaVars ++ formulaVars φ := by
  induction Δ with
  | nil => simp
  | cons a t ih => simp [imps_cons, ih, List.append_assoc]

/-- Structural token count of a propositional `Formula ℕ`. -/
@[expose] def formulaSize : Formula ℕ → ℕ
  | .atom _ => 1
  | .falsum => 1
  | .and a b => 1 + formulaSize a + formulaSize b
  | .or a b => 1 + formulaSize a + formulaSize b
  | .imp a b => 1 + formulaSize a + formulaSize b

/-- `formulaSize` on `.atom`. -/
@[simp] theorem formulaSize_atom (x : ℕ) : formulaSize (.atom x) = 1 := rfl

/-- `formulaSize` on `.falsum`. -/
@[simp] theorem formulaSize_falsum : formulaSize .falsum = 1 := rfl

/-- `formulaSize` on `.and`. -/
@[simp] theorem formulaSize_and (a b : Formula ℕ) :
    formulaSize (.and a b) = 1 + formulaSize a + formulaSize b := rfl

/-- `formulaSize` on `.or`. -/
@[simp] theorem formulaSize_or (a b : Formula ℕ) :
    formulaSize (.or a b) = 1 + formulaSize a + formulaSize b := rfl

/-- `formulaSize` on `.imp`. -/
@[simp] theorem formulaSize_imp (a b : Formula ℕ) :
    formulaSize (.imp a b) = 1 + formulaSize a + formulaSize b := rfl

/-- `formulaSize` on `Proposition.neg`. -/
theorem formulaSize_neg (a : Formula ℕ) :
    formulaSize (Proposition.neg a) = 2 + formulaSize a := by
  change 1 + formulaSize a + 1 = 2 + formulaSize a; omega

/-- `formulaSize` on `Proposition.verum`. -/
theorem formulaSize_verum : formulaSize Proposition.verum = 3 := rfl

/-- `formulaSize` on `formulaIff`. -/
@[simp] theorem formulaSize_formulaIff (a b : Formula ℕ) :
    formulaSize (formulaIff a b) = 3 + 2 * formulaSize a + 2 * formulaSize b := by
  change 1 + (1 + formulaSize a + formulaSize b) + (1 + formulaSize b + formulaSize a) = _; omega

/-- Every propositional formula has `formulaSize ≥ 1`. -/
theorem formulaSize_pos (φ : Formula ℕ) : 1 ≤ formulaSize φ := by
  cases φ <;> simp <;> omega

/-- Structural size of `imps Δ φ`. -/
theorem formulaSize_imps (Δ : List (Formula ℕ)) (φ : Formula ℕ) :
    formulaSize (imps Δ φ) = Δ.length + (Δ.map formulaSize).sum + formulaSize φ := by
  induction Δ with
  | nil => simp
  | cons a t ih => simp [imps_cons, ih]; omega

/-- Token count of `formulaToTokens φ` equals `formulaSize φ`. -/
theorem length_formulaToTokens_eq (φ : Formula ℕ) :
    (formulaToTokens φ).length = formulaSize φ := by
  induction φ with
  | atom _ | falsum => rfl
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb => simp [iha, ihb]; omega

/-! ### Executable linear-size `imps`-prefix Frege combinators -/

private theorem getD_append_left_eq {l ext : List (Formula ℕ × QBFeFregeStep)}
    {k : ℕ} (hk : k < l.length) :
    ((l ++ ext).getD k (.falsum, .hyp 0)).1 = (l.getD k (.falsum, .hyp 0)).1 := by
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
    List.getElem_append_left hk, ← List.getD_eq_getElem _ _ hk]

private theorem getD_append_right_eq {l ext : List (Formula ℕ × QBFeFregeStep)}
    {k : ℕ} (hk : k < ext.length) :
    ((l ++ ext).getD (l.length + k) (.falsum, .hyp 0)).1 = (ext[k]).1 := by
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private theorem append_ax {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (hd : IsQBFeFregeDeriv Φ ls) (t : FregeAxiomTag) :
    IsQBFeFregeDeriv Φ (ls ++ [(t.formula, .ax t)]) :=
  hd.append_step (by simp)

private theorem append_mp {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (hd : IsQBFeFregeDeriv Φ ls) {i j : ℕ} {φ ψ : Formula ℕ}
    (hi : i < ls.length) (hj : j < ls.length)
    (hφ : (ls.getD i (.falsum, .hyp 0)).1 = φ)
    (hψ : (ls.getD j (.falsum, .hyp 0)).1 = .imp φ ψ) :
    IsQBFeFregeDeriv Φ (ls ++ [(ψ, .mp i j)]) := by
  refine hd.append_step ?_
  rw [checkQBFeFregeStepB_mp]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [getD_append_left_eq hi, getD_append_left_eq hj, hφ, hψ]
  exact ⟨⟨hi, hj⟩, rfl⟩

private theorem append_id {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (hd : IsQBFeFregeDeriv Φ ls) (a : Formula ℕ) :
    IsQBFeFregeDeriv Φ (ls ++ [
      (.imp (.imp a (.imp (.imp a a) a)) (.imp (.imp a (.imp a a)) (.imp a a)),
        .ax (.s a (.imp a a) a)),
      (.imp a (.imp (.imp a a) a), .ax (.k a (.imp a a))),
      (.imp (.imp a (.imp a a)) (.imp a a), .mp (ls.length + 1) ls.length),
      (.imp a (.imp a a), .ax (.k a a)),
      (.imp a a, .mp (ls.length + 3) (ls.length + 2))]) := by
  have h0 := append_ax hd (.s a (.imp a a) a)
  have h1 := append_ax h0 (.k a (.imp a a))
  have h2 := append_mp h1 (i := ls.length + 1) (j := ls.length) (by simp) (by simp)
    (by
      rw [List.append_assoc, getD_append_right_eq (k := 1) (by simp)])
    (by
      rw [List.append_assoc, show ls.length = ls.length + 0 by omega,
        getD_append_right_eq (k := 0) (by simp)]
      rfl)
  have h3 := append_ax h2 (.k a a)
  have h4 := append_mp h3 (i := ls.length + 3) (j := ls.length + 2) (by simp) (by simp)
    (by
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        getD_append_right_eq (k := 3) (by simp)])
    (by
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        getD_append_right_eq (k := 2) (by simp)]
      rfl)
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
    FregeAxiomTag.formula_k, FregeAxiomTag.formula_s] using h4

/-- Append `2 * Δ.length` lines lifting earlier line `i` (`φ`) to `imps Δ φ`. -/
@[expose] def chunkImpsLift (Δ : List (Formula ℕ)) (φ : Formula ℕ) (i off : ℕ) :
    List (Formula ℕ × QBFeFregeStep) :=
  let res := Δ.foldr (fun (a : Formula ℕ) (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ) ↦
    let (acc, cur, curIdx) := st
    let kIdx := off + acc.length
    let mpIdx := kIdx + 1
    (acc ++ [(.imp cur (.imp a cur), .ax (.k cur a)), (.imp a cur, .mp curIdx kIdx)],
      .imp a cur, mpIdx)) ([], φ, i)
  res.1

/-- Line index of `imps Δ φ` after appending `chunkImpsLift Δ φ i off` at offset `off`. -/
@[expose] def chunkImpsLiftIdx (Δ : List (Formula ℕ)) (i off : ℕ) : ℕ :=
  if Δ.isEmpty then i else off + 2 * Δ.length - 1

/-- Soundness of `chunkImpsLift`. -/
theorem isQBFeFregeDeriv_append_chunkImpsLift {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (hderiv : IsQBFeFregeDeriv Φ ls)
    (Δ : List (Formula ℕ)) (φ : Formula ℕ) {i : ℕ} (hi : i < ls.length)
    (hφ : (ls.getD i (.falsum, .hyp 0)).1 = φ) :
    IsQBFeFregeDeriv Φ (ls ++ chunkImpsLift Δ φ i ls.length) ∧
      (chunkImpsLift Δ φ i ls.length).length = 2 * Δ.length ∧
      chunkImpsLiftIdx Δ i ls.length < (ls ++ chunkImpsLift Δ φ i ls.length).length ∧
      ((ls ++ chunkImpsLift Δ φ i ls.length).getD
        (chunkImpsLiftIdx Δ i ls.length) (.falsum, .hyp 0)).1 = imps Δ φ := by
  have haux : ∀ (Γ : List (Formula ℕ)),
      let res := Γ.foldr (fun (a : Formula ℕ)
          (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ) ↦
        let (acc, cur, curIdx) := st
        let kIdx := ls.length + acc.length
        let mpIdx := kIdx + 1
        (acc ++ [(.imp cur (.imp a cur), .ax (.k cur a)), (.imp a cur, .mp curIdx kIdx)],
          .imp a cur, mpIdx)) ([], φ, i)
      IsQBFeFregeDeriv Φ (ls ++ res.1) ∧ res.1.length = 2 * Γ.length ∧
        res.2.1 = imps Γ φ ∧ res.2.2 < (ls ++ res.1).length ∧
        ((ls ++ res.1).getD res.2.2 (.falsum, .hyp 0)).1 = imps Γ φ ∧
        (Γ ≠ [] → res.2.2 = ls.length + res.1.length - 1) := by
    intro Γ
    induction Γ with
    | nil =>
      refine ⟨by simpa using hderiv, rfl, rfl, by simpa using hi, by simpa using hφ,
        fun h ↦ by simp at h⟩
    | cons a t ih =>
      obtain ⟨hd, hlen, hcur, hidxLt, hget, _⟩ := ih
      set stepL : Formula ℕ → List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ →
          List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ :=
        fun (a : Formula ℕ) (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ) ↦
          let (acc, cur, curIdx) := st
          let kIdx := ls.length + acc.length
          let mpIdx := kIdx + 1
          (acc ++ [(.imp cur (.imp a cur), .ax (.k cur a)), (.imp a cur, .mp curIdx kIdx)],
            .imp a cur, mpIdx)
      set res := t.foldr stepL ([], φ, i)
      set acc := res.1; set cur := res.2.1; set curIdx := res.2.2
      simp only [List.foldr_cons]
      have hk := append_ax hd (.k (imps t φ) a)
      have hmp := append_mp hk (i := curIdx) (j := ls.length + acc.length)
        (by have := hidxLt; simp [acc] at this ⊢; omega) (by simp [acc])
        (by rw [getD_append_left_eq hidxLt, hget])
        (by
          rw [show ls.length + acc.length = (ls ++ acc).length + 0 by simp [acc],
            getD_append_right_eq (k := 0) (by simp)]
          rfl)
      have hmp' : IsQBFeFregeDeriv Φ (ls ++ (acc ++
          [(.imp (imps t φ) (.imp a (imps t φ)), .ax (.k (imps t φ) a)),
            (.imp a (imps t φ), .mp curIdx (ls.length + acc.length))])) := by
        simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
          FregeAxiomTag.formula_k] using hmp
      have hcur' : res.2.1 = imps t φ := hcur
      have hlen' : (t.foldr (fun (a : Formula ℕ)
          (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ) ↦
          (st.1 ++ [(.imp st.2.1 (.imp a st.2.1), .ax (.k st.2.1 a)),
            (.imp a st.2.1, .mp st.2.2 (ls.length + st.1.length))],
            .imp a st.2.1, ls.length + st.1.length + 1)) ([], φ, i)).1.length = 2 * t.length :=
        hlen
      dsimp only [stepL]
      rw [hcur']
      refine ⟨hmp', by simp [hlen']; omega, rfl, by simp; omega, ?_, fun _ ↦ by simp; omega⟩
      rw [← List.append_assoc, show ls.length + acc.length + 1 = (ls ++ acc).length + 1 by simp,
        getD_append_right_eq (k := 1) (by simp)]
      rfl
  obtain ⟨hd, hlen, _, hidxLt, hget, hlast⟩ := haux Δ
  refine ⟨hd, hlen, ?_, ?_⟩
  · cases Δ with
    | nil => simp [chunkImpsLiftIdx, chunkImpsLift, hi]
    | cons a t =>
      simp only [chunkImpsLiftIdx, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        chunkImpsLift, List.length_append]
      rw [hlen]; simp only [List.length_cons]; omega
  · cases Δ with
    | nil =>
      simp only [chunkImpsLiftIdx, List.isEmpty_nil, ↓reduceIte, chunkImpsLift, List.foldr_nil,
        List.append_nil, imps_nil]
      exact hφ
    | cons a t =>
      have hidxEq : chunkImpsLiftIdx (a :: t) i ls.length =
          ls.length + (chunkImpsLift (a :: t) φ i ls.length).length - 1 := by
        simp only [chunkImpsLiftIdx, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          chunkImpsLift]
        rw [hlen]
      unfold chunkImpsLift at hidxEq ⊢
      rw [hidxEq, ← hlast (by simp)]
      exact hget

/-- Executable chunk proving `a → imps Δ a` in `5 + 6 * Δ.length` lines. -/
@[expose] def chunkImpImpsSelf (a : Formula ℕ) (Δ : List (Formula ℕ)) (off : ℕ) :
    List (Formula ℕ × QBFeFregeStep) :=
  let base : List (Formula ℕ × QBFeFregeStep) :=
    [(.imp (.imp a (.imp (.imp a a) a)) (.imp (.imp a (.imp a a)) (.imp a a)),
        .ax (.s a (.imp a a) a)),
     (.imp a (.imp (.imp a a) a), .ax (.k a (.imp a a))),
     (.imp (.imp a (.imp a a)) (.imp a a), .mp (off + 1) off),
     (.imp a (.imp a a), .ax (.k a a)),
     (.imp a a, .mp (off + 3) (off + 2))]
  let res := Δ.foldr (fun (b : Formula ℕ)
      (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ) ↦
    let (acc, cur) := st
    let curIdx := off + acc.length - 1
    let o := off + acc.length
    let step : List (Formula ℕ × QBFeFregeStep) :=
      [(.imp cur (.imp b cur), .ax (.k cur b)),
       (.imp (.imp cur (.imp b cur)) (.imp a (.imp cur (.imp b cur))),
          .ax (.k (.imp cur (.imp b cur)) a)),
       (.imp a (.imp cur (.imp b cur)), .mp o (o + 1)),
       (.imp (.imp a (.imp cur (.imp b cur))) (.imp (.imp a cur) (.imp a (.imp b cur))),
          .ax (.s a cur (.imp b cur))),
       (.imp (.imp a cur) (.imp a (.imp b cur)), .mp (o + 2) (o + 3)),
       (.imp a (.imp b cur), .mp curIdx (o + 4))]
    (acc ++ step, .imp b cur)) (base, a)
  res.1

/-- Soundness of `chunkImpImpsSelf`. -/
theorem isQBFeFregeDeriv_append_chunkImpImpsSelf {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (hderiv : IsQBFeFregeDeriv Φ ls)
    (a : Formula ℕ) (Δ : List (Formula ℕ)) :
    IsQBFeFregeDeriv Φ (ls ++ chunkImpImpsSelf a Δ ls.length) ∧
      (chunkImpImpsSelf a Δ ls.length).length = 5 + 6 * Δ.length ∧
      ((ls ++ chunkImpImpsSelf a Δ ls.length).getD
        ((ls ++ chunkImpImpsSelf a Δ ls.length).length - 1) (.falsum, .hyp 0)).1 =
        .imp a (imps Δ a) := by
  induction Δ with
  | nil =>
    refine ⟨append_id hderiv a, rfl, ?_⟩
    have hidx : (ls ++ chunkImpImpsSelf a [] ls.length).length - 1 = ls.length + 4 := by
      simp [chunkImpImpsSelf]
    rw [hidx, getD_append_right_eq (k := 4) (by simp [chunkImpImpsSelf])]
    rfl
  | cons b t ih =>
    obtain ⟨hd, hlen, hlast⟩ := ih
    unfold chunkImpImpsSelf at hd hlen hlast ⊢
    simp only [List.foldr_cons]
    set res := t.foldr _ (_, a)
    have hcur : res.2 = imps t a := by
      suffices ∀ l : List (Formula ℕ),
          (l.foldr (fun (b : Formula ℕ) (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ) ↦
            let (acc, cur) := st
            let curIdx := ls.length + acc.length - 1
            let o := ls.length + acc.length
            (acc ++ [(.imp cur (.imp b cur), .ax (.k cur b)),
              (.imp (.imp cur (.imp b cur)) (.imp a (.imp cur (.imp b cur))),
                .ax (.k (.imp cur (.imp b cur)) a)),
              (.imp a (.imp cur (.imp b cur)), .mp o (o + 1)),
              (.imp (.imp a (.imp cur (.imp b cur))) (.imp (.imp a cur) (.imp a (.imp b cur))),
                .ax (.s a cur (.imp b cur))),
              (.imp (.imp a cur) (.imp a (.imp b cur)), .mp (o + 2) (o + 3)),
              (.imp a (.imp b cur), .mp curIdx (o + 4))], .imp b cur)) (_, a)).2 = imps l a from
        this t
      intro l; induction l with
      | nil => rfl
      | cons c s ihs => simp [List.foldr_cons, ihs, imps_cons]
    set acc := res.1
    set o := ls.length + acc.length
    have hpos : 0 < acc.length := by omega
    have hcurGet : ((ls ++ acc).getD (o - 1) (.falsum, .hyp 0)).1 = .imp a (imps t a) := by
      simpa [o, List.length_append, show ls.length + acc.length - 1 = o - 1 by omega] using hlast
    rw [hcur]
    have h0 := append_ax hd (.k (imps t a) b)
    have h1 := append_ax h0 (.k (.imp (imps t a) (.imp b (imps t a))) a)
    have h2 := append_mp h1 (i := o) (j := o + 1) (by simp [o]) (by simp [o]; omega)
      (by
        rw [List.append_assoc, show o = (ls ++ acc).length + 0 by simp [o],
          getD_append_right_eq (k := 0) (by simp)])
      (by
        rw [List.append_assoc, show o + 1 = (ls ++ acc).length + 1 by simp [o],
          getD_append_right_eq (k := 1) (by simp)]
        rfl)
    have h3 := append_ax h2 (.s a (imps t a) (.imp b (imps t a)))
    have h4 := append_mp h3 (i := o + 2) (j := o + 3)
      (by simp [o]; omega) (by simp [o]; omega)
      (by
        rw [List.append_assoc, List.append_assoc, List.append_assoc,
          show o + 2 = (ls ++ acc).length + 2 by simp [o],
          getD_append_right_eq (k := 2) (by simp)])
      (by
        rw [List.append_assoc, List.append_assoc, List.append_assoc,
          show o + 3 = (ls ++ acc).length + 3 by simp [o],
          getD_append_right_eq (k := 3) (by simp)]
        rfl)
    have h5 := append_mp h4 (i := o - 1) (j := o + 4)
      (by simp [o]; omega) (by simp [o]; omega)
      (by
        rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
          getD_append_left_eq (by simp [o]; omega), hcurGet])
      (by
        rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
          show o + 4 = (ls ++ acc).length + 4 by simp [o],
          getD_append_right_eq (k := 4) (by simp)]
        rfl)
    set step6 : List (Formula ℕ × QBFeFregeStep) := [
      (.imp (imps t a) (.imp b (imps t a)), .ax (.k (imps t a) b)),
      (.imp (.imp (imps t a) (.imp b (imps t a)))
        (.imp a (.imp (imps t a) (.imp b (imps t a)))),
        .ax (.k (.imp (imps t a) (.imp b (imps t a))) a)),
      (.imp a (.imp (imps t a) (.imp b (imps t a))), .mp o (o + 1)),
      (.imp (.imp a (.imp (imps t a) (.imp b (imps t a))))
        (.imp (.imp a (imps t a)) (.imp a (.imp b (imps t a)))),
        .ax (.s a (imps t a) (.imp b (imps t a)))),
      (.imp (.imp a (imps t a)) (.imp a (.imp b (imps t a))), .mp (o + 2) (o + 3)),
      (.imp a (.imp b (imps t a)), .mp (o - 1) (o + 4))]
    have h5' : IsQBFeFregeDeriv Φ (ls ++ (acc ++ step6)) := by
      simpa only [step6, List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append, FregeAxiomTag.formula_k, FregeAxiomTag.formula_s] using h5
    refine ⟨h5', by simp [step6, hlen]; omega, ?_⟩
    have hidx : ((ls ++ acc) ++ step6).length - 1 = (ls ++ acc).length + 5 := by
      simp [step6]; omega
    rw [← List.append_assoc, hidx, getD_append_right_eq (k := 5) (by simp [step6])]
    rfl

/-- Executable chunk proving `imps Δ (Δ[k])` for `k < Δ.length`. -/
@[expose] def chunkImpsMem (Δ : List (Formula ℕ)) (k off : ℕ) : List (Formula ℕ × QBFeFregeStep) :=
  let a := Δ.getD k .falsum
  let c1 := chunkImpImpsSelf a (Δ.drop (k + 1)) off
  let i1 := off + c1.length - 1
  let c2 := chunkImpsLift (Δ.take k) (imps (Δ.drop k) a) i1 (off + c1.length)
  c1 ++ c2

/-- Soundness of `chunkImpsMem`. -/
theorem isQBFeFregeDeriv_append_chunkImpsMem {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (hderiv : IsQBFeFregeDeriv Φ ls)
    (Δ : List (Formula ℕ)) {k : ℕ} (hk : k < Δ.length) :
    IsQBFeFregeDeriv Φ (ls ++ chunkImpsMem Δ k ls.length) ∧
      (chunkImpsMem Δ k ls.length).length = 5 + 6 * (Δ.length - k - 1) + 2 * k ∧
      ((ls ++ chunkImpsMem Δ k ls.length).getD
        ((ls ++ chunkImpsMem Δ k ls.length).length - 1) (.falsum, .hyp 0)).1 =
        imps Δ (Δ[k]) := by
  set a := Δ[k]
  have haEq : Δ.getD k .falsum = a := List.getD_eq_getElem Δ .falsum hk
  have hdrop : Δ.drop k = a :: Δ.drop (k + 1) := List.drop_eq_getElem_cons hk
  obtain ⟨hd1, hlen1, hlast1⟩ := isQBFeFregeDeriv_append_chunkImpImpsSelf hderiv a (Δ.drop (k + 1))
  set c1 := chunkImpImpsSelf a (Δ.drop (k + 1)) ls.length
  set i1 := ls.length + c1.length - 1
  have hi1 : i1 < (ls ++ c1).length := by simp [i1]; omega
  have hget1 : ((ls ++ c1).getD i1 (.falsum, .hyp 0)).1 = imps (Δ.drop k) a := by
    rw [hdrop, imps_cons]
    simpa [i1, List.length_append] using hlast1
  obtain ⟨hd2, hlen2, _, hget2⟩ :=
    isQBFeFregeDeriv_append_chunkImpsLift hd1 (Δ.take k) (imps (Δ.drop k) a) hi1 hget1
  have himps : imps (Δ.take k) (imps (Δ.drop k) a) = imps Δ a := by
    have hfold : ∀ l₁ l₂ : List (Formula ℕ), imps l₁ (imps l₂ a) = imps (l₁ ++ l₂) a := by
      intro l₁ l₂; induction l₁ with
      | nil => rfl
      | cons x s ih => simp [imps_cons, ih]
    rw [hfold, List.take_append_drop]
  have hlenTake : (Δ.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hlenDrop : (Δ.drop (k + 1)).length = Δ.length - k - 1 := by
    simp [List.length_drop]; omega
  have hchunkEq : chunkImpsMem Δ k ls.length =
      c1 ++ chunkImpsLift (Δ.take k) (imps (Δ.drop k) a) i1 (ls ++ c1).length := by
    unfold chunkImpsMem; rw [haEq, List.length_append]
  rw [hchunkEq, ← List.append_assoc]
  refine ⟨hd2, by rw [List.length_append, hlen1, hlen2, hlenTake, hlenDrop], ?_⟩
  rw [← himps]
  have hidxEq : ((ls ++ c1) ++ chunkImpsLift (Δ.take k) (imps (Δ.drop k) a) i1
      (ls ++ c1).length).length - 1 = chunkImpsLiftIdx (Δ.take k) i1 (ls ++ c1).length := by
    cases k with
    | zero =>
      simp only [List.take_zero, chunkImpsLiftIdx, List.isEmpty_nil, ↓reduceIte,
        chunkImpsLift, List.foldr_nil, List.length_append, List.length_nil, add_zero, i1]
    | succ k' =>
      have hne : (Δ.take (k' + 1)).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]; intro he
        have := congrArg List.length he; simp [hlenTake] at this
      rw [List.length_append, hlen2]
      simp only [chunkImpsLiftIdx, hne, Bool.false_eq_true, ↓reduceIte, List.length_append,
        hlenTake]
  rw [hidxEq]
  exact hget2

/-- Executable chunk proving `imps Δ (φ → ψ) → imps Δ φ → imps Δ ψ` in `5 + 10 * Δ.length` lines. -/
@[expose] def chunkImpsDist (Δ : List (Formula ℕ)) (φ ψ : Formula ℕ) (off : ℕ) :
    List (Formula ℕ × QBFeFregeStep) :=
  let base : List (Formula ℕ × QBFeFregeStep) :=
    let p := Formula.imp φ ψ
    [(.imp (.imp p (.imp (.imp p p) p)) (.imp (.imp p (.imp p p)) (.imp p p)),
        .ax (.s p (.imp p p) p)),
     (.imp p (.imp (.imp p p) p), .ax (.k p (.imp p p))),
     (.imp (.imp p (.imp p p)) (.imp p p), .mp (off + 1) off),
     (.imp p (.imp p p), .ax (.k p p)),
     (.imp p p, .mp (off + 3) (off + 2))]
  let res := Δ.foldr (fun (a : Formula ℕ)
      (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × Formula ℕ × Formula ℕ) ↦
    let (acc, P, Q, R) := st
    let curIdx := off + acc.length - 1
    let o := off + acc.length
    let qr := Formula.imp Q R
    let step : List (Formula ℕ × QBFeFregeStep) :=
      [(.imp (.imp P qr) (.imp a (.imp P qr)), .ax (.k (.imp P qr) a)),
       (.imp a (.imp P qr), .mp curIdx o),
       (.imp (.imp a (.imp P qr)) (.imp (.imp a P) (.imp a qr)), .ax (.s a P qr)),
       (.imp (.imp a P) (.imp a qr), .mp (o + 1) (o + 2)),
       (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)), .ax (.s a Q R)),
       (.imp (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))
          (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
          .ax (.k (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))) (.imp a P))),
       (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))), .mp (o + 4) (o + 5)),
       (.imp (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))))
          (.imp (.imp (.imp a P) (.imp a qr)) (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)))),
          .ax (.s (.imp a P) (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
       (.imp (.imp (.imp a P) (.imp a qr)) (.imp (.imp a P) (.imp (.imp a Q) (.imp a R))),
          .mp (o + 6) (o + 7)),
       (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)), .mp (o + 3) (o + 8))]
    (acc ++ step, .imp a P, .imp a Q, .imp a R)) (base, .imp φ ψ, φ, ψ)
  res.1

/-- Soundness of `chunkImpsDist`. -/
theorem isQBFeFregeDeriv_append_chunkImpsDist {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (hderiv : IsQBFeFregeDeriv Φ ls)
    (Δ : List (Formula ℕ)) (φ ψ : Formula ℕ) :
    IsQBFeFregeDeriv Φ (ls ++ chunkImpsDist Δ φ ψ ls.length) ∧
      (chunkImpsDist Δ φ ψ ls.length).length = 5 + 10 * Δ.length ∧
      ((ls ++ chunkImpsDist Δ φ ψ ls.length).getD
        ((ls ++ chunkImpsDist Δ φ ψ ls.length).length - 1) (.falsum, .hyp 0)).1 =
        .imp (imps Δ (.imp φ ψ)) (.imp (imps Δ φ) (imps Δ ψ)) := by
  induction Δ with
  | nil =>
    refine ⟨append_id hderiv (.imp φ ψ), rfl, ?_⟩
    have hidx : (ls ++ chunkImpsDist [] φ ψ ls.length).length - 1 = ls.length + 4 := by
      simp [chunkImpsDist]
    rw [hidx, getD_append_right_eq (k := 4) (by simp [chunkImpsDist])]
    rfl
  | cons a t ih =>
    obtain ⟨hd, hlen, hlast⟩ := ih
    unfold chunkImpsDist at hd hlen hlast ⊢
    simp only [List.foldr_cons]
    set res := t.foldr _ (_, Formula.imp φ ψ, φ, ψ)
    have hPQR : res.2 = (imps t (.imp φ ψ), imps t φ, imps t ψ) := by
      suffices ∀ l : List (Formula ℕ),
          (l.foldr (fun (a : Formula ℕ)
            (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × Formula ℕ × Formula ℕ) ↦
            let (acc, P, Q, R) := st
            let curIdx := ls.length + acc.length - 1
            let o := ls.length + acc.length
            let qr := Formula.imp Q R
            (acc ++ [(.imp (.imp P qr) (.imp a (.imp P qr)), .ax (.k (.imp P qr) a)),
              (.imp a (.imp P qr), .mp curIdx o),
              (.imp (.imp a (.imp P qr)) (.imp (.imp a P) (.imp a qr)), .ax (.s a P qr)),
              (.imp (.imp a P) (.imp a qr), .mp (o + 1) (o + 2)),
              (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)), .ax (.s a Q R)),
              (.imp (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))
                (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
                .ax (.k (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))) (.imp a P))),
              (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))),
                .mp (o + 4) (o + 5)),
              (.imp (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))))
                (.imp (.imp (.imp a P) (.imp a qr))
                  (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)))),
                .ax (.s (.imp a P) (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
              (.imp (.imp (.imp a P) (.imp a qr))
                (.imp (.imp a P) (.imp (.imp a Q) (.imp a R))), .mp (o + 6) (o + 7)),
              (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)), .mp (o + 3) (o + 8))],
              .imp a P, .imp a Q, .imp a R)) (_, Formula.imp φ ψ, φ, ψ)).2 =
          (imps l (.imp φ ψ), imps l φ, imps l ψ) from this t
      intro l; induction l with
      | nil => rfl
      | cons c s ihs => simp [List.foldr_cons, ihs, imps_cons]
    set acc := res.1
    set o := ls.length + acc.length
    have hpos : 0 < acc.length := by omega
    set P := imps t (.imp φ ψ)
    set Q := imps t φ
    set R := imps t ψ
    have hcurGet : ((ls ++ acc).getD (o - 1) (.falsum, .hyp 0)).1 =
        .imp P (.imp Q R) := by
      simpa [o, P, Q, R, List.length_append,
        show ls.length + acc.length - 1 = o - 1 by omega] using hlast
    have hstep10 : IsQBFeFregeDeriv Φ ((ls ++ acc) ++ [
        (.imp (.imp P (.imp Q R)) (.imp a (.imp P (.imp Q R))), .ax (.k (.imp P (.imp Q R)) a)),
        (.imp a (.imp P (.imp Q R)), .mp (o - 1) o),
        (.imp (.imp a (.imp P (.imp Q R))) (.imp (.imp a P) (.imp a (.imp Q R))),
          .ax (.s a P (.imp Q R))),
        (.imp (.imp a P) (.imp a (.imp Q R)), .mp (o + 1) (o + 2)),
        (.imp (.imp a (.imp Q R)) (.imp (.imp a Q) (.imp a R)), .ax (.s a Q R)),
        (.imp (.imp (.imp a (.imp Q R)) (.imp (.imp a Q) (.imp a R)))
          (.imp (.imp a P) (.imp (.imp a (.imp Q R)) (.imp (.imp a Q) (.imp a R)))),
          .ax (.k (.imp (.imp a (.imp Q R)) (.imp (.imp a Q) (.imp a R))) (.imp a P))),
        (.imp (.imp a P) (.imp (.imp a (.imp Q R)) (.imp (.imp a Q) (.imp a R))),
          .mp (o + 4) (o + 5)),
        (.imp (.imp (.imp a P) (.imp (.imp a (.imp Q R)) (.imp (.imp a Q) (.imp a R))))
          (.imp (.imp (.imp a P) (.imp a (.imp Q R)))
            (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)))),
          .ax (.s (.imp a P) (.imp a (.imp Q R)) (.imp (.imp a Q) (.imp a R)))),
        (.imp (.imp (.imp a P) (.imp a (.imp Q R)))
          (.imp (.imp a P) (.imp (.imp a Q) (.imp a R))), .mp (o + 6) (o + 7)),
        (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)), .mp (o + 3) (o + 8))]) := by
      have h0 := append_ax hd (.k (.imp P (.imp Q R)) a)
      have h1 := append_mp h0 (i := o - 1) (j := o) (by simp [o]; omega) (by simp [o])
        (by rw [getD_append_left_eq (by simp [o]; omega), hcurGet])
        (by
          rw [show o = (ls ++ acc).length + 0 by simp [o],
            getD_append_right_eq (k := 0) (by simp)]
          rfl)
      have h2 := append_ax h1 (.s a P (.imp Q R))
      have h3 := append_mp h2 (i := o + 1) (j := o + 2) (by simp [o]; omega) (by simp [o]; omega)
        (by
          rw [List.append_assoc, List.append_assoc,
            show o + 1 = (ls ++ acc).length + 1 by simp [o],
            getD_append_right_eq (k := 1) (by simp)])
        (by
          rw [List.append_assoc, List.append_assoc,
            show o + 2 = (ls ++ acc).length + 2 by simp [o],
            getD_append_right_eq (k := 2) (by simp)]
          rfl)
      have h4 := append_ax h3 (.s a Q R)
      have h5 := append_ax h4
        (.k (.imp (.imp a (.imp Q R)) (.imp (.imp a Q) (.imp a R))) (.imp a P))
      have h6 := append_mp h5 (i := o + 4) (j := o + 5) (by simp [o]; omega) (by simp [o]; omega)
        (by
          rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            List.append_assoc, show o + 4 = (ls ++ acc).length + 4 by simp [o],
            getD_append_right_eq (k := 4) (by simp)])
        (by
          rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            List.append_assoc, show o + 5 = (ls ++ acc).length + 5 by simp [o],
            getD_append_right_eq (k := 5) (by simp)]
          rfl)
      have h7 := append_ax h6 (.s (.imp a P) (.imp a (.imp Q R)) (.imp (.imp a Q) (.imp a R)))
      have h8 := append_mp h7 (i := o + 6) (j := o + 7) (by simp [o]; omega) (by simp [o]; omega)
        (by
          rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            List.append_assoc, List.append_assoc, List.append_assoc,
            show o + 6 = (ls ++ acc).length + 6 by simp [o],
            getD_append_right_eq (k := 6) (by simp)])
        (by
          rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            List.append_assoc, List.append_assoc, List.append_assoc,
            show o + 7 = (ls ++ acc).length + 7 by simp [o],
            getD_append_right_eq (k := 7) (by simp)]
          rfl)
      have h9 := append_mp h8 (i := o + 3) (j := o + 8) (by simp [o]; omega) (by simp [o]; omega)
        (by
          rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            show o + 3 = (ls ++ acc).length + 3 by simp [o],
            getD_append_right_eq (k := 3) (by simp)])
        (by
          rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            show o + 8 = (ls ++ acc).length + 8 by simp [o],
            getD_append_right_eq (k := 8) (by simp)]
          rfl)
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
        FregeAxiomTag.formula_k, FregeAxiomTag.formula_s] using h9
    rw [show res.2.1 = P from congrArg Prod.fst hPQR,
      show res.2.2.1 = Q from congrArg (fun x ↦ x.2.1) hPQR,
      show res.2.2.2 = R from congrArg (fun x ↦ x.2.2) hPQR]
    rw [List.append_assoc] at hstep10
    refine ⟨hstep10, by simp [hlen]; omega, ?_⟩
    rw [← List.append_assoc, show (ls ++ acc ++ _).length - 1 = (ls ++ acc).length + 9 by
        simp; omega,
      getD_append_right_eq (k := 9) (by simp)]
    rfl

/-- Length of `chunkImpsDist`. -/
theorem length_chunkImpsDist (Δ : List (Formula ℕ)) (φ ψ : Formula ℕ) (off : ℕ) :
    (chunkImpsDist Δ φ ψ off).length = 5 + 10 * Δ.length := by
  induction Δ with
  | nil => rfl
  | cons a t ih =>
    unfold chunkImpsDist at ih ⊢
    simp only [List.foldr_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- Executable chunk deriving `imps Δ ψ` from earlier lines `iImp : imps Δ (φ → ψ)` and
`iArg : imps Δ φ` in `7 + 10 * Δ.length` lines. -/
@[expose] def chunkImpsMp (Δ : List (Formula ℕ)) (φ ψ : Formula ℕ) (iImp iArg off : ℕ) :
    List (Formula ℕ × QBFeFregeStep) :=
  let c := chunkImpsDist Δ φ ψ off
  let iDist := off + c.length - 1
  c ++ [(.imp (imps Δ φ) (imps Δ ψ), .mp iImp iDist), (imps Δ ψ, .mp iArg (iDist + 1))]

/-- Length of `chunkImpsMp`. -/
theorem length_chunkImpsMp (Δ : List (Formula ℕ)) (φ ψ : Formula ℕ) (iImp iArg off : ℕ) :
    (chunkImpsMp Δ φ ψ iImp iArg off).length = 7 + 10 * Δ.length := by
  simp only [chunkImpsMp, List.length_append, List.length_cons, List.length_nil,
    length_chunkImpsDist]
  omega

/-- Soundness of `chunkImpsMp`. -/
theorem isQBFeFregeDeriv_append_chunkImpsMp {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (hderiv : IsQBFeFregeDeriv Φ ls)
    (Δ : List (Formula ℕ)) (φ ψ : Formula ℕ) {iImp iArg : ℕ}
    (h1 : iImp < ls.length) (h2 : iArg < ls.length)
    (hImp : (ls.getD iImp (.falsum, .hyp 0)).1 = imps Δ (.imp φ ψ))
    (hArg : (ls.getD iArg (.falsum, .hyp 0)).1 = imps Δ φ) :
    IsQBFeFregeDeriv Φ (ls ++ chunkImpsMp Δ φ ψ iImp iArg ls.length) ∧
      (chunkImpsMp Δ φ ψ iImp iArg ls.length).length = 7 + 10 * Δ.length ∧
      ((ls ++ chunkImpsMp Δ φ ψ iImp iArg ls.length).getD
        ((ls ++ chunkImpsMp Δ φ ψ iImp iArg ls.length).length - 1) (.falsum, .hyp 0)).1 =
        imps Δ ψ := by
  obtain ⟨hd, hlen, hlast⟩ := isQBFeFregeDeriv_append_chunkImpsDist hderiv Δ φ ψ
  set c := chunkImpsDist Δ φ ψ ls.length
  set iDist := ls.length + c.length - 1
  have hcPos : 0 < c.length := by omega
  set e1 : Formula ℕ × QBFeFregeStep := (.imp (imps Δ φ) (imps Δ ψ), .mp iImp iDist)
  set e2 : Formula ℕ × QBFeFregeStep := (imps Δ ψ, .mp iArg (iDist + 1))
  have hstep1 := append_mp hd (i := iImp) (j := iDist) (by simp; omega) (by simp [iDist]; omega)
    (by rw [getD_append_left_eq h1, hImp])
    (by
      rw [show iDist = (ls ++ c).length - 1 by simp [iDist]]
      exact hlast)
  have hstep2 := append_mp hstep1 (i := iArg) (j := iDist + 1)
    (by simp; omega) (by simp [iDist]; omega)
    (by rw [getD_append_left_eq (by simp; omega), getD_append_left_eq h2, hArg])
    (by
      rw [show iDist + 1 = (ls ++ c).length + 0 by simp [iDist]; omega,
        getD_append_right_eq (k := 0) (by simp)]
      rfl)
  have hEq : ls ++ chunkImpsMp Δ φ ψ iImp iArg ls.length = (((ls ++ c) ++ [e1]) ++ [e2]) := by
    simp [chunkImpsMp, c, iDist, e1, e2, List.append_assoc]
  rw [hEq]
  refine ⟨hstep2, by simp [chunkImpsMp, c, hlen]; omega, ?_⟩
  rw [show (((ls ++ c) ++ [e1]) ++ [e2]).length - 1 = ((ls ++ c) ++ [e1]).length + 0 by simp,
    getD_append_right_eq (k := 0) (by simp)]
  rfl

/-- Detach every antecedent in `Δ` from `iStart : imps Γ (imps Δ φ)` using the aligned line
indices `args` (where `args[k]` proves `imps Γ Δ[k]`), yielding `imps Γ φ` in
`Δ.length * (7 + 10 * Γ.length)` lines. -/
@[expose] def chunkImpsElim (Γ Δ : List (Formula ℕ)) (φ : Formula ℕ) (iStart : ℕ) (args : List ℕ)
    (off : ℕ) : List (Formula ℕ × QBFeFregeStep) :=
  let res := ((Δ.zip args).zipIdx).foldl
    (fun (st : List (Formula ℕ × QBFeFregeStep) × ℕ) (item : (Formula ℕ × ℕ) × ℕ) ↦
      let (acc, curIdx) := st
      let ((a, iArg), k) := item
      let c := chunkImpsMp Γ a (imps (Δ.drop (k + 1)) φ) curIdx iArg (off + acc.length)
      (acc ++ c, off + acc.length + c.length - 1))
    ([], iStart)
  res.1

/-- Line index of `imps Γ φ` after appending `chunkImpsElim Γ Δ φ iStart args off`. -/
@[expose] def chunkImpsElimIdx (Γ Δ : List (Formula ℕ)) (iStart off : ℕ) : ℕ :=
  if Δ.isEmpty then iStart else off + Δ.length * (7 + 10 * Γ.length) - 1

/-- Soundness of `chunkImpsElim`. -/
theorem isQBFeFregeDeriv_append_chunkImpsElim {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (hderiv : IsQBFeFregeDeriv Φ ls)
    (Γ Δ : List (Formula ℕ)) (φ : Formula ℕ) {iStart : ℕ} {args : List ℕ}
    (hLen : Δ.length ≤ args.length) (hStart : iStart < ls.length)
    (hStartEq : (ls.getD iStart (.falsum, .hyp 0)).1 = imps Γ (imps Δ φ))
    (hArgs : ∀ (k : ℕ) (hk : k < Δ.length),
      args[k]'(hk.trans_le hLen) < ls.length ∧
      (ls.getD (args[k]'(hk.trans_le hLen)) (.falsum, .hyp 0)).1 = imps Γ (Δ[k])) :
    IsQBFeFregeDeriv Φ (ls ++ chunkImpsElim Γ Δ φ iStart args ls.length) ∧
      (chunkImpsElim Γ Δ φ iStart args ls.length).length = Δ.length * (7 + 10 * Γ.length) ∧
      chunkImpsElimIdx Γ Δ iStart ls.length <
        (ls ++ chunkImpsElim Γ Δ φ iStart args ls.length).length ∧
      ((ls ++ chunkImpsElim Γ Δ φ iStart args ls.length).getD
        (chunkImpsElimIdx Γ Δ iStart ls.length) (.falsum, .hyp 0)).1 = imps Γ φ := by
  set stepFn := fun (st : List (Formula ℕ × QBFeFregeStep) × ℕ) (item : (Formula ℕ × ℕ) × ℕ) ↦
    let (acc, curIdx) := st
    let ((a, iArg), k) := item
    let c := chunkImpsMp Γ a (imps (Δ.drop (k + 1)) φ) curIdx iArg (ls.length + acc.length)
    (acc ++ c, ls.length + acc.length + c.length - 1)
  have hzipLen : ((Δ.zip args).zipIdx).length = Δ.length := by
    simp [List.length_zip, Nat.min_eq_left hLen]
  have hinv : ∀ m, m ≤ Δ.length →
      let st := (((Δ.zip args).zipIdx).take m).foldl stepFn ([], iStart)
      IsQBFeFregeDeriv Φ (ls ++ st.1) ∧
      st.1.length = m * (7 + 10 * Γ.length) ∧
      st.2 < (ls ++ st.1).length ∧
      ((ls ++ st.1).getD st.2 (.falsum, .hyp 0)).1 = imps Γ (imps (Δ.drop m) φ) ∧
      (0 < m → st.2 = ls.length + st.1.length - 1) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simpa using hderiv, by simp, by simpa using hStart, by simpa using hStartEq,
        fun h ↦ by omega⟩
    | succ m ih =>
      obtain ⟨hd, hlen, hcurLt, hcurEq, _⟩ := ih (Nat.le_of_succ_le hm)
      have hmLt : m < ((Δ.zip args).zipIdx).length := by omega
      have hmLt' : m < Δ.length := hm
      have htake : ((Δ.zip args).zipIdx).take (m + 1) =
          ((Δ.zip args).zipIdx).take m ++ [((Δ.zip args).zipIdx)[m]] :=
        List.take_succ_eq_append_getElem hmLt
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (((Δ.zip args).zipIdx).take m).foldl stepFn ([], iStart)
      have hitem : ((Δ.zip args).zipIdx)[m] = ((Δ[m], args[m]'(hmLt'.trans_le hLen)), m) := by
        simp [List.getElem_zipIdx, List.getElem_zip]
      rw [hitem]
      dsimp only [stepFn]
      have hdrop : Δ.drop m = Δ[m] :: Δ.drop (m + 1) := List.drop_eq_getElem_cons hm
      rw [hdrop, imps_cons] at hcurEq
      have hcurEq' : ((ls ++ st.1).getD st.2 (.falsum, .hyp 0)).1 =
          imps Γ (.imp Δ[m] (imps (Δ.drop (m + 1)) φ)) := hcurEq
      obtain ⟨haLt, haEq⟩ := hArgs m hm
      have haLt' : args[m]'(hmLt'.trans_le hLen) < (ls ++ st.1).length := by simp; omega
      have haEq' : ((ls ++ st.1).getD (args[m]'(hmLt'.trans_le hLen)) (.falsum, .hyp 0)).1 =
          imps Γ Δ[m] := by
        rw [List.getD_eq_getElem _ _ haLt', List.getElem_append_left haLt,
          ← List.getD_eq_getElem _ _ haLt, haEq]
      obtain ⟨hd', hlen', hlast'⟩ := isQBFeFregeDeriv_append_chunkImpsMp hd Γ Δ[m]
        (imps (Δ.drop (m + 1)) φ) hcurLt haLt' hcurEq' haEq'
      rw [List.length_append] at hd' hlen' hlast' ⊢
      have heqApp : (ls ++ st.1) ++ chunkImpsMp Γ Δ[m] (imps (Δ.drop (m + 1)) φ) st.2
          (args[m]'(hmLt'.trans_le hLen)) (ls.length + st.1.length) =
          ls ++ (st.1 ++ chunkImpsMp Γ Δ[m] (imps (Δ.drop (m + 1)) φ) st.2
            (args[m]'(hmLt'.trans_le hLen)) (ls.length + st.1.length)) :=
        List.append_assoc _ _ _
      rw [heqApp] at hd' hlast'
      refine ⟨hd', ?_, ?_, ?_, fun _ ↦ ?_⟩
      · rw [hlen', hlen, ← Nat.succ_mul]
      · simp only [List.length_append, hlen']; omega
      · have hidxEq : ls.length + st.1.length + (chunkImpsMp Γ Δ[m] (imps (Δ.drop (m + 1)) φ)
            st.2 (args[m]'(hmLt'.trans_le hLen)) (ls.length + st.1.length)).length - 1 =
            (ls ++ (st.1 ++ chunkImpsMp Γ Δ[m] (imps (Δ.drop (m + 1)) φ) st.2
              (args[m]'(hmLt'.trans_le hLen)) (ls.length + st.1.length))).length - 1 := by
          simp [List.length_append]; omega
        rw [hidxEq]; exact hlast'
      · omega
  have hfull := hinv Δ.length le_rfl
  rw [show ((Δ.zip args).zipIdx).take Δ.length = (Δ.zip args).zipIdx by
    rw [← hzipLen, List.take_length], List.drop_length, imps_nil] at hfull
  obtain ⟨hd, hlen, hcurLt, hcurEq, hpos⟩ := hfull
  refine ⟨hd, hlen, ?_, ?_⟩
  · cases Δ with
    | nil => simp [chunkImpsElimIdx, chunkImpsElim, hStart]
    | cons a t =>
      simp only [chunkImpsElimIdx, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        chunkImpsElim, List.length_append]
      rw [hlen]; simp only [List.length_cons]; omega
  · cases Δ with
    | nil =>
      simp only [chunkImpsElimIdx, List.isEmpty_nil, ↓reduceIte, chunkImpsElim,
        List.zip_nil_left, List.zipIdx_nil, List.foldl_nil, List.append_nil]
      simpa only [imps_nil] using hStartEq
    | cons a t =>
      have hidxEq : chunkImpsElimIdx Γ (a :: t) iStart ls.length =
          ls.length + (chunkImpsElim Γ (a :: t) φ iStart args ls.length).length - 1 := by
        simp only [chunkImpsElimIdx, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          chunkImpsElim]
        rw [hlen]
      unfold chunkImpsElim at hidxEq ⊢
      rw [hidxEq, ← hpos (by simp)]
      exact hcurEq

/-! ### Structural API, length, variable/size bounds, and cleanliness for `imps` chunks -/

/-- `chunkImpsLift` on an empty antecedent list. -/
@[simp] theorem chunkImpsLift_nil (φ : Formula ℕ) (i off : ℕ) :
    chunkImpsLift [] φ i off = [] := rfl

/-- `chunkImpsLiftIdx` on an empty antecedent list. -/
@[simp] theorem chunkImpsLiftIdx_nil (i off : ℕ) : chunkImpsLiftIdx [] i off = i := rfl

/-- `chunkImpsLiftIdx` on a non-empty antecedent list. -/
@[simp] theorem chunkImpsLiftIdx_cons (a : Formula ℕ) (t : List (Formula ℕ)) (i off : ℕ) :
    chunkImpsLiftIdx (a :: t) i off = off + 2 * (t.length + 1) - 1 := rfl

/-- `chunkImpsElim` on an empty antecedent list. -/
@[simp] theorem chunkImpsElim_nil (Γ : List (Formula ℕ)) (φ : Formula ℕ) (iStart : ℕ)
    (args : List ℕ) (off : ℕ) : chunkImpsElim Γ [] φ iStart args off = [] := rfl

/-- `chunkImpsElimIdx` on an empty antecedent list. -/
@[simp] theorem chunkImpsElimIdx_nil (Γ : List (Formula ℕ)) (iStart off : ℕ) :
    chunkImpsElimIdx Γ [] iStart off = iStart := rfl

/-- `chunkImpsElimIdx` on a non-empty antecedent list. -/
@[simp] theorem chunkImpsElimIdx_cons (Γ : List (Formula ℕ)) (a : Formula ℕ) (t : List (Formula ℕ))
    (iStart off : ℕ) :
    chunkImpsElimIdx Γ (a :: t) iStart off = off + (t.length + 1) * (7 + 10 * Γ.length) - 1 := rfl

/-- Exact line count of `chunkImpsLift`. -/
@[simp] theorem length_chunkImpsLift (Δ : List (Formula ℕ)) (φ : Formula ℕ) (i off : ℕ) :
    (chunkImpsLift Δ φ i off).length = 2 * Δ.length := by
  unfold chunkImpsLift; induction Δ with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.foldr_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- Exact line count of `chunkImpImpsSelf`. -/
@[simp] theorem length_chunkImpImpsSelf (a : Formula ℕ) (Δ : List (Formula ℕ)) (off : ℕ) :
    (chunkImpImpsSelf a Δ off).length = 5 + 6 * Δ.length := by
  unfold chunkImpImpsSelf; induction Δ with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.foldr_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- Upper bound on the line count of `chunkImpsMem`. -/
theorem length_chunkImpsMem_le (Δ : List (Formula ℕ)) (k off : ℕ) :
    (chunkImpsMem Δ k off).length ≤ 5 + 8 * Δ.length := by
  unfold chunkImpsMem
  rw [List.length_append, length_chunkImpImpsSelf, length_chunkImpsLift, List.length_drop,
    List.length_take]
  omega

/-- Upper bound on the line count of `chunkImpsElim`. -/
theorem length_chunkImpsElim_le (Γ Δ : List (Formula ℕ)) (φ : Formula ℕ) (iStart : ℕ)
    (args : List ℕ) (off : ℕ) :
    (chunkImpsElim Γ Δ φ iStart args off).length ≤ Δ.length * (7 + 10 * Γ.length) := by
  unfold chunkImpsElim
  have haux : ∀ (l : List ((Formula ℕ × ℕ) × ℕ)) (st : List (Formula ℕ × QBFeFregeStep) × ℕ),
      (l.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × ℕ) (item : (Formula ℕ × ℕ) × ℕ) ↦
        let (acc, curIdx) := st; let ((a, iArg), k) := item
        let c := chunkImpsMp Γ a (imps (Δ.drop (k + 1)) φ) curIdx iArg (off + acc.length)
        (acc ++ c, off + acc.length + c.length - 1)) st).1.length =
        st.1.length + l.length * (7 + 10 * Γ.length) := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons item _ ih =>
      intro ⟨acc, curIdx⟩; rcases item with ⟨⟨a, iArg⟩, k⟩
      rw [List.foldl_cons, ih]
      simp only [List.length_append, length_chunkImpsMp, List.length_cons, Nat.add_mul,
        Nat.one_mul]; omega
  rw [haux ((Δ.zip args).zipIdx) ([], iStart)]
  simp only [List.length_nil, Nat.zero_add, List.length_zipIdx, List.length_zip]
  exact Nat.mul_le_mul_right _ (Nat.min_le_left _ _)

/-- `foldl` over `Δ.reverse` presentation of `chunkImpsLift`. -/
theorem chunkImpsLift_eq_foldl_reverse (Δ : List (Formula ℕ)) (φ : Formula ℕ) (i off : ℕ) :
    chunkImpsLift Δ φ i off = (Δ.reverse.foldl (fun st a ↦
      let (acc, cur, curIdx) := st; let kIdx := off + acc.length
      (acc ++ [(.imp cur (.imp a cur), .ax (.k cur a)), (.imp a cur, .mp curIdx kIdx)],
        .imp a cur, kIdx + 1)) ([], φ, i)).1 := by
  unfold chunkImpsLift; rw [List.foldl_reverse]

/-- `foldl` over `Δ.reverse` presentation of `chunkImpImpsSelf`. -/
theorem chunkImpImpsSelf_eq_foldl_reverse (a : Formula ℕ) (Δ : List (Formula ℕ)) (off : ℕ) :
    chunkImpImpsSelf a Δ off = (Δ.reverse.foldl (fun st b ↦
      let (acc, cur) := st; let curIdx := off + acc.length - 1; let o := off + acc.length
      (acc ++ [(.imp cur (.imp b cur), .ax (.k cur b)),
        (.imp (.imp cur (.imp b cur)) (.imp a (.imp cur (.imp b cur))),
          .ax (.k (.imp cur (.imp b cur)) a)),
        (.imp a (.imp cur (.imp b cur)), .mp o (o + 1)),
        (.imp (.imp a (.imp cur (.imp b cur))) (.imp (.imp a cur) (.imp a (.imp b cur))),
          .ax (.s a cur (.imp b cur))),
        (.imp (.imp a cur) (.imp a (.imp b cur)), .mp (o + 2) (o + 3)),
        (.imp a (.imp b cur), .mp curIdx (o + 4))], .imp b cur))
      ([(.imp (.imp a (.imp (.imp a a) a)) (.imp (.imp a (.imp a a)) (.imp a a)),
          .ax (.s a (.imp a a) a)),
        (.imp a (.imp (.imp a a) a), .ax (.k a (.imp a a))),
        (.imp (.imp a (.imp a a)) (.imp a a), .mp (off + 1) off),
        (.imp a (.imp a a), .ax (.k a a)),
        (.imp a a, .mp (off + 3) (off + 2))], a)).1 := by
  unfold chunkImpImpsSelf; rw [List.foldl_reverse]

/-- `foldl` over `Δ.reverse` presentation of `chunkImpsDist`. -/
theorem chunkImpsDist_eq_foldl_reverse (Δ : List (Formula ℕ)) (φ ψ : Formula ℕ) (off : ℕ) :
    chunkImpsDist Δ φ ψ off = (Δ.reverse.foldl (fun st a ↦
      let (acc, P, Q, R) := st; let curIdx := off + acc.length - 1; let o := off + acc.length
      let qr := Formula.imp Q R
      (acc ++ [(.imp (.imp P qr) (.imp a (.imp P qr)), .ax (.k (.imp P qr) a)),
        (.imp a (.imp P qr), .mp curIdx o),
        (.imp (.imp a (.imp P qr)) (.imp (.imp a P) (.imp a qr)), .ax (.s a P qr)),
        (.imp (.imp a P) (.imp a qr), .mp (o + 1) (o + 2)),
        (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)), .ax (.s a Q R)),
        (.imp (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))
          (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
          .ax (.k (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))) (.imp a P))),
        (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))), .mp (o + 4) (o + 5)),
        (.imp (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))))
          (.imp (.imp (.imp a P) (.imp a qr)) (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)))),
          .ax (.s (.imp a P) (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
        (.imp (.imp (.imp a P) (.imp a qr)) (.imp (.imp a P) (.imp (.imp a Q) (.imp a R))),
          .mp (o + 6) (o + 7)),
        (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)), .mp (o + 3) (o + 8))],
        .imp a P, .imp a Q, .imp a R))
      (let p := Formula.imp φ ψ
       [(.imp (.imp p (.imp (.imp p p) p)) (.imp (.imp p (.imp p p)) (.imp p p)),
          .ax (.s p (.imp p p) p)),
        (.imp p (.imp (.imp p p) p), .ax (.k p (.imp p p))),
        (.imp (.imp p (.imp p p)) (.imp p p), .mp (off + 1) off),
        (.imp p (.imp p p), .ax (.k p p)),
        (.imp p p, .mp (off + 3) (off + 2))], .imp φ ψ, φ, ψ)).1 := by
  unfold chunkImpsDist; rw [List.foldl_reverse]

/-- Bit-encoding length of `chunkImpsMp` splits into `chunkImpsDist` plus two `.mp` lines. -/
theorem length_encList_chunkImpsMp (Δ : List (Formula ℕ)) (φ ψ : Formula ℕ) (iImp iArg off : ℕ) :
    (encList encQBFeFregeEntry (chunkImpsMp Δ φ ψ iImp iArg off)).length =
      (encList encQBFeFregeEntry (chunkImpsDist Δ φ ψ off)).length +
        (encList encQBFeFregeEntry
          [(.imp (imps Δ φ) (imps Δ ψ), .mp iImp (off + (chunkImpsDist Δ φ ψ off).length - 1)),
           (imps Δ ψ, .mp iArg (off + (chunkImpsDist Δ φ ψ off).length - 1 + 1))]).length := by
  have happ : ∀ u v : List (Formula ℕ × QBFeFregeStep),
      (encList encQBFeFregeEntry (u ++ v)).length =
        (encList encQBFeFregeEntry u).length + (encList encQBFeFregeEntry v).length := fun u v ↦ by
    induction u with
    | nil => simp
    | cons _ _ ih => simp only [List.cons_append, encList_cons, List.length_append, ih]; omega
  unfold chunkImpsMp; exact happ _ _

private theorem sum_map_drop_le_imps {α : Type*} (f : α → ℕ) :
    ∀ (Δ : List α) (k : ℕ), ((Δ.drop k).map f).sum ≤ (Δ.map f).sum
  | [], _ => by simp
  | _ :: _, 0 => le_rfl
  | _ :: t, k + 1 => by
    simp only [List.drop_succ_cons, List.map_cons, List.sum_cons]
    exact (sum_map_drop_le_imps f t k).trans (Nat.le_add_left _ _)

private theorem chunkImpsLift_prop (Δ : List (Formula ℕ)) (φ : Formula ℕ) (i off : ℕ) :
    ∀ e ∈ chunkImpsLift Δ φ i off,
      (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Δ φ)) ∧
      formulaSize e.1 ≤ 3 + 2 * formulaSize (imps Δ φ) ∧
      (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := by
  unfold chunkImpsLift
  have haux : ∀ Γ : List (Formula ℕ),
      let res := Γ.foldr (fun (a : Formula ℕ)
          (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ) ↦
        let (acc, cur, curIdx) := st; let kIdx := off + acc.length
        (acc ++ [(.imp cur (.imp a cur), .ax (.k cur a)), (.imp a cur, .mp curIdx kIdx)],
          .imp a cur, kIdx + 1)) ([], φ, i)
      res.2.1 = imps Γ φ ∧ ∀ e ∈ res.1,
        (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Γ φ)) ∧
        formulaSize e.1 ≤ 3 + 2 * formulaSize (imps Γ φ) ∧
        (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := fun Γ ↦ by
    induction Γ with
    | nil => exact ⟨rfl, fun _ h ↦ by simp at h⟩
    | cons a t ih =>
      obtain ⟨hcur, hall⟩ := ih; simp only [List.foldr_cons]
      refine ⟨by rw [hcur]; rfl, fun e he ↦ ?_⟩
      rw [hcur] at he; rcases List.mem_append.1 he with hOld | hNew
      · obtain ⟨hv, hs, hnu, hne⟩ := hall e hOld
        exact ⟨fun v h ↦ by simp [imps_cons, hv v h], hs.trans (by simp [imps_cons]), hnu, hne⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew
        rcases hNew with rfl | rfl
        · exact ⟨fun v h ↦ by simp [imps_cons] at h ⊢; tauto, by simp [imps_cons]; omega,
            by simp, by simp⟩
        · exact ⟨fun v h ↦ by simpa [imps_cons] using h, by simp [imps_cons]; omega,
            by simp, by simp⟩
  exact (haux Δ).2

private theorem chunkImpImpsSelf_prop (a : Formula ℕ) (Δ : List (Formula ℕ)) (off : ℕ) :
    ∀ e ∈ chunkImpImpsSelf a Δ off,
      (∀ v ∈ formulaVars e.1, v ∈ formulaVars (.imp a (imps Δ a))) ∧
      formulaSize e.1 ≤ 12 * formulaSize (.imp a (imps Δ a)) ∧
      (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := by
  unfold chunkImpImpsSelf
  have haux : ∀ Γ : List (Formula ℕ),
      let res := Γ.foldr (fun (b : Formula ℕ)
          (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ) ↦
        let (acc, cur) := st; let curIdx := off + acc.length - 1; let o := off + acc.length
        (acc ++ [(.imp cur (.imp b cur), .ax (.k cur b)),
          (.imp (.imp cur (.imp b cur)) (.imp a (.imp cur (.imp b cur))),
            .ax (.k (.imp cur (.imp b cur)) a)),
          (.imp a (.imp cur (.imp b cur)), .mp o (o + 1)),
          (.imp (.imp a (.imp cur (.imp b cur))) (.imp (.imp a cur) (.imp a (.imp b cur))),
            .ax (.s a cur (.imp b cur))),
          (.imp (.imp a cur) (.imp a (.imp b cur)), .mp (o + 2) (o + 3)),
          (.imp a (.imp b cur), .mp curIdx (o + 4))], .imp b cur))
        ([(.imp (.imp a (.imp (.imp a a) a)) (.imp (.imp a (.imp a a)) (.imp a a)),
            .ax (.s a (.imp a a) a)),
          (.imp a (.imp (.imp a a) a), .ax (.k a (.imp a a))),
          (.imp (.imp a (.imp a a)) (.imp a a), .mp (off + 1) off),
          (.imp a (.imp a a), .ax (.k a a)),
          (.imp a a, .mp (off + 3) (off + 2))], a)
      res.2 = imps Γ a ∧ ∀ e ∈ res.1,
        (∀ v ∈ formulaVars e.1, v ∈ formulaVars (.imp a (imps Γ a))) ∧
        formulaSize e.1 ≤ 12 * formulaSize (.imp a (imps Γ a)) ∧
        (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := fun Γ ↦ by
    induction Γ with
    | nil =>
      refine ⟨rfl, fun e he ↦ ?_⟩
      simp only [List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun v h ↦ by simp only [formulaVars_imp, List.mem_append] at h ⊢; tauto,
          by first | (simp; done) | (simp; omega), by simp, by simp⟩
    | cons b t ih =>
      obtain ⟨hcur, hall⟩ := ih; simp only [List.foldr_cons]; rw [hcur]
      refine ⟨rfl, fun e he ↦ ?_⟩
      rcases List.mem_append.1 he with hOld | hNew
      · obtain ⟨hv, hs, hnu, hne⟩ := hall e hOld
        exact ⟨fun v h ↦ by have := hv v h; simp [imps_cons] at this ⊢; tauto,
          hs.trans (by simp [imps_cons]), hnu, hne⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew
        rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨fun v h ↦ by simp [imps_cons] at h ⊢; tauto,
            by first | (simp [imps_cons]; done) | (simp [imps_cons]; omega),
            by simp, by simp⟩
  exact (haux Δ).2

private theorem chunkImpsDist_prop (Δ : List (Formula ℕ)) (φ ψ : Formula ℕ) (off : ℕ) :
    ∀ e ∈ chunkImpsDist Δ φ ψ off,
      (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Δ (.imp φ ψ))) ∧
      formulaSize e.1 ≤ 40 * formulaSize (imps Δ (.imp φ ψ)) ∧
      (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := by
  unfold chunkImpsDist
  have haux : ∀ Γ : List (Formula ℕ),
      let res := Γ.foldr (fun (a : Formula ℕ)
          (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × Formula ℕ × Formula ℕ) ↦
        let (acc, P, Q, R) := st; let curIdx := off + acc.length - 1; let o := off + acc.length
        let qr := Formula.imp Q R
        (acc ++ [(.imp (.imp P qr) (.imp a (.imp P qr)), .ax (.k (.imp P qr) a)),
          (.imp a (.imp P qr), .mp curIdx o),
          (.imp (.imp a (.imp P qr)) (.imp (.imp a P) (.imp a qr)), .ax (.s a P qr)),
          (.imp (.imp a P) (.imp a qr), .mp (o + 1) (o + 2)),
          (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)), .ax (.s a Q R)),
          (.imp (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))
            (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
            .ax (.k (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))) (.imp a P))),
          (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))), .mp (o + 4) (o + 5)),
          (.imp (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))))
            (.imp (.imp (.imp a P) (.imp a qr)) (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)))),
            .ax (.s (.imp a P) (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
          (.imp (.imp (.imp a P) (.imp a qr)) (.imp (.imp a P) (.imp (.imp a Q) (.imp a R))),
            .mp (o + 6) (o + 7)),
          (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)), .mp (o + 3) (o + 8))],
          .imp a P, .imp a Q, .imp a R))
        (let p := Formula.imp φ ψ
         [(.imp (.imp p (.imp (.imp p p) p)) (.imp (.imp p (.imp p p)) (.imp p p)),
            .ax (.s p (.imp p p) p)),
          (.imp p (.imp (.imp p p) p), .ax (.k p (.imp p p))),
          (.imp (.imp p (.imp p p)) (.imp p p), .mp (off + 1) off),
          (.imp p (.imp p p), .ax (.k p p)),
          (.imp p p, .mp (off + 3) (off + 2))], .imp φ ψ, φ, ψ)
      res.2 = (imps Γ (.imp φ ψ), imps Γ φ, imps Γ ψ) ∧ ∀ e ∈ res.1,
        (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Γ (.imp φ ψ))) ∧
        formulaSize e.1 ≤ 40 * formulaSize (imps Γ (.imp φ ψ)) ∧
        (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := fun Γ ↦ by
    induction Γ with
    | nil =>
      refine ⟨rfl, fun e he ↦ ?_⟩
      simp only [List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun v h ↦ by simp at h ⊢; tauto, by simp; omega, by simp, by simp⟩
    | cons a t ih =>
      obtain ⟨hPQR, hall⟩ := ih; simp only [List.foldr_cons]
      generalize hF : t.foldr _ (_, Formula.imp φ ψ, φ, ψ) = cur; rw [hF] at hPQR hall
      rcases cur with ⟨acc, P, Q, R⟩; obtain ⟨rfl, rfl, rfl⟩ := hPQR; dsimp only at hall ⊢
      have hP : formulaSize (imps t φ) ≤ formulaSize (imps t (.imp φ ψ)) := by
        simp [formulaSize_imps]; omega
      have hQ : formulaSize (imps t ψ) ≤ formulaSize (imps t (.imp φ ψ)) := by
        simp [formulaSize_imps]
      have hvP : ∀ v ∈ formulaVars (imps t φ), v ∈ formulaVars (imps t (.imp φ ψ)) := fun v h ↦ by
        rw [formulaVars_imps] at h ⊢; simp only [formulaVars_imp, List.mem_append] at h ⊢; tauto
      have hvQ : ∀ v ∈ formulaVars (imps t ψ), v ∈ formulaVars (imps t (.imp φ ψ)) := fun v h ↦ by
        rw [formulaVars_imps] at h ⊢; simp only [formulaVars_imp, List.mem_append] at h ⊢; tauto
      refine ⟨rfl, fun e he ↦ ?_⟩
      rcases List.mem_append.1 he with hOld | hNew
      · obtain ⟨hv, hs, hnu, hne⟩ := hall e hOld
        exact ⟨fun v h ↦ by simp [imps_cons, hv v h], hs.trans (by simp [imps_cons]), hnu, hne⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew
        rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨fun v h ↦ ?_, by simp only [imps_cons, formulaSize_imp]; omega,
            by simp, by simp⟩ <;>
          (simp only [imps_cons, formulaVars_imp, List.mem_append] at h ⊢; tauto)
  exact (haux Δ).2

/-- Variable and size bounds for `chunkImpsLift`. -/
theorem formulaVars_chunkImpsLift {Δ : List (Formula ℕ)} {φ : Formula ℕ} {i off : ℕ}
    {e : Formula ℕ × QBFeFregeStep} (he : e ∈ chunkImpsLift Δ φ i off) :
    (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Δ φ)) ∧
    formulaSize e.1 ≤ 3 + 2 * formulaSize (imps Δ φ) :=
  let h := chunkImpsLift_prop Δ φ i off e he; ⟨h.1, h.2.1⟩

/-- Every line of `chunkImpsLift` is purely propositional (no `.univRed` or `.ext`). -/
theorem step_clean_chunkImpsLift {Δ : List (Formula ℕ)} {φ : Formula ℕ} {i off : ℕ}
    {e : Formula ℕ × QBFeFregeStep} (he : e ∈ chunkImpsLift Δ φ i off) :
    (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) :=
  (chunkImpsLift_prop Δ φ i off e he).2.2

/-- Variable and size bounds for `chunkImpImpsSelf`. -/
theorem formulaVars_chunkImpImpsSelf {a : Formula ℕ} {Δ : List (Formula ℕ)} {off : ℕ}
    {e : Formula ℕ × QBFeFregeStep} (he : e ∈ chunkImpImpsSelf a Δ off) :
    (∀ v ∈ formulaVars e.1, v ∈ formulaVars (.imp a (imps Δ a))) ∧
    formulaSize e.1 ≤ 12 * formulaSize (.imp a (imps Δ a)) :=
  let h := chunkImpImpsSelf_prop a Δ off e he; ⟨h.1, h.2.1⟩

/-- Every line of `chunkImpImpsSelf` is purely propositional (no `.univRed` or `.ext`). -/
theorem step_clean_chunkImpImpsSelf {a : Formula ℕ} {Δ : List (Formula ℕ)} {off : ℕ}
    {e : Formula ℕ × QBFeFregeStep} (he : e ∈ chunkImpImpsSelf a Δ off) :
    (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) :=
  (chunkImpImpsSelf_prop a Δ off e he).2.2

/-- Variable and size bounds for `chunkImpsMem`. -/
theorem formulaVars_chunkImpsMem {Δ : List (Formula ℕ)} {k off : ℕ} (hk : k < Δ.length)
    {e : Formula ℕ × QBFeFregeStep} (he : e ∈ chunkImpsMem Δ k off) :
    (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Δ .falsum)) ∧
    formulaSize e.1 ≤ 12 * formulaSize (imps Δ .falsum) + 12 * formulaSize (Δ.getD k .falsum) := by
  unfold chunkImpsMem at he
  have hsub : ∀ v, v ∈ formulaVars (imps (Δ.drop k) (Δ.getD k .falsum)) →
      v ∈ formulaVars (imps Δ .falsum) := fun v hv ↦ by
    rw [formulaVars_imps] at hv ⊢
    rcases List.mem_append.1 hv with h1 | h2
    · exact List.mem_append_left _ (List.mem_flatMap.2
        (let ⟨x, hx, hvx⟩ := List.mem_flatMap.1 h1; ⟨x, (List.drop_sublist k Δ).subset hx, hvx⟩))
    · refine List.mem_append_left _ (List.mem_flatMap.2 ⟨Δ[k], List.getElem_mem hk, ?_⟩)
      rwa [List.getD_eq_getElem _ _ hk] at h2
  have hsz : formulaSize (imps (Δ.drop k) (Δ.getD k .falsum)) ≤
      formulaSize (imps Δ .falsum) + formulaSize (Δ.getD k .falsum) := by
    have := (List.drop_sublist k Δ).length_le
    have := sum_map_drop_le_imps formulaSize Δ k
    simp only [formulaSize_imps]; omega
  rcases List.mem_append.1 he with h1 | h2
  · obtain ⟨hv, hs⟩ := formulaVars_chunkImpImpsSelf h1
    have hdrop : Δ.drop k = Δ.getD k .falsum :: Δ.drop (k + 1) := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.drop_eq_getElem_cons hk
    refine ⟨fun v h ↦ hsub v (by rw [hdrop, imps_cons]; exact hv v h), ?_⟩
    rw [← imps_cons, ← hdrop] at hs; omega
  · obtain ⟨hv, hs⟩ := formulaVars_chunkImpsLift h2
    have himps : imps (Δ.take k) (imps (Δ.drop k) (Δ.getD k .falsum)) =
        imps Δ (Δ.getD k .falsum) := by rw [← imps_append, List.take_append_drop]
    rw [himps] at hv hs
    refine ⟨fun v h ↦ ?_, ?_⟩
    · have := hv v h; rw [formulaVars_imps] at this ⊢
      rcases List.mem_append.1 this with hL | hR
      · exact List.mem_append_left _ hL
      · rw [List.getD_eq_getElem _ _ hk] at hR
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨Δ[k], List.getElem_mem hk, hR⟩)
    · simp only [formulaSize_imps] at hs ⊢; omega

/-- Every line of `chunkImpsMem` is purely propositional (no `.univRed` or `.ext`). -/
theorem step_clean_chunkImpsMem {Δ : List (Formula ℕ)} {k off : ℕ}
    {e : Formula ℕ × QBFeFregeStep} (he : e ∈ chunkImpsMem Δ k off) :
    (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := by
  unfold chunkImpsMem at he
  exact (List.mem_append.1 he).elim step_clean_chunkImpImpsSelf step_clean_chunkImpsLift

/-- Variable and size bounds for `chunkImpsDist`. -/
theorem formulaVars_chunkImpsDist {Δ : List (Formula ℕ)} {φ ψ : Formula ℕ} {off : ℕ}
    {e : Formula ℕ × QBFeFregeStep} (he : e ∈ chunkImpsDist Δ φ ψ off) :
    (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Δ (.imp φ ψ))) ∧
    formulaSize e.1 ≤ 40 * formulaSize (imps Δ (.imp φ ψ)) :=
  let h := chunkImpsDist_prop Δ φ ψ off e he; ⟨h.1, h.2.1⟩

/-- Every line of `chunkImpsDist` is purely propositional (no `.univRed` or `.ext`). -/
theorem step_clean_chunkImpsDist {Δ : List (Formula ℕ)} {φ ψ : Formula ℕ} {off : ℕ}
    {e : Formula ℕ × QBFeFregeStep} (he : e ∈ chunkImpsDist Δ φ ψ off) :
    (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) :=
  (chunkImpsDist_prop Δ φ ψ off e he).2.2

/-- Variable and size bounds for `chunkImpsMp`. -/
theorem formulaVars_chunkImpsMp {Δ : List (Formula ℕ)} {φ ψ : Formula ℕ}
    {iImp iArg off : ℕ} {e : Formula ℕ × QBFeFregeStep}
    (he : e ∈ chunkImpsMp Δ φ ψ iImp iArg off) :
    (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Δ (.imp φ ψ))) ∧
    formulaSize e.1 ≤ 40 * formulaSize (imps Δ (.imp φ ψ)) := by
  unfold chunkImpsMp at he
  rcases List.mem_append.1 he with h1 | h2
  · exact formulaVars_chunkImpsDist h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl <;>
      refine ⟨fun v h ↦ ?_, by simp [formulaSize_imps]; omega⟩ <;>
      (simp only [formulaVars_imp, List.mem_append, formulaVars_imps] at h ⊢; tauto)

/-- Every line of `chunkImpsMp` is purely propositional (no `.univRed` or `.ext`). -/
theorem step_clean_chunkImpsMp {Δ : List (Formula ℕ)} {φ ψ : Formula ℕ}
    {iImp iArg off : ℕ} {e : Formula ℕ × QBFeFregeStep}
    (he : e ∈ chunkImpsMp Δ φ ψ iImp iArg off) :
    (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := by
  unfold chunkImpsMp at he
  rcases List.mem_append.1 he with h1 | h2
  · exact step_clean_chunkImpsDist h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl <;> exact ⟨by simp, by simp⟩

/-- Variable and size bounds for `chunkImpsElim`. -/
theorem formulaVars_chunkImpsElim {Γ Δ : List (Formula ℕ)} {φ : Formula ℕ}
    {iStart : ℕ} {args : List ℕ} {off : ℕ} {e : Formula ℕ × QBFeFregeStep}
    (he : e ∈ chunkImpsElim Γ Δ φ iStart args off) :
    (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Γ (imps Δ φ))) ∧
    formulaSize e.1 ≤ 40 * formulaSize (imps Γ (imps Δ φ)) := by
  unfold chunkImpsElim at he
  have haux : ∀ (l : List ((Formula ℕ × ℕ) × ℕ)) (st : List (Formula ℕ × QBFeFregeStep) × ℕ),
      (∀ item ∈ l, item.2 < Δ.length ∧ Δ[item.2]?.getD .falsum = item.1.1) →
      (∀ e ∈ st.1, (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Γ (imps Δ φ))) ∧
        formulaSize e.1 ≤ 40 * formulaSize (imps Γ (imps Δ φ))) →
      ∀ e ∈ (l.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × ℕ) (item : (Formula ℕ × ℕ) × ℕ) ↦
        let c := chunkImpsMp Γ item.1.1 (imps (Δ.drop (item.2 + 1)) φ) st.2 item.1.2
          (off + st.1.length)
        (st.1 ++ c, off + st.1.length + c.length - 1)) st).1,
        (∀ v ∈ formulaVars e.1, v ∈ formulaVars (imps Γ (imps Δ φ))) ∧
        formulaSize e.1 ≤ 40 * formulaSize (imps Γ (imps Δ φ)) := fun l ↦ by
    induction l with
    | nil => intro _ _ hst; exact hst
    | cons item _ ih =>
      intro st hl hst; simp only [List.foldl_cons]
      refine ih _ (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) (fun e he' ↦ ?_)
      rcases List.mem_append.1 he' with hOld | hNew
      · exact hst e hOld
      · obtain ⟨hv, hs⟩ := formulaVars_chunkImpsMp hNew
        obtain ⟨hkLt, hkEq⟩ := hl item (by simp)
        have haEq : Δ[item.2] = item.1.1 := by
          rw [List.getElem?_eq_getElem hkLt] at hkEq; exact hkEq
        have haMem : item.1.1 ∈ Δ := haEq ▸ List.getElem_mem hkLt
        have hdropCons : Δ.drop item.2 = item.1.1 :: Δ.drop (item.2 + 1) := by
          rw [← haEq]; exact List.drop_eq_getElem_cons hkLt
        have hdropSub : ∀ v ∈ formulaVars (imps (Δ.drop (item.2 + 1)) φ),
            v ∈ formulaVars (imps Δ φ) := fun v h ↦ by
          rw [formulaVars_imps] at h ⊢
          rcases List.mem_append.1 h with hL | hR
          · exact List.mem_append_left _ (List.mem_flatMap.2
              (let ⟨x, hx, hvx⟩ := List.mem_flatMap.1 hL;
                ⟨x, (List.drop_sublist _ _).subset hx, hvx⟩))
          · exact List.mem_append_right _ hR
        have hdropSz : formulaSize (.imp item.1.1 (imps (Δ.drop (item.2 + 1)) φ)) ≤
            formulaSize (imps Δ φ) := by
          have := (List.drop_sublist item.2 Δ).length_le
          have := sum_map_drop_le_imps formulaSize Δ item.2
          rw [← imps_cons, ← hdropCons]; simp only [formulaSize_imps]; omega
        refine ⟨fun v h ↦ ?_, ?_⟩
        · have := hv v h; rw [formulaVars_imps] at this ⊢
          rcases List.mem_append.1 this with hL | hR
          · exact List.mem_append_left _ hL
          · simp only [formulaVars_imp, List.mem_append] at hR
            rcases hR with haV | hdV
            · refine List.mem_append_right _ ?_
              rw [formulaVars_imps]
              exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, haMem, haV⟩)
            · exact List.mem_append_right _ (hdropSub v hdV)
        · simp only [formulaSize_imps] at hs hdropSz ⊢; omega
  refine haux ((Δ.zip args).zipIdx) ([], iStart) (fun item hitem ↦ ?_) (fun _ h ↦ by simp at h) e he
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hitem
  simp only [Nat.zero_add, Nat.sub_zero] at hlt hget
  have hltΔ : item.2 < Δ.length := by
    rw [List.length_zip] at hlt; exact lt_of_lt_of_le hlt (Nat.min_le_left _ _)
  refine ⟨hltΔ, ?_⟩
  rw [List.getElem?_eq_getElem hltΔ, Option.getD_some]
  have hz : (Δ.zip args)[item.2] = (Δ[item.2], args[item.2]'(by
      rw [List.length_zip] at hlt; exact lt_of_lt_of_le hlt (Nat.min_le_right _ _))) :=
    List.getElem_zip
  rw [hget, hz]

/-- Every line of `chunkImpsElim` is purely propositional (no `.univRed` or `.ext`). -/
theorem step_clean_chunkImpsElim {Γ Δ : List (Formula ℕ)} {φ : Formula ℕ}
    {iStart : ℕ} {args : List ℕ} {off : ℕ} {e : Formula ℕ × QBFeFregeStep}
    (he : e ∈ chunkImpsElim Γ Δ φ iStart args off) :
    (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := by
  unfold chunkImpsElim at he
  have haux : ∀ (l : List ((Formula ℕ × ℕ) × ℕ)) (st : List (Formula ℕ × QBFeFregeStep) × ℕ),
      (∀ e ∈ st.1, (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ)) →
      ∀ e ∈ (l.foldl (fun st item ↦
        let (acc, curIdx) := st; let ((a, iArg), k) := item
        let c := chunkImpsMp Γ a (imps (Δ.drop (k + 1)) φ) curIdx iArg (off + acc.length)
        (acc ++ c, off + acc.length + c.length - 1)) st).1,
        (∀ i' u b, e.2 ≠ .univRed i' u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := fun l ↦ by
    induction l with
    | nil => intro _ h; exact h
    | cons _ _ ih =>
      intro st hst; refine ih _ fun e he' ↦ (List.mem_append.1 he').elim (hst e)
        step_clean_chunkImpsMp
  exact haux _ _ (fun _ h ↦ by simp at h) e he

end PrenexQBF
end PaperLib
