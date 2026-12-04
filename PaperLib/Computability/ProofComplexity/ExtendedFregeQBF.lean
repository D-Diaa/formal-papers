module

public import PaperLib.Computability.ProofComplexity.PCNF

import Mathlib.Data.Bool.Basic
import Mathlib.Tactic.Ring

/-!
# Extended Frege with Universal Reduction ($\mathrm{eFrege}{+}\forall\mathrm{red}$)

Prefix-respecting extension variable contexts, line-based Extended Frege derivations with the
universal reduction rule ($\forall\mathrm{red}$) over `Cslib.Logic.PL.Proposition ℕ` and
`Cslib.Logic.PL.Frege.IsAxiom`, soundness for closed PCNF QBFs, constructive compilation of
`FregeDeriv` trees into `EFregeLine` sequences with exact syntactic size bounds, and the
universal-reduction elimination of negated winning strategies.

## Main definitions

- `PaperLib.ProofComplexity.QBF.ExtDef`, `PaperLib.ProofComplexity.QBF.ExtCtx`,
  `PaperLib.ProofComplexity.QBF.ExtCtx.WellFormed`, `PaperLib.ProofComplexity.QBF.ExtCtx.evalExt`:
  prefix-ordered extension variable contexts and their semantic extension.
- `PaperLib.ProofComplexity.QBF.EFregeStep`, `PaperLib.ProofComplexity.QBF.EFregeLine`,
  `PaperLib.ProofComplexity.QBF.EFregeRedProof`:
  $\mathrm{eFrege}{+}\forall\mathrm{red}$ derivations, validity, refutations, and syntactic size.
- `PaperLib.ProofComplexity.QBF.compileFregeDeriv`,
  `PaperLib.ProofComplexity.QBF.reduceOneUnivStep`,
  `PaperLib.ProofComplexity.QBF.reduceUnivList`:
  linear compilation of Frege trees and right-to-left universal-reduction strategy elimination.

## Main results

- `PaperLib.ProofComplexity.QBF.EFregeRedProof.sound`: soundness of
  $\mathrm{eFrege}{+}\forall\mathrm{red}$ for closed PCNF QBFs.
- `PaperLib.ProofComplexity.QBF.compileFregeDeriv_valid`: soundness and exact size accounting of
  `compileFregeDeriv`.
- `PaperLib.ProofComplexity.QBF.efrege_reduce_negated_strategy`: linear-size universal-reduction
  elimination of a negated winning strategy into `⊥`.

## References

- O. Beyersdorff, J. Blinkhorn, L. Chew, and J. Pich, *Propositional and QBF Frege systems*,
  Journal of the ACM 67(5):1–41, 2020, doi:10.1145/3400294.
- L. Chew, *Hardness and optimality in QBF proof complexity revisiting merge resolution*,
  SAT 2021, LNCS 12831, pp. 98–115, 2021, doi:10.1007/978-3-030-80223-3_8.
-/

public section

namespace PaperLib.ProofComplexity.QBF

open Cslib.Logic.PL
open Cslib.Logic.PL.Frege

/-! ### Extension Contexts and Prefix Placement -/

/-- An extension variable definition introducing fresh variable `var` at prefix level `level` with
defining formula `rhs` (meaning `var ↔ rhs`). Level `level` places the extension variable
immediately to the left of original variable `level` (strictly left of every original variable
`u ≥ level`, depending only on original variables `< level` and earlier extensions of level
`≤ level`). -/
@[ext] structure ExtDef : Type where
  /-- Extension variable identifier (`≥ qpref.length`). -/
  var : ℕ
  /-- Prefix placement level (`≤ qpref.length`). -/
  level : ℕ
  /-- Defining propositional formula `ψ`. -/
  rhs : Proposition ℕ
  deriving DecidableEq

/-- An extension context is a list of extension definitions (head = newest, tail = earliest). -/
abbrev ExtCtx : Type := List ExtDef

namespace ExtCtx

/-- An extension context `Γ` is valid for prefix `qpref` if each extension variable is fresh
(`≥ qpref.length` and distinct from earlier extensions), has `level ≤ qpref.length`, and its
defining formula uses only original variables `< d.level` or strictly earlier extension variables
with level `≤ d.level`. -/
@[expose] def WellFormed (qpref : Prefix) : ExtCtx → Prop
  | [] => True
  | d :: rest =>
    WellFormed qpref rest ∧
    qpref.length ≤ d.var ∧
    d.level ≤ qpref.length ∧
    (∀ d' ∈ rest, d'.var ≠ d.var) ∧
    (∀ v ∈ propVars d.rhs,
      (v < d.level) ∨ (∃ d' ∈ rest, d'.var = v ∧ d'.level ≤ d.level))

@[simp] theorem wellFormed_nil (qpref : Prefix) : WellFormed qpref [] ↔ True := Iff.rfl

/-- Whether variable `v` is strictly to the left of original variable `u` in `(qpref, Γ)`. -/
@[expose] def VarBefore (Γ : ExtCtx) (u v : ℕ) : Prop :=
  v < u ∨ ∃ d ∈ Γ, d.var = v ∧ d.level ≤ u

/-- Whether variable `v` is at or to the left of original variable `u` (the side condition for
`∀red` on universal `u`). -/
@[expose] def VarLe (Γ : ExtCtx) (u v : ℕ) : Prop :=
  v = u ∨ VarBefore Γ u v

/-- Every variable in `φ` is at or to the left of `u` in `(qpref, Γ)`. -/
@[expose] def FormulaVarsLe (Γ : ExtCtx) (u : ℕ) (φ : Proposition ℕ) : Prop :=
  ∀ v ∈ propVars φ, VarLe Γ u v

/-- Every variable in `φ` is strictly to the left of `u` in `(qpref, Γ)`. -/
@[expose] def FormulaVarsBefore (Γ : ExtCtx) (u : ℕ) (φ : Proposition ℕ) : Prop :=
  ∀ v ∈ propVars φ, VarBefore Γ u v

/-- Semantic extension of a base assignment `α : ℕ → Bool` across `Γ`. -/
@[expose] def evalExt (α : ℕ → Bool) : ExtCtx → ℕ → Bool
  | [] => α
  | d :: rest =>
    let valRest := evalExt α rest
    Function.update valRest d.var (d.rhs.eval valRest)

/-- Every declared extension variable in a well-formed context satisfies `qpref.length ≤ e.var`. -/
theorem length_le_var_of_mem {qpref : Prefix} {Γ : ExtCtx} (hΓ : WellFormed qpref Γ)
    {e : ExtDef} (he : e ∈ Γ) : qpref.length ≤ e.var := by
  induction Γ with
  | nil => cases he
  | cons d rest ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact hΓ.2.1
    · exact ih hΓ.1 hmem

/-- Base variables `< qpref.length` are untouched by `evalExt`. -/
theorem evalExt_of_lt {qpref : Prefix} {Γ : ExtCtx} (hΓ : WellFormed qpref Γ) (α : ℕ → Bool)
    {v : ℕ} (hv : v < qpref.length) : evalExt α Γ v = α v := by
  induction Γ with
  | nil => rfl
  | cons d rest ih =>
    rcases hΓ with ⟨hrest, hdvar, _, _, _⟩
    simp only [evalExt, Function.update_of_ne (by omega : v ≠ d.var)]
    exact ih hrest

/-- Every extension axiom `d.var ↔ d.rhs` evaluates to `true` under `evalExt α Γ`. -/
theorem evalExt_def_eq {qpref : Prefix} {Γ : ExtCtx} (hΓ : WellFormed qpref Γ) (α : ℕ → Bool)
    {d : ExtDef} (hd : d ∈ Γ) :
    evalExt α Γ d.var = d.rhs.eval (evalExt α Γ) := by
  induction Γ with
  | nil => cases hd
  | cons d₀ rest ih =>
    rcases hΓ with ⟨hrest, hd₀var, hd₀lvl, hfresh, hrhs⟩
    have hrest_agree : ∀ v ∈ propVars d₀.rhs,
        evalExt α (d₀ :: rest) v = evalExt α rest v := by
      intro v hv
      simp only [evalExt]
      have hne : v ≠ d₀.var := by
        rcases hrhs v hv with hlt | ⟨d', hd', rfl, _⟩
        · omega
        · exact hfresh d' hd'
      exact Function.update_of_ne hne _ _
    rcases List.mem_cons.mp hd with rfl | hmem
    · simp only [evalExt, Function.update_self]
      exact (eval_congr_propVars hrest_agree).symm
    · have hne : d.var ≠ d₀.var := hfresh d hmem
      have hvar_eq : evalExt α (d₀ :: rest) d.var = evalExt α rest d.var := by
        simp only [evalExt, Function.update_of_ne hne]
      rw [hvar_eq, ih hrest hmem]
      refine eval_congr_propVars fun v hv ↦ ?_
      have hv_ne : v ≠ d₀.var := by
        have haux : ∀ {Γ' : ExtCtx}, WellFormed qpref Γ' → ∀ {e : ExtDef}, e ∈ Γ' →
            ∀ w ∈ propVars e.rhs, w < qpref.length ∨ ∃ e' ∈ Γ', e'.var = w := by
          intro Γ'
          induction Γ' with
          | nil => intro _ _ he; cases he
          | cons e₀ r ihr =>
            intro hval e he w hw
            rcases hval with ⟨hr, _, he₀lvl, _, he₀rhs⟩
            rcases List.mem_cons.mp he with rfl | her
            · rcases he₀rhs w hw with hlt | ⟨e', he', rfl, _⟩
              · exact Or.inl (by omega)
              · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', rfl⟩
            · rcases ihr hr her w hw with hlt | ⟨e', he', hwe⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hwe⟩
        rcases haux hrest hmem v hv with hlt | ⟨e', he', rfl⟩
        · omega
        · exact hfresh e' he'
      simp only [evalExt, Function.update_of_ne hv_ne]

/-- If `α` and `β` agree on all original variables `< u`, then `evalExt α Γ` and `evalExt β Γ`
agree on all variables satisfying `VarBefore Γ u`. -/
theorem evalExt_congr_before {qpref : Prefix} {Γ : ExtCtx} (hΓ : WellFormed qpref Γ)
    {α β : ℕ → Bool} {u : ℕ} (hu : u ≤ qpref.length) (hagree : ∀ v < u, α v = β v) :
    ∀ v, VarBefore Γ u v → evalExt α Γ v = evalExt β Γ v := by
  induction Γ with
  | nil =>
    intro v hv
    rcases hv with hlt | ⟨d, hd, _⟩
    · exact hagree v hlt
    · cases hd
  | cons d rest ih =>
    have hΓ' := hΓ
    rcases hΓ with ⟨hrest, hdvar, hdlvl, hfresh, hrhs⟩
    intro v hv
    rcases hv with hlt | ⟨e, he, rfl, helvl⟩
    · rw [evalExt_of_lt hΓ' α (by omega), evalExt_of_lt hΓ' β (by omega)]
      exact hagree v hlt
    · rcases List.mem_cons.mp he with rfl | hmem
      · simp only [evalExt, Function.update_self]
        refine eval_congr_propVars fun w hw ↦ ?_
        apply ih hrest
        rcases hrhs w hw with hwlt | ⟨d', hd', rfl, hd'lvl⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨d', hd', rfl, by omega⟩
      · have hne : e.var ≠ d.var := hfresh e hmem
        simp only [evalExt, Function.update_of_ne hne]
        exact ih hrest e.var (Or.inr ⟨e, hmem, rfl, helvl⟩)

/-- Monotonicity of `VarBefore` when extending `Γ`. -/
theorem varBefore_cons {Γ : ExtCtx} {d : ExtDef} {u v : ℕ} (h : VarBefore Γ u v) :
    VarBefore (d :: Γ) u v := by
  rcases h with hlt | ⟨e, he, hev, hel⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hev, hel⟩

/-- Monotonicity of `VarBefore` in `u`. -/
theorem varBefore_mono {Γ : ExtCtx} {u₁ u₂ v : ℕ} (hu : u₁ ≤ u₂) (h : VarBefore Γ u₁ v) :
    VarBefore Γ u₂ v := by
  rcases h with hlt | ⟨e, he, hev, hel⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨e, he, hev, by omega⟩

/-- Monotonicity of `FormulaVarsBefore` when extending `Γ`. -/
theorem formulaVarsBefore_cons {Γ : ExtCtx} {d : ExtDef} {u : ℕ} {φ : Proposition ℕ}
    (h : FormulaVarsBefore Γ u φ) : FormulaVarsBefore (d :: Γ) u φ :=
  fun v hv ↦ varBefore_cons (h v hv)

/-- Total syntactic size of an extension context: sum of `propSize d.rhs + 4` over all
definitions. -/
@[expose] def size (Γ : ExtCtx) : ℕ :=
  (Γ.map (fun d ↦ propSize d.rhs + 4)).sum

@[simp] theorem size_nil : size [] = 0 := rfl

@[simp] theorem size_cons (d : ExtDef) (Γ : ExtCtx) :
    size (d :: Γ) = propSize d.rhs + 4 + size Γ := rfl

theorem size_reverse (Γ : ExtCtx) :
    size Γ.reverse = (Γ.map fun d ↦ propSize d.rhs).sum + Γ.length * 4 := by
  induction Γ with
  | nil => rfl
  | cons d rest ih =>
    simp only [size, List.reverse_cons, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_cons] at ih ⊢
    omega

end ExtCtx

/-! ### $\mathrm{eFrege}{+}\forall\mathrm{red}$ Proof System -/

/-- Justification of a single line in an $\mathrm{eFrege}{+}\forall\mathrm{red}$ derivation. -/
inductive EFregeStep : Type
  /-- Matrix clause axiom `Φ.matrix[idx]`. -/
  | matrixAx (idx : ℕ) : EFregeStep
  /-- Extension axiom `d.var ↔ d.rhs` for `d ∈ Γ`. -/
  | extAx (idx : ℕ) : EFregeStep
  /-- Propositional Frege axiom schema (`Cslib.Logic.PL.Frege.IsAxiom`). -/
  | fregeAx : EFregeStep
  /-- Modus ponens from earlier line indices `i` (`φ → ψ`) and `j` (`φ`). -/
  | mp (i j : ℕ) : EFregeStep
  /-- Universal reduction (`∀red`) on earlier line `i`, universal variable `u`,
  substituting truth constant `val` (`false ↦ ⊥`, `true ↦ ⊤`). -/
  | forallRed (i u : ℕ) (val : Bool) : EFregeStep
  deriving DecidableEq

/-- A line in an $\mathrm{eFrege}{+}\forall\mathrm{red}$ derivation pairs a formula with its
inference rule justification. -/
@[ext] structure EFregeLine : Type where
  /-- Derived formula. -/
  formula : Proposition ℕ
  /-- Justification step. -/
  step : EFregeStep
  deriving DecidableEq

/-- An $\mathrm{eFrege}{+}\forall\mathrm{red}$ derivation consists of an extension context and a
list of justified proof lines. -/
@[ext] structure EFregeRedProof : Type where
  /-- Extension variable definitions (head = newest, tail = earliest). -/
  exts : ExtCtx
  /-- Sequence of proof lines (earliest first, conclusion last). -/
  lines : List EFregeLine
  deriving DecidableEq

namespace EFregeRedProof

/-- Whether a single line at index `idx` in `lines` is validly justified for `(Φ, Γ)`. -/
@[expose] def LineValid (Φ : PCNF) (Γ : ExtCtx) (lines : List EFregeLine) (idx : ℕ)
    (line : EFregeLine) : Prop :=
  match line.step with
  | .matrixAx cIdx =>
    ∃ hc : cIdx < Φ.matrix.length, line.formula = clauseToProp (Φ.matrix[cIdx]'hc)
  | .extAx eIdx =>
    ∃ he : eIdx < Γ.length,
      let d := Γ[eIdx]'he
      line.formula = propIff (.atom d.var) d.rhs
  | .fregeAx => IsAxiom line.formula
  | .mp i j =>
    i < idx ∧ j < idx ∧
      ∃ hi' : i < lines.length, ∃ hj' : j < lines.length,
        (lines[i]'hi').formula = Proposition.imp (lines[j]'hj').formula line.formula
  | .forallRed i u val =>
    i < idx ∧ ∃ hi' : i < lines.length,
      Prefix.isUniv Φ.prefix_ u = true ∧
      ExtCtx.FormulaVarsLe Γ u (lines[i]'hi').formula ∧
      line.formula = substVar (lines[i]'hi').formula u (if val then ⊤ else ⊥)

/-- Appending lines to the right preserves validity of all earlier lines. -/
theorem lineValid_append_left {Φ : PCNF} {Γ : ExtCtx} {L₁ L₂ : List EFregeLine} {idx : ℕ}
    (hidx : idx < L₁.length) (hval : LineValid Φ Γ L₁ idx (L₁[idx]'hidx)) :
    LineValid Φ Γ (L₁ ++ L₂) idx ((L₁ ++ L₂)[idx]'(by simp; omega)) := by
  have hget : (L₁ ++ L₂)[idx]'(by simp; omega) = L₁[idx]'hidx := List.getElem_append_left hidx
  rw [hget]
  rcases hline : L₁[idx]'hidx with ⟨f, st⟩
  rw [hline] at hval
  cases st with
  | matrixAx _ | extAx _ | fregeAx => exact hval
  | mp i j =>
    rcases hval with ⟨hi, hj, hi', hj', heq⟩
    exact ⟨hi, hj, by simp; omega, by simp; omega, by
      rw [List.getElem_append_left hi', List.getElem_append_left hj']; exact heq⟩
  | forallRed i u val =>
    rcases hval with ⟨hi, hi', hu, hvars, hform⟩
    exact ⟨hi, by simp; omega, hu,
      by rw [List.getElem_append_left hi']; exact hvars,
      by rw [List.getElem_append_left hi']; exact hform⟩

/-- A derivation `π` is valid for `Φ` if its extension context is valid for `Φ.prefix_` and every
line is validly justified. -/
@[expose] def WellFormed (Φ : PCNF) (π : EFregeRedProof) : Prop :=
  ExtCtx.WellFormed Φ.prefix_ π.exts ∧
  ∀ idx (hidx : idx < π.lines.length), LineValid Φ π.exts π.lines idx (π.lines[idx]'hidx)

/-- A derivation `π` is a refutation of `Φ` if it is valid and its last line is `⊥`. -/
@[expose] def IsRefutation (Φ : PCNF) (π : EFregeRedProof) : Prop :=
  π.WellFormed Φ ∧ ∃ hne : π.lines ≠ [], (π.lines.getLast hne).formula = ⊥

/-- Syntactic size of an $\mathrm{eFrege}{+}\forall\mathrm{red}$ derivation: total formula size
of all extension definitions and proof lines. -/
@[expose] def size (π : EFregeRedProof) : ℕ :=
  ExtCtx.size π.exts + (π.lines.map (fun l ↦ propSize l.formula)).sum

theorem size_mk (exts : ExtCtx) (lines : List EFregeLine) :
    size ⟨exts, lines⟩ = ExtCtx.size exts + (lines.map (fun l ↦ propSize l.formula)).sum := rfl

/-! ### Soundness of $\mathrm{eFrege}{+}\forall\mathrm{red}$ -/

/-- Every line in a valid $\mathrm{eFrege}{+}\forall\mathrm{red}$ derivation evaluates to `true`
under the extension of any winning existential strategy play. -/
theorem eval_line_eq_true_of_wellFormed {Φ : PCNF} (hclosed : Φ.IsClosed)
    {g : ExistStrategy Φ.prefix_} (hg : g.IsWinning)
    {π : EFregeRedProof} (hval : π.WellFormed Φ) :
    ∀ idx (hidx : idx < π.lines.length) (β : ℕ → Bool),
      (π.lines[idx]'hidx).formula.eval (ExtCtx.evalExt (g.play β) π.exts) = true := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx β
    have hline := hval.2 idx hidx
    cases hstep : (π.lines[idx]'hidx).step with
    | matrixAx cIdx =>
      simp only [LineValid, hstep] at hline
      rcases hline with ⟨hc, hform⟩
      rw [hform]
      have hmat := (CNF.eval_eq_true_iff (g.play β) Φ.matrix).mp (hg β)
        (Φ.matrix[cIdx]'hc) (List.getElem_mem hc)
      rw [← eval_clauseToProp_bool (g.play β)] at hmat
      refine (eval_congr_propVars fun v hv ↦ ?_).trans hmat
      rcases mem_propVars_clauseToProp_iff.mp hv with ⟨l, hl, rfl⟩
      exact ExtCtx.evalExt_of_lt hval.1 (g.play β) (hclosed _ (List.getElem_mem hc) l hl)
    | extAx eIdx =>
      simp only [LineValid, hstep] at hline
      rcases hline with ⟨he, hform⟩
      rw [hform, eval_propIff_bool, Proposition.eval_atom_bool]
      rw [ExtCtx.evalExt_def_eq hval.1 (g.play β) (List.getElem_mem he)]
      simp
    | fregeAx =>
      simp only [LineValid, hstep] at hline
      exact hline.eval _
    | mp i j =>
      simp only [LineValid, hstep] at hline
      rcases hline with ⟨hi, hj, hi', hj', heq⟩
      have h1 := ih i hi hi' β
      have h2 := ih j hj hj' β
      rw [heq, Proposition.eval_imp_bool, h2] at h1
      simpa using h1
    | forallRed i u val =>
      simp only [LineValid, hstep] at hline
      rcases hline with ⟨hi, hi', hu, hvars, hform⟩
      rw [hform, eval_substVar_bool]
      have hβ' := ih i hi hi' (Function.update β u val)
      refine (eval_congr_propVars fun v hv ↦ ?_).trans hβ'
      have hconst : (if val then (⊤ : Proposition ℕ) else ⊥).eval
          (ExtCtx.evalExt (g.play β) π.exts) = val := by cases val <;> simp
      rcases hvars v hv with hvu | hbef
      · subst hvu
        simp only [Function.update_self, hconst]
        have hu_lt : v < Φ.prefix_.length := Prefix.lt_length_of_isUniv hu
        rw [ExtCtx.evalExt_of_lt hval.1 (g.play (Function.update β v val)) hu_lt,
            ExistStrategy.play_of_isExist_false _ _ (Prefix.isExist_eq_false_of_isUniv hu)]
        simp
      · have hne : v ≠ u := by
          rcases hbef with hlt | ⟨d, hd, rfl, _⟩
          · omega
          · have hu_lt := Prefix.lt_length_of_isUniv hu
            have := ExtCtx.length_le_var_of_mem hval.1 hd
            omega
        rw [Function.update_of_ne hne]
        have hu_le : u ≤ Φ.prefix_.length := Nat.le_of_lt (Prefix.lt_length_of_isUniv hu)
        refine ExtCtx.evalExt_congr_before hval.1 hu_le (fun w hw ↦ ?_) v hbef
        cases hwe : Prefix.isExist Φ.prefix_ w with
        | false =>
          rw [ExistStrategy.play_of_isExist_false _ _ hwe,
              ExistStrategy.play_of_isExist_false _ _ hwe,
              Function.update_of_ne (by omega : w ≠ u)]
        | true =>
          rw [ExistStrategy.play_of_isExist _ _ hwe, ExistStrategy.play_of_isExist _ _ hwe]
          exact g.dep w hwe β (Function.update β u val) fun u' hu' _ ↦ by
            rw [Function.update_of_ne (by omega : u' ≠ u)]

/-- Soundness of $\mathrm{eFrege}{+}\forall\mathrm{red}$: any closed PCNF admitting an
$\mathrm{eFrege}{+}\forall\mathrm{red}$ refutation evaluates to false. -/
theorem sound {Φ : PCNF} (hclosed : Φ.IsClosed) {π : EFregeRedProof}
    (href : π.IsRefutation Φ) : Φ.IsFalse := by
  rw [PCNF.isFalse_iff_not_isTrue]
  intro htrue
  rcases (PCNF.isTrue_iff_exists_winning_existStrategy hclosed).mp htrue with ⟨g, hg⟩
  rcases href with ⟨hval, hne, hlast⟩
  have hlen : π.lines.length - 1 < π.lines.length := by
    have : 0 < π.lines.length := List.length_pos_of_ne_nil hne
    omega
  have hev := eval_line_eq_true_of_wellFormed hclosed hg hval (π.lines.length - 1) hlen
    (fun _ ↦ false)
  rw [List.getLast_eq_getElem] at hlast
  rw [hlast, Proposition.eval_bot_bool] at hev
  cases hev

end EFregeRedProof

/-! ### Constructive Compilation of `FregeDeriv` into `EFregeLine` -/

/-- Helper extracting the premise index if `d` is a `.hyp` leaf, or `fallback` otherwise. -/
def fregeNodeIdx (premiseIdx : Proposition ℕ → ℕ) {Γ : List (Proposition ℕ)} :
    {φ : Proposition ℕ} → FregeDeriv Γ φ → ℕ → ℕ
  | _, .hyp (φ := θ) _, _ => premiseIdx θ
  | _, _, fallback => fallback

/-- Compile a `FregeDeriv Γ φ` derivation tree into a linear list of `EFregeLine`s appended to
`acc`, resolving hypothesis leaves via `premiseIdx : Proposition ℕ → ℕ`. -/
def compileFregeDeriv (premiseIdx : Proposition ℕ → ℕ) (Γ : List (Proposition ℕ)) :
    {φ : Proposition ℕ} → FregeDeriv Γ φ → List EFregeLine → List EFregeLine
  | _, .hyp _, acc => acc
  | φ, .ax _, acc => acc ++ [⟨φ, .fregeAx⟩]
  | _, .mp (ψ := ψ) d₁ d₂, acc =>
    let acc1 := compileFregeDeriv premiseIdx Γ d₁ acc
    let i1 := fregeNodeIdx premiseIdx d₁ (acc1.length - 1)
    let acc2 := compileFregeDeriv premiseIdx Γ d₂ acc1
    let i2 := fregeNodeIdx premiseIdx d₂ (acc2.length - 1)
    acc2 ++ [⟨ψ, .mp i1 i2⟩]

/-- Index of the conclusion of a compiled `FregeDeriv` inside `compileFregeDeriv`. -/
def compileFregeDerivIdx (premiseIdx : Proposition ℕ → ℕ) (Γ : List (Proposition ℕ))
    {φ : Proposition ℕ} (d : FregeDeriv Γ φ) (acc : List EFregeLine) : ℕ :=
  fregeNodeIdx premiseIdx d ((compileFregeDeriv premiseIdx Γ d acc).length - 1)

/-- Prefix preservation of `compileFregeDeriv`. -/
theorem exists_append_compileFregeDeriv (premiseIdx : Proposition ℕ → ℕ) (Γ : List (Proposition ℕ))
    {φ : Proposition ℕ} (d : FregeDeriv Γ φ) (acc : List EFregeLine) :
    ∃ suffix : List EFregeLine, compileFregeDeriv premiseIdx Γ d acc = acc ++ suffix := by
  induction d generalizing acc with
  | hyp _ => exact ⟨[], by simp [compileFregeDeriv]⟩
  | ax _ => exact ⟨_, rfl⟩
  | @mp ψ χ d₁ d₂ ih1 ih2 =>
    rcases ih1 acc with ⟨s₁, hs₁⟩
    rcases ih2 (compileFregeDeriv premiseIdx Γ d₁ acc) with ⟨s₂, hs₂⟩
    let acc1 := compileFregeDeriv premiseIdx Γ d₁ acc
    let i1 := fregeNodeIdx premiseIdx d₁ (acc1.length - 1)
    let acc2 := compileFregeDeriv premiseIdx Γ d₂ acc1
    let i2 := fregeNodeIdx premiseIdx d₂ (acc2.length - 1)
    refine ⟨s₁ ++ s₂ ++ [⟨χ, .mp i1 i2⟩], ?_⟩
    change acc2 ++ [⟨χ, .mp i1 i2⟩] = acc ++ (s₁ ++ s₂ ++ [⟨χ, .mp i1 i2⟩])
    rw [show acc2 = acc1 ++ s₂ from hs₂, show acc1 = acc ++ s₁ from hs₁]
    simp only [List.append_assoc]

/-- Total formula size of lines emitted by `compileFregeDeriv`. -/
@[expose] def fregeEmitSize {Γ : List (Proposition ℕ)} :
    {φ : Proposition ℕ} → FregeDeriv Γ φ → ℕ
  | _, .hyp _ => 0
  | φ, .ax _ => propSize φ
  | _, .mp (ψ := ψ) d₁ d₂ => fregeEmitSize d₁ + fregeEmitSize d₂ + propSize ψ

/-- Exact formula-size increment of `compileFregeDeriv`. -/
theorem sum_size_compileFregeDeriv (premiseIdx : Proposition ℕ → ℕ) (Γ : List (Proposition ℕ))
    {φ : Proposition ℕ} (d : FregeDeriv Γ φ) (acc : List EFregeLine) :
    ((compileFregeDeriv premiseIdx Γ d acc).map (fun l ↦ propSize l.formula)).sum =
      (acc.map (fun l ↦ propSize l.formula)).sum + fregeEmitSize d := by
  induction d generalizing acc with
  | hyp _ => simp [compileFregeDeriv, fregeEmitSize]
  | ax _ => simp [compileFregeDeriv, fregeEmitSize]
  | mp d₁ d₂ ih1 ih2 =>
    simp only [compileFregeDeriv, fregeEmitSize, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    rw [ih2, ih1]; omega

/-- Linear formula-size bound on `FregeDeriv.subst` for closed derivations. -/
theorem fregeEmitSize_subst_le {σ : ℕ → Proposition ℕ} {M : ℕ} (hM : 1 ≤ M)
    (hσ : ∀ k, propSize (σ k) ≤ M) {φ₀ : Proposition ℕ} (d₀ : FregeDeriv [] φ₀) :
    fregeEmitSize (d₀.subst σ) ≤ fregeEmitSize d₀ * M := by
  induction d₀ with
  | hyp h => cases h
  | ax _ =>
    simpa only [FregeDeriv.subst_ax, fregeEmitSize] using
      propSize_subst_le hM _ (fun k _ ↦ hσ k)
  | @mp ψ χ d₁ d₂ ih1 ih2 =>
    simp only [FregeDeriv.subst_mp, fregeEmitSize]
    have hχ := propSize_subst_le hM χ (fun k _ ↦ hσ k)
    calc fregeEmitSize (d₁.subst σ) + fregeEmitSize (d₂.subst σ) + propSize (χ.subst σ)
        ≤ fregeEmitSize d₁ * M + fregeEmitSize d₂ * M + propSize χ * M := by omega
      _ = (fregeEmitSize d₁ + fregeEmitSize d₂ + propSize χ) * M := by ring

/-- Correctness of `compileFregeDeriv`. -/
theorem compileFregeDeriv_valid {Φ : PCNF} {ext : ExtCtx} {Γ : List (Proposition ℕ)}
    {premiseIdx : Proposition ℕ → ℕ} {acc : List EFregeLine}
    (hacc : ∀ idx (hidx : idx < acc.length),
      EFregeRedProof.LineValid Φ ext acc idx (acc[idx]'hidx))
    (hprem : ∀ ψ ∈ Γ, ∃ h : premiseIdx ψ < acc.length, (acc[premiseIdx ψ]'h).formula = ψ)
    {φ : Proposition ℕ} (d : FregeDeriv Γ φ) :
    (∀ idx (hidx : idx < (compileFregeDeriv premiseIdx Γ d acc).length),
      EFregeRedProof.LineValid Φ ext (compileFregeDeriv premiseIdx Γ d acc) idx
        ((compileFregeDeriv premiseIdx Γ d acc)[idx]'hidx)) ∧
    ∃ h : compileFregeDerivIdx premiseIdx Γ d acc < (compileFregeDeriv premiseIdx Γ d acc).length,
      ((compileFregeDeriv premiseIdx Γ d acc)[
        compileFregeDerivIdx premiseIdx Γ d acc]'h).formula = φ := by
  induction d generalizing acc with
  | hyp hmem =>
    simpa [compileFregeDeriv, compileFregeDerivIdx, fregeNodeIdx] using ⟨hacc, hprem _ hmem⟩
  | ax hax =>
    refine ⟨fun idx hidx ↦ ?_, ⟨by simp [compileFregeDeriv, compileFregeDerivIdx, fregeNodeIdx],
      by simp [compileFregeDeriv, compileFregeDerivIdx, fregeNodeIdx]⟩⟩
    simp only [compileFregeDeriv] at hidx ⊢
    by_cases hlt : idx < acc.length
    · exact EFregeRedProof.lineValid_append_left hlt (hacc idx hlt)
    · have heq : idx = acc.length := by simp at hidx; omega
      subst heq
      simpa [EFregeRedProof.LineValid] using hax
  | @mp ψ χ d₁ d₂ ih1 ih2 =>
    have ⟨hv1, hi1, hf1⟩ := ih1 hacc hprem
    rcases exists_append_compileFregeDeriv premiseIdx Γ d₁ acc with ⟨s₁, hs₁⟩
    have hprem1 : ∀ θ ∈ Γ,
        ∃ h : premiseIdx θ < (compileFregeDeriv premiseIdx Γ d₁ acc).length,
          ((compileFregeDeriv premiseIdx Γ d₁ acc)[premiseIdx θ]'h).formula = θ := by
      intro θ hθ
      rcases hprem θ hθ with ⟨hp, hpf⟩
      refine ⟨by rw [hs₁, List.length_append]; omega, ?_⟩
      simpa [hs₁, List.getElem_append_left hp] using hpf
    have ⟨hv2, hi2, hf2⟩ := ih2 hv1 hprem1
    rcases exists_append_compileFregeDeriv premiseIdx Γ d₂
        (compileFregeDeriv premiseIdx Γ d₁ acc) with ⟨s₂, hs₂⟩
    let acc1 := compileFregeDeriv premiseIdx Γ d₁ acc
    let i1 := compileFregeDerivIdx premiseIdx Γ d₁ acc
    let acc2 := compileFregeDeriv premiseIdx Γ d₂ acc1
    let i2 := compileFregeDerivIdx premiseIdx Γ d₂ acc1
    have hmp_eq : compileFregeDeriv premiseIdx Γ (.mp d₁ d₂) acc = acc2 ++ [⟨χ, .mp i1 i2⟩] :=
      rfl
    have hidx_eq : compileFregeDerivIdx premiseIdx Γ (.mp d₁ d₂) acc = acc2.length := by
      simp only [compileFregeDerivIdx, fregeNodeIdx, hmp_eq, List.length_append,
        List.length_singleton, Nat.add_sub_cancel]
    rw [hmp_eq, hidx_eq]
    have hlen2_eq : acc2.length = acc1.length + s₂.length := by
      rw [show acc2 = acc1 ++ s₂ from hs₂, List.length_append]
    have hi1_lt2 : i1 < acc2.length := by
      have : i1 < acc1.length := hi1
      omega
    refine ⟨fun idx hidx ↦ ?_, ⟨by simp, ?_⟩⟩
    · by_cases hlt : idx < acc2.length
      · exact EFregeRedProof.lineValid_append_left hlt (hv2 idx hlt)
      · have heq : idx = acc2.length := by simp at hidx; omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
          EFregeRedProof.LineValid]
        have hi2' : i2 < acc2.length := hi2
        refine ⟨hi1_lt2, hi2', by simp; omega, by simp; omega, ?_⟩
        rw [List.getElem_append_left hi1_lt2, List.getElem_append_left hi2, hf2]
        have hg1 : acc2[i1]'hi1_lt2 = acc1[i1]'hi1 := by
          have hsub : (acc1 ++ s₂)[i1]'(by rw [List.length_append]; omega) = acc1[i1]'hi1 :=
            List.getElem_append_left hi1
          calc acc2[i1]'hi1_lt2
              = (acc1 ++ s₂)[i1]'(by rw [List.length_append]; omega) := by congr 1
            _ = acc1[i1]'hi1 := hsub
        rw [hg1, hf1]
    · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]

/-! ### Universal-Reduction Elimination of Negated Winning Strategies -/

/-- Schema formula `(D ∨ (⊥ ⊕ s)) → ((D ∨ (⊤ ⊕ s)) → D)`. -/
@[expose] def xorResolveSchema : Proposition ℕ :=
  Proposition.imp (Proposition.or (.atom 0) (propXor ⊥ (.atom 1)))
    (Proposition.imp (Proposition.or (.atom 0) (propXor ⊤ (.atom 1))) (.atom 0))

private theorem xorResolveSchema_taut (σ : ℕ → Bool) : xorResolveSchema.eval σ = true := by
  simp only [xorResolveSchema, Proposition.eval_imp_bool, Proposition.eval_or_bool,
    eval_propXor_bool, Proposition.eval_bot_bool, eval_top_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

/-- Computable closed Frege template derivation for `xorResolveSchema`. -/
def xorResolveTemplate : FregeDeriv [] xorResolveSchema :=
  FregeDeriv.kalmar xorResolveSchema xorResolveSchema_taut

/-- Constant size factor of `xorResolveTemplate`. -/
@[expose] def xorResolveConst : ℕ :=
  fregeEmitSize xorResolveTemplate + 100

/-- Instantiated Frege derivation of `(D ∨ (⊥ ⊕ s)) → ((D ∨ (⊤ ⊕ s)) → D)`. -/
def xorResolveInst (D s : Proposition ℕ) :
    FregeDeriv []
      (Proposition.imp (Proposition.or D (propXor ⊥ s))
        (Proposition.imp (Proposition.or D (propXor ⊤ s)) D)) :=
  xorResolveTemplate.subst (fun k ↦ if k = 0 then D else s)

/-- Eliminate a single step of `snocOr ((atom u ⊕ s) :: rest)` into `snocOr rest` using two
applications of `∀red` on `u` (`false` and `true`) followed by `xorResolveInst`. -/
def reduceOneUnivStep (u : ℕ) (s : Proposition ℕ) (rest : List (Proposition ℕ))
    (acc : List EFregeLine) (prevIdx : ℕ) : List EFregeLine :=
  let D := snocOr rest
  let i0 := acc.length
  let line0 : EFregeLine := ⟨Proposition.or D (propXor ⊥ s), .forallRed prevIdx u false⟩
  let i1 := acc.length + 1
  let line1 : EFregeLine := ⟨Proposition.or D (propXor ⊤ s), .forallRed prevIdx u true⟩
  let acc' := acc ++ [line0, line1]
  let dRes := xorResolveInst D s
  let acc'' := compileFregeDeriv (fun _ ↦ 0) [] dRes acc'
  let iRes := compileFregeDerivIdx (fun _ ↦ 0) [] dRes acc'
  let iStep1 := acc''.length
  let lineStep1 : EFregeLine :=
    ⟨Proposition.imp (Proposition.or D (propXor ⊤ s)) D, .mp iRes i0⟩
  let lineStep2 : EFregeLine := ⟨D, .mp iStep1 i1⟩
  acc'' ++ [lineStep1, lineStep2]

/-- Correctness and linear size bound of `reduceOneUnivStep`. -/
theorem exists_reduceOneUnivStep_valid {Φ : PCNF} {ext : ExtCtx} {u : ℕ} {s : Proposition ℕ}
    {rest : List (Proposition ℕ)} {acc : List EFregeLine} {prevIdx : ℕ}
    (hu : Prefix.isUniv Φ.prefix_ u = true)
    (hacc : ∀ idx (hidx : idx < acc.length),
      EFregeRedProof.LineValid Φ ext acc idx (acc[idx]'hidx))
    (hprev : prevIdx < acc.length)
    (hprev_form : (acc[prevIdx]'hprev).formula =
      Proposition.or (snocOr rest) (propXor (.atom u) s))
    (hs_before : ExtCtx.FormulaVarsBefore ext u s)
    (hrest_before : ∀ φ ∈ rest, ExtCtx.FormulaVarsBefore ext u φ)
    (hvalid_ext : ExtCtx.WellFormed Φ.prefix_ ext) :
    ∃ out : List EFregeLine,
      out = reduceOneUnivStep u s rest acc prevIdx ∧
      (∀ idx (hidx : idx < out.length), EFregeRedProof.LineValid Φ ext out idx (out[idx]'hidx)) ∧
      (∃ hne : out ≠ [], (out.getLast hne).formula = snocOr rest) ∧
      (out.map (fun l ↦ propSize l.formula)).sum ≤
        (acc.map (fun l ↦ propSize l.formula)).sum +
          xorResolveConst * (propSize (snocOr rest) + propSize s + 1) := by
  have hu_lt : u < Φ.prefix_.length := Prefix.lt_length_of_isUniv hu
  have hnot_u : ∀ v, ExtCtx.VarBefore ext u v → v ≠ u := by
    intro v hv
    rcases hv with hlt | ⟨d, hd, rfl, _⟩
    · omega
    · have := ExtCtx.length_le_var_of_mem hvalid_ext hd; omega
  have hs_not_u : u ∉ propVars s := fun hmem ↦ hnot_u u (hs_before u hmem) rfl
  have hD_not_u : u ∉ propVars (snocOr rest) := by
    intro hmem
    rcases mem_propVars_snocOr_iff.mp hmem with ⟨φ, hφ_mem, hu_φ⟩
    exact hnot_u u (hrest_before φ hφ_mem u hu_φ) rfl
  have hvars_le :
      ExtCtx.FormulaVarsLe ext u (Proposition.or (snocOr rest) (propXor (.atom u) s)) := by
    intro v hv
    simp only [propVars_or, List.mem_append, mem_propVars_propXor_iff, propVars_atom,
      List.mem_singleton] at hv
    rcases hv with hD | rfl | hs
    · rcases mem_propVars_snocOr_iff.mp hD with ⟨φ, hφ_mem, hv_φ⟩
      exact Or.inr (hrest_before φ hφ_mem v hv_φ)
    · exact Or.inl rfl
    · exact Or.inr (hs_before v hs)
  have hsubst0 : substVar (Proposition.or (snocOr rest) (propXor (.atom u) s)) u ⊥ =
      Proposition.or (snocOr rest) (propXor ⊥ s) := by
    simp only [substVar_or, substVar_propXor, substVar_atom, ↓reduceIte,
      substVar_eq_self_of_not_mem hD_not_u, substVar_eq_self_of_not_mem hs_not_u]
  have hsubst1 : substVar (Proposition.or (snocOr rest) (propXor (.atom u) s)) u ⊤ =
      Proposition.or (snocOr rest) (propXor ⊤ s) := by
    simp only [substVar_or, substVar_propXor, substVar_atom, ↓reduceIte,
      substVar_eq_self_of_not_mem hD_not_u, substVar_eq_self_of_not_mem hs_not_u]
  let D := snocOr rest
  let line0 : EFregeLine := ⟨Proposition.or D (propXor ⊥ s), .forallRed prevIdx u false⟩
  let line1 : EFregeLine := ⟨Proposition.or D (propXor ⊤ s), .forallRed prevIdx u true⟩
  let acc' := acc ++ [line0, line1]
  have hlen' : acc'.length = acc.length + 2 := by
    simp only [acc', List.length_append, List.length_cons, List.length_nil]
  have hacc' : ∀ idx (hidx : idx < acc'.length),
      EFregeRedProof.LineValid Φ ext acc' idx (acc'[idx]'hidx) := by
    intro idx hidx
    by_cases hlt : idx < acc.length
    · exact EFregeRedProof.lineValid_append_left hlt (hacc idx hlt)
    · by_cases h0 : idx = acc.length
      · subst h0
        have hg : acc'[acc.length]'hidx = line0 := by
          simp only [acc', List.getElem_append_right (le_refl acc.length), Nat.sub_self,
            List.getElem_cons_zero]
        rw [hg]
        refine ⟨hprev, by omega, hu, ?_, ?_⟩
        · rw [List.getElem_append_left hprev, hprev_form]; exact hvars_le
        · rw [List.getElem_append_left hprev, hprev_form]; exact hsubst0.symm
      · have h1 : idx = acc.length + 1 := by omega
        subst h1
        have hg : acc'[acc.length + 1]'hidx = line1 := by
          simp only [acc', List.getElem_append_right (by omega : acc.length ≤ acc.length + 1),
            show acc.length + 1 - acc.length = 1 by omega, List.getElem_cons_succ,
            List.getElem_cons_zero]
        rw [hg]
        refine ⟨by omega, by omega, hu, ?_, ?_⟩
        · rw [List.getElem_append_left hprev, hprev_form]; exact hvars_le
        · rw [List.getElem_append_left hprev, hprev_form]; exact hsubst1.symm
  let dRes := xorResolveInst D s
  let acc'' := compileFregeDeriv (fun _ ↦ 0) [] dRes acc'
  have ⟨hacc'', hiRes, hfRes⟩ := compileFregeDeriv_valid (premiseIdx := fun _ ↦ 0) hacc'
    (fun _ h ↦ by cases h) dRes
  rcases exists_append_compileFregeDeriv (fun _ ↦ 0) [] dRes acc' with ⟨suf, hsuf⟩
  let iRes := compileFregeDerivIdx (fun _ ↦ 0) [] dRes acc'
  let lineStep1 : EFregeLine :=
    ⟨Proposition.imp (Proposition.or D (propXor ⊤ s)) D, .mp iRes acc.length⟩
  let lineStep2 : EFregeLine := ⟨D, .mp acc''.length (acc.length + 1)⟩
  let out := acc'' ++ [lineStep1, lineStep2]
  have hout_len : out.length = acc''.length + 2 := by
    simp only [out, List.length_append, List.length_cons, List.length_nil]
  have hne_out : out ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast_out : (out.getLast hne_out).formula = D := by
    rw [List.getLast_eq_getElem]
    have hg : out[out.length - 1]'(by omega) = lineStep2 := by
      have heq_idx : out.length - 1 = acc''.length + 1 := by omega
      simp only [heq_idx, out,
        List.getElem_append_right (by omega : acc''.length ≤ acc''.length + 1),
        show acc''.length + 1 - acc''.length = 1 by omega, List.getElem_cons_succ,
        List.getElem_cons_zero]
    rw [hg]
  refine ⟨out, rfl, fun idx hidx ↦ ?_, ⟨hne_out, hlast_out⟩, ?_⟩
  · by_cases hlt : idx < acc''.length
    · exact EFregeRedProof.lineValid_append_left hlt (hacc'' idx hlt)
    · by_cases hs1 : idx = acc''.length
      · subst hs1
        have hi0_lt : acc.length < acc''.length := by
          have : acc''.length = acc'.length + suf.length := by
            rw [show acc'' = acc' ++ suf from hsuf, List.length_append]
          omega
        have hg_s1 : out[acc''.length]'hidx = lineStep1 := by
          simp only [out, List.getElem_append_right (le_refl acc''.length), Nat.sub_self,
            List.getElem_cons_zero]
        rw [hg_s1]
        have hiRes' : iRes < acc''.length := hiRes
        refine ⟨hiRes', hi0_lt, by omega, by omega, ?_⟩
        rw [List.getElem_append_left hiRes, List.getElem_append_left hi0_lt, hfRes]
        have hg0 : acc''[acc.length]'hi0_lt = line0 := by
          have hlt' : acc.length < acc'.length := by omega
          have h0 : acc'[acc.length]'hlt' = line0 := by
            simp only [acc', List.getElem_append_right (le_refl acc.length), Nat.sub_self,
              List.getElem_cons_zero]
          have hsub : (acc' ++ suf)[acc.length]'(by rw [List.length_append]; omega) =
              acc'[acc.length]'hlt' := List.getElem_append_left hlt'
          calc acc''[acc.length]'hi0_lt
              = (acc' ++ suf)[acc.length]'(by rw [List.length_append]; omega) := by congr 1
            _ = line0 := hsub.trans h0
        rw [hg0]
      · have hs2 : idx = acc''.length + 1 := by omega
        subst hs2
        have hi1_lt : acc.length + 1 < acc''.length := by
          have : acc''.length = acc'.length + suf.length := by
            rw [show acc'' = acc' ++ suf from hsuf, List.length_append]
          omega
        have hg_s2 : out[acc''.length + 1]'hidx = lineStep2 := by
          simp only [out, List.getElem_append_right (by omega : acc''.length ≤ acc''.length + 1),
            show acc''.length + 1 - acc''.length = 1 by omega, List.getElem_cons_succ,
            List.getElem_cons_zero]
        rw [hg_s2]
        have hl_prev : acc''.length < out.length := by omega
        have hl_1 : acc.length + 1 < out.length := by omega
        refine ⟨by omega, by omega, hl_prev, hl_1, ?_⟩
        have hg_prev : out[acc''.length]'hl_prev = lineStep1 := by
          simp only [out, List.getElem_append_right (le_refl acc''.length), Nat.sub_self,
            List.getElem_cons_zero]
        rw [hg_prev, List.getElem_append_left hi1_lt]
        have hg1 : acc''[acc.length + 1]'hi1_lt = line1 := by
          have hlt' : acc.length + 1 < acc'.length := by omega
          have h1 : acc'[acc.length + 1]'hlt' = line1 := by
            simp only [acc', List.getElem_append_right (by omega : acc.length ≤ acc.length + 1),
              show acc.length + 1 - acc.length = 1 by omega, List.getElem_cons_succ,
              List.getElem_cons_zero]
          have hsub : (acc' ++ suf)[acc.length + 1]'(by rw [List.length_append]; omega) =
              acc'[acc.length + 1]'hlt' := List.getElem_append_left hlt'
          calc acc''[acc.length + 1]'hi1_lt
              = (acc' ++ suf)[acc.length + 1]'(by rw [List.length_append]; omega) := by congr 1
            _ = line1 := hsub.trans h1
        rw [hg1]
  · have hout_sum : (out.map (fun l ↦ propSize l.formula)).sum =
        (acc''.map (fun l ↦ propSize l.formula)).sum + propSize lineStep1.formula +
          propSize lineStep2.formula := by
      simp only [out, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]; omega
    have hacc''_sum : (acc''.map (fun l ↦ propSize l.formula)).sum =
        (acc'.map (fun l ↦ propSize l.formula)).sum + fregeEmitSize dRes :=
      sum_size_compileFregeDeriv (fun _ ↦ 0) [] dRes acc'
    have hacc'_sum : (acc'.map (fun l ↦ propSize l.formula)).sum =
        (acc.map (fun l ↦ propSize l.formula)).sum + propSize line0.formula +
          propSize line1.formula := by
      simp only [acc', List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]; omega
    have hbound : fregeEmitSize dRes ≤
        fregeEmitSize xorResolveTemplate * (propSize D + propSize s + 1) := by
      let σ : ℕ → Proposition ℕ := fun k ↦ if k = 0 then D else s
      have hσ : ∀ k, propSize (σ k) ≤ propSize D + propSize s + 1 := fun k ↦ by
        dsimp only [σ]; split_ifs <;> omega
      exact fregeEmitSize_subst_le (M := propSize D + propSize s + 1) (by omega) hσ
        xorResolveTemplate
    have hl0 : propSize line0.formula = propSize D + 2 * propSize s + 8 := by
      simp only [line0, propSize_or, propSize_propXor, propSize_bot]; omega
    have hl1 : propSize line1.formula = propSize D + 2 * propSize s + 12 := by
      simp only [line1, propSize_or, propSize_propXor, propSize_top]; omega
    have hls1 : propSize lineStep1.formula = 2 * propSize D + 2 * propSize s + 13 := by
      simp only [lineStep1, propSize_imp, propSize_or, propSize_propXor, propSize_top]; omega
    have hls2 : propSize lineStep2.formula = propSize D := rfl
    have h100 : 100 * (propSize D + propSize s + 1) =
        100 * propSize D + 100 * propSize s + 100 := by ring
    have hexp : xorResolveConst * (propSize D + propSize s + 1) =
        fregeEmitSize xorResolveTemplate * (propSize D + propSize s + 1) +
          (100 * propSize D + 100 * propSize s + 100) := by
      rw [xorResolveConst, Nat.add_mul, h100]
    change (out.map (fun l ↦ propSize l.formula)).sum ≤
      (acc.map (fun l ↦ propSize l.formula)).sum +
        xorResolveConst * (propSize D + propSize s + 1)
    rw [hexp]
    omega

/-- Copy `⊥` from `prevIdx` to the final line of `acc` using `⊥ → ⊥`. -/
def finishWithBot (acc : List EFregeLine) (prevIdx : ℕ) : List EFregeLine :=
  let dId := FregeDeriv.id [] (⊥ : Proposition ℕ)
  let acc' := compileFregeDeriv (fun _ ↦ 0) [] dId acc
  let iId := compileFregeDerivIdx (fun _ ↦ 0) [] dId acc
  acc' ++ [⟨⊥, .mp iId prevIdx⟩]

/-- Iterated right-to-left universal-reduction elimination of a list of `(u, s)` pairs (ordered
rightmost-first, i.e., strictly decreasing in universal variable index `u`) from
`snocOr (pairs.map (fun p ↦ propXor (.atom p.1) p.2))` down to `⊥`. -/
def reduceUnivList (acc : List EFregeLine) (prevIdx : ℕ) :
    List (ℕ × Proposition ℕ) → List EFregeLine
  | [] => finishWithBot acc prevIdx
  | (u, s) :: rest =>
    let acc' := reduceOneUnivStep u s (rest.map (fun p ↦ propXor (.atom p.1) p.2)) acc prevIdx
    reduceUnivList acc' (acc'.length - 1) rest

/-- Full universal-reduction strategy elimination theorem: given a valid partial derivation
containing `snocOr (pairs.map (fun p ↦ propXor (.atom p.1) p.2))` at `prevIdx`, where `pairs`
lists universal variables in strictly decreasing prefix order and each `s` uses only variables
strictly before its `u`, `reduceUnivList` extends the derivation to a valid
$\mathrm{eFrege}{+}\forall\mathrm{red}$ refutation of `Φ` with linearly bounded size overhead. -/
theorem efrege_reduce_negated_strategy {Φ : PCNF} {ext : ExtCtx}
    (hvalid_ext : ExtCtx.WellFormed Φ.prefix_ ext)
    (pairs : List (ℕ × Proposition ℕ))
    (huniv : ∀ p ∈ pairs, Prefix.isUniv Φ.prefix_ p.1 = true)
    (hsorted : pairs.Pairwise (fun p q ↦ q.1 < p.1))
    (hbefore : ∀ p ∈ pairs, ExtCtx.FormulaVarsBefore ext p.1 p.2)
    {acc : List EFregeLine} {prevIdx : ℕ}
    (hacc : ∀ idx (hidx : idx < acc.length),
      EFregeRedProof.LineValid Φ ext acc idx (acc[idx]'hidx))
    (hprev : prevIdx < acc.length)
    (hprev_form : (acc[prevIdx]'hprev).formula =
      snocOr (pairs.map (fun p ↦ propXor (.atom p.1) p.2))) :
    let out := reduceUnivList acc prevIdx pairs
    (∀ idx (hidx : idx < out.length), EFregeRedProof.LineValid Φ ext out idx (out[idx]'hidx)) ∧
    (∃ hne : out ≠ [], (out.getLast hne).formula = ⊥) ∧
    (out.map (fun l ↦ propSize l.formula)).sum ≤
      (acc.map (fun l ↦ propSize l.formula)).sum +
        xorResolveConst * (pairs.length + 1) *
          (propSize (snocOr (pairs.map (fun p ↦ propXor (.atom p.1) p.2))) + 1) := by
  induction pairs generalizing acc prevIdx with
  | nil =>
    dsimp only [reduceUnivList, finishWithBot]
    set dId := FregeDeriv.id [] (⊥ : Proposition ℕ)
    set acc' := compileFregeDeriv (fun _ ↦ 0) [] dId acc
    set iId := compileFregeDerivIdx (fun _ ↦ 0) [] dId acc
    have ⟨hacc', hiId, hfId⟩ := compileFregeDeriv_valid (premiseIdx := fun _ ↦ 0) hacc
      (fun _ h ↦ by cases h) dId
    rcases exists_append_compileFregeDeriv (fun _ ↦ 0) [] dId acc with ⟨suf, hsuf⟩
    have hprev' : prevIdx < acc'.length := by
      have : acc'.length = acc.length + suf.length := by
        rw [show acc' = acc ++ suf from hsuf, List.length_append]
      omega
    have hne : acc' ++ [(⟨⊥, .mp iId prevIdx⟩ : EFregeLine)] ≠ [] := by simp
    refine ⟨fun idx hidx ↦ ?_, ⟨hne, by simp⟩, ?_⟩
    · by_cases hlt : idx < acc'.length
      · exact EFregeRedProof.lineValid_append_left hlt (hacc' idx hlt)
      · have heq : idx = acc'.length := by simp at hidx; omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
          EFregeRedProof.LineValid]
        have hiId' : iId < acc'.length := hiId
        refine ⟨hiId', hprev', by simp; omega, by simp; omega, ?_⟩
        rw [List.getElem_append_left hiId, List.getElem_append_left hprev', hfId]
        have hg : acc'[prevIdx]'hprev' = acc[prevIdx]'hprev := by
          have hsub : (acc ++ suf)[prevIdx]'(by rw [List.length_append]; omega) =
              acc[prevIdx]'hprev := List.getElem_append_left hprev
          calc acc'[prevIdx]'hprev'
              = (acc ++ suf)[prevIdx]'(by rw [List.length_append]; omega) := by congr 1
            _ = acc[prevIdx]'hprev := hsub
        rw [hg, hprev_form]; rfl
    · have hsum1 :
          ((acc' ++ [(⟨⊥, .mp iId prevIdx⟩ : EFregeLine)]).map (fun l ↦ propSize l.formula)).sum =
            (acc.map (fun l ↦ propSize l.formula)).sum + fregeEmitSize dId + 1 := by
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          propSize_bot]
        rw [sum_size_compileFregeDeriv (fun _ ↦ 0) [] dId acc]
      have hId_sz : fregeEmitSize dId ≤ 60 := by
        exact (by decide : fregeEmitSize (FregeDeriv.id [] ⊥) ≤ 60)
      have hconst : 61 ≤ xorResolveConst := by simp only [xorResolveConst]; omega
      simp only [List.length_nil, Nat.zero_add, Nat.mul_one, List.map_nil, snocOr_nil,
        propSize_bot]
      omega
  | cons p rest ih =>
    rcases p with ⟨u, s⟩
    rw [List.pairwise_cons] at hsorted
    rcases hsorted with ⟨hgt, hrest_pw⟩
    have hu : Prefix.isUniv Φ.prefix_ u = true := huniv (u, s) List.mem_cons_self
    have hs_bef : ExtCtx.FormulaVarsBefore ext u s := hbefore (u, s) List.mem_cons_self
    have hrest_bef : ∀ φ ∈ rest.map (fun q ↦ propXor (.atom q.1) q.2),
        ExtCtx.FormulaVarsBefore ext u φ := by
      intro φ hφ
      rcases List.mem_map.mp hφ with ⟨⟨u', s'⟩, hmem, rfl⟩
      intro v hv
      have hu'_lt : u' < u := hgt (u', s') hmem
      rcases (mem_propVars_propXor_iff _ _ v).mp hv with hv1 | hv2
      · simp only [propVars_atom, List.mem_singleton] at hv1
        subst hv1; exact Or.inl hu'_lt
      · exact ExtCtx.varBefore_mono (Nat.le_of_lt hu'_lt)
          (hbefore (u', s') (List.mem_cons_of_mem _ hmem) v hv2)
    have hstep := exists_reduceOneUnivStep_valid (Φ := Φ) (ext := ext) hu hacc hprev
      (by simpa only [List.map_cons, snocOr_cons] using hprev_form) hs_bef hrest_bef hvalid_ext
    rcases hstep with ⟨acc', hacc'_eq, hacc'_val, ⟨hne', hlast'⟩, hacc'_sz⟩
    have hlen_pos : 0 < acc'.length := List.length_pos_of_ne_nil hne'
    have hprev' : acc'.length - 1 < acc'.length := by omega
    have hprev'_form : (acc'[acc'.length - 1]'hprev').formula =
        snocOr (rest.map (fun q ↦ propXor (.atom q.1) q.2)) := by
      rw [← List.getLast_eq_getElem hne']; exact hlast'
    have hih := ih (fun q hq ↦ huniv q (List.mem_cons_of_mem _ hq)) hrest_pw
      (fun q hq ↦ hbefore q (List.mem_cons_of_mem _ hq)) hacc'_val hprev' hprev'_form
    dsimp only [reduceUnivList]
    rw [← hacc'_eq]
    refine ⟨hih.1, hih.2.1, ?_⟩
    set D := snocOr (rest.map (fun q ↦ propXor (.atom q.1) q.2))
    set F := snocOr (((u, s) :: rest).map (fun q ↦ propXor (.atom q.1) q.2))
    have hDF : propSize D + propSize s + 1 ≤ propSize F + 1 := by
      have hF : propSize F = propSize D + (2 * 1 + 2 * propSize s + 5) + 1 := by
        simp [F, D, snocOr_cons, propSize_or, propSize_propXor, propSize_atom]
      omega
    have hD_le_F : propSize D + 1 ≤ propSize F + 1 := by omega
    have hmul1 : xorResolveConst * (rest.length + 1) * (propSize D + 1) ≤
        xorResolveConst * (rest.length + 1) * (propSize F + 1) :=
      Nat.mul_le_mul_left _ hD_le_F
    have hmul2 : xorResolveConst * (propSize D + propSize s + 1) ≤
        xorResolveConst * (propSize F + 1) :=
      Nat.mul_le_mul_left _ hDF
    have hexp : xorResolveConst * (((u, s) :: rest).length + 1) * (propSize F + 1) =
        xorResolveConst * (rest.length + 1) * (propSize F + 1) +
          xorResolveConst * (propSize F + 1) := by
      simp only [List.length_cons]; ring
    have hih_sz := hih.2.2
    omega

end PaperLib.ProofComplexity.QBF
