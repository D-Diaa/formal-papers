module

public import PaperLib.Computability.TermRewriting.AbstractModulo
public import PaperLib.Computability.TermRewriting.Positions
public import PaperLib.Computability.TermRewriting.HornTheory

/-!
# Equational Generalized Term Rewriting Systems and First-Order Semantics

Formalizes Equational Generalized Term Rewriting Systems (EGTRSs), conditional rewrite rules,
`μ`-homogeneity, `μ`-compatibility, `μ`-left-linearity, extended first-order relational signatures,
parametric Horn theories (`𝒯_Eq`, `𝒯_R`, `𝒯_{R,M}`, `𝒯_{R/M}`, `𝒯^{CR}_ℛ`), and the bridge to
abstract rewriting modulo an equivalence relation in `namespace FirstOrder.Language`.

All results are proved under standard Lean axioms.

## Main declarations

* `FirstOrder.Language.RewriteRule`, `RewriteRule.IsLeftNonVar`, `RewriteRule.IsTwoRule`,
  `RewriteRule.IsCollapsing`, `RewriteRule.IsLeftMuHomogeneous`, `RewriteRule.IsMuCompatible`,
  `RewriteRule.IsMuLeftLinear`, `RewriteRule.orient`, `RewriteRule.definedSymbols`:
  conditional rewrite rules and their syntactic classifications.
* `FirstOrder.Language.EGTRS`, `EGTRS.orientEquations`, `EGTRS.DependsOnRules`,
  `EGTRS.IsMuLeftLinear`: Equational Generalized Term Rewriting Systems.
* `FirstOrder.Language.EGTRSRel`, `EGTRSLanguage`, `EGTRS.relToPS`, `EGTRS.relToRM`,
  `RelAtom.toEGTRS`, `RelAtom.toPS`, `RelAtom.toRM`, `HornClause.toEGTRS`, `HornClause.toPS`,
  `HornClause.toRM`, `RewriteRule.toEGTRS`, `RewriteRule.toPS`, `RewriteRule.toRM`:
  extended relational signature and predicate translations.
* `FirstOrder.Language.EGTRS.theoryEqClauses`, `EGTRS.theoryRClauses`, `EGTRS.theoryPSClauses`,
  `EGTRS.theoryModClauses`, `EGTRS.crTheoryClauses`, `EGTRS.innerRewClauses`:
  parametric Horn theories of an EGTRS.
* `FirstOrder.Language.EGTRS.EqMod`, `EGTRS.RewOrientedEq`, `EGTRS.Rew`, `EGTRS.RewPS`,
  `EGTRS.RewMod`, `EGTRS.RewRM`, `EGTRS.RewRMPS`, `EGTRS.InnerRewRM`, `EGTRS.IsEConfluent`,
  `EGTRS.IsETerminating`: induced rewriting relations and modulo confluence/termination.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

/-! ### Conditional rewrite rules and syntactic properties -/

section RewriteRule

/-- A conditional rewrite rule `lhs → rhs ⇐ cond` over `L` and variable type `α`. -/
@[ext]
structure RewriteRule (L : Language.{u, v}) (α : Type w) : Type max u v w where
  /-- Left-hand side term. -/
  lhs : L.Term α
  /-- Right-hand side term. -/
  rhs : L.Term α
  /-- Finite list of atomic conditions. -/
  cond : List (RelAtom L α)

namespace RewriteRule

variable {L : Language.{u, v}} {α : Type w}

/-- Converts a conditional rewrite rule into a definite Horn clause with head predicate `rel`. -/
def toHornClause (r : RewriteRule L α) (rel : L.Relations 2) : HornClause L α :=
  ⟨⟨2, rel, ![r.lhs, r.rhs]⟩, r.cond⟩

/-- Definitional expansion of `RewriteRule.toHornClause`. -/
@[simp]
theorem toHornClause_def (r : RewriteRule L α) (rel : L.Relations 2) :
    r.toHornClause rel = ⟨⟨2, rel, ![r.lhs, r.rhs]⟩, r.cond⟩ := rfl

/-- The finite set of variables occurring in `r`. -/
def varFinset [DecidableEq α] (r : RewriteRule L α) : Finset α :=
  r.lhs.varFinset ∪ r.rhs.varFinset ∪ r.cond.foldr (fun a s ↦ a.varFinset ∪ s) ∅

/-- Definitional expansion of `RewriteRule.varFinset`. -/
@[simp]
theorem varFinset_def [DecidableEq α] (r : RewriteRule L α) :
    r.varFinset =
      r.lhs.varFinset ∪ r.rhs.varFinset ∪ r.cond.foldr (fun a s ↦ a.varFinset ∪ s) ∅ := rfl

/-- A rewrite rule is left-non-variable if its left-hand side is not a variable. -/
def IsLeftNonVar (r : RewriteRule L α) : Prop := ¬ r.lhs.IsVar

/-- Characterization of `RewriteRule.IsLeftNonVar`. -/
@[simp]
theorem isLeftNonVar_iff (r : RewriteRule L α) : r.IsLeftNonVar ↔ ¬ r.lhs.IsVar := Iff.rfl

/-- A rewrite rule is a 2-rule if every variable in `r.rhs` occurs in `r.lhs`. -/
def IsTwoRule (r : RewriteRule L α) : Prop :=
  ∀ x, (r.rhs.varPositions x).Nonempty → (r.lhs.varPositions x).Nonempty

/-- Characterization of `RewriteRule.IsTwoRule`. -/
@[simp]
theorem isTwoRule_iff (r : RewriteRule L α) :
    r.IsTwoRule ↔ ∀ x, (r.rhs.varPositions x).Nonempty → (r.lhs.varPositions x).Nonempty :=
  Iff.rfl

/-- Decidable-variable characterization of `RewriteRule.IsTwoRule` via `Term.varFinset`. -/
theorem isTwoRule_iff_varFinset_subset [DecidableEq α] (r : RewriteRule L α) :
    r.IsTwoRule ↔ r.rhs.varFinset ⊆ r.lhs.varFinset := by
  simp only [isTwoRule_iff, Finset.subset_iff, Term.mem_varFinset_iff_varPositions_nonempty]

/-- A rewrite rule is collapsing if its right-hand side is a variable. -/
def IsCollapsing (r : RewriteRule L α) : Prop := r.rhs.IsVar

/-- Characterization of `RewriteRule.IsCollapsing`. -/
@[simp]
theorem isCollapsing_iff (r : RewriteRule L α) : r.IsCollapsing ↔ r.rhs.IsVar := Iff.rfl

/-- A rewrite rule is left-`μ`-homogeneous if its left-hand side is `μ`-homogeneous. -/
def IsLeftMuHomogeneous (r : RewriteRule L α) (μ : ReplacementMap L) : Prop :=
  r.lhs.IsMuHomogeneous μ

/-- Characterization of `RewriteRule.IsLeftMuHomogeneous`. -/
@[simp]
theorem isLeftMuHomogeneous_iff (r : RewriteRule L α) (μ : ReplacementMap L) :
    r.IsLeftMuHomogeneous μ ↔ r.lhs.IsMuHomogeneous μ := Iff.rfl

/-- A rewrite rule is `μ`-compatible if no `μ`-active variable of `r.lhs` occurs at a `μ`-frozen
position of `r.rhs` or anywhere in `r.cond`. -/
def IsMuCompatible (r : RewriteRule L α) (μ : ReplacementMap L) : Prop :=
  _root_.Disjoint (r.lhs.activeVars μ) (r.rhs.frozenVars μ) ∧
    ∀ a ∈ r.cond, ∀ (i : Fin a.arity) (p : TermPos) {x : α},
      (a.args i).subtermAt p = some (Term.var x) → x ∉ r.lhs.activeVars μ

/-- Characterization of `RewriteRule.IsMuCompatible`. -/
@[simp]
theorem isMuCompatible_iff (r : RewriteRule L α) (μ : ReplacementMap L) :
    r.IsMuCompatible μ ↔
      _root_.Disjoint (r.lhs.activeVars μ) (r.rhs.frozenVars μ) ∧
        ∀ a ∈ r.cond, ∀ (i : Fin a.arity) (p : TermPos) {x : α},
          (a.args i).subtermAt p = some (Term.var x) → x ∉ r.lhs.activeVars μ := Iff.rfl

/-- Decidable-variable characterization of `RewriteRule.IsMuCompatible` via `RelAtom.varFinset`. -/
theorem isMuCompatible_iff_varFinset [DecidableEq α] (r : RewriteRule L α)
    (μ : ReplacementMap L) :
    r.IsMuCompatible μ ↔
      _root_.Disjoint (r.lhs.activeVars μ) (r.rhs.frozenVars μ) ∧
        ∀ a ∈ r.cond, ∀ x ∈ a.varFinset, x ∉ r.lhs.activeVars μ := by
  simp only [isMuCompatible_iff, RelAtom.varFinset_def, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Term.mem_varFinset_iff_varPositions_nonempty, Term.varPositions_def]
  refine and_congr_right fun _ ↦ ⟨fun h a ha x ⟨i, p, hp⟩ ↦ h a ha i p hp, ?_⟩
  intro h a ha i p x hp; exact h a ha x ⟨i, p, hp⟩

/-- A rewrite rule is `μ`-left-linear if its left-hand side is `μ`-linear. -/
def IsMuLeftLinear (r : RewriteRule L α) (μ : ReplacementMap L) : Prop :=
  r.lhs.IsMuLinear μ

/-- Characterization of `RewriteRule.IsMuLeftLinear`. -/
@[simp]
theorem isMuLeftLinear_iff (r : RewriteRule L α) (μ : ReplacementMap L) :
    r.IsMuLeftLinear μ ↔ r.lhs.IsMuLinear μ := Iff.rfl

/-- The two orientations `{r, ⟨r.rhs, r.lhs, r.cond⟩}` of a conditional equation `r`. -/
def orient (r : RewriteRule L α) : Set (RewriteRule L α) :=
  {r, ⟨r.rhs, r.lhs, r.cond⟩}

/-- Definitional expansion of `RewriteRule.orient`. -/
theorem orient_def (r : RewriteRule L α) : r.orient = {r, ⟨r.rhs, r.lhs, r.cond⟩} := rfl

/-- Membership characterization for `RewriteRule.orient`. -/
@[simp]
theorem mem_orient_iff (r r' : RewriteRule L α) :
    r' ∈ r.orient ↔ r' = r ∨ r' = ⟨r.rhs, r.lhs, r.cond⟩ := Iff.rfl

/-- The set of root function symbols defined by a set `S` of rewrite rules. -/
def definedSymbols (S : Set (RewriteRule L α)) : Set (RootSymbol L) :=
  {f | ∃ r ∈ S, r.lhs.rootSymbol? = some f}

/-- Definitional expansion of `RewriteRule.definedSymbols`. -/
theorem definedSymbols_def (S : Set (RewriteRule L α)) :
    definedSymbols S = {f | ∃ r ∈ S, r.lhs.rootSymbol? = some f} := rfl

/-- Membership characterization for `RewriteRule.definedSymbols`. -/
@[simp]
theorem mem_definedSymbols_iff (S : Set (RewriteRule L α)) (f : RootSymbol L) :
    f ∈ definedSymbols S ↔ ∃ r ∈ S, r.lhs.rootSymbol? = some f := Iff.rfl

end RewriteRule

end RewriteRule

/-! ### Equational Generalized Term Rewriting Systems -/

section EGTRSDefinition

/-- An Equational Generalized Term Rewriting System (EGTRS) over `L` and variable type `α`. -/
@[ext]
structure EGTRS (L : Language.{u, v}) (α : Type w) : Type max u v w where
  /-- Distinguished binary equality predicate symbol (`=`). -/
  eqRel : L.Relations 2
  /-- Distinguished binary one-step rewrite predicate symbol (`→`). -/
  rewRel : L.Relations 2
  /-- Distinguished binary many-step rewrite predicate symbol (`→*`). -/
  rewsRel : L.Relations 2
  /-- Pairwise distinctness of `eqRel`, `rewRel`, and `rewsRel`. -/
  distinguished_ne : eqRel ≠ rewRel ∧ eqRel ≠ rewsRel ∧ rewRel ≠ rewsRel
  /-- Context-sensitive replacement map on function symbols of `L`. -/
  μ : ReplacementMap L
  /-- Conditional equations `E`. -/
  equations : Set (RewriteRule L α)
  /-- Auxiliary definite Horn clauses `H`. -/
  clauses : Set (HornClause L α)
  /-- No auxiliary clause in `H` defines `eqRel`, `rewRel`, or `rewsRel`. -/
  clauses_head_ne : ∀ c ∈ clauses,
    (∀ h : c.head.arity = 2, h ▸ c.head.rel ≠ eqRel) ∧
    (∀ h : c.head.arity = 2, h ▸ c.head.rel ≠ rewRel) ∧
    (∀ h : c.head.arity = 2, h ▸ c.head.rel ≠ rewsRel)
  /-- Conditional rewrite rules `R`. -/
  rules : Set (RewriteRule L α)
  /-- Every rule in `R` has a non-variable left-hand side. -/
  rules_lhs_not_var : ∀ r ∈ rules, r.IsLeftNonVar

namespace EGTRS

variable {L : Language.{u, v}} {α : Type w}

/-- The bidirectional orientation `E↔ = ⋃_{e ∈ E} e.orient` of the equations of an EGTRS. -/
def orientEquations (R : EGTRS L α) : Set (RewriteRule L α) :=
  ⋃ e ∈ R.equations, e.orient

/-- Definitional expansion of `EGTRS.orientEquations`. -/
theorem orientEquations_def (R : EGTRS L α) :
    R.orientEquations = ⋃ e ∈ R.equations, e.orient := rfl

/-- Membership characterization for `EGTRS.orientEquations`. -/
@[simp]
theorem mem_orientEquations_iff (R : EGTRS L α) (r : RewriteRule L α) :
    r ∈ R.orientEquations ↔ r ∈ R.equations ∨ ⟨r.rhs, r.lhs, r.cond⟩ ∈ R.equations := by
  simp only [orientEquations, Set.mem_iUnion, RewriteRule.mem_orient_iff]
  constructor
  · rintro ⟨e, he, rfl | rfl⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (hr | hr)
    · exact ⟨r, hr, Or.inl rfl⟩
    · exact ⟨⟨r.rhs, r.lhs, r.cond⟩, hr, Or.inr rfl⟩

/-- `EGTRS.orientEquations` is closed under swapping left- and right-hand sides. -/
theorem symm_mem_orientEquations {R : EGTRS L α} {r : RewriteRule L α}
    (hr : r ∈ R.orientEquations) : ⟨r.rhs, r.lhs, r.cond⟩ ∈ R.orientEquations := by
  rw [mem_orientEquations_iff] at hr ⊢; exact hr.symm

/-- Inductive predicate characterizing relation symbols of `L` that depend on `R.rules`. -/
inductive DependsOnRules (R : EGTRS L α) : ∀ {k : ℕ}, L.Relations k → Prop
  | rew : DependsOnRules R R.rewRel
  | rews : DependsOnRules R R.rewsRel
  | clause {c : HornClause L α}
      (hc : c ∈ (fun e ↦ e.toHornClause R.eqRel) '' R.equations ∪ R.clauses)
      {b : RelAtom L α} (hb : b ∈ c.body) (hdep : DependsOnRules R b.rel) :
      DependsOnRules R c.head.rel

/-- An EGTRS is `μ`-left-linear if every rule in `R.rules` is `R.μ`-left-linear. -/
def IsMuLeftLinear (R : EGTRS L α) : Prop :=
  ∀ r ∈ R.rules, r.IsMuLeftLinear R.μ

/-- Characterization of `EGTRS.IsMuLeftLinear`. -/
@[simp]
theorem isMuLeftLinear_iff (R : EGTRS L α) :
    R.IsMuLeftLinear ↔ ∀ r ∈ R.rules, r.IsMuLeftLinear R.μ := Iff.rfl

end EGTRS

end EGTRSDefinition

/-! ### Extended language and predicate-lifting maps -/

section ExtendedLanguage

/-- Extended relation symbols for the first-order theories of an EGTRS over `L`. -/
inductive EGTRSRel (L : Language.{u, v}) : ℕ → Type v
  | base {k : ℕ} : L.Relations k → EGTRSRel L k
  | psCopy {k : ℕ} : L.Relations k → EGTRSRel L k
  | rmCopy {k : ℕ} : L.Relations k → EGTRSRel L k
  | rewPS : EGTRSRel L 2
  | rewsPS : EGTRSRel L 2
  | rewMod : EGTRSRel L 2
  | rewsMod : EGTRSRel L 2
  | innerRew : EGTRSRel L 2

/-- The extended first-order language associated with `L`. -/
@[reducible]
def EGTRSLanguage (L : Language.{u, v}) : Language.{u, v} where
  Functions := L.Functions
  Relations := EGTRSRel L

/-- Definitional expansion of `EGTRSLanguage`. -/
theorem egtrsLanguage_def (L : Language.{u, v}) :
    EGTRSLanguage L = { Functions := L.Functions, Relations := EGTRSRel L } := rfl

namespace Term

variable {L : Language.{u, v}} {α β : Type w}

/-- Embeds an `L`-term into `(EGTRSLanguage L).Term α`. -/
def toEGTRS : L.Term α → (EGTRSLanguage L).Term α
  | var x => var x
  | func f ts => func f (fun i ↦ (ts i).toEGTRS)

/-- Embedding of variables under `Term.toEGTRS`. -/
@[simp]
theorem toEGTRS_var (x : α) : (var x : L.Term α).toEGTRS = var x := rfl

/-- Embedding of function applications under `Term.toEGTRS`. -/
@[simp]
theorem toEGTRS_func {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α) :
    (func f ts).toEGTRS = Term.func (L := EGTRSLanguage L) f (fun i ↦ (ts i).toEGTRS) := rfl

/-- Left inverse to `Term.toEGTRS` forgetting extended relation symbols. -/
def ofEGTRS : (EGTRSLanguage L).Term α → L.Term α
  | var x => var x
  | func f ts => func f (fun i ↦ (ts i).ofEGTRS)

/-- `Term.ofEGTRS` on variables. -/
@[simp]
theorem ofEGTRS_var (x : α) : (var x : (EGTRSLanguage L).Term α).ofEGTRS = var x := rfl

/-- `Term.ofEGTRS` on function applications. -/
@[simp]
theorem ofEGTRS_func {k : ℕ} (f : L.Functions k) (ts : Fin k → (EGTRSLanguage L).Term α) :
    (Term.func (L := EGTRSLanguage L) f ts).ofEGTRS = func f (fun i ↦ (ts i).ofEGTRS) := rfl

/-- `Term.ofEGTRS` is a left inverse to `Term.toEGTRS`. -/
@[simp]
theorem ofEGTRS_toEGTRS (t : L.Term α) : t.toEGTRS.ofEGTRS = t := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [toEGTRS, ih]

/-- `Term.toEGTRS` commutes with variable relabeling. -/
@[simp]
theorem toEGTRS_relabel (t : L.Term α) (g : α → β) :
    (t.relabel g).toEGTRS = t.toEGTRS.relabel g := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [Term.relabel, toEGTRS, ih]

/-- `Term.toEGTRS` commutes with substitution. -/
@[simp]
theorem toEGTRS_subst (t : L.Term α) (σ : α → L.Term β) :
    (t.subst σ).toEGTRS = t.toEGTRS.subst (fun x ↦ (σ x).toEGTRS) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [Term.subst, toEGTRS, ih]

end Term

namespace EGTRS

variable {L : Language.{u, v}} {β : Type w}

/-- Maps an `L`-relation symbol into `EGTRSRel L` for the Peterson--Stickel theory `𝒯_{ℛ,E}`. -/
noncomputable def relToPS (R : EGTRS L β) {k : ℕ} (r : L.Relations k) : EGTRSRel L k := by
  classical
  exact match k, r with
    | 2, r =>
      if r = R.eqRel then EGTRSRel.base r
      else if r = R.rewRel then EGTRSRel.rewPS
      else if r = R.rewsRel then EGTRSRel.rewsPS
      else EGTRSRel.psCopy r
    | _, r => EGTRSRel.psCopy r

/-- Definitional expansion of `EGTRS.relToPS`. -/
theorem relToPS_def (R : EGTRS L β) {k : ℕ} (r : L.Relations k) :
    R.relToPS r =
      (match k, r with
      | 2, r =>
        @ite _ (r = R.eqRel) (Classical.propDecidable _) (EGTRSRel.base r)
          (@ite _ (r = R.rewRel) (Classical.propDecidable _) EGTRSRel.rewPS
            (@ite _ (r = R.rewsRel) (Classical.propDecidable _) EGTRSRel.rewsPS
              (EGTRSRel.psCopy r)))
      | _, r => EGTRSRel.psCopy r) := rfl

/-- `EGTRS.relToPS` preserves `R.eqRel`. -/
@[simp]
theorem relToPS_eqRel (R : EGTRS L β) : R.relToPS R.eqRel = EGTRSRel.base R.eqRel := by
  classical simp [relToPS]

/-- `EGTRS.relToPS` maps `R.rewRel` to `EGTRSRel.rewPS`. -/
@[simp]
theorem relToPS_rewRel (R : EGTRS L β) : R.relToPS R.rewRel = EGTRSRel.rewPS := by
  classical simp [relToPS, R.distinguished_ne.1.symm]

/-- `EGTRS.relToPS` maps `R.rewsRel` to `EGTRSRel.rewsPS`. -/
@[simp]
theorem relToPS_rewsRel (R : EGTRS L β) : R.relToPS R.rewsRel = EGTRSRel.rewsPS := by
  classical simp [relToPS, R.distinguished_ne.2.1.symm, R.distinguished_ne.2.2.symm]

/-- Maps an `L`-relation symbol into `EGTRSRel L` for the modulo and CR theories. -/
noncomputable def relToRM (R : EGTRS L β) {k : ℕ} (r : L.Relations k) : EGTRSRel L k := by
  classical
  exact match k, r with
    | 2, r =>
      if r = R.eqRel then EGTRSRel.base r
      else if r = R.rewRel then EGTRSRel.rewMod
      else if r = R.rewsRel then EGTRSRel.rewsMod
      else EGTRSRel.rmCopy r
    | _, r => EGTRSRel.rmCopy r

/-- Definitional expansion of `EGTRS.relToRM`. -/
theorem relToRM_def (R : EGTRS L β) {k : ℕ} (r : L.Relations k) :
    R.relToRM r =
      (match k, r with
      | 2, r =>
        @ite _ (r = R.eqRel) (Classical.propDecidable _) (EGTRSRel.base r)
          (@ite _ (r = R.rewRel) (Classical.propDecidable _) EGTRSRel.rewMod
            (@ite _ (r = R.rewsRel) (Classical.propDecidable _) EGTRSRel.rewsMod
              (EGTRSRel.rmCopy r)))
      | _, r => EGTRSRel.rmCopy r) := rfl

/-- `EGTRS.relToRM` preserves `R.eqRel`. -/
@[simp]
theorem relToRM_eqRel (R : EGTRS L β) : R.relToRM R.eqRel = EGTRSRel.base R.eqRel := by
  classical simp [relToRM]

/-- `EGTRS.relToRM` maps `R.rewRel` to `EGTRSRel.rewMod`. -/
@[simp]
theorem relToRM_rewRel (R : EGTRS L β) : R.relToRM R.rewRel = EGTRSRel.rewMod := by
  classical simp [relToRM, R.distinguished_ne.1.symm]

/-- `EGTRS.relToRM` maps `R.rewsRel` to `EGTRSRel.rewsMod`. -/
@[simp]
theorem relToRM_rewsRel (R : EGTRS L β) : R.relToRM R.rewsRel = EGTRSRel.rewsMod := by
  classical simp [relToRM, R.distinguished_ne.2.1.symm, R.distinguished_ne.2.2.symm]

end EGTRS

namespace RelAtom

variable {L : Language.{u, v}} {α : Type w}

/-- Embeds an `L`-atom into `EGTRSLanguage L` via `EGTRSRel.base`. -/
def toEGTRS (a : RelAtom L α) : RelAtom (EGTRSLanguage L) α :=
  ⟨a.arity, EGTRSRel.base a.rel, fun i ↦ (a.args i).toEGTRS⟩

/-- Definitional expansion of `RelAtom.toEGTRS`. -/
@[simp]
theorem toEGTRS_def (a : RelAtom L α) :
    a.toEGTRS = ⟨a.arity, EGTRSRel.base a.rel, fun i ↦ (a.args i).toEGTRS⟩ := rfl

/-- Lifts an `L`-atom into `EGTRSLanguage L` using the Peterson--Stickel relation mapping. -/
noncomputable def toPS {β : Type*} (R : EGTRS L β) (a : RelAtom L α) :
    RelAtom (EGTRSLanguage L) α :=
  ⟨a.arity, R.relToPS a.rel, fun i ↦ (a.args i).toEGTRS⟩

/-- Definitional expansion of `RelAtom.toPS`. -/
@[simp]
theorem toPS_def {β : Type*} (R : EGTRS L β) (a : RelAtom L α) :
    a.toPS R = ⟨a.arity, R.relToPS a.rel, fun i ↦ (a.args i).toEGTRS⟩ := rfl

/-- Lifts an `L`-atom into `EGTRSLanguage L` using the modulo/CR-theory relation mapping. -/
noncomputable def toRM {β : Type*} (R : EGTRS L β) (a : RelAtom L α) :
    RelAtom (EGTRSLanguage L) α :=
  ⟨a.arity, R.relToRM a.rel, fun i ↦ (a.args i).toEGTRS⟩

/-- Definitional expansion of `RelAtom.toRM`. -/
@[simp]
theorem toRM_def {β : Type*} (R : EGTRS L β) (a : RelAtom L α) :
    a.toRM R = ⟨a.arity, R.relToRM a.rel, fun i ↦ (a.args i).toEGTRS⟩ := rfl

end RelAtom

namespace HornClause

variable {L : Language.{u, v}} {α : Type w}

/-- Relabels the variables of a definite Horn clause along `g : α → β`. -/
def relabel {β : Type*} (c : HornClause L α) (g : α → β) : HornClause L β :=
  ⟨c.head.relabel g, c.body.map (fun a ↦ a.relabel g)⟩

/-- Definitional expansion of `HornClause.relabel`. -/
@[simp]
theorem relabel_def {β : Type*} (c : HornClause L α) (g : α → β) :
    c.relabel g = ⟨c.head.relabel g, c.body.map (fun a ↦ a.relabel g)⟩ := rfl

/-- Embeds a definite Horn clause into `EGTRSLanguage L` via `RelAtom.toEGTRS`. -/
def toEGTRS (c : HornClause L α) : HornClause (EGTRSLanguage L) α :=
  ⟨c.head.toEGTRS, c.body.map RelAtom.toEGTRS⟩

/-- Definitional expansion of `HornClause.toEGTRS`. -/
@[simp]
theorem toEGTRS_def (c : HornClause L α) :
    c.toEGTRS = ⟨c.head.toEGTRS, c.body.map RelAtom.toEGTRS⟩ := rfl

/-- Lifts a definite Horn clause into `EGTRSLanguage L` for the Peterson--Stickel theory. -/
noncomputable def toPS {β : Type*} (R : EGTRS L β) (c : HornClause L α) :
    HornClause (EGTRSLanguage L) α :=
  ⟨c.head.toPS R, c.body.map (RelAtom.toPS R)⟩

/-- Definitional expansion of `HornClause.toPS`. -/
@[simp]
theorem toPS_def {β : Type*} (R : EGTRS L β) (c : HornClause L α) :
    c.toPS R = ⟨c.head.toPS R, c.body.map (RelAtom.toPS R)⟩ := rfl

/-- Lifts a definite Horn clause into `EGTRSLanguage L` for the modulo and CR theories. -/
noncomputable def toRM {β : Type*} (R : EGTRS L β) (c : HornClause L α) :
    HornClause (EGTRSLanguage L) α :=
  ⟨c.head.toRM R, c.body.map (RelAtom.toRM R)⟩

/-- Definitional expansion of `HornClause.toRM`. -/
@[simp]
theorem toRM_def {β : Type*} (R : EGTRS L β) (c : HornClause L α) :
    c.toRM R = ⟨c.head.toRM R, c.body.map (RelAtom.toRM R)⟩ := rfl

end HornClause

namespace RewriteRule

variable {L : Language.{u, v}} {α : Type w}

/-- Embeds a rewrite rule into `EGTRSLanguage L` via `Term.toEGTRS` and `RelAtom.toEGTRS`. -/
def toEGTRS (r : RewriteRule L α) : RewriteRule (EGTRSLanguage L) α :=
  ⟨r.lhs.toEGTRS, r.rhs.toEGTRS, r.cond.map RelAtom.toEGTRS⟩

/-- Definitional expansion of `RewriteRule.toEGTRS`. -/
@[simp]
theorem toEGTRS_def (r : RewriteRule L α) :
    r.toEGTRS = ⟨r.lhs.toEGTRS, r.rhs.toEGTRS, r.cond.map RelAtom.toEGTRS⟩ := rfl

/-- Lifts a rewrite rule into `EGTRSLanguage L` by translating conditions with `RelAtom.toPS`. -/
noncomputable def toPS {β : Type*} (R : EGTRS L β) (r : RewriteRule L α) :
    RewriteRule (EGTRSLanguage L) α :=
  ⟨r.lhs.toEGTRS, r.rhs.toEGTRS, r.cond.map (RelAtom.toPS R)⟩

/-- Definitional expansion of `RewriteRule.toPS`. -/
@[simp]
theorem toPS_def {β : Type*} (R : EGTRS L β) (r : RewriteRule L α) :
    r.toPS R = ⟨r.lhs.toEGTRS, r.rhs.toEGTRS, r.cond.map (RelAtom.toPS R)⟩ := rfl

/-- Lifts a rewrite rule into `EGTRSLanguage L` by translating conditions with `RelAtom.toRM`. -/
noncomputable def toRM {β : Type*} (R : EGTRS L β) (r : RewriteRule L α) :
    RewriteRule (EGTRSLanguage L) α :=
  ⟨r.lhs.toEGTRS, r.rhs.toEGTRS, r.cond.map (RelAtom.toRM R)⟩

/-- Definitional expansion of `RewriteRule.toRM`. -/
@[simp]
theorem toRM_def {β : Type*} (R : EGTRS L β) (r : RewriteRule L α) :
    r.toRM R = ⟨r.lhs.toEGTRS, r.rhs.toEGTRS, r.cond.map (RelAtom.toRM R)⟩ := rfl

end RewriteRule

end ExtendedLanguage

/-! ### Parametric Horn clause sets and EGTRS theories -/

section ParametricClauses

namespace EGTRS

variable {L : Language.{u, v}} {α : Type w}

/-- Fresh schematic variable `Sum.inr k` used in parametric EGTRS Horn clauses. -/
def fvar {L' : Language.{u, v}} (k : ℕ) : L'.Term (α ⊕ ℕ) :=
  Term.var (Sum.inr k)

/-- Definitional expansion of `EGTRS.fvar`. -/
@[simp]
theorem fvar_def {L' : Language.{u, v}} (k : ℕ) :
    (fvar k : L'.Term (α ⊕ ℕ)) = Term.var (Sum.inr k) := rfl

/-- Binary relational atom `rel(s, t)` over `α ⊕ ℕ`. -/
def rel2Atom {L' : Language.{u, v}} (rel : L'.Relations 2)
    (s t : L'.Term (α ⊕ ℕ)) : RelAtom L' (α ⊕ ℕ) :=
  ⟨2, rel, ![s, t]⟩

/-- Definitional expansion of `EGTRS.rel2Atom`. -/
@[simp]
theorem rel2Atom_def {L' : Language.{u, v}} (rel : L'.Relations 2)
    (s t : L'.Term (α ⊕ ℕ)) :
    (rel2Atom rel s t : RelAtom L' (α ⊕ ℕ)) = ⟨2, rel, ![s, t]⟩ := rfl

/-- Reflexivity Horn clause `rel(x₀, x₀)`. -/
def reflClause {L' : Language.{u, v}} (rel : L'.Relations 2) : HornClause L' (α ⊕ ℕ) :=
  ⟨rel2Atom rel (fvar 0) (fvar 0), []⟩

/-- Definitional expansion of `EGTRS.reflClause`. -/
@[simp]
theorem reflClause_def {L' : Language.{u, v}} (rel : L'.Relations 2) :
    (reflClause rel : HornClause L' (α ⊕ ℕ)) = ⟨rel2Atom rel (fvar 0) (fvar 0), []⟩ := rfl

/-- Symmetry Horn clause `rel(x₁, x₀) → rel(x₀, x₁)`. -/
def symmClause {L' : Language.{u, v}} (rel : L'.Relations 2) : HornClause L' (α ⊕ ℕ) :=
  ⟨rel2Atom rel (fvar 0) (fvar 1), [rel2Atom rel (fvar 1) (fvar 0)]⟩

/-- Definitional expansion of `EGTRS.symmClause`. -/
@[simp]
theorem symmClause_def {L' : Language.{u, v}} (rel : L'.Relations 2) :
    (symmClause rel : HornClause L' (α ⊕ ℕ)) =
      ⟨rel2Atom rel (fvar 0) (fvar 1), [rel2Atom rel (fvar 1) (fvar 0)]⟩ := rfl

/-- Transitivity Horn clause `rel(x₀, x₁) ∧ rel(x₁, x₂) → rel(x₀, x₂)`. -/
def transClause {L' : Language.{u, v}} (rel : L'.Relations 2) : HornClause L' (α ⊕ ℕ) :=
  ⟨rel2Atom rel (fvar 0) (fvar 2),
    [rel2Atom rel (fvar 0) (fvar 1), rel2Atom rel (fvar 1) (fvar 2)]⟩

/-- Definitional expansion of `EGTRS.transClause`. -/
@[simp]
theorem transClause_def {L' : Language.{u, v}} (rel : L'.Relations 2) :
    (transClause rel : HornClause L' (α ⊕ ℕ)) =
      ⟨rel2Atom rel (fvar 0) (fvar 2),
        [rel2Atom rel (fvar 0) (fvar 1), rel2Atom rel (fvar 1) (fvar 2)]⟩ := rfl

/-- Left-compatibility Horn clause `rel(x₀, x₁) ∧ relStar(x₁, x₂) → relStar(x₀, x₂)`. -/
def compClause {L' : Language.{u, v}} (rel relStar : L'.Relations 2) :
    HornClause L' (α ⊕ ℕ) :=
  ⟨rel2Atom relStar (fvar 0) (fvar 2),
    [rel2Atom rel (fvar 0) (fvar 1), rel2Atom relStar (fvar 1) (fvar 2)]⟩

/-- Definitional expansion of `EGTRS.compClause`. -/
@[simp]
theorem compClause_def {L' : Language.{u, v}} (rel relStar : L'.Relations 2) :
    (compClause rel relStar : HornClause L' (α ⊕ ℕ)) =
      ⟨rel2Atom relStar (fvar 0) (fvar 2),
        [rel2Atom rel (fvar 0) (fvar 1), rel2Atom relStar (fvar 1) (fvar 2)]⟩ := rfl

/-- Argument-propagation Horn clause for `rel` at active index `i` of `f`. -/
def propClause {L' : Language.{u, v}} (rel : L'.Relations 2)
    {k : ℕ} (f : L'.Functions k) (i : Fin k) : HornClause L' (α ⊕ ℕ) :=
  let args : Fin k → L'.Term (α ⊕ ℕ) := fun j ↦ fvar j.1
  ⟨rel2Atom rel (Term.func f args) (Term.func f (Function.update args i (fvar k))),
    [rel2Atom rel (fvar i.1) (fvar k)]⟩

/-- Definitional expansion of `EGTRS.propClause`. -/
@[simp]
theorem propClause_def {L' : Language.{u, v}} (rel : L'.Relations 2)
    {k : ℕ} (f : L'.Functions k) (i : Fin k) :
    (propClause rel f i : HornClause L' (α ⊕ ℕ)) =
      ⟨rel2Atom rel (Term.func f (fun j : Fin k ↦ fvar j.1))
          (Term.func f (Function.update (fun j : Fin k ↦ fvar j.1) i (fvar k))),
        [rel2Atom rel (fvar i.1) (fvar k)]⟩ := rfl

/-- Horn clause `(r.toHornClause rel)` embedded into `α ⊕ ℕ`. -/
def ruleHornClause {L' : Language.{u, v}} (rel : L'.Relations 2)
    (r : RewriteRule L' α) : HornClause L' (α ⊕ ℕ) :=
  (r.toHornClause rel).relabel Sum.inl

/-- Definitional expansion of `EGTRS.ruleHornClause`. -/
@[simp]
theorem ruleHornClause_def {L' : Language.{u, v}} (rel : L'.Relations 2)
    (r : RewriteRule L' α) :
    ruleHornClause rel r = (r.toHornClause rel).relabel Sum.inl := rfl

/-- Peterson--Stickel root-step Horn clause `eqRel(x₀, lhs) ∧ cond → rewPSRel(x₀, rhs)`. -/
def ruleRlEqClause {L' : Language.{u, v}} (eqRel rewPSRel : L'.Relations 2)
    (r : RewriteRule L' α) : HornClause L' (α ⊕ ℕ) :=
  ⟨rel2Atom rewPSRel (fvar 0) (r.rhs.relabel Sum.inl),
    rel2Atom eqRel (fvar 0) (r.lhs.relabel Sum.inl) :: r.cond.map (fun a ↦ a.relabel Sum.inl)⟩

/-- Definitional expansion of `EGTRS.ruleRlEqClause`. -/
@[simp]
theorem ruleRlEqClause_def {L' : Language.{u, v}} (eqRel rewPSRel : L'.Relations 2)
    (r : RewriteRule L' α) :
    ruleRlEqClause eqRel rewPSRel r =
      ⟨rel2Atom rewPSRel (fvar 0) (r.rhs.relabel Sum.inl),
        rel2Atom eqRel (fvar 0) (r.lhs.relabel Sum.inl) ::
          r.cond.map (fun a ↦ a.relabel Sum.inl)⟩ := rfl

/-- Modulo-step Horn clause `eqRel(x₀, x₁) ∧ rewRel(x₁, x₂) ∧ eqRel(x₂, x₃) → rewModRel(x₀, x₃)`.
-/
def rewModEqClause {L' : Language.{u, v}}
    (eqRel rewRel rewModRel : L'.Relations 2) : HornClause L' (α ⊕ ℕ) :=
  ⟨rel2Atom rewModRel (fvar 0) (fvar 3),
    [rel2Atom eqRel (fvar 0) (fvar 1), rel2Atom rewRel (fvar 1) (fvar 2),
      rel2Atom eqRel (fvar 2) (fvar 3)]⟩

/-- Definitional expansion of `EGTRS.rewModEqClause`. -/
@[simp]
theorem rewModEqClause_def {L' : Language.{u, v}}
    (eqRel rewRel rewModRel : L'.Relations 2) :
    (rewModEqClause eqRel rewRel rewModRel : HornClause L' (α ⊕ ℕ)) =
      ⟨rel2Atom rewModRel (fvar 0) (fvar 3),
        [rel2Atom eqRel (fvar 0) (fvar 1), rel2Atom rewRel (fvar 1) (fvar 2),
          rel2Atom eqRel (fvar 2) (fvar 3)]⟩ := rfl

/-- Inner-reduction Horn clause for applying `r` at active argument `i` of `f`. -/
def innerRedClause {L' : Language.{u, v}} (innerRel : L'.Relations 2)
    {k : ℕ} (f : L'.Functions k) (i : Fin k) (r : RewriteRule L' α) :
    HornClause L' (α ⊕ ℕ) :=
  let args : Fin k → L'.Term (α ⊕ ℕ) := fun j ↦ fvar j.1
  ⟨rel2Atom innerRel
      (Term.func f (Function.update args i (r.lhs.relabel Sum.inl)))
      (Term.func f (Function.update args i (r.rhs.relabel Sum.inl))),
    r.cond.map (fun a ↦ a.relabel Sum.inl)⟩

/-- Definitional expansion of `EGTRS.innerRedClause`. -/
@[simp]
theorem innerRedClause_def {L' : Language.{u, v}} (innerRel : L'.Relations 2)
    {k : ℕ} (f : L'.Functions k) (i : Fin k) (r : RewriteRule L' α) :
    innerRedClause innerRel f i r =
      ⟨rel2Atom innerRel
          (Term.func f (Function.update (fun j : Fin k ↦ fvar j.1) i (r.lhs.relabel Sum.inl)))
          (Term.func f (Function.update (fun j : Fin k ↦ fvar j.1) i (r.rhs.relabel Sum.inl))),
        r.cond.map (fun a ↦ a.relabel Sum.inl)⟩ := rfl

/-- Parametric equational Horn clause set `𝒯_Eq[ℱ, μ, E]` over `EGTRSLanguage L` and `α ⊕ ℕ`. -/
def hornClausesEq (eqRel : (EGTRSLanguage L).Relations 2) (μ : ReplacementMap L)
    (E : Set (RewriteRule (EGTRSLanguage L) α)) :
    Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  {reflClause eqRel, symmClause eqRel, transClause eqRel} ∪
    {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k), i ∈ μ f ∧ c = propClause eqRel f i} ∪
    (ruleHornClause eqRel '' E)

/-- Definitional expansion of `EGTRS.hornClausesEq`. -/
@[simp]
theorem hornClausesEq_def (eqRel : (EGTRSLanguage L).Relations 2) (μ : ReplacementMap L)
    (E : Set (RewriteRule (EGTRSLanguage L) α)) :
    hornClausesEq eqRel μ E =
      {reflClause eqRel, symmClause eqRel, transClause eqRel} ∪
        {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k), i ∈ μ f ∧ c = propClause eqRel f i} ∪
        (ruleHornClause eqRel '' E) := rfl

/-- Parametric standard-rewriting Horn clause set `𝒯_R[ℱ, μ, S]`. -/
def hornClausesR (rewRel rewsRel : (EGTRSLanguage L).Relations 2) (μ : ReplacementMap L)
    (S : Set (RewriteRule (EGTRSLanguage L) α)) :
    Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  {reflClause rewsRel, compClause rewRel rewsRel} ∪
    {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k), i ∈ μ f ∧ c = propClause rewRel f i} ∪
    (ruleHornClause rewRel '' S)

/-- Definitional expansion of `EGTRS.hornClausesR`. -/
@[simp]
theorem hornClausesR_def (rewRel rewsRel : (EGTRSLanguage L).Relations 2) (μ : ReplacementMap L)
    (S : Set (RewriteRule (EGTRSLanguage L) α)) :
    hornClausesR rewRel rewsRel μ S =
      {reflClause rewsRel, compClause rewRel rewsRel} ∪
        {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k), i ∈ μ f ∧ c = propClause rewRel f i} ∪
        (ruleHornClause rewRel '' S) := rfl

/-- Parametric Peterson--Stickel Horn clause set `𝒯_{R,M}[ℱ, μ, S]`. -/
def hornClausesRM (eqRel rewPSRel rewsPSRel : (EGTRSLanguage L).Relations 2)
    (μ : ReplacementMap L) (S : Set (RewriteRule (EGTRSLanguage L) α)) :
    Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  {reflClause rewsPSRel, compClause rewPSRel rewsPSRel} ∪
    {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k), i ∈ μ f ∧ c = propClause rewPSRel f i} ∪
    (ruleRlEqClause eqRel rewPSRel '' S)

/-- Definitional expansion of `EGTRS.hornClausesRM`. -/
@[simp]
theorem hornClausesRM_def (eqRel rewPSRel rewsPSRel : (EGTRSLanguage L).Relations 2)
    (μ : ReplacementMap L) (S : Set (RewriteRule (EGTRSLanguage L) α)) :
    hornClausesRM eqRel rewPSRel rewsPSRel μ S =
      {reflClause rewsPSRel, compClause rewPSRel rewsPSRel} ∪
        {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k), i ∈ μ f ∧ c = propClause rewPSRel f i} ∪
        (ruleRlEqClause eqRel rewPSRel '' S) := rfl

/-- Parametric modulo-rewriting Horn clause set `𝒯_{R/M}[ℱ, μ, S]`. -/
def hornClausesRMod (eqRel rewRel rewModRel rewsModRel : (EGTRSLanguage L).Relations 2)
    (μ : ReplacementMap L) (S : Set (RewriteRule (EGTRSLanguage L) α)) :
    Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  {reflClause rewsModRel, compClause rewModRel rewsModRel} ∪
    {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k), i ∈ μ f ∧ c = propClause rewRel f i} ∪
    (ruleHornClause rewRel '' S) ∪
    {rewModEqClause eqRel rewRel rewModRel}

/-- Definitional expansion of `EGTRS.hornClausesRMod`. -/
@[simp]
theorem hornClausesRMod_def (eqRel rewRel rewModRel rewsModRel : (EGTRSLanguage L).Relations 2)
    (μ : ReplacementMap L) (S : Set (RewriteRule (EGTRSLanguage L) α)) :
    hornClausesRMod eqRel rewRel rewModRel rewsModRel μ S =
      {reflClause rewsModRel, compClause rewModRel rewsModRel} ∪
        {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k), i ∈ μ f ∧ c = propClause rewRel f i} ∪
        (ruleHornClause rewRel '' S) ∪
        {rewModEqClause eqRel rewRel rewModRel} := rfl

/-- The equational Horn clause set `𝒯_E` of an EGTRS `R`. -/
def theoryEqClauses (R : EGTRS L α) : Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations) ∪
    (fun c ↦ c.toEGTRS.relabel Sum.inl) '' R.clauses

/-- Definitional expansion of `EGTRS.theoryEqClauses`. -/
@[simp]
theorem theoryEqClauses_def (R : EGTRS L α) :
    R.theoryEqClauses =
      hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations) ∪
        (fun c ↦ c.toEGTRS.relabel Sum.inl) '' R.clauses := rfl

/-- The standard rewriting Horn clause set `𝒯_ℛ` of an EGTRS `R`. -/
def theoryRClauses (R : EGTRS L α) : Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations) ∪
    hornClausesR (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel) R.μ
      (RewriteRule.toEGTRS '' R.rules) ∪
    (fun c ↦ c.toEGTRS.relabel Sum.inl) '' R.clauses

/-- Definitional expansion of `EGTRS.theoryRClauses`. -/
@[simp]
theorem theoryRClauses_def (R : EGTRS L α) :
    R.theoryRClauses =
      hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations) ∪
        hornClausesR (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel) R.μ
          (RewriteRule.toEGTRS '' R.rules) ∪
        (fun c ↦ c.toEGTRS.relabel Sum.inl) '' R.clauses := rfl

/-- The Peterson--Stickel rewriting Horn clause set `𝒯_{ℛ,E}` of an EGTRS `R`. -/
noncomputable def theoryPSClauses (R : EGTRS L α) :
    Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations) ∪
    hornClausesRM (EGTRSRel.base R.eqRel) EGTRSRel.rewPS EGTRSRel.rewsPS R.μ
      ((fun r ↦ r.toPS R) '' R.rules) ∪
    (fun c ↦ c.toEGTRS.relabel Sum.inl) '' R.clauses ∪
    (fun c ↦ (c.toPS R).relabel Sum.inl) '' R.clauses

/-- Definitional expansion of `EGTRS.theoryPSClauses`. -/
@[simp]
theorem theoryPSClauses_def (R : EGTRS L α) :
    R.theoryPSClauses =
      hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations) ∪
        hornClausesRM (EGTRSRel.base R.eqRel) EGTRSRel.rewPS EGTRSRel.rewsPS R.μ
          ((fun r ↦ r.toPS R) '' R.rules) ∪
        (fun c ↦ c.toEGTRS.relabel Sum.inl) '' R.clauses ∪
        (fun c ↦ (c.toPS R).relabel Sum.inl) '' R.clauses := rfl

/-- The rewriting-modulo Horn clause set `𝒯_{ℛ/E}` of an EGTRS `R`. -/
noncomputable def theoryModClauses (R : EGTRS L α) :
    Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations) ∪
    hornClausesRMod (EGTRSRel.base R.eqRel) (EGTRSRel.base R.rewRel) EGTRSRel.rewMod
      EGTRSRel.rewsMod R.μ ((fun r ↦ r.toRM R) '' R.rules) ∪
    {reflClause (EGTRSRel.base R.rewsRel),
      compClause (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel)} ∪
    (fun c ↦ c.toEGTRS.relabel Sum.inl) '' R.clauses ∪
    (fun c ↦ (c.toRM R).relabel Sum.inl) '' R.clauses

/-- Definitional expansion of `EGTRS.theoryModClauses`. -/
@[simp]
theorem theoryModClauses_def (R : EGTRS L α) :
    R.theoryModClauses =
      hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations) ∪
        hornClausesRMod (EGTRSRel.base R.eqRel) (EGTRSRel.base R.rewRel) EGTRSRel.rewMod
          EGTRSRel.rewsMod R.μ ((fun r ↦ r.toRM R) '' R.rules) ∪
        {reflClause (EGTRSRel.base R.rewsRel),
          compClause (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel)} ∪
        (fun c ↦ c.toEGTRS.relabel Sum.inl) '' R.clauses ∪
        (fun c ↦ (c.toRM R).relabel Sum.inl) '' R.clauses := rfl

/-- The CR-theory `𝒯^{CR}_ℛ` of an EGTRS `R`. -/
noncomputable def crTheoryClauses (R : EGTRS L α) :
    Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations) ∪
    hornClausesR (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel) R.μ
      ((fun r ↦ r.toRM R) '' R.rules) ∪
    hornClausesRM (EGTRSRel.base R.eqRel) EGTRSRel.rewPS EGTRSRel.rewsPS R.μ
      ((fun r ↦ r.toRM R) '' R.rules) ∪
    hornClausesRMod (EGTRSRel.base R.eqRel) (EGTRSRel.base R.rewRel) EGTRSRel.rewMod
      EGTRSRel.rewsMod R.μ ((fun r ↦ r.toRM R) '' R.rules) ∪
    (fun c ↦ c.toEGTRS.relabel Sum.inl) '' R.clauses ∪
    (fun c ↦ (c.toRM R).relabel Sum.inl) '' R.clauses

/-- Definitional expansion of `EGTRS.crTheoryClauses`. -/
@[simp]
theorem crTheoryClauses_def (R : EGTRS L α) :
    R.crTheoryClauses =
      hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations) ∪
        hornClausesR (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel) R.μ
          ((fun r ↦ r.toRM R) '' R.rules) ∪
        hornClausesRM (EGTRSRel.base R.eqRel) EGTRSRel.rewPS EGTRSRel.rewsPS R.μ
          ((fun r ↦ r.toRM R) '' R.rules) ∪
        hornClausesRMod (EGTRSRel.base R.eqRel) (EGTRSRel.base R.rewRel) EGTRSRel.rewMod
          EGTRSRel.rewsMod R.μ ((fun r ↦ r.toRM R) '' R.rules) ∪
        (fun c ↦ c.toEGTRS.relabel Sum.inl) '' R.clauses ∪
        (fun c ↦ (c.toRM R).relabel Sum.inl) '' R.clauses := rfl

/-- Extension of `R.crTheoryClauses` defining inner reduction `EGTRSRel.innerRew`. -/
noncomputable def innerRewClauses (R : EGTRS L α) :
    Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  R.crTheoryClauses ∪
    {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k) (r : RewriteRule L α),
      i ∈ R.μ f ∧ r ∈ R.rules ∧
        c = innerRedClause (L' := EGTRSLanguage L) EGTRSRel.innerRew f i (r.toRM R)} ∪
    {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k),
      i ∈ R.μ f ∧ c = propClause (L' := EGTRSLanguage L) EGTRSRel.innerRew f i}

/-- Definitional expansion of `EGTRS.innerRewClauses`. -/
@[simp]
theorem innerRewClauses_def (R : EGTRS L α) :
    R.innerRewClauses =
      R.crTheoryClauses ∪
        {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k) (r : RewriteRule L α),
          i ∈ R.μ f ∧ r ∈ R.rules ∧
            c = innerRedClause (L' := EGTRSLanguage L) EGTRSRel.innerRew f i (r.toRM R)} ∪
        {c | ∃ (k : ℕ) (f : L.Functions k) (i : Fin k),
          i ∈ R.μ f ∧ c = propClause (L' := EGTRSLanguage L) EGTRSRel.innerRew f i} := rfl

end EGTRS

end ParametricClauses

/-! ### Induced computational relations on terms -/

section ComputationalRelations

namespace EGTRS

variable {L : Language.{u, v}} {α : Type w}

/-- Equational equivalence `s =_E t` induced by `R.theoryEqClauses`. -/
def EqMod (R : EGTRS L α) (s t : L.Term α) : Prop :=
  HornDerives R.theoryEqClauses
    ⟨2, EGTRSRel.base R.eqRel, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩

/-- Characterization of `EGTRS.EqMod`. -/
@[simp]
theorem eqMod_iff (R : EGTRS L α) (s t : L.Term α) :
    R.EqMod s t ↔
      HornDerives R.theoryEqClauses
        ⟨2, EGTRSRel.base R.eqRel, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ :=
  Iff.rfl

/-- One-step oriented-equation rewriting `s →_{E↔} t`. -/
def RewOrientedEq (R : EGTRS L α) (s t : L.Term α) : Prop :=
  HornDerives
    (hornClausesR (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel) R.μ
        (RewriteRule.toEGTRS '' R.orientEquations) ∪
      R.theoryEqClauses)
    ⟨2, EGTRSRel.base R.rewRel, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩

/-- Characterization of `EGTRS.RewOrientedEq`. -/
@[simp]
theorem rewOrientedEq_iff (R : EGTRS L α) (s t : L.Term α) :
    R.RewOrientedEq s t ↔
      HornDerives
        (hornClausesR (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel) R.μ
            (RewriteRule.toEGTRS '' R.orientEquations) ∪
          R.theoryEqClauses)
        ⟨2, EGTRSRel.base R.rewRel, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ :=
  Iff.rfl

/-- Standard one-step rewriting `s →_ℛ t` induced by `R.theoryRClauses`. -/
def Rew (R : EGTRS L α) (s t : L.Term α) : Prop :=
  HornDerives R.theoryRClauses
    ⟨2, EGTRSRel.base R.rewRel, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩

/-- Characterization of `EGTRS.Rew`. -/
@[simp]
theorem rew_iff (R : EGTRS L α) (s t : L.Term α) :
    R.Rew s t ↔
      HornDerives R.theoryRClauses
        ⟨2, EGTRSRel.base R.rewRel, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ :=
  Iff.rfl

/-- Peterson--Stickel one-step rewriting `s →_{ℛ,E} t` induced by `R.theoryPSClauses`. -/
noncomputable def RewPS (R : EGTRS L α) (s t : L.Term α) : Prop :=
  HornDerives R.theoryPSClauses
    ⟨2, EGTRSRel.rewPS, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩

/-- Characterization of `EGTRS.RewPS`. -/
@[simp]
theorem rewPS_iff (R : EGTRS L α) (s t : L.Term α) :
    R.RewPS s t ↔
      HornDerives R.theoryPSClauses
        ⟨2, EGTRSRel.rewPS, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ := Iff.rfl

/-- Rewriting modulo `s →_{ℛ/E} t` induced by `R.theoryModClauses`. -/
noncomputable def RewMod (R : EGTRS L α) (s t : L.Term α) : Prop :=
  HornDerives R.theoryModClauses
    ⟨2, EGTRSRel.rewMod, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩

/-- Characterization of `EGTRS.RewMod`. -/
@[simp]
theorem rewMod_iff (R : EGTRS L α) (s t : L.Term α) :
    R.RewMod s t ↔
      HornDerives R.theoryModClauses
        ⟨2, EGTRSRel.rewMod, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ := Iff.rfl

/-- One-step rewriting `s →_{ℛ^{RM}} t` induced by the CR-theory `R.crTheoryClauses`. -/
noncomputable def RewRM (R : EGTRS L α) (s t : L.Term α) : Prop :=
  HornDerives R.crTheoryClauses
    ⟨2, EGTRSRel.base R.rewRel, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩

/-- Characterization of `EGTRS.RewRM`. -/
@[simp]
theorem rewRM_iff (R : EGTRS L α) (s t : L.Term α) :
    R.RewRM s t ↔
      HornDerives R.crTheoryClauses
        ⟨2, EGTRSRel.base R.rewRel, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ :=
  Iff.rfl

/-- Peterson--Stickel one-step rewriting `s →_{ℛ^{RM},E} t` induced by `R.crTheoryClauses`. -/
noncomputable def RewRMPS (R : EGTRS L α) (s t : L.Term α) : Prop :=
  HornDerives R.crTheoryClauses
    ⟨2, EGTRSRel.rewPS, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩

/-- Characterization of `EGTRS.RewRMPS`. -/
@[simp]
theorem rewRMPS_iff (R : EGTRS L α) (s t : L.Term α) :
    R.RewRMPS s t ↔
      HornDerives R.crTheoryClauses
        ⟨2, EGTRSRel.rewPS, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ := Iff.rfl

/-- Inner (non-root) one-step rewriting `s ↪_{ℛ^{RM}} t` induced by `R.innerRewClauses`. -/
noncomputable def InnerRewRM (R : EGTRS L α) (s t : L.Term α) : Prop :=
  HornDerives R.innerRewClauses
    ⟨2, EGTRSRel.innerRew, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩

/-- Characterization of `EGTRS.InnerRewRM`. -/
@[simp]
theorem innerRewRM_iff (R : EGTRS L α) (s t : L.Term α) :
    R.InnerRewRM s t ↔
      HornDerives R.innerRewClauses
        ⟨2, EGTRSRel.innerRew, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ :=
  Iff.rfl

/-- Confluence modulo `E` (`E`-confluence) of an EGTRS `R`. -/
noncomputable def IsEConfluent (R : EGTRS L α) : Prop :=
  ∀ t t₁ t₂, Relation.ReflTransGen R.RewMod t t₁ → Relation.ReflTransGen R.RewMod t t₂ →
    Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewMod)
      (Relation.ReflTransGen R.RewMod) t₁ t₂

/-- Characterization of `EGTRS.IsEConfluent`. -/
@[simp]
theorem isEConfluent_iff (R : EGTRS L α) :
    R.IsEConfluent ↔
      ∀ t t₁ t₂, Relation.ReflTransGen R.RewMod t t₁ → Relation.ReflTransGen R.RewMod t t₂ →
        Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewMod)
          (Relation.ReflTransGen R.RewMod) t₁ t₂ := Iff.rfl

/-- Termination modulo `E` (`E`-termination) of an EGTRS `R`. -/
noncomputable def IsETerminating (R : EGTRS L α) : Prop :=
  Relation.IsTerminating R.RewMod

/-- Characterization of `EGTRS.IsETerminating`. -/
@[simp]
theorem isETerminating_iff (R : EGTRS L α) :
    R.IsETerminating ↔ Relation.IsTerminating R.RewMod := Iff.rfl

end EGTRS

end ComputationalRelations

end FirstOrder.Language
