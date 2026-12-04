module

public import Mathlib.ModelTheory.Syntax
public import PaperLib.Computability.TermRewriting.AbstractModulo
public import PaperLib.Computability.TermRewriting.Positions
public import PaperLib.Computability.TermRewriting.HornTheory
public import PaperLib.Computability.TermRewriting.EGTRS
public import PaperLib.Computability.TermRewriting.EGTRSSemantics

/-!
# Conditional Pairs, Conditional Variable Pairs, and Logic-Based Conditional Critical Pairs

This module formalizes conditional pair conditions `CondAtom` (supporting both extended
`EGTRSLanguage` relational atoms and oriented-equation steps `s →_{E↔} t`), general conditional
pairs `⟨s, t⟩ ⇐ c`, syntactic triviality and symmetry, joinability and feasibility relative to an
Equational Generalized Term Rewriting System (`EGTRS`), the joinability of trivial and infeasible
conditional pairs, parametric Conditional Variable Pairs (`CVP`), and Logic-Based Conditional
Critical Pairs (`LCCP`) with proper, improper, and root classifications, inside
`namespace FirstOrder.Language`.

All results are proved under standard Lean axioms.

## Main declarations

* `FirstOrder.Language.CondAtom`, `CondAtom.subst`, `CondAtom.relabel`, `CondAtom.varFinset`,
  `CondAtom.Satisfies`: atomic conditions for conditional pairs (extended FO atoms and oriented
  equation steps).
* `FirstOrder.Language.ConditionalPair`, `ConditionalPair.IsTrivial`,
  `ConditionalPair.IsSymmetric`, `ConditionalPair.SatisfiesCond`, `ConditionalPair.IsJoinableRel`,
  `ConditionalPair.IsFeasible`, `ConditionalPair.IsInfeasible`: general conditional pairs and
  their joinability and feasibility semantics.
* `FirstOrder.Language.EGTRS.cvpRewRel`, `EGTRS.cvpRewPSRel`, `cvpOrientedEqRel`,
  `RewriteRule.cvp`, `cvpSet`, `satisfiesCond_cvp_rewRM_iff`, `satisfiesCond_cvp_rewRMPS_iff`,
  `satisfiesCond_cvp_rewOrientedEq_iff`: parametric Conditional Variable Pairs and their exact
  semantic characterizations for `→_{R^{RM}}`, `→_{R^{RM}, E}`, and `→_{E↔}`.
* `FirstOrder.Language.RewriteRule.lccp`, `RewriteRule.VarDisjoint`, `RewriteRule.IsRenamingOf`,
  `lccpSet`, `satisfiesCond_lccp_iff`, `IsRootOverlap`, `IsImproperOverlap`,
  `IsImproperOverlap.isRootOverlap`: Logic-Based Conditional Critical Pairs and overlap
  classifications.
* `FirstOrder.Language.exists_conditionalPair_infeasible_and_cvp_lccp`: non-vacuity and
  separation witness.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

/-! ### Conditional pair atoms -/

section CondAtomSection

/-- An atomic condition in a conditional pair over `L` and variable type `α`, either a
first-order atom in the extended EGTRS language `EGTRSLanguage L` or an oriented-equation step
`lhs →_{E↔} rhs`. -/
inductive CondAtom (L : Language.{u, v}) (α : Type w) : Type max u v w
  | fo (atom : RelAtom (EGTRSLanguage L) α) : CondAtom L α
  | orientedEq (lhs rhs : L.Term α) : CondAtom L α

namespace CondAtom

variable {L : Language.{u, v}} {α : Type w}

/-- Applies a variable substitution `σ` to a conditional pair atom. -/
def subst {β : Type*} (a : CondAtom L α) (σ : α → L.Term β) : CondAtom L β :=
  match a with
  | fo atom => fo (atom.subst (fun x ↦ (σ x).toEGTRS))
  | orientedEq s t => orientedEq (s.subst σ) (t.subst σ)

/-- Definitional equation for `CondAtom.subst` on a first-order atom. -/
@[simp]
theorem subst_fo {β : Type*} (atom : RelAtom (EGTRSLanguage L) α) (σ : α → L.Term β) :
    (fo atom).subst σ = fo (atom.subst (fun x ↦ (σ x).toEGTRS)) := rfl

/-- Definitional equation for `CondAtom.subst` on an oriented-equation step. -/
@[simp]
theorem subst_orientedEq {β : Type*} (s t : L.Term α) (σ : α → L.Term β) :
    (orientedEq s t).subst σ = orientedEq (s.subst σ) (t.subst σ) := rfl

/-- Relabels the variables of a conditional pair atom along `g : α → β`. -/
def relabel {β : Type*} (a : CondAtom L α) (g : α → β) : CondAtom L β :=
  match a with
  | fo atom => fo (atom.relabel g)
  | orientedEq s t => orientedEq (s.relabel g) (t.relabel g)

/-- Definitional equation for `CondAtom.relabel` on a first-order atom. -/
@[simp]
theorem relabel_fo {β : Type*} (atom : RelAtom (EGTRSLanguage L) α) (g : α → β) :
    (fo atom).relabel g = fo (atom.relabel g) := rfl

/-- Definitional equation for `CondAtom.relabel` on an oriented-equation step. -/
@[simp]
theorem relabel_orientedEq {β : Type*} (s t : L.Term α) (g : α → β) :
    (orientedEq s t).relabel g = orientedEq (s.relabel g) (t.relabel g) := rfl

/-- The finite set of variables occurring in a conditional pair atom. -/
def varFinset [DecidableEq α] (a : CondAtom L α) : Finset α :=
  match a with
  | fo atom => atom.varFinset
  | orientedEq s t => s.varFinset ∪ t.varFinset

/-- Definitional equation for `CondAtom.varFinset` on a first-order atom. -/
@[simp]
theorem varFinset_fo [DecidableEq α] (atom : RelAtom (EGTRSLanguage L) α) :
    (fo atom).varFinset = atom.varFinset := rfl

/-- Definitional equation for `CondAtom.varFinset` on an oriented-equation step. -/
@[simp]
theorem varFinset_orientedEq [DecidableEq α] (s t : L.Term α) :
    (orientedEq s t).varFinset = s.varFinset ∪ t.varFinset := rfl

/-- Satisfaction of a conditional pair atom under substitution `σ` relative to an EGTRS `R`. -/
noncomputable def Satisfies (R : EGTRS L α) (a : CondAtom L α) (σ : α → L.Term α) : Prop :=
  match a with
  | fo atom => HornDerives R.crTheoryClauses ((atom.subst (fun x ↦ (σ x).toEGTRS)).relabel Sum.inl)
  | orientedEq s t => R.RewOrientedEq (s.subst σ) (t.subst σ)

/-- Characterization of `CondAtom.Satisfies` on a first-order atom. -/
@[simp]
theorem satisfies_fo_iff (R : EGTRS L α) (atom : RelAtom (EGTRSLanguage L) α)
    (σ : α → L.Term α) :
    (fo atom).Satisfies R σ ↔
      HornDerives R.crTheoryClauses ((atom.subst (fun x ↦ (σ x).toEGTRS)).relabel Sum.inl) :=
  Iff.rfl

/-- Characterization of `CondAtom.Satisfies` on an oriented-equation step. -/
@[simp]
theorem satisfies_orientedEq_iff (R : EGTRS L α) (s t : L.Term α) (σ : α → L.Term α) :
    (orientedEq s t).Satisfies R σ ↔ R.RewOrientedEq (s.subst σ) (t.subst σ) :=
  Iff.rfl

/-- Satisfaction of a `toRM R`-lifted base atom coincides with CR-theory derivability of the
substituted `toRM R` atom. -/
theorem satisfies_fo_toRM_iff (R : EGTRS L α) (a : RelAtom L α) (σ : α → L.Term α) :
    (fo (a.toRM R)).Satisfies R σ ↔
      HornDerives R.crTheoryClauses (((a.subst σ).toRM R).relabel Sum.inl) := by
  simp only [satisfies_fo_iff, RelAtom.subst_def, RelAtom.toRM_def, RelAtom.relabel_def,
    Term.toEGTRS_subst]

/-- Satisfaction of a `toEGTRS`-embedded base atom coincides with CR-theory derivability of the
substituted `toEGTRS` atom. -/
theorem satisfies_fo_toEGTRS_iff (R : EGTRS L α) (a : RelAtom L α) (σ : α → L.Term α) :
    (fo a.toEGTRS).Satisfies R σ ↔
      HornDerives R.crTheoryClauses (((a.subst σ).toEGTRS).relabel Sum.inl) := by
  simp only [satisfies_fo_iff, RelAtom.subst_def, RelAtom.toEGTRS_def, RelAtom.relabel_def,
    Term.toEGTRS_subst]

private lemma fin2_pair_eq {γ : Sort*} (f g : Fin 2 → γ)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext fun i ↦ match i with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
    | ⟨_ + 2, h⟩ => absurd h (by omega)

/-- Satisfaction of a `EGTRSRel.base R.rewRel` binary atom coincides with `R.RewRM`. -/
theorem satisfies_fo_rewRel_iff (R : EGTRS L α) (s t : L.Term α) (σ : α → L.Term α) :
    (fo ⟨2, EGTRSRel.base R.rewRel, ![s.toEGTRS, t.toEGTRS]⟩).Satisfies R σ ↔
      R.RewRM (s.subst σ) (t.subst σ) := by
  simp only [satisfies_fo_iff, RelAtom.subst_def, RelAtom.relabel_def, EGTRS.rewRM_iff]
  have hargs :
      (fun i : Fin 2 ↦
        ((![s.toEGTRS, t.toEGTRS] i).subst (fun x ↦ (σ x).toEGTRS)).relabel
          (Sum.inl : α → α ⊕ ℕ)) =
      ![(s.subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ),
        (t.subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)] :=
    fin2_pair_eq _ _ (by simp [Term.toEGTRS_subst]) (by simp [Term.toEGTRS_subst])
  rw [hargs]

/-- Satisfaction of a `EGTRSRel.rewPS` binary atom coincides with `R.RewRMPS`. -/
theorem satisfies_fo_rewPS_iff (R : EGTRS L α) (s t : L.Term α) (σ : α → L.Term α) :
    (fo ⟨2, EGTRSRel.rewPS, ![s.toEGTRS, t.toEGTRS]⟩).Satisfies R σ ↔
      R.RewRMPS (s.subst σ) (t.subst σ) := by
  simp only [satisfies_fo_iff, RelAtom.subst_def, RelAtom.relabel_def, EGTRS.rewRMPS_iff]
  have hargs :
      (fun i : Fin 2 ↦
        ((![s.toEGTRS, t.toEGTRS] i).subst (fun x ↦ (σ x).toEGTRS)).relabel
          (Sum.inl : α → α ⊕ ℕ)) =
      ![(s.subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ),
        (t.subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)] :=
    fin2_pair_eq _ _ (by simp [Term.toEGTRS_subst]) (by simp [Term.toEGTRS_subst])
  rw [hargs]

end CondAtom

end CondAtomSection

/-! ### Conditional pairs, joinability, and feasibility -/

section ConditionalPairSection

/-- A general conditional pair `⟨lhs, rhs⟩ ⇐ cond` over first-order signature `L` and variables
`α`. -/
@[ext]
structure ConditionalPair (L : Language.{u, v}) (α : Type w) : Type max u v w where
  /-- Left-hand term of the peak. -/
  lhs : L.Term α
  /-- Right-hand term of the peak. -/
  rhs : L.Term α
  /-- Finite list of conditional pair atoms. -/
  cond : List (CondAtom L α)

namespace ConditionalPair

variable {L : Language.{u, v}} {α : Type w}

/-- A conditional pair is trivial if its two peak terms are syntactically identical. -/
def IsTrivial (p : ConditionalPair L α) : Prop := p.lhs = p.rhs

/-- Definitional equation for `ConditionalPair.IsTrivial`. -/
theorem isTrivial_def :
    (IsTrivial : ConditionalPair L α → Prop) = fun p ↦ p.lhs = p.rhs := rfl

/-- Characterization of `ConditionalPair.IsTrivial`. -/
@[simp]
theorem isTrivial_iff (p : ConditionalPair L α) : p.IsTrivial ↔ p.lhs = p.rhs := Iff.rfl

/-- Two conditional pairs are symmetric if their peak terms are swapped and their condition lists
are permutations of one another. -/
def IsSymmetric (p q : ConditionalPair L α) : Prop :=
  p.lhs = q.rhs ∧ p.rhs = q.lhs ∧ p.cond.Perm q.cond

/-- Definitional equation for `ConditionalPair.IsSymmetric`. -/
theorem isSymmetric_def :
    (IsSymmetric : ConditionalPair L α → ConditionalPair L α → Prop) =
      fun p q ↦ p.lhs = q.rhs ∧ p.rhs = q.lhs ∧ p.cond.Perm q.cond := rfl

/-- Characterization of `ConditionalPair.IsSymmetric`. -/
@[simp]
theorem isSymmetric_iff (p q : ConditionalPair L α) :
    p.IsSymmetric q ↔ p.lhs = q.rhs ∧ p.rhs = q.lhs ∧ p.cond.Perm q.cond := Iff.rfl

/-- `ConditionalPair.IsSymmetric` is a symmetric relation on conditional pairs. -/
theorem IsSymmetric.symm {p q : ConditionalPair L α} (h : p.IsSymmetric q) : q.IsSymmetric p :=
  ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

/-- Applies a variable substitution `σ` to both peak terms and all condition atoms of `p`. -/
def subst {β : Type*} (p : ConditionalPair L α) (σ : α → L.Term β) : ConditionalPair L β :=
  ⟨p.lhs.subst σ, p.rhs.subst σ, p.cond.map (fun a ↦ a.subst σ)⟩

/-- Definitional expansion of `ConditionalPair.subst`. -/
@[simp]
theorem subst_def {β : Type*} (p : ConditionalPair L α) (σ : α → L.Term β) :
    p.subst σ = ⟨p.lhs.subst σ, p.rhs.subst σ, p.cond.map (fun a ↦ a.subst σ)⟩ := rfl

/-- Relabels the variables of `p` along `g : α → β`. -/
def relabel {β : Type*} (p : ConditionalPair L α) (g : α → β) : ConditionalPair L β :=
  ⟨p.lhs.relabel g, p.rhs.relabel g, p.cond.map (fun a ↦ a.relabel g)⟩

/-- Definitional expansion of `ConditionalPair.relabel`. -/
@[simp]
theorem relabel_def {β : Type*} (p : ConditionalPair L α) (g : α → β) :
    p.relabel g = ⟨p.lhs.relabel g, p.rhs.relabel g, p.cond.map (fun a ↦ a.relabel g)⟩ := rfl

/-- The finite set of variables occurring in `p`. -/
def varFinset [DecidableEq α] (p : ConditionalPair L α) : Finset α :=
  p.lhs.varFinset ∪ p.rhs.varFinset ∪ p.cond.foldr (fun a s ↦ a.varFinset ∪ s) ∅

/-- Definitional expansion of `ConditionalPair.varFinset`. -/
@[simp]
theorem varFinset_def [DecidableEq α] (p : ConditionalPair L α) :
    p.varFinset =
      p.lhs.varFinset ∪ p.rhs.varFinset ∪ p.cond.foldr (fun a s ↦ a.varFinset ∪ s) ∅ := rfl

/-- Satisfaction of all conditions of `p` under substitution `σ` relative to `R`. -/
noncomputable def SatisfiesCond (R : EGTRS L α) (p : ConditionalPair L α)
    (σ : α → L.Term α) : Prop :=
  ∀ a ∈ p.cond, a.Satisfies R σ

/-- Definitional equation for `ConditionalPair.SatisfiesCond`. -/
theorem satisfiesCond_def (R : EGTRS L α) (p : ConditionalPair L α) :
    p.SatisfiesCond R = fun σ ↦ ∀ a ∈ p.cond, a.Satisfies R σ := rfl

/-- Characterization of `ConditionalPair.SatisfiesCond`. -/
@[simp]
theorem satisfiesCond_iff (R : EGTRS L α) (p : ConditionalPair L α) (σ : α → L.Term α) :
    p.SatisfiesCond R σ ↔ ∀ a ∈ p.cond, a.Satisfies R σ := Iff.rfl

/-- Parameterized `JoinRel r q`-joinability of a conditional pair `p` relative to an EGTRS `R`. -/
noncomputable def IsJoinableRel (R : EGTRS L α) (r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) : Prop :=
  ∀ σ : α → L.Term α, p.SatisfiesCond R σ → Relation.JoinRel r q (p.lhs.subst σ) (p.rhs.subst σ)

/-- Definitional equation for `ConditionalPair.IsJoinableRel`. -/
theorem isJoinableRel_def (R : EGTRS L α) (r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) :
    p.IsJoinableRel R r q =
      (∀ σ : α → L.Term α,
        p.SatisfiesCond R σ → Relation.JoinRel r q (p.lhs.subst σ) (p.rhs.subst σ)) := rfl

/-- Characterization of `ConditionalPair.IsJoinableRel`. -/
@[simp]
theorem isJoinableRel_iff (R : EGTRS L α) (r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) :
    p.IsJoinableRel R r q ↔
      ∀ σ : α → L.Term α,
        p.SatisfiesCond R σ → Relation.JoinRel r q (p.lhs.subst σ) (p.rhs.subst σ) :=
  Iff.rfl

/-- Feasibility of a conditional pair `p` relative to an EGTRS `R`: some substitution `σ` makes
all condition atoms hold. -/
noncomputable def IsFeasible (R : EGTRS L α) (p : ConditionalPair L α) : Prop :=
  ∃ σ : α → L.Term α, p.SatisfiesCond R σ

/-- Definitional equation for `ConditionalPair.IsFeasible`. -/
theorem isFeasible_def (R : EGTRS L α) (p : ConditionalPair L α) :
    p.IsFeasible R = (∃ σ : α → L.Term α, p.SatisfiesCond R σ) := rfl

/-- Characterization of `ConditionalPair.IsFeasible`. -/
@[simp]
theorem isFeasible_iff (R : EGTRS L α) (p : ConditionalPair L α) :
    p.IsFeasible R ↔ ∃ σ : α → L.Term α, p.SatisfiesCond R σ := Iff.rfl

/-- Infeasibility of a conditional pair `p` relative to an EGTRS `R`. -/
noncomputable def IsInfeasible (R : EGTRS L α) (p : ConditionalPair L α) : Prop :=
  ¬ p.IsFeasible R

/-- Definitional equation for `ConditionalPair.IsInfeasible`. -/
theorem isInfeasible_def (R : EGTRS L α) (p : ConditionalPair L α) :
    p.IsInfeasible R = ¬ p.IsFeasible R := rfl

/-- Characterization of `ConditionalPair.IsInfeasible`. -/
@[simp]
theorem isInfeasible_iff (R : EGTRS L α) (p : ConditionalPair L α) :
    p.IsInfeasible R ↔ ¬ p.IsFeasible R := Iff.rfl

/-- Monotonicity of `ConditionalPair.IsJoinableRel` in both reduction relations. -/
theorem IsJoinableRel.mono {R : EGTRS L α} {r r' q q' : L.Term α → L.Term α → Prop}
    (hr : r ≤ r') (hq : q ≤ q') {p : ConditionalPair L α} (h : p.IsJoinableRel R r q) :
    p.IsJoinableRel R r' q' :=
  fun σ hσ ↦ Relation.joinRel_mono hr hq (h σ hσ)

/-- Every trivial conditional pair is `JoinRel r q`-joinable whenever `r` and `q` are reflexive. -/
theorem isJoinableRel_of_isTrivial {R : EGTRS L α} {r q : L.Term α → L.Term α → Prop}
    [Std.Refl r] [Std.Refl q] {p : ConditionalPair L α} (htriv : p.IsTrivial) :
    p.IsJoinableRel R r q := by
  intro σ _
  rw [htriv]
  exact ⟨p.rhs.subst σ, Std.Refl.refl _, Std.Refl.refl _⟩

/-- Every infeasible conditional pair is vacuously `JoinRel r q`-joinable for any `r` and `q`. -/
theorem isJoinableRel_of_isInfeasible {R : EGTRS L α} {r q : L.Term α → L.Term α → Prop}
    {p : ConditionalPair L α} (hinf : p.IsInfeasible R) :
    p.IsJoinableRel R r q :=
  fun σ hσ ↦ False.elim (hinf ⟨σ, hσ⟩)

end ConditionalPair

end ConditionalPairSection

/-! ### Conditional variable pairs (CVPs) and logic-based conditional critical pairs (LCCPs) -/

section CVPAndLCCPSection

/-- CVP atom builder for `→_{R^{RM}}` (`EGTRSRel.base R.rewRel`). -/
def EGTRS.cvpRewRel {L : Language.{u, v}} {α : Type w} (R : EGTRS L α)
    (s t : L.Term α) : CondAtom L α :=
  CondAtom.fo ⟨2, EGTRSRel.base R.rewRel, ![s.toEGTRS, t.toEGTRS]⟩

/-- Definitional expansion of `EGTRS.cvpRewRel`. -/
@[simp]
theorem EGTRS.cvpRewRel_def {L : Language.{u, v}} {α : Type w} (R : EGTRS L α)
    (s t : L.Term α) :
    R.cvpRewRel s t = CondAtom.fo ⟨2, EGTRSRel.base R.rewRel, ![s.toEGTRS, t.toEGTRS]⟩ := rfl

/-- CVP atom builder for `→_{R^{RM}, E}` (`EGTRSRel.rewPS`). -/
def EGTRS.cvpRewPSRel {L : Language.{u, v}} {α : Type w}
    (s t : L.Term α) : CondAtom L α :=
  CondAtom.fo ⟨2, EGTRSRel.rewPS, ![s.toEGTRS, t.toEGTRS]⟩

/-- Definitional expansion of `EGTRS.cvpRewPSRel`. -/
@[simp]
theorem EGTRS.cvpRewPSRel_def {L : Language.{u, v}} {α : Type w} (s t : L.Term α) :
    EGTRS.cvpRewPSRel s t = CondAtom.fo ⟨2, EGTRSRel.rewPS, ![s.toEGTRS, t.toEGTRS]⟩ := rfl

/-- CVP atom builder for oriented-equation rewriting `→_{E↔}`. -/
def cvpOrientedEqRel {L : Language.{u, v}} {α : Type w}
    (s t : L.Term α) : CondAtom L α :=
  CondAtom.orientedEq s t

/-- Definitional expansion of `cvpOrientedEqRel`. -/
@[simp]
theorem cvpOrientedEqRel_def {L : Language.{u, v}} {α : Type w} (s t : L.Term α) :
    cvpOrientedEqRel s t = CondAtom.orientedEq s t := rfl

/-- Parametric Conditional Variable Pair `CVP_⋈(r, x, p, x')` associated with rule `r : s → t ⇐ c`,
active variable occurrence `p ∈ Pos^μ_x(s)`, fresh variable `x'`, binary relation atom builder
`rel`, and rule-condition lifting map `condLift`. -/
def RewriteRule.cvp {L : Language.{u, v}} {α : Type w} (r : RewriteRule L α)
    (rel : L.Term α → L.Term α → CondAtom L α)
    (condLift : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (x x' : α) (p : TermPos) : ConditionalPair L α :=
  ⟨r.lhs.replaceAt p (Term.var x'), r.rhs,
    rel (Term.var x) (Term.var x') :: r.cond.map (fun a ↦ CondAtom.fo (condLift a))⟩

/-- Definitional expansion of `RewriteRule.cvp`. -/
@[simp]
theorem RewriteRule.cvp_def {L : Language.{u, v}} {α : Type w} (r : RewriteRule L α)
    (rel : L.Term α → L.Term α → CondAtom L α)
    (condLift : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (x x' : α) (p : TermPos) :
    r.cvp rel condLift x x' p =
      ⟨r.lhs.replaceAt p (Term.var x'), r.rhs,
        rel (Term.var x) (Term.var x') :: r.cond.map (fun a ↦ CondAtom.fo (condLift a))⟩ :=
  rfl

/-- Set of all parametric Conditional Variable Pairs `CVP(U, ⋈)` induced by a rule set `U` under
replacement map `μ`, relation builder `rel`, and condition lift `condLift`. -/
def cvpSet {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (μ : ReplacementMap L) (U : Set (RewriteRule L α))
    (rel : L.Term α → L.Term α → CondAtom L α)
    (condLift : RelAtom L α → RelAtom (EGTRSLanguage L) α) : Set (ConditionalPair L α) :=
  {π | ∃ r ∈ U, ∃ x ∈ r.lhs.activeVars μ, ∃ p ∈ r.lhs.activePositions μ,
    r.lhs.subtermAt p = some (Term.var x) ∧ ∃ x' : α, x' ∉ r.varFinset ∧
      π = r.cvp rel condLift x x' p}

/-- Definitional equation for `cvpSet`. -/
theorem cvpSet_def {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (μ : ReplacementMap L) (U : Set (RewriteRule L α))
    (rel : L.Term α → L.Term α → CondAtom L α)
    (condLift : RelAtom L α → RelAtom (EGTRSLanguage L) α) :
    cvpSet μ U rel condLift =
      {π | ∃ r ∈ U, ∃ x ∈ r.lhs.activeVars μ, ∃ p ∈ r.lhs.activePositions μ,
        r.lhs.subtermAt p = some (Term.var x) ∧ ∃ x' : α, x' ∉ r.varFinset ∧
          π = r.cvp rel condLift x x' p} :=
  rfl

/-- Membership characterization for `cvpSet`. -/
@[simp]
theorem mem_cvpSet_iff {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (μ : ReplacementMap L) (U : Set (RewriteRule L α))
    (rel : L.Term α → L.Term α → CondAtom L α)
    (condLift : RelAtom L α → RelAtom (EGTRSLanguage L) α) (π : ConditionalPair L α) :
    π ∈ cvpSet μ U rel condLift ↔
      ∃ r ∈ U, ∃ x ∈ r.lhs.activeVars μ, ∃ p ∈ r.lhs.activePositions μ,
        r.lhs.subtermAt p = some (Term.var x) ∧ ∃ x' : α, x' ∉ r.varFinset ∧
          π = r.cvp rel condLift x x' p :=
  Iff.rfl

/-- Exact semantic characterization of `SatisfiesCond` for a `CVP` instantiated with
`R.cvpRewRel` (`→_{R^{RM}}`) and condition lift `RelAtom.toRM R`. -/
theorem satisfiesCond_cvp_rewRM_iff {L : Language.{u, v}} {α : Type w} (R : EGTRS L α)
    (r : RewriteRule L α) (x x' : α) (p : TermPos) (σ : α → L.Term α) :
    (r.cvp R.cvpRewRel (RelAtom.toRM R) x x' p).SatisfiesCond R σ ↔
      R.RewRM (σ x) (σ x') ∧
        ∀ a ∈ r.cond, HornDerives R.crTheoryClauses (((a.subst σ).toRM R).relabel Sum.inl) := by
  simp only [ConditionalPair.satisfiesCond_iff, RewriteRule.cvp_def, List.mem_cons,
    List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    EGTRS.cvpRewRel_def, CondAtom.satisfies_fo_rewRel_iff, CondAtom.satisfies_fo_toRM_iff]
  exact Iff.rfl

/-- Exact semantic characterization of `SatisfiesCond` for a `CVP` instantiated with
`EGTRS.cvpRewPSRel` (`→_{R^{RM}, E}`) and condition lift `RelAtom.toRM R`. -/
theorem satisfiesCond_cvp_rewRMPS_iff {L : Language.{u, v}} {α : Type w} (R : EGTRS L α)
    (r : RewriteRule L α) (x x' : α) (p : TermPos) (σ : α → L.Term α) :
    (r.cvp EGTRS.cvpRewPSRel (RelAtom.toRM R) x x' p).SatisfiesCond R σ ↔
      R.RewRMPS (σ x) (σ x') ∧
        ∀ a ∈ r.cond, HornDerives R.crTheoryClauses (((a.subst σ).toRM R).relabel Sum.inl) := by
  simp only [ConditionalPair.satisfiesCond_iff, RewriteRule.cvp_def, List.mem_cons,
    List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    EGTRS.cvpRewPSRel_def, CondAtom.satisfies_fo_rewPS_iff, CondAtom.satisfies_fo_toRM_iff]
  exact Iff.rfl

/-- Exact semantic characterization of `SatisfiesCond` for a `CVP` instantiated with
`cvpOrientedEqRel` (`→_{E↔}`) and condition lift `RelAtom.toRM R`. -/
theorem satisfiesCond_cvp_rewOrientedEq_iff {L : Language.{u, v}} {α : Type w} (R : EGTRS L α)
    (r : RewriteRule L α) (x x' : α) (p : TermPos) (σ : α → L.Term α) :
    (r.cvp cvpOrientedEqRel (RelAtom.toRM R) x x' p).SatisfiesCond R σ ↔
      R.RewOrientedEq (σ x) (σ x') ∧
        ∀ a ∈ r.cond, HornDerives R.crTheoryClauses (((a.subst σ).toRM R).relabel Sum.inl) := by
  simp only [ConditionalPair.satisfiesCond_iff, RewriteRule.cvp_def, List.mem_cons,
    List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    cvpOrientedEqRel_def, CondAtom.satisfies_orientedEq_iff, CondAtom.satisfies_fo_toRM_iff]
  exact Iff.rfl

/-- Logic-based Conditional Critical Pair `LCCP(r₁, p, r₂)` of two rules `r₁ : s → t ⇐ c₁` and
`r₂ : u → v ⇐ c₂` at position `p` with equality predicate `eqRel` and rule condition lifts
`lift₁`, `lift₂`. -/
def RewriteRule.lccp {L : Language.{u, v}} {α : Type w} (r₁ r₂ : RewriteRule L α)
    (eqRel : L.Relations 2) (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (p : TermPos) (sub : L.Term α) : ConditionalPair L α :=
  ⟨r₁.lhs.replaceAt p r₂.rhs, r₁.rhs,
    CondAtom.fo ⟨2, EGTRSRel.base eqRel, ![sub.toEGTRS, r₂.lhs.toEGTRS]⟩ ::
      (r₁.cond.map (fun a ↦ CondAtom.fo (lift₁ a)) ++
        r₂.cond.map (fun a ↦ CondAtom.fo (lift₂ a)))⟩

/-- Definitional expansion of `RewriteRule.lccp`. -/
@[simp]
theorem RewriteRule.lccp_def {L : Language.{u, v}} {α : Type w} (r₁ r₂ : RewriteRule L α)
    (eqRel : L.Relations 2) (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (p : TermPos) (sub : L.Term α) :
    r₁.lccp r₂ eqRel lift₁ lift₂ p sub =
      ⟨r₁.lhs.replaceAt p r₂.rhs, r₁.rhs,
        CondAtom.fo ⟨2, EGTRSRel.base eqRel, ![sub.toEGTRS, r₂.lhs.toEGTRS]⟩ ::
          (r₁.cond.map (fun a ↦ CondAtom.fo (lift₁ a)) ++
            r₂.cond.map (fun a ↦ CondAtom.fo (lift₂ a)))⟩ :=
  rfl

/-- Two rewrite rules are variable-disjoint when their variable finite sets are disjoint. -/
def RewriteRule.VarDisjoint {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (r₁ r₂ : RewriteRule L α) : Prop :=
  _root_.Disjoint r₁.varFinset r₂.varFinset

/-- Definitional equation for `RewriteRule.VarDisjoint`. -/
theorem RewriteRule.varDisjoint_def {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (r₁ r₂ : RewriteRule L α) :
    r₁.VarDisjoint r₂ = _root_.Disjoint r₁.varFinset r₂.varFinset := rfl

/-- Characterization of `RewriteRule.VarDisjoint`. -/
@[simp]
theorem RewriteRule.varDisjoint_iff {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (r₁ r₂ : RewriteRule L α) :
    r₁.VarDisjoint r₂ ↔ _root_.Disjoint r₁.varFinset r₂.varFinset := Iff.rfl

/-- Two rewrite rules are variable-renamed variants along a bijection `e : α ≃ α`. -/
def RewriteRule.IsRenamingOf {L : Language.{u, v}} {α : Type w}
    (r₁ r₂ : RewriteRule L α) (e : α ≃ α) : Prop :=
  r₂ = ⟨r₁.lhs.relabel e, r₁.rhs.relabel e, r₁.cond.map (fun a ↦ a.relabel e)⟩

/-- Definitional equation for `RewriteRule.IsRenamingOf`. -/
theorem RewriteRule.isRenamingOf_def {L : Language.{u, v}} {α : Type w}
    (r₁ r₂ : RewriteRule L α) (e : α ≃ α) :
    r₁.IsRenamingOf r₂ e =
      (r₂ = ⟨r₁.lhs.relabel e, r₁.rhs.relabel e, r₁.cond.map (fun a ↦ a.relabel e)⟩) := rfl

/-- Characterization of `RewriteRule.IsRenamingOf`. -/
@[simp]
theorem RewriteRule.isRenamingOf_iff {L : Language.{u, v}} {α : Type w}
    (r₁ r₂ : RewriteRule L α) (e : α ≃ α) :
    r₁.IsRenamingOf r₂ e ↔
      r₂ = ⟨r₁.lhs.relabel e, r₁.rhs.relabel e, r₁.cond.map (fun a ↦ a.relabel e)⟩ :=
  Iff.rfl

/-- Set of all Logic-Based Conditional Critical Pairs `LCCP(U, V)` between rule sets `U` and `V`
over replacement map `μ`, equality predicate `eqRel`, and condition lifts `lift₁`, `lift₂`. -/
def lccpSet {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (μ : ReplacementMap L) (eqRel : L.Relations 2)
    (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (U V : Set (RewriteRule L α)) : Set (ConditionalPair L α) :=
  {π | ∃ r₁ r₁' r₂ : RewriteRule L α, ∃ e₁ e₂ : α ≃ α,
    r₁ ∈ U ∧ r₂ ∈ V ∧ r₁.IsRenamingOf r₁' e₁ ∧
      ∃ r₂' : RewriteRule L α, r₂.IsRenamingOf r₂' e₂ ∧ r₁'.VarDisjoint r₂' ∧
        ∃ p ∈ r₁'.lhs.activeNonVarPositions μ, ∃ sub : L.Term α,
          r₁'.lhs.subtermAt p = some sub ∧ π = r₁'.lccp r₂' eqRel lift₁ lift₂ p sub}

/-- Definitional equation for `lccpSet`. -/
theorem lccpSet_def {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (μ : ReplacementMap L) (eqRel : L.Relations 2)
    (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (U V : Set (RewriteRule L α)) :
    lccpSet μ eqRel lift₁ lift₂ U V =
      {π | ∃ r₁ r₁' r₂ : RewriteRule L α, ∃ e₁ e₂ : α ≃ α,
        r₁ ∈ U ∧ r₂ ∈ V ∧ r₁.IsRenamingOf r₁' e₁ ∧
          ∃ r₂' : RewriteRule L α, r₂.IsRenamingOf r₂' e₂ ∧ r₁'.VarDisjoint r₂' ∧
            ∃ p ∈ r₁'.lhs.activeNonVarPositions μ, ∃ sub : L.Term α,
              r₁'.lhs.subtermAt p = some sub ∧ π = r₁'.lccp r₂' eqRel lift₁ lift₂ p sub} := rfl

/-- Membership characterization for `lccpSet`. -/
@[simp]
theorem mem_lccpSet_iff {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (μ : ReplacementMap L) (eqRel : L.Relations 2)
    (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (U V : Set (RewriteRule L α)) (π : ConditionalPair L α) :
    π ∈ lccpSet μ eqRel lift₁ lift₂ U V ↔
      ∃ r₁ r₁' r₂ : RewriteRule L α, ∃ e₁ e₂ : α ≃ α,
        r₁ ∈ U ∧ r₂ ∈ V ∧ r₁.IsRenamingOf r₁' e₁ ∧
          ∃ r₂' : RewriteRule L α, r₂.IsRenamingOf r₂' e₂ ∧ r₁'.VarDisjoint r₂' ∧
            ∃ p ∈ r₁'.lhs.activeNonVarPositions μ, ∃ sub : L.Term α,
              r₁'.lhs.subtermAt p = some sub ∧ π = r₁'.lccp r₂' eqRel lift₁ lift₂ p sub :=
  Iff.rfl

/-- Exact semantic characterization of `SatisfiesCond` for a Logic-Based Conditional Critical Pair
`r₁.lccp r₂ R.eqRel lift₁ lift₂ p sub`. -/
theorem satisfiesCond_lccp_iff {L : Language.{u, v}} {α : Type w} (R : EGTRS L α)
    (r₁ r₂ : RewriteRule L α) (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (p : TermPos) (sub : L.Term α) (σ : α → L.Term α) :
    (r₁.lccp r₂ R.eqRel lift₁ lift₂ p sub).SatisfiesCond R σ ↔
      HornDerives R.crTheoryClauses
        ⟨2, EGTRSRel.base R.eqRel,
          ![(sub.subst σ).toEGTRS.relabel Sum.inl, (r₂.lhs.subst σ).toEGTRS.relabel Sum.inl]⟩ ∧
      (∀ a ∈ r₁.cond, (CondAtom.fo (lift₁ a)).Satisfies R σ) ∧
      (∀ a ∈ r₂.cond, (CondAtom.fo (lift₂ a)).Satisfies R σ) := by
  simp only [ConditionalPair.satisfiesCond_iff, RewriteRule.lccp_def, List.mem_cons,
    List.mem_append, List.mem_map, forall_eq_or_imp, CondAtom.satisfies_fo_iff,
    RelAtom.subst_def, RelAtom.relabel_def]
  constructor
  · rintro ⟨heq, hrest⟩
    have hargs :
        (fun i : Fin 2 ↦
          ((![sub.toEGTRS, r₂.lhs.toEGTRS] i).subst (fun x ↦ (σ x).toEGTRS)).relabel
            (Sum.inl : α → α ⊕ ℕ)) =
        ![(sub.subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ),
          (r₂.lhs.subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)] :=
      CondAtom.fin2_pair_eq _ _ (by simp [Term.toEGTRS_subst]) (by simp [Term.toEGTRS_subst])
    rw [hargs] at heq
    exact ⟨heq,
      fun a ha ↦ hrest _ (Or.inl ⟨a, ha, rfl⟩),
      fun a ha ↦ hrest _ (Or.inr ⟨a, ha, rfl⟩)⟩
  · rintro ⟨heq, h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hargs :
          (fun i : Fin 2 ↦
            ((![sub.toEGTRS, r₂.lhs.toEGTRS] i).subst (fun x ↦ (σ x).toEGTRS)).relabel
              (Sum.inl : α → α ⊕ ℕ)) =
          ![(sub.subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ),
            (r₂.lhs.subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)] :=
        CondAtom.fin2_pair_eq _ _ (by simp [Term.toEGTRS_subst]) (by simp [Term.toEGTRS_subst])
      rw [hargs]
      exact heq
    · rintro b (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact h1 a ha
      · exact h2 a ha

private lemma exists_perm_avoiding_list {α : Type w} [Infinite α]
    (l : List α) (hl : l.Nodup) (avoid : Finset α) :
    ∃ e : α ≃ α, ∀ x ∈ l, e x ∉ avoid := by
  classical
  induction l with
  | nil => exact ⟨_root_.Equiv.refl α, fun _ h ↦ nomatch h⟩
  | cons a l' ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨e', he'⟩ := ih hl.2
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (avoid ∪ l'.toFinset.image e' ∪ {e' a})
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, List.mem_toFinset,
      not_or] at hz
    refine ⟨e'.trans (_root_.Equiv.swap (e' a) z), ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [_root_.Equiv.trans_apply, _root_.Equiv.swap_apply_left, hz.1.1]
    · have hne1 : e' x ≠ e' a := fun h ↦ hl.1 (e'.injective h ▸ hx)
      have hne2 : e' x ≠ z := fun h ↦ hz.1.2 ⟨x, hx, h⟩
      simp [_root_.Equiv.trans_apply, _root_.Equiv.swap_apply_of_ne_of_ne hne1 hne2, he' x hx]

private lemma varFinset_term_relabel_subset {L : Language.{u, v}} {α β : Type*}
    [DecidableEq α] [DecidableEq β] (t : L.Term α) (g : α → β) :
    (t.relabel g).varFinset ⊆ t.varFinset.image g := by
  induction t with
  | var x => simp [Term.relabel, Term.varFinset]
  | func f ts ih =>
    intro y hy
    simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hy ⊢
    obtain ⟨i, hi⟩ := hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (ih i hi)
    exact ⟨x, ⟨i, hx⟩, rfl⟩

private lemma varFinset_cond_relabel_subset {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] (cs : List (RelAtom L α)) (e : α ≃ α) :
    ((cs.map (fun a : RelAtom L α ↦ a.relabel e)).foldr
      (fun (a : RelAtom L α) (s : Finset α) ↦ a.varFinset ∪ s) ∅) ⊆
      (cs.foldr (fun (a : RelAtom L α) (s : Finset α) ↦ a.varFinset ∪ s) ∅).image e := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    intro y hy
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, Finset.mem_image] at hy ⊢
    rcases hy with hy | hy
    · simp only [RelAtom.varFinset_def, RelAtom.relabel_arity, RelAtom.relabel_args,
        Finset.mem_biUnion] at hy
      obtain ⟨i, hi⟩ := hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (varFinset_term_relabel_subset (a.args i) e hi.2)
      refine ⟨x, Or.inl ?_, rfl⟩
      simp only [RelAtom.varFinset_def, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (ih hy)
      exact ⟨x, Or.inr hx, rfl⟩

private lemma varFinset_rule_relabel_subset {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] (r : RewriteRule L α) (e : α ≃ α) :
    (⟨r.lhs.relabel e, r.rhs.relabel e, r.cond.map (fun a ↦ a.relabel e)⟩ :
      RewriteRule L α).varFinset ⊆ r.varFinset.image e := by
  intro y hy
  simp only [RewriteRule.varFinset_def, Finset.mem_union, Finset.mem_image] at hy ⊢
  rcases hy with (hy | hy) | hy
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (varFinset_term_relabel_subset r.lhs e hy)
    exact ⟨x, Or.inl (Or.inl hx), rfl⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (varFinset_term_relabel_subset r.rhs e hy)
    exact ⟨x, Or.inl (Or.inr hx), rfl⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (varFinset_cond_relabel_subset r.cond e hy)
    exact ⟨x, Or.inr hx, rfl⟩

private lemma subtermAt_relabel {L : Language.{u, v}} {α β : Type*}
    (t : L.Term α) (g : α → β) (p : TermPos) :
    (t.relabel g).subtermAt p = (t.subtermAt p).map (Term.relabel g) := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil => rfl
    | cons i p' => simp [Term.relabel]
  | func f ts ih =>
    cases p with
    | nil => rfl
    | cons i p' =>
      simp only [Term.relabel, Term.subtermAt_func_cons]
      split
      · exact ih _ _
      · rfl

private lemma mem_activePositions_relabel {L : Language.{u, v}} {α β : Type*}
    (μ : ReplacementMap L) (t : L.Term α) (g : α → β) (p : TermPos) :
    p ∈ (t.relabel g).activePositions μ ↔ p ∈ t.activePositions μ := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil => simp [Term.relabel]
    | cons i p' =>
      simp only [Term.relabel, Term.not_cons_mem_activePositions_var]
  | func f ts ih =>
    cases p with
    | nil => simp [Term.relabel]
    | cons i p' =>
      simp only [Term.relabel, Term.cons_mem_activePositions_func, ih]

/-- When `α` is infinite, every rewrite rule `r` admits a fresh variable `x' ∉ r.varFinset`. -/
theorem exists_fresh_var_of_infinite {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    [Infinite α] (r : RewriteRule L α) : ∃ x' : α, x' ∉ r.varFinset :=
  Infinite.exists_notMem_finset r.varFinset

/-- When `α` is infinite, every pair of rewrite rules `r₁, r₂` admits bijective variable renamings
making them variable-disjoint. -/
theorem exists_renamings_varDisjoint_of_infinite {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α] (r₁ r₂ : RewriteRule L α) :
    ∃ (e₁ e₂ : α ≃ α) (r₁' r₂' : RewriteRule L α),
      r₁.IsRenamingOf r₁' e₁ ∧ r₂.IsRenamingOf r₂' e₂ ∧ r₁'.VarDisjoint r₂' := by
  obtain ⟨e₂, he₂⟩ :=
    exists_perm_avoiding_list r₂.varFinset.toList r₂.varFinset.nodup_toList r₁.varFinset
  let r₁' : RewriteRule L α :=
    ⟨r₁.lhs.relabel (_root_.Equiv.refl α), r₁.rhs.relabel (_root_.Equiv.refl α),
      r₁.cond.map (fun a : RelAtom L α ↦ a.relabel (_root_.Equiv.refl α))⟩
  let r₂' : RewriteRule L α :=
    ⟨r₂.lhs.relabel e₂, r₂.rhs.relabel e₂, r₂.cond.map (fun a : RelAtom L α ↦ a.relabel e₂)⟩
  refine ⟨_root_.Equiv.refl α, e₂, r₁', r₂', rfl, rfl, ?_⟩
  rw [RewriteRule.varDisjoint_iff, Finset.disjoint_left]
  intro y hy₁ hy₂
  have hy₁' : y ∈ r₁.varFinset := by
    have hsub := varFinset_rule_relabel_subset r₁ (_root_.Equiv.refl α) hy₁
    simpa using hsub
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (varFinset_rule_relabel_subset r₂ e₂ hy₂)
  exact he₂ x (Finset.mem_toList.mpr hx) hy₁'

/-- Non-vacuity of `cvpSet` over an infinite variable alphabet: every rule `r ∈ U` with an active
variable `x` at `p` yields a CVP in `cvpSet`. -/
theorem exists_mem_cvpSet_of_activeVar {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    [Infinite α] {μ : ReplacementMap L} {U : Set (RewriteRule L α)}
    (rel : L.Term α → L.Term α → CondAtom L α)
    (condLift : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    {r : RewriteRule L α} (hr : r ∈ U) {x : α} (hx : x ∈ r.lhs.activeVars μ)
    {p : TermPos} (hp : p ∈ r.lhs.activePositions μ) (hsub : r.lhs.subtermAt p =
      some (Term.var x)) :
    ∃ x' : α, x' ∉ r.varFinset ∧ r.cvp rel condLift x x' p ∈ cvpSet μ U rel condLift := by
  obtain ⟨x', hx'⟩ := exists_fresh_var_of_infinite r
  exact ⟨x', hx', r, hr, x, hx, p, hp, hsub, x', hx', rfl⟩

/-- Non-vacuity of `lccpSet` over an infinite variable alphabet: every overlap `(r₁, p, r₂)` with
`r₁ ∈ U`, `r₂ ∈ V`, and `p ∈ r₁.lhs.activeNonVarPositions μ` yields a corresponding renamed LCCP
in `lccpSet`. -/
theorem exists_mem_lccpSet_of_activeNonVarPosition {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α] {μ : ReplacementMap L}
    {eqRel : L.Relations 2} {lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α}
    {U V : Set (RewriteRule L α)} {r₁ r₂ : RewriteRule L α} (hr₁ : r₁ ∈ U) (hr₂ : r₂ ∈ V)
    {p : TermPos} (hp : p ∈ r₁.lhs.activeNonVarPositions μ) :
    ∃ π ∈ lccpSet μ eqRel lift₁ lift₂ U V,
      ∃ (e₁ e₂ : α ≃ α) (r₁' r₂' : RewriteRule L α) (sub : L.Term α),
        r₁.IsRenamingOf r₁' e₁ ∧ r₂.IsRenamingOf r₂' e₂ ∧ r₁'.VarDisjoint r₂' ∧
          r₁'.lhs.subtermAt p = some sub ∧ π = r₁'.lccp r₂' eqRel lift₁ lift₂ p sub := by
  obtain ⟨e₁, e₂, r₁', r₂', hren₁, hren₂, hdisj⟩ :=
    exists_renamings_varDisjoint_of_infinite r₁ r₂
  rw [Term.mem_activeNonVarPositions_iff] at hp
  obtain ⟨hp_act, k, f, ts, hsub⟩ := hp
  have hp' : p ∈ r₁'.lhs.activeNonVarPositions μ := by
    rw [hren₁, Term.mem_activeNonVarPositions_iff]
    refine ⟨(mem_activePositions_relabel μ r₁.lhs e₁ p).mpr hp_act, k, f,
      fun i ↦ (ts i).relabel e₁, ?_⟩
    rw [subtermAt_relabel, hsub]
    rfl
  obtain ⟨_, k', f', ts', hsub'⟩ := (Term.mem_activeNonVarPositions_iff _ _ _).mp hp'
  exact ⟨r₁'.lccp r₂' eqRel lift₁ lift₂ p (Term.func f' ts'),
    ⟨r₁, r₁', r₂, e₁, e₂, hr₁, hr₂, hren₁, r₂', hren₂, hdisj, p, hp', Term.func f' ts', hsub',
      rfl⟩,
    e₁, e₂, r₁', r₂', Term.func f' ts', hren₁, hren₂, hdisj, hsub', rfl⟩

/-- An overlap `(r₁, p, r₂)` is a root overlap when `p = []`. -/
def IsRootOverlap (p : TermPos) : Prop := p = []

/-- Definitional equation for `IsRootOverlap`. -/
theorem isRootOverlap_def : (IsRootOverlap : TermPos → Prop) = fun p ↦ p = [] := rfl

/-- Characterization of `IsRootOverlap`. -/
@[simp]
theorem isRootOverlap_iff (p : TermPos) : IsRootOverlap p ↔ p = [] := Iff.rfl

/-- An overlap `(r₁, r₂, p)` is improper when `r₁` and `r₂` are variable-renaming variants of the
same rule and `p = []`. -/
def IsImproperOverlap {L : Language.{u, v}} {α : Type w} (r₁ r₂ : RewriteRule L α)
    (p : TermPos) : Prop :=
  (∃ r : RewriteRule L α, ∃ e₁ e₂ : α ≃ α, r.IsRenamingOf r₁ e₁ ∧ r.IsRenamingOf r₂ e₂) ∧
    p = []

/-- Definitional equation for `IsImproperOverlap`. -/
theorem isImproperOverlap_def {L : Language.{u, v}} {α : Type w} :
    (IsImproperOverlap : RewriteRule L α → RewriteRule L α → TermPos → Prop) =
      fun r₁ r₂ p ↦
        (∃ r : RewriteRule L α, ∃ e₁ e₂ : α ≃ α, r.IsRenamingOf r₁ e₁ ∧ r.IsRenamingOf r₂ e₂) ∧
          p = [] := rfl

/-- Characterization of `IsImproperOverlap`. -/
@[simp]
theorem isImproperOverlap_iff {L : Language.{u, v}} {α : Type w} (r₁ r₂ : RewriteRule L α)
    (p : TermPos) :
    IsImproperOverlap r₁ r₂ p ↔
      (∃ r : RewriteRule L α, ∃ e₁ e₂ : α ≃ α, r.IsRenamingOf r₁ e₁ ∧ r.IsRenamingOf r₂ e₂) ∧
        p = [] :=
  Iff.rfl

/-- Every improper overlap is a root overlap. -/
theorem IsImproperOverlap.isRootOverlap {L : Language.{u, v}} {α : Type w}
    {r₁ r₂ : RewriteRule L α} {p : TermPos} (h : IsImproperOverlap r₁ r₂ p) :
    IsRootOverlap p :=
  h.2

end CVPAndLCCPSection

/-! ### Non-vacuity witnesses for conditional pairs, CVPs, and LCCPs -/

section Witnesses

@[reducible]
private def pairWitnessFunc : ℕ → Type
  | 0 => Fin 2
  | 1 => PUnit
  | _ => PEmpty

@[reducible]
private def pairWitnessRel : ℕ → Type
  | 2 => Fin 3
  | _ => PEmpty

@[reducible]
private def pairWitnessLang : Language.{0, 0} :=
  { Functions := pairWitnessFunc, Relations := pairWitnessRel }

@[reducible]
private def pairWitnessRelMap : ∀ {n : ℕ}, EGTRSRel pairWitnessLang n → (Fin n → Fin 2) → Prop
  | 2, EGTRSRel.base r, xs => if r.val = 0 then xs 0 = xs 1 else False
  | _, _, _ => False

private lemma pairWitnessRelMap_base2 (r : Fin 3) (xs : Fin 2 → Fin 2) :
    pairWitnessRelMap (EGTRSRel.base r) xs = (if r.val = 0 then xs 0 = xs 1 else False) := rfl

private def pairWitnessFunMap : ∀ {n : ℕ}, pairWitnessFunc n → (Fin n → Fin 2) → Fin 2
  | 0, r, _ => r
  | 1, PUnit.unit, xs => xs 0
  | _ + 2, f, _ => PEmpty.elim (by exact f : PEmpty)

private instance instPairWitnessStruct : (EGTRSLanguage pairWitnessLang).Structure (Fin 2) where
  funMap := pairWitnessFunMap
  RelMap := pairWitnessRelMap

private lemma pairWitness_prop_realize (v : ℕ ⊕ ℕ → Fin 2)
    {k : ℕ} (f : pairWitnessFunc k) (i : Fin k)
    (hprem : (EGTRS.rel2Atom (L' := EGTRSLanguage pairWitnessLang)
      (EGTRSRel.base (k := 2) (0 : Fin 3)) (EGTRS.fvar i.1) (EGTRS.fvar k)).Realize v) :
    (EGTRS.propClause (L' := EGTRSLanguage pairWitnessLang) (α := ℕ)
      (EGTRSRel.base (k := 2) (0 : Fin 3)) f i).head.Realize v := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k' =>
    cases k' with
    | zero =>
      have hi : i = (0 : Fin 1) := Fin.ext (by omega)
      subst hi
      cases f
      simp only [EGTRS.rel2Atom_def, EGTRS.fvar_def, RelAtom.realize_def] at hprem
      simp only [EGTRS.propClause_def, EGTRS.rel2Atom_def, EGTRS.fvar_def, RelAtom.realize_def]
      change (v (Sum.inr 0) : Fin 2) = v (Sum.inr 1)
      simpa [Structure.RelMap, pairWitnessRelMap_base2] using hprem
    | succ _ => exact PEmpty.elim f

private def pairWitnessIsEqRel : ∀ {k : ℕ}, EGTRSRel pairWitnessLang k → Prop
  | 2, EGTRSRel.base r => r = (0 : Fin 3)
  | _, _ => False

private lemma pairWitness_fin2_eq {β : Sort*} (f g : Fin 2 → β)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext fun i ↦ match i with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
    | ⟨_ + 2, h⟩ => absurd h (by omega)

/-- Non-vacuity and separation witness for `ConditionalPair`, `cvpSet`, `lccpSet`, and
infeasible conditional pairs: over a signature with constants `0, 1` and a unary symbol `f`, an
equational contradiction `0 = 1` in the condition yields an infeasible conditional pair that is
joinable despite having unequal peak terms, while a unary rule `f(x) → x` produces a nonempty
feasible CVP (satisfied via `R.RewRM`) and an improper LCCP. -/
theorem exists_conditionalPair_infeasible_and_cvp_lccp :
    ∃ (L : Language.{0, 0}) (R : EGTRS L ℕ) (pInf pCvp pLccp : ConditionalPair L ℕ),
      ¬ pInf.IsTrivial ∧
      pInf.IsInfeasible R ∧
      pInf.IsJoinableRel R (Relation.ReflTransGen R.RewMod) (Relation.ReflTransGen R.RewMod) ∧
      pCvp ∈ cvpSet R.μ R.rules R.cvpRewRel (RelAtom.toRM R) ∧
      pCvp.IsFeasible R ∧
      pLccp ∈ lccpSet R.μ R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) R.rules R.rules := by
  let c0 : pairWitnessLang.Term ℕ := Term.func (l := 0) (0 : Fin 2) finZeroElim
  let c1 : pairWitnessLang.Term ℕ := Term.func (l := 0) (1 : Fin 2) finZeroElim
  let fx : pairWitnessLang.Term ℕ := Term.func (l := 1) PUnit.unit ![Term.var 0]
  let f0 : pairWitnessLang.Term ℕ := Term.func (l := 1) PUnit.unit ![c0]
  let ruleF : RewriteRule pairWitnessLang ℕ := ⟨fx, Term.var 0, []⟩
  let R : EGTRS pairWitnessLang ℕ :=
    { eqRel := (0 : Fin 3)
      rewRel := (1 : Fin 3)
      rewsRel := (2 : Fin 3)
      distinguished_ne :=
        ⟨fun h ↦ absurd (congrArg Fin.val h) (by decide),
         fun h ↦ absurd (congrArg Fin.val h) (by decide),
         fun h ↦ absurd (congrArg Fin.val h) (by decide)⟩
      μ := ReplacementMap.top pairWitnessLang
      equations := ∅
      clauses := ∅
      clauses_head_ne := fun _ h ↦ nomatch h
      rules := {ruleF}
      rules_lhs_not_var := by rintro r rfl ⟨_, hx⟩; cases hx }
  let pInf : ConditionalPair pairWitnessLang ℕ :=
    ⟨c0, c1, [CondAtom.fo ⟨2, EGTRSRel.base (0 : Fin 3), ![c0.toEGTRS, c1.toEGTRS]⟩]⟩
  have hnotTriv : ¬ pInf.IsTrivial := by intro h; cases h
  have hinf : pInf.IsInfeasible R := by
    rintro ⟨σ, hσ⟩
    have hder := hσ (CondAtom.fo ⟨2, EGTRSRel.base (0 : Fin 3), ![c0.toEGTRS, c1.toEGTRS]⟩)
      (List.mem_singleton_self _)
    simp only [CondAtom.satisfies_fo_iff, RelAtom.subst_def, RelAtom.relabel_def] at hder
    have hderEq : HornDerives R.theoryEqClauses
        ⟨2, EGTRSRel.base R.eqRel,
          fun i ↦ ((![c0, c1] i).subst σ).toEGTRS.relabel Sum.inl⟩ := by
      have hsub : R.theoryEqClauses ⊆ R.crTheoryClauses := by
        intro c hc
        rw [EGTRS.theoryEqClauses_def] at hc
        rcases hc with hc | hc
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
        · exact Or.inl (Or.inr hc)
      have hclosed : ∀ c ∈ R.crTheoryClauses, pairWitnessIsEqRel c.head.rel →
          c ∈ R.theoryEqClauses ∧ ∀ b ∈ c.body, pairWitnessIsEqRel b.rel := by
        intro c hc hhead
        rcases hc with ((((hc | hc) | hc) | hc) | ⟨_, hcH, _⟩) | ⟨_, hcH, _⟩
        · refine ⟨Or.inl hc, ?_⟩
          rcases hc with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨_, he, _⟩, _⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
            rcases hcl with rfl | rfl | rfl <;> intro b hb
            · simp only [EGTRS.reflClause_def, List.not_mem_nil] at hb
            · simp only [EGTRS.symmClause_def, List.mem_singleton] at hb; subst hb; exact hhead
            · simp only [EGTRS.transClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl <;> exact hhead
          · intro b hb; simp only [EGTRS.propClause_def, List.mem_singleton] at hb
            subst hb; exact hhead
          · exact nomatch he
        · exfalso
          rcases hc with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨_, _, rfl⟩, rfl⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
            rcases hcl with rfl | rfl <;> exact R.distinguished_ne.2.1.symm hhead
          · exact R.distinguished_ne.1.symm hhead
          · exact R.distinguished_ne.1.symm hhead
        · exfalso
          rcases hc with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨_, _, rfl⟩, rfl⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
            rcases hcl with rfl | rfl <;> exact hhead
          · exact hhead
          · exact hhead
        · exfalso
          rcases hc with ((hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨_, _, rfl⟩, rfl⟩) | rfl
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
            rcases hcl with rfl | rfl <;> exact hhead
          · exact R.distinguished_ne.1.symm hhead
          · exact R.distinguished_ne.1.symm hhead
          · exact hhead
        · exact nomatch hcH
        · exact nomatch hcH
      have hargs :
          (fun i : Fin 2 ↦
            ((![c0.toEGTRS, c1.toEGTRS] i).subst (fun x ↦ (σ x).toEGTRS)).relabel
              (Sum.inl : ℕ → ℕ ⊕ ℕ)) =
          (fun i : Fin 2 ↦ ((![c0, c1] i).subst σ).toEGTRS.relabel (Sum.inl : ℕ → ℕ ⊕ ℕ)) := by
        refine pairWitness_fin2_eq _ _ ?_ ?_ <;> simp [Term.toEGTRS_subst]
      rw [hargs] at hder
      exact (hornDerives_iff_of_rel_closed pairWitnessIsEqRel hsub hclosed rfl).mp hder
    have hreal := hderEq.realize_of_forall_realize (M := Fin 2) (fun c hc v hv ↦ ?_) (fun _ ↦ 0)
    · rw [RelAtom.realize_def] at hreal
      change pairWitnessRelMap (EGTRSRel.base (k := 2) (0 : Fin 3))
        (fun i : Fin 2 ↦ (((![c0, c1] i).subst σ).toEGTRS.relabel Sum.inl).realize
          (fun _ ↦ (0 : Fin 2))) at hreal
      have h0 : (((c0.subst σ).toEGTRS.relabel (Sum.inl : ℕ → ℕ ⊕ ℕ)).realize
          (fun _ ↦ (0 : Fin 2))) = 0 := rfl
      have h1 : (((c1.subst σ).toEGTRS.relabel (Sum.inl : ℕ → ℕ ⊕ ℕ)).realize
          (fun _ ↦ (0 : Fin 2))) = 1 := rfl
      have hargs : (fun i : Fin 2 ↦ (((![c0, c1] i).subst σ).toEGTRS.relabel Sum.inl).realize
          (fun _ ↦ (0 : Fin 2))) = ![0, 1] :=
        pairWitness_fin2_eq _ _ h0 h1
      rw [hargs, pairWitnessRelMap_base2] at hreal
      exact absurd hreal (by decide)
    · rcases hc with hc | ⟨_, hcH, _⟩
      · rcases hc with (hcl | ⟨_, f, i, _, rfl⟩) | ⟨_, ⟨_, he, _⟩, _⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
          rcases hcl with rfl | rfl | rfl
          · change pairWitnessRelMap (EGTRSRel.base (k := 2) (0 : Fin 3))
              ![v (Sum.inr 0), v (Sum.inr 0)]
            rw [pairWitnessRelMap_base2]; simp
          · exact (hv _ (List.mem_singleton_self _)).symm
          · exact (hv _ (List.mem_cons.mpr (Or.inl rfl))).trans
              (hv _ (List.mem_cons.mpr (Or.inr (List.mem_singleton_self _))))
        · exact pairWitness_prop_realize v f i (hv _ (List.mem_singleton_self _))
        · exact nomatch he
      · exact nomatch hcH
  have hjoin :
      pInf.IsJoinableRel R (Relation.ReflTransGen R.RewMod) (Relation.ReflTransGen R.RewMod) :=
    ConditionalPair.isJoinableRel_of_isInfeasible hinf
  have hpos0 : ([0] : TermPos) ∈ ruleF.lhs.activePositions R.μ := by
    change ([0] : TermPos) ∈ (Term.func (l := 1) PUnit.unit ![Term.var 0]).activePositions
      (ReplacementMap.top pairWitnessLang)
    rw [Term.cons_mem_activePositions_func]
    refine ⟨Nat.zero_lt_one, trivial, ?_⟩
    exact Term.nil_mem_activePositions _ _
  have hvar0 : (0 : ℕ) ∈ ruleF.lhs.activeVars R.μ :=
    ⟨[0], ⟨hpos0, rfl⟩⟩
  have hcvp : ruleF.cvp R.cvpRewRel (RelAtom.toRM R) 0 1 [0] ∈
      cvpSet R.μ R.rules R.cvpRewRel (RelAtom.toRM R) := by
    refine ⟨ruleF, rfl, 0, hvar0, [0], hpos0, rfl, 1, ?_, rfl⟩
    simp [RewriteRule.varFinset_def, Term.varFinset, ruleF, fx]
  have hcvp_feas : (ruleF.cvp R.cvpRewRel (RelAtom.toRM R) 0 1 [0]).IsFeasible R := by
    let σ : ℕ → pairWitnessLang.Term ℕ := fun n ↦ if n = 0 then f0 else c0
    refine ⟨σ, ?_⟩
    rw [satisfiesCond_cvp_rewRM_iff]
    refine ⟨?_, fun _ h ↦ nomatch h⟩
    rw [EGTRS.rewRM_iff]
    let hc : HornClause (EGTRSLanguage pairWitnessLang) (ℕ ⊕ ℕ) :=
      EGTRS.ruleHornClause (EGTRSRel.base R.rewRel) (ruleF.toRM R)
    have hc_mem : hc ∈ R.crTheoryClauses := by
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
      exact Or.inr ⟨ruleF.toRM R, ⟨ruleF, rfl, rfl⟩, rfl⟩
    let τ : ℕ ⊕ ℕ → (EGTRSLanguage pairWitnessLang).Term (ℕ ⊕ ℕ)
      | Sum.inl 0 => c0.toEGTRS.relabel Sum.inl
      | _ => c0.toEGTRS.relabel Sum.inl
    have hstep := HornDerives.step hc_mem τ (fun _ ha ↦ nomatch ha)
    have hhead : hc.head.subst τ =
        ⟨2, EGTRSRel.base R.rewRel,
          ![(σ 0).toEGTRS.relabel Sum.inl, (σ 1).toEGTRS.relabel Sum.inl]⟩ := by
      simp only [hc, EGTRS.ruleHornClause_def, RewriteRule.toRM_def,
        RelAtom.subst_def, ruleF, fx]
      refine congrArg (RelAtom.mk (L := EGTRSLanguage pairWitnessLang) 2 (EGTRSRel.base R.rewRel))
        (pairWitness_fin2_eq _ _ ?_ ?_)
      · change Term.func (L := EGTRSLanguage pairWitnessLang) (l := 1) PUnit.unit
          (fun i ↦ ((![Term.var 0] i).toEGTRS.relabel Sum.inl).subst τ) =
            (f0.toEGTRS).relabel Sum.inl
        refine congrArg (Term.func (L := EGTRSLanguage pairWitnessLang) (l := 1) PUnit.unit) ?_
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨_ + 1, h⟩ => exact absurd h (by omega)
      · rfl
    rw [hhead] at hstep
    exact hstep
  let swap01 : ℕ ≃ ℕ := _root_.Equiv.swap 0 1
  let idNat : ℕ ≃ ℕ :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let ruleF' : RewriteRule pairWitnessLang ℕ :=
    ⟨ruleF.lhs.relabel swap01, ruleF.rhs.relabel swap01,
      ruleF.cond.map (fun a ↦ a.relabel swap01)⟩
  have hren1 : ruleF.IsRenamingOf ruleF idNat := by
    rw [RewriteRule.isRenamingOf_iff]
    refine congrArg₂ (RewriteRule.mk · · []) ?_ rfl
    change fx = Term.func (L := pairWitnessLang) (l := 1) PUnit.unit
      (fun i ↦ (![Term.var 0] i).relabel id)
    exact congrArg (Term.func (L := pairWitnessLang) (l := 1) PUnit.unit)
      (funext fun i : Fin 1 ↦ match i with
        | ⟨0, _⟩ => rfl
        | ⟨_ + 1, h⟩ => absurd h (by omega))
  have hlccp : ruleF.lccp ruleF' R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) [] ruleF.lhs ∈
      lccpSet R.μ R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) R.rules R.rules := by
    refine ⟨ruleF, ruleF, ruleF, idNat, swap01, rfl, rfl, hren1, ruleF', rfl, ?_,
      [], ?_, ruleF.lhs, rfl, rfl⟩
    · rw [RewriteRule.varDisjoint_iff]
      simp [RewriteRule.varFinset_def, Term.varFinset, ruleF, ruleF', fx, swap01]
    · rw [Term.mem_activeNonVarPositions_iff]
      exact ⟨Term.nil_mem_activePositions R.μ ruleF.lhs, ⟨1, PUnit.unit, ![Term.var 0], rfl⟩⟩
  exact ⟨pairWitnessLang, R, pInf, ruleF.cvp R.cvpRewRel (RelAtom.toRM R) 0 1 [0],
    ruleF.lccp ruleF' R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) [] ruleF.lhs,
    hnotTriv, hinf, hjoin, hcvp, hcvp_feas, hlccp⟩

end Witnesses

end FirstOrder.Language
