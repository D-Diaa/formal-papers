module

public import Mathlib.Logic.Relation
public import Mathlib.ModelTheory.Syntax
public import PaperLib.Logic.ProofTheory.Rewriting
public import PaperLib.Computability.TermRewriting.AbstractModulo
public import PaperLib.Computability.TermRewriting.Positions
public import PaperLib.Computability.TermRewriting.HornTheory
public import PaperLib.Computability.TermRewriting.EGTRS
public import PaperLib.Computability.TermRewriting.EGTRSSemantics
public import PaperLib.Computability.TermRewriting.ConditionalPairs
public import PaperLib.Computability.TermRewriting.EGTRSPositionalSteps
import TauCeti.ModelTheory.Term.Substitution

/-!
# Equational Confluence Criteria for EGTRSs via Conditional Critical Pairs and CVPs

Develops Huet-style and Jouannaud--Kirchner equational confluence criteria for Equational
Generalized Term Rewriting Systems (`EGTRS`) inside `namespace FirstOrder.Language`, reusing
`EGTRSPositionalSteps` and `AbstractModulo`:

1. **Canonical conditional critical and variable pair sets** (`EGTRS.ccpRules`,
   `EGTRS.ccpEqRules`, `EGTRS.ccpRulesEq`, `EGTRS.cvpRulesRew`, `EGTRS.cvpEqRew`,
   `EGTRS.cvpRulesOrientedEq`).
2. **Exact characterizations of Huet's properties $\alpha$ and $\gamma$**
   (`EGTRS.hasPropertyAlpha_iff_ccp_cvp`, `EGTRS.hasPropertyGamma_iff_ccp_cvp`).
3. **$E$-confluence and non-$E$-confluence criteria**
   (`EGTRS.isChurchRosserModWith_rewRM_of_ccp_cvp_joinable`,
   `EGTRS.isEConfluent_of_ccp_cvp_joinable`,
   `EGTRS.not_isEConfluent_of_nonJoinable_ccp_or_cvp`).
4. **CVP joinability criteria and sharp $\mu$-left-linear criteria**
   (`EGTRS.cvpRulesRew_isModJoinable_of_muHom_muCompat`,
   `EGTRS.cvpEqRew_isModJoinable_of_muHom_muCompat`,
   `EGTRS.cvpRulesOrientedEq_isModJoinable_of_muLeftLinear_muHom_muCompat`,
   `EGTRS.isEConfluent_of_muLeftLinear_muHom_ccp_joinable`,
   `EGTRS.isEConfluent_of_top_leftLinear_ccp_joinable`).
5. **Sharpness counterexample** (`exists_muLeftLinear_muCompat_not_isEConfluent`), showing that
   left-$\mu$-homogeneity cannot be omitted when $\mu \ne \top$.

All results are proved under standard Lean axioms.
-/

public section

namespace FirstOrder.Language

universe u v w

/-! ### Abstract Huet and Jouannaud--Kirchner modulo criteria -/

section AbstractModuloCriteria

private lemma transGen_head_exists {α : Type*} {r : α → α → Prop} {a c : α}
    (h : Relation.TransGen r a c) : ∃ b, r a b ∧ Relation.ReflTransGen r b c := by
  induction h using Relation.TransGen.head_induction_on with
  | single hab => exact ⟨_, hab, .refl⟩
  | @head a b _ _ ih => rcases ih with ⟨d, hbd, hdc⟩; exact ⟨b, ‹_›, .head hbd hdc⟩

private lemma flip_transGen_wf {α : Type*} {r : α → α → Prop}
    (hwf : WellFounded (flip r)) : WellFounded (flip (Relation.TransGen r)) :=
  Subrelation.wf (fun hba ↦ by
    induction hba using Relation.TransGen.head_induction_on with
    | single h => exact .single h
    | @head b c _ _ ih => exact ih.tail ‹_›) hwf.transGen

private lemma transGen_rewriteMod_of_eqv_left {α : Type*} {e r : α → α → Prop} [IsTrans α e]
    {a b c : α} (hab : e a b) (hbc : Relation.TransGen (Relation.RewriteMod e r) b c) :
    Relation.TransGen (Relation.RewriteMod e r) a c := by
  rcases transGen_head_exists hbc with ⟨d, hbd, hdc⟩
  exact Relation.TransGen.head' (Relation.rewriteMod_of_eqv_left hab hbd) hdc

private lemma transGen_rewriteMod_of_eqv_right {α : Type*} {e r : α → α → Prop} [IsTrans α e]
    {a b c : α} (hab : Relation.TransGen (Relation.RewriteMod e r) a b) (hbc : e b c) :
    Relation.TransGen (Relation.RewriteMod e r) a c := by
  induction hab generalizing c with
  | single h => exact .single (Relation.rewriteMod_of_eqv_right h hbc)
  | tail hab h₂ _ =>
    exact Relation.TransGen.trans_left hab (.single (Relation.rewriteMod_of_eqv_right h₂ hbc))

private lemma isLocallyCoherentMod_of_weak_of_terminating {α : Type*} {e₁ r rE : α → α → Prop}
    [Std.Symm e₁]
    (hterm : Relation.IsTerminating (Relation.RewriteMod (Relation.ReflTransGen e₁) r))
    (hfa : Relation.FundamentalAssumption (Relation.ReflTransGen e₁) r rE)
    (hwlc : Relation.IsWeaklyLocallyCoherentMod e₁ rE) :
    Relation.IsLocallyCoherentMod e₁ rE := fun s t t' hst hst' ↦ by
  obtain ⟨u, u', htu, ht'u', huu'⟩ := hwlc s t t' hst hst'
  rcases ht'u'.cases_head with rfl | ⟨v, ht'v, hvu'⟩
  · exfalso
    have hsu_tg := Relation.TransGen.head' (hfa.2 s t hst)
      (Relation.ReflTransGen.mono hfa.2 _ _ htu)
    exact (flip_transGen_wf hterm).irrefl.irrefl s
      (transGen_rewriteMod_of_eqv_right hsu_tg (huu'.trans (.single (symm_of e₁ hst'))))
  · exact ⟨u, u', htu, Relation.TransGen.head' ht'v hvu', huu'⟩

private lemma nf_eqv_invariant_of_locallyCoherent {α : Type*} {e₁ rE : α → α → Prop}
    [Std.Symm e₁] (hcoh : Relation.IsLocallyCoherentMod e₁ rE) {a b : α}
    (hna : Relation.IsNormalForm rE a) (hab : Relation.ReflTransGen e₁ a b) :
    Relation.IsNormalForm rE b := by
  induction hab with
  | refl => exact hna
  | tail _ hstep ih =>
    intro c hbc
    obtain ⟨_, u', _, hu', _⟩ := hcoh _ _ _ hbc (symm_of e₁ hstep)
    obtain ⟨y, hy, _⟩ := transGen_head_exists hu'
    exact ih y hy

private lemma isChurchRosserModWith_of_terminating_alpha_gamma {α : Type*}
    {e₁ r rE : α → α → Prop} [Std.Symm e₁]
    (hfa : Relation.FundamentalAssumption (Relation.ReflTransGen e₁) r rE)
    (hterm : Relation.IsTerminatingMod (Relation.ReflTransGen e₁) r)
    (halpha : Relation.HasPropertyAlpha (Relation.ReflTransGen e₁) rE)
    (hgamma : Relation.HasPropertyGamma e₁ rE) :
    Relation.IsChurchRosserModWith e₁ r rE := by
  let e := Relation.ReflTransGen e₁
  let rm := Relation.RewriteMod e r
  have : Std.Symm e := Relation.ReflTransGen.stdSymm
  have heqv : Equivalence e := ⟨fun _ ↦ .refl, fun h ↦ symm_of e h, fun h₁ h₂ ↦ h₁.trans h₂⟩
  have hcoh := isLocallyCoherentMod_of_weak_of_terminating hterm hfa hgamma
  have hterm_rE := hfa.isTerminating hterm
  let nf := hterm_rE.normalForm
  have hnf := hterm_rE.hasNormalForm_normalForm
  have htg_of_rE : ∀ {x a y w : α}, e x a → rE a y → Relation.ReflTransGen rE y w →
      Relation.TransGen rm x w := fun hxa hay hyw ↦
    transGen_rewriteMod_of_eqv_left hxa
      (Relation.TransGen.head' (hfa.2 _ _ hay) (Relation.ReflTransGen.mono hfa.2 _ _ hyw))
  have hwf_tg := flip_transGen_wf hterm
  have hnf_unique : ∀ x a b n₁ n₂, e x a → e x b →
      Relation.HasNormalForm rE a n₁ → Relation.HasNormalForm rE b n₂ → e n₁ n₂ := by
    intro x
    refine @WellFounded.induction _ _ hwf_tg
      (fun x ↦ ∀ a b n₁ n₂, e x a → e x b →
        Relation.HasNormalForm rE a n₁ → Relation.HasNormalForm rE b n₂ → e n₁ n₂) x ?_
    intro x ih
    have ih₁ : ∀ y n₁ n₂, Relation.TransGen rm x y →
        Relation.HasNormalForm rE y n₁ → Relation.HasNormalForm rE y n₂ → e n₁ n₂ :=
      fun y n₁ n₂ hxy hn₁ hn₂ ↦ ih y hxy y y n₁ n₂ .refl .refl hn₁ hn₂
    have ih₂ : ∀ u u', Relation.TransGen rm x u → e u u' → e (nf u) (nf u') :=
      fun u u' hxu huu' ↦ ih u hxu u u' (nf u) (nf u') .refl huu' (hnf u) (hnf u')
    have hsame : ∀ a n₁ n₂, e x a →
        Relation.HasNormalForm rE a n₁ → Relation.HasNormalForm rE a n₂ → e n₁ n₂ :=
      fun a n₁ n₂ hxa ⟨ha₁, hn₁⟩ ⟨ha₂, hn₂⟩ ↦ by
        rcases ha₁.cases_head with rfl | ⟨y₁, hay₁, hy₁⟩
        · exact Relation.eq_of_isNormalForm_of_reflTransGen hn₁ ha₂ ▸ .refl
        · rcases ha₂.cases_head with rfl | ⟨y₂, hay₂, hy₂⟩
          · exact (Relation.eq_of_isNormalForm_of_reflTransGen hn₂ (.head hay₁ hy₁)).symm ▸ .refl
          · obtain ⟨u, u', hy₁u, hy₂u', huu'⟩ := halpha a y₁ y₂ hay₁ hay₂
            exact ((ih₁ _ _ _ (htg_of_rE hxa hay₁ .refl) ⟨hy₁, hn₁⟩
              ⟨hy₁u.trans (hnf u).1, (hnf u).2⟩).trans
              (ih₂ _ _ (htg_of_rE hxa hay₁ hy₁u) huu')).trans
              (ih₁ _ _ _ (htg_of_rE hxa hay₂ .refl) ⟨hy₂u'.trans (hnf u').1, (hnf u').2⟩
                ⟨hy₂, hn₂⟩)
    have hstep : ∀ a b n₁ n₂, e x a → e₁ a b →
        Relation.HasNormalForm rE a n₁ → Relation.HasNormalForm rE b n₂ → e n₁ n₂ :=
      fun a b n₁ n₂ hxa hab ⟨ha₁, hn₁⟩ ⟨hb₂, hn₂⟩ ↦ by
        rcases ha₁.cases_head with rfl | ⟨y₁, hay₁, hy₁⟩
        · have hnb := nf_eqv_invariant_of_locallyCoherent hcoh hn₁ (.single hab)
          exact (Relation.eq_of_isNormalForm_of_reflTransGen hnb hb₂) ▸
            Relation.ReflTransGen.single hab
        · obtain ⟨w, w', hy₁w, hbw', hww'⟩ := hcoh a y₁ b hay₁ hab
          obtain ⟨z, hbz, hzw'⟩ := transGen_head_exists hbw'
          rcases hb₂.cases_head with rfl | ⟨z', hbz', hz'⟩
          · exact False.elim (hn₂ z hbz)
          · obtain ⟨v, v', hzv, hz'v', hvv'⟩ := halpha b z z' hbz hbz'
            have hxb := hxa.trans (.single hab)
            exact ((((ih₁ _ _ _ (htg_of_rE hxa hay₁ .refl) ⟨hy₁, hn₁⟩
              ⟨hy₁w.trans (hnf w).1, (hnf w).2⟩).trans
              (ih₂ _ _ (htg_of_rE hxa hay₁ hy₁w) hww')).trans
              (ih₁ _ _ _ (htg_of_rE hxb hbz .refl) ⟨hzw'.trans (hnf w').1, (hnf w').2⟩
                ⟨hzv.trans (hnf v).1, (hnf v).2⟩)).trans
              (ih₂ _ _ (htg_of_rE hxb hbz hzv) hvv')).trans
              (ih₁ _ _ _ (htg_of_rE hxb hbz' .refl) ⟨hz'v'.trans (hnf v').1, (hnf v').2⟩
                ⟨hz', hn₂⟩)
    intro a b n₁ n₂ hxa hxb hn₁ hn₂
    have hab := (heqv.symm hxa).trans hxb; clear hxb
    induction hab using Relation.ReflTransGen.head_induction_on generalizing n₁ with
    | refl => exact hsame _ _ _ hxa hn₁ hn₂
    | @head c d hcd _ ihc =>
      exact (hstep c d n₁ (nf d) hxa hcd hn₁ (hnf d)).trans
        (ihc (n₁ := nf d) (hxa.trans (.single hcd)) (hnf d))
  intro t t' htt'
  have hnf_conv : e (nf t) (nf t') := by
    induction htt' with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      rcases hbc with hbe | hbr | hbr
      · exact hnf_unique b b c (nf b) (nf c) .refl (.single hbe) (hnf b) (hnf c)
      · exact hnf_unique b b b (nf b) (nf c) .refl .refl (hnf b)
          ⟨.head (hfa.1 _ _ hbr) (hnf c).1, (hnf c).2⟩
      · exact heqv.symm (hnf_unique c c c (nf c) (nf b) .refl .refl (hnf c)
          ⟨.head (hfa.1 _ _ hbr) (hnf b).1, (hnf b).2⟩)
  exact ⟨nf t, nf t', (hnf t).1, (hnf t').1, hnf_conv⟩

private lemma isLocallyConfluent_rewriteMod_of_isConfluentMod {α : Type*} {e r : α → α → Prop}
    (hconf : Relation.IsConfluentMod e r) {s t t' : α}
    (hst : Relation.RewriteMod e r s t) (hst' : Relation.RewriteMod e r s t') :
    Relation.JoinableMod e (Relation.RewriteMod e r) t t' :=
  hconf s t t' (.single hst) (.single hst')

end AbstractModuloCriteria

/-! ### Canonical conditional pair sets for EGTRSs -/

namespace EGTRS

section CanonicalPairSets

variable {L : Language.{u, v}} {α : Type w} [DecidableEq α]

/-- Conditional critical pairs `CCP(R, R)` of rule-against-rule overlaps in an EGTRS `R`. -/
@[expose] noncomputable def ccpRules (R : EGTRS L α) : Set (ConditionalPair L α) :=
  mguCritPairSet R.μ (RelAtom.toRM R) (RelAtom.toRM R) R.rules R.rules

/-- Definitional equation for `EGTRS.ccpRules`. -/
theorem ccpRules_def (R : EGTRS L α) :
    R.ccpRules = mguCritPairSet R.μ (RelAtom.toRM R) (RelAtom.toRM R) R.rules R.rules := rfl

/-- Membership characterization for `EGTRS.ccpRules`. -/
@[simp] theorem mem_ccpRules_iff (R : EGTRS L α) (π : ConditionalPair L α) :
    π ∈ R.ccpRules ↔
      ∃ r₁ r₁' r₂ : RewriteRule L α, ∃ e₁ e₂ : α ≃ α, r₁ ∈ R.rules ∧ r₂ ∈ R.rules ∧
        r₁.IsRenamingOf r₁' e₁ ∧ ∃ r₂' : RewriteRule L α, r₂.IsRenamingOf r₂' e₂ ∧
          r₁'.VarDisjoint r₂' ∧ ∃ p ∈ r₁'.lhs.activeNonVarPositions R.μ, ∃ sub : L.Term α,
            r₁'.lhs.subtermAt p = some sub ∧ ∃ θ : α → L.Term α,
              Term.IsMGU θ sub r₂'.lhs ∧ π = r₁'.mguCritPair r₂' (RelAtom.toRM R) (RelAtom.toRM R)
                p θ := Iff.rfl

/-- Conditional critical pairs `CCP(E↔, R)` of oriented equations overlapping rewrite rules. -/
@[expose] noncomputable def ccpEqRules (R : EGTRS L α) : Set (ConditionalPair L α) :=
  mguCritPairSet R.μ RelAtom.toEGTRS (RelAtom.toRM R) R.orientEquations R.rules

/-- Definitional equation for `EGTRS.ccpEqRules`. -/
theorem ccpEqRules_def (R : EGTRS L α) :
    R.ccpEqRules = mguCritPairSet R.μ RelAtom.toEGTRS (RelAtom.toRM R) R.orientEquations R.rules :=
  rfl

/-- Membership characterization for `EGTRS.ccpEqRules`. -/
@[simp] theorem mem_ccpEqRules_iff (R : EGTRS L α) (π : ConditionalPair L α) :
    π ∈ R.ccpEqRules ↔
      ∃ r₁ r₁' r₂ : RewriteRule L α, ∃ e₁ e₂ : α ≃ α, r₁ ∈ R.orientEquations ∧ r₂ ∈ R.rules ∧
        r₁.IsRenamingOf r₁' e₁ ∧ ∃ r₂' : RewriteRule L α, r₂.IsRenamingOf r₂' e₂ ∧
          r₁'.VarDisjoint r₂' ∧ ∃ p ∈ r₁'.lhs.activeNonVarPositions R.μ, ∃ sub : L.Term α,
            r₁'.lhs.subtermAt p = some sub ∧ ∃ θ : α → L.Term α,
              Term.IsMGU θ sub r₂'.lhs ∧ π = r₁'.mguCritPair r₂' RelAtom.toEGTRS (RelAtom.toRM R)
                p θ := Iff.rfl

/-- Conditional critical pairs `CCP(R, E↔)` of rewrite rules overlapping oriented equations. -/
@[expose] noncomputable def ccpRulesEq (R : EGTRS L α) : Set (ConditionalPair L α) :=
  mguCritPairSet R.μ (RelAtom.toRM R) RelAtom.toEGTRS R.rules R.orientEquations

/-- Definitional equation for `EGTRS.ccpRulesEq`. -/
theorem ccpRulesEq_def (R : EGTRS L α) :
    R.ccpRulesEq = mguCritPairSet R.μ (RelAtom.toRM R) RelAtom.toEGTRS R.rules R.orientEquations :=
  rfl

/-- Membership characterization for `EGTRS.ccpRulesEq`. -/
@[simp] theorem mem_ccpRulesEq_iff (R : EGTRS L α) (π : ConditionalPair L α) :
    π ∈ R.ccpRulesEq ↔
      ∃ r₁ r₁' r₂ : RewriteRule L α, ∃ e₁ e₂ : α ≃ α, r₁ ∈ R.rules ∧ r₂ ∈ R.orientEquations ∧
        r₁.IsRenamingOf r₁' e₁ ∧ ∃ r₂' : RewriteRule L α, r₂.IsRenamingOf r₂' e₂ ∧
          r₁'.VarDisjoint r₂' ∧ ∃ p ∈ r₁'.lhs.activeNonVarPositions R.μ, ∃ sub : L.Term α,
            r₁'.lhs.subtermAt p = some sub ∧ ∃ θ : α → L.Term α,
              Term.IsMGU θ sub r₂'.lhs ∧ π = r₁'.mguCritPair r₂' (RelAtom.toRM R) RelAtom.toEGTRS
                p θ := Iff.rfl

/-- Conditional variable pairs `CVP(R, →_{R^{RM}})` for variable overlaps of rules with rules. -/
@[expose] noncomputable def cvpRulesRew (R : EGTRS L α) : Set (ConditionalPair L α) :=
  cvpSet R.μ R.rules R.cvpRewRel (RelAtom.toRM R)

/-- Definitional equation for `EGTRS.cvpRulesRew`. -/
theorem cvpRulesRew_def (R : EGTRS L α) :
    R.cvpRulesRew = cvpSet R.μ R.rules R.cvpRewRel (RelAtom.toRM R) := rfl

/-- Membership characterization for `EGTRS.cvpRulesRew`. -/
@[simp] theorem mem_cvpRulesRew_iff (R : EGTRS L α) (π : ConditionalPair L α) :
    π ∈ R.cvpRulesRew ↔
      ∃ r ∈ R.rules, ∃ x ∈ r.lhs.activeVars R.μ, ∃ p ∈ r.lhs.activePositions R.μ,
        r.lhs.subtermAt p = some (Term.var x) ∧ ∃ x' : α, x' ∉ r.varFinset ∧
          π = r.cvp R.cvpRewRel (RelAtom.toRM R) x x' p := Iff.rfl

/-- Conditional variable pairs `CVP(E↔, →_{R^{RM}})` for variable overlaps of oriented equations
with rules. -/
@[expose] def cvpEqRew (R : EGTRS L α) : Set (ConditionalPair L α) :=
  cvpSet R.μ R.orientEquations R.cvpRewRel RelAtom.toEGTRS

/-- Definitional equation for `EGTRS.cvpEqRew`. -/
theorem cvpEqRew_def (R : EGTRS L α) :
    R.cvpEqRew = cvpSet R.μ R.orientEquations R.cvpRewRel RelAtom.toEGTRS := rfl

/-- Membership characterization for `EGTRS.cvpEqRew`. -/
@[simp] theorem mem_cvpEqRew_iff (R : EGTRS L α) (π : ConditionalPair L α) :
    π ∈ R.cvpEqRew ↔
      ∃ r ∈ R.orientEquations, ∃ x ∈ r.lhs.activeVars R.μ, ∃ p ∈ r.lhs.activePositions R.μ,
        r.lhs.subtermAt p = some (Term.var x) ∧ ∃ x' : α, x' ∉ r.varFinset ∧
          π = r.cvp R.cvpRewRel RelAtom.toEGTRS x x' p := Iff.rfl

/-- Conditional variable pairs `CVP(R, →_{E↔})` for variable overlaps of rules with oriented
equations. -/
@[expose] noncomputable def cvpRulesOrientedEq (R : EGTRS L α) : Set (ConditionalPair L α) :=
  cvpSet R.μ R.rules cvpOrientedEqRel (RelAtom.toRM R)

/-- Definitional equation for `EGTRS.cvpRulesOrientedEq`. -/
theorem cvpRulesOrientedEq_def (R : EGTRS L α) :
    R.cvpRulesOrientedEq = cvpSet R.μ R.rules cvpOrientedEqRel (RelAtom.toRM R) := rfl

/-- Membership characterization for `EGTRS.cvpRulesOrientedEq`. -/
@[simp] theorem mem_cvpRulesOrientedEq_iff (R : EGTRS L α) (π : ConditionalPair L α) :
    π ∈ R.cvpRulesOrientedEq ↔
      ∃ r ∈ R.rules, ∃ x ∈ r.lhs.activeVars R.μ, ∃ p ∈ r.lhs.activePositions R.μ,
        r.lhs.subtermAt p = some (Term.var x) ∧ ∃ x' : α, x' ∉ r.varFinset ∧
          π = r.cvp cvpOrientedEqRel (RelAtom.toRM R) x x' p := Iff.rfl

end CanonicalPairSets

section AlphaGammaCharacterization

private lemma mem_activePositions_replaceAt_self {L : Language.{u, v}} {α : Type w}
    (μ : ReplacementMap L) (t u : L.Term α) {p : TermPos} (hp : p ∈ t.activePositions μ) :
    p ∈ (t.replaceAt p u).activePositions μ := by
  induction p generalizing t with
  | nil => exact Term.nil_mem_activePositions μ _
  | cons i p ih =>
    cases t with
    | var _ => simp at hp
    | func f ts =>
      obtain ⟨hi, hμ, hp'⟩ := (Term.cons_mem_activePositions_func μ f ts i p).mp hp
      simp only [Term.replaceAt_func_cons, hi, dite_true]
      exact (Term.cons_mem_activePositions_func μ f _ i p).mpr
        ⟨hi, hμ, by simpa [Function.update_self] using ih (ts ⟨i, hi⟩) hp'⟩

private lemma mem_activePositions_replaceAt_of_disjoint {L : Language.{u, v}} {α : Type w}
    (μ : ReplacementMap L) (t u : L.Term α) {p q : TermPos} (hdisj : TermPos.Disjoint p q)
    (hp : p ∈ t.activePositions μ) (hq : q ∈ t.activePositions μ) :
    q ∈ (t.replaceAt p u).activePositions μ := by
  induction p generalizing t q with
  | nil => exact absurd List.nil_prefix hdisj.1
  | cons i p ih =>
    cases q with
    | nil => exact absurd List.nil_prefix hdisj.2
    | cons j q =>
      cases t with
      | var _ => simp at hp
      | func f ts =>
        obtain ⟨hi, _, hp'⟩ := (Term.cons_mem_activePositions_func μ f ts i p).mp hp
        obtain ⟨hj, hμj, hq'⟩ := (Term.cons_mem_activePositions_func μ f ts j q).mp hq
        simp only [Term.replaceAt_func_cons, hi, dite_true]
        refine (Term.cons_mem_activePositions_func μ f _ j q).mpr ⟨hj, hμj, ?_⟩
        by_cases hij : i = j
        · subst hij
          simpa [Function.update_self] using ih (ts ⟨i, hi⟩)
            (((TermPos.disjoint_cons_cons_iff i i p q).mp hdisj).resolve_left (not_not.mpr rfl))
            hp' hq'
        · simpa [Function.update_of_ne
            (show (⟨j, hj⟩ : Fin _) ≠ ⟨i, hi⟩ from fun h ↦ hij (congrArg Fin.val h).symm)]
            using hq'

private lemma reflTransGen_replaceAt_of_active {L : Language.{u, v}} {α : Type w}
    {μ : ReplacementMap L} {rel : L.Term α → L.Term α → Prop}
    (hprop : Term.IsMuPropagating μ rel) (t : L.Term α) {p : TermPos}
    (hp : p ∈ t.activePositions μ) {u v : L.Term α} (h : Relation.ReflTransGen rel u v) :
    Relation.ReflTransGen rel (t.replaceAt p u) (t.replaceAt p v) := by
  induction h with
  | refl => exact .refl
  | @tail b _ _ hbc ih =>
    refine Relation.ReflTransGen.tail ih ?_
    simpa [Term.replaceAt_replaceAt_self] using
      Term.replaceAt_rel_of_active hprop (mem_activePositions_replaceAt_self μ t b hp)
        (Term.subtermAt_replaceAt_self (Term.activePositions_subset_positions μ t hp)) hbc

private lemma joinMod_replaceAt_of_active {L : Language.{u, v}} {α : Type w} (R : EGTRS L α)
    {t : L.Term α} {p : TermPos} (hp : p ∈ t.activePositions R.μ) {u v : L.Term α}
    (h : Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewRM)
      (Relation.ReflTransGen R.RewRM) u v) :
    Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)
      (t.replaceAt p u) (t.replaceAt p v) := by
  rcases h with ⟨w₁, w₂, huw₁, hvw₂, hw₁w₂⟩
  refine ⟨t.replaceAt p w₁, t.replaceAt p w₂,
    reflTransGen_replaceAt_of_active R.isMuPropagating_rewRM t hp huw₁,
    reflTransGen_replaceAt_of_active R.isMuPropagating_rewRM t hp hvw₂, ?_⟩
  simpa [Term.replaceAt_replaceAt_self] using
    Term.replaceAt_rel_of_active R.isMuPropagating_eqMod
      (mem_activePositions_replaceAt_self R.μ t w₁ hp)
      (Term.subtermAt_replaceAt_self (Term.activePositions_subset_positions R.μ t hp)) hw₁w₂

private noncomputable def stepRelByFlag {L : Language.{u, v}} {α : Type w}
    (R : EGTRS L α) (b : Bool) (s t : L.Term α) : Prop :=
  if b then R.RewRM s t else R.RewOrientedEq s t

private lemma stepRelByFlag_iff_exists_pos {L : Language.{u, v}} {α : Type w}
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (b : Bool) (s t : L.Term α) :
    stepRelByFlag R b s t ↔
      ∃ p ∈ s.activePositions R.μ, ∃ (r : RewriteRule L α) (σ : α → L.Term α),
        r ∈ (if b then R.rules else R.orientEquations) ∧ s.subtermAt p = some (r.lhs.subst σ) ∧
        (∀ a ∈ r.cond,
          (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R σ) ∧
        t = s.replaceAt p (r.rhs.subst σ) := by
  cases b with
  | true => exact R.rewRM_iff_exists_activePos s t
  | false => exact R.rewOrientedEq_iff_exists_activePos hnodep s t

private lemma disjoint_peak_joinMod {L : Language.{u, v}} {α : Type w}
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (b₁ b₂ : Bool)
    {s : L.Term α} {p₁ p₂ : TermPos} (hdisj : TermPos.Disjoint p₁ p₂)
    (hp₁ : p₁ ∈ s.activePositions R.μ) (hp₂ : p₂ ∈ s.activePositions R.μ)
    {r₁ r₂ : RewriteRule L α} {σ₁ σ₂ : α → L.Term α}
    (hr₁ : r₁ ∈ (if b₁ then R.rules else R.orientEquations))
    (hr₂ : r₂ ∈ (if b₂ then R.rules else R.orientEquations))
    (hsub₁ : s.subtermAt p₁ = some (r₁.lhs.subst σ₁))
    (hsub₂ : s.subtermAt p₂ = some (r₂.lhs.subst σ₂))
    (hcond₁ : ∀ a ∈ r₁.cond, (CondAtom.fo (if b₁ then a.toRM R else a.toEGTRS)).Satisfies R σ₁)
    (hcond₂ : ∀ a ∈ r₂.cond, (CondAtom.fo (if b₂ then a.toRM R else a.toEGTRS)).Satisfies R σ₂) :
    Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)
      (s.replaceAt p₁ (r₁.rhs.subst σ₁)) (s.replaceAt p₂ (r₂.rhs.subst σ₂)) := by
  let t₁ := s.replaceAt p₁ (r₁.rhs.subst σ₁)
  let t₂ := s.replaceAt p₂ (r₂.rhs.subst σ₂)
  let u := t₁.replaceAt p₂ (r₂.rhs.subst σ₂)
  have hstep₁ : stepRelByFlag R b₂ t₁ u := (stepRelByFlag_iff_exists_pos R hnodep b₂ t₁ u).mpr
    ⟨p₂, mem_activePositions_replaceAt_of_disjoint R.μ s _ hdisj hp₁ hp₂, r₂, σ₂, hr₂,
      by rw [Term.subtermAt_replaceAt_of_disjoint s _ hdisj, hsub₂], hcond₂, rfl⟩
  have hstep₂ : stepRelByFlag R b₁ t₂ u := (stepRelByFlag_iff_exists_pos R hnodep b₁ t₂ u).mpr
    ⟨p₁, mem_activePositions_replaceAt_of_disjoint R.μ s _ hdisj.symm hp₂ hp₁, r₁, σ₁, hr₁,
      by rw [Term.subtermAt_replaceAt_of_disjoint s _ hdisj.symm, hsub₁], hcond₁,
      Term.replaceAt_comm_of_disjoint s _ _ hdisj⟩
  cases b₁ <;> cases b₂
  · exact ⟨t₁, t₂, .refl, .refl, trans_of R.EqMod
      ((R.eqMod_iff_reflTransGen_rewOrientedEq hnodep t₁ u).mpr (.single hstep₁))
      (symm_of R.EqMod ((R.eqMod_iff_reflTransGen_rewOrientedEq hnodep t₂ u).mpr
        (.single hstep₂)))⟩
  · exact ⟨u, t₂, .single hstep₁, .refl, symm_of R.EqMod
      ((R.eqMod_iff_reflTransGen_rewOrientedEq hnodep t₂ u).mpr (.single hstep₂))⟩
  · exact ⟨t₁, u, .refl, .single hstep₂,
      (R.eqMod_iff_reflTransGen_rewOrientedEq hnodep t₁ u).mpr (.single hstep₁)⟩
  · exact ⟨u, u, .single hstep₁, .single hstep₂, Std.Refl.refl u⟩

private lemma subst_relabel_symm_eq {L : Language.{u, v}} {α β : Type w}
    (t : L.Term α) (e : α ≃ α) (σ : α → L.Term β) :
    (t.relabel e).subst (fun x ↦ σ (e.symm x)) = t.subst σ := by
  rw [Term.subst_relabel]
  have hfn : (fun x ↦ σ (e.symm x)) ∘ e = σ := by funext x; simp
  rw [hfn]

private lemma relAtom_relabel_subst_symm {L : Language.{u, v}} {α : Type w}
    (a : RelAtom L α) (e : α ≃ α) (σ : α → L.Term α) :
    (a.relabel e).subst (fun x ↦ σ (e.symm x)) = a.subst σ := by
  simp only [RelAtom.subst_def, RelAtom.relabel_def]
  exact congrArg (RelAtom.mk a.arity a.rel)
    (funext fun i ↦ subst_relabel_symm_eq (a.args i) e σ)

private lemma satisfies_fo_relabel_symm {L : Language.{u, v}} {α : Type w}
    (R : EGTRS L α) (b : Bool) (a : RelAtom L α) (e : α ≃ α) (σ : α → L.Term α) :
    (CondAtom.fo (if b then (a.relabel e).toRM R else (a.relabel e).toEGTRS)).Satisfies R
        (fun x ↦ σ (e.symm x)) ↔
      (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R σ := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, CondAtom.satisfies_fo_toEGTRS_iff,
    CondAtom.satisfies_fo_toRM_iff, relAtom_relabel_subst_symm]

private lemma renaming_step_exists {L : Language.{u, v}} {α : Type w}
    (R : EGTRS L α) (b : Bool) (r r' : RewriteRule L α) (e : α ≃ α)
    (hren : r.IsRenamingOf r' e) (σ : α → L.Term α)
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R σ) :
    let σ' : α → L.Term α := fun x ↦ σ (e.symm x)
    r'.lhs.subst σ' = r.lhs.subst σ ∧ r'.rhs.subst σ' = r.rhs.subst σ ∧
      ∀ a ∈ r'.cond, (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R σ' := by
  rw [RewriteRule.isRenamingOf_iff] at hren; subst hren
  refine ⟨subst_relabel_symm_eq r.lhs e σ, subst_relabel_symm_eq r.rhs e σ, fun a ha ↦ ?_⟩
  rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
  exact (satisfies_fo_relabel_symm R b a₀ e σ).mpr (hcond a₀ ha₀)

private lemma mem_foldr_relAtom_varFinset {L : Language.{u, v}} {α : Type w} [DecidableEq α] :
    ∀ {cs : List (RelAtom L α)} {a : RelAtom L α},
      a ∈ cs → a.varFinset ⊆ cs.foldr (fun c s ↦ c.varFinset ∪ s) ∅
  | [], _, ha => nomatch ha
  | _ :: _, _, .head .. => Finset.subset_union_left
  | _ :: _, _, .tail _ hmem => (mem_foldr_relAtom_varFinset hmem).trans Finset.subset_union_right

private lemma combine_varDisjoint_subst {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (r₁' r₂' : RewriteRule L α) (hdisj : r₁'.VarDisjoint r₂') (σ₁ σ₂ : α → L.Term α) :
    let σ : α → L.Term α := fun x ↦ if x ∈ r₁'.varFinset then σ₁ x else σ₂ x
    r₁'.lhs.subst σ = r₁'.lhs.subst σ₁ ∧ r₁'.rhs.subst σ = r₁'.rhs.subst σ₁ ∧
      (∀ a ∈ r₁'.cond, a.subst σ = a.subst σ₁) ∧
      r₂'.lhs.subst σ = r₂'.lhs.subst σ₂ ∧ r₂'.rhs.subst σ = r₂'.rhs.subst σ₂ ∧
      (∀ a ∈ r₂'.cond, a.subst σ = a.subst σ₂) := by
  intro σ
  have h1 : ∀ x ∈ r₁'.varFinset, σ x = σ₁ x := fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have h2 : ∀ x ∈ r₂'.varFinset, σ x = σ₂ x := fun x hx ↦
    ite_eq_right_iff.mpr fun h ↦ absurd hx (Finset.disjoint_left.mp hdisj h)
  exact ⟨Term.subst_eq_of_eq_on_varFinset fun x hx ↦ h1 x (Finset.mem_union_left _
      (Finset.mem_union_left _ hx)),
    Term.subst_eq_of_eq_on_varFinset fun x hx ↦ h1 x (Finset.mem_union_left _
      (Finset.mem_union_right _ hx)),
    fun a ha ↦ RelAtom.subst_eq_of_eq_on_varFinset a fun x hx ↦ h1 x (Finset.mem_union_right _
      (mem_foldr_relAtom_varFinset ha hx)),
    Term.subst_eq_of_eq_on_varFinset fun x hx ↦ h2 x (Finset.mem_union_left _
      (Finset.mem_union_left _ hx)),
    Term.subst_eq_of_eq_on_varFinset fun x hx ↦ h2 x (Finset.mem_union_left _
      (Finset.mem_union_right _ hx)),
    fun a ha ↦ RelAtom.subst_eq_of_eq_on_varFinset a fun x hx ↦ h2 x (Finset.mem_union_right _
      (mem_foldr_relAtom_varFinset ha hx))⟩

private lemma satisfies_fo_by_flag_congr {L : Language.{u, v}} {α : Type w}
    (R : EGTRS L α) (b : Bool) (a : RelAtom L α) {σ₁ σ₂ : α → L.Term α}
    (h : a.subst σ₁ = a.subst σ₂) :
    (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R σ₁ ↔
      (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R σ₂ := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, CondAtom.satisfies_fo_toEGTRS_iff,
    CondAtom.satisfies_fo_toRM_iff, h]

private lemma subtermAt_relabel_eq {L : Language.{u, v}} {α β : Type*}
    (t : L.Term α) (g : α → β) (p : TermPos) :
    (t.relabel g).subtermAt p = (t.subtermAt p).map (Term.relabel g) := by
  induction t generalizing p with
  | var _ => cases p <;> simp [Term.relabel]
  | func _ _ ih =>
    cases p with
    | nil => rfl
    | cons _ _ => simp only [Term.relabel, Term.subtermAt_func_cons]; split <;> [exact ih _ _; rfl]

private lemma mem_activePositions_relabel_iff {L : Language.{u, v}} {α β : Type*}
    (μ : ReplacementMap L) (t : L.Term α) (g : α → β) (p : TermPos) :
    p ∈ (t.relabel g).activePositions μ ↔ p ∈ t.activePositions μ := by
  induction t generalizing p with
  | var _ => cases p <;> simp [Term.relabel]
  | func _ _ ih => cases p <;> simp [Term.relabel, ih]

private lemma prefix_nonVar_overlap_joinMod {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (b₁ b₂ : Bool)
    (hccp : ∀ π ∈ mguCritPairSet R.μ
        (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS)
        (if b₂ then RelAtom.toRM R else RelAtom.toEGTRS)
        (if b₁ then R.rules else R.orientEquations)
        (if b₂ then R.rules else R.orientEquations),
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    {s : L.Term α} {p₁ p₂ : TermPos} (hpre : p₁ <+: p₂)
    (hp₁ : p₁ ∈ s.activePositions R.μ) (hp₂ : p₂ ∈ s.activePositions R.μ)
    {r₁ r₂ : RewriteRule L α} {σ₁ σ₂ : α → L.Term α}
    (hr₁ : r₁ ∈ (if b₁ then R.rules else R.orientEquations))
    (hr₂ : r₂ ∈ (if b₂ then R.rules else R.orientEquations))
    (hsub₁ : s.subtermAt p₁ = some (r₁.lhs.subst σ₁))
    (hsub₂ : s.subtermAt p₂ = some (r₂.lhs.subst σ₂))
    (hcond₁ : ∀ a ∈ r₁.cond, (CondAtom.fo (if b₁ then a.toRM R else a.toEGTRS)).Satisfies R σ₁)
    (hcond₂ : ∀ a ∈ r₂.cond, (CondAtom.fo (if b₂ then a.toRM R else a.toEGTRS)).Satisfies R σ₂)
    (hnonvar : ∀ q u, q ∈ r₁.lhs.activeVarPositions R.μ u →
      ∀ v, p₂ ≠ p₁ ++ q ++ v) :
    Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)
      (s.replaceAt p₁ (r₁.rhs.subst σ₁)) (s.replaceAt p₂ (r₂.rhs.subst σ₂)) := by
  rcases hpre with ⟨d, rfl⟩
  have hd_act : d ∈ (r₁.lhs.subst σ₁).activePositions R.μ := by
    have hact := (Term.activePositions_append_iff R.μ s p₁ d).mp hp₂
    rw [hsub₁] at hact; rcases hact.2 with ⟨w, hw, hdw⟩; cases hw; exact hdw
  have hd_nv : d ∈ r₁.lhs.activeNonVarPositions R.μ := by
    rcases Term.activePos_dichotomy hd_act with hnv | ⟨q, x, v, hq, rfl, _⟩
    · exact hnv
    · exact False.elim (hnonvar q x hq v (by simp [List.append_assoc]))
  obtain ⟨e₁, e₂, r₁', r₂', hren₁, hren₂, hdisj⟩ := exists_renamings_varDisjoint_of_infinite r₁ r₂
  let σ₁' : α → L.Term α := fun x ↦ σ₁ (e₁.symm x)
  let σ₂' : α → L.Term α := fun x ↦ σ₂ (e₂.symm x)
  obtain ⟨hl₁, hr₁', hc₁⟩ := renaming_step_exists R b₁ r₁ r₁' e₁ hren₁ σ₁ hcond₁
  obtain ⟨hl₂, hr₂', hc₂⟩ := renaming_step_exists R b₂ r₂ r₂' e₂ hren₂ σ₂ hcond₂
  let τ : α → L.Term α := fun x ↦ if x ∈ r₁'.varFinset then σ₁' x else σ₂' x
  obtain ⟨hτ1l, hτ1r, hτ1c, hτ2l, hτ2r, hτ2c⟩ := combine_varDisjoint_subst r₁' r₂' hdisj σ₁' σ₂'
  rw [RewriteRule.isRenamingOf_iff] at hren₁; rcases hren₁ with rfl
  rcases hd_nv with ⟨hd_act', k, f, ts, hd_sub⟩
  have hd_act₁' : d ∈ (r₁.lhs.relabel e₁).activePositions R.μ :=
    (mem_activePositions_relabel_iff R.μ r₁.lhs e₁ d).mpr hd_act'
  let sub' : L.Term α := Term.func f (fun i ↦ (ts i).relabel e₁)
  have hd_sub₁' : (r₁.lhs.relabel e₁).subtermAt d = some sub' := by
    rw [subtermAt_relabel_eq, hd_sub]; rfl
  have hunif : sub'.subst τ = r₂'.lhs.subst τ := by
    have hs_d := Term.subtermAt_append_of_eq hsub₁ (q := d)
    rw [hsub₂, ← hl₁, Term.subtermAt_subst_of_eq hd_sub₁' σ₁', Option.some.injEq] at hs_d
    have hsub_τ : sub'.subst τ = sub'.subst σ₁' := by
      have h1 := Term.subtermAt_subst_of_eq hd_sub₁' τ
      rw [hτ1l, Term.subtermAt_subst_of_eq hd_sub₁' σ₁', Option.some.injEq] at h1; exact h1.symm
    rw [hsub_τ, ← hs_d, ← hl₂, ← hτ2l]
  obtain ⟨θ, hθ⟩ := Term.exists_termMGU_of_unifiable ⟨τ, hunif⟩
  obtain ⟨δ, hδ⟩ := hθ.2 τ hunif
  let lift₁ := if b₁ then RelAtom.toRM R else RelAtom.toEGTRS (α := α)
  let lift₂ := if b₂ then RelAtom.toRM R else RelAtom.toEGTRS (α := α)
  let r₁'' : RewriteRule L α :=
    ⟨r₁.lhs.relabel e₁, r₁.rhs.relabel e₁, r₁.cond.map (fun a ↦ a.relabel e₁)⟩
  let π : ConditionalPair L α := r₁''.mguCritPair r₂' lift₁ lift₂ d θ
  have hfn : (fun x ↦ (θ x).subst δ) = τ := funext hδ
  have hπ_sat : π.SatisfiesCond R δ := by
    rw [satisfiesCond_mguCritPair_iff]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rw [hfn]; have hres := (satisfies_fo_by_flag_congr R b₁ a (hτ1c a ha)).mpr (hc₁ a ha)
      cases b₁ <;> exact hres
    · rw [hfn]; have hres := (satisfies_fo_by_flag_congr R b₂ a (hτ2c a ha)).mpr (hc₂ a ha)
      cases b₂ <;> exact hres
  have hjoin_π := hccp π
    ⟨r₁, r₁'', r₂, e₁, e₂, hr₁, hr₂, rfl, r₂', hren₂, hdisj,
      d, ⟨hd_act₁', k, f, fun i ↦ (ts i).relabel e₁, hd_sub₁'⟩, sub', hd_sub₁', θ, hθ, rfl⟩
    δ hπ_sat
  have hlhs_eq : π.lhs.subst δ = (r₁.lhs.subst σ₁).replaceAt d (r₂.rhs.subst σ₂) := by
    simp only [π, RewriteRule.mguCritPair_def]; rw [Term.subst_subst, hfn,
      Term.replaceAt_subst (Term.activePositions_subset_positions R.μ _ hd_act₁'),
      hτ1l, hτ2r, hl₁, hr₂']
  have hrhs_eq : π.rhs.subst δ = r₁.rhs.subst σ₁ := by
    simp only [π, RewriteRule.mguCritPair_def]; rw [Term.subst_subst, hfn, hτ1r, hr₁']
  rw [hlhs_eq, hrhs_eq] at hjoin_π; rw [Term.replaceAt_append hsub₁]
  exact Relation.JoinableMod.symm (joinMod_replaceAt_of_active R hp₁ hjoin_π)

private lemma prefix_var_overlap_joinMod {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (b₁ b₂ : Bool)
    (hcvp : ∀ π ∈ cvpSet R.μ
        (if b₁ then R.rules else R.orientEquations)
        (if b₂ then R.cvpRewRel else cvpOrientedEqRel)
        (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS),
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    {s : L.Term α} {p₁ p₂ : TermPos}
    (hp₁ : p₁ ∈ s.activePositions R.μ) (hp₂ : p₂ ∈ s.activePositions R.μ)
    {r₁ r₂ : RewriteRule L α} {σ₁ σ₂ : α → L.Term α}
    (hr₁ : r₁ ∈ (if b₁ then R.rules else R.orientEquations))
    (hr₂ : r₂ ∈ (if b₂ then R.rules else R.orientEquations))
    (hsub₁ : s.subtermAt p₁ = some (r₁.lhs.subst σ₁))
    (hsub₂ : s.subtermAt p₂ = some (r₂.lhs.subst σ₂))
    (hcond₁ : ∀ a ∈ r₁.cond, (CondAtom.fo (if b₁ then a.toRM R else a.toEGTRS)).Satisfies R σ₁)
    (hcond₂ : ∀ a ∈ r₂.cond, (CondAtom.fo (if b₂ then a.toRM R else a.toEGTRS)).Satisfies R σ₂)
    {q v : TermPos} {x : α} (hq : q ∈ r₁.lhs.activeVarPositions R.μ x)
    (hp₂_eq : p₂ = p₁ ++ q ++ v) :
    Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)
      (s.replaceAt p₁ (r₁.rhs.subst σ₁)) (s.replaceAt p₂ (r₂.rhs.subst σ₂)) := by
  subst hp₂_eq
  have hact_qv : q ++ v ∈ (r₁.lhs.subst σ₁).activePositions R.μ := by
    have hact := (Term.activePositions_append_iff R.μ s p₁ (q ++ v)).mp
      (by simpa [List.append_assoc] using hp₂)
    rw [hsub₁] at hact; rcases hact.2 with ⟨w, hw, hdw⟩; cases hw; exact hdw
  have hact_v : v ∈ (σ₁ x).activePositions R.μ := by
    have hact := (Term.activePositions_append_iff R.μ (r₁.lhs.subst σ₁) q v).mp hact_qv
    rw [Term.subtermAt_subst_of_eq hq.2 σ₁] at hact; rcases hact.2 with ⟨w, hw, hvw⟩
    cases hw; exact hvw
  have hsub_v : (σ₁ x).subtermAt v = some (r₂.lhs.subst σ₂) := by
    have h1 := Term.subtermAt_append_of_eq hsub₁ (q := q ++ v); rw [List.append_assoc] at hsub₂
    rw [hsub₂, Term.subtermAt_append_of_eq (Term.subtermAt_subst_of_eq hq.2 σ₁)] at h1
    exact h1.symm
  let u := (σ₁ x).replaceAt v (r₂.rhs.subst σ₂)
  have hstep_x : stepRelByFlag R b₂ (σ₁ x) u :=
    (stepRelByFlag_iff_exists_pos R hnodep b₂ (σ₁ x) u).mpr
      ⟨v, hact_v, r₂, σ₂, hr₂, hsub_v, hcond₂, rfl⟩
  let relB := if b₂ then R.cvpRewRel else cvpOrientedEqRel
  let liftB := if b₁ then RelAtom.toRM R else RelAtom.toEGTRS (α := α)
  obtain ⟨x', hx', hcvp_mem⟩ := exists_mem_cvpSet_of_activeVar relB liftB hr₁ ⟨q, hq⟩ hq.1 hq.2
  let π : ConditionalPair L α := r₁.cvp relB liftB x x' q
  let σ : α → L.Term α := Function.update σ₁ x' u
  have hne_xx' : x ≠ x' := fun (h : x = x') ↦ hx' (h ▸ Finset.mem_union_left _
    (Finset.mem_union_left _ ((Term.mem_varFinset_iff_varPositions_nonempty r₁.lhs x).mpr
      ⟨q, hq.2⟩)))
  have hσ_not : ∀ y ∈ r₁.varFinset, σ y = σ₁ y := fun y hy ↦
    Function.update_of_ne (fun (h : y = x') ↦ hx' (h ▸ hy)) u σ₁
  have hσ_cond : ∀ a ∈ r₁.cond, a.subst σ = a.subst σ₁ := fun a ha ↦
    RelAtom.subst_eq_of_eq_on_varFinset a fun y hy ↦
      hσ_not y (Finset.mem_union_right _ (mem_foldr_relAtom_varFinset ha hy))
  have hx_eq : σ x = σ₁ x := Function.update_of_ne hne_xx' u σ₁
  have hx'_eq : σ x' = u := Function.update_self x' u σ₁
  have hsat : π.SatisfiesCond R σ := by
    rw [ConditionalPair.satisfiesCond_iff]; intro b hb
    simp only [π, RewriteRule.cvp_def, List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨a, ha, rfl⟩
    · cases b₂
      · simp only [relB, Bool.false_eq_true, ↓reduceIte, cvpOrientedEqRel_def,
          CondAtom.satisfies_orientedEq_iff, Term.subst, hx_eq, hx'_eq]; exact hstep_x
      · simp only [relB, ↓reduceIte, EGTRS.cvpRewRel_def, CondAtom.satisfies_fo_rewRel_iff,
          Term.subst, hx_eq, hx'_eq]; exact hstep_x
    · have hc := (satisfies_fo_by_flag_congr R b₁ a (hσ_cond a ha)).mpr (hcond₁ a ha)
      cases b₁ <;> exact hc
  have hjoin_π := hcvp π hcvp_mem σ hsat
  have hlhs_eq : π.lhs.subst σ = (r₁.lhs.subst σ₁).replaceAt q u := by
    simp only [π, RewriteRule.cvp_def]
    rw [Term.replaceAt_subst (Term.activePositions_subset_positions R.μ _ hq.1),
      Term.subst_eq_of_eq_on_varFinset
        (fun y hy ↦ hσ_not y (Finset.mem_union_left _ (Finset.mem_union_left _ hy)))]
    simp [Term.subst, hx'_eq]
  have hrhs_eq : π.rhs.subst σ = r₁.rhs.subst σ₁ :=
    Term.subst_eq_of_eq_on_varFinset
      (fun y hy ↦ hσ_not y (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
  rw [hlhs_eq, hrhs_eq] at hjoin_π
  have hrep₂ : s.replaceAt (p₁ ++ q ++ v) (r₂.rhs.subst σ₂) =
      s.replaceAt p₁ ((r₁.lhs.subst σ₁).replaceAt q u) := by
    rw [List.append_assoc, Term.replaceAt_append hsub₁,
      Term.replaceAt_append (Term.subtermAt_subst_of_eq hq.2 σ₁)]; rfl
  rw [hrep₂]; exact Relation.JoinableMod.symm (joinMod_replaceAt_of_active R hp₁ hjoin_π)

private lemma activePositions_subst_of_active {L : Language.{u, v}} {α β : Type*}
    (μ : ReplacementMap L) (t : L.Term α) (σ : α → L.Term β) {p : TermPos}
    (hp : p ∈ t.activePositions μ) : p ∈ (t.subst σ).activePositions μ := by
  induction p generalizing t with
  | nil => exact Term.nil_mem_activePositions μ _
  | cons i p ih =>
    cases t with
    | var x => exact absurd hp (Term.not_cons_mem_activePositions_var μ x i p)
    | func f ts =>
      obtain ⟨hi, hμ, hp'⟩ := (Term.cons_mem_activePositions_func μ f ts i p).mp hp
      exact (Term.cons_mem_activePositions_func μ f _ i p).mpr ⟨hi, hμ, ih (ts ⟨i, hi⟩) hp'⟩

private lemma prefix_overlap_joinMod {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (b₁ b₂ : Bool)
    (hccp : ∀ π ∈ mguCritPairSet R.μ
        (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS)
        (if b₂ then RelAtom.toRM R else RelAtom.toEGTRS)
        (if b₁ then R.rules else R.orientEquations)
        (if b₂ then R.rules else R.orientEquations),
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hcvp : ∀ π ∈ cvpSet R.μ
        (if b₁ then R.rules else R.orientEquations)
        (if b₂ then R.cvpRewRel else cvpOrientedEqRel)
        (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS),
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    {s : L.Term α} {p₁ p₂ : TermPos} (hpre : p₁ <+: p₂)
    (hp₁ : p₁ ∈ s.activePositions R.μ) (hp₂ : p₂ ∈ s.activePositions R.μ)
    {r₁ r₂ : RewriteRule L α} {σ₁ σ₂ : α → L.Term α}
    (hr₁ : r₁ ∈ (if b₁ then R.rules else R.orientEquations))
    (hr₂ : r₂ ∈ (if b₂ then R.rules else R.orientEquations))
    (hsub₁ : s.subtermAt p₁ = some (r₁.lhs.subst σ₁))
    (hsub₂ : s.subtermAt p₂ = some (r₂.lhs.subst σ₂))
    (hcond₁ : ∀ a ∈ r₁.cond, (CondAtom.fo (if b₁ then a.toRM R else a.toEGTRS)).Satisfies R σ₁)
    (hcond₂ : ∀ a ∈ r₂.cond, (CondAtom.fo (if b₂ then a.toRM R else a.toEGTRS)).Satisfies R σ₂) :
    Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)
      (s.replaceAt p₁ (r₁.rhs.subst σ₁)) (s.replaceAt p₂ (r₂.rhs.subst σ₂)) := by
  classical
  by_cases hvar : ∃ q x v, q ∈ r₁.lhs.activeVarPositions R.μ x ∧ p₂ = p₁ ++ q ++ v
  · rcases hvar with ⟨q, x, v, hq, hp₂_eq⟩
    exact prefix_var_overlap_joinMod R hnodep b₁ b₂ hcvp hp₁ hp₂ hr₁ hr₂ hsub₁ hsub₂
      hcond₁ hcond₂ hq hp₂_eq
  · push Not at hvar
    exact prefix_nonVar_overlap_joinMod R b₁ b₂ hccp hpre hp₁ hp₂ hr₁ hr₂ hsub₁ hsub₂
      hcond₁ hcond₂ (fun q u hq v ↦ hvar q u v hq)

private lemma mguCritPair_isModJoinable_of_locallyConfluent {L : Language.{u, v}} {α : Type w}
    {q : L.Term α → L.Term α → Prop}
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (b₁ b₂ : Bool)
    (hloc : ∀ s t₁ t₂, stepRelByFlag R b₁ s t₁ → stepRelByFlag R b₂ s t₂ →
      Relation.JoinMod R.EqMod q q t₁ t₂)
    {r₁ r₂ : RewriteRule L α} {e₁ e₂ : α ≃ α} {r₁' r₂' : RewriteRule L α}
    (hr₁ : r₁ ∈ (if b₁ then R.rules else R.orientEquations))
    (hr₂ : r₂ ∈ (if b₂ then R.rules else R.orientEquations))
    (hren₁ : r₁.IsRenamingOf r₁' e₁) (hren₂ : r₂.IsRenamingOf r₂' e₂)
    {p : TermPos} (hp : p ∈ r₁'.lhs.activeNonVarPositions R.μ)
    {sub : L.Term α} (hsub : r₁'.lhs.subtermAt p = some sub)
    {θ : α → L.Term α} (hθ : Term.IsMGU θ sub r₂'.lhs) :
    (r₁'.mguCritPair r₂'
      (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS)
      (if b₂ then RelAtom.toRM R else RelAtom.toEGTRS) p θ).IsModJoinable
      R R.EqMod q q := by
  intro σ hsat; rw [satisfiesCond_mguCritPair_iff] at hsat
  let σ' : α → L.Term α := fun x ↦ (θ x).subst σ
  let σ₁ : α → L.Term α := fun x ↦ σ' (e₁ x)
  let σ₂ : α → L.Term α := fun x ↦ σ' (e₂ x)
  rw [RewriteRule.isRenamingOf_iff] at hren₁ hren₂
  have h1l : r₁'.lhs.subst σ' = r₁.lhs.subst σ₁ := by rw [hren₁, Term.subst_relabel]; rfl
  have h1r : r₁'.rhs.subst σ' = r₁.rhs.subst σ₁ := by rw [hren₁, Term.subst_relabel]; rfl
  have h2l : r₂'.lhs.subst σ' = r₂.lhs.subst σ₂ := by rw [hren₂, Term.subst_relabel]; rfl
  have h2r : r₂'.rhs.subst σ' = r₂.rhs.subst σ₂ := by rw [hren₂, Term.subst_relabel]; rfl
  have hcond_ren : ∀ (b : Bool) (r r' : RewriteRule L α) (e : α ≃ α),
      r' = ⟨r.lhs.relabel e, r.rhs.relabel e, r.cond.map (fun a ↦ a.relabel e)⟩ →
      (∀ a ∈ r'.cond, (CondAtom.fo ((if b then RelAtom.toRM R else RelAtom.toEGTRS) a)).Satisfies R
        σ') →
      ∀ a ∈ r.cond, (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R
        (fun x ↦ σ' (e x)) := fun b r r' e hr' hs a ha ↦ by
    have ha' := hs (a.relabel e) (hr' ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
    have heq : (a.relabel e).subst σ' = a.subst (fun x ↦ σ' (e x)) := by
      simp only [RelAtom.subst_def, RelAtom.relabel_def, Term.subst_relabel]; rfl
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, CondAtom.satisfies_fo_toEGTRS_iff,
      CondAtom.satisfies_fo_toRM_iff] at ha' ⊢ <;> rwa [heq] at ha'
  have hjoin := hloc _ _ _
    ((stepRelByFlag_iff_exists_pos R hnodep b₁ _ _).mpr
      ⟨[], Term.nil_mem_activePositions _ _, r₁, σ₁, hr₁, Term.subtermAt_nil _,
        hcond_ren b₁ r₁ r₁' e₁ hren₁ hsat.1, (Term.replaceAt_nil _ _).symm⟩)
    ((stepRelByFlag_iff_exists_pos R hnodep b₂ _ _).mpr
      ⟨p, activePositions_subst_of_active R.μ r₁.lhs σ₁
          ((mem_activePositions_relabel_iff R.μ r₁.lhs e₁ p).mp
            (by have h := hp.1; rw [hren₁] at h; exact h)),
        r₂, σ₂, hr₂,
        by rw [← h1l, ← h2l, Term.subtermAt_subst_of_eq hsub σ', ← Term.subst_subst,
          ← Term.subst_subst, hθ.1],
        hcond_ren b₂ r₂ r₂' e₂ hren₂ hsat.2, rfl⟩)
  have hlhs : (r₁'.mguCritPair r₂'
      (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS)
      (if b₂ then RelAtom.toRM R else RelAtom.toEGTRS) p θ).lhs.subst σ =
      (r₁.lhs.subst σ₁).replaceAt p (r₂.rhs.subst σ₂) := by
    simp only [RewriteRule.mguCritPair_def]; rw [Term.subst_subst]
    change (r₁'.lhs.replaceAt p r₂'.rhs).subst σ' = _
    rw [Term.replaceAt_subst (Term.activePositions_subset_positions R.μ _ hp.1), h1l, h2r]
  have hrhs : (r₁'.mguCritPair r₂'
      (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS)
      (if b₂ then RelAtom.toRM R else RelAtom.toEGTRS) p θ).rhs.subst σ =
      r₁.rhs.subst σ₁ := by
    simp only [RewriteRule.mguCritPair_def]; rw [Term.subst_subst]; exact h1r
  rw [hlhs, hrhs]; exact Relation.joinMod_symm hjoin

private lemma cvp_isModJoinable_of_locallyConfluent {L : Language.{u, v}} {α : Type w}
    {q : L.Term α → L.Term α → Prop}
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (b₁ b₂ : Bool)
    (hloc : ∀ s t₁ t₂, stepRelByFlag R b₁ s t₁ → stepRelByFlag R b₂ s t₂ →
      Relation.JoinMod R.EqMod q q t₁ t₂)
    {r₁ : RewriteRule L α} (hr₁ : r₁ ∈ (if b₁ then R.rules else R.orientEquations))
    {x x' : α} {p : TermPos} (hp : p ∈ r₁.lhs.activePositions R.μ)
    (hsub : r₁.lhs.subtermAt p = some (Term.var x)) :
    (r₁.cvp (if b₂ then R.cvpRewRel else cvpOrientedEqRel)
      (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS) x x' p).IsModJoinable
      R R.EqMod q q := by
  intro σ hsat; rw [ConditionalPair.satisfiesCond_iff] at hsat
  have hstep_x : stepRelByFlag R b₂ (σ x) (σ x') := by
    have h0 := hsat _ (List.mem_cons_self ..)
    cases b₂
    · exact (CondAtom.satisfies_orientedEq_iff R (Term.var x) (Term.var x') σ).mp h0
    · exact (CondAtom.satisfies_fo_rewRel_iff R (Term.var x) (Term.var x') σ).mp h0
  have hjoin := hloc _ _ _
    ((stepRelByFlag_iff_exists_pos R hnodep b₁ _ _).mpr
      ⟨[], Term.nil_mem_activePositions _ _, r₁, σ, hr₁, Term.subtermAt_nil _,
        (fun a ha ↦ by
          have hm := hsat _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
          cases b₁ <;> exact hm),
        (Term.replaceAt_nil _ _).symm⟩)
    (Term.replaceAt_rel_of_active
      (by cases b₂ <;> [exact R.isMuPropagating_rewOrientedEq; exact R.isMuPropagating_rewRM])
      (activePositions_subst_of_active R.μ r₁.lhs σ hp)
      (Term.subtermAt_subst_of_eq hsub σ) hstep_x)
  have hlhs : (r₁.cvp (if b₂ then R.cvpRewRel else cvpOrientedEqRel)
      (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS) x x' p).lhs.subst σ =
      (r₁.lhs.subst σ).replaceAt p (σ x') := by
    simp only [RewriteRule.cvp_def,
      Term.replaceAt_subst (Term.activePositions_subset_positions R.μ _ hp)]; rfl
  rw [hlhs]; exact Relation.joinMod_symm hjoin

private lemma peak_joinMod_of_critPairs {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (b₁ b₂ : Bool)
    (hccp₁₂ : ∀ π ∈ mguCritPairSet R.μ
        (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS)
        (if b₂ then RelAtom.toRM R else RelAtom.toEGTRS)
        (if b₁ then R.rules else R.orientEquations)
        (if b₂ then R.rules else R.orientEquations),
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hccp₂₁ : ∀ π ∈ mguCritPairSet R.μ
        (if b₂ then RelAtom.toRM R else RelAtom.toEGTRS)
        (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS)
        (if b₂ then R.rules else R.orientEquations)
        (if b₁ then R.rules else R.orientEquations),
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hcvp₁₂ : ∀ π ∈ cvpSet R.μ
        (if b₁ then R.rules else R.orientEquations)
        (if b₂ then R.cvpRewRel else cvpOrientedEqRel)
        (if b₁ then RelAtom.toRM R else RelAtom.toEGTRS),
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hcvp₂₁ : ∀ π ∈ cvpSet R.μ
        (if b₂ then R.rules else R.orientEquations)
        (if b₁ then R.cvpRewRel else cvpOrientedEqRel)
        (if b₂ then RelAtom.toRM R else RelAtom.toEGTRS),
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    {s t₁ t₂ : L.Term α} (h₁ : stepRelByFlag R b₁ s t₁) (h₂ : stepRelByFlag R b₂ s t₂) :
    Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)
      t₁ t₂ := by
  rw [stepRelByFlag_iff_exists_pos R hnodep] at h₁ h₂
  rcases h₁ with ⟨p₁, hp₁, r₁, σ₁, hr₁, hsub₁, hcond₁, rfl⟩
  rcases h₂ with ⟨p₂, hp₂, r₂, σ₂, hr₂, hsub₂, hcond₂, rfl⟩
  rcases TermPos.prefix_or_disjoint p₁ p₂ with hpre | hpre | hdisj
  · exact prefix_overlap_joinMod R hnodep b₁ b₂ hccp₁₂ hcvp₁₂ hpre hp₁ hp₂ hr₁ hr₂
      hsub₁ hsub₂ hcond₁ hcond₂
  · exact Relation.JoinableMod.symm
      (prefix_overlap_joinMod R hnodep b₂ b₁ hccp₂₁ hcvp₂₁ hpre hp₂ hp₁ hr₂ hr₁
        hsub₂ hsub₁ hcond₂ hcond₁)
  · exact disjoint_peak_joinMod R hnodep b₁ b₂ hdisj hp₁ hp₂ hr₁ hr₂ hsub₁ hsub₂ hcond₁ hcond₂

/-- Exact characterization of Huet's property $\alpha$ for an EGTRS in terms of its rule-rule
conditional critical pairs and conditional variable pairs. -/
theorem hasPropertyAlpha_iff_ccp_cvp {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α] (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) :
    Relation.HasPropertyAlpha R.EqMod R.RewRM ↔
      (∀ π ∈ R.ccpRules,
        π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)) ∧
      (∀ π ∈ R.cvpRulesRew,
        π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
          :=
  ⟨fun halpha ↦
    ⟨by rintro π ⟨_, _, _, _, _, hr₁, hr₂, hren₁, _, hren₂, _, _, hp, _, hsub, _, hθ, rfl⟩
        exact mguCritPair_isModJoinable_of_locallyConfluent R hnodep true true halpha
          hr₁ hr₂ hren₁ hren₂ hp hsub hθ,
     by rintro π ⟨_, hr₁, _, _, _, hp, hsub, _, _, rfl⟩
        exact cvp_isModJoinable_of_locallyConfluent R hnodep true true halpha hr₁ hp hsub⟩,
   fun ⟨hccp, hcvp⟩ _ _ _ h₁ h₂ ↦
     peak_joinMod_of_critPairs R hnodep true true hccp hccp hcvp hcvp h₁ h₂⟩

/-- Exact characterization of Huet's property $\gamma$ for an EGTRS in terms of its equation-rule
and rule-equation conditional critical pairs and conditional variable pairs. -/
theorem hasPropertyGamma_iff_ccp_cvp {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α] (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) :
    Relation.HasPropertyGamma R.RewOrientedEq R.RewRM ↔
      (∀ π ∈ R.ccpEqRules,
        π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)) ∧
      (∀ π ∈ R.ccpRulesEq,
        π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)) ∧
      (∀ π ∈ R.cvpEqRew,
        π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)) ∧
      (∀ π ∈ R.cvpRulesOrientedEq,
        π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
          := by
  have heq_iff := R.eqMod_iff_reflTransGen_rewOrientedEq hnodep
  have : Std.Symm R.RewOrientedEq := R.rewOrientedEq_symm
  have : Std.Symm (Relation.ReflTransGen R.RewOrientedEq) := Relation.ReflTransGen.stdSymm
  refine ⟨fun hgamma ↦ ?_, fun ⟨hccpEqR, hccpREq, hcvpEqR, hcvpREq⟩ s t₁ t₂ h₁ h₂ ↦
    Relation.joinMod_mono_eqv (fun x y h ↦ (heq_iff x y).mp h)
      (peak_joinMod_of_critPairs R hnodep true false hccpREq hccpEqR hcvpREq hcvpEqR h₁ h₂)⟩
  have hloc_tf : ∀ s t₁ t₂, stepRelByFlag R true s t₁ → stepRelByFlag R false s t₂ →
      Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)
        t₁ t₂ := fun s t₁ t₂ h₁ h₂ ↦
    Relation.joinMod_mono_eqv (fun x y h ↦ (heq_iff x y).mpr h) (hgamma s t₁ t₂ h₁ h₂)
  have hloc_ft : ∀ s t₁ t₂, stepRelByFlag R false s t₁ → stepRelByFlag R true s t₂ →
      Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)
        t₁ t₂ := fun s t₁ t₂ h₁ h₂ ↦ Relation.JoinableMod.symm (hloc_tf s t₂ t₁ h₂ h₁)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro π ⟨_, _, _, _, _, hr₁, hr₂, hren₁, _, hren₂, _, _, hp, _, hsub, _, hθ, rfl⟩
    exact mguCritPair_isModJoinable_of_locallyConfluent R hnodep false true hloc_ft
      hr₁ hr₂ hren₁ hren₂ hp hsub hθ
  · rintro π ⟨_, _, _, _, _, hr₁, hr₂, hren₁, _, hren₂, _, _, hp, _, hsub, _, hθ, rfl⟩
    exact mguCritPair_isModJoinable_of_locallyConfluent R hnodep true false hloc_tf
      hr₁ hr₂ hren₁ hren₂ hp hsub hθ
  · rintro π ⟨_, hr₁, _, _, _, hp, hsub, _, _, rfl⟩
    exact cvp_isModJoinable_of_locallyConfluent R hnodep false true hloc_ft hr₁ hp hsub
  · rintro π ⟨_, hr₁, _, _, _, hp, hsub, _, _, rfl⟩
    exact cvp_isModJoinable_of_locallyConfluent R hnodep true false hloc_tf hr₁ hp hsub

end AlphaGammaCharacterization

/-! ### $E$-confluence and non-$E$-confluence criteria -/

section ConfluenceCriteria

/-- Under `E`-termination, joinability modulo `E` of all six canonical conditional critical and
variable pair sets implies the Church--Rosser property modulo `R.RewOrientedEq` with intermediate
relation `R.RewRM`. -/
theorem isChurchRosserModWith_rewRM_of_ccp_cvp_joinable {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α] (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hterm : R.IsETerminating)
    (hccpRules : ∀ π ∈ R.ccpRules,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hcvpRulesRew : ∀ π ∈ R.cvpRulesRew,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hccpEqRules : ∀ π ∈ R.ccpEqRules,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hccpRulesEq : ∀ π ∈ R.ccpRulesEq,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hcvpEqRew : ∀ π ∈ R.cvpEqRew,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hcvpRulesOrientedEq : ∀ π ∈ R.cvpRulesOrientedEq,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)) :
    Relation.IsChurchRosserModWith R.RewOrientedEq R.RewRM R.RewRM := by
  have heq_eq : R.EqMod = Relation.ReflTransGen R.RewOrientedEq := by
    funext a b; exact propext (R.eqMod_iff_reflTransGen_rewOrientedEq hnodep a b)
  have : Std.Symm R.RewOrientedEq := R.rewOrientedEq_symm
  have hterm_mod : Relation.IsTerminatingMod (Relation.ReflTransGen R.RewOrientedEq) R.RewRM := by
    rw [Relation.isTerminatingMod_iff, ← heq_eq, ← R.rewMod_eq_rewriteMod hnodep]; exact hterm
  exact isChurchRosserModWith_of_terminating_alpha_gamma
    (heq_eq ▸ R.fundamentalAssumption_rewRM hnodep) hterm_mod
    (heq_eq ▸ (R.hasPropertyAlpha_iff_ccp_cvp hnodep).mpr ⟨hccpRules, hcvpRulesRew⟩)
    ((R.hasPropertyGamma_iff_ccp_cvp hnodep).mpr
      ⟨hccpEqRules, hccpRulesEq, hcvpEqRew, hcvpRulesOrientedEq⟩)

/-- Huet-style $E$-confluence criterion: under $E$-termination, joinability modulo $E$ of all six
canonical conditional critical and variable pair sets implies $E$-confluence of `R`. -/
theorem isEConfluent_of_ccp_cvp_joinable {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α] (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hterm : R.IsETerminating)
    (hccpRules : ∀ π ∈ R.ccpRules,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hcvpRulesRew : ∀ π ∈ R.cvpRulesRew,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hccpEqRules : ∀ π ∈ R.ccpEqRules,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hccpRulesEq : ∀ π ∈ R.ccpRulesEq,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hcvpEqRew : ∀ π ∈ R.cvpEqRew,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM))
    (hcvpRulesOrientedEq : ∀ π ∈ R.cvpRulesOrientedEq,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)) :
    R.IsEConfluent := by
  have heq_eq : R.EqMod = Relation.ReflTransGen R.RewOrientedEq := by
    funext a b; exact propext (R.eqMod_iff_reflTransGen_rewOrientedEq hnodep a b)
  have : Std.Symm R.RewOrientedEq := R.rewOrientedEq_symm
  have hcrMod : Relation.IsChurchRosserMod R.RewOrientedEq R.RewRM :=
    (R.isChurchRosserModWith_rewRM_of_ccp_cvp_joinable hnodep hterm
      hccpRules hcvpRulesRew hccpEqRules hccpRulesEq hcvpEqRew hcvpRulesOrientedEq).mono
      (Relation.le_rewriteMod (e := Relation.ReflTransGen R.RewOrientedEq))
  have hconf := hcrMod.isConfluentMod
  rw [← heq_eq] at hconf
  intro t t₁ t₂ h₁ h₂
  rw [R.rewMod_eq_rewriteMod hnodep] at h₁ h₂ ⊢
  exact hconf t t₁ t₂ h₁ h₂

/-- Necessary condition for $E$-confluence: if any rule-rule conditional critical pair or
conditional variable pair fails joinability modulo $E$ along `R.RewMod`, then `R` is not
$E$-confluent. -/
theorem not_isEConfluent_of_nonJoinable_ccp_or_cvp {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hnon : ∃ π ∈ R.ccpRules ∪ R.cvpRulesRew,
      ¬ π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewMod)
          (Relation.ReflTransGen R.RewMod)) :
    ¬ R.IsEConfluent := by
  intro hconf
  have hloc : ∀ s t₁ t₂, stepRelByFlag R true s t₁ → stepRelByFlag R true s t₂ →
      Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewMod) (Relation.ReflTransGen R.RewMod)
        t₁ t₂ := fun s t₁ t₂ h₁ h₂ ↦
    hconf s t₁ t₂
      (.single ((R.rewMod_eq_rewriteMod hnodep) ▸ Relation.le_rewriteMod s t₁ h₁))
      (.single ((R.rewMod_eq_rewriteMod hnodep) ▸ Relation.le_rewriteMod s t₂ h₂))
  rcases hnon with ⟨_, hccp | hcvp, hnot⟩
  · rcases hccp with ⟨_, _, _, _, _, hr₁, hr₂, hren₁, _, hren₂, _, _, hp, _, hsub, _, hθ, rfl⟩
    exact hnot (mguCritPair_isModJoinable_of_locallyConfluent R hnodep true true hloc
      hr₁ hr₂ hren₁ hren₂ hp hsub hθ)
  · rcases hcvp with ⟨_, hr₁, _, _, _, hp, hsub, _, _, rfl⟩
    exact hnot (cvp_isModJoinable_of_locallyConfluent R hnodep true true hloc hr₁ hp hsub)

end ConfluenceCriteria

/-! ### CVP joinability criteria and sharp $\mu$-left-linear criterion -/

section CVPCriteria

private lemma satisfies_fo_update_of_isMuCompatible {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] (R : EGTRS L α) (b : Bool) {r : RewriteRule L α}
    (hcompat : r.IsMuCompatible R.μ) {x : α} (hx : x ∈ r.lhs.activeVars R.μ)
    (σ : α → L.Term α) (t : L.Term α)
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R σ) :
    ∀ a ∈ r.cond, (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R
      (Function.update σ x t) := fun a ha ↦
  (satisfies_fo_by_flag_congr R b a (RelAtom.subst_eq_of_eq_on_varFinset a fun y hy ↦
    Function.update_of_ne (fun (h : y = x) ↦
      (RewriteRule.isMuCompatible_iff_varFinset r R.μ).mp hcompat |>.2 a ha x (h ▸ hy) hx)
      t σ)).mpr (hcond a ha)

private lemma cvp_isModJoinable_aux {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] (R : EGTRS L α) (b : Bool)
    {r : RewriteRule L α} (hhom : r.IsLeftMuHomogeneous R.μ) (hcompat : r.IsMuCompatible R.μ)
    (q : L.Term α → L.Term α → Prop)
    (hstep_root : ∀ σ',
      (∀ a ∈ r.cond, (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R σ') →
      ∃ w, q (r.lhs.subst σ') w ∧ R.EqMod w (r.rhs.subst σ'))
    (hq_trans : ∀ {a b c}, Relation.ReflTransGen R.RewRM a b → q b c → q a c)
    {π : ConditionalPair L α}
    (hπ : π ∈ cvpSet R.μ {r} R.cvpRewRel (if b then RelAtom.toRM R else RelAtom.toEGTRS)) :
    π.IsModJoinable R R.EqMod q (Relation.ReflTransGen R.RewRM) := by
  rcases hπ with ⟨r₀, hr₀, x, hx, p, hp, hsub, x', _, rfl⟩
  obtain rfl : r₀ = r := hr₀
  intro σ hsat
  rw [ConditionalPair.satisfiesCond_iff] at hsat
  have hstep_x : R.RewRM (σ x) (σ x') :=
    (CondAtom.satisfies_fo_rewRel_iff R (Term.var x) (Term.var x') σ).mp
      (hsat _ (List.mem_cons_self ..))
  let σ' : α → L.Term α := Function.update σ x (σ x')
  have hcond' : ∀ a ∈ r₀.cond,
      (CondAtom.fo (if b then a.toRM R else a.toEGTRS)).Satisfies R σ' :=
    satisfies_fo_update_of_isMuCompatible R b hcompat hx σ (σ x') fun a ha ↦ by
      have hm := hsat _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
      cases b <;> exact hm
  have hlhs_red : Relation.ReflTransGen R.RewRM
      ((r₀.cvp R.cvpRewRel (if b then RelAtom.toRM R else RelAtom.toEGTRS) x x' p).lhs.subst σ)
      (r₀.lhs.subst σ') := by
    simp only [RewriteRule.cvp_def,
      Term.replaceAt_subst (Term.activePositions_subset_positions R.μ _ hp), Term.subst]
    exact Term.subst_replaceAt_reflTransGen_of_muHom R.isMuPropagating_rewRM hhom ⟨hp, hsub⟩
      hstep_x
  obtain ⟨w, hqw, heqw⟩ := hstep_root σ' hcond'
  exact ⟨w, r₀.rhs.subst σ', hq_trans hlhs_red hqw,
    Term.subst_reflTransGen_of_not_frozen R.isMuPropagating_rewRM
      (Set.disjoint_left.mp hcompat.1 hx)
      (by simp only [σ', Function.update_self]; exact .single hstep_x)
      (fun y hy ↦ (Function.update_of_ne hy (σ x') σ).symm),
    heqw⟩

/-- If a rewrite rule `r ∈ R.rules` is left-$\mu$-homogeneous and $\mu$-compatible, then every
conditional variable pair of `r` in `R.cvpRulesRew` is left-strictly joinable modulo `E` along
`R.RewRM`. -/
theorem cvpRulesRew_isModJoinable_of_muHom_muCompat {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] (R : EGTRS L α) {r : RewriteRule L α} (hr : r ∈ R.rules)
    (hhom : r.IsLeftMuHomogeneous R.μ) (hcompat : r.IsMuCompatible R.μ)
    {π : ConditionalPair L α} (hπ : π ∈ cvpSet R.μ {r} R.cvpRewRel (RelAtom.toRM R)) :
    π.IsModJoinable R R.EqMod (Relation.TransGen R.RewRM) (Relation.ReflTransGen R.RewRM) :=
  cvp_isModJoinable_aux R true hhom hcompat (Relation.TransGen R.RewRM)
    (fun σ' hcond' ↦ ⟨r.rhs.subst σ', .single ((R.rewRM_iff_exists_activePos _ _).mpr
      ⟨[], Term.nil_mem_activePositions _ _, r, σ', hr, Term.subtermAt_nil _,
        fun a ha ↦ hcond' a ha, (Term.replaceAt_nil _ _).symm⟩), Std.Refl.refl _⟩)
    (fun hab hbc ↦ Relation.TransGen.trans_right hab hbc) hπ

/-- If an oriented equation `e ∈ R.orientEquations` is left-$\mu$-homogeneous and $\mu$-compatible,
then every conditional variable pair of `e` in `R.cvpEqRew` is joinable modulo `E` along
`R.RewRM`. -/
theorem cvpEqRew_isModJoinable_of_muHom_muCompat {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    {e : RewriteRule L α} (he : e ∈ R.orientEquations)
    (hhom : e.IsLeftMuHomogeneous R.μ) (hcompat : e.IsMuCompatible R.μ)
    {π : ConditionalPair L α} (hπ : π ∈ cvpSet R.μ {e} R.cvpRewRel RelAtom.toEGTRS) :
    π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM) :=
  cvp_isModJoinable_aux R false hhom hcompat (Relation.ReflTransGen R.RewRM)
    (fun σ' hcond' ↦ ⟨e.lhs.subst σ', .refl,
      (R.eqMod_iff_reflTransGen_rewOrientedEq hnodep _ _).mpr (.single
        ((R.rewOrientedEq_iff_exists_activePos hnodep _ _).mpr
          ⟨[], Term.nil_mem_activePositions _ _, e, σ', he, Term.subtermAt_nil _,
            fun a ha ↦ hcond' a ha, (Term.replaceAt_nil _ _).symm⟩))⟩)
    (fun hab hbc ↦ hab.trans hbc) hπ

/-- If a rewrite rule `r ∈ R.rules` is $\mu$-left-linear, left-$\mu$-homogeneous, and
$\mu$-compatible, then every conditional variable pair of `r` in `R.cvpRulesOrientedEq` is
joinable modulo `E` along `R.RewRM`. -/
theorem cvpRulesOrientedEq_isModJoinable_of_muLeftLinear_muHom_muCompat
    {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    {r : RewriteRule L α} (hr : r ∈ R.rules) (hlin : r.IsMuLeftLinear R.μ)
    (hhom : r.IsLeftMuHomogeneous R.μ) (hcompat : r.IsMuCompatible R.μ)
    {π : ConditionalPair L α}
    (hπ : π ∈ cvpSet R.μ {r} cvpOrientedEqRel (RelAtom.toRM R)) :
    π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM) := by
  rcases hπ with ⟨r₀, hr₀, x, hx, p, hp, hsub, x', _, rfl⟩
  obtain rfl : r₀ = r := hr₀
  intro σ hsat
  rw [satisfiesCond_cvp_rewOrientedEq_iff] at hsat
  rcases hsat with ⟨hstep_x, hcond⟩
  let σ' : α → L.Term α := Function.update σ x (σ x')
  have hcond' := satisfies_fo_update_of_isMuCompatible R true hcompat hx σ (σ x')
    (fun a ha ↦ (CondAtom.satisfies_fo_toRM_iff R a σ).mpr (hcond a ha))
  have hlhs_eq : (r₀.cvp cvpOrientedEqRel (RelAtom.toRM R) x x' p).lhs.subst σ =
      r₀.lhs.subst σ' := by
    simp only [RewriteRule.cvp_def,
      Term.replaceAt_subst (Term.activePositions_subset_positions R.μ _ hp), Term.subst]
    exact Term.subst_replaceAt_eq_of_unique_varPos hlin hhom ⟨hp, hsub⟩ rfl
  have hroot : R.RewRM (r₀.lhs.subst σ') (r₀.rhs.subst σ') :=
    (R.rewRM_iff_exists_activePos _ _).mpr
      ⟨[], Term.nil_mem_activePositions _ _, r₀, σ', hr, Term.subtermAt_nil _,
        hcond', (Term.replaceAt_nil _ _).symm⟩
  have heq_rhs : R.EqMod (r₀.rhs.subst σ) (r₀.rhs.subst σ') := by
    have hrtg := Term.subst_reflTransGen_of_not_frozen (σ' := σ') R.isMuPropagating_eqMod
      (Set.disjoint_left.mp hcompat.1 hx)
      (by simp only [σ', Function.update_self]
          exact .single ((R.eqMod_iff_reflTransGen_rewOrientedEq hnodep _ _).mpr (.single hstep_x)))
      (fun y hy ↦ (Function.update_of_ne hy (σ x') σ).symm)
    exact Relation.ReflTransGen.trans_induction_on hrtg (fun a ↦ Std.Refl.refl a)
      (fun h ↦ h) (fun _ _ h₁ h₂ ↦ trans_of R.EqMod h₁ h₂)
  rw [hlhs_eq]
  exact ⟨r₀.rhs.subst σ', r₀.rhs.subst σ, .single hroot, .refl, symm_of R.EqMod heq_rhs⟩

/-- Sharp $\mu$-left-linear $E$-confluence criterion: under $E$-termination, if all rules in
`R.rules` are $\mu$-left-linear, left-$\mu$-homogeneous, and $\mu$-compatible, all oriented
equations in `R.orientEquations` are left-$\mu$-homogeneous and $\mu$-compatible, and all
conditional critical pairs in `R.ccpRules ∪ R.ccpEqRules ∪ R.ccpRulesEq` are joinable modulo `E`
along `R.RewRM`, then `R` is $E$-confluent. -/
theorem isEConfluent_of_muLeftLinear_muHom_ccp_joinable {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α] (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hterm : R.IsETerminating)
    (hrules : ∀ r ∈ R.rules,
      r.IsMuLeftLinear R.μ ∧ r.IsLeftMuHomogeneous R.μ ∧ r.IsMuCompatible R.μ)
    (heqs : ∀ e ∈ R.orientEquations, e.IsLeftMuHomogeneous R.μ ∧ e.IsMuCompatible R.μ)
    (hccp : ∀ π ∈ R.ccpRules ∪ R.ccpEqRules ∪ R.ccpRulesEq,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)) :
    R.IsEConfluent :=
  R.isEConfluent_of_ccp_cvp_joinable hnodep hterm
    (fun π hπ ↦ hccp π (Or.inl (Or.inl hπ)))
    (fun _ ⟨r, hr, hrest⟩ ↦ ConditionalPair.IsModJoinable.mono
      (fun _ _ h ↦ h.to_reflTransGen) (fun _ _ h ↦ h)
      (R.cvpRulesRew_isModJoinable_of_muHom_muCompat hr (hrules r hr).2.1 (hrules r hr).2.2
        ⟨r, rfl, hrest⟩))
    (fun π hπ ↦ hccp π (Or.inl (Or.inr hπ)))
    (fun π hπ ↦ hccp π (Or.inr hπ))
    (fun _ ⟨e, he, hrest⟩ ↦ R.cvpEqRew_isModJoinable_of_muHom_muCompat hnodep he
      (heqs e he).1 (heqs e he).2 ⟨e, rfl, hrest⟩)
    (fun _ ⟨r, hr, hrest⟩ ↦ R.cvpRulesOrientedEq_isModJoinable_of_muLeftLinear_muHom_muCompat
      hnodep hr (hrules r hr).1 (hrules r hr).2.1 (hrules r hr).2.2 ⟨r, rfl, hrest⟩)

/-- Specialization of the $\mu$-left-linear $E$-confluence criterion to the top replacement map
`R.μ = ReplacementMap.top L`, where left-$\mu$-homogeneity holds automatically. -/
theorem isEConfluent_of_top_leftLinear_ccp_joinable {L : Language.{u, v}} {α : Type w}
    [DecidableEq α] [Infinite α] (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hμ : (fun {k} ↦ R.μ (k := k)) = (ReplacementMap.top L : ReplacementMap L))
    (hterm : R.IsETerminating)
    (hrules : ∀ r ∈ R.rules, r.IsMuLeftLinear R.μ ∧ r.IsMuCompatible R.μ)
    (heqs : ∀ e ∈ R.orientEquations, e.IsMuCompatible R.μ)
    (hccp : ∀ π ∈ R.ccpRules ∪ R.ccpEqRules ∪ R.ccpRulesEq,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)) :
    R.IsEConfluent :=
  R.isEConfluent_of_muLeftLinear_muHom_ccp_joinable hnodep hterm
    (fun r hr ↦ ⟨(hrules r hr).1,
      by rw [RewriteRule.isLeftMuHomogeneous_iff, hμ]; exact Term.isMuHomogeneous_top r.lhs,
      (hrules r hr).2⟩)
    (fun e he ↦ ⟨by rw [RewriteRule.isLeftMuHomogeneous_iff, hμ]; exact Term.isMuHomogeneous_top _,
      heqs e he⟩)
    hccp

end CVPCriteria

end EGTRS

/-! ### Sharpness witness: necessity of left-$\mu$-homogeneity when $\mu \ne \top$ -/

section SharpnessWitness

/-- Sharpness witness for the $\mu$-left-linear $E$-confluence criterion: there exists a
finite-signature EGTRS (`f(x, x) → g(x)`, `a → b`, `μ(f) = {0}`, `μ(g) = {0}`, `E = ∅`, `α = ℕ`)
that is `E`-terminating, whose conditional critical pairs are all joinable modulo `E`, and whose
rules are all $\mu$-left-linear and $\mu$-compatible, yet is not $E$-confluent because
`f(x, x) → g(x)` is not left-$\mu$-homogeneous. -/
theorem exists_muLeftLinear_muCompat_not_isEConfluent :
    ∃ (L : Language.{0, 0}) (R : EGTRS L ℕ),
      ¬ R.DependsOnRules R.eqRel ∧
      R.IsETerminating ∧
      (∀ r ∈ R.rules, r.IsMuLeftLinear R.μ ∧ r.IsMuCompatible R.μ) ∧
      (∀ e ∈ R.orientEquations, e.IsLeftMuHomogeneous R.μ ∧ e.IsMuCompatible R.μ) ∧
      (∀ π ∈ R.ccpRules,
        π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)) ∧
      R.ccpEqRules = ∅ ∧
      R.ccpRulesEq = ∅ ∧
      ¬ R.IsEConfluent := by
  let L : Language.{0, 0} :=
    { Functions := fun | 0 => Fin 2 | 1 | 2 => PUnit | _ => PEmpty
      Relations := fun | 2 => Fin 3 | _ => PEmpty }
  let μ : ReplacementMap L := fun {k} _ ↦ match k with | 1 | 2 => {0} | _ => ∅
  let ca : L.Term ℕ := Term.func (L := L) (l := 0) (0 : Fin 2) Fin.elim0
  let cb : L.Term ℕ := Term.func (L := L) (l := 0) (1 : Fin 2) Fin.elim0
  let mkG (t : L.Term ℕ) : L.Term ℕ := Term.func (L := L) (l := 1) PUnit.unit ![t]
  let mkF (s t : L.Term ℕ) : L.Term ℕ := Term.func (L := L) (l := 2) PUnit.unit ![s, t]
  let ruleF : RewriteRule L ℕ := ⟨mkF (Term.var 0) (Term.var 0), mkG (Term.var 0), []⟩
  let ruleA : RewriteRule L ℕ := ⟨ca, cb, []⟩
  let R : EGTRS L ℕ :=
    { eqRel := (0 : Fin 3), rewRel := (1 : Fin 3), rewsRel := (2 : Fin 3)
      distinguished_ne := ⟨fun h ↦ absurd (congrArg Fin.val h) (by decide),
        fun h ↦ absurd (congrArg Fin.val h) (by decide),
        fun h ↦ absurd (congrArg Fin.val h) (by decide)⟩
      μ := μ, equations := ∅, clauses := ∅, clauses_head_ne := fun _ h ↦ nomatch h
      rules := {ruleF, ruleA}
      rules_lhs_not_var := by rintro r (rfl | rfl) ⟨_, hx⟩ <;> cases hx }
  have hfin0 : ∀ (f g : Fin 0 → L.Term ℕ), f = g := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
  have hfin1 : ∀ (f g : Fin 1 → L.Term ℕ), f 0 = g 0 → f = g := fun _ _ h0 ↦
    funext fun | ⟨0, _⟩ => h0 | ⟨_ + 1, h⟩ => absurd h (by omega)
  have hfin2 : ∀ (f g : Fin 2 → L.Term ℕ), f 0 = g 0 → f 1 = g 1 → f = g := fun _ _ h0 h1 ↦
    funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, h⟩ => absurd h (by omega)
  let meas : L.Term ℕ → ℕ := Term.rec (fun _ ↦ 0) fun {k} fn _ ih ↦
    match k, fn with
    | 0, c => if (c : Fin 2).val = 0 then 1 else 0
    | 1, _ => ih 0
    | 2, _ => ih 0 + ih 1 + 1
    | _ + 3, f => PEmpty.elim f
  have hmeas_rep : ∀ {s u : L.Term ℕ} {p : TermPos},
      p ∈ s.activePositions μ → (∀ w, s.subtermAt p = some w → meas u < meas w) →
      meas (s.replaceAt p u) < meas s := fun {s u p} hp hsub ↦ by
    induction p generalizing s with
    | nil => rw [Term.replaceAt_nil]; exact hsub s (Term.subtermAt_nil s)
    | cons i p ih =>
      cases s with
      | var x => exact absurd hp (Term.not_cons_mem_activePositions_var μ x i p)
      | @func k fn ts =>
        obtain ⟨hi, hμ, hp'⟩ := (Term.cons_mem_activePositions_func μ fn ts i p).mp hp
        match k with
        | 0 => exact absurd hi (by omega)
        | 1 =>
          obtain rfl : i = 0 := by omega
          have hlt := ih hp' fun w hw ↦ hsub w (by simpa [Term.subtermAt_func_cons, hi] using hw)
          rw [Term.replaceAt_func_cons]; split_ifs; exact hlt
        | 2 =>
          obtain rfl : i = 0 := congrArg Fin.val (hμ : (⟨i, hi⟩ : Fin 2) ∈ ({(0 : Fin 2)} : Set _))
          have hlt := ih hp' fun w hw ↦ hsub w (by simpa [Term.subtermAt_func_cons, hi] using hw)
          rw [Term.replaceAt_func_cons]; split_ifs
          have h0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
          have hlt' : meas ((ts 0).replaceAt p u) < meas (ts 0) := by simpa [h0] using hlt
          change meas (Function.update ts ⟨0, hi⟩ ((ts 0).replaceAt p u) 0) +
              meas (Function.update ts ⟨0, hi⟩ ((ts 0).replaceAt p u) 1) + 1 <
            meas (ts 0) + meas (ts 1) + 1
          rw [h0, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; omega
        | _ + 3 => exact PEmpty.elim fn
  have hnodep : ¬ R.DependsOnRules R.eqRel := fun hdep ↦ by
    have hgen : ∀ {k : ℕ} {r : L.Relations k}, R.DependsOnRules r →
        (∃ h : k = 2, h ▸ r = R.rewRel) ∨ (∃ h : k = 2, h ▸ r = R.rewsRel) := fun hr ↦ by
      induction hr with
      | rew => exact Or.inl ⟨rfl, rfl⟩ | rews => exact Or.inr ⟨rfl, rfl⟩
      | clause hc _ _ _ => rcases hc with ⟨_, ⟨⟩, _⟩ | hcH; cases hcH
    rcases hgen hdep with ⟨_, h⟩ | ⟨_, h⟩
    · exact R.distinguished_ne.1 h
    · exact R.distinguished_ne.2.1 h
  have heqMod_eq : ∀ {s t : L.Term ℕ}, R.EqMod s t → s = t := fun {s t} h ↦ by
    induction (R.eqMod_iff_reflTransGen_rewOrientedEq hnodep s t).mp h with
    | refl => rfl
    | tail _ hstep _ =>
      rcases (R.rewOrientedEq_iff_exists_activePos hnodep _ _).mp hstep with ⟨_, _, _, _, he, _⟩
      rcases (R.mem_orientEquations_iff _).mp he with he | he <;>
        exact absurd he (Set.notMem_empty _)
  have hrewRM_lt : ∀ {s t : L.Term ℕ}, R.RewRM s t → meas t < meas s := fun {s t} h ↦ by
    rcases (R.rewRM_iff_exists_activePos s t).mp h with ⟨p, hp, r, σ, hr, hsub, _, rfl⟩
    refine hmeas_rep hp fun w hw ↦ ?_; rw [hsub, Option.some.injEq] at hw; subst hw
    rcases hr with rfl | rfl
    · exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    · exact Nat.zero_lt_one
  have hterm : R.IsETerminating := by
    rw [EGTRS.isETerminating_iff, R.rewMod_eq_rewriteMod hnodep]
    refine Relation.isTerminating_iff.mpr (Subrelation.wf (fun h ↦ ?_) (measure meas).wf)
    rw [Relation.rewriteMod_iff] at h; rcases h with ⟨s', t', he1, hrm, he2⟩
    rw [heqMod_eq he1, ← heqMod_eq he2]; exact hrewRM_lt hrm
  have hrules : ∀ r ∈ R.rules, r.IsMuLeftLinear R.μ ∧ r.IsMuCompatible R.μ := by
    rintro r (rfl | rfl)
    · refine ⟨fun x p q hp hq ↦ ?_, ⟨?_, fun _ ha ↦ nomatch ha⟩⟩
      · have hact_eq : ∀ u ∈ ruleF.lhs.activeVarPositions R.μ x, u = [0] := fun u hu ↦ by
          cases u with
          | nil => simp [ruleF, mkF] at hu
          | cons i u' =>
            obtain ⟨hi, hμ, hu'⟩ :=
              (Term.cons_mem_activePositions_func μ (k := 2) PUnit.unit _ i u').mp hu.1
            obtain rfl : i = 0 := congrArg Fin.val (hμ : (⟨i, hi⟩ : Fin 2) ∈ ({0} : Set (Fin 2)))
            cases u' with
            | nil => rfl
            | cons j u'' => exact absurd hu' (Term.not_cons_mem_activePositions_var μ 0 j u'')
        rw [hact_eq p hp, hact_eq q hq]
      · rw [Set.disjoint_left]; intro x _ ⟨p, hp, hsub⟩
        cases p with
        | nil => exact hp.2 (Term.nil_mem_activePositions _ _)
        | cons i p' =>
          have hsub' := hsub; simp only [ruleF, mkG, Term.subtermAt_func_cons] at hsub'
          split at hsub'
          · rename_i hi; obtain rfl : i = 0 := by omega
            cases p' with
            | nil =>
              exact hp.2 ((Term.cons_mem_activePositions_func μ (k := 1) PUnit.unit _ 0 []).mpr
                ⟨by decide, by change (0 : Fin 1) ∈ ({0} : Set (Fin 1)); simp,
                  Term.nil_mem_activePositions _ _⟩)
            | cons _ _ => cases hsub'
          · cases hsub'
    · refine ⟨fun x p q hp _ ↦ ?_, ⟨?_, fun _ ha ↦ nomatch ha⟩⟩
      · cases p with
        | nil => cases hp.2
        | cons i p' =>
          exact absurd
            ((Term.cons_mem_activePositions_func μ (k := 0) (0 : Fin 2) _ i p').mp hp.1).1
            (by omega)
      · rw [Set.disjoint_left]; intro x ⟨p, hp, hvp⟩
        cases p with
        | nil => cases hvp
        | cons i p' =>
          exact absurd
            ((Term.cons_mem_activePositions_func μ (k := 0) (0 : Fin 2) _ i p').mp hp).1
            (by omega)
  have hccp_join : ∀ π ∈ R.ccpRules,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRM) (Relation.ReflTransGen R.RewRM)
        := fun π hπ ↦ ConditionalPair.isModJoinable_of_isTrivial <| by
    rcases hπ with ⟨r₁, r₁', r₂, e₁, e₂, hr₁, hr₂, hren₁, r₂', hren₂, _,
      p, hp, sub, hsub, θ, hθ, rfl⟩
    rw [RewriteRule.isRenamingOf_iff] at hren₁ hren₂
    have hp_nil : p = [] := by
      rw [hren₁] at hp
      cases p with
      | nil => rfl
      | cons i p' =>
        exfalso
        rcases hr₁ with rfl | rfl
        · obtain ⟨hi, hμ, _⟩ :=
            (Term.cons_mem_activePositions_func μ (k := 2) PUnit.unit _ i p').mp hp.1
          obtain rfl : i = 0 :=
            congrArg Fin.val (hμ : (⟨i, hi⟩ : Fin 2) ∈ ({(0 : Fin 2)} : Set _))
          rcases hp.2 with ⟨k, fn, ts, hts⟩
          change (if h : 0 < 2 then (Term.var (e₁ 0)).subtermAt p' else none) =
            some (Term.func fn ts) at hts
          split_ifs at hts; cases p' <;> cases hts
        · exact absurd
            ((Term.cons_mem_activePositions_func μ (k := 0) (0 : Fin 2) _ i p').mp hp.1).1
            (by omega)
    subst hp_nil; rw [hren₁] at hsub; simp only [Term.subtermAt_nil, Option.some.injEq] at hsub
    subst hsub
    have hunif : (r₁.lhs.relabel e₁).subst θ = (r₂.lhs.relabel e₂).subst θ := by
      simpa [hren₂] using hθ.1
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · have h0 : θ (e₁ 0) = θ (e₂ 0) :=
        congrArg (fun t ↦ match t with | Term.func (l := 2) _ ts => ts 0 | _ => ca) hunif
      simp only [ConditionalPair.isTrivial_iff, RewriteRule.mguCritPair_def, Term.replaceAt_nil,
        hren₁, hren₂, ruleF, mkG, Term.relabel, Term.subst]
      exact congrArg (Term.func (L := L) (l := 1) PUnit.unit) (hfin1 _ _ h0.symm)
    · simp only [ruleF, mkF, ruleA, ca, Term.relabel, Term.subst] at hunif; cases hunif
    · simp only [ruleA, ca, ruleF, mkF, Term.relabel, Term.subst] at hunif; cases hunif
    · simp only [ConditionalPair.isTrivial_iff, RewriteRule.mguCritPair_def, Term.replaceAt_nil,
        hren₁, hren₂, ruleA, cb, Term.relabel, Term.subst]
      exact congrArg (Term.func (L := L) (l := 0) (1 : Fin 2)) (hfin0 _ _)
  have hccpEq : R.ccpEqRules = ∅ := by
    ext π; simp only [EGTRS.mem_ccpEqRules_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _, _, _, hr₁, _⟩
    rcases (R.mem_orientEquations_iff _).mp hr₁ with h | h <;> exact absurd h (Set.notMem_empty _)
  have hccpRulesEq : R.ccpRulesEq = ∅ := by
    ext π; simp only [EGTRS.mem_ccpRulesEq_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _, _, _, _, hr₂, _⟩
    rcases (R.mem_orientEquations_iff _).mp hr₂ with h | h <;> exact absurd h (Set.notMem_empty _)
  have hnot_conf : ¬ R.IsEConfluent := by
    intro hconf
    have hrew_step : ∀ (r : RewriteRule L ℕ), r ∈ R.rules → r.cond = [] →
        ∀ (σ : ℕ → L.Term ℕ) (s u v : L.Term ℕ) (p : TermPos),
          p ∈ s.activePositions R.μ → s.subtermAt p = some u → u = r.lhs.subst σ →
          v = s.replaceAt p (r.rhs.subst σ) → R.RewRM s v := fun r hr hc σ s u v p hp hs hu hv ↦
      (R.rewRM_iff_exists_activePos s v).mpr ⟨p, hp, r, σ, hr, hu ▸ hs,
        (fun a ha ↦ by rw [hc] at ha; cases ha), hv⟩
    have hno_cb : ∀ r (σ : ℕ → L.Term ℕ), r ∈ R.rules → cb ≠ r.lhs.subst σ := by
      rintro r σ (rfl | rfl) h
      · dsimp [cb, ruleF, mkF] at h; cases h
      · have hval : (1 : Fin 2) = 0 := congrArg (fun t ↦ match t with
          | @Term.func _ _ 0 c _ => (c : Fin 2) | _ => (0 : Fin 2)) h
        exact absurd hval (by decide)
    have hnf_cb : ∀ u, ¬ R.RewRM cb u := fun u h ↦ by
      rcases (R.rewRM_iff_exists_activePos cb u).mp h with ⟨p, hp, r, σ, hr, hsub, _, _⟩
      cases p with
      | nil => exact hno_cb r σ hr (Option.some.inj hsub)
      | cons i p' =>
        exact absurd ((Term.cons_mem_activePositions_func μ (k := 0) (1 : Fin 2) _ i p').mp hp).1
          (by omega)
    have hnf_F : ∀ u, ¬ R.RewRM (mkF cb ca) u := fun u h ↦ by
      rcases (R.rewRM_iff_exists_activePos (mkF cb ca) u).mp h with ⟨p, hp, r, σ, hr, hsub, _, _⟩
      cases p with
      | nil =>
        simp only [mkF, Term.subtermAt_nil, Option.some.injEq] at hsub
        rcases hr with rfl | rfl
        · exact hno_cb ruleA σ (Or.inr rfl)
            (((congrArg (fun t ↦ match t with | @Term.func _ _ 2 _ ts => ts 0 | _ => ca) hsub).trans
              (congrArg (fun t ↦ match t with | @Term.func _ _ 2 _ ts => ts 1 | _ => ca)
                hsub).symm).trans
              (congrArg (Term.func (L := L) (l := 0) (0 : Fin 2)) (hfin0 _ _)))
        · cases hsub
      | cons i p' =>
        obtain ⟨hi, hμ, hp'⟩ :=
          (Term.cons_mem_activePositions_func μ (k := 2) PUnit.unit _ i p').mp hp
        obtain rfl : i = 0 := congrArg Fin.val (hμ : (⟨i, hi⟩ : Fin 2) ∈ ({(0 : Fin 2)} : Set _))
        exact hnf_cb _ (hrew_step r hr (by rcases hr with rfl | rfl <;> rfl) σ cb _ _ p'
          hp' (by simpa [mkF, Term.subtermAt_func_cons, hi] using hsub) rfl rfl)
    have hnf_G : ∀ u, ¬ R.RewRM (mkG cb) u := fun u h ↦ by
      rcases (R.rewRM_iff_exists_activePos (mkG cb) u).mp h with ⟨p, hp, r, σ, hr, hsub, _, _⟩
      cases p with
      | nil =>
        simp only [mkG, Term.subtermAt_nil, Option.some.injEq] at hsub
        rcases hr with rfl | rfl <;> cases hsub
      | cons i p' =>
        obtain ⟨hi, _, hp'⟩ :=
          (Term.cons_mem_activePositions_func μ (k := 1) PUnit.unit _ i p').mp hp
        obtain rfl : i = 0 := by omega
        exact hnf_cb _ (hrew_step r hr (by rcases hr with rfl | rfl <;> rfl) σ cb _ _ p'
          hp' (by simpa [mkG, Term.subtermAt_func_cons, hi] using hsub) rfl rfl)
    have hnf_mod : ∀ {t u : L.Term ℕ}, (∀ v, ¬ R.RewRM t v) →
        Relation.ReflTransGen R.RewMod t u → u = t := fun {t u} hnf h ↦ by
      rw [R.rewMod_eq_rewriteMod hnodep] at h
      induction h with
      | refl => rfl
      | tail _ hstep ih =>
        rw [ih, Relation.rewriteMod_iff] at hstep
        rcases hstep with ⟨s', t', he1, hrm, _⟩
        rw [← heqMod_eq he1] at hrm; exact False.elim (hnf t' hrm)
    have hstep1 : R.RewRM (mkF ca ca) (mkG ca) :=
      hrew_step ruleF (Or.inl rfl) rfl (fun _ ↦ ca) (mkF ca ca) (mkF ca ca) (mkG ca) []
        (Term.nil_mem_activePositions _ _) (Term.subtermAt_nil _)
        (congrArg (Term.func (L := L) (l := 2) PUnit.unit) (hfin2 _ _ rfl rfl))
        (by rw [Term.replaceAt_nil]
            exact congrArg (Term.func (L := L) (l := 1) PUnit.unit) (hfin1 _ _ rfl))
    have hstepA : R.RewRM ca cb :=
      hrew_step ruleA (Or.inr rfl) rfl (fun _ ↦ ca) ca ca cb []
        (Term.nil_mem_activePositions _ _) (Term.subtermAt_nil _)
        (congrArg (Term.func (L := L) (l := 0) (0 : Fin 2)) (hfin0 _ _))
        (by rw [Term.replaceAt_nil]
            exact congrArg (Term.func (L := L) (l := 0) (1 : Fin 2)) (hfin0 _ _))
    have hrepG : (mkG ca).replaceAt [0] cb = mkG cb := by
      simp only [mkG, Term.replaceAt_func_cons, show (0 : ℕ) < 1 by decide, dite_true,
        Term.replaceAt_nil]
      exact congrArg (Term.func (L := L) (l := 1) PUnit.unit) (hfin1 _ _ (by simp))
    have hrepF : (mkF ca ca).replaceAt [0] cb = mkF cb ca := by
      simp only [mkF, Term.replaceAt_func_cons, show (0 : ℕ) < 2 by decide, dite_true,
        Term.replaceAt_nil]
      exact congrArg (Term.func (L := L) (l := 2) PUnit.unit) (hfin2 _ _ (by simp) (by simp))
    have hmG : R.RewMod (mkG ca) (mkG cb) :=
      R.rewMod_eq_rewriteMod hnodep ▸ Relation.le_rewriteMod _ _
        (hrepG ▸ Term.replaceAt_rel_of_active R.isMuPropagating_rewRM
          ((Term.cons_mem_activePositions_func μ (k := 1) PUnit.unit ![ca] 0 []).mpr
            ⟨by decide, by change (0 : Fin 1) ∈ ({0} : Set (Fin 1)); simp,
              Term.nil_mem_activePositions _ _⟩) rfl hstepA)
    have hm2 : R.RewMod (mkF ca ca) (mkF cb ca) :=
      R.rewMod_eq_rewriteMod hnodep ▸ Relation.le_rewriteMod _ _
        (hrepF ▸ Term.replaceAt_rel_of_active R.isMuPropagating_rewRM
          ((Term.cons_mem_activePositions_func μ (k := 2) PUnit.unit ![ca, ca] 0 []).mpr
            ⟨by decide, by change (0 : Fin 2) ∈ ({0} : Set (Fin 2)); simp,
              Term.nil_mem_activePositions _ _⟩) rfl hstepA)
    obtain ⟨u, u', hu1, hu2, huu'⟩ := hconf (mkF ca ca) (mkG cb) (mkF cb ca)
      (Relation.ReflTransGen.head
        (R.rewMod_eq_rewriteMod hnodep ▸ Relation.le_rewriteMod _ _ hstep1) (.single hmG))
      (.single hm2)
    rw [hnf_mod hnf_G hu1, hnf_mod hnf_F hu2] at huu'; cases heqMod_eq huu'
  have heqs : ∀ e ∈ R.orientEquations, e.IsLeftMuHomogeneous R.μ ∧ e.IsMuCompatible R.μ := by
    intro e he
    rcases (R.mem_orientEquations_iff _).mp he with h | h <;> exact absurd h (Set.notMem_empty _)
  exact ⟨L, R, hnodep, hterm, hrules, heqs, hccp_join, hccpEq, hccpRulesEq, hnot_conf⟩

end SharpnessWitness
end FirstOrder.Language
