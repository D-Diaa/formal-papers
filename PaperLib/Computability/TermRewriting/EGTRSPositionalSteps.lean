module

public import Mathlib.Logic.Relation
public import Mathlib.ModelTheory.Syntax
public import PaperLib.Computability.TermRewriting.AbstractModulo
public import PaperLib.Computability.TermRewriting.Positions
public import PaperLib.Computability.TermRewriting.HornTheory
public import PaperLib.Computability.TermRewriting.EGTRS
public import PaperLib.Computability.TermRewriting.EGTRSSemantics
public import PaperLib.Computability.TermRewriting.ConditionalPairs
import PaperLib.Computability.TermRewriting.ConfluenceCriticalPairs.NewmanKnuthBendixRpo

/-!
# Positional Step Decompositions, MGU Conditional Critical Pairs, and Variable-Peak Lifting

Develops reusable positional rewriting foundations for Equational Generalized Term Rewriting
Systems (EGTRSs) inside `namespace FirstOrder.Language` under standard Lean axioms:
modulo joinability of conditional pairs (`ConditionalPair.IsModJoinable`), syntactic MGU
conditional critical pairs and infinite-alphabet variable-disjoint renaming
(`RewriteRule.mguCritPair`, `mguCritPairSet`, `Term.exists_termMGU_of_unifiable`,
`RewriteRule.exists_fresh_var_of_infinite`, `RewriteRule.exists_varDisjoint_renaming_of_infinite`),
`μ`-propagation and exact `μ`-active positional decompositions for `EGTRS.RewRM`, `EGTRS.RewRMPS`,
`EGTRS.RewOrientedEq`, and `EGTRS.EqMod` together with `EGTRS.rewRMPS_le_comp_eqMod_rewRM`, and
active-position dichotomy and variable-peak lifting (`Term.activePos_dichotomy`,
`Term.subst_replaceAt_reflTransGen_of_muHom`,
`Term.subst_replaceAt_transGen_of_two_activeVarPos`).
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

/-! ### Conditional pair joinability modulo an equivalence relation -/

namespace ConditionalPair

variable {L : Language.{u, v}} {α : Type w}

/-- Joinability of a conditional pair `p` modulo `e` along `r` and `q` relative to `R`. -/
def IsModJoinable (R : EGTRS L α) (e r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) : Prop :=
  ∀ σ : α → L.Term α, p.SatisfiesCond R σ → Relation.JoinMod e r q (p.lhs.subst σ) (p.rhs.subst σ)

/-- Definitional equation for `ConditionalPair.IsModJoinable`. -/
theorem isModJoinable_def (R : EGTRS L α) (e r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) :
    p.IsModJoinable R e r q =
      (∀ σ : α → L.Term α, p.SatisfiesCond R σ →
        Relation.JoinMod e r q (p.lhs.subst σ) (p.rhs.subst σ)) := rfl

/-- Characterization of `ConditionalPair.IsModJoinable`. -/
@[simp] theorem isModJoinable_iff (R : EGTRS L α) (e r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) :
    p.IsModJoinable R e r q ↔
      ∀ σ : α → L.Term α, p.SatisfiesCond R σ →
        Relation.JoinMod e r q (p.lhs.subst σ) (p.rhs.subst σ) := Iff.rfl

/-- Monotonicity of `ConditionalPair.IsModJoinable` in both reduction relations. -/
theorem IsModJoinable.mono {R : EGTRS L α} {e r r' q q' : L.Term α → L.Term α → Prop}
    (hr : r ≤ r') (hq : q ≤ q') {p : ConditionalPair L α} (h : p.IsModJoinable R e r q) :
    p.IsModJoinable R e r' q' := fun σ hσ ↦ Relation.joinMod_mono hr hq (h σ hσ)

/-- Monotonicity of `ConditionalPair.IsModJoinable` in the equivalence relation argument. -/
theorem IsModJoinable.mono_eqv {R : EGTRS L α} {e e' r q : L.Term α → L.Term α → Prop}
    (he : e ≤ e') {p : ConditionalPair L α} (h : p.IsModJoinable R e r q) :
    p.IsModJoinable R e' r q := fun σ hσ ↦ Relation.joinMod_mono_eqv he (h σ hσ)

/-- Every trivial conditional pair is joinable modulo any reflexive `e` along reflexive `r, q`. -/
theorem isModJoinable_of_isTrivial {R : EGTRS L α} {e r q : L.Term α → L.Term α → Prop}
    [Std.Refl e] [Std.Refl r] [Std.Refl q] {p : ConditionalPair L α} (htriv : p.IsTrivial) :
    p.IsModJoinable R e r q := fun σ _ ↦ by
  rw [htriv]; exact ⟨_, _, Std.Refl.refl _, Std.Refl.refl _, Std.Refl.refl _⟩

/-- Every infeasible conditional pair is vacuously joinable modulo `e`. -/
theorem isModJoinable_of_isInfeasible {R : EGTRS L α} {e r q : L.Term α → L.Term α → Prop}
    {p : ConditionalPair L α} (hinf : p.IsInfeasible R) : p.IsModJoinable R e r q :=
  fun σ hσ ↦ False.elim (hinf ⟨σ, hσ⟩)

/-- Ordinary joinability implies joinability modulo any reflexive relation `e`. -/
theorem isModJoinable_of_isJoinableRel {R : EGTRS L α} {e r q : L.Term α → L.Term α → Prop}
    [Std.Refl e] {p : ConditionalPair L α} (h : p.IsJoinableRel R r q) :
    p.IsModJoinable R e r q := fun σ hσ ↦ Relation.joinMod_of_joinRel (h σ hσ)

end ConditionalPair

/-! ### Syntactic MGU conditional critical pairs, MGU bridge, and variable renaming -/

section MguCritPairs

variable {L : Language.{u, v}} {α : Type w}

/-- Syntactic MGU Conditional Critical Pair obtained by unifying `r₁.lhs|_p` with `r₂.lhs`
via `θ`. -/
def RewriteRule.mguCritPair (r₁ r₂ : RewriteRule L α)
    (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (p : TermPos) (θ : α → L.Term α) : ConditionalPair L α :=
  ⟨(r₁.lhs.replaceAt p r₂.rhs).subst θ, r₁.rhs.subst θ,
    r₁.cond.map (fun a ↦ CondAtom.fo ((lift₁ a).subst (fun x ↦ (θ x).toEGTRS))) ++
      r₂.cond.map (fun a ↦ CondAtom.fo ((lift₂ a).subst (fun x ↦ (θ x).toEGTRS)))⟩

/-- Definitional expansion of `RewriteRule.mguCritPair`. -/
@[simp] theorem RewriteRule.mguCritPair_def (r₁ r₂ : RewriteRule L α)
    (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α) (p : TermPos) (θ : α → L.Term α) :
    r₁.mguCritPair r₂ lift₁ lift₂ p θ =
      ⟨(r₁.lhs.replaceAt p r₂.rhs).subst θ, r₁.rhs.subst θ,
        r₁.cond.map (fun a ↦ CondAtom.fo ((lift₁ a).subst (fun x ↦ (θ x).toEGTRS))) ++
          r₂.cond.map (fun a ↦ CondAtom.fo ((lift₂ a).subst (fun x ↦ (θ x).toEGTRS)))⟩ := rfl

/-- Set of all syntactic MGU Conditional Critical Pairs between rule sets `U` and `V`. -/
def mguCritPairSet [DecidableEq α] (μ : ReplacementMap L)
    (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (U V : Set (RewriteRule L α)) : Set (ConditionalPair L α) :=
  {π | ∃ r₁ r₁' r₂ : RewriteRule L α, ∃ e₁ e₂ : α ≃ α, r₁ ∈ U ∧ r₂ ∈ V ∧ r₁.IsRenamingOf r₁' e₁ ∧
    ∃ r₂' : RewriteRule L α, r₂.IsRenamingOf r₂' e₂ ∧ r₁'.VarDisjoint r₂' ∧
      ∃ p ∈ r₁'.lhs.activeNonVarPositions μ, ∃ sub : L.Term α, r₁'.lhs.subtermAt p = some sub ∧
        ∃ θ : α → L.Term α, Term.IsMGU θ sub r₂'.lhs ∧ π = r₁'.mguCritPair r₂' lift₁ lift₂ p θ}

/-- Definitional equation for `mguCritPairSet`. -/
theorem mguCritPairSet_def [DecidableEq α] (μ : ReplacementMap L)
    (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α) (U V : Set (RewriteRule L α)) :
    mguCritPairSet μ lift₁ lift₂ U V =
      {π | ∃ r₁ r₁' r₂ : RewriteRule L α, ∃ e₁ e₂ : α ≃ α,
        r₁ ∈ U ∧ r₂ ∈ V ∧ r₁.IsRenamingOf r₁' e₁ ∧
        ∃ r₂' : RewriteRule L α, r₂.IsRenamingOf r₂' e₂ ∧ r₁'.VarDisjoint r₂' ∧
          ∃ p ∈ r₁'.lhs.activeNonVarPositions μ, ∃ sub : L.Term α, r₁'.lhs.subtermAt p = some sub ∧
            ∃ θ : α → L.Term α, Term.IsMGU θ sub r₂'.lhs ∧
              π = r₁'.mguCritPair r₂' lift₁ lift₂ p θ} := rfl

/-- Membership characterization for `mguCritPairSet`. -/
@[simp] theorem mem_mguCritPairSet_iff [DecidableEq α] (μ : ReplacementMap L)
    (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (U V : Set (RewriteRule L α)) (π : ConditionalPair L α) :
    π ∈ mguCritPairSet μ lift₁ lift₂ U V ↔
      ∃ r₁ r₁' r₂ : RewriteRule L α, ∃ e₁ e₂ : α ≃ α, r₁ ∈ U ∧ r₂ ∈ V ∧ r₁.IsRenamingOf r₁' e₁ ∧
        ∃ r₂' : RewriteRule L α, r₂.IsRenamingOf r₂' e₂ ∧ r₁'.VarDisjoint r₂' ∧
          ∃ p ∈ r₁'.lhs.activeNonVarPositions μ, ∃ sub : L.Term α, r₁'.lhs.subtermAt p = some sub ∧
            ∃ θ : α → L.Term α, Term.IsMGU θ sub r₂'.lhs ∧
              π = r₁'.mguCritPair r₂' lift₁ lift₂ p θ := Iff.rfl

private lemma condAtom_fo_subst_sat_iff (R : EGTRS L α)
    (a : RelAtom (EGTRSLanguage L) α) (θ σ : α → L.Term α) :
    (CondAtom.fo (a.subst (fun x ↦ (θ x).toEGTRS))).Satisfies R σ ↔
      (CondAtom.fo a).Satisfies R (fun x ↦ (θ x).subst σ) := by
  simp only [CondAtom.satisfies_fo_iff, RelAtom.subst_subst, Term.toEGTRS_subst]

/-- Exact semantic characterization of `SatisfiesCond` for a syntactic MGU Conditional Critical
Pair. -/
theorem satisfiesCond_mguCritPair_iff (R : EGTRS L α) (r₁ r₂ : RewriteRule L α)
    (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (p : TermPos) (θ σ : α → L.Term α) :
    (r₁.mguCritPair r₂ lift₁ lift₂ p θ).SatisfiesCond R σ ↔
      (∀ a ∈ r₁.cond, (CondAtom.fo (lift₁ a)).Satisfies R (fun x ↦ (θ x).subst σ)) ∧
      (∀ a ∈ r₂.cond, (CondAtom.fo (lift₂ a)).Satisfies R (fun x ↦ (θ x).subst σ)) := by
  simp only [ConditionalPair.satisfiesCond_iff, RewriteRule.mguCritPair_def, List.mem_append,
    List.mem_map]
  exact ⟨fun h ↦ ⟨fun a ha ↦ (condAtom_fo_subst_sat_iff R (lift₁ a) θ σ).mp
      (h _ (Or.inl ⟨a, ha, rfl⟩)), fun a ha ↦ (condAtom_fo_subst_sat_iff R (lift₂ a) θ σ).mp
      (h _ (Or.inr ⟨a, ha, rfl⟩))⟩,
    fun ⟨h1, h2⟩ _ hmem ↦ hmem.elim (fun ⟨a, ha, h⟩ ↦ h ▸ (condAtom_fo_subst_sat_iff ..).mpr
      (h1 a ha)) (fun ⟨a, ha, h⟩ ↦ h ▸ (condAtom_fo_subst_sat_iff ..).mpr (h2 a ha))⟩

/-- Every unifiable pair of first-order terms admits a most general unifier `Term.IsMGU`. -/
theorem Term.exists_termMGU_of_unifiable {s t : L.Term α}
    (hunif : ∃ σ : α → L.Term α, s.subst σ = t.subst σ) :
    ∃ θ : α → L.Term α, Term.IsMGU θ s t := by
  obtain ⟨θ, hθ⟩ := Computability.RewritingLambda.exists_mgu_pair_of_unifiable hunif
  rw [Computability.RewritingLambda.isMGU_iff] at hθ
  refine ⟨θ, hθ.1 (s, t) (List.mem_cons_self ..), fun τ hτ ↦
    ⟨τ, hθ.2 τ fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hτ⟩⟩

private lemma varFinset_term_relabel [DecidableEq α] (t : L.Term α) (g : α → α) :
    (t.relabel g).varFinset = t.varFinset.image g := by
  induction t with
  | var _ => simp [Term.relabel, Term.varFinset]
  | func _ _ ih =>
    ext y; simp only [Term.relabel, Term.varFinset, ih, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image]
    exact ⟨fun ⟨i, x, hx, h⟩ ↦ ⟨x, ⟨i, hx⟩, h⟩, fun ⟨x, ⟨i, hx⟩, h⟩ ↦ ⟨i, x, hx, h⟩⟩

private lemma varFinset_relAtom_relabel [DecidableEq α] (a : RelAtom L α) (g : α → α) :
    (a.relabel g).varFinset = a.varFinset.image g := by
  ext y; simp only [RelAtom.varFinset_def, RelAtom.relabel_def, varFinset_term_relabel,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨i, x, hx, h⟩ ↦ ⟨x, ⟨i, hx⟩, h⟩, fun ⟨x, ⟨i, hx⟩, h⟩ ↦ ⟨i, x, hx, h⟩⟩

private lemma varFinset_rule_relabel [DecidableEq α] (r : RewriteRule L α) (g : α → α) :
    (⟨r.lhs.relabel g, r.rhs.relabel g, r.cond.map (fun a ↦ a.relabel g)⟩ :
      RewriteRule L α).varFinset = r.varFinset.image g := by
  have hfold : ∀ cs : List (RelAtom L α),
      (cs.map (fun a ↦ a.relabel g)).foldr (fun (a : RelAtom L α) s ↦ a.varFinset ∪ s) ∅ =
        (cs.foldr (fun (a : RelAtom L α) s ↦ a.varFinset ∪ s) ∅).image g := fun cs ↦ by
    induction cs with
    | nil => simp
    | cons a cs ih => simp [Finset.image_union, varFinset_relAtom_relabel, ih]
  simp [RewriteRule.varFinset_def, Finset.image_union, varFinset_term_relabel, hfold]

/-- When `α` is infinite, every rewrite rule `r` admits a fresh variable `x' ∉ r.varFinset`. -/
theorem RewriteRule.exists_fresh_var_of_infinite [DecidableEq α] [Infinite α]
    (r : RewriteRule L α) : ∃ x' : α, x' ∉ r.varFinset := Infinite.exists_notMem_finset r.varFinset

/-- When `α` is infinite, given rewrite rules `r₁` and `r₂`, there exists a bijective variable
renaming `e` of `r₂` to a rule `r₂'` that is variable-disjoint from `r₁`. -/
theorem RewriteRule.exists_varDisjoint_renaming_of_infinite [DecidableEq α] [Infinite α]
    (r₁ r₂ : RewriteRule L α) :
    ∃ (e : α ≃ α) (r₂' : RewriteRule L α), r₂.IsRenamingOf r₂' e ∧ r₁.VarDisjoint r₂' := by
  obtain ⟨e₁, e₂, r₁', r₂', hren₁, hren₂, hdisj⟩ :=
    exists_renamings_varDisjoint_of_infinite r₁ r₂
  let e : α ≃ α := e₂.trans e₁.symm
  let r₂'' : RewriteRule L α :=
    ⟨r₂.lhs.relabel e, r₂.rhs.relabel e, r₂.cond.map (fun a ↦ a.relabel e)⟩
  refine ⟨e, r₂'', rfl, ?_⟩
  rw [RewriteRule.varDisjoint_iff, Finset.disjoint_left]
  intro y hy₁ hy₂
  have hy₁' : e₁ y ∈ r₁'.varFinset := by
    rw [hren₁, varFinset_rule_relabel]; exact Finset.mem_image_of_mem e₁ hy₁
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (by rwa [varFinset_rule_relabel] at hy₂)
  have hy₂' : e₁ y ∈ r₂'.varFinset := by
    rw [hren₂, varFinset_rule_relabel]
    exact Finset.mem_image.mpr ⟨x, hx, by simpa [e] using congrArg e₁ hxy⟩
  exact Finset.disjoint_left.mp hdisj hy₁' hy₂'

end MguCritPairs

/-! ### EGTRS positional step decomposition and context-sensitive propagation -/

section PositionalDecomposition

namespace EGTRS

variable {L : Language.{u, v}} {α : Type w}

private lemma fin2_eq {γ : Sort*} (f g : Fin 2 → γ) (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext fun i ↦ match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, h⟩ => absurd h (by omega)

private lemma atom2_eq_args {L' : Language.{u, v}} {γ : Type*} {r₁ r₂ : L'.Relations 2}
    {u₁ v₁ u₂ v₂ : L'.Term γ}
    (h : (⟨2, r₁, ![u₁, v₁]⟩ : RelAtom L' γ) = ⟨2, r₂, ![u₂, v₂]⟩) : u₁ = u₂ ∧ v₁ = v₂ := by
  have haux : ∀ {ts₁ ts₂ : Fin 2 → L'.Term γ}, (⟨2, r₁, ts₁⟩ : RelAtom L' γ) = ⟨2, r₂, ts₂⟩ →
    ts₁ = ts₂ := fun e ↦ by cases e; rfl
  exact ⟨congrFun (haux h) 0, congrFun (haux h) 1⟩

private lemma atom2_eq_rel {L' : Language.{u, v}} {γ : Type*} {r₁ r₂ : L'.Relations 2}
    {ts₁ ts₂ : Fin 2 → L'.Term γ} (h : (⟨2, r₁, ts₁⟩ : RelAtom L' γ) = ⟨2, r₂, ts₂⟩) :
    r₁ = r₂ := by cases h; rfl

private lemma atom_head_rel_eq {L' : Language.{u, v}} {γ : Type*} {k : ℕ}
    {r₁ : L'.Relations k} {r₂ : L'.Relations 2} {ts₁ : Fin k → L'.Term γ}
    {ts₂ : Fin 2 → L'.Term γ} (h : (⟨k, r₁, ts₁⟩ : RelAtom L' γ) = ⟨2, r₂, ts₂⟩) :
    ∃ hk : k = 2, hk ▸ r₁ = r₂ := by cases h; exact ⟨rfl, rfl⟩

private lemma atom2_subst {L' : Language.{u, v}} {γ δ : Type*} (r : L'.Relations 2)
    (u v : L'.Term γ) (σ : γ → L'.Term δ) :
    ((⟨2, r, ![u, v]⟩ : RelAtom L' γ).subst σ) = ⟨2, r, ![u.subst σ, v.subst σ]⟩ :=
  congrArg (RelAtom.mk 2 r) (fin2_eq _ _ rfl rfl)

private lemma propClause_head_subst {L' : Language.{u, v}} (rel : L'.Relations 2) {k : ℕ}
    (f : L'.Functions k) (i : Fin k) (σ : α ⊕ ℕ → L'.Term (α ⊕ ℕ)) :
    ((propClause (α := α) rel f i).head.subst σ) =
      ⟨2, rel, ![Term.func f (fun j : Fin k ↦ σ (Sum.inr j.1)),
        Term.func f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i (σ (Sum.inr k)))]⟩ := by
  simp only [propClause_def, rel2Atom_def, fvar_def, atom2_subst, Term.subst]
  refine congrArg (RelAtom.mk 2 rel) (fin2_eq _ _ rfl (congrArg (Term.func f) ?_))
  funext j; by_cases hj : j = i <;> simp [hj]

private lemma ruleHornClause_relabel_subst {L' : Language.{u, v}} (rel : L'.Relations 2)
    (r : RewriteRule L' α) (σ : α ⊕ ℕ → L'.Term (α ⊕ ℕ)) :
    ((ruleHornClause rel r).head.subst σ) =
      ⟨2, rel, ![(r.lhs.relabel Sum.inl).subst σ, (r.rhs.relabel Sum.inl).subst σ]⟩ :=
  congrArg (RelAtom.mk 2 rel) (fin2_eq _ _ rfl rfl)

private lemma func_prop_hornDerives {Γ : Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ))}
    {rel : (EGTRSLanguage L).Relations 2} {μ : ReplacementMap L}
    (hprop : ∀ {k : ℕ} (f : L.Functions k) (i : Fin k), i ∈ μ f → propClause rel f i ∈ Γ)
    {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α) (i : Fin k) (u : L.Term α) (hi : i ∈ μ f)
    (hstep : HornDerives Γ
      ⟨2, rel, ![(ts i).toEGTRS.relabel Sum.inl, u.toEGTRS.relabel Sum.inl]⟩) :
    HornDerives Γ ⟨2, rel, ![(Term.func f ts).toEGTRS.relabel Sum.inl,
      (Term.func f (Function.update ts i u)).toEGTRS.relabel Sum.inl]⟩ := by
  let ts' : Fin k → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun j ↦ (ts j).toEGTRS.relabel Sum.inl
  let u' : (EGTRSLanguage L).Term (α ⊕ ℕ) := u.toEGTRS.relabel Sum.inl
  let σ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
    | Sum.inl x => Term.var (Sum.inl x) | Sum.inr n => if hn : n < k then ts' ⟨n, hn⟩ else u'
  have hts : (fun j : Fin k ↦ σ (Sum.inr j.1)) = ts' := by funext j; simp [σ, j.2]
  have hk : σ (Sum.inr k) = u' := by simp [σ]
  have hhead : (propClause (α := α) rel f i).head.subst σ =
      ⟨2, rel, ![(Term.func f ts).toEGTRS.relabel Sum.inl,
        (Term.func f (Function.update ts i u)).toEGTRS.relabel Sum.inl]⟩ := by
    rw [propClause_head_subst, hts, hk]
    refine congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 rel) (fin2_eq _ _ rfl ?_)
    change Term.func (L := EGTRSLanguage L) f (Function.update ts' i u') =
      ((Term.func f (Function.update ts i u)).toEGTRS).relabel (Sum.inl : α → α ⊕ ℕ)
    rw [Term.toEGTRS_func]; dsimp only [Term.relabel]; congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp [u']
    · simp [Function.update_of_ne hj, ts']
  rw [← hhead]; refine HornDerives.step (hprop f i hi) σ fun b hb ↦ ?_
  simp only [propClause_def, List.mem_singleton] at hb; subst hb
  simpa [rel2Atom_def, fvar_def, atom2_subst, congrFun hts i, hk] using hstep

/-- `R.RewRM` is `R.μ`-propagating. -/
theorem isMuPropagating_rewRM (R : EGTRS L α) : Term.IsMuPropagating R.μ R.RewRM :=
  fun f ts i u hi h ↦ func_prop_hornDerives (fun g j hj ↦ Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩))))))) f ts i u hi h

/-- `R.RewRMPS` is `R.μ`-propagating. -/
theorem isMuPropagating_rewRMPS (R : EGTRS L α) : Term.IsMuPropagating R.μ R.RewRMPS :=
  fun f ts i u hi h ↦ func_prop_hornDerives (fun g j hj ↦ Or.inl (Or.inl (Or.inl (Or.inr
    (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))))) f ts i u hi h

/-- `R.RewOrientedEq` is `R.μ`-propagating. -/
theorem isMuPropagating_rewOrientedEq (R : EGTRS L α) :
    Term.IsMuPropagating R.μ R.RewOrientedEq :=
  fun f ts i u hi h ↦ func_prop_hornDerives
    (fun g j hj ↦ Or.inl (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩))) f ts i u hi h

/-- `R.EqMod` is `R.μ`-propagating. -/
theorem isMuPropagating_eqMod (R : EGTRS L α) : Term.IsMuPropagating R.μ R.EqMod :=
  fun f ts i u hi h ↦ func_prop_hornDerives
    (fun g j hj ↦ Or.inl (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩))) f ts i u hi h

private def retractSub (s₀ : L.Term α) : α ⊕ ℕ → L.Term α
  | Sum.inl x => Term.var x | Sum.inr _ => s₀

private lemma ofEGTRS_subst_retract (t : L.Term α) (τ : α → (EGTRSLanguage L).Term (α ⊕ ℕ))
    (s₀ : L.Term α) : (t.toEGTRS.subst τ).ofEGTRS.subst (retractSub s₀) =
      t.subst (fun x ↦ (τ x).ofEGTRS.subst (retractSub s₀)) := by
  induction t with | var _ => rfl | func _ _ ih => simp [Term.ofEGTRS_func, Term.subst, ih]

private lemma retract_relabel_raw (s₀ : L.Term α) (u : (EGTRSLanguage L).Term (α ⊕ ℕ)) :
    u.subst (fun z ↦ (retractSub s₀ z).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)) =
      ((u.ofEGTRS.subst (retractSub s₀)).toEGTRS).relabel (Sum.inl : α → α ⊕ ℕ) := by
  induction u with
  | var _ => rfl
  | func _ _ ih => simp only [Term.subst, ih, Term.ofEGTRS_func, Term.toEGTRS_func]; rfl

private lemma retract_relabel_self (s₀ s : L.Term α) :
    (s.toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)).ofEGTRS.subst (retractSub s₀) = s := by
  rw [← Term.toEGTRS_relabel, Term.ofEGTRS_toEGTRS, Term.subst_relabel]; exact Term.subst_var s

private lemma theoryEqClauses_subset_crTheoryClauses (R : EGTRS L α) :
    R.theoryEqClauses ⊆ R.crTheoryClauses := fun _ hc ↦
  hc.elim (fun h ↦ Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))) (fun h ↦ Or.inl (Or.inr h))

private lemma not_dep_of_mem_orientEquations {R : EGTRS L α} (hnodep : ¬ R.DependsOnRules R.eqRel)
    {e : RewriteRule L α} (he : e ∈ R.orientEquations) {a : RelAtom L α} (ha : a ∈ e.cond) :
    ¬ R.DependsOnRules a.rel := fun hdep ↦ by
  rcases (mem_orientEquations_iff R e).mp he with he | he
  · exact hnodep (DependsOnRules.clause (Or.inl ⟨e, he, rfl⟩) ha hdep)
  · exact hnodep (DependsOnRules.clause (Or.inl ⟨⟨e.rhs, e.lhs, e.cond⟩, he, rfl⟩) ha hdep)

private lemma clauses_relToRM_eq_rmCopy {R : EGTRS L α} {c : HornClause L α}
    (hc : c ∈ R.clauses) : R.relToRM c.head.rel = EGTRSRel.rmCopy c.head.rel := by
  have hne := R.clauses_head_ne c hc
  rcases c with ⟨⟨k, rel, _⟩, _⟩; dsimp at hne ⊢
  match k, rel, hne with
  | 0, _, _ | 1, _, _ | _ + 3, _, _ => rfl
  | 2, rel, hne =>
    classical
    change (if rel = R.eqRel then EGTRSRel.base rel else if rel = R.rewRel then EGTRSRel.rewMod
      else if rel = R.rewsRel then EGTRSRel.rewsMod else EGTRSRel.rmCopy rel) = _
    simp only [hne.1 rfl, ↓reduceIte, hne.2.1 rfl, hne.2.2 rfl]

private lemma hornClausesEq_head_eqRel {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    (hc : c ∈ hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations)) :
    ∃ (h2 : c.head.arity = 2), h2 ▸ c.head.rel = EGTRSRel.base R.eqRel := by
  rcases hc with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;> try exact ⟨rfl, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
  rcases hcl with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private lemma cr_clause_cases {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    (hc : c ∈ R.crTheoryClauses) :
    c ∈ R.theoryEqClauses ∨
    (∃ (k : ℕ) (f : L.Functions k) (i : Fin k), i ∈ R.μ f ∧
      (c = propClause (L' := EGTRSLanguage L) (EGTRSRel.base R.rewRel) f i ∨
        c = propClause (L' := EGTRSLanguage L) EGTRSRel.rewPS f i)) ∨
    (∃ r ∈ R.rules,
      c = ruleHornClause (L' := EGTRSLanguage L) (EGTRSRel.base R.rewRel) (r.toRM R) ∨
      c = ruleRlEqClause (L' := EGTRSLanguage L) (EGTRSRel.base R.eqRel) EGTRSRel.rewPS
        (r.toRM R)) ∨
    (∃ c₀ ∈ R.clauses, c = (c₀.toRM R).relabel Sum.inl) ∨
    (∃ h2 : c.head.arity = 2, h2 ▸ c.head.rel ∈ ({EGTRSRel.base R.rewsRel, EGTRSRel.rewsPS,
      EGTRSRel.rewMod, EGTRSRel.rewsMod} : Set (EGTRSRel L 2))) := by
  rcases hc with ((((hcEq | hcR) | hcRM) | hcRMod) | ⟨c₀, hcH, rfl⟩) | ⟨c₀, hcH, rfl⟩
  · exact Or.inl (Or.inl hcEq)
  · rcases hcR with (hcl | ⟨k, f, i, hi, rfl⟩) | ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    · rcases hcl with rfl | rfl <;> exact Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨rfl, by simp [reflClause_def, compClause_def, rel2Atom_def]⟩
    · exact Or.inr (Or.inl ⟨k, f, i, hi, Or.inl rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, hr, Or.inl rfl⟩))
  · rcases hcRM with (hcl | ⟨k, f, i, hi, rfl⟩) | ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    · rcases hcl with rfl | rfl <;> exact Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨rfl, by simp [reflClause_def, compClause_def, rel2Atom_def]⟩
    · exact Or.inr (Or.inl ⟨k, f, i, hi, Or.inr rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, hr, Or.inr rfl⟩))
  · rcases hcRMod with ((hcl | ⟨k, f, i, hi, rfl⟩) | ⟨_, ⟨r, hr, rfl⟩, rfl⟩) | rfl
    · rcases hcl with rfl | rfl <;> exact Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨rfl, by simp [reflClause_def, compClause_def, rel2Atom_def]⟩
    · exact Or.inr (Or.inl ⟨k, f, i, hi, Or.inl rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, hr, Or.inl rfl⟩))
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, by simp [rewModEqClause_def, rel2Atom_def]⟩
  · exact Or.inl (Or.inr ⟨c₀, hcH, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, hcH, rfl⟩)))

private def NotDepRel (R : EGTRS L α) : ∀ {k : ℕ}, EGTRSRel L k → Prop
  | _, EGTRSRel.base r => ¬ R.DependsOnRules r | _, _ => False

private lemma theoryEqClauses_notDepRel_closed (R : EGTRS L α)
    {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)} (hc : c ∈ R.theoryEqClauses)
    (hhead : NotDepRel R c.head.rel) : ∀ b ∈ c.body, NotDepRel R b.rel := fun b hb ↦ by
  rcases hc with ((hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨e, he, rfl⟩, rfl⟩) | ⟨c₀, hcH, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
    rcases hcl with rfl | rfl | rfl
    · simp [reflClause_def] at hb
    · simp only [symmClause_def, List.mem_singleton] at hb; subst hb; exact hhead
    · simp only [transClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact hhead
  · simp only [propClause_def, List.mem_singleton] at hb; subst hb; exact hhead
  · simp only [ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toEGTRS_def,
      HornClause.relabel_def, RelAtom.relabel_def, List.mem_map] at hb
    rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
    exact fun hdep ↦ hhead (DependsOnRules.clause (Or.inl ⟨e, he, rfl⟩) hb₀ hdep)
  · simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
      RelAtom.relabel_def, List.mem_map] at hb
    rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
    exact fun hdep ↦ hhead (DependsOnRules.clause (Or.inr hcH) hb₀ hdep)

private lemma hornDerives_cr_to_theoryEq (R : EGTRS L α)
    {k : ℕ} {r : L.Relations k} {ts : Fin k → (EGTRSLanguage L).Term (α ⊕ ℕ)}
    (h : HornDerives R.crTheoryClauses ⟨k, EGTRSRel.base r, ts⟩) (hnd : ¬ R.DependsOnRules r) :
    HornDerives R.theoryEqClauses ⟨k, EGTRSRel.base r, ts⟩ := by
  refine (hornDerives_iff_of_rel_closed (NotDepRel R)
    (theoryEqClauses_subset_crTheoryClauses R) ?_ hnd).mp h
  intro c hc hhead
  rcases cr_clause_cases hc with hEq | ⟨_, _, _, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩ |
    ⟨c₀, hcH, rfl⟩ | ⟨h2, hmem⟩ <;>
    try first | exact False.elim hhead | exact False.elim (hhead DependsOnRules.rew)
  · exact ⟨hEq, theoryEqClauses_notDepRel_closed R hEq hhead⟩
  · have hrm := clauses_relToRM_eq_rmCopy hcH
    simp only [HornClause.toRM_def, RelAtom.toRM_def, HornClause.relabel_def,
      RelAtom.relabel_def, hrm] at hhead; exact False.elim hhead
  · rcases c with ⟨⟨kc, relc, _⟩, _⟩; dsimp at h2 hmem hhead; subst h2; dsimp at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      first | exact False.elim hhead | exact False.elim (hhead DependsOnRules.rews)

private lemma hornDerives_orient_to_theoryEq (R : EGTRS L α)
    {k : ℕ} {r : L.Relations k} {ts : Fin k → (EGTRSLanguage L).Term (α ⊕ ℕ)}
    (h : HornDerives (hornClausesR (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel) R.μ
      (RewriteRule.toEGTRS '' R.orientEquations) ∪ R.theoryEqClauses) ⟨k, EGTRSRel.base r, ts⟩)
    (hnd : ¬ R.DependsOnRules r) :
    HornDerives R.theoryEqClauses ⟨k, EGTRSRel.base r, ts⟩ := by
  refine (hornDerives_iff_of_rel_closed (NotDepRel R) Set.subset_union_right ?_ hnd).mp h
  intro c hc hhead
  rcases hc with ((hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | hcEq <;>
    try exact False.elim (hhead DependsOnRules.rew)
  · rcases hcl with rfl | rfl <;> exact False.elim (hhead DependsOnRules.rews)
  · exact ⟨hcEq, theoryEqClauses_notDepRel_closed R hcEq hhead⟩

private lemma hornDerives_theoryEq_to_rm (R : EGTRS L α)
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)} (h : HornDerives R.theoryEqClauses a) :
    ∀ {k : ℕ} {r : L.Relations k} {ts : Fin k → (EGTRSLanguage L).Term (α ⊕ ℕ)},
      a = ⟨k, EGTRSRel.base r, ts⟩ → HornDerives R.crTheoryClauses ⟨k, R.relToRM r, ts⟩ := by
  induction h with
  | @step c hc σ hbody ih =>
    intro k r ts ha; rcases hc with hcEq | ⟨c₀, hcH, rfl⟩
    · obtain ⟨h2, hrel⟩ := hornClausesEq_head_eqRel hcEq
      have hkr : ∃ hk : k = 2, hk ▸ r = R.eqRel := by
        rcases c with ⟨⟨kc, relc, _⟩, _⟩; dsimp at h2 hrel; subst h2; dsimp at hrel; subst hrel
        simp only [RelAtom.subst_def] at ha
        obtain ⟨hk, heq⟩ := atom_head_rel_eq ha.symm
        exact ⟨hk, EGTRSRel.base.inj (by subst hk; exact heq)⟩
      obtain ⟨rfl, rfl⟩ := hkr; rw [R.relToRM_eqRel, ← ha]
      exact HornDerives.mono (theoryEqClauses_subset_crTheoryClauses R)
        (HornDerives.step (Or.inl hcEq) σ hbody)
    · have heq : ((c₀.toRM R).relabel (Sum.inl : α → α ⊕ ℕ)).head.subst σ =
          ⟨k, R.relToRM r, ts⟩ := by cases ha; rfl
      rw [← heq]; refine HornDerives.step (Or.inr ⟨c₀, hcH, rfl⟩) σ fun b hb ↦ ?_
      simp only [HornClause.toRM_def, RelAtom.toRM_def, HornClause.relabel_def,
        RelAtom.relabel_def, List.mem_map] at hb
      rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
      exact ih _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨b₀, hb₀, rfl⟩, rfl⟩) rfl

private lemma relToRM_eq_base_or_rmCopy {R : EGTRS L α} {k : ℕ} {r : L.Relations k}
    (hnd : ¬ R.DependsOnRules r) :
    (∃ h2 : k = 2, h2 ▸ r = R.eqRel) ∨ R.relToRM r = EGTRSRel.rmCopy r := by
  match k, r with
  | 0, _ | 1, _ | _ + 3, _ => exact Or.inr rfl
  | 2, r =>
    classical
    by_cases h1 : r = R.eqRel
    · exact Or.inl ⟨rfl, h1⟩
    · have h2 : r ≠ R.rewRel := fun hr ↦ hnd (hr ▸ DependsOnRules.rew)
      have h3 : r ≠ R.rewsRel := fun hr ↦ hnd (hr ▸ DependsOnRules.rews)
      exact Or.inr (by
        rw [relToRM_def]
        change (if r = R.eqRel then EGTRSRel.base r else if r = R.rewRel then EGTRSRel.rewMod
          else if r = R.rewsRel then EGTRSRel.rewsMod else EGTRSRel.rmCopy r) = _
        simp only [h1, ↓reduceIte, h2, h3])

private lemma hornDerives_cr_rmCopy_to_base {R : EGTRS L α}
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)} (h : HornDerives R.crTheoryClauses a) :
    ∀ {k : ℕ} {r : L.Relations k} {ts : Fin k → (EGTRSLanguage L).Term (α ⊕ ℕ)},
      a = ⟨k, EGTRSRel.rmCopy r, ts⟩ → ¬ R.DependsOnRules r →
      HornDerives R.crTheoryClauses ⟨k, EGTRSRel.base r, ts⟩ := by
  induction h with
  | @step c hc σ hbody ih =>
    intro k r ts ha hnd
    rcases cr_clause_cases hc with (hcEq | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl | rfl⟩ |
      ⟨_, _, rfl | rfl⟩ | ⟨c₀, hcH, rfl⟩ | ⟨h2, hmem⟩ <;> try cases ha
    · obtain ⟨h2, hrel⟩ := hornClausesEq_head_eqRel hcEq
      rcases c with ⟨⟨kc, relc, _⟩, _⟩; dsimp at h2 hrel; subst h2; dsimp at hrel; subst hrel
      simp only [RelAtom.subst_def] at ha; cases ha
    · have hrm := clauses_relToRM_eq_rmCopy hcH
      simp only [HornClause.toRM_def, RelAtom.toRM_def, HornClause.relabel_def,
        RelAtom.relabel_def, RelAtom.subst_def, hrm] at ha; cases ha
      have heq_head : (c₀.toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)).head.subst σ =
          ⟨c₀.head.arity, EGTRSRel.base c₀.head.rel,
            fun i ↦ ((c₀.head.args i).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)).subst σ⟩ := rfl
      rw [← heq_head]; refine HornDerives.step (Or.inl (Or.inr ⟨c₀, hcH, rfl⟩)) σ fun b hb ↦ ?_
      simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
        RelAtom.relabel_def, List.mem_map] at hb
      rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
      have hnd' : ¬ R.DependsOnRules b₀.rel := fun hdep ↦
        hnd (DependsOnRules.clause (Or.inr hcH) hb₀ hdep)
      have hmem' : (b₀.toRM R).relabel (Sum.inl : α → α ⊕ ℕ) ∈
          ((c₀.toRM R).relabel (Sum.inl : α → α ⊕ ℕ)).body := by
        simp only [HornClause.toRM_def, RelAtom.toRM_def, HornClause.relabel_def,
          RelAtom.relabel_def, List.mem_map]; exact ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
      rcases relToRM_eq_base_or_rmCopy hnd' with ⟨h2, hrel⟩ | hrm_b
      · rcases b₀ with ⟨kb, relb, _⟩; dsimp at h2 hrel; subst h2; subst hrel
        simpa [RelAtom.toRM_def, RelAtom.toEGTRS_def, RelAtom.relabel_def, R.relToRM_eqRel]
          using hbody _ hmem'
      · exact ih _ hmem' (by simp only [RelAtom.toRM_def, RelAtom.relabel_def,
          RelAtom.subst_def, hrm_b]) hnd'
    · rcases c with ⟨⟨kc, relc, _⟩, _⟩; simp only [RelAtom.subst_def] at ha; cases ha
      dsimp at h2 hmem; subst h2; dsimp at hmem; rcases hmem with h | h | h | h <;> cases h

/-- When `R.eqRel` does not depend on `R.rules`, `toRM R` and `toEGTRS` coincide on conditions of
oriented equations `e ∈ R.orientEquations`. -/
theorem satisfies_fo_toRM_iff_toEGTRS_of_not_dep (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) {e : RewriteRule L α} (he : e ∈ R.orientEquations)
    {a : RelAtom L α} (ha : a ∈ e.cond) (σ : α → L.Term α) :
    (CondAtom.fo (a.toRM R)).Satisfies R σ ↔ (CondAtom.fo a.toEGTRS).Satisfies R σ := by
  have hnd := not_dep_of_mem_orientEquations hnodep he ha
  rw [CondAtom.satisfies_fo_toRM_iff, CondAtom.satisfies_fo_toEGTRS_iff]
  constructor
  · intro h
    rcases relToRM_eq_base_or_rmCopy hnd with ⟨h2, hrel⟩ | hrm
    · rcases a with ⟨k, r, args⟩; dsimp at h2 hrel; subst h2; subst hrel
      have heq : (({ arity := 2, rel := R.eqRel, args := args } : RelAtom L α).subst σ).toRM R =
          (({ arity := 2, rel := R.eqRel, args := args } : RelAtom L α).subst σ).toEGTRS := by
        simp only [RelAtom.toRM_def, RelAtom.toEGTRS_def, RelAtom.subst_def, R.relToRM_eqRel]
      rwa [heq] at h
    · have heq : ((a.subst σ).toRM R).relabel (Sum.inl : α → α ⊕ ℕ) =
          ⟨a.arity, EGTRSRel.rmCopy a.rel,
            fun i ↦ ((a.args i).subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)⟩ := by
        simp only [RelAtom.toRM_def, RelAtom.subst_def, RelAtom.relabel_def, hrm]
      exact hornDerives_cr_rmCopy_to_base (heq ▸ h) rfl hnd
  · intro h; exact hornDerives_theoryEq_to_rm R (hornDerives_cr_to_theoryEq R h hnd) rfl

private lemma hornDerives_pos_decomp {Γ : Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ))}
    {rel : (EGTRSLanguage L).Relations 2} {μ : ReplacementMap L} {P : L.Term α → L.Term α → Prop}
    (hstep : ∀ {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)} (_ : c ∈ Γ)
      {τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ)} {u v : (EGTRSLanguage L).Term (α ⊕ ℕ)},
      c.head.subst τ = ⟨2, rel, ![u, v]⟩ → (∀ b ∈ c.body, HornDerives Γ (b.subst τ)) →
      (∃ (k : ℕ) (f : L.Functions k) (i : Fin k), i ∈ μ f ∧ c = propClause rel f i) ∨
      ∀ s₀ : L.Term α, P (u.ofEGTRS.subst (retractSub s₀)) (v.ofEGTRS.subst (retractSub s₀)))
    {s t : L.Term α}
    (h : HornDerives Γ ⟨2, rel, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩) :
    ∃ p ∈ s.activePositions μ, ∃ w₁ w₂, s.subtermAt p = some w₁ ∧ P w₁ w₂ ∧
      t = s.replaceAt p w₂ := by
  have hgen : ∀ {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)}, HornDerives Γ a →
      ∀ {u v : (EGTRSLanguage L).Term (α ⊕ ℕ)}, a = ⟨2, rel, ![u, v]⟩ → ∀ s₀ : L.Term α,
        let u' := u.ofEGTRS.subst (retractSub s₀); let v' := v.ofEGTRS.subst (retractSub s₀)
        ∃ p ∈ u'.activePositions μ, ∃ w₁ w₂,
          u'.subtermAt p = some w₁ ∧ P w₁ w₂ ∧ v' = u'.replaceAt p w₂ := fun ha ↦ by
    induction ha with
    | @step c hc τ hbody ih =>
      intro u v ha s₀
      rcases hstep hc ha hbody with ⟨k, f, i, hi, rfl⟩ | hroot
      · rw [propClause_head_subst] at ha; obtain ⟨hu, hv⟩ := atom2_eq_args ha; subst hu; subst hv
        obtain ⟨p, hp, w₁, w₂, hsub, hP, hrep⟩ :=
          ih (rel2Atom rel (fvar i.1) (fvar k)) (List.mem_singleton_self _)
            (u := τ (Sum.inr i.1)) (v := τ (Sum.inr k))
            (by simp only [rel2Atom_def, fvar_def, atom2_subst, Term.subst]) s₀
        refine ⟨i.1 :: p, (Term.cons_mem_activePositions_func μ f _ i.1 p).mpr ⟨i.2, hi, hp⟩,
          w₁, w₂, ?_, hP, ?_⟩
        · simp only [Term.ofEGTRS_func, Term.subst, Term.subtermAt_func_cons, i.2, dite_true]
          exact hsub
        · simp only [Term.ofEGTRS_func, Term.subst, Term.replaceAt_func_cons, i.2, dite_true]
          congr 1; funext j; by_cases hj : j = i
          · subst hj; simpa [Function.update_self] using hrep
          · simp [Function.update_of_ne hj]
      · exact ⟨[], Term.nil_mem_activePositions _ _, _, _, Term.subtermAt_nil _, hroot s₀,
          (Term.replaceAt_nil _ _).symm⟩
  have hpos := hgen h rfl s; rwa [retract_relabel_self s s, retract_relabel_self s t] at hpos

private lemma term_relabel_subst_retract (s₀ t : L.Term α)
    (τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ)) :
    ((t.toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)).subst τ).subst
        (fun z ↦ (retractSub s₀ z).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)) =
      ((t.subst fun x ↦ (τ (Sum.inl x)).ofEGTRS.subst (retractSub s₀)).toEGTRS).relabel
        (Sum.inl : α → α ⊕ ℕ) := by
  induction t with
  | var x => exact retract_relabel_raw s₀ (τ (Sum.inl x))
  | func f ts ih =>
    change Term.func (L := EGTRSLanguage L) f
        (fun i ↦ (((ts i).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)).subst τ).subst _) =
      Term.func (L := EGTRSLanguage L) f
        (fun i ↦ ((ts i).subst _).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ))
    congr 1; funext i; exact ih i

private lemma cond_sat_retract {R : EGTRS L α} (s₀ : L.Term α) (a : RelAtom L α)
    (τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ))
    (hb : HornDerives R.crTheoryClauses (((a.toRM R).relabel Sum.inl).subst τ)) :
    (CondAtom.fo (a.toRM R)).Satisfies R
      (fun x ↦ (τ (Sum.inl x)).ofEGTRS.subst (retractSub s₀)) := by
  have hsub := HornDerives.subst hb
    (fun z ↦ (retractSub s₀ z).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ))
  rw [CondAtom.satisfies_fo_iff]
  have heq : (((a.toRM R).relabel (Sum.inl : α → α ⊕ ℕ)).subst τ).subst
      (fun z ↦ (retractSub s₀ z).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)) =
      ((a.toRM R).subst fun x ↦
        ((τ (Sum.inl x)).ofEGTRS.subst (retractSub s₀)).toEGTRS).relabel Sum.inl := by
    simp only [RelAtom.subst_def, RelAtom.relabel_def, RelAtom.toRM_def]
    congr 1; funext j; rw [← Term.toEGTRS_subst]; exact term_relabel_subst_retract s₀ (a.args j) τ
  rwa [← heq]

private lemma ruleHornClause_root_derives {Γ : Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ))}
    {rel : (EGTRSLanguage L).Relations 2} {r : RewriteRule L α}
    {lift : RelAtom L α → RelAtom (EGTRSLanguage L) α}
    (hmem : ruleHornClause rel ⟨r.lhs.toEGTRS, r.rhs.toEGTRS, r.cond.map lift⟩ ∈ Γ)
    (σ : α → L.Term α) (hbody : ∀ a ∈ r.cond, HornDerives Γ
      (((lift a).subst (fun x ↦ (σ x).toEGTRS)).relabel (Sum.inl : α → α ⊕ ℕ))) :
    HornDerives Γ ⟨2, rel, ![(r.lhs.subst σ).toEGTRS.relabel Sum.inl,
      (r.rhs.subst σ).toEGTRS.relabel Sum.inl]⟩ := by
  let τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
    | Sum.inl x => (σ x).toEGTRS.relabel Sum.inl
    | Sum.inr _ => (r.lhs.subst σ).toEGTRS.relabel Sum.inl
  have hhead : (ruleHornClause rel ⟨r.lhs.toEGTRS, r.rhs.toEGTRS, r.cond.map lift⟩).head.subst τ =
      ⟨2, rel, ![(r.lhs.subst σ).toEGTRS.relabel Sum.inl,
        (r.rhs.subst σ).toEGTRS.relabel Sum.inl]⟩ := by
    rw [ruleHornClause_relabel_subst]
    refine congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 rel) (fin2_eq _ _ ?_ ?_) <;>
      simp [Term.subst_relabel, τ, Term.toEGTRS_subst, Function.comp_def]
  rw [← hhead]; refine HornDerives.step hmem τ fun b hb ↦ ?_
  simp only [ruleHornClause_def, RewriteRule.toHornClause_def, HornClause.relabel_def,
    RelAtom.relabel_def, List.mem_map] at hb
  rcases hb with ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  simpa [RelAtom.subst_def, RelAtom.relabel_def, Term.subst_relabel, τ, Function.comp_def,
    Term.toEGTRS_relabel] using hbody a ha

private lemma theoryEq_head_ne_rewRel {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    (hEq : c ∈ R.theoryEqClauses) {τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ)}
    {u v : (EGTRSLanguage L).Term (α ⊕ ℕ)}
    (ha : c.head.subst τ = ⟨2, EGTRSRel.base R.rewRel, ![u, v]⟩) : False := by
  rcases hEq with hcEq | ⟨c₀, hcH, rfl⟩
  · obtain ⟨h2, hrel⟩ := hornClausesEq_head_eqRel hcEq
    rcases c with ⟨⟨kc, relc, _⟩, _⟩; dsimp at h2 hrel; subst h2; dsimp at hrel; subst hrel
    exact R.distinguished_ne.1 (EGTRSRel.base.inj (atom2_eq_rel ha))
  · rcases c₀ with ⟨⟨kc, relc, _⟩, _⟩
    simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
      RelAtom.relabel_def, RelAtom.subst_def] at ha
    obtain ⟨hk, hrel⟩ := atom_head_rel_eq ha
    subst hk; exact (R.clauses_head_ne _ hcH).2.1 rfl (EGTRSRel.base.inj hrel)

private lemma cr_rmCopy_head_ne {R : EGTRS L α} {c₀ : HornClause L α} (hcH : c₀ ∈ R.clauses)
    {τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ)} {rel : (EGTRSLanguage L).Relations 2}
    {u v : (EGTRSLanguage L).Term (α ⊕ ℕ)} (hnot : ∀ r : L.Relations 2, rel ≠ EGTRSRel.rmCopy r)
    (ha : ((c₀.toRM R).relabel Sum.inl).head.subst τ = ⟨2, rel, ![u, v]⟩) : False := by
  have hrm := clauses_relToRM_eq_rmCopy hcH; rcases c₀ with ⟨⟨kc, relc, _⟩, _⟩
  simp only [HornClause.toRM_def, RelAtom.toRM_def, HornClause.relabel_def,
    RelAtom.relabel_def, RelAtom.subst_def, hrm] at ha
  obtain ⟨hk, hrel⟩ := atom_head_rel_eq ha; subst hk; exact hnot relc hrel.symm

private lemma cr_special_head_ne {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    {h2 : c.head.arity = 2} (hmem : h2 ▸ c.head.rel ∈ ({EGTRSRel.base R.rewsRel, EGTRSRel.rewsPS,
      EGTRSRel.rewMod, EGTRSRel.rewsMod} : Set (EGTRSRel L 2)))
    {τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ)} {rel : (EGTRSLanguage L).Relations 2}
    {u v : (EGTRSLanguage L).Term (α ⊕ ℕ)} (hnot : rel ∉ ({EGTRSRel.base R.rewsRel, EGTRSRel.rewsPS,
      EGTRSRel.rewMod, EGTRSRel.rewsMod} : Set (EGTRSRel L 2)))
    (ha : c.head.subst τ = ⟨2, rel, ![u, v]⟩) : False := by
  rcases c with ⟨⟨kc, relc, _⟩, _⟩; simp only [RelAtom.subst_def] at ha
  obtain ⟨hk, hrel⟩ := atom_head_rel_eq ha; dsimp at h2 hmem; subst hk; dsimp at hmem hrel
  exact hnot (hrel ▸ hmem)

/-- Exact positional decomposition of `R.RewRM`. -/
theorem rewRM_iff_exists_activePos (R : EGTRS L α) (s t : L.Term α) :
    R.RewRM s t ↔
      ∃ p ∈ s.activePositions R.μ, ∃ (r : RewriteRule L α) (σ : α → L.Term α),
        r ∈ R.rules ∧ s.subtermAt p = some (r.lhs.subst σ) ∧
        (∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) ∧
        t = s.replaceAt p (r.rhs.subst σ) := by
  constructor
  · intro h
    obtain ⟨p, hp, _, _, hsub, ⟨r, σ, hr, rfl, hcond, rfl⟩, rfl⟩ :=
      hornDerives_pos_decomp (μ := R.μ)
        (P := fun w₁ w₂ ↦ ∃ (r : RewriteRule L α) (σ : α → L.Term α), r ∈ R.rules ∧
          w₁ = r.lhs.subst σ ∧ (∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) ∧
          w₂ = r.rhs.subst σ)
        (fun {c} hc {τ u v} ha hbody ↦ by
          rcases cr_clause_cases hc with hEq | ⟨k, f, i, hi, rfl | rfl⟩ | ⟨r, hr, rfl | rfl⟩ |
            ⟨c₀, hcH, rfl⟩ | ⟨h2, hmem⟩ <;> try cases atom2_eq_rel ha
          · exact False.elim (theoryEq_head_ne_rewRel hEq ha)
          · exact Or.inl ⟨k, f, i, hi, rfl⟩
          · right; intro s₀
            rw [ruleHornClause_relabel_subst] at ha; obtain ⟨hu, hv⟩ := atom2_eq_args ha
            subst hu; subst hv
            let σ : α → L.Term α := fun x ↦ (τ (Sum.inl x)).ofEGTRS.subst (retractSub s₀)
            refine ⟨r, σ, hr, ?_, fun a ha' ↦ cond_sat_retract s₀ a τ (hbody _ (by
              simp only [ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toRM_def,
                HornClause.relabel_def, RelAtom.relabel_def, List.mem_map]
              exact ⟨_, ⟨a, ha', rfl⟩, rfl⟩)), ?_⟩ <;>
              simp [RewriteRule.toRM_def, Term.subst_relabel, ofEGTRS_subst_retract, σ]
          · exact False.elim (cr_rmCopy_head_ne hcH (fun _ h ↦ by cases h) ha)
          · refine False.elim (cr_special_head_ne (h2 := h2) hmem ?_ ha)
            rintro (h | h | h | h) <;> try cases h
            exact R.distinguished_ne.2.2 (EGTRSRel.base.inj h)) h
    exact ⟨p, hp, r, σ, hr, hsub, hcond, rfl⟩
  · rintro ⟨p, hp, r, σ, hr, hsub, hcond, rfl⟩
    exact Term.replaceAt_rel_of_active R.isMuPropagating_rewRM hp hsub
      (ruleHornClause_root_derives
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨r.toRM R, ⟨r, hr, rfl⟩, rfl⟩))))))
        σ fun a ha ↦ (CondAtom.satisfies_fo_iff ..).mp (hcond a ha))

private lemma rewRMPS_rule_root {R : EGTRS L α} {r : RewriteRule L α} (hr : r ∈ R.rules)
    (σ : α → L.Term α) {w : L.Term α} (heq : R.EqMod w (r.lhs.subst σ))
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) :
    R.RewRMPS w (r.rhs.subst σ) := by
  let τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
    | Sum.inl x => (σ x).toEGTRS.relabel Sum.inl | Sum.inr _ => w.toEGTRS.relabel Sum.inl
  have hhead : (ruleRlEqClause (EGTRSRel.base R.eqRel) EGTRSRel.rewPS (r.toRM R)).head.subst τ =
      ⟨2, EGTRSRel.rewPS, ![w.toEGTRS.relabel Sum.inl,
        (r.rhs.subst σ).toEGTRS.relabel Sum.inl]⟩ := by
    simp only [ruleRlEqClause_def, rel2Atom_def, fvar_def, atom2_subst]
    refine congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 EGTRSRel.rewPS) (fin2_eq _ _ rfl ?_)
    simp [RewriteRule.toRM_def, Term.subst_relabel, τ, Term.toEGTRS_subst, Function.comp_def]
  rw [EGTRS.rewRMPS_iff, ← hhead]
  refine HornDerives.step (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
    ⟨r.toRM R, ⟨r, hr, rfl⟩, rfl⟩))))) τ fun b hb ↦ ?_
  simp only [ruleRlEqClause_def, RewriteRule.toRM_def, List.mem_cons, List.mem_map] at hb
  rcases hb with rfl | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  · have hprem : (rel2Atom (L' := EGTRSLanguage L) (α := α) (EGTRSRel.base R.eqRel) (fvar 0)
        (r.lhs.toEGTRS.relabel Sum.inl)).subst τ = ⟨2, EGTRSRel.base R.eqRel,
          ![w.toEGTRS.relabel Sum.inl, (r.lhs.subst σ).toEGTRS.relabel Sum.inl]⟩ := by
      simp only [rel2Atom_def, fvar_def, atom2_subst]
      refine congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
        (fin2_eq _ _ rfl ?_)
      simp [Term.subst_relabel, τ, Term.toEGTRS_subst, Function.comp_def]
    rw [hprem]; exact HornDerives.mono (theoryEqClauses_subset_crTheoryClauses R) heq
  · simpa [RelAtom.subst_def, RelAtom.relabel_def, Term.subst_relabel, τ, Function.comp_def,
      Term.toEGTRS_relabel] using (CondAtom.satisfies_fo_iff ..).mp (hcond a ha)

/-- Exact positional decomposition of `R.RewRMPS` when `R.eqRel` does not depend on `R.rules`. -/
theorem rewRMPS_iff_exists_activePos (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    (s t : L.Term α) :
    R.RewRMPS s t ↔
      ∃ p ∈ s.activePositions R.μ, ∃ (r : RewriteRule L α) (σ : α → L.Term α),
        r ∈ R.rules ∧ (∃ w, s.subtermAt p = some w ∧ R.EqMod w (r.lhs.subst σ)) ∧
        (∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) ∧
        t = s.replaceAt p (r.rhs.subst σ) := by
  constructor
  · intro h
    obtain ⟨p, hp, w, _, hsub, ⟨r, σ, hr, heqw, hcond, rfl⟩, rfl⟩ :=
      hornDerives_pos_decomp (μ := R.μ)
        (P := fun w₁ w₂ ↦ ∃ (r : RewriteRule L α) (σ : α → L.Term α), r ∈ R.rules ∧
          R.EqMod w₁ (r.lhs.subst σ) ∧ (∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) ∧
          w₂ = r.rhs.subst σ)
        (fun {c} hc {τ u v} ha hbody ↦ by
          rcases cr_clause_cases hc with (hcEq | ⟨c₀, _, rfl⟩) | ⟨k, f, i, hi, rfl | rfl⟩ |
            ⟨r, hr, rfl | rfl⟩ | ⟨c₀, hcH, rfl⟩ | ⟨h2, hmem⟩ <;> try cases atom2_eq_rel ha
          · obtain ⟨h2, hrel⟩ := hornClausesEq_head_eqRel hcEq
            rcases c with ⟨⟨kc, relc, _⟩, _⟩; dsimp at h2 hrel; subst h2; dsimp at hrel; subst hrel
            cases atom2_eq_rel ha
          · rcases c₀ with ⟨⟨kc, relc, _⟩, _⟩
            simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
              RelAtom.relabel_def, RelAtom.subst_def] at ha
            obtain ⟨hk, hrel⟩ := atom_head_rel_eq ha; subst hk; cases hrel
          · exact Or.inl ⟨k, f, i, hi, rfl⟩
          · right; intro s₀
            simp only [ruleRlEqClause_def, rel2Atom_def, fvar_def, atom2_subst] at ha
            obtain ⟨hu, hv⟩ := atom2_eq_args ha; subst hu; subst hv
            let σ : α → L.Term α := fun x ↦ (τ (Sum.inl x)).ofEGTRS.subst (retractSub s₀)
            refine ⟨r, σ, hr, ?_, fun a ha' ↦ cond_sat_retract s₀ a τ (hbody _ (by
              simp only [ruleRlEqClause_def, RewriteRule.toRM_def, List.mem_cons, List.mem_map]
              exact Or.inr ⟨_, ⟨a, ha', rfl⟩, rfl⟩)), ?_⟩
            · have hb0 := HornDerives.subst (hbody (rel2Atom (EGTRSRel.base R.eqRel) (fvar 0)
                ((r.toRM R).lhs.relabel Sum.inl)) (by simp [ruleRlEqClause_def]))
                (fun z ↦ (retractSub s₀ z).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ))
              have heq0 : ((rel2Atom (L' := EGTRSLanguage L) (α := α) (EGTRSRel.base R.eqRel)
                  (fvar 0) ((r.toRM R).lhs.relabel Sum.inl)).subst τ).subst
                  (fun z ↦ (retractSub s₀ z).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)) =
                  ⟨2, EGTRSRel.base R.eqRel,
                    ![((τ (Sum.inr 0)).ofEGTRS.subst (retractSub s₀)).toEGTRS.relabel Sum.inl,
                      (r.lhs.subst σ).toEGTRS.relabel Sum.inl]⟩ := by
                simp only [rel2Atom_def, fvar_def, atom2_subst, RewriteRule.toRM_def]
                exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
                  (fin2_eq _ _ (retract_relabel_raw s₀ (τ (Sum.inr 0)))
                    (term_relabel_subst_retract s₀ r.lhs τ))
              exact hornDerives_cr_to_theoryEq R (heq0 ▸ hb0) hnodep
            · simp [RewriteRule.toRM_def, Term.subst_relabel, ofEGTRS_subst_retract, σ]
          · exact False.elim (cr_rmCopy_head_ne hcH (fun _ h ↦ by cases h) ha)
          · exact False.elim (cr_special_head_ne (h2 := h2) hmem (by
              rintro (h | h | h | h) <;> cases h) ha)) h
    exact ⟨p, hp, r, σ, hr, ⟨w, hsub, heqw⟩, hcond, rfl⟩
  · rintro ⟨p, hp, r, σ, hr, ⟨w, hsub, heqw⟩, hcond, rfl⟩
    exact Term.replaceAt_rel_of_active R.isMuPropagating_rewRMPS hp hsub
      (rewRMPS_rule_root hr σ heqw hcond)

/-- Exact positional decomposition of `R.RewOrientedEq` when `R.eqRel` does not depend on
`R.rules`. -/
theorem rewOrientedEq_iff_exists_activePos (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    (s t : L.Term α) :
    R.RewOrientedEq s t ↔
      ∃ p ∈ s.activePositions R.μ, ∃ (e : RewriteRule L α) (σ : α → L.Term α),
        e ∈ R.orientEquations ∧ s.subtermAt p = some (e.lhs.subst σ) ∧
        (∀ a ∈ e.cond, (CondAtom.fo a.toEGTRS).Satisfies R σ) ∧
        t = s.replaceAt p (e.rhs.subst σ) := by
  constructor
  · intro h
    obtain ⟨p, hp, _, _, hsub, ⟨e, σ, he, rfl, hcond, rfl⟩, rfl⟩ :=
      hornDerives_pos_decomp (μ := R.μ)
        (P := fun w₁ w₂ ↦ ∃ (e : RewriteRule L α) (σ : α → L.Term α), e ∈ R.orientEquations ∧
          w₁ = e.lhs.subst σ ∧ (∀ a ∈ e.cond, (CondAtom.fo a.toEGTRS).Satisfies R σ) ∧
          w₂ = e.rhs.subst σ)
        (fun {c} hc {τ u v} ha hbody ↦ by
          rcases hc with ((hcl | ⟨k, f, i, hi, rfl⟩) | ⟨_, ⟨e, he, rfl⟩, rfl⟩) | hEq
          · rcases hcl with rfl | rfl <;>
              exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.2.2.symm
          · exact Or.inl ⟨k, f, i, hi, rfl⟩
          · right; intro s₀
            rw [ruleHornClause_relabel_subst] at ha; obtain ⟨hu, hv⟩ := atom2_eq_args ha
            subst hu; subst hv
            let σ : α → L.Term α := fun x ↦ (τ (Sum.inl x)).ofEGTRS.subst (retractSub s₀)
            refine ⟨e, σ, he, ?_, fun a ha' ↦ ?_, ?_⟩
            · simp [RewriteRule.toEGTRS_def, Term.subst_relabel, ofEGTRS_subst_retract, σ]
            · have hb := HornDerives.subst (hbody (a.toEGTRS.relabel Sum.inl) (by
                simp only [ruleHornClause_def, RewriteRule.toHornClause_def,
                  RewriteRule.toEGTRS_def,
                  HornClause.relabel_def, RelAtom.relabel_def, List.mem_map]
                exact ⟨_, ⟨a, ha', rfl⟩, rfl⟩))
                (fun z ↦ (retractSub s₀ z).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ))
              have heq0 : ((a.toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)).subst τ).subst
                  (fun z ↦ (retractSub s₀ z).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)) =
                  ⟨a.arity, EGTRSRel.base a.rel,
                    fun i ↦ ((a.args i).subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)⟩ := by
                simp only [RelAtom.subst_def, RelAtom.relabel_def, RelAtom.toEGTRS_def]
                congr 1; funext j; exact term_relabel_subst_retract s₀ (a.args j) τ
              rw [CondAtom.satisfies_fo_toEGTRS_iff]
              change HornDerives R.crTheoryClauses ⟨a.arity, EGTRSRel.base a.rel,
                fun i ↦ ((a.args i).subst σ).toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)⟩
              exact HornDerives.mono (theoryEqClauses_subset_crTheoryClauses R)
                (hornDerives_orient_to_theoryEq R (heq0 ▸ hb)
                  (not_dep_of_mem_orientEquations hnodep he ha'))
            · simp [RewriteRule.toEGTRS_def, Term.subst_relabel, ofEGTRS_subst_retract, σ]
          · exact False.elim (theoryEq_head_ne_rewRel hEq ha)) h
    exact ⟨p, hp, e, σ, he, hsub, hcond, rfl⟩
  · rintro ⟨p, hp, e, σ, he, hsub, hcond, rfl⟩
    refine Term.replaceAt_rel_of_active R.isMuPropagating_rewOrientedEq hp hsub
      (ruleHornClause_root_derives (Or.inl (Or.inr ⟨e.toEGTRS, ⟨e, he, rfl⟩, rfl⟩)) σ fun a ha ↦ ?_)
    have hder : HornDerives R.crTheoryClauses
        ⟨a.arity, EGTRSRel.base a.rel, fun i ↦ ((a.args i).subst σ).toEGTRS.relabel Sum.inl⟩ := by
      simpa [RelAtom.subst_def, RelAtom.relabel_def, RelAtom.toEGTRS_def, Term.toEGTRS_subst] using
        (CondAtom.satisfies_fo_iff ..).mp (hcond a ha)
    have hgoal : (a.toEGTRS.subst fun x ↦ (σ x).toEGTRS).relabel (Sum.inl : α → α ⊕ ℕ) =
        ⟨a.arity, EGTRSRel.base a.rel, fun i ↦ ((a.args i).subst σ).toEGTRS.relabel Sum.inl⟩ := by
      simp [RelAtom.subst_def, RelAtom.relabel_def, RelAtom.toEGTRS_def, Term.toEGTRS_subst]
    rw [hgoal]
    exact HornDerives.mono Set.subset_union_right
      (hornDerives_cr_to_theoryEq R hder (not_dep_of_mem_orientEquations hnodep he ha))

private lemma mem_activePositions_replaceAt_self {μ : ReplacementMap L} {t u : L.Term α}
    {p : TermPos} (hp : p ∈ t.activePositions μ) : p ∈ (t.replaceAt p u).activePositions μ := by
  induction p generalizing t with
  | nil => exact Term.nil_mem_activePositions μ _
  | cons i p ih =>
    cases t with
    | var _ => simp at hp
    | func f ts =>
      obtain ⟨hi, hμ, hp'⟩ := (Term.cons_mem_activePositions_func μ f ts i p).mp hp
      simp only [Term.replaceAt_func_cons, hi, dite_true]
      exact (Term.cons_mem_activePositions_func μ f _ i p).mpr
        ⟨hi, hμ, by simpa [Function.update_self] using ih hp'⟩

/-- Every Peterson--Stickel rewrite step `R.RewRMPS` factors as an `R.EqMod` equivalence step
followed by an `R.RewRM` step when `R.eqRel` does not depend on `R.rules`. -/
theorem rewRMPS_le_comp_eqMod_rewRM (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    {s t : L.Term α} (h : R.RewRMPS s t) : ∃ s', R.EqMod s s' ∧ R.RewRM s' t := by
  obtain ⟨p, hp, r, σ, hr, ⟨w, hsub, heqw⟩, hcond, rfl⟩ :=
    (R.rewRMPS_iff_exists_activePos hnodep s t).mp h
  refine ⟨s.replaceAt p (r.lhs.subst σ),
    Term.replaceAt_rel_of_active R.isMuPropagating_eqMod hp hsub heqw,
    (R.rewRM_iff_exists_activePos _ _).mpr ⟨p, mem_activePositions_replaceAt_self hp, r, σ, hr,
      Term.subtermAt_replaceAt_self (Term.activePositions_subset_positions R.μ s hp), hcond,
      (Term.replaceAt_replaceAt_self s (r.lhs.subst σ) (r.rhs.subst σ) p).symm⟩⟩

end EGTRS

/-! ### Active-position dichotomy and variable-peak lifting -/

section VarPeakLifting

variable {L : Language.{u, v}} {α β : Type w}

/-- Every `μ`-active position of `t.subst σ` is either a `μ`-active non-variable position of `t`
or decomposes as `q ++ u` for some `μ`-active variable position `q` of `x` in `t` and a
`μ`-active position `u` of `σ x`. -/
theorem Term.activePos_dichotomy {μ : ReplacementMap L} {t : L.Term α} {σ : α → L.Term β}
    {p : TermPos} (hp : p ∈ (t.subst σ).activePositions μ) :
    p ∈ t.activeNonVarPositions μ ∨
      ∃ q x u, q ∈ t.activeVarPositions μ x ∧ p = q ++ u ∧ u ∈ (σ x).activePositions μ :=
  (Term.activePositions_subst_cases hp).imp_right fun ⟨q, u, x, h⟩ ↦ ⟨q, x, u, h⟩

private lemma not_mem_frozenVars_child {μ : ReplacementMap L} {k : ℕ} {f : L.Functions k}
    {ts : Fin k → L.Term α} {x : α} (hx : x ∉ (Term.func f ts).frozenVars μ) (i : Fin k) :
    x ∉ (ts i).frozenVars μ := fun hfr ↦ by
  obtain ⟨p, hp, hsub⟩ := (Term.mem_frozenVars_iff μ (ts i) x).mp hfr
  exact hx ⟨i.1 :: p, ⟨by simpa using hp.1, fun hact ↦
    hp.2 ((Term.cons_mem_activePositions_func μ f ts i.1 p).mp hact).2.2⟩, by simpa using hsub⟩

private lemma isMuHomogeneous_child {μ : ReplacementMap L} {k : ℕ} {f : L.Functions k}
    {ts : Fin k → L.Term α} (hhom : (Term.func f ts).IsMuHomogeneous μ)
    {i : Fin k} (hi : i ∈ μ f) : (ts i).IsMuHomogeneous μ := by
  rw [Term.isMuHomogeneous_iff, Set.disjoint_left]
  intro y ⟨p, hp, hsub⟩
  exact not_mem_frozenVars_child (Set.disjoint_left.mp hhom
    ⟨i.1 :: p, (Term.cons_mem_activePositions_func μ f ts i.1 p).mpr ⟨i.2, hi, hp⟩,
      by simpa [i.2] using hsub⟩) i

private lemma subst_update_eq_of_not_mem_mu [DecidableEq α] {μ : ReplacementMap L} {k : ℕ}
    {f : L.Functions k} {ts : Fin k → L.Term α} {x : α}
    (hx : x ∉ (Term.func f ts).frozenVars μ) {i : Fin k} (hi : i ∉ μ f)
    (σ : α → L.Term β) (u : L.Term β) :
    (ts i).subst σ = (ts i).subst (Function.update σ x u) :=
  Term.subst_eq_of_eq_on_varPositions fun y ⟨q, hq⟩ ↦ by
    by_cases hy : y = x
    · subst hy; rw [Term.mem_varPositions_iff] at hq
      exact absurd ⟨i.1 :: q, ⟨by simp [hq], fun hact ↦
        hi ((Term.cons_mem_activePositions_func μ f ts i.1 q).mp hact).2.1⟩, by simpa using hq⟩ hx
    · simp [hy]

private lemma func_reflTransGen_of_forall {μ : ReplacementMap L}
    {rel : L.Term β → L.Term β → Prop} (hprop : Term.IsMuPropagating μ rel)
    {k : ℕ} (f : L.Functions k) (us vs : Fin k → L.Term β)
    (hact : ∀ i : Fin k, i ∈ μ f → Relation.ReflTransGen rel (us i) (vs i))
    (hfrz : ∀ i : Fin k, i ∉ μ f → us i = vs i) :
    Relation.ReflTransGen rel (Term.func f us) (Term.func f vs) := by
  classical
  have haux : ∀ n ≤ k, Relation.ReflTransGen rel (Term.func f us)
      (Term.func f (fun j ↦ if j.1 < n then vs j else us j)) := fun n hn ↦ by
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ m ih =>
      let j₀ : Fin k := ⟨m, Nat.lt_of_succ_le hn⟩
      let ws : Fin k → L.Term β := fun j ↦ if j.1 < m then vs j else us j
      have hupd : (fun j : Fin k ↦ if j.1 < m + 1 then vs j else us j) =
          Function.update ws j₀ (vs j₀) := by
        funext j; by_cases hj : j = j₀
        · subst hj; simp [j₀]
        · rw [Function.update_of_ne hj]; have hne : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
          by_cases hlt : j.1 < m <;> simp [ws, hlt, le_iff_lt_or_eq, hne]
      rw [hupd]
      by_cases hμ : j₀ ∈ μ f
      · exact (ih (Nat.le_of_succ_le hn)).trans
          (hprop.reflTransGen f ws j₀ (vs j₀) hμ (by simpa [ws, j₀] using hact j₀ hμ))
      · have heq : vs j₀ = ws j₀ := by simp [ws, j₀, hfrz j₀ hμ]
        rw [heq, Function.update_eq_self]; exact ih (Nat.le_of_succ_le hn)
  simpa using haux k (le_refl k)

/-- In a `μ`-homogeneous term `t`, replacing a `μ`-active occurrence `p` of `x` in `t.subst σ`
by `u` where `rel (σ x) u` yields a reflexive-transitive `rel`-reduction to
`t.subst (Function.update σ x u)` whenever `rel` is `μ`-propagating. -/
theorem Term.subst_replaceAt_reflTransGen_of_muHom [DecidableEq α] {μ : ReplacementMap L}
    {rel : L.Term β → L.Term β → Prop} (hprop : Term.IsMuPropagating μ rel)
    {t : L.Term α} (hhom : t.IsMuHomogeneous μ) {p : TermPos} {x : α}
    (hp : p ∈ t.activeVarPositions μ x) {σ : α → L.Term β} {u : L.Term β}
    (hrel : rel (σ x) u) :
    Relation.ReflTransGen rel ((t.subst σ).replaceAt p u) (t.subst (Function.update σ x u)) := by
  have hx_nf : x ∉ t.frozenVars μ := Set.disjoint_left.mp hhom ⟨p, hp⟩
  induction t generalizing p with
  | var _ =>
    cases p with
    | nil =>
      simp only [Term.mem_activeVarPositions_iff, Term.subtermAt_nil, Option.some.injEq,
        Term.var.injEq] at hp
      obtain ⟨_, rfl⟩ := hp; simp only [Term.subst, Term.replaceAt_nil, Function.update_self]
      exact Relation.ReflTransGen.refl
    | cons _ _ => simp at hp
  | func f ts ih =>
    cases p with
    | nil => simp at hp
    | cons i p' =>
      obtain ⟨hi, hμ, hp'⟩ := (Term.cons_mem_activePositions_func μ f ts i p').mp hp.1
      have hsub : (ts ⟨i, hi⟩).subtermAt p' = some (Term.var x) := by
        simpa [Term.subtermAt_func_cons, hi] using hp.2
      simp only [Term.subst, Term.replaceAt_func_cons, hi, dite_true]; let j₀ : Fin _ := ⟨i, hi⟩
      refine func_reflTransGen_of_forall hprop f _ _ (fun j _ ↦ ?_) (fun j hj ↦ ?_)
      · by_cases hjj₀ : j = j₀
        · subst hjj₀; rw [Function.update_self]
          exact ih j₀ (isMuHomogeneous_child hhom hμ) ⟨hp', hsub⟩
            (not_mem_frozenVars_child hx_nf j₀)
        · rw [Function.update_of_ne hjj₀]
          exact Term.subst_reflTransGen_of_not_frozen hprop (not_mem_frozenVars_child hx_nf j)
            (by rw [Function.update_self]; exact Relation.ReflTransGen.single hrel)
            (fun y hy ↦ by simp [hy])
      · have hne : j ≠ j₀ := fun h ↦ hj (h ▸ hμ)
        rw [Function.update_of_ne hne]; exact subst_update_eq_of_not_mem_mu hx_nf hj σ u

private lemma transGen_func_of_one_transGen {μ : ReplacementMap L}
    {rel : L.Term β → L.Term β → Prop} (hprop : Term.IsMuPropagating μ rel)
    {k : ℕ} (f : L.Functions k) (us vs : Fin k → L.Term β) (j₀ : Fin k) (hj₀ : j₀ ∈ μ f)
    (htrans : Relation.TransGen rel (us j₀) (vs j₀))
    (hact : ∀ i : Fin k, i ∈ μ f → Relation.ReflTransGen rel (us i) (vs i))
    (hfrz : ∀ i : Fin k, i ∉ μ f → us i = vs i) :
    Relation.TransGen rel (Term.func f us) (Term.func f vs) :=
  Relation.TransGen.trans_left (hprop.transGen f us j₀ (vs j₀) hj₀ htrans) <|
    func_reflTransGen_of_forall hprop f _ vs
      (fun i hi ↦ by by_cases hij : i = j₀; · subst hij; rw [Function.update_self]
                     · rw [Function.update_of_ne hij]; exact hact i hi)
      (fun i hi ↦ by
        have hne : i ≠ j₀ := fun h ↦ hi (h ▸ hj₀)
        rw [Function.update_of_ne hne]; exact hfrz i hi)

/-- If a variable `x` occurs at two distinct `μ`-active positions `p ≠ q` in a `μ`-homogeneous
term `t`, then `(t.subst σ).replaceAt p u` reduces in one or more `rel`-steps to
`t.subst (Function.update σ x u)` whenever `rel (σ x) u` and `rel` is `μ`-propagating. -/
theorem Term.subst_replaceAt_transGen_of_two_activeVarPos [DecidableEq α] {μ : ReplacementMap L}
    {rel : L.Term β → L.Term β → Prop} (hprop : Term.IsMuPropagating μ rel)
    {t : L.Term α} (hhom : t.IsMuHomogeneous μ) {p q : TermPos} {x : α}
    (hp : p ∈ t.activeVarPositions μ x) (hq : q ∈ t.activeVarPositions μ x) (hpq : p ≠ q)
    {σ : α → L.Term β} {u : L.Term β} (hrel : rel (σ x) u) :
    Relation.TransGen rel ((t.subst σ).replaceAt p u) (t.subst (Function.update σ x u)) := by
  have hx_nf : x ∉ t.frozenVars μ := Set.disjoint_left.mp hhom ⟨p, hp⟩
  induction t generalizing p q with
  | var _ =>
    cases p with
    | nil => cases q with | nil => exact absurd rfl hpq | cons _ _ => simp at hq
    | cons _ _ => simp at hp
  | func f ts ih =>
    cases p with
    | nil => simp at hp
    | cons i p' =>
      cases q with
      | nil => simp at hq
      | cons j q' =>
        obtain ⟨hi, hμi, hp'⟩ := (Term.cons_mem_activePositions_func μ f ts i p').mp hp.1
        obtain ⟨hj, hμj, hq'⟩ := (Term.cons_mem_activePositions_func μ f ts j q').mp hq.1
        have hsubp : (ts ⟨i, hi⟩).subtermAt p' = some (Term.var x) := by
          simpa [Term.subtermAt_func_cons, hi] using hp.2
        have hsubq : (ts ⟨j, hj⟩).subtermAt q' = some (Term.var x) := by
          simpa [Term.subtermAt_func_cons, hj] using hq.2
        simp only [Term.subst, Term.replaceAt_func_cons, hi, dite_true]
        let i₀ : Fin _ := ⟨i, hi⟩; let j₀ : Fin _ := ⟨j, hj⟩
        have hhom_i : (ts i₀).IsMuHomogeneous μ := isMuHomogeneous_child hhom hμi
        have hall : ∀ m : Fin _, m ∈ μ f → Relation.ReflTransGen rel
            (Function.update (fun m ↦ (ts m).subst σ) i₀ (((ts i₀).subst σ).replaceAt p' u) m)
            ((ts m).subst (Function.update σ x u)) := fun m _ ↦ by
          by_cases hmi : m = i₀
          · subst hmi; rw [Function.update_self]
            exact Term.subst_replaceAt_reflTransGen_of_muHom hprop hhom_i ⟨hp', hsubp⟩ hrel
          · rw [Function.update_of_ne hmi]
            exact Term.subst_reflTransGen_of_not_frozen hprop (not_mem_frozenVars_child hx_nf m)
              (by rw [Function.update_self]; exact Relation.ReflTransGen.single hrel)
              (fun y hy ↦ by simp [hy])
        have hfrz : ∀ m : Fin _, m ∉ μ f →
            Function.update (fun m ↦ (ts m).subst σ) i₀ (((ts i₀).subst σ).replaceAt p' u) m =
            (ts m).subst (Function.update σ x u) := fun m hm ↦ by
          have hne : m ≠ i₀ := fun h ↦ hm (h ▸ hμi)
          rw [Function.update_of_ne hne]; exact subst_update_eq_of_not_mem_mu hx_nf hm σ u
        by_cases hij : i = j
        · subst hij; refine transGen_func_of_one_transGen hprop f _ _ i₀ hμi ?_ hall hfrz
          rw [Function.update_self]
          exact ih i₀ hhom_i ⟨hp', hsubp⟩ ⟨hq', hsubq⟩ (fun h ↦ hpq (congrArg (i :: ·) h))
            (not_mem_frozenVars_child hx_nf i₀)
        · have hij₀ : j₀ ≠ i₀ := fun h ↦ hij (Fin.ext_iff.mp h).symm
          refine transGen_func_of_one_transGen hprop f _ _ j₀ hμj ?_ hall hfrz
          rw [Function.update_of_ne hij₀]
          exact Term.subst_transGen_of_active hprop ⟨q', hq', hsubq⟩
            (not_mem_frozenVars_child hx_nf j₀)
            (by rw [Function.update_self]; exact Relation.TransGen.single hrel)
            (fun y hy ↦ by simp [hy])

end VarPeakLifting

end PositionalDecomposition

end FirstOrder.Language
