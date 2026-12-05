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

/-!
# Down Conditional Pairs and Inner-Theory Semantics for EGTRSs

Develops the positional characterization of `EGTRS.InnerRewRM`, inner-theory satisfaction,
feasibility, and joinability (`CondAtom.SatisfiesInner`, `ConditionalPair.SatisfiesInnerCond`,
`ConditionalPair.IsInnerFeasible`, `ConditionalPair.IsInnerInfeasible`,
`ConditionalPair.IsInnerJoinableRel`, `ConditionalPair.IsInnerJoinableMod`), Down Conditional
Pairs (`RewriteRule.dcp`, `EGTRS.dcpSet`), their semantic characterization, and separation
witnesses inside `namespace FirstOrder.Language`. All results use standard Lean axioms only.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

section Helpers

variable {L : Language.{u, v}} {α : Type w}

private lemma fin2_eq {β : Sort*} (f g : Fin 2 → β) (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext fun i ↦ match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, h⟩ => absurd h (by omega)

private lemma atom2_eq_args_aux {L' : Language.{u, v}} {γ : Type*} {r₁ r₂ : L'.Relations 2}
    {ts₁ ts₂ : Fin 2 → L'.Term γ}
    (h : (⟨2, r₁, ts₁⟩ : RelAtom L' γ) = ⟨2, r₂, ts₂⟩) : ts₁ = ts₂ := by cases h; rfl

private lemma atom2_eq_args {L' : Language.{u, v}} {γ : Type*} {r₁ r₂ : L'.Relations 2}
    {u₁ v₁ u₂ v₂ : L'.Term γ}
    (h : (⟨2, r₁, ![u₁, v₁]⟩ : RelAtom L' γ) = ⟨2, r₂, ![u₂, v₂]⟩) : u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨congrFun (atom2_eq_args_aux h) 0, congrFun (atom2_eq_args_aux h) 1⟩

private lemma atom2_subst {L' : Language.{u, v}} {γ δ : Type*} (r : L'.Relations 2)
    (u v : L'.Term γ) (σ : γ → L'.Term δ) :
    ((⟨2, r, ![u, v]⟩ : RelAtom L' γ).subst σ) = ⟨2, r, ![u.subst σ, v.subst σ]⟩ := by
  simp only [RelAtom.subst_def]; exact congrArg (RelAtom.mk 2 r) (fin2_eq _ _ rfl rfl)

@[simp] private lemma term_subst_func {L' : Language.{u, v}} {γ δ : Type*}
    (σ : γ → L'.Term δ) {k : ℕ} (f : L'.Functions k) (ts : Fin k → L'.Term γ) :
    (Term.func f ts).subst σ = Term.func f (fun i ↦ (ts i).subst σ) := rfl

@[simp] private lemma term_relabel_func {L' : Language.{u, v}} {γ δ : Type*}
    (g : γ → δ) {k : ℕ} (f : L'.Functions k) (ts : Fin k → L'.Term γ) :
    (Term.func f ts).relabel g = Term.func f (fun i ↦ (ts i).relabel g) := rfl

private lemma propClause_head_subst {L' : Language.{u, v}} (rel : L'.Relations 2) {k : ℕ}
    (f : L'.Functions k) (i : Fin k) (σ : α ⊕ ℕ → L'.Term (α ⊕ ℕ)) :
    ((EGTRS.propClause (α := α) rel f i).head.subst σ) =
      ⟨2, rel, ![Term.func f (fun j : Fin k ↦ σ (Sum.inr j.1)),
        Term.func f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i (σ (Sum.inr k)))]⟩ := by
  simp only [EGTRS.propClause_def, EGTRS.rel2Atom_def, EGTRS.fvar_def, atom2_subst, term_subst_func]
  refine congrArg (RelAtom.mk 2 rel) (fin2_eq _ _ rfl (congrArg (Term.func f) ?_))
  funext j; by_cases hj : j = i <;> simp [hj]

private lemma propClause_body_subst {L' : Language.{u, v}} (rel : L'.Relations 2) {k : ℕ}
    (i : Fin k) (σ : α ⊕ ℕ → L'.Term (α ⊕ ℕ)) :
    (EGTRS.rel2Atom (α := α) rel (EGTRS.fvar i.1) (EGTRS.fvar k)).subst σ =
      ⟨2, rel, ![σ (Sum.inr i.1), σ (Sum.inr k)]⟩ := by
  simp [EGTRS.rel2Atom_def, EGTRS.fvar_def, atom2_subst]

private lemma innerRedClause_head_subst {L' : Language.{u, v}} (innerRel : L'.Relations 2)
    {k : ℕ} (f : L'.Functions k) (i : Fin k) (r : RewriteRule L' α)
    (σ : α ⊕ ℕ → L'.Term (α ⊕ ℕ)) :
    ((EGTRS.innerRedClause innerRel f i r).head.subst σ) =
      ⟨2, innerRel,
        ![Term.func f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i
            ((r.lhs.relabel Sum.inl).subst σ)),
          Term.func f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i
            ((r.rhs.relabel Sum.inl).subst σ))]⟩ := by
  simp only [EGTRS.innerRedClause_def, EGTRS.rel2Atom_def, EGTRS.fvar_def, atom2_subst,
    term_subst_func]
  refine congrArg (RelAtom.mk 2 innerRel) (fin2_eq _ _ (congrArg (Term.func f) ?_)
    (congrArg (Term.func f) ?_)) <;> · funext j; by_cases hj : j = i <;> simp [hj]

private lemma ruleHornClause_relabel_subst {L' : Language.{u, v}} (rel : L'.Relations 2)
    (r : RewriteRule L' α) (σ : α ⊕ ℕ → L'.Term (α ⊕ ℕ)) :
    ((EGTRS.ruleHornClause rel r).head.subst σ) =
      ⟨2, rel, ![(r.lhs.relabel Sum.inl).subst σ, (r.rhs.relabel Sum.inl).subst σ]⟩ := by
  simp only [EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def, HornClause.relabel_def,
    RelAtom.relabel_def, RelAtom.subst_def]
  exact congrArg (RelAtom.mk 2 rel) (fin2_eq _ _ rfl rfl)

private lemma func_prop_hornDerives {Γ : Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ))}
    {rel : (EGTRSLanguage L).Relations 2} {μ : ReplacementMap L}
    (hprop : ∀ {k : ℕ} (f : L.Functions k) (i : Fin k), i ∈ μ f → EGTRS.propClause rel f i ∈ Γ)
    {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α) (i : Fin k) (u : L.Term α) (hi : i ∈ μ f)
    (hstep : HornDerives Γ ⟨2, rel, ![(ts i).toEGTRS.relabel Sum.inl, u.toEGTRS.relabel Sum.inl]⟩) :
    HornDerives Γ ⟨2, rel, ![(Term.func f ts).toEGTRS.relabel Sum.inl,
      (Term.func f (Function.update ts i u)).toEGTRS.relabel Sum.inl]⟩ := by
  let ts' : Fin k → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun j ↦ (ts j).toEGTRS.relabel Sum.inl
  let u' : (EGTRSLanguage L).Term (α ⊕ ℕ) := u.toEGTRS.relabel Sum.inl
  let σ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
    | Sum.inl x => Term.var (Sum.inl x) | Sum.inr n => if hn : n < k then ts' ⟨n, hn⟩ else u'
  have hts : (fun j : Fin k ↦ σ (Sum.inr j.1)) = ts' := by funext j; simp [σ, j.2]
  have hk : σ (Sum.inr k) = u' := by simp [σ]
  have hhead : (EGTRS.propClause (α := α) rel f i).head.subst σ =
      ⟨2, rel, ![(Term.func f ts).toEGTRS.relabel Sum.inl,
        (Term.func f (Function.update ts i u)).toEGTRS.relabel Sum.inl]⟩ := by
    rw [propClause_head_subst, hts, hk]; refine congrArg (RelAtom.mk 2 rel) (fin2_eq _ _ ?_ ?_)
    · rfl
    · dsimp
      congr 1; funext j
      by_cases hj : j = i <;> simp [hj, ts', u']
  rw [← hhead]; refine HornDerives.step (hprop f i hi) σ fun b hb ↦ ?_
  simp only [EGTRS.propClause_def, List.mem_singleton] at hb; subst hb
  rw [propClause_body_subst, congrFun hts i, hk]; exact hstep

private def retractSub (s₀ : L.Term α) : α ⊕ ℕ → L.Term α
  | Sum.inl x => Term.var x | Sum.inr _ => s₀

private lemma toEGTRS_ofEGTRS_id {β : Type*} (t : (EGTRSLanguage L).Term β) :
    t.ofEGTRS.toEGTRS = t := by
  induction t with | var _ => rfl | func _ _ ih => simp [Term.ofEGTRS_func, ih]

private lemma ofEGTRS_subst {β γ : Type*} (t : (EGTRSLanguage L).Term β)
    (τ : β → (EGTRSLanguage L).Term γ) :
    (t.subst τ).ofEGTRS = t.ofEGTRS.subst (fun x ↦ (τ x).ofEGTRS) := by
  induction t with | var _ => rfl | func _ _ ih => simp [Term.subst, Term.ofEGTRS_func, ih]

private lemma toEGTRS_relabel_subst (t : L.Term α) (σ : α → L.Term α)
    (τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ))
    (hτ : ∀ x, τ (Sum.inl x) = (σ x).toEGTRS.relabel Sum.inl) :
    (t.toEGTRS.relabel Sum.inl).subst τ = (t.subst σ).toEGTRS.relabel Sum.inl := by
  rw [Term.subst_relabel, Term.toEGTRS_subst, Term.relabel_subst]
  simp only [Function.comp_def, hτ]

private lemma cond_relabel_subst (R : EGTRS L α) (a : RelAtom L α) (σ : α → L.Term α)
    (τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ))
    (hτ : ∀ x, τ (Sum.inl x) = (σ x).toEGTRS.relabel Sum.inl) :
    ((a.toRM R).relabel Sum.inl).subst τ = ((a.subst σ).toRM R).relabel Sum.inl := by
  simp only [RelAtom.subst_def, RelAtom.relabel_def, RelAtom.toRM_def]
  exact congrArg (RelAtom.mk (L := EGTRSLanguage L) a.arity (R.relToRM a.rel))
    (funext fun j ↦ toEGTRS_relabel_subst (a.args j) σ τ hτ)

private lemma retract_relabel_self (s₀ s : L.Term α) :
    (s.toEGTRS.relabel (Sum.inl : α → α ⊕ ℕ)).ofEGTRS.subst (retractSub s₀) = s := by
  rw [← Term.toEGTRS_relabel, Term.ofEGTRS_toEGTRS, Term.subst_relabel]; exact Term.subst_var s

private def NotInnerRew : ∀ {k : ℕ}, EGTRSRel L k → Prop
  | _, EGTRSRel.innerRew => False | _, _ => True

private lemma notInnerRew_iff {k : ℕ} (rel : EGTRSRel L k) :
    NotInnerRew rel ↔ ∀ h : k = 2, h ▸ rel ≠ EGTRSRel.innerRew := by
  cases rel with
  | innerRew => exact ⟨False.elim, fun h ↦ h rfl rfl⟩
  | base _ | rmCopy _ | psCopy _ =>
    refine ⟨fun _ h heq ↦ ?_, fun _ ↦ trivial⟩
    subst h
    cases heq
  | rewMod | rewsMod | rewPS | rewsPS =>
    refine ⟨fun _ h heq ↦ ?_, fun _ ↦ trivial⟩
    cases heq

private lemma notInnerRew_relToRM (R : EGTRS L α) {k : ℕ} (r : L.Relations k) :
    NotInnerRew (R.relToRM r) := by
  rw [notInnerRew_iff]; intro h; subst h; dsimp; classical
  change (if r = R.eqRel then EGTRSRel.base r else if r = R.rewRel then EGTRSRel.rewMod
    else if r = R.rewsRel then EGTRSRel.rewsMod else EGTRSRel.rmCopy r) ≠ EGTRSRel.innerRew
  split_ifs <;> intro heq <;> cases heq

private lemma notInnerRew_map_toRM (R : EGTRS L α) {cs : List (RelAtom L α)}
    {b : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)}
    (hb : b ∈ (cs.map (RelAtom.toRM R)).map (fun x ↦ x.relabel Sum.inl)) :
    NotInnerRew b.rel := by
  rw [List.mem_map] at hb; obtain ⟨_, hb', rfl⟩ := hb
  rw [List.mem_map] at hb'; obtain ⟨a, _, rfl⟩ := hb'; exact notInnerRew_relToRM R a.rel

private lemma not_innerRew_of_crTheory {R : EGTRS L α}
    {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)} (hc : c ∈ R.crTheoryClauses) :
    NotInnerRew c.head.rel ∧ ∀ b ∈ c.body, NotInnerRew b.rel := by
  rcases hc with ((((hcEq | hcR) | hcRM) | hcRMod) | ⟨_, _, rfl⟩) | ⟨c₀, _, rfl⟩
  · rcases hcEq with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨_, _, rfl⟩, rfl⟩
    · rcases hcl with rfl | rfl | rfl <;>
        simp [NotInnerRew, EGTRS.reflClause_def, EGTRS.symmClause_def, EGTRS.transClause_def]
    · simp [NotInnerRew, EGTRS.propClause_def]
    · simp only [EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toEGTRS_def,
        HornClause.relabel_def, RelAtom.relabel_arity, RelAtom.relabel_rel, List.mem_map]
      exact ⟨trivial, fun b hb ↦ by rcases hb with ⟨_, ⟨_, _, rfl⟩, rfl⟩; trivial⟩
  · rcases hcR with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨_, _, rfl⟩, rfl⟩
    · rcases hcl with rfl | rfl <;> simp [NotInnerRew, EGTRS.reflClause_def, EGTRS.compClause_def]
    · simp [NotInnerRew, EGTRS.propClause_def]
    · simp only [EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toRM_def,
        HornClause.relabel_def, RelAtom.relabel_arity, RelAtom.relabel_rel]
      exact ⟨trivial, fun _ hb ↦ notInnerRew_map_toRM R hb⟩
  · rcases hcRM with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨_, _, rfl⟩, rfl⟩
    · rcases hcl with rfl | rfl <;> simp [NotInnerRew, EGTRS.reflClause_def, EGTRS.compClause_def]
    · simp [NotInnerRew, EGTRS.propClause_def]
    · simp only [EGTRS.ruleRlEqClause_def, RewriteRule.toRM_def, List.mem_cons]
      refine ⟨trivial, fun b hb ↦ ?_⟩
      rcases hb with rfl | hb'
      · exact trivial
      · exact notInnerRew_map_toRM R hb'
  · rcases hcRMod with ((hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨_, _, rfl⟩, rfl⟩) | rfl
    · rcases hcl with rfl | rfl <;> simp [NotInnerRew, EGTRS.reflClause_def, EGTRS.compClause_def]
    · simp [NotInnerRew, EGTRS.propClause_def]
    · simp only [EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toRM_def,
        HornClause.relabel_def, RelAtom.relabel_arity, RelAtom.relabel_rel]
      exact ⟨trivial, fun _ hb ↦ notInnerRew_map_toRM R hb⟩
    · simp [NotInnerRew, EGTRS.rewModEqClause_def]
  · simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
      RelAtom.relabel_arity, RelAtom.relabel_rel, List.mem_map]
    exact ⟨trivial, fun b hb ↦ by rcases hb with ⟨_, ⟨_, _, rfl⟩, rfl⟩; trivial⟩
  · exact ⟨notInnerRew_relToRM R c₀.head.rel, fun _ hb ↦ notInnerRew_map_toRM R hb⟩

end Helpers

section PositionalInnerRew

variable {L : Language.{u, v}} {α : Type w}

/-- `R.InnerRewRM` is `R.μ`-propagating. -/
theorem EGTRS.innerRewRM_isMuPropagating (R : EGTRS L α) :
    Term.IsMuPropagating R.μ R.InnerRewRM :=
  fun f ts i u hi hstep ↦
    func_prop_hornDerives (fun g j hj ↦ Or.inr ⟨_, g, j, hj, rfl⟩) f ts i u hi hstep

/-- `R.innerRewClauses` is conservative over `R.crTheoryClauses` outside `EGTRSRel.innerRew`. -/
theorem hornDerives_innerRewClauses_iff_crTheoryClauses (R : EGTRS L α)
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)}
    (ha : ∀ h : a.arity = 2, h ▸ a.rel ≠ EGTRSRel.innerRew) :
    HornDerives R.innerRewClauses a ↔ HornDerives R.crTheoryClauses a := by
  have hsub : R.crTheoryClauses ⊆ R.innerRewClauses :=
    Set.subset_union_left.trans Set.subset_union_left
  have hclosed : ∀ c ∈ R.innerRewClauses, NotInnerRew c.head.rel →
      c ∈ R.crTheoryClauses ∧ ∀ b ∈ c.body, NotInnerRew b.rel := by
    intro c hc hhead; rcases hc with (hcCR | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩
    · exact ⟨hcCR, (not_innerRew_of_crTheory hcCR).2⟩
    · exact absurd hhead (by simp [NotInnerRew])
    · exact absurd hhead (by simp [NotInnerRew])
  exact hornDerives_iff_of_rel_closed NotInnerRew hsub hclosed ((notInnerRew_iff _).mpr ha)

private lemma innerRed_side_eq (s₀ : L.Term α) (τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ))
    (t : L.Term α) : ((t.toEGTRS.relabel Sum.inl).subst τ).ofEGTRS.subst (retractSub s₀) =
      t.subst (fun x ↦ (τ (Sum.inl x)).ofEGTRS.subst (retractSub s₀)) := by
  simp [Term.subst_relabel, ofEGTRS_subst, Term.ofEGTRS_toEGTRS, Term.subst_subst]

private lemma raw_innerRewRM_to_pos {R : EGTRS L α}
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)} (h : HornDerives R.innerRewClauses a) :
    ∀ {u v : (EGTRSLanguage L).Term (α ⊕ ℕ)}, a = ⟨2, EGTRSRel.innerRew, ![u, v]⟩ →
      ∀ s₀ : L.Term α,
        let u' := u.ofEGTRS.subst (retractSub s₀); let v' := v.ofEGTRS.subst (retractSub s₀)
        ∃ p ∈ u'.activePositions R.μ, p ≠ [] ∧ ∃ (r : RewriteRule L α) (σ : α → L.Term α),
          r ∈ R.rules ∧ u'.subtermAt p = some (r.lhs.subst σ) ∧
          (∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) ∧
          v' = u'.replaceAt p (r.rhs.subst σ) := by
  induction h with
  | @step c hc τ hbody ih =>
    intro u v ha s₀
    rcases hc with (hcCR | ⟨k, f, i, r, hi, hr, rfl⟩) | ⟨k, f, i, hi, rfl⟩
    · exfalso; have hne : NotInnerRew (c.head.subst τ).rel := (not_innerRew_of_crTheory hcCR).1
      rw [ha] at hne; exact hne
    · rw [innerRedClause_head_subst] at ha; obtain ⟨hu, hv⟩ := atom2_eq_args ha
      let σ : α → L.Term α := fun x ↦ (τ (Sum.inl x)).ofEGTRS.subst (retractSub s₀)
      let ts : Fin k → L.Term α := fun j ↦ (τ (Sum.inr j.1)).ofEGTRS.subst (retractSub s₀)
      have hside : ∀ t : L.Term α,
          ((Term.func (L := EGTRSLanguage L) f (Function.update
            (fun j : Fin k ↦ τ (Sum.inr j.1)) i
            ((t.toEGTRS.relabel Sum.inl).subst τ))).ofEGTRS.subst (retractSub s₀)) =
          Term.func f (Function.update ts i (t.subst σ)) := by
        intro t; simp only [Term.ofEGTRS_func, term_subst_func]; congr 1; funext j
        by_cases hj : j = i
        · subst hj; simpa using innerRed_side_eq s₀ τ t
        · simp [hj, ts]
      have hu' : u.ofEGTRS.subst (retractSub s₀) =
          Term.func f (Function.update ts i (r.lhs.subst σ)) := by
        subst hu; simpa [RewriteRule.toRM_def] using hside r.lhs
      have hv' : v.ofEGTRS.subst (retractSub s₀) =
          Term.func f (Function.update ts i (r.rhs.subst σ)) := by
        subst hv; simpa [RewriteRule.toRM_def] using hside r.rhs
      refine ⟨[i.1], ?_, List.cons_ne_nil _ _, r, σ, hr, ?_, ?_, ?_⟩
      · rw [hu', Term.cons_mem_activePositions_func]; exact ⟨i.2, hi,
        Term.nil_mem_activePositions _ _⟩
      · rw [hu', Term.subtermAt_func_cons]; simp [i.2]
      · intro a ha'
        have hb := hbody ((a.toRM R).relabel Sum.inl) (by
          simp only [EGTRS.innerRedClause_def, RewriteRule.toRM_def, RelAtom.relabel_def,
            List.mem_map]
          exact ⟨_, ⟨a, ha', rfl⟩, rfl⟩)
        let ρ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) :=
          fun z ↦ (retractSub s₀ z).toEGTRS.relabel Sum.inl
        have hsub := HornDerives.subst hb ρ; rw [RelAtom.subst_subst] at hsub
        have hsub_eq := cond_relabel_subst R a σ (fun y ↦ (τ y).subst ρ) fun x ↦ by
          conv_lhs => rw [← toEGTRS_ofEGTRS_id (τ (Sum.inl x))]
          rw [Term.toEGTRS_subst, Term.relabel_subst]
        rw [hsub_eq] at hsub; rw [CondAtom.satisfies_fo_toRM_iff]
        exact (hornDerives_innerRewClauses_iff_crTheoryClauses R
          ((notInnerRew_iff _).mp (notInnerRew_relToRM R a.rel))).mp hsub
      · rw [hu', hv', Term.replaceAt_func_cons]; simp [i.2]
    · rw [propClause_head_subst] at ha; obtain ⟨hu, hv⟩ := atom2_eq_args ha
      obtain ⟨p, hp, _, r, σ, hr, hsub, hcond, hrep⟩ :=
        ih (EGTRS.rel2Atom EGTRSRel.innerRew (EGTRS.fvar i.1) (EGTRS.fvar k))
          (List.mem_singleton_self _) (propClause_body_subst EGTRSRel.innerRew i τ) s₀
      refine ⟨i.1 :: p, ?_, List.cons_ne_nil _ _, r, σ, hr, ?_, hcond, ?_⟩
      · subst hu; rw [Term.ofEGTRS_func, term_subst_func, Term.cons_mem_activePositions_func]
        exact ⟨i.2, hi, hp⟩
      · subst hu; simpa [Term.ofEGTRS_func, Term.subst, i.2] using hsub
      · subst hu; subst hv
        simp only [Term.ofEGTRS_func, Term.subst, Term.replaceAt_func_cons, i.2, dite_true]
        congr 1; funext j; by_cases hj : j = i
        · subst hj; simpa [Function.update_self] using hrep
        · simp [Function.update_of_ne hj]

private lemma innerRewRM_arg {R : EGTRS L α} {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α)
    (i : Fin k) (hi : i ∈ R.μ f) (r : RewriteRule L α) (hr : r ∈ R.rules) (σ : α → L.Term α)
    (hts : ts i = r.lhs.subst σ) (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) :
    R.InnerRewRM (Term.func f ts) (Term.func f (Function.update ts i (r.rhs.subst σ))) := by
  let τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
    | Sum.inl x => (σ x).toEGTRS.relabel Sum.inl
    | Sum.inr n => if hn : n < k then (ts ⟨n, hn⟩).toEGTRS.relabel Sum.inl
        else (r.lhs.subst σ).toEGTRS.relabel Sum.inl
  have hhead : (EGTRS.innerRedClause (L' := EGTRSLanguage L)
      EGTRSRel.innerRew f i (r.toRM R)).head.subst τ =
      ⟨2, EGTRSRel.innerRew, ![(Term.func f ts).toEGTRS.relabel Sum.inl,
        (Term.func f (Function.update ts i (r.rhs.subst σ))).toEGTRS.relabel Sum.inl]⟩ := by
    rw [innerRedClause_head_subst]
    refine congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 EGTRSRel.innerRew) (fin2_eq _ _ ?_ ?_)
    · dsimp
      congr 1; funext j; by_cases hj : j = i
      · subst hj; rw [Function.update_self, hts]
        exact toEGTRS_relabel_subst r.lhs σ τ (fun _ ↦ rfl)
      · simp [hj, τ]
    · dsimp
      congr 1; funext j; by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_self]
        exact toEGTRS_relabel_subst r.rhs σ τ (fun _ ↦ rfl)
      · simp [hj, τ]
  rw [EGTRS.innerRewRM_iff, ← hhead]
  refine HornDerives.step (Or.inl (Or.inr ⟨k, f, i, r, hi, hr, rfl⟩)) τ fun b hb ↦ ?_
  simp only [EGTRS.innerRedClause_def, RewriteRule.toRM_def, List.mem_map] at hb
  rcases hb with ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  rw [cond_relabel_subst R a σ τ (fun _ ↦ rfl)]
  exact HornDerives.mono (Set.subset_union_left.trans Set.subset_union_left)
    ((CondAtom.satisfies_fo_toRM_iff R a σ).mp (hcond a ha))

private lemma innerRewRM_of_nonRoot_pos {R : EGTRS L α} {p : TermPos} :
    ∀ {s : L.Term α}, p ∈ s.activePositions R.μ → p ≠ [] →
      ∀ (r : RewriteRule L α) (σ : α → L.Term α), r ∈ R.rules →
        s.subtermAt p = some (r.lhs.subst σ) →
        (∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) →
        R.InnerRewRM s (s.replaceAt p (r.rhs.subst σ)) := by
  induction p with
  | nil => intro _ _ hpne; exact absurd rfl hpne
  | cons i q ih =>
    intro s hp _ r σ hr hsub hcond; cases s with
    | var x => exact absurd hp (Term.not_cons_mem_activePositions_var R.μ x i q)
    | func f ts =>
      obtain ⟨hi, hμ, hq⟩ := (Term.cons_mem_activePositions_func R.μ f ts i q).mp hp
      simp only [Term.subtermAt_func_cons, hi, dite_true] at hsub
      simp only [Term.replaceAt_func_cons, hi, dite_true]
      cases q with
      | nil => simp only [Term.subtermAt_nil, Option.some.injEq] at hsub
               simpa [Term.replaceAt_nil] using innerRewRM_arg f ts ⟨i, hi⟩ hμ r hr σ hsub hcond
      | cons j q' => exact R.innerRewRM_isMuPropagating f ts ⟨i, hi⟩ _ hμ
                       (ih hq (List.cons_ne_nil j q') r σ hr hsub hcond)

/-- Exact positional characterization of inner rewriting `R.InnerRewRM`. -/
theorem EGTRS.innerRewRM_iff_exists_nonRoot_pos (R : EGTRS L α) (s t : L.Term α) :
    R.InnerRewRM s t ↔ ∃ p ∈ s.activePositions R.μ, p ≠ [] ∧ ∃ (r : RewriteRule L α)
      (σ : α → L.Term α), r ∈ R.rules ∧ s.subtermAt p = some (r.lhs.subst σ) ∧
        (∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) ∧
        t = s.replaceAt p (r.rhs.subst σ) := by
  constructor
  · intro h; have hpos := raw_innerRewRM_to_pos h rfl s
    rwa [retract_relabel_self s s, retract_relabel_self s t] at hpos
  · rintro ⟨p, hp, hpne, r, σ, hr, hsub, hcond, rfl⟩
    exact innerRewRM_of_nonRoot_pos hp hpne r σ hr hsub hcond

private lemma rewRM_rule_root_aux {R : EGTRS L α} {r : RewriteRule L α} (hr : r ∈ R.rules)
    (σ : α → L.Term α) (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) :
    R.RewRM (r.lhs.subst σ) (r.rhs.subst σ) := by
  let τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
    | Sum.inl x => (σ x).toEGTRS.relabel Sum.inl
    | Sum.inr _ => (r.lhs.subst σ).toEGTRS.relabel Sum.inl
  have hmem : EGTRS.ruleHornClause (EGTRSRel.base R.rewRel) (r.toRM R) ∈ R.crTheoryClauses :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨r.toRM R, ⟨r, hr, rfl⟩, rfl⟩)))))
  have hhead : (EGTRS.ruleHornClause (EGTRSRel.base R.rewRel) (r.toRM R)).head.subst τ =
      ⟨2, EGTRSRel.base R.rewRel,
        ![(r.lhs.subst σ).toEGTRS.relabel Sum.inl, (r.rhs.subst σ).toEGTRS.relabel Sum.inl]⟩ := by
    rw [ruleHornClause_relabel_subst]
    exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.rewRel))
      (fin2_eq _ _ (toEGTRS_relabel_subst r.lhs σ τ (fun _ ↦ rfl))
        (toEGTRS_relabel_subst r.rhs σ τ (fun _ ↦ rfl)))
  rw [EGTRS.rewRM_iff, ← hhead]; refine HornDerives.step hmem τ fun b hb ↦ ?_
  simp only [EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toRM_def,
    HornClause.relabel_def, List.mem_map] at hb
  rcases hb with ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  rw [cond_relabel_subst R a σ τ (fun _ ↦ rfl)]
  exact (CondAtom.satisfies_fo_toRM_iff R a σ).mp (hcond a ha)

/-- Every inner rewrite step `R.InnerRewRM` is a rewrite step `R.RewRM`. -/
theorem EGTRS.innerRewRM_le_rewRM (R : EGTRS L α) : R.InnerRewRM ≤ R.RewRM := by
  intro s t h; obtain ⟨p, hp, _, r, σ, hr, hsub, hcond, rfl⟩ :=
    (R.innerRewRM_iff_exists_nonRoot_pos s t).mp h
  have hprop : Term.IsMuPropagating R.μ R.RewRM := fun f ts i u hi hstep ↦
    func_prop_hornDerives (fun g j hj ↦ Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩))))))) f ts i u hi hstep
  exact Term.replaceAt_rel_of_active hprop hp hsub (rewRM_rule_root_aux hr σ hcond)

end PositionalInnerRew

section InnerSemantics

variable {L : Language.{u, v}} {α : Type w}

namespace CondAtom

/-- Inner-theory satisfaction of a conditional pair atom under substitution `σ` relative to `R`. -/
noncomputable def SatisfiesInner (R : EGTRS L α) (a : CondAtom L α) (σ : α → L.Term α) : Prop :=
  match a with
  | fo atom => HornDerives R.innerRewClauses ((atom.subst (fun x ↦ (σ x).toEGTRS)).relabel Sum.inl)
  | orientedEq s t => R.RewOrientedEq (s.subst σ) (t.subst σ)

/-- Definitional expansion of `CondAtom.SatisfiesInner`. -/
theorem satisfiesInner_def (R : EGTRS L α) (a : CondAtom L α) (σ : α → L.Term α) :
    a.SatisfiesInner R σ = (match a with
      | fo atom =>
          HornDerives R.innerRewClauses ((atom.subst (fun x ↦ (σ x).toEGTRS)).relabel Sum.inl)
      | orientedEq s t => R.RewOrientedEq (s.subst σ) (t.subst σ)) := rfl

/-- Characterization of `CondAtom.SatisfiesInner` on a first-order atom. -/
@[simp] theorem satisfiesInner_fo_iff (R : EGTRS L α) (atom : RelAtom (EGTRSLanguage L) α)
    (σ : α → L.Term α) : (fo atom).SatisfiesInner R σ ↔
      HornDerives R.innerRewClauses ((atom.subst (fun x ↦ (σ x).toEGTRS)).relabel Sum.inl) :=
        Iff.rfl

/-- Characterization of `CondAtom.SatisfiesInner` on an oriented-equation step. -/
@[simp] theorem satisfiesInner_orientedEq_iff (R : EGTRS L α) (s t : L.Term α) (σ : α → L.Term α) :
    (orientedEq s t).SatisfiesInner R σ ↔ R.RewOrientedEq (s.subst σ) (t.subst σ) := Iff.rfl

/-- Inner satisfaction of a `toRM R`-lifted base atom coincides with inner-theory derivability. -/
theorem satisfiesInner_fo_toRM_iff (R : EGTRS L α) (a : RelAtom L α) (σ : α → L.Term α) :
    (fo (a.toRM R)).SatisfiesInner R σ ↔
      HornDerives R.innerRewClauses (((a.subst σ).toRM R).relabel Sum.inl) := by
  simp only [satisfiesInner_fo_iff, RelAtom.subst_def, RelAtom.toRM_def, RelAtom.relabel_def,
    Term.toEGTRS_subst]

/-- Inner satisfaction of a `toEGTRS`-embedded base atom coincides with inner derivability. -/
theorem satisfiesInner_fo_toEGTRS_iff (R : EGTRS L α) (a : RelAtom L α) (σ : α → L.Term α) :
    (fo a.toEGTRS).SatisfiesInner R σ ↔
      HornDerives R.innerRewClauses (((a.subst σ).toEGTRS).relabel Sum.inl) := by
  simp only [satisfiesInner_fo_iff, RelAtom.subst_def, RelAtom.toEGTRS_def, RelAtom.relabel_def,
    Term.toEGTRS_subst]

/-- Inner satisfaction of an `EGTRSRel.innerRew` binary atom coincides with `R.InnerRewRM`. -/
theorem satisfiesInner_fo_innerRew_iff (R : EGTRS L α) (s t : L.Term α) (σ : α → L.Term α) :
    (fo ⟨2, EGTRSRel.innerRew, ![s.toEGTRS, t.toEGTRS]⟩).SatisfiesInner R σ ↔
      R.InnerRewRM (s.subst σ) (t.subst σ) := by
  simp only [satisfiesInner_fo_iff, RelAtom.subst_def, RelAtom.relabel_def, EGTRS.innerRewRM_iff]
  have hargs : (fun i : Fin 2 ↦ ((![s.toEGTRS, t.toEGTRS] i).subst
      (fun x ↦ (σ x).toEGTRS)).relabel (Sum.inl : α → α ⊕ ℕ)) =
      ![(s.subst σ).toEGTRS.relabel Sum.inl, (t.subst σ).toEGTRS.relabel Sum.inl] :=
    fin2_eq _ _ (by simp [Term.toEGTRS_subst]) (by simp [Term.toEGTRS_subst])
  rw [hargs]

/-- Agreement: on any atom without `EGTRSRel.innerRew`, `SatisfiesInner` equals `Satisfies`. -/
theorem satisfiesInner_iff_satisfies_of_ne_innerRew (R : EGTRS L α) {a : CondAtom L α}
    (ha : ∀ atom, a = fo atom → ∀ h : atom.arity = 2, h ▸ atom.rel ≠ EGTRSRel.innerRew)
    (σ : α → L.Term α) : a.SatisfiesInner R σ ↔ a.Satisfies R σ := by
  cases a with
  | fo atom =>
    simp only [satisfiesInner_fo_iff, satisfies_fo_iff]
    exact hornDerives_innerRewClauses_iff_crTheoryClauses R (fun h ↦ ha atom rfl h)
  | orientedEq s t => rfl

end CondAtom

namespace ConditionalPair

/-- Inner-theory satisfaction of all conditions of `p` under substitution `σ` relative to `R`. -/
noncomputable def SatisfiesInnerCond (R : EGTRS L α) (p : ConditionalPair L α)
    (σ : α → L.Term α) : Prop := ∀ a ∈ p.cond, a.SatisfiesInner R σ

/-- Definitional equation for `ConditionalPair.SatisfiesInnerCond`. -/
theorem satisfiesInnerCond_def (R : EGTRS L α) (p : ConditionalPair L α) :
    p.SatisfiesInnerCond R = fun σ ↦ ∀ a ∈ p.cond, a.SatisfiesInner R σ := rfl

/-- Characterization of `ConditionalPair.SatisfiesInnerCond`. -/
@[simp] theorem satisfiesInnerCond_iff (R : EGTRS L α) (p : ConditionalPair L α) (σ : α →
  L.Term α) :
    p.SatisfiesInnerCond R σ ↔ ∀ a ∈ p.cond, a.SatisfiesInner R σ := Iff.rfl

/-- Agreement: without `EGTRSRel.innerRew`, `SatisfiesInnerCond` equals `SatisfiesCond`. -/
theorem satisfiesInnerCond_iff_satisfiesCond_of_no_innerRew (R : EGTRS L α)
    {p : ConditionalPair L α}
    (hp : ∀ atom, CondAtom.fo atom ∈ p.cond →
      ∀ h : atom.arity = 2, h ▸ atom.rel ≠ EGTRSRel.innerRew)
    (σ : α → L.Term α) : p.SatisfiesInnerCond R σ ↔ p.SatisfiesCond R σ := by
  simp only [satisfiesInnerCond_iff, satisfiesCond_iff]
  refine forall₂_congr fun a ha ↦ CondAtom.satisfiesInner_iff_satisfies_of_ne_innerRew R ?_ σ
  intro atom hatom; subst hatom; exact hp atom ha

/-- Inner feasibility of a conditional pair `p` relative to an EGTRS `R`. -/
noncomputable def IsInnerFeasible (R : EGTRS L α) (p : ConditionalPair L α) : Prop :=
  ∃ σ : α → L.Term α, p.SatisfiesInnerCond R σ

/-- Definitional equation for `ConditionalPair.IsInnerFeasible`. -/
theorem isInnerFeasible_def (R : EGTRS L α) (p : ConditionalPair L α) :
    p.IsInnerFeasible R = (∃ σ : α → L.Term α, p.SatisfiesInnerCond R σ) := rfl

/-- Characterization of `ConditionalPair.IsInnerFeasible`. -/
@[simp] theorem isInnerFeasible_iff (R : EGTRS L α) (p : ConditionalPair L α) :
    p.IsInnerFeasible R ↔ ∃ σ : α → L.Term α, p.SatisfiesInnerCond R σ := Iff.rfl

/-- Inner infeasibility of a conditional pair `p` relative to an EGTRS `R`. -/
noncomputable def IsInnerInfeasible (R : EGTRS L α) (p : ConditionalPair L α) : Prop :=
  ¬ p.IsInnerFeasible R

/-- Definitional equation for `ConditionalPair.IsInnerInfeasible`. -/
theorem isInnerInfeasible_def (R : EGTRS L α) (p : ConditionalPair L α) :
    p.IsInnerInfeasible R = ¬ p.IsInnerFeasible R := rfl

/-- Characterization of `ConditionalPair.IsInnerInfeasible`. -/
@[simp] theorem isInnerInfeasible_iff (R : EGTRS L α) (p : ConditionalPair L α) :
    p.IsInnerInfeasible R ↔ ¬ p.IsInnerFeasible R := Iff.rfl

/-- Inner-theory parameterized `JoinRel r q`-joinability of a conditional pair `p`. -/
noncomputable def IsInnerJoinableRel (R : EGTRS L α) (r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) : Prop :=
  ∀ σ : α → L.Term α, p.SatisfiesInnerCond R σ →
    Relation.JoinRel r q (p.lhs.subst σ) (p.rhs.subst σ)

/-- Definitional equation for `ConditionalPair.IsInnerJoinableRel`. -/
theorem isInnerJoinableRel_def (R : EGTRS L α) (r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) : p.IsInnerJoinableRel R r q = (∀ σ : α → L.Term α,
      p.SatisfiesInnerCond R σ → Relation.JoinRel r q (p.lhs.subst σ) (p.rhs.subst σ)) := rfl

/-- Characterization of `ConditionalPair.IsInnerJoinableRel`. -/
@[simp] theorem isInnerJoinableRel_iff (R : EGTRS L α) (r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) : p.IsInnerJoinableRel R r q ↔ ∀ σ : α → L.Term α,
      p.SatisfiesInnerCond R σ → Relation.JoinRel r q (p.lhs.subst σ) (p.rhs.subst σ) := Iff.rfl

/-- Monotonicity of `ConditionalPair.IsInnerJoinableRel` in both reduction relations. -/
theorem IsInnerJoinableRel.mono {R : EGTRS L α} {r r' q q' : L.Term α → L.Term α → Prop}
    (hr : r ≤ r') (hq : q ≤ q') {p : ConditionalPair L α} (h : p.IsInnerJoinableRel R r q) :
    p.IsInnerJoinableRel R r' q' := fun σ hσ ↦ Relation.joinRel_mono hr hq (h σ hσ)

/-- Every trivial conditional pair is inner-joinable whenever `r` and `q` are reflexive. -/
theorem isInnerJoinableRel_of_isTrivial {R : EGTRS L α} {r q : L.Term α → L.Term α → Prop}
    [Std.Refl r] [Std.Refl q] {p : ConditionalPair L α} (htriv : p.IsTrivial) :
    p.IsInnerJoinableRel R r q := by
  intro σ _; rw [htriv]; exact ⟨p.rhs.subst σ, Std.Refl.refl _, Std.Refl.refl _⟩

/-- Every inner-infeasible conditional pair is vacuously `IsInnerJoinableRel`. -/
theorem isInnerJoinableRel_of_isInnerInfeasible {R : EGTRS L α} {r q : L.Term α → L.Term α → Prop}
    {p : ConditionalPair L α} (hinf : p.IsInnerInfeasible R) : p.IsInnerJoinableRel R r q :=
  fun σ hσ ↦ False.elim (hinf ⟨σ, hσ⟩)

/-- Inner-theory parameterized `JoinMod e r q`-joinability of a conditional pair `p`. -/
noncomputable def IsInnerJoinableMod (R : EGTRS L α) (e r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) : Prop :=
  ∀ σ : α → L.Term α, p.SatisfiesInnerCond R σ →
    Relation.JoinMod e r q (p.lhs.subst σ) (p.rhs.subst σ)

/-- Definitional equation for `ConditionalPair.IsInnerJoinableMod`. -/
theorem isInnerJoinableMod_def (R : EGTRS L α) (e r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) : p.IsInnerJoinableMod R e r q = (∀ σ : α → L.Term α,
      p.SatisfiesInnerCond R σ → Relation.JoinMod e r q (p.lhs.subst σ) (p.rhs.subst σ)) := rfl

/-- Characterization of `ConditionalPair.IsInnerJoinableMod`. -/
@[simp] theorem isInnerJoinableMod_iff (R : EGTRS L α) (e r q : L.Term α → L.Term α → Prop)
    (p : ConditionalPair L α) : p.IsInnerJoinableMod R e r q ↔ ∀ σ : α → L.Term α,
      p.SatisfiesInnerCond R σ → Relation.JoinMod e r q (p.lhs.subst σ) (p.rhs.subst σ) := Iff.rfl

/-- Monotonicity of `ConditionalPair.IsInnerJoinableMod` in both reduction relations. -/
theorem IsInnerJoinableMod.mono {R : EGTRS L α} {e r r' q q' : L.Term α → L.Term α → Prop}
    (hr : r ≤ r') (hq : q ≤ q') {p : ConditionalPair L α} (h : p.IsInnerJoinableMod R e r q) :
    p.IsInnerJoinableMod R e r' q' := fun σ hσ ↦ Relation.joinMod_mono hr hq (h σ hσ)

/-- Monotonicity of `ConditionalPair.IsInnerJoinableMod` in the equivalence relation. -/
theorem IsInnerJoinableMod.mono_eqv {R : EGTRS L α} {e e' r q : L.Term α → L.Term α → Prop}
    (he : e ≤ e') {p : ConditionalPair L α} (h : p.IsInnerJoinableMod R e r q) :
    p.IsInnerJoinableMod R e' r q := fun σ hσ ↦ Relation.joinMod_mono_eqv he (h σ hσ)

/-- Every trivial conditional pair is inner-joinable modulo reflexive `e`, `r`, `q`. -/
theorem isInnerJoinableMod_of_isTrivial {R : EGTRS L α} {e r q : L.Term α → L.Term α → Prop}
    [Std.Refl e] [Std.Refl r] [Std.Refl q] {p : ConditionalPair L α} (htriv : p.IsTrivial) :
    p.IsInnerJoinableMod R e r q := by
  intro σ _; rw [htriv]
  exact ⟨p.rhs.subst σ, p.rhs.subst σ, Std.Refl.refl _, Std.Refl.refl _, Std.Refl.refl _⟩

/-- Every inner-infeasible conditional pair is vacuously `IsInnerJoinableMod`. -/
theorem isInnerJoinableMod_of_isInnerInfeasible {R : EGTRS L α} {e r q : L.Term α → L.Term α → Prop}
    {p : ConditionalPair L α} (hinf : p.IsInnerInfeasible R) : p.IsInnerJoinableMod R e r q :=
  fun σ hσ ↦ False.elim (hinf ⟨σ, hσ⟩)

/-- Ordinary inner joinability implies inner joinability modulo any reflexive relation `e`. -/
theorem isInnerJoinableMod_of_isInnerJoinableRel {R : EGTRS L α}
    {e r q : L.Term α → L.Term α → Prop} [Std.Refl e] {p : ConditionalPair L α}
    (h : p.IsInnerJoinableRel R r q) : p.IsInnerJoinableMod R e r q :=
  fun σ hσ ↦ Relation.joinMod_of_joinRel (h σ hσ)

end ConditionalPair

end InnerSemantics

section DownConditionalPairs

variable {L : Language.{u, v}} {α : Type w}

/-- Down Conditional Pair `DCP(r, x, x')` associated with rewrite rule `r : s → t ⇐ c`. -/
noncomputable def RewriteRule.dcp (R : EGTRS L α) (r : RewriteRule L α) (x x' : α) :
    ConditionalPair L α :=
  ⟨r.rhs, Term.var x',
    CondAtom.fo ⟨2, EGTRSRel.base R.eqRel, ![Term.var x, r.lhs.toEGTRS]⟩ ::
      CondAtom.fo ⟨2, EGTRSRel.innerRew, ![Term.var x, Term.var x']⟩ ::
      r.cond.map (fun a ↦ CondAtom.fo (a.toRM R))⟩

/-- Definitional expansion of `RewriteRule.dcp`. -/
@[simp] theorem RewriteRule.dcp_def (R : EGTRS L α) (r : RewriteRule L α) (x x' : α) :
    r.dcp R x x' = ⟨r.rhs, Term.var x',
      CondAtom.fo ⟨2, EGTRSRel.base R.eqRel, ![Term.var x, r.lhs.toEGTRS]⟩ ::
        CondAtom.fo ⟨2, EGTRSRel.innerRew, ![Term.var x, Term.var x']⟩ ::
        r.cond.map (fun a ↦ CondAtom.fo (a.toRM R))⟩ := rfl

/-- The set `DCP(R)` of all Down Conditional Pairs induced by the rules of an EGTRS `R`. -/
noncomputable def EGTRS.dcpSet [DecidableEq α] (R : EGTRS L α) : Set (ConditionalPair L α) :=
  {π | ∃ r ∈ R.rules, ∃ x x' : α, x ≠ x' ∧ x ∉ r.varFinset ∧ x' ∉ r.varFinset ∧ π = r.dcp R x x'}

/-- Definitional expansion of `EGTRS.dcpSet`. -/
theorem EGTRS.dcpSet_def [DecidableEq α] (R : EGTRS L α) : R.dcpSet = {π | ∃ r ∈ R.rules,
    ∃ x x' : α, x ≠ x' ∧ x ∉ r.varFinset ∧ x' ∉ r.varFinset ∧ π = r.dcp R x x'} := rfl

/-- Membership characterization for `EGTRS.dcpSet`. -/
@[simp] theorem EGTRS.mem_dcpSet_iff [DecidableEq α] (R : EGTRS L α) (π : ConditionalPair L α) :
    π ∈ R.dcpSet ↔ ∃ r ∈ R.rules, ∃ x x' : α,
      x ≠ x' ∧ x ∉ r.varFinset ∧ x' ∉ r.varFinset ∧ π = r.dcp R x x' := Iff.rfl

private lemma hornDerives_cr_base_eqRel_iff (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) (u v : L.Term α) :
    HornDerives R.crTheoryClauses
      ⟨2, EGTRSRel.base R.eqRel, ![u.toEGTRS.relabel Sum.inl, v.toEGTRS.relabel Sum.inl]⟩ ↔
      R.EqMod u v := by
  let P : ∀ {k : ℕ}, EGTRSRel L k → Prop
    | _, EGTRSRel.base r => ¬ R.DependsOnRules r | _, _ => False
  have hsub : R.theoryEqClauses ⊆ R.crTheoryClauses := fun c hc ↦
    hc.elim (fun h ↦ Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))) (fun h ↦ Or.inl (Or.inr h))
  have hclosed : ∀ c ∈ R.crTheoryClauses, P c.head.rel →
      c ∈ R.theoryEqClauses ∧ ∀ b ∈ c.body, P b.rel := by
    intro c hc hhead
    rcases hc with ((((hcEq | hcR) | hcRM) | hcRMod) | ⟨c₀, hcH, rfl⟩) | ⟨c₀, hcH, rfl⟩
    · refine ⟨Or.inl hcEq, ?_⟩
      rcases hcEq with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨e, he, rfl⟩, rfl⟩
      · rcases hcl with rfl | rfl | rfl <;> intro b hb
        · simp [EGTRS.reflClause_def] at hb
        · simp only [EGTRS.symmClause_def, List.mem_singleton] at hb; subst hb; exact hhead
        · simp only [EGTRS.transClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> exact hhead
      · intro b hb; simp only [EGTRS.propClause_def,
        List.mem_singleton] at hb; subst hb; exact hhead
      · intro b hb
        simp only [EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toEGTRS_def,
          HornClause.relabel_def, RelAtom.relabel_def, List.mem_map] at hb
        rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
        exact fun hd ↦ hhead (EGTRS.DependsOnRules.clause (Or.inl ⟨e, he, rfl⟩) hb₀ hd)
    · exfalso; rcases hcR with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
      · rcases hcl with rfl | rfl <;> exact hhead EGTRS.DependsOnRules.rews
      · exact hhead EGTRS.DependsOnRules.rew
      · exact hhead EGTRS.DependsOnRules.rew
    · exfalso; rcases hcRM with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
      · rcases hcl with rfl | rfl <;> exact hhead
      · exact hhead
      · exact hhead
    · exfalso; rcases hcRMod with ((hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl
      · rcases hcl with rfl | rfl <;> exact hhead
      · exact hhead EGTRS.DependsOnRules.rew
      · exact hhead EGTRS.DependsOnRules.rew
      · exact hhead
    · refine ⟨Or.inr ⟨c₀, hcH, rfl⟩, fun b hb ↦ ?_⟩
      simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
        RelAtom.relabel_def, List.mem_map] at hb
      rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
      exact fun hd ↦ hhead (EGTRS.DependsOnRules.clause (Or.inr hcH) hb₀ hd)
    · exfalso; have hne := R.clauses_head_ne c₀ hcH; rcases c₀ with ⟨⟨k, rel₀, _⟩, _⟩
      dsimp at hne hhead; match k, rel₀, hne, hhead with
      | 0, _, _, h | 1, _, _, h | _ + 3, _, _, h => exact h
      | 2, rel₀, hne, h =>
        classical
        change P (if rel₀ = R.eqRel then EGTRSRel.base rel₀ else if rel₀ = R.rewRel
          then EGTRSRel.rewMod else if rel₀ = R.rewsRel then EGTRSRel.rewsMod
          else EGTRSRel.rmCopy rel₀) at h
        simp only [hne.1 rfl, ↓reduceIte, hne.2.1 rfl, hne.2.2 rfl, P] at h
  exact hornDerives_iff_of_rel_closed P hsub hclosed hnodep

/-- Exact semantic characterization of `SatisfiesInnerCond` for `r.dcp R x x'`. -/
theorem EGTRS.satisfiesInnerCond_dcp_iff (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) (r : RewriteRule L α) (x x' : α) (σ : α → L.Term α) :
    (r.dcp R x x').SatisfiesInnerCond R σ ↔ R.EqMod (σ x) (r.lhs.subst σ) ∧
      R.InnerRewRM (σ x) (σ x') ∧ ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ := by
  simp only [ConditionalPair.satisfiesInnerCond_iff, RewriteRule.dcp_def, List.mem_cons,
    List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have h1 : (CondAtom.fo ⟨2, EGTRSRel.base R.eqRel, ![Term.var x, r.lhs.toEGTRS]⟩).SatisfiesInner
      R σ ↔ R.EqMod (σ x) (r.lhs.subst σ) := by
    simp only [CondAtom.satisfiesInner_fo_iff, RelAtom.subst_def, RelAtom.relabel_def]
    have hargs : (fun i : Fin 2 ↦ ((![(Term.var x : (EGTRSLanguage L).Term α),
        r.lhs.toEGTRS] i).subst (fun y ↦ (σ y).toEGTRS)).relabel (Sum.inl : α → α ⊕ ℕ)) =
        ![(σ x).toEGTRS.relabel Sum.inl, (r.lhs.subst σ).toEGTRS.relabel Sum.inl] :=
      fin2_eq _ _ (by simp) (by simp [Term.toEGTRS_subst])
    rw [hargs, hornDerives_innerRewClauses_iff_crTheoryClauses R (fun _ h ↦ by cases h),
      hornDerives_cr_base_eqRel_iff R hnodep]
  have h2 := CondAtom.satisfiesInner_fo_innerRew_iff R (Term.var x) (Term.var x') σ
  have h3 : (∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).SatisfiesInner R σ) ↔
      ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ :=
    forall₂_congr fun a _ ↦ CondAtom.satisfiesInner_iff_satisfies_of_ne_innerRew R
      (fun _ hatom h ↦ by cases hatom; exact (notInnerRew_iff _).mp (notInnerRew_relToRM R a.rel) h)
      σ
  exact and_congr h1 (and_congr h2 h3)

/-- When `α` is infinite, `r` admits two distinct fresh variables outside `r.varFinset`. -/
theorem exists_two_fresh_vars_of_infinite [DecidableEq α] [Infinite α] (r : RewriteRule L α) :
    ∃ x x' : α, x ≠ x' ∧ x ∉ r.varFinset ∧ x' ∉ r.varFinset := by
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset r.varFinset
  obtain ⟨x', hx'⟩ := Infinite.exists_notMem_finset (insert x r.varFinset)
  simp only [Finset.mem_insert, not_or] at hx'
  exact ⟨x, x', Ne.symm hx'.1, hx, hx'.2⟩

end DownConditionalPairs

section Witnesses

@[reducible] private def dcpWitnessFunc : ℕ → Type | 0 => Fin 4 | 1 => PUnit | _ => PEmpty

@[reducible] private def dcpWitnessRel : ℕ → Type | 2 => Fin 3 | _ => PEmpty

@[reducible] private def dcpWitnessLang : Language.{0, 0} :=
  { Functions := dcpWitnessFunc, Relations := dcpWitnessRel }

private def dcpConst (k : Fin 4) : dcpWitnessLang.Term ℕ := Term.func (l := 0) k finZeroElim

private def dcpAppF (t : dcpWitnessLang.Term ℕ) : dcpWitnessLang.Term ℕ :=
  Term.func (l := 1) PUnit.unit ![t]

@[simp] private lemma dcpConst_subst (k : Fin 4) (σ : ℕ → dcpWitnessLang.Term ℕ) :
    (dcpConst k).subst σ = dcpConst k :=
  congrArg (Term.func (L := dcpWitnessLang) (l := 0) k) (funext fun i ↦ Fin.elim0 i)

@[simp] private lemma dcpAppF_subst (t : dcpWitnessLang.Term ℕ) (σ : ℕ → dcpWitnessLang.Term ℕ) :
    (dcpAppF t).subst σ = dcpAppF (t.subst σ) :=
  congrArg (Term.func (L := dcpWitnessLang) (l := 1) PUnit.unit)
    (funext fun j ↦ match j with | ⟨0, _⟩ => rfl | ⟨_ + 1, h⟩ => absurd h (by omega))

private def dcpEq1 : RewriteRule dcpWitnessLang ℕ := ⟨dcpConst 1, dcpAppF (dcpConst 0), []⟩

private def dcpEq2 : RewriteRule dcpWitnessLang ℕ := ⟨dcpConst 0, dcpConst 2, []⟩

private def dcpRule1 : RewriteRule dcpWitnessLang ℕ := ⟨dcpConst 2, dcpConst 3, []⟩

private def dcpRule2 : RewriteRule dcpWitnessLang ℕ := ⟨dcpConst 1, dcpConst 3, []⟩

private def dcpWitnessEGTRS : EGTRS dcpWitnessLang ℕ where
  eqRel := (0 : Fin 3); rewRel := (1 : Fin 3); rewsRel := (2 : Fin 3)
  distinguished_ne := ⟨fun h ↦ absurd (congrArg Fin.val h) (by decide),
    fun h ↦ absurd (congrArg Fin.val h) (by decide),
    fun h ↦ absurd (congrArg Fin.val h) (by decide)⟩
  μ := ReplacementMap.top dcpWitnessLang; equations := {dcpEq1, dcpEq2}; clauses := ∅
  clauses_head_ne := fun _ h ↦ nomatch h; rules := {dcpRule1, dcpRule2}
  rules_lhs_not_var := by rintro r (rfl | rfl) ⟨_, hx⟩ <;> cases hx

private lemma dcpWitness_not_dependsOnRules :
    ¬ dcpWitnessEGTRS.DependsOnRules dcpWitnessEGTRS.eqRel := by
  intro hdep
  have hgen : ∀ {k : ℕ} {r : dcpWitnessLang.Relations k}, dcpWitnessEGTRS.DependsOnRules r →
      (∃ h : k = 2, h ▸ r = dcpWitnessEGTRS.rewRel) ∨
      (∃ h : k = 2, h ▸ r = dcpWitnessEGTRS.rewsRel) := by
    intro k r hr; induction hr with
    | rew => exact Or.inl ⟨rfl, rfl⟩ | rews => exact Or.inr ⟨rfl, rfl⟩
    | clause hc hb _ _ =>
      rcases hc with ⟨e, he, rfl⟩ | hcH
      · rcases he with rfl | rfl <;> simp [dcpEq1, dcpEq2] at hb
      · exact nomatch hcH
  rcases hgen hdep with ⟨_, h⟩ | ⟨_, h⟩
  · exact dcpWitnessEGTRS.distinguished_ne.1 h
  · exact dcpWitnessEGTRS.distinguished_ne.2.1 h

private def dcpFun4 : ∀ {n : ℕ}, dcpWitnessFunc n → (Fin n → Fin 4) → Fin 4
  | 0, c, _ => if (c : Fin 4).val = 0 then 0 else if (c : Fin 4).val = 1 then 1
      else if (c : Fin 4).val = 2 then 0 else 2
  | 1, PUnit.unit, xs => if xs 0 = 0 then 1 else 3
  | _ + 2, f, _ => PEmpty.elim (by exact f : PEmpty)

private def dcpRew4 (x y : Fin 4) : Prop :=
  (x = 0 ∧ y = 2) ∨ (x = 1 ∧ (y = 2 ∨ y = 3)) ∨ (x = 3 ∧ y = 3)

private def dcpRel4 : ∀ {n : ℕ}, EGTRSRel dcpWitnessLang n → (Fin n → Fin 4) → Prop
  | 2, EGTRSRel.base r, xs => if (r : Fin 3).val = 0 then xs 0 = xs 1
    else if (r : Fin 3).val = 1 then dcpRew4 (xs 0) (xs 1)
    else xs 0 = xs 1 ∨ dcpRew4 (xs 0) (xs 1)
  | 2, EGTRSRel.rewMod, xs => dcpRew4 (xs 0) (xs 1)
  | 2, EGTRSRel.rewsMod, xs => xs 0 = xs 1 ∨ dcpRew4 (xs 0) (xs 1)
  | _, _, _ => False

private instance instDcpWitnessStruct4 : (EGTRSLanguage dcpWitnessLang).Structure (Fin 4) where
  funMap := dcpFun4; RelMap := dcpRel4

private lemma dcpRealize2 {r : EGTRSRel dcpWitnessLang 2}
    {u v : (EGTRSLanguage dcpWitnessLang).Term (ℕ ⊕ ℕ)} {val : ℕ ⊕ ℕ → Fin 4} :
    (⟨2, r, ![u, v]⟩ : RelAtom (EGTRSLanguage dcpWitnessLang) (ℕ ⊕ ℕ)).Realize val ↔
      dcpRel4 r ![u.realize val, v.realize val] := by
  rw [RelAtom.realize_def]; exact Iff.of_eq (congrArg (dcpRel4 r) (fin2_eq _ _ rfl rfl))

private lemma dcpRel4_eq (u v : Fin 4) :
    dcpRel4 (EGTRSRel.base (k := 2) dcpWitnessEGTRS.eqRel) ![u, v] ↔ u = v := Iff.rfl

private lemma dcpRel4_rew (u v : Fin 4) :
    dcpRel4 (EGTRSRel.base (k := 2) dcpWitnessEGTRS.rewRel) ![u, v] ↔ dcpRew4 u v := Iff.rfl

private lemma dcpRel4_rews (u v : Fin 4) :
    dcpRel4 (EGTRSRel.base (k := 2) dcpWitnessEGTRS.rewsRel) ![u, v] ↔
      (u = v ∨ dcpRew4 u v) := Iff.rfl

private lemma dcpRel4_rewMod (u v : Fin 4) : dcpRel4 EGTRSRel.rewMod ![u, v] ↔ dcpRew4 u v :=
    Iff.rfl

private lemma dcpRel4_rewsMod (u v : Fin 4) :
    dcpRel4 EGTRSRel.rewsMod ![u, v] ↔ (u = v ∨ dcpRew4 u v) := Iff.rfl

private lemma dcpFun4_one (x : Fin 4) (xs : Fin 1 → Fin 4) (hx : xs 0 = x) :
    dcpFun4 (n := 1) PUnit.unit xs = if x = 0 then 1 else 3 := by rw [← hx]; rfl

private lemma dcpRew4_trans {x y z : Fin 4} (h1 : dcpRew4 x y) (h2 : dcpRew4 y z)
    : dcpRew4 x z := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩
  all_goals first | exact absurd h (by decide) | exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩) |
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma dcpRew4_func {x y : Fin 4} (h : dcpRew4 x y) :
    dcpRew4 (if x = 0 then 1 else 3) (if y = 0 then 1 else 3) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩) | exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma dcpWitness_theoryMod_realize :
    ∀ c ∈ dcpWitnessEGTRS.theoryModClauses, c.Realize (M := Fin 4) := by
  intro c hc v hv
  have hcomp : ∀ {x y z : Fin 4}, dcpRew4 x y → (y = z ∨ dcpRew4 y z) → x = z ∨ dcpRew4 x z :=
    fun hxy hyz ↦ hyz.elim (fun h ↦ Or.inr (h ▸ hxy)) (fun h ↦ Or.inr (dcpRew4_trans hxy h))
  rcases hc with (((hcEq | hcRMod) | hRews) | ⟨_, hcH, _⟩) | ⟨_, hcH, _⟩
  · rcases hcEq with (hcl | ⟨k, f, i, _, rfl⟩) | ⟨_, ⟨e, he, rfl⟩, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
      rcases hcl with rfl | rfl | rfl
      · simp [EGTRS.reflClause_def, EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_eq]
      · have h0 := hv _ (List.mem_singleton_self _)
        rw [EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_eq] at h0
        simp only [EGTRS.symmClause_def, EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_eq]; exact h0.symm
      · have h0 := hv _ (List.mem_cons.mpr (Or.inl rfl))
        have h1 := hv _ (List.mem_cons.mpr (Or.inr (List.mem_singleton_self _)))
        rw [EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_eq] at h0 h1
        simp only [EGTRS.transClause_def, EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_eq]
        exact h0.trans h1
    · have h0 := hv _ (List.mem_singleton_self _)
      simp only [EGTRS.rel2Atom_def, EGTRS.fvar_def, dcpRealize2, dcpRel4_eq,
        Term.realize_var] at h0
      simp only [EGTRS.propClause_def, EGTRS.rel2Atom_def, EGTRS.fvar_def, dcpRealize2, dcpRel4_eq,
        Term.realize_func]
      congr 1; funext j; by_cases hj : j = i <;> simp [hj, h0]
    · rcases he with rfl | rfl <;>
        · simp only [EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def,
            RewriteRule.toEGTRS_def, HornClause.relabel_def, RelAtom.relabel_def]
          rw [RelAtom.realize_def]
          change dcpRel4 (EGTRSRel.base (k := 2) dcpWitnessEGTRS.eqRel) _
          rfl
  · rcases hcRMod with ((hcl | ⟨k, f, i, _, rfl⟩) | ⟨_, ⟨r, hr, rfl⟩, rfl⟩) | rfl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl; rcases hcl with rfl | rfl
      · simp [EGTRS.reflClause_def, EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_rewsMod]
      · have h0 := hv _ (List.mem_cons.mpr (Or.inl rfl))
        have h1 := hv _ (List.mem_cons.mpr (Or.inr (List.mem_singleton_self _)))
        simp only [EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_rewMod, dcpRel4_rewsMod] at h0 h1
        simpa [EGTRS.compClause_def, EGTRS.rel2Atom_def, dcpRealize2,
          dcpRel4_rewsMod] using hcomp h0 h1
    · have h0 := hv _ (List.mem_singleton_self _)
      simp only [EGTRS.rel2Atom_def, EGTRS.fvar_def, dcpRealize2, dcpRel4_rew,
        Term.realize_var] at h0
      match k, f with
      | 0, _ => exact Fin.elim0 i
      | 1, PUnit.unit =>
        have hi : i = 0 := Fin.ext (by omega); subst hi
        simp only [EGTRS.propClause_def, EGTRS.rel2Atom_def, EGTRS.fvar_def, dcpRealize2,
          dcpRel4_rew, Term.realize_func, Term.realize_var, Structure.funMap]
        rw [dcpFun4_one (v (Sum.inr 0)) _ (by simp), dcpFun4_one (v (Sum.inr 1)) _ (by simp)]
        exact dcpRew4_func h0
      | _ + 2, f => exact PEmpty.elim f
    · rcases hr with rfl | rfl
      · simp only [EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def,
          RewriteRule.toRM_def, HornClause.relabel_def, RelAtom.relabel_def]
        rw [RelAtom.realize_def]
        change dcpRel4 (EGTRSRel.base (k := 2) dcpWitnessEGTRS.rewRel) _
        exact Or.inl ⟨rfl, rfl⟩
      · simp only [EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def,
          RewriteRule.toRM_def, HornClause.relabel_def, RelAtom.relabel_def]
        rw [RelAtom.realize_def]
        change dcpRel4 (EGTRSRel.base (k := 2) dcpWitnessEGTRS.rewRel) _
        exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · have h0 := hv _ (List.mem_cons.mpr (Or.inl rfl))
      have h1 := hv _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
      have h2 := hv _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (List.mem_singleton_self _)))))
      rw [EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_eq] at h0 h2
      rw [EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_rew] at h1
      rw [EGTRS.rewModEqClause_def, EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_rewMod]
      rw [h0, ← h2]; exact h1
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hRews; rcases hRews with rfl | rfl
    · simp [EGTRS.reflClause_def, EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_rews]
    · have h0 := hv _ (List.mem_cons.mpr (Or.inl rfl))
      have h1 := hv _ (List.mem_cons.mpr (Or.inr (List.mem_singleton_self _)))
      rw [EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_rew] at h0
      rw [EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_rews] at h1
      rw [EGTRS.compClause_def, EGTRS.rel2Atom_def, dcpRealize2, dcpRel4_rews]
      exact hcomp h0 h1
  · exact nomatch hcH
  · exact nomatch hcH

private lemma dcpWitness_eqMod_rule2_lhs :
    dcpWitnessEGTRS.EqMod (dcpAppF (dcpConst 2)) (dcpConst 1) := by
  let R := dcpWitnessEGTRS
  have hdcpConst : ∀ (k : Fin 4) (τ : ℕ ⊕ ℕ → (EGTRSLanguage dcpWitnessLang).Term (ℕ ⊕ ℕ)),
      ((dcpConst k).toEGTRS.relabel Sum.inl).subst τ = (dcpConst k).toEGTRS.relabel Sum.inl := by
    intro k τ
    simp only [dcpConst, Term.toEGTRS_func, term_relabel_func, term_subst_func]
    congr 1; funext i; exact Fin.elim0 i
  have heq_ac : R.EqMod (dcpConst 0) (dcpConst 2) := by
    let c := EGTRS.ruleHornClause (EGTRSRel.base R.eqRel) dcpEq2.toEGTRS
    let τ : ℕ ⊕ ℕ → (EGTRSLanguage dcpWitnessLang).Term (ℕ ⊕ ℕ) :=
      fun _ ↦ (dcpConst 0).toEGTRS.relabel Sum.inl
    have hmem : c ∈ R.theoryEqClauses :=
      Or.inl (Or.inr ⟨dcpEq2.toEGTRS, ⟨dcpEq2, Or.inr rfl, rfl⟩, rfl⟩)
    have hhead : c.head.subst τ = ⟨2, EGTRSRel.base R.eqRel,
        ![(dcpConst 0).toEGTRS.relabel Sum.inl, (dcpConst 2).toEGTRS.relabel Sum.inl]⟩ := by
      rw [ruleHornClause_relabel_subst]
      exact congrArg (RelAtom.mk (L := EGTRSLanguage dcpWitnessLang) 2 (EGTRSRel.base R.eqRel))
        (fin2_eq _ _ (hdcpConst 0 τ) (hdcpConst 2 τ))
    rw [EGTRS.eqMod_iff, ← hhead]
    exact HornDerives.step hmem τ (fun _ hb ↦ nomatch hb)
  have heq_b_fa : R.EqMod (dcpConst 1) (dcpAppF (dcpConst 0)) := by
    let c := EGTRS.ruleHornClause (EGTRSRel.base R.eqRel) dcpEq1.toEGTRS
    let τ : ℕ ⊕ ℕ → (EGTRSLanguage dcpWitnessLang).Term (ℕ ⊕ ℕ) :=
      fun _ ↦ (dcpConst 1).toEGTRS.relabel Sum.inl
    have hmem : c ∈ R.theoryEqClauses :=
      Or.inl (Or.inr ⟨dcpEq1.toEGTRS, ⟨dcpEq1, Or.inl rfl, rfl⟩, rfl⟩)
    have hhead : c.head.subst τ = ⟨2, EGTRSRel.base R.eqRel,
        ![(dcpConst 1).toEGTRS.relabel Sum.inl,
          (dcpAppF (dcpConst 0)).toEGTRS.relabel Sum.inl]⟩ := by
      rw [ruleHornClause_relabel_subst]
      refine congrArg (RelAtom.mk (L := EGTRSLanguage dcpWitnessLang) 2 (EGTRSRel.base R.eqRel))
        (fin2_eq _ _ (hdcpConst 1 τ) ?_)
      dsimp
      simp only [dcpEq1, dcpAppF, Term.toEGTRS_func, term_relabel_func, term_subst_func]
      congr 1; funext j; match j with
      | ⟨0, _⟩ => exact hdcpConst 0 τ
      | ⟨_ + 1, h⟩ => exact absurd h (by omega)
    rw [EGTRS.eqMod_iff, ← hhead]
    exact HornDerives.step hmem τ (fun _ hb ↦ nomatch hb)
  have heq_fa_fc : R.EqMod (dcpAppF (dcpConst 0)) (dcpAppF (dcpConst 2)) := by
    have hp := func_prop_hornDerives (Γ := R.theoryEqClauses)
      (rel := EGTRSRel.base R.eqRel) (μ := R.μ)
      (fun g j hj ↦ Or.inl (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
      (k := 1) PUnit.unit ![dcpConst 0] 0 (dcpConst 2) (Set.mem_univ _) heq_ac
    have hupd : Function.update ![dcpConst 0] 0 (dcpConst 2) = ![dcpConst 2] :=
      funext fun j ↦ match j with | ⟨0, _⟩ => rfl | ⟨_ + 1, h⟩ => absurd h (by omega)
    rwa [hupd] at hp
  exact (R.eqMod_equivalence).symm ((R.eqMod_equivalence).trans heq_b_fa heq_fa_fc)

/-- Non-vacuity and separation witness: `dcpRule2.dcp R 0 1 ∈ R.dcpSet` is inner-feasible
(via `σ 0 = f(c), σ 1 = f(d)`) and not `R/E`-joinable. -/
theorem exists_feasible_nonJoinable_dcp_witness :
    ∃ (L : Language.{0, 0}) (R : EGTRS L ℕ) (p : ConditionalPair L ℕ),
      ¬ R.DependsOnRules R.eqRel ∧ p ∈ R.dcpSet ∧ p.IsInnerFeasible R ∧
      ¬ p.IsInnerJoinableMod R R.EqMod
        (Relation.ReflTransGen R.RewMod) (Relation.ReflTransGen R.RewMod) := by
  let R := dcpWitnessEGTRS; let p := dcpRule2.dcp R 0 1
  have hp_mem : p ∈ R.dcpSet := by
    refine ⟨dcpRule2, Or.inr rfl, 0, 1, by decide, ?_, ?_, rfl⟩ <;>
      simp [RewriteRule.varFinset_def, Term.varFinset, dcpRule2, dcpConst]
  let σ : ℕ → dcpWitnessLang.Term ℕ :=
    fun n ↦ if n = 0 then dcpAppF (dcpConst 2) else dcpAppF (dcpConst 3)
  have hsat : p.SatisfiesInnerCond R σ := by
    rw [EGTRS.satisfiesInnerCond_dcp_iff R dcpWitness_not_dependsOnRules]
    refine ⟨?_, ?_, fun _ h ↦ by simp [dcpRule2] at h⟩
    · simp only [dcpRule2, dcpConst_subst]; exact dcpWitness_eqMod_rule2_lhs
    · rw [R.innerRewRM_iff_exists_nonRoot_pos]
      refine ⟨[0], ?_, List.cons_ne_nil _ _, dcpRule1, σ, Or.inl rfl, ?_,
        fun _ h ↦ by simp [dcpRule1] at h, ?_⟩
      · simp only [σ, ↓reduceIte, dcpAppF, Term.cons_mem_activePositions_func]
        exact ⟨Nat.zero_lt_one, Set.mem_univ _, Term.nil_mem_activePositions _ _⟩
      · simp [σ, dcpAppF, dcpRule1]
      · simp only [σ, ↓reduceIte, dcpAppF, dcpRule1, dcpConst_subst, Term.replaceAt_func_cons,
          Nat.zero_lt_one, dite_true, Term.replaceAt_nil]
        exact congrArg (Term.func (L := dcpWitnessLang) (l := 1) PUnit.unit) (funext fun j ↦
          match j with | ⟨0, _⟩ => rfl | ⟨_ + 1, h⟩ => absurd h (by omega))
  refine ⟨dcpWitnessLang, R, p, dcpWitness_not_dependsOnRules, hp_mem, ⟨σ, hsat⟩, ?_⟩
  intro hjoin; obtain ⟨u, u', hlu, hru', hequ⟩ := hjoin σ hsat
  let val : dcpWitnessLang.Term ℕ → Fin 4 :=
    fun t ↦ (t.toEGTRS.relabel (Sum.inl : ℕ → ℕ ⊕ ℕ)).realize (fun _ ↦ 0)
  have hreal_rtg : ∀ s t, Relation.ReflTransGen R.RewMod s t →
      val s = val t ∨ dcpRew4 (val s) (val t) := by
    intro s t hst; induction hst with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      have hs := hstep.realize_of_forall_realize dcpWitness_theoryMod_realize (fun _ ↦ 0)
      rw [dcpRealize2, dcpRel4_rewMod] at hs
      exact ih.elim (fun h ↦ Or.inr (h ▸ hs)) (fun h ↦ Or.inr (dcpRew4_trans h hs))
  have hreal_eq : ∀ s t, R.EqMod s t → val s = val t := fun s t hst ↦ by
    have h1 := (hst.mono (fun c hc ↦ by
      rw [EGTRS.theoryEqClauses_def] at hc; rw [EGTRS.theoryModClauses_def]
      rcases hc with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inr h))).realize_of_forall_realize dcpWitness_theoryMod_realize (fun _ ↦ 0)
    change dcpRel4 (EGTRSRel.base (k := 2) dcpWitnessEGTRS.eqRel) ![val s, val t] at h1
    rwa [dcpRel4_eq] at h1
  have hl_val : val (p.lhs.subst σ) = 2 := by simp [p, dcpRule2]; rfl
  have hr_val : val (p.rhs.subst σ) = 3 := by simp [p, σ]; rfl
  have h2u := hreal_rtg _ _ hlu; rw [hl_val] at h2u
  have h3u' := hreal_rtg _ _ hru'; rw [hr_val] at h3u'
  have hu_eq : val u = 2 := h2u.elim Eq.symm fun h ↦ by
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
  have hu'_eq : val u' = 3 := h3u'.elim Eq.symm fun h ↦ by
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, heq⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact heq
  have heq23 := hreal_eq u u' hequ; rw [hu_eq, hu'_eq] at heq23; exact absurd heq23 (by decide)

/-- Non-vacuity and separation witness: in the same system, `dcpRule1.dcp R 0 1 ∈ R.dcpSet` is
inner-infeasible and therefore vacuously `R/E`-joinable. -/
theorem exists_infeasible_dcp_witness :
    ∃ (L : Language.{0, 0}) (R : EGTRS L ℕ) (p : ConditionalPair L ℕ),
      ¬ R.DependsOnRules R.eqRel ∧ p ∈ R.dcpSet ∧ p.IsInnerInfeasible R ∧
      p.IsInnerJoinableMod R R.EqMod
        (Relation.ReflTransGen R.RewMod) (Relation.ReflTransGen R.RewMod) := by
  let R := dcpWitnessEGTRS; let p := dcpRule1.dcp R 0 1
  have hp_mem : p ∈ R.dcpSet := by
    refine ⟨dcpRule1, Or.inl rfl, 0, 1, by decide, ?_, ?_, rfl⟩ <;>
      simp [RewriteRule.varFinset_def, Term.varFinset, dcpRule1, dcpConst]
  have hinf : p.IsInnerInfeasible R := by
    rintro ⟨σ, hsat⟩; rw [EGTRS.satisfiesInnerCond_dcp_iff R dcpWitness_not_dependsOnRules] at hsat
    obtain ⟨heq, hinner, _⟩ := hsat
    obtain ⟨q, hq, hqne, _, _, _, _, _, _⟩ := (R.innerRewRM_iff_exists_nonRoot_pos _ _).mp hinner
    have hfunc : ∃ ts : Fin 1 → dcpWitnessLang.Term ℕ, σ 0 = Term.func (l := 1) PUnit.unit ts := by
      cases hσ : σ 0 with
      | var _ => rw [hσ] at hq; cases q with
        | nil => exact absurd rfl hqne
        | cons _ _ => exact absurd hq (Term.not_cons_mem_activePositions_var _ _ _ _)
      | @func k f ts => cases k with
        | zero => rw [hσ] at hq; cases q with
          | nil => exact absurd rfl hqne
          | cons _ _ =>
            exact absurd ((Term.cons_mem_activePositions_func _ _ _ _ _).mp hq).1 (by omega)
        | succ k' => cases k' with
          | zero => (cases f; exact ⟨ts, rfl⟩)
          | succ _ => exact PEmpty.elim f
    obtain ⟨ts, hts⟩ := hfunc
    let val : dcpWitnessLang.Term ℕ → Fin 4 :=
      fun t ↦ (t.toEGTRS.relabel (Sum.inl : ℕ → ℕ ⊕ ℕ)).realize (fun _ ↦ 0)
    have hreal := (heq.mono (fun c hc ↦ by
      rw [EGTRS.theoryEqClauses_def] at hc; rw [EGTRS.theoryModClauses_def]
      rcases hc with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inr h))).realize_of_forall_realize dcpWitness_theoryMod_realize (fun _ ↦ 0)
    change dcpRel4 (EGTRSRel.base (k := 2) dcpWitnessEGTRS.eqRel)
      ![val (σ 0), val (dcpRule1.lhs.subst σ)] at hreal
    rw [dcpRel4_eq] at hreal
    have h1 : val (dcpRule1.lhs.subst σ) = 0 := by simp [dcpRule1]; rfl
    rw [hts, h1] at hreal
    simp only [val, Term.toEGTRS_func, term_relabel_func, Term.realize_func,
      Structure.funMap] at hreal
    rw [dcpFun4_one _ _ rfl] at hreal
    split at hreal <;> exact absurd hreal (by decide)
  exact ⟨dcpWitnessLang, R, p, dcpWitness_not_dependsOnRules, hp_mem, hinf,
    ConditionalPair.isInnerJoinableMod_of_isInnerInfeasible hinf⟩

end Witnesses

end FirstOrder.Language
