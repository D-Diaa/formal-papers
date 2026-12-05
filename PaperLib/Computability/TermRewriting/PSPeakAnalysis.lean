module

public import PaperLib.Computability.TermRewriting.AbstractModulo
public import PaperLib.Computability.TermRewriting.Positions
public import PaperLib.Computability.TermRewriting.EGTRS
public import PaperLib.Computability.TermRewriting.EGTRSSemantics
public import PaperLib.Computability.TermRewriting.ConditionalPairs
public import PaperLib.Computability.TermRewriting.EGTRSPositionalSteps
public import PaperLib.Computability.TermRewriting.DownConditionalPairs

/-!
# Peterson--Stickel Peak Analysis for Equational Generalized Term Rewriting Systems

Develops the peak analysis for Peterson--Stickel rewriting (`EGTRS.RewRMPS`) in Equational
Generalized Term Rewriting Systems (EGTRSs) inside `namespace FirstOrder.Language`, under
standard Lean axioms only:

1. **Canonical PS pair sets & non-collapsingness**: `EGTRS.lccpRules`, `EGTRS.lccpEqRules`,
   `EGTRS.cvpRulesPS`, `EGTRS.cvpEqPS`, `RewriteRule.IsNonCollapsingSet`.
2. **PS-r-peak analysis & local confluence modulo `E`**: disjoint/variable/critical/down peak
   theorems, root-symbol preservation and LCCP infeasibility with a collapsing sharpness
   counterexample, root PS-r-up-peak joinability, and full characterizations of
   `Relation.IsLocallyConfluentModWith R.EqMod R.RewRMPS R.RewRM`.
3. **PS-c-peak analysis & local coherence modulo `E`**: disjoint/root/down PS-c-peak right-strict
   joinability, ELCCP infeasibility with a non-root counterexample, equational PS CVP modulo
   joinability with a non-modulo counterexample, and characterizations of local coherence and
   weak local coherence of `R.RewRMPS` modulo `R.RewOrientedEq`.
-/

public section

namespace FirstOrder.Language

universe u v w

/-! ### Canonical PS conditional pair sets and non-collapsing predicate -/

section CanonicalSets

variable {L : Language.{u, v}} {α : Type w}

/-- Logic-based conditional critical pairs `LCCP(R, R)` for Peterson--Stickel rewriting. -/
@[expose] noncomputable def EGTRS.lccpRules [DecidableEq α] (R : EGTRS L α) :
    Set (ConditionalPair L α) :=
  lccpSet R.μ R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) R.rules R.rules

/-- Definitional equation for `EGTRS.lccpRules`. -/
theorem EGTRS.lccpRules_def [DecidableEq α] (R : EGTRS L α) :
    R.lccpRules = lccpSet R.μ R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) R.rules R.rules := rfl

/-- Membership characterization for `EGTRS.lccpRules`. -/
@[simp] theorem EGTRS.mem_lccpRules_iff [DecidableEq α] (R : EGTRS L α) (π : ConditionalPair L α) :
    π ∈ R.lccpRules ↔ π ∈ lccpSet R.μ R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) R.rules R.rules :=
  Iff.rfl

/-- Equational logic-based conditional critical pairs `LCCP(E↔, R)` for PS coherence. -/
@[expose] noncomputable def EGTRS.lccpEqRules [DecidableEq α] (R : EGTRS L α) :
    Set (ConditionalPair L α) :=
  lccpSet R.μ R.eqRel RelAtom.toEGTRS (RelAtom.toRM R) R.orientEquations R.rules

/-- Definitional equation for `EGTRS.lccpEqRules`. -/
theorem EGTRS.lccpEqRules_def [DecidableEq α] (R : EGTRS L α) :
    R.lccpEqRules =
      lccpSet R.μ R.eqRel RelAtom.toEGTRS (RelAtom.toRM R) R.orientEquations R.rules := rfl

/-- Membership characterization for `EGTRS.lccpEqRules`. -/
@[simp] theorem EGTRS.mem_lccpEqRules_iff [DecidableEq α] (R : EGTRS L α)
    (π : ConditionalPair L α) :
    π ∈ R.lccpEqRules ↔
      π ∈ lccpSet R.μ R.eqRel RelAtom.toEGTRS (RelAtom.toRM R) R.orientEquations R.rules := Iff.rfl

/-- Conditional variable pairs `CVP(R, →_{R^{RM},E})` for Peterson--Stickel rewriting. -/
@[expose] noncomputable def EGTRS.cvpRulesPS [DecidableEq α] (R : EGTRS L α) :
    Set (ConditionalPair L α) := cvpSet R.μ R.rules EGTRS.cvpRewPSRel (RelAtom.toRM R)

/-- Definitional equation for `EGTRS.cvpRulesPS`. -/
theorem EGTRS.cvpRulesPS_def [DecidableEq α] (R : EGTRS L α) :
    R.cvpRulesPS = cvpSet R.μ R.rules EGTRS.cvpRewPSRel (RelAtom.toRM R) := rfl

/-- Membership characterization for `EGTRS.cvpRulesPS`. -/
@[simp] theorem EGTRS.mem_cvpRulesPS_iff [DecidableEq α] (R : EGTRS L α) (π : ConditionalPair L α) :
    π ∈ R.cvpRulesPS ↔ π ∈ cvpSet R.μ R.rules EGTRS.cvpRewPSRel (RelAtom.toRM R) := Iff.rfl

/-- Conditional variable pairs `CVP(E↔, →_{R^{RM},E})` for PS coherence. -/
@[expose] def EGTRS.cvpEqPS [DecidableEq α] (R : EGTRS L α) : Set (ConditionalPair L α) :=
  cvpSet R.μ R.orientEquations EGTRS.cvpRewPSRel RelAtom.toEGTRS

/-- Definitional equation for `EGTRS.cvpEqPS`. -/
theorem EGTRS.cvpEqPS_def [DecidableEq α] (R : EGTRS L α) :
    R.cvpEqPS = cvpSet R.μ R.orientEquations EGTRS.cvpRewPSRel RelAtom.toEGTRS := rfl

/-- Membership characterization for `EGTRS.cvpEqPS`. -/
@[simp] theorem EGTRS.mem_cvpEqPS_iff [DecidableEq α] (R : EGTRS L α) (π : ConditionalPair L α) :
    π ∈ R.cvpEqPS ↔ π ∈ cvpSet R.μ R.orientEquations EGTRS.cvpRewPSRel RelAtom.toEGTRS := Iff.rfl

/-- A set of rewrite rules is non-collapsing if no rule in it has a variable right-hand side. -/
@[expose] def RewriteRule.IsNonCollapsingSet (S : Set (RewriteRule L α)) : Prop :=
  ∀ r ∈ S, ¬ r.IsCollapsing

/-- Definitional equation for `RewriteRule.IsNonCollapsingSet`. -/
theorem RewriteRule.isNonCollapsingSet_def :
    (RewriteRule.IsNonCollapsingSet : Set (RewriteRule L α) → Prop) =
      fun S ↦ ∀ r ∈ S, ¬ r.IsCollapsing := rfl

/-- Characterization of `RewriteRule.IsNonCollapsingSet`. -/
@[simp] theorem RewriteRule.isNonCollapsingSet_iff (S : Set (RewriteRule L α)) :
    RewriteRule.IsNonCollapsingSet S ↔ ∀ r ∈ S, ¬ r.IsCollapsing := Iff.rfl

end CanonicalSets

/-! ### Private positional, CR-theory, and renaming helpers -/

section PrivateHelpers

variable {L : Language.{u, v}} {α : Type w}

private lemma mem_activePositions_replaceAt_self {μ : ReplacementMap L} {t u : L.Term α}
    {p : TermPos} (hp : p ∈ t.activePositions μ) : p ∈ (t.replaceAt p u).activePositions μ := by
  induction p generalizing t with
  | nil => exact Term.nil_mem_activePositions μ _
  | cons i p ih => cases t with
    | var x => exact absurd hp (Term.not_cons_mem_activePositions_var μ x i p)
    | func f ts =>
      obtain ⟨hi, hμ, hp'⟩ := (Term.cons_mem_activePositions_func μ f ts i p).mp hp
      simp only [Term.replaceAt_func_cons, hi, dite_true]
      exact (Term.cons_mem_activePositions_func μ f _ i p).mpr
        ⟨hi, hμ, by simpa [Function.update_self] using ih hp'⟩

private lemma mem_activePositions_replaceAt_of_disjoint {μ : ReplacementMap L} {t u : L.Term α}
    {p₁ p₂ : TermPos} (hp₁ : p₁ ∈ t.activePositions μ) (hp₂ : p₂ ∈ t.activePositions μ)
    (hdisj : p₁.Disjoint p₂) : p₂ ∈ (t.replaceAt p₁ u).activePositions μ := by
  induction p₁ generalizing t p₂ with
  | nil => exact absurd List.nil_prefix hdisj.1
  | cons i p₁ ih => cases p₂ with
    | nil => exact Term.nil_mem_activePositions μ _
    | cons j p₂ => cases t with
      | var x => exact absurd hp₁ (Term.not_cons_mem_activePositions_var μ x i p₁)
      | func f ts =>
        obtain ⟨hi, _, hp₁'⟩ := (Term.cons_mem_activePositions_func μ f ts i p₁).mp hp₁
        obtain ⟨hj, hμj, hp₂'⟩ := (Term.cons_mem_activePositions_func μ f ts j p₂).mp hp₂
        simp only [Term.replaceAt_func_cons, hi, dite_true]
        refine (Term.cons_mem_activePositions_func μ f _ j p₂).mpr ⟨hj, hμj, ?_⟩
        by_cases hij : i = j
        · subst hij
          have hd := ((TermPos.disjoint_cons_cons_iff i i p₁ p₂).mp hdisj).resolve_left
            (not_not.mpr rfl)
          simpa [Function.update_self] using ih hp₁' hp₂' hd
        · have hne : (⟨j, hj⟩ : Fin _) ≠ ⟨i, hi⟩ := fun h ↦ hij (congrArg Fin.val h).symm
          simpa [Function.update_of_ne hne] using hp₂'

private lemma joinMod_replaceAt_of_active {μ : ReplacementMap L}
    {e r q : L.Term α → L.Term α → Prop} (he : Term.IsMuPropagating μ e)
    (hr : Term.IsMuPropagating μ r) (hq : Term.IsMuPropagating μ q) {s u₁ u₂ : L.Term α}
    {p : TermPos} (hp : p ∈ s.activePositions μ) (hjoin : Relation.JoinMod e r q u₁ u₂) :
    Relation.JoinMod e r q (s.replaceAt p u₁) (s.replaceAt p u₂) := by
  obtain ⟨v₁, v₂, h1, h2, hev⟩ := hjoin
  have hp_pos : p ∈ s.positions := Term.activePositions_subset_positions μ s hp
  have hp' : p ∈ (s.replaceAt p u₁).activePositions μ := mem_activePositions_replaceAt_self hp
  have hp'' : p ∈ (s.replaceAt p u₂).activePositions μ := mem_activePositions_replaceAt_self hp
  refine ⟨s.replaceAt p v₁, s.replaceAt p v₂, ?_, ?_, ?_⟩
  · simpa [Term.replaceAt_replaceAt_self] using
      Term.replaceAt_rel_of_active hr hp' (Term.subtermAt_replaceAt_self hp_pos) h1
  · simpa [Term.replaceAt_replaceAt_self] using
      Term.replaceAt_rel_of_active hq hp'' (Term.subtermAt_replaceAt_self hp_pos) h2
  · simpa [Term.replaceAt_replaceAt_self] using Term.replaceAt_rel_of_active he
      (mem_activePositions_replaceAt_self hp) (Term.subtermAt_replaceAt_self hp_pos) hev

private lemma hornDerives_cr_base_eqRel_iff (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) (u v : L.Term α) :
    HornDerives R.crTheoryClauses
      ⟨2, EGTRSRel.base R.eqRel, ![u.toEGTRS.relabel Sum.inl, v.toEGTRS.relabel Sum.inl]⟩ ↔
      R.EqMod u v := by
  let P : ∀ {k : ℕ}, EGTRSRel L k → Prop
    | _, EGTRSRel.base r => ¬ R.DependsOnRules r | _, _ => False
  have hsub : R.theoryEqClauses ⊆ R.crTheoryClauses := fun _ hc ↦
    hc.elim (fun h ↦ Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))) (fun h ↦ Or.inl (Or.inr h))
  refine hornDerives_iff_of_rel_closed P hsub (fun c hc hhead ↦ ?_) hnodep
  rcases hc with ((((hcEq | hcR) | hcRM) | hcRMod) | ⟨c₀, hcH, rfl⟩) | ⟨c₀, hcH, rfl⟩
  · refine ⟨Or.inl hcEq, ?_⟩
    rcases hcEq with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨e, he, rfl⟩, rfl⟩
    · rcases hcl with rfl | rfl | rfl <;> intro b hb
      · simp [EGTRS.reflClause_def] at hb
      · simp only [EGTRS.symmClause_def, List.mem_singleton] at hb; subst hb; exact hhead
      · simp only [EGTRS.transClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> exact hhead
    · intro b hb; simp only [EGTRS.propClause_def, List.mem_singleton] at hb; subst hb; exact hhead
    · intro b hb; simp only [EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def,
        RewriteRule.toEGTRS_def, HornClause.relabel_def, RelAtom.relabel_def, List.mem_map] at hb
      rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
      exact fun hd ↦ hhead (EGTRS.DependsOnRules.clause (Or.inl ⟨e, he, rfl⟩) hb₀ hd)
  · exfalso; rcases hcR with ((rfl | rfl) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
      first | exact hhead EGTRS.DependsOnRules.rews | exact hhead EGTRS.DependsOnRules.rew
  · exfalso; rcases hcRM with ((rfl | rfl) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;> exact hhead
  · exfalso; rcases hcRMod with (((rfl | rfl) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl <;>
      first | exact hhead | exact hhead EGTRS.DependsOnRules.rew
  · refine ⟨Or.inr ⟨c₀, hcH, rfl⟩, fun b hb ↦ ?_⟩
    simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
      RelAtom.relabel_def, List.mem_map] at hb
    rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
    exact fun hd ↦ hhead (EGTRS.DependsOnRules.clause (Or.inr hcH) hb₀ hd)
  · exfalso; have hne := R.clauses_head_ne c₀ hcH; rcases c₀ with ⟨⟨k, rel₀, _⟩, _⟩
    dsimp at hne hhead
    match k, rel₀, hne, hhead with
    | 0, _, _, h | 1, _, _, h | _ + 3, _, _, h => exact h
    | 2, rel₀, hne, h =>
      classical
      change P (if rel₀ = R.eqRel then EGTRSRel.base rel₀ else if rel₀ = R.rewRel
        then EGTRSRel.rewMod else if rel₀ = R.rewsRel then EGTRSRel.rewsMod
        else EGTRSRel.rmCopy rel₀) at h
      simp only [hne.1 rfl, ↓reduceIte, hne.2.1 rfl, hne.2.2 rfl, P] at h

private lemma satisfiesCond_lccp_eqMod_iff (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    (r₁ r₂ : RewriteRule L α) (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (p : TermPos) (sub : L.Term α) (σ : α → L.Term α) :
    (r₁.lccp r₂ R.eqRel lift₁ lift₂ p sub).SatisfiesCond R σ ↔
      R.EqMod (sub.subst σ) (r₂.lhs.subst σ) ∧
      (∀ a ∈ r₁.cond, (CondAtom.fo (lift₁ a)).Satisfies R σ) ∧
      (∀ a ∈ r₂.cond, (CondAtom.fo (lift₂ a)).Satisfies R σ) := by
  rw [satisfiesCond_lccp_iff, hornDerives_cr_base_eqRel_iff R hnodep]

private lemma satisfiesCond_cvp_ps_iff (R : EGTRS L α)
    (lift : RelAtom L α → RelAtom (EGTRSLanguage L) α) (r : RewriteRule L α) (x x' : α)
    (p : TermPos) (σ : α → L.Term α) :
    (r.cvp EGTRS.cvpRewPSRel lift x x' p).SatisfiesCond R σ ↔
      R.RewRMPS (σ x) (σ x') ∧ ∀ a ∈ r.cond, (CondAtom.fo (lift a)).Satisfies R σ := by
  simp only [ConditionalPair.satisfiesCond_iff, RewriteRule.cvp_def, List.mem_cons, List.mem_map,
    forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    EGTRS.cvpRewPSRel_def, CondAtom.satisfies_fo_rewPS_iff]; exact Iff.rfl

private lemma rootSymbol?_subst_of_some {t : L.Term α} {f : RootSymbol L}
    (ht : t.rootSymbol? = some f) (σ : α → L.Term α) : (t.subst σ).rootSymbol? = some f := by
  cases t with | var _ => simp at ht | func _ _ => simpa [Term.subst] using ht

private def LiftCompat (R : EGTRS L α) (lift : RelAtom L α → RelAtom (EGTRSLanguage L) α) : Prop :=
  (∀ (a : RelAtom L α) (g : α → α) (τ : α → L.Term α),
    (CondAtom.fo (lift (a.relabel g))).Satisfies R τ ↔
      (CondAtom.fo (lift a)).Satisfies R (fun x ↦ τ (g x))) ∧
  (∀ (a : RelAtom L α) (σ τ : α → L.Term α),
    (∀ i : Fin a.arity, (a.args i).subst σ = (a.args i).subst τ) →
      ((CondAtom.fo (lift a)).Satisfies R σ ↔ (CondAtom.fo (lift a)).Satisfies R τ))

private lemma liftCompat_toRM {R : EGTRS L α} : LiftCompat R (RelAtom.toRM R) :=
  ⟨fun a g τ ↦ by simp only [CondAtom.satisfies_fo_toRM_iff, RelAtom.relabel_def,
      RelAtom.subst_def, Term.subst_relabel, Function.comp_def],
   fun a σ τ h ↦ by
     have hs : a.subst σ = a.subst τ := congrArg (RelAtom.mk a.arity a.rel) (funext h)
     rw [CondAtom.satisfies_fo_toRM_iff, CondAtom.satisfies_fo_toRM_iff, hs]⟩

private lemma liftCompat_toEGTRS {R : EGTRS L α} : LiftCompat R RelAtom.toEGTRS :=
  ⟨fun a g τ ↦ by simp only [CondAtom.satisfies_fo_toEGTRS_iff, RelAtom.relabel_def,
      RelAtom.subst_def, Term.subst_relabel, Function.comp_def],
   fun a σ τ h ↦ by
     have hs : a.subst σ = a.subst τ := congrArg (RelAtom.mk a.arity a.rel) (funext h)
     rw [CondAtom.satisfies_fo_toEGTRS_iff, CondAtom.satisfies_fo_toEGTRS_iff, hs]⟩

private lemma mem_rule_varFinset_of_cond [DecidableEq α] {r : RewriteRule L α} {a : RelAtom L α}
    (ha : a ∈ r.cond) {i : Fin a.arity} {x : α} (hx : x ∈ (a.args i).varFinset) :
    x ∈ r.varFinset := by
  have hfold : ∀ {cs : List (RelAtom L α)}, a ∈ cs → x ∈ a.varFinset →
      x ∈ cs.foldr (fun (b : RelAtom L α) s ↦ b.varFinset ∪ s) ∅ := fun {cs} ↦ by
    induction cs with
    | nil => intro h; cases h
    | cons b cs ih =>
      intro h hxa; simp only [List.mem_cons] at h; simp only [List.foldr_cons, Finset.mem_union]
      exact h.elim (fun h0 ↦ Or.inl (h0 ▸ hxa)) (fun h0 ↦ Or.inr (ih h0 hxa))
  exact Finset.mem_union_right _ (hfold ha (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))

private lemma varFinset_rule_relabel [DecidableEq α] (r : RewriteRule L α) (g : α → α) :
    (⟨r.lhs.relabel g, r.rhs.relabel g, r.cond.map (fun a ↦ a.relabel g)⟩ :
      RewriteRule L α).varFinset = r.varFinset.image g := by
  have hterm : ∀ t : L.Term α, (t.relabel g).varFinset = t.varFinset.image g := fun t ↦ by
    induction t with
    | var _ => simp [Term.relabel, Term.varFinset]
    | func _ _ ih =>
      ext y; simp only [Term.relabel, Term.varFinset, ih, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image]
      exact ⟨fun ⟨i, x, hx, h⟩ ↦ ⟨x, ⟨i, hx⟩, h⟩, fun ⟨x, ⟨i, hx⟩, h⟩ ↦ ⟨i, x, hx, h⟩⟩
  have hrel : ∀ a : RelAtom L α, (a.relabel g).varFinset = a.varFinset.image g := fun a ↦ by
    ext y; simp only [RelAtom.varFinset_def, RelAtom.relabel_def, hterm, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨i, x, hx, h⟩ ↦ ⟨x, ⟨i, hx⟩, h⟩, fun ⟨x, ⟨i, hx⟩, h⟩ ↦ ⟨i, x, hx, h⟩⟩
  have hfold : ∀ cs : List (RelAtom L α),
      (cs.map (fun a ↦ a.relabel g)).foldr (fun (a : RelAtom L α) s ↦ a.varFinset ∪ s) ∅ =
        (cs.foldr (fun (a : RelAtom L α) s ↦ a.varFinset ∪ s) ∅).image g := fun cs ↦ by
    induction cs with | nil => simp | cons a cs ih => simp [Finset.image_union, hrel, ih]
  simp [RewriteRule.varFinset_def, Finset.image_union, hterm, hfold]

private lemma mem_activeNonVarPositions_relabel (μ : ReplacementMap L) (t : L.Term α) (g : α → α)
    (p : TermPos) : p ∈ (t.relabel g).activeNonVarPositions μ ↔ p ∈ t.activeNonVarPositions μ := by
  have hact : ∀ (u : L.Term α) (q : TermPos),
      q ∈ (u.relabel g).activePositions μ ↔ q ∈ u.activePositions μ := fun u ↦ by
    induction u with
    | var _ => intro q; cases q <;> simp [Term.relabel]
    | func _ _ ih => intro q; cases q <;> simp [Term.relabel, ih]
  have hsub : ∀ (u : L.Term α) (q : TermPos),
      (u.relabel g).subtermAt q = (u.subtermAt q).map (Term.relabel g) := fun u ↦ by
    induction u with
    | var _ => intro q; cases q <;> simp [Term.relabel]
    | func _ _ ih => intro q; cases q with
      | nil => rfl
      | cons i q' => simp only [Term.relabel, Term.subtermAt_func_cons]
                     split <;> [exact ih _ _; rfl]
  rw [Term.mem_activeNonVarPositions_iff, Term.mem_activeNonVarPositions_iff, hact]
  refine and_congr_right fun _ ↦ ?_; simp only [Term.mem_nonVarPositions_iff, hsub]
  refine ⟨fun ⟨_, _, _, h⟩ ↦ ?_, fun ⟨k, f, ts, h⟩ ↦ ⟨k, f, fun i ↦ (ts i).relabel g,
    by rw [h]; rfl⟩⟩
  cases h0 : t.subtermAt p with
  | none => simp [h0] at h
  | some u => rw [h0] at h; cases u with
    | var _ => simp [Term.relabel] at h
    | func f' ts' => exact ⟨_, f', ts', rfl⟩

private lemma exists_lccp_instance_of_overlap [DecidableEq α] [Infinite α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) {lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α}
    (hl₁ : LiftCompat R lift₁) (hl₂ : LiftCompat R lift₂)
    {U V : Set (RewriteRule L α)} {r₁ r₂ : RewriteRule L α} (hr₁ : r₁ ∈ U) (hr₂ : r₂ ∈ V)
    {p : TermPos} (hp : p ∈ r₁.lhs.activeNonVarPositions R.μ)
    {σ₁ σ₂ : α → L.Term α} {w : L.Term α}
    (hsubw : (r₁.lhs.subst σ₁).subtermAt p = some w) (heqw : R.EqMod w (r₂.lhs.subst σ₂))
    (hcond₁ : ∀ a ∈ r₁.cond, (CondAtom.fo (lift₁ a)).Satisfies R σ₁)
    (hcond₂ : ∀ a ∈ r₂.cond, (CondAtom.fo (lift₂ a)).Satisfies R σ₂) :
    ∃ π ∈ lccpSet R.μ R.eqRel lift₁ lift₂ U V, ∃ τ : α → L.Term α,
      π.SatisfiesCond R τ ∧
      π.lhs.subst τ = (r₁.lhs.subst σ₁).replaceAt p (r₂.rhs.subst σ₂) ∧
      π.rhs.subst τ = r₁.rhs.subst σ₁ := by
  obtain ⟨π, hπ, e₁, e₂, r₁', r₂', sub', hren₁, hren₂, hdisj, hsub', rfl⟩ :=
    exists_mem_lccpSet_of_activeNonVarPosition (eqRel := R.eqRel) (lift₁ := lift₁)
      (lift₂ := lift₂) hr₁ hr₂ hp
  let τ : α → L.Term α := fun y ↦ if y ∈ r₁'.varFinset then σ₁ (e₁.symm y) else σ₂ (e₂.symm y)
  have hτ₁ : ∀ x ∈ r₁.varFinset, τ (e₁ x) = σ₁ x := fun x hx ↦ by
    have hmem : e₁ x ∈ r₁'.varFinset := by
      rw [hren₁, varFinset_rule_relabel]; exact Finset.mem_image_of_mem e₁ hx
    simp only [τ, hmem, ↓reduceIte, _root_.Equiv.symm_apply_apply]
  have hτ₂ : ∀ x ∈ r₂.varFinset, τ (e₂ x) = σ₂ x := fun x hx ↦ by
    have hmem : e₂ x ∈ r₂'.varFinset := by
      rw [hren₂, varFinset_rule_relabel]; exact Finset.mem_image_of_mem e₂ hx
    have hnot : e₂ x ∉ r₁'.varFinset := Finset.disjoint_right.mp hdisj hmem
    simp only [τ, hnot, ↓reduceIte, _root_.Equiv.symm_apply_apply]
  have hsub_ren : ∀ (r r' : RewriteRule L α) (e : α ≃ α) (σ : α → L.Term α),
      r.IsRenamingOf r' e → (∀ x ∈ r.varFinset, τ (e x) = σ x) →
      r'.lhs.subst τ = r.lhs.subst σ ∧ r'.rhs.subst τ = r.rhs.subst σ := fun r r' e σ hren hτ ↦
    ⟨by rw [hren, Term.subst_relabel]; exact Term.subst_eq_of_eq_on_varFinset fun x hx ↦
        hτ x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
     by rw [hren, Term.subst_relabel]; exact Term.subst_eq_of_eq_on_varFinset fun x hx ↦
        hτ x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))⟩
  obtain ⟨hlhs₁, hrhs₁⟩ := hsub_ren r₁ r₁' e₁ σ₁ hren₁ hτ₁
  obtain ⟨hlhs₂, hrhs₂⟩ := hsub_ren r₂ r₂' e₂ σ₂ hren₂ hτ₂
  have hsub'_eq : sub'.subst τ = w := Option.some.inj <| by
    have h1 := Term.subtermAt_subst_of_eq hsub' τ; rw [hlhs₁, hsubw] at h1; exact h1.symm
  have hp₁' : p ∈ r₁'.lhs.positions := by simp [hsub']
  refine ⟨_, hπ, τ, (satisfiesCond_lccp_eqMod_iff R hnodep r₁' r₂' lift₁ lift₂ p sub' τ).mpr
    ⟨by rwa [hsub'_eq, hlhs₂], ?_, ?_⟩,
    by simp only [RewriteRule.lccp_def, Term.replaceAt_subst hp₁', hlhs₁, hrhs₂],
    by simp only [RewriteRule.lccp_def, hrhs₁]⟩
  · intro a' ha'; rw [hren₁] at ha'; rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
    rw [hl₁.1 a e₁ τ]
    exact (hl₁.2 a _ σ₁ fun i ↦ Term.subst_eq_of_eq_on_varFinset fun x hx ↦
      hτ₁ x (mem_rule_varFinset_of_cond ha hx)).mpr (hcond₁ a ha)
  · intro a' ha'; rw [hren₂] at ha'; rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
    rw [hl₂.1 a e₂ τ]
    exact (hl₂.2 a _ σ₂ fun i ↦ Term.subst_eq_of_eq_on_varFinset fun x hx ↦
      hτ₂ x (mem_rule_varFinset_of_cond ha hx)).mpr (hcond₂ a ha)

private lemma exists_overlap_of_mem_lccpSet [DecidableEq α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) {lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α}
    (hl₁ : LiftCompat R lift₁) (hl₂ : LiftCompat R lift₂)
    {U V : Set (RewriteRule L α)} {π : ConditionalPair L α}
    (hπ : π ∈ lccpSet R.μ R.eqRel lift₁ lift₂ U V) {τ : α → L.Term α}
    (hτ : π.SatisfiesCond R τ) :
    ∃ r₁ ∈ U, ∃ r₂ ∈ V, ∃ p ∈ r₁.lhs.activeNonVarPositions R.μ,
      ∃ (σ₁ σ₂ : α → L.Term α) (w : L.Term α),
        (r₁.lhs.subst σ₁).subtermAt p = some w ∧ R.EqMod w (r₂.lhs.subst σ₂) ∧
        (∀ a ∈ r₁.cond, (CondAtom.fo (lift₁ a)).Satisfies R σ₁) ∧
        (∀ a ∈ r₂.cond, (CondAtom.fo (lift₂ a)).Satisfies R σ₂) ∧
        π.lhs.subst τ = (r₁.lhs.subst σ₁).replaceAt p (r₂.rhs.subst σ₂) ∧
        π.rhs.subst τ = r₁.rhs.subst σ₁ := by
  obtain ⟨r₁, r₁', r₂, e₁, e₂, hr₁, hr₂, hren₁, r₂', hren₂, _, p, hp', sub', hsub', rfl⟩ := hπ
  obtain ⟨heq, hcond₁', hcond₂'⟩ :=
    (satisfiesCond_lccp_eqMod_iff R hnodep r₁' r₂' lift₁ lift₂ p sub' τ).mp hτ
  have hlhs₁ : r₁'.lhs.subst τ = r₁.lhs.subst (fun x ↦ τ (e₁ x)) := by
    rw [hren₁, Term.subst_relabel]; rfl
  have hrhs₁ : r₁'.rhs.subst τ = r₁.rhs.subst (fun x ↦ τ (e₁ x)) := by
    rw [hren₁, Term.subst_relabel]; rfl
  have hlhs₂ : r₂'.lhs.subst τ = r₂.lhs.subst (fun x ↦ τ (e₂ x)) := by
    rw [hren₂, Term.subst_relabel]; rfl
  have hrhs₂ : r₂'.rhs.subst τ = r₂.rhs.subst (fun x ↦ τ (e₂ x)) := by
    rw [hren₂, Term.subst_relabel]; rfl
  have hp₁' : p ∈ r₁'.lhs.positions := by simp [hsub']
  have hp : p ∈ r₁.lhs.activeNonVarPositions R.μ := by
    rw [hren₁] at hp'; exact (mem_activeNonVarPositions_relabel R.μ r₁.lhs e₁ p).mp hp'
  refine ⟨r₁, hr₁, r₂, hr₂, p, hp, fun x ↦ τ (e₁ x), fun x ↦ τ (e₂ x), sub'.subst τ,
    by rw [← hlhs₁, Term.subtermAt_subst_of_eq hsub' τ], by rwa [← hlhs₂],
    fun a ha ↦ (hl₁.1 a e₁ τ).mp (hcond₁' _ (by rw [hren₁]; exact List.mem_map_of_mem ha)),
    fun a ha ↦ (hl₂.1 a e₂ τ).mp (hcond₂' _ (by rw [hren₂]; exact List.mem_map_of_mem ha)),
    by simp only [RewriteRule.lccp_def, Term.replaceAt_subst hp₁', hlhs₁, hrhs₂],
    by simp only [RewriteRule.lccp_def, hrhs₁]⟩

private lemma exists_cvp_instance_of_varPeak [DecidableEq α] [Infinite α] (R : EGTRS L α)
    {lift : RelAtom L α → RelAtom (EGTRSLanguage L) α} (hl : LiftCompat R lift)
    {U : Set (RewriteRule L α)} {r : RewriteRule L α} (hr : r ∈ U)
    {q : TermPos} {x : α} (hq : q ∈ r.lhs.activeVarPositions R.μ x)
    {σ : α → L.Term α} {v : L.Term α} (hv : R.RewRMPS (σ x) v)
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (lift a)).Satisfies R σ) :
    ∃ π ∈ cvpSet R.μ U EGTRS.cvpRewPSRel lift, ∃ τ : α → L.Term α,
      π.SatisfiesCond R τ ∧
      π.lhs.subst τ = (r.lhs.subst σ).replaceAt q v ∧
      π.rhs.subst τ = r.rhs.subst σ := by
  obtain ⟨x', hx', hmem⟩ := exists_mem_cvpSet_of_activeVar (U := U) EGTRS.cvpRewPSRel lift hr
    ⟨q, hq⟩ hq.1 hq.2
  let τ : α → L.Term α := Function.update σ x' v
  have hne : x ≠ x' := fun h ↦ hx' (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _
    ((Term.mem_varFinset_iff_varPositions_nonempty r.lhs x).mpr ⟨q, hq.2⟩)))
  have hsub_eq : ∀ {t : L.Term α}, (∀ y ∈ t.varFinset, y ∈ r.varFinset) →
      t.subst τ = t.subst σ := fun ht ↦ Term.subst_eq_of_eq_on_varFinset fun y hy ↦ by
    have hyne : y ≠ x' := fun h ↦ hx' (h ▸ ht y hy); simp [τ, hyne]
  have hlhs := hsub_eq fun y hy ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hy)
  have hrhs := hsub_eq fun y hy ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hy)
  have hq_pos : q ∈ r.lhs.positions := Term.activePositions_subset_positions R.μ r.lhs hq.1
  refine ⟨_, hmem, τ, (satisfiesCond_cvp_ps_iff R lift r x x' q τ).mpr ⟨by simpa [τ, hne] using hv,
      fun a ha ↦ (hl.2 a τ σ fun i ↦ hsub_eq fun y hy ↦ mem_rule_varFinset_of_cond ha hy).mpr
        (hcond a ha)⟩,
    by simp only [RewriteRule.cvp_def, Term.replaceAt_subst hq_pos, hlhs, Term.subst, τ,
      Function.update_self], by simp only [RewriteRule.cvp_def, hrhs]⟩

private lemma rewRMPS_of_cvp_step (R : EGTRS L α) {r : RewriteRule L α}
    {lift : RelAtom L α → RelAtom (EGTRSLanguage L) α} {x x' : α} {q : TermPos}
    {τ : α → L.Term α} (hq_act : q ∈ r.lhs.activePositions R.μ)
    (hq_sub : r.lhs.subtermAt q = some (Term.var x)) (hstep : R.RewRMPS (τ x) (τ x')) :
    R.RewRMPS (r.lhs.subst τ) ((r.cvp EGTRS.cvpRewPSRel lift x x' q).lhs.subst τ) := by
  have hq_pos := Term.activePositions_subset_positions R.μ r.lhs hq_act
  have hq_sub_act := (Term.mem_activePositions_subst_iff R.μ r.lhs τ q).mpr
    (Or.inr ⟨q, [], x, ⟨hq_act, hq_sub⟩, (List.append_nil q).symm,
      Term.nil_mem_activePositions R.μ _⟩)
  simpa [RewriteRule.cvp_def, Term.replaceAt_subst hq_pos] using
    Term.replaceAt_rel_of_active R.isMuPropagating_rewRMPS hq_sub_act
      (Term.subtermAt_subst_of_eq hq_sub τ) hstep

private lemma root_upPeak_joinMod_of_lccp_cvp [DecidableEq α] [Infinite α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) {U : Set (RewriteRule L α)}
    {lift : RelAtom L α → RelAtom (EGTRSLanguage L) α} (hl : LiftCompat R lift)
    {Q : L.Term α → L.Term α → Prop}
    (hlccp : ∀ π ∈ lccpSet R.μ R.eqRel lift (RelAtom.toRM R) U R.rules,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRMPS) Q)
    (hcvp : ∀ π ∈ cvpSet R.μ U EGTRS.cvpRewPSRel lift,
      π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRMPS) Q)
    {r : RewriteRule L α} (hr : r ∈ U) {σ : α → L.Term α}
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (lift a)).Satisfies R σ)
    {t : L.Term α} (hstep : R.RewRMPS (r.lhs.subst σ) t) :
    Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewRMPS) Q t (r.rhs.subst σ) := by
  obtain ⟨p, hp, r₂, σ₂, hr₂, ⟨w, hsubw, heqw⟩, hcond₂, rfl⟩ :=
    (R.rewRMPS_iff_exists_activePos hnodep _ _).mp hstep
  rcases Term.activePos_dichotomy hp with hp_nv | ⟨q, x, u, hq, rfl, hu⟩
  · obtain ⟨π, hπ, τ, hτ, hlhs, hrhs⟩ := exists_lccp_instance_of_overlap R hnodep hl
      liftCompat_toRM hr hr₂ hp_nv hsubw heqw hcond hcond₂
    simpa [hlhs, hrhs] using hlccp π hπ τ hτ
  · have hsubq : (r.lhs.subst σ).subtermAt q = some (σ x) := Term.subtermAt_subst_of_eq hq.2 σ
    have hstep_v : R.RewRMPS (σ x) ((σ x).replaceAt u (r₂.rhs.subst σ₂)) :=
      (R.rewRMPS_iff_exists_activePos hnodep _ _).mpr ⟨u, hu, r₂, σ₂, hr₂,
        ⟨w, by rw [← Term.subtermAt_append_of_eq hsubq]; exact hsubw, heqw⟩, hcond₂, rfl⟩
    obtain ⟨π, hπ, τ, hτ, hlhs, hrhs⟩ :=
      exists_cvp_instance_of_varPeak R hl hr hq hstep_v hcond
    simpa [Term.replaceAt_append hsubq, hlhs, hrhs] using hcvp π hπ τ hτ

private lemma rewRM_root_of_cond {R : EGTRS L α} {r : RewriteRule L α} (hr : r ∈ R.rules)
    (σ : α → L.Term α) (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) :
    R.RewRM (r.lhs.subst σ) (r.rhs.subst σ) :=
  (R.rewRM_iff_exists_activePos _ _).mpr ⟨[], Term.nil_mem_activePositions R.μ _, r, σ, hr,
    Term.subtermAt_nil _, hcond, (Term.replaceAt_nil _ _).symm⟩

private lemma rewRMPS_root_of_cond {R : EGTRS L α} (hnodep : ¬ R.DependsOnRules R.eqRel)
    {r : RewriteRule L α} (hr : r ∈ R.rules) (σ : α → L.Term α) {w : L.Term α}
    (heq : R.EqMod w (r.lhs.subst σ))
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) :
    R.RewRMPS w (r.rhs.subst σ) :=
  (R.rewRMPS_iff_exists_activePos hnodep _ _).mpr ⟨[], Term.nil_mem_activePositions R.μ _, r, σ, hr,
    ⟨w, Term.subtermAt_nil _, heq⟩, hcond, (Term.replaceAt_nil _ _).symm⟩

private lemma rewOrientedEq_root_of_cond {R : EGTRS L α} (hnodep : ¬ R.DependsOnRules R.eqRel)
    {e : RewriteRule L α} (he : e ∈ R.orientEquations) (σ : α → L.Term α)
    (hcond : ∀ a ∈ e.cond, (CondAtom.fo a.toEGTRS).Satisfies R σ) :
    R.RewOrientedEq (e.lhs.subst σ) (e.rhs.subst σ) :=
  (R.rewOrientedEq_iff_exists_activePos hnodep _ _).mpr ⟨[], Term.nil_mem_activePositions R.μ _,
    e, σ, he, Term.subtermAt_nil _, hcond, (Term.replaceAt_nil _ _).symm⟩

end PrivateHelpers

/-! ### PS-r-peak analysis and local confluence modulo `E` -/

section PSRPeakAnalysis

namespace EGTRS

variable {L : Language.{u, v}} {α : Type w}

/-- Disjoint active positions for a `RewRMPS` step and a `RewRM` step yield a joinable peak under
`R.RewRMPS`. -/
theorem disjoint_psRPeak_joinable (R : EGTRS L α)
    {s t t' : L.Term α} {p₁ p₂ : TermPos}
    (hp₁ : p₁ ∈ s.activePositions R.μ) (hp₂ : p₂ ∈ s.activePositions R.μ)
    (hdisj : p₁.Disjoint p₂) {w₁ u₁ w₂ u₂ : L.Term α}
    (hsub₁ : s.subtermAt p₁ = some w₁) (hsub₂ : s.subtermAt p₂ = some w₂)
    (hstep₁ : R.RewRMPS w₁ u₁) (hstep₂ : R.RewRM w₂ u₂)
    (ht : t = s.replaceAt p₁ u₁) (ht' : t' = s.replaceAt p₂ u₂) :
    Relation.Joinable R.RewRMPS t t' := by
  subst ht; subst ht'
  refine ⟨(s.replaceAt p₁ u₁).replaceAt p₂ u₂, .single ?_, .single ?_⟩
  · exact Term.replaceAt_rel_of_active R.isMuPropagating_rewRMPS
      (mem_activePositions_replaceAt_of_disjoint hp₁ hp₂ hdisj)
      (by rwa [Term.subtermAt_replaceAt_of_disjoint s u₁ hdisj]) (R.rewRM_le_rewRMPS _ _ hstep₂)
  · rw [Term.replaceAt_comm_of_disjoint s u₁ u₂ hdisj]
    exact Term.replaceAt_rel_of_active R.isMuPropagating_rewRMPS
      (mem_activePositions_replaceAt_of_disjoint hp₂ hp₁ hdisj.symm)
      (by rwa [Term.subtermAt_replaceAt_of_disjoint s u₂ hdisj.symm]) hstep₁

private lemma variable_psRUpPeak_left_step [DecidableEq α] (R : EGTRS L α)
    {r : RewriteRule L α} (hr : r ∈ R.rules) (hhom : r.IsLeftMuHomogeneous R.μ)
    (hcompat : r.IsMuCompatible R.μ) {x : α} {p : TermPos} (hp : p ∈ r.lhs.activeVarPositions R.μ x)
    {σ : α → L.Term α} {u : L.Term α} (hstep : R.RewRMPS (σ x) u)
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) :
    Relation.TransGen R.RewRMPS ((r.lhs.subst σ).replaceAt p u)
      (r.rhs.subst (Function.update σ x u)) := by
  have hx_act : x ∈ r.lhs.activeVars R.μ := ⟨p, hp⟩
  have hcond' : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R (Function.update σ x u) :=
    fun a ha ↦ (liftCompat_toRM.2 a _ _ fun i ↦ Term.subst_eq_of_eq_on_varPositions fun y ⟨q, hq⟩ ↦
      by have hyx : y ≠ x := fun h ↦ hcompat.2 a ha i q (h ▸ hq) hx_act; simp [hyx]).mpr
      (hcond a ha)
  exact Relation.TransGen.tail'
    (Term.subst_replaceAt_reflTransGen_of_muHom R.isMuPropagating_rewRMPS hhom hp hstep)
    (R.rewRM_le_rewRMPS _ _ (rewRM_root_of_cond hr (Function.update σ x u) hcond'))

/-- Under left-`μ`-homogeneity and `μ`-compatibility of a rule `r ∈ R.rules`, every variable
PS-r-up-peak is left-strictly joinable under `R.RewRMPS`. -/
theorem variable_psRUpPeak_leftStrictJoinable (R : EGTRS L α)
    {r : RewriteRule L α} (hr : r ∈ R.rules) (hhom : r.IsLeftMuHomogeneous R.μ)
    (hcompat : r.IsMuCompatible R.μ) {x : α} {p : TermPos} (hp : p ∈ r.lhs.activeVarPositions R.μ x)
    {σ : α → L.Term α} {u : L.Term α} (hstep : R.RewRMPS (σ x) u)
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) :
    Relation.LeftStrictJoinable R.RewRMPS ((r.lhs.subst σ).replaceAt p u) (r.rhs.subst σ) := by
  classical
  exact ⟨r.rhs.subst (Function.update σ x u),
    variable_psRUpPeak_left_step R hr hhom hcompat hp hstep hcond,
    Term.subst_reflTransGen_of_not_frozen R.isMuPropagating_rewRMPS
      (Set.disjoint_left.mp hcompat.1 ⟨p, hp⟩)
      (by simpa using Relation.ReflTransGen.single hstep) (fun y hy ↦ by simp [hy])⟩

/-- If in addition the active variable `x` occurs at an active position of `r.rhs`, every variable
PS-r-up-peak for `r` is two-sided strictly joinable under `R.RewRMPS`. -/
theorem variable_psRUpPeak_strictJoinable (R : EGTRS L α)
    {r : RewriteRule L α} (hr : r ∈ R.rules) (hhom : r.IsLeftMuHomogeneous R.μ)
    (hcompat : r.IsMuCompatible R.μ) {x : α} {p : TermPos} (hp : p ∈ r.lhs.activeVarPositions R.μ x)
    (hx_rhs : x ∈ r.rhs.activeVars R.μ) {σ : α → L.Term α} {u : L.Term α}
    (hstep : R.RewRMPS (σ x) u) (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) :
    Relation.StrictJoinable R.RewRMPS ((r.lhs.subst σ).replaceAt p u) (r.rhs.subst σ) := by
  classical
  exact ⟨r.rhs.subst (Function.update σ x u),
    variable_psRUpPeak_left_step R hr hhom hcompat hp hstep hcond,
    Term.subst_transGen_of_active R.isMuPropagating_rewRMPS hx_rhs
      (Set.disjoint_left.mp hcompat.1 ⟨p, hp⟩)
      (by simpa using Relation.TransGen.single hstep) (fun y hy ↦ by simp [hy])⟩

/-- Direct CVP corollary: every PS rule CVP of a left-`μ`-homogeneous, `μ`-compatible rule is
left-strictly joinable under `R.RewRMPS`. -/
theorem cvpRulesPS_leftStrictJoinable (R : EGTRS L α)
    {r : RewriteRule L α} (hr : r ∈ R.rules) (hhom : r.IsLeftMuHomogeneous R.μ)
    (hcompat : r.IsMuCompatible R.μ) {x : α} (x' : α) {p : TermPos}
    (hp : p ∈ r.lhs.activeVarPositions R.μ x) :
    (r.cvp EGTRS.cvpRewPSRel (RelAtom.toRM R) x x' p).IsJoinableRel R
      (Relation.TransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS) := by
  intro σ hσ; obtain ⟨hstep, hcond⟩ := (satisfiesCond_cvp_ps_iff R _ r x x' p σ).mp hσ
  have hp_pos : p ∈ r.lhs.positions := Term.activePositions_subset_positions R.μ r.lhs hp.1
  simpa [RewriteRule.cvp_def, Term.replaceAt_subst hp_pos] using
    R.variable_psRUpPeak_leftStrictJoinable hr hhom hcompat hp hstep hcond

/-- Direct CVP corollary: if `x ∈ r.rhs.activeVars R.μ`, the PS rule CVP of a left-`μ`-homogeneous,
`μ`-compatible rule is two-sided strictly joinable under `R.RewRMPS`. -/
theorem cvpRulesPS_strictJoinable (R : EGTRS L α)
    {r : RewriteRule L α} (hr : r ∈ R.rules) (hhom : r.IsLeftMuHomogeneous R.μ)
    (hcompat : r.IsMuCompatible R.μ) {x : α} (x' : α) {p : TermPos}
    (hp : p ∈ r.lhs.activeVarPositions R.μ x) (hx_rhs : x ∈ r.rhs.activeVars R.μ) :
    (r.cvp EGTRS.cvpRewPSRel (RelAtom.toRM R) x x' p).IsJoinableRel R
      (Relation.TransGen R.RewRMPS) (Relation.TransGen R.RewRMPS) := by
  intro σ hσ; obtain ⟨hstep, hcond⟩ := (satisfiesCond_cvp_ps_iff R _ r x x' p σ).mp hσ
  have hp_pos : p ∈ r.lhs.positions := Term.activePositions_subset_positions R.μ r.lhs hp.1
  simpa [RewriteRule.cvp_def, Term.replaceAt_subst hp_pos] using
    R.variable_psRUpPeak_strictJoinable hr hhom hcompat hp hx_rhs hstep hcond

/-- Exact characterization of critical PS-r-up-peaks for `(r₁, p, r₂)` by the corresponding LCCP,
uniformly for any binary relation `J`. -/
theorem critical_psRUpPeak_iff_lccp (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    (r₁ r₂ : RewriteRule L α) {p : TermPos} {sub : L.Term α}
    (hp : p ∈ r₁.lhs.activeNonVarPositions R.μ) (J : L.Term α → L.Term α → Prop) :
    (∀ σ : α → L.Term α, R.EqMod (sub.subst σ) (r₂.lhs.subst σ) →
      (∀ a ∈ r₁.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) →
      (∀ a ∈ r₂.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) →
      J ((r₁.lhs.subst σ).replaceAt p (r₂.rhs.subst σ)) (r₁.rhs.subst σ)) ↔
    (∀ σ : α → L.Term α,
      (r₁.lccp r₂ R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) p sub).SatisfiesCond R σ →
      J ((r₁.lccp r₂ R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) p sub).lhs.subst σ)
        ((r₁.lccp r₂ R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) p sub).rhs.subst σ)) := by
  have hp_pos : p ∈ r₁.lhs.positions := Term.activePositions_subset_positions R.μ r₁.lhs hp.1
  constructor
  · intro h σ hσ
    obtain ⟨heq, hc₁, hc₂⟩ := (satisfiesCond_lccp_eqMod_iff R hnodep r₁ r₂
      (RelAtom.toRM R) (RelAtom.toRM R) p sub σ).mp hσ
    simpa [RewriteRule.lccp_def, Term.replaceAt_subst hp_pos] using h σ heq hc₁ hc₂
  · intro h σ heq hc₁ hc₂
    have hσ := (satisfiesCond_lccp_eqMod_iff R hnodep r₁ r₂
      (RelAtom.toRM R) (RelAtom.toRM R) p sub σ).mpr ⟨heq, hc₁, hc₂⟩
    simpa [RewriteRule.lccp_def, Term.replaceAt_subst hp_pos] using h σ hσ

/-- Under non-collapsing equations, equational equivalence `R.EqMod` preserves any root function
symbol not defined by `R.orientEquations`. -/
theorem rootSymbol_eq_of_eqMod_of_nonCollapsing (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hnc : RewriteRule.IsNonCollapsingSet R.orientEquations)
    {s t : L.Term α} {f : RootSymbol L} (hs : s.rootSymbol? = some f)
    (hf : f ∉ RewriteRule.definedSymbols R.orientEquations) (heq : R.EqMod s t) :
    t.rootSymbol? = some f := by
  have hrt := (R.eqMod_iff_reflTransGen_rewOrientedEq hnodep s t).mp heq
  clear heq
  induction hrt with
  | refl => exact hs
  | @tail u v _ hstep ih =>
    obtain ⟨p, _, e, σ, he, hsub, _, rfl⟩ :=
      (R.rewOrientedEq_iff_exists_activePos hnodep u v).mp hstep
    cases p with
    | nil =>
      simp only [Term.subtermAt_nil, Option.some.injEq] at hsub
      have hnl : ¬ e.lhs.IsVar := hnc ⟨e.rhs, e.lhs, e.cond⟩ (R.symm_mem_orientEquations he)
      cases hl : e.lhs with
      | var x => exact absurd ⟨x, hl⟩ hnl
      | func g ts =>
        rw [hl, Term.subst] at hsub; rw [hsub, Term.rootSymbol?_func] at ih
        exact absurd ⟨e, he, by rw [hl, Term.rootSymbol?_func, Option.some.inj ih]⟩ hf
    | cons i p' =>
      cases hu : u with
      | var _ => rw [hu] at ih; simp at ih
      | func g ts =>
        rw [hu] at ih; simp only [Term.replaceAt_func_cons]
        split_ifs <;> simpa [Term.rootSymbol?_func] using ih

/-- An LCCP is infeasible when equations are non-collapsing and the overlapped subterm has an
undefined root symbol distinct from the inner rule's root symbol. -/
theorem lccp_infeasible_of_nonCollapsing_not_defined (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hnc : RewriteRule.IsNonCollapsingSet R.orientEquations)
    (r₁ r₂ : RewriteRule L α) (lift₁ lift₂ : RelAtom L α → RelAtom (EGTRSLanguage L) α)
    (p : TermPos) {sub : L.Term α} {f g : RootSymbol L}
    (hsub_root : sub.rootSymbol? = some f) (hr₂_root : r₂.lhs.rootSymbol? = some g)
    (hf : f ∉ RewriteRule.definedSymbols R.orientEquations) (hne : f ≠ g) :
    (r₁.lccp r₂ R.eqRel lift₁ lift₂ p sub).IsInfeasible R := by
  rintro ⟨σ, hσ⟩
  have heq := ((satisfiesCond_lccp_eqMod_iff R hnodep r₁ r₂ lift₁ lift₂ p sub σ).mp hσ).1
  have hr₂' := R.rootSymbol_eq_of_eqMod_of_nonCollapsing hnodep hnc
    (rootSymbol?_subst_of_some hsub_root σ) hf heq
  rw [rootSymbol?_subst_of_some hr₂_root σ] at hr₂'
  exact hne (Option.some.inj hr₂').symm

/-- Exact characterization of PS-r-down peaks with outer rule `r` via the Down Conditional Pair
`r.dcp R x x'`, uniformly for any binary relation `J`. -/
theorem psRDownPeak_iff_dcp [DecidableEq α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) (r : RewriteRule L α) {x x' : α}
    (hne : x ≠ x') (hx : x ∉ r.varFinset) (hx' : x' ∉ r.varFinset)
    (J : L.Term α → L.Term α → Prop) :
    (∀ (σ : α → L.Term α) (w w' : L.Term α),
      R.EqMod w (r.lhs.subst σ) → R.InnerRewRM w w' →
      (∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) →
      J (r.rhs.subst σ) w') ↔
    (∀ σ : α → L.Term α, (r.dcp R x x').SatisfiesInnerCond R σ →
      J ((r.dcp R x x').lhs.subst σ) ((r.dcp R x x').rhs.subst σ)) := by
  constructor
  · intro h σ hσ
    obtain ⟨heq, hinner, hcond⟩ := (R.satisfiesInnerCond_dcp_iff hnodep r x x' σ).mp hσ
    exact h σ (σ x) (σ x') heq hinner hcond
  · intro h σ w w' heq hinner hcond
    let σ' : α → L.Term α := Function.update (Function.update σ x w) x' w'
    have hσ'x : σ' x = w := by simp [σ', hne]
    have hσ'x' : σ' x' = w' := by simp [σ']
    have heq_on : ∀ y ∈ r.varFinset, σ' y = σ y := fun y hy ↦ by
      have hyx : y ≠ x := fun h0 ↦ hx (h0 ▸ hy)
      have hyx' : y ≠ x' := fun h0 ↦ hx' (h0 ▸ hy)
      simp [σ', hyx, hyx']
    have hlhs : r.lhs.subst σ' = r.lhs.subst σ := Term.subst_eq_of_eq_on_varFinset fun y hy ↦
      heq_on y (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    have hrhs : r.rhs.subst σ' = r.rhs.subst σ := Term.subst_eq_of_eq_on_varFinset fun y hy ↦
      heq_on y (Finset.mem_union_left _ (Finset.mem_union_right _ hy))
    have hcond' : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ' := fun a ha ↦
      (liftCompat_toRM.2 a _ _ fun i ↦ Term.subst_eq_of_eq_on_varFinset fun y hy ↦
        heq_on y (mem_rule_varFinset_of_cond ha hy)).mpr (hcond a ha)
    have hsat : (r.dcp R x x').SatisfiesInnerCond R σ' :=
      (R.satisfiesInnerCond_dcp_iff hnodep r x x' σ').mpr
        ⟨by rwa [hσ'x, hlhs], by rwa [hσ'x, hσ'x'], hcond'⟩
    simpa [RewriteRule.dcp_def, hrhs, hσ'x'] using h σ' hsat

/-- Root PS-r-up-peak joinability modulo `E`: when all pairs in `R.lccpRules` and `R.cvpRulesPS`
are joinable modulo `R.EqMod` under `R.RewRMPS`, any `R.RewRMPS` step from a root instance
`r.lhs.subst σ` of an applicable rule `r ∈ R.rules` is joinable modulo `R.EqMod` with
`r.rhs.subst σ`. -/
theorem psRUpPeak_root_joinableMod_of_lccp_cvp [DecidableEq α] [Infinite α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hlccp : ∀ π ∈ R.lccpRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hcvp : ∀ π ∈ R.cvpRulesPS, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    {r : RewriteRule L α} (hr : r ∈ R.rules) {σ : α → L.Term α}
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ)
    {t : L.Term α} (hstep : R.RewRMPS (r.lhs.subst σ) t) :
    Relation.JoinableMod R.EqMod R.RewRMPS t (r.rhs.subst σ) :=
  root_upPeak_joinMod_of_lccp_cvp R hnodep liftCompat_toRM hlccp hcvp hr hcond hstep

/-- Complete characterization of local confluence of `R.RewRMPS` against `R.RewRM` modulo `R.EqMod`
in terms of `R.lccpRules`, `R.cvpRulesPS`, and `R.dcpSet`. -/
theorem isLocallyConfluentModWith_rewRMPS_rewRM_iff [DecidableEq α] [Infinite α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) :
    Relation.IsLocallyConfluentModWith R.EqMod R.RewRMPS R.RewRM ↔
      (∀ π ∈ R.lccpRules, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) ∧
      (∀ π ∈ R.cvpRulesPS, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) ∧
      (∀ π ∈ R.dcpSet, π.IsInnerJoinableMod R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) := by
  have hprop_rt : Term.IsMuPropagating R.μ (Relation.ReflTransGen R.RewRMPS) :=
    Term.IsMuPropagating.reflTransGen R.isMuPropagating_rewRMPS
  constructor
  · intro hlc; refine ⟨?_, ?_, ?_⟩
    · intro π hπ τ hτ
      obtain ⟨r₁, hr₁, r₂, hr₂, p, hp, σ₁, σ₂, w, hsubw, heqw, hcond₁, hcond₂, hlhs, hrhs⟩ :=
        exists_overlap_of_mem_lccpSet R hnodep liftCompat_toRM liftCompat_toRM hπ hτ
      exact hlc _ _ _ ((R.rewRMPS_iff_exists_activePos hnodep _ _).mpr
        ⟨p, (Term.mem_activePositions_subst_iff R.μ r₁.lhs σ₁ p).mpr (Or.inl hp),
          r₂, σ₂, hr₂, ⟨w, hsubw, heqw⟩, hcond₂, hlhs⟩)
        (by rw [hrhs]; exact rewRM_root_of_cond hr₁ σ₁ hcond₁)
    · intro π hπ τ hτ
      obtain ⟨r, hr, x, _, q, hq_act, hq_sub, x', _, rfl⟩ := hπ
      obtain ⟨hstep, hcond⟩ := (satisfiesCond_cvp_ps_iff R _ r x x' q τ).mp hτ
      exact hlc _ _ _ (rewRMPS_of_cvp_step R hq_act hq_sub hstep) (rewRM_root_of_cond hr τ hcond)
    · intro π hπ τ hτ
      obtain ⟨r, hr, x, x', _, _, _, rfl⟩ := hπ
      obtain ⟨heq, hinner, hcond⟩ := (R.satisfiesInnerCond_dcp_iff hnodep r x x' τ).mp hτ
      exact hlc (τ x) (r.rhs.subst τ) (τ x')
        (rewRMPS_root_of_cond hnodep hr τ heq hcond) (R.innerRewRM_le_rewRM _ _ hinner)
  · rintro ⟨hlccp, hcvp, hdcp⟩ s t t' hps hrm
    obtain ⟨p₁, hp₁, r₁, σ₁, hr₁, ⟨w₁, hsub₁, heq₁⟩, hcond₁, rfl⟩ :=
      (R.rewRMPS_iff_exists_activePos hnodep s t).mp hps
    obtain ⟨p₂, hp₂, r₂, σ₂, hr₂, hsub₂, hcond₂, rfl⟩ :=
      (R.rewRM_iff_exists_activePos s t').mp hrm
    have handle_up : ∀ (q : TermPos), p₁ = p₂ ++ q →
        Relation.JoinableMod R.EqMod R.RewRMPS
          (s.replaceAt p₁ (r₁.rhs.subst σ₁)) (s.replaceAt p₂ (r₂.rhs.subst σ₂)) := by
      rintro q rfl
      obtain ⟨_, _, hsub2', hq⟩ := (Term.activePositions_append_iff R.μ s p₂ q).mp hp₁
      rw [hsub₂, Option.some.injEq] at hsub2'; subst hsub2'
      have hstep_sub : R.RewRMPS (r₂.lhs.subst σ₂)
          ((r₂.lhs.subst σ₂).replaceAt q (r₁.rhs.subst σ₁)) :=
        (R.rewRMPS_iff_exists_activePos hnodep _ _).mpr ⟨q, hq, r₁, σ₁, hr₁,
          ⟨w₁, by rw [← Term.subtermAt_append_of_eq hsub₂]; exact hsub₁, heq₁⟩, hcond₁, rfl⟩
      simpa [Term.replaceAt_append hsub₂] using
        joinMod_replaceAt_of_active R.isMuPropagating_eqMod hprop_rt hprop_rt hp₂
          (R.psRUpPeak_root_joinableMod_of_lccp_cvp hnodep hlccp hcvp hr₂ hcond₂ hstep_sub)
    rcases TermPos.prefix_or_disjoint p₁ p₂ with ⟨q, rfl⟩ | ⟨q, rfl⟩ | hdisj
    · cases q with
      | nil => exact handle_up [] (by simp)
      | cons i q' =>
        obtain ⟨_, _, hsub1', hq⟩ := (Term.activePositions_append_iff R.μ s p₁ (i :: q')).mp hp₂
        rw [hsub₁, Option.some.injEq] at hsub1'; subst hsub1'
        have hinner : R.InnerRewRM w₁ (w₁.replaceAt (i :: q') (r₂.rhs.subst σ₂)) :=
          (R.innerRewRM_iff_exists_nonRoot_pos _ _).mpr ⟨i :: q', hq, List.cons_ne_nil i q', r₂, σ₂,
            hr₂, by rw [← Term.subtermAt_append_of_eq hsub₁]; exact hsub₂, hcond₂, rfl⟩
        obtain ⟨x, x', hne, hx, hx'⟩ := exists_two_fresh_vars_of_infinite r₁
        simpa [Term.replaceAt_append hsub₁] using
          joinMod_replaceAt_of_active R.isMuPropagating_eqMod hprop_rt hprop_rt hp₁
            ((R.psRDownPeak_iff_dcp hnodep r₁ hne hx hx'
              (Relation.JoinableMod R.EqMod R.RewRMPS)).mpr
              (hdcp _ ⟨r₁, hr₁, x, x', hne, hx, hx', rfl⟩) σ₁ w₁ _ heq₁ hinner hcond₁)
    · exact handle_up q rfl
    · exact (R.disjoint_psRPeak_joinable hp₁ hp₂ hdisj hsub₁ hsub₂
        (rewRMPS_root_of_cond hnodep hr₁ σ₁ heq₁ hcond₁)
        (rewRM_root_of_cond hr₂ σ₂ hcond₂) rfl rfl).joinableMod

/-- When every rule in `R.rules` is left-`μ`-homogeneous and `μ`-compatible, the CVP condition
drops from the local-confluence characterization of `R.RewRMPS` against `R.RewRM`. -/
theorem isLocallyConfluentModWith_rewRMPS_rewRM_iff_of_muHom_muCompat [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hmu : ∀ r ∈ R.rules, r.IsLeftMuHomogeneous R.μ ∧ r.IsMuCompatible R.μ) :
    Relation.IsLocallyConfluentModWith R.EqMod R.RewRMPS R.RewRM ↔
      (∀ π ∈ R.lccpRules, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) ∧
      (∀ π ∈ R.dcpSet, π.IsInnerJoinableMod R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) := by
  rw [R.isLocallyConfluentModWith_rewRMPS_rewRM_iff hnodep]
  refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ?_, h3⟩⟩
  rintro π ⟨r, hr, x, _, p, hp_act, hp_sub, x', _, rfl⟩
  obtain ⟨hhom, hcompat⟩ := hmu r hr
  exact ConditionalPair.isModJoinable_of_isJoinableRel
    ((R.cvpRulesPS_leftStrictJoinable hr hhom hcompat x' ⟨hp_act, hp_sub⟩).mono
      (fun _ _ ↦ Relation.TransGen.to_reflTransGen) le_rfl)

end EGTRS

end PSRPeakAnalysis

/-! ### PS-c-peak analysis and local coherence modulo `E` -/

section PSCPeakAnalysis

namespace EGTRS

variable {L : Language.{u, v}} {α : Type w}

/-- Disjoint active positions for a `RewRMPS` step and a `RewOrientedEq` step yield a
right-strictly joinable peak modulo `R.EqMod`. -/
theorem disjoint_psCPeak_rightStrictJoinableMod (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) {s t t' : L.Term α} {p₁ p₂ : TermPos}
    (hp₁ : p₁ ∈ s.activePositions R.μ) (hp₂ : p₂ ∈ s.activePositions R.μ)
    (hdisj : p₁.Disjoint p₂) {w₁ u₁ w₂ u₂ : L.Term α}
    (hsub₁ : s.subtermAt p₁ = some w₁) (hsub₂ : s.subtermAt p₂ = some w₂)
    (hstep₁ : R.RewRMPS w₁ u₁) (hstep₂ : R.RewOrientedEq w₂ u₂)
    (ht : t = s.replaceAt p₁ u₁) (ht' : t' = s.replaceAt p₂ u₂) :
    Relation.RightStrictJoinableMod R.EqMod R.RewRMPS t t' := by
  subst ht; subst ht'
  let v : L.Term α := (s.replaceAt p₁ u₁).replaceAt p₂ u₂
  have hps : R.RewRMPS (s.replaceAt p₂ u₂) v := by
    dsimp [v]; rw [Term.replaceAt_comm_of_disjoint s u₁ u₂ hdisj]
    exact Term.replaceAt_rel_of_active R.isMuPropagating_rewRMPS
      (mem_activePositions_replaceAt_of_disjoint hp₂ hp₁ hdisj.symm)
      (by rwa [Term.subtermAt_replaceAt_of_disjoint s u₂ hdisj.symm]) hstep₁
  have heq_v : R.EqMod (s.replaceAt p₁ u₁) v :=
    Term.replaceAt_rel_of_active R.isMuPropagating_eqMod
      (mem_activePositions_replaceAt_of_disjoint hp₁ hp₂ hdisj)
      (by rwa [Term.subtermAt_replaceAt_of_disjoint s u₁ hdisj])
      ((R.eqMod_iff_reflTransGen_rewOrientedEq hnodep w₂ u₂).mpr (.single hstep₂))
  exact ⟨s.replaceAt p₁ u₁, v, .refl, .single hps, heq_v⟩

/-- A PS-c-down peak (including the root case `q = []`) closes in a single `R.RewRMPS` step from
`t'` to `t`, hence is right-strictly joinable under `R.RewRMPS`. -/
theorem psCDownPeak_rightStrictJoinable (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    {s t t' : L.Term α} {p q : TermPos} (hp : p ∈ s.activePositions R.μ)
    {r : RewriteRule L α} {σ : α → L.Term α} (hr : r ∈ R.rules)
    {w₁ w₂ u₂ : L.Term α} (hsub₁ : s.subtermAt p = some w₁) (heq : R.EqMod w₁ (r.lhs.subst σ))
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ)
    (hq : q ∈ w₁.activePositions R.μ) (hsub₂ : w₁.subtermAt q = some w₂)
    (hstep : R.RewOrientedEq w₂ u₂)
    (ht : t = s.replaceAt p (r.rhs.subst σ)) (ht' : t' = s.replaceAt (p ++ q) u₂) :
    R.RewRMPS t' t ∧ Relation.RightStrictJoinable R.RewRMPS t t' := by
  subst ht; subst ht'
  have heqw₁ : R.EqMod w₁ (w₁.replaceAt q u₂) :=
    Term.replaceAt_rel_of_active R.isMuPropagating_eqMod hq hsub₂
      ((R.eqMod_iff_reflTransGen_rewOrientedEq hnodep w₂ u₂).mpr (.single hstep))
  have hp_pos : p ∈ s.positions := Term.activePositions_subset_positions R.μ s hp
  have hps : R.RewRMPS (s.replaceAt (p ++ q) u₂) (s.replaceAt p (r.rhs.subst σ)) := by
    rw [Term.replaceAt_append hsub₁]
    simpa [Term.replaceAt_replaceAt_self] using
      Term.replaceAt_rel_of_active R.isMuPropagating_rewRMPS
        (mem_activePositions_replaceAt_self hp) (Term.subtermAt_replaceAt_self hp_pos)
        (rewRMPS_root_of_cond hnodep hr σ (trans_of R.EqMod (symm_of R.EqMod heqw₁) heq) hcond)
  exact ⟨hps, s.replaceAt p (r.rhs.subst σ), .refl, .single hps⟩

/-- A PS-c-root peak closes in a single `R.RewRMPS` step from `t'` to `t`, hence is right-strictly
joinable under `R.RewRMPS`. -/
theorem psCRootPeak_rightStrictJoinable (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel)
    {s t t' : L.Term α} {p : TermPos} (hp : p ∈ s.activePositions R.μ)
    {r : RewriteRule L α} {σ : α → L.Term α} (hr : r ∈ R.rules)
    {w w' : L.Term α} (hsub : s.subtermAt p = some w) (heq : R.EqMod w (r.lhs.subst σ))
    (hcond : ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R σ) (hstep : R.RewOrientedEq w w')
    (ht : t = s.replaceAt p (r.rhs.subst σ)) (ht' : t' = s.replaceAt p w') :
    R.RewRMPS t' t ∧ Relation.RightStrictJoinable R.RewRMPS t t' :=
  R.psCDownPeak_rightStrictJoinable hnodep hp hr hsub heq hcond
    (Term.nil_mem_activePositions R.μ w) (Term.subtermAt_nil w) hstep ht (by simpa using ht')

/-- An ELCCP is infeasible when equations are non-collapsing, the inner rule's root symbol is
undefined in `R.orientEquations`, and the overlapped subterm has a distinct root symbol. -/
theorem elccp_infeasible_of_nonCollapsing_rootNe (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hnc : RewriteRule.IsNonCollapsingSet R.orientEquations)
    (e r : RewriteRule L α) (p : TermPos) {sub : L.Term α} {f g : RootSymbol L}
    (hsub_root : sub.rootSymbol? = some f) (hr_root : r.lhs.rootSymbol? = some g)
    (hg : g ∉ RewriteRule.definedSymbols R.orientEquations) (hne : f ≠ g) :
    (e.lccp r R.eqRel RelAtom.toEGTRS (RelAtom.toRM R) p sub).IsInfeasible R := by
  rintro ⟨σ, hσ⟩
  have heq := ((satisfiesCond_lccp_eqMod_iff R hnodep e r RelAtom.toEGTRS
    (RelAtom.toRM R) p sub σ).mp hσ).1
  have hsub' := R.rootSymbol_eq_of_eqMod_of_nonCollapsing hnodep hnc
    (rootSymbol?_subst_of_some hr_root σ) hg (symm_of R.EqMod heq)
  rw [rootSymbol?_subst_of_some hsub_root σ] at hsub'; exact hne (Option.some.inj hsub')

/-- Root specialization of ELCCP infeasibility: at the root position `[]`, non-collapsingness of
`R.orientEquations` automatically forces `e.lhs`'s root symbol to belong to
`definedSymbols R.orientEquations`, hence to differ from any undefined rule root symbol `g`. -/
theorem elccp_infeasible_of_nonCollapsing_rootPos (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hnc : RewriteRule.IsNonCollapsingSet R.orientEquations)
    {e r : RewriteRule L α} (he : e ∈ R.orientEquations) {g : RootSymbol L}
    (hr_root : r.lhs.rootSymbol? = some g)
    (hg : g ∉ RewriteRule.definedSymbols R.orientEquations) :
    (e.lccp r R.eqRel RelAtom.toEGTRS (RelAtom.toRM R) [] e.lhs).IsInfeasible R := by
  have hnl : ¬ e.lhs.IsVar := hnc ⟨e.rhs, e.lhs, e.cond⟩ (R.symm_mem_orientEquations he)
  cases hl : e.lhs with | var x => exact absurd ⟨x, hl⟩ hnl | func f ts =>
    exact R.elccp_infeasible_of_nonCollapsing_rootNe hnodep hnc e r [] (Term.rootSymbol?_func f ts)
      hr_root hg fun h ↦ hg (h ▸ ⟨e, he, by rw [hl, Term.rootSymbol?_func]⟩)

private lemma cvpEqPS_joinMod_aux [DecidableEq α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) {e : RewriteRule L α} (he : e ∈ R.orientEquations)
    (hcompat : e.IsMuCompatible R.μ) {x : α} (x' : α) {p : TermPos}
    (hp : p ∈ e.lhs.activeVarPositions R.μ x) {LRel RRel : L.Term α → L.Term α → Prop}
    (hL : ∀ (σ : α → L.Term α), R.RewRMPS (σ x) (σ x') →
      LRel ((e.lhs.subst σ).replaceAt p (σ x')) (e.lhs.subst (Function.update σ x (σ x'))))
    (hR : ∀ (σ : α → L.Term α), R.RewRMPS (σ x) (σ x') → x ∉ e.rhs.frozenVars R.μ →
      RRel (e.rhs.subst σ) (e.rhs.subst (Function.update σ x (σ x')))) :
    (e.cvp EGTRS.cvpRewPSRel RelAtom.toEGTRS x x' p).IsModJoinable R R.EqMod LRel RRel := by
  intro σ hσ
  obtain ⟨hstep, hcond⟩ := (satisfiesCond_cvp_ps_iff R _ e x x' p σ).mp hσ
  have hx_nf : x ∉ e.rhs.frozenVars R.μ := Set.disjoint_left.mp hcompat.1 ⟨p, hp⟩
  have hp_pos : p ∈ e.lhs.positions := Term.activePositions_subset_positions R.μ e.lhs hp.1
  have hcond' : ∀ a ∈ e.cond, (CondAtom.fo a.toEGTRS).Satisfies R (Function.update σ x (σ x')) :=
    fun a ha ↦ (liftCompat_toEGTRS.2 a _ _ fun i ↦ Term.subst_eq_of_eq_on_varPositions fun y ⟨q,
      hq⟩ ↦ by have hyx : y ≠ x := fun h ↦ hcompat.2 a ha i q (h ▸ hq) ⟨p, hp⟩; simp [hyx]).mpr
      (hcond a ha)
  have hmid : R.EqMod (e.lhs.subst (Function.update σ x (σ x')))
      (e.rhs.subst (Function.update σ x (σ x'))) :=
    (R.eqMod_iff_reflTransGen_rewOrientedEq hnodep _ _).mpr
      (.single (rewOrientedEq_root_of_cond hnodep he (Function.update σ x (σ x')) hcond'))
  simpa [RewriteRule.cvp_def, Term.replaceAt_subst hp_pos] using
    (⟨_, _, hL σ hstep, hR σ hstep hx_nf, hmid⟩ :
      Relation.JoinMod R.EqMod LRel RRel ((e.lhs.subst σ).replaceAt p (σ x')) (e.rhs.subst σ))

/-- Under left-`μ`-homogeneity and `μ`-compatibility of an oriented equation `e`, every equational
PS CVP of `e` is joinable modulo `R.EqMod` using `R.RewRMPS`. -/
theorem cvpEqPS_joinableMod_of_muHom_muCompat (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) {e : RewriteRule L α} (he : e ∈ R.orientEquations)
    (hhom : e.IsLeftMuHomogeneous R.μ) (hcompat : e.IsMuCompatible R.μ)
    {x : α} (x' : α) {p : TermPos} (hp : p ∈ e.lhs.activeVarPositions R.μ x) :
    (e.cvp EGTRS.cvpRewPSRel RelAtom.toEGTRS x x' p).IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS) := by
  classical
  exact cvpEqPS_joinMod_aux R hnodep he hcompat x' hp
    (fun _ hstep ↦ Term.subst_replaceAt_reflTransGen_of_muHom R.isMuPropagating_rewRMPS
      hhom hp hstep)
    (fun _ hstep hx_nf ↦ Term.subst_reflTransGen_of_not_frozen R.isMuPropagating_rewRMPS hx_nf
      (by simpa using Relation.ReflTransGen.single hstep) (fun _ hy ↦ by simp [hy]))

/-- If the active variable `x` occurs at a second distinct active position `q ≠ p` in `e.lhs`,
the equational PS CVP is left-strictly joinable modulo `R.EqMod`. -/
theorem cvpEqPS_leftStrictJoinableMod_of_two_pos (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) {e : RewriteRule L α} (he : e ∈ R.orientEquations)
    (hhom : e.IsLeftMuHomogeneous R.μ) (hcompat : e.IsMuCompatible R.μ)
    {x : α} (x' : α) {p : TermPos} (hp : p ∈ e.lhs.activeVarPositions R.μ x)
    (htwo : ∃ q ∈ e.lhs.activeVarPositions R.μ x, q ≠ p) :
    (e.cvp EGTRS.cvpRewPSRel RelAtom.toEGTRS x x' p).IsModJoinable R R.EqMod
      (Relation.TransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS) := by
  classical
  rcases htwo with ⟨q, hq, hqp⟩
  exact cvpEqPS_joinMod_aux R hnodep he hcompat x' hp
    (fun _ hstep ↦ Term.subst_replaceAt_transGen_of_two_activeVarPos R.isMuPropagating_rewRMPS
      hhom hp hq hqp.symm hstep)
    (fun _ hstep hx_nf ↦ Term.subst_reflTransGen_of_not_frozen R.isMuPropagating_rewRMPS hx_nf
      (by simpa using Relation.ReflTransGen.single hstep) (fun _ hy ↦ by simp [hy]))

/-- If the active variable `x` also occurs at an active position of `e.rhs`, the equational PS CVP
is right-strictly joinable modulo `R.EqMod`. -/
theorem cvpEqPS_rightStrictJoinableMod_of_rhs_activeVar (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) {e : RewriteRule L α} (he : e ∈ R.orientEquations)
    (hhom : e.IsLeftMuHomogeneous R.μ) (hcompat : e.IsMuCompatible R.μ)
    {x : α} (x' : α) {p : TermPos} (hp : p ∈ e.lhs.activeVarPositions R.μ x)
    (hx_rhs : x ∈ e.rhs.activeVars R.μ) :
    (e.cvp EGTRS.cvpRewPSRel RelAtom.toEGTRS x x' p).IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.TransGen R.RewRMPS) := by
  classical
  exact cvpEqPS_joinMod_aux R hnodep he hcompat x' hp
    (fun _ hstep ↦ Term.subst_replaceAt_reflTransGen_of_muHom R.isMuPropagating_rewRMPS
      hhom hp hstep)
    (fun _ hstep hx_nf ↦ Term.subst_transGen_of_active R.isMuPropagating_rewRMPS hx_rhs hx_nf
      (by simpa using Relation.TransGen.single hstep) (fun _ hy ↦ by simp [hy]))

private lemma coherence_param_iff [DecidableEq α] [Infinite α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) (Q : L.Term α → L.Term α → Prop)
    (hQ_ge : Relation.TransGen R.RewRMPS ≤ Q) (hQ_prop : Term.IsMuPropagating R.μ Q) :
    (∀ s t t', R.RewRMPS s t → R.RewOrientedEq s t' →
      Relation.JoinMod (Relation.ReflTransGen R.RewOrientedEq)
        (Relation.ReflTransGen R.RewRMPS) Q t t') ↔
      (∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRMPS) Q) ∧
      (∀ π ∈ R.cvpEqPS, π.IsModJoinable R R.EqMod (Relation.ReflTransGen R.RewRMPS) Q) := by
  have heq_conv : ∀ {a b}, Relation.ReflTransGen R.RewOrientedEq a b ↔ R.EqMod a b := fun {a b} ↦
    (R.eqMod_iff_reflTransGen_rewOrientedEq hnodep a b).symm
  have hprop_rt : Term.IsMuPropagating R.μ (Relation.ReflTransGen R.RewRMPS) :=
    Term.IsMuPropagating.reflTransGen R.isMuPropagating_rewRMPS
  constructor
  · intro hcoh; refine ⟨?_, ?_⟩
    · intro π hπ τ hτ
      obtain ⟨e, he, r, hr, p, hp, σ₁, σ₂, w, hsubw, heqw, hcond₁, hcond₂, hlhs, hrhs⟩ :=
        exists_overlap_of_mem_lccpSet R hnodep liftCompat_toEGTRS liftCompat_toRM hπ hτ
      exact Relation.joinMod_mono_eqv (fun _ _ h ↦ heq_conv.mp h) (hcoh _ _ _
        ((R.rewRMPS_iff_exists_activePos hnodep _ _).mpr
          ⟨p, (Term.mem_activePositions_subst_iff R.μ e.lhs σ₁ p).mpr (Or.inl hp),
            r, σ₂, hr, ⟨w, hsubw, heqw⟩, hcond₂, hlhs⟩)
        (by rw [hrhs]; exact rewOrientedEq_root_of_cond hnodep he σ₁ hcond₁))
    · intro π hπ τ hτ
      obtain ⟨e, he, x, _, q, hq_act, hq_sub, x', _, rfl⟩ := hπ
      obtain ⟨hstep, hcond⟩ := (satisfiesCond_cvp_ps_iff R _ e x x' q τ).mp hτ
      exact Relation.joinMod_mono_eqv (fun _ _ h ↦ heq_conv.mp h)
        (hcoh _ _ _ (rewRMPS_of_cvp_step R hq_act hq_sub hstep)
          (rewOrientedEq_root_of_cond hnodep he τ hcond))
  · rintro ⟨hlccp, hcvp⟩ s t t' hps heq_step
    refine Relation.joinMod_mono_eqv (fun _ _ h ↦ heq_conv.mpr h) ?_
    obtain ⟨p₁, hp₁, r₁, σ₁, hr₁, ⟨w₁, hsub₁, heq₁⟩, hcond₁, rfl⟩ :=
      (R.rewRMPS_iff_exists_activePos hnodep s t).mp hps
    obtain ⟨p₂, hp₂, e, σ₂, he, hsub₂, hcond₂, rfl⟩ :=
      (R.rewOrientedEq_iff_exists_activePos hnodep s t').mp heq_step
    rcases TermPos.prefix_or_disjoint p₁ p₂ with ⟨q, rfl⟩ | ⟨q, rfl⟩ | hdisj
    · obtain ⟨_, _, hsub1', hq⟩ := (Term.activePositions_append_iff R.μ s p₁ q).mp hp₂
      rw [hsub₁, Option.some.injEq] at hsub1'; subst hsub1'
      have hdown := (R.psCDownPeak_rightStrictJoinable hnodep hp₁ hr₁ hsub₁ heq₁ hcond₁ hq
        (by rw [← Term.subtermAt_append_of_eq hsub₁]; exact hsub₂)
        (rewOrientedEq_root_of_cond hnodep he σ₂ hcond₂) rfl rfl).2
      exact Relation.joinMod_mono le_rfl hQ_ge (Relation.joinMod_of_joinRel hdown)
    · obtain ⟨_, _, hsub2', hq⟩ := (Term.activePositions_append_iff R.μ s p₂ q).mp hp₁
      rw [hsub₂, Option.some.injEq] at hsub2'; subst hsub2'
      have hstep_sub : R.RewRMPS (e.lhs.subst σ₂)
          ((e.lhs.subst σ₂).replaceAt q (r₁.rhs.subst σ₁)) :=
        (R.rewRMPS_iff_exists_activePos hnodep _ _).mpr ⟨q, hq, r₁, σ₁, hr₁,
          ⟨w₁, by rw [← Term.subtermAt_append_of_eq hsub₂]; exact hsub₁, heq₁⟩, hcond₁, rfl⟩
      simpa [Term.replaceAt_append hsub₂] using
        joinMod_replaceAt_of_active R.isMuPropagating_eqMod hprop_rt hQ_prop hp₂
          (root_upPeak_joinMod_of_lccp_cvp R hnodep liftCompat_toEGTRS hlccp hcvp he hcond₂
            hstep_sub)
    · exact Relation.joinMod_mono le_rfl hQ_ge
        (R.disjoint_psCPeak_rightStrictJoinableMod hnodep hp₁ hp₂ hdisj hsub₁ hsub₂
          (rewRMPS_root_of_cond hnodep hr₁ σ₁ heq₁ hcond₁)
          (rewOrientedEq_root_of_cond hnodep he σ₂ hcond₂) rfl rfl)

/-- Complete characterization of local coherence of `R.RewRMPS` modulo `R.RewOrientedEq` in terms
of right-strict modulo joinability of `R.lccpEqRules` and `R.cvpEqPS`. -/
theorem isLocallyCoherentMod_rewRMPS_iff [DecidableEq α] [Infinite α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) :
    Relation.IsLocallyCoherentMod R.RewOrientedEq R.RewRMPS ↔
      (∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.TransGen R.RewRMPS)) ∧
      (∀ π ∈ R.cvpEqPS, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.TransGen R.RewRMPS)) :=
  coherence_param_iff R hnodep (Relation.TransGen R.RewRMPS) le_rfl
    (Term.IsMuPropagating.transGen R.isMuPropagating_rewRMPS)

/-- Complete characterization of weak local coherence of `R.RewRMPS` modulo `R.RewOrientedEq` in
terms of modulo joinability of `R.lccpEqRules` and `R.cvpEqPS`. -/
theorem isWeaklyLocallyCoherentMod_rewRMPS_iff [DecidableEq α] [Infinite α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) :
    Relation.IsWeaklyLocallyCoherentMod R.RewOrientedEq R.RewRMPS ↔
      (∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) ∧
      (∀ π ∈ R.cvpEqPS, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) :=
  coherence_param_iff R hnodep (Relation.ReflTransGen R.RewRMPS)
    (fun _ _ ↦ Relation.TransGen.to_reflTransGen)
    (Term.IsMuPropagating.reflTransGen R.isMuPropagating_rewRMPS)

private lemma transGen_flip_of_transGen {β : Type*} {r : β → β → Prop} {a b : β}
    (h : Relation.TransGen r a b) : Relation.TransGen (fun y x ↦ r x y) b a := by
  induction h with | single hab => exact .single hab | tail _ hbc ih => exact .head hbc ih

/-- Under `E`-termination, weak local coherence of `R.RewRMPS` upgrades to full local coherence,
so local coherence is characterized by ordinary modulo joinability of `R.lccpEqRules` and
`R.cvpEqPS`. -/
theorem isLocallyCoherentMod_rewRMPS_iff_of_isETerminating [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (hterm : R.IsETerminating) :
    Relation.IsLocallyCoherentMod R.RewOrientedEq R.RewRMPS ↔
      (∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) ∧
      (∀ π ∈ R.cvpEqPS, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) := by
  rw [← R.isWeaklyLocallyCoherentMod_rewRMPS_iff hnodep]
  refine ⟨Relation.IsLocallyCoherentMod.isWeaklyLocallyCoherentMod, fun hweak s t t' hps heq ↦ ?_⟩
  obtain ⟨u, u', hu, hu', huu'⟩ := hweak s t t' hps heq
  cases hu' with
  | refl =>
    exfalso
    have heq_us : R.EqMod u s := trans_of R.EqMod
      ((R.eqMod_iff_reflTransGen_rewOrientedEq hnodep u t').mpr huu')
      (symm_of R.EqMod ((R.eqMod_iff_reflTransGen_rewOrientedEq hnodep s t').mpr (.single heq)))
    have hsu : Relation.TransGen R.RewMod s u :=
      Relation.TransGen.trans_left (.single (R.rewRMPS_le_rewMod s t hps))
        (Relation.ReflTransGen.mono R.rewRMPS_le_rewMod t u hu)
    have hrew_abs : ∀ {x y z}, R.RewMod x y → R.EqMod y z → R.RewMod x z := fun hxy hyz ↦ by
      rw [R.rewMod_eq_rewriteMod hnodep] at hxy ⊢
      exact Relation.rewriteMod_of_eqv_right hxy hyz
    have hloop : Relation.TransGen R.RewMod s s := by
      cases hsu with
      | single h => exact .single (hrew_abs h heq_us)
      | tail h1 h2 => exact .tail h1 (hrew_abs h2 heq_us)
    exact hterm.transGen.irrefl.1 s (transGen_flip_of_transGen hloop)
  | tail hprev hlast => exact ⟨u, u', hu, Relation.TransGen.tail' hprev hlast, huu'⟩

/-- Under `E`-termination, when every oriented equation in `R.orientEquations` is
left-`μ`-homogeneous and `μ`-compatible, the CVP condition drops from the local-coherence
characterization of `R.RewRMPS`. -/
theorem isLocallyCoherentMod_rewRMPS_iff_lccp_of_muHom_muCompat [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (hterm : R.IsETerminating)
    (hmu : ∀ e ∈ R.orientEquations, e.IsLeftMuHomogeneous R.μ ∧ e.IsMuCompatible R.μ) :
    Relation.IsLocallyCoherentMod R.RewOrientedEq R.RewRMPS ↔
      ∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS) := by
  rw [R.isLocallyCoherentMod_rewRMPS_iff_of_isETerminating hnodep hterm]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rintro π ⟨e, he, x, _, p, hp_act, hp_sub, x', _, rfl⟩
  obtain ⟨hhom, hcompat⟩ := hmu e he
  exact R.cvpEqPS_joinableMod_of_muHom_muCompat hnodep he hhom hcompat x' ⟨hp_act, hp_sub⟩

end EGTRS

end PSCPeakAnalysis

/-! ### Sharpness counterexamples -/

section Counterexamples

@[reducible] private def cxFunc : ℕ → Type | 0 | 1 => Fin 2 | 2 => PUnit | _ => PEmpty

@[reducible] private def cxRel : ℕ → Type | 2 => Fin 3 | _ => PEmpty

@[reducible] private def cxLang : Language.{0, 0} := { Functions := cxFunc, Relations := cxRel }

private def cxA : cxLang.Term ℕ := Term.func (l := 0) (0 : Fin 2) Fin.elim0

private def cxB : cxLang.Term ℕ := Term.func (l := 0) (1 : Fin 2) Fin.elim0

private def cxU (c : Fin 2) (t : cxLang.Term ℕ) : cxLang.Term ℕ := Term.func (l := 1) c ![t]

private def cxBin (s t : cxLang.Term ℕ) : cxLang.Term ℕ := Term.func (l := 2) PUnit.unit ![s, t]

private def mkCxEGTRS (eqs rls : Set (RewriteRule cxLang ℕ))
    (hnonvar : ∀ r ∈ rls, r.IsLeftNonVar) : EGTRS cxLang ℕ where
  eqRel := (0 : Fin 3); rewRel := (1 : Fin 3); rewsRel := (2 : Fin 3)
  distinguished_ne := ⟨fun h ↦ absurd (congrArg Fin.val h) (by decide),
    fun h ↦ absurd (congrArg Fin.val h) (by decide),
    fun h ↦ absurd (congrArg Fin.val h) (by decide)⟩
  μ := ReplacementMap.top cxLang
  equations := eqs; clauses := ∅; clauses_head_ne := fun _ h ↦ nomatch h
  rules := rls; rules_lhs_not_var := hnonvar

private lemma cx_not_dependsOnRules (R : EGTRS cxLang ℕ)
    (heq_empty : ∀ e ∈ R.equations, e.cond = []) (hH_empty : R.clauses = ∅) :
    ¬ R.DependsOnRules R.eqRel := fun hdep ↦ by
  have hgen : ∀ {k : ℕ} {r : cxLang.Relations k}, R.DependsOnRules r →
      (∃ h : k = 2, h ▸ r = R.rewRel) ∨ (∃ h : k = 2, h ▸ r = R.rewsRel) := fun hr ↦ by
    induction hr with
    | rew => exact Or.inl ⟨rfl, rfl⟩ | rews => exact Or.inr ⟨rfl, rfl⟩
    | clause hc hb _ _ =>
      rcases hc with ⟨e, he, rfl⟩ | hcH
      · simp [heq_empty e he] at hb
      · rw [hH_empty] at hcH; exact nomatch hcH
  rcases hgen hdep with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact R.distinguished_ne.1 h;
    exact R.distinguished_ne.2.1 h]

private lemma fin1_eq {β : Sort*} (f g : Fin 1 → β) (h0 : f 0 = g 0) : f = g :=
  funext fun | ⟨0, _⟩ => h0 | ⟨_ + 1, h⟩ => absurd h (by omega)

private lemma fin2_eq {β : Sort*} (f g : Fin 2 → β) (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, h⟩ => absurd h (by omega)

private lemma cxConst_subst (c : Fin 2) (σ : ℕ → cxLang.Term ℕ) :
    (Term.func (L := cxLang) (l := 0) c Fin.elim0).subst σ =
      Term.func (L := cxLang) (l := 0) c Fin.elim0 :=
  congrArg (Term.func (L := cxLang) (l := 0) c) (funext fun i ↦ Fin.elim0 i)

private lemma cx_single_eq_nonCollapsing {R : EGTRS cxLang ℕ} {e₀ : RewriteRule cxLang ℕ}
    (heq : R.equations = {e₀}) (hl : ¬ e₀.lhs.IsVar) (hr : ¬ e₀.rhs.IsVar) :
    RewriteRule.IsNonCollapsingSet R.orientEquations := fun e he hcol ↦ by
  rw [R.mem_orientEquations_iff, heq] at he; rcases he with rfl | h
  · exact hr hcol
  · exact hl ((by have := congrArg RewriteRule.lhs h; simpa using this : e.rhs = e₀.lhs) ▸ hcol)

private lemma cx_single_eq_not_defined {R : EGTRS cxLang ℕ} {e₀ : RewriteRule cxLang ℕ}
    {g : RootSymbol cxLang} (heq : R.equations = {e₀})
    (hl : e₀.lhs.rootSymbol? ≠ some g) (hr : e₀.rhs.rootSymbol? ≠ some g) :
    g ∉ RewriteRule.definedSymbols R.orientEquations := fun ⟨e, he, hroot⟩ ↦ by
  rw [R.mem_orientEquations_iff, heq] at he; rcases he with rfl | h
  · exact hl hroot
  · exact hr ((by have := congrArg RewriteRule.rhs h; simpa using this : e.lhs = e₀.rhs) ▸ hroot)

private def colEq1 : RewriteRule cxLang ℕ := ⟨cxBin (Term.var 0) (Term.var 1), Term.var 0, []⟩

private def colEq2 : RewriteRule cxLang ℕ := ⟨cxBin (Term.var 0) (Term.var 1), Term.var 1, []⟩

private def colRule1 : RewriteRule cxLang ℕ := ⟨cxU 0 cxA, cxA, []⟩

private def colRule2 : RewriteRule cxLang ℕ := ⟨cxU 1 cxA, cxA, []⟩

private def colEGTRS : EGTRS cxLang ℕ :=
  mkCxEGTRS {colEq1, colEq2} {colRule1, colRule2} (by rintro r (rfl | rfl) ⟨_, hx⟩ <;> cases hx)

/-- Sharpness counterexample for LCCP infeasibility: with collapsing equations
`E = {f(x, y) = x, f(x, y) = y}` and rules `R = {g(a) → a, h(a) → a}`, neither `g` nor `h` is a
defined symbol of `E↔` and `g ≠ h`, yet the root LCCP between `g(a) → a` and `h(a) → a` is
feasible. -/
theorem exists_feasible_lccp_collapsing_counterexample :
    ∃ (L : Language.{0, 0}) (R : EGTRS L ℕ) (r₁ r₂ : RewriteRule L ℕ) (sub : L.Term ℕ)
      (f g : RootSymbol L),
      ¬ R.DependsOnRules R.eqRel ∧ ¬ RewriteRule.IsNonCollapsingSet R.orientEquations ∧
      r₁ ∈ R.rules ∧ r₂ ∈ R.rules ∧ [] ∈ r₁.lhs.activeNonVarPositions R.μ ∧
      r₁.lhs.subtermAt [] = some sub ∧ sub.rootSymbol? = some f ∧ r₂.lhs.rootSymbol? = some g ∧
      f ∉ RewriteRule.definedSymbols R.orientEquations ∧
      g ∉ RewriteRule.definedSymbols R.orientEquations ∧ f ≠ g ∧
      (r₁.lccp r₂ R.eqRel (RelAtom.toRM R) (RelAtom.toRM R) [] sub).IsFeasible R := by
  have hnodep := cx_not_dependsOnRules colEGTRS (by rintro e (rfl | rfl) <;> rfl) rfl
  have hnotnc : ¬ RewriteRule.IsNonCollapsingSet colEGTRS.orientEquations := fun hnc ↦
    hnc colEq1 ((colEGTRS.mem_orientEquations_iff colEq1).mpr (Or.inl (Or.inl rfl))) ⟨0, rfl⟩
  have hnotdef : ∀ (c : Fin 2), (⟨1, c⟩ : RootSymbol cxLang) ∉
      RewriteRule.definedSymbols colEGTRS.orientEquations := by
    rintro c ⟨e, he, hroot⟩; rw [colEGTRS.mem_orientEquations_iff] at he
    rcases he with (rfl | rfl) | (he | he) <;> try cases hroot
    · have : e.lhs = Term.var 0 := by simpa [colEq1] using (congrArg RewriteRule.rhs he)
      rw [this] at hroot; cases hroot
    · have : e.lhs = Term.var 1 := by simpa [colEq2] using (congrArg RewriteRule.rhs he)
      rw [this] at hroot; cases hroot
  let σ : ℕ → cxLang.Term ℕ := fun | 0 => cxU 0 cxA | _ => cxU 1 cxA
  have hsf : (cxBin (Term.var 0) (Term.var 1)).subst σ = cxBin (cxU 0 cxA) (cxU 1 cxA) :=
    congrArg (Term.func (L := cxLang) (l := 2) PUnit.unit) (fin2_eq _ _ rfl rfl)
  have hs1 : colEGTRS.RewOrientedEq (cxBin (cxU 0 cxA) (cxU 1 cxA)) (cxU 0 cxA) := by
    simpa [colEq1, hsf, σ] using rewOrientedEq_root_of_cond (R := colEGTRS) hnodep (e := colEq1)
      ((colEGTRS.mem_orientEquations_iff colEq1).mpr (Or.inl (Or.inl rfl))) σ (fun _ h ↦ nomatch h)
  have hs2 : colEGTRS.RewOrientedEq (cxBin (cxU 0 cxA) (cxU 1 cxA)) (cxU 1 cxA) := by
    simpa [colEq2, hsf, σ] using rewOrientedEq_root_of_cond (R := colEGTRS) hnodep (e := colEq2)
      ((colEGTRS.mem_orientEquations_iff colEq2).mpr (Or.inl (Or.inr rfl))) σ (fun _ h ↦ nomatch h)
  have h1 := (colEGTRS.eqMod_iff_reflTransGen_rewOrientedEq hnodep _ _).mpr (.single hs1)
  have h2 := (colEGTRS.eqMod_iff_reflTransGen_rewOrientedEq hnodep _ _).mpr (.single hs2)
  have heq_gh : colEGTRS.EqMod (cxU 0 cxA) (cxU 1 cxA) :=
    trans_of colEGTRS.EqMod (symm_of colEGTRS.EqMod h1) h2
  have hsubU : ∀ c : Fin 2, (cxU c cxA).subst σ = cxU c cxA := fun c ↦
    congrArg (Term.func (L := cxLang) (l := 1) c) (fin1_eq _ _ (cxConst_subst 0 σ))
  refine ⟨cxLang, colEGTRS, colRule1, colRule2, cxU 0 cxA, ⟨1, (0 : Fin 2)⟩, ⟨1, (1 : Fin 2)⟩,
    hnodep, hnotnc, Or.inl rfl, Or.inr rfl,
    ⟨Term.nil_mem_activePositions _ _, 1, (0 : Fin 2), ![cxA], rfl⟩,
    rfl, rfl, rfl, hnotdef 0, hnotdef 1, (fun h ↦ by cases h), ⟨σ, ?_⟩⟩
  exact (satisfiesCond_lccp_eqMod_iff colEGTRS hnodep colRule1 colRule2
    (RelAtom.toRM colEGTRS) (RelAtom.toRM colEGTRS) [] (cxU 0 cxA) σ).mpr
    ⟨by simpa [colRule2, hsubU 0, hsubU 1] using heq_gh, (fun _ h ↦ nomatch h),
      (fun _ h ↦ nomatch h)⟩

private def nrEq : RewriteRule cxLang ℕ := ⟨cxU 0 (cxU 1 cxA), cxA, []⟩

private def nrEGTRS : EGTRS cxLang ℕ :=
  mkCxEGTRS {nrEq} {colRule2} (by rintro r rfl ⟨_, hx⟩; cases hx)

/-- Sharpness counterexample for non-root ELCCPs: with non-collapsing equation `E = {f(g(a)) = a}`
and rule `R = {g(a) → a}`, `g` is not a defined symbol of `E↔`, yet the non-root ELCCP at position
`[0]` is feasible. -/
theorem exists_feasible_nonRoot_elccp_counterexample :
    ∃ (L : Language.{0, 0}) (R : EGTRS L ℕ) (e r : RewriteRule L ℕ) (p : TermPos)
      (sub : L.Term ℕ) (g : RootSymbol L),
      ¬ R.DependsOnRules R.eqRel ∧ RewriteRule.IsNonCollapsingSet R.orientEquations ∧
      e ∈ R.orientEquations ∧ r ∈ R.rules ∧ p ≠ [] ∧ p ∈ e.lhs.activeNonVarPositions R.μ ∧
      e.lhs.subtermAt p = some sub ∧ r.lhs.rootSymbol? = some g ∧
      g ∉ RewriteRule.definedSymbols R.orientEquations ∧
      (e.lccp r R.eqRel RelAtom.toEGTRS (RelAtom.toRM R) p sub).IsFeasible R := by
  have hnodep := cx_not_dependsOnRules nrEGTRS (by rintro e rfl; rfl) rfl
  have hnc := cx_single_eq_nonCollapsing (R := nrEGTRS) rfl (fun ⟨_, h⟩ ↦ by cases h)
    (fun ⟨_, h⟩ ↦ by cases h)
  have hg_notdef := cx_single_eq_not_defined (R := nrEGTRS) (g := ⟨1, (1 : Fin 2)⟩) rfl
    (fun h ↦ by cases h) (fun h ↦ by cases h)
  have hp_nv : [0] ∈ nrEq.lhs.activeNonVarPositions nrEGTRS.μ :=
    ⟨(Term.cons_mem_activePositions_func _ _ _ 0 []).mpr
      ⟨by decide, trivial, Term.nil_mem_activePositions _ _⟩, 1, (1 : Fin 2), ![cxA],
      by simp [nrEq, cxU]⟩
  refine ⟨cxLang, nrEGTRS, nrEq, colRule2, [0], cxU 1 cxA, ⟨1, (1 : Fin 2)⟩, hnodep, hnc,
    (nrEGTRS.mem_orientEquations_iff nrEq).mpr (Or.inl rfl), rfl, List.cons_ne_nil 0 [], hp_nv,
    by simp [nrEq, cxU], rfl, hg_notdef, ⟨fun _ ↦ cxA, ?_⟩⟩
  exact (satisfiesCond_lccp_eqMod_iff nrEGTRS hnodep nrEq colRule2
    RelAtom.toEGTRS (RelAtom.toRM nrEGTRS) [0] (cxU 1 cxA) (fun _ ↦ cxA)).mpr
    ⟨Std.Refl.refl _, (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩

private def cvpEq : RewriteRule cxLang ℕ :=
  ⟨cxBin (Term.var 0) (Term.var 0), cxU 0 (Term.var 0), []⟩

private def cvpRule : RewriteRule cxLang ℕ := ⟨cxA, cxB, []⟩

private def cvpEGTRS : EGTRS cxLang ℕ :=
  mkCxEGTRS {cvpEq} {cvpRule} (by rintro r rfl ⟨_, hx⟩; cases hx)

/-- Sharpness counterexample showing equational PS CVPs require joinability modulo `E`: with
`E = {f(x, x) = g(x)}`, `R = {a → b}`, and `μ = ⊤`, `x` occurs at two active positions in
`f(x, x)` and at an active position in `g(x)`, yet the resulting CVP in `R.cvpEqPS` is neither
`LeftStrictJoinable R.RewRMPS` nor `RightStrictJoinable R.RewRMPS` without `R.EqMod`. -/
theorem exists_cvpEqPS_not_nonMod_strictJoinable :
    ∃ (L : Language.{0, 0}) (R : EGTRS L ℕ) (e : RewriteRule L ℕ) (x x' : ℕ) (p q : TermPos),
      ¬ R.DependsOnRules R.eqRel ∧ e ∈ R.orientEquations ∧
      e.IsLeftMuHomogeneous R.μ ∧ e.IsMuCompatible R.μ ∧
      p ∈ e.lhs.activeVarPositions R.μ x ∧ q ∈ e.lhs.activeVarPositions R.μ x ∧ p ≠ q ∧
      x ∈ e.rhs.activeVars R.μ ∧ x' ∉ e.varFinset ∧
      ¬ (e.cvp EGTRS.cvpRewPSRel RelAtom.toEGTRS x x' p).IsJoinableRel R
          (Relation.TransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS) ∧
      ¬ (e.cvp EGTRS.cvpRewPSRel RelAtom.toEGTRS x x' p).IsJoinableRel R
          (Relation.ReflTransGen R.RewRMPS) (Relation.TransGen R.RewRMPS) := by
  have hnodep := cx_not_dependsOnRules cvpEGTRS (by rintro e rfl; rfl) rfl
  have hnc := cx_single_eq_nonCollapsing (R := cvpEGTRS) rfl (fun ⟨_, h⟩ ↦ by cases h)
    (fun ⟨_, h⟩ ↦ by cases h)
  have ha_notdef := cx_single_eq_not_defined (R := cvpEGTRS) (g := ⟨0, (0 : Fin 2)⟩) rfl
    (fun h ↦ by cases h) (fun h ↦ by cases h)
  have hroot_pres : ∀ {s t : cxLang.Term ℕ} {f : RootSymbol cxLang}, f ≠ ⟨0, (0 : Fin 2)⟩ →
      s.rootSymbol? = some f → Relation.ReflTransGen cvpEGTRS.RewRMPS s t →
        t.rootSymbol? = some f := fun {s t f} hf hs hrt ↦ by
    induction hrt with
    | refl => exact hs
    | @tail u v _ hstep ih =>
      obtain ⟨p, _, r, σ, hr, ⟨w, hsub, heq⟩, _, rfl⟩ :=
        (cvpEGTRS.rewRMPS_iff_exists_activePos hnodep u v).mp hstep
      rcases hr with rfl; cases p with
      | nil =>
        simp only [Term.subtermAt_nil, Option.some.injEq] at hsub; subst hsub
        have hroot_u := cvpEGTRS.rootSymbol_eq_of_eqMod_of_nonCollapsing hnodep hnc
          (rootSymbol?_subst_of_some (t :=
            cvpRule.lhs) rfl σ) ha_notdef (symm_of cvpEGTRS.EqMod heq)
        rw [ih] at hroot_u; exact absurd (Option.some.inj hroot_u) hf
      | cons i p' =>
        cases hu : u with | var _ => rw [hu] at ih; simp at ih | func g ts =>
          rw [hu] at ih; simp only [Term.replaceAt_func_cons]
          split_ifs <;> simpa [Term.rootSymbol?_func] using ih
  have hx1_fresh : (1 : ℕ) ∉ cvpEq.varFinset := by
    simp only [RewriteRule.varFinset_def, cvpEq, cxBin, cxU, Term.varFinset, List.foldr_nil,
      Finset.union_empty, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      not_or, not_exists]
    exact ⟨fun i ↦ match i with | ⟨0, _⟩ | ⟨1, _⟩ => by simp | ⟨_ + 2, h⟩ => by omega,
      fun i ↦ match i with | ⟨0, _⟩ => by simp | ⟨_ + 1, h⟩ => by omega⟩
  let σ : ℕ → cxLang.Term ℕ := fun | 0 => cxA | _ => cxB
  have hab : cvpEGTRS.RewRMPS cxA cxB := by
    have hroot := rewRMPS_root_of_cond (R := cvpEGTRS) hnodep (r := cvpRule) rfl σ (w := cxA)
      (by rw [cvpRule, cxA, cxConst_subst]; exact Std.Refl.refl _) (fun _ h ↦ nomatch h)
    rwa [cvpRule, cxB, cxConst_subst] at hroot
  have hsat : (cvpEq.cvp EGTRS.cvpRewPSRel RelAtom.toEGTRS 0 1 [0]).SatisfiesCond cvpEGTRS σ :=
    (satisfiesCond_cvp_ps_iff cvpEGTRS _ cvpEq 0 1 [0] σ).mpr ⟨hab, fun _ h ↦ nomatch h⟩
  have hnot_join : ¬ Relation.Joinable cvpEGTRS.RewRMPS
      ((cvpEq.cvp EGTRS.cvpRewPSRel RelAtom.toEGTRS 0 1 [0]).lhs.subst σ)
      ((cvpEq.cvp EGTRS.cvpRewPSRel RelAtom.toEGTRS 0 1 [0]).rhs.subst σ) := by
    rintro ⟨u, hl, hr⟩
    have hu1 := hroot_pres (f := ⟨2, PUnit.unit⟩) (by intro h; cases h)
      (by simp [RewriteRule.cvp_def, cvpEq, cxBin, Term.subst]) hl
    have hu2 := hroot_pres (f := ⟨1, (0 : Fin 2)⟩) (by intro h; cases h)
      (by simp [RewriteRule.cvp_def, cvpEq, cxU, Term.subst]) hr
    rw [hu1] at hu2; cases hu2
  refine ⟨cxLang, cvpEGTRS, cvpEq, 0, 1, [0], [1], hnodep,
    (cvpEGTRS.mem_orientEquations_iff cvpEq).mpr (Or.inl rfl), Term.isMuHomogeneous_top _,
    ⟨by change _root_.Disjoint (cvpEq.lhs.activeVars (ReplacementMap.top cxLang))
          (cvpEq.rhs.frozenVars (ReplacementMap.top cxLang))
        rw [Term.frozenVars_top]; exact disjoint_bot_right, fun _ h ↦ nomatch h⟩,
    ⟨(Term.cons_mem_activePositions_func _ _ _ 0 []).mpr
      ⟨by decide, trivial, Term.nil_mem_activePositions _ _⟩, by simp [cvpEq, cxBin]⟩,
    ⟨(Term.cons_mem_activePositions_func _ _ _ 1 []).mpr
      ⟨by decide, trivial, Term.nil_mem_activePositions _ _⟩, by simp [cvpEq, cxBin]⟩,
    by decide, ⟨[0], (Term.cons_mem_activePositions_func _ _ _ 0 []).mpr
      ⟨by decide, trivial, Term.nil_mem_activePositions _ _⟩, by simp [cvpEq, cxU]⟩,
    hx1_fresh, fun h ↦ hnot_join (Relation.LeftStrictJoinable.joinable (h σ hsat)),
    fun h ↦ hnot_join (Relation.RightStrictJoinable.joinable (h σ hsat))⟩

end Counterexamples

end FirstOrder.Language
