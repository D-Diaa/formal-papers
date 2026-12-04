module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import TauCeti.ModelTheory.Term.Substitution
public import PaperLib.Computability.TermRewriting.AbstractModulo
public import PaperLib.Computability.TermRewriting.Positions
public import PaperLib.Computability.TermRewriting.HornTheory
public import PaperLib.Computability.TermRewriting.EGTRS

/-!
# Core Equivalence Theorems and Fundamental Assumptions for EGTRSs

Proves the fundamental equivalence between `EGTRS.EqMod` and oriented-equation rewriting, the
equivalence between `EGTRS.RewMod` and `Relation.RewriteMod EGTRS.EqMod EGTRS.RewRM`, the
sandwich inclusions `EGTRS.RewRM ≤ EGTRS.RewRMPS ≤ EGTRS.RewMod` satisfying
`Relation.FundamentalAssumption`, and a concrete finite separation witness.

All results are proved under standard Lean axioms.

## Main declarations

* `FirstOrder.Language.EGTRS.rewOrientedEq_symm`, `EGTRS.instReflEqMod`, `EGTRS.instSymmEqMod`,
  `EGTRS.instTransEqMod`, `EGTRS.eqMod_equivalence`: symmetry of oriented-equation rewriting and
  equivalence-relation structure of `EGTRS.EqMod`.
* `FirstOrder.Language.EGTRS.eqMod_iff_reflTransGen_rewOrientedEq`: equivalence between `EqMod`
  and `(RewOrientedEq)^*` when `R.eqRel` does not depend on `R.rules`.
* `FirstOrder.Language.EGTRS.rewMod_eq_rewriteMod`, `EGTRS.rewRM_le_rewRMPS`,
  `EGTRS.rewRMPS_le_rewMod`, `EGTRS.fundamentalAssumption_rewRM`,
  `EGTRS.fundamentalAssumption_rewRMPS`: relational decomposition of `RewMod` and sandwich
  inclusions satisfying `Relation.FundamentalAssumption`.
* `FirstOrder.Language.exists_egtrs_petersonStickel_step`: non-vacuity and Peterson--Stickel
  separation witness.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

/-! ### Core equivalence and fundamental-assumption theorems -/

section CoreTheorems

namespace EGTRS

variable {L : Language.{u, v}} {α : Type w}

private def orientedEqClauses (R : EGTRS L α) :
    Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)) :=
  hornClausesR (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel) R.μ
      (RewriteRule.toEGTRS '' R.orientEquations) ∪
    R.theoryEqClauses

private lemma fin2_eq {β : Sort*} (f g : Fin 2 → β)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext fun i ↦ match i with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
    | ⟨_ + 2, h⟩ => absurd h (by omega)

private lemma atom2_eq_args_aux {L' : Language.{u, v}} {γ : Type*} {r₁ r₂ : L'.Relations 2}
    {ts₁ ts₂ : Fin 2 → L'.Term γ}
    (h : (⟨2, r₁, ts₁⟩ : RelAtom L' γ) = ⟨2, r₂, ts₂⟩) : ts₁ = ts₂ := by
  cases h; rfl

private lemma atom2_eq_args {L' : Language.{u, v}} {γ : Type*} {r₁ r₂ : L'.Relations 2}
    {u₁ v₁ u₂ v₂ : L'.Term γ}
    (h : (⟨2, r₁, ![u₁, v₁]⟩ : RelAtom L' γ) = ⟨2, r₂, ![u₂, v₂]⟩) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hargs := atom2_eq_args_aux h
  exact ⟨congrFun hargs 0, congrFun hargs 1⟩

private lemma atom2_eq_rel {L' : Language.{u, v}} {γ : Type*} {r₁ r₂ : L'.Relations 2}
    {ts₁ ts₂ : Fin 2 → L'.Term γ}
    (h : (⟨2, r₁, ts₁⟩ : RelAtom L' γ) = ⟨2, r₂, ts₂⟩) : r₁ = r₂ := by
  cases h; rfl

@[simp]
private lemma atom2_subst {L' : Language.{u, v}} {γ δ : Type*} (r : L'.Relations 2)
    (u v : L'.Term γ) (σ : γ → L'.Term δ) :
    ((⟨2, r, ![u, v]⟩ : RelAtom L' γ).subst σ) = ⟨2, r, ![u.subst σ, v.subst σ]⟩ := by
  simp only [RelAtom.subst_def]
  exact congrArg (RelAtom.mk 2 r) (fin2_eq _ _ rfl rfl)

@[simp]
private lemma atom2_relabel {L' : Language.{u, v}} {γ δ : Type*} (r : L'.Relations 2)
    (u v : L'.Term γ) (g : γ → δ) :
    ((⟨2, r, ![u, v]⟩ : RelAtom L' γ).relabel g) = ⟨2, r, ![u.relabel g, v.relabel g]⟩ := by
  simp only [RelAtom.relabel_def]
  exact congrArg (RelAtom.mk 2 r) (fin2_eq _ _ rfl rfl)

private lemma atom_base_ne_of_arity2 {L : Language.{u, v}} {γ : Type*} {k : ℕ}
    {r₁ : L.Relations k} {r₂ : L.Relations 2}
    {ts₁ : Fin k → (EGTRSLanguage L).Term γ} {ts₂ : Fin 2 → (EGTRSLanguage L).Term γ}
    (hne : ∀ h : k = 2, h ▸ r₁ ≠ r₂)
    (heq : (⟨k, EGTRSRel.base r₁, ts₁⟩ : RelAtom (EGTRSLanguage L) γ) =
      ⟨2, EGTRSRel.base r₂, ts₂⟩) :
    False := by cases heq; exact hne rfl rfl

private lemma step_bin2 {Γ : Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ))}
    {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    {rel : (EGTRSLanguage L).Relations 2} {u v : (EGTRSLanguage L).Term (α ⊕ ℕ)}
    (σ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ))
    (hhead : c.head.subst σ = ⟨2, rel, ![u, v]⟩)
    (hc : c ∈ Γ)
    (hbody : ∀ b ∈ c.body, HornDerives Γ (b.subst σ)) :
    HornDerives Γ ⟨2, rel, ![u, v]⟩ :=
  hhead ▸ HornDerives.step hc σ hbody

@[simp]
private lemma term_subst_var {L' : Language.{u, v}} {γ δ : Type*}
    (σ : γ → L'.Term δ) (x : γ) :
    (Term.var x).subst σ = σ x := rfl

@[simp]
private lemma term_subst_func {L' : Language.{u, v}} {γ δ : Type*}
    (σ : γ → L'.Term δ) {k : ℕ} (f : L'.Functions k) (ts : Fin k → L'.Term γ) :
    (Term.func f ts).subst σ = Term.func f (fun i ↦ (ts i).subst σ) := rfl

@[simp]
private lemma term_relabel_var {L' : Language.{u, v}} {γ δ : Type*}
    (g : γ → δ) (x : γ) :
    (Term.var x : L'.Term γ).relabel g = Term.var (g x) := rfl

@[simp]
private lemma term_relabel_func {L' : Language.{u, v}} {γ δ : Type*}
    (g : γ → δ) {k : ℕ} (f : L'.Functions k) (ts : Fin k → L'.Term γ) :
    (Term.func f ts).relabel g = Term.func f (fun i ↦ (ts i).relabel g) := rfl

private lemma ruleHornClause_relabel_subst {L' : Language.{u, v}}
    (rel : L'.Relations 2) (r : RewriteRule L' α)
    (σ : α ⊕ ℕ → L'.Term (α ⊕ ℕ)) :
    ((ruleHornClause rel r).head.subst σ) =
      ⟨2, rel, ![(r.lhs.relabel Sum.inl).subst σ, (r.rhs.relabel Sum.inl).subst σ]⟩ := by
  simp only [ruleHornClause_def, RewriteRule.toHornClause_def, HornClause.relabel_def,
    RelAtom.relabel_def, RelAtom.subst_def]
  exact congrArg (RelAtom.mk 2 rel) (fin2_eq _ _ rfl rfl)

private lemma propClause_head_subst {L' : Language.{u, v}}
    (rel : L'.Relations 2) {k : ℕ} (f : L'.Functions k) (i : Fin k)
    (σ : α ⊕ ℕ → L'.Term (α ⊕ ℕ)) :
    ((propClause (α := α) rel f i).head.subst σ) =
      ⟨2, rel, ![Term.func f (fun j : Fin k ↦ σ (Sum.inr j.1)),
        Term.func f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i (σ (Sum.inr k)))]⟩ := by
  simp only [propClause_def, rel2Atom_def, fvar_def, atom2_subst, term_subst_func]
  refine congrArg (RelAtom.mk 2 rel) (fin2_eq _ _ rfl (congrArg (Term.func f) ?_))
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma propClause_body_subst {L' : Language.{u, v}}
    (rel : L'.Relations 2) {k : ℕ} (i : Fin k)
    (σ : α ⊕ ℕ → L'.Term (α ⊕ ℕ)) :
    (rel2Atom (α := α) rel (fvar i.1) (fvar k)).subst σ =
      ⟨2, rel, ![σ (Sum.inr i.1), σ (Sum.inr k)]⟩ := by
  simp [rel2Atom_def, fvar_def, atom2_subst]

private lemma func_prop_hornDerives {Γ : Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ))}
    {rel : (EGTRSLanguage L).Relations 2} {μ : ReplacementMap L}
    (hprop : ∀ {k : ℕ} (f : L.Functions k) (i : Fin k), i ∈ μ f → propClause rel f i ∈ Γ)
    {k : ℕ} (f : L.Functions k) (ts : Fin k → (EGTRSLanguage L).Term (α ⊕ ℕ))
    (i : Fin k) (u : (EGTRSLanguage L).Term (α ⊕ ℕ)) (hi : i ∈ μ f)
    (hstep : HornDerives Γ ⟨2, rel, ![ts i, u]⟩) :
    HornDerives Γ ⟨2, rel, ![Term.func f ts, Term.func f (Function.update ts i u)]⟩ := by
  let σ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
    | Sum.inl x => Term.var (Sum.inl x)
    | Sum.inr n => if hn : n < k then ts ⟨n, hn⟩ else u
  have hts : (fun j : Fin k ↦ σ (Sum.inr j.1)) = ts := by
    funext j; simp [σ, j.2]
  have hk : σ (Sum.inr k) = u := by simp [σ]
  refine step_bin2 σ (by rw [propClause_head_subst, hts, hk]) (hprop f i hi) fun b hb ↦ ?_
  simp only [propClause_def, List.mem_singleton] at hb; subst hb
  rw [propClause_body_subst]
  simpa [congrFun hts i, hk] using hstep

end EGTRS

private lemma dependsOnRules_elim {L : Language.{u, v}} {α : Type w} {R : EGTRS L α}
    {k : ℕ} {r : L.Relations k} (h : R.DependsOnRules r) :
    (∃ h2 : k = 2, h2 ▸ r = R.rewRel) ∨
    (∃ h2 : k = 2, h2 ▸ r = R.rewsRel) ∨
    (∃ c ∈ (fun e ↦ e.toHornClause R.eqRel) '' R.equations ∪ R.clauses,
      ∃ (hk : c.head.arity = k), hk ▸ c.head.rel = r ∧
        ∃ b ∈ c.body, R.DependsOnRules b.rel) := by
  cases h with
  | rew => exact Or.inl ⟨rfl, rfl⟩
  | rews => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | clause hc hb hd => exact Or.inr (Or.inr ⟨_, hc, rfl, rfl, _, hb, hd⟩)

namespace EGTRS

variable {L : Language.{u, v}} {α : Type w}

private lemma rewOrientedEq_raw_symm {R : EGTRS L α}
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)} (h : HornDerives (orientedEqClauses R) a) :
    ∀ {u v : (EGTRSLanguage L).Term (α ⊕ ℕ)},
      a = ⟨2, EGTRSRel.base R.rewRel, ![u, v]⟩ →
      HornDerives (orientedEqClauses R) ⟨2, EGTRSRel.base R.rewRel, ![v, u]⟩ := by
  induction h with
  | step hc σ hbody ih =>
    intro u v ha
    rcases hc with (hcR | hcR) | hcEq
    · rcases hcR with hcl | ⟨k, f, i, hi, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl <;>
          exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.2.2.symm
      · rw [propClause_head_subst] at ha
        obtain ⟨hu, hv⟩ := atom2_eq_args ha
        have hsymm := ih (rel2Atom (EGTRSRel.base R.rewRel) (fvar i.1) (fvar k))
          (List.mem_singleton_self _)
          (u := σ (Sum.inr i.1)) (v := σ (Sum.inr k))
          (propClause_body_subst (EGTRSRel.base R.rewRel) i σ)
        rw [← hu, ← hv]
        have hsymm' := func_prop_hornDerives (Γ := orientedEqClauses R)
          (rel := EGTRSRel.base R.rewRel) (μ := R.μ)
          (fun g j hj ↦ Or.inl (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
          f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i (σ (Sum.inr k)))
          i (σ (Sum.inr i.1)) hi
          (by simpa [Function.update_self] using hsymm)
        have hupd_id : Function.update
            (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i (σ (Sum.inr k)))
            i (σ (Sum.inr i.1)) = (fun j : Fin k ↦ σ (Sum.inr j.1)) := by
          funext j; by_cases hj : j = i <;> simp [hj]
        rwa [hupd_id] at hsymm'
    · rcases hcR with ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      rw [ruleHornClause_relabel_subst] at ha
      obtain ⟨hu, hv⟩ := atom2_eq_args ha
      let r' : RewriteRule L α := ⟨r.rhs, r.lhs, r.cond⟩
      refine step_bin2 σ ?_
        (Or.inl (Or.inr ⟨r'.toEGTRS, ⟨r', symm_mem_orientEquations hr, rfl⟩, rfl⟩))
        (fun b hb ↦ hbody b hb)
      rw [ruleHornClause_relabel_subst]
      exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.rewRel))
        (fin2_eq _ _ hv hu)
    · rcases hcEq with (hcE | ⟨_, _, rfl⟩) | ⟨c, hcH, rfl⟩
      · rcases hcE with hcl | ⟨_, _, _, _, rfl⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
          rcases hcl with rfl | rfl | rfl <;>
            exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.1
        · exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.1
      · exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.1
      · exact False.elim (atom_base_ne_of_arity2 (R.clauses_head_ne c hcH).2.1 ha)

/-- One-step oriented-equation rewriting `R.RewOrientedEq` is symmetric. -/
theorem rewOrientedEq_symm (R : EGTRS L α) : Std.Symm R.RewOrientedEq :=
  ⟨fun _ _ h ↦ rewOrientedEq_raw_symm h rfl⟩

/-- `Std.Refl` instance for `EGTRS.EqMod`. -/
instance instReflEqMod (R : EGTRS L α) : Std.Refl R.EqMod :=
  ⟨fun s ↦ step_bin2 (fun _ ↦ s.toEGTRS.relabel Sum.inl)
    (by simp [reflClause_def, rel2Atom_def, fvar_def, atom2_subst])
    (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
    (fun _ hb ↦ nomatch hb)⟩

/-- `Std.Symm` instance for `EGTRS.EqMod`. -/
instance instSymmEqMod (R : EGTRS L α) : Std.Symm R.EqMod :=
  ⟨fun s t hst ↦ by
    let σ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
      | Sum.inr 1 => s.toEGTRS.relabel Sum.inl
      | _ => t.toEGTRS.relabel Sum.inl
    refine step_bin2 σ ?_ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))) fun b hb ↦ ?_
    · simp only [symmClause_def, rel2Atom_def, fvar_def, atom2_subst, σ]
      exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
        (fin2_eq _ _ rfl rfl)
    · simp only [symmClause_def, List.mem_singleton] at hb; subst hb
      have hb' : ((rel2Atom (L' := EGTRSLanguage L) (α := α)
          (EGTRSRel.base R.eqRel) (fvar 1) (fvar 0)).subst σ) =
          ⟨2, EGTRSRel.base R.eqRel, ![s.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ := by
        simp only [rel2Atom_def, fvar_def, atom2_subst, σ]
        exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
          (fin2_eq _ _ rfl rfl)
      rw [hb']
      exact hst⟩

/-- `IsTrans` instance for `EGTRS.EqMod`. -/
instance instTransEqMod (R : EGTRS L α) : IsTrans (L.Term α) R.EqMod :=
  ⟨fun s u t hsu hut ↦ by
    let σ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
      | Sum.inr 0 => s.toEGTRS.relabel Sum.inl
      | Sum.inr 1 => u.toEGTRS.relabel Sum.inl
      | _ => t.toEGTRS.relabel Sum.inl
    refine step_bin2 σ ?_ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))) fun b hb ↦ ?_
    · simp only [transClause_def, rel2Atom_def, fvar_def, atom2_subst, σ]
      exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
        (fin2_eq _ _ rfl rfl)
    · simp only [transClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · have hb' : ((rel2Atom (L' := EGTRSLanguage L) (α := α)
            (EGTRSRel.base R.eqRel) (fvar 0) (fvar 1)).subst σ) =
            ⟨2, EGTRSRel.base R.eqRel,
              ![s.toEGTRS.relabel Sum.inl, u.toEGTRS.relabel Sum.inl]⟩ := by
          simp only [rel2Atom_def, fvar_def, atom2_subst, σ]
          exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
            (fin2_eq _ _ rfl rfl)
        rw [hb']
        exact hsu
      · have hb' : ((rel2Atom (L' := EGTRSLanguage L) (α := α)
            (EGTRSRel.base R.eqRel) (fvar 1) (fvar 2)).subst σ) =
            ⟨2, EGTRSRel.base R.eqRel,
              ![u.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ := by
          simp only [rel2Atom_def, fvar_def, atom2_subst, σ]
          exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
            (fin2_eq _ _ rfl rfl)
        rw [hb']
        exact hut⟩

/-- `R.EqMod` is an equivalence relation on `L.Term α`. -/
theorem eqMod_equivalence (R : EGTRS L α) : Equivalence R.EqMod :=
  ⟨fun s ↦ Std.Refl.refl s, fun h ↦ symm_of R.EqMod h, fun h₁ h₂ ↦ trans_of R.EqMod h₁ h₂⟩

private def retractEGTRS (s₀ : (EGTRSLanguage L).Term α) :
    (α ⊕ ℕ) → (EGTRSLanguage L).Term α
  | Sum.inl x => Term.var x
  | Sum.inr _ => s₀

private lemma relabel_subst_retract (s₀ t : (EGTRSLanguage L).Term α) :
    (t.relabel (Sum.inl : α → α ⊕ ℕ)).subst (retractEGTRS s₀) = t := by
  rw [Term.subst_relabel]; exact Term.subst_var t

private lemma subst_retract_relabel (s₀ u : (EGTRSLanguage L).Term α) :
    (u.relabel (Sum.inl : α → α ⊕ ℕ)).subst
        (fun z ↦ (retractEGTRS s₀ z).relabel (Sum.inl : α → α ⊕ ℕ)) =
      u.relabel (Sum.inl : α → α ⊕ ℕ) := by
  rw [Term.subst_relabel]
  exact (Term.relabel_eq_subst u Sum.inl).symm

private lemma subst_retract_relabel_raw (s₀ : (EGTRSLanguage L).Term α)
    (u : (EGTRSLanguage L).Term (α ⊕ ℕ)) :
    u.subst (fun z ↦ (retractEGTRS s₀ z).relabel (Sum.inl : α → α ⊕ ℕ)) =
      ((u.subst (retractEGTRS s₀)).ofEGTRS.toEGTRS).relabel (Sum.inl : α → α ⊕ ℕ) := by
  have h1 : ∀ t : (EGTRSLanguage L).Term α, t.ofEGTRS.toEGTRS = t := by
    intro t; induction t with
    | var _ => rfl
    | func _ _ ih => simp [ih]
  rw [h1, Term.relabel_subst]

private inductive EqReaches (R : EGTRS L α) : ∀ {k : ℕ}, L.Relations k → Prop
  | eq : EqReaches R R.eqRel
  | clause {c : HornClause L α}
      (hc : c ∈ (fun e ↦ e.toHornClause R.eqRel) '' R.equations ∪ R.clauses)
      (hhead : EqReaches R c.head.rel)
      {b : RelAtom L α} (hb : b ∈ c.body) :
      EqReaches R b.rel

private lemma eqReaches_dependsOnRules {R : EGTRS L α} {k : ℕ} {r : L.Relations k}
    (hr : EqReaches R r) : R.DependsOnRules r → R.DependsOnRules R.eqRel := by
  induction hr with
  | eq => exact id
  | clause hc _ hb ih => exact fun hdep ↦ ih (DependsOnRules.clause hc hb hdep)

private lemma eqReaches_not_dependsOnRules {R : EGTRS L α}
    (hnodep : ¬ R.DependsOnRules R.eqRel) {k : ℕ} {r : L.Relations k}
    (hr : EqReaches R r) : ¬ R.DependsOnRules r :=
  fun hdep ↦ hnodep (eqReaches_dependsOnRules hr hdep)

private lemma not_dependsOnRules_cond_of_eq {R : EGTRS L α}
    (hnodep : ¬ R.DependsOnRules R.eqRel) {e : RewriteRule L α} (he : e ∈ R.equations)
    {b : RelAtom L α} (hb : b ∈ e.cond) : ¬ R.DependsOnRules b.rel :=
  fun hdep ↦ hnodep (DependsOnRules.clause (Or.inl ⟨e, he, rfl⟩) hb hdep)

private lemma raw_eqMod_to_reflTransGen_rewOrientedEq {R : EGTRS L α}
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)} (h : HornDerives R.theoryEqClauses a) :
    (∀ u v : (EGTRSLanguage L).Term (α ⊕ ℕ),
      a = ⟨2, EGTRSRel.base R.eqRel, ![u, v]⟩ →
      Relation.ReflTransGen
        (fun x y ↦ HornDerives (orientedEqClauses R) ⟨2, EGTRSRel.base R.rewRel, ![x, y]⟩)
        u v) ∧
    ((∀ h2 : a.arity = 2, h2 ▸ a.rel ≠ EGTRSRel.base R.eqRel) →
      HornDerives (orientedEqClauses R) a) := by
  induction h with
  | step hc σ hbody ih =>
    rcases hc with (hcE | ⟨_, ⟨e, he, rfl⟩, rfl⟩) | ⟨c, hcH, rfl⟩
    · rcases hcE with hcl | ⟨k, f, i, hi, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl | rfl
        · refine ⟨fun u v ha ↦ ?_, fun hne ↦ absurd rfl (hne rfl)⟩
          simp only [reflClause_def, rel2Atom_def, fvar_def, atom2_subst] at ha
          obtain ⟨hu, hv⟩ := atom2_eq_args ha; rw [← hu, ← hv]
        · refine ⟨fun u v ha ↦ ?_, fun hne ↦ absurd rfl (hne rfl)⟩
          simp only [symmClause_def, rel2Atom_def, fvar_def, atom2_subst] at ha
          obtain ⟨hu, hv⟩ := atom2_eq_args ha
          have hprem := (ih (rel2Atom (EGTRSRel.base R.eqRel) (fvar 1) (fvar 0))
            (List.mem_singleton_self _)).1 (σ (Sum.inr 1)) (σ (Sum.inr 0))
            (by simp [rel2Atom_def, fvar_def, atom2_subst])
          rw [← hu, ← hv]
          have hsymm_rtg : ∀ x y : (EGTRSLanguage L).Term (α ⊕ ℕ),
              Relation.ReflTransGen
                (fun a b ↦ HornDerives (orientedEqClauses R) ⟨2, EGTRSRel.base R.rewRel, ![a, b]⟩)
                x y →
              Relation.ReflTransGen
                (fun a b ↦ HornDerives (orientedEqClauses R) ⟨2, EGTRSRel.base R.rewRel, ![a, b]⟩)
                y x := by
            intro x y hxy
            induction hxy with
            | refl => exact .refl
            | tail _ hs ihp => exact Relation.ReflTransGen.head (rewOrientedEq_raw_symm hs rfl) ihp
          exact hsymm_rtg _ _ hprem
        · refine ⟨fun u v ha ↦ ?_, fun hne ↦ absurd rfl (hne rfl)⟩
          simp only [transClause_def, rel2Atom_def, fvar_def, atom2_subst] at ha
          obtain ⟨hu, hv⟩ := atom2_eq_args ha
          have hp1 := (ih (rel2Atom (EGTRSRel.base R.eqRel) (fvar 0) (fvar 1))
            (by simp [transClause_def])).1 (σ (Sum.inr 0)) (σ (Sum.inr 1))
            (by simp [rel2Atom_def, fvar_def, atom2_subst])
          have hp2 := (ih (rel2Atom (EGTRSRel.base R.eqRel) (fvar 1) (fvar 2))
            (by simp [transClause_def])).1 (σ (Sum.inr 1)) (σ (Sum.inr 2))
            (by simp [rel2Atom_def, fvar_def, atom2_subst])
          rw [← hu, ← hv]; exact hp1.trans hp2
      · refine ⟨fun u v ha ↦ ?_, fun hne ↦ absurd rfl (hne rfl)⟩
        rw [propClause_head_subst] at ha
        obtain ⟨hu, hv⟩ := atom2_eq_args ha
        have hprem := (ih (rel2Atom (EGTRSRel.base R.eqRel) (fvar i.1) (fvar k))
          (List.mem_singleton_self _)).1 (σ (Sum.inr i.1)) (σ (Sum.inr k))
          (propClause_body_subst (EGTRSRel.base R.eqRel) i σ)
        rw [← hu, ← hv]
        have hfunc_rtg : ∀ x y : (EGTRSLanguage L).Term (α ⊕ ℕ),
            Relation.ReflTransGen
              (fun a b ↦ HornDerives (orientedEqClauses R) ⟨2, EGTRSRel.base R.rewRel, ![a, b]⟩)
              x y →
            Relation.ReflTransGen
              (fun a b ↦ HornDerives (orientedEqClauses R) ⟨2, EGTRSRel.base R.rewRel, ![a, b]⟩)
              (Term.func f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i x))
              (Term.func f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i y)) := by
          intro x y hxy
          induction hxy with
          | refl => exact .refl
          | tail _ hs ihp =>
            refine Relation.ReflTransGen.tail ihp ?_
            have hprop := func_prop_hornDerives (Γ := orientedEqClauses R)
              (rel := EGTRSRel.base R.rewRel) (μ := R.μ)
              (fun g j hj ↦ Or.inl (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
              f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i _) i _ hi
              (by simpa [Function.update_self] using hs)
            simpa [Function.update_idem] using hprop
        simpa [Function.update_eq_self_iff.mpr rfl] using hfunc_rtg _ _ hprem
    · refine ⟨fun u v ha ↦ ?_, fun hne ↦ absurd rfl (hne rfl)⟩
      rw [ruleHornClause_relabel_subst] at ha
      obtain ⟨hu, hv⟩ := atom2_eq_args ha
      rw [← hu, ← hv]
      exact Relation.ReflTransGen.single (step_bin2 σ (by rw [ruleHornClause_relabel_subst])
        (Or.inl (Or.inr ⟨e.toEGTRS, ⟨e, (R.mem_orientEquations_iff e).mpr (Or.inl he), rfl⟩, rfl⟩))
        fun b hb ↦ HornDerives.mono Set.subset_union_right (hbody b hb))
    · refine ⟨fun _ _ ha ↦ False.elim (atom_base_ne_of_arity2 (R.clauses_head_ne c hcH).1 ha),
        fun _ ↦ HornDerives.mono Set.subset_union_right
          (HornDerives.step (Or.inr ⟨c, hcH, rfl⟩) σ hbody)⟩

private lemma raw_rewOrientedEq_to_eqMod {R : EGTRS L α}
    (hnodep : ¬ R.DependsOnRules R.eqRel)
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)} (h : HornDerives (orientedEqClauses R) a) :
    (∀ u v : (EGTRSLanguage L).Term (α ⊕ ℕ),
      a = ⟨2, EGTRSRel.base R.rewRel, ![u, v]⟩ →
      HornDerives R.theoryEqClauses ⟨2, EGTRSRel.base R.eqRel, ![u, v]⟩) ∧
    (∀ {k : ℕ} {r : L.Relations k} {ts : Fin k → (EGTRSLanguage L).Term (α ⊕ ℕ)},
      a = ⟨k, EGTRSRel.base r, ts⟩ → EqReaches R r → HornDerives R.theoryEqClauses a) := by
  induction h with
  | step hc σ hbody ih =>
    rcases hc with (hcR | ⟨_, ⟨r, hr, rfl⟩, rfl⟩) | hcEq
    · rcases hcR with hcl | ⟨k, f, i, hi, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl <;>
          · refine ⟨fun _ _ ha ↦ ?_, fun ha hreach ↦ ?_⟩
            · exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.2.2.symm
            · cases ha
              exact absurd DependsOnRules.rews (eqReaches_not_dependsOnRules hnodep hreach)
      · refine ⟨fun u v ha ↦ ?_, fun ha hreach ↦ ?_⟩
        · rw [propClause_head_subst] at ha
          obtain ⟨hu, hv⟩ := atom2_eq_args ha
          have hprem := (ih (rel2Atom (EGTRSRel.base R.rewRel) (fvar i.1) (fvar k))
            (List.mem_singleton_self _)).1 (σ (Sum.inr i.1)) (σ (Sum.inr k))
            (propClause_body_subst (EGTRSRel.base R.rewRel) i σ)
          rw [← hu, ← hv]
          exact func_prop_hornDerives (fun g j hj ↦ Or.inl (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
            f (fun j : Fin k ↦ σ (Sum.inr j.1)) i (σ (Sum.inr k)) hi hprem
        · rw [propClause_head_subst] at ha
          cases ha
          exact absurd DependsOnRules.rew (eqReaches_not_dependsOnRules hnodep hreach)
    · refine ⟨fun u v ha ↦ ?_, fun ha hreach ↦ ?_⟩
      · rw [ruleHornClause_relabel_subst] at ha
        obtain ⟨hu, hv⟩ := atom2_eq_args ha
        have hbody' : ∀ b ∈ (ruleHornClause (EGTRSRel.base R.eqRel) r.toEGTRS).body,
            HornDerives R.theoryEqClauses (b.subst σ) := by
          intro b hb
          simp only [ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toEGTRS_def,
            HornClause.relabel_def, RelAtom.relabel_def, List.mem_map] at hb
          rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
          have hb_mem : (b₀.toEGTRS.relabel Sum.inl) ∈
              (ruleHornClause (EGTRSRel.base R.rewRel) r.toEGTRS).body :=
            List.mem_map.mpr ⟨b₀.toEGTRS, List.mem_map.mpr ⟨b₀, hb₀, rfl⟩, rfl⟩
          have hreach_b : EqReaches R b₀.rel := by
            rcases (R.mem_orientEquations_iff r).mp hr with he | he
            · exact EqReaches.clause (Or.inl ⟨r, he, rfl⟩) EqReaches.eq hb₀
            · exact EqReaches.clause (Or.inl ⟨⟨r.rhs, r.lhs, r.cond⟩, he, rfl⟩) EqReaches.eq hb₀
          exact (ih _ hb_mem).2 rfl hreach_b
        rcases (R.mem_orientEquations_iff r).mp hr with he | he
        · refine step_bin2 σ ?_ (Or.inl (Or.inr ⟨r.toEGTRS, ⟨r, he, rfl⟩, rfl⟩)) hbody'
          rw [ruleHornClause_relabel_subst]
          exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
            (fin2_eq _ _ hu hv)
        · let e : RewriteRule L α := ⟨r.rhs, r.lhs, r.cond⟩
          have heq_vu : HornDerives R.theoryEqClauses ⟨2, EGTRSRel.base R.eqRel, ![v, u]⟩ := by
            refine step_bin2 σ ?_ (Or.inl (Or.inr ⟨e.toEGTRS, ⟨e, he, rfl⟩, rfl⟩))
              (fun b hb ↦ hbody' b hb)
            rw [ruleHornClause_relabel_subst]
            exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
              (fin2_eq _ _ hv hu)
          let σs : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun | Sum.inr 0 => u | _ => v
          refine step_bin2 σs ?_ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))) fun b hb ↦ ?_
          · simp only [symmClause_def, rel2Atom_def, fvar_def, atom2_subst, σs]
            exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
              (fin2_eq _ _ rfl rfl)
          · simp only [symmClause_def, List.mem_singleton] at hb; subst hb
            have hb' : ((rel2Atom (L' := EGTRSLanguage L) (α := α)
                (EGTRSRel.base R.eqRel) (fvar 1) (fvar 0)).subst σs) =
                ⟨2, EGTRSRel.base R.eqRel, ![v, u]⟩ := by
              simp only [rel2Atom_def, fvar_def, atom2_subst, σs]
              exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
                (fin2_eq _ _ rfl rfl)
            rw [hb']
            exact heq_vu
      · rw [ruleHornClause_relabel_subst] at ha
        cases ha
        exact absurd DependsOnRules.rew (eqReaches_not_dependsOnRules hnodep hreach)
    · refine ⟨fun u v ha ↦ ?_, fun ha hreach ↦ ?_⟩
      · exfalso
        rcases hcEq with (hcE | ⟨_, _, rfl⟩) | ⟨c, hcH, rfl⟩
        · rcases hcE with hcl | ⟨_, _, _, _, rfl⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
            rcases hcl with rfl | rfl | rfl <;>
              exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.1
          · exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.1
        · exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.1
        · exact atom_base_ne_of_arity2 (R.clauses_head_ne c hcH).2.1 ha
      · refine HornDerives.step hcEq σ fun b hb ↦ ?_
        rcases hcEq with (hcE | ⟨_, ⟨e, he, rfl⟩, rfl⟩) | ⟨c₀, hcH, rfl⟩
        · rcases hcE with hcl | ⟨_, _, _, _, rfl⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
            rcases hcl with rfl | rfl | rfl
            · simp [reflClause_def] at hb
            · simp only [symmClause_def, List.mem_singleton] at hb; subst hb
              exact (ih _ (List.mem_singleton_self _)).2 rfl EqReaches.eq
            · simp only [transClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact (ih _ (by simp [transClause_def])).2 rfl EqReaches.eq
              · exact (ih _ (by simp [transClause_def])).2 rfl EqReaches.eq
          · simp only [propClause_def, List.mem_singleton] at hb; subst hb
            exact (ih _ (List.mem_singleton_self _)).2 rfl EqReaches.eq
        · simp only [ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toEGTRS_def,
            HornClause.relabel_def, RelAtom.relabel_def, List.mem_map] at hb
          rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
          exact (ih _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨b₀, hb₀, rfl⟩, rfl⟩)).2 rfl
            (EqReaches.clause (Or.inl ⟨e, he, rfl⟩) EqReaches.eq hb₀)
        · simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
            RelAtom.relabel_def] at ha
          cases ha
          simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
            RelAtom.relabel_def, List.mem_map] at hb
          rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
          exact (ih _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨b₀, hb₀, rfl⟩, rfl⟩)).2 rfl
            (EqReaches.clause (Or.inr hcH) hreach hb₀)

/-- When `R.eqRel` does not depend on `R.rules`, equational equivalence `R.EqMod` coincides with
the reflexive-transitive closure of oriented-equation rewriting `R.RewOrientedEq`. -/
theorem eqMod_iff_reflTransGen_rewOrientedEq (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) (s t : L.Term α) :
    R.EqMod s t ↔ Relation.ReflTransGen R.RewOrientedEq s t := by
  constructor
  · intro h
    have hraw := (raw_eqMod_to_reflTransGen_rewOrientedEq h).1
      (s.toEGTRS.relabel Sum.inl) (t.toEGTRS.relabel Sum.inl) rfl
    have hmapped : ∀ u v : (EGTRSLanguage L).Term (α ⊕ ℕ),
        Relation.ReflTransGen
          (fun x y ↦ HornDerives (orientedEqClauses R) ⟨2, EGTRSRel.base R.rewRel, ![x, y]⟩)
          u v →
        Relation.ReflTransGen R.RewOrientedEq
          ((u.subst (retractEGTRS s.toEGTRS)).ofEGTRS)
          ((v.subst (retractEGTRS s.toEGTRS)).ofEGTRS) := by
      intro u v huv
      induction huv with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        have hsub := HornDerives.subst hstep
          (fun z ↦ (retractEGTRS s.toEGTRS z).relabel Sum.inl)
        rwa [atom2_subst, subst_retract_relabel_raw, subst_retract_relabel_raw] at hsub
    have hst := hmapped _ _ hraw
    rwa [relabel_subst_retract, Term.ofEGTRS_toEGTRS, relabel_subst_retract,
      Term.ofEGTRS_toEGTRS] at hst
  · intro h
    induction h with
    | refl => exact Std.Refl.refl s
    | tail _ hstep ih =>
      exact trans_of R.EqMod ih ((raw_rewOrientedEq_to_eqMod hnodep hstep).1 _ _ rfl)

private lemma relToRM_cases {R : EGTRS L α} :
    ∀ {k : ℕ} (r : L.Relations k),
      (∃ h : k = 2, h ▸ R.relToRM r = EGTRSRel.base R.eqRel) ∨
        (∃ h : k = 2, h ▸ R.relToRM r = EGTRSRel.rewMod) ∨
        (∃ h : k = 2, h ▸ R.relToRM r = EGTRSRel.rewsMod) ∨
        R.relToRM r = EGTRSRel.rmCopy r
  | 0, _ => Or.inr (Or.inr (Or.inr rfl))
  | 1, _ => Or.inr (Or.inr (Or.inr rfl))
  | 2, r => by
    classical
    by_cases h1 : r = R.eqRel
    · refine Or.inl ⟨rfl, ?_⟩; rw [h1, relToRM_eqRel]
    · by_cases h2 : r = R.rewRel
      · refine Or.inr (Or.inl ⟨rfl, ?_⟩); rw [h2, relToRM_rewRel]
      · by_cases h3 : r = R.rewsRel
        · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)); rw [h3, relToRM_rewsRel]
        · refine Or.inr (Or.inr (Or.inr ?_))
          rw [relToRM_def]; change (if r = R.eqRel then EGTRSRel.base r
            else if r = R.rewRel then EGTRSRel.rewMod
            else if r = R.rewsRel then EGTRSRel.rewsMod else EGTRSRel.rmCopy r) = _
          simp only [h1, ↓reduceIte, h2, h3]
  | _ + 3, _ => Or.inr (Or.inr (Or.inr rfl))

private lemma head_toRM_eq_rmCopy_of_clauses {R : EGTRS L α} {c₀ : HornClause L α}
    (hcH : c₀ ∈ R.clauses) (σ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ))
    {rel_head : (EGTRSLanguage L).Relations 2}
    {ts : Fin 2 → (EGTRSLanguage L).Term (α ⊕ ℕ)}
    (ha : ((c₀.toRM R).relabel Sum.inl).head.subst σ = ⟨2, rel_head, ts⟩) :
    ∃ r : L.Relations 2, rel_head = EGTRSRel.rmCopy r := by
  have hne := R.clauses_head_ne c₀ hcH
  rcases c₀ with ⟨⟨k, r₀, args⟩, body⟩
  dsimp at hne
  simp only [HornClause.toRM_def, RelAtom.toRM_def, HornClause.relabel_def,
    RelAtom.relabel_def, RelAtom.subst_def] at ha
  cases ha
  classical
  have hrm : R.relToRM r₀ = EGTRSRel.rmCopy r₀ := by
    change (if r₀ = R.eqRel then EGTRSRel.base r₀
      else if r₀ = R.rewRel then EGTRSRel.rewMod
      else if r₀ = R.rewsRel then EGTRSRel.rewsMod else EGTRSRel.rmCopy r₀) = EGTRSRel.rmCopy r₀
    simp only [hne.1 rfl, ↓reduceIte, hne.2.1 rfl, hne.2.2 rfl]
  exact ⟨r₀, hrm⟩

private lemma relToRM_ne_base_of_clauses {R : EGTRS L α} {c₀ : HornClause L α}
    (hcH : c₀ ∈ R.clauses) (r : L.Relations c₀.head.arity) :
    R.relToRM c₀.head.rel ≠ EGTRSRel.base r := by
  have hne := R.clauses_head_ne c₀ hcH
  rcases c₀ with ⟨⟨k, rel₀, args⟩, body⟩
  dsimp at hne r ⊢
  match k, rel₀, r, hne with
  | 0, _, _, _ => intro h; cases h
  | 1, _, _, _ => intro h; cases h
  | 2, rel₀, r, hne =>
    classical
    change (if rel₀ = R.eqRel then EGTRSRel.base rel₀
      else if rel₀ = R.rewRel then EGTRSRel.rewMod
      else if rel₀ = R.rewsRel then EGTRSRel.rewsMod else EGTRSRel.rmCopy rel₀) ≠
      EGTRSRel.base r
    simp only [hne.1 rfl, ↓reduceIte, hne.2.1 rfl, hne.2.2 rfl]
    intro h; cases h
  | _ + 3, _, _, _ => intro h; cases h

private lemma refl_comp_head_ne {r₁ r₂ rel : (EGTRSLanguage L).Relations 2}
    (h1 : r₁ ≠ rel)
    {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)} (hc : c ∈ ({reflClause r₁, compClause r₂ r₁} :
      Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ))))
    (σ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ))
    {ts : Fin 2 → (EGTRSLanguage L).Term (α ⊕ ℕ)}
    (ha : c.head.subst σ = ⟨2, rel, ts⟩) : False := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl
  · simp only [reflClause_def, rel2Atom_def, fvar_def, atom2_subst] at ha
    exact h1 (atom2_eq_rel ha)
  · simp only [compClause_def, rel2Atom_def, fvar_def, atom2_subst] at ha
    exact h1 (atom2_eq_rel ha)

private lemma mem_cr_eq {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    (h : c ∈ hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations)) :
    c ∈ R.crTheoryClauses :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))

private lemma mem_cr_r {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    (h : c ∈ hornClausesR (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel) R.μ
      ((fun r ↦ r.toRM R) '' R.rules)) : c ∈ R.crTheoryClauses :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

private lemma mem_cr_rm {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    (h : c ∈ hornClausesRM (EGTRSRel.base R.eqRel) EGTRSRel.rewPS EGTRSRel.rewsPS R.μ
      ((fun r ↦ r.toRM R) '' R.rules)) : c ∈ R.crTheoryClauses :=
  Or.inl (Or.inl (Or.inl (Or.inr h)))

private lemma mem_cr_rmod {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    (h : c ∈ hornClausesRMod (EGTRSRel.base R.eqRel) (EGTRSRel.base R.rewRel) EGTRSRel.rewMod
      EGTRSRel.rewsMod R.μ ((fun r ↦ r.toRM R) '' R.rules)) : c ∈ R.crTheoryClauses :=
  Or.inl (Or.inl (Or.inr h))

private lemma mem_tmod_eq {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    (h : c ∈ hornClausesEq (EGTRSRel.base R.eqRel) R.μ (RewriteRule.toEGTRS '' R.equations)) :
    c ∈ R.theoryModClauses :=
  Or.inl (Or.inl (Or.inl (Or.inl h)))

private lemma mem_tmod_rmod {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    (h : c ∈ hornClausesRMod (EGTRSRel.base R.eqRel) (EGTRSRel.base R.rewRel) EGTRSRel.rewMod
      EGTRSRel.rewsMod R.μ ((fun r ↦ r.toRM R) '' R.rules)) : c ∈ R.theoryModClauses :=
  Or.inl (Or.inl (Or.inl (Or.inr h)))

private lemma mem_tmod_rews {R : EGTRS L α} {c : HornClause (EGTRSLanguage L) (α ⊕ ℕ)}
    (h : c ∈ ({reflClause (EGTRSRel.base R.rewsRel),
      compClause (EGTRSRel.base R.rewRel) (EGTRSRel.base R.rewsRel)} :
      Set (HornClause (EGTRSLanguage L) (α ⊕ ℕ)))) : c ∈ R.theoryModClauses :=
  Or.inl (Or.inl (Or.inr h))

private def EqDepPred (R : EGTRS L α) : ∀ {k : ℕ}, EGTRSRel L k → Prop
  | _, EGTRSRel.base r => ¬ R.DependsOnRules r
  | _, _ => False

private lemma eqDepPred_not_base {R : EGTRS L α} {k : ℕ} {rel : EGTRSRel L k}
    (hbase : ∀ r : L.Relations k, rel ≠ EGTRSRel.base r) (h : EqDepPred R rel) : False := by
  cases rel with
  | base r => exact hbase r rfl
  | psCopy _ => exact h
  | rmCopy _ => exact h
  | rewPS => exact h
  | rewsPS => exact h
  | rewMod => exact h
  | rewsMod => exact h
  | innerRew => exact h

private lemma theoryEq_subset_theoryMod (R : EGTRS L α) :
    R.theoryEqClauses ⊆ R.theoryModClauses := by
  intro c hc
  rw [theoryEqClauses_def] at hc
  rcases hc with hc | hc
  · exact mem_tmod_eq hc
  · exact Or.inl (Or.inr hc)

private lemma theoryMod_subset_crTheory (R : EGTRS L α) :
    R.theoryModClauses ⊆ R.crTheoryClauses := by
  intro c hc
  rw [theoryModClauses_def] at hc
  rcases hc with (((hc | hc) | hc) | hc) | hc
  · exact mem_cr_eq hc
  · exact mem_cr_rmod hc
  · exact mem_cr_r (Or.inl (Or.inl hc))
  · exact Or.inl (Or.inr hc)
  · exact Or.inr hc

private lemma eqDepPred_closed_cr {R : EGTRS L α} :
    ∀ c ∈ R.crTheoryClauses, EqDepPred R c.head.rel →
      c ∈ R.theoryEqClauses ∧ ∀ b ∈ c.body, EqDepPred R b.rel := by
  intro c hc hhead
  rcases hc with ((((hcEq | hcR) | hcRM) | hcRMod) | ⟨c₀, hcH, rfl⟩) | ⟨c₀, hcH, rfl⟩
  · refine ⟨Or.inl hcEq, ?_⟩
    rcases hcEq with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨e, he, rfl⟩, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
      rcases hcl with rfl | rfl | rfl <;> intro b hb
      · simp only [reflClause_def, List.not_mem_nil] at hb
      · simp only [symmClause_def, List.mem_singleton] at hb; subst hb; exact hhead
      · simp only [transClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> exact hhead
    · intro b hb; simp only [propClause_def, List.mem_singleton] at hb; subst hb; exact hhead
    · intro b hb
      simp only [ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toEGTRS_def,
        HornClause.relabel_def, RelAtom.relabel_def, List.mem_map] at hb
      rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
      exact not_dependsOnRules_cond_of_eq hhead he hb₀
  · exfalso; rcases hcR with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
      rcases hcl with rfl | rfl <;> exact hhead DependsOnRules.rews
    · exact hhead DependsOnRules.rew
    · exact hhead DependsOnRules.rew
  · exfalso; rcases hcRM with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
      rcases hcl with rfl | rfl <;> exact hhead
    · exact hhead
    · exact hhead
  · exfalso; rcases hcRMod with ((hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
      rcases hcl with rfl | rfl <;> exact hhead
    · exact hhead DependsOnRules.rew
    · exact hhead DependsOnRules.rew
    · exact hhead
  · refine ⟨Or.inr ⟨c₀, hcH, rfl⟩, fun b hb ↦ ?_⟩
    simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
      RelAtom.relabel_def, List.mem_map] at hb
    rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
    exact fun hdep ↦ hhead (DependsOnRules.clause (Or.inr hcH) hb₀ hdep)
  · exact False.elim (eqDepPred_not_base (relToRM_ne_base_of_clauses hcH) hhead)

private lemma rewMod_cr_iff_theoryMod (R : EGTRS L α)
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)} {ha2 : a.arity = 2}
    (ha : ha2 ▸ a.rel = EGTRSRel.rewMod) :
    HornDerives R.crTheoryClauses a ↔ HornDerives R.theoryModClauses a := by
  let P : ∀ {k : ℕ}, EGTRSRel L k → Prop := fun r ↦ match r with
    | EGTRSRel.rewMod => True
    | EGTRSRel.rewsMod => True
    | EGTRSRel.base _ => True
    | EGTRSRel.rmCopy _ => True
    | _ => False
  have hrm : ∀ {k : ℕ} (r : L.Relations k), P (R.relToRM r) := fun r ↦ by
    rcases relToRM_cases (R := R) r with ⟨hk, h⟩ | ⟨hk, h⟩ | ⟨hk, h⟩ | h
    · subst hk; dsimp at h; rw [h]; trivial
    · subst hk; dsimp at h; rw [h]; trivial
    · subst hk; dsimp at h; rw [h]; trivial
    · rw [h]; trivial
  have hclosed : ∀ c ∈ R.crTheoryClauses, P c.head.rel →
      c ∈ R.theoryModClauses ∧ ∀ b ∈ c.body, P b.rel := by
    intro c hc hhead
    rcases hc with ((((hcEq | hcR) | hcRM) | hcRMod) | ⟨c₀, hcH, rfl⟩) | ⟨c₀, hcH, rfl⟩
    · refine ⟨mem_tmod_eq hcEq, ?_⟩
      rcases hcEq with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, ⟨_, _, rfl⟩, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl | rfl <;> intro b hb
        · simp only [reflClause_def, List.not_mem_nil] at hb
        · simp only [symmClause_def, List.mem_singleton] at hb; subst hb; trivial
        · simp only [transClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> trivial
      · intro b hb; simp only [propClause_def, List.mem_singleton] at hb; subst hb; trivial
      · intro b hb
        simp only [ruleHornClause_def, RewriteRule.toHornClause_def, RewriteRule.toEGTRS_def,
          HornClause.relabel_def, RelAtom.relabel_def, List.mem_map] at hb
        rcases hb with ⟨_, ⟨_, _, rfl⟩, rfl⟩; trivial
    · rcases hcR with (hcl | ⟨k, f, i, hi, rfl⟩) | ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl
        · exact ⟨mem_tmod_rews (Or.inl rfl), fun b hb ↦ by
            simp only [reflClause_def, List.not_mem_nil] at hb⟩
        · refine ⟨mem_tmod_rews (Or.inr rfl), fun b hb ↦ ?_⟩
          simp only [compClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> trivial
      · refine ⟨mem_tmod_rmod (Or.inl (Or.inl (Or.inr ⟨k, f, i, hi, rfl⟩))), fun b hb ↦ ?_⟩
        simp only [propClause_def, List.mem_singleton] at hb; subst hb; trivial
      · refine ⟨mem_tmod_rmod (Or.inl (Or.inr ⟨r.toRM R, ⟨r, hr, rfl⟩, rfl⟩)), fun b hb ↦ ?_⟩
        simp only [ruleHornClause_def, RewriteRule.toHornClause_def, HornClause.relabel_def,
          RelAtom.relabel_def, List.mem_map] at hb
        rcases hb with ⟨b₀, hb₀, rfl⟩
        simp only [RewriteRule.toRM_def, List.mem_map] at hb₀
        rcases hb₀ with ⟨a₀, _, rfl⟩
        exact hrm a₀.rel
    · exfalso; rcases hcRM with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl <;> simp [reflClause_def, compClause_def, rel2Atom_def,
          P] at hhead
      · simp [propClause_def, rel2Atom_def, P] at hhead
      · simp [ruleRlEqClause_def, rel2Atom_def, P] at hhead
    · refine ⟨mem_tmod_rmod hcRMod, ?_⟩
      rcases hcRMod with ((hcl | ⟨_, _, _, _, rfl⟩) | ⟨r', hr', rfl⟩) | rfl
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl
        · exact fun b hb ↦ by simp only [reflClause_def, List.not_mem_nil] at hb
        · intro b hb
          simp only [compClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> trivial
      · intro b hb; simp only [propClause_def, List.mem_singleton] at hb; subst hb; trivial
      · intro b hb
        obtain ⟨r, _, rfl⟩ := hr'
        simp only [ruleHornClause_def, RewriteRule.toHornClause_def, HornClause.relabel_def,
          RelAtom.relabel_def, List.mem_map] at hb
        rcases hb with ⟨b₀, hb₀, rfl⟩
        simp only [RewriteRule.toRM_def, List.mem_map] at hb₀
        rcases hb₀ with ⟨a₀, _, rfl⟩
        exact hrm a₀.rel
      · intro b hb
        simp only [rewModEqClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> trivial
    · refine ⟨Or.inl (Or.inr ⟨c₀, hcH, rfl⟩), fun b hb ↦ ?_⟩
      simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
        RelAtom.relabel_def, List.mem_map] at hb
      rcases hb with ⟨_, ⟨_, _, rfl⟩, rfl⟩; trivial
    · refine ⟨Or.inr ⟨c₀, hcH, rfl⟩, fun b hb ↦ ?_⟩
      simp only [HornClause.toRM_def, HornClause.relabel_def, RelAtom.relabel_def,
        List.mem_map] at hb
      rcases hb with ⟨_, ⟨b₀, _, rfl⟩, rfl⟩; exact hrm b₀.rel
  have hpa : P a.rel := by
    cases a with
    | mk k rel args =>
      dsimp at ha2; subst ha2; dsimp at ha; rw [ha]; trivial
  exact hornDerives_iff_of_rel_closed P (theoryMod_subset_crTheory R) hclosed hpa

private lemma raw_rewMod_cr_unpack {R : EGTRS L α}
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)} (h : HornDerives R.crTheoryClauses a) :
    ∀ u v : (EGTRSLanguage L).Term (α ⊕ ℕ),
      a = ⟨2, EGTRSRel.rewMod, ![u, v]⟩ →
      ∃ u' v' : (EGTRSLanguage L).Term (α ⊕ ℕ),
        HornDerives R.crTheoryClauses ⟨2, EGTRSRel.base R.eqRel, ![u, u']⟩ ∧
        HornDerives R.crTheoryClauses ⟨2, EGTRSRel.base R.rewRel, ![u', v']⟩ ∧
        HornDerives R.crTheoryClauses ⟨2, EGTRSRel.base R.eqRel, ![v', v]⟩ := by
  cases h with
  | step hc σ hbody =>
    intro u v ha
    rcases hc with ((((hcEq | hcR) | hcRM) | hcRMod) | ⟨c₀, hcH, rfl⟩) | ⟨c₀, hcH, rfl⟩
    · exfalso; rcases hcEq with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl | rfl <;>
          exact absurd (atom2_eq_rel ha) (by simp [reflClause_def, symmClause_def, transClause_def,
            rel2Atom_def])
      · exact absurd (atom2_eq_rel ha) (by simp [propClause_def, rel2Atom_def])
      · exact absurd (atom2_eq_rel ha) (by simp [ruleHornClause_def, RewriteRule.toHornClause_def])
    · exfalso; rcases hcR with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
      · exact refl_comp_head_ne (fun h ↦ by cases h) hcl σ ha
      · exact absurd (atom2_eq_rel ha) (by simp [propClause_def, rel2Atom_def])
      · exact absurd (atom2_eq_rel ha) (by simp [ruleHornClause_def, RewriteRule.toHornClause_def])
    · exfalso; rcases hcRM with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
      · exact refl_comp_head_ne (fun h ↦ by cases h) hcl σ ha
      · exact absurd (atom2_eq_rel ha) (by simp [propClause_def, rel2Atom_def])
      · exact absurd (atom2_eq_rel ha) (by simp [ruleRlEqClause_def, rel2Atom_def])
    · rcases hcRMod with ((hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl
      · exact False.elim (refl_comp_head_ne (fun h ↦ by cases h) hcl σ ha)
      · exact absurd (atom2_eq_rel ha) (by simp [propClause_def, rel2Atom_def])
      · exact absurd (atom2_eq_rel ha) (by simp [ruleHornClause_def, RewriteRule.toHornClause_def])
      · simp only [rewModEqClause_def, rel2Atom_def, fvar_def, atom2_subst] at ha
        obtain ⟨hu, hv⟩ := atom2_eq_args ha
        refine ⟨σ (Sum.inr 1), σ (Sum.inr 2), ?_, ?_, ?_⟩
        · have hb0 := hbody (rel2Atom (EGTRSRel.base R.eqRel) (fvar 0) (fvar 1))
            (by simp [rewModEqClause_def])
          simp only [rel2Atom_def, fvar_def, atom2_subst, hu] at hb0
          exact hb0
        · have hb1 := hbody (rel2Atom (EGTRSRel.base R.rewRel) (fvar 1) (fvar 2))
            (by simp [rewModEqClause_def])
          simp only [rel2Atom_def, fvar_def, atom2_subst] at hb1
          exact hb1
        · have hb2 := hbody (rel2Atom (EGTRSRel.base R.eqRel) (fvar 2) (fvar 3))
            (by simp [rewModEqClause_def])
          simp only [rel2Atom_def, fvar_def, atom2_subst, hv] at hb2
          exact hb2
    · exfalso; cases c₀ with | mk head _ => cases head with | mk k rel args =>
        simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
          RelAtom.relabel_def, RelAtom.subst_def] at ha
        cases ha
    · obtain ⟨_, h⟩ := head_toRM_eq_rmCopy_of_clauses hcH σ ha; cases h

private lemma mk_rewMod_cr {R : EGTRS L α}
    {u u' v' v : (EGTRSLanguage L).Term (α ⊕ ℕ)}
    (h1 : HornDerives R.crTheoryClauses ⟨2, EGTRSRel.base R.eqRel, ![u, u']⟩)
    (h2 : HornDerives R.crTheoryClauses ⟨2, EGTRSRel.base R.rewRel, ![u', v']⟩)
    (h3 : HornDerives R.crTheoryClauses ⟨2, EGTRSRel.base R.eqRel, ![v', v]⟩) :
    HornDerives R.crTheoryClauses ⟨2, EGTRSRel.rewMod, ![u, v]⟩ := by
  let σ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
    | Sum.inr 0 => u | Sum.inr 1 => u' | Sum.inr 2 => v' | _ => v
  refine step_bin2 σ ?_ (mem_cr_rmod (Or.inr rfl)) fun b hb ↦ ?_
  · simp only [rewModEqClause_def, rel2Atom_def, fvar_def, atom2_subst, σ]
    exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 EGTRSRel.rewMod)
      (fin2_eq _ _ rfl rfl)
  · simp only [rewModEqClause_def, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · have hb' : ((rel2Atom (L' := EGTRSLanguage L) (α := α)
          (EGTRSRel.base R.eqRel) (fvar 0) (fvar 1)).subst σ) =
          ⟨2, EGTRSRel.base R.eqRel, ![u, u']⟩ := by
        simp only [rel2Atom_def, fvar_def, atom2_subst, σ]
        exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
          (fin2_eq _ _ rfl rfl)
      rw [hb']; exact h1
    · have hb' : ((rel2Atom (L' := EGTRSLanguage L) (α := α)
          (EGTRSRel.base R.rewRel) (fvar 1) (fvar 2)).subst σ) =
          ⟨2, EGTRSRel.base R.rewRel, ![u', v']⟩ := by
        simp only [rel2Atom_def, fvar_def, atom2_subst, σ]
        exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.rewRel))
          (fin2_eq _ _ rfl rfl)
      rw [hb']; exact h2
    · have hb' : ((rel2Atom (L' := EGTRSLanguage L) (α := α)
          (EGTRSRel.base R.eqRel) (fvar 2) (fvar 3)).subst σ) =
          ⟨2, EGTRSRel.base R.eqRel, ![v', v]⟩ := by
        simp only [rel2Atom_def, fvar_def, atom2_subst, σ]
        exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
          (fin2_eq _ _ rfl rfl)
      rw [hb']; exact h3

/-- When `R.eqRel` does not depend on `R.rules`, rewriting modulo `R.RewMod` coincides with
`Relation.RewriteMod R.EqMod R.RewRM` (`=_E ∘ →_{ℛ^{RM}} ∘ =_E`). -/
theorem rewMod_eq_rewriteMod (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) :
    R.RewMod = Relation.RewriteMod R.EqMod R.RewRM := by
  funext s t; apply propext; rw [Relation.rewriteMod_iff]
  have hsubEq : R.theoryEqClauses ⊆ R.crTheoryClauses :=
    (theoryEq_subset_theoryMod R).trans (theoryMod_subset_crTheory R)
  constructor
  · intro h
    obtain ⟨u', v', hu', huv', hv'⟩ :=
      raw_rewMod_cr_unpack ((rewMod_cr_iff_theoryMod R (ha2 := rfl) rfl).mpr h)
        (s.toEGTRS.relabel Sum.inl) (t.toEGTRS.relabel Sum.inl) rfl
    let τ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) :=
      fun z ↦ (retractEGTRS s.toEGTRS z).relabel Sum.inl
    let s' : L.Term α := (u'.subst (retractEGTRS s.toEGTRS)).ofEGTRS
    let t' : L.Term α := (v'.subst (retractEGTRS s.toEGTRS)).ofEGTRS
    have hu_sub : HornDerives R.crTheoryClauses
        ⟨2, EGTRSRel.base R.eqRel,
          ![s.toEGTRS.relabel Sum.inl, s'.toEGTRS.relabel Sum.inl]⟩ := by
      have hsub := HornDerives.subst hu' τ
      rwa [atom2_subst, subst_retract_relabel, subst_retract_relabel_raw] at hsub
    have huv_sub : HornDerives R.crTheoryClauses
        ⟨2, EGTRSRel.base R.rewRel,
          ![s'.toEGTRS.relabel Sum.inl, t'.toEGTRS.relabel Sum.inl]⟩ := by
      have hsub := HornDerives.subst huv' τ
      rwa [atom2_subst, subst_retract_relabel_raw, subst_retract_relabel_raw] at hsub
    have hv_sub : HornDerives R.crTheoryClauses
        ⟨2, EGTRSRel.base R.eqRel,
          ![t'.toEGTRS.relabel Sum.inl, t.toEGTRS.relabel Sum.inl]⟩ := by
      have hsub := HornDerives.subst hv' τ
      rwa [atom2_subst, subst_retract_relabel_raw, subst_retract_relabel] at hsub
    exact ⟨s', t',
      (hornDerives_iff_of_rel_closed (EqDepPred R) hsubEq eqDepPred_closed_cr hnodep).mp hu_sub,
      huv_sub,
      (hornDerives_iff_of_rel_closed (EqDepPred R) hsubEq eqDepPred_closed_cr hnodep).mp hv_sub⟩
  · rintro ⟨s', t', hss', hs't', ht't⟩
    exact (rewMod_cr_iff_theoryMod R (ha2 := rfl) rfl).mp
      (mk_rewMod_cr (HornDerives.mono hsubEq hss') hs't' (HornDerives.mono hsubEq ht't))

private lemma rewRMPS_of_rule {R : EGTRS L α} {r' : RewriteRule (EGTRSLanguage L) α}
    (hr' : r' ∈ (fun r ↦ r.toRM R) '' R.rules)
    (σ : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ))
    (hbody : ∀ b ∈ (ruleHornClause (EGTRSRel.base R.rewRel) r').body,
      HornDerives R.crTheoryClauses (b.subst σ)) :
    HornDerives R.crTheoryClauses
      ⟨2, EGTRSRel.rewPS, ![(r'.lhs.relabel Sum.inl).subst σ,
        (r'.rhs.relabel Sum.inl).subst σ]⟩ := by
  let σ' : α ⊕ ℕ → (EGTRSLanguage L).Term (α ⊕ ℕ) := fun
    | Sum.inl x => σ (Sum.inl x)
    | Sum.inr _ => (r'.lhs.relabel Sum.inl).subst σ
  have hrefl : HornDerives R.crTheoryClauses
      ⟨2, EGTRSRel.base R.eqRel, ![(r'.lhs.relabel Sum.inl).subst σ,
        (r'.lhs.relabel Sum.inl).subst σ]⟩ :=
    step_bin2 (fun _ ↦ (r'.lhs.relabel Sum.inl).subst σ)
      (by simp [reflClause_def, rel2Atom_def, fvar_def, atom2_subst])
      (mem_cr_eq (Or.inl (Or.inl (Or.inl rfl)))) (fun _ hb ↦ nomatch hb)
  refine step_bin2 σ' ?_ (mem_cr_rm (Or.inr ⟨r', hr', rfl⟩)) fun b hb ↦ ?_
  · simp only [ruleRlEqClause_def, rel2Atom_def, fvar_def, atom2_subst, σ', Term.subst_relabel,
      Function.comp_def]
    exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 EGTRSRel.rewPS)
      (fin2_eq _ _ rfl rfl)
  · simp only [ruleRlEqClause_def, List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨b₀, hb₀, rfl⟩
    · have hb' : ((rel2Atom (L' := EGTRSLanguage L) (α := α) (EGTRSRel.base R.eqRel) (fvar 0)
          (r'.lhs.relabel Sum.inl)).subst σ') =
          ⟨2, EGTRSRel.base R.eqRel, ![(r'.lhs.relabel Sum.inl).subst σ,
            (r'.lhs.relabel Sum.inl).subst σ]⟩ := by
        simp only [rel2Atom_def, fvar_def, atom2_subst, σ', Term.subst_relabel, Function.comp_def]
        exact congrArg (RelAtom.mk (L := EGTRSLanguage L) 2 (EGTRSRel.base R.eqRel))
          (fin2_eq _ _ rfl rfl)
      rw [hb']
      exact hrefl
    · have hsub_eq : (b₀.relabel Sum.inl).subst σ' = (b₀.relabel Sum.inl).subst σ := by
        simp only [RelAtom.relabel_def, RelAtom.subst_def, Term.subst_relabel, σ',
          Function.comp_def]
      rw [hsub_eq]; exact hbody (b₀.relabel Sum.inl) (List.mem_map.mpr ⟨b₀, hb₀, rfl⟩)

private lemma raw_rewRM_to_rewRMPS {R : EGTRS L α}
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)} (h : HornDerives R.crTheoryClauses a) :
    ∀ u v : (EGTRSLanguage L).Term (α ⊕ ℕ),
      a = ⟨2, EGTRSRel.base R.rewRel, ![u, v]⟩ →
      HornDerives R.crTheoryClauses ⟨2, EGTRSRel.rewPS, ![u, v]⟩ := by
  induction h with
  | step hc σ hbody ih =>
    intro u v ha
    rcases hc with ((((hcEq | hcR) | hcRM) | hcRMod) | ⟨c₀, hcH, rfl⟩) | ⟨c₀, hcH, rfl⟩
    · exfalso; rcases hcEq with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl | rfl <;>
          exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.1
      · exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.1
      · exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.1
    · rcases hcR with (hcl | ⟨k, f, i, hi, rfl⟩) | ⟨r', hr', rfl⟩
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl <;>
          exact absurd (EGTRSRel.base.inj (atom2_eq_rel ha)) R.distinguished_ne.2.2.symm
      · rw [propClause_head_subst] at ha
        obtain ⟨hu, hv⟩ := atom2_eq_args ha
        have hprem := ih (rel2Atom (EGTRSRel.base R.rewRel) (fvar i.1) (fvar k))
          (List.mem_singleton_self _) (u := σ (Sum.inr i.1)) (v := σ (Sum.inr k))
          (propClause_body_subst (EGTRSRel.base R.rewRel) i σ)
        rw [← hu, ← hv]
        exact func_prop_hornDerives (fun g j hj ↦ mem_cr_rm (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
          f (fun j : Fin k ↦ σ (Sum.inr j.1)) i (σ (Sum.inr k)) hi hprem
      · rw [ruleHornClause_relabel_subst] at ha
        obtain ⟨hu, hv⟩ := atom2_eq_args ha; rw [← hu, ← hv]
        exact rewRMPS_of_rule hr' σ (fun b hb ↦ hbody b hb)
    · exfalso; rcases hcRM with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
      · exact refl_comp_head_ne (fun h ↦ by cases h) hcl σ ha
      · exact absurd (atom2_eq_rel ha) (by simp [propClause_def, rel2Atom_def])
      · exact absurd (atom2_eq_rel ha) (by simp [ruleRlEqClause_def, rel2Atom_def])
    · rcases hcRMod with ((hcl | ⟨k, f, i, hi, rfl⟩) | ⟨r', hr', rfl⟩) | rfl
      · exact False.elim (refl_comp_head_ne (fun h ↦ by cases h) hcl σ ha)
      · rw [propClause_head_subst] at ha
        obtain ⟨hu, hv⟩ := atom2_eq_args ha
        have hprem := ih (rel2Atom (EGTRSRel.base R.rewRel) (fvar i.1) (fvar k))
          (List.mem_singleton_self _) (u := σ (Sum.inr i.1)) (v := σ (Sum.inr k))
          (propClause_body_subst (EGTRSRel.base R.rewRel) i σ)
        rw [← hu, ← hv]
        exact func_prop_hornDerives (fun g j hj ↦ mem_cr_rm (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
          f (fun j : Fin k ↦ σ (Sum.inr j.1)) i (σ (Sum.inr k)) hi hprem
      · rw [ruleHornClause_relabel_subst] at ha
        obtain ⟨hu, hv⟩ := atom2_eq_args ha; rw [← hu, ← hv]
        exact rewRMPS_of_rule hr' σ (fun b hb ↦ hbody b hb)
      · exfalso; exact absurd (atom2_eq_rel ha) (by simp [rewModEqClause_def, rel2Atom_def])
    · exact False.elim (atom_base_ne_of_arity2 (R.clauses_head_ne c₀ hcH).2.1 ha)
    · obtain ⟨_, h⟩ := head_toRM_eq_rmCopy_of_clauses hcH σ ha; cases h

/-- One-step CR-theory reduction `R.RewRM` implies Peterson--Stickel CR-theory reduction
`R.RewRMPS`. -/
theorem rewRM_le_rewRMPS (R : EGTRS L α) : R.RewRM ≤ R.RewRMPS :=
  fun _ _ h ↦ raw_rewRM_to_rewRMPS h _ _ rfl

private lemma raw_rewRMPS_to_rewMod {R : EGTRS L α}
    {a : RelAtom (EGTRSLanguage L) (α ⊕ ℕ)} (h : HornDerives R.crTheoryClauses a) :
    ∀ u v : (EGTRSLanguage L).Term (α ⊕ ℕ),
      a = ⟨2, EGTRSRel.rewPS, ![u, v]⟩ →
      HornDerives R.crTheoryClauses ⟨2, EGTRSRel.rewMod, ![u, v]⟩ := by
  induction h with
  | step hc σ hbody ih =>
    intro u v ha
    rcases hc with ((((hcEq | hcR) | hcRM) | hcRMod) | ⟨c₀, hcH, rfl⟩) | ⟨c₀, hcH, rfl⟩
    · exfalso; rcases hcEq with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
        rcases hcl with rfl | rfl | rfl <;>
          exact absurd (atom2_eq_rel ha) (by simp [reflClause_def, symmClause_def, transClause_def,
            rel2Atom_def])
      · exact absurd (atom2_eq_rel ha) (by simp [propClause_def, rel2Atom_def])
      · exact absurd (atom2_eq_rel ha) (by simp [ruleHornClause_def, RewriteRule.toHornClause_def])
    · exfalso; rcases hcR with (hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
      · exact refl_comp_head_ne (fun h ↦ by cases h) hcl σ ha
      · exact absurd (atom2_eq_rel ha) (by simp [propClause_def, rel2Atom_def])
      · exact absurd (atom2_eq_rel ha) (by simp [ruleHornClause_def, RewriteRule.toHornClause_def])
    · rcases hcRM with (hcl | ⟨k, f, i, hi, rfl⟩) | ⟨r', hr', rfl⟩
      · exact False.elim (refl_comp_head_ne (fun h ↦ by cases h) hcl σ ha)
      · rw [propClause_head_subst] at ha
        obtain ⟨hu, hv⟩ := atom2_eq_args ha
        have hprem := ih (rel2Atom EGTRSRel.rewPS (fvar i.1) (fvar k))
          (List.mem_singleton_self _) (u := σ (Sum.inr i.1)) (v := σ (Sum.inr k))
          (propClause_body_subst EGTRSRel.rewPS i σ)
        obtain ⟨u', v', hu', huv', hv'⟩ := raw_rewMod_cr_unpack hprem _ _ rfl
        rw [← hu, ← hv]
        have hstep1 := func_prop_hornDerives
          (fun g j hj ↦ mem_cr_eq (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
          f (fun j : Fin k ↦ σ (Sum.inr j.1)) i u' hi hu'
        have hstep2 := func_prop_hornDerives
          (fun g j hj ↦ mem_cr_r (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
          f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i u') i v' hi
          (by rw [Function.update_self]; exact huv')
        have hid1 : Function.update
            (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i u') i v' =
            Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i v' := by
          funext j; by_cases hj : j = i <;> simp [hj]
        rw [hid1] at hstep2
        have hstep3 := func_prop_hornDerives
          (fun g j hj ↦ mem_cr_eq (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
          f (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i v') i (σ (Sum.inr k)) hi
          (by rw [Function.update_self]; exact hv')
        have hid2 : Function.update
            (Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i v') i (σ (Sum.inr k)) =
            Function.update (fun j : Fin k ↦ σ (Sum.inr j.1)) i (σ (Sum.inr k)) := by
          funext j; by_cases hj : j = i <;> simp [hj]
        rw [hid2] at hstep3
        exact mk_rewMod_cr hstep1 hstep2 hstep3
      · simp only [ruleRlEqClause_def, rel2Atom_def, fvar_def, atom2_subst] at ha
        obtain ⟨hu, hv⟩ := atom2_eq_args ha
        have heq_prem : HornDerives R.crTheoryClauses
            ⟨2, EGTRSRel.base R.eqRel, ![u, (r'.lhs.relabel Sum.inl).subst σ]⟩ := by
          have hb0 := hbody (rel2Atom (EGTRSRel.base R.eqRel) (fvar 0) (r'.lhs.relabel Sum.inl))
            (by simp [ruleRlEqClause_def])
          simp only [rel2Atom_def, fvar_def, atom2_subst, hu] at hb0
          exact hb0
        have hrew_step : HornDerives R.crTheoryClauses
            ⟨2, EGTRSRel.base R.rewRel, ![(r'.lhs.relabel Sum.inl).subst σ, v]⟩ :=
          step_bin2 σ (by rw [ruleHornClause_relabel_subst, hv])
            (mem_cr_r (Or.inr ⟨r', hr', rfl⟩))
            fun b hb ↦ by
              simp only [ruleHornClause_def, RewriteRule.toHornClause_def, HornClause.relabel_def,
                RelAtom.relabel_def, List.mem_map] at hb
              rcases hb with ⟨b₀, hb₀, rfl⟩
              exact hbody (b₀.relabel Sum.inl)
                (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b₀, hb₀, rfl⟩))
        have hrefl_v : HornDerives R.crTheoryClauses ⟨2, EGTRSRel.base R.eqRel, ![v, v]⟩ :=
          step_bin2 (fun _ ↦ v)
            (by simp [reflClause_def, rel2Atom_def, fvar_def, atom2_subst])
            (mem_cr_eq (Or.inl (Or.inl (Or.inl rfl)))) (fun _ hb ↦ nomatch hb)
        exact mk_rewMod_cr heq_prem hrew_step hrefl_v
    · exfalso; rcases hcRMod with ((hcl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl
      · exact refl_comp_head_ne (fun h ↦ by cases h) hcl σ ha
      · exact absurd (atom2_eq_rel ha) (by simp [propClause_def, rel2Atom_def])
      · exact absurd (atom2_eq_rel ha) (by simp [ruleHornClause_def, RewriteRule.toHornClause_def])
      · exact absurd (atom2_eq_rel ha) (by simp [rewModEqClause_def, rel2Atom_def])
    · exfalso; cases c₀ with | mk head _ => cases head with | mk k rel args =>
        simp only [HornClause.toEGTRS_def, RelAtom.toEGTRS_def, HornClause.relabel_def,
          RelAtom.relabel_def, RelAtom.subst_def] at ha
        cases ha
    · obtain ⟨_, h⟩ := head_toRM_eq_rmCopy_of_clauses hcH σ ha; cases h

/-- Peterson--Stickel CR-theory reduction `R.RewRMPS` implies rewriting modulo `R.RewMod`. -/
theorem rewRMPS_le_rewMod (R : EGTRS L α) : R.RewRMPS ≤ R.RewMod := fun _ _ h ↦
  (rewMod_cr_iff_theoryMod R (ha2 := rfl) rfl).mp (raw_rewRMPS_to_rewMod h _ _ rfl)

/-- `R.RewRM` satisfies Jouannaud--Kirchner's fundamental assumption relative to `R.EqMod` and
`R.RewRM` whenever `R.eqRel` does not depend on `R.rules`. -/
theorem fundamentalAssumption_rewRM (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) :
    Relation.FundamentalAssumption R.EqMod R.RewRM R.RewRM :=
  ⟨fun _ _ h ↦ h, fun s t h ↦
    (R.rewMod_eq_rewriteMod hnodep) ▸ R.rewRMPS_le_rewMod s t (R.rewRM_le_rewRMPS s t h)⟩

/-- Peterson--Stickel CR-theory reduction `R.RewRMPS` satisfies Jouannaud--Kirchner's
fundamental assumption relative to `R.EqMod` and `R.RewRM` whenever `R.eqRel` does not depend on
`R.rules`. -/
theorem fundamentalAssumption_rewRMPS (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) :
    Relation.FundamentalAssumption R.EqMod R.RewRM R.RewRMPS :=
  ⟨R.rewRM_le_rewRMPS, fun s t h ↦
    (R.rewMod_eq_rewriteMod hnodep) ▸ R.rewRMPS_le_rewMod s t h⟩

end EGTRS

end CoreTheorems

/-! ### Concrete non-vacuity and separation witness -/

section Witnesses

@[reducible]
private def witnessFunc : ℕ → Type
  | 0 => Fin 3
  | 1 => PUnit
  | _ => PEmpty

@[reducible]
private def witnessRel : ℕ → Type
  | 2 => Fin 3
  | _ => PEmpty

@[reducible]
private def witnessLang : Language.{0, 0} :=
  { Functions := witnessFunc, Relations := witnessRel }

private def witnessFunMap : ∀ {n : ℕ}, witnessFunc n → (Fin n → Fin 2) → Fin 2
  | 0, r, _ => if r.val = 0 then 0 else if r.val = 1 then 0 else 1
  | 1, PUnit.unit, xs => xs 0
  | _ + 2, f, _ => PEmpty.elim (by exact f : PEmpty)

private def witnessRelMap : ∀ {n : ℕ}, EGTRSRel witnessLang n → (Fin n → Fin 2) → Prop
  | 2, EGTRSRel.base r, xs => if r.val = 0 then xs 0 = xs 1 else False
  | _, _, _ => False

private lemma witnessRelMap_base2 (r : Fin 3) (xs : Fin 2 → Fin 2) :
    witnessRelMap (EGTRSRel.base r) xs = (if r.val = 0 then xs 0 = xs 1 else False) := rfl

private instance instWitnessStruct : (EGTRSLanguage witnessLang).Structure (Fin 2) where
  funMap := witnessFunMap
  RelMap := witnessRelMap

private lemma witness_fin0_eq {β : Sort*} (f g : Fin 0 → β) : f = g :=
  funext (fun i : Fin 0 ↦ Fin.elim0 i)

private lemma witness_fin1_eq {β : Sort*} (f g : Fin 1 → β) (h0 : f 0 = g 0) : f = g :=
  funext (fun i : Fin 1 ↦ match i with
    | ⟨0, _⟩ => h0
    | ⟨_ + 1, h⟩ => absurd h (by omega))

private lemma witness_not_dependsOnRules {α : Type w} (R : EGTRS witnessLang α)
    (heq_empty : ∀ e ∈ R.equations, e.cond = [])
    (hH_empty : R.clauses = ∅) : ¬ R.DependsOnRules R.eqRel := by
  intro hdep
  have hgen : ∀ {k : ℕ} {r : witnessLang.Relations k},
      R.DependsOnRules r → (∃ h : k = 2, h ▸ r = R.rewRel) ∨ (∃ h : k = 2, h ▸ r = R.rewsRel) := by
    intro k r hr
    induction hr with
    | rew => exact Or.inl ⟨rfl, rfl⟩
    | rews => exact Or.inr ⟨rfl, rfl⟩
    | clause hc hb _ _ =>
      rcases hc with ⟨e, he, rfl⟩ | hcH
      · simp [heq_empty e he] at hb
      · rw [hH_empty] at hcH; exact nomatch hcH
  rcases hgen hdep with ⟨_, h⟩ | ⟨_, h⟩
  · exact R.distinguished_ne.1 h
  · exact R.distinguished_ne.2.1 h

private lemma witness_prop_head_realize (v : PEmpty.{1} ⊕ ℕ → Fin 2) :
    ∀ (k : ℕ) (f : witnessFunc k) (i : Fin k),
      (EGTRS.rel2Atom (L' := EGTRSLanguage witnessLang)
        (EGTRSRel.base (k := 2) (0 : Fin 3)) (EGTRS.fvar i.1) (EGTRS.fvar k)).Realize v →
      (EGTRS.propClause (L' := EGTRSLanguage witnessLang) (α := PEmpty.{1})
        (EGTRSRel.base (k := 2) (0 : Fin 3)) f i).head.Realize v
  | 0, _, i, _ => Fin.elim0 i
  | 1, PUnit.unit, i, hprem => by
    have hi : i = (0 : Fin 1) := Fin.ext (by omega)
    subst hi
    simp only [EGTRS.rel2Atom_def, EGTRS.fvar_def, RelAtom.realize_def] at hprem
    simp only [EGTRS.propClause_def, EGTRS.rel2Atom_def, EGTRS.fvar_def, RelAtom.realize_def]
    change (v (Sum.inr 0) : Fin 2) = v (Sum.inr 1)
    simpa [Structure.RelMap, witnessRelMap_base2] using hprem
  | n + 2, f, _, _ => PEmpty.elim f

/-- Non-vacuity and separation witness: over a signature with constants `a`, `b`, `c` and a unary
function symbol `f`, equipped with equation `a = b` and rule `b → c` under `ReplacementMap.top`,
`R.eqRel` does not depend on `R.rules`, `f(a)` and `f(b)` are `E`-equivalent, `f(a)` and `f(c)` are
not `E`-equivalent, `f(a)` reduces to `f(c)` in one Peterson--Stickel step (`R.RewRMPS`) and one
modulo step (`R.RewMod`), and `Relation.FundamentalAssumption R.EqMod R.RewRM R.RewRMPS` holds. -/
theorem exists_egtrs_petersonStickel_step :
    ∃ (L : Language.{0, 0}) (R : EGTRS L PEmpty.{1}) (fa fc : L.Term PEmpty.{1}),
      ¬ R.DependsOnRules R.eqRel ∧
      R.EqMod fa fc = False ∧
      (∃ fb : L.Term PEmpty.{1}, R.EqMod fa fb ∧ R.RewRMPS fa fc ∧ R.RewMod fa fc) ∧
      Relation.FundamentalAssumption R.EqMod R.RewRM R.RewRMPS := by
  let inl0 : PEmpty.{1} → PEmpty.{1} ⊕ ℕ := Sum.inl
  let ca : witnessLang.Term PEmpty.{1} := Term.func (l := 0) (0 : Fin 3) Fin.elim0
  let cb : witnessLang.Term PEmpty.{1} := Term.func (l := 0) (1 : Fin 3) Fin.elim0
  let cc : witnessLang.Term PEmpty.{1} := Term.func (l := 0) (2 : Fin 3) Fin.elim0
  let appF : witnessLang.Term PEmpty.{1} → witnessLang.Term PEmpty.{1} :=
    fun t ↦ Term.func (l := 1) PUnit.unit ![t]
  let eqR : RewriteRule witnessLang PEmpty.{1} := ⟨ca, cb, []⟩
  let rewR : RewriteRule witnessLang PEmpty.{1} := ⟨cb, cc, []⟩
  let R : EGTRS witnessLang PEmpty.{1} :=
    { eqRel := (0 : Fin 3)
      rewRel := (1 : Fin 3)
      rewsRel := (2 : Fin 3)
      distinguished_ne :=
        ⟨fun h ↦ absurd (congrArg Fin.val h) (by decide),
         fun h ↦ absurd (congrArg Fin.val h) (by decide),
         fun h ↦ absurd (congrArg Fin.val h) (by decide)⟩
      μ := ReplacementMap.top witnessLang
      equations := {eqR}
      clauses := ∅
      clauses_head_ne := fun _ h ↦ nomatch h
      rules := {rewR}
      rules_lhs_not_var := by rintro r rfl ⟨_, hx⟩; cases hx }
  have happ : ∀ t : witnessLang.Term PEmpty.{1},
      Term.func (L := EGTRSLanguage witnessLang) (l := 1) PUnit.unit ![t.toEGTRS.relabel inl0] =
        (appF t).toEGTRS.relabel inl0 := fun t ↦ by
    rw [Term.toEGTRS_func, EGTRS.term_relabel_func]
    exact congrArg (Term.func (L := EGTRSLanguage witnessLang) (l := 1) PUnit.unit)
      (witness_fin1_eq _ _ (by simp))
  have hnodep : ¬ R.DependsOnRules R.eqRel :=
    witness_not_dependsOnRules R (by rintro e rfl; rfl) rfl
  have hab : R.EqMod ca cb := by
    refine EGTRS.step_bin2 (fun _ ↦ ca.toEGTRS.relabel inl0) ?_
      (Or.inl (Or.inr ⟨eqR.toEGTRS, ⟨eqR, rfl, rfl⟩, rfl⟩)) (fun _ hb ↦ nomatch hb)
    simp only [eqR, RewriteRule.toEGTRS_def, EGTRS.ruleHornClause_def, RewriteRule.toHornClause_def,
      HornClause.relabel_def, EGTRS.atom2_relabel, EGTRS.atom2_subst]
    refine congrArg
      (RelAtom.mk (L := EGTRSLanguage witnessLang) 2 (EGTRSRel.base (0 : Fin 3)))
      (EGTRS.fin2_eq _ _ ?_ ?_) <;>
      exact congrArg (Term.func (L := EGTRSLanguage witnessLang) (l := 0) _) (witness_fin0_eq _ _)
  have hfafb : R.EqMod (appF ca) (appF cb) := by
    have hp := EGTRS.func_prop_hornDerives (Γ := R.theoryEqClauses)
      (rel := EGTRSRel.base R.eqRel) (μ := R.μ)
      (fun g j hj ↦ Or.inl (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
      (k := 1) PUnit.unit ![ca.toEGTRS.relabel inl0] 0 (cb.toEGTRS.relabel inl0) trivial hab
    have hupd : Function.update ![ca.toEGTRS.relabel inl0] 0 (cb.toEGTRS.relabel inl0) =
        ![cb.toEGTRS.relabel inl0] :=
      witness_fin1_eq _ _ (by simp)
    rwa [hupd, happ ca, happ cb] at hp
  have hca_ps_cc : HornDerives R.crTheoryClauses
      ⟨2, EGTRSRel.rewPS, ![ca.toEGTRS.relabel inl0, cc.toEGTRS.relabel inl0]⟩ := by
    let σ₀ : PEmpty.{1} ⊕ ℕ → (EGTRSLanguage witnessLang).Term (PEmpty.{1} ⊕ ℕ) := fun
      | Sum.inl x => PEmpty.elim x | _ => ca.toEGTRS.relabel inl0
    refine EGTRS.step_bin2 σ₀ ?_
      (EGTRS.mem_cr_rm (Or.inr ⟨rewR.toRM R, ⟨rewR, rfl, rfl⟩, rfl⟩)) fun b hb ↦ ?_
    · simp only [rewR, RewriteRule.toRM_def, EGTRS.ruleRlEqClause_def, EGTRS.rel2Atom_def,
        EGTRS.fvar_def, EGTRS.atom2_subst]
      refine congrArg (RelAtom.mk (L := EGTRSLanguage witnessLang) 2 EGTRSRel.rewPS)
        (EGTRS.fin2_eq _ _ rfl ?_)
      exact congrArg (Term.func (L := EGTRSLanguage witnessLang) (l := 0) _) (witness_fin0_eq _ _)
    · simp only [rewR, RewriteRule.toRM_def, EGTRS.ruleRlEqClause_def, List.mem_cons,
        List.mem_map] at hb
      rcases hb with rfl | ⟨b₀, hb₀, rfl⟩
      · have hb' : ((EGTRS.rel2Atom (L' := EGTRSLanguage witnessLang) (α := PEmpty.{1})
            (EGTRSRel.base R.eqRel) (EGTRS.fvar 0) (cb.toEGTRS.relabel inl0)).subst σ₀) =
            ⟨2, EGTRSRel.base R.eqRel,
              ![ca.toEGTRS.relabel inl0, cb.toEGTRS.relabel inl0]⟩ := by
          simp only [EGTRS.rel2Atom_def, EGTRS.fvar_def, EGTRS.atom2_subst]
          refine congrArg
            (RelAtom.mk (L := EGTRSLanguage witnessLang) 2 (EGTRSRel.base (0 : Fin 3)))
            (EGTRS.fin2_eq _ _ rfl ?_)
          exact congrArg (Term.func (L := EGTRSLanguage witnessLang) (l := 0) _)
            (witness_fin0_eq _ _)
        rw [hb']
        exact HornDerives.mono ((EGTRS.theoryEq_subset_theoryMod R).trans
          (EGTRS.theoryMod_subset_crTheory R)) hab
      · exact nomatch hb₀
  have hps_step : R.RewRMPS (appF ca) (appF cc) := by
    have hp := EGTRS.func_prop_hornDerives (Γ := R.crTheoryClauses) (rel := EGTRSRel.rewPS)
      (μ := R.μ) (fun g j hj ↦ EGTRS.mem_cr_rm (Or.inl (Or.inr ⟨_, g, j, hj, rfl⟩)))
      (k := 1) PUnit.unit ![ca.toEGTRS.relabel inl0] 0 (cc.toEGTRS.relabel inl0) trivial
      hca_ps_cc
    have hupd : Function.update ![ca.toEGTRS.relabel inl0] 0 (cc.toEGTRS.relabel inl0) =
        ![cc.toEGTRS.relabel inl0] :=
      witness_fin1_eq _ _ (by simp)
    rwa [hupd, happ ca, happ cc] at hp
  have hnot_eq : R.EqMod (appF ca) (appF cc) = False := by
    apply propext; refine ⟨fun heq ↦ ?_, False.elim⟩
    have hreal := heq.realize_of_forall_realize (M := Fin 2) (fun c hc v hv ↦ ?_) (fun _ ↦ 0)
    · have h0 : ((appF ca).toEGTRS.relabel inl0).realize
          (fun _ ↦ (0 : Fin 2)) = 0 := rfl
      have h1 : ((appF cc).toEGTRS.relabel inl0).realize
          (fun _ ↦ (0 : Fin 2)) = 1 := rfl
      rw [RelAtom.realize_def] at hreal
      change witnessRelMap (EGTRSRel.base (k := 2) (0 : Fin 3))
        (fun i ↦ (![(appF ca).toEGTRS.relabel inl0,
          (appF cc).toEGTRS.relabel inl0] i).realize (fun _ ↦ 0)) at hreal
      have hargs : (fun i : Fin 2 ↦ (![(appF ca).toEGTRS.relabel inl0,
          (appF cc).toEGTRS.relabel inl0] i).realize (fun _ ↦ (0 : Fin 2))) = ![0, 1] :=
        EGTRS.fin2_eq _ _ h0 h1
      rw [hargs, witnessRelMap_base2] at hreal
      exact absurd hreal (by decide)
    · rcases hc with (hc | ⟨_, ⟨e, he, rfl⟩, rfl⟩) | ⟨_, hcH, _⟩
      · rcases hc with hc | ⟨k, f, i, _, rfl⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
          rcases hc with rfl | rfl | rfl
          · change witnessRelMap (EGTRSRel.base (k := 2) (0 : Fin 3))
              ![v (Sum.inr 0), v (Sum.inr 0)]
            rw [witnessRelMap_base2]; simp
          · exact (hv _ (List.mem_singleton_self _)).symm
          · exact (hv _ (List.mem_cons.mpr (Or.inl rfl))).trans
              (hv _ (List.mem_cons.mpr (Or.inr (List.mem_singleton_self _))))
        · exact witness_prop_head_realize v k f i (hv _ (List.mem_singleton_self _))
      · obtain rfl : e = eqR := he
        change witnessRelMap (EGTRSRel.base (k := 2) (0 : Fin 3)) ![0, 0]
        rw [witnessRelMap_base2]; simp
      · exact nomatch hcH
  exact ⟨witnessLang, R, appF ca, appF cc, hnodep, hnot_eq,
    ⟨appF cb, hfafb, hps_step, R.rewRMPS_le_rewMod _ _ hps_step⟩,
    R.fundamentalAssumption_rewRMPS hnodep⟩

end Witnesses

end FirstOrder.Language
