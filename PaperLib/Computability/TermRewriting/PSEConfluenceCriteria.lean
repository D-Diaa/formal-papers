/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TermRewriting.AbstractModulo
public import PaperLib.Computability.TermRewriting.EGTRS
public import PaperLib.Computability.TermRewriting.EGTRSSemantics
public import PaperLib.Computability.TermRewriting.ConditionalPairs
public import PaperLib.Computability.TermRewriting.EGTRSPositionalSteps
public import PaperLib.Computability.TermRewriting.DownConditionalPairs
public import PaperLib.Computability.TermRewriting.PSPeakAnalysis

import PaperLib.Computability.TermRewriting.Positions

/-!
# Peterson–Stickel Confluence Criteria for Equational Generalized Term Rewriting Systems

This module establishes abstract and positional Peterson–Stickel `E`-confluence criteria for
Equational Generalized Term Rewriting Systems (EGTRSs) inside `namespace FirstOrder.Language`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sufficient `E`-confluence with Down Conditional Pairs**:
   Church–Rosser modulo `E` for `R.RewRMPS` and `E`-confluence of an `E`-terminating EGTRS from
   modulo joinability of `R.lccpRules`, `R.cvpRulesPS`, `R.dcpSet`, `R.lccpEqRules`, and
   `R.cvpEqPS`.
2. **Necessary condition / non-`E`-confluence criterion**:
   any non-`R/E`-joinable pair in `R.lccpRules`, `R.cvpRulesPS`, or `R.dcpSet` refutes
   `R.IsEConfluent`.
3. **Sufficient `E`-confluence without Down Conditional Pairs**:
   eliminating Down Conditional Pairs by sliding local coherence along equational steps into root
   PS-r-up-peaks and closing via normal-form well-founded induction, plus an LCCP-only criterion
   under left-`μ`-homogeneity and `μ`-compatibility.
4. **Separating example**:
   a concrete `E`-terminating EGTRS (`a = b`, `f(x, x) → g(x)`, `μ = ⊤`) satisfying every
   hypothesis of the DCP-free criterion while failing Huet's property `γ` for `R.RewRM` modulo
   `R.RewOrientedEq`.

## Main results

* `FirstOrder.Language.EGTRS.isChurchRosserModWith_rewRMPS_of_lccp_cvp_dcp`:
  Peterson–Stickel Church–Rosser criterion modulo `E` with Down Conditional Pairs.
* `FirstOrder.Language.EGTRS.isEConfluent_of_lccp_cvp_dcp`:
  Peterson–Stickel `E`-confluence criterion with Down Conditional Pairs.
* `FirstOrder.Language.EGTRS.not_isEConfluent_of_nonJoinable_lccp_cvp_or_dcp`:
  non-`E`-confluence criterion from a non-joinable pair in `R.lccpRules`, `R.cvpRulesPS`, or
  `R.dcpSet`.
* `FirstOrder.Language.EGTRS.isChurchRosserModWith_rewRMPS_without_dcp`:
  Peterson–Stickel Church–Rosser criterion modulo `E` without Down Conditional Pairs.
* `FirstOrder.Language.EGTRS.isEConfluent_without_dcp`:
  Peterson–Stickel `E`-confluence criterion without Down Conditional Pairs.
* `FirstOrder.Language.EGTRS.isEConfluent_without_dcp_of_muHom_muCompat`:
  LCCP-only `E`-confluence criterion under left-`μ`-homogeneity and `μ`-compatibility.
* `FirstOrder.Language.exists_eConfluent_without_dcp_witness`:
  separating `E`-confluent EGTRS failing Huet's property `γ`.

## References

* G. E. Peterson and M. E. Stickel, *Complete sets of reductions for some equational theories*,
  *J. ACM* **28** (1981), 233–264, doi:10.1145/322248.322251, Zbl 0479.68092.
* J.-P. Jouannaud and H. Kirchner, *Completion of a set of rules modulo a set of equations*,
  *SIAM J. Comput.* **15** (1986), 1155–1194, doi:10.1137/0215084, Zbl 0665.03005.
* L. Bachmair and N. Dershowitz, *Completion for rewriting modulo a congruence*,
  *Theoret. Comput. Sci.* **67** (1989), 173–201, doi:10.1016/0304-3975(89)90003-0,
  Zbl 0686.68021.
* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press (1998),
  ISBN 978-0-521-45520-6, Zbl 0948.68098.
* E. Ohlebusch, *Advanced Topics in Term Rewriting*, Springer, New York (2002),
  ISBN 0-387-95250-0, Zbl 0999.68095.
* Terese (M. Bezem, J. W. Klop, and R. de Vrijer, eds.), *Term Rewriting Systems*, Cambridge
  Tracts in Theoretical Computer Science 55, Cambridge University Press (2003),
  ISBN 0-521-39115-6, Zbl 1030.68053.

## Tags

term rewriting, Peterson–Stickel, E-confluence, Church–Rosser modulo E, conditional pairs
-/

namespace FirstOrder.Language

universe u v w

/-! ### Private abstract normal-form well-founded induction -/

section AbstractInduction

variable {A : Type*}

private lemma transGen_cases_head {r : A → A → Prop} {a b : A}
    (h : Relation.TransGen r a b) : r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h with
  | single hab => exact Or.inl hab
  | tail _ hbc ih =>
    rcases ih with h1 | ⟨c, hac, hcb⟩
    · exact Or.inr ⟨_, h1, .single hbc⟩
    · exact Or.inr ⟨c, hac, hcb.tail hbc⟩

private lemma transGen_rwMod_of_eqv_left {e₁ r : A → A → Prop} {a b c : A}
    (hab : Relation.ReflTransGen e₁ a b)
    (hbc : Relation.TransGen (Relation.RewriteMod (Relation.ReflTransGen e₁) r) b c) :
    Relation.TransGen (Relation.RewriteMod (Relation.ReflTransGen e₁) r) a c := by
  have : IsTrans A (Relation.ReflTransGen e₁) := ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  rcases transGen_cases_head hbc with h | ⟨d, hbd, hdc⟩
  · exact .single (Relation.rewriteMod_of_eqv_left hab h)
  · exact .head (Relation.rewriteMod_of_eqv_left hab hbd) hdc

private lemma nf_eqv_invariant {e₁ rE : A → A → Prop} [Std.Symm e₁]
    (hcoh : Relation.IsLocallyCoherentMod e₁ rE) {a b : A}
    (hnf : Relation.IsNormalForm rE a) (he : Relation.ReflTransGen e₁ a b) :
    Relation.IsNormalForm rE b := by
  induction he with
  | refl => exact hnf
  | @tail u v _ huv ih =>
    intro w hvw; obtain ⟨_, u', _, hstrict, _⟩ := hcoh v w u hvw (symm_of e₁ huv)
    rcases transGen_cases_head hstrict with hstep | ⟨x, hstep, _⟩
    · exact ih u' hstep
    · exact ih x hstep

private inductive BoundedJoinChain (e₁ r rE : A → A → Prop) (s : A) : A → A → Prop
  | single {a b : A} (h : Relation.JoinableMod (Relation.ReflTransGen e₁) rE a b)
      (ha : Relation.TransGen (Relation.RewriteMod (Relation.ReflTransGen e₁) r) s a)
      (hb : Relation.TransGen (Relation.RewriteMod (Relation.ReflTransGen e₁) r) s b) :
      BoundedJoinChain e₁ r rE s a b
  | trans {a b c : A} (h₁ : BoundedJoinChain e₁ r rE s a b)
      (h₂ : BoundedJoinChain e₁ r rE s b c) : BoundedJoinChain e₁ r rE s a c

private lemma BoundedJoinChain.symm {e₁ r rE : A → A → Prop} [Std.Symm e₁] {s a b : A}
    (h : BoundedJoinChain e₁ r rE s a b) : BoundedJoinChain e₁ r rE s b a := by
  have := Relation.ReflTransGen.stdSymm (r := e₁)
  induction h with
  | single hj ha hb => exact .single hj.symm hb ha
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

private lemma BoundedJoinChain.of_eqv_left {e₁ r rE : A → A → Prop} {s s' a b : A}
    (hs : Relation.ReflTransGen e₁ s s') (h : BoundedJoinChain e₁ r rE s' a b) :
    BoundedJoinChain e₁ r rE s a b := by
  induction h with
  | single hj ha hb =>
    exact .single hj (transGen_rwMod_of_eqv_left hs ha) (transGen_rwMod_of_eqv_left hs hb)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private lemma slide_step_along_eqv {e₁ r rE : A → A → Prop}
    (hfa : Relation.FundamentalAssumption (Relation.ReflTransGen e₁) r rE)
    (hcoh : Relation.IsLocallyCoherentMod e₁ rE) {x w y : A}
    (he : Relation.ReflTransGen e₁ x w) (hy : rE x y) :
    ∃ z, rE w z ∧ BoundedJoinChain e₁ r rE x y z := by
  have : Std.Refl (Relation.ReflTransGen e₁) := ⟨fun _ ↦ .refl⟩
  have : IsTrans A (Relation.ReflTransGen e₁) := ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  induction he with
  | refl =>
    have hxy : Relation.TransGen (Relation.RewriteMod (Relation.ReflTransGen e₁) r) x y :=
      .single (hfa.2 x y hy)
    exact ⟨y, hy, .single (Relation.JoinableMod.refl _ _ y) hxy hxy⟩
  | @tail u v hxu huv ih =>
    obtain ⟨z₁, hz₁, hchain⟩ := ih; obtain ⟨p, q, hzp, hvq, hpq⟩ := hcoh u z₁ v hz₁ huv
    obtain ⟨z₂, hvz₂, hz₂q⟩ : ∃ z₂, rE v z₂ ∧ Relation.ReflTransGen rE z₂ q := by
      rcases transGen_cases_head hvq with h | ⟨z₂, h1, h2⟩
      · exact ⟨q, h, .refl⟩
      · exact ⟨z₂, h1, h2.to_reflTransGen⟩
    exact ⟨z₂, hvz₂, hchain.trans (.single ⟨p, q, hzp, hz₂q, hpq⟩
      (.single (Relation.rewriteMod_of_eqv_left hxu (hfa.2 u z₁ hz₁)))
      (.single (Relation.rewriteMod_of_eqv_left (hxu.tail huv) (hfa.2 v z₂ hvz₂))))⟩

private lemma isChurchRosserModWith_of_valley_below {e₁ r rE : A → A → Prop} [Std.Symm e₁]
    (hterm : Relation.IsTerminatingMod (Relation.ReflTransGen e₁) r)
    (hfa : Relation.FundamentalAssumption (Relation.ReflTransGen e₁) r rE)
    (hcoh : Relation.IsLocallyCoherentMod e₁ rE)
    (hcomp : ∀ s t, rE s t → ∃ s', Relation.ReflTransGen e₁ s s' ∧ r s' t)
    (hpeak : ∀ s t t', rE s t → r s t' → BoundedJoinChain e₁ r rE s t t') :
    Relation.IsChurchRosserModWith e₁ r rE := by
  have := Relation.ReflTransGen.stdSymm (r := e₁)
  have hnorm : Relation.IsNormalizing rE := (hfa.isTerminating hterm).isNormalizing
  have hwf : WellFounded (Relation.TransGen (flip (Relation.RewriteMod
      (Relation.ReflTransGen e₁) r))) := hterm.transGen
  -- Step 1: Prove uniqueness modulo `e₁*` of `rE`-normal forms of `e₁*`-equivalent terms.
  have hnf_unique : ∀ x x' n₁ n₂, Relation.ReflTransGen e₁ x x' →
      Relation.HasNormalForm rE x n₁ → Relation.HasNormalForm rE x' n₂ →
      Relation.ReflTransGen e₁ n₁ n₂ := by
    intro x
    induction x using hwf.induction with
    | h x ih =>
    intro x' n₁ n₂ hxx' hn₁ hn₂
    have hchain_eval : ∀ {a b}, BoundedJoinChain e₁ r rE x a b →
        ∀ na nb, Relation.HasNormalForm rE a na → Relation.HasNormalForm rE b nb →
          Relation.ReflTransGen e₁ na nb := by
      intro a b hch
      induction hch with
      | @single a b hjoin ha hb =>
        intro na nb hna hnb
        obtain ⟨u, u', hau, hbu', huu'⟩ := hjoin
        obtain ⟨nu, hnu⟩ := hnorm u
        obtain ⟨nu', hnu'⟩ := hnorm u'
        have hna_nu : Relation.ReflTransGen e₁ na nu :=
          ih a (Relation.transGen_swap.mpr ha) a na nu .refl hna
            ⟨hau.trans hnu.1, hnu.2⟩
        have hxu : Relation.TransGen (Relation.RewriteMod (Relation.ReflTransGen e₁) r) x u :=
          Relation.TransGen.trans_left ha (Relation.ReflTransGen.mono hfa.2 a u hau)
        have hnu_nu' : Relation.ReflTransGen e₁ nu nu' :=
          ih u (Relation.transGen_swap.mpr hxu) u' nu nu' huu' hnu hnu'
        have hnu'_nb : Relation.ReflTransGen e₁ nu' nb :=
          ih b (Relation.transGen_swap.mpr hb) b nu' nb .refl
            ⟨hbu'.trans hnu'.1, hnu'.2⟩ hnb
        exact hna_nu.trans (hnu_nu'.trans hnu'_nb)
      | @trans a b c _ _ ih₁ ih₂ =>
        intro na nc hna hnc
        obtain ⟨nb, hnb⟩ := hnorm b
        exact (ih₁ na nb hna hnb).trans (ih₂ nb nc hnb hnc)
    rcases Relation.ReflTransGen.cases_head hn₁.1 with rfl | ⟨y, hxy, hyn₁⟩
    · have hnf_x' : Relation.IsNormalForm rE x' := nf_eqv_invariant hcoh hn₁.2 hxx'
      rcases Relation.ReflTransGen.cases_head hn₂.1 with rfl | ⟨z, hx'z, _⟩
      · exact hxx'
      · exact absurd hx'z (hnf_x' z)
    · rcases Relation.ReflTransGen.cases_head hn₂.1 with rfl | ⟨z, hx'z, hzn₂⟩
      · have hnf_x : Relation.IsNormalForm rE x :=
          nf_eqv_invariant hcoh hn₂.2 (symm_of (Relation.ReflTransGen e₁) hxx')
        exact absurd hxy (hnf_x y)
      · obtain ⟨w, hx'w, hwz⟩ := hcomp x' z hx'z
        have hxw : Relation.ReflTransGen e₁ x w := hxx'.trans hx'w
        obtain ⟨y', hwy', hchain₁⟩ := slide_step_along_eqv hfa hcoh hxw hxy
        have hchain₂ : BoundedJoinChain e₁ r rE x y' z :=
          (hpeak w y' z hwy' hwz).of_eqv_left hxw
        exact hchain_eval (hchain₁.trans hchain₂) n₁ n₂ ⟨hyn₁, hn₁.2⟩ ⟨hzn₂, hn₂.2⟩
  -- Step 2: Lift normal-form uniqueness along `ConversionStep e₁ r` chains.
  have hconv_nf : ∀ {a b}, Relation.ReflTransGen (Relation.ConversionStep e₁ r) a b →
      ∀ na nb, Relation.HasNormalForm rE a na → Relation.HasNormalForm rE b nb →
        Relation.ReflTransGen e₁ na nb := by
    intro a b hconv
    induction hconv with
    | refl => intro na nb hna hnb; exact hnf_unique a a na nb .refl hna hnb
    | @tail c b _ hcb ih =>
      intro na nb hna hnb
      obtain ⟨nc, hnc⟩ := hnorm c
      have hnac := ih na nc hna hnc
      rcases hcb with he | hr | hr
      · exact hnac.trans (hnf_unique c b nc nb (.single he) hnc hnb)
      · exact hnac.trans (hnf_unique c c nc nb .refl hnc
          ⟨Relation.ReflTransGen.head (hfa.1 c b hr) hnb.1, hnb.2⟩)
      · exact hnac.trans (hnf_unique b b nc nb .refl
          ⟨Relation.ReflTransGen.head (hfa.1 b c hr) hnc.1, hnc.2⟩ hnb)
  intro a b hconv
  obtain ⟨na, hna⟩ := hnorm a
  obtain ⟨nb, hnb⟩ := hnorm b
  exact ⟨na, nb, hna.1, hnb.1, hconv_nf hconv na nb hna hnb⟩

end AbstractInduction

/-! ### Private positional and lifting helpers for EGTRSs -/

section EGTRSHelpers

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

private lemma replaceAt_rel_of_active_eq {μ : ReplacementMap L}
    {rel : L.Term α → L.Term α → Prop} (hprop : Term.IsMuPropagating μ rel)
    {s u₁ u₂ : L.Term α} {p : TermPos} (hp : p ∈ s.activePositions μ) (hrel : rel u₁ u₂) :
    rel (s.replaceAt p u₁) (s.replaceAt p u₂) := by
  have hp_pos : p ∈ s.positions := Term.activePositions_subset_positions μ s hp
  simpa [Term.replaceAt_replaceAt_self] using
    Term.replaceAt_rel_of_active hprop (mem_activePositions_replaceAt_self hp)
      (Term.subtermAt_replaceAt_self hp_pos) hrel

private lemma joinMod_replaceAt_of_active {μ : ReplacementMap L}
    {e r q : L.Term α → L.Term α → Prop} (he : Term.IsMuPropagating μ e)
    (hr : Term.IsMuPropagating μ r) (hq : Term.IsMuPropagating μ q) {s u₁ u₂ : L.Term α}
    {p : TermPos} (hp : p ∈ s.activePositions μ) (hjoin : Relation.JoinMod e r q u₁ u₂) :
    Relation.JoinMod e r q (s.replaceAt p u₁) (s.replaceAt p u₂) := by
  obtain ⟨v₁, v₂, h1, h2, hev⟩ := hjoin
  exact ⟨s.replaceAt p v₁, s.replaceAt p v₂,
    replaceAt_rel_of_active_eq hr hp h1, replaceAt_rel_of_active_eq hq hp h2,
    replaceAt_rel_of_active_eq he hp hev⟩

private lemma isMuPropagating_rewriteMod (R : EGTRS L α) :
    Term.IsMuPropagating R.μ (Relation.RewriteMod R.EqMod R.RewRM) := by
  intro k f ts i u hi h
  rcases Relation.rewriteMod_iff.mp h with ⟨a', b', ha, hr, hb⟩
  refine Relation.rewriteMod_iff.mpr ⟨Term.func f (Function.update ts i a'),
    Term.func f (Function.update ts i b'), R.isMuPropagating_eqMod f ts i a' hi ha, ?_, ?_⟩
  · have hstep := R.isMuPropagating_rewRM f (Function.update ts i a') i b' hi
      (by rwa [Function.update_self])
    rwa [Function.update_idem] at hstep
  · have hstep := R.isMuPropagating_eqMod f (Function.update ts i b') i u hi
      (by rwa [Function.update_self])
    rwa [Function.update_idem] at hstep

private lemma reflTransGen_rewOrientedEq_eq_eqMod (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) :
    Relation.ReflTransGen R.RewOrientedEq = R.EqMod := by
  funext s t
  exact propext (R.eqMod_iff_reflTransGen_rewOrientedEq hnodep s t).symm

private lemma isEConfluent_of_isChurchRosserModWith (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hcr : Relation.IsChurchRosserModWith R.RewOrientedEq R.RewRM R.RewRMPS) :
    R.IsEConfluent := by
  have : Std.Symm R.RewOrientedEq := R.rewOrientedEq_symm
  have heq : Relation.ReflTransGen R.RewOrientedEq = R.EqMod :=
    reflTransGen_rewOrientedEq_eq_eqMod R hnodep
  have hrm : Relation.RewriteMod (Relation.ReflTransGen R.RewOrientedEq) R.RewRM = R.RewMod := by
    rw [heq, R.rewMod_eq_rewriteMod hnodep]
  have hcrMod : Relation.IsChurchRosserMod R.RewOrientedEq R.RewRM :=
    hcr.mono (fun s t h ↦ hrm ▸ R.rewRMPS_le_rewMod s t h)
  have hconf : Relation.IsConfluentMod (Relation.ReflTransGen R.RewOrientedEq) R.RewRM :=
    hcrMod.isConfluentMod
  intro s t₁ t₂ h₁ h₂
  rw [← heq]
  rw [← hrm] at h₁ h₂ ⊢
  exact hconf s t₁ t₂ h₁ h₂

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
      | cons i q' => simp only [Term.relabel,
        Term.subtermAt_func_cons]; split <;> [exact ih _ _; rfl]
  rw [Term.mem_activeNonVarPositions_iff, Term.mem_activeNonVarPositions_iff, hact]
  refine and_congr_right fun _ ↦ ?_; simp only [Term.mem_nonVarPositions_iff, hsub]
  refine ⟨fun ⟨_, _, _, h⟩ ↦ ?_, fun ⟨k, f, ts, h⟩ ↦ ⟨k, f, fun i ↦ (ts i).relabel g,
    by rw [h]; rfl⟩⟩
  cases h0 : t.subtermAt p with
  | none => simp [h0] at h
  | some u => rw [h0] at h; cases u with
    | var _ => simp [Term.relabel] at h
    | func f' ts' => exact ⟨_, f', ts', rfl⟩

private lemma boundedJoinChain_replaceAt_of_active (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel) {s w a b : L.Term α} {p : TermPos}
    (hp : p ∈ s.activePositions R.μ) (hsub : s.subtermAt p = some w)
    (hch : BoundedJoinChain R.RewOrientedEq R.RewRM R.RewRMPS w a b) :
    BoundedJoinChain R.RewOrientedEq R.RewRM R.RewRMPS s (s.replaceAt p a) (s.replaceAt p b) := by
  have heq : Relation.ReflTransGen R.RewOrientedEq = R.EqMod :=
    reflTransGen_rewOrientedEq_eq_eqMod R hnodep
  have hprop_eq : Term.IsMuPropagating R.μ (Relation.ReflTransGen R.RewOrientedEq) :=
    heq ▸ R.isMuPropagating_eqMod
  have hprop_rt : Term.IsMuPropagating R.μ (Relation.ReflTransGen R.RewRMPS) :=
    Term.IsMuPropagating.reflTransGen R.isMuPropagating_rewRMPS
  have hprop_tg : Term.IsMuPropagating R.μ
      (Relation.TransGen (Relation.RewriteMod (Relation.ReflTransGen R.RewOrientedEq) R.RewRM)) :=
    Term.IsMuPropagating.transGen (heq ▸ isMuPropagating_rewriteMod R)
  have hself : s.replaceAt p w = s := Term.replaceAt_subtermAt_self hsub
  induction hch with
  | @single u v hjoin hu hv =>
    refine .single (joinMod_replaceAt_of_active hprop_eq hprop_rt hprop_rt hp hjoin) ?_ ?_
    · simpa [hself] using replaceAt_rel_of_active_eq hprop_tg hp hu
    · simpa [hself] using replaceAt_rel_of_active_eq hprop_tg hp hv
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end EGTRSHelpers

/-! ### Peterson–Stickel `E`-confluence criteria -/

section ConfluenceCriteria

namespace EGTRS

variable {L : Language.{u, v}} {α : Type w}

private lemma satisfies_fo_toRM_comp {R : EGTRS L α} {r r' : RewriteRule L α}
    {e : α → α} {τ : α → L.Term α}
    (hren : r' = ⟨r.lhs.relabel e, r.rhs.relabel e, r.cond.map (fun a ↦ a.relabel e)⟩)
    (hc : ∀ a ∈ r'.cond, (CondAtom.fo (a.toRM R)).Satisfies R τ) :
    ∀ a ∈ r.cond, (CondAtom.fo (a.toRM R)).Satisfies R (fun x ↦ τ (e x)) := fun a ha ↦ by
  simpa only [CondAtom.satisfies_fo_toRM_iff, RelAtom.relabel_def, RelAtom.subst_def,
    Term.subst_relabel, Function.comp_def] using
    hc (a.relabel e) (by rw [hren]; exact List.mem_map_of_mem ha)

private lemma isChurchRosserModWith_rewRMPS_of_peak_chain [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (hterm : R.IsETerminating)
    (hlccpEq : ∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hcvpEq : ∀ π ∈ R.cvpEqPS, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hpeak : Relation.IsLocallyCoherentMod R.RewOrientedEq R.RewRMPS →
      Relation.FundamentalAssumption (Relation.ReflTransGen R.RewOrientedEq) R.RewRM R.RewRMPS →
      ∀ s t t', R.RewRMPS s t → R.RewRM s t' →
        BoundedJoinChain R.RewOrientedEq R.RewRM R.RewRMPS s t t') :
    Relation.IsChurchRosserModWith R.RewOrientedEq R.RewRM R.RewRMPS := by
  have : Std.Symm R.RewOrientedEq := R.rewOrientedEq_symm
  have heq : Relation.ReflTransGen R.RewOrientedEq = R.EqMod :=
    reflTransGen_rewOrientedEq_eq_eqMod R hnodep
  have htermMod : Relation.IsTerminatingMod (Relation.ReflTransGen R.RewOrientedEq) R.RewRM := by
    rw [Relation.isTerminatingMod_iff, heq, ← R.rewMod_eq_rewriteMod hnodep]; exact hterm
  have hfa : Relation.FundamentalAssumption (Relation.ReflTransGen R.RewOrientedEq)
      R.RewRM R.RewRMPS := heq ▸ R.fundamentalAssumption_rewRMPS hnodep
  have hcoh : Relation.IsLocallyCoherentMod R.RewOrientedEq R.RewRMPS :=
    (R.isLocallyCoherentMod_rewRMPS_iff_of_isETerminating hnodep hterm).mpr ⟨hlccpEq, hcvpEq⟩
  have hcomp : ∀ s t, R.RewRMPS s t →
      ∃ s', Relation.ReflTransGen R.RewOrientedEq s s' ∧ R.RewRM s' t := fun s t h ↦ by
    rw [heq]; exact R.rewRMPS_le_comp_eqMod_rewRM hnodep h
  exact isChurchRosserModWith_of_valley_below htermMod hfa hcoh hcomp (hpeak hcoh hfa)

/-- Sufficient Peterson–Stickel Church–Rosser criterion modulo `E` with Down Conditional Pairs:
for an `E`-terminating EGTRS `R` whose `eqRel` does not depend on `rules`, modulo joinability of
`R.lccpRules`, `R.cvpRulesPS`, `R.dcpSet`, `R.lccpEqRules`, and `R.cvpEqPS` under `R.RewRMPS`
implies `Relation.IsChurchRosserModWith R.RewOrientedEq R.RewRM R.RewRMPS`. -/
public theorem isChurchRosserModWith_rewRMPS_of_lccp_cvp_dcp [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (hterm : R.IsETerminating)
    (hlccp : ∀ π ∈ R.lccpRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hcvp : ∀ π ∈ R.cvpRulesPS, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hdcp : ∀ π ∈ R.dcpSet, π.IsInnerJoinableMod R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hlccpEq : ∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hcvpEq : ∀ π ∈ R.cvpEqPS, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) :
    Relation.IsChurchRosserModWith R.RewOrientedEq R.RewRM R.RewRMPS := by
  have heq := reflTransGen_rewOrientedEq_eq_eqMod R hnodep
  have hlc := (R.isLocallyConfluentModWith_rewRMPS_rewRM_iff hnodep).mpr ⟨hlccp, hcvp, hdcp⟩
  refine isChurchRosserModWith_rewRMPS_of_peak_chain R hnodep hterm hlccpEq hcvpEq
    fun _ hfa s t t' hps hrm ↦ .single (heq ▸ hlc s t t' hps hrm) (.single (hfa.2 s t hps))
      (.single (hfa.2 s t' (hfa.1 s t' hrm)))

/-- Sufficient Peterson–Stickel `E`-confluence criterion with Down Conditional Pairs. -/
public theorem isEConfluent_of_lccp_cvp_dcp [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (hterm : R.IsETerminating)
    (hlccp : ∀ π ∈ R.lccpRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hcvp : ∀ π ∈ R.cvpRulesPS, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hdcp : ∀ π ∈ R.dcpSet, π.IsInnerJoinableMod R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hlccpEq : ∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hcvpEq : ∀ π ∈ R.cvpEqPS, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) :
    R.IsEConfluent :=
  isEConfluent_of_isChurchRosserModWith R hnodep
    (R.isChurchRosserModWith_rewRMPS_of_lccp_cvp_dcp hnodep hterm hlccp hcvp hdcp hlccpEq hcvpEq)

/-- Necessary condition for `E`-confluence (non-`E`-confluence criterion): if some pair in
`R.lccpRules ∪ R.cvpRulesPS` fails modulo joinability under `R.RewMod`, or some pair in `R.dcpSet`
fails inner modulo joinability under `R.RewMod`, then `R` is not `E`-confluent. -/
public theorem not_isEConfluent_of_nonJoinable_lccp_cvp_or_dcp [DecidableEq α] (R : EGTRS L α)
    (hnodep : ¬ R.DependsOnRules R.eqRel)
    (hfail : (∃ π ∈ R.lccpRules ∪ R.cvpRulesPS, ¬ π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewMod) (Relation.ReflTransGen R.RewMod)) ∨
      (∃ π ∈ R.dcpSet, ¬ π.IsInnerJoinableMod R R.EqMod
        (Relation.ReflTransGen R.RewMod) (Relation.ReflTransGen R.RewMod))) :
    ¬ R.IsEConfluent := by
  intro hconf
  rcases hfail with ⟨π, hπ | hπ, hnot⟩ | ⟨π, hπ, hnot⟩
  · -- Step 1: Non-joinable pair in `R.lccpRules` yields a critical `R/E`-peak.
    apply hnot
    obtain ⟨r₁, r₁', r₂, e₁, e₂, hr₁, hr₂, hren₁, r₂', hren₂, _, p, hp', sub', hsub', rfl⟩ := hπ
    refine (R.critical_psRUpPeak_iff_lccp hnodep r₁' r₂' hp'
      (Relation.JoinMod R.EqMod (Relation.ReflTransGen R.RewMod)
        (Relation.ReflTransGen R.RewMod))).mp fun τ heq hc₁ hc₂ ↦ ?_
    have hlhs₁ : r₁'.lhs.subst τ = r₁.lhs.subst (fun x ↦ τ (e₁ x)) := by
      rw [hren₁, Term.subst_relabel]; rfl
    have hrhs₁ : r₁'.rhs.subst τ = r₁.rhs.subst (fun x ↦ τ (e₁ x)) := by
      rw [hren₁, Term.subst_relabel]; rfl
    have hlhs₂ : r₂'.lhs.subst τ = r₂.lhs.subst (fun x ↦ τ (e₂ x)) := by
      rw [hren₂, Term.subst_relabel]; rfl
    have hrhs₂ : r₂'.rhs.subst τ = r₂.rhs.subst (fun x ↦ τ (e₂ x)) := by
      rw [hren₂, Term.subst_relabel]; rfl
    have hp : p ∈ r₁.lhs.activeNonVarPositions R.μ := by
      rw [hren₁] at hp'; exact (mem_activeNonVarPositions_relabel R.μ r₁.lhs e₁ p).mp hp'
    have hcond₁ := satisfies_fo_toRM_comp hren₁ hc₁
    have hcond₂ := satisfies_fo_toRM_comp hren₂ hc₂
    have hps : R.RewRMPS (r₁'.lhs.subst τ) ((r₁'.lhs.subst τ).replaceAt p (r₂'.rhs.subst τ)) := by
      rw [hlhs₁, hrhs₂]
      refine (R.rewRMPS_iff_exists_activePos hnodep _ _).mpr ⟨p,
        (Term.mem_activePositions_subst_iff R.μ r₁.lhs _ p).mpr (Or.inl hp),
        r₂, fun x ↦ τ (e₂ x), hr₂,
        ⟨sub'.subst τ, by rw [← hlhs₁]; exact Term.subtermAt_subst_of_eq hsub' τ,
          by rwa [← hlhs₂]⟩, hcond₂, rfl⟩
    have hrm : R.RewRM (r₁'.lhs.subst τ) (r₁'.rhs.subst τ) := by
      rw [hlhs₁, hrhs₁]; exact rewRM_root_of_cond hr₁ (fun x ↦ τ (e₁ x)) hcond₁
    exact hconf _ _ _ (.single (R.rewRMPS_le_rewMod _ _ hps))
      (.single (R.rewRMPS_le_rewMod _ _ (R.rewRM_le_rewRMPS _ _ hrm)))
  · -- Step 2: Non-joinable pair in `R.cvpRulesPS` yields a variable `R/E`-peak.
    apply hnot; intro τ hτ
    obtain ⟨r, hr, x, _, q, hq_act, hq_sub, x', _, rfl⟩ := hπ
    obtain ⟨hstep, hcond⟩ := (satisfiesCond_cvp_rewRMPS_iff R r x x' q τ).mp hτ
    have hq_pos : q ∈ r.lhs.positions := Term.activePositions_subset_positions R.μ r.lhs hq_act
    have hq_sub_act : q ∈ (r.lhs.subst τ).activePositions R.μ :=
      (Term.mem_activePositions_subst_iff R.μ r.lhs τ q).mpr
        (Or.inr ⟨q, [], x, ⟨hq_act, hq_sub⟩, (List.append_nil q).symm,
          Term.nil_mem_activePositions R.μ _⟩)
    have hps : R.RewRMPS (r.lhs.subst τ)
        ((r.cvp EGTRS.cvpRewPSRel (RelAtom.toRM R) x x' q).lhs.subst τ) := by
      simpa [RewriteRule.cvp_def, Term.replaceAt_subst hq_pos] using
        Term.replaceAt_rel_of_active R.isMuPropagating_rewRMPS hq_sub_act
          (Term.subtermAt_subst_of_eq hq_sub τ) hstep
    have hrm : R.RewRM (r.lhs.subst τ)
        ((r.cvp EGTRS.cvpRewPSRel (RelAtom.toRM R) x x' q).rhs.subst τ) :=
      rewRM_root_of_cond hr τ fun a ha ↦ (CondAtom.satisfies_fo_toRM_iff R a τ).mpr (hcond a ha)
    exact hconf _ _ _ (.single (R.rewRMPS_le_rewMod _ _ hps))
      (.single (R.rewRMPS_le_rewMod _ _ (R.rewRM_le_rewRMPS _ _ hrm)))
  · -- Step 3: Non-joinable pair in `R.dcpSet` yields an inner-reduction `R/E`-peak.
    apply hnot; intro τ hτ
    obtain ⟨r, hr, x, x', _, _, _, rfl⟩ := hπ
    obtain ⟨heq, hinner, hcond⟩ := (R.satisfiesInnerCond_dcp_iff hnodep r x x' τ).mp hτ
    exact hconf (τ x) (r.rhs.subst τ) (τ x')
      (.single (R.rewRMPS_le_rewMod _ _ (rewRMPS_root_of_cond hnodep hr τ heq hcond)))
      (.single (R.rewRMPS_le_rewMod _ _
        (R.rewRM_le_rewRMPS _ _ (R.innerRewRM_le_rewRM _ _ hinner))))

/-- Sufficient Peterson–Stickel Church–Rosser criterion modulo `E` without Down Conditional Pairs:
for an `E`-terminating EGTRS `R` whose `eqRel` does not depend on `rules`, modulo joinability of
`R.lccpRules`, `R.cvpRulesPS`, `R.lccpEqRules`, and `R.cvpEqPS` under `R.RewRMPS` suffices for
`Relation.IsChurchRosserModWith R.RewOrientedEq R.RewRM R.RewRMPS`. -/
public theorem isChurchRosserModWith_rewRMPS_without_dcp [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (hterm : R.IsETerminating)
    (hlccp : ∀ π ∈ R.lccpRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hcvp : ∀ π ∈ R.cvpRulesPS, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hlccpEq : ∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hcvpEq : ∀ π ∈ R.cvpEqPS, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) :
    Relation.IsChurchRosserModWith R.RewOrientedEq R.RewRM R.RewRMPS := by
  have : Std.Symm R.RewOrientedEq := R.rewOrientedEq_symm
  have : IsTrans (L.Term α) (Relation.ReflTransGen R.RewOrientedEq) :=
    ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  have heq := reflTransGen_rewOrientedEq_eq_eqMod R hnodep
  have hprop_rt : Term.IsMuPropagating R.μ (Relation.ReflTransGen R.RewRMPS) :=
    Term.IsMuPropagating.reflTransGen R.isMuPropagating_rewRMPS
  refine isChurchRosserModWith_rewRMPS_of_peak_chain R hnodep hterm hlccpEq hcvpEq
    fun hcoh hfa s t t' hps hrm ↦ ?_
  have hst : Relation.TransGen (Relation.RewriteMod (Relation.ReflTransGen R.RewOrientedEq) R.RewRM)
      s t := .single (hfa.2 s t hps)
  have hst' : Relation.TransGen
      (Relation.RewriteMod (Relation.ReflTransGen R.RewOrientedEq) R.RewRM) s t' :=
    .single (hfa.2 s t' (hfa.1 s t' hrm))
  obtain ⟨p₁, hp₁, r₁, σ₁, hr₁, ⟨w₁, hsub₁, heq₁⟩, hcond₁, rfl⟩ :=
    (R.rewRMPS_iff_exists_activePos hnodep s t).mp hps
  obtain ⟨p₂, hp₂, r₂, σ₂, hr₂, hsub₂, hcond₂, rfl⟩ :=
    (R.rewRM_iff_exists_activePos s t').mp hrm
  rcases TermPos.prefix_or_disjoint p₁ p₂ with ⟨q, rfl⟩ | ⟨q, rfl⟩ | hdisj
  · -- Step 1: `p₁ ≤ p₂`: slide local coherence along `w₁ =_E r₁.lhs.subst σ₁` and lift.
    obtain ⟨_, _, hsub1', hq⟩ := (Term.activePositions_append_iff R.μ s p₁ q).mp hp₂
    rw [hsub₁, Option.some.injEq] at hsub1'; subst hsub1'
    let u' : L.Term α := w₁.replaceAt q (r₂.rhs.subst σ₂)
    have hu'_rm : R.RewRM w₁ u' :=
      (R.rewRM_iff_exists_activePos w₁ u').mpr ⟨q, hq, r₂, σ₂, hr₂,
        by rw [← Term.subtermAt_append_of_eq hsub₁]; exact hsub₂, hcond₂, rfl⟩
    have heq₁_rtg := (R.eqMod_iff_reflTransGen_rewOrientedEq hnodep w₁ _).mp heq₁
    obtain ⟨u_end, hu_end_ps, hslide⟩ :=
      slide_step_along_eqv hfa hcoh heq₁_rtg (R.rewRM_le_rewRMPS w₁ u' hu'_rm)
    have hroot_join : Relation.JoinableMod (Relation.ReflTransGen R.RewOrientedEq)
        R.RewRMPS u_end (r₁.rhs.subst σ₁) :=
      heq ▸ R.psRUpPeak_root_joinableMod_of_lccp_cvp hnodep hlccp hcvp hr₁ hcond₁ hu_end_ps
    have hw_uend : Relation.TransGen
        (Relation.RewriteMod (Relation.ReflTransGen R.RewOrientedEq) R.RewRM) w₁ u_end :=
      .single (Relation.rewriteMod_of_eqv_left heq₁_rtg (hfa.2 _ _ hu_end_ps))
    have hw_rhs : Relation.TransGen
        (Relation.RewriteMod (Relation.ReflTransGen R.RewOrientedEq) R.RewRM)
        w₁ (r₁.rhs.subst σ₁) :=
      .single (Relation.rewriteMod_of_eqv_left heq₁_rtg
        (hfa.2 _ _ (hfa.1 _ _ (rewRM_root_of_cond hr₁ σ₁ hcond₁))))
    simpa [u', Term.replaceAt_append hsub₁] using
      boundedJoinChain_replaceAt_of_active R hnodep hp₁ hsub₁
        (hslide.trans (.single hroot_join hw_uend hw_rhs)).symm
  · -- Step 2: `p₂ ≤ p₁`: join the root PS-r-up-peak at `p₂` and lift into active context.
    obtain ⟨_, _, hsub2', hq⟩ := (Term.activePositions_append_iff R.μ s p₂ q).mp hp₁
    rw [hsub₂, Option.some.injEq] at hsub2'; subst hsub2'
    have hstep_sub : R.RewRMPS (r₂.lhs.subst σ₂)
        ((r₂.lhs.subst σ₂).replaceAt q (r₁.rhs.subst σ₁)) :=
      (R.rewRMPS_iff_exists_activePos hnodep _ _).mpr ⟨q, hq, r₁, σ₁, hr₁,
        ⟨w₁, by rw [← Term.subtermAt_append_of_eq hsub₂]; exact hsub₁, heq₁⟩, hcond₁, rfl⟩
    have hjoin : Relation.JoinableMod R.EqMod R.RewRMPS
        (s.replaceAt (p₂ ++ q) (r₁.rhs.subst σ₁)) (s.replaceAt p₂ (r₂.rhs.subst σ₂)) := by
      simpa [Term.replaceAt_append hsub₂] using
        joinMod_replaceAt_of_active R.isMuPropagating_eqMod hprop_rt hprop_rt hp₂
          (R.psRUpPeak_root_joinableMod_of_lccp_cvp hnodep hlccp hcvp hr₂ hcond₂ hstep_sub)
    exact .single (heq ▸ hjoin) hst hst'
  · -- Step 3: Disjoint positions commute directly.
    have hjoin : Relation.JoinableMod R.EqMod R.RewRMPS
        (s.replaceAt p₁ (r₁.rhs.subst σ₁)) (s.replaceAt p₂ (r₂.rhs.subst σ₂)) :=
      (R.disjoint_psRPeak_joinable hp₁ hp₂ hdisj hsub₁ hsub₂
        (rewRMPS_root_of_cond hnodep hr₁ σ₁ heq₁ hcond₁)
        (rewRM_root_of_cond hr₂ σ₂ hcond₂) rfl rfl).joinableMod
    exact .single (heq ▸ hjoin) hst hst'

/-- Sufficient Peterson–Stickel `E`-confluence criterion without Down Conditional Pairs. -/
public theorem isEConfluent_without_dcp [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (hterm : R.IsETerminating)
    (hlccp : ∀ π ∈ R.lccpRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hcvp : ∀ π ∈ R.cvpRulesPS, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hlccpEq : ∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS))
    (hcvpEq : ∀ π ∈ R.cvpEqPS, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) :
    R.IsEConfluent :=
  isEConfluent_of_isChurchRosserModWith R hnodep
    (R.isChurchRosserModWith_rewRMPS_without_dcp hnodep hterm hlccp hcvp hlccpEq hcvpEq)

/-- Under left-`μ`-homogeneity and `μ`-compatibility of all rules and oriented equations, modulo
joinability of `R.lccpRules ∪ R.lccpEqRules` under `R.RewRMPS` suffices for `E`-confluence of an
`E`-terminating EGTRS `R` without inspecting CVPs or DCPs. -/
public theorem isEConfluent_without_dcp_of_muHom_muCompat [DecidableEq α] [Infinite α]
    (R : EGTRS L α) (hnodep : ¬ R.DependsOnRules R.eqRel) (hterm : R.IsETerminating)
    (hmu : ∀ r ∈ R.rules ∪ R.orientEquations, r.IsLeftMuHomogeneous R.μ ∧ r.IsMuCompatible R.μ)
    (hlccp : ∀ π ∈ R.lccpRules ∪ R.lccpEqRules, π.IsModJoinable R R.EqMod
      (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) :
    R.IsEConfluent := by
  refine R.isEConfluent_without_dcp hnodep hterm (fun π hπ ↦ hlccp π (Or.inl hπ)) ?_
    (fun π hπ ↦ hlccp π (Or.inr hπ)) ?_
  · rintro π ⟨r, hr, x, _, p, hp_act, hp_sub, x', _, rfl⟩
    obtain ⟨hhom, hcompat⟩ := hmu r (Or.inl hr)
    exact ConditionalPair.isModJoinable_of_isJoinableRel
      ((R.cvpRulesPS_leftStrictJoinable hr hhom hcompat x' ⟨hp_act, hp_sub⟩).mono
        (fun _ _ ↦ Relation.TransGen.to_reflTransGen) le_rfl)
  · rintro π ⟨e, he, x, _, p, hp_act, hp_sub, x', _, rfl⟩
    obtain ⟨hhom, hcompat⟩ := hmu e (Or.inr he)
    exact R.cvpEqPS_joinableMod_of_muHom_muCompat hnodep he hhom hcompat x' ⟨hp_act, hp_sub⟩

end EGTRS

end ConfluenceCriteria

/-! ### Separating example failing Huet's property `γ` -/

section Witness

@[reducible] private def witFunc : ℕ → Type | 0 => Fin 2 | 1 | 2 => PUnit | _ => PEmpty

@[reducible] private def witRel : ℕ → Type | 2 => Fin 3 | _ => PEmpty

@[reducible] private def witLang : Language.{0, 0} := { Functions := witFunc, Relations := witRel }

private def witA : witLang.Term ℕ := Term.func (l := 0) (0 : Fin 2) Fin.elim0

private def witB : witLang.Term ℕ := Term.func (l := 0) (1 : Fin 2) Fin.elim0

private def witG (t : witLang.Term ℕ) : witLang.Term ℕ := Term.func (l := 1) PUnit.unit ![t]

private def witF (s t : witLang.Term ℕ) : witLang.Term ℕ := Term.func (l := 2) PUnit.unit ![s, t]

private def witEq : RewriteRule witLang ℕ := ⟨witA, witB, []⟩

private def witRule : RewriteRule witLang ℕ :=
    ⟨witF (Term.var 0) (Term.var 0), witG (Term.var 0), []⟩

private def witEGTRS : EGTRS witLang ℕ where
  eqRel := (0 : Fin 3); rewRel := (1 : Fin 3); rewsRel := (2 : Fin 3)
  distinguished_ne := ⟨fun h ↦ absurd (congrArg Fin.val h) (by decide),
    fun h ↦ absurd (congrArg Fin.val h) (by decide),
    fun h ↦ absurd (congrArg Fin.val h) (by decide)⟩
  μ := ReplacementMap.top witLang
  equations := {witEq}; clauses := ∅; clauses_head_ne := fun _ h ↦ nomatch h
  rules := {witRule}
  rules_lhs_not_var := by rintro r rfl ⟨_, hx⟩; cases hx

private lemma wit_not_dependsOnRules : ¬ witEGTRS.DependsOnRules witEGTRS.eqRel := fun hdep ↦ by
  have hgen : ∀ {k : ℕ} {r : witLang.Relations k}, witEGTRS.DependsOnRules r →
      (∃ h : k = 2, h ▸ r = witEGTRS.rewRel) ∨ (∃ h : k = 2, h ▸ r = witEGTRS.rewsRel) :=
        fun hr ↦ by
    induction hr with
    | rew => exact Or.inl ⟨rfl, rfl⟩ | rews => exact Or.inr ⟨rfl, rfl⟩
    | clause hc hb _ _ =>
      rcases hc with ⟨e, he, rfl⟩ | hcH
      · rcases he with rfl; simp [witEq] at hb
      · exact nomatch hcH
  rcases hgen hdep with ⟨_, h⟩ | ⟨_, h⟩
  · exact witEGTRS.distinguished_ne.1 h
  · exact witEGTRS.distinguished_ne.2.1 h

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  (Fin.forall_fin_two (p := fun j ↦ j = 0 ∨ j = 1)).mpr ⟨Or.inl rfl, Or.inr rfl⟩ i

private lemma wit_orient_cases {e : RewriteRule witLang ℕ} (he : e ∈ witEGTRS.orientEquations) :
    e = witEq ∨ e = ⟨witB, witA, []⟩ := by
  rw [witEGTRS.mem_orientEquations_iff] at he
  rcases he with rfl | he
  · exact Or.inl rfl
  · rcases e with ⟨l, r, c⟩
    have hl : l = witB := by simpa [witEq] using congrArg RewriteRule.rhs he
    have hr : r = witA := by simpa [witEq] using congrArg RewriteRule.lhs he
    have hc : c = [] := by simpa [witEq] using congrArg RewriteRule.cond he
    subst hl hr hc; exact Or.inr rfl

private lemma witConst_subst (c : Fin 2) (σ : ℕ → witLang.Term ℕ) :
    (Term.func (L := witLang) (l := 0) c Fin.elim0).subst σ =
      Term.func (L := witLang) (l := 0) c Fin.elim0 :=
  congrArg (Term.func (L := witLang) (l := 0) c) (funext fun i ↦ Fin.elim0 i)

private lemma witConst_relabel (c : Fin 2) (g : ℕ → ℕ) :
    (Term.func (L := witLang) (l := 0) c Fin.elim0).relabel g =
      Term.func (L := witLang) (l := 0) c Fin.elim0 :=
  congrArg (Term.func (L := witLang) (l := 0) c) (funext fun i ↦ Fin.elim0 i)

private lemma witF_relabel_subst (g : ℕ → ℕ) (τ : ℕ → witLang.Term ℕ) :
    ((witF (Term.var 0) (Term.var 0)).relabel g).subst τ = witF (τ (g 0)) (τ (g 0)) :=
  congrArg (Term.func (L := witLang) (l := 2) PUnit.unit)
    (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private lemma witG_relabel_subst (g : ℕ → ℕ) (τ : ℕ → witLang.Term ℕ) :
    ((witG (Term.var 0)).relabel g).subst τ = witG (τ (g 0)) :=
  congrArg (Term.func (L := witLang) (l := 1) PUnit.unit)
    (funext (Fin.forall_fin_one.mpr rfl))

private noncomputable def fCount : witLang.Term ℕ → ℕ
  | Term.var _ => 0
  | @Term.func _ _ 0 _ _ => 0
  | @Term.func _ _ 1 _ ts => fCount (ts 0)
  | @Term.func _ _ 2 _ ts => 1 + fCount (ts 0) + fCount (ts 1)
  | @Term.func _ _ (_ + 3) f _ => PEmpty.elim f

private lemma fCount_replaceAt_add {s u v : witLang.Term ℕ} {p : TermPos}
    (hsub : s.subtermAt p = some u) :
    fCount (s.replaceAt p v) + fCount u = fCount s + fCount v := by
  induction p generalizing s with
  | nil =>
    simp only [Term.subtermAt_nil, Option.some.injEq] at hsub; subst hsub
    simp only [Term.replaceAt_nil]; omega
  | cons i p ih =>
    cases s with
    | var _ => simp at hsub
    | @func k f ts =>
      simp only [Term.subtermAt_func_cons] at hsub
      split at hsub
      · rename_i hi
        simp only [Term.replaceAt_func_cons, hi, dite_true]
        match k, f with
        | 0, _ => omega
        | 1, PUnit.unit =>
          have hi0 : (⟨i, hi⟩ : Fin 1) = 0 := Fin.ext (by omega)
          have hsub0 : (ts 0).subtermAt p = some u := by simpa [hi0] using hsub
          simpa [fCount, hi0, Function.update_self] using ih hsub0
        | 2, PUnit.unit =>
          rcases fin2_cases ⟨i, hi⟩ with h0 | h1
          · have hsub0 : (ts 0).subtermAt p = some u := by simpa [h0] using hsub
            simp only [fCount, h0, Function.update_self,
              Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            have := ih hsub0; omega
          · have hsub1 : (ts 1).subtermAt p = some u := by simpa [h1] using hsub
            simp only [fCount, h1, Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            have := ih hsub1; omega
        | _ + 3, f => exact PEmpty.elim f
      · simp at hsub

private lemma wit_fCount_eq_of_eqMod {s t : witLang.Term ℕ} (h : witEGTRS.EqMod s t) :
    fCount t = fCount s := by
  have hrt := (witEGTRS.eqMod_iff_reflTransGen_rewOrientedEq wit_not_dependsOnRules s t).mp h
  clear h
  induction hrt with
  | refl => rfl
  | @tail u v _ huv ih =>
    obtain ⟨p, _, e, σ, he, hsub, _, rfl⟩ :=
      (witEGTRS.rewOrientedEq_iff_exists_activePos wit_not_dependsOnRules u v).mp huv
    have hadd := fCount_replaceAt_add (v := e.rhs.subst σ) hsub
    have heq0 : fCount (e.rhs.subst σ) = fCount (e.lhs.subst σ) := by
      rcases wit_orient_cases he with rfl | rfl <;> simp [witEq, witA, witB, fCount]
    omega

private lemma wit_fCount_lt_of_rewRM {s t : witLang.Term ℕ} (h : witEGTRS.RewRM s t) :
    fCount t < fCount s := by
  obtain ⟨p, _, r, σ, hr, hsub, _, rfl⟩ := (witEGTRS.rewRM_iff_exists_activePos s t).mp h
  rcases hr with rfl
  have hadd := fCount_replaceAt_add (v := witRule.rhs.subst σ) hsub
  have hlt : fCount (witRule.rhs.subst σ) < fCount (witRule.lhs.subst σ) := by
    have hl : witRule.lhs.subst σ = witF (σ 0) (σ 0) := by
      simpa [witRule, Term.relabel_id] using witF_relabel_subst id σ
    have hr' : witRule.rhs.subst σ = witG (σ 0) := by
      simpa [witRule, Term.relabel_id] using witG_relabel_subst id σ
    rw [hl, hr']; simp [witF, witG, fCount]
  omega

private lemma wit_isETerminating : witEGTRS.IsETerminating := by
  refine Subrelation.wf (fun {b a} hab ↦ ?_) (InvImage.wf fCount wellFounded_lt)
  change witEGTRS.RewMod a b at hab
  rw [witEGTRS.rewMod_eq_rewriteMod wit_not_dependsOnRules, Relation.rewriteMod_iff] at hab
  rcases hab with ⟨a', b', ha, hr, hb⟩
  change fCount b < fCount a
  rw [wit_fCount_eq_of_eqMod hb, ← wit_fCount_eq_of_eqMod ha]
  exact wit_fCount_lt_of_rewRM hr

private lemma wit_eqMod_witF_inv {u₁ u₂ v₁ v₂ : witLang.Term ℕ}
    (h : witEGTRS.EqMod (witF u₁ u₂) (witF v₁ v₂)) :
    witEGTRS.EqMod u₁ v₁ ∧ witEGTRS.EqMod u₂ v₂ := by
  have hrt := (witEGTRS.eqMod_iff_reflTransGen_rewOrientedEq wit_not_dependsOnRules _ _).mp h
  have hmk_step : ∀ {b : witLang.Term ℕ} {p' : TermPos} {e : RewriteRule witLang ℕ}
      {σ : ℕ → witLang.Term ℕ}, e ∈ witEGTRS.orientEquations →
      b.subtermAt p' = some (e.lhs.subst σ) →
      witEGTRS.EqMod b (b.replaceAt p' (e.rhs.subst σ)) := fun {b p' e σ} he hsub ↦
    (witEGTRS.eqMod_iff_reflTransGen_rewOrientedEq wit_not_dependsOnRules _ _).mpr <| .single <|
      (witEGTRS.rewOrientedEq_iff_exists_activePos wit_not_dependsOnRules _ _).mpr
        ⟨p', by
          change p' ∈ b.activePositions (ReplacementMap.top witLang)
          rw [Term.activePositions_top]; exact (Term.mem_positions_iff_exists _ _).mpr ⟨_, hsub⟩,
          e, σ, he, hsub, fun _ ha ↦ by rcases wit_orient_cases he with rfl | rfl <;>
            simp [witEq] at ha, rfl⟩
  have haux : ∀ {s t : witLang.Term ℕ}, Relation.ReflTransGen witEGTRS.RewOrientedEq s t →
      ∀ a₁ a₂, s = witF a₁ a₂ → ∃ b₁ b₂, t = witF b₁ b₂ ∧
        witEGTRS.EqMod a₁ b₁ ∧ witEGTRS.EqMod a₂ b₂ := by
    intro s t hst
    induction hst with
    | refl => intro a₁ a₂ hs; exact ⟨a₁, a₂, hs, Std.Refl.refl _, Std.Refl.refl _⟩
    | @tail x y _ hxy ih =>
      intro a₁ a₂ hs
      obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := ih a₁ a₂ hs
      obtain ⟨p, _, e, σ, he, hsub, _, rfl⟩ :=
        (witEGTRS.rewOrientedEq_iff_exists_activePos wit_not_dependsOnRules _ y).mp hxy
      cases p with
      | nil =>
        exfalso; simp only [Term.subtermAt_nil, Option.some.injEq] at hsub
        rcases wit_orient_cases he with rfl | rfl <;> simp [witEq, witA, witB, witF] at hsub
      | cons i p' =>
        simp only [witF, Term.subtermAt_func_cons] at hsub
        split at hsub
        · rename_i hi
          rcases fin2_cases ⟨i, hi⟩ with h0 | h1
          · have hsub0 : b₁.subtermAt p' = some (e.lhs.subst σ) := by simpa [h0] using hsub
            refine ⟨b₁.replaceAt p' (e.rhs.subst σ), b₂, ?_,
              trans_of witEGTRS.EqMod hb₁ (hmk_step he hsub0), hb₂⟩
            simp only [witF, Term.replaceAt_func_cons, hi, dite_true]
            congr 1; funext j; rcases fin2_cases j with rfl | rfl
            · simp [h0]
            · simp [h0, (by decide : (1 : Fin 2) ≠ 0)]
          · have hsub1 : b₂.subtermAt p' = some (e.lhs.subst σ) := by simpa [h1] using hsub
            refine ⟨b₁, b₂.replaceAt p' (e.rhs.subst σ), ?_, hb₁,
              trans_of witEGTRS.EqMod hb₂ (hmk_step he hsub1)⟩
            simp only [witF, Term.replaceAt_func_cons, hi, dite_true]
            congr 1; funext j; rcases fin2_cases j with rfl | rfl
            · simp [h1, (by decide : (0 : Fin 2) ≠ 1)]
            · simp [h1]
        · simp at hsub
  obtain ⟨b₁, b₂, hfv, h1, h2⟩ := haux hrt u₁ u₂ rfl
  have hargs : (![v₁, v₂] : Fin 2 → witLang.Term ℕ) = ![b₁, b₂] := by simpa [witF] using hfv
  have hv₁ : v₁ = b₁ := congrFun hargs 0
  have hv₂ : v₂ = b₂ := congrFun hargs 1
  exact ⟨hv₁ ▸ h1, hv₂ ▸ h2⟩

/-- Concrete `E`-terminating EGTRS over a finite signature (`E = {a = b}`, `R = {f(x, x) → g(x)}`,
and `μ = ⊤`) satisfying all hypotheses of `EGTRS.isEConfluent_without_dcp`—hence
`E`-confluent—while failing Huet's property `γ` for `R.RewRM` modulo `R.RewOrientedEq`. -/
public theorem exists_eConfluent_without_dcp_witness :
    ∃ (L : Language.{0, 0}) (R : EGTRS L ℕ),
      ¬ R.DependsOnRules R.eqRel ∧
      R.IsETerminating ∧
      (∀ π ∈ R.lccpRules, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) ∧
      (∀ π ∈ R.cvpRulesPS, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) ∧
      (∀ π ∈ R.lccpEqRules, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) ∧
      (∀ π ∈ R.cvpEqPS, π.IsModJoinable R R.EqMod
        (Relation.ReflTransGen R.RewRMPS) (Relation.ReflTransGen R.RewRMPS)) ∧
      R.IsEConfluent ∧
      ¬ Relation.HasPropertyGamma R.RewOrientedEq R.RewRM := by
  -- Step 1: Establish `μ`-homogeneity, `μ`-compatibility, and non-collapsingness of `E`.
  have hmu : ∀ r ∈ witEGTRS.rules ∪ witEGTRS.orientEquations,
      r.IsLeftMuHomogeneous witEGTRS.μ ∧ r.IsMuCompatible witEGTRS.μ := by
    intro r hr
    have hcond : r.cond = [] := by
      rcases hr with rfl | he
      · rfl
      · rcases wit_orient_cases he with rfl | rfl <;> rfl
    refine ⟨Term.isMuHomogeneous_top _, ?_, fun a ha ↦ by simp [hcond] at ha⟩
    change Disjoint (r.lhs.activeVars (ReplacementMap.top witLang))
      (r.rhs.frozenVars (ReplacementMap.top witLang))
    rw [Term.frozenVars_top]; exact disjoint_bot_right
  have hnc : RewriteRule.IsNonCollapsingSet witEGTRS.orientEquations := by
    intro e he hcol
    rcases wit_orient_cases he with rfl | rfl <;> (rcases hcol with ⟨_, h⟩; cases h)
  have hnotdef : ∀ {k : ℕ} (f : witLang.Functions k), k ≠ 0 →
      (⟨k, f⟩ : RootSymbol witLang) ∉ RewriteRule.definedSymbols witEGTRS.orientEquations := by
    rintro k f hk ⟨e, he, hroot⟩
    rcases wit_orient_cases he with rfl | rfl <;> (cases hroot; exact hk rfl)
  -- Step 2: Verify modulo joinability of `lccpRules` and infeasibility of `lccpEqRules`.
  have hlccp : ∀ π ∈ witEGTRS.lccpRules, π.IsModJoinable witEGTRS witEGTRS.EqMod
      (Relation.ReflTransGen witEGTRS.RewRMPS) (Relation.ReflTransGen witEGTRS.RewRMPS) := by
    rintro π ⟨r₁, r₁', r₂, e₁, e₂, rfl, rfl, hren₁, r₂', hren₂, _, p, hp', sub', hsub', rfl⟩
    refine (witEGTRS.critical_psRUpPeak_iff_lccp wit_not_dependsOnRules r₁' r₂' hp'
      (Relation.JoinMod witEGTRS.EqMod (Relation.ReflTransGen witEGTRS.RewRMPS)
        (Relation.ReflTransGen witEGTRS.RewRMPS))).mp fun τ heq _ _ ↦ ?_
    have hp_nil : p = [] := by
      cases p with
      | nil => rfl
      | cons i p' =>
        exfalso; obtain ⟨k, f, ts, hnv⟩ := hp'.2; rw [hren₁] at hnv
        simp only [witRule, witF, Term.relabel, Term.subtermAt_func_cons] at hnv
        split at hnv
        · rename_i hi; rcases fin2_cases ⟨i, hi⟩ with h0 | h1
          · rw [h0] at hnv; cases p' <;> simp at hnv
          · rw [h1] at hnv; cases p' <;> simp at hnv
        · simp at hnv
    subst hp_nil; simp only [Term.subtermAt_nil, Option.some.injEq] at hsub'; subst hsub'
    rw [hren₁, hren₂] at heq ⊢
    simp only [witRule, Term.replaceAt_nil, witF_relabel_subst, witG_relabel_subst] at heq ⊢
    have hxy : witEGTRS.EqMod (τ (e₁ 0)) (τ (e₂ 0)) := (wit_eqMod_witF_inv heq).1
    refine Relation.JoinableMod.of_eqv ?_
    have hprop := witEGTRS.isMuPropagating_eqMod (k := 1) PUnit.unit ![τ (e₂ 0)] 0 (τ (e₁ 0))
      (Set.mem_univ _) (symm_of witEGTRS.EqMod hxy)
    have hupd : Function.update ![τ (e₂ 0)] 0 (τ (e₁ 0)) = ![τ (e₁ 0)] :=
      funext (Fin.forall_fin_one.mpr rfl)
    rwa [hupd] at hprop
  have hlccpEq : ∀ π ∈ witEGTRS.lccpEqRules, π.IsModJoinable witEGTRS witEGTRS.EqMod
      (Relation.ReflTransGen witEGTRS.RewRMPS) (Relation.ReflTransGen witEGTRS.RewRMPS) := by
    rintro π ⟨e, r₁', r₂, e₁, e₂, he, rfl, hren₁, r₂', hren₂, _, p, hp', sub', hsub', rfl⟩
    have hr₁'_eq : r₁' = e := by
      rcases wit_orient_cases he with rfl | rfl <;>
        (rw [hren₁]; simp only [witEq, witA, witB, witConst_relabel, List.map_nil])
    subst hr₁'_eq
    have hp_nil : p = [] := by
      cases p with
      | nil => rfl
      | cons i p' =>
        exfalso; obtain ⟨k, f, ts, hnv⟩ := hp'.2
        rcases wit_orient_cases he with rfl | rfl <;> simp [witEq, witA, witB] at hnv
    subst hp_nil; simp only [Term.subtermAt_nil, Option.some.injEq] at hsub'; subst hsub'
    have hr₂'_root : r₂'.lhs.rootSymbol? = some ⟨2, PUnit.unit⟩ := by
      rw [hren₂]; simp [witRule, witF, Term.relabel]
    exact ConditionalPair.isModJoinable_of_isInfeasible
      (witEGTRS.elccp_infeasible_of_nonCollapsing_rootPos wit_not_dependsOnRules hnc he hr₂'_root
        (hnotdef (k := 2) PUnit.unit (by decide)))
  -- Step 3: Discharge `cvpRulesPS` and `cvpEqPS` via `μ`-homogeneity and deduce `E`-confluence.
  have hcvp : ∀ π ∈ witEGTRS.cvpRulesPS, π.IsModJoinable witEGTRS witEGTRS.EqMod
      (Relation.ReflTransGen witEGTRS.RewRMPS) (Relation.ReflTransGen witEGTRS.RewRMPS) := by
    rintro π ⟨r, hr, x, _, p, hp_act, hp_sub, x', _, rfl⟩
    obtain ⟨hhom, hcompat⟩ := hmu r (Or.inl hr)
    exact ConditionalPair.isModJoinable_of_isJoinableRel
      ((witEGTRS.cvpRulesPS_leftStrictJoinable hr hhom hcompat x' ⟨hp_act, hp_sub⟩).mono
        (fun _ _ ↦ Relation.TransGen.to_reflTransGen) le_rfl)
  have hcvpEq : ∀ π ∈ witEGTRS.cvpEqPS, π.IsModJoinable witEGTRS witEGTRS.EqMod
      (Relation.ReflTransGen witEGTRS.RewRMPS) (Relation.ReflTransGen witEGTRS.RewRMPS) := by
    rintro π ⟨e, he, x, _, p, hp_act, hp_sub, x', _, rfl⟩
    obtain ⟨hhom, hcompat⟩ := hmu e (Or.inr he)
    exact witEGTRS.cvpEqPS_joinableMod_of_muHom_muCompat wit_not_dependsOnRules he hhom hcompat x'
      ⟨hp_act, hp_sub⟩
  have hconf : witEGTRS.IsEConfluent :=
    witEGTRS.isEConfluent_without_dcp wit_not_dependsOnRules wit_isETerminating hlccp hcvp hlccpEq
      hcvpEq
  -- Step 4: Refute Huet's property `γ` on the cliff `g(a) ←_{RM} f(a, a) →_{E↔} f(a, b)`.
  have hnot_gamma : ¬ Relation.HasPropertyGamma witEGTRS.RewOrientedEq witEGTRS.RewRM := by
    intro hgamma
    have hrm_step : witEGTRS.RewRM (witF witA witA) (witG witA) := by
      have hroot := rewRM_root_of_cond (R := witEGTRS) (r := witRule) rfl (fun _ ↦ witA)
        (fun _ h ↦ nomatch h)
      have hf : witRule.lhs.subst (fun _ ↦ witA) = witF witA witA := by
        simpa [witRule, Term.relabel_id] using witF_relabel_subst id (fun _ ↦ witA)
      have hg : witRule.rhs.subst (fun _ ↦ witA) = witG witA := by
        simpa [witRule, Term.relabel_id] using witG_relabel_subst id (fun _ ↦ witA)
      rwa [hf, hg] at hroot
    have heq_step : witEGTRS.RewOrientedEq (witF witA witA) (witF witA witB) := by
      have hroot : witEGTRS.RewOrientedEq witA witB :=
        (witEGTRS.rewOrientedEq_iff_exists_activePos wit_not_dependsOnRules _ _).mpr
          ⟨[], Term.nil_mem_activePositions _ _, witEq, fun _ ↦ witA,
            (witEGTRS.mem_orientEquations_iff witEq).mpr (Or.inl rfl),
            (by dsimp [witEq]; rw [Term.subtermAt_nil, witA, witConst_subst]),
            (fun _ h ↦ nomatch h),
            (by dsimp [witEq]; rw [Term.replaceAt_nil, witB, witConst_subst])⟩
      have hprop := witEGTRS.isMuPropagating_rewOrientedEq (k := 2) PUnit.unit ![witA, witA] 1 witB
        (Set.mem_univ _) hroot
      have hupd : Function.update ![witA, witA] 1 witB = ![witA, witB] :=
        funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      rwa [hupd] at hprop
    obtain ⟨u, u', hgu, hfu', huu'⟩ := hgamma _ _ _ hrm_step heq_step
    have hu_eq : u = witG witA := by
      rcases Relation.ReflTransGen.cases_head hgu with rfl | ⟨v, hgv, _⟩
      · rfl
      · exfalso; have hlt := wit_fCount_lt_of_rewRM hgv; simp [witG, witA, fCount] at hlt
    have hu'_eq : u' = witF witA witB := by
      rcases Relation.ReflTransGen.cases_head hfu' with rfl | ⟨v, hfv, _⟩
      · rfl
      · exfalso
        obtain ⟨p, _, r, σ, rfl, hsub, _, _⟩ := (witEGTRS.rewRM_iff_exists_activePos _ _).mp hfv
        cases p with
        | nil =>
          simp only [Term.subtermAt_nil, Option.some.injEq] at hsub
          have hargs : (![witA, witB] : Fin 2 → witLang.Term ℕ) = ![σ 0, σ 0] := by
            have h0 : witRule.lhs.subst σ = witF (σ 0) (σ 0) := by
              simpa [witRule, Term.relabel_id] using witF_relabel_subst id σ
            rw [h0] at hsub; simpa [witF] using hsub
          have hab : witA = witB := (congrFun hargs 0).trans (congrFun hargs 1).symm
          have h01 : (0 : Fin 2) = 1 := by
            simp only [witA, witB, Term.func.injEq] at hab; exact eq_of_heq hab.2.1
          exact absurd h01 (by decide)
        | cons i p' =>
          simp only [witF, Term.subtermAt_func_cons] at hsub
          split at hsub
          · rename_i hi
            rcases fin2_cases ⟨i, hi⟩ with h0 | h1
            · rw [h0] at hsub; cases p' <;> simp [witA, witRule, witF] at hsub
            · rw [h1] at hsub; cases p' <;> simp [witB, witRule, witF] at hsub
          · simp at hsub
    subst hu_eq; subst hu'_eq
    have heq_gf : witEGTRS.EqMod (witG witA) (witF witA witB) :=
      (witEGTRS.eqMod_iff_reflTransGen_rewOrientedEq wit_not_dependsOnRules _ _).mpr huu'
    have hroot := witEGTRS.rootSymbol_eq_of_eqMod_of_nonCollapsing wit_not_dependsOnRules hnc
      (f := ⟨1, PUnit.unit⟩) rfl (hnotdef (k := 1) PUnit.unit (by decide)) heq_gf
    cases hroot
  exact ⟨witLang, witEGTRS, wit_not_dependsOnRules, wit_isETerminating, hlccp, hcvp, hlccpEq,
    hcvpEq, hconf, hnot_gamma⟩

end Witness

end FirstOrder.Language
