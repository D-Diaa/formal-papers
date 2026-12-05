module

public import PaperLib.Logic.Modal.DescriptionLogic.Syntax
public import Mathlib.Basic.Rel

/-!
# Standpoint Logic over $\mathcal{ALC}^u$: Syntax and Semantics

This module formalizes Standpoint Logic over the description logic $\mathcal{ALC}^u$ (without
individual names) under standard Lean axioms (with the syntactic translation into
$\mathsf{S5}_{\mathcal{ALC}^u}$ provided in
`PaperLib.Logic.Modal.DescriptionLogic.StandpointTranslation`):
- Boolean standpoint expressions `Standpoint.Expr` over standpoint names `S : Type u`, with
  derived connectives (`bot`, `or`, `imp`, `iff`), signatures (`sigSet`, `sig`), renaming
  `mapNames`, and evaluation `eval`.
- Standpoint concepts `Standpoint.Concept` over concept names `C`, role names `R`, and
  standpoint names `S`, with derived connectives (`bot`, `or`, `imp`, `iff`, `forallRole`,
  `forallUniv`, `dia`), signatures (`sigSet`, `sig`, `conceptNameSet`, `roleNameSet`,
  `standpointNameSet`, `conceptNames`, `roleNames`, `standpointNames`), renaming `mapNames`, and
  $\mathsf{S5}_{\mathcal{ALC}^u}$ embedding `ofALCS`.
- Standpoint concept inclusions `Standpoint.Inclusion` representing $\Box_e(C \sqsubseteq D)$,
  with signatures, renaming, and concept encoding `toConcept`.
- Constant-domain standpoint Kripke structures `Standpoint.Structure` with precisifications
  `Pi : Type w₁`, nonempty domain `D : Type w₂`, standpoint valuation `sigma`, and world-indexed
  interpretations `interpC`, `interpR`, plus universe lifting `Structure.ulift` and name pullback
  `Structure.comap`.
- Standpoint satisfaction (`Concept.Satisfies`, `Inclusion.SatisfiesWorld`, `Inclusion.Satisfies`),
  ontology entailment (`EntailsIn`, `Entails`), universe-lifting invariance, domain/world
  equivalence for inclusions, and positive/negative non-vacuity witnesses.

## Main declarations

- `Standpoint.Expr`, `Standpoint.Expr.eval`: Boolean standpoint expressions and precisification
  evaluation.
- `Standpoint.Concept`, `Standpoint.Concept.ofALCS`: standpoint concepts and embedding from
  $\mathsf{S5}_{\mathcal{ALC}^u}$.
- `Standpoint.Inclusion`, `Standpoint.Inclusion.toConcept`: standpoint inclusions and internalized
  concepts.
- `Standpoint.Structure`, `Standpoint.Structure.ulift`, `Standpoint.Structure.comap`:
  constant-domain standpoint structures and structure operations.
- `Standpoint.Concept.Satisfies`, `Standpoint.Inclusion.SatisfiesWorld`,
  `Standpoint.Inclusion.Satisfies`, `Standpoint.EntailsIn`, `Standpoint.Entails`: semantics
  and entailment for standpoint logic.
-/

@[expose] public section

universe v₁ v₂ u v w w₁ w₂

namespace Standpoint

/-- Boolean standpoint expressions over a type of primitive standpoint names `S : Type u`. -/
inductive Expr (S : Type u) : Type u where
  /-- Universal standpoint $\ast$. -/
  | star : Expr S
  /-- Primitive standpoint name $s : S$. -/
  | atom (s : S) : Expr S
  /-- Standpoint negation $\neg e$. -/
  | neg (e : Expr S) : Expr S
  /-- Standpoint conjunction $e_1 \land e_2$. -/
  | and (e₁ e₂ : Expr S) : Expr S
  deriving DecidableEq, Repr

namespace Expr

section Connectives

variable {S : Type u}

instance instInhabited : Inhabited (Expr S) := ⟨.star⟩

instance instNontrivial : Nontrivial (Expr S) := ⟨⟨.star, .neg .star, nofun⟩⟩

/-- Derived empty standpoint $\bot \coloneqq \neg \ast$. -/
def bot : Expr S := .neg .star

lemma bot_def : (bot : Expr S) = .neg .star := rfl

/-- Derived standpoint disjunction $e_1 \lor e_2 \coloneqq \neg(\neg e_1 \land \neg e_2)$. -/
def or (e₁ e₂ : Expr S) : Expr S := .neg (.and (.neg e₁) (.neg e₂))

lemma or_def (e₁ e₂ : Expr S) : e₁.or e₂ = .neg (.and (.neg e₁) (.neg e₂)) := rfl

/-- Derived standpoint implication $e_1 \to e_2 \coloneqq \neg(e_1 \land \neg e_2)$. -/
def imp (e₁ e₂ : Expr S) : Expr S := .neg (.and e₁ (.neg e₂))

lemma imp_def (e₁ e₂ : Expr S) : e₁.imp e₂ = .neg (.and e₁ (.neg e₂)) := rfl

/-- Derived standpoint equivalence
$e_1 \leftrightarrow e_2 \coloneqq (e_1 \to e_2) \land (e_2 \to e_1)$. -/
def iff (e₁ e₂ : Expr S) : Expr S := .and (e₁.imp e₂) (e₂.imp e₁)

lemma iff_def (e₁ e₂ : Expr S) : e₁.iff e₂ = .and (e₁.imp e₂) (e₂.imp e₁) := rfl

end Connectives

section Signatures

variable {S : Type u}

/-- Signature set $\mathrm{sig}(e) \subseteq S$ of primitive standpoint names in `e`. -/
def sigSet : Expr S → Set S
  | .star => ∅
  | .atom s => {s}
  | .neg e => e.sigSet
  | .and e₁ e₂ => e₁.sigSet ∪ e₂.sigSet

lemma sigSet_def (e : Expr S) :
    e.sigSet = match e with
      | .star => ∅
      | .atom s => {s}
      | .neg x => x.sigSet
      | .and x y => x.sigSet ∪ y.sigSet := by
  cases e <;> rfl

@[simp, grind =] theorem sigSet_star : (star : Expr S).sigSet = ∅ := rfl

@[simp, grind =] theorem sigSet_atom (s : S) : (atom s : Expr S).sigSet = {s} := rfl

@[simp, grind =] theorem sigSet_neg (e : Expr S) : e.neg.sigSet = e.sigSet := rfl

@[simp, grind =] theorem sigSet_and (e₁ e₂ : Expr S) :
    (e₁.and e₂).sigSet = e₁.sigSet ∪ e₂.sigSet := rfl

@[simp, grind =] theorem sigSet_bot : (bot : Expr S).sigSet = ∅ := rfl

@[simp, grind =] theorem sigSet_or (e₁ e₂ : Expr S) :
    (e₁.or e₂).sigSet = e₁.sigSet ∪ e₂.sigSet := rfl

@[simp, grind =] theorem sigSet_imp (e₁ e₂ : Expr S) :
    (e₁.imp e₂).sigSet = e₁.sigSet ∪ e₂.sigSet := rfl

@[simp, grind =] theorem sigSet_iff (e₁ e₂ : Expr S) :
    (e₁.iff e₂).sigSet = e₁.sigSet ∪ e₂.sigSet := by
  simp [iff_def, Set.union_comm]

/-- Finite signature `e.sig : Finset S` of standpoint names occurring in `e`. -/
def sig [DecidableEq S] : Expr S → Finset S
  | .star => ∅
  | .atom s => {s}
  | .neg e => e.sig
  | .and e₁ e₂ => e₁.sig ∪ e₂.sig

lemma sig_def [DecidableEq S] (e : Expr S) :
    e.sig = match e with
      | .star => ∅
      | .atom s => {s}
      | .neg x => x.sig
      | .and x y => x.sig ∪ y.sig := by
  cases e <;> rfl

@[simp, grind =] theorem sig_star [DecidableEq S] : (star : Expr S).sig = ∅ := rfl

@[simp, grind =] theorem sig_atom [DecidableEq S] (s : S) :
    (atom s : Expr S).sig = {s} := rfl

@[simp, grind =] theorem sig_neg [DecidableEq S] (e : Expr S) : e.neg.sig = e.sig := rfl

@[simp, grind =] theorem sig_and [DecidableEq S] (e₁ e₂ : Expr S) :
    (e₁.and e₂).sig = e₁.sig ∪ e₂.sig := rfl

@[simp, grind =] theorem sig_bot [DecidableEq S] : (bot : Expr S).sig = ∅ := rfl

@[simp, grind =] theorem sig_or [DecidableEq S] (e₁ e₂ : Expr S) :
    (e₁.or e₂).sig = e₁.sig ∪ e₂.sig := rfl

@[simp, grind =] theorem sig_imp [DecidableEq S] (e₁ e₂ : Expr S) :
    (e₁.imp e₂).sig = e₁.sig ∪ e₂.sig := rfl

@[simp, grind =] theorem sig_iff [DecidableEq S] (e₁ e₂ : Expr S) :
    (e₁.iff e₂).sig = e₁.sig ∪ e₂.sig := by
  simp [iff_def, Finset.union_comm]

@[simp, grind =] theorem coe_sig [DecidableEq S] (e : Expr S) :
    (e.sig : Set S) = e.sigSet := by
  induction e with
  | star | atom _ => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Equivalence between membership in `e.sigSet` and membership in `e.sig`. -/
theorem mem_sigSet_iff_mem_sig [DecidableEq S] {e : Expr S} {s : S} :
    s ∈ e.sigSet ↔ s ∈ e.sig := by
  rw [← coe_sig]; rfl

/-- Every standpoint expression uses finitely many standpoint names. -/
theorem sigSet_finite (e : Expr S) : e.sigSet.Finite := by
  classical
  rw [← coe_sig]
  exact Finset.finite_toSet e.sig

end Signatures

section Renaming

variable {S : Type u} {S' : Type v} {S'' : Type w}

/-- Functorial renaming of standpoint names `fS : S → S'` in `e`. -/
def mapNames (fS : S → S') : Expr S → Expr S'
  | .star => .star
  | .atom s => .atom (fS s)
  | .neg e => .neg (e.mapNames fS)
  | .and e₁ e₂ => .and (e₁.mapNames fS) (e₂.mapNames fS)

lemma mapNames_def (fS : S → S') (e : Expr S) :
    e.mapNames fS = match e with
      | .star => .star
      | .atom s => .atom (fS s)
      | .neg x => .neg (x.mapNames fS)
      | .and x y => .and (x.mapNames fS) (y.mapNames fS) := by
  cases e <;> rfl

@[simp, grind =] theorem mapNames_star (fS : S → S') :
    (star : Expr S).mapNames fS = .star := rfl

@[simp, grind =] theorem mapNames_atom (fS : S → S') (s : S) :
    (atom s : Expr S).mapNames fS = .atom (fS s) := rfl

@[simp, grind =] theorem mapNames_neg (fS : S → S') (e : Expr S) :
    e.neg.mapNames fS = (e.mapNames fS).neg := rfl

@[simp, grind =] theorem mapNames_and (fS : S → S') (e₁ e₂ : Expr S) :
    (e₁.and e₂).mapNames fS = (e₁.mapNames fS).and (e₂.mapNames fS) := rfl

@[simp, grind =] theorem mapNames_bot (fS : S → S') :
    (bot : Expr S).mapNames fS = bot := rfl

@[simp, grind =] theorem mapNames_or (fS : S → S') (e₁ e₂ : Expr S) :
    (e₁.or e₂).mapNames fS = (e₁.mapNames fS).or (e₂.mapNames fS) := rfl

@[simp, grind =] theorem mapNames_imp (fS : S → S') (e₁ e₂ : Expr S) :
    (e₁.imp e₂).mapNames fS = (e₁.mapNames fS).imp (e₂.mapNames fS) := rfl

@[simp, grind =] theorem mapNames_iff (fS : S → S') (e₁ e₂ : Expr S) :
    (e₁.iff e₂).mapNames fS = (e₁.mapNames fS).iff (e₂.mapNames fS) := rfl

/-- Renaming along `id` fixes every standpoint expression. -/
@[simp, grind =] theorem mapNames_id (e : Expr S) : e.mapNames id = e := by
  induction e with
  | star | atom _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Functorial composition law for `Expr.mapNames`. -/
@[simp, grind =] theorem mapNames_comp (gS : S' → S'') (fS : S → S') (e : Expr S) :
    (e.mapNames fS).mapNames gS = e.mapNames (gS ∘ fS) := by
  induction e with
  | star | atom _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Signature set of `e.mapNames fS` equals `fS '' e.sigSet`. -/
@[simp, grind =] theorem sigSet_mapNames (fS : S → S') (e : Expr S) :
    (e.mapNames fS).sigSet = fS '' e.sigSet := by
  induction e with
  | star | atom _ => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]

/-- Finite signature of `e.mapNames fS` equals `e.sig.image fS`. -/
@[simp, grind =] theorem sig_mapNames [DecidableEq S] [DecidableEq S'] (fS : S → S')
    (e : Expr S) : (e.mapNames fS).sig = e.sig.image fS := by
  induction e with
  | star | atom _ => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Finset.image_union]

end Renaming

section Evaluation

variable {S : Type u} {S' : Type v} {Pi : Type w₁}

/-- Evaluation $\sigma(e) \subseteq \Pi$ of a standpoint expression `e` under standpoint
valuation `σ : S → Set Pi`. -/
def eval (σ : S → Set Pi) : Expr S → Set Pi
  | .star => Set.univ
  | .atom s => σ s
  | .neg e => (e.eval σ)ᶜ
  | .and e₁ e₂ => e₁.eval σ ∩ e₂.eval σ

lemma eval_def (σ : S → Set Pi) (e : Expr S) :
    e.eval σ = match e with
      | .star => Set.univ
      | .atom s => σ s
      | .neg x => (x.eval σ)ᶜ
      | .and x y => x.eval σ ∩ y.eval σ := by
  cases e <;> rfl

@[simp, grind =] theorem eval_star (σ : S → Set Pi) : (star : Expr S).eval σ = Set.univ := rfl

@[simp, grind =] theorem eval_atom (σ : S → Set Pi) (s : S) :
    (atom s : Expr S).eval σ = σ s := rfl

@[simp, grind =] theorem eval_neg (σ : S → Set Pi) (e : Expr S) :
    e.neg.eval σ = (e.eval σ)ᶜ := rfl

@[simp, grind =] theorem eval_and (σ : S → Set Pi) (e₁ e₂ : Expr S) :
    (e₁.and e₂).eval σ = e₁.eval σ ∩ e₂.eval σ := rfl

@[simp, grind =] theorem eval_bot (σ : S → Set Pi) : (bot : Expr S).eval σ = ∅ := by
  simp [bot_def]

@[simp, grind =] theorem eval_or (σ : S → Set Pi) (e₁ e₂ : Expr S) :
    (e₁.or e₂).eval σ = e₁.eval σ ∪ e₂.eval σ := by
  ext π; simp [or_def]

@[simp, grind =] theorem eval_imp (σ : S → Set Pi) (e₁ e₂ : Expr S) :
    (e₁.imp e₂).eval σ = (e₁.eval σ)ᶜ ∪ e₂.eval σ := by
  ext π; simp [imp_def]

theorem mem_eval_imp_iff (σ : S → Set Pi) (e₁ e₂ : Expr S) (π : Pi) :
    π ∈ (e₁.imp e₂).eval σ ↔ (π ∈ e₁.eval σ → π ∈ e₂.eval σ) := by
  simp [imp_def, imp_iff_not_or]

@[simp, grind =] theorem mem_eval_iff_iff (σ : S → Set Pi) (e₁ e₂ : Expr S) (π : Pi) :
    π ∈ (e₁.iff e₂).eval σ ↔ (π ∈ e₁.eval σ ↔ π ∈ e₂.eval σ) := by
  rw [iff_def, eval_and, Set.mem_inter_iff, mem_eval_imp_iff, mem_eval_imp_iff]
  exact iff_iff_implies_and_implies.symm

/-- Coincidence lemma: valuations agreeing on `e.sigSet` yield the same evaluation of `e`. -/
theorem eval_congr_of_sigSet {σ₁ σ₂ : S → Set Pi} {e : Expr S}
    (h : ∀ s ∈ e.sigSet, σ₁ s = σ₂ s) : e.eval σ₁ = e.eval σ₂ := by
  induction e with
  | star => rfl
  | atom s => exact h s rfl
  | neg e ih => simp [ih fun s hs ↦ h s hs]
  | and e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ fun s hs ↦ h s (Or.inl hs)
    have h₂ := ih₂ fun s hs ↦ h s (Or.inr hs)
    simp [h₁, h₂]

/-- Renaming lemma for `Expr.eval`: evaluating `e.mapNames fS` under `σ` equals evaluating `e`
under `σ ∘ fS`. -/
@[simp, grind =] theorem eval_mapNames (σ : S' → Set Pi) (fS : S → S') (e : Expr S) :
    (e.mapNames fS).eval σ = e.eval (σ ∘ fS) := by
  induction e with
  | star | atom _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end Evaluation

end Expr

/-- Concepts of Standpoint Logic over $\mathcal{ALC}^u$ (without individual names), parametrized
by concept names `C`, role names `R`, and standpoint names `S` in `Type u`. -/
inductive Concept (C R S : Type u) : Type u where
  /-- Concept name $A$ for $A : C$. -/
  | atom (a : C) : Concept C R S
  /-- Top concept $\top$. -/
  | top : Concept C R S
  /-- Concept conjunction $C \sqcap D$. -/
  | and (c d : Concept C R S) : Concept C R S
  /-- Concept negation $\neg C$. -/
  | neg (c : Concept C R S) : Concept C R S
  /-- Existential role restriction $\exists r. C$ for $r : R$. -/
  | existsRole (r : R) (c : Concept C R S) : Concept C R S
  /-- Universal-role existential restriction $\exists U. C$. -/
  | existsUniv (c : Concept C R S) : Concept C R S
  /-- Standpoint necessity $\Box_e C$ indexed by standpoint expression `e : Expr S`. -/
  | box (e : Expr S) (c : Concept C R S) : Concept C R S
  deriving DecidableEq, Repr

namespace Concept

section Connectives

variable {C R S : Type u}

instance instInhabited : Inhabited (Concept C R S) := ⟨.top⟩

instance instNontrivial : Nontrivial (Concept C R S) := ⟨⟨.top, .neg .top, nofun⟩⟩

/-- Derived bottom concept $\bot \coloneqq \neg \top$. -/
def bot : Concept C R S := .neg .top

lemma bot_def : (bot : Concept C R S) = .neg .top := rfl

/-- Derived concept disjunction $C \sqcup D \coloneqq \neg(\neg C \sqcap \neg D)$. -/
def or (c d : Concept C R S) : Concept C R S := .neg (.and (.neg c) (.neg d))

lemma or_def (c d : Concept C R S) : c.or d = .neg (.and (.neg c) (.neg d)) := rfl

/-- Derived concept implication $C \to D \coloneqq \neg(C \sqcap \neg D)$. -/
def imp (c d : Concept C R S) : Concept C R S := .neg (.and c (.neg d))

lemma imp_def (c d : Concept C R S) : c.imp d = .neg (.and c (.neg d)) := rfl

/-- Derived concept equivalence $C \leftrightarrow D \coloneqq (C \to D) \sqcap (D \to C)$. -/
def iff (c d : Concept C R S) : Concept C R S := .and (c.imp d) (d.imp c)

lemma iff_def (c d : Concept C R S) : c.iff d = .and (c.imp d) (d.imp c) := rfl

/-- Derived universal role restriction $\forall r. C \coloneqq \neg \exists r. \neg C$. -/
def forallRole (r : R) (c : Concept C R S) : Concept C R S := .neg (.existsRole r (.neg c))

lemma forallRole_def (r : R) (c : Concept C R S) :
    forallRole r c = .neg (.existsRole r (.neg c)) := rfl

/-- Derived universal-role value restriction $\forall U. C \coloneqq \neg \exists U. \neg C$. -/
def forallUniv (c : Concept C R S) : Concept C R S := .neg (.existsUniv (.neg c))

lemma forallUniv_def (c : Concept C R S) : c.forallUniv = .neg (.existsUniv (.neg c)) := rfl

/-- Derived standpoint possibility $\Diamond_e C \coloneqq \neg \Box_e \neg C$. -/
def dia (e : Expr S) (c : Concept C R S) : Concept C R S := .neg (.box e (.neg c))

lemma dia_def (e : Expr S) (c : Concept C R S) : dia e c = .neg (.box e (.neg c)) := rfl

end Connectives

section Signatures

variable {C R S : Type u}

/-- Signature set $\mathrm{sig}(c) \subseteq C \oplus R \oplus S$ of concept, role, and
standpoint names occurring in `c`. -/
def sigSet : Concept C R S → Set (C ⊕ R ⊕ S)
  | .atom a => {Sum.inl a}
  | .top => ∅
  | .and c d => c.sigSet ∪ d.sigSet
  | .neg c => c.sigSet
  | .existsRole r c => insert (Sum.inr (Sum.inl r)) c.sigSet
  | .existsUniv c => c.sigSet
  | .box e c => (Sum.inr ∘ Sum.inr '' e.sigSet) ∪ c.sigSet

lemma sigSet_def (c : Concept C R S) :
    c.sigSet = match c with
      | .atom a => {Sum.inl a}
      | .top => ∅
      | .and x y => x.sigSet ∪ y.sigSet
      | .neg x => x.sigSet
      | .existsRole r x => insert (Sum.inr (Sum.inl r)) x.sigSet
      | .existsUniv x => x.sigSet
      | .box e x => (Sum.inr ∘ Sum.inr '' e.sigSet) ∪ x.sigSet := by
  cases c <;> rfl

@[simp, grind =] theorem sigSet_atom (a : C) :
    (atom a : Concept C R S).sigSet = {Sum.inl a} := rfl

@[simp, grind =] theorem sigSet_top : (top : Concept C R S).sigSet = ∅ := rfl

@[simp, grind =] theorem sigSet_and (c d : Concept C R S) :
    (c.and d).sigSet = c.sigSet ∪ d.sigSet := rfl

@[simp, grind =] theorem sigSet_neg (c : Concept C R S) : c.neg.sigSet = c.sigSet := rfl

@[simp, grind =] theorem sigSet_existsRole (r : R) (c : Concept C R S) :
    (existsRole r c).sigSet = insert (Sum.inr (Sum.inl r)) c.sigSet := rfl

@[simp, grind =] theorem sigSet_existsUniv (c : Concept C R S) :
    c.existsUniv.sigSet = c.sigSet := rfl

@[simp, grind =] theorem sigSet_box (e : Expr S) (c : Concept C R S) :
    (box e c).sigSet = (Sum.inr ∘ Sum.inr '' e.sigSet) ∪ c.sigSet := rfl

@[simp, grind =] theorem sigSet_bot : (bot : Concept C R S).sigSet = ∅ := rfl

@[simp, grind =] theorem sigSet_or (c d : Concept C R S) :
    (c.or d).sigSet = c.sigSet ∪ d.sigSet := rfl

@[simp, grind =] theorem sigSet_imp (c d : Concept C R S) :
    (c.imp d).sigSet = c.sigSet ∪ d.sigSet := rfl

@[simp, grind =] theorem sigSet_iff (c d : Concept C R S) :
    (c.iff d).sigSet = c.sigSet ∪ d.sigSet := by
  simp [iff_def, Set.union_comm]

@[simp, grind =] theorem sigSet_forallRole (r : R) (c : Concept C R S) :
    (forallRole r c).sigSet = insert (Sum.inr (Sum.inl r)) c.sigSet := rfl

@[simp, grind =] theorem sigSet_forallUniv (c : Concept C R S) :
    c.forallUniv.sigSet = c.sigSet := rfl

@[simp, grind =] theorem sigSet_dia (e : Expr S) (c : Concept C R S) :
    (dia e c).sigSet = (Sum.inr ∘ Sum.inr '' e.sigSet) ∪ c.sigSet := rfl

/-- Finite signature `c.sig : Finset (C ⊕ R ⊕ S)` of names occurring in `c`. -/
def sig [DecidableEq C] [DecidableEq R] [DecidableEq S] :
    Concept C R S → Finset (C ⊕ R ⊕ S)
  | .atom a => {Sum.inl a}
  | .top => ∅
  | .and c d => c.sig ∪ d.sig
  | .neg c => c.sig
  | .existsRole r c => insert (Sum.inr (Sum.inl r)) c.sig
  | .existsUniv c => c.sig
  | .box e c => e.sig.image (Sum.inr ∘ Sum.inr) ∪ c.sig

lemma sig_def [DecidableEq C] [DecidableEq R] [DecidableEq S] (c : Concept C R S) :
    c.sig = match c with
      | .atom a => {Sum.inl a}
      | .top => ∅
      | .and x y => x.sig ∪ y.sig
      | .neg x => x.sig
      | .existsRole r x => insert (Sum.inr (Sum.inl r)) x.sig
      | .existsUniv x => x.sig
      | .box e x => e.sig.image (Sum.inr ∘ Sum.inr) ∪ x.sig := by
  cases c <;> rfl

@[simp, grind =] theorem sig_atom [DecidableEq C] [DecidableEq R] [DecidableEq S] (a : C) :
    (atom a : Concept C R S).sig = {Sum.inl a} := rfl

@[simp, grind =] theorem sig_top [DecidableEq C] [DecidableEq R] [DecidableEq S] :
    (top : Concept C R S).sig = ∅ := rfl

@[simp, grind =] theorem sig_and [DecidableEq C] [DecidableEq R] [DecidableEq S]
    (c d : Concept C R S) : (c.and d).sig = c.sig ∪ d.sig := rfl

@[simp, grind =] theorem sig_neg [DecidableEq C] [DecidableEq R] [DecidableEq S]
    (c : Concept C R S) : c.neg.sig = c.sig := rfl

@[simp, grind =] theorem sig_existsRole [DecidableEq C] [DecidableEq R] [DecidableEq S]
    (r : R) (c : Concept C R S) :
    (existsRole r c).sig = insert (Sum.inr (Sum.inl r)) c.sig := rfl

@[simp, grind =] theorem sig_existsUniv [DecidableEq C] [DecidableEq R] [DecidableEq S]
    (c : Concept C R S) : c.existsUniv.sig = c.sig := rfl

@[simp, grind =] theorem sig_box [DecidableEq C] [DecidableEq R] [DecidableEq S]
    (e : Expr S) (c : Concept C R S) :
    (box e c).sig = e.sig.image (Sum.inr ∘ Sum.inr) ∪ c.sig := rfl

@[simp, grind =] theorem coe_sig [DecidableEq C] [DecidableEq R] [DecidableEq S]
    (c : Concept C R S) : (c.sig : Set (C ⊕ R ⊕ S)) = c.sigSet := by
  induction c with
  | atom _ | top => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih => simp [ih]
  | box e _ ih => simp [ih]

/-- Equivalence between membership in `c.sigSet` and membership in `c.sig`. -/
theorem mem_sigSet_iff_mem_sig [DecidableEq C] [DecidableEq R] [DecidableEq S]
    {c : Concept C R S} {x : C ⊕ R ⊕ S} : x ∈ c.sigSet ↔ x ∈ c.sig := by
  rw [← coe_sig]; rfl

/-- Every standpoint concept uses finitely many names. -/
theorem sigSet_finite (c : Concept C R S) : c.sigSet.Finite := by
  classical
  rw [← coe_sig]
  exact Finset.finite_toSet c.sig

/-- Concept-name projection of `c.sigSet`. -/
def conceptNameSet (c : Concept C R S) : Set C := Sum.inl ⁻¹' c.sigSet

lemma conceptNameSet_def (c : Concept C R S) : c.conceptNameSet = Sum.inl ⁻¹' c.sigSet := rfl

@[simp, grind =] theorem mem_conceptNameSet_iff {c : Concept C R S} {a : C} :
    a ∈ c.conceptNameSet ↔ Sum.inl a ∈ c.sigSet := Iff.rfl

/-- Role-name projection of `c.sigSet`. -/
def roleNameSet (c : Concept C R S) : Set R := (Sum.inr ∘ Sum.inl) ⁻¹' c.sigSet

lemma roleNameSet_def (c : Concept C R S) :
    c.roleNameSet = (Sum.inr ∘ Sum.inl) ⁻¹' c.sigSet := rfl

@[simp, grind =] theorem mem_roleNameSet_iff {c : Concept C R S} {r : R} :
    r ∈ c.roleNameSet ↔ Sum.inr (Sum.inl r) ∈ c.sigSet := Iff.rfl

/-- Standpoint-name projection of `c.sigSet`. -/
def standpointNameSet (c : Concept C R S) : Set S := (Sum.inr ∘ Sum.inr) ⁻¹' c.sigSet

lemma standpointNameSet_def (c : Concept C R S) :
    c.standpointNameSet = (Sum.inr ∘ Sum.inr) ⁻¹' c.sigSet := rfl

@[simp, grind =] theorem mem_standpointNameSet_iff {c : Concept C R S} {s : S} :
    s ∈ c.standpointNameSet ↔ Sum.inr (Sum.inr s) ∈ c.sigSet := Iff.rfl

/-- Finite set of concept names occurring in `c`. -/
def conceptNames [DecidableEq C] : Concept C R S → Finset C
  | .atom a => {a}
  | .top => ∅
  | .and c d => c.conceptNames ∪ d.conceptNames
  | .neg c => c.conceptNames
  | .existsRole _ c => c.conceptNames
  | .existsUniv c => c.conceptNames
  | .box _ c => c.conceptNames

lemma conceptNames_def [DecidableEq C] (c : Concept C R S) :
    c.conceptNames = match c with
      | .atom a => {a}
      | .top => ∅
      | .and x y => x.conceptNames ∪ y.conceptNames
      | .neg x => x.conceptNames
      | .existsRole _ x => x.conceptNames
      | .existsUniv x => x.conceptNames
      | .box _ x => x.conceptNames := by
  cases c <;> rfl

@[simp, grind =] theorem mem_conceptNames_iff [DecidableEq C] {c : Concept C R S} {a : C} :
    a ∈ c.conceptNames ↔ a ∈ c.conceptNameSet := by
  induction c with
  | atom _ | top => simp [conceptNames]
  | and _ _ ih₁ ih₂ => simp [conceptNames, ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih => simp [conceptNames, ih]
  | box _ _ ih => simp [conceptNames, ih]

/-- Finite set of role names occurring in `c`. -/
def roleNames [DecidableEq R] : Concept C R S → Finset R
  | .atom _ => ∅
  | .top => ∅
  | .and c d => c.roleNames ∪ d.roleNames
  | .neg c => c.roleNames
  | .existsRole r c => insert r c.roleNames
  | .existsUniv c => c.roleNames
  | .box _ c => c.roleNames

lemma roleNames_def [DecidableEq R] (c : Concept C R S) :
    c.roleNames = match c with
      | .atom _ => ∅
      | .top => ∅
      | .and x y => x.roleNames ∪ y.roleNames
      | .neg x => x.roleNames
      | .existsRole r x => insert r x.roleNames
      | .existsUniv x => x.roleNames
      | .box _ x => x.roleNames := by
  cases c <;> rfl

@[simp, grind =] theorem mem_roleNames_iff [DecidableEq R] {c : Concept C R S} {r : R} :
    r ∈ c.roleNames ↔ r ∈ c.roleNameSet := by
  induction c with
  | atom _ | top => simp [roleNames]
  | and _ _ ih₁ ih₂ => simp [roleNames, ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih => simp [roleNames, ih]
  | box _ _ ih => simp [roleNames, ih]

/-- Finite set of standpoint names occurring in `c`. -/
def standpointNames [DecidableEq S] : Concept C R S → Finset S
  | .atom _ => ∅
  | .top => ∅
  | .and c d => c.standpointNames ∪ d.standpointNames
  | .neg c => c.standpointNames
  | .existsRole _ c => c.standpointNames
  | .existsUniv c => c.standpointNames
  | .box e c => e.sig ∪ c.standpointNames

lemma standpointNames_def [DecidableEq S] (c : Concept C R S) :
    c.standpointNames = match c with
      | .atom _ => ∅
      | .top => ∅
      | .and x y => x.standpointNames ∪ y.standpointNames
      | .neg x => x.standpointNames
      | .existsRole _ x => x.standpointNames
      | .existsUniv x => x.standpointNames
      | .box e x => e.sig ∪ x.standpointNames := by
  cases c <;> rfl

@[simp, grind =] theorem mem_standpointNames_iff [DecidableEq S] {c : Concept C R S} {s : S} :
    s ∈ c.standpointNames ↔ s ∈ c.standpointNameSet := by
  induction c with
  | atom _ | top => simp [standpointNames]
  | and _ _ ih₁ ih₂ => simp [standpointNames, ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih => simp [standpointNames, ih]
  | box e _ ih => simp [standpointNames, Expr.mem_sigSet_iff_mem_sig, ih]

end Signatures

section RenamingAndEmbedding

variable {C R S : Type u} {C' R' S' : Type v} {C'' R'' S'' : Type w}

/-- Functorial renaming of concept, role, and standpoint names in a standpoint concept. -/
def mapNames (fC : C → C') (fR : R → R') (fS : S → S') :
    Concept C R S → Concept C' R' S'
  | .atom a => .atom (fC a)
  | .top => .top
  | .and c d => .and (c.mapNames fC fR fS) (d.mapNames fC fR fS)
  | .neg c => .neg (c.mapNames fC fR fS)
  | .existsRole r c => .existsRole (fR r) (c.mapNames fC fR fS)
  | .existsUniv c => .existsUniv (c.mapNames fC fR fS)
  | .box e c => .box (e.mapNames fS) (c.mapNames fC fR fS)

lemma mapNames_def (fC : C → C') (fR : R → R') (fS : S → S') (c : Concept C R S) :
    c.mapNames fC fR fS = match c with
      | .atom a => .atom (fC a)
      | .top => .top
      | .and x y => .and (x.mapNames fC fR fS) (y.mapNames fC fR fS)
      | .neg x => .neg (x.mapNames fC fR fS)
      | .existsRole r x => .existsRole (fR r) (x.mapNames fC fR fS)
      | .existsUniv x => .existsUniv (x.mapNames fC fR fS)
      | .box e x => .box (e.mapNames fS) (x.mapNames fC fR fS) := by
  cases c <;> rfl

@[simp, grind =] theorem mapNames_atom (fC : C → C') (fR : R → R') (fS : S → S') (a : C) :
    (atom a : Concept C R S).mapNames fC fR fS = .atom (fC a) := rfl

@[simp, grind =] theorem mapNames_top (fC : C → C') (fR : R → R') (fS : S → S') :
    (top : Concept C R S).mapNames fC fR fS = .top := rfl

@[simp, grind =] theorem mapNames_and (fC : C → C') (fR : R → R') (fS : S → S')
    (c d : Concept C R S) :
    (c.and d).mapNames fC fR fS = (c.mapNames fC fR fS).and (d.mapNames fC fR fS) := rfl

@[simp, grind =] theorem mapNames_neg (fC : C → C') (fR : R → R') (fS : S → S')
    (c : Concept C R S) :
    c.neg.mapNames fC fR fS = (c.mapNames fC fR fS).neg := rfl

@[simp, grind =] theorem mapNames_existsRole (fC : C → C') (fR : R → R') (fS : S → S')
    (r : R) (c : Concept C R S) :
    (existsRole r c).mapNames fC fR fS = .existsRole (fR r) (c.mapNames fC fR fS) := rfl

@[simp, grind =] theorem mapNames_existsUniv (fC : C → C') (fR : R → R') (fS : S → S')
    (c : Concept C R S) :
    c.existsUniv.mapNames fC fR fS = (c.mapNames fC fR fS).existsUniv := rfl

@[simp, grind =] theorem mapNames_box (fC : C → C') (fR : R → R') (fS : S → S')
    (e : Expr S) (c : Concept C R S) :
    (box e c).mapNames fC fR fS = .box (e.mapNames fS) (c.mapNames fC fR fS) := rfl

@[simp, grind =] theorem mapNames_bot (fC : C → C') (fR : R → R') (fS : S → S') :
    (bot : Concept C R S).mapNames fC fR fS = bot := rfl

@[simp, grind =] theorem mapNames_or (fC : C → C') (fR : R → R') (fS : S → S')
    (c d : Concept C R S) :
    (c.or d).mapNames fC fR fS = (c.mapNames fC fR fS).or (d.mapNames fC fR fS) := rfl

@[simp, grind =] theorem mapNames_imp (fC : C → C') (fR : R → R') (fS : S → S')
    (c d : Concept C R S) :
    (c.imp d).mapNames fC fR fS = (c.mapNames fC fR fS).imp (d.mapNames fC fR fS) := rfl

@[simp, grind =] theorem mapNames_iff (fC : C → C') (fR : R → R') (fS : S → S')
    (c d : Concept C R S) :
    (c.iff d).mapNames fC fR fS = (c.mapNames fC fR fS).iff (d.mapNames fC fR fS) := rfl

@[simp, grind =] theorem mapNames_forallRole (fC : C → C') (fR : R → R') (fS : S → S')
    (r : R) (c : Concept C R S) :
    (forallRole r c).mapNames fC fR fS = forallRole (fR r) (c.mapNames fC fR fS) := rfl

@[simp, grind =] theorem mapNames_forallUniv (fC : C → C') (fR : R → R') (fS : S → S')
    (c : Concept C R S) :
    c.forallUniv.mapNames fC fR fS = (c.mapNames fC fR fS).forallUniv := rfl

@[simp, grind =] theorem mapNames_dia (fC : C → C') (fR : R → R') (fS : S → S')
    (e : Expr S) (c : Concept C R S) :
    (dia e c).mapNames fC fR fS = dia (e.mapNames fS) (c.mapNames fC fR fS) := rfl

/-- Renaming along identity maps fixes every standpoint concept. -/
@[simp, grind =] theorem mapNames_id (c : Concept C R S) : c.mapNames id id id = c := by
  induction c with
  | atom _ | top => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | box _ _ ih => simp [ih]

/-- Functorial composition law for `Concept.mapNames`. -/
@[simp, grind =] theorem mapNames_comp (gC : C' → C'') (gR : R' → R'') (gS : S' → S'')
    (fC : C → C') (fR : R → R') (fS : S → S') (c : Concept C R S) :
    (c.mapNames fC fR fS).mapNames gC gR gS =
      c.mapNames (gC ∘ fC) (gR ∘ fR) (gS ∘ fS) := by
  induction c with
  | atom _ | top => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | box _ _ ih => simp [ih]

/-- Signature set of `c.mapNames fC fR fS`. -/
@[simp, grind =] theorem sigSet_mapNames (fC : C → C') (fR : R → R') (fS : S → S')
    (c : Concept C R S) :
    (c.mapNames fC fR fS).sigSet = Sum.map fC (Sum.map fR fS) '' c.sigSet := by
  induction c with
  | atom _ | top => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih => simp [ih]
  | box e _ ih =>
    simp only [mapNames_box, sigSet_box, Expr.sigSet_mapNames, ih, Set.image_union,
      Set.image_image]
    rfl

/-- Embed an $\mathsf{S5}_{\mathcal{ALC}^u}$ concept `ALCS.Concept C R` into standpoint
concepts `Concept C R S`, interpreting `.dia d` via the universal standpoint $\Diamond_\ast d$. -/
def ofALCS : ALCS.Concept C R → Concept C R S
  | .atom a => .atom a
  | .top => .top
  | .and c d => .and (ofALCS c) (ofALCS d)
  | .neg c => .neg (ofALCS c)
  | .existsRole r c => .existsRole r (ofALCS c)
  | .existsUniv c => .existsUniv (ofALCS c)
  | .dia c => dia .star (ofALCS c)

lemma ofALCS_def (c : ALCS.Concept C R) :
    (ofALCS c : Concept C R S) = match c with
      | .atom a => .atom a
      | .top => .top
      | .and x y => .and (ofALCS x) (ofALCS y)
      | .neg x => .neg (ofALCS x)
      | .existsRole r x => .existsRole r (ofALCS x)
      | .existsUniv x => .existsUniv (ofALCS x)
      | .dia x => dia .star (ofALCS x) := by
  cases c <;> rfl

@[simp, grind =] theorem ofALCS_atom (a : C) :
    (ofALCS (.atom a) : Concept C R S) = .atom a := rfl

@[simp, grind =] theorem ofALCS_top : (ofALCS .top : Concept C R S) = .top := rfl

@[simp, grind =] theorem ofALCS_and (c d : ALCS.Concept C R) :
    (ofALCS (c.and d) : Concept C R S) = (ofALCS c).and (ofALCS d) := rfl

@[simp, grind =] theorem ofALCS_neg (c : ALCS.Concept C R) :
    (ofALCS c.neg : Concept C R S) = (ofALCS c).neg := rfl

@[simp, grind =] theorem ofALCS_existsRole (r : R) (c : ALCS.Concept C R) :
    (ofALCS (.existsRole r c) : Concept C R S) = .existsRole r (ofALCS c) := rfl

@[simp, grind =] theorem ofALCS_existsUniv (c : ALCS.Concept C R) :
    (ofALCS c.existsUniv : Concept C R S) = (ofALCS c).existsUniv := rfl

@[simp, grind =] theorem ofALCS_dia (c : ALCS.Concept C R) :
    (ofALCS c.dia : Concept C R S) = dia .star (ofALCS c) := rfl

/-- Signature set of `ofALCS c` equals the image of `c.sigSet` under left-or-role embedding. -/
@[simp, grind =] theorem sigSet_ofALCS (c : ALCS.Concept C R) :
    (ofALCS c : Concept C R S).sigSet = Sum.map id Sum.inl '' c.sigSet := by
  induction c with
  | atom _ | top => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih => simp [ih]
  | dia _ ih => simp [ih]

end RenamingAndEmbedding

end Concept

/-- Standpoint concept inclusion $\Box_e(C \sqsubseteq D)$ pairing a standpoint expression
`standpoint : Expr S`, left-hand concept `lhs`, and right-hand concept `rhs`. -/
structure Inclusion (C R S : Type u) : Type u where
  /-- Conditioning standpoint expression $e$. -/
  standpoint : Expr S
  /-- Left-hand concept $C$. -/
  lhs : Concept C R S
  /-- Right-hand concept $D$. -/
  rhs : Concept C R S
  deriving DecidableEq, Repr

namespace Inclusion

section Basics

variable {C R S : Type u} {C' R' S' : Type v}

instance instInhabited : Inhabited (Inclusion C R S) := ⟨⟨.star, .top, .top⟩⟩

instance instNontrivial : Nontrivial (Inclusion C R S) :=
  ⟨⟨⟨.star, .top, .top⟩, ⟨.star, .top, .neg .top⟩, by intro h; cases h⟩⟩

/-- Signature set $\mathrm{sig}(\Box_e(C \sqsubseteq D)) \subseteq C \oplus R \oplus S$. -/
def sigSet (α : Inclusion C R S) : Set (C ⊕ R ⊕ S) :=
  (Sum.inr ∘ Sum.inr '' α.standpoint.sigSet) ∪ α.lhs.sigSet ∪ α.rhs.sigSet

lemma sigSet_def (α : Inclusion C R S) :
    α.sigSet = (Sum.inr ∘ Sum.inr '' α.standpoint.sigSet) ∪ α.lhs.sigSet ∪ α.rhs.sigSet :=
  rfl

@[simp, grind =] theorem sigSet_mk (e : Expr S) (c d : Concept C R S) :
    ({ standpoint := e, lhs := c, rhs := d } : Inclusion C R S).sigSet =
      (Sum.inr ∘ Sum.inr '' e.sigSet) ∪ c.sigSet ∪ d.sigSet := rfl

/-- Finite signature of a standpoint inclusion. -/
def sig [DecidableEq C] [DecidableEq R] [DecidableEq S] (α : Inclusion C R S) :
    Finset (C ⊕ R ⊕ S) :=
  α.standpoint.sig.image (Sum.inr ∘ Sum.inr) ∪ α.lhs.sig ∪ α.rhs.sig

lemma sig_def [DecidableEq C] [DecidableEq R] [DecidableEq S] (α : Inclusion C R S) :
    α.sig = α.standpoint.sig.image (Sum.inr ∘ Sum.inr) ∪ α.lhs.sig ∪ α.rhs.sig := rfl

@[simp, grind =] theorem coe_sig [DecidableEq C] [DecidableEq R] [DecidableEq S]
    (α : Inclusion C R S) : (α.sig : Set (C ⊕ R ⊕ S)) = α.sigSet := by
  simp [sig_def, sigSet_def, Set.union_assoc]

/-- Equivalence between membership in `α.sigSet` and membership in `α.sig`. -/
theorem mem_sigSet_iff_mem_sig [DecidableEq C] [DecidableEq R] [DecidableEq S]
    {α : Inclusion C R S} {x : C ⊕ R ⊕ S} : x ∈ α.sigSet ↔ x ∈ α.sig := by
  rw [← coe_sig]; rfl

/-- Functorial renaming on standpoint inclusions. -/
def mapNames (fC : C → C') (fR : R → R') (fS : S → S') (α : Inclusion C R S) :
    Inclusion C' R' S' :=
  ⟨α.standpoint.mapNames fS, α.lhs.mapNames fC fR fS, α.rhs.mapNames fC fR fS⟩

lemma mapNames_def (fC : C → C') (fR : R → R') (fS : S → S') (α : Inclusion C R S) :
    α.mapNames fC fR fS =
      ⟨α.standpoint.mapNames fS, α.lhs.mapNames fC fR fS, α.rhs.mapNames fC fR fS⟩ := rfl

@[simp, grind =] theorem mapNames_id (α : Inclusion C R S) :
    α.mapNames id id id = α := by
  cases α; simp [mapNames_def]

@[simp, grind =] theorem sigSet_mapNames (fC : C → C') (fR : R → R') (fS : S → S')
    (α : Inclusion C R S) :
    (α.mapNames fC fR fS).sigSet = Sum.map fC (Sum.map fR fS) '' α.sigSet := by
  simp only [mapNames_def, sigSet_def, Expr.sigSet_mapNames, Concept.sigSet_mapNames,
    Set.image_union, Set.image_image]
  rfl

/-- Internal concept encoding $\Box_e \forall U. (\neg C \sqcup D)$ of $\Box_e(C \sqsubseteq D)$.
-/
def toConcept (α : Inclusion C R S) : Concept C R S :=
  .box α.standpoint (Concept.forallUniv (α.lhs.neg.or α.rhs))

lemma toConcept_def (α : Inclusion C R S) :
    α.toConcept = .box α.standpoint (Concept.forallUniv (α.lhs.neg.or α.rhs)) := rfl

@[simp, grind =] theorem sigSet_toConcept (α : Inclusion C R S) :
    α.toConcept.sigSet = α.sigSet := by
  simp [toConcept_def, sigSet_def, Set.union_assoc]

end Basics

end Inclusion

/-- Constant-domain standpoint Kripke structure $\mathfrak{S} = (\Delta, \Pi, \sigma, \gamma)$
where $\Pi$ is a nonempty type of precisifications, $\Delta$ is a nonempty object domain,
$\sigma : S \to \mathcal{P}(\Pi)$ interprets primitive standpoints, and `interpC`, `interpR` give
the precisification-indexed $\mathcal{ALC}^u$ interpretations $\gamma(\pi)$. -/
structure Structure (C R S : Type u) : Type (max u (w₁ + 1) (w₂ + 1)) where
  /-- Set of precisifications $\Pi$. -/
  Pi : Type w₁
  /-- Constant object domain $\Delta$. -/
  D : Type w₂
  /-- Nonemptiness witness for the precisification set $\Pi$. -/
  [nonemptyPi : Nonempty Pi]
  /-- Nonemptiness witness for the object domain $\Delta$. -/
  [nonemptyD : Nonempty D]
  /-- Standpoint valuation $\sigma(s) \subseteq \Pi$. -/
  sigma : S → Set Pi
  /-- Precisification-indexed concept interpretation $A^{\gamma(\pi)} \subseteq \Delta$. -/
  interpC : Pi → C → Set D
  /-- Precisification-indexed role interpretation $r^{\gamma(\pi)} \subseteq \Delta \times \Delta$.
  -/
  interpR : Pi → R → SetRel D D

attribute [instance] Structure.nonemptyPi Structure.nonemptyD

namespace Structure

section Operations

/-- Universe lifting of a standpoint structure `M : Structure.{u, w₁, w₂} C R S` to
`Structure.{u, max w₁ v₁, max w₂ v₂} C R S`. -/
def ulift {C R S : Type u} (M : Structure.{u, w₁, w₂} C R S) :
    Structure.{u, max w₁ v₁, max w₂ v₂} C R S where
  Pi := ULift.{v₁, w₁} M.Pi
  D := ULift.{v₂, w₂} M.D
  nonemptyPi := ⟨ULift.up (Classical.arbitrary M.Pi)⟩
  nonemptyD := ⟨ULift.up (Classical.arbitrary M.D)⟩
  sigma s := {π | π.down ∈ M.sigma s}
  interpC π a := {d | d.down ∈ M.interpC π.down a}
  interpR π r := {p | (p.1.down, p.2.down) ∈ M.interpR π.down r}

lemma ulift_Pi {C R S : Type u} (M : Structure.{u, w₁, w₂} C R S) :
    (ulift.{v₁, v₂} M).Pi = ULift.{v₁, w₁} M.Pi := rfl

lemma ulift_D {C R S : Type u} (M : Structure.{u, w₁, w₂} C R S) :
    (ulift.{v₁, v₂} M).D = ULift.{v₂, w₂} M.D := rfl

@[simp, grind =] theorem mem_ulift_sigma {C R S : Type u} (M : Structure.{u, w₁, w₂} C R S)
    (s : S) (π : (M.ulift.{v₁, v₂}).Pi) :
    π ∈ (M.ulift.{v₁, v₂}).sigma s ↔ π.down ∈ M.sigma s := Iff.rfl

@[simp, grind =] theorem mem_ulift_interpC {C R S : Type u} (M : Structure.{u, w₁, w₂} C R S)
    (π : (M.ulift.{v₁, v₂}).Pi) (a : C) (d : (M.ulift.{v₁, v₂}).D) :
    d ∈ (M.ulift.{v₁, v₂}).interpC π a ↔ d.down ∈ M.interpC π.down a := Iff.rfl

@[simp, grind =] theorem mem_ulift_interpR {C R S : Type u} (M : Structure.{u, w₁, w₂} C R S)
    (π : (M.ulift.{v₁, v₂}).Pi) (r : R) (d₁ d₂ : (M.ulift.{v₁, v₂}).D) :
    (d₁, d₂) ∈ (M.ulift.{v₁, v₂}).interpR π r ↔ (d₁.down, d₂.down) ∈ M.interpR π.down r :=
  Iff.rfl

/-- Pull back a standpoint structure `M : Structure C' R' S'` along renaming maps
`fC : C → C'`, `fR : R → R'`, `fS : S → S'`. -/
def comap {C R S : Type u} {C' R' S' : Type v} (fC : C → C') (fR : R → R') (fS : S → S')
    (M : Structure.{v, w₁, w₂} C' R' S') : Structure.{u, w₁, w₂} C R S where
  Pi := M.Pi
  D := M.D
  nonemptyPi := M.nonemptyPi
  nonemptyD := M.nonemptyD
  sigma s := M.sigma (fS s)
  interpC π a := M.interpC π (fC a)
  interpR π r := M.interpR π (fR r)

lemma comap_Pi {C R S : Type u} {C' R' S' : Type v} (fC : C → C') (fR : R → R')
    (fS : S → S') (M : Structure.{v, w₁, w₂} C' R' S') :
    (M.comap fC fR fS).Pi = M.Pi := rfl

lemma comap_D {C R S : Type u} {C' R' S' : Type v} (fC : C → C') (fR : R → R')
    (fS : S → S') (M : Structure.{v, w₁, w₂} C' R' S') :
    (M.comap fC fR fS).D = M.D := rfl

@[simp, grind =] theorem comap_sigma {C R S : Type u} {C' R' S' : Type v} (fC : C → C')
    (fR : R → R') (fS : S → S') (M : Structure.{v, w₁, w₂} C' R' S') (s : S) :
    (M.comap fC fR fS).sigma s = M.sigma (fS s) := rfl

@[simp, grind =] theorem comap_interpC {C R S : Type u} {C' R' S' : Type v} (fC : C → C')
    (fR : R → R') (fS : S → S') (M : Structure.{v, w₁, w₂} C' R' S') (π : M.Pi) (a : C) :
    (M.comap fC fR fS).interpC π a = M.interpC π (fC a) := rfl

@[simp, grind =] theorem comap_interpR {C R S : Type u} {C' R' S' : Type v} (fC : C → C')
    (fR : R → R') (fS : S → S') (M : Structure.{v, w₁, w₂} C' R' S') (π : M.Pi) (r : R) :
    (M.comap fC fR fS).interpR π r = M.interpR π (fR r) := rfl

end Operations

end Structure

namespace Concept

section Satisfaction

variable {C R S : Type u} {C' R' S' : Type v}

/-- Standpoint concept satisfaction $\mathfrak{S}, \pi \models c(d)$ in a standpoint structure `M`
at precisification `π : M.Pi` and domain element `d : M.D`. -/
def Satisfies (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D) :
    Concept C R S → Prop
  | .atom a => d ∈ M.interpC π a
  | .top => True
  | .and c₁ c₂ => c₁.Satisfies M π d ∧ c₂.Satisfies M π d
  | .neg c => ¬ c.Satisfies M π d
  | .existsRole r c => ∃ d' : M.D, (d, d') ∈ M.interpR π r ∧ c.Satisfies M π d'
  | .existsUniv c => ∃ d' : M.D, c.Satisfies M π d'
  | .box e c => ∀ π' ∈ e.eval M.sigma, c.Satisfies M π' d

lemma satisfies_def (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D)
    (c : Concept C R S) :
    c.Satisfies M π d = match c with
      | .atom a => d ∈ M.interpC π a
      | .top => True
      | .and x y => x.Satisfies M π d ∧ y.Satisfies M π d
      | .neg x => ¬ x.Satisfies M π d
      | .existsRole r x => ∃ d' : M.D, (d, d') ∈ M.interpR π r ∧ x.Satisfies M π d'
      | .existsUniv x => ∃ d' : M.D, x.Satisfies M π d'
      | .box e x => ∀ π' ∈ e.eval M.sigma, x.Satisfies M π' d := by
  cases c <;> rfl

@[simp, grind =] theorem satisfies_atom (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D)
    (a : C) : (atom a : Concept C R S).Satisfies M π d ↔ d ∈ M.interpC π a := Iff.rfl

@[simp, grind =] theorem satisfies_top (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D) :
    (top : Concept C R S).Satisfies M π d ↔ True := Iff.rfl

@[simp, grind =] theorem satisfies_and (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D)
    (c₁ c₂ : Concept C R S) :
    (c₁.and c₂).Satisfies M π d ↔ c₁.Satisfies M π d ∧ c₂.Satisfies M π d := Iff.rfl

@[simp, grind =] theorem satisfies_neg (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D)
    (c : Concept C R S) : c.neg.Satisfies M π d ↔ ¬ c.Satisfies M π d := Iff.rfl

@[simp, grind =] theorem satisfies_existsRole (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi)
    (d : M.D) (r : R) (c : Concept C R S) :
    (existsRole r c).Satisfies M π d ↔
      ∃ d' : M.D, (d, d') ∈ M.interpR π r ∧ c.Satisfies M π d' := Iff.rfl

@[simp, grind =] theorem satisfies_existsUniv (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi)
    (d : M.D) (c : Concept C R S) :
    c.existsUniv.Satisfies M π d ↔ ∃ d' : M.D, c.Satisfies M π d' := Iff.rfl

@[simp, grind =] theorem satisfies_box (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D)
    (e : Expr S) (c : Concept C R S) :
    (box e c).Satisfies M π d ↔ ∀ π' ∈ e.eval M.sigma, c.Satisfies M π' d := Iff.rfl

@[simp, grind =] theorem satisfies_bot (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D) :
    (bot : Concept C R S).Satisfies M π d ↔ False := by
  simp [bot_def]

@[simp, grind =] theorem satisfies_or (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D)
    (c₁ c₂ : Concept C R S) :
    (c₁.or c₂).Satisfies M π d ↔ c₁.Satisfies M π d ∨ c₂.Satisfies M π d := by
  simp only [or_def, satisfies_neg, satisfies_and]; tauto

@[simp, grind =] theorem satisfies_imp (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D)
    (c₁ c₂ : Concept C R S) :
    (c₁.imp c₂).Satisfies M π d ↔ (c₁.Satisfies M π d → c₂.Satisfies M π d) := by
  simp only [imp_def, satisfies_neg, satisfies_and]; tauto

@[simp, grind =] theorem satisfies_iff (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D)
    (c₁ c₂ : Concept C R S) :
    (c₁.iff c₂).Satisfies M π d ↔ (c₁.Satisfies M π d ↔ c₂.Satisfies M π d) := by
  rw [iff_def, satisfies_and, satisfies_imp, satisfies_imp]
  exact iff_iff_implies_and_implies.symm

@[simp, grind =] theorem satisfies_forallRole (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi)
    (d : M.D) (r : R) (c : Concept C R S) :
    (forallRole r c).Satisfies M π d ↔
      ∀ d' : M.D, (d, d') ∈ M.interpR π r → c.Satisfies M π d' := by
  simp [forallRole_def]

@[simp, grind =] theorem satisfies_forallUniv (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi)
    (d : M.D) (c : Concept C R S) :
    c.forallUniv.Satisfies M π d ↔ ∀ d' : M.D, c.Satisfies M π d' := by
  simp [forallUniv_def]

@[simp, grind =] theorem satisfies_dia (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi) (d : M.D)
    (e : Expr S) (c : Concept C R S) :
    (dia e c).Satisfies M π d ↔ ∃ π' ∈ e.eval M.sigma, c.Satisfies M π' d := by
  simp [dia_def]

/-- Coincidence lemma for standpoint concepts: structures with identical precisification and
domain types whose valuations and interpretations agree on all names in `c.sigSet` satisfy `c`
at the exact same pairs `(π, d)`. -/
theorem satisfies_congr_of_sigSet {Pi : Type w₁} {D : Type w₂}
    [Nonempty Pi] [Nonempty D]
    {σ₁ σ₂ : S → Set Pi} {iC₁ iC₂ : Pi → C → Set D} {iR₁ iR₂ : Pi → R → SetRel D D}
    {c : Concept C R S}
    (hS : ∀ s ∈ c.standpointNameSet, σ₁ s = σ₂ s)
    (hC : ∀ a ∈ c.conceptNameSet, ∀ π : Pi, iC₁ π a = iC₂ π a)
    (hR : ∀ r ∈ c.roleNameSet, ∀ π : Pi, iR₁ π r = iR₂ π r)
    (π : Pi) (d : D) :
    c.Satisfies ⟨Pi, D, σ₁, iC₁, iR₁⟩ π d ↔ c.Satisfies ⟨Pi, D, σ₂, iC₂, iR₂⟩ π d := by
  induction c generalizing π d with
  | atom a =>
    simp only [satisfies_atom]
    rw [hC a (by simp) π]
  | top => simp
  | and c₁ c₂ ih₁ ih₂ =>
    simp only [satisfies_and]
    exact and_congr
      (ih₁ (fun s hs ↦ hS s (Or.inl hs)) (fun a ha ↦ hC a (Or.inl ha))
        (fun r hr ↦ hR r (Or.inl hr)) π d)
      (ih₂ (fun s hs ↦ hS s (Or.inr hs)) (fun a ha ↦ hC a (Or.inr ha))
        (fun r hr ↦ hR r (Or.inr hr)) π d)
  | neg c ih =>
    simp only [satisfies_neg]
    exact not_congr (ih hS hC hR π d)
  | existsRole r c ih =>
    simp only [satisfies_existsRole]
    rw [hR r (by simp) π]
    exact exists_congr fun d' ↦ and_congr_right fun _ ↦
      ih (fun s hs ↦ hS s (by simpa using hs)) (fun a ha ↦ hC a (by simpa using ha))
        (fun r' hr' ↦ hR r' (Or.inr hr')) π d'
  | existsUniv c ih =>
    simp only [satisfies_existsUniv]
    exact exists_congr fun d' ↦ ih hS hC hR π d'
  | box e c ih =>
    simp only [satisfies_box]
    have hev : e.eval σ₁ = e.eval σ₂ :=
      Expr.eval_congr_of_sigSet fun s hs ↦ hS s (Or.inl ⟨s, hs, rfl⟩)
    rw [hev]
    exact forall₂_congr fun π' _ ↦
      ih (fun s hs ↦ hS s (Or.inr hs)) (fun a ha ↦ hC a (by simpa using ha))
        (fun r hr ↦ hR r (by simpa using hr)) π' d

/-- Pullback equivalence: `c.mapNames fC fR fS` holds in `M` iff `c` holds in
`M.comap fC fR fS`. -/
@[simp, grind =] theorem satisfies_comap (fC : C → C') (fR : R → R') (fS : S → S')
    (M : Structure.{v, w₁, w₂} C' R' S') (π : M.Pi) (d : M.D) (c : Concept C R S) :
    (c.mapNames fC fR fS).Satisfies M π d ↔ c.Satisfies (M.comap fC fR fS) π d := by
  induction c generalizing π d with
  | atom a => rfl
  | top =>
    simp only [mapNames_top, satisfies_top]
    rfl
  | and c₁ c₂ ih₁ ih₂ =>
    simp only [mapNames_and, satisfies_and, ih₁ π d, ih₂ π d]
    rfl
  | neg c ih =>
    simp only [mapNames_neg, satisfies_neg, ih π d]
    rfl
  | existsRole r c ih =>
    simp only [mapNames_existsRole, satisfies_existsRole]
    exact exists_congr fun d' ↦ and_congr_right fun _ ↦ ih π d'
  | existsUniv c ih =>
    simp only [mapNames_existsUniv, satisfies_existsUniv]
    exact exists_congr fun d' ↦ ih π d'
  | box e c ih =>
    simp only [mapNames_box, satisfies_box, Expr.eval_mapNames]
    exact forall₂_congr fun π' _ ↦ ih π' d

/-- Universe lifting preserves and reflects standpoint concept satisfaction. -/
theorem satisfies_ulift_iff (M : Structure.{u, w₁, w₂} C R S)
    (π : (M.ulift.{v₁, v₂}).Pi) (d : (M.ulift.{v₁, v₂}).D) (c : Concept C R S) :
    c.Satisfies (M.ulift.{v₁, v₂}) π d ↔ c.Satisfies M π.down d.down := by
  induction c generalizing π d with
  | atom a => rfl
  | top => simp only [satisfies_top]
  | and c₁ c₂ ih₁ ih₂ =>
    simp only [satisfies_and, ih₁ π d, ih₂ π d]
  | neg c ih =>
    simp only [satisfies_neg, ih π d]
  | existsRole r c ih =>
    simp only [satisfies_existsRole, Structure.mem_ulift_interpR]
    exact ⟨fun ⟨d', hd', hc⟩ ↦ ⟨d'.down, hd', (ih π d').mp hc⟩,
      fun ⟨d', hd', hc⟩ ↦ ⟨ULift.up d', hd', (ih π (ULift.up d')).mpr hc⟩⟩
  | existsUniv c ih =>
    simp only [satisfies_existsUniv]
    exact ⟨fun ⟨d', hc⟩ ↦ ⟨d'.down, (ih π d').mp hc⟩,
      fun ⟨d', hc⟩ ↦ ⟨ULift.up d', (ih π (ULift.up d')).mpr hc⟩⟩
  | box e c ih =>
    have hmem : ∀ π' : (M.ulift.{v₁, v₂}).Pi,
        π' ∈ e.eval (M.ulift.{v₁, v₂}).sigma ↔ π'.down ∈ e.eval M.sigma := by
      intro π'
      induction e with
      | star => simp
      | atom s => simp
      | neg e ihe => simp [ihe]
      | and e₁ e₂ ihe₁ ihe₂ => simp [ihe₁, ihe₂]
    simp only [satisfies_box, hmem]
    exact ⟨fun h π' hπ' ↦ (ih (ULift.up π') d).mp (h (ULift.up π') hπ'),
      fun h π' hπ' ↦ (ih π' d).mpr (h π'.down hπ')⟩

end Satisfaction

end Concept

namespace Inclusion

section Semantics

variable {C R S : Type u} {C' R' S' : Type v}

/-- World-pointed satisfaction $\mathfrak{S}, \pi \models \Box_e(C \sqsubseteq D)$ of a standpoint
inclusion `α` in `M` at precisification `π : M.Pi`. -/
def SatisfiesWorld (M : Structure.{u, w₁, w₂} C R S) (_π : M.Pi) (α : Inclusion C R S) : Prop :=
  ∀ π' ∈ α.standpoint.eval M.sigma, ∀ d : M.D,
    α.lhs.Satisfies M π' d → α.rhs.Satisfies M π' d

lemma satisfiesWorld_def (M : Structure.{u, w₁, w₂} C R S) (π : M.Pi)
    (α : Inclusion C R S) :
    α.SatisfiesWorld M π =
      ∀ π' ∈ α.standpoint.eval M.sigma, ∀ d : M.D,
        α.lhs.Satisfies M π' d → α.rhs.Satisfies M π' d := rfl

@[simp, grind =] theorem satisfiesWorld_iff {M : Structure.{u, w₁, w₂} C R S} {π : M.Pi}
    {α : Inclusion C R S} :
    α.SatisfiesWorld M π ↔
      ∀ π' ∈ α.standpoint.eval M.sigma, ∀ d : M.D,
        α.lhs.Satisfies M π' d → α.rhs.Satisfies M π' d := Iff.rfl

/-- Structure-wide satisfaction $\mathfrak{S} \models \Box_e(C \sqsubseteq D)$ of a standpoint
inclusion `α` in `M`. -/
def Satisfies (M : Structure.{u, w₁, w₂} C R S) (α : Inclusion C R S) : Prop :=
  ∀ π' ∈ α.standpoint.eval M.sigma, ∀ d : M.D,
    α.lhs.Satisfies M π' d → α.rhs.Satisfies M π' d

lemma satisfies_def (M : Structure.{u, w₁, w₂} C R S) (α : Inclusion C R S) :
    α.Satisfies M =
      ∀ π' ∈ α.standpoint.eval M.sigma, ∀ d : M.D,
        α.lhs.Satisfies M π' d → α.rhs.Satisfies M π' d := rfl

@[simp, grind =] theorem satisfies_iff {M : Structure.{u, w₁, w₂} C R S}
    {α : Inclusion C R S} :
    α.Satisfies M ↔
      ∀ π' ∈ α.standpoint.eval M.sigma, ∀ d : M.D,
        α.lhs.Satisfies M π' d → α.rhs.Satisfies M π' d := Iff.rfl

/-- `α.SatisfiesWorld M π` is independent of `π` and equivalent to `α.Satisfies M`. -/
theorem satisfiesWorld_iff_satisfies (M : Structure.{u, w₁, w₂} C R S)
    (π : M.Pi) (α : Inclusion C R S) : α.SatisfiesWorld M π ↔ α.Satisfies M := Iff.rfl

/-- A structure `M` satisfies `α = □_e(C ⊑ D)` iff its internalized concept
`α.toConcept = □_e ∀U.(¬C ⊔ D)` is satisfied at all `(π, d)`. -/
theorem satisfies_iff_box_forallUniv (M : Structure.{u, w₁, w₂} C R S)
    (α : Inclusion C R S) :
    α.Satisfies M ↔ ∀ (π : M.Pi) (d : M.D), α.toConcept.Satisfies M π d := by
  simp only [satisfies_iff, toConcept_def, Concept.satisfies_box, Concept.satisfies_forallUniv,
    Concept.satisfies_or, Concept.satisfies_neg]
  constructor
  · intro h _ _ π' hπ' d'
    exact imp_iff_not_or.mp (h π' hπ' d')
  · intro h π' hπ' d' hC
    obtain ⟨π₀⟩ := M.nonemptyPi
    obtain ⟨d₀⟩ := M.nonemptyD
    exact (h π₀ d₀ π' hπ' d').resolve_left (not_not.mpr hC)

/-- Since `M.Pi` and `M.D` are nonempty, `α.Satisfies M` is also equivalent to satisfaction of
`α.toConcept` at some `(π, d)`. -/
theorem satisfies_iff_exists_box_forallUniv (M : Structure.{u, w₁, w₂} C R S)
    (α : Inclusion C R S) :
    α.Satisfies M ↔ ∃ (π : M.Pi) (d : M.D), α.toConcept.Satisfies M π d := by
  rw [satisfies_iff_box_forallUniv]
  obtain ⟨π₀⟩ := M.nonemptyPi
  obtain ⟨d₀⟩ := M.nonemptyD
  constructor
  · intro h; exact ⟨π₀, d₀, h π₀ d₀⟩
  · rintro ⟨π, d, h⟩ π' d'
    simpa [toConcept_def] using h

/-- Pullback equivalence for standpoint inclusions: `α.mapNames fC fR fS` holds in `M` iff `α`
holds in `M.comap fC fR fS`. -/
theorem satisfies_comap (fC : C → C') (fR : R → R') (fS : S → S')
    (M : Structure.{v, w₁, w₂} C' R' S') (α : Inclusion C R S) :
    (α.mapNames fC fR fS).Satisfies M ↔ α.Satisfies (M.comap fC fR fS) := by
  simp only [satisfies_iff, mapNames_def, Expr.eval_mapNames, Concept.satisfies_comap]
  rfl

/-- Universe lifting preserves and reflects standpoint inclusion satisfaction. -/
theorem satisfies_ulift_iff (M : Structure.{u, w₁, w₂} C R S) (α : Inclusion C R S) :
    α.Satisfies (M.ulift.{v₁, v₂}) ↔ α.Satisfies M := by
  have hmem : ∀ π' : (M.ulift.{v₁, v₂}).Pi,
      π' ∈ α.standpoint.eval (M.ulift.{v₁, v₂}).sigma ↔
        π'.down ∈ α.standpoint.eval M.sigma := by
    intro π'
    induction α.standpoint with
    | star => simp
    | atom s => simp
    | neg e ihe => simp [ihe]
    | and e₁ e₂ ihe₁ ihe₂ => simp [ihe₁, ihe₂]
  simp only [satisfies_iff, hmem, Concept.satisfies_ulift_iff]
  constructor
  · intro h π' hπ' d hC
    exact h (ULift.up π') hπ' (ULift.up d) hC
  · intro h π' hπ' d hC
    exact h π'.down hπ' d.down hC

end Semantics

end Inclusion

section Entailment

variable {C R S : Type u}

/-- Universe-parametric ontology entailment $\mathcal{O} \models_{\mathcal{S}} \alpha$ over
standpoint structures with precisifications in `Type w₁` and domains in `Type w₂`. -/
def EntailsIn (O : Set (Inclusion C R S)) (α : Inclusion C R S) : Prop :=
  ∀ M : Structure.{u, w₁, w₂} C R S, (∀ β ∈ O, β.Satisfies M) → α.Satisfies M

lemma entailsIn_def (O : Set (Inclusion C R S)) (α : Inclusion C R S) :
    EntailsIn.{u, w₁, w₂} O α =
      ∀ M : Structure.{u, w₁, w₂} C R S, (∀ β ∈ O, β.Satisfies M) → α.Satisfies M := rfl

@[simp, grind =] theorem entailsIn_iff {O : Set (Inclusion C R S)} {α : Inclusion C R S} :
    EntailsIn.{u, w₁, w₂} O α ↔
      ∀ M : Structure.{u, w₁, w₂} C R S, (∀ β ∈ O, β.Satisfies M) → α.Satisfies M := Iff.rfl

/-- Downward universe monotonicity for `Standpoint.EntailsIn` via `Structure.ulift`. -/
theorem EntailsIn.of_ulift {O : Set (Inclusion C R S)} {α : Inclusion C R S}
    (h : EntailsIn.{u, max w₁ v₁, max w₂ v₂} O α) : EntailsIn.{u, w₁, w₂} O α := by
  intro M hO
  rw [← Inclusion.satisfies_ulift_iff.{v₁, v₂} M α]
  apply h (M.ulift.{v₁, v₂})
  intro β hβ
  exact (Inclusion.satisfies_ulift_iff.{v₁, v₂} M β).mpr (hO β hβ)

/-- Canonical ontology entailment $\mathcal{O} \models_{\mathcal{S}} \alpha$ across all
standpoint structures at the carrier universe `u`. -/
def Entails (O : Set (Inclusion C R S)) (α : Inclusion C R S) : Prop :=
  EntailsIn.{u, u, u} O α

lemma entails_def (O : Set (Inclusion C R S)) (α : Inclusion C R S) :
    Entails O α =
      ∀ M : Structure.{u, u, u} C R S, (∀ β ∈ O, β.Satisfies M) → α.Satisfies M := rfl

@[simp, grind =] theorem entails_iff {O : Set (Inclusion C R S)} {α : Inclusion C R S} :
    Entails O α ↔
      ∀ M : Structure.{u, u, u} C R S, (∀ β ∈ O, β.Satisfies M) → α.Satisfies M := Iff.rfl

/-- Entailment from the empty ontology is validity across all standpoint structures. -/
theorem entails_empty_iff (α : Inclusion C R S) :
    Entails (∅ : Set (Inclusion C R S)) α ↔
      ∀ M : Structure.{u, u, u} C R S, α.Satisfies M := by
  simp

end Entailment

section Witnesses

/-- Positive and negative non-vacuity witness for standpoint modality satisfaction over `ℕ`. -/
theorem exists_structure_satisfies_and_not_satisfies_box :
    ∃ (M : Structure.{0, 0, 0} ℕ ℕ ℕ) (π : M.Pi) (d : M.D) (c₁ c₂ : Concept ℕ ℕ ℕ),
      c₁.Satisfies M π d ∧ ¬ c₂.Satisfies M π d := by
  let M : Structure.{0, 0, 0} ℕ ℕ ℕ :=
    { Pi := Bool
      D := PUnit
      nonemptyPi := ⟨true⟩
      nonemptyD := ⟨PUnit.unit⟩
      sigma := fun _ ↦ {true}
      interpC := fun b _ ↦ if b then Set.univ else ∅
      interpR := fun _ _ ↦ ∅ }
  refine ⟨M, false, PUnit.unit, .box (.atom 0) (.atom 0), .box .star (.atom 0), ?_, ?_⟩
  · simp [M]
  · intro h
    have hfalse := h false (by simp [M])
    simp [M] at hfalse

/-- Positive and negative non-vacuity witness for standpoint ontology entailment over `ℕ`. -/
theorem exists_entails_and_not_entails :
    ∃ (O : Set (Inclusion ℕ ℕ ℕ)) (α β : Inclusion ℕ ℕ ℕ),
      Entails O α ∧ ¬ Entails O β := by
  let O : Set (Inclusion ℕ ℕ ℕ) := {⟨.atom 0, .atom 0, .atom 1⟩}
  let α : Inclusion ℕ ℕ ℕ := ⟨.atom 0, .atom 0, .atom 1⟩
  let β : Inclusion ℕ ℕ ℕ := ⟨.star, .atom 0, .atom 1⟩
  refine ⟨O, α, β, ?_, ?_⟩
  · intro M hO
    exact hO α (by simp [O, α])
  · intro h
    let M : Structure.{0, 0, 0} ℕ ℕ ℕ :=
      { Pi := Bool
        D := PUnit
        nonemptyPi := ⟨true⟩
        nonemptyD := ⟨PUnit.unit⟩
        sigma := fun _ ↦ {true}
        interpC := fun b a ↦ if b then Set.univ else (if a = 0 then Set.univ else ∅)
        interpR := fun _ _ ↦ ∅ }
    have hβ := h M (by
      intro γ hγ
      simp only [O, Set.mem_singleton_iff] at hγ
      subst hγ
      simp [M])
    have hfalse := hβ false (by simp [β]) PUnit.unit (by simp [β, M])
    simp [β, M] at hfalse

end Witnesses

end Standpoint
