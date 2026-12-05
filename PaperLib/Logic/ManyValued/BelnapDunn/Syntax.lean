module

public import PaperLib.Order.Lattice.BelnapBilattice
public import Mathlib.Data.Fintype.Sum

/-!
# Belnap–Dunn Syntax, Algebraic and Frame Semantics, and Hilbert Calculi

This module develops the foundational syntax, algebraic semantics, relational double-valuation
frame semantics, and Hilbert-style consecution calculi for Belnap–Dunn logic ($\mathsf{BD}$, also
known as First-Degree Entailment) and its constant-enriched extension $\mathsf{BD}^*$ with $\top$
and $\bot$:

1. **Conflation on `BelnapFour`** (`BelnapFour.conf`): the truth-order involution automorphism
   swapping `BelnapFour.b` and `BelnapFour.n` while fixing `BelnapFour.t` and `BelnapFour.f`.
2. **Literals and Formulas** (`Lit`, `BDFormula`, `BDStarFormula`): signed literals with `Lit.flip`,
   `Lit.var`, and finite enumeration; constant-free formulas `BDFormula` and bounded formulas
   `BDStarFormula` with `BDFormula.toBDStar`, `vars`, `lits`, `map`, and `bind`.
3. **Algebraic and Frame Semantics** (`evalInvLattice`, `evalDeMorgan`, `evalBelnap`, `BDModel`,
   `posSupport`, `negSupport`, `posExt`, `negExt`, `ValidConseq`, `PosConseq`): evaluation in
   involution lattices and De Morgan algebras, double-valuation frame semantics, and equivalence of
   two-sided sequent validity with positive-support preservation alone and with single-world
   `BelnapFour` evaluation via conflation (`BDModel.conflate` / `BelnapFour.conf`).
4. **Hilbert-Style Consecution Calculi** (`BDDeriv`, `BDEquiv`, `BDStarDeriv`, `BDStarEquiv`):
   Hilbert-style consecution calculi for $\mathsf{BD}$ and $\mathsf{BD}^*$ with reflexivity, cut,
   disjunction elimination (`orElim`), distributive lattice rules, double negation, and De Morgan
   schemas, together with derived structural and logical rules.

## Main declarations

- `BelnapFour.conf`: conflation automorphism on `BelnapFour`.
- `Lit`, `Lit.flip`, `Lit.var`, `Lit.equivSum`, `Lit.toBDFormula`, `Lit.toBDStarFormula`.
- `BDFormula`, `BDStarFormula`, `BDFormula.toBDStar`, `BDFormula.vars`, `BDFormula.lits`,
  `BDFormula.map`, `BDFormula.bind`, `BDStarFormula.vars`, `BDStarFormula.lits`,
  `BDStarFormula.map`, `BDStarFormula.bind`.
- `BDFormula.evalInvLattice`, `BDFormula.evalBelnap`, `BDStarFormula.evalDeMorgan`,
  `BDStarFormula.evalBelnap`.
- `BDModel`, `BDModel.conflate`, `BDFormula.posSupport`, `BDFormula.negSupport`,
  `BDFormula.posExt`, `BDFormula.negExt`, `BDFormula.ValidConseq`, `BDFormula.PosConseq`,
  `BDFormula.validConseq_iff_posConseq`, `BDFormula.validConseq_iff_belnapFour`,
  `BDStarFormula.posSupport`, `BDStarFormula.negSupport`, `BDStarFormula.ValidConseq`,
  `BDStarFormula.validConseq_iff_posConseq`, `BDStarFormula.validConseq_iff_belnapFour`.
- `BDDeriv`, `BDEquiv`, `BDStarDeriv`, `BDStarEquiv`.
-/

@[expose] public section

/-! ### Conflation Automorphism on `BelnapFour` -/

namespace BelnapFour

/-- Conflation on `BelnapFour`: swaps `BelnapFour.b` and `BelnapFour.n` while fixing
`BelnapFour.t` and `BelnapFour.f`. -/
def conf (x : BelnapFour) : BelnapFour := ofBool (!(toBoolPair x).2) (!(toBoolPair x).1)

lemma conf_def (x : BelnapFour) : conf x = ofBool (!(toBoolPair x).2) (!(toBoolPair x).1) := rfl

@[simp, grind =] lemma conf_f : conf .f = .f := rfl

@[simp, grind =] lemma conf_n : conf .n = .b := rfl

@[simp, grind =] lemma conf_b : conf .b = .n := rfl

@[simp, grind =] lemma conf_t : conf .t = .t := rfl

@[simp, grind =] lemma conf_conf (x : BelnapFour) : conf (conf x) = x := by cases x <;> rfl

@[simp, grind =] lemma toBoolPair_conf (x : BelnapFour) :
    toBoolPair (conf x) = (!(toBoolPair x).2, !(toBoolPair x).1) := by cases x <;> rfl

@[simp, grind =] lemma conf_neg (x : BelnapFour) : conf (neg x) = neg (conf x) := by
  cases x <;> rfl

@[simp, grind =] lemma conf_inf (x y : BelnapFour) : conf (x ⊓ y) = conf x ⊓ conf y := by
  cases x <;> cases y <;> rfl

@[simp, grind =] lemma conf_sup (x y : BelnapFour) : conf (x ⊔ y) = conf x ⊔ conf y := by
  cases x <;> cases y <;> rfl

@[grind =] lemma conf_le_conf_iff (x y : BelnapFour) : conf x ≤ conf y ↔ x ≤ y := by
  cases x <;> cases y <;> decide

@[grind =] lemma isDesignated_conf_iff (x : BelnapFour) :
    (conf x).IsDesignated ↔ ¬ (neg x).IsDesignated := by cases x <;> decide

end BelnapFour

/-! ### Literals and Belnap–Dunn Syntax -/

namespace BelnapDunn

/-- Signed propositional literals over a variable type `V`. -/
inductive Lit (V : Type*) : Type _ where
  /-- Positive literal `v`. -/ | pos (v : V) : Lit V
  /-- Negative literal `¬v`. -/ | neg (v : V) : Lit V
  deriving DecidableEq

namespace Lit
section Basic
variable {V : Type*}

/-- Complementing (flipping) the polarity of a signed literal. -/
def flip : Lit V → Lit V | .pos v => .neg v | .neg v => .pos v

lemma flip_def (l : Lit V) :
    l.flip = Lit.casesOn l (fun v ↦ Lit.neg v) (fun v ↦ Lit.pos v) := by cases l <;> rfl

@[simp, grind =] lemma flip_pos (v : V) : (Lit.pos v).flip = .neg v := rfl

@[simp, grind =] lemma flip_neg (v : V) : (Lit.neg v).flip = .pos v := rfl

@[simp, grind =] lemma flip_flip (l : Lit V) : l.flip.flip = l := by cases l <;> rfl

/-- `Lit.flip` is injective. -/
theorem flip_injective : Function.Injective (flip : Lit V → Lit V) :=
  Function.LeftInverse.injective flip_flip

@[simp, grind =] lemma flip_inj {l₁ l₂ : Lit V} : l₁.flip = l₂.flip ↔ l₁ = l₂ :=
  flip_injective.eq_iff

@[simp] lemma flip_ne_self (l : Lit V) : l.flip ≠ l := by cases l <;> simp

/-- Underlying propositional variable of a literal. -/
def var : Lit V → V | .pos v => v | .neg v => v

lemma var_def (l : Lit V) : l.var = Lit.casesOn l id id := by cases l <;> rfl

@[simp, grind =] lemma var_pos (v : V) : (Lit.pos v).var = v := rfl

@[simp, grind =] lemma var_neg (v : V) : (Lit.neg v).var = v := rfl

@[simp, grind =] lemma var_flip (l : Lit V) : l.flip.var = l.var := by cases l <;> rfl

/-- Canonical equivalence between `Lit V` and `V ⊕ V`. -/
def equivSum : Lit V ≃ V ⊕ V where
  toFun | .pos v => .inl v | .neg v => .inr v
  invFun | .inl v => .pos v | .inr v => .neg v
  left_inv l := by cases l <;> rfl
  right_inv x := by cases x <;> rfl

@[simp, grind =] lemma equivSum_pos (v : V) : equivSum (.pos v) = .inl v := rfl

@[simp, grind =] lemma equivSum_neg (v : V) : equivSum (.neg v) = .inr v := rfl

@[simp, grind =] lemma equivSum_symm_inl (v : V) : equivSum.symm (.inl v) = .pos v := rfl

@[simp, grind =] lemma equivSum_symm_inr (v : V) : equivSum.symm (.inr v) = .neg v := rfl

/-- Finite enumeration of `Lit V` when `V` is finite. -/
instance instFintype [Fintype V] : Fintype (Lit V) := Fintype.ofEquiv (V ⊕ V) equivSum.symm

/-- Cardinality of `Lit V` is `2 * Fintype.card V` when `V` is finite. -/
lemma card [Fintype V] : Fintype.card (Lit V) = 2 * Fintype.card V := by
  rw [Fintype.card_congr equivSum, Fintype.card_sum, two_mul]

end Basic
end Lit

/-- Constant-free Belnap–Dunn propositional formulas (`BD`) over variables `V`. -/
inductive BDFormula (V : Type*) : Type _ where
  /-- Atomic propositional variable. -/ | var (v : V) : BDFormula V
  /-- De Morgan negation. -/ | neg (φ : BDFormula V) : BDFormula V
  /-- Binary conjunction. -/ | and (φ ψ : BDFormula V) : BDFormula V
  /-- Binary disjunction. -/ | or (φ ψ : BDFormula V) : BDFormula V
  deriving DecidableEq

/-- Bounded Belnap–Dunn propositional formulas (`BD*`) over variables `V`, extending `BD` with
verum `top` (`⊤`) and falsum `bot` (`⊥`). -/
inductive BDStarFormula (V : Type*) : Type _ where
  /-- Atomic propositional variable. -/ | var (v : V) : BDStarFormula V
  /-- Verum constant `⊤`. -/ | top : BDStarFormula V
  /-- Falsum constant `⊥`. -/ | bot : BDStarFormula V
  /-- De Morgan negation. -/ | neg (φ : BDStarFormula V) : BDStarFormula V
  /-- Binary conjunction. -/ | and (φ ψ : BDStarFormula V) : BDStarFormula V
  /-- Binary disjunction. -/ | or (φ ψ : BDStarFormula V) : BDStarFormula V
  deriving DecidableEq

namespace BDStarFormula
/-- `BDStarFormula V` is inhabited by `BDStarFormula.bot`. -/
instance instInhabited {V : Type*} : Inhabited (BDStarFormula V) := ⟨.bot⟩

/-- `BDStarFormula.bot` and `BDStarFormula.top` are distinct. -/
theorem bot_ne_top {V : Type*} : (bot : BDStarFormula V) ≠ top := nofun

/-- `BDStarFormula V` is nontrivial for every variable type `V`. -/
instance instNontrivial {V : Type*} : Nontrivial (BDStarFormula V) := ⟨⟨bot, top, bot_ne_top⟩⟩
end BDStarFormula

namespace Lit

/-- Embed a signed literal as a `BDFormula V`. -/
def toBDFormula {V : Type*} : Lit V → BDFormula V
  | .pos v => BDFormula.var v
  | .neg v => (BDFormula.var v).neg

lemma toBDFormula_def {V : Type*} (l : Lit V) :
    l.toBDFormula = Lit.casesOn l BDFormula.var (fun v ↦ (BDFormula.var v).neg) := by
  cases l <;> rfl

@[simp, grind =] lemma toBDFormula_pos {V : Type*} (v : V) :
    (Lit.pos v).toBDFormula = BDFormula.var v := rfl

@[simp, grind =] lemma toBDFormula_neg {V : Type*} (v : V) :
    (Lit.neg v).toBDFormula = (BDFormula.var v).neg := rfl

theorem toBDFormula_injective {V : Type*} :
    Function.Injective (toBDFormula : Lit V → BDFormula V) := by
  intro l₁ l₂ h
  cases l₁ <;> cases l₂ <;> simp only [toBDFormula_pos, toBDFormula_neg] at h
  · exact congrArg pos (BDFormula.var.inj h)
  · cases h
  · cases h
  · exact congrArg neg (BDFormula.var.inj (BDFormula.neg.inj h))

@[simp] lemma toBDFormula_inj {V : Type*} {l₁ l₂ : Lit V} :
    l₁.toBDFormula = l₂.toBDFormula ↔ l₁ = l₂ := toBDFormula_injective.eq_iff

/-- Embed a signed literal as a `BDStarFormula V`. -/
def toBDStarFormula {V : Type*} : Lit V → BDStarFormula V
  | .pos v => BDStarFormula.var v
  | .neg v => (BDStarFormula.var v).neg

lemma toBDStarFormula_def {V : Type*} (l : Lit V) :
    l.toBDStarFormula = Lit.casesOn l BDStarFormula.var (fun v ↦ (BDStarFormula.var v).neg) := by
  cases l <;> rfl

@[simp, grind =] lemma toBDStarFormula_pos {V : Type*} (v : V) :
    (Lit.pos v).toBDStarFormula = BDStarFormula.var v := rfl

@[simp, grind =] lemma toBDStarFormula_neg {V : Type*} (v : V) :
    (Lit.neg v).toBDStarFormula = (BDStarFormula.var v).neg := rfl

theorem toBDStarFormula_injective {V : Type*} :
    Function.Injective (toBDStarFormula : Lit V → BDStarFormula V) := by
  intro l₁ l₂ h
  cases l₁ <;> cases l₂ <;> simp only [toBDStarFormula_pos, toBDStarFormula_neg] at h
  · exact congrArg pos (BDStarFormula.var.inj h)
  · cases h
  · cases h
  · exact congrArg neg (BDStarFormula.var.inj (BDStarFormula.neg.inj h))

@[simp] lemma toBDStarFormula_inj {V : Type*} {l₁ l₂ : Lit V} :
    l₁.toBDStarFormula = l₂.toBDStarFormula ↔ l₁ = l₂ := toBDStarFormula_injective.eq_iff

end Lit

namespace BDFormula
section SyntaxOps
variable {V W U : Type*}

/-- Canonical embedding of constant-free `BDFormula V` into `BDStarFormula V`. -/
def toBDStar : BDFormula V → BDStarFormula V
  | .var v => .var v | .neg φ => .neg φ.toBDStar
  | .and φ ψ => .and φ.toBDStar ψ.toBDStar | .or φ ψ => .or φ.toBDStar ψ.toBDStar

lemma toBDStar_def (φ : BDFormula V) :
    φ.toBDStar = BDFormula.recOn φ BDStarFormula.var (fun _ r ↦ .neg r)
      (fun _ _ r₁ r₂ ↦ .and r₁ r₂) (fun _ _ r₁ r₂ ↦ .or r₁ r₂) := by
  induction φ <;> simp [toBDStar, *]

@[simp, grind =] lemma toBDStar_var (v : V) : (var v).toBDStar = .var v := rfl

@[simp, grind =] lemma toBDStar_neg (φ : BDFormula V) : φ.neg.toBDStar = φ.toBDStar.neg := rfl

@[simp, grind =] lemma toBDStar_and (φ ψ : BDFormula V) :
    (φ.and ψ).toBDStar = φ.toBDStar.and ψ.toBDStar := rfl

@[simp, grind =] lemma toBDStar_or (φ ψ : BDFormula V) :
    (φ.or ψ).toBDStar = φ.toBDStar.or ψ.toBDStar := rfl

@[simp, grind =] lemma toBDStar_lit (l : Lit V) :
    l.toBDFormula.toBDStar = l.toBDStarFormula := by cases l <;> rfl

/-- `BDFormula.toBDStar` is injective. -/
theorem toBDStar_injective : Function.Injective (toBDStar : BDFormula V → BDStarFormula V) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var v =>
      cases ψ with
      | var w => exact congrArg var (BDStarFormula.var.inj h)
      | _ => cases h
  | neg φ ih =>
      cases ψ with
      | neg ψ => exact congrArg neg (ih (BDStarFormula.neg.inj h))
      | _ => cases h
  | and φ₁ φ₂ ih₁ ih₂ =>
      cases ψ with
      | and ψ₁ ψ₂ =>
          simp only [toBDStar_and, BDStarFormula.and.injEq] at h
          exact congrArg₂ and (ih₁ h.1) (ih₂ h.2)
      | _ => cases h
  | or φ₁ φ₂ ih₁ ih₂ =>
      cases ψ with
      | or ψ₁ ψ₂ =>
          simp only [toBDStar_or, BDStarFormula.or.injEq] at h
          exact congrArg₂ or (ih₁ h.1) (ih₂ h.2)
      | _ => cases h

@[simp] lemma toBDStar_inj {φ ψ : BDFormula V} : φ.toBDStar = ψ.toBDStar ↔ φ = ψ :=
  toBDStar_injective.eq_iff

/-- Finite set of propositional variables occurring in a `BDFormula V`. -/
def vars [DecidableEq V] : BDFormula V → Finset V
  | .var v => {v} | .neg φ => φ.vars | .and φ ψ => φ.vars ∪ ψ.vars | .or φ ψ => φ.vars ∪ ψ.vars

@[simp, grind =] lemma vars_var [DecidableEq V] (v : V) : (var v).vars = {v} := rfl

@[simp, grind =] lemma vars_neg [DecidableEq V] (φ : BDFormula V) : φ.neg.vars = φ.vars := rfl

@[simp, grind =] lemma vars_and [DecidableEq V] (φ ψ : BDFormula V) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := rfl

@[simp, grind =] lemma vars_or [DecidableEq V] (φ ψ : BDFormula V) :
    (φ.or ψ).vars = φ.vars ∪ ψ.vars := rfl

/-- Every `BDFormula V` contains at least one variable. -/
theorem vars_nonempty [DecidableEq V] (φ : BDFormula V) : φ.vars.Nonempty := by
  induction φ with
  | var v => exact ⟨v, Finset.mem_singleton_self v⟩
  | neg _ ih => exact ih
  | and _ _ ih₁ _ | or _ _ ih₁ _ => exact ih₁.mono Finset.subset_union_left

/-- Polarity-indexed literal occurrences of a `BDFormula V`. -/
def litsAux [DecidableEq V] (pol : Bool) : BDFormula V → Finset (Lit V)
  | .var v => if pol then {.pos v} else {.neg v}
  | .neg φ => litsAux (!pol) φ
  | .and φ ψ => litsAux pol φ ∪ litsAux pol ψ
  | .or φ ψ => litsAux pol φ ∪ litsAux pol ψ

/-- Finite set of signed literals occurring (under NNF polarity) in `φ`. -/
def lits [DecidableEq V] (φ : BDFormula V) : Finset (Lit V) := litsAux true φ

lemma lits_def [DecidableEq V] (φ : BDFormula V) : φ.lits = litsAux true φ := rfl

@[simp, grind =] lemma lits_var [DecidableEq V] (v : V) : (var v).lits = {.pos v} := rfl

@[simp, grind =] lemma lits_neg_var [DecidableEq V] (v : V) : (var v).neg.lits = {.neg v} := rfl

@[simp, grind =] lemma lits_neg_neg [DecidableEq V] (φ : BDFormula V) :
    φ.neg.neg.lits = φ.lits := rfl

@[simp, grind =] lemma lits_and [DecidableEq V] (φ ψ : BDFormula V) :
    (φ.and ψ).lits = φ.lits ∪ ψ.lits := rfl

@[simp, grind =] lemma lits_or [DecidableEq V] (φ ψ : BDFormula V) :
    (φ.or ψ).lits = φ.lits ∪ ψ.lits := rfl

private lemma litsAux_not [DecidableEq V] (pol : Bool) (φ : BDFormula V) :
    litsAux (!pol) φ = (litsAux pol φ).image Lit.flip := by
  induction φ generalizing pol with
  | var v => cases pol <;> simp [litsAux]
  | neg φ ih => simpa [litsAux] using ih (!pol)
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ => simp [litsAux, ih₁, ih₂, Finset.image_union]

@[simp, grind =] lemma lits_neg_eq_image_flip [DecidableEq V] (φ : BDFormula V) :
    φ.neg.lits = φ.lits.image Lit.flip := litsAux_not true φ

@[grind =] lemma lits_neg_and [DecidableEq V] (φ ψ : BDFormula V) :
    (φ.and ψ).neg.lits = φ.neg.lits ∪ ψ.neg.lits := by simp [Finset.image_union]

@[grind =] lemma lits_neg_or [DecidableEq V] (φ ψ : BDFormula V) :
    (φ.or ψ).neg.lits = φ.neg.lits ∪ ψ.neg.lits := by simp [Finset.image_union]

@[simp, grind =] lemma lits_lit [DecidableEq V] (l : Lit V) :
    l.toBDFormula.lits = {l} := by cases l <;> simp [Lit.toBDFormula]

private lemma image_var_litsAux [DecidableEq V] (pol : Bool) (φ : BDFormula V) :
    (litsAux pol φ).image Lit.var = φ.vars := by
  induction φ generalizing pol with
  | var v => cases pol <;> simp [litsAux]
  | neg φ ih => simpa [litsAux] using ih (!pol)
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ => simp [litsAux, Finset.image_union, ih₁, ih₂]

@[simp, grind =] theorem image_var_lits [DecidableEq V] (φ : BDFormula V) :
    φ.lits.image Lit.var = φ.vars := image_var_litsAux true φ

/-- Every `BDFormula V` has at least one literal occurrence. -/
theorem lits_nonempty [DecidableEq V] (φ : BDFormula V) : φ.lits.Nonempty := by
  have hv := φ.vars_nonempty; rw [← image_var_lits] at hv; exact Finset.image_nonempty.mp hv

/-- Functorial variable renaming `BDFormula.map`. -/
def map (f : V → W) : BDFormula V → BDFormula W
  | .var v => .var (f v) | .neg φ => .neg (φ.map f)
  | .and φ ψ => .and (φ.map f) (ψ.map f) | .or φ ψ => .or (φ.map f) (ψ.map f)

@[simp, grind =] lemma map_var (f : V → W) (v : V) : (var v).map f = var (f v) := rfl

@[simp, grind =] lemma map_neg (f : V → W) (φ : BDFormula V) : φ.neg.map f = (φ.map f).neg := rfl

@[simp, grind =] lemma map_and (f : V → W) (φ ψ : BDFormula V) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := rfl

@[simp, grind =] lemma map_or (f : V → W) (φ ψ : BDFormula V) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := rfl

@[simp] theorem map_id (φ : BDFormula V) : φ.map id = φ := by induction φ <;> simp [*]

theorem map_comp (g : W → U) (f : V → W) (φ : BDFormula V) :
    (φ.map f).map g = φ.map (g ∘ f) := by induction φ <;> simp [*]

/-- Simultaneous substitution `BDFormula.bind`. -/
def bind (σ : V → BDFormula W) : BDFormula V → BDFormula W
  | .var v => σ v | .neg φ => .neg (φ.bind σ)
  | .and φ ψ => .and (φ.bind σ) (ψ.bind σ) | .or φ ψ => .or (φ.bind σ) (ψ.bind σ)

@[simp, grind =] lemma bind_var (σ : V → BDFormula W) (v : V) : (var v).bind σ = σ v := rfl

@[simp, grind =] lemma bind_neg (σ : V → BDFormula W) (φ : BDFormula V) :
    φ.neg.bind σ = (φ.bind σ).neg := rfl

@[simp, grind =] lemma bind_and (σ : V → BDFormula W) (φ ψ : BDFormula V) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := rfl

@[simp, grind =] lemma bind_or (σ : V → BDFormula W) (φ ψ : BDFormula V) :
    (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := rfl

@[simp] theorem bind_pure (φ : BDFormula V) : φ.bind var = φ := by induction φ <;> simp [*]

theorem bind_bind (τ : W → BDFormula U) (σ : V → BDFormula W) (φ : BDFormula V) :
    (φ.bind σ).bind τ = φ.bind (fun v ↦ (σ v).bind τ) := by induction φ <;> simp [*]

theorem map_eq_bind (f : V → W) (φ : BDFormula V) :
    φ.map f = φ.bind (fun v ↦ var (f v)) := by induction φ <;> simp [*]

@[simp] theorem vars_map [DecidableEq V] [DecidableEq W] (f : V → W) (φ : BDFormula V) :
    (φ.map f).vars = φ.vars.image f := by
  induction φ with
  | var v => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂, Finset.image_union]

end SyntaxOps
end BDFormula

namespace BDStarFormula
section SyntaxOps
variable {V W U : Type*}

/-- Finite set of propositional variables occurring in a `BDStarFormula V`. -/
def vars [DecidableEq V] : BDStarFormula V → Finset V
  | .var v => {v} | .top => ∅ | .bot => ∅ | .neg φ => φ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars | .or φ ψ => φ.vars ∪ ψ.vars

@[simp, grind =] lemma vars_var [DecidableEq V] (v : V) : (var v).vars = {v} := rfl

@[simp, grind =] lemma vars_top [DecidableEq V] : (top : BDStarFormula V).vars = ∅ := rfl

@[simp, grind =] lemma vars_bot [DecidableEq V] : (bot : BDStarFormula V).vars = ∅ := rfl

@[simp, grind =] lemma vars_neg [DecidableEq V] (φ : BDStarFormula V) : φ.neg.vars = φ.vars := rfl

@[simp, grind =] lemma vars_and [DecidableEq V] (φ ψ : BDStarFormula V) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := rfl

@[simp, grind =] lemma vars_or [DecidableEq V] (φ ψ : BDStarFormula V) :
    (φ.or ψ).vars = φ.vars ∪ ψ.vars := rfl

@[simp, grind =] lemma vars_toBDStar [DecidableEq V] (φ : BDFormula V) :
    φ.toBDStar.vars = φ.vars := by induction φ <;> simp [*]

/-- Polarity-indexed literal occurrences of a `BDStarFormula V`. -/
def litsAux [DecidableEq V] (pol : Bool) : BDStarFormula V → Finset (Lit V)
  | .var v => if pol then {.pos v} else {.neg v}
  | .top => ∅ | .bot => ∅ | .neg φ => litsAux (!pol) φ
  | .and φ ψ => litsAux pol φ ∪ litsAux pol ψ | .or φ ψ => litsAux pol φ ∪ litsAux pol ψ

/-- Finite set of signed literals occurring in a `BDStarFormula V`. -/
def lits [DecidableEq V] (φ : BDStarFormula V) : Finset (Lit V) := litsAux true φ

lemma lits_def [DecidableEq V] (φ : BDStarFormula V) : φ.lits = litsAux true φ := rfl

@[simp, grind =] lemma lits_var [DecidableEq V] (v : V) : (var v).lits = {.pos v} := rfl

@[simp, grind =] lemma lits_top [DecidableEq V] : (top : BDStarFormula V).lits = ∅ := rfl

@[simp, grind =] lemma lits_bot [DecidableEq V] : (bot : BDStarFormula V).lits = ∅ := rfl

@[simp, grind =] lemma lits_neg_var [DecidableEq V] (v : V) : (var v).neg.lits = {.neg v} := rfl

@[simp, grind =] lemma lits_neg_top [DecidableEq V] : (top : BDStarFormula V).neg.lits = ∅ := rfl

@[simp, grind =] lemma lits_neg_bot [DecidableEq V] : (bot : BDStarFormula V).neg.lits = ∅ := rfl

@[simp, grind =] lemma lits_neg_neg [DecidableEq V] (φ : BDStarFormula V) :
    φ.neg.neg.lits = φ.lits := rfl

@[simp, grind =] lemma lits_and [DecidableEq V] (φ ψ : BDStarFormula V) :
    (φ.and ψ).lits = φ.lits ∪ ψ.lits := rfl

@[simp, grind =] lemma lits_or [DecidableEq V] (φ ψ : BDStarFormula V) :
    (φ.or ψ).lits = φ.lits ∪ ψ.lits := rfl

private lemma litsAux_not [DecidableEq V] (pol : Bool) (φ : BDStarFormula V) :
    litsAux (!pol) φ = (litsAux pol φ).image Lit.flip := by
  induction φ generalizing pol with
  | var v => cases pol <;> simp [litsAux]
  | top | bot => simp [litsAux]
  | neg φ ih => simpa [litsAux] using ih (!pol)
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ => simp [litsAux, ih₁, ih₂, Finset.image_union]

@[simp, grind =] lemma lits_neg_eq_image_flip [DecidableEq V] (φ : BDStarFormula V) :
    φ.neg.lits = φ.lits.image Lit.flip := litsAux_not true φ

@[simp, grind =] lemma lits_lit [DecidableEq V] (l : Lit V) :
    l.toBDStarFormula.lits = {l} := by cases l <;> simp [Lit.toBDStarFormula]

private lemma litsAux_toBDStar [DecidableEq V] (pol : Bool) (φ : BDFormula V) :
    litsAux pol φ.toBDStar = BDFormula.litsAux pol φ := by
  induction φ generalizing pol <;> simp [litsAux, BDFormula.litsAux, *]

@[simp, grind =] lemma lits_toBDStar [DecidableEq V] (φ : BDFormula V) :
    φ.toBDStar.lits = φ.lits := litsAux_toBDStar true φ

private lemma image_var_litsAux [DecidableEq V] (pol : Bool) (φ : BDStarFormula V) :
    (litsAux pol φ).image Lit.var = φ.vars := by
  induction φ generalizing pol with
  | var v => cases pol <;> simp [litsAux]
  | top | bot => simp [litsAux]
  | neg φ ih => simpa [litsAux] using ih (!pol)
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ => simp [litsAux, Finset.image_union, ih₁, ih₂]

@[simp, grind =] theorem image_var_lits [DecidableEq V] (φ : BDStarFormula V) :
    φ.lits.image Lit.var = φ.vars := image_var_litsAux true φ

/-- Functorial variable renaming `BDStarFormula.map`. -/
def map (f : V → W) : BDStarFormula V → BDStarFormula W
  | .var v => .var (f v) | .top => .top | .bot => .bot
  | .neg φ => .neg (φ.map f) | .and φ ψ => .and (φ.map f) (ψ.map f)
  | .or φ ψ => .or (φ.map f) (ψ.map f)

@[simp, grind =] lemma map_var (f : V → W) (v : V) : (var v).map f = var (f v) := rfl

@[simp, grind =] lemma map_top (f : V → W) : (top : BDStarFormula V).map f = top := rfl

@[simp, grind =] lemma map_bot (f : V → W) : (bot : BDStarFormula V).map f = bot := rfl

@[simp, grind =] lemma map_neg (f : V → W) (φ : BDStarFormula V) :
    φ.neg.map f = (φ.map f).neg := rfl

@[simp, grind =] lemma map_and (f : V → W) (φ ψ : BDStarFormula V) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := rfl

@[simp, grind =] lemma map_or (f : V → W) (φ ψ : BDStarFormula V) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := rfl

@[simp] theorem map_id (φ : BDStarFormula V) : φ.map id = φ := by induction φ <;> simp [*]

theorem map_comp (g : W → U) (f : V → W) (φ : BDStarFormula V) :
    (φ.map f).map g = φ.map (g ∘ f) := by induction φ <;> simp [*]

@[simp, grind =] lemma toBDStar_map (f : V → W) (φ : BDFormula V) :
    (φ.map f).toBDStar = φ.toBDStar.map f := by induction φ <;> simp [*]

/-- Simultaneous substitution `BDStarFormula.bind`. -/
def bind (σ : V → BDStarFormula W) : BDStarFormula V → BDStarFormula W
  | .var v => σ v | .top => .top | .bot => .bot
  | .neg φ => .neg (φ.bind σ) | .and φ ψ => .and (φ.bind σ) (ψ.bind σ)
  | .or φ ψ => .or (φ.bind σ) (ψ.bind σ)

@[simp, grind =] lemma bind_var (σ : V → BDStarFormula W) (v : V) : (var v).bind σ = σ v := rfl

@[simp, grind =] lemma bind_top (σ : V → BDStarFormula W) :
    (top : BDStarFormula V).bind σ = top := rfl

@[simp, grind =] lemma bind_bot (σ : V → BDStarFormula W) :
    (bot : BDStarFormula V).bind σ = bot := rfl

@[simp, grind =] lemma bind_neg (σ : V → BDStarFormula W) (φ : BDStarFormula V) :
    φ.neg.bind σ = (φ.bind σ).neg := rfl

@[simp, grind =] lemma bind_and (σ : V → BDStarFormula W) (φ ψ : BDStarFormula V) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := rfl

@[simp, grind =] lemma bind_or (σ : V → BDStarFormula W) (φ ψ : BDStarFormula V) :
    (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := rfl

@[simp] theorem bind_pure (φ : BDStarFormula V) : φ.bind var = φ := by induction φ <;> simp [*]

theorem bind_bind (τ : W → BDStarFormula U) (σ : V → BDStarFormula W) (φ : BDStarFormula V) :
    (φ.bind σ).bind τ = φ.bind (fun v ↦ (σ v).bind τ) := by induction φ <;> simp [*]

theorem map_eq_bind (f : V → W) (φ : BDStarFormula V) :
    φ.map f = φ.bind (fun v ↦ var (f v)) := by induction φ <;> simp [*]

@[simp, grind =] lemma toBDStar_bind (σ : V → BDFormula W) (φ : BDFormula V) :
    (φ.bind σ).toBDStar = φ.toBDStar.bind (fun v ↦ (σ v).toBDStar) := by
  induction φ <;> simp [*]

end SyntaxOps
end BDStarFormula

/-! ### Algebraic Evaluation in Involution and De Morgan Lattices -/

namespace BDFormula
section AlgebraicEval
variable {V W A : Type*} [InvolutionLattice A]

/-- Algebraic interpretation of a `BDFormula V` into an involution lattice `A`. -/
def evalInvLattice (v : V → A) : BDFormula V → A
  | .var x => v x | .neg φ => InvolutionLattice.inv (evalInvLattice v φ)
  | .and φ ψ => evalInvLattice v φ ⊓ evalInvLattice v ψ
  | .or φ ψ => evalInvLattice v φ ⊔ evalInvLattice v ψ

lemma evalInvLattice_def (v : V → A) (φ : BDFormula V) :
    evalInvLattice v φ = BDFormula.recOn φ v (fun _ r ↦ InvolutionLattice.inv r)
      (fun _ _ r₁ r₂ ↦ r₁ ⊓ r₂) (fun _ _ r₁ r₂ ↦ r₁ ⊔ r₂) := by
  induction φ <;> simp [evalInvLattice, *]

@[simp, grind =] lemma evalInvLattice_var (v : V → A) (x : V) :
    evalInvLattice v (var x) = v x := rfl

@[simp, grind =] lemma evalInvLattice_neg (v : V → A) (φ : BDFormula V) :
    evalInvLattice v φ.neg = InvolutionLattice.inv (evalInvLattice v φ) := rfl

@[simp, grind =] lemma evalInvLattice_and (v : V → A) (φ ψ : BDFormula V) :
    evalInvLattice v (φ.and ψ) = evalInvLattice v φ ⊓ evalInvLattice v ψ := rfl

@[simp, grind =] lemma evalInvLattice_or (v : V → A) (φ ψ : BDFormula V) :
    evalInvLattice v (φ.or ψ) = evalInvLattice v φ ⊔ evalInvLattice v ψ := rfl

@[simp, grind =] lemma evalInvLattice_map (f : W → V) (v : V → A) (φ : BDFormula W) :
    evalInvLattice v (φ.map f) = evalInvLattice (v ∘ f) φ := by induction φ <;> simp [*]

@[simp, grind =] lemma evalInvLattice_bind (σ : W → BDFormula V) (v : V → A) (φ : BDFormula W) :
    evalInvLattice v (φ.bind σ) = evalInvLattice (fun w ↦ evalInvLattice v (σ w)) φ := by
  induction φ <;> simp [*]

/-- Algebraic specialization into the four-valued Belnap–Dunn bilattice `BelnapFour`. -/
def evalBelnap (v : V → BelnapFour) (φ : BDFormula V) : BelnapFour := evalInvLattice v φ

lemma evalBelnap_def (v : V → BelnapFour) (φ : BDFormula V) :
    evalBelnap v φ = evalInvLattice v φ := rfl

@[simp, grind =] lemma evalBelnap_var (v : V → BelnapFour) (x : V) :
    evalBelnap v (var x) = v x := rfl

@[simp, grind =] lemma evalBelnap_neg (v : V → BelnapFour) (φ : BDFormula V) :
    evalBelnap v φ.neg = BelnapFour.neg (evalBelnap v φ) := rfl

@[simp, grind =] lemma evalBelnap_and (v : V → BelnapFour) (φ ψ : BDFormula V) :
    evalBelnap v (φ.and ψ) = evalBelnap v φ ⊓ evalBelnap v ψ := rfl

@[simp, grind =] lemma evalBelnap_or (v : V → BelnapFour) (φ ψ : BDFormula V) :
    evalBelnap v (φ.or ψ) = evalBelnap v φ ⊔ evalBelnap v ψ := rfl

@[simp, grind =] theorem evalBelnap_conf (v : V → BelnapFour) (φ : BDFormula V) :
    evalBelnap (BelnapFour.conf ∘ v) φ = BelnapFour.conf (evalBelnap v φ) := by
  induction φ <;> simp [*]

end AlgebraicEval
end BDFormula

namespace BDStarFormula
section AlgebraicEval
variable {V W A : Type*} [InvolutionLattice.DeMorganAlgebra A]

/-- Algebraic interpretation of a `BDStarFormula V` into a De Morgan algebra `A`. -/
def evalDeMorgan (v : V → A) : BDStarFormula V → A
  | .var x => v x | .top => ⊤ | .bot => ⊥
  | .neg φ => InvolutionLattice.inv (evalDeMorgan v φ)
  | .and φ ψ => evalDeMorgan v φ ⊓ evalDeMorgan v ψ
  | .or φ ψ => evalDeMorgan v φ ⊔ evalDeMorgan v ψ

lemma evalDeMorgan_def (v : V → A) (φ : BDStarFormula V) :
    evalDeMorgan v φ = BDStarFormula.recOn φ v ⊤ ⊥ (fun _ r ↦ InvolutionLattice.inv r)
      (fun _ _ r₁ r₂ ↦ r₁ ⊓ r₂) (fun _ _ r₁ r₂ ↦ r₁ ⊔ r₂) := by
  induction φ <;> simp [evalDeMorgan, *]

@[simp, grind =] lemma evalDeMorgan_var (v : V → A) (x : V) :
    evalDeMorgan v (var x) = v x := rfl

@[simp, grind =] lemma evalDeMorgan_top (v : V → A) : evalDeMorgan v top = ⊤ := rfl

@[simp, grind =] lemma evalDeMorgan_bot (v : V → A) : evalDeMorgan v bot = ⊥ := rfl

@[simp, grind =] lemma evalDeMorgan_neg (v : V → A) (φ : BDStarFormula V) :
    evalDeMorgan v φ.neg = InvolutionLattice.inv (evalDeMorgan v φ) := rfl

@[simp, grind =] lemma evalDeMorgan_and (v : V → A) (φ ψ : BDStarFormula V) :
    evalDeMorgan v (φ.and ψ) = evalDeMorgan v φ ⊓ evalDeMorgan v ψ := rfl

@[simp, grind =] lemma evalDeMorgan_or (v : V → A) (φ ψ : BDStarFormula V) :
    evalDeMorgan v (φ.or ψ) = evalDeMorgan v φ ⊔ evalDeMorgan v ψ := rfl

@[simp, grind =] lemma evalDeMorgan_toBDStar (v : V → A) (φ : BDFormula V) :
    evalDeMorgan v φ.toBDStar = φ.evalInvLattice v := by induction φ <;> simp [*]

@[simp, grind =] lemma evalDeMorgan_map (f : W → V) (v : V → A) (φ : BDStarFormula W) :
    evalDeMorgan v (φ.map f) = evalDeMorgan (v ∘ f) φ := by induction φ <;> simp [*]

@[simp, grind =] lemma evalDeMorgan_bind (σ : W → BDStarFormula V) (v : V → A)
    (φ : BDStarFormula W) :
    evalDeMorgan v (φ.bind σ) = evalDeMorgan (fun w ↦ evalDeMorgan v (σ w)) φ := by
  induction φ <;> simp [*]

/-- Algebraic specialization of `BDStarFormula` evaluation into `BelnapFour`. -/
def evalBelnap (v : V → BelnapFour) (φ : BDStarFormula V) : BelnapFour := evalDeMorgan v φ

lemma evalBelnap_def (v : V → BelnapFour) (φ : BDStarFormula V) :
    evalBelnap v φ = evalDeMorgan v φ := rfl

@[simp, grind =] lemma evalBelnap_var (v : V → BelnapFour) (x : V) :
    evalBelnap v (var x) = v x := rfl

@[simp, grind =] lemma evalBelnap_top (v : V → BelnapFour) : evalBelnap v top = .t := rfl

@[simp, grind =] lemma evalBelnap_bot (v : V → BelnapFour) : evalBelnap v bot = .f := rfl

@[simp, grind =] lemma evalBelnap_neg (v : V → BelnapFour) (φ : BDStarFormula V) :
    evalBelnap v φ.neg = BelnapFour.neg (evalBelnap v φ) := rfl

@[simp, grind =] lemma evalBelnap_and (v : V → BelnapFour) (φ ψ : BDStarFormula V) :
    evalBelnap v (φ.and ψ) = evalBelnap v φ ⊓ evalBelnap v ψ := rfl

@[simp, grind =] lemma evalBelnap_or (v : V → BelnapFour) (φ ψ : BDStarFormula V) :
    evalBelnap v (φ.or ψ) = evalBelnap v φ ⊔ evalBelnap v ψ := rfl

@[simp, grind =] lemma evalBelnap_toBDStar (v : V → BelnapFour) (φ : BDFormula V) :
    evalBelnap v φ.toBDStar = φ.evalBelnap v := by simp [evalBelnap, BDFormula.evalBelnap]

@[simp, grind =] theorem evalBelnap_conf (v : V → BelnapFour) (φ : BDStarFormula V) :
    evalBelnap (BelnapFour.conf ∘ v) φ = BelnapFour.conf (evalBelnap v φ) := by
  induction φ <;> simp [*]

end AlgebraicEval
end BDStarFormula

/-! ### Frame Semantics (`BDModel`), Extensions, and Two-Sided Consequence Reduction -/

/-- A Belnap–Dunn frame valuation on world carrier `W` over variables `V`, pairing independent
positive support `posVal` and negative support `negVal`. -/
inductive BDModel (V W : Type*) : Type _ where
  /-- Construct a `BDModel` from positive and negative variable valuations. -/
  | mk (posVal negVal : V → Set W) : BDModel V W

namespace BDModel
section Basic
variable {V W : Type*}

/-- Positive variable valuation of a `BDModel`. -/
def posVal : BDModel V W → V → Set W | .mk p _ => p

/-- Negative variable valuation of a `BDModel`. -/
def negVal : BDModel V W → V → Set W | .mk _ n => n

@[simp, grind =] lemma posVal_mk (p n : V → Set W) : (BDModel.mk p n).posVal = p := rfl

@[simp, grind =] lemma negVal_mk (p n : V → Set W) : (BDModel.mk p n).negVal = n := rfl

@[simp] theorem mk_posVal_negVal (M : BDModel V W) : BDModel.mk M.posVal M.negVal = M := by
  cases M; rfl

@[ext] theorem ext {M₁ M₂ : BDModel V W} (hp : M₁.posVal = M₂.posVal)
    (hn : M₁.negVal = M₂.negVal) : M₁ = M₂ := by
  cases M₁; cases M₂; simp only [posVal_mk, negVal_mk] at hp hn; subst hp; subst hn; rfl

/-- Conflated model `M.conflate`, replacing positive support by non-falsity and negative support
by non-truth. -/
def conflate (M : BDModel V W) : BDModel V W :=
  BDModel.mk (fun v ↦ (M.negVal v)ᶜ) (fun v ↦ (M.posVal v)ᶜ)

@[simp, grind =] lemma posVal_conflate (M : BDModel V W) (v : V) :
    M.conflate.posVal v = (M.negVal v)ᶜ := rfl

@[simp, grind =] lemma negVal_conflate (M : BDModel V W) (v : V) :
    M.conflate.negVal v = (M.posVal v)ᶜ := rfl

@[simp, grind =] lemma conflate_conflate (M : BDModel V W) : M.conflate.conflate = M := by
  ext v <;> simp

/-- Pointwise `BelnapFour` value induced by `M : BDModel V W` at world `w`. -/
noncomputable def belnapAt (M : BDModel V W) (w : W) (v : V) : BelnapFour := by
  classical
  exact BelnapFour.ofBool (decide (w ∈ M.posVal v)) (decide (w ∈ M.negVal v))

@[simp, grind =] lemma belnapAt_fst (M : BDModel V W) (w : W) (v : V) :
    (BelnapFour.toBoolPair (M.belnapAt w v)).1 = true ↔ w ∈ M.posVal v := by
  classical
  simp [belnapAt]

@[simp, grind =] lemma belnapAt_snd (M : BDModel V W) (w : W) (v : V) :
    (BelnapFour.toBoolPair (M.belnapAt w v)).2 = true ↔ w ∈ M.negVal v := by
  classical
  simp [belnapAt]

/-- Single-world `BDModel V Unit` determined by a `BelnapFour` valuation `val : V → BelnapFour`. -/
def ofBelnap (val : V → BelnapFour) : BDModel V Unit :=
  BDModel.mk (fun v ↦ Set.ofPred fun _ ↦ (BelnapFour.toBoolPair (val v)).1 = true)
    (fun v ↦ Set.ofPred fun _ ↦ (BelnapFour.toBoolPair (val v)).2 = true)

@[simp, grind =] lemma mem_posVal_ofBelnap (val : V → BelnapFour) (w : Unit) (v : V) :
    w ∈ (ofBelnap val).posVal v ↔ (BelnapFour.toBoolPair (val v)).1 = true := Iff.rfl

@[simp, grind =] lemma mem_negVal_ofBelnap (val : V → BelnapFour) (w : Unit) (v : V) :
    w ∈ (ofBelnap val).negVal v ↔ (BelnapFour.toBoolPair (val v)).2 = true := Iff.rfl

@[simp, grind =] lemma belnapAt_ofBelnap (val : V → BelnapFour) (w : Unit) :
    (ofBelnap val).belnapAt w = val := by
  funext v; apply BelnapFour.equivBoolProd.injective; ext <;> simp [belnapAt]

/-- Pull back a `BDModel V W` along a map `f : W' → W`. -/
def comap {W' : Type*} (M : BDModel V W) (f : W' → W) : BDModel V W' :=
  BDModel.mk (fun v ↦ f ⁻¹' M.posVal v) (fun v ↦ f ⁻¹' M.negVal v)

@[simp, grind =] lemma mem_posVal_comap {W' : Type*} (M : BDModel V W) (f : W' → W) (w' : W')
    (v : V) : w' ∈ (M.comap f).posVal v ↔ f w' ∈ M.posVal v := Iff.rfl

@[simp, grind =] lemma mem_negVal_comap {W' : Type*} (M : BDModel V W) (f : W' → W) (w' : W')
    (v : V) : w' ∈ (M.comap f).negVal v ↔ f w' ∈ M.negVal v := Iff.rfl

@[simp, grind =] lemma belnapAt_comap {W' : Type*} (M : BDModel V W) (f : W' → W) (w' : W') :
    (M.comap f).belnapAt w' = M.belnapAt (f w') := rfl

end Basic
end BDModel

namespace BDFormula
section FrameSemantics
universe u
variable {V : Type u} {W : Type*}

mutual
  /-- Positive support relation `w ⊨^+ φ` in a `BDModel`. -/
  def posSupport (M : BDModel V W) (w : W) : BDFormula V → Prop
    | .var v => w ∈ M.posVal v | .neg φ => negSupport M w φ
    | .and φ ψ => posSupport M w φ ∧ posSupport M w ψ
    | .or φ ψ => posSupport M w φ ∨ posSupport M w ψ

  /-- Negative support relation `w ⊨^- φ` in a `BDModel`. -/
  def negSupport (M : BDModel V W) (w : W) : BDFormula V → Prop
    | .var v => w ∈ M.negVal v | .neg φ => posSupport M w φ
    | .and φ ψ => negSupport M w φ ∨ negSupport M w ψ
    | .or φ ψ => negSupport M w φ ∧ negSupport M w ψ
end

@[simp, grind =] lemma posSupport_var (M : BDModel V W) (w : W) (v : V) :
    posSupport M w (var v) ↔ w ∈ M.posVal v := Iff.rfl

@[simp, grind =] lemma posSupport_neg (M : BDModel V W) (w : W) (φ : BDFormula V) :
    posSupport M w φ.neg ↔ negSupport M w φ := Iff.rfl

@[simp, grind =] lemma posSupport_and (M : BDModel V W) (w : W) (φ ψ : BDFormula V) :
    posSupport M w (φ.and ψ) ↔ posSupport M w φ ∧ posSupport M w ψ := Iff.rfl

@[simp, grind =] lemma posSupport_or (M : BDModel V W) (w : W) (φ ψ : BDFormula V) :
    posSupport M w (φ.or ψ) ↔ posSupport M w φ ∨ posSupport M w ψ := Iff.rfl

@[simp, grind =] lemma negSupport_var (M : BDModel V W) (w : W) (v : V) :
    negSupport M w (var v) ↔ w ∈ M.negVal v := Iff.rfl

@[simp, grind =] lemma negSupport_neg (M : BDModel V W) (w : W) (φ : BDFormula V) :
    negSupport M w φ.neg ↔ posSupport M w φ := Iff.rfl

@[simp, grind =] lemma negSupport_and (M : BDModel V W) (w : W) (φ ψ : BDFormula V) :
    negSupport M w (φ.and ψ) ↔ negSupport M w φ ∨ negSupport M w ψ := Iff.rfl

@[simp, grind =] lemma negSupport_or (M : BDModel V W) (w : W) (φ ψ : BDFormula V) :
    negSupport M w (φ.or ψ) ↔ negSupport M w φ ∧ negSupport M w ψ := Iff.rfl

@[simp, grind =] lemma posSupport_lit (M : BDModel V W) (w : W) (l : Lit V) :
    posSupport M w l.toBDFormula ↔
      match l with | .pos v => w ∈ M.posVal v | .neg v => w ∈ M.negVal v := by
  cases l <;> simp [Lit.toBDFormula]

/-- Conflation duality for positive and negative support on `BDFormula`. -/
theorem support_conflate_iff (M : BDModel V W) (w : W) (φ : BDFormula V) :
    (posSupport M.conflate w φ ↔ ¬ negSupport M w φ) ∧
      (negSupport M.conflate w φ ↔ ¬ posSupport M w φ) := by
  induction φ with
  | var _ => simp
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ =>
      simp only [posSupport_and, negSupport_and, ih₁.1, ih₂.1, ih₁.2, ih₂.2]
      constructor <;> tauto
  | or _ _ ih₁ ih₂ =>
      simp only [posSupport_or, negSupport_or, ih₁.1, ih₂.1, ih₁.2, ih₂.2]
      constructor <;> tauto

@[simp, grind =] lemma posSupport_conflate_iff (M : BDModel V W) (w : W) (φ : BDFormula V) :
    posSupport M.conflate w φ ↔ ¬ negSupport M w φ := (support_conflate_iff M w φ).1

@[simp, grind =] lemma negSupport_conflate_iff (M : BDModel V W) (w : W) (φ : BDFormula V) :
    negSupport M.conflate w φ ↔ ¬ posSupport M w φ := (support_conflate_iff M w φ).2

/-- Bridge between frame support at `(M, w)` and `BelnapFour` evaluation `M.belnapAt w`. -/
theorem support_iff_belnapAt (M : BDModel V W) (w : W) (φ : BDFormula V) :
    (posSupport M w φ ↔ (evalBelnap (M.belnapAt w) φ).IsDesignated) ∧
      (negSupport M w φ ↔ (BelnapFour.neg (evalBelnap (M.belnapAt w) φ)).IsDesignated) := by
  induction φ with
  | var v =>
      simp only [posSupport_var, negSupport_var, evalBelnap_var,
        BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_neg]
      exact ⟨(M.belnapAt_fst w v).symm, (M.belnapAt_snd w v).symm⟩
  | neg _ ih =>
      simp only [posSupport_neg, negSupport_neg, evalBelnap_neg, BelnapFour.neg_neg]
      exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ =>
      simp only [posSupport_and, negSupport_and, evalBelnap_and, BelnapFour.isDesignated_inf_iff,
        BelnapFour.isDesignated_neg_inf_iff, ih₁, ih₂, and_self]
  | or _ _ ih₁ ih₂ =>
      simp only [posSupport_or, negSupport_or, evalBelnap_or, BelnapFour.isDesignated_sup_iff,
        BelnapFour.isDesignated_neg_sup_iff, ih₁, ih₂, and_self]

lemma posSupport_iff_belnapAt (M : BDModel V W) (w : W) (φ : BDFormula V) :
    posSupport M w φ ↔ (evalBelnap (M.belnapAt w) φ).IsDesignated := (support_iff_belnapAt M w φ).1

lemma negSupport_iff_belnapAt (M : BDModel V W) (w : W) (φ : BDFormula V) :
    negSupport M w φ ↔ (BelnapFour.neg (evalBelnap (M.belnapAt w) φ)).IsDesignated :=
  (support_iff_belnapAt M w φ).2

@[simp, grind =] lemma posSupport_comap {W' : Type*} (M : BDModel V W) (f : W' → W) (w' : W')
    (φ : BDFormula V) : posSupport (M.comap f) w' φ ↔ posSupport M (f w') φ := by
  rw [posSupport_iff_belnapAt, posSupport_iff_belnapAt, BDModel.belnapAt_comap]

@[simp, grind =] lemma negSupport_comap {W' : Type*} (M : BDModel V W) (f : W' → W) (w' : W')
    (φ : BDFormula V) : negSupport (M.comap f) w' φ ↔ negSupport M (f w') φ := by
  rw [negSupport_iff_belnapAt, negSupport_iff_belnapAt, BDModel.belnapAt_comap]

@[simp, grind =] theorem posSupport_ofBelnap_iff (val : V → BelnapFour) (w : Unit)
    (φ : BDFormula V) :
    posSupport (BDModel.ofBelnap val) w φ ↔ (evalBelnap val φ).IsDesignated := by
  rw [posSupport_iff_belnapAt, BDModel.belnapAt_ofBelnap]

@[simp, grind =] theorem negSupport_ofBelnap_iff (val : V → BelnapFour) (w : Unit)
    (φ : BDFormula V) :
    negSupport (BDModel.ofBelnap val) w φ ↔ (BelnapFour.neg (evalBelnap val φ)).IsDesignated := by
  rw [negSupport_iff_belnapAt, BDModel.belnapAt_ofBelnap]

/-- Positive extension `|φ|^+ : Set W` of a formula in a `BDModel`. -/
def posExt (M : BDModel V W) (φ : BDFormula V) : Set W := {w | posSupport M w φ}

/-- Negative extension `|φ|^- : Set W` of a formula in a `BDModel`. -/
def negExt (M : BDModel V W) (φ : BDFormula V) : Set W := {w | negSupport M w φ}

@[simp, grind =] lemma mem_posExt_iff (M : BDModel V W) (w : W) (φ : BDFormula V) :
    w ∈ posExt M φ ↔ posSupport M w φ := Iff.rfl

@[simp, grind =] lemma mem_negExt_iff (M : BDModel V W) (w : W) (φ : BDFormula V) :
    w ∈ negExt M φ ↔ negSupport M w φ := Iff.rfl

@[simp, grind =] lemma posExt_var (M : BDModel V W) (v : V) : posExt M (var v) = M.posVal v := rfl

@[simp, grind =] lemma negExt_var (M : BDModel V W) (v : V) : negExt M (var v) = M.negVal v := rfl

@[simp, grind =] lemma posExt_neg (M : BDModel V W) (φ : BDFormula V) :
    posExt M φ.neg = negExt M φ := rfl

@[simp, grind =] lemma negExt_neg (M : BDModel V W) (φ : BDFormula V) :
    negExt M φ.neg = posExt M φ := rfl

@[simp, grind =] lemma posExt_and (M : BDModel V W) (φ ψ : BDFormula V) :
    posExt M (φ.and ψ) = posExt M φ ∩ posExt M ψ := rfl

@[simp, grind =] lemma negExt_and (M : BDModel V W) (φ ψ : BDFormula V) :
    negExt M (φ.and ψ) = negExt M φ ∪ negExt M ψ := rfl

@[simp, grind =] lemma posExt_or (M : BDModel V W) (φ ψ : BDFormula V) :
    posExt M (φ.or ψ) = posExt M φ ∪ posExt M ψ := rfl

@[simp, grind =] lemma negExt_or (M : BDModel V W) (φ ψ : BDFormula V) :
    negExt M (φ.or ψ) = negExt M φ ∩ negExt M ψ := rfl

/-- Two-sided semantic consequence `Γ ⊨_{BD} φ` over all nonempty `BDModel`s on `Type u`. -/
def ValidConseq (Γ : Set (BDFormula V)) (φ : BDFormula V) : Prop :=
  ∀ (W : Type u) [Nonempty W] (M : BDModel V W) (w : W),
    ((∀ γ ∈ Γ, posSupport M w γ) → posSupport M w φ) ∧
      (negSupport M w φ → ∃ γ ∈ Γ, negSupport M w γ)

/-- Positive-support semantic consequence over all nonempty `BDModel`s on `Type u`. -/
def PosConseq (Γ : Set (BDFormula V)) (φ : BDFormula V) : Prop :=
  ∀ (W : Type u) [Nonempty W] (M : BDModel V W) (w : W),
    (∀ γ ∈ Γ, posSupport M w γ) → posSupport M w φ

lemma validConseq_def (Γ : Set (BDFormula V)) (φ : BDFormula V) :
    ValidConseq Γ φ = ∀ (W : Type u) [Nonempty W] (M : BDModel V W) (w : W),
      ((∀ γ ∈ Γ, posSupport M w γ) → posSupport M w φ) ∧
        (negSupport M w φ → ∃ γ ∈ Γ, negSupport M w γ) := rfl

lemma posConseq_def (Γ : Set (BDFormula V)) (φ : BDFormula V) :
    PosConseq Γ φ = ∀ (W : Type u) [Nonempty W] (M : BDModel V W) (w : W),
      (∀ γ ∈ Γ, posSupport M w γ) → posSupport M w φ := rfl

/-- Two-sided Belnap–Dunn sequent validity is equivalent to positive-support preservation
alone (via `M.conflate`). -/
theorem validConseq_iff_posConseq (Γ : Set (BDFormula V)) (φ : BDFormula V) :
    ValidConseq Γ φ ↔ PosConseq Γ φ := by
  refine ⟨fun h W _ M w ↦ (h W M w).1, fun h W _ M w ↦ ⟨h W M w, fun hneg ↦ ?_⟩⟩
  by_contra hnone; push Not at hnone
  exact (posSupport_conflate_iff M w φ).mp
    (h W M.conflate w fun γ hγ ↦ (posSupport_conflate_iff M w γ).mpr (hnone γ hγ)) hneg

/-- Semantic consequence over all `BDModel`s reduces to single-world `BelnapFour` valuations. -/
theorem validConseq_iff_belnapFour (Γ : Set (BDFormula V)) (φ : BDFormula V) :
    ValidConseq Γ φ ↔
      ∀ v : V → BelnapFour,
        (∀ γ ∈ Γ, (evalBelnap v γ).IsDesignated) → (evalBelnap v φ).IsDesignated := by
  rw [validConseq_iff_posConseq]
  refine ⟨fun h v hv ↦ ?_, fun h W _ M w hΓ ↦ ?_⟩
  · have hsat := h (ULift.{u} Unit) ((BDModel.ofBelnap v).comap ULift.down) ⟨()⟩ fun γ hγ ↦
      (posSupport_comap (BDModel.ofBelnap v) ULift.down ⟨()⟩ γ).mpr
        ((posSupport_ofBelnap_iff v () γ).mpr (hv γ hγ))
    exact (posSupport_ofBelnap_iff v () φ).mp
      ((posSupport_comap (BDModel.ofBelnap v) ULift.down ⟨()⟩ φ).mp hsat)
  · rw [posSupport_iff_belnapAt]
    exact h (M.belnapAt w) fun γ hγ ↦ (posSupport_iff_belnapAt M w γ).mp (hΓ γ hγ)

end FrameSemantics
end BDFormula

namespace BDStarFormula
section FrameSemantics
universe u
variable {V : Type u} {W : Type*}

mutual
  /-- Positive support relation `w ⊨^+ φ` for `BDStarFormula` in a `BDModel`. -/
  def posSupport (M : BDModel V W) (w : W) : BDStarFormula V → Prop
    | .var v => w ∈ M.posVal v | .top => True | .bot => False
    | .neg φ => negSupport M w φ
    | .and φ ψ => posSupport M w φ ∧ posSupport M w ψ
    | .or φ ψ => posSupport M w φ ∨ posSupport M w ψ

  /-- Negative support relation `w ⊨^- φ` for `BDStarFormula` in a `BDModel`. -/
  def negSupport (M : BDModel V W) (w : W) : BDStarFormula V → Prop
    | .var v => w ∈ M.negVal v | .top => False | .bot => True
    | .neg φ => posSupport M w φ
    | .and φ ψ => negSupport M w φ ∨ negSupport M w ψ
    | .or φ ψ => negSupport M w φ ∧ negSupport M w ψ
end

@[simp, grind =] lemma posSupport_var (M : BDModel V W) (w : W) (v : V) :
    posSupport M w (var v) ↔ w ∈ M.posVal v := Iff.rfl

@[simp] lemma posSupport_top (M : BDModel V W) (w : W) : posSupport M w top := trivial

@[simp] lemma not_posSupport_bot (M : BDModel V W) (w : W) : ¬ posSupport M w bot := id

@[simp, grind =] lemma posSupport_neg (M : BDModel V W) (w : W) (φ : BDStarFormula V) :
    posSupport M w φ.neg ↔ negSupport M w φ := Iff.rfl

@[simp, grind =] lemma posSupport_and (M : BDModel V W) (w : W) (φ ψ : BDStarFormula V) :
    posSupport M w (φ.and ψ) ↔ posSupport M w φ ∧ posSupport M w ψ := Iff.rfl

@[simp, grind =] lemma posSupport_or (M : BDModel V W) (w : W) (φ ψ : BDStarFormula V) :
    posSupport M w (φ.or ψ) ↔ posSupport M w φ ∨ posSupport M w ψ := Iff.rfl

@[simp, grind =] lemma negSupport_var (M : BDModel V W) (w : W) (v : V) :
    negSupport M w (var v) ↔ w ∈ M.negVal v := Iff.rfl

@[simp] lemma not_negSupport_top (M : BDModel V W) (w : W) : ¬ negSupport M w top := id

@[simp] lemma negSupport_bot (M : BDModel V W) (w : W) : negSupport M w bot := trivial

@[simp, grind =] lemma negSupport_neg (M : BDModel V W) (w : W) (φ : BDStarFormula V) :
    negSupport M w φ.neg ↔ posSupport M w φ := Iff.rfl

@[simp, grind =] lemma negSupport_and (M : BDModel V W) (w : W) (φ ψ : BDStarFormula V) :
    negSupport M w (φ.and ψ) ↔ negSupport M w φ ∨ negSupport M w ψ := Iff.rfl

@[simp, grind =] lemma negSupport_or (M : BDModel V W) (w : W) (φ ψ : BDStarFormula V) :
    negSupport M w (φ.or ψ) ↔ negSupport M w φ ∧ negSupport M w ψ := Iff.rfl

@[simp, grind =] lemma posSupport_lit (M : BDModel V W) (w : W) (l : Lit V) :
    posSupport M w l.toBDStarFormula ↔
      match l with | .pos v => w ∈ M.posVal v | .neg v => w ∈ M.negVal v := by
  cases l <;> simp [Lit.toBDStarFormula]

theorem support_toBDStar (M : BDModel V W) (w : W) (φ : BDFormula V) :
    (posSupport M w φ.toBDStar ↔ φ.posSupport M w) ∧
      (negSupport M w φ.toBDStar ↔ φ.negSupport M w) := by
  induction φ with
  | var _ => exact ⟨Iff.rfl, Iff.rfl⟩
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ => exact ⟨and_congr ih₁.1 ih₂.1, or_congr ih₁.2 ih₂.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨or_congr ih₁.1 ih₂.1, and_congr ih₁.2 ih₂.2⟩

@[simp, grind =] lemma posSupport_toBDStar (M : BDModel V W) (w : W) (φ : BDFormula V) :
    posSupport M w φ.toBDStar ↔ φ.posSupport M w := (support_toBDStar M w φ).1

@[simp, grind =] lemma negSupport_toBDStar (M : BDModel V W) (w : W) (φ : BDFormula V) :
    negSupport M w φ.toBDStar ↔ φ.negSupport M w := (support_toBDStar M w φ).2

/-- Conflation duality for positive and negative support on `BDStarFormula`. -/
theorem support_conflate_iff (M : BDModel V W) (w : W) (φ : BDStarFormula V) :
    (posSupport M.conflate w φ ↔ ¬ negSupport M w φ) ∧
      (negSupport M.conflate w φ ↔ ¬ posSupport M w φ) := by
  induction φ with
  | var _ | top | bot => simp
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ =>
      simp only [posSupport_and, negSupport_and, ih₁.1, ih₂.1, ih₁.2, ih₂.2]
      constructor <;> tauto
  | or _ _ ih₁ ih₂ =>
      simp only [posSupport_or, negSupport_or, ih₁.1, ih₂.1, ih₁.2, ih₂.2]
      constructor <;> tauto

@[simp, grind =] lemma posSupport_conflate_iff (M : BDModel V W) (w : W) (φ : BDStarFormula V) :
    posSupport M.conflate w φ ↔ ¬ negSupport M w φ := (support_conflate_iff M w φ).1

@[simp, grind =] lemma negSupport_conflate_iff (M : BDModel V W) (w : W) (φ : BDStarFormula V) :
    negSupport M.conflate w φ ↔ ¬ posSupport M w φ := (support_conflate_iff M w φ).2

/-- Bridge between frame support at `(M, w)` and `BelnapFour` evaluation `M.belnapAt w`. -/
theorem support_iff_belnapAt (M : BDModel V W) (w : W) (φ : BDStarFormula V) :
    (posSupport M w φ ↔ (evalBelnap (M.belnapAt w) φ).IsDesignated) ∧
      (negSupport M w φ ↔ (BelnapFour.neg (evalBelnap (M.belnapAt w) φ)).IsDesignated) := by
  induction φ with
  | var v =>
      simp only [posSupport_var, negSupport_var, evalBelnap_var,
        BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_neg]
      exact ⟨(M.belnapAt_fst w v).symm, (M.belnapAt_snd w v).symm⟩
  | top | bot => simp
  | neg _ ih =>
      simp only [posSupport_neg, negSupport_neg, evalBelnap_neg, BelnapFour.neg_neg]
      exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ =>
      simp only [posSupport_and, negSupport_and, evalBelnap_and, BelnapFour.isDesignated_inf_iff,
        BelnapFour.isDesignated_neg_inf_iff, ih₁, ih₂, and_self]
  | or _ _ ih₁ ih₂ =>
      simp only [posSupport_or, negSupport_or, evalBelnap_or, BelnapFour.isDesignated_sup_iff,
        BelnapFour.isDesignated_neg_sup_iff, ih₁, ih₂, and_self]

lemma posSupport_iff_belnapAt (M : BDModel V W) (w : W) (φ : BDStarFormula V) :
    posSupport M w φ ↔ (evalBelnap (M.belnapAt w) φ).IsDesignated := (support_iff_belnapAt M w φ).1

lemma negSupport_iff_belnapAt (M : BDModel V W) (w : W) (φ : BDStarFormula V) :
    negSupport M w φ ↔ (BelnapFour.neg (evalBelnap (M.belnapAt w) φ)).IsDesignated :=
  (support_iff_belnapAt M w φ).2

@[simp, grind =] lemma posSupport_comap {W' : Type*} (M : BDModel V W) (f : W' → W) (w' : W')
    (φ : BDStarFormula V) : posSupport (M.comap f) w' φ ↔ posSupport M (f w') φ := by
  rw [posSupport_iff_belnapAt, posSupport_iff_belnapAt, BDModel.belnapAt_comap]

@[simp, grind =] lemma negSupport_comap {W' : Type*} (M : BDModel V W) (f : W' → W) (w' : W')
    (φ : BDStarFormula V) : negSupport (M.comap f) w' φ ↔ negSupport M (f w') φ := by
  rw [negSupport_iff_belnapAt, negSupport_iff_belnapAt, BDModel.belnapAt_comap]

@[simp, grind =] theorem posSupport_ofBelnap_iff (val : V → BelnapFour) (w : Unit)
    (φ : BDStarFormula V) :
    posSupport (BDModel.ofBelnap val) w φ ↔ (evalBelnap val φ).IsDesignated := by
  rw [posSupport_iff_belnapAt, BDModel.belnapAt_ofBelnap]

@[simp, grind =] theorem negSupport_ofBelnap_iff (val : V → BelnapFour) (w : Unit)
    (φ : BDStarFormula V) :
    negSupport (BDModel.ofBelnap val) w φ ↔ (BelnapFour.neg (evalBelnap val φ)).IsDesignated := by
  rw [negSupport_iff_belnapAt, BDModel.belnapAt_ofBelnap]

/-- Positive extension `|φ|^+ = {w | posSupport M w φ}` of a `BDStarFormula` in `M`. -/
def posExt (M : BDModel V W) (φ : BDStarFormula V) : Set W := {w | posSupport M w φ}

/-- Negative extension `|φ|^- = {w | negSupport M w φ}` of a `BDStarFormula` in `M`. -/
def negExt (M : BDModel V W) (φ : BDStarFormula V) : Set W := {w | negSupport M w φ}

@[simp, grind =] lemma mem_posExt_iff (M : BDModel V W) (w : W) (φ : BDStarFormula V) :
    w ∈ posExt M φ ↔ posSupport M w φ := Iff.rfl

@[simp, grind =] lemma mem_negExt_iff (M : BDModel V W) (w : W) (φ : BDStarFormula V) :
    w ∈ negExt M φ ↔ negSupport M w φ := Iff.rfl

@[simp, grind =] lemma posExt_top (M : BDModel V W) : posExt M top = Set.univ := rfl

@[simp, grind =] lemma posExt_bot (M : BDModel V W) : posExt M bot = ∅ := rfl

@[simp, grind =] lemma negExt_top (M : BDModel V W) : negExt M top = ∅ := rfl

@[simp, grind =] lemma negExt_bot (M : BDModel V W) : negExt M bot = Set.univ := rfl

@[simp, grind =] lemma posExt_neg (M : BDModel V W) (φ : BDStarFormula V) :
    posExt M φ.neg = negExt M φ := rfl

@[simp, grind =] lemma negExt_neg (M : BDModel V W) (φ : BDStarFormula V) :
    negExt M φ.neg = posExt M φ := rfl

@[simp, grind =] lemma posExt_and (M : BDModel V W) (φ ψ : BDStarFormula V) :
    posExt M (φ.and ψ) = posExt M φ ∩ posExt M ψ := rfl

@[simp, grind =] lemma posExt_or (M : BDModel V W) (φ ψ : BDStarFormula V) :
    posExt M (φ.or ψ) = posExt M φ ∪ posExt M ψ := rfl

/-- Two-sided semantic consequence `Γ ⊨_{BD*} φ` over all nonempty `BDModel`s on `Type u`. -/
def ValidConseq (Γ : Set (BDStarFormula V)) (φ : BDStarFormula V) : Prop :=
  ∀ (W : Type u) [Nonempty W] (M : BDModel V W) (w : W),
    ((∀ γ ∈ Γ, posSupport M w γ) → posSupport M w φ) ∧
      (negSupport M w φ → ∃ γ ∈ Γ, negSupport M w γ)

/-- Positive-support semantic consequence for `BDStarFormula` over nonempty `BDModel`s. -/
def PosConseq (Γ : Set (BDStarFormula V)) (φ : BDStarFormula V) : Prop :=
  ∀ (W : Type u) [Nonempty W] (M : BDModel V W) (w : W),
    (∀ γ ∈ Γ, posSupport M w γ) → posSupport M w φ

lemma validConseq_def (Γ : Set (BDStarFormula V)) (φ : BDStarFormula V) :
    ValidConseq Γ φ = ∀ (W : Type u) [Nonempty W] (M : BDModel V W) (w : W),
      ((∀ γ ∈ Γ, posSupport M w γ) → posSupport M w φ) ∧
        (negSupport M w φ → ∃ γ ∈ Γ, negSupport M w γ) := rfl

lemma posConseq_def (Γ : Set (BDStarFormula V)) (φ : BDStarFormula V) :
    PosConseq Γ φ = ∀ (W : Type u) [Nonempty W] (M : BDModel V W) (w : W),
      (∀ γ ∈ Γ, posSupport M w γ) → posSupport M w φ := rfl

/-- Two-sided `BDStarFormula` validity reduces to positive-support preservation alone. -/
theorem validConseq_iff_posConseq (Γ : Set (BDStarFormula V)) (φ : BDStarFormula V) :
    ValidConseq Γ φ ↔ PosConseq Γ φ := by
  refine ⟨fun h W _ M w ↦ (h W M w).1, fun h W _ M w ↦ ⟨h W M w, fun hneg ↦ ?_⟩⟩
  by_contra hnone; push Not at hnone
  exact (posSupport_conflate_iff M w φ).mp
    (h W M.conflate w fun γ hγ ↦ (posSupport_conflate_iff M w γ).mpr (hnone γ hγ)) hneg

/-- `BDStarFormula` semantic consequence reduces to single-world `BelnapFour` valuations. -/
theorem validConseq_iff_belnapFour (Γ : Set (BDStarFormula V)) (φ : BDStarFormula V) :
    ValidConseq Γ φ ↔
      ∀ v : V → BelnapFour,
        (∀ γ ∈ Γ, (evalBelnap v γ).IsDesignated) → (evalBelnap v φ).IsDesignated := by
  rw [validConseq_iff_posConseq]
  refine ⟨fun h v hv ↦ ?_, fun h W _ M w hΓ ↦ ?_⟩
  · have hsat := h (ULift.{u} Unit) ((BDModel.ofBelnap v).comap ULift.down) ⟨()⟩ fun γ hγ ↦
      (posSupport_comap (BDModel.ofBelnap v) ULift.down ⟨()⟩ γ).mpr
        ((posSupport_ofBelnap_iff v () γ).mpr (hv γ hγ))
    exact (posSupport_ofBelnap_iff v () φ).mp
      ((posSupport_comap (BDModel.ofBelnap v) ULift.down ⟨()⟩ φ).mp hsat)
  · rw [posSupport_iff_belnapAt]
    exact h (M.belnapAt w) fun γ hγ ↦ (posSupport_iff_belnapAt M w γ).mp (hΓ γ hγ)

end FrameSemantics
end BDStarFormula

/-! ### Hilbert Consecution Calculi (`BDDeriv` and `BDStarDeriv`) -/

/-- Hilbert-style consecution derivability `Γ ⊢_{BD} φ` for Belnap–Dunn logic, generated by
structural rules (`hyp`, `cut`, `orElim`) together with lattice, distributive, double-negation,
and De Morgan axiom schemas in disjunctive context. -/
inductive BDDeriv {V : Type*} : Set (BDFormula V) → BDFormula V → Prop
  | hyp {Γ : Set (BDFormula V)} {φ : BDFormula V} (h : φ ∈ Γ) : BDDeriv Γ φ
  | cut {Γ Δ : Set (BDFormula V)} {φ : BDFormula V}
      (hΔ : ∀ ψ ∈ Δ, BDDeriv Γ ψ) (hφ : BDDeriv Δ φ) : BDDeriv Γ φ
  | orElim {Γ : Set (BDFormula V)} {φ ψ δ : BDFormula V}
      (hφ : BDDeriv (insert φ Γ) δ) (hψ : BDDeriv (insert ψ Γ) δ) :
      BDDeriv (insert (φ.or ψ) Γ) δ
  | ax_andLeft (φ χ : BDFormula V) : BDDeriv {φ.and χ} φ
  | ax_andRight (φ χ : BDFormula V) : BDDeriv {φ.and χ} χ
  | ax_orLeft (φ χ : BDFormula V) : BDDeriv {φ} (φ.or χ)
  | ax_orRight (φ χ : BDFormula V) : BDDeriv {χ} (φ.or χ)
  | ax_dniOr (φ ψ : BDFormula V) : BDDeriv {φ.or ψ} (φ.neg.neg.or ψ)
  | ax_andIntro (φ χ : BDFormula V) : BDDeriv {φ, χ} (φ.and χ)
  | ax_dneOr (φ ψ : BDFormula V) : BDDeriv {φ.neg.neg.or ψ} (φ.or ψ)
  | ax_orIdem (φ : BDFormula V) : BDDeriv {φ.or φ} φ
  | ax_orAssoc (φ χ ψ : BDFormula V) : BDDeriv {φ.or (χ.or ψ)} ((φ.or χ).or ψ)
  | ax_andOrDistrib (φ χ ψ : BDFormula V) :
      BDDeriv {φ.and (χ.or ψ)} ((φ.and χ).or (φ.and ψ))
  | ax_orAndDistrib (φ χ ψ : BDFormula V) :
      BDDeriv {(φ.and χ).or (φ.and ψ)} (φ.and (χ.or ψ))
  | ax_deMorganAndLeft (φ χ ψ : BDFormula V) :
      BDDeriv {(φ.and χ).neg.or ψ} ((φ.neg.or χ.neg).or ψ)
  | ax_deMorganAndRight (φ χ ψ : BDFormula V) :
      BDDeriv {(φ.neg.or χ.neg).or ψ} ((φ.and χ).neg.or ψ)
  | ax_deMorganOrLeft (φ χ ψ : BDFormula V) :
      BDDeriv {(φ.or χ).neg.or ψ} ((φ.neg.and χ.neg).or ψ)
  | ax_deMorganOrRight (φ χ ψ : BDFormula V) :
      BDDeriv {(φ.neg.and χ.neg).or ψ} ((φ.or χ).neg.or ψ)

/-- Provable equivalence `φ ⊣⊢_{BD} ψ` in `BDDeriv`. -/
def BDEquiv {V : Type*} (φ ψ : BDFormula V) : Prop := BDDeriv {φ} ψ ∧ BDDeriv {ψ} φ

lemma bdEquiv_def {V : Type*} (φ ψ : BDFormula V) :
    BDEquiv φ ψ = (BDDeriv {φ} ψ ∧ BDDeriv {ψ} φ) := rfl

lemma bdEquiv_iff {V : Type*} (φ ψ : BDFormula V) :
    BDEquiv φ ψ ↔ BDDeriv {φ} ψ ∧ BDDeriv {ψ} φ := Iff.rfl

namespace BDDeriv
section DerivedRules
variable {V : Type*} {Γ Δ : Set (BDFormula V)}

theorem mono (hsub : Γ ⊆ Δ) {φ : BDFormula V} (h : BDDeriv Γ φ) : BDDeriv Δ φ :=
  .cut (fun _ hmem ↦ .hyp (hsub hmem)) h

theorem cut1 {ψ φ : BDFormula V} (hψ : BDDeriv Γ ψ) (hφ : BDDeriv (insert ψ Γ) φ) :
    BDDeriv Γ φ := .cut (fun _ hδ ↦ (Set.mem_insert_iff.mp hδ).elim (fun h ↦ h ▸ hψ) .hyp) hφ

private theorem cut_singleton {a b : BDFormula V} (ha : BDDeriv Γ a) (hab : BDDeriv {a} b) :
    BDDeriv Γ b := .cut (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ ha) hab

theorem andElimLeft {φ ψ : BDFormula V} (h : BDDeriv Γ (φ.and ψ)) : BDDeriv Γ φ :=
  cut_singleton h (.ax_andLeft φ ψ)

theorem andElimRight {φ ψ : BDFormula V} (h : BDDeriv Γ (φ.and ψ)) : BDDeriv Γ ψ :=
  cut_singleton h (.ax_andRight φ ψ)

theorem orIntroLeft {φ ψ : BDFormula V} (h : BDDeriv Γ φ) : BDDeriv Γ (φ.or ψ) :=
  cut_singleton h (.ax_orLeft φ ψ)

theorem orIntroRight {φ ψ : BDFormula V} (h : BDDeriv Γ ψ) : BDDeriv Γ (φ.or ψ) :=
  cut_singleton h (.ax_orRight φ ψ)

theorem andIntro {φ ψ : BDFormula V} (hφ : BDDeriv Γ φ) (hψ : BDDeriv Γ ψ) :
    BDDeriv Γ (φ.and ψ) :=
  .cut (fun _ h ↦ (Set.mem_insert_iff.mp h).elim (fun he ↦ he ▸ hφ)
    (fun h' ↦ Set.mem_singleton_iff.mp h' ▸ hψ)) (.ax_andIntro φ ψ)

theorem orElim' {φ ψ δ : BDFormula V} (hor : BDDeriv Γ (φ.or ψ))
    (hφ : BDDeriv (insert φ Γ) δ) (hψ : BDDeriv (insert ψ Γ) δ) : BDDeriv Γ δ :=
  cut1 hor (.orElim hφ hψ)

private theorem lift_or_schema {A B : BDFormula V} (hA : BDDeriv Γ A)
    (hax : BDDeriv {A.or B} (B.or B)) : BDDeriv Γ B :=
  cut_singleton (cut_singleton (orIntroLeft hA) hax) (.ax_orIdem B)

theorem dni {φ : BDFormula V} (h : BDDeriv Γ φ) : BDDeriv Γ φ.neg.neg :=
  lift_or_schema h (.ax_dniOr φ φ.neg.neg)

theorem dne {φ : BDFormula V} (h : BDDeriv Γ φ.neg.neg) : BDDeriv Γ φ :=
  lift_or_schema h (.ax_dneOr φ φ)

theorem deMorgan_and_mp {φ χ : BDFormula V} (h : BDDeriv Γ (φ.and χ).neg) :
    BDDeriv Γ (φ.neg.or χ.neg) := lift_or_schema h (.ax_deMorganAndLeft φ χ (φ.neg.or χ.neg))

theorem deMorgan_and_mpr {φ χ : BDFormula V} (h : BDDeriv Γ (φ.neg.or χ.neg)) :
    BDDeriv Γ (φ.and χ).neg := lift_or_schema h (.ax_deMorganAndRight φ χ (φ.and χ).neg)

theorem deMorgan_or_mp {φ χ : BDFormula V} (h : BDDeriv Γ (φ.or χ).neg) :
    BDDeriv Γ (φ.neg.and χ.neg) := lift_or_schema h (.ax_deMorganOrLeft φ χ (φ.neg.and χ.neg))

theorem deMorgan_or_mpr {φ χ : BDFormula V} (h : BDDeriv Γ (φ.neg.and χ.neg)) :
    BDDeriv Γ (φ.or χ).neg := lift_or_schema h (.ax_deMorganOrRight φ χ (φ.or χ).neg)

end DerivedRules
end BDDeriv

/-- Hilbert-style consecution derivability `Γ ⊢_{BD*} φ` for bounded Belnap–Dunn logic, extending
the `BD` calculus with truth (`top`) and falsity (`bot`) bound axioms. -/
inductive BDStarDeriv {V : Type*} : Set (BDStarFormula V) → BDStarFormula V → Prop
  | hyp {Γ : Set (BDStarFormula V)} {φ : BDStarFormula V} (h : φ ∈ Γ) : BDStarDeriv Γ φ
  | cut {Γ Δ : Set (BDStarFormula V)} {φ : BDStarFormula V}
      (hΔ : ∀ ψ ∈ Δ, BDStarDeriv Γ ψ) (hφ : BDStarDeriv Δ φ) : BDStarDeriv Γ φ
  | orElim {Γ : Set (BDStarFormula V)} {φ ψ δ : BDStarFormula V}
      (hφ : BDStarDeriv (insert φ Γ) δ) (hψ : BDStarDeriv (insert ψ Γ) δ) :
      BDStarDeriv (insert (φ.or ψ) Γ) δ
  | ax_andLeft (φ χ : BDStarFormula V) : BDStarDeriv {φ.and χ} φ
  | ax_andRight (φ χ : BDStarFormula V) : BDStarDeriv {φ.and χ} χ
  | ax_orLeft (φ χ : BDStarFormula V) : BDStarDeriv {φ} (φ.or χ)
  | ax_orRight (φ χ : BDStarFormula V) : BDStarDeriv {χ} (φ.or χ)
  | ax_dniOr (φ ψ : BDStarFormula V) : BDStarDeriv {φ.or ψ} (φ.neg.neg.or ψ)
  | ax_andIntro (φ χ : BDStarFormula V) : BDStarDeriv {φ, χ} (φ.and χ)
  | ax_dneOr (φ ψ : BDStarFormula V) : BDStarDeriv {φ.neg.neg.or ψ} (φ.or ψ)
  | ax_orIdem (φ : BDStarFormula V) : BDStarDeriv {φ.or φ} φ
  | ax_orAssoc (φ χ ψ : BDStarFormula V) : BDStarDeriv {φ.or (χ.or ψ)} ((φ.or χ).or ψ)
  | ax_andOrDistrib (φ χ ψ : BDStarFormula V) :
      BDStarDeriv {φ.and (χ.or ψ)} ((φ.and χ).or (φ.and ψ))
  | ax_orAndDistrib (φ χ ψ : BDStarFormula V) :
      BDStarDeriv {(φ.and χ).or (φ.and ψ)} (φ.and (χ.or ψ))
  | ax_deMorganAndLeft (φ χ ψ : BDStarFormula V) :
      BDStarDeriv {(φ.and χ).neg.or ψ} ((φ.neg.or χ.neg).or ψ)
  | ax_deMorganAndRight (φ χ ψ : BDStarFormula V) :
      BDStarDeriv {(φ.neg.or χ.neg).or ψ} ((φ.and χ).neg.or ψ)
  | ax_deMorganOrLeft (φ χ ψ : BDStarFormula V) :
      BDStarDeriv {(φ.or χ).neg.or ψ} ((φ.neg.and χ.neg).or ψ)
  | ax_deMorganOrRight (φ χ ψ : BDStarFormula V) :
      BDStarDeriv {(φ.neg.and χ.neg).or ψ} ((φ.or χ).neg.or ψ)
  | ax_topIntro : BDStarDeriv ∅ .top
  | ax_negTopOrElim (φ : BDStarFormula V) : BDStarDeriv {BDStarFormula.top.neg.or φ} φ
  | ax_negBotIntro : BDStarDeriv ∅ BDStarFormula.bot.neg
  | ax_botOrElim (φ : BDStarFormula V) : BDStarDeriv {BDStarFormula.bot.or φ} φ

/-- Provable equivalence `φ ⊣⊢_{BD*} ψ` in `BDStarDeriv`. -/
def BDStarEquiv {V : Type*} (φ ψ : BDStarFormula V) : Prop :=
  BDStarDeriv {φ} ψ ∧ BDStarDeriv {ψ} φ

lemma bdStarEquiv_def {V : Type*} (φ ψ : BDStarFormula V) :
    BDStarEquiv φ ψ = (BDStarDeriv {φ} ψ ∧ BDStarDeriv {ψ} φ) := rfl

lemma bdStarEquiv_iff {V : Type*} (φ ψ : BDStarFormula V) :
    BDStarEquiv φ ψ ↔ BDStarDeriv {φ} ψ ∧ BDStarDeriv {ψ} φ := Iff.rfl

namespace BDStarDeriv
section DerivedRules
variable {V : Type*} {Γ Δ : Set (BDStarFormula V)}

theorem mono (hsub : Γ ⊆ Δ) {φ : BDStarFormula V} (h : BDStarDeriv Γ φ) : BDStarDeriv Δ φ :=
  .cut (fun _ hmem ↦ .hyp (hsub hmem)) h

theorem cut1 {ψ φ : BDStarFormula V} (hψ : BDStarDeriv Γ ψ)
    (hφ : BDStarDeriv (insert ψ Γ) φ) : BDStarDeriv Γ φ :=
  .cut (fun _ hδ ↦ (Set.mem_insert_iff.mp hδ).elim (fun h ↦ h ▸ hψ) .hyp) hφ

private theorem cut_singleton {a b : BDStarFormula V} (ha : BDStarDeriv Γ a)
    (hab : BDStarDeriv {a} b) : BDStarDeriv Γ b :=
  .cut (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ ha) hab

theorem andElimLeft {φ ψ : BDStarFormula V} (h : BDStarDeriv Γ (φ.and ψ)) : BDStarDeriv Γ φ :=
  cut_singleton h (.ax_andLeft φ ψ)

theorem andElimRight {φ ψ : BDStarFormula V} (h : BDStarDeriv Γ (φ.and ψ)) : BDStarDeriv Γ ψ :=
  cut_singleton h (.ax_andRight φ ψ)

theorem orIntroLeft {φ ψ : BDStarFormula V} (h : BDStarDeriv Γ φ) : BDStarDeriv Γ (φ.or ψ) :=
  cut_singleton h (.ax_orLeft φ ψ)

theorem orIntroRight {φ ψ : BDStarFormula V} (h : BDStarDeriv Γ ψ) : BDStarDeriv Γ (φ.or ψ) :=
  cut_singleton h (.ax_orRight φ ψ)

theorem andIntro {φ ψ : BDStarFormula V} (hφ : BDStarDeriv Γ φ) (hψ : BDStarDeriv Γ ψ) :
    BDStarDeriv Γ (φ.and ψ) :=
  .cut (fun _ h ↦ (Set.mem_insert_iff.mp h).elim (fun he ↦ he ▸ hφ)
    (fun h' ↦ Set.mem_singleton_iff.mp h' ▸ hψ)) (.ax_andIntro φ ψ)

theorem orElim' {φ ψ δ : BDStarFormula V} (hor : BDStarDeriv Γ (φ.or ψ))
    (hφ : BDStarDeriv (insert φ Γ) δ) (hψ : BDStarDeriv (insert ψ Γ) δ) : BDStarDeriv Γ δ :=
  cut1 hor (.orElim hφ hψ)

private theorem lift_or_schema {A B : BDStarFormula V} (hA : BDStarDeriv Γ A)
    (hax : BDStarDeriv {A.or B} (B.or B)) : BDStarDeriv Γ B :=
  cut_singleton (cut_singleton (orIntroLeft hA) hax) (.ax_orIdem B)

theorem dni {φ : BDStarFormula V} (h : BDStarDeriv Γ φ) : BDStarDeriv Γ φ.neg.neg :=
  lift_or_schema h (.ax_dniOr φ φ.neg.neg)

theorem dne {φ : BDStarFormula V} (h : BDStarDeriv Γ φ.neg.neg) : BDStarDeriv Γ φ :=
  lift_or_schema h (.ax_dneOr φ φ)

theorem deMorgan_and_mp {φ χ : BDStarFormula V} (h : BDStarDeriv Γ (φ.and χ).neg) :
    BDStarDeriv Γ (φ.neg.or χ.neg) := lift_or_schema h (.ax_deMorganAndLeft φ χ (φ.neg.or χ.neg))

theorem deMorgan_and_mpr {φ χ : BDStarFormula V} (h : BDStarDeriv Γ (φ.neg.or χ.neg)) :
    BDStarDeriv Γ (φ.and χ).neg := lift_or_schema h (.ax_deMorganAndRight φ χ (φ.and χ).neg)

theorem deMorgan_or_mp {φ χ : BDStarFormula V} (h : BDStarDeriv Γ (φ.or χ).neg) :
    BDStarDeriv Γ (φ.neg.and χ.neg) := lift_or_schema h (.ax_deMorganOrLeft φ χ (φ.neg.and χ.neg))

theorem deMorgan_or_mpr {φ χ : BDStarFormula V} (h : BDStarDeriv Γ (φ.neg.and χ.neg)) :
    BDStarDeriv Γ (φ.or χ).neg := lift_or_schema h (.ax_deMorganOrRight φ χ (φ.or χ).neg)

theorem topIntro : BDStarDeriv Γ .top := mono (Set.empty_subset Γ) .ax_topIntro

theorem negBotIntro : BDStarDeriv Γ BDStarFormula.bot.neg :=
  mono (Set.empty_subset Γ) .ax_negBotIntro

theorem botElim {φ : BDStarFormula V} (h : BDStarDeriv Γ .bot) : BDStarDeriv Γ φ :=
  cut_singleton (orIntroLeft h) (.ax_botOrElim φ)

theorem negTopElim {φ : BDStarFormula V} (h : BDStarDeriv Γ BDStarFormula.top.neg) :
    BDStarDeriv Γ φ := cut_singleton (orIntroLeft h) (.ax_negTopOrElim φ)

end DerivedRules
end BDStarDeriv

end BelnapDunn
