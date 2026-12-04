module

public import PaperLib.Computability.Automata.TreeAutomata.Basic
public import Mathlib.Order.FixedPoints

/-!
# Multi-Sorted Constrained Horn Clauses and Least Herbrand Models

This module develops multi-sorted Constrained Horn Clauses (CHCs) with equality and disequality
constraints over an arbitrary multi-sorted first-order language `FirstOrder.MSLanguage`, the
complete lattice of Herbrand interpretations on `PaperLib.FirstOrder.MSLanguage.GroundTerm L`, the
immediate consequence operator `PaperLib.HornClauses.immediateConsequence`, the Knaster–Tarski
least Herbrand model `PaperLib.HornClauses.leastHerbrandModel`, safe over-approximation of negative
clauses, and equivalence with Tarski satisfaction of universally closed multi-sorted first-order
sentences on the Herbrand structure.

## Main definitions

- `PaperLib.HornClauses.PredAtom`, `PaperLib.HornClauses.BodyLit`,
  `PaperLib.HornClauses.DefiniteClause`, `PaperLib.HornClauses.NegativeClause`,
  `PaperLib.HornClauses.HornClause`: multi-sorted predicate atoms, body literals (predicate,
  equality, disequality), definite clauses, negative clauses, and CHCs.
- `PaperLib.HornClauses.HerbrandInterp`, `PaperLib.HornClauses.HerbrandInterp.toMSStructure`,
  `PaperLib.HornClauses.HerbrandInterp.instCompleteLattice`: Herbrand interpretations on
  `PaperLib.FirstOrder.MSLanguage.GroundTerm L`, their induced multi-sorted `L`-structures, and
  complete lattice structure.
- `PaperLib.HornClauses.PredAtom.HoldsIn`, `PaperLib.HornClauses.BodyLit.HoldsIn`,
  `PaperLib.HornClauses.DefiniteClause.HoldsIn`, `PaperLib.HornClauses.NegativeClause.HoldsIn`,
  `PaperLib.HornClauses.HornClause.HoldsIn`, `PaperLib.HornClauses.ModelsDefinite`,
  `PaperLib.HornClauses.ModelsNegative`, `PaperLib.HornClauses.ModelsClauses`: Herbrand
  satisfaction of atoms, body literals, clauses, and sets of CHCs.
- `PaperLib.HornClauses.immediateConsequence`, `PaperLib.HornClauses.leastHerbrandModel`: the
  monotone immediate consequence operator and Knaster–Tarski least Herbrand model.
- `PaperLib.HornClauses.HornClause.toMSSentence`: translation of finite-context CHCs into
  universally closed `L.MSSentence`.

## Main results

- `PaperLib.HornClauses.immediateConsequence_le_iff_models`: prefixpoint characterization of
  Herbrand models of definite CHCs.
- `PaperLib.HornClauses.immediateConsequence_leastHerbrandModel`,
  `PaperLib.HornClauses.leastHerbrandModel_models`,
  `PaperLib.HornClauses.leastHerbrandModel_le`: fixed-point, model, and minimality properties
  of `PaperLib.HornClauses.leastHerbrandModel`.
- `PaperLib.HornClauses.models_negative_of_overapprox`,
  `PaperLib.HornClauses.exists_herbrand_model_iff_leastHerbrandModel`: soundness of
  over-approximation for negative properties and equivalence with Herbrand satisfiability.
- `PaperLib.HornClauses.HornClause.realize_toMSSentence_iff`: equivalence between Tarski
  satisfaction of `c.toMSSentence` in `I.toMSStructure` and Herbrand satisfaction.

## References

- R. Fagin, *Horn clauses and database dependencies*, J. ACM 29 (1982), no. 4, 952–985,
  doi:10.1145/322344.322347.
- A. Komuravelli, N. Bjørner, A. Gurfinkel, and K. L. McMillan, *Compositional verification of
  procedural programs using horn clauses over integers and arrays*, FMCAD (2015),
  doi:10.1109/fmcad.2015.7542257.
- H. Unno, S. Torii, and H. Sakamoto, *Automating Induction for Solving Horn Clauses*, CAV (2017),
  doi:10.1007/978-3-319-63390-9_30.
- W. Hodges, *A Shorter Model Theory*, Cambridge University Press (1997), ISBN 0-521-58713-1.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order* (2nd ed.), Cambridge
  University Press (2002), doi:10.1017/cbo9780511809088.

## Tags

constrained horn clauses, herbrand model, immediate consequence, knaster-tarski, multi-sorted logic
-/

public section

namespace PaperLib.HornClauses

open _root_.FirstOrder
open _root_.FirstOrder.MSLanguage hiding Equiv
open PaperLib.FirstOrder.MSLanguage

universe u v w z

section SyntaxAndHerbrand

variable {S : Type w} (L : MSLanguage.{u, v, w} S)

/-- A predicate atom `R(t₀, …, t_{n-1})` over multi-sorted free variables `α : S → Type z`. -/
structure PredAtom (α : S → Type z) : Type (max u v w z) where
  /-- Arity of the relation symbol. -/
  arity : ℕ
  /-- Argument sort profile of the relation symbol. -/
  sorts : Fin arity → S
  /-- Relation symbol of `L`. -/
  rel : L.Relations arity sorts
  /-- Typed argument terms. -/
  args : ∀ i : Fin arity, L.MSTerm α (sorts i)

/-- A body literal in a multi-sorted Constrained Horn Clause: a positive predicate atom, a term
equality constraint, or a term disequality constraint. -/
inductive BodyLit (α : S → Type z) : Type (max u v w z)
  /-- Positive predicate atom `R(t₀, …, t_{n-1})`. -/
  | pred (atom : PredAtom L α) : BodyLit α
  /-- Term equality constraint `t₁ = t₂` on sort `s`. -/
  | eq {s : S} (t₁ t₂ : L.MSTerm α s) : BodyLit α
  /-- Term disequality constraint `t₁ ≠ t₂` on sort `s`. -/
  | neq {s : S} (t₁ t₂ : L.MSTerm α s) : BodyLit α

/-- A definite Constrained Horn Clause `body ⇒ head` over free variables `α`. -/
structure DefiniteClause (α : S → Type z) : Type (max u v w z) where
  /-- Conjunction of body literals. -/
  body : List (BodyLit L α)
  /-- Positive head predicate atom. -/
  head : PredAtom L α

/-- A negative Constrained Horn Clause (integrity constraint / safety property) `body ⇒ ⊥`. -/
structure NegativeClause (α : S → Type z) : Type (max u v w z) where
  /-- Conjunction of body literals that must not be simultaneously satisfied. -/
  body : List (BodyLit L α)

/-- A Constrained Horn Clause over free variables `α`: either definite or negative. -/
inductive HornClause (α : S → Type z) : Type (max u v w z)
  /-- Definite clause `body ⇒ head`. -/
  | definite (c : DefiniteClause L α) : HornClause α
  /-- Negative clause `body ⇒ ⊥`. -/
  | negative (c : NegativeClause L α) : HornClause α

/-- A Herbrand interpretation over `L` assigns to each relation symbol `R : L.Relations n σ` a set
of ground term tuples `Set (∀ i, GroundTerm L (σ i))`. -/
@[ext] structure HerbrandInterp : Type (max u v w) where
  /-- Ground tuples satisfying each relation symbol. -/
  rel : ∀ {n : ℕ} {σ : Fin n → S}, L.Relations n σ → Set (∀ i : Fin n, GroundTerm L (σ i))

namespace HerbrandInterp

variable {L}

/-- Equivalence between `HerbrandInterp L` and the dependent product of ground relation sets. -/
@[expose, simps] def equivPi :
    HerbrandInterp L ≃
      (∀ (n : ℕ) (σ : Fin n → S), L.Relations n σ →
        Set (∀ i : Fin n, GroundTerm L (σ i))) where
  toFun I _ _ R := I.rel R
  invFun f := ⟨fun {n σ} R ↦ f n σ R⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Complete lattice structure on `HerbrandInterp L` ordered by coordinatewise inclusion. -/
instance instCompleteLattice : CompleteLattice (HerbrandInterp L) :=
  equivPi.completeLattice

/-- Order characterization on `HerbrandInterp L`: coordinatewise inclusion on all relation
symbols. -/
@[grind =] lemma le_iff {I J : HerbrandInterp L} :
    I ≤ J ↔ ∀ {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ), I.rel R ⊆ J.rel R := Iff.rfl

/-- Multi-sorted `L`-structure on `GroundTerm L` determined by a Herbrand interpretation `I`. -/
@[expose, instance_reducible] def toMSStructure (I : HerbrandInterp L) :
    L.MSStructure (GroundTerm L) where
  funMap f ts := MSTerm.func f ts
  relMap R := I.rel R

/-- Definitional unfolding of `HerbrandInterp.toMSStructure`. -/
lemma toMSStructure_def (I : HerbrandInterp L) :
    I.toMSStructure = ⟨fun f ts ↦ MSTerm.func f ts, fun R ↦ I.rel R⟩ := rfl

/-- Function interpretation of `I.toMSStructure` is syntactic term formation. -/
@[simp] lemma funMap_toMSStructure (I : HerbrandInterp L)
    {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
    (ts : ∀ i : Fin n, GroundTerm L (σ i)) :
    @MSStructure.funMap S L (GroundTerm L) I.toMSStructure n σ s f ts = MSTerm.func f ts := rfl

/-- Relation interpretation of `I.toMSStructure` coincides with `I.rel`. -/
@[simp] lemma relMap_toMSStructure (I : HerbrandInterp L)
    {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) :
    @MSStructure.relMap S L (GroundTerm L) I.toMSStructure n σ R = I.rel R := rfl

/-- Ground realization of a multi-sorted term in `I.toMSStructure` equals ground substitution. -/
lemma realize_eq_subst (I : HerbrandInterp L) {α : S → Type z}
    (θ : ∀ ⦃s⦄, α s → GroundTerm L s) {s : S} (t : L.MSTerm α s) :
    @MSTerm.realize S L (GroundTerm L) I.toMSStructure α (fun _ a ↦ θ a) s t = t.subst θ := by
  let _ : L.MSStructure (GroundTerm L) := I.toMSStructure
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rw [MSTerm.realize_func, funMap_toMSStructure]
    exact congrArg (MSTerm.func f) (funext ih)

end HerbrandInterp

variable {L}

namespace PredAtom

/-- Satisfaction of a predicate atom under Herbrand interpretation `I` and ground valuation `θ`. -/
@[expose] def HoldsIn {α : S → Type z} (a : PredAtom L α) (I : HerbrandInterp L)
    (θ : ∀ ⦃s⦄, α s → GroundTerm L s) : Prop :=
  (fun i ↦ (a.args i).subst θ) ∈ I.rel a.rel

/-- Characterization of `PredAtom.HoldsIn`. -/
@[simp, grind =] lemma holdsIn_iff {α : S → Type z} (a : PredAtom L α) (I : HerbrandInterp L)
    (θ : ∀ ⦃s⦄, α s → GroundTerm L s) :
    a.HoldsIn I θ ↔ (fun i ↦ (a.args i).subst θ) ∈ I.rel a.rel := Iff.rfl

/-- Predicate atom satisfaction is monotone in the Herbrand interpretation. -/
lemma HoldsIn.mono {α : S → Type z} {a : PredAtom L α} {I J : HerbrandInterp L}
    {θ : ∀ ⦃s⦄, α s → GroundTerm L s} (hIJ : I ≤ J) (h : a.HoldsIn I θ) :
    a.HoldsIn J θ :=
  HerbrandInterp.le_iff.mp hIJ a.rel h

end PredAtom

namespace BodyLit

/-- Satisfaction of a body literal under Herbrand interpretation `I` and ground valuation `θ`. -/
@[expose] def HoldsIn {α : S → Type z} :
    BodyLit L α → HerbrandInterp L → (∀ ⦃s⦄, α s → GroundTerm L s) → Prop
  | .pred a, I, θ => a.HoldsIn I θ
  | .eq t₁ t₂, _, θ => t₁.subst θ = t₂.subst θ
  | .neq t₁ t₂, _, θ => t₁.subst θ ≠ t₂.subst θ

/-- Satisfaction of a predicate body literal. -/
@[simp, grind =] lemma holdsIn_pred {α : S → Type z} (a : PredAtom L α) (I : HerbrandInterp L)
    (θ : ∀ ⦃s⦄, α s → GroundTerm L s) :
    (BodyLit.pred a).HoldsIn I θ ↔ a.HoldsIn I θ := Iff.rfl

/-- Satisfaction of an equality body literal. -/
@[simp, grind =] lemma holdsIn_eq {α : S → Type z} {s : S} (t₁ t₂ : L.MSTerm α s)
    (I : HerbrandInterp L) (θ : ∀ ⦃s'⦄, α s' → GroundTerm L s') :
    (BodyLit.eq t₁ t₂).HoldsIn I θ ↔ t₁.subst θ = t₂.subst θ := Iff.rfl

/-- Satisfaction of a disequality body literal. -/
@[simp, grind =] lemma holdsIn_neq {α : S → Type z} {s : S} (t₁ t₂ : L.MSTerm α s)
    (I : HerbrandInterp L) (θ : ∀ ⦃s'⦄, α s' → GroundTerm L s') :
    (BodyLit.neq t₁ t₂).HoldsIn I θ ↔ t₁.subst θ ≠ t₂.subst θ := Iff.rfl

/-- Body literal satisfaction is monotone in the Herbrand interpretation. -/
lemma HoldsIn.mono {α : S → Type z} {lit : BodyLit L α} {I J : HerbrandInterp L}
    {θ : ∀ ⦃s⦄, α s → GroundTerm L s} (hIJ : I ≤ J) (h : lit.HoldsIn I θ) :
    lit.HoldsIn J θ := by
  cases lit with
  | pred a => exact HerbrandInterp.le_iff.mp hIJ a.rel h
  | eq _ _ => exact h
  | neq _ _ => exact h

end BodyLit

namespace DefiniteClause

/-- Satisfaction of a definite CHC `body ⇒ head` in a Herbrand interpretation `I`. -/
@[expose] def HoldsIn {α : S → Type z} (c : DefiniteClause L α) (I : HerbrandInterp L) : Prop :=
  ∀ θ : ∀ ⦃s⦄, α s → GroundTerm L s, (∀ lit ∈ c.body, lit.HoldsIn I θ) → c.head.HoldsIn I θ

/-- Characterization of `DefiniteClause.HoldsIn`. -/
@[grind =] lemma holdsIn_iff {α : S → Type z} (c : DefiniteClause L α)
    (I : HerbrandInterp L) :
    c.HoldsIn I ↔
      ∀ θ : ∀ ⦃s⦄, α s → GroundTerm L s, (∀ lit ∈ c.body, lit.HoldsIn I θ) → c.head.HoldsIn I θ :=
  Iff.rfl

end DefiniteClause

namespace NegativeClause

/-- Satisfaction of a negative CHC `body ⇒ ⊥` in a Herbrand interpretation `I`. -/
@[expose] def HoldsIn {α : S → Type z} (c : NegativeClause L α) (I : HerbrandInterp L) : Prop :=
  ∀ θ : ∀ ⦃s⦄, α s → GroundTerm L s, (∀ lit ∈ c.body, lit.HoldsIn I θ) → False

/-- Characterization of `NegativeClause.HoldsIn`. -/
@[grind =] lemma holdsIn_iff {α : S → Type z} (c : NegativeClause L α)
    (I : HerbrandInterp L) :
    c.HoldsIn I ↔
      ∀ θ : ∀ ⦃s⦄, α s → GroundTerm L s, (∀ lit ∈ c.body, lit.HoldsIn I θ) → False := Iff.rfl

/-- Negative clause satisfaction is antitonic (preserved downward under over-approximation). -/
theorem HoldsIn.anti {α : S → Type z} {c : NegativeClause L α} {I J : HerbrandInterp L}
    (hIJ : I ≤ J) (hJ : c.HoldsIn J) : c.HoldsIn I :=
  fun θ hbody ↦ hJ θ (fun lit hlit ↦ (hbody lit hlit).mono hIJ)

end NegativeClause

namespace HornClause

/-- Satisfaction of a Constrained Horn Clause in a Herbrand interpretation `I`. -/
@[expose] def HoldsIn {α : S → Type z} : HornClause L α → HerbrandInterp L → Prop
  | .definite c, I => c.HoldsIn I
  | .negative c, I => c.HoldsIn I

/-- Satisfaction of a definite `HornClause`. -/
@[simp, grind =] lemma holdsIn_definite {α : S → Type z} (c : DefiniteClause L α)
    (I : HerbrandInterp L) :
    (HornClause.definite c).HoldsIn I ↔ c.HoldsIn I := Iff.rfl

/-- Satisfaction of a negative `HornClause`. -/
@[simp, grind =] lemma holdsIn_negative {α : S → Type z} (c : NegativeClause L α)
    (I : HerbrandInterp L) :
    (HornClause.negative c).HoldsIn I ↔ c.HoldsIn I := Iff.rfl

end HornClause

/-- A Herbrand interpretation `I` models a set `P` of definite clauses if every clause in `P` holds
in `I`. -/
@[expose] def ModelsDefinite {α : S → Type z} (I : HerbrandInterp L)
    (P : Set (DefiniteClause L α)) : Prop :=
  ∀ c ∈ P, c.HoldsIn I

/-- Characterization of `ModelsDefinite`. -/
@[grind =] lemma modelsDefinite_iff {α : S → Type z} {I : HerbrandInterp L}
    {P : Set (DefiniteClause L α)} :
    ModelsDefinite I P ↔ ∀ c ∈ P, c.HoldsIn I := Iff.rfl

/-- A Herbrand interpretation `I` models a set `Φ` of negative clauses if every clause in `Φ` holds
in `I`. -/
@[expose] def ModelsNegative {α : S → Type z} (I : HerbrandInterp L)
    (Φ : Set (NegativeClause L α)) : Prop :=
  ∀ c ∈ Φ, c.HoldsIn I

/-- Characterization of `ModelsNegative`. -/
@[grind =] lemma modelsNegative_iff {α : S → Type z} {I : HerbrandInterp L}
    {Φ : Set (NegativeClause L α)} :
    ModelsNegative I Φ ↔ ∀ c ∈ Φ, c.HoldsIn I := Iff.rfl

/-- A Herbrand interpretation `I` models a set `P` of Constrained Horn Clauses if every clause in
`P` holds in `I`. -/
@[expose] def ModelsClauses {α : S → Type z} (I : HerbrandInterp L)
    (P : Set (HornClause L α)) : Prop :=
  ∀ c ∈ P, c.HoldsIn I

/-- Characterization of `ModelsClauses`. -/
@[grind =] lemma modelsClauses_iff {α : S → Type z} {I : HerbrandInterp L}
    {P : Set (HornClause L α)} :
    ModelsClauses I P ↔ ∀ c ∈ P, c.HoldsIn I := Iff.rfl

/-- The immediate consequence operator `T_P` of a set `P` of definite Constrained Horn Clauses, as
an order homomorphism on the complete lattice `HerbrandInterp L`. -/
@[expose] def immediateConsequence {α : S → Type z} (P : Set (DefiniteClause L α)) :
    HerbrandInterp L →o HerbrandInterp L where
  toFun I :=
    ⟨fun {n σ} R ↦ {ts | ∃ c ∈ P, ∃ (_ : (⟨c.head.arity, c.head.sorts, c.head.rel⟩ :
        Σ (m : ℕ) (τ : Fin m → S), L.Relations m τ) = ⟨n, σ, R⟩)
        (θ : ∀ ⦃s⦄, α s → GroundTerm L s),
        (∀ lit ∈ c.body, lit.HoldsIn I θ) ∧
        HEq (fun i ↦ (c.head.args i).subst θ) ts}⟩
  monotone' := by
    intro I J hIJ n σ R ts hts
    rcases hts with ⟨c, hcP, hhead, θ, hbody, hts_eq⟩
    exact ⟨c, hcP, hhead, θ, fun lit hlit ↦ (hbody lit hlit).mono hIJ, hts_eq⟩

/-- Prefixpoint characterization: `T_P(I) ≤ I` if and only if `I` models every definite clause in
`P`. -/
theorem immediateConsequence_le_iff_models {α : S → Type z} (P : Set (DefiniteClause L α))
    (I : HerbrandInterp L) :
    immediateConsequence P I ≤ I ↔ ModelsDefinite I P := by
  constructor
  · intro hle c hcP θ hbody
    apply HerbrandInterp.le_iff.mp hle c.head.rel
    exact ⟨c, hcP, rfl, θ, hbody, HEq.rfl⟩
  · intro hmod n σ R ts hts
    rcases hts with ⟨⟨body, ⟨arity, sorts, rel, args⟩⟩, hcP, hhead, θ, hbody, hts_eq⟩
    dsimp only at hhead hts_eq
    cases hhead
    cases eq_of_heq hts_eq
    exact hmod ⟨body, ⟨n, σ, R, args⟩⟩ hcP θ hbody

/-- The least Herbrand model `M_P` of a set `P` of definite Constrained Horn Clauses, defined as
the Knaster–Tarski least fixed point `OrderHom.lfp (immediateConsequence P)`. -/
@[expose] def leastHerbrandModel {α : S → Type z} (P : Set (DefiniteClause L α)) :
    HerbrandInterp L :=
  OrderHom.lfp (immediateConsequence P)

/-- Definitional unfolding of `leastHerbrandModel`. -/
lemma leastHerbrandModel_def {α : S → Type z} (P : Set (DefiniteClause L α)) :
    leastHerbrandModel P = OrderHom.lfp (immediateConsequence P) := rfl

/-- The least Herbrand model `M_P` is a fixed point of `T_P`. -/
theorem immediateConsequence_leastHerbrandModel {α : S → Type z}
    (P : Set (DefiniteClause L α)) :
    immediateConsequence P (leastHerbrandModel P) = leastHerbrandModel P :=
  OrderHom.map_lfp (immediateConsequence P)

/-- The least Herbrand model `M_P` models every definite clause in `P`. -/
theorem leastHerbrandModel_models {α : S → Type z} (P : Set (DefiniteClause L α)) :
    ModelsDefinite (leastHerbrandModel P) P :=
  (immediateConsequence_le_iff_models P _).mp (OrderHom.map_lfp _).le

/-- Minimality: `leastHerbrandModel P` is contained in every Herbrand model of `P`. -/
theorem leastHerbrandModel_le {α : S → Type z} {P : Set (DefiniteClause L α)}
    {I : HerbrandInterp L} (hI : ModelsDefinite I P) :
    leastHerbrandModel P ≤ I :=
  OrderHom.lfp_le (immediateConsequence P) ((immediateConsequence_le_iff_models P I).mpr hI)

/-- Safe over-approximation theorem: if any Herbrand model `M` of the definite clauses `P` also
satisfies the negative clauses `Φ`, then the least Herbrand model `M_P` satisfies `Φ`. -/
theorem models_negative_of_overapprox {α : S → Type z} {P : Set (DefiniteClause L α)}
    {Φ : Set (NegativeClause L α)} {M : HerbrandInterp L}
    (hP : ModelsDefinite M P) (hΦ : ModelsNegative M Φ) :
    ModelsNegative (leastHerbrandModel P) Φ :=
  fun c hc ↦ (hΦ c hc).anti (leastHerbrandModel_le hP)

/-- Satisfiability of `P ∪ Φ` by some Herbrand model is equivalent to satisfaction of `Φ` in the
least Herbrand model `M_P`. -/
theorem exists_herbrand_model_iff_leastHerbrandModel {α : S → Type z}
    (P : Set (DefiniteClause L α)) (Φ : Set (NegativeClause L α)) :
    (∃ M : HerbrandInterp L, ModelsDefinite M P ∧ ModelsNegative M Φ) ↔
      ModelsNegative (leastHerbrandModel P) Φ := by
  constructor
  · rintro ⟨M, hP, hΦ⟩
    exact models_negative_of_overapprox hP hΦ
  · intro hΦ
    exact ⟨leastHerbrandModel P, leastHerbrandModel_models P, hΦ⟩

end SyntaxAndHerbrand

section FirstOrderBridge

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Translates a multi-sorted term over `BVar Γ` into a bounded term with empty free variables. -/
@[expose] def liftBVarTerm {Γ : List S} {s : S} (t : L.MSTerm (BVar Γ) s) :
    L.MSTerm (fun t' ↦ Empty ⊕ BVar Γ t') s :=
  t.relabel (fun _ v ↦ Sum.inr v)

/-- Realizing `liftBVarTerm t` in `I.toMSStructure` equals ground substitution. -/
lemma realize_liftBVarTerm (I : HerbrandInterp L) {Γ : List S}
    (xs : ∀ ⦃s⦄, BVar Γ s → GroundTerm L s) {s : S} (t : L.MSTerm (BVar Γ) s) :
    @MSTerm.realize S L (GroundTerm L) I.toMSStructure (fun t' ↦ Empty ⊕ BVar Γ t')
      (fun _ x ↦ Sum.elim Empty.elim (fun v ↦ xs v) x) s (liftBVarTerm t) = t.subst xs := by
  let _ : L.MSStructure (GroundTerm L) := I.toMSStructure
  rw [liftBVarTerm, MSTerm.realize_relabel]
  exact I.realize_eq_subst xs t

/-- Translates a predicate atom over bound variables `BVar Γ` into an atomic `MSBoundedFormula`. -/
@[expose] def PredAtom.toMSBoundedFormula {Γ : List S} (a : PredAtom L (BVar Γ)) :
    L.MSBoundedFormula (fun _ ↦ Empty) Γ :=
  MSBoundedFormula.rel a.rel (fun i ↦ liftBVarTerm (a.args i))

/-- Satisfaction of `a.toMSBoundedFormula` in `I.toMSStructure` agrees with `a.HoldsIn I`. -/
@[simp] lemma PredAtom.realize_toMSBoundedFormula (I : HerbrandInterp L) {Γ : List S}
    (a : PredAtom L (BVar Γ)) (xs : ∀ ⦃s⦄, BVar Γ s → GroundTerm L s) :
    @MSBoundedFormula.Realize S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty) Γ
      (a.toMSBoundedFormula) (fun _ e ↦ e.elim) xs ↔ a.HoldsIn I xs := by
  let _ : L.MSStructure (GroundTerm L) := I.toMSStructure
  rw [toMSBoundedFormula, MSBoundedFormula.realize_rel, HerbrandInterp.relMap_toMSStructure]
  simp only [realize_liftBVarTerm, PredAtom.holdsIn_iff]

/-- Translates a body literal over `BVar Γ` into a multi-sorted bounded formula. -/
@[expose] def BodyLit.toMSBoundedFormula {Γ : List S} :
    BodyLit L (BVar Γ) → L.MSBoundedFormula (fun _ ↦ Empty) Γ
  | .pred a => a.toMSBoundedFormula
  | .eq t₁ t₂ => MSBoundedFormula.equal (liftBVarTerm t₁) (liftBVarTerm t₂)
  | .neq t₁ t₂ => ∼(MSBoundedFormula.equal (liftBVarTerm t₁) (liftBVarTerm t₂))

/-- Satisfaction of `lit.toMSBoundedFormula` in `I.toMSStructure` agrees with `lit.HoldsIn I`. -/
@[simp] lemma BodyLit.realize_toMSBoundedFormula (I : HerbrandInterp L) {Γ : List S}
    (lit : BodyLit L (BVar Γ)) (xs : ∀ ⦃s⦄, BVar Γ s → GroundTerm L s) :
    @MSBoundedFormula.Realize S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty) Γ
      (lit.toMSBoundedFormula) (fun _ e ↦ e.elim) xs ↔ lit.HoldsIn I xs := by
  let _ : L.MSStructure (GroundTerm L) := I.toMSStructure
  cases lit with
  | pred a => exact a.realize_toMSBoundedFormula I xs
  | eq t₁ t₂ =>
    rw [toMSBoundedFormula, MSBoundedFormula.realize_equal]
    simp only [realize_liftBVarTerm, BodyLit.holdsIn_eq]
  | neq t₁ t₂ =>
    rw [toMSBoundedFormula, MSBoundedFormula.realize_not, MSBoundedFormula.realize_equal]
    simp only [realize_liftBVarTerm, BodyLit.holdsIn_neq, ne_eq]

/-- Folds a list of body literals as nested implications terminating in `concl`. -/
@[expose] def bodyImpFormula {Γ : List S} :
    List (BodyLit L (BVar Γ)) → L.MSBoundedFormula (fun _ ↦ Empty) Γ →
      L.MSBoundedFormula (fun _ ↦ Empty) Γ
  | [], concl => concl
  | lit :: lits, concl => MSBoundedFormula.imp lit.toMSBoundedFormula (bodyImpFormula lits concl)

private lemma realize_bodyImpFormula (I : HerbrandInterp L) {Γ : List S}
    (body : List (BodyLit L (BVar Γ))) (concl : L.MSBoundedFormula (fun _ ↦ Empty) Γ)
    (xs : ∀ ⦃s⦄, BVar Γ s → GroundTerm L s) :
    @MSBoundedFormula.Realize S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty) Γ
      (bodyImpFormula body concl) (fun _ e ↦ e.elim) xs ↔
      ((∀ lit ∈ body, lit.HoldsIn I xs) →
        @MSBoundedFormula.Realize S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty) Γ
          concl (fun _ e ↦ e.elim) xs) := by
  induction body with
  | nil => simp [bodyImpFormula]
  | cons lit lits ih =>
    have himp :
        @MSBoundedFormula.Realize S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty) Γ
          (bodyImpFormula (lit :: lits) concl) (fun _ e ↦ e.elim) xs ↔
          (@MSBoundedFormula.Realize S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty) Γ
            lit.toMSBoundedFormula (fun _ e ↦ e.elim) xs →
           @MSBoundedFormula.Realize S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty) Γ
            (bodyImpFormula lits concl) (fun _ e ↦ e.elim) xs) :=
      @MSBoundedFormula.realize_imp S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty) Γ
        lit.toMSBoundedFormula (bodyImpFormula lits concl) (fun _ e ↦ e.elim) xs
    rw [himp, BodyLit.realize_toMSBoundedFormula, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- Universal closure of a bounded formula over its bound-variable context `Γ`. -/
@[expose] def closeAll : ∀ {Γ : List S}, L.MSBoundedFormula (fun _ ↦ Empty) Γ → L.MSSentence
  | [], φ => φ
  | s :: _, φ => closeAll (MSBoundedFormula.all s φ)

private lemma realize_closeAll (I : HerbrandInterp L) {Γ : List S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    @MSSentence.Realize S L (GroundTerm L) I.toMSStructure (closeAll φ) ↔
      ∀ xs : ∀ ⦃s⦄, BVar Γ s → GroundTerm L s,
        @MSBoundedFormula.Realize S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty) Γ
          φ (fun _ e ↦ e.elim) xs := by
  induction Γ with
  | nil =>
    constructor
    · intro h xs
      have hxs : xs = BVar.elimNil := BVar.eq_elimNil xs
      subst hxs
      exact h
    · intro h
      exact h BVar.elimNil
  | cons s Γ ih =>
    simp only [closeAll]
    rw [ih (MSBoundedFormula.all s φ)]
    constructor
    · intro h xs
      have hcons : BVar.cons (xs BVar.zero) (fun ⦃t⦄ v ↦ xs v.succ) = xs := by
        funext t v
        cases v <;> rfl
      rw [← hcons]
      have hall := (@MSBoundedFormula.realize_all S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty)
        Γ (fun _ e ↦ e.elim) (fun ⦃t⦄ v ↦ xs v.succ) s φ).mp
        (h (fun ⦃t⦄ v ↦ xs v.succ))
      exact hall (xs BVar.zero)
    · intro h xs
      exact (@MSBoundedFormula.realize_all S L (GroundTerm L) I.toMSStructure (fun _ ↦ Empty)
        Γ (fun _ e ↦ e.elim) xs s φ).mpr fun a ↦ h (BVar.cons a xs)

/-- Translates a Constrained Horn Clause over a finite bound-variable context `Γ` into a
universally closed multi-sorted first-order sentence `L.MSSentence`. -/
@[expose] def HornClause.toMSSentence {Γ : List S} : HornClause L (BVar Γ) → L.MSSentence
  | .definite c => closeAll (bodyImpFormula c.body c.head.toMSBoundedFormula)
  | .negative c => closeAll (bodyImpFormula c.body ⊥)

/-- First-order Tarski satisfaction of `c.toMSSentence` in the Herbrand structure `I.toMSStructure`
is equivalent to Herbrand clause satisfaction `c.HoldsIn I`. -/
theorem HornClause.realize_toMSSentence_iff (I : HerbrandInterp L) {Γ : List S}
    (c : HornClause L (BVar Γ)) :
    @MSSentence.Realize S L (GroundTerm L) I.toMSStructure c.toMSSentence ↔ c.HoldsIn I := by
  let _ : L.MSStructure (GroundTerm L) := I.toMSStructure
  cases c with
  | definite c =>
    simp only [toMSSentence, realize_closeAll, realize_bodyImpFormula,
      PredAtom.realize_toMSBoundedFormula, HornClause.holdsIn_definite, DefiniteClause.holdsIn_iff]
  | negative c =>
    rw [toMSSentence, realize_closeAll]
    simp only [realize_bodyImpFormula, MSBoundedFormula.realize_bot, HornClause.holdsIn_negative,
      NegativeClause.holdsIn_iff]

end FirstOrderBridge

end PaperLib.HornClauses
