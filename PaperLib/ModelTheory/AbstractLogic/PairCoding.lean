module

public import PaperLib.ModelTheory.AbstractLogic.Defs

import TauCeti.ModelTheory.BackAndForth.Countable

/-!
# Two-Structure Back-and-Forth Extension Coding over Finite Signatures

This module constructs the finitary first-order pair-coding expansion underlying the bridge from
the countable downward Löwenheim–Skolem property and regularity to Karp back-and-forth invariance
over finite signatures (`L` with `[Finite (Σ l, L.Functions l)]` and
`[Finite (Σ l, L.Relations l)]`):

1. **Pair-Coding Signature Expansion (`FirstOrder.Language.bfPairLanguage`)**: adjoins two disjoint
   copies of `L` via canonical inclusions `inlL` and `inrL`, unary predicates `bfLeftPred` ($P_1$),
   `bfRightPred` ($P_2$), and `bfIdxPred` ($I$), and a ternary slice-graph relation `bfGraphRel`
   ($G$), preserving finiteness and countability of symbol sets across all arities.
2. **Back-and-Forth Extension Sentence (`FirstOrder.Language.bfPairSentence`)**: a single finitary
   sentence $\Psi_{\mathrm{bf}}$ asserting that $P_1$ and $P_2$ cut out nonempty `L`-substructures
   `bfLeftSub` and `bfRightSub`, $I$ is nonempty, each $s \in I$ slices $G$ as the graph of a
   partial `L`-isomorphism between `L`-substructures of $P_1$ and $P_2$, and $I$ is closed under
   forth and back extensions with respect to slice inclusion.
3. **Backward Decoding and Forward Model Construction**: any model of `bfPairSentence L` decodes to
   `TauCeti.PotentialIso (bfLeftSub hW) (bfRightSub hW)` (`potentialIso_bfLeftSub_bfRightSub`, and
   `L`-isomorphism on countable models via `nonempty_equiv_bfLeftSub_bfRightSub_of_countable`), and
   any nonempty potentially isomorphic `L`-structures embed as `bfLeftSub` and `bfRightSub` inside a
   model of `bfPairSentence L` (`exists_bfPairSentence_model_of_potentialIso`), together with
   nontrivial positive and negative witnesses over `pemptyLanguage`
   (`exists_nontrivial_bfPairSentence_and_not`).

## Main declarations

- `FirstOrder.Language.allLast`, `FirstOrder.Language.realize_allLast`,
  `FirstOrder.Language.predSubstructureSentence`,
  `FirstOrder.Language.realize_predSubstructureSentence`, `FirstOrder.Language.injSubEquiv`,
  `FirstOrder.Language.evalLeft`, `FirstOrder.Language.evalRight`
- `FirstOrder.Language.BfPairExtraRel`, `FirstOrder.Language.bfPairLanguage`,
  `FirstOrder.Language.inlL`, `FirstOrder.Language.inrL`
- `FirstOrder.Language.bfLeftPred`, `FirstOrder.Language.bfRightPred`,
  `FirstOrder.Language.bfIdxPred`, `FirstOrder.Language.bfGraphRel`
- `FirstOrder.Language.bfPairSentence`, `FirstOrder.Language.bfLeftSub`,
  `FirstOrder.Language.bfRightSub`
- `FirstOrder.Language.potentialIso_bfLeftSub_bfRightSub`,
  `FirstOrder.Language.nonempty_equiv_bfLeftSub_bfRightSub_of_countable`,
  `FirstOrder.Language.exists_bfPairSentence_model_of_potentialIso`,
  `FirstOrder.Language.exists_nontrivial_bfPairSentence_and_not`
-/

public section

open FirstOrder

namespace FirstOrder.Language

universe u v w

/-! ### 1. Formula and Substructure Coding Helpers -/

section CodingHelpers

/-- Universally quantifies over the last `k` bound variables of a bounded formula
`φ : L'.BoundedFormula α (n + k)`, producing a bounded formula with `n` bound variables. -/
def allLast {L' : Language.{u, v}} {α : Type*} :
    ∀ {n k : ℕ}, L'.BoundedFormula α (n + k) → L'.BoundedFormula α n
  | _, 0, φ => φ
  | _, _ + 1, φ => allLast φ.all

/-- Quantifying over zero trailing bound variables via `allLast` is the identity. -/
theorem allLast_zero {L' : Language.{u, v}} {α : Type*} {n : ℕ}
    (φ : L'.BoundedFormula α (n + 0)) : allLast (n := n) (k := 0) φ = φ := by rfl

/-- Quantifying over `k + 1` trailing bound variables via `allLast` peels one outermost `.all`
quantifier. -/
theorem allLast_succ {L' : Language.{u, v}} {α : Type*} {n k : ℕ}
    (φ : L'.BoundedFormula α (n + (k + 1))) :
    allLast (n := n) (k := k + 1) φ = allLast φ.all := by rfl

/-- Realization of `allLast φ` universally quantifies over all trailing `k`-tuples appended to
`xs`. -/
@[simp, grind =] theorem realize_allLast {L' : Language.{u, v}} {α : Type*} {W : Type w}
    [L'.Structure W] {n k : ℕ} (φ : L'.BoundedFormula α (n + k)) (v : α → W) (xs : Fin n → W) :
    (allLast φ).Realize v xs ↔ ∀ ys : Fin k → W, φ.Realize v (Fin.append xs ys) := by
  induction k generalizing n with
  | zero =>
    have happ (ys : Fin 0 → W) : Fin.append xs ys = xs := funext fun i ↦ by
      dsimp [Fin.append, Fin.addCases]; split_ifs with hi
      · rfl
      · exact (hi i.2).elim
    exact ⟨fun h ys ↦ by rwa [happ], fun h ↦ by have h0 := h Fin.elim0; rwa [happ] at h0⟩
  | succ k ih =>
    simp only [allLast_succ, ih φ.all xs, BoundedFormula.realize_all, ← Fin.append_snoc]
    exact ⟨fun h zs ↦ by simpa only [Fin.snoc_init_self] using h (Fin.init zs) (zs (Fin.last k)),
      fun h ys y ↦ h (Fin.snoc ys y)⟩

/-- Finitary `L'`-sentence asserting that the unary relation symbol `P` defines a nonempty subset
closed under every `L`-function symbol translated along `j : L →ᴸ L'`. -/
noncomputable def predSubstructureSentence {L L' : Language.{u, v}}
    [Finite (Σ l, L.Functions l)] (j : L →ᴸ L') (P : L'.Relations 1) : L'.Sentence :=
  (P.boundedFormula₁ &(0 : Fin 1)).ex ⊓
    BoundedFormula.iInf fun s : Σ m, L.Functions m ↦
      allLast (n := 0) (k := s.1)
        ((BoundedFormula.iInf fun i : Fin s.1 ↦ P.boundedFormula₁ &(Fin.natAdd 0 i)).imp
          (P.boundedFormula₁ (Term.func (j.onFunction s.2) fun i ↦ &(Fin.natAdd 0 i))))

/-- Unfolding equation for `predSubstructureSentence`. -/
theorem predSubstructureSentence_def {L L' : Language.{u, v}}
    [Finite (Σ l, L.Functions l)] (j : L →ᴸ L') (P : L'.Relations 1) :
    predSubstructureSentence j P =
      ((P.boundedFormula₁ &(0 : Fin 1)).ex ⊓
        BoundedFormula.iInf fun s : Σ m, L.Functions m ↦
          allLast (n := 0) (k := s.1)
            ((BoundedFormula.iInf fun i : Fin s.1 ↦ P.boundedFormula₁ &(Fin.natAdd 0 i)).imp
              (P.boundedFormula₁ (Term.func (j.onFunction s.2) fun i ↦ &(Fin.natAdd 0 i))))) := by
  rfl

/-- An `L'`-structure `W` satisfies `predSubstructureSentence j P` iff `P` is nonempty on `W` and
closed under every `L`-function symbol translated along `j`. -/
@[simp, grind =] theorem realize_predSubstructureSentence {L L' : Language.{u, v}}
    [Finite (Σ l, L.Functions l)] {W : Type w} [L'.Structure W]
    (j : L →ᴸ L') (P : L'.Relations 1) :
    W ⊨ predSubstructureSentence j P ↔
      (∃ x : W, Structure.RelMap P ![x]) ∧
      ∀ {m : ℕ} (f : L.Functions m) (xs : Fin m → W),
        (∀ i, Structure.RelMap P ![xs i]) →
          Structure.RelMap P ![Structure.funMap (j.onFunction f) xs] := by
  have hsnoc (x : W) : Fin.snoc (α := fun _ ↦ W) (default : Fin 0 → W) x 0 = x :=
    Fin.snoc_last (n := 0) (α := fun _ ↦ W) x default
  simp only [predSubstructureSentence_def, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_iInf,
    realize_allLast, BoundedFormula.realize_imp, BoundedFormula.realize_rel₁,
    Term.realize_func, Function.comp_apply, Term.realize_var, Sum.elim_inr, Sigma.forall,
    Fin.append_right, hsnoc]

/-- Constructs a first-order `L`-isomorphism `M ≃[L] A` from an injective map `ι : M → W` onto an
`L`-substructure `A` of the `j`-reduct `j.reduct W` preserving all `L`-functions and preserving
and reflecting all `L`-relations. -/
noncomputable def injSubEquiv {L L' : Language.{u, v}} {M : Type*} {W : Type*} [L.Structure M]
    (j : L →ᴸ L') [L'.Structure W] (ι : M → W) (hι : Function.Injective ι)
    (A : @Substructure L W (j.reduct W)) (hA : ∀ w : W, w ∈ A ↔ ∃ m : M, w = ι m)
    (hfun : ∀ {k : ℕ} (f : L.Functions k) (xs : Fin k → M),
      Structure.funMap (j.onFunction f) (ι ∘ xs) = ι (Structure.funMap f xs))
    (hrel : ∀ {k : ℕ} (R : L.Relations k) (xs : Fin k → M),
      Structure.RelMap (j.onRelation R) (ι ∘ xs) ↔ Structure.RelMap R xs) :
    @Language.Equiv L M A _ (@Substructure.inducedStructure L W (j.reduct W) A) :=
  let _ : L.Structure W := j.reduct W
  { toFun := fun m ↦ ⟨ι m, (hA _).mpr ⟨m, rfl⟩⟩
    invFun := fun a ↦ ((hA a.1).mp a.2).choose
    left_inv := fun m ↦ hι ((hA (ι m)).mp ((hA (ι m)).mpr ⟨m, rfl⟩)).choose_spec.symm
    right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext ((hA w).mp hw).choose_spec.symm
    map_fun' := fun {_} f xs ↦ Subtype.ext (hfun f xs).symm
    map_rel' := fun {_} R xs ↦ hrel R xs }

/-- Evaluation of `injSubEquiv` at any element `m : M` yields `⟨ι m, _⟩` in `A`. -/
@[simp, grind =] theorem injSubEquiv_apply {L L' : Language.{u, v}} {M : Type*} {W : Type*}
    [L.Structure M] (j : L →ᴸ L') [L'.Structure W] (ι : M → W) (hι : Function.Injective ι)
    (A : @Substructure L W (j.reduct W)) (hA : ∀ w : W, w ∈ A ↔ ∃ m : M, w = ι m)
    (hfun : ∀ {k : ℕ} (f : L.Functions k) (xs : Fin k → M),
      Structure.funMap (j.onFunction f) (ι ∘ xs) = ι (Structure.funMap f xs))
    (hrel : ∀ {k : ℕ} (R : L.Relations k) (xs : Fin k → M),
      Structure.RelMap (j.onRelation R) (ι ∘ xs) ↔ Structure.RelMap R xs) (m : M) :
    injSubEquiv j ι hι A hA hfun hrel m = ⟨ι m, (hA _).mpr ⟨m, rfl⟩⟩ := by rfl

/-- Left-summand projection `(M ⊕ N) ⊕ α → M`, returning `m` on `.inl (.inl m)` and the default
value `m₀` on all other summands. -/
@[expose] def evalLeft {M N α : Type*} (m₀ : M) : (M ⊕ N) ⊕ α → M
  | .inl (.inl m) => m
  | _ => m₀

/-- `evalLeft` recovers `m` on the left-left summand `.inl (.inl m)`. -/
@[simp, grind =] theorem evalLeft_inl_inl {M N α : Type*} (m₀ m : M) :
    evalLeft (N := N) (α := α) m₀ (.inl (.inl m)) = m := rfl

/-- `evalLeft` returns the default value `m₀` on the left-right summand `.inl (.inr n)`. -/
@[simp, grind =] theorem evalLeft_inl_inr {M N α : Type*} (m₀ : M) (n : N) :
    evalLeft (α := α) m₀ (.inl (.inr n)) = m₀ := rfl

/-- `evalLeft` returns the default value `m₀` on the right summand `.inr a`. -/
@[simp, grind =] theorem evalLeft_inr {M N α : Type*} (m₀ : M) (a : α) :
    evalLeft (N := N) m₀ (.inr a) = m₀ := rfl

/-- Right-summand projection `(M ⊕ N) ⊕ α → N`, returning `n` on `.inl (.inr n)` and the default
value `n₀` on all other summands. -/
@[expose] def evalRight {M N α : Type*} (n₀ : N) : (M ⊕ N) ⊕ α → N
  | .inl (.inr n) => n
  | _ => n₀

/-- `evalRight` recovers `n` on the left-right summand `.inl (.inr n)`. -/
@[simp, grind =] theorem evalRight_inl_inr {M N α : Type*} (n₀ n : N) :
    evalRight (M := M) (α := α) n₀ (.inl (.inr n)) = n := rfl

/-- `evalRight` returns the default value `n₀` on the left-left summand `.inl (.inl m)`. -/
@[simp, grind =] theorem evalRight_inl_inl {M N α : Type*} (n₀ : N) (m : M) :
    evalRight (α := α) n₀ (.inl (.inl m)) = n₀ := rfl

/-- `evalRight` returns the default value `n₀` on the right summand `.inr a`. -/
@[simp, grind =] theorem evalRight_inr {M N α : Type*} (n₀ : N) (a : α) :
    evalRight (M := M) n₀ (.inr a) = n₀ := rfl

end CodingHelpers

/-! ### 2. Two-Structure Back-and-Forth Extension Coding over Finite Signatures -/

/-- Auxiliary relation symbols adjoined to two disjoint copies of `L` in `bfPairLanguage`: unary
predicates `leftPred` ($P_1$), `rightPred` ($P_2$), `idxPred` ($I$), and ternary graph `graphRel`
($G$). -/
inductive BfPairExtraRel : ℕ → Type v
  /-- Left substructure predicate $P_1$. -/
  | leftPred : BfPairExtraRel 1
  /-- Right substructure predicate $P_2$. -/
  | rightPred : BfPairExtraRel 1
  /-- Partial-isomorphism index predicate $I$. -/
  | idxPred : BfPairExtraRel 1
  /-- Ternary slice-graph relation $G(s, x, y)$. -/
  | graphRel : BfPairExtraRel 3

/-- Expanded signature $\mathcal{L}^+$ over `L` carrying two disjoint copies of `L`, unary
predicates `bfLeftPred`, `bfRightPred`, `bfIdxPred`, and ternary graph relation `bfGraphRel`. -/
@[expose] def bfPairLanguage (L : Language.{u, v}) : Language.{u, v} :=
  ⟨fun n ↦ L.Functions n ⊕ L.Functions n,
   fun n ↦ (L.Relations n ⊕ L.Relations n) ⊕ BfPairExtraRel.{v} n⟩

/-- Definitional unfolding of `bfPairLanguage`. -/
theorem bfPairLanguage_def (L : Language.{u, v}) :
    bfPairLanguage L = ⟨fun n ↦ L.Functions n ⊕ L.Functions n,
      fun n ↦ (L.Relations n ⊕ L.Relations n) ⊕ BfPairExtraRel.{v} n⟩ := rfl

/-- Function symbols of `bfPairLanguage L` in arity `n`. -/
@[simp, grind =] theorem bfPairLanguage_functions (L : Language.{u, v}) (n : ℕ) :
    (bfPairLanguage L).Functions n = (L.Functions n ⊕ L.Functions n) := rfl

/-- Relation symbols of `bfPairLanguage L` in arity `n`. -/
@[simp, grind =] theorem bfPairLanguage_relations (L : Language.{u, v}) (n : ℕ) :
    (bfPairLanguage L).Relations n = ((L.Relations n ⊕ L.Relations n) ⊕ BfPairExtraRel.{v} n) :=
  rfl

/-- Canonical left signature inclusion `L →ᴸ bfPairLanguage L`. -/
@[expose] def inlL (L : Language.{u, v}) : L →ᴸ bfPairLanguage L :=
  ⟨fun _ ↦ .inl, fun _ ↦ .inl ∘ .inl⟩

/-- Canonical right signature inclusion `L →ᴸ bfPairLanguage L`. -/
@[expose] def inrL (L : Language.{u, v}) : L →ᴸ bfPairLanguage L :=
  ⟨fun _ ↦ .inr, fun _ ↦ .inl ∘ .inr⟩

/-- Definitional unfolding of `inlL`. -/
theorem inlL_def (L : Language.{u, v}) : inlL L = ⟨fun _ ↦ .inl, fun _ ↦ .inl ∘ .inl⟩ := rfl

/-- Definitional unfolding of `inrL`. -/
theorem inrL_def (L : Language.{u, v}) : inrL L = ⟨fun _ ↦ .inr, fun _ ↦ .inl ∘ .inr⟩ := rfl

/-- Action of `inlL L` on function symbols. -/
@[simp, grind =] theorem inlL_onFunction {L : Language.{u, v}} {n : ℕ} (f : L.Functions n) :
    (inlL L).onFunction f = .inl f := rfl

/-- Action of `inlL L` on relation symbols. -/
@[simp, grind =] theorem inlL_onRelation {L : Language.{u, v}} {n : ℕ} (R : L.Relations n) :
    (inlL L).onRelation R = .inl (.inl R) := rfl

/-- Action of `inrL L` on function symbols. -/
@[simp, grind =] theorem inrL_onFunction {L : Language.{u, v}} {n : ℕ} (f : L.Functions n) :
    (inrL L).onFunction f = .inr f := rfl

/-- Action of `inrL L` on relation symbols. -/
@[simp, grind =] theorem inrL_onRelation {L : Language.{u, v}} {n : ℕ} (R : L.Relations n) :
    (inrL L).onRelation R = .inl (.inr R) := rfl

/-- Left substructure unary relation symbol $P_1$ in `bfPairLanguage L`. -/
@[expose] def bfLeftPred (L : Language.{u, v}) : (bfPairLanguage L).Relations 1 := .inr .leftPred

/-- Right substructure unary relation symbol $P_2$ in `bfPairLanguage L`. -/
@[expose] def bfRightPred (L : Language.{u, v}) : (bfPairLanguage L).Relations 1 := .inr .rightPred

/-- Index-sort unary relation symbol $I$ in `bfPairLanguage L`. -/
@[expose] def bfIdxPred (L : Language.{u, v}) : (bfPairLanguage L).Relations 1 := .inr .idxPred

/-- Ternary partial-isomorphism graph relation symbol $G$ in `bfPairLanguage L`. -/
@[expose] def bfGraphRel (L : Language.{u, v}) : (bfPairLanguage L).Relations 3 := .inr .graphRel

/-- Definitional unfolding of `bfLeftPred`. -/
theorem bfLeftPred_def (L : Language.{u, v}) : bfLeftPred L = .inr .leftPred := rfl

/-- Definitional unfolding of `bfRightPred`. -/
theorem bfRightPred_def (L : Language.{u, v}) : bfRightPred L = .inr .rightPred := rfl

/-- Definitional unfolding of `bfIdxPred`. -/
theorem bfIdxPred_def (L : Language.{u, v}) : bfIdxPred L = .inr .idxPred := rfl

/-- Definitional unfolding of `bfGraphRel`. -/
theorem bfGraphRel_def (L : Language.{u, v}) : bfGraphRel L = .inr .graphRel := rfl

private theorem surjective_bfPairExtraRel :
    Function.Surjective (![⟨1, .leftPred⟩, ⟨1, .rightPred⟩, ⟨1, .idxPred⟩, ⟨3, .graphRel⟩] :
      Fin 4 → Σ l, BfPairExtraRel.{v} l) := fun
  | ⟨_, .leftPred⟩ => ⟨0, rfl⟩ | ⟨_, .rightPred⟩ => ⟨1, rfl⟩
  | ⟨_, .idxPred⟩ => ⟨2, rfl⟩ | ⟨_, .graphRel⟩ => ⟨3, rfl⟩

/-- `bfPairLanguage L` has finitely many function symbols whenever `L` does. -/
instance instFiniteFunctionsBfPairLanguage {L : Language.{u, v}} [Finite (Σ l, L.Functions l)] :
    Finite (Σ l, (bfPairLanguage L).Functions l) :=
  Finite.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

/-- `bfPairLanguage L` has finitely many relation symbols whenever `L` does. -/
instance instFiniteRelationsBfPairLanguage {L : Language.{u, v}} [Finite (Σ l, L.Relations l)] :
    Finite (Σ l, (bfPairLanguage L).Relations l) :=
  have : Finite (Σ l, L.Relations l ⊕ L.Relations l) :=
    Finite.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm
  have : Finite (Σ l, BfPairExtraRel.{v} l) := Finite.of_surjective _ surjective_bfPairExtraRel
  Finite.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

/-- `bfPairLanguage L` has countably many function symbols whenever `L` does. -/
instance instCountableFunctionsBfPairLanguage {L : Language.{u, v}}
    [Countable (Σ l, L.Functions l)] : Countable (Σ l, (bfPairLanguage L).Functions l) :=
  Countable.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

/-- `bfPairLanguage L` has countably many relation symbols whenever `L` does. -/
instance instCountableRelationsBfPairLanguage {L : Language.{u, v}}
    [Countable (Σ l, L.Relations l)] : Countable (Σ l, (bfPairLanguage L).Relations l) :=
  have : Countable (Σ l, L.Relations l ⊕ L.Relations l) :=
    Countable.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm
  have : Countable (Σ l, BfPairExtraRel.{v} l) := surjective_bfPairExtraRel.countable
  Countable.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

section BfPairCoding

variable {L : Language.{u, v}}

private theorem realize_rel3 {L' : Language.{u, v}} {W : Type w} [L'.Structure W]
    (G : L'.Relations 3) {n : ℕ} (t₀ t₁ t₂ : L'.Term (Empty ⊕ Fin n)) (v : Empty → W)
    (xs : Fin n → W) :
    (G.boundedFormula ![t₀, t₁, t₂]).Realize v xs ↔
      Structure.RelMap G ![t₀.realize (Sum.elim v xs), t₁.realize (Sum.elim v xs),
        t₂.realize (Sum.elim v xs)] := by
  rw [BoundedFormula.realize_rel]
  exact Eq.to_iff (congrArg (Structure.RelMap G) (funext fun
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl))

private theorem snoc_at {W : Type w} {n : ℕ} (v : Fin n → W) (a : W) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ W) v a i = if h : i.1 < n then v ⟨i.1, h⟩ else a := by
  split_ifs with h
  · exact Fin.snoc_castSucc (α := fun _ ↦ W) a v ⟨i.1, h⟩
  · have hi : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hi, Fin.snoc_last]

private def graphAtom (L : Language.{u, v}) {n : ℕ} (s x y : Fin n) :
    (bfPairLanguage L).BoundedFormula Empty n :=
  (bfGraphRel L).boundedFormula ![&s, &x, &y]

private theorem realize_graphAtom {W : Type w} [(bfPairLanguage L).Structure W]
    {n : ℕ} (s x y : Fin n) (v : Empty → W) (xs : Fin n → W) :
    (graphAtom L s x y).Realize v xs ↔ Structure.RelMap (bfGraphRel L) ![xs s, xs x, xs y] := by
  simp only [graphAtom, realize_rel3, Function.comp_apply, Term.realize_var, Sum.elim_inr]

private noncomputable def bfMapFunsFormula (L : Language.{u, v}) [Finite (Σ l, L.Functions l)] :
    (bfPairLanguage L).BoundedFormula Empty 1 :=
  BoundedFormula.iInf fun s : Σ m, L.Functions m ↦
    allLast (n := 1) (k := s.1) (allLast (n := 1 + s.1) (k := s.1)
      ((BoundedFormula.iInf fun i : Fin s.1 ↦
          graphAtom L (Fin.castAdd s.1 (Fin.castAdd s.1 0))
            (Fin.castAdd s.1 (Fin.natAdd 1 i)) (Fin.natAdd (1 + s.1) i)).imp
        ((bfGraphRel L).boundedFormula
          ![&(Fin.castAdd s.1 (Fin.castAdd s.1 0)),
            Term.func ((inlL L).onFunction s.2) (fun i ↦ &(Fin.castAdd s.1 (Fin.natAdd 1 i))),
            Term.func ((inrL L).onFunction s.2) (fun i ↦ &(Fin.natAdd (1 + s.1) i))])))

private theorem realize_bfMapFunsFormula [Finite (Σ l, L.Functions l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (v : Empty → W) (ws : Fin 1 → W) :
    (bfMapFunsFormula L).Realize v ws ↔
      ∀ {m : ℕ} (f : L.Functions m) (xs ys : Fin m → W),
        (∀ i, Structure.RelMap (bfGraphRel L) ![ws 0, xs i, ys i]) →
          Structure.RelMap (bfGraphRel L)
            ![ws 0, Structure.funMap ((inlL L).onFunction f) xs,
              Structure.funMap ((inrL L).onFunction f) ys] := by
  simp only [bfMapFunsFormula, BoundedFormula.realize_iInf, realize_allLast,
    BoundedFormula.realize_imp, realize_graphAtom, realize_rel3, Term.realize_func,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Sigma.forall, Fin.append_left,
    Fin.append_right]

private noncomputable def bfMapRelsFormula (L : Language.{u, v}) [Finite (Σ l, L.Relations l)] :
    (bfPairLanguage L).BoundedFormula Empty 1 :=
  BoundedFormula.iInf fun s : Σ m, L.Relations m ↦
    allLast (n := 1) (k := s.1) (allLast (n := 1 + s.1) (k := s.1)
      ((BoundedFormula.iInf fun i : Fin s.1 ↦
          graphAtom L (Fin.castAdd s.1 (Fin.castAdd s.1 0))
            (Fin.castAdd s.1 (Fin.natAdd 1 i)) (Fin.natAdd (1 + s.1) i)).imp
        ((((inlL L).onRelation s.2).boundedFormula
            (fun i ↦ &(Fin.castAdd s.1 (Fin.natAdd 1 i)))).iff
          (((inrL L).onRelation s.2).boundedFormula (fun i ↦ &(Fin.natAdd (1 + s.1) i))))))

private theorem realize_bfMapRelsFormula [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (v : Empty → W) (ws : Fin 1 → W) :
    (bfMapRelsFormula L).Realize v ws ↔
      ∀ {m : ℕ} (R : L.Relations m) (xs ys : Fin m → W),
        (∀ i, Structure.RelMap (bfGraphRel L) ![ws 0, xs i, ys i]) →
          (Structure.RelMap ((inlL L).onRelation R) xs ↔
            Structure.RelMap ((inrL L).onRelation R) ys) := by
  simp only [bfMapRelsFormula, BoundedFormula.realize_iInf, realize_allLast,
    BoundedFormula.realize_imp, realize_graphAtom, BoundedFormula.realize_iff,
    BoundedFormula.realize_rel, Function.comp_apply, Term.realize_var, Sum.elim_inr, Sigma.forall,
    Fin.append_left, Fin.append_right]

/-- Finitary first-order sentence $\Psi_{\mathrm{bf}}$ over `bfPairLanguage L` asserting that
`bfLeftPred` and `bfRightPred` cut out nonempty `L`-substructures (along `inlL L` and `inrL L`),
`bfIdxPred` is nonempty, every `s` in `bfIdxPred` slices `bfGraphRel` as the graph of a partial
`L`-isomorphism between `L`-substructures of `bfLeftPred` and `bfRightPred`, and `bfIdxPred` is
closed under forth and back extensions with respect to slice inclusion. -/
noncomputable def bfPairSentence (L : Language.{u, v})
    [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)] : (bfPairLanguage L).Sentence :=
  predSubstructureSentence (inlL L) (bfLeftPred L) ⊓
    predSubstructureSentence (inrL L) (bfRightPred L) ⊓
    ((bfIdxPred L).boundedFormula₁ &(0 : Fin 1)).ex ⊓
    (((bfIdxPred L).boundedFormula₁ &0).imp
      (((graphAtom L 0 1 2).imp
          ((bfLeftPred L).boundedFormula₁ &1 ⊓ (bfRightPred L).boundedFormula₁ &2)).all.all ⊓
        ((graphAtom L 0 1 2 ⊓ graphAtom L 0 1 3).imp ((&2).bdEqual (&3))).all.all.all ⊓
        ((graphAtom L 0 1 3 ⊓ graphAtom L 0 2 3).imp ((&1).bdEqual (&2))).all.all.all ⊓
        bfMapFunsFormula L ⊓ bfMapRelsFormula L)).all ⊓
    (((bfIdxPred L).boundedFormula₁ &0).imp (((bfLeftPred L).boundedFormula₁ &1).imp
      (((bfIdxPred L).boundedFormula₁ &2 ⊓ ((graphAtom L 0 3 4).imp (graphAtom L 2 3 4)).all.all ⊓
          (graphAtom L 2 1 3).ex).ex)).all).all ⊓
    (((bfIdxPred L).boundedFormula₁ &0).imp (((bfRightPred L).boundedFormula₁ &1).imp
      (((bfIdxPred L).boundedFormula₁ &2 ⊓ ((graphAtom L 0 3 4).imp (graphAtom L 2 3 4)).all.all ⊓
          (graphAtom L 2 3 1).ex).ex)).all).all

private structure BfPairSpec (W : Type w) [(bfPairLanguage L).Structure W] : Prop where
  left_ne : ∃ x : W, Structure.RelMap (bfLeftPred L) ![x]
  left_fun : ∀ {m : ℕ} (f : L.Functions m) (xs : Fin m → W),
    (∀ i, Structure.RelMap (bfLeftPred L) ![xs i]) →
      Structure.RelMap (bfLeftPred L) ![Structure.funMap ((inlL L).onFunction f) xs]
  right_ne : ∃ y : W, Structure.RelMap (bfRightPred L) ![y]
  right_fun : ∀ {m : ℕ} (f : L.Functions m) (ys : Fin m → W),
    (∀ i, Structure.RelMap (bfRightPred L) ![ys i]) →
      Structure.RelMap (bfRightPred L) ![Structure.funMap ((inrL L).onFunction f) ys]
  idx_ne : ∃ s : W, Structure.RelMap (bfIdxPred L) ![s]
  typing : ∀ {s x y : W}, Structure.RelMap (bfIdxPred L) ![s] →
    Structure.RelMap (bfGraphRel L) ![s, x, y] →
      Structure.RelMap (bfLeftPred L) ![x] ∧ Structure.RelMap (bfRightPred L) ![y]
  uniq_r : ∀ {s x y₁ y₂ : W}, Structure.RelMap (bfIdxPred L) ![s] →
    Structure.RelMap (bfGraphRel L) ![s, x, y₁] → Structure.RelMap (bfGraphRel L) ![s, x, y₂] →
      y₁ = y₂
  uniq_l : ∀ {s x₁ x₂ y : W}, Structure.RelMap (bfIdxPred L) ![s] →
    Structure.RelMap (bfGraphRel L) ![s, x₁, y] → Structure.RelMap (bfGraphRel L) ![s, x₂, y] →
      x₁ = x₂
  map_fun : ∀ {s : W}, Structure.RelMap (bfIdxPred L) ![s] →
    ∀ {m : ℕ} (f : L.Functions m) (xs ys : Fin m → W),
      (∀ i, Structure.RelMap (bfGraphRel L) ![s, xs i, ys i]) →
        Structure.RelMap (bfGraphRel L)
          ![s, Structure.funMap ((inlL L).onFunction f) xs,
            Structure.funMap ((inrL L).onFunction f) ys]
  map_rel : ∀ {s : W}, Structure.RelMap (bfIdxPred L) ![s] →
    ∀ {m : ℕ} (R : L.Relations m) (xs ys : Fin m → W),
      (∀ i, Structure.RelMap (bfGraphRel L) ![s, xs i, ys i]) →
        (Structure.RelMap ((inlL L).onRelation R) xs ↔ Structure.RelMap ((inrL L).onRelation R) ys)
  forth : ∀ {s x : W}, Structure.RelMap (bfIdxPred L) ![s] →
    Structure.RelMap (bfLeftPred L) ![x] → ∃ t : W, Structure.RelMap (bfIdxPred L) ![t] ∧
      (∀ u v, Structure.RelMap (bfGraphRel L) ![s, u, v] →
        Structure.RelMap (bfGraphRel L) ![t, u, v]) ∧
      ∃ y, Structure.RelMap (bfGraphRel L) ![t, x, y]
  back : ∀ {s y : W}, Structure.RelMap (bfIdxPred L) ![s] →
    Structure.RelMap (bfRightPred L) ![y] → ∃ t : W, Structure.RelMap (bfIdxPred L) ![t] ∧
      (∀ u v, Structure.RelMap (bfGraphRel L) ![s, u, v] →
        Structure.RelMap (bfGraphRel L) ![t, u, v]) ∧
      ∃ x, Structure.RelMap (bfGraphRel L) ![t, x, y]

private theorem realize_bfPairSentence_iff [Finite (Σ l, L.Functions l)]
    [Finite (Σ l, L.Relations l)] {W : Type w} [(bfPairLanguage L).Structure W] :
    W ⊨ bfPairSentence L ↔ BfPairSpec (L := L) W := by
  rw [bfPairSentence, Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf,
    Sentence.realize_inf, Sentence.realize_inf,
    realize_predSubstructureSentence (W := W) (inlL L) (bfLeftPred L),
    realize_predSubstructureSentence (W := W) (inrL L) (bfRightPred L)]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₁, realize_bfMapFunsFormula,
    realize_bfMapRelsFormula, realize_graphAtom, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, snoc_at, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, show (3 : Fin 5).1 = 3 from rfl,
    show (4 : Fin 5).1 = 4 from rfl, Nat.lt_irrefl, Nat.zero_lt_succ, Nat.succ_lt_succ_iff,
    dite_true, dite_false]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨hneL, hclL⟩, ⟨hneR, hclR⟩⟩, hidx⟩, hslice⟩, hforth⟩, hback⟩ ↦
      ⟨hneL, hclL, hneR, hclR, hidx, fun hs hxy ↦ (hslice _ hs).1.1.1.1 _ _ hxy,
        fun hs h₁ h₂ ↦ (hslice _ hs).1.1.1.2 _ _ _ ⟨h₁, h₂⟩,
        fun hs h₁ h₂ ↦ (hslice _ hs).1.1.2 _ _ _ ⟨h₁, h₂⟩,
        fun hs ↦ (hslice _ hs).1.2, fun hs ↦ (hslice _ hs).2,
        fun hs hx ↦ let ⟨t, ⟨⟨ht, hst⟩, hy⟩⟩ := hforth _ hs _ hx; ⟨t, ht, hst, hy⟩,
        fun hs hy ↦ let ⟨t, ⟨⟨ht, hst⟩, hx⟩⟩ := hback _ hs _ hy; ⟨t, ht, hst, hx⟩⟩,
    fun h ↦ ⟨⟨⟨⟨⟨⟨h.left_ne, h.left_fun⟩, ⟨h.right_ne, h.right_fun⟩⟩, h.idx_ne⟩,
      fun s hs ↦ ⟨⟨⟨⟨fun _ _ ↦ h.typing hs, fun _ _ _ ⟨h₁, h₂⟩ ↦ h.uniq_r hs h₁ h₂⟩,
        fun _ _ _ ⟨h₁, h₂⟩ ↦ h.uniq_l hs h₁ h₂⟩, h.map_fun hs⟩, h.map_rel hs⟩⟩,
      fun s hs x hx ↦ let ⟨t, ht, hst, hy⟩ := h.forth hs hx; ⟨t, ⟨⟨ht, hst⟩, hy⟩⟩⟩,
      fun s hs y hy ↦ let ⟨t, ht, hst, hx⟩ := h.back hs hy; ⟨t, ⟨⟨ht, hst⟩, hx⟩⟩⟩⟩

/-- Closure of `bfLeftPred` under `L`-functions in any model of `bfPairSentence L`. -/
theorem bfLeftPred_fun_mem [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L)
    {m : ℕ} (f : L.Functions m) (xs : Fin m → W)
    (hxs : ∀ i, Structure.RelMap (bfLeftPred L) ![xs i]) :
    Structure.RelMap (bfLeftPred L) ![Structure.funMap ((inlL L).onFunction f) xs] :=
  (realize_bfPairSentence_iff.mp hW).left_fun f xs hxs

/-- Closure of `bfRightPred` under `L`-functions in any model of `bfPairSentence L`. -/
theorem bfRightPred_fun_mem [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L)
    {m : ℕ} (f : L.Functions m) (ys : Fin m → W)
    (hys : ∀ i, Structure.RelMap (bfRightPred L) ![ys i]) :
    Structure.RelMap (bfRightPred L) ![Structure.funMap ((inrL L).onFunction f) ys] :=
  (realize_bfPairSentence_iff.mp hW).right_fun f ys hys

/-- Left `L`-substructure $P_1^{\mathbf{W}}$ of `(inlL L).reduct W` cut out by `bfLeftPred` in a
model `W` of `bfPairSentence L`. -/
@[expose] def bfLeftSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L) :
    @Substructure L W ((inlL L).reduct W) :=
  let _ : L.Structure W := (inlL L).reduct W
  { carrier := {w : W | Structure.RelMap (L := bfPairLanguage L) (bfLeftPred L) ![w]}
    fun_mem := fun {_} ↦ bfLeftPred_fun_mem hW }

/-- Right `L`-substructure $P_2^{\mathbf{W}}$ of `(inrL L).reduct W` cut out by `bfRightPred` in a
model `W` of `bfPairSentence L`. -/
@[expose] def bfRightSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L) :
    @Substructure L W ((inrL L).reduct W) :=
  let _ : L.Structure W := (inrL L).reduct W
  { carrier := {w : W | Structure.RelMap (L := bfPairLanguage L) (bfRightPred L) ![w]}
    fun_mem := fun {_} ↦ bfRightPred_fun_mem hW }

/-- Definitional unfolding of `bfLeftSub`. -/
theorem bfLeftSub_def [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L) :
    bfLeftSub hW =
      (let _ : L.Structure W := (inlL L).reduct W
       { carrier := {w : W | Structure.RelMap (L := bfPairLanguage L) (bfLeftPred L) ![w]}
         fun_mem := fun {_} ↦ bfLeftPred_fun_mem hW }) := rfl

/-- Definitional unfolding of `bfRightSub`. -/
theorem bfRightSub_def [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L) :
    bfRightSub hW =
      (let _ : L.Structure W := (inrL L).reduct W
       { carrier := {w : W | Structure.RelMap (L := bfPairLanguage L) (bfRightPred L) ![w]}
         fun_mem := fun {_} ↦ bfRightPred_fun_mem hW }) := rfl

/-- Underlying carrier set of `bfLeftSub hW`. -/
@[simp, grind =] theorem coe_bfLeftSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L) :
    ((bfLeftSub hW : @Substructure L W ((inlL L).reduct W)) : Set W) =
      {w : W | Structure.RelMap (L := bfPairLanguage L) (bfLeftPred L) ![w]} := rfl

/-- Underlying carrier set of `bfRightSub hW`. -/
@[simp, grind =] theorem coe_bfRightSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L) :
    ((bfRightSub hW : @Substructure L W ((inrL L).reduct W)) : Set W) =
      {w : W | Structure.RelMap (L := bfPairLanguage L) (bfRightPred L) ![w]} := rfl

/-- In any model `W` of `bfPairSentence L`, `bfLeftSub hW` is nonempty. -/
theorem nonempty_bfLeftSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L) :
    Nonempty (bfLeftSub hW) :=
  let ⟨x, hx⟩ := (realize_bfPairSentence_iff.mp hW).left_ne; ⟨⟨x, hx⟩⟩

/-- In any model `W` of `bfPairSentence L`, `bfRightSub hW` is nonempty. -/
theorem nonempty_bfRightSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L) :
    Nonempty (bfRightSub hW) :=
  let ⟨y, hy⟩ := (realize_bfPairSentence_iff.mp hW).right_ne; ⟨⟨y, hy⟩⟩

private noncomputable def slicePartialEquiv [Finite (Σ l, L.Functions l)]
    [Finite (Σ l, L.Relations l)] {W : Type w} [(bfPairLanguage L).Structure W]
    (hW : W ⊨ bfPairSentence L) {s : W} (hs : Structure.RelMap (bfIdxPred L) ![s]) :
    @PartialEquiv L (bfLeftSub hW) (bfRightSub hW)
      (@Substructure.inducedStructure L W ((inlL L).reduct W) (bfLeftSub hW))
      (@Substructure.inducedStructure L W ((inrL L).reduct W) (bfRightSub hW)) := by
  have h := realize_bfPairSentence_iff.mp hW
  let _ : L.Structure (bfLeftSub hW) :=
    @Substructure.inducedStructure L W ((inlL L).reduct W) (bfLeftSub hW)
  let _ : L.Structure (bfRightSub hW) :=
    @Substructure.inducedStructure L W ((inrL L).reduct W) (bfRightSub hW)
  let domS : L.Substructure (bfLeftSub hW) :=
    { carrier := {x | ∃ y : W, Structure.RelMap (bfGraphRel L) ![s, x.1, y]}
      fun_mem := fun {_} f xs hxs ↦ by
        choose ys hys using hxs; exact ⟨_, h.map_fun hs f (fun i ↦ (xs i).1) ys hys⟩ }
  let codS : L.Substructure (bfRightSub hW) :=
    { carrier := {y | ∃ x : W, Structure.RelMap (bfGraphRel L) ![s, x, y.1]}
      fun_mem := fun {_} f ys hys ↦ by
        choose xs hxs using hys; exact ⟨_, h.map_fun hs f xs (fun i ↦ (ys i).1) hxs⟩ }
  let toF : domS → codS := fun x ↦
    ⟨⟨x.2.choose, (h.typing hs x.2.choose_spec).2⟩, x.1.1, x.2.choose_spec⟩
  let invF : codS → domS := fun y ↦
    ⟨⟨y.2.choose, (h.typing hs y.2.choose_spec).1⟩, y.1.1, y.2.choose_spec⟩
  exact { dom := domS, cod := codS, toEquiv :=
    { toFun := toF, invFun := invF
      left_inv := fun x ↦ Subtype.ext (Subtype.ext
        (h.uniq_l hs (toF x).2.choose_spec x.2.choose_spec))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext
        (h.uniq_r hs (invF y).2.choose_spec y.2.choose_spec))
      map_fun' := fun {_} f xs ↦ Subtype.ext (Subtype.ext
        (h.uniq_r hs (Structure.funMap f xs).2.choose_spec
          (h.map_fun hs f (fun i ↦ (xs i).1.1) (fun i ↦ (toF (xs i)).1.1)
            (fun i ↦ (xs i).2.choose_spec))))
      map_rel' := fun {_} R xs ↦
        (h.map_rel hs R (fun i ↦ (xs i).1.1) (fun i ↦ (toF (xs i)).1.1)
          (fun i ↦ (xs i).2.choose_spec)).symm } }

private theorem slicePartialEquiv_le [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(bfPairLanguage L).Structure W] (hW : W ⊨ bfPairSentence L) {s t : W}
    (hs : Structure.RelMap (bfIdxPred L) ![s]) (ht : Structure.RelMap (bfIdxPred L) ![t])
    (hst : ∀ u v : W, Structure.RelMap (bfGraphRel L) ![s, u, v] →
      Structure.RelMap (bfGraphRel L) ![t, u, v]) :
    slicePartialEquiv hW hs ≤ slicePartialEquiv hW ht := by
  let _ : L.Structure (bfLeftSub hW) :=
    @Substructure.inducedStructure L W ((inlL L).reduct W) (bfLeftSub hW)
  let _ : L.Structure (bfRightSub hW) :=
    @Substructure.inducedStructure L W ((inrL L).reduct W) (bfRightSub hW)
  have hdom : (slicePartialEquiv hW hs).dom ≤ (slicePartialEquiv hW ht).dom :=
    fun x ⟨y', hy'⟩ ↦ ⟨y', hst x.1 y' hy'⟩
  refine PartialEquiv.le_iff.mpr ⟨hdom, fun y ⟨x', hx'⟩ ↦ ⟨x', hst x' y.1 hx'⟩, fun x ↦ ?_⟩
  exact Subtype.ext (Subtype.ext ((realize_bfPairSentence_iff.mp hW).uniq_r ht
    (hst _ _ x.2.choose_spec) (Substructure.inclusion hdom x).2.choose_spec))

/-- **Backward Decoding of `bfPairSentence`**: in any `(bfPairLanguage L)`-structure `W` satisfying
`bfPairSentence L` over a finite signature `L`, the extracted `L`-substructures `bfLeftSub hW` and
`bfRightSub hW` are potentially isomorphic (`TauCeti.PotentialIso`). -/
theorem potentialIso_bfLeftSub_bfRightSub [Finite (Σ l, L.Functions l)]
    [Finite (Σ l, L.Relations l)] {W : Type w} [(bfPairLanguage L).Structure W]
    (hW : W ⊨ bfPairSentence L) :
    @TauCeti.PotentialIso L (bfLeftSub hW) (bfRightSub hW)
      (@Substructure.inducedStructure L W ((inlL L).reduct W) (bfLeftSub hW))
      (@Substructure.inducedStructure L W ((inrL L).reduct W) (bfRightSub hW)) := by
  let _ : L.Structure (bfLeftSub hW) :=
    @Substructure.inducedStructure L W ((inlL L).reduct W) (bfLeftSub hW)
  let _ : L.Structure (bfRightSub hW) :=
    @Substructure.inducedStructure L W ((inrL L).reduct W) (bfRightSub hW)
  have h := realize_bfPairSentence_iff.mp hW
  refine TauCeti.potentialIso_def.mpr
    ⟨{g | ∃ (s : W) (hs : Structure.RelMap (bfIdxPred L) ![s]), g.1 ≤ slicePartialEquiv hW hs},
      ?_, ?_, ?_⟩
  · obtain ⟨s₀, hs₀⟩ := h.idx_ne
    exact ⟨⟨(slicePartialEquiv hW hs₀).domRestrict bot_le, Substructure.fg_bot⟩,
      s₀, hs₀, (slicePartialEquiv hW hs₀).domRestrict_le bot_le⟩
  · rintro g ⟨s, hs, hgs⟩ m
    obtain ⟨t, ht, hst, y, htxy⟩ := h.forth hs m.2
    let Ft := slicePartialEquiv hW ht
    have hgt : g.1 ≤ Ft := hgs.trans (slicePartialEquiv_le hW hs ht hst)
    have hA : Substructure.closure L {m} ⊔ g.1.dom ≤ Ft.dom :=
      sup_le (Substructure.closure_le.mpr (Set.singleton_subset_iff.mpr ⟨y, htxy⟩))
        (PartialEquiv.dom_le_dom hgt)
    exact ⟨⟨Ft.domRestrict hA, (Substructure.fg_closure_singleton m).sup g.2⟩,
      ⟨t, ht, Ft.domRestrict_le hA⟩,
      mem_of_le_of_mem le_sup_left (Substructure.subset_closure (Set.mem_singleton m)),
      PartialEquiv.le_domRestrict g.1 Ft le_sup_right hA hgt⟩
  · rintro g ⟨s, hs, hgs⟩ n
    obtain ⟨t, ht, hst, x, htxy⟩ := h.back hs n.2
    let Ft := slicePartialEquiv hW ht
    have hgt : g.1 ≤ Ft := hgs.trans (slicePartialEquiv_le hW hs ht hst)
    have hB : Substructure.closure L {n} ⊔ g.1.cod ≤ Ft.cod :=
      sup_le (Substructure.closure_le.mpr (Set.singleton_subset_iff.mpr ⟨x, htxy⟩))
        (PartialEquiv.cod_le_cod hgt)
    exact ⟨⟨Ft.codRestrict hB, (Ft.codRestrict hB).dom_fg_iff_cod_fg.mpr
        ((Substructure.fg_closure_singleton n).sup (g.1.dom_fg_iff_cod_fg.mp g.2))⟩,
      ⟨t, ht, Ft.codRestrict_le hB⟩,
      mem_of_le_of_mem le_sup_left (Substructure.subset_closure (Set.mem_singleton n)),
      PartialEquiv.le_codRestrict g.1 Ft le_sup_right hB hgt⟩

/-- In any countable model `W` of `bfPairSentence L` over a finite signature `L`, the extracted
`L`-substructures `bfLeftSub hW` and `bfRightSub hW` are `L`-isomorphic. -/
theorem nonempty_equiv_bfLeftSub_bfRightSub_of_countable [Finite (Σ l, L.Functions l)]
    [Finite (Σ l, L.Relations l)] {W : Type w} [(bfPairLanguage L).Structure W] [Countable W]
    (hW : W ⊨ bfPairSentence L) :
    Nonempty (@Language.Equiv L (bfLeftSub hW) (bfRightSub hW)
      (@Substructure.inducedStructure L W ((inlL L).reduct W) (bfLeftSub hW))
      (@Substructure.inducedStructure L W ((inrL L).reduct W) (bfRightSub hW))) := by
  let _ : L.Structure (bfLeftSub hW) :=
    @Substructure.inducedStructure L W ((inlL L).reduct W) (bfLeftSub hW)
  let _ : L.Structure (bfRightSub hW) :=
    @Substructure.inducedStructure L W ((inrL L).reduct W) (bfRightSub hW)
  have : Countable (bfLeftSub hW) := Subtype.countable
  have : Countable (bfRightSub hW) := Subtype.countable
  exact TauCeti.countable_potentialIso_iff_iso.mp (potentialIso_bfLeftSub_bfRightSub hW)

@[instance_reducible]
private noncomputable def bfPairModelStructure {M N : Type w} [L.Structure M] [L.Structure N]
    (m₀ : M) (n₀ : N) (S : Set (L.FGEquiv M N)) :
    (bfPairLanguage L).Structure ((M ⊕ N) ⊕ S) where
  funMap {_} F ws := match F with
    | .inl f => .inl (.inl (Structure.funMap f (evalLeft m₀ ∘ ws)))
    | .inr f => .inl (.inr (Structure.funMap f (evalRight n₀ ∘ ws)))
  RelMap {_} R ws := match R with
    | .inl (.inl r) => (∀ i, ∃ m : M, ws i = .inl (.inl m)) ∧ Structure.RelMap r (evalLeft m₀ ∘ ws)
    | .inl (.inr r) => (∀ i, ∃ n : N, ws i = .inl (.inr n)) ∧ Structure.RelMap r (evalRight n₀ ∘ ws)
    | .inr .leftPred => ∃ m : M, ws 0 = .inl (.inl m)
    | .inr .rightPred => ∃ n : N, ws 0 = .inl (.inr n)
    | .inr .idxPred => ∃ s : S, ws 0 = .inr s
    | .inr .graphRel =>
      ∃ (s : S) (m : M) (hm : m ∈ s.1.1.dom) (n : N),
        ws 0 = .inr s ∧ ws 1 = .inl (.inl m) ∧ ws 2 = .inl (.inr n) ∧
          (s.1.1.toEquiv ⟨m, hm⟩ : N) = n

private theorem bfPairModel_unpack {M N : Type w} [L.Structure M] [L.Structure N]
    (m₀ : M) (n₀ : N) {S : Set (L.FGEquiv M N)} (s : S) {m : ℕ}
    {xs ys : Fin m → (M ⊕ N) ⊕ S}
    (hxy : ∀ i, @Structure.RelMap (bfPairLanguage L) ((M ⊕ N) ⊕ S) (bfPairModelStructure m₀ n₀ S)
      3 (bfGraphRel L) ![.inr s, xs i, ys i]) :
    ∃ dxs : Fin m → s.1.1.dom,
      (∀ i, xs i = .inl (.inl (dxs i).1)) ∧
      (∀ i, ys i = .inl (.inr (s.1.1.toEquiv (dxs i)).1)) ∧
      evalLeft m₀ ∘ xs = (fun i ↦ (dxs i).1) ∧
      evalRight n₀ ∘ ys = (fun i ↦ (s.1.1.toEquiv (dxs i)).1) := by
  choose s' ms hms ns hss hxs hys heqs using hxy
  have hs_eq : ∀ i, s' i = s := fun i ↦ Sum.inr.inj (hss i).symm
  have hdom_i : ∀ i, ms i ∈ s.1.1.dom := fun i ↦ hs_eq i ▸ hms i
  have heq_i : ∀ i, (s.1.1.toEquiv ⟨ms i, hdom_i i⟩ : N) = ns i := fun i ↦ by
    cases hs_eq i; exact heqs i
  have hxs' : ∀ i, xs i = .inl (.inl (ms i)) := hxs
  have hys' : ∀ i, ys i = .inl (.inr (s.1.1.toEquiv ⟨ms i, hdom_i i⟩).1) := fun i ↦
    (hys i).trans (congrArg (Sum.inl ∘ Sum.inr) (heq_i i).symm)
  exact ⟨fun i ↦ ⟨ms i, hdom_i i⟩, hxs', hys',
    funext fun i ↦ by rw [Function.comp_apply, hxs' i]; rfl,
    funext fun i ↦ by rw [Function.comp_apply, hys' i]; rfl⟩

private theorem bfPairSpec_model {M N : Type w} [L.Structure M] [L.Structure N]
    (m₀ : M) (n₀ : N) {S : Set (L.FGEquiv M N)} (hS0 : S.Nonempty)
    (hforth : ∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.1.dom ∧ f ≤ g)
    (hback : ∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.1.cod ∧ f ≤ g) :
    @BfPairSpec L ((M ⊕ N) ⊕ S) (bfPairModelStructure m₀ n₀ S) := by
  let _ : (bfPairLanguage L).Structure ((M ⊕ N) ⊕ S) := bfPairModelStructure m₀ n₀ S
  obtain ⟨f₀, hf₀⟩ := hS0
  refine ⟨⟨.inl (.inl m₀), m₀, rfl⟩, fun _ _ _ ↦ ⟨_, rfl⟩, ⟨.inl (.inr n₀), n₀, rfl⟩,
    fun _ _ _ ↦ ⟨_, rfl⟩, ⟨.inr ⟨f₀, hf₀⟩, ⟨f₀, hf₀⟩, rfl⟩,
    fun _ ⟨_, m, _, n, _, h1, h2, _⟩ ↦ ⟨⟨m, h1⟩, ⟨n, h2⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ _ _ _ ⟨s₁, m₁, _, _, hs₁, hx₁, rfl, heq₁⟩ ⟨s₂, m₂, _, _, hs₂, hx₂, rfl, heq₂⟩
    obtain rfl : s₁ = s₂ := Sum.inr.inj (hs₁.symm.trans hs₂)
    obtain rfl : m₁ = m₂ := Sum.inl.inj (Sum.inl.inj (hx₁.symm.trans hx₂))
    exact congrArg (Sum.inl ∘ Sum.inr) (heq₁.symm.trans heq₂)
  · rintro _ _ _ _ _ ⟨s₁, _, _, n₁, hs₁, rfl, hy₁, heq₁⟩ ⟨s₂, _, _, n₂, hs₂, rfl, hy₂, heq₂⟩
    obtain rfl : s₁ = s₂ := Sum.inr.inj (hs₁.symm.trans hs₂)
    obtain rfl : n₁ = n₂ := Sum.inr.inj (Sum.inl.inj (hy₁.symm.trans hy₂))
    exact congrArg (Sum.inl ∘ Sum.inl)
      (congrArg Subtype.val (s₁.1.1.toEquiv.injective (Subtype.ext (heq₁.trans heq₂.symm))))
  · rintro _ ⟨s, rfl⟩ m f xs ys hxy
    obtain ⟨dxs, _, _, hx_ev, hy_ev⟩ := bfPairModel_unpack m₀ n₀ s hxy
    have hdom_f : Structure.funMap f (fun i ↦ (dxs i).1) ∈ s.1.1.dom :=
      (s.1.1.dom.subtype.map_fun f dxs) ▸ (Structure.funMap f dxs).2
    refine ⟨s, Structure.funMap f (fun i ↦ (dxs i).1), hdom_f,
      Structure.funMap f (fun i ↦ (s.1.1.toEquiv (dxs i)).1), rfl, ?_, ?_, ?_⟩
    · simp only [inlL, Structure.funMap]; rw [hx_ev]; rfl
    · simp only [inrL, Structure.funMap]; rw [hy_ev]; rfl
    · rw [show (⟨_, hdom_f⟩ : s.1.1.dom) = Structure.funMap f dxs from
          Subtype.ext (s.1.1.dom.subtype.map_fun f dxs).symm, s.1.1.toEquiv.map_fun]
      exact s.1.1.cod.subtype.map_fun f (s.1.1.toEquiv ∘ dxs)
  · rintro _ ⟨s, rfl⟩ m R xs ys hxy
    obtain ⟨dxs, hxs, hys, hx_ev, hy_ev⟩ := bfPairModel_unpack m₀ n₀ s hxy
    change ((∀ i, ∃ a, xs i = .inl (.inl a)) ∧ Structure.RelMap R (evalLeft m₀ ∘ xs)) ↔
      ((∀ i, ∃ b, ys i = .inl (.inr b)) ∧ Structure.RelMap R (evalRight n₀ ∘ ys))
    rw [hx_ev, hy_ev, and_iff_right (fun i ↦ ⟨_, hxs i⟩), and_iff_right (fun i ↦ ⟨_, hys i⟩)]
    exact (s.1.1.dom.subtype.map_rel R dxs).symm.trans
      ((s.1.1.toEquiv.map_rel R dxs).symm.trans (s.1.1.cod.subtype.map_rel R (s.1.1.toEquiv ∘ dxs)))
  · rintro _ _ ⟨s, rfl⟩ ⟨m, rfl⟩
    obtain ⟨g, hgS, hm_dom, hsg⟩ := hforth s.1 s.2 m
    refine ⟨.inr ⟨g, hgS⟩, ⟨⟨g, hgS⟩, rfl⟩, ?_, .inl (.inr (g.1.toEquiv ⟨m, hm_dom⟩).1),
      ⟨g, hgS⟩, m, hm_dom, _, rfl, rfl, rfl, rfl⟩
    rintro _ _ ⟨s', m', hm', _, hs', rfl, rfl, rfl⟩
    obtain rfl : s' = s := Sum.inr.inj hs'.symm
    exact ⟨⟨g, hgS⟩, m', PartialEquiv.dom_le_dom hsg hm', _, rfl, rfl, rfl,
      PartialEquiv.toEquiv_apply_of_le hsg hm'⟩
  · rintro _ _ ⟨s, rfl⟩ ⟨n, rfl⟩
    obtain ⟨g, hgS, hn_cod, hsg⟩ := hback s.1 s.2 n
    let m := g.1.toEquiv.symm ⟨n, hn_cod⟩
    refine ⟨.inr ⟨g, hgS⟩, ⟨⟨g, hgS⟩, rfl⟩, ?_, .inl (.inl m.1),
      ⟨g, hgS⟩, m.1, m.2, n, rfl, rfl, rfl,
      congrArg Subtype.val (g.1.toEquiv.apply_symm_apply ⟨n, hn_cod⟩)⟩
    rintro _ _ ⟨s', m', hm', _, hs', rfl, rfl, rfl⟩
    obtain rfl : s' = s := Sum.inr.inj hs'.symm
    exact ⟨⟨g, hgS⟩, m', PartialEquiv.dom_le_dom hsg hm', _, rfl, rfl, rfl,
      PartialEquiv.toEquiv_apply_of_le hsg hm'⟩

/-- **Forward Model Construction for `bfPairSentence`**: given nonempty potentially isomorphic
`L`-structures `M, N : Type w` over a finite signature `L`, there exists a nonempty
`(bfPairLanguage L)`-structure `W : Type w` satisfying `bfPairSentence L` whose extracted
`L`-substructures `bfLeftSub` and `bfRightSub` are `L`-isomorphic to `M` and `N`. -/
theorem exists_bfPairSentence_model_of_potentialIso [Finite (Σ l, L.Functions l)]
    [Finite (Σ l, L.Relations l)] {M N : Type w} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] (hpot : TauCeti.PotentialIso (L := L) M N) :
    ∃ (W : Type w) (instW : (bfPairLanguage L).Structure W)
      (hW : @Sentence.Realize (bfPairLanguage L) W instW (bfPairSentence L)),
      Nonempty W ∧
      Nonempty (@Language.Equiv L M (@bfLeftSub L _ _ W instW hW) _
        (@Substructure.inducedStructure L W (@LHom.reduct L (bfPairLanguage L) (inlL L) W instW)
          (@bfLeftSub L _ _ W instW hW))) ∧
      Nonempty (@Language.Equiv L N (@bfRightSub L _ _ W instW hW) _
        (@Substructure.inducedStructure L W (@LHom.reduct L (bfPairLanguage L) (inrL L) W instW)
          (@bfRightSub L _ _ W instW hW))) := by
  obtain ⟨m₀⟩ := ‹Nonempty M›; obtain ⟨n₀⟩ := ‹Nonempty N›
  obtain ⟨S, hS0, hforth, hback⟩ := TauCeti.potentialIso_def.mp hpot
  let W : Type w := (M ⊕ N) ⊕ S
  let instW : (bfPairLanguage L).Structure W := bfPairModelStructure m₀ n₀ S
  let _ : (bfPairLanguage L).Structure W := instW
  have hW : W ⊨ bfPairSentence L :=
    realize_bfPairSentence_iff.mpr (bfPairSpec_model m₀ n₀ hS0 hforth hback)
  exact ⟨W, instW, hW, ⟨.inl (.inl m₀)⟩,
    ⟨injSubEquiv (inlL L) (Sum.inl ∘ Sum.inl) (Sum.inl_injective.comp Sum.inl_injective)
      (bfLeftSub hW) (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
      (fun _ xs ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ⟨xs i, rfl⟩, h⟩⟩)⟩,
    ⟨injSubEquiv (inrL L) (Sum.inl ∘ Sum.inr) (Sum.inl_injective.comp Sum.inr_injective)
      (bfRightSub hW) (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
      (fun _ ys ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ⟨ys i, rfl⟩, h⟩⟩)⟩⟩

end BfPairCoding

/-! ### 3. Non-Vacuity and Non-Tautology Witnesses on Nontrivial Carriers -/

/-- Over `pemptyLanguage.{u, v}`, there exist a `[Nontrivial]` model satisfying
`bfPairSentence pemptyLanguage.{u, v}` and a `[Nontrivial]` structure refuting
`bfPairSentence pemptyLanguage.{u, v}`. -/
theorem exists_nontrivial_bfPairSentence_and_not :
    (∃ (W : Type w) (instW : (bfPairLanguage pemptyLanguage.{u, v}).Structure W),
      Nontrivial W ∧ @Sentence.Realize _ W instW (bfPairSentence pemptyLanguage.{u, v})) ∧
    (∃ (W : Type w) (instW : (bfPairLanguage pemptyLanguage.{u, v}).Structure W),
      Nontrivial W ∧ ¬ @Sentence.Realize _ W instW (bfPairSentence pemptyLanguage.{u, v})) := by
  let B : Type w := ULift.{w} Bool
  let _ : pemptyLanguage.{u, v}.Structure B := pemptyStructure B
  have hntB : Nontrivial B :=
    ⟨ULift.up false, ULift.up true, fun h ↦ Bool.false_ne_true (ULift.up.inj h)⟩
  constructor
  · have hpot : TauCeti.PotentialIso (L := pemptyLanguage.{u, v}) B B :=
      (Language.Equiv.refl (L := pemptyLanguage.{u, v}) (M := B)).potentialIso
    obtain ⟨W, instW, hW, -, ⟨eL⟩, -⟩ := exists_bfPairSentence_model_of_potentialIso hpot
    have hntSub : Nontrivial (@bfLeftSub pemptyLanguage.{u, v} _ _ W instW hW) :=
      eL.toEquiv.symm.nontrivial
    have hntW : Nontrivial W :=
      let ⟨x, y, hxy⟩ := hntSub
      ⟨x.1, y.1, fun h ↦ hxy (Subtype.ext h)⟩
    exact ⟨W, instW, hntW, hW⟩
  · let instTriv : (bfPairLanguage pemptyLanguage.{u, v}).Structure B :=
      { funMap := fun {_} F _ ↦ F.casesOn PEmpty.elim PEmpty.elim
        RelMap := fun {_} _ _ ↦ False }
    refine ⟨B, instTriv, hntB, fun hB ↦ ?_⟩
    let _ : (bfPairLanguage pemptyLanguage.{u, v}).Structure B := instTriv
    obtain ⟨⟨_, hx⟩⟩ := nonempty_bfLeftSub hB
    exact hx

end FirstOrder.Language
