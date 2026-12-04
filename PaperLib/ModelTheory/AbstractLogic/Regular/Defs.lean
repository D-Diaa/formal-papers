module

public import PaperLib.ModelTheory.AbstractLogic.Defs
public import PaperLib.ModelTheory.Semantics.Locality

/-!
# Unary-Predicate Expansions and Closure `Prop`-Classes on Abstract Logics

Unary-predicate and single-constant signature expansions and semantic sentence-level closure
`Prop`-classes on `FirstOrder.Language.AbstractLogic`, following Lindström, Barwise, and
Ebbinghaus–Flum–Thomas over single-sorted signatures (`FirstOrder.Language`) and structures.

## Main declarations

- `FirstOrder.Language.unaryPredLanguage`, `FirstOrder.Language.withUnaryPred`,
  `FirstOrder.Language.lhomWithUnaryPred`, `FirstOrder.Language.unaryPredStructure`,
  `FirstOrder.Language.withUnaryPredStructure`, `FirstOrder.Language.unaryPredSymbol`,
  `FirstOrder.Language.withUnaryPredSymbol`, `FirstOrder.Language.lhomFromUnaryPred`,
  `FirstOrder.Language.lhomFromWithUnaryPred`,
  `FirstOrder.Language.reduct_lhomFromWithUnaryPred`, `FirstOrder.Language.singleConstExpansion`
- `FirstOrder.Language.AbstractLogic.IsNegationClosed`,
  `FirstOrder.Language.AbstractLogic.IsConjunctionClosed`,
  `FirstOrder.Language.AbstractLogic.IsDisjunctionClosed`,
  `FirstOrder.Language.AbstractLogic.HasTopSentence`,
  `FirstOrder.Language.AbstractLogic.IsBooleanClosed`,
  `FirstOrder.Language.AbstractLogic.IsExistentiallyClosed`,
  `FirstOrder.Language.AbstractLogic.IsUniversallyClosed`,
  `FirstOrder.Language.AbstractLogic.HasFiniteOccurrence`,
  `FirstOrder.Language.AbstractLogic.HasRelativization`,
  `FirstOrder.Language.AbstractLogic.HasRelativization.exists_relativize_along`,
  `FirstOrder.Language.AbstractLogic.IsRegular`
-/

@[expose] public section

open Cardinal FirstOrder

namespace FirstOrder.Language

universe u v w s

/-! ### 1. Unary-Predicate and Single-Constant Signature Expansions -/

/-- Universe-polymorphic signature $\mathcal{L}_{\mathrm{pred}}$ with no function symbols, a single
unary relation symbol `PUnit.unit`, and no relation symbols of arity `n ≠ 1`. -/
def unaryPredLanguage.{u', v'} : Language.{u', v'} where
  Functions _ := PEmpty
  Relations | 1 => PUnit | 0 => PEmpty | _ + 2 => PEmpty
deriving Language.IsRelational

/-- Function symbols of `unaryPredLanguage` are empty in every arity. -/
@[simp, grind =] theorem unaryPredLanguage_functions (n : ℕ) :
    unaryPredLanguage.{u, v}.Functions n = PEmpty.{u + 1} := rfl

/-- Nullary relation symbols of `unaryPredLanguage` are empty. -/
@[simp, grind =] theorem unaryPredLanguage_relations_zero :
    unaryPredLanguage.{u, v}.Relations 0 = PEmpty.{v + 1} := rfl

/-- Unary relation symbols of `unaryPredLanguage` form a singleton `PUnit`. -/
@[simp, grind =] theorem unaryPredLanguage_relations_one :
    unaryPredLanguage.{u, v}.Relations 1 = PUnit.{v + 1} := rfl

/-- Relation symbols of `unaryPredLanguage` of arity `n + 2` are empty. -/
@[simp, grind =] theorem unaryPredLanguage_relations_add_two (n : ℕ) :
    unaryPredLanguage.{u, v}.Relations (n + 2) = PEmpty.{v + 1} := rfl

/-- The cardinality of `unaryPredLanguage.{u, v}` is `1`. -/
@[simp] theorem card_unaryPredLanguage : unaryPredLanguage.{u, v}.card = 1 := by
  rw [Language.card_eq_card_functions_add_card_relations]
  have hf : (Cardinal.sum fun l ↦ Cardinal.lift.{v} #(unaryPredLanguage.{u, v}.Functions l)) = 0 :=
    by simp [unaryPredLanguage]
  rw [hf, zero_add, Cardinal.sum_nat_eq_add_sum_succ, Cardinal.sum_nat_eq_add_sum_succ]
  simp [unaryPredLanguage]

/-- `unaryPredLanguage` has finitely many function symbols across all arities. -/
instance instFiniteSigmaFunctionsUnaryPredLanguage :
    Finite (Σ n, unaryPredLanguage.{u, v}.Functions n) :=
  @Finite.of_injective _ PEmpty.{u + 1} (Finite.of_fintype _) (fun s ↦ s.2) fun ⟨_, f⟩ _ _ ↦ f.elim

/-- `unaryPredLanguage` has finitely many relation symbols across all arities. -/
instance instFiniteSigmaRelationsUnaryPredLanguage :
    Finite (Σ n, unaryPredLanguage.{u, v}.Relations n) := by
  refine Finite.of_surjective
    (fun _ : Unit ↦ (⟨1, PUnit.unit⟩ : Σ n, unaryPredLanguage.{u, v}.Relations n)) ?_
  rintro ⟨_ | _ | n, r⟩ <;> [exact r.elim; (cases r; exact ⟨(), rfl⟩); exact r.elim]

/-- `unaryPredLanguage` has countably many function symbols across all arities. -/
instance instCountableSigmaFunctionsUnaryPredLanguage :
    Countable (Σ n, unaryPredLanguage.{u, v}.Functions n) := Finite.to_countable

/-- `unaryPredLanguage` has countably many relation symbols across all arities. -/
instance instCountableSigmaRelationsUnaryPredLanguage :
    Countable (Σ n, unaryPredLanguage.{u, v}.Relations n) := Finite.to_countable

/-- Unary-predicate expansion $\mathcal{L}[P] = \mathcal{L} \sqcup \mathcal{L}_{\mathrm{pred}}$. -/
def withUnaryPred (L : Language.{u, v}) : Language.{u, v} := L.sum unaryPredLanguage.{u, v}

/-- Definitional unfolding of `withUnaryPred`. -/
theorem withUnaryPred_def (L : Language.{u, v}) :
    withUnaryPred L = L.sum unaryPredLanguage.{u, v} := rfl

/-- Canonical left inclusion $\iota_{\mathcal{L}} : \mathcal{L} \to \mathcal{L}[P]$. -/
def lhomWithUnaryPred (L : Language.{u, v}) : L →ᴸ withUnaryPred L := LHom.sumInl

/-- Definitional unfolding of `lhomWithUnaryPred`. -/
theorem lhomWithUnaryPred_def (L : Language.{u, v}) :
    lhomWithUnaryPred L = (LHom.sumInl : L →ᴸ L.sum unaryPredLanguage.{u, v}) := rfl

/-- Action of `lhomWithUnaryPred L` on function symbols. -/
@[simp, grind =] theorem lhomWithUnaryPred_onFunction {L : Language.{u, v}} {n : ℕ}
    (f : L.Functions n) : (lhomWithUnaryPred L).onFunction f = Sum.inl f := rfl

/-- Action of `lhomWithUnaryPred L` on relation symbols. -/
@[simp, grind =] theorem lhomWithUnaryPred_onRelation {L : Language.{u, v}} {n : ℕ}
    (R : L.Relations n) : (lhomWithUnaryPred L).onRelation R = Sum.inl R := rfl

/-- The canonical inclusion `lhomWithUnaryPred L` is symbol-wise injective. -/
theorem lhomWithUnaryPred_injective (L : Language.{u, v}) :
    (lhomWithUnaryPred L).Injective := LHom.sumInl_injective

/-- `withUnaryPred L` is relational whenever `L` is relational. -/
instance instIsRelationalWithUnaryPred {L : Language.{u, v}} [L.IsRelational] :
    (withUnaryPred L).IsRelational := isRelational_sum (L := L) (L' := unaryPredLanguage.{u, v})

/-- `withUnaryPred L` has finitely many function symbols whenever `L` does. -/
instance instFiniteSigmaFunctionsWithUnaryPred {L : Language.{u, v}}
    [Finite (Σ n, L.Functions n)] : Finite (Σ n, (withUnaryPred L).Functions n) :=
  Finite.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

/-- `withUnaryPred L` has finitely many relation symbols whenever `L` does. -/
instance instFiniteSigmaRelationsWithUnaryPred {L : Language.{u, v}}
    [Finite (Σ n, L.Relations n)] : Finite (Σ n, (withUnaryPred L).Relations n) :=
  Finite.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

/-- `withUnaryPred L` has countably many function symbols whenever `L` does. -/
instance instCountableSigmaFunctionsWithUnaryPred {L : Language.{u, v}}
    [Countable (Σ n, L.Functions n)] : Countable (Σ n, (withUnaryPred L).Functions n) :=
  Countable.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

/-- `withUnaryPred L` has countably many relation symbols whenever `L` does. -/
instance instCountableSigmaRelationsWithUnaryPred {L : Language.{u, v}}
    [Countable (Σ n, L.Relations n)] : Countable (Σ n, (withUnaryPred L).Relations n) :=
  Countable.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

/-- Canonical `unaryPredLanguage`-structure on `M` interpreting the unary relation symbol as `S`. -/
@[instance_reducible]
def unaryPredStructure.{u', v', w''} (M : Type w'') (S : Set M) :
    unaryPredLanguage.{u', v'}.Structure M where
  funMap f := f.elim
  RelMap {n} r x := match n, r with | 1, PUnit.unit => x 0 ∈ S | 0, r => r.elim | _ + 2, r => r.elim

/-- Interpretation of the unary relation symbol in `unaryPredStructure M S`. -/
@[simp] theorem unaryPredStructure_relMap (M : Type w) (S : Set M) (x : Fin 1 → M) :
    @Structure.RelMap unaryPredLanguage.{u, v} M (unaryPredStructure M S) 1 PUnit.unit x ↔
      x 0 ∈ S := Iff.rfl

/-- Canonical `(withUnaryPred L)`-expansion `(M, S)` of `M` interpreting the fresh unary predicate
symbol as `S : Set M`. -/
@[instance_reducible]
def withUnaryPredStructure.{u', v', w''} {L : Language.{u', v'}} (M : Type w'') [L.Structure M]
    (S : Set M) : (withUnaryPred L).Structure M :=
  @sumStructure L unaryPredLanguage.{u', v'} M _ (unaryPredStructure M S)

/-- Definitional unfolding of `withUnaryPredStructure`. -/
theorem withUnaryPredStructure_def {L : Language.{u, v}} (M : Type w) [L.Structure M] (S : Set M) :
    withUnaryPredStructure M S =
      @sumStructure L unaryPredLanguage.{u, v} M _ (unaryPredStructure M S) := rfl

/-- `withUnaryPredStructure M S` expands `M` along `lhomWithUnaryPred L`. -/
instance instIsExpansionOnWithUnaryPredStructure {L : Language.{u, v}} (M : Type w)
    [L.Structure M] (S : Set M) :
    @LHom.IsExpansionOn L (withUnaryPred L) (lhomWithUnaryPred L) M _
      (withUnaryPredStructure M S) :=
  let : unaryPredLanguage.{u, v}.Structure M := unaryPredStructure M S
  LHom.sumInl_isExpansionOn M

/-- The unique unary relation symbol of `unaryPredLanguage`. -/
abbrev unaryPredSymbol.{u', v'} : unaryPredLanguage.{u', v'}.Relations 1 := PUnit.unit

/-- The adjoined unary relation symbol of `withUnaryPred L`. -/
abbrev withUnaryPredSymbol (L : Language.{u, v}) : (withUnaryPred L).Relations 1 :=
  Sum.inr unaryPredSymbol.{u, v}

/-- Interpretation of base function symbols in `withUnaryPredStructure M S`. -/
@[simp] theorem withUnaryPredStructure_funMap_inl {L : Language.{u, v}} (M : Type w)
    [L.Structure M] (S : Set M) {n : ℕ} (f : L.Functions n) (x : Fin n → M) :
    @Structure.funMap (withUnaryPred L) M (withUnaryPredStructure M S) n (Sum.inl f) x =
      Structure.funMap f x := rfl

/-- Interpretation of base relation symbols in `withUnaryPredStructure M S`. -/
@[simp] theorem withUnaryPredStructure_relMap_inl {L : Language.{u, v}} (M : Type w)
    [L.Structure M] (S : Set M) {n : ℕ} (R : L.Relations n) (x : Fin n → M) :
    @Structure.RelMap (withUnaryPred L) M (withUnaryPredStructure M S) n (Sum.inl R) x ↔
      Structure.RelMap R x := Iff.rfl

/-- Interpretation of the fresh unary relation symbol in `withUnaryPredStructure M S`. -/
@[simp] theorem withUnaryPredStructure_relMap_inr {L : Language.{u, v}} (M : Type w)
    [L.Structure M] (S : Set M) (x : Fin 1 → M) :
    @Structure.RelMap (withUnaryPred L) M (withUnaryPredStructure M S) 1
      (withUnaryPredSymbol L) x ↔ x 0 ∈ S := Iff.rfl

/-- Signature homomorphism `unaryPredLanguage →ᴸ L'` sending `unaryPredSymbol` to `P`. -/
def lhomFromUnaryPred {L' : Language.{u, v}} (P : L'.Relations 1) :
    unaryPredLanguage.{u, v} →ᴸ L' where
  onFunction {_} f := f.elim
  onRelation {n} r := match n, r with | 1, PUnit.unit => P | 0, r => r.elim | _ + 2, r => r.elim

/-- Universal signature homomorphism out of `withUnaryPred L` extending `g : L →ᴸ L'` by sending
the fresh unary relation symbol to `P : L'.Relations 1`. -/
def lhomFromWithUnaryPred {L L' : Language.{u, v}} (g : L →ᴸ L') (P : L'.Relations 1) :
    withUnaryPred L →ᴸ L' := g.sumElim (lhomFromUnaryPred P)

/-- Definitional unfolding of `lhomFromWithUnaryPred`. -/
theorem lhomFromWithUnaryPred_def {L L' : Language.{u, v}} (g : L →ᴸ L') (P : L'.Relations 1) :
    lhomFromWithUnaryPred g P = g.sumElim (lhomFromUnaryPred P) := rfl

/-- Restricting `lhomFromWithUnaryPred g P` along `lhomWithUnaryPred L` recovers `g`. -/
@[simp, grind =] theorem lhomFromWithUnaryPred_comp_lhomWithUnaryPred {L L' : Language.{u, v}}
    (g : L →ᴸ L') (P : L'.Relations 1) :
    (lhomFromWithUnaryPred g P).comp (lhomWithUnaryPred L) = g := LHom.sumElim_comp_inl _ _

/-- Action of `lhomFromWithUnaryPred g P` on base function symbols. -/
@[simp, grind =] theorem lhomFromWithUnaryPred_onFunction_inl {L L' : Language.{u, v}}
    (g : L →ᴸ L') (P : L'.Relations 1) {n : ℕ} (f : L.Functions n) :
    (lhomFromWithUnaryPred g P).onFunction (Sum.inl f) = g.onFunction f := rfl

/-- Action of `lhomFromWithUnaryPred g P` on base relation symbols. -/
@[simp, grind =] theorem lhomFromWithUnaryPred_onRelation_inl {L L' : Language.{u, v}}
    (g : L →ᴸ L') (P : L'.Relations 1) {n : ℕ} (R : L.Relations n) :
    (lhomFromWithUnaryPred g P).onRelation (Sum.inl R) = g.onRelation R := rfl

/-- Action of `lhomFromWithUnaryPred g P` on the fresh unary relation symbol. -/
@[simp, grind =] theorem lhomFromWithUnaryPred_onRelation_inr {L L' : Language.{u, v}}
    (g : L →ᴸ L') (P : L'.Relations 1) :
    (lhomFromWithUnaryPred g P).onRelation (withUnaryPredSymbol L) = P := rfl

/-- Taking the reduct of any `L'`-structure `W` along `lhomFromWithUnaryPred g P` yields the
canonical `withUnaryPred L`-expansion of `g.reduct W` by `{w : W | RelMap P ![w]}`. -/
theorem reduct_lhomFromWithUnaryPred {L L' : Language.{u, v}} (g : L →ᴸ L')
    (P : L'.Relations 1) (W : Type w) [L'.Structure W] :
    (lhomFromWithUnaryPred g P).reduct W =
      @withUnaryPredStructure L W (g.reduct W) {w : W | Structure.RelMap (L := L') P ![w]} := by
  refine Structure.ext (funext fun n ↦ funext fun f ↦ funext fun x ↦ ?_)
    (funext fun n ↦ funext fun r ↦ funext fun x ↦ propext ?_)
  · cases f with | inl _ => rfl | inr f => exact f.elim
  · cases r with
    | inl _ => rfl
    | inr R =>
      rcases n with _ | _ | n <;> [exact R.elim; skip; exact R.elim]
      cases R
      change Structure.RelMap (L := L') P x ↔ x 0 ∈ {w : W | Structure.RelMap (L := L') P ![w]}
      have hx : x = ![x 0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      rw [Set.mem_ofPred_eq, ← hx]

/-- Canonical `(L[[Unit]])`-expansion `(M, a)` of `M` interpreting `L.con ()` as `a : M`. -/
@[instance_reducible]
def singleConstExpansion.{u', v', w''} {L : Language.{u', v'}} (M : Type w'') [L.Structure M]
    (a : M) : (L[[Unit]] : Language.{u', v'}).Structure M :=
  @withConstantsStructure L M _ Unit (constantsOn.structure fun _ ↦ a)

/-- Definitional unfolding of `singleConstExpansion`. -/
theorem singleConstExpansion_def {L : Language.{u, v}} (M : Type w) [L.Structure M] (a : M) :
    singleConstExpansion M a =
      @withConstantsStructure L M _ Unit (constantsOn.structure fun _ ↦ a) := rfl

/-- `singleConstExpansion M a` expands `M` along `L.lhomWithConstants Unit`. -/
instance instIsExpansionOnSingleConstExpansion {L : Language.{u, v}} (M : Type w)
    [L.Structure M] (a : M) :
    @LHom.IsExpansionOn L (L[[Unit]]) (L.lhomWithConstants Unit) M _ (singleConstExpansion M a) :=
  let : (constantsOn Unit).Structure M := constantsOn.structure fun _ ↦ a
  L.withConstants_expansion Unit

/-- The fresh constant symbol in `singleConstExpansion M a` evaluates to `a`. -/
@[simp] theorem singleConstExpansion_funMap_inr {L : Language.{u, v}} (M : Type w)
    [L.Structure M] (a : M) (c : Unit) (x : Fin 0 → M) :
    @Structure.funMap (L[[Unit]]) M (singleConstExpansion M a) 0 (Sum.inr c) x = a := rfl

/-! ### 2. Syntactic Closure `Prop`-Classes on `AbstractLogic` -/

namespace AbstractLogic

/-- Semantic negation closure of an abstract logic `ℒ`. -/
class IsNegationClosed (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Existence of a semantic negation sentence over every signature. -/
  exists_neg : ∀ {L : Language.{u, v}} (φ : ℒ.Sentence L),
    ∃ ψ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M], ℒ.Realize M ψ ↔ ¬ ℒ.Realize M φ

/-- Semantic binary-conjunction closure of an abstract logic `ℒ`. -/
class IsConjunctionClosed (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Existence of a semantic conjunction sentence over every signature. -/
  exists_conj : ∀ {L : Language.{u, v}} (φ₁ φ₂ : ℒ.Sentence L),
    ∃ χ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
      ℒ.Realize M χ ↔ (ℒ.Realize M φ₁ ∧ ℒ.Realize M φ₂)

/-- Semantic binary-disjunction closure of an abstract logic `ℒ`. -/
class IsDisjunctionClosed (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Existence of a semantic disjunction sentence over every signature. -/
  exists_disj : ∀ {L : Language.{u, v}} (φ₁ φ₂ : ℒ.Sentence L),
    ∃ χ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
      ℒ.Realize M χ ↔ (ℒ.Realize M φ₁ ∨ ℒ.Realize M φ₂)

/-- Existence of a universally true sentence $\top_{\mathcal{L}}$ over every signature `L`. -/
class HasTopSentence (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Existence of a verum sentence realized in every `L`-structure in `Type w`. -/
  exists_top : ∀ (L : Language.{u, v}),
    ∃ τ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M], ℒ.Realize M τ

/-- Boolean closure of an abstract logic `ℒ`: negation, conjunction, and verum sentences. -/
class IsBooleanClosed (ℒ : AbstractLogic.{u, v, w, s}) : Prop extends
  IsNegationClosed ℒ, IsConjunctionClosed ℒ, HasTopSentence ℒ

/-- Existential quantification closure of an abstract logic `ℒ` via `L[[Unit]]`. -/
class IsExistentiallyClosed (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Existence of a sentence quantifying existentially over a single fresh constant symbol. -/
  exists_ex : ∀ {L : Language.{u, v}} (φ : ℒ.Sentence (L[[Unit]])),
    ∃ ψ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
      ℒ.Realize M ψ ↔ ∃ a : M, @AbstractLogic.Realize ℒ (L[[Unit]]) M (singleConstExpansion M a) φ

/-- Universal quantification closure of an abstract logic `ℒ` via `L[[Unit]]`. -/
class IsUniversallyClosed (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Existence of a sentence quantifying universally over a single fresh constant symbol. -/
  exists_all : ∀ {L : Language.{u, v}} (φ : ℒ.Sentence (L[[Unit]])),
    ∃ ψ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
      ℒ.Realize M ψ ↔ ∀ a : M, @AbstractLogic.Realize ℒ (L[[Unit]]) M (singleConstExpansion M a) φ

/-- The finite occurrence (symbol locality) property of an abstract logic `ℒ`. -/
class HasFiniteOccurrence (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Descent of every sentence to a finite symbol sublanguage. -/
  exists_finite_sublang : ∀ {L : Language.{u, v}} (φ : ℒ.Sentence L),
    ∃ (F : Set (Σ n, L.Functions n)) (R : Set (Σ n, L.Relations n)),
      F.Finite ∧ R.Finite ∧ ∃ φ₀ : ℒ.Sentence (symbSublang F R),
        ∀ (M : Type w) [L.Structure M],
          ℒ.Realize M φ ↔ @AbstractLogic.Realize ℒ (symbSublang F R) M
            ((symbSublangIncl F R).reduct M) φ₀

/-- Relativization of `ℒ`-sentences to `L`-substructures via `withUnaryPred L`. -/
class HasRelativization (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Existence of $\varphi^P$ over `withUnaryPred L` characterizing satisfaction of `φ` in `A`. -/
  exists_relativize : ∀ {L : Language.{u, v}} (φ : ℒ.Sentence L),
    ∃ ψ : ℒ.Sentence (withUnaryPred L),
      ∀ (M : Type w) [L.Structure M] (A : L.Substructure M),
        @AbstractLogic.Realize ℒ (withUnaryPred L) M (withUnaryPredStructure M (A : Set M)) ψ ↔
          ℒ.Realize A φ

/-- Regularity of an abstract logic `ℒ`: Boolean closure, existential closure, relativization, and
`firstOrder ≤_expr ℒ`. -/
class IsRegular (ℒ : AbstractLogic.{u, v, w, s}) : Prop extends
    IsBooleanClosed ℒ, IsExistentiallyClosed ℒ, HasRelativization ℒ where
  /-- Expressive containment of finitary first-order sentences. -/
  firstOrder_le : (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLe ℒ

section ClosureClassIffs

variable {ℒ : AbstractLogic.{u, v, w, s}}

/-- Characterization of `AbstractLogic.IsNegationClosed` by existence of semantic negations. -/
@[grind =] theorem isNegationClosed_iff :
    ℒ.IsNegationClosed ↔ ∀ {L : Language.{u, v}} (φ : ℒ.Sentence L),
      ∃ ψ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M], ℒ.Realize M ψ ↔ ¬ ℒ.Realize M φ :=
  ⟨fun h ↦ h.exists_neg, fun h ↦ ⟨h⟩⟩

/-- Characterization of `AbstractLogic.IsConjunctionClosed` by existence of semantic
conjunctions. -/
@[grind =] theorem isConjunctionClosed_iff :
    ℒ.IsConjunctionClosed ↔ ∀ {L : Language.{u, v}} (φ₁ φ₂ : ℒ.Sentence L),
      ∃ χ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
        ℒ.Realize M χ ↔ (ℒ.Realize M φ₁ ∧ ℒ.Realize M φ₂) :=
  ⟨fun h ↦ h.exists_conj, fun h ↦ ⟨h⟩⟩

/-- Characterization of `AbstractLogic.IsDisjunctionClosed` by existence of semantic
disjunctions. -/
@[grind =] theorem isDisjunctionClosed_iff :
    ℒ.IsDisjunctionClosed ↔ ∀ {L : Language.{u, v}} (φ₁ φ₂ : ℒ.Sentence L),
      ∃ χ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
        ℒ.Realize M χ ↔ (ℒ.Realize M φ₁ ∨ ℒ.Realize M φ₂) :=
  ⟨fun h ↦ h.exists_disj, fun h ↦ ⟨h⟩⟩

/-- Characterization of `AbstractLogic.HasTopSentence` by existence of verum sentences. -/
@[grind =] theorem hasTopSentence_iff :
    ℒ.HasTopSentence ↔ ∀ (L : Language.{u, v}),
      ∃ τ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M], ℒ.Realize M τ :=
  ⟨fun h ↦ h.exists_top, fun h ↦ ⟨h⟩⟩

/-- Characterization of `AbstractLogic.IsBooleanClosed` as negation, conjunction, and verum
closure. -/
@[grind =] theorem isBooleanClosed_iff :
    ℒ.IsBooleanClosed ↔ ℒ.IsNegationClosed ∧ ℒ.IsConjunctionClosed ∧ ℒ.HasTopSentence :=
  ⟨fun h ↦ ⟨h.toIsNegationClosed, h.toIsConjunctionClosed, h.toHasTopSentence⟩,
    fun ⟨_, _, _⟩ ↦ {}⟩

/-- Characterization of `AbstractLogic.IsExistentiallyClosed` via `singleConstExpansion`. -/
@[grind =] theorem isExistentiallyClosed_iff :
    ℒ.IsExistentiallyClosed ↔ ∀ {L : Language.{u, v}} (φ : ℒ.Sentence (L[[Unit]])),
      ∃ ψ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
        ℒ.Realize M ψ ↔
          ∃ a : M, @AbstractLogic.Realize ℒ (L[[Unit]]) M (singleConstExpansion M a) φ :=
  ⟨fun h ↦ h.exists_ex, fun h ↦ ⟨h⟩⟩

/-- Characterization of `AbstractLogic.IsUniversallyClosed` via `singleConstExpansion`. -/
@[grind =] theorem isUniversallyClosed_iff :
    ℒ.IsUniversallyClosed ↔ ∀ {L : Language.{u, v}} (φ : ℒ.Sentence (L[[Unit]])),
      ∃ ψ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
        ℒ.Realize M ψ ↔
          ∀ a : M, @AbstractLogic.Realize ℒ (L[[Unit]]) M (singleConstExpansion M a) φ :=
  ⟨fun h ↦ h.exists_all, fun h ↦ ⟨h⟩⟩

/-- Characterization of `AbstractLogic.HasFiniteOccurrence` via finite symbol sublanguages. -/
@[grind =] theorem hasFiniteOccurrence_iff :
    ℒ.HasFiniteOccurrence ↔ ∀ {L : Language.{u, v}} (φ : ℒ.Sentence L),
      ∃ (F : Set (Σ n, L.Functions n)) (R : Set (Σ n, L.Relations n)),
        F.Finite ∧ R.Finite ∧ ∃ φ₀ : ℒ.Sentence (symbSublang F R),
          ∀ (M : Type w) [L.Structure M],
            ℒ.Realize M φ ↔ @AbstractLogic.Realize ℒ (symbSublang F R) M
              ((symbSublangIncl F R).reduct M) φ₀ :=
  ⟨fun h ↦ h.exists_finite_sublang, fun h ↦ ⟨h⟩⟩

/-- Characterization of `AbstractLogic.HasRelativization` via `withUnaryPredStructure`. -/
@[grind =] theorem hasRelativization_iff :
    ℒ.HasRelativization ↔ ∀ {L : Language.{u, v}} (φ : ℒ.Sentence L),
      ∃ ψ : ℒ.Sentence (withUnaryPred L),
        ∀ (M : Type w) [L.Structure M] (A : L.Substructure M),
          @AbstractLogic.Realize ℒ (withUnaryPred L) M (withUnaryPredStructure M (A : Set M)) ψ ↔
            ℒ.Realize A φ :=
  ⟨fun h ↦ h.exists_relativize, fun h ↦ ⟨h⟩⟩

/-- Characterization of `AbstractLogic.IsRegular` by its closure classes and containment of
`AbstractLogic.firstOrder`. -/
@[grind =] theorem isRegular_iff :
    ℒ.IsRegular ↔ ℒ.IsBooleanClosed ∧ ℒ.IsExistentiallyClosed ∧ ℒ.HasRelativization ∧
      (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLe ℒ :=
  ⟨fun h ↦ ⟨h.toIsBooleanClosed, h.toIsExistentiallyClosed, h.toHasRelativization,
      h.firstOrder_le⟩,
    fun ⟨_, _, _, h₄⟩ ↦ { firstOrder_le := h₄ }⟩

/-- Lifting relativization along `g : L →ᴸ L'` and `P : L'.Relations 1` via
`lhomFromWithUnaryPred g P`. -/
theorem HasRelativization.exists_relativize_along [ℒ.HasRelativization] {L L' : Language.{u, v}}
    (g : L →ᴸ L') (P : L'.Relations 1) (φ : ℒ.Sentence L) :
    ∃ ψ' : ℒ.Sentence L', ∀ (W : Type w) [L'.Structure W]
      (A : @Substructure L W (g.reduct W)),
      (@SetLike.coe _ W (@Substructure.instSetLike L W (g.reduct W)) A) =
        {w : W | Structure.RelMap (L := L') P ![w]} →
      (ℒ.Realize W ψ' ↔ @AbstractLogic.Realize ℒ L A (@Substructure.inducedStructure L W
        (g.reduct W) A) φ) := by
  obtain ⟨ψ, hψ⟩ := HasRelativization.exists_relativize (ℒ := ℒ) φ
  refine ⟨ℒ.onSentence (lhomFromWithUnaryPred g P) ψ, fun W _ A hA ↦ ?_⟩
  rw [ℒ.realize_reduct (lhomFromWithUnaryPred g P) W ψ, reduct_lhomFromWithUnaryPred, ← hA]
  exact @hψ W (g.reduct W) A

end ClosureClassIffs

end AbstractLogic

end FirstOrder.Language
