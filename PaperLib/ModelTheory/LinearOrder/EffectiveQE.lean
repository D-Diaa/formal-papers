module

public import PaperLib.ModelTheory.LinearOrder.QuantifierElimination

/-!
# Model Completeness, Effective Quantifier Elimination, and Sentence Decision

This module formulates Robinson's model completeness (`FirstOrder.Language.Theory.IsModelComplete`)
and bundled computable quantifier-elimination procedures (`FirstOrder.Language.Theory.EffectiveQE`),
proves that quantifier elimination implies model completeness, derives completeness, complete
axiomatization, and computable sentence decision procedures from sound effective quantifier
elimination, and establishes both universal unsoundness of constant-falsum existential elimination
and concrete positive/negative witnesses over `[Nontrivial]` models (`Bool` over `{c₀, c₁}` and the
unary-predicate inclusion `{0, 1} ↪ {0, 1, 2}`).

## Main declarations

- `FirstOrder.Language.Theory.IsModelComplete`,
  `FirstOrder.Language.Theory.HasQuantifierElimination.elementaryEmbeddingOfEmbedding`,
  `FirstOrder.Language.Theory.HasQuantifierElimination.isModelComplete`: model completeness and
  upgrading $L$-embeddings between nonempty models of a quantifier-eliminating theory to elementary
  embeddings across arbitrary universes.
- `FirstOrder.Language.Theory.EffectiveQE`, `FirstOrder.Language.Theory.EffectiveQE.ofElimEx`,
  `FirstOrder.Language.Theory.EffectiveQE.elimFormula`,
  `FirstOrder.Language.Theory.EffectiveQE.evalQFSentence`,
  `FirstOrder.Language.Theory.EffectiveQE.decideSentence`,
  `FirstOrder.Language.Theory.EffectiveQE.IsSound`: bundled effective quantifier-elimination
  procedures, recursive quantifier elimination, closed Boolean sentence evaluation, and soundness.
- `FirstOrder.Language.Theory.EffectiveQE.isQF_elimFormula`,
  `FirstOrder.Language.Theory.EffectiveQE.iff_elimFormula`,
  `FirstOrder.Language.Theory.EffectiveQE.hasQuantifierElimination`,
  `FirstOrder.Language.Theory.EffectiveQE.isModelComplete`,
  `FirstOrder.Language.Theory.EffectiveQE.models_sentence_iff_decideSentence`,
  `FirstOrder.Language.Theory.EffectiveQE.isComplete`,
  `FirstOrder.Language.Theory.EffectiveQE.realize_sentence_iff_decideSentence`,
  `FirstOrder.Language.Theory.EffectiveQE.eq_completeTheory`,
  `FirstOrder.Language.Theory.EffectiveQE.decidableModels`,
  `FirstOrder.Language.Theory.EffectiveQE.decidableRealize`: quantifier elimination, model
  completeness, completeness, complete axiomatization, and computable `DecidablePred` sentence
  decision procedures induced by a sound `EffectiveQE` bundle.
- `FirstOrder.Language.Theory.EffectiveQE.not_isSound_of_elimEx_bot`,
  `FirstOrder.Language.Theory.EffectiveQE.not_isSound_ofElimEx_bot`,
  `FirstOrder.Language.UnaryPredLang`,
  `FirstOrder.Language.UnaryPredLang.not_isModelComplete_empty`,
  `FirstOrder.Language.UnaryPredLang.not_hasQuantifierElimination_empty`: universal unsoundness of
  constant-falsum existential elimination `ψ ↦ ⊥` on `x₀ = x₀` over any theory with a nonempty
  model, and the unary-predicate witness `{0, 1} ↪ {0, 1, 2}` refuting model completeness and
  quantifier elimination for `∅`.
-/

@[expose] public section

universe u v w w₁ w₂

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula

section ModelCompletenessAndEffectiveQE

variable {L : Language.{u, v}}

/-- A first-order theory `T : L.Theory` is *model-complete* if every $L$-embedding `f : M ↪[L] N`
between bundled models `M, N : T.ModelType` is an elementary embedding. -/
def Theory.IsModelComplete (T : L.Theory) : Prop :=
  ∀ (M N : T.ModelType.{u, v, max u v}) (f : M ↪[L] N), ∃ g : M ↪ₑ[L] N, (g : M → N) = f

/-- Definitional expansion of `Theory.IsModelComplete`. -/
lemma Theory.isModelComplete_def (T : L.Theory) :
    T.IsModelComplete =
      ∀ (M N : T.ModelType.{u, v, max u v}) (f : M ↪[L] N), ∃ g : M ↪ₑ[L] N, (g : M → N) = f :=
  rfl

/-- Characterization of `Theory.IsModelComplete`: every $L$-embedding between bundled models of
`T` extends to an elementary embedding with the same underlying function. -/
@[simp, grind =] theorem Theory.isModelComplete_iff {T : L.Theory} :
    T.IsModelComplete ↔
      ∀ (M N : T.ModelType.{u, v, max u v}) (f : M ↪[L] N), ∃ g : M ↪ₑ[L] N, (g : M → N) = f :=
  Iff.rfl

/-- Under `T.HasQuantifierElimination`, any $L$-embedding `f : M ↪[L] N` between nonempty models
of `T` (in arbitrary universes) upgrades to an elementary embedding `M ↪ₑ[L] N` with the same
underlying map. -/
def Theory.HasQuantifierElimination.elementaryEmbeddingOfEmbedding {T : L.Theory}
    (hQE : T.HasQuantifierElimination) {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (f : M ↪[L] N) : M ↪ₑ[L] N where
  toFun := f
  map_formula' m φ x := by
    obtain ⟨ψ, hQF, hIff⟩ := hQE (Fin m) 0 φ
    have hM : φ.Realize x ↔ ψ.Realize x default :=
      BoundedFormula.realize_iff.mp
        (Theory.ModelsBoundedFormula.realize_boundedFormula hIff M (v := x) (xs := default))
    have hN : φ.Realize (f ∘ x) ↔ ψ.Realize (f ∘ x) default :=
      BoundedFormula.realize_iff.mp
        (Theory.ModelsBoundedFormula.realize_boundedFormula hIff N (v := f ∘ x) (xs := default))
    have hf := hQF.realize_embedding f (v := x) (xs := default)
    rw [Subsingleton.elim (f ∘ (default : Fin 0 → M)) default] at hf
    exact hN.trans (hf.trans hM.symm)

/-- Definitional underlying function of `elementaryEmbeddingOfEmbedding`. -/
lemma Theory.HasQuantifierElimination.elementaryEmbeddingOfEmbedding_def {T : L.Theory}
    (hQE : T.HasQuantifierElimination) {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : M ↪[L] N) :
    (hQE.elementaryEmbeddingOfEmbedding f).toFun = f := rfl

/-- Coercing `hQE.elementaryEmbeddingOfEmbedding f` to a function recovers `f`. -/
@[simp, grind =]
theorem Theory.HasQuantifierElimination.coe_elementaryEmbeddingOfEmbedding {T : L.Theory}
    (hQE : T.HasQuantifierElimination) {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : M ↪[L] N) :
    ((hQE.elementaryEmbeddingOfEmbedding f : M ↪ₑ[L] N) : M → N) = f := rfl

/-- Every theory admitting quantifier elimination is model-complete. -/
theorem Theory.HasQuantifierElimination.isModelComplete {T : L.Theory}
    (hQE : T.HasQuantifierElimination) : T.IsModelComplete :=
  fun _ _ f ↦ ⟨hQE.elementaryEmbeddingOfEmbedding f, rfl⟩

/-- Computable quantifier-elimination and ground-atom decision data for a first-order theory
`T : L.Theory`. -/
@[ext] structure Theory.EffectiveQE (T : L.Theory) where
  /-- Single-existential quantifier elimination operator reducing `n + 1` bound variables to `n`. -/
  elimEx : ∀ {α : Type} {n : ℕ}, L.BoundedFormula α (n + 1) → L.BoundedFormula α n
  /-- Boolean decision procedure for closed term equalities `t₁ = t₂`. -/
  decideEq : L.Term Empty → L.Term Empty → Bool
  /-- Boolean decision procedure for closed atomic relation formulas `R(ts)`. -/
  decideRel : ∀ {l : ℕ}, L.Relations l → (Fin l → L.Term Empty) → Bool

namespace Theory.EffectiveQE

variable {T : L.Theory}

section OfElimEx

variable (elimEx : ∀ {α : Type} {n : ℕ}, L.BoundedFormula α (n + 1) → L.BoundedFormula α n)
  (decideEq : L.Term Empty → L.Term Empty → Bool)
  (decideRel : ∀ {l : ℕ}, L.Relations l → (Fin l → L.Term Empty) → Bool)

/-- Constructs an `EffectiveQE` bundle from a single-existential eliminator and closed atomic
decision procedures. -/
def ofElimEx : T.EffectiveQE := ⟨elimEx, decideEq, decideRel⟩

/-- Definitional expansion of `EffectiveQE.ofElimEx`. -/
lemma ofElimEx_def : ofElimEx (T := T) elimEx decideEq decideRel = ⟨elimEx, decideEq, decideRel⟩ :=
  rfl

/-- The `elimEx` component of `EffectiveQE.ofElimEx` equals `elimEx`. -/
@[simp, grind =] lemma ofElimEx_elimEx {α : Type} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)) :
    (ofElimEx (T := T) elimEx decideEq decideRel).elimEx ψ = elimEx ψ := rfl

/-- The `decideEq` component of `EffectiveQE.ofElimEx` equals `decideEq`. -/
@[simp, grind =] lemma ofElimEx_decideEq (t₁ t₂ : L.Term Empty) :
    (ofElimEx (T := T) elimEx decideEq decideRel).decideEq t₁ t₂ = decideEq t₁ t₂ := rfl

/-- The `decideRel` component of `EffectiveQE.ofElimEx` equals `decideRel`. -/
@[simp, grind =] lemma ofElimEx_decideRel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term Empty) :
    (ofElimEx (T := T) elimEx decideEq decideRel).decideRel R ts = decideRel R ts := rfl

end OfElimEx

/-- Recursively eliminates all quantifiers from a bounded formula by rewriting universal
quantifiers `∀ x, φ` as `¬ ∃ x, ¬ φ` and applying `P.elimEx`. -/
def elimFormula (P : T.EffectiveQE) {α : Type} :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula α n
  | _, .falsum => ⊥
  | _, .equal t₁ t₂ => t₁.bdEqual t₂
  | _, .rel R ts => R.boundedFormula ts
  | _, .imp φ₁ φ₂ => (P.elimFormula φ₁).imp (P.elimFormula φ₂)
  | _, .all φ => ∼(P.elimEx (∼(P.elimFormula φ)))

/-- `elimFormula` sends `⊥` to `⊥`. -/
@[simp, grind =] lemma elimFormula_bot (P : T.EffectiveQE) {α : Type} {n : ℕ} :
    P.elimFormula (⊥ : L.BoundedFormula α n) = ⊥ := rfl

/-- `elimFormula` fixes atomic equality formulas `t₁.bdEqual t₂`. -/
@[simp, grind =]
lemma elimFormula_bdEqual (P : T.EffectiveQE) {α : Type} {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    P.elimFormula (t₁.bdEqual t₂) = t₁.bdEqual t₂ := rfl

/-- `elimFormula` fixes atomic relation formulas `R.boundedFormula ts`. -/
@[simp, grind =] lemma elimFormula_rel (P : T.EffectiveQE) {α : Type} {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    P.elimFormula (R.boundedFormula ts) = R.boundedFormula ts := rfl

/-- `elimFormula` distributes over implication `φ₁.imp φ₂`. -/
@[simp, grind =]
lemma elimFormula_imp (P : T.EffectiveQE) {α : Type} {n : ℕ} (φ₁ φ₂ : L.BoundedFormula α n) :
    P.elimFormula (φ₁.imp φ₂) = (P.elimFormula φ₁).imp (P.elimFormula φ₂) := rfl

/-- `elimFormula` eliminates universal quantification via `∼(P.elimEx (∼(P.elimFormula φ)))`. -/
@[simp, grind =]
lemma elimFormula_all (P : T.EffectiveQE) {α : Type} {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    P.elimFormula φ.all = ∼(P.elimEx (∼(P.elimFormula φ))) := rfl

/-- Auxiliary structural recursion evaluating quantifier-free formulas over `Empty` along a
witness `Fin n → Empty`. -/
def evalQFAux (P : T.EffectiveQE) :
    ∀ {n : ℕ}, (Fin n → Empty) → L.BoundedFormula Empty n → Bool
  | _, _, .falsum => false
  | _, h, .equal t₁ t₂ => P.decideEq (t₁.relabel (Sum.elim id h)) (t₂.relabel (Sum.elim id h))
  | _, h, .rel R ts => P.decideRel R (fun i ↦ (ts i).relabel (Sum.elim id h))
  | _, h, .imp φ₁ φ₂ => (!evalQFAux P h φ₁) || evalQFAux P h φ₂
  | _, _, .all _ => false

/-- Evaluates a quantifier-free sentence `L.BoundedFormula Empty 0` to `Bool` using `P.decideEq`
and `P.decideRel`. -/
def evalQFSentence (P : T.EffectiveQE) (φ : L.BoundedFormula Empty 0) : Bool :=
  evalQFAux P Fin.elim0 φ

/-- `evalQFSentence` evaluates `⊥` to `false`. -/
@[simp, grind =] lemma evalQFSentence_bot (P : T.EffectiveQE) :
    P.evalQFSentence (⊥ : L.BoundedFormula Empty 0) = false := rfl

/-- `evalQFSentence` evaluates closed atomic equalities using `P.decideEq`. -/
@[simp, grind =] lemma evalQFSentence_bdEqual (P : T.EffectiveQE) (t₁ t₂ : L.Term (Empty ⊕ Fin 0)) :
    P.evalQFSentence (t₁.bdEqual t₂) =
      P.decideEq (t₁.relabel (Sum.elim id Fin.elim0)) (t₂.relabel (Sum.elim id Fin.elim0)) := rfl

/-- `evalQFSentence` evaluates closed atomic relations using `P.decideRel`. -/
@[simp, grind =] lemma evalQFSentence_rel (P : T.EffectiveQE) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Empty ⊕ Fin 0)) :
    P.evalQFSentence (R.boundedFormula ts) =
      P.decideRel R (fun i ↦ (ts i).relabel (Sum.elim id Fin.elim0)) := rfl

/-- `evalQFSentence` evaluates implication via Boolean `(!·) || ·`. -/
@[simp, grind =] lemma evalQFSentence_imp (P : T.EffectiveQE) (φ₁ φ₂ : L.BoundedFormula Empty 0) :
    P.evalQFSentence (φ₁.imp φ₂) = ((!P.evalQFSentence φ₁) || P.evalQFSentence φ₂) := rfl

/-- `evalQFSentence` evaluates universally quantified sentences to the fallback value `false`. -/
@[simp, grind =] lemma evalQFSentence_all (P : T.EffectiveQE) (φ : L.BoundedFormula Empty 1) :
    P.evalQFSentence φ.all = false := rfl

/-- Decides an $L$-sentence `φ : L.Sentence` by eliminating quantifiers via `P.elimFormula` and
evaluating the resulting quantifier-free sentence via `P.evalQFSentence`. -/
def decideSentence (P : T.EffectiveQE) (φ : L.Sentence) : Bool :=
  P.evalQFSentence (P.elimFormula φ)

/-- Function-level definitional equation for `EffectiveQE.decideSentence`. -/
lemma decideSentence_def (P : T.EffectiveQE) :
    P.decideSentence = fun φ ↦ P.evalQFSentence (P.elimFormula φ) := rfl

/-- Evaluation of `EffectiveQE.decideSentence` on a sentence `φ`. -/
@[simp, grind =] lemma decideSentence_apply (P : T.EffectiveQE) (φ : L.Sentence) :
    P.decideSentence φ = P.evalQFSentence (P.elimFormula φ) := rfl

/-- Soundness of an `EffectiveQE` bundle `P` over `T`: `P.elimEx` preserves quantifier-freeness and
eliminates single existential quantifiers up to `⇔[T]`, while `P.decideEq` and `P.decideRel`
correctly decide closed atomic formulas in every model of `T`. -/
def IsSound (P : T.EffectiveQE) : Prop :=
  (∀ {α : Type} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)), ψ.IsQF → (P.elimEx ψ).IsQF) ∧
  (∀ {α : Type} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)), ψ.IsQF → (ψ.ex ⇔[T] P.elimEx ψ)) ∧
  (∀ (t₁ t₂ : L.Term Empty) (M : T.ModelType.{u, v, max u v}),
    t₁.realize (default : Empty → M) = t₂.realize (default : Empty → M) ↔
      P.decideEq t₁ t₂ = true) ∧
  (∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term Empty) (M : T.ModelType.{u, v, max u v}),
    RelMap R (fun i ↦ (ts i).realize (default : Empty → M)) ↔ P.decideRel R ts = true)

/-- Definitional expansion of `EffectiveQE.IsSound`. -/
lemma isSound_def (P : T.EffectiveQE) :
    P.IsSound =
      ((∀ {α : Type} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)), ψ.IsQF → (P.elimEx ψ).IsQF) ∧
      (∀ {α : Type} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)), ψ.IsQF → (ψ.ex ⇔[T] P.elimEx ψ)) ∧
      (∀ (t₁ t₂ : L.Term Empty) (M : T.ModelType.{u, v, max u v}),
        t₁.realize (default : Empty → M) = t₂.realize (default : Empty → M) ↔
          P.decideEq t₁ t₂ = true) ∧
      (∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term Empty) (M : T.ModelType.{u, v, max u v}),
        RelMap R (fun i ↦ (ts i).realize (default : Empty → M)) ↔ P.decideRel R ts = true)) := rfl

/-- Characterization of `EffectiveQE.IsSound` in terms of quantifier-free preservation, existential
elimination soundness, and ground-atom decision soundness. -/
@[simp, grind =] theorem isSound_iff {P : T.EffectiveQE} :
    P.IsSound ↔
      (∀ {α : Type} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)), ψ.IsQF → (P.elimEx ψ).IsQF) ∧
      (∀ {α : Type} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)), ψ.IsQF → (ψ.ex ⇔[T] P.elimEx ψ)) ∧
      (∀ (t₁ t₂ : L.Term Empty) (M : T.ModelType.{u, v, max u v}),
        t₁.realize (default : Empty → M) = t₂.realize (default : Empty → M) ↔
          P.decideEq t₁ t₂ = true) ∧
      (∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term Empty) (M : T.ModelType.{u, v, max u v}),
        RelMap R (fun i ↦ (ts i).realize (default : Empty → M)) ↔ P.decideRel R ts = true) :=
  Iff.rfl

/-- Constructor for `EffectiveQE.IsSound` on an `EffectiveQE.ofElimEx` bundle. -/
theorem IsSound.ofElimEx
    (elimEx : ∀ {α : Type} {n : ℕ}, L.BoundedFormula α (n + 1) → L.BoundedFormula α n)
    (hQF : ∀ {α : Type} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)), ψ.IsQF → (elimEx ψ).IsQF)
    (hIff : ∀ {α : Type} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)),
      ψ.IsQF → (ψ.ex ⇔[T] elimEx ψ))
    (decideEq : L.Term Empty → L.Term Empty → Bool)
    (decideRel : ∀ {l : ℕ}, L.Relations l → (Fin l → L.Term Empty) → Bool)
    (hEq : ∀ (t₁ t₂ : L.Term Empty) (M : T.ModelType.{u, v, max u v}),
      t₁.realize (default : Empty → M) = t₂.realize (default : Empty → M) ↔
        decideEq t₁ t₂ = true)
    (hRel : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term Empty)
      (M : T.ModelType.{u, v, max u v}),
      RelMap R (fun i ↦ (ts i).realize (default : Empty → M)) ↔ decideRel R ts = true) :
    (EffectiveQE.ofElimEx (T := T) elimEx decideEq decideRel).IsSound :=
  ⟨hQF, hIff, hEq, hRel⟩

/-- For any sound `EffectiveQE` bundle `P`, `P.elimFormula φ` is quantifier-free. -/
theorem isQF_elimFormula (P : T.EffectiveQE) (hP : P.IsSound) {α : Type} {n : ℕ}
    (φ : L.BoundedFormula α n) : (P.elimFormula φ).IsQF := by
  induction φ with
  | falsum => exact isQF_bot
  | equal t₁ t₂ => exact (IsAtomic.equal t₁ t₂).isQF
  | rel R ts => exact (IsAtomic.rel R ts).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | all _ ih => exact (hP.1 _ ih.not).not

/-- For any sound `EffectiveQE` bundle `P`, `φ` is semantically equivalent over `T` to
`P.elimFormula φ`. -/
theorem iff_elimFormula (P : T.EffectiveQE) (hP : P.IsSound) {α : Type} {n : ℕ}
    (φ : L.BoundedFormula α n) : φ ⇔[T] P.elimFormula φ := by
  induction φ with
  | falsum => exact Theory.Iff.refl _
  | equal _ _ => exact Theory.Iff.refl _
  | rel _ _ => exact Theory.Iff.refl _
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | all ψ ih =>
    have hex : (∼ψ).ex ⇔[T] P.elimEx (∼(P.elimFormula ψ)) :=
      ih.not.ex.trans (hP.2.1 (∼(P.elimFormula ψ)) (P.isQF_elimFormula hP ψ).not)
    exact (ψ.all_iff_not_ex_not (T := T)).trans hex.not

/-- Every sound `EffectiveQE` bundle witnesses `T.HasQuantifierElimination`. -/
theorem hasQuantifierElimination (P : T.EffectiveQE) (hP : P.IsSound) :
    T.HasQuantifierElimination :=
  fun _ _ φ ↦ ⟨P.elimFormula φ, P.isQF_elimFormula hP φ, P.iff_elimFormula hP φ⟩

/-- Every sound `EffectiveQE` bundle witnesses `T.IsModelComplete`. -/
theorem isModelComplete (P : T.EffectiveQE) (hP : P.IsSound) : T.IsModelComplete :=
  (P.hasQuantifierElimination hP).isModelComplete

private lemma realize_evalQFSentence_modelType (P : T.EffectiveQE) (hP : P.IsSound)
    {θ : L.BoundedFormula Empty 0} (hθ : θ.IsQF) (M : T.ModelType.{u, v, max u v}) :
    θ.Realize (default : Empty → M) (default : Fin 0 → M) ↔ P.evalQFSentence θ = true := by
  induction hθ with
  | falsum => exact ⟨False.elim, fun h ↦ Bool.noConfusion h⟩
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      simp only [evalQFSentence_bdEqual, realize_bdEqual]
      have hval : ((default : Empty → M) ∘ Sum.elim id Fin.elim0) =
          Sum.elim (default : Empty → M) (default : Fin 0 → M) := Subsingleton.elim _ _
      rw [← hP.2.2.1 _ _ M, Term.realize_relabel, Term.realize_relabel, hval]
    | rel R ts =>
      simp only [evalQFSentence_rel, realize_rel]
      have hval : ((default : Empty → M) ∘ Sum.elim id Fin.elim0) =
          Sum.elim (default : Empty → M) (default : Fin 0 → M) := Subsingleton.elim _ _
      rw [← hP.2.2.2 R _ M]
      refine iff_of_eq (congrArg (RelMap R) (funext fun i ↦ ?_))
      rw [Term.realize_relabel, hval]
  | imp _ _ ih₁ ih₂ =>
    simp only [realize_imp, evalQFSentence_imp, ih₁, ih₂, Bool.or_eq_true, Bool.not_eq_true']
    cases P.evalQFSentence _ <;> cases P.evalQFSentence _ <;> simp

private lemma modelType_realize_sentence_iff_decideSentence (P : T.EffectiveQE) (hP : P.IsSound)
    (M : T.ModelType.{u, v, max u v}) (φ : L.Sentence) :
    (M : Type (max u v)) ⊨ φ ↔ P.decideSentence φ = true :=
  (P.iff_elimFormula hP φ).models_sentence_iff.trans
    (P.realize_evalQFSentence_modelType hP (P.isQF_elimFormula hP φ) M)

/-- Over any satisfiable theory `T` equipped with a sound `EffectiveQE` bundle `P`, semantic
consequence `T ⊨ᵇ φ` on sentences agrees with `P.decideSentence φ = true`. -/
theorem models_sentence_iff_decideSentence (P : T.EffectiveQE) (hP : P.IsSound)
    (hSat : T.IsSatisfiable) (φ : L.Sentence) :
    (T ⊨ᵇ φ) ↔ P.decideSentence φ = true := by
  rw [Theory.models_sentence_iff]
  refine ⟨fun h ↦ ?_, fun h M ↦ (P.modelType_realize_sentence_iff_decideSentence hP M φ).mpr h⟩
  obtain ⟨M₀⟩ := hSat
  exact (P.modelType_realize_sentence_iff_decideSentence hP M₀ φ).mp (h M₀)

/-- Every satisfiable theory `T` equipped with a sound `EffectiveQE` bundle is complete. -/
theorem isComplete (P : T.EffectiveQE) (hP : P.IsSound) (hSat : T.IsSatisfiable) :
    T.IsComplete := by
  refine ⟨hSat, fun φ ↦ ?_⟩
  cases hdec : P.decideSentence φ
  · right
    rw [Theory.models_sentence_iff]
    intro M
    rw [Sentence.realize_not, P.modelType_realize_sentence_iff_decideSentence hP M φ, hdec]
    exact Bool.false_ne_true
  · left
    exact (P.models_sentence_iff_decideSentence hP hSat φ).mpr hdec

/-- In any nonempty model `M` (in any universe) of a theory `T` equipped with a sound
`EffectiveQE` bundle `P`, `M ⊨ φ` holds if and only if `P.decideSentence φ = true`. -/
theorem realize_sentence_iff_decideSentence (P : T.EffectiveQE) (hP : P.IsSound)
    (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] (φ : L.Sentence) :
    M ⊨ φ ↔ P.decideSentence φ = true := by
  have hSat : T.IsSatisfiable := Theory.Model.isSatisfiable M
  exact ((P.isComplete hP hSat).realize_sentence_iff φ M).trans
    (P.models_sentence_iff_decideSentence hP hSat φ)

/-- Every satisfiable theory `T` equipped with a sound `EffectiveQE` bundle axiomatizes the
complete theory `L.completeTheory M` of every nonempty model `M` of `T`. -/
theorem eq_completeTheory (P : T.EffectiveQE) (hP : P.IsSound)
    (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] :
    {φ : L.Sentence | T ⊨ᵇ φ} = L.completeTheory M :=
  (P.isComplete hP (Theory.Model.isSatisfiable M)).eq_complete_theory M

/-- Computable decision procedure for `T ⊨ᵇ φ` induced by a sound `EffectiveQE` bundle on a
satisfiable theory `T`. -/
@[instance_reducible]
def decidableModels (P : T.EffectiveQE) (hP : P.IsSound) (hSat : T.IsSatisfiable) :
    DecidablePred (fun φ : L.Sentence ↦ T ⊨ᵇ φ) :=
  fun φ ↦ decidable_of_iff (P.decideSentence φ = true)
    (P.models_sentence_iff_decideSentence hP hSat φ).symm

/-- Computable decision procedure for `M ⊨ φ` on any nonempty model `M` of `T` induced by a sound
`EffectiveQE` bundle. -/
@[instance_reducible] def decidableRealize (P : T.EffectiveQE) (hP : P.IsSound)
    (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] :
    DecidablePred (fun φ : L.Sentence ↦ M ⊨ φ) :=
  fun φ ↦ decidable_of_iff (P.decideSentence φ = true)
    (P.realize_sentence_iff_decideSentence hP M φ).symm

/-- Over any signature `L` and any theory `T : L.Theory` admitting a nonempty model `M` (in
particular any `[Nontrivial M]`), any `EffectiveQE` bundle `P` mapping `x₀ = x₀` to `⊥` fails
`EffectiveQE.IsSound` because `M ⊨ ∃ x₀, x₀ = x₀` while `M ⊭ ⊥`. -/
theorem not_isSound_of_elimEx_bot (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
    (P : T.EffectiveQE)
    (hbot : P.elimEx ((&0 : L.Term (Empty ⊕ Fin 1)).bdEqual &0) = ⊥) :
    ¬ P.IsSound := by
  intro hSound
  obtain ⟨M₀⟩ : T.IsSatisfiable := Theory.Model.isSatisfiable M
  obtain ⟨m₀⟩ := (inferInstance : Nonempty M₀)
  let eqSelf : L.BoundedFormula Empty 1 := (&0 : L.Term (Empty ⊕ Fin 1)).bdEqual &0
  have hIff := hSound.2.1 eqSelf (IsAtomic.equal _ _).isQF
  have hM₀ := BoundedFormula.realize_iff.mp
    (Theory.ModelsBoundedFormula.realize_boundedFormula hIff M₀
      (v := (default : Empty → M₀)) (xs := (default : Fin 0 → M₀)))
  rw [hbot, BoundedFormula.realize_bot, BoundedFormula.realize_ex] at hM₀
  exact hM₀.mp ⟨m₀, rfl⟩

/-- Over any signature `L` and any theory `T : L.Theory` admitting a nonempty model `M` (in
particular any `[Nontrivial M]`), the constant-falsum single-existential operator `fun _ ↦ ⊥`
fails `EffectiveQE.IsSound` for any closed atomic evaluators `decideEq` and `decideRel`. -/
theorem not_isSound_ofElimEx_bot (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
    (decideEq : L.Term Empty → L.Term Empty → Bool)
    (decideRel : ∀ {l : ℕ}, L.Relations l → (Fin l → L.Term Empty) → Bool) :
    ¬ (EffectiveQE.ofElimEx (T := T) (fun _ ↦ ⊥) decideEq decideRel).IsSound :=
  not_isSound_of_elimEx_bot M _ rfl

end Theory.EffectiveQE

end ModelCompletenessAndEffectiveQE

section NontrivialWitnesses

/-- The unary-predicate relational signature `𝓛_P = {P}` with no function symbols and a single
unary relation symbol. -/
def UnaryPredLang : Language.{0, 0} where
  Functions := fun _ ↦ Empty
  Relations := fun | 1 => Unit | _ => Empty

namespace UnaryPredLang

/-- The nontrivial `UnaryPredLang`-structure `(Fin 2, ∅)` interpreting `P` as the empty set. -/
@[instance_reducible]
noncomputable def finTwoEmptyStructure : UnaryPredLang.Structure (Fin 2) where
  funMap {_} f := Empty.elim f
  RelMap {n} r _ := match n, r with | 1, () => False

/-- The nontrivial `UnaryPredLang`-structure `(Fin 3, {2})` interpreting `P` as `{2}`. -/
@[instance_reducible]
noncomputable def finThreeSingletonTwoStructure : UnaryPredLang.Structure (Fin 3) where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs := match n, r with | 1, () => xs 0 = 2

/-- The inclusion `{0, 1} ↪ {0, 1, 2}` from `(Fin 2, ∅)` into `(Fin 3, {2})` as an embedding in
`UnaryPredLang`. -/
noncomputable def finTwoToFinThreeEmbedding :
    @Language.Embedding UnaryPredLang (Fin 2) (Fin 3)
      finTwoEmptyStructure finThreeSingletonTwoStructure :=
  let _ : UnaryPredLang.Structure (Fin 2) := finTwoEmptyStructure
  let _ : UnaryPredLang.Structure (Fin 3) := finThreeSingletonTwoStructure
  { toFun := Fin.castSucc
    inj' := Fin.castSucc_injective 2
    map_fun' := fun {_} f _ ↦ Empty.elim f
    map_rel' := fun {k} r x ↦ match k, r with
      | 1, () => by
        change Fin.castSucc (x 0) = (2 : Fin 3) ↔ False
        refine ⟨fun h ↦ ?_, False.elim⟩
        have hlt := Fin.castSucc_lt_last (x 0)
        rw [h] at hlt
        exact lt_irrefl _ hlt }

/-- Evaluating `finTwoToFinThreeEmbedding` on `i : Fin 2` yields `Fin.castSucc i`. -/
@[simp, grind =]
theorem finTwoToFinThreeEmbedding_apply (i : Fin 2) :
    finTwoToFinThreeEmbedding i = Fin.castSucc i := rfl

/-- The inclusion `(Fin 2, ∅) ↪ (Fin 3, {2})` in `UnaryPredLang` is not an elementary embedding,
witnessed by `∃ x, P(x)`. -/
theorem not_exists_elementaryEmbedding_finTwoToFinThree :
    ¬ ∃ g : @ElementaryEmbedding UnaryPredLang (Fin 2) (Fin 3)
        finTwoEmptyStructure finThreeSingletonTwoStructure,
        (g : Fin 2 → Fin 3) = finTwoToFinThreeEmbedding := by
  let _ : UnaryPredLang.Structure (Fin 2) := finTwoEmptyStructure
  let _ : UnaryPredLang.Structure (Fin 3) := finThreeSingletonTwoStructure
  rintro ⟨g, _⟩
  let exP : UnaryPredLang.Sentence :=
    ∃' (Relations.boundedFormula₁ (() : UnaryPredLang.Relations 1) (&0))
  have h3 : (Fin 3) ⊨ exP := by
    simp only [exP, Sentence.Realize, Formula.Realize, realize_ex]
    exact ⟨2, rfl⟩
  have h2 : ¬ ((Fin 2) ⊨ exP) := by
    simp only [exP, Sentence.Realize, Formula.Realize, realize_ex]
    rintro ⟨_, hfalse⟩
    exact hfalse
  exact h2 ((g.map_sentence exP).mpr h3)

/-- Over `UnaryPredLang`, the empty theory `∅` is not model-complete (witnessed by the inclusion
`(Fin 2, ∅) ↪ (Fin 3, {2})` between nontrivial models). -/
theorem not_isModelComplete_empty : ¬ (∅ : UnaryPredLang.Theory).IsModelComplete := by
  let _ : UnaryPredLang.Structure (Fin 2) := finTwoEmptyStructure
  let _ : UnaryPredLang.Structure (Fin 3) := finThreeSingletonTwoStructure
  intro hMC
  let M₁ : (∅ : UnaryPredLang.Theory).ModelType.{0, 0, 0} :=
    Theory.ModelType.of (∅ : UnaryPredLang.Theory) (Fin 2)
  let M₂ : (∅ : UnaryPredLang.Theory).ModelType.{0, 0, 0} :=
    Theory.ModelType.of (∅ : UnaryPredLang.Theory) (Fin 3)
  obtain ⟨g, hg⟩ := hMC M₁ M₂ finTwoToFinThreeEmbedding
  exact not_exists_elementaryEmbedding_finTwoToFinThree ⟨g, hg⟩

/-- Over `UnaryPredLang`, the empty theory `∅` does not admit quantifier elimination. -/
theorem not_hasQuantifierElimination_empty :
    ¬ (∅ : UnaryPredLang.Theory).HasQuantifierElimination :=
  fun hQE ↦ not_isModelComplete_empty hQE.isModelComplete

end UnaryPredLang

private def substBoundQF {L : Language.{u, v}} {α : Type} {m n : ℕ}
    (s : α ⊕ Fin m → L.Term (α ⊕ Fin n)) : L.BoundedFormula α m → L.BoundedFormula α n
  | .falsum => ⊥
  | .equal t₁ t₂ => (t₁.subst s).bdEqual (t₂.subst s)
  | .rel R ts => R.boundedFormula (fun i ↦ (ts i).subst s)
  | .imp f₁ f₂ => (substBoundQF s f₁).imp (substBoundQF s f₂)
  | .all _ => ⊥

private def substLastQF {L : Language.{u, v}} {α : Type} {n : ℕ}
    (t₀ : L.Term (α ⊕ Fin n)) : L.BoundedFormula α (n + 1) → L.BoundedFormula α n :=
  substBoundQF (Sum.elim (fun a ↦ Term.var (Sum.inl a))
    (Fin.lastCases t₀ (fun i ↦ Term.var (Sum.inr i))))

private lemma isQF_substLastQF {L : Language.{u, v}} {α : Type} {n : ℕ}
    (t₀ : L.Term (α ⊕ Fin n)) {ψ : L.BoundedFormula α (n + 1)} (hψ : ψ.IsQF) :
    (substLastQF t₀ ψ).IsQF := by
  induction hψ with
  | falsum => exact isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (IsAtomic.equal _ _).isQF
    | rel _ _ => exact (IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma realize_substLastQF {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (t₀ : L.Term (α ⊕ Fin n)) {ψ : L.BoundedFormula α (n + 1)} (hψ : ψ.IsQF)
    (v : α → M) (xs : Fin n → M) :
    (substLastQF t₀ ψ).Realize v xs ↔
      ψ.Realize v (Fin.snoc xs (t₀.realize (Sum.elim v xs))) := by
  have hval : (fun w : α ⊕ Fin (n + 1) ↦
      (Sum.elim (fun a ↦ Term.var (Sum.inl a))
        (Fin.lastCases t₀ (fun i ↦ Term.var (Sum.inr i))) w).realize (Sum.elim v xs)) =
      Sum.elim v (Fin.snoc xs (t₀.realize (Sum.elim v xs))) := by
    ext (a | i)
    · rfl
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  induction hψ with
  | falsum => rfl
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      dsimp only [substLastQF, substBoundQF, Term.bdEqual]
      simp only [BoundedFormula.Realize, Term.realize_subst, hval]
    | rel R ts =>
      dsimp only [substLastQF, substBoundQF, Relations.boundedFormula]
      simp only [BoundedFormula.Realize, Term.realize_subst, hval]
  | imp _ _ ih₁ ih₂ =>
    dsimp only [substLastQF, substBoundQF]
    simp only [realize_imp]
    exact imp_congr ih₁ ih₂

private def twoConstTheory : (Language.constantsOn Bool).Theory :=
  { ∼((Constants.term (L := Language.constantsOn Bool) false).equal
        (Constants.term (L := Language.constantsOn Bool) true)),
    ∀' (((Term.var (Sum.inr 0) : (Language.constantsOn Bool).Term (Empty ⊕ Fin 1)).bdEqual
          (Constants.term (L := Language.constantsOn Bool) false)) ⊔
        ((Term.var (Sum.inr 0) : (Language.constantsOn Bool).Term (Empty ⊕ Fin 1)).bdEqual
          (Constants.term (L := Language.constantsOn Bool) true))) }

private lemma bool_models_twoConstTheory : Bool ⊨ twoConstTheory := by
  rw [Theory.model_iff]
  intro φ hφ
  rcases Set.mem_insert_iff.mp hφ with rfl | hcov
  · exact Bool.noConfusion
  · rw [Set.mem_singleton_iff.mp hcov]
    simp only [Sentence.Realize, Formula.Realize, realize_all, realize_sup, realize_bdEqual]
    intro b
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

private def evalTwoConstTerm : (Language.constantsOn Bool).Term Empty → Bool
  | .var x => Empty.elim x
  | .func (l := 0) b _ => b
  | .func (l := _ + 1) f _ => PEmpty.elim f

private lemma realize_evalTwoConstTerm {M : Type w} [(Language.constantsOn Bool).Structure M]
    (t : (Language.constantsOn Bool).Term Empty) :
    t.realize (default : Empty → M) =
      constantMap (L := Language.constantsOn Bool) (M := M) (evalTwoConstTerm t) := by
  cases t with
  | var x => exact Empty.elim x
  | @func l f _ =>
    cases l with
    | zero => exact funMap_eq_coe_constants
    | succ _ => exact PEmpty.elim f

private def twoConstEffectiveQE : twoConstTheory.EffectiveQE :=
  Theory.EffectiveQE.ofElimEx
    (fun ψ ↦ substLastQF (Constants.term (L := Language.constantsOn Bool) false) ψ ⊔
      substLastQF (Constants.term (L := Language.constantsOn Bool) true) ψ)
    (fun t₁ t₂ ↦ evalTwoConstTerm t₁ == evalTwoConstTerm t₂)
    (fun R _ ↦ Empty.elim R)

private lemma isSound_twoConstEffectiveQE : twoConstEffectiveQE.IsSound := by
  refine Theory.EffectiveQE.IsSound.ofElimEx _ ?_ ?_ _ _ ?_ ?_
  · intro _ _ _ hψ
    exact (isQF_substLastQF _ hψ).sup (isQF_substLastQF _ hψ)
  · intro α n ψ hψ M v xs
    have hcovM : ∀ x : (M : Type),
        x = constantMap (L := Language.constantsOn Bool) (M := M) false ∨
          x = constantMap (L := Language.constantsOn Bool) (M := M) true := by
      have hmem : ∀' (((Term.var (Sum.inr 0) :
              (Language.constantsOn Bool).Term (Empty ⊕ Fin 1)).bdEqual
            (Constants.term (L := Language.constantsOn Bool) false)) ⊔
          ((Term.var (Sum.inr 0) :
              (Language.constantsOn Bool).Term (Empty ⊕ Fin 1)).bdEqual
            (Constants.term (L := Language.constantsOn Bool) true))) ∈ twoConstTheory :=
        Set.mem_insert_of_mem _ rfl
      have hreal := Theory.realize_sentence_of_mem twoConstTheory (M := M) hmem
      intro x
      have hct : ∀ (b : Bool) (w : Empty ⊕ Fin 1 → M),
          (Constants.term (L := Language.constantsOn Bool) b).realize w =
            constantMap (L := Language.constantsOn Bool) (M := M) b :=
        fun _ _ ↦ funMap_eq_coe_constants
      have hx := hreal x
      simp only [realize_sup, realize_bdEqual, Term.realize_var, Sum.elim_inr,
        show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, hct] at hx
      exact hx
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex, BoundedFormula.realize_sup,
      realize_substLastQF _ hψ, realize_substLastQF _ hψ]
    have hc_false : (Constants.term (L := Language.constantsOn Bool) false).realize
        (Sum.elim v xs) = constantMap (L := Language.constantsOn Bool) (M := M) false :=
      funMap_eq_coe_constants
    have hc_true : (Constants.term (L := Language.constantsOn Bool) true).realize
        (Sum.elim v xs) = constantMap (L := Language.constantsOn Bool) (M := M) true :=
      funMap_eq_coe_constants
    rw [hc_false, hc_true]
    exact ⟨fun ⟨x, hx⟩ ↦ (hcovM x).elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr (h ▸ hx)),
      fun h ↦ h.elim (fun hf ↦ ⟨_, hf⟩) (fun ht ↦ ⟨_, ht⟩)⟩
  · intro t₁ t₂ M
    have hneq : constantMap (L := Language.constantsOn Bool) (M := M) false ≠
        constantMap (L := Language.constantsOn Bool) (M := M) true := by
      have hmem : ∼((Constants.term (L := Language.constantsOn Bool) false).equal
          (Constants.term (L := Language.constantsOn Bool) true)) ∈ twoConstTheory :=
        Set.mem_insert _ _
      have hct : ∀ (b : Bool),
          (Constants.term (L := Language.constantsOn Bool) b).realize (default : Empty → M) =
            constantMap (L := Language.constantsOn Bool) (M := M) b :=
        fun _ ↦ funMap_eq_coe_constants
      have hreal := Theory.realize_sentence_of_mem twoConstTheory (M := M) hmem
      simpa only [Sentence.Realize, Formula.realize_not, Formula.realize_equal, hct] using hreal
    rw [realize_evalTwoConstTerm t₁, realize_evalTwoConstTerm t₂]
    cases evalTwoConstTerm t₁ <;> cases evalTwoConstTerm t₂ <;> simp [hneq, hneq.symm]
  · intro _ R _ _
    exact Empty.elim R

/-- Non-vacuity witness for `Theory.EffectiveQE.IsSound` on a satisfiable theory with a
`[Nontrivial]` model (`Bool`). -/
theorem exists_nontrivial_effectiveQE_isSound :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ ∃ P : T.EffectiveQE, P.IsSound :=
  ⟨Language.constantsOn Bool, twoConstTheory, Bool, inferInstance, inferInstance,
    bool_models_twoConstTheory, twoConstEffectiveQE, isSound_twoConstEffectiveQE⟩

/-- Non-tautology witness for `Theory.EffectiveQE.IsSound` on a satisfiable theory with a
`[Nontrivial]` model (`Bool`), witnessed by the constant-falsum eliminator `fun _ ↦ ⊥`. -/
theorem exists_nontrivial_not_effectiveQE_isSound :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ ∃ P : T.EffectiveQE, ¬ P.IsSound := by
  let _ : Bool ⊨ twoConstTheory := bool_models_twoConstTheory
  exact ⟨Language.constantsOn Bool, twoConstTheory, Bool, inferInstance, inferInstance,
    bool_models_twoConstTheory,
    Theory.EffectiveQE.ofElimEx (fun _ ↦ ⊥)
      (fun t₁ t₂ ↦ evalTwoConstTerm t₁ == evalTwoConstTerm t₂)
      (fun R _ ↦ Empty.elim R),
    Theory.EffectiveQE.not_isSound_ofElimEx_bot Bool _ _⟩

/-- Non-vacuity witness for `Theory.HasQuantifierElimination` on a satisfiable theory with a
`[Nontrivial]` model (`Bool`). -/
theorem exists_nontrivial_hasQuantifierElimination :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ T.HasQuantifierElimination :=
  ⟨Language.constantsOn Bool, twoConstTheory, Bool, inferInstance, inferInstance,
    bool_models_twoConstTheory,
    twoConstEffectiveQE.hasQuantifierElimination isSound_twoConstEffectiveQE⟩

/-- Non-vacuity witness for `Structure.HasQuantifierElimination` on `[Nontrivial Bool]`. -/
theorem exists_nontrivial_structure_hasQuantifierElimination :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      Structure.HasQuantifierElimination L M := by
  let _ : Bool ⊨ twoConstTheory := bool_models_twoConstTheory
  exact ⟨Language.constantsOn Bool, Bool, inferInstance, inferInstance,
    (twoConstEffectiveQE.hasQuantifierElimination isSound_twoConstEffectiveQE).structure_of_model
      Bool⟩

/-- Non-vacuity witness for `Theory.IsModelComplete` on a satisfiable theory with a
`[Nontrivial]` model (`Bool`). -/
theorem exists_nontrivial_isModelComplete :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ T.IsModelComplete :=
  ⟨Language.constantsOn Bool, twoConstTheory, Bool, inferInstance, inferInstance,
    bool_models_twoConstTheory,
    twoConstEffectiveQE.isModelComplete isSound_twoConstEffectiveQE⟩

/-- Non-tautology witness for `Theory.IsModelComplete` on `UnaryPredLang` (`T = ∅`, `[Nontrivial]`
model `Fin 2`). -/
theorem exists_nontrivial_not_isModelComplete :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ ¬ T.IsModelComplete := by
  let _ : UnaryPredLang.Structure (Fin 2) := UnaryPredLang.finTwoEmptyStructure
  exact ⟨UnaryPredLang, ∅, Fin 2, UnaryPredLang.finTwoEmptyStructure, inferInstance, inferInstance,
    UnaryPredLang.not_isModelComplete_empty⟩

/-- Non-tautology witness for `Theory.HasQuantifierElimination` on `UnaryPredLang` (`T = ∅`,
`[Nontrivial]` model `Fin 2`). -/
theorem exists_nontrivial_not_hasQuantifierElimination :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ ¬ T.HasQuantifierElimination := by
  let _ : UnaryPredLang.Structure (Fin 2) := UnaryPredLang.finTwoEmptyStructure
  exact ⟨UnaryPredLang, ∅, Fin 2, UnaryPredLang.finTwoEmptyStructure, inferInstance, inferInstance,
    UnaryPredLang.not_hasQuantifierElimination_empty⟩

/-- Non-tautology witness for `Structure.HasQuantifierElimination` on `[Nontrivial Bool]`. -/
theorem exists_nontrivial_not_structure_hasQuantifierElimination :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      ¬ Structure.HasQuantifierElimination L M := by
  obtain ⟨L, M, hStr, hNT, s, hDef, hNotQF⟩ := Set.exists_nontrivial_not_isQFDefinable
  let _ : L.Structure M := hStr
  exact ⟨L, M, hStr, hNT, fun hQE ↦ hNotQF ((Set.empty_definable_iff_isQFDefinable hQE).mp hDef)⟩

end NontrivialWitnesses

end FirstOrder.Language
