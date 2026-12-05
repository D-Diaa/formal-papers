module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy

import PaperLib.Computability.Primrec.NormalForm
import TauCeti.Computability.RE
import TauCeti.ModelTheory.Semantics

/-!
# Craig's Trick and First-Order Morleyization (Atomization)

This module develops two foundational syntactic and model-theoretic constructions:

1. **Craig's Trick (`FirstOrder.Language.Theory.craigAxiomatization`)**: Given any RE theory `T`
   over a computable language `L : Language.{0, 0}`, padding each `φ ∈ T` by `craigTautPow L n ⊓ φ`
   for primitive-recursive witnesses `n` yields a computably axiomatized (`ComputablePred`) theory
   with the same models, semantic consequences, satisfiability, and completeness as `T`.
2. **First-Order Morleyization (`FirstOrder.Language.foMorleyize`)**: Adjoining an `n`-ary
   relation symbol `foMorleyRel φ` for each `φ : L.BoundedFormula Empty n` produces an
   infinite-signature expansion `L.foMorleyize` with canonical expansion `foMorleyExpansion L M`,
   inductive `Π₂` axioms `morleyizationAxioms L`, recursive back-translation `unFoMorleyize`
   yielding quantifier elimination, and a conservative, satisfiability- and completeness-preserving
   `Π₂` extension `foMorleyTheory T`.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Craig's Trick (`Theory.craigAxiomatization`) -/

namespace Theory

section CraigPadding

variable {L : Language.{u, v}}

/-- Iterated tautology conjunction `craigTautPow L n`: `⊤` at `0`, `craigTautPow L n ⊓ ⊤` at
`n + 1`. -/
def craigTautPow (L : Language.{u, v}) : ℕ → L.Sentence
  | 0 => ⊤
  | n + 1 => craigTautPow L n ⊓ ⊤

@[simp, grind =]
theorem craigTautPow_zero (L : Language.{u, v}) : craigTautPow L 0 = ⊤ := rfl

@[simp, grind =]
theorem craigTautPow_succ (L : Language.{u, v}) (n : ℕ) :
    craigTautPow L (n + 1) = craigTautPow L n ⊓ ⊤ := rfl

/-- Every iterated tautology `craigTautPow L n` holds in every `L`-structure `M`. -/
@[simp]
theorem realize_craigTautPow (L : Language.{u, v}) (M : Type w) [L.Structure M] (n : ℕ) :
    M ⊨ craigTautPow L n := by
  induction n with
  | zero => simp [Sentence.Realize, Formula.Realize]
  | succ n ih => simp [craigTautPow_succ, ih]

private lemma inf_inj_boundedFormula {L' : Language.{u, v}} {α : Type*} {k : ℕ}
    {φ₁ φ₂ ψ₁ ψ₂ : L'.BoundedFormula α k} (h : φ₁ ⊓ ψ₁ = φ₂ ⊓ ψ₂) : φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  change ((φ₁.imp (ψ₁.imp ⊥)).imp ⊥) = ((φ₂.imp (ψ₂.imp ⊥)).imp ⊥) at h
  simpa only [BoundedFormula.imp.injEq, and_true] using h

private lemma craigTautPow_injective (L : Language.{u, v}) :
    Function.Injective (craigTautPow L) := by
  intro m n h
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ k =>
      change (⊥ ⟹ ⊥ : L.Sentence) = ((craigTautPow L k ⟹ ∼(⊤ : L.Sentence)) ⟹ ⊥) at h
      simp only [BoundedFormula.imp.injEq, and_true] at h; cases h
  | succ m ih => cases n with
    | zero =>
      change ((craigTautPow L m ⟹ ∼(⊤ : L.Sentence)) ⟹ ⊥) = (⊥ ⟹ ⊥ : L.Sentence) at h
      simp only [BoundedFormula.imp.injEq, and_true] at h; cases h
    | succ k => exact congrArg Nat.succ (ih (inf_inj_boundedFormula h).1)

/-- Craig padding `craigPad n φ := craigTautPow L n ⊓ φ`, pairing a sentence `φ` with a witness
index `n`. -/
def craigPad {L : Language.{u, v}} (n : ℕ) (φ : L.Sentence) : L.Sentence := craigTautPow L n ⊓ φ

/-- Definitional unfolding of `craigPad`. -/
theorem craigPad_def {L : Language.{u, v}} (n : ℕ) (φ : L.Sentence) :
    craigPad n φ = craigTautPow L n ⊓ φ := rfl

/-- `craigPad n φ` holds in `M` if and only if `φ` holds in `M`. -/
@[simp, grind =]
theorem realize_craigPad_iff {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (n : ℕ) (φ : L.Sentence) : (M ⊨ craigPad n φ) ↔ (M ⊨ φ) := by simp [craigPad_def]

/-- `craigPad` is jointly injective in the padding index `n` and the sentence `φ`. -/
theorem craigPad_injective (L : Language.{u, v}) :
    Function.Injective (fun p : ℕ × L.Sentence ↦ craigPad p.1 p.2) := by
  rintro ⟨n₁, φ₁⟩ ⟨n₂, φ₂⟩ h; obtain ⟨ht, hφ⟩ := inf_inj_boundedFormula h
  exact Prod.ext (craigTautPow_injective L ht) hφ

end CraigPadding

section CraigCoding

/-- Gödel code of `craigTautPow L n` (independent of `L`). -/
def craigTautPowCode : ℕ → ℕ
  | 0 => topCode
  | n + 1 => andCode (craigTautPowCode n) topCode

@[simp, grind =]
theorem craigTautPowCode_zero : craigTautPowCode 0 = topCode := rfl

@[simp, grind =]
theorem craigTautPowCode_succ (n : ℕ) :
    craigTautPowCode (n + 1) = andCode (craigTautPowCode n) topCode := rfl

/-- `craigTautPowCode` is primitive recursive. -/
theorem primrec_craigTautPowCode : Primrec craigTautPowCode := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const topCode)
    (primrec₂_andCode.comp (Primrec.snd.comp Primrec.snd) (Primrec.const topCode)).to₂).of_eq
    fun n ↦ ?_
  induction n with
  | zero => rfl | succ _ ih => dsimp only [id_eq] at ih ⊢; rw [craigTautPowCode_succ, ← ih]

/-- Encoding `craigTautPow L n` computes `craigTautPowCode n`. -/
@[simp]
theorem encodeSentence_craigTautPow {L : Language.{0, 0}} [ComputableLanguage L] (n : ℕ) :
    encodeSentence (craigTautPow L n) = craigTautPowCode n := by
  induction n with | zero => rfl | succ n ih =>
    change encodeBoundedFormula (craigTautPow L n ⊓ ⊤) = andCode (craigTautPowCode n) topCode
    rw [encodeBoundedFormula_inf, encodeBoundedFormula_top, ← ih]; rfl

/-- Gödel code constructor for `craigPad n φ` given `n` and `encodeSentence φ`. -/
def craigPadCode (n c : ℕ) : ℕ := andCode (craigTautPowCode n) c

/-- Definitional unfolding of `craigPadCode`. -/
theorem craigPadCode_def (n c : ℕ) : craigPadCode n c = andCode (craigTautPowCode n) c := rfl

/-- `craigPadCode` is binary primitive recursive. -/
theorem primrec₂_craigPadCode : Primrec₂ craigPadCode :=
  primrec₂_andCode.comp (primrec_craigTautPowCode.comp Primrec.fst) Primrec.snd

/-- Encoding `craigPad n φ` computes `craigPadCode n (encodeSentence φ)`. -/
@[simp]
theorem encodeSentence_craigPad {L : Language.{0, 0}} [ComputableLanguage L]
    (n : ℕ) (φ : L.Sentence) :
    encodeSentence (craigPad n φ) = craigPadCode n (encodeSentence φ) := by
  rw [craigPad_def]
  exact (encodeBoundedFormula_inf _ _).trans
    (congrArg (andCode · _) (encodeSentence_craigTautPow n))

private lemma lt_andCode_left (a b : ℕ) : a < andCode a b :=
  (lt_impCode_left a (negCode b)).trans (by rw [negCode_def]; exact lt_impCode_left _ _)

private lemma lt_craigPadCode_left (n c : ℕ) : n < craigPadCode n c := by
  have hle : n ≤ craigTautPowCode n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (lt_andCode_left _ _))
  exact hle.trans_lt (lt_andCode_left _ _)

private lemma lt_craigPadCode_right (n c : ℕ) : c < craigPadCode n c := by
  rw [craigPadCode_def, andCode_def, negCode_def, negCode_def]
  exact (lt_impCode_left _ _).trans ((lt_impCode_right _ _).trans (lt_impCode_left _ _))

end CraigCoding

section CraigAxiomatization

variable {L : Language.{0, 0}} [ComputableLanguage L]

private noncomputable def craigWitness (T : L.Theory) (hT : T.IsRE) : ℕ → ℕ → Bool :=
  Classical.choose (rePred_iff_exists_primrec₂_bool.mp hT)

private lemma craigWitness_primrec (T : L.Theory) (hT : T.IsRE) : Primrec₂ (craigWitness T hT) :=
  (Classical.choose_spec (rePred_iff_exists_primrec₂_bool.mp hT)).1

private lemma craigWitness_spec (T : L.Theory) (hT : T.IsRE) (c : ℕ) :
    theoryCodes L T c ↔ ∃ n, craigWitness T hT c n = true :=
  (Classical.choose_spec (rePred_iff_exists_primrec₂_bool.mp hT)).2 c

/-- Craig's trick applied to a recursively enumerable theory `T`: replaces each sentence `φ ∈ T`
with `craigPad n φ` for every primitive-recursive witness `n` certifying `encodeSentence φ` in
`T`. -/
@[no_expose]
noncomputable def craigAxiomatization (T : L.Theory) (hT : T.IsRE) : L.Theory :=
  {ψ | ∃ (n : ℕ) (φ : L.Sentence), craigWitness T hT (encodeSentence φ) n = true ∧ ψ = craigPad n φ}

/-- Every sentence in `T.craigAxiomatization hT` has the form `craigPad n φ` for some `φ ∈ T`. -/
theorem mem_craigAxiomatization_imp {T : L.Theory} {hT : T.IsRE} {ψ : L.Sentence}
    (hψ : ψ ∈ T.craigAxiomatization hT) :
    ∃ (n : ℕ) (φ : L.Sentence), φ ∈ T ∧ ψ = craigPad n φ :=
  let ⟨n, φ, hn, h⟩ := hψ
  ⟨n, φ, (theoryCodes_encodeSentence_iff T φ).1 ((craigWitness_spec T hT _).2 ⟨n, hn⟩), h⟩

/-- Every `φ ∈ T` has some Craig-padded instance `craigPad n φ` in `T.craigAxiomatization hT`. -/
theorem exists_craigPad_mem_craigAxiomatization {T : L.Theory} (hT : T.IsRE) {φ : L.Sentence}
    (hφ : φ ∈ T) : ∃ n : ℕ, craigPad n φ ∈ T.craigAxiomatization hT :=
  let ⟨n, hn⟩ := (craigWitness_spec T hT _).1 ((theoryCodes_encodeSentence_iff T φ).2 hφ)
  ⟨n, n, φ, hn, rfl⟩

/-- An `L`-structure `M` models `T.craigAxiomatization hT` if and only if `M` models `T`. -/
@[simp]
theorem model_craigAxiomatization_iff {T : L.Theory} (hT : T.IsRE)
    (M : Type w) [L.Structure M] : M ⊨ T.craigAxiomatization hT ↔ M ⊨ T := by
  rw [model_iff, model_iff]
  refine ⟨fun h φ hφ ↦ ?_, fun h ψ hψ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_craigPad_mem_craigAxiomatization hT hφ
    exact (realize_craigPad_iff M n φ).1 (h _ hn)
  · obtain ⟨n, φ, hφ, rfl⟩ := mem_craigAxiomatization_imp hψ
    exact (realize_craigPad_iff M n φ).2 (h φ hφ)

private lemma computablePred_exists_lt_bound {α : Type*} [Primcodable α] {p : α → ℕ → Prop}
    (hp : ComputablePred fun x : α × ℕ ↦ p x.1 x.2) {f : α → ℕ} (hf : Computable f) :
    ComputablePred fun a ↦ ∃ y < f a, p a y := by
  classical
  exact Computable.computablePred
    ((ComputablePred.exists_lt hp).decide.comp (Computable.pair Computable.id hf))

/-- **Craig's Trick**: the Gödel codes of `T.craigAxiomatization hT` form a computable predicate. -/
theorem computablePred_theoryCodes_craigAxiomatization (T : L.Theory) (hT : T.IsRE) :
    ComputablePred (theoryCodes L (T.craigAxiomatization hT)) := by
  classical
  have hpred : ComputablePred fun p : (ℕ × ℕ) × ℕ ↦
      isSentenceCode L p.2 ∧ craigWitness T hT p.2 p.1.2 = true ∧ craigPadCode p.1.2 p.2 = p.1.1 :=
    (Computable.computablePred ((computablePred_isSentenceCode L).decide.comp Computable.snd)).and
      ((Computable.computablePred ((craigWitness_primrec T hT).to_comp.comp
        Computable.snd (Computable.snd.comp Computable.fst))).and
        (Computable.computablePred (Primrec.eq.decide.to_comp.comp
          (primrec₂_craigPadCode.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
          (Computable.fst.comp Computable.fst))))
  have hc : ComputablePred fun q : ℕ × ℕ ↦ ∃ c < q.1,
      isSentenceCode L c ∧ craigWitness T hT c q.2 = true ∧ craigPadCode q.2 c = q.1 :=
    computablePred_exists_lt_bound (p := fun q c ↦
        isSentenceCode L c ∧ craigWitness T hT c q.2 = true ∧ craigPadCode q.2 c = q.1)
      hpred Computable.fst
  have hn : ComputablePred fun x : ℕ ↦ ∃ n < x, ∃ c < x,
      isSentenceCode L c ∧ craigWitness T hT c n = true ∧ craigPadCode n c = x :=
    computablePred_exists_lt_bound (p := fun x n ↦ ∃ c < x,
        isSentenceCode L c ∧ craigWitness T hT c n = true ∧ craigPadCode n c = x)
      hc Computable.id
  refine hn.of_eq fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨n, _, c, _, ⟨φ, rfl⟩, hw, hpad⟩
    exact ⟨craigPad n φ, ⟨n, φ, hw, rfl⟩, (encodeSentence_craigPad n φ).trans hpad⟩
  · rintro ⟨_, ⟨n, φ, hw, rfl⟩, rfl⟩; rw [encodeSentence_craigPad]
    exact ⟨n, lt_craigPadCode_left _ _, encodeSentence φ, lt_craigPadCode_right _ _,
      ⟨φ, rfl⟩, hw, rfl⟩

/-- `T.craigAxiomatization hT` is semantically equivalent to `T`. -/
theorem models_craigAxiomatization_iff (T : L.Theory) (hT : T.IsRE) (σ : L.Sentence) :
    (T.craigAxiomatization hT ⊨ᵇ σ) ↔ (T ⊨ᵇ σ) := by
  simp only [models_sentence_iff]
  exact ⟨fun h M ↦ h (@ModelType.of _ _ M _
      ((model_craigAxiomatization_iff hT M).2 M.is_model) inferInstance),
    fun h M ↦ h (@ModelType.of _ _ M _
      ((model_craigAxiomatization_iff hT M).1 M.is_model) inferInstance)⟩

/-- `T.craigAxiomatization hT` is satisfiable if and only if `T` is satisfiable. -/
theorem isSatisfiable_craigAxiomatization_iff (T : L.Theory) (hT : T.IsRE) :
    (T.craigAxiomatization hT).IsSatisfiable ↔ T.IsSatisfiable :=
  ⟨fun ⟨M⟩ ↦ ⟨@ModelType.of _ _ M _
      ((model_craigAxiomatization_iff hT M).1 M.is_model) inferInstance⟩,
    fun ⟨M⟩ ↦ ⟨@ModelType.of _ _ M _
      ((model_craigAxiomatization_iff hT M).2 M.is_model) inferInstance⟩⟩

/-- `T.craigAxiomatization hT` is complete if and only if `T` is complete. -/
theorem isComplete_craigAxiomatization_iff (T : L.Theory) (hT : T.IsRE) :
    (T.craigAxiomatization hT).IsComplete ↔ T.IsComplete := by
  simp only [IsComplete, isSatisfiable_craigAxiomatization_iff, models_craigAxiomatization_iff]

/-- `T.craigAxiomatization hT` is recursively enumerable (in fact computable). -/
theorem isRE_craigAxiomatization (T : L.Theory) (hT : T.IsRE) :
    (T.craigAxiomatization hT).IsRE :=
  (computablePred_theoryCodes_craigAxiomatization T hT).to_re

end CraigAxiomatization

end Theory

/-! ### 2. First-Order Morleyization (Atomization) -/

section FoMorleyize

/-- The **first-order Morleyization** (atomization) of `L`: keeps all function symbols of `L` and
adjoins an `n`-ary relation symbol `foMorleyRel φ` for every `φ : L.BoundedFormula Empty n`. -/
abbrev foMorleyize (L : Language.{u, v}) : Language.{u, max u v} where
  Functions := L.Functions
  Relations n := L.Relations n ⊕ L.BoundedFormula Empty n

/-- The new `n`-ary relation symbol of `L.foMorleyize` corresponding to
`φ : L.BoundedFormula Empty n`. -/
abbrev foMorleyRel {L : Language.{u, v}} {n : ℕ} (φ : L.BoundedFormula Empty n) :
    L.foMorleyize.Relations n := Sum.inr φ

private lemma not_iterate_injective {L : Language.{u, v}} :
    Function.Injective (fun n : ℕ ↦ (BoundedFormula.not^[n] (⊥ : L.BoundedFormula Empty 0))) := by
  intro m n h
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl | succ _ => simp [Function.iterate_succ_apply', BoundedFormula.not] at h
  | succ m ih => cases n with
    | zero => simp [Function.iterate_succ_apply', BoundedFormula.not] at h
    | succ k =>
      simp only [Function.iterate_succ_apply', BoundedFormula.not, BoundedFormula.imp.injEq,
        and_true] at h
      exact congrArg Nat.succ (ih h)

/-- `L.foMorleyize` always has infinitely many symbols, witnessed by `⊥, ∼⊥, ∼∼⊥, ...`. -/
theorem infinite_symbols_foMorleyize (L : Language.{u, v}) : Infinite L.foMorleyize.Symbols := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ Sum.inr ⟨0, foMorleyRel (BoundedFormula.not^[n] (⊥ : L.BoundedFormula Empty 0))⟩)
    fun m n h ↦ not_iterate_injective
      (Sum.inr_injective (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr_injective h)).2))

/-- The canonical inclusion `L →ᴸ L.foMorleyize`. -/
def lhomFoMorleyize (L : Language.{u, v}) : L →ᴸ L.foMorleyize where
  onFunction _ f := f
  onRelation _ R := Sum.inl R

@[simp, grind =]
theorem lhomFoMorleyize_onFunction (L : Language.{u, v}) {n : ℕ} (f : L.Functions n) :
    (lhomFoMorleyize L).onFunction f = f := rfl

@[simp, grind =]
theorem lhomFoMorleyize_onRelation (L : Language.{u, v}) {n : ℕ} (R : L.Relations n) :
    (lhomFoMorleyize L).onRelation R = Sum.inl R := rfl

/-- The canonical inclusion `lhomFoMorleyize L : L →ᴸ L.foMorleyize` is injective on symbols. -/
theorem lhomFoMorleyize_injective (L : Language.{u, v}) : (lhomFoMorleyize L).Injective :=
  ⟨fun h ↦ h, fun h ↦ Sum.inl_injective h⟩

/-- The canonical Morley expansion of an `L`-structure `M` to `L.foMorleyize`: interprets
`foMorleyRel φ` by `φ.Realize Empty.elim`. -/
@[instance_reducible]
def foMorleyExpansion (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.foMorleyize.Structure M where
  funMap f x := Structure.funMap (L := L) f x
  RelMap | Sum.inl R, x => Structure.RelMap R x | Sum.inr φ, x => φ.Realize Empty.elim x

@[simp, grind =]
theorem foMorleyExpansion_funMap (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (f : L.Functions n) (x : Fin n → M) :
    (foMorleyExpansion L M).funMap f x = Structure.funMap (L := L) f x := rfl

@[simp, grind =]
theorem foMorleyExpansion_relMap_inl (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (R : L.Relations n) (x : Fin n → M) :
    (foMorleyExpansion L M).RelMap (Sum.inl R) x ↔ Structure.RelMap R x := Iff.rfl

@[simp, grind =]
theorem foMorleyExpansion_relMap_foMorleyRel (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (φ : L.BoundedFormula Empty n) (x : Fin n → M) :
    (foMorleyExpansion L M).RelMap (foMorleyRel φ) x ↔ φ.Realize Empty.elim x := Iff.rfl

/-- `foMorleyExpansion L M` expands `M` along `lhomFoMorleyize L`. -/
instance isExpansionOn_foMorleyExpansion (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    @LHom.IsExpansionOn L L.foMorleyize (lhomFoMorleyize L) M _ (foMorleyExpansion L M) :=
  let _ := foMorleyExpansion L M; ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The reduct of `foMorleyExpansion L M` along `lhomFoMorleyize L` recovers `[L.Structure M]`. -/
theorem reduct_foMorleyExpansion (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    @LHom.reduct L L.foMorleyize (lhomFoMorleyize L) M (foMorleyExpansion L M) =
      ‹L.Structure M› := rfl

end FoMorleyize

section MorleyizationAxioms

/-- Inductive classification of the `Π₂` defining axioms for first-order Morleyization. -/
inductive IsMorleyizationAxiom (L : Language.{u, v}) : L.foMorleyize.Sentence → Prop
  /-- Defining biconditional for `⊥`: `∀ \bar{x}, R_⊥(\bar{x}) ↔ ⊥`. -/
  | falsum (k : ℕ) : IsMorleyizationAxiom L
      (BoundedFormula.alls ((foMorleyRel (⊥ : L.BoundedFormula Empty k)).boundedFormula
        (fun i ↦ Term.var (.inr i)) ⇔ ⊥))
  /-- Defining biconditional for equality `t₁ =' t₂`. -/
  | equal {k : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin k)) : IsMorleyizationAxiom L
      (BoundedFormula.alls ((foMorleyRel (BoundedFormula.equal t₁ t₂)).boundedFormula
        (fun i ↦ Term.var (.inr i)) ⇔
          ((lhomFoMorleyize L).onTerm t₁).bdEqual ((lhomFoMorleyize L).onTerm t₂)))
  /-- Defining biconditional for an `L`-relation `R ts`. -/
  | rel {k n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term (Empty ⊕ Fin k)) :
      IsMorleyizationAxiom L
        (BoundedFormula.alls ((foMorleyRel (BoundedFormula.rel R ts)).boundedFormula
          (fun i ↦ Term.var (.inr i)) ⇔
            ((lhomFoMorleyize L).onRelation R).boundedFormula
              (fun i ↦ (lhomFoMorleyize L).onTerm (ts i))))
  /-- Defining biconditional for implication `φ ⟹ ψ`. -/
  | imp {k : ℕ} (φ ψ : L.BoundedFormula Empty k) : IsMorleyizationAxiom L
      (BoundedFormula.alls ((foMorleyRel (φ ⟹ ψ)).boundedFormula (fun i ↦ Term.var (.inr i)) ⇔
        ((foMorleyRel φ).boundedFormula (fun i ↦ Term.var (.inr i)) ⟹
          (foMorleyRel ψ).boundedFormula (fun i ↦ Term.var (.inr i)))))
  /-- Universal-elimination axiom for `∀' φ`: `∀ \bar{x} y, R_{∀ φ}(\bar{x}) → R_φ(\bar{x}, y)`. -/
  | all₁ {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) : IsMorleyizationAxiom L
      (BoundedFormula.alls (∀' ((foMorleyRel φ.all).boundedFormula
        (fun i ↦ Term.var (.inr i.castSucc)) ⟹
          (foMorleyRel φ).boundedFormula (fun i ↦ Term.var (.inr i)))))
  /-- Drinker's-principle axiom for `∀' φ`: `∀ \bar{x} ∃ y, R_φ(\bar{x}, y) → R_{∀ φ}(\bar{x})`. -/
  | all₂ {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) : IsMorleyizationAxiom L
      (BoundedFormula.alls (∃' ((foMorleyRel φ).boundedFormula (fun i ↦ Term.var (.inr i)) ⟹
        (foMorleyRel φ.all).boundedFormula (fun i ↦ Term.var (.inr i.castSucc)))))

/-- The inductive `Π₂` Morleyization axiom theory `morleyizationAxioms L`. -/
def morleyizationAxioms (L : Language.{u, v}) : L.foMorleyize.Theory :=
  {σ | IsMorleyizationAxiom L σ}

/-- Definitional unfolding of `morleyizationAxioms`. -/
theorem morleyizationAxioms_def (L : Language.{u, v}) :
    morleyizationAxioms L = {σ | IsMorleyizationAxiom L σ} := rfl

@[simp, grind =]
theorem mem_morleyizationAxioms_iff {L : Language.{u, v}} {σ : L.foMorleyize.Sentence} :
    σ ∈ morleyizationAxioms L ↔ IsMorleyizationAxiom L σ := Iff.rfl

private lemma isPi_alls {L' : Language.{u, v}} {α : Type*} {n : ℕ} :
    ∀ {k : ℕ} (φ : L'.BoundedFormula α k), φ.IsPi (n + 1) → φ.alls.IsPi (n + 1)
  | 0, _, hφ => hφ | _ + 1, φ, hφ => isPi_alls φ.all hφ.all

private lemma isQF_iff_connective {L' : Language.{u, v}} {α : Type*} {k : ℕ}
    {φ ψ : L'.BoundedFormula α k} (hφ : φ.IsQF) (hψ : ψ.IsQF) : (φ ⇔ ψ).IsQF :=
  (hφ.imp hψ).inf (hψ.imp hφ)

/-- Every sentence in `morleyizationAxioms L` is syntactically `Π₂` (`BoundedFormula.IsPi 2`). -/
theorem isPi_two_of_mem_morleyizationAxioms (L : Language.{u, v}) :
    ∀ σ ∈ morleyizationAxioms L, σ.IsPi 2 := by
  intro σ hσ
  have hrelQF {n k} (R : L.foMorleyize.Relations n)
      (ts : Fin n → L.foMorleyize.Term (Empty ⊕ Fin k)) : (R.boundedFormula ts).IsQF :=
    (BoundedFormula.IsAtomic.rel R ts).isQF
  rw [mem_morleyizationAxioms_iff] at hσ
  induction hσ with
  | falsum k =>
    exact isPi_alls _ ((isQF_iff_connective (hrelQF _ _) BoundedFormula.isQF_bot).isPi 2)
  | equal t₁ t₂ =>
    exact isPi_alls _
      ((isQF_iff_connective (hrelQF _ _) (BoundedFormula.IsAtomic.equal _ _).isQF).isPi 2)
  | rel R ts => exact isPi_alls _ ((isQF_iff_connective (hrelQF _ _) (hrelQF _ _)).isPi 2)
  | imp φ ψ =>
    exact isPi_alls _ ((isQF_iff_connective (hrelQF _ _) ((hrelQF _ _).imp (hrelQF _ _))).isPi 2)
  | all₁ φ => exact isPi_alls _ (((hrelQF _ _).imp (hrelQF _ _)).isPi 2).all
  | all₂ φ => exact isPi_alls _ (((hrelQF _ _).imp (hrelQF _ _)).isPi 0).isSigma_succ.ex.isPi_succ

/-- For every nonempty `L`-structure `M`, `foMorleyExpansion L M` models `morleyizationAxioms L`. -/
theorem foMorleyExpansion_models_morleyizationAxioms (L : Language.{u, v})
    (M : Type w) [Nonempty M] [L.Structure M] :
    @Theory.Model L.foMorleyize M (foMorleyExpansion L M) (morleyizationAxioms L) := by
  let _ : L.foMorleyize.Structure M := foMorleyExpansion L M
  rw [Theory.model_iff]; intro σ hσ; rw [mem_morleyizationAxioms_iff] at hσ
  induction hσ with
  | falsum _ | imp _ _ => rw [Sentence.realize_alls]; intro xs; simp
  | equal _ _ | rel _ _ =>
    rw [Sentence.realize_alls]; intro xs; simp [BoundedFormula.Realize, LHom.realize_onTerm]
  | all₁ φ =>
    rw [Sentence.realize_alls]; intro xs
    simpa [BoundedFormula.Realize, Fin.snoc_castSucc] using fun y h ↦ by convert h y
  | all₂ φ =>
    rw [Sentence.realize_alls]; intro xs
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_rel,
      Term.realize_var, Sum.elim_inr, foMorleyExpansion_relMap_foMorleyRel,
      Fin.snoc_castSucc, BoundedFormula.realize_all]
    by_cases hall : ∀ y : M, φ.Realize Empty.elim (Fin.snoc xs y)
    · obtain ⟨y₀⟩ := ‹Nonempty M›; exact ⟨y₀, fun _ ↦ hall⟩
    · push Not at hall; obtain ⟨y₀, hy₀⟩ := hall; exact ⟨y₀, fun hy ↦ False.elim (hy₀ hy)⟩

/-- In any model `M ⊨ morleyizationAxioms L`, every relation symbol `foMorleyRel φ` agrees with
the realization of `(lhomFoMorleyize L).onBoundedFormula φ`. -/
theorem realize_foMorleyRel_iff_of_models_morleyizationAxioms {L : Language.{u, v}}
    (M : Type w) [L.foMorleyize.Structure M] [hM : M ⊨ morleyizationAxioms L] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (xs : Fin k → M),
      Structure.RelMap (foMorleyRel φ) xs ↔
        ((lhomFoMorleyize L).onBoundedFormula φ).Realize Empty.elim xs := by
  have ax {k} {ψ : L.foMorleyize.BoundedFormula Empty k} (h : IsMorleyizationAxiom L ψ.alls)
      (xs : Fin k → M) : ψ.Realize Empty.elim xs :=
    (Sentence.realize_alls _).1 (hM.realize_of_mem _ (mem_morleyizationAxioms_iff.2 h)) xs
  intro k φ
  induction φ with
  | @falsum k =>
    intro xs; have h := ax (IsMorleyizationAxiom.falsum k) xs
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_rel, Term.realize_var,
      Sum.elim_inr, BoundedFormula.realize_bot, iff_false] at h
    exact ⟨h, False.elim⟩
  | @equal k t₁ t₂ =>
    intro xs; simpa [LHom.onBoundedFormula, BoundedFormula.Realize] using
      ax (IsMorleyizationAxiom.equal t₁ t₂) xs
  | @rel k n R ts =>
    intro xs; simpa [LHom.onBoundedFormula, BoundedFormula.Realize] using
      ax (IsMorleyizationAxiom.rel R ts) xs
  | @imp k φ ψ ih₁ ih₂ =>
    intro xs; have h := ax (IsMorleyizationAxiom.imp φ ψ) xs
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_rel, Term.realize_var,
      Sum.elim_inr, BoundedFormula.realize_imp] at h
    simpa [LHom.onBoundedFormula, BoundedFormula.realize_imp, ih₁ xs, ih₂ xs] using h
  | @all k φ ih =>
    intro xs
    have h₁ := ax (IsMorleyizationAxiom.all₁ φ) xs
    have h₂ := ax (IsMorleyizationAxiom.all₂ φ) xs
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
      BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc] at h₁ h₂
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_all]
    refine ⟨fun h y ↦ (ih (Fin.snoc xs y)).1 (h₁ y h), fun h ↦ ?_⟩
    obtain ⟨y, hy⟩ := h₂; exact hy ((ih (Fin.snoc xs y)).2 (h y))

/-- Any expansion `S` of `[L.Structure M]` to `L.foMorleyize` that models
`morleyizationAxioms L` coincides with `foMorleyExpansion L M`. -/
theorem eq_foMorleyExpansion_of_models_morleyizationAxioms {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (S : L.foMorleyize.Structure M)
    [hexp : @LHom.IsExpansionOn L L.foMorleyize (lhomFoMorleyize L) M _ S]
    (hS : @Theory.Model L.foMorleyize M S (morleyizationAxioms L)) :
    S = foMorleyExpansion L M := by
  let _ : L.foMorleyize.Structure M := S
  ext n s x
  · exact hexp.map_onFunction s x
  · rcases s with R | φ
    · exact iff_of_eq (hexp.map_onRelation R x)
    · exact (realize_foMorleyRel_iff_of_models_morleyizationAxioms M φ x).trans
        ((lhomFoMorleyize L).realize_onBoundedFormula φ)

end MorleyizationAxioms

section BackTranslationAndQE

/-- Translates an `L.foMorleyize`-term back to an `L`-term (since `L.foMorleyize.Functions =
L.Functions`). -/
def unFoMorleyizeTerm {L : Language.{u, v}} {α : Type*} : L.foMorleyize.Term α → L.Term α
  | .var a => .var a
  | .func f ts => .func f (fun i ↦ unFoMorleyizeTerm (ts i))

@[simp, grind =]
theorem unFoMorleyizeTerm_var {L : Language.{u, v}} {α : Type*} (a : α) :
    unFoMorleyizeTerm (Term.var a : L.foMorleyize.Term α) = Term.var a := rfl

@[simp, grind =]
theorem unFoMorleyizeTerm_func {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.foMorleyize.Term α) :
    unFoMorleyizeTerm (Term.func (L := L.foMorleyize) f ts) =
      Term.func f (fun i ↦ unFoMorleyizeTerm (ts i)) := rfl

@[simp, grind =]
theorem lhomFoMorleyize_onTerm_unFoMorleyizeTerm {L : Language.{u, v}} {α : Type*}
    (t : L.foMorleyize.Term α) : (lhomFoMorleyize L).onTerm (unFoMorleyizeTerm t) = t := by
  induction t with | var _ => rfl | func f ts ih => simp [LHom.onTerm, ih]

private lemma onTerm_subst {L L' : Language} (g : L →ᴸ L') {α β : Type*}
    (t : L.Term α) (σ : α → L.Term β) :
    g.onTerm (t.subst σ) = (g.onTerm t).subst (fun a ↦ g.onTerm (σ a)) := by
  induction t with | var _ => rfl | func _ _ ih => simp [Term.subst, LHom.onTerm, ih]

private lemma onTerm_relabel {L L' : Language} (g : L →ᴸ L') {α β : Type*}
    (t : L.Term α) (f : α → β) : g.onTerm (t.relabel f) = (g.onTerm t).relabel f := by
  induction t with | var _ => rfl | func _ _ ih => simp [Term.relabel, LHom.onTerm, ih]

/-- Simultaneously substitutes `n`-tuples of `L`-terms for the bound variables of an
`L`-formula, keeping free variables fixed. -/
def substBoundMorley {L : Language.{u, v}} {α : Type*} {m : ℕ} :
    ∀ {n : ℕ}, L.BoundedFormula α n → (Fin n → L.Term (α ⊕ Fin m)) → L.BoundedFormula α m
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, σ =>
      .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, .rel R ts, σ => .rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, .imp φ₁ φ₂, σ => (substBoundMorley φ₁ σ).imp (substBoundMorley φ₂ σ)
  | n, .all φ, σ =>
      (substBoundMorley φ (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last m))))).all

private lemma realize_onBoundedFormula_substBoundMorley {L : Language.{u, v}} {M : Type w}
    [L.foMorleyize.Structure M] {α : Type*} {n m : ℕ} (φ : L.BoundedFormula α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin m → M) :
    ((lhomFoMorleyize L).onBoundedFormula (substBoundMorley φ σ)).Realize v xs ↔
      ((lhomFoMorleyize L).onBoundedFormula φ).Realize v
        (fun i ↦ ((lhomFoMorleyize L).onTerm (σ i)).realize (Sum.elim v xs)) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [substBoundMorley, LHom.onBoundedFormula, BoundedFormula.realize_bdEqual,
      onTerm_subst, Term.realize_subst]
    refine iff_of_eq (congrArg₂ Eq ?_ ?_) <;> · congr 1; ext (_ | _) <;> rfl
  | rel R ts =>
    simp only [substBoundMorley, LHom.onBoundedFormula, BoundedFormula.realize_rel]
    refine iff_of_eq (congrArg (Structure.RelMap _) (funext fun i ↦ ?_))
    simp only [Function.comp_apply, onTerm_subst, Term.realize_subst]; congr 1; ext (_ | _) <;> rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [substBoundMorley, LHom.onBoundedFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | @all _ φ ih =>
    simp only [substBoundMorley, LHom.onBoundedFormula, BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ (ih _ _).trans (iff_of_eq (congrArg
      (BoundedFormula.Realize ((lhomFoMorleyize L).onBoundedFormula φ) v) ?_))
    refine funext (Fin.lastCases (by simp [LHom.onTerm]) fun i ↦ ?_)
    simp only [Fin.snoc_castSucc, onTerm_relabel, Term.realize_relabel]
    exact congrArg (Term.realize · ((lhomFoMorleyize L).onTerm (σ i)))
      (funext fun | .inl _ => rfl | .inr _ => by simp)

/-- Back-translation `unFoMorleyize` from `L.foMorleyize`-formulas to `L`-formulas, replacing each
Morley relation atom `foMorleyRel φ` applied to `ts` by `φ` substituted with `ts`. -/
def unFoMorleyize {L : Language.{u, v}} :
    ∀ {k : ℕ}, L.foMorleyize.BoundedFormula Empty k → L.BoundedFormula Empty k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (unFoMorleyizeTerm t₁) (unFoMorleyizeTerm t₂)
  | _, .rel (.inl R) ts => .rel R (fun i ↦ unFoMorleyizeTerm (ts i))
  | _, .rel (.inr φ) ts => substBoundMorley φ (fun i ↦ unFoMorleyizeTerm (ts i))
  | _, .imp ψ₁ ψ₂ => (unFoMorleyize ψ₁).imp (unFoMorleyize ψ₂)
  | _, .all ψ => (unFoMorleyize ψ).all

@[simp, grind =]
theorem unFoMorleyize_falsum {L : Language.{u, v}} {k : ℕ} :
    unFoMorleyize (⊥ : L.foMorleyize.BoundedFormula Empty k) = ⊥ := rfl

@[simp, grind =]
theorem unFoMorleyize_equal {L : Language.{u, v}} {k : ℕ}
    (t₁ t₂ : L.foMorleyize.Term (Empty ⊕ Fin k)) :
    unFoMorleyize (BoundedFormula.equal t₁ t₂) =
      BoundedFormula.equal (unFoMorleyizeTerm t₁) (unFoMorleyizeTerm t₂) := rfl

@[simp, grind =]
theorem unFoMorleyize_rel_inl {L : Language.{u, v}} {k n : ℕ} (R : L.Relations n)
    (ts : Fin n → L.foMorleyize.Term (Empty ⊕ Fin k)) :
    unFoMorleyize (BoundedFormula.rel (Sum.inl R : L.foMorleyize.Relations n) ts) =
      BoundedFormula.rel R (fun i ↦ unFoMorleyizeTerm (ts i)) := rfl

@[simp, grind =]
theorem unFoMorleyize_rel_inr {L : Language.{u, v}} {k n : ℕ} (φ : L.BoundedFormula Empty n)
    (ts : Fin n → L.foMorleyize.Term (Empty ⊕ Fin k)) :
    unFoMorleyize (BoundedFormula.rel (foMorleyRel φ) ts) =
      substBoundMorley φ (fun i ↦ unFoMorleyizeTerm (ts i)) := rfl

@[simp, grind =]
theorem unFoMorleyize_imp {L : Language.{u, v}} {k : ℕ}
    (ψ₁ ψ₂ : L.foMorleyize.BoundedFormula Empty k) :
    unFoMorleyize (ψ₁ ⟹ ψ₂) = unFoMorleyize ψ₁ ⟹ unFoMorleyize ψ₂ := rfl

@[simp, grind =]
theorem unFoMorleyize_not {L : Language.{u, v}} {k : ℕ}
    (ψ : L.foMorleyize.BoundedFormula Empty k) :
    unFoMorleyize (∼ψ) = ∼(unFoMorleyize ψ) := rfl

@[simp, grind =]
theorem unFoMorleyize_all {L : Language.{u, v}} {k : ℕ}
    (ψ : L.foMorleyize.BoundedFormula Empty (k + 1)) :
    unFoMorleyize ψ.all = (unFoMorleyize ψ).all := rfl

/-- In any model `M ⊨ morleyizationAxioms L`, every `L.foMorleyize`-formula `ψ` is equivalent to
`(lhomFoMorleyize L).onBoundedFormula (unFoMorleyize ψ)`. -/
theorem realize_unFoMorleyize_iff {L : Language.{u, v}} (M : Type w) [L.foMorleyize.Structure M]
    [M ⊨ morleyizationAxioms L] :
    ∀ {k : ℕ} (ψ : L.foMorleyize.BoundedFormula Empty k) (xs : Fin k → M),
      ψ.Realize Empty.elim xs ↔
        ((lhomFoMorleyize L).onBoundedFormula (unFoMorleyize ψ)).Realize Empty.elim xs := by
  intro k ψ
  induction ψ with
  | falsum => intro _; rfl
  | equal t₁ t₂ =>
    intro xs; change (t₁ =' t₂).Realize Empty.elim xs ↔ _; simp [LHom.onBoundedFormula]
  | rel R ts =>
    intro xs; rcases R with R | φ
    · simp [LHom.onBoundedFormula, BoundedFormula.Realize]
    · change (BoundedFormula.rel (foMorleyRel φ) ts).Realize Empty.elim xs ↔ _
      rw [unFoMorleyize_rel_inr, realize_onBoundedFormula_substBoundMorley]
      simp only [lhomFoMorleyize_onTerm_unFoMorleyizeTerm]
      exact realize_foMorleyRel_iff_of_models_morleyizationAxioms M φ _
  | imp _ _ ih₁ ih₂ =>
    intro xs
    simp only [unFoMorleyize_imp, LHom.onBoundedFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    intro xs; simp only [unFoMorleyize_all, LHom.onBoundedFormula, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

/-- **Quantifier Elimination for Morleyization**: modulo `morleyizationAxioms L`, every
`L.foMorleyize`-formula `ψ` is equivalent to the single atomic relation formula
`foMorleyRel (unFoMorleyize ψ)`. -/
theorem models_morleyizationAxioms_iff_foMorleyRel_unFoMorleyize (L : Language.{u, v}) {k : ℕ}
    (ψ : L.foMorleyize.BoundedFormula Empty k) :
    morleyizationAxioms L ⊨ᵇ
      (ψ ⇔ (foMorleyRel (unFoMorleyize ψ)).boundedFormula fun i ↦ Term.var (.inr i)).alls := by
  rw [Theory.models_sentence_iff]; intro M; rw [Sentence.realize_alls]; intro xs
  simp only [BoundedFormula.realize_iff, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr]
  exact (realize_unFoMorleyize_iff M ψ xs).trans
    (realize_foMorleyRel_iff_of_models_morleyizationAxioms M (unFoMorleyize ψ) xs).symm

end BackTranslationAndQE

section FoMorleyTheory

/-- The Morleyized theory `foMorleyTheory T`: adjoins to `morleyizationAxioms L` the atomic
relation symbol `foMorleyRel σ` for each sentence `σ ∈ T`. -/
def foMorleyTheory {L : Language.{u, v}} (T : L.Theory) : L.foMorleyize.Theory :=
  morleyizationAxioms L ∪ {BoundedFormula.rel (foMorleyRel σ) finZeroElim | σ ∈ T}

/-- Definitional unfolding of `foMorleyTheory`. -/
theorem foMorleyTheory_def {L : Language.{u, v}} (T : L.Theory) :
    foMorleyTheory T =
      morleyizationAxioms L ∪ {BoundedFormula.rel (foMorleyRel σ) finZeroElim | σ ∈ T} := rfl

@[simp, grind =]
theorem mem_foMorleyTheory_iff {L : Language.{u, v}} (T : L.Theory)
    (ψ : L.foMorleyize.Sentence) :
    ψ ∈ foMorleyTheory T ↔
      ψ ∈ morleyizationAxioms L ∨ ∃ σ ∈ T, BoundedFormula.rel (foMorleyRel σ) finZeroElim = ψ :=
  Iff.rfl

/-- Every sentence in `foMorleyTheory T` is syntactically `Π₂` (`BoundedFormula.IsPi 2`). -/
theorem isPi_two_of_mem_foMorleyTheory {L : Language.{u, v}} (T : L.Theory) :
    ∀ ψ ∈ foMorleyTheory T, ψ.IsPi 2 := by
  intro ψ hψ
  rcases (mem_foMorleyTheory_iff T ψ).1 hψ with hax | ⟨σ, _, rfl⟩
  · exact isPi_two_of_mem_morleyizationAxioms L ψ hax
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF.isPi 2

private lemma realize_foMorleyRel_sentence {L : Language.{u, v}} {M : Type w}
    [L.foMorleyize.Structure M] (σ : L.Sentence) :
    M ⊨ ((foMorleyRel σ).boundedFormula finZeroElim : L.foMorleyize.Sentence) ↔
      Structure.RelMap (foMorleyRel σ) (finZeroElim : Fin 0 → M) := by
  change ((foMorleyRel σ).boundedFormula finZeroElim).Realize (default : Empty → M) _ ↔ _
  rw [BoundedFormula.realize_rel]; exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- For every nonempty `L`-structure `M`, `foMorleyExpansion L M` models `foMorleyTheory T` if and
only if `M ⊨ T`. -/
@[simp]
theorem foMorleyExpansion_models_foMorleyTheory_iff {L : Language.{u, v}} (T : L.Theory)
    (M : Type w) [Nonempty M] [L.Structure M] :
    @Theory.Model L.foMorleyize M (foMorleyExpansion L M) (foMorleyTheory T) ↔ M ⊨ T := by
  let _ : L.foMorleyize.Structure M := foMorleyExpansion L M
  have hrel (σ : L.Sentence) :
      M ⊨ ((foMorleyRel σ).boundedFormula finZeroElim : L.foMorleyize.Sentence) ↔ M ⊨ σ := by
    rw [realize_foMorleyRel_sentence, foMorleyExpansion_relMap_foMorleyRel]
    exact iff_of_eq (congrArg₂ (BoundedFormula.Realize σ)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rw [foMorleyTheory_def, Theory.model_union_iff]
  refine ⟨fun ⟨_, hT⟩ ↦ (Theory.model_iff T).2 fun σ hσ ↦ (hrel σ).1 (hT.realize_of_mem _
    ⟨σ, hσ, rfl⟩), fun hT ↦ ⟨foMorleyExpansion_models_morleyizationAxioms L M,
    (Theory.model_iff _).2 fun _ ⟨σ, hσ, hψ⟩ ↦ hψ ▸ (hrel σ).2 (hT.realize_of_mem σ hσ)⟩⟩

/-- If a nonempty `L`-structure `M` models `T`, then `foMorleyExpansion L M` models
`foMorleyTheory T`. -/
theorem foMorleyExpansion_models_foMorleyTheory {L : Language.{u, v}} {T : L.Theory}
    {M : Type w} [Nonempty M] [L.Structure M] (hM : M ⊨ T) :
    @Theory.Model L.foMorleyize M (foMorleyExpansion L M) (foMorleyTheory T) :=
  (foMorleyExpansion_models_foMorleyTheory_iff T M).2 hM

private lemma reduct_models_of_foMorleyTheory {L : Language.{u, v}} {T : L.Theory}
    {N : Type w} [L.foMorleyize.Structure N] (hN : N ⊨ foMorleyTheory T) :
    @Theory.Model L N ((lhomFoMorleyize L).reduct N) T := by
  let _ : L.Structure N := (lhomFoMorleyize L).reduct N
  have _ : N ⊨ morleyizationAxioms L := Theory.Model.mono hN Set.subset_union_left
  refine (Theory.model_iff T).2 fun τ hτ ↦
    (LHom.realize_onSentence (M := N) (lhomFoMorleyize L) τ).1 ?_
  simpa [Sentence.Realize, Formula.Realize, LHom.onSentence, LHom.onFormula,
    Subsingleton.elim (default : Empty → N) Empty.elim,
    Subsingleton.elim (finZeroElim : Fin 0 → N) default] using
    (realize_foMorleyRel_iff_of_models_morleyizationAxioms N τ finZeroElim).1
      ((realize_foMorleyRel_sentence τ).1
        (hN.realize_of_mem _ ((mem_foMorleyTheory_iff T _).2 (Or.inr ⟨τ, hτ, rfl⟩))))

/-- **Model-theoretic conservativity**: for every `L`-sentence `σ`, `foMorleyTheory T` entails
`(lhomFoMorleyize L).onSentence σ` if and only if `T` entails `σ`. -/
theorem models_foMorleyTheory_onSentence_iff {L : Language.{u, v}} (T : L.Theory)
    (σ : L.Sentence) :
    foMorleyTheory T ⊨ᵇ (lhomFoMorleyize L).onSentence σ ↔ T ⊨ᵇ σ := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  refine ⟨fun h M ↦ ?_, fun h N ↦ ?_⟩
  · let _ : L.foMorleyize.Structure M := foMorleyExpansion L M
    exact (LHom.realize_onSentence (M := M) (lhomFoMorleyize L) σ).1
      (h (@Theory.ModelType.of _ _ M _
        (foMorleyExpansion_models_foMorleyTheory M.is_model) inferInstance))
  · let _ : L.Structure N := (lhomFoMorleyize L).reduct N
    exact (LHom.realize_onSentence (M := N) (lhomFoMorleyize L) σ).2
      (h (@Theory.ModelType.of _ _ N _ (reduct_models_of_foMorleyTheory N.is_model) inferInstance))

/-- `foMorleyTheory T` is satisfiable if and only if `T` is satisfiable. -/
theorem isSatisfiable_foMorleyTheory_iff {L : Language.{u, v}} (T : L.Theory) :
    (foMorleyTheory T).IsSatisfiable ↔ T.IsSatisfiable :=
  ⟨fun ⟨N⟩ ↦ ⟨@Theory.ModelType.of _ _ N ((lhomFoMorleyize L).reduct N)
      (reduct_models_of_foMorleyTheory N.is_model) inferInstance⟩,
    fun ⟨M⟩ ↦ ⟨@Theory.ModelType.of _ _ M (foMorleyExpansion L M)
      (foMorleyExpansion_models_foMorleyTheory M.is_model) inferInstance⟩⟩

private lemma realize_unFoMorleyize_sentence_iff {L : Language.{u, v}} {N : Type w}
    [L.foMorleyize.Structure N] [N ⊨ morleyizationAxioms L] (ψ : L.foMorleyize.Sentence) :
    N ⊨ ψ ↔ N ⊨ (lhomFoMorleyize L).onSentence (unFoMorleyize ψ) := by
  simpa [Sentence.Realize, Formula.Realize, LHom.onSentence, LHom.onFormula,
    Subsingleton.elim (default : Empty → N) Empty.elim,
    Subsingleton.elim (finZeroElim : Fin 0 → N) default] using realize_unFoMorleyize_iff N ψ
    finZeroElim

/-- If `T` is complete, then `foMorleyTheory T` is complete. -/
theorem isComplete_foMorleyTheory_of_isComplete {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsComplete) : (foMorleyTheory T).IsComplete := by
  refine ⟨(isSatisfiable_foMorleyTheory_iff T).2 hT.1, fun ψ ↦ ?_⟩
  rcases hT.2 (unFoMorleyize ψ) with hpos | hneg
  · left; rw [Theory.models_sentence_iff]; intro N
    have _ : N ⊨ morleyizationAxioms L := Theory.Model.mono N.is_model Set.subset_union_left
    exact (realize_unFoMorleyize_sentence_iff ψ).2
      (((models_foMorleyTheory_onSentence_iff T _).2 hpos).realize_sentence N)
  · right; rw [Theory.models_sentence_iff]; intro N
    have _ : N ⊨ morleyizationAxioms L := Theory.Model.mono N.is_model Set.subset_union_left
    have h := ((models_foMorleyTheory_onSentence_iff T _).2 hneg).realize_sentence N
    let _ : L.Structure N := (lhomFoMorleyize L).reduct N
    rw [LHom.realize_onSentence, Sentence.realize_not] at h
    rw [Sentence.realize_not, realize_unFoMorleyize_sentence_iff ψ, LHom.realize_onSentence]
    exact h

end FoMorleyTheory

/-! ### 3. Nontrivial Positive, Negative, and Sharpness Witnesses -/

section NontrivialWitnesses

private def twoDistinctSent : Language.empty.Sentence :=
  (∼((Term.var (.inr 0) : Language.empty.Term (Empty ⊕ Fin 2)).bdEqual
    (Term.var (.inr 1)))).ex.ex

private lemma bool_models_twoDistinctSent :
    @Sentence.Realize Language.empty Bool Language.emptyStructure twoDistinctSent := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  simp only [Sentence.Realize, Formula.Realize, twoDistinctSent, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
  exact ⟨false, true, by decide⟩

/-- Positive non-vacuity witness for Craig's trick: over `Language.empty`, the nontrivial finite
theory `{∃ x y, x ≠ y}` is RE and satisfiable (on `Bool`), and its Craig axiomatization has
computable Gödel codes and is satisfiable. -/
theorem exists_nontrivial_craigAxiomatization_satisfiable :
    ∃ (T : Language.empty.Theory) (hT : T.IsRE),
      (∃ (M : Type) (_ : Nontrivial M) (_ : Language.empty.Structure M),
        M ⊨ T.craigAxiomatization hT) ∧
      ComputablePred (theoryCodes Language.empty (T.craigAxiomatization hT)) := by
  have hre : ({twoDistinctSent} : Language.empty.Theory).IsRE := by
    rw [Theory.isRE_iff, rePred_iff_exists_primrec₂_bool]
    exact ⟨fun c _ ↦ decide (c = encodeSentence twoDistinctSent),
      (Primrec.eq.decide.comp Primrec.fst (Primrec.const _)).to₂,
      fun c ↦ by simp [theoryCodes_iff, eq_comm]⟩
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  refine ⟨{twoDistinctSent}, hre, ⟨Bool, inferInstance, Language.emptyStructure, ?_⟩,
    Theory.computablePred_theoryCodes_craigAxiomatization _ hre⟩
  simpa [Theory.model_singleton_iff] using bool_models_twoDistinctSent

/-- Negative witness for Craig's trick: the RE theory `∅` over `Language.empty` is satisfiable on
`Bool`, yet its Craig axiomatization is incomplete. -/
theorem exists_nontrivial_not_isComplete_craigAxiomatization :
    ∃ (T : Language.empty.Theory) (hT : T.IsRE),
      (∃ (M : Type) (_ : Nontrivial M) (_ : Language.empty.Structure M),
        M ⊨ T.craigAxiomatization hT) ∧ ¬ (T.craigAxiomatization hT).IsComplete := by
  have hre : (∅ : Language.empty.Theory).IsRE :=
    (Theory.isRE_iff _).2 (rePred_iff_exists_primrec₂_bool.2
      ⟨fun _ _ ↦ false, Primrec₂.const false, fun _ ↦ by simp⟩)
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  refine ⟨∅, hre, ⟨Bool, inferInstance, Language.emptyStructure, ?_⟩, fun hcomp ↦ ?_⟩
  · rw [Theory.model_craigAxiomatization_iff hre Bool]; simp [Theory.model_iff]
  · rcases ((Theory.isComplete_craigAxiomatization_iff _ hre).1 hcomp).2 twoDistinctSent with
      hpos | hneg
    · let _ : Language.empty.Structure PUnit.{1} := Language.emptyStructure
      have : PUnit.{1} ⊨ (∅ : Language.empty.Theory) := by simp [Theory.model_iff]
      simpa [Sentence.Realize, Formula.Realize, twoDistinctSent] using
        hpos.realize_sentence PUnit.{1}
    · have : Bool ⊨ (∅ : Language.empty.Theory) := by simp [Theory.model_iff]
      exact ((Sentence.realize_not Bool).1 (hneg.realize_sentence Bool)) bool_models_twoDistinctSent

/-- Positive non-vacuity witness for first-order Morleyization:
`foMorleyExpansion Language.empty Bool` models
`foMorleyTheory (Language.empty.completeTheory Bool)`, which is complete and `Π₂`-axiomatized. -/
theorem exists_nontrivial_foMorleyTheory_complete :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.empty.Structure M)
      (T : Language.empty.Theory),
      (∀ ψ ∈ foMorleyTheory T, ψ.IsPi 2) ∧ (foMorleyTheory T).IsComplete ∧
      @Theory.Model Language.empty.foMorleyize M (foMorleyExpansion Language.empty M)
        (foMorleyTheory T) := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  exact ⟨Bool, inferInstance, Language.emptyStructure, Language.empty.completeTheory Bool,
    isPi_two_of_mem_foMorleyTheory _,
    isComplete_foMorleyTheory_of_isComplete
      (Language.completeTheory.isComplete Language.empty Bool),
    foMorleyExpansion_models_foMorleyTheory inferInstance⟩

@[instance_reducible]
private def falseFoMorleyStructure : Language.empty.foMorleyize.Structure Bool where
  funMap := Empty.elim
  RelMap | .inl R, _ => R.elim | .inr _, _ => False

/-- Negative non-tautology witness for `morleyizationAxioms`: expanding `Language.emptyStructure`
on `Bool` by interpreting every Morley predicate as `False` does not model
`morleyizationAxioms Language.empty` and differs from `foMorleyExpansion Language.empty Bool`. -/
theorem exists_nontrivial_expansion_not_models_morleyizationAxioms :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.empty.Structure M)
      (S : Language.empty.foMorleyize.Structure M),
      @LHom.IsExpansionOn Language.empty Language.empty.foMorleyize
        (lhomFoMorleyize Language.empty) M _ S ∧
      ¬ @Theory.Model Language.empty.foMorleyize M S (morleyizationAxioms Language.empty) ∧
      S ≠ foMorleyExpansion Language.empty M := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  refine ⟨Bool, inferInstance, Language.emptyStructure, falseFoMorleyStructure,
    @LHom.IsExpansionOn.mk _ _ _ _ Language.emptyStructure falseFoMorleyStructure
      (fun f _ ↦ f.elim) (fun R _ ↦ R.elim), fun hmod ↦ ?_, fun heq ↦ ?_⟩
  · let _ : Language.empty.foMorleyize.Structure Bool := falseFoMorleyStructure
    have hax := (Sentence.realize_alls _).1 (hmod.realize_of_mem _
      (mem_morleyizationAxioms_iff.2 (IsMorleyizationAxiom.imp
        (⊥ : Language.empty.BoundedFormula Empty 0) ⊥))) finZeroElim
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_rel, Term.realize_var,
      Sum.elim_inr, BoundedFormula.realize_imp] at hax
    exact (hax : False ↔ (False → False)).2 id
  · have hrel := congrArg (fun (S' : Language.empty.foMorleyize.Structure Bool) ↦
        S'.RelMap (foMorleyRel (⊤ : Language.empty.BoundedFormula Empty 0)) finZeroElim) heq
    change False =
      (⊤ : Language.empty.BoundedFormula Empty 0).Realize Empty.elim finZeroElim at hrel
    simp at hrel

/-- Sharpness witness for the `Π₂` complexity bound: `morleyizationAxioms Language.empty` contains
a sentence that is not `Π₁` (`BoundedFormula.IsPi 1`). -/
theorem exists_mem_morleyizationAxioms_not_isPi_one :
    ∃ σ ∈ morleyizationAxioms Language.empty, ¬ σ.IsPi 1 := by
  refine ⟨_, mem_morleyizationAxioms_iff.2 (IsMorleyizationAxiom.all₂
    (⊥ : Language.empty.BoundedFormula Empty 1)), fun hpi ↦ ?_⟩
  change BoundedFormula.IsPi 1 (∃' _) at hpi; rw [BoundedFormula.isPi_succ_def] at hpi
  rcases hpi with ⟨hsig⟩
  rw [BoundedFormula.isSigma_zero_iff] at hsig; exact BoundedFormula.not_ex_isQF _ hsig

end NontrivialWitnesses

end FirstOrder.Language
