module

public import PaperLib.ModelTheory.SequentialTheory.Hierarchy
public import PaperLib.ModelTheory.SequentialTheory.Sequential
public import PaperLib.ModelTheory.SequentialTheory.TarskiRosser

import TauCeti.ModelTheory.Semantics

/-!
# Iterated Compositional Truth Language, Stage Embeddings, and Coding Formulas

This module defines the $\omega$-iterated truth language hierarchy `ctOmegaLanguage L`, stage
sublanguages `ctStageLanguage L n`, `ComputableLanguage` instances preserving Gödel codes, and
the compositional coding formulas used by `PaperLib.ModelTheory.SequentialTheory.IteratedTruth`:

1. **$\omega$-Stage Language Hierarchy & `ComputableLanguage`**: `ctExtendRelations`,
   `ctExtendLanguage`, `ctStageLanguage`, `ctOmegaLanguage`, unary truth predicates `ctTruthPred`,
   embeddings `lhomBaseCtOmega` / `lhomCtStage`, `infinite_relations_ctOmegaLanguage`,
   `ctExtendStructure`, `exists_ctStageLanguage_of_sentence`, and `ComputableLanguage` instances.
2. **Coding & Truth Formulas**: `ctCode`, `ctSeqEntryFormula`, `ctSeqAtNumeral`,
   `ctHasCodeFormula`, `ctSatAtFormula`, `ctSeqExtendFormula`, `ctTruthFormula`, and
   `ctTruthSentence`, together with their semantic characterization lemmas.
3. **$\Sigma_n^*$ Depth Infrastructure**: `CtStarBounded` and sharp `sigmaStarDepth` / `piStarDepth`
   bounds for `SyntacticInterpretation` translations and compositional coding formulas.

## Main declarations

- `FirstOrder.Language.ctExtendRelations`, `FirstOrder.Language.ctExtendLanguage`,
  `FirstOrder.Language.ctStageLanguage`, `FirstOrder.Language.ctOmegaLanguage`,
  `FirstOrder.Language.ctTruthPred`, `FirstOrder.Language.lhomBaseCtOmega`,
  `FirstOrder.Language.lhomCtStage`, `FirstOrder.Language.infinite_relations_ctOmegaLanguage`,
  `FirstOrder.Language.ctExtendStructure`, `FirstOrder.Language.exists_ctStageLanguage_of_sentence`,
  `FirstOrder.Language.instComputableLanguageCtStage`,
  `FirstOrder.Language.instComputableLanguageCtOmega`.
- `FirstOrder.Language.ctCode`, `FirstOrder.Language.ctSeqEntryFormula`,
  `FirstOrder.Language.ctSeqAtNumeral`, `FirstOrder.Language.ctHasCodeFormula`,
  `FirstOrder.Language.ctSatAtFormula`, `FirstOrder.Language.ctSeqExtendFormula`,
  `FirstOrder.Language.ctTruthFormula`, `FirstOrder.Language.ctTruthSentence`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

/-! ### 1. $\omega$-Stage Language Hierarchy and `ComputableLanguage` Instances -/

section StageLanguage

universe u w

/-- Relation family extending `L.Relations` by an index type `Idx` at arity `1`. -/
abbrev ctExtendRelations (L : Language.{u, 0}) (Idx : Type) : ℕ → Type
  | 0 => L.Relations 0 | 1 => L.Relations 1 ⊕ Idx | k + 2 => L.Relations (k + 2)

/-- Language extending `L` by unary relation symbols indexed by `Idx`. -/
abbrev ctExtendLanguage (L : Language.{u, 0}) (Idx : Type) : Language.{u, 0} where
  Functions := L.Functions; Relations := ctExtendRelations L Idx

/-- Stage-$n$ language $\mathcal{L}_n$ extending `L` with truth predicates `T_1, ..., T_n`. -/
abbrev ctStageLanguage (L : Language.{u, 0}) (n : ℕ) : Language.{u, 0} :=
  ctExtendLanguage L (Fin n)

/-- Full $\omega$-stage language $\mathcal{L}_\omega$ extending `L` with `{T_{n+1} | n : ℕ}`. -/
abbrev ctOmegaLanguage (L : Language.{u, 0}) : Language.{u, 0} := ctExtendLanguage L ℕ

/-- Added unary relation symbol of `ctExtendLanguage L Idx` indexed by `x : Idx`. -/
abbrev ctExtendRel {L : Language.{u, 0}} {Idx : Type} (x : Idx) :
    (ctExtendLanguage L Idx).Relations 1 := Sum.inr x

/-- The $(n+1)$-st unary truth predicate $\mathsf{T}_{n+1}$ in `ctOmegaLanguage L`. -/
abbrev ctTruthPred (L : Language.{u, 0}) (n : ℕ) : (ctOmegaLanguage L).Relations 1 :=
  ctExtendRel n

/-- The $(j+1)$-st unary truth predicate in `ctStageLanguage L m`. -/
abbrev ctStageTruthPred (L : Language.{u, 0}) {m : ℕ} (j : Fin m) :
    (ctStageLanguage L m).Relations 1 := ctExtendRel j

/-- Functorial homomorphism `ctExtendLanguage L Idx₁ →ᴸ ctExtendLanguage L Idx₂`. -/
abbrev lhomCtExtend {L : Language.{u, 0}} {Idx₁ Idx₂ : Type} (f : Idx₁ → Idx₂) :
    ctExtendLanguage L Idx₁ →ᴸ ctExtendLanguage L Idx₂ where
  onFunction {_} g := g
  onRelation {k} r := match k, r with
    | 0, r => r | 1, .inl r => .inl r | 1, .inr x => .inr (f x) | _ + 2, r => r

/-- Canonical inclusion `L →ᴸ ctExtendLanguage L Idx`. -/
abbrev lhomCtExtendBase (L : Language.{u, 0}) (Idx : Type) : L →ᴸ ctExtendLanguage L Idx where
  onFunction {_} g := g
  onRelation {k} r := match k, r with | 0, r => r | 1, r => .inl r | _ + 2, r => r

/-- Canonical inclusion `L →ᴸ ctStageLanguage L n`. -/
abbrev lhomBaseCtStage (L : Language.{u, 0}) (n : ℕ) : L →ᴸ ctStageLanguage L n :=
  lhomCtExtendBase L (Fin n)

/-- Canonical inclusion `L →ᴸ ctOmegaLanguage L`. -/
abbrev lhomBaseCtOmega (L : Language.{u, 0}) : L →ᴸ ctOmegaLanguage L := lhomCtExtendBase L ℕ

/-- Canonical inclusion `ctStageLanguage L n →ᴸ ctOmegaLanguage L`. -/
abbrev lhomCtStage (L : Language.{u, 0}) (n : ℕ) : ctStageLanguage L n →ᴸ ctOmegaLanguage L :=
  lhomCtExtend Fin.val

/-- Canonical stage inclusion `ctStageLanguage L m →ᴸ ctStageLanguage L n` for `m ≤ n`. -/
abbrev lhomCtStageLE (L : Language.{u, 0}) {m n : ℕ} (h : m ≤ n) :
    ctStageLanguage L m →ᴸ ctStageLanguage L n := lhomCtExtend (Fin.castLE h)

/-- Injectivity of `lhomCtExtend f` whenever `f` is injective. -/
theorem lhomCtExtend_injective {L : Language.{u, 0}} {Idx₁ Idx₂ : Type} {f : Idx₁ → Idx₂}
    (hf : Function.Injective f) : (lhomCtExtend (L := L) f).Injective := by
  refine ⟨fun {_} _ _ h ↦ h, fun {k} r₁ r₂ h ↦ ?_⟩
  rcases k with _ | _ | k; · exact h
  · rcases r₁ with r₁ | x₁ <;> rcases r₂ with r₂ | x₂
    · exact congrArg Sum.inl (Sum.inl_injective h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (hf (Sum.inr_injective h))
  · exact h

/-- Injectivity of the stage inclusion `lhomCtStage L n`. -/
theorem lhomCtStage_injective (L : Language.{u, 0}) (n : ℕ) : (lhomCtStage L n).Injective :=
  lhomCtExtend_injective Fin.val_injective

/-- Functoriality of `lhomCtExtend` under composition. -/
@[simp] theorem lhomCtExtend_comp {L : Language.{u, 0}} {Idx₁ Idx₂ Idx₃ : Type}
    (f : Idx₁ → Idx₂) (g : Idx₂ → Idx₃) :
    (lhomCtExtend (L := L) g).comp (lhomCtExtend (L := L) f) = lhomCtExtend (g ∘ f) := by
  ext k x; · rfl
  · rcases k with _ | _ | k; · rfl
    · rcases x with x | x <;> rfl
    · rfl

/-- Compatibility of `lhomCtStage` with `lhomCtStageLE`. -/
theorem lhomCtStage_comp_lhomCtStageLE (L : Language.{u, 0}) {m n : ℕ} (h : m ≤ n) :
    (lhomCtStage L n).comp (lhomCtStageLE L h) = lhomCtStage L m := by
  rw [lhomCtStage, lhomCtStageLE, lhomCtExtend_comp]; rfl

/-- `ctOmegaLanguage L` always has infinitely many relation symbols. -/
theorem infinite_relations_ctOmegaLanguage (L : Language.{u, 0}) :
    Infinite (Σ k, (ctOmegaLanguage L).Relations k) :=
  Infinite.of_injective (fun n : ℕ ↦ ⟨1, ctTruthPred L n⟩) fun _ _ h ↦
    Sum.inr_injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

/-- Canonical expansion of an `L`-structure `M` to `ctExtendLanguage L Idx`. -/
@[instance_reducible]
def ctExtendStructure {L : Language.{u, 0}} {Idx : Type} (M : Type w) [L.Structure M]
    (P : Idx → M → Prop) : (ctExtendLanguage L Idx).Structure M where
  funMap f xs := Structure.funMap (L := L) f xs
  RelMap {k} r xs := match k, r with
    | 0, r₀ => @Structure.RelMap L M _ 0 r₀ xs
    | 1, .inl r₁ => @Structure.RelMap L M _ 1 r₁ xs
    | 1, .inr x => P x (xs 0) | k + 2, r₂ => @Structure.RelMap L M _ (k + 2) r₂ xs

/-- Simplification of `RelMap` on an added unary predicate `ctExtendRel x` in `ctExtendStructure`.
-/
@[simp] theorem ctExtendStructure_relMap_inr {L : Language.{u, 0}} {Idx : Type} (M : Type w)
    [L.Structure M] (P : Idx → M → Prop) (x : Idx) (xs : Fin 1 → M) :
    (ctExtendStructure M P).RelMap (ctExtendRel (L := L) x) xs ↔ P x (xs 0) := Iff.rfl

/-- `ctExtendStructure M P` is a canonical expansion of `M` along `lhomCtExtendBase L Idx`. -/
instance isExpansionOn_ctExtendStructure {L : Language.{u, 0}} {Idx : Type} (M : Type w)
    [L.Structure M] (P : Idx → M → Prop) :
    @LHom.IsExpansionOn L (ctExtendLanguage L Idx) (lhomCtExtendBase L Idx) M _
      (ctExtendStructure (L := L) M P) :=
  let _ := ctExtendStructure (L := L) M P
  ⟨fun _ _ ↦ rfl, fun {k} _ _ ↦ by rcases k with _ | _ | k <;> rfl⟩

/-- The reduct of `ctExtendStructure M P` along `lhomCtExtendBase L Idx` recovers
`‹L.Structure M›`. -/
theorem reduct_ctExtendStructure {L : Language.{u, 0}} {Idx : Type} (M : Type w) [L.Structure M]
    (P : Idx → M → Prop) :
    @LHom.reduct L (ctExtendLanguage L Idx) (lhomCtExtendBase L Idx) M
        (ctExtendStructure (L := L) M P) = ‹L.Structure M› :=
  @Structure.ext L M _ _ (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
    (funext fun k ↦ funext fun _ ↦ funext fun _ ↦ by rcases k with _ | _ | k <;> rfl)

/-- `lhomCtExtend f` is an expansion between `ctExtendStructure`s when `P₁` agrees with
`P₂ ∘ f`. -/
theorem isExpansionOn_ctExtend_of_comp {L : Language.{u, 0}} {Idx₁ Idx₂ : Type}
    (f : Idx₁ → Idx₂) (M : Type w) [L.Structure M] (P₁ : Idx₁ → M → Prop)
    (P₂ : Idx₂ → M → Prop) (hP : ∀ x a, P₁ x a ↔ P₂ (f x) a) :
    @LHom.IsExpansionOn (ctExtendLanguage L Idx₁) (ctExtendLanguage L Idx₂) (lhomCtExtend f) M
      (ctExtendStructure (L := L) M P₁) (ctExtendStructure (L := L) M P₂) := by
  let _ := ctExtendStructure (L := L) M P₁; let _ := ctExtendStructure (L := L) M P₂
  refine ⟨fun _ _ ↦ rfl, fun {k} r xs ↦ ?_⟩
  rcases k with _ | _ | k; · rfl
  · rcases r with r | x; · rfl
    · exact propext (hP x (xs 0)).symm
  · rfl

private def liftCtExtendTerm {L : Language.{u, 0}} {Idx₁ Idx₂ : Type} {α : Type*} :
    (ctExtendLanguage L Idx₁).Term α → (ctExtendLanguage L Idx₂).Term α
  | .var a => .var a | .func f ts => .func f (fun i ↦ liftCtExtendTerm (ts i))

private lemma lhomCtExtend_onTerm_lift {L : Language.{u, 0}} {Idx₁ Idx₂ : Type} {α : Type*}
    (f : Idx₁ → Idx₂) (t : (ctExtendLanguage L Idx₂).Term α) :
    (lhomCtExtend (L := L) f).onTerm (liftCtExtendTerm t) = t := by
  induction t with | var _ => rfl | func _ _ ih => simp [liftCtExtendTerm, LHom.onTerm, ih]

private lemma onBoundedFormula_ctRel {L : Language.{u, 0}} {α : Type*} {n k m : ℕ}
    (r₀ : (ctStageLanguage L n).Relations m) {r : (ctOmegaLanguage L).Relations m}
    (hr : (lhomCtStage L n).onRelation r₀ = r)
    (ts : Fin m → (ctOmegaLanguage L).Term (α ⊕ Fin k)) :
    (lhomCtStage L n).onBoundedFormula (.rel r₀ (fun i ↦ liftCtExtendTerm (ts i))) =
      BoundedFormula.rel r ts :=
  congrArg₂ BoundedFormula.rel hr (funext fun i ↦ lhomCtExtend_onTerm_lift Fin.val (ts i))

/-- Every `(ctOmegaLanguage L).BoundedFormula α k` factors through some `ctStageLanguage L n`. -/
theorem exists_ctStageLanguage_of_boundedFormula {L : Language.{u, 0}} {α : Type*} :
    ∀ {k : ℕ} (φ : (ctOmegaLanguage L).BoundedFormula α k),
      ∃ (n : ℕ) (φ₀ : (ctStageLanguage L n).BoundedFormula α k),
        (lhomCtStage L n).onBoundedFormula φ₀ = φ
  | _, .falsum => ⟨0, .falsum, rfl⟩
  | _, .equal t₁ t₂ => ⟨0, .equal (liftCtExtendTerm t₁) (liftCtExtendTerm t₂), by
      simp only [LHom.onBoundedFormula, lhomCtExtend_onTerm_lift]; rfl⟩
  | _, .rel (l := m) r ts => by
    rcases m with _ | _ | m
    · exact ⟨0, _, onBoundedFormula_ctRel (n := 0) r rfl ts⟩
    · rcases r with r | j
      · exact ⟨0, _, onBoundedFormula_ctRel (n := 0) (Sum.inl r) rfl ts⟩
      · exact ⟨j + 1, _, onBoundedFormula_ctRel (n := j + 1)
          (Sum.inr ⟨j, Nat.lt_succ_self j⟩) rfl ts⟩
    · exact ⟨0, _, onBoundedFormula_ctRel (n := 0) r rfl ts⟩
  | _, .imp φ₁ φ₂ => by
    obtain ⟨n₁, ψ₁, h₁⟩ := exists_ctStageLanguage_of_boundedFormula φ₁
    obtain ⟨n₂, ψ₂, h₂⟩ := exists_ctStageLanguage_of_boundedFormula φ₂
    refine ⟨max n₁ n₂, (lhomCtStageLE L (le_max_left n₁ n₂)).onBoundedFormula ψ₁ ⟹
      (lhomCtStageLE L (le_max_right n₁ n₂)).onBoundedFormula ψ₂, ?_⟩
    have hc₁ := congrFun (LHom.comp_onBoundedFormula (lhomCtStage L (max n₁ n₂))
      (lhomCtStageLE L (le_max_left n₁ n₂))) ψ₁
    have hc₂ := congrFun (LHom.comp_onBoundedFormula (lhomCtStage L (max n₁ n₂))
      (lhomCtStageLE L (le_max_right n₁ n₂))) ψ₂
    rw [lhomCtStage_comp_lhomCtStageLE] at hc₁ hc₂
    dsimp only [Function.comp_apply] at hc₁ hc₂
    change (lhomCtStage L _).onBoundedFormula _ ⟹ (lhomCtStage L _).onBoundedFormula _ = _
    rw [← hc₁, ← hc₂, h₁, h₂]
  | _, .all φ => let ⟨n, ψ, h⟩ := exists_ctStageLanguage_of_boundedFormula φ
      ⟨n, ψ.all, congrArg BoundedFormula.all h⟩

/-- Every `(ctOmegaLanguage L).Sentence` factors through `lhomCtStage L n` for some `n : ℕ`. -/
theorem exists_ctStageLanguage_of_sentence {L : Language.{u, 0}}
    (σ : (ctOmegaLanguage L).Sentence) :
    ∃ (n : ℕ) (σ₀ : (ctStageLanguage L n).Sentence),
      (lhomCtStage L n).onSentence σ₀ = σ :=
  exists_ctStageLanguage_of_boundedFormula σ

section ComputableStage

/-- Relation-symbol encoding for `ctExtendLanguage L Idx` given an index encoding
`enc : Idx → ℕ`. -/
def ctExtendEncodeRel (L : Language.{0, 0}) [ComputableLanguage L] {Idx : Type}
    (enc : Idx → ℕ) : ∀ {k : ℕ}, (ctExtendLanguage L Idx).Relations k → ℕ
  | 0, r => @ComputableLanguage.encodeRel L _ 0 r
  | 1, .inl r => 2 * @ComputableLanguage.encodeRel L _ 1 r
  | 1, .inr x => 2 * enc x + 1
  | k + 2, r => @ComputableLanguage.encodeRel L _ (k + 2) r

/-- Injectivity of `ctExtendEncodeRel L enc` whenever `enc` is injective. -/
theorem ctExtendEncodeRel_injective (L : Language.{0, 0}) [ComputableLanguage L]
    {Idx : Type} (enc : Idx → ℕ) (henc : Function.Injective enc) {k : ℕ} :
    Function.Injective (ctExtendEncodeRel L enc (k := k)) := by
  rcases k with _ | _ | k
  · exact @ComputableLanguage.encodeRel_injective L _ 0
  · rintro (r₁ | x₁) (r₂ | x₂) h <;> dsimp [ctExtendEncodeRel] at h
    · exact congrArg Sum.inl (@ComputableLanguage.encodeRel_injective L _ 1 _ _ (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (henc (by omega))
  · exact @ComputableLanguage.encodeRel_injective L _ (k + 2)

/-- Computability of the relation-code range of `ctExtendLanguage L Idx`. -/
theorem computablePred_ctExtendRelRange (L : Language.{0, 0}) [ComputableLanguage L]
    {Idx : Type} (enc : Idx → ℕ)
    (hrange : ComputablePred fun c : ℕ ↦ ∃ x : Idx, enc x = c) :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ r : (ctExtendLanguage L Idx).Relations p.1,
      ctExtendEncodeRel L enc r = p.2 := by
  classical
  have hrel := ComputableLanguage.computablePred_relRange (L := L)
  have hdiv2 : Computable fun p : ℕ × ℕ ↦ p.2 / 2 :=
    Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)
  have hmod2 : Computable fun p : ℕ × ℕ ↦ p.2 % 2 :=
    Primrec.nat_mod.to_comp.comp Computable.snd (Computable.const 2)
  have h1 : ComputablePred fun p : ℕ × ℕ ↦ p.1 = 1 ∧
      ((p.2 % 2 = 0 ∧ ∃ r : L.Relations 1, @ComputableLanguage.encodeRel L _ 1 r = p.2 / 2) ∨
       (p.2 % 2 = 1 ∧ ∃ x : Idx, enc x = p.2 / 2)) :=
    Computable.computablePred <| (Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const 1))
      (Primrec.or.to_comp.comp
        (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp hmod2 (Computable.const 0))
          (hrel.decide.comp ((Computable.const 1).pair hdiv2)))
        (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp hmod2 (Computable.const 1))
          (hrange.decide.comp hdiv2)))).of_eq fun _ ↦ by simp
  have hor : ComputablePred fun p : ℕ × ℕ ↦
      (p.1 = 1 ∧ ((p.2 % 2 = 0 ∧ ∃ r : L.Relations 1,
          @ComputableLanguage.encodeRel L _ 1 r = p.2 / 2) ∨
        (p.2 % 2 = 1 ∧ ∃ x : Idx, enc x = p.2 / 2))) ∨ (p.1 ≠ 1 ∧ relRange L p) :=
    Computable.computablePred ((Primrec.or.to_comp.comp h1.decide
      (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp
        (Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const 1))) hrel.decide)).of_eq
      fun _ ↦ by simp)
  refine hor.of_eq fun ⟨k, c⟩ ↦ ?_; rcases k with _ | _ | k
  · simp [ctExtendEncodeRel]
  · simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]; refine ⟨?_, ?_⟩
    · rintro (⟨_, r, _⟩ | ⟨_, x, _⟩)
      exacts [⟨.inl r, by dsimp [ctExtendEncodeRel]; omega⟩,
        ⟨.inr x, by dsimp [ctExtendEncodeRel]; omega⟩]
    · rintro ⟨r | x, hr⟩ <;> dsimp [ctExtendEncodeRel] at hr
      exacts [Or.inl ⟨by omega, r, by omega⟩, Or.inr ⟨by omega, x, by omega⟩]
  · simp [ctExtendEncodeRel]

/-- Constructive `ComputableLanguage` structure for `ctExtendLanguage L Idx`. -/
@[instance_reducible]
def computableLanguageCtExtend (L : Language.{0, 0}) [ComputableLanguage L] {Idx : Type}
    (enc : Idx → ℕ) (henc : Function.Injective enc)
    (hrange : ComputablePred fun c : ℕ ↦ ∃ x : Idx, enc x = c) :
    ComputableLanguage (ctExtendLanguage L Idx) where
  encodeFunc := @ComputableLanguage.encodeFunc L _
  encodeFunc_injective := @ComputableLanguage.encodeFunc_injective L _
  encodeRel := ctExtendEncodeRel L enc
  encodeRel_injective {k} := ctExtendEncodeRel_injective L enc henc (k := k)
  computablePred_funcRange := ComputableLanguage.computablePred_funcRange (L := L)
  computablePred_relRange := computablePred_ctExtendRelRange L enc hrange

/-- `ComputableLanguage` instance on `ctStageLanguage L n`. -/
@[no_expose]
instance instComputableLanguageCtStage (L : Language.{0, 0}) [ComputableLanguage L] (n : ℕ) :
    ComputableLanguage (ctStageLanguage L n) :=
  computableLanguageCtExtend L Fin.val Fin.val_injective <|
    (Computable.computablePred <| (Primrec.nat_lt.decide.to_comp.comp
      Computable.id (Computable.const n)).of_eq fun _ ↦ by simp).of_eq
      fun c ↦ ⟨fun h ↦ ⟨⟨c, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩

/-- `ComputableLanguage` instance on `ctOmegaLanguage L`. -/
@[no_expose]
instance instComputableLanguageCtOmega (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputableLanguage (ctOmegaLanguage L) :=
  computableLanguageCtExtend L _root_.id Function.injective_id <|
    (Computable.computablePred (p := fun _ : ℕ ↦ True) (Computable.const true)).of_eq
      fun c ↦ ⟨fun _ ↦ ⟨c, rfl⟩, fun _ ↦ trivial⟩

private lemma encodeTerm_lhomCtExtend {L : Language.{0, 0}} [ComputableLanguage L]
    {Idx₁ Idx₂ : Type} {enc₁ : Idx₁ → ℕ} {enc₂ : Idx₂ → ℕ}
    (h₁ : Function.Injective enc₁) (hr₁ : ComputablePred fun c ↦ ∃ x, enc₁ x = c)
    (h₂ : Function.Injective enc₂) (hr₂ : ComputablePred fun c ↦ ∃ x, enc₂ x = c)
    (f : Idx₁ → Idx₂) {α : Type*} [Encodable α] (t : (ctExtendLanguage L Idx₁).Term α) :
    @encodeTerm _ (computableLanguageCtExtend L enc₂ h₂ hr₂) α _
        ((lhomCtExtend f).onTerm t) =
      @encodeTerm _ (computableLanguageCtExtend L enc₁ h₁ hr₁) α _ t := by
  induction t with | var _ => rfl | func _ _ ih => simp only [LHom.onTerm, encodeTerm_func, ih]; rfl

private lemma encodeBoundedFormula_lhomCtExtend {L : Language.{0, 0}} [ComputableLanguage L]
    {Idx₁ Idx₂ : Type} {enc₁ : Idx₁ → ℕ} {enc₂ : Idx₂ → ℕ}
    (h₁ : Function.Injective enc₁) (hr₁ : ComputablePred fun c ↦ ∃ x, enc₁ x = c)
    (h₂ : Function.Injective enc₂) (hr₂ : ComputablePred fun c ↦ ∃ x, enc₂ x = c)
    (f : Idx₁ → Idx₂) (hf : ∀ x, enc₂ (f x) = enc₁ x) {α : Type*} [Encodable α] :
    ∀ {k : ℕ} (φ : (ctExtendLanguage L Idx₁).BoundedFormula α k),
      @encodeBoundedFormula _ (computableLanguageCtExtend L enc₂ h₂ hr₂) α _ k
          ((lhomCtExtend f).onBoundedFormula φ) =
        @encodeBoundedFormula _ (computableLanguageCtExtend L enc₁ h₁ hr₁) α _ k φ
  | _, .falsum => rfl
  | _, .equal t₁ t₂ => by
    change @encodeBoundedFormula _ (computableLanguageCtExtend L enc₂ h₂ hr₂) α _ _
        (.equal ((lhomCtExtend f).onTerm t₁) ((lhomCtExtend f).onTerm t₂)) = _
    simp only [encodeBoundedFormula_equal, encodeTerm_lhomCtExtend h₁ hr₁ h₂ hr₂ f]
  | _, .rel (l := m) r ts => by
    change @encodeBoundedFormula _ (computableLanguageCtExtend L enc₂ h₂ hr₂) α _ _
        (.rel ((lhomCtExtend f).onRelation r) (fun i ↦ (lhomCtExtend f).onTerm (ts i))) = _
    simp only [encodeBoundedFormula_rel, encodeTerm_lhomCtExtend h₁ hr₁ h₂ hr₂ f]; congr 1
    rcases m with _ | _ | m; · rfl
    · rcases r with r | x; · rfl
      · change @ctExtendEncodeRel L _ Idx₂ enc₂ 1 (.inr (f x)) =
          @ctExtendEncodeRel L _ Idx₁ enc₁ 1 (.inr x); simp only [ctExtendEncodeRel, hf]
    · rfl
  | _, .imp φ ψ => by
    simp only [LHom.onBoundedFormula, encodeBoundedFormula_imp,
      encodeBoundedFormula_lhomCtExtend h₁ hr₁ h₂ hr₂ f hf]
  | _, .all φ => by
    simp only [LHom.onBoundedFormula, encodeBoundedFormula_all,
      encodeBoundedFormula_lhomCtExtend h₁ hr₁ h₂ hr₂ f hf]

/-- `lhomCtStage L n` preserves `encodeBoundedFormula`. -/
@[simp] theorem encodeBoundedFormula_lhomCtStage {L : Language.{0, 0}} [ComputableLanguage L]
    {n : ℕ} {α : Type*} [Encodable α] {k : ℕ}
    (φ : (ctStageLanguage L n).BoundedFormula α k) :
    encodeBoundedFormula ((lhomCtStage L n).onBoundedFormula φ) = encodeBoundedFormula φ :=
  encodeBoundedFormula_lhomCtExtend Fin.val_injective _ Function.injective_id _ Fin.val
    (fun _ ↦ rfl) φ

/-- `lhomCtStage L n` preserves `encodeSentence`. -/
@[simp] theorem encodeSentence_lhomCtStage {L : Language.{0, 0}} [ComputableLanguage L]
    {n : ℕ} (σ : (ctStageLanguage L n).Sentence) :
    encodeSentence ((lhomCtStage L n).onSentence σ) = encodeSentence σ :=
  encodeBoundedFormula_lhomCtStage σ

end ComputableStage

end StageLanguage

/-! ### 2. Compositional Coding Formulas and Semantic Realization API -/

section CodingFormulas

universe w
variable {L : Language.{0, 0}}

/-- Disambiguated Gödel code `Nat.pair k (encodeBoundedFormula φ)` of `φ`. -/
def ctCode [ComputableLanguage L] {n k : ℕ}
    (φ : (ctStageLanguage L n).BoundedFormula Empty k) : ℕ :=
  Nat.pair k (encodeBoundedFormula φ)

/-- Definitional equation unfolding `ctCode`. -/
theorem ctCode_def [ComputableLanguage L] {n k : ℕ}
    (φ : (ctStageLanguage L n).BoundedFormula Empty k) :
    ctCode φ = Nat.pair k (encodeBoundedFormula φ) := rfl

/-- Recover the free-variable arity from `ctCode`. -/
theorem ctCode_eq_fst [ComputableLanguage L] {n k₁ k₂ : ℕ}
    {φ₁ : (ctStageLanguage L n).BoundedFormula Empty k₁}
    {φ₂ : (ctStageLanguage L n).BoundedFormula Empty k₂} (h : ctCode φ₁ = ctCode φ₂) :
    k₁ = k₂ := (Nat.pair_eq_pair.mp h).1

/-- Injectivity of `ctCode` on formulas of the same arity. -/
@[simp] theorem ctCode_inj_same [ComputableLanguage L] {n k : ℕ}
    {φ₁ φ₂ : (ctStageLanguage L n).BoundedFormula Empty k} :
    ctCode φ₁ = ctCode φ₂ ↔ φ₁ = φ₂ := by
  simp [ctCode_def, Nat.pair_eq_pair]

/-- Functionalized sequence-lookup formula (`&0 = y, &1 = i, &2 = w`). -/
def ctSeqEntryFormula (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : (ctOmegaLanguage L).BoundedFormula Empty 3 :=
  let seqω := extSeqFormula (I.onLHom (lhomBaseCtOmega L))
    ((lhomBaseCtOmega L).onBoundedFormula β)
  seqω ⊓ ∀' (seqω.substBound ![&3, &1, &2] ⟹ (&3 =' &0))

/-- Definitional equation unfolding `ctSeqEntryFormula`. -/
theorem ctSeqEntryFormula_def (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) :
    ctSeqEntryFormula I β =
      let seqω :=
        extSeqFormula (I.onLHom (lhomBaseCtOmega L)) ((lhomBaseCtOmega L).onBoundedFormula β)
      seqω ⊓ ∀' (seqω.substBound ![&3, &1, &2] ⟹ (&3 =' &0)) := rfl

/-- Sequence-lookup formula at numeral index `j` (`&0 = y, &1 = w`). -/
def ctSeqAtNumeral (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (j : ℕ) : (ctOmegaLanguage L).BoundedFormula Empty 2 :=
  ∃' (((I.onLHom (lhomBaseCtOmega L)).numeralFormula j).substBound ![&2] ⊓
    (ctSeqEntryFormula I β).substBound ![&0, &2, &1])

/-- Definitional equation unfolding `ctSeqAtNumeral`. -/
theorem ctSeqAtNumeral_def (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (j : ℕ) :
    ctSeqAtNumeral I β j =
      ∃' (((I.onLHom (lhomBaseCtOmega L)).numeralFormula j).substBound ![&2] ⊓
        (ctSeqEntryFormula I β).substBound ![&0, &2, &1]) := rfl

/-- Pair-code relation asserting that sequence `z` (`&1`) codes `(c, w)` (`&0 = w`). -/
def ctHasCodeFormula (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (c : ℕ) : (ctOmegaLanguage L).BoundedFormula Empty 2 :=
  ∃' (((I.onLHom (lhomBaseCtOmega L)).numeralFormula c).substBound ![&2] ⊓
    (ctSeqAtNumeral I β 0).substBound ![&2, &1] ⊓ (ctSeqAtNumeral I β 1).substBound ![&0, &1])

/-- Definitional equation unfolding `ctHasCodeFormula`. -/
theorem ctHasCodeFormula_def (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (c : ℕ) :
    ctHasCodeFormula I β c =
      ∃' (((I.onLHom (lhomBaseCtOmega L)).numeralFormula c).substBound ![&2] ⊓
        (ctSeqAtNumeral I β 0).substBound ![&2, &1] ⊓
        (ctSeqAtNumeral I β 1).substBound ![&0, &1]) := rfl

/-- Compositional satisfaction formula $\mathrm{Sat}_{n+1}(c, w)$ (`&0 = w`). -/
def ctSatAtFormula (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (n c : ℕ) : (ctOmegaLanguage L).BoundedFormula Empty 1 :=
  ∃' (ctHasCodeFormula I β c ⊓ Relations.boundedFormula (ctTruthPred L n) ![&1])

/-- Definitional equation unfolding `ctSatAtFormula`. -/
theorem ctSatAtFormula_def (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (n c : ℕ) :
    ctSatAtFormula I β n c =
      ∃' (ctHasCodeFormula I β c ⊓ Relations.boundedFormula (ctTruthPred L n) ![&1]) := rfl

/-- One-step sequence-extension formula (`&0 = w, &1 = x, &2 = w'`). -/
def ctSeqExtendFormula (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (k : ℕ) : (ctOmegaLanguage L).BoundedFormula Empty 3 :=
  (ctSeqAtNumeral I β k).substBound ![&1, &2] ⊓
    listInf (List.ofFn fun i : Fin k ↦
      ∀' ((ctSeqAtNumeral I β i.1).substBound ![&3, &0] ⇔
        (ctSeqAtNumeral I β i.1).substBound ![&3, &2]))

/-- Definitional equation unfolding `ctSeqExtendFormula`. -/
theorem ctSeqExtendFormula_def (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (k : ℕ) :
    ctSeqExtendFormula I β k =
      (ctSeqAtNumeral I β k).substBound ![&1, &2] ⊓
        listInf (List.ofFn fun i : Fin k ↦
          ∀' ((ctSeqAtNumeral I β i.1).substBound ![&3, &0] ⇔
            (ctSeqAtNumeral I β i.1).substBound ![&3, &2])) := rfl

/-- Unary truth predicate formula `τ_{n+1}(x)` (`&0 = x`). -/
def ctTruthFormula (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (n : ℕ) : (ctOmegaLanguage L).BoundedFormula Empty 1 :=
  let Iω := I.onLHom (lhomBaseCtOmega L)
  ∃' ∃' ∃' ((Iω.numeralFormula 0).substBound ![&1] ⊓
    relabelVars (fun _ ↦ Sum.inr (2 : Fin 4)) Iω.domFormula ⊓
    (Iω.translateFormula false pairFormula).substBound ![&1, &0, &2] ⊓
    (ctSeqAtNumeral I β 0).substBound ![&2, &3] ⊓
    (ctSeqAtNumeral I β 1).substBound ![&1, &3] ⊓
    Relations.boundedFormula (ctTruthPred L n) ![&3])

/-- Definitional equation unfolding `ctTruthFormula`. -/
theorem ctTruthFormula_def (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (n : ℕ) :
    ctTruthFormula I β n =
      let Iω := I.onLHom (lhomBaseCtOmega L)
      ∃' ∃' ∃' ((Iω.numeralFormula 0).substBound ![&1] ⊓
        relabelVars (fun _ ↦ Sum.inr (2 : Fin 4)) Iω.domFormula ⊓
        (Iω.translateFormula false pairFormula).substBound ![&1, &0, &2] ⊓
        (ctSeqAtNumeral I β 0).substBound ![&2, &3] ⊓
        (ctSeqAtNumeral I β 1).substBound ![&1, &3] ⊓
        Relations.boundedFormula (ctTruthPred L n) ![&3]) := rfl

/-- Sentence expressing `τ_{n+1}(⌜φ⌝_I)` for a `ctStageLanguage L n`-sentence `φ`. -/
def ctTruthSentence [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (n : ℕ) (φ : (ctStageLanguage L n).Sentence) :
    (ctOmegaLanguage L).Sentence :=
  (I.onLHom (lhomBaseCtOmega L)).atNumeral (ctTruthFormula I β n) (encodeSentence φ)

/-- Definitional equation unfolding `ctTruthSentence`. -/
theorem ctTruthSentence_def [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (n : ℕ) (φ : (ctStageLanguage L n).Sentence) :
    ctTruthSentence I β n φ =
      (I.onLHom (lhomBaseCtOmega L)).atNumeral (ctTruthFormula I β n) (encodeSentence φ) := rfl

private lemma realize_subst1' {L' : Language} {M : Type w} [L'.Structure M] {k : ℕ}
    (φ : L'.BoundedFormula Empty 1) (t : L'.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2' {L' : Language} {M : Type w} [L'.Structure M] {k : ℕ}
    (φ : L'.BoundedFormula Empty 2) (t₀ t₁ : L'.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3' {L' : Language} {M : Type w} [L'.Structure M] {k : ℕ}
    (φ : L'.BoundedFormula Empty 3) (t₀ t₁ t₂ : L'.Term (Empty ⊕ Fin k))
    (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

/-- Semantic characterization of `ctSeqEntryFormula`. -/
theorem realize_ctSeqEntryFormula_iff {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} [(ctOmegaLanguage L).Structure M] (y i w : M) :
    (ctSeqEntryFormula I β).Realize Empty.elim ![y, i, w] ↔
      (extSeqFormula (I.onLHom (lhomBaseCtOmega L))
          ((lhomBaseCtOmega L).onBoundedFormula β)).Realize Empty.elim ![y, i, w] ∧
        ∀ y' : M, (extSeqFormula (I.onLHom (lhomBaseCtOmega L))
          ((lhomBaseCtOmega L).onBoundedFormula β)).Realize Empty.elim ![y', i, w] → y' = y := by
  change ((_ ⊓ ∀' (_ ⟹ (&3 =' &0)))).Realize Empty.elim ![y, i, w] ↔ _
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_bdEqual, realize_subst3']; rfl

/-- Semantic characterization of `ctSeqAtNumeral`. -/
theorem realize_ctSeqAtNumeral_iff {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {Q : Type*} [(ctOmegaLanguage L).Structure M]
    [Language.arithmetic.Structure Q] {π : M → Q}
    (hIω : (I.onLHom (lhomBaseCtOmega L)).Interprets M Q π) (j : ℕ) (y w : M) :
    (ctSeqAtNumeral I β j).Realize Empty.elim ![y, w] ↔
      ∃ im ∈ (I.onLHom (lhomBaseCtOmega L)).domSet M, π im = evalNumeral Q j ∧
        (ctSeqEntryFormula I β).Realize Empty.elim ![y, im, w] := by
  change (∃' (_ ⊓ _)).Realize Empty.elim ![y, w] ↔ _
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1',
    realize_subst3', (I.onLHom (lhomBaseCtOmega L)).realize_numeralFormula_iff hIω j, and_assoc]
  rfl

/-- Functionality (uniqueness of decoded value) for `ctSeqAtNumeral`. -/
theorem ctSeqAtNumeral_unique {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {Q : Type*} [(ctOmegaLanguage L).Structure M]
    [Language.arithmetic.Structure Q] {π : M → Q}
    (hIω : (I.onLHom (lhomBaseCtOmega L)).Interprets M Q π) {j : ℕ} {y₁ y₂ w : M}
    (h₁ : (ctSeqAtNumeral I β j).Realize Empty.elim ![y₁, w])
    (h₂ : (ctSeqAtNumeral I β j).Realize Empty.elim ![y₂, w]) : y₁ = y₂ := by
  obtain ⟨im₁, him₁, hπ₁, he₁⟩ := (realize_ctSeqAtNumeral_iff hIω j y₁ w).mp h₁
  obtain ⟨im₂, him₂, hπ₂, he₂⟩ := (realize_ctSeqAtNumeral_iff hIω j y₂ w).mp h₂
  have hseq₁ := ((realize_ctSeqEntryFormula_iff y₁ im₁ w).mp he₁).2 y₂
  have hseq₂ := ((realize_ctSeqEntryFormula_iff y₂ im₂ w).mp he₂).1
  exact (hseq₁ ((realize_extSeqFormula_congr hIω him₁ him₂
    (hπ₁.trans hπ₂.symm)).mpr hseq₂)).symm

/-- Semantic characterization of `ctHasCodeFormula`. -/
theorem realize_ctHasCodeFormula_iff {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {Q : Type*} [(ctOmegaLanguage L).Structure M]
    [Language.arithmetic.Structure Q] {π : M → Q}
    (hIω : (I.onLHom (lhomBaseCtOmega L)).Interprets M Q π) (c : ℕ) (w z : M) :
    (ctHasCodeFormula I β c).Realize Empty.elim ![w, z] ↔
      ∃ cm ∈ (I.onLHom (lhomBaseCtOmega L)).domSet M, π cm = evalNumeral Q c ∧
        (ctSeqAtNumeral I β 0).Realize Empty.elim ![cm, z] ∧
        (ctSeqAtNumeral I β 1).Realize Empty.elim ![w, z] := by
  change (∃' (_ ⊓ _ ⊓ _)).Realize Empty.elim ![w, z] ↔ _
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1',
    realize_subst2', (I.onLHom (lhomBaseCtOmega L)).realize_numeralFormula_iff hIω c, and_assoc]
  rfl

/-- Semantic characterization of `ctSatAtFormula`. -/
theorem realize_ctSatAtFormula_iff {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} [(ctOmegaLanguage L).Structure M]
    (n c : ℕ) (w : M) :
    (ctSatAtFormula I β n c).Realize Empty.elim ![w] ↔
      ∃ z : M, (ctHasCodeFormula I β c).Realize Empty.elim ![w, z] ∧
        Structure.RelMap (ctTruthPred L n) ![z] := by
  change (∃' (_ ⊓ Relations.boundedFormula (ctTruthPred L n) ![&1])).Realize Empty.elim ![w] ↔
    _
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_rel]
  exact exists_congr fun z ↦ and_congr (iff_of_eq <| congrArg _ (funext fun i ↦ by
    fin_cases i <;> rfl)) (iff_of_eq <| congrArg (Structure.RelMap _) (funext fun i ↦ by
    fin_cases i; rfl))

/-- Semantic characterization of `ctSeqExtendFormula`. -/
theorem realize_ctSeqExtendFormula_iff {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} [(ctOmegaLanguage L).Structure M]
    (k : ℕ) (w x w' : M) :
    (ctSeqExtendFormula I β k).Realize Empty.elim ![w, x, w'] ↔
      (ctSeqAtNumeral I β k).Realize Empty.elim ![x, w'] ∧
      ∀ i : Fin k, ∀ y : M, (ctSeqAtNumeral I β i.1).Realize Empty.elim ![y, w] ↔
        (ctSeqAtNumeral I β i.1).Realize Empty.elim ![y, w'] := by
  change (_ ⊓ listInf _).Realize Empty.elim ![w, x, w'] ↔ _
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_listInf, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_subst2']; rfl

/-- Finite tuple coding via `ctSeqAtNumeral` in any nonempty model of a sequential
`ctOmegaLanguage L`-theory. -/
theorem exists_seqCode_ctSeqAtNumeral {T : (ctOmegaLanguage L).Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia (I.onLHom (lhomBaseCtOmega L))
      ((lhomBaseCtOmega L).onBoundedFormula β))
    {M : Type w} [Nonempty M] [(ctOmegaLanguage L).Structure M] [M ⊨ T]
    {k : ℕ} (xs : Fin k → M) :
    ∃ w : M, ∀ i : Fin k, (ctSeqAtNumeral I β i.1).Realize Empty.elim ![xs i, w] := by
  let hV := hSeq.interpretsVia_robinsonQ.validIn_of_models M
  let _ : Language.arithmetic.Structure _ := hV.quotientStructure
  obtain ⟨w, hw⟩ := exists_seqCode_of_tuple hSeq xs
  refine ⟨w, fun i ↦ ?_⟩
  obtain ⟨im, him, him_eq⟩ := hV.interprets_quotient.surjOn_dom (evalNumeral _ i.1)
  exact (realize_ctSeqAtNumeral_iff hV.interprets_quotient i.1 (xs i) w).mpr
    ⟨im, him, him_eq, (realize_ctSeqEntryFormula_iff (xs i) im w).mpr
      ⟨(hw i im him him_eq (xs i)).mpr rfl, fun y' hy' ↦ (hw i im him him_eq y').mp hy'⟩⟩

/-- Semantic characterization of `ctTruthFormula` under an interpretation `hIω`. -/
theorem realize_ctTruthFormula_iff {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {Q : Type*} [(ctOmegaLanguage L).Structure M]
    [Language.arithmetic.Structure Q] {π : M → Q}
    (hIω : (I.onLHom (lhomBaseCtOmega L)).Interprets M Q π) (n : ℕ) {x : M}
    (hx : x ∈ (I.onLHom (lhomBaseCtOmega L)).domSet M) :
    (ctTruthFormula I β n).Realize Empty.elim ![x] ↔
      ∃ z₀ c₀ z : M, z₀ ∈ (I.onLHom (lhomBaseCtOmega L)).domSet M ∧
        π z₀ = evalNumeral Q 0 ∧ c₀ ∈ (I.onLHom (lhomBaseCtOmega L)).domSet M ∧
        pairFormula.Realize Empty.elim ![π z₀, π x, π c₀] ∧
        (ctSeqAtNumeral I β 0).Realize Empty.elim ![c₀, z] ∧
        (ctSeqAtNumeral I β 1).Realize Empty.elim ![z₀, z] ∧
        Structure.RelMap (ctTruthPred L n) ![z] := by
  let Iω := I.onLHom (lhomBaseCtOmega L)
  change (∃' ∃' ∃' _).Realize Empty.elim ![x] ↔ _
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1',
    realize_subst2', realize_subst3', BoundedFormula.realize_relabelVars,
    BoundedFormula.realize_rel, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine exists₃_congr fun z₀ c₀ z ↦ ?_
  have hsnoc4 : Fin.snoc (Fin.snoc (Fin.snoc ![x] z₀) c₀) z = ![x, z₀, c₀, z] := by
    ext i; fin_cases i <;> rfl
  rw [hsnoc4]
  have h0 : ![x, z₀, c₀, z] 0 = x := rfl; have h1 : ![x, z₀, c₀, z] 1 = z₀ := rfl
  have h2 : ![x, z₀, c₀, z] 2 = c₀ := rfl; have h3 : ![x, z₀, c₀, z] 3 = z := rfl
  have hdom_c₀ : Iω.domFormula.Realize (Sum.elim Empty.elim ![x, z₀, c₀, z] ∘
      fun _ ↦ Sum.inr 2) default ↔ c₀ ∈ Iω.domSet M := by
    rw [SyntacticInterpretation.mem_domSet_iff]; rfl
  have hrel_z : (Structure.RelMap (ctTruthPred L n) fun i : Fin 1 ↦
      Term.realize (Sum.elim Empty.elim ![x, z₀, c₀, z])
        ((![Term.var (Sum.inr 3)] : Fin 1 → (ctOmegaLanguage L).Term (Empty ⊕ Fin 4)) i)) ↔
      Structure.RelMap (ctTruthPred L n) ![z] :=
    iff_of_eq <| congrArg (Structure.RelMap (ctTruthPred L n))
      (funext fun i ↦ by fin_cases i; rfl)
  rw [h0, h1, h2, h3, hdom_c₀, hrel_z, Iω.realize_numeralFormula_iff hIω 0]
  simp only [and_assoc]
  have hp : ∀ hz₀ : z₀ ∈ Iω.domSet M, ∀ hc₀ : c₀ ∈ Iω.domSet M,
      (Iω.translateFormula false pairFormula).Realize Empty.elim ![z₀, x, c₀] ↔
        pairFormula.Realize Empty.elim ![π z₀, π x, π c₀] := fun hz₀ hc₀ ↦ by
    rw [Iω.realize_translateFormula_iff hIω pairFormula false (v := Empty.elim) (fun a ↦ a.elim)
      (xs := ![z₀, x, c₀]) (fun i ↦ by fin_cases i <;> assumption)]
    exact iff_of_eq <| congr_arg₂ pairFormula.Realize (funext fun e ↦ e.elim)
      (funext fun i ↦ by fin_cases i <;> rfl)
  exact ⟨fun ⟨hz₀, hπz₀, hc₀, hpair, hs0, hs1, hT⟩ ↦
      ⟨hz₀, hπz₀, hc₀, (hp hz₀ hc₀).mp hpair, hs0, hs1, hT⟩,
    fun ⟨hz₀, hπz₀, hc₀, hpair, hs0, hs1, hT⟩ ↦
      ⟨hz₀, hπz₀, hc₀, (hp hz₀ hc₀).mpr hpair, hs0, hs1, hT⟩⟩

end CodingFormulas

/-! ### 3. $\Sigma_n^*$ Depth Infrastructure for Interpretations and Coding Formulas -/

section ComplexityHelpers

variable {L : Language.{0, 0}}

/-- Predicate asserting that `domFormula`, `eqFormula`, and `funFormula` of an arithmetic
interpretation `I` all have `sigmaStarDepth ≤ d` and `piStarDepth ≤ d`. -/
def CtStarBounded {L' : Language} (I : L'.SyntacticInterpretation Language.arithmetic)
    (d : ℕ) : Prop :=
  (sigmaStarDepth I.domFormula ≤ d ∧ piStarDepth I.domFormula ≤ d) ∧
  (sigmaStarDepth I.eqFormula ≤ d ∧ piStarDepth I.eqFormula ≤ d) ∧
  (∀ {r} (f : Language.arithmetic.Functions r),
    sigmaStarDepth (I.funFormula f) ≤ d ∧ piStarDepth (I.funFormula f) ≤ d)

/-- `sigmaStarDepth` and `piStarDepth` differ by at most `1`. -/
theorem ctStarDepth_bound {L' : Language} {α : Type*} {k : ℕ} (φ : L'.BoundedFormula α k) :
    sigmaStarDepth φ ≤ piStarDepth φ + 1 ∧ piStarDepth φ ≤ sigmaStarDepth φ + 1 := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => simp
  | imp _ _ _ _ => simp only [sigmaStarDepth_imp, piStarDepth_imp]; omega
  | all _ _ => simp only [sigmaStarDepth_all, piStarDepth_all]; omega

/-- Language homomorphisms preserve `sigmaStarDepth` and `piStarDepth`. -/
theorem ctStarDepth_onBoundedFormula {L₁ L₂ : Language} (g : L₁ →ᴸ L₂) {α : Type*} :
    ∀ {k : ℕ} (φ : L₁.BoundedFormula α k),
      sigmaStarDepth (g.onBoundedFormula φ) = sigmaStarDepth φ ∧
      piStarDepth (g.onBoundedFormula φ) = piStarDepth φ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => ⟨rfl, rfl⟩
  | _, .imp φ ψ => by
    have i₁ := ctStarDepth_onBoundedFormula g φ; have i₂ := ctStarDepth_onBoundedFormula g ψ
    simp only [LHom.onBoundedFormula, sigmaStarDepth_imp, piStarDepth_imp, i₁.1, i₁.2, i₂.1,
      i₂.2, and_self]
  | _, .all φ => by
    have ih := ctStarDepth_onBoundedFormula g φ
    simp only [LHom.onBoundedFormula, sigmaStarDepth_all, piStarDepth_all, ih.2, and_self]

/-- Bound-variable substitution preserves `sigmaStarDepth` and `piStarDepth`. -/
theorem ctStarDepth_substBound {L' : Language} {α : Type*} {n m : ℕ}
    (φ : L'.BoundedFormula α n) (σ : Fin n → L'.Term (α ⊕ Fin m)) :
    sigmaStarDepth (φ.substBound σ) = sigmaStarDepth φ ∧
      piStarDepth (φ.substBound σ) = piStarDepth φ := by
  induction φ generalizing m with
  | falsum | equal _ _ | rel _ _ => exact ⟨rfl, rfl⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change sigmaStarDepth (φ₁.substBound σ ⟹ φ₂.substBound σ) = _ ∧
      piStarDepth (φ₁.substBound σ ⟹ φ₂.substBound σ) = _
    simp only [sigmaStarDepth_imp, piStarDepth_imp, (ih₁ σ).1, (ih₁ σ).2,
      (ih₂ σ).1, (ih₂ σ).2, and_self]
  | all φ ih =>
    change sigmaStarDepth (BoundedFormula.all (φ.substBound _)) = _ ∧
      piStarDepth (BoundedFormula.all (φ.substBound _)) = _
    simp only [sigmaStarDepth_all, piStarDepth_all, (ih _).2, and_self]

/-- `relabelVars` does not increase `sigmaStarDepth` or `piStarDepth`. -/
theorem ctStarDepth_relabelVars_le {L' : Language} {α δ : Type*} {k : ℕ}
    (g : δ → α ⊕ Fin k) (φ : L'.BoundedFormula δ 0) :
    sigmaStarDepth (relabelVars g φ) ≤ sigmaStarDepth φ ∧
      piStarDepth (relabelVars g φ) ≤ piStarDepth φ :=
  ⟨(isSigmaStar_iff _ _).mp <| by
      rw [relabelVars_def]; exact (((isSigmaStar_iff _ _).2 le_rfl).relabel g).castLE,
   (isPiStar_iff _ _).mp <| by
      rw [relabelVars_def]; exact (((isPiStar_iff _ _).2 le_rfl).relabel g).castLE⟩

/-- Prefixing `exs` preserves bounds `(s, s + 1)` on `(sigmaStarDepth, piStarDepth)` for
`1 ≤ s`. -/
theorem ctStarDepth_exs_le {L' : Language} {α : Type*} {s : ℕ} (hs : 1 ≤ s) :
    ∀ {k : ℕ} (φ : L'.BoundedFormula α k),
      sigmaStarDepth φ ≤ s → piStarDepth φ ≤ s + 1 →
      sigmaStarDepth φ.exs ≤ s ∧ piStarDepth φ.exs ≤ s + 1
  | 0, _, hσ, hπ => ⟨hσ, hπ⟩
  | _ + 1, φ, _, _ => ctStarDepth_exs_le hs φ.ex
      (by simp only [sigmaStarDepth_ex]; omega) (by simp only [piStarDepth_ex]; omega)

/-- Prefixing `alls` preserves bounds `(d + 1, d)` on `(sigmaStarDepth, piStarDepth)` for
`1 ≤ d`. -/
theorem ctStarDepth_alls_le {L' : Language} {α : Type*} {d : ℕ} (hd : 1 ≤ d) :
    ∀ {k : ℕ} (φ : L'.BoundedFormula α k),
      sigmaStarDepth φ ≤ d + 1 → piStarDepth φ ≤ d →
      sigmaStarDepth φ.alls ≤ d + 1 ∧ piStarDepth φ.alls ≤ d
  | 0, _, hσ, hπ => ⟨hσ, hπ⟩
  | _ + 1, φ, _, _ => ctStarDepth_alls_le hd φ.all
      (by simp only [sigmaStarDepth_all]; omega) (by simp only [piStarDepth_all]; omega)

/-- Conjunction `listInf (List.ofFn f)` inherits componentwise `(sigmaStarDepth, piStarDepth)`
bounds. -/
theorem ctStarDepth_listInf_ofFn_le {L' : Language} {α : Type*} {r k : ℕ} (a b : ℕ)
    (f : Fin r → L'.BoundedFormula α k)
    (hf : ∀ i : Fin r, sigmaStarDepth (f i) ≤ a ∧ piStarDepth (f i) ≤ b) :
    sigmaStarDepth (listInf (List.ofFn f)) ≤ a ∧ piStarDepth (listInf (List.ofFn f)) ≤ b := by
  suffices h : ∀ fs : List (L'.BoundedFormula α k),
      (∀ ψ ∈ fs, sigmaStarDepth ψ ≤ a ∧ piStarDepth ψ ≤ b) →
      sigmaStarDepth (listInf fs) ≤ a ∧ piStarDepth (listInf fs) ≤ b from
    h (List.ofFn f) fun _ hψ ↦ let ⟨i, hi⟩ := List.mem_ofFn.mp hψ; hi ▸ hf i
  intro fs hfs; induction fs with
  | nil => simp
  | cons ψ fs ih =>
    have hψ := hfs ψ List.mem_cons_self
    have ih' := ih fun θ hθ ↦ hfs θ (List.mem_cons_of_mem ψ hθ)
    simp only [listInf_cons, sigmaStarDepth_inf, piStarDepth_inf]; omega

private lemma ctStarDepth_termFormulaEx_le {L' : Language}
    {I : L'.SyntacticInterpretation Language.arithmetic} {d : ℕ} (hI : CtStarBounded I d)
    {γ : Type*} (t : Language.arithmetic.Term γ) :
    sigmaStarDepth (I.termFormulaEx t) ≤ max 1 d ∧
      piStarDepth (I.termFormulaEx t) ≤ max 1 d + 1 := by
  induction t with
  | var x =>
    rw [SyntacticInterpretation.termFormulaEx_var]
    have h := ctStarDepth_relabelVars_le (L' := L') (α := γ ⊕ Fin 1) (k := 0)
      (Fin.cases (Sum.inl (Sum.inl x)) fun _ ↦ Sum.inl (Sum.inr 0)) I.eqFormula
    have heq := hI.2.1; omega
  | @func r f ts ih =>
    rw [SyntacticInterpretation.termFormulaEx_func]
    have hl := ctStarDepth_listInf_ofFn_le (max 1 d) (max 1 d + 1) (fun i : Fin r ↦
      relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
        relabelVars (Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr i))
          (I.termFormulaEx (ts i))) fun i ↦ by
      have hd := ctStarDepth_relabelVars_le (α := γ ⊕ Fin 1) (k := r)
        (fun _ ↦ Sum.inr i) I.domFormula
      have ht := ctStarDepth_relabelVars_le (α := γ ⊕ Fin 1) (k := r)
        (Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr i)) (I.termFormulaEx (ts i))
      have hdom := hI.1; have hi := ih i; simp only [sigmaStarDepth_inf, piStarDepth_inf]; omega
    have hf := ctStarDepth_relabelVars_le (α := γ ⊕ Fin 1) (k := r)
      (Sum.elim (fun i ↦ Sum.inr i) fun _ ↦ Sum.inl (Sum.inr 0)) (I.funFormula f)
    have hff := hI.2.2 f
    refine ctStarDepth_exs_le (le_max_left 1 d) _ ?_ ?_ <;>
    · simp only [sigmaStarDepth_inf, piStarDepth_inf]; omega

private lemma ctStarDepth_tupleGuard_le {L' : Language}
    {I : L'.SyntacticInterpretation Language.arithmetic} {d : ℕ} (hI : CtStarBounded I d)
    {γ : Type*} {r : ℕ} (ts : Fin r → Language.arithmetic.Term γ) :
    sigmaStarDepth (listInf (List.ofFn fun i : Fin r ↦
      relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
        relabelVars (Sum.elim Sum.inl (fun _ ↦ Sum.inr i)) (I.termFormulaEx (ts i)))) ≤
      max 1 d ∧
    piStarDepth (listInf (List.ofFn fun i : Fin r ↦
      relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
        relabelVars (Sum.elim Sum.inl (fun _ ↦ Sum.inr i)) (I.termFormulaEx (ts i)))) ≤
      max 1 d + 1 :=
  ctStarDepth_listInf_ofFn_le (max 1 d) (max 1 d + 1) _ fun i ↦ by
    have hd := ctStarDepth_relabelVars_le (α := γ) (k := r) (fun _ ↦ Sum.inr i) I.domFormula
    have hm := ctStarDepth_termFormulaEx_le hI (ts i)
    have ht := ctStarDepth_relabelVars_le (α := γ) (k := r)
      (Sum.elim Sum.inl (fun _ ↦ Sum.inr i)) (I.termFormulaEx (ts i))
    have hdom := hI.1; simp only [sigmaStarDepth_inf, piStarDepth_inf]; omega

private lemma ctStarDepth_tupleFormulaEx_le {L' : Language}
    {I : L'.SyntacticInterpretation Language.arithmetic} {d : ℕ} (hI : CtStarBounded I d)
    {γ : Type*} {r : ℕ} (ts : Fin r → Language.arithmetic.Term γ)
    {θ : L'.BoundedFormula (Fin r) 0} (hθ : sigmaStarDepth θ ≤ d ∧ piStarDepth θ ≤ d) :
    sigmaStarDepth (I.tupleFormulaEx ts θ) ≤ max 1 d ∧
      piStarDepth (I.tupleFormulaEx ts θ) ≤ max 1 d + 1 := by
  rw [SyntacticInterpretation.tupleFormulaEx_def]
  have hl := ctStarDepth_tupleGuard_le hI ts
  have hθ' := ctStarDepth_relabelVars_le (α := γ) (k := r) Sum.inr θ
  refine ctStarDepth_exs_le (le_max_left 1 d) _ ?_ ?_ <;>
  · simp only [sigmaStarDepth_inf, piStarDepth_inf]; omega

private lemma ctStarDepth_tupleFormulaAll_le {L' : Language}
    {I : L'.SyntacticInterpretation Language.arithmetic} (hI : CtStarBounded I 0)
    {γ : Type*} {r : ℕ} (ts : Fin r → Language.arithmetic.Term γ)
    {θ : L'.BoundedFormula (Fin r) 0} (hθ : sigmaStarDepth θ ≤ 0 ∧ piStarDepth θ ≤ 0) :
    piStarDepth (I.tupleFormulaAll ts θ) ≤ 1 := by
  rw [SyntacticInterpretation.tupleFormulaAll_def]
  have hl := ctStarDepth_tupleGuard_le hI ts
  have hθ' := ctStarDepth_relabelVars_le (α := γ) (k := r) Sum.inr θ
  suffices h : ∀ {m : ℕ} (ψ : L'.BoundedFormula γ m),
      piStarDepth ψ ≤ 1 → piStarDepth ψ.alls ≤ 1
    from h _ (by simp only [piStarDepth_imp]; omega)
  intro m ψ hψ; induction m with
  | zero => exact hψ | succ _ ih => exact ih _ (by simp only [piStarDepth_all]; omega)

/-- Depth bound for `I.numeralFormula j` under `CtStarBounded I d`. -/
theorem ctStarDepth_numeralFormula_le {L' : Language}
    {I : L'.SyntacticInterpretation Language.arithmetic} {d : ℕ} (hI : CtStarBounded I d)
    (j : ℕ) :
    sigmaStarDepth (I.numeralFormula j) ≤ max 1 d ∧
      piStarDepth (I.numeralFormula j) ≤ max 1 d + 1 := by
  rw [SyntacticInterpretation.numeralFormula_def]
  erw [SyntacticInterpretation.translateFormula_equal_false]
  have hd := ctStarDepth_relabelVars_le (α := Empty) (k := 1)
    (fun _ ↦ Sum.inr (0 : Fin 1)) I.domFormula
  have ht := ctStarDepth_tupleFormulaEx_le hI
    (Fin.cases (&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) fun _ ↦ ↑j) hI.2.1
  have hr := ctStarDepth_relabelVars_le (α := Empty) (k := 1) _root_.id
    (I.tupleFormulaEx (Fin.cases (&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) fun _ ↦ ↑j)
      I.eqFormula)
  have hdom := hI.1; simp only [sigmaStarDepth_inf, piStarDepth_inf]; omega

/-- Pushforward along `g : L₁ →ᴸ L₂` preserves `CtStarBounded`. -/
theorem ctStarDepth_onLHom_bound {L₁ L₂ : Language} (g : L₁ →ᴸ L₂)
    {I : L₁.SyntacticInterpretation Language.arithmetic} {d : ℕ} (hI : CtStarBounded I d) :
    CtStarBounded (I.onLHom g) d :=
  ⟨by rw [SyntacticInterpretation.onLHom_domFormula]
      have h := ctStarDepth_onBoundedFormula g I.domFormula; have hdom := hI.1; omega,
   by rw [SyntacticInterpretation.onLHom_eqFormula]
      have h := ctStarDepth_onBoundedFormula g I.eqFormula; have heq := hI.2.1; omega,
   fun f ↦ by
      rw [SyntacticInterpretation.onLHom_funFormula]
      have h := ctStarDepth_onBoundedFormula g (I.funFormula f); have hf := hI.2.2 f; omega⟩

/-- Depth bound for `ctSeqAtNumeral I β j`. -/
theorem ctStarDepth_ctSeqAtNumeral_le {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {d s : ℕ} (hI : CtStarBounded I d)
    (hs1 : 1 ≤ s) (hds : d ≤ s) (hβ : sigmaStarDepth β ≤ s) (j : ℕ) :
    sigmaStarDepth (ctSeqAtNumeral I β j) ≤ s + 1 ∧
      piStarDepth (ctSeqAtNumeral I β j) ≤ s + 2 := by
  have hIω := ctStarDepth_onLHom_bound (lhomBaseCtOmega L) hI
  have hnum := ctStarDepth_numeralFormula_le hIω j
  have hseq : sigmaStarDepth (extSeqFormula (I.onLHom (lhomBaseCtOmega L))
        ((lhomBaseCtOmega L).onBoundedFormula β)) ≤ s ∧
      piStarDepth (extSeqFormula (I.onLHom (lhomBaseCtOmega L))
        ((lhomBaseCtOmega L).onBoundedFormula β)) ≤ s + 1 := by
    rw [extSeqFormula_def]
    have hd1 := ctStarDepth_relabelVars_le (α := Empty) (k := 4)
      (fun _ ↦ Sum.inr (3 : Fin 4)) (I.onLHom (lhomBaseCtOmega L)).domFormula
    have he1 := ctStarDepth_relabelVars_le (α := Empty) (k := 4)
      (Fin.cases (Sum.inr (3 : Fin 4)) fun _ ↦ Sum.inr 1) (I.onLHom (lhomBaseCtOmega L)).eqFormula
    have hβω := ctStarDepth_onBoundedFormula (lhomBaseCtOmega L) β
    have hsub := ctStarDepth_substBound ((lhomBaseCtOmega L).onBoundedFormula β)
      (m := 4) ![&0, &3, &2]
    have hdomω := hIω.1; have heqω := hIω.2.1
    simp only [sigmaStarDepth_ex, piStarDepth_ex, sigmaStarDepth_inf]; omega
  have hentry : sigmaStarDepth (ctSeqEntryFormula I β) ≤ s + 1 ∧
      piStarDepth (ctSeqEntryFormula I β) ≤ s + 1 := by
    dsimp only [ctSeqEntryFormula]
    have hsub := ctStarDepth_substBound (extSeqFormula (I.onLHom (lhomBaseCtOmega L))
      ((lhomBaseCtOmega L).onBoundedFormula β)) (m := 4) ![&3, &1, &2]
    simp only [sigmaStarDepth_inf, piStarDepth_inf, sigmaStarDepth_all, piStarDepth_all,
      piStarDepth_imp, piStarDepth_bdEqual]; omega
  dsimp only [ctSeqAtNumeral]
  have hs1' := ctStarDepth_substBound ((I.onLHom (lhomBaseCtOmega L)).numeralFormula j)
    (m := 3) ![&2]
  have hs2' := ctStarDepth_substBound (ctSeqEntryFormula I β) (m := 3) ![&0, &2, &1]
  simp only [sigmaStarDepth_ex, piStarDepth_ex, sigmaStarDepth_inf]; omega

/-- Depth bound for `ctSatAtFormula I β n c`. -/
theorem ctStarDepth_ctSatAtFormula_le {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {d s : ℕ} (hI : CtStarBounded I d)
    (hs1 : 1 ≤ s) (hds : d ≤ s) (hβ : sigmaStarDepth β ≤ s) (n c : ℕ) :
    sigmaStarDepth (ctSatAtFormula I β n c) ≤ s + 1 ∧
      piStarDepth (ctSatAtFormula I β n c) ≤ s + 2 := by
  have hnum := ctStarDepth_numeralFormula_le (ctStarDepth_onLHom_bound (lhomBaseCtOmega L) hI) c
  have h0 := ctStarDepth_ctSeqAtNumeral_le hI hs1 hds hβ 0
  have h1 := ctStarDepth_ctSeqAtNumeral_le hI hs1 hds hβ 1
  have hcode : sigmaStarDepth (ctHasCodeFormula I β c) ≤ s + 1 := by
    dsimp only [ctHasCodeFormula]
    have hs0 := ctStarDepth_substBound ((I.onLHom (lhomBaseCtOmega L)).numeralFormula c)
      (m := 3) ![&2]
    have hs1' := ctStarDepth_substBound (ctSeqAtNumeral I β 0) (m := 3) ![&2, &1]
    have hs2' := ctStarDepth_substBound (ctSeqAtNumeral I β 1) (m := 3) ![&0, &1]
    simp only [sigmaStarDepth_ex, sigmaStarDepth_inf]; omega
  dsimp only [ctSatAtFormula]
  simp only [sigmaStarDepth_ex, piStarDepth_ex, sigmaStarDepth_inf,
    show sigmaStarDepth (Relations.boundedFormula (ctTruthPred L n) ![&1]) = 0 by
      change sigmaStarDepth (BoundedFormula.rel _ _) = 0; simp]
  omega

/-- Quantifier-free formulas have `sigmaStarDepth ≤ 0` and `piStarDepth ≤ 0`. -/
theorem isQF_ctStarDepth_le_zero {L' : Language} {α : Type*} {k : ℕ}
    {φ : L'.BoundedFormula α k} (h : φ.IsQF) :
    sigmaStarDepth φ ≤ 0 ∧ piStarDepth φ ≤ 0 :=
  ⟨((sigmaStarDepth_eq_zero_iff φ).2 h).le, ((piStarDepth_eq_zero_iff φ).2 h).le⟩

/-- Quantifier-free interpretations satisfy `CtStarBounded I 0`. -/
theorem ctStarBounded_of_isQF {L' : Language}
    {I : L'.SyntacticInterpretation Language.arithmetic} (hI : I.IsQF) : CtStarBounded I 0 :=
  ⟨isQF_ctStarDepth_le_zero hI.dom_isQF, isQF_ctStarDepth_le_zero hI.eq_isQF,
    fun f ↦ isQF_ctStarDepth_le_zero (hI.fun_isQF f)⟩

/-- Translation of a quantifier-free arithmetic formula along a quantifier-free interpretation has
`sigmaStarDepth ≤ 1` (at `false`) and `piStarDepth ≤ 1` (at `true`). -/
theorem ctStarDepth_translateFormula_of_isQF {L' : Language}
    {I : L'.SyntacticInterpretation Language.arithmetic} (hI : CtStarBounded I 0)
    (hrel : ∀ {r} (R : Language.arithmetic.Relations r),
      sigmaStarDepth (I.relFormula R) ≤ 0 ∧ piStarDepth (I.relFormula R) ≤ 0) :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k), φ.IsQF →
      sigmaStarDepth (I.translateFormula false φ) ≤ 1 ∧
      piStarDepth (I.translateFormula true φ) ≤ 1
  | _, .falsum, _ => by simp
  | k, .equal t₁ t₂, _ => by
    rw [SyntacticInterpretation.translateFormula_equal_false,
      SyntacticInterpretation.translateFormula_equal_true]
    have h1 := ctStarDepth_tupleFormulaEx_le hI (r := 2) (Fin.cases t₁ fun _ ↦ t₂) hI.2.1
    have h2 := ctStarDepth_tupleFormulaAll_le hI (r := 2) (Fin.cases t₁ fun _ ↦ t₂) hI.2.1
    have h1' := ctStarDepth_relabelVars_le (α := Empty) (k := k) _root_.id
      (I.tupleFormulaEx (Fin.cases t₁ fun _ ↦ t₂) I.eqFormula)
    have h2' := ctStarDepth_relabelVars_le (α := Empty) (k := k) _root_.id
      (I.tupleFormulaAll (Fin.cases t₁ fun _ ↦ t₂) I.eqFormula)
    exact ⟨by omega, by omega⟩
  | k, .rel R ts, _ => by
    rw [SyntacticInterpretation.translateFormula_rel_false,
      SyntacticInterpretation.translateFormula_rel_true]
    have h1 := ctStarDepth_tupleFormulaEx_le hI ts (hrel R)
    have h2 := ctStarDepth_tupleFormulaAll_le hI ts (hrel R)
    have h1' := ctStarDepth_relabelVars_le (α := Empty) (k := k) _root_.id
      (I.tupleFormulaEx ts (I.relFormula R))
    have h2' := ctStarDepth_relabelVars_le (α := Empty) (k := k) _root_.id
      (I.tupleFormulaAll ts (I.relFormula R))
    exact ⟨by omega, by omega⟩
  | _, .imp φ₁ φ₂, h => by
    have h12 : φ₁.IsQF ∧ φ₂.IsQF := by
      cases h with | of_isAtomic ha => cases ha | imp a b => exact ⟨a, b⟩
    have ih₁ := ctStarDepth_translateFormula_of_isQF hI hrel φ₁ h12.1
    have ih₂ := ctStarDepth_translateFormula_of_isQF hI hrel φ₂ h12.2
    rw [SyntacticInterpretation.translateFormula_imp, SyntacticInterpretation.translateFormula_imp]
    simp only [Bool.not_false, Bool.not_true, sigmaStarDepth_imp, piStarDepth_imp]; omega

/-- Every arithmetic interpretation `I` satisfies `CtStarBounded I d` for some finite `d : ℕ`. -/
theorem exists_arithInterp_ctStarBounded
    (I : L.SyntacticInterpretation Language.arithmetic) : ∃ d : ℕ, CtStarBounded I d := by
  let b {γ : Type} (φ : L.BoundedFormula γ 0) := max (sigmaStarDepth φ) (piStarDepth φ)
  let df := max (max (b (I.funFormula Arithmetic.zeroFunc)) (b (I.funFormula Arithmetic.oneFunc)))
    (max (b (I.funFormula Arithmetic.addFunc)) (b (I.funFormula Arithmetic.mulFunc)))
  have hm : ∀ x y z : ℕ, max x y ≤ z → x ≤ z ∧ y ≤ z :=
    fun _ _ _ h ↦ ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩
  refine ⟨max (b I.domFormula) (max (b I.eqFormula) df),
    hm _ _ _ (le_max_left _ _), hm _ _ _ (le_trans (le_max_left _ _) (le_max_right _ _)),
    fun {r} f ↦ ?_⟩
  have hdf : df ≤ max (b I.domFormula) (max (b I.eqFormula) df) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  rcases f with f | f
  · cases f
    exacts [hm _ _ _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hdf)),
      hm _ _ _ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hdf)),
      hm _ _ _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hdf)),
      hm _ _ _ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdf))]
  · exact f.elim

end ComplexityHelpers

end FirstOrder.Language
