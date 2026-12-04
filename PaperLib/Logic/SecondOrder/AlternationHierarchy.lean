/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Fagin.Ordered
public import CslibFrontier.Logics.FirstOrder.Ordered.Query
public import CslibFrontier.Logics.SecondOrder.Basic
public import CslibFrontier.Logics.SecondOrder.Existential
import CslibFrontier.Logics.SecondOrder.Projection

/-!
# Second-Order Alternation Hierarchy and Prenex Normal Form

This module formalizes the prenex second-order quantifier alternation hierarchy (`Σ¹_k`, `Π¹_k`)
over Mathlib's `FirstOrder.Language` and `Cslib.Logic.SO` / `Cslib.Logic.ESO`, proves that every
second-order sentence is equivalent to a prenex sentence (`exists_prenex_of_so`), and establishes
substructure closure for prenex sentences whose first-order matrix is closed under embeddings
(`PrenexSentence.realize_of_embedding_downward`).

## Main definitions

* `PaperLib.Logic.SecondOrder.PrenexSentence`: prenex second-order sentences `PrenexSentence q k L`
  with `k` alternating blocks of relation quantifiers (`q = true` for `Σ¹_k`, `q = false` for
  `Π¹_k`).
* `PaperLib.Logic.SecondOrder.PrenexSentence.Realize`,
  `PaperLib.Logic.SecondOrder.PrenexSentence.neg`,
  `PaperLib.Logic.SecondOrder.PrenexSentence.toSO`: semantics, duality, and embedding into `SO`.
* `PaperLib.Logic.SecondOrder.PrenexSentence.swapSum`: language-homomorphism swap of the two
  rightmost summands of `(L₁.sum L₂).sum L₃`.
* `PaperLib.Logic.SecondOrder.Sigma1Definable`, `PaperLib.Logic.SecondOrder.Pi1Definable`:
  `Σ¹_k`- and `Π¹_k`-definability on finite structures.
* `PaperLib.Logic.SecondOrder.OrderedSigma1Definable`,
  `PaperLib.Logic.SecondOrder.OrderedPi1Definable`: ordered `Σ¹_k`- and `Π¹_k`-definability.

## Main results

* `PaperLib.Logic.SecondOrder.exists_prenex_of_so`: every `SO.Sentence` is equivalent on all
  structures to a prenex second-order sentence.
* `PaperLib.Logic.SecondOrder.PrenexSentence.realize_of_embedding_downward`: every prenex
  second-order sentence whose first-order matrix is closed under embeddings is itself closed under
  embeddings (substructures).

## References

* R. Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*, in:
  *Complexity of Computation*, SIAM–AMS Proceedings, vol. 7, 1974, pp. 43–73.
* L. J. Stockmeyer, *The polynomial-time hierarchy*, Theoretical Computer Science 3 (1976),
  1–22. DOI: `10.1016/0304-3975(76)90061-X`.
* N. Immerman, *Descriptive Complexity*, Springer, 1999, Chapter 7.
  DOI: `10.1007/978-1-4612-0539-5`.
-/

public section

namespace PaperLib.Logic.SecondOrder

open FirstOrder Language Structure CategoryTheory
open Cslib.Logic

universe u v w w'

/-! ### Prenex second-order sentences -/

/-- A prenex second-order sentence with `k` alternating blocks of relation quantifiers over `L`,
starting with `∃` when `q = true` (`Σ¹_k`) and `∀` when `q = false` (`Π¹_k`). -/
inductive PrenexSentence : Bool → ℕ → Language.{u, v} → Type (max (u + 1) (v + 1)) where
  /-- First-order sentence matrix (`0` second-order blocks). -/
  | matrix {q : Bool} {L : Language.{u, v}} (φ : L.Sentence) : PrenexSentence q 0 L
  /-- Prepend one finite block of relation quantifiers (`∃` if `q`, `∀` if `!q`). -/
  | block {q : Bool} {k : ℕ} {L : Language.{u, v}} {Var : Type} [Finite Var]
      (arity : Var → ℕ)
      (body : PrenexSentence (!q) k (L.sum (ESO.varLanguage arity))) :
      PrenexSentence q (k + 1) L

namespace PrenexSentence

/-- Satisfaction of a prenex second-order sentence in a structure `M`. -/
@[expose]
def Realize : {q : Bool} → {k : ℕ} → {L : Language.{u, v}} →
    PrenexSentence q k L → (M : Type w) → [L.Structure M] → Prop
  | _, _, _, .matrix φ, M, _ => M ⊨ φ
  | true, _, _, @block _ _ _ _ _ arity body, M, _ =>
      ∃ R : ∀ i, Set (Fin (arity i) → M),
        @Realize _ _ _ body M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R))
  | false, _, _, @block _ _ _ _ _ arity body, M, _ =>
      ∀ R : ∀ i, Set (Fin (arity i) → M),
        @Realize _ _ _ body M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R))

@[simp]
theorem realize_matrix {q : Bool} {L : Language.{u, v}} (φ : L.Sentence)
    (M : Type w) [L.Structure M] : (matrix (q := q) φ).Realize M ↔ M ⊨ φ := Iff.rfl

theorem realize_block_true {k : ℕ} {L : Language.{u, v}} {Var : Type} [Finite Var]
    (arity : Var → ℕ) (body : PrenexSentence false k (L.sum (ESO.varLanguage arity)))
    (M : Type w) [L.Structure M] :
    (block (q := true) arity body).Realize M ↔
      ∃ R : ∀ i, Set (Fin (arity i) → M),
        @Realize _ _ _ body M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) :=
  Iff.rfl

theorem realize_block_false {k : ℕ} {L : Language.{u, v}} {Var : Type} [Finite Var]
    (arity : Var → ℕ) (body : PrenexSentence true k (L.sum (ESO.varLanguage arity)))
    (M : Type w) [L.Structure M] :
    (block (q := false) arity body).Realize M ↔
      ∀ R : ∀ i, Set (Fin (arity i) → M),
        @Realize _ _ _ body M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) :=
  Iff.rfl

/-- Negation swaps the outermost quantifier polarity and negates the matrix. -/
def neg : {q : Bool} → {k : ℕ} → {L : Language.{u, v}} →
    PrenexSentence q k L → PrenexSentence (!q) k L
  | _, _, _, .matrix φ => .matrix (∼φ)
  | _, _, _, @block _ _ _ _ _ arity body => .block arity body.neg

@[simp]
theorem realize_neg {q : Bool} {k : ℕ} {L : Language.{u, v}} (Φ : PrenexSentence q k L)
    (M : Type w) [L.Structure M] : Φ.neg.Realize M ↔ ¬ Φ.Realize M := by
  induction Φ generalizing M with
  | matrix φ => exact Sentence.realize_not M
  | @block q _ _ _ _ arity body ih =>
    cases q
    · simp only [neg, Realize]
      constructor
      · rintro ⟨R, hR⟩ hall
        let _ := ESO.varLanguage.structure R
        exact (ih M).mp hR (hall R)
      · intro hnot
        by_contra hall
        push Not at hall
        apply hnot
        intro R
        let _ := ESO.varLanguage.structure R
        by_contra hR
        exact hall R ((ih M).mpr hR)
    · simp only [neg, Realize]
      constructor
      · intro hall ⟨R, hR⟩
        let _ := ESO.varLanguage.structure R
        exact (ih M).mp (hall R) hR
      · intro hnot R
        let _ := ESO.varLanguage.structure R
        exact (ih M).mpr fun hR => hnot ⟨R, hR⟩

/-- Embed a prenex second-order sentence into `Cslib.Logic.SO.Sentence`. -/
def toSO : {q : Bool} → {k : ℕ} → {L : Language.{u, v}} →
    PrenexSentence q k L → SO.Sentence L
  | _, _, _, .matrix φ => .ofFirstOrder φ
  | true, _, _, @block _ _ _ _ _ arity body => SO.BoundedFormula.exRel arity body.toSO
  | false, _, _, @block _ _ _ _ _ arity body =>
      SO.BoundedFormula.allRel inferInstance arity body.toSO

theorem realize_toSO {q : Bool} {k : ℕ} {L : Language.{u, v}} (Φ : PrenexSentence q k L)
    (M : Type w) [L.Structure M] : Φ.toSO.Realize M ↔ Φ.Realize M := by
  induction Φ generalizing M with
  | matrix φ => rfl
  | @block q _ _ _ _ arity body ih =>
    cases q
    · exact forall_congr' fun R => let _ := ESO.varLanguage.structure R; ih M
    · change (SO.BoundedFormula.exRel arity body.toSO).Realize default default ↔ _
      rw [SO.BoundedFormula.realize_exRel]
      exact exists_congr fun R => let _ := ESO.varLanguage.structure R; ih M

/-- Embed an existential second-order sentence as a `Σ¹_1` prenex sentence. -/
def ofESO {L : Language.{u, v}} (Φ : ESO.Sentence L) : PrenexSentence true 1 L :=
  .block Φ.arity (.matrix Φ.matrix)

@[simp]
theorem realize_ofESO {L : Language.{u, v}} (Φ : ESO.Sentence L)
    (M : Type w) [L.Structure M] : (ofESO Φ).Realize M ↔ Φ.Realize M := Iff.rfl

/-- Extract the underlying `ESO.Sentence` from a `Σ¹_1` prenex sentence. -/
def toESO {L : Language.{u, v}} : PrenexSentence true 1 L → ESO.Sentence L
  | @block _ _ _ Var _ arity (.matrix φ) => ⟨Var, arity, φ⟩

@[simp]
theorem realize_toESO {L : Language.{u, v}} (Φ : PrenexSentence true 1 L)
    (M : Type w) [L.Structure M] : Φ.toESO.Realize M ↔ Φ.Realize M := by
  cases Φ with
  | @block _ _ _ _ _ arity body =>
    cases body with
    | matrix φ => rfl

/-- Map a prenex sentence along a language homomorphism. -/
def mapLHom {q : Bool} {k : ℕ} {L L' : Language.{u, v}} (f : L →ᴸ L') :
    PrenexSentence q k L → PrenexSentence q k L'
  | .matrix φ => .matrix (f.onSentence φ)
  | @block _ _ _ _ _ arity body => .block arity (body.mapLHom (LHom.sumMap f (LHom.id _)))

theorem realize_mapLHom {q : Bool} {k : ℕ} {L L' : Language.{u, v}} (f : L →ᴸ L')
    (Φ : PrenexSentence q k L) (M : Type w) [L.Structure M] {S' : L'.Structure M}
    [@LHom.IsExpansionOn L L' f M _ S'] :
    @PrenexSentence.Realize q k L' (Φ.mapLHom f) M S' ↔ Φ.Realize M := by
  induction Φ generalizing L' M with
  | matrix φ => exact LHom.realize_onSentence M f φ
  | @block q _ _ _ _ arity body ih =>
    cases q
    · refine forall_congr' fun R => ?_
      let _ := ESO.varLanguage.structure R
      exact ih (LHom.sumMap f (LHom.id _)) M
    · refine exists_congr fun R => ?_
      let _ := ESO.varLanguage.structure R
      exact ih (LHom.sumMap f (LHom.id _)) M

/-- Conjoin a first-order sentence with a prenex second-order sentence without increasing
alternation depth (using the fact that the relation space is always nonempty). -/
def andFO {q : Bool} {k : ℕ} {L : Language.{u, v}} (θ : L.Sentence) :
    PrenexSentence q k L → PrenexSentence q k L
  | .matrix φ => .matrix (θ ⊓ φ)
  | @block _ _ _ _ _ arity body => .block arity (body.andFO (LHom.sumInl.onSentence θ))

@[simp]
theorem realize_andFO {q : Bool} {k : ℕ} {L : Language.{u, v}} (θ : L.Sentence)
    (Φ : PrenexSentence q k L) (M : Type w) [L.Structure M] :
    (Φ.andFO θ).Realize M ↔ (M ⊨ θ) ∧ Φ.Realize M := by
  induction Φ generalizing M with
  | matrix φ => exact Sentence.realize_inf M
  | @block q _ _ _ _ arity body ih =>
    cases q
    · simp only [andFO, Realize]
      have hsub : ∀ R : ∀ i, Set (Fin (arity i) → M),
          @Realize _ _ _ (body.andFO (LHom.sumInl.onSentence θ)) M
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) ↔
          (M ⊨ θ) ∧ @Realize _ _ _ body M
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) := by
        intro R
        let _ := ESO.varLanguage.structure R
        rw [ih (LHom.sumInl.onSentence θ) M, LHom.realize_onSentence]
      simp_rw [hsub]
      exact ⟨fun h => ⟨(h fun _ => ∅).1, fun R => (h R).2⟩, fun ⟨hθ, h⟩ R => ⟨hθ, h R⟩⟩
    · simp only [andFO, Realize]
      have hsub : ∀ R : ∀ i, Set (Fin (arity i) → M),
          @Realize _ _ _ (body.andFO (LHom.sumInl.onSentence θ)) M
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) ↔
          (M ⊨ θ) ∧ @Realize _ _ _ body M
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) := by
        intro R
        let _ := ESO.varLanguage.structure R
        rw [ih (LHom.sumInl.onSentence θ) M, LHom.realize_onSentence]
      simp_rw [hsub]
      exact exists_and_left

/-- Disjoin a first-order sentence with a prenex second-order sentence without increasing
alternation depth. -/
def orFO {q : Bool} {k : ℕ} {L : Language.{u, v}} (θ : L.Sentence) :
    PrenexSentence q k L → PrenexSentence q k L
  | .matrix φ => .matrix (θ ⊔ φ)
  | @block _ _ _ _ _ arity body => .block arity (body.orFO (LHom.sumInl.onSentence θ))

@[simp]
theorem realize_orFO {q : Bool} {k : ℕ} {L : Language.{u, v}} (θ : L.Sentence)
    (Φ : PrenexSentence q k L) (M : Type w) [L.Structure M] :
    (Φ.orFO θ).Realize M ↔ (M ⊨ θ) ∨ Φ.Realize M := by
  induction Φ generalizing M with
  | matrix φ => exact Sentence.realize_sup M
  | @block q _ _ _ _ arity body ih =>
    cases q
    · simp only [orFO, Realize]
      have hsub : ∀ R : ∀ i, Set (Fin (arity i) → M),
          @Realize _ _ _ (body.orFO (LHom.sumInl.onSentence θ)) M
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) ↔
          (M ⊨ θ) ∨ @Realize _ _ _ body M
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) := by
        intro R
        let _ := ESO.varLanguage.structure R
        rw [ih (LHom.sumInl.onSentence θ) M, LHom.realize_onSentence]
      simp_rw [hsub]
      exact ⟨fun h => Classical.byCases Or.inl fun hn => .inr fun R => (h R).resolve_left hn,
        fun h R => h.imp_right fun h' => h' R⟩
    · simp only [orFO, Realize]
      have hsub : ∀ R : ∀ i, Set (Fin (arity i) → M),
          @Realize _ _ _ (body.orFO (LHom.sumInl.onSentence θ)) M
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) ↔
          (M ⊨ θ) ∨ @Realize _ _ _ body M
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) := by
        intro R
        let _ := ESO.varLanguage.structure R
        rw [ih (LHom.sumInl.onSentence θ) M, LHom.realize_onSentence]
      simp_rw [hsub]
      exact ⟨fun ⟨R, hR⟩ => hR.imp_right fun h => ⟨R, h⟩,
        fun h => h.elim (fun hθ => ⟨fun _ => ∅, .inl hθ⟩) fun ⟨R, hR⟩ => ⟨R, .inr hR⟩⟩

/-- Merge an outer relation block of the same polarity into the first block of a prenex sentence. -/
def project {q : Bool} {k : ℕ} {L : Language.{u, v}} {ι₀ : Type} [Finite ι₀] {ar₀ : ι₀ → ℕ} :
    PrenexSentence q (k + 1) (L.sum (ESO.varLanguage ar₀)) → PrenexSentence q (k + 1) L
  | @block _ _ _ _ _ ar₁ body => .block (Sum.elim ar₀ ar₁) (body.mapLHom ESO.varLanguage.sumAssoc)

theorem realize_project {q : Bool} {k : ℕ} {L : Language.{u, v}} {ι₀ : Type} [Finite ι₀]
    {ar₀ : ι₀ → ℕ} (Φ : PrenexSentence q (k + 1) (L.sum (ESO.varLanguage ar₀)))
    (M : Type w) [L.Structure M] :
    Φ.project.Realize M ↔
      if q then
        ∃ R₀ : ∀ i, Set (Fin (ar₀ i) → M),
          @Realize _ _ _ Φ M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R₀))
      else
        ∀ R₀ : ∀ i, Set (Fin (ar₀ i) → M),
          @Realize _ _ _ Φ M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R₀)) := by
  cases Φ with
  | @block _ _ _ _ _ ar₁ body =>
    cases q
    · simp only [project, Realize, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h R₀ R₁
        let _ := ESO.varLanguage.structure R₀
        let _ := ESO.varLanguage.structure R₁
        let _ := ESO.varLanguage.structure (arity := Sum.elim ar₀ ar₁) (Sum.rec R₀ R₁)
        have := ESO.varLanguage.sumAssoc_isExpansionOn (L := L) R₀ R₁
        exact (body.realize_mapLHom ESO.varLanguage.sumAssoc M).mp (h (Sum.rec R₀ R₁))
      · intro h R
        let R₀ : ∀ i, Set (Fin (ar₀ i) → M) := fun i => R (.inl i)
        let R₁ : ∀ j, Set (Fin (ar₁ j) → M) := fun j => R (.inr j)
        have hR : R = Sum.rec R₀ R₁ := funext fun | .inl _ | .inr _ => rfl
        rw [hR]
        let _ := ESO.varLanguage.structure R₀
        let _ := ESO.varLanguage.structure R₁
        let _ := ESO.varLanguage.structure (arity := Sum.elim ar₀ ar₁) (Sum.rec R₀ R₁)
        have := ESO.varLanguage.sumAssoc_isExpansionOn (L := L) R₀ R₁
        exact (body.realize_mapLHom ESO.varLanguage.sumAssoc M).mpr (h R₀ R₁)
    · simp only [project, Realize, ↓reduceIte]
      constructor
      · rintro ⟨R, hR⟩
        let R₀ : ∀ i, Set (Fin (ar₀ i) → M) := fun i => R (.inl i)
        let R₁ : ∀ j, Set (Fin (ar₁ j) → M) := fun j => R (.inr j)
        have hReq : R = Sum.rec R₀ R₁ := funext fun | .inl _ | .inr _ => rfl
        rw [hReq] at hR
        let _ := ESO.varLanguage.structure R₀
        let _ := ESO.varLanguage.structure R₁
        let _ := ESO.varLanguage.structure (arity := Sum.elim ar₀ ar₁) (Sum.rec R₀ R₁)
        have := ESO.varLanguage.sumAssoc_isExpansionOn (L := L) R₀ R₁
        exact ⟨R₀, R₁, (body.realize_mapLHom ESO.varLanguage.sumAssoc M).mp hR⟩
      · rintro ⟨R₀, R₁, hR⟩
        let _ := ESO.varLanguage.structure R₀
        let _ := ESO.varLanguage.structure R₁
        let _ := ESO.varLanguage.structure (arity := Sum.elim ar₀ ar₁) (Sum.rec R₀ R₁)
        have := ESO.varLanguage.sumAssoc_isExpansionOn (L := L) R₀ R₁
        exact ⟨Sum.rec R₀ R₁, (body.realize_mapLHom ESO.varLanguage.sumAssoc M).mpr hR⟩

/-- Increase the alternation level by one without changing semantics, by prepending an empty
relation block (`Empty`). -/
def liftSucc {q : Bool} {k : ℕ} {L : Language.{u, v}} (Φ : PrenexSentence q k L) :
    PrenexSentence (!q) (k + 1) L :=
  match q, Φ with
  | true, Φ => .block (Var := Empty) Empty.elim (Φ.mapLHom LHom.sumInl)
  | false, Φ => .block (Var := Empty) Empty.elim (Φ.mapLHom LHom.sumInl)

@[simp]
theorem realize_liftSucc {q : Bool} {k : ℕ} {L : Language.{u, v}} (Φ : PrenexSentence q k L)
    (M : Type w) [L.Structure M] : Φ.liftSucc.Realize M ↔ Φ.Realize M := by
  cases q
  · simp only [liftSucc, Realize]
    constructor
    · rintro ⟨R, hR⟩
      let _ := ESO.varLanguage.structure R
      exact (Φ.realize_mapLHom LHom.sumInl M).mp hR
    · intro h
      refine ⟨fun i => i.elim, ?_⟩
      let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) (fun i => i.elim)
      exact (Φ.realize_mapLHom LHom.sumInl M).mpr h
  · simp only [liftSucc, Realize]
    constructor
    · intro h
      let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) (fun i => i.elim)
      exact (Φ.realize_mapLHom LHom.sumInl M).mp (h fun i => i.elim)
    · intro h R
      let _ := ESO.varLanguage.structure R
      exact (Φ.realize_mapLHom LHom.sumInl M).mpr h

/-- Swap the two rightmost summands of `(L₁.sum L₂).sum L₃` into `(L₁.sum L₃).sum L₂`. -/
def swapSum.{u₁, v₁, u₂, v₂, u₃, v₃} (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    (L₃ : Language.{u₃, v₃}) :
    (L₁.sum L₂).sum L₃ →ᴸ (L₁.sum L₃).sum L₂ where
  onFunction _
    | .inl (.inl f) => .inl (.inl f)
    | .inl (.inr f) => .inr f
    | .inr f => .inl (.inr f)
  onRelation _
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr r) => .inr r
    | .inr r => .inl (.inr r)

instance swapSum_isExpansionOn.{u₁, v₁, u₂, v₂, u₃, v₃} (L₁ : Language.{u₁, v₁})
    (L₂ : Language.{u₂, v₂}) (L₃ : Language.{u₃, v₃}) (M : Type w)
    {S₁ : L₁.Structure M} {S₂ : L₂.Structure M} {S₃ : L₃.Structure M} :
    @LHom.IsExpansionOn _ _ (swapSum L₁ L₂ L₃) M
      (@Language.sumStructure _ _ M (@Language.sumStructure _ _ M S₁ S₂) S₃)
      (@Language.sumStructure _ _ M (@Language.sumStructure _ _ M S₁ S₃) S₂) where
  map_onFunction f _ := by rcases f with (f | f) | f <;> rfl
  map_onRelation r _ := by rcases r with (r | r) | r <;> rfl

/-- Prenex second-order sentences are invariant under `L`-isomorphism. -/
theorem realize_iff_of_equiv {q : Bool} {k : ℕ} {L : Language.{u, v}}
    (Φ : PrenexSentence q k L) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : Φ.Realize M ↔ Φ.Realize N := by
  match Φ with
  | .matrix φ => exact StrongHomClass.realize_sentence e φ
  | @block q _ _ _ _ arity body =>
    let transport (R : ∀ i, Set (Fin (arity i) → M)) :
        @Language.Equiv (L.sum (ESO.varLanguage arity)) M N
          (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R))
          (@Language.sumStructure _ _ N _
            (ESO.varLanguage.structure (fun i => {x | e.symm ∘ x ∈ R i}))) :=
      @Language.Equiv.mk (L.sum (ESO.varLanguage arity)) M N
        (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R))
        (@Language.sumStructure _ _ N _
          (ESO.varLanguage.structure (fun i => {x | e.symm ∘ x ∈ R i})))
        e.toEquiv
        (fun f x => match f with
          | .inl f => e.map_fun f x
          | .inr f => isEmptyElim f)
        (fun r x => match r with
          | .inl r => e.map_rel r x
          | .inr r => by
            change e.symm ∘ (e ∘ x) ∘ Fin.cast r.2 ∈ R r.1 ↔ x ∘ Fin.cast r.2 ∈ R r.1
            simp [Function.comp_def])
    let transport_inv (S : ∀ i, Set (Fin (arity i) → N)) :
        @Language.Equiv (L.sum (ESO.varLanguage arity)) M N
          (@Language.sumStructure _ _ M _
            (ESO.varLanguage.structure (fun i => {x | e ∘ x ∈ S i})))
          (@Language.sumStructure _ _ N _ (ESO.varLanguage.structure S)) :=
      @Language.Equiv.mk (L.sum (ESO.varLanguage arity)) M N
        (@Language.sumStructure _ _ M _
          (ESO.varLanguage.structure (fun i => {x | e ∘ x ∈ S i})))
        (@Language.sumStructure _ _ N _ (ESO.varLanguage.structure S))
        e.toEquiv
        (fun f x => match f with
          | .inl f => e.map_fun f x
          | .inr f => isEmptyElim f)
        (fun r x => match r with
          | .inl r => e.map_rel r x
          | .inr r => Iff.rfl)
    cases q
    · simp only [Realize]
      constructor
      · intro h S
        let _ := ESO.varLanguage.structure (fun i => {x | e ∘ x ∈ S i})
        let _ := ESO.varLanguage.structure S
        exact (body.realize_iff_of_equiv (transport_inv S)).mp (h _)
      · intro h R
        let _ := ESO.varLanguage.structure R
        let _ := ESO.varLanguage.structure (fun i => {x | e.symm ∘ x ∈ R i})
        exact (body.realize_iff_of_equiv (transport R)).mpr (h _)
    · simp only [Realize]
      constructor
      · rintro ⟨R, hR⟩
        let _ := ESO.varLanguage.structure R
        let _ := ESO.varLanguage.structure (fun i => {x | e.symm ∘ x ∈ R i})
        exact ⟨_, (body.realize_iff_of_equiv (transport R)).mp hR⟩
      · rintro ⟨S, hS⟩
        let _ := ESO.varLanguage.structure (fun i => {x | e ∘ x ∈ S i})
        let _ := ESO.varLanguage.structure S
        exact ⟨_, (body.realize_iff_of_equiv (transport_inv S)).mpr hS⟩

/-- Predicate stating that a prenex sentence's first-order matrix is closed downward along all
`L`-embeddings (for instance, any universal first-order matrix). -/
def MatrixDownwardClosed : {q : Bool} → {k : ℕ} → {L : Language.{u, v}} →
    PrenexSentence q k L → Prop
  | _, _, L, .matrix φ =>
      ∀ {A B : Type w} [L.Structure A] [L.Structure B], (A ↪[L] B) → (B ⊨ φ) → (A ⊨ φ)
  | _, _, _, @block _ _ _ _ _ _ body => MatrixDownwardClosed body

/-- **Substructure closure of downward-closed-matrix prenex SO sentences**: if the first-order
matrix is preserved along every `L`-embedding, then the entire prenex second-order sentence (with
arbitrary `∃` and `∀` relation blocks) is preserved along every `L`-embedding. -/
theorem realize_of_embedding_downward {q : Bool} {k : ℕ} {L : Language.{u, v}}
    (Φ : PrenexSentence q k L) (hΦ : MatrixDownwardClosed.{u, v, w} Φ)
    {A B : Type w} [L.Structure A] [L.Structure B] (f : A ↪[L] B) (hB : Φ.Realize B) :
    Φ.Realize A := by
  match Φ with
  | .matrix φ => exact hΦ f hB
  | @block q _ _ _ _ arity body =>
    let expandEmb (R : ∀ i, Set (Fin (arity i) → B)) :
        @Language.Embedding (L.sum (ESO.varLanguage arity)) A B
          (@Language.sumStructure _ _ A _
            (ESO.varLanguage.structure (fun i => {x : Fin (arity i) → A | f ∘ x ∈ R i})))
          (@Language.sumStructure _ _ B _ (ESO.varLanguage.structure R)) :=
      @Language.Embedding.mk (L.sum (ESO.varLanguage arity)) A B
        (@Language.sumStructure _ _ A _
          (ESO.varLanguage.structure (fun i => {x : Fin (arity i) → A | f ∘ x ∈ R i})))
        (@Language.sumStructure _ _ B _ (ESO.varLanguage.structure R))
        f.toEmbedding
        (fun fn x => match fn with
          | .inl fn => f.map_fun fn x
          | .inr fn => isEmptyElim fn)
        (fun r x => match r with
          | .inl r => f.map_rel r x
          | .inr r => Iff.rfl)
    cases q
    · intro R_A
      let R_B : ∀ i, Set (Fin (arity i) → B) := fun i =>
        {y | ∃ x : Fin (arity i) → A, f ∘ x = y ∧ x ∈ R_A i}
      have hres : (fun i => {x : Fin (arity i) → A | f ∘ x ∈ R_B i}) = R_A := by
        funext i; ext x
        simp only [R_B, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x', hx', hx'mem⟩
          have : x' = x := funext fun j => f.injective (congrFun hx' j)
          exact this ▸ hx'mem
        · exact fun hx => ⟨x, rfl, hx⟩
      let _ := ESO.varLanguage.structure R_B
      let _ := ESO.varLanguage.structure (fun i => {x : Fin (arity i) → A | f ∘ x ∈ R_B i})
      have hstep := body.realize_of_embedding_downward hΦ (expandEmb R_B) (hB R_B)
      rwa [hres] at hstep
    · rcases hB with ⟨R_B, hRB⟩
      let _ := ESO.varLanguage.structure R_B
      let _ := ESO.varLanguage.structure (fun i => {x : Fin (arity i) → A | f ∘ x ∈ R_B i})
      exact ⟨_, body.realize_of_embedding_downward hΦ (expandEmb R_B) hRB⟩

end PrenexSentence

/-! ### Definability classes -/

/-- `Σ¹_k`-definability on finite structures. -/
@[expose]
def Sigma1Definable {L : Language.{u, v}} (k : ℕ) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ Φ : PrenexSentence true k L, ∀ (M : Bundled.{w} L.Structure) [Finite M], M ∈ K ↔ Φ.Realize M

/-- `Π¹_k`-definability on finite structures. -/
@[expose]
def Pi1Definable {L : Language.{u, v}} (k : ℕ) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ Φ : PrenexSentence false k L, ∀ (M : Bundled.{w} L.Structure) [Finite M], M ∈ K ↔ Φ.Realize M

theorem sigma1Definable_compl_iff {L : Language.{u, v}} {k : ℕ}
    {K : Set (Bundled.{w} L.Structure)} :
    Sigma1Definable k Kᶜ ↔ Pi1Definable k K := by
  constructor <;> rintro ⟨Φ, hΦ⟩
  · refine ⟨Φ.neg, fun M _ => ?_⟩
    rw [PrenexSentence.realize_neg, ← hΦ M]; simp
  · refine ⟨Φ.neg, fun M _ => ?_⟩
    rw [PrenexSentence.realize_neg, ← hΦ M]; rfl

theorem pi1Definable_compl_iff {L : Language.{u, v}} {k : ℕ}
    {K : Set (Bundled.{w} L.Structure)} :
    Pi1Definable k Kᶜ ↔ Sigma1Definable k K := by
  rw [← sigma1Definable_compl_iff, compl_compl]

theorem sigma1Definable_one_iff_esoDefinable {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    Sigma1Definable 1 K ↔ ESO.Definable K := by
  constructor <;> rintro ⟨Φ, hΦ⟩
  · exact ⟨Φ.toESO, fun M _ => (hΦ M).trans (Φ.realize_toESO M).symm⟩
  · exact ⟨.ofESO Φ, fun M _ => (hΦ M).trans (PrenexSentence.realize_ofESO Φ M).symm⟩

theorem Sigma1Definable.isoClosed {L : Language.{u, v}} {k : ℕ}
    {K : Set (Bundled.{w} L.Structure)} (hK : Sigma1Definable k K) : IsoClosed K := by
  obtain ⟨Φ, hΦ⟩ := hK
  intro M N _ e
  have : Finite N := Finite.of_equiv _ e.toEquiv
  rw [hΦ M, hΦ N]
  exact Φ.realize_iff_of_equiv e

theorem Pi1Definable.isoClosed {L : Language.{u, v}} {k : ℕ}
    {K : Set (Bundled.{w} L.Structure)} (hK : Pi1Definable k K) : IsoClosed K := by
  obtain ⟨Φ, hΦ⟩ := hK
  intro M N _ e
  have : Finite N := Finite.of_equiv _ e.toEquiv
  rw [hΦ M, hΦ N]
  exact Φ.realize_iff_of_equiv e

/-- Ordered `Σ¹_k`-definability on canonically ordered finite structures. -/
@[expose]
def OrderedSigma1Definable {L : Language.{u, v}} (k : ℕ) (K : FO.Ordered.Query L) : Prop :=
  ∃ Φ : PrenexSentence true k (FO.Ordered.language L),
    ∀ M : FO.Ordered.Structure L, M ∈ K ↔ Φ.Realize M

/-- Ordered `Π¹_k`-definability on canonically ordered finite structures. -/
@[expose]
def OrderedPi1Definable {L : Language.{u, v}} (k : ℕ) (K : FO.Ordered.Query L) : Prop :=
  ∃ Φ : PrenexSentence false k (FO.Ordered.language L),
    ∀ M : FO.Ordered.Structure L, M ∈ K ↔ Φ.Realize M

theorem orderedSigma1Definable_compl_iff {L : Language.{u, v}} {k : ℕ}
    {K : FO.Ordered.Query L} :
    OrderedSigma1Definable k Kᶜ ↔ OrderedPi1Definable k K := by
  constructor <;> rintro ⟨Φ, hΦ⟩
  · refine ⟨Φ.neg, fun M => ?_⟩
    rw [PrenexSentence.realize_neg, ← hΦ M]; simp
  · refine ⟨Φ.neg, fun M => ?_⟩
    rw [PrenexSentence.realize_neg, ← hΦ M]; rfl

theorem orderedPi1Definable_compl_iff {L : Language.{u, v}} {k : ℕ}
    {K : FO.Ordered.Query L} :
    OrderedPi1Definable k Kᶜ ↔ OrderedSigma1Definable k K := by
  rw [← orderedSigma1Definable_compl_iff, compl_compl]

theorem orderedSigma1Definable_one_iff_esoDefinable {L : Language.{u, v}}
    {K : FO.Ordered.Query L} :
    OrderedSigma1Definable 1 K ↔ FO.Ordered.ESODefinable K := by
  constructor <;> rintro ⟨Φ, hΦ⟩
  · exact ⟨Φ.toESO, fun M => (hΦ M).trans (Φ.realize_toESO M).symm⟩
  · exact ⟨.ofESO Φ, fun M => (hΦ M).trans (PrenexSentence.realize_ofESO Φ M).symm⟩

/-! ### Prenex normal form for arbitrary `SO.Sentence` -/

private inductive PrenexBounded :
    Type → Bool → ℕ → Language.{u, v} → ℕ → Type (max (u + 1) (v + 1)) where
  | matrix {α : Type} {q : Bool} {L : Language.{u, v}} {n : ℕ} (φ : L.BoundedFormula α n) :
      PrenexBounded α q 0 L n
  | block {α : Type} {q : Bool} {k : ℕ} {L : Language.{u, v}} {n : ℕ} {Var : Type} [Finite Var]
      (arity : Var → ℕ)
      (body : PrenexBounded α (!q) k (L.sum (ESO.varLanguage arity)) n) :
      PrenexBounded α q (k + 1) L n

private def PrenexBounded.Realize : {α : Type} → {M : Type w} →
    {q : Bool} → {k : ℕ} → {L : Language.{u, v}} → {n : ℕ} →
    PrenexBounded α q k L n → [L.Structure M] → (α → M) → (Fin n → M) → Prop
  | _, _, _, _, _, _, .matrix φ, _, free, bound => φ.Realize free bound
  | _, M, true, _, _, _, @block _ _ _ _ _ _ _ arity body, _, free, bound =>
      ∃ R : ∀ i, Set (Fin (arity i) → M),
        @PrenexBounded.Realize _ M _ _ _ _ body
          (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound
  | _, M, false, _, _, _, @block _ _ _ _ _ _ _ arity body, _, free, bound =>
      ∀ R : ∀ i, Set (Fin (arity i) → M),
        @PrenexBounded.Realize _ M _ _ _ _ body
          (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound

private def PrenexBounded.mapLHom : {α : Type} → {q : Bool} → {k : ℕ} →
    {L L' : Language.{u, v}} → {n : ℕ} → (L →ᴸ L') →
    PrenexBounded α q k L n → PrenexBounded α q k L' n
  | _, _, _, _, _, _, f, .matrix φ => .matrix (f.onBoundedFormula φ)
  | _, _, _, _, _, _, f, @block _ _ _ _ _ _ _ arity body =>
      .block arity (body.mapLHom (LHom.sumMap f (LHom.id _)))

private theorem PrenexBounded.realize_mapLHom {α : Type} {M : Type w} {q : Bool} {k : ℕ}
    {L L' : Language.{u, v}} {n : ℕ} (f : L →ᴸ L') (Φ : PrenexBounded α q k L n)
    [L.Structure M] {S' : L'.Structure M} [@LHom.IsExpansionOn L L' f M _ S']
    (free : α → M) (bound : Fin n → M) :
    @PrenexBounded.Realize _ M _ _ _ _ (Φ.mapLHom f) S' free bound ↔ Φ.Realize free bound := by
  match Φ with
  | .matrix φ => exact LHom.realize_onBoundedFormula f φ
  | @block _ q _ _ _ _ _ arity body =>
    cases q
    · refine forall_congr' fun R => ?_
      let _ := ESO.varLanguage.structure R
      exact body.realize_mapLHom (LHom.sumMap f (LHom.id _)) free bound
    · refine exists_congr fun R => ?_
      let _ := ESO.varLanguage.structure R
      exact body.realize_mapLHom (LHom.sumMap f (LHom.id _)) free bound

private def PrenexBounded.liftSucc {α : Type} {q : Bool} {k : ℕ} {L : Language.{u, v}} {n : ℕ}
    (Φ : PrenexBounded α q k L n) : PrenexBounded α (!q) (k + 1) L n :=
  match q, Φ with
  | true, Φ => .block (Var := Empty) Empty.elim (Φ.mapLHom LHom.sumInl)
  | false, Φ => .block (Var := Empty) Empty.elim (Φ.mapLHom LHom.sumInl)

private theorem PrenexBounded.realize_liftSucc {α : Type} {M : Type w} {q : Bool} {k : ℕ}
    {L : Language.{u, v}} {n : ℕ} (Φ : PrenexBounded α q k L n) [L.Structure M]
    (free : α → M) (bound : Fin n → M) :
    Φ.liftSucc.Realize free bound ↔ Φ.Realize free bound := by
  cases q
  · simp only [liftSucc, Realize]
    constructor
    · rintro ⟨R, hR⟩; let _ := ESO.varLanguage.structure R
      exact (Φ.realize_mapLHom LHom.sumInl free bound).mp hR
    · intro h; refine ⟨fun i => i.elim, ?_⟩
      let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) (fun i => i.elim)
      exact (Φ.realize_mapLHom LHom.sumInl free bound).mpr h
  · simp only [liftSucc, Realize]
    constructor
    · intro h
      let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) (fun i => i.elim)
      exact (Φ.realize_mapLHom LHom.sumInl free bound).mp (h fun i => i.elim)
    · intro h R; let _ := ESO.varLanguage.structure R
      exact (Φ.realize_mapLHom LHom.sumInl free bound).mpr h

private def PrenexBounded.foImp : {α : Type} → {q : Bool} → {k : ℕ} →
    {L : Language.{u, v}} → {n : ℕ} →
    L.BoundedFormula α n → PrenexBounded α q k L n → PrenexBounded α q k L n
  | _, _, _, _, _, φ, .matrix ψ => .matrix (φ.imp ψ)
  | _, _, _, _, _, φ, @block _ _ _ _ _ _ _ arity body =>
      .block arity (body.foImp (LHom.sumInl.onBoundedFormula φ))

private theorem PrenexBounded.realize_foImp {α : Type} {M : Type w} {q : Bool} {k : ℕ}
    {L : Language.{u, v}} {n : ℕ} (φ : L.BoundedFormula α n) (Ψ : PrenexBounded α q k L n)
    [L.Structure M] (free : α → M) (bound : Fin n → M) :
    (Ψ.foImp φ).Realize free bound ↔ (φ.Realize free bound → Ψ.Realize free bound) := by
  match Ψ with
  | .matrix ψ => exact BoundedFormula.realize_imp
  | @block _ q _ _ _ _ _ arity body =>
    cases q
    · simp only [foImp, Realize]
      have hsub : ∀ R : ∀ i, Set (Fin (arity i) → M),
          @PrenexBounded.Realize _ M _ _ _ _ (body.foImp (LHom.sumInl.onBoundedFormula φ))
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound ↔
          (φ.Realize free bound → @PrenexBounded.Realize _ M _ _ _ _ body
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound) := by
        intro R; let _ := ESO.varLanguage.structure R
        rw [body.realize_foImp (LHom.sumInl.onBoundedFormula φ), LHom.realize_onBoundedFormula]
      simp_rw [hsub]
      exact ⟨fun h hφ R => h R hφ, fun h R hφ => h hφ R⟩
    · simp only [foImp, Realize]
      have hsub : ∀ R : ∀ i, Set (Fin (arity i) → M),
          @PrenexBounded.Realize _ M _ _ _ _ (body.foImp (LHom.sumInl.onBoundedFormula φ))
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound ↔
          (φ.Realize free bound → @PrenexBounded.Realize _ M _ _ _ _ body
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound) := by
        intro R; let _ := ESO.varLanguage.structure R
        rw [body.realize_foImp (LHom.sumInl.onBoundedFormula φ), LHom.realize_onBoundedFormula]
      simp_rw [hsub]
      exact ⟨fun ⟨R, hR⟩ hφ => ⟨R, hR hφ⟩,
        fun h => Classical.byCases (fun hφ => let ⟨R, hR⟩ := h hφ; ⟨R, fun _ => hR⟩)
          (fun hφ => ⟨fun _ => ∅, fun hp => absurd hp hφ⟩)⟩

private def PrenexBounded.impPrenex : {α : Type} → {q₁ q₂ : Bool} → {k₁ k₂ : ℕ} →
    {L : Language.{u, v}} → {n : ℕ} →
    PrenexBounded α q₁ k₁ L n → PrenexBounded α q₂ k₂ L n →
      Σ (q : Bool) (k : ℕ), PrenexBounded α q k L n
  | _, _, q₂, _, k₂, _, _, .matrix φ, Ψ => ⟨q₂, k₂, Ψ.foImp φ⟩
  | _, _, _, _, _, _, _, @block _ q _ _ _ _ _ arity body, Ψ =>
      let ⟨q', k', res⟩ := body.impPrenex (Ψ.mapLHom LHom.sumInl)
      match q, q', res with
      | true, true, res => ⟨false, k' + 1, .block arity res⟩
      | false, false, res => ⟨true, k' + 1, .block arity res⟩
      | true, false, res => ⟨false, k' + 2, .block arity res.liftSucc⟩
      | false, true, res => ⟨true, k' + 2, .block arity res.liftSucc⟩

private theorem PrenexBounded.realize_impPrenex {α : Type} {M : Type w} {q₁ q₂ : Bool}
    {k₁ k₂ : ℕ} {L : Language.{u, v}} {n : ℕ}
    (Φ : PrenexBounded α q₁ k₁ L n) (Ψ : PrenexBounded α q₂ k₂ L n) [L.Structure M]
    (free : α → M) (bound : Fin n → M) :
    (Φ.impPrenex Ψ).2.2.Realize free bound ↔ (Φ.Realize free bound → Ψ.Realize free bound) := by
  match Φ with
  | .matrix φ => exact Ψ.realize_foImp φ free bound
  | @block _ q _ _ _ _ _ arity body =>
    dsimp only [impPrenex]
    have hsub : ∀ R : ∀ i, Set (Fin (arity i) → M),
        @PrenexBounded.Realize _ M _ _ _ _ (body.impPrenex (Ψ.mapLHom LHom.sumInl)).2.2
          (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound ↔
        (@PrenexBounded.Realize _ M _ _ _ _ body
          (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound →
          Ψ.Realize free bound) := by
      intro R; let _ := ESO.varLanguage.structure R
      rw [body.realize_impPrenex (Ψ.mapLHom LHom.sumInl), Ψ.realize_mapLHom LHom.sumInl]
    generalize hrec : body.impPrenex (Ψ.mapLHom LHom.sumInl) = rec at hsub ⊢
    rcases rec with ⟨q', k', res⟩
    cases q <;> cases q'
    · simp only [Realize]
      simp_rw [hsub]
      constructor
      · rintro ⟨R, hR⟩ hall; exact hR (hall R)
      · intro h
        by_cases hψ : Ψ.Realize free bound
        · exact ⟨fun _ => ∅, fun _ => hψ⟩
        · by_contra hno; push Not at hno
          exact hψ (h fun R => by by_contra hR; exact hR (hno R).1)
    · simp only [Realize]
      have hsub' : ∀ R : ∀ i, Set (Fin (arity i) → M),
          @PrenexBounded.Realize _ M _ _ _ _ res.liftSucc
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound ↔
          (@PrenexBounded.Realize _ M _ _ _ _ body
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound →
            Ψ.Realize free bound) := fun R => by
        let _ := ESO.varLanguage.structure R
        exact (res.realize_liftSucc free bound).trans (hsub R)
      simp_rw [hsub']
      constructor
      · rintro ⟨R, hR⟩ hall; exact hR (hall R)
      · intro h
        by_cases hψ : Ψ.Realize free bound
        · exact ⟨fun _ => ∅, fun _ => hψ⟩
        · by_contra hno; push Not at hno
          exact hψ (h fun R => by by_contra hR; exact hR (hno R).1)
    · simp only [Realize]
      have hsub' : ∀ R : ∀ i, Set (Fin (arity i) → M),
          @PrenexBounded.Realize _ M _ _ _ _ res.liftSucc
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound ↔
          (@PrenexBounded.Realize _ M _ _ _ _ body
            (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound →
            Ψ.Realize free bound) := fun R => by
        let _ := ESO.varLanguage.structure R
        exact (res.realize_liftSucc free bound).trans (hsub R)
      simp_rw [hsub']
      exact ⟨fun h ⟨R, hR⟩ => h R hR, fun h R hR => h ⟨R, hR⟩⟩
    · simp only [Realize]
      simp_rw [hsub]
      exact ⟨fun h ⟨R, hR⟩ => h R hR, fun h R hR => h ⟨R, hR⟩⟩

private def liftTermArity {α : Type} {L : Language.{u, v}} {ι : Type} {ar : ι → ℕ} {k : ℕ} :
    (L.sum (ESO.varLanguage ar)).Term (α ⊕ Fin k) →
      (L.sum (ESO.varLanguage (fun i => ar i + 1))).Term (α ⊕ Fin k)
  | .var v => .var v
  | .func (.inl f) ts => .func (.inl f) (fun j => liftTermArity (ts j))
  | .func (.inr f) _ => isEmptyElim f

private theorem realize_liftTermArity {α : Type} {M : Type w} {L : Language.{u, v}} {ι : Type}
    {ar : ι → ℕ} [L.Structure M] (R : ∀ i, Set (Fin (ar i + 1) → M)) (a : M) {k : ℕ}
    (t : (L.sum (ESO.varLanguage ar)).Term (α ⊕ Fin k)) (v : α ⊕ Fin k → M) :
    @Term.realize _ M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) _ v
      (liftTermArity t) =
    @Term.realize _ M (@Language.sumStructure _ _ M _
      (ESO.varLanguage.structure (arity := ar) (fun i => {u | Fin.cons a u ∈ R i}))) _ v t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rcases f with f | f
    · simp only [liftTermArity, Term.realize]; congr 1; funext j; exact ih j
    · exact isEmptyElim f

private def liftLastRel {α : Type} {L : Language.{u, v}} {ι : Type} {ar : ι → ℕ} {n : ℕ} :
    ∀ {m : ℕ}, (L.sum (ESO.varLanguage ar)).BoundedFormula α (n + 1 + m) →
      (L.sum (ESO.varLanguage (fun i => ar i + 1))).BoundedFormula α (n + 1 + m)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (liftTermArity t₁) (liftTermArity t₂)
  | _, .rel (.inl R) ts => .rel (.inl R) (fun j => liftTermArity (ts j))
  | m, .rel (.inr ⟨i, hr⟩) ts =>
      let lastVar : (L.sum (ESO.varLanguage (fun i => ar i + 1))).Term (α ⊕ Fin (n + 1 + m)) :=
        .var (.inr (Fin.castAdd m (Fin.last n)))
      .rel (.inr ⟨i, congrArg (· + 1) hr⟩) (Fin.cons lastVar (fun j => liftTermArity (ts j)))
  | _, .imp φ ψ => .imp (liftLastRel φ) (liftLastRel ψ)
  | m, .all φ => .all (liftLastRel (m := m + 1) φ)

private theorem realize_liftLastRel {α : Type} {M : Type w} {L : Language.{u, v}} {ι : Type}
    {ar : ι → ℕ} [L.Structure M] (R : ∀ i, Set (Fin (ar i + 1) → M)) {n : ℕ}
    (free : α → M) (bound : Fin n → M) (a : M) :
    ∀ {m : ℕ} (φ : (L.sum (ESO.varLanguage ar)).BoundedFormula α (n + 1 + m))
      (xs : Fin m → M),
      @BoundedFormula.Realize _ M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R))
        _ _ (liftLastRel φ) free (Fin.append (Fin.snoc bound a) xs) ↔
      @BoundedFormula.Realize _ M (@Language.sumStructure _ _ M _
        (ESO.varLanguage.structure (arity := ar) (fun i => {u | Fin.cons a u ∈ R i})))
        _ _ φ free (Fin.append (Fin.snoc bound a) xs)
  | _, .falsum, _ => by simp only [liftLastRel, BoundedFormula.Realize]
  | _, .equal t₁ t₂, xs => by
    simp only [liftLastRel, BoundedFormula.Realize]
    rw [realize_liftTermArity R a t₁, realize_liftTermArity R a t₂]
  | m, .rel r ts, xs => by
    rcases r with r | ⟨i, hr⟩
    · simp only [liftLastRel, BoundedFormula.Realize]
      exact iff_of_eq (congrArg _ (funext fun j => realize_liftTermArity R a (ts j) _))
    · subst hr
      simp only [liftLastRel, BoundedFormula.Realize]
      let lastVar : (L.sum (ESO.varLanguage (fun i => ar i + 1))).Term (α ⊕ Fin (n + 1 + m)) :=
        .var (.inr (Fin.castAdd m (Fin.last n)))
      have harg : (fun j : Fin (ar i + 1) =>
          @Term.realize _ M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) _
            (Sum.elim free (Fin.append (Fin.snoc bound a) xs))
            (Fin.cons (α := fun _ =>
              (L.sum (ESO.varLanguage (fun i => ar i + 1))).Term (α ⊕ Fin (n + 1 + m)))
              lastVar (fun k => liftTermArity (ts k)) j)) =
          Fin.cons a (fun k =>
            @Term.realize _ M (@Language.sumStructure _ _ M _
              (ESO.varLanguage.structure (arity := ar) (fun i => {u | Fin.cons a u ∈ R i}))) _
              (Sum.elim free (Fin.append (Fin.snoc bound a) xs)) (ts k)) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [lastVar, Fin.append_left]
        · simpa using realize_liftTermArity R a (ts k) _
      rw [harg]; rfl
  | _, .imp φ ψ, xs => by
    simp only [liftLastRel, BoundedFormula.Realize]
    exact imp_congr (realize_liftLastRel R free bound a φ xs)
      (realize_liftLastRel R free bound a ψ xs)
  | m, .all φ, xs => by
    simp only [liftLastRel, BoundedFormula.Realize]
    refine forall_congr' fun b => ?_
    have hsnoc : Fin.snoc (Fin.append (Fin.snoc bound a) xs) b =
        Fin.append (Fin.snoc bound a) (Fin.snoc xs b) := by
      funext i
      by_cases hi : i.val < n + 1
      · have h1 : i = Fin.castAdd (m + 1) ⟨i.val, hi⟩ := Fin.ext rfl
        have h2 : i = (Fin.castAdd m ⟨i.val, hi⟩).castSucc := Fin.ext rfl
        conv_lhs => rw [h2]
        conv_rhs => rw [h1]
        rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_left]
      · by_cases hi2 : i.val < n + 1 + m
        · let j : Fin m := ⟨i.val - (n + 1), by omega⟩
          have h1 : i = Fin.natAdd (n + 1) j.castSucc := Fin.ext (by simp [j]; omega)
          have h2 : i = (Fin.natAdd (n + 1) j).castSucc := Fin.ext (by simp [j]; omega)
          conv_lhs => rw [h2]
          conv_rhs => rw [h1]
          rw [Fin.snoc_castSucc, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
        · have hadd : (n + 1).add m = n + 1 + m := rfl
          have h1 : i = Fin.last ((n + 1).add m) := Fin.ext (by
            simp only [Fin.val_last]; have := i.isLt; omega)
          have h2 : i = Fin.natAdd (n + 1) (Fin.last m) := Fin.ext (by
            simp only [Fin.val_natAdd, Fin.val_last]; have := i.isLt; omega)
          conv_lhs => rw [h1]
          conv_rhs => rw [h2]
          rw [Fin.snoc_last, Fin.append_right, Fin.snoc_last]
    have := realize_liftLastRel R free bound a (m := m + 1) φ (Fin.snoc xs b)
    simpa [hsnoc] using this

private def PrenexBounded.liftRight : {α : Type} → {q : Bool} → {k : ℕ} →
    {L : Language.{u, v}} → {ι : Type} → {ar : ι → ℕ} → {n : ℕ} →
    PrenexBounded α q k (L.sum (ESO.varLanguage ar)) (n + 1) →
      PrenexBounded α q k (L.sum (ESO.varLanguage (fun i => ar i + 1))) (n + 1)
  | _, _, _, _, _, _, _, .matrix φ => .matrix (liftLastRel (m := 0) φ)
  | _, _, _, L, _, ar, _, @block _ _ _ _ _ _ _ ar₂ body =>
      let body₁ := body.mapLHom
        (PrenexSentence.swapSum L (ESO.varLanguage ar) (ESO.varLanguage ar₂))
      let body₂ := body₁.liftRight
      .block ar₂ (body₂.mapLHom
        (PrenexSentence.swapSum L (ESO.varLanguage ar₂) (ESO.varLanguage (fun i => ar i + 1))))

private theorem PrenexBounded.realize_liftRight {α : Type} {M : Type w} {q : Bool} {k : ℕ}
    {L : Language.{u, v}} {ι : Type} {ar : ι → ℕ} {n : ℕ} [L.Structure M]
    (R : ∀ i, Set (Fin (ar i + 1) → M)) (free : α → M) (bound : Fin n → M) (a : M) :
    ∀ (Φ : PrenexBounded α q k (L.sum (ESO.varLanguage ar)) (n + 1)),
      @PrenexBounded.Realize _ M _ _ _ _ Φ.liftRight
        (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free (Fin.snoc bound a) ↔
      @PrenexBounded.Realize _ M _ _ _ _ Φ
        (@Language.sumStructure _ _ M _
          (ESO.varLanguage.structure (arity := ar) (fun i => {u | Fin.cons a u ∈ R i})))
        free (Fin.snoc bound a)
  | .matrix φ => by
    have h := realize_liftLastRel R free bound a (m := 0) φ Fin.elim0
    have happ : Fin.append (Fin.snoc bound a) (Fin.elim0 : Fin 0 → M) = Fin.snoc bound a := by
      funext i; exact Fin.addCases (fun _ => Fin.append_left _ _ _) (fun j => j.elim0) i
    simpa [liftRight, Realize, happ] using h
  | @block _ q _ _ _ _ _ ar₂ body => by
    dsimp only [liftRight, Realize]
    cases q
    · refine forall_congr' fun R₂ => ?_
      let _ := ESO.varLanguage.structure R
      let _ := ESO.varLanguage.structure (arity := ar) (fun i => {u | Fin.cons a u ∈ R i})
      let _ := ESO.varLanguage.structure R₂
      rw [PrenexBounded.realize_mapLHom,
        PrenexBounded.realize_liftRight (L := L.sum (ESO.varLanguage ar₂)) R free bound a,
        PrenexBounded.realize_mapLHom]
    · refine exists_congr fun R₂ => ?_
      let _ := ESO.varLanguage.structure R
      let _ := ESO.varLanguage.structure (arity := ar) (fun i => {u | Fin.cons a u ∈ R i})
      let _ := ESO.varLanguage.structure R₂
      rw [PrenexBounded.realize_mapLHom,
        PrenexBounded.realize_liftRight (L := L.sum (ESO.varLanguage ar₂)) R free bound a,
        PrenexBounded.realize_mapLHom]

private def PrenexBounded.allFO : {α : Type} → {q : Bool} → {k : ℕ} →
    {L : Language.{u, v}} → {n : ℕ} →
    PrenexBounded α q k L (n + 1) → PrenexBounded α q k L n
  | _, _, _, _, _, .matrix φ => .matrix φ.all
  | _, _, _, _, _, @block _ _ _ _ _ _ _ arity body =>
      .block (fun i => arity i + 1) body.liftRight.allFO

private theorem PrenexBounded.realize_allFO {α : Type} {M : Type w} {q : Bool} {k : ℕ}
    {L : Language.{u, v}} {n : ℕ} [L.Structure M] (free : α → M) (bound : Fin n → M) :
    ∀ (Φ : PrenexBounded α q k L (n + 1)),
      Φ.allFO.Realize free bound ↔ ∀ a : M, Φ.Realize free (Fin.snoc bound a)
  | .matrix φ => BoundedFormula.realize_all
  | @block _ q _ _ _ _ _ arity body => by
    cases q
    · simp only [allFO, Realize]
      constructor
      · intro h a R
        let R' : ∀ i, Set (Fin (arity i + 1) → M) := fun i => {u | Fin.tail u ∈ R i}
        let _ := ESO.varLanguage.structure R'
        have h' := (PrenexBounded.realize_allFO free bound body.liftRight).mp (h R') a
        have heq : (fun i => {u : Fin (arity i) → M | Fin.cons a u ∈ R' i}) = R := by
          funext i; ext u; simp [R']
        have hstep := (body.realize_liftRight R' free bound a).mp h'
        rwa [heq] at hstep
      · intro h R'
        let _ := ESO.varLanguage.structure R'
        refine (PrenexBounded.realize_allFO free bound body.liftRight).mpr fun a => ?_
        exact (body.realize_liftRight R' free bound a).mpr (h a _)
    · simp only [allFO, Realize]
      constructor
      · rintro ⟨R', hR'⟩ a
        let _ := ESO.varLanguage.structure R'
        have h' := (PrenexBounded.realize_allFO free bound body.liftRight).mp hR' a
        exact ⟨_, (body.realize_liftRight R' free bound a).mp h'⟩
      · intro h
        choose R hR using h
        let R' : ∀ i, Set (Fin (arity i + 1) → M) := fun i => {u | Fin.tail u ∈ R (u 0) i}
        let _ := ESO.varLanguage.structure R'
        refine ⟨R', (PrenexBounded.realize_allFO free bound body.liftRight).mpr fun a => ?_⟩
        have heq : (fun i => {u : Fin (arity i) → M | Fin.cons a u ∈ R' i}) = R a := by
          funext i; ext u; simp [R']
        exact (body.realize_liftRight R' free bound a).mpr (heq ▸ hR a)

private def ofSOBounded {α : Type} :
    {L : Language.{u, v}} → {n : ℕ} → SO.BoundedFormula false α L n →
      Σ (q : Bool) (k : ℕ), PrenexBounded α q k L n
  | _, _, .ofFirstOrder φ => ⟨true, 0, .matrix φ⟩
  | _, _, .imp φ ψ =>
      let ⟨_, _, pφ⟩ := ofSOBounded φ
      let ⟨_, _, pψ⟩ := ofSOBounded ψ
      pφ.impPrenex pψ
  | _, _, .all φ =>
      let ⟨q, k, pφ⟩ := ofSOBounded φ
      ⟨q, k, pφ.allFO⟩
  | _, _, .allRel hFin arity φ =>
      match ofSOBounded φ with
      | ⟨true, k, pφ⟩ => ⟨false, k + 1, @PrenexBounded.block _ _ _ _ _ _ hFin arity pφ⟩
      | ⟨false, k, pφ⟩ => ⟨false, k + 2, @PrenexBounded.block _ _ _ _ _ _ hFin arity pφ.liftSucc⟩
  | _, _, .tc h _ _ _ _ _ _ _ => absurd h Bool.false_ne_true

private theorem realize_ofSOBounded {α : Type} {M : Type w} :
    ∀ {L : Language.{u, v}} {n : ℕ} (φ : SO.BoundedFormula false α L n) [L.Structure M]
      (free : α → M) (bound : Fin n → M),
      (ofSOBounded φ).2.2.Realize free bound ↔ φ.Realize free bound
  | _, _, .ofFirstOrder _, _, _, _ => Iff.rfl
  | _, _, .imp φ ψ, _, free, bound => by
    dsimp only [ofSOBounded, SO.BoundedFormula.Realize]
    rw [PrenexBounded.realize_impPrenex, realize_ofSOBounded φ, realize_ofSOBounded ψ]
  | _, _, .all φ, _, free, bound => by
    dsimp only [ofSOBounded, SO.BoundedFormula.Realize]
    rw [PrenexBounded.realize_allFO]
    exact forall_congr' fun a => realize_ofSOBounded φ free (Fin.snoc bound a)
  | L, n, .allRel hFin arity φ, _, free, bound => by
    let _ := hFin
    dsimp only [ofSOBounded, SO.BoundedFormula.Realize]
    have hrec : ∀ R : ∀ i, Set (Fin (arity i) → M),
        @PrenexBounded.Realize _ M _ _ _ _ (ofSOBounded φ).2.2
          (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound ↔
        @SO.BoundedFormula.Realize false _ M _ _ φ
          (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) free bound := fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_ofSOBounded φ free bound
    generalize hof : ofSOBounded φ = res at hrec ⊢
    rcases res with ⟨q, k, pφ⟩
    cases q
    · refine forall_congr' fun R => ?_
      let _ := ESO.varLanguage.structure R
      exact (pφ.realize_liftSucc free bound).trans (hrec R)
    · exact forall_congr' hrec
  | _, _, .tc h _ _ _ _ _ _ _, _, _, _ => absurd h Bool.false_ne_true

private def PrenexBounded.toPrenexSentence {L : Language.{u, v}} {q : Bool} {k : ℕ} :
    PrenexBounded Empty q k L 0 → PrenexSentence q k L
  | .matrix φ => .matrix φ
  | @block _ _ _ _ _ _ _ arity body => .block arity body.toPrenexSentence

private theorem PrenexBounded.realize_toPrenexSentence {M : Type w} {L : Language.{u, v}}
    {q : Bool} {k : ℕ} :
    ∀ (Φ : PrenexBounded Empty q k L 0) [L.Structure M],
      Φ.toPrenexSentence.Realize M ↔ Φ.Realize (default : Empty → M) (default : Fin 0 → M)
  | .matrix φ, _ => Iff.rfl
  | @block _ q _ _ _ _ _ arity body, _ => by
    cases q
    · exact forall_congr' fun R =>
        let _ := ESO.varLanguage.structure R
        body.realize_toPrenexSentence
    · exact exists_congr fun R =>
        let _ := ESO.varLanguage.structure R
        body.realize_toPrenexSentence

/-- **Prenex normal form for second-order logic**: every `Cslib.Logic.SO.Sentence` is equivalent
on all structures to a `Σ¹_k` prenex sentence (for some `k : ℕ`). -/
theorem exists_prenex_of_so {L : Language.{u, v}} (Φ : SO.Sentence L) :
    ∃ (k : ℕ) (Ψ : PrenexSentence true k L),
      ∀ (M : Type w) [L.Structure M], Ψ.Realize M ↔ Φ.Realize M := by
  match h : ofSOBounded Φ with
  | ⟨true, k, p⟩ =>
    refine ⟨k, p.toPrenexSentence, fun M _ => ?_⟩
    rw [p.realize_toPrenexSentence]
    have hreal := realize_ofSOBounded Φ (M := M) (default : Empty → M) (default : Fin 0 → M)
    rw [h] at hreal
    exact hreal
  | ⟨false, k, p⟩ =>
    refine ⟨k + 1, p.toPrenexSentence.liftSucc, fun M _ => ?_⟩
    rw [PrenexSentence.realize_liftSucc, p.realize_toPrenexSentence]
    have hreal := realize_ofSOBounded Φ (M := M) (default : Empty → M) (default : Fin 0 → M)
    rw [h] at hreal
    exact hreal

/-! ### Non-vacuity witness -/

private example :
    let Φ : PrenexSentence true 2 Language.empty :=
      .block (fun _ : Unit => 1) (.block (fun _ : Unit => 1) (.matrix ⊤))
    @PrenexSentence.Realize _ _ _ Φ (Fin 2) ⟨fun f => Empty.elim f, fun r => Empty.elim r⟩ :=
  ⟨fun _ => ∅, fun _ => by simp⟩

end PaperLib.Logic.SecondOrder
