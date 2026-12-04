/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.SecondOrder.Syntax
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.ModelTheory.Graph

import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
import Mathlib.Combinatorics.SimpleGraph.Sum
import TauCeti.ModelTheory.BackAndForth.Graph

/-!
# Existential Second-Order Logic, Graph Definability, and Cycle Separation

Develops existential second-order logic (`PaperLib.Logic.SecondOrder.ExistsSO`) over single-sorted
relational signatures with constants, its faithful semantic embedding into full second-order logic
and duality with universal second-order sentences (`RelModelTheory.SO.ForallSO`), positive Boolean
closure and isomorphism invariance, canonical graph structures, existential second-order
definability of 3-colorability, non-connectivity, finite connectivity, and Hamiltonicity, and an
Ehrenfeucht–Fraïssé finite-cycle separation ruling out first-order definability of connectivity and
non-connectivity.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.SecondOrder.ExistsSO`: existential second-order sentence `∃ R₀ … R_{k-1}, φ`
  over `(sig, C)`.
* `PaperLib.Logic.SecondOrder.ExistsSO.Models`: satisfaction of an `ExistsSO` sentence on a
  relational instance `I`.
* `PaperLib.Logic.SecondOrder.ExistsSO.toSO`: translation into `RelModelTheory.SO.Sentence`.
* `PaperLib.Logic.SecondOrder.ExistsSO.ofSentence`, `PaperLib.Logic.SecondOrder.ExistsSO.and`,
  `PaperLib.Logic.SecondOrder.ExistsSO.or`: first-order embedding, conjunction, and disjunction.
* `PaperLib.Logic.SecondOrder.graphSig`, `PaperLib.Logic.SecondOrder.graphToRelInstance`,
  `PaperLib.Logic.SecondOrder.canonicalExtendStructure`,
  `PaperLib.Logic.SecondOrder.graphLangToRelLHom`: relational graph encoding and canonical structure
  interpreting base and existential predicates directly on `V`.
* `PaperLib.Logic.SecondOrder.esoThreeColorable`, `PaperLib.Logic.SecondOrder.esoNonConnected`,
  `PaperLib.Logic.SecondOrder.esoConnected`, `PaperLib.Logic.SecondOrder.esoHamiltonian`:
  existential second-order graph sentences.

## Main results

* `PaperLib.Logic.SecondOrder.ExistsSO.models_toSO_iff`,
  `PaperLib.Logic.SecondOrder.ExistsSO.not_models_iff_forallSO`: equivalence with `SO.Sentence`
  semantics and duality with `SO.ForallSO`.
* `PaperLib.Logic.SecondOrder.ExistsSO.ofSentence_models_iff`,
  `PaperLib.Logic.SecondOrder.ExistsSO.and_models_iff`,
  `PaperLib.Logic.SecondOrder.ExistsSO.or_models_iff`,
  `PaperLib.Logic.SecondOrder.ExistsSO.Iso.models_iff`: first-order coincidence, positive Boolean
  closure, and isomorphism invariance.
* `PaperLib.Logic.SecondOrder.existsSO_of_rangeInr_models_iff`,
  `PaperLib.Logic.SecondOrder.modelsSentence_graphLangToRel_iff`: pure-null satisfaction bridge
  and graph-language correspondence.
* `PaperLib.Logic.SecondOrder.strictOrder_of_inj_lt`,
  `PaperLib.Logic.SecondOrder.strictOrder_rank_equiv`: injective-ranking strict total orders and
  order isomorphism to `Fin (Fintype.card V)`.
* `PaperLib.Logic.SecondOrder.esoThreeColorable_models_iff`,
  `PaperLib.Logic.SecondOrder.esoNonConnected_models_iff`,
  `PaperLib.Logic.SecondOrder.esoConnected_models_iff`,
  `PaperLib.Logic.SecondOrder.esoHamiltonian_models_iff`,
  `PaperLib.Logic.SecondOrder.existentialSO_monotoneConnectivity_definable`: graph `ESO`
  definability and Ehrenfeucht–Fraïssé finite-cycle separation from first-order logic.

## References

* Ronald Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*, in
  *Complexity of Computation*, SIAM-AMS Proceedings, Vol. 7, American Mathematical Society, 1974,
  pp. 43–73.
* Heinz-Dieter Ebbinghaus and Jörg Flum, *Finite Model Theory*, Springer-Verlag, 1995, Ch. 2 &
  §7.2.
* Neil Immerman, *Descriptive Complexity*, Springer-Verlag, 1999, Ch. 6–7.
* Wilfrid Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997, ISBN 0521587131,
  Ch. 3.

## Tags

existential second-order logic, Fagin theorem, Ehrenfeucht-Fraisse game, finite model theory,
graph definability
-/

public section

open FirstOrder FirstOrder.Language RelModelTheory PaperLib.RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

namespace PaperLib.Logic.SecondOrder

universe u v w w₁ w₂

/-! ### 1. Existential Second-Order Logic `ESO` and Graph Bridges -/

/-- Existential second-order sentence `∃ R₀ … R_{k-1}, body` over `(sig, C)`. -/
structure ExistsSO (sig : RelSignature.{u}) (C : Type v) : Type (max u v) where
  /-- Number of existentially quantified relation symbols. -/
  numFresh : ℕ
  /-- Arities of the existentially quantified relation symbols. -/
  arities : Fin numFresh → ℕ
  /-- First-order matrix sentence over the extended signature. -/
  body : (relLanguageWithConst (sig.extend arities) C).Sentence

namespace ExistsSO

variable {sig : RelSignature.{u}} {C : Type v}

/-- Satisfaction of an existential second-order sentence `Ψ` on a relational instance `I`. -/
@[expose] def Models {N : Type w} (Ψ : ExistsSO sig C) (I : RelInstance sig C N) : Prop :=
  ∃ Rs : ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → I.domain),
    (I.extendRels Rs).ModelsSentence Ψ.body

/-- Definitional unfolding of `ExistsSO.Models`. -/
theorem models_def {N : Type w} (Ψ : ExistsSO sig C) (I : RelInstance sig C N) :
    Ψ.Models I = ∃ Rs : ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → I.domain),
      (I.extendRels Rs).ModelsSentence Ψ.body := rfl

/-- Characterization of `ExistsSO.Models`. -/
@[grind =] theorem models_iff {N : Type w} {Ψ : ExistsSO sig C} {I : RelInstance sig C N} :
    Ψ.Models I ↔ ∃ Rs : ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → I.domain),
      (I.extendRels Rs).ModelsSentence Ψ.body := Iff.rfl

/-- Wrap a second-order formula over `SO.adjoinCons sig ar` in `k` existential quantifiers. -/
@[expose] def wrapExRel {C : Type v} {α : Type w} :
    ∀ {k : ℕ} {sig : RelSignature.{u}} (ar : Fin k → ℕ) {n : ℕ},
      SO.BoundedFormula C α (SO.adjoinCons sig ar) n → SO.BoundedFormula C α sig n
  | 0, _, _, _, φ => φ
  | _ + 1, _, ar, _, φ => SO.BoundedFormula.exRel (ar 0) (wrapExRel (Fin.tail ar) φ)

/-- Semantics of `wrapExRel` reduces to existential quantification over predicate expansions. -/
theorem realize_wrapExRel_iff {C : Type v} {α : Type w} {N : Type w₁} :
    ∀ {k : ℕ} {sig : RelSignature.{u}} (ar : Fin k → ℕ) {n : ℕ}
      (φ : SO.BoundedFormula C α (SO.adjoinCons sig ar) n) (I : RelInstance sig C N)
      (v : α → I.domain) (xs : Fin n → I.domain),
      (wrapExRel ar φ).Realize I v xs ↔
        ∃ Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain),
          φ.Realize (SO.extendAdjoinCons ar I Rs)
            (fun a ↦ ⟨(v a).1, (SO.extendAdjoinCons_domain ar I Rs).symm ▸ (v a).2⟩)
            (fun i ↦ ⟨(xs i).1, (SO.extendAdjoinCons_domain ar I Rs).symm ▸ (xs i).2⟩)
  | 0, _, _, _, _, _, _, _ => by
    simp only [wrapExRel, SO.extendAdjoinCons]
    exact ⟨fun h ↦ ⟨fun i ↦ Fin.elim0 i, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | _ + 1, _, ar, _, φ, I, v, xs => by
    simp only [wrapExRel, SO.BoundedFormula.realize_exRel]
    refine ⟨fun ⟨R₀, hR⟩ ↦ ?_, fun ⟨Rs, hRs⟩ ↦ ?_⟩
    · obtain ⟨Rs', h⟩ :=
        (realize_wrapExRel_iff (Fin.tail ar) φ (I.adjoinRel R₀) v xs).mp hR
      exact ⟨Fin.cases (motive := fun i ↦ Set (Fin (ar i) → I.domain)) R₀ Rs', h⟩
    · exact ⟨Rs 0, (realize_wrapExRel_iff (Fin.tail ar) φ
        (I.adjoinRel (Rs 0)) v xs).mpr ⟨fun j ↦ Rs j.succ, hRs⟩⟩

/-- Translate an `ExistsSO` sentence into a second-order `SO.Sentence`. -/
@[expose] def toSO (Ψ : ExistsSO sig C) : SO.Sentence sig C :=
  wrapExRel Ψ.arities (Ψ.body.toSOWithMap (SO.extendToAdjoinConsPred Ψ.arities)
    (SO.extendToAdjoinConsPred_arity Ψ.arities))

/-- Definitional unfolding of `ExistsSO.toSO`. -/
theorem toSO_def (Ψ : ExistsSO sig C) :
    Ψ.toSO = wrapExRel Ψ.arities (Ψ.body.toSOWithMap (SO.extendToAdjoinConsPred Ψ.arities)
      (SO.extendToAdjoinConsPred_arity Ψ.arities)) := rfl

private theorem modelsSentence_top_iff {sig' : RelSignature.{u}} {N : Type w}
    (I : RelInstance sig' C N) (φ : (relLanguageWithConst sig' C).Sentence) :
    I.ModelsSentence φ ↔ @BoundedFormula.Realize _ I.Carrier (RelInstance.instStructureCarrier I)
      _ 0 (PaperLib.RelLanguage.BoundedFormula.relativizeTop φ) Empty.elim Fin.elim0 := by
  rw [RelInstance.modelsSentence_iff, Sentence.Realize, Formula.Realize,
    PaperLib.RelLanguage.Sentence.relativizeTop_def,
    ← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def]
  exact iff_of_eq (by congr 1; exact Subsingleton.elim _ _)

/-- `Ψ.toSO` agrees semantically with `Ψ.Models I` on every relational instance `I`. -/
theorem models_toSO_iff {N : Type w} (Ψ : ExistsSO sig C) (I : RelInstance sig C N) :
    Ψ.toSO.Models I ↔ Ψ.Models I := by
  rw [SO.Sentence.models_iff, toSO_def, realize_wrapExRel_iff, models_iff]
  refine exists_congr fun Rs ↦ ?_
  rw [BoundedFormula.realize_toSOWithMap_iff (SO.extendToAdjoinConsPred Ψ.arities)
    (SO.extendToAdjoinConsPred_arity Ψ.arities) (I.extendRels Rs)
    (SO.extendAdjoinCons Ψ.arities I Rs) (by simp [SO.extendAdjoinCons_domain])
    (fun P ts ↦ SO.mem_extendAdjoinCons_iff Ψ.arities I Rs P ts) Ψ.body Empty.elim _
    (fun e ↦ Empty.elim e) Fin.elim0 _ (fun i ↦ Fin.elim0 i), modelsSentence_top_iff]
  exact iff_of_eq (by congr 1 <;> exact Subsingleton.elim _ _)

/-- Duality between `ExistsSO` and `SO.ForallSO`. -/
theorem not_models_iff_forallSO {N : Type w} (Ψ : ExistsSO sig C) (I : RelInstance sig C N) :
    ¬ Ψ.Models I ↔ (⟨Ψ.numFresh, Ψ.arities, ∼ Ψ.body⟩ : SO.ForallSO sig C).Models I := by
  rw [models_iff, SO.ForallSO.models_iff, not_exists]
  refine forall_congr' fun Rs ↦ ?_
  simp only [modelsSentence_top_iff, PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary_not, BoundedFormula.realize_not]

private def extendPredLHom {sig₁ sig₂ : RelSignature.{u}} (C : Type v)
    (f : sig₁.Pred → sig₂.Pred) (har : ∀ P, sig₂.arity (f P) = sig₁.arity P) :
    relLanguageWithConst sig₁ C →ᴸ relLanguageWithConst sig₂ C where
  onFunction _ g := g
  onRelation _ r := match r with
    | .inl (.pred P) => .inl (har P ▸ RelSym.pred (f P))
    | .inl .top => .inl .top
    | .inr r₀ => Empty.elim r₀

private theorem onBF_relativizeUnary {L₁ L₂ : Language} (ϕ : L₁ →ᴸ L₂) (r₁ : L₁.Relations 1)
    (r₂ : L₂.Relations 1) (hr : ϕ.onRelation r₁ = r₂) {α : Type*} :
    ∀ {n : ℕ} (φ : L₁.BoundedFormula α n),
      ϕ.onBoundedFormula (PaperLib.RelLanguage.BoundedFormula.relativizeUnary r₁ φ) =
        PaperLib.RelLanguage.BoundedFormula.relativizeUnary r₂ (ϕ.onBoundedFormula φ)
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => rfl
  | _, .imp φ ψ => by
    change (ϕ.onBoundedFormula
      (PaperLib.RelLanguage.BoundedFormula.relativizeUnary r₁ φ)).imp _ = _
    rw [onBF_relativizeUnary ϕ r₁ r₂ hr φ, onBF_relativizeUnary ϕ r₁ r₂ hr ψ]
    rfl
  | n, .all φ => by
    have hv : (ϕ.onTerm ∘ ![Term.var (Sum.inr (α := α) (Fin.last n))]) =
        ![Term.var (Sum.inr (α := α) (Fin.last n))] := funext fun j ↦ by fin_cases j; rfl
    change BoundedFormula.all (BoundedFormula.imp (BoundedFormula.rel (ϕ.onRelation r₁) _) _) = _
    rw [onBF_relativizeUnary ϕ r₁ r₂ hr φ, hr, hv]
    rfl

private theorem realize_extendPredLHom_iff {sig₁ sig₂ : RelSignature.{u}} {C : Type v}
    {N : Type w} (f : sig₁.Pred → sig₂.Pred) (har : ∀ P, sig₂.arity (f P) = sig₁.arity P)
    (I₁ : RelInstance sig₁ C N) (I₂ : RelInstance sig₂ C N) (hdom : I₁.domain = I₂.domain)
    (hfact : ∀ P (ts : Fin (sig₁.arity P) → C ⊕ N),
      (⟨f P, fun i ↦ ts (Fin.cast (har P) i)⟩ : RelAtom sig₂ (C ⊕ N)) ∈ I₂.facts ↔
        ⟨P, ts⟩ ∈ I₁.facts) (Φ : (relLanguageWithConst sig₁ C).Sentence) :
    I₂.ModelsSentence ((extendPredLHom C f har).onSentence Φ) ↔ I₁.ModelsSentence Φ := by
  let ϕ := extendPredLHom C f har
  let _ := ϕ.reduct I₂.Carrier
  let mapCar : I₁.Carrier → I₂.Carrier
    | .const c => .const c
    | .null n hn => .null n (hdom ▸ hn)
    | .base => .base
  have hm (t : C ⊕ N) (ht : t ∈ I₁.domain) :
      mapCar (I₁.ofTerm t ht) = I₂.ofTerm t (hdom ▸ ht) := by
    cases t <;> rfl
  have hi : Function.Injective mapCar := fun x y h ↦ by
    cases x <;> cases y <;> simp_all [mapCar]
  have rcast (P : sig₂.Pred) {a : ℕ} (h : sig₂.arity P = a) (ys : Fin a → I₂.Carrier) :
      @Structure.RelMap _ I₂.Carrier (RelInstance.instStructureCarrier I₂) a
        (Sum.inl (h ▸ RelSym.pred P)) ys ↔ @Structure.RelMap _ I₂.Carrier
        (RelInstance.instStructureCarrier I₂) _ (Sum.inl (RelSym.pred P))
        (fun i ↦ ys (Fin.cast h i)) := by
    subst h
    rfl
  let e : I₁.Carrier ≃[(relLanguageWithConst sig₁ C)] I₂.Carrier :=
    { toFun := mapCar
      invFun := fun
        | .const c => .const c
        | .null n hn => .null n (hdom.symm ▸ hn)
        | .base => .base
      left_inv := fun
        | .const _ => rfl
        | .null _ _ => rfl
        | .base => rfl
      right_inv := fun
        | .const _ => rfl
        | .null _ _ => rfl
        | .base => rfl
      map_fun' := fun {m} g _ ↦ by
        rcases m with _ | _ <;> rcases g with g | c <;>
          first | exact Empty.elim g | rfl | exact isEmptyElim c
      map_rel' := fun {m} R xs ↦ by
        rcases R with ⟨P | ⟨⟩⟩ | r
        · change @Structure.RelMap _ I₂.Carrier (RelInstance.instStructureCarrier I₂) _
              (Sum.inl (har P ▸ RelSym.pred (f P))) (mapCar ∘ xs) ↔
            @Structure.RelMap _ I₁.Carrier (RelInstance.instStructureCarrier I₁) _
              (Sum.inl (RelSym.pred P)) xs
          rw [rcast (f P) (har P), RelInstance.relMap_pred_iff, RelInstance.relMap_pred_iff]
          exact ⟨fun ⟨t', hm', hts'⟩ ↦ ⟨fun i ↦ t' (Fin.cast (har P).symm i), (hfact P _).mp hm',
              fun i ↦ hi ((hts' (Fin.cast (har P).symm i)).trans (hm _ _).symm)⟩,
            fun ⟨t, h1, hts⟩ ↦ ⟨fun j ↦ t (Fin.cast (har P) j), (hfact P t).mpr h1,
              fun j ↦ by simp only [Function.comp_apply, hts, hm]⟩⟩
        · change RelInstance.Carrier.MemDomain I₂ (mapCar (xs 0)) ↔
            RelInstance.Carrier.MemDomain I₁ (xs 0)
          cases xs 0 <;> simp [mapCar, hdom]
        · exact Empty.elim r }
  rw [RelInstance.modelsSentence_iff, RelInstance.modelsSentence_iff,
    PaperLib.RelLanguage.Sentence.relativizeTop_def,
    PaperLib.RelLanguage.Sentence.relativizeTop_def]
  have h1 := StrongHomClass.realize_sentence e
    (PaperLib.RelLanguage.BoundedFormula.relativizeUnary (relLanguageWithConst.topRel sig₁ C) Φ)
  have h2 := @LHom.realize_onSentence _ _ I₂.Carrier _ _ ϕ
    (LHom.isExpansionOn_reduct ϕ I₂.Carrier)
    (PaperLib.RelLanguage.BoundedFormula.relativizeUnary (relLanguageWithConst.topRel sig₁ C) Φ)
  rw [LHom.onSentence, LHom.onFormula, onBF_relativizeUnary ϕ _ _ rfl Φ] at h2
  exact h2.trans h1.symm

/-- Embed a first-order sentence over `relLanguageWithConst sig C` into `ExistsSO sig C`. -/
@[expose] def ofSentence (φ : (relLanguageWithConst sig C).Sentence) : ExistsSO sig C where
  numFresh := 0
  arities := Fin.elim0
  body := RelSignature.liftSentence Fin.elim0 φ

/-- Satisfaction of `ExistsSO.ofSentence φ` coincides with first-order satisfaction of `φ`. -/
@[simp] theorem ofSentence_models_iff {N : Type w} (φ : (relLanguageWithConst sig C).Sentence)
    (I : RelInstance sig C N) : (ofSentence φ).Models I ↔ I.ModelsSentence φ := by
  rw [models_iff]
  exact ⟨fun ⟨Rs, h⟩ ↦ (I.modelsSentence_liftSentence_iff Fin.elim0 Rs φ).mp h,
    fun h ↦ ⟨fun i ↦ Fin.elim0 i, (I.modelsSentence_liftSentence_iff Fin.elim0 _ φ).mpr h⟩⟩

private def appendArities {k₁ k₂ : ℕ} (ar₁ : Fin k₁ → ℕ) (ar₂ : Fin k₂ → ℕ) :
    Fin (k₁ + k₂) → ℕ :=
  fun i ↦ if h : i.1 < k₁ then ar₁ ⟨i.1, h⟩ else ar₂ ⟨i.1 - k₁, by omega⟩

private def liftInjBody {k' k : ℕ} (ar' : Fin k' → ℕ) (ar : Fin k → ℕ) (idx : Fin k' → Fin k)
    (har : ∀ j, ar (idx j) = ar' j) (φ : (relLanguageWithConst (sig.extend ar') C).Sentence) :
    (relLanguageWithConst (sig.extend ar) C).Sentence :=
  (extendPredLHom (sig₁ := sig.extend ar') (sig₂ := sig.extend ar) C
    (fun
      | .inl P => .inl P
      | .inr p => .inr (ULift.up (idx p.down)))
    (fun
      | .inl _ => rfl
      | .inr p => har p.down)).onSentence φ

private theorem models_liftInjBody_iff {N : Type w} (I : RelInstance sig C N) {k' k : ℕ}
    {ar' : Fin k' → ℕ} {ar : Fin k → ℕ} (idx : Fin k' → Fin k) (har : ∀ j, ar (idx j) = ar' j)
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain))
    (φ : (relLanguageWithConst (sig.extend ar') C).Sentence) :
    (I.extendRels Rs).ModelsSentence (liftInjBody ar' ar idx har φ) ↔
      (I.extendRels (fun j : Fin k' ↦
        {t | (fun i ↦ t (Fin.cast (har j) i)) ∈ Rs (idx j)})).ModelsSentence φ := by
  refine realize_extendPredLHom_iff _ _ (I.extendRels _) (I.extendRels Rs) (by simp)
    (fun P ts ↦ ?_) φ
  rcases P with P | p
  · rw [show (⟨Sum.inl P, fun i ↦ ts (Fin.cast rfl i)⟩ : RelAtom _ _) ∈
        (I.extendRels Rs).facts ↔ _ from
        RelInstance.mem_extendRels_facts_inl_iff _ _ _ _,
      RelInstance.mem_extendRels_facts_inl_iff]
    rfl
  · rw [show (⟨Sum.inr (ULift.up (idx p.down)), _⟩ : RelAtom _ _) ∈
        (I.extendRels Rs).facts ↔ _ from
        RelInstance.mem_extendRels_facts_inr_iff _ _ _ _,
      RelInstance.mem_extendRels_facts_inr_iff]
    exact ⟨fun ⟨t, ht, hs⟩ ↦ ⟨fun i ↦ t (Fin.cast (har p.down).symm i), ht,
        funext fun i ↦ by simpa using congrFun hs (Fin.cast (har p.down).symm i)⟩,
      fun ⟨t, ht, hs⟩ ↦ ⟨fun i ↦ t (Fin.cast (har p.down) i), by simpa using ht,
        funext fun i ↦ congrFun hs (Fin.cast (har p.down) i)⟩⟩

/-- Conjunction of two existential second-order sentences over `(sig, C)`. -/
def and (Ψ₁ Ψ₂ : ExistsSO sig C) : ExistsSO sig C where
  numFresh := Ψ₁.numFresh + Ψ₂.numFresh
  arities := appendArities Ψ₁.arities Ψ₂.arities
  body := liftInjBody Ψ₁.arities _ (Fin.castAdd _) (fun j ↦ by simp [appendArities, j.2]) Ψ₁.body
    ⊓ liftInjBody Ψ₂.arities _ (Fin.natAdd _) (fun j ↦ by simp [appendArities]) Ψ₂.body

/-- Disjunction of two existential second-order sentences over `(sig, C)`. -/
def or (Ψ₁ Ψ₂ : ExistsSO sig C) : ExistsSO sig C where
  numFresh := Ψ₁.numFresh + Ψ₂.numFresh
  arities := appendArities Ψ₁.arities Ψ₂.arities
  body := liftInjBody Ψ₁.arities _ (Fin.castAdd _) (fun j ↦ by simp [appendArities, j.2]) Ψ₁.body
    ⊔ liftInjBody Ψ₂.arities _ (Fin.natAdd _) (fun j ↦ by simp [appendArities]) Ψ₂.body

private def combineRels {N : Type w} (I : RelInstance sig C N) {k₁ k₂ : ℕ} {ar₁ : Fin k₁ → ℕ}
    {ar₂ : Fin k₂ → ℕ} (Rs₁ : ∀ i : Fin k₁, Set (Fin (ar₁ i) → I.domain))
    (Rs₂ : ∀ i : Fin k₂, Set (Fin (ar₂ i) → I.domain)) :
    ∀ i : Fin (k₁ + k₂), Set (Fin (appendArities ar₁ ar₂ i) → I.domain) := fun i ↦
  if h : i.1 < k₁ then {t | (fun a ↦ t (Fin.cast (by simp [appendArities, h]) a)) ∈ Rs₁ ⟨i.1, h⟩}
  else {t | (fun a ↦ t (Fin.cast (by simp [appendArities, h]) a)) ∈ Rs₂ ⟨i.1 - k₁, by omega⟩}

private theorem models_combine_lr {N : Type w} (I : RelInstance sig C N) {k₁ k₂ : ℕ}
    {ar₁ : Fin k₁ → ℕ} {ar₂ : Fin k₂ → ℕ} (Rs₁ : ∀ i : Fin k₁, Set (Fin (ar₁ i) → I.domain))
    (Rs₂ : ∀ i : Fin k₂, Set (Fin (ar₂ i) → I.domain)) :
    (∀ φ₁ h1, (I.extendRels (combineRels I Rs₁ Rs₂)).ModelsSentence
      (liftInjBody ar₁ _ (Fin.castAdd _) h1 φ₁) ↔ (I.extendRels Rs₁).ModelsSentence φ₁) ∧
    (∀ φ₂ h2, (I.extendRels (combineRels I Rs₁ Rs₂)).ModelsSentence
      (liftInjBody ar₂ _ (Fin.natAdd _) h2 φ₂) ↔ (I.extendRels Rs₂).ModelsSentence φ₂) := by
  have cm {k : ℕ} {ar : Fin k → ℕ} (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain))
      {i j : Fin k} (hij : i = j) {m : ℕ} (ha : ar i = m) (hb : m = ar j) (t) :
      (fun a ↦ t (Fin.cast hb (Fin.cast ha a))) ∈ Rs i ↔ t ∈ Rs j := by
    subst hij
    rfl
  refine ⟨fun φ₁ h1 ↦ ?_, fun φ₂ h2 ↦ ?_⟩ <;> rw [models_liftInjBody_iff] <;>
    exact iff_of_eq (congrArg (fun Rs' ↦ (I.extendRels Rs').ModelsSentence _) (funext fun j ↦
      Set.ext fun t ↦ by
        simp only [Set.mem_ofPred_eq, combineRels, Fin.val_castAdd, Fin.val_natAdd, j.isLt,
          Nat.not_lt.mpr (Nat.le_add_right k₁ j.1), ↓reduceDIte]
        first | exact cm Rs₁ (Fin.ext rfl) _ _ t | exact cm Rs₂ (Fin.ext (by simp)) _ _ t))

private lemma modelsSentence_bin_iff {N : Type w} {sig' : RelSignature.{u}}
    (I : RelInstance sig' C N) (Φ₁ Φ₂ : (relLanguageWithConst sig' C).Sentence) :
    (I.ModelsSentence (Φ₁ ⊓ Φ₂) ↔ I.ModelsSentence Φ₁ ∧ I.ModelsSentence Φ₂) ∧
    (I.ModelsSentence (Φ₁ ⊔ Φ₂) ↔ I.ModelsSentence Φ₁ ∨ I.ModelsSentence Φ₂) := by
  simp only [RelInstance.modelsSentence_iff, Sentence.Realize, Formula.Realize,
    PaperLib.RelLanguage.Sentence.relativizeTop_def]
  exact ⟨BoundedFormula.realize_inf, BoundedFormula.realize_sup⟩

/-- Semantic characterization of `ExistsSO.and`. -/
@[simp] theorem and_models_iff {N : Type w} (Ψ₁ Ψ₂ : ExistsSO sig C) (I : RelInstance sig C N) :
    (Ψ₁.and Ψ₂).Models I ↔ Ψ₁.Models I ∧ Ψ₂.Models I := by
  simp only [models_iff, and, fun Φ₁ Φ₂ Rs ↦ (modelsSentence_bin_iff (I.extendRels Rs) Φ₁ Φ₂).1]
  exact ⟨fun ⟨Rs, h₁, h₂⟩ ↦ ⟨⟨_, (models_liftInjBody_iff I (Fin.castAdd _) _ Rs Ψ₁.body).mp h₁⟩,
      ⟨_, (models_liftInjBody_iff I (Fin.natAdd _) _ Rs Ψ₂.body).mp h₂⟩⟩,
    fun ⟨⟨Rs₁, h₁⟩, ⟨Rs₂, h₂⟩⟩ ↦ ⟨combineRels I Rs₁ Rs₂,
      (models_combine_lr I Rs₁ Rs₂).1 _ _ |>.mpr h₁, (models_combine_lr I Rs₁ Rs₂).2 _ _ |>.mpr h₂⟩⟩

/-- Semantic characterization of `ExistsSO.or`. -/
@[simp] theorem or_models_iff {N : Type w} (Ψ₁ Ψ₂ : ExistsSO sig C) (I : RelInstance sig C N) :
    (Ψ₁.or Ψ₂).Models I ↔ Ψ₁.Models I ∨ Ψ₂.Models I := by
  simp only [models_iff, or, fun Φ₁ Φ₂ Rs ↦ (modelsSentence_bin_iff (I.extendRels Rs) Φ₁ Φ₂).2]
  exact ⟨fun ⟨Rs, h⟩ ↦ h.elim
      (fun h₁ ↦ .inl ⟨_, (models_liftInjBody_iff I (Fin.castAdd _) _ Rs Ψ₁.body).mp h₁⟩)
      (fun h₂ ↦ .inr ⟨_, (models_liftInjBody_iff I (Fin.natAdd _) _ Rs Ψ₂.body).mp h₂⟩),
    fun h ↦ h.elim (fun ⟨Rs₁, h₁⟩ ↦ ⟨combineRels I Rs₁ (fun _ ↦ ∅),
        .inl ((models_combine_lr I Rs₁ (fun _ ↦ ∅)).1 _ _ |>.mpr h₁)⟩)
      (fun ⟨Rs₂, h₂⟩ ↦ ⟨combineRels I (fun _ ↦ ∅) Rs₂,
        .inr ((models_combine_lr I (fun _ ↦ ∅) Rs₂).2 _ _ |>.mpr h₂)⟩)⟩

private def extendRelsIso {N₁ : Type w₁} {N₂ : Type w₂} {I : RelInstance sig C N₁}
    {J : RelInstance sig C N₂} (e : I.Iso J) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain)) :
    (I.extendRels Rs).Iso
      (J.extendRels (fun i ↦ {t | (fun a ↦ e.toEquiv.symm (t a)) ∈ Rs i})) where
  toEquiv := e.toEquiv
  map_const := e.map_const
  inv_const := e.inv_const
  map_fact_iff {a} ha := by
    have hd : ∀ i, a.args i ∈ I.domain := fun i ↦ by simpa using ha i
    rcases a with ⟨P | p, ts⟩
    · rw [show (⟨Sum.inl P, ts⟩ : RelAtom _ _) ∈ (I.extendRels Rs).facts ↔ _ from
          RelInstance.mem_extendRels_facts_inl_iff _ _ _ _,
        RelInstance.mem_extendRels_facts_inl_iff]
      exact e.map_fact_iff hd
    · rw [show (⟨Sum.inr p, ts⟩ : RelAtom _ _) ∈ (I.extendRels Rs).facts ↔ _ from
          RelInstance.mem_extendRels_facts_inr_iff _ _ _ _,
        RelInstance.mem_extendRels_facts_inr_iff]
      refine ⟨fun ⟨t, ht, hts⟩ ↦ ⟨fun i ↦ e.toEquiv ⟨ts i, hd i⟩, ?_, rfl⟩,
        fun ⟨t, ht, hts⟩ ↦ ⟨fun a ↦ e.toEquiv.symm (t a), ht, funext fun a ↦ ?_⟩⟩
      · simp only [Set.mem_ofPred_eq]
        rwa [show (fun a ↦ e.toEquiv.symm (e.toEquiv ⟨ts a, hd a⟩)) = t from
          funext fun a ↦ by rw [Equiv.symm_apply_apply]; exact Subtype.ext (congrFun hts a)]
      · have hsub : e.toEquiv ⟨ts a, hd a⟩ = t a := Subtype.ext (congrFun hts a)
        have hts0 : ts a = ((e.toEquiv.symm (e.toEquiv ⟨ts a, hd a⟩) : I.domain) : C ⊕ N₁) := by
          simp
        exact hts0.trans (congrArg (fun x ↦ (e.toEquiv.symm x).1) hsub)

/-- Existential second-order satisfaction is invariant under relational instance isomorphisms. -/
theorem Iso.models_iff {N₁ : Type w₁} {N₂ : Type w₂} {I : RelInstance sig C N₁}
    {J : RelInstance sig C N₂} (e : I.Iso J) (Ψ : ExistsSO sig C) : Ψ.Models I ↔ Ψ.Models J := by
  rw [ExistsSO.models_iff, ExistsSO.models_iff]
  exact ⟨fun ⟨Rs, hRs⟩ ↦ ⟨_, (extendRelsIso e Rs).modelsSentence_iff Ψ.body |>.mp hRs⟩,
    fun ⟨Rs, hRs⟩ ↦ ⟨_, (extendRelsIso e.symm Rs).modelsSentence_iff Ψ.body |>.mp hRs⟩⟩

end ExistsSO

/-- Binary graph signature with a single binary edge predicate `()`. -/
@[expose, reducible] def graphSig : RelSignature.{0} where
  Pred := Unit
  arity _ := 2

/-- Arity of the unique predicate of `graphSig` is `2`. -/
@[simp] theorem graphSig_arity (u : Unit) : graphSig.arity u = 2 := rfl

/-- Canonical relational instance representing a simple graph `G : SimpleGraph V`. -/
@[expose] def graphToRelInstance {V : Type w} (G : SimpleGraph V) :
    RelInstance graphSig Empty V where
  facts := {a | ∃ u v : V, G.Adj u v ∧ a = ⟨(), ![Sum.inr u, Sum.inr v]⟩}
  domain := Set.range Sum.inr
  mem_domain_of_mem_facts := by
    rintro a ⟨u, v, _, rfl⟩ i
    fin_cases i <;> [exact ⟨u, rfl⟩; exact ⟨v, rfl⟩]

/-- Membership of an adjacency atom in `graphToRelInstance G` matches `G.Adj u v`. -/
@[simp] theorem mem_graphToRelInstance_facts_iff {V : Type w} (G : SimpleGraph V) (u v : V) :
    (⟨(), ![Sum.inr u, Sum.inr v]⟩ : RelAtom graphSig (Empty ⊕ V)) ∈
        (graphToRelInstance G).facts ↔ G.Adj u v := by
  refine ⟨fun ⟨u', v', hadj, heq⟩ ↦ ?_, fun hadj ↦ ⟨u, v, hadj, rfl⟩⟩
  have hargs : (![Sum.inr u, Sum.inr v] : Fin 2 → Empty ⊕ V) = ![Sum.inr u', Sum.inr v'] :=
    eq_of_heq (RelAtom.ext_iff.mp heq).2
  rw [Sum.inr.inj (congrFun hargs 0), Sum.inr.inj (congrFun hargs 1)]
  exact hadj

private def sumInrVal {V : Type w} : Empty ⊕ V → V
  | .inl e => Empty.elim e
  | .inr v => v

/-- Canonical `relLanguageWithConst (sig.extend ar) Empty`-structure on `V` interpreting base
predicates by `interp` and fresh existential predicates by `Rs`. -/
@[expose, instance_reducible]
def canonicalExtendStructure (sig : RelSignature.{u}) {V : Type w}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) :
    (relLanguageWithConst (sig.extend ar) Empty).Structure V where
  funMap {n} f := match n, f with
    | _, .inl e => Empty.elim e
    | 0, .inr e => Empty.elim e
    | _ + 1, .inr e => isEmptyElim e
  RelMap {n} r xs := match n, r with
    | _, .inl (.pred (Sum.inl P)) => interp P xs
    | _, .inl (.pred (Sum.inr p)) => xs ∈ Rs p.down
    | _, .inl .top => True
    | _, .inr e => Empty.elim e

private def termVarIdx {sig : RelSignature.{u}} {n : ℕ} :
    (relLanguageWithConst sig Empty).Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => i
  | .func (l := 0) (.inl e) _ | .func (l := _ + 1) (.inl e) _
  | .func (l := 0) (.inr e) _ => Empty.elim e
  | .func (l := _ + 1) (.inr e) _ => isEmptyElim e

private lemma termVarIdx_eq {sig : RelSignature.{u}} {n : ℕ}
    (t : (relLanguageWithConst sig Empty).Term (Empty ⊕ Fin n)) :
    t = Term.var (.inr (termVarIdx t)) := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact Empty.elim e
    | inr _ => rfl
  | @func m f _ =>
    cases m with
    | zero =>
      cases f with
      | inl e => exact Empty.elim e
      | inr e => exact Empty.elim e
    | succ _ =>
      cases f with
      | inl e => exact Empty.elim e
      | inr e => exact isEmptyElim e

private theorem realize_relativizeTop_canonical {sig : RelSignature.{u}} {V : Type w}
    (I : RelInstance sig Empty V) (hdom : I.domain = Set.range Sum.inr)
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop)
    (hfacts : ∀ P (xs : Fin (sig.arity P) → V),
      (⟨P, fun i ↦ Sum.inr (xs i)⟩ : RelAtom sig (Empty ⊕ V)) ∈ I.facts ↔ interp P xs)
    {k : ℕ} {ar : Fin k → ℕ} (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) :
    let IR := I.extendRels (fun i ↦ {t | (fun a ↦ sumInrVal (t a).1) ∈ Rs i})
    let pt (v : V) : IR.Carrier := RelInstance.ofTerm _ (Sum.inr v) (hdom ▸ ⟨v, rfl⟩)
    ∀ {n : ℕ} (φ : (relLanguageWithConst (sig.extend ar) Empty).BoundedFormula Empty n)
      (xs : Fin n → V),
      @BoundedFormula.Realize _ IR.Carrier (RelInstance.instStructureCarrier _) _ _
          (PaperLib.RelLanguage.BoundedFormula.relativizeTop φ) Empty.elim (fun i ↦ pt (xs i)) ↔
        @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ _
          φ Empty.elim xs := by
  intro IR pt n φ
  let _ := RelInstance.instStructureCarrier IR
  let _ := canonicalExtendStructure sig interp Rs
  have hpt_inj : Function.Injective pt := fun u v h ↦ Sum.inr.inj (congrArg Subtype.val
    (@RelInstance.ofTerm_injective _ _ _ IR ⟨Sum.inr u, hdom ▸ ⟨u, rfl⟩⟩
      ⟨Sum.inr v, hdom ▸ ⟨v, rfl⟩⟩ h))
  -- Step 1: Structural induction on bounded formulas over `sig.extend ar`.
  induction φ with
  | falsum => intro _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs
    rw [PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary_equal,
      termVarIdx_eq t₁, termVarIdx_eq t₂]
    simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
    exact hpt_inj.eq_iff
  | rel R ts =>
    intro xs
    rw [PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary_rel]
    have hreal {W : Type w} [s : (relLanguageWithConst (sig.extend ar) Empty).Structure W]
        (f : Fin _ → W) : (fun j ↦ Term.realize (Sum.elim Empty.elim f) (ts j)) =
        fun j ↦ f (termVarIdx (ts j)) := funext fun j ↦ by rw [termVarIdx_eq (ts j)]; rfl
    rcases R with ⟨P | ⟨⟩⟩ | r
    · simp only [BoundedFormula.Realize, hreal]
      have hmem : ∀ j, Sum.inr (xs (termVarIdx (ts j))) ∈ IR.domain := fun j ↦
        hdom ▸ ⟨xs (termVarIdx (ts j)), rfl⟩
      rw [show (fun j ↦ pt (xs (termVarIdx (ts j)))) = fun j ↦ IR.ofTerm _ (hmem j) from rfl,
        RelInstance.relMap_pred_ofTerm_iff IR P _ hmem]
      rcases P with P₀ | p
      · dsimp only [canonicalExtendStructure]
        change (⟨Sum.inl P₀, fun i ↦ Sum.inr (xs (termVarIdx (ts i)))⟩ :
            RelAtom (sig.extend ar) (Empty ⊕ V)) ∈ IR.facts ↔ interp P₀ _
        rw [RelInstance.mem_extendRels_facts_inl_iff]
        exact hfacts P₀ _
      · dsimp only [canonicalExtendStructure]
        change (⟨Sum.inr ⟨p.down⟩, fun i ↦ Sum.inr (xs (termVarIdx (ts i)))⟩ :
            RelAtom (sig.extend ar) (Empty ⊕ V)) ∈ IR.facts ↔ _
        rw [RelInstance.mem_extendRels_facts_inr_iff]
        exact ⟨fun ⟨t, ht, hteq⟩ ↦ by rwa [show (fun a ↦ xs (termVarIdx (ts a))) =
            fun a ↦ sumInrVal (t a).1 from funext fun a ↦ by rw [← congrFun hteq a]; rfl],
          fun h ↦ ⟨fun a ↦ ⟨_, hmem a⟩, h, rfl⟩⟩
    · simp only [BoundedFormula.Realize, hreal]
      rw [show (fun j : Fin 1 ↦ pt (xs (termVarIdx (ts j)))) = ![pt (xs (termVarIdx (ts 0)))] from
        funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl]
      change @Structure.RelMap _ IR.Carrier (RelInstance.instStructureCarrier IR) 1
        (relLanguageWithConst.topRel _ _) _ ↔ True
      rw [RelInstance.relMap_top_iff, RelInstance.Carrier.memDomain_iff_exists_ofTerm]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Sum.inr _, hdom ▸ ⟨_, rfl⟩, rfl⟩⟩
    · exact Empty.elim r
  | imp φ ψ ihφ ihψ =>
    intro xs
    rw [PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary_imp]
    simp only [BoundedFormula.Realize, ← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      ihφ xs, ihψ xs]
  | @all n φ ih =>
    -- Step 2: Quantifier relativization to `topRel` matches quantification over `V`.
    intro xs
    rw [PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary_all]
    simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_fin_one, Fin.snoc_last]
    have hsnoc (v : V) : (fun i : Fin (n + 1) ↦ pt (Fin.snoc (α := fun _ ↦ V) xs v i)) =
        Fin.snoc (fun i ↦ pt (xs i)) (pt v) := funext fun i ↦ by
      induction i using Fin.lastCases <;> simp
    refine ⟨fun hall v ↦ ?_, fun hall x hx ↦ ?_⟩
    · have hv := hall (pt v) ((RelInstance.relMap_top_iff IR (pt v)).mpr
        ((RelInstance.Carrier.memDomain_iff_exists_ofTerm IR (pt v)).mpr
          ⟨Sum.inr v, hdom ▸ ⟨v, rfl⟩, rfl⟩))
      rw [← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def, ← hsnoc v] at hv
      exact (ih _).mp hv
    · have hx' : @Structure.RelMap _ IR.Carrier (RelInstance.instStructureCarrier IR) 1
          (relLanguageWithConst.topRel _ _) ![x] := by
        convert hx using 1
        funext i
        fin_cases i
        rfl
      obtain ⟨t, ht, rfl⟩ := (RelInstance.Carrier.memDomain_iff_exists_ofTerm IR x).mp
        ((RelInstance.relMap_top_iff IR x).mp hx')
      rcases t with e | v
      · exact Empty.elim e
      · rw [show IR.ofTerm (Sum.inr v) ht = pt v from rfl,
          ← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def, ← hsnoc v]
        exact (ih _).mpr (hall v)

/-- Characterization of `ExistsSO.Models` on a pure-null relational instance (`domain = range inr`)
in terms of `canonicalExtendStructure`. -/
theorem existsSO_of_rangeInr_models_iff {sig : RelSignature.{u}} {V : Type w}
    (I : RelInstance sig Empty V) (hdom : I.domain = Set.range Sum.inr)
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop)
    (hfacts : ∀ P (xs : Fin (sig.arity P) → V),
      (⟨P, fun i ↦ Sum.inr (xs i)⟩ : RelAtom sig (Empty ⊕ V)) ∈ I.facts ↔ interp P xs)
    (Ψ : ExistsSO sig Empty) :
    Ψ.Models I ↔ ∃ Rs : ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → V),
      @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs)
        _ 0 Ψ.body Empty.elim Fin.elim0 := by
  rw [ExistsSO.models_iff]
  let pull (Rs : ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → V)) :
      ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → I.domain) :=
    fun i ↦ {t | (fun a ↦ sumInrVal (t a).1) ∈ Rs i}
  refine ⟨fun ⟨Rs, hRs⟩ ↦ ?_, fun ⟨Rs, hRs⟩ ↦ ⟨pull Rs, ?_⟩⟩
  · let RsV : ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → V) :=
      fun i ↦ {t | (fun a ↦ (⟨Sum.inr (t a), hdom ▸ ⟨t a, rfl⟩⟩ : I.domain)) ∈ Rs i}
    have hpull : pull RsV = Rs := funext fun i ↦ Set.ext fun t ↦ iff_of_eq <| congrArg (· ∈ Rs i) <|
      funext fun a ↦ match hta : t a with
        | ⟨.inl e, _⟩ => Empty.elim e
        | ⟨.inr _, _⟩ => by simp only [sumInrVal, hta]
    rw [← hpull, ExistsSO.modelsSentence_top_iff] at hRs
    exact ⟨RsV, (realize_relativizeTop_canonical I hdom interp hfacts RsV Ψ.body Fin.elim0).mp
      (by convert hRs)⟩
  · rw [ExistsSO.modelsSentence_top_iff]
    convert (realize_relativizeTop_canonical I hdom interp hfacts Rs Ψ.body Fin.elim0).mpr hRs

private abbrev graphRelStruct {V : Type w} (G : SimpleGraph V) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) :=
  canonicalExtendStructure graphSig (fun _ xs ↦ G.Adj (xs 0) (xs 1)) Rs

private theorem existsSO_graph_mk_models_iff {V : Type w} (G : SimpleGraph V) (k : ℕ)
    (ar : Fin k → ℕ) (body : (relLanguageWithConst (graphSig.extend ar) Empty).Sentence) :
    (⟨k, ar, body⟩ : ExistsSO graphSig Empty).Models (graphToRelInstance G) ↔
      ∃ Rs : ∀ i : Fin k, Set (Fin (ar i) → V),
        @BoundedFormula.Realize _ V (graphRelStruct G Rs) _ 0 body Empty.elim Fin.elim0 :=
  existsSO_of_rangeInr_models_iff (graphToRelInstance G) rfl (fun _ xs ↦ G.Adj (xs 0) (xs 1))
    (fun () xs ↦ by
      rw [show (⟨(), fun i ↦ Sum.inr (xs i)⟩ : RelAtom graphSig (Empty ⊕ V)) =
        ⟨(), ![Sum.inr (xs 0), Sum.inr (xs 1)]⟩ by congr 1; funext j; fin_cases j <;> rfl,
        mem_graphToRelInstance_facts_iff]) ⟨k, ar, body⟩

/-- Language homomorphism from `Language.graph` into `relLanguageWithConst graphSig Empty`. -/
@[expose] def graphLangToRelLHom : Language.graph →ᴸ relLanguageWithConst graphSig Empty where
  onFunction _ f := isEmptyElim f
  onRelation _
    | .adj => .inl (RelSym.pred ())

/-- Satisfaction of any `Language.graph` sentence agrees with `graphLangToRelLHom`. -/
theorem modelsSentence_graphLangToRel_iff {V : Type w} (G : SimpleGraph V)
    (φ : Language.graph.Sentence) :
    @Sentence.Realize Language.graph V G.structure φ ↔
      (graphToRelInstance G).ModelsSentence (graphLangToRelLHom.onSentence φ) := by
  rw [← ExistsSO.ofSentence_models_iff]
  dsimp only [ExistsSO.ofSentence]
  rw [existsSO_graph_mk_models_iff]
  let Rs0 : ∀ i : Fin 0, Set (Fin (Fin.elim0 i) → V) := fun i ↦ Fin.elim0 i
  let _ : Language.graph.Structure V := G.structure
  let _ := graphRelStruct G Rs0
  let _ := (RelSignature.extendLHom graphSig Fin.elim0 Empty).reduct V
  have hL : @Sentence.Realize Language.graph V G.structure φ ↔
      @Sentence.Realize _ V (graphRelStruct G Rs0)
        ((RelSignature.extendLHom graphSig Fin.elim0 Empty).onSentence
          (graphLangToRelLHom.onSentence φ)) :=
    (@LHom.realize_onSentence _ _ V _ _ graphLangToRelLHom
      ⟨fun {n} f _ ↦ isEmptyElim f, fun {n} r xs ↦ by cases r; rfl⟩ φ).symm.trans
      (@LHom.realize_onSentence _ _ V _ _ (RelSignature.extendLHom graphSig Fin.elim0 Empty)
        (LHom.isExpansionOn_reduct _ V) _).symm
  have hreal0 (ψ : (relLanguageWithConst (graphSig.extend Fin.elim0) Empty).Sentence) :
      @BoundedFormula.Realize _ V (graphRelStruct G Rs0) _ 0 ψ Empty.elim Fin.elim0 ↔
      @Sentence.Realize _ V (graphRelStruct G Rs0) ψ := by
    rw [Sentence.Realize, Formula.Realize]
    exact iff_of_eq (by congr 1; exact Subsingleton.elim _ _)
  refine ⟨fun h ↦ ⟨Rs0, (hreal0 _).mpr (by rw [RelSignature.liftSentence_def]; exact hL.mp h)⟩,
    fun ⟨Rs, hRs⟩ ↦ hL.mpr ((hreal0 _).mp (by
      rwa [show Rs = Rs0 from funext fun i ↦ Fin.elim0 i] at hRs))⟩

/-! ### 2. Graph `ESO`-Definability and Ehrenfeucht–Fraïssé Cycle Separation -/

private lemma snoc_at {W : Type*} {n : ℕ} (v : Fin n → W) (a : W) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ W) v a i = if h : i.1 < n then v ⟨i.1, h⟩ else a := by
  split_ifs with h
  · exact Fin.snoc_castSucc (α := fun _ ↦ W) a v ⟨i.1, h⟩
  · rw [show i = Fin.last n from Fin.ext (by rw [Fin.val_last]; omega), Fin.snoc_last]

private abbrev RBF (sig : RelSignature.{u}) {k : ℕ} (ar : Fin k → ℕ) (n : ℕ) :=
  (relLanguageWithConst (sig.extend ar) Empty).BoundedFormula Empty n

private abbrev rPred {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ}
    (P : sig.Pred) {n : ℕ} (vs : Fin (sig.arity P) → Fin n) : RBF sig ar n :=
  BoundedFormula.rel (Sum.inl (RelSym.pred (Sum.inl P))) (fun i ↦ Term.var (.inr (vs i)))

private abbrev rFresh {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ}
    (p : Fin k) {m : ℕ} (hm : ar p = m) {n : ℕ} (vs : Fin m → Fin n) : RBF sig ar n :=
  BoundedFormula.rel (Sum.inl (RelSym.pred (Sum.inr (ULift.up p))))
    (fun i ↦ Term.var (.inr (vs (Fin.cast hm i))))

private abbrev rEq {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} {n : ℕ}
    (i j : Fin n) : RBF sig ar n :=
  BoundedFormula.equal (Term.var (.inr i)) (Term.var (.inr j))

private abbrev gEdge {k : ℕ} {ar : Fin k → ℕ} {n : ℕ} (i j : Fin n) : RBF graphSig ar n :=
  rPred () ![i, j]

private lemma realize_rFresh1 {sig : RelSignature.{u}} {V : Type w}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) (p : Fin k) (hp : ar p = 1) {n : ℕ} (a : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ _
      (rFresh (sig := sig) p hp ![a]) v xs ↔ (![xs a] ∘ Fin.cast hp) ∈ Rs p := by
  change ((xs ∘ ![a]) ∘ Fin.cast hp) ∈ Rs p ↔ _
  rw [show xs ∘ ![a] = ![xs a] from funext fun i ↦ by fin_cases i; rfl]

private lemma realize_rFresh2 {sig : RelSignature.{u}} {V : Type w}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) (p : Fin k) (hp : ar p = 2) {n : ℕ} (a b : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ _
      (rFresh (sig := sig) p hp ![a, b]) v xs ↔ (![xs a, xs b] ∘ Fin.cast hp) ∈ Rs p := by
  change ((xs ∘ ![a, b]) ∘ Fin.cast hp) ∈ Rs p ↔ _
  rw [show xs ∘ ![a, b] = ![xs a, xs b] from funext fun i ↦ by fin_cases i <;> rfl]

private lemma realize_rEq {sig : RelSignature.{u}} {V : Type w}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) {n : ℕ} (i j : Fin n) (v : Empty → V)
    (xs : Fin n → V) :
    @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ _
      (rEq (sig := sig) (ar := ar) i j) v xs ↔ xs i = xs j := Iff.rfl

private lemma realize_gEdge {V : Type w} (G : SimpleGraph V) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) {n : ℕ} (i j : Fin n) (v : Empty → V)
    (xs : Fin n → V) :
    @BoundedFormula.Realize _ V (graphRelStruct G Rs) _ _
      (gEdge (k := k) (ar := ar) i j) v xs ↔ G.Adj (xs i) (xs j) := Iff.rfl

private def strictOrderFormula {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ}
    (p : Fin k) (hp : ar p = 2) : RBF sig ar 0 :=
  (∀' (∼ (rFresh p hp ![0, 0]))) ⊓
    (∀' (∀' (∀' (rFresh p hp ![0, 1] ⟹ rFresh p hp ![1, 2] ⟹ rFresh p hp ![0, 2])))) ⊓
    (∀' (∀' (rFresh p hp ![0, 1] ⊔ rEq 0 1 ⊔ rFresh p hp ![1, 0])))

private theorem realize_strictOrderFormula {sig : RelSignature.{u}} {V : Type w}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) (p : Fin k) (hp : ar p = 2) :
    @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ 0
        (strictOrderFormula p hp) Empty.elim Fin.elim0 ↔
      let lt : V → V → Prop := fun x y ↦ (![x, y] ∘ Fin.cast hp) ∈ Rs p
      (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z) ∧
        (∀ x y, lt x y ∨ x = y ∨ lt y x) := by
  let _ := canonicalExtendStructure sig interp Rs
  simp only [strictOrderFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    realize_rFresh2, realize_rEq, snoc_at, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.lt_irrefl,
    Nat.zero_lt_succ, dite_true, dite_false]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun x y ↦ or_assoc.mp (h3 x y)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun x y ↦ or_assoc.mpr (h3 x y)⟩⟩

/-- An injective ranking `rk : V → ℕ` induces a strict total order on `V`. -/
theorem strictOrder_of_inj_lt {V : Type w} (rk : V → ℕ) (hrk : Function.Injective rk) :
    (∀ x : V, ¬ rk x < rk x) ∧ (∀ x y z : V, rk x < rk y → rk y < rk z → rk x < rk z) ∧
      (∀ x y : V, rk x < rk y ∨ x = y ∨ rk y < rk x) :=
  ⟨fun _ ↦ lt_irrefl _, fun _ _ _ h1 h2 ↦ lt_trans h1 h2, fun x y ↦ by
    rcases lt_trichotomy (rk x) (rk y) with h | h | h
    · exact .inl h
    · exact .inr (.inl (hrk h))
    · exact .inr (.inr h)⟩

/-- Every strict total order on a finite type `V` is order-isomorphic to `Fin (Fintype.card V)`. -/
theorem strictOrder_rank_equiv {V : Type w} [Fintype V] (lt : V → V → Prop)
    (hirr : ∀ x, ¬ lt x x) (htr : ∀ x y z, lt x y → lt y z → lt x z)
    (htri : ∀ x y, lt x y ∨ x = y ∨ lt y x) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i j, lt (e i) (e j) ↔ i < j := by
  classical
  have : IsStrictTotalOrder V lt :=
    { irrefl := hirr
      trans := htr
      trichotomous := fun a b h1 h2 ↦ ((htri a b).resolve_left h1).resolve_right h2 }
  let _ : LinearOrder V := linearOrderOfSTO lt
  let e := Fintype.orderIsoFinOfCardEq V rfl
  exact ⟨e.toEquiv, fun i j ↦ e.lt_iff_lt⟩

/-- `ExistsSO` sentence over `graphSig` expressing 3-colorability (`G.Colorable 3`). -/
def esoThreeColorable : ExistsSO graphSig Empty where
  numFresh := 3
  arities := fun _ ↦ 1
  body := (∀' (rFresh 0 rfl ![0] ⊔ rFresh 1 rfl ![0] ⊔ rFresh 2 rfl ![0])) ⊓
    (∀' (∀' (gEdge 0 1 ⟹
      (∼ (rFresh 0 rfl ![0] ⊓ rFresh 0 rfl ![1])) ⊓
      (∼ (rFresh 1 rfl ![0] ⊓ rFresh 1 rfl ![1])) ⊓
      (∼ (rFresh 2 rfl ![0] ⊓ rFresh 2 rfl ![1])))))

/-- `esoThreeColorable` characterizes 3-colorability on all simple graphs. -/
theorem esoThreeColorable_models_iff {V : Type w} (G : SimpleGraph V) :
    esoThreeColorable.Models (graphToRelInstance G) ↔ G.Colorable 3 := by
  classical
  dsimp only [esoThreeColorable]
  rw [existsSO_graph_mk_models_iff]
  constructor
  · rintro ⟨Rs, hRs⟩
    let _ := graphRelStruct G Rs
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_sup,
      BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_rFresh1, snoc_at,
      Fin.val_zero, Fin.val_one, Nat.lt_irrefl, Nat.zero_lt_succ, dite_true, dite_false,
      Fin.cast_refl, Function.comp_id] at hRs
    let col (v : V) : Fin 3 := if ![v] ∈ Rs 0 then 0 else if ![v] ∈ Rs 1 then 1 else 2
    have hmem (w : V) (i : Fin 3) (hi : col w = i) : ![w] ∈ Rs i := by
      have hw := hRs.1 w
      dsimp only [col] at hi
      split_ifs at hi with h0 h1 <;> subst hi <;> tauto
    refine ⟨⟨col, fun {u v} hadj hcol ↦ ?_⟩⟩
    have hd := hRs.2 u v hadj
    rcases (by omega : (col u).1 = 0 ∨ (col u).1 = 1 ∨ (col u).1 = 2) with h | h | h
    · exact hd.1.1 ⟨hmem u 0 (Fin.ext h), hmem v 0 (hcol.symm.trans (Fin.ext h))⟩
    · exact hd.1.2 ⟨hmem u 1 (Fin.ext h), hmem v 1 (hcol.symm.trans (Fin.ext h))⟩
    · exact hd.2 ⟨hmem u 2 (Fin.ext h), hmem v 2 (hcol.symm.trans (Fin.ext h))⟩
  · rintro ⟨c⟩
    refine ⟨fun i ↦ {t | c (t 0) = i}, ?_⟩
    let _ := graphRelStruct G (fun i : Fin 3 ↦ {t : Fin 1 → V | c (t 0) = i})
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_sup,
      BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_rFresh1, snoc_at,
      Fin.val_zero, Fin.val_one, Nat.lt_irrefl, Nat.zero_lt_succ, dite_true, dite_false,
      Fin.cast_refl, Function.comp_id]
    refine ⟨fun v ↦ ?_, fun u v hadj ↦ ⟨⟨fun ⟨hu, hv⟩ ↦ c.valid hadj (hu.trans hv.symm),
      fun ⟨hu, hv⟩ ↦ c.valid hadj (hu.trans hv.symm)⟩,
      fun ⟨hu, hv⟩ ↦ c.valid hadj (hu.trans hv.symm)⟩⟩
    rcases (by omega : (c v).1 = 0 ∨ (c v).1 = 1 ∨ (c v).1 = 2) with h | h | h
    · exact .inl (.inl (Fin.ext h))
    · exact .inl (.inr (Fin.ext h))
    · exact .inr (Fin.ext h)

/-- `ExistsSO` sentence over `graphSig` characterizing graph disconnectedness (`¬ G.Connected`). -/
def esoNonConnected : ExistsSO graphSig Empty where
  numFresh := 1
  arities := fun _ ↦ 1
  body := (∀' ⊥) ⊔ ((∃' (rFresh 0 rfl ![0])) ⊓ (∃' (∼ (rFresh 0 rfl ![0]))) ⊓
    (∀' (∀' (rFresh 0 rfl ![0] ⟹ gEdge 0 1 ⟹ rFresh 0 rfl ![1]))))

/-- `esoNonConnected` characterizes `¬ G.Connected` on every simple graph. -/
theorem esoNonConnected_models_iff {V : Type w} (G : SimpleGraph V) :
    esoNonConnected.Models (graphToRelInstance G) ↔ ¬ G.Connected := by
  dsimp only [esoNonConnected]
  rw [existsSO_graph_mk_models_iff]
  constructor
  · rintro ⟨Rs, hRs⟩ hconn
    let _ := graphRelStruct G Rs
    simp only [BoundedFormula.realize_sup, BoundedFormula.realize_all, BoundedFormula.realize_bot,
      BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_not,
      BoundedFormula.realize_imp, realize_rFresh1, snoc_at, Fin.val_zero, Fin.val_one,
      Nat.lt_irrefl, Nat.zero_lt_succ, dite_true, dite_false, Fin.cast_refl,
      Function.comp_id] at hRs
    rcases hRs with hempty | ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hcl⟩
    · exact hempty hconn.nonempty.some
    · obtain ⟨w⟩ := hconn u v
      have hr : ∀ {x y : V} (p : G.Walk x y), ![x] ∈ Rs 0 → ![y] ∈ Rs 0 := fun p hx ↦ by
        induction p with
        | nil => exact hx
        | cons ha _ ih => exact ih (hcl _ _ hx ha)
      exact hv (hr w hu)
  · intro hnot
    by_cases hne : Nonempty V
    · obtain ⟨u₀⟩ := hne
      have hex : ∃ v₀ : V, ¬ G.Reachable u₀ v₀ := by
        by_contra h
        push Not at h
        let _ : Nonempty V := ⟨u₀⟩
        exact hnot ⟨fun u v ↦ (h u).symm.trans (h v)⟩
      obtain ⟨v₀, hv₀⟩ := hex
      refine ⟨fun _ ↦ {t : Fin 1 → V | G.Reachable u₀ (t 0)}, ?_⟩
      let _ := graphRelStruct G (fun _ : Fin 1 ↦ {t : Fin 1 → V | G.Reachable u₀ (t 0)})
      simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
        BoundedFormula.realize_not, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        realize_rFresh1, snoc_at, Fin.val_zero, Fin.val_one, Nat.lt_irrefl, Nat.zero_lt_succ,
        dite_true, dite_false, Fin.cast_refl, Function.comp_id]
      exact Or.inr ⟨⟨⟨u₀, .refl u₀⟩, ⟨v₀, hv₀⟩⟩, fun _ _ hx ha ↦ hx.trans ha.reachable⟩
    · refine ⟨fun _ ↦ ∅, ?_⟩
      let _ := graphRelStruct G (fun _ : Fin 1 ↦ (∅ : Set (Fin 1 → V)))
      simp only [BoundedFormula.realize_sup, BoundedFormula.realize_all, BoundedFormula.realize_bot]
      exact Or.inl fun x ↦ hne ⟨x⟩

/-- `ExistsSO` sentence over `graphSig` characterizing connectivity on finite nonempty graphs. -/
def esoConnected : ExistsSO graphSig Empty where
  numFresh := 3
  arities := ![1, 2, 2]
  body := (∃' (rFresh 0 (by decide) ![0])) ⊓
    (∀' (∀' (rFresh 0 (by decide) ![0] ⟹ rFresh 0 (by decide) ![1] ⟹ rEq 0 1))) ⊓
    strictOrderFormula 2 (by decide) ⊓
    (∀' (∀' (rFresh 1 (by decide) ![0, 1] ⟹ gEdge 0 1 ⊓ rFresh 2 (by decide) ![0, 1]))) ⊓
    (∀' ((∼ (rFresh 0 (by decide) ![0])) ⟹ ∃' (rFresh 1 (by decide) ![1, 0])))

/-- `esoConnected` characterizes `G.Connected` on all finite nonempty graphs. -/
theorem esoConnected_models_iff {V : Type w} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    esoConnected.Models (graphToRelInstance G) ↔ G.Connected := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [show esoConnected.Models (graphToRelInstance G) ↔ ∃ Rs : ∀ i : Fin 3,
      Set (Fin (![1, 2, 2] i) → V), @BoundedFormula.Realize _ V (graphRelStruct G Rs) _ 0
        esoConnected.body Empty.elim Fin.elim0 from existsSO_graph_mk_models_iff G 3 _ _]
  constructor
  · -- Step 1: Forward soundness by strong induction along the finite strict total order.
    rintro ⟨Rs, hRs⟩
    let _ := graphRelStruct G Rs
    dsimp only [esoConnected] at hRs
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      BoundedFormula.realize_inf, realize_strictOrderFormula] at hRs
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, BoundedFormula.realize_inf, realize_rFresh1, realize_rFresh2,
      realize_rEq, realize_gEdge, snoc_at, Fin.val_zero, Fin.val_one, Nat.lt_irrefl,
      Nat.zero_lt_succ, dite_true, dite_false] at hRs
    rcases hRs with ⟨⟨⟨⟨⟨r, hr⟩, huniq⟩, hord⟩, hpar⟩, hcov⟩
    obtain ⟨e, he⟩ := strictOrder_rank_equiv
      (fun x y ↦ (![x, y] ∘ Fin.cast (by decide)) ∈ Rs 2) hord.1 hord.2.1 hord.2.2
    have hreach (k : ℕ) (hk : k < Fintype.card V) : G.Reachable r (e ⟨k, hk⟩) := by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases h0 : (![e ⟨k, hk⟩] ∘ Fin.cast (by decide)) ∈ Rs 0
        · rw [huniq _ r h0 hr]
        · obtain ⟨u, hu⟩ := hcov _ h0
          obtain ⟨ha, hlt⟩ := hpar u _ hu
          obtain ⟨j, rfl⟩ := e.surjective u
          exact (ih j.1 ((he j ⟨k, hk⟩).mp hlt) j.2).trans ha.reachable
    exact ⟨fun u v ↦ by
      obtain ⟨iu, rfl⟩ := e.surjective u
      obtain ⟨iv, rfl⟩ := e.surjective v
      exact (hreach iu.1 iu.2).symm.trans (hreach iv.1 iv.2)⟩
  · -- Step 2: Completeness via BFS distance-and-index ranking and shortest-walk parent pointers.
    intro hconn
    obtain ⟨r⟩ := ‹Nonempty V›
    have hlen (v : V) : ∃ n : ℕ, ∃ p : G.Walk r v, p.length = n := let ⟨p⟩ := hconn r v; ⟨_, p, rfl⟩
    let d (v : V) := Nat.find (hlen v)
    let eV := Fintype.equivFin V
    let rank (v : V) := d v * Fintype.card V + (eV v).1
    have hrank_inj : Function.Injective rank := fun x y heq ↦ eV.injective (Fin.ext (by
      have hdx : d x = d y := by
        by_contra hne
        have hx := (eV x).2
        have hy := (eV y).2
        dsimp only [rank] at heq
        rcases Nat.lt_or_gt_of_ne hne with h | h <;> nlinarith
      dsimp only [rank] at heq
      rw [hdx] at heq
      omega))
    let parent (v : V) := if v = r then r else
      match (Nat.find_spec (hlen v)).choose.reverse with
      | .nil => r
      | .cons (v := u) _ _ => u
    let R0 : Set (Fin 1 → V) := {t | t 0 = r}
    let R1 : Set (Fin 2 → V) := {t | t 1 ≠ r ∧ t 0 = parent (t 1)}
    let R2 : Set (Fin 2 → V) := {t | rank (t 0) < rank (t 1)}
    let Rs : ∀ i : Fin 3, Set (Fin (![1, 2, 2] i) → V)
      | ⟨0, _⟩ => R0
      | ⟨1, _⟩ => R1
      | ⟨2, _⟩ => R2
    refine ⟨Rs, ?_⟩
    let _ := graphRelStruct G Rs
    dsimp only [esoConnected]
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      BoundedFormula.realize_inf, realize_strictOrderFormula]
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, BoundedFormula.realize_inf, realize_rFresh1, realize_rFresh2,
      realize_rEq, realize_gEdge, snoc_at, Fin.val_zero, Fin.val_one, Nat.lt_irrefl,
      Nat.zero_lt_succ, dite_true, dite_false]
    refine ⟨⟨⟨⟨⟨r, rfl⟩, fun x y hx hy ↦ hx.trans hy.symm⟩,
      strictOrder_of_inj_lt rank hrank_inj⟩, ?_⟩,
      fun v hv ↦ ⟨parent v, ⟨fun h ↦ hv h, rfl⟩⟩⟩
    intro u v huv
    change v ≠ r ∧ u = parent v at huv
    obtain ⟨hne, rfl⟩ := huv
    have hdv : 0 < d v := by
      by_contra h0
      have hp := (Nat.find_spec (hlen v)).choose_spec
      change _ = d v at hp
      rw [Nat.eq_zero_of_le_zero (not_lt.mp h0)] at hp
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hp).symm
    dsimp only [parent]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    generalize hp : (Nat.find_spec (hlen v)).choose = p
    have hrlen : p.reverse.length = d v := by
      simpa using hp ▸ (Nat.find_spec (hlen v)).choose_spec
    cases hrev : p.reverse with
    | nil =>
      rw [hrev] at hrlen
      simp at hrlen
      omega
    | cons hadj q =>
      rename_i u'
      rw [hrev, SimpleGraph.Walk.length_cons] at hrlen
      have hdu' : d u' ≤ q.length :=
        (Nat.find_min' (hlen u') ⟨q.reverse, rfl⟩).trans_eq (SimpleGraph.Walk.length_reverse q)
      have hx := (eV u').2
      have hy := (eV v).2
      exact ⟨hadj.symm, by change rank u' < rank v; dsimp only [rank]; nlinarith⟩

/-- `ExistsSO` sentence over `graphSig` characterizing Hamiltonicity on finite graphs (`|V| ≥ 3`).
-/
def esoHamiltonian : ExistsSO graphSig Empty where
  numFresh := 1
  arities := fun _ ↦ 2
  body := strictOrderFormula 0 rfl ⊓
    (∀' (∀' (rFresh 0 rfl ![0, 1] ⟹
      (∼ (∃' (rFresh 0 rfl ![0, 2] ⊓ rFresh 0 rfl ![2, 1]))) ⟹ gEdge 0 1))) ⊓
    (∀' (∀' ((∼ (∃' (rFresh 0 rfl ![2, 0]))) ⟹ (∼ (∃' (rFresh 0 rfl ![1, 2]))) ⟹ gEdge 1 0)))

/-- `esoHamiltonian` characterizes `G.IsHamiltonian` on finite simple graphs (`|V| ≥ 3`). -/
theorem esoHamiltonian_models_iff {V : Type w} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V) :
    esoHamiltonian.Models (graphToRelInstance G) ↔ G.IsHamiltonian := by
  classical
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard,
    show esoHamiltonian.Models (graphToRelInstance G) ↔ ∃ Rs : Fin 1 → Set (Fin 2 → V),
      @BoundedFormula.Realize _ V (graphRelStruct G Rs) _ 0 esoHamiltonian.body Empty.elim
        Fin.elim0 from existsSO_graph_mk_models_iff G 1 (fun _ ↦ 2) esoHamiltonian.body]
  constructor
  · -- Step 1: Forward soundness embeds `cycleGraph |V|` along the strict-order enumeration `e`.
    rintro ⟨Rs, hRs⟩
    let _ := graphRelStruct G Rs
    dsimp only [esoHamiltonian] at hRs
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, realize_strictOrderFormula] at hRs
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_rFresh2, realize_gEdge,
      snoc_at, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.lt_irrefl, Nat.zero_lt_succ,
      Nat.succ_lt_succ_iff, dite_true, dite_false, Fin.cast_refl, Function.comp_id] at hRs
    rcases hRs with ⟨⟨hord, hsucc⟩, hwrap⟩
    obtain ⟨e, he⟩ := strictOrder_rank_equiv (fun x y ↦ ![x, y] ∈ Rs 0) hord.1 hord.2.1 hord.2.2
    let n := Fintype.card V
    have step (a b : Fin n) (h : (a - b).1 = 1) : G.Adj (e b) (e a) := by
      by_cases hab : b.1 + 1 = a.1
      · refine hsucc (e b) (e a) ((he b a).mpr (Fin.lt_def.mpr (by omega))) ?_
        rintro ⟨z, h1, h2⟩
        obtain ⟨k, rfl⟩ := e.surjective z
        have h1' := (he b k).mp h1
        have h2' := (he k a).mp h2
        omega
      · have hlt : a.1 < b.1 := by
          by_contra hle
          rw [Fin.coe_sub_iff_le.mpr (not_lt.mp hle)] at h
          exact hab (by omega)
        rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)] at h
        rw [show a = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
          show b = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        refine hwrap (e ⟨0, by omega⟩) (e ⟨n - 1, by omega⟩) ?_ ?_
        · rintro ⟨z, hz⟩
          obtain ⟨k, rfl⟩ := e.surjective z
          exact absurd ((he k ⟨0, by omega⟩).mp hz) (Nat.not_lt_zero _)
        · rintro ⟨z, hz⟩
          obtain ⟨k, rfl⟩ := e.surjective z
          have hk : (⟨n - 1, by omega⟩ : Fin n) < k := (he ⟨n - 1, by omega⟩ k).mp hz
          change n - 1 < k.1 at hk
          omega
    refine ⟨⟨⟨e, fun {i j} hadj ↦ ?_⟩, e.injective⟩⟩
    rw [SimpleGraph.cycleGraph_adj'] at hadj
    rcases hadj with h | h <;> [exact (step i j h).symm; exact step j i h]
  · -- Step 2: Completeness lifts a spanning cycle embedding into a strict order relation.
    rintro ⟨c⟩
    let n := Fintype.card V
    let e : Fin n ≃ V := Equiv.ofBijective c
      ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.toEmbedding.injective, by simp⟩)
    have hrk : Function.Injective (fun v ↦ (e.symm v).1) :=
      fun x y h ↦ e.symm.injective (Fin.ext h)
    let Rs0 : Fin 1 → Set (Fin 2 → V) := fun _ ↦ {t | (e.symm (t 0)).1 < (e.symm (t 1)).1}
    refine ⟨Rs0, ?_⟩
    let _ := graphRelStruct G Rs0
    dsimp only [esoHamiltonian]
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, realize_strictOrderFormula]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_rFresh2, realize_gEdge,
      snoc_at, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.lt_irrefl, Nat.zero_lt_succ,
      Nat.succ_lt_succ_iff, dite_true, dite_false, Fin.cast_refl, Function.comp_id]
    refine ⟨⟨strictOrder_of_inj_lt (fun v ↦ (e.symm v).1) hrk, ?_⟩, ?_⟩
    · intro x y hlt hnosucc
      have hlt' : (e.symm x).1 < (e.symm y).1 := hlt
      have hgap : (e.symm x).1 + 1 = (e.symm y).1 := by
        by_contra hne
        have hz : (e.symm x).1 + 1 < n := by omega
        exact hnosucc ⟨e ⟨(e.symm x).1 + 1, hz⟩,
          ⟨by dsimp [Rs0]; rw [e.symm_apply_apply]; exact Nat.lt_succ_self _,
           by dsimp [Rs0]; rw [e.symm_apply_apply]; dsimp; omega⟩⟩
      have hadj : (SimpleGraph.cycleGraph n).Adj (e.symm x) (e.symm y) := by
        rw [SimpleGraph.cycleGraph_adj']
        right
        rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (le_of_lt hlt'))]
        omega
      have hrel := c.toHom.map_rel hadj
      change G.Adj (e (e.symm x)) (e (e.symm y)) at hrel
      rwa [e.apply_symm_apply, e.apply_symm_apply] at hrel
    · intro a b hmin hmax
      have ha0 : e.symm a = ⟨0, by omega⟩ := Fin.ext (by
        dsimp
        by_contra hne
        exact hmin ⟨e ⟨0, by omega⟩, by dsimp [Rs0]; rw [e.symm_apply_apply]; dsimp; omega⟩)
      have hb1 : e.symm b = ⟨n - 1, by omega⟩ := Fin.ext (by
        dsimp
        by_contra hne
        have hlt : (e.symm b).1 + 1 < n := by omega
        exact hmax ⟨e ⟨(e.symm b).1 + 1, hlt⟩, by
          dsimp [Rs0]; rw [e.symm_apply_apply]; exact Nat.lt_succ_self _⟩)
      have hadj : (SimpleGraph.cycleGraph n).Adj (e.symm b) (e.symm a) := by
        rw [SimpleGraph.cycleGraph_adj']
        right
        rw [ha0, hb1, Fin.val_sub, Nat.mod_eq_of_lt] <;> (dsimp; omega)
      have hrel := c.toHom.map_rel hadj
      change G.Adj (e (e.symm b)) (e (e.symm a)) at hrel
      rwa [e.apply_symm_apply, e.apply_symm_apply] at hrel

private def finCycleShift (m : ℕ) (x : Fin m) (d : ℤ) : Fin m :=
  ⟨Int.toNat (((x.1 : ℤ) + d) % (m : ℤ)), by
    have hm : (0 : ℤ) < m := Int.natCast_pos.mpr x.pos
    have := Int.emod_nonneg ((x.1 : ℤ) + d) hm.ne'
    have := Int.emod_lt_of_pos ((x.1 : ℤ) + d) hm
    omega⟩

private lemma finCycleShift_val {m : ℕ} (x : Fin m) (d : ℤ) :
    ((finCycleShift m x d).1 : ℤ) = ((x.1 : ℤ) + d) % (m : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr x.pos).ne')

private lemma finCycleShift_zero {m : ℕ} (x : Fin m) : finCycleShift m x 0 = x :=
  Fin.ext <| Nat.cast_injective (R := ℤ) <| by
    rw [finCycleShift_val, add_zero]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast x.2)

private lemma finCycleShift_add {m : ℕ} (x : Fin m) (d₁ d₂ : ℤ) :
    finCycleShift m (finCycleShift m x d₁) d₂ = finCycleShift m x (d₁ + d₂) :=
  Fin.ext <| Nat.cast_injective (R := ℤ) <| by
    rw [finCycleShift_val, finCycleShift_val, finCycleShift_val,
      Int.add_emod, Int.emod_emod, ← Int.add_emod, add_assoc]

private lemma finCycleShift_eq_iff {m : ℕ} (x : Fin m) {d₁ d₂ : ℤ}
    (hsmall : (d₁ - d₂).natAbs < m) : finCycleShift m x d₁ = finCycleShift m x d₂ ↔ d₁ = d₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hv := congrArg (fun z : Fin m ↦ (z.1 : ℤ)) heq
  rw [finCycleShift_val, finCycleShift_val] at hv
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (by
    have : (((x.1 : ℤ) + d₁) - ((x.1 : ℤ) + d₂)) % (m : ℤ) = 0 := by
      rw [Int.sub_emod, hv, sub_self, Int.zero_emod]
    simpa [add_sub_add_left_eq_sub] using this)
  by_contra hne
  have h1 : 0 < k.natAbs := Int.natAbs_pos.mpr fun h0 ↦ hne (sub_eq_zero.mp (by simp [hk, h0]))
  have hle : m ≤ (d₁ - d₂).natAbs := by
    simpa [hk, Int.natAbs_mul] using Nat.le_mul_of_pos_right m h1
  omega

private lemma cycleGraph_adj_iff_finCycleShift {m : ℕ} (hm : 3 ≤ m) (x y : Fin m) :
    (SimpleGraph.cycleGraph m).Adj x y ↔ y = finCycleShift m x 1 ∨ x = finCycleShift m y 1 := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 (a b : Fin m) : (a - b).1 = 1 ↔ a = finCycleShift m b 1 := by
    have hs : (finCycleShift m b 1).1 = if b.1 + 1 < m then b.1 + 1 else 0 :=
      Nat.cast_injective (R := ℤ) <| by
        rw [finCycleShift_val]
        split_ifs with hb
        · rw [Int.emod_eq_of_lt (by omega) (by omega)]
          simp
        · rw [show (b.1 : ℤ) + 1 = m by omega, Int.emod_self]
          simp
    have hsub : (a - b).1 = if b.1 ≤ a.1 then a.1 - b.1 else m - b.1 + a.1 := by
      split_ifs with hle
      · exact Fin.coe_sub_iff_le.mpr hle
      · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun h ↦ Fin.ext (by rw [hsub] at h; rw [hs]; split_ifs at h ⊢ <;> omega),
      fun h ↦ by subst h; rw [hsub, hs]; split_ifs <;> omega⟩
  rw [h1 x y, h1 y x]
  exact or_comm

private def sumSameShift (m : ℕ) (x y : Fin m ⊕ Fin m) (d : ℤ) : Prop :=
  (∃ u, x = .inl u ∧ y = .inl (finCycleShift m u d)) ∨
  (∃ u, x = .inr u ∧ y = .inr (finCycleShift m u d))

private lemma sumSameShift_symm {m : ℕ} {x y : Fin m ⊕ Fin m} {d : ℤ} :
    sumSameShift m x y d ↔ sumSameShift m y x (-d) := by
  constructor <;> rintro (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩) <;>
    first
    | exact .inl ⟨_, rfl, by simp [finCycleShift_add, finCycleShift_zero]⟩
    | exact .inr ⟨_, rfl, by simp [finCycleShift_add, finCycleShift_zero]⟩

private def MatchRadius (m R : ℕ) {n : ℕ} (a : Fin n → Fin m)
    (b : Fin n → Fin m ⊕ Fin m) : Prop :=
  ∀ (p q : Fin n) (d : ℤ), d.natAbs ≤ R →
    (a q = finCycleShift m (a p) d ↔ sumSameShift m (b p) (b q) d)

private lemma matchRadius_sameAtomicType {m : ℕ} (hm : 3 ≤ m) {n : ℕ}
    {a : Fin n → Fin m} {b : Fin n → Fin m ⊕ Fin m} (hmatch : MatchRadius m 1 a b) :
    let _ := (SimpleGraph.cycleGraph m).structure
    let _ := ((SimpleGraph.cycleGraph m) ⊕g (SimpleGraph.cycleGraph m)).structure
    TauCeti.SameAtomicType (L := Language.graph) a b := by
  let _ := (SimpleGraph.cycleGraph m).structure
  let _ := ((SimpleGraph.cycleGraph m) ⊕g (SimpleGraph.cycleGraph m)).structure
  rw [SimpleGraph.sameAtomicType_iff]
  refine ⟨fun p q ↦ ?_, fun p q ↦ ?_⟩
  · have h0 := hmatch p q 0 (by decide)
    rw [finCycleShift_zero] at h0
    rcases hbp : b p with u | u <;> rcases hbq : b q with v | v <;>
      simp only [sumSameShift, finCycleShift_zero, hbp, hbq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_and, exists_false, or_false, false_or, exists_eq_left'] at h0 ⊢ <;>
      first
      | exact ⟨fun h ↦ (h0.mp h.symm).symm, fun h ↦ (h0.mpr h.symm).symm⟩
      | exact ⟨fun h ↦ False.elim (h0.mp h.symm), fun h ↦ by cases h⟩
  · have h1 := hmatch p q 1 (by decide)
    have h2 := hmatch q p 1 (by decide)
    rw [cycleGraph_adj_iff_finCycleShift hm]
    rcases hbp : b p with u | u <;> rcases hbq : b q with v | v <;>
      simp only [sumSameShift, hbp, hbq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
        exists_false, or_false, false_or, exists_eq_left', SimpleGraph.sum_adj] at h1 h2 ⊢ <;>
      first
      | rw [cycleGraph_adj_iff_finCycleShift hm, h1, h2]
      | exact ⟨fun h ↦ h.elim (fun h' ↦ False.elim (h1.mp h'))
          (fun h' ↦ False.elim (h2.mp h')), fun h ↦ by cases h⟩

private lemma matchRadius_snoc_of {m r n : ℕ} (hm : 2 * 2 ^ (r + 1) < m)
    {a : Fin n → Fin m} {b : Fin n → Fin m ⊕ Fin m} (hmatch : MatchRadius m (2 ^ (r + 1)) a b)
    {x : Fin m} {y : Fin m ⊕ Fin m}
    (hcross : ∀ (q : Fin n) (e : ℤ), e.natAbs ≤ 2 ^ r →
      (x = finCycleShift m (a q) e ↔ sumSameShift m (b q) y e)) :
    MatchRadius m (2 ^ r) (Fin.snoc a x) (Fin.snoc b y) := by
  intro q₁ q₂ e he
  have hpow : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hself (u : Fin m) : u = finCycleShift m u e ↔ e = 0 := by
    conv_lhs => enter [1]; rw [← finCycleShift_zero u]
    rw [finCycleShift_eq_iff u (lt_of_le_of_lt (le_trans (by simpa using he) hpow) (by omega)),
      eq_comm]
  induction q₁ using Fin.lastCases with
  | last =>
    induction q₂ using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      rw [hself x]
      rcases y with u | u <;> simp [sumSameShift, hself u]
    | cast q =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      have hneg := hcross q (-e) (by simpa using he)
      rw [sumSameShift_symm]
      exact ⟨fun h ↦ hneg.mp (by rw [h, finCycleShift_add, add_neg_cancel, finCycleShift_zero]),
        fun h ↦ by rw [hneg.mpr h, finCycleShift_add, neg_add_cancel, finCycleShift_zero]⟩
  | cast q₁ =>
    induction q₂ using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hcross q₁ e he
    | cast q₂ =>
      simp only [Fin.snoc_castSucc]
      exact hmatch q₁ q₂ e (le_trans he hpow)

private lemma matchRadius_snoc_near {m r n : ℕ} (hm : 2 * 2 ^ (r + 1) < m)
    {a : Fin n → Fin m} {b : Fin n → Fin m ⊕ Fin m} (hmatch : MatchRadius m (2 ^ (r + 1)) a b)
    {p : Fin n} {d : ℤ} (hd : d.natAbs ≤ 2 ^ r) {x : Fin m} {y : Fin m ⊕ Fin m}
    (hx : x = finCycleShift m (a p) d) (hy : sumSameShift m (b p) y d) :
    MatchRadius m (2 ^ r) (Fin.snoc a x) (Fin.snoc b y) := by
  refine matchRadius_snoc_of hm hmatch fun q e he ↦ ?_
  have hde : (d - e).natAbs ≤ 2 ^ (r + 1) := by
    have := Int.natAbs_sub_le d e
    rw [Nat.pow_succ]
    omega
  have hleft : x = finCycleShift m (a q) e ↔ a q = finCycleShift m (a p) (d - e) := by
    rw [hx]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, finCycleShift_add, sub_add_cancel]⟩
    have := congrArg (fun z ↦ finCycleShift m z (-e)) h
    rw [finCycleShift_add, finCycleShift_add, add_neg_cancel, finCycleShift_zero,
      ← sub_eq_add_neg] at this
    exact this.symm
  rw [hleft, hmatch p q (d - e) hde]
  rcases hy with ⟨up, hbp, rfl⟩ | ⟨up, hbp, rfl⟩ <;> rcases hbq : b q with uq | uq <;>
    simp [hbp, sumSameShift] <;>
    exact ⟨fun h ↦ by rw [h, finCycleShift_add, sub_add_cancel], fun h ↦ by
      have ht := congrArg (fun z ↦ finCycleShift m z (-e)) h
      rw [finCycleShift_add, finCycleShift_add, add_neg_cancel, finCycleShift_zero,
        ← sub_eq_add_neg] at ht
      exact ht.symm⟩

private lemma exists_far_finCycleShift {m r n : ℕ}
    (hm : (n + (r + 1) + 1) * 2 ^ (r + 2) < m) (f : Fin n → Fin m) :
    ∃ z : Fin m, ∀ (p : Fin n) (e : ℤ), e.natAbs ≤ 2 ^ r → z ≠ finCycleShift m (f p) e := by
  let forbid : Finset (Fin m) := (Finset.univ : Finset (Fin n × Fin (2 * 2 ^ r + 1))).image
    fun pt ↦ finCycleShift m (f pt.1) ((pt.2.1 : ℤ) - 2 ^ r)
  have hcard : forbid.card < m := by
    have h1 : forbid.card ≤ n * (2 * 2 ^ r + 1) := (Finset.card_image_le).trans (by simp)
    have : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
    have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul (by omega) (by omega))) hm
  have hex : ∃ z : Fin m, z ∉ forbid := by
    by_contra hall
    push Not at hall
    have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, fun p e he heq ↦ hz ?_⟩
  have hbd : -(2 ^ r : ℤ) ≤ e ∧ e ≤ (2 ^ r : ℤ) := by
    have : (e.natAbs : ℤ) ≤ (2 ^ r : ℤ) := by exact_mod_cast he
    rcases Int.natAbs_eq e with h | h <;> omega
  have h3 : ((Int.toNat (e + (2 ^ r : ℤ)) : ℕ) : ℤ) = e + (2 ^ r : ℤ) :=
    Int.toNat_of_nonneg (by linarith [hbd.1])
  refine Finset.mem_image.mpr ⟨(p, ⟨Int.toNat (e + (2 ^ r : ℤ)), Int.ofNat_lt.mp (by
    push_cast; linarith [hbd.2])⟩), Finset.mem_univ _, ?_⟩
  change finCycleShift m (f p) (((Int.toNat (e + (2 ^ r : ℤ)) : ℕ) : ℤ) - (2 ^ r : ℕ)) = z
  push_cast [h3]
  rw [add_sub_cancel_right, ← heq]

private lemma matchRadius_efStrategy {m : ℕ} :
    ∀ (r n : ℕ) (a : Fin n → Fin m) (b : Fin n → Fin m ⊕ Fin m),
      (n + r + 1) * 2 ^ (r + 2) < m → MatchRadius m (2 ^ r) a b →
      Nonempty (@TauCeti.EFStrategy Language.graph _ (Fin m) (Fin m ⊕ Fin m)
        (SimpleGraph.cycleGraph m).structure
        ((SimpleGraph.cycleGraph m) ⊕g (SimpleGraph.cycleGraph m)).structure r n a b)
  | 0, n, a, b, hm, hmatch =>
    let _ := (SimpleGraph.cycleGraph m).structure
    let _ := ((SimpleGraph.cycleGraph m) ⊕g (SimpleGraph.cycleGraph m)).structure
    ⟨TauCeti.EFStrategy.zero (@matchRadius_sameAtomicType m (by
      have := Nat.mul_le_mul_right (2 ^ 2) (by omega : 1 ≤ n + 0 + 1); omega) _ a b hmatch)⟩
  | r + 1, n, a, b, hm, hmatch => by
    let _ := (SimpleGraph.cycleGraph m).structure
    let _ := ((SimpleGraph.cycleGraph m) ⊕g (SimpleGraph.cycleGraph m)).structure
    have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hm
    have hR_lt : 2 * 2 ^ (r + 1) < m := by
      have h2 : 2 * 2 ^ (r + 1) ≤ 2 ^ (r + 1 + 2) := by
        rw [show 2 ^ (r + 1 + 2) = 2 * 2 ^ (r + 1 + 1) by ring]
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
      have := Nat.mul_le_mul (by omega : 1 ≤ n + (r + 1) + 1) h2
      omega
    have hm_far : (n + (r + 1) + 1) * 2 ^ (r + 2) < m :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans_lt hm
    have hm3 : 3 ≤ m := by
      have : 2 ≤ 2 ^ (r + 1) :=
        (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ r + 1))
      omega
    -- Step 1: Duplicator's forth response from `C_m` to `C_m ⊕ C_m`.
    have stepLeft (x : Fin m) : ∃ y, MatchRadius m (2 ^ r) (Fin.snoc a x) (Fin.snoc b y) := by
      by_cases hnear : ∃ (p : Fin n) (d : ℤ), d.natAbs ≤ 2 ^ r ∧ x = finCycleShift m (a p) d
      · obtain ⟨p, d, hd, rfl⟩ := hnear
        let y : Fin m ⊕ Fin m := match b p with
          | .inl u => .inl (finCycleShift m u d)
          | .inr u => .inr (finCycleShift m u d)
        refine ⟨y, matchRadius_snoc_near hR_lt hmatch hd rfl ?_⟩
        rcases hbp : b p with u | u <;> simp [y, hbp, sumSameShift]
      · push Not at hnear
        obtain ⟨y₀, hy₀⟩ := exists_far_finCycleShift (r := r) hm_far
          (fun p ↦ match b p with | .inl u => u | .inr _ => (⟨0, hm_pos⟩ : Fin m))
        refine ⟨.inl y₀, matchRadius_snoc_of hR_lt hmatch fun q e he ↦
          ⟨fun h ↦ absurd h (hnear q e he), fun hs ↦ ?_⟩⟩
        rcases hs with ⟨u, hbp, h1⟩ | ⟨_, _, h1⟩
        · cases h1
          exact False.elim (hy₀ q e he (by simp [hbp]))
        · cases h1
    -- Step 2: Duplicator's back response from `C_m ⊕ C_m` to `C_m`.
    have stepRight (y : Fin m ⊕ Fin m) :
        ∃ x, MatchRadius m (2 ^ r) (Fin.snoc a x) (Fin.snoc b y) := by
      by_cases hnear : ∃ (p : Fin n) (d : ℤ), d.natAbs ≤ 2 ^ r ∧ sumSameShift m (b p) y d
      · obtain ⟨p, d, hd, hbp⟩ := hnear
        exact ⟨finCycleShift m (a p) d, matchRadius_snoc_near hR_lt hmatch hd rfl hbp⟩
      · push Not at hnear
        obtain ⟨x₀, hx₀⟩ := exists_far_finCycleShift (r := r) hm_far a
        exact ⟨x₀, matchRadius_snoc_of hR_lt hmatch fun q e he ↦
          ⟨fun h ↦ absurd h (hx₀ q e he), fun h ↦ absurd h (hnear q e he)⟩⟩
    choose f hf using stepLeft
    choose g hg using stepRight
    have hm' : ((n + 1) + r + 1) * 2 ^ (r + 2) < m := by
      have : 1 ≤ 2 ^ (r + 2) := Nat.one_le_pow _ _ (by decide)
      calc (n + 1 + r + 1) * 2 ^ (r + 2) ≤ (n + (r + 1) + 1) * (2 * 2 ^ (r + 2)) := by nlinarith
        _ = (n + (r + 1) + 1) * 2 ^ (r + 1 + 2) := by ring
        _ < m := hm
    exact ⟨TauCeti.EFStrategy.succ (matchRadius_sameAtomicType hm3 fun p q d hd ↦
        hmatch p q d (hd.trans (Nat.one_le_pow _ _ (by decide)))) f g
      (fun x ↦ Classical.choice (matchRadius_efStrategy r (n + 1) _ _ hm' (hf x)))
      (fun y ↦ Classical.choice (matchRadius_efStrategy r (n + 1) _ _ hm' (hg y)))⟩

/-- Three-colorability, non-connectivity, finite connectivity, and Hamiltonicity (`n ≥ 3`) are all
definable in `ExistsSO graphSig Empty`, while neither graph connectivity nor non-connectivity is
definable by any first-order `Language.graph` sentence on finite graphs. -/
theorem existentialSO_monotoneConnectivity_definable :
    (∀ {V : Type w} (G : SimpleGraph V),
      esoThreeColorable.Models (graphToRelInstance G) ↔ G.Colorable 3) ∧
    (∀ {V : Type w} (G : SimpleGraph V),
      esoNonConnected.Models (graphToRelInstance G) ↔ ¬ G.Connected) ∧
    (∀ {V : Type w} [Finite V] [Nonempty V] (G : SimpleGraph V),
      esoConnected.Models (graphToRelInstance G) ↔ G.Connected) ∧
    (∀ {V : Type w} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      3 ≤ Fintype.card V → (esoHamiltonian.Models (graphToRelInstance G) ↔ G.IsHamiltonian)) ∧
    (∀ φ : Language.graph.Sentence,
      ¬ (∀ (V : Type) [Finite V] (G : SimpleGraph V),
        @Sentence.Realize Language.graph V G.structure φ ↔ G.Connected)) ∧
    (∀ φ : Language.graph.Sentence,
      ¬ (∀ (V : Type) [Finite V] (G : SimpleGraph V),
        @Sentence.Realize Language.graph V G.structure φ ↔ ¬ G.Connected)) := by
  have hsep (φ : Language.graph.Sentence) :
      (∀ (V : Type) [Finite V] (G : SimpleGraph V),
        @Sentence.Realize Language.graph V G.structure φ ↔ G.Connected) ∨
      (∀ (V : Type) [Finite V] (G : SimpleGraph V),
        @Sentence.Realize Language.graph V G.structure φ ↔ ¬ G.Connected) → False := by
    intro hdef
    let k := φ.quantifierRank
    let m := (k + 1) * 2 ^ (k + 2) + 1
    let C1 := SimpleGraph.cycleGraph m
    let C2 := C1 ⊕g C1
    have hfin : Finite (Σ l, Language.graph.Relations l) :=
      Finite.of_injective (fun _ : Σ l, Language.graph.Relations l ↦ ())
        (fun ⟨_, r₁⟩ ⟨_, r₂⟩ _ ↦ by cases r₁; cases r₂; rfl)
    -- Step 1: Duplicator wins the `k`-round EF game between `C_m` and `C_m ⊕ C_m`.
    have hrank : @Language.BoundedRankEquiv Language.graph (Fin m) (Fin m ⊕ Fin m)
        C1.structure C2.structure k 0 Fin.elim0 Fin.elim0 :=
      (@Language.nonempty_efStrategy_iff_boundedRankEquiv Language.graph _ hfin (Fin m)
        (Fin m ⊕ Fin m) C1.structure C2.structure k 0 Fin.elim0 Fin.elim0).mp
        (matchRadius_efStrategy k 0 Fin.elim0 Fin.elim0
          (by simpa only [Nat.zero_add] using Nat.lt_succ_self ((k + 1) * 2 ^ (k + 2)))
          (fun p ↦ Fin.elim0 p))
    rw [@Language.boundedRankEquiv_iff Language.graph (Fin m) (Fin m ⊕ Fin m)
      C1.structure C2.structure] at hrank
    -- Step 2: `C_m` is connected while `C_m ⊕ C_m` is disconnected.
    have hc1 : C1.Connected := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      change (SimpleGraph.cycleGraph m).Connected
      rw [hn]
      exact SimpleGraph.connected_cycleGraph_add_one
    have hnc2 : ¬ C2.Connected := by
      intro hc
      obtain ⟨w⟩ := hc.preconnected (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩)
      have hi : ∀ {x y : Fin m ⊕ Fin m} (p : C2.Walk x y), (∃ u, x = .inl u) →
          ∃ v, y = .inl v := fun p hx ↦ by
        induction p with
        | nil => exact hx
        | @cons _ b _ ha _ ih =>
          rcases hx with ⟨_, rfl⟩
          rcases b with u' | _
          · exact ih ⟨u', rfl⟩
          · simp [C2, SimpleGraph.sum_adj] at ha
      rcases hi w ⟨⟨0, by omega⟩, rfl⟩ with ⟨_, h⟩
      cases h
    have hiff : @Sentence.Realize Language.graph (Fin m) C1.structure φ ↔
        @Sentence.Realize Language.graph (Fin m ⊕ Fin m) C2.structure φ := by
      have hs (M : Type) (inst : Language.graph.Structure M) :
          @Sentence.Realize Language.graph M inst φ ↔
            @BoundedFormula.Realize Language.graph M inst Empty 0 φ Empty.elim Fin.elim0 := by
        rw [Sentence.Realize, Formula.Realize, Subsingleton.elim Empty.elim default,
          Subsingleton.elim Fin.elim0 default]
      rw [hs (Fin m) C1.structure, hs (Fin m ⊕ Fin m) C2.structure]
      exact hrank φ le_rfl
    rcases hdef with h | h
    · exact hnc2 ((h (Fin m ⊕ Fin m) _).mp (hiff.mp ((h (Fin m) _).mpr hc1)))
    · exact ((h (Fin m) _).mp (hiff.mpr ((h (Fin m ⊕ Fin m) _).mpr hnc2))) hc1
  exact ⟨fun G ↦ esoThreeColorable_models_iff G, fun G ↦ esoNonConnected_models_iff G,
    fun G ↦ esoConnected_models_iff G, fun G h ↦ esoHamiltonian_models_iff G h,
    fun φ h ↦ hsep φ (Or.inl h), fun φ h ↦ hsep φ (Or.inr h)⟩

end PaperLib.Logic.SecondOrder
