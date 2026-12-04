module

public import PaperLib.ModelTheory.AbstractLogic.Defs
public import PaperLib.ModelTheory.BackAndForth.RelationalBridge

import PaperLib.ModelTheory.AbstractLogic.PairCoding
import TauCeti.ModelTheory.BackAndForth.PureSet

/-!
# Ehrenfeucht–Fraïssé Chain Coding, Hintikka Definability, and Sharpness Logic

This module develops the countable descending-chain Ehrenfeucht–Fraïssé coding infrastructure,
finite-signature Hintikka first-order definability synthesis, and finite-even-cardinality sharpness
logic underlying bounded-rank separation and Lindström's characterization theorems:

1. **Hintikka Finite-Signature First-Order Definability Synthesis**: over any finite signature `L`,
   any isomorphism-invariant class (or `AbstractLogic` sentence) invariant on nonempty structures
   under depth-`k` back-and-forth equivalence of graph expansions (`L.GraphExpanded`) is defined
   across *all* `L`-structures (including empty carriers when `L` is relational) by a finitary
   first-order sentence (`exists_sentence_of_bfEquiv_invariant_class`,
   `exists_sentence_of_bfEquiv_invariant`).
2. **Countable Descending-Chain Ehrenfeucht–Fraïssé Coding**: the countable expansion
   `efChainLanguage` with inclusions `efInlL`, `efInrL`, constants `efDepthConst`, predicates
   `efLeftPred`, `efRightPred`, `efIdxPred`, `efIdxLt`, relations `efTupleRel`, base theory
   `efBaseTheory`, step sentences `efStepSentence`, forward stage models, and limit decoding.
3. **Finite-Even-Cardinality Sharpness Logic**: the four-sentence Boolean-closed abstract logic
   `AbstractLogic.evenFinite` on `EvenFiniteTag`, satisfying full compactness and Karp invariance
   while failing `firstOrder.ExpressivelyLe evenFinite` and having unbounded EF rank.

## Main declarations

- `FirstOrder.Language.exists_sentence_of_bfEquiv_invariant_class`,
  `FirstOrder.Language.exists_sentence_of_bfEquiv_invariant`
- `FirstOrder.Language.EfChainConst`, `FirstOrder.Language.EfChainExtraRel`,
  `FirstOrder.Language.efChainLanguage`, `FirstOrder.Language.efInlL`,
  `FirstOrder.Language.efInrL`, `FirstOrder.Language.efLeftPred`,
  `FirstOrder.Language.efRightPred`, `FirstOrder.Language.efIdxPred`,
  `FirstOrder.Language.efIdxLt`, `FirstOrder.Language.efTupleRel`,
  `FirstOrder.Language.efDepthConst`, `FirstOrder.Language.efBaseTheory`,
  `FirstOrder.Language.efStepSentence`, `FirstOrder.Language.efLeftSub`,
  `FirstOrder.Language.efRightSub`,
  `FirstOrder.Language.exists_efChainLanguage_model_of_bfEquiv`,
  `FirstOrder.Language.potentialIso_efLeftSub_efRightSub`
- `FirstOrder.Language.EvenFiniteTag`, `FirstOrder.Language.AbstractLogic.evenFinite`,
  `FirstOrder.Language.AbstractLogic.evenFinite_isSatisfiable_of_isFinitelySatisfiable`,
  `FirstOrder.Language.AbstractLogic.evenFinite_equiv_of_potentialIso`,
  `FirstOrder.Language.AbstractLogic.evenFinite_neg`,
  `FirstOrder.Language.AbstractLogic.evenFinite_conj`,
  `FirstOrder.Language.AbstractLogic.evenFinite_top`,
  `FirstOrder.Language.AbstractLogic.not_expressivelyLe_firstOrder_evenFinite`,
  `FirstOrder.Language.AbstractLogic.exists_nontrivial_bfEquiv_evenFinite`
-/

public section

open Cardinal FirstOrder

namespace FirstOrder.Language

universe u v w s

/-! ### 1. Hintikka Finite-Signature First-Order Definability Synthesis -/

section HintikkaDefinability

variable {L : Language.{u, v}} [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]

private noncomputable def emptyGraphEquiv {M N : Type w} [L.Structure M] [L.Structure N]
    [IsEmpty M] [IsEmpty N]
    (h : TauCeti.SameAtomicType (L := L.graphLanguage)
      (Fin.elim0 : Fin 0 → L.GraphExpanded M) (Fin.elim0 : Fin 0 → L.GraphExpanded N)) :
    M ≃[L] N :=
  Equiv.ofGraphExpanded
    { toEquiv := _root_.Equiv.equivOfIsEmpty (L.GraphExpanded M) (L.GraphExpanded N)
      map_fun' := fun f ↦ PEmpty.elim f
      map_rel' := fun {m} R xs ↦ match m, R with
        | 0, R => by
          simpa only [Subsingleton.elim xs Fin.elim0,
            Subsingleton.elim ((_root_.Equiv.equivOfIsEmpty (L.GraphExpanded M)
              (L.GraphExpanded N)).toFun ∘ Fin.elim0) Fin.elim0,
            Subsingleton.elim ((Fin.elim0 : Fin 0 → L.GraphExpanded M) ∘ Fin.elim0) Fin.elim0,
            Subsingleton.elim ((Fin.elim0 : Fin 0 → L.GraphExpanded N) ∘ Fin.elim0) Fin.elim0]
            using (h.rel_iff R Fin.elim0).symm
        | _ + 1, _ => isEmptyElim (xs 0) }

/-- Over a finite signature `L`, any isomorphism-invariant property `K` of `L`-structures in
`Type w` that cannot separate nonempty structures whose relational graph expansions are depth-`k`
back-and-forth equivalent at the empty tuple is defined across all `L`-structures in `Type w`
(including empty carriers when `L` is relational) by a finitary sentence `ψ : L.Sentence`. -/
theorem exists_sentence_of_bfEquiv_invariant_class {K : ∀ (M : Type w) [L.Structure M], Prop}
    (hiso : ∀ {M N : Type w} [L.Structure M] [L.Structure N], Nonempty (M ≃[L] N) → (K M ↔ K N))
    (k : ℕ)
    (hinv : ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
      TauCeti.BFEquiv (L := L.graphLanguage) (k : Ordinal.{0}) 0
        (Fin.elim0 : Fin 0 → L.GraphExpanded M) (Fin.elim0 : Fin 0 → L.GraphExpanded N) →
      K M → K N) :
    ∃ ψ : L.Sentence, ∀ (M : Type w) [L.Structure M], K M ↔ M ⊨ ψ := by
  let k' : ℕ := max k 1
  let C : Set (L.graphLanguage.HintikkaCode k' 0) :=
    {c | ∃ (Q : Type w) (instQ : L.Structure Q),
      @hintikkaCode L.graphLanguage _ (L.GraphExpanded Q)
        (@instStructureGraphExpanded L Q instQ) k' 0 Fin.elim0 = c ∧ @K Q instQ}
  have : Finite C := Set.toFinite C
  let θ : L.graphLanguage.BoundedFormula Empty 0 := BoundedFormula.iSup fun c : C ↦ c.1.toFormula
  refine ⟨θ.fromGraphFormula, fun M instM ↦ ?_⟩
  have hreal : M ⊨ θ.fromGraphFormula ↔
      BoundedFormula.Realize θ (Empty.elim : Empty → L.GraphExpanded M)
        (Fin.elim0 : Fin 0 → L.GraphExpanded M) := by
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
      Subsingleton.elim (L.toGraphExpanded ∘ (Empty.elim : Empty → M)) Empty.elim,
      Subsingleton.elim (L.toGraphExpanded ∘ (Fin.elim0 : Fin 0 → M)) Fin.elim0] using
      BoundedFormula.realize_fromGraphFormula (L := L) (M := M) θ Empty.elim Fin.elim0
  rw [hreal, BoundedFormula.realize_iSup]
  refine ⟨fun hM ↦ ?_, ?_⟩
  · let cM := L.graphLanguage.hintikkaCode k' (Fin.elim0 : Fin 0 → L.GraphExpanded M)
    exact ⟨⟨cM, M, instM, rfl, hM⟩, (cM.realize_toFormula_iff_hintikkaCode_eq Fin.elim0).mpr rfl⟩
  · rintro ⟨⟨_, Q, instQ, rfl, hQ⟩, hMc⟩
    let _ : L.Structure Q := instQ
    have hbf' : TauCeti.BFEquiv (L := L.graphLanguage) (k' : Ordinal.{0}) 0
        (Fin.elim0 : Fin 0 → L.GraphExpanded M) (Fin.elim0 : Fin 0 → L.GraphExpanded Q) :=
      hintikkaCode_eq_iff_bfEquiv.mp
        (((L.graphLanguage.hintikkaCode k'
          (Fin.elim0 : Fin 0 → L.GraphExpanded Q)).realize_toFormula_iff_hintikkaCode_eq
          Fin.elim0).mp hMc)
    have hbf1 := hbf'.mono (by exact_mod_cast le_max_right k 1 : (1 : Ordinal.{0}) ≤ k')
    by_cases hneM : Nonempty M
    · have : Nonempty Q := by
        obtain ⟨m⟩ := hneM
        obtain ⟨q, -⟩ := ((TauCeti.BFEquiv.one _ _).mp hbf1).2.1 (L.toGraphExpanded m)
        exact ⟨L.ofGraphExpanded q⟩
      exact hinv Q M (hbf'.mono (by exact_mod_cast le_max_left k 1)).symm hQ
    · have hisEmptyM : IsEmpty M := not_nonempty_iff.mp hneM
      have : IsEmpty Q := ⟨fun q ↦ by
        obtain ⟨m, -⟩ := ((TauCeti.BFEquiv.one _ _).mp hbf1).2.2 (L.toGraphExpanded q)
        exact hisEmptyM.false (L.ofGraphExpanded m)⟩
      exact (hiso ⟨emptyGraphEquiv hbf'.sameAtomicType⟩).mpr hQ

/-- Over a finite signature `L`, if an `AbstractLogic` sentence `φ : ℒ.Sentence L` cannot separate
any two nonempty `L`-structures whose relational graph expansions are depth-`k` back-and-forth
equivalent at the empty tuple, then `φ` is equivalent across all `L`-structures in `Type w`
(including empty carriers when `L` is relational) to a finitary sentence `ψ : L.Sentence`. -/
theorem exists_sentence_of_bfEquiv_invariant {ℒ : AbstractLogic.{u, v, w, s}}
    (φ : ℒ.Sentence L) (k : ℕ)
    (hsep : ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
      TauCeti.BFEquiv (L := L.graphLanguage) (k : Ordinal.{0}) 0
        (Fin.elim0 : Fin 0 → L.GraphExpanded M) (Fin.elim0 : Fin 0 → L.GraphExpanded N) →
      ℒ.Realize M φ → ℒ.Realize N φ) :
    ∃ ψ : L.Sentence, ∀ (M : Type w) [L.Structure M], ℒ.Realize M φ ↔ M ⊨ ψ :=
  exists_sentence_of_bfEquiv_invariant_class (fun ⟨e⟩ ↦ ℒ.realize_iff_of_equiv e φ) k hsep

end HintikkaDefinability

/-! ### 2. Countable Descending-Chain Ehrenfeucht–Fraïssé Coding over Finite Signatures -/

/-- Fresh constant symbols $(d_m)_{m \in \mathbb{N}}$ of arity `0` for `efChainLanguage`. -/
inductive EfChainConst : ℕ → Type u
  /-- Depth constant symbol $d_m$. -/
  | depth (m : ℕ) : EfChainConst 0

/-- Fresh relation symbols adjoined to two disjoint copies of `L` in `efChainLanguage`: unary
predicates `leftPred` ($P_1$), `rightPred` ($P_2$), `idxPred` ($J$), binary relation `idxLt`
($<_J$), and `(2 * n + 1)`-ary tuple-equivalence relations `tupleRel n` ($E_n$). -/
inductive EfChainExtraRel : ℕ → Type v
  /-- Left substructure predicate $P_1$. -/
  | leftPred : EfChainExtraRel 1
  /-- Right substructure predicate $P_2$. -/
  | rightPred : EfChainExtraRel 1
  /-- Depth-index predicate $J$. -/
  | idxPred : EfChainExtraRel 1
  /-- Strict order relation $<_J$ on $J$. -/
  | idxLt : EfChainExtraRel 2
  /-- `(2 * n + 1)`-ary indexed tuple relation $E_n(u, \bar{x}, \bar{y})$. -/
  | tupleRel (n : ℕ) : EfChainExtraRel (2 * n + 1)

/-- Countable expansion signature $\mathcal{L}^{\mathrm{bf}}$ adjoining two disjoint copies of `L`,
depth constants `efDepthConst m`, unary predicates `efLeftPred`, `efRightPred`, `efIdxPred`, binary
relation `efIdxLt`, and `(2 * n + 1)`-ary tuple relations `efTupleRel n`. -/
@[expose] def efChainLanguage (L : Language.{u, v}) : Language.{u, v} :=
  ⟨fun k ↦ (L.Functions k ⊕ L.Functions k) ⊕ EfChainConst.{u} k,
   fun k ↦ (L.Relations k ⊕ L.Relations k) ⊕ EfChainExtraRel.{v} k⟩

/-- Definitional unfolding of `efChainLanguage`. -/
theorem efChainLanguage_def (L : Language.{u, v}) :
    efChainLanguage L = ⟨fun k ↦ (L.Functions k ⊕ L.Functions k) ⊕ EfChainConst.{u} k,
      fun k ↦ (L.Relations k ⊕ L.Relations k) ⊕ EfChainExtraRel.{v} k⟩ := rfl

/-- Function symbols of `efChainLanguage L` in arity `k`. -/
@[simp, grind =] theorem efChainLanguage_functions (L : Language.{u, v}) (k : ℕ) :
    (efChainLanguage L).Functions k = ((L.Functions k ⊕ L.Functions k) ⊕ EfChainConst.{u} k) := rfl

/-- Relation symbols of `efChainLanguage L` in arity `k`. -/
@[simp, grind =] theorem efChainLanguage_relations (L : Language.{u, v}) (k : ℕ) :
    (efChainLanguage L).Relations k =
      ((L.Relations k ⊕ L.Relations k) ⊕ EfChainExtraRel.{v} k) := rfl

/-- Canonical left signature inclusion `L →ᴸ efChainLanguage L`. -/
@[expose] def efInlL (L : Language.{u, v}) : L →ᴸ efChainLanguage L :=
  ⟨fun _ ↦ .inl ∘ .inl, fun _ ↦ .inl ∘ .inl⟩

/-- Canonical right signature inclusion `L →ᴸ efChainLanguage L`. -/
@[expose] def efInrL (L : Language.{u, v}) : L →ᴸ efChainLanguage L :=
  ⟨fun _ ↦ .inl ∘ .inr, fun _ ↦ .inl ∘ .inr⟩

/-- Definitional unfolding of `efInlL`. -/
theorem efInlL_def (L : Language.{u, v}) :
    efInlL L = ⟨fun _ ↦ .inl ∘ .inl, fun _ ↦ .inl ∘ .inl⟩ := rfl

/-- Definitional unfolding of `efInrL`. -/
theorem efInrL_def (L : Language.{u, v}) :
    efInrL L = ⟨fun _ ↦ .inl ∘ .inr, fun _ ↦ .inl ∘ .inr⟩ := rfl

/-- Action of `efInlL L` on function symbols. -/
@[simp, grind =] theorem efInlL_onFunction {L : Language.{u, v}} {k : ℕ} (f : L.Functions k) :
    (efInlL L).onFunction f = .inl (.inl f) := rfl

/-- Action of `efInlL L` on relation symbols. -/
@[simp, grind =] theorem efInlL_onRelation {L : Language.{u, v}} {k : ℕ} (R : L.Relations k) :
    (efInlL L).onRelation R = .inl (.inl R) := rfl

/-- Action of `efInrL L` on function symbols. -/
@[simp, grind =] theorem efInrL_onFunction {L : Language.{u, v}} {k : ℕ} (f : L.Functions k) :
    (efInrL L).onFunction f = .inl (.inr f) := rfl

/-- Action of `efInrL L` on relation symbols. -/
@[simp, grind =] theorem efInrL_onRelation {L : Language.{u, v}} {k : ℕ} (R : L.Relations k) :
    (efInrL L).onRelation R = .inl (.inr R) := rfl

/-- Left substructure unary relation symbol $P_1$ in `efChainLanguage L`. -/
@[expose] def efLeftPred (L : Language.{u, v}) : (efChainLanguage L).Relations 1 := .inr .leftPred

/-- Right substructure unary relation symbol $P_2$ in `efChainLanguage L`. -/
@[expose] def efRightPred (L : Language.{u, v}) : (efChainLanguage L).Relations 1 := .inr .rightPred

/-- Depth-index unary relation symbol $J$ in `efChainLanguage L`. -/
@[expose] def efIdxPred (L : Language.{u, v}) : (efChainLanguage L).Relations 1 := .inr .idxPred

/-- Binary depth-order relation symbol $<_J$ in `efChainLanguage L`. -/
@[expose] def efIdxLt (L : Language.{u, v}) : (efChainLanguage L).Relations 2 := .inr .idxLt

/-- `(2 * n + 1)`-ary tuple-equivalence relation symbol $E_n$ in `efChainLanguage L`. -/
@[expose] def efTupleRel (L : Language.{u, v}) (n : ℕ) :
    (efChainLanguage L).Relations (2 * n + 1) := .inr (.tupleRel n)

/-- Depth constant symbol $d_m$ in `efChainLanguage L`. -/
@[expose] def efDepthConst (L : Language.{u, v}) (m : ℕ) : (efChainLanguage L).Constants :=
  .inr (.depth m)

/-- Definitional unfolding of `efLeftPred`. -/
theorem efLeftPred_def (L : Language.{u, v}) : efLeftPred L = .inr .leftPred := rfl

/-- Definitional unfolding of `efRightPred`. -/
theorem efRightPred_def (L : Language.{u, v}) : efRightPred L = .inr .rightPred := rfl

/-- Definitional unfolding of `efIdxPred`. -/
theorem efIdxPred_def (L : Language.{u, v}) : efIdxPred L = .inr .idxPred := rfl

/-- Definitional unfolding of `efIdxLt`. -/
theorem efIdxLt_def (L : Language.{u, v}) : efIdxLt L = .inr .idxLt := rfl

/-- Definitional unfolding of `efTupleRel`. -/
theorem efTupleRel_def (L : Language.{u, v}) (n : ℕ) : efTupleRel L n = .inr (.tupleRel n) := rfl

/-- Definitional unfolding of `efDepthConst`. -/
theorem efDepthConst_def (L : Language.{u, v}) (m : ℕ) : efDepthConst L m = .inr (.depth m) := rfl

/-- `efChainLanguage L` has countably many function symbols whenever `L` does. -/
instance instCountableFunctionsEfChainLanguage {L : Language.{u, v}}
    [Countable (Σ l, L.Functions l)] : Countable (Σ l, (efChainLanguage L).Functions l) :=
  have : Countable (Σ l, L.Functions l ⊕ L.Functions l) :=
    Countable.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm
  have : Countable (Σ l, EfChainConst.{u} l) := Function.Surjective.countable
    (f := fun m : ℕ ↦ (⟨0, .depth m⟩ : Σ l, EfChainConst.{u} l)) fun ⟨_, ⟨m⟩⟩ ↦ ⟨m, rfl⟩
  Countable.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

/-- `efChainLanguage L` has countably many relation symbols whenever `L` does. -/
instance instCountableRelationsEfChainLanguage {L : Language.{u, v}}
    [Countable (Σ l, L.Relations l)] : Countable (Σ l, (efChainLanguage L).Relations l) := by
  have : Countable (Σ l, L.Relations l ⊕ L.Relations l) :=
    Countable.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm
  have : Countable (Σ l, EfChainExtraRel.{v} l) :=
    Function.Surjective.countable
      (f := Sum.elim (![⟨1, .leftPred⟩, ⟨1, .rightPred⟩, ⟨1, .idxPred⟩, ⟨2, .idxLt⟩] :
          Fin 4 → Σ l, EfChainExtraRel.{v} l)
        (fun n : ℕ ↦ ⟨2 * n + 1, .tupleRel n⟩))
      fun ⟨_, r⟩ ↦ by
        cases r with
        | leftPred => exact ⟨.inl 0, rfl⟩ | rightPred => exact ⟨.inl 1, rfl⟩
        | idxPred => exact ⟨.inl 2, rfl⟩ | idxLt => exact ⟨.inl 3, rfl⟩
        | tupleRel n => exact ⟨.inr n, rfl⟩
  exact Countable.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

section EfChainCoding

variable {L : Language.{u, v}}

private def efPackTuple {α : Type*} {n : ℕ} (u : α) (xs ys : Fin n → α) :
    Fin (2 * n + 1) → α := fun i ↦
  if h0 : i.1 = 0 then u
  else if h1 : i.1 - 1 < n then xs ⟨i.1 - 1, h1⟩ else ys ⟨i.1 - 1 - n, by omega⟩

private theorem efPackTuple_comp {α β : Type*} (h : α → β) {n : ℕ} (u : α) (xs ys : Fin n → α) :
    (fun i ↦ h (efPackTuple u xs ys i)) = efPackTuple (h u) (h ∘ xs) (h ∘ ys) := by
  funext i; dsimp only [Function.comp_apply, efPackTuple]; split_ifs <;> rfl

private theorem efPackTuple_eq_iff {α : Type*} {n : ℕ} {u₁ u₂ : α} {xs₁ xs₂ ys₁ ys₂ : Fin n → α} :
    efPackTuple u₁ xs₁ ys₁ = efPackTuple u₂ xs₂ ys₂ ↔ u₁ = u₂ ∧ xs₁ = xs₂ ∧ ys₁ = ys₂ := by
  refine ⟨fun h ↦ ⟨?_, funext fun j ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  · simpa [efPackTuple] using congr_fun h 0
  · simpa [efPackTuple, j.2] using congr_fun h ⟨j.1 + 1, by omega⟩
  · have hnot : ¬ (n + j.1 < n) := by omega
    have hsub : n + j.1 - n = j.1 := by omega
    simpa [efPackTuple, hnot, hsub] using congr_fun h ⟨n + j.1 + 1, by omega⟩

private theorem efPackTuple_zero_arity {α : Type*} (u : α) (xs ys : Fin 0 → α) :
    efPackTuple u xs ys = ![u] := by funext i; fin_cases i; rfl

private noncomputable def efAtomicSentence (L : Language.{u, v})
    [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)] (n : ℕ) :
    (efChainLanguage L).Sentence :=
  let uVar : Fin (1 + n + n) := Fin.castAdd n (Fin.castAdd n 0)
  let xVar : Fin n → Fin (1 + n + n) := fun j ↦ Fin.castAdd n (Fin.natAdd 1 j)
  let yVar : Fin n → Fin (1 + n + n) := fun j ↦ Fin.natAdd (1 + n) j
  (allLast (n := 1) (k := n) (allLast (n := 1 + n) (k := n)
    (((efIdxPred L).boundedFormula₁ (&uVar) ⊓
        (BoundedFormula.iInf fun j : Fin n ↦ (efLeftPred L).boundedFormula₁ (&(xVar j))) ⊓
        (BoundedFormula.iInf fun j : Fin n ↦ (efRightPred L).boundedFormula₁ (&(yVar j))) ⊓
        (efTupleRel L n).boundedFormula
          (efPackTuple (&uVar) (fun j ↦ &(xVar j)) (fun j ↦ &(yVar j)))).imp
      ((BoundedFormula.iInf fun p : Fin n × Fin n ↦
          ((&(xVar p.1)).bdEqual (&(xVar p.2))).iff
            ((&(yVar p.1)).bdEqual (&(yVar p.2)))) ⊓
        (BoundedFormula.iInf fun s : Σ k, L.Functions k ↦
          BoundedFormula.iInf fun g : Fin s.1 → Fin n ↦ BoundedFormula.iInf fun r : Fin n ↦
            ((Term.func ((efInlL L).onFunction s.2) (fun i ↦ &(xVar (g i)))).bdEqual
                (&(xVar r))).iff
              ((Term.func ((efInrL L).onFunction s.2) (fun i ↦ &(yVar (g i)))).bdEqual
                (&(yVar r)))) ⊓
        (BoundedFormula.iInf fun s : Σ l, L.Relations l ↦
          BoundedFormula.iInf fun g : Fin s.1 → Fin n ↦
            (((efInlL L).onRelation s.2).boundedFormula (fun i ↦ &(xVar (g i)))).iff
              (((efInrL L).onRelation s.2).boundedFormula (fun i ↦ &(yVar (g i))))))))).all

private theorem realize_efAtomicSentence [Finite (Σ l, L.Functions l)]
    [Finite (Σ l, L.Relations l)] {W : Type w} [(efChainLanguage L).Structure W] (n : ℕ) :
    W ⊨ efAtomicSentence L n ↔
      ∀ (u : W) (xs ys : Fin n → W),
        Structure.RelMap (efIdxPred L) ![u] →
        (∀ j, Structure.RelMap (efLeftPred L) ![xs j]) →
        (∀ j, Structure.RelMap (efRightPred L) ![ys j]) →
        Structure.RelMap (efTupleRel L n) (efPackTuple u xs ys) →
          (∀ i j : Fin n, xs i = xs j ↔ ys i = ys j) ∧
          (∀ {k : ℕ} (f : L.Functions k) (g : Fin k → Fin n) (r : Fin n),
            Structure.funMap ((efInlL L).onFunction f) (xs ∘ g) = xs r ↔
              Structure.funMap ((efInrL L).onFunction f) (ys ∘ g) = ys r) ∧
          (∀ {l : ℕ} (R : L.Relations l) (g : Fin l → Fin n),
            Structure.RelMap ((efInlL L).onRelation R) (xs ∘ g) ↔
              Structure.RelMap ((efInrL L).onRelation R) (ys ∘ g)) := by
  have hsnoc (u : W) : Fin.snoc (α := fun _ ↦ W) (default : Fin 0 → W) u 0 = u :=
    Fin.snoc_last (n := 0) (α := fun _ ↦ W) u default
  simp only [efAtomicSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    realize_allLast, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_iInf, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_rel, BoundedFormula.realize_rel₁, Term.realize_func,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.append_left, Fin.append_right, hsnoc,
    Prod.forall, Sigma.forall]
  have hpack (u : W) (xs ys : Fin n → W) :
      (fun i ↦ (efPackTuple
          (Term.var (Sum.inr (Fin.castAdd n (Fin.castAdd n (0 : Fin 1)))) :
            (efChainLanguage L).Term (Empty ⊕ Fin (1 + n + n)))
          (fun j ↦ Term.var (Sum.inr (Fin.castAdd n (Fin.natAdd 1 j))))
          (fun j ↦ Term.var (Sum.inr (Fin.natAdd (1 + n) j))) i).realize
        (Sum.elim (default : Empty → W)
          (Fin.append (Fin.append (Fin.snoc (default : Fin 0 → W) u) xs) ys))) =
      efPackTuple u xs ys := by
    rw [efPackTuple_comp (Term.realize _)]
    congr 1
    · rw [Term.realize_var, Sum.elim_inr, Fin.append_left, Fin.append_left, hsnoc]
    · ext j; rw [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.append_left,
        Fin.append_right]
    · ext j; rw [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.append_right]
  simp_rw [hpack]
  exact ⟨fun h u xs ys hu hxs hys hE ↦
      let ⟨⟨hv, hf⟩, hr⟩ := h u xs ys ⟨⟨⟨hu, hxs⟩, hys⟩, hE⟩
      ⟨hv, fun f g r ↦ hf _ f g r, fun R g ↦ hr _ R g⟩,
    fun h u xs ys ⟨⟨⟨hu, hxs⟩, hys⟩, hE⟩ ↦
      let ⟨hv, hf, hr⟩ := h u xs ys hu hxs hys hE
      ⟨⟨fun i j ↦ hv i j, fun _ f g r ↦ hf f g r⟩, fun _ R g ↦ hr R g⟩⟩

private noncomputable def efExtSentence (L : Language.{u, v}) (n : ℕ) :
    (efChainLanguage L).Sentence :=
  let uVar : Fin (2 + n + n) := Fin.castAdd n (Fin.castAdd n 0)
  let vVar : Fin (2 + n + n) := Fin.castAdd n (Fin.castAdd n 1)
  let xVar : Fin n → Fin (2 + n + n) := fun j ↦ Fin.castAdd n (Fin.natAdd 2 j)
  let yVar : Fin n → Fin (2 + n + n) := fun j ↦ Fin.natAdd (2 + n) j
  let lift2 {m : ℕ} (i : Fin m) : Fin (m + 1 + 1) := i.castSucc.castSucc
  (allLast (n := 2) (k := n) (allLast (n := 2 + n) (k := n)
    (((efIdxPred L).boundedFormula₁ (&uVar) ⊓ (efIdxPred L).boundedFormula₁ (&vVar) ⊓
        (efIdxLt L).boundedFormula₂ (&vVar) (&uVar) ⊓
        (BoundedFormula.iInf fun j : Fin n ↦ (efLeftPred L).boundedFormula₁ (&(xVar j))) ⊓
        (BoundedFormula.iInf fun j : Fin n ↦ (efRightPred L).boundedFormula₁ (&(yVar j))) ⊓
        (efTupleRel L n).boundedFormula
          (efPackTuple (&uVar) (fun j ↦ &(xVar j)) (fun j ↦ &(yVar j)))).imp
      ((((efLeftPred L).boundedFormula₁ (&(Fin.last (2 + n + n)))).imp
          (((efRightPred L).boundedFormula₁ (&(Fin.last (2 + n + n + 1))) ⊓
              (efTupleRel L (n + 1)).boundedFormula
                (efPackTuple (&(lift2 vVar))
                  (Fin.snoc (fun j ↦ &(lift2 (xVar j))) (&(Fin.last (2 + n + n)).castSucc))
                  (Fin.snoc (fun j ↦ &(lift2 (yVar j))) (&(Fin.last (2 + n + n + 1)))))).ex
            )).all ⊓
        (((efRightPred L).boundedFormula₁ (&(Fin.last (2 + n + n)))).imp
          (((efLeftPred L).boundedFormula₁ (&(Fin.last (2 + n + n + 1))) ⊓
              (efTupleRel L (n + 1)).boundedFormula
                (efPackTuple (&(lift2 vVar))
                  (Fin.snoc (fun j ↦ &(lift2 (xVar j))) (&(Fin.last (2 + n + n + 1))))
                  (Fin.snoc (fun j ↦ &(lift2 (yVar j))) (&(Fin.last (2 + n + n)).castSucc))
                )).ex)).all)))).all.all

private theorem realize_efExtSentence {W : Type w} [(efChainLanguage L).Structure W] (n : ℕ) :
    W ⊨ efExtSentence L n ↔
      ∀ (u v : W) (xs ys : Fin n → W),
        Structure.RelMap (efIdxPred L) ![u] → Structure.RelMap (efIdxPred L) ![v] →
        Structure.RelMap (efIdxLt L) ![v, u] →
        (∀ j, Structure.RelMap (efLeftPred L) ![xs j]) →
        (∀ j, Structure.RelMap (efRightPred L) ![ys j]) →
        Structure.RelMap (efTupleRel L n) (efPackTuple u xs ys) →
          (∀ x : W, Structure.RelMap (efLeftPred L) ![x] →
            ∃ y : W, Structure.RelMap (efRightPred L) ![y] ∧
              Structure.RelMap (efTupleRel L (n + 1))
                (efPackTuple v (Fin.snoc xs x) (Fin.snoc ys y))) ∧
          (∀ y : W, Structure.RelMap (efRightPred L) ![y] →
            ∃ x : W, Structure.RelMap (efLeftPred L) ![x] ∧
              Structure.RelMap (efTupleRel L (n + 1))
                (efPackTuple v (Fin.snoc xs x) (Fin.snoc ys y))) := by
  have hsnoc2_0 (u v : W) :
      Fin.snoc (α := fun _ ↦ W) (Fin.snoc (α := fun _ ↦ W) (default : Fin 0 → W) u) v 0 = u := rfl
  have hsnoc2_1 (u v : W) :
      Fin.snoc (α := fun _ ↦ W) (Fin.snoc (α := fun _ ↦ W) (default : Fin 0 → W) u) v 1 = v := rfl
  simp only [efExtSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, realize_allLast, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_iInf, BoundedFormula.realize_rel₂,
    BoundedFormula.realize_rel₁, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.append_left, Fin.append_right, Fin.snoc_last, hsnoc2_0, hsnoc2_1]
  simp only [BoundedFormula.realize_rel]
  have hpack0 (u v : W) (xs ys : Fin n → W) :
      (fun i ↦ (efPackTuple (Term.var (Sum.inr (Fin.castAdd n (Fin.castAdd n 0))) :
            (efChainLanguage L).Term (Empty ⊕ Fin (2 + n + n)))
          (fun j ↦ Term.var (Sum.inr (Fin.castAdd n (Fin.natAdd 2 j))))
          (fun j ↦ Term.var (Sum.inr (Fin.natAdd (2 + n) j))) i).realize
        (Sum.elim (default : Empty → W)
          (Fin.append (Fin.append (Fin.snoc (Fin.snoc (default : Fin 0 → W) u) v) xs) ys))) =
      efPackTuple u xs ys := by
    rw [efPackTuple_comp (Term.realize _)]
    simp only [Function.comp_def, Term.realize_var, Sum.elim_inr, Fin.append_left,
      Fin.append_right, hsnoc2_0]
  have hpackF (u v : W) (xs ys : Fin n → W) (x y : W) :
      (fun i ↦ (efPackTuple
          (Term.var (Sum.inr (Fin.castAdd n (Fin.castAdd n 1)).castSucc.castSucc) :
            (efChainLanguage L).Term (Empty ⊕ Fin (2 + n + n + 1 + 1)))
          (Fin.snoc (fun j ↦ Term.var (Sum.inr (Fin.castAdd n (Fin.natAdd 2 j)).castSucc.castSucc))
            (Term.var (Sum.inr (Fin.last (2 + n + n)).castSucc)))
          (Fin.snoc (fun j ↦ Term.var (Sum.inr (Fin.natAdd (2 + n) j).castSucc.castSucc))
            (Term.var (Sum.inr (Fin.last (2 + n + n + 1))))) i).realize
        (Sum.elim (default : Empty → W) (Fin.snoc (Fin.snoc (Fin.append (Fin.append
          (Fin.snoc (Fin.snoc (default : Fin 0 → W) u) v) xs) ys) x) y))) =
      efPackTuple v (Fin.snoc xs x) (Fin.snoc ys y) := by
    rw [efPackTuple_comp (Term.realize _)]; congr 1
    · rw [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.append_left, Fin.append_left, hsnoc2_1]
    · exact (Fin.comp_snoc (Term.realize _) _ _).trans (by
        congr 1
        · ext j; rw [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
        · rw [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last])
    · exact (Fin.comp_snoc (Term.realize _) _ _).trans (by
        congr 1
        · ext j; rw [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.append_right]
        · rw [Term.realize_var, Sum.elim_inr, Fin.snoc_last])
  have hpackB (u v : W) (xs ys : Fin n → W) (y x : W) :
      (fun i ↦ (efPackTuple
          (Term.var (Sum.inr (Fin.castAdd n (Fin.castAdd n 1)).castSucc.castSucc) :
            (efChainLanguage L).Term (Empty ⊕ Fin (2 + n + n + 1 + 1)))
          (Fin.snoc (fun j ↦ Term.var (Sum.inr (Fin.castAdd n (Fin.natAdd 2 j)).castSucc.castSucc))
            (Term.var (Sum.inr (Fin.last (2 + n + n + 1)))))
          (Fin.snoc (fun j ↦ Term.var (Sum.inr (Fin.natAdd (2 + n) j).castSucc.castSucc))
            (Term.var (Sum.inr (Fin.last (2 + n + n)).castSucc))) i).realize
        (Sum.elim (default : Empty → W) (Fin.snoc (Fin.snoc (Fin.append (Fin.append
          (Fin.snoc (Fin.snoc (default : Fin 0 → W) u) v) xs) ys) y) x))) =
      efPackTuple v (Fin.snoc xs x) (Fin.snoc ys y) := by
    rw [efPackTuple_comp (Term.realize _)]; congr 1
    · rw [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.append_left, Fin.append_left, hsnoc2_1]
    · exact (Fin.comp_snoc (Term.realize _) _ _).trans (by
        congr 1
        · ext j; rw [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
        · rw [Term.realize_var, Sum.elim_inr, Fin.snoc_last])
    · exact (Fin.comp_snoc (Term.realize _) _ _).trans (by
        congr 1
        · ext j; rw [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.append_right]
        · rw [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last])
  simp_rw [hpack0, hpackF, hpackB]
  exact ⟨fun h u v xs ys hu hv hvu hxs hys hE ↦ h u v xs ys ⟨⟨⟨⟨⟨hu, hv⟩, hvu⟩, hxs⟩, hys⟩, hE⟩,
    fun h u v xs ys ⟨⟨⟨⟨⟨hu, hv⟩, hvu⟩, hxs⟩, hys⟩, hE⟩ ↦ h u v xs ys hu hv hvu hxs hys hE⟩

private def efInitSentence (L : Language.{u, v}) : (efChainLanguage L).Sentence :=
  (efIdxPred L).boundedFormula₁ (efDepthConst L 0).term ⊓
    (efTupleRel L 0).boundedFormula₁ (efDepthConst L 0).term

private theorem realize_efInitSentence {W : Type w} [(efChainLanguage L).Structure W] :
    W ⊨ efInitSentence L ↔
      Structure.RelMap (efIdxPred L) ![(efDepthConst L 0 : W)] ∧
        Structure.RelMap (efTupleRel L 0) ![(efDepthConst L 0 : W)] := by
  simp only [efInitSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel₁, Term.realize_constants]

/-- Step sentence $d_{m + 1} \in J \wedge d_{m + 1} <_J d_m$ in `efChainLanguage L`. -/
@[expose] def efStepSentence (L : Language.{u, v}) (m : ℕ) : (efChainLanguage L).Sentence :=
  (efIdxPred L).boundedFormula₁ (efDepthConst L (m + 1)).term ⊓
    (efIdxLt L).boundedFormula₂ (efDepthConst L (m + 1)).term (efDepthConst L m).term

/-- Definitional unfolding of `efStepSentence`. -/
theorem efStepSentence_def (L : Language.{u, v}) (m : ℕ) :
    efStepSentence L m =
      ((efIdxPred L).boundedFormula ![(efDepthConst L (m + 1)).term] ⊓
        (efIdxLt L).boundedFormula ![(efDepthConst L (m + 1)).term, (efDepthConst L m).term]) :=
  rfl

/-- Characterization of realization for `efStepSentence L m`. -/
@[simp, grind =] theorem realize_efStepSentence {W : Type w} [(efChainLanguage L).Structure W]
    (m : ℕ) :
    W ⊨ efStepSentence L m ↔
      Structure.RelMap (efIdxPred L) ![(efDepthConst L (m + 1) : W)] ∧
        Structure.RelMap (efIdxLt L) ![(efDepthConst L (m + 1) : W), (efDepthConst L m : W)] := by
  simp only [efStepSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂, Term.realize_constants]

/-- Countable first-order base theory over `efChainLanguage L` asserting that `efLeftPred` and
`efRightPred` cut out nonempty `L`-substructures, `efTupleRel n` preserves all unnested atomic
`L`-formulas for every arity `n : ℕ`, `efTupleRel` steps back and forth along `efIdxLt`, and
`efDepthConst 0` lies in `efIdxPred` with `efTupleRel 0` holding at the empty tuple. -/
noncomputable def efBaseTheory (L : Language.{u, v})
    [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)] : (efChainLanguage L).Theory :=
  {predSubstructureSentence (efInlL L) (efLeftPred L),
   predSubstructureSentence (efInrL L) (efRightPred L), efInitSentence L} ∪
    Set.range (efAtomicSentence L) ∪ Set.range (efExtSentence L)

/-- `efBaseTheory L` is countable for every finite signature `L`. -/
theorem countable_efBaseTheory [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)] :
    (efBaseTheory L).Countable :=
  (((Set.countable_singleton _).insert _).insert _).union (Set.countable_range _) |>.union
    (Set.countable_range _)

/-- Closure of `efLeftPred` under `L`-functions in any model of `efBaseTheory L`. -/
theorem efLeftPred_fun_mem [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(efChainLanguage L).Structure W] (hW : W ⊨ efBaseTheory L)
    {m : ℕ} (f : L.Functions m) (xs : Fin m → W)
    (hxs : ∀ i, Structure.RelMap (efLeftPred L) ![xs i]) :
    Structure.RelMap (efLeftPred L) ![Structure.funMap ((efInlL L).onFunction f) xs] :=
  ((realize_predSubstructureSentence (efInlL L) (efLeftPred L)).mp
    ((Theory.model_iff (efBaseTheory L)).mp hW _ (Or.inl (Or.inl (Or.inl rfl))))).2 f xs hxs

/-- Closure of `efRightPred` under `L`-functions in any model of `efBaseTheory L`. -/
theorem efRightPred_fun_mem [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(efChainLanguage L).Structure W] (hW : W ⊨ efBaseTheory L)
    {m : ℕ} (f : L.Functions m) (ys : Fin m → W)
    (hys : ∀ i, Structure.RelMap (efRightPred L) ![ys i]) :
    Structure.RelMap (efRightPred L) ![Structure.funMap ((efInrL L).onFunction f) ys] :=
  ((realize_predSubstructureSentence (efInrL L) (efRightPred L)).mp
    ((Theory.model_iff (efBaseTheory L)).mp hW _
      (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))).2 f ys hys

/-- Left `L`-substructure $P_1^{\mathbf{W}}$ of `(efInlL L).reduct W` cut out by `efLeftPred` in a
model `W` of `efBaseTheory L`. -/
@[expose] def efLeftSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(efChainLanguage L).Structure W] (hW : W ⊨ efBaseTheory L) :
    @Substructure L W ((efInlL L).reduct W) :=
  let _ : L.Structure W := (efInlL L).reduct W
  { carrier := {w : W | Structure.RelMap (L := efChainLanguage L) (efLeftPred L) ![w]}
    fun_mem := fun {_} ↦ efLeftPred_fun_mem hW }

/-- Right `L`-substructure $P_2^{\mathbf{W}}$ of `(efInrL L).reduct W` cut out by `efRightPred` in
a model `W` of `efBaseTheory L`. -/
@[expose] def efRightSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(efChainLanguage L).Structure W] (hW : W ⊨ efBaseTheory L) :
    @Substructure L W ((efInrL L).reduct W) :=
  let _ : L.Structure W := (efInrL L).reduct W
  { carrier := {w : W | Structure.RelMap (L := efChainLanguage L) (efRightPred L) ![w]}
    fun_mem := fun {_} ↦ efRightPred_fun_mem hW }

/-- Definitional unfolding of `efLeftSub`. -/
theorem efLeftSub_def [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(efChainLanguage L).Structure W] (hW : W ⊨ efBaseTheory L) :
    efLeftSub hW =
      (let _ : L.Structure W := (efInlL L).reduct W
       { carrier := {w : W | Structure.RelMap (L := efChainLanguage L) (efLeftPred L) ![w]}
         fun_mem := fun {_} ↦ efLeftPred_fun_mem hW }) := rfl

/-- Definitional unfolding of `efRightSub`. -/
theorem efRightSub_def [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(efChainLanguage L).Structure W] (hW : W ⊨ efBaseTheory L) :
    efRightSub hW =
      (let _ : L.Structure W := (efInrL L).reduct W
       { carrier := {w : W | Structure.RelMap (L := efChainLanguage L) (efRightPred L) ![w]}
         fun_mem := fun {_} ↦ efRightPred_fun_mem hW }) := rfl

/-- Underlying carrier set of `efLeftSub hW`. -/
@[simp, grind =] theorem coe_efLeftSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(efChainLanguage L).Structure W] (hW : W ⊨ efBaseTheory L) :
    ((efLeftSub hW : @Substructure L W ((efInlL L).reduct W)) : Set W) =
      {w : W | Structure.RelMap (L := efChainLanguage L) (efLeftPred L) ![w]} := rfl

/-- Underlying carrier set of `efRightSub hW`. -/
@[simp, grind =] theorem coe_efRightSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(efChainLanguage L).Structure W] (hW : W ⊨ efBaseTheory L) :
    ((efRightSub hW : @Substructure L W ((efInrL L).reduct W)) : Set W) =
      {w : W | Structure.RelMap (L := efChainLanguage L) (efRightPred L) ![w]} := rfl

/-- In any model `W` of `efBaseTheory L`, `efLeftSub hW` is nonempty. -/
theorem nonempty_efLeftSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(efChainLanguage L).Structure W] (hW : W ⊨ efBaseTheory L) :
    Nonempty (efLeftSub hW) :=
  let ⟨x, hx⟩ := ((realize_predSubstructureSentence (efInlL L) (efLeftPred L)).mp
    ((Theory.model_iff (efBaseTheory L)).mp hW _ (Or.inl (Or.inl (Or.inl rfl))))).1
  ⟨⟨x, hx⟩⟩

/-- In any model `W` of `efBaseTheory L`, `efRightSub hW` is nonempty. -/
theorem nonempty_efRightSub [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {W : Type w} [(efChainLanguage L).Structure W] (hW : W ⊨ efBaseTheory L) :
    Nonempty (efRightSub hW) :=
  let ⟨y, hy⟩ := ((realize_predSubstructureSentence (efInrL L) (efRightPred L)).mp
    ((Theory.model_iff (efBaseTheory L)).mp hW _ (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))).1
  ⟨⟨y, hy⟩⟩

@[instance_reducible]
private noncomputable def efStageStructure {M N : Type w} [L.Structure M] [L.Structure N]
    (m₀ : M) (n₀ : N) (K : ℕ) :
    (efChainLanguage L).Structure ((M ⊕ N) ⊕ ULift.{w} (Fin (K + 1))) where
  funMap {_} F ws := match F with
    | .inl (.inl f) => .inl (.inl (Structure.funMap f (evalLeft m₀ ∘ ws)))
    | .inl (.inr f) => .inl (.inr (Structure.funMap f (evalRight n₀ ∘ ws)))
    | .inr (.depth d) => .inr (ULift.up (if hd : d ≤ K then ⟨K - d, by omega⟩ else ⟨0, by omega⟩))
  RelMap {_} R ws := match R with
    | .inl (.inl r) => (∀ i, ∃ m : M, ws i = .inl (.inl m)) ∧ Structure.RelMap r (evalLeft m₀ ∘ ws)
    | .inl (.inr r) => (∀ i, ∃ n : N, ws i = .inl (.inr n)) ∧ Structure.RelMap r (evalRight n₀ ∘ ws)
    | .inr .leftPred => ∃ m : M, ws 0 = .inl (.inl m)
    | .inr .rightPred => ∃ n : N, ws 0 = .inl (.inr n)
    | .inr .idxPred => ∃ u : Fin (K + 1), ws 0 = .inr (ULift.up u)
    | .inr .idxLt =>
      ∃ u v : Fin (K + 1), ws 0 = .inr (ULift.up u) ∧ ws 1 = .inr (ULift.up v) ∧ u < v
    | .inr (.tupleRel n) =>
      ∃ (u : Fin (K + 1)) (a : Fin n → M) (b : Fin n → N),
        ws = efPackTuple (.inr (ULift.up u)) (fun j ↦ .inl (.inl (a j)))
          (fun j ↦ .inl (.inr (b j))) ∧
        TauCeti.BFEquiv (L := L.graphLanguage) (u.1 : Ordinal.{0}) n
          (L.toGraphExpanded ∘ a) (L.toGraphExpanded ∘ b)

/-- **Forward Depth-`K` Model Existence for `efChainLanguage`**: given nonempty `L`-structures
`M, N : Type w` over a finite signature `L` whose graph expansions are depth-`K` back-and-forth
equivalent at the empty tuple, there exists a nonempty `(efChainLanguage L)`-structure `W : Type w`
modeling `efBaseTheory L` and `efStepSentence L m` for all `m < K`, whose left and right
`L`-substructures `efLeftSub` and `efRightSub` are `L`-isomorphic to `M` and `N`. -/
theorem exists_efChainLanguage_model_of_bfEquiv [Finite (Σ l, L.Functions l)]
    [Finite (Σ l, L.Relations l)] {M N : Type w} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] {K : ℕ}
    (hbf : TauCeti.BFEquiv (L := L.graphLanguage) (K : Ordinal.{0}) 0
      (Fin.elim0 : Fin 0 → L.GraphExpanded M) (Fin.elim0 : Fin 0 → L.GraphExpanded N)) :
    ∃ (W : Type w) (instW : (efChainLanguage L).Structure W)
      (hW : @Theory.Model (efChainLanguage L) W instW (efBaseTheory L)),
      Nonempty W ∧
      (∀ m < K, @Sentence.Realize (efChainLanguage L) W instW (efStepSentence L m)) ∧
      Nonempty (@Language.Equiv L M (@efLeftSub L _ _ W instW hW) _
        (@Substructure.inducedStructure L W (@LHom.reduct L (efChainLanguage L) (efInlL L) W instW)
          (@efLeftSub L _ _ W instW hW))) ∧
      Nonempty (@Language.Equiv L N (@efRightSub L _ _ W instW hW) _
        (@Substructure.inducedStructure L W (@LHom.reduct L (efChainLanguage L) (efInrL L) W instW)
          (@efRightSub L _ _ W instW hW))) := by
  obtain ⟨m₀⟩ := ‹Nonempty M›; obtain ⟨n₀⟩ := ‹Nonempty N›
  let W : Type w := (M ⊕ N) ⊕ ULift.{w} (Fin (K + 1))
  let instW : (efChainLanguage L).Structure W := efStageStructure m₀ n₀ K
  let _ : (efChainLanguage L).Structure W := instW
  have hW : W ⊨ efBaseTheory L := by
    refine (Theory.model_iff (efBaseTheory L)).mpr fun φ hφ ↦ ?_
    rcases hφ with ((rfl | rfl | hinit) | ⟨n, rfl⟩) | ⟨n, rfl⟩
    · exact (realize_predSubstructureSentence (efInlL L) (efLeftPred L)).mpr
        ⟨⟨.inl (.inl m₀), m₀, rfl⟩, fun _ _ _ ↦ ⟨_, rfl⟩⟩
    · exact (realize_predSubstructureSentence (efInrL L) (efRightPred L)).mpr
        ⟨⟨.inl (.inr n₀), n₀, rfl⟩, fun _ _ _ ↦ ⟨_, rfl⟩⟩
    · obtain rfl : φ = efInitSentence L := Set.mem_singleton_iff.mp hinit
      rw [realize_efInitSentence]
      have hd0 : (efDepthConst L 0 : W) = .inr (ULift.up ⟨K, by omega⟩) := by
        change (Sum.inr (ULift.up (if hd : 0 ≤ K then ⟨K - 0, _⟩ else ⟨0, _⟩)) : W) = _; simp
      rw [hd0]
      exact ⟨⟨⟨K, by omega⟩, rfl⟩, ⟨⟨K, by omega⟩, Fin.elim0, Fin.elim0,
        (efPackTuple_zero_arity _ _ _).symm, by
          simpa only [Subsingleton.elim (L.toGraphExpanded ∘ (Fin.elim0 : Fin 0 → M)) Fin.elim0,
            Subsingleton.elim (L.toGraphExpanded ∘ (Fin.elim0 : Fin 0 → N)) Fin.elim0] using hbf⟩⟩
    · rw [realize_efAtomicSentence]
      rintro uW xs ys _ _ _ ⟨u', a, b, hpack, hbf_u⟩
      obtain ⟨_, rfl, rfl⟩ := efPackTuple_eq_iff.mp hpack
      have hsame := (sameAtomicType_graphExpanded_iff a b).mp hbf_u.sameAtomicType
      refine ⟨fun i j ↦ ⟨fun h ↦ congrArg (Sum.inl ∘ Sum.inr)
            ((hsame.1 i j).mp (Sum.inl.inj (Sum.inl.inj h))),
          fun h ↦ congrArg (Sum.inl ∘ Sum.inl)
            ((hsame.1 i j).mpr (Sum.inr.inj (Sum.inl.inj h)))⟩,
        fun {k} f g r ↦ ⟨fun h ↦ congrArg (Sum.inl ∘ Sum.inr)
            ((hsame.2.1 f g r).mp (Sum.inl.inj (Sum.inl.inj h))),
          fun h ↦ congrArg (Sum.inl ∘ Sum.inl)
            ((hsame.2.1 f g r).mpr (Sum.inr.inj (Sum.inl.inj h)))⟩,
        fun {l} R g ↦ ?_⟩
      change ((∀ i, ∃ m : M, (.inl (.inl (a (g i))) : W) = .inl (.inl m)) ∧
          Structure.RelMap R (a ∘ g)) ↔
        ((∀ i, ∃ b' : N, (.inl (.inr (b (g i))) : W) = .inl (.inr b')) ∧
          Structure.RelMap R (b ∘ g))
      rw [and_iff_right (fun i ↦ ⟨a (g i), rfl⟩), and_iff_right (fun i ↦ ⟨b (g i), rfl⟩)]
      exact hsame.2.2 R g
    · rw [realize_efExtSentence]
      rintro uW vW xs ys _ _ ⟨u₁, v₁, hv₁, hu₁, hlt⟩ _ _ ⟨u', a, b, hpack, hbf_u⟩
      obtain ⟨rfl, rfl, rfl⟩ := efPackTuple_eq_iff.mp hpack
      have hu₁' : (.inr (ULift.up u') : W) = .inr (ULift.up v₁) := hu₁
      obtain rfl : u' = v₁ := ULift.up.inj (Sum.inr.inj hu₁')
      have hv₁' : vW = .inr (ULift.up u₁) := hv₁
      have hbf_step := (TauCeti.BFEquiv.add_one (u₁.1 : Ordinal.{0})
        (L.toGraphExpanded ∘ a) (L.toGraphExpanded ∘ b)).mp
        (hbf_u.mono (by exact_mod_cast Nat.succ_le_of_lt hlt))
      refine ⟨?_, ?_⟩
      · rintro _ ⟨m, rfl⟩
        obtain ⟨y_gr, hy_bf⟩ := hbf_step.2.1 (L.toGraphExpanded m)
        refine ⟨.inl (.inr (L.ofGraphExpanded y_gr)), ⟨_, rfl⟩, u₁, Fin.snoc a m,
          Fin.snoc b (L.ofGraphExpanded y_gr), ?_, ?_⟩
        · rw [hv₁']; congr 1
          · exact (Fin.comp_snoc (Sum.inl ∘ Sum.inl) a m).symm
          · exact (Fin.comp_snoc (Sum.inl ∘ Sum.inr) b _).symm
        · rwa [Fin.comp_snoc L.toGraphExpanded a m,
            show L.toGraphExpanded ∘ Fin.snoc b (L.ofGraphExpanded y_gr) =
              Fin.snoc (L.toGraphExpanded ∘ b) y_gr from
              (Fin.comp_snoc L.toGraphExpanded b _).trans (by simp)]
      · rintro _ ⟨y, rfl⟩
        obtain ⟨x_gr, hx_bf⟩ := hbf_step.2.2 (L.toGraphExpanded y)
        refine ⟨.inl (.inl (L.ofGraphExpanded x_gr)), ⟨_, rfl⟩, u₁,
          Fin.snoc a (L.ofGraphExpanded x_gr), Fin.snoc b y, ?_, ?_⟩
        · rw [hv₁']; congr 1
          · exact (Fin.comp_snoc (Sum.inl ∘ Sum.inl) a _).symm
          · exact (Fin.comp_snoc (Sum.inl ∘ Sum.inr) b y).symm
        · rwa [show L.toGraphExpanded ∘ Fin.snoc a (L.ofGraphExpanded x_gr) =
              Fin.snoc (L.toGraphExpanded ∘ a) x_gr from
              (Fin.comp_snoc L.toGraphExpanded a _).trans (by simp),
            Fin.comp_snoc L.toGraphExpanded b y]
  refine ⟨W, instW, hW, ⟨.inl (.inl m₀)⟩, fun m hm ↦ ?_,
    ⟨injSubEquiv (efInlL L) (Sum.inl ∘ Sum.inl) (Sum.inl_injective.comp Sum.inl_injective)
      (efLeftSub hW) (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
      (fun _ xs ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ⟨xs i, rfl⟩, h⟩⟩)⟩,
    ⟨injSubEquiv (efInrL L) (Sum.inl ∘ Sum.inr) (Sum.inl_injective.comp Sum.inr_injective)
      (efRightSub hW) (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
      (fun _ ys ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ⟨ys i, rfl⟩, h⟩⟩)⟩⟩
  rw [realize_efStepSentence]
  have hm1 : m + 1 ≤ K := hm; have hm0 : m ≤ K := hm.le
  have hc1 : (efDepthConst L (m + 1) : W) = .inr (ULift.up ⟨K - (m + 1), by omega⟩) := by
    change (Sum.inr (ULift.up (if hd : m + 1 ≤ K then ⟨K - (m + 1), _⟩ else ⟨0, _⟩)) : W) = _
    simp [hm1]
  have hc0 : (efDepthConst L m : W) = .inr (ULift.up ⟨K - m, by omega⟩) := by
    change (Sum.inr (ULift.up (if hd : m ≤ K then ⟨K - m, _⟩ else ⟨0, _⟩)) : W) = _; simp [hm0]
  rw [hc1, hc0]
  exact ⟨⟨⟨K - (m + 1), by omega⟩, rfl⟩,
    ⟨K - (m + 1), by omega⟩, ⟨K - m, by omega⟩, rfl, rfl, by change K - (m + 1) < K - m; omega⟩

/-- **Backward Limit-Model Decoding for `efChainLanguage`**: in any `(efChainLanguage L)`-structure
`W` modeling both `efBaseTheory L` and every `efStepSentence L m` (`m : ℕ`) over a finite signature
`L`, the extracted `L`-substructures `efLeftSub` and `efRightSub` satisfy `TauCeti.PotentialIso`. -/
theorem potentialIso_efLeftSub_efRightSub [Finite (Σ l, L.Functions l)]
    [Finite (Σ l, L.Relations l)] {W : Type w} [(efChainLanguage L).Structure W]
    (hBase : W ⊨ efBaseTheory L) (hSteps : ∀ m : ℕ, W ⊨ efStepSentence L m) :
    @TauCeti.PotentialIso L (efLeftSub hBase) (efRightSub hBase)
      (@Substructure.inducedStructure L W ((efInlL L).reduct W) (efLeftSub hBase))
      (@Substructure.inducedStructure L W ((efInrL L).reduct W) (efRightSub hBase)) := by
  let M' := efLeftSub hBase; let N' := efRightSub hBase
  let _ : L.Structure M' := @Substructure.inducedStructure L W ((efInlL L).reduct W) M'
  let _ : L.Structure N' := @Substructure.inducedStructure L W ((efInrL L).reduct W) N'
  have hmod := (Theory.model_iff (efBaseTheory L)).mp hBase
  have hInit := realize_efInitSentence.mp
    (hmod (efInitSentence L) (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))
  have hInJ : ∀ m : ℕ, Structure.RelMap (efIdxPred L) ![(efDepthConst L m : W)] := fun
    | 0 => hInit.1
    | m + 1 => ((realize_efStepSentence m).mp (hSteps m)).1
  refine potentialIso_iff_graphExpanded.mpr (TauCeti.IsTupleBFSystem.potentialIso
    (S := {p | ∃ m : ℕ, Structure.RelMap (efTupleRel L p.1)
      (efPackTuple (efDepthConst L m : W)
        (fun j ↦ (L.ofGraphExpanded (p.2.1 j)).1) (fun j ↦ (L.ofGraphExpanded (p.2.2 j)).1))})
    ⟨⟨0, by rw [efPackTuple_zero_arity]; exact hInit.2⟩, ?_, ?_, ?_⟩)
  · rintro n a b ⟨m, hmE⟩
    let a' : Fin n → M' := L.ofGraphExpanded ∘ a; let b' : Fin n → N' := L.ofGraphExpanded ∘ b
    change TauCeti.SameAtomicType (L.toGraphExpanded ∘ a') (L.toGraphExpanded ∘ b')
    rw [sameAtomicType_graphExpanded_iff]
    have hAt := (realize_efAtomicSentence n).mp
      (hmod (efAtomicSentence L n) (Or.inl (Or.inr ⟨n, rfl⟩)))
      (efDepthConst L m : W) (fun j ↦ (a' j).1) (fun j ↦ (b' j).1)
      (hInJ m) (fun j ↦ (a' j).2) (fun j ↦ (b' j).2) hmE
    refine ⟨fun i j ↦ Subtype.ext_iff.trans ((hAt.1 i j).trans Subtype.ext_iff.symm),
      fun {k} f g r ↦ ?_, fun {l} R g ↦ hAt.2.2 R g⟩
    have hM_sub : ((Structure.funMap f (a' ∘ g) : M') : W) =
        Structure.funMap ((efInlL L).onFunction f) ((fun j ↦ (a' j).1) ∘ g) := by
      let _ : L.Structure W := (efInlL L).reduct W; exact M'.subtype.map_fun f (a' ∘ g)
    have hN_sub : ((Structure.funMap f (b' ∘ g) : N') : W) =
        Structure.funMap ((efInrL L).onFunction f) ((fun j ↦ (b' j).1) ∘ g) := by
      let _ : L.Structure W := (efInrL L).reduct W; exact N'.subtype.map_fun f (b' ∘ g)
    rw [Subtype.ext_iff, Subtype.ext_iff, hM_sub, hN_sub]; exact hAt.2.1 f g r
  · rintro n a b ⟨m, hmE⟩ x
    have hStep := (realize_efStepSentence m).mp (hSteps m)
    obtain ⟨yW, hyR, hyE⟩ := ((realize_efExtSentence n).mp
      (hmod (efExtSentence L n) (Or.inr ⟨n, rfl⟩)) _ _ _ _
      (hInJ m) hStep.1 hStep.2 (fun j ↦ (L.ofGraphExpanded (a j)).2)
      (fun j ↦ (L.ofGraphExpanded (b j)).2) hmE).1
      (L.ofGraphExpanded x).1 (L.ofGraphExpanded x).2
    let y' : L.GraphExpanded N' := L.toGraphExpanded (⟨yW, hyR⟩ : N')
    refine ⟨y', m + 1, ?_⟩
    change Structure.RelMap (efTupleRel L (n + 1)) _
    have hL : (fun j ↦ (L.ofGraphExpanded (Fin.snoc (α := fun _ ↦ L.GraphExpanded M') a x j)).1) =
        Fin.snoc (fun j ↦ (L.ofGraphExpanded (a j)).1) (L.ofGraphExpanded x).1 :=
      Fin.comp_snoc (fun z : L.GraphExpanded M' ↦ (L.ofGraphExpanded z).1) a x
    have hR : (fun j ↦ (L.ofGraphExpanded (Fin.snoc (α := fun _ ↦ L.GraphExpanded N') b y' j)).1) =
        Fin.snoc (fun j ↦ (L.ofGraphExpanded (b j)).1) yW := by
      have h := Fin.comp_snoc (fun z : L.GraphExpanded N' ↦ (L.ofGraphExpanded z).1) b y'
      simpa [y', Function.comp_def] using h
    simpa only [hL, hR] using hyE
  · rintro n a b ⟨m, hmE⟩ y
    have hStep := (realize_efStepSentence m).mp (hSteps m)
    obtain ⟨xW, hxL, hxE⟩ := ((realize_efExtSentence n).mp
      (hmod (efExtSentence L n) (Or.inr ⟨n, rfl⟩)) _ _ _ _
      (hInJ m) hStep.1 hStep.2 (fun j ↦ (L.ofGraphExpanded (a j)).2)
      (fun j ↦ (L.ofGraphExpanded (b j)).2) hmE).2
      (L.ofGraphExpanded y).1 (L.ofGraphExpanded y).2
    let x' : L.GraphExpanded M' := L.toGraphExpanded (⟨xW, hxL⟩ : M')
    refine ⟨x', m + 1, ?_⟩
    change Structure.RelMap (efTupleRel L (n + 1)) _
    have hL : (fun j ↦ (L.ofGraphExpanded (Fin.snoc (α := fun _ ↦ L.GraphExpanded M') a x' j)).1) =
        Fin.snoc (fun j ↦ (L.ofGraphExpanded (a j)).1) xW := by
      have h := Fin.comp_snoc (fun z : L.GraphExpanded M' ↦ (L.ofGraphExpanded z).1) a x'
      simpa [x', Function.comp_def] using h
    have hR : (fun j ↦ (L.ofGraphExpanded (Fin.snoc (α := fun _ ↦ L.GraphExpanded N') b y j)).1) =
        Fin.snoc (fun j ↦ (L.ofGraphExpanded (b j)).1) (L.ofGraphExpanded y).1 :=
      Fin.comp_snoc (fun z : L.GraphExpanded N' ↦ (L.ofGraphExpanded z).1) b y
    simpa only [hL, hR] using hxE

end EfChainCoding

/-! ### 3. Finite-Even-Cardinality Sharpness Logic `AbstractLogic.evenFinite` -/

/-- Four-element Boolean algebra of formal tags $\{0, 1, E, O\}$ for `AbstractLogic.evenFinite`,
where `evenFin` holds in `M` iff `M` is finite of even cardinality and `notEvenFin` is its
complement. -/
inductive EvenFiniteTag : Type
  /-- Falsum tag `0`. -/
  | bot : EvenFiniteTag
  /-- Verum tag `1`. -/
  | top : EvenFiniteTag
  /-- Finite-even-cardinality tag `E` (`Finite M ∧ Even (Nat.card M)`). -/
  | evenFin : EvenFiniteTag
  /-- Complement tag `O` (`¬ (Finite M ∧ Even (Nat.card M))`). -/
  | notEvenFin : EvenFiniteTag
  deriving DecidableEq

/-- `EvenFiniteTag` has four elements and is therefore finite. -/
instance instFiniteEvenFiniteTag : Finite EvenFiniteTag :=
  Finite.of_surjective (![.bot, .top, .evenFin, .notEvenFin] : Fin 4 → EvenFiniteTag) fun
    | .bot => ⟨0, rfl⟩ | .top => ⟨1, rfl⟩ | .evenFin => ⟨2, rfl⟩ | .notEvenFin => ⟨3, rfl⟩

namespace EvenFiniteTag

/-- Semantic evaluation of an `EvenFiniteTag` on any carrier `M : Type w`. -/
@[expose] def Holds (M : Type w) : EvenFiniteTag → Prop
  | .bot => False | .top => True
  | .evenFin => Finite M ∧ Even (Nat.card M)
  | .notEvenFin => ¬ (Finite M ∧ Even (Nat.card M))

/-- Evaluation of `EvenFiniteTag.bot` is `False`. -/
@[simp, grind =] theorem holds_bot (M : Type w) : EvenFiniteTag.bot.Holds M ↔ False := Iff.rfl

/-- Evaluation of `EvenFiniteTag.top` is `True`. -/
@[simp, grind =] theorem holds_top (M : Type w) : EvenFiniteTag.top.Holds M ↔ True := Iff.rfl

/-- Evaluation of `EvenFiniteTag.evenFin` holds iff `M` is finite of even cardinality. -/
@[simp, grind =] theorem holds_evenFin (M : Type w) :
    EvenFiniteTag.evenFin.Holds M ↔ (Finite M ∧ Even (Nat.card M)) := Iff.rfl

/-- Evaluation of `EvenFiniteTag.notEvenFin` is the negation of `Finite M ∧ Even (Nat.card M)`. -/
@[simp, grind =] theorem holds_notEvenFin (M : Type w) :
    EvenFiniteTag.notEvenFin.Holds M ↔ ¬ (Finite M ∧ Even (Nat.card M)) := Iff.rfl

/-- Syntactic negation on `EvenFiniteTag`. -/
@[expose] def neg : EvenFiniteTag → EvenFiniteTag
  | .bot => .top | .top => .bot | .evenFin => .notEvenFin | .notEvenFin => .evenFin

/-- Syntactic conjunction on `EvenFiniteTag`. -/
@[expose] def conj : EvenFiniteTag → EvenFiniteTag → EvenFiniteTag
  | .bot, _ => .bot
  | .top, x => x
  | .evenFin, .bot => .bot | .evenFin, .top => .evenFin
  | .evenFin, .evenFin => .evenFin | .evenFin, .notEvenFin => .bot
  | .notEvenFin, .bot => .bot | .notEvenFin, .top => .notEvenFin
  | .notEvenFin, .evenFin => .bot | .notEvenFin, .notEvenFin => .notEvenFin

/-- `EvenFiniteTag.neg` implements semantic negation on `EvenFiniteTag.Holds`. -/
@[simp, grind =] theorem holds_neg (M : Type w) (φ : EvenFiniteTag) :
    φ.neg.Holds M ↔ ¬ φ.Holds M := by cases φ <;> simp [neg, Holds]

/-- `EvenFiniteTag.conj` implements semantic conjunction on `EvenFiniteTag.Holds`. -/
@[simp, grind =] theorem holds_conj (M : Type w) (φ ψ : EvenFiniteTag) :
    (φ.conj ψ).Holds M ↔ (φ.Holds M ∧ ψ.Holds M) := by cases φ <;> cases ψ <;> simp [conj, Holds]

/-- Bijections preserve `EvenFiniteTag.Holds`. -/
theorem holds_iff_of_equiv {M N : Type w} (e : M ≃ N) (φ : EvenFiniteTag) :
    φ.Holds M ↔ φ.Holds N := by
  have hev : (Finite M ∧ Even (Nat.card M)) ↔ (Finite N ∧ Even (Nat.card N)) := by
    rw [e.finite_iff, Nat.card_congr e]
  cases φ <;> simp [Holds, hev]

end EvenFiniteTag

private theorem bfEquiv_of_isRelational_of_isEmpty_relations
    {L₁ : Language.{u, v}} [L₁.IsRelational] [∀ l, IsEmpty (L₁.Relations l)]
    {M N : Type w} [L₁.Structure M] [L₁.Structure N]
    {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : @TauCeti.BFEquiv Language.empty _ M N Language.emptyStructure Language.emptyStructure
      α n a b) :
    TauCeti.BFEquiv (L := L₁) α n a b := by
  let _ : Language.empty.Structure M := Language.emptyStructure
  let _ : Language.empty.Structure N := Language.emptyStructure
  induction α using Ordinal.limitRecOn generalizing n with
  | zero =>
    have h0 := (TauCeti.BFEquiv.zero (L := Language.empty)).mp h
    exact TauCeti.BFEquiv.zero.mpr
      ((TauCeti.sameAtomicType_iff _ _).mpr ⟨fun i j ↦ h0.eq_iff i j, fun r _ ↦ isEmptyElim r⟩)
  | add_one α ih =>
    obtain ⟨hα, hforth, hback⟩ := (TauCeti.BFEquiv.add_one (L := Language.empty) α a b).mp h
    exact (TauCeti.BFEquiv.add_one α a b).mpr
      ⟨ih hα, fun x ↦ let ⟨y, hy⟩ := hforth x; ⟨y, ih hy⟩,
        fun y ↦ let ⟨x, hx⟩ := hback y; ⟨x, ih hx⟩⟩
  | limit α hlim ih =>
    exact (TauCeti.BFEquiv.limit hlim a b).mpr fun β hβ ↦
      ih β hβ ((TauCeti.BFEquiv.limit (L := Language.empty) hlim a b).mp h β hβ)

/-- `pemptyLanguage.graphLanguage` has no relation symbols in any arity. -/
instance instIsEmptyPemptyGraphRelations (l : ℕ) :
    IsEmpty (pemptyLanguage.{u, v}.graphLanguage.Relations l) :=
  ⟨fun | .base r => PEmpty.elim r | .graph f => PEmpty.elim f⟩

namespace AbstractLogic

/-- Four-sentence finite-even-cardinality sharpness logic assigning `EvenFiniteTag` to every
signature with identity renaming and carrier-cardinality semantics `EvenFiniteTag.Holds`. -/
@[expose] def evenFinite.{u', v', w''} : AbstractLogic.{u', v', w'', 0} where
  Sentence _ := EvenFiniteTag
  onSentence _ := id
  onSentence_id _ := rfl
  onSentence_comp _ _ _ := rfl
  Realize M := fun φ ↦ φ.Holds M
  realize_onSentence := fun _ _ _ _ _ _ ↦ Iff.rfl
  realize_equiv := fun ⟨e⟩ φ ↦ EvenFiniteTag.holds_iff_of_equiv e.toEquiv φ

/-- Definitional unfolding of `AbstractLogic.evenFinite`. -/
theorem evenFinite_def :
    AbstractLogic.evenFinite.{u, v, w} =
      { Sentence := fun _ ↦ EvenFiniteTag
        onSentence := fun _ ↦ id
        onSentence_id := fun _ ↦ rfl
        onSentence_comp := fun _ _ _ ↦ rfl
        Realize := fun M _ φ ↦ φ.Holds M
        realize_onSentence := fun _ _ _ _ _ _ ↦ Iff.rfl
        realize_equiv := fun ⟨e⟩ φ ↦ EvenFiniteTag.holds_iff_of_equiv e.toEquiv φ } := rfl

/-- Sentences of `AbstractLogic.evenFinite` over any signature `L` are `EvenFiniteTag`. -/
@[simp, grind =] theorem evenFinite_sentence (L : Language.{u, v}) :
    (AbstractLogic.evenFinite.{u, v, w}).Sentence L = EvenFiniteTag := rfl

/-- Sentence renaming in `AbstractLogic.evenFinite` is the identity. -/
@[simp, grind =] theorem evenFinite_onSentence {L L' : Language.{u, v}} (g : L →ᴸ L')
    (φ : (AbstractLogic.evenFinite.{u, v, w}).Sentence L) :
    (AbstractLogic.evenFinite.{u, v, w}).onSentence g φ = φ := rfl

/-- Satisfaction in `AbstractLogic.evenFinite` coincides with `EvenFiniteTag.Holds`. -/
@[simp, grind =] theorem evenFinite_realize {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (φ : (AbstractLogic.evenFinite.{u, v, w}).Sentence L) :
    (AbstractLogic.evenFinite.{u, v, w}).Realize M φ ↔ EvenFiniteTag.Holds M φ := Iff.rfl

/-- Full compactness of `AbstractLogic.evenFinite`: every finitely satisfiable theory over any
signature `L` is finite (since `EvenFiniteTag` is finite) and hence satisfiable. -/
theorem evenFinite_isSatisfiable_of_isFinitelySatisfiable {L : Language.{u, v}}
    {T : (AbstractLogic.evenFinite.{u, v, w}).Theory L}
    (hT : (AbstractLogic.evenFinite.{u, v, w}).IsFinitelySatisfiable T) :
    (AbstractLogic.evenFinite.{u, v, w}).IsSatisfiable T := by
  have : Finite ((AbstractLogic.evenFinite.{u, v, w}).Sentence L) := instFiniteEvenFiniteTag
  exact hT T (Set.toFinite T) fun _ h ↦ h

/-- Full Karp back-and-forth invariance of `AbstractLogic.evenFinite` across all signatures `L`
(including signatures with function symbols): potentially isomorphic `L`-structures agree on all
sentences of `evenFinite`. -/
theorem evenFinite_equiv_of_potentialIso {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] (h : TauCeti.PotentialIso (L := L) M N) :
    (AbstractLogic.evenFinite.{u, v, w}).Equiv (L := L) M N := by
  intro φ
  by_cases hM : Finite M
  · obtain ⟨e⟩ := (finite_potentialIso_iff_nonempty_equiv (L := L)).mp h
    exact (AbstractLogic.evenFinite.{u, v, w}).realize_iff_of_equiv e φ
  · have hN : ¬ Finite N := fun _ ↦ hM h.symm.finite_of_finite
    rw [evenFinite_realize, evenFinite_realize]
    rcases φ with _ | _ | _ | _ <;> simp [EvenFiniteTag.Holds, hM, hN]

/-- Semantic negation closure of `AbstractLogic.evenFinite`. -/
theorem evenFinite_neg {L : Language.{u, v}}
    (φ : (AbstractLogic.evenFinite.{u, v, w}).Sentence L) :
    ∃ ψ : (AbstractLogic.evenFinite.{u, v, w}).Sentence L,
      ∀ (M : Type w) [L.Structure M],
        (AbstractLogic.evenFinite.{u, v, w}).Realize M ψ ↔
          ¬ (AbstractLogic.evenFinite.{u, v, w}).Realize M φ :=
  ⟨EvenFiniteTag.neg φ, fun M _ ↦ EvenFiniteTag.holds_neg M φ⟩

/-- Semantic binary-conjunction closure of `AbstractLogic.evenFinite`. -/
theorem evenFinite_conj {L : Language.{u, v}}
    (φ₁ φ₂ : (AbstractLogic.evenFinite.{u, v, w}).Sentence L) :
    ∃ χ : (AbstractLogic.evenFinite.{u, v, w}).Sentence L,
      ∀ (M : Type w) [L.Structure M],
        (AbstractLogic.evenFinite.{u, v, w}).Realize M χ ↔
          ((AbstractLogic.evenFinite.{u, v, w}).Realize M φ₁ ∧
            (AbstractLogic.evenFinite.{u, v, w}).Realize M φ₂) :=
  ⟨EvenFiniteTag.conj φ₁ φ₂, fun M _ ↦ EvenFiniteTag.holds_conj M φ₁ φ₂⟩

/-- Existence of a universally realized sentence in `AbstractLogic.evenFinite`. -/
theorem evenFinite_top (L : Language.{u, v}) :
    ∃ τ : (AbstractLogic.evenFinite.{u, v, w}).Sentence L,
      ∀ (M : Type w) [L.Structure M], (AbstractLogic.evenFinite.{u, v, w}).Realize M τ :=
  ⟨EvenFiniteTag.top, fun _ _ ↦ trivial⟩

/-- Finitary first-order logic is not expressively reducible to `AbstractLogic.evenFinite`:
pure sets of sizes `1` and `3` over `pemptyLanguage` are both finite of odd cardinality (hence
`evenFinite`-equivalent) yet separated by `cardLeSentence pemptyLanguage 1`. -/
theorem not_expressivelyLe_firstOrder_evenFinite :
    ¬ (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLe AbstractLogic.evenFinite.{u, v, w} := by
  intro h
  let M₁ : Type w := ULift.{w} (Fin 1); let M₃ : Type w := ULift.{w} (Fin 3)
  let _ : pemptyLanguage.{u, v}.Structure M₁ := pemptyStructure M₁
  let _ : pemptyLanguage.{u, v}.Structure M₃ := pemptyStructure M₃
  have hodd₁ : ¬ (Finite M₁ ∧ Even (Nat.card M₁)) := by
    rintro ⟨_, _, hm⟩; have hc : Nat.card M₁ = 1 := by simp [M₁]
    omega
  have hodd₃ : ¬ (Finite M₃ ∧ Even (Nat.card M₃)) := by
    rintro ⟨_, _, hm⟩; have hc : Nat.card M₃ = 3 := by simp [M₃]
    omega
  have heq : (AbstractLogic.evenFinite.{u, v, w}).Equiv (L := pemptyLanguage.{u, v}) M₁ M₃ := fun
    | .bot | .top => Iff.rfl
    | .evenFin => iff_of_false hodd₁ hodd₃
    | .notEvenFin => iff_of_true hodd₁ hodd₃
  have hfo := h.equiv_of_equiv heq (cardLeSentence pemptyLanguage.{u, v} 1)
  rw [firstOrder_realize, firstOrder_realize,
    realize_cardLeSentence_iff_card_le, realize_cardLeSentence_iff_card_le] at hfo
  exact (by simp [M₃] : ¬ (#M₃ ≤ (1 : Cardinal.{w}))) (hfo.mp (by simp [M₁]))

/-- For every finite rank `k : ℕ`, there exist `[Nontrivial]` pure sets `M, N : Type w` over
`pemptyLanguage.{u, v}` (of sizes `2 * k + 2` and `2 * k + 3`) whose graph expansions are depth-`k`
back-and-forth equivalent at the empty tuple while `evenFinite.Realize M .evenFin` holds and
`evenFinite.Realize N .evenFin` fails. -/
theorem exists_nontrivial_bfEquiv_evenFinite (k : ℕ) :
    ∃ (M N : Type w) (SM : pemptyLanguage.{u, v}.Structure M)
      (SN : pemptyLanguage.{u, v}.Structure N),
      Nontrivial M ∧ Nontrivial N ∧
        @TauCeti.BFEquiv pemptyLanguage.{u, v}.graphLanguage _
          (pemptyLanguage.{u, v}.GraphExpanded M) (pemptyLanguage.{u, v}.GraphExpanded N)
          (@instStructureGraphExpanded pemptyLanguage.{u, v} M SM)
          (@instStructureGraphExpanded pemptyLanguage.{u, v} N SN)
          (k : Ordinal.{0}) 0 Fin.elim0 Fin.elim0 ∧
        @AbstractLogic.Realize AbstractLogic.evenFinite.{u, v, w}
          pemptyLanguage.{u, v} M SM .evenFin ∧
        ¬ @AbstractLogic.Realize AbstractLogic.evenFinite.{u, v, w}
          pemptyLanguage.{u, v} N SN .evenFin := by
  let M : Type w := ULift.{w} (Fin (2 * k + 2)); let N : Type w := ULift.{w} (Fin (2 * k + 3))
  let SM : pemptyLanguage.{u, v}.Structure M := pemptyStructure M
  let SN : pemptyLanguage.{u, v}.Structure N := pemptyStructure N
  let _ : pemptyLanguage.{u, v}.Structure M := SM; let _ : pemptyLanguage.{u, v}.Structure N := SN
  have hntM : Nontrivial M := ⟨ULift.up ⟨0, by omega⟩, ULift.up ⟨1, by omega⟩,
    fun h ↦ by simpa [Fin.ext_iff] using ULift.up.inj h⟩
  have hntN : Nontrivial N := ⟨ULift.up ⟨0, by omega⟩, ULift.up ⟨1, by omega⟩,
    fun h ↦ by simpa [Fin.ext_iff] using ULift.up.inj h⟩
  have hbf_empty :
      @TauCeti.BFEquiv Language.empty _ M N Language.emptyStructure Language.emptyStructure
        (k : Ordinal.{0}) 0 Fin.elim0 Fin.elim0 := by
    rw [@TauCeti.bfEquiv_empty_elim0_natCast_iff.{w, w, 0} M N Language.emptyStructure
      Language.emptyStructure k]
    have hMcard : ENat.card M = ((2 * k + 2 : ℕ) : ℕ∞) := by simp [M]
    have hNcard : ENat.card N = ((2 * k + 3 : ℕ) : ℕ∞) := by simp [N]
    rw [hMcard, hNcard, min_eq_right (by exact_mod_cast (by omega : k ≤ 2 * k + 2)),
      min_eq_right (by exact_mod_cast (by omega : k ≤ 2 * k + 3))]
  refine ⟨M, N, SM, SN, hntM, hntN, bfEquiv_of_isRelational_of_isEmpty_relations hbf_empty, ?_, ?_⟩
  · refine ⟨inferInstance, ?_⟩
    have hc : Nat.card M = 2 * k + 2 := by simp [M]
    exact hc ▸ ⟨k + 1, by omega⟩
  · rintro ⟨_, _, hm⟩; have hc : Nat.card N = 2 * k + 3 := by simp [N]
    omega

end AbstractLogic

end FirstOrder.Language
