/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.ModelTheory.BackAndForth.Equivalence
public import TauCeti.ModelTheory.BackAndForth.Karp
public import TauCeti.ModelTheory.Infinitary.LanguageMap
public import Mathlib.ModelTheory.Satisfiability

import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.BackAndForth.PureSet
import TauCeti.ModelTheory.Infinitary.Symbols
import TauCeti.ModelTheory.PartialEquiv
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Signature Transport and Back-and-Forth Invariance Along Language Equivalences

This module establishes signature, theory, semantic, and back-and-forth invariance across
first-order language equivalences `e : L ≃ᴸ L'` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). It constructs the induced equivalences on function symbols,
relation symbols, total symbol types, first-order theories, `L_{ω₁ω}` sentence sets, and structure
isomorphisms to `e.toLHom.reduct`, and proves invariance of atomic types, ordinal back-and-forth
equivalence (`TauCeti.BFEquiv`), potential isomorphism (`TauCeti.PotentialIso`), infinitary
sentence equivalence (`TauCeti.InfEquivAt`, `TauCeti.InfEquivW`), and Karp's theorem.

## Main definitions

- `PaperLib.FirstOrder.Language.LEquiv.onFunctionEquiv`,
  `PaperLib.FirstOrder.Language.LEquiv.onRelationEquiv`,
  `PaperLib.FirstOrder.Language.LEquiv.onSymbolsEquiv`: arity-preserving bijections on function
  symbols, relation symbols, and full symbol sets induced by `e : L ≃ᴸ L'`.
- `PaperLib.FirstOrder.Language.LEquiv.onTheoryEquiv`,
  `PaperLib.FirstOrder.Language.LEquiv.onSentenceSet`: bijections on first-order theories and
  `L_{ω₁ω}` sentence sets induced by `e : L ≃ᴸ L'`.
- `PaperLib.FirstOrder.Language.LEquiv.reductEquiv`: bijection between `L'`-isomorphisms
  `M ≃[L'] N` and `L`-isomorphisms between `e.toLHom.reduct M` and `e.toLHom.reduct N`.

## Main results

- `PaperLib.FirstOrder.Language.LEquiv.lift_card_eq`,
  `PaperLib.FirstOrder.Language.LEquiv.realize_onBoundedFormulaInf_reduct`,
  `PaperLib.FirstOrder.Language.LEquiv.onSentenceSet_realize_reduct`: cardinal equality of
  equivalent signatures and reduct preservation of infinitary formula and sentence-set realization.
- `PaperLib.FirstOrder.Language.LEquiv.isRelational`,
  `PaperLib.FirstOrder.Language.LEquiv.sameAtomicType_reduct_iff`,
  `PaperLib.FirstOrder.Language.LEquiv.bfEquiv_reduct_iff`,
  `PaperLib.FirstOrder.Language.LEquiv.bfEquiv_omega0_reduct_iff`: invariance of relationality,
  atomic types, and transfinite back-and-forth equivalence under passage to `e.toLHom.reduct`.
- `PaperLib.FirstOrder.Language.LEquiv.potentialIso_reduct_iff`,
  `PaperLib.FirstOrder.Language.LEquiv.reduct_countable_potentialIso_iff_iso`,
  `PaperLib.FirstOrder.Language.LEquiv.infEquivAt_reduct_iff`,
  `PaperLib.FirstOrder.Language.LEquiv.infEquivW_reduct_iff`,
  `PaperLib.FirstOrder.Language.LEquiv.reduct_potentialIso_iff_infEquivAt`,
  `PaperLib.FirstOrder.Language.LEquiv.reduct_potentialIso_iff_infEquivW`,
  `PaperLib.FirstOrder.Language.LEquiv.reduct_countable_infEquivAt_nat_iff_iso`: invariance of
  potential isomorphism, infinitary equivalence, and Karp's theorem across `e : L ≃ᴸ L'`.

## References

- Carol R. Karp (1965), *Finite-quantifier equivalence*, in *The Theory of Models*, Studies in
  Logic and the Foundations of Mathematics, North-Holland, pp. 407–412,
  `doi:10.1016/B978-0-7204-2233-7.50043-5`.
- H. Jerome Keisler (1971), *Model Theory for Infinitary Logic*, Studies in Logic and the
  Foundations of Mathematics 62, North-Holland, ISBN `0-7204-2258-2`.
- Wilfrid Hodges (1993), *Model Theory*, Encyclopedia of Mathematics and its Applications 42,
  Cambridge University Press, `doi:10.1017/CBO9780511551574`, Chapter 3.
-/

public section

open Cardinal FirstOrder
open FirstOrder.Language hiding Equiv

namespace PaperLib.FirstOrder.Language.LEquiv

universe u v u' v' uα uι uκ w w' o

section SignatureAndSemantics

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- Equivalence `L.Functions n ≃ L'.Functions n` induced by `e : L ≃ᴸ L'`. -/
def onFunctionEquiv (e : L ≃ᴸ L') (n : ℕ) : L.Functions n ≃ L'.Functions n where
  toFun := e.toLHom.onFunction (n := n)
  invFun := e.invLHom.onFunction (n := n)
  left_inv f := by
    simpa [LHom.comp_onFunction, LHom.id_onFunction] using
      congrFun (congrArg (fun g : L →ᴸ L ↦ g.onFunction (n := n)) e.left_inv) f
  right_inv f := by
    simpa [LHom.comp_onFunction, LHom.id_onFunction] using
      congrFun (congrArg (fun g : L' →ᴸ L' ↦ g.onFunction (n := n)) e.right_inv) f

/-- Equivalence `L.Relations n ≃ L'.Relations n` induced by `e : L ≃ᴸ L'`. -/
def onRelationEquiv (e : L ≃ᴸ L') (n : ℕ) : L.Relations n ≃ L'.Relations n where
  toFun := e.toLHom.onRelation (n := n)
  invFun := e.invLHom.onRelation (n := n)
  left_inv r := by
    simpa [LHom.comp_onRelation, LHom.id_onRelation] using
      congrFun (congrArg (fun g : L →ᴸ L ↦ g.onRelation (n := n)) e.left_inv) r
  right_inv r := by
    simpa [LHom.comp_onRelation, LHom.id_onRelation] using
      congrFun (congrArg (fun g : L' →ᴸ L' ↦ g.onRelation (n := n)) e.right_inv) r

/-- Equivalence `L.Symbols ≃ L'.Symbols` between full symbol sets induced by `e : L ≃ᴸ L'`. -/
def onSymbolsEquiv (e : L ≃ᴸ L') : L.Symbols ≃ L'.Symbols :=
  Equiv.sumCongr (Equiv.sigmaCongrRight (onFunctionEquiv e))
    (Equiv.sigmaCongrRight (onRelationEquiv e))

/-- Equivalent first-order languages have equal universe-lifted cardinalities. -/
theorem lift_card_eq (e : L ≃ᴸ L') :
    Cardinal.lift.{max u' v'} L.card = Cardinal.lift.{max u v} L'.card :=
  Cardinal.lift_mk_eq'.mpr ⟨onSymbolsEquiv e⟩

/-- Equivalence `L.Theory ≃ L'.Theory` between first-order theories induced by `e : L ≃ᴸ L'`. -/
def onTheoryEquiv (e : L ≃ᴸ L') : L.Theory ≃ L'.Theory where
  toFun := e.toLHom.onTheory
  invFun := e.invLHom.onTheory
  left_inv T := by
    ext φ
    simp only [LHom.mem_onTheory, exists_exists_and_eq_and]
    have hId : ∀ ψ : L.Sentence, e.invLHom.onSentence (e.toLHom.onSentence ψ) = ψ :=
      fun ψ ↦ e.onSentence.symm_apply_apply ψ
    simp [hId]
  right_inv T' := by
    ext ψ
    simp only [LHom.mem_onTheory, exists_exists_and_eq_and]
    have hId : ∀ χ : L'.Sentence, e.toLHom.onSentence (e.invLHom.onSentence χ) = χ :=
      fun χ ↦ e.onSentence.apply_symm_apply χ
    simp [hId]

/-- Equivalence between sets of `L_{ω₁ω}` sentences induced by `e : L ≃ᴸ L'`. -/
@[expose]
def onSentenceSet (e : L ≃ᴸ L') : Set L.Sentenceω ≃ Set L'.Sentenceω where
  toFun T := e.toLHom.onBoundedFormulaInf '' T
  invFun T' := e.invLHom.onBoundedFormulaInf '' T'
  left_inv T := by
    ext φ
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩
      rwa [← LHom.comp_onBoundedFormulaInf, e.left_inv, LHom.id_onBoundedFormulaInf]
    · intro hφ
      exact ⟨e.toLHom.onBoundedFormulaInf φ, ⟨φ, hφ, rfl⟩,
        by rw [← LHom.comp_onBoundedFormulaInf, e.left_inv, LHom.id_onBoundedFormulaInf]⟩
  right_inv T' := by
    ext ψ
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩
      rwa [← LHom.comp_onBoundedFormulaInf, e.right_inv, LHom.id_onBoundedFormulaInf]
    · intro hψ
      exact ⟨e.invLHom.onBoundedFormulaInf ψ, ⟨ψ, hψ, rfl⟩,
        by rw [← LHom.comp_onBoundedFormulaInf, e.right_inv, LHom.id_onBoundedFormulaInf]⟩

/-- Forward evaluation of `onSentenceSet` maps `T` by `e.toLHom.onBoundedFormulaInf`. -/
@[grind =]
theorem onSentenceSet_apply (e : L ≃ᴸ L') (T : Set L.Sentenceω) :
    onSentenceSet e T = e.toLHom.onBoundedFormulaInf '' T :=
  rfl

/-- Symmetry of `onSentenceSet` agrees with `onSentenceSet` of `e.symm`. -/
@[simp]
theorem onSentenceSet_symm (e : L ≃ᴸ L') : (onSentenceSet e).symm = onSentenceSet e.symm :=
  Equiv.ext fun _ ↦ rfl

/-- Realization of a translated `L_{∞ω}` formula in `M` agrees with realization in
`e.toLHom.reduct M`. -/
@[simp]
theorem realize_onBoundedFormulaInf_reduct (e : L ≃ᴸ L') {ι : Type uι} {α : Type uα}
    {M : Type w} [L'.Structure M] {n : ℕ} (φ : L.BoundedFormulaInf ι α n)
    (v : α → M) (xs : Fin n → M) :
    (e.toLHom.onBoundedFormulaInf φ).Realize v xs ↔
      @BoundedFormulaInf.Realize L ι α M (e.toLHom.reduct M) n φ v xs :=
  @LHom.realize_onBoundedFormulaInf L L' ι α e.toLHom M (e.toLHom.reduct M) _
    (@LHom.isExpansionOn_reduct L L' e.toLHom M _) n φ v xs

/-- Satisfaction of a translated `L_{ω₁ω}` sentence set in `M` agrees with satisfaction in
`e.toLHom.reduct M`. -/
theorem onSentenceSet_realize_reduct (e : L ≃ᴸ L') (T : Set L.Sentenceω) (M : Type w)
    [L'.Structure M] :
    (∀ ψ ∈ onSentenceSet e T, SentenceInf.Realize ψ M) ↔
      (∀ φ ∈ T, @SentenceInf.Realize L ℕ φ M (e.toLHom.reduct M)) := by
  constructor
  · intro h φ hφ
    have h' := h (e.toLHom.onBoundedFormulaInf φ) ⟨φ, hφ, rfl⟩
    exact (@LHom.realize_sentenceInf_onBoundedFormulaInf L L' ℕ e.toLHom M (e.toLHom.reduct M) _
      (@LHom.isExpansionOn_reduct L L' e.toLHom M _) φ).mp h'
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact (@LHom.realize_sentenceInf_onBoundedFormulaInf L L' ℕ e.toLHom M (e.toLHom.reduct M) _
      (@LHom.isExpansionOn_reduct L L' e.toLHom M _) φ).mpr (h φ hφ)

end SignatureAndSemantics

section BackAndForthInvariance

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- If `e : L ≃ᴸ L'` and `L'` is relational, then `L` is relational. -/
theorem isRelational (e : L ≃ᴸ L') [L'.IsRelational] : L.IsRelational :=
  fun n ↦ Function.isEmpty (e.toLHom.onFunction (n := n))

/-- Atomic-type agreement between tuples of `L'`-structures coincides with atomic-type agreement
in their `e.toLHom.reduct` `L`-structures. -/
theorem sameAtomicType_reduct_iff (e : L ≃ᴸ L') [L'.IsRelational]
    {M : Type w} {N : Type w'} [L'.Structure M] [L'.Structure N] {n : ℕ}
    (a : Fin n → M) (b : Fin n → N) :
    TauCeti.SameAtomicType (L := L') a b ↔
      @TauCeti.SameAtomicType L n M N
        (e.toLHom.reduct M) (e.toLHom.reduct N) (isRelational e) a b := by
  have : L.IsRelational := isRelational e
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  rw [TauCeti.sameAtomicType_iff, TauCeti.sameAtomicType_iff]
  refine and_congr_right fun _ ↦ ⟨fun h k r f ↦ h (e.toLHom.onRelation r) f, fun h k r' f ↦ ?_⟩
  have hr' : r' = e.toLHom.onRelation (e.invLHom.onRelation r') := by
    change r' = (e.toLHom.comp e.invLHom).onRelation r'
    rw [e.right_inv]
    rfl
  rw [hr']
  exact h (e.invLHom.onRelation r') f

/-- **Back-and-forth equivalence invariance**: along `e : L ≃ᴸ L'`, tuples `a` and `b` in
`L'`-structures `M` and `N` are back-and-forth equivalent at ordinal depth `α` iff they are
back-and-forth equivalent at depth `α` in the `e.toLHom.reduct` `L`-structures. -/
theorem bfEquiv_reduct_iff (e : L ≃ᴸ L') [L'.IsRelational]
    {M : Type w} {N : Type w'} [L'.Structure M] [L'.Structure N]
    (α : Ordinal.{o}) (n : ℕ) (a : Fin n → M) (b : Fin n → N) :
    TauCeti.BFEquiv (L := L') α n a b ↔
      @TauCeti.BFEquiv L (isRelational e) M N
        (e.toLHom.reduct M) (e.toLHom.reduct N) α n a b := by
  have : L.IsRelational := isRelational e
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  induction α using Ordinal.limitRecOn generalizing n with
  | zero =>
      rw [TauCeti.BFEquiv.zero, TauCeti.BFEquiv.zero]
      exact sameAtomicType_reduct_iff e a b
  | add_one α ih =>
      rw [TauCeti.BFEquiv.add_one, TauCeti.BFEquiv.add_one]
      simp only [ih]
  | limit α hα ih =>
      rw [TauCeti.BFEquiv.limit hα, TauCeti.BFEquiv.limit hα]
      exact forall₂_congr fun β hβ ↦ ih β hβ n a b

/-- Level-`ω` specialization of `bfEquiv_reduct_iff`. -/
theorem bfEquiv_omega0_reduct_iff (e : L ≃ᴸ L') [L'.IsRelational]
    {M : Type w} {N : Type w'} [L'.Structure M] [L'.Structure N]
    (n : ℕ) (a : Fin n → M) (b : Fin n → N) :
    TauCeti.BFEquiv (L := L') (Ordinal.omega0 : Ordinal.{o}) n a b ↔
      @TauCeti.BFEquiv L (isRelational e) M N
        (e.toLHom.reduct M) (e.toLHom.reduct N) (Ordinal.omega0 : Ordinal.{o}) n a b :=
  bfEquiv_reduct_iff e Ordinal.omega0 n a b

/-- Bijection between `L'`-isomorphisms `M ≃[L'] N` and `L`-isomorphisms between
`e.toLHom.reduct M` and `e.toLHom.reduct N`. -/
def reductEquiv (e : L ≃ᴸ L') {M : Type w} {N : Type w'} [L'.Structure M] [L'.Structure N] :
    (M ≃[L'] N) ≃ @Language.Equiv L M N (e.toLHom.reduct M) (e.toLHom.reduct N) :=
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  { toFun := fun f ↦
      { toEquiv := f.toEquiv
        map_fun' := fun fn x ↦ f.map_fun' (e.toLHom.onFunction fn) x
        map_rel' := fun r x ↦ f.map_rel' (e.toLHom.onRelation r) x }
    invFun := fun f ↦
      { toEquiv := f.toEquiv
        map_fun' := @fun n fn x ↦ by
          have h : f.toEquiv (Structure.funMap (e.toLHom.onFunction (e.invLHom.onFunction fn)) x) =
              Structure.funMap (e.toLHom.onFunction (e.invLHom.onFunction fn)) (f.toEquiv ∘ x) :=
            f.map_fun' (e.invLHom.onFunction fn) x
          have hfn : e.toLHom.onFunction (e.invLHom.onFunction fn) = fn := by
            simpa [LHom.comp_onFunction, LHom.id_onFunction] using
              congrFun (congrArg (fun g : L' →ᴸ L' ↦ g.onFunction (n := n)) e.right_inv) fn
          rwa [hfn] at h
        map_rel' := @fun n r x ↦ by
          have h : Structure.RelMap (e.toLHom.onRelation (e.invLHom.onRelation r))
              (f.toEquiv ∘ x) ↔
              Structure.RelMap (e.toLHom.onRelation (e.invLHom.onRelation r)) x :=
            f.map_rel' (e.invLHom.onRelation r) x
          have hr : e.toLHom.onRelation (e.invLHom.onRelation r) = r := by
            simpa [LHom.comp_onRelation, LHom.id_onRelation] using
              congrFun (congrArg (fun g : L' →ᴸ L' ↦ g.onRelation (n := n)) e.right_inv) r
          rwa [hr] at h }
    left_inv := fun f ↦ by ext x; rfl
    right_inv := fun f ↦ by ext x; rfl }

private abbrev reductSubstructure (e : L ≃ᴸ L') {M : Type w} [L'.Structure M]
    (A : L'.Substructure M) : @Language.Substructure L M (e.toLHom.reduct M) :=
  let : L.Structure M := e.toLHom.reduct M
  { carrier := (A : Set M)
    fun_mem := fun fn x hx ↦ A.fun_mem (e.toLHom.onFunction fn) x hx }

private abbrev expandSubstructure (e : L ≃ᴸ L') {M : Type w} [L'.Structure M]
    (B : @Language.Substructure L M (e.toLHom.reduct M)) : L'.Substructure M :=
  let : L.Structure M := e.toLHom.reduct M
  { carrier := (B : Set M)
    fun_mem := fun fn x hx ↦ by
      have hfn : fn = e.toLHom.onFunction (e.invLHom.onFunction fn) := by
        change fn = (e.toLHom.comp e.invLHom).onFunction fn
        rw [e.right_inv]
        rfl
      rw [hfn]
      exact B.fun_mem (e.invLHom.onFunction fn) x hx }

private theorem reductSubstructure_fg (e : L ≃ᴸ L') {M : Type w} [L'.Structure M]
    {A : L'.Substructure M} (hA : A.FG) :
    @Substructure.FG L M (e.toLHom.reduct M) (reductSubstructure e A) := by
  let : L.Structure M := e.toLHom.reduct M
  obtain ⟨s, hs⟩ := hA
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [Substructure.closure_le]
    intro x hx
    change x ∈ (A : Set M)
    rw [← hs]
    exact Substructure.subset_closure hx
  · intro x hx
    let B : L'.Substructure M := expandSubstructure e (Substructure.closure L (s : Set M))
    have hAB : A ≤ B := by
      rw [← hs, Substructure.closure_le]
      intro y hy
      exact Substructure.subset_closure hy
    exact hAB hx

private theorem expandSubstructure_fg (e : L ≃ᴸ L') {M : Type w} [L'.Structure M]
    {B : @Language.Substructure L M (e.toLHom.reduct M)}
    (hB : @Substructure.FG L M (e.toLHom.reduct M) B) :
    (expandSubstructure e B).FG := by
  let : L.Structure M := e.toLHom.reduct M
  obtain ⟨s, hs⟩ := hB
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [Substructure.closure_le]
    intro x hx
    change x ∈ (B : Set M)
    rw [← hs]
    exact Substructure.subset_closure hx
  · intro x hx
    let A : Language.Substructure L M := reductSubstructure e (Substructure.closure L' (s : Set M))
    have hBA : B ≤ A := by
      rw [← hs, Substructure.closure_le]
      intro y hy
      exact Substructure.subset_closure hy
    exact hBA hx

private abbrev reductPartialEquiv (e : L ≃ᴸ L') {M : Type w} {N : Type w'}
    [L'.Structure M] [L'.Structure N] (f : M ≃ₚ[L'] N) :
    @Language.PartialEquiv L M N (e.toLHom.reduct M) (e.toLHom.reduct N) :=
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  { dom := reductSubstructure e f.dom
    cod := reductSubstructure e f.cod
    toEquiv :=
      { toFun := fun x ↦ ⟨(f.toEquiv x).1, (f.toEquiv x).2⟩
        invFun := fun y ↦ ⟨(f.toEquiv.symm y).1, (f.toEquiv.symm y).2⟩
        left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (f.toEquiv.left_inv x))
        right_inv := fun y ↦ Subtype.ext (congrArg Subtype.val (f.toEquiv.right_inv y))
        map_fun' := fun fn x ↦ Subtype.ext (congrArg Subtype.val
          (f.toEquiv.map_fun' (e.toLHom.onFunction fn) x))
        map_rel' := fun r x ↦ f.toEquiv.map_rel' (e.toLHom.onRelation r) x } }

private abbrev expandPartialEquiv (e : L ≃ᴸ L') {M : Type w} {N : Type w'}
    [L'.Structure M] [L'.Structure N]
    (g : @Language.PartialEquiv L M N (e.toLHom.reduct M) (e.toLHom.reduct N)) :
    M ≃ₚ[L'] N :=
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  { dom := expandSubstructure e g.dom
    cod := expandSubstructure e g.cod
    toEquiv :=
      { toFun := fun x ↦ ⟨(g.toEquiv x).1, (g.toEquiv x).2⟩
        invFun := fun y ↦ ⟨(g.toEquiv.symm y).1, (g.toEquiv.symm y).2⟩
        left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (g.toEquiv.left_inv x))
        right_inv := fun y ↦ Subtype.ext (congrArg Subtype.val (g.toEquiv.right_inv y))
        map_fun' := fun fn x ↦ by
          have h1 : @Structure.funMap L M (e.toLHom.reduct M) _ (e.invLHom.onFunction fn)
              (fun i ↦ (x i).1) = Structure.funMap fn (fun i ↦ (x i).1) := by
            change Structure.funMap ((e.toLHom.comp e.invLHom).onFunction fn) _ = _
            rw [e.right_inv]
            rfl
          have h2 : @Structure.funMap L N (e.toLHom.reduct N) _ (e.invLHom.onFunction fn)
              (fun i ↦ (g.toEquiv (x i)).1) =
              Structure.funMap fn (fun i ↦ (g.toEquiv (x i)).1) := by
            change Structure.funMap ((e.toLHom.comp e.invLHom).onFunction fn) _ = _
            rw [e.right_inv]
            rfl
          have hmap : ((g.toEquiv (@Structure.funMap L g.dom _ _
              (e.invLHom.onFunction fn) x) : g.cod) : N) =
              ((@Structure.funMap L g.cod _ _ (e.invLHom.onFunction fn)
                (fun i ↦ g.toEquiv (x i)) : g.cod) : N) :=
            congrArg Subtype.val (g.toEquiv.map_fun' (e.invLHom.onFunction fn) x)
          have hcod := g.cod.subtype.map_fun (e.invLHom.onFunction fn) (fun i ↦ g.toEquiv (x i))
          have hdom := g.dom.subtype.map_fun (e.invLHom.onFunction fn) x
          simp only [Substructure.subtype_apply, Function.comp_def] at hcod hdom
          rw [h2] at hcod
          rw [h1] at hdom
          have hlhs := (expandSubstructure e g.dom).subtype.map_fun fn x
          have hrhs := (expandSubstructure e g.cod).subtype.map_fun fn
            (fun i ↦ (⟨(g.toEquiv (x i)).1, (g.toEquiv (x i)).2⟩ : expandSubstructure e g.cod))
          simp only [Substructure.subtype_apply, Function.comp_def] at hlhs hrhs
          refine Subtype.ext ?_
          change (g.toEquiv ⟨(Structure.funMap fn x : expandSubstructure e g.dom).1, _⟩).1 =
            ((Structure.funMap fn (fun i ↦ (⟨(g.toEquiv (x i)).1,
              (g.toEquiv (x i)).2⟩ : expandSubstructure e g.cod)) :
              expandSubstructure e g.cod) : N)
          rw [hrhs, ← hcod, ← hmap]
          congr 2
          exact Subtype.ext (hlhs.trans hdom.symm)
        map_rel' := fun r x ↦ by
          have h1 : @Structure.RelMap L M (e.toLHom.reduct M) _ (e.invLHom.onRelation r)
              (fun i ↦ (x i).1) ↔ Structure.RelMap r (fun i ↦ (x i).1) := by
            change Structure.RelMap ((e.toLHom.comp e.invLHom).onRelation r) _ ↔ _
            rw [e.right_inv]
            rfl
          have h2 : @Structure.RelMap L N (e.toLHom.reduct N) _ (e.invLHom.onRelation r)
              (fun i ↦ (g.toEquiv (x i)).1) ↔
              Structure.RelMap r (fun i ↦ (g.toEquiv (x i)).1) := by
            change Structure.RelMap ((e.toLHom.comp e.invLHom).onRelation r) _ ↔ _
            rw [e.right_inv]
            rfl
          have hmap : @Structure.RelMap L g.cod _ _ (e.invLHom.onRelation r)
              (fun i ↦ g.toEquiv (x i)) ↔
              @Structure.RelMap L g.dom _ _ (e.invLHom.onRelation r) x :=
            g.toEquiv.map_rel' (e.invLHom.onRelation r) x
          have hcod := g.cod.subtype.map_rel (e.invLHom.onRelation r) (fun i ↦ g.toEquiv (x i))
          have hdom := g.dom.subtype.map_rel (e.invLHom.onRelation r) x
          simp only [Function.comp_def, Substructure.subtype_apply] at hcod hdom
          rw [← hcod, h2, ← hdom, h1] at hmap
          have hlhs := (expandSubstructure e g.cod).subtype.map_rel r
            (fun i ↦ (⟨(g.toEquiv (x i)).1, (g.toEquiv (x i)).2⟩ : expandSubstructure e g.cod))
          have hrhs := (expandSubstructure e g.dom).subtype.map_rel r x
          simp only [Function.comp_def, Substructure.subtype_apply] at hlhs hrhs
          exact hlhs.trans (hmap.trans hrhs.symm) } }

private theorem reductPartialEquiv_le_iff (e : L ≃ᴸ L') {M : Type w} {N : Type w'}
    [L'.Structure M] [L'.Structure N] (f₁ f₂ : M ≃ₚ[L'] N) :
    reductPartialEquiv e f₁ ≤ reductPartialEquiv e f₂ ↔ f₁ ≤ f₂ := by
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  rw [Language.PartialEquiv.le_def, Language.PartialEquiv.le_def]
  constructor
  · rintro ⟨hdom, heq⟩
    refine ⟨hdom, ?_⟩
    ext ⟨x, hx⟩
    exact DFunLike.congr_fun heq ⟨x, hx⟩
  · rintro ⟨hdom, heq⟩
    refine ⟨hdom, ?_⟩
    ext ⟨x, hx⟩
    exact DFunLike.congr_fun heq ⟨x, hx⟩

/-- **Potential isomorphism invariance**: along `e : L ≃ᴸ L'`, two `L'`-structures `M` and `N` are
potentially isomorphic iff their `e.toLHom.reduct` `L`-structures are potentially isomorphic. -/
theorem potentialIso_reduct_iff (e : L ≃ᴸ L') {M : Type w} {N : Type w'}
    [L'.Structure M] [L'.Structure N] :
    TauCeti.PotentialIso (L := L') M N ↔
      @TauCeti.PotentialIso L M N (e.toLHom.reduct M) (e.toLHom.reduct N) := by
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  rw [TauCeti.potentialIso_def, TauCeti.potentialIso_def]
  let toFG : L'.FGEquiv M N → Language.FGEquiv L M N :=
    fun f ↦ ⟨reductPartialEquiv e f.1, reductSubstructure_fg e f.2⟩
  let ofFG : Language.FGEquiv L M N → L'.FGEquiv M N :=
    fun g ↦ ⟨expandPartialEquiv e g.1, expandSubstructure_fg e g.2⟩
  constructor
  · rintro ⟨S, ⟨f₀, hf₀⟩, hforth, hback⟩
    refine ⟨toFG '' S, ⟨toFG f₀, f₀, hf₀, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩ m
      obtain ⟨g, hg, hm, hfg⟩ := hforth f hf m
      exact ⟨toFG g, ⟨g, hg, rfl⟩, hm,
        show reductPartialEquiv e f.1 ≤ reductPartialEquiv e g.1 from
          (reductPartialEquiv_le_iff e f.1 g.1).mpr hfg⟩
    · rintro _ ⟨f, hf, rfl⟩ n
      obtain ⟨g, hg, hn, hfg⟩ := hback f hf n
      exact ⟨toFG g, ⟨g, hg, rfl⟩, hn,
        show reductPartialEquiv e f.1 ≤ reductPartialEquiv e g.1 from
          (reductPartialEquiv_le_iff e f.1 g.1).mpr hfg⟩
  · rintro ⟨T, ⟨g₀, hg₀⟩, hforth, hback⟩
    refine ⟨ofFG '' T, ⟨ofFG g₀, g₀, hg₀, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩ m
      obtain ⟨g', hg', hm, hgg'⟩ := hforth g hg m
      exact ⟨ofFG g', ⟨g', hg', rfl⟩, hm,
        show expandPartialEquiv e g.1 ≤ expandPartialEquiv e g'.1 from
          (reductPartialEquiv_le_iff e _ _).mp hgg'⟩
    · rintro _ ⟨g, hg, rfl⟩ n
      obtain ⟨g', hg', hn, hgg'⟩ := hback g hg n
      exact ⟨ofFG g', ⟨g', hg', rfl⟩, hn,
        show expandPartialEquiv e g.1 ≤ expandPartialEquiv e g'.1 from
          (reductPartialEquiv_le_iff e _ _).mp hgg'⟩

/-- For countable `L'`-structures `M` and `N`, potential isomorphism of their `e.toLHom.reduct`
`L`-structures is equivalent to `Nonempty (M ≃[L'] N)`. -/
theorem reduct_countable_potentialIso_iff_iso (e : L ≃ᴸ L') {M : Type w} {N : Type w'}
    [L'.Structure M] [L'.Structure N] [Countable M] [Countable N] :
    @TauCeti.PotentialIso L M N (e.toLHom.reduct M) (e.toLHom.reduct N) ↔
      Nonempty (M ≃[L'] N) := by
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  rw [TauCeti.countable_potentialIso_iff_iso]
  exact (reductEquiv e).symm.nonempty_congr

/-- **Infinitary equivalence invariance at carrier `κ`**: along `e : L ≃ᴸ L'`, two `L'`-structures
`M` and `N` satisfy the same `L'_{∞ω}` sentences at carrier `κ` iff their `e.toLHom.reduct`
`L`-structures satisfy the same `L_{∞ω}` sentences at carrier `κ`. -/
theorem infEquivAt_reduct_iff (e : L ≃ᴸ L') (κ : Type uκ) {M : Type w} {N : Type w'}
    [L'.Structure M] [L'.Structure N] :
    TauCeti.InfEquivAt (L := L') κ M N ↔
      @TauCeti.InfEquivAt L κ M N (e.toLHom.reduct M) (e.toLHom.reduct N) := by
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  rw [TauCeti.infEquivAt_iff, TauCeti.infEquivAt_iff]
  constructor
  · intro h φ
    have hM := LHom.realize_sentenceInf_onBoundedFormulaInf e.toLHom (M := M) φ
    have hN := LHom.realize_sentenceInf_onBoundedFormulaInf e.toLHom (M := N) φ
    exact hM.symm.trans ((h (e.toLHom.onBoundedFormulaInf φ)).trans hN)
  · intro h ψ
    have hψ : e.toLHom.onBoundedFormulaInf (e.invLHom.onBoundedFormulaInf ψ) = ψ := by
      rw [← LHom.comp_onBoundedFormulaInf, e.right_inv, LHom.id_onBoundedFormulaInf]
    have hM := LHom.realize_sentenceInf_onBoundedFormulaInf e.toLHom (M := M)
      (e.invLHom.onBoundedFormulaInf ψ)
    have hN := LHom.realize_sentenceInf_onBoundedFormulaInf e.toLHom (M := N)
      (e.invLHom.onBoundedFormulaInf ψ)
    rw [hψ] at hM hN
    exact hM.trans ((h (e.invLHom.onBoundedFormulaInf ψ)).trans hN.symm)

/-- **Full infinitary equivalence invariance** along `e : L ≃ᴸ L'`. -/
theorem infEquivW_reduct_iff (e : L ≃ᴸ L') {M : Type w} {N : Type w'}
    [L'.Structure M] [L'.Structure N] :
    TauCeti.InfEquivW (L := L') M N ↔
      @TauCeti.InfEquivW L M N (e.toLHom.reduct M) (e.toLHom.reduct N) := by
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  rw [TauCeti.infEquivW_iff, TauCeti.infEquivW_iff]
  exact forall_congr' fun κ ↦ infEquivAt_reduct_iff e κ

/-- **Karp's theorem across `e : L ≃ᴸ L'` at a coded carrier**: for relational `L'` and
`cN : TauCeti.IndexCoding N κ`, potential isomorphism of `e.toLHom.reduct M` and
`e.toLHom.reduct N` over `L` is equivalent to `TauCeti.InfEquivAt (L := L') κ M N`. -/
theorem reduct_potentialIso_iff_infEquivAt (e : L ≃ᴸ L') [L'.IsRelational] {κ : Type uκ}
    {M : Type w} {N : Type w'} [L'.Structure M] [L'.Structure N]
    (cN : TauCeti.IndexCoding N κ) :
    @TauCeti.PotentialIso L M N (e.toLHom.reduct M) (e.toLHom.reduct N) ↔
      TauCeti.InfEquivAt (L := L') κ M N := by
  have : L.IsRelational := isRelational e
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  exact (TauCeti.karp_theorem_at cN).trans (infEquivAt_reduct_iff e κ).symm

/-- **Full Karp's theorem across `e : L ≃ᴸ L'`**: for relational `L'`, potential isomorphism of
`e.toLHom.reduct M` and `e.toLHom.reduct N` over `L` is equivalent to
`TauCeti.InfEquivW (L := L') M N`. -/
theorem reduct_potentialIso_iff_infEquivW (e : L ≃ᴸ L') [L'.IsRelational]
    {M : Type w} {N : Type w'} [L'.Structure M] [L'.Structure N] :
    @TauCeti.PotentialIso L M N (e.toLHom.reduct M) (e.toLHom.reduct N) ↔
      TauCeti.InfEquivW (L := L') M N := by
  have : L.IsRelational := isRelational e
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  exact TauCeti.karp_theorem.trans (infEquivW_reduct_iff e).symm

/-- **Countable `L_{ω₁ω}` isomorphism characterization across `e : L ≃ᴸ L'`**: for countable
`L'`-structures `M` and `N` over a relational language `L'`, `L_{ω₁ω}` sentence agreement of
`e.toLHom.reduct M` and `e.toLHom.reduct N` over `L` is equivalent to `Nonempty (M ≃[L'] N)`. -/
theorem reduct_countable_infEquivAt_nat_iff_iso (e : L ≃ᴸ L') [L'.IsRelational]
    {M : Type w} {N : Type w'} [L'.Structure M] [L'.Structure N] [Countable M] [Countable N] :
    @TauCeti.InfEquivAt L ℕ M N (e.toLHom.reduct M) (e.toLHom.reduct N) ↔
      Nonempty (M ≃[L'] N) := by
  have : L.IsRelational := isRelational e
  let : L.Structure M := e.toLHom.reduct M
  let : L.Structure N := e.toLHom.reduct N
  rw [@TauCeti.countable_infEquivAt_nat_iff_iso L M N
    (e.toLHom.reduct M) (e.toLHom.reduct N) (isRelational e) _ _]
  exact (reductEquiv e).symm.nonempty_congr

end BackAndForthInvariance

section Examples

example (α : Ordinal.{o}) :
    @TauCeti.BFEquiv Language.empty _ ℕ ℤ
      Language.emptyStructure Language.emptyStructure α 0
      (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → ℤ) ∧
    @TauCeti.InfEquivW Language.empty ℕ ℤ
      Language.emptyStructure Language.emptyStructure := by
  let : Language.empty.Structure ℕ := Language.emptyStructure
  let : Language.empty.Structure ℤ := Language.emptyStructure
  refine ⟨?_, ?_⟩
  · refine TauCeti.bfEquiv_empty_of_encard_compl_range_eq (fun i ↦ i.elim0) ?_ α
    have hN : (Set.range (Fin.elim0 : Fin 0 → ℕ))ᶜ.encard = ⊤ := by
      rw [Set.range_eq_empty, Set.compl_empty, Set.encard_univ, ENat.card_eq_top_of_infinite]
    have hZ : (Set.range (Fin.elim0 : Fin 0 → ℤ))ᶜ.encard = ⊤ := by
      rw [Set.range_eq_empty, Set.compl_empty, Set.encard_univ, ENat.card_eq_top_of_infinite]
    exact hN.trans hZ.symm
  · let f : ℕ ≃[Language.empty] ℤ :=
      { toEquiv := Equiv.intEquivNat.symm
        map_fun' := fun fn ↦ Empty.elim fn
        map_rel' := fun r ↦ Empty.elim r }
    rw [TauCeti.infEquivW_iff]
    exact fun κ ↦ f.potentialIso.infEquivAt κ

example :
    ¬ @TauCeti.BFEquiv Language.empty _ ℕ (Fin 1)
        Language.emptyStructure Language.emptyStructure (2 : Ordinal.{0}) 0
        (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → Fin 1) ∧
    ¬ @TauCeti.PotentialIso Language.empty ℕ (Fin 1)
        Language.emptyStructure Language.emptyStructure := by
  let : Language.empty.Structure ℕ := Language.emptyStructure
  let : Language.empty.Structure (Fin 1) := Language.emptyStructure
  have h2 : ¬ TauCeti.BFEquiv (L := Language.empty) ((2 : ℕ) : Ordinal.{0}) 0
      (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → Fin 1) := by
    rw [TauCeti.bfEquiv_empty_elim0_natCast_iff_le_card]
    simp
  refine ⟨h2, fun hpot ↦ h2 ?_⟩
  obtain ⟨S, hS⟩ := TauCeti.PotentialIso.exists_isTupleBFSystem hpot
  exact hS.bfEquiv 2 hS.empty_mem

end Examples

end PaperLib.FirstOrder.Language.LEquiv
