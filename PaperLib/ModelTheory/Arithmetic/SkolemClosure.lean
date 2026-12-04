/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.AbstractLogic.Regular.Defs
public import PaperLib.ModelTheory.Arithmetic.EndExtension
public import PaperLib.ModelTheory.Arithmetic.GodelCoding
public import PaperLib.ModelTheory.TypeSpace.PrimeModel
public import PaperLib.ModelTheory.Stability.DefinableClosure

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import PaperLib.ModelTheory.Arithmetic.NonstandardModel
import PaperLib.ModelTheory.Decidability.EffectiveSyntax

/-!
# Definable Skolem Closure, Prime Models, and Superminimal Extensions in Arithmetic

This module develops definable closure under unary predicate expansions, pointwise definability
criteria for prime models (`PaperLib.FirstOrder.Language.Theory.IsPrimeModel` on
`L.completeTheory M`), superminimal elementary extensions over general first-order languages, and
the arithmetic Skolem closure theory of models of first-order Peano arithmetic
(`FirstOrder.Arithmetic.peanoTheory`). All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `FirstOrder.Language.ElementarySubstructure.IsSuperminimal`: superminimality predicate for an
  elementary substructure `S`, requiring `L.dcl M {b} = Set.univ` for every `b ∉ S`.
* `FirstOrder.Language.ElementaryEmbedding.IsSuperminimal`: superminimality predicate for an
  elementary embedding `f : M ↪ₑ[L] N`, defined as superminimality of its elementary range.
* `FirstOrder.Arithmetic.dclSubstructure`: the Skolem-closure elementary substructure of a model
  `M ⊨ peanoTheory` on carrier `Language.arithmetic.dcl M A`.

## Main results

* `FirstOrder.Language.dcl_subset_withUnaryPred`,
  `FirstOrder.Language.definable_withUnaryPred_iff_of_definable₁`,
  `FirstOrder.Language.definable₁_withUnaryPred_iff_of_definable₁`,
  `FirstOrder.Language.dcl_withUnaryPred_eq_of_definable₁`,
  `FirstOrder.Language.dcl_withUnaryPred_empty`, `FirstOrder.Language.dcl_withUnaryPred_univ`,
  `FirstOrder.Language.definable_withUnaryPred_compl_iff`,
  `FirstOrder.Language.dcl_withUnaryPred_compl`: invariance of `Set.Definable` and
  `FirstOrder.Language.dcl` under definable unary predicate expansions and complementation.
* `FirstOrder.Language.nonempty_elementaryEmbedding_of_dcl_empty_eq_univ`,
  `FirstOrder.Language.isPrimeModel_completeTheory_of_dcl_empty_eq_univ`,
  `FirstOrder.Language.isPrimeModel_completeTheory_iff_dcl_empty_eq_univ_of_meetsDefinable`,
  `FirstOrder.Language.ElementarySubstructure.IsSuperminimal.eq_or_eq_top`: pointwise
  `∅`-definability criteria for prime models of complete theories and maximality of superminimal
  elementary substructures.
* `FirstOrder.Arithmetic.zero_mem_dcl`, `FirstOrder.Arithmetic.standardEmbedding_mem_dcl`,
  `FirstOrder.Arithmetic.dcl_empty_eq_dcl_singleton_zero`,
  `FirstOrder.Arithmetic.dcl_withUnaryPred_empty_eq_dcl_withUnaryPred_singleton_zero`,
  `FirstOrder.Arithmetic.meetsDefinable_dcl`, `FirstOrder.Arithmetic.coe_dclSubstructure`,
  `FirstOrder.Arithmetic.mem_dclSubstructure_iff`: standard numerals in definable closure and
  Tarski–Vaught closure of `Language.arithmetic.dcl M A` in models of `peanoTheory`.
* `FirstOrder.Arithmetic.dcl_pair_eq`, `FirstOrder.Arithmetic.dcl_withUnaryPred_pair_eq`,
  `FirstOrder.Arithmetic.exists_singleton_dcl_eq_of_finset`,
  `FirstOrder.Arithmetic.countable_dcl_singleton`,
  `FirstOrder.Arithmetic.countable_dcl_of_countable`,
  `FirstOrder.Arithmetic.countable_of_dcl_singleton_eq_univ`,
  `FirstOrder.Arithmetic.countable_of_isSuperminimal_of_ne_top`,
  `FirstOrder.Arithmetic.countable_of_isSuperminimal_of_not_surjective`: finite parameter coding
  via Cantor pairing and countability of definable closures and ambient superminimal extensions.
* `FirstOrder.Arithmetic.isPrimeModel_iff_dcl_empty_eq_univ`,
  `FirstOrder.Arithmetic.isPrimeModel_iff_forall_elementarySubstructure_eq_top`,
  `FirstOrder.Arithmetic.isPrimeModel_nat`,
  `FirstOrder.Arithmetic.nonstandard_of_not_isPrimeModel`,
  `FirstOrder.Arithmetic.isProperEndExtension_standardEmbedding_of_not_isPrimeModel`,
  `FirstOrder.Arithmetic.exists_countable_nonPrime_model_peanoTheory`: characterizations of prime
  models of Peano arithmetic, primality of `ℕ`, nonstandardness of non-prime models, and existence
  of countable non-prime models of `peanoTheory`.

## References

* Richard W. Kaye, *Models of Peano Arithmetic*, Oxford Logic Guides, vol. 15, Oxford University
  Press, 1991, `doi:10.1093/oso/9780198532132.001.0001`.
* Wilfrid Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, vol. 42,
  Cambridge University Press, 1993, `doi:10.1017/cbo9780511551574`, `ISBN 978-0-521-30442-9`.
* C. C. Chang and H. J. Keisler, *Model Theory*, Studies in Logic and the Foundations of
  Mathematics, vol. 73, North-Holland, 1990, `ISBN 978-0-444-88054-3`.
* David Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, vol. 217,
  Springer, 2002, `ISBN 978-0-387-98960-0`.

## Tags

model theory, Peano arithmetic, definable closure, Skolem closure, prime model, superminimal
extension
-/

public section

open FirstOrder Set

namespace FirstOrder.Language

/-! ### 1. Unary Predicate Expansions and Definable Closure -/

section WithUnaryPred

universe u v w

private def unexpandTerm {L : Language.{u, v}} {α : Type*} :
    (withUnaryPred L).Term α → L.Term α
  | .var a => .var a
  | .func (Sum.inl f) ts => .func f fun i ↦ unexpandTerm (ts i)
  | .func (Sum.inr f) _ => f.elim

private lemma realize_unexpandTerm {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : Set M) {α : Type*} (v : α → M) (t : (withUnaryPred L).Term α) :
    (unexpandTerm t).realize v =
      @Term.realize (withUnaryPred L) M (withUnaryPredStructure M S) _ v t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rcases f with f | f
    · simp only [unexpandTerm, Term.realize_func]
      exact congrArg (Structure.funMap f) (funext ih)
    · exact f.elim

private def substUnaryFormula {L : Language.{u, v}} {α β : Type*} {k : ℕ}
    (θ : L.Formula (α ⊕ Fin 1)) (u : L.Term ((α ⊕ β) ⊕ Fin k)) :
    L.BoundedFormula (α ⊕ β) k :=
  BoundedFormula.relabel id
    (θ.subst (Sum.elim (fun a ↦ Term.var (Sum.inl (Sum.inl a))) fun _ ↦ u))

private lemma fin1_cons_eq_self {M : Type w} (v : Fin 1 → M) : ![v 0] = v :=
  funext fun i ↦ by simp [Subsingleton.elim i 0]

private lemma realize_substUnaryFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α β : Type*} {k : ℕ} (θ : L.Formula (α ⊕ Fin 1)) (u : L.Term ((α ⊕ β) ⊕ Fin k))
    (v : α ⊕ β → M) (xs : Fin k → M) :
    (substUnaryFormula θ u).Realize v xs ↔
      θ.Realize (Sum.elim (v ∘ Sum.inl) ![u.realize (Sum.elim v xs)]) := by
  simp only [substUnaryFormula, BoundedFormula.realize_relabel, Function.comp_id,
    Fin.castAdd_zero, BoundedFormula.realize_subst]
  have h0 : (xs : Fin (k + 0) → M) ∘ @Fin.natAdd 0 k = default := Subsingleton.elim _ _
  rw [h0, ← Formula.Realize]
  refine Eq.to_iff (congrArg θ.Realize (funext fun x ↦ ?_))
  rcases x with a | i
  · rfl
  · simp [Subsingleton.elim i 0]

private def unexpandBoundedFormula {L : Language.{u, v}} {α β : Type*}
    (θ : L.Formula (α ⊕ Fin 1)) :
    ∀ {k : ℕ}, (withUnaryPred L).BoundedFormula (α ⊕ β) k → L.BoundedFormula (α ⊕ β) k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (unexpandTerm t₁) (unexpandTerm t₂)
  | _, .rel (l := n) R ts =>
    match R with
    | Sum.inl R₀ => .rel R₀ fun i ↦ unexpandTerm (ts i)
    | Sum.inr r =>
      match n, r with
      | 1, PUnit.unit => substUnaryFormula θ (unexpandTerm (ts 0))
      | 0, r => r.elim
      | _ + 2, r => r.elim
  | _, .imp φ₁ φ₂ => (unexpandBoundedFormula θ φ₁).imp (unexpandBoundedFormula θ φ₂)
  | _, .all φ => (unexpandBoundedFormula θ φ).all

private lemma realize_unexpandBoundedFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A S : Set M} {β : Type*} {θ : L.Formula (A ⊕ Fin 1)}
    (hθ : ∀ y : M, y ∈ S ↔ θ.Realize (Sum.elim (↑) ![y])) :
    ∀ {k : ℕ} (φ : (withUnaryPred L).BoundedFormula (A ⊕ β) k) (w : β → M) (xs : Fin k → M),
      (unexpandBoundedFormula θ φ).Realize (Sum.elim (↑) w) xs ↔
        @BoundedFormula.Realize (withUnaryPred L) M (withUnaryPredStructure M S) _ _ φ
          (Sum.elim (↑) w) xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, w, xs => by
    simp only [unexpandBoundedFormula, BoundedFormula.Realize, realize_unexpandTerm S]
  | _, .rel (l := n) R ts, w, xs => by
    rcases R with R₀ | r
    · simp only [unexpandBoundedFormula, BoundedFormula.Realize,
        withUnaryPredStructure_relMap_inl, realize_unexpandTerm S]
    · match n, r with
      | 1, PUnit.unit =>
        simp only [unexpandBoundedFormula, realize_substUnaryFormula, Sum.elim_comp_inl, ← hθ,
          realize_unexpandTerm S]
        exact Iff.symm (withUnaryPredStructure_relMap_inr M S _)
      | 0, r => exact r.elim
      | _ + 2, r => exact r.elim
  | _, .imp φ₁ φ₂, w, xs => by
    simp only [unexpandBoundedFormula, BoundedFormula.Realize,
      realize_unexpandBoundedFormula hθ φ₁ w xs, realize_unexpandBoundedFormula hθ φ₂ w xs]
  | _, .all φ, w, xs =>
    forall_congr' fun a ↦ realize_unexpandBoundedFormula hθ φ w (Fin.snoc xs a)

private lemma definable₁_iff_exists_formula_sum_local {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {A D : Set M} :
    A.Definable₁ L D ↔
      ∃ φ : L.Formula (A ⊕ Fin 1), ∀ y : M, y ∈ D ↔ φ.Realize (Sum.elim (↑) ![y]) := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, fun y ↦ ?_⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, Set.ext fun v ↦ ?_⟩⟩
  · simpa only [Set.mem_ofPred, Matrix.cons_val_zero] using (congrArg (![y] ∈ ·) hφ).to_iff
  · simpa only [Set.mem_ofPred, fin1_cons_eq_self v] using hφ (v 0)

/-- Adjoining an arbitrary unary predicate `S : Set M` only enlarges definable closure. -/
theorem dcl_subset_withUnaryPred {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S A : Set M) :
    L.dcl M A ⊆ @Language.dcl (withUnaryPred L) M (withUnaryPredStructure M S) A :=
  @LHom.dcl_subset L (withUnaryPred L) M _ (withUnaryPredStructure M S)
    (lhomWithUnaryPred L) (instIsExpansionOnWithUnaryPredStructure M S) A

/-- If `S : Set M` is `A`-definable in `M`, then `A`-definability in the unary predicate expansion
`(M, S)` coincides with `A`-definability in `M` for sets of arbitrary tuples `β → M`. -/
theorem definable_withUnaryPred_iff_of_definable₁ {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {A S : Set M} (hS : A.Definable₁ L S) {β : Type*} (D : Set (β → M)) :
    @Set.Definable M A (withUnaryPred L) (withUnaryPredStructure M S) β D ↔
      A.Definable L D := by
  obtain ⟨θ, hθ⟩ := definable₁_iff_exists_formula_sum_local.mp hS
  rw [@Set.definable_iff_exists_formula_sum M A (withUnaryPred L) (withUnaryPredStructure M S),
    Set.definable_iff_exists_formula_sum]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨unexpandBoundedFormula θ φ, ?_⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨(lhomWithUnaryPred L).onFormula ψ, ?_⟩⟩
  · rw [hφ]; ext w; exact (realize_unexpandBoundedFormula hθ φ w default).symm
  · rw [hψ]; ext w
    let _ : (withUnaryPred L).Structure M := withUnaryPredStructure M S
    let _ : (lhomWithUnaryPred L).IsExpansionOn M := instIsExpansionOnWithUnaryPredStructure M S
    exact ((lhomWithUnaryPred L).realize_onFormula ψ).symm

/-- Unary specialization of `definable_withUnaryPred_iff_of_definable₁`. -/
theorem definable₁_withUnaryPred_iff_of_definable₁ {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {A S : Set M} (hS : A.Definable₁ L S) (D : Set M) :
    @Set.Definable₁ M A (withUnaryPred L) (withUnaryPredStructure M S) D ↔
      A.Definable₁ L D :=
  definable_withUnaryPred_iff_of_definable₁ hS _

/-- Adjoining an `A`-definable unary predicate `S` leaves `dcl M A` unchanged. -/
theorem dcl_withUnaryPred_eq_of_definable₁ {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {A S : Set M} (hS : A.Definable₁ L S) :
    @Language.dcl (withUnaryPred L) M (withUnaryPredStructure M S) A = L.dcl M A :=
  Set.ext fun x ↦ definable₁_withUnaryPred_iff_of_definable₁ hS {x}

/-- Adjoining the empty unary predicate leaves `dcl M A` unchanged. -/
@[simp] theorem dcl_withUnaryPred_empty {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (A : Set M) :
    @Language.dcl (withUnaryPred L) M (withUnaryPredStructure M ∅) A = L.dcl M A :=
  dcl_withUnaryPred_eq_of_definable₁ Set.definable_empty

/-- Adjoining the universal unary predicate leaves `dcl M A` unchanged. -/
@[simp] theorem dcl_withUnaryPred_univ {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (A : Set M) :
    @Language.dcl (withUnaryPred L) M (withUnaryPredStructure M Set.univ) A = L.dcl M A :=
  dcl_withUnaryPred_eq_of_definable₁ Set.definable_univ

private def negUnaryPredBF {L : Language.{u, v}} {α : Type*} :
    ∀ {k : ℕ}, (withUnaryPred L).BoundedFormula α k → (withUnaryPred L).BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel (l := n) R ts =>
    match R with
    | Sum.inl R₀ => .rel (Sum.inl R₀) ts
    | Sum.inr r =>
      match n, r with
      | 1, PUnit.unit => (BoundedFormula.rel (withUnaryPredSymbol L) ts).not
      | 0, r => r.elim
      | _ + 2, r => r.elim
  | _, .imp φ₁ φ₂ => (negUnaryPredBF φ₁).imp (negUnaryPredBF φ₂)
  | _, .all φ => (negUnaryPredBF φ).all

private lemma realize_unexpandTerm_withUnaryPred {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (S₁ S₂ : Set M) {α : Type*} (v : α → M) (t : (withUnaryPred L).Term α) :
    @Term.realize (withUnaryPred L) M (withUnaryPredStructure M S₁) _ v t =
      @Term.realize (withUnaryPred L) M (withUnaryPredStructure M S₂) _ v t :=
  (realize_unexpandTerm S₁ v t).symm.trans (realize_unexpandTerm S₂ v t)

private lemma realize_negUnaryPredBF {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : Set M) {α : Type*} :
    ∀ {k : ℕ} (φ : (withUnaryPred L).BoundedFormula α k) (v : α → M) (xs : Fin k → M),
      @BoundedFormula.Realize (withUnaryPred L) M (withUnaryPredStructure M S) _ _
        (negUnaryPredBF φ) v xs ↔
        @BoundedFormula.Realize (withUnaryPred L) M (withUnaryPredStructure M Sᶜ) _ _ φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    simp only [negUnaryPredBF, BoundedFormula.Realize,
      realize_unexpandTerm_withUnaryPred S Sᶜ (Sum.elim v xs)]
  | _, .rel (l := n) R ts, v, xs => by
    rcases R with R₀ | r
    · simp only [negUnaryPredBF, BoundedFormula.Realize, withUnaryPredStructure_relMap_inl,
        realize_unexpandTerm_withUnaryPred S Sᶜ (Sum.elim v xs)]
    · match n, r with
      | 1, PUnit.unit =>
        simp only [negUnaryPredBF, BoundedFormula.realize_not, BoundedFormula.Realize,
          withUnaryPredStructure_relMap_inr, Set.mem_compl_iff,
          realize_unexpandTerm_withUnaryPred S Sᶜ (Sum.elim v xs)]
      | 0, r => exact r.elim
      | _ + 2, r => exact r.elim
  | _, .imp φ₁ φ₂, v, xs => by
    simp only [negUnaryPredBF, BoundedFormula.Realize,
      realize_negUnaryPredBF S φ₁ v xs, realize_negUnaryPredBF S φ₂ v xs]
  | _, .all φ, v, xs =>
    forall_congr' fun a ↦ realize_negUnaryPredBF S φ v (Fin.snoc xs a)

/-- `A`-definability in `(M, Sᶜ)` coincides with `A`-definability in `(M, S)`. -/
theorem definable_withUnaryPred_compl_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S A : Set M) {β : Type*} (D : Set (β → M)) :
    @Set.Definable M A (withUnaryPred L) (withUnaryPredStructure M Sᶜ) β D ↔
      @Set.Definable M A (withUnaryPred L) (withUnaryPredStructure M S) β D := by
  have aux : ∀ T : Set M,
      @Set.Definable M A (withUnaryPred L) (withUnaryPredStructure M Tᶜ) β D →
        @Set.Definable M A (withUnaryPred L) (withUnaryPredStructure M T) β D := by
    intro T hD
    rw [@Set.definable_iff_exists_formula_sum M A (withUnaryPred L)
      (withUnaryPredStructure M Tᶜ)] at hD
    rw [@Set.definable_iff_exists_formula_sum M A (withUnaryPred L)
      (withUnaryPredStructure M T)]
    obtain ⟨φ, rfl⟩ := hD
    exact ⟨negUnaryPredBF φ, Set.ext fun w ↦ (realize_negUnaryPredBF T φ _ default).symm⟩
  refine ⟨aux S, fun h ↦ ?_⟩
  rw [← compl_compl S] at h
  exact aux Sᶜ h

/-- Definable closure in `(M, Sᶜ)` coincides with definable closure in `(M, S)`. -/
@[simp] theorem dcl_withUnaryPred_compl {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S A : Set M) :
    @Language.dcl (withUnaryPred L) M (withUnaryPredStructure M Sᶜ) A =
      @Language.dcl (withUnaryPred L) M (withUnaryPredStructure M S) A :=
  Set.ext fun _ ↦ definable_withUnaryPred_compl_iff S A _

end WithUnaryPred

/-! ### 2. Prime Models and Superminimal Elementary Extensions -/

section PrimeAndSuperminimal

universe u v w w'

private noncomputable def uniqueRealizerSentence {L : Language.{u, v}}
    (ψ : L.Formula (Fin 1)) : L.Sentence :=
  Formula.iExs (Fin 1)
    ((ψ.relabel Sum.inr) ⊓
      Formula.iAlls (Fin 1)
        ((ψ.relabel fun _ ↦ Sum.inr 0).imp
          ((Term.var (Sum.inr 0)).equal (Term.var (Sum.inl (Sum.inr 0))))))

private lemma realize_uniqueRealizerSentence {L : Language.{u, v}} {K : Type*} [L.Structure K]
    (ψ : L.Formula (Fin 1)) :
    K ⊨ uniqueRealizerSentence ψ ↔
      ∃ y : K, ψ.Realize ![y] ∧ ∀ z : K, ψ.Realize ![z] → z = y := by
  simp only [Sentence.Realize, uniqueRealizerSentence, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_equal, Formula.realize_relabel,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  refine ⟨fun ⟨u, hu, hall⟩ ↦ ⟨u 0, ?_, fun z hz ↦ ?_⟩,
    fun ⟨y, hy, hall⟩ ↦ ⟨![y], ?_, fun w hw ↦ ?_⟩⟩
  · convert hu using 1; ext i; simp [Subsingleton.elim i 0]
  · refine hall ![z] ?_; convert hz using 1; ext i; simp [Subsingleton.elim i 0]
  · convert hy using 1; ext i; simp [Subsingleton.elim i 0]
  · refine hall (w 0) ?_; convert hw using 1; ext i; simp [Subsingleton.elim i 0]

private noncomputable def tupleUniqueSentence {L : Language.{u, v}} {n : ℕ}
    (θ : Fin n → L.Formula (Fin 1)) (φ : L.Formula (Fin n)) : L.Sentence :=
  Formula.iExs (Fin n)
    ((Formula.iInf fun i : Fin n ↦ (θ i).relabel fun _ ↦ Sum.inr i) ⊓ φ.relabel Sum.inr)

private lemma realize_tupleUniqueSentence {L : Language.{u, v}} {K : Type*} [L.Structure K]
    {n : ℕ} (θ : Fin n → L.Formula (Fin 1)) (φ : L.Formula (Fin n)) (w : Fin n → K)
    (hw_real : ∀ i, (θ i).Realize ![w i])
    (hw_uniq : ∀ i z, (θ i).Realize ![z] → z = w i) :
    K ⊨ tupleUniqueSentence θ φ ↔ φ.Realize w := by
  simp only [Sentence.Realize, tupleUniqueSentence, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iInf, Formula.realize_relabel, Sum.elim_comp_inr]
  refine ⟨fun ⟨u, hu, hφu⟩ ↦ ?_, fun hφw ↦ ⟨w, fun i ↦ ?_, hφw⟩⟩
  · have huw : u = w := funext fun i ↦ hw_uniq i (u i) (by
      convert hu i using 1; ext j; simp [Subsingleton.elim j 0])
    exact huw ▸ hφu
  · convert hw_real i using 1; ext j; simp [Subsingleton.elim j 0]

private lemma empty_definable₁_singleton_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {x : M} :
    (∅ : Set M).Definable₁ L {x} ↔
      ∃ ψ : L.Formula (Fin 1), ∀ y : M, ψ.Realize ![y] ↔ y = x := by
  rw [Set.Definable₁, Set.empty_definable_iff]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ, fun y ↦ ?_⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ, Set.ext fun v ↦ ?_⟩⟩
  · simpa only [Set.mem_ofPred, Set.mem_preimage, Set.mem_singleton_iff,
      Matrix.cons_val_zero] using (congrArg (![y] ∈ ·) hψ).symm.to_iff
  · simpa only [Set.mem_ofPred, Set.mem_preimage, Set.mem_singleton_iff,
      fin1_cons_eq_self v] using (hψ (v 0)).symm

/-- If every element of `M` is `∅`-definable (`L.dcl M ∅ = Set.univ`), then `M` embeds
elementarily into every elementarily equivalent structure `N : Type w'` in any universe `w'`. -/
theorem nonempty_elementaryEmbedding_of_dcl_empty_eq_univ {L : Language.{u, v}} {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] (hdcl : L.dcl M ∅ = Set.univ)
    (hMN : M ≅[L] N) : Nonempty (M ↪ₑ[L] N) := by
  classical
  have hdef : ∀ x : M, ∃ ψ : L.Formula (Fin 1), ∀ y : M, ψ.Realize ![y] ↔ y = x := fun x ↦
    empty_definable₁_singleton_iff.mp (mem_dcl_iff.mp (hdcl ▸ Set.mem_univ x))
  choose ψ hψ using hdef
  have huniqM : ∀ x : M, M ⊨ uniqueRealizerSentence (ψ x) := fun x ↦
    (realize_uniqueRealizerSentence (ψ x)).mpr
      ⟨x, (hψ x x).mpr rfl, fun _ hz ↦ (hψ x _).mp hz⟩
  have huniqN : ∀ x : M, ∃ y : N, (ψ x).Realize ![y] ∧ ∀ z : N, (ψ x).Realize ![z] → z = y :=
    fun x ↦ (realize_uniqueRealizerSentence (ψ x)).mp ((hMN.realize_sentence _).mp (huniqM x))
  choose f hf_real hf_uniq using huniqN
  refine ⟨{
    toFun := f
    map_formula' := fun {n} φ x ↦ ?_ }⟩
  have hMσ := realize_tupleUniqueSentence (fun i ↦ ψ (x i)) φ x
    (fun i ↦ (hψ (x i) (x i)).mpr rfl) fun i z hz ↦ (hψ (x i) z).mp hz
  have hNσ := realize_tupleUniqueSentence (fun i ↦ ψ (x i)) φ (f ∘ x)
    (fun i ↦ hf_real (x i)) fun i z hz ↦ hf_uniq (x i) z hz
  exact hNσ.symm.trans ((hMN.realize_sentence _).symm.trans hMσ)

/-- Every nonempty pointwise `∅`-definable structure (`L.dcl M ∅ = Set.univ`) is a prime model of
its complete theory `L.completeTheory M`. -/
theorem isPrimeModel_completeTheory_of_dcl_empty_eq_univ {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] (hdcl : L.dcl M ∅ = Set.univ) :
    PaperLib.FirstOrder.Language.Theory.IsPrimeModel (L.completeTheory M) M := by
  rw [PaperLib.FirstOrder.Language.Theory.isPrimeModel_iff]
  refine ⟨inferInstance, inferInstance, fun N _ _ hN ↦ ?_⟩
  let _ : N ⊨ L.completeTheory M := hN
  have hMN : M ≅[L] N := by
    rw [ElementarilyEquivalent, completeTheory, completeTheory]
    ext σ
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hM ↦ Theory.realize_sentence_of_mem (L.completeTheory M) hM, fun hNσ ↦ ?_⟩
    by_contra hnotM
    have hmem_not : σ.not ∈ L.completeTheory M := by
      change M ⊨ σ.not
      simpa [Sentence.Realize] using hnotM
    have hnotN : N ⊨ σ.not := Theory.realize_sentence_of_mem (L.completeTheory M) hmem_not
    have hnotN' : ¬ (N ⊨ σ) := by simpa [Sentence.Realize] using hnotN
    exact hnotN' hNσ
  exact nonempty_elementaryEmbedding_of_dcl_empty_eq_univ hdcl hMN

/-- Whenever `M` is nonempty and `L.dcl M ∅` satisfies the Tarski–Vaught test
`L.MeetsDefinable (L.dcl M ∅)`, `M` is a prime model of `L.completeTheory M` if and only if
`L.dcl M ∅ = Set.univ`. -/
theorem isPrimeModel_completeTheory_iff_dcl_empty_eq_univ_of_meetsDefinable {L : Language.{u, v}}
    {M : Type w} [L.Structure M] [Nonempty M] (hm : L.MeetsDefinable (L.dcl M ∅)) :
    PaperLib.FirstOrder.Language.Theory.IsPrimeModel (L.completeTheory M) M ↔
      L.dcl M ∅ = Set.univ := by
  refine ⟨fun hprime ↦ Set.eq_univ_iff_forall.mpr fun m ↦ ?_,
    isPrimeModel_completeTheory_of_dcl_empty_eq_univ⟩
  let S : L.ElementarySubstructure M := hm.toElementarySubstructure
  have : Nonempty ↥S := by
    obtain ⟨s, -, hs⟩ := hm Set.univ Set.univ_nonempty Set.definable_univ
    exact ⟨⟨s, Substructure.subset_closure hs⟩⟩
  have hS_mod : ↥S ⊨ L.completeTheory M :=
    (S.theory_model_iff (L.completeTheory M)).mpr inferInstance
  obtain ⟨f⟩ := PaperLib.FirstOrder.Language.Theory.IsPrimeModel.nonempty_elementaryEmbedding
    hprime ↥S hS_mod
  let g : M ↪ₑ[L] M := S.subtype.comp f
  have hS_coe : (S : Set M) = L.dcl M ∅ := hm.closure_eq_self
  have hgm : g m ∈ L.dcl M ∅ := hS_coe ▸ (f m).2
  obtain ⟨ψ, hψ⟩ := empty_definable₁_singleton_iff.mp (mem_dcl_iff.mp hgm)
  have hreal_gm : ψ.Realize (g ∘ ![m]) := by
    have hcomp : g ∘ ![m] = ![g m] := funext fun i ↦ by simp [Subsingleton.elim i 0]
    exact hcomp ▸ (hψ (g m)).mpr rfl
  have hm_eq : m = g m := (hψ m).mp ((g.map_formula ψ ![m]).mp hreal_gm)
  exact hm_eq ▸ hgm

/-- An elementary substructure `S : L.ElementarySubstructure M` is *superminimal* in `M` if every
element `b ∉ S` generates all of `M` under definable closure (`L.dcl M {b} = Set.univ`). -/
@[expose] def ElementarySubstructure.IsSuperminimal {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (S : L.ElementarySubstructure M) : Prop :=
  ∀ b : M, b ∉ S → L.dcl M {b} = Set.univ

/-- Definitional equation unfolding `ElementarySubstructure.IsSuperminimal`. -/
theorem ElementarySubstructure.isSuperminimal_def {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (S : L.ElementarySubstructure M) :
    S.IsSuperminimal = ∀ b : M, b ∉ S → L.dcl M {b} = Set.univ := by rfl

/-- Elementwise characterization of `ElementarySubstructure.IsSuperminimal`. -/
@[simp, grind =] theorem ElementarySubstructure.isSuperminimal_iff {L : Language.{u, v}}
    {M : Type w} [L.Structure M] {S : L.ElementarySubstructure M} :
    S.IsSuperminimal ↔ ∀ b : M, b ∉ S → L.dcl M {b} = Set.univ := by rfl

/-- A superminimal elementary substructure admits no strictly intermediate elementary
substructures: every `T ≥ S` satisfies `T = S` or `T = ⊤`. -/
theorem ElementarySubstructure.IsSuperminimal.eq_or_eq_top {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {S T : L.ElementarySubstructure M} (hS : S.IsSuperminimal) (hST : S ≤ T) :
    T = S ∨ T = ⊤ := by
  classical
  by_cases hsub : (T : Set M) ⊆ (S : Set M)
  · exact Or.inl (SetLike.ext' (Subset.antisymm hsub hST))
  · obtain ⟨b, hbT, hbS⟩ := Set.not_subset.mp hsub
    refine Or.inr (SetLike.ext' (Set.eq_univ_of_univ_subset ?_))
    calc
      (Set.univ : Set M) = L.dcl M {b} := (hS b hbS).symm
      _ ⊆ L.dcl M (T : Set M) := (L.dcl M).monotone (Set.singleton_subset_iff.mpr hbT)
      _ = (T : Set M) := T.dcl_eq

/-- An elementary embedding `f : M ↪ₑ[L] N` is *superminimal* if its elementary range `f.range`
is superminimal in `N`. -/
@[expose] def ElementaryEmbedding.IsSuperminimal {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) : Prop :=
  f.range.IsSuperminimal

/-- Definitional equation unfolding `ElementaryEmbedding.IsSuperminimal`. -/
theorem ElementaryEmbedding.isSuperminimal_def {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) :
    f.IsSuperminimal = f.range.IsSuperminimal := by rfl

/-- Elementwise characterization of `ElementaryEmbedding.IsSuperminimal`. -/
@[simp, grind =] theorem ElementaryEmbedding.isSuperminimal_iff {L : Language.{u, v}} {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] {f : M ↪ₑ[L] N} :
    f.IsSuperminimal ↔ ∀ b : N, b ∉ Set.range f → L.dcl N {b} = Set.univ := by
  rw [ElementaryEmbedding.isSuperminimal_def, ElementarySubstructure.isSuperminimal_iff]
  rfl

end PrimeAndSuperminimal

end FirstOrder.Language

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-! ### 3. Standard Numerals and Arithmetic Skolem Closure (`dclSubstructure`) -/

section ArithmeticSkolemClosure

universe w

/-- The zero constant of `Language.arithmetic` lies in `Language.arithmetic.dcl M A` for every
`Language.arithmetic.Structure M` and parameter set `A : Set M`. -/
theorem zero_mem_dcl {M : Type w} [Language.arithmetic.Structure M] (A : Set M) :
    @Zero.zero M (zeroOfStructure M) ∈ Language.arithmetic.dcl M A := by
  refine Substructure.closure_subset_dcl A ?_
  rw [Substructure.coe_closure_eq_range_term_realize]
  refine ⟨0, ?_⟩
  simp only [zero_def, Constants.term, Term.realize_func]
  exact congrArg (funMap zeroFunc) (Subsingleton.elim _ _)

/-- Every standard numeral `standardEmbedding M n` lies in `Language.arithmetic.dcl M A`. -/
theorem standardEmbedding_mem_dcl {M : Type w} [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] (A : Set M) (n : ℕ) :
    standardEmbedding M n ∈ Language.arithmetic.dcl M A := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  refine Substructure.closure_subset_dcl A ?_
  rw [Substructure.coe_closure_eq_range_term_realize, standardEmbedding_apply]
  exact ⟨(n : Language.arithmetic.Term A), realize_natCast n Subtype.val⟩

/-- In any `Language.arithmetic`-structure, `dcl M ∅` coincides with `dcl M {0}`. -/
theorem dcl_empty_eq_dcl_singleton_zero (M : Type w) [Language.arithmetic.Structure M] :
    Language.arithmetic.dcl M ∅ =
      Language.arithmetic.dcl M {@Zero.zero M (zeroOfStructure M)} := by
  refine Subset.antisymm
    ((Language.arithmetic.dcl M).monotone (Set.empty_subset _)) ?_
  calc
    Language.arithmetic.dcl M {@Zero.zero M (zeroOfStructure M)}
      ⊆ Language.arithmetic.dcl M (Language.arithmetic.dcl M ∅) :=
        (Language.arithmetic.dcl M).monotone (Set.singleton_subset_iff.mpr (zero_mem_dcl ∅))
    _ = Language.arithmetic.dcl M ∅ := (Language.arithmetic.dcl M).idempotent ∅

/-- In any unary predicate expansion `(M, X)` of a `Language.arithmetic`-structure, `dcl` over `∅`
coincides with `dcl` over `{0}`. -/
theorem dcl_withUnaryPred_empty_eq_dcl_withUnaryPred_singleton_zero (M : Type w)
    [Language.arithmetic.Structure M] (X : Set M) :
    @Language.dcl (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M X) ∅ =
      @Language.dcl (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M X) {@Zero.zero M (zeroOfStructure M)} := by
  let C := @Language.dcl (Language.withUnaryPred Language.arithmetic) M
    (Language.withUnaryPredStructure M X)
  have h0 : @Zero.zero M (zeroOfStructure M) ∈ C ∅ :=
    dcl_subset_withUnaryPred X ∅ (zero_mem_dcl ∅)
  exact Subset.antisymm (C.monotone (Set.empty_subset _))
    ((C.monotone (Set.singleton_subset_iff.mpr h0)).trans (C.idempotent ∅).subset)

private lemma mem_dcl_of_formula_arith {M : Type w} [Language.arithmetic.Structure M]
    {A : Set M} {z : M} (φ : Language.arithmetic.Formula (A ⊕ Fin 1))
    (hφ : ∀ y : M, φ.Realize (Sum.elim (↑) ![y]) ↔ y = z) :
    z ∈ Language.arithmetic.dcl M A := by
  rw [mem_dcl_iff]
  change A.Definable Language.arithmetic _
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨φ, Set.ext fun v ↦ ?_⟩
  have hv : ![v 0] = v := funext fun i ↦ by simp [Subsingleton.elim i 0]
  simpa only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred, hv] using (hφ (v 0)).symm

/-- **Arithmetic Tarski–Vaught Closure of `dcl`**: in any model `M ⊨ peanoTheory`, the definable
closure `Language.arithmetic.dcl M A` meets every nonempty
`(Language.arithmetic.dcl M A)`-definable subset of `M` (via its least element). -/
theorem meetsDefinable_dcl (M : Type w) [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    (A : Set M) : Language.arithmetic.MeetsDefinable (Language.arithmetic.dcl M A) := by
  intro D hne hD
  let B : Set M := Language.arithmetic.dcl M A
  let lin : LinearOrder M := linearOrderOfPaMinus M
  obtain ⟨m, hmD, hm_le⟩ := definable₁_exists_least_of_structure hD hne
  have hdef_B : ∃ φ : Language.arithmetic.Formula (B ⊕ Fin 1),
      ∀ y : M, y ∈ D ↔ φ.Realize (Sum.elim (↑) ![y]) := by
    change B.Definable Language.arithmetic _ at hD
    rw [Set.definable_iff_exists_formula_sum] at hD
    obtain ⟨φ, hφ⟩ := hD
    exact ⟨φ, fun y ↦ by
      simpa only [Set.mem_ofPred, Matrix.cons_val_zero] using (congrArg (![y] ∈ ·) hφ).to_iff⟩
  obtain ⟨φ, hφ⟩ := hdef_B
  let ψ : Language.arithmetic.Formula (B ⊕ Fin 1) :=
    φ ⊓ Formula.iAlls (Fin 1)
      ((φ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) fun _ ↦ Sum.inr 0)).imp
        (BoundedFormula.rel (leSymb : Language.arithmetic.Relations 2)
          ![Term.var (Sum.inl (Sum.inl (Sum.inr 0))), Term.var (Sum.inl (Sum.inr 0))]))
  have hm_dcl : m ∈ Language.arithmetic.dcl M B := by
    refine mem_dcl_of_formula_arith ψ fun y ↦ ?_
    simp only [ψ, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_relabel]
    rw [← hφ y]
    refine ⟨fun ⟨hyD, hall⟩ ↦ ?_, fun hy ↦ ?_⟩
    · refine @le_antisymm M lin.toPartialOrder y m ?_ (hm_le y hyD)
      have hrel := hall ![m] (by
        convert (hφ m).mp hmD using 1
        ext x; rcases x with b | i
        · rfl
        · simp [Subsingleton.elim i 0])
      change RelMap (leSymb : Language.arithmetic.Relations 2) _ at hrel
      rw [leOfStructure_le_iff]
      convert hrel using 1
      ext j; fin_cases j <;> rfl
    · subst hy
      refine ⟨hmD, fun u hu ↦ ?_⟩
      have huD : u 0 ∈ D := (hφ (u 0)).mpr (by
        convert hu using 1
        ext x; rcases x with b | i
        · rfl
        · simp [Subsingleton.elim i 0])
      have hle := hm_le (u 0) huD
      rw [leOfStructure_le_iff] at hle
      change RelMap (leSymb : Language.arithmetic.Relations 2) _
      convert hle using 1
      ext j; fin_cases j <;> rfl
  rw [(Language.arithmetic.dcl M).idempotent A] at hm_dcl
  exact ⟨m, hmD, hm_dcl⟩

/-- The *Skolem closure* `dclSubstructure M A` of `A : Set M` in a model `M ⊨ peanoTheory`,
bundled as an elementary substructure of `M`. -/
@[expose] noncomputable def dclSubstructure (M : Type w) [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory] (A : Set M) : Language.arithmetic.ElementarySubstructure M :=
  (meetsDefinable_dcl M A).toElementarySubstructure

/-- Definitional equation unfolding `FirstOrder.Arithmetic.dclSubstructure`. -/
theorem dclSubstructure_def (M : Type w) [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    (A : Set M) :
    dclSubstructure M A = (meetsDefinable_dcl M A).toElementarySubstructure := by rfl

/-- The carrier set of `dclSubstructure M A` is `Language.arithmetic.dcl M A`. -/
@[simp, grind =] theorem coe_dclSubstructure (M : Type w) [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory] (A : Set M) :
    (dclSubstructure M A : Set M) = Language.arithmetic.dcl M A :=
  (meetsDefinable_dcl M A).closure_eq_self

/-- Membership in `dclSubstructure M A` is membership in `Language.arithmetic.dcl M A`. -/
@[simp, grind =] theorem mem_dclSubstructure_iff {M : Type w} [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory] {A : Set M} {x : M} :
    x ∈ dclSubstructure M A ↔ x ∈ Language.arithmetic.dcl M A := by
  rw [← SetLike.mem_coe, coe_dclSubstructure]

end ArithmeticSkolemClosure

/-! ### 4. Finite Parameter Coding and Countability of Arithmetic Definable Closures -/

section ParameterCodingAndCountability

universe w

private def substPairFormula {α : Type*} {k : ℕ}
    (t₁ t₂ t₃ : Language.arithmetic.Term (α ⊕ Fin k)) :
    Language.arithmetic.BoundedFormula α k :=
  (BoundedFormula.relabel (Empty.elim : Empty → α ⊕ Fin 0) pairFormula).substBound ![t₁, t₂, t₃]

private lemma realize_substPairFormula {M : Type w} [Language.arithmetic.Structure M]
    {α : Type*} {k : ℕ} (t₁ t₂ t₃ : Language.arithmetic.Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) :
    (substPairFormula t₁ t₂ t₃).Realize v xs ↔
      pairFormula.Realize Empty.elim
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs),
          t₃.realize (Sum.elim v xs)] := by
  simp only [substPairFormula, BoundedFormula.realize_substBound, BoundedFormula.realize_relabel]
  refine Eq.to_iff ?_
  congr 1
  · exact Subsingleton.elim _ _
  · ext i; fin_cases i <;> rfl

private lemma pair_mem_dcl_pair {M : Type w} [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    {a b p : M} (hp : pairFormula.Realize Empty.elim ![a, b, p]) :
    p ∈ Language.arithmetic.dcl M {a, b} := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  have huniq := existsUnique_pairFormula_of_models_peanoTheory a b
  let A : Set M := {a, b}
  let φ : Language.arithmetic.Formula (A ⊕ Fin 1) :=
    substPairFormula
      (Term.var (Sum.inl (Sum.inl ⟨a, Set.mem_insert a {b}⟩)))
      (Term.var (Sum.inl (Sum.inl ⟨b, Set.mem_insert_of_mem a rfl⟩)))
      (Term.var (Sum.inl (Sum.inr 0)))
  refine mem_dcl_of_formula_arith φ fun y ↦ ?_
  rw [Formula.Realize, realize_substPairFormula]
  exact ⟨fun hy ↦ huniq.unique hy hp, fun hy ↦ hy ▸ hp⟩

private lemma coord_mem_dcl_pair {M : Type w} [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    {a b p : M} (hp : pairFormula.Realize Empty.elim ![a, b, p]) :
    a ∈ Language.arithmetic.dcl M {p} ∧ b ∈ Language.arithmetic.dcl M {p} := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  have huniq := existsUnique_unpair_of_models_peanoTheory p
  have hp_le := pairFormula_le_of_models_peanoTheory hp
  have heq_ab : ∀ x y : M, pairFormula.Realize Empty.elim ![x, y, p] ↔ x = a ∧ y = b := by
    intro x y
    refine ⟨fun hxy ↦ ?_, fun ⟨rfl, rfl⟩ ↦ hp⟩
    have hle := pairFormula_le_of_models_peanoTheory hxy
    have hprod := huniq.unique (y₁ := (x, y)) (y₂ := (a, b))
      ⟨hxy, hle.1, hle.2⟩ ⟨hp, hp_le.1, hp_le.2⟩
    exact ⟨congrArg Prod.fst hprod, congrArg Prod.snd hprod⟩
  let P : Set M := {p}
  let tp : Language.arithmetic.Term ((P ⊕ Fin 1) ⊕ Fin 1) :=
    Term.var (Sum.inl (Sum.inl ⟨p, rfl⟩))
  let tx : Language.arithmetic.Term ((P ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr 0))
  let ty : Language.arithmetic.Term ((P ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inr 0)
  constructor
  · refine mem_dcl_of_formula_arith (substPairFormula tx ty tp).ex fun x ↦ ?_
    simp only [Formula.Realize, BoundedFormula.realize_ex, realize_substPairFormula, tx, ty, tp,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, heq_ab]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨b, hx, rfl⟩⟩
  · refine mem_dcl_of_formula_arith (substPairFormula ty tx tp).ex fun y ↦ ?_
    simp only [Formula.Realize, BoundedFormula.realize_ex, realize_substPairFormula, tx, ty, tp,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, heq_ab]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨a, rfl, hy⟩⟩

private lemma closure_eq_of_dcl_mutually_mem {M : Type w} [Language.arithmetic.Structure M]
    (C : ClosureOperator (Set M)) (hsub : ∀ S : Set M, Language.arithmetic.dcl M S ⊆ C S)
    {A B : Set M} (hAB : A ⊆ Language.arithmetic.dcl M B)
    (hBA : B ⊆ Language.arithmetic.dcl M A) : C A = C B :=
  Subset.antisymm
    ((C.monotone (hAB.trans (hsub B))).trans (C.idempotent B).subset)
    ((C.monotone (hBA.trans (hsub A))).trans (C.idempotent A).subset)

/-- Cantor pairing collapses two-element parameter sets `{a, b}` to `{p}` inside
`Language.arithmetic.dcl M`. -/
theorem dcl_pair_eq {M : Type w} [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    {a b p : M} (hp : pairFormula.Realize Empty.elim ![a, b, p]) :
    Language.arithmetic.dcl M {a, b} = Language.arithmetic.dcl M {p} := by
  obtain ⟨ha, hb⟩ := coord_mem_dcl_pair hp
  exact closure_eq_of_dcl_mutually_mem (Language.arithmetic.dcl M) (fun _ ↦ Subset.rfl)
    (Set.pair_subset ha hb) (Set.singleton_subset_iff.mpr (pair_mem_dcl_pair hp))

/-- Cantor pairing collapses two-element parameter sets `{a, b}` to `{p}` inside `(M, X)` for
every subset `X : Set M`. -/
theorem dcl_withUnaryPred_pair_eq {M : Type w} [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory] (X : Set M) {a b p : M}
    (hp : pairFormula.Realize Empty.elim ![a, b, p]) :
    @Language.dcl (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M X) {a, b} =
      @Language.dcl (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M X) {p} := by
  obtain ⟨ha, hb⟩ := coord_mem_dcl_pair hp
  exact closure_eq_of_dcl_mutually_mem
    (@Language.dcl (Language.withUnaryPred Language.arithmetic) M
      (Language.withUnaryPredStructure M X))
    (dcl_subset_withUnaryPred X)
    (Set.pair_subset ha hb) (Set.singleton_subset_iff.mpr (pair_mem_dcl_pair hp))

private lemma exists_mem_dcl_and_subset_of_finset {M : Type w} [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory] (s : Finset M) :
    ∃ c : M, c ∈ Language.arithmetic.dcl M (s : Set M) ∧
      (s : Set M) ⊆ Language.arithmetic.dcl M {c} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨@Zero.zero M (zeroOfStructure M),
      by simpa using zero_mem_dcl (M := M) ∅, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨c₀, hc₀_mem, hs_sub⟩ := ih
    have hcoe : ((insert a s : Finset M) : Set M) = insert a (s : Set M) := Finset.coe_insert a s
    let _ : CommSemiring M := commSemiringOfPaMinus M
    let _ : LinearOrder M := linearOrderOfPaMinus M
    let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
    obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory a c₀
    have hp_ab : p ∈ Language.arithmetic.dcl M {a, c₀} := pair_mem_dcl_pair hp
    obtain ⟨ha_p, hc₀_p⟩ := coord_mem_dcl_pair hp
    refine ⟨p, ?_, ?_⟩
    · rw [hcoe]
      have hab_sub : ({a, c₀} : Set M) ⊆ Language.arithmetic.dcl M (insert a (s : Set M)) :=
        Set.pair_subset
          ((Language.arithmetic.dcl M).le_closure _ (Set.mem_insert a _))
          ((Language.arithmetic.dcl M).monotone (Set.subset_insert a _) hc₀_mem)
      exact ((Language.arithmetic.dcl M).monotone hab_sub).trans
        ((Language.arithmetic.dcl M).idempotent _).subset hp_ab
    · rw [hcoe]
      refine Set.insert_subset ha_p (hs_sub.trans ?_)
      exact ((Language.arithmetic.dcl M).monotone (Set.singleton_subset_iff.mpr hc₀_p)).trans
        ((Language.arithmetic.dcl M).idempotent _).subset

/-- Every finite parameter set `s : Finset M` in a model `M ⊨ peanoTheory` is coded by a single
element `c : M` generating the exact same definable closure both in `Language.arithmetic` and in
every unary predicate expansion `(M, X)`. -/
theorem exists_singleton_dcl_eq_of_finset {M : Type w} [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory] (s : Finset M) :
    ∃ c : M,
      Language.arithmetic.dcl M (s : Set M) = Language.arithmetic.dcl M {c} ∧
      ∀ X : Set M,
        @Language.dcl (Language.withUnaryPred Language.arithmetic) M
            (Language.withUnaryPredStructure M X) (s : Set M) =
          @Language.dcl (Language.withUnaryPred Language.arithmetic) M
            (Language.withUnaryPredStructure M X) {c} := by
  obtain ⟨c, hc_mem, hs_sub⟩ := exists_mem_dcl_and_subset_of_finset s
  refine ⟨c,
    closure_eq_of_dcl_mutually_mem (Language.arithmetic.dcl M) (fun _ ↦ Subset.rfl)
      hs_sub (Set.singleton_subset_iff.mpr hc_mem),
    fun X ↦ closure_eq_of_dcl_mutually_mem
      (@Language.dcl (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M X))
      (dcl_subset_withUnaryPred X) hs_sub (Set.singleton_subset_iff.mpr hc_mem)⟩

/-- In any `Language.arithmetic`-structure, the definable closure of a singleton `{a}` is
countable. -/
theorem countable_dcl_singleton {M : Type w} [Language.arithmetic.Structure M] (a : M) :
    (Language.arithmetic.dcl M {a}).Countable := by
  classical
  have hdef : ∀ x : ↥(Language.arithmetic.dcl M {a}),
      ∃ ψ : Language.arithmetic.Formula (Unit ⊕ Fin 1),
        ∀ y : M, y = x.1 ↔ ψ.Realize (Sum.elim (fun _ ↦ a) ![y]) := by
    intro ⟨x, hx⟩
    rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum] at hx
    obtain ⟨φ, hφ⟩ := hx
    refine ⟨φ.relabel (Sum.map (fun _ ↦ ()) id), fun y ↦ ?_⟩
    have hy : y = x ↔ φ.Realize (Sum.elim (↑) ![y]) := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred,
        Matrix.cons_val_zero] using (congrArg (![y] ∈ ·) hφ).to_iff
    rw [hy, Formula.realize_relabel]
    refine Eq.to_iff (congrArg φ.Realize (funext fun z ↦ ?_))
    rcases z with ⟨z, hz⟩ | i
    · simp [Set.mem_singleton_iff.mp hz]
    · rfl
  choose f hf using hdef
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    apply Subtype.ext
    have h₁ : (f x₁).Realize (Sum.elim (fun _ ↦ a) ![x₁.1]) := (hf x₁ x₁.1).mp rfl
    rw [heq] at h₁
    exact (hf x₂ x₁.1).mpr h₁
  have : Countable ↥(Language.arithmetic.dcl M {a}) :=
    Function.Injective.countable
      ((encodeFormula_injective (L := Language.arithmetic) (α := Unit ⊕ Fin 1)).comp hf_inj)
  exact Set.countable_coe_iff.mp this

/-- In any model `M ⊨ peanoTheory`, the definable closure of a countable parameter set `A` is
countable. -/
theorem countable_dcl_of_countable {M : Type w} [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory] {A : Set M} (hA : A.Countable) :
    (Language.arithmetic.dcl M A).Countable := by
  classical
  have : Countable ↥A := hA.to_subtype
  let liftFinset : Finset ↥A → Finset M := fun s ↦ s.map ⟨Subtype.val, Subtype.val_injective⟩
  choose c hc _ using fun s : Finset ↥A ↦ exists_singleton_dcl_eq_of_finset (liftFinset s)
  have heq : Language.arithmetic.dcl M A =
      ⋃ s : Finset ↥A, Language.arithmetic.dcl M {c s} := by
    ext x
    simp only [Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨s, hxs⟩ ↦ ?_⟩
    · obtain ⟨A₀, hA₀, hx₀⟩ := mem_dcl_iff_exists_finset.mp hx
      let s : Finset ↥A := A₀.subtype (· ∈ A)
      have hs : liftFinset s = A₀ := by
        ext y
        simp only [liftFinset, s, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
          Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
        exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, hA₀ hy⟩⟩
      exact ⟨s, hc s ▸ hs ▸ hx₀⟩
    · have hsub : ((liftFinset s : Finset M) : Set M) ⊆ A := by
        intro y hy
        simp only [liftFinset, Finset.coe_map, Set.mem_image, Subtype.exists] at hy
        obtain ⟨_, hyA, _, rfl⟩ := hy
        exact hyA
      exact (Language.arithmetic.dcl M).monotone hsub ((hc s).symm ▸ hxs)
  rw [heq]
  exact Set.countable_iUnion fun s ↦ countable_dcl_singleton (c s)

/-- Any `Language.arithmetic`-structure generated as `dcl M {a}` over a single element is
countable. -/
theorem countable_of_dcl_singleton_eq_univ {M : Type w} [Language.arithmetic.Structure M]
    {a : M} (h : Language.arithmetic.dcl M {a} = Set.univ) : Countable M :=
  Set.countable_univ_iff.mp (h ▸ countable_dcl_singleton a)

/-- Every proper superminimal elementary substructure of a `Language.arithmetic`-structure has a
countable ambient model. -/
theorem countable_of_isSuperminimal_of_ne_top {M : Type w} [Language.arithmetic.Structure M]
    {S : Language.arithmetic.ElementarySubstructure M} (hS : S.IsSuperminimal) (hne : S ≠ ⊤) :
    Countable M := by
  have hnot_univ : (S : Set M) ≠ Set.univ := fun hu ↦ hne (SetLike.ext' hu)
  obtain ⟨b, hb⟩ := Set.ne_univ_iff_exists_notMem (S : Set M) |>.mp hnot_univ
  exact countable_of_dcl_singleton_eq_univ (hS b hb)

/-- Every non-surjective superminimal elementary embedding of `Language.arithmetic`-structures has
a countable codomain. -/
theorem countable_of_isSuperminimal_of_not_surjective {M N : Type*}
    [Language.arithmetic.Structure M] [Language.arithmetic.Structure N]
    {f : M ↪ₑ[Language.arithmetic] N} (hf : f.IsSuperminimal)
    (hns : ¬ Function.Surjective f) : Countable N := by
  refine countable_of_isSuperminimal_of_ne_top hf fun htop ↦ hns fun y ↦ ?_
  have hy : y ∈ (f.range : Set N) := htop ▸ Set.mem_univ y
  exact hy

end ParameterCodingAndCountability

/-! ### 5. Prime and Countable Non-Prime Models of Peano Arithmetic -/

section PrimeModelsOfPA

universe w

/-- A model `M ⊨ peanoTheory` is a prime model of its complete theory if and only if
`Language.arithmetic.dcl M ∅` is all of `M`. -/
theorem isPrimeModel_iff_dcl_empty_eq_univ (M : Type w) [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory] :
    PaperLib.FirstOrder.Language.Theory.IsPrimeModel (Language.arithmetic.completeTheory M) M ↔
      Language.arithmetic.dcl M ∅ = Set.univ := by
  have : Nonempty M := ⟨@Zero.zero M (zeroOfStructure M)⟩
  exact isPrimeModel_completeTheory_iff_dcl_empty_eq_univ_of_meetsDefinable (meetsDefinable_dcl M ∅)

/-- A model `M ⊨ peanoTheory` is a prime model of its complete theory if and only if `M` has no
proper elementary substructures. -/
theorem isPrimeModel_iff_forall_elementarySubstructure_eq_top (M : Type w)
    [Language.arithmetic.Structure M] [M ⊨ peanoTheory] :
    PaperLib.FirstOrder.Language.Theory.IsPrimeModel (Language.arithmetic.completeTheory M) M ↔
      ∀ S : Language.arithmetic.ElementarySubstructure M, S = ⊤ := by
  rw [isPrimeModel_iff_dcl_empty_eq_univ]
  refine ⟨fun hdcl S ↦ SetLike.ext' (Set.eq_univ_of_univ_subset ?_), fun hall ↦ ?_⟩
  · calc
      (Set.univ : Set M) = Language.arithmetic.dcl M ∅ := hdcl.symm
      _ ⊆ Language.arithmetic.dcl M (S : Set M) :=
        (Language.arithmetic.dcl M).monotone (Set.empty_subset _)
      _ = (S : Set M) := S.dcl_eq
  · have h := congrArg (SetLike.coe : Language.arithmetic.ElementarySubstructure M → Set M)
      (hall (dclSubstructure M ∅))
    simpa using h

/-- The standard model `ℕ` is a prime model of `Language.arithmetic.completeTheory ℕ`
(`trueArithmetic`). -/
theorem isPrimeModel_nat :
    PaperLib.FirstOrder.Language.Theory.IsPrimeModel
      (Language.arithmetic.completeTheory ℕ) ℕ := by
  rw [isPrimeModel_iff_dcl_empty_eq_univ]
  refine Set.eq_univ_iff_forall.mpr fun n ↦ ?_
  have hn : standardEmbedding ℕ n = n := standardEmbedding_apply n
  exact hn ▸ standardEmbedding_mem_dcl (M := ℕ) ∅ n

/-- Every non-prime model `M ⊨ peanoTheory` is nonstandard (`standardEmbedding M` is not
surjective). -/
theorem nonstandard_of_not_isPrimeModel {M : Type w} [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory]
    (hnp : ¬ PaperLib.FirstOrder.Language.Theory.IsPrimeModel
      (Language.arithmetic.completeTheory M) M) :
    ¬ Function.Surjective (standardEmbedding M) := by
  intro hsurj
  apply hnp
  rw [isPrimeModel_iff_dcl_empty_eq_univ]
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨n, rfl⟩ := hsurj x
  exact standardEmbedding_mem_dcl ∅ n

/-- In any non-prime model `M ⊨ peanoTheory`, `standardEmbedding M` makes `M` a proper end
extension of `ℕ`. -/
theorem isProperEndExtension_standardEmbedding_of_not_isPrimeModel {M : Type w}
    [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    (hnp : ¬ PaperLib.FirstOrder.Language.Theory.IsPrimeModel
      (Language.arithmetic.completeTheory M) M) :
    @Embedding.IsProperEndExtension _ ℕ M _ _ (leOfStructure M) (standardEmbedding M) :=
  ⟨isEndExtension_standardEmbedding_of_structure M, nonstandard_of_not_isPrimeModel hnp⟩

/-- **Existence of Countable Non-Prime Models of $\mathsf{PA}$**: there exists a countable model
`M : Type` of `peanoTheory` that is not a prime model of its complete theory. -/
theorem exists_countable_nonPrime_model_peanoTheory :
    ∃ (M : Type) (_ : Language.arithmetic.Structure M) (_ : M ⊨ peanoTheory),
      Countable M ∧
        ¬ PaperLib.FirstOrder.Language.Theory.IsPrimeModel
          (Language.arithmetic.completeTheory M) M := by
  obtain ⟨N, hN_str, hN_pa, _, hcard, _⟩ :=
    exists_nonstandard_model_peanoTheory_card_eq.{0} (Order.succ Cardinal.aleph0)
      (le_of_lt (Order.lt_succ Cardinal.aleph0))
  let _ : Language.arithmetic.Structure N := hN_str
  let _ : N ⊨ peanoTheory := hN_pa
  have hdcl_ne : Language.arithmetic.dcl N ∅ ≠ Set.univ := by
    intro huniv
    rw [dcl_empty_eq_dcl_singleton_zero N] at huniv
    have : Countable N := countable_of_dcl_singleton_eq_univ huniv
    have hle : Cardinal.mk N ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    rw [hcard] at hle
    exact not_lt_of_ge hle (Order.lt_succ Cardinal.aleph0)
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).mp hdcl_ne
  let S : Language.arithmetic.ElementarySubstructure N := dclSubstructure N {c}
  have hS_pa : ↥S ⊨ peanoTheory := (S.theory_model_iff peanoTheory).mpr hN_pa
  have hS_cnt : Countable ↥S := by
    have hcnt : (S : Set N).Countable := by
      rw [coe_dclSubstructure]
      exact countable_dcl_singleton (M := N) c
    exact hcnt.to_subtype
  refine ⟨↥S, inferInstance, hS_pa, hS_cnt, ?_⟩
  let _ : ↥S ⊨ peanoTheory := hS_pa
  rw [isPrimeModel_iff_dcl_empty_eq_univ]
  intro huniv
  let c₀ : ↥S := ⟨c, (mem_dclSubstructure_iff (M := N)).mpr
    ((Language.arithmetic.dcl N).le_closure {c} rfl)⟩
  have hc₀_mem : c₀ ∈ Language.arithmetic.dcl ↥S ∅ := huniv ▸ Set.mem_univ c₀
  have hc_img : S.subtype c₀ ∈ Language.arithmetic.dcl N (S.subtype '' ∅) :=
    (S.subtype.mem_dcl_image_iff (A := ∅) (x := c₀)).mpr hc₀_mem
  rw [Set.image_empty] at hc_img
  exact hc hc_img

end PrimeModelsOfPA

end FirstOrder.Arithmetic
