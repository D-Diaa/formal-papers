/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Algebra.FreeAlgebra.FreeProduct.Basic
public import Mathlib.Algebra.Ring.Center
public import Mathlib.Data.List.Chain
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Alternating Monomial Bases for Free Products with Free Algebras

Given a commutative semiring `K`, a unital associative `K`-algebra `A` admitting a `K`-basis
`b : Module.Basis ι K A` with distinguished index `i₀ : ι` satisfying `b i₀ = 1`, and an
arbitrary type `X` of indeterminates, this module constructs the induced `K`-basis of alternating
monomials for `FreeProduct K A X` ($A *_K K\langle X \rangle$) by van der Waerden's
representation method on the free `K`-module of alternating words. All results are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.FreeAlgebra.FreeProduct.IsAlternatingWord`,
  `PaperLib.FreeAlgebra.FreeProduct.AlternatingWord`: inductive characterization and carrier of
  $I$-reduced alternating words over `(I, X)` where `I = {i : ι // i ≠ i₀}`.
* `PaperLib.FreeAlgebra.FreeProduct.altMonomial`: alternating monomial $m_b(w)$ associated to an
  alternating word $w$.
* `PaperLib.FreeAlgebra.FreeProduct.AlternatingTuple`,
  `PaperLib.FreeAlgebra.FreeProduct.AlternatingTuple.equivSigma`,
  `PaperLib.FreeAlgebra.FreeProduct.altTupleMonomial`,
  `PaperLib.FreeAlgebra.FreeProduct.alternatingTupleEquivWord`: alternating tuples
  $\bigsqcup_{n \ge 0} (\iota \times (X \times \iota)^n)$, their monomials $M_b(t)$, and the
  canonical bijection to alternating words.
* `PaperLib.FreeAlgebra.FreeProduct.vdwEndX`, `PaperLib.FreeAlgebra.FreeProduct.vdwHomA`,
  `PaperLib.FreeAlgebra.FreeProduct.vdwLift`: van der Waerden representation of
  `FreeProduct K A X` on the free `K`-module `AlternatingWord {i : ι // i ≠ i₀} X →₀ K`.
* `PaperLib.FreeAlgebra.FreeProduct.altMonomialBasis`,
  `PaperLib.FreeAlgebra.FreeProduct.altTupleBasis`,
  `PaperLib.FreeAlgebra.FreeProduct.altWordReprEquiv`: induced `K`-bases of alternating
  monomials and alternating tuple monomials and the explicit coordinate isomorphism.

## Main results

* `PaperLib.FreeAlgebra.FreeProduct.isAlternatingWord_iff_isChain`: equivalence between
  inductive alternating words and lists having no two consecutive `Sum.inl` entries.
* `PaperLib.FreeAlgebra.FreeProduct.altMonomial_alternatingTupleEquivWord`: compatibility of
  alternating word and tuple monomials under the bijection.
* `PaperLib.FreeAlgebra.FreeProduct.vdwLift_altMonomial_single_empty`: action of alternating
  monomials on the empty basis vector under the van der Waerden representation.
* `PaperLib.FreeAlgebra.FreeProduct.exists_isCompl_range_iotaA`,
  `PaperLib.FreeAlgebra.FreeProduct.exists_isCompl_range_iotaX`,
  `PaperLib.FreeAlgebra.FreeProduct.range_iotaA_inter_range_iotaX`,
  `PaperLib.FreeAlgebra.FreeProduct.iotaA_basis_mul_X_ne`,
  `PaperLib.FreeAlgebra.FreeProduct.X_mul_X_ne_comm`: direct-summand decompositions, exact
  factor intersection `K · 1`, and noncommutative separation witnesses.
* `PaperLib.FreeAlgebra.FreeProduct.exists_altMonomialBasis_of_field`,
  `PaperLib.FreeAlgebra.FreeProduct.exists_altMonomialBasis_center`,
  `PaperLib.FreeAlgebra.FreeProduct.exists_altMonomialBasis_of_center`: specializations to
  arbitrary nontrivial algebras over a field and to division rings over their centers.

## References

* P. M. Cohn, *Free Rings and Their Relations*, 2nd ed., Academic Press, 1985, Chapters 0 and 2,
  ISBN 0-12-179152-1.
* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Cambridge University Press, 1995,
  Chapter 2, doi:10.1017/CBO9781139087193.
* G. M. Bergman, *Modules over coproducts of rings*, Trans. Amer. Math. Soc. 200 (1974), 1–32,
  doi:10.1090/S0002-9947-1974-0357502-5.
-/

public section

namespace PaperLib.FreeAlgebra.FreeProduct

universe u v w u₁

/-! ### Alternating Words, Alternating Monomials, and Alternating Tuples -/

section AlternatingWords

variable {I : Type u₁} {X : Type w}

/-- Inductive characterization of $I$-reduced alternating words over `I ⊕ X`: no two
consecutive entries lie in `I`. -/
inductive IsAlternatingWord {I : Type u₁} {X : Type w} : List (I ⊕ X) → Prop
  | /-- The empty word is alternating. -/
    nil : IsAlternatingWord []
  | /-- Prepending an indeterminate letter `Sum.inr x` preserves alternation. -/
    cons_inr (x : X) {w : List (I ⊕ X)} :
      IsAlternatingWord w → IsAlternatingWord (Sum.inr x :: w)
  | /-- Prepending a basis letter `Sum.inl i` to a word not starting with `Sum.inl` preserves
    alternation. -/
    cons_inl (i : I) {w : List (I ⊕ X)} :
      IsAlternatingWord w → (∀ k : I, ∀ w' : List (I ⊕ X), w ≠ Sum.inl k :: w') →
        IsAlternatingWord (Sum.inl i :: w)

/-- Equivalence between `IsAlternatingWord w` and the non-adjacency condition that no two
consecutive entries of `w` are both `Sum.inl`. -/
theorem isAlternatingWord_iff_isChain (w : List (I ⊕ X)) :
    IsAlternatingWord w ↔ w.IsChain (fun a b ↦ ¬ (a.isLeft ∧ b.isLeft)) := by
  constructor
  · intro hw
    induction hw with
    | nil => exact List.isChain_nil
    | @cons_inr x l _ ih =>
      cases l with
      | nil => exact List.isChain_singleton _
      | cons hd tl =>
        rw [List.isChain_cons_cons]
        exact ⟨by simp, ih⟩
    | @cons_inl i l _ hno ih =>
      cases l with
      | nil => exact List.isChain_singleton _
      | cons hd tl =>
        rcases hd with k | x
        · exact False.elim (hno k tl rfl)
        · rw [List.isChain_cons_cons]
          exact ⟨by simp, ih⟩
  · induction w with
    | nil => intro _; exact .nil
    | cons hd tl ih =>
      intro hchain
      have htl : IsAlternatingWord tl := ih hchain.tail
      rcases hd with i | x
      · refine .cons_inl i htl ?_
        intro k w' htl_eq
        subst htl_eq
        rw [List.isChain_cons_cons] at hchain
        exact hchain.left ⟨rfl, rfl⟩
      · exact .cons_inr x htl

/-- The type $\mathcal{W}(I, X)$ of alternating ($I$-reduced) words over `I ⊕ X`. -/
@[ext]
structure AlternatingWord (I : Type u₁) (X : Type w) where
  /-- Underlying list of letters in `I ⊕ X`. -/
  toList : List (I ⊕ X)
  /-- Proof that no two consecutive letters lie in `I`. -/
  isAlternating : IsAlternatingWord toList

namespace AlternatingWord

/-- The empty alternating word `[]`. -/
def empty : AlternatingWord I X :=
  ⟨[], .nil⟩

instance : Inhabited (AlternatingWord I X) :=
  ⟨empty⟩

/-- Prepend an indeterminate letter `Sum.inr x` to an alternating word. -/
def consRight (x : X) (w : AlternatingWord I X) : AlternatingWord I X :=
  ⟨Sum.inr x :: w.toList, .cons_inr x w.isAlternating⟩

/-- Prepend a basis letter `Sum.inl i` to an alternating word not beginning with `Sum.inl`. -/
def consLeft (i : I) (w : AlternatingWord I X)
    (hw : ∀ k : I, ∀ w' : List (I ⊕ X), w.toList ≠ Sum.inl k :: w') : AlternatingWord I X :=
  ⟨Sum.inl i :: w.toList, .cons_inl i w.isAlternating hw⟩

/-- Singleton alternating word `[Sum.inl i]`. -/
def singleLeft (i : I) : AlternatingWord I X :=
  consLeft i empty (by simp [empty])

private theorem isAlternating_map_inr (l : List X) :
    IsAlternatingWord (I := I) (l.map Sum.inr) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih => exact .cons_inr x ih

/-- Alternating word corresponding to a pure indeterminate word `u : FreeMonoid X`. -/
def wordRight (u : FreeMonoid X) : AlternatingWord I X :=
  ⟨u.toList.map Sum.inr, isAlternating_map_inr u.toList⟩

@[simp]
theorem empty_toList : (empty : AlternatingWord I X).toList = [] := by
  rfl

@[simp]
theorem consRight_toList (x : X) (w : AlternatingWord I X) :
    (consRight x w).toList = Sum.inr x :: w.toList := by
  rfl

@[simp]
theorem consLeft_toList (i : I) (w : AlternatingWord I X)
    (hw : ∀ k : I, ∀ w' : List (I ⊕ X), w.toList ≠ Sum.inl k :: w') :
    (consLeft i w hw).toList = Sum.inl i :: w.toList := by
  rfl

@[simp]
theorem singleLeft_toList (i : I) :
    (singleLeft i : AlternatingWord I X).toList = [Sum.inl i] := by
  rfl

@[simp]
theorem wordRight_toList (u : FreeMonoid X) :
    (wordRight u : AlternatingWord I X).toList = u.toList.map Sum.inr := by
  rfl

theorem consRight_injective (x : X) :
    Function.Injective (consRight (I := I) x) := by
  intro w₁ w₂ h
  ext1
  have := congrArg AlternatingWord.toList h
  simpa using this

theorem singleLeft_injective :
    Function.Injective (singleLeft (I := I) (X := X)) := by
  intro i₁ i₂ h
  have := congrArg AlternatingWord.toList h
  simpa using this

theorem wordRight_injective :
    Function.Injective (wordRight (I := I) (X := X)) := by
  intro u₁ u₂ h
  have hlist : u₁.toList.map (Sum.inr : X → I ⊕ X) = u₂.toList.map Sum.inr :=
    congrArg AlternatingWord.toList h
  have hinj : u₁.toList = u₂.toList := List.map_injective_iff.mpr Sum.inr_injective hlist
  simpa [FreeMonoid.ofList_toList] using congrArg FreeMonoid.ofList hinj

theorem singleLeft_ne_wordRight (i : I) (u : FreeMonoid X) :
    (singleLeft i : AlternatingWord I X) ≠ wordRight u := by
  intro h
  have hlist := congrArg AlternatingWord.toList h
  cases hu : u.toList with
  | nil => simp [hu] at hlist
  | cons x xs => simp [hu] at hlist

/-- Induction principle for `AlternatingWord I X` following the three inductive constructors. -/
@[elab_as_elim]
theorem induction_on {motive : AlternatingWord I X → Prop} (w : AlternatingWord I X)
    (empty_case : motive empty)
    (consRight_case : ∀ (x : X) (w' : AlternatingWord I X), motive w' → motive (consRight x w'))
    (consLeft_case : ∀ (i : I) (w' : AlternatingWord I X)
      (hw' : ∀ k : I, ∀ l : List (I ⊕ X), w'.toList ≠ Sum.inl k :: l),
      motive w' → motive (consLeft i w' hw')) :
    motive w := by
  rcases w with ⟨l, hl⟩
  induction hl with
  | nil => exact empty_case
  | cons_inr x hl' ih => exact consRight_case x ⟨_, hl'⟩ ih
  | cons_inl i hl' hno ih => exact consLeft_case i ⟨_, hl'⟩ hno ih

end AlternatingWord

end AlternatingWords

section AlternatingMonomials

variable (K : Type u) {A : Type v} {X : Type w} {ι : Type u₁}
variable [CommSemiring K] [Semiring A] [Algebra K A]

private noncomputable def rawListMonomial (b : ι → A) (i₀ : ι) :
    List ({i : ι // i ≠ i₀} ⊕ X) → FreeProduct K A X
  | [] => 1
  | Sum.inl i :: w' => iotaA K A X (b i.val) * rawListMonomial b i₀ w'
  | Sum.inr x :: w' => FreeProduct.X K A x * rawListMonomial b i₀ w'

/-- Alternating monomial $m_b(w) \in A *_K K\langle X \rangle$ associated to an alternating
word $w \in \mathcal{W}(I, X)$. -/
noncomputable def altMonomial (b : ι → A) (i₀ : ι)
    (w : AlternatingWord {i : ι // i ≠ i₀} X) : FreeProduct K A X :=
  rawListMonomial K b i₀ w.toList

@[simp]
theorem altMonomial_empty (b : ι → A) (i₀ : ι) :
    altMonomial K b i₀ (AlternatingWord.empty : AlternatingWord {i : ι // i ≠ i₀} X) = 1 := by
  rfl

@[simp]
theorem altMonomial_consLeft (b : ι → A) (i₀ : ι) (i : {i : ι // i ≠ i₀})
    (w : AlternatingWord {i : ι // i ≠ i₀} X)
    (hw : ∀ k : {i : ι // i ≠ i₀}, ∀ w', w.toList ≠ Sum.inl k :: w') :
    altMonomial K b i₀ (AlternatingWord.consLeft i w hw) =
      iotaA K A X (b i.val) * altMonomial K b i₀ w := by
  rfl

@[simp]
theorem altMonomial_consRight (b : ι → A) (i₀ : ι) (x : X)
    (w : AlternatingWord {i : ι // i ≠ i₀} X) :
    altMonomial K b i₀ (AlternatingWord.consRight x w) =
      FreeProduct.X K A x * altMonomial K b i₀ w := by
  rfl

@[simp]
theorem altMonomial_singleLeft (b : ι → A) (i₀ : ι) (i : {i : ι // i ≠ i₀}) :
    altMonomial K b i₀ (AlternatingWord.singleLeft i) = iotaA K A X (b i.val) := by
  simp [altMonomial, rawListMonomial]

private theorem rawListMonomial_map_inr (b : ι → A) (i₀ : ι) (l : List X) :
    rawListMonomial K b i₀ (l.map Sum.inr) = (l.map (FreeProduct.X K A)).prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [rawListMonomial, ih]

@[simp]
theorem altMonomial_wordRight (b : ι → A) (i₀ : ι) (u : FreeMonoid X) :
    altMonomial K b i₀ (AlternatingWord.wordRight u) =
      iotaX K A X (FreeMonoid.lift (_root_.FreeAlgebra.ι K) u) := by
  rw [altMonomial, AlternatingWord.wordRight_toList, rawListMonomial_map_inr, ← iotaX_listProd]
  conv_rhs => rw [← FreeMonoid.ofList_toList u, FreeMonoid.lift_ofList]

end AlternatingMonomials

section AlternatingTuples

/-- The type $\mathcal{T}(\iota, X) = \bigsqcup_{n \ge 0} (\iota \times (X \times \iota)^n)$ of
alternating tuples over $(\iota, X)$. -/
inductive AlternatingTuple (ι : Type u₁) (X : Type w) : Type (max u₁ w)
  | /-- Length-zero alternating tuple consisting of a single index `j : ι`. -/
    base (head : ι) : AlternatingTuple ι X
  | /-- Inductive step prepending `(j, x)` to a shorter alternating tuple. -/
    step (head : ι) (var : X) (tail : AlternatingTuple ι X) : AlternatingTuple ι X

namespace AlternatingTuple

variable {ι : Type u₁} {X : Type w}

private def toPairList : AlternatingTuple ι X → ι × List (X × ι)
  | base j => (j, [])
  | step j x t =>
    let p := toPairList t
    (j, (x, p.fst) :: p.snd)

private def ofPairList : ι → List (X × ι) → AlternatingTuple ι X
  | j, [] => base j
  | j, (x, j₁) :: rest => step j x (ofPairList j₁ rest)

private theorem ofPairList_toPairList (t : AlternatingTuple ι X) :
    ofPairList (toPairList t).fst (toPairList t).snd = t := by
  induction t with
  | base j => rfl
  | step j x t ih =>
    simp only [toPairList, ofPairList]
    exact congrArg (step j x) ih

private theorem toPairList_ofPairList (j : ι) (l : List (X × ι)) :
    toPairList (ofPairList j l) = (j, l) := by
  induction l generalizing j with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j₁⟩
    simp only [ofPairList, toPairList, ih j₁]

/-- Canonical bijection between `AlternatingTuple ι X` and the disjoint union
`Σ n : ℕ, ι × (Fin n → X × ι)` ($\bigsqcup_{n \ge 0} (\iota \times (X \times \iota)^n)$). -/
def equivSigma : AlternatingTuple ι X ≃ Σ n : ℕ, ι × (Fin n → X × ι) where
  toFun t :=
    let p := toPairList t
    ⟨p.snd.length, p.fst, fun i ↦ p.snd[i]⟩
  invFun s := ofPairList s.snd.fst (List.ofFn s.snd.snd)
  left_inv t := by
    dsimp only
    have hof : List.ofFn (fun i : Fin (toPairList t).snd.length ↦ (toPairList t).snd[i]) =
        (toPairList t).snd := by
      simp
    rw [hof]
    exact ofPairList_toPairList t
  right_inv s := by
    rcases s with ⟨n, j, f⟩
    dsimp only
    have htp := toPairList_ofPairList j (List.ofFn f)
    have haux : ∀ (p : ι × List (X × ι)), p = (j, List.ofFn f) →
        (⟨p.snd.length, p.fst, fun i ↦ p.snd[i]⟩ : Σ m : ℕ, ι × (Fin m → X × ι)) =
          ⟨n, (j, f)⟩ := by
      rintro ⟨j', l⟩ hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have hsigma : ∀ (m : ℕ) (g : Fin m → X × ι) (hm : m = n),
          (∀ i : Fin m, g i = f ⟨i.val, hm ▸ i.isLt⟩) →
          (⟨m, (j', g)⟩ : Σ k : ℕ, ι × (Fin k → X × ι)) = ⟨n, (j', f)⟩ := by
        rintro _ g rfl hg
        congr 2
        exact funext hg
      exact hsigma _ _ List.length_ofFn fun i ↦ by simp
    exact haux _ htp

end AlternatingTuple

variable (K : Type u) {A : Type v} {X : Type w} {ι : Type u₁}
variable [CommSemiring K] [Semiring A] [Algebra K A]

/-- Alternating tuple monomial $M_b(t) \in A *_K K\langle X \rangle$. -/
noncomputable def altTupleMonomial (b : ι → A) :
    AlternatingTuple ι X → FreeProduct K A X
  | .base j => iotaA K A X (b j)
  | .step j x t => iotaA K A X (b j) * FreeProduct.X K A x * altTupleMonomial b t

@[simp]
theorem altTupleMonomial_base (b : ι → A) (j : ι) :
    altTupleMonomial K b (.base j : AlternatingTuple ι X) = iotaA K A X (b j) := by
  rfl

@[simp]
theorem altTupleMonomial_step (b : ι → A) (j : ι) (x : X) (t : AlternatingTuple ι X) :
    altTupleMonomial K b (.step j x t) =
      iotaA K A X (b j) * FreeProduct.X K A x * altTupleMonomial K b t := by
  rfl

private def tupleToWord {ι : Type u₁} {X : Type w} (i₀ : ι) [DecidableEq ι] :
    AlternatingTuple ι X → AlternatingWord {i : ι // i ≠ i₀} X
  | .base j =>
    if hj : j = i₀ then AlternatingWord.empty
    else AlternatingWord.singleLeft ⟨j, hj⟩
  | .step j x t =>
    if hj : j = i₀ then AlternatingWord.consRight x (tupleToWord i₀ t)
    else AlternatingWord.consLeft ⟨j, hj⟩ (AlternatingWord.consRight x (tupleToWord i₀ t))
      (by simp)

private def wordListToTuple {ι : Type u₁} {X : Type w} (i₀ : ι) :
    (l : List ({i : ι // i ≠ i₀} ⊕ X)) → IsAlternatingWord l → AlternatingTuple ι X
  | [], _ => .base i₀
  | [Sum.inl i], _ => .base i.val
  | Sum.inl i :: Sum.inr x :: w', h =>
    have hcons : IsAlternatingWord (Sum.inr x :: w') := by
      cases h with
      | cons_inl _ hw _ => exact hw
    have hw' : IsAlternatingWord w' := by
      cases hcons with
      | cons_inr _ hw => exact hw
    .step i.val x (wordListToTuple i₀ w' hw')
  | Sum.inl i :: Sum.inl k :: _, h =>
    False.elim (by
      cases h with
      | cons_inl _ _ hno => exact hno k _ rfl)
  | Sum.inr x :: w', h =>
    have hw' : IsAlternatingWord w' := by
      cases h with
      | cons_inr _ hw => exact hw
    .step i₀ x (wordListToTuple i₀ w' hw')

private theorem wordListToTuple_tupleToWord {ι : Type u₁} {X : Type w} (i₀ : ι) [DecidableEq ι]
    (t : AlternatingTuple ι X) :
    wordListToTuple i₀ (tupleToWord i₀ t).toList (tupleToWord i₀ t).isAlternating = t := by
  induction t with
  | base j =>
    by_cases hj : j = i₀
    · subst hj
      simp [tupleToWord, wordListToTuple]
    · simp [tupleToWord, hj, wordListToTuple]
  | step j x t ih =>
    by_cases hj : j = i₀
    · subst hj
      simpa [tupleToWord, wordListToTuple] using ih
    · simpa [tupleToWord, hj, wordListToTuple] using ih

private theorem tupleToWord_wordListToTuple {ι : Type u₁} {X : Type w} (i₀ : ι) [DecidableEq ι]
    (l : List ({i : ι // i ≠ i₀} ⊕ X)) (hl : IsAlternatingWord l) :
    (tupleToWord i₀ (wordListToTuple i₀ l hl)).toList = l := by
  match l with
  | [] => simp [wordListToTuple, tupleToWord]
  | [Sum.inl i] =>
    simp [wordListToTuple, tupleToWord, i.property]
  | Sum.inl i :: Sum.inr x :: w' =>
    have hcons : IsAlternatingWord (Sum.inr x :: w') := by
      cases hl with
      | cons_inl _ hw _ => exact hw
    have hw' : IsAlternatingWord w' := by
      cases hcons with
      | cons_inr _ hw => exact hw
    have ih := tupleToWord_wordListToTuple i₀ w' hw'
    simp [wordListToTuple, tupleToWord, i.property, ih]
  | Sum.inl i :: Sum.inl k :: _ =>
    exact False.elim (by
      cases hl with
      | cons_inl _ _ hno => exact hno k _ rfl)
  | Sum.inr x :: w' =>
    have hw' : IsAlternatingWord w' := by
      cases hl with
      | cons_inr _ hw => exact hw
    have ih := tupleToWord_wordListToTuple i₀ w' hw'
    simp [wordListToTuple, tupleToWord, ih]

/-- Explicit bijection `AlternatingTuple ι X ≃ AlternatingWord {i : ι // i ≠ i₀} X`. -/
def alternatingTupleEquivWord {ι : Type u₁} {X : Type w} (i₀ : ι) [DecidableEq ι] :
    AlternatingTuple ι X ≃ AlternatingWord {i : ι // i ≠ i₀} X where
  toFun := tupleToWord i₀
  invFun w := wordListToTuple i₀ w.toList w.isAlternating
  left_inv := wordListToTuple_tupleToWord i₀
  right_inv w := by
    ext1
    exact tupleToWord_wordListToTuple i₀ w.toList w.isAlternating

/-- Compatibility of `altMonomial` and `altTupleMonomial` under `alternatingTupleEquivWord`. -/
theorem altMonomial_alternatingTupleEquivWord {ι : Type u₁} {X : Type w} [DecidableEq ι]
    {b : ι → A} {i₀ : ι} (hb₀ : b i₀ = 1) (t : AlternatingTuple ι X) :
    altMonomial K b i₀ (alternatingTupleEquivWord i₀ t) = altTupleMonomial K b t := by
  dsimp [alternatingTupleEquivWord]
  induction t with
  | base j =>
    by_cases hj : j = i₀
    · rw [hj]
      simp [tupleToWord, hb₀]
    · simp [tupleToWord, hj]
  | step j x t ih =>
    by_cases hj : j = i₀
    · rw [hj]
      simp [tupleToWord, hb₀, ih]
    · simp [tupleToWord, hj, ih, mul_assoc]

end AlternatingTuples

/-! ### Van der Waerden Representation and Induced Basis -/

section VanDerWaerden

variable (K : Type u) {A : Type v} {X : Type w} {ι : Type u₁}
variable [CommSemiring K] [Semiring A] [Algebra K A]

/-- Endomorphism of `AlternatingWord {i : ι // i ≠ i₀} X →₀ K` given by prepending
`Sum.inr x`. -/
noncomputable def vdwEndX {ι : Type u₁} (i₀ : ι) (x : X) :
    Module.End K (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
  Finsupp.lmapDomain K K (AlternatingWord.consRight x)

@[simp]
theorem vdwEndX_single {ι : Type u₁} (i₀ : ι) (x : X)
    (w : AlternatingWord {i : ι // i ≠ i₀} X) (c : K) :
    vdwEndX K i₀ x (Finsupp.single w c) = Finsupp.single (AlternatingWord.consRight x w) c := by
  simp [vdwEndX, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private noncomputable def vdwTau {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (w' : AlternatingWord {i : ι // i ≠ i₀} X)
    (hw' : ∀ k : {i : ι // i ≠ i₀}, ∀ l : List ({i : ι // i ≠ i₀} ⊕ X),
      w'.toList ≠ Sum.inl k :: l) :
    A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
  b.constr K fun j ↦
    if hj : j = i₀ then Finsupp.single w' 1
    else Finsupp.single (AlternatingWord.consLeft ⟨j, hj⟩ w' hw') 1

private theorem vdwTau_basis_eq {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (w' : AlternatingWord {i : ι // i ≠ i₀} X)
    (hw' : ∀ k : {i : ι // i ≠ i₀}, ∀ l, w'.toList ≠ Sum.inl k :: l) :
    vdwTau K b i₀ w' hw' (b i₀) = Finsupp.single w' 1 := by
  simp [vdwTau]

private theorem vdwTau_basis_ne {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (w' : AlternatingWord {i : ι // i ≠ i₀} X)
    (hw' : ∀ k : {i : ι // i ≠ i₀}, ∀ l, w'.toList ≠ Sum.inl k :: l)
    {j : ι} (hj : j ≠ i₀) :
    vdwTau K b i₀ w' hw' (b j) =
      Finsupp.single (AlternatingWord.consLeft ⟨j, hj⟩ w' hw') 1 := by
  simp [vdwTau, hj]

private noncomputable def vdwActionList {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (j : ι) (hj : j ≠ i₀) :
    (l : List ({i : ι // i ≠ i₀} ⊕ X)) → IsAlternatingWord l →
      AlternatingWord {i : ι // i ≠ i₀} X →₀ K
  | [], _ =>
    Finsupp.single (AlternatingWord.consLeft ⟨j, hj⟩ AlternatingWord.empty (by simp)) 1
  | Sum.inr x :: l, hl =>
    Finsupp.single (AlternatingWord.consLeft ⟨j, hj⟩ ⟨Sum.inr x :: l, hl⟩ (by simp)) 1
  | Sum.inl k :: l, hl =>
    have hw' : IsAlternatingWord l := by
      cases hl with
      | cons_inl _ h _ => exact h
    have hno : ∀ m : {i : ι // i ≠ i₀}, ∀ t, l ≠ Sum.inl m :: t := by
      cases hl with
      | cons_inl _ _ h => exact h
    vdwTau K b i₀ ⟨l, hw'⟩ hno (b j * b k.val)

private noncomputable def vdwActionBasis {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (j : ι) (w : AlternatingWord {i : ι // i ≠ i₀} X) :
    AlternatingWord {i : ι // i ≠ i₀} X →₀ K :=
  if hj : j = i₀ then Finsupp.single w 1
  else vdwActionList K b i₀ j hj w.toList w.isAlternating

private noncomputable def vdwLinearA {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] :
    A →ₗ[K] Module.End K (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
  b.constr K fun j ↦ Finsupp.lsum K fun w ↦
    (LinearMap.lsmul K (AlternatingWord {i : ι // i ≠ i₀} X →₀ K)).flip
      (vdwActionBasis K b i₀ j w)

private theorem vdwLinearA_basis_single {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (j : ι) (w : AlternatingWord {i : ι // i ≠ i₀} X) :
    vdwLinearA K b i₀ (b j) (Finsupp.single w 1) = vdwActionBasis K b i₀ j w := by
  simp [vdwLinearA]

private theorem vdwLinearA_basis_one {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (w : AlternatingWord {i : ι // i ≠ i₀} X) :
    vdwLinearA K b i₀ (b i₀) (Finsupp.single w 1) = Finsupp.single w 1 := by
  simp [vdwLinearA_basis_single, vdwActionBasis]

private theorem vdwLinearA_basis_not_inl {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] {j : ι} (hj : j ≠ i₀)
    (w : AlternatingWord {i : ι // i ≠ i₀} X)
    (hw : ∀ k : {i : ι // i ≠ i₀}, ∀ l, w.toList ≠ Sum.inl k :: l) :
    vdwLinearA K b i₀ (b j) (Finsupp.single w 1) =
      Finsupp.single (AlternatingWord.consLeft ⟨j, hj⟩ w hw) 1 := by
  simp only [vdwLinearA_basis_single, vdwActionBasis, hj, ↓reduceDIte]
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => rfl
  | cons hd tl =>
    rcases hd with k | x
    · exact False.elim (hw k tl rfl)
    · rfl

private theorem vdwLinearA_basis_consLeft {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (hb₀ : b i₀ = 1) (j : ι) (k : {i : ι // i ≠ i₀})
    (w' : AlternatingWord {i : ι // i ≠ i₀} X)
    (hw' : ∀ m : {i : ι // i ≠ i₀}, ∀ t, w'.toList ≠ Sum.inl m :: t) :
    vdwLinearA K b i₀ (b j) (Finsupp.single (AlternatingWord.consLeft k w' hw') 1) =
      vdwTau K b i₀ w' hw' (b j * b k.val) := by
  by_cases hj : j = i₀
  · rw [hj, vdwLinearA_basis_one, hb₀, one_mul, vdwTau_basis_ne K b i₀ w' hw' k.property]
  · simp only [vdwLinearA_basis_single, vdwActionBasis, hj, ↓reduceDIte]
    rfl

private theorem vdwLinearA_consLeft {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (hb₀ : b i₀ = 1) (a : A) (k : {i : ι // i ≠ i₀})
    (w' : AlternatingWord {i : ι // i ≠ i₀} X)
    (hw' : ∀ m : {i : ι // i ≠ i₀}, ∀ t, w'.toList ≠ Sum.inl m :: t) :
    vdwLinearA K b i₀ a (Finsupp.single (AlternatingWord.consLeft k w' hw') 1) =
      vdwTau K b i₀ w' hw' (a * b k.val) := by
  let L₁ : A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
    (LinearMap.applyₗ (Finsupp.single (AlternatingWord.consLeft k w' hw') 1)).comp
      (vdwLinearA K b i₀)
  let L₂ : A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
    (vdwTau K b i₀ w' hw').comp (LinearMap.mulRight K (b k.val))
  have hL : L₁ = L₂ := by
    apply b.ext
    intro j
    exact vdwLinearA_basis_consLeft K b i₀ hb₀ j k w' hw'
  exact LinearMap.congr_fun hL a

private theorem vdwLinearA_tau {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (hb₀ : b i₀ = 1) (a₁ a₂ : A)
    (w' : AlternatingWord {i : ι // i ≠ i₀} X)
    (hw' : ∀ m : {i : ι // i ≠ i₀}, ∀ t, w'.toList ≠ Sum.inl m :: t) :
    vdwLinearA K b i₀ a₁ (vdwTau K b i₀ w' hw' a₂) =
      vdwTau K b i₀ w' hw' (a₁ * a₂) := by
  let L₁ : A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
    (vdwLinearA K b i₀ a₁).comp (vdwTau K b i₀ w' hw')
  let L₂ : A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
    (vdwTau K b i₀ w' hw').comp (LinearMap.mulLeft K a₁)
  have hL : L₁ = L₂ := by
    apply b.ext
    intro j
    simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    by_cases hj : j = i₀
    · rw [hj, vdwTau_basis_eq, hb₀, mul_one]
      let M₁ : A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
        (LinearMap.applyₗ (Finsupp.single w' (1 : K))).comp (vdwLinearA K b i₀)
      let M₂ : A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
        vdwTau K b i₀ w' hw'
      have hM : M₁ = M₂ := by
        apply b.ext
        intro m
        simp only [M₁, M₂, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply]
        by_cases hm : m = i₀
        · rw [hm, vdwLinearA_basis_one, vdwTau_basis_eq]
        · rw [vdwLinearA_basis_not_inl K b i₀ hm w' hw', vdwTau_basis_ne K b i₀ w' hw' hm]
      exact LinearMap.congr_fun hM a₁
    · rw [vdwTau_basis_ne K b i₀ w' hw' hj]
      exact vdwLinearA_consLeft K b i₀ hb₀ a₁ ⟨j, hj⟩ w' hw'
  exact LinearMap.congr_fun hL a₂

private theorem vdwLinearA_basis_mul {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    [DecidableEq ι] (hb₀ : b i₀ = 1) (j₁ j₂ : ι)
    (w : AlternatingWord {i : ι // i ≠ i₀} X) :
    vdwLinearA K b i₀ (b j₁ * b j₂) (Finsupp.single w 1) =
      vdwLinearA K b i₀ (b j₁) (vdwLinearA K b i₀ (b j₂) (Finsupp.single w 1)) := by
  by_cases hj₁ : j₁ = i₀
  · rw [hj₁, hb₀, one_mul]
    have hid : vdwLinearA (X := X) K b i₀ (b i₀) = LinearMap.id := by
      apply (Finsupp.basisSingleOne : Module.Basis _ K _).ext
      intro u
      change vdwLinearA K b i₀ (b i₀) (Finsupp.single u 1) = Finsupp.single u 1
      exact vdwLinearA_basis_one K b i₀ u
    rw [hb₀] at hid
    rw [hid, LinearMap.id_apply]
  · by_cases hj₂ : j₂ = i₀
    · rw [hj₂, vdwLinearA_basis_one, hb₀, mul_one]
    · induction w using AlternatingWord.induction_on with
      | empty_case =>
        rw [vdwLinearA_basis_not_inl K b i₀ hj₂ AlternatingWord.empty (by simp)]
        have hno : ∀ m : {i : ι // i ≠ i₀}, ∀ l,
            (AlternatingWord.empty : AlternatingWord {i : ι // i ≠ i₀} X).toList ≠
              Sum.inl m :: l := by simp
        have hstep := vdwLinearA_basis_consLeft K b i₀ hb₀ j₁ ⟨j₂, hj₂⟩
          AlternatingWord.empty hno
        change _ = vdwLinearA K b i₀ (b j₁)
          (Finsupp.single (AlternatingWord.consLeft ⟨j₂, hj₂⟩ AlternatingWord.empty hno) 1)
        rw [hstep]
        let M₁ : A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
          (LinearMap.applyₗ (Finsupp.single AlternatingWord.empty (1 : K))).comp
            (vdwLinearA K b i₀)
        let M₂ : A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
          vdwTau K b i₀ AlternatingWord.empty hno
        have hM : M₁ = M₂ := by
          apply b.ext
          intro m
          simp only [M₁, M₂, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply]
          by_cases hm : m = i₀
          · rw [hm, vdwLinearA_basis_one, vdwTau_basis_eq]
          · rw [vdwLinearA_basis_not_inl K b i₀ hm _ hno, vdwTau_basis_ne K b i₀ _ hno hm]
        exact LinearMap.congr_fun hM (b j₁ * b j₂)
      | consRight_case x w' _ =>
        have hno : ∀ m : {i : ι // i ≠ i₀}, ∀ l,
            (AlternatingWord.consRight x w').toList ≠ Sum.inl m :: l := by simp
        rw [vdwLinearA_basis_not_inl K b i₀ hj₂ (AlternatingWord.consRight x w') hno]
        rw [vdwLinearA_basis_consLeft K b i₀ hb₀ j₁ ⟨j₂, hj₂⟩ _ hno]
        let M₁ : A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
          (LinearMap.applyₗ (Finsupp.single (AlternatingWord.consRight x w') (1 : K))).comp
            (vdwLinearA K b i₀)
        let M₂ : A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
          vdwTau K b i₀ (AlternatingWord.consRight x w') hno
        have hM : M₁ = M₂ := by
          apply b.ext
          intro m
          simp only [M₁, M₂, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply]
          by_cases hm : m = i₀
          · rw [hm, vdwLinearA_basis_one, vdwTau_basis_eq]
          · rw [vdwLinearA_basis_not_inl K b i₀ hm _ hno, vdwTau_basis_ne K b i₀ _ hno hm]
        exact LinearMap.congr_fun hM (b j₁ * b j₂)
      | consLeft_case k w' hw' _ =>
        rw [vdwLinearA_basis_consLeft K b i₀ hb₀ j₂ k w' hw']
        rw [vdwLinearA_tau K b i₀ hb₀ (b j₁) (b j₂ * b k.val) w' hw']
        rw [← mul_assoc]
        exact vdwLinearA_consLeft K b i₀ hb₀ (b j₁ * b j₂) k w' hw'

/-- Van der Waerden `K`-algebra homomorphism
`A →ₐ[K] Module.End K (AlternatingWord {i : ι // i ≠ i₀} X →₀ K)`. -/
noncomputable def vdwHomA {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1) :
    A →ₐ[K] Module.End K (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) := by
  classical
  refine
    { toFun := vdwLinearA K b i₀
      map_one' := ?_
      map_mul' := ?_
      map_zero' := map_zero (vdwLinearA K b i₀)
      map_add' := map_add (vdwLinearA K b i₀)
      commutes' := ?_ }
  · apply (Finsupp.basisSingleOne : Module.Basis _ K _).ext
    intro w
    change vdwLinearA K b i₀ (1 : A) (Finsupp.single w (1 : K)) = Finsupp.single w 1
    rw [← hb₀, vdwLinearA_basis_one]
  · intro a₁ a₂
    apply (Finsupp.basisSingleOne : Module.Basis _ K _).ext
    intro w
    let L₁ : A →ₗ[K] A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
      { toFun := fun x ↦
          (LinearMap.applyₗ (Finsupp.single w (1 : K))).comp
            ((vdwLinearA K b i₀).comp (LinearMap.mulLeft K x))
        map_add' := fun x₁ x₂ ↦ by
          ext y
          simp [add_mul]
        map_smul' := fun c x ↦ by
          ext y
          simp }
    let L₂ : A →ₗ[K] A →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
      { toFun := fun x ↦
          (vdwLinearA K b i₀ x).comp
            ((LinearMap.applyₗ (Finsupp.single w (1 : K))).comp (vdwLinearA K b i₀))
        map_add' := fun x₁ x₂ ↦ by
          ext y
          simp
        map_smul' := fun c x ↦ by
          ext y
          simp }
    have hL : L₁ = L₂ := by
      apply b.ext
      intro j₁
      apply b.ext
      intro j₂
      exact vdwLinearA_basis_mul K b i₀ hb₀ j₁ j₂ w
    have h12 := LinearMap.congr_fun (LinearMap.congr_fun hL a₁) a₂
    simpa [L₁, L₂] using h12
  · intro k
    apply (Finsupp.basisSingleOne : Module.Basis _ K _).ext
    intro w
    change vdwLinearA K b i₀ (algebraMap K A k) (Finsupp.single w (1 : K)) =
      (algebraMap K (Module.End K (AlternatingWord {i : ι // i ≠ i₀} X →₀ K)) k)
        (Finsupp.single w 1)
    have h1 : vdwLinearA K b i₀ (1 : A) (Finsupp.single w (1 : K)) = Finsupp.single w 1 := by
      rw [← hb₀, vdwLinearA_basis_one]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, h1]
    simp [Algebra.algebraMap_eq_smul_one]

/-- Van der Waerden representation
`FreeProduct K A X →ₐ[K] Module.End K (AlternatingWord I X →₀ K)`. -/
noncomputable def vdwLift {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1) :
    FreeProduct K A X →ₐ[K] Module.End K (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
  lift (vdwHomA K b i₀ hb₀) (vdwEndX K i₀)

/-- Under the van der Waerden representation, `altMonomial K b i₀ w` maps the empty basis
vector `Finsupp.single AlternatingWord.empty 1` to `Finsupp.single w 1`. -/
theorem vdwLift_altMonomial_single_empty {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    (hb₀ : b i₀ = 1) (w : AlternatingWord {i : ι // i ≠ i₀} X) :
    vdwLift K b i₀ hb₀ (altMonomial K b i₀ w) (Finsupp.single AlternatingWord.empty 1) =
      Finsupp.single w 1 := by
  classical
  induction w using AlternatingWord.induction_on with
  | empty_case => simp
  | consRight_case x w' ih =>
    rw [altMonomial_consRight, map_mul, mul_apply_eq_comp, ih]
    simp [vdwLift]
  | consLeft_case i w' hw' ih =>
    rw [altMonomial_consLeft, map_mul, mul_apply_eq_comp, ih]
    simp only [vdwLift, lift_iotaA]
    change vdwLinearA K b i₀ (b i.val) (Finsupp.single w' 1) =
      Finsupp.single (AlternatingWord.consLeft i w' hw') 1
    exact vdwLinearA_basis_not_inl K b i₀ i.property w' hw'

private theorem altMonomial_span_eq_top {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    (hb₀ : b i₀ = 1) :
    Submodule.span K (Set.range (altMonomial K b i₀ :
      AlternatingWord {i : ι // i ≠ i₀} X → FreeProduct K A X)) = ⊤ := by
  classical
  let S : Submodule K (FreeProduct K A X) :=
    Submodule.span K (Set.range (altMonomial K b i₀ :
      AlternatingWord {i : ι // i ≠ i₀} X → FreeProduct K A X))
  have h1 : (1 : FreeProduct K A X) ∈ S :=
    Submodule.subset_span ⟨AlternatingWord.empty, rfl⟩
  have hX_mem : ∀ (x : X) (w : AlternatingWord {i : ι // i ≠ i₀} X),
      FreeProduct.X K A x * altMonomial K b i₀ w ∈ S := by
    intro x w
    exact Submodule.subset_span ⟨AlternatingWord.consRight x w, rfl⟩
  have hbj_mem : ∀ (j : ι) (w : AlternatingWord {i : ι // i ≠ i₀} X),
      iotaA K A X (b j) * altMonomial K b i₀ w ∈ S := by
    intro j w
    by_cases hj : j = i₀
    · rw [hj, hb₀, map_one, one_mul]
      exact Submodule.subset_span ⟨w, rfl⟩
    · induction w using AlternatingWord.induction_on with
      | empty_case =>
        have hno : ∀ m : {i : ι // i ≠ i₀}, ∀ l,
            (AlternatingWord.empty : AlternatingWord {i : ι // i ≠ i₀} X).toList ≠
              Sum.inl m :: l := by simp
        exact Submodule.subset_span ⟨AlternatingWord.consLeft ⟨j, hj⟩ _ hno, rfl⟩
      | consRight_case x w' _ =>
        have hno : ∀ m : {i : ι // i ≠ i₀}, ∀ l,
            (AlternatingWord.consRight x w').toList ≠ Sum.inl m :: l := by simp
        exact Submodule.subset_span ⟨AlternatingWord.consLeft ⟨j, hj⟩ _ hno, rfl⟩
      | consLeft_case k w' hw' _ =>
        rw [altMonomial_consLeft, ← mul_assoc, ← map_mul]
        have hexp := b.linearCombination_repr (b j * b k.val)
        conv in b j * b k.val => rw [← hexp, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [map_sum, Finset.sum_mul]
        refine Submodule.sum_mem S fun l _ ↦ ?_
        rw [map_smul, smul_mul_assoc]
        refine Submodule.smul_mem S _ ?_
        by_cases hl : l = i₀
        · rw [hl, hb₀, map_one, one_mul]
          exact Submodule.subset_span ⟨w', rfl⟩
        · exact Submodule.subset_span ⟨AlternatingWord.consLeft ⟨l, hl⟩ w' hw', rfl⟩
  have hX_mul : ∀ (x : X) {s : FreeProduct K A X}, s ∈ S → FreeProduct.X K A x * s ∈ S := by
    intro x s hs
    change LinearMap.mulLeft K (FreeProduct.X K A x) s ∈ S
    have hle : S ≤ Submodule.comap (LinearMap.mulLeft K (FreeProduct.X K A x)) S := by
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      exact hX_mem x w
    exact hle hs
  have ha_mul : ∀ (a : A) {s : FreeProduct K A X}, s ∈ S → iotaA K A X a * s ∈ S := by
    intro a s hs
    have ha_span : a ∈ Submodule.span K (Set.range b) := by
      rw [b.span_eq]
      trivial
    induction ha_span using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      have hle : S ≤ Submodule.comap (LinearMap.mulLeft K (iotaA K A X (b j))) S := by
        rw [Submodule.span_le]
        rintro _ ⟨w, rfl⟩
        exact hbj_mem j w
      exact hle hs
    | zero => simp
    | add _ _ _ _ ha₁ ha₂ =>
      rw [map_add, add_mul]
      exact S.add_mem ha₁ ha₂
    | smul c _ _ ha =>
      rw [map_smul, smul_mul_assoc]
      exact S.smul_mem c ha
  have hS_closed : ∀ p : FreeProduct K A X, ∀ {s : FreeProduct K A X}, s ∈ S → p * s ∈ S := by
    intro p
    induction p using FreeProduct.induction_on with
    | iotaA a => exact ha_mul a
    | X x => exact hX_mul x
    | add p q hp hq =>
      intro s hs
      rw [add_mul]
      exact S.add_mem (hp hs) (hq hs)
    | mul p q hp hq =>
      intro s hs
      rw [mul_assoc]
      exact hp (hq hs)
  rw [eq_top_iff]
  intro p _
  simpa using hS_closed p h1

/-- Explicit `K`-module isomorphism between `FreeProduct K A X` and
`AlternatingWord {i : ι // i ≠ i₀} X →₀ K` given by `p ↦ vdwLift K b i₀ hb₀ p (single empty 1)`. -/
noncomputable def altWordReprEquiv {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    (hb₀ : b i₀ = 1) :
    FreeProduct K A X ≃ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
  let Θ : FreeProduct K A X →ₗ[K] (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) :=
    { toFun := fun p ↦ vdwLift K b i₀ hb₀ p (Finsupp.single AlternatingWord.empty 1)
      map_add' := fun p q ↦ by simp
      map_smul' := fun k p ↦ by simp }
  let Ψ : (AlternatingWord {i : ι // i ≠ i₀} X →₀ K) →ₗ[K] FreeProduct K A X :=
    Finsupp.linearCombination K (altMonomial K b i₀)
  LinearEquiv.ofLinearMap Θ Ψ
    (by
      apply (Finsupp.basisSingleOne : Module.Basis _ K _).ext
      intro w
      simp [Θ, Ψ, vdwLift_altMonomial_single_empty])
    (by
      apply LinearMap.ext_on (altMonomial_span_eq_top K b i₀ hb₀)
      rintro _ ⟨w, rfl⟩
      simp [Θ, Ψ, vdwLift_altMonomial_single_empty])

@[simp]
theorem altWordReprEquiv_apply {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1)
    (p : FreeProduct K A X) :
    altWordReprEquiv K b i₀ hb₀ p =
      vdwLift K b i₀ hb₀ p (Finsupp.single AlternatingWord.empty 1) := by
  rfl

@[simp]
theorem altWordReprEquiv_symm_single {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    (hb₀ : b i₀ = 1) (w : AlternatingWord {i : ι // i ≠ i₀} X) :
    (altWordReprEquiv K b i₀ hb₀).symm (Finsupp.single w 1) = altMonomial K b i₀ w := by
  simp [altWordReprEquiv]

/-- The induced `K`-basis `{m_b(w)}_{w ∈ W(I, X)}` of alternating monomials for
`FreeProduct K A X`. -/
noncomputable def altMonomialBasis {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    (hb₀ : b i₀ = 1) :
    Module.Basis (AlternatingWord {i : ι // i ≠ i₀} X) K (FreeProduct K A X) :=
  Module.Basis.ofRepr (altWordReprEquiv K b i₀ hb₀)

@[simp]
theorem altMonomialBasis_apply {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1)
    (w : AlternatingWord {i : ι // i ≠ i₀} X) :
    altMonomialBasis K b i₀ hb₀ w = altMonomial K b i₀ w := by
  have h := (altMonomialBasis K b i₀ hb₀).repr_symm_single w 1
  rw [one_smul] at h
  rw [← h]
  exact altWordReprEquiv_symm_single K b i₀ hb₀ w

theorem altWordReprEquiv_altMonomial {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    (hb₀ : b i₀ = 1) (w : AlternatingWord {i : ι // i ≠ i₀} X) :
    altWordReprEquiv K b i₀ hb₀ (altMonomial K b i₀ w) = Finsupp.single w 1 := by
  simpa [altMonomialBasis] using (altMonomialBasis K b i₀ hb₀).repr_self w

/-- The induced `K`-basis `{M_b(t)}_{t ∈ T(ι, X)}` of alternating tuple monomials for
`FreeProduct K A X`. -/
noncomputable def altTupleBasis {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι)
    (hb₀ : b i₀ = 1) :
    Module.Basis (AlternatingTuple ι X) K (FreeProduct K A X) := by
  classical
  exact (altMonomialBasis K b i₀ hb₀).reindex (alternatingTupleEquivWord i₀).symm

@[simp]
theorem altTupleBasis_apply {ι : Type u₁} (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1)
    (t : AlternatingTuple ι X) :
    altTupleBasis K b i₀ hb₀ t = altTupleMonomial K b t := by
  classical
  unfold altTupleBasis
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, altMonomialBasis_apply,
    altMonomial_alternatingTupleEquivWord K hb₀]

end VanDerWaerden

/-! ### Direct Summands, Factor Intersection, and Noncommutative Separation -/

section DirectSumAndIntersection

variable (K : Type u) {A : Type v} {X : Type w} {ι : Type u₁}
variable [CommSemiring K] [Semiring A] [Algebra K A]

/-- If `A` admits a `K`-basis containing `1`, then `algebraMap K A : K →+* A` is injective. -/
theorem algebraMap_injective_of_basis_one (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1) :
    Function.Injective (algebraMap K A) := by
  intro k₁ k₂ hk
  have h1 : algebraMap K A k₁ = k₁ • b i₀ := by rw [hb₀, Algebra.algebraMap_eq_smul_one]
  have h2 : algebraMap K A k₂ = k₂ • b i₀ := by rw [hb₀, Algebra.algebraMap_eq_smul_one]
  have hrepr : b.repr (k₁ • b i₀) = b.repr (k₂ • b i₀) := by rw [← h1, ← h2, hk]
  simp only [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at hrepr
  exact Finsupp.single_injective i₀ hrepr

/-- If `A` admits a `K`-basis containing `1`, then `iotaX K A X` is injective. -/
theorem iotaX_injective_of_basis_one (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1) :
    Function.Injective (iotaX K A X) :=
  (iotaX_injective_iff (K := K) (A := A) (ι := X)).mpr
    (algebraMap_injective_of_basis_one K b i₀ hb₀)

private theorem isCompl_span_basis_subset {S : Type*} {M : Type*} [AddCommMonoid M] [Module K M]
    (B : Module.Basis S K M) (p : S → Prop) :
    IsCompl (Submodule.span K (B '' {s | p s})) (Submodule.span K (B '' {s | ¬ p s})) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    have h1 : ∀ s, ¬ p s → B.repr x s = 0 := by
      have hsub : Submodule.span K (B '' {s | p s}) ≤
          LinearMap.ker (Finsupp.lsubtypeDomain {s | ¬ p s} ∘ₗ B.repr.toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨s, hs, rfl⟩
        ext t
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          Module.Basis.repr_self, Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply,
          Finsupp.zero_apply]
        have hts : s ≠ t.val := fun h ↦ t.property (h ▸ hs)
        simp [hts]
      intro s hs
      have hmem := hsub hx1
      rw [LinearMap.mem_ker] at hmem
      exact DFunLike.congr_fun hmem ⟨s, hs⟩
    have h2 : ∀ s, p s → B.repr x s = 0 := by
      have hsub : Submodule.span K (B '' {s | ¬ p s}) ≤
          LinearMap.ker (Finsupp.lsubtypeDomain {s | p s} ∘ₗ B.repr.toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨s, hs, rfl⟩
        ext t
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          Module.Basis.repr_self, Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply,
          Finsupp.zero_apply]
        have hts : s ≠ t.val := fun h ↦ hs (h ▸ t.property)
        simp [hts]
      intro s hs
      have hmem := hsub hx2
      rw [LinearMap.mem_ker] at hmem
      exact DFunLike.congr_fun hmem ⟨s, hs⟩
    apply B.repr.injective
    ext s
    by_cases hs : p s
    · simp [h2 s hs]
    · simp [h1 s hs]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hsum : Submodule.span K (B '' {s | p s}) ⊔ Submodule.span K (B '' {s | ¬ p s}) =
        Submodule.span K (B '' Set.univ) := by
      rw [← Submodule.span_union, ← Set.image_union]
      congr 2
      ext s
      simp [em]
    rw [hsum, Set.image_univ, B.span_eq]
    trivial

private theorem range_iotaA_eq_span (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1) :
    LinearMap.range (iotaA K A X).toLinearMap =
      Submodule.span K (altMonomialBasis (X := X) K b i₀ hb₀ ''
        {w | w = AlternatingWord.empty ∨
          ∃ i : {i : ι // i ≠ i₀}, w = AlternatingWord.singleLeft i}) := by
  classical
  have h1 : LinearMap.range (iotaA K A X).toLinearMap =
      Submodule.span K (Set.range fun j : ι ↦ iotaA K A X (b j)) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [h1]
  congr 1
  ext p
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i₀
    · refine ⟨AlternatingWord.empty, Or.inl rfl, ?_⟩
      simp [hj, hb₀]
    · refine ⟨AlternatingWord.singleLeft ⟨j, hj⟩, Or.inr ⟨⟨j, hj⟩, rfl⟩, ?_⟩
      simp
  · rintro ⟨w, rfl | ⟨i, rfl⟩, rfl⟩
    · exact ⟨i₀, by simp [hb₀]⟩
    · exact ⟨i.val, by simp⟩

private theorem range_iotaX_eq_span (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1) :
    LinearMap.range (iotaX K A X).toLinearMap =
      Submodule.span K (altMonomialBasis (X := X) K b i₀ hb₀ ''
        {w | ∃ u : FreeMonoid X, w = AlternatingWord.wordRight u}) := by
  have h1 : LinearMap.range (iotaX K A X).toLinearMap =
      Submodule.span K (Set.range fun u : FreeMonoid X ↦
        iotaX K A X (FreeMonoid.lift (_root_.FreeAlgebra.ι K) u)) := by
    rw [LinearMap.range_eq_map, ← (_root_.FreeAlgebra.basisFreeMonoid K X).span_eq,
      Submodule.map_span, ← Set.range_comp]
    congr 1
    ext p
    simp [_root_.FreeAlgebra.basisFreeMonoid_apply]
  rw [h1]
  congr 1
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨AlternatingWord.wordRight u, ⟨u, rfl⟩, by simp⟩
  · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, by simp⟩

/-- The image of `iotaA K A X` is a `K`-module direct summand of `FreeProduct K A X`. -/
theorem exists_isCompl_range_iotaA (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1) :
    ∃ Q : Submodule K (FreeProduct K A X),
      IsCompl (LinearMap.range (iotaA K A X).toLinearMap) Q := by
  rw [range_iotaA_eq_span K b i₀ hb₀]
  exact ⟨_, isCompl_span_basis_subset K (altMonomialBasis (X := X) K b i₀ hb₀) _⟩

/-- The image of `iotaX K A X` is a `K`-module direct summand of `FreeProduct K A X`. -/
theorem exists_isCompl_range_iotaX (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1) :
    ∃ Q : Submodule K (FreeProduct K A X),
      IsCompl (LinearMap.range (iotaX K A X).toLinearMap) Q := by
  rw [range_iotaX_eq_span K b i₀ hb₀]
  exact ⟨_, isCompl_span_basis_subset K (altMonomialBasis (X := X) K b i₀ hb₀) _⟩

/-- The intersection of the images of `iotaA K A X` and `iotaX K A X` is `K · 1`. -/
theorem range_iotaA_inter_range_iotaX (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1) :
    Set.range (iotaA K A X) ∩ Set.range (iotaX K A X) =
      Set.range (algebraMap K (FreeProduct K A X)) := by
  classical
  ext z
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨p, hp⟩⟩
    let B := altMonomialBasis (X := X) K b i₀ hb₀
    have ha_rep : iotaA K A X a =
        b.repr a i₀ • B AlternatingWord.empty +
          ((b.repr a).erase i₀).sum fun j c ↦
            if hj : j = i₀ then 0 else c • B (AlternatingWord.singleLeft ⟨j, hj⟩) := by
      have ha_orig := b.linearCombination_repr a
      conv_lhs => rw [← ha_orig, Finsupp.linearCombination_apply, map_finsuppSum]
      rw [← Finsupp.add_sum_erase' (b.repr a) i₀ (fun j c ↦ iotaA K A X (c • b j))]
      · congr 1
        · simp only [B, map_smul, hb₀, map_one, altMonomialBasis_apply, altMonomial_empty]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ i₀ := by
            intro h
            subst h
            simp at hj
          simp only [B, hne, ↓reduceDIte, map_smul, altMonomialBasis_apply, altMonomial_singleLeft]
      · intro j
        simp
    have hp_rep : iotaX K A X p =
        ((_root_.FreeAlgebra.basisFreeMonoid K X).repr p).sum fun u c ↦
          c • B (AlternatingWord.wordRight u) := by
      have hp_orig := (_root_.FreeAlgebra.basisFreeMonoid K X).linearCombination_repr p
      conv_lhs => rw [← hp_orig, Finsupp.linearCombination_apply, map_finsuppSum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [B, _root_.FreeAlgebra.basisFreeMonoid_apply, map_smul, altMonomialBasis_apply,
        altMonomial_wordRight]
    have hcoeff : ∀ (j : ι) (hj : j ≠ i₀),
        B.repr (iotaA K A X a) (AlternatingWord.singleLeft ⟨j, hj⟩) = b.repr a j := by
      intro j hj
      rw [ha_rep, map_add, map_smul, B.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (by
          intro h
          have := congrArg AlternatingWord.toList h
          simp at this),
        smul_zero, zero_add, Finsupp.sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finset.sum_eq_single j]
      · simp [hj, B.repr_self]
      · intro l _ hlj
        by_cases hl : l = i₀
        · simp [hl]
        · have hne : AlternatingWord.singleLeft (⟨l, hl⟩ : {i : ι // i ≠ i₀}) ≠
              AlternatingWord.singleLeft (X := X) ⟨j, hj⟩ := by
            intro h
            exact hlj (congrArg Subtype.val (AlternatingWord.singleLeft_injective h))
          simp only [hl, ↓reduceDIte, map_smul, B.repr_self, Finsupp.smul_apply,
            Finsupp.erase_ne hl, Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · intro hj_supp
        simp [Finsupp.notMem_support_iff.mp hj_supp]
    have hcoeffX : ∀ (j : ι) (hj : j ≠ i₀),
        B.repr (iotaX K A X p) (AlternatingWord.singleLeft ⟨j, hj⟩) = 0 := by
      intro j hj
      rw [hp_rep, Finsupp.sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne
        (AlternatingWord.singleLeft_ne_wordRight (⟨j, hj⟩ : {i : ι // i ≠ i₀}) u), smul_zero]
    have hzero : ∀ j : ι, j ≠ i₀ → b.repr a j = 0 := by
      intro j hj
      rw [← hcoeff j hj, ← hp, hcoeffX j hj]
    have ha_eq : a = algebraMap K A (b.repr a i₀) := by
      have ha_orig := b.linearCombination_repr a
      conv_lhs => rw [← ha_orig, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Finset.sum_eq_single i₀]
      · rw [hb₀, Algebra.algebraMap_eq_smul_one]
      · intro j _ hj
        rw [hzero j hj, zero_smul]
      · intro hi₀
        simp [Finsupp.notMem_support_iff.mp hi₀]
    exact ⟨b.repr a i₀, by rw [← iotaA_algebraMap, ← ha_eq]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨algebraMap K A k, iotaA_algebraMap K A X k⟩,
      ⟨algebraMap K (_root_.FreeAlgebra K X) k,
        (iotaA_algebraMap_eq_iotaX K A X k).symm.trans (iotaA_algebraMap K A X k)⟩⟩

/-- Noncommutative separation between a non-identity basis element `b i` (`i ≠ i₀`) and any
indeterminate `X K A x` when `K` is nontrivial. -/
theorem iotaA_basis_mul_X_ne [Nontrivial K] (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1)
    {i : ι} (hi : i ≠ i₀) (x : X) :
    iotaA K A X (b i) * FreeProduct.X K A x ≠ FreeProduct.X K A x * iotaA K A X (b i) := by
  classical
  let w₁ : AlternatingWord {j : ι // j ≠ i₀} X :=
    AlternatingWord.consLeft ⟨i, hi⟩ (AlternatingWord.consRight x AlternatingWord.empty) (by simp)
  let w₂ : AlternatingWord {j : ι // j ≠ i₀} X :=
    AlternatingWord.consRight x (AlternatingWord.singleLeft ⟨i, hi⟩)
  have hw₁ : altMonomial K b i₀ w₁ = iotaA K A X (b i) * FreeProduct.X K A x := by
    simp [w₁]
  have hw₂ : altMonomial K b i₀ w₂ = FreeProduct.X K A x * iotaA K A X (b i) := by
    simp [w₂]
  intro heq
  rw [← hw₁, ← hw₂] at heq
  have hrepr := congrArg (fun p ↦ (altWordReprEquiv K b i₀ hb₀ p) w₁) heq
  rw [altWordReprEquiv_altMonomial, altWordReprEquiv_altMonomial] at hrepr
  have hne : w₂ ≠ w₁ := by
    intro h
    have := congrArg AlternatingWord.toList h
    simp [w₁, w₂] at this
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm] at hrepr
  exact one_ne_zero hrepr

/-- Noncommutative separation between distinct indeterminates `X K A x` and `X K A y` when `K`
is nontrivial (assuming `A` admits a `K`-basis containing `1`). -/
theorem X_mul_X_ne_comm [Nontrivial K] (b : Module.Basis ι K A) (i₀ : ι) (hb₀ : b i₀ = 1)
    {x y : X} (hxy : x ≠ y) :
    FreeProduct.X K A x * FreeProduct.X K A y ≠ FreeProduct.X K A y * FreeProduct.X K A x := by
  classical
  let w₁ : AlternatingWord {j : ι // j ≠ i₀} X :=
    AlternatingWord.consRight x (AlternatingWord.consRight y AlternatingWord.empty)
  let w₂ : AlternatingWord {j : ι // j ≠ i₀} X :=
    AlternatingWord.consRight y (AlternatingWord.consRight x AlternatingWord.empty)
  have hw₁ : altMonomial K b i₀ w₁ = FreeProduct.X K A x * FreeProduct.X K A y := by
    simp [w₁]
  have hw₂ : altMonomial K b i₀ w₂ = FreeProduct.X K A y * FreeProduct.X K A x := by
    simp [w₂]
  intro heq
  rw [← hw₁, ← hw₂] at heq
  have hrepr := congrArg (fun p ↦ (altWordReprEquiv K b i₀ hb₀ p) w₁) heq
  rw [altWordReprEquiv_altMonomial, altWordReprEquiv_altMonomial] at hrepr
  have hne : w₂ ≠ w₁ := by
    intro h
    have := congrArg AlternatingWord.toList h
    simp [w₁, w₂, hxy.symm] at this
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm] at hrepr
  exact one_ne_zero hrepr

end DirectSumAndIntersection

/-! ### Specializations to Algebras over a Field and Division Rings -/

section FieldAndDivisionRing

/-- In any nontrivial `K`-algebra `A` over a field `K`, the singleton `{1}` is `K`-linearly
independent. -/
theorem linearIndepOn_singleton_one {K : Type u} {A : Type v}
    [Field K] [Semiring A] [Algebra K A] [Nontrivial A] :
    LinearIndepOn K id ({(1 : A)} : Set A) := by
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup K
  exact LinearIndepOn.singleton (one_ne_zero : (1 : A) ≠ 0)

/-- Every nontrivial unital associative algebra `A` over a field `K` admits a `K`-basis
containing `1`. -/
theorem exists_basis_one_mem {K : Type u} {A : Type v}
    [Field K] [Semiring A] [Algebra K A] [Nontrivial A] :
    ∃ (ι : Type v) (b : Module.Basis ι K A) (i₀ : ι), b i₀ = 1 := by
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup K
  have hli : LinearIndepOn K id ({(1 : A)} : Set A) :=
    LinearIndepOn.singleton (one_ne_zero : (1 : A) ≠ 0)
  let b := Module.Basis.extend hli
  have h1 : (1 : A) ∈ hli.extend (Set.subset_univ {(1 : A)}) :=
    hli.subset_extend (Set.subset_univ {(1 : A)}) rfl
  refine ⟨_, b, ⟨(1 : A), h1⟩, ?_⟩
  exact Module.Basis.extend_apply_self hli ⟨(1 : A), h1⟩

/-- Every nontrivial unital associative algebra `A` over a field `K` yields an induced
`K`-basis of alternating monomials for `FreeProduct K A X`. -/
theorem exists_altMonomialBasis_of_field {K : Type u} {A : Type v} (X : Type w)
    [Field K] [Semiring A] [Algebra K A] [Nontrivial A] :
    ∃ (ι : Type v) (b : Module.Basis ι K A) (i₀ : ι)
      (B : Module.Basis (AlternatingWord {i : ι // i ≠ i₀} X) K (FreeProduct K A X)),
      ∀ w, B w = altMonomial K b i₀ w := by
  obtain ⟨ι, b, i₀, hb₀⟩ := exists_basis_one_mem (K := K) (A := A)
  exact ⟨ι, b, i₀, altMonomialBasis K b i₀ hb₀, altMonomialBasis_apply K b i₀ hb₀⟩

/-- Any division ring `D` admits a `Subring.center D`-basis containing `1`. -/
theorem exists_basis_one_mem_center (D : Type v) [DivisionRing D] :
    ∃ (ι : Type v) (b : Module.Basis ι (Subring.center D) D) (i₀ : ι), b i₀ = 1 :=
  exists_basis_one_mem (K := Subring.center D) (A := D)

/-- Any division ring `D` yields an induced `Subring.center D`-basis of alternating monomials for
`FreeProduct (Subring.center D) D X`. -/
theorem exists_altMonomialBasis_center (D : Type v) [DivisionRing D] (X : Type w) :
    ∃ (ι : Type v) (b : Module.Basis ι (Subring.center D) D) (i₀ : ι)
      (B : Module.Basis (AlternatingWord {i : ι // i ≠ i₀} X) (Subring.center D)
        (FreeProduct (Subring.center D) D X)),
      ∀ w, B w = altMonomial (Subring.center D) b i₀ w :=
  exists_altMonomialBasis_of_field (K := Subring.center D) (A := D) X

/-- Ring isomorphism `K ≃+* Subring.center D` whenever `algebraMap K D` is injective with image
`Subring.center D`. -/
noncomputable def centerEquivOfRangeEq {K : Type u} {D : Type v}
    [CommRing K] [DivisionRing D] [Algebra K D]
    (hinj : Function.Injective (algebraMap K D))
    (hrange : Set.range (algebraMap K D) = (Subring.center D : Set D)) :
    K ≃+* Subring.center D :=
  RingEquiv.ofBijective
    ({ toFun := fun k ↦ ⟨algebraMap K D k, by
        have hk : algebraMap K D k ∈ Set.range (algebraMap K D) := ⟨k, rfl⟩
        rwa [hrange] at hk⟩
       map_one' := Subtype.ext (map_one (algebraMap K D))
       map_mul' := fun k₁ k₂ ↦ Subtype.ext (map_mul (algebraMap K D) k₁ k₂)
       map_zero' := Subtype.ext (map_zero (algebraMap K D))
       map_add' := fun k₁ k₂ ↦ Subtype.ext (map_add (algebraMap K D) k₁ k₂) } :
      K →+* Subring.center D)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun z ↦ by
      have hz : (z : D) ∈ Set.range (algebraMap K D) := by
        rw [hrange]
        exact z.property
      rcases hz with ⟨k, hk⟩
      exact ⟨k, Subtype.ext hk⟩⟩

/-- If `K` is a commutative ring acting on a division ring `D` via an injective structure map
`algebraMap K D` whose range equals `Subring.center D`, then `K` satisfies `IsField K`. -/
theorem isField_of_range_eq_center {K : Type u} {D : Type v}
    [CommRing K] [DivisionRing D] [Algebra K D]
    (hinj : Function.Injective (algebraMap K D))
    (hrange : Set.range (algebraMap K D) = (Subring.center D : Set D)) :
    IsField K := by
  let e := centerEquivOfRangeEq hinj hrange
  refine ⟨⟨0, 1, fun h ↦
    (zero_ne_one : (0 : Subring.center D) ≠ 1) (by simpa [e] using congrArg e h)⟩,
    mul_comm, fun {k} hk ↦ ?_⟩
  have hek : e k ≠ 0 := fun h ↦ hk (e.injective (h.trans (map_zero e).symm))
  refine ⟨e.symm (e k)⁻¹, ?_⟩
  apply e.injective
  rw [map_mul, e.apply_symm_apply, mul_inv_cancel₀ hek, map_one]

/-- If `K` is a commutative ring acting on a division ring `D` via an injective structure map
`algebraMap K D` whose range equals `Subring.center D`, then `1 : D` extends to a `K`-basis of
`D`. -/
theorem exists_basis_one_mem_of_center {K : Type u} {D : Type v}
    [CommRing K] [DivisionRing D] [Algebra K D]
    (hinj : Function.Injective (algebraMap K D))
    (hrange : Set.range (algebraMap K D) = (Subring.center D : Set D)) :
    ∃ (ι : Type v) (b : Module.Basis ι K D) (i₀ : ι), b i₀ = 1 := by
  obtain ⟨ι, bC, i₀, hb₀⟩ := exists_basis_one_mem_center D
  let e := centerEquivOfRangeEq hinj hrange
  let reprK : D ≃ₗ[K] (ι →₀ K) :=
    { toFun := fun d ↦ (bC.repr d).mapRange e.symm (map_zero e.symm)
      invFun := fun f ↦ bC.repr.symm (f.mapRange e (map_zero e))
      map_add' := fun d₁ d₂ ↦ by
        ext i
        simp [map_add]
      map_smul' := fun k d ↦ by
        ext i
        have hsmul : k • d = e k • d := by
          rw [Algebra.smul_def, Algebra.smul_def]
          rfl
        rw [hsmul, map_smul]
        simp [map_mul]
      left_inv := fun d ↦ by
        dsimp only
        have heq : ((bC.repr d).mapRange e.symm (map_zero e.symm)).mapRange e (map_zero e) =
            bC.repr d := by
          ext i
          simp
        rw [heq, bC.repr.symm_apply_apply]
      right_inv := fun f ↦ by
        ext i
        simp }
  refine ⟨ι, Module.Basis.ofRepr reprK, i₀, ?_⟩
  have h1 := (Module.Basis.ofRepr reprK).repr_symm_single i₀ 1
  rw [one_smul] at h1
  rw [← h1]
  change bC.repr.symm ((Finsupp.single i₀ (1 : K)).mapRange e (map_zero e)) = 1
  rw [Finsupp.mapRange_single, map_one, bC.repr_symm_single, one_smul, hb₀]

/-- If `K` is a commutative ring acting on a division ring `D` via an injective structure map
`algebraMap K D` whose range equals `Subring.center D`, then `FreeProduct K D X` admits an
induced `K`-basis of alternating monomials. -/
theorem exists_altMonomialBasis_of_center {K : Type u} {D : Type v} (X : Type w)
    [CommRing K] [DivisionRing D] [Algebra K D]
    (hinj : Function.Injective (algebraMap K D))
    (hrange : Set.range (algebraMap K D) = (Subring.center D : Set D)) :
    ∃ (ι : Type v) (b : Module.Basis ι K D) (i₀ : ι)
      (B : Module.Basis (AlternatingWord {i : ι // i ≠ i₀} X) K (FreeProduct K D X)),
      ∀ w, B w = altMonomial K b i₀ w := by
  obtain ⟨ι, b, i₀, hb₀⟩ := exists_basis_one_mem_of_center hinj hrange
  exact ⟨ι, b, i₀, altMonomialBasis K b i₀ hb₀, altMonomialBasis_apply K b i₀ hb₀⟩

end FieldAndDivisionRing

/-! ### Non-Vacuity Example -/

example :
    (iotaA ℚ (ℚ × ℚ) Bool (1, 0) * FreeProduct.X ℚ (ℚ × ℚ) true :
      FreeProduct ℚ (ℚ × ℚ) Bool) ≠
      FreeProduct.X ℚ (ℚ × ℚ) true * iotaA ℚ (ℚ × ℚ) Bool (1, 0) := by
  let e : (ℚ × ℚ) ≃ₗ[ℚ] (Bool → ℚ) :=
    { toFun := fun p b ↦ if b then p.fst - p.snd else p.snd
      invFun := fun f ↦ (f true + f false, f false)
      map_add' := fun p q ↦ by
        ext b
        cases b
        · simp
        · simp; ring
      map_smul' := fun k p ↦ by
        ext b
        cases b
        · simp
        · simp; ring
      left_inv := fun p ↦ by
        ext <;> simp
      right_inv := fun f ↦ by
        ext b
        cases b <;> simp }
  let b : Module.Basis Bool ℚ (ℚ × ℚ) := Module.Basis.ofEquivFun e
  have hb_false : b false = (1, 1) := by
    apply e.injective
    ext c
    cases c <;> simp [b, e]
  have hb_true : b true = (1, 0) := by
    apply e.injective
    ext c
    cases c <;> simp [b, e]
  rw [← hb_true]
  exact iotaA_basis_mul_X_ne ℚ b false hb_false Bool.false_ne_true.symm true

end PaperLib.FreeAlgebra.FreeProduct
