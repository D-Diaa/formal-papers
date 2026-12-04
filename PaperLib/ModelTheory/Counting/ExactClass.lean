module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.ModelTheory.BackAndForth.QuantifierRank
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import TauCeti.ModelTheory.BackAndForth.PureSet

/-!
# Multidimensional Exact Classes, Wolf's Projection Lemma, and Ultraproduct Bridges

This module develops multidimensional exact classes over arbitrary first-order signatures and
parameter families `M : I → Type w` (`FirstOrder.Language.ClassParamSet`,
`FirstOrder.Language.IsClassDefinable`, `FirstOrder.Language.IsDefinableClassPartition`,
`FirstOrder.Language.fiberCard`, `FirstOrder.Language.IsExactClassForAt`,
`FirstOrder.Language.IsMultidimensionalExactClass`,
`FirstOrder.Language.IsMultidimensionalExactClassPos`, and polynomial specializations
`FirstOrder.Language.IsPolynomialExactClass` and `FirstOrder.Language.twoVarPolySet`), proves
Wolf's projection lemma reducing arbitrary-arity exactness over finite structures to
$1$-variable exactness valued in `Subsemiring.closure R`, establishes ultraproduct germ and finite
first-order transfer theorems (`partitionSentence`, `cardExactFormula`,
`ultraproduct_fiberCard_of_isExactClass`), and supplies `[Nontrivial]` positive and negative
sharpness witnesses.

## Main declarations

- `ClassParamSet`, `IsClassDefinable`, `IsDefinableClassPartition`,
  `isDefinableClassPartition_iff`: parameter spaces $\mathcal{C}(m)$, Boolean closure, and
  finite definable partitions.
- `fiberCard`, `fiberCard_top`, `fiberCard_bot`, `fiberCard_sum_partition`,
  `fiberCard_zero_eq_one_or_zero`, `fiberCard_succ_eq_sum`: fiber cardinalities and splitting laws.
- `IsExactClassForAt`, `isExactClassForAt_iff_exists_partition`, `IsMultidimensionalExactClass`,
  `IsMultidimensionalExactClassPos`, `IsPolynomialExactClass`, `twoVarPolySet`: exactness
  predicates and polynomial evaluation families.
- `IsExactClassForAt.of_oneVar`, `isMultidimensionalExactClass_of_oneVar`,
  `isMultidimensionalExactClassPos_of_oneVar`, `isPolynomialExactClass_of_oneVar`: Wolf's
  projection lemma and polynomial specializations.
- `toFilterGerm`, `partitionSentence`, `cardExactFormula`,
  `ultraproduct_fiberCard_of_isExactClass`, `forall_eventually_cofinite_realize_iff`:
  ultraproduct germ bridges and finite first-order transfer.
- `isPolynomialExactClass_fin_add_two_empty`, `exists_nontrivial_polynomialExactClass`,
  `exists_oneVar_exact_not_twoVar_exact`: `[Nontrivial]` positive and negative sharpness
  witnesses.
-/

@[expose] public section

universe u v w u' uK

namespace FirstOrder.Language

open Filter Set

/-! ### 1. Class Parameter Sets, Definable Partitions, and Fiber Cardinalities -/

section ClassParameterSets

variable {I : Type u'}

/-- The class parameter space $\mathcal{C}(m) = \bigsqcup_{i \in I} M_i^m$ of $m$-tuples across
an indexed class of `L`-structures `M : I → Type w`. -/
abbrev ClassParamSet (M : I → Type w) (m : ℕ) : Type (max u' w) :=
  Σ i : I, Fin m → M i

/-- Definitional unfolding of `ClassParamSet`. -/
theorem classParamSet_def (M : I → Type w) (m : ℕ) :
    ClassParamSet M m = (Σ i : I, Fin m → M i) := rfl

variable (L : Language.{u, v}) (M : I → Type w) [∀ i, L.Structure (M i)]

/-- A subset `S ⊆ ClassParamSet M m` is uniformly class-definable in `L` if some `L`-formula
`ψ : L.Formula (Fin m)` cuts out `S` in every fiber `M i`. -/
def IsClassDefinable {m : ℕ} (S : Set (ClassParamSet M m)) : Prop :=
  ∃ ψ : L.Formula (Fin m), ∀ (i : I) (a : Fin m → M i),
    (⟨i, a⟩ : ClassParamSet M m) ∈ S ↔ ψ.Realize a

/-- Definitional unfolding of `IsClassDefinable`. -/
theorem isClassDefinable_def {m : ℕ} (S : Set (ClassParamSet M m)) :
    IsClassDefinable L M S ↔
      ∃ ψ : L.Formula (Fin m), ∀ (i : I) (a : Fin m → M i),
        (⟨i, a⟩ : ClassParamSet M m) ∈ S ↔ ψ.Realize a := Iff.rfl

variable {L M}

/-- Characterization of `IsClassDefinable` as equality with `{p | ψ.Realize p.2}`. -/
theorem isClassDefinable_iff {m : ℕ} {S : Set (ClassParamSet M m)} :
    IsClassDefinable L M S ↔
      ∃ ψ : L.Formula (Fin m), S = {p : ClassParamSet M m | ψ.Realize p.2} := by
  refine exists_congr fun ψ ↦ ?_
  simp only [Set.ext_iff, Sigma.forall, Set.mem_ofPred_eq]

/-- The empty subset of `ClassParamSet M m` is class-definable. -/
theorem isClassDefinable_empty {m : ℕ} :
    IsClassDefinable L M (∅ : Set (ClassParamSet M m)) :=
  ⟨⊥, fun _ _ ↦ by simp⟩

/-- The full subset `Set.univ` of `ClassParamSet M m` is class-definable. -/
theorem isClassDefinable_univ {m : ℕ} :
    IsClassDefinable L M (Set.univ : Set (ClassParamSet M m)) :=
  ⟨⊤, fun _ _ ↦ by simp⟩

/-- Complements of class-definable subsets are class-definable. -/
theorem IsClassDefinable.compl {m : ℕ} {S : Set (ClassParamSet M m)}
    (hS : IsClassDefinable L M S) : IsClassDefinable L M Sᶜ :=
  let ⟨ψ, hψ⟩ := hS; ⟨ψ.not, fun i a ↦ by simp [hψ i a]⟩

/-- Intersections of two class-definable subsets are class-definable. -/
theorem IsClassDefinable.inter {m : ℕ} {S T : Set (ClassParamSet M m)}
    (hS : IsClassDefinable L M S) (hT : IsClassDefinable L M T) :
    IsClassDefinable L M (S ∩ T) :=
  let ⟨ψ₁, h₁⟩ := hS; let ⟨ψ₂, h₂⟩ := hT
  ⟨ψ₁ ⊓ ψ₂, fun i a ↦ by simp [h₁ i a, h₂ i a]⟩

/-- Unions of two class-definable subsets are class-definable. -/
theorem IsClassDefinable.union {m : ℕ} {S T : Set (ClassParamSet M m)}
    (hS : IsClassDefinable L M S) (hT : IsClassDefinable L M T) :
    IsClassDefinable L M (S ∪ T) :=
  let ⟨ψ₁, h₁⟩ := hS; let ⟨ψ₂, h₂⟩ := hT
  ⟨ψ₁ ⊔ ψ₂, fun i a ↦ by simp [h₁ i a, h₂ i a]⟩

/-- Set differences of class-definable subsets are class-definable. -/
theorem IsClassDefinable.sdiff {m : ℕ} {S T : Set (ClassParamSet M m)}
    (hS : IsClassDefinable L M S) (hT : IsClassDefinable L M T) :
    IsClassDefinable L M (S \ T) :=
  hS.inter hT.compl

variable (L M)

/-- A finite set `Φ` of subsets of `ClassParamSet M m` is a definable class partition if every
part is class-definable, the parts are pairwise disjoint, and their union is `Set.univ`. -/
def IsDefinableClassPartition {m : ℕ} (Φ : Finset (Set (ClassParamSet M m))) : Prop :=
  (∀ π ∈ Φ, IsClassDefinable L M π) ∧
    (Φ : Set (Set (ClassParamSet M m))).PairwiseDisjoint id ∧ (⋃ π ∈ Φ, π) = Set.univ

/-- Definitional unfolding of `IsDefinableClassPartition`. -/
theorem isDefinableClassPartition_def {m : ℕ} (Φ : Finset (Set (ClassParamSet M m))) :
    IsDefinableClassPartition L M Φ ↔
      (∀ π ∈ Φ, IsClassDefinable L M π) ∧
        (Φ : Set (Set (ClassParamSet M m))).PairwiseDisjoint id ∧
        (⋃ π ∈ Φ, π) = Set.univ := Iff.rfl

variable {L M}

/-- Characterization of `IsDefinableClassPartition` via unique membership of every `(i, a)`. -/
theorem isDefinableClassPartition_iff {m : ℕ} {Φ : Finset (Set (ClassParamSet M m))} :
    IsDefinableClassPartition L M Φ ↔
      (∀ π ∈ Φ, IsClassDefinable L M π) ∧
        ∀ (i : I) (a : Fin m → M i),
          ∃! π, π ∈ Φ ∧ (⟨i, a⟩ : ClassParamSet M m) ∈ π := by
  constructor
  · rintro ⟨hdef, hdisj, huniv⟩
    refine ⟨hdef, fun i a ↦ ?_⟩
    have hmem : (⟨i, a⟩ : ClassParamSet M m) ∈ ⋃ π ∈ Φ, π := by rw [huniv]; trivial
    rcases Set.mem_iUnion₂.1 hmem with ⟨π, hπ, hia⟩
    refine ⟨π, ⟨hπ, hia⟩, fun π' ⟨hπ', hia'⟩ ↦ ?_⟩
    by_contra hne
    exact (hdisj hπ' hπ hne).le_bot ⟨hia', hia⟩
  · rintro ⟨hdef, huniq⟩
    refine ⟨hdef, fun π₁ hπ₁ π₂ hπ₂ hne ↦ Set.disjoint_left.2 fun ⟨i, a⟩ h₁ h₂ ↦
      hne ((huniq i a).unique ⟨hπ₁, h₁⟩ ⟨hπ₂, h₂⟩), ?_⟩
    ext ⟨i, a⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact let ⟨π, hπ⟩ := (huniq i a).exists; ⟨π, hπ.1, hπ.2⟩

/-- Extracting the unique part of a definable class partition containing `⟨i, a⟩`. -/
theorem IsDefinableClassPartition.existsUnique_mem {m : ℕ}
    {Φ : Finset (Set (ClassParamSet M m))} (hΦ : IsDefinableClassPartition L M Φ)
    (i : I) (a : Fin m → M i) :
    ∃! π, π ∈ Φ ∧ (⟨i, a⟩ : ClassParamSet M m) ∈ π :=
  (isDefinableClassPartition_iff.1 hΦ).2 i a

/-- The common refinement of two definable class partitions is a definable class partition. -/
theorem IsDefinableClassPartition.inter {m : ℕ}
    {Φ₁ Φ₂ : Finset (Set (ClassParamSet M m))}
    (hΦ₁ : IsDefinableClassPartition L M Φ₁) (hΦ₂ : IsDefinableClassPartition L M Φ₂) :
    IsDefinableClassPartition L M (Finset.image₂ (· ∩ ·) Φ₁ Φ₂) := by
  classical
  rw [isDefinableClassPartition_iff]
  refine ⟨fun π hπ ↦ ?_, fun i a ↦ ?_⟩
  · rcases Finset.mem_image₂.1 hπ with ⟨π₁, hπ₁, π₂, hπ₂, rfl⟩
    exact ((isDefinableClassPartition_iff.1 hΦ₁).1 π₁ hπ₁).inter
      ((isDefinableClassPartition_iff.1 hΦ₂).1 π₂ hπ₂)
  · obtain ⟨π₁, ⟨hπ₁, ha₁⟩, hu₁⟩ := hΦ₁.existsUnique_mem i a
    obtain ⟨π₂, ⟨hπ₂, ha₂⟩, hu₂⟩ := hΦ₂.existsUnique_mem i a
    refine ⟨π₁ ∩ π₂, ⟨Finset.mem_image₂_of_mem hπ₁ hπ₂, ⟨ha₁, ha₂⟩⟩, fun π' ⟨hπ', ha'⟩ ↦ ?_⟩
    rcases Finset.mem_image₂.1 hπ' with ⟨π₁', hπ₁', π₂', hπ₂', rfl⟩
    rw [hu₁ π₁' ⟨hπ₁', ha'.1⟩, hu₂ π₂' ⟨hπ₂', ha'.2⟩]

end ClassParameterSets

section FiberCard

variable {L : Language.{u, v}}

/-- Cardinality of the solution fiber `{x : Fin n → M | φ.Realize (Sum.elim x a)}` inside `M^n`.
Evaluates to `0` when the fiber is infinite. -/
noncomputable def fiberCard {M : Type w} [L.Structure M] {n m : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin m)) (a : Fin m → M) : ℕ :=
  Nat.card {x : Fin n → M | φ.Realize (Sum.elim x a)}

/-- Definitional unfolding of `fiberCard`. -/
theorem fiberCard_def {M : Type w} [L.Structure M] {n m : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin m)) (a : Fin m → M) :
    fiberCard (M := M) φ a = Nat.card {x : Fin n → M | φ.Realize (Sum.elim x a)} := rfl

/-- Fiber cardinalities agree whenever the underlying realized subsets of `Fin n → M` agree. -/
theorem fiberCard_congr {M : Type w} [L.Structure M] {n m : ℕ}
    {φ ψ : L.Formula (Fin n ⊕ Fin m)} {a b : Fin m → M}
    (h : ∀ x : Fin n → M, φ.Realize (Sum.elim x a) ↔ ψ.Realize (Sum.elim x b)) :
    fiberCard (M := M) φ a = fiberCard (M := M) ψ b :=
  Nat.card_congr (_root_.Equiv.subtypeEquivRight h)

/-- The bottom formula has empty solution fiber, hence `fiberCard = 0`. -/
@[simp, grind =]
theorem fiberCard_bot {M : Type w} [L.Structure M] {n m : ℕ} (a : Fin m → M) :
    fiberCard (M := M) (⊥ : L.Formula (Fin n ⊕ Fin m)) a = 0 := by
  have : IsEmpty {x : Fin n → M | (⊥ : L.Formula (Fin n ⊕ Fin m)).Realize (Sum.elim x a)} :=
    ⟨fun ⟨_, hx⟩ ↦ hx⟩
  simp [fiberCard]

/-- The top formula cuts out all of `Fin n → M`, so its fiber cardinality is `(Nat.card M) ^ n`. -/
@[simp, grind =]
theorem fiberCard_top {M : Type w} [L.Structure M] {n m : ℕ} (a : Fin m → M) :
    fiberCard (M := M) (⊤ : L.Formula (Fin n ⊕ Fin m)) a = Nat.card M ^ n := by
  have hsub : {x : Fin n → M | (⊤ : L.Formula (Fin n ⊕ Fin m)).Realize (Sum.elim x a)} =
      Set.univ := by ext x; simp
  rw [fiberCard, hsub, Nat.card_univ, Nat.card_fun, Nat.card_fin]

/-- In any finite structure `M`, `fiberCard φ a ≤ (Nat.card M) ^ n`. -/
theorem fiberCard_le_card_fun {M : Type w} [L.Structure M] [Finite M] {n m : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin m)) (a : Fin m → M) :
    fiberCard (M := M) φ a ≤ Nat.card M ^ n := by
  rw [fiberCard]
  refine (Nat.card_mono Set.finite_univ (Set.subset_univ _)).trans_eq ?_
  rw [Nat.card_univ, Nat.card_fun, Nat.card_fin]

/-- When `n = 0`, `fiberCard φ a` is `1` if `φ` holds at `(Fin.elim0, a)` and `0` otherwise. -/
theorem fiberCard_zero_ite {M : Type w} [L.Structure M] {m : ℕ}
    (φ : L.Formula (Fin 0 ⊕ Fin m)) (a : Fin m → M)
    [Decidable (φ.Realize (Sum.elim Fin.elim0 a))] :
    fiberCard (M := M) φ a = if φ.Realize (Sum.elim Fin.elim0 a) then 1 else 0 := by
  rw [fiberCard]
  by_cases h : φ.Realize (Sum.elim Fin.elim0 a)
  · simp only [h, ↓reduceIte]
    have hne : Nonempty {x : Fin 0 → M | φ.Realize (Sum.elim x a)} := ⟨⟨Fin.elim0, h⟩⟩
    exact Nat.card_unique
  · simp only [h, ↓reduceIte]
    have hem : IsEmpty {x : Fin 0 → M | φ.Realize (Sum.elim x a)} :=
      ⟨fun ⟨x, hx⟩ ↦ h (by rwa [Subsingleton.elim Fin.elim0 x])⟩
    exact Nat.card_of_isEmpty

/-- When `n = 0`, `fiberCard φ a` equals either `1` or `0`. -/
theorem fiberCard_zero_eq_one_or_zero {M : Type w} [L.Structure M] {m : ℕ}
    (φ : L.Formula (Fin 0 ⊕ Fin m)) (a : Fin m → M) :
    fiberCard (M := M) φ a = 1 ∨ fiberCard (M := M) φ a = 0 := by
  classical
  rw [fiberCard_zero_ite]
  by_cases h : φ.Realize (Sum.elim Fin.elim0 a) <;> simp [h]

/-- If a finite family of formulas `ψ : Fin k → L.Formula (Fin n ⊕ Fin m)` partitions `Fin n → M`
with parameter `a`, then `fiberCard φ a` splits as the sum of `fiberCard (φ ⊓ ψ j) a`. -/
theorem fiberCard_sum_partition {M : Type w} [L.Structure M] [Finite M] {n m k : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin m)) (ψ : Fin k → L.Formula (Fin n ⊕ Fin m)) (a : Fin m → M)
    (hpart : ∀ x : Fin n → M, ∃! j : Fin k, (ψ j).Realize (Sum.elim x a)) :
    fiberCard (M := M) φ a = ∑ j : Fin k, fiberCard (M := M) (φ ⊓ ψ j) a := by
  classical
  let e : (Σ j : Fin k, {x : Fin n → M | (φ ⊓ ψ j).Realize (Sum.elim x a)}) ≃
      {x : Fin n → M | φ.Realize (Sum.elim x a)} :=
    { toFun := fun p ↦ ⟨p.2.1, (Formula.realize_inf.1 p.2.2).1⟩
      invFun := fun x ↦
        let j := Classical.choose (hpart x.1).exists
        ⟨j, ⟨x.1, Formula.realize_inf.2 ⟨x.2, Classical.choose_spec (hpart x.1).exists⟩⟩⟩
      left_inv := fun ⟨j, ⟨x, hx⟩⟩ ↦ by
        have huniq := (hpart x).unique
          (Classical.choose_spec (hpart x).exists) (Formula.realize_inf.1 hx).2
        subst huniq; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [fiberCard, ← Nat.card_congr e, Nat.card_sigma]; rfl

/-- Total cardinality partition law: when `ψ` partitions `Fin n → M`, `(Nat.card M) ^ n` equals
the sum of `fiberCard (ψ j) a`. -/
theorem fiberCard_top_sum_partition {M : Type w} [L.Structure M] [Finite M] {n m k : ℕ}
    (ψ : Fin k → L.Formula (Fin n ⊕ Fin m)) (a : Fin m → M)
    (hpart : ∀ x : Fin n → M, ∃! j : Fin k, (ψ j).Realize (Sum.elim x a)) :
    Nat.card M ^ n = ∑ j : Fin k, fiberCard (M := M) (ψ j) a := by
  rw [← fiberCard_top (L := L) (M := M) (n := n) a,
    fiberCard_sum_partition (M := M) ⊤ ψ a hpart]
  refine Finset.sum_congr rfl fun j _ ↦ fiberCard_congr fun x ↦ by simp

/-- Variable-splitting equivalence sending `(Fin (n + 1) ⊕ Fin m)` to `(Fin 1 ⊕ Fin (n + m))`. -/
def succSplitVarEquiv (n m : ℕ) : (Fin (n + 1) ⊕ Fin m) ≃ (Fin 1 ⊕ Fin (n + m)) :=
  (_root_.Equiv.sumCongr (finSumFinEquiv (m := n) (n := 1)).symm (_root_.Equiv.refl (Fin m))).trans
    <| (_root_.Equiv.sumAssoc (Fin n) (Fin 1) (Fin m)).trans <|
      (_root_.Equiv.sumCongr (_root_.Equiv.refl (Fin n))
        (_root_.Equiv.sumComm (Fin 1) (Fin m))).trans <|
        (_root_.Equiv.sumAssoc (Fin n) (Fin m) (Fin 1)).symm.trans <|
          (_root_.Equiv.sumComm (Fin n ⊕ Fin m) (Fin 1)).trans <|
            _root_.Equiv.sumCongr (_root_.Equiv.refl (Fin 1)) (finSumFinEquiv (m := n) (n := m))

@[simp] theorem succSplitVarEquiv_inl_castSucc (n m : ℕ) (y : Fin n) :
    succSplitVarEquiv n m (Sum.inl y.castSucc) = Sum.inr (finSumFinEquiv (Sum.inl y)) := by
  simp [succSplitVarEquiv]

@[simp] theorem succSplitVarEquiv_inl_last (n m : ℕ) :
    succSplitVarEquiv n m (Sum.inl (Fin.last n)) = Sum.inl 0 := by
  simp [succSplitVarEquiv]

@[simp] theorem succSplitVarEquiv_inr (n m : ℕ) (r : Fin m) :
    succSplitVarEquiv n m (Sum.inr r) = Sum.inr (finSumFinEquiv (Sum.inr r)) := by
  simp [succSplitVarEquiv]

/-- Evaluation identity relating `succSplitVarEquiv` to `Fin.snoc`. -/
theorem sumElim_comp_succSplitVarEquiv {M : Type w} {n m : ℕ}
    (z : Fin 1 → M) (y : Fin n → M) (a : Fin m → M) :
    Sum.elim z (Sum.elim y a ∘ finSumFinEquiv.symm) ∘ succSplitVarEquiv n m =
      Sum.elim (Fin.snoc y (z 0)) a := by
  ext s
  rcases s with i | r
  · induction i using Fin.lastCases <;> simp
  · simp

/-- Splitting an `(n + 1)`-dimensional fiber into a sum over `Fin n → M` of `1`-dimensional
fibers parameterized by `(Fin n ⊕ Fin m)`. -/
theorem fiberCard_succ_eq_sum {M : Type w} [L.Structure M] [Fintype M] {n m : ℕ}
    (φ : L.Formula (Fin (n + 1) ⊕ Fin m)) (a : Fin m → M) :
    fiberCard (M := M) φ a =
      ∑ y : Fin n → M,
        fiberCard (M := M) (φ.relabel (succSplitVarEquiv n m))
          (Sum.elim y a ∘ finSumFinEquiv.symm) := by
  classical
  let e : (Σ y : Fin n → M,
      {z : Fin 1 → M | (φ.relabel (succSplitVarEquiv n m)).Realize
        (Sum.elim z (Sum.elim y a ∘ finSumFinEquiv.symm))}) ≃
      {x : Fin (n + 1) → M | φ.Realize (Sum.elim x a)} :=
    { toFun := fun p ↦ ⟨Fin.snoc p.1 (p.2.1 0), by
        change φ.Realize (Sum.elim (Fin.snoc p.1 (p.2.1 0)) a)
        rw [← sumElim_comp_succSplitVarEquiv, ← Formula.realize_relabel]; exact p.2.2⟩
      invFun := fun x ↦ ⟨Fin.init x.1, ⟨fun _ ↦ x.1 (Fin.last n), by
        change (φ.relabel (succSplitVarEquiv n m)).Realize
          (Sum.elim (fun _ ↦ x.1 (Fin.last n)) (Sum.elim (Fin.init x.1) a ∘ finSumFinEquiv.symm))
        rw [Formula.realize_relabel, sumElim_comp_succSplitVarEquiv]
        rw [Fin.snoc_init_self]; exact x.2⟩⟩
      left_inv := fun ⟨y, ⟨z, hz⟩⟩ ↦ by
        have h1 : Fin.init (Fin.snoc (α := fun _ ↦ M) y (z 0)) = y := by simp
        have h2 : (fun _ : Fin 1 ↦ Fin.snoc (α := fun _ ↦ M) y (z 0) (Fin.last n)) = z :=
          funext fun r ↦ by rw [Fin.eq_zero r, Fin.snoc_last]
        have hs_heq : ∀ {y₁ y₂ : Fin n → M} (_ : y₁ = y₂)
            {z₁ : {w : Fin 1 → M | (φ.relabel (succSplitVarEquiv n m)).Realize
              (Sum.elim w (Sum.elim y₁ a ∘ finSumFinEquiv.symm))}}
            {z₂ : {w : Fin 1 → M | (φ.relabel (succSplitVarEquiv n m)).Realize
              (Sum.elim w (Sum.elim y₂ a ∘ finSumFinEquiv.symm))}},
            z₁.1 = z₂.1 → z₁ ≍ z₂ := by
          rintro y₁ _ rfl ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ (rfl : z₁ = z₂); rfl
        exact Sigma.ext h1 (hs_heq h1 h2)
      right_inv := fun ⟨x, _⟩ ↦ by simp }
  rw [fiberCard, ← Nat.card_congr e, Nat.card_sigma]; rfl

end FiberCard

/-! ### 2. Exact Classes, Definable Partitions, and Polynomial Exact Classes -/

section ExactClassDefs

variable {I : Type u'} (L : Language.{u, v}) (M : I → Type w) [∀ i, L.Structure (M i)]
variable {K : Type uK} [Semiring K]

/-- A family `M : I → Type w` is exact at arity `(n, m)` with respect to `R ⊆ (I → K)` if every
formula `φ` in `n + m` variables admits a finite partition `ψ : Fin k → L.Formula (Fin m)` and
functions `h : Fin k → R` recording `(fiberCard (M := M i) φ a : K)` on each piece. -/
def IsExactClassForAt (R : Set (I → K)) (n m : ℕ) : Prop :=
  ∀ φ : L.Formula (Fin n ⊕ Fin m),
    ∃ (k : ℕ) (h : Fin k → I → K) (ψ : Fin k → L.Formula (Fin m)),
      (∀ j, h j ∈ R) ∧
      (∀ (i : I) (a : Fin m → M i), ∃! j, (ψ j).Realize a) ∧
      (∀ (i : I) (a : Fin m → M i) (j : Fin k),
        (ψ j).Realize a → (fiberCard (M := M i) φ a : K) = h j i)

/-- Definitional unfolding of `IsExactClassForAt`. -/
theorem isExactClassForAt_def (R : Set (I → K)) (n m : ℕ) :
    IsExactClassForAt L M R n m ↔
      ∀ φ : L.Formula (Fin n ⊕ Fin m),
        ∃ (k : ℕ) (h : Fin k → I → K) (ψ : Fin k → L.Formula (Fin m)),
          (∀ j, h j ∈ R) ∧
          (∀ (i : I) (a : Fin m → M i), ∃! j, (ψ j).Realize a) ∧
          (∀ (i : I) (a : Fin m → M i) (j : Fin k),
            (ψ j).Realize a → (fiberCard (M := M i) φ a : K) = h j i) := Iff.rfl

/-- Monotonicity of `IsExactClassForAt` in the counting function set `R`. -/
theorem IsExactClassForAt.mono {L : Language.{u, v}} {M : I → Type w} [∀ i, L.Structure (M i)]
    {R R' : Set (I → K)} {n m : ℕ} (hRR' : R ⊆ R') (h : IsExactClassForAt L M R n m) :
    IsExactClassForAt L M R' n m :=
  fun φ ↦ let ⟨k, hfun, ψ, hmem, hpart, hval⟩ := h φ
    ⟨k, hfun, ψ, fun j ↦ hRR' (hmem j), hpart, hval⟩

/-- Equivalence between `IsExactClassForAt` and the definable class partition formulation
(yielding Wolf's definition verbatim when `K = ℕ`). -/
theorem isExactClassForAt_iff_exists_partition (R : Set (I → K)) (n m : ℕ) :
    IsExactClassForAt L M R n m ↔
      ∀ φ : L.Formula (Fin n ⊕ Fin m),
        ∃ Φ : Finset (Set (ClassParamSet M m)),
          IsDefinableClassPartition L M Φ ∧
          ∃ f : Set (ClassParamSet M m) → I → K,
            (∀ π ∈ Φ, f π ∈ R) ∧
            ∀ π ∈ Φ, ∀ (i : I) (a : Fin m → M i),
              (⟨i, a⟩ : ClassParamSet M m) ∈ π →
                (fiberCard (M := M i) φ a : K) = f π i := by
  classical
  constructor
  · intro hExact φ
    obtain ⟨k, hfun, ψ, hmem, hpart, hval⟩ := hExact φ
    let S : Fin k → Set (ClassParamSet M m) := fun j ↦ {p | (ψ j).Realize p.2}
    let Φ : Finset (Set (ClassParamSet M m)) := Finset.image S Finset.univ
    refine ⟨Φ, ?_, ?_⟩
    · rw [isDefinableClassPartition_iff]
      refine ⟨fun π hπ ↦ ?_, fun i a ↦ ?_⟩
      · rcases Finset.mem_image.1 hπ with ⟨j, _, rfl⟩; exact ⟨ψ j, fun _ _ ↦ Iff.rfl⟩
      · obtain ⟨j, hj, hu⟩ := hpart i a
        refine ⟨S j, ⟨Finset.mem_image_of_mem S (Finset.mem_univ j), hj⟩, fun π' ⟨hπ', ha'⟩ ↦ ?_⟩
        rcases Finset.mem_image.1 hπ' with ⟨j', _, rfl⟩; rw [hu j' ha']
    · let f : Set (ClassParamSet M m) → I → K := fun π ↦
        if hπ : ∃ j : Fin k, S j = π then hfun (Classical.choose hπ) else 0
      refine ⟨f, fun π hπ ↦ ?_, fun π hπ i a ha ↦ ?_⟩
      · rcases Finset.mem_image.1 hπ with ⟨j, _, rfl⟩
        have hex : ∃ j' : Fin k, S j' = S j := ⟨j, rfl⟩
        change (if hπ : ∃ j_1, S j_1 = S j then hfun (Classical.choose hπ) else 0) ∈ R
        rw [dite_eq_left hex]; exact hmem (Classical.choose hex)
      · have hex : ∃ j : Fin k, S j = π := by
          rcases Finset.mem_image.1 hπ with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
        change (fiberCard (M := M i) φ a : K) =
          (if hπ : ∃ j, S j = π then hfun (Classical.choose hπ) else 0) i
        rw [dite_eq_left hex]
        have hS : S (Classical.choose hex) = π := Classical.choose_spec hex
        exact hval i a (Classical.choose hex) (by rw [← hS] at ha; exact ha)
  · intro hPart φ
    obtain ⟨Φ, hΦ, f, hfR, hfval⟩ := hPart φ
    let e : Fin Φ.card ≃ Φ := Φ.equivFin.symm
    choose ψ hψ using fun j : Fin Φ.card ↦
      (isDefinableClassPartition_iff.1 hΦ).1 (e j).1 (e j).2
    refine ⟨Φ.card, fun j ↦ f (e j).1, ψ, fun j ↦ hfR (e j).1 (e j).2, fun i a ↦ ?_,
      fun i a j hj ↦ hfval (e j).1 (e j).2 i a ((hψ j i a).2 hj)⟩
    obtain ⟨π, ⟨hπ, ha⟩, hu⟩ := hΦ.existsUnique_mem i a
    refine ⟨e.symm ⟨π, hπ⟩, ?_, fun j' hj' ↦ ?_⟩
    · dsimp only; rw [← hψ (e.symm ⟨π, hπ⟩) i a, _root_.Equiv.apply_symm_apply]; exact ha
    · have heq : (e j').1 = π := hu (e j').1 ⟨(e j').2, (hψ j' i a).2 hj'⟩
      exact e.injective (by rw [_root_.Equiv.apply_symm_apply]; exact Subtype.ext heq)

/-- `M : I → Type w` is a multidimensional exact class with respect to `R ⊆ (I → K)` if it is
exact at all pairs `(n, m)` of object and parameter arities. -/
def IsMultidimensionalExactClass (R : Set (I → K)) : Prop :=
  ∀ n m : ℕ, IsExactClassForAt L M R n m

/-- Definitional unfolding of `IsMultidimensionalExactClass`. -/
theorem isMultidimensionalExactClass_def (R : Set (I → K)) :
    IsMultidimensionalExactClass L M R ↔ ∀ n m : ℕ, IsExactClassForAt L M R n m := Iff.rfl

/-- `M : I → Type w` is a positive-parameter multidimensional exact class with respect to `R` if it
is exact at all arities `(n, m)` with `1 ≤ m`. -/
def IsMultidimensionalExactClassPos (R : Set (I → K)) : Prop :=
  ∀ n m : ℕ, 1 ≤ m → IsExactClassForAt L M R n m

/-- Definitional unfolding of `IsMultidimensionalExactClassPos`. -/
theorem isMultidimensionalExactClassPos_def (R : Set (I → K)) :
    IsMultidimensionalExactClassPos L M R ↔ ∀ n m : ℕ, 1 ≤ m → IsExactClassForAt L M R n m :=
  Iff.rfl

variable {L M}

/-- Monotonicity of `IsMultidimensionalExactClass` in `R`. -/
theorem IsMultidimensionalExactClass.mono {R R' : Set (I → K)} (hRR' : R ⊆ R')
    (h : IsMultidimensionalExactClass L M R) : IsMultidimensionalExactClass L M R' :=
  fun n m ↦ (h n m).mono hRR'

/-- Monotonicity of `IsMultidimensionalExactClassPos` in `R`. -/
theorem IsMultidimensionalExactClassPos.mono {R R' : Set (I → K)} (hRR' : R ⊆ R')
    (h : IsMultidimensionalExactClassPos L M R) : IsMultidimensionalExactClassPos L M R' :=
  fun n m hm ↦ (h n m hm).mono hRR'

/-- Every multidimensional exact class is in particular a positive-parameter exact class. -/
theorem IsMultidimensionalExactClass.toPos {R : Set (I → K)}
    (h : IsMultidimensionalExactClass L M R) : IsMultidimensionalExactClassPos L M R :=
  fun n m _ ↦ h n m

end ExactClassDefs

section PolynomialExactClass

variable {I : Type u'}

/-- Set of functions `I → K` given by evaluating `p ∈ MvPolynomial (Fin d) K` at
`F : I → Fin d → K`. -/
def polyEvalSet {K : Type uK} [CommSemiring K] {d : ℕ} (F : I → Fin d → K) : Set (I → K) :=
  {g : I → K | ∃ p : MvPolynomial (Fin d) K, g = fun i ↦ MvPolynomial.eval (F i) p}

/-- Definitional unfolding of `polyEvalSet`. -/
theorem polyEvalSet_def {K : Type uK} [CommSemiring K] {d : ℕ} (F : I → Fin d → K) :
    polyEvalSet F =
      {g : I → K | ∃ p : MvPolynomial (Fin d) K, g = fun i ↦ MvPolynomial.eval (F i) p} := rfl

/-- Membership characterization for `polyEvalSet`. -/
theorem mem_polyEvalSet_iff {K : Type uK} [CommSemiring K] {d : ℕ} {F : I → Fin d → K}
    {g : I → K} :
    g ∈ polyEvalSet F ↔ ∃ p : MvPolynomial (Fin d) K, g = fun i ↦ MvPolynomial.eval (F i) p :=
  Iff.rfl

/-- Polynomial evaluation functions are closed under semiring operations, so
`Subsemiring.closure (polyEvalSet F)` coincides with `polyEvalSet F`. -/
@[simp]
theorem subsemiringClosure_polyEvalSet {K : Type uK} [CommSemiring K] {d : ℕ}
    (F : I → Fin d → K) :
    (Subsemiring.closure (polyEvalSet F) : Set (I → K)) = polyEvalSet F := by
  refine le_antisymm (fun g hg ↦ ?_) Subsemiring.subset_closure
  induction hg using Subsemiring.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, funext fun i ↦ by simp⟩
  | one => exact ⟨1, funext fun i ↦ by simp⟩
  | add _ _ _ _ hp hq =>
    rcases hp with ⟨p, rfl⟩; rcases hq with ⟨q, rfl⟩; exact ⟨p + q, funext fun i ↦ by simp⟩
  | mul _ _ _ _ hp hq =>
    rcases hp with ⟨p, rfl⟩; rcases hq with ⟨q, rfl⟩; exact ⟨p * q, funext fun i ↦ by simp⟩

/-- Each coordinate invariant `fun i ↦ F i j` belongs to `polyEvalSet F`. -/
theorem coord_mem_polyEvalSet {K : Type uK} [CommSemiring K] {d : ℕ}
    (F : I → Fin d → K) (j : Fin d) :
    (fun i ↦ F i j) ∈ polyEvalSet F :=
  ⟨MvPolynomial.X j, funext fun _ ↦ by simp⟩

/-- Constant functions `fun _ ↦ c` belong to `polyEvalSet F`. -/
theorem const_mem_polyEvalSet {K : Type uK} [CommSemiring K] {d : ℕ}
    (F : I → Fin d → K) (c : K) :
    (fun _ ↦ c) ∈ polyEvalSet F :=
  ⟨MvPolynomial.C c, funext fun _ ↦ by simp⟩

/-- `M : I → Type w` is a polynomial exact class over `K` with invariants `F : I → Fin d → K`
if it is a multidimensional exact class for `polyEvalSet F`. -/
def IsPolynomialExactClass (L : Language.{u, v}) (M : I → Type w) [∀ i, L.Structure (M i)]
    (K : Type uK) [CommSemiring K] {d : ℕ} (F : I → Fin d → K) : Prop :=
  IsMultidimensionalExactClass L M (polyEvalSet F)

/-- Definitional unfolding of `IsPolynomialExactClass`. -/
theorem isPolynomialExactClass_def (L : Language.{u, v}) (M : I → Type w) [∀ i, L.Structure (M i)]
    (K : Type uK) [CommSemiring K] {d : ℕ} (F : I → Fin d → K) :
    IsPolynomialExactClass L M K F ↔ IsMultidimensionalExactClass L M (polyEvalSet F) := Iff.rfl

/-- Unfolded characterization of `IsPolynomialExactClass`. -/
theorem isPolynomialExactClass_iff (L : Language.{u, v}) (M : I → Type w) [∀ i, L.Structure (M i)]
    (K : Type uK) [CommSemiring K] {d : ℕ} (F : I → Fin d → K) :
    IsPolynomialExactClass L M K F ↔
      ∀ (n m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)),
        ∃ (k : ℕ) (p : Fin k → MvPolynomial (Fin d) K) (ψ : Fin k → L.Formula (Fin m)),
          (∀ (i : I) (a : Fin m → M i), ∃! j, (ψ j).Realize a) ∧
          (∀ (i : I) (a : Fin m → M i) (j : Fin k),
            (ψ j).Realize a →
              (fiberCard (M := M i) φ a : K) = MvPolynomial.eval (F i) (p j)) := by
  constructor
  · intro h n m φ; obtain ⟨k, _, ψ, hmem, hpart, hval⟩ := h n m φ
    choose p hp using hmem
    exact ⟨k, p, ψ, hpart, fun i a j hj ↦ (hval i a j hj).trans (congrFun (hp j) i)⟩
  · intro h n m φ; obtain ⟨k, p, ψ, hpart, hval⟩ := h n m φ
    exact ⟨k, fun j i ↦ MvPolynomial.eval (F i) (p j), ψ, fun j ↦ ⟨p j, rfl⟩, hpart, hval⟩

/-- Two-variable integer polynomial evaluation set $\mathbb{Z}[t_1, t_2]$ attached to a pair of
integer-valued invariants `t₁, t₂ : I → ℤ`. -/
def twoVarPolySet (t₁ t₂ : I → ℤ) : Set (I → ℤ) := polyEvalSet (fun i ↦ ![t₁ i, t₂ i])

/-- Definitional unfolding of `twoVarPolySet`. -/
theorem twoVarPolySet_def (t₁ t₂ : I → ℤ) :
    twoVarPolySet t₁ t₂ = polyEvalSet (fun i ↦ ![t₁ i, t₂ i]) := rfl

/-- Membership characterization for `twoVarPolySet`. -/
theorem mem_twoVarPolySet_iff {t₁ t₂ : I → ℤ} {g : I → ℤ} :
    g ∈ twoVarPolySet t₁ t₂ ↔
      ∃ p : MvPolynomial (Fin 2) ℤ, g = fun i ↦ MvPolynomial.eval ![t₁ i, t₂ i] p := Iff.rfl

/-- `Subsemiring.closure (twoVarPolySet t₁ t₂)` coincides with `twoVarPolySet t₁ t₂`. -/
@[simp]
theorem subsemiringClosure_twoVarPolySet (t₁ t₂ : I → ℤ) :
    (Subsemiring.closure (twoVarPolySet t₁ t₂) : Set (I → ℤ)) = twoVarPolySet t₁ t₂ :=
  subsemiringClosure_polyEvalSet (fun i ↦ ![t₁ i, t₂ i])

/-- The first invariant `t₁` belongs to `twoVarPolySet t₁ t₂`. -/
theorem fst_mem_twoVarPolySet (t₁ t₂ : I → ℤ) : t₁ ∈ twoVarPolySet t₁ t₂ :=
  ⟨MvPolynomial.X 0, funext fun i ↦ by simp⟩

/-- The second invariant `t₂` belongs to `twoVarPolySet t₁ t₂`. -/
theorem snd_mem_twoVarPolySet (t₁ t₂ : I → ℤ) : t₂ ∈ twoVarPolySet t₁ t₂ :=
  ⟨MvPolynomial.X 1, funext fun i ↦ by simp⟩

/-- Constant integer functions belong to `twoVarPolySet t₁ t₂`. -/
theorem const_mem_twoVarPolySet (t₁ t₂ : I → ℤ) (c : ℤ) : (fun _ ↦ c) ∈ twoVarPolySet t₁ t₂ :=
  ⟨MvPolynomial.C c, funext fun i ↦ by simp⟩

/-- Multidimensional exactness for `twoVarPolySet t₁ t₂` is equivalent to
`IsPolynomialExactClass L M ℤ (fun i ↦ ![t₁ i, t₂ i])`. -/
theorem isExactClass_twoVarPoly_iff (L : Language.{u, v}) (M : I → Type w) [∀ i, L.Structure (M i)]
    (t₁ t₂ : I → ℤ) :
    IsMultidimensionalExactClass L M (twoVarPolySet t₁ t₂) ↔
      IsPolynomialExactClass L M ℤ (fun i ↦ ![t₁ i, t₂ i]) := Iff.rfl

end PolynomialExactClass

/-! ### 3. Wolf's Projection Lemma (`1`-Variable Exactness Implies All Arities) -/

section ProjectionLemma

variable {I : Type u'} {L : Language.{u, v}} {M : I → Type w} [∀ i, L.Structure (M i)]
variable {K : Type uK} [Semiring K]

private theorem isExactClassForAt_zero (R : Set (I → K)) (m : ℕ) :
    IsExactClassForAt L M (Subsemiring.closure R : Set (I → K)) 0 m := by
  intro φ
  let θ : L.Formula (Fin m) := φ.relabel (Sum.elim Fin.elim0 id)
  refine ⟨2, ![1, 0], ![θ, θ.not], ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> [exact Subsemiring.one_mem _; exact Subsemiring.zero_mem _]
  · intro i a
    by_cases hθ : θ.Realize a
    · refine ⟨0, hθ, fun j hj ↦ ?_⟩; fin_cases j <;> [rfl; exact False.elim (hj hθ)]
    · refine ⟨1, hθ, fun j hj ↦ ?_⟩; fin_cases j <;> [exact False.elim (hθ hj); rfl]
  · intro i a j hj
    have hθ_iff : θ.Realize a ↔ φ.Realize (Sum.elim Fin.elim0 a) := by
      rw [Formula.realize_relabel]
      have heq : a ∘ Sum.elim Fin.elim0 id = Sum.elim Fin.elim0 a := by
        ext (x | r)
        · exact Fin.elim0 x
        · rfl
      rw [heq]
    classical
    fin_cases j
    · rw [fiberCard_zero_ite, ite_eq_left (hθ_iff.1 hj), Nat.cast_one]; rfl
    · rw [fiberCard_zero_ite, ite_eq_right (mt hθ_iff.2 hj), Nat.cast_zero]; rfl

private theorem isExactClassForAt_of_oneVar_ge [∀ i, Finite (M i)] {R : Set (I → K)} :
    ∀ (n m : ℕ), (∀ m' : ℕ, m ≤ m' → IsExactClassForAt L M R 1 m') →
      IsExactClassForAt L M (Subsemiring.closure R : Set (I → K)) n m
  | 0, m, _ => isExactClassForAt_zero R m
  | n + 1, m, h1 => by
    classical
    have ih := isExactClassForAt_of_oneVar_ge n m h1
    intro φ
    let φ₁ : L.Formula (Fin 1 ⊕ Fin (n + m)) := φ.relabel (succSplitVarEquiv n m)
    obtain ⟨k₁, h₁, ψ₁, hmem₁, hpart₁, hval₁⟩ := h1 (n + m) (Nat.le_add_left m n) φ₁
    let θ : Fin k₁ → L.Formula (Fin n ⊕ Fin m) := fun j ↦ (ψ₁ j).relabel finSumFinEquiv.symm
    have hθ_part : ∀ (i : I) (a : Fin m → M i) (y : Fin n → M i),
        ∃! j : Fin k₁, (θ j).Realize (Sum.elim y a) := fun i a y ↦ by
      simpa only [θ, Formula.realize_relabel] using hpart₁ i (Sum.elim y a ∘ finSumFinEquiv.symm)
    choose k₂ h₂ ψ₂ hmem₂ hpart₂ hval₂ using fun j ↦ ih (θ j)
    let P := ∀ j : Fin k₁, Fin (k₂ j)
    let eP : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
    let h_out : Fin (Fintype.card P) → I → K := fun s i ↦ ∑ j : Fin k₁, h₂ j (eP s j) i * h₁ j i
    let ψ_out : Fin (Fintype.card P) → L.Formula (Fin m) :=
      fun s ↦ Formula.iInf fun j : Fin k₁ ↦ ψ₂ j (eP s j)
    refine ⟨Fintype.card P, h_out, ψ_out, ?_, ?_, ?_⟩
    · intro s
      have heq : h_out s = ∑ j : Fin k₁, fun i ↦ h₂ j (eP s j) i * h₁ j i := by ext i; simp [h_out]
      rw [heq]
      exact sum_mem fun j _ ↦ mul_mem (hmem₂ j (eP s j)) (Subsemiring.subset_closure (hmem₁ j))
    · intro i a
      choose r₀ hr₀ hu₀ using fun j ↦ hpart₂ j i a
      refine ⟨eP.symm r₀, ?_, fun s hs ↦ ?_⟩
      · dsimp only [ψ_out]; rw [Formula.realize_iInf]
        intro j; rw [_root_.Equiv.apply_symm_apply]; exact hr₀ j
      · dsimp only [ψ_out] at hs; rw [Formula.realize_iInf] at hs
        exact eP.injective ((funext fun j ↦ hu₀ j (eP s j) (hs j)).trans
          (eP.apply_symm_apply r₀).symm)
    · intro i a s hs
      dsimp only [ψ_out] at hs; rw [Formula.realize_iInf] at hs
      let _ : Fintype (M i) := Fintype.ofFinite (M i)
      rw [fiberCard_succ_eq_sum (M := M i) φ a]
      have hsplit : ∀ y : Fin n → M i,
          (fiberCard (M := M i) φ₁ (Sum.elim y a ∘ finSumFinEquiv.symm) : K) =
            ∑ j : Fin k₁, if (θ j).Realize (Sum.elim y a) then h₁ j i else 0 := by
        intro y
        obtain ⟨j₀, hj₀, hu₀⟩ := hθ_part i a y
        have hψ₁ : (ψ₁ j₀).Realize (Sum.elim y a ∘ finSumFinEquiv.symm) := by
          simpa only [θ, Formula.realize_relabel] using hj₀
        rw [hval₁ i (Sum.elim y a ∘ finSumFinEquiv.symm) j₀ hψ₁]
        symm
        rw [Finset.sum_eq_single j₀
          (fun j _ hne ↦ by rw [ite_eq_right (fun h ↦ hne (hu₀ j h))])
          (fun hm ↦ False.elim (hm (Finset.mem_univ j₀)))]
        simp [hj₀]
      push_cast
      calc
        ∑ y : Fin n → M i, (fiberCard (M := M i) φ₁ (Sum.elim y a ∘ finSumFinEquiv.symm) : K)
          = ∑ y : Fin n → M i, ∑ j : Fin k₁,
              if (θ j).Realize (Sum.elim y a) then h₁ j i else 0 :=
            Finset.sum_congr rfl fun y _ ↦ hsplit y
        _ = ∑ j : Fin k₁, ∑ y : Fin n → M i,
              if (θ j).Realize (Sum.elim y a) then h₁ j i else 0 := Finset.sum_comm
        _ = ∑ j : Fin k₁, (fiberCard (M := M i) (θ j) a : K) * h₁ j i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            congr 2; rw [fiberCard, Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1
        _ = h_out s i := Finset.sum_congr rfl fun j _ ↦ by rw [hval₂ j i a (eP s j) (hs j)]

/-- **Wolf's Projection Lemma (arity-by-arity form)**: over a class of finite structures, if every
`1`-object-variable formula is exact with values in `R`, then every `(n, m)` formula is exact
with values in `Subsemiring.closure R`. -/
theorem IsExactClassForAt.of_oneVar [∀ i, Finite (M i)] {R : Set (I → K)}
    (h1 : ∀ m' : ℕ, IsExactClassForAt L M R 1 m') (n m : ℕ) :
    IsExactClassForAt L M (Subsemiring.closure R : Set (I → K)) n m :=
  isExactClassForAt_of_oneVar_ge n m fun m' _ ↦ h1 m'

/-- **Wolf's Projection Lemma (positive-parameter form)**: over a class of finite structures, if
every `1`-object-variable formula with `m' ≥ 1` parameters is exact with values in `R`, then
every `(n, m)` formula with `m ≥ 1` is exact with values in `Subsemiring.closure R`. -/
theorem IsExactClassForAt.of_oneVar_pos [∀ i, Finite (M i)] {R : Set (I → K)}
    (h1 : ∀ m' : ℕ, 1 ≤ m' → IsExactClassForAt L M R 1 m') {n m : ℕ} (hm : 1 ≤ m) :
    IsExactClassForAt L M (Subsemiring.closure R : Set (I → K)) n m :=
  isExactClassForAt_of_oneVar_ge n m fun m' hm' ↦ h1 m' (hm.trans hm')

/-- **Wolf's Projection Lemma**: over finite structures, `1`-variable exactness for `R` implies
multidimensional exactness for `Subsemiring.closure R` across all arities `(n, m)`. -/
theorem isMultidimensionalExactClass_of_oneVar [∀ i, Finite (M i)] {R : Set (I → K)}
    (h1 : ∀ m : ℕ, IsExactClassForAt L M R 1 m) :
    IsMultidimensionalExactClass L M (Subsemiring.closure R : Set (I → K)) :=
  fun n m ↦ IsExactClassForAt.of_oneVar h1 n m

/-- **Wolf's Projection Lemma (positive parameters)**: over finite structures, `1`-variable
exactness for `m ≥ 1` implies `IsMultidimensionalExactClassPos` for `Subsemiring.closure R`. -/
theorem isMultidimensionalExactClassPos_of_oneVar [∀ i, Finite (M i)] {R : Set (I → K)}
    (h1 : ∀ m : ℕ, 1 ≤ m → IsExactClassForAt L M R 1 m) :
    IsMultidimensionalExactClassPos L M (Subsemiring.closure R : Set (I → K)) :=
  fun _ _ hm ↦ IsExactClassForAt.of_oneVar_pos h1 hm

end ProjectionLemma

section PolynomialProjectionLemma

variable {I : Type u'} {L : Language.{u, v}} {M : I → Type w} [∀ i, L.Structure (M i)]

/-- Polynomial specialization of Wolf's projection lemma: `1`-variable exactness for
`polyEvalSet F` yields `IsPolynomialExactClass L M K F` in all arities `(n, m)`. -/
theorem isPolynomialExactClass_of_oneVar [∀ i, Finite (M i)] {K : Type uK} [CommSemiring K]
    {d : ℕ} {F : I → Fin d → K} (h1 : ∀ m : ℕ, IsExactClassForAt L M (polyEvalSet F) 1 m) :
    IsPolynomialExactClass L M K F := by
  rw [isPolynomialExactClass_def, ← subsemiringClosure_polyEvalSet F]
  exact isMultidimensionalExactClass_of_oneVar h1

/-- Positive-parameter polynomial specialization of Wolf's projection lemma. -/
theorem isPolynomialExactClassPos_of_oneVar [∀ i, Finite (M i)] {K : Type uK} [CommSemiring K]
    {d : ℕ} {F : I → Fin d → K}
    (h1 : ∀ m : ℕ, 1 ≤ m → IsExactClassForAt L M (polyEvalSet F) 1 m) :
    IsMultidimensionalExactClassPos L M (polyEvalSet F) := by
  rw [← subsemiringClosure_polyEvalSet F]
  exact isMultidimensionalExactClassPos_of_oneVar h1

/-- Two-variable $\mathbb{Z}[X, Y]$ specialization of Wolf's projection lemma. -/
theorem isExactClass_twoVarPoly_of_oneVar [∀ i, Finite (M i)] {t₁ t₂ : I → ℤ}
    (h1 : ∀ m : ℕ, IsExactClassForAt L M (twoVarPolySet t₁ t₂) 1 m) :
    IsMultidimensionalExactClass L M (twoVarPolySet t₁ t₂) :=
  isPolynomialExactClass_of_oneVar h1

end PolynomialProjectionLemma

/-! ### 4. First-Order Partition/Cardinality Sentences and Ultraproduct Bridges -/

section UltraproductBridge

variable {I : Type u'} {L : Language.{u, v}}

/-- Germ of a function `f : I → K` along a filter `F : Filter I`. -/
def toFilterGerm {K : Type uK} (F : Filter I) (f : I → K) : Filter.Germ F K :=
  Filter.Germ.ofFun f

/-- Definitional unfolding of `toFilterGerm`. -/
theorem toFilterGerm_def {K : Type uK} (F : Filter I) (f : I → K) :
    toFilterGerm F f = (f : Filter.Germ F K) := rfl

/-- Two functions have equal `toFilterGerm` along `F` iff they agree `F`-eventually. -/
@[simp, grind =]
theorem toFilterGerm_eq_iff {K : Type uK} (F : Filter I) (f g : I → K) :
    toFilterGerm F f = toFilterGerm F g ↔ f =ᶠ[F] g :=
  Filter.Germ.coe_eq

/-- First-order sentence asserting that `ψ : Fin k → L.Formula (Fin m)` partitions `M^m`. -/
noncomputable def partitionSentence {k m : ℕ} (ψ : Fin k → L.Formula (Fin m)) : L.Sentence :=
  Formula.iAlls (Fin m)
    ((Formula.relabel Sum.inr (Formula.iSup ψ)) ⊓
      Formula.iInf fun j₁ : Fin k ↦ Formula.iInf fun j₂ : Fin k ↦
        if j₁ = j₂ then ⊤ else Formula.relabel Sum.inr ((ψ j₁).imp (ψ j₂).not))

/-- `M ⊨ partitionSentence ψ` iff `ψ` partitions `Fin m → M` into `k` disjoint pieces. -/
theorem realize_partitionSentence_iff {M : Type w} [L.Structure M] {k m : ℕ}
    (ψ : Fin k → L.Formula (Fin m)) :
    M ⊨ partitionSentence ψ ↔ ∀ a : Fin m → M, ∃! j : Fin k, (ψ j).Realize a := by
  classical
  simp only [partitionSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf]
  refine forall_congr' fun a ↦ ?_
  have hcomp : Sum.elim (default : Empty → M) a ∘ (Sum.inr : Fin m → Empty ⊕ Fin m) = a := rfl
  simp only [Formula.realize_relabel, Formula.realize_iSup, Formula.realize_iInf, hcomp]
  constructor
  · rintro ⟨⟨j, hj⟩, hdisj⟩
    refine ⟨j, hj, fun j' hj' ↦ ?_⟩
    by_contra hne
    have hd := hdisj j' j
    change (if j' = j then (⊤ : L.Formula (Empty ⊕ Fin m)) else
      Formula.relabel Sum.inr ((ψ j').imp (ψ j).not)).Realize (Sum.elim default a) at hd
    rw [ite_eq_right hne, Formula.realize_relabel, hcomp,
      Formula.realize_imp, Formula.realize_not] at hd
    exact hd hj' hj
  · intro ⟨j, hj, hu⟩
    refine ⟨⟨j, hj⟩, fun j₁ j₂ ↦ ?_⟩
    by_cases h12 : j₁ = j₂
    · rw [ite_eq_left h12, Formula.realize_top]; trivial
    · change (if j₁ = j₂ then (⊤ : L.Formula (Empty ⊕ Fin m)) else
        Formula.relabel Sum.inr ((ψ j₁).imp (ψ j₂).not)).Realize (Sum.elim default a)
      rw [ite_eq_right h12, Formula.realize_relabel, hcomp,
        Formula.realize_imp, Formula.realize_not]
      exact fun h₁ h₂ ↦ h12 ((hu j₁ h₁).trans (hu j₂ h₂).symm)

/-- Ultraproduct Łoś transfer for `partitionSentence`: `ψ` partitions `M_U^m` iff it partitions
`M_i^m` for `U`-almost all `i`. -/
theorem ultraproduct_realize_partitionSentence_iff {M : I → Type w} [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] (U : Ultrafilter I) {k m : ℕ} (ψ : Fin k → L.Formula (Fin m)) :
    (∀ b : Fin m → (U : Filter I).Product M, ∃! j : Fin k, (ψ j).Realize b) ↔
      ∀ᶠ i in (U : Filter I), ∀ a : Fin m → M i, ∃! j : Fin k, (ψ j).Realize a := by
  simp_rw [← realize_partitionSentence_iff]
  exact Ultraproduct.sentence_realize (M := M) (u := U) (partitionSentence ψ)

/-- A sentence `σ` holds on `M i` for co-finitely many `i` iff it holds in
`(U : Filter I).Product M` for every non-principal ultrafilter `(U : Filter I) ≤ cofinite`. -/
theorem forall_eventually_cofinite_realize_iff {M : I → Type w} [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] (σ : L.Sentence) :
    (∀ᶠ i in Filter.cofinite, M i ⊨ σ) ↔
      ∀ U : Ultrafilter I, (U : Filter I) ≤ Filter.cofinite → (U : Filter I).Product M ⊨ σ := by
  have hmem : (∀ᶠ i in Filter.cofinite, M i ⊨ σ) ↔
      ∀ U : Ultrafilter I, (U : Filter I) ≤ Filter.cofinite → ∀ᶠ i in (U : Filter I), M i ⊨ σ := by
    simp only [Filter.eventually_iff]
    change {i | M i ⊨ σ} ∈ Filter.cofinite ↔
      ∀ U : Ultrafilter I, (U : Filter I) ≤ Filter.cofinite → {i | M i ⊨ σ} ∈ U
    refine ⟨fun h U hU ↦ hU h, fun h ↦ ?_⟩
    by_contra hc
    have hinf : ({i | M i ⊨ σ}ᶜ).Infinite := by simpa [Filter.mem_cofinite] using hc
    have hnb : (Filter.cofinite ⊓ Filter.principal {i | M i ⊨ σ}ᶜ).NeBot := ⟨fun hbot ↦ by
      rw [← _root_.disjoint_iff, Filter.disjoint_cofinite_left] at hbot
      rcases hbot with ⟨t, ht, hfin⟩; exact hinf (hfin.subset ht)⟩
    let U := Ultrafilter.of (Filter.cofinite ⊓ Filter.principal {i | M i ⊨ σ}ᶜ)
    have hc_mem : {i | M i ⊨ σ}ᶜ ∈ U :=
      (Ultrafilter.of_le _) (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    exact (U.compl_mem_iff_notMem.1 hc_mem) (h U ((Ultrafilter.of_le _).trans inf_le_left))
  rw [hmem]
  exact forall₂_congr fun U _ ↦ (Ultraproduct.sentence_realize (M := M) (u := U) σ).symm

/-- First-order formula in `Fin m` parameters asserting that `{x : Fin n → M | φ(x, a)}` has
exact cardinality `c : ℕ`. -/
noncomputable def cardExactFormula {n m : ℕ} (φ : L.Formula (Fin n ⊕ Fin m)) (c : ℕ) :
    L.Formula (Fin m) :=
  Formula.iExs (Fin c × Fin n)
    ((Formula.iInf fun r₁ : Fin c ↦ Formula.iInf fun r₂ : Fin c ↦
        if r₁ = r₂ then ⊤
        else (Formula.iInf fun s : Fin n ↦
          Term.equal (Term.var (Sum.inr (r₁, s))) (Term.var (Sum.inr (r₂, s)))).not) ⊓
      (Formula.iInf fun r : Fin c ↦
        φ.relabel (Sum.elim (fun s ↦ Sum.inr (r, s)) Sum.inl)) ⊓
      Formula.iAlls (Fin n)
        ((φ.relabel (Sum.elim (fun s ↦ Sum.inr s) (fun t ↦ Sum.inl (Sum.inl t)))).imp
          (Formula.iSup fun r : Fin c ↦ Formula.iInf fun s : Fin n ↦
            Term.equal (Term.var (Sum.inr s)) (Term.var (Sum.inl (Sum.inr (r, s)))))))

/-- If `(cardExactFormula φ c).Realize a` holds in any `L`-structure `M`, then `fiberCard φ a = c`.
-/
theorem realize_cardExactFormula_imp {M : Type w} [L.Structure M] {n m c : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {a : Fin m → M} (h : (cardExactFormula φ c).Realize a) :
    fiberCard (M := M) φ a = c := by
  classical
  simp only [cardExactFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel, Formula.realize_iSup]
    at h
  rcases h with ⟨x, ⟨hinj, hsat⟩, hsurj⟩
  let f : Fin c → {y : Fin n → M | φ.Realize (Sum.elim y a)} := fun r ↦
    ⟨fun s ↦ x (r, s), by
      have heq : Sum.elim a x ∘ Sum.elim (fun s ↦ Sum.inr (r, s)) Sum.inl =
          Sum.elim (fun s ↦ x (r, s)) a := by ext (s | t) <;> rfl
      change φ.Realize (Sum.elim (fun s ↦ x (r, s)) a); rw [← heq]; exact hsat r⟩
  have hf_inj : Function.Injective f := fun r₁ r₂ heq ↦ by
    by_contra hne
    have h0 := hinj r₁ r₂
    rw [ite_eq_right hne, Formula.realize_not, Formula.realize_iInf] at h0
    apply h0; intro s
    simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inr]
    exact congrFun (congrArg Subtype.val heq) s
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    have heq : (fun a_1 ↦ Sum.elim (Sum.elim a x) y a_1) ∘
        Sum.elim (fun s ↦ Sum.inr s) (fun t ↦ Sum.inl (Sum.inl t)) = Sum.elim y a := by
      ext (s | t) <;> rfl
    obtain ⟨r, hr⟩ := hsurj y (by rwa [heq])
    refine ⟨r, Subtype.ext (funext fun s ↦ ?_)⟩
    have hrs := hr s
    simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl] at hrs
    exact hrs.symm
  rw [fiberCard, ← Nat.card_congr (_root_.Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_fin]

/-- In any finite `L`-structure `M`, `cardExactFormula φ c` holds at `a` iff `fiberCard φ a = c`. -/
theorem realize_cardExactFormula_iff_of_finite {M : Type w} [L.Structure M] [Finite M] {n m c : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin m)) (a : Fin m → M) :
    (cardExactFormula φ c).Realize a ↔ fiberCard (M := M) φ a = c := by
  classical
  refine ⟨realize_cardExactFormula_imp, fun hcard ↦ ?_⟩
  let _ : Fintype {y : Fin n → M | φ.Realize (Sum.elim y a)} := Fintype.ofFinite _
  rw [fiberCard, Nat.card_eq_fintype_card] at hcard
  let e : {y : Fin n → M | φ.Realize (Sum.elim y a)} ≃ Fin c := Fintype.equivFinOfCardEq hcard
  simp only [cardExactFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel, Formula.realize_iSup]
  refine ⟨fun (p : Fin c × Fin n) ↦ (e.symm p.1).1 p.2, ⟨fun r₁ r₂ ↦ ?_, fun r ↦ ?_⟩,
    fun y hy ↦ ?_⟩
  · by_cases h12 : r₁ = r₂
    · simp [h12]
    · rw [ite_eq_right h12, Formula.realize_not, Formula.realize_iInf]
      intro hall; apply h12; apply e.symm.injective; apply Subtype.ext; funext s
      simpa only [Formula.realize_equal, Term.realize_var, Sum.elim_inr] using hall s
  · have hmem : φ.Realize (Sum.elim (e.symm r).1 a) := (e.symm r).2
    have heq : Sum.elim a (fun (p : Fin c × Fin n) ↦ (e.symm p.1).1 p.2) ∘
        Sum.elim (fun s ↦ Sum.inr (r, s)) Sum.inl = Sum.elim (e.symm r).1 a := by
      ext (s | t) <;> rfl
    rwa [heq]
  · have heq :
        (fun x ↦ Sum.elim (Sum.elim a fun (p : Fin c × Fin n) ↦ (e.symm p.1).1 p.2) y x) ∘
          Sum.elim (fun s ↦ Sum.inr s) (fun t ↦ Sum.inl (Sum.inl t)) = Sum.elim y a := by
      ext (s | t) <;> rfl
    have hy' : φ.Realize (Sum.elim y a) := by rwa [heq] at hy
    refine ⟨e ⟨y, hy'⟩, fun s ↦ ?_⟩
    simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
    exact congrFun (congrArg Subtype.val (e.symm_apply_apply ⟨y, hy'⟩).symm) s

/-- Ultraproduct partition and filter-germ cardinality bridge for an exact-class partition
`(k, h, ψ)` holding across `U : Ultrafilter I`. -/
theorem ultraproduct_fiberCard_of_isExactClass {M : I → Type w} [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] {K : Type uK} [Semiring K] (U : Ultrafilter I) {n m k : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin m)) (h : Fin k → I → K) (ψ : Fin k → L.Formula (Fin m))
    (hpart : ∀ (i : I) (a : Fin m → M i), ∃! j : Fin k, (ψ j).Realize a)
    (hcard : ∀ (i : I) (a : Fin m → M i) (j : Fin k),
      (ψ j).Realize a → (fiberCard (M := M i) φ a : K) = h j i) :
    (∀ b : Fin m → (U : Filter I).Product M, ∃! j : Fin k, (ψ j).Realize b) ∧
      ∀ (a : Fin m → ∀ i, M i) (j : Fin k),
        (ψ j).Realize (fun r ↦ (a r : (U : Filter I).Product M)) →
          toFilterGerm (U : Filter I) (fun i ↦ (fiberCard (M := M i) φ (fun r ↦ a r i) : K)) =
            toFilterGerm (U : Filter I) (fun i ↦ h j i) := by
  refine ⟨(ultraproduct_realize_partitionSentence_iff U ψ).2
    (Filter.Eventually.of_forall hpart), fun a j hj ↦ ?_⟩
  rw [Ultraproduct.realize_formula_cast] at hj; rw [toFilterGerm_eq_iff]
  exact hj.mono fun i hi ↦ hcard i (fun r ↦ a r i) j hi

/-- Co-finite and non-principal ultrafilter variant of the ultraproduct germ bridge. -/
theorem ultraproduct_fiberCard_of_cofinite {M : I → Type w} [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] {K : Type uK} [Semiring K] (U : Ultrafilter I)
    (hU : (U : Filter I) ≤ Filter.cofinite) {n m k : ℕ} (φ : L.Formula (Fin n ⊕ Fin m))
    (h : Fin k → I → K) (ψ : Fin k → L.Formula (Fin m))
    (hpart : ∀ᶠ i in Filter.cofinite, ∀ a : Fin m → M i, ∃! j : Fin k, (ψ j).Realize a)
    (hcard : ∀ᶠ i in Filter.cofinite, ∀ (a : Fin m → M i) (j : Fin k),
      (ψ j).Realize a → (fiberCard (M := M i) φ a : K) = h j i) :
    (∀ b : Fin m → (U : Filter I).Product M, ∃! j : Fin k, (ψ j).Realize b) ∧
      ∀ (a : Fin m → ∀ i, M i) (j : Fin k),
        (ψ j).Realize (fun r ↦ (a r : (U : Filter I).Product M)) →
          toFilterGerm (U : Filter I) (fun i ↦ (fiberCard (M := M i) φ (fun r ↦ a r i) : K)) =
            toFilterGerm (U : Filter I) (fun i ↦ h j i) := by
  refine ⟨(ultraproduct_realize_partitionSentence_iff U ψ).2 (hU hpart), fun a j hj ↦ ?_⟩
  rw [Ultraproduct.realize_formula_cast] at hj; rw [toFilterGerm_eq_iff]
  exact (hj.and (hU hcard)).mono fun i ⟨hi, hc⟩ ↦ hc (fun r ↦ a r i) j hi

/-- Exact finite-fiber transfer along an ultraproduct: if `[∀ i, Finite (M i)]` and the germ of
`fiberCard φ (a · i)` equals `c : ℕ` along `U`, then `fiberCard` in the ultraproduct equals `c`. -/
theorem ultraproduct_fiberCard_eq_nat_of_eventually {M : I → Type w} [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] [∀ i, Finite (M i)] (U : Ultrafilter I) {n m : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin m)) (a : Fin m → ∀ i, M i) (c : ℕ)
    (hc : toFilterGerm (U : Filter I) (fun i ↦ fiberCard (M := M i) φ (fun r ↦ a r i)) =
      toFilterGerm (U : Filter I) (fun _ ↦ c)) :
    fiberCard (M := (U : Filter I).Product M) φ (fun r ↦ (a r : (U : Filter I).Product M)) = c := by
  rw [toFilterGerm_eq_iff] at hc
  have hev : ∀ᶠ i in (U : Filter I), (cardExactFormula φ c).Realize (fun r ↦ a r i) :=
    hc.mono fun i hi ↦ (realize_cardExactFormula_iff_of_finite φ (fun r ↦ a r i)).2 hi
  rw [← Ultraproduct.realize_formula_cast (M := M) (u := U) (cardExactFormula φ c) a] at hev
  exact realize_cardExactFormula_imp hev

end UltraproductBridge

/-! ### 5. `[Nontrivial]` Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- First-order sentence asserting that a structure has at least `c` pairwise distinct elements. -/
noncomputable def atLeastCardSentence (L : Language.{u, v}) (c : ℕ) : L.Sentence :=
  Formula.iExs (Fin c)
    (Formula.iInf fun i : Fin c ↦ Formula.iInf fun j : Fin c ↦
      if i = j then ⊤ else (Term.equal (Term.var (Sum.inr i)) (Term.var (Sum.inr j))).not)

/-- In a finite structure `M`, `M ⊨ atLeastCardSentence L c` iff `c ≤ Nat.card M`. -/
theorem realize_atLeastCardSentence_iff_of_finite {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Finite M] (c : ℕ) :
    M ⊨ atLeastCardSentence L c ↔ c ≤ Nat.card M := by
  classical
  simp only [atLeastCardSentence, Sentence.Realize, Formula.realize_iExs]
  constructor
  · rintro ⟨f, hf⟩; rw [Formula.realize_iInf] at hf
    have hinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have h := hf i; rw [Formula.realize_iInf] at h; have hij' := h j
      rw [ite_eq_right hne, Formula.realize_not, Formula.realize_equal,
        Term.realize_var, Term.realize_var, Sum.elim_inr, Sum.elim_inr] at hij'
      exact hij' hij
    rw [← Nat.card_fin c]; exact Nat.card_le_card_of_injective f hinj
  · intro hc; let _ := Fintype.ofFinite M; rw [Nat.card_eq_fintype_card] at hc
    let e := Fintype.equivFin M
    refine ⟨fun i ↦ e.symm ⟨i.val, lt_of_lt_of_le i.isLt hc⟩, ?_⟩
    rw [Formula.realize_iInf]; intro i; rw [Formula.realize_iInf]; intro j
    by_cases h12 : i = j
    · simp [h12]
    · rw [ite_eq_right h12, Formula.realize_not, Formula.realize_equal,
        Term.realize_var, Term.realize_var, Sum.elim_inr, Sum.elim_inr]
      exact fun heq ↦ h12 (Fin.ext (Fin.mk.inj (e.symm.injective heq)))

/-- First-order sentence asserting that a finite structure has exact cardinality `c`. -/
noncomputable def exactCardSentence (L : Language.{u, v}) (c : ℕ) : L.Sentence :=
  atLeastCardSentence L c ⊓ (atLeastCardSentence L (c + 1)).not

/-- In a finite structure `M`, `M ⊨ exactCardSentence L c` iff `Nat.card M = c`. -/
theorem realize_exactCardSentence_iff_of_finite {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Finite M] (c : ℕ) :
    M ⊨ exactCardSentence L c ↔ Nat.card M = c := by
  simp only [exactCardSentence, Sentence.realize_inf, Sentence.realize_not,
    realize_atLeastCardSentence_iff_of_finite]; omega

private noncomputable def eqPatternFormula {m : ℕ} (E : Fin m → Fin m → Bool) :
    Language.empty.Formula (Fin m) :=
  Formula.iInf fun i : Fin m ↦ Formula.iInf fun j : Fin m ↦
    if E i j then Term.equal (Term.var i) (Term.var j)
    else (Term.equal (Term.var i) (Term.var j)).not

private theorem realize_eqPatternFormula_iff {M : Type w} [Language.empty.Structure M]
    {m : ℕ} (E : Fin m → Fin m → Bool) (a : Fin m → M) :
    (eqPatternFormula E).Realize a ↔ ∀ i j : Fin m, (a i = a j ↔ E i j = true) := by
  simp only [eqPatternFormula, Formula.realize_iInf]
  exact forall₂_congr fun i j ↦ by
    cases h : E i j <;> simp [Formula.realize_equal, Formula.realize_not]

private noncomputable def equivImageOfEqPattern {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m : ℕ} {a : Fin m → α} {b : Fin m → β}
    (hab : ∀ i j : Fin m, a i = a j ↔ b i = b j) :
    (Finset.univ.image a : Finset α) ≃ (Finset.univ.image b : Finset β) :=
  { toFun := fun ⟨_, hx⟩ ↦ ⟨b (Classical.choose (Finset.mem_image.1 hx)),
      Finset.mem_image_of_mem b (Finset.mem_univ _)⟩
    invFun := fun ⟨_, hy⟩ ↦ ⟨a (Classical.choose (Finset.mem_image.1 hy)),
      Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
    left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext <| by
      let i₁ := Classical.choose (Finset.mem_image.1 hx)
      let hy := Finset.mem_image_of_mem b (Finset.mem_univ i₁)
      let i₂ := Classical.choose (Finset.mem_image.1 hy)
      exact ((hab i₂ i₁).2 (Classical.choose_spec (Finset.mem_image.1 hy)).2).trans
        (Classical.choose_spec (Finset.mem_image.1 hx)).2
    right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext <| by
      let i₁ := Classical.choose (Finset.mem_image.1 hy)
      let hx := Finset.mem_image_of_mem a (Finset.mem_univ i₁)
      let i₂ := Classical.choose (Finset.mem_image.1 hx)
      exact ((hab i₂ i₁).1 (Classical.choose_spec (Finset.mem_image.1 hx)).2).trans
        (Classical.choose_spec (Finset.mem_image.1 hy)).2 }

private theorem equivImageOfEqPattern_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m : ℕ} {a : Fin m → α} {b : Fin m → β}
    (hab : ∀ i j : Fin m, a i = a j ↔ b i = b j) (i : Fin m) :
    (equivImageOfEqPattern hab ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩).1 = b i := by
  dsimp only [equivImageOfEqPattern]
  let hx := Finset.mem_image_of_mem a (Finset.mem_univ i)
  exact (hab (Classical.choose (Finset.mem_image.1 hx)) i).1
    (Classical.choose_spec (Finset.mem_image.1 hx)).2

private theorem exists_perm_comp_eq_of_eqPattern {N m : ℕ} {a b : Fin m → Fin N}
    (hab : ∀ i j : Fin m, a i = a j ↔ b i = b j) : ∃ σ : Fin N ≃ Fin N, σ ∘ a = b := by
  classical
  let s : Finset (Fin N) := Finset.univ.image a; let t : Finset (Fin N) := Finset.univ.image b
  let e_st : s ≃ t := equivImageOfEqPattern hab
  have hcard : s.card = t.card := by simpa only [Fintype.card_coe] using Fintype.card_congr e_st
  have hcard_compl : (Finset.univ \ s).card = (Finset.univ \ t).card := by
    have hs := Finset.card_sdiff_add_card_inter Finset.univ s
    have ht := Finset.card_sdiff_add_card_inter Finset.univ t
    simp only [Finset.univ_inter] at hs ht; omega
  let e_compl : (Finset.univ \ s : Finset (Fin N)) ≃ (Finset.univ \ t : Finset (Fin N)) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard_compl)
  let σ : Fin N ≃ Fin N :=
    { toFun := fun x ↦ if hx : x ∈ s then (e_st ⟨x, hx⟩).1
        else (e_compl ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩⟩).1
      invFun := fun y ↦ if hy : y ∈ t then (e_st.symm ⟨y, hy⟩).1
        else (e_compl.symm ⟨y, Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hy⟩⟩).1
      left_inv := fun x ↦ by
        dsimp only; split_ifs with hx hy hy'
        · exact congrArg Subtype.val (e_st.symm_apply_apply ⟨x, hx⟩)
        · exact False.elim (hy (e_st ⟨x, hx⟩).2)
        · exact False.elim ((Finset.mem_sdiff.1 (e_compl ⟨x, _⟩).2).2 hy')
        · exact congrArg Subtype.val (e_compl.symm_apply_apply _)
      right_inv := fun y ↦ by
        dsimp only; split_ifs with hy hx hx'
        · exact congrArg Subtype.val (e_st.apply_symm_apply ⟨y, hy⟩)
        · exact False.elim (hx (e_st.symm ⟨y, hy⟩).2)
        · exact False.elim ((Finset.mem_sdiff.1 (e_compl.symm ⟨y, _⟩).2).2 hx')
        · exact congrArg Subtype.val (e_compl.apply_symm_apply _) }
  refine ⟨σ, funext fun i ↦ ?_⟩
  have hai : a i ∈ s := Finset.mem_image_of_mem a (Finset.mem_univ i)
  change (if hx : a i ∈ s then (e_st ⟨a i, hx⟩).1 else _) = b i
  rw [dite_eq_left hai]; exact equivImageOfEqPattern_apply hab i

private def emptyEquivOfEquiv {M : Type w} [Language.empty.Structure M] (σ : M ≃ M) :
    M ≃[Language.empty] M where
  toEquiv := σ
  map_fun' {_} f _ := f.elim
  map_rel' {_} r _ := r.elim

private theorem fiberCard_emptyEquiv_comp {M : Type w} [Language.empty.Structure M]
    {n m : ℕ} (φ : Language.empty.Formula (Fin n ⊕ Fin m)) (a : Fin m → M) (σ : M ≃ M) :
    fiberCard (M := M) φ (σ ∘ a) = fiberCard (M := M) φ a := by
  let g : M ≃[Language.empty] M := emptyEquivOfEquiv σ
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨x, hx⟩ ↦ ⟨g.symm ∘ x, by
        have h := (StrongHomClass.realize_boundedFormula g φ (v := Sum.elim (g.symm ∘ x) a)
          (xs := Fin.elim0)).1
        have heq1 : g ∘ Sum.elim (g.symm ∘ x) a = Sum.elim x (σ ∘ a) := by
          ext (r | r)
          · change σ (σ.symm (x r)) = x r; exact σ.apply_symm_apply _
          · rfl
        rw [heq1, show (g ∘ (Fin.elim0 : Fin 0 → M)) = Fin.elim0 from funext fun r ↦ Fin.elim0 r]
          at h
        exact h hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨g ∘ x, by
        have h := (StrongHomClass.realize_boundedFormula g φ (v := Sum.elim x a)
          (xs := Fin.elim0)).2 hx
        have heq1 : g ∘ Sum.elim x a = Sum.elim (g ∘ x) (σ ∘ a) := by ext (r | r) <;> rfl
        rw [heq1, show (g ∘ (Fin.elim0 : Fin 0 → M)) = Fin.elim0 from funext fun r ↦ Fin.elim0 r]
          at h
        exact h⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (funext fun r ↦ by
        simp only [Function.comp_apply, g.apply_symm_apply])
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (funext fun r ↦ by
        simp only [Function.comp_apply, g.symm_apply_apply]) }

private theorem range_compl_nonempty_finAddTwo {m N k : ℕ} (b : Fin m → Fin (k + 2)) (hmN : m ≤ N)
    (hk : N ≤ k) : (Set.range b)ᶜ.Nonempty := by
  classical
  have him : (Finset.univ.image b).card ≤ m :=
    Finset.card_image_le.trans (by rw [Finset.card_fin])
  have hne : (Finset.univ \ Finset.univ.image b).Nonempty := by
    rw [← Finset.card_pos]
    have hs := Finset.card_sdiff_add_card_inter Finset.univ (Finset.univ.image b)
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hs; omega
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, fun ⟨r, hr⟩ ↦
    (Finset.mem_sdiff.1 hx).2 (hr ▸ Finset.mem_image_of_mem b (Finset.mem_univ r))⟩

private theorem range_compl_encard_ge {m q N k : ℕ} (b : Fin m → Fin (k + 2))
    (z : Fin (k + 2)) (hN : m + q = N) (hk : N ≤ k) :
    (q : ℕ∞) ≤ (Set.range (Sum.elim ![z] b ∘ finSumFinEquiv.symm))ᶜ.encard := by
  classical
  let T : Finset (Fin (k + 2)) := Finset.univ \ insert z (Finset.univ.image b)
  have hT_sub : (T : Set (Fin (k + 2))) ⊆ (Set.range (Sum.elim ![z] b ∘ finSumFinEquiv.symm))ᶜ := by
    intro w hw ⟨u, hu⟩
    rw [Finset.mem_coe, Finset.mem_sdiff] at hw
    apply hw.2
    rw [Function.comp_apply] at hu
    cases hu_sym : finSumFinEquiv.symm u with
    | inl _ =>
      rw [hu_sym, Sum.elim_inl, Matrix.cons_val_fin_one] at hu
      exact Finset.mem_insert_self z _ |> (hu ▸ ·)
    | inr u₁ =>
      rw [hu_sym, Sum.elim_inr] at hu
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ u₁)) |> (hu ▸ ·)
  have hT_card : q ≤ T.card := by
    have h1 := Finset.card_sdiff_add_card_inter Finset.univ (insert z (Finset.univ.image b))
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (insert z (Finset.univ.image b)).card ≤ m + 1 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)
    change q ≤ (Finset.univ \ insert z (Finset.univ.image b)).card; omega
  have hT_enc : (q : ℕ∞) ≤ (T : Set (Fin (k + 2))).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.2 hT_card
  exact hT_enc.trans (Set.encard_le_encard hT_sub)

private theorem fiberCard_split_range {M : Type*} [Language.empty.Structure M] [Finite M]
    {m : ℕ} (φ : Language.empty.Formula (Fin 1 ⊕ Fin m)) (a : Fin m → M) :
    fiberCard (M := M) φ a =
      Nat.card {x : M | x ∈ Set.range a ∧ φ.Realize (Sum.elim ![x] a)} +
        Nat.card {x : M | x ∉ Set.range a ∧ φ.Realize (Sum.elim ![x] a)} := by
  classical
  let e1 : {f : Fin 1 → M | φ.Realize (Sum.elim f a)} ≃
      {x : M | φ.Realize (Sum.elim ![x] a)} :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f 0, by
        change φ.Realize (Sum.elim ![f 0] a)
        have h : ![f 0] = f := funext fun r ↦ by rw [Fin.eq_zero r]; rfl
        rw [h]; exact hf⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨![x], hx⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun r ↦ by rw [Fin.eq_zero r]; rfl)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e2 : {x : M | x ∈ Set.range a ∧ φ.Realize (Sum.elim ![x] a)} ⊕
      {x : M | x ∉ Set.range a ∧ φ.Realize (Sum.elim ![x] a)} ≃
      {x : M | φ.Realize (Sum.elim ![x] a)} :=
    { toFun := Sum.elim (fun p ↦ ⟨p.1, p.2.2⟩) (fun p ↦ ⟨p.1, p.2.2⟩)
      invFun := fun ⟨x, hx⟩ ↦
        if hm : x ∈ Set.range a then Sum.inl ⟨x, hm, hx⟩ else Sum.inr ⟨x, hm, hx⟩
      left_inv := fun p ↦ by rcases p with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩ <;> simp [h1]
      right_inv := fun ⟨x, hx⟩ ↦ by by_cases hm : x ∈ Set.range a <;> simp [hm] }
  rw [fiberCard, Nat.card_congr e1, ← Nat.card_congr e2, Nat.card_sum]

private theorem card_range_filter_eq_of_eqPattern {M₁ M₂ : Type*}
    [Language.empty.Structure M₁] [Language.empty.Structure M₂] {m : ℕ}
    {φ : Language.empty.Formula (Fin 1 ⊕ Fin m)} {a : Fin m → M₁} {a₀ : Fin m → M₂}
    (hpat : ∀ i₁ i₂ : Fin m, a₀ i₁ = a₀ i₂ ↔ a i₁ = a i₂)
    (hrea : ∀ r : Fin m, φ.Realize (Sum.elim ![a₀ r] a₀) ↔ φ.Realize (Sum.elim ![a r] a)) :
    Nat.card {x : M₁ | x ∈ Set.range a ∧ φ.Realize (Sum.elim ![x] a)} =
      Nat.card {x : M₂ | x ∈ Set.range a₀ ∧ φ.Realize (Sum.elim ![x] a₀)} := by
  classical
  let e_st := equivImageOfEqPattern (fun i₁ i₂ ↦ (hpat i₁ i₂).symm)
  have hms : ∀ x : M₁, x ∈ Set.range a ↔ x ∈ Finset.univ.image a := fun _ ↦ by
    simp [Set.mem_range]
  have hmt : ∀ y : M₂, y ∈ Set.range a₀ ↔ y ∈ Finset.univ.image a₀ := fun _ ↦ by
    simp [Set.mem_range]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx1, hx2⟩ ↦
        ⟨(e_st ⟨x, (hms x).1 hx1⟩).1, (hmt _).2 (e_st ⟨x, (hms x).1 hx1⟩).2, by
          rcases hx1 with ⟨r, rfl⟩
          rw [equivImageOfEqPattern_apply (fun i₁ i₂ ↦ (hpat i₁ i₂).symm) r]
          exact (hrea r).2 hx2⟩
      invFun := fun ⟨y, hy1, hy2⟩ ↦
        ⟨(e_st.symm ⟨y, (hmt y).1 hy1⟩).1, (hms _).2 (e_st.symm ⟨y, (hmt y).1 hy1⟩).2, by
          rcases hy1 with ⟨r, rfl⟩
          have hx_eq : (e_st.symm ⟨a₀ r, (hmt (a₀ r)).1 ⟨r, rfl⟩⟩).1 = a r := by
            have h1 := equivImageOfEqPattern_apply (fun i₁ i₂ ↦ (hpat i₁ i₂).symm) r
            have hsub : (⟨a₀ r, (hmt (a₀ r)).1 ⟨r, rfl⟩⟩ : Finset.univ.image a₀) =
                e_st ⟨a r, Finset.mem_image_of_mem a (Finset.mem_univ r)⟩ := Subtype.ext h1.symm
            rw [hsub]
            exact congrArg Subtype.val (e_st.symm_apply_apply _)
          rw [hx_eq]; exact (hrea r).1 hy2⟩
      left_inv := fun ⟨x, hx1, _⟩ ↦ Subtype.ext <| by
        dsimp only; exact congrArg Subtype.val (e_st.symm_apply_apply ⟨x, (hms x).1 hx1⟩)
      right_inv := fun ⟨y, hy1, _⟩ ↦ Subtype.ext <| by
        dsimp only; exact congrArg Subtype.val (e_st.apply_symm_apply ⟨y, (hmt y).1 hy1⟩) }

private theorem finAddTwo_oneVar_exact
    (inst : ∀ k : ℕ, Language.empty.Structure (Fin (k + 2))) (m : ℕ) :
    @IsExactClassForAt ℕ Language.empty (fun k : ℕ ↦ Fin (k + 2)) inst ℤ _
      (polyEvalSet (fun k : ℕ ↦ ![(Nat.card (Fin (k + 2)) : ℤ)])) 1 m := by
  classical
  let _ := inst; intro φ
  let q := φ.quantifierRank; let N := m + q
  let J := Fin (N + 1) × (Fin m → Fin m → Bool)
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let ψJ : J → Language.empty.Formula (Fin m) := fun ⟨s, E⟩ ↦
    (if s.val < N then (exactCardSentence Language.empty (s.val + 2)).relabel Empty.elim
      else (atLeastCardSentence Language.empty (N + 2)).relabel Empty.elim) ⊓ eqPatternFormula E
  have hψJ_realize : ∀ (k : ℕ) (a : Fin m → Fin (k + 2)) (s : Fin (N + 1))
      (E : Fin m → Fin m → Bool), (ψJ (s, E)).Realize a ↔
        ((if s.val < N then k = s.val else N ≤ k) ∧ ∀ i j : Fin m, (a i = a j ↔ E i j = true)) := by
    intro k a s E
    simp only [ψJ, Formula.realize_inf, realize_eqPatternFormula_iff]
    refine and_congr_left' ?_
    split_ifs with hs <;> rw [Formula.realize_relabel]
    · rw [show Formula.Realize (exactCardSentence Language.empty (s.val + 2))
            (a ∘ Empty.elim) =
            (Fin (k + 2) ⊨ exactCardSentence Language.empty (s.val + 2)) from
            congrArg (Formula.Realize _) (Subsingleton.elim _ _),
        realize_exactCardSentence_iff_of_finite, Nat.card_fin]; omega
    · rw [show Formula.Realize (atLeastCardSentence Language.empty (N + 2))
            (a ∘ Empty.elim) =
            (Fin (k + 2) ⊨ atLeastCardSentence Language.empty (N + 2)) from
            congrArg (Formula.Realize _) (Subsingleton.elim _ _),
        realize_atLeastCardSentence_iff_of_finite, Nat.card_fin]; omega
  let φ_bd : Language.empty.BoundedFormula Empty (1 + m) :=
    BoundedFormula.relabel (Sum.inr : Fin (1 + m) → Empty ⊕ Fin (1 + m))
      (φ.relabel (finSumFinEquiv (m := 1) (n := m)))
  have hφ_bd_qr : φ_bd.quantifierRank = q := by
    simp [φ_bd, q, Formula.relabel, BoundedFormula.quantifierRank_relabel]
  have hφ_bd_iff : ∀ {k : ℕ} (x : Fin (k + 2)) (a : Fin m → Fin (k + 2)),
      φ_bd.Realize Empty.elim (Sum.elim ![x] a ∘ finSumFinEquiv.symm) ↔
        φ.Realize (Sum.elim ![x] a) := fun x a ↦ by
    rw [Formula.realize_relabel_sumInr, Formula.realize_relabel]
    rw [show (Sum.elim ![x] a ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = Sum.elim ![x] a from
      by ext (r | r) <;> simp]
  let pJ : J → MvPolynomial (Fin 1) ℤ := fun p ↦
    if hex : ∃ (k₀ : ℕ) (a₀ : Fin m → Fin (k₀ + 2)), (ψJ p).Realize a₀ then
      let k₀ := Classical.choose hex; let a₀ := Classical.choose (Classical.choose_spec hex)
      if hs : p.1.val < N then MvPolynomial.C (fiberCard (M := Fin (k₀ + 2)) φ a₀ : ℤ)
      else
        let nIn := Nat.card {x : Fin (k₀ + 2) | x ∈ Set.range a₀ ∧ φ.Realize (Sum.elim ![x] a₀)}
        let d₀ := (Finset.univ.image a₀).card
        let hk₀ : N ≤ k₀ := by
          have hcard := ((hψJ_realize k₀ a₀ p.1 p.2).1
            (Classical.choose_spec (Classical.choose_spec hex))).1
          rwa [ite_eq_right hs] at hcard
        let x₀ := Classical.choose (range_compl_nonempty_finAddTwo a₀ (Nat.le_add_right m q) hk₀)
        if φ.Realize (Sum.elim ![x₀] a₀) then
          MvPolynomial.X 0 + MvPolynomial.C ((nIn : ℤ) - (d₀ : ℤ))
        else MvPolynomial.C (nIn : ℤ)
    else 0
  refine ⟨Fintype.card J, fun j i ↦ MvPolynomial.eval ![(Nat.card (Fin (i + 2)) : ℤ)] (pJ (eJ j)),
    fun j ↦ ψJ (eJ j), fun j ↦ ⟨pJ (eJ j), rfl⟩, fun k a ↦ ?_, fun k a j hj ↦ ?_⟩
  · let s₀ : Fin (N + 1) := if hk : k < N then ⟨k, by omega⟩ else ⟨N, by omega⟩
    let E₀ : Fin m → Fin m → Bool := fun i j ↦ decide (a i = a j)
    refine ⟨eJ.symm (s₀, E₀), ?_, fun j' hj' ↦ ?_⟩
    · dsimp only; rw [_root_.Equiv.apply_symm_apply, hψJ_realize]
      refine ⟨?_, fun i j ↦ by simp [E₀]⟩
      by_cases hk : k < N
      · simp [s₀, hk]
      · simp [s₀, hk, Nat.le_of_not_lt hk]
    · rcases heJ : eJ j' with ⟨s', E'⟩; dsimp only at hj'; rw [heJ] at hj'
      have hreal := (hψJ_realize k a s' E').1 hj'
      have hs_eq : s' = s₀ := Fin.ext <| by
        by_cases hk : k < N
        · simp only [s₀, dite_eq_left hk]; by_cases hs' : s'.val < N
          · rw [ite_eq_left hs'] at hreal; exact hreal.1.symm
          · rw [ite_eq_right hs'] at hreal; omega
        · simp only [s₀, dite_eq_right hk]; by_cases hs' : s'.val < N
          · rw [ite_eq_left hs'] at hreal; omega
          · rw [ite_eq_right hs'] at hreal; omega
      have hE_eq : E' = E₀ := funext fun i ↦ funext fun r ↦
        Bool.eq_iff_iff.2 (by simp [E₀, hreal.2 i r])
      exact ((_root_.Equiv.symm_apply_eq eJ).2 (by rw [heJ, hs_eq, hE_eq])).symm
  · rcases heJ : eJ j with ⟨s, E⟩; dsimp only at hj; rw [heJ] at hj
    have hex : ∃ (k₀ : ℕ) (a₀ : Fin m → Fin (k₀ + 2)), (ψJ (s, E)).Realize a₀ := ⟨k, a, hj⟩
    let k₀ := Classical.choose hex; let a₀ := Classical.choose (Classical.choose_spec hex)
    have ha₀ := (hψJ_realize k₀ a₀ s E).1 (Classical.choose_spec (Classical.choose_spec hex))
    have ha := (hψJ_realize k a s E).1 hj
    have hpat : ∀ i₁ i₂ : Fin m, a₀ i₁ = a₀ i₂ ↔ a i₁ = a i₂ := fun i₁ i₂ ↦
      (ha₀.2 i₁ i₂).trans (ha.2 i₁ i₂).symm
    change (fiberCard (M := Fin (k + 2)) φ a : ℤ) =
      MvPolynomial.eval ![(Nat.card (Fin (k + 2)) : ℤ)] (pJ (eJ j))
    rw [heJ]; dsimp only [pJ]; rw [dite_eq_left hex]
    by_cases hs : s.val < N
    · rw [dite_eq_left hs]
      have hk_eq : k₀ = k := by rw [ite_eq_left hs] at ha₀ ha; exact ha₀.1.trans ha.1.symm
      subst hk_eq; obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_eqPattern hpat
      have hfc : fiberCard (M := Fin (k₀ + 2)) φ a = fiberCard (M := Fin (k₀ + 2)) φ a₀ := by
        rw [← hσ, fiberCard_emptyEquiv_comp]
      simp only [MvPolynomial.eval_C, hfc]; rfl
    · rw [dite_eq_right hs]; rw [ite_eq_right hs] at ha₀ ha
      have hk₀ : N ≤ k₀ := ha₀.1; have hk : N ≤ k := ha.1
      let x₀ := Classical.choose (range_compl_nonempty_finAddTwo a₀ (Nat.le_add_right m q) hk₀)
      have hx₀ : x₀ ∉ Set.range a₀ :=
        Classical.choose_spec (range_compl_nonempty_finAddTwo a₀ (Nat.le_add_right m q) hk₀)
      let nIn := Nat.card {x : Fin (k₀ + 2) | x ∈ Set.range a₀ ∧ φ.Realize (Sum.elim ![x] a₀)}
      let d₀ := (Finset.univ.image a₀).card
      change (fiberCard (M := Fin (k + 2)) φ a : ℤ) =
        MvPolynomial.eval ![(Nat.card (Fin (k + 2)) : ℤ)]
          (if φ.Realize (Sum.elim ![x₀] a₀) then
            MvPolynomial.X 0 + MvPolynomial.C ((nIn : ℤ) - (d₀ : ℤ))
          else MvPolynomial.C (nIn : ℤ))
      have hbf_pair : ∀ (x₀' : Fin (k₀ + 2)) (x' : Fin (k + 2)),
          (∀ r : Fin m, a₀ r = x₀' ↔ a r = x') →
          (φ.Realize (Sum.elim ![x₀'] a₀) ↔ φ.Realize (Sum.elim ![x'] a)) := by
        intro x₀' x' hpat'; rw [← hφ_bd_iff x₀' a₀, ← hφ_bd_iff x' a]
        refine (TauCeti.BFEquiv.boundedRankEquiv.{0, 0, 0, 0, 0}
          (L := Language.empty) (k := q) ?_) φ_bd hφ_bd_qr.le
        rw [TauCeti.bfEquiv_empty_natCast_iff.{0, 0, 0}]
        constructor
        · intro u v
          obtain ⟨u', hu'⟩ := (finSumFinEquiv (m := 1) (n := m)).surjective u
          obtain ⟨v', hv'⟩ := (finSumFinEquiv (m := 1) (n := m)).surjective v
          rw [← hu', ← hv']
          simp only [Function.comp_apply, _root_.Equiv.symm_apply_apply]
          rcases u' with u₀ | u₁ <;> rcases v' with v₀ | v₁
          · rw [Fin.eq_zero u₀, Fin.eq_zero v₀]; simp
          · simp only [Sum.elim_inl, Matrix.cons_val_fin_one, Sum.elim_inr]
            exact ⟨fun h ↦ ((hpat' v₁).1 h.symm).symm, fun h ↦ ((hpat' v₁).2 h.symm).symm⟩
          · simp only [Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_fin_one]; exact hpat' u₁
          · exact hpat u₁ v₁
        · rw [min_eq_right (range_compl_encard_ge a₀ x₀' rfl hk₀),
            min_eq_right (range_compl_encard_ge a x' rfl hk)]
      have hnIn : Nat.card {x : Fin (k + 2) | x ∈ Set.range a ∧ φ.Realize (Sum.elim ![x] a)} =
          nIn := card_range_filter_eq_of_eqPattern hpat
        (fun r ↦ hbf_pair (a₀ r) (a r) fun i ↦ hpat i r)
      by_cases hx₀_sat : φ.Realize (Sum.elim ![x₀] a₀)
      · rw [ite_eq_left hx₀_sat]
        have hcompl_eq :
            Nat.card {x : Fin (k + 2) | x ∉ Set.range a ∧ φ.Realize (Sum.elim ![x] a)} =
              k + 2 - d₀ := by
          have hall_out : ∀ x : Fin (k + 2), x ∉ Set.range a → φ.Realize (Sum.elim ![x] a) :=
            fun x hx ↦ (hbf_pair x₀ x fun r ↦
              iff_of_false (fun h ↦ hx₀ ⟨r, h⟩) (fun h ↦ hx ⟨r, h⟩)).1 hx₀_sat
          let e_out : {x : Fin (k + 2) | x ∉ Set.range a ∧ φ.Realize (Sum.elim ![x] a)} ≃
              (Finset.univ \ Finset.univ.image a : Finset (Fin (k + 2))) :=
            { toFun := fun ⟨x, hx1, _⟩ ↦ ⟨x, Finset.mem_sdiff.2
                ⟨Finset.mem_univ x, fun hm ↦ hx1 (by simpa [Set.mem_range] using hm)⟩⟩
              invFun := fun ⟨x, hx⟩ ↦
                have hx' : x ∉ Set.range a :=
                  fun hm ↦ (Finset.mem_sdiff.1 hx).2 (by simpa [Set.mem_range] using hm)
                ⟨x, hx', hall_out x hx'⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
          rw [Nat.card_congr e_out, Nat.card_eq_fintype_card, Fintype.card_coe]
          have hs' := Finset.card_sdiff_add_card_inter Finset.univ (Finset.univ.image a)
          simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hs'
          have hcard_im : (Finset.univ.image a).card = d₀ := by
            simpa only [d₀, Fintype.card_coe] using
              Fintype.card_congr (equivImageOfEqPattern (fun i₁ i₂ ↦ (hpat i₁ i₂).symm))
          omega
        have hd₀_le : d₀ ≤ k + 2 :=
          (Finset.card_image_le.trans (by simp)).trans
            (show m ≤ k + 2 by dsimp only [N] at hk; omega)
        rw [fiberCard_split_range, hnIn, hcompl_eq]
        simp only [map_add, MvPolynomial.eval_X, Matrix.cons_val_zero, MvPolynomial.eval_C,
          Nat.card_fin]; omega
      · rw [ite_eq_right hx₀_sat]
        have hem : IsEmpty {x : Fin (k + 2) | x ∉ Set.range a ∧ φ.Realize (Sum.elim ![x] a)} :=
          ⟨fun ⟨x, hx1, hx2⟩ ↦ hx₀_sat ((hbf_pair x₀ x fun r ↦
            iff_of_false (fun h ↦ hx₀ ⟨r, h⟩) (fun h ↦ hx1 ⟨r, h⟩)).2 hx2)⟩
        rw [fiberCard_split_range, hnIn, Nat.card_of_isEmpty, add_zero]; simp

/-- Positive `[Nontrivial]` witness: the family `k ↦ Fin (k + 2)` in `Language.empty` is a
`1`-variable polynomial exact class in `t₁(k) = (Nat.card (Fin (k + 2)) : ℤ)`. -/
theorem isPolynomialExactClass_fin_add_two_empty :
    @IsPolynomialExactClass ℕ Language.empty (fun k : ℕ ↦ Fin (k + 2))
      (fun _ ↦ Language.emptyStructure) ℤ _ 1
      (fun k : ℕ ↦ ![(Nat.card (Fin (k + 2)) : ℤ)]) := by
  let _ : ∀ k : ℕ, Language.empty.Structure (Fin (k + 2)) := fun _ ↦ Language.emptyStructure
  exact isPolynomialExactClass_of_oneVar (finAddTwo_oneVar_exact fun _ ↦ Language.emptyStructure)

/-- Existence of a `[Nontrivial]` polynomial exact class over `Language.empty`. -/
theorem exists_nontrivial_polynomialExactClass :
    ∃ (I : Type) (M : I → Type) (_ : ∀ i, Language.empty.Structure (M i))
      (_ : ∀ i, Nontrivial (M i)) (F : I → Fin 1 → ℤ),
      IsPolynomialExactClass Language.empty M ℤ F :=
  ⟨ℕ, fun k ↦ Fin (k + 2), fun _ ↦ Language.emptyStructure, fun _ ↦ inferInstance,
    fun k ↦ ![(Nat.card (Fin (k + 2)) : ℤ)], isPolynomialExactClass_fin_add_two_empty⟩

private theorem fin2_oneVar_exact (inst : Language.empty.Structure (Fin 2)) (m : ℕ) :
    @IsExactClassForAt Unit Language.empty (fun _ ↦ Fin 2)
      (fun _ ↦ inst) ℕ _ {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2} 1 m := by
  let _ := inst; intro φ
  refine ⟨3, fun j _ ↦ j.val, fun j ↦ cardExactFormula φ j.val, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp
  · intro _ a
    have hle : fiberCard (M := Fin 2) φ a ≤ 2 := by
      simpa [Nat.card_fin] using fiberCard_le_card_fun (L := Language.empty) (M := Fin 2) φ a
    refine ⟨⟨fiberCard (M := Fin 2) φ a, by omega⟩,
      (realize_cardExactFormula_iff_of_finite φ a).2 rfl, fun j hj ↦ ?_⟩
    exact Fin.ext ((realize_cardExactFormula_iff_of_finite φ a).1 hj).symm
  · intro _ a j hj; exact (realize_cardExactFormula_iff_of_finite φ a).1 hj

/-- Negative sharpness witness for Wolf's projection lemma: on `I = Unit`, `M () = Fin 2` over
`Language.empty`, and `R = {const 0, const 1, const 2 : Unit → ℕ}`, every `1`-object-variable
formula is exact for `R`, whereas `(n, m) = (2, 0)` fails for `R` (`x₀ = x₀ ∧ x₁ = x₁` has fiber
cardinality `4 ∉ {0, 1, 2}`), while holding for `Subsemiring.closure R`. -/
theorem exists_oneVar_exact_not_twoVar_exact :
    (∀ m : ℕ, @IsExactClassForAt Unit Language.empty (fun _ ↦ Fin 2)
      (fun _ ↦ Language.emptyStructure) ℕ _
      {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2} 1 m) ∧
    ¬ @IsExactClassForAt Unit Language.empty (fun _ ↦ Fin 2)
      (fun _ ↦ Language.emptyStructure) ℕ _
      {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2} 2 0 ∧
    @IsMultidimensionalExactClass Unit Language.empty (fun _ ↦ Fin 2)
      (fun _ ↦ Language.emptyStructure) ℕ _
      (Subsemiring.closure ({fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2} : Set (Unit → ℕ)) :
        Set (Unit → ℕ)) := by
  have h1 : ∀ m : ℕ, @IsExactClassForAt Unit Language.empty (fun _ ↦ Fin 2)
      (fun _ ↦ Language.emptyStructure) ℕ _ {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2} 1 m :=
    fin2_oneVar_exact Language.emptyStructure
  refine ⟨h1, ?_, @isMultidimensionalExactClass_of_oneVar Unit Language.empty (fun _ ↦ Fin 2)
    (fun _ ↦ Language.emptyStructure) ℕ _ _ _ h1⟩
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  intro h2
  let φ : Language.empty.Formula (Fin 2 ⊕ Fin 0) :=
    Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inl 0)) ⊓
      Term.equal (Term.var (Sum.inl 1)) (Term.var (Sum.inl 1))
  obtain ⟨_, _, _, hmem, hpart, hval⟩ := h2 φ
  obtain ⟨j, hj, _⟩ := hpart () Fin.elim0
  have hfc : fiberCard (M := Fin 2) φ Fin.elim0 = 4 := by
    rw [fiberCard_congr (ψ := (⊤ : Language.empty.Formula (Fin 2 ⊕ Fin 0))) (b := Fin.elim0)
        fun x ↦ by simp [φ, Formula.realize_equal, Term.realize_var],
      fiberCard_top, Nat.card_fin]
    norm_num
  have heq := hval () Fin.elim0 j hj
  rw [hfc] at heq
  rcases hmem j with h | h | h <;> have := congrFun h () <;> omega
end Witnesses

end FirstOrder.Language
