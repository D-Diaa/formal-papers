module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.Alternative
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bracket Arrangements, Higher-Order Leibniz Derivations, and Nilpotency

Foundational theory of binary bracket trees, $n$-ary bracket arrangements, $f$-Leibniz
derivations, order-$n$ Leibniz derivations, left and right Leibniz derivations, $(-1, 1)$-algebras,
order-$2$ reduction to ordinary derivations, and nilpotency obstructions over commutative rings.

## Main declarations

- `NonAssocRing.BracketTree`, `NonAssocRing.BracketTree.leaves`,
  `NonAssocRing.BracketTree.leftTree`, `NonAssocRing.BracketTree.rightTree`,
  `NonAssocRing.BracketTree.eval`
- `NonAssocRing.BracketArrangement`, `NonAssocRing.leftArrangement`,
  `NonAssocRing.rightArrangement`, `NonAssocRing.BracketArrangement.eval`,
  `NonAssocRing.BracketArrangement.toMultilinearMap`
- `NonAssocRing.IsFLeibnizDer`, `NonAssocRing.fLeibnizDerLieSubalgebra`,
  `NonAssocRing.fLeibnizDerSubmodule`, `NonAssocRing.leibnizDerSubmodule`,
  `NonAssocRing.leibnizDerLieSubalgebra`, `NonAssocRing.leftLeibnizDerSubmodule`,
  `NonAssocRing.leftLeibnizDerLieSubalgebra`, `NonAssocRing.rightLeibnizDerSubmodule`,
  `NonAssocRing.rightLeibnizDerLieSubalgebra`, `NonAssocRing.leibnizDerSet`,
  `NonAssocRing.leftLeibnizDerSet`, `NonAssocRing.rightLeibnizDerSet`
- `NonAssocRing.IsMinusOneOne`, `NonAssocRing.isMinusOneOne_of_nonUnitalRing`,
  `NonAssocRing.not_isMinusOneOne_octonion_rat`
- `NonAssocRing.bracketArrangement_two_eq`,
  `NonAssocRing.fLeibnizDerSubmodule_two_eq_derivation`,
  `NonAssocRing.leibnizDerSubmodule_two_eq_derivation`,
  `NonAssocRing.leftLeibnizDerSubmodule_two_eq_derivation`,
  `NonAssocRing.rightLeibnizDerSubmodule_two_eq_derivation`
- `NonAssocRing.BracketTree.eval_mem_lowerPower`,
  `NonAssocRing.id_mem_leibnizDerSet_of_isNilpotent`,
  `NonAssocRing.exists_isUnit_leibnizDer_of_isNilpotent`,
  `NonAssocRing.exists_isUnit_leftLeibnizDer_of_isNilpotent`,
  `NonAssocRing.BracketTree.eval_commutatorRing_mem_lowerCentralSeries`,
  `NonAssocRing.exists_isUnit_leibnizDer_of_lie_isNilpotent`
- `NonAssocRing.zmod2_leftLeibnizDerSet_witness`
-/

public section

namespace NonAssocRing

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Bracket trees, arrangements, and multilinear realization -/

section BracketArrangements

/-- A full binary tree representing an arrangement of brackets in a nonassociative product. -/
inductive BracketTree : Type
  | leaf : BracketTree
  | node : BracketTree → BracketTree → BracketTree
  deriving DecidableEq

/-- The number of leaves (factors) of a bracket arrangement. -/
@[expose]
def BracketTree.leaves : BracketTree → ℕ
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

/-- A leaf has `1` factor. -/
@[simp] theorem BracketTree.leaves_leaf : BracketTree.leaf.leaves = 1 := rfl

/-- The number of leaves of a node is the sum of the numbers of leaves of its subtrees. -/
@[simp] theorem BracketTree.leaves_node (l r : BracketTree) :
    (BracketTree.node l r).leaves = l.leaves + r.leaves := rfl

/-- Every bracket arrangement has at least one leaf. -/
theorem BracketTree.leaves_pos (t : BracketTree) : 0 < t.leaves := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | node l r ihl _ => exact Nat.add_pos_left ihl r.leaves

/-- The left-associated bracket tree $l(n)$ of length $n$:
$(\cdots((x_1 x_2) x_3)\cdots) x_n$ (for $n \ge 1$). -/
def BracketTree.leftTree : ℕ → BracketTree
  | 0 => .leaf
  | 1 => .leaf
  | n + 2 => .node (leftTree (n + 1)) .leaf

/-- The right-associated bracket tree $r(n)$ of length $n$:
$x_1(x_2(\cdots(x_{n-1} x_n)\cdots))$ (for $n \ge 1$). -/
def BracketTree.rightTree : ℕ → BracketTree
  | 0 => .leaf
  | 1 => .leaf
  | n + 2 => .node .leaf (rightTree (n + 1))

/-- `leftTree n` has `n` leaves for every `n ≥ 1`. -/
@[simp]
theorem BracketTree.leftTree_leaves {n : ℕ} (hn : 1 ≤ n) : (leftTree n).leaves = n := by
  match n with
  | 0 => omega
  | 1 => rfl
  | k + 2 =>
    simp only [leftTree, leaves_node, leaves_leaf]
    have ih := leftTree_leaves (n := k + 1) (by omega)
    omega

/-- `rightTree n` has `n` leaves for every `n ≥ 1`. -/
@[simp]
theorem BracketTree.rightTree_leaves {n : ℕ} (hn : 1 ≤ n) : (rightTree n).leaves = n := by
  match n with
  | 0 => omega
  | 1 => rfl
  | k + 2 =>
    simp only [rightTree, leaves_node, leaves_leaf]
    have ih := rightTree_leaves (n := k + 1) (by omega)
    omega

/-- The type of all bracket arrangements of length `n`. -/
@[ext]
structure BracketArrangement (n : ℕ) : Type where
  /-- The underlying full binary tree. -/
  tree : BracketTree
  /-- Proof that the tree has `n` leaves. -/
  leaves_eq : tree.leaves = n

/-- The left-associated bracket arrangement of length $n \ge 1$. -/
def leftArrangement {n : ℕ} (hn : 1 ≤ n) : BracketArrangement n :=
  ⟨BracketTree.leftTree n, BracketTree.leftTree_leaves hn⟩

/-- The right-associated bracket arrangement of length $n \ge 1$. -/
def rightArrangement {n : ℕ} (hn : 1 ≤ n) : BracketArrangement n :=
  ⟨BracketTree.rightTree n, BracketTree.rightTree_leaves hn⟩

/-- Evaluation of a bracket tree `t` on a tuple `x : Fin t.leaves → A` in a magma `A`. -/
def BracketTree.eval {A : Type*} [Mul A] : (t : BracketTree) → (Fin t.leaves → A) → A
  | .leaf, x => x ⟨0, Nat.zero_lt_one⟩
  | .node l r, x =>
    eval l (fun i ↦ x (Fin.castAdd r.leaves i)) * eval r (fun j ↦ x (Fin.natAdd l.leaves j))

/-- Evaluating a leaf tree on a `1`-tuple returns its unique entry. -/
@[simp]
theorem BracketTree.eval_leaf {A : Type*} [Mul A] (x : Fin 1 → A) :
    BracketTree.leaf.eval x = x 0 := by
  rfl

/-- Evaluating a node tree multiplies the evaluations on the left and right subtrees. -/
@[simp]
theorem BracketTree.eval_node {A : Type*} [Mul A] (l r : BracketTree)
    (x : Fin (l.leaves + r.leaves) → A) :
    (BracketTree.node l r).eval x =
      l.eval (fun i ↦ x (Fin.castAdd r.leaves i)) *
        r.eval (fun j ↦ x (Fin.natAdd l.leaves j)) := by
  rfl

/-- Evaluation of a bracket arrangement `f : BracketArrangement n` on `x : Fin n → A`. -/
def BracketArrangement.eval {A : Type*} [Mul A] {n : ℕ} (f : BracketArrangement n)
    (x : Fin n → A) : A :=
  f.tree.eval (x ∘ Fin.cast f.leaves_eq)

/-- Definitional unfolding of `BracketArrangement.eval`. -/
theorem BracketArrangement.eval_def {A : Type*} [Mul A] {n : ℕ} (f : BracketArrangement n)
    (x : Fin n → A) :
    f.eval x = f.tree.eval (x ∘ Fin.cast f.leaves_eq) := by
  rfl

/-- Evaluating `leftArrangement` of length `1` returns the unique entry. -/
@[simp] theorem leftArrangement_eval_one {A : Type*} [Mul A] (x : Fin 1 → A) :
    (leftArrangement (le_refl 1)).eval x = x 0 := by rfl

/-- Recursive evaluation formula for `leftArrangement` of length `n + 2`:
`l(n + 2)(x) = l(n + 1)(x ∘ Fin.castSucc) * x (Fin.last (n + 1))`. -/
theorem leftArrangement_eval_add_two {A : Type*} [Mul A] (n : ℕ) (x : Fin (n + 2) → A) :
    (leftArrangement (by omega : 1 ≤ n + 2)).eval x =
      (leftArrangement (by omega : 1 ≤ n + 1)).eval (fun i ↦ x i.castSucc) *
        x (Fin.last (n + 1)) := by
  dsimp only [BracketArrangement.eval, leftArrangement, BracketTree.leftTree, BracketTree.eval,
    Function.comp_apply]
  congr 1
  exact congrArg x (Fin.ext (by
    simp only [Fin.val_last]
    exact BracketTree.leftTree_leaves (by omega : 1 ≤ n + 1)))

private theorem castAdd_ne_of_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem castAdd_inj_ne {m n : ℕ} {i j : Fin m} (h : i ≠ j) :
    Fin.castAdd n i ≠ Fin.castAdd n j :=
  fun e ↦ h (Fin.ext (by simpa only [Fin.val_castAdd] using congrArg Fin.val e))

private theorem natAdd_inj_ne {m n : ℕ} {i j : Fin n} (h : i ≠ j) :
    Fin.natAdd m i ≠ Fin.natAdd m j := fun e ↦ by
  have hv := congrArg Fin.val e
  simp only [Fin.val_natAdd] at hv
  exact h (Fin.ext (by omega))

private theorem bracketTree_eval_add_at {A : Type*} [NonUnitalNonAssocRing A] :
    ∀ (t : BracketTree) (x y z : Fin t.leaves → A) (i : Fin t.leaves),
      z i = x i + y i → (∀ j, j ≠ i → z j = x j ∧ z j = y j) →
        t.eval z = t.eval x + t.eval y
  | .leaf, x, y, z, i, hi, _ => by
    have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin BracketTree.leaf.leaves) = i :=
      Fin.ext (by change 0 = i.val; have := i.isLt; change i.val < 1 at this; omega)
    change z ⟨0, Nat.zero_lt_one⟩ = x ⟨0, Nat.zero_lt_one⟩ + y ⟨0, Nat.zero_lt_one⟩
    rw [h0, hi]
  | .node l r, x, y, z, i, hi, hne => by
    dsimp only [BracketTree.eval]
    by_cases h : i.val < l.leaves
    · obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin l.leaves, i = Fin.castAdd r.leaves i₀ :=
        ⟨⟨i.val, h⟩, Fin.ext rfl⟩
      have hl := bracketTree_eval_add_at l (fun k ↦ x (Fin.castAdd r.leaves k))
        (fun k ↦ y (Fin.castAdd r.leaves k)) (fun k ↦ z (Fin.castAdd r.leaves k))
        i₀ hi (fun k hk ↦ hne _ (castAdd_inj_ne hk))
      have hrx : (fun k ↦ z (Fin.natAdd l.leaves k)) = fun k ↦ x (Fin.natAdd l.leaves k) :=
        funext fun k ↦ (hne _ (castAdd_ne_of_natAdd i₀ k).symm).1
      have hry : (fun k ↦ z (Fin.natAdd l.leaves k)) = fun k ↦ y (Fin.natAdd l.leaves k) :=
        funext fun k ↦ (hne _ (castAdd_ne_of_natAdd i₀ k).symm).2
      rw [hl, ← hrx, ← hry, add_mul]
    · obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin r.leaves, i = Fin.natAdd l.leaves j₀ :=
        ⟨⟨i.val - l.leaves, by
          have := i.isLt; change i.val < l.leaves + r.leaves at this; omega⟩,
          Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
      have hr := bracketTree_eval_add_at r (fun k ↦ x (Fin.natAdd l.leaves k))
        (fun k ↦ y (Fin.natAdd l.leaves k)) (fun k ↦ z (Fin.natAdd l.leaves k))
        j₀ hi (fun k hk ↦ hne _ (natAdd_inj_ne hk))
      have hlx : (fun k ↦ z (Fin.castAdd r.leaves k)) = fun k ↦ x (Fin.castAdd r.leaves k) :=
        funext fun k ↦ (hne _ (castAdd_ne_of_natAdd k j₀)).1
      have hly : (fun k ↦ z (Fin.castAdd r.leaves k)) = fun k ↦ y (Fin.castAdd r.leaves k) :=
        funext fun k ↦ (hne _ (castAdd_ne_of_natAdd k j₀)).2
      rw [hr, ← hlx, ← hly, mul_add]

private theorem bracketTree_eval_smul_at {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    ∀ (t : BracketTree) (x y : Fin t.leaves → A) (i : Fin t.leaves) (c : R),
      y i = c • x i → (∀ j, j ≠ i → y j = x j) → t.eval y = c • t.eval x
  | .leaf, x, y, i, c, hi, _ => by
    have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin BracketTree.leaf.leaves) = i :=
      Fin.ext (by change 0 = i.val; have := i.isLt; change i.val < 1 at this; omega)
    change y ⟨0, Nat.zero_lt_one⟩ = c • x ⟨0, Nat.zero_lt_one⟩
    rw [h0, hi]
  | .node l r, x, y, i, c, hi, hne => by
    dsimp only [BracketTree.eval]
    by_cases h : i.val < l.leaves
    · obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin l.leaves, i = Fin.castAdd r.leaves i₀ :=
        ⟨⟨i.val, h⟩, Fin.ext rfl⟩
      have hl := bracketTree_eval_smul_at l (fun k ↦ x (Fin.castAdd r.leaves k))
        (fun k ↦ y (Fin.castAdd r.leaves k)) i₀ c hi (fun k hk ↦ hne _ (castAdd_inj_ne hk))
      have hr : (fun k ↦ y (Fin.natAdd l.leaves k)) = fun k ↦ x (Fin.natAdd l.leaves k) :=
        funext fun k ↦ hne _ (castAdd_ne_of_natAdd i₀ k).symm
      rw [hl, hr, smul_mul_assoc]
    · obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin r.leaves, i = Fin.natAdd l.leaves j₀ :=
        ⟨⟨i.val - l.leaves, by
          have := i.isLt; change i.val < l.leaves + r.leaves at this; omega⟩,
          Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
      have hr := bracketTree_eval_smul_at r (fun k ↦ x (Fin.natAdd l.leaves k))
        (fun k ↦ y (Fin.natAdd l.leaves k)) j₀ c hi (fun k hk ↦ hne _ (natAdd_inj_ne hk))
      have hl : (fun k ↦ y (Fin.castAdd r.leaves k)) = fun k ↦ x (Fin.castAdd r.leaves k) :=
        funext fun k ↦ hne _ (castAdd_ne_of_natAdd k j₀)
      rw [hr, hl, mul_smul_comm]

/-- Viewing a bracket arrangement product as an $R$-multilinear map $A^n \to A$ for any
nonassociative $R$-algebra $A$. -/
def BracketArrangement.toMultilinearMap (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {n : ℕ}
    (f : BracketArrangement n) : (Fin n → A) →ₘₗ[R] A where
  toFun x := f.eval x
  map_update_add' m i x y := by
    simp only [BracketArrangement.eval_def]
    refine bracketTree_eval_add_at f.tree _ _ _ (Fin.cast f.leaves_eq.symm i) ?_ ?_
    · have hci : Fin.cast f.leaves_eq (Fin.cast f.leaves_eq.symm i) = i := Fin.ext rfl
      simp only [Function.comp_apply, hci, Function.update_self]
    · intro j hj
      have hji : Fin.cast f.leaves_eq j ≠ i := by
        intro heq; apply hj; exact Fin.ext (by simpa using congrArg Fin.val heq)
      simp only [Function.comp_apply, Function.update_of_ne hji, and_self]
  map_update_smul' m i c x := by
    simp only [BracketArrangement.eval_def]
    refine bracketTree_eval_smul_at f.tree _ _ (Fin.cast f.leaves_eq.symm i) c ?_ ?_
    · have hci : Fin.cast f.leaves_eq (Fin.cast f.leaves_eq.symm i) = i := Fin.ext rfl
      simp only [Function.comp_apply, hci, Function.update_self]
    · intro j hj
      have hji : Fin.cast f.leaves_eq j ≠ i := by
        intro heq; apply hj; exact Fin.ext (by simpa using congrArg Fin.val heq)
      simp only [Function.comp_apply, Function.update_of_ne hji]

/-- Pointwise evaluation of `BracketArrangement.toMultilinearMap`. -/
@[simp]
theorem BracketArrangement.toMultilinearMap_apply (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} (f : BracketArrangement n) (x : Fin n → A) :
    f.toMultilinearMap R A x = f.eval x := by
  rfl

end BracketArrangements

/-! ### 2. $f$-Leibniz, order-$n$ Leibniz, and left/right Leibniz derivations -/

section LeibnizDerivations

/-- An endomorphism $D \in \mathrm{End}_R(A)$ is an $f$-Leibniz derivation for
$f \in \mathcal{F}_n$ if $D(f(x)) = \sum_{i=1}^n f(x[i \mapsto D(x_i)])$ for all
$x \in A^n$. -/
def IsFLeibnizDer (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {n : ℕ} (f : BracketArrangement n) (D : Module.End R A) : Prop :=
  ∀ x : Fin n → A, D (f.eval x) = ∑ i : Fin n, f.eval (Function.update x i (D (x i)))

/-- Definitional characterization of `IsFLeibnizDer`. -/
theorem isFLeibnizDer_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {n : ℕ} (f : BracketArrangement n) (D : Module.End R A) :
    IsFLeibnizDer R A f D =
      ∀ x : Fin n → A, D (f.eval x) = ∑ i : Fin n, f.eval (Function.update x i (D (x i))) := by
  rfl

/-- Pointwise characterization of `IsFLeibnizDer`. -/
theorem isFLeibnizDer_iff {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {n : ℕ} {f : BracketArrangement n} {D : Module.End R A} :
    IsFLeibnizDer R A f D ↔
      ∀ x : Fin n → A, D (f.eval x) = ∑ i : Fin n, f.eval (Function.update x i (D (x i))) :=
  Iff.rfl

section LeibnizClosure

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

private theorem isFLeibnizDer_zero {n : ℕ} (f : BracketArrangement n) :
    IsFLeibnizDer R A f (0 : Module.End R A) := by
  intro x
  let μ := f.toMultilinearMap R A
  simp only [← BracketArrangement.toMultilinearMap_apply R A f]
  change (0 : Module.End R A) (μ x) =
    ∑ i : Fin n, μ (Function.update x i ((0 : Module.End R A) (x i)))
  simp only [LinearMap.zero_apply, MultilinearMap.map_update_zero, Finset.sum_const_zero]

private theorem isFLeibnizDer_add {n : ℕ} {f : BracketArrangement n} {D₁ D₂ : Module.End R A}
    (h₁ : IsFLeibnizDer R A f D₁) (h₂ : IsFLeibnizDer R A f D₂) :
    IsFLeibnizDer R A f (D₁ + D₂) := by
  intro x
  let μ := f.toMultilinearMap R A
  have h₁' := h₁ x
  have h₂' := h₂ x
  simp only [← BracketArrangement.toMultilinearMap_apply R A f] at h₁' h₂' ⊢
  change D₁ (μ x) + D₂ (μ x) =
    ∑ i : Fin n, μ (Function.update x i (D₁ (x i) + D₂ (x i)))
  rw [h₁', h₂', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (μ.map_update_add x i (D₁ (x i)) (D₂ (x i))).symm

private theorem isFLeibnizDer_smul {n : ℕ} {f : BracketArrangement n} (c : R)
    {D : Module.End R A} (hD : IsFLeibnizDer R A f D) :
    IsFLeibnizDer R A f (c • D) := by
  intro x
  let μ := f.toMultilinearMap R A
  have hD' := hD x
  simp only [← BracketArrangement.toMultilinearMap_apply R A f] at hD' ⊢
  change c • D (μ x) = ∑ i : Fin n, μ (Function.update x i (c • D (x i)))
  rw [hD', Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul := μ.map_update_smul x i c (D (x i))
  rw [RingHom.id_apply] at hsmul
  exact hsmul.symm

private theorem isFLeibnizDer_lie {n : ℕ} {f : BracketArrangement n} {D₁ D₂ : Module.End R A}
    (h₁ : IsFLeibnizDer R A f D₁) (h₂ : IsFLeibnizDer R A f D₂) :
    IsFLeibnizDer R A f ⁅D₁, D₂⁆ := by
  intro x
  let μ := f.toMultilinearMap R A
  have hcomp (X Y : Module.End R A)
      (hX : IsFLeibnizDer R A f X) (hY : IsFLeibnizDer R A f Y) :
      X (Y (μ x)) =
        ∑ i : Fin n, μ (Function.update x i (X (Y (x i)))) +
          ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else
            μ (Function.update (Function.update x i (Y (x i))) j (X (x j))) := by
    have hYx : Y (μ x) = ∑ i : Fin n, μ (Function.update x i (Y (x i))) := by
      simpa [μ] using hY x
    rw [hYx, map_sum]
    have hXstep (i : Fin n) :
        X (μ (Function.update x i (Y (x i)))) =
          ∑ j : Fin n, μ (Function.update (Function.update x i (Y (x i))) j
            (X (Function.update x i (Y (x i)) j))) := by
      simpa [μ] using hX (Function.update x i (Y (x i)))
    simp_rw [hXstep]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm (j : Fin n) :
        μ (Function.update (Function.update x i (Y (x i))) j
            (X (Function.update x i (Y (x i)) j))) =
          (if i = j then μ (Function.update x i (X (Y (x i)))) else 0) +
            if i = j then 0 else
              μ (Function.update (Function.update x i (Y (x i))) j (X (x j))) := by
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, hij.symm]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsymm :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : A) else
          μ (Function.update (Function.update x i (D₂ (x i))) j (D₁ (x j)))) =
        ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else
          μ (Function.update (Function.update x i (D₁ (x i))) j (D₂ (x j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji, hji.symm, Function.update_comm hji]
  have h12 := hcomp D₁ D₂ h₁ h₂
  have h21 := hcomp D₂ D₁ h₂ h₁
  have hlie : ⁅D₁, D₂⁆ (μ x) = D₁ (D₂ (μ x)) - D₂ (D₁ (μ x)) := by
    simp [Ring.lie_def]
  have hrhs :
      (∑ i : Fin n, μ (Function.update x i (⁅D₁, D₂⁆ (x i)))) =
        (∑ i : Fin n, μ (Function.update x i (D₁ (D₂ (x i))))) -
          ∑ i : Fin n, μ (Function.update x i (D₂ (D₁ (x i)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hli : ⁅D₁, D₂⁆ (x i) = D₁ (D₂ (x i)) - D₂ (D₁ (x i)) := by
      simp [Ring.lie_def]
    rw [hli, μ.map_update_sub]
  simp only [← BracketArrangement.toMultilinearMap_apply R A f]
  change ⁅D₁, D₂⁆ (μ x) = ∑ i : Fin n, μ (Function.update x i (⁅D₁, D₂⁆ (x i)))
  rw [hlie, h12, h21, hsymm, hrhs]
  abel

end LeibnizClosure

section LeibnizSubstructures

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The Lie subalgebra $\mathrm{LDer}_f(A) \subseteq \mathrm{End}_R(A)$ of $f$-Leibniz
derivations under the commutator bracket. -/
def fLeibnizDerLieSubalgebra {n : ℕ} (f : BracketArrangement n) :
    LieSubalgebra R (Module.End R A) where
  carrier := {D | IsFLeibnizDer R A f D}
  add_mem' := isFLeibnizDer_add
  zero_mem' := isFLeibnizDer_zero f
  smul_mem' := isFLeibnizDer_smul
  lie_mem' := isFLeibnizDer_lie

/-- Definitional characterization of the carrier of `fLeibnizDerLieSubalgebra`. -/
theorem fLeibnizDerLieSubalgebra_def {n : ℕ} (f : BracketArrangement n) :
    (fLeibnizDerLieSubalgebra R A f : Set (Module.End R A)) = {D | IsFLeibnizDer R A f D} := by
  rfl

variable {R A} in
/-- Membership characterization for `fLeibnizDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_fLeibnizDerLieSubalgebra_iff {n : ℕ} {f : BracketArrangement n}
    {D : Module.End R A} :
    D ∈ fLeibnizDerLieSubalgebra R A f ↔ IsFLeibnizDer R A f D :=
  Iff.rfl

/-- The $R$-submodule $\mathrm{LDer}_f(A) \subseteq \mathrm{End}_R(A)$ of $f$-Leibniz
derivations of `A`. -/
def fLeibnizDerSubmodule {n : ℕ} (f : BracketArrangement n) :
    Submodule R (Module.End R A) :=
  (fLeibnizDerLieSubalgebra R A f).toSubmodule

/-- Definitional characterization of `fLeibnizDerSubmodule`. -/
theorem fLeibnizDerSubmodule_def {n : ℕ} (f : BracketArrangement n) :
    fLeibnizDerSubmodule R A f = (fLeibnizDerLieSubalgebra R A f).toSubmodule := by
  rfl

/-- Underlying submodule of `fLeibnizDerLieSubalgebra`. -/
theorem toSubmodule_fLeibnizDerLieSubalgebra {n : ℕ} (f : BracketArrangement n) :
    (fLeibnizDerLieSubalgebra R A f).toSubmodule = fLeibnizDerSubmodule R A f := by
  rfl

variable {R A} in
/-- Membership characterization for `fLeibnizDerSubmodule`. -/
@[simp, grind =]
theorem mem_fLeibnizDerSubmodule_iff {n : ℕ} {f : BracketArrangement n} {D : Module.End R A} :
    D ∈ fLeibnizDerSubmodule R A f ↔ IsFLeibnizDer R A f D := by
  rw [fLeibnizDerSubmodule_def, LieSubalgebra.mem_toSubmodule, mem_fLeibnizDerLieSubalgebra_iff]

/-- The submodule $\mathrm{LDer}_n(A) = \bigcap_{f \in \mathcal{F}_n} \mathrm{LDer}_f(A)$ of
Leibniz derivations of order `n`. -/
noncomputable def leibnizDerSubmodule (n : ℕ) : Submodule R (Module.End R A) :=
  ⨅ f : BracketArrangement n, fLeibnizDerSubmodule R A f

/-- Definitional characterization of `leibnizDerSubmodule`. -/
theorem leibnizDerSubmodule_def (n : ℕ) :
    leibnizDerSubmodule R A n = ⨅ f : BracketArrangement n, fLeibnizDerSubmodule R A f := by
  rfl

variable {R A} in
/-- Membership characterization for `leibnizDerSubmodule`. -/
theorem mem_leibnizDerSubmodule_iff {n : ℕ} {D : Module.End R A} :
    D ∈ leibnizDerSubmodule R A n ↔ ∀ f : BracketArrangement n, IsFLeibnizDer R A f D := by
  simp [leibnizDerSubmodule_def]

/-- The Lie subalgebra $\mathrm{LDer}_n(A) = \bigcap_{f \in \mathcal{F}_n} \mathrm{LDer}_f(A)$
of Leibniz derivations of order `n` under the commutator bracket. -/
noncomputable def leibnizDerLieSubalgebra (n : ℕ) : LieSubalgebra R (Module.End R A) :=
  ⨅ f : BracketArrangement n, fLeibnizDerLieSubalgebra R A f

/-- Definitional characterization of `leibnizDerLieSubalgebra`. -/
theorem leibnizDerLieSubalgebra_def (n : ℕ) :
    leibnizDerLieSubalgebra R A n =
      ⨅ f : BracketArrangement n, fLeibnizDerLieSubalgebra R A f := by
  rfl

variable {R A} in
/-- Membership characterization for `leibnizDerLieSubalgebra`. -/
theorem mem_leibnizDerLieSubalgebra_iff {n : ℕ} {D : Module.End R A} :
    D ∈ leibnizDerLieSubalgebra R A n ↔ ∀ f : BracketArrangement n, IsFLeibnizDer R A f D := by
  rw [leibnizDerLieSubalgebra_def, ← SetLike.mem_coe, iInf, LieSubalgebra.coe_sInf]
  simp only [Set.mem_iInter, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    SetLike.mem_coe, mem_fLeibnizDerLieSubalgebra_iff]

/-- Underlying submodule of `leibnizDerLieSubalgebra`. -/
theorem toSubmodule_leibnizDerLieSubalgebra (n : ℕ) :
    (leibnizDerLieSubalgebra R A n).toSubmodule = leibnizDerSubmodule R A n := by
  ext D
  simp only [LieSubalgebra.mem_toSubmodule, mem_leibnizDerLieSubalgebra_iff,
    mem_leibnizDerSubmodule_iff]

/-- The submodule $\mathrm{LDer}_{l(n)}(A)$ of left Leibniz derivations of order `n ≥ 1`. -/
def leftLeibnizDerSubmodule {n : ℕ} (hn : 1 ≤ n) : Submodule R (Module.End R A) :=
  fLeibnizDerSubmodule R A (leftArrangement hn)

/-- Definitional characterization of `leftLeibnizDerSubmodule`. -/
theorem leftLeibnizDerSubmodule_def {n : ℕ} (hn : 1 ≤ n) :
    leftLeibnizDerSubmodule R A hn = fLeibnizDerSubmodule R A (leftArrangement hn) := by
  rfl

variable {R A} in
/-- Membership characterization for `leftLeibnizDerSubmodule`. -/
@[simp, grind =]
theorem mem_leftLeibnizDerSubmodule_iff {n : ℕ} {hn : 1 ≤ n} {D : Module.End R A} :
    D ∈ leftLeibnizDerSubmodule R A hn ↔ IsFLeibnizDer R A (leftArrangement hn) D := by
  rw [leftLeibnizDerSubmodule_def, mem_fLeibnizDerSubmodule_iff]

/-- The Lie subalgebra $\mathrm{LDer}_{l(n)}(A) \subseteq \mathrm{End}_R(A)$ of left Leibniz
derivations of order `n ≥ 1`. -/
def leftLeibnizDerLieSubalgebra {n : ℕ} (hn : 1 ≤ n) : LieSubalgebra R (Module.End R A) :=
  fLeibnizDerLieSubalgebra R A (leftArrangement hn)

/-- Definitional characterization of `leftLeibnizDerLieSubalgebra`. -/
theorem leftLeibnizDerLieSubalgebra_def {n : ℕ} (hn : 1 ≤ n) :
    leftLeibnizDerLieSubalgebra R A hn = fLeibnizDerLieSubalgebra R A (leftArrangement hn) := by
  rfl

/-- Underlying submodule of `leftLeibnizDerLieSubalgebra`. -/
theorem toSubmodule_leftLeibnizDerLieSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    (leftLeibnizDerLieSubalgebra R A hn).toSubmodule = leftLeibnizDerSubmodule R A hn := by
  rfl

variable {R A} in
/-- Membership characterization for `leftLeibnizDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_leftLeibnizDerLieSubalgebra_iff {n : ℕ} {hn : 1 ≤ n} {D : Module.End R A} :
    D ∈ leftLeibnizDerLieSubalgebra R A hn ↔ IsFLeibnizDer R A (leftArrangement hn) D := by
  rw [leftLeibnizDerLieSubalgebra_def, mem_fLeibnizDerLieSubalgebra_iff]

/-- The submodule $\mathrm{LDer}_{r(n)}(A)$ of right Leibniz derivations of order `n ≥ 1`. -/
def rightLeibnizDerSubmodule {n : ℕ} (hn : 1 ≤ n) : Submodule R (Module.End R A) :=
  fLeibnizDerSubmodule R A (rightArrangement hn)

/-- Definitional characterization of `rightLeibnizDerSubmodule`. -/
theorem rightLeibnizDerSubmodule_def {n : ℕ} (hn : 1 ≤ n) :
    rightLeibnizDerSubmodule R A hn = fLeibnizDerSubmodule R A (rightArrangement hn) := by
  rfl

variable {R A} in
/-- Membership characterization for `rightLeibnizDerSubmodule`. -/
@[simp, grind =]
theorem mem_rightLeibnizDerSubmodule_iff {n : ℕ} {hn : 1 ≤ n} {D : Module.End R A} :
    D ∈ rightLeibnizDerSubmodule R A hn ↔ IsFLeibnizDer R A (rightArrangement hn) D := by
  rw [rightLeibnizDerSubmodule_def, mem_fLeibnizDerSubmodule_iff]

/-- The Lie subalgebra $\mathrm{LDer}_{r(n)}(A) \subseteq \mathrm{End}_R(A)$ of right Leibniz
derivations of order `n ≥ 1`. -/
def rightLeibnizDerLieSubalgebra {n : ℕ} (hn : 1 ≤ n) : LieSubalgebra R (Module.End R A) :=
  fLeibnizDerLieSubalgebra R A (rightArrangement hn)

/-- Definitional characterization of `rightLeibnizDerLieSubalgebra`. -/
theorem rightLeibnizDerLieSubalgebra_def {n : ℕ} (hn : 1 ≤ n) :
    rightLeibnizDerLieSubalgebra R A hn = fLeibnizDerLieSubalgebra R A (rightArrangement hn) := by
  rfl

/-- Underlying submodule of `rightLeibnizDerLieSubalgebra`. -/
theorem toSubmodule_rightLeibnizDerLieSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    (rightLeibnizDerLieSubalgebra R A hn).toSubmodule = rightLeibnizDerSubmodule R A hn := by
  rfl

variable {R A} in
/-- Membership characterization for `rightLeibnizDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_rightLeibnizDerLieSubalgebra_iff {n : ℕ} {hn : 1 ≤ n} {D : Module.End R A} :
    D ∈ rightLeibnizDerLieSubalgebra R A hn ↔ IsFLeibnizDer R A (rightArrangement hn) D := by
  rw [rightLeibnizDerLieSubalgebra_def, mem_fLeibnizDerLieSubalgebra_iff]

/-- The set $\mathrm{LDer}(A) = \bigcup_{n \ge 2} \mathrm{LDer}_n(A)$ of Leibniz derivations of
arbitrary order $n \ge 2$. -/
def leibnizDerSet : Set (Module.End R A) :=
  {D | ∃ n : ℕ, 2 ≤ n ∧ D ∈ leibnizDerSubmodule R A n}

/-- Definitional characterization of `leibnizDerSet`. -/
theorem leibnizDerSet_def :
    leibnizDerSet R A = {D | ∃ n : ℕ, 2 ≤ n ∧ D ∈ leibnizDerSubmodule R A n} := by
  rfl

variable {R A} in
/-- Membership characterization for `leibnizDerSet`. -/
theorem mem_leibnizDerSet_iff {D : Module.End R A} :
    D ∈ leibnizDerSet R A ↔ ∃ n : ℕ, 2 ≤ n ∧ D ∈ leibnizDerSubmodule R A n :=
  Iff.rfl

/-- The set $\mathrm{LDer}_l(A) = \bigcup_{n \ge 2} \mathrm{LDer}_{l(n)}(A)$ of left Leibniz
derivations of arbitrary order $n \ge 2$. -/
def leftLeibnizDerSet : Set (Module.End R A) :=
  {D | ∃ (n : ℕ) (_ : 2 ≤ n), D ∈ leftLeibnizDerSubmodule R A (by omega : 1 ≤ n)}

/-- Definitional characterization of `leftLeibnizDerSet`. -/
theorem leftLeibnizDerSet_def :
    leftLeibnizDerSet R A =
      {D | ∃ (n : ℕ) (_ : 2 ≤ n), D ∈ leftLeibnizDerSubmodule R A (by omega : 1 ≤ n)} := by
  rfl

variable {R A} in
/-- Membership characterization for `leftLeibnizDerSet`. -/
theorem mem_leftLeibnizDerSet_iff {D : Module.End R A} :
    D ∈ leftLeibnizDerSet R A ↔
      ∃ (n : ℕ) (_ : 2 ≤ n), D ∈ leftLeibnizDerSubmodule R A (by omega : 1 ≤ n) :=
  Iff.rfl

/-- The set $\mathrm{LDer}_r(A) = \bigcup_{n \ge 2} \mathrm{LDer}_{r(n)}(A)$ of right Leibniz
derivations of arbitrary order $n \ge 2$. -/
def rightLeibnizDerSet : Set (Module.End R A) :=
  {D | ∃ (n : ℕ) (_ : 2 ≤ n), D ∈ rightLeibnizDerSubmodule R A (by omega : 1 ≤ n)}

/-- Definitional characterization of `rightLeibnizDerSet`. -/
theorem rightLeibnizDerSet_def :
    rightLeibnizDerSet R A =
      {D | ∃ (n : ℕ) (_ : 2 ≤ n), D ∈ rightLeibnizDerSubmodule R A (by omega : 1 ≤ n)} := by
  rfl

variable {R A} in
/-- Membership characterization for `rightLeibnizDerSet`. -/
theorem mem_rightLeibnizDerSet_iff {D : Module.End R A} :
    D ∈ rightLeibnizDerSet R A ↔
      ∃ (n : ℕ) (_ : 2 ≤ n), D ∈ rightLeibnizDerSubmodule R A (by omega : 1 ≤ n) :=
  Iff.rfl

end LeibnizSubstructures

end LeibnizDerivations

/-! ### 3. `(-1, 1)`-algebras -/

section MinusOneOne

/-- A nonassociative ring `A` is a `(-1, 1)`-ring if it is right alternative and satisfies the
cyclic associator identity `[x, y, z] + [y, z, x] + [z, x, y] = 0` for all `x, y, z : A`. -/
def IsMinusOneOne (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  IsRightAlternative A ∧ ∀ x y z : A, associator x y z + associator y z x + associator z x y = 0

/-- Definitional characterization of `IsMinusOneOne`. -/
theorem isMinusOneOne_def (A : Type*) [NonUnitalNonAssocRing A] :
    IsMinusOneOne A =
      (IsRightAlternative A ∧
        ∀ x y z : A, associator x y z + associator y z x + associator z x y = 0) := by
  rfl

/-- Characterization of `IsMinusOneOne`. -/
theorem isMinusOneOne_iff {A : Type*} [NonUnitalNonAssocRing A] :
    IsMinusOneOne A ↔
      IsRightAlternative A ∧
        ∀ x y z : A, associator x y z + associator y z x + associator z x y = 0 :=
  Iff.rfl

/-- Every associative non-unital ring is a `(-1, 1)`-ring. -/
theorem isMinusOneOne_of_nonUnitalRing {A : Type*} [NonUnitalRing A] : IsMinusOneOne A := by
  refine ⟨inferInstance, fun x y z ↦ ?_⟩
  simp [associator_eq_zero]

/-- The split octonions `TauCeti.Octonion ℚ` are alternative but not `(-1, 1)`. -/
theorem not_isMinusOneOne_octonion_rat : ¬ IsMinusOneOne (TauCeti.Octonion ℚ) := by
  intro h
  let x : TauCeti.Octonion ℚ := ⟨0, 0, ![1, 0, 0], 0⟩
  let y : TauCeti.Octonion ℚ := ⟨0, 0, 0, ![1, 0, 0]⟩
  let z : TauCeti.Octonion ℚ := ⟨0, 0, ![0, 1, 0], 0⟩
  have hcyc := h.2 x y z
  rw [associator_cycle_left x y z, associator_cycle_right x y z] at hcyc
  have hv := congrArg (fun w : TauCeti.Octonion ℚ ↦ w.v 1) hcyc
  simp only [x, y, z, TauCeti.Octonion.add_v, Pi.add_apply, TauCeti.Octonion.zero_v,
    Pi.zero_apply, associator_apply, TauCeti.Octonion.sub_v, TauCeti.Octonion.mul_v,
    TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b, TauCeti.Octonion.mul_w, mul_zero,
    Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.dotProduct_of_isEmpty,
    mul_one, add_zero, zero_add, one_smul, zero_smul, smul_zero, LinearMap.zero_apply,
    map_zero, sub_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hv
  norm_num at hv

end MinusOneOne

/-! ### 4. Reduction of order-two Leibniz derivations to ordinary derivations -/

section OrderTwoReduction

/-- There is a unique bracket arrangement of length `2`, namely `node leaf leaf`. -/
theorem bracketArrangement_two_eq (f : BracketArrangement 2) :
    f = ⟨BracketTree.node BracketTree.leaf BracketTree.leaf, rfl⟩ := by
  obtain ⟨t, ht⟩ := f
  cases t with
  | leaf =>
    simp only [BracketTree.leaves_leaf] at ht
    omega
  | node l r =>
    cases l with
    | leaf =>
      cases r with
      | leaf => rfl
      | node rl rr =>
        have h1 := rl.leaves_pos
        have h2 := rr.leaves_pos
        simp only [BracketTree.leaves_node, BracketTree.leaves_leaf] at ht
        omega
    | node ll lr =>
      have h1 := ll.leaves_pos
      have h2 := lr.leaves_pos
      have h3 := r.leaves_pos
      simp only [BracketTree.leaves_node] at ht
      omega

private theorem eval_two_node {A : Type*} [Mul A] (x : Fin 2 → A) :
    (⟨BracketTree.node BracketTree.leaf BracketTree.leaf, rfl⟩ : BracketArrangement 2).eval x =
      x 0 * x 1 := by
  dsimp only [BracketArrangement.eval, BracketTree.eval]
  rfl

/-- For any bracket arrangement `f` of length `2`, `fLeibnizDerSubmodule R A f` coincides with
the derivation Lie algebra `TauCeti.derivationLieAlgebra R A`. -/
theorem fLeibnizDerSubmodule_two_eq_derivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (f : BracketArrangement 2) :
    fLeibnizDerSubmodule R A f = (TauCeti.derivationLieAlgebra R A).toSubmodule := by
  rw [bracketArrangement_two_eq f]
  ext D
  simp only [mem_fLeibnizDerSubmodule_iff, isFLeibnizDer_iff, LieSubalgebra.mem_toSubmodule,
    TauCeti.mem_derivationLieAlgebra]
  constructor
  · intro hD a b
    have h := hD ![a, b]
    rw [eval_two_node, Fin.sum_univ_two] at h
    simp only [eval_two_node, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h
    exact h
  · intro hD x
    rw [eval_two_node, Fin.sum_univ_two]
    simp only [eval_two_node, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    exact hD (x 0) (x 1)

/-- The space of order-two Leibniz derivations coincides with `TauCeti.derivationLieAlgebra R A`. -/
theorem leibnizDerSubmodule_two_eq_derivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    leibnizDerSubmodule R A 2 = (TauCeti.derivationLieAlgebra R A).toSubmodule := by
  ext D
  simp only [mem_leibnizDerSubmodule_iff, LieSubalgebra.mem_toSubmodule]
  constructor
  · intro hD
    let f₂ : BracketArrangement 2 := ⟨BracketTree.node BracketTree.leaf BracketTree.leaf, rfl⟩
    have hmem : D ∈ fLeibnizDerSubmodule R A f₂ :=
      (mem_fLeibnizDerSubmodule_iff).mpr (hD f₂)
    rw [fLeibnizDerSubmodule_two_eq_derivation R A f₂] at hmem
    exact hmem
  · intro hD f
    have hmem : D ∈ fLeibnizDerSubmodule R A f := by
      rw [fLeibnizDerSubmodule_two_eq_derivation R A f]
      exact hD
    exact (mem_fLeibnizDerSubmodule_iff).mp hmem

/-- The space of order-two left Leibniz derivations coincides with
`TauCeti.derivationLieAlgebra R A`. -/
theorem leftLeibnizDerSubmodule_two_eq_derivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    leftLeibnizDerSubmodule R A (by omega : 1 ≤ 2) =
      (TauCeti.derivationLieAlgebra R A).toSubmodule :=
  fLeibnizDerSubmodule_two_eq_derivation R A (leftArrangement (by omega : 1 ≤ 2))

/-- The space of order-two right Leibniz derivations coincides with
`TauCeti.derivationLieAlgebra R A`. -/
theorem rightLeibnizDerSubmodule_two_eq_derivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    rightLeibnizDerSubmodule R A (by omega : 1 ≤ 2) =
      (TauCeti.derivationLieAlgebra R A).toSubmodule :=
  fLeibnizDerSubmodule_two_eq_derivation R A (rightArrangement (by omega : 1 ≤ 2))

end OrderTwoReduction

/-! ### 5. Base nilpotency theorems and Lie algebra specialization -/

section Nilpotency

/-- Every bracket tree product of `t.leaves` elements lies in the lower power
`NonAssocAlgebra.lowerPower R A t.leaves`. -/
theorem BracketTree.eval_mem_lowerPower {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (t : BracketTree) (x : Fin t.leaves → A) :
    t.eval x ∈ NonAssocAlgebra.lowerPower R A t.leaves := by
  induction t with
  | leaf =>
    simp only [BracketTree.leaves_leaf, NonAssocAlgebra.lowerPower_one, Submodule.mem_top]
  | node l r ihl ihr =>
    simp only [BracketTree.leaves_node]
    exact NonAssocAlgebra.mul_mem_lowerPower l.leaves_pos r.leaves_pos (ihl _) (ihr _)

private theorem id_mem_leibnizDerSubmodule_of_lowerPower_eq_bot {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} (hbot : NonAssocAlgebra.lowerPower R A n = ⊥) :
    (LinearMap.id : Module.End R A) ∈ leibnizDerSubmodule R A n := by
  rw [mem_leibnizDerSubmodule_iff]
  intro f x
  have heval_zero : ∀ y : Fin n → A, f.eval y = 0 := fun y ↦ by
    have hsub : NonAssocAlgebra.lowerPower R A f.tree.leaves =
        NonAssocAlgebra.lowerPower R A n :=
      congrArg (NonAssocAlgebra.lowerPower R A) f.leaves_eq
    have hmem : f.tree.eval (y ∘ Fin.cast f.leaves_eq) ∈
        NonAssocAlgebra.lowerPower R A f.tree.leaves :=
      f.tree.eval_mem_lowerPower (y ∘ Fin.cast f.leaves_eq)
    rw [hsub, hbot, Submodule.mem_bot] at hmem
    rwa [BracketArrangement.eval_def]
  simp only [LinearMap.id_apply, Function.update_eq_self, heval_zero, Finset.sum_const_zero]

/-- In any nilpotent nonassociative algebra, the identity endomorphism is a Leibniz derivation of
some order `n ≥ 2`. -/
theorem id_mem_leibnizDerSet_of_isNilpotent {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (h : NonAssocAlgebra.IsNilpotent R A) :
    (LinearMap.id : Module.End R A) ∈ leibnizDerSet R A := by
  obtain ⟨k, hk, hbot⟩ := h
  refine (mem_leibnizDerSet_iff).mpr ⟨max k 2, le_max_right k 2, ?_⟩
  have hle : NonAssocAlgebra.lowerPower R A (max k 2) ≤ NonAssocAlgebra.lowerPower R A k :=
    NonAssocAlgebra.lowerPower_antitone R A hk (le_max_left k 2)
  rw [hbot, le_bot_iff] at hle
  exact id_mem_leibnizDerSubmodule_of_lowerPower_eq_bot hle

/-- Every nilpotent nonassociative algebra admits an invertible Leibniz derivation. -/
theorem exists_isUnit_leibnizDer_of_isNilpotent {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (h : NonAssocAlgebra.IsNilpotent R A) :
    ∃ D ∈ leibnizDerSet R A, IsUnit D :=
  ⟨LinearMap.id, id_mem_leibnizDerSet_of_isNilpotent h, isUnit_one⟩

/-- Every nilpotent nonassociative algebra admits an invertible left Leibniz derivation. -/
theorem exists_isUnit_leftLeibnizDer_of_isNilpotent {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (h : NonAssocAlgebra.IsNilpotent R A) :
    ∃ D ∈ leftLeibnizDerSet R A, IsUnit D := by
  obtain ⟨n, hn, hmem⟩ := (mem_leibnizDerSet_iff).mp (id_mem_leibnizDerSet_of_isNilpotent h)
  refine ⟨LinearMap.id, (mem_leftLeibnizDerSet_iff).mpr ⟨n, hn, ?_⟩, isUnit_one⟩
  rw [mem_leftLeibnizDerSubmodule_iff]
  exact (mem_leibnizDerSubmodule_iff.mp hmem) (leftArrangement (by omega : 1 ≤ n))

private theorem lowerCentralSeries_bracket_le {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    ∀ a b : ℕ,
      ⁅LieModule.lowerCentralSeries R L L a, LieModule.lowerCentralSeries R L L b⁆ ≤
        LieModule.lowerCentralSeries R L L (a + b + 1)
  | 0, b => by
    rw [LieModule.lowerCentralSeries_zero, zero_add, ← LieModule.lowerCentralSeries_succ]
  | a + 1, b => by
    rw [LieSubmodule.lie_le_iff]
    intro z hz w hw
    have hz_span : z ∈ Submodule.span R
        {⁅x, y⁆ | (x ∈ (⊤ : LieIdeal R L)) (y ∈ LieModule.lowerCentralSeries R L L a)} := by
      have hspan := LieSubmodule.lieIdeal_oper_eq_linear_span'
        (N := LieModule.lowerCentralSeries R L L a) (I := (⊤ : LieIdeal R L))
      rw [← hspan, LieSubmodule.mem_toSubmodule, ← LieModule.lowerCentralSeries_succ]
      exact hz
    refine Submodule.span_induction (R := R) (M := L)
      (p := fun u _ ↦ ⁅u, w⁆ ∈ LieModule.lowerCentralSeries R L L (a + 1 + b + 1))
      ?_ ?_ ?_ ?_ hz_span
    · rintro _ ⟨x, -, y, hy, rfl⟩
      have hjac : ⁅⁅x, y⁆, w⁆ = ⁅x, ⁅y, w⁆⁆ - ⁅y, ⁅x, w⁆⁆ :=
        eq_sub_of_add_eq (leibniz_lie x y w).symm
      rw [hjac]
      have h1 : ⁅x, ⁅y, w⁆⁆ ∈ LieModule.lowerCentralSeries R L L (a + 1 + b + 1) := by
        rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x)
          (lowerCentralSeries_bracket_le (R := R) (L := L) a b
            (LieSubmodule.lie_mem_lie hy hw))
      have h2 : ⁅y, ⁅x, w⁆⁆ ∈ LieModule.lowerCentralSeries R L L (a + 1 + b + 1) := by
        have hxw : ⁅x, w⁆ ∈ LieModule.lowerCentralSeries R L L (b + 1) := by
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hw
        have hle := lowerCentralSeries_bracket_le (R := R) (L := L) a (b + 1)
        rw [show a + (b + 1) + 1 = a + 1 + b + 1 by omega] at hle
        exact hle (LieSubmodule.lie_mem_lie hy hxw)
      exact sub_mem h1 h2
    · rw [zero_lie]
      exact LieSubmodule.zero_mem _
    · intro u₁ u₂ _ _ hu₁ hu₂
      rw [add_lie]
      exact add_mem hu₁ hu₂
    · intro c u _ hu
      rw [smul_lie]
      exact SMulMemClass.smul_mem c hu

/-- Evaluating a bracket tree `t` on elements of `CommutatorRing L` lands in
`LieModule.lowerCentralSeries R L L (t.leaves - 1)`. -/
theorem BracketTree.eval_commutatorRing_mem_lowerCentralSeries {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] (t : BracketTree) (x : Fin t.leaves → CommutatorRing L) :
    (t.eval (A := CommutatorRing L) x : L) ∈
      LieModule.lowerCentralSeries R L L (t.leaves - 1) := by
  induction t with
  | leaf =>
    simp only [BracketTree.leaves_leaf, Nat.sub_self, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.mem_top (R := R) (L := L) (M := L)
      (id (BracketTree.leaf.eval (A := CommutatorRing L) x))
  | node l r ihl ihr =>
    have hidx : (BracketTree.node l r).leaves - 1 = (l.leaves - 1) + (r.leaves - 1) + 1 := by
      have hl := l.leaves_pos
      have hr := r.leaves_pos
      simp only [BracketTree.leaves_node]
      omega
    rw [hidx]
    change ⁅(l.eval (A := CommutatorRing L) (fun i ↦ x (Fin.castAdd r.leaves i)) : L),
      (r.eval (A := CommutatorRing L) (fun j ↦ x (Fin.natAdd l.leaves j)) : L)⁆ ∈
        LieModule.lowerCentralSeries R L L ((l.leaves - 1) + (r.leaves - 1) + 1)
    exact lowerCentralSeries_bracket_le (R := R) (L := L) (l.leaves - 1) (r.leaves - 1)
      (LieSubmodule.lie_mem_lie (ihl _) (ihr _))

/-- Every nilpotent Lie algebra admits an invertible Leibniz derivation on `CommutatorRing L`. -/
theorem exists_isUnit_leibnizDer_of_lie_isNilpotent {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (hL : LieRing.IsNilpotent L) :
    ∃ D ∈ leibnizDerSet R (CommutatorRing L), IsUnit D := by
  obtain ⟨k, hk⟩ := LieModule.isNilpotent_iff (R := R) (L := L) (M := L) |>.mp hL
  let n : ℕ := max (k + 1) 2
  have hn2 : 2 ≤ n := le_max_right (k + 1) 2
  have hkn : k ≤ n - 1 := by omega
  have hlcs_bot : LieModule.lowerCentralSeries R L L (n - 1) = ⊥ :=
    le_bot_iff.mp (hk ▸ LieModule.antitone_lowerCentralSeries R L L hkn)
  refine ⟨LinearMap.id, (mem_leibnizDerSet_iff).mpr ⟨n, hn2, ?_⟩, isUnit_one⟩
  rw [mem_leibnizDerSubmodule_iff]
  intro f x
  have heval_zero : ∀ y : Fin n → CommutatorRing L, f.eval y = 0 := fun y ↦ by
    have hle : LieModule.lowerCentralSeries R L L (f.tree.leaves - 1) ≤ (⊥ : LieIdeal R L) := by
      rw [f.leaves_eq, hlcs_bot]
    have hmem := f.tree.eval_commutatorRing_mem_lowerCentralSeries (R := R)
      (y ∘ Fin.cast f.leaves_eq)
    have hzero : (id (f.tree.eval (A := CommutatorRing L) (y ∘ Fin.cast f.leaves_eq) : L)) = 0 :=
      (LieSubmodule.mem_bot (R := R) (L := L) (M := L) _).mp (hle hmem)
    change (f.eval (A := CommutatorRing L) y : L) = 0
    rw [BracketArrangement.eval_def]
    exact hzero
  simp only [LinearMap.id_apply, Function.update_eq_self, heval_zero, Finset.sum_const_zero]

end Nilpotency

/-! ### 6. Characteristic-`2` counterexample -/

section CharacteristicTwoWitness

private theorem one_mem_lowerPower_zmod2 :
    ∀ k : ℕ, 1 ≤ k → (1 : ZMod 2) ∈ NonAssocAlgebra.lowerPower (ZMod 2) (ZMod 2) k
  | 0, hk => by omega
  | 1, _ => by simp [NonAssocAlgebra.lowerPower_one]
  | k + 2, _ => by
    have ih := one_mem_lowerPower_zmod2 (k + 1) (by omega)
    have hmem := NonAssocAlgebra.mul_mem_lowerPower (R := ZMod 2) (A := ZMod 2)
      (i := 1) (j := k + 1) (by omega) (by omega) (x := (1 : ZMod 2)) (y := (1 : ZMod 2))
      (by simp) ih
    rw [one_mul, show 1 + (k + 1) = k + 2 by omega] at hmem
    exact hmem

/-- Over `ZMod 2`, the commutative associative algebra `ZMod 2` is commutative Jordan and
`(-1, 1)`, and `LinearMap.id` is an invertible left Leibniz derivation of order `3` even though
`ZMod 2` is not nilpotent. -/
theorem zmod2_leftLeibnizDerSet_witness :
    IsCommJordan (ZMod 2) ∧
      IsMinusOneOne (ZMod 2) ∧
      (LinearMap.id : Module.End (ZMod 2) (ZMod 2)) ∈ leftLeibnizDerSet (ZMod 2) (ZMod 2) ∧
      IsUnit (LinearMap.id : Module.End (ZMod 2) (ZMod 2)) ∧
      ¬ NonAssocAlgebra.IsNilpotent (ZMod 2) (ZMod 2) := by
  refine ⟨inferInstance, isMinusOneOne_of_nonUnitalRing, ?_, isUnit_one, ?_⟩
  · refine (mem_leftLeibnizDerSet_iff).mpr ⟨3, by omega, ?_⟩
    rw [mem_leftLeibnizDerSubmodule_iff, isFLeibnizDer_iff]
    intro x
    simp only [LinearMap.id_apply, Function.update_eq_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    have h3 (y : ZMod 2) : 3 • y = y := by
      rw [nsmul_eq_mul, show ((3 : ℕ) : ZMod 2) = 1 from rfl, one_mul]
    exact (h3 _).symm
  · rintro ⟨k, hk, hbot⟩
    have h1 : (1 : ZMod 2) ∈ (⊥ : Submodule (ZMod 2) (ZMod 2)) :=
      hbot ▸ one_mem_lowerPower_zmod2 k hk
    rw [Submodule.mem_bot] at h1
    exact one_ne_zero h1

end CharacteristicTwoWitness

end NonAssocRing

end
