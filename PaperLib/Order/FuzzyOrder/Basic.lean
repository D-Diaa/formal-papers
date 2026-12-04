/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.ProbabilisticNorm.Basic

/-!
# Fuzzy Ordered Sets, Lower Sets, and Weighted Suprema

This module develops the foundational theory of $T$-fuzzy ordered sets (categories enriched over
the quantale $([0, 1], T, R_T)$ for a triangular norm $T$), fuzzy-order-preserving maps, fuzzy
lower sets $\mathcal{P}_T X$, direct and inverse image functors, the fuzzy Yoneda lemma, fuzzy
suprema, and weighted suprema, together with canonical concrete carriers (`PUnit`, Cartesian and
tensor products, Boolean enrichment, and the truth-value order with its dual).

## Main definitions

- `PaperLib.Order.FuzzyRel`, `PaperLib.Order.IsFuzzyOrder`, `PaperLib.Order.FuzzyRel.leZero`,
  `PaperLib.Order.underlyingPartialOrder`, `PaperLib.Order.IsPointedFuzzyOrder`,
  `PaperLib.Order.IsSymmetricFuzzyOrder`: fuzzy relations, $T$-fuzzy ordered sets, crisp
  underlying partial order, and pointedness/symmetry predicates.
- `PaperLib.Order.instFuzzyRelPUnit`, `PaperLib.Order.instIsFuzzyOrderPUnit`,
  `PaperLib.Order.instFuzzyRelProd`, `PaperLib.Order.instIsFuzzyOrderProd`,
  `PaperLib.Order.FuzzyTensor`, `PaperLib.Order.instFuzzyRelFuzzyTensor`,
  `PaperLib.Order.instIsFuzzyOrderFuzzyTensor`, `PaperLib.Order.BooleanFuzzy`,
  `PaperLib.Order.BooleanFuzzy.instIsFuzzyOrder`, `PaperLib.Order.TruthOrder`,
  `PaperLib.Order.DualTruthOrder`: canonical fuzzy order carriers.
- `PaperLib.Order.FuzzyOrderHom`, `PaperLib.Order.FuzzyOrderHom.id`,
  `PaperLib.Order.FuzzyOrderHom.comp`, `PaperLib.Order.FuzzyOrderHom.const`,
  `PaperLib.Order.FuzzyOrderHom.fst`, `PaperLib.Order.FuzzyOrderHom.snd`,
  `PaperLib.Order.FuzzyOrderHom.prodMk`, `PaperLib.Order.FuzzyOrderHom.prodMap`,
  `PaperLib.Order.FuzzyOrderHom.tensorMap`, `PaperLib.Order.instFuzzyRelFuzzyOrderHom`,
  `PaperLib.Order.instIsFuzzyOrderFuzzyOrderHom`: fuzzy-order-preserving maps and their pointwise
  fuzzy order.
- `PaperLib.Order.FuzzyLowerSet`, `PaperLib.Order.FuzzyLowerSet.instCompleteLattice`,
  `PaperLib.Order.FuzzyLowerSet.smul`, `PaperLib.Order.FuzzyLowerSet.subdeg`,
  `PaperLib.Order.FuzzyLowerSet.principal`: fuzzy lower sets, complete lattice structure, scalar
  action, inclusion degree, and principal fuzzy lower sets.
- `PaperLib.Order.FuzzyOrderHom.directImage`, `PaperLib.Order.FuzzyOrderHom.inverseImage`:
  direct and inverse images of fuzzy lower sets.
- `PaperLib.Order.IsFuzzySup`, `PaperLib.Order.IsWeightedSup`: fuzzy suprema and weighted
  suprema.

## Main results

- `PaperLib.Order.isFuzzyOrder_iff`, `PaperLib.Order.TruthOrder.isFuzzyOrder`,
  `PaperLib.Order.DualTruthOrder.isFuzzyOrder`: characterizations of fuzzy ordered sets and
  truth-value order instances.
- `PaperLib.Order.FuzzyLowerSet.isFuzzyOrder`, `PaperLib.Order.FuzzyLowerSet.le_subdeg_iff`,
  `PaperLib.Order.FuzzyLowerSet.subdeg_principal`,
  `PaperLib.Order.FuzzyLowerSet.subdeg_principal_principal`,
  `PaperLib.Order.FuzzyLowerSet.eq_iSup_smul_principal`: inclusion degree adjunction and the
  fuzzy Yoneda lemma.
- `PaperLib.Order.FuzzyOrderHom.subdeg_directImage`,
  `PaperLib.Order.FuzzyOrderHom.directImage_principal`,
  `PaperLib.Order.FuzzyOrderHom.directImage_comp`,
  `PaperLib.Order.FuzzyOrderHom.directImage_id`: direct/inverse image adjunction and functoriality.
- `PaperLib.Order.isFuzzySup_iff`, `PaperLib.Order.IsFuzzySup.unique`,
  `PaperLib.Order.IsFuzzySup.le_hom`, `PaperLib.Order.IsFuzzySup.principal`,
  `PaperLib.Order.IsFuzzySup.subdeg_le_hom`, `PaperLib.Order.IsFuzzySup.const_eq`,
  `PaperLib.Order.isWeightedSup_iff`: uniqueness, monotonicity, and characterizations of fuzzy and
  weighted suprema.

## References

- P. Venugopalan, *Fuzzy ordered sets*, Fuzzy Sets and Systems (1992),
  doi:10.1016/0165-0114(92)90134-p.
- H. Lai and D. Zhang, *Complete and directed complete Ω-categories*, Theoretical Computer Science
  (2007), doi:10.1016/j.tcs.2007.09.012.
- I. Stubbe, *Categorical structures enriched in a quantaloid: categories, distributors and
  functors*, Theory and Applications of Categories (2005), doi:10.70930/tac/3d34lf7w.
- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, Elsevier, Amsterdam
  (2007), doi:10.1016/s0049-237x(07)x8002-9.
-/

public section

open unitInterval

namespace PaperLib.Order

section FuzzyOrder

/-- A $[0, 1]$-valued fuzzy binary relation on a type $X$. -/
class FuzzyRel (X : Type*) where
  /-- The truth degree $X(x, y) \in [0, 1]$ of $x$ being related to $y$. -/
  hom : X → X → unitInterval

/-- A $T$-fuzzy ordered set is a type $X$ equipped with a fuzzy relation `FuzzyRel.hom` that is
reflexive ($X(x, x) = 1$), $T$-transitive ($T(X(x, y), X(y, z)) \le X(x, z)$), and antisymmetric
($X(x, y) = 1 \land X(y, x) = 1 \implies x = y$). -/
class IsFuzzyOrder (T : TNorm) (X : Type*) [FuzzyRel X] : Prop where
  /-- Reflexivity: $X(x, x) = 1$ for every $x \in X$. -/
  hom_self : ∀ x : X, FuzzyRel.hom x x = 1
  /-- $T$-transitivity: $T(X(x, y), X(y, z)) \le X(x, z)$ for all $x, y, z \in X$. -/
  mul_hom_le : ∀ x y z : X, T (FuzzyRel.hom x y) (FuzzyRel.hom y z) ≤ FuzzyRel.hom x z
  /-- Antisymmetry: $X(x, y) = 1$ and $X(y, x) = 1$ imply $x = y$. -/
  eq_of_hom_eq_one : ∀ ⦃x y : X⦄, FuzzyRel.hom x y = 1 → FuzzyRel.hom y x = 1 → x = y

/-- Definitional characterization of `IsFuzzyOrder`. -/
lemma isFuzzyOrder_iff {T : TNorm} {X : Type*} [FuzzyRel X] :
    IsFuzzyOrder T X ↔
      (∀ x : X, FuzzyRel.hom x x = 1) ∧
      (∀ x y z : X, T (FuzzyRel.hom x y) (FuzzyRel.hom y z) ≤ FuzzyRel.hom x z) ∧
      (∀ ⦃x y : X⦄, FuzzyRel.hom x y = 1 → FuzzyRel.hom y x = 1 → x = y) :=
  ⟨fun h ↦ ⟨h.hom_self, h.mul_hom_le, h.eq_of_hom_eq_one⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- The underlying crisp order relation $x \le_0 y \iff X(x, y) = 1$ on a fuzzy relation. -/
@[expose] def FuzzyRel.leZero {X : Type*} [FuzzyRel X] (x y : X) : Prop := FuzzyRel.hom x y = 1

@[simp, grind =] lemma FuzzyRel.leZero_iff {X : Type*} [FuzzyRel X] (x y : X) :
    FuzzyRel.leZero x y ↔ FuzzyRel.hom x y = 1 := Iff.rfl

/-- The underlying crisp partial order $x \le y \iff X(x, y) = 1$ on a $T$-fuzzy ordered set. -/
@[expose, instance_reducible]
def underlyingPartialOrder (T : TNorm) (X : Type*) [FuzzyRel X] [IsFuzzyOrder T X] :
    PartialOrder X where
  le := FuzzyRel.leZero
  le_refl := IsFuzzyOrder.hom_self (T := T)
  le_trans x y z hxy hyz := by
    have hle := IsFuzzyOrder.mul_hom_le (T := T) x y z
    rw [FuzzyRel.leZero_iff] at hxy hyz ⊢; rw [hxy, hyz, T.one_left] at hle
    exact le_antisymm le_one' hle
  le_antisymm _ _ hxy hyx := IsFuzzyOrder.eq_of_hom_eq_one (T := T) hxy hyx

lemma underlyingPartialOrder_le_iff (T : TNorm) (X : Type*) [FuzzyRel X] [IsFuzzyOrder T X]
    (x y : X) : (underlyingPartialOrder T X).le x y ↔ FuzzyRel.hom x y = 1 := Iff.rfl

/-- A fuzzy ordered set is pointed if it possesses an element $b$ with $X(b, x) = 1$ for all
$x \in X$. -/
class IsPointedFuzzyOrder (X : Type*) [FuzzyRel X] : Prop where
  /-- Existence of a crisp bottom element. -/
  exists_bot : ∃ b : X, ∀ x : X, FuzzyRel.hom b x = 1

/-- Definitional characterization of `IsPointedFuzzyOrder`. -/
lemma isPointedFuzzyOrder_iff {X : Type*} [FuzzyRel X] :
    IsPointedFuzzyOrder X ↔ ∃ b : X, ∀ x : X, FuzzyRel.hom b x = 1 :=
  ⟨fun h ↦ h.exists_bot, fun h ↦ ⟨h⟩⟩

/-- A fuzzy relation is symmetric if $X(x, y) = X(y, x)$ for all $x, y \in X$. -/
class IsSymmetricFuzzyOrder (X : Type*) [FuzzyRel X] : Prop where
  /-- Symmetry of the fuzzy relation. -/
  hom_comm : ∀ x y : X, FuzzyRel.hom x y = FuzzyRel.hom y x

/-- Definitional characterization of `IsSymmetricFuzzyOrder`. -/
lemma isSymmetricFuzzyOrder_iff {X : Type*} [FuzzyRel X] :
    IsSymmetricFuzzyOrder X ↔ ∀ x y : X, FuzzyRel.hom x y = FuzzyRel.hom y x :=
  ⟨fun h ↦ h.hom_comm, fun h ↦ ⟨h⟩⟩

end FuzzyOrder

section ConcreteCarriers

universe u

/-- The terminal fuzzy relation on `PUnit` assigning truth degree $1$ to every pair. -/
instance instFuzzyRelPUnit : FuzzyRel PUnit.{u + 1} where hom _ _ := 1

@[simp, grind =]
lemma pUnit_hom_apply (x y : PUnit.{u + 1}) : FuzzyRel.hom x y = 1 := rfl

/-- `PUnit` is a $T$-fuzzy ordered set for every t-norm $T$. -/
instance instIsFuzzyOrderPUnit (T : TNorm) : IsFuzzyOrder T PUnit.{u + 1} where
  hom_self _ := rfl
  mul_hom_le _ _ _ := le_one'
  eq_of_hom_eq_one _ _ _ _ := rfl

/-- `PUnit` is pointed as a fuzzy ordered set. -/
instance instIsPointedFuzzyOrderPUnit : IsPointedFuzzyOrder PUnit.{u + 1} :=
  ⟨⟨PUnit.unit, fun _ ↦ rfl⟩⟩

/-- `PUnit` is symmetric as a fuzzy ordered set. -/
instance instIsSymmetricFuzzyOrderPUnit : IsSymmetricFuzzyOrder PUnit.{u + 1} :=
  ⟨fun _ _ ↦ rfl⟩

/-- Cartesian product fuzzy relation on $X \times Y$:
$(X \times Y)((x_1, y_1), (x_2, y_2)) = \min(X(x_1, x_2), Y(y_1, y_2))$. -/
instance instFuzzyRelProd {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] :
    FuzzyRel (X × Y) where
  hom x y := min (FuzzyRel.hom x.1 y.1) (FuzzyRel.hom x.2 y.2)

@[simp, grind =]
lemma prod_hom_apply {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] (x y : X × Y) :
    FuzzyRel.hom x y = min (FuzzyRel.hom x.1 y.1) (FuzzyRel.hom x.2 y.2) := rfl

/-- The Cartesian product of two $T$-fuzzy ordered sets is a $T$-fuzzy ordered set. -/
instance instIsFuzzyOrderProd (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] : IsFuzzyOrder T (X × Y) where
  hom_self x := by simp only [prod_hom_apply, IsFuzzyOrder.hom_self (T := T), min_self]
  mul_hom_le x y z := by
    simp only [prod_hom_apply, le_min_iff]
    exact ⟨(T.mono (min_le_left _ _) (min_le_left _ _)).trans
        (IsFuzzyOrder.mul_hom_le (T := T) x.1 y.1 z.1),
      (T.mono (min_le_right _ _) (min_le_right _ _)).trans
        (IsFuzzyOrder.mul_hom_le (T := T) x.2 y.2 z.2)⟩
  eq_of_hom_eq_one x y hxy hyx := by
    simp only [prod_hom_apply] at hxy hyx
    exact Prod.ext
      (IsFuzzyOrder.eq_of_hom_eq_one (T := T)
        (le_antisymm le_one' (hxy ▸ min_le_left _ _))
        (le_antisymm le_one' (hyx ▸ min_le_left _ _)))
      (IsFuzzyOrder.eq_of_hom_eq_one (T := T)
        (le_antisymm le_one' (hxy ▸ min_le_right _ _))
        (le_antisymm le_one' (hyx ▸ min_le_right _ _)))

/-- Type wrapper for the $T$-tensor product of two fuzzy ordered sets $X$ and $Y$. -/
@[ext]
structure FuzzyTensor (T : TNorm) (X Y : Type*) where
  /-- Constructor from components. -/
  of ::
  /-- First component. -/
  fst : X
  /-- Second component. -/
  snd : Y

namespace FuzzyTensor

/-- Constructor alias for `FuzzyTensor`. -/
@[expose] def mk {T : TNorm} {X Y : Type*} (x : X) (y : Y) : FuzzyTensor T X Y := of x y

@[simp, grind =] lemma fst_mk {T : TNorm} {X Y : Type*} (x : X) (y : Y) :
    (mk (T := T) x y).fst = x := rfl

@[simp, grind =] lemma snd_mk {T : TNorm} {X Y : Type*} (x : X) (y : Y) :
    (mk (T := T) x y).snd = y := rfl

@[simp] lemma eta {T : TNorm} {X Y : Type*} (p : FuzzyTensor T X Y) : of p.fst p.snd = p := rfl

/-- Underlying equivalence between `FuzzyTensor T X Y` and `X × Y`. -/
@[expose] def equivProd (T : TNorm) (X Y : Type*) : FuzzyTensor T X Y ≃ X × Y where
  toFun p := (p.fst, p.snd); invFun p := of p.1 p.2; left_inv _ := rfl; right_inv _ := rfl

@[simp] lemma equivProd_apply (T : TNorm) {X Y : Type*} (p : FuzzyTensor T X Y) :
    equivProd T X Y p = (p.fst, p.snd) := rfl

@[simp] lemma equivProd_symm_apply (T : TNorm) {X Y : Type*} (p : X × Y) :
    (equivProd T X Y).symm p = of p.1 p.2 := rfl

end FuzzyTensor

/-- Tensor product fuzzy relation on `FuzzyTensor T X Y`:
$(X \otimes_T Y)((x_1, y_1), (x_2, y_2)) = T(X(x_1, x_2), Y(y_1, y_2))$. -/
instance instFuzzyRelFuzzyTensor (T : TNorm) (X Y : Type*) [FuzzyRel X] [FuzzyRel Y] :
    FuzzyRel (FuzzyTensor T X Y) where
  hom p q := T (FuzzyRel.hom p.fst q.fst) (FuzzyRel.hom p.snd q.snd)

@[simp, grind =] lemma tensor_hom_apply {T : TNorm} {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    (p q : FuzzyTensor T X Y) :
    FuzzyRel.hom p q = T (FuzzyRel.hom p.fst q.fst) (FuzzyRel.hom p.snd q.snd) := rfl

/-- The $T$-tensor product of two $T$-fuzzy ordered sets is a $T$-fuzzy ordered set. -/
instance instIsFuzzyOrderFuzzyTensor (T : TNorm) (X Y : Type*) [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] : IsFuzzyOrder T (FuzzyTensor T X Y) where
  hom_self p := by simp only [tensor_hom_apply, IsFuzzyOrder.hom_self (T := T), T.one_left]
  mul_hom_le p q r := by
    simp only [tensor_hom_apply]
    calc
      T (T (FuzzyRel.hom p.fst q.fst) (FuzzyRel.hom p.snd q.snd))
          (T (FuzzyRel.hom q.fst r.fst) (FuzzyRel.hom q.snd r.snd))
        = T (T (FuzzyRel.hom p.fst q.fst) (FuzzyRel.hom q.fst r.fst))
            (T (FuzzyRel.hom p.snd q.snd) (FuzzyRel.hom q.snd r.snd)) := by
          rw [T.assoc, ← T.assoc (FuzzyRel.hom p.snd q.snd), T.comm (FuzzyRel.hom p.snd q.snd),
            T.assoc (FuzzyRel.hom q.fst r.fst), ← T.assoc (FuzzyRel.hom p.fst q.fst)]
      _ ≤ T (FuzzyRel.hom p.fst r.fst) (FuzzyRel.hom p.snd r.snd) :=
          T.mono (IsFuzzyOrder.mul_hom_le (T := T) p.fst q.fst r.fst)
            (IsFuzzyOrder.mul_hom_le (T := T) p.snd q.snd r.snd)
  eq_of_hom_eq_one p q hpq hqp := by
    simp only [tensor_hom_apply, T.eq_one_iff] at hpq hqp
    exact FuzzyTensor.ext
      (IsFuzzyOrder.eq_of_hom_eq_one (T := T) hpq.1 hqp.1)
      (IsFuzzyOrder.eq_of_hom_eq_one (T := T) hpq.2 hqp.2)

/-- Type wrapper embedding a crisp ordered set $P$ as a $\{0, 1\}$-valued fuzzy ordered set. -/
@[ext]
structure BooleanFuzzy (P : Type*) where
  /-- Constructor from an element of $P$. -/
  of ::
  /-- Underlying element of $P$. -/
  val : P

namespace BooleanFuzzy

/-- Equivalence between `BooleanFuzzy P` and $P$. -/
@[expose] def equiv (P : Type*) : BooleanFuzzy P ≃ P where
  toFun := val; invFun := of; left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] lemma equiv_apply {P : Type*} (x : BooleanFuzzy P) : equiv P x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply {P : Type*} (x : P) : (equiv P).symm x = of x := rfl

/-- Boolean enrichment fuzzy relation assigning $1$ when $x \le y$ and $0$ otherwise. -/
noncomputable instance instFuzzyRel (P : Type*) [LE P] : FuzzyRel (BooleanFuzzy P) where
  hom x y := by classical exact if x.val ≤ y.val then 1 else 0

@[simp, grind =] lemma hom_apply {P : Type*} [LE P] (x y : BooleanFuzzy P)
    [Decidable (x.val ≤ y.val)] : FuzzyRel.hom x y = if x.val ≤ y.val then 1 else 0 := by
  by_cases h : x.val ≤ y.val <;> simp only [FuzzyRel.hom, h, ↓reduceIte]

@[simp, grind =] lemma hom_eq_one_iff {P : Type*} [LE P] {x y : BooleanFuzzy P} :
    FuzzyRel.hom x y = 1 ↔ x.val ≤ y.val := by
  classical rw [hom_apply]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

@[simp, grind =] lemma hom_eq_zero_iff {P : Type*} [LE P] {x y : BooleanFuzzy P} :
    FuzzyRel.hom x y = 0 ↔ ¬ x.val ≤ y.val := by
  classical rw [hom_apply]; split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Every degree in `BooleanFuzzy P` is either $0$ or $1$. -/
lemma hom_eq_zero_or_one {P : Type*} [LE P] (x y : BooleanFuzzy P) :
    FuzzyRel.hom x y = 0 ∨ FuzzyRel.hom x y = 1 := by
  classical rw [hom_apply]; split_ifs <;> simp

/-- Every partial order induces a $T$-fuzzy ordered set via its Boolean enrichment. -/
instance instIsFuzzyOrder (T : TNorm) (P : Type*) [PartialOrder P] :
    IsFuzzyOrder T (BooleanFuzzy P) where
  hom_self x := hom_eq_one_iff.mpr le_rfl
  mul_hom_le x y z := by
    by_cases hxy : x.val ≤ y.val <;> by_cases hyz : y.val ≤ z.val
    · rw [hom_eq_one_iff.mpr (hxy.trans hyz)]; exact le_one'
    · rw [hom_eq_zero_iff.mpr hyz, T.zero_right]; exact nonneg'
    · rw [hom_eq_zero_iff.mpr hxy, T.zero_left]; exact nonneg'
    · rw [hom_eq_zero_iff.mpr hxy, T.zero_left]; exact nonneg'
  eq_of_hom_eq_one _ _ hxy hyx :=
    BooleanFuzzy.ext (le_antisymm (hom_eq_one_iff.mp hxy) (hom_eq_one_iff.mp hyx))

end BooleanFuzzy

/-- The truth-value unit interval $[0, 1]$ equipped with the residuum fuzzy order $R_T(x, y)$. -/
@[ext] structure TruthOrder (T : TNorm) where
  /-- Constructor from a truth value in $[0, 1]$. -/
  of ::
  /-- Underlying truth value in $[0, 1]$. -/
  val : unitInterval

namespace TruthOrder

/-- The residuum fuzzy relation $(x, y) \mapsto R_T(x, y)$ on `TruthOrder T`. -/
noncomputable instance instFuzzyRel (T : TNorm) : FuzzyRel (TruthOrder T) where
  hom x y := T.resid x.val y.val

@[simp, grind =] lemma hom_apply (T : TNorm) (x y : TruthOrder T) :
    FuzzyRel.hom x y = T.resid x.val y.val := rfl

/-- For any continuous t-norm $T$, `TruthOrder T` is a $T$-fuzzy ordered set. -/
lemma isFuzzyOrder {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    : IsFuzzyOrder T (TruthOrder T) where
  hom_self x := hT.resid_self x.val
  mul_hom_le x y z := hT.resid_trans x.val y.val z.val
  eq_of_hom_eq_one _ _ hxy hyx :=
    TruthOrder.ext (le_antisymm (hT.le_iff_resid_eq_one.mpr hxy) (hT.le_iff_resid_eq_one.mpr hyx))

end TruthOrder

/-- The dual truth-value order $[0, 1]^{\mathrm{op}}$ equipped with $R_T(y, x)$. -/
@[ext] structure DualTruthOrder (T : TNorm) where
  /-- Constructor from a truth value in $[0, 1]$. -/
  of ::
  /-- Underlying truth value in $[0, 1]$. -/
  val : unitInterval

namespace DualTruthOrder

/-- The opposite residuum fuzzy relation $(x, y) \mapsto R_T(y, x)$ on `DualTruthOrder T`. -/
noncomputable instance instFuzzyRel (T : TNorm) : FuzzyRel (DualTruthOrder T) where
  hom x y := T.resid y.val x.val

@[simp, grind =] lemma hom_apply (T : TNorm) (x y : DualTruthOrder T) :
    FuzzyRel.hom x y = T.resid y.val x.val := rfl

/-- For any continuous t-norm $T$, `DualTruthOrder T` is a $T$-fuzzy ordered set. -/
lemma isFuzzyOrder {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    : IsFuzzyOrder T (DualTruthOrder T) where
  hom_self x := hT.resid_self x.val
  mul_hom_le x y z := by simp only [hom_apply]; rw [T.comm]; exact hT.resid_trans z.val y.val x.val
  eq_of_hom_eq_one _ _ hxy hyx :=
    DualTruthOrder.ext
      (le_antisymm (hT.le_iff_resid_eq_one.mpr hyx) (hT.le_iff_resid_eq_one.mpr hxy))

end DualTruthOrder

end ConcreteCarriers

section FuzzyOrderHom

/-- A fuzzy-order-preserving map $f : X \to Y$ between types with fuzzy relations satisfies
$X(x, x') \le Y(f(x), f(x'))$ for all $x, x' \in X$. -/
@[ext]
structure FuzzyOrderHom (X Y : Type*) [FuzzyRel X] [FuzzyRel Y] where
  /-- Underlying function $X \to Y$. -/
  toFun : X → Y
  /-- Monotonicity of fuzzy relation degrees: $X(x, x') \le Y(f(x), f(x'))$. -/
  hom_le_hom' : ∀ x x' : X, FuzzyRel.hom x x' ≤ FuzzyRel.hom (toFun x) (toFun x')

namespace FuzzyOrderHom

instance instFunLike {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] :
    FunLike (FuzzyOrderHom X Y) X Y where
  coe f := f.toFun
  coe_injective := fun f g h ↦ by cases f; cases g; congr

section
variable {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]

@[simp] lemma coe_mk (f : X → Y)
    (hf : ∀ x x' : X, FuzzyRel.hom x x' ≤ FuzzyRel.hom (f x) (f x')) :
    ⇑(⟨f, hf⟩ : FuzzyOrderHom X Y) = f := rfl

/-- Degree preservation for a fuzzy-order-preserving map. -/
lemma hom_le_hom (f : FuzzyOrderHom X Y) (x x' : X) :
    FuzzyRel.hom x x' ≤ FuzzyRel.hom (f x) (f x') := f.hom_le_hom' x x'

/-- Extensionality for `FuzzyOrderHom` via coerced functions. -/
@[ext]
lemma ext_coe {f g : FuzzyOrderHom X Y} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h

end

/-- The identity fuzzy-order-preserving map on $X$. -/
@[expose] def id (X : Type*) [FuzzyRel X] : FuzzyOrderHom X X where
  toFun x := x
  hom_le_hom' _ _ := le_rfl

@[simp, grind =] lemma id_apply {X : Type*} [FuzzyRel X] (x : X) : id X x = x := rfl

section
variable {X Y Z : Type*} [FuzzyRel X] [FuzzyRel Y] [FuzzyRel Z]

/-- Composition of fuzzy-order-preserving maps. -/
@[expose] def comp (g : FuzzyOrderHom Y Z) (f : FuzzyOrderHom X Y) : FuzzyOrderHom X Z where
  toFun x := g (f x)
  hom_le_hom' x x' := (f.hom_le_hom x x').trans (g.hom_le_hom (f x) (f x'))

@[simp, grind =] lemma comp_apply (g : FuzzyOrderHom Y Z) (f : FuzzyOrderHom X Y) (x : X) :
    (g.comp f) x = g (f x) := rfl

/-- Pairing of two fuzzy-order-preserving maps into a Cartesian product. -/
@[expose] def prodMk (f : FuzzyOrderHom X Y) (g : FuzzyOrderHom X Z) :
    FuzzyOrderHom X (Y × Z) where
  toFun x := (f x, g x)
  hom_le_hom' x x' := le_min (f.hom_le_hom x x') (g.hom_le_hom x x')

@[simp, grind =] lemma prodMk_apply (f : FuzzyOrderHom X Y) (g : FuzzyOrderHom X Z) (x : X) :
    (prodMk f g) x = (f x, g x) := rfl

end

@[simp] lemma comp_id {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] (f : FuzzyOrderHom X Y) :
    f.comp (id X) = f := rfl

@[simp] lemma id_comp {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] (f : FuzzyOrderHom X Y) :
    (id Y).comp f = f := rfl

lemma comp_assoc {W X Y Z : Type*} [FuzzyRel W] [FuzzyRel X] [FuzzyRel Y] [FuzzyRel Z]
    (h : FuzzyOrderHom Y Z) (g : FuzzyOrderHom X Y) (f : FuzzyOrderHom W X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Constant fuzzy-order-preserving map into a $T$-fuzzy ordered set. -/
@[expose] def const (T : TNorm) (X : Type*) [FuzzyRel X] {Y : Type*} [FuzzyRel Y]
    [IsFuzzyOrder T Y] (y : Y) : FuzzyOrderHom X Y where
  toFun _ := y
  hom_le_hom' _ _ := by rw [IsFuzzyOrder.hom_self (T := T) y]; exact le_one'

@[simp, grind =] lemma const_apply (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T Y] (y : Y) (x : X) : const T X y x = y := rfl

/-- First projection from a Cartesian product of fuzzy relations. -/
@[expose] def fst {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] : FuzzyOrderHom (X × Y) X where
  toFun := Prod.fst; hom_le_hom' _ _ := min_le_left _ _

@[simp, grind =] lemma fst_apply {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] (p : X × Y) :
    (fst : FuzzyOrderHom (X × Y) X) p = p.1 := rfl

/-- Second projection from a Cartesian product of fuzzy relations. -/
@[expose] def snd {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] : FuzzyOrderHom (X × Y) Y where
  toFun := Prod.snd; hom_le_hom' _ _ := min_le_right _ _

@[simp, grind =] lemma snd_apply {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] (p : X × Y) :
    (snd : FuzzyOrderHom (X × Y) Y) p = p.2 := rfl

/-- Product functoriality on Cartesian products of fuzzy relations. -/
@[expose] def prodMap {X X' Y Y' : Type*} [FuzzyRel X] [FuzzyRel X'] [FuzzyRel Y] [FuzzyRel Y']
    (f : FuzzyOrderHom X X') (g : FuzzyOrderHom Y Y') : FuzzyOrderHom (X × Y) (X' × Y') where
  toFun p := (f p.1, g p.2)
  hom_le_hom' p q := min_le_min (f.hom_le_hom p.1 q.1) (g.hom_le_hom p.2 q.2)

@[simp, grind =] lemma prodMap_apply {X X' Y Y' : Type*} [FuzzyRel X] [FuzzyRel X'] [FuzzyRel Y]
    [FuzzyRel Y'] (f : FuzzyOrderHom X X') (g : FuzzyOrderHom Y Y') (p : X × Y) :
    (prodMap f g) p = (f p.1, g p.2) := rfl

/-- Functoriality on $T$-tensor products of fuzzy relations. -/
@[expose] def tensorMap (T : TNorm) {X X' Y Y' : Type*}
    [FuzzyRel X] [FuzzyRel X'] [FuzzyRel Y] [FuzzyRel Y']
    (f : FuzzyOrderHom X X') (g : FuzzyOrderHom Y Y') :
    FuzzyOrderHom (FuzzyTensor T X Y) (FuzzyTensor T X' Y') where
  toFun p := FuzzyTensor.of (f p.fst) (g p.snd)
  hom_le_hom' p q := T.mono (f.hom_le_hom p.fst q.fst) (g.hom_le_hom p.snd q.snd)

@[simp, grind =] lemma tensorMap_apply (T : TNorm) {X X' Y Y' : Type*}
    [FuzzyRel X] [FuzzyRel X'] [FuzzyRel Y] [FuzzyRel Y']
    (f : FuzzyOrderHom X X') (g : FuzzyOrderHom Y Y') (p : FuzzyTensor T X Y) :
    tensorMap T f g p = FuzzyTensor.of (f p.fst) (g p.snd) := rfl

end FuzzyOrderHom

/-- Pointwise fuzzy relation on `FuzzyOrderHom X Y`:
$[X, Y](f, g) = \bigwedge_{x \in X} Y(f(x), g(x))$. -/
noncomputable instance instFuzzyRelFuzzyOrderHom {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] :
    FuzzyRel (FuzzyOrderHom X Y) where
  hom f g := ⨅ x : X, FuzzyRel.hom (f x) (g x)

@[simp, grind =]
lemma fuzzyOrderHom_hom_apply {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    (f g : FuzzyOrderHom X Y) : FuzzyRel.hom f g = ⨅ x : X, FuzzyRel.hom (f x) (g x) := rfl

/-- Pointwise fuzzy relation makes `FuzzyOrderHom X Y` a $T$-fuzzy ordered set whenever $Y$ is. -/
instance instIsFuzzyOrderFuzzyOrderHom (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T Y] : IsFuzzyOrder T (FuzzyOrderHom X Y) where
  hom_self f := by
    simp only [fuzzyOrderHom_hom_apply, IsFuzzyOrder.hom_self (T := T)]
    exact le_antisymm le_one' (le_iInf fun _ ↦ le_rfl)
  mul_hom_le f g h := by
    simp only [fuzzyOrderHom_hom_apply]
    exact le_iInf fun x ↦ (T.mono (iInf_le _ x) (iInf_le _ x)).trans
      (IsFuzzyOrder.mul_hom_le (T := T) (f x) (g x) (h x))
  eq_of_hom_eq_one f g hfg hgf := by
    simp only [fuzzyOrderHom_hom_apply] at hfg hgf
    refine FuzzyOrderHom.ext_coe fun x ↦ IsFuzzyOrder.eq_of_hom_eq_one (T := T) ?_ ?_
    · exact le_antisymm le_one' (hfg ▸ iInf_le (fun y ↦ FuzzyRel.hom (f y) (g y)) x)
    · exact le_antisymm le_one' (hgf ▸ iInf_le (fun y ↦ FuzzyRel.hom (g y) (f y)) x)

end FuzzyOrderHom

section FuzzyLowerSet

/-- A $T$-fuzzy lower set on a fuzzy relation $X$ is a map $\varphi : X \to [0, 1]$ satisfying
$T(X(x, y), \varphi(y)) \le \varphi(x)$ for all $x, y \in X$. -/
@[ext]
structure FuzzyLowerSet (T : TNorm) (X : Type*) [FuzzyRel X] where
  /-- Underlying membership degree function $X \to [0, 1]$. -/
  toFun : X → unitInterval
  /-- Downward closure condition: $T(X(x, y), \varphi(y)) \le \varphi(x)$. -/
  mul_hom_le' : ∀ x y : X, T (FuzzyRel.hom x y) (toFun y) ≤ toFun x

namespace FuzzyLowerSet

instance instFunLike (T : TNorm) (X : Type*) [FuzzyRel X] :
    FunLike (FuzzyLowerSet T X) X unitInterval where
  coe φ := φ.toFun
  coe_injective := fun φ ψ h ↦ by cases φ; cases ψ; congr

section
variable {T : TNorm} {X : Type*} [FuzzyRel X]

@[simp] lemma coe_mk (f : X → unitInterval)
    (hf : ∀ x y : X, T (FuzzyRel.hom x y) (f y) ≤ f x) :
    ⇑(⟨f, hf⟩ : FuzzyLowerSet T X) = f := rfl

/-- Downward closure property of a fuzzy lower set. -/
lemma mul_hom_le (φ : FuzzyLowerSet T X) (x y : X) :
    T (FuzzyRel.hom x y) (φ y) ≤ φ x := φ.mul_hom_le' x y

/-- Extensionality for `FuzzyLowerSet` via coerced functions. -/
@[ext]
lemma ext_coe {φ ψ : FuzzyLowerSet T X} (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

end

/-- Pointwise partial order on `FuzzyLowerSet T X`. -/
instance instPartialOrder (T : TNorm) (X : Type*) [FuzzyRel X] :
    PartialOrder (FuzzyLowerSet T X) where
  le φ ψ := ∀ x : X, φ x ≤ ψ x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext_coe fun x ↦ le_antisymm (h₁ x) (h₂ x)

lemma le_def {T : TNorm} {X : Type*} [FuzzyRel X] {φ ψ : FuzzyLowerSet T X} :
    φ ≤ ψ ↔ ∀ x : X, φ x ≤ ψ x := Iff.rfl

/-- Pointwise lattice structure on `FuzzyLowerSet T X`. -/
instance instLattice (T : TNorm) (X : Type*) [FuzzyRel X] :
    Lattice (FuzzyLowerSet T X) where
  sup φ ψ :=
    { toFun := fun x ↦ max (φ x) (ψ x)
      mul_hom_le' := fun x y ↦ by
        rcases le_total (φ y) (ψ y) with h | h
        · rw [max_eq_right h]; exact (ψ.mul_hom_le x y).trans (le_max_right _ _)
        · rw [max_eq_left h]; exact (φ.mul_hom_le x y).trans (le_max_left _ _) }
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h₁ h₂ x := max_le (h₁ x) (h₂ x)
  inf φ ψ :=
    { toFun := fun x ↦ min (φ x) (ψ x)
      mul_hom_le' := fun x y ↦ le_min
        ((T.mono le_rfl (min_le_left _ _)).trans (φ.mul_hom_le x y))
        ((T.mono le_rfl (min_le_right _ _)).trans (ψ.mul_hom_le x y)) }
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h₁ h₂ x := le_min (h₁ x) (h₂ x)

/-- Pointwise bounded order structure on `FuzzyLowerSet T X`. -/
instance instBoundedOrder (T : TNorm) (X : Type*) [FuzzyRel X] :
    BoundedOrder (FuzzyLowerSet T X) where
  bot := { toFun := fun _ ↦ 0, mul_hom_le' := fun _ _ ↦ by simp only [T.zero_right, le_rfl] }
  bot_le _ _ := nonneg'
  top := { toFun := fun _ ↦ 1, mul_hom_le' := fun _ _ ↦ le_one' }
  le_top _ _ := le_one'

/-- Complete lattice structure on `FuzzyLowerSet T X` constructed from pointwise infima. -/
noncomputable instance instCompleteLattice (T : TNorm) (X : Type*) [FuzzyRel X] :
    CompleteLattice (FuzzyLowerSet T X) :=
  { (inferInstance : Lattice (FuzzyLowerSet T X)),
    (inferInstance : BoundedOrder (FuzzyLowerSet T X)) with
    sInf := fun S ↦
      { toFun := fun x ↦ ⨅ φ ∈ S, φ x
        mul_hom_le' := fun x y ↦ le_iInf fun φ ↦ le_iInf fun hφ ↦
          (T.mono le_rfl (iInf₂_le φ hφ)).trans (φ.mul_hom_le x y) }
    isGLB_sInf := fun _ ↦
      ⟨fun _ hφ _ ↦ iInf₂_le _ hφ,
       fun _ hφ x ↦ le_iInf fun _ ↦ le_iInf fun hψ ↦ hφ hψ x⟩
    sSup := fun S ↦
      { toFun := fun x ↦ ⨅ ψ ∈ {ψ : FuzzyLowerSet T X | ∀ φ ∈ S, φ ≤ ψ}, ψ x
        mul_hom_le' := fun x y ↦ le_iInf fun ψ ↦ le_iInf fun hψ ↦
          (T.mono le_rfl (iInf₂_le ψ hψ)).trans (ψ.mul_hom_le x y) }
    isLUB_sSup := fun _ ↦
      ⟨fun _ hφ x ↦ le_iInf fun _ ↦ le_iInf fun hψ ↦ hψ _ hφ x,
       fun _ hφ _ ↦ iInf₂_le _ hφ⟩ }

section
variable {T : TNorm} {X : Type*} [FuzzyRel X]

@[simp, grind =] lemma bot_apply (x : X) : (⊥ : FuzzyLowerSet T X) x = 0 := rfl

@[simp, grind =] lemma top_apply (x : X) : (⊤ : FuzzyLowerSet T X) x = 1 := rfl

@[simp, grind =] lemma sup_apply (φ ψ : FuzzyLowerSet T X) (x : X) :
    (φ ⊔ ψ) x = max (φ x) (ψ x) := rfl

@[simp, grind =] lemma inf_apply (φ ψ : FuzzyLowerSet T X) (x : X) :
    (φ ⊓ ψ) x = min (φ x) (ψ x) := rfl

@[simp, grind =] lemma sInf_apply (S : Set (FuzzyLowerSet T X)) (x : X) :
    (sInf S) x = ⨅ φ ∈ S, φ x := rfl

@[simp, grind =] lemma iInf_apply {ι : Sort*} (f : ι → FuzzyLowerSet T X) (x : X) :
    (⨅ i, f i) x = ⨅ i, f i x := by rw [iInf, sInf_apply, iInf_range]

private noncomputable def pointwiseSup (hT : PaperLib.TNorm.IsContinuous T)
    (S : Set (FuzzyLowerSet T X)) :
    FuzzyLowerSet T X where
  toFun x := ⨆ φ ∈ S, φ x
  mul_hom_le' x y := by
    simp only [hT.mul_iSup]
    exact iSup_le fun φ ↦ iSup_le fun hφ ↦
      (φ.mul_hom_le x y).trans (le_iSup₂ (f := fun ψ _ ↦ ψ x) φ hφ)

/-- For a continuous t-norm $T$, suprema in `FuzzyLowerSet T X` are computed pointwise. -/
@[grind =] lemma sSup_apply (hT : PaperLib.TNorm.IsContinuous T) (S : Set (FuzzyLowerSet T X))
  (x : X) :
    (sSup S) x = ⨆ φ ∈ S, φ x := by
  let u : FuzzyLowerSet T X := pointwiseSup hT S
  have hu : sSup S = u := le_antisymm
    (sSup_le fun φ hφ y ↦ le_iSup₂ (f := fun ψ _ ↦ ψ y) φ hφ)
    (fun y ↦ iSup_le fun φ ↦ iSup_le fun hφ ↦ le_sSup hφ y)
  rw [hu]; rfl

/-- For a continuous t-norm $T$, indexed suprema in `FuzzyLowerSet T X` are computed pointwise. -/
@[grind =] lemma iSup_apply (hT : PaperLib.TNorm.IsContinuous T) {ι : Sort*}
    (f : ι → FuzzyLowerSet T X) (x : X) : (⨆ i, f i) x = ⨆ i, f i x := by
  rw [iSup, sSup_apply hT, iSup_range]

/-- Scalar multiplication $r \otimes \varphi$ of a fuzzy lower set by a truth degree
$r \in [0, 1]$: $(r \otimes \varphi)(x) = T(r, \varphi(x))$. -/
@[expose] def smul (r : unitInterval) (φ : FuzzyLowerSet T X) : FuzzyLowerSet T X where
  toFun x := T r (φ x)
  mul_hom_le' x y := by
    rw [← T.assoc, T.comm (FuzzyRel.hom x y) r, T.assoc]
    exact T.mono le_rfl (φ.mul_hom_le x y)

@[simp, grind =] lemma smul_apply (r : unitInterval) (φ : FuzzyLowerSet T X) (x : X) :
    smul r φ x = T r (φ x) := rfl

@[simp] lemma smul_one (φ : FuzzyLowerSet T X) : smul (1 : unitInterval) φ = φ := by
  ext x; simp only [smul_apply, T.one_left]

@[simp] lemma smul_zero (φ : FuzzyLowerSet T X) : smul (0 : unitInterval) φ = ⊥ := by
  ext x; simp only [smul_apply, T.zero_left, bot_apply]

lemma smul_smul (r s : unitInterval) (φ : FuzzyLowerSet T X) :
    smul r (smul s φ) = smul (T r s) φ := by ext x; simp only [smul_apply, T.assoc]

lemma smul_mono {r₁ r₂ : unitInterval} {φ₁ φ₂ : FuzzyLowerSet T X}
    (hr : r₁ ≤ r₂) (hφ : φ₁ ≤ φ₂) : smul r₁ φ₁ ≤ smul r₂ φ₂ :=
  fun x ↦ T.mono hr (hφ x)

/-- The fuzzy inclusion degree (subsethood) $[\varphi, \psi] = \bigwedge_{x \in X}
R_T(\varphi(x), \psi(x))$ between two fuzzy lower sets. -/
@[expose] noncomputable def subdeg (φ ψ : FuzzyLowerSet T X) : unitInterval :=
  ⨅ x : X, T.resid (φ x) (ψ x)

lemma subdeg_def (φ ψ : FuzzyLowerSet T X) :
    subdeg φ ψ = ⨅ x : X, T.resid (φ x) (ψ x) := rfl

end

/-- The fuzzy relation on `FuzzyLowerSet T X` given by fuzzy inclusion degree `subdeg`. -/
noncomputable instance instFuzzyRel (T : TNorm) (X : Type*) [FuzzyRel X] :
    FuzzyRel (FuzzyLowerSet T X) where
  hom := subdeg

/-- Under a continuous t-norm $T$, `FuzzyLowerSet T X` is a $T$-fuzzy ordered set. -/
lemma isFuzzyOrder {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) (X : Type*) [FuzzyRel X] :
    IsFuzzyOrder T (FuzzyLowerSet T X) where
  hom_self φ := by
    change subdeg φ φ = 1
    simp only [subdeg_def, hT.resid_self]
    exact le_antisymm le_one' (le_iInf fun _ ↦ le_rfl)
  mul_hom_le φ ψ χ := by
    change T (subdeg φ ψ) (subdeg ψ χ) ≤ subdeg φ χ
    simp only [subdeg_def]
    exact le_iInf fun x ↦ (T.mono (iInf_le _ x) (iInf_le _ x)).trans
      (hT.resid_trans (φ x) (ψ x) (χ x))
  eq_of_hom_eq_one φ ψ h1 h2 := by
    change subdeg φ ψ = 1 at h1; change subdeg ψ φ = 1 at h2
    simp only [subdeg_def] at h1 h2
    exact ext_coe fun x ↦ le_antisymm
      (hT.le_iff_resid_eq_one.mpr (le_antisymm le_one' (h1 ▸ iInf_le _ x)))
      (hT.le_iff_resid_eq_one.mpr (le_antisymm le_one' (h2 ▸ iInf_le _ x)))

section
variable {T : TNorm} {X : Type*} [FuzzyRel X]

@[simp, grind =] lemma hom_apply (φ ψ : FuzzyLowerSet T X) :
    FuzzyRel.hom φ ψ = subdeg φ ψ := rfl

/-- Adjunction characterization of fuzzy inclusion degree:
$r \le [\varphi, \psi] \iff r \otimes \varphi \le \psi$. -/
theorem le_subdeg_iff (hT : PaperLib.TNorm.IsContinuous T) (r : unitInterval)
    (φ ψ : FuzzyLowerSet T X) :
    r ≤ subdeg φ ψ ↔ smul r φ ≤ ψ := by
  simp only [subdeg_def, le_iInf_iff, hT.le_resid_iff, le_def, smul_apply]

/-- Fuzzy inclusion degree equals $1$ if and only if $\varphi \le \psi$ pointwise. -/
@[grind =] theorem subdeg_eq_one_iff (hT : PaperLib.TNorm.IsContinuous T) {φ ψ : FuzzyLowerSet T X}
  :
    subdeg φ ψ = 1 ↔ φ ≤ ψ :=
  ⟨fun h ↦ (smul_one φ) ▸ (le_subdeg_iff hT 1 φ ψ).mp h.symm.le,
   fun h ↦ le_antisymm le_one' ((le_subdeg_iff hT 1 φ ψ).mpr ((smul_one φ).symm ▸ h))⟩

lemma subdeg_self (hT : PaperLib.TNorm.IsContinuous T) (φ : FuzzyLowerSet T X) : subdeg φ φ = 1 :=
  (subdeg_eq_one_iff hT).mpr le_rfl

lemma subdeg_trans (hT : PaperLib.TNorm.IsContinuous T) (φ ψ χ : FuzzyLowerSet T X) :
    T (subdeg φ ψ) (subdeg ψ χ) ≤ subdeg φ χ := (isFuzzyOrder hT X).mul_hom_le φ ψ χ

lemma subdeg_mono_right (hT : PaperLib.TNorm.IsContinuous T) (φ : FuzzyLowerSet T X)
    {ψ₁ ψ₂ : FuzzyLowerSet T X} (hψ : ψ₁ ≤ ψ₂) :
    subdeg φ ψ₁ ≤ subdeg φ ψ₂ :=
  iInf_mono fun x ↦ hT.resid_mono_right (φ x) (hψ x)

lemma subdeg_antitone_left (hT : PaperLib.TNorm.IsContinuous T) {φ₁ φ₂ : FuzzyLowerSet T X}
    (hφ : φ₁ ≤ φ₂) (ψ : FuzzyLowerSet T X) : subdeg φ₂ ψ ≤ subdeg φ₁ ψ :=
  iInf_mono fun x ↦ hT.resid_antitone_left (hφ x) (ψ x)

lemma subdeg_smul_left (hT : PaperLib.TNorm.IsContinuous T) (r : unitInterval)
    (φ ψ : FuzzyLowerSet T X) : subdeg (smul r φ) ψ = T.resid r (subdeg φ ψ) := by
  simp only [subdeg_def, smul_apply, ← hT.resid_resid_eq_mul_resid, hT.resid_iInf]

lemma subdeg_iSup_left (hT : PaperLib.TNorm.IsContinuous T) {ι : Sort*} (f : ι → FuzzyLowerSet T X)
    (ψ : FuzzyLowerSet T X) : subdeg (⨆ i, f i) ψ = ⨅ i, subdeg (f i) ψ := by
  simp only [subdeg_def, iSup_apply hT, hT.iSup_resid]; exact iInf_comm

lemma subdeg_iInf_right (hT : PaperLib.TNorm.IsContinuous T) {ι : Sort*} (φ : FuzzyLowerSet T X)
    (g : ι → FuzzyLowerSet T X) : subdeg φ (⨅ i, g i) = ⨅ i, subdeg φ (g i) := by
  simp only [subdeg_def, iInf_apply, hT.resid_iInf]; exact iInf_comm

end

/-- The principal fuzzy lower set $\downarrow_X x$ defined by $(\downarrow_X x)(y) = X(y, x)$. -/
@[expose] def principal (T : TNorm) {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X] (x : X) :
    FuzzyLowerSet T X where
  toFun y := FuzzyRel.hom y x
  mul_hom_le' y z := IsFuzzyOrder.mul_hom_le (T := T) y z x

section
variable {T : TNorm} {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X]

@[simp, grind =] lemma principal_apply (x y : X) : principal T x y = FuzzyRel.hom y x := rfl

/-- Fuzzy Yoneda lemma: $[\downarrow_X x, \varphi] = \varphi(x)$ for every $T$-fuzzy lower set
$\varphi$ and every $x \in X$. -/
@[grind =] theorem subdeg_principal (hT : PaperLib.TNorm.IsContinuous T) (φ : FuzzyLowerSet T X)
  (x : X) :
    subdeg (principal T x) φ = φ x := by
  refine le_antisymm ?_ ?_
  · calc
      subdeg (principal T x) φ ≤ T.resid (principal T x x) (φ x) := iInf_le _ x
      _ = T.resid 1 (φ x) := by rw [principal_apply, IsFuzzyOrder.hom_self (T := T) x]
      _ = φ x := hT.one_resid (φ x)
  · rw [le_subdeg_iff hT]
    exact fun y ↦ by rw [smul_apply, principal_apply, T.comm]; exact φ.mul_hom_le y x

/-- Representable Yoneda identity: $[\downarrow_X x, \downarrow_X x'] = X(x, x')$. -/
theorem subdeg_principal_principal (hT : PaperLib.TNorm.IsContinuous T) (x x' : X) :
    subdeg (principal T x) (principal T x') = FuzzyRel.hom x x' :=
  subdeg_principal hT (principal T x') x

/-- Order-embedding property of the Yoneda map $\downarrow_X : X \to \mathcal{P}_T X$. -/
lemma principal_le_principal_iff (hT : PaperLib.TNorm.IsContinuous T) {x x' : X} :
    principal T x ≤ principal T x' ↔ FuzzyRel.hom x x' = 1 := by
  rw [← subdeg_eq_one_iff hT, subdeg_principal_principal hT]

/-- Injectivity of the principal fuzzy lower set embedding $\downarrow_X$. -/
lemma principal_injective (hT : PaperLib.TNorm.IsContinuous T) :
    Function.Injective (principal T (X := X)) := fun _ _ h ↦
  IsFuzzyOrder.eq_of_hom_eq_one (T := T)
    ((principal_le_principal_iff hT).mp h.le) ((principal_le_principal_iff hT).mp h.symm.le)

/-- Canonical Yoneda expansion of a fuzzy lower set as a weighted supremum of principals:
$\varphi = \bigvee_{x \in X} \varphi(x) \otimes \downarrow_X x$. -/
theorem eq_iSup_smul_principal (hT : PaperLib.TNorm.IsContinuous T) (φ : FuzzyLowerSet T X) :
    φ = ⨆ x : X, smul (φ x) (principal T x) := by
  refine ext_coe fun y ↦ le_antisymm ?_ ?_
  · rw [iSup_apply hT]; refine le_iSup_of_le y ?_
    rw [smul_apply, principal_apply, IsFuzzyOrder.hom_self (T := T) y, T.one_right]
  · rw [iSup_apply hT]; refine iSup_le fun x ↦ ?_
    rw [smul_apply, principal_apply, T.comm]; exact φ.mul_hom_le y x

end

end FuzzyLowerSet

end FuzzyLowerSet

section DirectInverseImage

namespace FuzzyOrderHom

section
variable (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]

/-- Inverse image $f^* \psi = \psi \circ f$ of a fuzzy lower set along a fuzzy-order-preserving
map $f : X \to Y$. -/
@[expose] def inverseImage (f : FuzzyOrderHom X Y) (ψ : FuzzyLowerSet T Y) :
    FuzzyLowerSet T X where
  toFun x := ψ (f x)
  mul_hom_le' x x' := (T.mono (f.hom_le_hom x x') le_rfl).trans (ψ.mul_hom_le (f x) (f x'))

@[simp, grind =] lemma inverseImage_apply (f : FuzzyOrderHom X Y) (ψ : FuzzyLowerSet T Y)
    (x : X) : f.inverseImage T ψ x = ψ (f x) := rfl

/-- Direct image $f_! \varphi$ of a fuzzy lower set along a fuzzy-order-preserving map
$f : X \to Y$ into a $T$-fuzzy ordered set, defined by
$(f_! \varphi)(y) = \bigvee_{x \in X} T(\varphi(x), Y(y, f(x)))$. -/
@[expose] noncomputable def directImage (hT : PaperLib.TNorm.IsContinuous T) [IsFuzzyOrder T Y]
    (f : FuzzyOrderHom X Y) (φ : FuzzyLowerSet T X) : FuzzyLowerSet T Y where
  toFun y := ⨆ x : X, T (φ x) (FuzzyRel.hom y (f x))
  mul_hom_le' y y' := by
    rw [hT.mul_iSup]
    refine iSup_le fun x ↦ ?_
    rw [T.comm (FuzzyRel.hom y y'), T.assoc, T.comm _ (FuzzyRel.hom y y')]
    exact (T.mono le_rfl (IsFuzzyOrder.mul_hom_le (T := T) y y' (f x))).trans
      (le_iSup (fun x ↦ T (φ x) (FuzzyRel.hom y (f x))) x)

@[simp, grind =] lemma directImage_apply (hT : PaperLib.TNorm.IsContinuous T) [IsFuzzyOrder T Y]
    (f : FuzzyOrderHom X Y) (φ : FuzzyLowerSet T X) (y : Y) :
    f.directImage T hT φ y = ⨆ x : X, T (φ x) (FuzzyRel.hom y (f x)) := rfl

/-- Adjointness of direct and inverse images with respect to fuzzy inclusion degree:
$[f_! \varphi, \psi] = [\varphi, f^* \psi]$. -/
theorem subdeg_directImage (hT : PaperLib.TNorm.IsContinuous T) [IsFuzzyOrder T Y]
    (f : FuzzyOrderHom X Y) (φ : FuzzyLowerSet T X) (ψ : FuzzyLowerSet T Y) :
    FuzzyLowerSet.subdeg (f.directImage T hT φ) ψ =
      FuzzyLowerSet.subdeg φ (f.inverseImage T ψ) := by
  simp only [FuzzyLowerSet.subdeg_def, directImage_apply, hT.iSup_resid]
  rw [iInf_comm]
  refine iInf_congr fun x ↦ ?_
  simp only [← hT.resid_resid_eq_mul_resid, ← hT.resid_iInf]
  congr 1; exact FuzzyLowerSet.subdeg_principal hT ψ (f x)

/-- Direct image maps principal fuzzy lower sets to principal fuzzy lower sets:
$f_!(\downarrow_X x) = \downarrow_Y f(x)$. -/
@[simp] theorem directImage_principal (hT : PaperLib.TNorm.IsContinuous T) [IsFuzzyOrder T X]
  [IsFuzzyOrder T Y]
    (f : FuzzyOrderHom X Y) (x : X) :
    f.directImage T hT (FuzzyLowerSet.principal T x) = FuzzyLowerSet.principal T (f x) := by
  refine FuzzyLowerSet.ext_coe fun y ↦ le_antisymm ?_ ?_
  · rw [directImage_apply]; refine iSup_le fun x' ↦ ?_
    rw [FuzzyLowerSet.principal_apply, T.comm]
    exact (T.mono le_rfl (f.hom_le_hom x' x)).trans
      (IsFuzzyOrder.mul_hom_le (T := T) y (f x') (f x))
  · rw [directImage_apply]; refine le_iSup_of_le x ?_
    rw [FuzzyLowerSet.principal_apply, FuzzyLowerSet.principal_apply,
      IsFuzzyOrder.hom_self (T := T) x, T.one_left]

end

@[simp] lemma inverseImage_id (T : TNorm) {X : Type*} [FuzzyRel X] (ψ : FuzzyLowerSet T X) :
    (id X).inverseImage T ψ = ψ := rfl

lemma inverseImage_comp (T : TNorm) {X Y Z : Type*} [FuzzyRel X] [FuzzyRel Y] [FuzzyRel Z]
    (g : FuzzyOrderHom Y Z) (f : FuzzyOrderHom X Y) (χ : FuzzyLowerSet T Z) :
    (g.comp f).inverseImage T χ = f.inverseImage T (g.inverseImage T χ) := rfl

/-- Functoriality of direct image under composition: $(g \circ f)_! = g_! \circ f_!$. -/
theorem directImage_comp (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X Y Z : Type*}
    [FuzzyRel X] [FuzzyRel Y] [FuzzyRel Z] [IsFuzzyOrder T Y] [IsFuzzyOrder T Z]
    (g : FuzzyOrderHom Y Z) (f : FuzzyOrderHom X Y) (φ : FuzzyLowerSet T X) :
    (g.comp f).directImage T hT φ = g.directImage T hT (f.directImage T hT φ) := by
  refine FuzzyLowerSet.ext_coe fun z ↦ ?_
  simp only [directImage_apply, comp_apply, hT.iSup_mul]
  rw [iSup_comm]
  refine iSup_congr fun x ↦ ?_
  simp only [T.assoc, ← hT.mul_iSup]; congr 1
  have h := congrArg (fun ψ : FuzzyLowerSet T Z ↦ ψ z) (g.directImage_principal T hT (f x))
  simpa only [directImage_apply, FuzzyLowerSet.principal_apply, T.comm] using h.symm

/-- Direct image along the identity map is the identity: $(\mathrm{id}_X)_! \varphi = \varphi$. -/
@[simp] theorem directImage_id (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] (φ : FuzzyLowerSet T X) :
    (id X).directImage T hT φ = φ := by
  refine FuzzyLowerSet.ext_coe fun x' ↦ ?_
  rw [directImage_apply]
  have h := congrArg (fun ψ : FuzzyLowerSet T X ↦ ψ x')
    (FuzzyLowerSet.eq_iSup_smul_principal hT φ)
  simpa only [FuzzyLowerSet.iSup_apply hT, FuzzyLowerSet.smul_apply,
    FuzzyLowerSet.principal_apply, id_apply] using h.symm

/-- Direct image of a fuzzy lower set along a constant map. -/
lemma directImage_const (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {A X : Type*}
    [FuzzyRel A] [FuzzyRel X] [IsFuzzyOrder T X] (α : FuzzyLowerSet T A) (x : X) :
    (const T A x).directImage T hT α =
      FuzzyLowerSet.smul (⨆ a : A, α a) (FuzzyLowerSet.principal T x) := by
  refine FuzzyLowerSet.ext_coe fun y ↦ ?_
  simp only [directImage_apply, const_apply, FuzzyLowerSet.smul_apply,
    FuzzyLowerSet.principal_apply, hT.iSup_mul]

end FuzzyOrderHom

end DirectInverseImage

section Suprema

/-- An element $c \in X$ is a fuzzy supremum of $\varphi \in \mathcal{P}_T X$ if
$X(c, z) = [\varphi, \downarrow_X z]$ for all $z \in X$. -/
@[expose] def IsFuzzySup (T : TNorm) {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X]
    (φ : FuzzyLowerSet T X) (c : X) : Prop :=
  ∀ z : X, FuzzyRel.hom c z = FuzzyLowerSet.subdeg φ (FuzzyLowerSet.principal T z)

/-- Definitional characterization of `IsFuzzySup`. -/
@[grind =] lemma isFuzzySup_iff (T : TNorm) {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X]
    (φ : FuzzyLowerSet T X) (c : X) :
    IsFuzzySup T φ c ↔
      ∀ z : X, FuzzyRel.hom c z = FuzzyLowerSet.subdeg φ (FuzzyLowerSet.principal T z) := Iff.rfl

/-- Every element $x \in X$ is the fuzzy supremum of its principal fuzzy lower set
$\downarrow_X x$. -/
theorem IsFuzzySup.principal (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] (x : X) :
    IsFuzzySup T (FuzzyLowerSet.principal T x) x := fun z ↦
  (FuzzyLowerSet.subdeg_principal_principal hT x z).symm

section
variable {T : TNorm} {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X]

/-- Fuzzy suprema in a $T$-fuzzy ordered set are unique when they exist. -/
theorem IsFuzzySup.unique {φ : FuzzyLowerSet T X} {c₁ c₂ : X}
    (h₁ : IsFuzzySup T φ c₁) (h₂ : IsFuzzySup T φ c₂) : c₁ = c₂ := by
  refine IsFuzzyOrder.eq_of_hom_eq_one (T := T) ?_ ?_
  · rw [h₁ c₂, ← h₂ c₂, IsFuzzyOrder.hom_self (T := T) c₂]
  · rw [h₂ c₁, ← h₁ c₁, IsFuzzyOrder.hom_self (T := T) c₁]

/-- Every element of a fuzzy lower set lies below its fuzzy supremum: $\varphi(y) \le X(y, c)$. -/
theorem IsFuzzySup.le_hom {φ : FuzzyLowerSet T X} {c : X} (hc : IsFuzzySup T φ c)
    (hT : PaperLib.TNorm.IsContinuous T) (y : X) : φ y ≤ FuzzyRel.hom y c := by
  have hsub : FuzzyLowerSet.subdeg φ (FuzzyLowerSet.principal T c) = 1 := by
    rw [← hc c, IsFuzzyOrder.hom_self (T := T) c]
  exact ((FuzzyLowerSet.subdeg_eq_one_iff hT).mp hsub) y

/-- Monotonicity of fuzzy suprema with respect to fuzzy inclusion degree:
$[\varphi, \psi] \le X(\sup \varphi, \sup \psi)$. -/
theorem IsFuzzySup.subdeg_le_hom {φ ψ : FuzzyLowerSet T X} {c₁ c₂ : X}
    (h₁ : IsFuzzySup T φ c₁) (h₂ : IsFuzzySup T ψ c₂) (hT : PaperLib.TNorm.IsContinuous T) :
    FuzzyLowerSet.subdeg φ ψ ≤ FuzzyRel.hom c₁ c₂ := by
  rw [h₁ c₂]; exact FuzzyLowerSet.subdeg_mono_right hT φ (fun y ↦ h₂.le_hom hT y)

/-- A fuzzy supremum of the direct image of a normal weight along a constant map equals the
constant value. -/
theorem IsFuzzySup.const_eq (hT : PaperLib.TNorm.IsContinuous T) {A : Type*} [FuzzyRel A]
    {α : FuzzyLowerSet T A} (hα : (⨆ a : A, α a) = 1) {x c : X}
    (hc : IsFuzzySup T ((FuzzyOrderHom.const T A x).directImage T hT α) c) : c = x := by
  rw [FuzzyOrderHom.directImage_const, hα, FuzzyLowerSet.smul_one] at hc
  exact hc.unique (IsFuzzySup.principal T hT x)

end

section
variable (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {A X : Type*}
  [FuzzyRel A] [FuzzyRel X] [IsFuzzyOrder T X]

/-- An element $c \in X$ is a weighted supremum of a diagram $F : A \to X$ with weight
$\alpha \in \mathcal{P}_T A$ if it is the fuzzy supremum of $F_! \alpha$. -/
@[expose] def IsWeightedSup (α : FuzzyLowerSet T A) (F : FuzzyOrderHom A X) (c : X) : Prop :=
  IsFuzzySup T (F.directImage T hT α) c

/-- Characterization of weighted suprema via the universal property:
$X(c, z) = \bigwedge_{a \in A} R_T(\alpha(a), X(F(a), z))$ for all $z \in X$. -/
theorem isWeightedSup_iff (α : FuzzyLowerSet T A) (F : FuzzyOrderHom A X) (c : X) :
    IsWeightedSup T hT α F c ↔
      ∀ z : X, FuzzyRel.hom c z = ⨅ a : A, T.resid (α a) (FuzzyRel.hom (F a) z) := by
  simp only [IsWeightedSup, isFuzzySup_iff, FuzzyOrderHom.subdeg_directImage]; rfl

end

section
variable {T : TNorm} {hT : PaperLib.TNorm.IsContinuous T} {A X : Type*}
  [FuzzyRel A] [FuzzyRel X] [IsFuzzyOrder T X]

/-- Weighted suprema in a $T$-fuzzy ordered set are unique when they exist. -/
theorem IsWeightedSup.unique {α : FuzzyLowerSet T A} {F : FuzzyOrderHom A X} {c₁ c₂ : X}
    (h₁ : IsWeightedSup T hT α F c₁) (h₂ : IsWeightedSup T hT α F c₂) : c₁ = c₂ :=
  IsFuzzySup.unique h₁ h₂

/-- A weighted supremum of a constant diagram with normal weight equals the constant value. -/
theorem IsWeightedSup.const_eq {α : FuzzyLowerSet T A} (hα : (⨆ a : A, α a) = 1) {x c : X}
    (hc : IsWeightedSup T hT α (FuzzyOrderHom.const T A x) c) : c = x :=
  IsFuzzySup.const_eq hT hα hc

end

end Suprema

end PaperLib.Order
