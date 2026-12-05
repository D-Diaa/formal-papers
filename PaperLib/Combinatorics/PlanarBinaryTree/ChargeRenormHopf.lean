/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.HopfAlgebra.SmashCoproduct
public import PaperLib.Combinatorics.PlanarBinaryTree.DuplicialSeries

import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Charge Renormalization Hopf Algebra and Semidirect Pruning Coproducts

Constructs the Brouder–Frabetti–Chapoton commutative polynomial Hopf algebra
`BinaryTree.ChargeRenormHopf R` ($\mathcal{H}^\alpha = R[V(t) \mid t \in \mathcal{T}]$) over any
commutative (semi)ring `R`, realizes its character group as `DiffGroup.alphaSubgroup` ($G^\alpha$),
equips all four pruning Hopf algebras with right `ChargeRenormHopf R`-comodule bialgebra
structures, and constructs the Molnar smash coproduct Hopf algebras `UnderChargeSmashHopf R` and
`OverChargeSmashHopf R`.

## Main declarations

* `BinaryTree.TreeSeries.{map, overSeriesOf, alphaSeriesOf, comp_alphaSeriesOf,
  alphaSeriesOf_eq_alphaMap}`
* `BinaryTree.ChargeRenormHopf`, `ChargeRenormHopf.{var, treeElem, liftEquiv, coactCoeff,
  comulCoeff, deltaCoact, instBialgebra, instHopfAlgebra, comul_var, coactCoeff_node,
  deltaCoact_node, comul_treeElem, comul_coactCoeff, not_cocomm_of_nontrivial, equivAlphaSubgroup}`
* `{Under, Over, CommUnder, CommOver}PruningHopf.instComoduleBialgebraCharge`
* `BinaryTree.{UnderChargeSmashHopf, OverChargeSmashHopf}`,
  `ChargeRenormHopf.{includeIntoUnderSmash, includeIntoOverSmash}`,
  `{Under, Over}ChargeSmashHopf.{convMul_smash_var, convMul_smash_gen}`
-/

@[expose] public section
noncomputable section

open scoped BinaryTree TensorProduct
open Bialgebra (SmashCoproduct)

namespace BinaryTree

/-! ### Private tree-size and list helpers -/

private def treesOfNumNodesLe (N : ℕ) : Finset (BinaryTree Unit) :=
  (Finset.range (N + 1)).biUnion treesOfNumNodesEq

private lemma mem_treesOfNumNodesLe {N : ℕ} {t : BinaryTree Unit} :
    t ∈ treesOfNumNodesLe N ↔ t.numNodes ≤ N := by
  simp only [treesOfNumNodesLe, Finset.mem_biUnion, Finset.mem_range, mem_treesOfNumNodesEq]
  exact ⟨by rintro ⟨n, hn, rfl⟩; omega, fun h ↦ ⟨t.numNodes, by omega, rfl⟩⟩

private lemma sum_treesOfNumNodesLe {M : Type*} [AddCommMonoid M] (N : ℕ)
    (f : BinaryTree Unit → M) : ∑ t ∈ treesOfNumNodesLe N, f t =
      ∑ n ∈ Finset.range (N + 1), ∑ t ∈ treesOfNumNodesEq n, f t :=
  Finset.sum_biUnion fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
    hij ((mem_treesOfNumNodesEq.mp hi).symm.trans (mem_treesOfNumNodesEq.mp hj))

private lemma treesOfNumNodesEq_one : treesOfNumNodesEq 1 = {corolla} := by
  ext t; cases t with
  | nil => simp [corolla_def]
  | node u l r =>
    cases u; simp only [mem_treesOfNumNodesEq, Finset.mem_singleton, numNodes, corolla_def,
      BinaryTree.node.injEq, true_and]
    exact ⟨fun h ↦ ⟨numNodes_eq_zero_iff.mp (by omega), numNodes_eq_zero_iff.mp (by omega)⟩,
      by rintro ⟨rfl, rfl⟩; rfl⟩

private lemma map_list_sum {M N F : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [FunLike F M N] [AddMonoidHomClass F M N] (φ : F) (l : List M) :
    φ l.sum = (l.map φ).sum := by induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma list_sum_eq_single {M α : Type*} [AddCommMonoid M] [DecidableEq α]
    {l : List α} {a : α} (ha : a ∈ l) (f : α → M) (hf : ∀ x ∈ l.erase a, f x = 0) :
    (l.map f).sum = f a := by
  rw [((List.perm_cons_erase ha).map f).sum_eq, List.map_cons, List.sum_cons,
    List.sum_eq_zero fun _ hy ↦ by rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hf x hx,
    add_zero]

/-! ### Functoriality and semiring-level `α`-series parametrization -/

namespace TreeSeries

section Map
variable {A B : Type*}
/-- Coefficientwise pushforward of a formal tree series along a map `f : A → B`. -/
def map (f : A → B) (F : TreeSeries A) : TreeSeries B := fun t ↦ f (F t)

@[simp, grind =] theorem map_apply (f : A → B) (F : TreeSeries A) (t : BinaryTree Unit) :
    map f F t = f (F t) := rfl

section SemiringMap
variable [Semiring A] [Semiring B] {H : Type*} [FunLike H A B] [RingHomClass H A B]
@[simp] theorem map_zero (f : H) : map f (0 : TreeSeries A) = 0 := funext fun _ ↦ _root_.map_zero f

@[simp] theorem map_add (f : H) (F G : TreeSeries A) : map f (F + G) = map f F + map f G :=
  funext fun _ ↦ _root_.map_add f _ _

@[simp] theorem map_one (f : H) : map f (one : TreeSeries A) = one := by
  ext t; by_cases ht : t = .nil <;> simp [ht]

@[simp] theorem map_corollaSeries (f : H) :
    map f (corollaSeries : TreeSeries A) = corollaSeries := by
  ext t; by_cases ht : t = corolla <;> simp [ht]

@[simp] theorem map_overMul (f : H) (F G : TreeSeries A) :
    map f (overMul F G) = overMul (map f F) (map f G) := by
  ext t; simp [overMul_apply, map_list_sum, List.map_map, Function.comp_def]

@[simp] theorem map_underMul (f : H) (F G : TreeSeries A) :
    map f (underMul F G) = underMul (map f F) (map f G) := by
  ext t; simp [underMul_apply, map_list_sum, List.map_map, Function.comp_def]

@[simp] theorem map_seriesPow (f : H) (F : TreeSeries A) (t : BinaryTree Unit) :
    map f (seriesPow F t) = seriesPow (map f F) t := by
  induction t using BinaryTree.unitRecOn with | base => simp | ind _ _ ihl ihr => simp [ihl, ihr]

@[simp] theorem map_comp (f : H) (F G : TreeSeries A) :
    map f (comp F G) = comp (map f F) (map f G) := by
  ext u; simp only [map_apply, comp_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun t _ ↦ by
    rw [← map_apply f (seriesPow G t) u, map_seriesPow]
end SemiringMap
end Map

section OverAlphaSeries
variable {A : Type*}
section Semiring
variable [Semiring A]
/-- Multiplicative over-monoid series generated by `S`, with `overSeriesOf S .nil = 1` and
`overSeriesOf S (l △ r) = overSeriesOf S l * S r`. -/
def overSeriesOf (S : TreeSeries A) : TreeSeries A
  | .nil => 1
  | .node () l r => overSeriesOf S l * S r

@[simp] theorem overSeriesOf_nil (S : TreeSeries A) : overSeriesOf S .nil = 1 := rfl

@[simp] theorem overSeriesOf_node (S : TreeSeries A) (l r) :
    overSeriesOf S (l △ r) = overSeriesOf S l * S r := rfl

@[simp] theorem overSeriesOf_corolla (S : TreeSeries A) :
    overSeriesOf S BinaryTree.corolla = S .nil := by simp [corolla_def]

theorem overSeriesOf_corolla_under (S : TreeSeries A) (r) :
    overSeriesOf S (.nil △ r) = S r := by simp

/-- `overSeriesOf S` is multiplicative with respect to Loday's over-grafting product. -/
theorem overSeriesOf_over (S : TreeSeries A) (t₁ t₂ : BinaryTree Unit) :
    overSeriesOf S (t₁.over t₂) = overSeriesOf S t₁ * overSeriesOf S t₂ := by
  induction t₂ using BinaryTree.unitRecOn with
  | base => simp | ind _ _ ihl _ => simp [ihl, mul_assoc]

@[simp] theorem overSeriesOf_zero : overSeriesOf (0 : TreeSeries A) = one := by
  ext t; cases t with | nil => simp | node u _ _ => cases u; simp

@[simp] theorem map_overSeriesOf {B H : Type*} [Semiring B] [FunLike H A B] [RingHomClass H A B]
    (f : H) (S : TreeSeries A) : map f (overSeriesOf S) = overSeriesOf (map f S) := by
  ext t; induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl _ => rw [map_apply, overSeriesOf_node, map_mul, ← map_apply f, ihl]; rfl

/-- Root-grafting evaluation of `overMul F (underMul corollaSeries G)`. -/
@[simp] theorem overMul_corollaSeries_underMul_node (F G : TreeSeries A) (l r : BinaryTree Unit) :
    overMul F (underMul corollaSeries G) (l △ r) = F l * G r := by
  rw [overMul_apply, overDecomp_node, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    corollaSeries_underMul_eq_zero G (Or.inl rfl), mul_zero, add_zero, List.map_map,
    list_sum_eq_single (a := (l, .nil)) (self_nil_mem_overDecomp l)]
  · simp
  · intro p hp; obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff (nodup_overDecomp l)).mp hp
    have hp2 : p.2 ≠ .nil := fun h ↦
      hne (Prod.ext (by simpa [h] using mem_overDecomp_iff.mp hmem) h)
    simp [corollaSeries_underMul_eq_zero G (t := p.2 △ r) (Or.inr hp2)]

/-- Left fixed-point identity `overSeriesOf S = 1 + (Y \ S) / overSeriesOf S`. -/
theorem overSeriesOf_eq_one_add_left (S : TreeSeries A) :
    overSeriesOf S = one + overMul (underMul corollaSeries S) (overSeriesOf S) := by
  ext t; induction t using BinaryTree.unitRecOn with
  | base => simp [overMul_apply, corollaSeries_underMul_eq_zero S (Or.inl rfl)]
  | ind l r ihl _ =>
    rw [Pi.add_apply, one_of_ne_nil (by simp), zero_add, overMul_apply, overDecomp_node,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.map_map]
    by_cases hl : l = .nil
    · subst hl; simp [corollaSeries_underMul_eq_zero S (Or.inl rfl)]
    · rw [corollaSeries_underMul_eq_zero S (Or.inr (by simp [hl])), zero_mul, add_zero,
        show (l.overDecomp.map ((fun p : BinaryTree Unit × BinaryTree Unit ↦
          underMul corollaSeries S p.1 * overSeriesOf S p.2) ∘ fun p ↦ (p.1, p.2 △ r))) =
          (l.overDecomp.map fun p ↦ (underMul corollaSeries S p.1 * overSeriesOf S p.2) * S r) from
          List.map_congr_left fun _ _ ↦ by simp [mul_assoc],
        List.sum_map_mul_right, ← overMul_apply, ← zero_add (overMul _ _ l),
        ← one_of_ne_nil hl, ← Pi.add_apply, ← ihl, overSeriesOf_node]

/-- Uniqueness of solutions to the fixed-point equation `F = 1 + (Y \ S) / F`. -/
theorem eq_overSeriesOf_of_eq_one_add {S F : TreeSeries A}
    (hF : F = one + overMul (underMul corollaSeries S) F) : F = overSeriesOf S := by
  refine eq_of_inductive fun u ih ↦ ?_
  rw [hF, overSeriesOf_eq_one_add_left S, Pi.add_apply, Pi.add_apply]; congr 1
  rw [overMul_apply, overMul_apply]; refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  by_cases hp1 : p.1 = .nil
  · simp [hp1, corollaSeries_underMul_eq_zero S (Or.inl rfl)]
  · have := numNodes_pos_iff_ne_nil.mpr hp1
    have := (numNodes_over p.1 p.2).symm.trans (congrArg numNodes (mem_overDecomp_iff.mp hp))
    rw [ih p.2 (by omega)]

/-- Semiring-level `α`-series `alphaSeriesOf S = overSeriesOf S / Y`. -/
def alphaSeriesOf (S : TreeSeries A) : TreeSeries A := overMul (overSeriesOf S) corollaSeries

theorem alphaSeriesOf_def (S : TreeSeries A) :
    alphaSeriesOf S = overMul (overSeriesOf S) corollaSeries := rfl

@[simp] theorem alphaSeriesOf_nil (S : TreeSeries A) : alphaSeriesOf S .nil = 0 :=
  overMul_corollaSeries_eq_zero _ (Or.inl rfl)

@[simp] theorem alphaSeriesOf_corolla (S : TreeSeries A) :
    alphaSeriesOf S BinaryTree.corolla = 1 := by
  rw [corolla_def, alphaSeriesOf, overMul_corollaSeries_node_nil, overSeriesOf_nil]

@[simp] theorem alphaSeriesOf_node_nil (S : TreeSeries A) (l) :
    alphaSeriesOf S (l △ .nil) = overSeriesOf S l := overMul_corollaSeries_node_nil _ l

theorem alphaSeriesOf_eq_zero_of_right_ne_nil (S : TreeSeries A) {t : BinaryTree Unit}
    (ht : t.right ≠ .nil) : alphaSeriesOf S t = 0 := overMul_corollaSeries_eq_zero _ (Or.inr ht)

@[simp] theorem alphaSeriesOf_zero : alphaSeriesOf (0 : TreeSeries A) = corollaSeries := by
  rw [alphaSeriesOf, overSeriesOf_zero, one_overMul]

@[simp] theorem map_alphaSeriesOf {B H : Type*} [Semiring B] [FunLike H A B] [RingHomClass H A B]
    (f : H) (S : TreeSeries A) : map f (alphaSeriesOf S) = alphaSeriesOf (map f S) := by
  simp [alphaSeriesOf]

/-- Injectivity of `alphaSeriesOf` over any semiring `A`. -/
theorem alphaSeriesOf_injective : Function.Injective (alphaSeriesOf (A := A)) := fun S T hST ↦ by
  ext r; simpa [alphaSeriesOf_node_nil] using congrFun hST ((.nil △ r) △ .nil)
end Semiring
section CommSemiring
variable [CommSemiring A]
/-- Multiplicative over-series transformation under `α`-series composition. -/
theorem overSeriesOf_add_comp (S T : TreeSeries A) :
    overSeriesOf (T + comp S (alphaSeriesOf T)) =
      overMul (comp (overSeriesOf S) (alphaSeriesOf T)) (overSeriesOf T) := by
  symm; refine eq_overSeriesOf_of_eq_one_add ?_
  set W := overMul (comp (overSeriesOf S) (alphaSeriesOf T)) (overSeriesOf T)
  have hS : comp (overSeriesOf S) (alphaSeriesOf T) = one + overMul
      (underMul (alphaSeriesOf T) (comp S (alphaSeriesOf T)))
      (comp (overSeriesOf S) (alphaSeriesOf T)) := by
    conv_lhs => rw [overSeriesOf_eq_one_add_left S]
    rw [comp_add_left, comp_one_left, overMul_comp _ _ (alphaSeriesOf_nil T),
      underMul_comp _ _ (alphaSeriesOf_nil T), comp_corollaSeries_left (alphaSeriesOf_nil T)]
  have hW1 : W = overMul (overSeriesOf T)
      (one + overMul (underMul corollaSeries (comp S (alphaSeriesOf T))) W) := by
    conv_lhs => rw [show W = overMul (comp (overSeriesOf S) (alphaSeriesOf T)) (overSeriesOf T)
      from rfl, hS]
    rw [add_overMul, one_overMul, overMul_assoc, alphaSeriesOf_def,
      ← overMul_underMul_assoc corollaSeries_nil, overMul_assoc, overMul_add, overMul_one]; rfl
  calc W = overMul (one + overMul (underMul corollaSeries T) (overSeriesOf T))
            (one + overMul (underMul corollaSeries (comp S (alphaSeriesOf T))) W) := by
        conv_lhs => rw [hW1, overSeriesOf_eq_one_add_left T]
    _ = one + overMul (underMul corollaSeries (comp S (alphaSeriesOf T))) W +
          overMul (underMul corollaSeries T) W := by
        rw [add_overMul, one_overMul, overMul_assoc, ← hW1]
    _ = one + overMul (underMul corollaSeries (T + comp S (alphaSeriesOf T))) W := by
        rw [underMul_add, add_overMul, add_assoc, add_comm (overMul _ W)]

/-- Closed-form semiring composition law
`alphaSeriesOf S ∘ alphaSeriesOf T = alphaSeriesOf (T + S ∘ alphaSeriesOf T)`. -/
theorem comp_alphaSeriesOf (S T : TreeSeries A) :
    comp (alphaSeriesOf S) (alphaSeriesOf T) = alphaSeriesOf (T + comp S (alphaSeriesOf T)) := by
  rw [alphaSeriesOf_def S, overMul_comp _ _ (alphaSeriesOf_nil T),
    comp_corollaSeries_left (alphaSeriesOf_nil T)]
  conv_lhs => arg 2; rw [alphaSeriesOf_def T]
  rw [← overMul_assoc, ← overSeriesOf_add_comp S T]; rfl
end CommSemiring
section CommRing
variable [CommRing A]
/-- Over a commutative ring `A`, `overSeriesOf S` is the over-convolution inverse of
`alphaDenom S = 1 - Y \ S`. -/
theorem overSeriesOf_eq_alphaDenom_inv (S : TreeSeries A) :
    (⟨overSeriesOf S, overSeriesOf_nil S⟩ : OverGroup A) = (alphaDenom S)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_; ext1; rw [OverGroup.mul_val, OverGroup.one_val]
  change overMul (one - underMul corollaSeries S) (overSeriesOf S) = one
  rw [sub_overMul, one_overMul, sub_eq_iff_eq_add, ← overSeriesOf_eq_one_add_left S]

/-- Over a commutative ring `A`, `alphaSeriesOf S` coincides with `(alphaMap S).val`. -/
theorem alphaSeriesOf_eq_alphaMap (S : TreeSeries A) : alphaSeriesOf S = (alphaMap S).val := by
  rw [alphaSeriesOf_def, alphaMap_val, ← overSeriesOf_eq_alphaDenom_inv S]

/-- Ring homomorphisms commute with `alphaMap`. -/
@[simp] theorem map_alphaMap {B H : Type*} [CommRing B] [FunLike H A B] [RingHomClass H A B]
    (f : H) (S : TreeSeries A) : map f (alphaMap S).val = (alphaMap (map f S)).val := by
  rw [← alphaSeriesOf_eq_alphaMap, ← alphaSeriesOf_eq_alphaMap, map_alphaSeriesOf]
end CommRing
end OverAlphaSeries
end TreeSeries

/-! ### The charge renormalization Hopf algebra `ChargeRenormHopf R` -/

/-- The commutative polynomial **charge renormalization Hopf algebra** $\mathcal{H}^\alpha(R) =
R[V(t) \mid t \in \mathcal{T}]$ over a commutative (semi)ring `R`, modeled as a thin wrapper over
`MvPolynomial (BinaryTree Unit) R` so its bialgebra and Hopf algebra instances are diamond-free. -/
def ChargeRenormHopf (R : Type*) [CommSemiring R] : Type _ := MvPolynomial (BinaryTree Unit) R

namespace ChargeRenormHopf
section Semiring
variable {R : Type*} [CommSemiring R]
/-- Commutative semiring structure on `ChargeRenormHopf R`. -/
instance instCommSemiring : CommSemiring (ChargeRenormHopf R) :=
  inferInstanceAs (CommSemiring (MvPolynomial (BinaryTree Unit) R))

/-- `R`-algebra structure on `ChargeRenormHopf R`. -/
instance instAlgebra : Algebra R (ChargeRenormHopf R) :=
  inferInstanceAs (Algebra R (MvPolynomial (BinaryTree Unit) R))

/-- Nontriviality of `ChargeRenormHopf R` over a nontrivial base `R`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (ChargeRenormHopf R) :=
  inferInstanceAs (Nontrivial (MvPolynomial (BinaryTree Unit) R))

/-- Polynomial generator $V(t) = Y \backslash t$ of `ChargeRenormHopf R` indexed by `t`. -/
def var (t : BinaryTree Unit) : ChargeRenormHopf R := MvPolynomial.X t

/-- Over-monoid evaluation map sending `.nil` to `1` and `l △ r` to `treeElem l * var r`,
witnessing `ChargeRenormHopf R` as the abelianization of the over-monoid algebra on trees. -/
def treeElem : BinaryTree Unit → ChargeRenormHopf R
  | .nil => 1
  | .node () l r => treeElem l * var r

@[simp] theorem treeElem_nil : treeElem (R := R) .nil = 1 := rfl

@[simp] theorem treeElem_node (l r) : treeElem (R := R) (l △ r) = treeElem l * var r := rfl

@[simp] theorem treeElem_corolla : treeElem (R := R) corolla = var .nil := by simp [corolla_def]

theorem treeElem_corolla_under (r) : treeElem (R := R) (.nil △ r) = var r := by simp

/-- `treeElem` is multiplicative with respect to Loday's over-grafting product. -/
theorem treeElem_over (t₁ t₂ : BinaryTree Unit) :
    treeElem (R := R) (t₁.over t₂) = treeElem t₁ * treeElem t₂ := by
  induction t₂ using BinaryTree.unitRecOn with
  | base => simp | ind _ _ ihl _ => simp [ihl, mul_assoc]
end Semiring
/-- Universal property of `ChargeRenormHopf R` for algebra homomorphisms into commutative
`R`-algebras. -/
def liftEquiv (R : Type*) [CommSemiring R] {A : Type*} [CommSemiring A] [Algebra R A] :
    (BinaryTree Unit → A) ≃ (ChargeRenormHopf R →ₐ[R] A) where
  toFun f := MvPolynomial.aeval f
  invFun F t := F (var t)
  left_inv f := funext fun t ↦ MvPolynomial.aeval_X f t
  right_inv F := MvPolynomial.algHom_ext fun t ↦ MvPolynomial.aeval_X (fun s ↦ F (var s)) t
section BialgebraSection
variable {R : Type*} [CommSemiring R]
@[simp] theorem liftEquiv_var {A : Type*} [CommSemiring A] [Algebra R A] (f : BinaryTree Unit → A)
    (t : BinaryTree Unit) : liftEquiv R f (var t) = f t := MvPolynomial.aeval_X f t

@[simp] theorem liftEquiv_symm_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (F : ChargeRenormHopf R →ₐ[R] A) (t) : (liftEquiv R).symm F t = F (var t) := rfl

/-- Two `R`-algebra homomorphisms out of `ChargeRenormHopf R` agree iff they agree on `var t`. -/
@[ext high] theorem hom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : ChargeRenormHopf R →ₐ[R] A} (h : ∀ t : BinaryTree Unit, f (var t) = g (var t)) :
    f = g := MvPolynomial.algHom_ext h

/-- The universal tree series `t ↦ var t` with coefficients in `ChargeRenormHopf R`. -/
def univSeries : TreeSeries (ChargeRenormHopf R) := fun t ↦ var t

@[simp] theorem univSeries_apply (t) : univSeries (R := R) t = var t := rfl

/-- The universal over-monoid series `t ↦ treeElem t` in `ChargeRenormHopf R`. -/
def univOver : TreeSeries (ChargeRenormHopf R) := fun t ↦ treeElem t

@[simp] theorem univOver_apply (t) : univOver (R := R) t = treeElem t := rfl

theorem univOver_eq_overSeriesOf :
    univOver (R := R) = TreeSeries.overSeriesOf (univSeries (R := R)) := by
  ext t; induction t using BinaryTree.unitRecOn with
  | base => rfl | ind _ _ ihl _ => rw [univOver_apply, treeElem_node, ← univOver_apply, ihl]; rfl

/-- The universal `α`-series `alphaSeriesOf univSeries` in `ChargeRenormHopf R`. -/
def univAlphaSeries : TreeSeries (ChargeRenormHopf R) :=
  TreeSeries.alphaSeriesOf (univSeries (R := R))

theorem univAlphaSeries_def :
    univAlphaSeries (R := R) = TreeSeries.alphaSeriesOf (univSeries (R := R)) := rfl

@[simp] theorem univAlphaSeries_nil : univAlphaSeries (R := R) .nil = 0 :=
  TreeSeries.alphaSeriesOf_nil _

@[simp] theorem univAlphaSeries_corolla : univAlphaSeries (R := R) corolla = 1 :=
  TreeSeries.alphaSeriesOf_corolla _

@[simp] theorem univAlphaSeries_node_nil (l : BinaryTree Unit) :
    univAlphaSeries (R := R) (l △ .nil) = treeElem l := by
  rw [univAlphaSeries, TreeSeries.alphaSeriesOf_node_nil, ← univOver_eq_overSeriesOf]; rfl

/-- Universal coaction coefficient `coactCoeff s t = seriesPow univAlphaSeries s t`. -/
def coactCoeff (s t : BinaryTree Unit) : ChargeRenormHopf R :=
  TreeSeries.seriesPow (univAlphaSeries (R := R)) s t

theorem coactCoeff_def (s t) :
    coactCoeff (R := R) s t = TreeSeries.seriesPow (univAlphaSeries (R := R)) s t := rfl

/-- Universal comultiplication coefficient `comulCoeff s t` of `treeElem s` in `Δ(treeElem t)`. -/
def comulCoeff (s t : BinaryTree Unit) : ChargeRenormHopf R :=
  TreeSeries.overMul (TreeSeries.seriesPow (univAlphaSeries (R := R)) s) (univOver (R := R)) t

theorem comulCoeff_def (s t) : comulCoeff (R := R) s t =
    TreeSeries.overMul (TreeSeries.seriesPow (univAlphaSeries (R := R)) s) (univOver (R := R)) t :=
  rfl

@[simp] theorem coactCoeff_nil_left (t) :
    coactCoeff (R := R) .nil t = if t = .nil then 1 else 0 := rfl

@[simp] theorem coactCoeff_nil_right (s) :
    coactCoeff (R := R) s .nil = if s = .nil then 1 else 0 := by
  by_cases hs : s = .nil
  · subst hs; simp
  · simp only [hs, ↓reduceIte, coactCoeff]
    exact TreeSeries.seriesPow_nil_of_ne_nil univAlphaSeries_nil hs

theorem coactCoeff_eq_zero_of_lt {s t : BinaryTree Unit} (h : t.numNodes < s.numNodes) :
    coactCoeff (R := R) s t = 0 := TreeSeries.seriesPow_eq_zero_of_lt univAlphaSeries_nil h

theorem coactCoeff_eq_of_numNodes_eq {s t : BinaryTree Unit} (h : s.numNodes = t.numNodes) :
    coactCoeff (R := R) s t = if t = s then 1 else 0 :=
  TreeSeries.seriesPow_eq_of_numNodes_eq univAlphaSeries_nil univAlphaSeries_corolla h

@[simp] theorem coactCoeff_self (t) : coactCoeff (R := R) t t = 1 := by
  rw [coactCoeff_eq_of_numNodes_eq rfl]; simp

theorem comulCoeff_eq_zero_of_lt {s t : BinaryTree Unit} (h : t.numNodes < s.numNodes) :
    comulCoeff (R := R) s t = 0 := by
  rw [comulCoeff, TreeSeries.overMul_apply]; refine List.sum_eq_zero fun _ hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
  have := (numNodes_over p.1 p.2).symm.trans (congrArg numNodes (mem_overDecomp_iff.mp hp))
  rw [TreeSeries.seriesPow_eq_zero_of_lt univAlphaSeries_nil (by omega), zero_mul]

/-- Exact recursive factorization of `coactCoeff` on root graftings `s₁ △ s₂` and `l △ r`:
`coactCoeff (s₁ △ s₂) (l △ r) = comulCoeff s₁ l * coactCoeff s₂ r`. -/
theorem coactCoeff_node (s₁ s₂ l r : BinaryTree Unit) :
    coactCoeff (R := R) (s₁ △ s₂) (l △ r) =
      comulCoeff (R := R) s₁ l * coactCoeff (R := R) s₂ r := by
  have hU : TreeSeries.underMul (univAlphaSeries (R := R))
      (TreeSeries.seriesPow (univAlphaSeries (R := R)) s₂) =
      TreeSeries.overMul (univOver (R := R)) (TreeSeries.underMul TreeSeries.corollaSeries
        (TreeSeries.seriesPow (univAlphaSeries (R := R)) s₂)) := by
    conv_lhs => arg 1; rw [univAlphaSeries_def, TreeSeries.alphaSeriesOf_def,
      ← univOver_eq_overSeriesOf]
    exact (TreeSeries.overMul_underMul_assoc
      (TreeSeries.corollaSeries_nil (A := ChargeRenormHopf R))).symm
  rw [coactCoeff, TreeSeries.seriesPow_node, hU, ← TreeSeries.overMul_assoc,
    TreeSeries.overMul_corollaSeries_underMul_node]; rfl

/-- Evaluating `treeElem u` along an algebra hom recovers `overSeriesOf`. -/
theorem map_treeElem {A : Type*} [Semiring A] [Algebra R A]
    (φ : ChargeRenormHopf R →ₐ[R] A) (u : BinaryTree Unit) :
    φ (treeElem u) = TreeSeries.overSeriesOf (fun t ↦ φ (var t)) u := by
  have h := congrFun (TreeSeries.map_overSeriesOf φ (univSeries (R := R))) u
  rw [← univOver_eq_overSeriesOf] at h; exact h

/-- Evaluating `coactCoeff s t` along an algebra hom yields the specialized `seriesPow`. -/
theorem map_coactCoeff {A : Type*} [Semiring A] [Algebra R A]
    (φ : ChargeRenormHopf R →ₐ[R] A) (s t : BinaryTree Unit) :
    φ (coactCoeff s t) =
      TreeSeries.seriesPow (TreeSeries.alphaSeriesOf fun w ↦ φ (var w)) s t := by
  have h := congrFun (TreeSeries.map_seriesPow φ (univAlphaSeries (R := R)) s) t
  rw [univAlphaSeries_def, TreeSeries.map_alphaSeriesOf] at h; exact h

/-- Evaluating `comulCoeff s t` along an algebra hom yields the specialized over-product. -/
theorem map_comulCoeff {A : Type*} [Semiring A] [Algebra R A]
    (φ : ChargeRenormHopf R →ₐ[R] A) (s t : BinaryTree Unit) :
    φ (comulCoeff s t) =
      TreeSeries.overMul (TreeSeries.seriesPow (TreeSeries.alphaSeriesOf fun w ↦ φ (var w)) s)
        (TreeSeries.overSeriesOf fun w ↦ φ (var w)) t := by
  change TreeSeries.map φ (TreeSeries.overMul (TreeSeries.seriesPow (univAlphaSeries (R := R)) s)
    (univOver (R := R))) t = _
  rw [TreeSeries.map_overMul, TreeSeries.map_seriesPow, univAlphaSeries_def,
    TreeSeries.map_alphaSeriesOf, univOver_eq_overSeriesOf, TreeSeries.map_overSeriesOf]; rfl

/-- Right coaction part $\delta^\alpha(V(t)) = \sum_{|s| \le |t|} V(s) \otimes
\mathrm{coactCoeff}(s, t)$ of the coproduct on `ChargeRenormHopf R`. -/
def deltaCoact (t : BinaryTree Unit) : ChargeRenormHopf R ⊗[R] ChargeRenormHopf R :=
  ∑ n ∈ Finset.range (t.numNodes + 1), ∑ s ∈ BinaryTree.treesOfNumNodesEq n,
    var (R := R) s ⊗ₜ[R] coactCoeff (R := R) s t

theorem deltaCoact_def (t : BinaryTree Unit) :
    deltaCoact (R := R) t = ∑ n ∈ Finset.range (t.numNodes + 1),
      ∑ s ∈ BinaryTree.treesOfNumNodesEq n, var (R := R) s ⊗ₜ[R] coactCoeff (R := R) s t := rfl

@[simp] theorem deltaCoact_nil : deltaCoact (R := R) .nil = var (R := R) .nil ⊗ₜ[R] 1 := by
  simp [deltaCoact]

/-- Explicit recursive Brouder–Frabetti formula for `deltaCoact` on root graftings `l △ r`. -/
theorem deltaCoact_node (l r : BinaryTree Unit) :
    deltaCoact (R := R) (l △ r) =
      ∑ m ∈ Finset.range (l.numNodes + 1), ∑ s₁ ∈ BinaryTree.treesOfNumNodesEq m,
        ∑ n ∈ Finset.range (r.numNodes + 1), ∑ s₂ ∈ BinaryTree.treesOfNumNodesEq n,
          var (R := R) (s₁ △ s₂) ⊗ₜ[R] (comulCoeff (R := R) s₁ l * coactCoeff (R := R) s₂ r) := by
  have himg : (treesOfNumNodesLe l.numNodes ×ˢ treesOfNumNodesLe r.numNodes).image
      (fun p : BinaryTree Unit × BinaryTree Unit ↦ p.1 △ p.2) ⊆
      treesOfNumNodesLe (l △ r).numNodes := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨⟨s₁, s₂⟩, hp, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [mem_treesOfNumNodesLe] at h1 h2 ⊢; dsimp only at h1 h2; simp only [numNodes]; omega
  rw [deltaCoact]; simp_rw [← sum_treesOfNumNodesLe, ← coactCoeff_node]
  rw [← Finset.sum_product', ← Finset.sum_image
    (f := fun s ↦ var (R := R) s ⊗ₜ[R] coactCoeff (R := R) s (l △ r))
    (g := fun p : BinaryTree Unit × BinaryTree Unit ↦ p.1 △ p.2)
    fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simpa using h]
  refine (Finset.sum_subset himg fun s _ hnot ↦ ?_).symm
  cases s with | nil => simp | node u s₁ s₂ =>
    cases u; change var (R := R) (s₁ △ s₂) ⊗ₜ[R] coactCoeff (R := R) (s₁ △ s₂) (l △ r) = 0
    rw [coactCoeff_node]
    rcases (by by_contra hle; push Not at hle; exact hnot (Finset.mem_image.mpr ⟨(s₁, s₂),
      Finset.mem_product.mpr ⟨mem_treesOfNumNodesLe.mpr hle.1, mem_treesOfNumNodesLe.mpr hle.2⟩,
      rfl⟩) : l.numNodes < s₁.numNodes ∨ r.numNodes < s₂.numNodes) with hl | hr
    · rw [comulCoeff_eq_zero_of_lt hl, zero_mul, TensorProduct.tmul_zero]
    · rw [coactCoeff_eq_zero_of_lt hr, mul_zero, TensorProduct.tmul_zero]

/-- Comultiplication algebra homomorphism $\Delta^\alpha : \mathcal{H}^\alpha \to
\mathcal{H}^\alpha \otimes_R \mathcal{H}^\alpha$ on `ChargeRenormHopf R`. -/
def comulMap : ChargeRenormHopf R →ₐ[R] ChargeRenormHopf R ⊗[R] ChargeRenormHopf R :=
  liftEquiv R fun t ↦ 1 ⊗ₜ[R] var t + deltaCoact t

/-- Counit algebra homomorphism $\varepsilon : \mathcal{H}^\alpha \to R$ on `ChargeRenormHopf R`. -/
def counitMap : ChargeRenormHopf R →ₐ[R] R := liftEquiv R fun _ ↦ 0

private lemma lift_comulMap_var {A : Type*} [CommSemiring A] [Algebra R A]
    (φ ψ : ChargeRenormHopf R →ₐ[R] A) (t : BinaryTree Unit) :
    Algebra.TensorProduct.lift φ ψ (fun _ _ ↦ Commute.all _ _) (comulMap (R := R) (var t)) =
      ψ (var t) + TreeSeries.comp (fun s ↦ φ (var s))
        (TreeSeries.alphaSeriesOf fun s ↦ ψ (var s)) t := by
  simp only [comulMap, liftEquiv_var, deltaCoact, map_add, Algebra.TensorProduct.lift_tmul,
    map_one, one_mul, map_sum, TreeSeries.comp_apply, map_coactCoeff]

private lemma comulMap_var_eq_add_comp :
    (fun w ↦ comulMap (R := R) (var w)) = (fun w ↦ (1 : ChargeRenormHopf R) ⊗ₜ[R] var w) +
      TreeSeries.comp (fun w ↦ var w ⊗ₜ[R] (1 : ChargeRenormHopf R))
        (TreeSeries.alphaSeriesOf fun w ↦ (1 : ChargeRenormHopf R) ⊗ₜ[R] var w) := by
  ext w; let H := ChargeRenormHopf R
  have h := lift_comulMap_var (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
    (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) w
  rwa [show Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
    (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (fun _ _ ↦ Commute.all _ _) =
    AlgHom.id R (H ⊗[R] H) from by apply Algebra.TensorProduct.ext'; simp, AlgHom.id_apply] at h

private lemma coassoc_comulMap :
    (Algebra.TensorProduct.assoc R R R (ChargeRenormHopf R) (ChargeRenormHopf R)
        (ChargeRenormHopf R)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulMap (R := R)) (.id R (ChargeRenormHopf R))).comp
        (comulMap (R := R))) =
    (Algebra.TensorProduct.map (.id R (ChargeRenormHopf R)) (comulMap (R := R))).comp
      (comulMap (R := R)) := by
  let H := ChargeRenormHopf R
  let ι₁ : H →ₐ[R] H ⊗[R] (H ⊗[R] H) := Algebra.TensorProduct.includeLeft
  let ι₂ : H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
  let ι₃ : H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
  let φ₁₂ := (Algebra.TensorProduct.lift ι₁ ι₂ fun _ _ ↦ Commute.all _ _).comp (comulMap (R := R))
  let φ₂₃ := (Algebra.TensorProduct.lift ι₂ ι₃ fun _ _ ↦ Commute.all _ _).comp (comulMap (R := R))
  rw [← AlgHom.comp_assoc,
    show (Algebra.TensorProduct.assoc R R R H H H).toAlgHom.comp
        (Algebra.TensorProduct.map (comulMap (R := R)) (.id R H)) =
      Algebra.TensorProduct.lift φ₁₂ ι₃ fun _ _ ↦ Commute.all _ _ from by
      apply Algebra.TensorProduct.ext'; intro a b; simp only [AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.lift_tmul, φ₁₂, ι₁, ι₂, ι₃]
      induction comulMap (R := R) a using TensorProduct.inductionOn with
      | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hy],
    show Algebra.TensorProduct.map (.id R H) (comulMap (R := R)) =
      Algebra.TensorProduct.lift ι₁ φ₂₃ fun _ _ ↦ Commute.all _ _ from by
      apply Algebra.TensorProduct.ext'; intro a b; simp only [Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, φ₂₃, ι₁, ι₂, ι₃]
      induction comulMap (R := R) b using TensorProduct.inductionOn with
      | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy]]
  ext t; rw [AlgHom.comp_apply, AlgHom.comp_apply, lift_comulMap_var, lift_comulMap_var]
  have h12 : (fun s ↦ φ₁₂ (var s)) = (fun s ↦ ι₂ (var s)) +
      TreeSeries.comp (fun s ↦ ι₁ (var s)) (TreeSeries.alphaSeriesOf fun s ↦ ι₂ (var s)) :=
    funext fun s ↦ lift_comulMap_var ι₁ ι₂ s
  have h23 : (fun s ↦ φ₂₃ (var s)) = (fun s ↦ ι₃ (var s)) +
      TreeSeries.comp (fun s ↦ ι₂ (var s)) (TreeSeries.alphaSeriesOf fun s ↦ ι₃ (var s)) :=
    funext fun s ↦ lift_comulMap_var ι₂ ι₃ s
  change ι₃ (var t) + TreeSeries.comp (fun s ↦ φ₁₂ (var s))
      (TreeSeries.alphaSeriesOf fun s ↦ ι₃ (var s)) t =
    φ₂₃ (var t) + TreeSeries.comp (fun s ↦ ι₁ (var s))
      (TreeSeries.alphaSeriesOf fun s ↦ φ₂₃ (var s)) t
  rw [h12, h23, congrFun h23 t, TreeSeries.comp_add_left,
    TreeSeries.comp_assoc _ (TreeSeries.alphaSeriesOf_nil _) (TreeSeries.alphaSeriesOf_nil _),
    TreeSeries.comp_alphaSeriesOf, Pi.add_apply, Pi.add_apply, add_assoc]

private lemma rTensor_counit_comulMap :
    (Algebra.TensorProduct.map (counitMap (R := R)) (.id R (ChargeRenormHopf R))).comp
        (comulMap (R := R)) = (Algebra.TensorProduct.lid R (ChargeRenormHopf R)).symm := by
  ext t; simp [comulMap, deltaCoact, counitMap]

private lemma lTensor_counit_comulMap :
    (Algebra.TensorProduct.map (.id R (ChargeRenormHopf R)) (counitMap (R := R))).comp
        (comulMap (R := R)) = (Algebra.TensorProduct.rid R R (ChargeRenormHopf R)).symm := by
  ext t
  have hcou : ∀ s, counitMap (R := R) (coactCoeff (R := R) s t) = if t = s then 1 else 0 := fun s ↦
    by rw [map_coactCoeff, show (fun w ↦ counitMap (R := R) (var w)) = 0 from by
      ext w; simp [counitMap], TreeSeries.alphaSeriesOf_zero, TreeSeries.seriesPow_corollaSeries,
      TreeSeries.basis_apply]
  simp only [AlgHom.comp_apply, comulMap, liftEquiv_var, map_add, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, counitMap, map_one, TensorProduct.tmul_zero, zero_add, deltaCoact, map_sum]
  rw [← sum_treesOfNumNodesLe, Finset.sum_eq_single t]
  · change var t ⊗ₜ[R] counitMap (R := R) (coactCoeff t t) = var t ⊗ₜ[R] 1; simp
  · intro s _ hst; change var s ⊗ₜ[R] counitMap (R := R) (coactCoeff s t) = 0
    rw [hcou s, ite_eq_right (Ne.symm hst), TensorProduct.tmul_zero]
  · exact fun ht ↦ absurd (mem_treesOfNumNodesLe.mpr le_rfl) ht

/-- Bialgebra structure on `ChargeRenormHopf R` over any commutative semiring `R`. -/
instance instBialgebra : Bialgebra R (ChargeRenormHopf R) :=
  Bialgebra.ofAlgHom comulMap counitMap (by exact coassoc_comulMap)
    (by exact rTensor_counit_comulMap) (by exact lTensor_counit_comulMap)

/-- Coproduct formula on polynomial generators: $\Delta^\alpha(V(t)) = 1 \otimes V(t) +
\delta^\alpha(V(t))$. -/
theorem comul_var (t : BinaryTree Unit) :
    Coalgebra.comul (R := R) (var (R := R) t) = 1 ⊗ₜ[R] var t + deltaCoact t := liftEquiv_var _ t

@[simp] theorem comul_var_nil : Coalgebra.comul (R := R) (var (R := R) .nil) =
    1 ⊗ₜ[R] var (R := R) .nil + var (R := R) .nil ⊗ₜ[R] 1 := by rw [comul_var, deltaCoact_nil]

@[simp] theorem counit_var (t : BinaryTree Unit) :
    Coalgebra.counit (R := R) (var (R := R) t) = 0 := liftEquiv_var _ t

@[simp] theorem counit_treeElem (t : BinaryTree Unit) :
    Coalgebra.counit (R := R) (treeElem (R := R) t) = if t = .nil then 1 else 0 := by
  change counitMap (R := R) (treeElem t) = _
  rw [map_treeElem, show (fun w ↦ counitMap (R := R) (var w)) = 0 from by ext w; simp [counitMap],
    TreeSeries.overSeriesOf_zero, TreeSeries.one_apply]

@[simp] theorem counit_coactCoeff (s t : BinaryTree Unit) :
    Coalgebra.counit (R := R) (coactCoeff (R := R) s t) = if t = s then 1 else 0 := by
  change counitMap (R := R) (coactCoeff s t) = _
  rw [map_coactCoeff, show (fun w ↦ counitMap (R := R) (var w)) = 0 from by ext w; simp [counitMap],
    TreeSeries.alphaSeriesOf_zero, TreeSeries.seriesPow_corollaSeries, TreeSeries.basis_apply]

/-- Comultiplication on `treeElem l`:
$\Delta^\alpha(l) = \sum_{|s| \le |l|} s \otimes \mathrm{comulCoeff}(s, l)$. -/
theorem comul_treeElem (l : BinaryTree Unit) :
    Coalgebra.comul (R := R) (treeElem (R := R) l) =
      ∑ n ∈ Finset.range (l.numNodes + 1), ∑ s ∈ BinaryTree.treesOfNumNodesEq n,
        treeElem (R := R) s ⊗ₜ[R] comulCoeff (R := R) s l := by
  let H := ChargeRenormHopf R; let incL : H →ₐ[R] H ⊗[R] H := Algebra.TensorProduct.includeLeft
  let incR : H →ₐ[R] H ⊗[R] H := Algebra.TensorProduct.includeRight
  change comulMap (R := R) (treeElem l) = _
  rw [map_treeElem, comulMap_var_eq_add_comp, TreeSeries.overSeriesOf_add_comp,
    TreeSeries.overMul_apply, ← sum_treesOfNumNodesLe, ← List.sum_toFinset _ (nodup_overDecomp l),
    show TreeSeries.overSeriesOf (fun w ↦ var w ⊗ₜ[R] (1 : H)) = TreeSeries.map incL univOver from
      by rw [univOver_eq_overSeriesOf, TreeSeries.map_overSeriesOf]; rfl,
    show TreeSeries.overSeriesOf (fun w ↦ (1 : H) ⊗ₜ[R] var w) = TreeSeries.map incR univOver from
      by rw [univOver_eq_overSeriesOf, TreeSeries.map_overSeriesOf]; rfl,
    show TreeSeries.alphaSeriesOf (fun w ↦ (1 : H) ⊗ₜ[R] var w) =
      TreeSeries.map incR univAlphaSeries from by
        rw [univAlphaSeries, TreeSeries.map_alphaSeriesOf]; rfl]
  rw [Finset.sum_congr rfl fun p hp ↦ show TreeSeries.comp (TreeSeries.map incL univOver)
      (TreeSeries.map incR univAlphaSeries) p.1 * TreeSeries.map incR univOver p.2 =
      ∑ s ∈ treesOfNumNodesLe l.numNodes, treeElem (R := R) s ⊗ₜ[R]
        (TreeSeries.seriesPow (univAlphaSeries (R := R)) s p.1 * treeElem (R := R) p.2) from by
    have := (numNodes_over p.1 p.2).symm.trans
      (congrArg numNodes (mem_overDecomp_iff.mp (List.mem_toFinset.mp hp)))
    rw [TreeSeries.comp_apply, ← sum_treesOfNumNodesLe, Finset.sum_mul]
    refine (Finset.sum_subset (s₂ := treesOfNumNodesLe l.numNodes) (fun s hs ↦
      mem_treesOfNumNodesLe.mpr (le_trans (mem_treesOfNumNodesLe.mp hs) (by omega)))
      fun s _ hs' ↦ ?_).trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    · have hlt : p.1.numNodes < s.numNodes := by have := mt mem_treesOfNumNodesLe.mpr hs'; omega
      rw [← TreeSeries.map_seriesPow incR]; simp only [TreeSeries.map_apply]
      rw [TreeSeries.seriesPow_eq_zero_of_lt univAlphaSeries_nil hlt, map_zero, mul_zero, zero_mul]
    · rw [← TreeSeries.map_seriesPow incR]
      simp [incL, incR, TreeSeries.map_apply, Algebra.TensorProduct.tmul_mul_tmul], Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [comulCoeff, TreeSeries.overMul_apply, ← List.sum_toFinset _ (nodup_overDecomp l),
      TensorProduct.tmul_sum]; rfl

/-- Coalgebra coassociativity identity for the universal coaction coefficients:
$\Delta^\alpha(\mathrm{coactCoeff}(r, t)) =
  \sum_{|s| \le |t|} \mathrm{coactCoeff}(r, s) \otimes \mathrm{coactCoeff}(s, t)$. -/
theorem comul_coactCoeff (r t : BinaryTree Unit) :
    Coalgebra.comul (R := R) (coactCoeff (R := R) r t) =
      ∑ n ∈ Finset.range (t.numNodes + 1), ∑ s ∈ BinaryTree.treesOfNumNodesEq n,
        coactCoeff (R := R) r s ⊗ₜ[R] coactCoeff (R := R) s t := by
  let H := ChargeRenormHopf R; let incL : H →ₐ[R] H ⊗[R] H := Algebra.TensorProduct.includeLeft
  let incR : H →ₐ[R] H ⊗[R] H := Algebra.TensorProduct.includeRight
  change comulMap (R := R) (coactCoeff r t) = _
  rw [map_coactCoeff, comulMap_var_eq_add_comp, ← TreeSeries.comp_alphaSeriesOf,
    ← TreeSeries.seriesPow_comp _ (TreeSeries.alphaSeriesOf_nil _) r, TreeSeries.comp_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show TreeSeries.alphaSeriesOf (fun w ↦ var w ⊗ₜ[R] (1 : H)) =
      TreeSeries.map incL univAlphaSeries from by
        rw [univAlphaSeries, TreeSeries.map_alphaSeriesOf]; rfl,
    show TreeSeries.alphaSeriesOf (fun w ↦ (1 : H) ⊗ₜ[R] var w) =
      TreeSeries.map incR univAlphaSeries from by
        rw [univAlphaSeries, TreeSeries.map_alphaSeriesOf]; rfl,
    ← TreeSeries.map_seriesPow incL, ← TreeSeries.map_seriesPow incR]
  simp [incL, incR, coactCoeff, TreeSeries.map_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- Explicit evaluation $\delta^\alpha(V(Y \vee |)) = V(Y) \otimes V(|) + V(Y \vee |) \otimes 1$. -/
theorem deltaCoact_corolla_node_nil : deltaCoact (R := R) (corolla △ .nil) =
    var (R := R) corolla ⊗ₜ[R] var .nil + var (R := R) (corolla △ .nil) ⊗ₜ[R] 1 := by
  rw [deltaCoact_node]; simp only [numNodes, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    treesOfNumNodesEq_zero, treesOfNumNodesEq_one, Finset.sum_singleton, coactCoeff_self, mul_one,
    comulCoeff, TreeSeries.overMul_apply, corolla_def]; simp

/-- Non-cocommutativity witness for `ChargeRenormHopf R` over any nontrivial semiring `R`. -/
theorem not_cocomm_of_nontrivial [Nontrivial R] : ∃ x : ChargeRenormHopf R,
    TensorProduct.comm R _ _ (Coalgebra.comul (R := R) x) ≠ Coalgebra.comul (R := R) x := by
  refine ⟨var (corolla △ .nil), fun h ↦ ?_⟩
  let f : ChargeRenormHopf R →ₐ[R] R := liftEquiv R fun s ↦ if s = corolla then 1 else 0
  let g : ChargeRenormHopf R →ₐ[R] R := liftEquiv R fun s ↦ if s = .nil then 1 else 0
  have h' := congrArg (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _) h
  simp only [comul_var, deltaCoact_corolla_node_nil, map_add, TensorProduct.comm_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, f, g, liftEquiv_var] at h'; simp [corolla_def] at h'

/-- Character convolution product evaluated on polynomial generators `var t`. -/
theorem convMul_var {A : Type*} [CommSemiring A] [Algebra R A]
    (φ ψ : WithConv (ChargeRenormHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    (φ * ψ) (var t) = ψ (var t) + TreeSeries.comp (fun s ↦ φ (var s))
      (TreeSeries.alphaSeriesOf fun s ↦ ψ (var s)) t := by
  rw [AlgHom.convMul_apply]; exact lift_comulMap_var φ.ofConv ψ.ofConv t

theorem convOne_var {A : Type*} [CommSemiring A] [Algebra R A] (t : BinaryTree Unit) :
    (1 : WithConv (ChargeRenormHopf R →ₐ[R] A)) (var t) = 0 := by
  rw [AlgHom.convOne_apply, counit_var, map_zero]
end BialgebraSection

section HopfSection
variable {R : Type*} [CommRing R]
/-- Commutative ring structure on `ChargeRenormHopf R`. -/
instance instCommRing : CommRing (ChargeRenormHopf R) :=
  inferInstanceAs (CommRing (MvPolynomial (BinaryTree Unit) R))

/-- The universal formal diffeomorphism `TreeSeries.alphaMap univSeries` in
`DiffGroup (ChargeRenormHopf R)`. -/
def univAlpha : DiffGroup (ChargeRenormHopf R) := TreeSeries.alphaMap (univSeries (R := R))

theorem univAlpha_val : (univAlpha (R := R)).val = univAlphaSeries (R := R) :=
  (TreeSeries.alphaSeriesOf_eq_alphaMap (univSeries (R := R))).symm

/-- Antipode algebra endomorphism $S^\alpha : \mathcal{H}^\alpha \to \mathcal{H}^\alpha$. -/
def antipodeMap : ChargeRenormHopf R →ₐ[R] ChargeRenormHopf R :=
  liftEquiv R (-TreeSeries.comp (univSeries (R := R)) (univAlpha (R := R))⁻¹.val)

private lemma antipodeMap_var_fun : (fun s ↦ antipodeMap (R := R) (var s)) =
    -TreeSeries.comp (univSeries (R := R)) (univAlpha (R := R))⁻¹.val :=
  funext fun s ↦ liftEquiv_var _ s

private lemma antipode_conv_eq_counit (f g : ChargeRenormHopf R →ₐ[R] ChargeRenormHopf R)
    (hfg : ∀ t, g (var t) + TreeSeries.comp (fun s ↦ f (var s))
      (TreeSeries.alphaSeriesOf fun s ↦ g (var s)) t = 0) :
    LinearMap.mul' R (ChargeRenormHopf R) ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ
        Coalgebra.comul = Algebra.linearMap R (ChargeRenormHopf R) ∘ₗ Coalgebra.counit := by
  have halg : (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _).comp
      (comulMap (R := R)) = (Algebra.ofId R (ChargeRenormHopf R)).comp (counitMap (R := R)) := by
    ext t; simp [lift_comulMap_var, hfg t, counitMap]
  refine LinearMap.ext fun x ↦ ?_
  change LinearMap.mul' R _ (TensorProduct.map f.toLinearMap g.toLinearMap (comulMap (R := R) x)) =
    Algebra.ofId R _ (counitMap (R := R) x)
  rw [show ∀ u, LinearMap.mul' R (ChargeRenormHopf R)
      (TensorProduct.map f.toLinearMap g.toLinearMap u) =
      Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _) u from fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ hx hy => simp only [map_add, hx, hy]]
  exact AlgHom.congr_fun halg x

/-- Hopf algebra structure on `ChargeRenormHopf R` over any commutative ring `R`. -/
instance instHopfAlgebra : HopfAlgebra R (ChargeRenormHopf R) where
  toHopfAlgebraStruct := { antipode := (antipodeMap (R := R)).toLinearMap }
  mul_antipode_rTensor_comul := by
    refine antipode_conv_eq_counit (antipodeMap (R := R)) (.id R (ChargeRenormHopf R)) fun t ↦ ?_
    rw [antipodeMap_var_fun, show (fun s ↦ AlgHom.id R (ChargeRenormHopf R) (var s)) =
      univSeries (R := R) from rfl, TreeSeries.alphaSeriesOf_eq_alphaMap, TreeSeries.comp_neg_left]
    change var t + (-(TreeSeries.comp (TreeSeries.comp (univSeries (R := R))
      (univAlpha (R := R))⁻¹.val) (univAlpha (R := R)).val)) t = 0
    rw [TreeSeries.comp_assoc _ (univAlpha (R := R))⁻¹.coeff_nil (univAlpha (R := R)).coeff_nil,
      ← DiffGroup.mul_val, inv_mul_cancel, DiffGroup.one_val, TreeSeries.comp_corollaSeries_right]
    simp
  mul_antipode_lTensor_comul := by
    refine antipode_conv_eq_counit (.id R (ChargeRenormHopf R)) (antipodeMap (R := R)) fun t ↦ ?_
    rw [antipodeMap_var_fun, show (fun s ↦ AlgHom.id R (ChargeRenormHopf R) (var s)) =
      univSeries (R := R) from rfl, TreeSeries.alphaSeriesOf_eq_alphaMap, univAlpha,
      ← TreeSeries.alphaMap_inv]
    simp [antipodeMap, univAlpha]

@[simp] theorem antipode_var (t : BinaryTree Unit) : HopfAlgebra.antipode R (var (R := R) t) =
    -TreeSeries.comp (univSeries (R := R)) (univAlpha (R := R))⁻¹.val t := liftEquiv_var _ t

theorem antipode_var_nil :
    HopfAlgebra.antipode R (var (R := R) .nil) = -var (R := R) .nil := by simp [antipode_var]

/-- Canonical group isomorphism identifying `A`-valued characters of `ChargeRenormHopf R` with
`DiffGroup.alphaSubgroup A` ($G^\alpha$). -/
def equivAlphaSubgroup {A : Type*} [CommRing A] [Algebra R A] :
    WithConv (ChargeRenormHopf R →ₐ[R] A) ≃* DiffGroup.alphaSubgroup A where
  toFun φ := ⟨TreeSeries.alphaMap fun t ↦ φ (var t), ⟨_, rfl⟩⟩
  invFun F := WithConv.toConv (liftEquiv R (Classical.choose F.2))
  left_inv φ := WithConv.ofConv_injective <| hom_ext fun t ↦ by
    simpa [liftEquiv_var] using congrFun (TreeSeries.alphaMap_injective (Classical.choose_spec
      (⟨_, rfl⟩ : ∃ S, TreeSeries.alphaMap S = TreeSeries.alphaMap fun s ↦ φ (var s)))) t
  right_inv F := Subtype.ext <| by
    simpa [show (fun t ↦ (WithConv.toConv (liftEquiv R (Classical.choose F.2))) (var t)) =
      Classical.choose F.2 from funext fun t ↦ liftEquiv_var _ t] using Classical.choose_spec F.2
  map_mul' φ ψ := Subtype.ext <| by
    have hvar : (fun t ↦ (φ * ψ) (var t)) = (fun t ↦ ψ (var t)) +
        TreeSeries.comp (fun s ↦ φ (var s)) (TreeSeries.alphaMap fun s ↦ ψ (var s)).val := by
      ext t; rw [convMul_var, TreeSeries.alphaSeriesOf_eq_alphaMap]; rfl
    exact (congrArg TreeSeries.alphaMap hvar).trans (TreeSeries.alphaMap_mul _ _).symm

@[simp] theorem equivAlphaSubgroup_apply_val {A : Type*} [CommRing A] [Algebra R A]
    (φ : WithConv (ChargeRenormHopf R →ₐ[R] A)) :
    ((equivAlphaSubgroup (R := R) φ : DiffGroup A)).val =
      (TreeSeries.alphaMap fun t ↦ φ (var t)).val := rfl

@[simp] theorem equivAlphaSubgroup_symm_alphaMap_var {A : Type*} [CommRing A] [Algebra R A]
    (S : TreeSeries A) (t : BinaryTree Unit) :
    (equivAlphaSubgroup (R := R)).symm ⟨TreeSeries.alphaMap S, ⟨S, rfl⟩⟩ (var t) = S t := by
  have hex : ∃ T, TreeSeries.alphaMap T = TreeSeries.alphaMap S := ⟨S, rfl⟩
  simpa [equivAlphaSubgroup] using
    congrFun (TreeSeries.alphaMap_injective (Classical.choose_spec hex)) t
end HopfSection
end ChargeRenormHopf

/-! ### Right `ChargeRenormHopf R`-comodule bialgebras on pruning Hopf algebras -/

section PruningComoduleBialgebra
open ChargeRenormHopf (coactCoeff)
private structure PruningSpec (R : Type*) [CommSemiring R] where
  op : BinaryTree Unit → BinaryTree Unit → BinaryTree Unit
  decomp : BinaryTree Unit → List (BinaryTree Unit × BinaryTree Unit)
  mem_iff : ∀ {t p}, p ∈ decomp t ↔ op p.1 p.2 = t
  nodup : ∀ t, (decomp t).Nodup
  numNodes_op : ∀ u v, (op u v).numNodes = u.numNodes + v.numNodes
  coactCoeff_op : ∀ t₁ t₂ t, coactCoeff (R := R) (op t₁ t₂) t =
    ((decomp t).map fun p ↦ coactCoeff (R := R) t₁ p.1 * coactCoeff (R := R) t₂ p.2).sum

private def underPruningSpec (R : Type*) [CommSemiring R] : PruningSpec R :=
  ⟨under, underDecomp, mem_underDecomp_iff, nodup_underDecomp, numNodes_under, fun t₁ t₂ t ↦
    congrFun (TreeSeries.seriesPow_under ChargeRenormHopf.univAlphaSeries_nil t₁ t₂) t⟩

private def overPruningSpec (R : Type*) [CommSemiring R] : PruningSpec R :=
  ⟨over, overDecomp, mem_overDecomp_iff, nodup_overDecomp, numNodes_over, fun t₁ t₂ t ↦
    congrFun (TreeSeries.seriesPow_over ChargeRenormHopf.univAlphaSeries t₁ t₂) t⟩

private noncomputable def tensorCombineAlgHom {R H A B : Type*} [CommSemiring R]
    [CommSemiring H] [Algebra R H] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] :
    (A ⊗[R] H) ⊗[R] (B ⊗[R] H) →ₐ[R] (A ⊗[R] B) ⊗[R] H :=
  (Algebra.TensorProduct.map (AlgHom.id R (A ⊗[R] B)) (Algebra.TensorProduct.lmul' R (S := H))).comp
    (Algebra.TensorProduct.tensorTensorTensorComm R R R R A H B H).toAlgHom

private lemma rTensor_algMap {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] (f : A →ₐ[R] B) (u : A ⊗[R] C) :
    f.toLinearMap.rTensor C u = Algebra.TensorProduct.map f (AlgHom.id R C) u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => rfl | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma lTensor_algMap {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] (f : B →ₐ[R] C) (u : A ⊗[R] B) :
    f.toLinearMap.lTensor A u = Algebra.TensorProduct.map (AlgHom.id R A) f u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => rfl | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma coact_gen_of_nonLeaf {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    (gen : BinaryTree Unit → B) (hgen_nil : gen .nil = 1)
    (coactAlg : B →ₐ[R] B ⊗[R] ChargeRenormHopf R) (hcoact_ne : ∀ {t : BinaryTree Unit}, t ≠ .nil →
      coactAlg (gen t) = ∑ n ∈ Finset.range (t.numNodes + 1), ∑ s ∈ treesOfNumNodesEq n,
        gen s ⊗ₜ[R] coactCoeff (R := R) s t) (t : BinaryTree Unit) :
    coactAlg (gen t) = ∑ n ∈ Finset.range (t.numNodes + 1), ∑ s ∈ treesOfNumNodesEq n,
      gen s ⊗ₜ[R] coactCoeff (R := R) s t :=
  if ht : t = .nil then by subst ht; simp [hgen_nil, Algebra.TensorProduct.one_def]
  else hcoact_ne ht

private structure PruningData (R B : Type*) [CommSemiring R] [Semiring B] [Bialgebra R B] where
  spec : PruningSpec R
  ι : NonLeafTree → B
  gen : BinaryTree Unit → B
  hgen_coe : ∀ t : NonLeafTree, gen t.1 = ι t
  hcomul : ∀ t, Coalgebra.comul (R := R) (gen t) =
    ((spec.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum
  hcounit : ∀ t, Coalgebra.counit (R := R) (gen t) = if t = .nil then 1 else 0
  coactAlg : B →ₐ[R] B ⊗[R] ChargeRenormHopf R
  hcoact : ∀ t, coactAlg (gen t) = ∑ n ∈ Finset.range (t.numNodes + 1),
    ∑ s ∈ treesOfNumNodesEq n, gen s ⊗ₜ[R] coactCoeff (R := R) s t

private lemma pruning_coassoc {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B]
    (D : PruningData R B)
    (hext : ∀ {f g : B →ₐ[R] B ⊗[R] (ChargeRenormHopf R ⊗[R] ChargeRenormHopf R)},
      (∀ t : NonLeafTree, f (D.ι t) = g (D.ι t)) → f = g) :
    TensorProduct.assoc R B (ChargeRenormHopf R) (ChargeRenormHopf R) ∘ₗ
        D.coactAlg.toLinearMap.rTensor (ChargeRenormHopf R) ∘ₗ D.coactAlg.toLinearMap =
      (Coalgebra.comul (R := R) (A := ChargeRenormHopf R)).lTensor B ∘ₗ D.coactAlg.toLinearMap := by
  have halg : (Algebra.TensorProduct.assoc R R R B (ChargeRenormHopf R)
      (ChargeRenormHopf R)).toAlgHom.comp ((Algebra.TensorProduct.map D.coactAlg
        (.id R (ChargeRenormHopf R))).comp D.coactAlg) = (Algebra.TensorProduct.map (.id R B)
        (Bialgebra.comulAlgHom R (ChargeRenormHopf R))).comp D.coactAlg := hext fun t ↦ by
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← D.hgen_coe, D.hcoact, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply,
      ChargeRenormHopf.comul_coactCoeff]
    simp_rw [← sum_treesOfNumNodesLe, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
      Algebra.TensorProduct.assoc_tmul]
    rw [Finset.sum_congr rfl fun s hs ↦ Finset.sum_subset (s₂ := treesOfNumNodesLe t.1.numNodes)
      (fun r hr ↦ mem_treesOfNumNodesLe.mpr (le_trans (mem_treesOfNumNodesLe.mp hr)
        (mem_treesOfNumNodesLe.mp hs))) fun r _ hr' ↦ by
        have hlt : s.numNodes < r.numNodes := by have := mt mem_treesOfNumNodesLe.mpr hr'; omega
        rw [ChargeRenormHopf.coactCoeff_eq_zero_of_lt hlt, TensorProduct.zero_tmul,
          TensorProduct.tmul_zero], Finset.sum_comm]
  refine LinearMap.ext fun b ↦ ?_
  change TensorProduct.assoc R B _ _ (D.coactAlg.toLinearMap.rTensor _ (D.coactAlg b)) =
    (Bialgebra.comulAlgHom R (ChargeRenormHopf R)).toLinearMap.lTensor B (D.coactAlg b)
  rw [rTensor_algMap, lTensor_algMap]; exact AlgHom.congr_fun halg b

private lemma pruning_lTensor_counit {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B]
    (D : PruningData R B)
    (hext : ∀ {f g : B →ₐ[R] B ⊗[R] R}, (∀ t : NonLeafTree, f (D.ι t) = g (D.ι t)) → f = g) :
    (Coalgebra.counit (R := R) (A := ChargeRenormHopf R)).lTensor B ∘ₗ D.coactAlg.toLinearMap =
      (TensorProduct.mk R B R).flip 1 := by
  have halg : (Algebra.TensorProduct.map (.id R B)
      (Bialgebra.counitAlgHom R (ChargeRenormHopf R))).comp D.coactAlg =
      (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] R) := hext fun t ↦ by
    simp only [AlgHom.comp_apply, ← D.hgen_coe, D.hcoact, map_sum, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Bialgebra.counitAlgHom_apply, ChargeRenormHopf.counit_coactCoeff,
      Algebra.TensorProduct.includeLeft_apply]
    rw [← sum_treesOfNumNodesLe, Finset.sum_eq_single t.1]
    · simp
    · intro s _ hst; simp [Ne.symm hst]
    · exact fun ht ↦ absurd (mem_treesOfNumNodesLe.mpr le_rfl) ht
  refine LinearMap.ext fun b ↦ ?_
  change (Bialgebra.counitAlgHom R (ChargeRenormHopf R)).toLinearMap.lTensor B (D.coactAlg b) = _
  rw [lTensor_algMap]; simpa [Algebra.TensorProduct.includeLeft_apply] using AlgHom.congr_fun halg b

private lemma pruning_comul_coact {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B]
    [TauCeti.Comodule R (ChargeRenormHopf R) B] (D : PruningData R B)
    (hcoact_eq : TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) (M := B) =
      D.coactAlg.toLinearMap) (hext : ∀ {f g : B →ₐ[R] (B ⊗[R] B) ⊗[R] ChargeRenormHopf R},
      (∀ t : NonLeafTree, f (D.ι t) = g (D.ι t)) → f = g) :
    TauCeti.Comodule.tensorCoact (R := R) (C := ChargeRenormHopf R) (M := B) (N := B) ∘ₗ
        Coalgebra.comul (R := R) (A := B) =
      (Coalgebra.comul (R := R) (A := B)).rTensor (ChargeRenormHopf R) ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) (M := B) := by
  have halg : (tensorCombineAlgHom (R := R) (H := ChargeRenormHopf R)).comp
      ((Algebra.TensorProduct.map D.coactAlg D.coactAlg).comp (Bialgebra.comulAlgHom R B)) =
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (.id R (ChargeRenormHopf R))).comp
        D.coactAlg := hext fun t ↦ by
    let N := t.1.numNodes
    simp only [AlgHom.comp_apply, ← D.hgen_coe, Bialgebra.comulAlgHom_apply, D.hcomul,
      map_list_sum, List.map_map, Function.comp_def, Algebra.TensorProduct.map_tmul]
    rw [D.hcoact]; simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Bialgebra.comulAlgHom_apply, D.hcomul]
    rw [← sum_treesOfNumNodesLe, ← List.sum_toFinset _ (D.spec.nodup t.1)]
    have hexp : ∀ u : BinaryTree Unit, u.numNodes ≤ N → D.coactAlg (D.gen u) =
        ∑ a ∈ treesOfNumNodesLe N, D.gen a ⊗ₜ[R] coactCoeff (R := R) a u := fun u hu ↦ by
      rw [D.hcoact, ← sum_treesOfNumNodesLe]
      exact Finset.sum_subset (fun a ha ↦ mem_treesOfNumNodesLe.mpr
        (le_trans (mem_treesOfNumNodesLe.mp ha) hu)) fun a _ ha' ↦ by
          rw [ChargeRenormHopf.coactCoeff_eq_zero_of_lt
            (by have := mt mem_treesOfNumNodesLe.mpr ha'; omega), TensorProduct.tmul_zero]
    have hLHS : (∑ p ∈ (D.spec.decomp t.1).toFinset, tensorCombineAlgHom (R := R)
        (H := ChargeRenormHopf R) (D.coactAlg (D.gen p.1) ⊗ₜ[R] D.coactAlg (D.gen p.2))) =
        ∑ q ∈ treesOfNumNodesLe N ×ˢ treesOfNumNodesLe N, (D.gen q.1 ⊗ₜ[R] D.gen q.2) ⊗ₜ[R]
          coactCoeff (R := R) (D.spec.op q.1 q.2) t.1 := by
      rw [Finset.sum_congr rfl fun p hp ↦ show tensorCombineAlgHom (R := R)
          (H := ChargeRenormHopf R) (D.coactAlg (D.gen p.1) ⊗ₜ[R] D.coactAlg (D.gen p.2)) =
          ∑ q ∈ treesOfNumNodesLe N ×ˢ treesOfNumNodesLe N, (D.gen q.1 ⊗ₜ[R] D.gen q.2) ⊗ₜ[R]
            (coactCoeff (R := R) q.1 p.1 * coactCoeff (R := R) q.2 p.2) from by
        have := (D.spec.numNodes_op p.1 p.2).symm.trans
          (congrArg numNodes (D.spec.mem_iff.mp (List.mem_toFinset.mp hp)))
        rw [hexp p.1 (by omega), hexp p.2 (by omega), TensorProduct.sum_tmul, map_sum,
          Finset.sum_product]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [TensorProduct.tmul_sum, map_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by simp [tensorCombineAlgHom], Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [← TensorProduct.tmul_sum, List.sum_toFinset _ (D.spec.nodup t.1),
          ← D.spec.coactCoeff_op]
    have hRHS : (∑ s ∈ treesOfNumNodesLe N, ((D.spec.decomp s).map fun p ↦
        D.gen p.1 ⊗ₜ[R] D.gen p.2).sum ⊗ₜ[R] coactCoeff (R := R) s t.1) =
        ∑ q ∈ treesOfNumNodesLe N ×ˢ treesOfNumNodesLe N, (D.gen q.1 ⊗ₜ[R] D.gen q.2) ⊗ₜ[R]
          coactCoeff (R := R) (D.spec.op q.1 q.2) t.1 := by
      rw [← Finset.sum_subset (s₁ := (treesOfNumNodesLe N).biUnion fun s ↦
          (D.spec.decomp s).toFinset) fun q hq ↦ by
          obtain ⟨s, hs, hqs⟩ := Finset.mem_biUnion.mp hq
          rw [List.mem_toFinset, D.spec.mem_iff] at hqs
          rw [mem_treesOfNumNodesLe, ← hqs, D.spec.numNodes_op] at hs
          exact Finset.mem_product.mpr
            ⟨mem_treesOfNumNodesLe.mpr (by omega), mem_treesOfNumNodesLe.mpr (by omega)⟩]
      · rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rw [List.mem_toFinset, D.spec.mem_iff] at h₁ h₂; exact hne (h₁.symm.trans h₂)]
        exact Finset.sum_congr rfl fun s _ ↦ by
          rw [← List.sum_toFinset _ (D.spec.nodup s), TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun q hq ↦ by rw [D.spec.mem_iff.mp (List.mem_toFinset.mp hq)]
      · intro q _ hnot; have hgt : N < (D.spec.op q.1 q.2).numNodes := by
          by_contra hle; exact hnot (Finset.mem_biUnion.mpr ⟨D.spec.op q.1 q.2,
            mem_treesOfNumNodesLe.mpr (by omega), List.mem_toFinset.mpr (D.spec.mem_iff.mpr rfl)⟩)
        rw [ChargeRenormHopf.coactCoeff_eq_zero_of_lt hgt, TensorProduct.tmul_zero]
    rw [hLHS, ← hRHS]
  refine LinearMap.ext fun b ↦ ?_
  change TauCeti.Comodule.tensorCoact (R := R) (C := ChargeRenormHopf R)
      (Bialgebra.comulAlgHom R B b) = (Bialgebra.comulAlgHom R B).toLinearMap.rTensor
      (ChargeRenormHopf R) (TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) b)
  rw [show ∀ u : B ⊗[R] B, TauCeti.Comodule.tensorCoact (R := R) (C := ChargeRenormHopf R) u =
      tensorCombineAlgHom (R := R) (H := ChargeRenormHopf R)
        (Algebra.TensorProduct.map D.coactAlg D.coactAlg u) from fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [TauCeti.Comodule.tensorCoact_tmul, Algebra.TensorProduct.map_tmul, hcoact_eq,
        AlgHom.toLinearMap_apply]
      induction D.coactAlg a using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul _ _ => induction D.coactAlg b using TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | tmul _ _ => simp [tensorCombineAlgHom],
    rTensor_algMap, hcoact_eq, AlgHom.toLinearMap_apply]
  exact AlgHom.congr_fun halg b

private lemma pruning_counit_coact {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B]
    [TauCeti.Comodule R (ChargeRenormHopf R) B] (D : PruningData R B)
    (hcoact_eq : TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) (M := B) =
      D.coactAlg.toLinearMap) (hext : ∀ {f g : B →ₐ[R] R ⊗[R] ChargeRenormHopf R},
      (∀ t : NonLeafTree, f (D.ι t) = g (D.ι t)) → f = g) :
    (Coalgebra.counit (R := R) (A := B)).rTensor (ChargeRenormHopf R) ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) (M := B) =
      (TensorProduct.mk R R (ChargeRenormHopf R)).flip (1 : ChargeRenormHopf R) ∘ₗ
        Coalgebra.counit (R := R) (A := B) := by
  have halg : (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R B)
      (.id R (ChargeRenormHopf R))).comp D.coactAlg = (Algebra.TensorProduct.includeLeft :
      R →ₐ[R] R ⊗[R] ChargeRenormHopf R).comp (Bialgebra.counitAlgHom R B) := hext fun t ↦ by
    simp only [AlgHom.comp_apply, ← D.hgen_coe, D.hcoact, map_sum, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Bialgebra.counitAlgHom_apply, D.hcounit, t.2, ↓reduceIte, map_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun s _ ↦ by
      by_cases hs : s = .nil <;> simp [hs, t.2]
  refine LinearMap.ext fun b ↦ ?_
  change (Bialgebra.counitAlgHom R B).toLinearMap.rTensor (ChargeRenormHopf R)
      (TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) b) =
    Coalgebra.counit (R := R) b ⊗ₜ[R] 1
  rw [rTensor_algMap, hcoact_eq, AlgHom.toLinearMap_apply]
  simpa [Algebra.TensorProduct.includeLeft_apply] using AlgHom.congr_fun halg b
section Coactions
variable {R : Type*} [CommSemiring R]
namespace UnderPruningHopf
/-- Right `ChargeRenormHopf R`-comodule algebra coaction on `UnderPruningHopf R`. -/
def coactCharge : UnderPruningHopf R →ₐ[R] UnderPruningHopf R ⊗[R] ChargeRenormHopf R :=
  liftEquiv R fun t ↦ ∑ n ∈ Finset.range (t.1.numNodes + 1), ∑ s ∈ treesOfNumNodesEq n,
    gen (R := R) s ⊗ₜ[R] ChargeRenormHopf.coactCoeff (R := R) s t.1

private def pruningData : PruningData R (UnderPruningHopf R) :=
  ⟨underPruningSpec R, ι, gen, gen_coe, comul_gen, counit_gen, coactCharge,
    coact_gen_of_nonLeaf gen gen_nil coactCharge fun ht ↦ by simp [coactCharge, gen_of_ne_nil ht]⟩

/-- Right `ChargeRenormHopf R`-comodule algebra structure on `UnderPruningHopf R`. -/
instance instComoduleAlgebraCharge :
    TauCeti.ComoduleAlgebra R (ChargeRenormHopf R) (UnderPruningHopf R) :=
  { coact := (coactCharge (R := R)).toLinearMap, coact_one := coactCharge.map_one,
    coact_mul := coactCharge.map_mul, coassoc := by exact pruning_coassoc pruningData hom_ext,
    lTensor_counit_comp_coact := by exact pruning_lTensor_counit pruningData hom_ext }

/-- Right `ChargeRenormHopf R`-comodule bialgebra structure on `UnderPruningHopf R`. -/
instance instComoduleBialgebraCharge :
    Bialgebra.ComoduleBialgebra R (ChargeRenormHopf R) (UnderPruningHopf R) :=
  { comul_coact := by exact pruning_comul_coact pruningData rfl hom_ext,
    counit_coact := by exact pruning_counit_coact pruningData rfl hom_ext }

@[simp] theorem coact_charge_gen (t : BinaryTree Unit) :
    TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) (gen (R := R) t) =
      ∑ n ∈ Finset.range (t.numNodes + 1), ∑ s ∈ treesOfNumNodesEq n,
        gen (R := R) s ⊗ₜ[R] ChargeRenormHopf.coactCoeff (R := R) s t := pruningData.hcoact t
end UnderPruningHopf
namespace OverPruningHopf
/-- Right `ChargeRenormHopf R`-comodule algebra coaction on `OverPruningHopf R`. -/
def coactCharge : OverPruningHopf R →ₐ[R] OverPruningHopf R ⊗[R] ChargeRenormHopf R :=
  liftEquiv R fun t ↦ ∑ n ∈ Finset.range (t.1.numNodes + 1), ∑ s ∈ treesOfNumNodesEq n,
    gen (R := R) s ⊗ₜ[R] ChargeRenormHopf.coactCoeff (R := R) s t.1

private def pruningData : PruningData R (OverPruningHopf R) :=
  ⟨overPruningSpec R, ι, gen, gen_coe, comul_gen, counit_gen, coactCharge,
    coact_gen_of_nonLeaf gen gen_nil coactCharge fun ht ↦ by simp [coactCharge, gen_of_ne_nil ht]⟩

/-- Right `ChargeRenormHopf R`-comodule algebra structure on `OverPruningHopf R`. -/
instance instComoduleAlgebraCharge :
    TauCeti.ComoduleAlgebra R (ChargeRenormHopf R) (OverPruningHopf R) :=
  { coact := (coactCharge (R := R)).toLinearMap, coact_one := coactCharge.map_one,
    coact_mul := coactCharge.map_mul, coassoc := by exact pruning_coassoc pruningData hom_ext,
    lTensor_counit_comp_coact := by exact pruning_lTensor_counit pruningData hom_ext }

/-- Right `ChargeRenormHopf R`-comodule bialgebra structure on `OverPruningHopf R`. -/
instance instComoduleBialgebraCharge :
    Bialgebra.ComoduleBialgebra R (ChargeRenormHopf R) (OverPruningHopf R) :=
  { comul_coact := by exact pruning_comul_coact pruningData rfl hom_ext,
    counit_coact := by exact pruning_counit_coact pruningData rfl hom_ext }

@[simp] theorem coact_charge_gen (t : BinaryTree Unit) :
    TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) (gen (R := R) t) =
      ∑ n ∈ Finset.range (t.numNodes + 1), ∑ s ∈ treesOfNumNodesEq n,
        gen (R := R) s ⊗ₜ[R] ChargeRenormHopf.coactCoeff (R := R) s t := pruningData.hcoact t
end OverPruningHopf
namespace CommUnderPruningHopf
/-- Right `ChargeRenormHopf R`-comodule algebra coaction on `CommUnderPruningHopf R`. -/
def coactCharge : CommUnderPruningHopf R →ₐ[R] CommUnderPruningHopf R ⊗[R] ChargeRenormHopf R :=
  liftEquiv R fun t ↦ ∑ n ∈ Finset.range (t.1.numNodes + 1), ∑ s ∈ treesOfNumNodesEq n,
    gen (R := R) s ⊗ₜ[R] ChargeRenormHopf.coactCoeff (R := R) s t.1

private def pruningData : PruningData R (CommUnderPruningHopf R) :=
  ⟨underPruningSpec R, ι, gen, gen_coe, comul_gen, counit_gen, coactCharge,
    coact_gen_of_nonLeaf gen gen_nil coactCharge fun ht ↦ by simp [coactCharge, gen_of_ne_nil ht]⟩

/-- Right `ChargeRenormHopf R`-comodule algebra structure on `CommUnderPruningHopf R`. -/
instance instComoduleAlgebraCharge :
    TauCeti.ComoduleAlgebra R (ChargeRenormHopf R) (CommUnderPruningHopf R) :=
  { coact := (coactCharge (R := R)).toLinearMap, coact_one := coactCharge.map_one,
    coact_mul := coactCharge.map_mul, coassoc := by exact pruning_coassoc pruningData hom_ext,
    lTensor_counit_comp_coact := by exact pruning_lTensor_counit pruningData hom_ext }

/-- Right `ChargeRenormHopf R`-comodule bialgebra structure on `CommUnderPruningHopf R`. -/
instance instComoduleBialgebraCharge :
    Bialgebra.ComoduleBialgebra R (ChargeRenormHopf R) (CommUnderPruningHopf R) :=
  { comul_coact := by exact pruning_comul_coact pruningData rfl hom_ext,
    counit_coact := by exact pruning_counit_coact pruningData rfl hom_ext }

@[simp] theorem coact_charge_gen (t : BinaryTree Unit) :
    TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) (gen (R := R) t) =
      ∑ n ∈ Finset.range (t.numNodes + 1), ∑ s ∈ treesOfNumNodesEq n,
        gen (R := R) s ⊗ₜ[R] ChargeRenormHopf.coactCoeff (R := R) s t := pruningData.hcoact t
end CommUnderPruningHopf
namespace CommOverPruningHopf
/-- Right `ChargeRenormHopf R`-comodule algebra coaction on `CommOverPruningHopf R`. -/
def coactCharge : CommOverPruningHopf R →ₐ[R] CommOverPruningHopf R ⊗[R] ChargeRenormHopf R :=
  liftEquiv R fun t ↦ ∑ n ∈ Finset.range (t.1.numNodes + 1), ∑ s ∈ treesOfNumNodesEq n,
    gen (R := R) s ⊗ₜ[R] ChargeRenormHopf.coactCoeff (R := R) s t.1

private def pruningData : PruningData R (CommOverPruningHopf R) :=
  ⟨overPruningSpec R, ι, gen, gen_coe, comul_gen, counit_gen, coactCharge,
    coact_gen_of_nonLeaf gen gen_nil coactCharge fun ht ↦ by simp [coactCharge, gen_of_ne_nil ht]⟩

/-- Right `ChargeRenormHopf R`-comodule algebra structure on `CommOverPruningHopf R`. -/
instance instComoduleAlgebraCharge :
    TauCeti.ComoduleAlgebra R (ChargeRenormHopf R) (CommOverPruningHopf R) :=
  { coact := (coactCharge (R := R)).toLinearMap, coact_one := coactCharge.map_one,
    coact_mul := coactCharge.map_mul, coassoc := by exact pruning_coassoc pruningData hom_ext,
    lTensor_counit_comp_coact := by exact pruning_lTensor_counit pruningData hom_ext }

/-- Right `ChargeRenormHopf R`-comodule bialgebra structure on `CommOverPruningHopf R`. -/
instance instComoduleBialgebraCharge :
    Bialgebra.ComoduleBialgebra R (ChargeRenormHopf R) (CommOverPruningHopf R) :=
  { comul_coact := by exact pruning_comul_coact pruningData rfl hom_ext,
    counit_coact := by exact pruning_counit_coact pruningData rfl hom_ext }

@[simp] theorem coact_charge_gen (t : BinaryTree Unit) :
    TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) (gen (R := R) t) =
      ∑ n ∈ Finset.range (t.numNodes + 1), ∑ s ∈ treesOfNumNodesEq n,
        gen (R := R) s ⊗ₜ[R] ChargeRenormHopf.coactCoeff (R := R) s t := pruningData.hcoact t
end CommOverPruningHopf
private lemma coactCharge_nontrivial_of_lift {B : Type*} [Nontrivial R] [Semiring B]
    [Bialgebra R B] [Bialgebra.ComoduleBialgebra R (ChargeRenormHopf R) B]
    (gen : BinaryTree Unit → B) (hcoact : TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R)
      (gen (corolla △ .nil)) = ∑ n ∈ Finset.range ((corolla △ .nil).numNodes + 1),
      ∑ s ∈ treesOfNumNodesEq n, gen s ⊗ₜ[R] coactCoeff (R := R) s (corolla △ .nil))
    (f : B →ₐ[R] R) (hf_cor : f (gen corolla) = 1) (hf_self : f (gen (corolla △ .nil)) = 0)
    (hf_nil : f (gen .nil) = 1) (hf_right : f (gen (.nil △ corolla)) = 0) :
    ∃ b : B, TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) b ≠ b ⊗ₜ[R] 1 := by
  refine ⟨gen (corolla △ .nil), fun h ↦ ?_⟩
  let g : ChargeRenormHopf R →ₐ[R] R :=
    ChargeRenormHopf.liftEquiv R fun s ↦ if s = .nil then 1 else 0
  have h' := congrArg (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _) h
  rw [hcoact, map_sum] at h'
  have h2 : treesOfNumNodesEq 2 = {corolla △ .nil, .nil △ corolla} := by
    ext t; cases t with | nil => simp [corolla_def] | node u l r =>
      cases u; simp only [mem_treesOfNumNodesEq, Finset.mem_insert, Finset.mem_singleton, numNodes,
        BinaryTree.node.injEq, true_and]
      refine ⟨fun hn ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl⟩
      rcases (by omega : (l.numNodes = 1 ∧ r.numNodes = 0) ∨ (l.numNodes = 0 ∧ r.numNodes = 1))
        with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact Or.inl ⟨by simpa [treesOfNumNodesEq_one] using mem_treesOfNumNodesEq.mpr hl,
          numNodes_eq_zero_iff.mp hr⟩
      · exact Or.inr ⟨numNodes_eq_zero_iff.mp hl,
          by simpa [treesOfNumNodesEq_one] using mem_treesOfNumNodesEq.mpr hr⟩
  have hne : (corolla △ .nil : BinaryTree Unit) ≠ .nil △ corolla := by simp [corolla_def]
  have hcoeff : coactCoeff (R := R) corolla (corolla △ .nil) = ChargeRenormHopf.var .nil := by
    simp [coactCoeff]
  simp only [numNodes, numNodes_corolla, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    treesOfNumNodesEq_zero, treesOfNumNodesEq_one, h2, Finset.sum_singleton, Finset.sum_pair hne,
    map_add, Algebra.TensorProduct.lift_tmul, ChargeRenormHopf.coactCoeff_nil_left,
    ChargeRenormHopf.coactCoeff_self, hcoeff, map_one, mul_one, hf_cor, hf_self, hf_nil, hf_right,
    g, ChargeRenormHopf.liftEquiv_var] at h'; simp at h'

/-- Nontriviality witness for the right `ChargeRenormHopf R`-coaction on `UnderPruningHopf R`. -/
theorem UnderPruningHopf.coactCharge_nontrivial [Nontrivial R] : ∃ b : UnderPruningHopf R,
    TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) b ≠ b ⊗ₜ[R] 1 :=
  coactCharge_nontrivial_of_lift UnderPruningHopf.gen (UnderPruningHopf.coact_charge_gen _)
    (UnderPruningHopf.liftEquiv R fun s ↦ if s.1 = corolla then 1 else 0)
    (by simp [UnderPruningHopf.gen_of_ne_nil corolla_ne_nil]) (by simp [gen_of_ne_nil, corolla_def])
    (by simp) (by simp [gen_of_ne_nil, corolla_def])

/-- Nontriviality witness for the right `ChargeRenormHopf R`-coaction on `OverPruningHopf R`. -/
theorem OverPruningHopf.coactCharge_nontrivial [Nontrivial R] : ∃ b : OverPruningHopf R,
    TauCeti.Comodule.coact (R := R) (C := ChargeRenormHopf R) b ≠ b ⊗ₜ[R] 1 :=
  coactCharge_nontrivial_of_lift OverPruningHopf.gen (OverPruningHopf.coact_charge_gen _)
    (OverPruningHopf.liftEquiv R fun s ↦ if s.1 = corolla then 1 else 0)
    (by simp [OverPruningHopf.gen_of_ne_nil corolla_ne_nil]) (by simp [gen_of_ne_nil, corolla_def])
    (by simp) (by simp [gen_of_ne_nil, corolla_def])
end Coactions
end PruningComoduleBialgebra

/-! ### Molnar smash coproduct Hopf algebras and semidirect character convolution -/

/-- Molnar smash coproduct $\mathcal{H}^\alpha(R) \ltimes \mathcal{H}_\backslash(R)$. -/
abbrev UnderChargeSmashHopf (R : Type*) [CommSemiring R] : Type _ :=
  SmashCoproduct R (ChargeRenormHopf R) (UnderPruningHopf R)

/-- Molnar smash coproduct $\mathcal{H}^\alpha(R) \ltimes \mathcal{H}_/(R)$. -/
abbrev OverChargeSmashHopf (R : Type*) [CommSemiring R] : Type _ :=
  SmashCoproduct R (ChargeRenormHopf R) (OverPruningHopf R)
section SmashMaps
variable {R : Type*} [CommSemiring R]
/-- Split bialgebra inclusion $\mathcal{H}^\alpha(R) \hookrightarrow \mathcal{H}^\alpha \ltimes
\mathcal{H}_\backslash$. -/
def ChargeRenormHopf.includeIntoUnderSmash : ChargeRenormHopf R →ₐc[R] UnderChargeSmashHopf R :=
  SmashCoproduct.includeLeftBialgHom

/-- Split bialgebra inclusion $\mathcal{H}^\alpha(R) \hookrightarrow \mathcal{H}^\alpha \ltimes
\mathcal{H}_/$. -/
def ChargeRenormHopf.includeIntoOverSmash : ChargeRenormHopf R →ₐc[R] OverChargeSmashHopf R :=
  SmashCoproduct.includeLeftBialgHom

/-- Injectivity of `ChargeRenormHopf.includeIntoUnderSmash`. -/
theorem ChargeRenormHopf.includeIntoUnderSmash_injective :
    Function.Injective (ChargeRenormHopf.includeIntoUnderSmash (R := R)) :=
  SmashCoproduct.includeLeftBialgHom_injective

/-- Injectivity of `ChargeRenormHopf.includeIntoOverSmash`. -/
theorem ChargeRenormHopf.includeIntoOverSmash_injective :
    Function.Injective (ChargeRenormHopf.includeIntoOverSmash (R := R)) :=
  SmashCoproduct.includeLeftBialgHom_injective

@[simp] theorem ChargeRenormHopf.includeIntoUnderSmash_apply (h : ChargeRenormHopf R) :
    ChargeRenormHopf.includeIntoUnderSmash h = SmashCoproduct.smash R h (1 : UnderPruningHopf R) :=
  rfl

@[simp] theorem ChargeRenormHopf.includeIntoOverSmash_apply (h : ChargeRenormHopf R) :
    ChargeRenormHopf.includeIntoOverSmash h = SmashCoproduct.smash R h (1 : OverPruningHopf R) :=
  rfl
end SmashMaps
section SmashCharacters
open Bialgebra.SmashCoproduct (smash)
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
private lemma smash_convMul_gen_aux {B : Type*} [Semiring B] [Bialgebra R B]
    [Bialgebra.ComoduleBialgebra R (ChargeRenormHopf R) B] (gen : BinaryTree Unit → B)
    (decomp : BinaryTree Unit → List (BinaryTree Unit × BinaryTree Unit))
    (hconv : ∀ (φ ψ : WithConv (B →ₐ[R] A)) (t : BinaryTree Unit),
      (φ * ψ) (gen t) = ((decomp t).map fun p ↦ φ (gen p.1) * ψ (gen p.2)).sum)
    (htwist : ∀ (φB : B →ₐ[R] A) (ψH : ChargeRenormHopf R →ₐ[R] A) (t : BinaryTree Unit),
      SmashCoproduct.coactTwist (R := R) (H := ChargeRenormHopf R) (B := B) φB ψH (gen t) =
        TreeSeries.comp (fun s ↦ φB (gen s))
          (TreeSeries.alphaSeriesOf fun s ↦ ψH (ChargeRenormHopf.var s)) t)
    (φ ψ : WithConv (SmashCoproduct R (ChargeRenormHopf R) B →ₐ[R] A)) (t : BinaryTree Unit) :
    (φ * ψ) (smash R 1 (gen t)) = ((decomp t).map fun p ↦
      TreeSeries.comp (fun s ↦ φ (smash R 1 (gen s))) (TreeSeries.alphaSeriesOf fun s ↦
        ψ (smash R (ChargeRenormHopf.var s) 1)) p.1 * ψ (smash R 1 (gen p.2))).sum := by
  have h := AlgHom.congr_fun (SmashCoproduct.convMul_comp_includeRightAlgHom φ ψ) (gen t)
  rw [AlgHom.comp_apply, SmashCoproduct.includeRightAlgHom_apply] at h
  change (φ * ψ) (smash R 1 (gen t)) = _; rw [h, hconv]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  change SmashCoproduct.coactTwist (φ.ofConv.comp _) (ψ.ofConv.comp _) (gen p.1) * _ = _
  rw [htwist]; rfl

/-- Coaction-twisted character evaluation on `UnderPruningHopf R`. -/
theorem UnderPruningHopf.coactTwist_gen (φB : UnderPruningHopf R →ₐ[R] A)
    (ψH : ChargeRenormHopf R →ₐ[R] A) (t : BinaryTree Unit) :
    SmashCoproduct.coactTwist (R := R) (H := ChargeRenormHopf R) (B := UnderPruningHopf R)
        φB ψH (UnderPruningHopf.gen t) = TreeSeries.comp (fun s ↦ φB (UnderPruningHopf.gen s))
        (TreeSeries.alphaSeriesOf fun s ↦ ψH (ChargeRenormHopf.var s)) t := by
  simp [SmashCoproduct.coactTwist_apply, TreeSeries.comp_apply, ChargeRenormHopf.map_coactCoeff]

/-- Coaction-twisted character evaluation on `OverPruningHopf R`. -/
theorem OverPruningHopf.coactTwist_gen (φB : OverPruningHopf R →ₐ[R] A)
    (ψH : ChargeRenormHopf R →ₐ[R] A) (t : BinaryTree Unit) :
    SmashCoproduct.coactTwist (R := R) (H := ChargeRenormHopf R) (B := OverPruningHopf R)
        φB ψH (OverPruningHopf.gen t) = TreeSeries.comp (fun s ↦ φB (OverPruningHopf.gen s))
        (TreeSeries.alphaSeriesOf fun s ↦ ψH (ChargeRenormHopf.var s)) t := by
  simp [SmashCoproduct.coactTwist_apply, TreeSeries.comp_apply, ChargeRenormHopf.map_coactCoeff]

/-- Left-factor character convolution evaluation in `UnderChargeSmashHopf R`. -/
theorem UnderChargeSmashHopf.convMul_smash_var
    (φ ψ : WithConv (UnderChargeSmashHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    (φ * ψ) (smash R (ChargeRenormHopf.var t) 1) = ψ (smash R (ChargeRenormHopf.var t) 1) +
      TreeSeries.comp (fun s ↦ φ (smash R (ChargeRenormHopf.var s) 1))
        (TreeSeries.alphaSeriesOf fun s ↦ ψ (smash R (ChargeRenormHopf.var s) 1)) t := by
  simpa [ChargeRenormHopf.convMul_var] using AlgHom.congr_fun
    (SmashCoproduct.convMul_comp_includeLeftAlgHom φ ψ) (ChargeRenormHopf.var t)

/-- Semidirect character convolution on pruning generators in `UnderChargeSmashHopf R`. -/
theorem UnderChargeSmashHopf.convMul_smash_gen
    (φ ψ : WithConv (UnderChargeSmashHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    (φ * ψ) (smash R 1 (UnderPruningHopf.gen t)) = TreeSeries.underMul
      (TreeSeries.comp (fun s ↦ φ (smash R 1 (UnderPruningHopf.gen s)))
        (TreeSeries.alphaSeriesOf fun s ↦ ψ (smash R (ChargeRenormHopf.var s) 1)))
      (fun s ↦ ψ (smash R 1 (UnderPruningHopf.gen s))) t := by
  rw [TreeSeries.underMul_apply]; exact smash_convMul_gen_aux UnderPruningHopf.gen underDecomp
    (fun φ ψ t ↦ UnderPruningHopf.convMul_gen φ ψ t) UnderPruningHopf.coactTwist_gen φ ψ t

/-- Left-factor character convolution evaluation in `OverChargeSmashHopf R`. -/
theorem OverChargeSmashHopf.convMul_smash_var
    (φ ψ : WithConv (OverChargeSmashHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    (φ * ψ) (smash R (ChargeRenormHopf.var t) 1) = ψ (smash R (ChargeRenormHopf.var t) 1) +
      TreeSeries.comp (fun s ↦ φ (smash R (ChargeRenormHopf.var s) 1))
        (TreeSeries.alphaSeriesOf fun s ↦ ψ (smash R (ChargeRenormHopf.var s) 1)) t := by
  simpa [ChargeRenormHopf.convMul_var] using AlgHom.congr_fun
    (SmashCoproduct.convMul_comp_includeLeftAlgHom φ ψ) (ChargeRenormHopf.var t)

/-- Semidirect character convolution on pruning generators in `OverChargeSmashHopf R`. -/
theorem OverChargeSmashHopf.convMul_smash_gen
    (φ ψ : WithConv (OverChargeSmashHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    (φ * ψ) (smash R 1 (OverPruningHopf.gen t)) = TreeSeries.overMul
      (TreeSeries.comp (fun s ↦ φ (smash R 1 (OverPruningHopf.gen s)))
        (TreeSeries.alphaSeriesOf fun s ↦ ψ (smash R (ChargeRenormHopf.var s) 1)))
      (fun s ↦ ψ (smash R 1 (OverPruningHopf.gen s))) t := by
  rw [TreeSeries.overMul_apply]; exact smash_convMul_gen_aux OverPruningHopf.gen overDecomp
    (fun φ ψ t ↦ OverPruningHopf.convMul_gen φ ψ t) OverPruningHopf.coactTwist_gen φ ψ t
end SmashCharacters
section SmashCharactersRing
open Bialgebra.SmashCoproduct (smash)
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
/-- Ring-level semidirect character convolution in `UnderChargeSmashHopf R` via `alphaMap`. -/
theorem UnderChargeSmashHopf.convMul_smash_gen_alphaMap
    (φ ψ : WithConv (UnderChargeSmashHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    (φ * ψ) (smash R 1 (UnderPruningHopf.gen t)) = TreeSeries.underMul
      (TreeSeries.comp (fun s ↦ φ (smash R 1 (UnderPruningHopf.gen s)))
        (TreeSeries.alphaMap fun s ↦ ψ (smash R (ChargeRenormHopf.var s) 1)).val)
      (fun s ↦ ψ (smash R 1 (UnderPruningHopf.gen s))) t := by
  rw [UnderChargeSmashHopf.convMul_smash_gen, TreeSeries.alphaSeriesOf_eq_alphaMap]

/-- Ring-level semidirect character convolution in `OverChargeSmashHopf R` via `alphaMap`. -/
theorem OverChargeSmashHopf.convMul_smash_gen_alphaMap
    (φ ψ : WithConv (OverChargeSmashHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    (φ * ψ) (smash R 1 (OverPruningHopf.gen t)) = TreeSeries.overMul
      (TreeSeries.comp (fun s ↦ φ (smash R 1 (OverPruningHopf.gen s)))
        (TreeSeries.alphaMap fun s ↦ ψ (smash R (ChargeRenormHopf.var s) 1)).val)
      (fun s ↦ ψ (smash R 1 (OverPruningHopf.gen s))) t := by
  rw [OverChargeSmashHopf.convMul_smash_gen, TreeSeries.alphaSeriesOf_eq_alphaMap]
end SmashCharactersRing

end BinaryTree
