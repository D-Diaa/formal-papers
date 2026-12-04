/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.InvolutionLattice
public import PaperLib.Order.Lattice.ProductBilattice
public import PaperLib.Order.Lattice.OrthomodularPoset.Basic
public import PaperLib.Order.Lattice.OrthomodularPoset.Saturated

/-!
# Cones, Pseudo-Kleene Posets, and Full Twist Products

This module develops the general order-theoretic theory of lower and upper cones, strong subset
comparisons, order-reversing involutions, pseudo-Kleene posets, distributive posets, Kleene posets,
lattice bridges to pseudo-Kleene algebras and Kleene lattices, and cone factorizations on the full
twist product `ProductBilattice Q Q` in `PaperLib.Order.Lattice`, under standard Lean axioms.

## Main definitions

* `PaperLib.Order.Lattice.IsOrderReversingInvolution`: predicate for order-reversing involutions on
  a preordered set, with self-duality isomorphism
  `PaperLib.Order.Lattice.IsOrderReversingInvolution.orderIsoDual`.
* `PaperLib.Order.Lattice.PseudoKleenePoset`: partially ordered sets equipped with an antitone
  involution $x \mapsto x'$ satisfying the poset normality law $L(x, x') \le U(y, y')$, together
  with `PaperLib.Order.Lattice.PseudoKleenePoset.selfDualOrderIso`.
* `PaperLib.Order.Lattice.KleenePoset`: distributive pseudo-Kleene posets.
* `PaperLib.Order.Lattice.FullTwistPoset`, `PaperLib.Order.Lattice.twistSwap`: the full twist
  product `ProductBilattice Q Q` of a poset $(Q, \le)$ and its coordinate-swap involution
  $(x, y)' = (y, x)$.

## Main results

* `PaperLib.Order.Lattice.mem_lowerBounds_iff_setStrongLe_singleton`,
  `PaperLib.Order.Lattice.mem_upperBounds_iff_setStrongLe_singleton`,
  `PaperLib.Order.Lattice.setStrongLe_iff_subset_lowerBounds`,
  `PaperLib.Order.Lattice.setStrongLe_iff_subset_upperBounds`,
  `PaperLib.Order.Lattice.mem_lowerBounds_pair_iff`,
  `PaperLib.Order.Lattice.mem_upperBounds_pair_iff`,
  `PaperLib.Order.Lattice.setStrongLe_lowerBounds_upperBounds_iff`,
  `PaperLib.Order.Lattice.setStrongLe_singleton_mid_iff`,
  `PaperLib.Order.Lattice.mem_maximalElements_lowerBounds_pair_iff`: lower/upper cone, strong
  subset comparison, maximal lower-cone, and sandwich ($L(x, y) \le a \le U(x, y)$)
  characterizations.
* `PaperLib.Order.Lattice.isDistributivePoset_iff_ul_distributive`,
  `PaperLib.Order.Lattice.lu_distributive_iff_ul_distributive`: equivalence of the two
  distributive LU/UL cone identities $L(U(x, y) \cup \{z\}) = L(U(L(x, z) \cup L(y, z)))$ and
  $U(L(x, y) \cup \{z\}) = U(L(U(x, z) \cup U(y, z)))$ via `Order.IsDistributivePoset`.
* `PaperLib.Order.Lattice.normality_poset_iff_lattice`,
  `PaperLib.Order.Lattice.normality_poset_iff_isKleeneRegular`,
  `PaperLib.Order.Lattice.PseudoKleenePoset.ofPseudoKleeneAlgebra`,
  `PaperLib.Order.Lattice.PseudoKleenePoset.toPseudoKleeneAlgebra`,
  `PaperLib.Order.Lattice.KleenePoset.ofKleeneLattice`,
  `PaperLib.Order.Lattice.KleenePoset.toKleeneLattice`: lattice bridges connecting Kalman's lattice
  normality $x \wedge x' \le y \vee y'$ with poset normality, plus separating models
  (`PaperLib.Order.Lattice.kleeneThreeChain_kleenePoset_not_booleanAlgebra`,
  `PaperLib.Order.Lattice.not_isDistributivePoset_hexagonOrtholattice`, and
  `PaperLib.Order.Lattice.exists_pseudoKleenePoset_not_kleenePoset`).
* `PaperLib.Order.Lattice.mem_lowerBounds_pair_fullTwist_iff`,
  `PaperLib.Order.Lattice.equivProd_image_lowerBounds_pair`,
  `PaperLib.Order.Lattice.mem_upperBounds_pair_fullTwist_iff`,
  `PaperLib.Order.Lattice.equivProd_image_upperBounds_pair`: the cone factorizations
  $L((x, y), (z, v)) = L(x, z) \times U(y, v)$ and $U((x, y), (z, v)) = U(x, z) \times L(y, v)$.
* `PaperLib.Order.Lattice.not_normality_fullTwist_of_lt`,
  `PaperLib.Order.Lattice.not_normality_fullTwist_bool`,
  `PaperLib.Order.Lattice.not_forall_normality_fullTwist_bool`: failure of pseudo-Kleene normality
  on the unrestricted full twist product whenever $Q$ has a strict comparison $a < b$.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, xii+298, Ch. 1--2 & Ch. 11, doi:10.1017/cbo9780511809088,
  ISBN 0-521-78451-4, MR1902334.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, xxx+614, Ch. I,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.

## Tags

pseudo-Kleene poset, Kleene poset, order-reversing involution, distributive poset, twist product,
strong subset order
-/

public section

namespace PaperLib.Order.Lattice

open _root_.Order (maximalElements mem_maximalElements_iff)
open PaperLib.Order

/-! ### Lower and upper cones, strong subset order, and maximal lower bounds -/

section ConesAndSubsetOrder

section LE

variable {P : Type*} [LE P]

/-- Membership in the lower cone $L(A)$ (`lowerBounds A`) is equivalent to the strong subset
inequality $\{x\} \le A$. -/
lemma mem_lowerBounds_iff_setStrongLe_singleton {A : Set P} {x : P} :
    x ∈ lowerBounds A ↔ SetStrongLe {x} A :=
  setStrongLe_singleton_left.symm

/-- Membership in the upper cone $U(A)$ (`upperBounds A`) is equivalent to the strong subset
inequality $A \le \{x\}$. -/
lemma mem_upperBounds_iff_setStrongLe_singleton {A : Set P} {x : P} :
    x ∈ upperBounds A ↔ SetStrongLe A {x} :=
  setStrongLe_singleton_right.symm

/-- Strong subset comparison $A \le B$ holds if and only if $A \subseteq L(B)$. -/
lemma setStrongLe_iff_subset_lowerBounds {A B : Set P} :
    SetStrongLe A B ↔ A ⊆ lowerBounds B :=
  Iff.rfl

/-- Strong subset comparison $A \le B$ holds if and only if $B \subseteq U(A)$. -/
lemma setStrongLe_iff_subset_upperBounds {A B : Set P} :
    SetStrongLe A B ↔ B ⊆ upperBounds A :=
  ⟨fun h _ hb _ ha ↦ h ha hb, fun h _ ha _ hb ↦ h hb ha⟩

/-- Every subset $A$ precedes its upper cone $U(A)$ in the strong subset order. -/
lemma setStrongLe_self_upperBounds (A : Set P) : SetStrongLe A (upperBounds A) :=
  fun _ ha _ hb ↦ hb ha

/-- The lower cone $L(A)$ precedes $A$ in the strong subset order. -/
lemma setStrongLe_lowerBounds_self (A : Set P) : SetStrongLe (lowerBounds A) A :=
  fun _ ha _ hb ↦ ha hb

/-- Elementwise characterization of the binary lower cone
$L(a, b) = \mathrm{lowerBounds}\,\{a, b\}$. -/
lemma mem_lowerBounds_pair_iff {a b x : P} :
    x ∈ lowerBounds {a, b} ↔ x ≤ a ∧ x ≤ b := by
  simp only [lowerBounds, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]

/-- Elementwise characterization of the binary upper cone
$U(a, b) = \mathrm{upperBounds}\,\{a, b\}$. -/
lemma mem_upperBounds_pair_iff {a b x : P} :
    x ∈ upperBounds {a, b} ↔ a ≤ x ∧ b ≤ x := by
  simp only [upperBounds, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]

/-- Strong subset bound $\{a, b\} \le \{c\}$ unpacks to $a \le c \land b \le c$. -/
@[grind =]
lemma setStrongLe_pair_left_iff {a b c : P} :
    SetStrongLe {a, b} {c} ↔ a ≤ c ∧ b ≤ c := by
  rw [setStrongLe_singleton_right, mem_upperBounds_pair_iff]

/-- Strong subset bound $\{a\} \le \{b, c\}$ unpacks to $a \le b \land a \le c$. -/
@[grind =]
lemma setStrongLe_pair_right_iff {a b c : P} :
    SetStrongLe {a} {b, c} ↔ a ≤ b ∧ a ≤ c := by
  rw [setStrongLe_singleton_left, mem_lowerBounds_pair_iff]

/-- Elementwise characterization of the cone inequality $L(a, b) \le U(c, d)$. -/
lemma setStrongLe_lowerBounds_upperBounds_iff {a b c d : P} :
    SetStrongLe (lowerBounds {a, b}) (upperBounds {c, d}) ↔
      ∀ u v : P, u ≤ a → u ≤ b → c ≤ v → d ≤ v → u ≤ v := by
  refine ⟨fun h u v hua hub hcv hdv ↦
      h (mem_lowerBounds_pair_iff.mpr ⟨hua, hub⟩) (mem_upperBounds_pair_iff.mpr ⟨hcv, hdv⟩),
    fun h u hu v hv ↦ ?_⟩
  obtain ⟨hua, hub⟩ := mem_lowerBounds_pair_iff.mp hu
  obtain ⟨hcv, hdv⟩ := mem_upperBounds_pair_iff.mp hv
  exact h u v hua hub hcv hdv

/-- Characterization of the cone sandwich $L(x, y) \le \{a\} \land \{a\} \le U(x, y)$ (`L(x, y) ≤ a`
and `a ≤ U(x, y)`) via elementwise lower and upper bounds of $\{x, y\}$. -/
lemma setStrongLe_singleton_mid_iff {x y a : P} :
    SetStrongLe (lowerBounds {x, y}) {a} ∧ SetStrongLe {a} (upperBounds {x, y}) ↔
      (∀ u, u ≤ x → u ≤ y → u ≤ a) ∧ (∀ v, x ≤ v → y ≤ v → a ≤ v) := by
  rw [setStrongLe_singleton_right, setStrongLe_singleton_left]
  refine and_congr ?_ ?_
  · simp only [upperBounds, Set.mem_ofPred_eq, mem_lowerBounds_pair_iff, and_imp]
  · simp only [lowerBounds, Set.mem_ofPred_eq, mem_upperBounds_pair_iff, and_imp]

/-- Equivalent cone-membership form of $L(x, y) \le \{a\} \land \{a\} \le U(x, y)$:
$a \in U(L(x, y)) \cap L(U(x, y))$. -/
lemma setStrongLe_singleton_mid_iff_mem_bounds {x y a : P} :
    SetStrongLe (lowerBounds {x, y}) {a} ∧ SetStrongLe {a} (upperBounds {x, y}) ↔
      a ∈ upperBounds (lowerBounds {x, y}) ∧ a ∈ lowerBounds (upperBounds {x, y}) := by
  rw [setStrongLe_singleton_right, setStrongLe_singleton_left]

end LE

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- Every maximal element of the lower cone $L(A)$ belongs to $L(A)$. -/
lemma maximalElements_lowerBounds_subset (A : Set P) :
    maximalElements (lowerBounds A) ⊆ lowerBounds A :=
  maximalElements_subset (lowerBounds A)

/-- Membership in $\max L(a, b)$ (`Order.maximalElements (lowerBounds {a, b})`) unpacked in terms
of binary lower bounds. -/
lemma mem_maximalElements_lowerBounds_pair_iff {a b m : P} :
    m ∈ maximalElements (lowerBounds {a, b}) ↔
      (m ≤ a ∧ m ≤ b) ∧ ∀ q : P, q ≤ a → q ≤ b → m ≤ q → q = m := by
  simp only [mem_maximalElements_iff, mem_lowerBounds_pair_iff, and_imp]

end PartialOrder

end ConesAndSubsetOrder

/-! ### Order-reversing involutions, pseudo-Kleene posets, and Kleene posets -/

section OrderReversingInvolution

variable {P : Type*} [Preorder P]

/-- A unary operation `inv : P → P` on a preordered set is an *order-reversing involution* if it
is antitone ($x \le y \implies y' \le x'$) and involutive ($x'' = x$). -/
@[expose] def IsOrderReversingInvolution (inv : P → P) : Prop :=
  Antitone inv ∧ Function.Involutive inv

/-- Definitional unfolding of `IsOrderReversingInvolution`. -/
lemma isOrderReversingInvolution_def (inv : P → P) :
    IsOrderReversingInvolution inv = (Antitone inv ∧ Function.Involutive inv) :=
  rfl

/-- Logical characterization of `IsOrderReversingInvolution`. -/
@[grind =]
lemma isOrderReversingInvolution_iff {inv : P → P} :
    IsOrderReversingInvolution inv ↔ Antitone inv ∧ Function.Involutive inv :=
  Iff.rfl

/-- Elementwise characterization of `IsOrderReversingInvolution`. -/
lemma isOrderReversingInvolution_iff_forall {inv : P → P} :
    IsOrderReversingInvolution inv ↔
      (∀ ⦃x y : P⦄, x ≤ y → inv y ≤ inv x) ∧ ∀ x : P, inv (inv x) = x :=
  Iff.rfl

namespace IsOrderReversingInvolution

variable {inv : P → P}

/-- An order-reversing involution is antitone (`Antitone`). -/
lemma antitone (h : IsOrderReversingInvolution inv) : Antitone inv := h.1

/-- An order-reversing involution is involutive (`Function.Involutive`). -/
lemma involutive (h : IsOrderReversingInvolution inv) : Function.Involutive inv := h.2

/-- Double application of an order-reversing involution is the identity: $(x')' = x$. -/
lemma inv_inv (h : IsOrderReversingInvolution inv) (x : P) : inv (inv x) = x := h.2 x

/-- Every order-reversing involution is bijective. -/
lemma bijective (h : IsOrderReversingInvolution inv) : Function.Bijective inv :=
  h.2.bijective

/-- Every order-reversing involution is injective. -/
lemma injective (h : IsOrderReversingInvolution inv) : Function.Injective inv :=
  h.2.injective

/-- Every order-reversing involution is surjective. -/
lemma surjective (h : IsOrderReversingInvolution inv) : Function.Surjective inv :=
  h.2.surjective

/-- Order-reversal equivalence $x' \le y' \iff y \le x$ for an order-reversing involution. -/
lemma inv_le_inv_iff (h : IsOrderReversingInvolution inv) {x y : P} :
    inv x ≤ inv y ↔ y ≤ x :=
  ⟨fun hle ↦ by simpa only [h.inv_inv] using h.antitone hle, fun hle ↦ h.antitone hle⟩

/-- Adjoint-style symmetry $x \le y' \iff y \le x'$ for an order-reversing involution. -/
lemma le_inv_iff_inv_le (h : IsOrderReversingInvolution inv) {x y : P} :
    x ≤ inv y ↔ y ≤ inv x :=
  ⟨fun hle ↦ by simpa only [h.inv_inv] using h.antitone hle,
    fun hle ↦ by simpa only [h.inv_inv] using h.antitone hle⟩

/-- Dual adjoint-style symmetry $x' \le y \iff y' \le x$ for an order-reversing involution. -/
lemma inv_le_iff_le_inv (h : IsOrderReversingInvolution inv) {x y : P} :
    inv x ≤ y ↔ inv y ≤ x :=
  ⟨fun hle ↦ by simpa only [h.inv_inv] using h.antitone hle,
    fun hle ↦ by simpa only [h.inv_inv] using h.antitone hle⟩

/-- An order-reversing involution induces a canonical order isomorphism
$P \simeq_o P^{\mathrm{op}}$. -/
@[expose] def orderIsoDual (h : IsOrderReversingInvolution inv) : P ≃o Pᵒᵈ where
  toFun x := OrderDual.toDual (inv x)
  invFun x := inv (OrderDual.ofDual x)
  left_inv x := h.inv_inv x
  right_inv x := congrArg OrderDual.toDual (h.inv_inv (OrderDual.ofDual x))
  map_rel_iff' := h.inv_le_inv_iff

/-- Evaluation of `IsOrderReversingInvolution.orderIsoDual`. -/
@[simp, grind =]
lemma orderIsoDual_apply (h : IsOrderReversingInvolution inv) (x : P) :
    h.orderIsoDual x = OrderDual.toDual (inv x) :=
  rfl

/-- Evaluation of the inverse of `IsOrderReversingInvolution.orderIsoDual`. -/
@[simp, grind =]
lemma orderIsoDual_symm_apply (h : IsOrderReversingInvolution inv) (x : Pᵒᵈ) :
    h.orderIsoDual.symm x = inv (OrderDual.ofDual x) :=
  rfl

end IsOrderReversingInvolution

end OrderReversingInvolution

section PseudoKleeneAndKleenePosets

/-- A *pseudo-Kleene poset* is a partially ordered set $(P, \le)$ equipped with an antitone
involution $x \mapsto x'$ satisfying the normality condition $L(x, x') \le U(y, y')$ for all
$x, y \in P$. -/
class PseudoKleenePoset (P : Type*) extends PartialOrder P where
  /-- The unary antitone involution $x \mapsto x'$ of a pseudo-Kleene poset. -/
  inv : P → P
  /-- Antitonicity of the involution: $x \le y \implies y' \le x'$. -/
  antitone_inv : Antitone inv
  /-- Involution law: $(x')' = x$ for all $x \in P$. -/
  inv_inv : ∀ x : P, inv (inv x) = x
  /-- Poset normality law: $L(x, x') \le U(y, y')$ for all $x, y \in P$. -/
  normality : ∀ x y : P, SetStrongLe (lowerBounds {x, inv x}) (upperBounds {y, inv y})

attribute [simp, grind =] PseudoKleenePoset.inv_inv

namespace PseudoKleenePoset

variable {P : Type*} [PseudoKleenePoset P]

/-- The involution of a pseudo-Kleene poset is involutive (`Function.Involutive`). -/
lemma involutive_inv : Function.Involutive (inv : P → P) :=
  inv_inv

/-- The involution of a pseudo-Kleene poset is an order-reversing involution. -/
lemma isOrderReversingInvolution_inv : IsOrderReversingInvolution (inv : P → P) :=
  ⟨antitone_inv, inv_inv⟩

/-- The involution of a pseudo-Kleene poset is bijective. -/
lemma bijective_inv : Function.Bijective (inv : P → P) :=
  involutive_inv.bijective

/-- Injectivity of the involution on a pseudo-Kleene poset: $x' = y' \iff x = y$. -/
@[simp, grind =]
lemma inv_inj {x y : P} : inv x = inv y ↔ x = y :=
  involutive_inv.injective.eq_iff

/-- Order-reversing equivalence $x' \le y' \iff y \le x$ in a pseudo-Kleene poset. -/
@[simp, grind =]
lemma inv_le_inv_iff {x y : P} : inv x ≤ inv y ↔ y ≤ x :=
  isOrderReversingInvolution_inv.inv_le_inv_iff

/-- Symmetry $x \le y' \iff y \le x'$ in a pseudo-Kleene poset. -/
lemma le_inv_iff_inv_le {x y : P} : x ≤ inv y ↔ y ≤ inv x :=
  isOrderReversingInvolution_inv.le_inv_iff_inv_le

/-- Dual symmetry $x' \le y \iff y' \le x$ in a pseudo-Kleene poset. -/
lemma inv_le_iff_le_inv {x y : P} : inv x ≤ y ↔ inv y ≤ x :=
  isOrderReversingInvolution_inv.inv_le_iff_le_inv

/-- Elementwise form of pseudo-Kleene normality: any $u \in L(x, x')$ lies below any
$v \in U(y, y')$. -/
lemma le_of_mem_lowerBounds_of_mem_upperBounds {x y u v : P}
    (hu : u ∈ lowerBounds {x, inv x}) (hv : v ∈ upperBounds {y, inv y}) :
    u ≤ v :=
  normality x y hu hv

/-- Pointwise inequality form of pseudo-Kleene normality: if $u \le x$, $u \le x'$, $y \le v$, and
$y' \le v$, then $u \le v$. -/
lemma le_of_le_of_le_inv_of_le_of_inv_le {x y u v : P}
    (hux : u ≤ x) (hux' : u ≤ inv x) (hyv : y ≤ v) (hy'v : inv y ≤ v) :
    u ≤ v :=
  le_of_mem_lowerBounds_of_mem_upperBounds
    (mem_lowerBounds_pair_iff.mpr ⟨hux, hux'⟩)
    (mem_upperBounds_pair_iff.mpr ⟨hyv, hy'v⟩)

variable (P) in
/-- Every pseudo-Kleene poset is self-dual via $x \mapsto x'$. -/
@[expose] def selfDualOrderIso : P ≃o Pᵒᵈ where
  toFun x := OrderDual.toDual (inv x)
  invFun x := inv (OrderDual.ofDual x)
  left_inv x := inv_inv x
  right_inv x := congrArg OrderDual.toDual (inv_inv (OrderDual.ofDual x))
  map_rel_iff' := inv_le_inv_iff

/-- Evaluation of `PseudoKleenePoset.selfDualOrderIso`. -/
@[simp, grind =]
lemma selfDualOrderIso_apply (x : P) :
    selfDualOrderIso P x = OrderDual.toDual (inv x) :=
  rfl

/-- Evaluation of the inverse of `PseudoKleenePoset.selfDualOrderIso`. -/
@[simp, grind =]
lemma selfDualOrderIso_symm_apply (x : Pᵒᵈ) :
    (selfDualOrderIso P).symm x = inv (OrderDual.ofDual x) :=
  rfl

/-- Definitional unfolding of `PseudoKleenePoset.selfDualOrderIso`. -/
lemma selfDualOrderIso_def :
    selfDualOrderIso P =
      ⟨⟨fun x ↦ OrderDual.toDual (inv x), fun x ↦ inv (OrderDual.ofDual x),
        fun x ↦ inv_inv x, fun x ↦ congrArg OrderDual.toDual (inv_inv (OrderDual.ofDual x))⟩,
        inv_le_inv_iff⟩ :=
  rfl

/-- In a bounded pseudo-Kleene poset, the involution maps $\bot$ to $\top$. -/
@[simp, grind =]
lemma inv_bot [BoundedOrder P] : inv (⊥ : P) = ⊤ :=
  eq_top_iff.mpr (le_inv_iff_inv_le.mpr bot_le)

/-- In a bounded pseudo-Kleene poset, the involution maps $\top$ to $\bot$. -/
@[simp, grind =]
lemma inv_top [BoundedOrder P] : inv (⊤ : P) = ⊥ :=
  eq_bot_iff.mpr (inv_le_iff_le_inv.mpr le_top)

end PseudoKleenePoset

/-- Characterization of `Order.IsDistributivePoset` by the upper-lower distributive identity
$U(L(x, y) \cup \{z\}) = U(L(U(x, z) \cup U(y, z)))$. -/
theorem isDistributivePoset_iff_ul_distributive {P : Type*} [PartialOrder P] :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        upperBounds (lowerBounds {x, y} ∪ {z}) =
          upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})) := by
  rw [isDistributivePoset_iff_upperBounds]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · simpa only [Set.union_comm ({z} : Set P), Set.pair_comm z x, Set.pair_comm z y] using h z x y
  · simpa only [Set.union_comm (lowerBounds {y, z}), Set.pair_comm y x, Set.pair_comm z x] using
      h y z x

/-- Equivalence of the two LU-identities defining distributive posets:
$L(U(x, y) \cup \{z\}) = L(U(L(x, z) \cup L(y, z)))$ holds for all $x, y, z \in P$ if and only if
$U(L(x, y) \cup \{z\}) = U(L(U(x, z) \cup U(y, z)))$ holds for all $x, y, z \in P$. -/
theorem lu_distributive_iff_ul_distributive {P : Type*} [PartialOrder P] :
    (∀ x y z : P,
      lowerBounds (upperBounds {x, y} ∪ {z}) =
        lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}))) ↔
      (∀ x y z : P,
        upperBounds (lowerBounds {x, y} ∪ {z}) =
          upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z}))) := by
  rw [← isDistributivePoset_iff, isDistributivePoset_iff_ul_distributive]

/-- A *Kleene poset* is a distributive pseudo-Kleene poset. -/
class KleenePoset (P : Type*) extends PseudoKleenePoset P, IsDistributivePoset P

/-! ### Bridges to pseudo-Kleene algebras, Kleene lattices, and separating models -/

/-- On any lattice $L$ with a unary operation `inv : L → L`, the poset normality condition
$L(x, x') \le U(y, y')$ is equivalent to Kalman's lattice normality identity
$x \wedge x' \le y \vee y'$. -/
theorem normality_poset_iff_lattice {L : Type*} [Lattice L] (inv : L → L) :
    (∀ x y : L, SetStrongLe (lowerBounds {x, inv x}) (upperBounds {y, inv y})) ↔
      ∀ x y : L, x ⊓ inv x ≤ y ⊔ inv y := by
  refine ⟨fun h x y ↦ h x y (mem_lowerBounds_pair_iff.mpr ⟨inf_le_left, inf_le_right⟩)
      (mem_upperBounds_pair_iff.mpr ⟨le_sup_left, le_sup_right⟩),
    fun h x y u hu v hv ↦ ?_⟩
  obtain ⟨hux, hux'⟩ := mem_lowerBounds_pair_iff.mp hu
  obtain ⟨hyv, hy'v⟩ := mem_upperBounds_pair_iff.mp hv
  exact (le_inf hux hux').trans ((h x y).trans (sup_le hyv hy'v))

/-- On an `InvolutionLattice`, poset normality $L(x, x') \le U(y, y')$ is equivalent to Kleene
regularity (`InvolutionLattice.IsKleeneRegular`). -/
theorem normality_poset_iff_isKleeneRegular {L : Type*} [InvolutionLattice L] :
    (∀ x y : L,
      SetStrongLe (lowerBounds {x, InvolutionLattice.inv x})
        (upperBounds {y, InvolutionLattice.inv y})) ↔
      InvolutionLattice.IsKleeneRegular L :=
  normality_poset_iff_lattice InvolutionLattice.inv

/-- Every `PseudoKleeneAlgebra` is canonically a `PseudoKleenePoset` with the same underlying
partial order and involution. -/
instance (priority := 100) PseudoKleenePoset.ofPseudoKleeneAlgebra {L : Type*}
    [PseudoKleeneAlgebra L] : PseudoKleenePoset L where
  inv := InvolutionLattice.inv
  antitone_inv := InvolutionLattice.antitone_inv
  inv_inv := InvolutionLattice.inv_inv
  normality := (normality_poset_iff_lattice InvolutionLattice.inv).mpr
    PseudoKleeneAlgebra.kleene_cond

/-- On a `PseudoKleeneAlgebra`, `PseudoKleenePoset.inv` agrees definitionally with
`InvolutionLattice.inv`. -/
@[simp, grind =]
lemma PseudoKleenePoset.inv_ofPseudoKleeneAlgebra {L : Type*} [PseudoKleeneAlgebra L] (x : L) :
    PseudoKleenePoset.inv x = InvolutionLattice.inv x :=
  rfl

/-- Construct a `PseudoKleeneAlgebra` from a bounded lattice equipped with a `PseudoKleenePoset`
structure sharing the same `PartialOrder`. -/
@[expose, instance_reducible]
def PseudoKleenePoset.toPseudoKleeneAlgebra {L : Type*} [instL : Lattice L] [BoundedOrder L]
    (hP : PseudoKleenePoset L)
    (hOrder : instL.toPartialOrder = hP.toPartialOrder := by rfl) :
    PseudoKleeneAlgebra L where
  inv := hP.inv
  inv_antitone {_ _} hab := by
    have hle : hP.toLE = instL.toLE :=
      congrArg (fun po : PartialOrder L ↦ po.toPreorder.toLE) hOrder.symm
    have hanti : ∀ ⦃x y : L⦄, @LE.le L hP.toLE x y → @LE.le L hP.toLE (hP.inv y) (hP.inv x) :=
      hP.antitone_inv
    rw [hle] at hanti
    exact hanti hab
  inv_inv := hP.inv_inv
  kleene_cond a b := by
    have hle : hP.toLE = instL.toLE :=
      congrArg (fun po : PartialOrder L ↦ po.toPreorder.toLE) hOrder.symm
    have hnorm : ∀ x y : L, @SetStrongLe L hP.toLE
        (@lowerBounds L hP.toLE {x, hP.inv x})
        (@upperBounds L hP.toLE {y, hP.inv y}) := hP.normality
    rw [hle] at hnorm
    exact (normality_poset_iff_lattice hP.inv).mp hnorm a b

/-- Every `KleeneLattice` is canonically a `KleenePoset`, extending
`PseudoKleenePoset.ofPseudoKleeneAlgebra` without typeclass diamonds. -/
instance (priority := 100) KleenePoset.ofKleeneLattice {L : Type*} [KleeneLattice L] :
    KleenePoset L where
  toPseudoKleenePoset := PseudoKleenePoset.ofPseudoKleeneAlgebra (L := L)
  __ := instIsDistributivePosetOfDistribLattice

/-- Construct a `KleeneLattice` from a bounded lattice equipped with a `KleenePoset` structure
sharing the same `PartialOrder` (lattice distributivity follows automatically from poset
distributivity). -/
@[expose, instance_reducible]
def KleenePoset.toKleeneLattice {L : Type*} [instL : Lattice L] [BoundedOrder L]
    (hK : KleenePoset L)
    (hOrder : instL.toPartialOrder = hK.toPartialOrder := by rfl) :
    KleeneLattice L :=
  let distPoset : @IsDistributivePoset L instL.toPartialOrder :=
    hOrder.symm ▸ hK.toIsDistributivePoset
  let distLat : DistribLattice L :=
    DistribLattice.ofInfSupLe fun x y z ↦ by
      rw [inf_comm x (y ⊔ z), inf_comm x y, inf_comm x z]
      exact (@isDistributivePoset_iff_inf_sup_le L instL).mp distPoset y z x
  { __ := hK.toPseudoKleenePoset.toPseudoKleeneAlgebra hOrder
    __ := distLat }

/-- The three-element Kleene chain `KleeneThreeChain` ($\{0 < m < 1\}$ with $m' = m$) is a
nontrivial `KleenePoset` that admits no Boolean algebra structure. -/
theorem kleeneThreeChain_kleenePoset_not_booleanAlgebra :
    Nonempty (KleenePoset KleeneThreeChain) ∧ Nontrivial KleeneThreeChain ∧
      IsEmpty (BooleanAlgebra KleeneThreeChain) :=
  ⟨⟨inferInstance⟩, inferInstance, KleeneThreeChain.isEmpty_booleanAlgebra⟩

/-- The six-element hexagon ortholattice `HexagonOrtholattice` ($O_6$) is a `PseudoKleenePoset`
whose underlying poset is not distributive (`¬ Order.IsDistributivePoset HexagonOrtholattice`),
confirming that a pseudo-Kleene poset need not be a Kleene poset. -/
theorem not_isDistributivePoset_hexagonOrtholattice :
    ¬ IsDistributivePoset HexagonOrtholattice := by
  rw [isDistributivePoset_iff_inf_sup_le]
  intro h
  have hbad := h .a .invB .b
  revert hbad
  decide

/-- Separating witness between `PseudoKleenePoset` and `KleenePoset` on `HexagonOrtholattice`. -/
theorem exists_pseudoKleenePoset_not_kleenePoset :
    ∃ (P : Type) (_ : Nontrivial P) (_ : PseudoKleenePoset P),
      ¬ IsDistributivePoset P :=
  ⟨HexagonOrtholattice, inferInstance, inferInstance,
    not_isDistributivePoset_hexagonOrtholattice⟩

end PseudoKleeneAndKleenePosets

/-! ### Full twist product and cone factorization -/

section FullTwistProduct

/-- The *full twist product* $(Q^2, \le)$ of a type $Q$, realized as the homogeneous twisted
product `ProductBilattice Q Q` where $(x, y) \le (z, v) \iff x \le z \land v \le y$. -/
abbrev FullTwistPoset (Q : Type*) : Type _ := ProductBilattice Q Q

/-- Coordinate-swap involution $(x, y)' = (y, x)$ on the full twist product
`ProductBilattice Q Q`. -/
@[expose] def twistSwap {Q : Type*} (p : ProductBilattice Q Q) : ProductBilattice Q Q :=
  ⟨p.snd, p.fst⟩

/-- Definitional unfolding of `twistSwap`. -/
lemma twistSwap_def {Q : Type*} (p : ProductBilattice Q Q) :
    twistSwap p = ⟨p.snd, p.fst⟩ :=
  rfl

/-- First coordinate of `twistSwap p`. -/
@[simp, grind =]
lemma fst_twistSwap {Q : Type*} (p : ProductBilattice Q Q) :
    (twistSwap p).fst = p.snd :=
  rfl

/-- Second coordinate of `twistSwap p`. -/
@[simp, grind =]
lemma snd_twistSwap {Q : Type*} (p : ProductBilattice Q Q) :
    (twistSwap p).snd = p.fst :=
  rfl

/-- Evaluation of `twistSwap` on a constructed pair `⟨x, y⟩`. -/
@[simp, grind =]
lemma twistSwap_mk {Q : Type*} (x y : Q) :
    twistSwap (⟨x, y⟩ : ProductBilattice Q Q) = ⟨y, x⟩ :=
  rfl

/-- `twistSwap` is involutive: `twistSwap (twistSwap p) = p`. -/
@[simp, grind =]
lemma twistSwap_twistSwap {Q : Type*} (p : ProductBilattice Q Q) :
    twistSwap (twistSwap p) = p :=
  rfl

/-- `Function.Involutive` witness for `twistSwap`. -/
lemma involutive_twistSwap {Q : Type*} :
    Function.Involutive (twistSwap (Q := Q)) :=
  twistSwap_twistSwap

/-- `twistSwap` is bijective on `ProductBilattice Q Q`. -/
lemma bijective_twistSwap {Q : Type*} :
    Function.Bijective (twistSwap (Q := Q)) :=
  involutive_twistSwap.bijective

/-- Injectivity of `twistSwap`: `twistSwap p = twistSwap q ↔ p = q`. -/
@[simp, grind =]
lemma twistSwap_inj {Q : Type*} {p q : ProductBilattice Q Q} :
    twistSwap p = twistSwap q ↔ p = q :=
  involutive_twistSwap.injective.eq_iff

/-- `twistSwap` reverses the full twist product order: `twistSwap p ≤ twistSwap q ↔ q ≤ p`. -/
@[simp, grind =]
lemma twistSwap_le_twistSwap_iff {Q : Type*} [LE Q] {p q : ProductBilattice Q Q} :
    twistSwap p ≤ twistSwap q ↔ q ≤ p :=
  and_comm

/-- `twistSwap` is antitone on `ProductBilattice Q Q` for any preordered $Q$. -/
lemma antitone_twistSwap {Q : Type*} [Preorder Q] :
    Antitone (twistSwap (Q := Q)) :=
  fun _ _ h ↦ ⟨h.2, h.1⟩

/-- `twistSwap` is an order-reversing involution on `ProductBilattice Q Q` for any preordered
(hence any partially ordered) $Q$. -/
lemma isOrderReversingInvolution_twistSwap {Q : Type*} [Preorder Q] :
    IsOrderReversingInvolution (twistSwap (Q := Q)) :=
  ⟨antitone_twistSwap, involutive_twistSwap⟩

/-- Coordinatewise membership characterization of binary lower cones in the full twist product
`ProductBilattice Q Q`: $w \in L(p, q) \iff w_1 \in L(p_1, q_1) \land w_2 \in U(p_2, q_2)$. -/
theorem mem_lowerBounds_pair_fullTwist_iff {Q : Type*} [LE Q]
    {p q w : ProductBilattice Q Q} :
    w ∈ lowerBounds {p, q} ↔
      w.fst ∈ lowerBounds {p.fst, q.fst} ∧ w.snd ∈ upperBounds {p.snd, q.snd} := by
  rw [mem_lowerBounds_pair_iff, mem_lowerBounds_pair_iff, mem_upperBounds_pair_iff,
    ProductBilattice.le_def, ProductBilattice.le_def]
  exact and_and_and_comm

/-- Lower-cone factorization identity on the full twist product:
$L((x, y), (z, v)) = L(x, z) \times U(y, v)$ under `ProductBilattice.equivProd`. -/
theorem equivProd_image_lowerBounds_pair {Q : Type*} [LE Q] (x y z v : Q) :
    ProductBilattice.equivProd ''
        lowerBounds ({⟨x, y⟩, ⟨z, v⟩} : Set (ProductBilattice Q Q)) =
      lowerBounds {x, z} ×ˢ upperBounds {y, v} := by
  ext ⟨u, w⟩
  rw [ProductBilattice.equivProd.image_eq_preimage_symm, Set.mem_preimage, Set.mem_prod,
    ProductBilattice.equivProd_symm_apply, mem_lowerBounds_pair_fullTwist_iff]

/-- Coordinatewise membership characterization of binary upper cones in the full twist product
`ProductBilattice Q Q`: $w \in U(p, q) \iff w_1 \in U(p_1, q_1) \land w_2 \in L(p_2, q_2)$. -/
theorem mem_upperBounds_pair_fullTwist_iff {Q : Type*} [LE Q]
    {p q w : ProductBilattice Q Q} :
    w ∈ upperBounds {p, q} ↔
      w.fst ∈ upperBounds {p.fst, q.fst} ∧ w.snd ∈ lowerBounds {p.snd, q.snd} := by
  rw [mem_upperBounds_pair_iff, mem_upperBounds_pair_iff, mem_lowerBounds_pair_iff,
    ProductBilattice.le_def, ProductBilattice.le_def]
  exact and_and_and_comm

/-- Upper-cone factorization identity on the full twist product:
$U((x, y), (z, v)) = U(x, z) \times L(y, v)$ under `ProductBilattice.equivProd`. -/
theorem equivProd_image_upperBounds_pair {Q : Type*} [LE Q] (x y z v : Q) :
    ProductBilattice.equivProd ''
        upperBounds ({⟨x, y⟩, ⟨z, v⟩} : Set (ProductBilattice Q Q)) =
      upperBounds {x, z} ×ˢ lowerBounds {y, v} := by
  ext ⟨u, w⟩
  rw [ProductBilattice.equivProd.image_eq_preimage_symm, Set.mem_preimage, Set.mem_prod,
    ProductBilattice.equivProd_symm_apply, mem_upperBounds_pair_fullTwist_iff]

/-- Specialization of `mem_lowerBounds_pair_fullTwist_iff` to a conjugate pair $\{p, p'\}$ under
`twistSwap`: $w \in L(p, p') \iff w_1 \in L(p_1, p_2) \land w_2 \in U(p_1, p_2)$. -/
lemma mem_lowerBounds_twistSwap_pair_iff {Q : Type*} [LE Q]
    {p w : ProductBilattice Q Q} :
    w ∈ lowerBounds {p, twistSwap p} ↔
      w.fst ∈ lowerBounds {p.fst, p.snd} ∧ w.snd ∈ upperBounds {p.fst, p.snd} := by
  rw [mem_lowerBounds_pair_fullTwist_iff, fst_twistSwap, snd_twistSwap,
    Set.pair_comm p.snd p.fst]

/-- Specialization of `mem_upperBounds_pair_fullTwist_iff` to a conjugate pair $\{p, p'\}$ under
`twistSwap`: $w \in U(p, p') \iff w_1 \in U(p_1, p_2) \land w_2 \in L(p_1, p_2)$. -/
lemma mem_upperBounds_twistSwap_pair_iff {Q : Type*} [LE Q]
    {p w : ProductBilattice Q Q} :
    w ∈ upperBounds {p, twistSwap p} ↔
      w.fst ∈ upperBounds {p.fst, p.snd} ∧ w.snd ∈ lowerBounds {p.fst, p.snd} := by
  rw [mem_upperBounds_pair_fullTwist_iff, fst_twistSwap, snd_twistSwap,
    Set.pair_comm p.snd p.fst]

/-- Whenever a poset $Q$ contains a strict inequality $a < b$, the unrestricted full twist product
`ProductBilattice Q Q` with `twistSwap` fails the pseudo-Kleene normality condition at diagonal
pairs $p = (b, b)$ and $q = (a, a)$. -/
theorem not_normality_fullTwist_of_lt {Q : Type*} [PartialOrder Q] {a b : Q} (hab : a < b) :
    ¬ SetStrongLe
        (lowerBounds ({⟨b, b⟩, twistSwap ⟨b, b⟩} : Set (ProductBilattice Q Q)))
        (upperBounds ({⟨a, a⟩, twistSwap ⟨a, a⟩} : Set (ProductBilattice Q Q))) := by
  intro h
  have hb : (⟨b, b⟩ : ProductBilattice Q Q) ∈ lowerBounds {⟨b, b⟩, twistSwap ⟨b, b⟩} :=
    mem_lowerBounds_pair_iff.mpr ⟨le_rfl, le_rfl⟩
  have ha : (⟨a, a⟩ : ProductBilattice Q Q) ∈ upperBounds {⟨a, a⟩, twistSwap ⟨a, a⟩} :=
    mem_upperBounds_pair_iff.mpr ⟨le_rfl, le_rfl⟩
  exact hab.not_ge (h hb ha).1

/-- On `ProductBilattice Bool Bool`, the coordinate-swap involution `twistSwap` fails the
pseudo-Kleene normality inequality at $p = (\mathrm{true}, \mathrm{true})$ and
$q = (\mathrm{false}, \mathrm{false})$. -/
theorem not_normality_fullTwist_bool :
    ¬ SetStrongLe
        (lowerBounds
          ({⟨true, true⟩, twistSwap ⟨true, true⟩} : Set (ProductBilattice Bool Bool)))
        (upperBounds
          ({⟨false, false⟩, twistSwap ⟨false, false⟩} : Set (ProductBilattice Bool Bool))) :=
  not_normality_fullTwist_of_lt Bool.false_lt_true

/-- Universal form of `not_normality_fullTwist_bool`: `ProductBilattice Bool Bool` with
`twistSwap` does not satisfy the pseudo-Kleene normality condition. -/
theorem not_forall_normality_fullTwist_bool :
    ¬ ∀ p q : ProductBilattice Bool Bool,
        SetStrongLe (lowerBounds {p, twistSwap p}) (upperBounds {q, twistSwap q}) :=
  fun h ↦ not_normality_fullTwist_bool (h ⟨true, true⟩ ⟨false, false⟩)

end FullTwistProduct

-- Sanity check verifying diamond-free `KleenePoset` / `PseudoKleenePoset` bridge round-trips on
-- `KleeneThreeChain`, `HexagonOrtholattice`, and `FullTwistPoset Bool`.
example :
    (KleenePoset.toKleeneLattice (inferInstance : KleenePoset KleeneThreeChain)).inv .mid =
      .mid ∧
    (PseudoKleenePoset.toPseudoKleeneAlgebra
      (inferInstance : PseudoKleenePoset HexagonOrtholattice)).inv .a = .invA ∧
    twistSwap (⟨true, false⟩ : FullTwistPoset Bool) = ⟨false, true⟩ :=
  ⟨rfl, rfl, rfl⟩

end PaperLib.Order.Lattice
