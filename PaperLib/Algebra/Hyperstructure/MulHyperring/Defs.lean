module

public import PaperLib.Algebra.Hyperstructure.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Rota's Multiplicative Hyperrings, Setwise Calculus, and Morphisms

This module (`PaperLib.Algebra.Hyperstructure.MulHyperring.Defs`) develops Rota's multiplicative
hyperring hierarchy (`PaperLib.MulHyper.NonUnitalMulHyperring`, `PaperLib.MulHyper.MulHyperring`,
`PaperLib.MulHyper.CommMulHyperring`) in which addition forms an abelian group `(G, +, 0, -)` and
multiplication is a nonempty set-valued binary hyperoperation `PaperLib.MulHyper.HyperMul.hmul :
G → G → Set G` that is associative, compatible with additive negation, and bilaterally
sub-distributive over addition:

1. **Multiplicative hyperoperations and liftings**: `HyperMul`, element-set (`hmulLeft`),
   set-element (`hmulRight`), set-set (`hmulSet`), nonempty finite-list (`hmulList1`), element
   power (`hpow`), and setwise power (`hpowSet`) liftings, with `hpow x 1 = {x}` so positive powers
   avoid extraneous identity factors when `1 ∘ x ≠ {x}`.
2. **Rota's algebraic hierarchy and structural mixins**: `NonUnitalMulHyperring`, `MulHyperring`
   (requiring `x ∈ 1 ∘ x` and `x ∈ x ∘ 1`, together with units `MulHyperring.IsUnit` and
   `MulHyperring.units`), `CommMulHyperring`, `IsScalarIdentity`, `IsStronglyDistributive`,
   `IsZeroAbsorbing`, and `IsHyperdomain`, together with their setwise, sign, subtraction,
   finite-sum, coset-structure, and power calculus.
3. **Morphisms and equivalences**: inclusion homomorphisms (`MulHyperringInclHom`), good
   homomorphisms (`MulHyperringHom`), and hyperring isomorphisms (`MulHyperringEquiv`) with full
   `FunLike`/`EquivLike`/`AddMonoidHomClass`/`OneHomClass` APIs and setwise/power preservation.

## Main declarations
- `PaperLib.MulHyper.HyperMul`, `PaperLib.MulHyper.hmulLeft`, `PaperLib.MulHyper.hmulRight`,
  `PaperLib.MulHyper.hmulSet`, `PaperLib.MulHyper.hmulList1`, `PaperLib.MulHyper.hpow`,
  `PaperLib.MulHyper.hpowSet`: multiplicative hyperoperation class and setwise, nonempty-list, and
  power liftings.
- `PaperLib.MulHyper.NonUnitalMulHyperring`, `PaperLib.MulHyper.MulHyperring`,
  `PaperLib.MulHyper.CommMulHyperring`: Rota's multiplicative hyperring hierarchy.
- `PaperLib.MulHyper.MulHyperring.IsUnit`, `PaperLib.MulHyper.MulHyperring.units`: units of a
  unital multiplicative hyperring.
- `PaperLib.MulHyper.IsScalarIdentity`, `PaperLib.MulHyper.IsStronglyDistributive`,
  `PaperLib.MulHyper.IsZeroAbsorbing`, `PaperLib.MulHyper.IsHyperdomain`: scalar identity, strong
  distributivity, bilateral zero absorption, and hyperdomain mixin classes.
- `PaperLib.MulHyper.MulHyperringInclHom`, `PaperLib.MulHyper.MulHyperringHom`,
  `PaperLib.MulHyper.MulHyperringEquiv`: bundled inclusion homomorphisms, good homomorphisms, and
  equivalences.
-/

public section

namespace PaperLib.MulHyper

open scoped Pointwise

/-! ### Section 1: Multiplicative Hyperoperations and Setwise / Power Liftings -/

/-- Typeclass equipping a carrier `G` with a set-valued binary hypermultiplication
`G → G → Set G`. -/
class HyperMul (G : Type*) where
  /-- Binary hypermultiplication `x ∘ y ⊆ G` on `G`. -/
  hmul : G → G → Set G

section HyperMulLiftings
variable {G : Type*} [HyperMul G]

/-- Left element-to-set hypermultiplication `x ∘ B = ⋃ b ∈ B, hmul x b`. -/
@[expose] def hmulLeft (x : G) (B : Set G) : Set G := Hyperop.hopLeft HyperMul.hmul x B

lemma hmulLeft_def (x : G) (B : Set G) : hmulLeft x B = Hyperop.hopLeft HyperMul.hmul x B := rfl

/-- Right set-to-element hypermultiplication `A ∘ y = ⋃ a ∈ A, hmul a y`. -/
@[expose] def hmulRight (A : Set G) (y : G) : Set G := Hyperop.hopRight HyperMul.hmul A y

lemma hmulRight_def (A : Set G) (y : G) : hmulRight A y = Hyperop.hopRight HyperMul.hmul A y := rfl

/-- Setwise hypermultiplication `A ∘ B = ⋃ a ∈ A, ⋃ b ∈ B, hmul a b`. -/
@[expose] def hmulSet (A B : Set G) : Set G := Hyperop.hopSet HyperMul.hmul A B

lemma hmulSet_def (A B : Set G) : hmulSet A B = Hyperop.hopSet HyperMul.hmul A B := rfl

@[grind =] lemma mem_hmulLeft_iff {x z : G} {B : Set G} :
    z ∈ hmulLeft x B ↔ ∃ b ∈ B, z ∈ HyperMul.hmul x b := Hyperop.mem_hopLeft_iff

@[grind =] lemma mem_hmulRight_iff {A : Set G} {y z : G} :
    z ∈ hmulRight A y ↔ ∃ a ∈ A, z ∈ HyperMul.hmul a y := Hyperop.mem_hopRight_iff

@[grind =] lemma mem_hmulSet_iff {A B : Set G} {z : G} :
    z ∈ hmulSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ HyperMul.hmul a b := Hyperop.mem_hopSet_iff

@[simp] lemma hmulLeft_empty (x : G) : hmulLeft x ∅ = ∅ := Hyperop.hopLeft_empty HyperMul.hmul x

@[simp] lemma hmulRight_empty (y : G) : hmulRight ∅ y = ∅ := Hyperop.hopRight_empty HyperMul.hmul y

@[simp] lemma hmulSet_empty_left (B : Set G) : hmulSet ∅ B = ∅ :=
  Hyperop.hopSet_empty_left HyperMul.hmul B

@[simp] lemma hmulSet_empty_right (A : Set G) : hmulSet A ∅ = ∅ :=
  Hyperop.hopSet_empty_right HyperMul.hmul A

@[simp, grind =] lemma hmulSet_singleton_left (x : G) (B : Set G) :
    hmulSet {x} B = hmulLeft x B := Hyperop.hopSet_singleton_left HyperMul.hmul x B

@[simp, grind =] lemma hmulSet_singleton_right (A : Set G) (y : G) :
    hmulSet A {y} = hmulRight A y := Hyperop.hopSet_singleton_right HyperMul.hmul A y

@[simp, grind =] lemma hmulLeft_singleton (x b : G) : hmulLeft x {b} = HyperMul.hmul x b :=
  Hyperop.hopLeft_singleton HyperMul.hmul x b

@[simp, grind =] lemma hmulRight_singleton (a y : G) : hmulRight {a} y = HyperMul.hmul a y :=
  Hyperop.hopRight_singleton HyperMul.hmul a y

lemma hmulSet_singleton_singleton (x y : G) : hmulSet {x} {y} = HyperMul.hmul x y :=
  Hyperop.hopSet_singleton_singleton HyperMul.hmul x y

lemma hmulLeft_mono {x : G} {B₁ B₂ : Set G} (hB : B₁ ⊆ B₂) : hmulLeft x B₁ ⊆ hmulLeft x B₂ :=
  Hyperop.hopLeft_mono hB

lemma hmulRight_mono {A₁ A₂ : Set G} {y : G} (hA : A₁ ⊆ A₂) : hmulRight A₁ y ⊆ hmulRight A₂ y :=
  Hyperop.hopRight_mono hA

lemma hmulSet_mono {A₁ A₂ B₁ B₂ : Set G} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    hmulSet A₁ B₁ ⊆ hmulSet A₂ B₂ := Hyperop.hopSet_mono hA hB

lemma hmul_subset_hmulSet {a b : G} {A B : Set G} (ha : a ∈ A) (hb : b ∈ B) :
    HyperMul.hmul a b ⊆ hmulSet A B := fun _ hz ↦ mem_hmulSet_iff.mpr ⟨a, ha, b, hb, hz⟩

lemma hmulLeft_union (x : G) (B₁ B₂ : Set G) :
    hmulLeft x (B₁ ∪ B₂) = hmulLeft x B₁ ∪ hmulLeft x B₂ :=
  Hyperop.hopLeft_union HyperMul.hmul x B₁ B₂

lemma hmulRight_union (A₁ A₂ : Set G) (y : G) :
    hmulRight (A₁ ∪ A₂) y = hmulRight A₁ y ∪ hmulRight A₂ y :=
  Hyperop.hopRight_union HyperMul.hmul A₁ A₂ y

lemma hmulSet_union_left (A₁ A₂ B : Set G) :
    hmulSet (A₁ ∪ A₂) B = hmulSet A₁ B ∪ hmulSet A₂ B :=
  Hyperop.hopSet_union_left HyperMul.hmul A₁ A₂ B

lemma hmulSet_union_right (A B₁ B₂ : Set G) :
    hmulSet A (B₁ ∪ B₂) = hmulSet A B₁ ∪ hmulSet A B₂ :=
  Hyperop.hopSet_union_right HyperMul.hmul A B₁ B₂

/-- Setwise hypermultiplication distributes over arbitrary left indexed unions. -/
theorem hmulSet_iUnion_left {ι : Sort*} (U : ι → Set G) (B : Set G) :
    hmulSet (⋃ i, U i) B = ⋃ i, hmulSet (U i) B := by
  ext z; simp only [mem_hmulSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨a, ⟨i, hai⟩, b, hb, hz⟩ ↦ ⟨i, a, hai, b, hb, hz⟩,
    fun ⟨i, a, hai, b, hb, hz⟩ ↦ ⟨a, ⟨i, hai⟩, b, hb, hz⟩⟩

/-- Setwise hypermultiplication distributes over arbitrary right indexed unions. -/
theorem hmulSet_iUnion_right {ι : Sort*} (A : Set G) (V : ι → Set G) :
    hmulSet A (⋃ j, V j) = ⋃ j, hmulSet A (V j) := by
  ext z; simp only [mem_hmulSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨a, ha, b, ⟨j, hbj⟩, hz⟩ ↦ ⟨j, a, ha, b, hbj, hz⟩,
    fun ⟨j, a, ha, b, hbj, hz⟩ ↦ ⟨a, ha, b, ⟨j, hbj⟩, hz⟩⟩

/-- Setwise hypermultiplication distributes over arbitrary indexed unions on both sides. -/
theorem hmulSet_iUnion {ι κ : Sort*} (U : ι → Set G) (V : κ → Set G) :
    hmulSet (⋃ i, U i) (⋃ j, V j) = ⋃ (i : ι) (j : κ), hmulSet (U i) (V j) := by
  rw [hmulSet_iUnion_left]
  exact Set.iUnion_congr fun i ↦ hmulSet_iUnion_right (U i) V

/-- Right-associated nonempty finite-list hyperproduct `a ∘ b₁ ∘ ⋯ ∘ bₖ`, defined without requiring
a multiplicative identity. -/
@[expose] def hmulList1 (a : G) : List G → Set G
  | [] => {a}
  | b :: l => hmulLeft a (hmulList1 b l)

@[simp, grind =] lemma hmulList1_nil (a : G) : hmulList1 a [] = {a} := rfl

@[simp, grind =] lemma hmulList1_cons (a b : G) (l : List G) :
    hmulList1 a (b :: l) = hmulLeft a (hmulList1 b l) := rfl

lemma hmulList1_singleton (a b : G) : hmulList1 a [b] = HyperMul.hmul a b := by simp

end HyperMulLiftings

section HyperPow
variable {G : Type*} [HyperMul G] [One G]

/-- Hyperpower `x ^ n ⊆ G` of an element `x : G`, defined by `hpow x 0 = {1}`, `hpow x 1 = {x}`,
and `hpow x (n + 2) = hmulLeft x (hpow x (n + 1))` so positive powers avoid extraneous `1` factors
when `1 ∘ x ≠ {x}`. -/
@[expose] def hpow (x : G) : ℕ → Set G
  | 0 => {1}
  | 1 => {x}
  | n + 2 => hmulLeft x (hpow x (n + 1))

@[simp, grind =] lemma hpow_zero (x : G) : hpow x 0 = {1} := rfl

@[simp, grind =] lemma hpow_one (x : G) : hpow x 1 = {x} := rfl

@[simp, grind =] lemma hpow_succ_succ (x : G) (n : ℕ) :
    hpow x (n + 2) = hmulLeft x (hpow x (n + 1)) := rfl

lemma hpow_two (x : G) : hpow x 2 = HyperMul.hmul x x := by simp

/-- Positive-exponent recursion `hpow x (n + 1) = hmulLeft x (hpow x n)` for `0 < n`. -/
theorem hpow_succ_pos {x : G} {n : ℕ} (hn : 0 < n) : hpow x (n + 1) = hmulLeft x (hpow x n) :=
  match n, hn with
  | _ + 1, _ => rfl

/-- Repeating `x` `n` times in `hmulList1 x` computes `hpow x (n + 1)`. -/
@[simp] theorem hmulList1_replicate (x : G) (n : ℕ) :
    hmulList1 x (List.replicate n x) = hpow x (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- Setwise hyperpower `A ^ n ⊆ G`, defined by `hpowSet A 0 = {1}`, `hpowSet A 1 = A`, and
`hpowSet A (n + 2) = hmulSet A (hpowSet A (n + 1))`. -/
@[expose] def hpowSet (A : Set G) : ℕ → Set G
  | 0 => {1}
  | 1 => A
  | n + 2 => hmulSet A (hpowSet A (n + 1))

@[simp, grind =] lemma hpowSet_zero (A : Set G) : hpowSet A 0 = {1} := rfl

@[simp, grind =] lemma hpowSet_one (A : Set G) : hpowSet A 1 = A := rfl

@[simp, grind =] lemma hpowSet_succ_succ (A : Set G) (n : ℕ) :
    hpowSet A (n + 2) = hmulSet A (hpowSet A (n + 1)) := rfl

lemma hpowSet_two (A : Set G) : hpowSet A 2 = hmulSet A A := by simp

/-- Positive-exponent recursion `hpowSet A (n + 1) = hmulSet A (hpowSet A n)` for `0 < n`. -/
theorem hpowSet_succ_pos (A : Set G) {n : ℕ} (hn : 0 < n) :
    hpowSet A (n + 1) = hmulSet A (hpowSet A n) :=
  match n, hn with
  | _ + 1, _ => rfl

/-- Setwise hyperpowers of a singleton `{x}` coincide with element hyperpowers `hpow x n`. -/
@[simp, grind =] theorem hpowSet_singleton (x : G) (n : ℕ) : hpowSet {x} n = hpow x n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m => rw [hpowSet_succ_succ, hpow_succ_succ, hmulSet_singleton_left, ih]

lemma hpowSet_mono {A B : Set G} (hAB : A ⊆ B) : ∀ n : ℕ, hpowSet A n ⊆ hpowSet B n
  | 0 => Set.Subset.rfl
  | 1 => hAB
  | n + 2 => hmulSet_mono hAB (hpowSet_mono hAB (n + 1))

lemma hpow_subset_hpowSet {x : G} {A : Set G} (hx : x ∈ A) (n : ℕ) : hpow x n ⊆ hpowSet A n := by
  rw [← hpowSet_singleton]; exact hpowSet_mono (Set.singleton_subset_iff.mpr hx) n

end HyperPow

/-! ### Section 2: Rota's Multiplicative Hyperring Hierarchy and Structural Mixins -/

/-- A non-unital Rota multiplicative hyperring: an additive abelian group `(G, +, 0, -)` equipped
with a nonempty, associative set-valued hypermultiplication `hmul` satisfying bilateral sign rules
and bilateral inclusion distributivity over addition. -/
class NonUnitalMulHyperring (G : Type*) [AddCommGroup G] extends HyperMul G where
  /-- Every binary hyperproduct `hmul x y` is nonempty. -/
  hmul_nonempty : ∀ x y : G, (hmul x y).Nonempty
  /-- Associativity `(x ∘ y) ∘ z = x ∘ (y ∘ z)` of hypermultiplication. -/
  hmul_assoc : ∀ x y z : G, hmulRight (hmul x y) z = hmulLeft x (hmul y z)
  /-- Left negation compatibility `(-x) ∘ y = -(x ∘ y)`. -/
  neg_hmul : ∀ x y : G, hmul (-x) y = -(hmul x y)
  /-- Right negation compatibility `x ∘ (-y) = -(x ∘ y)`. -/
  hmul_neg : ∀ x y : G, hmul x (-y) = -(hmul x y)
  /-- Right sub-distributivity `(y + z) ∘ x ⊆ y ∘ x + z ∘ x`. -/
  add_hmul_subset : ∀ x y z : G, hmul (y + z) x ⊆ hmul y x + hmul z x
  /-- Left sub-distributivity `x ∘ (y + z) ⊆ x ∘ y + x ∘ z`. -/
  hmul_add_subset : ∀ x y z : G, hmul x (y + z) ⊆ hmul x y + hmul x z

/-- A unital Rota multiplicative hyperring: a `NonUnitalMulHyperring` equipped with `1 : G` such
that `x ∈ 1 ∘ x` and `x ∈ x ∘ 1` for every `x : G`. -/
class MulHyperring (G : Type*) [AddCommGroup G] [One G] extends NonUnitalMulHyperring G where
  /-- Left hyperidentity membership `x ∈ 1 ∘ x`. -/
  mem_one_hmul : ∀ x : G, x ∈ hmul 1 x
  /-- Right hyperidentity membership `x ∈ x ∘ 1`. -/
  mem_hmul_one : ∀ x : G, x ∈ hmul x 1

/-- A commutative Rota multiplicative hyperring: a unital `MulHyperring` with commutative
hypermultiplication `x ∘ y = y ∘ x`. -/
class CommMulHyperring (G : Type*) [AddCommGroup G] [One G] extends MulHyperring G where
  /-- Commutativity `x ∘ y = y ∘ x` of hypermultiplication. -/
  hmul_comm : ∀ x y : G, hmul x y = hmul y x

/-- Mixin asserting that `1 : G` is a bilateral scalar identity (`1 ∘ x = {x}` and `x ∘ 1 = {x}`).
-/
class IsScalarIdentity (G : Type*) [AddCommGroup G] [One G] [MulHyperring G] : Prop where
  /-- Left scalar identity `1 ∘ x = {x}`. -/
  one_hmul : ∀ x : G, HyperMul.hmul (1 : G) x = {x}
  /-- Right scalar identity `x ∘ 1 = {x}`. -/
  hmul_one : ∀ x : G, HyperMul.hmul x (1 : G) = {x}

/-- Mixin asserting that hypermultiplication distributes with equality (rather than mere inclusion)
on both sides over addition. -/
class IsStronglyDistributive (G : Type*) [AddCommGroup G] [NonUnitalMulHyperring G] : Prop where
  /-- Exact right distributivity `(y + z) ∘ x = y ∘ x + z ∘ x`. -/
  add_hmul : ∀ x y z : G, HyperMul.hmul (y + z) x = HyperMul.hmul y x + HyperMul.hmul z x
  /-- Exact left distributivity `x ∘ (y + z) = x ∘ y + x ∘ z`. -/
  hmul_add : ∀ x y z : G, HyperMul.hmul x (y + z) = HyperMul.hmul x y + HyperMul.hmul x z

/-- Mixin asserting that `0 : G` bilaterally absorbs hypermultiplication (`0 ∘ x = {0}` and
`x ∘ 0 = {0}` for all `x : G`). -/
class IsZeroAbsorbing (G : Type*) [AddCommGroup G] [NonUnitalMulHyperring G] : Prop where
  /-- Left zero absorption `0 ∘ x = {0}`. -/
  zero_hmul : ∀ x : G, HyperMul.hmul 0 x = {0}
  /-- Right zero absorption `x ∘ 0 = {0}`. -/
  hmul_zero : ∀ x : G, HyperMul.hmul x 0 = {0}

/-- Mixin asserting that a unital multiplicative hyperring is a hyperdomain: `1 ≠ 0` and
`0 ∈ x ∘ y` implies `x = 0` or `y = 0`. -/
class IsHyperdomain (G : Type*) [AddCommGroup G] [One G] [MulHyperring G] : Prop where
  /-- Non-collapse of the multiplicative identity `(1 : G) ≠ 0`. -/
  one_ne_zero : (1 : G) ≠ 0
  /-- Hyperdomain zero-product property `0 ∈ x ∘ y → x = 0 ∨ y = 0`. -/
  eq_zero_or_eq_zero_of_zero_mem_hmul : ∀ ⦃x y : G⦄, (0 : G) ∈ HyperMul.hmul x y → x = 0 ∨ y = 0

/-- Every `IsHyperdomain` carrier is nontrivial (`1 ≠ 0`). -/
theorem IsHyperdomain.toNontrivial (G : Type*) [AddCommGroup G] [One G] [MulHyperring G]
    [IsHyperdomain G] : Nontrivial G :=
  ⟨⟨1, 0, IsHyperdomain.one_ne_zero⟩⟩

/-! ### Section 3: Setwise, Sign, Subtraction, Coset, and Power Calculus -/

namespace NonUnitalMulHyperring
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G]

/-- `HyperMul.hmul` is a total hyperoperation on any `NonUnitalMulHyperring`. -/
theorem isTotal_hmul : Hyperop.IsTotal (HyperMul.hmul (G := G)) := hmul_nonempty

/-- `HyperMul.hmul` is an associative hyperoperation on any `NonUnitalMulHyperring`. -/
theorem isAssoc_hmul : Hyperop.IsAssoc (HyperMul.hmul (G := G)) := hmul_assoc

/-- Setwise associativity `(A ∘ B) ∘ C = A ∘ (B ∘ C)` of `hmulSet`. -/
theorem hmulSet_assoc (A B C : Set G) :
    hmulSet (hmulSet A B) C = hmulSet A (hmulSet B C) := isAssoc_hmul.hopSet_assoc A B C

/-- Mixed associativity `x ∘ (A ∘ B) = (x ∘ A) ∘ B`. -/
theorem hmulLeft_hmulSet (x : G) (A B : Set G) :
    hmulLeft x (hmulSet A B) = hmulSet (hmulLeft x A) B := by
  rw [← hmulSet_singleton_left, ← hmulSet_singleton_left, hmulSet_assoc]

/-- Mixed associativity `(A ∘ B) ∘ z = A ∘ (B ∘ z)`. -/
theorem hmulRight_hmulSet (A B : Set G) (z : G) :
    hmulRight (hmulSet A B) z = hmulSet A (hmulRight B z) := by
  rw [← hmulSet_singleton_right, ← hmulSet_singleton_right, hmulSet_assoc]

/-- Iterated left element-set hypermultiplication `x ∘ (y ∘ B) = (x ∘ y) ∘ B`. -/
theorem hmulLeft_hmulLeft (x y : G) (B : Set G) :
    hmulLeft x (hmulLeft y B) = hmulSet (HyperMul.hmul x y) B := by
  rw [← hmulSet_singleton_left, ← hmulSet_singleton_left, ← hmulSet_assoc,
    hmulSet_singleton_singleton]

/-- Iterated right set-element hypermultiplication `(A ∘ x) ∘ y = A ∘ (x ∘ y)`. -/
theorem hmulRight_hmulRight (A : Set G) (x y : G) :
    hmulRight (hmulRight A x) y = hmulSet A (HyperMul.hmul x y) := by
  rw [← hmulSet_singleton_right, ← hmulSet_singleton_right, hmulSet_assoc,
    hmulSet_singleton_singleton]

/-- Nonemptiness of `hmulSet A B` from nonemptiness of `A` and `B`. -/
theorem hmulSet_nonempty {A B : Set G} (hA : A.Nonempty) (hB : B.Nonempty) :
    (hmulSet A B).Nonempty := by
  rcases hA with ⟨a, ha⟩; rcases hB with ⟨b, hb⟩
  rcases hmul_nonempty a b with ⟨z, hz⟩
  exact ⟨z, mem_hmulSet_iff.mpr ⟨a, ha, b, hb, hz⟩⟩

/-- Nonemptiness of `hmulLeft x B` from nonemptiness of `B`. -/
theorem hmulLeft_nonempty (x : G) {B : Set G} (hB : B.Nonempty) : (hmulLeft x B).Nonempty := by
  rw [← hmulSet_singleton_left]; exact hmulSet_nonempty ⟨x, rfl⟩ hB

/-- Nonemptiness of `hmulRight A y` from nonemptiness of `A`. -/
theorem hmulRight_nonempty {A : Set G} (hA : A.Nonempty) (y : G) : (hmulRight A y).Nonempty := by
  rw [← hmulSet_singleton_right]; exact hmulSet_nonempty hA ⟨y, rfl⟩

/-- Every nonempty finite-list hyperproduct `hmulList1 a l` is nonempty. -/
theorem hmulList1_nonempty (a : G) : ∀ l : List G, (hmulList1 a l).Nonempty := fun l ↦
  match l with
  | [] => ⟨a, rfl⟩
  | b :: xs => hmulLeft_nonempty a (hmulList1_nonempty b xs)

/-- Concatenation law `hmulList1 a (l₁ ++ b :: l₂) = hmulSet (hmulList1 a l₁) (hmulList1 b l₂)` for
nonempty finite-list hyperproducts. -/
theorem hmulList1_append (a : G) (l₁ : List G) (b : G) (l₂ : List G) :
    hmulList1 a (l₁ ++ b :: l₂) = hmulSet (hmulList1 a l₁) (hmulList1 b l₂) := by
  induction l₁ generalizing a with
  | nil => simp
  | cons c xs ih =>
    rw [List.cons_append, hmulList1_cons, ih c, hmulLeft_hmulSet, ← hmulList1_cons]

/-- Appending a single trailing element to `hmulList1 a l` applies `hmulRight · b`. -/
theorem hmulList1_concat (a : G) (l : List G) (b : G) :
    hmulList1 a (l ++ [b]) = hmulRight (hmulList1 a l) b := by
  rw [hmulList1_append, hmulList1_nil, hmulSet_singleton_right]

/-- Double-negation sign law `(-x) ∘ (-y) = x ∘ y`. -/
@[simp] theorem neg_hmul_neg (x y : G) : HyperMul.hmul (-x) (-y) = HyperMul.hmul x y := by
  rw [neg_hmul, hmul_neg, neg_neg]

/-- Left negation law for `hmulLeft`. -/
@[simp] theorem neg_hmulLeft (x : G) (B : Set G) : hmulLeft (-x) B = -hmulLeft x B := by
  ext z; simp [mem_hmulLeft_iff, neg_hmul]

/-- Right negation law for `hmulLeft`. -/
@[simp] theorem hmulLeft_neg (x : G) (B : Set G) : hmulLeft x (-B) = -hmulLeft x B := by
  ext z; simp [mem_hmulLeft_iff, hmul_neg]

/-- Left negation law for `hmulRight`. -/
@[simp] theorem neg_hmulRight (A : Set G) (y : G) : hmulRight (-A) y = -hmulRight A y := by
  ext z; simp [mem_hmulRight_iff, neg_hmul]

/-- Right negation law for `hmulRight`. -/
@[simp] theorem hmulRight_neg (A : Set G) (y : G) : hmulRight A (-y) = -hmulRight A y := by
  ext z; simp [mem_hmulRight_iff, hmul_neg]

/-- Left setwise negation law `(-A) ∘ B = -(A ∘ B)`. -/
@[simp] theorem neg_hmulSet (A B : Set G) : hmulSet (-A) B = -hmulSet A B := by
  ext z; simp [mem_hmulSet_iff, neg_hmul]

/-- Right setwise negation law `A ∘ (-B) = -(A ∘ B)`. -/
@[simp] theorem hmulSet_neg (A B : Set G) : hmulSet A (-B) = -hmulSet A B := by
  ext z; simp [mem_hmulSet_iff, hmul_neg]

/-- Double setwise negation law `(-A) ∘ (-B) = A ∘ B`. -/
theorem neg_hmulSet_neg (A B : Set G) : hmulSet (-A) (-B) = hmulSet A B := by
  rw [neg_hmulSet, hmulSet_neg, neg_neg]

/-- Right sub-distributivity over subtraction `(y - z) ∘ x ⊆ y ∘ x - z ∘ x`. -/
theorem sub_hmul_subset (x y z : G) :
    HyperMul.hmul (y - z) x ⊆ HyperMul.hmul y x - HyperMul.hmul z x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_hmul]; exact add_hmul_subset x y (-z)

/-- Left sub-distributivity over subtraction `x ∘ (y - z) ⊆ x ∘ y - x ∘ z`. -/
theorem hmul_sub_subset (x y z : G) :
    HyperMul.hmul x (y - z) ⊆ HyperMul.hmul x y - HyperMul.hmul x z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← hmul_neg]; exact hmul_add_subset x y (-z)

/-- Right finite-sum sub-distributivity `(∑ k ∈ s, y k) ∘ x ⊆ ∑ k ∈ s, (y k ∘ x)` for any
nonempty finite index set `s`. -/
theorem finset_sum_hmul_subset {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (y : ι → G) (x : G) :
    HyperMul.hmul (∑ k ∈ s, y k) x ⊆ ∑ k ∈ s, HyperMul.hmul (y k) x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (add_hmul_subset x (y a) (∑ k ∈ t, y k)).trans (Set.add_subset_add_left ih)

/-- Left finite-sum sub-distributivity `x ∘ (∑ k ∈ s, y k) ⊆ ∑ k ∈ s, (x ∘ y k)` for any
nonempty finite index set `s`. -/
theorem hmul_finset_sum_subset {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : G) (y : ι → G) :
    HyperMul.hmul x (∑ k ∈ s, y k) ⊆ ∑ k ∈ s, HyperMul.hmul x (y k) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (hmul_add_subset x (y a) (∑ k ∈ t, y k)).trans (Set.add_subset_add_left ih)

/-- Right setwise sub-distributivity `(A + B) ∘ C ⊆ A ∘ C + B ∘ C`. -/
theorem add_hmulSet_subset (A B C : Set G) :
    hmulSet (A + B) C ⊆ hmulSet A C + hmulSet B C := by
  rintro w hw
  rcases mem_hmulSet_iff.mp hw with ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, hw⟩
  rcases add_hmul_subset c a b hw with ⟨u, hu, v, hv, rfl⟩
  exact Set.add_mem_add (hmul_subset_hmulSet ha hc hu) (hmul_subset_hmulSet hb hc hv)

/-- Left setwise sub-distributivity `A ∘ (B + C) ⊆ A ∘ B + A ∘ C`. -/
theorem hmulSet_add_subset (A B C : Set G) :
    hmulSet A (B + C) ⊆ hmulSet A B + hmulSet A C := by
  rintro w hw
  rcases mem_hmulSet_iff.mp hw with ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, hw⟩
  rcases hmul_add_subset a b c hw with ⟨u, hu, v, hv, rfl⟩
  exact Set.add_mem_add (hmul_subset_hmulSet ha hb hu) (hmul_subset_hmulSet ha hc hv)

/-- Right setwise sub-distributivity over subtraction `(A - B) ∘ C ⊆ A ∘ C - B ∘ C`. -/
theorem sub_hmulSet_subset (A B C : Set G) :
    hmulSet (A - B) C ⊆ hmulSet A C - hmulSet B C := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_hmulSet]; exact add_hmulSet_subset A (-B) C

/-- Left setwise sub-distributivity over subtraction `A ∘ (B - C) ⊆ A ∘ B - A ∘ C`. -/
theorem hmulSet_sub_subset (A B C : Set G) :
    hmulSet A (B - C) ⊆ hmulSet A B - hmulSet A C := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← hmulSet_neg]; exact hmulSet_add_subset A B (-C)

end NonUnitalMulHyperring

namespace IsStronglyDistributive
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G] [IsStronglyDistributive G]

/-- Right exact distributivity over subtraction `(y - z) ∘ x = y ∘ x - z ∘ x`. -/
theorem sub_hmul (x y z : G) :
    HyperMul.hmul (y - z) x = HyperMul.hmul y x - HyperMul.hmul z x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← NonUnitalMulHyperring.neg_hmul, add_hmul]

/-- Left exact distributivity over subtraction `x ∘ (y - z) = x ∘ y - x ∘ z`. -/
theorem hmul_sub (x y z : G) :
    HyperMul.hmul x (y - z) = HyperMul.hmul x y - HyperMul.hmul x z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← NonUnitalMulHyperring.hmul_neg, hmul_add]

/-- Right exact finite-sum distributivity `(∑ k ∈ s, y k) ∘ x = ∑ k ∈ s, (y k ∘ x)` for any
nonempty finite index set `s`. -/
theorem finset_sum_hmul {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (y : ι → G) (x : G) :
    HyperMul.hmul (∑ k ∈ s, y k) x = ∑ k ∈ s, HyperMul.hmul (y k) x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih => rw [Finset.sum_cons, Finset.sum_cons, add_hmul, ih]

/-- Left exact finite-sum distributivity `x ∘ (∑ k ∈ s, y k) = ∑ k ∈ s, (x ∘ y k)` for any
nonempty finite index set `s`. -/
theorem hmul_finset_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : G) (y : ι → G) :
    HyperMul.hmul x (∑ k ∈ s, y k) = ∑ k ∈ s, HyperMul.hmul x (y k) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih => rw [Finset.sum_cons, Finset.sum_cons, hmul_add, ih]

/-- Right exact setwise distributivity `(A + B) ∘ x = A ∘ x + B ∘ x`. -/
theorem add_hmulRight (A B : Set G) (x : G) :
    hmulRight (A + B) x = hmulRight A x + hmulRight B x :=
  Set.Subset.antisymm (by
    rw [← hmulSet_singleton_right, ← hmulSet_singleton_right, ← hmulSet_singleton_right]
    exact NonUnitalMulHyperring.add_hmulSet_subset A B {x}) <| by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rcases mem_hmulRight_iff.mp hu with ⟨a, ha, hua⟩
    rcases mem_hmulRight_iff.mp hv with ⟨b, hb, hvb⟩
    have hmem : u + v ∈ HyperMul.hmul (a + b) x := by
      rw [add_hmul]; exact Set.add_mem_add hua hvb
    exact mem_hmulRight_iff.mpr ⟨a + b, Set.add_mem_add ha hb, hmem⟩

/-- Left exact setwise distributivity `x ∘ (A + B) = x ∘ A + x ∘ B`. -/
theorem hmulLeft_add (x : G) (A B : Set G) :
    hmulLeft x (A + B) = hmulLeft x A + hmulLeft x B :=
  Set.Subset.antisymm (by
    rw [← hmulSet_singleton_left, ← hmulSet_singleton_left, ← hmulSet_singleton_left]
    exact NonUnitalMulHyperring.hmulSet_add_subset {x} A B) <| by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rcases mem_hmulLeft_iff.mp hu with ⟨a, ha, hua⟩
    rcases mem_hmulLeft_iff.mp hv with ⟨b, hb, hvb⟩
    have hmem : u + v ∈ HyperMul.hmul x (a + b) := by
      rw [hmul_add]; exact Set.add_mem_add hua hvb
    exact mem_hmulLeft_iff.mpr ⟨a + b, Set.add_mem_add ha hb, hmem⟩

/-- In a strongly distributive multiplicative hyperring, `(0 ∘ y) + (0 ∘ y) = 0 ∘ y`. -/
theorem zero_hmul_add_self (y : G) :
    HyperMul.hmul 0 y + HyperMul.hmul 0 y = HyperMul.hmul 0 y := by
  rw [← add_hmul, zero_add]

/-- In a strongly distributive multiplicative hyperring, `0 ∈ 0 ∘ y`. -/
theorem zero_mem_zero_hmul (y : G) : (0 : G) ∈ HyperMul.hmul 0 y := by
  rcases NonUnitalMulHyperring.hmul_nonempty (0 : G) y with ⟨p, hp⟩
  have hneg : -p ∈ HyperMul.hmul (0 : G) y := by
    have hp' : -p ∈ -HyperMul.hmul (0 : G) y := by rwa [Set.mem_neg, neg_neg]
    rwa [← NonUnitalMulHyperring.neg_hmul, neg_zero] at hp'
  have hsum : p + (-p) ∈ HyperMul.hmul (0 : G) y + HyperMul.hmul (0 : G) y :=
    Set.add_mem_add hp hneg
  rwa [add_neg_cancel, zero_hmul_add_self] at hsum

/-- In a strongly distributive multiplicative hyperring, `(x ∘ y) - (x ∘ y) = 0 ∘ y`. -/
theorem hmul_sub_hmul_eq_zero_hmul (x y : G) :
    HyperMul.hmul x y - HyperMul.hmul x y = HyperMul.hmul 0 y := by
  rw [← sub_hmul, sub_self]

/-- In a strongly distributive multiplicative hyperring, `(x ∘ y) - (x ∘ y) = x ∘ 0`. -/
theorem hmul_sub_hmul_eq_hmul_zero (x y : G) :
    HyperMul.hmul x y - HyperMul.hmul x y = HyperMul.hmul x 0 := by
  rw [← hmul_sub, sub_self]

/-- In a strongly distributive multiplicative hyperring, `0 ∘ y = x ∘ 0` for all `x, y : G`. -/
theorem zero_hmul_eq_hmul_zero (x y : G) :
    HyperMul.hmul 0 y = HyperMul.hmul x 0 := by
  rw [← hmul_sub_hmul_eq_zero_hmul x y, hmul_sub_hmul_eq_hmul_zero]

/-- In a strongly distributive multiplicative hyperring, `0 ∘ y = 0 ∘ 0` for all `y : G`. -/
theorem zero_hmul_eq_zero_hmul_zero (y : G) :
    HyperMul.hmul 0 y = HyperMul.hmul 0 0 := zero_hmul_eq_hmul_zero 0 y

/-- In a strongly distributive multiplicative hyperring, `x ∘ 0 = 0 ∘ 0` for all `x : G`. -/
theorem hmul_zero_eq_zero_hmul_zero (x : G) :
    HyperMul.hmul x 0 = HyperMul.hmul 0 0 := (zero_hmul_eq_hmul_zero x 0).symm

/-- Every difference set `(x ∘ y) - (x ∘ y)` equals the subgroup `0 ∘ 0`. -/
theorem hmul_sub_hmul (x y : G) :
    HyperMul.hmul x y - HyperMul.hmul x y = HyperMul.hmul 0 0 := by
  rw [hmul_sub_hmul_eq_zero_hmul, zero_hmul_eq_zero_hmul_zero]

/-- Every hyperproduct `x ∘ y` is invariant under adding `0 ∘ 0`: `(x ∘ y) + (0 ∘ 0) = x ∘ y`. -/
theorem hmul_add_zero_hmul_zero (x y : G) :
    HyperMul.hmul x y + HyperMul.hmul 0 0 = HyperMul.hmul x y := by
  rw [← zero_hmul_eq_zero_hmul_zero y, ← add_hmul, add_zero]

/-- A strongly distributive and zero-absorbing multiplicative hyperring has singleton
hyperproducts (`|x ∘ y| = 1` for all `x, y : G`). -/
theorem hmul_subsingleton_of_isZeroAbsorbing [IsZeroAbsorbing G] (x y : G) :
    (HyperMul.hmul x y).Subsingleton := by
  intro a ha b hb
  have hdiff : a - b ∈ HyperMul.hmul x y - HyperMul.hmul x y := Set.sub_mem_sub ha hb
  rw [hmul_sub_hmul, IsZeroAbsorbing.zero_hmul, Set.mem_singleton_iff, sub_eq_zero] at hdiff
  exact hdiff

end IsStronglyDistributive

section ScalarIdentityAndZeroAbsorbing
variable {G : Type*}

/-- Characterization of `IsScalarIdentity G` by bilateral scalar equations. -/
theorem isScalarIdentity_iff [AddCommGroup G] [One G] [MulHyperring G] :
    IsScalarIdentity G ↔ ∀ x : G, HyperMul.hmul (1 : G) x = {x} ∧ HyperMul.hmul x (1 : G) = {x} :=
  ⟨fun h x ↦ ⟨h.one_hmul x, h.hmul_one x⟩, fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩⟩

section ZeroAbsorbing
variable [AddCommGroup G] [NonUnitalMulHyperring G]

/-- Characterization of `IsZeroAbsorbing G` by bilateral zero absorption equations. -/
theorem isZeroAbsorbing_iff :
    IsZeroAbsorbing G ↔ ∀ x : G, HyperMul.hmul 0 x = {0} ∧ HyperMul.hmul x 0 = {0} :=
  ⟨fun h x ↦ ⟨h.zero_hmul x, h.hmul_zero x⟩, fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩⟩

variable [IsZeroAbsorbing G]

/-- Left zero absorption `0 ∘ x = {0}` under `[IsZeroAbsorbing G]`. -/
@[simp] theorem zero_hmul (x : G) : HyperMul.hmul (0 : G) x = {0} := IsZeroAbsorbing.zero_hmul x

/-- Right zero absorption `x ∘ 0 = {0}` under `[IsZeroAbsorbing G]`. -/
@[simp] theorem hmul_zero (x : G) : HyperMul.hmul x (0 : G) = {0} := IsZeroAbsorbing.hmul_zero x

/-- Membership `0 ∈ 0 ∘ x` under `[IsZeroAbsorbing G]`. -/
theorem zero_mem_zero_hmul (x : G) : (0 : G) ∈ HyperMul.hmul 0 x := by simp

/-- Membership `0 ∈ x ∘ 0` under `[IsZeroAbsorbing G]`. -/
theorem zero_mem_hmul_zero (x : G) : (0 : G) ∈ HyperMul.hmul x 0 := by simp

end ZeroAbsorbing
end ScalarIdentityAndZeroAbsorbing

namespace MulHyperring
variable {G : Type*} [AddCommGroup G] [One G] [MulHyperring G]

/-- An element `u : G` of a unital multiplicative hyperring is a unit if there exists `v : G`
with `1 ∈ u ∘ v` and `1 ∈ v ∘ u`. -/
@[expose] def IsUnit (u : G) : Prop :=
  ∃ v : G, (1 : G) ∈ HyperMul.hmul u v ∧ (1 : G) ∈ HyperMul.hmul v u

theorem isUnit_iff {u : G} :
    IsUnit u ↔ ∃ v : G, (1 : G) ∈ HyperMul.hmul u v ∧ (1 : G) ∈ HyperMul.hmul v u := Iff.rfl

variable (G) in
/-- Set of units `U(G) = {u ∈ G | IsUnit u}` of a unital multiplicative hyperring `G`. -/
@[expose] def units : Set G := {u : G | IsUnit u}

@[simp, grind =] theorem mem_units_iff {u : G} : u ∈ units G ↔ IsUnit u := Iff.rfl

/-- The multiplicative identity `1` is always a unit. -/
theorem isUnit_one : IsUnit (1 : G) := ⟨1, mem_one_hmul 1, mem_one_hmul 1⟩

theorem one_mem_units : (1 : G) ∈ units G := isUnit_one

/-- In any unital multiplicative hyperring, `0 ∈ 1 ∘ 0`. -/
theorem zero_mem_one_hmul : (0 : G) ∈ HyperMul.hmul 1 0 := mem_one_hmul 0

/-- In any unital multiplicative hyperring, `0 ∈ 0 ∘ 1`. -/
theorem zero_mem_hmul_one : (0 : G) ∈ HyperMul.hmul 0 1 := mem_hmul_one 0

/-- Left hyperidentity inclusion: `a ∈ A` implies `a ∈ hmulSet {1} A`. -/
theorem mem_hmulSet_one_left {A : Set G} {a : G} (ha : a ∈ A) : a ∈ hmulSet {1} A :=
  mem_hmulSet_iff.mpr ⟨1, rfl, a, ha, mem_one_hmul a⟩

/-- Right hyperidentity inclusion: `a ∈ A` implies `a ∈ hmulSet A {1}`. -/
theorem mem_hmulSet_one_right {A : Set G} {a : G} (ha : a ∈ A) : a ∈ hmulSet A {1} :=
  mem_hmulSet_iff.mpr ⟨a, ha, 1, rfl, mem_hmul_one a⟩

/-- Every subset `A ⊆ G` satisfies `A ⊆ hmulLeft 1 A`. -/
theorem self_subset_one_hmulLeft (A : Set G) : A ⊆ hmulLeft 1 A := fun _ ha ↦ by
  rw [← hmulSet_singleton_left]; exact mem_hmulSet_one_left ha

/-- Every subset `A ⊆ G` satisfies `A ⊆ hmulRight A 1`. -/
theorem self_subset_hmulRight_one (A : Set G) : A ⊆ hmulRight A 1 := fun _ ha ↦ by
  rw [← hmulSet_singleton_right]; exact mem_hmulSet_one_right ha

/-- Negated identity membership `-x ∈ (-1) ∘ x`. -/
theorem neg_mem_neg_one_hmul (x : G) : -x ∈ HyperMul.hmul (-1) x := by
  rw [NonUnitalMulHyperring.neg_hmul, Set.mem_neg, neg_neg]; exact mem_one_hmul x

/-- Negated identity membership `-x ∈ x ∘ (-1)`. -/
theorem neg_mem_hmul_neg_one (x : G) : -x ∈ HyperMul.hmul x (-1) := by
  rw [NonUnitalMulHyperring.hmul_neg, Set.mem_neg, neg_neg]; exact mem_hmul_one x

/-- The multiplicative identity `1` belongs to `hpow 1 n` for every `n : ℕ`. -/
theorem one_mem_hpow_one : ∀ n : ℕ, (1 : G) ∈ hpow (1 : G) n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => mem_hmulLeft_iff.mpr ⟨1, one_mem_hpow_one (n + 1), mem_one_hmul 1⟩

/-- Every hyperpower `hpow x n` is nonempty in a unital `MulHyperring`. -/
theorem hpow_nonempty (x : G) : ∀ n : ℕ, (hpow x n).Nonempty
  | 0 => ⟨1, rfl⟩
  | 1 => ⟨x, rfl⟩
  | n + 2 => NonUnitalMulHyperring.hmulLeft_nonempty x (hpow_nonempty x (n + 1))

/-- Every setwise hyperpower `hpowSet A n` of a nonempty set `A` is nonempty. -/
theorem hpowSet_nonempty {A : Set G} (hA : A.Nonempty) : ∀ n : ℕ, (hpowSet A n).Nonempty
  | 0 => ⟨1, rfl⟩
  | 1 => hA
  | n + 2 => NonUnitalMulHyperring.hmulSet_nonempty hA (hpowSet_nonempty hA (n + 1))

/-- Addition law `hmulSet (hpowSet A m) (hpowSet A n) = hpowSet A (m + n)` for positive exponents
`0 < m` and `0 < n`. -/
theorem hpowSet_add (A : Set G) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    hmulSet (hpowSet A m) (hpowSet A n) = hpowSet A (m + n) := by
  induction m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ k ih =>
    cases k with
    | zero => rw [hpowSet_one, Nat.one_add, hpowSet_succ_pos A hn]
    | succ d =>
      have hpos : 0 < d + 1 + n := Nat.add_pos_left (Nat.succ_pos d) n
      have heq : d + 2 + n = (d + 1 + n) + 1 := by omega
      rw [hpowSet_succ_succ, NonUnitalMulHyperring.hmulSet_assoc, ih (Nat.succ_pos d), heq,
        hpowSet_succ_pos A hpos]

/-- Addition law `hmulSet (hpow x m) (hpow x n) = hpow x (m + n)` for positive exponents `0 < m`
and `0 < n`. -/
theorem hpow_add {x : G} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    hmulSet (hpow x m) (hpow x n) = hpow x (m + n) := by
  rw [← hpowSet_singleton, ← hpowSet_singleton, hpowSet_add {x} hm hn, hpowSet_singleton]

/-- Right positive-exponent recursion `hpow x (n + 1) = hmulRight (hpow x n) x` for `0 < n`. -/
theorem hpow_succ_pos_right {x : G} {n : ℕ} (hn : 0 < n) :
    hpow x (n + 1) = hmulRight (hpow x n) x := by
  rw [← hpow_add hn Nat.one_pos, hpow_one, hmulSet_singleton_right]

/-- Multiplication law `hpowSet (hpowSet A m) n = hpowSet A (m * n)` for positive exponents
`0 < m` and `0 < n`. -/
theorem hpowSet_mul (A : Set G) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    hpowSet (hpowSet A m) n = hpowSet A (m * n) := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k ih =>
    cases k with
    | zero => simp
    | succ d =>
      have heq : m + m * (d + 1) = m * (d + 2) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_two, Nat.add_comm m, Nat.add_assoc]
      rw [hpowSet_succ_succ, ih (Nat.succ_pos d),
        hpowSet_add A hm (Nat.mul_pos hm (Nat.succ_pos d)), heq]

/-- Iterated power law `hpowSet (hpow x m) n = hpow x (m * n)` for positive exponents `0 < m` and
`0 < n`. -/
theorem hpowSet_hpow {x : G} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    hpowSet (hpow x m) n = hpow x (m * n) := by
  rw [← hpowSet_singleton, hpowSet_mul {x} hm hn, hpowSet_singleton]

end MulHyperring

namespace CommMulHyperring
variable {G : Type*} [AddCommGroup G] [One G] [CommMulHyperring G]

/-- `HyperMul.hmul` is a commutative hyperoperation on any `CommMulHyperring`. -/
theorem isComm_hmul : Hyperop.IsComm (HyperMul.hmul (G := G)) := hmul_comm

/-- Setwise commutativity `hmulSet A B = hmulSet B A`. -/
theorem hmulSet_comm (A B : Set G) : hmulSet A B = hmulSet B A := isComm_hmul.hopSet_comm A B

/-- Symmetry `hmulLeft x A = hmulRight A x` between left and right element-set liftings. -/
theorem hmulLeft_eq_hmulRight (x : G) (A : Set G) : hmulLeft x A = hmulRight A x := by
  rw [← hmulSet_singleton_left, ← hmulSet_singleton_right, hmulSet_comm]

/-- Fourfold middle-exchange identity `(A ∘ B) ∘ (C ∘ D) = (A ∘ C) ∘ (B ∘ D)`. -/
theorem hmulSet_hmulSet_comm (A B C D : Set G) :
    hmulSet (hmulSet A B) (hmulSet C D) = hmulSet (hmulSet A C) (hmulSet B D) := by
  rw [NonUnitalMulHyperring.hmulSet_assoc, ← NonUnitalMulHyperring.hmulSet_assoc B,
    hmulSet_comm B C, NonUnitalMulHyperring.hmulSet_assoc, ← NonUnitalMulHyperring.hmulSet_assoc]

/-- Setwise power of a setwise product
`hpowSet (hmulSet A B) n = hmulSet (hpowSet A n) (hpowSet B n)` for `0 < n`. -/
theorem hpowSet_hmulSet (A B : Set G) {n : ℕ} (hn : 0 < n) :
    hpowSet (hmulSet A B) n = hmulSet (hpowSet A n) (hpowSet B n) := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k ih =>
    cases k with
    | zero => simp
    | succ d =>
      rw [hpowSet_succ_succ, ih (Nat.succ_pos d), hmulSet_hmulSet_comm, ← hpowSet_succ_succ,
        ← hpowSet_succ_succ]

/-- Positive setwise power of an elementwise hyperproduct distributes as
`hpowSet (hmul u v) n = hmulSet (hpow u n) (hpow v n)` for `0 < n`. -/
theorem hpowSet_hmul (u v : G) {n : ℕ} (hn : 0 < n) :
    hpowSet (HyperMul.hmul u v) n = hmulSet (hpow u n) (hpow v n) := by
  rw [← hmulSet_singleton_singleton, hpowSet_hmulSet {u} {v} hn, hpowSet_singleton,
    hpowSet_singleton]

end CommMulHyperring

/-! ### Section 4: Bundled Morphisms and Equivalences -/

/-- Bundled inclusion homomorphism between unital multiplicative hyperrings: an additive monoid
homomorphism `G₁ →+ G₂` preserving `1` and satisfying `f '' (x ∘ y) ⊆ f x ∘ f y`. -/
@[ext] structure MulHyperringInclHom (G₁ G₂ : Type*) [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
    [AddCommGroup G₂] [One G₂] [MulHyperring G₂] extends G₁ →+ G₂ where
  /-- Setwise hypermultiplication inclusion `f '' (x ∘ y) ⊆ f x ∘ f y`. -/
  map_hmul_subset' : ∀ x y : G₁, toFun '' HyperMul.hmul x y ⊆ HyperMul.hmul (toFun x) (toFun y)
  /-- Preservation of the multiplicative hyperidentity `1`. -/
  map_one' : toFun 1 = 1

namespace MulHyperringInclHom
variable {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
  [AddCommGroup G₂] [One G₂] [MulHyperring G₂] [AddCommGroup G₃] [One G₃] [MulHyperring G₃]

/-- `FunLike` coercion for `MulHyperringInclHom`. -/
instance instFunLike : FunLike (MulHyperringInclHom G₁ G₂) G₁ G₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ _ => cases g with | mk g _ _ => congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance for `MulHyperringInclHom`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (MulHyperringInclHom G₁ G₂) G₁ G₂ where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- `OneHomClass` instance for `MulHyperringInclHom`. -/
instance instOneHomClass : OneHomClass (MulHyperringInclHom G₁ G₂) G₁ G₂ where
  map_one f := f.map_one'

@[simp] theorem coe_toAddMonoidHom (f : MulHyperringInclHom G₁ G₂) : ⇑f.toAddMonoidHom = f := rfl

theorem map_zero (f : MulHyperringInclHom G₁ G₂) : f 0 = 0 := _root_.map_zero f

theorem map_add (f : MulHyperringInclHom G₁ G₂) (x y : G₁) : f (x + y) = f x + f y :=
  _root_.map_add f x y

theorem map_neg (f : MulHyperringInclHom G₁ G₂) (x : G₁) : f (-x) = -f x := _root_.map_neg f x

theorem map_sub (f : MulHyperringInclHom G₁ G₂) (x y : G₁) : f (x - y) = f x - f y :=
  _root_.map_sub f x y

theorem map_one (f : MulHyperringInclHom G₁ G₂) : f 1 = 1 := _root_.map_one f

/-- Inclusion compatibility `f '' (x ∘ y) ⊆ f x ∘ f y` of `MulHyperringInclHom`. -/
theorem image_hmul_subset (f : MulHyperringInclHom G₁ G₂) (x y : G₁) :
    f '' HyperMul.hmul x y ⊆ HyperMul.hmul (f x) (f y) := f.map_hmul_subset' x y

/-- Elementwise inclusion `z ∈ x ∘ y → f z ∈ f x ∘ f y`. -/
theorem mem_hmul_map (f : MulHyperringInclHom G₁ G₂) {x y z : G₁} (hz : z ∈ HyperMul.hmul x y) :
    f z ∈ HyperMul.hmul (f x) (f y) := f.image_hmul_subset x y ⟨z, hz, rfl⟩

/-- Setwise inclusion `f '' hmulSet A B ⊆ hmulSet (f '' A) (f '' B)`. -/
theorem image_hmulSet_subset (f : MulHyperringInclHom G₁ G₂) (A B : Set G₁) :
    f '' hmulSet A B ⊆ hmulSet (f '' A) (f '' B) :=
  Hyperop.IsInclusionHom.image_hopSet_subset f.image_hmul_subset A B

/-- Identity `MulHyperringInclHom` on `G`. -/
@[expose] protected def id (G : Type*) [AddCommGroup G] [One G] [MulHyperring G] :
    MulHyperringInclHom G G where
  toAddMonoidHom := AddMonoidHom.id G
  map_hmul_subset' _ _ := by simp
  map_one' := rfl

@[simp, grind =] theorem id_apply (x : G₁) : MulHyperringInclHom.id G₁ x = x := rfl

/-- Composition of `MulHyperringInclHom` morphisms. -/
@[expose] protected def comp (g : MulHyperringInclHom G₂ G₃) (f : MulHyperringInclHom G₁ G₂) :
    MulHyperringInclHom G₁ G₃ where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  map_hmul_subset' x y := by
    change (g ∘ f) '' HyperMul.hmul x y ⊆ HyperMul.hmul (g (f x)) (g (f y))
    rw [Set.image_comp]
    exact (Set.image_mono (f.image_hmul_subset x y)).trans (g.image_hmul_subset (f x) (f y))
  map_one' := by change g (f 1) = 1; simp

@[simp, grind =] theorem comp_apply (g : MulHyperringInclHom G₂ G₃)
    (f : MulHyperringInclHom G₁ G₂) (x : G₁) : g.comp f x = g (f x) := rfl

end MulHyperringInclHom

/-- Bundled good (strong) homomorphism between unital multiplicative hyperrings: an additive monoid
homomorphism `G₁ →+ G₂` preserving `1` and satisfying `f '' (x ∘ y) = f x ∘ f y`. -/
@[ext] structure MulHyperringHom (G₁ G₂ : Type*) [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
    [AddCommGroup G₂] [One G₂] [MulHyperring G₂] extends G₁ →+ G₂ where
  /-- Exact setwise preservation `f '' (x ∘ y) = f x ∘ f y`. -/
  map_hmul' : ∀ x y : G₁, toFun '' HyperMul.hmul x y = HyperMul.hmul (toFun x) (toFun y)
  /-- Preservation of the multiplicative hyperidentity `1`. -/
  map_one' : toFun 1 = 1

namespace MulHyperringHom
variable {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
  [AddCommGroup G₂] [One G₂] [MulHyperring G₂] [AddCommGroup G₃] [One G₃] [MulHyperring G₃]

/-- `FunLike` coercion for `MulHyperringHom`. -/
instance instFunLike : FunLike (MulHyperringHom G₁ G₂) G₁ G₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ _ => cases g with | mk g _ _ => congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance for `MulHyperringHom`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (MulHyperringHom G₁ G₂) G₁ G₂ where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- `OneHomClass` instance for `MulHyperringHom`. -/
instance instOneHomClass : OneHomClass (MulHyperringHom G₁ G₂) G₁ G₂ where
  map_one f := f.map_one'

/-- Forgetful coercion from `MulHyperringHom` to `MulHyperringInclHom`. -/
@[expose] def toInclHom (f : MulHyperringHom G₁ G₂) : MulHyperringInclHom G₁ G₂ where
  toAddMonoidHom := f.toAddMonoidHom
  map_hmul_subset' x y := (f.map_hmul' x y).subset
  map_one' := f.map_one'

@[simp] theorem coe_toAddMonoidHom (f : MulHyperringHom G₁ G₂) : ⇑f.toAddMonoidHom = f := rfl

@[simp] theorem coe_toInclHom (f : MulHyperringHom G₁ G₂) : ⇑f.toInclHom = f := rfl

theorem map_zero (f : MulHyperringHom G₁ G₂) : f 0 = 0 := _root_.map_zero f

theorem map_add (f : MulHyperringHom G₁ G₂) (x y : G₁) : f (x + y) = f x + f y :=
  _root_.map_add f x y

theorem map_neg (f : MulHyperringHom G₁ G₂) (x : G₁) : f (-x) = -f x := _root_.map_neg f x

theorem map_sub (f : MulHyperringHom G₁ G₂) (x y : G₁) : f (x - y) = f x - f y :=
  _root_.map_sub f x y

theorem map_one (f : MulHyperringHom G₁ G₂) : f 1 = 1 := _root_.map_one f

/-- Exact image preservation `f '' (x ∘ y) = f x ∘ f y` for `MulHyperringHom`. -/
@[simp, grind =] theorem image_hmul (f : MulHyperringHom G₁ G₂) (x y : G₁) :
    f '' HyperMul.hmul x y = HyperMul.hmul (f x) (f y) := f.map_hmul' x y

/-- Good homomorphism predicate `Hyperop.IsGoodHom` for `f : MulHyperringHom G₁ G₂`. -/
theorem isGoodHom (f : MulHyperringHom G₁ G₂) :
    Hyperop.IsGoodHom (HyperMul.hmul (G := G₁)) (HyperMul.hmul (G := G₂)) f := f.image_hmul

/-- A good homomorphism commutes with setwise hypermultiplication `hmulSet`. -/
@[simp] theorem image_hmulSet (f : MulHyperringHom G₁ G₂) (A B : Set G₁) :
    f '' hmulSet A B = hmulSet (f '' A) (f '' B) := f.isGoodHom.image_hopSet A B

/-- A good homomorphism commutes with left element-set hypermultiplication `hmulLeft`. -/
@[simp] theorem image_hmulLeft (f : MulHyperringHom G₁ G₂) (x : G₁) (B : Set G₁) :
    f '' hmulLeft x B = hmulLeft (f x) (f '' B) := by
  rw [← hmulSet_singleton_left, image_hmulSet, Set.image_singleton, hmulSet_singleton_left]

/-- A good homomorphism commutes with right set-element hypermultiplication `hmulRight`. -/
@[simp] theorem image_hmulRight (f : MulHyperringHom G₁ G₂) (A : Set G₁) (y : G₁) :
    f '' hmulRight A y = hmulRight (f '' A) (f y) := by
  rw [← hmulSet_singleton_right, image_hmulSet, Set.image_singleton, hmulSet_singleton_right]

/-- A good homomorphism commutes with nonempty finite-list hyperproducts `hmulList1`. -/
@[simp] theorem image_hmulList1 (f : MulHyperringHom G₁ G₂) (a : G₁) (l : List G₁) :
    f '' hmulList1 a l = hmulList1 (f a) (l.map f) := by
  induction l generalizing a with
  | nil => simp
  | cons b xs ih => rw [List.map_cons, hmulList1_cons, hmulList1_cons, image_hmulLeft, ih b]

/-- A good homomorphism commutes with element hyperpowers `hpow`. -/
@[simp] theorem image_hpow (f : MulHyperringHom G₁ G₂) (x : G₁) :
    ∀ n : ℕ, f '' hpow x n = hpow (f x) n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by rw [hpow_succ_succ, hpow_succ_succ, image_hmulLeft, image_hpow f x (n + 1)]

/-- A good homomorphism commutes with setwise hyperpowers `hpowSet`. -/
@[simp] theorem image_hpowSet (f : MulHyperringHom G₁ G₂) (A : Set G₁) :
    ∀ n : ℕ, f '' hpowSet A n = hpowSet (f '' A) n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by rw [hpowSet_succ_succ, hpowSet_succ_succ, image_hmulSet, image_hpowSet f A (n + 1)]

/-- Identity good homomorphism on `G`. -/
@[expose] protected def id (G : Type*) [AddCommGroup G] [One G] [MulHyperring G] :
    MulHyperringHom G G where
  toAddMonoidHom := AddMonoidHom.id G
  map_hmul' _ _ := by simp
  map_one' := rfl

@[simp, grind =] theorem id_apply (x : G₁) : MulHyperringHom.id G₁ x = x := rfl

/-- Composition of good homomorphisms. -/
@[expose] protected def comp (g : MulHyperringHom G₂ G₃) (f : MulHyperringHom G₁ G₂) :
    MulHyperringHom G₁ G₃ where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  map_hmul' x y := by
    change (g ∘ f) '' HyperMul.hmul x y = HyperMul.hmul (g (f x)) (g (f y))
    rw [Set.image_comp, f.image_hmul, g.image_hmul]
  map_one' := by change g (f 1) = 1; simp

@[simp, grind =] theorem comp_apply (g : MulHyperringHom G₂ G₃) (f : MulHyperringHom G₁ G₂)
    (x : G₁) : g.comp f x = g (f x) := rfl

end MulHyperringHom

/-- Bundled isomorphism of unital multiplicative hyperrings: an additive group equivalence
`G₁ ≃+ G₂` preserving `1` and satisfying `e '' (x ∘ y) = e x ∘ e y`. -/
@[ext] structure MulHyperringEquiv (G₁ G₂ : Type*) [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
    [AddCommGroup G₂] [One G₂] [MulHyperring G₂] extends G₁ ≃+ G₂ where
  /-- Exact setwise preservation `e '' (x ∘ y) = e x ∘ e y`. -/
  map_hmul' : ∀ x y : G₁, toFun '' HyperMul.hmul x y = HyperMul.hmul (toFun x) (toFun y)
  /-- Preservation of the multiplicative hyperidentity `1`. -/
  map_one' : toFun 1 = 1

namespace MulHyperringEquiv
variable {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
  [AddCommGroup G₂] [One G₂] [MulHyperring G₂] [AddCommGroup G₃] [One G₃] [MulHyperring G₃]

/-- `EquivLike` instance on `MulHyperringEquiv`. -/
instance instEquivLike : EquivLike (MulHyperringEquiv G₁ G₂) G₁ G₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk e₁ _ _ =>
    cases e₂ with | mk e₂ _ _ =>
    congr; exact DFunLike.coe_injective h₁

/-- `AddEquivClass` instance on `MulHyperringEquiv`. -/
instance instAddEquivClass : AddEquivClass (MulHyperringEquiv G₁ G₂) G₁ G₂ where
  map_add e := e.map_add'

/-- `OneHomClass` instance on `MulHyperringEquiv`. -/
instance instOneHomClass : OneHomClass (MulHyperringEquiv G₁ G₂) G₁ G₂ where
  map_one e := e.map_one'

/-- Underlying good homomorphism `MulHyperringHom G₁ G₂` of a `MulHyperringEquiv`. -/
@[expose] def toMulHyperringHom (e : MulHyperringEquiv G₁ G₂) : MulHyperringHom G₁ G₂ where
  toAddMonoidHom := e.toAddEquiv.toAddMonoidHom
  map_hmul' := e.map_hmul'
  map_one' := e.map_one'

@[simp] theorem coe_toAddEquiv (e : MulHyperringEquiv G₁ G₂) : ⇑e.toAddEquiv = e := rfl

@[simp] theorem coe_toMulHyperringHom (e : MulHyperringEquiv G₁ G₂) :
    ⇑e.toMulHyperringHom = e := rfl

theorem map_zero (e : MulHyperringEquiv G₁ G₂) : e 0 = 0 := _root_.map_zero e

theorem map_add (e : MulHyperringEquiv G₁ G₂) (x y : G₁) : e (x + y) = e x + e y :=
  _root_.map_add e x y

theorem map_neg (e : MulHyperringEquiv G₁ G₂) (x : G₁) : e (-x) = -e x := _root_.map_neg e x

theorem map_sub (e : MulHyperringEquiv G₁ G₂) (x y : G₁) : e (x - y) = e x - e y :=
  _root_.map_sub e x y

theorem map_one (e : MulHyperringEquiv G₁ G₂) : e 1 = 1 := _root_.map_one e

@[simp, grind =] theorem image_hmul (e : MulHyperringEquiv G₁ G₂) (x y : G₁) :
    e '' HyperMul.hmul x y = HyperMul.hmul (e x) (e y) := e.map_hmul' x y

@[simp] theorem image_hmulSet (e : MulHyperringEquiv G₁ G₂) (A B : Set G₁) :
    e '' hmulSet A B = hmulSet (e '' A) (e '' B) := e.toMulHyperringHom.image_hmulSet A B

@[simp] theorem image_hmulLeft (e : MulHyperringEquiv G₁ G₂) (x : G₁) (B : Set G₁) :
    e '' hmulLeft x B = hmulLeft (e x) (e '' B) := e.toMulHyperringHom.image_hmulLeft x B

@[simp] theorem image_hmulList1 (e : MulHyperringEquiv G₁ G₂) (a : G₁) (l : List G₁) :
    e '' hmulList1 a l = hmulList1 (e a) (l.map e) := e.toMulHyperringHom.image_hmulList1 a l

@[simp] theorem image_hpow (e : MulHyperringEquiv G₁ G₂) (x : G₁) (n : ℕ) :
    e '' hpow x n = hpow (e x) n := e.toMulHyperringHom.image_hpow x n

@[simp] theorem image_hpowSet (e : MulHyperringEquiv G₁ G₂) (A : Set G₁) (n : ℕ) :
    e '' hpowSet A n = hpowSet (e '' A) n := e.toMulHyperringHom.image_hpowSet A n

/-- Identity `MulHyperringEquiv` on `G`. -/
@[expose] protected def refl (G : Type*) [AddCommGroup G] [One G] [MulHyperring G] :
    MulHyperringEquiv G G where
  toAddEquiv := AddEquiv.refl G
  map_hmul' _ _ := by simp
  map_one' := rfl

@[simp, grind =] theorem refl_apply (x : G₁) : MulHyperringEquiv.refl G₁ x = x := rfl

/-- Inverse `MulHyperringEquiv` `G₂ ≃ G₁`. -/
@[expose] protected def symm (e : MulHyperringEquiv G₁ G₂) : MulHyperringEquiv G₂ G₁ where
  toAddEquiv := e.toAddEquiv.symm
  map_hmul' x' y' := by
    apply Set.image_injective.mpr (EquivLike.injective e)
    change e '' (⇑e.toAddEquiv.symm '' HyperMul.hmul x' y') =
      e '' HyperMul.hmul (e.toAddEquiv.symm x') (e.toAddEquiv.symm y')
    rw [e.image_hmul, Set.image_image]
    have hcancel : (fun x ↦ e (e.toAddEquiv.symm x)) = id :=
      funext e.toAddEquiv.apply_symm_apply
    rw [hcancel, Set.image_id, ← coe_toAddEquiv, e.toAddEquiv.apply_symm_apply,
      e.toAddEquiv.apply_symm_apply]
  map_one' := (EquivLike.injective e) ((e.right_inv 1).trans e.map_one.symm)

@[simp, grind =] theorem symm_apply_apply (e : MulHyperringEquiv G₁ G₂) (x : G₁) :
    e.symm (e x) = x := e.toAddEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : MulHyperringEquiv G₁ G₂) (y : G₂) :
    e (e.symm y) = y := e.toAddEquiv.apply_symm_apply y

/-- Transitive composition of `MulHyperringEquiv` isomorphisms. -/
@[expose] protected def trans (e₁ : MulHyperringEquiv G₁ G₂) (e₂ : MulHyperringEquiv G₂ G₃) :
    MulHyperringEquiv G₁ G₃ where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_hmul' x y := by
    change (e₂ ∘ e₁) '' HyperMul.hmul x y = HyperMul.hmul (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [Set.image_comp, e₁.image_hmul, e₂.image_hmul]
  map_one' := by change e₂ (e₁ 1) = 1; simp

@[simp, grind =] theorem trans_apply (e₁ : MulHyperringEquiv G₁ G₂) (e₂ : MulHyperringEquiv G₂ G₃)
    (x : G₁) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Construct a `MulHyperringEquiv` from a bijective `MulHyperringHom`. -/
@[expose] noncomputable def ofBijective (f : MulHyperringHom G₁ G₂) (hf : Function.Bijective f) :
    MulHyperringEquiv G₁ G₂ where
  toAddEquiv := AddEquiv.ofBijective f.toAddMonoidHom hf
  map_hmul' := f.image_hmul
  map_one' := f.map_one

@[simp] theorem coe_ofBijective (f : MulHyperringHom G₁ G₂) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

end MulHyperringEquiv

end PaperLib.MulHyper
