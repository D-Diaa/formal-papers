module

public import PaperLib.Algebra.Hyperstructure.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Defs

import Mathlib.Algebra.Ring.Int.Defs

/-!
# Multiplicative Hyperrings, Morphisms, and Canonical Constructions

This module develops Rota's theory of multiplicative hyperrings (and commutative multiplicative
hyperrings) on top of the general set-valued hyperoperation calculus `Hyperop` in
`PaperLib.Algebra.Hyperstructure.Defs`:

1. **Hypermultiplication liftings (`HyperMul`)**: `hmulLeft`, `hmulRight`, `hmulSet`, positive
   hyperpowers `hmulPowSucc x n` ($x^{n+1}$), set hyperpowers `hpowSetPos`, and list hyperproducts
   `hmulList`, together with full membership, singleton, empty-set, monotonicity, and union
   calculus.
2. **Multiplicative hyperring hierarchy**: `MultiplicativeHyperring` (an `AddCommGroup` equipped
   with a total associative hypermultiplication satisfying sub-distributivity and negation rules),
   `CommMultiplicativeHyperring`, `HyperringZeroAbsorb` (`0 ∘ a = a ∘ 0 = {0}`), weak and scalar
   multiplicative identity mixins (`IsHyperringIdentity`, `IsScalarHyperringIdentity`),
   `IsStrongDistributive`, and the automatic derivation of zero-absorption from a scalar identity.
3. **Element and ring-theoretic predicates**: annihilator sets `hyperAnnSet`, zero divisors
   `IsHyperZeroDivisor`, non-zerodivisors `IsHyperNonZeroDivisor`, von Neumann regular elements
   `IsHyperRegular` ($V(R)$), invertible elements `IsHyperInvertible`, idempotents, multiplicatively
   closed subsets `IsMulClosed`, integral hyperdomains `IsIntegralHyperdomain`, and reduced
   hyperrings `IsReducedHyperring`.
4. **Morphisms, subhyperrings, and concrete models**: `HyperringInclHom`, `HyperringGoodHom`,
   `HyperringEquiv`, `Subhyperring`, the discrete embedding `DiscreteMulHyper` of ordinary rings,
   and the Rota–Dasgupta scaling construction `ScaledMulHyper R A`
   ($x \circ y = \{x a y \mid a \in A\}$).

## Main definitions

- `PaperLib.Hyperring.HyperMul`, `PaperLib.Hyperring.hmulLeft`, `PaperLib.Hyperring.hmulRight`,
  `PaperLib.Hyperring.hmulSet`, `PaperLib.Hyperring.hmulPowSucc`, `PaperLib.Hyperring.hpowSetPos`,
  `PaperLib.Hyperring.hmulList`: binary hypermultiplication, setwise liftings, and powers.
- `PaperLib.Hyperring.MultiplicativeHyperring`, `PaperLib.Hyperring.CommMultiplicativeHyperring`,
  `PaperLib.Hyperring.HyperringZeroAbsorb`, `PaperLib.Hyperring.IsHyperringIdentity`,
  `PaperLib.Hyperring.IsScalarHyperringIdentity`, `PaperLib.Hyperring.IsStrongDistributive`:
  core multiplicative hyperring typeclasses.
- `PaperLib.Hyperring.hyperAnnSet`, `PaperLib.Hyperring.IsHyperZeroDivisor`,
  `PaperLib.Hyperring.IsHyperNonZeroDivisor`, `PaperLib.Hyperring.IsHyperRegular`,
  `PaperLib.Hyperring.IsHyperInvertible`, `PaperLib.Hyperring.IsInvertibleHyperring`,
  `PaperLib.Hyperring.IsHyperIdempotent`, `PaperLib.Hyperring.IsMulClosed`,
  `PaperLib.Hyperring.IsIntegralHyperdomain`, `PaperLib.Hyperring.IsReducedHyperring`:
  element-level and global hyperring predicates.
- `PaperLib.Hyperring.HyperringInclHom`, `PaperLib.Hyperring.HyperringGoodHom`,
  `PaperLib.Hyperring.HyperringEquiv`, `PaperLib.Hyperring.Subhyperring`,
  `PaperLib.Hyperring.DiscreteMulHyper`, `PaperLib.Hyperring.ScaledMulHyper`:
  morphisms, subhyperrings, and canonical models.

## Main results

- `PaperLib.Hyperring.MultiplicativeHyperring.hmulSet_assoc`,
  `PaperLib.Hyperring.MultiplicativeHyperring.hmulSet_comm`,
  `PaperLib.Hyperring.MultiplicativeHyperring.hmulSet_hmulSet_comm`: setwise associativity,
  commutativity, and four-fold interchange.
- `PaperLib.Hyperring.MultiplicativeHyperring.isScalarHyperringIdentity_zeroAbsorb`: automatic
  zero absorption from a scalar multiplicative identity.
- `PaperLib.Hyperring.MultiplicativeHyperring.hmulPowSucc_add`,
  `PaperLib.Hyperring.MultiplicativeHyperring.hpowSetPos_hmul`: positive hyperpower calculus.
- `PaperLib.Hyperring.isHyperZeroDivisor_iff_hyperAnnSet_ne`,
  `PaperLib.Hyperring.isHyperNonZeroDivisor_iff_not_zeroDivisor`: zero-divisor characterizations.

## References

- R. Rota, *Sugli iperanelli moltiplicativi*, Rend. Mat. (7) **2** (1982), no. 4, 711–724.
- R. Rota, *Strongly distributive multiplicative hyperrings*, J. Geom. **39** (1990), 130–138,
  `doi:10.1007/bf01222145`.
- T. Vougiouklis, *Hyperstructures and Their Representations*, Hadronic Press, 1994.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
-/

public section

namespace PaperLib.Hyperring

open scoped Pointwise

/-! ### Section 1: Hypermultiplication Liftings and Positive Hyperpowers -/

/-- Typeclass equipping a carrier `R` with a set-valued binary hypermultiplication
`R → R → Set R`. -/
class HyperMul (R : Type*) where
  /-- The binary hypermultiplication `x ∘ y ⊆ R` on `R`. -/
  hmul : R → R → Set R

section HyperMulLiftings
variable {R : Type*} [HyperMul R]

/-- Left element-to-set hypermultiplication `x ∘ B = ⋃ b ∈ B, hmul x b`. -/
@[expose] def hmulLeft (x : R) (B : Set R) : Set R := Hyperop.hopLeft HyperMul.hmul x B

/-- Definitional unfolding of `hmulLeft`. -/
lemma hmulLeft_def (x : R) (B : Set R) : hmulLeft x B = Hyperop.hopLeft HyperMul.hmul x B := rfl

/-- Right set-to-element hypermultiplication `A ∘ y = ⋃ a ∈ A, hmul a y`. -/
@[expose] def hmulRight (A : Set R) (y : R) : Set R := Hyperop.hopRight HyperMul.hmul A y

/-- Definitional unfolding of `hmulRight`. -/
lemma hmulRight_def (A : Set R) (y : R) : hmulRight A y = Hyperop.hopRight HyperMul.hmul A y := rfl

/-- Setwise hypermultiplication `A ∘ B = ⋃ a ∈ A, ⋃ b ∈ B, hmul a b`. -/
@[expose] def hmulSet (A B : Set R) : Set R := Hyperop.hopSet HyperMul.hmul A B

/-- Definitional unfolding of `hmulSet`. -/
lemma hmulSet_def (A B : Set R) : hmulSet A B = Hyperop.hopSet HyperMul.hmul A B := rfl

/-- Membership characterization for `hmulLeft`. -/
@[grind =] lemma mem_hmulLeft_iff {x z : R} {B : Set R} :
    z ∈ hmulLeft x B ↔ ∃ b ∈ B, z ∈ HyperMul.hmul x b := Hyperop.mem_hopLeft_iff

/-- Membership characterization for `hmulRight`. -/
@[grind =] lemma mem_hmulRight_iff {A : Set R} {y z : R} :
    z ∈ hmulRight A y ↔ ∃ a ∈ A, z ∈ HyperMul.hmul a y := Hyperop.mem_hopRight_iff

/-- Membership characterization for `hmulSet`. -/
@[grind =] lemma mem_hmulSet_iff {A B : Set R} {z : R} :
    z ∈ hmulSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ HyperMul.hmul a b := Hyperop.mem_hopSet_iff

/-- Left hypermultiplication with `∅` is empty. -/
@[simp] lemma hmulLeft_empty (x : R) : hmulLeft x ∅ = ∅ := Hyperop.hopLeft_empty HyperMul.hmul x

/-- Right hypermultiplication with `∅` is empty. -/
@[simp] lemma hmulRight_empty (y : R) : hmulRight ∅ y = ∅ := Hyperop.hopRight_empty HyperMul.hmul y

/-- Setwise hypermultiplication with `∅` on the left is empty. -/
@[simp] lemma hmulSet_empty_left (B : Set R) : hmulSet ∅ B = ∅ :=
  Hyperop.hopSet_empty_left HyperMul.hmul B

/-- Setwise hypermultiplication with `∅` on the right is empty. -/
@[simp] lemma hmulSet_empty_right (A : Set R) : hmulSet A ∅ = ∅ :=
  Hyperop.hopSet_empty_right HyperMul.hmul A

/-- Setwise hypermultiplication with `{x}` on the left reduces to `hmulLeft`. -/
@[simp, grind =] lemma hmulSet_singleton_left (x : R) (B : Set R) :
    hmulSet {x} B = hmulLeft x B := Hyperop.hopSet_singleton_left HyperMul.hmul x B

/-- Setwise hypermultiplication with `{y}` on the right reduces to `hmulRight`. -/
@[simp, grind =] lemma hmulSet_singleton_right (A : Set R) (y : R) :
    hmulSet A {y} = hmulRight A y := Hyperop.hopSet_singleton_right HyperMul.hmul A y

/-- Left hypermultiplication with `{b}` equals `HyperMul.hmul x b`. -/
@[simp, grind =] lemma hmulLeft_singleton (x b : R) : hmulLeft x {b} = HyperMul.hmul x b :=
  Hyperop.hopLeft_singleton HyperMul.hmul x b

/-- Right hypermultiplication with `{a}` equals `HyperMul.hmul a y`. -/
@[simp, grind =] lemma hmulRight_singleton (a y : R) : hmulRight {a} y = HyperMul.hmul a y :=
  Hyperop.hopRight_singleton HyperMul.hmul a y

/-- Setwise hypermultiplication on singletons recovers `HyperMul.hmul`. -/
lemma hmulSet_singleton_singleton (x y : R) : hmulSet {x} {y} = HyperMul.hmul x y :=
  Hyperop.hopSet_singleton_singleton HyperMul.hmul x y

/-- Monotonicity of `hmulLeft` in the set argument. -/
lemma hmulLeft_mono {x : R} {B₁ B₂ : Set R} (hB : B₁ ⊆ B₂) : hmulLeft x B₁ ⊆ hmulLeft x B₂ :=
  Hyperop.hopLeft_mono hB

/-- Monotonicity of `hmulRight` in the set argument. -/
lemma hmulRight_mono {A₁ A₂ : Set R} {y : R} (hA : A₁ ⊆ A₂) : hmulRight A₁ y ⊆ hmulRight A₂ y :=
  Hyperop.hopRight_mono hA

/-- Monotonicity of `hmulSet` in both set arguments. -/
lemma hmulSet_mono {A₁ A₂ B₁ B₂ : Set R} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    hmulSet A₁ B₁ ⊆ hmulSet A₂ B₂ := Hyperop.hopSet_mono hA hB

/-- Membership in `hmul a b` implies membership in `hmulSet A B` when `a ∈ A` and `b ∈ B`. -/
lemma subset_hmulSet_of_mem {A B : Set R} {a b : R} (ha : a ∈ A) (hb : b ∈ B) :
    HyperMul.hmul a b ⊆ hmulSet A B :=
  fun _ hz ↦ mem_hmulSet_iff.mpr ⟨a, ha, b, hb, hz⟩

/-- Positive hyperpower `hmulPowSucc x n` representing the `(n + 1)`-fold hyperproduct
`x^(n+1)` recursively (`hmulPowSucc x 0 = {x}`). -/
@[expose] def hmulPowSucc (x : R) : ℕ → Set R
  | 0 => {x}
  | n + 1 => hmulRight (hmulPowSucc x n) x

/-- Zero-index positive hyperpower `hmulPowSucc x 0` is `{x}` ($x^1$). -/
@[simp, grind =] lemma hmulPowSucc_zero (x : R) : hmulPowSucc x 0 = {x} := rfl

/-- Successor-index positive hyperpower `hmulPowSucc x (n + 1)` is `(x^(n+1)) ∘ x`. -/
@[simp, grind =] lemma hmulPowSucc_succ (x : R) (n : ℕ) :
    hmulPowSucc x (n + 1) = hmulRight (hmulPowSucc x n) x := rfl

/-- Positive hyperpower `hmulPowSucc x 1` ($x^2$) equals `HyperMul.hmul x x`. -/
lemma hmulPowSucc_one (x : R) : hmulPowSucc x 1 = HyperMul.hmul x x := by
  rw [hmulPowSucc_succ, hmulPowSucc_zero, hmulRight_singleton]

/-- Positive hyperpower of a subset `A ^ (n + 1)` defined recursively by `A ^ 1 = A` and
`A ^ (n + 2) = A ∘ A ^ (n + 1)`. -/
@[expose] def hpowSetPos (A : Set R) : ℕ → Set R
  | 0 => A
  | n + 1 => hmulSet A (hpowSetPos A n)

/-- Zero-step positive set hyperpower `hpowSetPos A 0 = A`. -/
@[simp, grind =] lemma hpowSetPos_zero (A : Set R) : hpowSetPos A 0 = A := rfl

/-- Successor step of `hpowSetPos`. -/
@[simp, grind =] lemma hpowSetPos_succ (A : Set R) (n : ℕ) :
    hpowSetPos A (n + 1) = hmulSet A (hpowSetPos A n) := rfl

/-- Right-associated finite-list hyperproduct with empty product `{1}`. -/
@[expose] def hmulList [One R] (l : List R) : Set R := Hyperop.hopList HyperMul.hmul 1 l

/-- The finite-list hyperproduct of the empty list is `{1}`. -/
@[simp, grind =] lemma hmulList_nil [One R] : hmulList ([] : List R) = {1} := rfl

/-- The finite-list hyperproduct of a singleton list `[x]` is `{x}`. -/
@[simp, grind =] lemma hmulList_singleton [One R] (x : R) : hmulList [x] = {x} := rfl

/-- Right-associated recursion of `hmulList` on lists of length at least two. -/
@[simp, grind =] lemma hmulList_cons_cons [One R] (x y : R) (xs : List R) :
    hmulList (x :: y :: xs) = hmulLeft x (hmulList (y :: xs)) := rfl

/-- A subset `S : Set R` is multiplicatively closed if `x ∘ y ⊆ S` for all `x, y ∈ S`. -/
@[expose] def IsMulClosed (S : Set R) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, HyperMul.hmul x y ⊆ S

/-- Setwise characterization of `IsMulClosed`: `hmulSet S S ⊆ S`. -/
lemma isMulClosed_iff_hmulSet_subset {S : Set R} :
    IsMulClosed S ↔ hmulSet S S ⊆ S := by
  constructor
  · rintro h z hz; rcases mem_hmulSet_iff.mp hz with ⟨a, ha, b, hb, hzab⟩; exact h a ha b hb hzab
  · intro h a ha b hb; exact (subset_hmulSet_of_mem ha hb).trans h

end HyperMulLiftings

/-! ### Section 2: Multiplicative Hyperring Typeclasses -/

/-- A multiplicative hyperring (Rota 1982): an abelian group `(R, +)` equipped with a nonempty
associative hypermultiplication `hmul` satisfying two-sided sub-distributivity over addition and
bilateral negation compatibility. -/
class MultiplicativeHyperring (R : Type*) [AddCommGroup R] extends HyperMul R where
  /-- Every binary hyperproduct `a ∘ b` is nonempty. -/
  hmul_nonempty : ∀ a b : R, (hmul a b).Nonempty
  /-- Associativity `(a ∘ b) ∘ c = a ∘ (b ∘ c)` of hypermultiplication. -/
  hmul_assoc : ∀ a b c : R, Hyperop.hopRight hmul (hmul a b) c = Hyperop.hopLeft hmul a (hmul b c)
  /-- Left sub-distributivity `a ∘ (b + c) ⊆ a ∘ b + a ∘ c`. -/
  hmul_add_subset :
    ∀ a b c : R, hmul a (b + c) ⊆ Set.image2 (· + ·) (hmul a b) (hmul a c)
  /-- Right sub-distributivity `(b + c) ∘ a ⊆ b ∘ a + c ∘ a`. -/
  add_hmul_subset :
    ∀ a b c : R, hmul (b + c) a ⊆ Set.image2 (· + ·) (hmul b a) (hmul c a)
  /-- Right negation compatibility `a ∘ (-b) = -(a ∘ b)`. -/
  hmul_neg : ∀ a b : R, hmul a (-b) = Neg.neg '' hmul a b
  /-- Left negation compatibility `(-a) ∘ b = -(a ∘ b)`. -/
  neg_hmul : ∀ a b : R, hmul (-a) b = Neg.neg '' hmul a b

/-- A commutative multiplicative hyperring: a multiplicative hyperring with `a ∘ b = b ∘ a`. -/
class CommMultiplicativeHyperring (R : Type*) [AddCommGroup R] extends
    MultiplicativeHyperring R where
  /-- Commutativity `a ∘ b = b ∘ a` of hypermultiplication. -/
  hmul_comm : ∀ a b : R, hmul a b = hmul b a

/-- Zero-absorption condition `0 ∘ a = {0}` and `a ∘ 0 = {0}` for a hypermultiplication. -/
class HyperringZeroAbsorb (R : Type*) [HyperMul R] [Zero R] : Prop where
  /-- Left zero absorption `0 ∘ a = {0}`. -/
  zero_hmul : ∀ a : R, HyperMul.hmul (0 : R) a = {0}
  /-- Right zero absorption `a ∘ 0 = {0}`. -/
  hmul_zero : ∀ a : R, HyperMul.hmul a (0 : R) = {0}

/-- Weak identity condition for `1 : R` in a multiplicative hyperring: `a ∈ 1 ∘ a` and
`a ∈ a ∘ 1` for all `a : R`. -/
class IsHyperringIdentity (R : Type*) [HyperMul R] [One R] : Prop where
  /-- Left weak identity `a ∈ 1 ∘ a`. -/
  one_mem_hmul : ∀ a : R, a ∈ HyperMul.hmul (1 : R) a
  /-- Right weak identity `a ∈ a ∘ 1`. -/
  mem_hmul_one : ∀ a : R, a ∈ HyperMul.hmul a (1 : R)

/-- Scalar identity condition for `1 : R` in a multiplicative hyperring: `1 ∘ a = {a}` and
`a ∘ 1 = {a}` for all `a : R`. -/
class IsScalarHyperringIdentity (R : Type*) [HyperMul R] [One R] : Prop where
  /-- Left scalar identity `1 ∘ a = {a}`. -/
  one_hmul : ∀ a : R, HyperMul.hmul (1 : R) a = {a}
  /-- Right scalar identity `a ∘ 1 = {a}`. -/
  hmul_one : ∀ a : R, HyperMul.hmul a (1 : R) = {a}

/-- Strong distributivity property for a multiplicative hyperring: exact equality in left and right
distributivity. -/
class IsStrongDistributive (R : Type*) [AddCommGroup R] [MultiplicativeHyperring R] : Prop where
  /-- Left strong distributivity `a ∘ (b + c) = a ∘ b + a ∘ c`. -/
  hmul_add :
    ∀ a b c : R,
      HyperMul.hmul a (b + c) = Set.image2 (· + ·) (HyperMul.hmul a b) (HyperMul.hmul a c)
  /-- Right strong distributivity `(b + c) ∘ a = b ∘ a + c ∘ a`. -/
  add_hmul :
    ∀ a b c : R,
      HyperMul.hmul (b + c) a = Set.image2 (· + ·) (HyperMul.hmul b a) (HyperMul.hmul c a)

attribute [simp, grind =] HyperringZeroAbsorb.zero_hmul HyperringZeroAbsorb.hmul_zero
  IsScalarHyperringIdentity.one_hmul IsScalarHyperringIdentity.hmul_one

/-- Every scalar hyperring identity is a weak hyperring identity. -/
instance (priority := 100) IsScalarHyperringIdentity.toIsHyperringIdentity
    {R : Type*} [HyperMul R] [One R] [IsScalarHyperringIdentity R] : IsHyperringIdentity R where
  one_mem_hmul a := by rw [IsScalarHyperringIdentity.one_hmul]; exact Set.mem_singleton a
  mem_hmul_one a := by rw [IsScalarHyperringIdentity.hmul_one]; exact Set.mem_singleton a

namespace MultiplicativeHyperring

section Basic
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- Hypermultiplication in a `MultiplicativeHyperring` satisfies `Hyperop.IsTotal`. -/
lemma isTotal_hmul : Hyperop.IsTotal (HyperMul.hmul (R := R)) :=
  Hyperop.isTotal_iff.mpr MultiplicativeHyperring.hmul_nonempty

/-- Hypermultiplication in a `MultiplicativeHyperring` satisfies `Hyperop.IsAssoc`. -/
lemma isAssoc_hmul : Hyperop.IsAssoc (HyperMul.hmul (R := R)) :=
  Hyperop.isAssoc_iff.mpr MultiplicativeHyperring.hmul_assoc

/-- Setwise associativity `(A ∘ B) ∘ C = A ∘ (B ∘ C)` in a multiplicative hyperring. -/
theorem hmulSet_assoc (A B C : Set R) : hmulSet (hmulSet A B) C = hmulSet A (hmulSet B C) :=
  (isAssoc_hmul (R := R)).hopSet_assoc A B C

/-- Mixed left-element and setwise associativity `a ∘ (B ∘ C) = (a ∘ B) ∘ C`. -/
theorem hmulLeft_hmulSet (a : R) (B C : Set R) :
    hmulLeft a (hmulSet B C) = hmulSet (hmulLeft a B) C := by
  rw [← hmulSet_singleton_left, ← hmulSet_assoc, hmulSet_singleton_left]

/-- Mixed setwise and right-element associativity `(A ∘ B) ∘ c = A ∘ (B ∘ c)`. -/
theorem hmulRight_hmulSet (A B : Set R) (c : R) :
    hmulRight (hmulSet A B) c = hmulSet A (hmulRight B c) := by
  rw [← hmulSet_singleton_right, hmulSet_assoc, hmulSet_singleton_right]

/-- Mixed left-element and right-element associativity `a ∘ (B ∘ c) = (a ∘ B) ∘ c`. -/
theorem hmulLeft_hmulRight (a : R) (B : Set R) (c : R) :
    hmulLeft a (hmulRight B c) = hmulRight (hmulLeft a B) c := by
  rw [← hmulSet_singleton_left, ← hmulSet_singleton_right, ← hmulSet_assoc,
    hmulSet_singleton_left, hmulSet_singleton_right]

/-- The setwise hyperproduct of two nonempty sets is nonempty. -/
lemma hmulSet_nonempty {A B : Set R} (hA : A.Nonempty) (hB : B.Nonempty) :
    (hmulSet A B).Nonempty := by
  rcases hA with ⟨a, ha⟩; rcases hB with ⟨b, hb⟩
  rcases MultiplicativeHyperring.hmul_nonempty a b with ⟨z, hz⟩
  exact ⟨z, mem_hmulSet_iff.mpr ⟨a, ha, b, hb, hz⟩⟩

/-- Every positive hyperpower `hmulPowSucc x n` is nonempty. -/
lemma hmulPowSucc_nonempty (x : R) (n : ℕ) : (hmulPowSucc x n).Nonempty := by
  induction n with
  | zero => exact ⟨x, rfl⟩
  | succ n ih =>
    rw [hmulPowSucc_succ, ← hmulSet_singleton_right]
    exact hmulSet_nonempty ih ⟨x, rfl⟩

/-- Left element-to-set hypermultiplication distributes sub-additively:
`a ∘ (b + c) ⊆ a ∘ b + a ∘ c`. -/
lemma hmul_add_subset' (a b c : R) :
    HyperMul.hmul a (b + c) ⊆ HyperMul.hmul a b + HyperMul.hmul a c :=
  MultiplicativeHyperring.hmul_add_subset a b c

/-- Right set-to-element hypermultiplication distributes sub-additively:
`(b + c) ∘ a ⊆ b ∘ a + c ∘ a`. -/
lemma add_hmul_subset' (a b c : R) :
    HyperMul.hmul (b + c) a ⊆ HyperMul.hmul b a + HyperMul.hmul c a :=
  MultiplicativeHyperring.add_hmul_subset a b c

/-- Pointwise left subtraction sub-distributivity `a ∘ (b - c) ⊆ a ∘ b - a ∘ c`. -/
lemma hmul_sub_subset (a b c : R) :
    HyperMul.hmul a (b - c) ⊆ HyperMul.hmul a b - HyperMul.hmul a c := by
  rw [sub_eq_add_neg]
  intro z hz
  rcases hmul_add_subset' a b (-c) hz with ⟨u, hu, v, hv, huv⟩
  rw [MultiplicativeHyperring.hmul_neg] at hv
  rcases hv with ⟨w, hw, rfl⟩
  have hmem : u - w ∈ HyperMul.hmul a b - HyperMul.hmul a c := Set.sub_mem_sub hu hw
  rw [sub_eq_add_neg u w] at hmem
  exact huv ▸ hmem

/-- Pointwise right subtraction sub-distributivity `(b - c) ∘ a ⊆ b ∘ a - c ∘ a`. -/
lemma sub_hmul_subset (a b c : R) :
    HyperMul.hmul (b - c) a ⊆ HyperMul.hmul b a - HyperMul.hmul c a := by
  rw [sub_eq_add_neg]
  intro z hz
  rcases add_hmul_subset' a b (-c) hz with ⟨u, hu, v, hv, huv⟩
  rw [MultiplicativeHyperring.neg_hmul] at hv
  rcases hv with ⟨w, hw, rfl⟩
  have hmem : u - w ∈ HyperMul.hmul b a - HyperMul.hmul c a := Set.sub_mem_sub hu hw
  rw [sub_eq_add_neg u w] at hmem
  exact huv ▸ hmem

/-- Setwise sub-distributivity on the left: `a ∘ (B + C) ⊆ a ∘ B + a ∘ C`. -/
lemma hmulLeft_add_subset (a : R) (B C : Set R) :
    hmulLeft a (B + C) ⊆ hmulLeft a B + hmulLeft a C := by
  rintro z hz
  rcases mem_hmulLeft_iff.mp hz with ⟨_, ⟨b, hb, c, hc, rfl⟩, hzb⟩
  rcases hmul_add_subset' a b c hzb with ⟨u, hu, v, hv, rfl⟩
  exact ⟨u, mem_hmulLeft_iff.mpr ⟨b, hb, hu⟩, v, mem_hmulLeft_iff.mpr ⟨c, hc, hv⟩, rfl⟩

/-- Setwise sub-distributivity on the right: `(B + C) ∘ a ⊆ B ∘ a + C ∘ a`. -/
lemma hmulRight_add_subset (B C : Set R) (a : R) :
    hmulRight (B + C) a ⊆ hmulRight B a + hmulRight C a := by
  rintro z hz
  rcases mem_hmulRight_iff.mp hz with ⟨_, ⟨b, hb, c, hc, rfl⟩, hzb⟩
  rcases add_hmul_subset' a b c hzb with ⟨u, hu, v, hv, rfl⟩
  exact ⟨u, mem_hmulRight_iff.mpr ⟨b, hb, hu⟩, v, mem_hmulRight_iff.mpr ⟨c, hc, hv⟩, rfl⟩

/-- Left hypermultiplication commutes with negation on sets: `a ∘ (-B) = -(a ∘ B)`. -/
lemma hmulLeft_neg (a : R) (B : Set R) : hmulLeft a (-B) = -hmulLeft a B := by
  ext z; simp only [mem_hmulLeft_iff, Set.mem_neg]
  constructor
  · rintro ⟨b, hb, hzb⟩
    refine ⟨-b, hb, ?_⟩
    rw [MultiplicativeHyperring.hmul_neg]
    exact ⟨z, hzb, rfl⟩
  · rintro ⟨b, hb, hzb⟩
    refine ⟨-b, by simpa using hb, ?_⟩
    rw [MultiplicativeHyperring.hmul_neg]
    exact ⟨-z, hzb, neg_neg z⟩

/-- Right hypermultiplication commutes with negation on sets: `(-A) ∘ b = -(A ∘ b)`. -/
lemma hmulRight_neg (A : Set R) (b : R) : hmulRight (-A) b = -hmulRight A b := by
  ext z; simp only [mem_hmulRight_iff, Set.mem_neg]
  constructor
  · rintro ⟨a, ha, hza⟩
    refine ⟨-a, ha, ?_⟩
    rw [MultiplicativeHyperring.neg_hmul]
    exact ⟨z, hza, rfl⟩
  · rintro ⟨a, ha, hza⟩
    refine ⟨-a, by simpa using ha, ?_⟩
    rw [MultiplicativeHyperring.neg_hmul]
    exact ⟨-z, hza, neg_neg z⟩

/-- Right setwise negation rule for `hmulSet`: `hmulSet A (-B) = -hmulSet A B`. -/
lemma hmulSet_neg_right (A B : Set R) : hmulSet A (-B) = -hmulSet A B := by
  ext z; simp only [mem_hmulSet_iff, Set.mem_neg]
  constructor
  · rintro ⟨a, ha, b, hb, hzab⟩
    refine ⟨a, ha, -b, hb, ?_⟩
    rw [MultiplicativeHyperring.hmul_neg]
    exact ⟨z, hzab, rfl⟩
  · rintro ⟨a, ha, b, hb, hzab⟩
    refine ⟨a, ha, -b, by simpa using hb, ?_⟩
    rw [MultiplicativeHyperring.hmul_neg]
    exact ⟨-z, hzab, neg_neg z⟩

/-- Left negation rule for `hmulSet`: `hmulSet (-A) B = -hmulSet A B`. -/
lemma hmulSet_neg_left (A B : Set R) : hmulSet (-A) B = -hmulSet A B := by
  ext z; simp only [mem_hmulSet_iff, Set.mem_neg]
  constructor
  · rintro ⟨a, ha, b, hb, hzab⟩
    refine ⟨-a, ha, b, hb, ?_⟩
    rw [MultiplicativeHyperring.neg_hmul]
    exact ⟨z, hzab, rfl⟩
  · rintro ⟨a, ha, b, hb, hzab⟩
    refine ⟨-a, by simpa using ha, b, hb, ?_⟩
    rw [MultiplicativeHyperring.neg_hmul]
    exact ⟨-z, hzab, neg_neg z⟩

/-- Any multiplicative hyperring with a scalar identity `1` automatically satisfies
`HyperringZeroAbsorb` (`0 ∘ a = a ∘ 0 = {0}`). -/
instance (priority := 100) isScalarHyperringIdentity_zeroAbsorb [One R]
    [IsScalarHyperringIdentity R] : HyperringZeroAbsorb R where
  zero_hmul a := by
    have hsub : HyperMul.hmul (0 : R) a ⊆ {0} := by
      have h := sub_hmul_subset a (1 : R) 1
      rw [sub_self, IsScalarHyperringIdentity.one_hmul] at h
      intro z hz
      rcases Set.mem_sub.mp (h hz) with ⟨u, hu, v, hv, huv⟩
      rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, sub_self] at huv
      exact huv.symm
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty (0 : R) a
    have hz0 := Set.mem_singleton_iff.mp (hsub hz)
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hz0 ▸ hz))
  hmul_zero a := by
    have hsub : HyperMul.hmul a (0 : R) ⊆ {0} := by
      have h := hmul_sub_subset a (1 : R) 1
      rw [sub_self, IsScalarHyperringIdentity.hmul_one] at h
      intro z hz
      rcases Set.mem_sub.mp (h hz) with ⟨u, hu, v, hv, huv⟩
      rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, sub_self] at huv
      exact huv.symm
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty a (0 : R)
    have hz0 := Set.mem_singleton_iff.mp (hsub hz)
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hz0 ▸ hz))

/-- Hyperpowers add exponents: `hmulSet (hmulPowSucc x m) (hmulPowSucc x n) =
hmulPowSucc x (m + n + 1)`. -/
theorem hmulPowSucc_add (x : R) (m n : ℕ) :
    hmulSet (hmulPowSucc x m) (hmulPowSucc x n) = hmulPowSucc x (m + n + 1) := by
  induction n with
  | zero =>
    rw [hmulPowSucc_zero, hmulSet_singleton_right, add_zero, hmulPowSucc_succ]
  | succ n ih =>
    calc hmulSet (hmulPowSucc x m) (hmulPowSucc x (n + 1))
        = hmulSet (hmulPowSucc x m) (hmulSet (hmulPowSucc x n) {x}) := by
          rw [hmulPowSucc_succ, hmulSet_singleton_right]
      _ = hmulSet (hmulSet (hmulPowSucc x m) (hmulPowSucc x n)) {x} := by rw [← hmulSet_assoc]
      _ = hmulSet (hmulPowSucc x (m + n + 1)) {x} := by rw [ih]
      _ = hmulRight (hmulPowSucc x (m + n + 1)) x := hmulSet_singleton_right _ _
      _ = hmulPowSucc x (m + (n + 1) + 1) := by
          rw [show m + (n + 1) + 1 = m + n + 1 + 1 by omega]; rfl

/-- Positive hyperpower `hmulPowSucc x n` equals the `Hyperop.hopList` product of `n + 1`
copies of `x`. -/
theorem hmulPowSucc_eq_hopList (x : R) (n : ℕ) :
    hmulPowSucc x n = Hyperop.hopList HyperMul.hmul x (List.replicate (n + 1) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hmulPowSucc_succ, ih, List.replicate_succ]
    have hcons : ∀ (k : ℕ), Hyperop.hopList HyperMul.hmul x (List.replicate (k + 2) x) =
        hmulRight (Hyperop.hopList HyperMul.hmul x (List.replicate (k + 1) x)) x := by
      intro k
      induction k with
      | zero =>
        simp [Hyperop.hopList_cons_cons, Hyperop.hopList_singleton, hmulRight_singleton]
      | succ k hk =>
        calc Hyperop.hopList HyperMul.hmul x (List.replicate (k + 3) x)
            = hmulLeft x (Hyperop.hopList HyperMul.hmul x (List.replicate (k + 2) x)) := rfl
          _ = hmulLeft x (hmulRight (Hyperop.hopList HyperMul.hmul x
                (List.replicate (k + 1) x)) x) := by rw [hk]
          _ = hmulRight (hmulLeft x (Hyperop.hopList HyperMul.hmul x
                (List.replicate (k + 1) x))) x := hmulLeft_hmulRight _ _ _
          _ = hmulRight (Hyperop.hopList HyperMul.hmul x (List.replicate (k + 2) x)) x := rfl
    exact (hcons n).symm

/-- Left hypermultiplication by a nonempty finite sum lies in the finite sum of left
hypermultiplications. -/
theorem hmul_finsetSum_subset_of_nonempty {ι : Type*} (a : R) {s : Finset ι} (hs : s.Nonempty)
    (f : ι → R) : HyperMul.hmul a (∑ i ∈ s, f i) ⊆ ∑ i ∈ s, HyperMul.hmul a (f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    refine (hmul_add_subset' a (f i) (∑ j ∈ s, f j)).trans ?_
    exact Set.image2_subset Set.Subset.rfl ih

/-- Right hypermultiplication of a nonempty finite sum lies in the finite sum of right
hypermultiplications. -/
theorem finsetSum_hmul_subset_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → R) (a : R) : HyperMul.hmul (∑ i ∈ s, f i) a ⊆ ∑ i ∈ s, HyperMul.hmul (f i) a := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    refine (add_hmul_subset' a (f i) (∑ j ∈ s, f j)).trans ?_
    exact Set.image2_subset Set.Subset.rfl ih

/-- Under `HyperringZeroAbsorb R`, left hypermultiplication distributes sub-additively over all
finite sums (including empty sums). -/
theorem hmul_finsetSum_subset [HyperringZeroAbsorb R] {ι : Type*} (a : R) (s : Finset ι)
    (f : ι → R) : HyperMul.hmul a (∑ i ∈ s, f i) ⊆ ∑ i ∈ s, HyperMul.hmul a (f i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Set.singleton_zero]
  · exact hmul_finsetSum_subset_of_nonempty a hs f

/-- Under `HyperringZeroAbsorb R`, right hypermultiplication distributes sub-additively over all
finite sums (including empty sums). -/
theorem finsetSum_hmul_subset [HyperringZeroAbsorb R] {ι : Type*} (s : Finset ι) (f : ι → R)
    (a : R) : HyperMul.hmul (∑ i ∈ s, f i) a ⊆ ∑ i ∈ s, HyperMul.hmul (f i) a := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Set.singleton_zero]
  · exact finsetSum_hmul_subset_of_nonempty hs f a


/-- Nonemptiness of `hmulLeft a B` when `B` is nonempty. -/
lemma hmulLeft_nonempty (a : R) {B : Set R} (hB : B.Nonempty) : (hmulLeft a B).Nonempty := by
  rw [← hmulSet_singleton_left]; exact hmulSet_nonempty (Set.singleton_nonempty a) hB

/-- Nonemptiness of `hmulRight A b` when `A` is nonempty. -/
lemma hmulRight_nonempty {A : Set R} (hA : A.Nonempty) (b : R) : (hmulRight A b).Nonempty := by
  rw [← hmulSet_singleton_right]; exact hmulSet_nonempty hA (Set.singleton_nonempty b)

/-- Left-recursive identity `hmulPowSucc x (n + 1) = hmulLeft x (hmulPowSucc x n)`. -/
theorem hmulPowSucc_succ_left (x : R) (n : ℕ) :
    hmulPowSucc x (n + 1) = hmulLeft x (hmulPowSucc x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hmulPowSucc_succ, ih, ← hmulLeft_hmulRight, ← hmulPowSucc_succ, ih]

/-- Positive set hyperpower of a singleton `{a}` coincides with `hmulPowSucc a`. -/
@[simp] lemma hpowSetPos_singleton (a : R) (n : ℕ) : hpowSetPos {a} n = hmulPowSucc a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hpowSetPos_succ, hmulSet_singleton_left, ih, ← hmulPowSucc_succ_left]

/-- Power-of-set exponent addition
`hpowSetPos A (m + n + 1) = hmulSet (hpowSetPos A m) (hpowSetPos A n)`. -/
theorem hpowSetPos_add_one (A : Set R) (m n : ℕ) :
    hpowSetPos A (m + n + 1) = hmulSet (hpowSetPos A m) (hpowSetPos A n) := by
  induction m with
  | zero => simp [hpowSetPos]
  | succ m ih =>
    rw [Nat.succ_add, hpowSetPos_succ, ih, hpowSetPos_succ, hmulSet_assoc]

/-- Under `IsHyperringIdentity R`, `a ∈ B → a ∈ hmulLeft 1 B`. -/
lemma mem_hmulLeft_one [One R] [IsHyperringIdentity R] {a : R} {B : Set R} (ha : a ∈ B) :
    a ∈ hmulLeft (1 : R) B :=
  mem_hmulLeft_iff.mpr ⟨a, ha, IsHyperringIdentity.one_mem_hmul a⟩

/-- Under `IsHyperringIdentity R`, `a ∈ A → a ∈ hmulRight A 1`. -/
lemma mem_hmulRight_one [One R] [IsHyperringIdentity R] {A : Set R} {a : R} (ha : a ∈ A) :
    a ∈ hmulRight A (1 : R) :=
  mem_hmulRight_iff.mpr ⟨a, ha, IsHyperringIdentity.mem_hmul_one a⟩

/-- Under `IsHyperringIdentity R`, `A ⊆ hmulLeft 1 A`. -/
lemma subset_hmulLeft_one [One R] [IsHyperringIdentity R] (A : Set R) :
    A ⊆ hmulLeft (1 : R) A :=
  fun _ ha ↦ mem_hmulLeft_one ha

/-- Under `IsHyperringIdentity R`, `A ⊆ hmulRight A 1`. -/
lemma subset_hmulRight_one [One R] [IsHyperringIdentity R] (A : Set R) :
    A ⊆ hmulRight A (1 : R) :=
  fun _ ha ↦ mem_hmulRight_one ha

end Basic

section Comm
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

/-- Hypermultiplication in a `CommMultiplicativeHyperring` satisfies `Hyperop.IsComm`. -/
lemma isComm_hmul : Hyperop.IsComm (HyperMul.hmul (R := R)) :=
  Hyperop.isComm_iff.mpr CommMultiplicativeHyperring.hmul_comm

/-- Setwise commutativity `A ∘ B = B ∘ A` in a commutative multiplicative hyperring. -/
theorem hmulSet_comm (A B : Set R) : hmulSet A B = hmulSet B A :=
  (isComm_hmul (R := R)).hopSet_comm A B

/-- Left and right element-subset liftings coincide in a commutative multiplicative hyperring. -/
theorem hmulLeft_eq_hmulRight (a : R) (B : Set R) : hmulLeft a B = hmulRight B a := by
  rw [← hmulSet_singleton_left, hmulSet_comm, hmulSet_singleton_right]


/-- Four-fold interchange `(A ∘ B) ∘ (C ∘ D) = (A ∘ C) ∘ (B ∘ D)`. -/
theorem hmulSet_hmulSet_comm (A B C D : Set R) :
    hmulSet (hmulSet A B) (hmulSet C D) = hmulSet (hmulSet A C) (hmulSet B D) := by
  rw [hmulSet_assoc A B (hmulSet C D), ← hmulSet_assoc B C D, hmulSet_comm B C,
    hmulSet_assoc C B D, ← hmulSet_assoc A C (hmulSet B D)]

/-- Setwise hyperpower of a binary hyperproduct:
`hpowSetPos (hmul a b) n = hmulSet (hmulPowSucc a n) (hmulPowSucc b n)`. -/
theorem hpowSetPos_hmul (a b : R) (n : ℕ) :
    hpowSetPos (HyperMul.hmul a b) n = hmulSet (hmulPowSucc a n) (hmulPowSucc b n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hpowSetPos_succ, ih, hmulPowSucc_succ_left, hmulPowSucc_succ_left,
      ← hmulSet_singleton_left a, ← hmulSet_singleton_left b, hmulSet_hmulSet_comm,
      hmulSet_singleton_singleton]

end Comm

end MultiplicativeHyperring

/-! ### Section 3: Annihilators, Zero Divisors, Regular Elements, and Global Properties -/

section HyperMulOnly
variable {R : Type*} [HyperMul R]

/-- An element `r : R` is von Neumann regular (`r ∈ V(R)`) if there exists `x : R` such that
`r ∈ r^2 ∘ x`. -/
@[expose] def IsHyperRegular (r : R) : Prop := ∃ x : R, r ∈ hmulRight (HyperMul.hmul r r) x

/-- Definitional unfolding of `IsHyperRegular`. -/
lemma isHyperRegular_def (r : R) :
    IsHyperRegular r = ∃ x : R, r ∈ hmulRight (HyperMul.hmul r r) x := rfl

/-- Characterization of `IsHyperRegular`. -/
@[grind =] lemma isHyperRegular_iff {r : R} :
    IsHyperRegular r ↔ ∃ x : R, r ∈ hmulRight (HyperMul.hmul r r) x := Iff.rfl

variable (R) in
/-- The set `V(R)` of all von Neumann regular elements of `R`. -/
@[expose] def hyperRegularElements : Set R := {r : R | IsHyperRegular r}

/-- Membership characterization for `hyperRegularElements`. -/
@[simp, grind =] lemma mem_hyperRegularElements_iff {r : R} :
    r ∈ hyperRegularElements R ↔ IsHyperRegular r := Iff.rfl

/-- An element `s : R` is idempotent if `s ∈ s ∘ s`. -/
@[expose] def IsHyperIdempotent (s : R) : Prop := s ∈ HyperMul.hmul s s

/-- Characterization of `IsHyperIdempotent`. -/
@[simp, grind =] lemma isHyperIdempotent_iff {s : R} :
    IsHyperIdempotent s ↔ s ∈ HyperMul.hmul s s := Iff.rfl

end HyperMulOnly

section Elements
variable {R : Type*} [HyperMul R] [Zero R]

/-- The annihilator set `ann(x) = {y ∈ R | x ∘ y = {0}}`. -/
@[expose] def hyperAnnSet (x : R) : Set R := {y : R | HyperMul.hmul x y = ({0} : Set R)}

/-- Definitional unfolding of `hyperAnnSet`. -/
lemma hyperAnnSet_def (x : R) :
    hyperAnnSet x = {y : R | HyperMul.hmul x y = ({0} : Set R)} := rfl

/-- Membership characterization for `hyperAnnSet`. -/
@[simp, grind =] lemma mem_hyperAnnSet_iff {x y : R} :
    y ∈ hyperAnnSet x ↔ HyperMul.hmul x y = ({0} : Set R) := Iff.rfl

/-- An element `x : R` is a zero divisor (`x ∈ Z(R)`) if there exists `y ≠ 0` with
`x ∘ y = {0}`. -/
@[expose] def IsHyperZeroDivisor (x : R) : Prop :=
  ∃ y : R, y ≠ 0 ∧ HyperMul.hmul x y = ({0} : Set R)

/-- Definitional unfolding of `IsHyperZeroDivisor`. -/
lemma isHyperZeroDivisor_def (x : R) :
    IsHyperZeroDivisor x = ∃ y : R, y ≠ 0 ∧ HyperMul.hmul x y = ({0} : Set R) := rfl

/-- Characterization of `IsHyperZeroDivisor x` via `hyperAnnSet x ≠ {0}` (under zero
absorption). -/
theorem isHyperZeroDivisor_iff_hyperAnnSet_ne [HyperringZeroAbsorb R] {x : R} :
    IsHyperZeroDivisor x ↔ hyperAnnSet x ≠ ({0} : Set R) := by
  constructor
  · rintro ⟨y, hy0, hxy⟩ heq
    have hymem : y ∈ ({0} : Set R) := heq ▸ hxy
    exact hy0 (Set.mem_singleton_iff.mp hymem)
  · intro hne
    by_contra hnone
    apply hne
    ext y
    simp only [mem_hyperAnnSet_iff, Set.mem_singleton_iff]
    constructor
    · intro hxy
      by_contra hy0
      exact hnone ⟨y, hy0, hxy⟩
    · rintro rfl
      exact HyperringZeroAbsorb.hmul_zero x

/-- An element `x : R` is a non-zerodivisor if `hyperAnnSet x = {0}`. -/
@[expose] def IsHyperNonZeroDivisor (x : R) : Prop := hyperAnnSet x = ({0} : Set R)

/-- Definitional unfolding of `IsHyperNonZeroDivisor`. -/
lemma isHyperNonZeroDivisor_def (x : R) :
    IsHyperNonZeroDivisor x = (hyperAnnSet x = ({0} : Set R)) := rfl

/-- Characterization of `IsHyperNonZeroDivisor` as not being a zero divisor (under zero
absorption). -/
@[simp, grind =] theorem isHyperNonZeroDivisor_iff_not_zeroDivisor [HyperringZeroAbsorb R] {x : R} :
    IsHyperNonZeroDivisor x ↔ ¬IsHyperZeroDivisor x := by
  rw [isHyperNonZeroDivisor_def, isHyperZeroDivisor_iff_hyperAnnSet_ne, not_not]

variable (R) in
/-- The set of all zero divisors `Z(R)`. -/
@[expose] def hyperZeroDivisors : Set R :=
  {x : R | IsHyperZeroDivisor x}

/-- Membership characterization for `hyperZeroDivisors`. -/
@[simp, grind =] lemma mem_hyperZeroDivisors_iff {x : R} :
    x ∈ hyperZeroDivisors R ↔ IsHyperZeroDivisor x := Iff.rfl

variable (R) in
/-- The set of all non-zerodivisors `R \ Z(R)`. -/
@[expose] def hyperNonZeroDivisors : Set R :=
  {x : R | IsHyperNonZeroDivisor x}

/-- Membership characterization for `hyperNonZeroDivisors`. -/
@[simp, grind =] lemma mem_hyperNonZeroDivisors_iff {x : R} :
    x ∈ hyperNonZeroDivisors R ↔ IsHyperNonZeroDivisor x := Iff.rfl

/-- Zero is always von Neumann regular under `HyperringZeroAbsorb`. -/
lemma isHyperRegular_zero [HyperringZeroAbsorb R] : IsHyperRegular (0 : R) :=
  ⟨0, mem_hmulRight_iff.mpr ⟨0, by simp, by simp⟩⟩

variable (R) in
/-- An integral hyperdomain: `0 ∈ x ∘ y → x = 0 ∨ y = 0` for all `x, y : R`. -/
@[expose] def IsIntegralHyperdomain : Prop :=
  ∀ x y : R, (0 : R) ∈ HyperMul.hmul x y → x = 0 ∨ y = 0

/-- Definitional unfolding of `IsIntegralHyperdomain`. -/
lemma isIntegralHyperdomain_def :
    IsIntegralHyperdomain R = ∀ x y : R, (0 : R) ∈ HyperMul.hmul x y → x = 0 ∨ y = 0 := rfl

/-- Characterization of `IsIntegralHyperdomain`. -/
@[grind =] lemma isIntegralHyperdomain_iff :
    IsIntegralHyperdomain R ↔ ∀ x y : R, (0 : R) ∈ HyperMul.hmul x y → x = 0 ∨ y = 0 := Iff.rfl

variable (R) in
/-- A reduced multiplicative hyperring: if `x^(n+1) = {0}` for some `n : ℕ`, then `x = 0`. -/
@[expose] def IsReducedHyperring : Prop :=
  ∀ x : R, ∀ n : ℕ, hmulPowSucc x n = ({0} : Set R) → x = 0

/-- Definitional unfolding of `IsReducedHyperring`. -/
lemma isReducedHyperring_def :
    IsReducedHyperring R = ∀ x : R, ∀ n : ℕ, hmulPowSucc x n = ({0} : Set R) → x = 0 := rfl

/-- Characterization of `IsReducedHyperring`. -/
@[grind =] lemma isReducedHyperring_iff :
    IsReducedHyperring R ↔ ∀ x : R, ∀ n : ℕ, hmulPowSucc x n = ({0} : Set R) → x = 0 := Iff.rfl

end Elements

section UnitalElements
variable {R : Type*} [HyperMul R] [One R]

/-- An element `x : R` is invertible if there exists `y : R` with `1 ∈ x ∘ y` and `1 ∈ y ∘ x`. -/
@[expose] def IsHyperInvertible (x : R) : Prop :=
  ∃ y : R, (1 : R) ∈ HyperMul.hmul x y ∧ (1 : R) ∈ HyperMul.hmul y x

/-- Characterization of `IsHyperInvertible`. -/
@[grind =] lemma isHyperInvertible_iff {x : R} :
    IsHyperInvertible x ↔ ∃ y : R, (1 : R) ∈ HyperMul.hmul x y ∧ (1 : R) ∈ HyperMul.hmul y x :=
  Iff.rfl

variable (R) in
/-- A multiplicative hyperring is invertible if every nonzero element is invertible. -/
@[expose] def IsInvertibleHyperring [Zero R] : Prop :=
  ∀ x : R, x ≠ 0 → IsHyperInvertible x

/-- Characterization of `IsInvertibleHyperring`. -/
@[grind =] lemma isInvertibleHyperring_iff [Zero R] :
    IsInvertibleHyperring R ↔ ∀ x : R, x ≠ 0 → IsHyperInvertible x := Iff.rfl

end UnitalElements

/-! ### Section 4: Morphisms, Equivalences, and Subhyperrings -/

/-- Bundled inclusion homomorphism between multiplicative hyperrings: an additive group homomorphism
satisfying `f '' (x ∘ y) ⊆ f x ∘ f y`. -/
@[ext] structure HyperringInclHom (R S : Type*) [AddCommGroup R] [HyperMul R]
    [AddCommGroup S] [HyperMul S] extends R →+ S where
  /-- Multiplicative inclusion compatibility `f '' (x ∘ y) ⊆ f x ∘ f y`. -/
  image_hmul_subset' : ∀ x y : R, toFun '' HyperMul.hmul x y ⊆ HyperMul.hmul (toFun x) (toFun y)

namespace HyperringInclHom

/-- Identity inclusion homomorphism on `R`. -/
@[expose] protected def id (R : Type*) [AddCommGroup R] [HyperMul R] : HyperringInclHom R R :=
  ⟨AddMonoidHom.id R, fun _ _ ↦ by simp⟩

section Basic
variable {R S T : Type*} [AddCommGroup R] [HyperMul R] [AddCommGroup S] [HyperMul S]
  [AddCommGroup T] [HyperMul T]

/-- `FunLike` coercion for `HyperringInclHom`. -/
instance instFunLike : FunLike (HyperringInclHom R S) R S where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ => congr; exact DFunLike.coe_injective h

/-- Coercion of `toAddMonoidHom` agrees with the underlying function. -/
@[simp] lemma coe_toAddMonoidHom (f : HyperringInclHom R S) : ⇑f.toAddMonoidHom = f := rfl

/-- An inclusion homomorphism preserves zero. -/
@[simp, grind =] lemma map_zero (f : HyperringInclHom R S) : f 0 = 0 := f.toAddMonoidHom.map_zero

/-- An inclusion homomorphism preserves addition. -/
@[simp, grind =] lemma map_add (f : HyperringInclHom R S) (x y : R) : f (x + y) = f x + f y :=
  f.toAddMonoidHom.map_add x y

/-- An inclusion homomorphism preserves negation. -/
@[simp, grind =] lemma map_neg (f : HyperringInclHom R S) (x : R) : f (-x) = -f x :=
  f.toAddMonoidHom.map_neg x

/-- An inclusion homomorphism preserves subtraction. -/
@[simp, grind =] lemma map_sub (f : HyperringInclHom R S) (x y : R) : f (x - y) = f x - f y :=
  f.toAddMonoidHom.map_sub x y

/-- Evaluation of the identity inclusion homomorphism. -/
@[simp, grind =] lemma id_apply (x : R) : HyperringInclHom.id R x = x := rfl

/-- Image inclusion `f '' (x ∘ y) ⊆ f x ∘ f y`. -/
theorem image_hmul_subset (f : HyperringInclHom R S) (x y : R) :
    f '' HyperMul.hmul x y ⊆ HyperMul.hmul (f x) (f y) := f.image_hmul_subset' x y

/-- Elementwise image inclusion `z ∈ x ∘ y → f z ∈ f x ∘ f y`. -/
lemma mem_hmul_map (f : HyperringInclHom R S) {x y z : R} (hz : z ∈ HyperMul.hmul x y) :
    f z ∈ HyperMul.hmul (f x) (f y) := f.image_hmul_subset x y ⟨z, hz, rfl⟩

/-- Composition of inclusion homomorphisms. -/
@[expose] protected def comp (g : HyperringInclHom S T) (f : HyperringInclHom R S) :
    HyperringInclHom R T where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  image_hmul_subset' x y := by
    change (g ∘ f) '' HyperMul.hmul x y ⊆ HyperMul.hmul (g (f x)) (g (f y))
    rw [Set.image_comp]
    exact (Set.image_mono (f.image_hmul_subset x y)).trans (g.image_hmul_subset (f x) (f y))

/-- Evaluation of a composite inclusion homomorphism. -/
@[simp, grind =] lemma comp_apply (g : HyperringInclHom S T) (f : HyperringInclHom R S) (x : R) :
    g.comp f x = g (f x) := rfl

end Basic
end HyperringInclHom

/-- Bundled good (strong) homomorphism between multiplicative hyperrings: an additive group
homomorphism satisfying `f '' (x ∘ y) = f x ∘ f y`. -/
@[ext] structure HyperringGoodHom (R S : Type*) [AddCommGroup R] [HyperMul R]
    [AddCommGroup S] [HyperMul S] extends R →+ S where
  /-- Exact multiplicative compatibility `f '' (x ∘ y) = f x ∘ f y`. -/
  image_hmul' : ∀ x y : R, toFun '' HyperMul.hmul x y = HyperMul.hmul (toFun x) (toFun y)

namespace HyperringGoodHom

/-- Identity good homomorphism on `R`. -/
@[expose] protected def id (R : Type*) [AddCommGroup R] [HyperMul R] : HyperringGoodHom R R :=
  ⟨AddMonoidHom.id R, fun _ _ ↦ by simp⟩

section Basic
variable {R S T : Type*} [AddCommGroup R] [HyperMul R] [AddCommGroup S] [HyperMul S]
  [AddCommGroup T] [HyperMul T]

/-- `FunLike` coercion for `HyperringGoodHom`. -/
instance instFunLike : FunLike (HyperringGoodHom R S) R S where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ => congr; exact DFunLike.coe_injective h

/-- Underlying inclusion homomorphism of a good homomorphism. -/
@[expose] def toInclHom (f : HyperringGoodHom R S) : HyperringInclHom R S :=
  ⟨f.toAddMonoidHom, fun x y ↦ (f.image_hmul' x y).subset⟩

/-- Coercion of `toAddMonoidHom` agrees with the underlying function. -/
@[simp] lemma coe_toAddMonoidHom (f : HyperringGoodHom R S) : ⇑f.toAddMonoidHom = f := rfl

/-- Coercion of `toInclHom` agrees with the underlying function. -/
@[simp] lemma coe_toInclHom (f : HyperringGoodHom R S) : ⇑f.toInclHom = f := rfl

/-- A good homomorphism preserves zero. -/
@[simp, grind =] lemma map_zero (f : HyperringGoodHom R S) : f 0 = 0 := f.toAddMonoidHom.map_zero

/-- A good homomorphism preserves addition. -/
@[simp, grind =] lemma map_add (f : HyperringGoodHom R S) (x y : R) : f (x + y) = f x + f y :=
  f.toAddMonoidHom.map_add x y

/-- A good homomorphism preserves negation. -/
@[simp, grind =] lemma map_neg (f : HyperringGoodHom R S) (x : R) : f (-x) = -f x :=
  f.toAddMonoidHom.map_neg x

/-- A good homomorphism preserves subtraction. -/
@[simp, grind =] lemma map_sub (f : HyperringGoodHom R S) (x y : R) : f (x - y) = f x - f y :=
  f.toAddMonoidHom.map_sub x y

/-- Evaluation of the identity good homomorphism. -/
@[simp, grind =] lemma id_apply (x : R) : HyperringGoodHom.id R x = x := rfl

/-- Exact image preservation `f '' (x ∘ y) = f x ∘ f y` for `HyperringGoodHom`. -/
@[simp, grind =] theorem image_hmul (f : HyperringGoodHom R S) (x y : R) :
    f '' HyperMul.hmul x y = HyperMul.hmul (f x) (f y) := f.image_hmul' x y

/-- A good homomorphism commutes with setwise hypermultiplication `hmulSet`. -/
theorem image_hmulSet (f : HyperringGoodHom R S) (A B : Set R) :
    f '' hmulSet A B = hmulSet (f '' A) (f '' B) :=
  Hyperop.IsGoodHom.image_hopSet f.image_hmul A B

/-- A good homomorphism commutes with `hmulLeft`. -/
theorem image_hmulLeft (f : HyperringGoodHom R S) (x : R) (B : Set R) :
    f '' hmulLeft x B = hmulLeft (f x) (f '' B) := by
  rw [← hmulSet_singleton_left, f.image_hmulSet, Set.image_singleton, hmulSet_singleton_left]

/-- A good homomorphism commutes with `hmulRight`. -/
theorem image_hmulRight (f : HyperringGoodHom R S) (A : Set R) (y : R) :
    f '' hmulRight A y = hmulRight (f '' A) (f y) := by
  rw [← hmulSet_singleton_right, f.image_hmulSet, Set.image_singleton, hmulSet_singleton_right]

/-- A good homomorphism commutes with positive hyperpowers `hmulPowSucc`. -/
theorem image_hmulPowSucc (f : HyperringGoodHom R S) (x : R) (n : ℕ) :
    f '' hmulPowSucc x n = hmulPowSucc (f x) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [hmulPowSucc_succ, f.image_hmulRight, ih, hmulPowSucc_succ]

/-- A good homomorphism commutes with nonempty finite-list hyperproducts `Hyperop.hopList`. -/
theorem image_hopList (f : HyperringGoodHom R S) (e : R) :
    ∀ l : List R, l ≠ [] →
      f '' Hyperop.hopList HyperMul.hmul e l = Hyperop.hopList HyperMul.hmul (f e) (l.map f)
  | [], hne => absurd rfl hne
  | [x], _ => by simp
  | x :: y :: xs, _ => by
    rw [Hyperop.hopList_cons_cons, List.map_cons, List.map_cons, Hyperop.hopList_cons_cons]
    have hsub : y :: xs ≠ [] := List.cons_ne_nil y xs
    change f '' hmulLeft x (Hyperop.hopList HyperMul.hmul e (y :: xs)) =
      hmulLeft (f x) (Hyperop.hopList HyperMul.hmul (f e) (f y :: xs.map f))
    rw [f.image_hmulLeft, f.image_hopList e (y :: xs) hsub]
    rfl

/-- Composition of good homomorphisms. -/
@[expose] protected def comp (g : HyperringGoodHom S T) (f : HyperringGoodHom R S) :
    HyperringGoodHom R T where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  image_hmul' x y := by
    change (g ∘ f) '' HyperMul.hmul x y = HyperMul.hmul (g (f x)) (g (f y))
    rw [Set.image_comp, f.image_hmul, g.image_hmul]

/-- Evaluation of a composite good homomorphism. -/
@[simp, grind =] lemma comp_apply (g : HyperringGoodHom S T) (f : HyperringGoodHom R S) (x : R) :
    g.comp f x = g (f x) := rfl


/-- A good homomorphism between hyperrings with `1` is unital if `f 1 = 1`. -/
@[expose] def IsUnital [One R] [One S] (f : HyperringGoodHom R S) : Prop := f 1 = 1

end Basic
end HyperringGoodHom

/-- A subhyperring of a multiplicative hyperring `R`: an additive subgroup closed under
hypermultiplication `a ∘ b ⊆ T`. -/
@[ext] structure Subhyperring (R : Type*) [AddCommGroup R] [HyperMul R] extends AddSubgroup R where
  /-- Closure under binary hypermultiplication `a ∘ b ⊆ T`. -/
  hmul_mem' : ∀ {a b : R}, a ∈ carrier → b ∈ carrier → HyperMul.hmul a b ⊆ carrier

namespace Subhyperring
section Basic
variable {R : Type*} [AddCommGroup R] [HyperMul R]

/-- `SetLike` instance for `Subhyperring R`. -/
instance instSetLike : SetLike (Subhyperring R) R where
  coe T := T.carrier
  coe_injective := by
    intro T₁ T₂ h
    cases T₁; cases T₂; congr; exact SetLike.coe_injective h

/-- `AddSubgroupClass` instance for `Subhyperring R`. -/
instance instAddSubgroupClass : AddSubgroupClass (Subhyperring R) R where
  add_mem {T} := T.add_mem'
  zero_mem {T} := T.zero_mem'
  neg_mem {T} := T.neg_mem'

/-- Membership in `T.toAddSubgroup` coincides with membership in `T`. -/
@[simp] lemma mem_toAddSubgroup {T : Subhyperring R} {x : R} : x ∈ T.toAddSubgroup ↔ x ∈ T :=
  Iff.rfl

/-- Closure of a subhyperring under binary hypermultiplication. -/
lemma hmul_subset {T : Subhyperring R} {a b : R} (ha : a ∈ T) (hb : b ∈ T) :
    HyperMul.hmul a b ⊆ (T : Set R) := T.hmul_mem' ha hb

/-- Subhyperrings carry a canonical `HyperMul` structure. -/
instance instHyperMul (T : Subhyperring R) : HyperMul T where
  hmul a b := {z : T | (z : R) ∈ HyperMul.hmul (a : R) (b : R)}

/-- Membership characterization for `HyperMul.hmul` on a subhyperring. -/
@[simp, grind =] lemma mem_hmul_iff {T : Subhyperring R} {a b z : T} :
    z ∈ HyperMul.hmul a b ↔ (z : R) ∈ HyperMul.hmul (a : R) (b : R) := Iff.rfl

/-- Canonical inclusion map `T → R` as a good homomorphism. -/
@[expose] def subtype (T : Subhyperring R) : HyperringGoodHom T R where
  toAddMonoidHom := T.toAddSubgroup.subtype
  image_hmul' a b := by
    ext z; simp only [Set.mem_image, Subtype.exists, mem_hmul_iff]
    exact ⟨fun ⟨_, _, hzw, hweq⟩ ↦ hweq ▸ hzw,
      fun hz ↦ ⟨z, T.hmul_subset a.2 b.2 hz, hz, rfl⟩⟩

/-- Evaluation of `Subhyperring.subtype`. -/
@[simp, grind =] lemma subtype_apply (T : Subhyperring R) (x : T) : T.subtype x = x := rfl

/-- `Subhyperring.subtype` is injective. -/
lemma subtype_injective (T : Subhyperring R) : Function.Injective T.subtype :=
  Subtype.coe_injective

end Basic

section MultHyperring
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- Every subhyperring `T` of a `MultiplicativeHyperring R` is itself a
`MultiplicativeHyperring`. -/
instance instMultiplicativeHyperring (T : Subhyperring R) : MultiplicativeHyperring T where
  hmul_nonempty a b := by
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty (a : R) (b : R)
    exact ⟨⟨z, T.hmul_subset a.2 b.2 hz⟩, hz⟩
  hmul_assoc a b c := by
    ext z
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_hmul_iff]
    constructor
    · rintro ⟨u, hu, hzu⟩
      have hz' : (z : R) ∈ hmulRight (HyperMul.hmul (a : R) (b : R)) (c : R) :=
        mem_hmulRight_iff.mpr ⟨u, hu, hzu⟩
      rw [hmulRight_def, MultiplicativeHyperring.hmul_assoc, ← hmulLeft_def] at hz'
      rcases mem_hmulLeft_iff.mp hz' with ⟨v, hv, hzv⟩
      exact ⟨⟨v, T.hmul_subset b.2 c.2 hv⟩, hv, hzv⟩
    · rintro ⟨v, hv, hzv⟩
      have hz' : (z : R) ∈ hmulLeft (a : R) (HyperMul.hmul (b : R) (c : R)) :=
        mem_hmulLeft_iff.mpr ⟨v, hv, hzv⟩
      rw [hmulLeft_def, ← MultiplicativeHyperring.hmul_assoc, ← hmulRight_def] at hz'
      rcases mem_hmulRight_iff.mp hz' with ⟨u, hu, hzu⟩
      exact ⟨⟨u, T.hmul_subset a.2 b.2 hu⟩, hu, hzu⟩
  hmul_add_subset a b c z hz := by
    rcases MultiplicativeHyperring.hmul_add_subset (a : R) (b : R) (c : R) hz with
      ⟨u, hu, v, hv, huv⟩
    refine ⟨⟨u, T.hmul_subset a.2 b.2 hu⟩, hu, ⟨v, T.hmul_subset a.2 c.2 hv⟩, hv, ?_⟩
    exact Subtype.ext huv
  add_hmul_subset a b c z hz := by
    rcases MultiplicativeHyperring.add_hmul_subset (a : R) (b : R) (c : R) hz with
      ⟨u, hu, v, hv, huv⟩
    refine ⟨⟨u, T.hmul_subset b.2 a.2 hu⟩, hu, ⟨v, T.hmul_subset c.2 a.2 hv⟩, hv, ?_⟩
    exact Subtype.ext huv
  hmul_neg a b := by
    ext z; simp only [mem_hmul_iff, Set.mem_image]
    constructor
    · intro hz
      change (z : R) ∈ HyperMul.hmul (a : R) (-(b : R)) at hz
      rw [MultiplicativeHyperring.hmul_neg] at hz
      rcases hz with ⟨w, hw, hweq⟩
      exact ⟨⟨w, T.hmul_subset a.2 b.2 hw⟩, hw, Subtype.ext hweq⟩
    · rintro ⟨w, hw, hweq⟩
      change (z : R) ∈ HyperMul.hmul (a : R) (-(b : R))
      rw [MultiplicativeHyperring.hmul_neg]
      exact ⟨w.1, hw, congrArg Subtype.val hweq⟩
  neg_hmul a b := by
    ext z; simp only [mem_hmul_iff, Set.mem_image]
    constructor
    · intro hz
      change (z : R) ∈ HyperMul.hmul (-(a : R)) (b : R) at hz
      rw [MultiplicativeHyperring.neg_hmul] at hz
      rcases hz with ⟨w, hw, hweq⟩
      exact ⟨⟨w, T.hmul_subset a.2 b.2 hw⟩, hw, Subtype.ext hweq⟩
    · rintro ⟨w, hw, hweq⟩
      change (z : R) ∈ HyperMul.hmul (-(a : R)) (b : R)
      rw [MultiplicativeHyperring.neg_hmul]
      exact ⟨w.1, hw, congrArg Subtype.val hweq⟩

end MultHyperring

section CommMultHyperring
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

/-- Every subhyperring of a commutative multiplicative hyperring is commutative. -/
instance instCommMultiplicativeHyperring (T : Subhyperring R) : CommMultiplicativeHyperring T where
  hmul_comm a b := by
    ext z; simp only [mem_hmul_iff]
    rw [CommMultiplicativeHyperring.hmul_comm]

/-- A subhyperring of a zero-absorbing multiplicative hyperring inherits `HyperringZeroAbsorb`. -/
instance instHyperringZeroAbsorb (T : Subhyperring R) [HyperringZeroAbsorb R] :
    HyperringZeroAbsorb T where
  zero_hmul a := by
    ext z; simp only [mem_hmul_iff, ZeroMemClass.coe_zero, HyperringZeroAbsorb.zero_hmul,
      Set.mem_singleton_iff, Subtype.ext_iff]
  hmul_zero a := by
    ext z; simp only [mem_hmul_iff, ZeroMemClass.coe_zero, HyperringZeroAbsorb.hmul_zero,
      Set.mem_singleton_iff, Subtype.ext_iff]

end CommMultHyperring
end Subhyperring

/-! ### Section 5: Canonical Models (`DiscreteMulHyper` and `ScaledMulHyper`) -/

/-- Wrapper viewing an ordinary ring `(R, +, *)` as a multiplicative hyperring with singleton
multiplication `⟨x⟩ ∘ ⟨y⟩ = {⟨x * y⟩}`. -/
@[ext] structure DiscreteMulHyper (R : Type*) where
  /-- Underlying value in `R`. -/
  val : R

namespace DiscreteMulHyper
section Basic
variable {R : Type*}

/-- Canonical bijection `R ≃ DiscreteMulHyper R`. -/
@[expose] def equiv : R ≃ DiscreteMulHyper R :=
  ⟨DiscreteMulHyper.mk, DiscreteMulHyper.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `DiscreteMulHyper.equiv`. -/
@[simp, grind =] lemma equiv_apply (x : R) : equiv x = ⟨x⟩ := rfl

/-- Inverse evaluation of `DiscreteMulHyper.equiv`. -/
@[simp, grind =] lemma equiv_symm_apply (x : DiscreteMulHyper R) : equiv.symm x = x.val := rfl

instance instNontrivial [Nontrivial R] : Nontrivial (DiscreteMulHyper R) := equiv.symm.nontrivial
instance instZero [Zero R] : Zero (DiscreteMulHyper R) := ⟨⟨0⟩⟩
instance instOne [One R] : One (DiscreteMulHyper R) := ⟨⟨1⟩⟩
instance instAdd [Add R] : Add (DiscreteMulHyper R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg [Neg R] : Neg (DiscreteMulHyper R) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub [Sub R] : Sub (DiscreteMulHyper R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp, grind =] lemma val_zero [Zero R] : (0 : DiscreteMulHyper R).val = 0 := rfl
@[simp, grind =] lemma val_one [One R] : (1 : DiscreteMulHyper R).val = 1 := rfl
@[simp, grind =] lemma val_add [Add R] (x y : DiscreteMulHyper R) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] lemma val_neg [Neg R] (x : DiscreteMulHyper R) : (-x).val = -x.val := rfl
@[simp, grind =] lemma val_sub [Sub R] (x y : DiscreteMulHyper R) :
    (x - y).val = x.val - y.val := rfl

/-- Singleton hypermultiplication `x ∘ y = {⟨x.val * y.val⟩}` on `DiscreteMulHyper R`. -/
instance instHyperMul [Mul R] : HyperMul (DiscreteMulHyper R) :=
  ⟨fun x y ↦ {⟨x.val * y.val⟩}⟩

/-- Explicit formula for `HyperMul.hmul` on `DiscreteMulHyper R`. -/
@[simp, grind =] lemma hmul_mk [Mul R] (a b : R) :
    HyperMul.hmul (⟨a⟩ : DiscreteMulHyper R) ⟨b⟩ = {⟨a * b⟩} := rfl

/-- `AddCommGroup` instance on `DiscreteMulHyper R` inherited from `R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (DiscreteMulHyper R) where
  add_assoc a b c := DiscreteMulHyper.ext (add_assoc a.val b.val c.val)
  zero_add a := DiscreteMulHyper.ext (zero_add a.val)
  add_zero a := DiscreteMulHyper.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := DiscreteMulHyper.ext (zero_nsmul a.val)
  nsmul_succ n a := DiscreteMulHyper.ext (succ_nsmul a.val n)
  sub_eq_add_neg a b := DiscreteMulHyper.ext (sub_eq_add_neg a.val b.val)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := DiscreteMulHyper.ext (zero_zsmul a.val)
  zsmul_succ' n a := DiscreteMulHyper.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := DiscreteMulHyper.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := DiscreteMulHyper.ext (neg_add_cancel a.val)
  add_comm a b := DiscreteMulHyper.ext (add_comm a.val b.val)

/-- Every `NonUnitalRing R` induces a `MultiplicativeHyperring` on `DiscreteMulHyper R`. -/
instance instMultiplicativeHyperring [NonUnitalRing R] :
    MultiplicativeHyperring (DiscreteMulHyper R) where
  hmul_nonempty x y := ⟨⟨x.val * y.val⟩, rfl⟩
  hmul_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    ext z; simp [mul_assoc]
  hmul_add_subset a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    rintro z hz; rw [hmul_mk, Set.mem_singleton_iff] at hz
    refine ⟨⟨a * b⟩, rfl, ⟨a * c⟩, rfl, ?_⟩
    exact DiscreteMulHyper.ext (by
      change a * b + a * c = z.val; rw [← mul_add]; exact (congrArg val hz).symm)
  add_hmul_subset a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    rintro z hz; rw [hmul_mk, Set.mem_singleton_iff] at hz
    refine ⟨⟨b * a⟩, rfl, ⟨c * a⟩, rfl, ?_⟩
    exact DiscreteMulHyper.ext (by
      change b * a + c * a = z.val; rw [← add_mul]; exact (congrArg val hz).symm)
  hmul_neg a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    ext z
    change z ∈ HyperMul.hmul (⟨a⟩ : DiscreteMulHyper R) ⟨-b⟩ ↔
      z ∈ Neg.neg '' HyperMul.hmul (⟨a⟩ : DiscreteMulHyper R) ⟨b⟩
    simp [DiscreteMulHyper.ext_iff, mul_neg]
  neg_hmul a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    ext z
    change z ∈ HyperMul.hmul (⟨-a⟩ : DiscreteMulHyper R) ⟨b⟩ ↔
      z ∈ Neg.neg '' HyperMul.hmul (⟨a⟩ : DiscreteMulHyper R) ⟨b⟩
    simp [DiscreteMulHyper.ext_iff, neg_mul]

/-- Every `NonUnitalCommRing R` induces a `CommMultiplicativeHyperring` on
`DiscreteMulHyper R`. -/
instance instCommMultiplicativeHyperring [NonUnitalCommRing R] :
    CommMultiplicativeHyperring (DiscreteMulHyper R) where
  hmul_comm a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [hmul_mk, hmul_mk, mul_comm]

/-- Every `NonUnitalRing R` induces `HyperringZeroAbsorb` on `DiscreteMulHyper R`. -/
instance instHyperringZeroAbsorb [NonUnitalRing R] :
    HyperringZeroAbsorb (DiscreteMulHyper R) where
  zero_hmul a := by rcases a with ⟨a⟩; exact congrArg singleton (DiscreteMulHyper.ext (zero_mul a))
  hmul_zero a := by rcases a with ⟨a⟩; exact congrArg singleton (DiscreteMulHyper.ext (mul_zero a))

/-- Every `Ring R` induces a scalar hyperring identity `1` on `DiscreteMulHyper R`. -/
instance instIsScalarHyperringIdentity [Ring R] :
    IsScalarHyperringIdentity (DiscreteMulHyper R) where
  one_hmul a := by rcases a with ⟨a⟩; exact congrArg singleton (DiscreteMulHyper.ext (one_mul a))
  hmul_one a := by rcases a with ⟨a⟩; exact congrArg singleton (DiscreteMulHyper.ext (mul_one a))

/-- Positive hyperpower in `DiscreteMulHyper R` equals `{⟨x.val ^ (n + 1)⟩}`. -/
@[simp, grind =] lemma hmulPowSucc_mk [Monoid R] (x : R) (n : ℕ) :
    hmulPowSucc (⟨x⟩ : DiscreteMulHyper R) n = {⟨x ^ (n + 1)⟩} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hmulPowSucc_succ, ih, hmulRight_singleton, hmul_mk, ← pow_succ]

end Basic
end DiscreteMulHyper

/-- The Rota–Dasgupta scaling multiplicative hyperring `ScaledMulHyper R A` on a commutative ring
`R` determined by a nonempty subset `A : Set R`, with ordinary addition and hypermultiplication
`x ∘ y = {x * a * y | a ∈ A}`. -/
@[ext] structure ScaledMulHyper (R : Type*) (A : Set R) where
  /-- Underlying element of `R`. -/
  val : R

namespace ScaledMulHyper
section Basic
variable {R : Type*} {A : Set R}

/-- Canonical bijection `R ≃ ScaledMulHyper R A`. -/
@[expose] def equiv : R ≃ ScaledMulHyper R A :=
  ⟨ScaledMulHyper.mk, ScaledMulHyper.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `ScaledMulHyper.equiv`. -/
@[simp, grind =] lemma equiv_apply (x : R) : equiv (A := A) x = ⟨x⟩ := rfl

/-- Inverse evaluation of `ScaledMulHyper.equiv`. -/
@[simp, grind =] lemma equiv_symm_apply (x : ScaledMulHyper R A) : equiv.symm x = x.val := rfl

instance instNontrivial [Nontrivial R] : Nontrivial (ScaledMulHyper R A) := equiv.symm.nontrivial
instance instZero [Zero R] : Zero (ScaledMulHyper R A) := ⟨⟨0⟩⟩
instance instOne [One R] : One (ScaledMulHyper R A) := ⟨⟨1⟩⟩
instance instAdd [Add R] : Add (ScaledMulHyper R A) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg [Neg R] : Neg (ScaledMulHyper R A) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub [Sub R] : Sub (ScaledMulHyper R A) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp, grind =] lemma val_zero [Zero R] : (0 : ScaledMulHyper R A).val = 0 := rfl
@[simp, grind =] lemma val_one [One R] : (1 : ScaledMulHyper R A).val = 1 := rfl
@[simp, grind =] lemma val_add [Add R] (x y : ScaledMulHyper R A) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] lemma val_neg [Neg R] (x : ScaledMulHyper R A) : (-x).val = -x.val := rfl
@[simp, grind =] lemma val_sub [Sub R] (x y : ScaledMulHyper R A) :
    (x - y).val = x.val - y.val := rfl

/-- Scaling hypermultiplication `x ∘ y = {⟨x.val * a * y.val⟩ | a ∈ A}`. -/
instance instHyperMul [Mul R] : HyperMul (ScaledMulHyper R A) :=
  ⟨fun x y ↦ {z : ScaledMulHyper R A | ∃ a ∈ A, z.val = x.val * a * y.val}⟩

/-- Membership characterization for `HyperMul.hmul` in `ScaledMulHyper R A`. -/
@[grind =] lemma mem_hmul_iff [Mul R] {x y z : ScaledMulHyper R A} :
    z ∈ HyperMul.hmul x y ↔ ∃ a ∈ A, z.val = x.val * a * y.val := Iff.rfl

/-- `AddCommGroup` instance on `ScaledMulHyper R A`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (ScaledMulHyper R A) where
  add_assoc a b c := ScaledMulHyper.ext (add_assoc a.val b.val c.val)
  zero_add a := ScaledMulHyper.ext (zero_add a.val)
  add_zero a := ScaledMulHyper.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := ScaledMulHyper.ext (zero_nsmul a.val)
  nsmul_succ n a := ScaledMulHyper.ext (succ_nsmul a.val n)
  sub_eq_add_neg a b := ScaledMulHyper.ext (sub_eq_add_neg a.val b.val)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := ScaledMulHyper.ext (zero_zsmul a.val)
  zsmul_succ' n a := ScaledMulHyper.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := ScaledMulHyper.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := ScaledMulHyper.ext (neg_add_cancel a.val)
  add_comm a b := ScaledMulHyper.ext (add_comm a.val b.val)

/-- For any commutative ring `R` and nonempty subset `A : Set R`, `ScaledMulHyper R A` is a
commutative multiplicative hyperring with zero absorption. -/
instance instCommMultiplicativeHyperring [CommRing R] [hA : Nonempty A] :
    CommMultiplicativeHyperring (ScaledMulHyper R A) where
  hmul_nonempty x y := by
    rcases hA with ⟨a, ha⟩
    exact ⟨⟨x.val * a * y.val⟩, ⟨a, ha, rfl⟩⟩
  hmul_assoc x y z := by
    ext w
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_hmul_iff]
    constructor
    · rintro ⟨u, ⟨a, ha, hu⟩, b, hb, hw⟩
      refine ⟨⟨y.val * b * z.val⟩, ⟨b, hb, rfl⟩, a, ha, ?_⟩
      dsimp only at *; rw [hw, hu]
      simp only [mul_assoc]
    · rintro ⟨v, ⟨b, hb, hv⟩, a, ha, hw⟩
      refine ⟨⟨x.val * a * y.val⟩, ⟨a, ha, rfl⟩, b, hb, ?_⟩
      dsimp only at *; rw [hw, hv]
      simp only [mul_assoc]
  hmul_add_subset x y z w hw := by
    rcases hw with ⟨a, ha, hwa⟩
    refine ⟨⟨x.val * a * y.val⟩, ⟨a, ha, rfl⟩, ⟨x.val * a * z.val⟩, ⟨a, ha, rfl⟩, ?_⟩
    exact ScaledMulHyper.ext (by
      change x.val * a * y.val + x.val * a * z.val = w.val
      rw [← mul_add]; exact hwa.symm)
  add_hmul_subset x y z w hw := by
    rcases hw with ⟨a, ha, hwa⟩
    refine ⟨⟨y.val * a * x.val⟩, ⟨a, ha, rfl⟩, ⟨z.val * a * x.val⟩, ⟨a, ha, rfl⟩, ?_⟩
    exact ScaledMulHyper.ext (by
      change y.val * a * x.val + z.val * a * x.val = w.val
      change w.val = (y.val + z.val) * a * x.val at hwa
      rw [← add_mul, ← add_mul y.val z.val a]; exact hwa.symm)
  hmul_neg x y := by
    ext w; simp only [mem_hmul_iff, val_neg, Set.mem_image]
    constructor
    · rintro ⟨a, ha, hw⟩
      exact ⟨-w, ⟨a, ha, by simp [hw, mul_neg]⟩, by simp⟩
    · rintro ⟨u, ⟨a, ha, hu⟩, rfl⟩
      exact ⟨a, ha, by simp [hu, mul_neg]⟩
  neg_hmul x y := by
    ext w; simp only [mem_hmul_iff, val_neg, Set.mem_image]
    constructor
    · rintro ⟨a, ha, hw⟩
      exact ⟨-w, ⟨a, ha, by simp [hw, neg_mul]⟩, by simp⟩
    · rintro ⟨u, ⟨a, ha, hu⟩, rfl⟩
      exact ⟨a, ha, by simp [hu, neg_mul]⟩
  hmul_comm x y := by
    ext w; simp only [mem_hmul_iff]
    exact ⟨fun ⟨a, ha, hw⟩ ↦ ⟨a, ha, by rw [hw, mul_right_comm x.val a y.val, mul_comm x.val y.val,
        mul_right_comm y.val x.val a]⟩,
      fun ⟨a, ha, hw⟩ ↦ ⟨a, ha, by rw [hw, mul_right_comm y.val a x.val, mul_comm y.val x.val,
        mul_right_comm x.val y.val a]⟩⟩

/-- `ScaledMulHyper R A` absorbs zero whenever `A` is nonempty. -/
instance instHyperringZeroAbsorb [CommRing R] [hA : Nonempty A] :
    HyperringZeroAbsorb (ScaledMulHyper R A) where
  zero_hmul x := by
    ext w; simp only [mem_hmul_iff, val_zero, zero_mul, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, hw⟩; exact ScaledMulHyper.ext hw
    · rintro rfl; rcases hA with ⟨a, ha⟩; exact ⟨a, ha, rfl⟩
  hmul_zero x := by
    ext w; simp only [mem_hmul_iff, val_zero, mul_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, hw⟩; exact ScaledMulHyper.ext hw
    · rintro rfl; rcases hA with ⟨a, ha⟩; exact ⟨a, ha, rfl⟩

/-- If `1 ∈ A`, then `1` is a weak hyperring identity in `ScaledMulHyper R A`. -/
lemma isHyperringIdentity_of_one_mem [CommRing R] (h1 : (1 : R) ∈ A) :
    IsHyperringIdentity (ScaledMulHyper R A) where
  one_mem_hmul x := ⟨1, h1, by simp⟩
  mem_hmul_one x := ⟨1, h1, by simp⟩

end Basic
end ScaledMulHyper

/-! ### Section 6: Hyperring Equivalences and Nontrivial Separation Witnesses -/

/-- Bundled isomorphism of multiplicative hyperrings: an additive group equivalence `R ≃+ S`
satisfying `e '' (x ∘ y) = e x ∘ e y`. -/
@[ext] structure HyperringEquiv (R S : Type*) [AddCommGroup R] [HyperMul R]
    [AddCommGroup S] [HyperMul S] extends R ≃+ S where
  /-- Exact multiplicative preservation `e '' (x ∘ y) = e x ∘ e y`. -/
  image_hmul' : ∀ x y : R, toFun '' HyperMul.hmul x y = HyperMul.hmul (toFun x) (toFun y)

namespace HyperringEquiv

/-- Reflexive multiplicative hyperring isomorphism on `R`. -/
@[expose] protected def refl (R : Type*) [AddCommGroup R] [HyperMul R] : HyperringEquiv R R :=
  ⟨AddEquiv.refl R, fun _ _ ↦ by simp⟩

section Basic
variable {R S T : Type*} [AddCommGroup R] [HyperMul R] [AddCommGroup S] [HyperMul S]
  [AddCommGroup T] [HyperMul T]

/-- `EquivLike` instance on `HyperringEquiv`. -/
instance instEquivLike : EquivLike (HyperringEquiv R S) R S where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk e₁ _ => cases e₂ with | mk e₂ _ => congr; exact DFunLike.coe_injective h₁

/-- Underlying good homomorphism of a `HyperringEquiv`. -/
@[expose] def toGoodHom (e : HyperringEquiv R S) : HyperringGoodHom R S :=
  ⟨e.toAddEquiv.toAddMonoidHom, e.image_hmul'⟩

/-- Coercion of `toAddEquiv` agrees with the underlying function. -/
@[simp] lemma coe_toAddEquiv (e : HyperringEquiv R S) : ⇑e.toAddEquiv = e := rfl

/-- Coercion of `toGoodHom` agrees with the underlying function. -/
@[simp] lemma coe_toGoodHom (e : HyperringEquiv R S) : ⇑e.toGoodHom = e := rfl

@[simp, grind =] lemma map_zero (e : HyperringEquiv R S) : e 0 = 0 := e.toAddEquiv.map_zero
@[simp, grind =] lemma map_add (e : HyperringEquiv R S) (x y : R) : e (x + y) = e x + e y :=
  e.toAddEquiv.map_add x y
@[simp, grind =] lemma map_neg (e : HyperringEquiv R S) (x : R) : e (-x) = -e x :=
  e.toAddEquiv.map_neg x
@[simp, grind =] lemma refl_apply (x : R) : HyperringEquiv.refl R x = x := rfl
@[simp, grind =] theorem image_hmul (e : HyperringEquiv R S) (x y : R) :
    e '' HyperMul.hmul x y = HyperMul.hmul (e x) (e y) := e.image_hmul' x y

/-- Inverse multiplicative hyperring isomorphism `S ≃ R`. -/
@[expose] protected def symm (e : HyperringEquiv R S) : HyperringEquiv S R where
  toAddEquiv := e.toAddEquiv.symm
  image_hmul' x' y' := by
    have h : HyperMul.hmul x' y' =
        ⇑e '' HyperMul.hmul (e.toAddEquiv.symm x') (e.toAddEquiv.symm y') := by
      have h1 := (e.image_hmul (e.toAddEquiv.symm x') (e.toAddEquiv.symm y')).symm
      rwa [show e (e.toAddEquiv.symm x') = x' from e.toAddEquiv.apply_symm_apply x',
        show e (e.toAddEquiv.symm y') = y' from e.toAddEquiv.apply_symm_apply y'] at h1
    change ⇑e.toAddEquiv.symm '' HyperMul.hmul x' y' =
      HyperMul.hmul (e.toAddEquiv.symm x') (e.toAddEquiv.symm y')
    rw [h, ← coe_toAddEquiv]
    exact e.toAddEquiv.toEquiv.symm_image_image _

@[simp, grind =] lemma symm_apply_apply (e : HyperringEquiv R S) (x : R) : e.symm (e x) = x :=
  e.toAddEquiv.symm_apply_apply x

@[simp, grind =] lemma apply_symm_apply (e : HyperringEquiv R S) (y : S) : e (e.symm y) = y :=
  e.toAddEquiv.apply_symm_apply y

/-- Transitive composition of multiplicative hyperring isomorphisms. -/
@[expose] protected def trans (e₁ : HyperringEquiv R S) (e₂ : HyperringEquiv S T) :
    HyperringEquiv R T where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  image_hmul' x y := by
    change (e₂ ∘ e₁) '' HyperMul.hmul x y = HyperMul.hmul (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [Set.image_comp, e₁.image_hmul, e₂.image_hmul]

@[simp, grind =] lemma trans_apply (e₁ : HyperringEquiv R S) (e₂ : HyperringEquiv S T) (x : R) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

end Basic
end HyperringEquiv

/- Nontrivial genuinely multivalued commutative multiplicative hyperring witness via
`ScaledMulHyper ℤ {5, 7}` (`1 ∘ 1 = {5, 7}`). -/
example :
    ∃ (R : Type) (_ : AddCommGroup R) (hR : CommMultiplicativeHyperring R), Nontrivial R ∧
      ∃ x y : R, ∃ a b : R, a ≠ b ∧ a ∈ @HyperMul.hmul R hR.toHyperMul x y ∧
        b ∈ @HyperMul.hmul R hR.toHyperMul x y := by
  let A : Set ℤ := {5, 7}
  have _instA : Nonempty A := ⟨⟨5, by simp [A]⟩⟩
  refine ⟨ScaledMulHyper ℤ A, inferInstance, inferInstance, inferInstance, ⟨1⟩, ⟨1⟩, ⟨5⟩, ⟨7⟩,
    fun h ↦ absurd (congrArg ScaledMulHyper.val h) (by decide),
    ⟨5, by simp [A], by simp⟩, ⟨7, by simp [A], by simp⟩⟩

end PaperLib.Hyperring

end
