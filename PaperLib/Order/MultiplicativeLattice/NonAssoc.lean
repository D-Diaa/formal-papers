module

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Order.CompactlyGenerated.Basic

import TauCeti.Order.CompactlyGenerated

/-!
# Multiplicative Lattices, Derived Powers, and Frame / Quantale Bridges

This module develops the theory of (non-associative, non-commutative) multiplicative lattices:
complete lattices `(L, ≤, *)` whose multiplication distributes over arbitrary suprema on both
sides and satisfies `a * b ≤ a ⊓ b`. It also establishes the derived square-power sequence
`derivedPow c n` (`c^{(0)} = c`, `c^{(n+1)} = c^{(n)} * c^{(n)}`) and canonical bridges from
frames (`Order.InfMulLattice`) and integral quantales (`Order.IsMulLattice.ofIsQuantale`).

## Main declarations

- `Order.IsMulLattice`: typeclass mixin for complete lattices with two-sided sup-distributive
  multiplication satisfying `a * b ≤ a ⊓ b`, with `Order.isMulLattice_iff` and
  `Order.isMulLattice_def`.
- `Order.MulLattice.mul_sSup`, `Order.MulLattice.sSup_mul`, `Order.MulLattice.mul_le_inf`,
  `Order.MulLattice.mul_le_left`, `Order.MulLattice.mul_le_right`, `Order.MulLattice.mul_bot`,
  `Order.MulLattice.bot_mul`, `Order.MulLattice.mul_sup`, `Order.MulLattice.sup_mul`,
  `Order.MulLattice.mul_iSup`, `Order.MulLattice.iSup_mul`, `Order.MulLattice.mul_mono_left`,
  `Order.MulLattice.mul_mono_right`, `Order.MulLattice.mul_mono`,
  `Order.MulLattice.finset_sup_mul`, `Order.MulLattice.mul_finset_sup`: algebraic API for
  multiplicative lattices without associativity or commutativity.
- `Order.MulLattice.derivedPow`, `Order.MulLattice.derivedPow_zero`,
  `Order.MulLattice.derivedPow_succ`, `Order.MulLattice.derivedPow_antitone`,
  `Order.MulLattice.derivedPow_le_self`, `Order.MulLattice.isCompactElement_derivedPow`:
  the derived square-power sequence and its monotonicity and compactness properties.
- `Order.IsMulLattice.ofIsQuantale`: integral quantale bridge.
- `Order.InfMulLattice`, `Order.InfMulLattice.equiv`, `Order.InfMulLattice.instIsMulLattice`,
  `Order.InfMulLattice.instIsCompactlyGenerated`: multiplicative lattice structure `(L, ≤, ⊓)`
  on any `Order.Frame L`.
-/

@[expose] public section

namespace Order

/-- A (non-associative, non-commutative) multiplicative lattice is a complete lattice equipped with
a binary multiplication distributing over arbitrary suprema on both sides and satisfying
`a * b ≤ a ⊓ b`. -/
class IsMulLattice (L : Type*) [CompleteLattice L] [Mul L] : Prop where
  /-- Left multiplication distributes over arbitrary suprema. -/
  mul_sSup (a : L) (s : Set L) : a * sSup s = ⨆ b ∈ s, a * b
  /-- Right multiplication distributes over arbitrary suprema. -/
  sSup_mul (s : Set L) (b : L) : sSup s * b = ⨆ a ∈ s, a * b
  /-- The product of two elements is bounded above by their meet. -/
  mul_le_inf (a b : L) : a * b ≤ a ⊓ b

/-- Characterization of `Order.IsMulLattice L`. -/
@[grind =]
theorem isMulLattice_iff {L : Type*} [CompleteLattice L] [Mul L] :
    IsMulLattice L ↔
      (∀ (a : L) (s : Set L), a * sSup s = ⨆ b ∈ s, a * b) ∧
        (∀ (s : Set L) (b : L), sSup s * b = ⨆ a ∈ s, a * b) ∧
        (∀ a b : L, a * b ≤ a ⊓ b) :=
  ⟨fun h ↦ ⟨h.mul_sSup, h.sSup_mul, h.mul_le_inf⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Unfolding equation for `Order.IsMulLattice`. -/
theorem isMulLattice_def (L : Type*) [CompleteLattice L] [Mul L] :
    IsMulLattice L =
      ((∀ (a : L) (s : Set L), a * sSup s = ⨆ b ∈ s, a * b) ∧
        (∀ (s : Set L) (b : L), sSup s * b = ⨆ a ∈ s, a * b) ∧
        (∀ a b : L, a * b ≤ a ⊓ b)) :=
  propext isMulLattice_iff

namespace MulLattice

section Basic

variable {L : Type*} [CompleteLattice L] [Mul L] [IsMulLattice L]

/-- Left multiplication distributes over arbitrary suprema in a multiplicative lattice. -/
theorem mul_sSup (a : L) (s : Set L) : a * sSup s = ⨆ b ∈ s, a * b :=
  IsMulLattice.mul_sSup a s

/-- Right multiplication distributes over arbitrary suprema in a multiplicative lattice. -/
theorem sSup_mul (s : Set L) (b : L) : sSup s * b = ⨆ a ∈ s, a * b :=
  IsMulLattice.sSup_mul s b

/-- Every product `a * b` in a multiplicative lattice is bounded above by `a ⊓ b`. -/
theorem mul_le_inf (a b : L) : a * b ≤ a ⊓ b :=
  IsMulLattice.mul_le_inf a b

/-- Every product `a * b` in a multiplicative lattice lies below its left factor `a`. -/
theorem mul_le_left (a b : L) : a * b ≤ a :=
  (mul_le_inf a b).trans inf_le_left

/-- Every product `a * b` in a multiplicative lattice lies below its right factor `b`. -/
theorem mul_le_right (a b : L) : a * b ≤ b :=
  (mul_le_inf a b).trans inf_le_right

/-- Right multiplication by `⊥` yields `⊥`. -/
@[simp, grind =]
theorem mul_bot (a : L) : a * ⊥ = ⊥ :=
  eq_bot_iff.mpr (mul_le_right a ⊥)

/-- Left multiplication by `⊥` yields `⊥`. -/
@[simp, grind =]
theorem bot_mul (b : L) : ⊥ * b = ⊥ :=
  eq_bot_iff.mpr (mul_le_left ⊥ b)

/-- Left multiplication distributes over binary suprema. -/
theorem mul_sup (a b c : L) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [← sSup_pair, mul_sSup, iSup_pair]

/-- Right multiplication distributes over binary suprema. -/
theorem sup_mul (a b c : L) : (a ⊔ b) * c = a * c ⊔ b * c := by
  rw [← sSup_pair, sSup_mul]
  have h : (⨆ x ∈ ({a, b} : Set L), x * c) = a * c ⊔ b * c := by
    rw [iSup_insert, iSup_singleton]
  exact h

/-- Left multiplication distributes over indexed suprema. -/
theorem mul_iSup {ι : Sort*} (a : L) (f : ι → L) : a * ⨆ i, f i = ⨆ i, a * f i := by
  rw [iSup, mul_sSup, iSup_range]

/-- Right multiplication distributes over indexed suprema. -/
theorem iSup_mul {ι : Sort*} (f : ι → L) (b : L) : (⨆ i, f i) * b = ⨆ i, f i * b := by
  rw [iSup, sSup_mul, iSup_range]

/-- Multiplication is monotone in its left argument. -/
theorem mul_mono_left {a₁ a₂ : L} (ha : a₁ ≤ a₂) (b : L) : a₁ * b ≤ a₂ * b := by
  rw [← sup_of_le_right ha, sup_mul]
  exact le_sup_left

/-- Multiplication is monotone in its right argument. -/
theorem mul_mono_right (a : L) {b₁ b₂ : L} (hb : b₁ ≤ b₂) : a * b₁ ≤ a * b₂ := by
  rw [← sup_of_le_right hb, mul_sup]
  exact le_sup_left

/-- Multiplication is monotone in both arguments. -/
theorem mul_mono {a₁ a₂ b₁ b₂ : L} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ * b₁ ≤ a₂ * b₂ :=
  (mul_mono_left ha b₁).trans (mul_mono_right a₂ hb)

/-- Right multiplication distributes over finite suprema. -/
theorem finset_sup_mul {ι : Type*} (s : Finset ι) (f : ι → L) (b : L) :
    s.sup f * b = s.sup (fun i ↦ f i * b) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ s ha ih => simp [sup_mul, ih]

/-- Left multiplication distributes over finite suprema. -/
theorem mul_finset_sup {ι : Type*} (a : L) (s : Finset ι) (f : ι → L) :
    a * s.sup f = s.sup (fun i ↦ a * f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ s hi ih => simp [mul_sup, ih]

end Basic

section DerivedPow

/-- The derived square-power sequence of `c : L`: `derivedPow c 0 = c` and
`derivedPow c (n + 1) = derivedPow c n * derivedPow c n`. -/
def derivedPow {L : Type*} [Mul L] (c : L) : ℕ → L
  | 0 => c
  | n + 1 => derivedPow c n * derivedPow c n

/-- Definitional recursion equation for `Order.MulLattice.derivedPow`. -/
lemma derivedPow_def {L : Type*} [Mul L] (c : L) :
    ∀ n, derivedPow c n = match n with
      | 0 => c
      | n + 1 => derivedPow c n * derivedPow c n
  | 0 => rfl
  | _ + 1 => rfl

/-- Zero-th derived power is the element itself. -/
@[simp, grind =]
lemma derivedPow_zero {L : Type*} [Mul L] (c : L) : derivedPow c 0 = c := rfl

/-- Successor step of the derived square-power sequence. -/
@[simp, grind =]
lemma derivedPow_succ {L : Type*} [Mul L] (c : L) (n : ℕ) :
    derivedPow c (n + 1) = derivedPow c n * derivedPow c n := rfl

/-- In a multiplicative lattice, the derived square-power sequence is antitone. -/
theorem derivedPow_antitone {L : Type*} [CompleteLattice L] [Mul L] [IsMulLattice L] (c : L) :
    Antitone (derivedPow c) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [derivedPow_succ]
    exact mul_le_left _ _

/-- Every derived square power `derivedPow c n` lies below `c`. -/
theorem derivedPow_le_self {L : Type*} [CompleteLattice L] [Mul L] [IsMulLattice L]
    (c : L) (n : ℕ) : derivedPow c n ≤ c :=
  derivedPow_antitone c (Nat.zero_le n)

/-- If compact elements are closed under multiplication, every derived square power of a compact
element is compact. -/
theorem isCompactElement_derivedPow {L : Type*} [Preorder L] [Mul L] {c : L}
    (hc : IsCompactElement c)
    (hmul : ∀ {a b : L}, IsCompactElement a → IsCompactElement b → IsCompactElement (a * b))
    (n : ℕ) : IsCompactElement (derivedPow c n) := by
  induction n with
  | zero => exact hc
  | succ _ ih => exact hmul ih ih

end DerivedPow

end MulLattice

/-! ### Bridges from quantales and frames -/

/-- Any quantale satisfying `a * b ≤ a ⊓ b` (an integral quantale) is a multiplicative lattice. -/
theorem IsMulLattice.ofIsQuantale (L : Type*) [Semigroup L] [CompleteLattice L] [IsQuantale L]
    (hmul : ∀ a b : L, a * b ≤ a ⊓ b) : IsMulLattice L where
  mul_sSup := fun _ _ ↦ mul_sSup_distrib
  sSup_mul := fun _ _ ↦ sSup_mul_distrib
  mul_le_inf := hmul

/-- Wrapper equipping any frame `L` with multiplication `a * b = a ⊓ b`, turning it into a
multiplicative lattice. -/
@[ext]
structure InfMulLattice (L : Type*) where
  /-- Construct an element of `Order.InfMulLattice L` from an element of `L`. -/
  mk ::
  /-- Underlying element of `L`. -/
  val : L

namespace InfMulLattice

/-- Order-preserving bijection between `Order.InfMulLattice L` and `L`. -/
instance instLE {L : Type*} [LE L] : LE (InfMulLattice L) where
  le a b := a.val ≤ b.val

/-- Strict order on `Order.InfMulLattice L` inherited from `L`. -/
instance instLT {L : Type*} [LT L] : LT (InfMulLattice L) where
  lt a b := a.val < b.val

/-- `≤` on `Order.InfMulLattice L` unfolds to `≤` on underlying values. -/
@[simp, grind =]
lemma le_iff_val {L : Type*} [LE L] {a b : InfMulLattice L} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- `<` on `Order.InfMulLattice L` unfolds to `<` on underlying values. -/
@[simp, grind =]
lemma lt_iff_val {L : Type*} [LT L] {a b : InfMulLattice L} : a < b ↔ a.val < b.val := Iff.rfl

/-- Preorder on `Order.InfMulLattice L` inherited from `L`. -/
instance instPreorder {L : Type*} [Preorder L] : Preorder (InfMulLattice L) where
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

/-- Partial order on `Order.InfMulLattice L` inherited from `L`. -/
instance instPartialOrder {L : Type*} [PartialOrder L] : PartialOrder (InfMulLattice L) where
  le_antisymm _ _ hab hba := InfMulLattice.ext (le_antisymm hab hba)

/-- Canonical order isomorphism `Order.InfMulLattice L ≃o L`. -/
def equiv {L : Type*} [LE L] : InfMulLattice L ≃o L where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Applying `Order.InfMulLattice.equiv` extracts `.val`. -/
@[simp, grind =]
lemma equiv_apply {L : Type*} [LE L] (a : InfMulLattice L) : equiv a = a.val := rfl

/-- Applying `Order.InfMulLattice.equiv.symm` wraps a value in `Order.InfMulLattice.mk`. -/
@[simp, grind =]
lemma equiv_symm_apply {L : Type*} [LE L] (a : L) : equiv.symm a = mk a := rfl

/-- `CompleteLattice` instance on `Order.InfMulLattice L` lifted from `L`. -/
instance instCompleteLattice {L : Type*} [CompleteLattice L] :
    CompleteLattice (InfMulLattice L) where
  sup a b := mk (a.val ⊔ b.val)
  le_sup_left a b := le_sup_left (a := a.val) (b := b.val)
  le_sup_right a b := le_sup_right (a := a.val) (b := b.val)
  sup_le _ _ _ := sup_le
  inf a b := mk (a.val ⊓ b.val)
  inf_le_left a b := inf_le_left (a := a.val) (b := b.val)
  inf_le_right a b := inf_le_right (a := a.val) (b := b.val)
  le_inf _ _ _ := le_inf
  top := mk ⊤
  le_top _ := le_top
  bot := mk ⊥
  bot_le _ := bot_le
  sSup s := mk (sSup (val '' s))
  isLUB_sSup s := by
    refine ⟨fun a ha ↦ le_sSup (Set.mem_image_of_mem val ha), fun u hu ↦ sSup_le ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hu ha
  sInf s := mk (sInf (val '' s))
  isGLB_sInf s := by
    refine ⟨fun a ha ↦ sInf_le (Set.mem_image_of_mem val ha), fun l hl ↦ le_sInf ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hl ha

/-- Value of binary supremum in `Order.InfMulLattice L`. -/
@[simp]
lemma val_sup {L : Type*} [CompleteLattice L] (a b : InfMulLattice L) :
    (a ⊔ b).val = a.val ⊔ b.val := rfl

/-- Value of binary infimum in `Order.InfMulLattice L`. -/
@[simp]
lemma val_inf {L : Type*} [CompleteLattice L] (a b : InfMulLattice L) :
    (a ⊓ b).val = a.val ⊓ b.val := rfl

/-- Value of top element in `Order.InfMulLattice L`. -/
@[simp]
lemma val_top {L : Type*} [CompleteLattice L] : (⊤ : InfMulLattice L).val = ⊤ := rfl

/-- Value of bottom element in `Order.InfMulLattice L`. -/
@[simp]
lemma val_bot {L : Type*} [CompleteLattice L] : (⊥ : InfMulLattice L).val = ⊥ := rfl

/-- Value of arbitrary supremum in `Order.InfMulLattice L`. -/
@[simp]
lemma val_sSup {L : Type*} [CompleteLattice L] (s : Set (InfMulLattice L)) :
    (sSup s).val = sSup (val '' s) := rfl

/-- Value of arbitrary infimum in `Order.InfMulLattice L`. -/
@[simp]
lemma val_sInf {L : Type*} [CompleteLattice L] (s : Set (InfMulLattice L)) :
    (sInf s).val = sInf (val '' s) := rfl

/-- Multiplication on `Order.InfMulLattice L` defined as binary meet `a ⊓ b`. -/
instance instMul {L : Type*} [SemilatticeInf L] : Mul (InfMulLattice L) where
  mul a b := mk (a.val ⊓ b.val)

/-- Multiplication in `Order.InfMulLattice L` coincides with binary meet. -/
lemma mul_eq_inf {L : Type*} [CompleteLattice L] (a b : InfMulLattice L) : a * b = a ⊓ b := rfl

/-- Value of multiplication in `Order.InfMulLattice L`. -/
@[simp]
lemma val_mul {L : Type*} [SemilatticeInf L] (a b : InfMulLattice L) :
    (a * b).val = a.val ⊓ b.val := rfl

/-- Every frame `L` becomes a multiplicative lattice under `a * b = a ⊓ b`. -/
instance instIsMulLattice {L : Type*} [Frame L] : IsMulLattice (InfMulLattice L) where
  mul_sSup a s := by
    refine le_antisymm ?_ (iSup₂_le fun b hb ↦ le_inf inf_le_left (inf_le_right.trans (le_sSup hb)))
    rw [le_iff_val, val_mul, val_sSup, inf_sSup_eq]
    refine iSup₂_le ?_
    rintro _ ⟨b, hb, rfl⟩
    have hle : a * b ≤ ⨆ b ∈ s, a * b := le_iSup₂ (f := fun x _ ↦ a * x) b hb
    simpa only [le_iff_val, val_mul] using hle
  sSup_mul s b := by
    refine le_antisymm ?_ (iSup₂_le fun a ha ↦ le_inf (inf_le_left.trans (le_sSup ha)) inf_le_right)
    rw [le_iff_val, val_mul, val_sSup, inf_comm, inf_sSup_eq]
    refine iSup₂_le ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [inf_comm]
    have hle : a * b ≤ ⨆ a ∈ s, a * b := le_iSup₂ (f := fun x _ ↦ x * b) a ha
    simpa only [le_iff_val, val_mul] using hle
  mul_le_inf _ _ := le_rfl

/-- An element `a` of `Order.InfMulLattice L` is compact iff `a.val` is compact in `L`. -/
@[simp]
lemma isCompactElement_iff {L : Type*} [Preorder L] {a : InfMulLattice L} :
    IsCompactElement a ↔ IsCompactElement a.val :=
  (OrderIso.isCompactElement_iff (equiv (L := L))).symm

/-- `Order.InfMulLattice L` inherits compact generation from `L`. -/
instance instIsCompactlyGenerated {L : Type*} [CompleteLattice L] [IsCompactlyGenerated L] :
    IsCompactlyGenerated (InfMulLattice L) where
  exists_isLUB x := by
    obtain ⟨s, hs, hx⟩ := IsCompactlyGenerated.exists_isLUB x.val
    refine ⟨(equiv (L := L)).symm '' s, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact isCompactElement_iff.mpr (hs y hy)
    · exact ⟨fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hx.1 hy, fun u hu ↦ hx.2 fun y hy ↦ hu ⟨y, hy, rfl⟩⟩

/-- `Order.InfMulLattice L` inherits `WellFoundedGT` (ACC) from `L`. -/
instance instWellFoundedGT {L : Type*} [LT L] [WellFoundedGT L] :
    WellFoundedGT (InfMulLattice L) :=
  ⟨(InvImage.wf val wellFounded_gt).apply⟩

/-- `Order.InfMulLattice L` inherits finiteness from `L`. -/
instance instFinite {L : Type*} [Finite L] : Finite (InfMulLattice L) :=
  Finite.of_injective val fun _ _ h ↦ InfMulLattice.ext h

end InfMulLattice

end Order
