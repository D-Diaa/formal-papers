module

public import PaperLib.Algebra.MonoidAlgebra.SemilatticeAlgebra.FormalSum
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.ZMod.Basic

import PaperLib.Order.BooleanAlgebra.Atomic

/-!
# Semilattice Algebras, Boolean Structure over `𝔽₂`, and Unconditional Boolean Division

This module constructs the semilattice algebra `PaperLib.FormalSum.SemilatticeAlgebra R L` (`R[L]`)
of an arbitrary meet-semilattice `L` over a semiring `R`, together with its specialization
`V(L) = PaperLib.FormalSum.SemilatticeAlgebra (ZMod 2) L` over `𝔽₂` and the unconditional
closed-interval formula for linear equations `a * x = b` in any Boolean ring:

1. **Unconditional Boolean ring division**: for any `BooleanRing B` endowed with
   `BooleanRing.toBooleanAlgebra`, the equation `a * x = b` has solution set
   `Set.Icc b (a + b + 1)` unconditionally (`PaperLib.BooleanRing.mul_eq_iff_mem_Icc`,
   `PaperLib.BooleanRing.setOf_mul_eq`), and `(∃ x, a * x = b) ↔ b ≤ a ↔ b ≤ a + b + 1`.
2. **Semilattice algebras over general semirings**: `PaperLib.FormalSum.SemilatticeAlgebra R L`
   carries `NonUnitalSemiring` / `NonUnitalCommSemiring` / `NonUnitalRing` / `NonUnitalCommRing`
   structures with `of l * of m = of (l ⊓ m)`, and when `[OrderTop L]` upgrades to `Semiring` /
   `CommSemiring` / `Ring` / `CommRing` / `Algebra R` with `1 = of ⊤`, canonically isomorphic to
   `PaperLib.FormalSum.FormalSumAlgebra R (PaperLib.FormalSum.semilatticeFormalSumKernel R L)` via
   `PaperLib.FormalSum.SemilatticeAlgebra.equivFormalSumAlgebra`.
3. **Boolean ring, Boolean algebra, and support bijection over `ZMod 2`**: for any (finite or
   infinite) meet-semilattice `L`, `PaperLib.FormalSum.SemilatticeAlgebra (ZMod 2) L` satisfies
   `x + x = 0` and `x * x = x`, corresponds bijectively to `Finset L` via
   `PaperLib.FormalSum.SemilatticeAlgebra.supportEquiv` with
   `(x + y).support = x.support ∆ y.support`, satisfies the diagonal filter formula
   `PaperLib.FormalSum.SemilatticeAlgebra.coeff_of_mul_self`, and when `[OrderTop L]` carries
   global `BooleanRing` and `BooleanAlgebra` instances with `of l ≤ of m ↔ l ≤ m` and the
   multiplicative basis criterion
   `PaperLib.FormalSum.SemilatticeAlgebra.isAtom_iff_forall_of_mul_mem` for atoms.

## Main definitions

- `PaperLib.FormalSum.semilatticeFormalSumKernel`,
  `PaperLib.FormalSum.instIsCommFormalSumKernelSemilattice`: formal-sum kernel of a
  meet-semilattice.
- `PaperLib.FormalSum.SemilatticeAlgebra`, `PaperLib.FormalSum.SemilatticeAlgebra.coeff`,
  `PaperLib.FormalSum.SemilatticeAlgebra.ofFinsupp`, `PaperLib.FormalSum.SemilatticeAlgebra.single`,
  `PaperLib.FormalSum.SemilatticeAlgebra.of`, `PaperLib.FormalSum.SemilatticeAlgebra.support`,
  `PaperLib.FormalSum.SemilatticeAlgebra.equivFormalSumAlgebra`: semilattice algebra carrier and
  `FormalSumAlgebra` bridge.
- `PaperLib.FormalSum.SemilatticeAlgebra.supportEquiv`,
  `PaperLib.FormalSum.SemilatticeAlgebra.instBooleanRing`,
  `PaperLib.FormalSum.SemilatticeAlgebra.instBooleanAlgebra`: `𝔽₂` support equivalence and global
  Boolean ring/algebra structures when `[OrderTop L]`.

## Main results

- `PaperLib.BooleanRing.le_iff_mul_eq_left`, `PaperLib.BooleanRing.mul_eq_iff_mem_Icc`,
  `PaperLib.BooleanRing.setOf_mul_eq`, `PaperLib.BooleanRing.le_add_add_one_iff_le`,
  `PaperLib.BooleanRing.exists_mul_eq_iff_le_add_add_one`,
  `PaperLib.BooleanRing.exists_mul_eq_iff_le`: unconditional Boolean division theorem.
- `PaperLib.FormalSum.SemilatticeAlgebra.support_add`,
  `PaperLib.FormalSum.SemilatticeAlgebra.coeff_of_mul_self`,
  `PaperLib.FormalSum.SemilatticeAlgebra.eq_zero_of_forall_coeff_of_mul_self_eq_zero`: symmetric
  difference support rule and diagonal filter vanishing criterion.
- `PaperLib.FormalSum.SemilatticeAlgebra.of_le_of_iff`,
  `PaperLib.FormalSum.SemilatticeAlgebra.mul_eq_iff_mem_Icc`,
  `PaperLib.FormalSum.SemilatticeAlgebra.isAtom_iff_forall_of_mul_mem`: order embedding, Boolean
  division in `V(L)`, and multiplicative atom basis criterion.

## References

- R. Gilmer, *Commutative Semigroup Rings*, University of Chicago Press, Chicago, 1984.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511946.001.0001`.
- L. Solomon, *The Burnside algebra of a finite group*, J. Combinatorial Theory **2** (1967),
  no. 4, 603–615, `doi:10.1016/s0021-9800(67)80064-4`.

## Tags

semilattice algebra, Boolean ring, Boolean division, monoid algebra, semigroup ring
-/

public section

open scoped symmDiff

/-! ### Unconditional division interval in a Boolean ring -/

namespace PaperLib.BooleanRing

section Division

open scoped BooleanAlgebraOfBooleanRing

variable {B : Type*} [BooleanRing B]

/-- In a Boolean ring viewed as a Boolean algebra via `BooleanRing.toBooleanAlgebra`, `x ≤ y`
holds if and only if `x * y = x`. -/
theorem le_iff_mul_eq_left {x y : B} : x ≤ y ↔ x * y = x := by
  rw [← inf_eq_left]; rfl

/-- **Boolean division theorem**: in any `BooleanRing B` endowed with
`BooleanRing.toBooleanAlgebra`, an element `x` satisfies `a * x = b` if and only if
`x ∈ Set.Icc b (a + b + 1)` (unconditionally for all `a, b : B`). -/
theorem mul_eq_iff_mem_Icc {a b x : B} : a * x = b ↔ x ∈ Set.Icc b (a + b + 1) := by
  rw [Set.mem_Icc, le_iff_mul_eq_left, le_iff_mul_eq_left]
  refine ⟨fun h ↦ ?_, fun ⟨hbx, hxu⟩ ↦ ?_⟩
  · have hbx : b * x = b := by rw [← h, mul_assoc, _root_.BooleanRing.mul_self]
    refine ⟨hbx, ?_⟩
    calc
      x * (a + b + 1) = a * x + b * x + x := by
        rw [mul_add, mul_add, mul_comm x a, mul_comm x b, mul_one]
      _ = x := by rw [h, hbx, _root_.BooleanRing.add_self, zero_add]
  · have h1 : a * x + b + x = x := by
      calc
        a * x + b + x = x * a + x * b + x * 1 := by rw [mul_comm a x, mul_comm x b, hbx, mul_one]
        _ = x * (a + b + 1) := by rw [← mul_add, ← mul_add]
        _ = x := hxu
    have h2 : a * x + b = 0 := by
      calc
        a * x + b = (a * x + b + x) + x := by rw [add_assoc, _root_.BooleanRing.add_self, add_zero]
        _ = 0 := by rw [h1, _root_.BooleanRing.add_self]
    exact (_root_.BooleanRing.add_eq_zero' (a * x) b).mp h2

/-- Unconditional solution-set identity `{x : B | a * x = b} = Set.Icc b (a + b + 1)` in any
Boolean ring `B`. -/
theorem setOf_mul_eq (a b : B) : {x : B | a * x = b} = Set.Icc b (a + b + 1) :=
  Set.ext fun _ ↦ mul_eq_iff_mem_Icc

/-- In any Boolean ring `B`, `b ≤ a + b + 1` holds if and only if `b ≤ a`. -/
theorem le_add_add_one_iff_le {a b : B} : b ≤ a + b + 1 ↔ b ≤ a := by
  rw [le_iff_mul_eq_left, le_iff_mul_eq_left, mul_add, mul_add, _root_.BooleanRing.mul_self,
    mul_one, add_assoc, _root_.BooleanRing.add_self, add_zero]

/-- In any Boolean ring `B`, `a * x = b` is solvable if and only if `b ≤ a + b + 1`. -/
theorem exists_mul_eq_iff_le_add_add_one {a b : B} : (∃ x : B, a * x = b) ↔ b ≤ a + b + 1 := by
  simp_rw [mul_eq_iff_mem_Icc, Set.mem_Icc]
  exact ⟨fun ⟨_, hbx, hxu⟩ ↦ hbx.trans hxu, fun h ↦ ⟨b, le_rfl, h⟩⟩

/-- In any Boolean ring `B`, `a * x = b` is solvable if and only if `b ≤ a`. -/
theorem exists_mul_eq_iff_le {a b : B} : (∃ x : B, a * x = b) ↔ b ≤ a :=
  exists_mul_eq_iff_le_add_add_one.trans le_add_add_one_iff_le

end Division

end PaperLib.BooleanRing

/-! ### Semilattice algebras over general semirings -/

namespace PaperLib.FormalSum

/-- Formal-sum multiplication kernel `(l, m) ↦ Finsupp.single (l ⊓ m) 1` of a meet-semilattice. -/
@[expose] noncomputable def semilatticeFormalSumKernel (R L : Type*) [Semiring R]
    [SemilatticeInf L] :
    L → L → (L →₀ R) := fun l m ↦ Finsupp.single (l ⊓ m) 1

lemma semilatticeFormalSumKernel_def (R L : Type*) [Semiring R] [SemilatticeInf L] :
    semilatticeFormalSumKernel R L = fun l m ↦ Finsupp.single (l ⊓ m) 1 := rfl

@[simp, grind =] theorem semilatticeFormalSumKernel_apply (R L : Type*) [Semiring R]
    [SemilatticeInf L] (l m : L) :
    semilatticeFormalSumKernel R L l m = Finsupp.single (l ⊓ m) 1 := rfl

/-- When `L` has a greatest element `⊤`, `semilatticeFormalSumKernel R L` is a commutative formal
sum kernel. -/
instance instIsCommFormalSumKernelSemilattice (R L : Type*) [CommSemiring R]
    [SemilatticeInf L] [OrderTop L] :
    IsCommFormalSumKernel (semilatticeFormalSumKernel R L) where
  comm _ _ := by simp [inf_comm]
  exists_id := ⟨⊤, fun _ ↦ by simp⟩
  assoc_sum l m i _ := by
    simp only [semilatticeFormalSumKernel_apply]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      inf_assoc, inf_comm l (m ⊓ i)]

/-- The semilattice algebra `R[L]` on finitely supported functions `L →₀ R` with multiplication
extending `of l * of m = of (l ⊓ m)`. -/
@[ext]
structure SemilatticeAlgebra (R : Type*) (L : Type*) [Semiring R] [SemilatticeInf L] where
  /-- Underlying finitely supported coefficient function `L →₀ R`. -/
  toFinsupp : L →₀ R

namespace SemilatticeAlgebra

section Semiring

variable {R L : Type*} [Semiring R] [SemilatticeInf L]

/-- Injectivity of `toFinsupp` on `SemilatticeAlgebra R L`. -/
theorem toFinsupp_injective : Function.Injective (toFinsupp (R := R) (L := L))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Coordinate of `x : SemilatticeAlgebra R L` at `l : L`. -/
@[expose] def coeff (x : SemilatticeAlgebra R L) (l : L) : R := x.toFinsupp l

lemma coeff_def (x : SemilatticeAlgebra R L) (l : L) : x.coeff l = x.toFinsupp l := rfl

/-- Coordinatewise extensionality for `SemilatticeAlgebra R L`. -/
theorem ext_coeff {x y : SemilatticeAlgebra R L} (h : ∀ l : L, x.coeff l = y.coeff l) : x = y :=
  toFinsupp_injective (Finsupp.ext h)

/-- Construct an element of `SemilatticeAlgebra R L` from `f : L →₀ R`. -/
@[expose] def ofFinsupp (f : L →₀ R) : SemilatticeAlgebra R L := ⟨f⟩

lemma ofFinsupp_def (f : L →₀ R) : ofFinsupp f = ⟨f⟩ := rfl

@[simp, grind =] theorem toFinsupp_ofFinsupp (f : L →₀ R) : (ofFinsupp f).toFinsupp = f := rfl

@[simp, grind =] theorem ofFinsupp_toFinsupp (x : SemilatticeAlgebra R L) :
    ofFinsupp x.toFinsupp = x := rfl

@[simp, grind =] theorem coeff_ofFinsupp (f : L →₀ R) (l : L) : (ofFinsupp f).coeff l = f l := rfl

/-- Scalar-weighted basis element `r · e_l` in `SemilatticeAlgebra R L`. -/
@[expose] noncomputable def single (l : L) (r : R) : SemilatticeAlgebra R L := ⟨Finsupp.single l r⟩

lemma single_def (l : L) (r : R) : single l r = ⟨Finsupp.single l r⟩ := rfl

@[simp, grind =] theorem toFinsupp_single (l : L) (r : R) :
    (single l r).toFinsupp = Finsupp.single l r := rfl

/-- Unit basis vector `e_l = 1 · l` in `SemilatticeAlgebra R L`. -/
@[expose] noncomputable def of (l : L) : SemilatticeAlgebra R L := ⟨Finsupp.single l 1⟩

lemma of_def (l : L) : of (R := R) l = ⟨Finsupp.single l 1⟩ := rfl

theorem single_one_eq_of (l : L) : single l (1 : R) = of l := rfl

@[simp, grind =] theorem toFinsupp_of (l : L) :
    (of (R := R) l).toFinsupp = Finsupp.single l 1 := rfl

@[simp, grind =] theorem coeff_of_self (l : L) : (of (R := R) l).coeff l = 1 :=
  Finsupp.single_eq_same

@[simp, grind =] theorem coeff_of [DecidableEq L] (l m : L) :
    (of (R := R) l).coeff m = if l = m then 1 else 0 := Finsupp.single_apply

theorem coeff_of_of_ne {l m : L} (h : l ≠ m) : (of (R := R) l).coeff m = 0 :=
  Finsupp.single_eq_of_ne h.symm

@[simp, grind =] theorem of_inj [Nontrivial R] {l m : L} : of (R := R) l = of m ↔ l = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  have h1 := congrArg (fun x ↦ x.coeff l) h
  rw [coeff_of_self, coeff_of_of_ne (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- Finite support `{l ∈ L | x.coeff l ≠ 0}` of `x : SemilatticeAlgebra R L`. -/
@[expose] def support (x : SemilatticeAlgebra R L) : Finset L := x.toFinsupp.support

lemma support_def (x : SemilatticeAlgebra R L) : x.support = x.toFinsupp.support := rfl

@[simp, grind =] theorem mem_support_iff {x : SemilatticeAlgebra R L} {l : L} :
    l ∈ x.support ↔ x.coeff l ≠ 0 := Finsupp.mem_support_iff

@[simp, grind =] theorem support_of [Nontrivial R] (l : L) : (of (R := R) l).support = {l} := by
  ext m; rw [mem_support_iff, Finset.mem_singleton]
  by_cases h : m = l
  · subst h; rw [coeff_of_self]; exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩
  · rw [coeff_of_of_ne (Ne.symm h)]; simp [h]

/-- Pointwise `AddCommMonoid` structure on `SemilatticeAlgebra R L`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (SemilatticeAlgebra R L) where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc x y z := toFinsupp_injective (add_assoc x.toFinsupp y.toFinsupp z.toFinsupp)
  zero_add x := toFinsupp_injective (zero_add x.toFinsupp)
  add_zero x := toFinsupp_injective (add_zero x.toFinsupp)
  nsmul_zero x := toFinsupp_injective (zero_smul ℕ x.toFinsupp)
  nsmul_succ n x := toFinsupp_injective (succ_nsmul x.toFinsupp n)
  add_comm x y := toFinsupp_injective (add_comm x.toFinsupp y.toFinsupp)

@[simp, grind =] theorem toFinsupp_zero : (0 : SemilatticeAlgebra R L).toFinsupp = 0 := rfl

@[simp, grind =] theorem toFinsupp_add (x y : SemilatticeAlgebra R L) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_nsmul (n : ℕ) (x : SemilatticeAlgebra R L) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl

@[simp, grind =] theorem coeff_zero (l : L) : (0 : SemilatticeAlgebra R L).coeff l = 0 := rfl

@[simp, grind =] theorem coeff_add (x y : SemilatticeAlgebra R L) (l : L) :
    (x + y).coeff l = x.coeff l + y.coeff l := rfl

@[simp, grind =] theorem coeff_nsmul (n : ℕ) (x : SemilatticeAlgebra R L) (l : L) :
    (n • x).coeff l = n • x.coeff l := rfl

@[simp] theorem of_ne_zero [Nontrivial R] (l : L) : of (R := R) l ≠ 0 := fun h ↦
  one_ne_zero (α := R) (by simpa using congrArg (fun x ↦ x.coeff l) h)

@[simp, grind =] theorem support_zero : (0 : SemilatticeAlgebra R L).support = ∅ :=
  Finsupp.support_zero

@[simp, grind =] theorem support_eq_empty {x : SemilatticeAlgebra R L} :
    x.support = ∅ ↔ x = 0 :=
  ⟨fun h ↦ toFinsupp_injective (Finsupp.support_eq_empty.mp h), fun h ↦ h ▸ support_zero⟩

@[simp, grind =] theorem toFinsupp_sum {ι : Type*} (s : Finset ι)
    (f : ι → SemilatticeAlgebra R L) : (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp, grind =] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SemilatticeAlgebra R L)
    (l : L) : (∑ i ∈ s, f i).coeff l = ∑ i ∈ s, (f i).coeff l := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Left `R`-module structure on `SemilatticeAlgebra R L`. -/
noncomputable instance instModule : Module R (SemilatticeAlgebra R L) where
  smul r x := ⟨r • x.toFinsupp⟩
  one_smul x := toFinsupp_injective (one_smul R x.toFinsupp)
  mul_smul r s x := toFinsupp_injective (mul_smul r s x.toFinsupp)
  smul_zero r := toFinsupp_injective (smul_zero r)
  smul_add r x y := toFinsupp_injective (smul_add r x.toFinsupp y.toFinsupp)
  add_smul r s x := toFinsupp_injective (add_smul r s x.toFinsupp)
  zero_smul x := toFinsupp_injective (zero_smul R x.toFinsupp)

@[simp, grind =] theorem toFinsupp_smul (r : R) (x : SemilatticeAlgebra R L) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

@[simp, grind =] theorem coeff_smul (r : R) (x : SemilatticeAlgebra R L) (l : L) :
    (r • x).coeff l = r * x.coeff l := rfl

@[simp, grind =] theorem smul_of (r : R) (l : L) : r • of (R := R) l = single l r :=
  ext_coeff fun _ ↦ by simp [coeff_def, of_def, single_def]

/-- Bilinear meet-convolution multiplication on `SemilatticeAlgebra R L`. -/
noncomputable instance instMul : Mul (SemilatticeAlgebra R L) where
  mul x y :=
    ⟨x.toFinsupp.sum fun l rl ↦ y.toFinsupp.sum fun m rm ↦ Finsupp.single (l ⊓ m) (rl * rm)⟩

theorem mul_def (x y : SemilatticeAlgebra R L) :
    x * y =
      ⟨x.toFinsupp.sum fun l rl ↦ y.toFinsupp.sum fun m rm ↦ Finsupp.single (l ⊓ m) (rl * rm)⟩ :=
  rfl

@[simp, grind =] theorem toFinsupp_mul (x y : SemilatticeAlgebra R L) :
    (x * y).toFinsupp =
      x.toFinsupp.sum fun l rl ↦ y.toFinsupp.sum fun m rm ↦ Finsupp.single (l ⊓ m) (rl * rm) :=
  rfl

@[simp, grind =] theorem single_mul_single (l m : L) (r s : R) :
    single l r * single m s = single (l ⊓ m) (r * s) :=
  toFinsupp_injective <| by
    rw [toFinsupp_mul, toFinsupp_single, toFinsupp_single, toFinsupp_single,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- Basis multiplication rule `e_l * e_m = e_{l ⊓ m}` in `SemilatticeAlgebra R L`. -/
@[simp, grind =] theorem of_mul_of (l m : L) : of (R := R) l * of m = of (l ⊓ m) := by
  rw [← single_one_eq_of, ← single_one_eq_of, single_mul_single, one_mul, single_one_eq_of]

/-- `NonUnitalNonAssocSemiring` structure on `SemilatticeAlgebra R L`. -/
noncomputable instance instNonUnitalNonAssocSemiring :
    NonUnitalNonAssocSemiring (SemilatticeAlgebra R L) where
  __ := instAddCommMonoid
  __ := instMul
  left_distrib x y₁ y₂ := toFinsupp_injective <| by
    rw [toFinsupp_mul, toFinsupp_add, toFinsupp_add, toFinsupp_mul, toFinsupp_mul,
      ← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by
      rw [mul_add, Finsupp.single_add]
  right_distrib x₁ x₂ y := toFinsupp_injective <| by
    rw [toFinsupp_mul, toFinsupp_add, toFinsupp_add, toFinsupp_mul, toFinsupp_mul]
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
    rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, Finsupp.single_add]
  zero_mul _ := toFinsupp_injective (by simp)
  mul_zero _ := toFinsupp_injective (by simp)

/-- `SemilatticeAlgebra R L` is a `NonUnitalSemiring` for any semiring `R` and meet-semilattice
`L`. -/
noncomputable instance instNonUnitalSemiring : NonUnitalSemiring (SemilatticeAlgebra R L) where
  __ := instNonUnitalNonAssocSemiring
  mul_assoc x y z := by
    rcases x with ⟨fx⟩; rcases y with ⟨fy⟩; rcases z with ⟨fz⟩
    change (ofFinsupp fx * ofFinsupp fy) * ofFinsupp fz =
      ofFinsupp fx * (ofFinsupp fy * ofFinsupp fz)
    induction fx using Finsupp.induction_linear with
    | zero =>
      change (0 * ofFinsupp fy) * ofFinsupp fz = 0 * (ofFinsupp fy * ofFinsupp fz); simp
    | add f₁ f₂ ih₁ ih₂ =>
      have h : ofFinsupp (f₁ + f₂) = ofFinsupp f₁ + ofFinsupp f₂ := rfl
      rw [h, add_mul, add_mul, ih₁, ih₂, ← add_mul]
    | single l r =>
      induction fy using Finsupp.induction_linear with
      | zero =>
        change (single l r * 0) * ofFinsupp fz = single l r * (0 * ofFinsupp fz); simp
      | add g₁ g₂ ihg₁ ihg₂ =>
        have h : ofFinsupp (g₁ + g₂) = ofFinsupp g₁ + ofFinsupp g₂ := rfl
        rw [h, mul_add, add_mul, ihg₁, ihg₂, add_mul, mul_add]
      | single m s =>
        induction fz using Finsupp.induction_linear with
        | zero =>
          change (single l r * single m s) * 0 = single l r * (single m s * 0); simp
        | add h₁ h₂ ihh₁ ihh₂ =>
          have h : ofFinsupp (h₁ + h₂) = ofFinsupp h₁ + ofFinsupp h₂ := rfl
          rw [h, mul_add, ihh₁, ihh₂, mul_add, mul_add]
        | single n t =>
          change (single l r * single m s) * single n t =
            single l r * (single m s * single n t)
          rw [single_mul_single, single_mul_single, single_mul_single, single_mul_single,
            inf_assoc, mul_assoc]

/-- Left scalar compatibility `(r • x) * y = r • (x * y)` in `SemilatticeAlgebra R L`. -/
theorem smul_mul_assoc (r : R) (x y : SemilatticeAlgebra R L) : (r • x) * y = r • (x * y) :=
  toFinsupp_injective <| by
    rw [toFinsupp_mul, toFinsupp_smul, toFinsupp_smul, toFinsupp_mul, Finsupp.smul_sum,
      Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    refine Finsupp.sum_congr fun _ _ ↦ ?_
    rw [Finsupp.smul_sum]; refine Finsupp.sum_congr fun _ _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]

instance instIsScalarTower :
    IsScalarTower R (SemilatticeAlgebra R L) (SemilatticeAlgebra R L) := ⟨smul_mul_assoc⟩

end Semiring

section CommSemiring

variable {R L : Type*} [CommSemiring R] [SemilatticeInf L]

/-- `SemilatticeAlgebra R L` is a `NonUnitalCommSemiring` over any commutative semiring `R`. -/
noncomputable instance instNonUnitalCommSemiring :
    NonUnitalCommSemiring (SemilatticeAlgebra R L) where
  __ := instNonUnitalSemiring
  mul_comm x y := toFinsupp_injective <| by
    rw [toFinsupp_mul, toFinsupp_mul, Finsupp.sum_comm]
    exact Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_congr fun _ _ ↦ by rw [inf_comm, mul_comm]

/-- Right scalar compatibility `x * (r • y) = r • (x * y)` over a commutative semiring `R`. -/
theorem mul_smul_comm (r : R) (x y : SemilatticeAlgebra R L) : x * (r • y) = r • (x * y) := by
  rw [mul_comm, smul_mul_assoc, mul_comm]

instance instSMulCommClass :
    SMulCommClass R (SemilatticeAlgebra R L) (SemilatticeAlgebra R L) :=
  ⟨fun r x y ↦ (mul_smul_comm r x y).symm⟩

end CommSemiring

section Ring

variable {R L : Type*} [Ring R] [SemilatticeInf L]

/-- Pointwise `AddCommGroup` structure on `SemilatticeAlgebra R L` when `R` is a ring. -/
noncomputable instance instAddCommGroup : AddCommGroup (SemilatticeAlgebra R L) where
  __ := instAddCommMonoid
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩
  sub_eq_add_neg x y := toFinsupp_injective (sub_eq_add_neg x.toFinsupp y.toFinsupp)
  zsmul_zero' x := toFinsupp_injective (zero_smul ℤ x.toFinsupp)
  zsmul_succ' n x := toFinsupp_injective (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := toFinsupp_injective (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel x := toFinsupp_injective (neg_add_cancel x.toFinsupp)

@[simp, grind =] theorem toFinsupp_neg (x : SemilatticeAlgebra R L) :
    (-x).toFinsupp = -x.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_sub (x y : SemilatticeAlgebra R L) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

@[simp, grind =] theorem coeff_neg (x : SemilatticeAlgebra R L) (l : L) :
    (-x).coeff l = -x.coeff l := rfl

@[simp, grind =] theorem coeff_sub (x y : SemilatticeAlgebra R L) (l : L) :
    (x - y).coeff l = x.coeff l - y.coeff l := rfl

/-- `SemilatticeAlgebra R L` is a `NonUnitalRing` when `R` is a ring. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (SemilatticeAlgebra R L) where
  __ := instNonUnitalSemiring
  __ := instAddCommGroup

end Ring

/-- `SemilatticeAlgebra R L` is a `NonUnitalCommRing` when `R` is a commutative ring. -/
noncomputable instance instNonUnitalCommRing {R L : Type*} [CommRing R] [SemilatticeInf L] :
    NonUnitalCommRing (SemilatticeAlgebra R L) where
  __ := instNonUnitalRing
  mul_comm := instNonUnitalCommSemiring.mul_comm

section OrderTop

variable {R L : Type*} [Semiring R] [SemilatticeInf L] [OrderTop L]

/-- Multiplicative identity `1 = of ⊤` on `SemilatticeAlgebra R L` when `[OrderTop L]`. -/
noncomputable instance instOne : One (SemilatticeAlgebra R L) where one := of ⊤

theorem one_def : (1 : SemilatticeAlgebra R L) = of ⊤ := rfl

@[simp, grind =] theorem toFinsupp_one :
    (1 : SemilatticeAlgebra R L).toFinsupp = Finsupp.single ⊤ 1 := rfl

/-- Unital `Semiring` structure on `SemilatticeAlgebra R L` when `[OrderTop L]`. -/
noncomputable instance instSemiring : Semiring (SemilatticeAlgebra R L) where
  __ := instNonUnitalSemiring
  __ := instOne
  one_mul x := toFinsupp_injective <| by
    rw [toFinsupp_mul, toFinsupp_one, Finsupp.sum_single_index (by simp)]
    simp only [top_inf_eq, one_mul]; exact x.toFinsupp.sum_single
  mul_one x := toFinsupp_injective <| by
    rw [toFinsupp_mul, toFinsupp_one]; conv_rhs => rw [← x.toFinsupp.sum_single]
    exact Finsupp.sum_congr fun _ _ ↦ by
      rw [Finsupp.sum_single_index (by simp), inf_top_eq, mul_one]

end OrderTop

section CommOrderTop

variable {R L : Type*} [CommSemiring R] [SemilatticeInf L] [OrderTop L]

/-- Unital `CommSemiring` structure on `SemilatticeAlgebra R L` when `[OrderTop L]`. -/
noncomputable instance instCommSemiring : CommSemiring (SemilatticeAlgebra R L) where
  __ := instSemiring
  mul_comm := instNonUnitalCommSemiring.mul_comm

/-- Canonical `R`-algebra structure on `SemilatticeAlgebra R L` when `[OrderTop L]`. -/
noncomputable instance instAlgebra : Algebra R (SemilatticeAlgebra R L) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

variable (R L) in
/-- Canonical ring isomorphism between `SemilatticeAlgebra R L` (when `[OrderTop L]`) and
`FormalSumAlgebra R (semilatticeFormalSumKernel R L)`. -/
noncomputable def equivFormalSumAlgebra :
    SemilatticeAlgebra R L ≃+* FormalSumAlgebra R (semilatticeFormalSumKernel R L) where
  toFun x := ⟨x.toFinsupp⟩
  invFun y := ⟨y.toFinsupp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := FormalSumAlgebra.toFinsupp_injective <| by
    rw [FormalSumAlgebra.toFinsupp_mul]
    change x.toFinsupp.sum (fun l rl ↦ y.toFinsupp.sum fun m rm ↦ Finsupp.single (l ⊓ m) (rl * rm))
      = _
    simp only [semilatticeFormalSumKernel_apply, Finsupp.smul_single, smul_eq_mul, mul_one]

variable (R L) in
lemma equivFormalSumAlgebra_def (x : SemilatticeAlgebra R L) :
    (equivFormalSumAlgebra R L x).toFinsupp = x.toFinsupp := by rfl

variable (R L) in
@[simp, grind =] theorem toFinsupp_equivFormalSumAlgebra (x : SemilatticeAlgebra R L) :
    (equivFormalSumAlgebra R L x).toFinsupp = x.toFinsupp := by rfl

variable (R L) in
@[simp, grind =] theorem equivFormalSumAlgebra_of (l : L) :
    equivFormalSumAlgebra R L (of l) = FormalSumAlgebra.single l := by rfl

end CommOrderTop

/-- Unital `Ring` structure on `SemilatticeAlgebra R L` when `[Ring R]` and `[OrderTop L]`. -/
noncomputable instance instRing {R L : Type*} [Ring R] [SemilatticeInf L] [OrderTop L] :
    Ring (SemilatticeAlgebra R L) where
  __ := instSemiring
  __ := instNonUnitalRing

/-- Unital `CommRing` structure on `SemilatticeAlgebra R L` when `[CommRing R]` and
`[OrderTop L]`. -/
noncomputable instance instCommRing {R L : Type*} [CommRing R] [SemilatticeInf L] [OrderTop L] :
    CommRing (SemilatticeAlgebra R L) where
  __ := instRing
  mul_comm := instNonUnitalCommSemiring.mul_comm

/-! ### Characteristic-two properties, support equivalence, and Boolean structure -/

section ZModTwo

variable {L : Type*} [SemilatticeInf L]

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 :=
  match r with | 0 => Or.inl rfl | 1 => Or.inr rfl

/-- An element of `ZMod 2` is nonzero if and only if it equals `1`. -/
theorem zmod_two_ne_zero_iff {r : ZMod 2} : r ≠ 0 ↔ r = 1 := by
  rcases zmod_two_eq_zero_or_one r with rfl | rfl <;> simp

private lemma zmod_two_mul_self (r : ZMod 2) : r * r = r := by
  rcases zmod_two_eq_zero_or_one r with rfl | rfl <;> rfl

/-- Characteristic-two additive cancellation `x + x = 0` in `SemilatticeAlgebra (ZMod 2) L`. -/
@[simp, grind =] theorem add_self (x : SemilatticeAlgebra (ZMod 2) L) : x + x = 0 := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  calc
    x + x = (1 + 1 : ZMod 2) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [h2, zero_smul]

@[simp, grind =] theorem neg_eq_self (x : SemilatticeAlgebra (ZMod 2) L) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, add_self]

theorem sub_eq_add (x y : SemilatticeAlgebra (ZMod 2) L) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self]

theorem add_eq_zero_iff_eq {x y : SemilatticeAlgebra (ZMod 2) L} : x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, neg_eq_self]

/-- Every element of `SemilatticeAlgebra (ZMod 2) L` is idempotent (`x * x = x`). -/
@[simp, grind =] theorem mul_self (x : SemilatticeAlgebra (ZMod 2) L) : x * x = x := by
  rcases x with ⟨fx⟩
  change ofFinsupp fx * ofFinsupp fx = ofFinsupp fx
  induction fx using Finsupp.induction_linear with
  | zero => exact zero_mul 0
  | add f g ihf ihg =>
    have h : ofFinsupp (f + g) = ofFinsupp f + ofFinsupp g := rfl
    rw [h, mul_add, add_mul, add_mul, ihf, ihg, mul_comm (ofFinsupp g) (ofFinsupp f)]
    calc
      ofFinsupp f + ofFinsupp f * ofFinsupp g + (ofFinsupp f * ofFinsupp g + ofFinsupp g)
        = ofFinsupp f + (ofFinsupp f * ofFinsupp g + ofFinsupp f * ofFinsupp g) +
            ofFinsupp g := by
          rw [← add_assoc, add_assoc (ofFinsupp f) (ofFinsupp f * ofFinsupp g)]
      _ = ofFinsupp f + ofFinsupp g := by rw [add_self, add_zero]
  | single l r =>
    change single l r * single l r = single l r
    rw [single_mul_single, inf_idem, zmod_two_mul_self]

theorem coeff_eq_one_iff_mem_support {x : SemilatticeAlgebra (ZMod 2) L} {l : L} :
    x.coeff l = 1 ↔ l ∈ x.support := by rw [mem_support_iff, zmod_two_ne_zero_iff]

theorem coeff_eq_zero_iff_notMem_support {x : SemilatticeAlgebra (ZMod 2) L} {l : L} :
    x.coeff l = 0 ↔ l ∉ x.support := by rw [mem_support_iff, not_not]

/-- Addition in `SemilatticeAlgebra (ZMod 2) L` corresponds to symmetric difference of supports. -/
@[simp, grind =] theorem support_add [DecidableEq L] (x y : SemilatticeAlgebra (ZMod 2) L) :
    (x + y).support = x.support ∆ y.support := by
  ext l
  rw [Finset.mem_symmDiff, ← coeff_eq_one_iff_mem_support, ← coeff_eq_one_iff_mem_support,
    ← coeff_eq_one_iff_mem_support, coeff_add]
  rcases zmod_two_eq_zero_or_one (x.coeff l) with hx | hx <;>
    rcases zmod_two_eq_zero_or_one (y.coeff l) with hy | hy <;> simp [hx, hy]

private lemma coeff_sum_of_finset (s : Finset L) (m : L) :
    (∑ l ∈ s, of (R := ZMod 2) l).coeff m =
      @ite _ (m ∈ s) (Classical.propDecidable _) 1 0 := by
  classical
  rw [coeff_sum]
  by_cases hm : m ∈ s
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m (fun _ _ hlm ↦ coeff_of_of_ne hlm)
      (fun hnot ↦ False.elim (hnot hm)), coeff_of_self]
  · simp only [hm, ↓reduceIte]
    exact Finset.sum_eq_zero fun _ hl ↦ coeff_of_of_ne fun heq ↦ hm (heq ▸ hl)

variable (L) in
/-- Canonical bijection `SemilatticeAlgebra (ZMod 2) L ≃ Finset L` via finite supports. -/
noncomputable def supportEquiv : SemilatticeAlgebra (ZMod 2) L ≃ Finset L where
  toFun := support
  invFun s := ∑ l ∈ s, of l
  left_inv x := ext_coeff fun m ↦ by
    rw [coeff_sum_of_finset]
    by_cases hm : m ∈ x.support
    · simp [hm, coeff_eq_one_iff_mem_support.mpr hm]
    · simp [hm, coeff_eq_zero_iff_notMem_support.mpr hm]
  right_inv s := Finset.ext fun m ↦ by
    rw [mem_support_iff, coeff_sum_of_finset]
    by_cases hm : m ∈ s <;> simp [hm]

variable (L) in
lemma supportEquiv_def (x : SemilatticeAlgebra (ZMod 2) L) : supportEquiv L x = x.support := by rfl

@[simp, grind =] theorem supportEquiv_apply (x : SemilatticeAlgebra (ZMod 2) L) :
    supportEquiv L x = x.support := by rfl

@[simp, grind =] theorem supportEquiv_symm_apply (s : Finset L) :
    (supportEquiv L).symm s = ∑ l ∈ s, of l := by rfl

@[simp, grind =] theorem sum_support_of (x : SemilatticeAlgebra (ZMod 2) L) :
    ∑ l ∈ x.support, of l = x := (supportEquiv L).left_inv x

@[simp, grind =] theorem support_sum_of (s : Finset L) :
    (∑ l ∈ s, of (R := ZMod 2) l).support = s := (supportEquiv L).right_inv s

/-- Every element in `(of l * y).support` is bounded above by `l`. -/
theorem le_of_mem_support_of_mul {l u : L} {y : SemilatticeAlgebra (ZMod 2) L}
    (hu : u ∈ (of l * y).support) : u ≤ l := by
  have hy : of l * y = ∑ v ∈ y.support, of (l ⊓ v) := by
    conv_lhs => rw [← sum_support_of y]
    rw [Finset.mul_sum]; simp_rw [of_mul_of]
  rw [hy, mem_support_iff, coeff_sum] at hu
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  by_contra hnot
  exact hv (coeff_of_of_ne fun heq ↦ hnot (heq ▸ inf_le_left))

/-- Diagonal coordinate filter formula: `(of u * y).coeff u = |{v ∈ y.support | u ≤ v}| mod 2`. -/
theorem coeff_of_mul_self (u : L) (y : SemilatticeAlgebra (ZMod 2) L) :
    (of (R := ZMod 2) u * y).coeff u = ({v : L | v ∈ y.support ∧ u ≤ v}.ncard : ZMod 2) := by
  classical
  have hncard : {v : L | v ∈ y.support ∧ u ≤ v}.ncard = (y.support.filter (u ≤ ·)).card := by
    rw [← Finset.coe_filter, Set.ncard_coe_finset]
  rw [hncard, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  conv_lhs => rw [← sum_support_of y]
  rw [Finset.mul_sum]; simp_rw [of_mul_of]; rw [coeff_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u ≤ v
  · rw [inf_eq_left.mpr huv, coeff_of_self]; simp [huv]
  · simp [huv, coeff_of_of_ne (mt inf_eq_left.mp huv)]

/-- Every nonempty finite subset of a partially ordered type contains a maximal element. -/
theorem exists_maximal_of_nonempty {α : Type*} [PartialOrder α] {s : Finset α}
    (hs : s.Nonempty) : ∃ x ∈ s, ∀ y ∈ s, x ≤ y → y = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, fun _ hy _ ↦ Finset.mem_singleton.mp hy⟩
    · obtain ⟨m, hmt, hm⟩ := ih ht
      by_cases hma : m ≤ a
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy hay ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · rfl
        · exact le_antisymm (hm y hyt (hma.trans hay) ▸ hma) hay
      · refine ⟨m, Finset.mem_insert_of_mem hmt, fun y hy hmy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact False.elim (hma hmy)
        · exact hm y hyt hmy

/-- If `(of u * y).coeff u = 0` for every `u ∈ y.support`, then `y = 0`. -/
theorem eq_zero_of_forall_coeff_of_mul_self_eq_zero {y : SemilatticeAlgebra (ZMod 2) L}
    (h : ∀ u ∈ y.support, (of u * y).coeff u = 0) : y = 0 := by
  by_contra hy0
  obtain ⟨u, hus, hmax⟩ :=
    exists_maximal_of_nonempty (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hy0))
  have hset : {v : L | v ∈ y.support ∧ u ≤ v} = {u} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hvs, huv⟩ ↦ hmax v hvs huv, fun hv ↦ by subst hv; exact ⟨hus, le_rfl⟩⟩
  have hcu := h u hus
  rw [coeff_of_mul_self, hset, Set.ncard_singleton, Nat.cast_one] at hcu
  exact one_ne_zero hcu

/-- Over `ZMod 2`, scalar multiplication on any nonzero `a : SemilatticeAlgebra (ZMod 2) L` is
injective. -/
theorem smul_left_injective_of_ne_zero {a : SemilatticeAlgebra (ZMod 2) L} (ha : a ≠ 0) :
    Function.Injective (fun r : ZMod 2 ↦ r • a) := by
  intro r₁ r₂ hr
  rcases zmod_two_eq_zero_or_one r₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one r₂ with rfl | rfl <;> simp_all

end ZModTwo

section BooleanOrderTop

variable {L : Type*} [SemilatticeInf L] [OrderTop L]

/-- Global `BooleanRing` instance on `SemilatticeAlgebra (ZMod 2) L` for any (finite or infinite)
meet-semilattice `L` with top element `⊤`. -/
noncomputable instance instBooleanRing : BooleanRing (SemilatticeAlgebra (ZMod 2) L) where
  __ := (inferInstance : Ring (SemilatticeAlgebra (ZMod 2) L))
  isIdempotentElem := mul_self

/-- Global `BooleanAlgebra` instance on `SemilatticeAlgebra (ZMod 2) L` induced via
`BooleanRing.toBooleanAlgebra` for any (finite or infinite) meet-semilattice `L` with top `⊤`. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (SemilatticeAlgebra (ZMod 2) L) :=
  _root_.BooleanRing.toBooleanAlgebra

@[simp, grind =] theorem top_eq_one : (⊤ : SemilatticeAlgebra (ZMod 2) L) = 1 := rfl

@[simp, grind =] theorem bot_eq_zero : (⊥ : SemilatticeAlgebra (ZMod 2) L) = 0 := rfl

@[simp, grind =] theorem inf_eq_mul (x y : SemilatticeAlgebra (ZMod 2) L) : x ⊓ y = x * y := rfl

@[simp, grind =] theorem sup_eq_add_add_mul (x y : SemilatticeAlgebra (ZMod 2) L) :
    x ⊔ y = x + y + x * y := rfl

@[simp, grind =] theorem compl_eq_one_add (x : SemilatticeAlgebra (ZMod 2) L) :
    xᶜ = 1 + x := rfl

@[grind =] theorem le_iff_mul_eq_left {x y : SemilatticeAlgebra (ZMod 2) L} :
    x ≤ y ↔ x * y = x := by rw [← inf_eq_left, inf_eq_mul]

/-- Order-embedding property: `of l ≤ of m` in `V(L)` iff `l ≤ m` in `L`. -/
@[simp, grind =] theorem of_le_of_iff {l m : L} : of (R := ZMod 2) l ≤ of m ↔ l ≤ m := by
  rw [le_iff_mul_eq_left, of_mul_of, of_inj, inf_eq_left]

/-- **Boolean division in `V(L)`**: `a * x = b ↔ x ∈ Set.Icc b (a + b + 1)`. -/
theorem mul_eq_iff_mem_Icc {a b x : SemilatticeAlgebra (ZMod 2) L} :
    a * x = b ↔ x ∈ Set.Icc b (a + b + 1) := PaperLib.BooleanRing.mul_eq_iff_mem_Icc

theorem setOf_mul_eq (a b : SemilatticeAlgebra (ZMod 2) L) :
    {x : SemilatticeAlgebra (ZMod 2) L | a * x = b} = Set.Icc b (a + b + 1) :=
  PaperLib.BooleanRing.setOf_mul_eq a b

theorem le_add_add_one_iff_le {a b : SemilatticeAlgebra (ZMod 2) L} :
    b ≤ a + b + 1 ↔ b ≤ a := PaperLib.BooleanRing.le_add_add_one_iff_le

theorem exists_mul_eq_iff_le_add_add_one {a b : SemilatticeAlgebra (ZMod 2) L} :
    (∃ x : SemilatticeAlgebra (ZMod 2) L, a * x = b) ↔ b ≤ a + b + 1 :=
  PaperLib.BooleanRing.exists_mul_eq_iff_le_add_add_one

theorem exists_mul_eq_iff_le {a b : SemilatticeAlgebra (ZMod 2) L} :
    (∃ x : SemilatticeAlgebra (ZMod 2) L, a * x = b) ↔ b ≤ a :=
  PaperLib.BooleanRing.exists_mul_eq_iff_le

/-- **Multiplicative basis criterion for atoms**: `a : SemilatticeAlgebra (ZMod 2) L` is an atom
if and only if `a ≠ 0` and `of l * a ∈ {a, 0}` for every `l : L`. -/
theorem isAtom_iff_forall_of_mul_mem {a : SemilatticeAlgebra (ZMod 2) L} :
    IsAtom a ↔ a ≠ 0 ∧ ∀ l : L, of l * a ∈ ({a, 0} : Set (SemilatticeAlgebra (ZMod 2) L)) := by
  rw [BooleanAlgebra.isAtom_iff_le_or_disjoint]
  simp only [bot_eq_zero, disjoint_iff, inf_eq_mul, le_iff_mul_eq_left, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨ha0, hall⟩ ↦ ⟨ha0, fun l ↦ ?_⟩, fun ⟨ha0, hbasis⟩ ↦ ⟨ha0, fun x ↦ ?_⟩⟩
  · exact (hall (of l)).imp (fun h ↦ by rwa [mul_comm]) (fun h ↦ by rwa [mul_comm])
  · rw [mul_comm a x]
    have hsum : ∀ s : Finset L, (∑ l ∈ s, of l) * a = a ∨ (∑ l ∈ s, of l) * a = 0 := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => exact Or.inr (by simp)
      | insert l s hls ih =>
        rw [Finset.sum_insert hls, add_mul]
        rcases hbasis l with hl | hl <;> rcases ih with hs | hs
        · exact Or.inr (by rw [hl, hs, add_self])
        · exact Or.inl (by rw [hl, hs, add_zero])
        · exact Or.inl (by rw [hl, hs, zero_add])
        · exact Or.inr (by rw [hl, hs, add_zero])
    simpa only [sum_support_of x] using hsum x.support

end BooleanOrderTop

end SemilatticeAlgebra

end PaperLib.FormalSum
