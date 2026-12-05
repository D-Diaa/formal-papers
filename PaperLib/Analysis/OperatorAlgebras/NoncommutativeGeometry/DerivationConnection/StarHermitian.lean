module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Star.StarRingHom
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Star.BigOperators

/-!
# Noncommutative `*`-Ring Valued Hermitian Forms on Right Modules

For an associative unital `*`-ring `A` (`[Ring A] [StarRing A]`) and a right `A`-module `M`
(`[AddCommGroup M] [Module Aᵐᵒᵖ M]`), this module develops `A`-valued Hermitian forms
`h : M → M → A`:

1. **Core structure & algebra (`TauCeti.StarHermitianForm`)**: biadditive maps `M → M → A` right
   `A`-linear in the second argument (`h u (op a • v) = h u v * a`) and conjugate-symmetric
   (`star (h u v) = h v u`), hence conjugate-linear in the first (`star a * h u v`). Includes
   scalar-tower compatibility, diamond-free `AddCommGroup (StarHermitianForm A M)`, and
   `Module R (StarHermitianForm A M)` for `[TrivialStar R] [Algebra R A] [StarModule R A]`.
2. **Dual map & invertibility (`toRightLinear`, `toDual`, `IsInvertible`, `dualInv`)**: the map
   `toDual : M → (M →ₗ[Aᵐᵒᵖ] A)` sending `u ↦ (v ↦ h u v)`, invertibility (`Bijective h.toDual`),
   inverse `dualInv`, separation/uniqueness laws, and unit/field scaling invariance.
3. **Canonical constructors & functoriality**: `self A` on `A` and `pi A ι` on `ι → A` (both
   invertible for every `*`-ring `A`), pullback `comap` along right `A`-linear maps (with
   equivalence invariance), and pushforward `mapOfSurjective` / `mapEquiv` along `*`-ring maps.
4. **Projective inverse-Gram reconstruction**: for a finite right-module splitting `(e, ν)` with
   `∑ i, op (ν m i) • e i = m` (or `[Module.Projective Aᵐᵒᵖ M]` with finite generating family
   `e : ι → M`) and an invertible `h`, builds `splitProj`, `dualGen`, and self-adjoint
   `invGramOfSplit`, proving generalized inverse identities and
   `∑ k, ∑ l, op (g k l * h (e l) (e i)) • e k = e i`.
5. **Concrete `[Nontrivial]` witnesses**: `self ℂ` and `pi ℂ (Fin 2)` are invertible, `0` on `ℂ`
   is not invertible, and `rankOneComplexFinTwo` on `Fin 2 → ℂ` is nonzero yet non-invertible.

## Main declarations

- `TauCeti.StarHermitianForm`, `ext`, `instAddCommGroup`, `instModule`
- `add_right`, `op_smul_right`, `star_apply`, `add_left`, `op_smul_left`, `smul_right`, `smul_left`
- `toRightLinear`, `toDual`, `IsInvertible`, `IsInvertible.dualInv`, `isInvertible_smul_of_isUnit`,
  `isInvertible_smul_iff`
- `self`, `isInvertible_self`, `pi`, `isInvertible_pi`, `comap`, `isInvertible_comap_equiv_iff`,
  `mapOfSurjective`, `mapEquiv`, `isInvertible_mapEquiv_iff`
- `splitProj`, `coordLinear`, `rightLinearCombination`, `exists_rightSplit_of_projective`,
  `dualGen`, `invGramOfSplit`, `sum_invGramOfSplit_mul_gram`, `sum_gram_mul_invGramOfSplit`,
  `sum_invGramOfSplit_mul_apply`, `exists_invGram_of_split`, `exists_invGram_of_projective`
- `isInvertible_self_complex`, `not_isInvertible_zero_complex`, `rankOneComplexFinTwo`
-/

public section

namespace TauCeti

open MulOpposite

universe u v w

/-- A `*`-ring valued Hermitian form on a right `A`-module `M` (`Module Aᵐᵒᵖ M`): a map
`h : M → M → A` additive and right `A`-linear in the second argument and conjugate-symmetric
(`star (h u v) = h v u`). -/
structure StarHermitianForm (A : Type u) (M : Type v)
    [Ring A] [StarRing A] [AddCommGroup M] [Module Aᵐᵒᵖ M] where
  /-- The underlying two-argument pairing `M → M → A`. -/
  toFun : M → M → A
  /-- Additivity in the right argument. -/
  protected map_add_right' (u v₁ v₂ : M) : toFun u (v₁ + v₂) = toFun u v₁ + toFun u v₂
  /-- Right `A`-linearity in the right argument. -/
  protected map_op_smul_right' (u v : M) (a : A) : toFun u (op a • v) = toFun u v * a
  /-- Conjugate symmetry: `star (toFun u v) = toFun v u`. -/
  protected star_apply' (u v : M) : star (toFun u v) = toFun v u

namespace StarHermitianForm

/-! ### Core evaluation and linearity API -/

section Basic
variable {A : Type u} {M : Type v} [Ring A] [StarRing A] [AddCommGroup M] [Module Aᵐᵒᵖ M]

/-- Coerce a `StarHermitianForm` to its underlying function `M → M → A`. -/
instance instCoeFun : CoeFun (StarHermitianForm A M) (fun _ ↦ M → M → A) where coe := toFun

/-- Two `*`-Hermitian forms are equal if they agree on all pairs of elements. -/
@[ext] theorem ext {h₁ h₂ : StarHermitianForm A M} (H : ∀ u v, h₁ u v = h₂ u v) : h₁ = h₂ := by
  cases h₁; cases h₂; congr; funext u v; exact H u v

/-- Evaluation of a constructed `StarHermitianForm`. -/
theorem mk_apply (f : M → M → A) (hadd hsmul hstar) (u v : M) :
    (⟨f, hadd, hsmul, hstar⟩ : StarHermitianForm A M) u v = f u v := by rfl

variable (h : StarHermitianForm A M)
/-- Additivity of `h` in the right argument. -/
@[simp, grind =] theorem add_right (u v₁ v₂ : M) : h u (v₁ + v₂) = h u v₁ + h u v₂ :=
  h.map_add_right' u v₁ v₂

/-- Right `A`-linearity of `h` in the right argument. -/
@[simp, grind =] theorem op_smul_right (u v : M) (a : A) : h u (op a • v) = h u v * a :=
  h.map_op_smul_right' u v a

/-- Right `Aᵐᵒᵖ`-scalar linearity in terms of `MulOpposite.unop`. -/
theorem smul_right_op (u v : M) (a : Aᵐᵒᵖ) : h u (a • v) = h u v * a.unop := by
  simpa only [op_unop] using h.op_smul_right u v a.unop

/-- Conjugate symmetry of `h`. -/
@[simp, grind =] theorem star_apply (u v : M) : star (h u v) = h v u := h.star_apply' u v

/-- Diagonal values of a `*`-Hermitian form are self-adjoint. -/
theorem isSelfAdjoint_diag (u : M) : IsSelfAdjoint (h u u) := h.star_apply u u

/-- Additivity of `h` in the left argument. -/
@[simp, grind =] theorem add_left (u₁ u₂ v : M) : h (u₁ + u₂) v = h u₁ v + h u₂ v := by
  rw [← h.star_apply v (u₁ + u₂), h.add_right, star_add, h.star_apply, h.star_apply]

/-- Conjugate right `A`-linearity of `h` in the left argument. -/
@[simp, grind =] theorem op_smul_left (u v : M) (a : A) : h (op a • u) v = star a * h u v := by
  rw [← h.star_apply v (op a • u), h.op_smul_right, star_mul, h.star_apply]

/-- Evaluating `h` at `0` in the right argument yields `0`. -/
@[simp, grind =] theorem zero_right (u : M) : h u 0 = 0 := by
  have h0 := h.add_right u 0 0; rw [add_zero] at h0
  exact add_left_cancel (by rw [add_zero]; exact h0.symm)

/-- Evaluating `h` at `0` in the left argument yields `0`. -/
@[simp, grind =] theorem zero_left (v : M) : h 0 v = 0 := by
  rw [← h.star_apply v 0, h.zero_right, star_zero]

/-- Negation in the right argument pulls out of `h`. -/
@[simp, grind =] theorem neg_right (u v : M) : h u (-v) = -h u v :=
  eq_neg_of_add_eq_zero_left <| by rw [← h.add_right, neg_add_cancel, h.zero_right]

/-- Negation in the left argument pulls out of `h`. -/
@[simp, grind =] theorem neg_left (u v : M) : h (-u) v = -h u v := by
  rw [← h.star_apply v (-u), h.neg_right, star_neg, h.star_apply]

/-- Subtraction in the right argument distributes through `h`. -/
@[simp, grind =] theorem sub_right (u v₁ v₂ : M) : h u (v₁ - v₂) = h u v₁ - h u v₂ := by
  rw [sub_eq_add_neg, h.add_right, h.neg_right, ← sub_eq_add_neg]

/-- Subtraction in the left argument distributes through `h`. -/
@[simp, grind =] theorem sub_left (u₁ u₂ v : M) : h (u₁ - u₂) v = h u₁ v - h u₂ v := by
  rw [sub_eq_add_neg, h.add_left, h.neg_left, ← sub_eq_add_neg]

/-- Natural-number scalar multiplication in the right argument pulls out of `h`. -/
theorem nsmul_right (u v : M) (n : ℕ) : h u (n • v) = n • h u v := by
  induction n with | zero => simp | succ n ih => rw [succ_nsmul, h.add_right, ih, succ_nsmul]

/-- Natural-number scalar multiplication in the left argument pulls out of `h`. -/
theorem nsmul_left (u v : M) (n : ℕ) : h (n • u) v = n • h u v := by
  rw [← h.star_apply v (n • u), h.nsmul_right, star_nsmul, h.star_apply]

/-- Integer scalar multiplication in the right argument pulls out of `h`. -/
theorem zsmul_right (u v : M) (n : ℤ) : h u (n • v) = n • h u v := by
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using h.nsmul_right u v k
  | negSucc k => simp only [negSucc_zsmul, h.neg_right, h.nsmul_right]

/-- Integer scalar multiplication in the left argument pulls out of `h`. -/
theorem zsmul_left (u v : M) (n : ℤ) : h (n • u) v = n • h u v := by
  rw [← h.star_apply v (n • u), h.zsmul_right, star_zsmul, h.star_apply]

/-- Finite sums in the right argument pull out of `h`. -/
@[simp] theorem sum_right {ι : Type*} (s : Finset ι) (u : M) (f : ι → M) :
    h u (∑ i ∈ s, f i) = ∑ i ∈ s, h u (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Finite sums in the left argument pull out of `h`. -/
@[simp] theorem sum_left {ι : Type*} (s : Finset ι) (f : ι → M) (v : M) :
    h (∑ i ∈ s, f i) v = ∑ i ∈ s, h (f i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
end Basic

/-! ### Central scalar compatibility -/

section ScalarAction
variable {k : Type*} {A : Type u} {M : Type v}
  [CommSemiring k] [Ring A] [StarRing A] [Algebra k A]
  [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module k M] [IsScalarTower k Aᵐᵒᵖ M]

/-- Central `k`-scalars pull out linearly from the right argument of `h`. -/
@[simp] theorem smul_right (h : StarHermitianForm A M) (u v : M) (c : k) :
    h u (c • v) = c • h u v := by
  have hcv : c • v = op (algebraMap k A c) • v := by
    rw [← MulOpposite.algebraMap_apply (R := k) (A := A) c, algebraMap_smul]
  rw [hcv, h.op_smul_right, ← Algebra.commutes, ← Algebra.smul_def]

/-- Central `k`-scalars pull out conjugate-linearly from the left argument of `h`. -/
@[simp] theorem smul_left [Star k] [StarModule k A] (h : StarHermitianForm A M) (u v : M) (c : k) :
    h (c • u) v = star c • h u v := by
  rw [← h.star_apply v (c • u), h.smul_right, star_smul, h.star_apply]
end ScalarAction

/-! ### Algebraic structure on `StarHermitianForm A M` -/

section AlgebraInstances
variable {A : Type u} {M : Type v} [Ring A] [StarRing A] [AddCommGroup M] [Module Aᵐᵒᵖ M]

/-- The zero `*`-Hermitian form. -/
instance instZero : Zero (StarHermitianForm A M) :=
  ⟨⟨fun _ _ ↦ 0, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

/-- Evaluation of the zero `*`-Hermitian form. -/
@[simp, grind =] theorem zero_apply (u v : M) : (0 : StarHermitianForm A M) u v = 0 := by rfl

/-- Pointwise addition of `*`-Hermitian forms. -/
instance instAdd : Add (StarHermitianForm A M) :=
  ⟨fun h₁ h₂ ↦ ⟨fun u v ↦ h₁ u v + h₂ u v, fun _ _ _ ↦ by simp only [add_right]; abel,
    fun _ _ _ ↦ by simp only [op_smul_right, add_mul],
    fun _ _ ↦ by simp only [star_add, star_apply]⟩⟩

/-- Evaluation of a sum of `*`-Hermitian forms. -/
@[simp, grind =] theorem add_apply (h₁ h₂ : StarHermitianForm A M) (u v : M) :
    (h₁ + h₂) u v = h₁ u v + h₂ u v := by rfl

/-- Pointwise negation of a `*`-Hermitian form. -/
instance instNeg : Neg (StarHermitianForm A M) :=
  ⟨fun h ↦ ⟨fun u v ↦ -h u v, fun _ _ _ ↦ by rw [add_right, neg_add],
    fun _ _ _ ↦ by rw [op_smul_right, neg_mul], fun _ _ ↦ by rw [star_neg, star_apply]⟩⟩

/-- Evaluation of the negation of a `*`-Hermitian form. -/
@[simp, grind =] theorem neg_apply (h : StarHermitianForm A M) (u v : M) :
    (-h) u v = -h u v := by rfl

/-- Pointwise subtraction of `*`-Hermitian forms. -/
instance instSub : Sub (StarHermitianForm A M) :=
  ⟨fun h₁ h₂ ↦ ⟨fun u v ↦ h₁ u v - h₂ u v, fun _ _ _ ↦ by simp only [add_right]; abel,
    fun _ _ _ ↦ by simp only [op_smul_right, sub_mul],
    fun _ _ ↦ by simp only [star_sub, star_apply]⟩⟩

/-- Evaluation of a difference of `*`-Hermitian forms. -/
@[simp, grind =] theorem sub_apply (h₁ h₂ : StarHermitianForm A M) (u v : M) :
    (h₁ - h₂) u v = h₁ u v - h₂ u v := by rfl

/-- Pointwise additive commutative group structure on `StarHermitianForm A M`. -/
instance instAddCommGroup : AddCommGroup (StarHermitianForm A M) where
  add_assoc _ _ _ := by ext u v; exact add_assoc _ _ _
  zero_add _ := by ext u v; exact zero_add _
  add_zero _ := by ext u v; exact add_zero _
  nsmul n h := ⟨fun u v ↦ n • h u v, fun _ _ _ ↦ by rw [add_right, smul_add],
    fun _ _ _ ↦ by rw [op_smul_right, smul_mul_assoc], fun _ _ ↦ by rw [star_nsmul, star_apply]⟩
  nsmul_zero h := by ext u v; exact zero_nsmul (h u v)
  nsmul_succ n h := by ext u v; exact succ_nsmul (h u v) n
  zsmul n h := ⟨fun u v ↦ n • h u v, fun _ _ _ ↦ by rw [add_right, smul_add],
    fun _ _ _ ↦ by rw [op_smul_right, smul_mul_assoc], fun _ _ ↦ by rw [star_zsmul, star_apply]⟩
  zsmul_zero' h := by ext u v; exact zero_zsmul (h u v)
  zsmul_succ' n h := by
    ext u v; change ((n.succ : ℕ) : ℤ) • h u v = (n : ℤ) • h u v + h u v
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
  zsmul_neg' n h := by
    ext u v; change Int.negSucc n • h u v = -(((n + 1 : ℕ) : ℤ) • h u v)
    rw [negSucc_zsmul, natCast_zsmul]
  sub_eq_add_neg _ _ := by ext u v; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext u v; exact neg_add_cancel _
  add_comm _ _ := by ext u v; exact add_comm _ _

/-- Evaluation of a natural-number multiple of a `*`-Hermitian form. -/
theorem nsmul_apply (n : ℕ) (h : StarHermitianForm A M) (u v : M) :
    (n • h) u v = n • h u v := by rfl

/-- Evaluation of an integer multiple of a `*`-Hermitian form. -/
theorem zsmul_apply (n : ℤ) (h : StarHermitianForm A M) (u v : M) :
    (n • h) u v = n • h u v := by rfl

section CentralModule
variable {R : Type*} [CommSemiring R] [Star R] [TrivialStar R] [Algebra R A] [StarModule R A]
/-- Scalar multiplication of `StarHermitianForm A M` by a central ring `R` with trivial star. -/
instance instSMul : SMul R (StarHermitianForm A M) :=
  ⟨fun r h ↦ ⟨fun u v ↦ r • h u v, fun _ _ _ ↦ by rw [add_right, smul_add],
    fun _ _ _ ↦ by rw [op_smul_right, smul_mul_assoc],
    fun _ _ ↦ by rw [star_smul, star_trivial, star_apply]⟩⟩

/-- Evaluation of a scalar multiple of a `*`-Hermitian form. -/
@[simp, grind =] theorem smul_apply (r : R) (h : StarHermitianForm A M) (u v : M) :
    (r • h) u v = r • h u v := by rfl

/-- Module structure on `StarHermitianForm A M` over a central ring `R` with trivial star. -/
instance instModule : Module R (StarHermitianForm A M) where
  one_smul _ := by ext u v; simp [one_smul]
  mul_smul _ _ _ := by ext u v; simp [mul_smul]
  smul_zero _ := by ext u v; simp
  smul_add _ _ _ := by ext u v; simp [smul_add]
  add_smul _ _ _ := by ext u v; simp [add_smul]
  zero_smul _ := by ext u v; simp
end CentralModule
end AlgebraInstances

/-! ### Dual map and invertibility -/

section Dual
variable {A : Type u} {M : Type v} [Ring A] [StarRing A] [AddCommGroup M] [Module Aᵐᵒᵖ M]

/-- For a fixed left argument `u : M`, the right `A`-linear functional `v ↦ h u v`. -/
def toRightLinear (h : StarHermitianForm A M) (u : M) : M →ₗ[Aᵐᵒᵖ] A where
  toFun v := h u v
  map_add' := h.add_right u
  map_smul' a v := by simp only [RingHom.id_apply]; exact h.smul_right_op u v a

/-- Definitional unfolding of `toRightLinear`. -/
theorem toRightLinear_def (h : StarHermitianForm A M) (u : M) :
    (h.toRightLinear u : M → A) = fun v ↦ h u v := by rfl

/-- Evaluation of `h.toRightLinear u` at `v`. -/
@[simp, grind =] theorem toRightLinear_apply (h : StarHermitianForm A M) (u v : M) :
    h.toRightLinear u v = h u v := by rfl

/-- The dual map `M → (M →ₗ[Aᵐᵒᵖ] A)` induced by `h`, sending `u ↦ (v ↦ h u v)`. -/
def toDual (h : StarHermitianForm A M) : M → (M →ₗ[Aᵐᵒᵖ] A) := h.toRightLinear

/-- Definitional unfolding of `toDual`. -/
theorem toDual_def (h : StarHermitianForm A M) : h.toDual = h.toRightLinear := by rfl

/-- Evaluation of `h.toDual u` at `v`. -/
@[simp, grind =] theorem toDual_apply (h : StarHermitianForm A M) (u v : M) :
    h.toDual u v = h u v := by rfl

/-- `toDual` sends `0` to `0`. -/
@[simp] theorem toDual_zero (h : StarHermitianForm A M) : h.toDual 0 = 0 := by ext v; simp

/-- `toDual` is additive in the left argument. -/
@[simp] theorem toDual_add (h : StarHermitianForm A M) (u₁ u₂ : M) :
    h.toDual (u₁ + u₂) = h.toDual u₁ + h.toDual u₂ := by ext v; simp

/-- `toDual` preserves negation in the left argument. -/
@[simp] theorem toDual_neg (h : StarHermitianForm A M) (u : M) :
    h.toDual (-u) = -h.toDual u := by ext v; simp

/-- `toDual` preserves subtraction in the left argument. -/
@[simp] theorem toDual_sub (h : StarHermitianForm A M) (u₁ u₂ : M) :
    h.toDual (u₁ - u₂) = h.toDual u₁ - h.toDual u₂ := by ext v; simp

/-- `toDual` preserves finite sums in the left argument. -/
@[simp] theorem toDual_sum {ι : Type*} (h : StarHermitianForm A M) (s : Finset ι) (f : ι → M) :
    h.toDual (∑ i ∈ s, f i) = ∑ i ∈ s, h.toDual (f i) := by ext v; simp [LinearMap.sum_apply]

/-- The dual map of the zero form is identically zero. -/
@[simp] theorem zero_toDual (u : M) : (0 : StarHermitianForm A M).toDual u = 0 := by ext v; simp

/-- The dual map is additive in the form. -/
@[simp] theorem add_toDual (h₁ h₂ : StarHermitianForm A M) (u : M) :
    (h₁ + h₂).toDual u = h₁.toDual u + h₂.toDual u := by ext v; simp

/-- The dual map commutes with negation of the form. -/
@[simp] theorem neg_toDual (h : StarHermitianForm A M) (u : M) :
    (-h).toDual u = -h.toDual u := by ext v; simp

/-- A `*`-Hermitian form `h` is invertible if its dual map `toDual` is bijective. -/
def IsInvertible (h : StarHermitianForm A M) : Prop := Function.Bijective h.toDual

/-- Characterization of `IsInvertible` as bijectivity of `toDual`. -/
theorem isInvertible_def (h : StarHermitianForm A M) :
    h.IsInvertible ↔ Function.Bijective h.toDual := by rfl

namespace IsInvertible
variable {h : StarHermitianForm A M}
/-- Bijectivity of `h.toDual` for an invertible `*`-Hermitian form. -/
theorem bijective (hh : h.IsInvertible) : Function.Bijective h.toDual := (isInvertible_def h).mp hh

/-- Injectivity of `h.toDual` for an invertible `*`-Hermitian form. -/
theorem injective (hh : h.IsInvertible) : Function.Injective h.toDual := hh.bijective.1

/-- Surjectivity of `h.toDual` for an invertible `*`-Hermitian form. -/
theorem surjective (hh : h.IsInvertible) : Function.Surjective h.toDual := hh.bijective.2

/-- Equivalence `M ≃ (M →ₗ[Aᵐᵒᵖ] A)` induced by an invertible `*`-Hermitian form. -/
noncomputable def toDualEquiv (hh : h.IsInvertible) : M ≃ (M →ₗ[Aᵐᵒᵖ] A) :=
  Equiv.ofBijective h.toDual hh.bijective

/-- Inverse `(M →ₗ[Aᵐᵒᵖ] A) → M` of `h.toDual` for an invertible `*`-Hermitian form. -/
noncomputable def dualInv (hh : h.IsInvertible) : (M →ₗ[Aᵐᵒᵖ] A) → M := hh.toDualEquiv.symm

/-- Definitional unfolding of `dualInv`. -/
theorem dualInv_def (hh : h.IsInvertible) :
    hh.dualInv = (Equiv.ofBijective h.toDual hh.bijective).symm := by rfl

/-- `h.toDual` is a left inverse to `hh.dualInv`. -/
@[simp, grind =] theorem toDual_dualInv (hh : h.IsInvertible) (f : M →ₗ[Aᵐᵒᵖ] A) :
    h.toDual (hh.dualInv f) = f := (Equiv.ofBijective h.toDual hh.bijective).apply_symm_apply f

/-- Pairing `hh.dualInv f` on the left with `v` evaluates `f v`. -/
@[simp, grind =] theorem apply_dualInv (hh : h.IsInvertible) (f : M →ₗ[Aᵐᵒᵖ] A) (v : M) :
    h (hh.dualInv f) v = f v := DFunLike.congr_fun (hh.toDual_dualInv f) v

/-- Pairing `v` on the left with `hh.dualInv f` yields `star (f v)`. -/
@[simp] theorem apply_dualInv_right (hh : h.IsInvertible) (v : M) (f : M →ₗ[Aᵐᵒᵖ] A) :
    h v (hh.dualInv f) = star (f v) := by rw [← h.star_apply, hh.apply_dualInv]

/-- `hh.dualInv` is a left inverse to `h.toDual`. -/
@[simp, grind =] theorem dualInv_toDual (hh : h.IsInvertible) (u : M) :
    hh.dualInv (h.toDual u) = u := (Equiv.ofBijective h.toDual hh.bijective).symm_apply_apply u

/-- Two vectors with equal right pairings under an invertible form are equal. -/
theorem eq_of_forall_apply_eq (hh : h.IsInvertible) {u₁ u₂ : M}
    (H : ∀ v, h u₁ v = h u₂ v) : u₁ = u₂ := hh.injective (LinearMap.ext H)

/-- Two vectors with equal left pairings under an invertible form are equal. -/
theorem eq_of_forall_apply_left_eq (hh : h.IsInvertible) {v₁ v₂ : M}
    (H : ∀ u, h u v₁ = h u v₂) : v₁ = v₂ :=
  hh.eq_of_forall_apply_eq fun u ↦ by rw [← h.star_apply u v₁, ← h.star_apply u v₂, H u]

/-- A vector orthogonal on the left to all elements vanishes under an invertible form. -/
theorem eq_zero_of_forall_apply_eq_zero (hh : h.IsInvertible) {u : M}
    (H : ∀ v, h u v = 0) : u = 0 :=
  hh.eq_of_forall_apply_eq fun v ↦ by simpa only [zero_left] using H v

/-- A vector orthogonal on the right to all elements vanishes under an invertible form. -/
theorem eq_zero_of_forall_apply_left_eq_zero (hh : h.IsInvertible) {v : M}
    (H : ∀ u, h u v = 0) : v = 0 :=
  hh.eq_of_forall_apply_left_eq fun u ↦ by simpa only [zero_right] using H u

/-- Characterization of `hh.dualInv f = u` in terms of pairing evaluation. -/
theorem dualInv_eq_iff (hh : h.IsInvertible) (f : M →ₗ[Aᵐᵒᵖ] A) (u : M) :
    hh.dualInv f = u ↔ ∀ v, h u v = f v :=
  ⟨fun hfu v ↦ by rw [← hfu, hh.apply_dualInv],
    fun H ↦ hh.eq_of_forall_apply_eq fun v ↦ by rw [hh.apply_dualInv, H v]⟩

/-- `dualInv` maps `0` to `0`. -/
@[simp] theorem dualInv_zero (hh : h.IsInvertible) : hh.dualInv 0 = 0 := by
  rw [hh.dualInv_eq_iff]; intro v; simp

/-- `dualInv` is additive. -/
@[simp] theorem dualInv_add (hh : h.IsInvertible) (f g : M →ₗ[Aᵐᵒᵖ] A) :
    hh.dualInv (f + g) = hh.dualInv f + hh.dualInv g := by rw [hh.dualInv_eq_iff]; intro v; simp

/-- `dualInv` preserves negation. -/
@[simp] theorem dualInv_neg (hh : h.IsInvertible) (f : M →ₗ[Aᵐᵒᵖ] A) :
    hh.dualInv (-f) = -hh.dualInv f := by rw [hh.dualInv_eq_iff]; intro v; simp

/-- `dualInv` preserves subtraction. -/
@[simp] theorem dualInv_sub (hh : h.IsInvertible) (f g : M →ₗ[Aᵐᵒᵖ] A) :
    hh.dualInv (f - g) = hh.dualInv f - hh.dualInv g := by rw [hh.dualInv_eq_iff]; intro v; simp

/-- `dualInv` preserves finite sums. -/
@[simp] theorem dualInv_sum {ι : Type*} (hh : h.IsInvertible) (s : Finset ι)
    (f : ι → (M →ₗ[Aᵐᵒᵖ] A)) : hh.dualInv (∑ i ∈ s, f i) = ∑ i ∈ s, hh.dualInv (f i) := by
  rw [hh.dualInv_eq_iff]; intro v; simp [LinearMap.sum_apply]
end IsInvertible

/-- The zero `*`-Hermitian form on a nontrivial module is not invertible. -/
theorem not_isInvertible_zero [Nontrivial M] : ¬(0 : StarHermitianForm A M).IsInvertible := by
  intro hh; obtain ⟨x, y, hxy⟩ := exists_pair_ne M; exact hxy (hh.injective (by simp))

/-- Negating a `*`-Hermitian form preserves and reflects invertibility. -/
theorem isInvertible_neg_iff (h : StarHermitianForm A M) : (-h).IsInvertible ↔ h.IsInvertible := by
  have helper : ∀ g : StarHermitianForm A M, g.IsInvertible → (-g).IsInvertible := fun g hg ↦
    ⟨fun _ _ heq ↦ hg.eq_of_forall_apply_eq fun v ↦
      neg_injective (by simpa only [toDual_apply, neg_apply] using DFunLike.congr_fun heq v),
      fun f ↦ ⟨hg.dualInv (-f), LinearMap.ext fun v ↦ by simp⟩⟩
  exact ⟨fun hneg ↦ by simpa only [neg_neg] using helper (-h) hneg, helper h⟩

private def smulLinearMap {R : Type*} [CommSemiring R] [Algebra R A]
    (r : R) (f : M →ₗ[Aᵐᵒᵖ] A) : M →ₗ[Aᵐᵒᵖ] A where
  toFun v := r • f v
  map_add' _ _ := by simp [smul_add]
  map_smul' _ _ := by
    simp only [RingHom.id_apply, map_smul, MulOpposite.smul_eq_mul_unop, smul_mul_assoc]

section Scaling
variable {R : Type*} [CommSemiring R] [Star R] [TrivialStar R] [Algebra R A] [StarModule R A]

/-- Scaling an invertible form by a unit central scalar with trivial star preserves
invertibility. -/
theorem isInvertible_smul_of_isUnit {h : StarHermitianForm A M} {r : R}
    (hr : IsUnit r) (hh : h.IsInvertible) : (r • h).IsInvertible := by
  obtain ⟨u, rfl⟩ := hr
  refine ⟨fun x y hxy ↦ hh.eq_of_forall_apply_eq fun v ↦ ?_, fun f ↦ ?_⟩
  · have hv := DFunLike.congr_fun hxy v; simp only [toDual_apply, smul_apply] at hv
    simpa only [← mul_smul, Units.inv_mul, one_smul] using congrArg ((↑u⁻¹ : R) • ·) hv
  · refine ⟨hh.dualInv (smulLinearMap (↑u⁻¹ : R) f), LinearMap.ext fun v ↦ ?_⟩
    simp only [toDual_apply, smul_apply, hh.apply_dualInv]
    change (u : R) • ((↑u⁻¹ : R) • f v) = f v; rw [← mul_smul, Units.mul_inv, one_smul]

/-- Scaling by a unit central scalar with trivial star preserves and reflects invertibility. -/
theorem isInvertible_smul_iff_of_isUnit {h : StarHermitianForm A M} {r : R} (hr : IsUnit r) :
    (r • h).IsInvertible ↔ h.IsInvertible := by
  refine ⟨fun hrh ↦ ?_, isInvertible_smul_of_isUnit hr⟩
  obtain ⟨u, rfl⟩ := hr
  simpa only [← mul_smul, Units.inv_mul, one_smul] using
    isInvertible_smul_of_isUnit (u⁻¹).isUnit hrh
end Scaling

section FieldScaling
variable {K : Type*} [Field K] [Star K] [TrivialStar K] [Algebra K A] [StarModule K A]

/-- Over a field with trivial star, a nonzero multiple of an invertible form is invertible. -/
theorem isInvertible_smul_of_ne_zero {h : StarHermitianForm A M} {r : K}
    (hr : r ≠ 0) (hh : h.IsInvertible) : (r • h).IsInvertible :=
  isInvertible_smul_of_isUnit hr.isUnit hh

/-- On a nontrivial module over a field with trivial star, `(r • h).IsInvertible → r ≠ 0`. -/
theorem ne_zero_of_isInvertible_smul [Nontrivial M] {h : StarHermitianForm A M} {r : K}
    (hrh : (r • h).IsInvertible) : r ≠ 0 := by
  intro hr0; subst hr0; rw [zero_smul] at hrh; exact not_isInvertible_zero hrh

/-- Over a field with trivial star on a nontrivial module, `(r • h).IsInvertible` iff `r ≠ 0` and
`h.IsInvertible`. -/
theorem isInvertible_smul_iff [Nontrivial M] {h : StarHermitianForm A M} {r : K} :
    (r • h).IsInvertible ↔ r ≠ 0 ∧ h.IsInvertible :=
  ⟨fun hrh ↦ let hr := ne_zero_of_isInvertible_smul hrh;
      ⟨hr, (isInvertible_smul_iff_of_isUnit hr.isUnit).mp hrh⟩,
    fun ⟨hr, hh⟩ ↦ isInvertible_smul_of_ne_zero hr hh⟩
end FieldScaling
end Dual

/-! ### Canonical constructors and functoriality -/

section Constructors
private theorem pi_eq_sum_op_smul_single (A : Type u) [Ring A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (v : ι → A) : v = ∑ i, op (v i) • Pi.single i (1 : A) := by
  ext j; simp [Pi.single_apply]

variable (A : Type u) [Ring A] [StarRing A]

/-- The canonical `*`-Hermitian form on `A` as a right `A`-module, `(u, v) ↦ star u * v`. -/
def self : StarHermitianForm A A where
  toFun u v := star u * v
  map_add_right' u := mul_add (star u)
  map_op_smul_right' _ _ _ := by simp only [MulOpposite.smul_eq_mul_unop, unop_op, mul_assoc]
  star_apply' _ _ := by simp [star_mul]

/-- Definitional unfolding of `self`. -/
theorem self_def : (self A : A → A → A) = fun u v ↦ star u * v := by rfl

/-- Evaluation of `self A`. -/
@[simp, grind =] theorem self_apply (u v : A) : self A u v = star u * v := by rfl

/-- The canonical `*`-Hermitian form `self A` is invertible for every `*`-ring `A`. -/
theorem isInvertible_self : (self A).IsInvertible := by
  refine ⟨fun u₁ u₂ heq ↦ ?_, fun f ↦ ⟨star (f 1), LinearMap.ext fun v ↦ ?_⟩⟩
  · have h1 := DFunLike.congr_fun heq (1 : A)
    simp only [toDual_apply, self_apply, mul_one] at h1; exact star_injective h1
  · simp only [toDual_apply, self_apply, star_star]
    have hv := f.map_smul (op v) (1 : A)
    simp only [MulOpposite.smul_eq_mul_unop, unop_op, one_mul] at hv; exact hv.symm

/-- Explicit formula for `dualInv` on `self A`. -/
@[simp] theorem dualInv_self (f : A →ₗ[Aᵐᵒᵖ] A) :
    (isInvertible_self A).dualInv f = star (f 1) := by
  rw [(isInvertible_self A).dualInv_eq_iff]; intro v; simp only [self_apply, star_star]
  have hv := f.map_smul (op v) (1 : A)
  simp only [MulOpposite.smul_eq_mul_unop, unop_op, one_mul] at hv; exact hv.symm

/-- The canonical `*`-Hermitian form on `ι → A`, `(u, v) ↦ ∑ i, star (u i) * v i`. -/
def pi (ι : Type*) [Fintype ι] : StarHermitianForm A (ι → A) where
  toFun u v := ∑ i, star (u i) * v i
  map_add_right' _ _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_op_smul_right' _ _ _ := by
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, unop_op, ← mul_assoc, Finset.sum_mul]
  star_apply' _ _ := by simp only [star_sum, star_mul, star_star]

/-- Definitional unfolding of `pi`. -/
theorem pi_def (ι : Type*) [Fintype ι] :
    (pi A ι : (ι → A) → (ι → A) → A) = fun u v ↦ ∑ i, star (u i) * v i := by rfl

/-- Evaluation of `pi A ι`. -/
@[simp, grind =] theorem pi_apply (ι : Type*) [Fintype ι] (u v : ι → A) :
    pi A ι u v = ∑ i, star (u i) * v i := by rfl

/-- The canonical `*`-Hermitian form `pi A ι` is invertible for every `*`-ring `A`. -/
theorem isInvertible_pi (ι : Type*) [Fintype ι] : (pi A ι).IsInvertible := by
  classical
  refine ⟨fun u₁ u₂ heq ↦ funext fun j ↦ ?_, fun f ↦
    ⟨fun i ↦ star (f (Pi.single i (1 : A))), LinearMap.ext fun v ↦ ?_⟩⟩
  · have hj := DFunLike.congr_fun heq (Pi.single j (1 : A))
    simp only [toDual_apply, pi_apply, Pi.single_apply, mul_ite, mul_one, mul_zero] at hj
    exact star_injective (by simpa [Finset.sum_ite_eq'] using hj)
  · simp only [toDual_apply, pi_apply, star_star]; conv_rhs => rw [pi_eq_sum_op_smul_single A v]
    simp only [map_sum, map_smul, MulOpposite.smul_eq_mul_unop, unop_op]

/-- Explicit coordinate formula for `dualInv` on `pi A ι`. -/
@[simp] theorem dualInv_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → A) →ₗ[Aᵐᵒᵖ] A) (i : ι) :
    (isInvertible_pi A ι).dualInv f i = star (f (Pi.single i (1 : A))) := by
  have hfun : (isInvertible_pi A ι).dualInv f = fun k ↦ star (f (Pi.single k (1 : A))) := by
    rw [(isInvertible_pi A ι).dualInv_eq_iff]; intro v; simp only [pi_apply, star_star]
    conv_rhs => rw [pi_eq_sum_op_smul_single A v]
    simp only [map_sum, map_smul, MulOpposite.smul_eq_mul_unop, unop_op]
  exact congrFun hfun i
end Constructors

section Functoriality
variable {A : Type u} {M : Type v} [Ring A] [StarRing A] [AddCommGroup M] [Module Aᵐᵒᵖ M]

section Comap
variable {N : Type w} [AddCommGroup N] [Module Aᵐᵒᵖ N]
/-- Pullback of a `*`-Hermitian form along a right `A`-linear map `f : N →ₗ[Aᵐᵒᵖ] M`. -/
def comap (f : N →ₗ[Aᵐᵒᵖ] M) (h : StarHermitianForm A M) : StarHermitianForm A N where
  toFun u v := h (f u) (f v)
  map_add_right' _ _ _ := by simp
  map_op_smul_right' _ _ _ := by simp
  star_apply' _ _ := by simp

/-- Definitional unfolding of `comap`. -/
theorem comap_def (f : N →ₗ[Aᵐᵒᵖ] M) (h : StarHermitianForm A M) :
    (comap f h : N → N → A) = fun u v ↦ h (f u) (f v) := by rfl

/-- Evaluation of the pullback `comap f h`. -/
@[simp, grind =] theorem comap_apply (f : N →ₗ[Aᵐᵒᵖ] M) (h : StarHermitianForm A M) (u v : N) :
    comap f h u v = h (f u) (f v) := by rfl

/-- Pullback sends `0` to `0`. -/
@[simp] theorem comap_zero (f : N →ₗ[Aᵐᵒᵖ] M) : comap f (0 : StarHermitianForm A M) = 0 := by
  ext u v; simp

/-- Pullback preserves addition of forms. -/
@[simp] theorem comap_add (f : N →ₗ[Aᵐᵒᵖ] M) (h₁ h₂ : StarHermitianForm A M) :
    comap f (h₁ + h₂) = comap f h₁ + comap f h₂ := by ext u v; simp

/-- Pullback preserves negation of forms. -/
@[simp] theorem comap_neg (f : N →ₗ[Aᵐᵒᵖ] M) (h : StarHermitianForm A M) :
    comap f (-h) = -comap f h := by ext u v; simp

/-- Pullback preserves subtraction of forms. -/
@[simp] theorem comap_sub (f : N →ₗ[Aᵐᵒᵖ] M) (h₁ h₂ : StarHermitianForm A M) :
    comap f (h₁ - h₂) = comap f h₁ - comap f h₂ := by ext u v; simp

/-- Pullback preserves scalar multiplication by a central ring with trivial star. -/
@[simp] theorem comap_smul {R : Type*} [CommSemiring R] [Star R] [TrivialStar R] [Algebra R A]
    [StarModule R A] (f : N →ₗ[Aᵐᵒᵖ] M) (r : R) (h : StarHermitianForm A M) :
    comap f (r • h) = r • comap f h := by ext u v; simp

/-- Pullback along a right `A`-linear equivalence preserves and reflects invertibility. -/
theorem isInvertible_comap_equiv_iff (e : N ≃ₗ[Aᵐᵒᵖ] M) (h : StarHermitianForm A M) :
    (comap e.toLinearMap h).IsInvertible ↔ h.IsInvertible := by
  let pre : (M →ₗ[Aᵐᵒᵖ] A) ≃ (N →ₗ[Aᵐᵒᵖ] A) :=
    ⟨(·.comp e.toLinearMap), (·.comp e.symm.toLinearMap),
      fun _ ↦ by ext m; simp, fun _ ↦ by ext n; simp⟩
  have hcomp : (comap e.toLinearMap h).toDual = pre ∘ (h.toDual ∘ e) := by
    funext u; ext v; simp [pre]
  rw [isInvertible_def, isInvertible_def, hcomp,
    Function.Bijective.of_comp_iff' pre.bijective (h.toDual ∘ e),
    Function.Bijective.of_comp_iff h.toDual e.bijective]

/-- Pullback of an invertible form along a right `A`-linear equivalence is invertible. -/
theorem IsInvertible.comapEquiv {h : StarHermitianForm A M} (hh : h.IsInvertible)
    (e : N ≃ₗ[Aᵐᵒᵖ] M) : (comap e.toLinearMap h).IsInvertible :=
  (isInvertible_comap_equiv_iff e h).mpr hh

/-- Explicit formula for `dualInv` of a pullback along a right `A`-linear equivalence. -/
@[simp] theorem dualInv_comapEquiv {h : StarHermitianForm A M} (hh : h.IsInvertible)
    (e : N ≃ₗ[Aᵐᵒᵖ] M) (g : N →ₗ[Aᵐᵒᵖ] A) :
    (hh.comapEquiv e).dualInv g = e.symm (hh.dualInv (g.comp e.symm.toLinearMap)) := by
  rw [(hh.comapEquiv e).dualInv_eq_iff]; intro v; simp
end Comap

/-- Pullback along the identity map is the identity. -/
@[simp] theorem comap_id (h : StarHermitianForm A M) :
    comap (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) h = h := by ext u v; simp

/-- Pullback is contravariantly functorial under composition of right `A`-linear maps. -/
@[simp] theorem comap_comp {N P : Type*} [AddCommGroup N] [Module Aᵐᵒᵖ N]
    [AddCommGroup P] [Module Aᵐᵒᵖ P] (g : N →ₗ[Aᵐᵒᵖ] M) (f : P →ₗ[Aᵐᵒᵖ] N)
    (h : StarHermitianForm A M) : comap f (comap g h) = comap (g.comp f) h := by ext u v; simp

section Map
variable {B : Type*} [Ring B] [StarRing B] [Module Bᵐᵒᵖ M]

/-- Pushforward of `h` along a surjective `*`-ring homomorphism `ρ : F` compatible with the right
`B`-module action on `M` (`∀ a m, op (ρ a) • m = op a • m`). -/
def mapOfSurjective {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    (ρ : F) (hsurj : Function.Surjective ρ)
    (hact : ∀ (a : A) (m : M), op (ρ a) • m = op a • m)
    (h : StarHermitianForm A M) : StarHermitianForm B M where
  toFun u v := ρ (h u v)
  map_add_right' u v₁ v₂ := by rw [h.add_right, map_add]
  map_op_smul_right' u v b := by
    obtain ⟨a, rfl⟩ := hsurj b; rw [hact a v, h.op_smul_right, map_mul]
  star_apply' u v := by rw [← map_star, h.star_apply]

/-- Definitional unfolding of `mapOfSurjective`. -/
theorem mapOfSurjective_def {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (ρ : F) (hsurj : Function.Surjective ρ)
    (hact : ∀ (a : A) (m : M), op (ρ a) • m = op a • m) (h : StarHermitianForm A M) :
    (mapOfSurjective ρ hsurj hact h : M → M → B) = fun u v ↦ ρ (h u v) := by rfl

/-- Evaluation of `mapOfSurjective`. -/
@[simp, grind =] theorem mapOfSurjective_apply {F : Type*} [FunLike F A B]
    [NonUnitalRingHomClass F A B] [StarHomClass F A B] (ρ : F) (hsurj : Function.Surjective ρ)
    (hact : ∀ (a : A) (m : M), op (ρ a) • m = op a • m) (h : StarHermitianForm A M) (u v : M) :
    mapOfSurjective ρ hsurj hact h u v = ρ (h u v) := by rfl

/-- Pushforward of `h` along a `*`-ring equivalence `ρ : A ≃⋆+* B` compatible with right
actions on `M`. -/
def mapEquiv (ρ : A ≃⋆+* B) (hact : ∀ (a : A) (m : M), op (ρ a) • m = op a • m)
    (h : StarHermitianForm A M) : StarHermitianForm B M :=
  mapOfSurjective ρ ρ.surjective hact h

/-- Definitional unfolding of `mapEquiv`. -/
theorem mapEquiv_def (ρ : A ≃⋆+* B) (hact : ∀ (a : A) (m : M), op (ρ a) • m = op a • m)
    (h : StarHermitianForm A M) :
    mapEquiv ρ hact h = mapOfSurjective ρ ρ.surjective hact h := by rfl

/-- Evaluation of `mapEquiv`. -/
@[simp, grind =] theorem mapEquiv_apply (ρ : A ≃⋆+* B)
    (hact : ∀ (a : A) (m : M), op (ρ a) • m = op a • m) (h : StarHermitianForm A M) (u v : M) :
    mapEquiv ρ hact h u v = ρ (h u v) := by rfl

/-- Pushforward along a compatible `*`-ring equivalence preserves and reflects invertibility. -/
theorem isInvertible_mapEquiv_iff (ρ : A ≃⋆+* B)
    (hact : ∀ (a : A) (m : M), op (ρ a) • m = op a • m) (h : StarHermitianForm A M) :
    (mapEquiv ρ hact h).IsInvertible ↔ h.IsInvertible := by
  let post : (M →ₗ[Aᵐᵒᵖ] A) ≃ (M →ₗ[Bᵐᵒᵖ] B) :=
    { toFun := fun φ ↦
        { toFun := fun m ↦ ρ (φ m)
          map_add' := fun _ _ ↦ by rw [map_add, map_add]
          map_smul' := fun b m ↦ by
            simp only [RingHom.id_apply, MulOpposite.smul_eq_mul_unop]
            have hb : b = op (ρ (ρ.symm b.unop)) := by rw [ρ.apply_symm_apply, op_unop]
            rw [hb, hact (ρ.symm b.unop) m, map_smul, MulOpposite.smul_eq_mul_unop, unop_op,
              map_mul, unop_op] }
      invFun := fun ψ ↦
        { toFun := fun m ↦ ρ.symm (ψ m)
          map_add' := fun _ _ ↦ by rw [map_add, map_add]
          map_smul' := fun a m ↦ by
            simp only [RingHom.id_apply, MulOpposite.smul_eq_mul_unop]
            have ha : a • m = op (ρ a.unop) • m := by rw [hact a.unop m, op_unop]
            rw [ha, map_smul, MulOpposite.smul_eq_mul_unop, unop_op, map_mul,
              StarRingEquiv.symm_apply_apply] }
      left_inv := fun φ ↦ by ext m; exact ρ.symm_apply_apply (φ m)
      right_inv := fun ψ ↦ by ext m; exact ρ.apply_symm_apply (ψ m) }
  have hcomp : (mapEquiv ρ hact h).toDual = post ∘ h.toDual := by funext u; ext v; simp [post]
  rw [isInvertible_def, isInvertible_def, hcomp,
    Function.Bijective.of_comp_iff' post.bijective h.toDual]
end Map
end Functoriality

/-! ### Projective inverse-Gram reconstruction -/

section ProjectiveSplitting
variable {A : Type u} {M : Type v} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M] {ι : Type*}

/-- Projection matrix entry `p_{k j} = ν (e j) k` for generators `e` and coordinate map `ν`. -/
def splitProj (e : ι → M) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (k j : ι) : A := ν (e j) k

/-- Definitional unfolding of `splitProj`. -/
theorem splitProj_def (e : ι → M) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (k j : ι) :
    splitProj e ν k j = ν (e j) k := by rfl

/-- The `i`-th coordinate functional `M →ₗ[Aᵐᵒᵖ] A` from `ν : M →ₗ[Aᵐᵒᵖ] (ι → A)`. -/
def coordLinear (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (i : ι) : M →ₗ[Aᵐᵒᵖ] A :=
  (LinearMap.proj (R := Aᵐᵒᵖ) (φ := fun _ : ι ↦ A) i).comp ν

/-- Definitional unfolding of `coordLinear`. -/
theorem coordLinear_def (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (i : ι) :
    coordLinear ν i = (LinearMap.proj (R := Aᵐᵒᵖ) (φ := fun _ : ι ↦ A) i).comp ν := by rfl

/-- Evaluation of `coordLinear ν i`. -/
@[simp, grind =] theorem coordLinear_apply (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (i : ι) (m : M) :
    coordLinear ν i m = ν m i := by rfl

/-- Evaluating `coordLinear ν i` on `e j` gives `splitProj e ν i j`. -/
theorem coordLinear_gen (e : ι → M) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (i j : ι) :
    coordLinear ν i (e j) = splitProj e ν i j := by rfl

section FiniteSplitting
variable [Fintype ι]
/-- Reconstruction of each generator `e j` from `splitProj e ν`. -/
theorem sum_op_splitProj_smul {e : ι → M} {ν : M →ₗ[Aᵐᵒᵖ] (ι → A)}
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (j : ι) :
    ∑ k, op (splitProj e ν k j) • e k = e j := hsplit (e j)

/-- Left multiplication by `splitProj e ν` fixes every coordinate vector `ν m`. -/
theorem sum_splitProj_mul_coord {e : ι → M} {ν : M →ₗ[Aᵐᵒᵖ] (ι → A)}
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (i : ι) (m : M) :
    ∑ k, splitProj e ν i k * ν m k = ν m i := by
  have h1 := congrFun (congrArg ν (hsplit m)) i
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    MulOpposite.smul_eq_mul_unop, unop_op, splitProj_def] using h1

/-- Idempotence of the projection matrix `splitProj e ν`: `p * p = p`. -/
theorem sum_splitProj_mul_splitProj {e : ι → M} {ν : M →ₗ[Aᵐᵒᵖ] (ι → A)}
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (i j : ι) :
    ∑ k, splitProj e ν i k * splitProj e ν k j = splitProj e ν i j :=
  sum_splitProj_mul_coord hsplit i (e j)

/-- Right `A`-linear combination map `(ι → A) →ₗ[Aᵐᵒᵖ] M`, `c ↦ ∑ i, op (c i) • e i`. -/
def rightLinearCombination (e : ι → M) : (ι → A) →ₗ[Aᵐᵒᵖ] M where
  toFun c := ∑ i, op (c i) • e i
  map_add' _ _ := by simp only [Pi.add_apply, op_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [RingHom.id_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [op_mul, op_unop, mul_smul]

/-- Definitional unfolding of `rightLinearCombination`. -/
theorem rightLinearCombination_def (e : ι → M) :
    (rightLinearCombination (A := A) e : (ι → A) → M) = fun c ↦ ∑ i, op (c i) • e i := by rfl

/-- Evaluation of `rightLinearCombination`. -/
@[simp, grind =] theorem rightLinearCombination_apply (e : ι → M) (c : ι → A) :
    rightLinearCombination (A := A) e c = ∑ i, op (c i) • e i := by rfl

/-- Every finitely generated projective right `A`-module admits a right `A`-linear coordinate
splitting for any finite generating family `e : ι → M`. -/
theorem exists_rightSplit_of_projective [Module.Projective Aᵐᵒᵖ M] {e : ι → M}
    (hgen : Submodule.span Aᵐᵒᵖ (Set.range e) = ⊤) :
    ∃ ν : M →ₗ[Aᵐᵒᵖ] (ι → A), ∀ m, ∑ i, op (ν m i) • e i = m := by
  classical
  have hsurj : Function.Surjective (rightLinearCombination (A := A) e) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hgen, Submodule.span_le]
    rintro m ⟨j, rfl⟩
    refine ⟨Pi.single j (1 : A), ?_⟩
    simp [rightLinearCombination_apply, Pi.single_apply, apply_ite op]
  obtain ⟨ν, hν⟩ := Module.projective_lifting_property
    (rightLinearCombination (A := A) e) LinearMap.id hsurj
  exact ⟨ν, fun m ↦ DFunLike.congr_fun hν m⟩
end FiniteSplitting
end ProjectiveSplitting

section InverseGram
variable {A : Type u} {M : Type v} [Ring A] [StarRing A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
variable {h : StarHermitianForm A M} {ι : Type*}

/-- The `i`-th dual generator `dualGen hh ν i ∈ M`, with `h (dualGen hh ν i) m = ν m i`. -/
noncomputable def dualGen (hh : h.IsInvertible) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (i : ι) : M :=
  hh.dualInv (coordLinear ν i)

/-- Definitional unfolding of `dualGen`. -/
theorem dualGen_def (hh : h.IsInvertible) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (i : ι) :
    dualGen hh ν i = hh.dualInv (coordLinear ν i) := by rfl

/-- Pairing `dualGen hh ν i` on the left with `m` extracts `ν m i`. -/
@[simp, grind =] theorem apply_dualGen_left (hh : h.IsInvertible) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A))
    (i : ι) (m : M) : h (dualGen hh ν i) m = ν m i := hh.apply_dualInv (coordLinear ν i) m

/-- Pairing `m` on the left with `dualGen hh ν i` yields `star (ν m i)`. -/
@[simp, grind =] theorem apply_dualGen_right (hh : h.IsInvertible) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A))
    (m : M) (i : ι) : h m (dualGen hh ν i) = star (ν m i) := by
  rw [← h.star_apply, apply_dualGen_left]

/-- Inverse Gram matrix entry `h^{i j} = h (dualGen hh ν i) (dualGen hh ν j)`. -/
noncomputable def invGramOfSplit (hh : h.IsInvertible) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (i j : ι) : A :=
  h (dualGen hh ν i) (dualGen hh ν j)

/-- Definitional unfolding of `invGramOfSplit`. -/
theorem invGramOfSplit_def (hh : h.IsInvertible) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (i j : ι) :
    invGramOfSplit hh ν i j = h (dualGen hh ν i) (dualGen hh ν j) := by rfl

/-- `invGramOfSplit hh ν i j` equals the `i`-th coordinate of the `j`-th dual generator. -/
theorem invGramOfSplit_eq_coord (hh : h.IsInvertible) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (i j : ι) :
    invGramOfSplit hh ν i j = ν (dualGen hh ν j) i := apply_dualGen_left hh ν i (dualGen hh ν j)

/-- Conjugate symmetry of `invGramOfSplit`: `star (h^{i j}) = h^{j i}`. -/
@[simp, grind =] theorem star_invGramOfSplit (hh : h.IsInvertible) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A))
    (i j : ι) : star (invGramOfSplit hh ν i j) = invGramOfSplit hh ν j i :=
  h.star_apply (dualGen hh ν i) (dualGen hh ν j)

section FiniteInverseGram
variable [Fintype ι] {e : ι → M} {ν : M →ₗ[Aᵐᵒᵖ] (ι → A)}

/-- Expanding a dual generator in terms of `e` uses the columns of `invGramOfSplit`. -/
theorem sum_op_invGramOfSplit_smul (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (j : ι) :
    ∑ k, op (invGramOfSplit hh ν k j) • e k = dualGen hh ν j := by
  simpa only [invGramOfSplit_eq_coord] using hsplit (dualGen hh ν j)

/-- Multiplying `invGramOfSplit` against the pairings `h (e k) m` recovers `ν m i`. -/
theorem sum_invGramOfSplit_mul_apply (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (i : ι) (m : M) :
    ∑ k, invGramOfSplit hh ν i k * h (e k) m = ν m i := by
  have h1 := congrArg (fun u ↦ h u m) (sum_op_invGramOfSplit_smul hh hsplit i)
  simp only [h.sum_left, h.op_smul_left, star_invGramOfSplit, apply_dualGen_left] at h1; exact h1

/-- Left inverse-Gram identity: `∑ k, h^{i k} * h(e_k, e_j) = p_{i j}`. -/
theorem sum_invGramOfSplit_mul_gram (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (i j : ι) :
    ∑ k, invGramOfSplit hh ν i k * h (e k) (e j) = splitProj e ν i j :=
  sum_invGramOfSplit_mul_apply hh hsplit i (e j)

/-- Right inverse-Gram identity: `∑ k, h(e_i, e_k) * h^{k j} = star (p_{j i})`. -/
theorem sum_gram_mul_invGramOfSplit (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (i j : ι) :
    ∑ k, h (e i) (e k) * invGramOfSplit hh ν k j = star (splitProj e ν j i) := by
  have h1 := congrArg star (sum_invGramOfSplit_mul_gram hh hsplit j i)
  simpa only [star_sum, star_mul, h.star_apply, star_invGramOfSplit] using h1

/-- Left absorption of `splitProj` by `invGramOfSplit`: `p * h⁻¹ = h⁻¹`. -/
theorem sum_splitProj_mul_invGramOfSplit (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (i j : ι) :
    ∑ k, splitProj e ν i k * invGramOfSplit hh ν k j = invGramOfSplit hh ν i j := by
  simpa only [invGramOfSplit_eq_coord] using sum_splitProj_mul_coord hsplit i (dualGen hh ν j)

/-- Right absorption of `star pᵀ` by `invGramOfSplit`: `h⁻¹ * p^* = h⁻¹`. -/
theorem sum_invGramOfSplit_mul_star_splitProj (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (i j : ι) :
    ∑ k, invGramOfSplit hh ν i k * star (splitProj e ν j k) = invGramOfSplit hh ν i j := by
  have h1 := congrArg star (sum_splitProj_mul_invGramOfSplit hh hsplit j i)
  simpa only [star_sum, star_mul, star_invGramOfSplit] using h1

/-- Generalized inverse identity `h_mat * h⁻¹ * h_mat = h_mat` on generators. -/
theorem sum_gram_mul_invGramOfSplit_mul_gram (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (i j : ι) :
    ∑ k, ∑ l, h (e i) (e k) * invGramOfSplit hh ν k l * h (e l) (e j) = h (e i) (e j) := by
  calc ∑ k, ∑ l, h (e i) (e k) * invGramOfSplit hh ν k l * h (e l) (e j)
      = ∑ k, h (e i) (e k) * ∑ l, invGramOfSplit hh ν k l * h (e l) (e j) := by
          simp only [mul_assoc, Finset.mul_sum]
    _ = ∑ k, h (e i) (e k) * splitProj e ν k j := by
          simp only [sum_invGramOfSplit_mul_gram hh hsplit]
    _ = h (e i) (∑ k, op (splitProj e ν k j) • e k) := by simp only [h.sum_right, h.op_smul_right]
    _ = h (e i) (e j) := by rw [sum_op_splitProj_smul hsplit j]

/-- Generalized inverse identity `h⁻¹ * h_mat * h⁻¹ = h⁻¹`. -/
theorem sum_invGramOfSplit_mul_gram_mul_invGramOfSplit (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (i j : ι) :
    ∑ k, ∑ l, invGramOfSplit hh ν i k * h (e k) (e l) * invGramOfSplit hh ν l j =
      invGramOfSplit hh ν i j := by
  calc ∑ k, ∑ l, invGramOfSplit hh ν i k * h (e k) (e l) * invGramOfSplit hh ν l j
      = ∑ l, (∑ k, invGramOfSplit hh ν i k * h (e k) (e l)) * invGramOfSplit hh ν l j := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ l, splitProj e ν i l * invGramOfSplit hh ν l j := by
          simp only [sum_invGramOfSplit_mul_gram hh hsplit]
    _ = invGramOfSplit hh ν i j := sum_splitProj_mul_invGramOfSplit hh hsplit i j

/-- Vector reconstruction via the inverse Gram matrix:
`∑ k, ∑ l, op (h^{k l} * h(e_l, m)) • e_k = m`. -/
theorem sum_op_invGramOfSplit_mul_apply_smul (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (m : M) :
    ∑ k, ∑ l, op (invGramOfSplit hh ν k l * h (e l) m) • e k = m := by
  calc ∑ k, ∑ l, op (invGramOfSplit hh ν k l * h (e l) m) • e k
      = ∑ k, op (∑ l, invGramOfSplit hh ν k l * h (e l) m) • e k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_smul]
          exact congrArg (· • e k) (map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ)
            (fun l ↦ invGramOfSplit hh ν k l * h (e l) m) Finset.univ).symm
    _ = ∑ k, op (ν m k) • e k := by simp only [sum_invGramOfSplit_mul_apply hh hsplit]
    _ = m := hsplit m

/-- Generator reconstruction: `∑ k, ∑ l, op (h^{k l} * h(e_l, e_i)) • e_k = e_i`. -/
theorem sum_op_invGramOfSplit_mul_gram_smul (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (i : ι) :
    ∑ k, ∑ l, op (invGramOfSplit hh ν k l * h (e l) (e i)) • e k = e i :=
  sum_op_invGramOfSplit_mul_apply_smul hh hsplit (e i)

/-- Dual-generator frame expansion: `∑ l, op (h (e l) m) • dualGen hh ν l = m`. -/
theorem sum_op_apply_smul_dualGen (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) (m : M) :
    ∑ l, op (h (e l) m) • dualGen hh ν l = m := by
  calc ∑ l, op (h (e l) m) • dualGen hh ν l
      = ∑ l, op (h (e l) m) • ∑ k, op (invGramOfSplit hh ν k l) • e k := by
          simp only [sum_op_invGramOfSplit_smul hh hsplit]
    _ = ∑ l, ∑ k, op (invGramOfSplit hh ν k l * h (e l) m) • e k := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ← op_mul]
    _ = ∑ k, ∑ l, op (invGramOfSplit hh ν k l * h (e l) m) • e k := Finset.sum_comm
    _ = m := sum_op_invGramOfSplit_mul_apply_smul hh hsplit m

/-- Existential summary for inverse-Gram reconstruction from a finite right-module splitting. -/
theorem exists_invGram_of_split (hh : h.IsInvertible)
    (hsplit : ∀ m, ∑ i, op (ν m i) • e i = m) :
    ∃ g : ι → ι → A,
      (∀ i j, star (g i j) = g j i) ∧
      (∀ i j, ∑ k, g i k * h (e k) (e j) = splitProj e ν i j) ∧
      (∀ i j, ∑ k, h (e i) (e k) * g k j = star (splitProj e ν j i)) ∧
      (∀ i m, ∑ k, g i k * h (e k) m = ν m i) ∧
      (∀ m, ∑ k, ∑ l, op (g k l * h (e l) m) • e k = m) ∧
      (∀ i, ∑ k, ∑ l, op (g k l * h (e l) (e i)) • e k = e i) :=
  ⟨invGramOfSplit hh ν, star_invGramOfSplit hh ν, sum_invGramOfSplit_mul_gram hh hsplit,
    sum_gram_mul_invGramOfSplit hh hsplit, sum_invGramOfSplit_mul_apply hh hsplit,
    sum_op_invGramOfSplit_mul_apply_smul hh hsplit, sum_op_invGramOfSplit_mul_gram_smul hh hsplit⟩

/-- Inverse-Gram reconstruction on any finitely generated projective right `A`-module with a finite
generating family `e : ι → M` and an invertible `*`-Hermitian form `h`. -/
theorem exists_invGram_of_projective [Module.Projective Aᵐᵒᵖ M] (hh : h.IsInvertible)
    (hgen : Submodule.span Aᵐᵒᵖ (Set.range e) = ⊤) :
    ∃ g : ι → ι → A,
      (∀ i j, star (g i j) = g j i) ∧
      (∀ m, ∑ k, ∑ l, op (g k l * h (e l) m) • e k = m) ∧
      (∀ i, ∑ k, ∑ l, op (g k l * h (e l) (e i)) • e k = e i) := by
  obtain ⟨ν, hsplit⟩ := exists_rightSplit_of_projective hgen
  obtain ⟨g, hstar, _, _, _, hvec, hgen'⟩ := exists_invGram_of_split hh hsplit
  exact ⟨g, hstar, hvec, hgen'⟩
end FiniteInverseGram
end InverseGram

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses
/-- Positive witness: the canonical `*`-Hermitian form on `ℂ` is invertible. -/
theorem isInvertible_self_complex : (StarHermitianForm.self ℂ).IsInvertible := isInvertible_self ℂ

/-- Negative witness: the zero `*`-Hermitian form on `ℂ` is not invertible. -/
theorem not_isInvertible_zero_complex : ¬(0 : StarHermitianForm ℂ ℂ).IsInvertible :=
  not_isInvertible_zero

/-- Positive witness on `Fin 2 → ℂ`: the canonical `*`-Hermitian form is invertible. -/
theorem isInvertible_pi_complex_finTwo : (StarHermitianForm.pi ℂ (Fin 2)).IsInvertible :=
  isInvertible_pi ℂ (Fin 2)

/-- The degenerate rank-one `*`-Hermitian form `(u, v) ↦ star (u 0) * v 0` on `Fin 2 → ℂ`. -/
def rankOneComplexFinTwo : StarHermitianForm ℂ (Fin 2 → ℂ) :=
  comap (LinearMap.proj (R := ℂᵐᵒᵖ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2))
    (StarHermitianForm.self ℂ)

/-- Definitional unfolding of `rankOneComplexFinTwo`. -/
theorem rankOneComplexFinTwo_def :
    rankOneComplexFinTwo =
      comap (LinearMap.proj (R := ℂᵐᵒᵖ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2))
        (StarHermitianForm.self ℂ) := by rfl

/-- Evaluation of `rankOneComplexFinTwo`. -/
@[simp, grind =] theorem rankOneComplexFinTwo_apply (u v : Fin 2 → ℂ) :
    rankOneComplexFinTwo u v = star (u 0) * v 0 := by rfl

/-- `rankOneComplexFinTwo` is nonzero. -/
theorem rankOneComplexFinTwo_ne_zero : rankOneComplexFinTwo ≠ 0 := by
  intro h0
  have hev : rankOneComplexFinTwo (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
    simpa only [zero_apply] using congrArg (fun f ↦ f (fun _ ↦ 1) (fun _ ↦ 1)) h0
  simp at hev

/-- `rankOneComplexFinTwo` is not invertible, witnessing `h ≠ 0` does not imply invertibility. -/
theorem not_isInvertible_rankOneComplexFinTwo : ¬rankOneComplexFinTwo.IsInvertible := by
  intro hh
  have hker : Pi.single (1 : Fin 2) (1 : ℂ) = 0 :=
    hh.eq_zero_of_forall_apply_eq_zero fun v ↦ by simp [rankOneComplexFinTwo_apply]
  have h1 := congrFun hker (1 : Fin 2); simp at h1

/-- Existential non-vacuity witness for `IsInvertible` on `ℂ`. -/
theorem exists_isInvertible_complex : ∃ h : StarHermitianForm ℂ ℂ, h.IsInvertible :=
  ⟨StarHermitianForm.self ℂ, isInvertible_self_complex⟩

/-- Existential non-tautology witness for `¬IsInvertible` on `ℂ`. -/
theorem exists_not_isInvertible_complex : ∃ h : StarHermitianForm ℂ ℂ, ¬h.IsInvertible :=
  ⟨0, not_isInvertible_zero_complex⟩

/-- Existential witness on `Fin 2 → ℂ` separating `h ≠ 0` from `h.IsInvertible`. -/
theorem exists_ne_zero_not_isInvertible_complex :
    ∃ h : StarHermitianForm ℂ (Fin 2 → ℂ), h ≠ 0 ∧ ¬h.IsInvertible :=
  ⟨rankOneComplexFinTwo, rankOneComplexFinTwo_ne_zero, not_isInvertible_rankOneComplexFinTwo⟩
end Witnesses

end StarHermitianForm

end TauCeti
