module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Star.Free

/-!
# Matrix Skew Derivations and Characteristic Predicates for Skew Free Extensions

Over an arbitrary (not necessarily commutative) unital associative ring `R`, an arity `n : ℕ`, and
a unital ring homomorphism `σ : R →+* Matrix (Fin n) (Fin n) R`, this module develops the
foundations of matrix right/left `σ`-derivations and the axiomatic predicates for skew free ring
extensions $R\langle X_1, \dots, X_n; \sigma, \delta \rangle$ (Ferreira–Fornaroli–Sánchez):

1. **Right-splitting of free monoid words**: `PaperLib.FreeMonoid.splitLast` decomposing every word
   `w : FreeMonoid α` as `none` (when `w = 1`) or `some (m, a)` (when `w = m * FreeMonoid.of a`).
2. **Matrix right and left `σ`-derivations**: `PaperLib.MatrixRightSigmaDerivation σ` and
   `PaperLib.MatrixLeftSigmaDerivation σ` with additive group structures, identity vanishing, inner
   matrix skew derivations `inner`, and exact `MulOpposite` duality via
   `PaperLib.RingHom.oppositeMatrix`.
3. **Characteristic predicates and opposite duality**: `PaperLib.IsSkewFreeExtension σ δ ι x` and
   `PaperLib.IsLeftSkewFreeExtension σ δ ι x`, unconditional faithfulness of `ι` and `x`, joint
   nontriviality of `R` and `S` when `n ≠ 0`, `RingEquiv` invariance, and `MulOpposite` duality.

## Main definitions

- `PaperLib.FreeMonoid.splitLast`: right-splitting of words in `FreeMonoid α`.
- `PaperLib.RingHom.oppositeMatrix`: transpose-opposite matrix ring homomorphism
  `Rᵐᵒᵖ →+* Matrix (Fin n) (Fin n) Rᵐᵒᵖ`.
- `PaperLib.MatrixRightSigmaDerivation`, `PaperLib.MatrixRightSigmaDerivation.inner`,
  `PaperLib.MatrixLeftSigmaDerivation`, `PaperLib.MatrixLeftSigmaDerivation.inner`,
  `PaperLib.MatrixRightSigmaDerivation.oppositeAddEquiv`: matrix right and left `σ`-derivations,
  inner derivations, and opposite duality equivalence.
- `PaperLib.IsSkewFreeExtension`, `PaperLib.IsLeftSkewFreeExtension`: characteristic predicates for
  right and left skew free ring extensions.

## Main results

- `PaperLib.FreeMonoid.splitLast_eq_none_iff`, `PaperLib.FreeMonoid.splitLast_eq_some_iff`,
  `PaperLib.FreeMonoid.snoc_induction`.
- `PaperLib.IsSkewFreeExtension.scalar_injective`, `PaperLib.IsSkewFreeExtension.X_injective`,
  `PaperLib.IsSkewFreeExtension.nontrivial_of_neZero`, `PaperLib.IsSkewFreeExtension.of_ringEquiv`,
  `PaperLib.IsSkewFreeExtension.ringEquiv_iff`, `PaperLib.IsSkewFreeExtension.mulOpposite`,
  `PaperLib.IsLeftSkewFreeExtension.mulOpposite`,
  `PaperLib.isLeftSkewFreeExtension_mulOpposite_iff`.

## References

- P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, Cambridge University Press,
  2006, doi:10.1017/cbo9780511542794.
- K. R. Goodearl and R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings*,
  Cambridge University Press, 2004, doi:10.1017/cbo9780511841699.
- V. K. Kharchenko and A. Z. Popov, *Skew derivations of prime rings*, Comm. Algebra **20**
  (1992), doi:10.1080/00927879208824517.
-/

public section

universe u v w

namespace PaperLib

/-! ### 1. Right-splitting of free monoid words -/

namespace FreeMonoid

open _root_.FreeMonoid

variable {α : Type*}

/-- Decomposes a word `w : FreeMonoid α` from the right: `none` when `w = 1`, and `some (m, a)`
when `w = m * FreeMonoid.of a`. -/
def splitLast (w : FreeMonoid α) : Option (FreeMonoid α × α) :=
  match w.toList.reverse with
  | [] => none
  | a :: l => some (ofList l.reverse, a)

/-- Definitional characterization of `PaperLib.FreeMonoid.splitLast`. -/
theorem splitLast_def (w : FreeMonoid α) :
    splitLast w = match w.toList.reverse with
      | [] => none
      | a :: l => some (ofList l.reverse, a) := by rfl

@[simp, grind =] theorem splitLast_one : splitLast (1 : FreeMonoid α) = none := by rfl

@[simp, grind =] theorem splitLast_mul_of (m : FreeMonoid α) (a : α) :
    splitLast (m * of a) = some (m, a) := by simp [splitLast_def]

@[simp, grind =] theorem splitLast_of (a : α) : splitLast (of a) = some (1, a) := by rfl

/-- `splitLast w = none` if and only if `w = 1`. -/
theorem splitLast_eq_none_iff {w : FreeMonoid α} : splitLast w = none ↔ w = 1 := by
  rw [splitLast_def]
  cases h : w.toList.reverse with
  | nil => simp only [true_iff]; ext1; exact List.reverse_eq_nil_iff.mp h
  | cons a l => simp only [reduceCtorEq, false_iff]; rintro rfl; simp at h

/-- `splitLast w = some (m, a)` if and only if `w = m * FreeMonoid.of a`. -/
theorem splitLast_eq_some_iff {w m : FreeMonoid α} {a : α} :
    splitLast w = some (m, a) ↔ w = m * of a := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, splitLast_mul_of]⟩
  rw [splitLast_def] at h
  cases hr : w.toList.reverse with
  | nil => simp [hr] at h
  | cons b l =>
    simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    ext1
    have hw : w.toList = l.reverse ++ [b] := by simpa using congrArg List.reverse hr
    simpa [toList_mul] using hw

/-- Induction principle on `FreeMonoid α` by appending generators on the right. -/
theorem snoc_induction {motive : FreeMonoid α → Prop} (one : motive 1)
    (snoc : ∀ (m : FreeMonoid α) (a : α), motive m → motive (m * of a)) (w : FreeMonoid α) :
    motive w := by
  suffices ∀ l : List α, motive (ofList l.reverse) by simpa using this w.toList.reverse
  intro l
  induction l with
  | nil => exact one
  | cons a l ih =>
    have heq : ofList (a :: l).reverse = ofList l.reverse * of a := by ext1; simp [toList_mul]
    exact heq ▸ snoc (ofList l.reverse) a ih

end FreeMonoid

/-! ### 2. Matrix right and left `σ`-derivations and opposite duality -/

namespace RingHom

/-- Transpose-opposite matrix ring homomorphism `Rᵐᵒᵖ →+* Matrix (Fin n) (Fin n) Rᵐᵒᵖ` induced by
`σ : R →+* Matrix (Fin n) (Fin n) R`, sending `op r` at entry `(j, i)` to `op (σ r i j)`. -/
def oppositeMatrix {R : Type*} [Semiring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) : Rᵐᵒᵖ →+* Matrix (Fin n) (Fin n) Rᵐᵒᵖ where
  toFun r := Matrix.of fun j i ↦ MulOpposite.op (σ r.unop i j)
  map_one' := by ext j i; by_cases hji : j = i <;> simp [Matrix.one_apply, hji, eq_comm]
  map_mul' r s := by
    ext j i
    simp only [MulOpposite.unop_mul, map_mul, Matrix.mul_apply, Matrix.of_apply]
    exact (map_sum (MulOpposite.opAddEquiv (α := R))
      (fun k ↦ σ s.unop i k * σ r.unop k j) Finset.univ).trans (by simp [MulOpposite.op_mul])
  map_zero' := by ext j i; simp
  map_add' r s := by ext j i; simp [MulOpposite.op_add]

/-- Definitional formula for `PaperLib.RingHom.oppositeMatrix`. -/
theorem oppositeMatrix_def {R : Type*} [Semiring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (r : Rᵐᵒᵖ) :
    oppositeMatrix σ r = Matrix.of fun j i ↦ MulOpposite.op (σ r.unop i j) := by rfl

@[simp, grind =] theorem oppositeMatrix_apply {R : Type*} [Semiring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (r : Rᵐᵒᵖ) (j i : Fin n) :
    oppositeMatrix σ r j i = MulOpposite.op (σ r.unop i j) := by rfl

end RingHom

/-- A matrix right `σ`-derivation on a ring `R` with respect to
`σ : R →+* Matrix (Fin n) (Fin n) R`: an additive homomorphism `δ : R →+ (Fin n → R)` satisfying
`δ (r * s) = Matrix.vecMul (δ r) (σ s) + r • δ s`. -/
structure MatrixRightSigmaDerivation {R : Type*} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) extends R →+ (Fin n → R) where
  /-- Matrix right `σ`-Leibniz rule `δ (r * s) = vecMul (δ r) (σ s) + r • δ s`. -/
  map_mul' : ∀ r s : R,
    toAddMonoidHom (r * s) = Matrix.vecMul (toAddMonoidHom r) (σ s) + r • toAddMonoidHom s

namespace MatrixRightSigmaDerivation

variable {R : Type*} [Ring R] {n : ℕ} {σ : R →+* Matrix (Fin n) (Fin n) R}

/-- Coercion of a `MatrixRightSigmaDerivation` to `R → Fin n → R`. -/
instance instFunLike : FunLike (MatrixRightSigmaDerivation σ) R (Fin n → R) where
  coe δ := δ.toAddMonoidHom
  coe_injective δ₁ δ₂ h := by cases δ₁; cases δ₂; congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance for `MatrixRightSigmaDerivation σ`. -/
instance instAddMonoidHomClass :
    AddMonoidHomClass (MatrixRightSigmaDerivation σ) R (Fin n → R) where
  map_add δ := δ.toAddMonoidHom.map_add
  map_zero δ := δ.toAddMonoidHom.map_zero

@[ext] theorem ext {δ₁ δ₂ : MatrixRightSigmaDerivation σ} (h : ∀ r : R, δ₁ r = δ₂ r) : δ₁ = δ₂ :=
  DFunLike.ext _ _ h

/-- Coordinatewise extensionality for `MatrixRightSigmaDerivation σ`. -/
theorem ext_apply {δ₁ δ₂ : MatrixRightSigmaDerivation σ}
    (h : ∀ (r : R) (j : Fin n), δ₁ r j = δ₂ r j) : δ₁ = δ₂ :=
  ext fun r ↦ funext (h r)

/-- The underlying `AddMonoidHom` determines a `MatrixRightSigmaDerivation` uniquely. -/
theorem toAddMonoidHom_injective :
    Function.Injective (toAddMonoidHom : MatrixRightSigmaDerivation σ → (R →+ (Fin n → R))) :=
  fun _ _ h ↦ ext fun r ↦ DFunLike.congr_fun h r

@[simp, grind =] theorem coe_toAddMonoidHom (δ : MatrixRightSigmaDerivation σ) :
    ⇑δ.toAddMonoidHom = δ := by rfl

/-- Vector form of the matrix right `σ`-Leibniz rule. -/
theorem map_mul (δ : MatrixRightSigmaDerivation σ) (r s : R) :
    δ (r * s) = Matrix.vecMul (δ r) (σ s) + r • δ s := δ.map_mul' r s

@[simp, grind =] theorem map_mul_apply (δ : MatrixRightSigmaDerivation σ) (r s : R) (j : Fin n) :
    δ (r * s) j = (∑ i : Fin n, δ r i * σ s i j) + r * δ s j := by rw [δ.map_mul r s]; rfl

/-- Every matrix right `σ`-derivation vanishes at `1 : R`. -/
@[simp, grind =] theorem map_one (δ : MatrixRightSigmaDerivation σ) : δ 1 = 0 := by
  ext j
  have h := δ.map_mul_apply 1 1 j
  rw [mul_one, σ.map_one, one_mul] at h
  have hsum : (∑ i : Fin n, δ 1 i * (1 : Matrix (Fin n) (Fin n) R) i j) = δ 1 j := by
    simp [Matrix.one_apply]
  rw [hsum] at h
  exact add_eq_left.mp h.symm

@[simp, grind =] theorem map_natCast (δ : MatrixRightSigmaDerivation σ) (k : ℕ) : δ (k : R) = 0 :=
  by rw [← nsmul_one, map_nsmul, map_one, nsmul_zero]

@[simp, grind =] theorem map_intCast (δ : MatrixRightSigmaDerivation σ) (z : ℤ) : δ (z : R) = 0 :=
  by rw [← zsmul_one, map_zsmul, map_one, zsmul_zero]

/-- Zero matrix right `σ`-derivation. -/
instance instZero : Zero (MatrixRightSigmaDerivation σ) := ⟨⟨0, fun _ _ ↦ by ext j; simp⟩⟩

/-- Pointwise addition of matrix right `σ`-derivations. -/
instance instAdd : Add (MatrixRightSigmaDerivation σ) where
  add δ₁ δ₂ := ⟨δ₁.toAddMonoidHom + δ₂.toAddMonoidHom, fun r s ↦ by
    ext j
    change δ₁ (r * s) j + δ₂ (r * s) j =
      (∑ i, (δ₁ r i + δ₂ r i) * σ s i j) + r * (δ₁ s j + δ₂ s j)
    simp only [map_mul_apply, add_mul, Finset.sum_add_distrib, mul_add]; abel⟩

/-- Pointwise negation of a matrix right `σ`-derivation. -/
instance instNeg : Neg (MatrixRightSigmaDerivation σ) where
  neg δ := ⟨-δ.toAddMonoidHom, fun r s ↦ by
    ext j
    change -(δ (r * s) j) = (∑ i, -(δ r i) * σ s i j) + r * -(δ s j)
    simp only [map_mul_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]; abel⟩

/-- Pointwise subtraction of matrix right `σ`-derivations. -/
instance instSub : Sub (MatrixRightSigmaDerivation σ) where
  sub δ₁ δ₂ := ⟨δ₁.toAddMonoidHom - δ₂.toAddMonoidHom, fun r s ↦ by
    ext j
    change δ₁ (r * s) j - δ₂ (r * s) j =
      (∑ i, (δ₁ r i - δ₂ r i) * σ s i j) + r * (δ₁ s j - δ₂ s j)
    simp only [map_mul_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]; abel⟩

/-- Pointwise `ℕ`-scalar multiplication on `MatrixRightSigmaDerivation σ`. -/
instance instSMulNat : SMul ℕ (MatrixRightSigmaDerivation σ) where
  smul k δ := ⟨k • δ.toAddMonoidHom, fun r s ↦ by
    ext j
    change k • δ (r * s) j = (∑ i, (k • δ r i) * σ s i j) + r * (k • δ s j)
    simp only [map_mul_apply, smul_add, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]⟩

/-- Pointwise `ℤ`-scalar multiplication on `MatrixRightSigmaDerivation σ`. -/
instance instSMulInt : SMul ℤ (MatrixRightSigmaDerivation σ) where
  smul z δ := ⟨z • δ.toAddMonoidHom, fun r s ↦ by
    ext j
    change z • δ (r * s) j = (∑ i, (z • δ r i) * σ s i j) + r * (z • δ s j)
    simp only [map_mul_apply, smul_add, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]⟩

@[simp, grind =] theorem zero_apply (r : R) : (0 : MatrixRightSigmaDerivation σ) r = 0 := by rfl

@[simp, grind =] theorem add_apply (δ₁ δ₂ : MatrixRightSigmaDerivation σ) (r : R) :
    (δ₁ + δ₂) r = δ₁ r + δ₂ r := by rfl

@[simp, grind =] theorem neg_apply (δ : MatrixRightSigmaDerivation σ) (r : R) : (-δ) r = -δ r := by
  rfl

@[simp, grind =] theorem sub_apply (δ₁ δ₂ : MatrixRightSigmaDerivation σ) (r : R) :
    (δ₁ - δ₂) r = δ₁ r - δ₂ r := by rfl

@[simp, grind =] theorem nsmul_apply (k : ℕ) (δ : MatrixRightSigmaDerivation σ) (r : R) :
    (k • δ) r = k • δ r := by rfl

@[simp, grind =] theorem zsmul_apply (z : ℤ) (δ : MatrixRightSigmaDerivation σ) (r : R) :
    (z • δ) r = z • δ r := by rfl

/-- Pointwise abelian group structure on `MatrixRightSigmaDerivation σ`. -/
instance instAddCommGroup : AddCommGroup (MatrixRightSigmaDerivation σ) :=
  toAddMonoidHom_injective.addCommGroup toAddMonoidHom rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Inner matrix right `σ`-derivation determined by `c : Fin n → R`, sending `r` to
`r • c - Matrix.vecMul c (σ r)`. -/
def inner (σ : R →+* Matrix (Fin n) (Fin n) R) (c : Fin n → R) :
    MatrixRightSigmaDerivation σ where
  toAddMonoidHom :=
    { toFun := fun r ↦ r • c - Matrix.vecMul c (σ r)
      map_zero' := by ext j; simp
      map_add' := fun r s ↦ by
        ext j
        change (r + s) * c j - ∑ i, c i * σ (r + s) i j =
          (r * c j - ∑ i, c i * σ r i j) + (s * c j - ∑ i, c i * σ s i j)
        simp only [add_mul, σ.map_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]; abel }
  map_mul' r s := by
    ext j
    change (r * s) * c j - ∑ i, c i * σ (r * s) i j =
      (∑ i, (r * c i - ∑ k, c k * σ r k i) * σ s i j) + r * (s * c j - ∑ i, c i * σ s i j)
    simp only [σ.map_mul, Matrix.mul_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]; abel

/-- Definitional formula for `MatrixRightSigmaDerivation.inner`. -/
theorem inner_def (σ : R →+* Matrix (Fin n) (Fin n) R) (c : Fin n → R) (r : R) :
    inner σ c r = r • c - Matrix.vecMul c (σ r) := by rfl

@[simp, grind =] theorem inner_apply (σ : R →+* Matrix (Fin n) (Fin n) R) (c : Fin n → R) (r : R)
    (j : Fin n) : inner σ c r j = r * c j - ∑ i : Fin n, c i * σ r i j := by rfl

@[simp] theorem inner_zero (σ : R →+* Matrix (Fin n) (Fin n) R) : inner σ 0 = 0 := by ext r j; simp

end MatrixRightSigmaDerivation

/-- A matrix left `σ`-derivation on a ring `R` with respect to
`σ : R →+* Matrix (Fin n) (Fin n) R`: an additive homomorphism `δ : R →+ (Fin n → R)` satisfying
`δ (r * s) = Matrix.mulVec (σ r) (δ s) + (MulOpposite.op s) • δ r`. -/
structure MatrixLeftSigmaDerivation {R : Type*} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) extends R →+ (Fin n → R) where
  /-- Matrix left `σ`-Leibniz rule `δ (r * s) = mulVec (σ r) (δ s) + (op s) • δ r`. -/
  map_mul' : ∀ r s : R,
    toAddMonoidHom (r * s) =
      Matrix.mulVec (σ r) (toAddMonoidHom s) + (MulOpposite.op s) • toAddMonoidHom r

namespace MatrixLeftSigmaDerivation

variable {R : Type*} [Ring R] {n : ℕ} {σ : R →+* Matrix (Fin n) (Fin n) R}

/-- Coercion of a `MatrixLeftSigmaDerivation` to `R → Fin n → R`. -/
instance instFunLike : FunLike (MatrixLeftSigmaDerivation σ) R (Fin n → R) where
  coe δ := δ.toAddMonoidHom
  coe_injective δ₁ δ₂ h := by cases δ₁; cases δ₂; congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance for `MatrixLeftSigmaDerivation σ`. -/
instance instAddMonoidHomClass :
    AddMonoidHomClass (MatrixLeftSigmaDerivation σ) R (Fin n → R) where
  map_add δ := δ.toAddMonoidHom.map_add
  map_zero δ := δ.toAddMonoidHom.map_zero

@[ext] theorem ext {δ₁ δ₂ : MatrixLeftSigmaDerivation σ} (h : ∀ r : R, δ₁ r = δ₂ r) : δ₁ = δ₂ :=
  DFunLike.ext _ _ h

/-- Coordinatewise extensionality for `MatrixLeftSigmaDerivation σ`. -/
theorem ext_apply {δ₁ δ₂ : MatrixLeftSigmaDerivation σ}
    (h : ∀ (r : R) (i : Fin n), δ₁ r i = δ₂ r i) : δ₁ = δ₂ :=
  ext fun r ↦ funext (h r)

/-- The underlying `AddMonoidHom` determines a `MatrixLeftSigmaDerivation` uniquely. -/
theorem toAddMonoidHom_injective :
    Function.Injective (toAddMonoidHom : MatrixLeftSigmaDerivation σ → (R →+ (Fin n → R))) :=
  fun _ _ h ↦ ext fun r ↦ DFunLike.congr_fun h r

@[simp, grind =] theorem coe_toAddMonoidHom (δ : MatrixLeftSigmaDerivation σ) :
    ⇑δ.toAddMonoidHom = δ := by rfl

/-- Vector form of the matrix left `σ`-Leibniz rule. -/
theorem map_mul (δ : MatrixLeftSigmaDerivation σ) (r s : R) :
    δ (r * s) = Matrix.mulVec (σ r) (δ s) + (MulOpposite.op s) • δ r := δ.map_mul' r s

@[simp, grind =] theorem map_mul_apply (δ : MatrixLeftSigmaDerivation σ) (r s : R) (i : Fin n) :
    δ (r * s) i = (∑ j : Fin n, σ r i j * δ s j) + δ r i * s := by rw [δ.map_mul r s]; rfl

/-- Every matrix left `σ`-derivation vanishes at `1 : R`. -/
@[simp, grind =] theorem map_one (δ : MatrixLeftSigmaDerivation σ) : δ 1 = 0 := by
  ext i
  have h := δ.map_mul_apply 1 1 i
  rw [mul_one, σ.map_one, mul_one] at h
  have hsum : (∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) R) i j * δ 1 j) = δ 1 i := by
    simp [Matrix.one_apply]
  rw [hsum] at h
  exact add_eq_left.mp h.symm

@[simp, grind =] theorem map_natCast (δ : MatrixLeftSigmaDerivation σ) (k : ℕ) : δ (k : R) = 0 :=
  by rw [← nsmul_one, map_nsmul, map_one, nsmul_zero]

@[simp, grind =] theorem map_intCast (δ : MatrixLeftSigmaDerivation σ) (z : ℤ) : δ (z : R) = 0 :=
  by rw [← zsmul_one, map_zsmul, map_one, zsmul_zero]

/-- Zero matrix left `σ`-derivation. -/
instance instZero : Zero (MatrixLeftSigmaDerivation σ) := ⟨⟨0, fun _ _ ↦ by ext i; simp⟩⟩

/-- Pointwise addition of matrix left `σ`-derivations. -/
instance instAdd : Add (MatrixLeftSigmaDerivation σ) where
  add δ₁ δ₂ := ⟨δ₁.toAddMonoidHom + δ₂.toAddMonoidHom, fun r s ↦ by
    ext i
    change δ₁ (r * s) i + δ₂ (r * s) i =
      (∑ j, σ r i j * (δ₁ s j + δ₂ s j)) + (δ₁ r i + δ₂ r i) * s
    simp only [map_mul_apply, mul_add, Finset.sum_add_distrib, add_mul]; abel⟩

/-- Pointwise negation of a matrix left `σ`-derivation. -/
instance instNeg : Neg (MatrixLeftSigmaDerivation σ) where
  neg δ := ⟨-δ.toAddMonoidHom, fun r s ↦ by
    ext i
    change -(δ (r * s) i) = (∑ j, σ r i j * -(δ s j)) + -(δ r i) * s
    simp only [map_mul_apply, mul_neg, Finset.sum_neg_distrib, neg_mul]; abel⟩

/-- Pointwise subtraction of matrix left `σ`-derivations. -/
instance instSub : Sub (MatrixLeftSigmaDerivation σ) where
  sub δ₁ δ₂ := ⟨δ₁.toAddMonoidHom - δ₂.toAddMonoidHom, fun r s ↦ by
    ext i
    change δ₁ (r * s) i - δ₂ (r * s) i =
      (∑ j, σ r i j * (δ₁ s j - δ₂ s j)) + (δ₁ r i - δ₂ r i) * s
    simp only [map_mul_apply, mul_sub, Finset.sum_sub_distrib, sub_mul]; abel⟩

/-- Pointwise `ℕ`-scalar multiplication on `MatrixLeftSigmaDerivation σ`. -/
instance instSMulNat : SMul ℕ (MatrixLeftSigmaDerivation σ) where
  smul k δ := ⟨k • δ.toAddMonoidHom, fun r s ↦ by
    ext i
    change k • δ (r * s) i = (∑ j, σ r i j * (k • δ s j)) + (k • δ r i) * s
    simp only [map_mul_apply, smul_add, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]⟩

/-- Pointwise `ℤ`-scalar multiplication on `MatrixLeftSigmaDerivation σ`. -/
instance instSMulInt : SMul ℤ (MatrixLeftSigmaDerivation σ) where
  smul z δ := ⟨z • δ.toAddMonoidHom, fun r s ↦ by
    ext i
    change z • δ (r * s) i = (∑ j, σ r i j * (z • δ s j)) + (z • δ r i) * s
    simp only [map_mul_apply, smul_add, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]⟩

@[simp, grind =] theorem zero_apply (r : R) : (0 : MatrixLeftSigmaDerivation σ) r = 0 := by rfl

@[simp, grind =] theorem add_apply (δ₁ δ₂ : MatrixLeftSigmaDerivation σ) (r : R) :
    (δ₁ + δ₂) r = δ₁ r + δ₂ r := by rfl

@[simp, grind =] theorem neg_apply (δ : MatrixLeftSigmaDerivation σ) (r : R) : (-δ) r = -δ r := by
  rfl

@[simp, grind =] theorem sub_apply (δ₁ δ₂ : MatrixLeftSigmaDerivation σ) (r : R) :
    (δ₁ - δ₂) r = δ₁ r - δ₂ r := by rfl

@[simp, grind =] theorem nsmul_apply (k : ℕ) (δ : MatrixLeftSigmaDerivation σ) (r : R) :
    (k • δ) r = k • δ r := by rfl

@[simp, grind =] theorem zsmul_apply (z : ℤ) (δ : MatrixLeftSigmaDerivation σ) (r : R) :
    (z • δ) r = z • δ r := by rfl

/-- Pointwise abelian group structure on `MatrixLeftSigmaDerivation σ`. -/
instance instAddCommGroup : AddCommGroup (MatrixLeftSigmaDerivation σ) :=
  toAddMonoidHom_injective.addCommGroup toAddMonoidHom rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Inner matrix left `σ`-derivation determined by `c : Fin n → R`, sending `r` to
`(MulOpposite.op r) • c - Matrix.mulVec (σ r) c`. -/
def inner (σ : R →+* Matrix (Fin n) (Fin n) R) (c : Fin n → R) :
    MatrixLeftSigmaDerivation σ where
  toAddMonoidHom :=
    { toFun := fun r ↦ (MulOpposite.op r) • c - Matrix.mulVec (σ r) c
      map_zero' := by ext i; simp
      map_add' := fun r s ↦ by
        ext i
        change c i * (r + s) - ∑ j, σ (r + s) i j * c j =
          (c i * r - ∑ j, σ r i j * c j) + (c i * s - ∑ j, σ s i j * c j)
        simp only [mul_add, σ.map_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]; abel }
  map_mul' r s := by
    ext i
    change c i * (r * s) - ∑ j, σ (r * s) i j * c j =
      (∑ j, σ r i j * (c j * s - ∑ k, σ s j k * c k)) + (c i * r - ∑ j, σ r i j * c j) * s
    simp only [σ.map_mul, Matrix.mul_apply, mul_sub, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]; abel

/-- Definitional formula for `MatrixLeftSigmaDerivation.inner`. -/
theorem inner_def (σ : R →+* Matrix (Fin n) (Fin n) R) (c : Fin n → R) (r : R) :
    inner σ c r = (MulOpposite.op r) • c - Matrix.mulVec (σ r) c := by rfl

@[simp, grind =] theorem inner_apply (σ : R →+* Matrix (Fin n) (Fin n) R) (c : Fin n → R) (r : R)
    (i : Fin n) : inner σ c r i = c i * r - ∑ j : Fin n, σ r i j * c j := by rfl

@[simp] theorem inner_zero (σ : R →+* Matrix (Fin n) (Fin n) R) : inner σ 0 = 0 := by ext r i; simp

end MatrixLeftSigmaDerivation

section OppositeDerivations

variable {R : Type*} [Ring R] {n : ℕ} {σ : R →+* Matrix (Fin n) (Fin n) R}

/-- Transports a `MatrixRightSigmaDerivation σ` to a
`MatrixLeftSigmaDerivation (RingHom.oppositeMatrix σ)` on `Rᵐᵒᵖ` via `r ↦ op ∘ δ r.unop`. -/
def MatrixRightSigmaDerivation.toLeftOpposite (δ : MatrixRightSigmaDerivation σ) :
    MatrixLeftSigmaDerivation (RingHom.oppositeMatrix σ) where
  toAddMonoidHom := ⟨⟨fun r j ↦ MulOpposite.op (δ r.unop j), by ext j; simp⟩,
    fun r s ↦ by ext j; simp [MulOpposite.op_add]⟩
  map_mul' r s := by
    ext j
    change MulOpposite.op (δ (s.unop * r.unop) j) =
      (∑ i, MulOpposite.op (σ r.unop i j) * MulOpposite.op (δ s.unop i)) +
        MulOpposite.op (δ r.unop j) * s
    rw [δ.map_mul_apply, MulOpposite.op_add]
    exact congrArg (· + MulOpposite.op (δ r.unop j) * s)
      (map_sum (MulOpposite.opAddEquiv (α := R))
        (fun i ↦ δ s.unop i * σ r.unop i j) Finset.univ)

@[simp, grind =] theorem MatrixRightSigmaDerivation.toLeftOpposite_apply
    (δ : MatrixRightSigmaDerivation σ) (r : Rᵐᵒᵖ) (j : Fin n) :
    δ.toLeftOpposite r j = MulOpposite.op (δ r.unop j) := by rfl

/-- Transports a `MatrixLeftSigmaDerivation σ` to a
`MatrixRightSigmaDerivation (RingHom.oppositeMatrix σ)` on `Rᵐᵒᵖ` via `r ↦ op ∘ δ r.unop`. -/
def MatrixLeftSigmaDerivation.toRightOpposite (δ : MatrixLeftSigmaDerivation σ) :
    MatrixRightSigmaDerivation (RingHom.oppositeMatrix σ) where
  toAddMonoidHom := ⟨⟨fun r i ↦ MulOpposite.op (δ r.unop i), by ext i; simp⟩,
    fun r s ↦ by ext i; simp [MulOpposite.op_add]⟩
  map_mul' r s := by
    ext i
    change MulOpposite.op (δ (s.unop * r.unop) i) =
      (∑ j, MulOpposite.op (δ r.unop j) * MulOpposite.op (σ s.unop i j)) +
        r * MulOpposite.op (δ s.unop i)
    rw [δ.map_mul_apply, MulOpposite.op_add]
    exact congrArg (· + r * MulOpposite.op (δ s.unop i))
      (map_sum (MulOpposite.opAddEquiv (α := R))
        (fun j ↦ σ s.unop i j * δ r.unop j) Finset.univ)

@[simp, grind =] theorem MatrixLeftSigmaDerivation.toRightOpposite_apply
    (δ : MatrixLeftSigmaDerivation σ) (r : Rᵐᵒᵖ) (i : Fin n) :
    δ.toRightOpposite r i = MulOpposite.op (δ r.unop i) := by rfl

/-- Additive isomorphism between `MatrixRightSigmaDerivation σ` on `R` and
`MatrixLeftSigmaDerivation (RingHom.oppositeMatrix σ)` on `Rᵐᵒᵖ`. -/
def MatrixRightSigmaDerivation.oppositeAddEquiv (σ : R →+* Matrix (Fin n) (Fin n) R) :
    MatrixRightSigmaDerivation σ ≃+ MatrixLeftSigmaDerivation (RingHom.oppositeMatrix σ) where
  toFun := toLeftOpposite
  invFun δ' :=
    { toAddMonoidHom := ⟨⟨fun r j ↦ (δ' (MulOpposite.op r) j).unop, by ext j; simp⟩,
        fun r s ↦ by ext j; simp [MulOpposite.unop_add]⟩
      map_mul' := fun r s ↦ by
        ext j
        have h := congrArg MulOpposite.unop
          (δ'.map_mul_apply (MulOpposite.op s) (MulOpposite.op r) j)
        have hsum : MulOpposite.unop
            (∑ i : Fin n,
              RingHom.oppositeMatrix σ (MulOpposite.op s) j i * δ' (MulOpposite.op r) i) =
            ∑ i : Fin n, (δ' (MulOpposite.op r) i).unop * σ s i j := by
          exact (map_sum (MulOpposite.opAddEquiv (α := R)).symm
            (fun i ↦
              RingHom.oppositeMatrix σ (MulOpposite.op s) j i * δ' (MulOpposite.op r) i)
            Finset.univ).trans (by simp [MulOpposite.unop_mul])
        have hvec : (Matrix.vecMul (fun i ↦ (δ' (MulOpposite.op r) i).unop) (σ s)) j =
            ∑ i : Fin n, (δ' (MulOpposite.op r) i).unop * σ s i j := rfl
        change (δ' (MulOpposite.op (r * s)) j).unop =
          (Matrix.vecMul (fun i ↦ (δ' (MulOpposite.op r) i).unop) (σ s)) j +
            r * (δ' (MulOpposite.op s) j).unop
        rw [hvec]
        rw [MulOpposite.unop_add, hsum] at h
        exact h.trans (by simp [MulOpposite.unop_mul]) }
  left_inv _ := by ext r j; rfl
  right_inv _ := by ext r j; rfl
  map_add' _ _ := by ext r j; rfl

@[simp] theorem MatrixRightSigmaDerivation.oppositeAddEquiv_apply
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ) :
    oppositeAddEquiv σ δ = δ.toLeftOpposite := by rfl

end OppositeDerivations

/-! ### 3. Characteristic predicates `IsSkewFreeExtension` and `IsLeftSkewFreeExtension` -/

/-- Characteristic predicate for a right skew free ring extension of `R` determined by a matrix
twist `σ : R →+* Matrix (Fin n) (Fin n) R` and a matrix right `σ`-derivation `δ`:
(1) `FreeMonoid.lift x` is injective,
(2) every `s : S` admits a unique finite right `R`-linear expansion over words in `x`, and
(3) `ι r * x j = (∑ i, x i * ι (σ r i j)) + ι (δ r j)` for all `j : Fin n` and `r : R`. -/
class IsSkewFreeExtension {R : Type u} {S : Type v} [Ring R] [Ring S] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (ι : R →+* S) (x : Fin n → S) : Prop where
  /-- The free-monoid word map `FreeMonoid.lift x : FreeMonoid (Fin n) →* S` is injective. -/
  lift_injective : Function.Injective (FreeMonoid.lift x)
  /-- Every element of `S` has a unique finite right `R`-linear expansion over words in `x`. -/
  existsUnique_repr : ∀ s : S,
    ∃! c : FreeMonoid (Fin n) →₀ R, s = c.sum fun w r ↦ FreeMonoid.lift x w * ι r
  /-- Matrix right skew-commutation relation `ι r * x j = (∑ i, x i * ι (σ r i j)) + ι (δ r j)`. -/
  comm_X : ∀ (j : Fin n) (r : R), ι r * x j = (∑ i : Fin n, x i * ι (σ r i j)) + ι (δ r j)

/-- Unfolding equivalence for `IsSkewFreeExtension`. -/
@[grind =] theorem isSkewFreeExtension_iff {R : Type u} {S : Type v} [Ring R] [Ring S] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (ι : R →+* S) (x : Fin n → S) :
    IsSkewFreeExtension σ δ ι x ↔
      Function.Injective (FreeMonoid.lift x) ∧
      (∀ s : S, ∃! c : FreeMonoid (Fin n) →₀ R,
        s = c.sum fun w r ↦ FreeMonoid.lift x w * ι r) ∧
      (∀ (j : Fin n) (r : R), ι r * x j = (∑ i : Fin n, x i * ι (σ r i j)) + ι (δ r j)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Dual characteristic predicate for a left skew free ring extension of `R` determined by a matrix
twist `σ : R →+* Matrix (Fin n) (Fin n) R` and a matrix left `σ`-derivation `δ`:
(1) `FreeMonoid.lift x` is injective,
(2) every `s : S` admits a unique finite left `R`-linear expansion over words in `x`, and
(3) `x i * ι r = (∑ j, ι (σ r i j) * x j) + ι (δ r i)` for all `i : Fin n` and `r : R`. -/
class IsLeftSkewFreeExtension {R : Type u} {S : Type v} [Ring R] [Ring S] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixLeftSigmaDerivation σ)
    (ι : R →+* S) (x : Fin n → S) : Prop where
  /-- The free-monoid word map `FreeMonoid.lift x : FreeMonoid (Fin n) →* S` is injective. -/
  lift_injective : Function.Injective (FreeMonoid.lift x)
  /-- Every element of `S` has a unique finite left `R`-linear expansion over words in `x`. -/
  existsUnique_repr : ∀ s : S,
    ∃! c : FreeMonoid (Fin n) →₀ R, s = c.sum fun w r ↦ ι r * FreeMonoid.lift x w
  /-- Matrix left skew-commutation relation `x i * ι r = (∑ j, ι (σ r i j) * x j) + ι (δ r i)`. -/
  comm_X : ∀ (i : Fin n) (r : R), x i * ι r = (∑ j : Fin n, ι (σ r i j) * x j) + ι (δ r i)

/-- Unfolding equivalence for `IsLeftSkewFreeExtension`. -/
@[grind =] theorem isLeftSkewFreeExtension_iff {R : Type u} {S : Type v} [Ring R] [Ring S] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixLeftSigmaDerivation σ)
    (ι : R →+* S) (x : Fin n → S) :
    IsLeftSkewFreeExtension σ δ ι x ↔
      Function.Injective (FreeMonoid.lift x) ∧
      (∀ s : S, ∃! c : FreeMonoid (Fin n) →₀ R,
        s = c.sum fun w r ↦ ι r * FreeMonoid.lift x w) ∧
      (∀ (i : Fin n) (r : R), x i * ι r = (∑ j : Fin n, ι (σ r i j) * x j) + ι (δ r i)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma lift_op_comp_eq_op_star {S : Type v} [Monoid S] {n : ℕ} (x : Fin n → S)
    (w : FreeMonoid (Fin n)) :
    FreeMonoid.lift (MulOpposite.op ∘ x) w = MulOpposite.op (FreeMonoid.lift x (star w)) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul i w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, Function.comp_apply, ih, star_mul, FreeMonoid.star_of,
      map_mul, FreeMonoid.lift_eval_of, MulOpposite.op_mul]

private def starEquiv {α : Type*} : FreeMonoid α ≃ FreeMonoid α where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star

namespace IsSkewFreeExtension

variable {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T] {n : ℕ}
  {σ : R →+* Matrix (Fin n) (Fin n) R} {δ : MatrixRightSigmaDerivation σ}
  {ι : R →+* S} {x : Fin n → S}

/-- In any skew free extension `(S, ι, x)`, the scalar map `ι : R →+* S` is injective. -/
theorem scalar_injective (h : IsSkewFreeExtension σ δ ι x) : Function.Injective ι := fun r₁ r₂ hr ↦
  by
  obtain ⟨c, _, huniq⟩ := h.existsUnique_repr (ι r₁)
  have hc := (huniq (Finsupp.single 1 r₁) (by simp [Finsupp.sum_single_index])).trans
    (huniq (Finsupp.single 1 r₂) (by simp [Finsupp.sum_single_index, hr])).symm
  simpa using congrArg (fun f : FreeMonoid (Fin n) →₀ R ↦ f 1) hc

/-- In any skew free extension `(S, ι, x)`, the generator family `x : Fin n → S` is injective. -/
theorem X_injective (h : IsSkewFreeExtension σ δ ι x) : Function.Injective x := fun _ _ hij ↦
  FreeMonoid.of_injective (h.lift_injective (by simpa using hij))

/-- When `n ≠ 0`, any skew free extension `(S, ι, x)` forces both `R` and `S` to be nontrivial. -/
theorem nontrivial_of_neZero [NeZero n] (h : IsSkewFreeExtension σ δ ι x) :
    Nontrivial R ∧ Nontrivial S := by
  have hw : (1 : FreeMonoid (Fin n)) ≠ FreeMonoid.of 0 := fun heq ↦ by
    simpa using congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) heq
  have hS : Nontrivial S := ⟨⟨1, x 0, by simpa using h.lift_injective.ne hw⟩⟩
  exact ⟨ι.domain_nontrivial, hS⟩

/-- Transfer of `IsSkewFreeExtension` along a ring isomorphism `e : S ≃+* T`. -/
theorem of_ringEquiv (h : IsSkewFreeExtension σ δ ι x) (e : S ≃+* T) :
    IsSkewFreeExtension σ δ (e.toRingHom.comp ι) (e ∘ x) where
  lift_injective := by
    have hcomp : FreeMonoid.lift (e ∘ x) = e.toMonoidHom.comp (FreeMonoid.lift x) := by ext i; simp
    exact hcomp ▸ e.injective.comp h.lift_injective
  existsUnique_repr t := by
    obtain ⟨c, hc, huniq⟩ := h.existsUnique_repr (e.symm t)
    have hcomp : ∀ w : FreeMonoid (Fin n),
        FreeMonoid.lift (e ∘ x) w = e (FreeMonoid.lift x w) := fun w ↦ by
      induction w using FreeMonoid.inductionOn' with
      | one => simp
      | of_mul i w ihw => simp [ihw]
    refine ⟨c, e.symm.injective ?_, fun c' hc' ↦ huniq c' (e.injective ?_)⟩
    · rw [hc, Finsupp.sum, Finsupp.sum, map_sum e.symm]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [hcomp w]
    · rw [e.apply_symm_apply, hc', Finsupp.sum, Finsupp.sum, map_sum e]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [hcomp w]
  comm_X j r := by simpa [map_add, map_sum, map_mul] using congrArg e (h.comm_X j r)

/-- `IsSkewFreeExtension` is invariant under post-composition with a ring isomorphism `e : S ≃+* T`.
-/
theorem ringEquiv_iff (e : S ≃+* T) :
    IsSkewFreeExtension σ δ (e.toRingHom.comp ι) (e ∘ x) ↔ IsSkewFreeExtension σ δ ι x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_ringEquiv e⟩
  have h' := h.of_ringEquiv e.symm
  have hι : e.symm.toRingHom.comp (e.toRingHom.comp ι) = ι := by ext r; simp
  have hx : (e.symm ∘ (e ∘ x)) = x := by ext i; simp
  rwa [hι, hx] at h'

/-- Exact `MulOpposite` duality: if `(S, ι, x)` is a right skew free extension for `(σ, δ)`, then
`(Sᵐᵒᵖ, RingHom.op ι, op ∘ x)` is a left skew free extension for
`(RingHom.oppositeMatrix σ, δ.toLeftOpposite)`. -/
theorem mulOpposite (h : IsSkewFreeExtension σ δ ι x) :
    IsLeftSkewFreeExtension (RingHom.oppositeMatrix σ) δ.toLeftOpposite (RingHom.op ι)
      (MulOpposite.op ∘ x) where
  lift_injective w₁ w₂ heq := by
    rw [lift_op_comp_eq_op_star, lift_op_comp_eq_op_star, MulOpposite.op_inj] at heq
    exact star_injective (h.lift_injective heq)
  existsUnique_repr s := by
    let eOp : R ≃+ Rᵐᵒᵖ := MulOpposite.opAddEquiv
    obtain ⟨c, hc, huniq⟩ := h.existsUnique_repr s.unop
    let c' : FreeMonoid (Fin n) →₀ Rᵐᵒᵖ :=
      (c.embDomain starEquiv.toEmbedding).mapRange eOp eOp.map_zero
    have hsum : ∀ d : FreeMonoid (Fin n) →₀ Rᵐᵒᵖ,
        (d.sum fun w r ↦ (RingHom.op ι) r * FreeMonoid.lift (MulOpposite.op ∘ x) w) =
          MulOpposite.op
            (((d.embDomain starEquiv.toEmbedding).mapRange eOp.symm eOp.symm.map_zero).sum
              fun w r ↦ FreeMonoid.lift x w * ι r) := fun d ↦ by
      rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_embDomain]
      simp only [Finsupp.sum]
      change (∑ w ∈ d.support, MulOpposite.op (ι (d w).unop) *
          FreeMonoid.lift (MulOpposite.op ∘ x) w) =
        MulOpposite.opAddEquiv
          (∑ w ∈ d.support, FreeMonoid.lift x (star w) * ι (d w).unop)
      rw [map_sum (MulOpposite.opAddEquiv (α := S))
        (fun w ↦ FreeMonoid.lift x (star w) * ι (d w).unop) d.support]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change MulOpposite.op (ι (d w).unop) * FreeMonoid.lift (MulOpposite.op ∘ x) w =
        MulOpposite.op (FreeMonoid.lift x (star w) * ι (d w).unop)
      rw [lift_op_comp_eq_op_star, MulOpposite.op_mul]
    have hc'_inv :
        (c'.embDomain starEquiv.toEmbedding).mapRange eOp.symm eOp.symm.map_zero = c := by
      ext w
      rw [Finsupp.mapRange_apply]
      have h1 : (c'.embDomain starEquiv.toEmbedding) w = c' (star w) := by
        simpa [starEquiv] using
          Finsupp.embDomain_apply_self starEquiv.toEmbedding c' (star w)
      rw [h1, Finsupp.mapRange_apply]
      have h2 : (c.embDomain starEquiv.toEmbedding) (star w) = c w := by
        simpa [starEquiv] using
          Finsupp.embDomain_apply_self starEquiv.toEmbedding c w
      rw [h2]
      exact eOp.symm_apply_apply (c w)
    refine ⟨c', ?_, fun d hd ↦ ?_⟩
    · change s = c'.sum fun w r ↦ (RingHom.op ι) r * FreeMonoid.lift (MulOpposite.op ∘ x) w
      rw [hsum c', hc'_inv, ← hc, MulOpposite.op_unop]
    · have hd' : s.unop =
          ((d.embDomain starEquiv.toEmbedding).mapRange eOp.symm eOp.symm.map_zero).sum
            fun w r ↦ FreeMonoid.lift x w * ι r := by
        apply MulOpposite.op_injective
        rw [MulOpposite.op_unop, ← hsum d]
        exact hd
      have heq := huniq _ hd'
      ext w
      have hw := congrArg (fun f : FreeMonoid (Fin n) →₀ R ↦ MulOpposite.op (f (star w))) heq
      rw [Finsupp.mapRange_apply] at hw
      have hdw : (d.embDomain starEquiv.toEmbedding) (star w) = d w := by
        simpa [starEquiv] using
          Finsupp.embDomain_apply_self starEquiv.toEmbedding d w
      have hcw : (c.embDomain starEquiv.toEmbedding) w = c (star w) := by
        simpa [starEquiv] using
          Finsupp.embDomain_apply_self starEquiv.toEmbedding c (star w)
      rw [hdw] at hw
      change d w = eOp ((c.embDomain starEquiv.toEmbedding) w)
      rw [hcw]
      exact (MulOpposite.unop_injective (MulOpposite.op_injective hw)).symm.symm
  comm_X j r := by
    have hcomm := congrArg (MulOpposite.opAddEquiv (α := S)) (h.comm_X j r.unop)
    simpa [map_add, map_sum, MulOpposite.op_mul] using hcomm

end IsSkewFreeExtension

namespace IsLeftSkewFreeExtension

variable {R : Type u} {S : Type v} [Ring R] [Ring S] {n : ℕ}
  {σ : R →+* Matrix (Fin n) (Fin n) R} {δ : MatrixLeftSigmaDerivation σ}
  {ι : R →+* S} {x : Fin n → S}

/-- Exact `MulOpposite` duality: if `(S, ι, x)` is a left skew free extension for `(σ, δ)`, then
`(Sᵐᵒᵖ, RingHom.op ι, op ∘ x)` is a right skew free extension for
`(RingHom.oppositeMatrix σ, δ.toRightOpposite)`. -/
theorem mulOpposite (h : IsLeftSkewFreeExtension σ δ ι x) :
    IsSkewFreeExtension (RingHom.oppositeMatrix σ) δ.toRightOpposite (RingHom.op ι)
      (MulOpposite.op ∘ x) where
  lift_injective w₁ w₂ heq := by
    rw [lift_op_comp_eq_op_star, lift_op_comp_eq_op_star, MulOpposite.op_inj] at heq
    exact star_injective (h.lift_injective heq)
  existsUnique_repr s := by
    let eOp : R ≃+ Rᵐᵒᵖ := MulOpposite.opAddEquiv
    obtain ⟨c, hc, huniq⟩ := h.existsUnique_repr s.unop
    let c' : FreeMonoid (Fin n) →₀ Rᵐᵒᵖ :=
      (c.embDomain starEquiv.toEmbedding).mapRange eOp eOp.map_zero
    have hsum : ∀ d : FreeMonoid (Fin n) →₀ Rᵐᵒᵖ,
        (d.sum fun w r ↦ FreeMonoid.lift (MulOpposite.op ∘ x) w * (RingHom.op ι) r) =
          MulOpposite.op
            (((d.embDomain starEquiv.toEmbedding).mapRange eOp.symm eOp.symm.map_zero).sum
              fun w r ↦ ι r * FreeMonoid.lift x w) := fun d ↦ by
      rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_embDomain]
      simp only [Finsupp.sum]
      change (∑ w ∈ d.support, FreeMonoid.lift (MulOpposite.op ∘ x) w *
          MulOpposite.op (ι (d w).unop)) =
        MulOpposite.opAddEquiv
          (∑ w ∈ d.support, ι (d w).unop * FreeMonoid.lift x (star w))
      rw [map_sum (MulOpposite.opAddEquiv (α := S))
        (fun w ↦ ι (d w).unop * FreeMonoid.lift x (star w)) d.support]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change FreeMonoid.lift (MulOpposite.op ∘ x) w * MulOpposite.op (ι (d w).unop) =
        MulOpposite.op (ι (d w).unop * FreeMonoid.lift x (star w))
      rw [lift_op_comp_eq_op_star, MulOpposite.op_mul]
    have hc'_inv :
        (c'.embDomain starEquiv.toEmbedding).mapRange eOp.symm eOp.symm.map_zero = c := by
      ext w
      rw [Finsupp.mapRange_apply]
      have h1 : (c'.embDomain starEquiv.toEmbedding) w = c' (star w) := by
        simpa [starEquiv] using
          Finsupp.embDomain_apply_self starEquiv.toEmbedding c' (star w)
      rw [h1, Finsupp.mapRange_apply]
      have h2 : (c.embDomain starEquiv.toEmbedding) (star w) = c w := by
        simpa [starEquiv] using
          Finsupp.embDomain_apply_self starEquiv.toEmbedding c w
      rw [h2]
      exact eOp.symm_apply_apply (c w)
    refine ⟨c', ?_, fun d hd ↦ ?_⟩
    · change s = c'.sum fun w r ↦ FreeMonoid.lift (MulOpposite.op ∘ x) w * (RingHom.op ι) r
      rw [hsum c', hc'_inv, ← hc, MulOpposite.op_unop]
    · have hd' : s.unop =
          ((d.embDomain starEquiv.toEmbedding).mapRange eOp.symm eOp.symm.map_zero).sum
            fun w r ↦ ι r * FreeMonoid.lift x w := by
        apply MulOpposite.op_injective
        rw [MulOpposite.op_unop, ← hsum d]
        exact hd
      have heq := huniq _ hd'
      ext w
      have hw := congrArg (fun f : FreeMonoid (Fin n) →₀ R ↦ MulOpposite.op (f (star w))) heq
      rw [Finsupp.mapRange_apply] at hw
      have hdw : (d.embDomain starEquiv.toEmbedding) (star w) = d w := by
        simpa [starEquiv] using
          Finsupp.embDomain_apply_self starEquiv.toEmbedding d w
      have hcw : (c.embDomain starEquiv.toEmbedding) w = c (star w) := by
        simpa [starEquiv] using
          Finsupp.embDomain_apply_self starEquiv.toEmbedding c (star w)
      rw [hdw] at hw
      change d w = eOp ((c.embDomain starEquiv.toEmbedding) w)
      rw [hcw]
      exact (MulOpposite.unop_injective (MulOpposite.op_injective hw)).symm.symm
  comm_X j r := by
    have hcomm := congrArg (MulOpposite.opAddEquiv (α := S)) (h.comm_X j r.unop)
    simpa [map_add, map_sum, MulOpposite.op_mul] using hcomm

/-- In any left skew free extension `(S, ι, x)`, the scalar map `ι : R →+* S` is injective. -/
theorem scalar_injective (h : IsLeftSkewFreeExtension σ δ ι x) : Function.Injective ι :=
  fun _ _ hr ↦ MulOpposite.op_injective <|
    h.mulOpposite.scalar_injective (congrArg MulOpposite.op hr)

/-- In any left skew free extension `(S, ι, x)`, `x : Fin n → S` is injective. -/
theorem X_injective (h : IsLeftSkewFreeExtension σ δ ι x) : Function.Injective x := fun _ _ hij ↦
  FreeMonoid.of_injective (h.lift_injective (by simpa using hij))

/-- When `n ≠ 0`, any left skew free extension `(S, ι, x)` forces both `R` and `S` to be
nontrivial. -/
theorem nontrivial_of_neZero [NeZero n] (h : IsLeftSkewFreeExtension σ δ ι x) :
    Nontrivial R ∧ Nontrivial S := by
  obtain ⟨⟨r₁, r₂, hr⟩, ⟨s₁, s₂, hs⟩⟩ := h.mulOpposite.nontrivial_of_neZero
  exact ⟨⟨r₁.unop, r₂.unop, fun h ↦ hr (congrArg MulOpposite.op h)⟩,
    ⟨s₁.unop, s₂.unop, fun h ↦ hs (congrArg MulOpposite.op h)⟩⟩

end IsLeftSkewFreeExtension

/-- Exact equivalence between `IsSkewFreeExtension` on `(R, S)` and `IsLeftSkewFreeExtension` on
`(Rᵐᵒᵖ, Sᵐᵒᵖ)`. -/
theorem isLeftSkewFreeExtension_mulOpposite_iff {R : Type u} {S : Type v} [Ring R] [Ring S]
    {n : ℕ} (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (ι : R →+* S) (x : Fin n → S) :
    IsLeftSkewFreeExtension (RingHom.oppositeMatrix σ) δ.toLeftOpposite (RingHom.op ι)
      (MulOpposite.op ∘ x) ↔ IsSkewFreeExtension σ δ ι x := by
  refine ⟨fun h ↦ ?_, IsSkewFreeExtension.mulOpposite⟩
  have h' := h.mulOpposite
  let eR : R ≃+* (Rᵐᵒᵖ)ᵐᵒᵖ :=
    ⟨⟨fun r ↦ MulOpposite.op (MulOpposite.op r), fun r ↦ r.unop.unop, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let eS : (Sᵐᵒᵖ)ᵐᵒᵖ ≃+* S :=
    ⟨⟨fun s ↦ s.unop.unop, fun s ↦ MulOpposite.op (MulOpposite.op s), fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have heS_op : ∀ s : S, eS (MulOpposite.op (MulOpposite.op s)) = s := fun _ ↦ rfl
  have heR_unop : ∀ r : R, (eR r).unop.unop = r := fun _ ↦ rfl
  have hlw : ∀ w, eS (FreeMonoid.lift (MulOpposite.op ∘ (MulOpposite.op ∘ x)) w) =
      FreeMonoid.lift x w := fun w ↦ by
    induction w using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul i w ih => simp [map_mul, ih, heS_op]
  refine ⟨fun w₁ w₂ hw ↦ h'.lift_injective (eS.injective (by rw [hlw, hlw, hw])), fun s ↦ ?_,
    fun j r ↦ ?_⟩
  · obtain ⟨c, hc, huniq⟩ := h'.existsUnique_repr (eS.symm s)
    let c₀ : FreeMonoid (Fin n) →₀ R := c.mapRange eR.symm eR.symm.map_zero
    have hcomp : ∀ d : FreeMonoid (Fin n) →₀ R,
        eS ((d.mapRange eR eR.map_zero).sum fun w r ↦
          FreeMonoid.lift (MulOpposite.op ∘ (MulOpposite.op ∘ x)) w *
            (RingHom.op (RingHom.op ι)) r) =
        d.sum fun w r ↦ FreeMonoid.lift x w * ι r := fun d ↦ by
      rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum, map_sum, Finsupp.sum]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [map_mul, hlw]; rfl
    have hc₀_inv : c₀.mapRange eR eR.map_zero = c := by ext w; rfl
    refine ⟨c₀, ?_, fun d hd ↦ ?_⟩
    · change s = c₀.sum fun w r ↦ FreeMonoid.lift x w * ι r
      rw [← hcomp c₀, hc₀_inv, ← hc, eS.apply_symm_apply]
    · have hd' : eS.symm s = (d.mapRange eR eR.map_zero).sum fun w r ↦
          FreeMonoid.lift (MulOpposite.op ∘ (MulOpposite.op ∘ x)) w *
            (RingHom.op (RingHom.op ι)) r := by
        apply eS.injective
        rw [eS.apply_symm_apply, hcomp d]
        exact hd
      ext w
      exact congrArg (fun f : FreeMonoid (Fin n) →₀ (Rᵐᵒᵖ)ᵐᵒᵖ ↦ eR.symm (f w)) (huniq _ hd')
  · have hcomm := congrArg eS (h'.comm_X j (eR r))
    simpa [map_add, map_sum, map_mul, heS_op, heR_unop] using hcomm

end PaperLib
