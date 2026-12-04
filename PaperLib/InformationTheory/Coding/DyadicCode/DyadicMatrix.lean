module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FinCases

/-!
# Dyadic Matrices over $\mathbb{F}_2$

A *dyadic matrix* of order $2^\ell$ over $\mathbb{F}_2$ (`ZMod 2`) is a square matrix indexed by
$\mathbb{F}_2^\ell$ (`Fin ℓ → ZMod 2`) whose $(x, y)$ entry depends only on $x + y$. Equivalently,
every dyadic matrix $D$ is uniquely determined by its first row, called its *signature*
$D.\mathrm{sig}(x) = D_{0, x}$, via $D_{x, y} = D.\mathrm{sig}(x + y)$.

This module develops the algebraic and ring-theoretic structure of dyadic matrices:

1. **Definition, symmetry, and signature equivalence**: `InformationTheory.DyadicMatrix`, entry
   coercion, shift invariance, symmetry, first-row signature `InformationTheory.DyadicMatrix.sig`,
   reconstruction `InformationTheory.dyadicMatrix`, `InformationTheory.DyadicMatrix.equivFun`, and
   cardinality $2^{2^\ell}$ (`InformationTheory.card_dyadicMatrix`).
2. **Commutative ring and group algebra isomorphism**: `CommRing (DyadicMatrix ℓ)`,
   `Algebra (ZMod 2) (DyadicMatrix ℓ)`, the matrix embedding
   `InformationTheory.DyadicMatrix.toMatrixRingHom`, and the ring isomorphism
   `InformationTheory.DyadicMatrix.addMonoidAlgebraEquiv` with the group algebra
   $\mathbb{F}_2[\mathbb{F}_2^\ell]$.
3. **Square dichotomy and syndrome characterization**: $D^2 = 0$ whenever the Hamming weight of
   $D.\mathrm{sig}$ is even (`InformationTheory.dyadicMatrix_sq_eq_zero_of_even_hammingNorm`),
   $D^2 = I$ whenever it is odd (`InformationTheory.dyadicMatrix_sq_eq_one_of_odd_hammingNorm`), and
   $\mathrm{dyadicMatrix}(u)\,\mathrm{dyadicMatrix}(v) = 0 \iff
   u \in \mathrm{checkedBy}(\mathrm{dyadicMatrix}(v))$
   (`InformationTheory.dyadicMatrix_mul_eq_zero_iff`).

## Main declarations

* `InformationTheory.DyadicMatrix`, `InformationTheory.DyadicMatrix.sig`,
  `InformationTheory.dyadicMatrix`, `InformationTheory.DyadicMatrix.equivFun`,
  `InformationTheory.card_dyadicMatrix`: dyadic matrices over $\mathbb{F}_2$ and their bijection
  with signature functions.
* `InformationTheory.DyadicMatrix.instCommRing`, `InformationTheory.DyadicMatrix.instAlgebra`,
  `InformationTheory.DyadicMatrix.toMatrixRingHom`,
  `InformationTheory.DyadicMatrix.addMonoidAlgebraEquiv`: commutative $\mathbb{F}_2$-algebra
  structure and group-algebra isomorphism.
* `InformationTheory.dyadicMatrix_sq_eq_zero_of_even_hammingNorm`,
  `InformationTheory.dyadicMatrix_sq_eq_one_of_odd_hammingNorm`,
  `InformationTheory.dyadicMatrix_mul_eq_zero_iff`: square dichotomy by signature weight parity
  and syndrome characterization of zero products.
-/

namespace InformationTheory

open Matrix Finset

section BitVecHelpers

private lemma vec_add_self {ℓ : ℕ} (x : Fin ℓ → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

private lemma vec_add_cancel_left {ℓ : ℕ} (x y : Fin ℓ → ZMod 2) : x + (x + y) = y := by
  ext i
  exact CharTwo.add_cancel_left (x i) (y i)

private lemma vec_add_cancel_right {ℓ : ℕ} (x y : Fin ℓ → ZMod 2) : x + y + y = x := by
  ext i
  exact CharTwo.add_cancel_right (x i) (y i)

private lemma vec_add_add_cancel_left {ℓ : ℕ} (x y z : Fin ℓ → ZMod 2) :
    x + (x + y + z) = z + y := by
  ext i
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, ← add_assoc, ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add, add_comm]
  rfl

private lemma vec_add_add_cancel_right {ℓ : ℕ} (x y z : Fin ℓ → ZMod 2) :
    x + y + z + y = x + z := by
  ext i
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, add_assoc (x i), add_comm (y i) (z i),
    ← add_assoc (x i), add_assoc (x i + z i), CharTwo.add_self_eq_zero, add_zero]
  rfl

private lemma vec_add_eq_iff_add_eq {ℓ : ℕ} (a x y : Fin ℓ → ZMod 2) :
    a + x = y ↔ a = x + y := by
  constructor
  · rintro rfl
    ext i
    rw [Pi.add_apply, Pi.add_apply, add_comm (a i) (x i), ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  · rintro rfl
    ext i
    rw [Pi.add_apply, Pi.add_apply, add_comm (x i + y i) (x i), CharTwo.add_cancel_left]

end BitVecHelpers

/-! ### 1. Dyadic Matrices and Signature Equivalence -/

@[expose] public section

/-- A dyadic matrix of order `2 ^ ℓ` over `ZMod 2`: a square matrix indexed by `Fin ℓ → ZMod 2`
whose `(x, y)` entry depends only on `x + y`. -/
@[ext]
structure DyadicMatrix (ℓ : ℕ) : Type where
  /-- The underlying `(Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)` matrix over `ZMod 2`. -/
  toMatrix : Matrix (Fin ℓ → ZMod 2) (Fin ℓ → ZMod 2) (ZMod 2)
  /-- The dyadic translation-invariance condition: every `(x, y)` entry equals
  `toMatrix 0 (x + y)`. -/
  isDyadic : ∀ x y : Fin ℓ → ZMod 2, toMatrix x y = toMatrix 0 (x + y)

namespace DyadicMatrix

variable {ℓ : ℕ}

/-- Coercion of a `DyadicMatrix ℓ` to its entry-evaluation function. -/
instance instCoeFun (ℓ : ℕ) :
    CoeFun (DyadicMatrix ℓ) (fun _ ↦ (Fin ℓ → ZMod 2) → (Fin ℓ → ZMod 2) → ZMod 2) where
  coe D := D.toMatrix

/-- Entry `(x, y)` of a dyadic matrix equals the first-row entry `D 0 (x + y)`. -/
theorem apply_eq_zero_add (D : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    D x y = D 0 (x + y) :=
  D.isDyadic x y

/-- Shift invariance of a dyadic matrix: translating both indices by `z` preserves the entry. -/
theorem dyadic_rule (D : DyadicMatrix ℓ) (x y z : Fin ℓ → ZMod 2) :
    D (x + z) (y + z) = D x y := by
  rw [apply_eq_zero_add D (x + z) (y + z), apply_eq_zero_add D x y, add_assoc x z (y + z),
    add_comm z (y + z), add_assoc y z z, vec_add_self, add_zero]

/-- Entrywise symmetry of a dyadic matrix: `D x y = D y x`. -/
theorem apply_comm (D : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    D x y = D y x := by
  rw [apply_eq_zero_add, add_comm, ← apply_eq_zero_add]

/-- The underlying matrix of a dyadic matrix equals its own transpose. -/
@[simp]
theorem toMatrix_transpose (D : DyadicMatrix ℓ) : D.toMatrixᵀ = D.toMatrix := by
  ext x y
  rw [Matrix.transpose_apply]
  exact D.apply_comm y x

/-- Every dyadic matrix has a symmetric underlying matrix. -/
@[simp]
theorem symm (D : DyadicMatrix ℓ) : D.toMatrix.IsSymm :=
  D.toMatrix_transpose

/-- The coercion `DyadicMatrix.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (ℓ := ℓ)) :=
  fun _ _ h ↦ DyadicMatrix.ext h

/-- The first-row signature of a dyadic matrix `D`, given by `D.sig x = D 0 x`. -/
def sig (D : DyadicMatrix ℓ) : (Fin ℓ → ZMod 2) → ZMod 2 :=
  D 0

/-- Evaluation of the signature of `D` at `x`. -/
theorem sig_apply (D : DyadicMatrix ℓ) (x : Fin ℓ → ZMod 2) :
    D.sig x = D 0 x :=
  rfl

/-- Every entry `D x y` of a dyadic matrix equals `D.sig (x + y)`. -/
@[simp]
theorem apply_eq_sig (D : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    D x y = D.sig (x + y) :=
  D.isDyadic x y

end DyadicMatrix

/-- Construct the dyadic matrix of order `2 ^ ℓ` whose signature is `v`. -/
def dyadicMatrix {ℓ : ℕ} (v : (Fin ℓ → ZMod 2) → ZMod 2) : DyadicMatrix ℓ where
  toMatrix := Matrix.of fun x y ↦ v (x + y)
  isDyadic x y := by simp

section SignatureEquiv

variable {ℓ : ℕ}

/-- Entry `(x, y)` of `dyadicMatrix v` is `v (x + y)`. -/
@[simp]
theorem dyadicMatrix_apply (v : (Fin ℓ → ZMod 2) → ZMod 2) (x y : Fin ℓ → ZMod 2) :
    dyadicMatrix v x y = v (x + y) :=
  rfl

/-- Taking the signature of `dyadicMatrix v` recovers `v`. -/
@[simp]
theorem sig_dyadicMatrix (v : (Fin ℓ → ZMod 2) → ZMod 2) :
    (dyadicMatrix v).sig = v := by
  ext x
  rw [DyadicMatrix.sig_apply, dyadicMatrix_apply, zero_add]

/-- Every dyadic matrix is reconstructed from its signature via `dyadicMatrix`. -/
@[simp]
theorem dyadicMatrix_sig (D : DyadicMatrix ℓ) :
    dyadicMatrix D.sig = D := by
  ext x y
  simp

/-- A dyadic matrix is uniquely determined by its signature. -/
theorem DyadicMatrix.sig_injective : Function.Injective (DyadicMatrix.sig (ℓ := ℓ)) := by
  intro D₁ D₂ h
  rw [← dyadicMatrix_sig D₁, ← dyadicMatrix_sig D₂, h]

/-- Canonical equivalence between `DyadicMatrix ℓ` and signature functions
`(Fin ℓ → ZMod 2) → ZMod 2`. -/
def DyadicMatrix.equivFun (ℓ : ℕ) : DyadicMatrix ℓ ≃ ((Fin ℓ → ZMod 2) → ZMod 2) where
  toFun := DyadicMatrix.sig
  invFun := dyadicMatrix
  left_inv := dyadicMatrix_sig
  right_inv := sig_dyadicMatrix

/-- Fintype instance on `DyadicMatrix ℓ` transported from `(Fin ℓ → ZMod 2) → ZMod 2`. -/
instance DyadicMatrix.instFintype (ℓ : ℕ) : Fintype (DyadicMatrix ℓ) :=
  Fintype.ofEquiv ((Fin ℓ → ZMod 2) → ZMod 2) (DyadicMatrix.equivFun ℓ).symm

/-- There are `2 ^ (2 ^ ℓ)` dyadic matrices of order `2 ^ ℓ` over `ZMod 2`. -/
theorem card_dyadicMatrix (ℓ : ℕ) : Fintype.card (DyadicMatrix ℓ) = 2 ^ (2 ^ ℓ) := by
  rw [Fintype.card_congr (DyadicMatrix.equivFun ℓ)]
  simp

end SignatureEquiv

/-! ### 2. Commutative Ring, Algebra, and Group Algebra Isomorphism -/

namespace DyadicMatrix

variable {ℓ : ℕ}

/-- Multiplication of two dyadic matrices preserves the dyadic translation-invariance condition. -/
theorem mul_toMatrix_isDyadic (A B : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    (A.toMatrix * B.toMatrix) x y = (A.toMatrix * B.toMatrix) 0 (x + y) := by
  simp only [Matrix.mul_apply, apply_eq_sig, zero_add]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z ↦ ?_
  dsimp
  rw [add_comm x z, add_assoc z x (x + y), vec_add_cancel_left]

/-- Powers of a dyadic matrix preserve the dyadic translation-invariance condition. -/
theorem pow_toMatrix_isDyadic (A : DyadicMatrix ℓ) (n : ℕ) (x y : Fin ℓ → ZMod 2) :
    (A.toMatrix ^ n) x y = (A.toMatrix ^ n) 0 (x + y) := by
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    have hxy : (x = y) ↔ (0 = x + y) := by
      simp [funext_iff, CharTwo.add_eq_zero, eq_comm]
    simp only [hxy]
  | succ n ih =>
    rw [pow_succ]
    exact mul_toMatrix_isDyadic ⟨A.toMatrix ^ n, ih⟩ A x y

/-- Zero dyadic matrix. -/
instance instZero (ℓ : ℕ) : Zero (DyadicMatrix ℓ) where
  zero := ⟨0, fun _ _ ↦ rfl⟩

/-- Identity dyadic matrix. -/
instance instOne (ℓ : ℕ) : One (DyadicMatrix ℓ) where
  one := ⟨1, fun x y ↦ by
    simp only [Matrix.one_apply]
    have hxy : (x = y) ↔ (0 = x + y) := by
      simp [funext_iff, CharTwo.add_eq_zero, eq_comm]
    simp only [hxy]⟩

/-- Entrywise addition of dyadic matrices. -/
instance instAdd (ℓ : ℕ) : Add (DyadicMatrix ℓ) where
  add A B := ⟨A.toMatrix + B.toMatrix, fun x y ↦ by simp⟩

/-- Entrywise negation of a dyadic matrix. -/
instance instNeg (ℓ : ℕ) : Neg (DyadicMatrix ℓ) where
  neg A := ⟨-A.toMatrix, fun x y ↦ by simp⟩

/-- Entrywise subtraction of dyadic matrices. -/
instance instSub (ℓ : ℕ) : Sub (DyadicMatrix ℓ) where
  sub A B := ⟨A.toMatrix - B.toMatrix, fun x y ↦ by simp⟩

/-- Matrix multiplication of dyadic matrices. -/
instance instMul (ℓ : ℕ) : Mul (DyadicMatrix ℓ) where
  mul A B := ⟨A.toMatrix * B.toMatrix, mul_toMatrix_isDyadic A B⟩

/-- Natural-number scalar multiplication on dyadic matrices. -/
instance instSMulNat (ℓ : ℕ) : SMul ℕ (DyadicMatrix ℓ) where
  smul n A := ⟨n • A.toMatrix, fun x y ↦ by simp⟩

/-- Integer scalar multiplication on dyadic matrices. -/
instance instSMulInt (ℓ : ℕ) : SMul ℤ (DyadicMatrix ℓ) where
  smul z A := ⟨z • A.toMatrix, fun x y ↦ by simp⟩

/-- Natural-number power on dyadic matrices. -/
instance instPow (ℓ : ℕ) : Pow (DyadicMatrix ℓ) ℕ where
  pow A n := ⟨A.toMatrix ^ n, pow_toMatrix_isDyadic A n⟩

/-- Natural-number cast into dyadic matrices. -/
instance instNatCast (ℓ : ℕ) : NatCast (DyadicMatrix ℓ) where
  natCast n := ⟨(n : Matrix (Fin ℓ → ZMod 2) (Fin ℓ → ZMod 2) (ZMod 2)), fun x y ↦ by
    simp only [Matrix.natCast_apply]
    have hxy : (x = y) ↔ (0 = x + y) := by
      simp [funext_iff, CharTwo.add_eq_zero, eq_comm]
    simp only [hxy]⟩

/-- Integer cast into dyadic matrices. -/
instance instIntCast (ℓ : ℕ) : IntCast (DyadicMatrix ℓ) where
  intCast z := ⟨(z : Matrix (Fin ℓ → ZMod 2) (Fin ℓ → ZMod 2) (ZMod 2)), fun x y ↦ by
    simp only [Matrix.intCast_apply]
    have hxy : (x = y) ↔ (0 = x + y) := by
      simp [funext_iff, CharTwo.add_eq_zero, eq_comm]
    simp only [hxy]⟩

/-- Scalar multiplication by `ZMod 2` on dyadic matrices. -/
instance instSMul (ℓ : ℕ) : SMul (ZMod 2) (DyadicMatrix ℓ) where
  smul c A := ⟨c • A.toMatrix, fun x y ↦ by simp⟩

/-- The underlying matrix of `0 : DyadicMatrix ℓ` is `0`. -/
@[simp]
theorem toMatrix_zero : (0 : DyadicMatrix ℓ).toMatrix = 0 :=
  rfl

/-- The underlying matrix of `1 : DyadicMatrix ℓ` is `1`. -/
@[simp]
theorem toMatrix_one : (1 : DyadicMatrix ℓ).toMatrix = 1 :=
  rfl

/-- The underlying matrix of `A + B` is `A.toMatrix + B.toMatrix`. -/
@[simp]
theorem toMatrix_add (A B : DyadicMatrix ℓ) : (A + B).toMatrix = A.toMatrix + B.toMatrix :=
  rfl

/-- The underlying matrix of `-A` is `-A.toMatrix`. -/
@[simp]
theorem toMatrix_neg (A : DyadicMatrix ℓ) : (-A).toMatrix = -A.toMatrix :=
  rfl

/-- The underlying matrix of `A - B` is `A.toMatrix - B.toMatrix`. -/
@[simp]
theorem toMatrix_sub (A B : DyadicMatrix ℓ) : (A - B).toMatrix = A.toMatrix - B.toMatrix :=
  rfl

/-- The underlying matrix of `c • A` is `c • A.toMatrix`. -/
@[simp]
theorem toMatrix_smul (c : ZMod 2) (A : DyadicMatrix ℓ) :
    (c • A).toMatrix = c • A.toMatrix :=
  rfl

/-- The underlying matrix of `A * B` is `A.toMatrix * B.toMatrix`. -/
@[simp]
theorem toMatrix_mul (A B : DyadicMatrix ℓ) : (A * B).toMatrix = A.toMatrix * B.toMatrix :=
  rfl

/-- Every entry of the zero dyadic matrix is `0`. -/
@[simp]
theorem zero_apply (x y : Fin ℓ → ZMod 2) : (0 : DyadicMatrix ℓ) x y = 0 :=
  rfl

/-- Entry `(x, y)` of the identity dyadic matrix is `1` if `x = y` and `0` otherwise. -/
@[simp]
theorem one_apply (x y : Fin ℓ → ZMod 2) :
    (1 : DyadicMatrix ℓ) x y = if x = y then 1 else 0 :=
  rfl

/-- Entry `(x, y)` of `A + B` is `A x y + B x y`. -/
@[simp]
theorem add_apply (A B : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    (A + B) x y = A x y + B x y :=
  rfl

/-- Entry `(x, y)` of `-A` is `-A x y`. -/
@[simp]
theorem neg_apply (A : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    (-A) x y = -A x y :=
  rfl

/-- Entry `(x, y)` of `A - B` is `A x y - B x y`. -/
@[simp]
theorem sub_apply (A B : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    (A - B) x y = A x y - B x y :=
  rfl

/-- Entry `(x, y)` of `c • A` is `c • A x y`. -/
@[simp]
theorem smul_apply (c : ZMod 2) (A : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    (c • A) x y = c • A x y :=
  rfl

/-- Entry `(x, y)` of `A * B` is the dot product `∑ z, A x z * B z y`. -/
theorem mul_apply (A B : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    (A * B) x y = ∑ z : Fin ℓ → ZMod 2, A x z * B z y :=
  rfl

/-- The signature of `0 : DyadicMatrix ℓ` is `0`. -/
@[simp]
theorem sig_zero : (0 : DyadicMatrix ℓ).sig = 0 :=
  rfl

/-- The signature of `1 : DyadicMatrix ℓ` is `Pi.single 0 1`. -/
@[simp]
theorem sig_one : (1 : DyadicMatrix ℓ).sig = (Pi.single 0 1 : (Fin ℓ → ZMod 2) → ZMod 2) := by
  ext x
  rw [sig_apply, one_apply, Pi.single_apply]
  simp only [eq_comm]

/-- Taking signatures commutes with addition. -/
@[simp]
theorem sig_add (A B : DyadicMatrix ℓ) : (A + B).sig = A.sig + B.sig :=
  rfl

/-- Taking signatures commutes with negation. -/
@[simp]
theorem sig_neg (A : DyadicMatrix ℓ) : (-A).sig = -A.sig :=
  rfl

/-- Taking signatures commutes with subtraction. -/
@[simp]
theorem sig_sub (A B : DyadicMatrix ℓ) : (A - B).sig = A.sig - B.sig :=
  rfl

/-- Taking signatures commutes with scalar multiplication by `ZMod 2`. -/
@[simp]
theorem sig_smul (c : ZMod 2) (A : DyadicMatrix ℓ) : (c • A).sig = c • A.sig :=
  rfl

/-- Multiplication of dyadic matrices is commutative. -/
theorem mul_comm_dyadic (A B : DyadicMatrix ℓ) : A * B = B * A := by
  ext x y
  rw [toMatrix_mul, toMatrix_mul, Matrix.mul_apply, Matrix.mul_apply]
  simp only [apply_eq_sig]
  refine Fintype.sum_equiv (Equiv.addLeft (x + y)) _ _ fun z ↦ ?_
  dsimp
  rw [vec_add_add_cancel_left x y z, vec_add_add_cancel_right x y z, mul_comm]

/-- Dyadic matrices of order `2 ^ ℓ` over `ZMod 2` form a commutative ring. -/
instance instCommRing (ℓ : ℕ) : CommRing (DyadicMatrix ℓ) :=
  { toMatrix_injective.ring toMatrix
      toMatrix_zero toMatrix_one toMatrix_add toMatrix_mul toMatrix_neg toMatrix_sub
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) with
    mul_comm := mul_comm_dyadic }

/-- Dyadic matrices of order `2 ^ ℓ` form an associative commutative `ZMod 2`-algebra. -/
instance instAlgebra (ℓ : ℕ) : Algebra (ZMod 2) (DyadicMatrix ℓ) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ c • 1
      map_one' := by ext x y; simp
      map_mul' := fun a b ↦ by
        ext x y
        simp only [smul_apply, mul_apply, one_apply, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy
          simp [mul_comm]
        · simp [hxy]
      map_zero' := by ext x y; simp
      map_add' := fun a b ↦ by ext x y; simp [add_mul] }
  commutes' := fun _ _ ↦ mul_comm _ _
  smul_def' := fun c D ↦ by
    ext x y
    change (c • D) x y = ((c • (1 : DyadicMatrix ℓ)).toMatrix * D.toMatrix) x y
    rw [smul_apply, Matrix.mul_apply]
    simp only [toMatrix_smul, Matrix.smul_apply, toMatrix_one, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The injective ring homomorphism embedding `DyadicMatrix ℓ` into matrices over `ZMod 2`. -/
def toMatrixRingHom (ℓ : ℕ) :
    DyadicMatrix ℓ →+* Matrix (Fin ℓ → ZMod 2) (Fin ℓ → ZMod 2) (ZMod 2) where
  toFun := toMatrix
  map_one' := toMatrix_one
  map_mul' := toMatrix_mul
  map_zero' := toMatrix_zero
  map_add' := toMatrix_add

/-- Application of `toMatrixRingHom ℓ` returns `D.toMatrix`. -/
@[simp]
theorem toMatrixRingHom_apply (D : DyadicMatrix ℓ) : toMatrixRingHom ℓ D = D.toMatrix :=
  rfl

/-- Ring isomorphism between `DyadicMatrix ℓ` and the additive monoid algebra
`AddMonoidAlgebra (ZMod 2) (Fin ℓ → ZMod 2)` sending each dyadic matrix to its signature. -/
noncomputable def addMonoidAlgebraEquiv (ℓ : ℕ) :
    DyadicMatrix ℓ ≃+* AddMonoidAlgebra (ZMod 2) (Fin ℓ → ZMod 2) where
  toFun D := AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm D.sig)
  invFun f := dyadicMatrix (Finsupp.equivFunOnFinite f.coeff)
  left_inv D := by simp
  right_inv f := by simp
  map_mul' A B := by
    ext m
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [AddMonoidAlgebra.coeff_mul]
    have hL : (A * B).sig m =
        ∑ x : Fin ℓ → ZMod 2, A.sig x * B.sig (x + m) := by
      rw [sig_apply, mul_apply]
      simp
    rw [hL, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    have hxm : ∀ y : Fin ℓ → ZMod 2, (x + y = m) ↔ (y = x + m) := fun y ↦ by
      rw [add_comm x y]
      exact vec_add_eq_iff_add_eq y x m
    simp only [hxm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  map_add' A B := by
    ext m
    simp

/-- The `x`-coefficient of `addMonoidAlgebraEquiv ℓ D` is `D.sig x`. -/
@[simp]
theorem addMonoidAlgebraEquiv_apply (D : DyadicMatrix ℓ) (x : Fin ℓ → ZMod 2) :
    (addMonoidAlgebraEquiv ℓ D).coeff x = D.sig x :=
  rfl

/-- Entry `(x, y)` of `(addMonoidAlgebraEquiv ℓ).symm f` is `f.coeff (x + y)`. -/
@[simp]
theorem addMonoidAlgebraEquiv_symm_apply
    (f : AddMonoidAlgebra (ZMod 2) (Fin ℓ → ZMod 2)) (x y : Fin ℓ → ZMod 2) :
    ((addMonoidAlgebraEquiv ℓ).symm f) x y = f.coeff (x + y) :=
  rfl

end DyadicMatrix

end

/-! ### 3. Square Dichotomy and Syndrome Annihilation -/

section SquareDichotomy

open TauCeti (dotProduct_one_eq_hammingNorm)

variable {ℓ : ℕ}

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

private lemma zmod_two_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod_two_cases a with rfl | rfl <;> rfl

private lemma zmod_two_add_ne_zero {a b : ZMod 2} (h : a ≠ b) : a + b ≠ 0 := by
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases b with rfl | rfl <;>
    first | exact absurd rfl h | decide

private lemma zmod_two_add_add_eq_zero {a b c : ZMod 2} (hab : a ≠ b) (hc : c ≠ 0) :
    c + (a + b) = 0 := by
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases b with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl hc | decide

private lemma dyadicMatrix_sq_apply (D : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    (D ^ 2) x y = if x = y then (hammingNorm D.sig : ZMod 2) else 0 := by
  rw [sq, DyadicMatrix.mul_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, DyadicMatrix.apply_eq_sig]
    have hsum : (∑ z : Fin ℓ → ZMod 2, D.sig (x + z) * D.sig (z + x)) =
        ∑ w : Fin ℓ → ZMod 2, D.sig w := by
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z ↦ ?_
      dsimp
      rw [add_comm z x, zmod_two_mul_self]
    rw [hsum]
    have hdot : (∑ w : Fin ℓ → ZMod 2, D.sig w) =
        D.sig ⬝ᵥ (1 : (Fin ℓ → ZMod 2) → ZMod 2) := by
      simp [dotProduct]
    rw [hdot, dotProduct_one_eq_hammingNorm]
  · simp only [hxy, ↓reduceIte, DyadicMatrix.apply_eq_sig]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin ℓ → ZMod 2 ↦ z i₀ = 0)]
    have hbij : (∑ z ∈ Finset.univ.filter (fun z : Fin ℓ → ZMod 2 ↦ ¬z i₀ = 0),
          D.sig (x + z) * D.sig (z + y)) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin ℓ → ZMod 2 ↦ z i₀ = 0),
          D.sig (x + z) * D.sig (z + y) := by
      refine Finset.sum_bij (fun z _ ↦ z + (x + y)) ?_ ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [Pi.add_apply]
        exact zmod_two_add_add_eq_zero hi₀ hz
      · intro a _ b _ hab
        exact add_right_cancel hab
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨w + (x + y), ?_, vec_add_cancel_right w (x + y)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
        rw [hw, zero_add]
        exact zmod_two_add_ne_zero hi₀
      · intro z _
        rw [add_comm z (x + y), vec_add_add_cancel_left x y z,
          vec_add_add_cancel_right x y z, mul_comm]
    rw [hbij]
    exact CharTwo.add_self_eq_zero _

/-- If the signature of `D : DyadicMatrix ℓ` has even Hamming weight, then `D ^ 2 = 0`. -/
public theorem dyadicMatrix_sq_eq_zero_of_even_hammingNorm {D : DyadicMatrix ℓ}
    (h : Even (hammingNorm D.sig)) : D ^ 2 = 0 := by
  ext x y
  rw [dyadicMatrix_sq_apply, ZMod.natCast_eq_zero_iff_even.mpr h]
  simp

/-- If the signature of `D : DyadicMatrix ℓ` has odd Hamming weight, then `D ^ 2 = 1`. -/
public theorem dyadicMatrix_sq_eq_one_of_odd_hammingNorm {D : DyadicMatrix ℓ}
    (h : Odd (hammingNorm D.sig)) : D ^ 2 = 1 := by
  ext x y
  rw [dyadicMatrix_sq_apply]
  obtain ⟨k, hk⟩ := h
  have h1 : (hammingNorm D.sig : ZMod 2) = 1 := by
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
  rw [h1]
  rfl

/-- Product annihilation in terms of parity-check syndromes:
`dyadicMatrix u * dyadicMatrix v = 0` if and only if `u` belongs to the linear code checked by
`(dyadicMatrix v).toMatrix`. -/
public theorem dyadicMatrix_mul_eq_zero_iff (u v : (Fin ℓ → ZMod 2) → ZMod 2) :
    dyadicMatrix u * dyadicMatrix v = 0 ↔ u ∈ (dyadicMatrix v).toMatrix.checkedBy := by
  rw [Matrix.mem_checkedBy_iff]
  constructor
  · intro h
    ext x
    have hsig : (dyadicMatrix u * dyadicMatrix v).sig x = 0 := by
      rw [h, DyadicMatrix.sig_zero, Pi.zero_apply]
    rw [DyadicMatrix.sig_apply, DyadicMatrix.mul_apply] at hsig
    simp only [Matrix.mulVec, dotProduct, dyadicMatrix_apply, zero_add, Pi.zero_apply] at hsig ⊢
    rw [← hsig]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [add_comm x y, mul_comm]
  · intro h
    apply DyadicMatrix.sig_injective
    ext x
    have hx := congrFun h x
    simp only [Matrix.mulVec, dotProduct, dyadicMatrix_apply, Pi.zero_apply] at hx
    rw [DyadicMatrix.sig_apply, DyadicMatrix.mul_apply]
    simp only [dyadicMatrix_apply, zero_add, DyadicMatrix.sig_zero, Pi.zero_apply]
    rw [← hx]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [add_comm y x, mul_comm]

end SquareDichotomy

end InformationTheory
