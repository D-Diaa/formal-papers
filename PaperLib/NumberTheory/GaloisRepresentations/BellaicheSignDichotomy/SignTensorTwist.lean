module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Polarized Sign Group Law, Kronecker Tensors, Duals, Twists, and GL₂ Symmetric Squares

Functoriality of polarized matrix representations and their orthogonal/symplectic signs under
Kronecker tensor products, contragredients, character twists, and explicit $\mathrm{GL}_2$
symmetric and exterior squares, following Clozel--Harris--Taylor and
Barnet-Lamb--Gee--Geraghty--Taylor.

## Main declarations

- `PolarizedSign`, `pairingScalar`, `pairingScalarHom`, `chtMultiplierSign`,
  `chtMultiplierSign_mul`, `chtMultiplierSign_not_mul_hom`: exponent-`2` sign group, multiplicative
  pairing scalar `PolarizedSign →* Rˣ`, and anti-multiplicative CHT sign `ν = -κ`.
- `kroneckerMatrix`, `kroneckerGL`, `PolarizedMatrixRep`, `PolarizedMatrixRep.tensor`,
  `contragredientGL`, `PolarizedMatrixRep.dual`, `PolarizedMatrixRep.twist`: reindexed Kronecker
  products, contragredient duality, and character twists of `(τ, mult)`-polarized representations.
- `sym2Matrix`, `sym2GL2Hom`, `sym2FormMatrix`, `sym2FormGL`, `PolarizedMatrixRep.sym2Polarized`,
  `ext2GL2Hom`, `PolarizedMatrixRep.ext2Polarized`: explicit `GL₂ →* GL₃` symmetric square and
  `GL₂ →* GL₁` exterior square lifting symplectic rank-`2` representations to orthogonal ones.
- `ratOrthogonalRep`, `ratSymplecticRep`, `complexOrthogonalRep`, `complexSymplecticRep`,
  `ratSym2Witness`, `complexSym2Witness`, `chtMultiplierSign_rat_not_multiplicative`,
  `not_isUnit_det_sym2FormMatrix_zmod2`: concrete `0`-hypothesis witnesses and sharpness theorems.
-/

@[expose] public section

namespace GaloisRepresentations.BellaicheSignDichotomy.SignTensorTwist

/-! ### 1. Polarized Sign Group and CHT Multiplier Sign Translation -/

/-- Symmetry sign of a bilinear form (`orthogonal` for `+1`, `symplectic` for `-1`). -/
inductive PolarizedSign : Type
  | orthogonal : PolarizedSign
  | symplectic : PolarizedSign
  deriving DecidableEq, Repr

namespace PolarizedSign

/-- Group multiplication on `PolarizedSign` encoding tensor-product parity of bilinear forms. -/
def mul : PolarizedSign → PolarizedSign → PolarizedSign
  | .orthogonal, s => s
  | .symplectic, .orthogonal => .symplectic
  | .symplectic, .symplectic => .orthogonal

/-- Default `Inhabited` structure on `PolarizedSign` with basepoint `orthogonal`. -/
scoped instance instInhabitedPolarizedSign : Inhabited PolarizedSign := ⟨.orthogonal⟩

/-- Finite enumeration `{orthogonal, symplectic}` of `PolarizedSign`. -/
scoped instance instFintypePolarizedSign : Fintype PolarizedSign where
  elems := {.orthogonal, .symplectic}
  complete
    | .orthogonal => by simp
    | .symplectic => by simp

/-- Abelian group structure of order `2` on `PolarizedSign` with identity `orthogonal`. -/
scoped instance instCommGroupPolarizedSign : CommGroup PolarizedSign where
  one := .orthogonal
  mul := mul
  inv s := s
  mul_assoc
    | .orthogonal, _, _ => rfl
    | .symplectic, .orthogonal, _ => rfl
    | .symplectic, .symplectic, .orthogonal => rfl
    | .symplectic, .symplectic, .symplectic => rfl
  one_mul _ := rfl
  mul_one
    | .orthogonal => rfl
    | .symplectic => rfl
  inv_mul_cancel
    | .orthogonal => rfl
    | .symplectic => rfl
  mul_comm
    | .orthogonal, .orthogonal => rfl
    | .orthogonal, .symplectic => rfl
    | .symplectic, .orthogonal => rfl
    | .symplectic, .symplectic => rfl

/-- The identity element of `PolarizedSign` is `orthogonal`. -/
theorem one_eq_orthogonal : (1 : PolarizedSign) = .orthogonal := rfl

/-- Distinctness `symplectic ≠ orthogonal`. -/
theorem symplectic_ne_orthogonal : PolarizedSign.symplectic ≠ .orthogonal :=
  PolarizedSign.noConfusion

/-- Product `orthogonal * orthogonal = orthogonal`. -/
theorem orthogonal_mul_orthogonal : PolarizedSign.orthogonal * .orthogonal = .orthogonal := rfl

/-- Product `orthogonal * symplectic = symplectic`. -/
theorem orthogonal_mul_symplectic : PolarizedSign.orthogonal * .symplectic = .symplectic := rfl

/-- Product `symplectic * orthogonal = symplectic`. -/
theorem symplectic_mul_orthogonal : PolarizedSign.symplectic * .orthogonal = .symplectic := rfl

/-- Product `symplectic * symplectic = orthogonal`. -/
theorem symplectic_mul_symplectic : PolarizedSign.symplectic * .symplectic = .orthogonal := rfl

/-- Every polarized sign squares to `1` under group multiplication. -/
theorem mul_self_eq_one : ∀ s : PolarizedSign, s * s = 1
  | .orthogonal => rfl
  | .symplectic => rfl

/-- Exponent-two identity `s ^ 2 = 1` in `PolarizedSign`. -/
theorem sq_eq_one (s : PolarizedSign) : s ^ 2 = 1 := by
  rw [sq]
  exact mul_self_eq_one s

/-- Every element of `PolarizedSign` has multiplicative order dividing `2`. -/
theorem orderOf_dvd_two (s : PolarizedSign) : orderOf s ∣ 2 :=
  orderOf_dvd_of_pow_eq_one (sq_eq_one s)

/-- Multiplicative order of `orthogonal` is `1`. -/
theorem orderOf_orthogonal : orderOf PolarizedSign.orthogonal = 1 := orderOf_one

/-- Multiplicative order of `symplectic` is `2`. -/
theorem orderOf_symplectic : orderOf PolarizedSign.symplectic = 2 :=
  orderOf_eq_prime (sq_eq_one .symplectic) symplectic_ne_orthogonal

end PolarizedSign

open scoped PolarizedSign

/-- Canonical multiplicative isomorphism `PolarizedSign ≃* Multiplicative (ZMod 2)`. -/
def polarizedSignZMod2Equiv : PolarizedSign ≃* Multiplicative (ZMod 2) where
  toFun
    | .orthogonal => Multiplicative.ofAdd 0
    | .symplectic => Multiplicative.ofAdd 1
  invFun x := if Multiplicative.toAdd x = 0 then .orthogonal else .symplectic
  left_inv
    | .orthogonal => by simp
    | .symplectic => by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h10]
  right_inv x := by
    ext
    have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
      fin_cases x
      exacts [Or.inl rfl, Or.inr rfl]
    rcases hx with h0 | h1
    · simp [h0]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h1, h10]
  map_mul'
    | .orthogonal, .orthogonal => by
      rw [PolarizedSign.orthogonal_mul_orthogonal, ← ofAdd_add, add_zero]
    | .orthogonal, .symplectic => by
      rw [PolarizedSign.orthogonal_mul_symplectic, ← ofAdd_add, zero_add]
    | .symplectic, .orthogonal => by
      rw [PolarizedSign.symplectic_mul_orthogonal, ← ofAdd_add, add_zero]
    | .symplectic, .symplectic => by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [PolarizedSign.symplectic_mul_symplectic, ← ofAdd_add, h11]

/-- Unit scalar `±1 : Rˣ` encoding `Bᵀ = pairingScalar s R • B`. -/
def pairingScalar (s : PolarizedSign) (R : Type*) [CommRing R] : Rˣ :=
  match s with
  | .orthogonal => 1
  | .symplectic => -1

@[simp] theorem pairingScalar_orthogonal (R : Type*) [CommRing R] :
    pairingScalar .orthogonal R = 1 := rfl

@[simp] theorem pairingScalar_symplectic (R : Type*) [CommRing R] :
    pairingScalar .symplectic R = -1 := rfl

/-- Evaluation of `pairingScalar` at `1 : PolarizedSign`. -/
theorem pairingScalar_one (R : Type*) [CommRing R] : pairingScalar 1 R = 1 := rfl

/-- Multiplicativity of `pairingScalar` across `PolarizedSign`. -/
theorem pairingScalar_mul : ∀ (s₁ s₂ : PolarizedSign) (R : Type*) [CommRing R],
    pairingScalar (s₁ * s₂) R = pairingScalar s₁ R * pairingScalar s₂ R
  | .orthogonal, _, R, _ => by
    rw [PolarizedSign.one_eq_orthogonal.symm, one_mul, pairingScalar_one, one_mul]
  | .symplectic, .orthogonal, R, _ => by
    rw [PolarizedSign.symplectic_mul_orthogonal, pairingScalar_orthogonal, mul_one]
  | .symplectic, .symplectic, R, _ => by
    rw [PolarizedSign.symplectic_mul_symplectic, pairingScalar_orthogonal,
      pairingScalar_symplectic, neg_mul_neg, one_mul]

/-- Self-inverseness `(pairingScalar s R)⁻¹ = pairingScalar s R` in `Rˣ`. -/
theorem pairingScalar_inv : ∀ (s : PolarizedSign) (R : Type*) [CommRing R],
    (pairingScalar s R)⁻¹ = pairingScalar s R
  | .orthogonal, _, _ => by simp
  | .symplectic, _, _ => Units.ext (by simp)

/-- Square identity `pairingScalar s R ^ 2 = 1` in `Rˣ`. -/
theorem pairingScalar_sq (s : PolarizedSign) (R : Type*) [CommRing R] :
    pairingScalar s R ^ 2 = 1 := by
  rw [sq, ← pairingScalar_mul, PolarizedSign.mul_self_eq_one, pairingScalar_one]

/-- Underlying ring-element square `(pairingScalar s R : R) * (pairingScalar s R : R) = 1`. -/
theorem val_pairingScalar_mul_self : ∀ (s : PolarizedSign) (R : Type*) [CommRing R],
    (pairingScalar s R : R) * (pairingScalar s R : R) = 1
  | .orthogonal, _, _ => by simp
  | .symplectic, _, _ => by simp

/-- Bundled multiplicative homomorphism `PolarizedSign →* Rˣ`. -/
def pairingScalarHom (R : Type*) [CommRing R] : PolarizedSign →* Rˣ :=
  ⟨⟨fun s ↦ pairingScalar s R, pairingScalar_one R⟩, fun s₁ s₂ ↦ pairingScalar_mul s₁ s₂ R⟩

@[simp] theorem pairingScalarHom_apply (R : Type*) [CommRing R] (s : PolarizedSign) :
    pairingScalarHom R s = pairingScalar s R := rfl

/-- Whenever `(2 : R) ≠ 0`, `pairingScalarHom R` embeds `PolarizedSign` injectively into `Rˣ`. -/
theorem pairingScalarHom_injective {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    Function.Injective (pairingScalarHom R) := by
  have hne : pairingScalar .orthogonal R ≠ pairingScalar .symplectic R := fun heq ↦ by
    have hval := congrArg Units.val heq
    simp only [pairingScalar_orthogonal, Units.val_one, pairingScalar_symplectic,
      Units.val_neg] at hval
    apply h2
    linear_combination hval
  rintro (rfl | rfl) (rfl | rfl) hs
  exacts [rfl, absurd hs hne, absurd hs.symm hne, rfl]

/-- In characteristic `2`, `pairingScalar` collapses `symplectic` and `orthogonal`. -/
theorem pairingScalar_eq_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    pairingScalar .symplectic R = pairingScalar .orthogonal R := by
  ext
  simp only [pairingScalar_symplectic, Units.val_neg, Units.val_one, pairingScalar_orthogonal]
  linear_combination -h2

/-- CHT disconnected-group multiplier sign `ν(r(c)) = -κ` (`-1` for `orthogonal`, `+1` for
`symplectic`). -/
def chtMultiplierSign (s : PolarizedSign) (R : Type*) [CommRing R] : Rˣ := -pairingScalar s R

@[simp] theorem chtMultiplierSign_orthogonal (R : Type*) [CommRing R] :
    chtMultiplierSign .orthogonal R = -1 := rfl

@[simp] theorem chtMultiplierSign_symplectic (R : Type*) [CommRing R] :
    chtMultiplierSign .symplectic R = 1 := neg_neg 1

/-- Self-inverseness of `chtMultiplierSign s R` in `Rˣ`. -/
theorem chtMultiplierSign_inv : ∀ (s : PolarizedSign) (R : Type*) [CommRing R],
    (chtMultiplierSign s R)⁻¹ = chtMultiplierSign s R
  | .orthogonal, _, _ => Units.ext (by simp)
  | .symplectic, _, _ => by simp

/-- Square identity `chtMultiplierSign s R ^ 2 = 1` in `Rˣ`. -/
theorem chtMultiplierSign_sq (s : PolarizedSign) (R : Type*) [CommRing R] :
    chtMultiplierSign s R ^ 2 = 1 := by
  rw [chtMultiplierSign, neg_sq]
  exact pairingScalar_sq s R

/-- Anti-multiplicative CHT multiplier tensor identity. -/
theorem chtMultiplierSign_mul (s₁ s₂ : PolarizedSign) (R : Type*) [CommRing R] :
    chtMultiplierSign (s₁ * s₂) R = -(chtMultiplierSign s₁ R * chtMultiplierSign s₂ R) := by
  rw [chtMultiplierSign, chtMultiplierSign, chtMultiplierSign, pairingScalar_mul, neg_mul_neg]

/-- Sharpness against naive CHT sign multiplication when `(2 : R) ≠ 0`. -/
theorem chtMultiplierSign_not_mul_hom {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ (∀ s₁ s₂ : PolarizedSign,
      chtMultiplierSign (s₁ * s₂) R = chtMultiplierSign s₁ R * chtMultiplierSign s₂ R) := by
  intro hmul
  have hval := congrArg Units.val (hmul .orthogonal .orthogonal)
  rw [PolarizedSign.orthogonal_mul_orthogonal] at hval
  simp only [chtMultiplierSign_orthogonal, Units.val_mul, Units.val_neg, Units.val_one] at hval
  apply h2
  linear_combination -hval

/-- Non-existence of any `MonoidHom` agreeing with `chtMultiplierSign · R` when `(2 : R) ≠ 0`. -/
theorem not_exists_monoidHom_chtMultiplierSign {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ ∃ φ : PolarizedSign →* Rˣ, ∀ s : PolarizedSign, φ s = chtMultiplierSign s R := by
  rintro ⟨φ, hφ⟩
  apply chtMultiplierSign_not_mul_hom h2
  intro s₁ s₂
  rw [← hφ (s₁ * s₂), ← hφ s₁, ← hφ s₂, φ.map_mul]

/-! ### 2. Reindexed Kronecker Products and Tensor Products of Polarized Representations -/

private lemma matrix_scalar_eq_smul_one {n : ℕ} {R : Type*} [CommRing R] (r : R) :
    Matrix.scalar (Fin n) r = r • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma coe_gl_scalar_eq_smul_one {n : ℕ} {R : Type*} [CommRing R] (u : Rˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) u).1 = (u : R) • (1 : Matrix (Fin n) (Fin n) R) :=
  matrix_scalar_eq_smul_one (u : R)

private lemma gl_entry_eq {n : ℕ} {R : Type*} [CommRing R]
    {g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) R} (h : g₁ = g₂) (i j : Fin n) :
    g₁.1 i j = g₂.1 i j := by rw [h]

section KroneckerGL

open scoped Kronecker

/-- Square Kronecker tensor product reindexed along `finProdFinEquiv`. -/
def kroneckerMatrix {n₁ n₂ : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

@[simp] theorem kroneckerMatrix_finProdFinEquiv {n₁ n₂ : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (i₁ j₁ : Fin n₁) (i₂ j₂ : Fin n₂) :
    kroneckerMatrix A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
      A i₁ j₁ * B i₂ j₂ := by simp [kroneckerMatrix]

@[simp] theorem kroneckerMatrix_one_one {n₁ n₂ : ℕ} {R : Type*} [CommRing R] :
    kroneckerMatrix (1 : Matrix (Fin n₁) (Fin n₁) R) (1 : Matrix (Fin n₂) (Fin n₂) R) = 1 := by
  simp [kroneckerMatrix]

/-- Mixed-product identity `(A₁ * A₂) ⊗ (B₁ * B₂) = (A₁ ⊗ B₁) * (A₂ ⊗ B₂)`. -/
theorem kroneckerMatrix_mul_mul {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) R) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) R) :
    kroneckerMatrix (A₁ * A₂) (B₁ * B₂) = kroneckerMatrix A₁ B₁ * kroneckerMatrix A₂ B₂ := by
  calc
    kroneckerMatrix (A₁ * A₂) (B₁ * B₂) =
        Matrix.reindexRingEquiv R finProdFinEquiv ((A₁ * A₂) ⊗ₖ (B₁ * B₂)) := rfl
    _ = Matrix.reindexRingEquiv R finProdFinEquiv ((A₁ ⊗ₖ B₁) * (A₂ ⊗ₖ B₂)) := by
      rw [Matrix.mul_kronecker_mul]
    _ = kroneckerMatrix A₁ B₁ * kroneckerMatrix A₂ B₂ :=
      (Matrix.reindexRingEquiv R finProdFinEquiv).map_mul (A₁ ⊗ₖ B₁) (A₂ ⊗ₖ B₂)

/-- Transpose compatibility `(kroneckerMatrix A B)ᵀ = kroneckerMatrix Aᵀ Bᵀ`. -/
theorem kroneckerMatrix_transpose {n₁ n₂ : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    (kroneckerMatrix A B).transpose = kroneckerMatrix A.transpose B.transpose :=
  Matrix.ext fun _ _ ↦ rfl

/-- Simultaneous scalar compatibility of `kroneckerMatrix`. -/
theorem kroneckerMatrix_smul_smul {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (r₁ r₂ : R) (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    kroneckerMatrix (r₁ • A) (r₂ • B) = (r₁ * r₂) • kroneckerMatrix A B := by
  ext i j
  simp only [kroneckerMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Kronecker product of two scalar matrices is the product scalar matrix. -/
theorem kroneckerMatrix_scalar_scalar {n₁ n₂ : ℕ} {R : Type*} [CommRing R] (r₁ r₂ : R) :
    kroneckerMatrix (Matrix.scalar (Fin n₁) r₁) (Matrix.scalar (Fin n₂) r₂) =
      Matrix.scalar (Fin (n₁ * n₂)) (r₁ * r₂) := by
  rw [matrix_scalar_eq_smul_one, matrix_scalar_eq_smul_one, matrix_scalar_eq_smul_one,
    kroneckerMatrix_smul_smul, kroneckerMatrix_one_one]

/-- Determinant formula `(kroneckerMatrix A B).det = A.det ^ n₂ * B.det ^ n₁`. -/
theorem det_kroneckerMatrix {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    (kroneckerMatrix A B).det = A.det ^ n₂ * B.det ^ n₁ := by
  rw [kroneckerMatrix, Matrix.det_reindex_self, Matrix.det_kronecker, Fintype.card_fin,
    Fintype.card_fin]

/-- Trace multiplicativity `(kroneckerMatrix A B).trace = A.trace * B.trace`. -/
theorem trace_kroneckerMatrix {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    (kroneckerMatrix A B).trace = A.trace * B.trace := by
  have hsum : (kroneckerMatrix A B).trace = (A ⊗ₖ B).trace := by
    simp only [kroneckerMatrix, Matrix.trace, Matrix.diag, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact Equiv.sum_comp finProdFinEquiv.symm (fun x ↦ (A ⊗ₖ B) x x)
  rw [hsum, Matrix.trace_kronecker]

/-- Reindexed Kronecker tensor product homomorphism
`GL (Fin n₁) R × GL (Fin n₂) R →* GL (Fin (n₁ * n₂)) R`. -/
def kroneckerGL (n₁ n₂ : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n₁) R × Matrix.GeneralLinearGroup (Fin n₂) R →*
      Matrix.GeneralLinearGroup (Fin (n₁ * n₂)) R where
  toFun p :=
    { val := kroneckerMatrix p.1.1 p.2.1
      inv := kroneckerMatrix (p.1⁻¹).1 (p.2⁻¹).1
      val_inv := by
        rw [← kroneckerMatrix_mul_mul, p.1.mul_inv, p.2.mul_inv, kroneckerMatrix_one_one]
      inv_val := by
        rw [← kroneckerMatrix_mul_mul, p.1.inv_mul, p.2.inv_mul, kroneckerMatrix_one_one] }
  map_one' := Units.ext kroneckerMatrix_one_one
  map_mul' p q := Units.ext (kroneckerMatrix_mul_mul p.1.1 q.1.1 p.2.1 q.2.1)

@[scoped simp] theorem val_kroneckerGL {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (g₁ : Matrix.GeneralLinearGroup (Fin n₁) R) (g₂ : Matrix.GeneralLinearGroup (Fin n₂) R) :
    (kroneckerGL n₁ n₂ R (g₁, g₂)).1 = kroneckerMatrix g₁.1 g₂.1 := rfl

/-- Explicit inverse compatibility `(kroneckerGL (g₁, g₂))⁻¹ = kroneckerGL (g₁⁻¹, g₂⁻¹)`. -/
theorem kroneckerGL_inv {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (g₁ : Matrix.GeneralLinearGroup (Fin n₁) R) (g₂ : Matrix.GeneralLinearGroup (Fin n₂) R) :
    (kroneckerGL n₁ n₂ R (g₁, g₂))⁻¹ = kroneckerGL n₁ n₂ R (g₁⁻¹, g₂⁻¹) :=
  ((kroneckerGL n₁ n₂ R).map_inv (g₁, g₂)).symm

/-- Determinant of `kroneckerGL n₁ n₂ R (g₁, g₂)` in `Rˣ`. -/
theorem det_kroneckerGL {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (g₁ : Matrix.GeneralLinearGroup (Fin n₁) R) (g₂ : Matrix.GeneralLinearGroup (Fin n₂) R) :
    Matrix.GeneralLinearGroup.det (kroneckerGL n₁ n₂ R (g₁, g₂)) =
      Matrix.GeneralLinearGroup.det g₁ ^ n₂ * Matrix.GeneralLinearGroup.det g₂ ^ n₁ := by
  ext
  simp [det_kroneckerMatrix]

/-- Scalar compatibility of `kroneckerGL` on `Matrix.GeneralLinearGroup.scalar`. -/
theorem kroneckerGL_scalar {n₁ n₂ : ℕ} {R : Type*} [CommRing R] (u₁ u₂ : Rˣ) :
    kroneckerGL n₁ n₂ R
        (Matrix.GeneralLinearGroup.scalar (Fin n₁) u₁,
         Matrix.GeneralLinearGroup.scalar (Fin n₂) u₂) =
      Matrix.GeneralLinearGroup.scalar (Fin (n₁ * n₂)) (u₁ * u₂) :=
  Units.ext (kroneckerMatrix_scalar_scalar (n₁ := n₁) (n₂ := n₂) (u₁ : R) (u₂ : R))
end KroneckerGL

/-- Bundled `n`-dimensional `(τ, mult)`-polarized matrix representation of `(Δ, τ)` over `R`. -/
structure PolarizedMatrixRep (Δ : Type*) [Group Δ] (τ : MulAut Δ)
    (R : Type*) [CommRing R] (n : ℕ) where
  /-- Underlying `n`-dimensional matrix representation of `Δ`. -/
  rep : Δ →* Matrix.GeneralLinearGroup (Fin n) R
  /-- Multiplier character `Δ →* Rˣ` governing the polarization pairing. -/
  mult : Δ →* Rˣ
  /-- Nondegenerate bilinear pairing matrix in `GL_n(R)`. -/
  form : Matrix.GeneralLinearGroup (Fin n) R
  /-- Orthogonal (`+1`) or symplectic (`-1`) symmetry sign of `form`. -/
  sign : PolarizedSign
  /-- `(τ, mult)`-equivariance of the bilinear form `form`. -/
  intertwines : ∀ δ : Δ, (rep δ).1.transpose * form.1 * (rep (τ δ)).1 = (mult δ : R) • form.1
  /-- Transpose symmetry or skew-symmetry of `form` governed by `pairingScalar sign R`. -/
  transpose_form : form.1.transpose = (pairingScalar sign R : R) • form.1

namespace PolarizedMatrixRep

section General

variable {Δ : Type*} [Group Δ] {τ : MulAut Δ} {R : Type*} [CommRing R]

/-- Componentwise extensionality for `PolarizedMatrixRep`. -/
@[ext] theorem ext {n : ℕ} {D₁ D₂ : PolarizedMatrixRep Δ τ R n}
    (hrep : D₁.rep = D₂.rep) (hmult : D₁.mult = D₂.mult)
    (hform : D₁.form = D₂.form) (hsign : D₁.sign = D₂.sign) : D₁ = D₂ := by
  rcases D₁ with ⟨_, _, _, _, _, _⟩
  rcases D₂ with ⟨_, _, _, _, _, _⟩
  subst hrep hmult hform hsign
  rfl

/-- Transposed intertwining identity swapping `rep δ` and `rep (τ δ)`. -/
theorem intertwines_symm {n : ℕ} (D : PolarizedMatrixRep Δ τ R n) (δ : Δ) :
    (D.rep (τ δ)).1.transpose * D.form.1 * (D.rep δ).1 = (D.mult δ : R) • D.form.1 := by
  have htr := congrArg Matrix.transpose (D.intertwines δ)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, D.transpose_form, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at htr
  have hcancel :=
    congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ (pairingScalar D.sign R : R) • M) htr
  rw [smul_smul, smul_smul, val_pairingScalar_mul_self, one_smul] at hcancel
  have hcomm :
      (pairingScalar D.sign R : R) * ((D.mult δ : R) * (pairingScalar D.sign R : R)) =
        (D.mult δ : R) * ((pairingScalar D.sign R : R) * (pairingScalar D.sign R : R)) := by ring
  rw [hcomm, val_pairingScalar_mul_self, mul_one, ← Matrix.mul_assoc] at hcancel
  exact hcancel

/-- When `τ` is an involution and `n ≥ 1`, `D.mult` is automatically `τ`-invariant. -/
theorem mult_apply_involution_eq {n : ℕ} [NeZero n] (D : PolarizedMatrixRep Δ τ R n)
    (hτ : ∀ δ : Δ, τ (τ δ) = δ) (δ : Δ) : D.mult (τ δ) = D.mult δ := by
  have h1 := D.intertwines (τ δ)
  rw [hτ δ] at h1
  have heq : (D.mult (τ δ) : R) • D.form.1 = (D.mult δ : R) • D.form.1 :=
    h1.symm.trans (D.intertwines_symm δ)
  have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M * (D.form⁻¹).1) heq
  rw [Matrix.smul_mul, Matrix.smul_mul, D.form.mul_inv] at hmul
  have h00 := congrFun (congrFun hmul 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact Units.ext h00

/-- Kronecker tensor product `D₁.tensor D₂` on `Fin (n₁ * n₂)`. -/
def tensor {n₁ n₂ : ℕ} (D₁ : PolarizedMatrixRep Δ τ R n₁) (D₂ : PolarizedMatrixRep Δ τ R n₂) :
    PolarizedMatrixRep Δ τ R (n₁ * n₂) where
  rep := (kroneckerGL n₁ n₂ R).comp (MonoidHom.prod D₁.rep D₂.rep)
  mult := D₁.mult * D₂.mult
  form := kroneckerGL n₁ n₂ R (D₁.form, D₂.form)
  sign := D₁.sign * D₂.sign
  intertwines δ := by
    simp only [MonoidHom.comp_apply, MonoidHom.prod_apply, val_kroneckerGL,
      MonoidHom.mul_apply, Units.val_mul]
    rw [kroneckerMatrix_transpose, ← kroneckerMatrix_mul_mul, ← kroneckerMatrix_mul_mul,
      D₁.intertwines δ, D₂.intertwines δ, kroneckerMatrix_smul_smul]
  transpose_form := by
    simp only [val_kroneckerGL]
    rw [kroneckerMatrix_transpose, D₁.transpose_form, D₂.transpose_form,
      kroneckerMatrix_smul_smul, pairingScalar_mul, Units.val_mul]

@[scoped simp] theorem tensor_rep_apply {n₁ n₂ : ℕ} (D₁ : PolarizedMatrixRep Δ τ R n₁)
    (D₂ : PolarizedMatrixRep Δ τ R n₂) (δ : Δ) :
    (D₁.tensor D₂).rep δ = kroneckerGL n₁ n₂ R (D₁.rep δ, D₂.rep δ) := rfl

@[simp] theorem tensor_mult {n₁ n₂ : ℕ} (D₁ : PolarizedMatrixRep Δ τ R n₁)
    (D₂ : PolarizedMatrixRep Δ τ R n₂) : (D₁.tensor D₂).mult = D₁.mult * D₂.mult := rfl

@[simp] theorem tensor_form {n₁ n₂ : ℕ} (D₁ : PolarizedMatrixRep Δ τ R n₁)
    (D₂ : PolarizedMatrixRep Δ τ R n₂) :
    (D₁.tensor D₂).form = kroneckerGL n₁ n₂ R (D₁.form, D₂.form) := rfl

@[simp] theorem tensor_sign {n₁ n₂ : ℕ} (D₁ : PolarizedMatrixRep Δ τ R n₁)
    (D₂ : PolarizedMatrixRep Δ τ R n₂) : (D₁.tensor D₂).sign = D₁.sign * D₂.sign := rfl

/-- Tensoring two symplectic representations produces an orthogonal representation. -/
theorem tensor_sign_symplectic_symplectic {n₁ n₂ : ℕ}
    (D₁ : PolarizedMatrixRep Δ τ R n₁) (D₂ : PolarizedMatrixRep Δ τ R n₂)
    (h₁ : D₁.sign = .symplectic) (h₂ : D₂.sign = .symplectic) :
    (D₁.tensor D₂).sign = .orthogonal ∧
      (D₁.tensor D₂).form.1.transpose = (D₁.tensor D₂).form.1 ∧
      chtMultiplierSign (D₁.tensor D₂).sign R = -1 := by
  have hs : (D₁.tensor D₂).sign = .orthogonal := by
    rw [tensor_sign, h₁, h₂, PolarizedSign.symplectic_mul_symplectic]
  have htr := (D₁.tensor D₂).transpose_form
  rw [hs, pairingScalar_orthogonal, Units.val_one, one_smul] at htr
  exact ⟨hs, htr, by rw [hs, chtMultiplierSign_orthogonal]⟩

/-- Tensoring an orthogonal and a symplectic representation produces a symplectic one. -/
theorem tensor_sign_orthogonal_symplectic {n₁ n₂ : ℕ}
    (D₁ : PolarizedMatrixRep Δ τ R n₁) (D₂ : PolarizedMatrixRep Δ τ R n₂)
    (h₁ : D₁.sign = .orthogonal) (h₂ : D₂.sign = .symplectic) :
    (D₁.tensor D₂).sign = .symplectic ∧
      (D₁.tensor D₂).form.1.transpose = -(D₁.tensor D₂).form.1 ∧
      chtMultiplierSign (D₁.tensor D₂).sign R = 1 := by
  have hs : (D₁.tensor D₂).sign = .symplectic := by
    rw [tensor_sign, h₁, h₂, PolarizedSign.orthogonal_mul_symplectic]
  have htr := (D₁.tensor D₂).transpose_form
  rw [hs, pairingScalar_symplectic, Units.val_neg, Units.val_one, neg_one_smul] at htr
  exact ⟨hs, htr, by rw [hs, chtMultiplierSign_symplectic]⟩

/-- Tensoring a symplectic and an orthogonal representation produces a symplectic one. -/
theorem tensor_sign_symplectic_orthogonal {n₁ n₂ : ℕ}
    (D₁ : PolarizedMatrixRep Δ τ R n₁) (D₂ : PolarizedMatrixRep Δ τ R n₂)
    (h₁ : D₁.sign = .symplectic) (h₂ : D₂.sign = .orthogonal) :
    (D₁.tensor D₂).sign = .symplectic ∧
      (D₁.tensor D₂).form.1.transpose = -(D₁.tensor D₂).form.1 ∧
      chtMultiplierSign (D₁.tensor D₂).sign R = 1 := by
  have hs : (D₁.tensor D₂).sign = .symplectic := by
    rw [tensor_sign, h₁, h₂, PolarizedSign.symplectic_mul_orthogonal]
  have htr := (D₁.tensor D₂).transpose_form
  rw [hs, pairingScalar_symplectic, Units.val_neg, Units.val_one, neg_one_smul] at htr
  exact ⟨hs, htr, by rw [hs, chtMultiplierSign_symplectic]⟩

/-- Tensoring two orthogonal representations produces an orthogonal representation. -/
theorem tensor_sign_orthogonal_orthogonal {n₁ n₂ : ℕ}
    (D₁ : PolarizedMatrixRep Δ τ R n₁) (D₂ : PolarizedMatrixRep Δ τ R n₂)
    (h₁ : D₁.sign = .orthogonal) (h₂ : D₂.sign = .orthogonal) :
    (D₁.tensor D₂).sign = .orthogonal ∧
      (D₁.tensor D₂).form.1.transpose = (D₁.tensor D₂).form.1 ∧
      chtMultiplierSign (D₁.tensor D₂).sign R = -1 := by
  have hs : (D₁.tensor D₂).sign = .orthogonal := by
    rw [tensor_sign, h₁, h₂, PolarizedSign.orthogonal_mul_orthogonal]
  have htr := (D₁.tensor D₂).transpose_form
  rw [hs, pairingScalar_orthogonal, Units.val_one, one_smul] at htr
  exact ⟨hs, htr, by rw [hs, chtMultiplierSign_orthogonal]⟩

/-- Anti-multiplicative CHT multiplier sign law on Kronecker tensor products. -/
theorem chtMultiplierSign_tensor_sign {n₁ n₂ : ℕ}
    (D₁ : PolarizedMatrixRep Δ τ R n₁) (D₂ : PolarizedMatrixRep Δ τ R n₂) :
    chtMultiplierSign (D₁.tensor D₂).sign R =
      -(chtMultiplierSign D₁.sign R * chtMultiplierSign D₂.sign R) := by
  rw [tensor_sign, chtMultiplierSign_mul]
end General
end PolarizedMatrixRep

/-! ### 3. Contragredients and Character Twists -/

/-- Contragredient automorphism `g ↦ (g⁻¹)ᵀ` on `GL (Fin n) R`. -/
def contragredientGL (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun g :=
    { val := (g⁻¹).1.transpose
      inv := g.1.transpose
      val_inv := by rw [← Matrix.transpose_mul, g.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, g.inv_mul, Matrix.transpose_one] }
  map_one' := Units.ext (by
    simp only [inv_one, Matrix.GeneralLinearGroup.coe_one, Matrix.transpose_one])
  map_mul' g₁ g₂ := Units.ext (by
    change ((g₁ * g₂)⁻¹).1.transpose = (g₁⁻¹).1.transpose * (g₂⁻¹).1.transpose
    rw [mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul])

@[scoped simp] theorem val_contragredientGL {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (contragredientGL n R g).1 = (g⁻¹).1.transpose := rfl

/-- Double-contragredient involutivity `contragredientGL (contragredientGL g) = g`. -/
@[simp] theorem contragredientGL_contragredientGL {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    contragredientGL n R (contragredientGL n R g) = g :=
  Units.ext (Matrix.transpose_transpose g.1)

/-- Determinant of the contragredient matrix `(g⁻¹)ᵀ` equals `(det g)⁻¹`. -/
theorem det_contragredientGL {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.det (contragredientGL n R g) =
      (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  refine eq_inv_iff_mul_eq_one.mpr ?_
  ext
  change ((contragredientGL n R g).1).det * g.1.det = 1
  rw [val_contragredientGL, Matrix.det_transpose, ← Matrix.det_mul, g.inv_mul, Matrix.det_one]

/-- Character-twisted matrix representation `(ψ δ • 1) * rep δ` bundled as a `MonoidHom`. -/
def twistRepHom {Δ : Type*} [Group Δ] {R : Type*} [CommRing R] {n : ℕ}
    (rep : Δ →* Matrix.GeneralLinearGroup (Fin n) R) (ψ : Δ →* Rˣ) :
    Δ →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun δ := Matrix.GeneralLinearGroup.scalar (Fin n) (ψ δ) * rep δ
  map_one' := by simp
  map_mul' δ₁ δ₂ := by
    rw [ψ.map_mul, (Matrix.GeneralLinearGroup.scalar (Fin n)).map_mul, rep.map_mul,
      mul_assoc, ← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin n) (ψ δ₂)),
      Matrix.GeneralLinearGroup.scalar_commute (ψ δ₂) (rep δ₁)]
    simp only [mul_assoc]

@[scoped simp] theorem twistRepHom_apply {Δ : Type*} [Group Δ] {R : Type*} [CommRing R] {n : ℕ}
    (rep : Δ →* Matrix.GeneralLinearGroup (Fin n) R) (ψ : Δ →* Rˣ) (δ : Δ) :
    twistRepHom rep ψ δ = Matrix.GeneralLinearGroup.scalar (Fin n) (ψ δ) * rep δ := rfl

namespace PolarizedMatrixRep

section DualAndTwist

variable {Δ : Type*} [Group Δ] {τ : MulAut Δ} {R : Type*} [CommRing R] {n : ℕ}

/-- Transpose symmetry `(form⁻¹)ᵀ = pairingScalar D.sign R • form⁻¹` of the inverse pairing. -/
theorem transpose_form_inv (D : PolarizedMatrixRep Δ τ R n) :
    (D.form⁻¹).1.transpose = (pairingScalar D.sign R : R) • (D.form⁻¹).1 := by
  have hprod :
      D.form.1.transpose * (D.form⁻¹).1.transpose =
        D.form.1.transpose * ((pairingScalar D.sign R : R) • (D.form⁻¹).1) := by
    calc
      D.form.1.transpose * (D.form⁻¹).1.transpose =
          ((D.form⁻¹).1 * D.form.1).transpose := by rw [← Matrix.transpose_mul]
      _ = 1 := by rw [D.form.inv_mul, Matrix.transpose_one]
      _ = ((pairingScalar D.sign R : R) * (pairingScalar D.sign R : R)) •
            (D.form.1 * (D.form⁻¹).1) := by
        rw [val_pairingScalar_mul_self, D.form.mul_inv, one_smul]
      _ = D.form.1.transpose * ((pairingScalar D.sign R : R) • (D.form⁻¹).1) := by
        rw [← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← D.transpose_form]
  have hleft := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ (D.form⁻¹).1.transpose * M) hprod
  have hinv : (D.form⁻¹).1.transpose * D.form.1.transpose = 1 := by
    rw [← Matrix.transpose_mul, D.form.mul_inv, Matrix.transpose_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.one_mul] at hleft
  exact hleft

/-- Contragredient polarized representation `D.dual = (rep⁻ᵀ, mult⁻¹, form⁻¹, sign)`. -/
def dual (D : PolarizedMatrixRep Δ τ R n) : PolarizedMatrixRep Δ τ R n where
  rep := (contragredientGL n R).comp D.rep
  mult := D.mult⁻¹
  form := D.form⁻¹
  sign := D.sign
  intertwines δ := by
    simp only [MonoidHom.comp_apply, val_contragredientGL, Matrix.transpose_transpose,
      MonoidHom.inv_apply]
    let A : Matrix (Fin n) (Fin n) R := (((D.mult δ)⁻¹ : Rˣ) : R) • (D.form⁻¹).1
    let B : Matrix (Fin n) (Fin n) R := (D.mult δ : R) • D.form.1
    let L : Matrix (Fin n) (Fin n) R :=
      (D.rep δ)⁻¹.1 * (D.form⁻¹).1 * ((D.rep (τ δ))⁻¹).1.transpose
    have hAB : A * B = 1 := by
      dsimp only [A, B]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, D.form.inv_mul, one_smul]
    have hBL : B * L = 1 := by
      dsimp only [B, L]
      rw [← D.intertwines_symm δ]
      calc
        ((D.rep (τ δ)).1.transpose * D.form.1 * (D.rep δ).1) *
            ((D.rep δ)⁻¹.1 * (D.form⁻¹).1 * ((D.rep (τ δ))⁻¹).1.transpose) =
          (D.rep (τ δ)).1.transpose *
            (D.form.1 * ((D.rep δ).1 * (D.rep δ)⁻¹.1) * (D.form⁻¹).1) *
            ((D.rep (τ δ))⁻¹).1.transpose := by simp only [Matrix.mul_assoc]
        _ = (D.rep (τ δ)).1.transpose * ((D.rep (τ δ))⁻¹).1.transpose := by
          rw [(D.rep δ).mul_inv, Matrix.mul_one, D.form.mul_inv, Matrix.mul_one]
        _ = 1 := by rw [← Matrix.transpose_mul, (D.rep (τ δ)).inv_mul, Matrix.transpose_one]
    change L = A
    rw [← Matrix.one_mul L, ← hAB, Matrix.mul_assoc, hBL, Matrix.mul_one]
  transpose_form := D.transpose_form_inv

@[scoped simp] theorem dual_rep_apply (D : PolarizedMatrixRep Δ τ R n) (δ : Δ) :
    D.dual.rep δ = contragredientGL n R (D.rep δ) := rfl

@[simp] theorem dual_mult (D : PolarizedMatrixRep Δ τ R n) : D.dual.mult = D.mult⁻¹ := rfl

@[simp] theorem dual_form (D : PolarizedMatrixRep Δ τ R n) : D.dual.form = D.form⁻¹ := rfl

@[simp] theorem dual_sign (D : PolarizedMatrixRep Δ τ R n) : D.dual.sign = D.sign := rfl

/-- Double-contragredient duality `D.dual.dual = D`. -/
@[simp] theorem dual_dual (D : PolarizedMatrixRep Δ τ R n) : D.dual.dual = D :=
  PolarizedMatrixRep.ext (MonoidHom.ext fun δ ↦ contragredientGL_contragredientGL (D.rep δ))
    (inv_inv D.mult) (inv_inv D.form) rfl

/-- Character twist `D.twist ψ` preserving `D.form` and `D.sign`. -/
def twist (D : PolarizedMatrixRep Δ τ R n) (ψ : Δ →* Rˣ) : PolarizedMatrixRep Δ τ R n where
  rep := twistRepHom D.rep ψ
  mult := ψ * ψ.comp τ.toMonoidHom * D.mult
  form := D.form
  sign := D.sign
  intertwines δ := by
    simp only [twistRepHom_apply, MonoidHom.mul_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, Units.val_mul]
    rw [coe_gl_scalar_eq_smul_one, coe_gl_scalar_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, D.intertwines δ, smul_smul, smul_smul, mul_assoc]
  transpose_form := D.transpose_form

@[scoped simp] theorem twist_rep_apply (D : PolarizedMatrixRep Δ τ R n) (ψ : Δ →* Rˣ) (δ : Δ) :
    (D.twist ψ).rep δ = Matrix.GeneralLinearGroup.scalar (Fin n) (ψ δ) * D.rep δ := rfl

@[scoped simp] theorem twist_mult_apply (D : PolarizedMatrixRep Δ τ R n) (ψ : Δ →* Rˣ) (δ : Δ) :
    (D.twist ψ).mult δ = ψ δ * ψ (τ δ) * D.mult δ := rfl

@[simp] theorem twist_form (D : PolarizedMatrixRep Δ τ R n) (ψ : Δ →* Rˣ) :
    (D.twist ψ).form = D.form := rfl

@[simp] theorem twist_sign (D : PolarizedMatrixRep Δ τ R n) (ψ : Δ →* Rˣ) :
    (D.twist ψ).sign = D.sign := rfl

/-- Twisting by the trivial character `1 : Δ →* Rˣ` is the identity. -/
@[simp] theorem twist_one (D : PolarizedMatrixRep Δ τ R n) : D.twist 1 = D :=
  PolarizedMatrixRep.ext (MonoidHom.ext fun _ ↦ by simp) (MonoidHom.ext fun _ ↦ by simp) rfl rfl

/-- Iterated character twists: `(D.twist ψ₁).twist ψ₂ = D.twist (ψ₁ * ψ₂)`. -/
theorem twist_mul (D : PolarizedMatrixRep Δ τ R n) (ψ₁ ψ₂ : Δ →* Rˣ) :
    (D.twist ψ₁).twist ψ₂ = D.twist (ψ₁ * ψ₂) := by
  refine PolarizedMatrixRep.ext (MonoidHom.ext fun δ ↦ ?_) (MonoidHom.ext fun δ ↦ Units.ext ?_)
    rfl rfl
  · simp only [twist_rep_apply, MonoidHom.mul_apply]
    rw [mul_comm (ψ₁ δ) (ψ₂ δ), (Matrix.GeneralLinearGroup.scalar (Fin n)).map_mul, mul_assoc]
  · simp only [twist_mult_apply, MonoidHom.mul_apply, Units.val_mul]
    ring

/-- Contragredient of a character twist: `(D.twist ψ).dual = D.dual.twist ψ⁻¹`. -/
theorem dual_twist (D : PolarizedMatrixRep Δ τ R n) (ψ : Δ →* Rˣ) :
    (D.twist ψ).dual = D.dual.twist ψ⁻¹ := by
  refine PolarizedMatrixRep.ext (MonoidHom.ext fun δ ↦ ?_) (MonoidHom.ext fun δ ↦ Units.ext ?_)
    rfl rfl
  · have hsc :
        contragredientGL n R (Matrix.GeneralLinearGroup.scalar (Fin n) (ψ δ)) =
          Matrix.GeneralLinearGroup.scalar (Fin n) ((ψ δ)⁻¹) := by
      apply Units.ext
      rw [val_contragredientGL, ← map_inv, coe_gl_scalar_eq_smul_one, Matrix.transpose_smul,
        Matrix.transpose_one]
    simp only [dual_rep_apply, twist_rep_apply, MonoidHom.inv_apply]
    rw [(contragredientGL n R).map_mul, hsc]
  · simp only [dual_mult, MonoidHom.inv_apply, twist_mult_apply, mul_inv, Units.val_mul]

/-- Compatibility of Kronecker tensor products with character twists. -/
theorem tensor_twist {n₁ n₂ : ℕ} (D₁ : PolarizedMatrixRep Δ τ R n₁)
    (D₂ : PolarizedMatrixRep Δ τ R n₂) (ψ₁ ψ₂ : Δ →* Rˣ) :
    (D₁.twist ψ₁).tensor (D₂.twist ψ₂) = (D₁.tensor D₂).twist (ψ₁ * ψ₂) := by
  refine PolarizedMatrixRep.ext (MonoidHom.ext fun δ ↦ ?_) (MonoidHom.ext fun δ ↦ Units.ext ?_)
    rfl rfl
  · simp only [tensor_rep_apply, twist_rep_apply, MonoidHom.mul_apply]
    have hp :
        (Matrix.GeneralLinearGroup.scalar (Fin n₁) (ψ₁ δ) * D₁.rep δ,
         Matrix.GeneralLinearGroup.scalar (Fin n₂) (ψ₂ δ) * D₂.rep δ) =
          (Matrix.GeneralLinearGroup.scalar (Fin n₁) (ψ₁ δ),
           Matrix.GeneralLinearGroup.scalar (Fin n₂) (ψ₂ δ)) * (D₁.rep δ, D₂.rep δ) := rfl
    rw [hp, (kroneckerGL n₁ n₂ R).map_mul, kroneckerGL_scalar]
  · simp only [tensor_mult, MonoidHom.mul_apply, twist_mult_apply, Units.val_mul]
    ring

end DualAndTwist

end PolarizedMatrixRep

/-! ### 4. Standard GL₂ Symplectic Form and Explicit Sym² / Λ² Lifts -/

private lemma matrix_fin1_ext {R : Type*} {A B : Matrix (Fin 1) (Fin 1) R}
    (h00 : A 0 0 = B 0 0) : A = B := by
  ext i j
  fin_cases i
  fin_cases j
  exact h00

private lemma matrix_fin2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01]
  · fin_cases j
    exacts [h10, h11]

private lemma matrix_fin3_ext {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01, h02]
  · fin_cases j
    exacts [h10, h11, h12]
  · fin_cases j
    exacts [h20, h21, h22]

/-- Standard `2 × 2` alternating matrix `J₂ = ![![0, 1], ![-1, 0]]`. -/
def stdSymplecticMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Skew-symmetry `(stdSymplecticMatrix R)ᵀ = -stdSymplecticMatrix R`. -/
theorem transpose_stdSymplecticMatrix (R : Type*) [CommRing R] :
    (stdSymplecticMatrix R).transpose = -stdSymplecticMatrix R :=
  matrix_fin2_ext (by simp [stdSymplecticMatrix]) (by simp [stdSymplecticMatrix])
    (by simp [stdSymplecticMatrix]) (by simp [stdSymplecticMatrix])

/-- Determinant of `stdSymplecticMatrix R` is `1`. -/
theorem det_stdSymplecticMatrix (R : Type*) [CommRing R] : (stdSymplecticMatrix R).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [stdSymplecticMatrix]

/-- Fundamental `2 × 2` symplectic identity `Mᵀ * J₂ * M = M.det • J₂`. -/
theorem transpose_mul_stdSymplecticMatrix_mul {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M.transpose * stdSymplecticMatrix R * M = M.det • stdSymplecticMatrix R := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp only [stdSymplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [stdSymplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, Matrix.det_fin_two,
      Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [stdSymplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, Matrix.det_fin_two,
      Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [stdSymplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring

private lemma stdSymplectic_mul_neg {R : Type*} [CommRing R] :
    stdSymplecticMatrix R * -stdSymplecticMatrix R = 1 :=
  matrix_fin2_ext (by simp [stdSymplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [stdSymplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [stdSymplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [stdSymplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two])

/-- Standard `2 × 2` alternating matrix bundled in `GL (Fin 2) R`. -/
def stdSymplecticGL2 (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := stdSymplecticMatrix R
  inv := -stdSymplecticMatrix R
  val_inv := by exact stdSymplectic_mul_neg
  inv_val := by
    rw [neg_mul_comm]
    exact stdSymplectic_mul_neg

@[scoped simp] theorem val_stdSymplecticGL2 (R : Type*) [CommRing R] :
    (stdSymplecticGL2 R).1 = stdSymplecticMatrix R := rfl

/-- Canonical symplectic polarization on `ρ : Δ →* GL (Fin 2) R` with multiplier `det ∘ ρ`. -/
def gl2SymplecticPolarized {Δ : Type*} [Group Δ] {R : Type*} [CommRing R]
    (ρ : Δ →* Matrix.GeneralLinearGroup (Fin 2) R) :
    PolarizedMatrixRep Δ (MulEquiv.refl Δ) R 2 where
  rep := ρ
  mult := Matrix.GeneralLinearGroup.det.comp ρ
  form := stdSymplecticGL2 R
  sign := .symplectic
  intertwines δ := transpose_mul_stdSymplecticMatrix_mul (ρ δ).1
  transpose_form := by
    simp only [val_stdSymplecticGL2, pairingScalar_symplectic, Units.val_neg, Units.val_one,
      neg_one_smul]
    exact transpose_stdSymplecticMatrix R

/-- Four-dimensional `SL₂ ⊗ SL₂ → SO₄` realization. -/
theorem sl2_tensor_sl2_orthogonal_so4 {Δ : Type*} [Group Δ] {R : Type*} [CommRing R]
    (ρ₁ ρ₂ : Δ →* Matrix.GeneralLinearGroup (Fin 2) R)
    (h₁ : ∀ δ : Δ, Matrix.GeneralLinearGroup.det (ρ₁ δ) = 1)
    (h₂ : ∀ δ : Δ, Matrix.GeneralLinearGroup.det (ρ₂ δ) = 1) :
    ((gl2SymplecticPolarized ρ₁).tensor (gl2SymplecticPolarized ρ₂)).sign = .orthogonal ∧
      (∀ δ : Δ, ((gl2SymplecticPolarized ρ₁).tensor (gl2SymplecticPolarized ρ₂)).mult δ = 1) ∧
      (∀ δ : Δ,
        Matrix.GeneralLinearGroup.det
          (((gl2SymplecticPolarized ρ₁).tensor (gl2SymplecticPolarized ρ₂)).rep δ) = 1) ∧
      Matrix.GeneralLinearGroup.det
        ((gl2SymplecticPolarized ρ₁).tensor (gl2SymplecticPolarized ρ₂)).form = 1 := by
  refine ⟨((gl2SymplecticPolarized ρ₁).tensor_sign_symplectic_symplectic
    (gl2SymplecticPolarized ρ₂) rfl rfl).1, fun δ ↦ ?_, fun δ ↦ ?_, ?_⟩
  · simp only [PolarizedMatrixRep.tensor_mult, MonoidHom.mul_apply, gl2SymplecticPolarized,
      MonoidHom.comp_apply, h₁ δ, h₂ δ, mul_one]
  · rw [PolarizedMatrixRep.tensor_rep_apply, det_kroneckerGL]
    simp only [gl2SymplecticPolarized, h₁ δ, h₂ δ, one_pow, mul_one]
  · rw [PolarizedMatrixRep.tensor_form, det_kroneckerGL]
    ext
    simp [gl2SymplecticPolarized, det_stdSymplecticMatrix]

/-- Explicit `3 × 3` symmetric-square matrix `Sym²(M)` in the basis `(e₁², e₁ e₂, e₂²)`. -/
def sym2Matrix {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of
    ![![M 0 0 ^ 2, M 0 0 * M 0 1, M 0 1 ^ 2],
      ![2 * M 0 0 * M 1 0, M 0 0 * M 1 1 + M 0 1 * M 1 0, 2 * M 0 1 * M 1 1],
      ![M 1 0 ^ 2, M 1 0 * M 1 1, M 1 1 ^ 2]]

@[simp] theorem sym2Matrix_one (R : Type*) [CommRing R] :
    sym2Matrix (1 : Matrix (Fin 2) (Fin 2) R) = 1 :=
  matrix_fin3_ext (by simp [sym2Matrix]) (by simp [sym2Matrix]) (by simp [sym2Matrix])
    (by simp [sym2Matrix]) (by simp [sym2Matrix]) (by simp [sym2Matrix])
    (by simp [sym2Matrix]) (by simp [sym2Matrix]) (by simp [sym2Matrix])

/-- Multiplicativity `sym2Matrix (M * N) = sym2Matrix M * sym2Matrix N` over any `CommRing R`. -/
theorem sym2Matrix_mul {R : Type*} [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix (M * N) = sym2Matrix M * sym2Matrix N := by
  refine matrix_fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
    ring

/-- Quadratic homogeneity `sym2Matrix (r • M) = (r ^ 2) • sym2Matrix M`. -/
theorem sym2Matrix_smul {R : Type*} [CommRing R] (r : R) (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix (r • M) = (r ^ 2) • sym2Matrix M := by
  refine matrix_fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Determinant identity `det(Sym²(M)) = (det M)³` over any commutative ring `R`. -/
theorem det_sym2Matrix {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (sym2Matrix M).det = M.det ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [sym2Matrix, Matrix.of_apply, Matrix.cons_val]
  ring

/-- Character identity `tr(Sym²(M)) = (tr M)² - det M` over any commutative ring `R`. -/
theorem trace_sym2Matrix {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (sym2Matrix M).trace = M.trace ^ 2 - M.det := by
  simp only [sym2Matrix, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.isValue, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val]
  ring

/-- Multiplicative monoid homomorphism `Matrix (Fin 2) (Fin 2) R →* Matrix (Fin 3) (Fin 3) R`. -/
def sym2MatrixMonoidHom (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) R →* Matrix (Fin 3) (Fin 3) R :=
  ⟨⟨sym2Matrix, sym2Matrix_one R⟩, sym2Matrix_mul⟩

/-- Explicit `GL₂(R) →* GL₃(R)` symmetric-square group homomorphism. -/
def sym2GL2Hom (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin 3) R :=
  Units.map (sym2MatrixMonoidHom R)

@[scoped simp] theorem val_sym2GL2Hom {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) : (sym2GL2Hom R g).1 = sym2Matrix g.1 := rfl

/-- Determinant compatibility `det (sym2GL2Hom R g) = (det g) ^ 3` in `Rˣ`. -/
theorem det_sym2GL2Hom {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    Matrix.GeneralLinearGroup.det (sym2GL2Hom R g) = Matrix.GeneralLinearGroup.det g ^ 3 := by
  ext
  simp [det_sym2Matrix]

/-- Symmetric pairing matrix `B_{Sym²} = ![![0, 0, 2], ![0, -1, 0], ![2, 0, 0]]`. -/
def sym2FormMatrix (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 0, 2], ![0, -1, 0], ![2, 0, 0]]

/-- Exact symmetry `(sym2FormMatrix R)ᵀ = sym2FormMatrix R`. -/
theorem transpose_sym2FormMatrix (R : Type*) [CommRing R] :
    (sym2FormMatrix R).transpose = sym2FormMatrix R :=
  matrix_fin3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Determinant `(sym2FormMatrix R).det = 4` over any commutative ring `R`. -/
theorem det_sym2FormMatrix (R : Type*) [CommRing R] : (sym2FormMatrix R).det = 4 := by
  rw [Matrix.det_fin_three]
  simp only [sym2FormMatrix, Matrix.of_apply, Matrix.cons_val]
  ring

/-- Universal polynomial intertwining identity
`(sym2Matrix M)ᵀ * sym2FormMatrix R * sym2Matrix M = (M.det ^ 2) • sym2FormMatrix R`. -/
theorem transpose_sym2Matrix_mul_sym2FormMatrix_mul {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    (sym2Matrix M).transpose * sym2FormMatrix R * sym2Matrix M =
      (M.det ^ 2) • sym2FormMatrix R := by
  refine matrix_fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [sym2Matrix, sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val]
    ring
  · simp only [sym2Matrix, sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val]
    ring
  · simp only [sym2Matrix, sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val]
    ring
  · simp only [sym2Matrix, sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val]
    ring
  · simp only [sym2Matrix, sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val]
    ring
  · simp only [sym2Matrix, sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val]
    ring
  · simp only [sym2Matrix, sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val]
    ring
  · simp only [sym2Matrix, sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val]
    ring
  · simp only [sym2Matrix, sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val]
    ring

private lemma sym2Form_mul_inv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    sym2FormMatrix K * Matrix.of ![![0, 0, (2 : K)⁻¹], ![0, -1, 0], ![(2 : K)⁻¹, 0, 0]] = 1 :=
  matrix_fin3_ext
    (by simp [sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, mul_inv_cancel₀ h2])
    (by simp [sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [sym2FormMatrix, Matrix.mul_apply, Fin.sum_univ_three, mul_inv_cancel₀ h2])

/-- Over any field `K` with `(2 : K) ≠ 0`, `sym2FormMatrix K` bundled in `GL (Fin 3) K`. -/
def sym2FormGL (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 3) K where
  val := sym2FormMatrix K
  inv := Matrix.of ![![0, 0, (2 : K)⁻¹], ![0, -1, 0], ![(2 : K)⁻¹, 0, 0]]
  val_inv := by exact sym2Form_mul_inv h2
  inv_val := by
    have htr :
        (Matrix.of ![![0, 0, (2 : K)⁻¹], ![0, -1, 0], ![(2 : K)⁻¹, 0, 0]]).transpose =
          Matrix.of ![![0, 0, (2 : K)⁻¹], ![0, -1, 0], ![(2 : K)⁻¹, 0, 0]] :=
      matrix_fin3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [← htr, ← transpose_sym2FormMatrix K, ← Matrix.transpose_mul, sym2Form_mul_inv h2,
      Matrix.transpose_one]

@[scoped simp] theorem val_sym2FormGL {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (sym2FormGL K h2).1 = sym2FormMatrix K := rfl

/-- Every skew-symmetric `2 × 2` matrix over `K` (`2 ≠ 0`) is a scalar multiple of `J₂`. -/
theorem skewSymmetric_fin2_eq_smul_stdSymplectic {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (B : Matrix (Fin 2) (Fin 2) K) (hB : B.transpose = -B) :
    B = (B 0 1) • stdSymplecticMatrix K := by
  have hdiag : ∀ i : Fin 2, B i i = 0 := fun i ↦ by
    have eii := congrFun (congrFun hB i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at eii
    exact (mul_eq_zero.mp (by linear_combination eii : (2 : K) * B i i = 0)).resolve_left h2
  have h10 : B 1 0 = -B 0 1 := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hB 0) 1
  exact matrix_fin2_ext (by simp [stdSymplecticMatrix, hdiag 0]) (by simp [stdSymplecticMatrix])
    (by simp [stdSymplecticMatrix, h10]) (by simp [stdSymplecticMatrix, hdiag 1])

/-- Cramer--adjugate intertwining relation: `Xᵀ * J₂ * Y = u • J₂` implies `X.det • Y = u • X`. -/
theorem cramer_eq_of_stdSymplectic_intertwine {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 2) (Fin 2) R) (u : R)
    (hXY : X.transpose * stdSymplecticMatrix R * Y = u • stdSymplecticMatrix R) :
    X.det • Y = u • X := by
  have e00 := congrFun (congrFun hXY 0) 0
  have e01 := congrFun (congrFun hXY 0) 1
  have e10 := congrFun (congrFun hXY 1) 0
  have e11 := congrFun (congrFun hXY 1) 1
  simp only [stdSymplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply,
    smul_eq_mul] at e00 e01 e10 e11
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two]
    linear_combination X 0 1 * e00 - X 0 0 * e10
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two]
    linear_combination X 0 1 * e01 - X 0 0 * e11
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two]
    linear_combination X 1 1 * e00 - X 1 0 * e10
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two]
    linear_combination X 1 1 * e01 - X 1 0 * e11

/-- Exterior-square homomorphism `Λ² : GL₂(R) →* GL₁(R)` realized as `scalar (Fin 1) ∘ det`. -/
def ext2GL2Hom (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin 1) R :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp Matrix.GeneralLinearGroup.det

@[scoped simp] theorem val_ext2GL2Hom_00 {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) : (ext2GL2Hom R g).1 0 0 = g.1.det := by
  simp [ext2GL2Hom, Matrix.scalar_apply]

/-- Kronecker character decomposition `tr(g ⊗ g) = tr(Sym² g) + tr(Λ² g)`. -/
theorem trace_kronecker_eq_trace_sym2_add_ext2 {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    (kroneckerGL 2 2 R (g, g)).1.trace =
      (sym2GL2Hom R g).1.trace + (ext2GL2Hom R g).1.trace := by
  rw [val_kroneckerGL, trace_kroneckerMatrix, val_sym2GL2Hom, trace_sym2Matrix]
  have htr1 : (ext2GL2Hom R g).1.trace = g.1.det := by
    simp [Matrix.trace, Matrix.diag, val_ext2GL2Hom_00]
  rw [htr1]
  ring

namespace PolarizedMatrixRep

section Rank2Sym2Ext2

variable {Δ : Type*} [Group Δ] {τ : MulAut Δ} {K : Type*} [Field K]

/-- For any `2`-dimensional symplectic `(Δ, τ)`-polarized representation `D` (`2 ≠ 0`),
`(D.rep (τ δ)).1 = ((D.mult δ : K) / (D.rep δ).1.det) • (D.rep δ).1`. -/
theorem rep_tau_eq_div_det_smul_of_symplectic (D : PolarizedMatrixRep Δ τ K 2)
    (h2 : (2 : K) ≠ 0) (hsign : D.sign = .symplectic) (δ : Δ) :
    (D.rep (τ δ)).1 = ((D.mult δ : K) / (D.rep δ).1.det) • (D.rep δ).1 := by
  have htr : D.form.1.transpose = -D.form.1 := by simpa [hsign] using D.transpose_form
  have hform := skewSymmetric_fin2_eq_smul_stdSymplectic h2 D.form.1 htr
  have hq0 : D.form.1 0 1 ≠ 0 := fun hzero ↦ by
    have hmat0 : D.form.1 = 0 := by rw [hform, hzero, zero_smul]
    exact D.form.det_ne_zero (by rw [hmat0, Matrix.det_zero])
  have hint := D.intertwines δ
  rw [hform, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (D.mult δ : K)] at hint
  have hstd :
      (D.rep δ).1.transpose * stdSymplecticMatrix K * (D.rep (τ δ)).1 =
        (D.mult δ : K) • stdSymplecticMatrix K := by
    have hsc := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ (D.form.1 0 1)⁻¹ • M) hint
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hq0, one_smul, ← mul_assoc,
      inv_mul_cancel₀ hq0, one_mul] at hsc
    exact hsc
  have hcram :=
    cramer_eq_of_stdSymplectic_intertwine (D.rep δ).1 (D.rep (τ δ)).1 (D.mult δ : K) hstd
  have hdiv := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ ((D.rep δ).1.det)⁻¹ • M) hcram
  rw [smul_smul, inv_mul_cancel₀ (D.rep δ).det_ne_zero, one_smul, smul_smul,
    mul_comm ((D.rep δ).1.det)⁻¹, ← div_eq_mul_inv] at hdiv
  exact hdiv

/-- Symmetric-square lift of any `2`-dimensional symplectic `(Δ, τ)`-polarized representation
(`2 ≠ 0`) to a `3`-dimensional **orthogonal** `(Δ, τ)`-polarized representation. -/
def sym2Polarized (D : PolarizedMatrixRep Δ τ K 2)
    (h2 : (2 : K) ≠ 0) (hsign : D.sign = .symplectic) : PolarizedMatrixRep Δ τ K 3 where
  rep := (sym2GL2Hom K).comp D.rep
  mult := D.mult ^ 2
  form := sym2FormGL K h2
  sign := .orthogonal
  intertwines δ := by
    simp only [MonoidHom.comp_apply, val_sym2GL2Hom, val_sym2FormGL, MonoidHom.pow_apply,
      Units.val_pow_eq_pow_val]
    rw [D.rep_tau_eq_div_det_smul_of_symplectic h2 hsign δ, sym2Matrix_smul, Matrix.mul_smul,
      transpose_sym2Matrix_mul_sym2FormMatrix_mul, smul_smul]
    congr 1
    have hdet_ne : (D.rep δ).1.det ≠ 0 := (D.rep δ).det_ne_zero
    field_simp [hdet_ne]
  transpose_form := by
    simp only [val_sym2FormGL, pairingScalar_orthogonal, Units.val_one, one_smul]
    exact transpose_sym2FormMatrix K

@[simp] theorem sym2Polarized_sign (D : PolarizedMatrixRep Δ τ K 2)
    (h2 : (2 : K) ≠ 0) (hsign : D.sign = .symplectic) :
    (D.sym2Polarized h2 hsign).sign = .orthogonal := rfl

@[scoped simp] theorem sym2Polarized_rep_apply (D : PolarizedMatrixRep Δ τ K 2)
    (h2 : (2 : K) ≠ 0) (hsign : D.sign = .symplectic) (δ : Δ) :
    (D.sym2Polarized h2 hsign).rep δ = sym2GL2Hom K (D.rep δ) := rfl

/-- Exterior-square lift of any `2`-dimensional symplectic `(Δ, τ)`-polarized representation
(`2 ≠ 0`) to a `1`-dimensional **orthogonal** `(Δ, τ)`-polarized representation. -/
def ext2Polarized (D : PolarizedMatrixRep Δ τ K 2)
    (h2 : (2 : K) ≠ 0) (hsign : D.sign = .symplectic) : PolarizedMatrixRep Δ τ K 1 where
  rep := (ext2GL2Hom K).comp D.rep
  mult := D.mult ^ 2
  form := 1
  sign := .orthogonal
  intertwines δ := by
    refine matrix_fin1_ext ?_
    have hdet_ne : (D.rep δ).1.det ≠ 0 := (D.rep δ).det_ne_zero
    have hdet_tau :
        (D.rep (τ δ)).1.det = ((D.mult δ : K) / (D.rep δ).1.det) ^ 2 * (D.rep δ).1.det := by
      rw [D.rep_tau_eq_div_det_smul_of_symplectic h2 hsign δ, Matrix.det_smul, Fintype.card_fin]
    simp only [MonoidHom.comp_apply, Matrix.GeneralLinearGroup.coe_one, Matrix.mul_apply,
      Fin.sum_univ_one, Fin.isValue, Matrix.transpose_apply, val_ext2GL2Hom_00,
      MonoidHom.pow_apply, Units.val_pow_eq_pow_val, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hdet_tau]
    field_simp [hdet_ne]
  transpose_form := by simp

@[simp] theorem ext2Polarized_sign (D : PolarizedMatrixRep Δ τ K 2)
    (h2 : (2 : K) ≠ 0) (hsign : D.sign = .symplectic) :
    (D.ext2Polarized h2 hsign).sign = .orthogonal := rfl

end Rank2Sym2Ext2

end PolarizedMatrixRep

/-! ### 5. Concrete 0-Hypothesis Witnesses over ℚ and ℂ and Characteristic-2 Sharpness -/

private lemma signed_diag_mul_self {R : Type*} [CommRing R] (u : ℤˣ) :
    Matrix.of ![![((u : ℤ) : R), 0], ![0, 1]] * Matrix.of ![![((u : ℤ) : R), 0], ![0, 1]] = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact matrix_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  · exact matrix_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Reflection / complex-conjugation model `ℤˣ →* GL (Fin 2) R` sending `u ↦ diag(u, 1)`. -/
def signedDiagGL2 (R : Type*) [CommRing R] : ℤˣ →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun u :=
    { val := Matrix.of ![![((u : ℤ) : R), 0], ![0, 1]]
      inv := Matrix.of ![![((u : ℤ) : R), 0], ![0, 1]]
      val_inv := by exact signed_diag_mul_self u
      inv_val := by exact signed_diag_mul_self u }
  map_one' := Units.ext (by exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp))
  map_mul' u₁ u₂ := Units.ext (by
    exact matrix_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]))

/-- Whenever `(2 : R) ≠ 0`, `signedDiagGL2 R (-1) ≠ 1` in `GL (Fin 2) R`. -/
theorem signedDiagGL2_neg_one_ne_one {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    signedDiagGL2 R (-1) ≠ 1 := by
  intro heq
  have h00 := gl_entry_eq heq 0 0
  simp only [signedDiagGL2, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    Matrix.cons_val, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    Matrix.one_apply_eq] at h00
  apply h2
  linear_combination -h00

/-- Canonical `2`-dimensional **orthogonal** polarized representation of `ℤˣ` over `R`. -/
def signedDiagOrthogonalPolarized (R : Type*) [CommRing R] :
    PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) R 2 where
  rep := signedDiagGL2 R
  mult := 1
  form := 1
  sign := .orthogonal
  intertwines u := by
    have htr : (signedDiagGL2 R u).1.transpose = (signedDiagGL2 R u).1 :=
      matrix_fin2_ext rfl rfl rfl rfl
    simp only [MulEquiv.refl_apply, Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one,
      MonoidHom.one_apply, Units.val_one, one_smul, htr]
    exact signed_diag_mul_self u
  transpose_form := by simp

/-- Concrete `0`-hypothesis `2`-dimensional **orthogonal** polarized representation over `ℚ`. -/
def ratOrthogonalRep : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℚ 2 :=
  signedDiagOrthogonalPolarized ℚ

/-- Concrete `0`-hypothesis `2`-dimensional **symplectic** polarized representation over `ℚ`. -/
def ratSymplecticRep : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℚ 2 :=
  gl2SymplecticPolarized (signedDiagGL2 ℚ)

/-- Concrete `0`-hypothesis `4`-dimensional `orthogonal ⊗ orthogonal` witness over `ℚ`. -/
def ratTensorOrthOrth : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℚ 4 :=
  ratOrthogonalRep.tensor ratOrthogonalRep

/-- Concrete `0`-hypothesis `4`-dimensional `orthogonal ⊗ symplectic` witness over `ℚ`. -/
def ratTensorOrthSymp : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℚ 4 :=
  ratOrthogonalRep.tensor ratSymplecticRep

/-- Concrete `0`-hypothesis `4`-dimensional `symplectic ⊗ orthogonal` witness over `ℚ`. -/
def ratTensorSympOrth : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℚ 4 :=
  ratSymplecticRep.tensor ratOrthogonalRep

/-- Concrete `0`-hypothesis `4`-dimensional `symplectic ⊗ symplectic` witness over `ℚ`. -/
def ratTensorSympSymp : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℚ 4 :=
  ratSymplecticRep.tensor ratSymplecticRep

/-- Concrete `0`-hypothesis `3`-dimensional orthogonal `Sym²` witness over `ℚ`. -/
def ratSym2Witness : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℚ 3 :=
  ratSymplecticRep.sym2Polarized two_ne_zero rfl

/-- Concrete `0`-hypothesis `1`-dimensional orthogonal `Λ²` witness over `ℚ`. -/
def ratExt2Witness : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℚ 1 :=
  ratSymplecticRep.ext2Polarized two_ne_zero rfl

/-- Concrete `0`-hypothesis `2`-dimensional **orthogonal** polarized representation over `ℂ`. -/
noncomputable def complexOrthogonalRep : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℂ 2 :=
  signedDiagOrthogonalPolarized ℂ

/-- Concrete `0`-hypothesis `2`-dimensional **symplectic** polarized representation over `ℂ`. -/
noncomputable def complexSymplecticRep : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℂ 2 :=
  gl2SymplecticPolarized (signedDiagGL2 ℂ)

/-- Concrete `0`-hypothesis `4`-dimensional `orthogonal ⊗ orthogonal` witness over `ℂ`. -/
noncomputable def complexTensorOrthOrth : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℂ 4 :=
  complexOrthogonalRep.tensor complexOrthogonalRep

/-- Concrete `0`-hypothesis `4`-dimensional `orthogonal ⊗ symplectic` witness over `ℂ`. -/
noncomputable def complexTensorOrthSymp : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℂ 4 :=
  complexOrthogonalRep.tensor complexSymplecticRep

/-- Concrete `0`-hypothesis `4`-dimensional `symplectic ⊗ orthogonal` witness over `ℂ`. -/
noncomputable def complexTensorSympOrth : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℂ 4 :=
  complexSymplecticRep.tensor complexOrthogonalRep

/-- Concrete `0`-hypothesis `4`-dimensional `symplectic ⊗ symplectic` witness over `ℂ`. -/
noncomputable def complexTensorSympSymp : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℂ 4 :=
  complexSymplecticRep.tensor complexSymplecticRep

/-- Concrete `0`-hypothesis `3`-dimensional orthogonal `Sym²` witness over `ℂ`. -/
noncomputable def complexSym2Witness : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℂ 3 :=
  complexSymplecticRep.sym2Polarized two_ne_zero rfl

/-- Concrete `0`-hypothesis `1`-dimensional orthogonal `Λ²` witness over `ℂ`. -/
noncomputable def complexExt2Witness : PolarizedMatrixRep ℤˣ (MulEquiv.refl ℤˣ) ℂ 1 :=
  complexSymplecticRep.ext2Polarized two_ne_zero rfl

/-- Exhaustive verification of all four `PolarizedSign × PolarizedSign` tensor sign combinations
and nontriviality over `ℚ`. -/
theorem rat_fourfold_tensor_signs :
    ratTensorOrthOrth.sign = .orthogonal ∧ ratTensorOrthSymp.sign = .symplectic ∧
      ratTensorSympOrth.sign = .symplectic ∧ ratTensorSympSymp.sign = .orthogonal ∧
      ratOrthogonalRep.rep (-1) ≠ 1 ∧ ratSymplecticRep.rep (-1) ≠ 1 :=
  ⟨rfl, rfl, rfl, rfl, signedDiagGL2_neg_one_ne_one two_ne_zero,
    signedDiagGL2_neg_one_ne_one two_ne_zero⟩

/-- Exhaustive verification of all four `PolarizedSign × PolarizedSign` tensor sign combinations
and nontriviality over `ℂ`. -/
theorem complex_fourfold_tensor_signs :
    complexTensorOrthOrth.sign = .orthogonal ∧ complexTensorOrthSymp.sign = .symplectic ∧
      complexTensorSympOrth.sign = .symplectic ∧ complexTensorSympSymp.sign = .orthogonal ∧
      complexOrthogonalRep.rep (-1) ≠ 1 ∧ complexSymplecticRep.rep (-1) ≠ 1 :=
  ⟨rfl, rfl, rfl, rfl, signedDiagGL2_neg_one_ne_one two_ne_zero,
    signedDiagGL2_neg_one_ne_one two_ne_zero⟩

/-- Concrete verification that `ratSym2Witness` is a nontrivial `3`-dimensional orthogonal
representation over `ℚ`. -/
theorem ratSym2Witness_orthogonal_and_nontrivial :
    ratSym2Witness.sign = .orthogonal ∧ chtMultiplierSign ratSym2Witness.sign ℚ = -1 ∧
      ratSym2Witness.rep (-1) ≠ 1 ∧ ratExt2Witness.sign = .orthogonal := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro heq
  have h11 := gl_entry_eq heq 1 1
  simp only [ratSym2Witness, PolarizedMatrixRep.sym2Polarized_rep_apply, val_sym2GL2Hom,
    sym2Matrix, ratSymplecticRep, gl2SymplecticPolarized, signedDiagGL2, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, Matrix.one_apply_eq] at h11
  norm_num at h11

/-- Concrete verification that `complexSym2Witness` is a nontrivial `3`-dimensional orthogonal
representation over `ℂ`. -/
theorem complexSym2Witness_orthogonal_and_nontrivial :
    complexSym2Witness.sign = .orthogonal ∧ chtMultiplierSign complexSym2Witness.sign ℂ = -1 ∧
      complexSym2Witness.rep (-1) ≠ 1 ∧ complexExt2Witness.sign = .orthogonal := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro heq
  have h11 := gl_entry_eq heq 1 1
  simp only [complexSym2Witness, PolarizedMatrixRep.sym2Polarized_rep_apply, val_sym2GL2Hom,
    sym2Matrix, complexSymplecticRep, gl2SymplecticPolarized, signedDiagGL2, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, Matrix.one_apply_eq] at h11
  norm_num at h11

/-- Explicit rational sharpness witness showing `chtMultiplierSign` fails naive multiplicativity
at `(symplectic, symplectic)`: `(1 : ℚ) * 1 = 1 ≠ -1`. -/
theorem chtMultiplierSign_rat_not_multiplicative :
    (chtMultiplierSign .symplectic ℚ : ℚ) * (chtMultiplierSign .symplectic ℚ : ℚ) = 1 ∧
      (chtMultiplierSign (.symplectic * .symplectic) ℚ : ℚ) = -1 ∧
      (1 : ℚ) * 1 ≠ -1 := by
  refine ⟨by simp, ?_, by norm_num⟩
  rw [PolarizedSign.symplectic_mul_symplectic]
  simp

/-- Characteristic-`2` degeneration of `sym2FormMatrix`: `(2 : R) = 0` implies `det = 0`. -/
theorem det_sym2FormMatrix_eq_zero_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    (sym2FormMatrix R).det = 0 := by
  rw [det_sym2FormMatrix]
  linear_combination 2 * h2

/-- Over `ZMod 2`, `(sym2FormMatrix (ZMod 2)).det = 0`. -/
theorem det_sym2FormMatrix_zmod2 : (sym2FormMatrix (ZMod 2)).det = 0 :=
  det_sym2FormMatrix_eq_zero_of_two_eq_zero (by decide)

/-- Sharpness of `(2 : K) ≠ 0` in `sym2FormGL` and `sym2Polarized`: over `ZMod 2`,
`sym2FormMatrix (ZMod 2)` has non-unit determinant. -/
theorem not_isUnit_det_sym2FormMatrix_zmod2 : ¬ IsUnit (sym2FormMatrix (ZMod 2)).det := by
  rw [det_sym2FormMatrix_zmod2]
  exact not_isUnit_zero

/-- Sharpness of `(2 : R) ≠ 0` in `pairingScalarHom_injective`: over `ZMod 2`, the symplectic
and orthogonal pairing scalars coincide. -/
theorem pairingScalar_zmod2_collapse :
    pairingScalar .symplectic (ZMod 2) = pairingScalar .orthogonal (ZMod 2) :=
  pairingScalar_eq_of_two_eq_zero (by decide)

end GaloisRepresentations.BellaicheSignDichotomy.SignTensorTwist
