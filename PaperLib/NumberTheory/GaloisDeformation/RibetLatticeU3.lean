module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ribet–Urban Lattice Rescaling and Non-Split Extensions for Polarized `U(3)` Representations
Formalizes Ribet's lattice-rescaling method (Ribet 1976, Prop. 2.1) for polarized `U(3)`
representations following Urban (1999, Thm. 1.1) and Bellaïche (2004).
-/
@[expose] public section
namespace NumberTheory.GaloisDeformation.RibetLatticeU3
private theorem vec2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
private theorem vec3_ext {α : Type*} {u v : Fin 3 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
private theorem mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ => h00 | ⟨0, _⟩, ⟨1, _⟩ => h01
    | ⟨1, _⟩, ⟨0, _⟩ => h10 | ⟨1, _⟩, ⟨1, _⟩ => h11
private theorem mat3_ext {α : Type*} {M N : Matrix (Fin 3) (Fin 3) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N :=
  Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ => h00 | ⟨0, _⟩, ⟨1, _⟩ => h01 | ⟨0, _⟩, ⟨2, _⟩ => h02
    | ⟨1, _⟩, ⟨0, _⟩ => h10 | ⟨1, _⟩, ⟨1, _⟩ => h11 | ⟨1, _⟩, ⟨2, _⟩ => h12
    | ⟨2, _⟩, ⟨0, _⟩ => h20 | ⟨2, _⟩, ⟨1, _⟩ => h21 | ⟨2, _⟩, ⟨2, _⟩ => h22
/-! ### 1. `(2 + 1)`-Block Matrix Algebra, Parabolic Subalgebra, and GMA Trace Pairing -/
section PureBlocks
variable {α : Type*}
/-- Top-left `2 × 2` block of a `3 × 3` matrix along `Fin.castSucc : Fin 2 → Fin 3`. -/
def topLeftBlock (M : Matrix (Fin 3) (Fin 3) α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ M i.castSucc j.castSucc
/-- Upper-right `2 × 1` column vector `(M 0 2, M 1 2)` of a `3 × 3` matrix. -/
def upperRightVec (M : Matrix (Fin 3) (Fin 3) α) : Fin 2 → α := fun i ↦ M i.castSucc 2
/-- Lower-left `1 × 2` row vector `(M 2 0, M 2 1)` of a `3 × 3` matrix. -/
def lowerLeftRow (M : Matrix (Fin 3) (Fin 3) α) : Fin 2 → α := fun j ↦ M 2 j.castSucc
/-- Bottom-right `(2, 2)` scalar entry of a `3 × 3` matrix. -/
def bottomRightScalar (M : Matrix (Fin 3) (Fin 3) α) : α := M 2 2
/-- Reassembles a `3 × 3` matrix from `A`, upper-right `u`, lower-left `v`, and scalar `d`. -/
def fromBlock21 (A : Matrix (Fin 2) (Fin 2) α) (u v : Fin 2 → α) (d : α) :
    Matrix (Fin 3) (Fin 3) α :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => A 0 0 | ⟨0, _⟩, ⟨1, _⟩ => A 0 1 | ⟨0, _⟩, ⟨2, _⟩ => u 0
    | ⟨1, _⟩, ⟨0, _⟩ => A 1 0 | ⟨1, _⟩, ⟨1, _⟩ => A 1 1 | ⟨1, _⟩, ⟨2, _⟩ => u 1
    | ⟨2, _⟩, ⟨0, _⟩ => v 0 | ⟨2, _⟩, ⟨1, _⟩ => v 1 | ⟨2, _⟩, ⟨2, _⟩ => d
/-- Reassembles a `3`-vector from a `2`-vector `u` and final coordinate `z`. -/
def fromCol21 (u : Fin 2 → α) (z : α) : Fin 3 → α := fun i ↦
  match i with | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => z
/-- Evaluating `fromCol21 u z` on the first two coordinates recovers `u`. -/
@[scoped simp] theorem fromCol21_castSucc (u : Fin 2 → α) (z : α) (i : Fin 2) :
    fromCol21 u z i.castSucc = u i := match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
/-- Evaluating `fromCol21 u z` at coordinate `2` yields `z`. -/
@[scoped simp] theorem fromCol21_two (u : Fin 2 → α) (z : α) : fromCol21 u z 2 = z := rfl
/-- Extracting `topLeftBlock` from `fromBlock21 A u v d` recovers `A`. -/
@[scoped simp] theorem topLeftBlock_fromBlock21 (A : Matrix (Fin 2) (Fin 2) α) (u v : Fin 2 → α)
    (d : α) : topLeftBlock (fromBlock21 A u v d) = A := mat2_ext rfl rfl rfl rfl
/-- Extracting `upperRightVec` from `fromBlock21 A u v d` recovers `u`. -/
@[scoped simp] theorem upperRightVec_fromBlock21 (A : Matrix (Fin 2) (Fin 2) α) (u v : Fin 2 → α)
    (d : α) : upperRightVec (fromBlock21 A u v d) = u := vec2_ext rfl rfl
/-- Extracting `lowerLeftRow` from `fromBlock21 A u v d` recovers `v`. -/
@[scoped simp] theorem lowerLeftRow_fromBlock21 (A : Matrix (Fin 2) (Fin 2) α) (u v : Fin 2 → α)
    (d : α) : lowerLeftRow (fromBlock21 A u v d) = v := vec2_ext rfl rfl
/-- Extracting `bottomRightScalar` from `fromBlock21 A u v d` recovers `d`. -/
@[scoped simp] theorem bottomRightScalar_fromBlock21 (A : Matrix (Fin 2) (Fin 2) α)
    (u v : Fin 2 → α) (d : α) : bottomRightScalar (fromBlock21 A u v d) = d := rfl
/-- Canonical `(2 + 1)`-block eta reassembly of any `3 × 3` matrix. -/
@[scoped simp] theorem fromBlock21_eta (M : Matrix (Fin 3) (Fin 3) α) :
    fromBlock21 (topLeftBlock M) (upperRightVec M) (lowerLeftRow M) (bottomRightScalar M) = M :=
  mat3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
end PureBlocks

private theorem map_fromBlock21 {R S : Type*} [CommRing R] [CommRing S] (π : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) (u v : Fin 2 → R) (d : R) : (fromBlock21 A u v d).map π =
      fromBlock21 (A.map π) (fun i ↦ π (u i)) (fun j ↦ π (v j)) (π d) :=
  mat3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem mat3_mul_val {R : Type*} [CommRing R] (M N : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 3) : (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

section BlockAlgebra
variable {R : Type*} [CommRing R]
/-- Block decomposition of the identity `3 × 3` matrix. -/
theorem fromBlock21_one :
    fromBlock21 (1 : Matrix (Fin 2) (Fin 2) R) 0 0 1 = (1 : Matrix (Fin 3) (Fin 3) R) :=
  mat3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
/-- Adapted `(2, 1)` off-diagonal bilinear pairing `u 0 * v 0 + u 1 * v 1`. -/
def offDiagPairing (u v : Fin 2 → R) : R := u 0 * v 0 + u 1 * v 1
/-- Rank-one `2 × 2` outer-product matrix `(i, j) ↦ u i * v j` of a column `u` and row `v`. -/
def rankOneOuter (u v : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ u i * v j
/-- The matrix trace of `rankOneOuter u v` equals `offDiagPairing u v`. -/
theorem trace_rankOneOuter (u v : Fin 2 → R) : (rankOneOuter u v).trace = offDiagPairing u v := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, rankOneOuter, Matrix.of_apply,
    offDiagPairing]
/-- Full `(2 + 1)`-block matrix multiplication law via `rankOneOuter` and `offDiagPairing`. -/
theorem fromBlock21_mul (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (u₁ u₂ v₁ v₂ : Fin 2 → R)
    (d₁ d₂ : R) : fromBlock21 A₁ u₁ v₁ d₁ * fromBlock21 A₂ u₂ v₂ d₂ =
      fromBlock21 (A₁ * A₂ + rankOneOuter u₁ v₂) (A₁.mulVec u₂ + d₂ • u₁)
        (A₂.vecMul v₁ + d₁ • v₂) (offDiagPairing v₁ u₂ + d₁ * d₂) :=
  mat3_ext
    (by
      rw [mat3_mul_val]
      simp [fromBlock21, rankOneOuter, Matrix.mul_apply, Fin.sum_univ_two])
    (by
      rw [mat3_mul_val]
      simp [fromBlock21, rankOneOuter, Matrix.mul_apply, Fin.sum_univ_two])
    (by
      rw [mat3_mul_val]
      simp [fromBlock21, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring)
    (by
      rw [mat3_mul_val]
      simp [fromBlock21, rankOneOuter, Matrix.mul_apply, Fin.sum_univ_two])
    (by
      rw [mat3_mul_val]
      simp [fromBlock21, rankOneOuter, Matrix.mul_apply, Fin.sum_univ_two])
    (by
      rw [mat3_mul_val]
      simp [fromBlock21, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring)
    (by simp [mat3_mul_val, Fin.sum_univ_two, fromBlock21, Matrix.vecMul, dotProduct])
    (by simp [mat3_mul_val, Fin.sum_univ_two, fromBlock21, Matrix.vecMul, dotProduct])
    (by simp [mat3_mul_val, fromBlock21, offDiagPairing])
/-- Action of `fromBlock21 A u v d` on a `(2 + 1)` column vector `fromCol21 x z`. -/
theorem fromBlock21_mulVec_fromCol21 (A : Matrix (Fin 2) (Fin 2) R) (u v x : Fin 2 → R)
    (d z : R) : (fromBlock21 A u v d).mulVec (fromCol21 x z) =
      fromCol21 (A.mulVec x + z • u) (offDiagPairing v x + d * z) := by
  refine vec3_ext ?_ ?_ (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, fromBlock21,
    fromCol21, offDiagPairing])
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, fromBlock21, fromCol21]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, fromBlock21, fromCol21]
    ring
private theorem trace_fromBlock21 (A : Matrix (Fin 2) (Fin 2) R) (u v : Fin 2 → R) (d : R) :
    (fromBlock21 A u v d).trace = A.trace + d := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two, fromBlock21]
/-- GMA trace pairing: `(fromBlock21 0 u 0 0 * M).trace = offDiagPairing u (lowerLeftRow M)`. -/
theorem trace_upperRight_mul_eq_pairing (u : Fin 2 → R) (M : Matrix (Fin 3) (Fin 3) R) :
    (fromBlock21 0 u 0 0 * M).trace = offDiagPairing u (lowerLeftRow M) := by
  conv_lhs => rw [← fromBlock21_eta M]
  rw [fromBlock21_mul, trace_fromBlock21]
  simp [trace_rankOneOuter, offDiagPairing]
/-- Constructs a `(2, 1)` block-upper-triangular `3 × 3` matrix with vanishing lower-left row. -/
def upperBlock21 (A : Matrix (Fin 2) (Fin 2) R) (u : Fin 2 → R) (d : R) :
    Matrix (Fin 3) (Fin 3) R := fromBlock21 A u 0 d
/-- Constructs a `(2, 1)` block-lower-triangular `3 × 3` matrix with vanishing upper-right col. -/
def lowerBlock21 (A : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) (d : R) :
    Matrix (Fin 3) (Fin 3) R := fromBlock21 A 0 v d
/-- Multiplication law in the `(2, 1)` block-upper-triangular parabolic subalgebra. -/
theorem upperBlock21_mul (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (u₁ u₂ : Fin 2 → R) (d₁ d₂ : R) :
    upperBlock21 A₁ u₁ d₁ * upperBlock21 A₂ u₂ d₂ =
      upperBlock21 (A₁ * A₂) (A₁.mulVec u₂ + d₂ • u₁) (d₁ * d₂) := by
  simp only [upperBlock21, fromBlock21_mul]
  rw [(mat2_ext (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _) :
    rankOneOuter u₁ (0 : Fin 2 → R) = 0), add_zero,
    (by simp : A₂.vecMul 0 + d₁ • (0 : Fin 2 → R) = 0),
    (by simp [offDiagPairing] : offDiagPairing (0 : Fin 2 → R) u₂ = 0), zero_add]
/-- Multiplication law in the `(2, 1)` block-lower-triangular opposite parabolic subalgebra. -/
theorem lowerBlock21_mul (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (v₁ v₂ : Fin 2 → R) (d₁ d₂ : R) :
    lowerBlock21 A₁ v₁ d₁ * lowerBlock21 A₂ v₂ d₂ =
      lowerBlock21 (A₁ * A₂) (A₂.vecMul v₁ + d₁ • v₂) (d₁ * d₂) := by
  simp only [lowerBlock21, fromBlock21_mul]
  rw [(mat2_ext (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _) :
    rankOneOuter (0 : Fin 2 → R) v₂ = 0), add_zero,
    (by simp : A₁.mulVec 0 + d₂ • (0 : Fin 2 → R) = 0),
    (by simp [offDiagPairing] : offDiagPairing v₁ (0 : Fin 2 → R) = 0), zero_add]
/-- Determinant factorization `det (upperBlock21 A u d) = det A * d`. -/
theorem det_upperBlock21 (A : Matrix (Fin 2) (Fin 2) R) (u : Fin 2 → R) (d : R) :
    (upperBlock21 A u d).det = A.det * d := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [upperBlock21, fromBlock21, Matrix.of_apply, Pi.zero_apply]
  ring
/-- Predicate characterizing `(2, 1)` block-upper-triangular matrices in `M_3(R)`. -/
def IsUpperBlock21 (M : Matrix (Fin 3) (Fin 3) R) : Prop := lowerLeftRow M = 0
/-- Determinant factorization for any matrix satisfying `IsUpperBlock21`. -/
theorem det_of_isUpperBlock21 {M : Matrix (Fin 3) (Fin 3) R} (hM : IsUpperBlock21 M) :
    M.det = (topLeftBlock M).det * bottomRightScalar M := by
  have heq : M = upperBlock21 (topLeftBlock M) (upperRightVec M) (bottomRightScalar M) := by
    rw [upperBlock21, ← hM, fromBlock21_eta]
  conv_lhs => rw [heq]
  exact det_upperBlock21 (topLeftBlock M) (upperRightVec M) (bottomRightScalar M)
end BlockAlgebra
/-- The `(2, 1)` upper-triangular parabolic `R`-subalgebra of `Matrix (Fin 3) (Fin 3) R`. -/
def parabolicUpper21 (R : Type*) [CommRing R] : Subalgebra R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | IsUpperBlock21 M}
  mul_mem' {M N} hM hN := by
    change IsUpperBlock21 (M * N)
    rw [show M = upperBlock21 (topLeftBlock M) (upperRightVec M) (bottomRightScalar M) by
        rw [upperBlock21, ← hM, fromBlock21_eta],
      show N = upperBlock21 (topLeftBlock N) (upperRightVec N) (bottomRightScalar N) by
        rw [upperBlock21, ← hN, fromBlock21_eta], upperBlock21_mul]
    exact lowerLeftRow_fromBlock21 _ _ 0 _
  one_mem' := (congrArg lowerLeftRow fromBlock21_one.symm).trans (lowerLeftRow_fromBlock21 1 0 0 1)
  add_mem' {M N} hM hN := funext fun j ↦ by
    simpa only [lowerLeftRow, Matrix.add_apply, Pi.zero_apply, add_zero] using
      congrArg₂ (· + ·) (congrFun hM j) (congrFun hN j)
  zero_mem' := funext fun _ ↦ rfl
  algebraMap_mem' r := funext fun
    | ⟨0, _⟩ => by simp [lowerLeftRow, Algebra.algebraMap_eq_smul_one]
    | ⟨1, _⟩ => by simp [lowerLeftRow, Algebra.algebraMap_eq_smul_one]
section ParabolicUnipotent
variable {R : Type*} [CommRing R]
/-- Membership in `parabolicUpper21 R` is equivalent to `IsUpperBlock21`. -/
@[scoped simp] theorem mem_parabolicUpper21_iff {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ parabolicUpper21 R ↔ IsUpperBlock21 M := Iff.rfl
/-- Every `upperBlock21 A u d` belongs to `parabolicUpper21 R` and satisfies `IsUpperBlock21`. -/
theorem upperBlock21_mem_parabolicUpper21 (A : Matrix (Fin 2) (Fin 2) R) (u : Fin 2 → R)
    (d : R) : upperBlock21 A u d ∈ parabolicUpper21 R ∧ IsUpperBlock21 (upperBlock21 A u d) :=
  ⟨lowerLeftRow_fromBlock21 A u 0 d, lowerLeftRow_fromBlock21 A u 0 d⟩
/-- Upper `(2, 1)` unipotent gauge matrix `[[I₂, w], [0, 1]]` in `GL_3(R)`. -/
def unipotentUpper21 (w : Fin 2 → R) : Matrix.GeneralLinearGroup (Fin 3) R where
  val := upperBlock21 1 w 1
  inv := upperBlock21 1 (-w) 1
  val_inv := by
    rw [upperBlock21_mul]
    simp [upperBlock21, fromBlock21_one]
  inv_val := by
    rw [upperBlock21_mul]
    simp [upperBlock21, fromBlock21_one]
/-- Conjugating `upperBlock21 A u d` by `unipotentUpper21 w` shifts `u` by `A w - d • w`. -/
theorem conj_unipotentUpper21_upperBlock21 (w : Fin 2 → R) (A : Matrix (Fin 2) (Fin 2) R)
    (u : Fin 2 → R) (d : R) :
    (unipotentUpper21 w)⁻¹.1 * upperBlock21 A u d * (unipotentUpper21 w).1 =
      upperBlock21 A (u + (A.mulVec w - d • w)) d := by
  change upperBlock21 1 (-w) 1 * upperBlock21 A u d * upperBlock21 1 w 1 = _
  rw [upperBlock21_mul, upperBlock21_mul]
  simp only [one_mul, mul_one, Matrix.one_mulVec, one_smul]
  refine congrArg (fun x ↦ upperBlock21 A x d) (funext fun i ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, smul_eq_mul]
  ring
/-- Conjugating any `3 × 3` matrix by `unipotentUpper21 w` preserves `lowerLeftRow` unchanged. -/
theorem lowerLeftRow_conj_unipotentUpper21 (w : Fin 2 → R) (M : Matrix (Fin 3) (Fin 3) R) :
    lowerLeftRow ((unipotentUpper21 w)⁻¹.1 * M * (unipotentUpper21 w).1) = lowerLeftRow M := by
  change lowerLeftRow (upperBlock21 1 (-w) 1 * M * upperBlock21 1 w 1) = lowerLeftRow M
  conv_lhs => rw [← fromBlock21_eta M]
  rw [upperBlock21, upperBlock21, fromBlock21_mul, fromBlock21_mul, lowerLeftRow_fromBlock21]
  simp [Matrix.vecMul_one]
end ParabolicUnipotent
/-! ### 2. Polarized Conjugate-Self-Dual `U(3)` Symmetry and Contragredient Reciprocity -/
/-- Adapted `(2 + 1)`-block polarization Gram pair `(σ, J₂, δ₁)` over a commutative ring `R`. -/
structure PolarizedGram21 (R : Type*) [CommRing R] where
  /-- Ring endomorphism (involution) `σ : R →+* R`. -/
  conjMap : R →+* R
  /-- Invertible `2 × 2` Gram block `J₂ ∈ GL_2(R)`. -/
  gramTwo : Matrix.GeneralLinearGroup (Fin 2) R
  /-- Invertible bottom-right Gram scalar `δ₁ ∈ Rˣ`. -/
  gramOne : Rˣ
section PolarizedUnitary
variable {R G : Type*} [CommRing R] [Group G]
/-- Extensionality for `PolarizedGram21 R`. -/
@[scoped ext] theorem polarizedGram21_ext {Φ₁ Φ₂ : PolarizedGram21 R}
    (hσ : Φ₁.conjMap = Φ₂.conjMap) (hJ₂ : Φ₁.gramTwo = Φ₂.gramTwo)
    (hδ₁ : Φ₁.gramOne = Φ₂.gramOne) : Φ₁ = Φ₂ :=
  match Φ₁, Φ₂, hσ, hJ₂, hδ₁ with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Predicate asserting that a ring endomorphism `σ : R →+* R` is an involution (`σ (σ x) = x`). -/
def IsRingInvolution (σ : R →+* R) : Prop := ∀ x : R, σ (σ x) = x
/-- The identity ring endomorphism on `R` is an involution. -/
theorem isRingInvolution_id : IsRingInvolution (RingHom.id R) := fun _ ↦ rfl
/-- Applies `σ` entrywise and transposes a square matrix: `M ↦ (M.map σ)ᵀ`. -/
def conjTransposeMap {n : Type*} (σ : R →+* R) (M : Matrix n n R) : Matrix n n R :=
  (M.map σ).transpose
private theorem conjTransposeMap_one {n : Type*} [DecidableEq n] (σ : R →+* R) :
    conjTransposeMap σ (1 : Matrix n n R) = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [conjTransposeMap]
  · simp [conjTransposeMap, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
private theorem conjTransposeMap_mul {n : Type*} [Fintype n] (σ : R →+* R) (M N : Matrix n n R) :
    conjTransposeMap σ (M * N) = conjTransposeMap σ N * conjTransposeMap σ M := by
  ext i j
  simp only [conjTransposeMap, Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply, map_sum,
    map_mul, mul_comm]
/-- `conjTransposeMap σ` on `fromBlock21` swaps `upperRightVec` and `lowerLeftRow`. -/
theorem conjTransposeMap_fromBlock21 (σ : R →+* R) (A : Matrix (Fin 2) (Fin 2) R)
    (u v : Fin 2 → R) (d : R) : conjTransposeMap σ (fromBlock21 A u v d) =
      fromBlock21 (conjTransposeMap σ A) (fun i ↦ σ (v i)) (fun j ↦ σ (u j)) (σ d) :=
  mat3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
/-- The `σ`-contragredient group endomorphism `g ↦ conjTransposeMap σ (g⁻¹)` on `GL_n(R)`. -/
def conjContragredientGL {n : Type*} [Fintype n] [DecidableEq n] (σ : R →+* R) :
    Matrix.GeneralLinearGroup n R →* Matrix.GeneralLinearGroup n R where
  toFun g := { val := conjTransposeMap σ (g⁻¹).1, inv := conjTransposeMap σ g.1
               val_inv := by rw [← conjTransposeMap_mul, Units.mul_inv, conjTransposeMap_one]
               inv_val := by rw [← conjTransposeMap_mul, Units.inv_mul, conjTransposeMap_one] }
  map_one' := Units.ext <| by
    change conjTransposeMap σ (1 : Matrix.GeneralLinearGroup n R)⁻¹.1 = 1
    rw [inv_one, Units.val_one, conjTransposeMap_one]
  map_mul' g h := Units.ext <| by
    change conjTransposeMap σ (g * h)⁻¹.1 = conjTransposeMap σ (g⁻¹).1 * conjTransposeMap σ (h⁻¹).1
    rw [mul_inv_rev, Units.val_mul, conjTransposeMap_mul]
/-- The `σ`-contragredient representation `g ↦ (ρ g⁻¹)^{σ, ᵀ}` of a `G`-representation `ρ`. -/
def conjContragredientRep {n : Type*} [Fintype n] [DecidableEq n] (σ : R →+* R)
    (ρ : G →* Matrix.GeneralLinearGroup n R) : G →* Matrix.GeneralLinearGroup n R :=
  (conjContragredientGL σ).comp ρ
/-- Underlying matrix of `conjContragredientRep σ ρ g` equals `conjTransposeMap σ (ρ g⁻¹)`. -/
@[scoped simp] theorem coe_conjContragredientRep {n : Type*} [Fintype n] [DecidableEq n]
    (σ : R →+* R) (ρ : G →* Matrix.GeneralLinearGroup n R) (g : G) :
    (conjContragredientRep σ ρ g).1 = conjTransposeMap σ (ρ g⁻¹).1 := by
  simp only [conjContragredientRep, MonoidHom.comp_apply, conjContragredientGL, MonoidHom.coe_mk,
    OneHom.coe_mk, map_inv]
/-- Assembles the block-diagonal `3 × 3` Gram unit `diag(J₂, δ₁) ∈ GL_3(R)` from `Φ`. -/
def toGL3Gram (Φ : PolarizedGram21 R) : Matrix.GeneralLinearGroup (Fin 3) R where
  val := upperBlock21 Φ.gramTwo.1 0 Φ.gramOne.1
  inv := upperBlock21 (Φ.gramTwo⁻¹).1 0 (Φ.gramOne⁻¹).1
  val_inv := by
    rw [upperBlock21_mul, Units.mul_inv, Units.mul_inv]
    simp [upperBlock21, fromBlock21_one]
  inv_val := by
    rw [upperBlock21_mul, Units.inv_mul, Units.inv_mul]
    simp [upperBlock21, fromBlock21_one]
/-- Predicate that `g ∈ GL_3(R)` preserves the `(σ, J)`-polarization: `g * J * g^{σ,ᵀ} = J`. -/
def IsPolarizedUnitary3 (σ : R →+* R) (J g : Matrix.GeneralLinearGroup (Fin 3) R) : Prop :=
  g.1 * J.1 * conjTransposeMap σ g.1 = J.1
/-- `IsPolarizedUnitary3 σ J g` holds iff `J` intertwines `conjContragredientGL σ g` with `g`. -/
theorem isPolarizedUnitary3_iff_intertwine (σ : R →+* R)
    (J g : Matrix.GeneralLinearGroup (Fin 3) R) :
    IsPolarizedUnitary3 σ J g ↔ J.1 * (conjContragredientGL σ g).1 = g.1 * J.1 := by
  refine ⟨fun hg ↦ ?_, fun hint ↦ ?_⟩
  · calc J.1 * (conjContragredientGL σ g).1
        = g.1 * J.1 * (conjTransposeMap σ g.1 * conjTransposeMap σ (g⁻¹).1) := by
          change J.1 * conjTransposeMap σ (g⁻¹).1 = _
          rw [← mul_assoc, hg]
      _ = g.1 * J.1 := by rw [← conjTransposeMap_mul, Units.inv_mul, conjTransposeMap_one, mul_one]
  · unfold IsPolarizedUnitary3
    rw [← hint]
    change J.1 * conjTransposeMap σ (g⁻¹).1 * conjTransposeMap σ g.1 = J.1
    rw [mul_assoc, ← conjTransposeMap_mul, Units.mul_inv, conjTransposeMap_one, mul_one]
/-- The polarized unitary subgroup `U(J, σ) ≤ GL_3(R)`. -/
def polarizedUnitarySubgroup (σ : R →+* R) (J : Matrix.GeneralLinearGroup (Fin 3) R) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) R) where
  carrier := {g | IsPolarizedUnitary3 σ J g}
  mul_mem' {g h} hg hh := by
    change (g * h).1 * J.1 * conjTransposeMap σ (g * h).1 = J.1
    unfold IsPolarizedUnitary3 at hg hh
    rw [Units.val_mul, conjTransposeMap_mul,
      show g.1 * h.1 * J.1 * (conjTransposeMap σ h.1 * conjTransposeMap σ g.1) =
        g.1 * (h.1 * J.1 * conjTransposeMap σ h.1) * conjTransposeMap σ g.1 by simp [mul_assoc],
      hh, hg]
  one_mem' := by
    change (1 : Matrix.GeneralLinearGroup (Fin 3) R).1 * J.1 * conjTransposeMap σ 1 = J.1
    rw [Units.val_one, one_mul, conjTransposeMap_one, mul_one]
  inv_mem' {g} hg := (isPolarizedUnitary3_iff_intertwine σ J g⁻¹).mpr <| by
    have hg' := (isPolarizedUnitary3_iff_intertwine σ J g).mp hg
    rw [← Units.inv_mul_cancel_left g (J.1 * (conjContragredientGL σ g⁻¹).1), ← mul_assoc g.1,
      ← hg', mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
/-- Membership in `polarizedUnitarySubgroup σ J` unfolds to `IsPolarizedUnitary3 σ J`. -/
@[scoped simp] theorem mem_polarizedUnitarySubgroup_iff {σ : R →+* R}
    {J g : Matrix.GeneralLinearGroup (Fin 3) R} :
    g ∈ polarizedUnitarySubgroup σ J ↔ IsPolarizedUnitary3 σ J g := Iff.rfl
/-- **Polarized Off-Diagonal Block Reciprocity**: `δ₁ • upperRightVec (g⁻¹) = J₂ (σ ∘ ℓ(g))`. -/
theorem polarized_offDiag_reciprocity (Φ : PolarizedGram21 R)
    {g : Matrix.GeneralLinearGroup (Fin 3) R}
    (hg : g ∈ polarizedUnitarySubgroup Φ.conjMap (toGL3Gram Φ)) :
    Φ.gramOne.1 • upperRightVec (g⁻¹).1 =
      Φ.gramTwo.1.mulVec (fun j ↦ Φ.conjMap (lowerLeftRow g.1 j)) := by
  have hint := (isPolarizedUnitary3_iff_intertwine Φ.conjMap (toGL3Gram Φ) g⁻¹).mp
    (Subgroup.inv_mem _ hg)
  rw [show (conjContragredientGL Φ.conjMap g⁻¹).1 = conjTransposeMap Φ.conjMap g.1 by
    change conjTransposeMap Φ.conjMap (g⁻¹⁻¹).1 = _
    rw [inv_inv]] at hint
  change upperBlock21 Φ.gramTwo.1 0 Φ.gramOne.1 * conjTransposeMap Φ.conjMap g.1 =
    (g⁻¹).1 * upperBlock21 Φ.gramTwo.1 0 Φ.gramOne.1 at hint
  conv_lhs at hint => rw [← fromBlock21_eta g.1]
  conv_rhs at hint => rw [← fromBlock21_eta (g⁻¹).1]
  rw [conjTransposeMap_fromBlock21, upperBlock21, fromBlock21_mul, fromBlock21_mul] at hint
  simpa only [upperRightVec_fromBlock21, smul_zero, add_zero, Matrix.mulVec_zero, zero_add] using
    (congrArg upperRightVec hint).symm
end PolarizedUnitary
/-! ### 3. `(2, 1)` Extension Representations, Bimodule Cocycles, Cohomology, and Duality -/
/-- Concrete `(2, 1)` upper-triangular extension representation profile `(ρ₂, c, χ₁)` over `S`. -/
structure UpperExtRep21 (G S : Type*) where
  /-- Top-left `2 × 2` block representation map `ρ₂ : G → M_2(S)`. -/
  repTwo : G → Matrix (Fin 2) (Fin 2) S
  /-- Upper-right extension column cochain `c : G → (Fin 2 → S)`. -/
  cocycleVec : G → Fin 2 → S
  /-- Bottom-right scalar character map `χ₁ : G → S`. -/
  charOne : G → S
/-- Concrete `(2, 1)` lower-triangular extension representation profile `(ρ₂, ℓ, χ₁)` over `S`. -/
structure LowerExtRep21 (G S : Type*) where
  /-- Top-left `2 × 2` block representation map `ρ₂ : G → M_2(S)`. -/
  repTwo : G → Matrix (Fin 2) (Fin 2) S
  /-- Lower-left extension row cochain `ℓ : G → (Fin 2 → S)`. -/
  cocycleRow : G → Fin 2 → S
  /-- Bottom-right scalar character map `χ₁ : G → S`. -/
  charOne : G → S
/-- Extensionality for `UpperExtRep21 G S`. -/
@[scoped ext] theorem upperExtRep21_ext {G S : Type*} {E₁ E₂ : UpperExtRep21 G S}
    (h2 : E₁.repTwo = E₂.repTwo) (hc : E₁.cocycleVec = E₂.cocycleVec)
    (h1 : E₁.charOne = E₂.charOne) : E₁ = E₂ :=
  match E₁, E₂, h2, hc, h1 with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Extensionality for `LowerExtRep21 G S`. -/
@[scoped ext] theorem lowerExtRep21_ext {G S : Type*} {F₁ F₂ : LowerExtRep21 G S}
    (h2 : F₁.repTwo = F₂.repTwo) (hc : F₁.cocycleRow = F₂.cocycleRow)
    (h1 : F₁.charOne = F₂.charOne) : F₁ = F₂ :=
  match F₁, F₂, h2, hc, h1 with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
section ExtensionCohomology
variable {G S : Type*} [CommRing S]
/-- Evaluates an `UpperExtRep21 G S` at `g : G` as a `(2, 1)` block-upper-triangular matrix. -/
def upperExtMatrix (E : UpperExtRep21 G S) (g : G) : Matrix (Fin 3) (Fin 3) S :=
  upperBlock21 (E.repTwo g) (E.cocycleVec g) (E.charOne g)
/-- Evaluates a `LowerExtRep21 G S` at `g : G` as a `(2, 1)` block-lower-triangular matrix. -/
def lowerExtMatrix (F : LowerExtRep21 G S) (g : G) : Matrix (Fin 3) (Fin 3) S :=
  lowerBlock21 (F.repTwo g) (F.cocycleRow g) (F.charOne g)
/-- Inhomogeneous `(2, 1)` bimodule `1`-cocycle law `c(gh) = ρ₂(g) c(h) + χ₁(h) • c(g)`. -/
def IsBimoduleCocycle [Monoid G] (E : UpperExtRep21 G S) : Prop :=
  ∀ g h : G, E.cocycleVec (g * h) = (E.repTwo g).mulVec (E.cocycleVec h) +
    E.charOne h • E.cocycleVec g
/-- Multiplicativity predicate for `upperExtMatrix E : G → M_3(S)`. -/
def IsUpperExtHom [Monoid G] (E : UpperExtRep21 G S) : Prop :=
  upperExtMatrix E 1 = 1 ∧ ∀ g h : G, upperExtMatrix E (g * h) =
    upperExtMatrix E g * upperExtMatrix E h
/-- Multiplicativity predicate for `lowerExtMatrix F : G → M_3(S)`. -/
def IsLowerExtHom [Monoid G] (F : LowerExtRep21 G S) : Prop :=
  lowerExtMatrix F 1 = 1 ∧ ∀ g h : G, lowerExtMatrix F (g * h) =
    lowerExtMatrix F g * lowerExtMatrix F h
/-- Every multiplicative `UpperExtRep21` satisfies `IsBimoduleCocycle`. -/
theorem isBimoduleCocycle_of_isUpperExtHom [Monoid G] {E : UpperExtRep21 G S}
    (hE : IsUpperExtHom E) : IsBimoduleCocycle E := fun g h ↦ by
  have hmul := hE.2 g h
  dsimp only [upperExtMatrix] at hmul
  rw [upperBlock21_mul] at hmul
  simpa only [upperBlock21, upperRightVec_fromBlock21] using congrArg upperRightVec hmul
/-- Shifts `E : UpperExtRep21 G S` by the `(2, 1)` unipotent gauge `unipotentUpper21 v`. -/
def gaugeUpperExt (E : UpperExtRep21 G S) (v : Fin 2 → S) : UpperExtRep21 G S :=
  { repTwo := E.repTwo, cocycleVec := fun g ↦ E.cocycleVec g + ((E.repTwo g).mulVec v -
      E.charOne g • v), charOne := E.charOne }
/-- `upperExtMatrix (gaugeUpperExt E v) g` equals conjugation by `unipotentUpper21 v`. -/
theorem upperExtMatrix_gaugeUpperExt (E : UpperExtRep21 G S) (v : Fin 2 → S) (g : G) :
    upperExtMatrix (gaugeUpperExt E v) g =
      (unipotentUpper21 v)⁻¹.1 * upperExtMatrix E g * (unipotentUpper21 v).1 :=
  (conj_unipotentUpper21_upperBlock21 v (E.repTwo g) (E.cocycleVec g) (E.charOne g)).symm
/-- Unipotent gauge conjugation preserves `IsUpperExtHom`. -/
theorem isUpperExtHom_gaugeUpperExt [Monoid G] {E : UpperExtRep21 G S} (hE : IsUpperExtHom E)
    (v : Fin 2 → S) : IsUpperExtHom (gaugeUpperExt E v) := by
  refine ⟨by rw [upperExtMatrix_gaugeUpperExt, hE.1, mul_one, Units.inv_mul], fun g h ↦ ?_⟩
  rw [upperExtMatrix_gaugeUpperExt, upperExtMatrix_gaugeUpperExt, upperExtMatrix_gaugeUpperExt,
    hE.2]
  simp only [mul_assoc, Units.mul_inv_cancel_left]
/-- Principal `(2, 1)` coboundary predicate: `c(g) = ρ₂(g) v - χ₁(g) • v` for some `v ∈ S²`. -/
def IsCoboundaryExt (E : UpperExtRep21 G S) : Prop :=
  ∃ v : Fin 2 → S, ∀ g : G, E.cocycleVec g = (E.repTwo g).mulVec v - E.charOne g • v
/-- Lower `(2, 1)` coboundary predicate: `ℓ(g) = (ρ₂ g)ᵀ v - χ₁(g) • v` for some `v ∈ S²`. -/
def IsCoboundaryLowerExt (F : LowerExtRep21 G S) : Prop :=
  ∃ v : Fin 2 → S, ∀ g : G, F.cocycleRow g = (F.repTwo g).vecMul v - F.charOne g • v
/-- `IsCoboundaryExt E` holds iff some `unipotentUpper21 w` block-diagonalizes `E`. -/
theorem isCoboundaryExt_iff_unipotent_split (E : UpperExtRep21 G S) :
    IsCoboundaryExt E ↔ ∃ w : Fin 2 → S, ∀ g : G,
      (unipotentUpper21 w)⁻¹.1 * upperExtMatrix E g * (unipotentUpper21 w).1 =
        upperBlock21 (E.repTwo g) 0 (E.charOne g) := by
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨-v, fun g ↦ ?_⟩, fun ⟨w, hw⟩ ↦ ⟨-w, fun g ↦ funext fun i ↦ ?_⟩⟩
  · rw [← upperExtMatrix_gaugeUpperExt]
    dsimp only [upperExtMatrix, gaugeUpperExt]
    refine congrArg (fun x ↦ upperBlock21 (E.repTwo g) x (E.charOne g)) (funext fun i ↦ ?_)
    have hgi := congrFun (hv g) i
    simp only [Matrix.mulVec_neg, smul_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.zero_apply] at hgi ⊢
    linear_combination hgi
  · have hUR := congrArg upperRightVec (hw g)
    rw [← upperExtMatrix_gaugeUpperExt] at hUR
    dsimp only [upperExtMatrix, gaugeUpperExt, upperBlock21] at hUR
    rw [upperRightVec_fromBlock21, upperRightVec_fromBlock21] at hUR
    have hi := congrFun hUR i
    simp only [Matrix.mulVec_neg, smul_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.zero_apply] at hi ⊢
    linear_combination hi
/-- `IsCoboundaryExt E` holds iff an invariant lifted `χ₁`-eigenvector `fromCol21 (-v) 1` exists. -/
theorem isCoboundaryExt_iff_invariant_lift (E : UpperExtRep21 G S) :
    IsCoboundaryExt E ↔ ∃ v : Fin 2 → S, ∀ g : G,
      (upperExtMatrix E g).mulVec (fromCol21 (-v) 1) = E.charOne g • fromCol21 (-v) 1 := by
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun g ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, fun g ↦ funext fun i ↦ ?_⟩⟩
  · dsimp only [upperExtMatrix, upperBlock21]
    rw [fromBlock21_mulVec_fromCol21]
    have hgi (i : Fin 2) : ((E.repTwo g).mulVec (-v) + (1 : S) • E.cocycleVec g) i =
        -(E.charOne g • v i) := by
      have hi := congrFun (hv g) i
      simp only [Matrix.mulVec_neg, one_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply] at hi ⊢
      linear_combination hi
    exact vec3_ext (by simpa [fromCol21] using hgi 0) (by simpa [fromCol21] using hgi 1)
      (by simp [fromCol21, offDiagPairing])
  · have hg := hv g
    dsimp only [upperExtMatrix, upperBlock21] at hg
    rw [fromBlock21_mulVec_fromCol21] at hg
    have hi := congrFun hg i.castSucc
    simp only [fromCol21_castSucc, Matrix.mulVec_neg, one_smul, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply] at hi ⊢
    linear_combination hi
/-- Vanishing residual intertwining predicate `Hom_G(χ₁, ρ₂) = 0`. -/
def HasTrivialIntertwining21 (ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (χ₁ : G → S) : Prop :=
  ∀ v : Fin 2 → S, (∀ g : G, (ρ₂ g).mulVec v = χ₁ g • v) → v = 0
private theorem eq_zero_of_isUnit_det_mulVec {A : Matrix (Fin 2) (Fin 2) S}
    (hA : IsUnit A.det) {v : Fin 2 → S} (hv : A.mulVec v = 0) : v = 0 := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  rw [← Matrix.one_mulVec v, ← Units.inv_mul u, ← Matrix.mulVec_mulVec, hu, hv, Matrix.mulVec_zero]
/-- Invertible `det (ρ₂(s) - χ₁(s) I₂)` at a separating element `s` forces trivial intertwining. -/
theorem hasTrivialIntertwining21_of_sep (ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (χ₁ : G → S) (s : G)
    (hsep : IsUnit ((ρ₂ s - Matrix.scalar (Fin 2) (χ₁ s)).det)) :
    HasTrivialIntertwining21 ρ₂ χ₁ := fun v hv ↦
  eq_zero_of_isUnit_det_mulVec hsep (by
    rw [Matrix.sub_mulVec, hv s]
    exact vec2_ext (by simp [Matrix.scalar_apply]) (by simp [Matrix.scalar_apply]))
/-- The `S`-submodule `Z¹` of inhomogeneous `(2, 1)` bimodule `1`-cocycles for `(ρ₂, χ₁)`. -/
def bimoduleCocycleSubmod [Monoid G] (ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (χ₁ : G → S) :
    Submodule S (G → Fin 2 → S) where
  carrier := {c | IsBimoduleCocycle ⟨ρ₂, c, χ₁⟩}
  zero_mem' _ _ := by simp only [Pi.zero_apply, Matrix.mulVec_zero, smul_zero, add_zero]
  add_mem' {c₁ c₂} hc₁ hc₂ g h := by
    have h1 : c₁ (g * h) = (ρ₂ g).mulVec (c₁ h) + χ₁ h • c₁ g := hc₁ g h
    have h2 : c₂ (g * h) = (ρ₂ g).mulVec (c₂ h) + χ₁ h • c₂ g := hc₂ g h
    change c₁ (g * h) + c₂ (g * h) = (ρ₂ g).mulVec (c₁ h + c₂ h) + χ₁ h • (c₁ g + c₂ g)
    rw [h1, h2, Matrix.mulVec_add, smul_add]
    abel
  smul_mem' r c hc g h := by
    have h1 : c (g * h) = (ρ₂ g).mulVec (c h) + χ₁ h • c g := hc g h
    change r • c (g * h) = (ρ₂ g).mulVec (r • c h) + χ₁ h • (r • c g)
    rw [h1, Matrix.mulVec_smul, smul_add, smul_comm (χ₁ h) r (c g)]
/-- The `S`-linear coboundary map `S² →ₗ[S] (G → S²)` sending `v` to `g ↦ ρ₂(g) v - χ₁(g) • v`. -/
def coboundaryMap21 (ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (χ₁ : G → S) :
    (Fin 2 → S) →ₗ[S] (G → Fin 2 → S) where
  toFun v g := (ρ₂ g).mulVec v - χ₁ g • v
  map_add' v₁ v₂ := funext fun g ↦ by
    simp only [Pi.add_apply, Matrix.mulVec_add, smul_add]
    abel
  map_smul' r v := funext fun g ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, Matrix.mulVec_smul, smul_sub,
      smul_comm (χ₁ g) r v]
/-- Principal coboundaries lie in `bimoduleCocycleSubmod` when `ρ₂` and `χ₁` are multiplicative. -/
theorem coboundaryMap21_mem_cocycleSubmod [Monoid G] {ρ₂ : G → Matrix (Fin 2) (Fin 2) S}
    {χ₁ : G → S} (hρ₂ : ∀ g h : G, ρ₂ (g * h) = ρ₂ g * ρ₂ h)
    (hχ₁ : ∀ g h : G, χ₁ (g * h) = χ₁ g * χ₁ h) (v : Fin 2 → S) :
    coboundaryMap21 ρ₂ χ₁ v ∈ bimoduleCocycleSubmod ρ₂ χ₁ := fun g h ↦ by
  dsimp only [coboundaryMap21, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hρ₂ g h, hχ₁ g h, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    smul_sub, mul_smul]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
/-- The `S`-submodule of principal coboundaries inside `bimoduleCocycleSubmod ρ₂ χ₁`. -/
def coboundaryInCocycleSubmod [Monoid G] (ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (χ₁ : G → S) :
    Submodule S (bimoduleCocycleSubmod ρ₂ χ₁) :=
  (LinearMap.range (coboundaryMap21 ρ₂ χ₁)).comap (bimoduleCocycleSubmod ρ₂ χ₁).subtype
/-- Membership in `coboundaryInCocycleSubmod ρ₂ χ₁` is equivalent to `IsCoboundaryExt`. -/
@[scoped simp] theorem mem_coboundaryInCocycleSubmod_iff [Monoid G]
    {ρ₂ : G → Matrix (Fin 2) (Fin 2) S} {χ₁ : G → S} {z : bimoduleCocycleSubmod ρ₂ χ₁} :
    z ∈ coboundaryInCocycleSubmod ρ₂ χ₁ ↔ IsCoboundaryExt ⟨ρ₂, z.1, χ₁⟩ := by
  simp only [coboundaryInCocycleSubmod, Submodule.mem_comap, Submodule.subtype_apply,
    LinearMap.mem_range, IsCoboundaryExt]
  exact exists_congr fun _ ↦ ⟨fun h g ↦ (congrFun h g).symm, fun h ↦ funext fun g ↦ (h g).symm⟩
/-- Canonical `S`-linear projection `Z¹ →ₗ[S] Z¹ ⧸ B¹` onto extension cohomology. -/
def extCohomologyProj [Monoid G] (ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (χ₁ : G → S) :
    bimoduleCocycleSubmod ρ₂ χ₁ →ₗ[S]
      (bimoduleCocycleSubmod ρ₂ χ₁) ⧸ coboundaryInCocycleSubmod ρ₂ χ₁ :=
  Submodule.mkQ (coboundaryInCocycleSubmod ρ₂ χ₁)
/-- Kernel of `extCohomologyProj ρ₂ χ₁` equals `coboundaryInCocycleSubmod ρ₂ χ₁`. -/
theorem ker_extCohomologyProj [Monoid G] (ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (χ₁ : G → S) :
    LinearMap.ker (extCohomologyProj ρ₂ χ₁) = coboundaryInCocycleSubmod ρ₂ χ₁ :=
  Submodule.ker_mkQ (coboundaryInCocycleSubmod ρ₂ χ₁)
/-- Cohomology class `[c] ∈ Z¹ ⧸ B¹` attached to `IsBimoduleCocycle E`. -/
def extCohomologyClass [Monoid G] (E : UpperExtRep21 G S) (hc : IsBimoduleCocycle E) :
    (bimoduleCocycleSubmod E.repTwo E.charOne) ⧸ coboundaryInCocycleSubmod E.repTwo E.charOne :=
  extCohomologyProj E.repTwo E.charOne ⟨E.cocycleVec, hc⟩
/-- The cohomology class `extCohomologyClass E hc` vanishes if and only if `IsCoboundaryExt E`. -/
theorem extCohomologyClass_eq_zero_iff [Monoid G] {E : UpperExtRep21 G S}
    (hc : IsBimoduleCocycle E) : extCohomologyClass E hc = 0 ↔ IsCoboundaryExt E := by
  unfold extCohomologyClass extCohomologyProj
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_coboundaryInCocycleSubmod_iff]
/-- Contragredient lower-triangular extension `g ↦ (upperExtMatrix E g⁻¹)^{σ, ᵀ}`. -/
def contragredientLowerExt [Group G] (σ : S →+* S) (E : UpperExtRep21 G S) :
    LowerExtRep21 G S where
  repTwo g := conjTransposeMap σ (E.repTwo g⁻¹)
  cocycleRow g := fun j ↦ σ (E.cocycleVec g⁻¹ j)
  charOne g := σ (E.charOne g⁻¹)
/-- Matrix identity defining `lowerExtMatrix (contragredientLowerExt σ E) g`. -/
theorem lowerExtMatrix_contragredientLowerExt [Group G] (σ : S →+* S) (E : UpperExtRep21 G S)
    (g : G) : lowerExtMatrix (contragredientLowerExt σ E) g =
      conjTransposeMap σ (upperExtMatrix E g⁻¹) := by
  simp only [lowerExtMatrix, contragredientLowerExt, upperExtMatrix, upperBlock21, lowerBlock21,
    conjTransposeMap_fromBlock21]
  rw [(vec2_ext (map_zero σ) (map_zero σ) : (fun i : Fin 2 ↦ σ ((0 : Fin 2 → S) i)) = 0)]
/-- `contragredientLowerExt σ E` is multiplicative whenever `E` is multiplicative. -/
theorem isLowerExtHom_contragredientLowerExt [Group G] (σ : S →+* S) {E : UpperExtRep21 G S}
    (hE : IsUpperExtHom E) : IsLowerExtHom (contragredientLowerExt σ E) :=
  ⟨by rw [lowerExtMatrix_contragredientLowerExt, inv_one, hE.1, conjTransposeMap_one],
   fun g h ↦ by rw [lowerExtMatrix_contragredientLowerExt, lowerExtMatrix_contragredientLowerExt,
     lowerExtMatrix_contragredientLowerExt, mul_inv_rev, hE.2, conjTransposeMap_mul]⟩
/-- **Polarized Extension Duality**: contragredient duality preserves and reflects coboundaries. -/
theorem isCoboundaryLowerExt_contragredient_iff [Group G] {σ : S →+* S}
    (hσ : IsRingInvolution σ) (E : UpperExtRep21 G S) :
    IsCoboundaryLowerExt (contragredientLowerExt σ E) ↔ IsCoboundaryExt E := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨fun i ↦ σ (w i), fun g ↦ funext fun i ↦ ?_⟩,
    fun ⟨v, hv⟩ ↦ ⟨fun i ↦ σ (v i), fun g ↦ funext fun i ↦ ?_⟩⟩
  · have hi := congrArg σ (congrFun (hw g⁻¹) i)
    simp only [contragredientLowerExt, inv_inv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_sub, map_mul, map_add, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      conjTransposeMap, Matrix.transpose_apply, Matrix.map_apply] at hi ⊢
    rw [hσ, hσ, hσ, hσ] at hi
    linear_combination hi
  · have hi := congrArg σ (congrFun (hv g⁻¹) i)
    simp only [contragredientLowerExt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub,
      map_mul, map_add, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      conjTransposeMap, Matrix.transpose_apply, Matrix.map_apply] at hi ⊢
    linear_combination hi
end ExtensionCohomology

/-! ### 4. Ribet–Urban Diagonal Gauge Rescaling, Saturation, and Non-Splitting Theorem -/

section RibetUrbanRescaling
/-- Invertible uniformizer unit `ϖ ∈ (FractionRing R)ˣ` attached to `hϖ : ϖ ≠ 0`. -/
noncomputable def unifFracUnit {R : Type*} [CommRing R] [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0) :
    (FractionRing R)ˣ :=
  Units.mk0 (algebraMap R (FractionRing R) ϖ) (fun h0 ↦
    hϖ (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm)))
/-- Ribet–Urban diagonal gauge unit `diag(1, 1, ϖ ^ k) ∈ GL_3(FractionRing R)`. -/
noncomputable def diagGauge3 {R : Type*} [CommRing R] [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0)
    (k : ℕ) : Matrix.GeneralLinearGroup (Fin 3) (FractionRing R) where
  val := upperBlock21 1 0 (unifFracUnit hϖ ^ k).1
  inv := upperBlock21 1 0 ((unifFracUnit hϖ ^ k)⁻¹).1
  val_inv := by
    rw [upperBlock21_mul, Units.mul_inv]
    simp [upperBlock21, fromBlock21_one]
  inv_val := by
    rw [upperBlock21_mul, Units.inv_mul]
    simp [upperBlock21, fromBlock21_one]
/-- Underlying `3 × 3` matrix of `diagGauge3 hϖ k`. -/
@[scoped simp] theorem coe_diagGauge3 {R : Type*} [CommRing R] [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0)
    (k : ℕ) : (diagGauge3 hϖ k).1 = upperBlock21 1 0 (algebraMap R (FractionRing R) (ϖ ^ k)) := by
  simp only [diagGauge3, Units.val_pow_eq_pow_val, unifFracUnit, Units.val_mk0, map_pow]
/-- The shifted Ribet–Urban `R`-lattice `Λ_k = R e₁ ⊕ R e₂ ⊕ ϖ^k R e₃ ≤ (FractionRing R)³`. -/
noncomputable def ribetLatticeSubmodule {R : Type*} [CommRing R] (ϖ : R) (k : ℕ) :
    Submodule R (Fin 3 → FractionRing R) where
  carrier := {x | (∃ r₀ : R, x 0 = algebraMap R (FractionRing R) r₀) ∧
    (∃ r₁ : R, x 1 = algebraMap R (FractionRing R) r₁) ∧
    (∃ r₂ : R, x 2 = algebraMap R (FractionRing R) (ϖ ^ k * r₂))}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := fun {_ _} ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ ⟨⟨b₀, hb₀⟩, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ ↦
    ⟨⟨a₀ + b₀, by simp [ha₀, hb₀]⟩, ⟨a₁ + b₁, by simp [ha₁, hb₁]⟩,
      ⟨a₂ + b₂, by simp [ha₂, hb₂, mul_add]⟩⟩
  smul_mem' := fun r _ ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ ↦
    ⟨⟨r * a₀, by simp [Algebra.smul_def, ha₀]⟩, ⟨r * a₁, by simp [Algebra.smul_def, ha₁]⟩,
      ⟨r * a₂, by simp [Algebra.smul_def, ha₂, mul_left_comm]⟩⟩
/-- A vector `y` lies in `ribetLatticeSubmodule ϖ k` iff `y = (diagGauge3 hϖ k).mulVec (ι ∘ x)`. -/
theorem mem_ribetLatticeSubmodule_iff_diagGauge3 {R : Type*} [CommRing R] [IsDomain R] {ϖ : R}
    (hϖ : ϖ ≠ 0) (k : ℕ) (y : Fin 3 → FractionRing R) :
    y ∈ ribetLatticeSubmodule ϖ k ↔ ∃ x : (Fin 3 → R),
      y = (diagGauge3 hϖ k).1.mulVec (fun i ↦ algebraMap R (FractionRing R) (x i)) := by
  have hmv (x : Fin 3 → R) : (diagGauge3 hϖ k).1.mulVec
      (fun i ↦ algebraMap R (FractionRing R) (x i)) =
      fromCol21 ![algebraMap R _ (x 0), algebraMap R _ (x 1)] (algebraMap R _ (ϖ ^ k * x 2)) :=
    vec3_ext
      (by simp [coe_diagGauge3, upperBlock21, fromBlock21, fromCol21, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three])
      (by simp [coe_diagGauge3, upperBlock21, fromBlock21, fromCol21, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three])
      (by simp [coe_diagGauge3, upperBlock21, fromBlock21, fromCol21, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three])
  exact ⟨fun ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ ↦
      ⟨fromCol21 ![r₀, r₁] r₂, (vec3_ext hr₀ hr₁ hr₂).trans (hmv _).symm⟩,
    fun ⟨x, hx⟩ ↦ hx.trans (hmv x) ▸ ⟨⟨x 0, rfl⟩, ⟨x 1, rfl⟩, ⟨x 2, rfl⟩⟩⟩
/-- The `(2, 1)` Iwahori congruence `R`-subalgebra of `M_3(R)` with `ϖ ^ m`-divisible lower row. -/
def iwahoriSubalgebra21 {R : Type*} [CommRing R] (ϖ : R) (m : ℕ) :
    Subalgebra R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | ∃ v : Fin 2 → R, lowerLeftRow M = (ϖ ^ m) • v}
  mul_mem' := fun {M N} ⟨vM, hvM⟩ ⟨vN, hvN⟩ ↦ by
    refine ⟨(topLeftBlock N).vecMul vM + bottomRightScalar M • vN, ?_⟩
    conv_lhs => rw [← fromBlock21_eta M, ← fromBlock21_eta N]
    rw [hvM, hvN, fromBlock21_mul, lowerLeftRow_fromBlock21]
    funext j
    simp only [Pi.smul_apply, Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      smul_eq_mul]
    ring
  one_mem' := ⟨0, funext fun | ⟨0, _⟩ => by simp [lowerLeftRow] | ⟨1, _⟩ => by simp [lowerLeftRow]⟩
  add_mem' := fun {M N} ⟨vM, hvM⟩ ⟨vN, hvN⟩ ↦ ⟨vM + vN, funext fun j ↦ by
    simpa only [lowerLeftRow, Matrix.add_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_add] using congrArg₂ (· + ·) (congrFun hvM j) (congrFun hvN j)⟩
  zero_mem' := ⟨0, funext fun _ ↦ by simp [lowerLeftRow]⟩
  algebraMap_mem' r := ⟨0, funext fun
    | ⟨0, _⟩ => by simp [lowerLeftRow, Algebra.algebraMap_eq_smul_one]
    | ⟨1, _⟩ => by simp [lowerLeftRow, Algebra.algebraMap_eq_smul_one]⟩
/-- Adapted `(2 + 1)` Ribet–Urban lattice representation profile over `(G, R)`. -/
structure RibetLatticeRep (G R : Type*) where
  /-- Uniformizer or congruence base scalar `ϖ ∈ R`. -/
  unif : R
  /-- Congruence depth exponent `m` for reduction modulo `ϖ ^ m`. -/
  depth : ℕ
  /-- Diagonal lattice rescaling exponent `k`. -/
  shift : ℕ
  /-- Integral top-left `2 × 2` block `A(g)` for each `g : G`. -/
  diagTwo : G → Matrix (Fin 2) (Fin 2) R
  /-- Rescaled integral upper-right column `b_k(g)` for each `g : G`. -/
  upperCol : G → Fin 2 → R
  /-- Divided integral lower-left row `ℓ_k(g)` before multiplying by `ϖ ^ m`. -/
  lowerRow : G → Fin 2 → R
  /-- Integral bottom-right scalar `d(g)` for each `g : G`. -/
  diagOne : G → R
/-- Extensionality for `RibetLatticeRep G R`. -/
@[scoped ext] theorem ribetLatticeRep_ext {G R : Type*} {P₁ P₂ : RibetLatticeRep G R}
    (hu : P₁.unif = P₂.unif) (hd : P₁.depth = P₂.depth) (hs : P₁.shift = P₂.shift)
    (h2 : P₁.diagTwo = P₂.diagTwo) (hU : P₁.upperCol = P₂.upperCol)
    (hL : P₁.lowerRow = P₂.lowerRow) (h1 : P₁.diagOne = P₂.diagOne) : P₁ = P₂ :=
  match P₁, P₂, hu, hd, hs, h2, hU, hL, h1 with
  | ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl
/-- Integral shifted `3 × 3` matrix `[[A(g), b_k(g)], [ϖ^m • ℓ_k(g), d(g)]] ∈ M_3(R)`. -/
def shiftedMatrix {G R : Type*} [CommRing R] (P : RibetLatticeRep G R) (g : G) :
    Matrix (Fin 3) (Fin 3) R :=
  fromBlock21 (P.diagTwo g) (P.upperCol g) ((P.unif ^ P.depth) • P.lowerRow g) (P.diagOne g)
/-- Every `shiftedMatrix P g` belongs to `iwahoriSubalgebra21 P.unif P.depth`. -/
theorem shiftedMatrix_mem_iwahori {G R : Type*} [CommRing R] (P : RibetLatticeRep G R) (g : G) :
    shiftedMatrix P g ∈ iwahoriSubalgebra21 P.unif P.depth :=
  ⟨P.lowerRow g, lowerLeftRow_fromBlock21 _ _ _ _⟩
/-- Unshifted generic `3 × 3` matrix over `FractionRing R` before diagonal gauge conjugation. -/
noncomputable def negShiftGenericMatrix {G R : Type*} [CommRing R] [IsDomain R]
    (P : RibetLatticeRep G R) (hϖ : P.unif ≠ 0) (g : G) :
    Matrix (Fin 3) (Fin 3) (FractionRing R) :=
  (diagGauge3 hϖ P.shift).1 * (shiftedMatrix P g).map (algebraMap R (FractionRing R)) *
    (diagGauge3 hϖ P.shift)⁻¹.1
/-- Explicit `(2 + 1)`-block entries of `negShiftGenericMatrix P hϖ g`. -/
theorem negShiftGenericMatrix_blocks {G R : Type*} [CommRing R] [IsDomain R]
    (P : RibetLatticeRep G R) (hϖ : P.unif ≠ 0) (g : G) :
    negShiftGenericMatrix P hϖ g =
      fromBlock21 ((P.diagTwo g).map (algebraMap R (FractionRing R)))
        (((unifFracUnit hϖ ^ P.shift)⁻¹).1 •
          fun i ↦ algebraMap R (FractionRing R) (P.upperCol g i))
        (algebraMap R (FractionRing R) (P.unif ^ (P.depth + P.shift)) •
          fun j ↦ algebraMap R (FractionRing R) (P.lowerRow g j))
        (algebraMap R (FractionRing R) (P.diagOne g)) := by
  unfold negShiftGenericMatrix shiftedMatrix
  rw [coe_diagGauge3]
  change upperBlock21 1 0 (algebraMap R (FractionRing R) (P.unif ^ P.shift)) *
      (fromBlock21 (P.diagTwo g) (P.upperCol g) ((P.unif ^ P.depth) • P.lowerRow g)
        (P.diagOne g)).map (algebraMap R (FractionRing R)) *
      upperBlock21 1 0 ((unifFracUnit hϖ ^ P.shift)⁻¹).1 = _
  rw [upperBlock21, upperBlock21, map_fromBlock21, fromBlock21_mul, fromBlock21_mul]
  have hmul_inv : algebraMap R (FractionRing R) (P.unif ^ P.shift) *
      ((unifFracUnit hϖ ^ P.shift)⁻¹).1 = 1 := by
    rw [(by simp [Units.val_pow_eq_pow_val, unifFracUnit] :
      algebraMap R (FractionRing R) (P.unif ^ P.shift) = (unifFracUnit hϖ ^ P.shift).1),
      Units.mul_inv]
  refine mat3_ext (by simp [fromBlock21, rankOneOuter]) (by simp [fromBlock21, rankOneOuter])
    (by simp [fromBlock21, rankOneOuter, mul_comm]) (by simp [fromBlock21, rankOneOuter])
    (by simp [fromBlock21, rankOneOuter]) (by simp [fromBlock21, rankOneOuter, mul_comm])
    (by
      simp [fromBlock21, pow_add]
      ring)
    (by
      simp [fromBlock21, pow_add]
      ring) ?_
  simp only [fromBlock21, Matrix.of_apply, offDiagPairing, Pi.zero_apply, zero_mul, mul_zero,
    add_zero, zero_add]
  linear_combination algebraMap R (FractionRing R) (P.diagOne g) * hmul_inv
/-- **Ribet–Urban Gauge Rescaling Formula**: `diagGauge3` conjugates to `shiftedMatrix`. -/
theorem conj_diagGauge3_negShiftGenericMatrix {G R : Type*} [CommRing R] [IsDomain R]
    (P : RibetLatticeRep G R) (hϖ : P.unif ≠ 0) (g : G) :
    (diagGauge3 hϖ P.shift)⁻¹.1 * negShiftGenericMatrix P hϖ g * (diagGauge3 hϖ P.shift).1 =
      (shiftedMatrix P g).map (algebraMap R (FractionRing R)) := by
  unfold negShiftGenericMatrix
  rw [← mul_assoc (diagGauge3 hϖ P.shift)⁻¹.1, ← mul_assoc (diagGauge3 hϖ P.shift)⁻¹.1,
    Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
/-- `negShiftGenericMatrix P hϖ g` stabilizes `ribetLatticeSubmodule P.unif P.shift`. -/
theorem negShiftGenericMatrix_mem_ribetLattice {G R : Type*} [CommRing R] [IsDomain R]
    (P : RibetLatticeRep G R) (hϖ : P.unif ≠ 0) (g : G)
    {y : Fin 3 → FractionRing R} (hy : y ∈ ribetLatticeSubmodule P.unif P.shift) :
    (negShiftGenericMatrix P hϖ g).mulVec y ∈ ribetLatticeSubmodule P.unif P.shift := by
  rw [mem_ribetLatticeSubmodule_iff_diagGauge3 hϖ] at hy ⊢
  rcases hy with ⟨x, rfl⟩
  refine ⟨(shiftedMatrix P g).mulVec x, ?_⟩
  have hmul : negShiftGenericMatrix P hϖ g * (diagGauge3 hϖ P.shift).1 =
      (diagGauge3 hϖ P.shift).1 * (shiftedMatrix P g).map (algebraMap R (FractionRing R)) := by
    unfold negShiftGenericMatrix
    rw [mul_assoc, Units.inv_mul, mul_one]
  rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec]
  exact congrArg _ (funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three])
/-- Multiplicativity predicate for `shiftedMatrix P : G → M_3(R)`. -/
def IsRibetMultiplicative {G R : Type*} [Monoid G] [CommRing R] (P : RibetLatticeRep G R) : Prop :=
  shiftedMatrix P 1 = 1 ∧ ∀ g h : G, shiftedMatrix P (g * h) = shiftedMatrix P g * shiftedMatrix P h
/-- Reduction of `P : RibetLatticeRep G R` along `π : R →+* S` as an `UpperExtRep21 G S`. -/
def modReduction {G R S : Type*} [CommRing R] [CommRing S] (P : RibetLatticeRep G R)
    (π : R →+* S) : UpperExtRep21 G S :=
  { repTwo := fun g ↦ (P.diagTwo g).map π, cocycleVec := fun g i ↦ π (P.upperCol g i),
    charOne := fun g ↦ π (P.diagOne g) }
/-- Canonical reduction of `P : RibetLatticeRep G R` modulo `Ideal.span {P.unif ^ P.depth}`. -/
def modQuotientExt {G R : Type*} [CommRing R] (P : RibetLatticeRep G R) :
    UpperExtRep21 G (R ⧸ Ideal.span {P.unif ^ P.depth}) :=
  modReduction P (Ideal.Quotient.mk (Ideal.span {P.unif ^ P.depth}))
/-- When `π (P.unif ^ P.depth) = 0`, `upperExtMatrix (modReduction P π)` is `shiftedMatrix.map`. -/
theorem upperExtMatrix_modReduction {G R S : Type*} [CommRing R] [CommRing S]
    (P : RibetLatticeRep G R) {π : R →+* S} (hπ : π (P.unif ^ P.depth) = 0) (g : G) :
    upperExtMatrix (modReduction P π) g = (shiftedMatrix P g).map π := by
  dsimp only [upperExtMatrix, upperBlock21, shiftedMatrix]
  rw [map_fromBlock21]
  exact congrArg (fun v ↦ fromBlock21 ((modReduction P π).repTwo g)
    ((modReduction P π).cocycleVec g) v ((modReduction P π).charOne g))
    (vec2_ext (by simp [Pi.smul_apply, smul_eq_mul, map_mul, hπ])
      (by simp [Pi.smul_apply, smul_eq_mul, map_mul, hπ]))
/-- `modReduction P π` is a multiplicative `(2, 1)` extension when `π (P.unif ^ P.depth) = 0`. -/
theorem isUpperExtHom_modReduction {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    {P : RibetLatticeRep G R} (hP : IsRibetMultiplicative P) {π : R →+* S}
    (hπ : π (P.unif ^ P.depth) = 0) : IsUpperExtHom (modReduction P π) := by
  refine ⟨?_, fun g h ↦ by rw [upperExtMatrix_modReduction P hπ (g * h),
    upperExtMatrix_modReduction P hπ g, upperExtMatrix_modReduction P hπ h, hP.2 g h,
    ← Matrix.map_mul]⟩
  rw [upperExtMatrix_modReduction P hπ 1, hP.1]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [Matrix.one_apply_ne hij]
/-- Canonical mod-`ϖ^m` reduction `modQuotientExt P` satisfies `IsBimoduleCocycle`. -/
theorem isBimoduleCocycle_modQuotientExt {G R : Type*} [Monoid G] [CommRing R]
    {P : RibetLatticeRep G R} (hP : IsRibetMultiplicative P) :
    IsBimoduleCocycle (modQuotientExt P) :=
  isBimoduleCocycle_of_isUpperExtHom (isUpperExtHom_modReduction hP
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)))
/-- Irreducibility predicate for a `3 × 3` matrix family acting on `L³` over a field `L`. -/
def IsIrreducibleVec3 {G L : Type*} [Field L] (ρ : G → Matrix (Fin 3) (Fin 3) L) : Prop :=
  ∀ W : Submodule L (Fin 3 → L), (∀ g : G, ∀ x ∈ W, (ρ g).mulVec x ∈ W) → W = ⊥ ∨ W = ⊤
/-- Any `IsIrreducibleVec3` family has non-zero upper-right and lower-left blocks. -/
theorem exists_offDiag_ne_zero_of_irreducible {G L : Type*} [Field L]
    {ρ : G → Matrix (Fin 3) (Fin 3) L} (hirr : IsIrreducibleVec3 ρ) :
    (∃ g : G, upperRightVec (ρ g) ≠ 0) ∧ (∃ h : G, lowerLeftRow (ρ h) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · by_contra hUR
    push Not at hUR
    let W₁ : Submodule L (Fin 3 → L) :=
      (LinearMap.proj (R := L) (φ := fun _ : Fin 3 ↦ L) 0).ker ⊓
        (LinearMap.proj (R := L) (φ := fun _ : Fin 3 ↦ L) 1).ker
    have hinv : ∀ g : G, ∀ x ∈ W₁, (ρ g).mulVec x ∈ W₁ := fun g x hx ↦ by
      have hx0 : x 0 = 0 := hx.1
      have hx1 : x 1 = 0 := hx.2
      rw [(vec3_ext hx0 hx1 rfl : x = fromCol21 0 (x 2)), ← fromBlock21_eta (ρ g), hUR g,
        fromBlock21_mulVec_fromCol21]
      exact ⟨by simp [fromCol21], by simp [fromCol21]⟩
    rcases hirr W₁ hinv with hbot | htop
    · exact one_ne_zero (congrFun ((hbot ▸ (⟨rfl, rfl⟩ : fromCol21 (0 : Fin 2 → L) 1 ∈ W₁) :
        fromCol21 (0 : Fin 2 → L) 1 ∈ (⊥ : Submodule L _))) 2)
    · exact one_ne_zero ((htop.symm ▸ Submodule.mem_top : fromCol21 ![1, 0] (0 : L) ∈ W₁).1)
  · by_contra hLL
    push Not at hLL
    let W₂ : Submodule L (Fin 3 → L) := (LinearMap.proj (R := L) (φ := fun _ : Fin 3 ↦ L) 2).ker
    have hinv : ∀ g : G, ∀ x ∈ W₂, (ρ g).mulVec x ∈ W₂ := fun g x hx ↦ by
      have hx2 : x 2 = 0 := hx
      rw [(vec3_ext rfl rfl hx2 : x = fromCol21 ![x 0, x 1] 0), ← fromBlock21_eta (ρ g), hLL g,
        fromBlock21_mulVec_fromCol21]
      simp [W₂, fromCol21, offDiagPairing]
    rcases hirr W₂ hinv with hbot | htop
    · exact one_ne_zero (congrFun ((hbot ▸ (rfl : fromCol21 ![1, 0] (0 : L) ∈ W₂) :
        fromCol21 ![1, 0] (0 : L) ∈ (⊥ : Submodule L _))) 0)
    · exact one_ne_zero (htop.symm ▸ Submodule.mem_top : fromCol21 (0 : Fin 2 → L) 1 ∈ W₂)
/-- Unipotent `ϖ`-saturation predicate: no integral unipotent gauge makes `upperCol` `ϖ`-divisible.
-/
def IsUnipotentSaturated {G R : Type*} [CommRing R] (P : RibetLatticeRep G R) : Prop :=
  ∀ v : Fin 2 → R, ∃ g : G, ∃ i : Fin 2,
    ¬ (P.unif ∣ (P.upperCol g i - ((P.diagTwo g).mulVec v i - P.diagOne g * v i)))
/-- If `π : R →+* S` kills `P.unif` and `¬ IsCoboundaryExt (modReduction P π)`, then `P` is
unipotently saturated (`IsUnipotentSaturated P`). -/
theorem isUnipotentSaturated_of_not_coboundary_mod {G R S : Type*} [CommRing R] [CommRing S]
    {P : RibetLatticeRep G R} {π : R →+* S} (hπ : π P.unif = 0)
    (hncob : ¬ IsCoboundaryExt (modReduction P π)) : IsUnipotentSaturated P := by
  intro v
  by_contra hall
  push Not at hall
  refine hncob ⟨fun j ↦ π (v j), fun g ↦ funext fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := hall g i
  have hi := congrArg π hk
  simpa only [modReduction, map_sub, map_mul, hπ, zero_mul, sub_eq_zero, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, map_add, Matrix.map_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] using hi
/-- **Ribet–Urban Non-Splitting Theorem (Saturated Lattice Form)**. -/
theorem ribet_urban_nonSplit_quotient {G R : Type*} [Monoid G] [CommRing R]
    {P : RibetLatticeRep G R} (hP : IsRibetMultiplicative P) (hm : 1 ≤ P.depth)
    (hsat : IsUnipotentSaturated P) :
    ¬ IsCoboundaryExt (modQuotientExt P) ∧
      extCohomologyClass (modQuotientExt P) (isBimoduleCocycle_modQuotientExt hP) ≠ 0 := by
  have hnot : ¬ IsCoboundaryExt (modQuotientExt P) := fun ⟨vbar, hvbar⟩ ↦ by
    let qmk := Ideal.Quotient.mk (Ideal.span {P.unif ^ P.depth})
    let v : Fin 2 → R := fun j ↦ Quot.out (vbar j)
    have hv_mk (j : Fin 2) : qmk (v j) = vbar j := Quot.out_eq (vbar j)
    obtain ⟨g, i, hndvd⟩ := hsat v
    have hmk : qmk (P.upperCol g i - ((P.diagTwo g).mulVec v i - P.diagOne g * v i)) = 0 := by
      rw [map_sub, map_sub, map_mul, (by
        simp [modQuotientExt, modReduction, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hv_mk,
          qmk] : qmk ((P.diagTwo g).mulVec v i) = ((modQuotientExt P).repTwo g).mulVec vbar i),
        hv_mk i]
      exact sub_eq_zero.mpr (congrFun (hvbar g) i)
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    exact hndvd ⟨P.unif ^ d * k, by
      rw [hk, hd, pow_add, pow_one]
      ring⟩
  exact ⟨hnot, fun hzero ↦ hnot ((extCohomologyClass_eq_zero_iff _).mp hzero)⟩
/-- **Ribet–Urban Free Cyclic Cohomology Generation Theorem**. -/
theorem ribet_urban_freeCyclic_of_sep {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    {P : RibetLatticeRep G R} (hP : IsRibetMultiplicative P) {π : R →+* S}
    (hπ : π (P.unif ^ P.depth) = 0) (s g₀ : G) (i₀ : Fin 2)
    (hsep : IsUnit (((modReduction P π).repTwo s -
      Matrix.scalar (Fin 2) ((modReduction P π).charOne s)).det))
    (hs0 : (modReduction P π).cocycleVec s = 0)
    (hunit : IsUnit ((modReduction P π).cocycleVec g₀ i₀)) :
    HasTrivialIntertwining21 (modReduction P π).repTwo (modReduction P π).charOne ∧
      (∀ r : S, r • extCohomologyClass (modReduction P π)
        (isBimoduleCocycle_of_isUpperExtHom (isUpperExtHom_modReduction hP hπ)) = 0 ↔ r = 0) := by
  refine ⟨hasTrivialIntertwining21_of_sep _ _ s hsep,
    fun r ↦ ⟨fun hr ↦ ?_, fun hr ↦ by rw [hr, zero_smul]⟩⟩
  let E := modReduction P π
  have hc : IsBimoduleCocycle E :=
    isBimoduleCocycle_of_isUpperExtHom (isUpperExtHom_modReduction hP hπ)
  change r • extCohomologyProj E.repTwo E.charOne ⟨E.cocycleVec, hc⟩ = 0 at hr
  rw [← map_smul, extCohomologyProj, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_coboundaryInCocycleSubmod_iff] at hr
  rcases hr with ⟨v, hv⟩
  have hvs : (E.repTwo s).mulVec v = E.charOne s • v := by
    have hs : r • E.cocycleVec s = (E.repTwo s).mulVec v - E.charOne s • v := hv s
    rwa [hs0, smul_zero, eq_comm, sub_eq_zero] at hs
  have hv0 : v = 0 := eq_zero_of_isUnit_det_mulVec hsep (by
    rw [Matrix.sub_mulVec, hvs]
    exact vec2_ext (by simp [E, Matrix.scalar_apply]) (by simp [E, Matrix.scalar_apply]))
  have hg₀ : r * E.cocycleVec g₀ i₀ = 0 := by
    have h := congrFun (hv g₀) i₀
    rwa [hv0, Matrix.mulVec_zero, smul_zero, sub_zero] at h
  obtain ⟨u₀, hu₀⟩ := hunit
  rw [← mul_one r, ← Units.mul_inv u₀, ← mul_assoc, hu₀, hg₀, zero_mul]
end RibetUrbanRescaling
/-! ### 5. Closed Multi-Dimensional Ground Realizations (Mod-`9` and Mod-`25` Exact Orders) -/
section GroundRealizations
/-- Non-trivial split-place CM ring involution `(a, b) ↦ (b, a)` on `ℤ × ℤ`. -/
def cmSwapInvolution : ℤ × ℤ →+* ℤ × ℤ :=
  { toFun := fun p ↦ (p.2, p.1), map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
/-- `cmSwapInvolution` is a genuine non-identity ring involution on `ℤ × ℤ`. -/
theorem isRingInvolution_cmSwap :
    IsRingInvolution cmSwapInvolution ∧ cmSwapInvolution (1, 0) ≠ (1, 0) := ⟨fun _ ↦ rfl, by decide⟩
/-- First closed ground producer for `PolarizedGram21`: hyperbolic `(2, 1)` Gram pair over `ℤ`. -/
def hyperbolicGram21Int : PolarizedGram21 ℤ where
  conjMap := RingHom.id ℤ
  gramTwo := { val := Matrix.of fun i j ↦ if i = j then 0 else 1
               inv := Matrix.of fun i j ↦ if i = j then 0 else 1
               val_inv := by decide, inv_val := by decide }
  gramOne := 1
/-- Second closed ground producer for `PolarizedGram21`: CM split-place Gram pair over `ℤ × ℤ`. -/
def cmSplitGram21Pair : PolarizedGram21 (ℤ × ℤ) where
  conjMap := cmSwapInvolution
  gramTwo := Units.map (Matrix.scalar (Fin 2)).toMonoidHom
    { val := ((1 : ℤ), (-1 : ℤ)), inv := (1, -1), val_inv := by decide, inv_val := by decide }
  gramOne := { val := (-1, 1), inv := (-1, 1), val_inv := by decide, inv_val := by decide }
/-- Closed ground theorem exercising all fields of `hyperbolicGram21Int`. -/
theorem hyperbolicGram21Int_fields :
    hyperbolicGram21Int.conjMap 1 = 1 ∧ hyperbolicGram21Int.gramTwo.1 0 1 = 1 ∧
      hyperbolicGram21Int.gramOne.1 = 1 := ⟨rfl, by decide, rfl⟩
/-- Closed ground theorem exercising all fields and unitarity of `cmSplitGram21Pair`. -/
theorem cmSplitGram21Pair_fields :
    cmSplitGram21Pair.conjMap (1, 0) = (0, 1) ∧ cmSplitGram21Pair.gramTwo.1 0 0 = (1, -1) ∧
      cmSplitGram21Pair.gramOne.1 = (-1, 1) ∧
      IsPolarizedUnitary3 cmSplitGram21Pair.conjMap (toGL3Gram cmSplitGram21Pair) 1 :=
  ⟨rfl, rfl, rfl, (polarizedUnitarySubgroup _ _).one_mem⟩
/-- Polarized congruence subgroup `G_N ≤ U(hyperbolicGram21Int)(ℤ)` mod `N`. -/
def polarizedCongSubgroup (N : ℤ) : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℤ) where
  carrier := {g | IsPolarizedUnitary3 (RingHom.id ℤ) (toGL3Gram hyperbolicGram21Int) g ∧
    (∀ i : Fin 2, N ∣ upperRightVec g.1 i) ∧ (∀ j : Fin 2, N ∣ lowerLeftRow g.1 j)}
  mul_mem' {g h} hg hh := by
    refine ⟨(polarizedUnitarySubgroup (RingHom.id ℤ) (toGL3Gram hyperbolicGram21Int)).mul_mem
      hg.1 hh.1, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨u0, hu0⟩ := hh.2.1 0
      obtain ⟨u1, hu1⟩ := hh.2.1 1
      obtain ⟨a, ha⟩ := hg.2.1 i
      refine ⟨g.1 i.castSucc 0 * u0 + g.1 i.castSucc 1 * u1 + a * h.1 2 2, ?_⟩
      simp only [upperRightVec, Fin.castSucc_zero, Fin.castSucc_one, Units.val_mul,
        Matrix.mul_apply, Fin.sum_univ_three] at *
      rw [hu0, hu1, ha]
      ring
    · obtain ⟨l0, hl0⟩ := hg.2.2 0
      obtain ⟨l1, hl1⟩ := hg.2.2 1
      obtain ⟨c, hc⟩ := hh.2.2 j
      refine ⟨l0 * h.1 0 j.castSucc + l1 * h.1 1 j.castSucc + g.1 2 2 * c, ?_⟩
      simp only [lowerLeftRow, Fin.castSucc_zero, Fin.castSucc_one, Units.val_mul,
        Matrix.mul_apply, Fin.sum_univ_three] at *
      rw [hl0, hl1, hc]
      ring
  one_mem' := ⟨(polarizedUnitarySubgroup (RingHom.id ℤ) (toGL3Gram hyperbolicGram21Int)).one_mem,
    fun | ⟨0, _⟩ => ⟨0, (mul_zero N).symm⟩ | ⟨1, _⟩ => ⟨0, (mul_zero N).symm⟩,
    fun | ⟨0, _⟩ => ⟨0, (mul_zero N).symm⟩ | ⟨1, _⟩ => ⟨0, (mul_zero N).symm⟩⟩
  inv_mem' {g} hg := by
    have hpol := (polarizedUnitarySubgroup (RingHom.id ℤ)
      (toGL3Gram hyperbolicGram21Int)).inv_mem hg.1
    have hrec := polarized_offDiag_reciprocity hyperbolicGram21Int hg.1
    have hrec_inv := polarized_offDiag_reciprocity hyperbolicGram21Int hpol
    have hr0 : upperRightVec (g⁻¹).1 0 = lowerLeftRow g.1 1 := by
      simpa [hyperbolicGram21Int, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hrec 0
    have hr1 : upperRightVec (g⁻¹).1 1 = lowerLeftRow g.1 0 := by
      simpa [hyperbolicGram21Int, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hrec 1
    have hl0 : upperRightVec g.1 1 = lowerLeftRow (g⁻¹).1 0 := by
      simpa [inv_inv, hyperbolicGram21Int, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hrec_inv 1
    have hl1 : upperRightVec g.1 0 = lowerLeftRow (g⁻¹).1 1 := by
      simpa [inv_inv, hyperbolicGram21Int, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hrec_inv 0
    exact ⟨hpol,
      fun | ⟨0, _⟩ => Eq.mp (congrArg (N ∣ ·) hr0.symm) (hg.2.2 1)
          | ⟨1, _⟩ => Eq.mp (congrArg (N ∣ ·) hr1.symm) (hg.2.2 0),
      fun | ⟨0, _⟩ => Eq.mp (congrArg (N ∣ ·) hl0) (hg.2.1 1)
          | ⟨1, _⟩ => Eq.mp (congrArg (N ∣ ·) hl1) (hg.2.1 0)⟩
/-- Membership characterization for `polarizedCongSubgroup N`. -/
@[scoped simp] theorem mem_polarizedCongSubgroup_iff {N : ℤ}
    {g : Matrix.GeneralLinearGroup (Fin 3) ℤ} :
    g ∈ polarizedCongSubgroup N ↔
      IsPolarizedUnitary3 (RingHom.id ℤ) (toGL3Gram hyperbolicGram21Int) g ∧
        (∀ i : Fin 2, N ∣ upperRightVec g.1 i) ∧ (∀ j : Fin 2, N ∣ lowerLeftRow g.1 j) := Iff.rfl
/-- Separating diagonal involution `diag(-1, -1, 1)` inside `polarizedCongSubgroup N`. -/
def sepElemCong (N : ℤ) : polarizedCongSubgroup N :=
  ⟨{ val := fromBlock21 (-1) 0 0 1, inv := fromBlock21 (-1) 0 0 1
     val_inv := by decide, inv_val := by decide },
   ⟨(by decide : fromBlock21 (-1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 1 *
        (toGL3Gram hyperbolicGram21Int).1 *
        conjTransposeMap (RingHom.id ℤ) (fromBlock21 (-1) 0 0 1) =
        (toGL3Gram hyperbolicGram21Int).1),
    fun | ⟨0, _⟩ => ⟨0, (mul_zero N).symm⟩ | ⟨1, _⟩ => ⟨0, (mul_zero N).symm⟩,
    fun | ⟨0, _⟩ => ⟨0, (mul_zero N).symm⟩ | ⟨1, _⟩ => ⟨0, (mul_zero N).symm⟩⟩⟩
/-- Coordinate-swap involution `[[0, 1, 0], [1, 0, 0], [0, 0, 1]]` in `polarizedCongSubgroup N`. -/
def swapElemCong (N : ℤ) : polarizedCongSubgroup N :=
  ⟨toGL3Gram hyperbolicGram21Int,
   ⟨(by decide : (toGL3Gram hyperbolicGram21Int).1 * (toGL3Gram hyperbolicGram21Int).1 *
        conjTransposeMap (RingHom.id ℤ) (toGL3Gram hyperbolicGram21Int).1 =
        (toGL3Gram hyperbolicGram21Int).1),
    fun | ⟨0, _⟩ => ⟨0, (mul_zero N).symm⟩ | ⟨1, _⟩ => ⟨0, (mul_zero N).symm⟩,
    fun | ⟨0, _⟩ => ⟨0, (mul_zero N).symm⟩ | ⟨1, _⟩ => ⟨0, (mul_zero N).symm⟩⟩⟩
private theorem toGL3Gram_hyp_eq :
    (toGL3Gram hyperbolicGram21Int).1 = Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] := by
  decide
/-- Polarized `3 × 3` Eichler transvection matrix `[[1, -2s², 2s], [0, 1, 0], [0, -2s, 1]]`. -/
def eichlerMat3 (s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, -2 * s ^ 2, 2 * s], ![0, 1, 0], ![0, -2 * s, 1]]
/-- Multiplicative inverse and hyperbolic polarization laws for `eichlerMat3 s`. -/
theorem eichlerMat3_unit_and_polarized (s : ℤ) :
    eichlerMat3 s * eichlerMat3 (-s) = 1 ∧
      eichlerMat3 s * (toGL3Gram hyperbolicGram21Int).1 *
        conjTransposeMap (RingHom.id ℤ) (eichlerMat3 s) = (toGL3Gram hyperbolicGram21Int).1 := by
  refine ⟨mat3_ext (by simp [eichlerMat3, mat3_mul_val]) ?_ (by simp [eichlerMat3, mat3_mul_val])
    (by simp [eichlerMat3, mat3_mul_val]) (by simp [eichlerMat3, mat3_mul_val])
    (by simp [eichlerMat3, mat3_mul_val]) (by simp [eichlerMat3, mat3_mul_val])
    (by simp [eichlerMat3, mat3_mul_val]) (by simp [eichlerMat3, mat3_mul_val]), ?_⟩
  · simp [eichlerMat3, mat3_mul_val]
    ring
  · rw [toGL3Gram_hyp_eq]
    have hct : conjTransposeMap (RingHom.id ℤ) (eichlerMat3 s) = (eichlerMat3 s).transpose := rfl
    rw [hct]
    refine mat3_ext ?_ (by simp [eichlerMat3, mat3_mul_val]) (by simp [eichlerMat3, mat3_mul_val])
      (by simp [eichlerMat3, mat3_mul_val]) (by simp [eichlerMat3, mat3_mul_val])
      (by simp [eichlerMat3, mat3_mul_val]) (by simp [eichlerMat3, mat3_mul_val])
      (by simp [eichlerMat3, mat3_mul_val]) (by simp [eichlerMat3, mat3_mul_val])
    simp [eichlerMat3, mat3_mul_val]
    ring
/-- Upper Eichler transvection `eichlerMat3 N` inside `polarizedCongSubgroup N`. -/
def upperEichlerCong (N : ℤ) : polarizedCongSubgroup N :=
  ⟨{ val := eichlerMat3 N, inv := eichlerMat3 (-N), val_inv := (eichlerMat3_unit_and_polarized N).1
     inv_val := by simpa only [neg_neg] using (eichlerMat3_unit_and_polarized (-N)).1 },
   ⟨(eichlerMat3_unit_and_polarized N).2,
    fun | ⟨0, _⟩ => ⟨2, mul_comm 2 N⟩ | ⟨1, _⟩ => ⟨0, (mul_zero N).symm⟩,
    fun | ⟨0, _⟩ => ⟨0, (mul_zero N).symm⟩ | ⟨1, _⟩ => ⟨-2, by
        change -2 * N = N * (-2)
        ring⟩⟩⟩
/-- Lower Eichler transvection `swapElemCong N * upperEichlerCong N * swapElemCong N`. -/
def lowerEichlerCong (N : ℤ) : polarizedCongSubgroup N :=
  swapElemCong N * upperEichlerCong N * swapElemCong N
private theorem mulVec_eq_vec3 {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (x y : Fin 3 → R) (h0 : M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2 = y 0)
    (h1 : M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2 = y 1)
    (h2 : M 2 0 * x 0 + M 2 1 * x 1 + M 2 2 * x 2 = y 2) : M.mulVec x = y :=
  vec3_ext (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h0)
    (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h1)
    (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h2)
/-- **Generic Irreducibility over `ℚ`** of `polarizedCongSubgroup N` for every `N ≠ 0`. -/
theorem isIrreducibleVec3_polarizedCongSubgroup {N : ℤ} (hN : N ≠ 0) :
    IsIrreducibleVec3 (fun g : polarizedCongSubgroup N ↦ g.1.1.map (Int.castRingHom ℚ)) := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun y _ ↦ ?_)
    obtain ⟨x, hxW, hx0⟩ : ∃ x ∈ W, x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hbot (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℚ).mpr (hall x hx))
    let ρQ := fun g : polarizedCongSubgroup N ↦ g.1.1.map (Int.castRingHom ℚ)
    let e₁ : Fin 3 → ℚ := fromCol21 ![1, 0] 0
    let e₂ : Fin 3 → ℚ := fromCol21 ![0, 1] 0
    let e₃ : Fin 3 → ℚ := fromCol21 0 1
    have hsw_mv (w : Fin 3 → ℚ) : (ρQ (swapElemCong N)).mulVec w = fromCol21 ![w 1, w 0] (w 2) :=
      mulVec_eq_vec3 _ _ _ (by simp [ρQ, swapElemCong, toGL3Gram_hyp_eq, fromCol21])
        (by simp [ρQ, swapElemCong, toGL3Gram_hyp_eq, fromCol21])
        (by simp [ρQ, swapElemCong, toGL3Gram_hyp_eq, fromCol21])
    have hproj3 (w : Fin 3 → ℚ) (hw : w ∈ W) : fromCol21 (0 : Fin 2 → ℚ) (w 2) ∈ W := by
      have hp := W.smul_mem (2⁻¹ : ℚ) (W.add_mem hw (hW (sepElemCong N) w hw))
      have hmul : (ρQ (sepElemCong N)).mulVec w = fromCol21 (-![w 0, w 1]) (w 2) :=
        mulVec_eq_vec3 _ _ _ (by simp [ρQ, sepElemCong, fromBlock21, fromCol21])
          (by simp [ρQ, sepElemCong, fromBlock21, fromCol21])
          (by simp [ρQ, sepElemCong, fromBlock21, fromCol21])
      rwa [hmul, (vec3_ext (by simp [fromCol21]) (by simp [fromCol21]) (by
        simp only [Pi.smul_apply, Pi.add_apply, fromCol21_two, smul_eq_mul]
        ring) : (2⁻¹ : ℚ) • (w + fromCol21 (-![w 0, w 1]) (w 2)) = fromCol21 0 (w 2))] at hp
    have hN20 : (2 * (N : ℚ)) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hN)
    have hnN20 : (-2 * (N : ℚ)) ≠ 0 := fun h0 ↦ hN20 (by linear_combination -h0)
    have he3_of_c1 (z : Fin 3 → ℚ) (hzW : z ∈ W) (hz2 : z 2 = 0) (hz1 : z 1 ≠ 0) : e₃ ∈ W := by
      have hp := W.smul_mem (-2 * (N : ℚ) * z 1)⁻¹ (hproj3 _ (hW (upperEichlerCong N) z hzW))
      have hval : ((ρQ (upperEichlerCong N)).mulVec z) 2 = -2 * (N : ℚ) * z 1 := by
        simp [ρQ, upperEichlerCong, eichlerMat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hz2]
      rwa [(vec3_ext (by simp [e₃, fromCol21]) (by simp [e₃, fromCol21]) (by
        dsimp only [e₃]
        rw [Pi.smul_apply, fromCol21_two, fromCol21_two, hval, smul_eq_mul,
          inv_mul_cancel₀ (mul_ne_zero hnN20 hz1)]) :
        (-2 * (N : ℚ) * z 1)⁻¹ • fromCol21 0 (((ρQ (upperEichlerCong N)).mulVec z) 2) = e₃)] at hp
    have he3 : e₃ ∈ W := by
      by_cases hx2 : x 2 ≠ 0
      · have hp := W.smul_mem (x 2)⁻¹ (hproj3 x hxW)
        rwa [(vec3_ext (by simp [e₃, fromCol21]) (by simp [e₃, fromCol21]) (by
          dsimp only [e₃]
          rw [Pi.smul_apply, fromCol21_two, fromCol21_two, smul_eq_mul, inv_mul_cancel₀ hx2]) :
          (x 2)⁻¹ • fromCol21 (0 : Fin 2 → ℚ) (x 2) = e₃)] at hp
      · push Not at hx2
        by_cases hx1 : x 1 ≠ 0
        · exact he3_of_c1 x hxW hx2 hx1
        · push Not at hx1
          exact he3_of_c1 _ (hW (swapElemCong N) x hxW) (by rw [hsw_mv, fromCol21_two, hx2]) (by
            rw [hsw_mv]
            simpa [fromCol21] using fun h0 ↦ hx0 (vec3_ext h0 hx1 hx2))
    have he1 : e₁ ∈ W := by
      have hp := W.smul_mem (2 * (N : ℚ))⁻¹ (W.sub_mem (hW (upperEichlerCong N) e₃ he3) he3)
      have hmul : (ρQ (upperEichlerCong N)).mulVec e₃ = fromCol21 ![2 * (N : ℚ), 0] 1 :=
        mulVec_eq_vec3 _ _ _ (by simp [ρQ, upperEichlerCong, eichlerMat3, e₃, fromCol21])
          (by simp [ρQ, upperEichlerCong, eichlerMat3, e₃, fromCol21])
          (by simp [ρQ, upperEichlerCong, eichlerMat3, e₃, fromCol21])
      have heq : (2 * (N : ℚ))⁻¹ • ((ρQ (upperEichlerCong N)).mulVec e₃ - e₃) = e₁ := by
        rw [hmul]
        refine vec3_ext ?_ (by simp [e₁, e₃, fromCol21]) (by simp [e₁, e₃, fromCol21])
        change (2 * (N : ℚ))⁻¹ * (2 * (N : ℚ) - 0) = 1
        rw [sub_zero, inv_mul_cancel₀ hN20]
      rwa [heq] at hp
    have he2 : e₂ ∈ W := by
      have hs := hW (swapElemCong N) e₁ he1
      rwa [hsw_mv, (vec3_ext rfl rfl rfl : fromCol21 ![e₁ 1, e₁ 0] (e₁ 2) = e₂)] at hs
    rw [(vec3_ext (by simp [e₁, e₂, e₃, fromCol21]) (by simp [e₁, e₂, e₃, fromCol21])
      (by simp [e₁, e₂, e₃, fromCol21]) : y = y 0 • e₁ + y 1 • e₂ + y 2 • e₃)]
    exact W.add_mem (W.add_mem (W.smul_mem (y 0) he1) (W.smul_mem (y 1) he2))
      (W.smul_mem (y 2) he3)
/-- Rescaled Ribet–Urban lattice representation of `polarizedCongSubgroup (p ^ m)` over `ℤ`. -/
noncomputable def congRibetRep (p : ℤ) (m : ℕ) :
    RibetLatticeRep (polarizedCongSubgroup (p ^ m)) ℤ :=
  { unif := p, depth := m, shift := m, diagTwo := fun g ↦ topLeftBlock g.1.1,
    upperCol := fun g i ↦ (g.2.2.1 i).choose, lowerRow := fun g ↦ lowerLeftRow g.1.1,
    diagOne := fun g ↦ bottomRightScalar g.1.1 }
/-- First closed ground producer for `RibetLatticeRep` (`ϖ = 3, m = 2, k = 2` over `ℤ`). -/
noncomputable def ribetGroundRepMod9 : RibetLatticeRep (polarizedCongSubgroup 9) ℤ :=
  congRibetRep 3 2
/-- Second closed ground producer for `RibetLatticeRep` (`ϖ = 5, m = 2, k = 2` over `ℤ`). -/
noncomputable def ribetGroundRepMod25 : RibetLatticeRep (polarizedCongSubgroup 25) ℤ :=
  congRibetRep 5 2
private theorem mul_upperCol_cong (p : ℤ) (m : ℕ) (g : polarizedCongSubgroup (p ^ m))
    (i : Fin 2) : p ^ m * (congRibetRep p m).upperCol g i = upperRightVec g.1.1 i :=
  (g.2.2.1 i).choose_spec.symm
private theorem shifted_intertwine_cong (p : ℤ) (m : ℕ) (g : polarizedCongSubgroup (p ^ m)) :
    shiftedMatrix (congRibetRep p m) g * upperBlock21 1 0 (p ^ m) =
      upperBlock21 1 0 (p ^ m) * g.1.1 := by
  conv_rhs => rw [← fromBlock21_eta g.1.1]
  rw [shiftedMatrix, congRibetRep, upperBlock21, fromBlock21_mul, fromBlock21_mul]
  exact mat3_ext (by simp [fromBlock21, rankOneOuter]) (by simp [fromBlock21, rankOneOuter])
    (by simpa [fromBlock21, congRibetRep] using mul_upperCol_cong p m g 0)
    (by simp [fromBlock21, rankOneOuter]) (by simp [fromBlock21, rankOneOuter])
    (by simpa [fromBlock21, congRibetRep] using mul_upperCol_cong p m g 1)
    (by simp [fromBlock21]) (by simp [fromBlock21])
    (by simp [fromBlock21, offDiagPairing, mul_comm])
private theorem mul_diag_right_inj {N : ℤ} (hN : N ≠ 0) {X Y : Matrix (Fin 3) (Fin 3) ℤ}
    (hXY : X * upperBlock21 1 0 N = Y * upperBlock21 1 0 N) : X = Y := by
  conv_lhs at hXY => rw [← fromBlock21_eta X]
  conv_rhs at hXY => rw [← fromBlock21_eta Y]
  rw [upperBlock21, fromBlock21_mul, fromBlock21_mul] at hXY
  have hA := congrArg topLeftBlock hXY
  have hU := congrArg upperRightVec hXY
  have hL := congrArg lowerLeftRow hXY
  have hD := congrArg bottomRightScalar hXY
  simp only [topLeftBlock_fromBlock21, upperRightVec_fromBlock21, lowerLeftRow_fromBlock21,
    bottomRightScalar_fromBlock21, mul_one, Matrix.mulVec_zero, zero_add, Matrix.vecMul_one,
    smul_zero, add_zero, offDiagPairing, Pi.zero_apply, mul_zero] at hA hU hL hD
  rw [(mat2_ext (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _) :
      rankOneOuter (upperRightVec X) (0 : Fin 2 → ℤ) = 0),
    (mat2_ext (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _) :
      rankOneOuter (upperRightVec Y) (0 : Fin 2 → ℤ) = 0), add_zero, add_zero] at hA
  rw [← fromBlock21_eta X, ← fromBlock21_eta Y, hA, hL, mul_right_cancel₀ hN hD,
    vec2_ext (mul_left_cancel₀ hN (congrFun hU 0)) (mul_left_cancel₀ hN (congrFun hU 1))]
/-- Every `congRibetRep p m` with `p ^ m ≠ 0` satisfies `IsRibetMultiplicative`. -/
theorem isRibetMultiplicative_congRibetRep {p : ℤ} {m : ℕ} (hpm : p ^ m ≠ 0) :
    IsRibetMultiplicative (congRibetRep p m) :=
  ⟨mul_diag_right_inj hpm (by
      rw [shifted_intertwine_cong p m 1]
      simp only [Subgroup.coe_one, Units.val_one, mul_one, one_mul]),
   fun g h ↦ mul_diag_right_inj hpm (by
      rw [shifted_intertwine_cong p m (g * h), mul_assoc, shifted_intertwine_cong p m h,
        ← mul_assoc, shifted_intertwine_cong p m g, mul_assoc, Subgroup.coe_mul, Units.val_mul])⟩
/-- Both `ribetGroundRepMod9` and `ribetGroundRepMod25` satisfy `IsRibetMultiplicative`. -/
theorem isRibetMultiplicative_ground9_and_25 :
    IsRibetMultiplicative ribetGroundRepMod9 ∧ IsRibetMultiplicative ribetGroundRepMod25 :=
  ⟨isRibetMultiplicative_congRibetRep (by decide), isRibetMultiplicative_congRibetRep (by decide)⟩
/-- Closed ground theorem exercising parameter fields of `ribetGroundRepMod9`. -/
theorem ribetGroundRepMod9_param_fields :
    ribetGroundRepMod9.unif = 3 ∧ ribetGroundRepMod9.depth = 2 ∧
      ribetGroundRepMod9.shift = 2 ∧ ribetGroundRepMod9.upperCol (upperEichlerCong 9) 0 = 2 :=
  ⟨rfl, rfl, rfl, mul_left_cancel₀ (by decide : (3 : ℤ) ^ 2 ≠ 0)
    ((mul_upperCol_cong 3 2 (upperEichlerCong 9) 0).trans (by decide))⟩
/-- Closed ground theorem exercising block fields of `ribetGroundRepMod9` and `ribetGroundRepMod25`.
-/
theorem ribetGroundRepMod9_and_25_block_fields :
    ribetGroundRepMod9.diagTwo (swapElemCong 9) 0 1 = 1 ∧
      ribetGroundRepMod9.lowerRow (lowerEichlerCong 9) 0 = -18 ∧
      ribetGroundRepMod9.diagOne (sepElemCong 9) = 1 ∧
      ribetGroundRepMod25.upperCol (upperEichlerCong 25) 0 = 2 :=
  ⟨by decide, by decide, rfl, mul_left_cancel₀ (by decide : (5 : ℤ) ^ 2 ≠ 0)
    ((mul_upperCol_cong 5 2 (upperEichlerCong 25) 0).trans (by decide))⟩
/-- First closed ground producer for `UpperExtRep21`: mod-`9` Ribet–Urban extension. -/
noncomputable def upperGroundExtMod9 : UpperExtRep21 (polarizedCongSubgroup 9) (ZMod 9) :=
  modReduction ribetGroundRepMod9 (Int.castRingHom (ZMod 9))
/-- Second closed ground producer for `UpperExtRep21`: mod-`25` Ribet–Urban extension. -/
noncomputable def upperGroundExtMod25 : UpperExtRep21 (polarizedCongSubgroup 25) (ZMod 25) :=
  modReduction ribetGroundRepMod25 (Int.castRingHom (ZMod 25))
/-- First closed ground producer for `LowerExtRep21`: contragredient mod-`9` lower extension. -/
noncomputable def lowerGroundExtMod9 : LowerExtRep21 (polarizedCongSubgroup 9) (ZMod 9) :=
  contragredientLowerExt (RingHom.id (ZMod 9)) upperGroundExtMod9
/-- Second closed ground producer for `LowerExtRep21`: contragredient mod-`25` lower extension. -/
noncomputable def lowerGroundExtMod25 : LowerExtRep21 (polarizedCongSubgroup 25) (ZMod 25) :=
  contragredientLowerExt (RingHom.id (ZMod 25)) upperGroundExtMod25
/-- Closed ground theorem exercising `repTwo`, `cocycleVec`, and `charOne` of `UpperExtRep21`. -/
theorem upperGroundExt_fields :
    upperGroundExtMod9.repTwo (sepElemCong 9) 0 0 = -1 ∧
      upperGroundExtMod9.cocycleVec (upperEichlerCong 9) 0 = 2 ∧
      upperGroundExtMod9.charOne (sepElemCong 9) = 1 ∧
      upperGroundExtMod25.cocycleVec (upperEichlerCong 25) 0 = 2 :=
  ⟨by simp [upperGroundExtMod9, modReduction, ribetGroundRepMod9, congRibetRep, sepElemCong],
    by simpa [upperGroundExtMod9, modReduction] using
      congrArg (Int.castRingHom (ZMod 9)) ribetGroundRepMod9_param_fields.2.2.2, rfl,
    by simpa [upperGroundExtMod25, modReduction] using
      congrArg (Int.castRingHom (ZMod 25)) ribetGroundRepMod9_and_25_block_fields.2.2.2⟩
/-- Closed ground theorem exercising `repTwo`, `cocycleRow`, and `charOne` of `LowerExtRep21`. -/
theorem lowerGroundExt_fields :
    lowerGroundExtMod9.repTwo (sepElemCong 9) 0 0 = -1 ∧
      lowerGroundExtMod9.cocycleRow (upperEichlerCong 9)⁻¹ 0 = 2 ∧
      lowerGroundExtMod9.charOne (sepElemCong 9) = 1 ∧
      lowerGroundExtMod25.cocycleRow (upperEichlerCong 25)⁻¹ 0 = 2 := by
  have hsinv : (sepElemCong 9)⁻¹ = sepElemCong 9 := Subtype.ext (Units.ext rfl)
  exact ⟨(congrArg (fun g ↦ upperGroundExtMod9.repTwo g 0 0) hsinv).trans upperGroundExt_fields.1,
    (congrArg (fun g ↦ upperGroundExtMod9.cocycleVec g 0) (inv_inv _)).trans
      upperGroundExt_fields.2.1,
    (congrArg upperGroundExtMod9.charOne hsinv).trans upperGroundExt_fields.2.2.1,
    (congrArg (fun g ↦ upperGroundExtMod25.cocycleVec g 0) (inv_inv _)).trans
      upperGroundExt_fields.2.2.2⟩
private theorem freeCyclic_congRibetRep_mod {p : ℤ} {m k : ℕ} (hpm : p ^ m ≠ 0)
    (hk : Int.castRingHom (ZMod k) ((congRibetRep p m).unif ^ (congRibetRep p m).depth) = 0)
    (h1 : (1 : ZMod k) ≠ 0) (h2 : IsUnit (2 : ZMod k)) :
    ¬ IsCoboundaryExt (modReduction (congRibetRep p m) (Int.castRingHom (ZMod k))) ∧
      ∀ r : ZMod k, r • extCohomologyClass
        (modReduction (congRibetRep p m) (Int.castRingHom (ZMod k)))
        (isBimoduleCocycle_of_isUpperExtHom
          (isUpperExtHom_modReduction (isRibetMultiplicative_congRibetRep hpm) hk)) = 0 ↔
        r = 0 := by
  have hs0 : (modReduction (congRibetRep p m) (Int.castRingHom (ZMod k))).cocycleVec
      (sepElemCong (p ^ m)) = 0 := funext fun i ↦ by
    have hi : (congRibetRep p m).upperCol (sepElemCong (p ^ m)) i = 0 :=
      mul_left_cancel₀ hpm (((mul_upperCol_cong p m (sepElemCong (p ^ m)) i).trans
        (congrFun (upperRightVec_fromBlock21 (-1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 1) i)).trans
        (mul_zero (p ^ m)).symm)
    exact (congrArg (Int.castRingHom (ZMod k)) hi).trans (map_zero _)
  have hdet : (((modReduction (congRibetRep p m) (Int.castRingHom (ZMod k))).repTwo
      (sepElemCong (p ^ m)) - Matrix.scalar (Fin 2) ((modReduction (congRibetRep p m)
        (Int.castRingHom (ZMod k))).charOne (sepElemCong (p ^ m)))).det) = (2 : ZMod k) * 2 := by
    rw [Matrix.det_fin_two]
    simp only [modReduction, congRibetRep, sepElemCong, topLeftBlock_fromBlock21,
      bottomRightScalar_fromBlock21, Matrix.sub_apply, Matrix.map_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply]
    norm_num
  have hu2 : (modReduction (congRibetRep p m) (Int.castRingHom (ZMod k))).cocycleVec
      (upperEichlerCong (p ^ m)) 0 = (2 : ZMod k) := by
    have hc : (congRibetRep p m).upperCol (upperEichlerCong (p ^ m)) 0 = 2 :=
      mul_left_cancel₀ hpm ((mul_upperCol_cong p m (upperEichlerCong (p ^ m)) 0).trans
        (mul_comm 2 (p ^ m)))
    simpa [modReduction] using congrArg (Int.castRingHom (ZMod k)) hc
  have hfree := ribet_urban_freeCyclic_of_sep (isRibetMultiplicative_congRibetRep hpm) hk
    (sepElemCong (p ^ m)) (upperEichlerCong (p ^ m)) 0 (hdet ▸ h2.mul h2) hs0 (hu2 ▸ h2)
  exact ⟨fun hcob ↦ h1 ((hfree.2 1).mp ((one_smul (ZMod k) _).trans
    ((extCohomologyClass_eq_zero_iff _).mpr hcob))), hfree.2⟩
/-- Ground saturation of `ribetGroundRepMod9` and multiplicativity of lower ground extensions. -/
theorem isUnipotentSaturated_ribetGroundRepMod9 :
    IsUnipotentSaturated ribetGroundRepMod9 ∧
      IsLowerExtHom lowerGroundExtMod9 ∧ IsLowerExtHom lowerGroundExtMod25 :=
  ⟨isUnipotentSaturated_of_not_coboundary_mod (π := Int.castRingHom (ZMod 3))
      (by decide : ((3 : ℤ) : ZMod 3) = 0)
      (freeCyclic_congRibetRep_mod (p := 3) (m := 2) (k := 3) (by decide)
        (by decide : ((9 : ℤ) : ZMod 3) = 0) (by decide) ⟨⟨2, 2, by decide, by decide⟩, rfl⟩).1,
    isLowerExtHom_contragredientLowerExt _ (isUpperExtHom_modReduction
      isRibetMultiplicative_ground9_and_25.1 (by decide : ((9 : ℤ) : ZMod 9) = 0)),
    isLowerExtHom_contragredientLowerExt _ (isUpperExtHom_modReduction
      isRibetMultiplicative_ground9_and_25.2 (by decide : ((25 : ℤ) : ZMod 25) = 0))⟩
/-- **Exact Torsion Order `9` Theorem** for `upperGroundExtMod9` and `lowerGroundExtMod9`. -/
theorem exact_order_mod9_upperGroundExt :
    (∀ m : ℕ, m • extCohomologyClass upperGroundExtMod9
      (isBimoduleCocycle_of_isUpperExtHom (isUpperExtHom_modReduction
        isRibetMultiplicative_ground9_and_25.1 (by decide : ((9 : ℤ) : ZMod 9) = 0))) = 0 ↔ 9 ∣ m) ∧
      ¬ IsCoboundaryExt upperGroundExtMod9 ∧ ¬ IsCoboundaryLowerExt lowerGroundExtMod9 := by
  have hf := freeCyclic_congRibetRep_mod (p := 3) (m := 2) (k := 9) (by decide)
    (by decide : ((9 : ℤ) : ZMod 9) = 0) (by decide) ⟨⟨2, 5, by decide, by decide⟩, rfl⟩
  refine ⟨fun m ↦ ?_, hf.1,
    fun h ↦ hf.1 ((isCoboundaryLowerExt_contragredient_iff isRingInvolution_id _).mp h)⟩
  change m • extCohomologyClass (modReduction (congRibetRep 3 2) (Int.castRingHom (ZMod 9))) _ =
    0 ↔ 9 ∣ m
  rw [← Nat.cast_smul_eq_nsmul (ZMod 9) m, hf.2 (m : ZMod 9), ZMod.natCast_eq_zero_iff]
/-- **Exact Torsion Order `25` Theorem** for `upperGroundExtMod25` and `lowerGroundExtMod25`. -/
theorem exact_order_mod25_upperGroundExt :
    (∀ m : ℕ, m • extCohomologyClass upperGroundExtMod25
      (isBimoduleCocycle_of_isUpperExtHom (isUpperExtHom_modReduction
        isRibetMultiplicative_ground9_and_25.2 (by decide : ((25 : ℤ) : ZMod 25) = 0))) = 0 ↔
        25 ∣ m) ∧
      ¬ IsCoboundaryExt upperGroundExtMod25 ∧ ¬ IsCoboundaryLowerExt lowerGroundExtMod25 := by
  have hf := freeCyclic_congRibetRep_mod (p := 5) (m := 2) (k := 25) (by decide)
    (by decide : ((25 : ℤ) : ZMod 25) = 0) (by decide) ⟨⟨2, 13, by decide, by decide⟩, rfl⟩
  refine ⟨fun m ↦ ?_, hf.1,
    fun h ↦ hf.1 ((isCoboundaryLowerExt_contragredient_iff isRingInvolution_id _).mp h)⟩
  change m • extCohomologyClass (modReduction (congRibetRep 5 2) (Int.castRingHom (ZMod 25))) _ =
    0 ↔ 25 ∣ m
  rw [← Nat.cast_smul_eq_nsmul (ZMod 25) m, hf.2 (m : ZMod 25), ZMod.natCast_eq_zero_iff]
end GroundRealizations
/-! ### 6. Sharpness Counterexamples -/
section Sharpness
/-- Closed block-diagonal `RibetLatticeRep` with vanishing `upperCol` (`B = 0`) over `ℤ`. -/
def blockDiagonalSharpRep : RibetLatticeRep (polarizedCongSubgroup 9) ℤ :=
  { unif := 3, depth := 2, shift := 2, diagTwo := fun g ↦ topLeftBlock g.1.1,
    upperCol := fun _ ↦ 0, lowerRow := fun _ ↦ 0, diagOne := fun g ↦ bottomRightScalar g.1.1 }
/-- **Sharpness Theorem 1**: vanishing off-diagonal coupling forces split coboundaries. -/
theorem sharp_blockDiagonal_coboundary {G R S : Type*} [CommRing R] [CommRing S]
    (P : RibetLatticeRep G R) (π : R →+* S) (h0 : P.upperCol = 0) :
    IsCoboundaryExt (modReduction P π) ∧
      IsCoboundaryExt (modReduction blockDiagonalSharpRep (Int.castRingHom (ZMod 9))) ∧
      IsCoboundaryLowerExt (contragredientLowerExt (RingHom.id (ZMod 9))
        (modReduction blockDiagonalSharpRep (Int.castRingHom (ZMod 9)))) ∧
      ¬ IsIrreducibleVec3 (fun g : polarizedCongSubgroup 9 ↦
        (shiftedMatrix blockDiagonalSharpRep g).map (Int.castRingHom ℚ)) := by
  have hbd : IsCoboundaryExt (modReduction blockDiagonalSharpRep (Int.castRingHom (ZMod 9))) :=
    ⟨0, fun _ ↦ vec2_ext (by simp [modReduction, blockDiagonalSharpRep])
      (by simp [modReduction, blockDiagonalSharpRep])⟩
  refine ⟨⟨0, fun _ ↦ vec2_ext (by simp [modReduction, h0]) (by simp [modReduction, h0])⟩, hbd,
    (isCoboundaryLowerExt_contragredient_iff isRingInvolution_id _).mpr hbd, fun hirr ↦ ?_⟩
  obtain ⟨⟨g, hg⟩, _⟩ := exists_offDiag_ne_zero_of_irreducible hirr
  exact hg (vec2_ext (by simp [upperRightVec, blockDiagonalSharpRep, shiftedMatrix, fromBlock21])
    (by simp [upperRightVec, blockDiagonalSharpRep, shiftedMatrix, fromBlock21]))
/-- Closed `(2, 1)` extension over `(Multiplicative (ZMod 2), ZMod 9)` with scalar overlap. -/
def scalarOverlapSharpExt9 : UpperExtRep21 (Multiplicative (ZMod 2)) (ZMod 9) :=
  { repTwo := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = j then 1 else 0,
    cocycleVec := fun g ↦ if Multiplicative.toAdd g = 0 then 0 else ![-2, 0], charOne := fun _ ↦ 1 }
private theorem zmod2_forall {P : Multiplicative (ZMod 2) → Prop} (h0 : P (Multiplicative.ofAdd 0))
    (h1 : P (Multiplicative.ofAdd 1)) (g : Multiplicative (ZMod 2)) : P g := by
  fin_cases g
  · exact h0
  · exact h1
/-- **Sharpness Theorem 2**: scalar overlap yields coboundary killing and non-unique gauges. -/
theorem sharp_scalarOverlap_coboundary :
    IsCoboundaryExt scalarOverlapSharpExt9 ∧
      (∀ g : Multiplicative (ZMod 2), (scalarOverlapSharpExt9.repTwo g).mulVec ![0, 1] =
        scalarOverlapSharpExt9.charOne g • ![0, 1]) ∧
      coboundaryMap21 scalarOverlapSharpExt9.repTwo scalarOverlapSharpExt9.charOne ![1, 0] =
        scalarOverlapSharpExt9.cocycleVec ∧
      coboundaryMap21 scalarOverlapSharpExt9.repTwo scalarOverlapSharpExt9.charOne ![1, 1] =
        scalarOverlapSharpExt9.cocycleVec := by
  have hcb1 : coboundaryMap21 scalarOverlapSharpExt9.repTwo scalarOverlapSharpExt9.charOne ![1, 0] =
      scalarOverlapSharpExt9.cocycleVec := funext (zmod2_forall (by decide) (by decide))
  exact ⟨⟨![1, 0], fun g ↦ (congrFun hcb1 g).symm⟩, zmod2_forall (by decide) (by decide), hcb1,
    funext (zmod2_forall (by decide) (by decide))⟩
/-- Closed depth-`1` (`3 ^ 1 = 3 < 9`) extension reduced into `ZMod 9` via its `3`-socle. -/
noncomputable def depthOneScaledExt9 : UpperExtRep21 (polarizedCongSubgroup 9) (ZMod 9) :=
  { repTwo := upperGroundExtMod9.repTwo, charOne := upperGroundExtMod9.charOne,
    cocycleVec := fun g ↦ (3 : ZMod 9) • upperGroundExtMod9.cocycleVec g }
/-- **Sharpness Theorem 3**: congruence depth `1 < 2` fails to yield an order-`9` cocycle. -/
theorem sharp_insufficient_congruence_depth :
    (∃ hc : IsBimoduleCocycle depthOneScaledExt9,
      extCohomologyClass depthOneScaledExt9 hc ≠ 0 ∧
        (3 : ℕ) • extCohomologyClass depthOneScaledExt9 hc = 0) ∧
      ((fromBlock21 (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![1, 0] 0 1 *
        fromBlock21 (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) 0 ![3, 0] 1 :
          Matrix (Fin 3) (Fin 3) (ZMod 9)) 0 0 ≠ 1) := by
  have hc9 : IsBimoduleCocycle upperGroundExtMod9 := isBimoduleCocycle_of_isUpperExtHom
    (isUpperExtHom_modReduction isRibetMultiplicative_ground9_and_25.1 (by decide))
  have hc3 : IsBimoduleCocycle depthOneScaledExt9 := (bimoduleCocycleSubmod
    upperGroundExtMod9.repTwo upperGroundExtMod9.charOne).smul_mem (3 : ZMod 9) hc9
  refine ⟨⟨hc3, fun h0 ↦ ?_, ?_⟩, by decide⟩
  · obtain ⟨v, hv⟩ := (extCohomologyClass_eq_zero_iff hc3).mp h0
    have h3z : (3 : ℕ) • extCohomologyClass upperGroundExtMod9 hc9 = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 9) 3]
      change (3 : ZMod 9) • extCohomologyProj upperGroundExtMod9.repTwo upperGroundExtMod9.charOne
        ⟨upperGroundExtMod9.cocycleVec, hc9⟩ = 0
      rw [← map_smul, extCohomologyProj, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact mem_coboundaryInCocycleSubmod_iff.mpr ⟨v, hv⟩
    exact (by decide : ¬ (9 ∣ 3)) ((exact_order_mod9_upperGroundExt.1 3).mp h3z)
  · change (3 : ℕ) • extCohomologyProj depthOneScaledExt9.repTwo depthOneScaledExt9.charOne
      ⟨depthOneScaledExt9.cocycleVec, hc3⟩ = 0
    rw [← map_nsmul, show (3 : ℕ) • (⟨depthOneScaledExt9.cocycleVec, hc3⟩ :
        bimoduleCocycleSubmod depthOneScaledExt9.repTwo depthOneScaledExt9.charOne) = 0 from
      Subtype.ext (funext fun g ↦ funext fun i ↦ by
        change (3 : ℕ) • ((3 : ZMod 9) • upperGroundExtMod9.cocycleVec g i) = 0
        rw [← Nat.cast_smul_eq_nsmul (ZMod 9) 3, ← mul_smul,
          (by decide : ((3 : ℕ) : ZMod 9) * 3 = 0), zero_smul]), map_zero]
end Sharpness
end NumberTheory.GaloisDeformation.RibetLatticeU3
