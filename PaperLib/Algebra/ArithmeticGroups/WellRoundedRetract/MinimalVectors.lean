module

public import PaperLib.LinearAlgebra.Matrix.IwasawaDecomposition
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Algebra.Module.Primitive

/-!
# Arithmetic Minima, Minimal Integer Vectors, and Hermite's Bound

This module develops positive-definite real quadratic forms on `ℤ^n`, the unit-determinant
positive-definite cone, and their right congruence actions by `SL(n, ℝ)` and `SL(n, ℤ)`
(Ash 1984, §1–2; Borel 1969, §1–2).

## Main declarations

* `unitDetPosDefCone`, `quadCongr`, `quadCongrSL`, `quadCongrSLZ`: unit-determinant
  positive-definite cone and right congruence actions `gᵀ Q g`, with transitivity
  (`mem_unitDetPosDefCone_iff_exists_sl`) and Iwasawa–Siegel coordinates
  (`exists_iwasawa_congr_of_mem_unitDetPosDefCone`).
* `intQuadVal`, `exists_pos_mul_sum_sq_le`, `finite_sublevel_intQuadVal`: integer quadratic
  evaluation, uniform Euclidean coercivity, and finiteness of integer sublevel sets.
* `arithMin`, `minimalIntVectors`, `minimalIntVectorsSLZEquiv`: arithmetic minimum and finite
  nonempty set of primitive minimal integer vectors.
* `arithMin_pow_le_hermite_mul_det`, `arithMin_sq_le_of_mem_unitDetPosDefCone`,
  `arithMin_le_rpow_of_mem_unitDetPosDefCone`, `arithMin_le_pow_of_mem_unitDetPosDefCone`,
  `finite_stabilizer_quadCongrSLZ`: Hermite's upper bound and finiteness of the arithmetic
  stabilizer in `SL(n, ℤ)`.
* `rot90SL2Z`, `hexForm2`, `degSemidefForm2`, `lowerShearSL2Z`: rank-`2` Euclidean and hexagonal
  Eisenstein witnesses and degenerate semidefinite counterexample.
-/

@[expose] public section

open scoped BigOperators Matrix MatrixGroups

namespace Algebra.ArithmeticGroups.MinimalVectors

/-! ### 1. Positive-definite unit-determinant cone and congruence actions -/

/-- The unit-determinant slice of `n × n` real symmetric positive-definite matrices. -/
def unitDetPosDefCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Q | Q.PosDef ∧ Q.det = 1}

@[scoped simp]
theorem mem_unitDetPosDefCone_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ unitDetPosDefCone n ↔ Q.PosDef ∧ Q.det = 1 :=
  Iff.rfl

/-- The identity matrix lies in `unitDetPosDefCone n` for every `n : ℕ`. -/
theorem one_mem_unitDetPosDefCone (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ unitDetPosDefCone n :=
  ⟨Matrix.PosDef.one, Matrix.det_one⟩

/-- The unit-determinant positive-definite cone is nonempty in every dimension. -/
theorem unitDetPosDefCone_nonempty (n : ℕ) : (unitDetPosDefCone n).Nonempty :=
  ⟨1, one_mem_unitDetPosDefCone n⟩

/-- Matrix inversion preserves `unitDetPosDefCone n`. -/
theorem inv_mem_unitDetPosDefCone {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ unitDetPosDefCone n) : Q⁻¹ ∈ unitDetPosDefCone n := by
  refine ⟨hQ.1.inv, ?_⟩
  rw [Matrix.det_nonsing_inv, hQ.2, Ring.inverse_one]

/-- Right congruence action `(g, Q) ↦ gᵀ * Q * g` on real `n × n` matrices. -/
def quadCongr {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  gᵀ * Q * g

@[scoped simp]
theorem quadCongr_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : quadCongr 1 Q = Q := by
  simp [quadCongr]

/-- Right-action law `quadCongr (g₁ * g₂) Q = quadCongr g₂ (quadCongr g₁ Q)`. -/
theorem quadCongr_mul {n : ℕ} (g₁ g₂ Q : Matrix (Fin n) (Fin n) ℝ) :
    quadCongr (g₁ * g₂) Q = quadCongr g₂ (quadCongr g₁ Q) := by
  simp [quadCongr, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Determinant scaling under `quadCongr`: `det (gᵀ Q g) = (det g)^2 * det Q`. -/
theorem det_quadCongr {n : ℕ} (g Q : Matrix (Fin n) (Fin n) ℝ) :
    (quadCongr g Q).det = g.det ^ 2 * Q.det := by
  rw [quadCongr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- Congruence by an invertible real matrix preserves and reflects `Matrix.PosDef`. -/
theorem posDef_quadCongr_iff_of_isUnit_det {n : ℕ} {g Q : Matrix (Fin n) (Fin n) ℝ}
    (hg : IsUnit g.det) : (quadCongr g Q).PosDef ↔ Q.PosDef := by
  have hgu : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).mpr hg
  have hstar : star g = gᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [quadCongr, ← hstar]
  exact Matrix.IsUnit.posDef_star_left_conjugate_iff hgu

/-- Congruence by an invertible real matrix preserves `Matrix.PosDef`. -/
theorem posDef_quadCongr_of_isUnit_det {n : ℕ} {g Q : Matrix (Fin n) (Fin n) ℝ}
    (hg : IsUnit g.det) (hQ : Q.PosDef) : (quadCongr g Q).PosDef :=
  (posDef_quadCongr_iff_of_isUnit_det hg).mpr hQ

/-- Right congruence action of `SL(n, ℝ)` on `n × n` real matrices. -/
def quadCongrSL {n : ℕ} (g : SL(n, ℝ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  quadCongr g.1 Q

@[scoped simp]
theorem quadCongrSL_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : quadCongrSL 1 Q = Q := by
  simp [quadCongrSL]

/-- Right-action law for `quadCongrSL`. -/
theorem quadCongrSL_mul {n : ℕ} (g₁ g₂ : SL(n, ℝ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadCongrSL (g₁ * g₂) Q = quadCongrSL g₂ (quadCongrSL g₁ Q) :=
  quadCongr_mul g₁.1 g₂.1 Q

@[scoped simp]
theorem quadCongrSL_inv_cancel {n : ℕ} (g : SL(n, ℝ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadCongrSL g⁻¹ (quadCongrSL g Q) = Q := by
  rw [← quadCongrSL_mul, mul_inv_cancel, quadCongrSL_one]

/-- `SL(n, ℝ)` congruence preserves determinants. -/
theorem det_quadCongrSL {n : ℕ} (g : SL(n, ℝ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (quadCongrSL g Q).det = Q.det := by
  rw [quadCongrSL, det_quadCongr, g.2, one_pow, one_mul]

/-- `SL(n, ℝ)` congruence preserves and reflects positive-definiteness. -/
theorem posDef_quadCongrSL_iff {n : ℕ} (g : SL(n, ℝ)) {Q : Matrix (Fin n) (Fin n) ℝ} :
    (quadCongrSL g Q).PosDef ↔ Q.PosDef := by
  refine posDef_quadCongr_iff_of_isUnit_det ?_
  rw [g.2]
  exact isUnit_one

/-- `SL(n, ℝ)` congruence preserves `unitDetPosDefCone n`. -/
theorem quadCongrSL_mem_unitDetPosDefCone {n : ℕ} (g : SL(n, ℝ))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ unitDetPosDefCone n) :
    quadCongrSL g Q ∈ unitDetPosDefCone n :=
  ⟨(posDef_quadCongrSL_iff g).mpr hQ.1, (det_quadCongrSL g Q).trans hQ.2⟩

/-- Right congruence action of the arithmetic group `SL(n, ℤ)` on real `n × n` matrices. -/
def quadCongrSLZ {n : ℕ} (γ : SL(n, ℤ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  quadCongr (γ.1.map Int.cast) Q

/-- `quadCongrSLZ` factors through the base-change homomorphism `SL(n, ℤ) →* SL(n, ℝ)`. -/
theorem quadCongrSLZ_eq_quadCongrSL {n : ℕ} (γ : SL(n, ℤ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadCongrSLZ γ Q = quadCongrSL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) Q :=
  rfl

@[scoped simp]
theorem quadCongrSLZ_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : quadCongrSLZ 1 Q = Q := by
  rw [quadCongrSLZ_eq_quadCongrSL, map_one, quadCongrSL_one]

/-- Right-action law for `quadCongrSLZ`. -/
theorem quadCongrSLZ_mul {n : ℕ} (γ₁ γ₂ : SL(n, ℤ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadCongrSLZ (γ₁ * γ₂) Q = quadCongrSLZ γ₂ (quadCongrSLZ γ₁ Q) := by
  rw [quadCongrSLZ_eq_quadCongrSL, map_mul, quadCongrSL_mul]
  rfl

@[scoped simp]
theorem quadCongrSLZ_inv_cancel {n : ℕ} (γ : SL(n, ℤ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadCongrSLZ γ⁻¹ (quadCongrSLZ γ Q) = Q := by
  rw [← quadCongrSLZ_mul, mul_inv_cancel, quadCongrSLZ_one]

/-- `SL(n, ℤ)` congruence preserves determinants. -/
theorem det_quadCongrSLZ {n : ℕ} (γ : SL(n, ℤ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (quadCongrSLZ γ Q).det = Q.det := by
  rw [quadCongrSLZ_eq_quadCongrSL, det_quadCongrSL]

/-- `SL(n, ℤ)` congruence preserves and reflects positive-definiteness. -/
theorem posDef_quadCongrSLZ_iff {n : ℕ} (γ : SL(n, ℤ)) {Q : Matrix (Fin n) (Fin n) ℝ} :
    (quadCongrSLZ γ Q).PosDef ↔ Q.PosDef := by
  rw [quadCongrSLZ_eq_quadCongrSL, posDef_quadCongrSL_iff]

/-- `SL(n, ℤ)` congruence preserves `unitDetPosDefCone n`. -/
theorem quadCongrSLZ_mem_unitDetPosDefCone {n : ℕ} (γ : SL(n, ℤ))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ unitDetPosDefCone n) :
    quadCongrSLZ γ Q ∈ unitDetPosDefCone n := by
  rw [quadCongrSLZ_eq_quadCongrSL]
  exact quadCongrSL_mem_unitDetPosDefCone (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) hQ

/-- **Transitivity from `1`**: `Q ∈ unitDetPosDefCone n` iff `Q = g.1ᵀ * g.1` for `g : SL(n, ℝ)`. -/
theorem mem_unitDetPosDefCone_iff_exists_sl {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ unitDetPosDefCone n ↔ ∃ g : SL(n, ℝ), g.1ᵀ * g.1 = Q := by
  open scoped MatrixOrder in
  constructor
  · intro hQ
    have hpsd : Q.PosSemidef := hQ.1.posSemidef
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Q
    have hS_det : S.det = 1 := by
      have hdet := hpsd.det_sqrt
      rw [hQ.2] at hdet
      simpa [S] using hdet
    have hS_symm : Sᵀ = S := by
      have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).1
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hS_herm.eq
    refine ⟨(⟨S, hS_det⟩ : SL(n, ℝ)), ?_⟩
    change Sᵀ * S = Q
    rw [hS_symm]
    exact CFC.sqrt_mul_sqrt_self Q hpsd.nonneg
  · rintro ⟨g, rfl⟩
    simpa [quadCongrSL, quadCongr] using
      quadCongrSL_mem_unitDetPosDefCone g (one_mem_unitDetPosDefCone n)

/-- `SL(n, ℝ)` acts transitively by congruence on `unitDetPosDefCone n`. -/
theorem exists_quadCongrSL_eq_of_mem_unitDetPosDefCone {n : ℕ}
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : Q₁ ∈ unitDetPosDefCone n) (h₂ : Q₂ ∈ unitDetPosDefCone n) :
    ∃ g : SL(n, ℝ), quadCongrSL g Q₁ = Q₂ := by
  obtain ⟨g₁, hg₁⟩ := mem_unitDetPosDefCone_iff_exists_sl.mp h₁
  obtain ⟨g₂, hg₂⟩ := mem_unitDetPosDefCone_iff_exists_sl.mp h₂
  refine ⟨g₁⁻¹ * g₂, ?_⟩
  have hQ₁ : Q₁ = quadCongrSL g₁ 1 := by
    simpa [quadCongrSL, quadCongr] using hg₁.symm
  have hQ₂ : Q₂ = quadCongrSL g₂ 1 := by
    simpa [quadCongrSL, quadCongr] using hg₂.symm
  rw [hQ₁, hQ₂, quadCongrSL_mul, quadCongrSL_inv_cancel]

/-- **Iwasawa–Siegel coordinates on `unitDetPosDefCone n`**: every `Q ∈ unitDetPosDefCone n`
decomposes as `Q = Zᵀ * diagonal (d^2) * Z` with `d_i > 0`, `∏ i, d_i = 1`, and `Z` unipotent
upper-triangular. -/
theorem exists_iwasawa_congr_of_mem_unitDetPosDefCone {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ unitDetPosDefCone n) :
    ∃ (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, 0 < d i) ∧ (∏ i, d i = 1) ∧ Z.IsUnipotentUpperTriangular ∧
        Q = quadCongr Z (Matrix.diagonal fun i ↦ (d i) ^ 2) := by
  obtain ⟨g, hg⟩ := mem_unitDetPosDefCone_iff_exists_sl.mp hQ
  have hunit : IsUnit g.1.det := by
    rw [g.2]
    exact isUnit_one
  have hIwa := Matrix.isIwasawaDecomposition_of_isUnit_det hunit
  let R := Matrix.iwasawaOrthogonal g.1
  let d := Matrix.iwasawaDiag g.1
  let Z := Matrix.iwasawaUnipotent g.1
  refine ⟨d, Z, hIwa.diag_pos, hIwa.prod_diag_eq_one_of_det_eq_one g.2, hIwa.unipotent, ?_⟩
  have hR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hIwa.orthogonal_mem
  have hDsq : (Matrix.diagonal d)ᵀ * Matrix.diagonal d = Matrix.diagonal fun i ↦ (d i) ^ 2 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [sq]
    · simp [hij]
  have hg_eq : g.1 = R * Matrix.diagonal d * Z := hIwa.eq_mul
  rw [← hg, hg_eq]
  calc
    (R * Matrix.diagonal d * Z)ᵀ * (R * Matrix.diagonal d * Z) =
        Zᵀ * ((Matrix.diagonal d)ᵀ * (Rᵀ * R) * Matrix.diagonal d) * Z := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = quadCongr Z (Matrix.diagonal fun i ↦ (d i) ^ 2) := by
      rw [hR, Matrix.mul_one, hDsq, quadCongr]

/-! ### 2. Integer quadratic evaluation, Euclidean coercivity, and sublevel finiteness -/

/-- Quadratic evaluation `vᵀ Q v` of a real `n × n` matrix `Q` on an integer vector `v ∈ ℤ^n`. -/
def intQuadVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) : ℝ :=
  dotProduct (Int.cast ∘ v) (Q.mulVec (Int.cast ∘ v))

@[scoped simp]
theorem intQuadVal_zero_right {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : intQuadVal Q 0 = 0 := by
  have hcast : (Int.cast ∘ (0 : Fin n → ℤ) : Fin n → ℝ) = 0 := by
    ext i
    simp
  simp [intQuadVal, hcast]

/-- Negation symmetry `intQuadVal Q (-v) = intQuadVal Q v`. -/
@[scoped simp]
theorem intQuadVal_neg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    intQuadVal Q (-v) = intQuadVal Q v := by
  have hcast : (Int.cast ∘ (-v) : Fin n → ℝ) = -(Int.cast ∘ v) := by
    ext i
    simp
  rw [intQuadVal, intQuadVal, hcast, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Quadratic homogeneity `intQuadVal Q (k • v) = (k : ℝ)^2 * intQuadVal Q v` for `k : ℤ`. -/
theorem intQuadVal_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (k : ℤ) (v : Fin n → ℤ) :
    intQuadVal Q (k • v) = (k : ℝ) ^ 2 * intQuadVal Q v := by
  have hcast : (Int.cast ∘ (k • v) : Fin n → ℝ) = (k : ℝ) • (Int.cast ∘ v) := by
    ext i
    simp
  rw [intQuadVal, intQuadVal, hcast, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp [smul_eq_mul, sq, mul_assoc]

/-- Evaluating `intQuadVal Q` on the `j`-th standard basis vector yields `Q j j`. -/
theorem intQuadVal_single_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    intQuadVal Q (Pi.single j 1) = Q j j := by
  have hcast : (Int.cast ∘ (Pi.single j (1 : ℤ)) : Fin n → ℝ) = Pi.single j 1 := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [intQuadVal, hcast, Matrix.mulVec_single_one, dotProduct_comm, dotProduct_single_one]
  rfl

/-- Equivariance of `intQuadVal` under `SL(n, ℤ)` congruence. -/
theorem intQuadVal_quadCongrSLZ {n : ℕ} (γ : SL(n, ℤ)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℤ) :
    intQuadVal (quadCongrSLZ γ Q) v = intQuadVal Q (γ.1.mulVec v) := by
  have hcast : (Int.cast ∘ (γ.1.mulVec v) : Fin n → ℝ) =
      (γ.1.map Int.cast).mulVec (Int.cast ∘ v) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [intQuadVal, intQuadVal, hcast, quadCongrSLZ, quadCongr]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- The `j`-th diagonal entry of `quadCongrSLZ γ Q` equals `intQuadVal Q` on column `j` of `γ`. -/
theorem intQuadVal_col_eq_quadCongrSLZ_diag {n : ℕ} (γ : SL(n, ℤ))
    (Q : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    intQuadVal Q (fun i ↦ γ.1 i j) = (quadCongrSLZ γ Q) j j := by
  have hcol : (fun i ↦ γ.1 i j) = γ.1.mulVec (Pi.single j 1) := by
    ext i
    simp
  rw [hcol, ← intQuadVal_quadCongrSLZ, intQuadVal_single_one]

/-- Positive-semidefinite matrices take nonnegative values on all integer vectors. -/
theorem intQuadVal_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (v : Fin n → ℤ) : 0 ≤ intQuadVal Q v := by
  simpa [intQuadVal] using hQ.dotProduct_mulVec_nonneg (Int.cast ∘ v)

/-- Positive-definite matrices take strictly positive values on all nonzero integer vectors. -/
theorem intQuadVal_pos {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {v : Fin n → ℤ} (hv : v ≠ 0) : 0 < intQuadVal Q v := by
  have hcast_ne : (Int.cast ∘ v : Fin n → ℝ) ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact Int.cast_eq_zero.mp (congrFun h0 i)
  simpa [intQuadVal] using hQ.dotProduct_mulVec_pos hcast_ne

/-- **Uniform Euclidean coercivity**: for every positive-definite matrix `Q`, there exists `c > 0`
such that `c * ∑ i, x_i^2 ≤ xᵀ Q x` for all `x ∈ ℝ^n`. -/
theorem exists_pos_mul_sum_sq_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ c > 0, ∀ x : Fin n → ℝ, c * (∑ i, x i ^ 2) ≤ dotProduct x (Q.mulVec x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, fun _ ↦ by simp⟩
  · let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp [S]⟩
    let q₀ : (Fin n → ℝ) → ℝ := fun x ↦ dotProduct x (Q.mulVec x)
    have hcont₀ : Continuous q₀ := by
      unfold q₀ Matrix.mulVec dotProduct
      fun_prop
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ q₀ u.ofLp
    have hcont : Continuous q := hcont₀.comp (PiLp.continuous_ofLp 2 _)
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hcont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by
      simpa [S] using hu₀S
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro h0
      have hu₀_zero : u₀ = 0 := by
        ext i
        exact congrFun h0 i
      rw [hu₀_zero, norm_zero] at hu₀_norm
      exact zero_ne_one hu₀_norm
    refine ⟨q u₀, by simpa [q, q₀] using hQ.dotProduct_mulVec_pos hu₀_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp
    · let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
      have hu_ne : u ≠ 0 :=
        fun h0 ↦ hx (funext fun i ↦ congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) h0)
      have hr_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      have hmin : q u₀ ≤ q (‖u‖⁻¹ • u) :=
        hu₀_min (by simp [norm_smul, inv_mul_cancel₀ hr_pos.ne'])
      have hscale : q (‖u‖⁻¹ • u) = (‖u‖⁻¹) ^ 2 * dotProduct x (Q.mulVec x) := by
        change dotProduct (‖u‖⁻¹ • x) (Q.mulVec (‖u‖⁻¹ • x)) =
          (‖u‖⁻¹) ^ 2 * dotProduct x (Q.mulVec x)
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
        simp [smul_eq_mul, sq, mul_assoc]
      have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
        · exact Finset.sum_congr rfl fun i _ ↦ by simp [u]
        · exact Finset.sum_nonneg fun i _ ↦ by positivity
      rw [hscale] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖u‖)
      have hcancel : ‖u‖ ^ 2 * ((‖u‖⁻¹) ^ 2 * dotProduct x (Q.mulVec x)) =
          dotProduct x (Q.mulVec x) := by
        calc
          ‖u‖ ^ 2 * ((‖u‖⁻¹) ^ 2 * dotProduct x (Q.mulVec x)) =
              (‖u‖ * ‖u‖⁻¹) ^ 2 * dotProduct x (Q.mulVec x) := by ring
          _ = dotProduct x (Q.mulVec x) := by rw [mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul]
      rw [hcancel] at hmul
      rw [← hnorm_sq]
      linarith

/-- **Finiteness of integer sublevel sets**: for every positive-definite `Q` and `R : ℝ`, only
finitely many `v ∈ ℤ^n` satisfy `intQuadVal Q v ≤ R`. -/
theorem finite_sublevel_intQuadVal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (R : ℝ) : {v : Fin n → ℤ | intQuadVal Q v ≤ R}.Finite := by
  obtain ⟨c, hc_pos, hcoer⟩ := exists_pos_mul_sum_sq_le hQ
  let M : ℤ := ⌊max R 0 / c⌋ + 1
  refine (Set.Finite.pi fun _ : Fin n ↦ Set.finite_Icc (-M) M).subset fun v hv i _ ↦ ?_
  have hv_le : intQuadVal Q v ≤ max R 0 := le_trans hv (le_max_left R 0)
  have hterm : (v i : ℝ) ^ 2 ≤ ∑ j : Fin n, (v j : ℝ) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j : ℝ)) (Finset.mem_univ i)
  have hsq_div : (v i : ℝ) ^ 2 ≤ max R 0 / c := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left hterm hc_pos.le).trans ((hcoer (Int.cast ∘ v)).trans hv_le)
  have habs_sq_int : |v i| ≤ v i ^ 2 := by
    rw [← sq_abs]
    exact Int.le_self_sq |v i|
  have habs_sq : ((|v i| : ℤ) : ℝ) ≤ (v i : ℝ) ^ 2 := by
    exact_mod_cast habs_sq_int
  have habs_lt : ((|v i| : ℤ) : ℝ) < (M : ℝ) := by
    have hfl : max R 0 / c < (⌊max R 0 / c⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hM : (M : ℝ) = (⌊max R 0 / c⌋ : ℝ) + 1 := by
      simp [M]
    linarith
  exact abs_le.mp (Int.cast_lt.mp habs_lt).le

/-! ### 3. Arithmetic minimum `arithMin` and minimal integer vectors -/

/-- The arithmetic minimum of `Q` on `ℤ^n \ {0}`. -/
noncomputable def arithMin {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin n → ℤ, v ≠ 0 ∧ r = intQuadVal Q v}

private lemma slz_inv_mulVec {n : ℕ} (γ : SL(n, ℤ)) (v : Fin n → ℤ) :
    (γ⁻¹).1.mulVec (γ.1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

private lemma slz_mulVec_inv {n : ℕ} (γ : SL(n, ℤ)) (w : Fin n → ℤ) :
    γ.1.mulVec ((γ⁻¹).1.mulVec w) = w := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

private lemma slz_mulVec_eq_zero_iff {n : ℕ} (γ : SL(n, ℤ)) (v : Fin n → ℤ) :
    γ.1.mulVec v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    rw [← slz_inv_mulVec γ v, h0, Matrix.mulVec_zero]
  · rintro rfl
    exact Matrix.mulVec_zero _

/-- `SL(n, ℤ)`-invariance of the arithmetic minimum `arithMin`. -/
@[scoped simp]
theorem arithMin_quadCongrSLZ {n : ℕ} (γ : SL(n, ℤ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    arithMin (quadCongrSLZ γ Q) = arithMin Q := by
  rw [arithMin, arithMin]
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨γ.1.mulVec v, (slz_mulVec_eq_zero_iff γ v).not.mpr hv, intQuadVal_quadCongrSLZ γ Q v⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(γ⁻¹).1.mulVec w, (slz_mulVec_eq_zero_iff γ⁻¹ w).not.mpr hw, ?_⟩
    rw [intQuadVal_quadCongrSLZ, slz_mulVec_inv]

/-- For positive-semidefinite `Q`, `arithMin Q ≤ intQuadVal Q v` for every nonzero `v ∈ ℤ^n`. -/
theorem arithMin_le_intQuadVal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {v : Fin n → ℤ} (hv : v ≠ 0) : arithMin Q ≤ intQuadVal Q v := by
  refine csInf_le ⟨0, ?_⟩ ⟨v, hv, rfl⟩
  rintro r ⟨w, _, rfl⟩
  exact intQuadVal_nonneg hQ w

/-- The set of nonzero integer vectors attaining `arithMin Q`. -/
def minimalIntVectors {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℤ) :=
  {v | v ≠ 0 ∧ intQuadVal Q v = arithMin Q}

@[scoped simp]
theorem mem_minimalIntVectors_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℤ} :
    v ∈ minimalIntVectors Q ↔ v ≠ 0 ∧ intQuadVal Q v = arithMin Q :=
  Iff.rfl

/-- Minimal integer vectors are closed under negation. -/
theorem neg_mem_minimalIntVectors {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℤ}
    (hv : v ∈ minimalIntVectors Q) : -v ∈ minimalIntVectors Q :=
  ⟨neg_ne_zero.mpr hv.1, (intQuadVal_neg Q v).trans hv.2⟩

theorem neg_mem_minimalIntVectors_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℤ} :
    -v ∈ minimalIntVectors Q ↔ v ∈ minimalIntVectors Q :=
  ⟨fun h ↦ neg_neg v ▸ neg_mem_minimalIntVectors h, neg_mem_minimalIntVectors⟩

/-- `SL(n, ℤ)` equivariance of membership in `minimalIntVectors`. -/
theorem mem_minimalIntVectors_quadCongrSLZ_iff {n : ℕ} (γ : SL(n, ℤ))
    {Q : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℤ} :
    v ∈ minimalIntVectors (quadCongrSLZ γ Q) ↔ γ.1.mulVec v ∈ minimalIntVectors Q := by
  simp [minimalIntVectors, slz_mulVec_eq_zero_iff γ v, intQuadVal_quadCongrSLZ,
    arithMin_quadCongrSLZ]

/-- Explicit bijection `minimalIntVectors (quadCongrSLZ γ Q) ≃ minimalIntVectors Q`. -/
def minimalIntVectorsSLZEquiv {n : ℕ} (γ : SL(n, ℤ)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    minimalIntVectors (quadCongrSLZ γ Q) ≃ minimalIntVectors Q where
  toFun v := ⟨γ.1.mulVec v.1, (mem_minimalIntVectors_quadCongrSLZ_iff γ).mp v.2⟩
  invFun w := ⟨(γ⁻¹).1.mulVec w.1, by
    rw [mem_minimalIntVectors_quadCongrSLZ_iff, slz_mulVec_inv]
    exact w.2⟩
  left_inv v := by
    ext i
    exact congrFun (slz_inv_mulVec γ v.1) i
  right_inv w := by
    ext i
    exact congrFun (slz_mulVec_inv γ w.1) i

@[scoped simp]
theorem minimalIntVectorsSLZEquiv_apply {n : ℕ} (γ : SL(n, ℤ)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : minimalIntVectors (quadCongrSLZ γ Q)) :
    (minimalIntVectorsSLZEquiv γ Q v).1 = γ.1.mulVec v.1 :=
  rfl

@[scoped simp]
theorem minimalIntVectorsSLZEquiv_symm_apply {n : ℕ} (γ : SL(n, ℤ)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (w : minimalIntVectors Q) :
    ((minimalIntVectorsSLZEquiv γ Q).symm w).1 = (γ⁻¹).1.mulVec w.1 :=
  rfl

/-- For positive-definite `Q`, the set `minimalIntVectors Q` is finite. -/
theorem minimalIntVectors_finite {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (minimalIntVectors Q).Finite :=
  (finite_sublevel_intQuadVal hQ (arithMin Q)).subset fun _ hv ↦ hv.2.le

private lemma single_zero_one_ne_zero {n : ℕ} [NeZero n] :
    (Pi.single 0 (1 : ℤ) : Fin n → ℤ) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  simp at h1

/-- For `[NeZero n]` and positive-definite `Q`, `minimalIntVectors Q` is nonempty. -/
theorem minimalIntVectors_nonempty {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) : (minimalIntVectors Q).Nonempty := by
  let e₀ : Fin n → ℤ := Pi.single 0 1
  have he₀_ne : e₀ ≠ 0 := single_zero_one_ne_zero
  let S : Set (Fin n → ℤ) := {v | v ≠ 0 ∧ intQuadVal Q v ≤ intQuadVal Q e₀}
  have hS_fin : S.Finite := (finite_sublevel_intQuadVal hQ (intQuadVal Q e₀)).subset fun _ h ↦ h.2
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := Set.exists_min_image S (intQuadVal Q) hS_fin ⟨e₀, he₀_ne, le_rfl⟩
  refine ⟨v₀, hv₀S.1, le_antisymm ?_ (arithMin_le_intQuadVal hQ.posSemidef hv₀S.1)⟩
  refine le_csInf ⟨intQuadVal Q e₀, e₀, he₀_ne, rfl⟩ ?_
  rintro r ⟨w, hw_ne, rfl⟩
  by_cases hw_le : intQuadVal Q w ≤ intQuadVal Q e₀
  · exact hv₀_min w ⟨hw_ne, hw_le⟩
  · exact le_trans hv₀S.2 (le_of_not_ge hw_le)

/-- For `[NeZero n]` and positive-definite `Q`, `0 < arithMin Q`. -/
theorem arithMin_pos {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    0 < arithMin Q := by
  obtain ⟨v, hv⟩ := minimalIntVectors_nonempty hQ
  rw [← hv.2]
  exact intQuadVal_pos hQ hv.1

/-- Characterization of lower bounds on `arithMin Q` when `[NeZero n]` and `Q.PosDef`. -/
theorem le_arithMin_iff {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {c : ℝ} : c ≤ arithMin Q ↔ ∀ v : Fin n → ℤ, v ≠ 0 → c ≤ intQuadVal Q v := by
  refine ⟨fun hc v hv ↦ le_trans hc (arithMin_le_intQuadVal hQ.posSemidef hv), fun h ↦ ?_⟩
  refine le_csInf ⟨intQuadVal Q (Pi.single 0 1), Pi.single 0 1, single_zero_one_ne_zero, rfl⟩ ?_
  rintro r ⟨v, hv, rfl⟩
  exact h v hv

/-- **Primitivity of minimal integer vectors**: if `Q.PosDef` and `v ∈ minimalIntVectors Q`, then
`v = k • w` in `ℤ^n` forces `k = 1 ∨ k = -1`. -/
theorem eq_one_or_neg_one_of_mem_minimalIntVectors_smul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {v : Fin n → ℤ} (hv : v ∈ minimalIntVectors Q)
    {k : ℤ} {w : Fin n → ℤ} (hvw : v = k • w) : k = 1 ∨ k = -1 := by
  have hk_ne : k ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hvw
    exact hv.1 hvw
  have hw_ne : w ≠ 0 := by
    rintro rfl
    rw [smul_zero] at hvw
    exact hv.1 hvw
  have hval_pos : 0 < intQuadVal Q w := intQuadVal_pos hQ hw_ne
  have hle : (k : ℝ) ^ 2 * intQuadVal Q w ≤ 1 * intQuadVal Q w := by
    rw [one_mul, ← intQuadVal_smul, ← hvw, hv.2]
    exact arithMin_le_intQuadVal hQ.posSemidef hw_ne
  have hksq_int : k ^ 2 ≤ 1 := by
    exact_mod_cast le_of_mul_le_mul_right hle hval_pos
  have hksq_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk_ne
  have hksq_one : k ^ 2 = 1 := by
    omega
  exact sq_eq_one_iff.mp hksq_one

private lemma isPrimitive_of_mem_minimalIntVectors {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {v : Fin n → ℤ} (hv : v ∈ minimalIntVectors Q) :
    TauCeti.IsPrimitive v := by
  obtain ⟨d, w, hd_pos, hw_prim, hvw⟩ := TauCeti.exists_eq_zsmul_isPrimitive hv.1
  rcases eq_one_or_neg_one_of_mem_minimalIntVectors_smul hQ hv hvw with rfl | rfl
  · rw [hvw, one_smul]
    exact hw_prim
  · omega

/-- Every positive-definite `Q` (`n ≥ 1`) admits `γ ∈ SL(n, ℤ)` with
`(quadCongrSLZ γ Q) 0 0 = arithMin Q`. -/
theorem exists_slz_diag_zero_eq_arithMin {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) : ∃ γ : SL(n, ℤ), (quadCongrSLZ γ Q) 0 0 = arithMin Q := by
  obtain ⟨v, hv⟩ := minimalIntVectors_nonempty hQ
  obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.mp (isPrimitive_of_mem_minimalIntVectors hQ hv)
  have hvac : ∀ j : Fin n, j < 0 → f (Pi.basisFun ℤ (Fin n) j) = 0 :=
    fun j hj ↦ absurd hj (Fin.not_lt_zero j)
  obtain ⟨e, -, he0⟩ :=
    (Module.Basis.exists_basis_eq_iff (Pi.basisFun ℤ (Fin n)) 0 v).mpr ⟨f, hvac, hf⟩
  let A : Matrix (Fin n) (Fin n) ℤ := (Pi.basisFun ℤ (Fin n)).toMatrix e
  have hA_col0 : (fun i ↦ A i 0) = v := by
    ext i
    simp [A, Module.Basis.toMatrix_apply, he0]
  have hA_unit : IsUnit A.det := (Pi.basisFun ℤ (Fin n)).isUnit_det e
  rcases Int.isUnit_iff.mp hA_unit with hdet1 | hdet_neg1
  · let γ : SL(n, ℤ) := ⟨A, hdet1⟩
    refine ⟨γ, ?_⟩
    rw [← intQuadVal_col_eq_quadCongrSLZ_diag]
    change intQuadVal Q (fun i ↦ A i 0) = arithMin Q
    rw [hA_col0, hv.2]
  · let A' : Matrix (Fin n) (Fin n) ℤ := A.updateCol 0 ((-1 : ℤ) • fun i ↦ A i 0)
    have hA'_det : A'.det = 1 := by
      rw [Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, hdet_neg1]
      norm_num
    have hA'_col0 : (fun i ↦ A' i 0) = -v := by
      ext i
      have hi : A' i 0 = -A i 0 := by
        simp [A']
      rw [hi, ← hA_col0]
      rfl
    let γ : SL(n, ℤ) := ⟨A', hA'_det⟩
    refine ⟨γ, ?_⟩
    rw [← intQuadVal_col_eq_quadCongrSLZ_diag]
    change intQuadVal Q (fun i ↦ A' i 0) = arithMin Q
    rw [hA'_col0, intQuadVal_neg, hv.2]

/-! ### 4. Hermite's upper bound and finiteness of the arithmetic stabilizer -/

private noncomputable def schurStep {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ M i.succ j.succ - (M 0 0)⁻¹ * M 0 i.succ * M 0 j.succ

private lemma schurStep_quad_decomp {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hSymm : M.IsSymm) (hq₀ : M 0 0 ≠ 0) (x : Fin (m + 1) → ℝ) :
    dotProduct x (M.mulVec x) =
      M 0 0 * (x 0 + (M 0 0)⁻¹ * ∑ j : Fin m, M 0 j.succ * x j.succ) ^ 2 +
        dotProduct (fun j ↦ x j.succ) ((schurStep M).mulVec (fun j ↦ x j.succ)) := by
  have hinner : ∀ r : Fin (m + 1),
      (M.mulVec x) r = M r 0 * x 0 + ∑ j : Fin m, M r j.succ * x j.succ :=
    fun r ↦ Fin.sum_univ_succ (fun c ↦ M r c * x c)
  have expand_lhs : dotProduct x (M.mulVec x) =
      M 0 0 * (x 0) ^ 2 + 2 * x 0 * (∑ j : Fin m, M 0 j.succ * x j.succ) +
        ∑ i : Fin m, ∑ j : Fin m, x i.succ * M i.succ j.succ * x j.succ := by
    change (∑ r : Fin (m + 1), x r * (M.mulVec x) r) = _
    rw [Fin.sum_univ_succ, hinner 0]
    have htail : ∑ i : Fin m, x i.succ * (M.mulVec x) i.succ =
        x 0 * (∑ j : Fin m, M 0 j.succ * x j.succ) +
          ∑ i : Fin m, ∑ j : Fin m, x i.succ * M i.succ j.succ * x j.succ := by
      have h1 : ∑ i : Fin m, x i.succ * (M.mulVec x) i.succ =
          ∑ i : Fin m, (x i.succ * (M i.succ 0 * x 0) +
            ∑ j : Fin m, x i.succ * M i.succ j.succ * x j.succ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hinner i.succ, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hSymm.apply 0 j.succ]
      ring
    rw [htail, mul_add, Finset.mul_sum, ← Finset.mul_sum]
    ring
  have expand_rhs : dotProduct (fun j ↦ x j.succ) ((schurStep M).mulVec (fun j ↦ x j.succ)) =
      (∑ i : Fin m, ∑ j : Fin m, x i.succ * M i.succ j.succ * x j.succ) -
        (M 0 0)⁻¹ * (∑ j : Fin m, M 0 j.succ * x j.succ) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, schurStep, Matrix.of_apply, Finset.mul_sum]
    have hsq_sum : (M 0 0)⁻¹ * (∑ j : Fin m, M 0 j.succ * x j.succ) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m,
          x i.succ * ((M 0 0)⁻¹ * M 0 i.succ * M 0 j.succ) * x j.succ := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [expand_lhs, expand_rhs]
  set B : ℝ := ∑ j : Fin m, M 0 j.succ * x j.succ
  calc
    M 0 0 * x 0 ^ 2 + 2 * x 0 * B +
        ∑ i : Fin m, ∑ j : Fin m, x i.succ * M i.succ j.succ * x j.succ =
        M 0 0 * (x 0) ^ 2 + 2 * (M 0 0 * (M 0 0)⁻¹) * x 0 * B +
          (M 0 0 * (M 0 0)⁻¹) * ((M 0 0)⁻¹ * B ^ 2) +
          ((∑ i : Fin m, ∑ j : Fin m, x i.succ * M i.succ j.succ * x j.succ) -
            (M 0 0)⁻¹ * B ^ 2) := by
      rw [mul_inv_cancel₀ hq₀]
      ring
    _ = M 0 0 * (x 0 + (M 0 0)⁻¹ * B) ^ 2 +
          ((∑ i : Fin m, ∑ j : Fin m, x i.succ * M i.succ j.succ * x j.succ) -
            (M 0 0)⁻¹ * B ^ 2) := by
      ring

private lemma schurStep_posDef {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.PosDef) : (schurStep M).PosDef := by
  have hSymm : M.IsSymm := hM.isHermitian.isSymm
  have hq₀ : M 0 0 ≠ 0 := (hM.diag_pos (i := 0)).ne'
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, schurStep, Matrix.of_apply]
    rw [hSymm.apply i.succ j.succ]
    ring
  · let x : Fin (m + 1) → ℝ := Fin.cons (-(M 0 0)⁻¹ * ∑ j : Fin m, M 0 j.succ * y j) y
    have hx_ne : x ≠ 0 := fun h0 ↦ hy (funext fun j ↦ congrFun h0 j.succ)
    have hpos : 0 < dotProduct x (M.mulVec x) := by
      simpa using hM.dotProduct_mulVec_pos hx_ne
    rw [schurStep_quad_decomp hSymm hq₀ x] at hpos
    have hx0 : x 0 + (M 0 0)⁻¹ * ∑ j : Fin m, M 0 j.succ * x j.succ = 0 := by
      simp [x, neg_mul]
    have htail : (fun j : Fin m ↦ x j.succ) = y := funext fun _ ↦ rfl
    rw [hx0, htail] at hpos
    simpa using hpos

private lemma quadCongr_apply {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    quadCongr U M r c = ∑ a : Fin n, ∑ b : Fin n, U a r * M a b * U b c := by
  simp only [quadCongr, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma schurStep_det {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.PosDef) : M.det = M 0 0 * (schurStep M).det := by
  have hSymm : M.IsSymm := hM.isHermitian.isSymm
  have hq₀ : M 0 0 ≠ 0 := (hM.diag_pos (i := 0)).ne'
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun r c ↦
      Fin.cases (Fin.cases 1 (fun j ↦ -(M 0 0)⁻¹ * M 0 j.succ) c)
        (fun i ↦ Fin.cases 0 (fun j ↦ if i = j then 1 else 0) c) r
  have hU00 : U 0 0 = 1 := rfl
  have hU0s : ∀ j : Fin m, U 0 j.succ = -(M 0 0)⁻¹ * M 0 j.succ := fun _ ↦ rfl
  have hUs0 : ∀ i : Fin m, U i.succ 0 = 0 := fun _ ↦ rfl
  have hUss_eq : ∀ i : Fin m, U i.succ i.succ = 1 :=
    fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hUss_ne : ∀ {i j : Fin m}, i ≠ j → U i.succ j.succ = 0 :=
    fun hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij
  have hU_uni : U.IsUnipotentUpperTriangular := by
    refine (Matrix.isUnipotentUpperTriangular_def U).mpr ⟨fun r c hcr ↦ ?_, fun r ↦ ?_⟩
    · cases r using Fin.cases with
      | zero => exact absurd hcr (Fin.not_lt_zero c)
      | succ i =>
        cases c using Fin.cases with
        | zero => exact hUs0 i
        | succ j => exact hUss_ne (fun heq ↦ lt_irrefl _ (heq ▸ hcr))
    · exact Fin.cases hU00 hUss_eq r
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := quadCongr U M
  have hN_det : N.det = M.det := by
    dsimp only [N]
    rw [det_quadCongr, hU_uni.det_eq_one, one_pow, one_mul]
  have hcancel_j : ∀ j : Fin m, M 0 0 * (-(M 0 0)⁻¹ * M 0 j.succ) + M 0 j.succ = 0 := fun j ↦ by
    calc
      M 0 0 * (-(M 0 0)⁻¹ * M 0 j.succ) + M 0 j.succ =
          -(M 0 0 * (M 0 0)⁻¹) * M 0 j.succ + M 0 j.succ := by ring
      _ = 0 := by
        rw [mul_inv_cancel₀ hq₀]
        ring
  have hcol0 : ∀ a : Fin (m + 1), ∑ b : Fin (m + 1), U a 0 * M a b * U b 0 = U a 0 * M a 0 := by
    intro a
    rw [Fin.sum_univ_succ, hU00, mul_one]
    have hz : ∑ j : Fin m, U a 0 * M a j.succ * U j.succ 0 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hUs0 j, mul_zero]
    rw [hz, add_zero]
  have hN_00 : N 0 0 = M 0 0 := by
    change quadCongr U M 0 0 = M 0 0
    rw [quadCongr_apply, Fin.sum_univ_succ, hcol0 0, hU00, one_mul]
    have hz : ∑ i : Fin m, ∑ b : Fin (m + 1), U i.succ 0 * M i.succ b * U b 0 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hcol0 i.succ, hUs0 i, zero_mul]
    rw [hz, add_zero]
  have hN_0succ : ∀ j : Fin m, N 0 j.succ = 0 := by
    intro j
    change quadCongr U M 0 j.succ = 0
    rw [quadCongr_apply, Fin.sum_univ_succ]
    have hz : ∑ i : Fin m, ∑ b : Fin (m + 1), U i.succ 0 * M i.succ b * U b j.succ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦ by rw [hUs0 i, zero_mul, zero_mul]
    have hs : ∑ s : Fin m, U 0 0 * M 0 s.succ * U s.succ j.succ = M 0 j.succ := by
      rw [Finset.sum_eq_single j]
      · rw [hU00, one_mul, hUss_eq j, mul_one]
      · intro s _ hsj
        rw [hUss_ne hsj, mul_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    rw [hz, add_zero, Fin.sum_univ_succ, hs, hU00, one_mul, hU0s j]
    exact hcancel_j j
  have hN_sub : N.submatrix Fin.succ Fin.succ = schurStep M := by
    ext i j
    change quadCongr U M i.succ j.succ = M i.succ j.succ - (M 0 0)⁻¹ * M 0 i.succ * M 0 j.succ
    rw [quadCongr_apply, Fin.sum_univ_succ]
    have hrow0 : ∑ b : Fin (m + 1), U 0 i.succ * M 0 b * U b j.succ =
        (-(M 0 0)⁻¹ * M 0 i.succ) * (M 0 0 * (-(M 0 0)⁻¹ * M 0 j.succ) + M 0 j.succ) := by
      rw [Fin.sum_univ_succ, hU0s i, hU0s j, Finset.sum_eq_single j]
      · rw [hUss_eq j]
        ring
      · intro s _ hsj
        rw [hUss_ne hsj, mul_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    have hrows : ∑ s : Fin m, ∑ b : Fin (m + 1), U s.succ i.succ * M s.succ b * U b j.succ =
        M i.succ 0 * (-(M 0 0)⁻¹ * M 0 j.succ) + M i.succ j.succ := by
      rw [Finset.sum_eq_single i]
      · rw [Fin.sum_univ_succ, hUss_eq i, one_mul, hU0s j, Finset.sum_eq_single j]
        · rw [hUss_eq j, one_mul, mul_one]
        · intro s _ hsj
          rw [hUss_ne hsj, mul_zero]
        · exact fun hj ↦ absurd (Finset.mem_univ j) hj
      · intro s _ hsi
        exact Finset.sum_eq_zero fun b _ ↦ by rw [hUss_ne hsi, zero_mul, zero_mul]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [hrow0, hcancel_j j, mul_zero, zero_add, hrows, hSymm.apply 0 i.succ]
    ring
  rw [← hN_det, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have htail_zero : ∑ j : Fin m,
      (-1 : ℝ) ^ (j.succ : ℕ) * N 0 j.succ * (N.submatrix Fin.succ j.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hN_0succ j, mul_zero, zero_mul]
  rw [htail_zero, add_zero]
  simp [hN_00, hN_sub]

private lemma three_fourths_mul_le_arithMin_schurStep {m : ℕ} [NeZero m]
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : M.PosDef) (hmin : M 0 0 = arithMin M) :
    (3 / 4 : ℝ) * M 0 0 ≤ arithMin (schurStep M) := by
  obtain ⟨w, hw⟩ := minimalIntVectors_nonempty (schurStep_posDef hM)
  have hSymm : M.IsSymm := hM.isHermitian.isSymm
  have hq₀_pos : 0 < M 0 0 := hM.diag_pos (i := 0)
  let r : ℝ := (M 0 0)⁻¹ * ∑ j : Fin m, M 0 j.succ * (w j : ℝ)
  let k : ℤ := ⌊r + 1 / 2⌋
  have hk_lo : -1 / 2 ≤ -(k : ℝ) + r := by
    have hfl : (k : ℝ) ≤ r + 1 / 2 := Int.floor_le (r + 1 / 2)
    linarith
  have hk_hi : -(k : ℝ) + r ≤ 1 / 2 := by
    have hfl : r + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (r + 1 / 2)
    linarith
  have hk_sq : (-(k : ℝ) + r) ^ 2 ≤ 1 / 4 := by
    nlinarith
  let u : Fin (m + 1) → ℤ := Fin.cons (-k) w
  have hu_ne : u ≠ 0 := fun h0 ↦ hw.1 (funext fun j ↦ congrFun h0 j.succ)
  have hmin_le : M 0 0 ≤ intQuadVal M u :=
    hmin ▸ arithMin_le_intQuadVal hM.posSemidef hu_ne
  have hu_val : intQuadVal M u = M 0 0 * (-(k : ℝ) + r) ^ 2 + intQuadVal (schurStep M) w := by
    have hdecomp := schurStep_quad_decomp hSymm hq₀_pos.ne' (Int.cast ∘ u)
    have hu0 : (Int.cast ∘ u : Fin (m + 1) → ℝ) 0 = -(k : ℝ) := by
      simp [u]
    have hutail : (fun j : Fin m ↦ (Int.cast ∘ u : Fin (m + 1) → ℝ) j.succ) = Int.cast ∘ w := by
      ext j
      simp [u]
    rw [intQuadVal, hdecomp, hu0, hutail]
    rfl
  rw [hu_val, hw.2] at hmin_le
  nlinarith

/-- **Hermite's determinant inequality (`Borel 1969, Cor. 1.5`)**: for `n ≥ 1` and `Q.PosDef`,
`(arithMin Q)^n ≤ (4 / 3)^{n(n - 1)/2} * det Q`. -/
theorem arithMin_pow_le_hermite_mul_det {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    (arithMin Q) ^ n ≤ (4 / 3 : ℝ) ^ (n * (n - 1) / 2) * Q.det := by
  suffices h : ∀ d : ℕ, ∀ P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, P.PosDef →
      (arithMin P) ^ (d + 1) ≤ (4 / 3 : ℝ) ^ ((d + 1) * d / 2) * P.det by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    simpa using h d Q hQ
  intro d
  induction d with
  | zero =>
    intro P hP
    have hle := arithMin_le_intQuadVal hP.posSemidef (single_zero_one_ne_zero (n := 1))
    rw [intQuadVal_single_one, ← Matrix.det_fin_one P] at hle
    simpa using hle
  | succ k ih =>
    intro P hP
    obtain ⟨γ, hγ⟩ := exists_slz_diag_zero_eq_arithMin hP
    let M : Matrix (Fin ((k + 1) + 1)) (Fin ((k + 1) + 1)) ℝ := quadCongrSLZ γ P
    have hM : M.PosDef := (posDef_quadCongrSLZ_iff γ).mpr hP
    have hM_00 : M 0 0 = arithMin M := hγ.trans (arithMin_quadCongrSLZ γ P).symm
    have hM_pos : 0 < M 0 0 := hM.diag_pos (i := 0)
    have h34 : (3 / 4 : ℝ) * M 0 0 ≤ arithMin (schurStep M) :=
      three_fourths_mul_le_arithMin_schurStep hM hM_00
    have h43 : M 0 0 ≤ (4 / 3 : ℝ) * arithMin (schurStep M) := by
      linarith
    have hpow : (M 0 0) ^ (k + 1) ≤ (4 / 3 : ℝ) ^ (k + 1) * (arithMin (schurStep M)) ^ (k + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hM_pos.le h43 (k + 1)
    have hih := ih (schurStep M) (schurStep_posDef hM)
    have hexp : (k + 1) + (k + 1) * k / 2 = (k + 1 + 1) * (k + 1) / 2 := by
      obtain ⟨t, ht⟩ := Even.two_dvd (Nat.even_mul_pred_self (k + 1))
      have hk_eq : (k + 1) * k = 2 * t := ht
      have hnext : (k + 1 + 1) * (k + 1) = 2 * (k + 1 + t) := by
        linarith
      rw [hk_eq, hnext, Nat.mul_div_cancel_left _ (by positivity),
        Nat.mul_div_cancel_left _ (by positivity)]
    have hcomb : (M 0 0) ^ (k + 1 + 1) ≤
        (4 / 3 : ℝ) ^ ((k + 1 + 1) * (k + 1) / 2) * (M 0 0 * (schurStep M).det) := by
      calc
        (M 0 0) ^ (k + 1 + 1) = M 0 0 * (M 0 0) ^ (k + 1) := pow_succ' _ _
        _ ≤ M 0 0 * ((4 / 3 : ℝ) ^ (k + 1) * (arithMin (schurStep M)) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hpow hM_pos.le
        _ ≤ M 0 0 * ((4 / 3 : ℝ) ^ (k + 1) *
              ((4 / 3 : ℝ) ^ ((k + 1) * k / 2) * (schurStep M).det)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hih (by positivity)) hM_pos.le
        _ = ((4 / 3 : ℝ) ^ (k + 1) * (4 / 3 : ℝ) ^ ((k + 1) * k / 2)) *
              (M 0 0 * (schurStep M).det) := by ring
        _ = (4 / 3 : ℝ) ^ ((k + 1 + 1) * (k + 1) / 2) * (M 0 0 * (schurStep M).det) := by
          rw [← pow_add, hexp]
    have hdetM : M 0 0 * (schurStep M).det = P.det := by
      rw [← schurStep_det hM]
      exact det_quadCongrSLZ γ P
    have hm0 : M 0 0 = arithMin P := hγ
    rw [hdetM, hm0] at hcomb
    exact hcomb

/-- **Sharp squared Hermite bound on `unitDetPosDefCone n`**: for `n ≥ 1` and
`Q ∈ unitDetPosDefCone n`, `(arithMin Q)^2 ≤ (4 / 3)^{n - 1}`. -/
theorem arithMin_sq_le_of_mem_unitDetPosDefCone {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ unitDetPosDefCone n) :
    (arithMin Q) ^ 2 ≤ (4 / 3 : ℝ) ^ (n - 1) := by
  have hdet := arithMin_pow_le_hermite_mul_det hQ.1
  rw [hQ.2, mul_one] at hdet
  have hsq : ((arithMin Q) ^ n) ^ 2 ≤ ((4 / 3 : ℝ) ^ (n * (n - 1) / 2)) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg (arithMin_pos hQ.1).le n) hdet 2
  have hexp : n * (n - 1) / 2 * 2 = (n - 1) * n := by
    obtain ⟨t, ht⟩ := Even.two_dvd (Nat.even_mul_pred_self n)
    rw [ht, Nat.mul_div_cancel_left _ (by positivity)]
    linarith [Nat.mul_comm (n - 1) n, ht]
  have hlhs : ((arithMin Q) ^ n) ^ 2 = ((arithMin Q) ^ 2) ^ n := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hrhs : ((4 / 3 : ℝ) ^ (n * (n - 1) / 2)) ^ 2 = ((4 / 3 : ℝ) ^ (n - 1)) ^ n := by
    rw [← pow_mul, ← pow_mul, hexp]
  rw [hlhs, hrhs] at hsq
  exact (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (NeZero.ne n)).mp hsq

/-- **Sharp Hermite upper bound (`rpow` form)**: for `n ≥ 1` and `Q ∈ unitDetPosDefCone n`,
`arithMin Q ≤ (4 / 3)^{((n : ℝ) - 1) / 2}`. -/
theorem arithMin_le_rpow_of_mem_unitDetPosDefCone {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ unitDetPosDefCone n) :
    arithMin Q ≤ (4 / 3 : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  have hle : arithMin Q ≤ Real.sqrt ((4 / 3 : ℝ) ^ (n - 1)) := by
    rw [← Real.sqrt_sq (arithMin_pos hQ.1).le]
    exact Real.sqrt_le_sqrt (arithMin_sq_le_of_mem_unitDetPosDefCone hQ)
  have hn1 : (1 : ℕ) ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hrpow : Real.sqrt ((4 / 3 : ℝ) ^ (n - 1)) = (4 / 3 : ℝ) ^ (((n : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (4 / 3 : ℝ) (n - 1),
      ← Real.rpow_mul (by positivity)]
    congr 1
    rw [Nat.cast_sub hn1]
    ring
  rwa [hrpow] at hle

/-- **Hermite upper bound (`(4 / 3)^{n - 1}` form, `Borel 1969, Cor. 1.5`)**: for `n ≥ 1` and
`Q ∈ unitDetPosDefCone n`, `arithMin Q ≤ (4 / 3)^{n - 1}`. -/
theorem arithMin_le_pow_of_mem_unitDetPosDefCone {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ unitDetPosDefCone n) :
    arithMin Q ≤ (4 / 3 : ℝ) ^ (n - 1) := by
  have hsq := arithMin_sq_le_of_mem_unitDetPosDefCone hQ
  have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
  have hpos : 0 ≤ arithMin Q := (arithMin_pos hQ.1).le
  nlinarith

/-- **Finiteness of the arithmetic stabilizer (`Borel 1969, Prop. 1.7`)**: for every
positive-definite `Q`, `{γ : SL(n, ℤ) | quadCongrSLZ γ Q = Q}` is finite. -/
theorem finite_stabilizer_quadCongrSLZ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    {γ : SL(n, ℤ) | quadCongrSLZ γ Q = Q}.Finite := by
  let cols : SL(n, ℤ) → Fin n → Fin n → ℤ := fun γ j i ↦ γ.1 i j
  have hbox_fin :
      (Set.pi Set.univ fun j ↦ {v : Fin n → ℤ | intQuadVal Q v ≤ Q j j}).Finite :=
    Set.Finite.pi fun j ↦ finite_sublevel_intQuadVal hQ (Q j j)
  refine hbox_fin.of_injOn (f := cols) ?_ ?_
  · intro γ hγ j _
    simp only [Set.mem_ofPred_eq, cols]
    rw [intQuadVal_col_eq_quadCongrSLZ_diag, hγ]
  · intro γ₁ _ γ₂ _ hcol
    ext i j
    exact congrFun (congrFun hcol j) i

/-! ### 5. Concrete `n = 2` witnesses and degenerate counterexample -/

private lemma vec_fin_two_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma matrix_fin_two_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma sl2z_ext {γ₁ γ₂ : SL(2, ℤ)} (h00 : γ₁.1 0 0 = γ₂.1 0 0)
    (h01 : γ₁.1 0 1 = γ₂.1 0 1) (h10 : γ₁.1 1 0 = γ₂.1 1 0) (h11 : γ₁.1 1 1 = γ₂.1 1 1) :
    γ₁ = γ₂ :=
  Subtype.ext (matrix_fin_two_ext h00 h01 h10 h11)

private lemma vec_pair_ne_zero (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : (![a, b] : Fin 2 → ℤ) ≠ 0 := by
  intro h0
  rcases h with ha | hb
  · exact ha (congrFun h0 0)
  · exact hb (congrFun h0 1)

/-- For `[NeZero n]`, the Euclidean identity form `1` has arithmetic minimum `1`. -/
theorem arithMin_one {n : ℕ} [NeZero n] : arithMin (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  refine le_antisymm ?_ ((le_arithMin_iff hone).mpr ?_)
  · simpa [intQuadVal_single_one] using
      arithMin_le_intQuadVal hone.posSemidef single_zero_one_ne_zero
  · intro v hv
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    have hval : intQuadVal (1 : Matrix (Fin n) (Fin n) ℝ) v = ∑ i : Fin n, (v i : ℝ) ^ 2 := by
      simp [intQuadVal, dotProduct, sq]
    have h1_int : (1 : ℤ) ≤ (v i₀) ^ 2 := by
      have hpos : 0 < (v i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      omega
    have h1_real : (1 : ℝ) ≤ (v i₀ : ℝ) ^ 2 := by
      exact_mod_cast h1_int
    rw [hval]
    exact h1_real.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j : ℝ)) (Finset.mem_univ i₀))

/-- Explicit `4`-element minimal vector set of `1 : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem minimalIntVectors_one_fin_two :
    minimalIntVectors (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      {![1, 0], ![-1, 0], ![0, 1], ![0, -1]} := by
  ext v
  have hval : intQuadVal (1 : Matrix (Fin 2) (Fin 2) ℝ) v = (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 := by
    simp [intQuadVal, dotProduct, Fin.sum_univ_two, sq]
  rw [mem_minimalIntVectors_iff, arithMin_one, hval]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hsum⟩
    have hint : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      exact_mod_cast hsum
    have h0_nn : 0 ≤ v 0 ^ 2 := sq_nonneg (v 0)
    have h1_nn : 0 ≤ v 1 ^ 2 := sq_nonneg (v 1)
    by_cases hv0 : v 0 = 0
    · have hv1_sq : v 1 ^ 2 = 1 := by
        simpa [hv0] using hint
      rcases sq_eq_one_iff.mp hv1_sq with hv1 | hv1
      · exact Or.inr (Or.inr (Or.inl (vec_fin_two_ext hv0 hv1)))
      · exact Or.inr (Or.inr (Or.inr (vec_fin_two_ext hv0 hv1)))
    · have hp : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
      have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by omega : v 1 ^ 2 = 0)
      rcases sq_eq_one_iff.mp (by omega : v 0 ^ 2 = 1) with hv0_eq | hv0_eq
      · exact Or.inl (vec_fin_two_ext hv0_eq hv1)
      · exact Or.inr (Or.inl (vec_fin_two_ext hv0_eq hv1))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨vec_pair_ne_zero 1 0 (Or.inl one_ne_zero), by norm_num⟩
    · exact ⟨vec_pair_ne_zero (-1) 0 (Or.inl (by norm_num)), by norm_num⟩
    · exact ⟨vec_pair_ne_zero 0 1 (Or.inr one_ne_zero), by norm_num⟩
    · exact ⟨vec_pair_ne_zero 0 (-1) (Or.inr (by norm_num)), by norm_num⟩

/-- Quarter-turn rotation matrix `[0, -1; 1, 0]` in `SL(2, ℤ)`. -/
def rot90SL2Z : SL(2, ℤ) :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩

/-- `rot90SL2Z` preserves the Euclidean form `1 : Matrix (Fin 2) (Fin 2) ℝ`. -/
@[scoped simp]
theorem quadCongrSLZ_rot90SL2Z_one : quadCongrSLZ rot90SL2Z 1 = 1 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  · simp [quadCongrSLZ, quadCongr, rot90SL2Z, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [quadCongrSLZ, quadCongr, rot90SL2Z, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [quadCongrSLZ, quadCongr, rot90SL2Z, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [quadCongrSLZ, quadCongr, rot90SL2Z, Matrix.mul_apply, Fin.sum_univ_two]

/-- The square of `rot90SL2Z` in `SL(2, ℤ)` is `-1`. -/
theorem rot90SL2Z_sq_eq_neg_one : rot90SL2Z * rot90SL2Z = -1 := by
  refine sl2z_ext ?_ ?_ ?_ ?_
  · change (rot90SL2Z.1 * rot90SL2Z.1) 0 0 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0
    simp [rot90SL2Z, Matrix.mul_apply, Fin.sum_univ_two]
  · change (rot90SL2Z.1 * rot90SL2Z.1) 0 1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    simp [rot90SL2Z, Matrix.mul_apply, Fin.sum_univ_two]
  · change (rot90SL2Z.1 * rot90SL2Z.1) 1 0 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0
    simp [rot90SL2Z, Matrix.mul_apply, Fin.sum_univ_two]
  · change (rot90SL2Z.1 * rot90SL2Z.1) 1 1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    simp [rot90SL2Z, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit `4`-element congruence stabilizer of `1 : Matrix (Fin 2) (Fin 2) ℝ` in `SL(2, ℤ)`. -/
theorem stabilizer_one_fin_two :
    {γ : SL(2, ℤ) | quadCongrSLZ γ 1 = 1} = {1, -1, rot90SL2Z, rot90SL2Z⁻¹} := by
  ext γ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hγ
    have hcol0 : (fun i ↦ γ.1 i 0) ∈ minimalIntVectors (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hval : intQuadVal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun i ↦ γ.1 i 0) = 1 := by
        rw [intQuadVal_col_eq_quadCongrSLZ_diag, hγ]
        rfl
      refine ⟨fun h0 ↦ zero_ne_one ((intQuadVal_zero_right 1).symm.trans (h0 ▸ hval)), ?_⟩
      rw [hval, arithMin_one]
    have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
      have hd := γ.2
      rwa [Matrix.det_fin_two] at hd
    have horth : γ.1 0 0 * γ.1 0 1 + γ.1 1 0 * γ.1 1 1 = 0 := by
      have h01 := congrFun (congrFun hγ 0) 1
      simp only [quadCongrSLZ, quadCongr, Matrix.mul_one, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_two,
        Matrix.one_apply_ne Fin.zero_ne_one] at h01
      exact_mod_cast h01
    rw [minimalIntVectors_one_fin_two] at hcol0
    rcases hcol0 with h0 | h0 | h0 | h0
    · have ha : γ.1 0 0 = 1 := congrFun h0 0
      have hc : γ.1 1 0 = 0 := congrFun h0 1
      rw [ha, hc] at horth hdet
      have hb : γ.1 0 1 = 0 := by linarith
      have hd : γ.1 1 1 = 1 := by linarith
      exact Or.inl (sl2z_ext ha hb hc hd)
    · have ha : γ.1 0 0 = -1 := congrFun h0 0
      have hc : γ.1 1 0 = 0 := congrFun h0 1
      rw [ha, hc] at horth hdet
      have hb : γ.1 0 1 = 0 := by linarith
      have hd : γ.1 1 1 = -1 := by linarith
      exact Or.inr (Or.inl (sl2z_ext ha hb hc hd))
    · have ha : γ.1 0 0 = 0 := congrFun h0 0
      have hc : γ.1 1 0 = 1 := congrFun h0 1
      rw [ha, hc] at horth hdet
      have hb : γ.1 0 1 = -1 := by linarith
      have hd : γ.1 1 1 = 0 := by linarith
      exact Or.inr (Or.inr (Or.inl (sl2z_ext ha hb hc hd)))
    · have ha : γ.1 0 0 = 0 := congrFun h0 0
      have hc : γ.1 1 0 = -1 := congrFun h0 1
      rw [ha, hc] at horth hdet
      have hb : γ.1 0 1 = 1 := by linarith
      have hd : γ.1 1 1 = 0 := by linarith
      have hinv : rot90SL2Z⁻¹ = ⟨Matrix.of ![![0, 1], ![-1, 0]], by simp [Matrix.det_fin_two]⟩ := by
        refine sl2z_ext ?_ ?_ ?_ ?_
        · change (Matrix.adjugate rot90SL2Z.1) 0 0 = 0
          simp [rot90SL2Z, Matrix.adjugate_fin_two]
        · change (Matrix.adjugate rot90SL2Z.1) 0 1 = 1
          simp [rot90SL2Z, Matrix.adjugate_fin_two]
        · change (Matrix.adjugate rot90SL2Z.1) 1 0 = -1
          simp [rot90SL2Z, Matrix.adjugate_fin_two]
        · change (Matrix.adjugate rot90SL2Z.1) 1 1 = 0
          simp [rot90SL2Z, Matrix.adjugate_fin_two]
      rw [hinv]
      exact Or.inr (Or.inr (Or.inr (sl2z_ext ha hb hc hd)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact quadCongrSLZ_one 1
    · rw [← rot90SL2Z_sq_eq_neg_one, quadCongrSLZ_mul, quadCongrSLZ_rot90SL2Z_one,
        quadCongrSLZ_rot90SL2Z_one]
    · exact quadCongrSLZ_rot90SL2Z_one
    · rw [← quadCongrSLZ_rot90SL2Z_one, quadCongrSLZ_inv_cancel, quadCongrSLZ_rot90SL2Z_one]

/-- The `2 × 2` hexagonal Eisenstein quadratic form `(2 / √3) • [1, 1/2; 1/2, 1]`. -/
noncomputable def hexForm2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 / Real.sqrt 3) • Matrix.of ![![1, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 1]]

private lemma hexForm2_quad_real (x : Fin 2 → ℝ) :
    dotProduct x (hexForm2.mulVec x) =
      (2 / Real.sqrt 3) * (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) := by
  rw [hexForm2, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Quadratic evaluation formula for `hexForm2` on `ℤ^2`. -/
theorem intQuadVal_hexForm2 (v : Fin 2 → ℤ) :
    intQuadVal hexForm2 v =
      (2 / Real.sqrt 3) * ((v 0 : ℝ) ^ 2 + (v 0 : ℝ) * (v 1 : ℝ) + (v 1 : ℝ) ^ 2) :=
  hexForm2_quad_real (Int.cast ∘ v)

/-- `hexForm2` is positive-definite. -/
theorem posDef_hexForm2 : hexForm2.PosDef := by
  have hscale_pos : (0 : ℝ) < 2 / Real.sqrt 3 := by
    positivity
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact matrix_fin_two_ext rfl (by simp [hexForm2]) (by simp [hexForm2]) rfl
  · rw [star_trivial, hexForm2_quad_real]
    have hsq_decomp : x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 = (x 0 + x 1 / 2) ^ 2 + (3 / 4) * x 1 ^ 2 := by
      ring
    rw [hsq_decomp]
    refine mul_pos hscale_pos ?_
    by_cases hx1 : x 1 = 0
    · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero fun h0 ↦ hx (vec_fin_two_ext h0 hx1)
      rw [hx1]
      linarith
    · have hsq1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      have hsq0 : 0 ≤ (x 0 + x 1 / 2) ^ 2 := sq_nonneg _
      linarith

/-- `hexForm2` has determinant `1`. -/
theorem det_hexForm2 : hexForm2.det = 1 := by
  rw [hexForm2, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := by
    positivity
  field_simp
  linarith

/-- `hexForm2` lies in `unitDetPosDefCone 2`. -/
theorem hexForm2_mem_unitDetPosDefCone : hexForm2 ∈ unitDetPosDefCone 2 :=
  ⟨posDef_hexForm2, det_hexForm2⟩

private lemma one_le_eisenstein_quad_of_ne_zero {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    1 ≤ v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 := by
  have hident : 4 * (v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2) = (2 * v 0 + v 1) ^ 2 + 3 * v 1 ^ 2 := by
    ring
  by_cases hv1 : v 1 = 0
  · have hp : 0 < v 0 ^ 2 := sq_pos_of_ne_zero fun h0 ↦ hv (vec_fin_two_ext h0 hv1)
    rw [hv1]
    omega
  · have hp : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1
    have hnn : 0 ≤ (2 * v 0 + v 1) ^ 2 := sq_nonneg _
    omega

/-- `hexForm2` attains Hermite's `n = 2` upper bound with equality: `arithMin hexForm2 = 2 / √3`. -/
theorem arithMin_hexForm2 : arithMin hexForm2 = 2 / Real.sqrt 3 := by
  have hscale_pos : (0 : ℝ) < 2 / Real.sqrt 3 := by
    positivity
  refine le_antisymm ?_ ((le_arithMin_iff posDef_hexForm2).mpr ?_)
  · have hle :=
      arithMin_le_intQuadVal posDef_hexForm2.posSemidef (vec_pair_ne_zero 1 0 (Or.inl one_ne_zero))
    rw [intQuadVal_hexForm2] at hle
    simpa using hle
  · intro v hv
    rw [intQuadVal_hexForm2]
    have hint : (1 : ℝ) ≤ (v 0 : ℝ) ^ 2 + (v 0 : ℝ) * (v 1 : ℝ) + (v 1 : ℝ) ^ 2 := by
      exact_mod_cast one_le_eisenstein_quad_of_ne_zero hv
    nlinarith

/-- Explicit `6`-element minimal vector set of the hexagonal Eisenstein form `hexForm2`. -/
theorem minimalIntVectors_hexForm2 :
    minimalIntVectors hexForm2 =
      {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]} := by
  have hscale_ne : (2 / Real.sqrt 3 : ℝ) ≠ 0 := by
    positivity
  ext v
  rw [mem_minimalIntVectors_iff, arithMin_hexForm2, intQuadVal_hexForm2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hval⟩
    have hreal : (v 0 : ℝ) ^ 2 + (v 0 : ℝ) * (v 1 : ℝ) + (v 1 : ℝ) ^ 2 = 1 :=
      mul_left_cancel₀ hscale_ne (by linarith)
    have hint : v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 = 1 := by
      exact_mod_cast hreal
    have h4 : (2 * v 0 + v 1) ^ 2 + 3 * v 1 ^ 2 = 4 := by
      linarith
    have hnn : 0 ≤ (2 * v 0 + v 1) ^ 2 := sq_nonneg _
    have hb_cases : v 1 = 0 ∨ v 1 = 1 ∨ v 1 = -1 := by
      by_cases hb0 : v 1 = 0
      · exact Or.inl hb0
      · have hp : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hb0
        exact Or.inr (sq_eq_one_iff.mp (by omega : v 1 ^ 2 = 1))
    rcases hb_cases with hb0 | hb1 | hbm1
    · rw [hb0] at hint
      have ha_sq : v 0 ^ 2 = 1 := by
        linarith [show v 0 ^ 2 + v 0 * 0 + 0 ^ 2 = v 0 ^ 2 by ring]
      rcases sq_eq_one_iff.mp ha_sq with ha1 | ham1
      · exact Or.inl (vec_fin_two_ext ha1 hb0)
      · exact Or.inr (Or.inl (vec_fin_two_ext ham1 hb0))
    · rw [hb1] at hint
      have hprod : v 0 * (v 0 + 1) = 0 := by
        linarith [show v 0 ^ 2 + v 0 * 1 + 1 ^ 2 = v 0 * (v 0 + 1) + 1 by ring]
      rcases mul_eq_zero.mp hprod with ha0 | ham1
      · exact Or.inr (Or.inr (Or.inl (vec_fin_two_ext ha0 hb1)))
      · have ha : v 0 = -1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (vec_fin_two_ext ha hb1)))))
    · rw [hbm1] at hint
      have hprod : v 0 * (v 0 - 1) = 0 := by
        linarith [show v 0 ^ 2 + v 0 * (-1) + (-1) ^ 2 = v 0 * (v 0 - 1) + 1 by ring]
      rcases mul_eq_zero.mp hprod with ha0 | ha1
      · exact Or.inr (Or.inr (Or.inr (Or.inl (vec_fin_two_ext ha0 hbm1))))
      · have ha : v 0 = 1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (vec_fin_two_ext ha hbm1)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨vec_pair_ne_zero 1 0 (Or.inl one_ne_zero), by simp⟩
    · exact ⟨vec_pair_ne_zero (-1) 0 (Or.inl (by norm_num)), by simp⟩
    · exact ⟨vec_pair_ne_zero 0 1 (Or.inr one_ne_zero), by simp⟩
    · exact ⟨vec_pair_ne_zero 0 (-1) (Or.inr (by norm_num)), by simp⟩
    · refine ⟨vec_pair_ne_zero 1 (-1) (Or.inl one_ne_zero), ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · refine ⟨vec_pair_ne_zero (-1) 1 (Or.inl (by norm_num)), ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- Degenerate positive-semidefinite `2 × 2` matrix `[1, 0; 0, 0]`. -/
def degSemidefForm2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, (0 : ℝ)]]

/-- `degSemidefForm2` is positive-semidefinite. -/
theorem posSemidef_degSemidefForm2 : degSemidefForm2.PosSemidef := by
  have hdiag : degSemidefForm2 = Matrix.diagonal ![1, (0 : ℝ)] :=
    matrix_fin_two_ext (by simp [degSemidefForm2]) (by simp [degSemidefForm2])
      (by simp [degSemidefForm2]) (by simp [degSemidefForm2])
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · norm_num
  · norm_num

/-- `degSemidefForm2` is not positive-definite. -/
theorem not_posDef_degSemidefForm2 : ¬ degSemidefForm2.PosDef := by
  intro hpos
  have h11 : 0 < degSemidefForm2 1 1 := hpos.diag_pos (i := 1)
  simp [degSemidefForm2] at h11

/-- Integer quadratic value of `degSemidefForm2` depends only on the first coordinate. -/
@[scoped simp]
theorem intQuadVal_degSemidefForm2 (v : Fin 2 → ℤ) :
    intQuadVal degSemidefForm2 v = (v 0 : ℝ) ^ 2 := by
  simp only [intQuadVal, degSemidefForm2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply]
  ring

/-- `degSemidefForm2` has arithmetic minimum `0` on `ℤ^2 \ {0}`. -/
@[scoped simp]
theorem arithMin_degSemidefForm2 : arithMin degSemidefForm2 = 0 := by
  refine le_antisymm ?_ (Real.sInf_nonneg ?_)
  · have hle :=
      arithMin_le_intQuadVal posSemidef_degSemidefForm2 (vec_pair_ne_zero 0 1 (Or.inr one_ne_zero))
    simpa using hle
  · rintro r ⟨v, _, rfl⟩
    rw [intQuadVal_degSemidefForm2]
    exact sq_nonneg (v 0 : ℝ)

/-- **Failure of sublevel finiteness without positive-definiteness**: the `0`-sublevel set of
`degSemidefForm2` in `ℤ^2` is infinite. -/
theorem infinite_sublevel_degSemidefForm2 :
    {v : Fin 2 → ℤ | intQuadVal degSemidefForm2 v ≤ 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ ↦ (![0, k] : Fin 2 → ℤ)) ?_ ?_
  · exact fun _ _ h ↦ congrFun h 1
  · intro k
    simp

/-- Unipotent shear `[1, 0; k, 1] ∈ SL(2, ℤ)` (whose transpose is `[1, k; 0, 1]`) for `k : ℤ`. -/
def lowerShearSL2Z (k : ℤ) : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, 0], ![k, 1]], by simp [Matrix.det_fin_two]⟩

@[scoped simp]
theorem lowerShearSL2Z_zero : lowerShearSL2Z 0 = 1 :=
  sl2z_ext (by simp [lowerShearSL2Z]) (by simp [lowerShearSL2Z])
    (by simp [lowerShearSL2Z]) (by simp [lowerShearSL2Z])

/-- Additivity `lowerShearSL2Z (k₁ + k₂) = lowerShearSL2Z k₁ * lowerShearSL2Z k₂`. -/
theorem lowerShearSL2Z_add (k₁ k₂ : ℤ) :
    lowerShearSL2Z (k₁ + k₂) = lowerShearSL2Z k₁ * lowerShearSL2Z k₂ := by
  refine sl2z_ext ?_ ?_ ?_ ?_
  · change (lowerShearSL2Z (k₁ + k₂)).1 0 0 = ((lowerShearSL2Z k₁).1 * (lowerShearSL2Z k₂).1) 0 0
    simp [lowerShearSL2Z, Matrix.mul_apply, Fin.sum_univ_two]
  · change (lowerShearSL2Z (k₁ + k₂)).1 0 1 = ((lowerShearSL2Z k₁).1 * (lowerShearSL2Z k₂).1) 0 1
    simp [lowerShearSL2Z, Matrix.mul_apply, Fin.sum_univ_two]
  · change (lowerShearSL2Z (k₁ + k₂)).1 1 0 = ((lowerShearSL2Z k₁).1 * (lowerShearSL2Z k₂).1) 1 0
    simp [lowerShearSL2Z, Matrix.mul_apply, Fin.sum_univ_two]
  · change (lowerShearSL2Z (k₁ + k₂)).1 1 1 = ((lowerShearSL2Z k₁).1 * (lowerShearSL2Z k₂).1) 1 1
    simp [lowerShearSL2Z, Matrix.mul_apply, Fin.sum_univ_two]

/-- The shear family `k ↦ lowerShearSL2Z k` is injective. -/
theorem lowerShearSL2Z_injective : Function.Injective lowerShearSL2Z := by
  intro k₁ k₂ h
  have h10 := congrArg (fun γ : SL(2, ℤ) ↦ γ.1 1 0) h
  simpa [lowerShearSL2Z] using h10

/-- Every shear `lowerShearSL2Z k` fixes `degSemidefForm2` under right congruence `quadCongrSLZ`. -/
@[scoped simp]
theorem quadCongrSLZ_lowerShearSL2Z_degSemidefForm2 (k : ℤ) :
    quadCongrSLZ (lowerShearSL2Z k) degSemidefForm2 = degSemidefForm2 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  · rw [quadCongrSLZ, quadCongr_apply]
    simp [lowerShearSL2Z, degSemidefForm2, Fin.sum_univ_two]
  · rw [quadCongrSLZ, quadCongr_apply]
    simp [lowerShearSL2Z, degSemidefForm2, Fin.sum_univ_two]
  · rw [quadCongrSLZ, quadCongr_apply]
    simp [lowerShearSL2Z, degSemidefForm2, Fin.sum_univ_two]
  · rw [quadCongrSLZ, quadCongr_apply]
    simp [lowerShearSL2Z, degSemidefForm2, Fin.sum_univ_two]

/-- **Failure of stabilizer finiteness without positive-definiteness**: `degSemidefForm2` has an
infinite congruence stabilizer in `SL(2, ℤ)`. -/
theorem infinite_stabilizer_degSemidefForm2 :
    {γ : SL(2, ℤ) | quadCongrSLZ γ degSemidefForm2 = degSemidefForm2}.Infinite := by
  refine Set.infinite_of_injective_forall_mem lowerShearSL2Z_injective ?_
  intro k
  exact quadCongrSLZ_lowerShearSL2Z_degSemidefForm2 k

end Algebra.ArithmeticGroups.MinimalVectors
