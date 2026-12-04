/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Matrix Formal Power Series Coefficient Extraction and Neumann Series Inversion

Reusable matrix-valued formal power series calculus over an arbitrary commutative ring `R` and
finite index type `B`, proved using only standard Lean axioms:

1. **Degreewise coefficient extraction and constant-matrix lifting**:
   `PaperLib.Matrix.coeffPowerSeries d M` extracts the degree-`d` coefficient matrix of
   `M : Matrix B B (PowerSeries R)`, satisfying `R`-linearity (`zero`, `add`, `smul`, `sum`, `neg`,
   `sub`), `coeffPowerSeries_one`, and the matrix Cauchy product formula `coeffPowerSeries_mul`.
   The ring homomorphism
   `PaperLib.Matrix.powerSeriesC : Matrix B B R →+* Matrix B B (PowerSeries R)`
   embeds constant matrices entrywise via `PowerSeries.C`.
2. **Matrix geometric / Neumann series inversion**:
   Given an invertible base matrix `g : Matrix B B R` (`hg : IsUnit g.det`) and a perturbation
   `F' : Matrix B B (PowerSeries R)` with zero constant term (`hF'`),
   `PaperLib.Matrix.geomSeriesInv` constructs `(powerSeriesC g + F')⁻¹` entrywise so that its
   degree-`d` coefficient matrix equals $\sum_{m=0}^{d} (-1)^m g^{-1} (F' g^{-1})^m \big|_{q^d}$,
   proves two-sided inversion `mul_geomSeriesInv` and `geomSeriesInv_mul`, unitness
   `isUnit_powerSeriesC_add`, uniqueness of one-sided inverses `eq_geomSeriesInv_of_mul_eq_one`,
   and the explicit bilinear contraction formula `sum_mul_geomSeriesInv_mul_eq` for vectors
   `u, v : B → PowerSeries R`.
3. **Concrete `[Nontrivial R]` witnesses**:
   An explicit `Fin 2` upper-triangular unipotent plus lower-shear witness verifying nontrivial
   invertibility and degree-1 expansion, alongside negative witnesses on `Fin 2` where a nonzero
   constant term in `F'` destroys invertibility.

## Main definitions

- `PaperLib.Matrix.coeffPowerSeries`: degree-`d` coefficient matrix of a matrix of formal power
  series.
- `PaperLib.Matrix.powerSeriesC`: ring homomorphism embedding constant matrices into
  `Matrix B B (PowerSeries R)` entrywise via `PowerSeries.C`.
- `PaperLib.Matrix.geomSeriesInv`: matrix Neumann geometric-series inverse of
  `powerSeriesC g + F'`.
- `PaperLib.Matrix.upperTriangularTwo`, `PaperLib.Matrix.lowerShearTwo`: concrete `2 × 2` test
  matrices over `R` and `PowerSeries R`.

## Main results

- `PaperLib.Matrix.ext_coeffPowerSeries`, `PaperLib.Matrix.coeffPowerSeries_zero`,
  `PaperLib.Matrix.coeffPowerSeries_add`, `PaperLib.Matrix.coeffPowerSeries_smul`,
  `PaperLib.Matrix.coeffPowerSeries_sum`, `PaperLib.Matrix.coeffPowerSeries_neg`,
  `PaperLib.Matrix.coeffPowerSeries_sub`, `PaperLib.Matrix.coeffPowerSeries_one`,
  `PaperLib.Matrix.coeffPowerSeries_mul`: linearity, extensionality, and Cauchy product formula.
- `PaperLib.Matrix.coeffPowerSeries_powerSeriesC`, `PaperLib.Matrix.powerSeriesC_mul`,
  `PaperLib.Matrix.powerSeriesC_one`, `PaperLib.Matrix.coeffPowerSeries_powerSeriesC_mul`,
  `PaperLib.Matrix.coeffPowerSeries_mul_powerSeriesC`: constant-matrix embedding lemmas.
- `PaperLib.Matrix.coeffPowerSeries_geomSeriesInv`,
  `PaperLib.Matrix.coeffPowerSeries_zero_geomSeriesInv`, `PaperLib.Matrix.mul_geomSeriesInv`,
  `PaperLib.Matrix.geomSeriesInv_mul`, `PaperLib.Matrix.isUnit_powerSeriesC_add`,
  `PaperLib.Matrix.eq_geomSeriesInv_of_mul_eq_one`,
  `PaperLib.Matrix.eq_geomSeriesInv_of_eq_one_mul`, `PaperLib.Matrix.geomSeriesInv_zero`,
  `PaperLib.Matrix.coeff_sum_mul_geomSeriesInv_mul`,
  `PaperLib.Matrix.sum_mul_geomSeriesInv_mul_eq`: Neumann-series inversion, uniqueness, and
  bilinear contraction formula.
- `PaperLib.Matrix.isUnit_det_upperTriangularTwo`,
  `PaperLib.Matrix.isUnit_powerSeriesC_upperTriangularTwo_add_shear`,
  `PaperLib.Matrix.not_isUnit_powerSeriesC_one_add_neg_one`,
  `PaperLib.Matrix.not_isUnit_powerSeriesC_one_add_projZero`: positive and negative `Fin 2`
  witnesses over any nontrivial commutative ring.

## References

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995. DOI: `10.1007/978-1-4612-5350-1`.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics 211, Springer, 2002.
  DOI: `10.1007/978-1-4613-0041-0`.
- J. W. Brewer, *Power Series over Commutative Rings*, Lecture Notes in Pure and Applied
  Mathematics 64, Marcel Dekker, 1981.
- Y.-P. Lee, "Quantum K-theory, I: Foundations", *Duke Mathematical Journal* 121 (2004), no. 3,
  389–424. DOI: `10.1215/S0012-7094-04-12131-1`.

## Tags

matrix power series, Neumann series, geometric series inversion, formal power series,
quantum K-theory
-/

public section

open scoped BigOperators

namespace PaperLib.Matrix

/-! ### 1. Coefficient Extraction and Constant-Matrix Lifting -/

section CoeffPowerSeries

variable {B R : Type*}

/-- Extract the degree-`d` coefficient matrix `[q^d] M` of a matrix of formal power series
`M : Matrix B B (PowerSeries R)`. -/
@[expose] noncomputable def coeffPowerSeries [Semiring R] (d : ℕ)
    (M : Matrix B B (PowerSeries R)) : Matrix B B R :=
  Matrix.of fun i j ↦ PowerSeries.coeff d (M i j)

/-- Definitional unfolding of `PaperLib.Matrix.coeffPowerSeries`. -/
theorem coeffPowerSeries_def [Semiring R] (d : ℕ) (M : Matrix B B (PowerSeries R)) :
    coeffPowerSeries d M = Matrix.of fun i j ↦ PowerSeries.coeff d (M i j) :=
  rfl

@[simp, grind =]
theorem coeffPowerSeries_apply [Semiring R] (d : ℕ) (M : Matrix B B (PowerSeries R)) (i j : B) :
    coeffPowerSeries d M i j = PowerSeries.coeff d (M i j) :=
  rfl

/-- Two matrices of formal power series are equal if all their degree-`d` coefficient matrices
agree. -/
theorem ext_coeffPowerSeries [Semiring R] {A C : Matrix B B (PowerSeries R)}
    (h : ∀ d : ℕ, coeffPowerSeries d A = coeffPowerSeries d C) : A = C := by
  ext i j d
  exact congrArg (fun M : Matrix B B R ↦ M i j) (h d)

@[simp, grind =]
theorem coeffPowerSeries_zero [Semiring R] (d : ℕ) :
    coeffPowerSeries d (0 : Matrix B B (PowerSeries R)) = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem coeffPowerSeries_add [Semiring R] (d : ℕ) (A C : Matrix B B (PowerSeries R)) :
    coeffPowerSeries d (A + C) = coeffPowerSeries d A + coeffPowerSeries d C := by
  ext i j
  simp

@[simp, grind =]
theorem coeffPowerSeries_smul {S : Type*} [Semiring R] [Semiring S] [Module R S] (d : ℕ)
    (c : R) (A : Matrix B B (PowerSeries S)) :
    coeffPowerSeries d (c • A) = c • coeffPowerSeries d A := by
  ext i j
  simp

@[simp, grind =]
theorem coeffPowerSeries_sum {ι : Type*} [Semiring R] (d : ℕ) (s : Finset ι)
    (f : ι → Matrix B B (PowerSeries R)) :
    coeffPowerSeries d (∑ k ∈ s, f k) = ∑ k ∈ s, coeffPowerSeries d (f k) := by
  ext i j
  simp [Matrix.sum_apply]

@[simp, grind =]
theorem coeffPowerSeries_neg [Ring R] (d : ℕ) (A : Matrix B B (PowerSeries R)) :
    coeffPowerSeries d (-A) = -coeffPowerSeries d A := by
  ext i j
  simp

@[simp, grind =]
theorem coeffPowerSeries_sub [Ring R] (d : ℕ) (A C : Matrix B B (PowerSeries R)) :
    coeffPowerSeries d (A - C) = coeffPowerSeries d A - coeffPowerSeries d C := by
  ext i j
  simp

@[simp, grind =]
theorem coeffPowerSeries_one [DecidableEq B] [Semiring R] (d : ℕ) :
    coeffPowerSeries d (1 : Matrix B B (PowerSeries R)) =
      if d = 0 then (1 : Matrix B B R) else 0 := by
  ext i j
  by_cases hij : i = j <;> by_cases hd : d = 0 <;> simp [hij, hd, Matrix.one_apply]

/-- Matrix Cauchy product formula for degree-`d` coefficient extraction. -/
theorem coeffPowerSeries_mul [Fintype B] [Semiring R] (d : ℕ)
    (A C : Matrix B B (PowerSeries R)) :
    coeffPowerSeries d (A * C) =
      ∑ p ∈ Finset.antidiagonal d, coeffPowerSeries p.1 A * coeffPowerSeries p.2 C := by
  ext i j
  simp only [coeffPowerSeries_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul,
    Matrix.sum_apply]
  rw [Finset.sum_comm]

/-- A matrix of formal power series whose entries have zero constant term satisfies
`coeffPowerSeries 0 M = 0`. -/
theorem coeffPowerSeries_zero_eq_zero_of_constantCoeff [Semiring R]
    {M : Matrix B B (PowerSeries R)} (hM : ∀ i j, PowerSeries.constantCoeff (M i j) = 0) :
    coeffPowerSeries 0 M = 0 := by
  ext i j
  simpa using hM i j

end CoeffPowerSeries

section PowerSeriesC

variable {B R : Type*} [Fintype B] [DecidableEq B] [Semiring R]

/-- Ring homomorphism embedding constant matrices `Matrix B B R` into `Matrix B B (PowerSeries R)`
entrywise via `PowerSeries.C`. -/
@[expose] noncomputable def powerSeriesC : Matrix B B R →+* Matrix B B (PowerSeries R) :=
  (PowerSeries.C : R →+* PowerSeries R).mapMatrix

/-- Definitional unfolding of `PaperLib.Matrix.powerSeriesC`. -/
theorem powerSeriesC_def :
    (powerSeriesC : Matrix B B R →+* Matrix B B (PowerSeries R)) =
      (PowerSeries.C : R →+* PowerSeries R).mapMatrix :=
  rfl

@[simp, grind =]
theorem powerSeriesC_apply (g : Matrix B B R) (i j : B) :
    powerSeriesC g i j = PowerSeries.C (g i j) :=
  rfl

@[simp, grind =]
theorem coeffPowerSeries_powerSeriesC (d : ℕ) (g : Matrix B B R) :
    coeffPowerSeries d (powerSeriesC g) = if d = 0 then g else 0 := by
  ext i j
  by_cases hd : d = 0 <;> simp [hd, PowerSeries.coeff_C]

/-- `PaperLib.Matrix.powerSeriesC` preserves matrix multiplication. -/
theorem powerSeriesC_mul (g h : Matrix B B R) :
    powerSeriesC (g * h) = powerSeriesC g * powerSeriesC h :=
  map_mul powerSeriesC g h

/-- `PaperLib.Matrix.powerSeriesC` sends the identity matrix to `1`. -/
theorem powerSeriesC_one : powerSeriesC (1 : Matrix B B R) = 1 :=
  map_one powerSeriesC

@[simp, grind =]
theorem coeffPowerSeries_powerSeriesC_mul (d : ℕ) (g : Matrix B B R)
    (A : Matrix B B (PowerSeries R)) :
    coeffPowerSeries d (powerSeriesC g * A) = g * coeffPowerSeries d A := by
  ext i j
  simp [Matrix.mul_apply]

@[simp, grind =]
theorem coeffPowerSeries_mul_powerSeriesC (d : ℕ) (A : Matrix B B (PowerSeries R))
    (g : Matrix B B R) :
    coeffPowerSeries d (A * powerSeriesC g) = coeffPowerSeries d A * g := by
  ext i j
  simp [Matrix.mul_apply]

end PowerSeriesC

/-! ### 2. Matrix Geometric / Neumann Series Inversion -/

section GeomSeriesInv

variable {B R : Type*} [Fintype B] [DecidableEq B]

/-- If `M : Matrix B B (PowerSeries R)` has zero constant term matrix (`coeffPowerSeries 0 M = 0`),
then `coeffPowerSeries d (M ^ m) = 0` whenever `d < m`. -/
theorem coeffPowerSeries_pow_eq_zero_of_lt [Semiring R] {M : Matrix B B (PowerSeries R)}
    (hM : coeffPowerSeries 0 M = 0) :
    ∀ {m d : ℕ}, d < m → coeffPowerSeries d (M ^ m) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, d, hdm => by
    rw [pow_succ', coeffPowerSeries_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    rcases hp1 : p.1 with _ | k
    · rw [hM, Matrix.zero_mul]
    · have hp2 : p.2 < m := by omega
      rw [coeffPowerSeries_pow_eq_zero_of_lt hM hp2, Matrix.mul_zero]

/-- If `coeffPowerSeries 0 M = 0`, then `coeffPowerSeries d (A * M ^ m) = 0` for all `d < m`. -/
theorem coeffPowerSeries_mul_pow_eq_zero_of_lt [Semiring R] (A : Matrix B B (PowerSeries R))
    {M : Matrix B B (PowerSeries R)} (hM : coeffPowerSeries 0 M = 0) {m d : ℕ} (hdm : d < m) :
    coeffPowerSeries d (A * M ^ m) = 0 := by
  rw [coeffPowerSeries_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  have hp2 : p.2 < m := by omega
  rw [coeffPowerSeries_pow_eq_zero_of_lt hM hp2, Matrix.mul_zero]

variable [CommRing R]

/-- Matrix geometric / Neumann series inverse `(powerSeriesC g + F')⁻¹` of a power-series
matrix perturbation `powerSeriesC g + F'` where `IsUnit g.det` and `F'` has zero constant term. -/
@[expose] noncomputable def geomSeriesInv (g : Matrix B B R) (F' : Matrix B B (PowerSeries R)) :
    Matrix B B (PowerSeries R) :=
  Matrix.of fun i j ↦ PowerSeries.mk fun d ↦
    (∑ m ∈ Finset.range (d + 1),
      (-1 : R) ^ m •
        coeffPowerSeries d (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m)) i j

/-- Definitional unfolding of `PaperLib.Matrix.geomSeriesInv`. -/
theorem geomSeriesInv_def (g : Matrix B B R) (F' : Matrix B B (PowerSeries R)) :
    geomSeriesInv g F' =
      Matrix.of fun i j ↦ PowerSeries.mk fun d ↦
        (∑ m ∈ Finset.range (d + 1),
          (-1 : R) ^ m •
            coeffPowerSeries d (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m)) i j :=
  rfl

/-- Explicit finite-sum formula for the degree-`d` coefficient matrix of `geomSeriesInv`. -/
theorem coeffPowerSeries_geomSeriesInv (g : Matrix B B R) (F' : Matrix B B (PowerSeries R))
    (d : ℕ) :
    coeffPowerSeries d (geomSeriesInv g F') =
      ∑ m ∈ Finset.range (d + 1),
        (-1 : R) ^ m •
          coeffPowerSeries d (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m) := by
  ext i j
  simp [geomSeriesInv_def]

/-- The degree-`0` coefficient matrix of `geomSeriesInv g F'` equals `g⁻¹`. -/
@[simp, grind =]
theorem coeffPowerSeries_zero_geomSeriesInv (g : Matrix B B R) (F' : Matrix B B (PowerSeries R)) :
    coeffPowerSeries 0 (geomSeriesInv g F') = g⁻¹ := by
  rw [coeffPowerSeries_geomSeriesInv]
  simp

private noncomputable def geomPartialSum (g : Matrix B B R)
    (F' : Matrix B B (PowerSeries R)) (N : ℕ) : Matrix B B (PowerSeries R) :=
  ∑ m ∈ Finset.range N, (-1 : R) ^ m • (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m)

private lemma coeffPowerSeries_zero_pert_mul_inv (g : Matrix B B R)
    {F' : Matrix B B (PowerSeries R)} (hF' : ∀ i j, PowerSeries.constantCoeff (F' i j) = 0) :
    coeffPowerSeries 0 (F' * powerSeriesC g⁻¹) = 0 := by
  rw [coeffPowerSeries_mul_powerSeriesC, coeffPowerSeries_zero_eq_zero_of_constantCoeff hF',
    Matrix.zero_mul]

private lemma coeffPowerSeries_geomSeriesInv_eq_partialSum (g : Matrix B B R)
    (F' : Matrix B B (PowerSeries R))
    (hF' : ∀ i j, PowerSeries.constantCoeff (F' i j) = 0) {d N : ℕ} (hdN : d < N) :
    coeffPowerSeries d (geomSeriesInv g F') =
      coeffPowerSeries d (geomPartialSum g F' N) := by
  rw [coeffPowerSeries_geomSeriesInv, geomPartialSum, coeffPowerSeries_sum]
  simp_rw [coeffPowerSeries_smul]
  have hsub : Finset.range (d + 1) ⊆ Finset.range N :=
    Finset.range_mono (Nat.succ_le_of_lt hdN)
  refine Finset.sum_subset hsub fun m hm hmnot ↦ ?_
  have hdm : d < m := by
    simp only [Finset.mem_range, not_lt] at hm hmnot
    omega
  rw [coeffPowerSeries_mul_pow_eq_zero_of_lt (powerSeriesC g⁻¹)
    (coeffPowerSeries_zero_pert_mul_inv g hF') hdm, smul_zero]

private lemma add_mul_geomPartialSum (g : Matrix B B R) (hg : IsUnit g.det)
    (F' : Matrix B B (PowerSeries R)) (N : ℕ) :
    (powerSeriesC g + F') * geomPartialSum g F' N =
      1 - (-1 : R) ^ N • (F' * powerSeriesC g⁻¹) ^ N := by
  set M : Matrix B B (PowerSeries R) := F' * powerSeriesC g⁻¹
  have hginv : powerSeriesC g * powerSeriesC g⁻¹ = (1 : Matrix B B (PowerSeries R)) := by
    rw [← powerSeriesC_mul, Matrix.mul_nonsing_inv g hg, powerSeriesC_one]
  rw [geomPartialSum, Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.range N,
      (powerSeriesC g + F') * ((-1 : R) ^ m • (powerSeriesC g⁻¹ * M ^ m)) =
        (-1 : R) ^ m • M ^ m - (-1 : R) ^ (m + 1) • M ^ (m + 1) := by
    intro m _
    rw [Matrix.mul_smul, add_mul, ← Matrix.mul_assoc (powerSeriesC g), hginv, Matrix.one_mul,
      ← Matrix.mul_assoc F', show F' * powerSeriesC g⁻¹ = M from rfl, ← pow_succ',
      smul_add, sub_eq_add_neg]
    congr 1
    rw [show (-1 : R) ^ (m + 1) = -((-1 : R) ^ m) by rw [pow_succ, mul_neg, mul_one],
      neg_smul, neg_neg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun m ↦ (-1 : R) ^ m • M ^ m) N]
  simp

/-- **Right matrix Neumann-series inversion**:
`(powerSeriesC g + F') * geomSeriesInv g F' = 1` when `IsUnit g.det` and `F'` has zero constant
term. -/
theorem mul_geomSeriesInv (g : Matrix B B R) (hg : IsUnit g.det)
    (F' : Matrix B B (PowerSeries R))
    (hF' : ∀ i j, PowerSeries.constantCoeff (F' i j) = 0) :
    (powerSeriesC g + F') * geomSeriesInv g F' = 1 := by
  refine ext_coeffPowerSeries fun d ↦ ?_
  have hmul :
      coeffPowerSeries d ((powerSeriesC g + F') * geomSeriesInv g F') =
        coeffPowerSeries d ((powerSeriesC g + F') * geomPartialSum g F' (d + 1)) := by
    rw [coeffPowerSeries_mul, coeffPowerSeries_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 < d + 1 := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [coeffPowerSeries_geomSeriesInv_eq_partialSum g F' hF' hp2]
  rw [hmul, add_mul_geomPartialSum g hg F' (d + 1), coeffPowerSeries_sub, coeffPowerSeries_smul,
    coeffPowerSeries_pow_eq_zero_of_lt (coeffPowerSeries_zero_pert_mul_inv g hF')
      (Nat.lt_succ_self d),
    smul_zero, sub_zero]

/-- **Left matrix Neumann-series inversion**:
`geomSeriesInv g F' * (powerSeriesC g + F') = 1` when `IsUnit g.det` and `F'` has zero constant
term. -/
theorem geomSeriesInv_mul (g : Matrix B B R) (hg : IsUnit g.det)
    (F' : Matrix B B (PowerSeries R))
    (hF' : ∀ i j, PowerSeries.constantCoeff (F' i j) = 0) :
    geomSeriesInv g F' * (powerSeriesC g + F') = 1 :=
  mul_eq_one_comm.mp (mul_geomSeriesInv g hg F' hF')

/-- Any perturbation `powerSeriesC g + F'` of a determinant-unit matrix `g` by a matrix `F'` with
zero constant term is a unit in `Matrix B B (PowerSeries R)`. -/
theorem isUnit_powerSeriesC_add (g : Matrix B B R) (hg : IsUnit g.det)
    (F' : Matrix B B (PowerSeries R))
    (hF' : ∀ i j, PowerSeries.constantCoeff (F' i j) = 0) :
    IsUnit (powerSeriesC g + F') :=
  ⟨⟨powerSeriesC g + F', geomSeriesInv g F',
    mul_geomSeriesInv g hg F' hF', geomSeriesInv_mul g hg F' hF'⟩, rfl⟩

/-- Uniqueness of the right inverse of `powerSeriesC g + F'`. -/
theorem eq_geomSeriesInv_of_mul_eq_one (g : Matrix B B R) (hg : IsUnit g.det)
    (F' : Matrix B B (PowerSeries R))
    (hF' : ∀ i j, PowerSeries.constantCoeff (F' i j) = 0)
    {M : Matrix B B (PowerSeries R)} (hM : (powerSeriesC g + F') * M = 1) :
    M = geomSeriesInv g F' := by
  calc
    M = 1 * M := (Matrix.one_mul M).symm
    _ = (geomSeriesInv g F' * (powerSeriesC g + F')) * M := by
      rw [geomSeriesInv_mul g hg F' hF']
    _ = geomSeriesInv g F' * ((powerSeriesC g + F') * M) := Matrix.mul_assoc _ _ _
    _ = geomSeriesInv g F' := by rw [hM, Matrix.mul_one]

/-- Uniqueness of the left inverse of `powerSeriesC g + F'`. -/
theorem eq_geomSeriesInv_of_eq_one_mul (g : Matrix B B R) (hg : IsUnit g.det)
    (F' : Matrix B B (PowerSeries R))
    (hF' : ∀ i j, PowerSeries.constantCoeff (F' i j) = 0)
    {M : Matrix B B (PowerSeries R)} (hM : M * (powerSeriesC g + F') = 1) :
    M = geomSeriesInv g F' :=
  eq_geomSeriesInv_of_mul_eq_one g hg F' hF' (mul_eq_one_comm.mp hM)

@[simp]
theorem geomSeriesInv_zero (g : Matrix B B R) (hg : IsUnit g.det) :
    geomSeriesInv g (0 : Matrix B B (PowerSeries R)) = powerSeriesC g⁻¹ := by
  refine (eq_geomSeriesInv_of_mul_eq_one g hg 0 (fun _ _ ↦ map_zero _) ?_).symm
  rw [add_zero, ← powerSeriesC_mul, Matrix.mul_nonsing_inv g hg, powerSeriesC_one]

private lemma coeff_mul_eq_of_coeff_le {f₁ f₂ : PowerSeries R} {d : ℕ}
    (hf : ∀ k ≤ d, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂) (a b : PowerSeries R) :
    PowerSeries.coeff d (a * f₁ * b) = PowerSeries.coeff d (a * f₂ * b) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : p.1 ≤ d := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  congr 1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq2 : q.2 ≤ d := by
    have := Finset.mem_antidiagonal.mp hq
    omega
  rw [hf q.2 hq2]

/-- Degree-`d` coefficient of `∑ α, ∑ β, u α * (g + F')⁻¹ α β * v β`. -/
theorem coeff_sum_mul_geomSeriesInv_mul (g : Matrix B B R)
    (F' : Matrix B B (PowerSeries R))
    (hF' : ∀ i j, PowerSeries.constantCoeff (F' i j) = 0)
    (u v : B → PowerSeries R) (d : ℕ) :
    PowerSeries.coeff d (∑ α, ∑ β, u α * geomSeriesInv g F' α β * v β) =
      ∑ m ∈ Finset.range (d + 1), (-1 : R) ^ m *
        PowerSeries.coeff d (∑ α, ∑ β,
          u α * (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m) α β * v β) := by
  have htrunc : ∀ α β,
      PowerSeries.coeff d (u α * geomSeriesInv g F' α β * v β) =
        ∑ m ∈ Finset.range (d + 1), (-1 : R) ^ m *
          PowerSeries.coeff d
            (u α * (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m) α β * v β) := by
    intro α β
    have hcoeff :
        PowerSeries.coeff d (u α * geomSeriesInv g F' α β * v β) =
          PowerSeries.coeff d (u α * geomPartialSum g F' (d + 1) α β * v β) := by
      refine coeff_mul_eq_of_coeff_le (fun k hk ↦ ?_) (u α) (v β)
      have hkN : k < d + 1 := Nat.lt_succ_of_le hk
      simpa only [coeffPowerSeries_apply] using
        congrFun (congrFun (coeffPowerSeries_geomSeriesInv_eq_partialSum g F' hF' hkN) α) β
    have hentry :
        u α * geomPartialSum g F' (d + 1) α β * v β =
          ∑ m ∈ Finset.range (d + 1), (-1 : R) ^ m •
            (u α * (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m) α β * v β) := by
      have hsum : geomPartialSum g F' (d + 1) α β =
          ∑ m ∈ Finset.range (d + 1),
            (-1 : R) ^ m • (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m) α β := by
        rw [geomPartialSum, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun m _ ↦ rfl
      rw [hsum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hcoeff, hentry, map_sum]
    simp only [PowerSeries.coeff_smul, smul_eq_mul]
  simp only [map_sum, htrunc]
  calc
    ∑ α, ∑ β, ∑ m ∈ Finset.range (d + 1),
        (-1 : R) ^ m *
          PowerSeries.coeff d
            (u α * (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m) α β * v β)
        = ∑ α, ∑ m ∈ Finset.range (d + 1), ∑ β,
            (-1 : R) ^ m *
              PowerSeries.coeff d
                (u α * (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m) α β * v β) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m ∈ Finset.range (d + 1), ∑ α, ∑ β,
            (-1 : R) ^ m *
              PowerSeries.coeff d
                (u α * (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m) α β * v β) :=
          Finset.sum_comm
    _ = ∑ m ∈ Finset.range (d + 1), (-1 : R) ^ m *
          ∑ α, ∑ β,
            PowerSeries.coeff d
              (u α * (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m) α β * v β) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]

/-- **Explicit bilinear contraction formula**: for vectors `u, v : B → PowerSeries R`, the
pairing `∑ α, ∑ β, u α * geomSeriesInv g F' α β * v β` has degree-`d` coefficient equal to
`∑ m ≤ d, (-1) ^ m * [q^d](u g⁻¹ (F' g⁻¹) ^ m v)`. -/
theorem sum_mul_geomSeriesInv_mul_eq (g : Matrix B B R)
    (F' : Matrix B B (PowerSeries R))
    (hF' : ∀ i j, PowerSeries.constantCoeff (F' i j) = 0)
    (u v : B → PowerSeries R) :
    (∑ α, ∑ β, u α * geomSeriesInv g F' α β * v β) =
      PowerSeries.mk fun d ↦
        ∑ m ∈ Finset.range (d + 1), (-1 : R) ^ m *
          PowerSeries.coeff d (∑ α, ∑ β,
            u α * (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹) ^ m) α β * v β) := by
  ext d
  rw [PowerSeries.coeff_mk, coeff_sum_mul_geomSeriesInv_mul g F' hF']

end GeomSeriesInv

/-! ### 3. Concrete `[Nontrivial R]` Positive and Negative Witnesses -/

section Witnesses

/-- Concrete upper-triangular unipotent `2 × 2` matrix `[[1, 1], [0, 1]]` over `R`. -/
@[expose] def upperTriangularTwo (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0

/-- Concrete lower-shear degree-1 perturbation `[[0, 0], [X, 0]]` over `PowerSeries R`. -/
@[expose] noncomputable def lowerShearTwo (R : Type*) [Semiring R] :
    Matrix (Fin 2) (Fin 2) (PowerSeries R) :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then PowerSeries.X else 0

/-- `upperTriangularTwo R` has determinant `1`, hence unit determinant over any `CommRing R`. -/
theorem isUnit_det_upperTriangularTwo {R : Type*} [CommRing R] :
    IsUnit (upperTriangularTwo R).det := by
  rw [Matrix.det_fin_two]
  simp [upperTriangularTwo]

/-- Every entry of `lowerShearTwo R` has zero constant term. -/
theorem constantCoeff_lowerShearTwo {R : Type*} [Semiring R] (i j : Fin 2) :
    PowerSeries.constantCoeff (lowerShearTwo R i j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [lowerShearTwo]

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Positive witness on `Fin 2` over any nontrivial commutative ring `R`:
`powerSeriesC (upperTriangularTwo R) + lowerShearTwo R` is a unit with inverse
`geomSeriesInv`, and its degree-`1` coefficient matrix is nonzero (distinguishing the geometric
inverse from the constant inverse `powerSeriesC g⁻¹`). -/
theorem isUnit_powerSeriesC_upperTriangularTwo_add_shear :
    let g := upperTriangularTwo R
    let F' := lowerShearTwo R
    IsUnit (powerSeriesC g + F') ∧
      coeffPowerSeries 1 (geomSeriesInv g F') ≠ 0 ∧
      geomSeriesInv g F' ≠ powerSeriesC g⁻¹ := by
  intro g F'
  have hg := isUnit_det_upperTriangularTwo (R := R)
  have hF' := constantCoeff_lowerShearTwo (R := R)
  have hne : coeffPowerSeries 1 (geomSeriesInv g F') ≠ 0 := by
    have hcoeff1 : coeffPowerSeries 1 (geomSeriesInv g F') 1 0 = -1 := by
      rw [coeffPowerSeries_geomSeriesInv, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_smul, pow_one, neg_smul]
      have hinv : g⁻¹ * (coeffPowerSeries 1 F' * g⁻¹) =
          Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : R) else
            if i = 1 ∧ j = 1 then (-1 : R) else
            if i = 0 ∧ j = 0 then (-1 : R) else 1 := by
        have hginv : g⁻¹ = Matrix.of fun i j : Fin 2 ↦
            if i = j then (1 : R) else if i = 0 ∧ j = 1 then -1 else 0 := by
          refine Matrix.inv_eq_right_inv ?_
          ext i j
          fin_cases i <;> fin_cases j <;> simp [g, upperTriangularTwo, Matrix.mul_apply]
        ext i j
        rw [hginv]
        fin_cases i <;> fin_cases j <;>
          simp [F', lowerShearTwo, Matrix.mul_apply, Fin.sum_univ_two]
      have hc0 : coeffPowerSeries 1 (powerSeriesC g⁻¹ * 1) = 0 := by
        simp
      have hc1 : coeffPowerSeries 1 (powerSeriesC g⁻¹ * (F' * powerSeriesC g⁻¹)) =
          g⁻¹ * (coeffPowerSeries 1 F' * g⁻¹) := by
        rw [coeffPowerSeries_powerSeriesC_mul, coeffPowerSeries_mul_powerSeriesC]
      rw [Matrix.add_apply, Matrix.neg_apply, hc0, Matrix.zero_apply, zero_add, hc1, hinv]
      simp
    intro h0
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 0) h0
    rw [hcoeff1, Matrix.zero_apply] at hentry
    exact neg_ne_zero.mpr (one_ne_zero (α := R)) hentry
  refine ⟨isUnit_powerSeriesC_add g hg F' hF', hne, ?_⟩
  intro heq
  have hc1 := congrArg (coeffPowerSeries 1) heq
  rw [coeffPowerSeries_powerSeriesC] at hc1
  simp only [Nat.one_ne_zero, ↓reduceIte] at hc1
  exact hne hc1

/-- Negative witness (`g = 1`, `F' = -1` on `Fin 2`): when `F'` has nonzero constant term,
`powerSeriesC g + F'` can fail to be invertible even though `IsUnit g.det`. -/
theorem not_isUnit_powerSeriesC_one_add_neg_one :
    let g : Matrix (Fin 2) (Fin 2) R := 1
    let F' : Matrix (Fin 2) (Fin 2) (PowerSeries R) := -1
    IsUnit g.det ∧ (∃ i j, PowerSeries.constantCoeff (F' i j) ≠ 0) ∧
      ¬ IsUnit (powerSeriesC g + F') := by
  intro g F'
  refine ⟨by simp [g], ⟨0, 0, by simp [F']⟩, ?_⟩
  rw [powerSeriesC_one, add_neg_cancel]
  exact not_isUnit_zero

/-- Nonzero negative witness on `Fin 2`: taking `g = 1` and `F' = -e_{00}` yields a nonzero
matrix `powerSeriesC g + F'` with `IsUnit g.det` that nevertheless fails to be a unit because
`F'` has a nonzero constant term. -/
theorem not_isUnit_powerSeriesC_one_add_projZero :
    let g : Matrix (Fin 2) (Fin 2) R := 1
    let F' : Matrix (Fin 2) (Fin 2) (PowerSeries R) :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0
    IsUnit g.det ∧ (∃ i j, PowerSeries.constantCoeff (F' i j) ≠ 0) ∧
      powerSeriesC g + F' ≠ 0 ∧ ¬ IsUnit (powerSeriesC g + F') := by
  intro g F'
  refine ⟨by simp [g], ⟨0, 0, by simp [F']⟩, ?_, ?_⟩
  · intro h0
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (PowerSeries R) ↦ M 1 1) h0
    simp [g, F'] at h11
  · intro hu
    have hdet : IsUnit (powerSeriesC g + F').det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hdet0 : (powerSeriesC g + F').det = 0 := by
      rw [Matrix.det_fin_two]
      simp [g, F']
    rw [hdet0] at hdet
    exact not_isUnit_zero hdet

end Witnesses

end PaperLib.Matrix
