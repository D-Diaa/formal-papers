module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Unitary Siegel Euler Factors, Critical Specialization, and Hermitian Congruence

This module formalizes the algebraic Hermitian-congruence invariance, Weil--Siegel critical
parameter algebra, unramified unitary Euler factors, and reciprocal partial normalizing products
associated with unramified unitary Siegel Eisenstein series:

1. **Involutive Hermitian matrices and unimodular congruence**:
   Over any commutative ring `R` equipped with a ring endomorphism `σ : R →+* R`, we define
   the `σ`-transpose `involutiveTranspose σ A`, the Hermitian matrix predicate `IsHermitianMat`,
   and the Hermitian congruence action `hermitianCongruence σ U β = U^{σᵀ} β U`. Over `ℂ` with
   complex conjugation, `IsHermitianMat` coincides with `βᴴ = β`, and unimodular congruence
   (`IsUnit U.det`) preserves Hermitian symmetry, determinant invertibility, `FiniteMultiplicity`,
   and the `π_v`-adic determinant valuation multiplicity `detMultiplicity`.
2. **Weil--Siegel critical point in characteristic zero**:
   Over any field `K` of characteristic zero, the critical parameter
   `weilSiegelCriticalPoint K m_V m = ((m_V : K) - (m : K)) / 2` satisfies
   `2 * s₀ + m = m_V` and the step-exponent relation `2 * s₀ + m - j = m_V - j` for
   `0 ≤ j < m ≤ m_V`.
3. **Unramified spherical Euler factors, critical specialization, and rank-one singular sums**:
   For an unramified unitary place `P = (q_v, ω_v)` with residue cardinality `q_v` and quadratic
   character sign `ω_v`, we define the analytic spherical Euler product `sphericalEulerProduct` and
   the closed-form unimodular Euler factor `unimodularEulerFactor`, prove critical-point
   specialization `sphericalEulerProduct P m_V m s₀ = unimodularEulerFactor P m_V m` for
   `m ≤ m_V`, and show `unimodularEulerFactor ∉ {0, 1}` when `1 ≤ m ≤ m_V`, `2 ≤ q_v`, and
   `ω_v ^ 2 = 1`. For rank one (`m = 1`), we define the guarded nonsingular geometric singular
   polynomial `rankOneSingularFactor` and `rankOneArithSingularFactor` (requiring
   `FiniteMultiplicity π_v β.det`, noting that higher-rank non-unimodular singular polynomials
   depend on all elementary divisors rather than `det β` alone).
4. **Local and partial reciprocal Siegel normalizers**:
   We define the critical local normalizer `criticalLocalNormalizer` and finite-place products
   `partialUnimodularEulerProduct` and `partialSiegelNormalizer`, proving disjoint-union
   multiplicativity, reciprocal cancellation `d_m^T(s₀) * α^T = 1`, split vs. inert formulas,
   and the odd-`m_V` rank-one quadratic norm identity.
5. **Concrete rank-one to rank-three realizations and sharpness counterexamples**:
   Ground verifications over `ℂ`, `ℤ`, and `ℤ[i]` at `q_v ∈ {2, 3, 5}`, paired with sharpness
   counterexamples for boundary vanishing at `s = -1/2`, singular Hermitian matrices failing both
   `IsUnit det` and `FiniteMultiplicity`, complex symmetric non-Hermitian matrices, off-critical
   shifts, supercritical rank truncation (`m > m_V`), and non-unimodular congruence.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.SiegelDensityEuler.involutiveTranspose`,
  `IsHermitianMat`, `hermitianCongruence`
* `PaperLib.NumberTheory.Automorphic.SiegelDensityEuler.weilSiegelCriticalPoint`
* `PaperLib.NumberTheory.Automorphic.SiegelDensityEuler.UnramifiedUnitaryPlace`,
  `detMultiplicity`, `sphericalEulerProduct`, `unimodularEulerFactor`,
  `rankOneSingularFactor`, `rankOneArithSingularFactor`
* `PaperLib.NumberTheory.Automorphic.SiegelDensityEuler.criticalLocalNormalizer`,
  `partialUnimodularEulerProduct`, `partialSiegelNormalizer`

## Main results

* `isHermitianMat_hermitianCongruence`, `isUnit_det_hermitianCongruence_iff`,
  `detMultiplicity_hermitianCongruence`
* `sphericalEulerProduct_at_critical`, `unimodularEulerFactor_ne_zero`,
  `unimodularEulerFactor_ne_one`, `rankOneSingularFactor_at_critical`
* `criticalLocalNormalizer_mul_euler`, `partialSiegelNormalizer_mul_euler`,
  `unimodularEulerFactor_split_ne_inert_rankOne`, `unimodularEulerFactor_split_mul_inert_rankOne`

## References

* G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics, vol. 93, American Mathematical Society, Chapters III--V, Sections 16--19.
* S. S. Kudla and S. Rallis (1994), *A regularized Siegel--Weil formula: the first term identity*,
  Annals of Mathematics (2) 140, 1--80, Section 1.
* H. Braun (1941), *Zur Theorie der hermiteschen Formen*, Abhandlungen aus dem Mathematischen
  Seminar der Universität Hamburg 14, 61--150, Sections 3--5.
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelDensityEuler

/-! ### 1. Involutive Hermitian Matrices and Unimodular Congruence -/

section HermitianMatrices

/-- The `σ`-conjugate transpose `(A.map σ).transpose` of an `m × m` matrix over a commutative
ring `R` with ring endomorphism `σ`. -/
@[expose] def involutiveTranspose {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R)
    (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  (A.map σ).transpose

/-- The `σ`-conjugate transpose fixes the `m × m` identity matrix. -/
@[scoped simp]
theorem involutiveTranspose_one {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R) :
    involutiveTranspose σ (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  unfold involutiveTranspose
  have hmap : (1 : Matrix (Fin m) (Fin m) R).map σ = σ.mapMatrix 1 := rfl
  rw [hmap, map_one, Matrix.transpose_one]

/-- The `σ`-conjugate transpose reverses matrix multiplication:
`(A * B)^{σᵀ} = B^{σᵀ} * A^{σᵀ}`. -/
theorem involutiveTranspose_mul {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R)
    (A B : Matrix (Fin m) (Fin m) R) :
    involutiveTranspose σ (A * B) = involutiveTranspose σ B * involutiveTranspose σ A := by
  unfold involutiveTranspose
  have hmap : (A * B).map σ = σ.mapMatrix (A * B) := rfl
  rw [hmap, map_mul]
  exact Matrix.transpose_mul (σ.mapMatrix A) (σ.mapMatrix B)

/-- When `σ` is an involution on `R`, `involutiveTranspose σ` is an involution on `m × m` matrices
over `R`. -/
theorem involutiveTranspose_involutive {R : Type*} [CommRing R] {m : ℕ} {σ : R →+* R}
    (hσ : Function.Involutive σ) (A : Matrix (Fin m) (Fin m) R) :
    involutiveTranspose σ (involutiveTranspose σ A) = A := by
  ext i j
  simp only [involutiveTranspose, Matrix.transpose_apply, Matrix.map_apply]
  exact hσ (A i j)

/-- The determinant of `involutiveTranspose σ A` equals `σ A.det`. -/
theorem det_involutiveTranspose {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R)
    (A : Matrix (Fin m) (Fin m) R) :
    (involutiveTranspose σ A).det = σ A.det := by
  unfold involutiveTranspose
  rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- An `m × m` matrix `β` over `R` is `σ`-Hermitian if `(β.map σ).transpose = β`. -/
@[expose] def IsHermitianMat {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R)
    (β : Matrix (Fin m) (Fin m) R) : Prop :=
  (β.map σ).transpose = β

/-- Over `ℂ` equipped with complex conjugation, `IsHermitianMat` coincides with the
conjugate-transpose identity `βᴴ = β`. -/
theorem isHermitianMat_complex_iff {m : ℕ} (β : Matrix (Fin m) (Fin m) ℂ) :
    IsHermitianMat (starRingEnd ℂ) β ↔ βᴴ = β := by
  constructor
  · intro h
    ext i j
    have hij := congr_fun (congr_fun h i) j
    simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      RCLike.star_def] using hij
  · intro h
    ext i j
    have hij := congr_fun (congr_fun h i) j
    simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      RCLike.star_def] using hij

/-- The determinant of any `σ`-Hermitian matrix `β` is fixed by `σ`. -/
theorem det_fixed_of_isHermitianMat {R : Type*} [CommRing R] {m : ℕ} {σ : R →+* R}
    {β : Matrix (Fin m) (Fin m) R} (hβ : IsHermitianMat σ β) :
    σ β.det = β.det := by
  rw [← det_involutiveTranspose σ β]
  unfold involutiveTranspose
  rw [hβ]

/-- Hermitian congruence transformation `β ↦ involutiveTranspose σ U * β * U` of an `m × m`
matrix `β` by `U`. -/
@[expose] def hermitianCongruence {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R)
    (U β : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  involutiveTranspose σ U * β * U

/-- Hermitian congruence by the identity matrix acts trivially. -/
@[scoped simp]
theorem hermitianCongruence_one {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R)
    (β : Matrix (Fin m) (Fin m) R) :
    hermitianCongruence σ 1 β = β := by
  unfold hermitianCongruence
  rw [involutiveTranspose_one, one_mul, mul_one]

/-- Hermitian congruence composes contravariantly in the transforming matrix. -/
theorem hermitianCongruence_mul {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R)
    (U V β : Matrix (Fin m) (Fin m) R) :
    hermitianCongruence σ (U * V) β =
      hermitianCongruence σ V (hermitianCongruence σ U β) := by
  unfold hermitianCongruence
  rw [involutiveTranspose_mul]
  simp only [mul_assoc]

/-- Hermitian congruence preserves `σ`-Hermitian symmetry whenever `σ` is involutive. -/
theorem isHermitianMat_hermitianCongruence {R : Type*} [CommRing R] {m : ℕ} {σ : R →+* R}
    (hσ : Function.Involutive σ) (U : Matrix (Fin m) (Fin m) R)
    {β : Matrix (Fin m) (Fin m) R} (hβ : IsHermitianMat σ β) :
    IsHermitianMat σ (hermitianCongruence σ U β) := by
  unfold IsHermitianMat hermitianCongruence
  change involutiveTranspose σ (involutiveTranspose σ U * β * U) =
    involutiveTranspose σ U * β * U
  rw [involutiveTranspose_mul, involutiveTranspose_mul, involutiveTranspose_involutive hσ]
  have hβ' : involutiveTranspose σ β = β := hβ
  rw [hβ', mul_assoc]

/-- Determinant scaling law `det (U^{σᵀ} β U) = (σ U.det * U.det) * β.det`. -/
theorem det_hermitianCongruence {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R)
    (U β : Matrix (Fin m) (Fin m) R) :
    (hermitianCongruence σ U β).det = (σ U.det * U.det) * β.det := by
  unfold hermitianCongruence
  rw [Matrix.det_mul, Matrix.det_mul, det_involutiveTranspose]
  ring

/-- Unimodular Hermitian congruence (`IsUnit U.det`) preserves determinant invertibility. -/
theorem isUnit_det_hermitianCongruence_iff {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R)
    {U : Matrix (Fin m) (Fin m) R} (hU : IsUnit U.det) (β : Matrix (Fin m) (Fin m) R) :
    IsUnit (hermitianCongruence σ U β).det ↔ IsUnit β.det := by
  rw [det_hermitianCongruence]
  have hnormUnit : IsUnit (σ U.det * U.det) := (hU.map σ).mul hU
  rcases hnormUnit with ⟨u₀, hu₀⟩
  rw [← hu₀]
  constructor
  · intro h
    simpa only [Units.inv_mul_cancel_left] using (u₀⁻¹).isUnit.mul h
  · intro h
    exact u₀.isUnit.mul h

end HermitianMatrices

/-! ### 2. The Weil--Siegel Critical Point in Characteristic Zero -/

section CriticalPoint

/-- The Weil--Siegel critical point `s₀(m_V, m) = ((m_V : K) - (m : K)) / 2` in any field `K`,
linking a Hermitian space of rank `m_V` to the unitary Siegel group of degree `m`. -/
@[expose] def weilSiegelCriticalPoint (K : Type*) [Field K] (m_V m : ℕ) : K :=
  ((m_V : K) - (m : K)) / 2

/-- At self-dual rank `m_V = m`, the Weil--Siegel critical point vanishes: `s₀(m, m) = 0`. -/
@[scoped simp]
theorem weilSiegelCriticalPoint_self (K : Type*) [Field K] (m : ℕ) :
    weilSiegelCriticalPoint K m m = 0 := by
  rw [weilSiegelCriticalPoint, sub_self, zero_div]

/-- When `m ≤ m_V` over a field `K`, `weilSiegelCriticalPoint K m_V m` agrees with the
natural-subtraction quotient `((m_V - m : ℕ) : K) / 2`. -/
theorem weilSiegelCriticalPoint_eq_nat_sub (K : Type*) [Field K] {m_V m : ℕ}
    (hm : m ≤ m_V) :
    weilSiegelCriticalPoint K m_V m = ((m_V - m : ℕ) : K) / 2 := by
  rw [weilSiegelCriticalPoint, Nat.cast_sub hm]

/-- Fundamental linear relation `2 * s₀(m_V, m) + m = m_V` over any field `K` of
characteristic zero. -/
theorem two_mul_weilSiegelCriticalPoint_add (K : Type*) [Field K] [CharZero K]
    (m_V m : ℕ) :
    2 * weilSiegelCriticalPoint K m_V m + (m : K) = (m_V : K) := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  rw [weilSiegelCriticalPoint, mul_div_cancel₀ _ htwo, sub_add_cancel]

/-- Step-exponent identity at the Weil--Siegel critical point: for `m ≤ m_V` and `j < m` over
any field `K` of characteristic zero, `2 * s₀(m_V, m) + m - j = ((m_V - j : ℕ) : K)`. -/
theorem critical_step_exponent_eq (K : Type*) [Field K] [CharZero K] {m_V m j : ℕ}
    (hm : m ≤ m_V) (hj : j < m) :
    2 * weilSiegelCriticalPoint K m_V m + (m : K) - (j : K) = ((m_V - j : ℕ) : K) := by
  have hlin := two_mul_weilSiegelCriticalPoint_add K m_V m
  have hjm : j ≤ m_V := le_trans (Nat.le_of_lt hj) hm
  rw [hlin, ← Nat.cast_sub hjm]

end CriticalPoint

/-! ### 3. Unramified Places, Determinant Multiplicity, and Euler Factors -/

section EulerFactorsAndMultiplicity

/-- Local unramified unitary place invariants at a non-archimedean place `v`: the residue field
cardinality `q_v` and the unramified quadratic character value `ω_v = ω_{E_v/F_v}(ϖ_v)`. -/
@[ext] structure UnramifiedUnitaryPlace where
  /-- Residue field cardinality `q_v = |𝒪_{F_v} / (ϖ_v)|`. -/
  residueCard : ℕ
  /-- Value `ω_{E_v/F_v}(ϖ_v) ∈ ℂ` of the quadratic extension character. -/
  quadSign : ℂ

/-- Local `π_v`-adic determinant valuation multiplicity `multiplicity π_v β.det` of an integral
`m × m` matrix `β` over a commutative ring `R`. -/
@[expose] noncomputable def detMultiplicity {R : Type*} [CommRing R] {m : ℕ} (π_v : R)
    (β : Matrix (Fin m) (Fin m) R) : ℕ :=
  multiplicity π_v β.det

private theorem dvd_mul_unit_left_iff {R : Type*} [CommRing R] {u : R} (hu : IsUnit u)
    (a b : R) :
    a ∣ u * b ↔ a ∣ b := by
  rcases hu with ⟨u₀, rfl⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(u₀⁻¹ : Rˣ) * c, ?_⟩
    calc
      b = (u₀⁻¹ : Rˣ) * ((u₀ : R) * b) := by simp
      _ = (u₀⁻¹ : Rˣ) * (a * c) := by rw [hc]
      _ = a * ((u₀⁻¹ : Rˣ) * c) := by ring
  · rintro ⟨c, rfl⟩
    exact ⟨(u₀ : R) * c, by ring⟩

/-- If `π_v ∈ R` is not a unit and `β` is `R`-unimodular (`IsUnit β.det`), then `β.det` has
finite `π_v`-multiplicity. -/
theorem finiteMultiplicity_det_of_isUnit {R : Type*} [CommRing R] {m : ℕ} {π_v : R}
    (hπ : ¬ IsUnit π_v) {β : Matrix (Fin m) (Fin m) R} (hβ : IsUnit β.det) :
    FiniteMultiplicity π_v β.det := by
  refine ⟨0, ?_⟩
  intro hdvd
  rw [zero_add, pow_one] at hdvd
  exact hπ (isUnit_of_dvd_unit hdvd hβ)

/-- If `π_v ∈ R` is not a unit and `β` is `R`-unimodular (`IsUnit β.det`), then
`detMultiplicity π_v β = 0`. -/
theorem detMultiplicity_eq_zero_of_isUnit {R : Type*} [CommRing R] {m : ℕ} {π_v : R}
    (hπ : ¬ IsUnit π_v) {β : Matrix (Fin m) (Fin m) R} (hβ : IsUnit β.det) :
    detMultiplicity π_v β = 0 := by
  have hnotdvd : ¬ π_v ∣ β.det := by
    intro hdvd
    exact hπ (isUnit_of_dvd_unit hdvd hβ)
  unfold detMultiplicity
  apply multiplicity_eq_of_dvd_of_not_dvd (by simp)
  simpa only [zero_add, pow_one] using hnotdvd

/-- Unimodular Hermitian congruence (`IsUnit U.det`) preserves `FiniteMultiplicity` of `β.det`. -/
theorem finiteMultiplicity_det_hermitianCongruence_iff {R : Type*} [CommRing R] {m : ℕ}
    (σ : R →+* R) (π_v : R) {U : Matrix (Fin m) (Fin m) R} (hU : IsUnit U.det)
    (β : Matrix (Fin m) (Fin m) R) :
    FiniteMultiplicity π_v (hermitianCongruence σ U β).det ↔ FiniteMultiplicity π_v β.det := by
  rw [det_hermitianCongruence]
  have hnormUnit : IsUnit (σ U.det * U.det) := (hU.map σ).mul hU
  simp only [FiniteMultiplicity, dvd_mul_unit_left_iff hnormUnit]

/-- Unimodular Hermitian congruence (`IsUnit U.det`) preserves `detMultiplicity`. -/
theorem detMultiplicity_hermitianCongruence {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R)
    (π_v : R) {U : Matrix (Fin m) (Fin m) R} (hU : IsUnit U.det)
    (β : Matrix (Fin m) (Fin m) R) :
    detMultiplicity π_v (hermitianCongruence σ U β) = detMultiplicity π_v β := by
  unfold detMultiplicity
  apply multiplicity_eq_of_emultiplicity_eq
  rw [emultiplicity_eq_emultiplicity_iff]
  intro k
  rw [det_hermitianCongruence]
  have hnormUnit : IsUnit (σ U.det * U.det) := (hU.map σ).mul hU
  exact dvd_mul_unit_left_iff hnormUnit (π_v ^ k) β.det

/-- Analytic unramified spherical Siegel Euler product
`∏_{j=0}^{m-1} (1 - ω_v^{m_V - j} q_v^{-(2s + m - j)})` at `s ∈ ℂ`. -/
@[expose] noncomputable def sphericalEulerProduct (P : UnramifiedUnitaryPlace)
    (m_V m : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range m,
    (1 - P.quadSign ^ (m_V - j) * (P.residueCard : ℂ) ^ (-(2 * s + (m : ℂ) - (j : ℂ))))

/-- Arithmetic unimodular local Hermitian Euler factor
`∏_{j=0}^{m-1} (1 - ω_v^{m_V - j} q_v^{-(m_V - j)})`. -/
@[expose] noncomputable def unimodularEulerFactor (P : UnramifiedUnitaryPlace) (m_V m : ℕ) : ℂ :=
  ∏ j ∈ Finset.range m,
    (1 - P.quadSign ^ (m_V - j) * ((P.residueCard : ℂ) ^ (m_V - j))⁻¹)

/-- At the Weil--Siegel critical point `s₀ = (m_V - m) / 2` for `m ≤ m_V`, the analytic
spherical Euler product coincides with `unimodularEulerFactor`. -/
theorem sphericalEulerProduct_at_critical (P : UnramifiedUnitaryPlace) {m_V m : ℕ}
    (hm : m ≤ m_V) :
    sphericalEulerProduct P m_V m (weilSiegelCriticalPoint ℂ m_V m) =
      unimodularEulerFactor P m_V m := by
  unfold sphericalEulerProduct unimodularEulerFactor
  apply Finset.prod_congr rfl
  intro j hj
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hexp := critical_step_exponent_eq ℂ hm hj_lt
  have hneg : -(2 * weilSiegelCriticalPoint ℂ m_V m + (m : ℂ) - (j : ℂ)) =
      -(((m_V - j : ℕ) : ℂ)) := by
    rw [hexp]
  rw [hneg, Complex.cpow_neg, Complex.cpow_natCast]

private theorem euler_step_ne_zero {P : UnramifiedUnitaryPlace} {k : ℕ} (hk : 1 ≤ k)
    (hq : 2 ≤ P.residueCard) (hω : P.quadSign ^ 2 = 1) :
    1 - P.quadSign ^ k * ((P.residueCard : ℂ) ^ k)⁻¹ ≠ 0 := by
  intro hzero
  have hq0 : (P.residueCard : ℂ) ^ k ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (show P.residueCard ≠ 0 by omega)
  have heq : P.quadSign ^ k * ((P.residueCard : ℂ) ^ k)⁻¹ = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hqk : P.quadSign ^ k = (P.residueCard : ℂ) ^ k := by
    calc
      P.quadSign ^ k =
          P.quadSign ^ k * ((P.residueCard : ℂ) ^ k)⁻¹ * (P.residueCard : ℂ) ^ k := by
        rw [mul_assoc, inv_mul_cancel₀ hq0, mul_one]
      _ = (P.residueCard : ℂ) ^ k := by rw [heq, one_mul]
  have hsq : ((P.residueCard : ℂ) ^ k) ^ 2 = 1 := by
    rw [← hqk, ← pow_mul, mul_comm k 2, pow_mul, hω, one_pow]
  have hnat : P.residueCard ^ (k * 2) = 1 := by
    have hcast : ((P.residueCard ^ (k * 2) : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      push_cast
      rw [pow_mul]
      exact hsq
    exact Nat.cast_injective hcast
  have hge : 2 ≤ P.residueCard ^ (k * 2) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ P.residueCard ^ 1 := Nat.pow_le_pow_left hq 1
      _ ≤ P.residueCard ^ (k * 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Strict nonvanishing of `unimodularEulerFactor` when `m ≤ m_V`, `2 ≤ q_v`, and
`ω_v ^ 2 = 1`. -/
theorem unimodularEulerFactor_ne_zero {P : UnramifiedUnitaryPlace} {m_V m : ℕ}
    (hm : m ≤ m_V) (hq : 2 ≤ P.residueCard) (hω : P.quadSign ^ 2 = 1) :
    unimodularEulerFactor P m_V m ≠ 0 := by
  unfold unimodularEulerFactor
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hj_lt : j < m := Finset.mem_range.mp hj
  exact euler_step_ne_zero (by omega) hq hω

private theorem quadSign_int_of_sq_eq_one {ω : ℂ} (hω : ω ^ 2 = 1) :
    ∃ ε : ℤ, ε ^ 2 = 1 ∧ ω = (ε : ℂ) := by
  rcases sq_eq_one_iff.mp hω with rfl | rfl
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨-1, by norm_num, by norm_num⟩

private theorem prod_q_pow_sub_sign_mod_ne_zero (q : ℕ) (hq : 2 ≤ q) (ε : ℤ) (hε : ε ^ 2 = 1) :
    ∀ m : ℕ, ∀ m_V : ℕ, m ≤ m_V →
      ¬ ((q : ℤ) ∣ ∏ j ∈ Finset.range m, ((q : ℤ) ^ (m_V - j) - ε ^ (m_V - j)))
  | 0, _, _ => by
      rw [Finset.prod_range_zero]
      intro hdvd
      rcases hdvd with ⟨c, hc⟩
      have hq_ge : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      have hc_pos : 0 < c := by nlinarith
      nlinarith
  | m + 1, m_V, hm => by
      rw [Finset.prod_range_succ]
      intro hdvd
      have hm' : m ≤ m_V := by omega
      have hq_dvd_pow : (q : ℤ) ∣ (q : ℤ) ^ (m_V - m) := dvd_pow_self (q : ℤ) (by omega)
      let P_m : ℤ := ∏ j ∈ Finset.range m, ((q : ℤ) ^ (m_V - j) - ε ^ (m_V - j))
      have hdiff : P_m * ((q : ℤ) ^ (m_V - m)) -
          P_m * ((q : ℤ) ^ (m_V - m) - ε ^ (m_V - m)) = P_m * ε ^ (m_V - m) := by ring
      have hdvd1 : (q : ℤ) ∣ P_m * ((q : ℤ) ^ (m_V - m)) := dvd_mul_of_dvd_right hq_dvd_pow P_m
      have hdvd_prod : (q : ℤ) ∣ P_m * ε ^ (m_V - m) := by
        rw [← hdiff]
        exact dvd_sub hdvd1 hdvd
      have hdvd_sq : (q : ℤ) ∣ P_m * (ε ^ (m_V - m)) ^ 2 := by
        have hmul : P_m * (ε ^ (m_V - m)) ^ 2 = (P_m * ε ^ (m_V - m)) * ε ^ (m_V - m) := by ring
        rw [hmul]
        exact dvd_mul_of_dvd_left hdvd_prod _
      have hε_sq : (ε ^ (m_V - m)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm _ 2, pow_mul, hε, one_pow]
      rw [hε_sq, mul_one] at hdvd_sq
      exact prod_q_pow_sub_sign_mod_ne_zero q hq ε hε m m_V hm' hdvd_sq

/-- Strict nontriviality `unimodularEulerFactor P m_V m ≠ 1` whenever `1 ≤ m ≤ m_V`,
`2 ≤ q_v`, and `ω_v ^ 2 = 1`. -/
theorem unimodularEulerFactor_ne_one {P : UnramifiedUnitaryPlace} {m_V m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ m_V) (hq : 2 ≤ P.residueCard) (hω : P.quadSign ^ 2 = 1) :
    unimodularEulerFactor P m_V m ≠ 1 := by
  intro heq1
  obtain ⟨ε, hε_sq, hω_eq⟩ := quadSign_int_of_sq_eq_one hω
  have hq0 : (P.residueCard : ℂ) ≠ 0 := by exact_mod_cast (show P.residueCard ≠ 0 by omega)
  have hprod_clear : (∏ j ∈ Finset.range m, (P.residueCard : ℂ) ^ (m_V - j)) *
      unimodularEulerFactor P m_V m =
      ∏ j ∈ Finset.range m, ((P.residueCard : ℂ) ^ (m_V - j) - P.quadSign ^ (m_V - j)) := by
    unfold unimodularEulerFactor
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hpow0 : (P.residueCard : ℂ) ^ (m_V - j) ≠ 0 := pow_ne_zero _ hq0
    rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hpow0, mul_one]
  rw [heq1, mul_one] at hprod_clear
  have hint : (∏ j ∈ Finset.range m, (P.residueCard : ℤ) ^ (m_V - j)) =
      ∏ j ∈ Finset.range m, ((P.residueCard : ℤ) ^ (m_V - j) - ε ^ (m_V - j)) := by
    have hcast : ((∏ j ∈ Finset.range m, (P.residueCard : ℤ) ^ (m_V - j) : ℤ) : ℂ) =
        ((∏ j ∈ Finset.range m,
          ((P.residueCard : ℤ) ^ (m_V - j) - ε ^ (m_V - j)) : ℤ) : ℂ) := by
      push_cast
      rw [← hω_eq]
      exact hprod_clear
    exact Int.cast_injective hcast
  have hdvd_lhs : (P.residueCard : ℤ) ∣
      ∏ j ∈ Finset.range m, (P.residueCard : ℤ) ^ (m_V - j) := by
    have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have h0_dvd : (P.residueCard : ℤ) ∣ (P.residueCard : ℤ) ^ (m_V - 0) :=
      dvd_pow_self (P.residueCard : ℤ) (by omega)
    exact dvd_trans h0_dvd (Finset.dvd_prod_of_mem _ h0_mem)
  rw [hint] at hdvd_lhs
  exact prod_q_pow_sub_sign_mod_ne_zero P.residueCard hq ε hε_sq m m_V hm hdvd_lhs

/-- Nonvanishing of `sphericalEulerProduct` at the critical point `s₀ = (m_V - m) / 2` when
`m ≤ m_V`, `2 ≤ q_v`, and `ω_v ^ 2 = 1`. -/
theorem sphericalEulerProduct_at_critical_ne_zero (P : UnramifiedUnitaryPlace) {m_V m : ℕ}
    (hm : m ≤ m_V) (hq : 2 ≤ P.residueCard) (hω : P.quadSign ^ 2 = 1) :
    sphericalEulerProduct P m_V m (weilSiegelCriticalPoint ℂ m_V m) ≠ 0 := by
  rw [sphericalEulerProduct_at_critical P hm]
  exact unimodularEulerFactor_ne_zero hm hq hω

/-- Restricted rank-one (`1 × 1`) nonsingular geometric singular polynomial
`∑_{k=0}^{d_v(β)} (ω_v^{m_V} q_v^{-2s})^k` guarded by `FiniteMultiplicity π_v β.det`.
In higher ranks `m ≥ 2`, the unramified singular polynomial depends on the full tuple of
elementary-divisor valuations rather than `detMultiplicity π_v β` alone. -/
@[expose] noncomputable def rankOneSingularFactor (P : UnramifiedUnitaryPlace) (m_V : ℕ)
    {R : Type*} [CommRing R] (π_v : R) (β : Matrix (Fin 1) (Fin 1) R)
    (_hfin : FiniteMultiplicity π_v β.det) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (detMultiplicity π_v β + 1),
    (P.quadSign ^ m_V * (P.residueCard : ℂ) ^ (-(2 * s))) ^ k

/-- Restricted rank-one (`1 × 1`) arithmetic singular factor
`∑_{k=0}^{d_v(β)} (ω_v^{m_V} q_v^{-(m_V - 1)})^k` guarded by `FiniteMultiplicity π_v β.det`. -/
@[expose] noncomputable def rankOneArithSingularFactor (P : UnramifiedUnitaryPlace) (m_V : ℕ)
    {R : Type*} [CommRing R] (π_v : R) (β : Matrix (Fin 1) (Fin 1) R)
    (_hfin : FiniteMultiplicity π_v β.det) : ℂ :=
  ∑ k ∈ Finset.range (detMultiplicity π_v β + 1),
    (P.quadSign ^ m_V * ((P.residueCard : ℂ) ^ (m_V - 1))⁻¹) ^ k

/-- For `1 ≤ m_V` and any rank-one nonsingular matrix `β` (`FiniteMultiplicity π_v β.det`),
`rankOneSingularFactor` evaluated at the critical point `s₀(m_V, 1)` equals
`rankOneArithSingularFactor`. -/
theorem rankOneSingularFactor_at_critical (P : UnramifiedUnitaryPlace) {m_V : ℕ}
    (hm : 1 ≤ m_V) {R : Type*} [CommRing R] (π_v : R) (β : Matrix (Fin 1) (Fin 1) R)
    (hfin : FiniteMultiplicity π_v β.det) :
    rankOneSingularFactor P m_V π_v β hfin (weilSiegelCriticalPoint ℂ m_V 1) =
      rankOneArithSingularFactor P m_V π_v β hfin := by
  unfold rankOneSingularFactor rankOneArithSingularFactor
  have htwo_s0 : 2 * weilSiegelCriticalPoint ℂ m_V 1 = ((m_V - 1 : ℕ) : ℂ) := by
    rw [weilSiegelCriticalPoint_eq_nat_sub ℂ hm,
      mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
  rw [htwo_s0, Complex.cpow_neg, Complex.cpow_natCast]

/-- For a unimodular `1 × 1` matrix (`IsUnit β.det`) with non-unit uniformizer `π_v`,
`rankOneSingularFactor` reduces identically to `1`. -/
theorem rankOneSingularFactor_eq_one_of_isUnit (P : UnramifiedUnitaryPlace) (m_V : ℕ)
    {R : Type*} [CommRing R] {π_v : R} (hπ : ¬ IsUnit π_v)
    {β : Matrix (Fin 1) (Fin 1) R} (hβ : IsUnit β.det) (s : ℂ) :
    rankOneSingularFactor P m_V π_v β (finiteMultiplicity_det_of_isUnit hπ hβ) s = 1 := by
  unfold rankOneSingularFactor
  rw [detMultiplicity_eq_zero_of_isUnit hπ hβ, zero_add, Finset.sum_range_one, pow_zero]

/-- For a unimodular `1 × 1` matrix (`IsUnit β.det`) with non-unit uniformizer `π_v`,
`rankOneArithSingularFactor` reduces identically to `1`. -/
theorem rankOneArithSingularFactor_eq_one_of_isUnit (P : UnramifiedUnitaryPlace) (m_V : ℕ)
    {R : Type*} [CommRing R] {π_v : R} (hπ : ¬ IsUnit π_v)
    {β : Matrix (Fin 1) (Fin 1) R} (hβ : IsUnit β.det) :
    rankOneArithSingularFactor P m_V π_v β (finiteMultiplicity_det_of_isUnit hπ hβ) = 1 := by
  unfold rankOneArithSingularFactor
  rw [detMultiplicity_eq_zero_of_isUnit hπ hβ, zero_add, Finset.sum_range_one, pow_zero]

/-- Unimodular congruence invariance of `rankOneSingularFactor` for nonsingular `1 × 1`
matrices. -/
theorem rankOneSingularFactor_hermitianCongruence (P : UnramifiedUnitaryPlace) (m_V : ℕ)
    {R : Type*} [CommRing R] (σ : R →+* R) (π_v : R) {U : Matrix (Fin 1) (Fin 1) R}
    (hU : IsUnit U.det) (β : Matrix (Fin 1) (Fin 1) R) (hfin : FiniteMultiplicity π_v β.det)
    (s : ℂ) :
    rankOneSingularFactor P m_V π_v (hermitianCongruence σ U β)
        ((finiteMultiplicity_det_hermitianCongruence_iff σ π_v hU β).mpr hfin) s =
      rankOneSingularFactor P m_V π_v β hfin s := by
  unfold rankOneSingularFactor
  rw [detMultiplicity_hermitianCongruence σ π_v hU β]

/-- Unimodular congruence invariance of `rankOneArithSingularFactor` for nonsingular `1 × 1`
matrices. -/
theorem rankOneArithSingularFactor_hermitianCongruence (P : UnramifiedUnitaryPlace) (m_V : ℕ)
    {R : Type*} [CommRing R] (σ : R →+* R) (π_v : R) {U : Matrix (Fin 1) (Fin 1) R}
    (hU : IsUnit U.det) (β : Matrix (Fin 1) (Fin 1) R) (hfin : FiniteMultiplicity π_v β.det) :
    rankOneArithSingularFactor P m_V π_v (hermitianCongruence σ U β)
        ((finiteMultiplicity_det_hermitianCongruence_iff σ π_v hU β).mpr hfin) =
      rankOneArithSingularFactor P m_V π_v β hfin := by
  unfold rankOneArithSingularFactor
  rw [detMultiplicity_hermitianCongruence σ π_v hU β]

end EulerFactorsAndMultiplicity

/-! ### 4. Critical Local and Partial Siegel Normalizers -/

section NormalizersAndPlaceProducts

/-- Local unitary Siegel--Eisenstein normalizing factor at the critical point `s₀`:
`d_{m, v}(s₀) = ∏_{j=0}^{m-1} (1 - ω_v^{m_V - j} q_v^{-(m_V - j)})⁻¹`. -/
@[expose] noncomputable def criticalLocalNormalizer (P : UnramifiedUnitaryPlace)
    (m_V m : ℕ) : ℂ :=
  ∏ j ∈ Finset.range m,
    (1 - P.quadSign ^ (m_V - j) * ((P.residueCard : ℂ) ^ (m_V - j))⁻¹)⁻¹

/-- Nonvanishing of every individual Euler factor step in `unimodularEulerFactor` when `m ≤ m_V`,
`2 ≤ q_v`, and `ω_v ^ 2 = 1`. -/
theorem unimodularEulerStep_ne_zero {P : UnramifiedUnitaryPlace} {m_V m : ℕ}
    (hm : m ≤ m_V) (hq : 2 ≤ P.residueCard) (hω : P.quadSign ^ 2 = 1) :
    ∀ j ∈ Finset.range m,
      1 - P.quadSign ^ (m_V - j) * ((P.residueCard : ℂ) ^ (m_V - j))⁻¹ ≠ 0 := by
  intro j hj
  have hj_lt : j < m := Finset.mem_range.mp hj
  exact euler_step_ne_zero (by omega) hq hω

/-- Local reciprocal identity `criticalLocalNormalizer P m_V m * unimodularEulerFactor P m_V m = 1`
for `m ≤ m_V`, `2 ≤ q_v`, and `ω_v ^ 2 = 1`. -/
theorem criticalLocalNormalizer_mul_euler {P : UnramifiedUnitaryPlace} {m_V m : ℕ}
    (hm : m ≤ m_V) (hq : 2 ≤ P.residueCard) (hω : P.quadSign ^ 2 = 1) :
    criticalLocalNormalizer P m_V m * unimodularEulerFactor P m_V m = 1 := by
  have hsteps := unimodularEulerStep_ne_zero hm hq hω
  unfold criticalLocalNormalizer unimodularEulerFactor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j hj
  exact inv_mul_cancel₀ (hsteps j hj)

/-- Partial restricted Euler product `∏_{v ∈ T} unimodularEulerFactor (P v) m_V m` over a finite
set `T` of unramified places. -/
@[expose] noncomputable def partialUnimodularEulerProduct {ι : Type*} (T : Finset ι)
    (P : ι → UnramifiedUnitaryPlace) (m_V m : ℕ) : ℂ :=
  ∏ v ∈ T, unimodularEulerFactor (P v) m_V m

/-- Partial unitary Siegel--Eisenstein normalizing factor
`∏_{v ∈ T} criticalLocalNormalizer (P v) m_V m` over a finite set `T` of unramified places. -/
@[expose] noncomputable def partialSiegelNormalizer {ι : Type*} (T : Finset ι)
    (P : ι → UnramifiedUnitaryPlace) (m_V m : ℕ) : ℂ :=
  ∏ v ∈ T, criticalLocalNormalizer (P v) m_V m

/-- Disjoint-union multiplicativity of `partialUnimodularEulerProduct`. -/
theorem partialUnimodularEulerProduct_union {ι : Type*} [DecidableEq ι] {T₁ T₂ : Finset ι}
    (hdisj : Disjoint T₁ T₂) (P : ι → UnramifiedUnitaryPlace) (m_V m : ℕ) :
    partialUnimodularEulerProduct (T₁ ∪ T₂) P m_V m =
      partialUnimodularEulerProduct T₁ P m_V m * partialUnimodularEulerProduct T₂ P m_V m := by
  unfold partialUnimodularEulerProduct
  exact Finset.prod_union hdisj

/-- Disjoint-union multiplicativity of `partialSiegelNormalizer`. -/
theorem partialSiegelNormalizer_union {ι : Type*} [DecidableEq ι] {T₁ T₂ : Finset ι}
    (hdisj : Disjoint T₁ T₂) (P : ι → UnramifiedUnitaryPlace) (m_V m : ℕ) :
    partialSiegelNormalizer (T₁ ∪ T₂) P m_V m =
      partialSiegelNormalizer T₁ P m_V m * partialSiegelNormalizer T₂ P m_V m := by
  unfold partialSiegelNormalizer
  exact Finset.prod_union hdisj

/-- Reciprocal identity
`partialSiegelNormalizer T P m_V m * partialUnimodularEulerProduct T P m_V m = 1` over any finite
place set `T` satisfying `2 ≤ q_v`, `ω_v ^ 2 = 1`, and `m ≤ m_V`. -/
theorem partialSiegelNormalizer_mul_euler {ι : Type*} (T : Finset ι)
    (P : ι → UnramifiedUnitaryPlace) {m_V m : ℕ} (hm : m ≤ m_V)
    (hq : ∀ v ∈ T, 2 ≤ (P v).residueCard) (hω : ∀ v ∈ T, (P v).quadSign ^ 2 = 1) :
    partialSiegelNormalizer T P m_V m * partialUnimodularEulerProduct T P m_V m = 1 := by
  unfold partialSiegelNormalizer partialUnimodularEulerProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro v hv
  exact criticalLocalNormalizer_mul_euler hm (hq v hv) (hω v hv)

/-- Nonvanishing of `partialUnimodularEulerProduct T P m_V m` for `m ≤ m_V`, `2 ≤ q_v`, and
`ω_v ^ 2 = 1`. -/
theorem partialUnimodularEulerProduct_ne_zero {ι : Type*} (T : Finset ι)
    (P : ι → UnramifiedUnitaryPlace) {m_V m : ℕ} (hm : m ≤ m_V)
    (hq : ∀ v ∈ T, 2 ≤ (P v).residueCard) (hω : ∀ v ∈ T, (P v).quadSign ^ 2 = 1) :
    partialUnimodularEulerProduct T P m_V m ≠ 0 := by
  have hprod1 := partialSiegelNormalizer_mul_euler T P hm hq hω
  intro h0
  rw [h0, mul_zero] at hprod1
  exact zero_ne_one hprod1

/-- Nonvanishing of `partialSiegelNormalizer T P m_V m` for `m ≤ m_V`, `2 ≤ q_v`, and
`ω_v ^ 2 = 1`. -/
theorem partialSiegelNormalizer_ne_zero {ι : Type*} (T : Finset ι)
    (P : ι → UnramifiedUnitaryPlace) {m_V m : ℕ} (hm : m ≤ m_V)
    (hq : ∀ v ∈ T, 2 ≤ (P v).residueCard) (hω : ∀ v ∈ T, (P v).quadSign ^ 2 = 1) :
    partialSiegelNormalizer T P m_V m ≠ 0 := by
  have hprod1 := partialSiegelNormalizer_mul_euler T P hm hq hω
  intro h0
  rw [h0, zero_mul] at hprod1
  exact zero_ne_one hprod1

/-- Nonvanishing of the split (`ω_v = 1`) unimodular Euler factor for `m ≤ m_V` and `2 ≤ q_v`. -/
theorem unimodularEulerFactor_split_ne_zero {q_v m_V m : ℕ} (hm : m ≤ m_V) (hq : 2 ≤ q_v) :
    unimodularEulerFactor ⟨q_v, 1⟩ m_V m ≠ 0 :=
  unimodularEulerFactor_ne_zero hm hq (by norm_num)

/-- Closed split (`ω_v = 1`) Euler product formula `∏_{j=0}^{m-1} (1 - q_v^{-(m_V - j)})`. -/
theorem unimodularEulerFactor_split_eq (q_v m_V m : ℕ) :
    unimodularEulerFactor ⟨q_v, 1⟩ m_V m =
      ∏ j ∈ Finset.range m, (1 - ((q_v : ℂ) ^ (m_V - j))⁻¹) := by
  unfold unimodularEulerFactor
  apply Finset.prod_congr rfl
  intro j _
  simp only [one_pow, one_mul]

/-- Closed inert (`ω_v = -1`) Euler product formula
`∏_{j=0}^{m-1} (1 - (-1)^{m_V - j} q_v^{-(m_V - j)})`. -/
theorem unimodularEulerFactor_inert_eq (q_v m_V m : ℕ) :
    unimodularEulerFactor ⟨q_v, -1⟩ m_V m =
      ∏ j ∈ Finset.range m, (1 - (-1 : ℂ) ^ (m_V - j) * ((q_v : ℂ) ^ (m_V - j))⁻¹) :=
  rfl

/-- Odd-`m_V` rank-one split-versus-inert strict separation for `2 ≤ q_v`. -/
theorem unimodularEulerFactor_split_ne_inert_rankOne {q_v m_V : ℕ} (hq : 2 ≤ q_v)
    (hodd : Odd m_V) :
    unimodularEulerFactor ⟨q_v, 1⟩ m_V 1 ≠ unimodularEulerFactor ⟨q_v, -1⟩ m_V 1 := by
  unfold unimodularEulerFactor
  rw [Finset.prod_range_one, Finset.prod_range_one, Nat.sub_zero]
  rw [one_pow, one_mul, Odd.neg_one_pow hodd]
  intro heq
  have hq0 : (q_v : ℂ) ^ m_V ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (show q_v ≠ 0 by omega)
  have htwo_inv : (2 : ℂ) * ((q_v : ℂ) ^ m_V)⁻¹ = 0 := by
    linear_combination -heq
  rcases mul_eq_zero.mp htwo_inv with h2 | hinv
  · exact (two_ne_zero : (2 : ℂ) ≠ 0) h2
  · exact inv_ne_zero hq0 hinv

/-- Odd-`m_V` rank-one quadratic norm-factor product identity
`(1 - q_v^{-m_V}) * (1 + q_v^{-m_V}) = 1 - (q_v ^ 2)^{-m_V}`. -/
theorem unimodularEulerFactor_split_mul_inert_rankOne (q_v : ℕ) {m_V : ℕ} (hodd : Odd m_V) :
    unimodularEulerFactor ⟨q_v, 1⟩ m_V 1 * unimodularEulerFactor ⟨q_v, -1⟩ m_V 1 =
      1 - (((q_v : ℂ) ^ 2) ^ m_V)⁻¹ := by
  unfold unimodularEulerFactor
  rw [Finset.prod_range_one, Finset.prod_range_one, Nat.sub_zero]
  rw [one_pow, one_mul, Odd.neg_one_pow hodd]
  have hpow : (((q_v : ℂ) ^ 2) ^ m_V)⁻¹ = (((q_v : ℂ) ^ m_V)⁻¹) ^ 2 := by
    rw [← pow_mul, mul_comm 2 m_V, pow_mul, inv_pow]
  rw [hpow]
  ring

end NormalizersAndPlaceProducts

/-! ### 5. Concrete Ground Realizations in Ranks One to Three -/

section ConcreteRealizations

/-- Unramified split dyadic place model with `q_v = 2` and `ω_v = 1`. -/
@[expose] def placeSplitTwo : UnramifiedUnitaryPlace :=
  { residueCard := 2
    quadSign := 1 }

/-- Unramified inert place at `q_v = 3` for `ℚ(i) / ℚ` with `ω_3 = -1`. -/
@[expose] def placeInertThree : UnramifiedUnitaryPlace :=
  { residueCard := 3
    quadSign := -1 }

/-- Unramified split place at `q_v = 5` for `ℚ(i) / ℚ` (`5 = (2 + i)(2 - i)`) with `ω_5 = 1`. -/
@[expose] def placeSplitFive : UnramifiedUnitaryPlace :=
  { residueCard := 5
    quadSign := 1 }

/-- Three-place family indexing `{2, 3, 5}` over `Fin 3`. -/
@[expose] def primeTriplePlace (i : Fin 3) : UnramifiedUnitaryPlace :=
  if i = 0 then placeSplitTwo else if i = 1 then placeInertThree else placeSplitFive

/-- Closed evaluation of `primeTriplePlace` at index `1`. -/
theorem primeTriplePlace_one : primeTriplePlace 1 = placeInertThree := by
  simp [primeTriplePlace]

/-- Concrete `2 × 2` diagonal complex Hermitian matrix `diag(1, 2)` with `det = 2 ≠ 0`. -/
@[expose] def diagHermTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 2)

/-- Concrete `2 × 2` off-diagonal Gaussian complex Hermitian matrix
`[[2, 1 + i], [1 - i, 2]]` with `det = 2 ≠ 0`. -/
@[expose] def gaussHermTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 1 + Complex.I)
    else (if j = 0 then 1 - Complex.I else 2)

/-- Concrete `3 × 3` off-diagonal Gaussian complex Hermitian matrix
`[[2, 1 + i, 0], [1 - i, 2, 0], [0, 0, 3]]` (`det = 6 ≠ 0`). -/
@[expose] def gaussHermThree : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else if j = 1 then 1 + Complex.I else 0)
    else if i = 1 then (if j = 0 then 1 - Complex.I else if j = 1 then 2 else 0)
    else (if j = 2 then 3 else 0)

/-- Conjugate-transpose Hermitianness of `diagHermTwo`. -/
theorem diagHermTwo_conjTranspose : diagHermTwoᴴ = diagHermTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagHermTwo]

/-- Conjugate-transpose Hermitianness of `gaussHermTwo`. -/
theorem gaussHermTwo_conjTranspose : gaussHermTwoᴴ = gaussHermTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gaussHermTwo, sub_eq_add_neg]

/-- Conjugate-transpose Hermitianness of `gaussHermThree`. -/
theorem gaussHermThree_conjTranspose : gaussHermThreeᴴ = gaussHermThree := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gaussHermThree, sub_eq_add_neg]

/-- Involutive Hermitian symmetry of `gaussHermTwo` under complex conjugation. -/
theorem gaussHermTwo_isHermitianMat : IsHermitianMat (starRingEnd ℂ) gaussHermTwo :=
  (isHermitianMat_complex_iff gaussHermTwo).mpr gaussHermTwo_conjTranspose

/-- Involutive Hermitian symmetry of `gaussHermThree` under complex conjugation. -/
theorem gaussHermThree_isHermitianMat : IsHermitianMat (starRingEnd ℂ) gaussHermThree :=
  (isHermitianMat_complex_iff gaussHermThree).mpr gaussHermThree_conjTranspose

/-- Exact nonzero determinant `diagHermTwo.det = 2`. -/
theorem diagHermTwo_det : diagHermTwo.det = 2 := by
  rw [Matrix.det_fin_two]
  simp [diagHermTwo]

/-- Exact nonzero determinant `gaussHermTwo.det = 2`. -/
theorem gaussHermTwo_det : gaussHermTwo.det = 2 := by
  rw [Matrix.det_fin_two]
  simp only [gaussHermTwo, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
  have hmul : (1 + Complex.I) * (1 - Complex.I) = 2 := by linear_combination -Complex.I_sq
  rw [hmul]
  norm_num

/-- Exact nonzero determinant `gaussHermThree.det = 6`. -/
theorem gaussHermThree_det : gaussHermThree.det = 6 := by
  rw [Matrix.det_fin_three]
  simp only [gaussHermThree, Matrix.of_apply, Fin.isValue]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h02, h10, h12, h20, h21, ↓reduceIte]
  have hmul : (1 + Complex.I) * (1 - Complex.I) = 2 := by linear_combination -Complex.I_sq
  linear_combination -3 * hmul

/-- Determinant unithood of `gaussHermThree` over `ℂ`. -/
theorem isUnit_det_gaussHermThree : IsUnit gaussHermThree.det := by
  rw [gaussHermThree_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Integral `2 × 2` diagonal symmetric matrix `diag(1, 2)` over `ℤ`. -/
@[expose] def diagHermTwoInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 2)

/-- Integral `1 × 1` matrix `(2)` over `ℤ` (dyadic valuation `1`). -/
@[expose] def scalarTwoInt : Matrix (Fin 1) (Fin 1) ℤ :=
  Matrix.of fun _ _ ↦ 2

/-- Integral `2 × 2` Gaussian Hermitian matrix `[[2, 1 + i], [1 - i, 2]]` over `ℤ[i]`. -/
@[expose] def gaussHermTwoGauss : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then ⟨2, 0⟩ else ⟨1, 1⟩)
    else (if j = 0 then ⟨1, -1⟩ else ⟨2, 0⟩)

/-- Unimodular `2 × 2` Gaussian Hermitian matrix `[[3, 1 + i], [1 - i, 1]]` over `ℤ[i]`. -/
@[expose] def unimodHermTwoGauss : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then ⟨3, 0⟩ else ⟨1, 1⟩)
    else (if j = 0 then ⟨1, -1⟩ else ⟨1, 0⟩)

/-- Unipotent shear `[[1, i], [0, 1]] ∈ GL_2(ℤ[i])` with determinant `1`. -/
@[expose] def shearUnimodTwoGauss : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else ⟨0, 1⟩)
    else (if j = 0 then 0 else 1)

/-- Unimodular `3 × 3` non-diagonal integral symmetric matrix over `ℤ` with determinant `1`. -/
@[expose] def unimodHermThreeInt : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else if j = 1 then 1 else 0)
    else if i = 1 then (if j = 0 then 1 else if j = 1 then 1 else 0)
    else (if j = 2 then 1 else 0)

private theorem unimodHermTwoGauss_det : unimodHermTwoGauss.det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [unimodHermTwoGauss, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
  ext <;> rfl

private theorem unimodHermThreeInt_det : unimodHermThreeInt.det = 1 := by
  rw [Matrix.det_fin_three]
  decide

private theorem scalarTwoInt_det : scalarTwoInt.det = 2 := by
  rw [Matrix.det_unique]
  rfl

private theorem scalarTwoInt_finiteMult : FiniteMultiplicity (2 : ℤ) scalarTwoInt.det := by
  refine ⟨1, ?_⟩
  rw [scalarTwoInt_det]
  rintro ⟨c, hc⟩
  omega

private theorem scalarTwoInt_detMultiplicity : detMultiplicity (2 : ℤ) scalarTwoInt = 1 := by
  unfold detMultiplicity
  rw [scalarTwoInt_det]
  exact multiplicity_eq_of_dvd_of_not_dvd (by simp) (by rintro ⟨c, hc⟩; omega)

private theorem not_isUnit_natCast_gaussian {p : ℕ} (hp : 2 ≤ p) :
    ¬ IsUnit (p : GaussianInt) := by
  intro hu
  rcases isUnit_iff_dvd_one.mp hu with ⟨z, hz⟩
  have hre := congr_arg Zsqrtd.re hz
  have hp_re : (p : GaussianInt).re = (p : ℤ) := rfl
  have hp_im : (p : GaussianInt).im = 0 := rfl
  simp only [Zsqrtd.re_one, Zsqrtd.re_mul, hp_re, hp_im, mul_zero] at hre
  have hp_ge : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hz_pos : 0 < z.re := by nlinarith
  nlinarith

/-- Embedding `gaussHermTwoGauss` into `M_2(ℂ)` recovers `gaussHermTwo`. -/
theorem gaussHermTwoGauss_map_toComplex :
    gaussHermTwoGauss.map GaussianInt.toComplex = gaussHermTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaussHermTwoGauss, gaussHermTwo, GaussianInt.toComplex_def', sub_eq_add_neg]

/-- `unimodHermTwoGauss` is unimodular over `ℤ[i]`. -/
theorem isUnit_det_unimodHermTwoGauss : IsUnit unimodHermTwoGauss.det := by
  rw [unimodHermTwoGauss_det]
  exact isUnit_one

/-- Since `unimodHermTwoGauss` is unimodular over `ℤ[i]`, its `3`-adic determinant multiplicity
vanishes. -/
theorem detMultiplicity_unimodHermTwoGauss :
    detMultiplicity (3 : GaussianInt) unimodHermTwoGauss = 0 :=
  detMultiplicity_eq_zero_of_isUnit (not_isUnit_natCast_gaussian (by decide))
    isUnit_det_unimodHermTwoGauss

/-- Since `unimodHermThreeInt` is unimodular over `ℤ`, its `3`-adic determinant multiplicity
vanishes. -/
theorem detMultiplicity_unimodHermThreeInt :
    detMultiplicity (3 : ℤ) unimodHermThreeInt = 0 := by
  have hπ : ¬ IsUnit (3 : ℤ) := by
    intro hu
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  have hunit : IsUnit unimodHermThreeInt.det := by
    rw [unimodHermThreeInt_det]
    exact isUnit_one
  exact detMultiplicity_eq_zero_of_isUnit hπ hunit

/-- Unimodular shear congruence by `shearUnimodTwoGauss` transforms `gaussHermTwoGauss`
nontrivially. -/
theorem hermitianCongruence_shear_gaussHermTwoGauss_ne :
    hermitianCongruence (starRingEnd GaussianInt) shearUnimodTwoGauss gaussHermTwoGauss ≠
      gaussHermTwoGauss := by
  intro heq
  have h11 := congr_fun (congr_fun heq 1) 1
  have hre := congr_arg Zsqrtd.re h11
  simp only [hermitianCongruence, involutiveTranspose, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.map_apply, shearUnimodTwoGauss, gaussHermTwoGauss,
    Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte] at hre
  change Zsqrtd.re
      ((starRingEnd GaussianInt ⟨0, 1⟩ * ⟨2, 0⟩ + starRingEnd GaussianInt 1 * ⟨1, -1⟩) *
        ⟨0, 1⟩ +
      (starRingEnd GaussianInt ⟨0, 1⟩ * ⟨1, 1⟩ + starRingEnd GaussianInt 1 * ⟨2, 0⟩) * 1) =
    (2 : ℤ) at hre
  have hstar_i : starRingEnd GaussianInt ⟨0, 1⟩ = ⟨0, -1⟩ := rfl
  have hstar_1 : starRingEnd GaussianInt 1 = ⟨1, 0⟩ := rfl
  have h1_mk : (1 : GaussianInt) = ⟨1, 0⟩ := rfl
  rw [hstar_i, hstar_1, h1_mk] at hre
  dsimp at hre
  omega

/-- Closed critical evaluation of `sphericalEulerProduct` at `(m_V, m) = (3, 2)` and `q_v = 5`
(split): `2976 / 3125`. -/
theorem sphericalEulerProduct_ground_m3_m2_splitFive :
    sphericalEulerProduct placeSplitFive 3 2 (weilSiegelCriticalPoint ℂ 3 2) = 2976 / 3125 := by
  rw [sphericalEulerProduct_at_critical placeSplitFive (by omega)]
  unfold unimodularEulerFactor placeSplitFive
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- Closed critical evaluation of `sphericalEulerProduct` at `(m_V, m) = (3, 2)` and `q_v = 3`
(inert): `224 / 243`. -/
theorem sphericalEulerProduct_ground_m3_m2_inertThree :
    sphericalEulerProduct placeInertThree 3 2 (weilSiegelCriticalPoint ℂ 3 2) = 224 / 243 := by
  rw [sphericalEulerProduct_at_critical placeInertThree (by omega)]
  unfold unimodularEulerFactor placeInertThree
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- Closed critical evaluation of `sphericalEulerProduct` at `(m_V, m) = (3, 2)` and `q_v = 2`
(split): `21 / 32`. -/
theorem sphericalEulerProduct_ground_m3_m2_splitTwo :
    sphericalEulerProduct placeSplitTwo 3 2 (weilSiegelCriticalPoint ℂ 3 2) = 21 / 32 := by
  rw [sphericalEulerProduct_at_critical placeSplitTwo (by omega)]
  unfold unimodularEulerFactor placeSplitTwo
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- Closed rank-one nonsingular evaluation of `rankOneSingularFactor` on `scalarTwoInt` at
`(q_v, m_V) = (2, 2)` and `s₀ = 1 / 2`: `3 / 2`. -/
theorem rankOneSingularFactor_ground_splitTwo :
    ∃ hfin : FiniteMultiplicity (2 : ℤ) scalarTwoInt.det,
      rankOneSingularFactor placeSplitTwo 2 (2 : ℤ) scalarTwoInt hfin
          (weilSiegelCriticalPoint ℂ 2 1) = 3 / 2 := by
  refine ⟨scalarTwoInt_finiteMult, ?_⟩
  rw [rankOneSingularFactor_at_critical placeSplitTwo (by omega) (2 : ℤ) scalarTwoInt
    scalarTwoInt_finiteMult]
  unfold rankOneArithSingularFactor placeSplitTwo
  rw [scalarTwoInt_detMultiplicity,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- Closed inert Euler factor evaluation at `(m_V, m) = (4, 2)` and `q_v = 3`: `2240 / 2187`. -/
theorem unimodularEulerFactor_ground_m4_m2_inertThree :
    unimodularEulerFactor placeInertThree 4 2 = 2240 / 2187 := by
  unfold unimodularEulerFactor placeInertThree
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- Closed split Euler factor evaluation at `(m_V, m) = (4, 2)` and `q_v = 5`:
`77376 / 78125`. -/
theorem unimodularEulerFactor_ground_m4_m2_splitFive :
    unimodularEulerFactor placeSplitFive 4 2 = 77376 / 78125 := by
  unfold unimodularEulerFactor placeSplitFive
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- Exact three-place normalizer cancellation across `{2, 3, 5}` at `(m_V, m) = (4, 2)`. -/
theorem partialSiegelNormalizer_ground_triple :
    partialSiegelNormalizer Finset.univ primeTriplePlace 4 2 *
      partialUnimodularEulerProduct Finset.univ primeTriplePlace 4 2 = 1 := by
  apply partialSiegelNormalizer_mul_euler Finset.univ primeTriplePlace (by omega)
  · intro v _
    fin_cases v <;> simp [primeTriplePlace, placeSplitTwo, placeInertThree, placeSplitFive]
  · intro v _
    fin_cases v <;> norm_num [primeTriplePlace, placeSplitTwo, placeInertThree, placeSplitFive]

end ConcreteRealizations

/-! ### 6. Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Counterexample 1 (Degenerate split boundary vanishing)**: at self-dual rank `m = m_V ≥ 1`
and a split place (`ω_v = 1`), evaluating `sphericalEulerProduct` at
`s = -s₀(m_V + 1, m_V) = -1/2` annihilates the top `j = m_V - 1` Euler factor. -/
theorem boundary_split_euler_vanishes_neg_half {P : UnramifiedUnitaryPlace} {m_V : ℕ}
    (hm_pos : 1 ≤ m_V) (hsplit : P.quadSign = 1) :
    sphericalEulerProduct P m_V m_V (-weilSiegelCriticalPoint ℂ (m_V + 1) m_V) = 0 := by
  unfold sphericalEulerProduct
  apply Finset.prod_eq_zero (i := m_V - 1)
  · exact Finset.mem_range.mpr (by omega)
  · have h2s : 2 * (-weilSiegelCriticalPoint ℂ (m_V + 1) m_V) = -1 := by
      rw [weilSiegelCriticalPoint]
      have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
      field_simp [htwo]
      push_cast
      ring
    have hsub : ((m_V - 1 : ℕ) : ℂ) = (m_V : ℂ) - 1 := by
      simpa using (Nat.cast_sub hm_pos : ((m_V - 1 : ℕ) : ℂ) = _)
    have hexp : -(2 * (-weilSiegelCriticalPoint ℂ (m_V + 1) m_V) + (m_V : ℂ) -
        ((m_V - 1 : ℕ) : ℂ)) = 0 := by
      rw [h2s, hsub]
      ring
    rw [hsplit, one_pow, one_mul, hexp, Complex.cpow_zero, sub_self]

/-- Singular `2 × 2` complex Hermitian matrix `[[1, 1], [1, 1]]` of rank `1`. -/
@[expose] def singularHermTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ ↦ 1

/-- Singular `2 × 2` integral symmetric matrix `[[1, 1], [1, 1]]` over `ℤ`. -/
@[expose] def singularHermTwoInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun _ _ ↦ 1

/-- Involutive Hermitian symmetry of `singularHermTwo`. -/
theorem singularHermTwo_isHermitianMat :
    IsHermitianMat (starRingEnd ℂ) singularHermTwo := by
  rw [isHermitianMat_complex_iff]
  ext i j
  simp [singularHermTwo]

/-- Zero determinant of `singularHermTwo`. -/
theorem singularHermTwo_det_eq_zero : singularHermTwo.det = 0 := by
  rw [Matrix.det_fin_two]
  simp [singularHermTwo]

/-- **Counterexample 2a (Singular Hermitian matrix failing nonsingularity)**: `singularHermTwo`
is Hermitian yet fails `IsUnit det`. -/
theorem singularHermTwo_not_isUnit_det : ¬ IsUnit singularHermTwo.det := by
  rw [singularHermTwo_det_eq_zero]
  exact not_isUnit_zero

/-- **Counterexample 2b (Singular integral matrix failing `FiniteMultiplicity`)**:
`singularHermTwoInt` has `det = 0`, violating `FiniteMultiplicity (2 : ℤ) det`. -/
theorem singularHermTwoInt_not_finiteMultiplicity :
    ¬ FiniteMultiplicity (2 : ℤ) singularHermTwoInt.det := by
  have hdet : singularHermTwoInt.det = 0 := by
    rw [Matrix.det_fin_two]
    decide
  rw [hdet]
  rintro ⟨n, hn⟩
  exact hn (dvd_zero _)

/-- Non-Hermitian nonsingular complex symmetric `2 × 2` matrix `[[1, i], [i, 1]]`. -/
@[expose] def nonHermSymTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then 1 else Complex.I

/-- Transpose symmetry of `nonHermSymTwo`. -/
theorem nonHermSymTwo_transpose : nonHermSymTwo.transpose = nonHermSymTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nonHermSymTwo]

/-- Nonsingularity (`IsUnit det`) of `nonHermSymTwo`. -/
theorem nonHermSymTwo_isUnit_det : IsUnit nonHermSymTwo.det := by
  have hdet : nonHermSymTwo.det = 2 := by
    rw [Matrix.det_fin_two]
    simp [nonHermSymTwo]
    norm_num
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- **Counterexample 3 (Complex symmetric nonsingular matrix failing Hermitianness)**:
`nonHermSymTwo` violates `βᴴ = β`. -/
theorem nonHermSymTwo_not_conjTranspose : nonHermSymTwoᴴ ≠ nonHermSymTwo := by
  intro heq
  have h01 := congr_fun (congr_fun heq 0) 1
  simp only [Matrix.conjTranspose_apply, nonHermSymTwo, Matrix.of_apply, Fin.isValue,
    one_ne_zero, zero_ne_one, ↓reduceIte, RCLike.star_def, Complex.conj_I] at h01
  have him := congr_arg Complex.im h01
  simp only [Complex.neg_im, Complex.I_im] at him
  linarith

/-- **Counterexample 4 (Off-critical shift breaking specialization)**: shifting `s` from
`s₀(3, 2) = 1/2` to `s₀(3, 2) + 1 = 3/2` breaks equality between `sphericalEulerProduct` and
`unimodularEulerFactor`. -/
theorem off_critical_euler_ne_unimodular :
    sphericalEulerProduct placeInertThree 3 2 (weilSiegelCriticalPoint ℂ 3 2 + 1) ≠
      unimodularEulerFactor placeInertThree 3 2 := by
  have hlhs_eq : sphericalEulerProduct placeInertThree 3 2 (weilSiegelCriticalPoint ℂ 3 2 + 1) =
      sphericalEulerProduct placeInertThree 5 2 (weilSiegelCriticalPoint ℂ 5 2) := by
    unfold sphericalEulerProduct
    apply Finset.prod_congr rfl
    intro j hj
    have hj_lt : j < 2 := Finset.mem_range.mp hj
    have hsign : placeInertThree.quadSign ^ (3 - j) = placeInertThree.quadSign ^ (5 - j) := by
      have h5 : 5 - j = (3 - j) + 2 := by omega
      rw [h5, pow_add]
      simp [placeInertThree]
    have hexp : 2 * (weilSiegelCriticalPoint ℂ 3 2 + 1) + ((2 : ℕ) : ℂ) - (j : ℂ) =
        2 * weilSiegelCriticalPoint ℂ 5 2 + ((2 : ℕ) : ℂ) - (j : ℂ) := by
      rw [weilSiegelCriticalPoint, weilSiegelCriticalPoint]
      push_cast
      ring
    rw [hsign, hexp]
  rw [hlhs_eq, sphericalEulerProduct_at_critical placeInertThree (by omega : 2 ≤ 5)]
  unfold unimodularEulerFactor placeInertThree
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- **Counterexample 5a (Sharpness of `m ≤ m_V` for nonvanishing)**: whenever `m_V < m`, the
`j = m_V` term collapses to `1 - 1 = 0`, forcing `unimodularEulerFactor P m_V m = 0`. -/
theorem supercritical_rank_euler_eq_zero (P : UnramifiedUnitaryPlace) {m_V m : ℕ}
    (hm : m_V < m) : unimodularEulerFactor P m_V m = 0 := by
  unfold unimodularEulerFactor
  apply Finset.prod_eq_zero (i := m_V) (Finset.mem_range.mpr hm)
  simp

/-- **Counterexample 5b (Sharpness of `1 ≤ m_V` in rank-one critical specialization)**: at
`m_V = 0` (`s₀ = -1 / 2`), `rankOneSingularFactor` on `scalarTwoInt` evaluates to `3`, whereas
`rankOneArithSingularFactor` truncates `0 - 1` in `ℕ` and evaluates to `2`. -/
theorem rankOneSingularFactor_mV_zero_ne :
    ∃ hfin : FiniteMultiplicity (2 : ℤ) scalarTwoInt.det,
      rankOneSingularFactor placeSplitTwo 0 (2 : ℤ) scalarTwoInt hfin
          (weilSiegelCriticalPoint ℂ 0 1) ≠
        rankOneArithSingularFactor placeSplitTwo 0 (2 : ℤ) scalarTwoInt hfin := by
  refine ⟨scalarTwoInt_finiteMult, ?_⟩
  unfold rankOneSingularFactor rankOneArithSingularFactor placeSplitTwo
  rw [scalarTwoInt_detMultiplicity,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  have hs0 : -(2 * weilSiegelCriticalPoint ℂ 0 1) = 1 := by
    rw [weilSiegelCriticalPoint]
    norm_num
  rw [hs0, Complex.cpow_one]
  norm_num

/-- **Counterexample 6a (Non-unimodular congruence fails determinant unithood)**:
`diagHermTwoInt` has `det = 2 ∉ ℤˣ`. -/
theorem non_unimodular_congruence_not_isUnit_det : ¬ IsUnit diagHermTwoInt.det := by
  have hdetU : diagHermTwoInt.det = 2 := by
    rw [Matrix.det_fin_two]
    decide
  rw [hdetU]
  intro hu
  rcases Int.isUnit_iff.mp hu with h | h <;> omega

/-- **Counterexample 6b (Non-unimodular congruence alters `detMultiplicity`)**: congruence by
`diagHermTwoInt` (`det = 2 ∉ ℤˣ`) shifts the `2`-adic determinant multiplicity of `I_2` from `0`
to `2`. -/
theorem non_unimodular_congruence_changes_detMultiplicity :
    detMultiplicity (2 : ℤ) (hermitianCongruence (RingHom.id ℤ) diagHermTwoInt 1) ≠
      detMultiplicity (2 : ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hdetU : diagHermTwoInt.det = 2 := by
    rw [Matrix.det_fin_two]
    decide
  have hdet_congr : (hermitianCongruence (RingHom.id ℤ) diagHermTwoInt 1).det = 4 := by
    rw [det_hermitianCongruence, RingHom.id_apply, hdetU, Matrix.det_one]
    norm_num
  have hmult_congr :
      detMultiplicity (2 : ℤ) (hermitianCongruence (RingHom.id ℤ) diagHermTwoInt 1) = 2 := by
    unfold detMultiplicity
    rw [hdet_congr]
    exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by rintro ⟨c, hc⟩; omega)
  have hmult_id : detMultiplicity (2 : ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
    unfold detMultiplicity
    rw [Matrix.det_one]
    exact multiplicity_eq_of_dvd_of_not_dvd (by simp) (by rintro ⟨c, hc⟩; omega)
  rw [hmult_congr, hmult_id]
  omega

end SharpnessCounterexamples

end PaperLib.NumberTheory.Automorphic.SiegelDensityEuler

end
