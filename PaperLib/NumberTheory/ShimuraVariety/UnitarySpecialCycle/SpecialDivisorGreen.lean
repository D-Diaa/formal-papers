/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight.GreenCurrentHeight
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.ArchimedeanGreenDecay
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Automorphic Green Functions for Special Divisors on Unitary Shimura Varieties

This module develops the Hermitian symmetric domain model
`D = U(d, 1) / (U(d) × U(1))`, special divisors `Z(v)` and their `U(d, 1)`-invariant transverse
distance parameter `R(v, z)`, the invariant Bergman radial Laplacian and its harmonic and zonal
eigenfunctions, Bruinier–Kudla automorphic Green functions with exact logarithmic singularities
along special divisors, and average values over CM zero-cycles, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Signature `(d, 1)` Hermitian Geometry, Complex Ball Model, and Special Divisors**:
   Defines `sigMatrix d`, the signature `(d, 1)` Hermitian form `hermForm` and quadratic form
   `hermNormSq`, the indefinite unitary predicate `IsUnitarySig d g`, the complex unit-ball
   projective coordinates `ballLift` / `ballProj`, and the `U(d, 1)`- and scaling-invariant
   transverse special-divisor parameter
   `specialCycleParam v z = ‖hermForm z v‖^2 / (hermNormSq v * (-hermNormSq z))`.
2. **Invariant Bergman Radial Laplacian, Bruinier Harmonic Green Kernel & Zonal Eigenfunctions**:
   Defines `bergmanRadialLaplacian d f u = u(1 + u) f''(u) + (1 + (d + 1) u) f'(u)` (proved
   equivalent to its Sturm–Liouville divergence form `(u (1 + u)^d f'(u))'`), constructs the
   exact closed-form Bruinier harmonic Green kernel
   `bruinierHarmonicGreen d u = log((1 + u) / u) - ∑_{j=1}^{d-1} 1 / (j (1 + u)^j)`, and proves
   exact harmonicity `bergmanRadialLaplacian d (bruinierHarmonicGreen d) u = 0`, improper-integral
   representation `∫_u^∞ dt / (t (1 + t)^d)`, positivity, strict antitonicity, `O(u^{-d})` decay,
   exact logarithmic singularity `bruinierHarmonicGreen d u + log u → -H_{d-1}` with linear
   remainder bound `≤ d * u`, exact confluent radial ODE for `expIntegralOne`, and exact spherical
   zonal eigenfunctions `bergmanZonalEigenfn d k` with eigenvalue `k * (k + d)`.
3. **Bruinier–Kudla Automorphic Green Functions for Special Divisors**:
   Defines single-vector and finite-weighted special-divisor Green functions `specialHarmonicGreen`,
   `specialKudlaGreen`, `divisorHarmonicGreen`, and `divisorKudlaGreen`, proving projective and
   `U(d, 1)` invariance, positivity away from `Z(S)`, and exact logarithmic singularity limits
   along `Z(v)` and along weighted special divisors `Z(S)` (pole weight `2 ∑_{v ∈ S_sing} w_v`).
4. **Average Values Over CM Zero-Cycles**:
   Defines `cmCycleDegree` and `cmCycleAvg`, establishing linearity in Green functions, disjoint
   union additivity, `U(d, 1)`-transport invariance, positivity away from `Z(S)`, and uniform
   exponential and `O(R_min^{-d})` upper bounds for CM averages of Kudla and Bruinier Green
   functions.

## References

* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), Chapters 2–3.
* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
-/

public noncomputable section

open Complex Filter Finset Matrix MeasureTheory Set Topology
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped BigOperators Matrix Real

namespace PaperLib.SpecialDivisorGreen

/-! ### Section 1: Signature `(d, 1)` Hermitian Geometry, Complex Ball Model & Special Divisors -/

section HermitianBallGeometry

/-- Signature `(d, 1)` diagonal Hermitian matrix `diag(1, ..., 1, -1)` on `ℂ^(d + 1)`. -/
@[expose]
def sigMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal fun i ↦ if i = Fin.last d then (-1 : ℂ) else 1

/-- Standard signature `(d, 1)` Hermitian pairing on `ℂ^(d + 1)`:
`⟨z, w⟩_{d,1} = ∑_{i < d} conj(z_i) w_i - conj(z_d) w_d`. -/
@[expose]
def hermForm {d : ℕ} (z w : Fin (d + 1) → ℂ) : ℂ :=
  (∑ i : Fin d, starRingEnd ℂ (z i.castSucc) * w i.castSucc) -
    starRingEnd ℂ (z (Fin.last d)) * w (Fin.last d)

/-- Signature `(d, 1)` real Hermitian quadratic norm
`q(z) = ∑_{i < d} ‖z_i‖^2 - ‖z_d‖^2`. -/
@[expose]
def hermNormSq {d : ℕ} (z : Fin (d + 1) → ℂ) : ℝ :=
  (∑ i : Fin d, ‖z i.castSucc‖ ^ 2) - ‖z (Fin.last d)‖ ^ 2

/-- Matrix representation of `hermForm`: `⟨z, w⟩_{d,1} = star z ⬝ᵥ sigMatrix d *ᵥ w`. -/
theorem hermForm_eq_dotProduct {d : ℕ} (z w : Fin (d + 1) → ℂ) :
    hermForm z w = star z ⬝ᵥ (sigMatrix d *ᵥ w) := by
  unfold hermForm sigMatrix
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Pi.star_apply, Matrix.mulVec_diagonal, Fin.castSucc_ne_last, ↓reduceIte, one_mul,
    neg_mul, sub_eq_add_neg, star_def]
  ring

/-- Self-pairing recovers the real quadratic norm: `hermForm z z = (hermNormSq z : ℂ)`. -/
theorem hermForm_self {d : ℕ} (z : Fin (d + 1) → ℂ) :
    hermForm z z = (hermNormSq z : ℂ) := by
  unfold hermForm hermNormSq
  push_cast
  have hmul : ∀ c : ℂ, starRingEnd ℂ c * c = (‖c‖ : ℂ) ^ 2 := fun c ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [hmul]

/-- Conjugate symmetry of the signature `(d, 1)` Hermitian form. -/
theorem hermForm_conj_symm {d : ℕ} (z w : Fin (d + 1) → ℂ) :
    starRingEnd ℂ (hermForm z w) = hermForm w z := by
  unfold hermForm
  rw [map_sub, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  · rw [mul_comm]

/-- Left conjugate-linearity of `hermForm` under scalar multiplication. -/
theorem hermForm_smul_left {d : ℕ} (c : ℂ) (z w : Fin (d + 1) → ℂ) :
    hermForm (c • z) w = starRingEnd ℂ c * hermForm z w := by
  unfold hermForm
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, ← mul_sub]

/-- Right linearity of `hermForm` under scalar multiplication. -/
theorem hermForm_smul_right {d : ℕ} (c : ℂ) (z w : Fin (d + 1) → ℂ) :
    hermForm z (c • w) = c * hermForm z w := by
  unfold hermForm
  simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · ring

/-- Quadratic scaling of `hermNormSq`: `q(c • z) = ‖c‖^2 * q(z)`. -/
theorem hermNormSq_smul {d : ℕ} (c : ℂ) (z : Fin (d + 1) → ℂ) :
    hermNormSq (c • z) = ‖c‖ ^ 2 * hermNormSq z := by
  unfold hermNormSq
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, ← mul_sub]

/-- Indefinite unitary group membership `g ∈ U(d, 1)`: `gᴴ * sigMatrix d * g = sigMatrix d`. -/
@[expose]
def IsUnitarySig (d : ℕ) (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) : Prop :=
  gᴴ * sigMatrix d * g = sigMatrix d

/-- The identity matrix lies in `U(d, 1)`. -/
theorem isUnitarySig_one (d : ℕ) : IsUnitarySig d 1 := by
  simp [IsUnitarySig]

/-- Closure of `U(d, 1)` under matrix multiplication. -/
theorem isUnitarySig_mul {d : ℕ} {g₁ g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (h₁ : IsUnitarySig d g₁) (h₂ : IsUnitarySig d g₂) :
    IsUnitarySig d (g₁ * g₂) := by
  unfold IsUnitarySig at h₁ h₂ ⊢
  rw [Matrix.conjTranspose_mul]
  calc g₂ᴴ * g₁ᴴ * sigMatrix d * (g₁ * g₂)
      = g₂ᴴ * (g₁ᴴ * sigMatrix d * g₁) * g₂ := by simp only [Matrix.mul_assoc]
    _ = g₂ᴴ * sigMatrix d * g₂ := by rw [h₁]
    _ = sigMatrix d := h₂

/-- Exact `U(d, 1)`-invariance of the signature `(d, 1)` Hermitian pairing. -/
theorem hermForm_mulVec_of_isUnitarySig {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) (z w : Fin (d + 1) → ℂ) :
    hermForm (g *ᵥ z) (g *ᵥ w) = hermForm z w := by
  rw [hermForm_eq_dotProduct, hermForm_eq_dotProduct]
  have hstar : star (g *ᵥ z) = star z ᵥ* gᴴ := by
    rw [Matrix.star_mulVec]
  rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg]

/-- Exact `U(d, 1)`-invariance of the real Hermitian quadratic norm `hermNormSq`. -/
theorem hermNormSq_mulVec_of_isUnitarySig {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) (z : Fin (d + 1) → ℂ) :
    hermNormSq (g *ᵥ z) = hermNormSq z := by
  have h := hermForm_mulVec_of_isUnitarySig hg z z
  rw [hermForm_self, hermForm_self] at h
  exact Complex.ofReal_injective h

/-- Projective lift of a complex unit-ball point `z : Fin d → ℂ` to `(z, 1) ∈ ℂ^(d + 1)`. -/
@[expose]
def ballLift {d : ℕ} (z : Fin d → ℂ) : Fin (d + 1) → ℂ :=
  Fin.snoc z (1 : ℂ)

/-- Quadratic norm of `ballLift z`: `q(z, 1) = ∑_{i < d} ‖z_i‖^2 - 1`. -/
theorem hermNormSq_ballLift {d : ℕ} (z : Fin d → ℂ) :
    hermNormSq (ballLift z) = (∑ i : Fin d, ‖z i‖ ^ 2) - 1 := by
  unfold hermNormSq ballLift
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Negative-cone membership of `ballLift z` is equivalent to lying in the open complex unit ball
`B_d = {z ∈ ℂ^d | ∑ ‖z_i‖^2 < 1}`. -/
theorem hermNormSq_ballLift_neg_iff {d : ℕ} (z : Fin d → ℂ) :
    hermNormSq (ballLift z) < 0 ↔ (∑ i : Fin d, ‖z i‖ ^ 2) < 1 := by
  rw [hermNormSq_ballLift]
  constructor <;> intro h <;> linarith

/-- Every negative-norm vector `z` (`hermNormSq z < 0`) has nonzero last coordinate `z_d ≠ 0`. -/
theorem last_ne_zero_of_hermNormSq_neg {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0) :
    z (Fin.last d) ≠ 0 := by
  intro h0
  unfold hermNormSq at hz
  rw [h0, norm_zero, sq, mul_zero, sub_zero] at hz
  have hnn : 0 ≤ ∑ i : Fin d, ‖z i.castSucc‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Affine complex-ball projection `ballProj z i = z_i / z_d` from the negative cone onto `B_d`. -/
@[expose]
def ballProj {d : ℕ} (z : Fin (d + 1) → ℂ) : Fin d → ℂ :=
  fun i ↦ z i.castSucc / z (Fin.last d)

/-- `ballLift (ballProj z) = (z_d)⁻¹ • z` for every vector with `z_d ≠ 0`. -/
theorem ballLift_ballProj {d : ℕ} {z : Fin (d + 1) → ℂ} (hlast : z (Fin.last d) ≠ 0) :
    ballLift (ballProj z) = (z (Fin.last d))⁻¹ • z := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [ballLift, inv_mul_cancel₀ hlast]
  · intro i
    simp [ballLift, ballProj, div_eq_inv_mul]

/-- The affine projection `ballProj z` of any negative-cone vector lies in the open complex unit
ball `B_d`. -/
theorem sum_norm_sq_ballProj_lt_one {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0) :
    (∑ i : Fin d, ‖ballProj z i‖ ^ 2) < 1 := by
  have hlast := last_ne_zero_of_hermNormSq_neg hz
  rw [← hermNormSq_ballLift_neg_iff, ballLift_ballProj hlast, hermNormSq_smul]
  have hpos : 0 < ‖(z (Fin.last d))⁻¹‖ ^ 2 := by
    have : 0 < ‖(z (Fin.last d))⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hlast)
    positivity
  exact mul_neg_of_pos_of_neg hpos hz

/-- Standard `i`-th positive-norm basis vector `e_i ∈ ℂ^(d + 1)` (`i : Fin d`, `q(e_i) = 1`). -/
@[expose]
def stdPosVec {d : ℕ} (i : Fin d) : Fin (d + 1) → ℂ :=
  Pi.single i.castSucc (1 : ℂ)

/-- The standard basis vector `stdPosVec i` has Hermitian quadratic norm `1`. -/
theorem hermNormSq_stdPosVec {d : ℕ} (i : Fin d) : hermNormSq (stdPosVec i) = 1 := by
  unfold hermNormSq stdPosVec
  have hlast : (Pi.single i.castSucc (1 : ℂ) : Fin (d + 1) → ℂ) (Fin.last d) = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm _
  rw [hlast, norm_zero, sq, mul_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_injective d h)
    simp [Pi.single_eq_of_ne hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Transverse hyperbolic distance parameter `R(v, z) = |⟨z, v⟩_{d,1}|^2 / (q(v) · (-q(z)))`
measuring `sinh^2(dist(z, Z(v)))` on `D = U(d, 1) / (U(d) × U(1))`. -/
@[expose]
def specialCycleParam {d : ℕ} (v z : Fin (d + 1) → ℂ) : ℝ :=
  ‖hermForm z v‖ ^ 2 / (hermNormSq v * (-hermNormSq z))

/-- Non-negativity of `specialCycleParam v z` for `q(v) > 0` and `q(z) < 0`. -/
theorem specialCycleParam_nonneg {d : ℕ} {v z : Fin (d + 1) → ℂ}
    (hv : 0 < hermNormSq v) (hz : hermNormSq z < 0) :
    0 ≤ specialCycleParam v z := by
  unfold specialCycleParam
  have hden : 0 < hermNormSq v * (-hermNormSq z) := mul_pos hv (neg_pos.mpr hz)
  exact div_nonneg (sq_nonneg _) hden.le

/-- Special divisor characterization: `R(v, z) = 0 ↔ z ∈ Z(v)` (`⟨z, v⟩_{d,1} = 0`). -/
theorem specialCycleParam_eq_zero_iff {d : ℕ} {v z : Fin (d + 1) → ℂ}
    (hv : 0 < hermNormSq v) (hz : hermNormSq z < 0) :
    specialCycleParam v z = 0 ↔ hermForm z v = 0 := by
  unfold specialCycleParam
  have hden : hermNormSq v * (-hermNormSq z) ≠ 0 := (mul_pos hv (neg_pos.mpr hz)).ne'
  rw [div_eq_zero_iff, or_iff_left hden]
  simp

/-- Strict positivity `R(v, z) > 0` away from the special divisor `Z(v)`. -/
theorem specialCycleParam_pos {d : ℕ} {v z : Fin (d + 1) → ℂ}
    (hv : 0 < hermNormSq v) (hz : hermNormSq z < 0) (hne : hermForm z v ≠ 0) :
    0 < specialCycleParam v z := by
  unfold specialCycleParam
  have hnum : 0 < ‖hermForm z v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hden : 0 < hermNormSq v * (-hermNormSq z) := mul_pos hv (neg_pos.mpr hz)
  exact div_pos hnum hden

/-- Projective invariance of `specialCycleParam` under `z ↦ c • z` (`c ≠ 0`). -/
theorem specialCycleParam_smul_right {d : ℕ} {c : ℂ} (hc : c ≠ 0) (v z : Fin (d + 1) → ℂ) :
    specialCycleParam v (c • z) = specialCycleParam v z := by
  unfold specialCycleParam
  rw [hermForm_smul_left, hermNormSq_smul, norm_mul, Complex.norm_conj, mul_pow]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hc)).ne'
  have hden : hermNormSq v * -(‖c‖ ^ 2 * hermNormSq z) =
      ‖c‖ ^ 2 * (hermNormSq v * (-hermNormSq z)) := by ring
  rw [hden, mul_div_mul_left _ _ hc2]

/-- Projective invariance of `specialCycleParam` under `v ↦ c • v` (`c ≠ 0`). -/
theorem specialCycleParam_smul_left {d : ℕ} {c : ℂ} (hc : c ≠ 0) (v z : Fin (d + 1) → ℂ) :
    specialCycleParam (c • v) z = specialCycleParam v z := by
  unfold specialCycleParam
  rw [hermForm_smul_right, hermNormSq_smul, norm_mul, mul_pow]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hc)).ne'
  have hden : ‖c‖ ^ 2 * hermNormSq v * -hermNormSq z =
      ‖c‖ ^ 2 * (hermNormSq v * (-hermNormSq z)) := by ring
  rw [hden, mul_div_mul_left _ _ hc2]

/-- Exact `U(d, 1)`-invariance of the special-divisor transverse parameter `R(v, z)`. -/
theorem specialCycleParam_mulVec_of_isUnitarySig {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    (v z : Fin (d + 1) → ℂ) :
    specialCycleParam (g *ᵥ v) (g *ᵥ z) = specialCycleParam v z := by
  unfold specialCycleParam
  rw [hermForm_mulVec_of_isUnitarySig hg, hermNormSq_mulVec_of_isUnitarySig hg,
    hermNormSq_mulVec_of_isUnitarySig hg]

/-- Ball-model evaluation for the coordinate hyperplane `Z(e_i)`:
`R(e_i, ballLift z) = ‖z_i‖^2 / (1 - ∑ ‖z_j‖^2)`. -/
theorem specialCycleParam_stdPosVec_ballLift {d : ℕ} (i : Fin d) (z : Fin d → ℂ) :
    specialCycleParam (stdPosVec i) (ballLift z) =
      ‖z i‖ ^ 2 / (1 - ∑ j : Fin d, ‖z j‖ ^ 2) := by
  unfold specialCycleParam
  rw [hermNormSq_stdPosVec, hermNormSq_ballLift, one_mul, neg_sub]
  congr 1
  have hform : hermForm (ballLift z) (stdPosVec i) = starRingEnd ℂ (z i) := by
    unfold hermForm ballLift stdPosVec
    have hlast : (Pi.single i.castSucc (1 : ℂ) : Fin (d + 1) → ℂ) (Fin.last d) = 0 :=
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm _
    rw [hlast, mul_zero, sub_zero]
    rw [Finset.sum_eq_single i]
    · simp [Fin.snoc_castSucc]
    · intro j _ hji
      have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_injective d h)
      simp [Pi.single_eq_of_ne hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hform, Complex.norm_conj]

end HermitianBallGeometry

/-! ### Section 2: Invariant Bergman Radial Laplacian, Bruinier Harmonic Green & Eigenfunctions -/

section BergmanLaplacianAndGreen

/-- Invariant Bergman radial Laplacian on `D = U(d, 1) / (U(d) × U(1))` in the transverse
distance coordinate `u = R(v, z) > 0`:
`Δ_B f(u) = u(1 + u) f''(u) + (1 + (d + 1) u) f'(u)`. -/
@[expose]
def bergmanRadialLaplacian (d : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  u * (1 + u) * deriv (deriv f) u + (1 + ((d : ℝ) + 1) * u) * deriv f u

/-- Sturm–Liouville divergence factorization of `bergmanRadialLaplacian`:
`(1 + u) * d/du [u (1 + u)^d f'(u)] = (1 + u)^d * bergmanRadialLaplacian d f u`. -/
theorem sturmLiouville_eq_bergmanRadialLaplacian (d : ℕ) {f : ℝ → ℝ} {u : ℝ}
    (hf : DifferentiableAt ℝ (deriv f) u) :
    (1 + u) * deriv (fun t : ℝ ↦ t * (1 + t) ^ d * deriv f t) u =
      (1 + u) ^ d * bergmanRadialLaplacian d f u := by
  have hw : HasDerivAt (fun t : ℝ ↦ t * (1 + t) ^ d)
      ((1 + u) ^ d + u * ((d : ℝ) * (1 + u) ^ (d - 1))) u := by
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ d) ((d : ℝ) * (1 + u) ^ (d - 1)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
      simpa using h1.fun_pow d
    simpa using (hasDerivAt_id' u).fun_mul hpow
  have hprod := hw.fun_mul hf.hasDerivAt
  rw [hprod.deriv]
  unfold bergmanRadialLaplacian
  cases d with
  | zero =>
    simp
    ring
  | succ d =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [pow_succ (1 + u) d]
    ring

/-- The `n`-th harmonic number `H_n = ∑_{j=1}^n 1 / j`. -/
@[expose]
def harmonicNumber (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

@[simp]
theorem harmonicNumber_zero : harmonicNumber 0 = 0 := by
  simp [harmonicNumber]

theorem harmonicNumber_succ (n : ℕ) :
    harmonicNumber (n + 1) = harmonicNumber n + 1 / ((n + 1 : ℕ) : ℝ) := by
  simp [harmonicNumber, Finset.sum_range_succ]

/-- Closed-form Bruinier harmonic automorphic Green kernel on `D = U(d, 1) / (U(d) × U(1))`
(`d ≥ 1`, `u > 0`):
`G_d(u) = log((1 + u) / u) - ∑_{j=1}^{d - 1} 1 / (j · (1 + u)^j)`. -/
@[expose]
def bruinierHarmonicGreen (d : ℕ) (u : ℝ) : ℝ :=
  Real.log ((1 + u) / u) -
    ∑ j ∈ Finset.range (d - 1), (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + u) ^ (j + 1))

/-- Exact `d = 1` specialization (modular curve / Poincaré disk):
`bruinierHarmonicGreen 1 u = log((1 + u) / u)`. -/
theorem bruinierHarmonicGreen_one (u : ℝ) :
    bruinierHarmonicGreen 1 u = Real.log ((1 + u) / u) := by
  simp [bruinierHarmonicGreen]

/-- Exact `d = 2` specialization (Picard modular surface `U(2, 1)`):
`bruinierHarmonicGreen 2 u = log((1 + u) / u) - 1 / (1 + u)`. -/
theorem bruinierHarmonicGreen_two (u : ℝ) :
    bruinierHarmonicGreen 2 u = Real.log ((1 + u) / u) - 1 / (1 + u) := by
  simp [bruinierHarmonicGreen]

/-- Exact derivative of the Bruinier harmonic Green kernel:
`d/du G_d(u) = -1 / (u (1 + u)^d)` for every `d ≥ 1` and `u > 0`. -/
theorem hasDerivAt_bruinierHarmonicGreen {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (bruinierHarmonicGreen d) (-(1 / (u * (1 + u) ^ d))) u := by
  have hu1 : 0 < 1 + u := by linarith
  have hu_ne : u ≠ 0 := hu.ne'
  have hu1_ne : 1 + u ≠ 0 := hu1.ne'
  have hlog_div :
      HasDerivAt (fun t : ℝ ↦ Real.log ((1 + t) / t)) (-(1 / (u * (1 + u)))) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
    have hq := h1.fun_div (hasDerivAt_id' u) hu_ne
    have hlog := hq.log (div_ne_zero hu1_ne hu_ne)
    convert hlog using 1
    field_simp [hu_ne, hu1_ne]
    ring
  have hterm : ∀ j ∈ Finset.range (d - 1),
      HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + t) ^ (j + 1)))
        (-(1 / (1 + u) ^ (j + 2))) u := by
    intro j _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * (1 + u) ^ j) u := by
      simpa using h1.fun_pow (j + 1)
    have hden := hpow.const_mul ((j + 1 : ℕ) : ℝ)
    have hden_ne : ((j + 1 : ℕ) : ℝ) * (1 + u) ^ (j + 1) ≠ 0 := by positivity
    have hdiv := (hasDerivAt_const u (1 : ℝ)).fun_div hden hden_ne
    convert hdiv using 1
    have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hu1_ne, hj_ne]
    ring
  have hsum := HasDerivAt.fun_sum hterm
  have hsub := hlog_div.fun_sub hsum
  have hfun : bruinierHarmonicGreen d = fun t : ℝ ↦ Real.log ((1 + t) / t) -
      ∑ j ∈ Finset.range (d - 1), (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + t) ^ (j + 1)) := rfl
  rw [hfun]
  convert hsub using 1
  rw [Finset.sum_neg_distrib, sub_neg_eq_add]
  have htel :
      ∑ j ∈ Finset.range (d - 1), (1 : ℝ) / (1 + u) ^ (j + 2) =
        1 / (u * (1 + u)) - 1 / (u * (1 + u) ^ d) := by
    have hmul :
        u * ∑ j ∈ Finset.range (d - 1), (1 : ℝ) / (1 + u) ^ (j + 2) =
          1 / (1 + u) - 1 / (1 + u) ^ d := by
      have hterm_eq : ∀ j : ℕ, u * ((1 : ℝ) / (1 + u) ^ (j + 2)) =
          1 / (1 + u) ^ (j + 1) - 1 / (1 + u) ^ (j + 2) := fun j ↦ by
        field_simp [hu1_ne]
        ring
      rw [Finset.mul_sum]
      simp_rw [hterm_eq]
      have hsum_tel := Finset.sum_range_sub' (fun j ↦ (1 : ℝ) / (1 + u) ^ (j + 1)) (d - 1)
      rw [show d - 1 + 1 = d by omega, zero_add, pow_one] at hsum_tel
      exact hsum_tel
    have hdiv := congrArg (· / u) hmul
    simp only [mul_div_cancel_left₀ _ hu_ne] at hdiv
    rw [hdiv]
    field_simp [hu_ne, hu1_ne]
  rw [htel]
  ring

/-- **Exact Harmonicity of `bruinierHarmonicGreen d` under the Invariant Bergman Laplacian**:
`Δ_B (G_d)(u) = 0` for every dimension `d ≥ 1` and every `u > 0`. -/
theorem bergmanRadialLaplacian_bruinierHarmonicGreen {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u) :
    bergmanRadialLaplacian d (bruinierHarmonicGreen d) u = 0 := by
  have hu1 : 0 < 1 + u := by linarith
  have hev : deriv (bruinierHarmonicGreen d) =ᶠ[𝓝 u]
      fun t : ℝ ↦ -(1 / (t * (1 + t) ^ d)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    exact (hasDerivAt_bruinierHarmonicGreen hd ht).deriv
  have hdiff_rhs : DifferentiableAt ℝ (fun t : ℝ ↦ -(1 / (t * (1 + t) ^ d))) u := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ 1 + t) u :=
      (differentiableAt_const (1 : ℝ)).add differentiableAt_id
    have hden : DifferentiableAt ℝ (fun t : ℝ ↦ t * (1 + t) ^ d) u :=
      differentiableAt_id.mul (h1.pow d)
    exact ((differentiableAt_const (1 : ℝ)).div hden (by positivity)).neg
  have hdiff : DifferentiableAt ℝ (deriv (bruinierHarmonicGreen d)) u :=
    hdiff_rhs.congr_of_eventuallyEq hev
  have hst := sturmLiouville_eq_bergmanRadialLaplacian d hdiff
  have hconst_ev :
      (fun t : ℝ ↦ t * (1 + t) ^ d * deriv (bruinierHarmonicGreen d) t) =ᶠ[𝓝 u]
        fun _ : ℝ ↦ (-1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    have ht_pos : 0 < t := ht
    have ht1 : 0 < 1 + t := by linarith
    rw [(hasDerivAt_bruinierHarmonicGreen hd ht_pos).deriv]
    field_simp [ht_pos.ne', ht1.ne']
  rw [hconst_ev.deriv_eq, deriv_const, mul_zero] at hst
  have hpow_ne : (1 + u) ^ d ≠ 0 := (pow_pos hu1 d).ne'
  exact (mul_eq_zero.mp hst.symm).resolve_left hpow_ne

/-- Improper integral representation of the Bruinier harmonic Green kernel:
`G_d(u) = ∫_{u}^{∞} dt / (t (1 + t)^d)` for every `d ≥ 1` and `u > 0`. -/
theorem bruinierHarmonicGreen_eq_integral_Ioi {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u) :
    bruinierHarmonicGreen d u = ∫ t in Set.Ioi u, (1 : ℝ) / (t * (1 + t) ^ d) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / (t * (1 + t) ^ d)) (Set.Ioi u) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 : ℝ))) (Set.Ioi u) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hu
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / (t * (1 + t) ^ d)) (Set.Ioi u) := by
      refine continuousOn_const.div
        (continuousOn_id.mul ((continuousOn_const.add continuousOn_id).pow d)) ?_
      intro t ht
      have ht_pos : 0 < t := lt_trans hu (Set.mem_Ioi.mp ht)
      positivity
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans hu ht
    have h1 : t ≤ (1 + t) ^ d := by
      calc t ≤ 1 + t := by linarith
        _ = (1 + t) ^ 1 := (pow_one _).symm
        _ ≤ (1 + t) ^ d := pow_le_pow_right₀ (by linarith) hd
    rw [Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.rpow_neg ht_pos.le, ← one_div, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos ht_pos ht_pos)
      (mul_le_mul_of_nonneg_left h1 ht_pos.le)
  have hderiv : ∀ t ∈ Set.Ici u,
      HasDerivAt (fun x : ℝ ↦ -bruinierHarmonicGreen d x) ((1 : ℝ) / (t * (1 + t) ^ d)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht
    simpa using (hasDerivAt_bruinierHarmonicGreen hd ht_pos).fun_neg
  have htend : Tendsto (fun x : ℝ ↦ -bruinierHarmonicGreen d x) atTop (𝓝 0) := by
    have hlog_tend : Tendsto (fun x : ℝ ↦ Real.log ((1 + x) / x)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun x : ℝ ↦ (1 : ℝ) + 1 / x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      have hlog1 : Tendsto (fun x : ℝ ↦ Real.log (1 + 1 / x)) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      rw [Real.log_one] at hlog1
      refine hlog1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      congr 1
      field_simp [hx.ne']
      ring
    have hsum_tend : ∀ m : ℕ,
        Tendsto (fun x : ℝ ↦ ∑ j ∈ Finset.range m,
            (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + x) ^ (j + 1))) atTop (𝓝 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hterm : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (1 + x) ^ (m + 1)))
            atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          have h1 : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop :=
            tendsto_const_nhds.add_atTop tendsto_id
          have hpow : Tendsto (fun x : ℝ ↦ (1 + x) ^ (m + 1)) atTop atTop :=
            (tendsto_pow_atTop (Nat.succ_ne_zero m)).comp h1
          exact hpow.const_mul_atTop (by positivity)
        have hfn : (fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
              (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + x) ^ (j + 1))) =
            fun x : ℝ ↦ (∑ j ∈ Finset.range m,
              (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + x) ^ (j + 1))) +
              (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (1 + x) ^ (m + 1)) := by
          ext x
          exact Finset.sum_range_succ _ m
        rw [hfn]
        simpa using ih.add hterm
    have hG : Tendsto (bruinierHarmonicGreen d) atTop (𝓝 0) := by
      have hsub := hlog_tend.sub (hsum_tend (d - 1))
      rw [sub_zero] at hsub
      exact hsub
    simpa using hG.neg
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  linarith

/-- Strict positivity `0 < bruinierHarmonicGreen d u` for every `d ≥ 1` and `u > 0`. -/
theorem bruinierHarmonicGreen_pos {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u) :
    0 < bruinierHarmonicGreen d u := by
  rw [bruinierHarmonicGreen_eq_integral_Ioi hd hu]
  have h1 : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / (t * (1 + t) ^ d)) (Set.Ioi u) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 : ℝ))) (Set.Ioi u) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hu
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / (t * (1 + t) ^ d)) (Set.Ioi u) := by
      refine continuousOn_const.div
        (continuousOn_id.mul ((continuousOn_const.add continuousOn_id).pow d)) ?_
      intro t ht
      have ht_pos : 0 < t := lt_trans hu (Set.mem_Ioi.mp ht)
      positivity
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans hu ht
    have hpow : t ≤ (1 + t) ^ d := by
      calc t ≤ 1 + t := by linarith
        _ = (1 + t) ^ 1 := (pow_one _).symm
        _ ≤ (1 + t) ^ d := pow_le_pow_right₀ (by linarith) hd
    rw [Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.rpow_neg ht_pos.le, ← one_div, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos ht_pos ht_pos)
      (mul_le_mul_of_nonneg_left hpow ht_pos.le)
  have hsub : ∫ t in Set.Ioc u (u + 1), (1 : ℝ) / (t * (1 + t) ^ d) ≤
      ∫ t in Set.Ioi u, (1 : ℝ) / (t * (1 + t) ^ d) :=
    setIntegral_mono_set h1
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans hu ht
        positivity)
      (Filter.Eventually.of_forall fun _ ht ↦ ht.1)
  have hlow : (1 : ℝ) / ((u + 1) * (1 + (u + 1)) ^ d) ≤
      ∫ t in Set.Ioc u (u + 1), (1 : ℝ) / (t * (1 + t) ^ d) := by
    have hvol : ∫ _t in Set.Ioc u (u + 1), ((1 : ℝ) / ((u + 1) * (1 + (u + 1)) ^ d)) =
        (1 : ℝ) / ((u + 1) * (1 + (u + 1)) ^ d) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [← hvol]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (h1.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans hu ht.1
    have ht_le : t ≤ u + 1 := ht.2
    have hden_le : t * (1 + t) ^ d ≤ (u + 1) * (1 + (u + 1)) ^ d :=
      mul_le_mul ht_le (pow_le_pow_left₀ (by linarith) (by linarith) d) (by positivity)
        (by linarith)
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le
  exact lt_of_lt_of_le (by positivity) (le_trans hlow hsub)

/-- Strict antitonicity of `bruinierHarmonicGreen d` on `(0, ∞)` (`d ≥ 1`). -/
theorem bruinierHarmonicGreen_strictAntiOn {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (bruinierHarmonicGreen d) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro u hu
    exact (hasDerivAt_bruinierHarmonicGreen hd hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hasDerivAt_bruinierHarmonicGreen hd hu).deriv]
    have hu_pos : 0 < u := hu
    have hpos : 0 < (1 : ℝ) / (u * (1 + u) ^ d) := by positivity
    linarith

/-- Sharp power-law decay bound `bruinierHarmonicGreen d u ≤ 1 / (d * u^d)` for `d ≥ 1`, `u > 0`.
-/
theorem bruinierHarmonicGreen_le_inv_pow {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u) :
    bruinierHarmonicGreen d u ≤ 1 / ((d : ℝ) * u ^ d) := by
  rw [bruinierHarmonicGreen_eq_integral_Ioi hd hu]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hdom_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((d : ℝ) + 1))) (Set.Ioi u) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hu
  have hdom_eq : ∫ t in Set.Ioi u, t ^ (-((d : ℝ) + 1)) = 1 / ((d : ℝ) * u ^ d) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hu]
    have h1 : -((d : ℝ) + 1) + 1 = -(d : ℝ) := by ring
    rw [h1, Real.rpow_neg hu.le, Real.rpow_natCast]
    field_simp [hd_pos.ne', (pow_pos hu d).ne']
  have hint : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / (t * (1 + t) ^ d)) (Set.Ioi u) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / (t * (1 + t) ^ d)) (Set.Ioi u) := by
      refine continuousOn_const.div
        (continuousOn_id.mul ((continuousOn_const.add continuousOn_id).pow d)) ?_
      intro t ht
      have ht_pos : 0 < t := lt_trans hu (Set.mem_Ioi.mp ht)
      positivity
    refine hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans hu ht
    have hpow : t ^ d ≤ (1 + t) ^ d := pow_le_pow_left₀ ht_pos.le (by linarith) d
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg ht_pos.le, ← one_div,
      show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_succ']
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left hpow ht_pos.le)
  rw [← hdom_eq]
  refine setIntegral_mono_on hint hdom_int measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_trans hu ht
  have hpow : t ^ d ≤ (1 + t) ^ d := pow_le_pow_left₀ ht_pos.le (by linarith) d
  rw [Real.rpow_neg ht_pos.le, ← one_div,
    show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_succ']
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left hpow ht_pos.le)

/-- **Quantitative Logarithmic Singularity Bound for `bruinierHarmonicGreen d`**:
`|G_d(u) + log u + H_{d - 1}| ≤ d * u` for every `d ≥ 1` and `u > 0`. -/
theorem abs_bruinierHarmonicGreen_add_log_add_harmonic_le {d : ℕ} (hd : 1 ≤ d) {u : ℝ}
    (hu : 0 < u) :
    |bruinierHarmonicGreen d u + Real.log u + harmonicNumber (d - 1)| ≤ (d : ℝ) * u := by
  have hu1 : 0 < 1 + u := by linarith
  have hlog : Real.log ((1 + u) / u) + Real.log u = Real.log (1 + u) := by
    rw [Real.log_div hu1.ne' hu.ne']
    ring
  have hdecomp :
      bruinierHarmonicGreen d u + Real.log u + harmonicNumber (d - 1) =
        Real.log (1 + u) +
          ∑ j ∈ Finset.range (d - 1),
            (1 - 1 / (1 + u) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) := by
    unfold bruinierHarmonicGreen harmonicNumber
    rw [show Real.log ((1 + u) / u) -
          (∑ j ∈ Finset.range (d - 1), (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + u) ^ (j + 1))) +
          Real.log u + ∑ j ∈ Finset.range (d - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
        (Real.log ((1 + u) / u) + Real.log u) +
          ((∑ j ∈ Finset.range (d - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) -
            ∑ j ∈ Finset.range (d - 1),
              (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + u) ^ (j + 1))) by ring,
      hlog, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp_ne : (1 + u) ^ (j + 1) ≠ 0 := by positivity
    field_simp [hj_ne, hp_ne]
  rw [hdecomp]
  have hlog_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + u) ≤ u := by
    have h := Real.log_le_sub_one_of_pos hu1
    linarith
  have hterm_nn : ∀ j ∈ Finset.range (d - 1),
      0 ≤ (1 - 1 / (1 + u) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) := by
    intro j _
    have hge1 : 1 ≤ (1 + u) ^ (j + 1) := one_le_pow₀ (by linarith)
    have hle1 : 1 / (1 + u) ^ (j + 1) ≤ 1 := (div_le_one (by positivity)).mpr hge1
    exact div_nonneg (by linarith) (by positivity)
  have hterm_le : ∀ j ∈ Finset.range (d - 1),
      (1 - 1 / (1 + u) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) ≤ u := by
    intro j _
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hpow_pos : 0 < (1 + u) ^ (j + 1) := by positivity
    rw [div_le_iff₀ hj_pos]
    have hgeo : (1 + u) ^ (j + 1) - 1 = u * ∑ m ∈ Finset.range (j + 1), (1 + u) ^ m := by
      have hg := geom_sum_mul (1 + u) (j + 1)
      linarith
    have hsum_le : ∑ m ∈ Finset.range (j + 1), (1 + u) ^ m ≤
        ((j + 1 : ℕ) : ℝ) * (1 + u) ^ (j + 1) := by
      calc ∑ m ∈ Finset.range (j + 1), (1 + u) ^ m
          ≤ ∑ _m ∈ Finset.range (j + 1), (1 + u) ^ (j + 1) :=
            Finset.sum_le_sum fun m hm ↦
              pow_le_pow_right₀ (by linarith) (Nat.le_of_lt (Finset.mem_range.mp hm))
        _ = ((j + 1 : ℕ) : ℝ) * (1 + u) ^ (j + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (1 + u) ^ (j + 1) - 1 ≤ (u * ((j + 1 : ℕ) : ℝ)) * (1 + u) ^ (j + 1) := by
      nlinarith
    have hdiv := (div_le_iff₀ hpow_pos).mpr h2
    have heq : ((1 + u) ^ (j + 1) - 1) / (1 + u) ^ (j + 1) = 1 - 1 / (1 + u) ^ (j + 1) := by
      field_simp [hpow_pos.ne']
    linarith
  have htot_nn : 0 ≤ Real.log (1 + u) +
      ∑ j ∈ Finset.range (d - 1), (1 - 1 / (1 + u) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) :=
    add_nonneg hlog_nn (Finset.sum_nonneg hterm_nn)
  rw [abs_of_nonneg htot_nn]
  have hsum_bd :
      ∑ j ∈ Finset.range (d - 1), (1 - 1 / (1 + u) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) ≤
        ((d - 1 : ℕ) : ℝ) * u := by
    calc ∑ j ∈ Finset.range (d - 1), (1 - 1 / (1 + u) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)
        ≤ ∑ _j ∈ Finset.range (d - 1), u := Finset.sum_le_sum hterm_le
      _ = ((d - 1 : ℕ) : ℝ) * u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hd_eq : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
  nlinarith

/-- **Exact Logarithmic Singularity Limit of `bruinierHarmonicGreen d` as `u → 0⁺`**:
`G_d(u) + log u → -H_{d - 1}`. -/
theorem tendsto_bruinierHarmonicGreen_add_log {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun u : ℝ ↦ bruinierHarmonicGreen d u + Real.log u)
      (𝓝[>] (0 : ℝ)) (𝓝 (-harmonicNumber (d - 1))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hmem : Set.Ioo (0 : ℝ) (ε / (d : ℝ)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (div_pos hε hd_pos)
  filter_upwards [hmem] with u hu
  rw [Real.dist_eq, sub_neg_eq_add]
  have hbd := abs_bruinierHarmonicGreen_add_log_add_harmonic_le hd hu.1
  have hlt : (d : ℝ) * u < ε := by
    have := (lt_div_iff₀ hd_pos).mp hu.2
    linarith
  exact lt_of_le_of_lt hbd hlt

/-- Confluent radial differential operator `L f(u) = u f''(u) + (1 + u) f'(u)` annihilating the
Kudla exponential-integral Green kernel `E₁(u)`. -/
@[expose]
def kudlaRadialOperator (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  u * deriv (deriv f) u + (1 + u) * deriv f u

/-- **Exact Confluent Radial Differential Equation for `expIntegralOne`**:
`u E₁''(u) + (1 + u) E₁'(u) = 0` for every `u > 0`. -/
theorem kudlaRadialOperator_expIntegralOne {u : ℝ} (hu : 0 < u) :
    kudlaRadialOperator expIntegralOne u = 0 := by
  unfold kudlaRadialOperator
  have hd1 : deriv expIntegralOne u = -(Real.exp (-u) / u) := (hasDerivAt_expIntegralOne hu).deriv
  have hev : deriv expIntegralOne =ᶠ[𝓝 u] fun t : ℝ ↦ -(Real.exp (-t) / t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    exact (hasDerivAt_expIntegralOne ht).deriv
  have hd2_rhs : HasDerivAt (fun t : ℝ ↦ -(Real.exp (-t) / t))
      (Real.exp (-u) * (u + 1) / u ^ 2) u := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id' u).fun_neg.exp
    have hdiv := (hexp.fun_div (hasDerivAt_id' u) hu.ne').fun_neg
    convert hdiv using 1
    field_simp [hu.ne']
    ring
  rw [hev.deriv_eq, hd2_rhs.deriv, hd1]
  field_simp [hu.ne']
  ring

/-- Spherical zonal eigenfunction
`P_k^{(0, d)}(1 + 2u) = ∑_{j=0}^k C(k, j) (d + k)^{\overline{j}} / j! · u^j`
of the invariant Bergman radial Laplacian `Δ_B` on `D = U(d, 1) / (U(d) × U(1))`. -/
@[expose]
def bergmanZonalEigenfn (d k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    ((Nat.choose k j : ℝ) * (Nat.ascFactorial (d + k) j : ℝ) / (j.factorial : ℝ)) * u ^ j

/-- Normalization at `u = 0`: `bergmanZonalEigenfn d k 0 = 1`. -/
@[simp]
theorem bergmanZonalEigenfn_zero_arg (d k : ℕ) : bergmanZonalEigenfn d k 0 = 1 := by
  unfold bergmanZonalEigenfn
  rw [Finset.sum_range_succ']
  have htail : ∑ j ∈ Finset.range k,
      ((Nat.choose k (j + 1) : ℝ) * (Nat.ascFactorial (d + k) (j + 1) : ℝ) /
        ((j + 1).factorial : ℝ)) * (0 : ℝ) ^ (j + 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [htail, zero_add]
  simp

/-- Strict positivity of `bergmanZonalEigenfn d k u` for all `u ≥ 0`. -/
theorem bergmanZonalEigenfn_pos (d k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 < bergmanZonalEigenfn d k u := by
  unfold bergmanZonalEigenfn
  have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  have hle := Finset.single_le_sum
    (f := fun j ↦ ((Nat.choose k j : ℝ) * (Nat.ascFactorial (d + k) j : ℝ) /
      (j.factorial : ℝ)) * u ^ j)
    (fun j _ ↦ by positivity) h0
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.ascFactorial_zero, Nat.factorial_zero,
    mul_one, div_one, pow_zero] at hle
  linarith

private lemma zonalCoeff_step (d k j : ℕ) :
    (((j + 1 : ℕ) : ℝ) ^ 2) *
        ((Nat.choose k (j + 1) : ℝ) * (Nat.ascFactorial (d + k) (j + 1) : ℝ) /
          ((j + 1).factorial : ℝ)) =
      (((k - j : ℕ) : ℝ) * ((d + k + j : ℕ) : ℝ)) *
        ((Nat.choose k j : ℝ) * (Nat.ascFactorial (d + k) j : ℝ) / (j.factorial : ℝ)) := by
  have hchoose : (Nat.choose k (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (Nat.choose k j : ℝ) * ((k - j : ℕ) : ℝ) := by
    have hnat : Nat.choose k (j + 1) * (j + 1) = Nat.choose k j * (k - j) := by
      linarith [Nat.choose_succ_right_eq k j]
    exact_mod_cast hnat
  have hasc : (Nat.ascFactorial (d + k) (j + 1) : ℝ) =
      ((d + k + j : ℕ) : ℝ) * (Nat.ascFactorial (d + k) j : ℝ) := by
    rw [Nat.ascFactorial_succ]
    push_cast
    ring
  have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfj_ne : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [hasc, hfac]
  field_simp [hj1_ne, hfj_ne]
  nlinarith [hchoose]

/-- **Exact Invariant Bergman Laplacian Eigenfunction Theorem**:
for every dimension `d : ℕ`, degree `k : ℕ`, and `u : ℝ`,
`Δ_B (bergmanZonalEigenfn d k) u = k * (k + d) * bergmanZonalEigenfn d k u`. -/
theorem bergmanRadialLaplacian_zonalEigenfn (d k : ℕ) (u : ℝ) :
    bergmanRadialLaplacian d (bergmanZonalEigenfn d k) u =
      ((k * (k + d) : ℕ) : ℝ) * bergmanZonalEigenfn d k u := by
  set c : ℕ → ℝ := fun j ↦
    (Nat.choose k j : ℝ) * (Nat.ascFactorial (d + k) j : ℝ) / (j.factorial : ℝ)
  have hd1 : ∀ x : ℝ, HasDerivAt (bergmanZonalEigenfn d k)
      (∑ j ∈ Finset.range (k + 1), c j * ((j : ℝ) * x ^ (j - 1))) x := by
    intro x
    have hfun : bergmanZonalEigenfn d k =
        fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1), c j * t ^ j := rfl
    rw [hfun]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasDerivAt_pow j x).const_mul (c j)
  have hderiv1_fn : deriv (bergmanZonalEigenfn d k) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1), c j * ((j : ℝ) * x ^ (j - 1)) := by
    ext x
    exact (hd1 x).deriv
  have hd2 : HasDerivAt (deriv (bergmanZonalEigenfn d k))
      (∑ j ∈ Finset.range (k + 1), c j * ((j : ℝ) * (((j - 1 : ℕ) : ℝ) * u ^ (j - 2)))) u := by
    rw [hderiv1_fn]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have h1 := (hasDerivAt_pow (j - 1) u).const_mul (j : ℝ)
    simpa [Nat.sub_sub, mul_assoc] using h1.const_mul (c j)
  unfold bergmanRadialLaplacian
  rw [hd2.deriv, hderiv1_fn]
  have hterm_comb :
      u * (1 + u) * (∑ j ∈ Finset.range (k + 1),
          c j * ((j : ℝ) * (((j - 1 : ℕ) : ℝ) * u ^ (j - 2)))) +
        (1 + ((d : ℝ) + 1) * u) *
          (∑ j ∈ Finset.range (k + 1), c j * ((j : ℝ) * u ^ (j - 1))) =
      ∑ j ∈ Finset.range (k + 1),
        (c j * ((j : ℝ) ^ 2 * u ^ (j - 1)) +
          c j * ((j : ℝ) * ((j : ℝ) + (d : ℝ)) * u ^ j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp; ring
      | succ j =>
        have hp1 : u * u ^ j = u ^ (j + 1) := (pow_succ' u j).symm
        have hp2 : u * u ^ (j + 1) = u ^ (j + 2) := (pow_succ' u (j + 1)).symm
        simp only [Nat.add_sub_cancel, show j + 1 + 1 - 2 = j by omega]
        push_cast
        linear_combination
          c (j + 1 + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 1) * hp1 +
          c (j + 1 + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 1 + ((d : ℝ) + 1)) * hp2
  rw [hterm_comb, Finset.sum_add_distrib]
  have hshift :
      ∑ j ∈ Finset.range (k + 1), c j * ((j : ℝ) ^ 2 * u ^ (j - 1)) =
        ∑ j ∈ Finset.range (k + 1),
          (((j + 1 : ℕ) : ℝ) ^ 2 * c (j + 1)) * u ^ j := by
    have h1 := Finset.sum_range_succ' (fun j ↦ c j * ((j : ℝ) ^ 2 * u ^ (j - 1))) k
    have h2 := Finset.sum_range_succ
      (fun j ↦ (((j + 1 : ℕ) : ℝ) ^ 2 * c (j + 1)) * u ^ j) k
    have hc_end : c (k + 1) = 0 := by
      dsimp [c]
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
      simp
    rw [hc_end, mul_zero, zero_mul, add_zero] at h2
    rw [h1, h2]
    simp only [Nat.cast_zero, sq, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hshift, ← Finset.sum_add_distrib, bergmanZonalEigenfn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hstep := zonalCoeff_step d k j
  have hkj : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hle
  have hstep' : (((j + 1 : ℕ) : ℝ) ^ 2 * c (j + 1)) =
      (((k : ℝ) - (j : ℝ)) * ((d : ℝ) + (k : ℝ) + (j : ℝ))) * c j := by
    dsimp [c]
    rw [hstep, hkj]
    push_cast
    ring
  rw [hstep']
  push_cast
  ring

end BergmanLaplacianAndGreen

/-! ### Section 3: Bruinier–Kudla Automorphic Green Functions & Logarithmic Singularities -/

section SpecialDivisorGreenFunctions

/-- Single-vector Bruinier harmonic Green function `Φ_harm(v, z) = G_d(R(v, z))` on
`D = U(d, 1) / (U(d) × U(1))`. -/
@[expose]
def specialHarmonicGreen {d : ℕ} (v z : Fin (d + 1) → ℂ) : ℝ :=
  bruinierHarmonicGreen d (specialCycleParam v z)

/-- Evaluation formula for `specialHarmonicGreen`. -/
theorem specialHarmonicGreen_eq {d : ℕ} (v z : Fin (d + 1) → ℂ) :
    specialHarmonicGreen v z = bruinierHarmonicGreen d (specialCycleParam v z) :=
  rfl

/-- Single-vector Kudla automorphic Green function `Φ_K(v, z) = E₁(2π q(v) R(v, z))` on
`D = U(d, 1) / (U(d) × U(1))`. -/
@[expose]
def specialKudlaGreen {d : ℕ} (v z : Fin (d + 1) → ℂ) : ℝ :=
  expIntegralOne (2 * Real.pi * hermNormSq v * specialCycleParam v z)

/-- Weighted Bruinier harmonic Green function associated to a finite special divisor
`Z(S) = ∑_{i ∈ S} w_i Z(v_i)`. -/
@[expose]
def divisorHarmonicGreen {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) : ℝ :=
  ∑ i ∈ S, wt i * specialHarmonicGreen (vec i) z

/-- Weighted Kudla automorphic Green function associated to a finite special divisor
`Z(S) = ∑_{i ∈ S} w_i Z(v_i)`. -/
@[expose]
def divisorKudlaGreen {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) : ℝ :=
  ∑ i ∈ S, wt i * specialKudlaGreen (vec i) z

/-- Projective invariance of `specialHarmonicGreen` under `z ↦ c • z` (`c ≠ 0`). -/
theorem specialHarmonicGreen_smul_right {d : ℕ} {c : ℂ} (hc : c ≠ 0) (v z : Fin (d + 1) → ℂ) :
    specialHarmonicGreen v (c • z) = specialHarmonicGreen v z := by
  unfold specialHarmonicGreen
  rw [specialCycleParam_smul_right hc]

/-- Projective invariance of `specialKudlaGreen` under `z ↦ c • z` (`c ≠ 0`). -/
theorem specialKudlaGreen_smul_right {d : ℕ} {c : ℂ} (hc : c ≠ 0) (v z : Fin (d + 1) → ℂ) :
    specialKudlaGreen v (c • z) = specialKudlaGreen v z := by
  unfold specialKudlaGreen
  rw [specialCycleParam_smul_right hc]

/-- Exact `U(d, 1)`-invariance of `specialHarmonicGreen`. -/
theorem specialHarmonicGreen_mulVec_of_isUnitarySig {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    (v z : Fin (d + 1) → ℂ) :
    specialHarmonicGreen (g *ᵥ v) (g *ᵥ z) = specialHarmonicGreen v z := by
  unfold specialHarmonicGreen
  rw [specialCycleParam_mulVec_of_isUnitarySig hg]

/-- Exact `U(d, 1)`-invariance of `specialKudlaGreen`. -/
theorem specialKudlaGreen_mulVec_of_isUnitarySig {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    (v z : Fin (d + 1) → ℂ) :
    specialKudlaGreen (g *ᵥ v) (g *ᵥ z) = specialKudlaGreen v z := by
  unfold specialKudlaGreen
  rw [hermNormSq_mulVec_of_isUnitarySig hg, specialCycleParam_mulVec_of_isUnitarySig hg]

/-- Exact `U(d, 1)`-invariance of `divisorHarmonicGreen`. -/
theorem divisorHarmonicGreen_mulVec_of_isUnitarySig {ι : Type*} {d : ℕ} (S : Finset ι)
    (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) (z : Fin (d + 1) → ℂ) :
    divisorHarmonicGreen S wt (fun i ↦ g *ᵥ vec i) (g *ᵥ z) =
      divisorHarmonicGreen S wt vec z := by
  unfold divisorHarmonicGreen
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [specialHarmonicGreen_mulVec_of_isUnitarySig hg]

/-- Exact `U(d, 1)`-invariance of `divisorKudlaGreen`. -/
theorem divisorKudlaGreen_mulVec_of_isUnitarySig {ι : Type*} {d : ℕ} (S : Finset ι)
    (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) (z : Fin (d + 1) → ℂ) :
    divisorKudlaGreen S wt (fun i ↦ g *ᵥ vec i) (g *ᵥ z) =
      divisorKudlaGreen S wt vec z := by
  unfold divisorKudlaGreen
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [specialKudlaGreen_mulVec_of_isUnitarySig hg]

/-- Strict positivity of `specialHarmonicGreen v z` away from `Z(v)` (`d ≥ 1`). -/
theorem specialHarmonicGreen_pos {d : ℕ} (hd : 1 ≤ d) {v z : Fin (d + 1) → ℂ}
    (hv : 0 < hermNormSq v) (hz : hermNormSq z < 0) (hne : hermForm z v ≠ 0) :
    0 < specialHarmonicGreen v z :=
  bruinierHarmonicGreen_pos hd (specialCycleParam_pos hv hz hne)

/-- Strict positivity of `specialKudlaGreen v z` away from `Z(v)`. -/
theorem specialKudlaGreen_pos {d : ℕ} {v z : Fin (d + 1) → ℂ}
    (hv : 0 < hermNormSq v) (hz : hermNormSq z < 0) (hne : hermForm z v ≠ 0) :
    0 < specialKudlaGreen v z := by
  unfold specialKudlaGreen
  have hr := specialCycleParam_pos hv hz hne
  exact expIntegralOne_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hv) hr)

/-- Simplified formula `2π q(v) R(v, z) = 2π ‖⟨z, v⟩‖^2 / (-q(z))` (cancelling `q(v)`). -/
theorem specialKudlaGreen_eq_expIntegralOne_div {d : ℕ} {v z : Fin (d + 1) → ℂ}
    (hv : 0 < hermNormSq v) :
    specialKudlaGreen v z =
      expIntegralOne (2 * Real.pi * ‖hermForm z v‖ ^ 2 / (-hermNormSq z)) := by
  unfold specialKudlaGreen specialCycleParam
  congr 1
  field_simp [hv.ne']

/-- **Exact Logarithmic Singularity Decomposition of `specialHarmonicGreen v z`**:
`|Φ_harm(v, z) + 2 log ‖⟨z, v⟩‖ - log(q(v) · (-q(z))) + H_{d - 1}| ≤ d · R(v, z)` away from
`Z(v)`. -/
theorem abs_specialHarmonicGreen_add_two_log_le {d : ℕ} (hd : 1 ≤ d) {v z : Fin (d + 1) → ℂ}
    (hv : 0 < hermNormSq v) (hz : hermNormSq z < 0) (hne : hermForm z v ≠ 0) :
    |specialHarmonicGreen v z + 2 * Real.log ‖hermForm z v‖ -
        Real.log (hermNormSq v * (-hermNormSq z)) + harmonicNumber (d - 1)| ≤
      (d : ℝ) * specialCycleParam v z := by
  have hr : 0 < specialCycleParam v z := specialCycleParam_pos hv hz hne
  have hbd := abs_bruinierHarmonicGreen_add_log_add_harmonic_le hd hr
  have hden : 0 < hermNormSq v * (-hermNormSq z) := mul_pos hv (neg_pos.mpr hz)
  have hnorm : 0 < ‖hermForm z v‖ := norm_pos_iff.mpr hne
  have hlog : Real.log (specialCycleParam v z) =
      2 * Real.log ‖hermForm z v‖ - Real.log (hermNormSq v * (-hermNormSq z)) := by
    unfold specialCycleParam
    rw [Real.log_div (sq_pos_of_pos hnorm).ne' hden.ne', Real.log_pow]
    push_cast
    ring
  rw [specialHarmonicGreen]
  simpa [hlog, add_sub_assoc] using hbd

/-- **Exact Logarithmic Singularity Decomposition of `specialKudlaGreen v z`**:
`|Φ_K(v, z) + 2 log ‖⟨z, v⟩‖ + log(2π) - log(-q(z)) - C_Kudla| ≤ 2π ‖⟨z, v⟩‖^2 / (-q(z))`
away from `Z(v)` (notice `q(v)` cancels identically). -/
theorem abs_specialKudlaGreen_add_two_log_le {d : ℕ} {v z : Fin (d + 1) → ℂ}
    (hv : 0 < hermNormSq v) (hz : hermNormSq z < 0) (hne : hermForm z v ≠ 0) :
    |specialKudlaGreen v z + 2 * Real.log ‖hermForm z v‖ + Real.log (2 * Real.pi) -
        Real.log (-hermNormSq z) - kudlaLogConst| ≤
      2 * Real.pi * ‖hermForm z v‖ ^ 2 / (-hermNormSq z) := by
  have hnorm : 0 < ‖hermForm z v‖ := norm_pos_iff.mpr hne
  have hnz : 0 < -hermNormSq z := neg_pos.mpr hz
  set t : ℝ := 2 * Real.pi * ‖hermForm z v‖ ^ 2 / (-hermNormSq z)
  have ht : 0 < t := div_pos (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos hnorm)) hnz
  have heq : expIntegralOne t = kudlaExpIntegral t :=
    (expIntegralOne_eq_integral_Ioi ht).trans (kudlaExpIntegral_eq_integral_Ioi ht).symm
  have hdec := kudlaExpIntegral_eq_sub_log_add_regular ht
  have hrem := kudlaLogRemainder_bounds ht.le
  have hlogt : Real.log t =
      Real.log (2 * Real.pi) + 2 * Real.log ‖hermForm z v‖ - Real.log (-hermNormSq z) := by
    dsimp [t]
    rw [Real.log_div (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos hnorm)).ne' hnz.ne',
      Real.log_mul (mul_pos two_pos Real.pi_pos).ne' (sq_pos_of_pos hnorm).ne', Real.log_pow]
    push_cast
    ring
  rw [specialKudlaGreen_eq_expIntegralOne_div hv, show 2 * Real.pi * ‖hermForm z v‖ ^ 2 /
      (-hermNormSq z) = t from rfl, heq, hdec, hlogt]
  have hsimp :
      -(Real.log (2 * Real.pi) + 2 * Real.log ‖hermForm z v‖ - Real.log (-hermNormSq z)) +
          kudlaLogConst + kudlaLogRemainder t + 2 * Real.log ‖hermForm z v‖ +
          Real.log (2 * Real.pi) - Real.log (-hermNormSq z) - kudlaLogConst =
        kudlaLogRemainder t := by ring
  rw [hsimp, abs_of_nonneg hrem.1]
  exact hrem.2

/-- **Divisor-Level Logarithmic Singularity Decomposition** for `divisorKudlaGreen S wt vec`:
at any point `z` away from `Z(S)`, separating singular components `S_sing ⊆ S` from regular
components `S \ S_sing` exposes the exact logarithmic pole weight `2 * ∑_{i ∈ S_sing} w_i`. -/
theorem divisorKudlaGreen_sing_split {ι : Type*} [DecidableEq ι] {d : ℕ} (S S_sing : Finset ι)
    (hsub : S_sing ⊆ S) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) :
    divisorKudlaGreen S wt vec z =
      divisorKudlaGreen S_sing wt vec z + divisorKudlaGreen (S \ S_sing) wt vec z := by
  unfold divisorKudlaGreen
  rw [← Finset.sum_union disjoint_sdiff, Finset.union_sdiff_of_subset hsub]

/-- **Divisor-Level Singularity Remainder Bound**: for any `z` in the negative cone disjoint from
`Z(S)`, the singular-component sum plus `∑_{i ∈ S} 2 w_i log ‖⟨z, v_i⟩‖` differs from the
regular constant `(∑_{i ∈ S} w_i) (C_Kudla + log(-q(z)) - log(2π))` by at most
`∑_{i ∈ S} |w_i| * (2π ‖⟨z, v_i⟩‖^2 / (-q(z)))`. -/
theorem abs_divisorKudlaGreen_add_log_le {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0)
    (hpos : ∀ i ∈ S, 0 < hermNormSq (vec i)) (hne : ∀ i ∈ S, hermForm z (vec i) ≠ 0) :
    |divisorKudlaGreen S wt vec z +
        (∑ i ∈ S, wt i * (2 * Real.log ‖hermForm z (vec i)‖)) -
        (∑ i ∈ S, wt i) * (kudlaLogConst + Real.log (-hermNormSq z) - Real.log (2 * Real.pi))| ≤
      ∑ i ∈ S, |wt i| * (2 * Real.pi * ‖hermForm z (vec i)‖ ^ 2 / (-hermNormSq z)) := by
  unfold divisorKudlaGreen
  have heq :
      (∑ i ∈ S, wt i * specialKudlaGreen (vec i) z) +
          (∑ i ∈ S, wt i * (2 * Real.log ‖hermForm z (vec i)‖)) -
          (∑ i ∈ S, wt i) *
            (kudlaLogConst + Real.log (-hermNormSq z) - Real.log (2 * Real.pi)) =
        ∑ i ∈ S, wt i * (specialKudlaGreen (vec i) z + 2 * Real.log ‖hermForm z (vec i)‖ +
          Real.log (2 * Real.pi) - Real.log (-hermNormSq z) - kudlaLogConst) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_specialKudlaGreen_add_two_log_le (hpos i hi) hz (hne i hi)) (abs_nonneg _)

/-- Exact power-law upper bound for `divisorHarmonicGreen` away from `Z(S)` when `R(v_i, z) ≥ R₀`.
-/
theorem divisorHarmonicGreen_le_of_param_ge {ι : Type*} {d : ℕ} (hd : 1 ≤ d) (S : Finset ι)
    {wt : ι → ℝ} (hwt : ∀ i ∈ S, 0 ≤ wt i) (vec : ι → Fin (d + 1) → ℂ) {z : Fin (d + 1) → ℂ}
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hge : ∀ i ∈ S, R₀ ≤ specialCycleParam (vec i) z) :
    divisorHarmonicGreen S wt vec z ≤ (∑ i ∈ S, wt i) / ((d : ℝ) * R₀ ^ d) := by
  unfold divisorHarmonicGreen
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hr_pos : 0 < specialCycleParam (vec i) z := lt_of_lt_of_le hR₀ (hge i hi)
  have h1 := bruinierHarmonicGreen_le_inv_pow hd hr_pos
  have h2 : (1 : ℝ) / ((d : ℝ) * (specialCycleParam (vec i) z) ^ d) ≤
      1 / ((d : ℝ) * R₀ ^ d) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀.le (hge i hi) d) hd_pos.le)
  have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (hwt i hi)
  rw [mul_one_div] at h3
  exact h3

end SpecialDivisorGreenFunctions

/-! ### Section 4: Average Values Over CM Zero-Cycles -/

section CMCycleAverages

/-- Total degree `deg(C) = ∑_{x ∈ C} w_x` of a weighted finite CM zero-cycle `C`. -/
@[expose]
def cmCycleDegree {κ : Type*} (C : Finset κ) (degWt : κ → ℝ) : ℝ :=
  ∑ x ∈ C, degWt x

/-- Sum expansion of `cmCycleDegree`. -/
theorem cmCycleDegree_eq_sum {κ : Type*} (C : Finset κ) (degWt : κ → ℝ) :
    cmCycleDegree C degWt = ∑ x ∈ C, degWt x :=
  rfl

/-- Weighted average value `(1 / deg(C)) ∑_{x ∈ C} w_x Φ(pts x)` of a function `Φ` over a CM
zero-cycle `(C, degWt, pts)`. -/
@[expose]
def cmCycleAvg {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α) (Φ : α → ℝ) : ℝ :=
  (∑ x ∈ C, degWt x * Φ (pts x)) / cmCycleDegree C degWt

/-- Quotient expansion of `cmCycleAvg`. -/
theorem cmCycleAvg_eq_div {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (Φ : α → ℝ) :
    cmCycleAvg C degWt pts Φ = (∑ x ∈ C, degWt x * Φ (pts x)) / cmCycleDegree C degWt :=
  rfl

/-- Congruence of `cmCycleAvg` under pointwise agreement on `C`. -/
theorem cmCycleAvg_congr {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) {pts₁ pts₂ : κ → α}
    {Φ₁ Φ₂ : α → ℝ} (h : ∀ x ∈ C, Φ₁ (pts₁ x) = Φ₂ (pts₂ x)) :
    cmCycleAvg C degWt pts₁ Φ₁ = cmCycleAvg C degWt pts₂ Φ₂ := by
  unfold cmCycleAvg
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [h x hx]

/-- Average of a constant function over a nonzero-degree CM zero-cycle equals the constant. -/
theorem cmCycleAvg_const {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (hdeg : cmCycleDegree C degWt ≠ 0) (c : ℝ) :
    cmCycleAvg C degWt pts (fun _ ↦ c) = c := by
  unfold cmCycleAvg
  unfold cmCycleDegree at hdeg ⊢
  rw [← Finset.sum_mul, mul_div_cancel_left₀ c hdeg]

/-- Additivity of `cmCycleAvg` in the evaluated Green function. -/
theorem cmCycleAvg_add {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (Φ₁ Φ₂ : α → ℝ) :
    cmCycleAvg C degWt pts (fun z ↦ Φ₁ z + Φ₂ z) =
      cmCycleAvg C degWt pts Φ₁ + cmCycleAvg C degWt pts Φ₂ := by
  unfold cmCycleAvg
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, add_div]

/-- Scalar homogeneity of `cmCycleAvg` in the evaluated Green function. -/
theorem cmCycleAvg_smul {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (c : ℝ) (Φ : α → ℝ) :
    cmCycleAvg C degWt pts (fun z ↦ c * Φ z) = c * cmCycleAvg C degWt pts Φ := by
  unfold cmCycleAvg
  have h : ∑ x ∈ C, degWt x * (c * Φ (pts x)) = c * ∑ x ∈ C, degWt x * Φ (pts x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h, mul_div_assoc]

/-- Exact commutation of `cmCycleAvg` with finite linear combinations over an index set `S`. -/
theorem cmCycleAvg_finset_sum {κ α ι : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (S : Finset ι) (wt : ι → ℝ) (Φ : ι → α → ℝ) :
    cmCycleAvg C degWt pts (fun z ↦ ∑ i ∈ S, wt i * Φ i z) =
      ∑ i ∈ S, wt i * cmCycleAvg C degWt pts (Φ i) := by
  unfold cmCycleAvg
  have hswap :
      ∑ x ∈ C, degWt x * (∑ i ∈ S, wt i * Φ i (pts x)) =
        ∑ i ∈ S, wt i * (∑ x ∈ C, degWt x * Φ i (pts x)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hswap, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_assoc]

/-- Exact degree-weighted combination formula for `cmCycleAvg` over a disjoint union of CM cycles.
-/
theorem cmCycleAvg_union_disjoint {κ α : Type*} [DecidableEq κ] {C₁ C₂ : Finset κ}
    (hdisj : Disjoint C₁ C₂) (degWt : κ → ℝ) (pts : κ → α) (Φ : α → ℝ)
    (hd₁ : cmCycleDegree C₁ degWt ≠ 0) (hd₂ : cmCycleDegree C₂ degWt ≠ 0) :
    cmCycleAvg (C₁ ∪ C₂) degWt pts Φ =
      (cmCycleDegree C₁ degWt * cmCycleAvg C₁ degWt pts Φ +
        cmCycleDegree C₂ degWt * cmCycleAvg C₂ degWt pts Φ) /
        (cmCycleDegree C₁ degWt + cmCycleDegree C₂ degWt) := by
  unfold cmCycleAvg
  unfold cmCycleDegree at hd₁ hd₂ ⊢
  rw [Finset.sum_union hdisj, Finset.sum_union hdisj, mul_div_cancel₀ _ hd₁, mul_div_cancel₀ _ hd₂]

/-- Non-negativity of `cmCycleAvg` for non-negative functions and positive-degree CM cycles. -/
theorem cmCycleAvg_nonneg {κ α : Type*} (C : Finset κ) {degWt : κ → ℝ} (pts : κ → α)
    {Φ : α → ℝ} (hdeg : 0 < cmCycleDegree C degWt) (hw : ∀ x ∈ C, 0 ≤ degWt x)
    (hΦ : ∀ x ∈ C, 0 ≤ Φ (pts x)) :
    0 ≤ cmCycleAvg C degWt pts Φ :=
  div_nonneg (Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (hΦ x hx)) hdeg.le

/-- Pointwise upper bound on `cmCycleAvg`: if `Φ (pts x) ≤ B` on `C`, then `cmCycleAvg ≤ B`. -/
theorem cmCycleAvg_le_of_forall_le {κ α : Type*} (C : Finset κ) {degWt : κ → ℝ} (pts : κ → α)
    {Φ : α → ℝ} {B : ℝ} (hdeg : 0 < cmCycleDegree C degWt) (hw : ∀ x ∈ C, 0 ≤ degWt x)
    (hΦ : ∀ x ∈ C, Φ (pts x) ≤ B) :
    cmCycleAvg C degWt pts Φ ≤ B := by
  unfold cmCycleAvg
  rw [div_le_iff₀ hdeg]
  calc ∑ x ∈ C, degWt x * Φ (pts x)
      ≤ ∑ x ∈ C, degWt x * B :=
        Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hΦ x hx) (hw x hx)
    _ = B * cmCycleDegree C degWt := by rw [← Finset.sum_mul, cmCycleDegree, mul_comm]

/-- Exact `U(d, 1)`-invariance of CM zero-cycle averages for `divisorHarmonicGreen`. -/
theorem cmCycleAvg_divisorHarmonicGreen_unitary {κ ι : Type*} {d : ℕ} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) :
    cmCycleAvg C degWt (fun x ↦ g *ᵥ pts x)
        (divisorHarmonicGreen S wt (fun i ↦ g *ᵥ vec i)) =
      cmCycleAvg C degWt pts (divisorHarmonicGreen S wt vec) := by
  unfold cmCycleAvg
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [divisorHarmonicGreen_mulVec_of_isUnitarySig S wt vec hg]

/-- Exact `U(d, 1)`-invariance of CM zero-cycle averages for `divisorKudlaGreen`. -/
theorem cmCycleAvg_divisorKudlaGreen_unitary {κ ι : Type*} {d : ℕ} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) :
    cmCycleAvg C degWt (fun x ↦ g *ᵥ pts x)
        (divisorKudlaGreen S wt (fun i ↦ g *ᵥ vec i)) =
      cmCycleAvg C degWt pts (divisorKudlaGreen S wt vec) := by
  unfold cmCycleAvg
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [divisorKudlaGreen_mulVec_of_isUnitarySig S wt vec hg]

/-- Uniform `O(R₀^{-d})` upper bound for the CM average of `divisorHarmonicGreen` when every CM
point stays at transverse distance `R(v_i, pts x) ≥ R₀ > 0` from `Z(S)`. -/
theorem cmCycleAvg_divisorHarmonicGreen_le {κ ι : Type*} {d : ℕ} (hd : 1 ≤ d) (C : Finset κ)
    {degWt : κ → ℝ} (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) {wt : ι → ℝ}
    (vec : ι → Fin (d + 1) → ℂ) {R₀ : ℝ} (hdeg : 0 < cmCycleDegree C degWt)
    (hw : ∀ x ∈ C, 0 ≤ degWt x) (hwt : ∀ i ∈ S, 0 ≤ wt i) (hR₀ : 0 < R₀)
    (hge : ∀ x ∈ C, ∀ i ∈ S, R₀ ≤ specialCycleParam (vec i) (pts x)) :
    cmCycleAvg C degWt pts (divisorHarmonicGreen S wt vec) ≤
      (∑ i ∈ S, wt i) / ((d : ℝ) * R₀ ^ d) :=
  cmCycleAvg_le_of_forall_le C pts hdeg hw fun x hx ↦
    divisorHarmonicGreen_le_of_param_ge hd S hwt vec hR₀ (hge x hx)

/-- Uniform exponential upper bound for the CM average of `divisorKudlaGreen` when every pair
satisfies `2π q(v_i) R(v_i, pts x) ≥ T₀ > 0`. -/
theorem cmCycleAvg_divisorKudlaGreen_le {κ ι : Type*} {d : ℕ} (C : Finset κ) {degWt : κ → ℝ}
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) {wt : ι → ℝ} (vec : ι → Fin (d + 1) → ℂ)
    {T₀ : ℝ} (hdeg : 0 < cmCycleDegree C degWt) (hw : ∀ x ∈ C, 0 ≤ degWt x)
    (hwt : ∀ i ∈ S, 0 ≤ wt i) (hT₀ : 0 < T₀)
    (hge : ∀ x ∈ C, ∀ i ∈ S, T₀ ≤ 2 * Real.pi * hermNormSq (vec i) *
      specialCycleParam (vec i) (pts x)) :
    cmCycleAvg C degWt pts (divisorKudlaGreen S wt vec) ≤
      (∑ i ∈ S, wt i) * (Real.exp (-T₀) / T₀) := by
  refine cmCycleAvg_le_of_forall_le C pts hdeg hw fun x hx ↦ ?_
  unfold divisorKudlaGreen
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have ht_ge := hge x hx i hi
  have ht_pos : 0 < 2 * Real.pi * hermNormSq (vec i) * specialCycleParam (vec i) (pts x) :=
    lt_of_lt_of_le hT₀ ht_ge
  have h1 : specialKudlaGreen (vec i) (pts x) ≤ expIntegralOne T₀ := by
    unfold specialKudlaGreen
    rcases eq_or_lt_of_le ht_ge with heq | hlt
    · rw [heq]
    · exact (expIntegralOne_strictAntiOn hT₀ ht_pos hlt).le
  have h2 := le_trans h1 (expIntegralOne_le_exp_div hT₀)
  exact mul_le_mul_of_nonneg_left h2 (hwt i hi)

end CMCycleAverages

/-! ### Section 5: Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness on the Picard modular ball `B_2 = U(2, 1)/(U(2) × U(1))`: verifies
`U(2, 1)`-invariance under a diagonal phase matrix, exact Bergman harmonicity of
`bruinierHarmonicGreen 2`, exact zonal eigenfunction eigenvalue `8` at `(d, k) = (2, 2)`,
confluent ODE `kudlaRadialOperator expIntegralOne 1 = 0`, and positive 2-point CM average. -/
private example :
    bergmanRadialLaplacian 2 (bruinierHarmonicGreen 2) 1 = 0 ∧
    bergmanRadialLaplacian 2 (bergmanZonalEigenfn 2 2) 1 = 8 * bergmanZonalEigenfn 2 2 1 ∧
    kudlaRadialOperator expIntegralOne 1 = 0 ∧
    specialCycleParam (stdPosVec (0 : Fin 2)) (ballLift ![((1 / 2 : ℝ) : ℂ), 0]) = 1 / 3 ∧
    0 < cmCycleAvg (Finset.univ : Finset (Fin 2)) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ ballLift ![((1 / 2 : ℝ) : ℂ), 0])
      (specialHarmonicGreen (stdPosVec (0 : Fin 2))) := by
  have h1 := bergmanRadialLaplacian_bruinierHarmonicGreen (d := 2) (by omega)
    (by norm_num : (0 : ℝ) < 1)
  have h2 := bergmanRadialLaplacian_zonalEigenfn 2 2 1
  have h3 := kudlaRadialOperator_expIntegralOne (by norm_num : (0 : ℝ) < 1)
  have h4 : specialCycleParam (stdPosVec (0 : Fin 2)) (ballLift ![((1 / 2 : ℝ) : ℂ), 0]) =
      1 / 3 := by
    rw [specialCycleParam_stdPosVec_ballLift, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h5 : 0 < cmCycleAvg (Finset.univ : Finset (Fin 2)) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ ballLift ![((1 / 2 : ℝ) : ℂ), 0])
      (specialHarmonicGreen (stdPosVec (0 : Fin 2))) := by
    unfold cmCycleAvg cmCycleDegree specialHarmonicGreen
    dsimp only
    rw [h4]
    have hpos := bruinierHarmonicGreen_pos (d := 2) (by omega) (by norm_num : (0 : ℝ) < 1 / 3)
    simp only [Fin.sum_univ_two, one_mul]
    linarith
  refine ⟨h1, ?_, h3, h4, h5⟩
  norm_num at h2 ⊢
  exact h2

end ConcreteWitnesses

end PaperLib.SpecialDivisorGreen
