/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaMillsonTheta
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ThetaGeneratingSeries

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Siegel–Weil and Kudla–Millson Theta Series on the Complex Unit Ball `B_d`

This module develops concrete positive-dimensional `U(d, 1)` Siegel–Weil and Kudla–Millson theta
series attached to indefinite Hermitian lattices of signature `(d, 1)` evaluated on the open
complex unit ball `B_d = {z ∈ ℂ^d | ∑_{i < d} ‖z_i‖² < 1}`, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Complex Unit Ball `B_d`, Sharp Majorant Coercivity, and `U(d, 1)` Action (`IsInUnitBall`,
   `ballMajorant`, `ballAction`, `ballAutomorphyFactor`)**: proves the sharp spectral sandwich
   `((1 - r) / (1 + r)) euclidNormSq x ≤ ballMajorant z x ≤ ((1 + r) / (1 - r)) euclidNormSq x`
   on compact concentric subballs `ballSqNorm z ≤ r²`, Bergman boundary-gap transformation, cocycle
   multiplicativity, and `U(d, 1)`-invariance of `ballMajorant`.
2. **Siegel–Weil and Kudla–Millson Theta Kernels on `ℍ × B_d` (`ballThetaTerm`,
   `ballKmThetaTerm`)**: proves holomorphic × non-holomorphic factorization, pure holomorphicity
   along analytic special divisors `Z(x)`, `U(d, 1)`-invariance, unipotent translation covariance,
   and exact origin identification with `ThetaGeneratingSeries.siegelKudlaGaussian`.
3. **Full Infinite Lattice Theta Series, Uniform Compact Convergence, Continuity, and Fourier
   Expansion (`stdHermLattice`, `ballThetaSeries`, `ballKmThetaSeries`, `ballThetaFourierCoeff`)**:
   proves multi-dimensional lattice Gaussian summability, uniform Weierstrass majorants and
   absolute convergence on compact subsets of `ℍ × B_d`, continuity on `B_d`, unipotent
   periodicity, lattice-automorphism invariance, exact horizontal Fourier mode extraction into
   special-cycle norm shells, and `y → ∞` convergence to special-divisor multiplicities.

## References

* S. S. Kudla and J. J. Millson, *The theta correspondence and harmonic forms. I*, Math. Ann.
  **274** (1986), no. 3, 353–378, doi:10.1007/bf01457221.
* S. S. Kudla and J. J. Millson, *Intersection numbers of cycles on locally symmetric spaces and
  Fourier coefficients of holomorphic modular forms in several complex variables*, Publ. Math.
  IHÉS **71** (1990), 121–172, doi:10.1007/bf02699880.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. **111** (1964), 143–211,
  doi:10.1007/bf02391012.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646, doi:10.2307/2952456.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1126.

## Tags

Siegel-Weil theta series, Kudla-Millson theta series, complex unit ball, indefinite Hermitian
lattice, majorant coercivity, fractional-linear action, Fourier expansion, special cycle
-/

public noncomputable section

open Complex Filter Finset Matrix MeasureTheory Set Topology UpperHalfPlane
open PaperLib.KudlaMillsonTheta
open PaperLib.SpecialDivisorGreen
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ThetaGeneratingSeries
open NumberTheory.Automorphic.IndefiniteHermitianTheta
open scoped BigOperators ComplexConjugate Matrix Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallTheta

private lemma sigQuad_eq_hermNormSq {d : ℕ} (x : Fin (d + 1) → ℂ) :
    sigQuad x = hermNormSq x :=
  rfl

private lemma sigInner_eq_hermForm {d : ℕ} (x y : Fin (d + 1) → ℂ) :
    sigInner x y = hermForm x y :=
  rfl

private lemma isSigUnitary_iff_isUnitarySig {d : ℕ}
    (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    IsSigUnitary d g ↔ IsUnitarySig d g :=
  Iff.rfl

private lemma sigQuad_eq_sum_sub {d : ℕ} (x : Fin (d + 1) → ℂ) :
    sigQuad x = (∑ i : Fin d, ‖x i.castSucc‖ ^ 2) - ‖x (Fin.last d)‖ ^ 2 :=
  rfl

private lemma euclidNormSq_eq_sum_add {d : ℕ} (x : Fin (d + 1) → ℂ) :
    euclidNormSq x = (∑ i : Fin d, ‖x i.castSucc‖ ^ 2) + ‖x (Fin.last d)‖ ^ 2 := by
  change ∑ i : Fin (d + 1), ‖x i‖ ^ 2 = _
  rw [Fin.sum_univ_castSucc]

private lemma sigInner_ballLift_eq {d : ℕ} (z : Fin d → ℂ) (x : Fin (d + 1) → ℂ) :
    sigInner (ballLift z) x =
      (∑ i : Fin d, conj (z i) * x i.castSucc) - x (Fin.last d) := by
  change (∑ i : Fin d, conj (ballLift z i.castSucc) * x i.castSucc) -
    conj (ballLift z (Fin.last d)) * x (Fin.last d) = _
  have hcast : ∀ i : Fin d, ballLift z i.castSucc = z i := fun i ↦
    Fin.snoc_castSucc (α := fun _ ↦ ℂ) (1 : ℂ) z i
  have hlast : ballLift z (Fin.last d) = 1 :=
    Fin.snoc_last (α := fun _ ↦ ℂ) (1 : ℂ) z
  simp only [hcast, hlast, map_one, one_mul]

private lemma ballLift_zero_eq_baseNegVec (d : ℕ) :
    ballLift (0 : Fin d → ℂ) = baseNegVec d := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hlast : ballLift (0 : Fin d → ℂ) (Fin.last d) = 1 :=
      Fin.snoc_last (α := fun _ ↦ ℂ) (1 : ℂ) (0 : Fin d → ℂ)
    rw [hlast]
    change (1 : ℂ) = (Pi.single (Fin.last d) (1 : ℂ) : Fin (d + 1) → ℂ) (Fin.last d)
    simp
  · have hcast : ballLift (0 : Fin d → ℂ) j.castSucc = (0 : Fin d → ℂ) j :=
      Fin.snoc_castSucc (α := fun _ ↦ ℂ) (1 : ℂ) (0 : Fin d → ℂ) j
    rw [hcast]
    change (0 : ℂ) = (Pi.single (Fin.last d) (1 : ℂ) : Fin (d + 1) → ℂ) j.castSucc
    simp [Fin.castSucc_ne_last]

/-! ### Section 1: Complex Unit Ball `B_d`, Sharp Majorant Coercivity & `U(d, 1)` Action -/

section UnitBallAndMajorant

/-- Membership predicate for the open complex unit ball `B_d = {z ∈ ℂ^d | ∑ ‖z_i‖² < 1}`. -/
@[expose]
def IsInUnitBall {d : ℕ} (z : Fin d → ℂ) : Prop :=
  ballSqNorm z < 1

/-- Defining characterization of `IsInUnitBall`. -/
theorem isInUnitBall_iff {d : ℕ} (z : Fin d → ℂ) :
    IsInUnitBall z ↔ ballSqNorm z < 1 :=
  Iff.rfl

/-- Equivalence between `IsInUnitBall z` and positivity of `ballBoundaryGap z`. -/
theorem isInUnitBall_iff_ballBoundaryGap_pos {d : ℕ} (z : Fin d → ℂ) :
    IsInUnitBall z ↔ 0 < ballBoundaryGap z := by
  rw [isInUnitBall_iff, ballBoundaryGap_def]
  constructor <;> intro h <;> linarith

/-- Equivalence between `IsInUnitBall z` and negative-cone membership `sigQuad (ballLift z) < 0`.
-/
theorem isInUnitBall_iff_sigQuad_ballLift_neg {d : ℕ} (z : Fin d → ℂ) :
    IsInUnitBall z ↔ sigQuad (ballLift z) < 0 := by
  rw [isInUnitBall_iff_ballBoundaryGap_pos, ballBoundaryGap_pos_iff, sigQuad_eq_hermNormSq]

/-- The origin `0 ∈ ℂ^d` lies in the open complex unit ball `B_d`. -/
theorem isInUnitBall_zero (d : ℕ) : IsInUnitBall (0 : Fin d → ℂ) := by
  rw [isInUnitBall_iff, ballSqNorm_zero]
  norm_num

/-- Every point in a concentric closed subball `ballSqNorm z ≤ r²` with `0 ≤ r < 1` lies in `B_d`.
-/
theorem isInUnitBall_of_ballSqNorm_le {d : ℕ} {z : Fin d → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hz : ballSqNorm z ≤ r ^ 2) :
    IsInUnitBall z := by
  rw [isInUnitBall_iff]
  have hr2 : r ^ 2 < 1 := by nlinarith
  linarith

/-- Signature-`(d, 1)` positive-definite majorant evaluated on the complex unit ball `B_d`:
`ballMajorant z x = sigMajorant (ballLift z) x`. -/
@[expose]
def ballMajorant {d : ℕ} (z : Fin d → ℂ) (x : Fin (d + 1) → ℂ) : ℝ :=
  sigMajorant (ballLift z) x

/-- Defining formula for `ballMajorant`. -/
theorem ballMajorant_def {d : ℕ} (z : Fin d → ℂ) (x : Fin (d + 1) → ℂ) :
    ballMajorant z x = sigMajorant (ballLift z) x :=
  rfl

/-- Explicit ball-coordinate formula
`ballMajorant z x = sigQuad x + 2 * (‖sigInner (ballLift z) x‖² / ballBoundaryGap z)` for
`z ∈ B_d`. -/
theorem ballMajorant_eq {d : ℕ} {z : Fin d → ℂ} (hz : IsInUnitBall z) (x : Fin (d + 1) → ℂ) :
    ballMajorant z x =
      sigQuad x + 2 * (‖sigInner (ballLift z) x‖ ^ 2 / ballBoundaryGap z) := by
  have hneg : sigQuad (ballLift z) < 0 := (isInUnitBall_iff_sigQuad_ballLift_neg z).mp hz
  rw [ballMajorant_def, sigMajorant_eq hneg.ne, sigQuad_eq_hermNormSq (ballLift z),
    neg_hermNormSq_ballLift_eq_boundaryGap]

/-- At the origin `z = 0 ∈ B_d`, `ballMajorant` equals the Euclidean squared norm `euclidNormSq`.
-/
@[simp]
theorem ballMajorant_zero_ball {d : ℕ} (x : Fin (d + 1) → ℂ) :
    ballMajorant (0 : Fin d → ℂ) x = euclidNormSq x := by
  rw [ballMajorant_def, ballLift_zero_eq_baseNegVec, sigMajorant_baseNegVec]

/-- Zero-vector evaluation `ballMajorant z 0 = 0`. -/
@[simp]
theorem ballMajorant_zero_vec {d : ℕ} {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    ballMajorant z 0 = 0 :=
  (sigMajorant_eq_zero_iff ((isInUnitBall_iff_sigQuad_ballLift_neg z).mp hz) 0).mpr rfl

/-- Non-negativity of `ballMajorant z x` for all `z ∈ B_d`. -/
theorem ballMajorant_nonneg {d : ℕ} {z : Fin d → ℂ} (hz : IsInUnitBall z)
    (x : Fin (d + 1) → ℂ) : 0 ≤ ballMajorant z x :=
  sigMajorant_nonneg ((isInUnitBall_iff_sigQuad_ballLift_neg z).mp hz) x

/-- Strict positive-definiteness `ballMajorant z x = 0 ↔ x = 0` for all `z ∈ B_d`. -/
theorem ballMajorant_eq_zero_iff {d : ℕ} {z : Fin d → ℂ} (hz : IsInUnitBall z)
    (x : Fin (d + 1) → ℂ) : ballMajorant z x = 0 ↔ x = 0 :=
  sigMajorant_eq_zero_iff ((isInUnitBall_iff_sigQuad_ballLift_neg z).mp hz) x

/-- Domination of the indefinite quadratic form: `|sigQuad x| ≤ ballMajorant z x`. -/
theorem abs_sigQuad_le_ballMajorant {d : ℕ} {z : Fin d → ℂ} (hz : IsInUnitBall z)
    (x : Fin (d + 1) → ℂ) : |sigQuad x| ≤ ballMajorant z x :=
  abs_sigQuad_le_sigMajorant ((isInUnitBall_iff_sigQuad_ballLift_neg z).mp hz) x

/-- Quadratic scaling `ballMajorant z (c • x) = ‖c‖² * ballMajorant z x`. -/
theorem ballMajorant_smul_vec {d : ℕ} (c : ℂ) (z : Fin d → ℂ) (x : Fin (d + 1) → ℂ) :
    ballMajorant z (c • x) = ‖c‖ ^ 2 * ballMajorant z x :=
  sigMajorant_smul_vec c (ballLift z) x

/-- Along the special divisor `Z(x) = {z ∈ B_d | sigInner (ballLift z) x = 0}`,
`ballMajorant z x = sigQuad x`. -/
theorem ballMajorant_on_specialDivisor {d : ℕ} {z : Fin d → ℂ} (hz : IsInUnitBall z)
    {x : Fin (d + 1) → ℂ} (horth : sigInner (ballLift z) x = 0) :
    ballMajorant z x = sigQuad x := by
  rw [ballMajorant_eq hz, horth, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero, add_zero]

private lemma norm_sum_conj_mul_le {d : ℕ} (z : Fin d → ℂ) (x : Fin (d + 1) → ℂ) :
    ‖∑ i : Fin d, conj (z i) * x i.castSucc‖ ≤
      Real.sqrt (ballSqNorm z) * Real.sqrt (∑ i : Fin d, ‖x i.castSucc‖ ^ 2) := by
  have htri : ‖∑ i : Fin d, conj (z i) * x i.castSucc‖ ≤
      ∑ i : Fin d, ‖z i‖ * ‖x i.castSucc‖ := by
    refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [norm_mul, Complex.norm_conj]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d ↦ ‖z i‖)
    (fun i : Fin d ↦ ‖x i.castSucc‖)
  have hsq : ‖∑ i : Fin d, conj (z i) * x i.castSucc‖ ^ 2 ≤
      ballSqNorm z * (∑ i : Fin d, ‖x i.castSucc‖ ^ 2) := by
    rw [ballSqNorm_def]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
  have hrhs_nn : 0 ≤ Real.sqrt (ballSqNorm z) * Real.sqrt (∑ i : Fin d, ‖x i.castSucc‖ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
  rw [mul_pow, Real.sq_sqrt (ballSqNorm_nonneg z),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact hsq

/-- **Sharp Two-Sided Spectral Majorant Coercivity on Compact Concentric Subballs**: for every
radius `0 ≤ r < 1`, every point `z ∈ B_d` with `ballSqNorm z ≤ r²`, and every `x ∈ ℂ^{d + 1}`,
`((1 - r) / (1 + r)) * euclidNormSq x ≤ ballMajorant z x ≤ ((1 + r) / (1 - r)) * euclidNormSq x`.
-/
theorem ballMajorant_spectral_bounds {d : ℕ} {z : Fin d → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hz : ballSqNorm z ≤ r ^ 2) (x : Fin (d + 1) → ℂ) :
    ((1 - r) / (1 + r)) * euclidNormSq x ≤ ballMajorant z x ∧
      ballMajorant z x ≤ ((1 + r) / (1 - r)) * euclidNormSq x := by
  have hz_ball : IsInUnitBall z := isInUnitBall_of_ballSqNorm_le hr0 hr1 hz
  set A : ℝ := ∑ i : Fin d, ‖x i.castSucc‖ ^ 2
  set B : ℝ := ‖x (Fin.last d)‖ ^ 2
  set a : ℝ := Real.sqrt A
  set b : ℝ := ‖x (Fin.last d)‖
  set t : ℝ := Real.sqrt (ballSqNorm z)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := sq_nonneg _
  have hb_nn : 0 ≤ b := norm_nonneg _
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA_nn
  have hb2 : b ^ 2 = B := rfl
  have ht2 : t ^ 2 = ballSqNorm z := Real.sq_sqrt (ballSqNorm_nonneg z)
  have ht_le_r : t ≤ r := by
    rw [← Real.sqrt_sq hr0]
    exact Real.sqrt_le_sqrt hz
  have ht_lt1 : t < 1 := lt_of_le_of_lt ht_le_r hr1
  have hgap_eq : ballBoundaryGap z = 1 - t ^ 2 := by rw [ballBoundaryGap_def, ht2]
  have hgap_pos : 0 < 1 - t ^ 2 := by nlinarith
  have h1mt_pos : 0 < 1 - t := by linarith
  have h1pt_pos : 0 < 1 + t := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1pr_pos : 0 < 1 + r := by linarith
  have hcs : ‖∑ i : Fin d, conj (z i) * x i.castSucc‖ ≤ t * a := norm_sum_conj_mul_le z x
  have hmaj : ballMajorant z x = (A - B) + 2 * (‖sigInner (ballLift z) x‖ ^ 2 / (1 - t ^ 2)) := by
    rw [ballMajorant_eq hz_ball, sigQuad_eq_sum_sub, hgap_eq]
  have heuc : euclidNormSq x = A + B := euclidNormSq_eq_sum_add x
  have hlow_t : ((1 - t) / (1 + t)) * (A + B) ≤ ballMajorant z x := by
    rw [hmaj]
    rcases le_or_gt b (t * a) with hba | hba
    · have hB_le : B ≤ t ^ 2 * A := by
        calc B = b ^ 2 := rfl
          _ ≤ (t * a) ^ 2 := pow_le_pow_left₀ hb_nn hba 2
          _ = t ^ 2 * A := by rw [mul_pow, ha2]
      have hterm_nn : 0 ≤ 2 * (‖sigInner (ballLift z) x‖ ^ 2 / (1 - t ^ 2)) := by positivity
      have hfrac : ((1 - t) / (1 + t)) * (A + B) ≤ A - B := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1pt_pos]
        have ht2_le : t ^ 2 ≤ t := by nlinarith
        have hB_le_t : B ≤ t * A := le_trans hB_le (mul_le_mul_of_nonneg_right ht2_le hA_nn)
        nlinarith
      linarith
    · have hrev : b - t * a ≤ ‖sigInner (ballLift z) x‖ := by
        rw [sigInner_ballLift_eq]
        have htri := norm_sub_norm_le (x (Fin.last d)) (∑ i : Fin d, conj (z i) * x i.castSucc)
        rw [norm_sub_rev] at htri
        linarith
      have hsq_ge : (b - t * a) ^ 2 ≤ ‖sigInner (ballLift z) x‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) hrev 2
      have hdiv_ge : (b - t * a) ^ 2 / (1 - t ^ 2) ≤
          ‖sigInner (ballLift z) x‖ ^ 2 / (1 - t ^ 2) :=
        div_le_div_of_nonneg_right hsq_ge hgap_pos.le
      have halg : ((1 - t) / (1 + t)) * (A + B) ≤
          (A - B) + 2 * ((b - t * a) ^ 2 / (1 - t ^ 2)) := by
        have hmul : (1 - t) ^ 2 * (A + B) ≤ (1 - t ^ 2) * (A - B) + 2 * (b - t * a) ^ 2 := by
          have hid : (1 - t ^ 2) * (A - B) + 2 * (b - t * a) ^ 2 - (1 - t) ^ 2 * (A + B) =
              2 * t * (a - b) ^ 2 := by
            rw [← ha2, ← hb2]
            ring
          nlinarith [sq_nonneg (a - b)]
        have hquot := div_le_div_of_nonneg_right hmul hgap_pos.le
        have hlhs : (1 - t) ^ 2 * (A + B) / (1 - t ^ 2) = ((1 - t) / (1 + t)) * (A + B) := by
          have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
          rw [hfac]
          field_simp [h1mt_pos.ne', h1pt_pos.ne']
        have hrhs : ((1 - t ^ 2) * (A - B) + 2 * (b - t * a) ^ 2) / (1 - t ^ 2) =
            (A - B) + 2 * ((b - t * a) ^ 2 / (1 - t ^ 2)) := by
          field_simp [hgap_pos.ne']
        linarith
      linarith
  have hup_t : ballMajorant z x ≤ ((1 + t) / (1 - t)) * (A + B) := by
    rw [hmaj]
    have htri : ‖sigInner (ballLift z) x‖ ≤ t * a + b := by
      rw [sigInner_ballLift_eq]
      exact le_trans (norm_sub_le _ _) (by linarith)
    have hsq_le : ‖sigInner (ballLift z) x‖ ^ 2 ≤ (t * a + b) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiv_le : ‖sigInner (ballLift z) x‖ ^ 2 / (1 - t ^ 2) ≤
        (t * a + b) ^ 2 / (1 - t ^ 2) :=
      div_le_div_of_nonneg_right hsq_le hgap_pos.le
    have halg : (A - B) + 2 * ((t * a + b) ^ 2 / (1 - t ^ 2)) ≤
        ((1 + t) / (1 - t)) * (A + B) := by
      have hmul : (1 - t ^ 2) * (A - B) + 2 * (t * a + b) ^ 2 ≤ (1 + t) ^ 2 * (A + B) := by
        have hid : (1 + t) ^ 2 * (A + B) - ((1 - t ^ 2) * (A - B) + 2 * (t * a + b) ^ 2) =
            2 * t * (a - b) ^ 2 := by
          rw [← ha2, ← hb2]
          ring
        nlinarith [sq_nonneg (a - b)]
      have hquot := div_le_div_of_nonneg_right hmul hgap_pos.le
      have hlhs : ((1 - t ^ 2) * (A - B) + 2 * (t * a + b) ^ 2) / (1 - t ^ 2) =
          (A - B) + 2 * ((t * a + b) ^ 2 / (1 - t ^ 2)) := by
        field_simp [hgap_pos.ne']
      have hrhs : (1 + t) ^ 2 * (A + B) / (1 - t ^ 2) = ((1 + t) / (1 - t)) * (A + B) := by
        have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
        rw [hfac]
        field_simp [h1mt_pos.ne', h1pt_pos.ne']
      linarith
    linarith
  have hmono_low : (1 - r) / (1 + r) ≤ (1 - t) / (1 + t) := by
    rw [div_le_div_iff₀ h1pr_pos h1pt_pos]
    nlinarith
  have hmono_up : (1 + t) / (1 - t) ≤ (1 + r) / (1 - r) := by
    rw [div_le_div_iff₀ h1mt_pos h1mr_pos]
    nlinarith
  rw [heuc]
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hmono_low (add_nonneg hA_nn hB_nn)) hlow_t,
    le_trans hup_t (mul_le_mul_of_nonneg_right hmono_up (add_nonneg hA_nn hB_nn))⟩

/-- Scalar cocycle automorphy factor `j(g, z) = (g *ᵥ ballLift z)_d` for `g ∈ U(d, 1)` acting on
the complex unit ball `B_d`. -/
@[expose]
def ballAutomorphyFactor {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin d → ℂ) : ℂ :=
  (g *ᵥ ballLift z) (Fin.last d)

/-- Fractional-linear action `g · z = ballProj (g *ᵥ ballLift z)` of `U(d, 1)` on the complex
unit ball `B_d`. -/
@[expose]
def ballAction {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin d → ℂ) : Fin d → ℂ :=
  ballProj (g *ᵥ ballLift z)

/-- Defining formula for `ballAutomorphyFactor`. -/
theorem ballAutomorphyFactor_def {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin d → ℂ) :
    ballAutomorphyFactor g z = (g *ᵥ ballLift z) (Fin.last d) :=
  rfl

/-- Defining formula for `ballAction`. -/
theorem ballAction_def {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (z : Fin d → ℂ) :
    ballAction g z = ballProj (g *ᵥ ballLift z) :=
  rfl

/-- Non-vanishing of the automorphy factor `j(g, z) ≠ 0` for `g ∈ U(d, 1)` and `z ∈ B_d`. -/
theorem ballAutomorphyFactor_ne_zero {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    ballAutomorphyFactor g z ≠ 0 := by
  have hneg : hermNormSq (g *ᵥ ballLift z) < 0 := by
    rw [hermNormSq_mulVec_of_isUnitarySig ((isSigUnitary_iff_isUnitarySig g).mp hg)]
    exact (ballBoundaryGap_pos_iff z).mp ((isInUnitBall_iff_ballBoundaryGap_pos z).mp hz)
  exact last_ne_zero_of_hermNormSq_neg hneg

/-- Projective lift identity `ballLift (ballAction g z) = j(g, z)⁻¹ • (g *ᵥ ballLift z)`. -/
theorem ballLift_ballAction {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    ballLift (ballAction g z) = (ballAutomorphyFactor g z)⁻¹ • (g *ᵥ ballLift z) :=
  ballLift_ballProj (ballAutomorphyFactor_ne_zero hg hz)

/-- Closure of the open complex unit ball `B_d` under the fractional-linear `U(d, 1)` action. -/
theorem isInUnitBall_ballAction {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    IsInUnitBall (ballAction g z) := by
  rw [isInUnitBall_iff, ballSqNorm_def, ballAction_def]
  have hneg : hermNormSq (g *ᵥ ballLift z) < 0 := by
    rw [hermNormSq_mulVec_of_isUnitarySig ((isSigUnitary_iff_isUnitarySig g).mp hg)]
    exact (ballBoundaryGap_pos_iff z).mp ((isInUnitBall_iff_ballBoundaryGap_pos z).mp hz)
  exact sum_norm_sq_ballProj_lt_one hneg

/-- Exact Bergman boundary-gap transformation law
`ballBoundaryGap (ballAction g z) = ballBoundaryGap z / ‖ballAutomorphyFactor g z‖²`. -/
theorem ballBoundaryGap_ballAction {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    ballBoundaryGap (ballAction g z) =
      ballBoundaryGap z / ‖ballAutomorphyFactor g z‖ ^ 2 := by
  rw [← neg_hermNormSq_ballLift_eq_boundaryGap, ballLift_ballAction hg hz, hermNormSq_smul,
    hermNormSq_mulVec_of_isUnitarySig ((isSigUnitary_iff_isUnitarySig g).mp hg), norm_inv, inv_pow,
    neg_mul_eq_mul_neg, neg_hermNormSq_ballLift_eq_boundaryGap, div_eq_inv_mul]

/-- Exact `U(d, 1)`-invariance of `ballMajorant`:
`ballMajorant (ballAction g z) (g *ᵥ x) = ballMajorant z x`. -/
theorem ballMajorant_ballAction {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) (x : Fin (d + 1) → ℂ) :
    ballMajorant (ballAction g z) (g *ᵥ x) = ballMajorant z x := by
  rw [ballMajorant_def, ballLift_ballAction hg hz,
    sigMajorant_smul_base (inv_ne_zero (ballAutomorphyFactor_ne_zero hg hz)),
    sigMajorant_mulVec hg, ballMajorant_def]

/-- Identity law `ballAction 1 z = z` and `ballAutomorphyFactor 1 z = 1`. -/
theorem ballAction_one {d : ℕ} (z : Fin d → ℂ) :
    ballAction (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) z = z ∧
      ballAutomorphyFactor (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) z = 1 := by
  have hlast : ballLift z (Fin.last d) = 1 := Fin.snoc_last (α := fun _ ↦ ℂ) (1 : ℂ) z
  constructor
  · ext i
    change (1 *ᵥ ballLift z) i.castSucc / (1 *ᵥ ballLift z) (Fin.last d) = z i
    rw [Matrix.one_mulVec, hlast, div_one]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℂ) (1 : ℂ) z i
  · rw [ballAutomorphyFactor_def, Matrix.one_mulVec, hlast]

/-- Cocycle multiplication law for `ballAutomorphyFactor` and group-action law for `ballAction`. -/
theorem ballAction_mul {d : ℕ} (g₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    {g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg₂ : IsSigUnitary d g₂)
    {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    ballAutomorphyFactor (g₁ * g₂) z =
        ballAutomorphyFactor g₁ (ballAction g₂ z) * ballAutomorphyFactor g₂ z ∧
      ballAction (g₁ * g₂) z = ballAction g₁ (ballAction g₂ z) := by
  have hj₂ : ballAutomorphyFactor g₂ z ≠ 0 := ballAutomorphyFactor_ne_zero hg₂ hz
  have hvec : g₁ *ᵥ ballLift (ballAction g₂ z) =
      (ballAutomorphyFactor g₂ z)⁻¹ • ((g₁ * g₂) *ᵥ ballLift z) := by
    rw [ballLift_ballAction hg₂ hz, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hcoc : ballAutomorphyFactor g₁ (ballAction g₂ z) =
      (ballAutomorphyFactor g₂ z)⁻¹ * ballAutomorphyFactor (g₁ * g₂) z := by
    rw [ballAutomorphyFactor_def, hvec, Pi.smul_apply, smul_eq_mul, ← ballAutomorphyFactor_def]
  have hfac : ballAutomorphyFactor (g₁ * g₂) z =
      ballAutomorphyFactor g₁ (ballAction g₂ z) * ballAutomorphyFactor g₂ z := by
    rw [hcoc, mul_comm ((ballAutomorphyFactor g₂ z)⁻¹), mul_assoc, inv_mul_cancel₀ hj₂, mul_one]
  refine ⟨hfac, ?_⟩
  ext i
  change ((g₁ * g₂) *ᵥ ballLift z) i.castSucc / ((g₁ * g₂) *ᵥ ballLift z) (Fin.last d) =
    (g₁ *ᵥ ballLift (ballAction g₂ z)) i.castSucc / (g₁ *ᵥ ballLift (ballAction g₂ z)) (Fin.last d)
  rw [hvec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (inv_ne_zero hj₂)]

/-- Exact `U(d, 1)`-invariance of `specialCycleParam` under `ballAction`. -/
theorem specialCycleParam_ballAction {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) (v : Fin (d + 1) → ℂ) :
    specialCycleParam (g *ᵥ v) (ballLift (ballAction g z)) =
      specialCycleParam v (ballLift z) := by
  rw [ballLift_ballAction hg hz,
    specialCycleParam_smul_right (inv_ne_zero (ballAutomorphyFactor_ne_zero hg hz)),
    specialCycleParam_mulVec_of_isUnitarySig ((isSigUnitary_iff_isUnitarySig g).mp hg)]

end UnitBallAndMajorant

/-! ### Section 2: Siegel–Weil and Kudla–Millson Theta Kernels on `ℍ × B_d` -/

section BallThetaKernels

/-- Signature-`(d, 1)` Siegel–Weil Gaussian theta term on `ℍ × B_d`:
`ballThetaTerm τ z x = exp(π i τ.re Q(x) - π τ.im ballMajorant z x)`. -/
@[expose]
def ballThetaTerm {d : ℕ} (τ : ℍ) (z : Fin d → ℂ) (x : Fin (d + 1) → ℂ) : ℂ :=
  Complex.exp
    ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) * (sigQuad x : ℂ) -
      (Real.pi : ℂ) * (τ.im : ℂ) * (ballMajorant z x : ℂ))

/-- Kudla–Millson `(1, 1)`-form theta term on `ℍ × B_d` obtained by applying the upper-half-plane
Borel Weil action `weilUpperHalf τ.re τ.im` to `kmForm · (ballLift z) u v`. -/
@[expose]
def ballKmThetaTerm {d : ℕ} (τ : ℍ) (z : Fin d → ℂ) (u v x : Fin (d + 1) → ℂ) : ℂ :=
  weilUpperHalf τ.re τ.im (fun w ↦ kmForm w (ballLift z) u v) x

/-- Defining formula for `ballThetaTerm`. -/
theorem ballThetaTerm_def {d : ℕ} (τ : ℍ) (z : Fin d → ℂ) (x : Fin (d + 1) → ℂ) :
    ballThetaTerm τ z x =
      Complex.exp
        ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) * (sigQuad x : ℂ) -
          (Real.pi : ℂ) * (τ.im : ℂ) * (ballMajorant z x : ℂ)) :=
  rfl

/-- Zero-vector evaluation `ballThetaTerm τ z 0 = 1` for `z ∈ B_d`. -/
@[simp]
theorem ballThetaTerm_zero_vec {d : ℕ} (τ : ℍ) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    ballThetaTerm τ z 0 = 1 := by
  have hq0 : sigQuad (0 : Fin (d + 1) → ℂ) = 0 := by rw [sigQuad_eq_sum_sub]; simp
  rw [ballThetaTerm_def, hq0, ballMajorant_zero_vec hz]
  simp

/-- Exact norm of `ballThetaTerm`: `‖ballThetaTerm τ z x‖ = exp(-π τ.im ballMajorant z x)`. -/
theorem norm_ballThetaTerm {d : ℕ} (τ : ℍ) (z : Fin d → ℂ) (x : Fin (d + 1) → ℂ) :
    ‖ballThetaTerm τ z x‖ = Real.exp (-Real.pi * τ.im * ballMajorant z x) := by
  rw [ballThetaTerm_def, Complex.norm_exp]
  congr 1
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- **Exact Holomorphic × Non-Holomorphic Factorization on `ℍ × B_d`**:
`ballThetaTerm τ z x = exp(π i τ Q(x)) · exp(-2π τ.im ‖⟨ballLift z, x⟩‖² / ballBoundaryGap z)`. -/
theorem ballThetaTerm_eq_hol_mul_nonhol {d : ℕ} (τ : ℍ) {z : Fin d → ℂ} (hz : IsInUnitBall z)
    (x : Fin (d + 1) → ℂ) :
    ballThetaTerm τ z x =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (τ : ℂ) * (sigQuad x : ℂ)) *
        (Real.exp (-2 * Real.pi * τ.im *
          (‖sigInner (ballLift z) x‖ ^ 2 / ballBoundaryGap z)) : ℂ) := by
  rw [ballThetaTerm_def, ballMajorant_eq hz, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hτ : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I := (Complex.re_add_im (τ : ℂ)).symm
  rw [hτ]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination
    ((Real.pi : ℂ) * (τ.im : ℂ) * (sigQuad x : ℂ)) * hI2.symm

/-- **Pure Holomorphicity Along Special Divisors `Z(x)`**: whenever `z ∈ B_d` satisfies
`sigInner (ballLift z) x = 0`, `ballThetaTerm τ z x = exp(π i τ Q(x))`. -/
theorem ballThetaTerm_on_specialDivisor {d : ℕ} (τ : ℍ) {z : Fin d → ℂ} (hz : IsInUnitBall z)
    {x : Fin (d + 1) → ℂ} (horth : sigInner (ballLift z) x = 0) :
    ballThetaTerm τ z x = Complex.exp ((Real.pi : ℂ) * Complex.I * (τ : ℂ) * (sigQuad x : ℂ)) := by
  rw [ballThetaTerm_eq_hol_mul_nonhol τ hz, horth, norm_zero, zero_pow two_ne_zero, zero_div,
    mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]

/-- Exact `U(d, 1)`-invariance of `ballThetaTerm` under `ballAction`. -/
theorem ballThetaTerm_ballAction {d : ℕ} (τ : ℍ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) (x : Fin (d + 1) → ℂ) :
    ballThetaTerm τ (ballAction g z) (g *ᵥ x) = ballThetaTerm τ z x := by
  rw [ballThetaTerm_def, ballThetaTerm_def, sigQuad_mulVec_of_isSigUnitary hg,
    ballMajorant_ballAction hg hz]

/-- Unipotent Weil translation law `τ ↦ b +ᵥ τ` for `ballThetaTerm`. -/
theorem ballThetaTerm_vadd {d : ℕ} (b : ℝ) (τ : ℍ) (z : Fin d → ℂ) (x : Fin (d + 1) → ℂ) :
    ballThetaTerm (b +ᵥ τ) z x =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ) * (sigQuad x : ℂ)) *
        ballThetaTerm τ z x := by
  rw [ballThetaTerm_def, ballThetaTerm_def, ← Complex.exp_add, UpperHalfPlane.vadd_re,
    UpperHalfPlane.vadd_im]
  congr 1
  push_cast
  ring

/-- Explicit factored formula for `ballKmThetaTerm` in terms of `ballThetaTerm`. -/
theorem ballKmThetaTerm_eq {d : ℕ} (τ : ℍ) (z : Fin d → ℂ) (u v x : Fin (d + 1) → ℂ) :
    ballKmThetaTerm τ z u v x =
      (Real.sqrt τ.im : ℂ) ^ (d + 1) *
        ((2 * Real.pi : ℂ) * (τ.im : ℂ) * sigInner u (posProj (ballLift z) x) *
          sigInner (posProj (ballLift z) x) v - sigInner u v) *
        ballThetaTerm τ z x := by
  change Complex.exp ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) * (sigQuad x : ℂ)) *
      ((Real.sqrt τ.im : ℂ) ^ (d + 1) *
        (((2 * Real.pi : ℂ) * sigInner u (posProj (ballLift z) ((Real.sqrt τ.im : ℂ) • x)) *
            sigInner (posProj (ballLift z) ((Real.sqrt τ.im : ℂ) • x)) v - sigInner u v) *
          Complex.exp (-(Real.pi : ℂ) *
            (sigMajorant (ballLift z) ((Real.sqrt τ.im : ℂ) • x) : ℂ)))) = _
  have hy : 0 ≤ τ.im := τ.im_pos.le
  have hsq : (Real.sqrt τ.im : ℂ) * (Real.sqrt τ.im : ℂ) = (τ.im : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hy]
  have hnorm_sq : ‖(Real.sqrt τ.im : ℂ)‖ ^ 2 = τ.im := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg τ.im), Real.sq_sqrt hy]
  rw [posProj_smul, sigInner_smul_right, sigInner_smul_left, Complex.conj_ofReal,
    sigMajorant_smul_vec, hnorm_sq, ballThetaTerm_def, ← ballMajorant_def]
  have hexp :
      Complex.exp ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) * (sigQuad x : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * ((τ.im * ballMajorant z x : ℝ) : ℂ)) =
        Complex.exp ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) * (sigQuad x : ℂ) -
          (Real.pi : ℂ) * (τ.im : ℂ) * (ballMajorant z x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hexp, ← hsq]
  ring

/-- Exact `U(d, 1)`-equivariance of `ballKmThetaTerm` under `ballAction`. -/
theorem ballKmThetaTerm_ballAction {d : ℕ} (τ : ℍ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) (u v x : Fin (d + 1) → ℂ) :
    ballKmThetaTerm τ (ballAction g z) (g *ᵥ u) (g *ᵥ v) (g *ᵥ x) =
      ballKmThetaTerm τ z u v x := by
  rw [ballKmThetaTerm_eq, ballKmThetaTerm_eq, ballLift_ballAction hg hz,
    posProj_smul_base (inv_ne_zero (ballAutomorphyFactor_ne_zero hg hz)), posProj_mulVec hg,
    sigInner_mulVec_of_isSigUnitary hg, sigInner_mulVec_of_isSigUnitary hg,
    sigInner_mulVec_of_isSigUnitary hg, ballThetaTerm_ballAction τ hg hz]

/-- Unipotent Weil translation law `τ ↦ b +ᵥ τ` for `ballKmThetaTerm`. -/
theorem ballKmThetaTerm_vadd {d : ℕ} (b : ℝ) (τ : ℍ) (z : Fin d → ℂ)
    (u v x : Fin (d + 1) → ℂ) :
    ballKmThetaTerm (b +ᵥ τ) z u v x =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ) * (sigQuad x : ℂ)) *
        ballKmThetaTerm τ z u v x := by
  rw [ballKmThetaTerm_eq, ballKmThetaTerm_eq, UpperHalfPlane.vadd_im, ballThetaTerm_vadd]
  ring

/-- Canonical column-matrix embedding `ℂ^{d + 1} → M_{(Fin d ⊕ Fin 1) × Fin 1}(ℂ)` connecting
`ballThetaTerm` at the origin `z = 0` to `ThetaGeneratingSeries.siegelKudlaGaussian`. -/
@[expose]
def toSigCol {d : ℕ} (x : Fin (d + 1) → ℂ) : Matrix (Fin d ⊕ Fin 1) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ Sum.casesOn i (fun a ↦ x a.castSucc) (fun _ ↦ x (Fin.last d))

/-- Exact norm compatibility `unitaryHermitianNorm d (toSigCol x) = (sigQuad x : ℂ)`. -/
theorem unitaryHermitianNorm_toSigCol {d : ℕ} (x : Fin (d + 1) → ℂ) :
    unitaryHermitianNorm d (toSigCol x) = (sigQuad x : ℂ) := by
  rw [unitaryHermitianNorm_eq_frobeniusSq_sub, sigQuad_eq_sum_sub]
  congr 1
  congr 1
  · change ∑ a : Fin d, ∑ _j : Fin 1, Complex.normSq (x a.castSucc) = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      Complex.normSq_eq_norm_sq]
  · change ∑ _b : Fin 1, ∑ _j : Fin 1, Complex.normSq (x (Fin.last d)) = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      Complex.normSq_eq_norm_sq]

/-- **Exact Bridge to `ThetaGeneratingSeries.siegelKudlaGaussian`**: at the origin `z = 0 ∈ B_d`
and scaled modular variable `2τ` (`⟨2 * τ.re + 2 * τ.im * I⟩`), `ballThetaTerm` coincides
identically with `siegelKudlaGaussian d 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ) 1`. -/
theorem ballThetaTerm_origin_eq_siegelKudlaGaussian {d : ℕ} (τ : ℍ) (x : Fin (d + 1) → ℂ) :
    ballThetaTerm ⟨(2 : ℂ) * (τ : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) τ.im_pos⟩
      (0 : Fin d → ℂ) x =
      siegelKudlaGaussian d 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ) 1 (toSigCol x) := by
  rw [siegelKudlaGaussian_unitary_eq_q_mul_negDecay, unitaryHermitianNorm_toSigCol]
  have hneg : frobeniusSq (negBlock (toSigCol x)) = ‖x (Fin.last d)‖ ^ 2 := by
    change ∑ _b : Fin 1, ∑ _j : Fin 1, Complex.normSq (x (Fin.last d)) = _
    simp [Complex.normSq_eq_norm_sq]
  rw [hneg, ballThetaTerm_def, ballMajorant_zero_ball, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hre : (⟨(2 : ℂ) * (τ : ℂ), by
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) τ.im_pos⟩ : ℍ).re =
      2 * τ.re := by
    simp [Complex.mul_re]
  have him : (⟨(2 : ℂ) * (τ : ℂ), by
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) τ.im_pos⟩ : ℍ).im =
      2 * τ.im := by
    simp [Complex.mul_im]
  rw [hre, him, euclidNormSq_eq_sum_add, sigQuad_eq_sum_sub]
  have hτ : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I := (Complex.re_add_im (τ : ℂ)).symm
  rw [hτ]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination
    (2 * (Real.pi : ℂ) * (τ.im : ℂ) *
      ((∑ i : Fin d, (‖x i.castSucc‖ : ℂ) ^ 2) - (‖x (Fin.last d)‖ : ℂ) ^ 2)) * hI2.symm

end BallThetaKernels

/-! ### Section 3: Full Infinite Lattice Theta Series, Compact Convergence & Fourier Expansion -/

section LatticeThetaSeries

/-- Canonical unimodular Gaussian-integer Hermitian lattice `ℤ[i]^{d, 1} ⊂ ℂ^{d + 1}` indexed by
`Fin (2 * (d + 1)) → ℤ`. -/
@[expose]
def stdHermLattice (d : ℕ) (v : Fin (2 * (d + 1)) → ℤ) : Fin (d + 1) → ℂ :=
  fun k ↦ (v ⟨2 * k.val, by omega⟩ : ℂ) + (v ⟨2 * k.val + 1, by omega⟩ : ℂ) * Complex.I

/-- Exact Euclidean squared norm of `stdHermLattice d v`:
`euclidNormSq (stdHermLattice d v) = ∑ j : Fin (2 * (d + 1)), (v j : ℝ)²`. -/
theorem euclidNormSq_stdHermLattice (d : ℕ) (v : Fin (2 * (d + 1)) → ℤ) :
    euclidNormSq (stdHermLattice d v) = ∑ j : Fin (2 * (d + 1)), (v j : ℝ) ^ 2 := by
  have hpair : ∀ k : Fin (d + 1),
      ‖stdHermLattice d v k‖ ^ 2 =
        (v ⟨2 * k.val, by omega⟩ : ℝ) ^ 2 + (v ⟨2 * k.val + 1, by omega⟩ : ℝ) ^ 2 := fun k ↦ by
    rw [← Complex.normSq_eq_norm_sq, stdHermLattice, Complex.normSq_apply]
    simp [pow_two]
  change ∑ k : Fin (d + 1), ‖stdHermLattice d v k‖ ^ 2 = _
  simp_rw [hpair]
  have heq : ∑ k : Fin (d + 1),
      ((v ⟨2 * k.val, by omega⟩ : ℝ) ^ 2 + (v ⟨2 * k.val + 1, by omega⟩ : ℝ) ^ 2) =
      ∑ p : Fin (d + 1) × Fin 2,
        (v ⟨2 * p.1.val + p.2.val, by omega⟩ : ℝ) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp
  rw [heq]
  let e : Fin (d + 1) × Fin 2 ≃ Fin (2 * (d + 1)) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun j ↦ (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨k, b⟩ ↦ by
        ext
        · simp only
          have hb : b.val < 2 := b.isLt
          omega
        · simp only
          have hb : b.val < 2 := b.isLt
          omega
      right_inv := fun j ↦ by
        ext
        simp only
        omega }
  exact Fintype.sum_equiv e _ _ fun p ↦ rfl

/-- Integrality of `sigQuad` on `stdHermLattice d`: every lattice vector has integer indefinite
Hermitian norm `sigQuad (stdHermLattice d v) ∈ ℤ`. -/
theorem exists_int_sigQuad_stdHermLattice (d : ℕ) (v : Fin (2 * (d + 1)) → ℤ) :
    ∃ k : ℤ, sigQuad (stdHermLattice d v) = (k : ℝ) := by
  refine ⟨(∑ i : Fin d,
      (v ⟨2 * i.castSucc.val, by omega⟩ ^ 2 + v ⟨2 * i.castSucc.val + 1, by omega⟩ ^ 2)) -
      (v ⟨2 * (Fin.last d).val, by omega⟩ ^ 2 + v ⟨2 * (Fin.last d).val + 1, by omega⟩ ^ 2), ?_⟩
  rw [sigQuad_eq_sum_sub]
  have hpair : ∀ k : Fin (d + 1),
      ‖stdHermLattice d v k‖ ^ 2 =
        ((v ⟨2 * k.val, by omega⟩ ^ 2 + v ⟨2 * k.val + 1, by omega⟩ ^ 2 : ℤ) : ℝ) := fun k ↦ by
    rw [← Complex.normSq_eq_norm_sq, stdHermLattice, Complex.normSq_apply]
    simp [pow_two]
  simp_rw [hpair]
  push_cast
  rfl

/-- Full infinite Siegel–Weil theta series attached to a lattice embedding
`L : (Fin r → ℤ) → (Fin (d + 1) → ℂ)` evaluated on `ℍ × B_d`. -/
@[expose]
def ballThetaSeries {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    (τ : ℍ) (z : Fin d → ℂ) : ℂ :=
  ∑' v : Fin r → ℤ, ballThetaTerm τ z (L v)

/-- Full infinite Kudla–Millson `(1, 1)`-form theta series attached to a lattice embedding
`L : (Fin r → ℤ) → (Fin (d + 1) → ℂ)` evaluated on `ℍ × B_d`. -/
@[expose]
def ballKmThetaSeries {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    (τ : ℍ) (z : Fin d → ℂ) (u w : Fin (d + 1) → ℂ) : ℂ :=
  ∑' v : Fin r → ℤ, ballKmThetaTerm τ z u w (L v)

/-- Norm-`m` special-cycle Fourier shell series on `B_d` at imaginary height `y > 0`:
`∑'_{v : Q(L v) = m} exp(-2π y ‖⟨ballLift z, L v⟩‖² / ballBoundaryGap z)`. -/
@[expose]
def ballThetaFourierCoeff {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    (m : ℤ) (y : ℝ) (z : Fin d → ℂ) : ℝ :=
  ∑' v : Fin r → ℤ,
    if sigQuad (L v) = (m : ℝ) then
      Real.exp (-2 * Real.pi * y * (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z))
    else 0

private lemma summable_exp_neg_mul_int_sq {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℤ ↦ Real.exp (-α * (n : ℝ) ^ 2)) := by
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-α)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  have hnat : Summable (fun k : ℕ ↦ Real.exp (-α * (k : ℝ) ^ 2)) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hnat_le : k ≤ k * k := Nat.le_mul_self k
      rw [sq]
      exact_mod_cast hnat_le
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa only [Int.cast_natCast] using hnat, ?_⟩
  simpa only [Int.cast_neg, neg_sq, Int.cast_natCast] using hnat

/-- Absolute summability of multi-dimensional discrete lattice Gaussians
`v ↦ exp(-α ∑_{j < r} (v_j)²)` for every rank `r : ℕ` and decay rate `α > 0`. -/
theorem summable_exp_neg_mul_sum_sq (r : ℕ) {α : ℝ} (hα : 0 < α) :
    Summable (fun v : Fin r → ℤ ↦ Real.exp (-α * ∑ j : Fin r, (v j : ℝ) ^ 2)) := by
  induction r with
  | zero =>
    exact Summable.of_finite
  | succ r ih =>
    let e : (Fin (r + 1) → ℤ) ≃ ℤ × (Fin r → ℤ) :=
      { toFun := fun v ↦ (v 0, fun j ↦ v j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun v ↦ by ext j; refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp
        right_inv := fun ⟨a, w⟩ ↦ by ext <;> simp }
    rw [← e.symm.summable_iff]
    have hprod : Summable (fun p : ℤ × (Fin r → ℤ) ↦
        Real.exp (-α * (p.1 : ℝ) ^ 2) * Real.exp (-α * ∑ j : Fin r, (p.2 j : ℝ) ^ 2)) :=
      (summable_exp_neg_mul_int_sq hα).mul_of_nonneg ih
        (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    refine hprod.congr fun p ↦ ?_
    rw [Function.comp_apply, ← Real.exp_add]
    congr 1
    have hsum : ∑ j : Fin (r + 1), ((e.symm p j : ℤ) : ℝ) ^ 2 =
        (p.1 : ℝ) ^ 2 + ∑ j : Fin r, (p.2 j : ℝ) ^ 2 := by
      rw [Fin.sum_univ_succ]; simp [e]
    rw [hsum]; ring

/-- **Uniform Compact Weierstrass Majorant for `ballThetaTerm`**: for any coercive lattice `L`
(`c * ∑ (v_j)² ≤ euclidNormSq (L v)`, `c > 0`), compact concentric subball `ballSqNorm z ≤ r₀²`
(`0 ≤ r₀ < 1`), and vertical strip `y₀ ≤ τ.im` (`y₀ > 0`), `‖ballThetaTerm τ z (L v)‖` is bounded
uniformly by the summable lattice Gaussian with exponent `π * y₀ * ((1 - r₀) / (1 + r₀)) * c`. -/
theorem norm_ballThetaTerm_le_compact {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    {c r₀ y₀ : ℝ} (hc : 0 < c) (hr0 : 0 ≤ r₀) (hr1 : r₀ < 1) (hy0 : 0 < y₀)
    (hcoerc : ∀ v : Fin r → ℤ, c * (∑ j : Fin r, (v j : ℝ) ^ 2) ≤ euclidNormSq (L v))
    {τ : ℍ} (hτ : y₀ ≤ τ.im) {z : Fin d → ℂ} (hz : ballSqNorm z ≤ r₀ ^ 2)
    (v : Fin r → ℤ) :
    ‖ballThetaTerm τ z (L v)‖ ≤
      Real.exp (-(Real.pi * y₀ * ((1 - r₀) / (1 + r₀)) * c) * ∑ j : Fin r, (v j : ℝ) ^ 2) := by
  rw [norm_ballThetaTerm]
  refine Real.exp_le_exp.mpr ?_
  have hspec := (ballMajorant_spectral_bounds hr0 hr1 hz (L v)).1
  have h1mr : 0 < (1 - r₀) / (1 + r₀) := div_pos (by linarith) (by linarith)
  have hmaj_ge : ((1 - r₀) / (1 + r₀)) * (c * ∑ j : Fin r, (v j : ℝ) ^ 2) ≤
      ballMajorant z (L v) :=
    le_trans (mul_le_mul_of_nonneg_left (hcoerc v) h1mr.le) hspec
  have hpiy0 : 0 ≤ Real.pi * y₀ := (mul_pos Real.pi_pos hy0).le
  have h1 : Real.pi * y₀ * (((1 - r₀) / (1 + r₀)) * (c * ∑ j : Fin r, (v j : ℝ) ^ 2)) ≤
      Real.pi * τ.im * ballMajorant z (L v) := by
    have hpiy : Real.pi * y₀ ≤ Real.pi * τ.im := mul_le_mul_of_nonneg_left hτ Real.pi_pos.le
    exact mul_le_mul hpiy hmaj_ge
      (mul_nonneg h1mr.le (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (le_trans hpiy0 hpiy)
  linarith

private lemma ballSqNorm_sqrt_bounds {d : ℕ} {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    0 ≤ Real.sqrt (ballSqNorm z) ∧ Real.sqrt (ballSqNorm z) < 1 ∧
      ballSqNorm z ≤ Real.sqrt (ballSqNorm z) ^ 2 := by
  refine ⟨Real.sqrt_nonneg _, ?_, by rw [Real.sq_sqrt (ballSqNorm_nonneg z)]⟩
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (ballSqNorm_nonneg z) hz

/-- **Absolute Convergence of `ballThetaSeries` on `ℍ × B_d`**: for every coercive lattice `L`,
`τ ∈ ℍ`, and `z ∈ B_d`, the full infinite Siegel–Weil theta series `ballThetaSeries L τ z` is
summable. -/
theorem summable_ballThetaTerm {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin r → ℤ, c * (∑ j : Fin r, (v j : ℝ) ^ 2) ≤ euclidNormSq (L v))
    (τ : ℍ) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    Summable (fun v : Fin r → ℤ ↦ ballThetaTerm τ z (L v)) := by
  obtain ⟨hr0, hr1, hz_le⟩ := ballSqNorm_sqrt_bounds hz
  set r₀ : ℝ := Real.sqrt (ballSqNorm z)
  have hα : 0 < Real.pi * τ.im * ((1 - r₀) / (1 + r₀)) * c :=
    mul_pos (mul_pos (mul_pos Real.pi_pos τ.im_pos) (div_pos (by linarith) (by linarith))) hc
  refine Summable.of_norm_bounded (summable_exp_neg_mul_sum_sq r hα) fun v ↦ ?_
  exact norm_ballThetaTerm_le_compact L hc hr0 hr1 τ.im_pos hcoerc le_rfl hz_le v

private lemma norm_sigInner_le_euclid_mul {d : ℕ} (a b : Fin (d + 1) → ℂ) :
    ‖sigInner a b‖ ^ 2 ≤ euclidNormSq a * euclidNormSq b := by
  have h1 : ‖sigInner a b‖ ≤ ∑ i : Fin (d + 1), ‖a i‖ * ‖b i‖ := by
    change ‖(∑ i : Fin d, conj (a i.castSucc) * b i.castSucc) -
      conj (a (Fin.last d)) * b (Fin.last d)‖ ≤ _
    rw [Fin.sum_univ_castSucc]
    have h2 := norm_sum_le Finset.univ (fun i : Fin d ↦ conj (a i.castSucc) * b i.castSucc)
    have h3 := norm_sub_le (∑ i : Fin d, conj (a i.castSucc) * b i.castSucc)
      (conj (a (Fin.last d)) * b (Fin.last d))
    simp only [norm_mul, Complex.norm_conj] at h2 h3
    linarith
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖a i‖) (fun i ↦ ‖b i‖))

private lemma euclidNormSq_posProj_ballLift_le {d : ℕ} {z : Fin d → ℂ} {r₀ : ℝ}
    (hr0 : 0 ≤ r₀) (hr1 : r₀ < 1) (hz : ballSqNorm z ≤ r₀ ^ 2) (x : Fin (d + 1) → ℂ) :
    euclidNormSq (posProj (ballLift z) x) ≤
      ((1 + r₀) / (1 - r₀)) ^ 2 * euclidNormSq x := by
  have hz_ball : IsInUnitBall z := isInUnitBall_of_ballSqNorm_le hr0 hr1 hz
  have hspec := (ballMajorant_spectral_bounds hr0 hr1 hz (posProj (ballLift z) x)).1
  have hmaj_pos : ballMajorant z (posProj (ballLift z) x) = sigQuad (posProj (ballLift z) x) := by
    refine ballMajorant_on_specialDivisor hz_ball ?_
    exact sigInner_posProj_eq_zero ((isInUnitBall_iff_sigQuad_ballLift_neg z).mp hz_ball).ne x
  have hquad_le : sigQuad (posProj (ballLift z) x) ≤ ballMajorant z x := by
    have hneg : sigQuad (negProj (ballLift z) x) ≤ 0 := by
      have hz_neg := (isInUnitBall_iff_sigQuad_ballLift_neg z).mp hz_ball
      rw [sigQuad_negProj hz_neg.ne x]
      exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz_neg.le
    change sigQuad (posProj (ballLift z) x) ≤
      sigQuad (posProj (ballLift z) x) - sigQuad (negProj (ballLift z) x)
    linarith
  have hup := (ballMajorant_spectral_bounds hr0 hr1 hz x).2
  have h1mr : 0 < 1 - r₀ := by linarith
  have h1pr : 0 < 1 + r₀ := by linarith
  have hcomb : ((1 - r₀) / (1 + r₀)) * euclidNormSq (posProj (ballLift z) x) ≤
      ((1 + r₀) / (1 - r₀)) * euclidNormSq x := by
    linarith [hspec, hmaj_pos, hquad_le, hup]
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_pos h1pr h1mr).le
  have hcancel : ((1 + r₀) / (1 - r₀)) * (((1 - r₀) / (1 + r₀)) *
      euclidNormSq (posProj (ballLift z) x)) = euclidNormSq (posProj (ballLift z) x) := by
    field_simp [h1mr.ne', h1pr.ne']
  rw [hcancel] at hmul
  simpa [sq, mul_assoc] using hmul

private lemma linear_mul_exp_neg_le {α t : ℝ} (hα : 0 < α) :
    t * Real.exp (-α * t) ≤ (2 / α) * Real.exp (-(α / 2) * t) := by
  have h1 : (α / 2) * t ≤ Real.exp ((α / 2) * t) :=
    le_trans (by linarith) (Real.add_one_le_exp ((α / 2) * t))
  have h2 : t * Real.exp (-(α / 2) * t) ≤ 2 / α := by
    have hpos : 0 < Real.exp ((α / 2) * t) := Real.exp_pos _
    have hinv : Real.exp (-(α / 2) * t) = (Real.exp ((α / 2) * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, mul_inv_le_iff₀ hpos, div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith
  have hsplit : Real.exp (-α * t) = Real.exp (-(α / 2) * t) * Real.exp (-(α / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- **Absolute Convergence of the Kudla–Millson `(1, 1)`-Form Theta Series on `ℍ × B_d`**: for
every coercive lattice `L`, `τ ∈ ℍ`, `z ∈ B_d`, and tangent vectors `u, w ∈ ℂ^{d + 1}`,
`ballKmThetaSeries L τ z u w` is summable. -/
theorem summable_ballKmThetaTerm {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin r → ℤ, c * (∑ j : Fin r, (v j : ℝ) ^ 2) ≤ euclidNormSq (L v))
    (τ : ℍ) {z : Fin d → ℂ} (hz : IsInUnitBall z) (u w : Fin (d + 1) → ℂ) :
    Summable (fun v : Fin r → ℤ ↦ ballKmThetaTerm τ z u w (L v)) := by
  obtain ⟨hr0, hr1, hz_le⟩ := ballSqNorm_sqrt_bounds hz
  set r₀ : ℝ := Real.sqrt (ballSqNorm z)
  set ρ : ℝ := (1 - r₀) / (1 + r₀)
  have hρ : 0 < ρ := div_pos (by linarith) (by linarith)
  set α : ℝ := Real.pi * τ.im * ρ
  have hα : 0 < α := mul_pos (mul_pos Real.pi_pos τ.im_pos) hρ
  set K : ℝ := (Real.sqrt τ.im) ^ (d + 1) *
    ((2 * Real.pi * τ.im * ((1 + r₀) / (1 - r₀)) ^ 2 * (euclidNormSq u + 1) *
        (euclidNormSq w + 1)) * (2 / α) + ‖sigInner u w‖)
  have hdom : Summable (fun v : Fin r → ℤ ↦
      K * Real.exp (-((α / 2) * c) * ∑ j : Fin r, (v j : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_sum_sq r (mul_pos (half_pos hα) hc)).mul_left K
  refine Summable.of_norm_bounded hdom fun v ↦ ?_
  rw [ballKmThetaTerm_eq, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_ballThetaTerm]
  have hspec := (ballMajorant_spectral_bounds hr0 hr1 hz_le (L v)).1
  have heuc_nn : 0 ≤ euclidNormSq (L v) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpos_le := euclidNormSq_posProj_ballLift_le hr0 hr1 hz_le (L v)
  have hu_nn : 0 ≤ euclidNormSq u := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_nn : 0 ≤ euclidNormSq w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : ‖sigInner u (posProj (ballLift z) (L v))‖ *
      ‖sigInner (posProj (ballLift z) (L v)) w‖ ≤
      ((1 + r₀) / (1 - r₀)) ^ 2 * euclidNormSq (L v) *
        (euclidNormSq u + 1) * (euclidNormSq w + 1) := by
    have h1 := le_trans (norm_sigInner_le_euclid_mul u (posProj (ballLift z) (L v)))
      (mul_le_mul_of_nonneg_left hpos_le hu_nn)
    have h2 := le_trans (norm_sigInner_le_euclid_mul (posProj (ballLift z) (L v)) w)
      (mul_le_mul_of_nonneg_right hpos_le hw_nn)
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow]
    have hprod2 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (((1 + r₀) / (1 - r₀)) ^ 2 * euclidNormSq (L v)),
      mul_nonneg hu_nn hw_nn]
  have hpi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hpoly : ‖(2 * Real.pi : ℂ) * (τ.im : ℂ) * sigInner u (posProj (ballLift z) (L v)) *
        sigInner (posProj (ballLift z) (L v)) w - sigInner u w‖ ≤
      (2 * Real.pi * τ.im * ((1 + r₀) / (1 - r₀)) ^ 2 * (euclidNormSq u + 1) *
        (euclidNormSq w + 1)) * euclidNormSq (L v) + ‖sigInner u w‖ := by
    have htri := norm_sub_le ((2 * Real.pi : ℂ) * (τ.im : ℂ) *
      sigInner u (posProj (ballLift z) (L v)) * sigInner (posProj (ballLift z) (L v)) w)
      (sigInner u w)
    rw [norm_mul, norm_mul, norm_mul, hpi_norm, Complex.norm_real,
      Real.norm_of_nonneg τ.im_pos.le] at htri
    have hpiy : 0 ≤ 2 * Real.pi * τ.im := by linarith [mul_pos Real.pi_pos τ.im_pos]
    nlinarith [mul_le_mul_of_nonneg_left hprod hpiy]
  have hexp_le : Real.exp (-Real.pi * τ.im * ballMajorant z (L v)) ≤
      Real.exp (-α * euclidNormSq (L v)) := by
    refine Real.exp_le_exp.mpr ?_
    have hpiy : 0 < Real.pi * τ.im := mul_pos Real.pi_pos τ.im_pos
    have hmul := mul_le_mul_of_nonneg_left hspec hpiy.le
    dsimp only [α, ρ]
    linarith
  have hexp_half : Real.exp (-α * euclidNormSq (L v)) ≤
      Real.exp (-(α / 2) * euclidNormSq (L v)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hexp_lat : Real.exp (-(α / 2) * euclidNormSq (L v)) ≤
      Real.exp (-((α / 2) * c) * ∑ j : Fin r, (v j : ℝ) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left (hcoerc v) (half_pos hα).le
    linarith
  have hlin := linear_mul_exp_neg_le hα (t := euclidNormSq (L v))
  set C1 : ℝ := 2 * Real.pi * τ.im * ((1 + r₀) / (1 - r₀)) ^ 2 *
    (euclidNormSq u + 1) * (euclidNormSq w + 1)
  have hC1_nn : 0 ≤ C1 := by
    dsimp only [C1]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [mul_pos Real.pi_pos τ.im_pos])
      (sq_nonneg _)) (by linarith)) (by linarith)
  have hcore :
      ‖(2 * Real.pi : ℂ) * (τ.im : ℂ) * sigInner u (posProj (ballLift z) (L v)) *
          sigInner (posProj (ballLift z) (L v)) w - sigInner u w‖ *
        Real.exp (-Real.pi * τ.im * ballMajorant z (L v)) ≤
      (C1 * (2 / α) + ‖sigInner u w‖) *
        Real.exp (-((α / 2) * c) * ∑ j : Fin r, (v j : ℝ) ^ 2) := by
    calc _ ≤ (C1 * euclidNormSq (L v) + ‖sigInner u w‖) * Real.exp (-α * euclidNormSq (L v)) :=
          mul_le_mul hpoly hexp_le (Real.exp_pos _).le (by positivity)
      _ = C1 * (euclidNormSq (L v) * Real.exp (-α * euclidNormSq (L v))) +
          ‖sigInner u w‖ * Real.exp (-α * euclidNormSq (L v)) := by ring
      _ ≤ C1 * ((2 / α) * Real.exp (-(α / 2) * euclidNormSq (L v))) +
          ‖sigInner u w‖ * Real.exp (-(α / 2) * euclidNormSq (L v)) :=
          add_le_add (mul_le_mul_of_nonneg_left hlin hC1_nn)
            (mul_le_mul_of_nonneg_left hexp_half (norm_nonneg _))
      _ = (C1 * (2 / α) + ‖sigInner u w‖) * Real.exp (-(α / 2) * euclidNormSq (L v)) := by ring
      _ ≤ (C1 * (2 / α) + ‖sigInner u w‖) *
            Real.exp (-((α / 2) * c) * ∑ j : Fin r, (v j : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_lat (by positivity)
  have hsqrt_nn : 0 ≤ (Real.sqrt τ.im) ^ (d + 1) := pow_nonneg (Real.sqrt_nonneg _) _
  calc (Real.sqrt τ.im) ^ (d + 1) *
        ‖(2 * Real.pi : ℂ) * (τ.im : ℂ) * sigInner u (posProj (ballLift z) (L v)) *
          sigInner (posProj (ballLift z) (L v)) w - sigInner u w‖ *
        Real.exp (-Real.pi * τ.im * ballMajorant z (L v))
      = (Real.sqrt τ.im) ^ (d + 1) *
        (‖(2 * Real.pi : ℂ) * (τ.im : ℂ) * sigInner u (posProj (ballLift z) (L v)) *
          sigInner (posProj (ballLift z) (L v)) w - sigInner u w‖ *
          Real.exp (-Real.pi * τ.im * ballMajorant z (L v))) := by ring
    _ ≤ (Real.sqrt τ.im) ^ (d + 1) *
        ((C1 * (2 / α) + ‖sigInner u w‖) *
          Real.exp (-((α / 2) * c) * ∑ j : Fin r, (v j : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcore hsqrt_nn
    _ = K * Real.exp (-((α / 2) * c) * ∑ j : Fin r, (v j : ℝ) ^ 2) := by
        dsimp only [K, C1]; ring

private lemma continuous_ballSqNorm (d : ℕ) : Continuous (ballSqNorm (d := d)) := by
  have hfun : ballSqNorm (d := d) = fun z : Fin d → ℂ ↦ ∑ i : Fin d, ‖z i‖ ^ 2 :=
    funext fun z ↦ ballSqNorm_def z
  rw [hfun]
  fun_prop

private lemma continuous_ballBoundaryGap (d : ℕ) : Continuous (ballBoundaryGap (d := d)) := by
  have hfun : ballBoundaryGap (d := d) = fun z : Fin d → ℂ ↦ 1 - ballSqNorm z :=
    funext fun z ↦ ballBoundaryGap_def z
  rw [hfun]
  exact continuous_const.sub (continuous_ballSqNorm d)

private lemma continuous_sigInner_ballLift {d : ℕ} (x : Fin (d + 1) → ℂ) :
    Continuous (fun z : Fin d → ℂ ↦ sigInner (ballLift z) x) := by
  have hfun : (fun z : Fin d → ℂ ↦ sigInner (ballLift z) x) =
      fun z ↦ (∑ i : Fin d, conj (z i) * x i.castSucc) - x (Fin.last d) :=
    funext fun z ↦ sigInner_ballLift_eq z x
  rw [hfun]
  fun_prop

/-- **Continuity of the Full Infinite Lattice Ball Theta Series on `B_d`**: by Weierstrass
uniform convergence on compact concentric subballs, `z ↦ ballThetaSeries L τ z` is continuous at
every point `z₀ ∈ B_d`. -/
theorem continuousAt_ballThetaSeries {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin r → ℤ, c * (∑ j : Fin r, (v j : ℝ) ^ 2) ≤ euclidNormSq (L v))
    (τ : ℍ) {z₀ : Fin d → ℂ} (hz₀ : IsInUnitBall z₀) :
    ContinuousAt (ballThetaSeries L τ) z₀ := by
  set r₀ : ℝ := (Real.sqrt (ballSqNorm z₀) + 1) / 2
  have hsq_lt1 : Real.sqrt (ballSqNorm z₀) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (ballSqNorm_nonneg z₀) hz₀
  have hr0 : 0 ≤ r₀ := by dsimp only [r₀]; linarith [Real.sqrt_nonneg (ballSqNorm z₀)]
  have hr1 : r₀ < 1 := by dsimp only [r₀]; linarith
  have hz₀_lt : ballSqNorm z₀ < r₀ ^ 2 := by
    have hlt : Real.sqrt (ballSqNorm z₀) < r₀ := by dsimp only [r₀]; linarith
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (ballSqNorm_nonneg z₀)] at hsq
  set U : Set (Fin d → ℂ) := {z : Fin d → ℂ | ballSqNorm z < r₀ ^ 2}
  have hU_open : IsOpen U := isOpen_lt (continuous_ballSqNorm d) continuous_const
  have hz₀_U : z₀ ∈ U := hz₀_lt
  have hα : 0 < Real.pi * τ.im * ((1 - r₀) / (1 + r₀)) * c :=
    mul_pos (mul_pos (mul_pos Real.pi_pos τ.im_pos) (div_pos (by linarith) (by linarith))) hc
  have hcont_on : ContinuousOn (ballThetaSeries L τ) U := by
    have hterm_cont : ∀ v : Fin r → ℤ, ContinuousOn (fun z : Fin d → ℂ ↦ ballThetaTerm τ z (L v))
        U := fun v ↦ by
      have heq : Set.EqOn (fun z : Fin d → ℂ ↦ ballThetaTerm τ z (L v))
          (fun z : Fin d → ℂ ↦
            Complex.exp ((Real.pi : ℂ) * Complex.I * (τ : ℂ) * (sigQuad (L v) : ℂ)) *
              (Real.exp (-2 * Real.pi * τ.im *
                (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z)) : ℂ)) U := fun z hz ↦
        ballThetaTerm_eq_hol_mul_nonhol τ (isInUnitBall_of_ballSqNorm_le hr0 hr1 (le_of_lt hz))
          (L v)
      refine ContinuousOn.congr ?_ heq
      have hdiv : ContinuousOn (fun z : Fin d → ℂ ↦
          ‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z) U := by
        refine ContinuousOn.div ?_ (continuous_ballBoundaryGap d).continuousOn fun z hz ↦ ?_
        · exact ((continuous_sigInner_ballLift (L v)).norm.pow 2).continuousOn
        · exact ((isInUnitBall_iff_ballBoundaryGap_pos z).mp
            (isInUnitBall_of_ballSqNorm_le hr0 hr1 (le_of_lt hz))).ne'
      have hexp : ContinuousOn (fun z : Fin d → ℂ ↦
          (Real.exp (-2 * Real.pi * τ.im *
            (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z)) : ℂ)) U :=
        (Complex.continuous_ofReal.comp Real.continuous_exp).comp_continuousOn
          (continuousOn_const.mul hdiv)
      exact continuousOn_const.mul hexp
    have hsub_cont : Continuous (fun z : U ↦ ballThetaSeries L τ z.1) := by
      refine continuous_tsum
        (fun v ↦ continuousOn_iff_continuous_domRestrict.mp (hterm_cont v))
        (summable_exp_neg_mul_sum_sq r hα) fun v z ↦ ?_
      exact norm_ballThetaTerm_le_compact L hc hr0 hr1 τ.im_pos hcoerc le_rfl (le_of_lt z.2) v
    exact continuousOn_iff_continuous_domRestrict.mpr hsub_cont
  exact hcont_on.continuousAt (hU_open.mem_nhds hz₀_U)

/-- **Unipotent Modular Periodicity of `ballThetaSeries`**: whenever every lattice vector has
integer Hermitian norm `sigQuad (L v) ∈ ℤ`, shifting `τ ↦ (2b) +ᵥ τ` (`b : ℤ`) leaves
`ballThetaSeries L τ z` identically invariant. -/
theorem ballThetaSeries_vadd_two_int {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    (hint : ∀ v : Fin r → ℤ, ∃ k : ℤ, sigQuad (L v) = (k : ℝ))
    (b : ℤ) (τ : ℍ) (z : Fin d → ℂ) :
    ballThetaSeries L (((2 * b : ℤ) : ℝ) +ᵥ τ) z = ballThetaSeries L τ z := by
  unfold ballThetaSeries
  refine tsum_congr fun v ↦ ?_
  rw [ballThetaTerm_vadd]
  obtain ⟨k, hk⟩ := hint v
  rw [hk]
  have h1 : Complex.exp ((Real.pi : ℂ) * Complex.I * (((2 * b : ℤ) : ℝ) : ℂ) * ((k : ℝ) : ℂ)) =
      1 := by
    have hmul : (Real.pi : ℂ) * Complex.I * (((2 * b : ℤ) : ℝ) : ℂ) * ((k : ℝ) : ℂ) =
        ((b * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, one_mul]

/-- **`U(d, 1)`-Automorphy of `ballThetaSeries` under Lattice-Preserving Unitaries**: if
`g ∈ U(d, 1)` permutes the lattice `L` via a bijection `e : (Fin r → ℤ) ≃ (Fin r → ℤ)`, then
`ballThetaSeries L τ (ballAction g z) = ballThetaSeries L τ z`. -/
theorem ballThetaSeries_ballAction_equiv {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsSigUnitary d g)
    (e : (Fin r → ℤ) ≃ (Fin r → ℤ)) (he : ∀ v : Fin r → ℤ, g *ᵥ L v = L (e v))
    (τ : ℍ) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    ballThetaSeries L τ (ballAction g z) = ballThetaSeries L τ z := by
  unfold ballThetaSeries
  rw [← e.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  rw [← he v, ballThetaTerm_ballAction τ hg hz]

/-- Absolute summability of the norm-`m` special-cycle Fourier shell series
`ballThetaFourierCoeff L m y z` for every coercive lattice `L`, `y > 0`, and `z ∈ B_d`. -/
theorem summable_ballThetaFourierCoeff {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin r → ℤ, c * (∑ j : Fin r, (v j : ℝ) ^ 2) ≤ euclidNormSq (L v))
    (m : ℤ) {y : ℝ} (hy : 0 < y) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    Summable (fun v : Fin r → ℤ ↦
      if sigQuad (L v) = (m : ℝ) then
        Real.exp (-2 * Real.pi * y * (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z))
      else 0) := by
  let τ : ℍ := ⟨(y : ℂ) * Complex.I, by simpa using hy⟩
  have hsum : Summable (fun v : Fin r → ℤ ↦
      Real.exp (Real.pi * (m : ℝ) * y) * ‖ballThetaTerm τ z (L v)‖) :=
    (summable_ballThetaTerm L hc hcoerc τ hz).norm.mul_left _
  refine hsum.of_nonneg_of_le (fun v ↦ ?_) (fun v ↦ ?_)
  · split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · split_ifs with hm
    · rw [norm_ballThetaTerm, show τ.im = y by simp [τ], ballMajorant_eq hz, hm, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      ring_nf
      exact le_rfl
    · exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

private lemma integral_cexp_pi_I_int (k : ℤ) :
    ∫ u in (0 : ℝ)..2, Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ)) =
      if k = 0 then 2 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (u : ℂ))) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using hlin.cexp.div_const c
    have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) volume 0 2 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hc2 : Complex.exp (c * (2 : ℂ)) = 1 := by
      rw [show c * (2 : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by dsimp only [c]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hc2]

/-- **Exact Horizontal Fourier Mode Extraction into Special-Cycle Norm Shells**: for any coercive
lattice `L` with integer Hermitian norms `sigQuad (L v) ∈ ℤ`, every `m : ℤ`, `y > 0`, and `z ∈ B_d`,
`(1 / 2) ∫₀² e^{-π i m u} ballThetaSeries L (u + i y) z du =
  exp(-π m y) * ballThetaFourierCoeff L m y z`. -/
theorem horizIntegral_ballThetaSeries_eq_fourierCoeff {d r : ℕ}
    (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin r → ℤ, c * (∑ j : Fin r, (v j : ℝ) ^ 2) ≤ euclidNormSq (L v))
    (hint : ∀ v : Fin r → ℤ, ∃ k : ℤ, sigQuad (L v) = (k : ℝ))
    (m : ℤ) {y : ℝ} (hy : 0 < y) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    (1 / 2 : ℂ) *
        (∫ u in (0 : ℝ)..2,
          Complex.exp (-(Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ)) *
            ballThetaSeries L ⟨(u : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ z) =
      (Real.exp (-Real.pi * (m : ℝ) * y) : ℂ) * (ballThetaFourierCoeff L m y z : ℂ) := by
  let term : (Fin r → ℤ) → ℝ → ℂ := fun v u ↦
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ)) *
      ballThetaTerm ⟨(u : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ z (L v)
  have hterm_eq : ∀ v : Fin r → ℤ, ∀ u : ℝ,
      term v u =
        (Real.exp (-Real.pi * y * ballMajorant z (L v)) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((sigQuad (L v) : ℂ) - (m : ℂ)) * (u : ℂ)) := by
    intro v u
    dsimp only [term]
    rw [ballThetaTerm_def, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hre : (⟨(u : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ : ℍ).re = u := by simp
    have him : (⟨(u : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ : ℍ).im = y := by simp
    rw [hre, him]
    push_cast
    ring
  have hnorm_term : ∀ v : Fin r → ℤ, ∀ u : ℝ,
      ‖term v u‖ = Real.exp (-Real.pi * y * ballMajorant z (L v)) := fun v u ↦ by
    rw [hterm_eq v u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hphase : ‖Complex.exp ((Real.pi : ℂ) * Complex.I *
        ((sigQuad (L v) : ℂ) - (m : ℂ)) * (u : ℂ))‖ = 1 := by
      rw [show (Real.pi : ℂ) * Complex.I * ((sigQuad (L v) : ℂ) - (m : ℂ)) * (u : ℂ) =
          (((Real.pi * (sigQuad (L v) - (m : ℝ)) * u : ℝ) : ℂ)) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hphase, mul_one]
  obtain ⟨hr0, hr1, hz_le⟩ := ballSqNorm_sqrt_bounds hz
  set r₀ : ℝ := Real.sqrt (ballSqNorm z)
  have hα : 0 < Real.pi * y * ((1 - r₀) / (1 + r₀)) * c :=
    mul_pos (mul_pos (mul_pos Real.pi_pos hy) (div_pos (by linarith) (by linarith))) hc
  let M : (Fin r → ℤ) → ℝ := fun v ↦
    Real.exp (-(Real.pi * y * ((1 - r₀) / (1 + r₀)) * c) * ∑ j : Fin r, (v j : ℝ) ^ 2)
  have hM_sum : Summable M := summable_exp_neg_mul_sum_sq r hα
  have hM_bound : ∀ v : Fin r → ℤ, ∀ u : ℝ, ‖term v u‖ ≤ M v := fun v u ↦ by
    rw [hnorm_term v u]
    have hτ := norm_ballThetaTerm_le_compact L hc hr0 hr1 hy hcoerc
      (τ := ⟨(y : ℂ) * Complex.I, by simpa using hy⟩) (by simp) hz_le v
    rw [norm_ballThetaTerm] at hτ
    simpa [M] using hτ
  have hpt : (fun u : ℝ ↦
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ)) *
        ballThetaSeries L ⟨(u : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ z) =
      fun u : ℝ ↦ ∑' v : Fin r → ℤ, term v u := by
    ext u
    unfold ballThetaSeries
    exact (tsum_mul_left (a := Complex.exp (-(Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ)))).symm
  rw [hpt]
  have hinter :
      ∫ u in (0 : ℝ)..2, (∑' v : Fin r → ℤ, term v u) =
        ∑' v : Fin r → ℤ, ∫ u in (0 : ℝ)..2, term v u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have htsum_set :
        ∫ u in Set.Ioc (0 : ℝ) 2, (∑' v : Fin r → ℤ, term v u) =
          ∑' v : Fin r → ℤ, ∫ u in Set.Ioc (0 : ℝ) 2, term v u := by
      refine integral_tsum (fun v ↦ ?_) ?_
      · have hcont : Continuous (term v) := by
          rw [show term v = fun u : ℝ ↦
              (Real.exp (-Real.pi * y * ballMajorant z (L v)) : ℂ) *
                Complex.exp ((Real.pi : ℂ) * Complex.I *
                  ((sigQuad (L v) : ℂ) - (m : ℂ)) * (u : ℂ)) from funext (hterm_eq v)]
          fun_prop
        exact hcont.aestronglyMeasurable
      · have hmeas_le : ∀ v : Fin r → ℤ,
            ∫⁻ u in Set.Ioc (0 : ℝ) 2, ‖term v u‖ₑ ≤ ENNReal.ofReal (2 * M v) := fun v ↦ by
          have h1 : ∫⁻ u in Set.Ioc (0 : ℝ) 2, ‖term v u‖ₑ ≤
              ∫⁻ _u in Set.Ioc (0 : ℝ) 2, ENNReal.ofReal (M v) :=
            lintegral_mono fun u ↦ by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hM_bound v u)
          calc ∫⁻ u in Set.Ioc (0 : ℝ) 2, ‖term v u‖ₑ
              ≤ ∫⁻ _u in Set.Ioc (0 : ℝ) 2, ENNReal.ofReal (M v) := h1
            _ = ENNReal.ofReal (M v) * volume (Set.Ioc (0 : ℝ) 2) := by
                rw [setLIntegral_const]
            _ = ENNReal.ofReal (2 * M v) := by
                rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        have hsum_enn : (∑' v : Fin r → ℤ, ENNReal.ofReal (2 * M v)) ≠ ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun v ↦ by dsimp [M]; positivity)
            (hM_sum.mul_left 2)]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hsum_enn (tsum_le_tsum hmeas_le)
    rw [htsum_set]
    refine tsum_congr fun v ↦ ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hinter, ← tsum_mul_left, ballThetaFourierCoeff, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  obtain ⟨k, hk⟩ := hint v
  have hfn : term v = fun u : ℝ ↦
      (Real.exp (-Real.pi * y * ballMajorant z (L v)) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((k - m : ℤ) : ℂ) * (u : ℂ)) := by
    ext u
    rw [hterm_eq v u, hk]
    push_cast
    rfl
  rw [hfn, intervalIntegral.integral_const_mul, integral_cexp_pi_I_int (k - m)]
  by_cases hkm : k = m
  · subst hkm
    have hcond : sigQuad (L v) = (k : ℝ) := hk
    simp only [sub_self, ↓reduceIte, hcond]
    rw [ballMajorant_eq hz, hk, ← Complex.ofReal_mul, ← Real.exp_add]
    have hcancel : (1 / 2 : ℂ) * ((Real.exp (-Real.pi * y *
        ((k : ℝ) + 2 * (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z))) : ℂ) * 2) =
        (Real.exp (-Real.pi * y *
          ((k : ℝ) + 2 * (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z))) : ℂ) := by ring
    rw [hcancel]
    congr 2
    ring
  · have hne : k - m ≠ 0 := sub_ne_zero.mpr hkm
    have hcond : sigQuad (L v) ≠ (m : ℝ) := fun heq ↦
      hkm (Int.cast_injective (hk.symm.trans heq))
    simp [hne, hcond]

/-- **Large-`y` Asymptotic Special-Cycle Isolation on `B_d`**: as `y → ∞`, the norm-`m` Fourier
shell `ballThetaFourierCoeff L m y z` converges to the exact special-cycle multiplicity
`∑' v, if sigQuad (L v) = m ∧ sigInner (ballLift z) (L v) = 0 then 1 else 0` counting lattice
vectors of norm `m` whose special divisor `Z(L v)` passes through `z`. -/
theorem tendsto_ballThetaFourierCoeff_atTop {d r : ℕ}
    (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin r → ℤ, c * (∑ j : Fin r, (v j : ℝ) ^ 2) ≤ euclidNormSq (L v))
    (m : ℤ) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    Tendsto (fun y : ℝ ↦ ballThetaFourierCoeff L m y z) atTop
      (𝓝 (∑' v : Fin r → ℤ,
        if sigQuad (L v) = (m : ℝ) ∧ sigInner (ballLift z) (L v) = 0 then (1 : ℝ) else 0)) := by
  let g : (Fin r → ℤ) → ℝ := fun v ↦
    if sigQuad (L v) = (m : ℝ) then
      Real.exp (-2 * Real.pi * 1 * (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z))
    else 0
  have hg_sum : Summable g := summable_ballThetaFourierCoeff L hc hcoerc m one_pos hz
  refine tendsto_tsum_of_dominated_convergence hg_sum (fun v ↦ ?_) ?_
  · by_cases hm : sigQuad (L v) = (m : ℝ)
    · by_cases horth : sigInner (ballLift z) (L v) = 0
      · simp only [hm, horth, and_self, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_div,
          mul_zero, Real.exp_zero]
        exact tendsto_const_nhds
      · simp only [hm, horth, and_false, ↓reduceIte]
        have hpos : 0 < 2 * Real.pi * (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z) :=
          mul_pos (mul_pos two_pos Real.pi_pos)
            (div_pos (sq_pos_of_pos (norm_pos_iff.mpr horth))
              ((isInUnitBall_iff_ballBoundaryGap_pos z).mp hz))
        refine Real.tendsto_exp_atBot.comp ?_
        have hfn : (fun y : ℝ ↦ -2 * Real.pi * y *
            (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z)) =
            fun y : ℝ ↦ (-(2 * Real.pi *
              (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z))) * y :=
          funext fun y ↦ by ring
        rw [hfn]
        exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
    · simp only [hm, false_and, ↓reduceIte]
      exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy v
    dsimp only [g]
    split_ifs with hm
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hgap : 0 < ballBoundaryGap z := (isInUnitBall_iff_ballBoundaryGap_pos z).mp hz
      have hterm : 0 ≤ 2 * Real.pi * (‖sigInner (ballLift z) (L v)‖ ^ 2 / ballBoundaryGap z) :=
        mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (div_nonneg (sq_nonneg _) hgap.le)
      nlinarith
    · simp

end LatticeThetaSeries

/-! ### Section 4: Closed Concrete Non-Vacuity Witness on `B_2` (`U(2, 1)`) -/

section ConcreteWitnesses

/-- Closed `0`-binder non-vacuity witness on the Picard complex 2-ball `B_2` (`U(2, 1)`):
verifies ball membership of `z₀ = (1/2, 0)`, sharp spectral majorant bounds at `r = 1/2`,
`stdHermLattice 2` coercivity and integrality, absolute convergence and continuity of
`ballThetaSeries (stdHermLattice 2) UpperHalfPlane.I` at `z₀`, and unipotent period-`2`
invariance. -/
private theorem unitaryBallTheta_witness :
    let z₀ : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), 0]
    IsInUnitBall z₀ ∧
      ballBoundaryGap z₀ = 3 / 4 ∧
      (1 / 3 : ℝ) * euclidNormSq (stdPosVec (0 : Fin 2)) ≤
        ballMajorant z₀ (stdPosVec (0 : Fin 2)) ∧
      Summable (fun v : Fin 6 → ℤ ↦
        ballThetaTerm UpperHalfPlane.I z₀ (stdHermLattice 2 v)) ∧
      ContinuousAt (ballThetaSeries (stdHermLattice 2) UpperHalfPlane.I) z₀ ∧
      ballThetaSeries (stdHermLattice 2) ((2 : ℝ) +ᵥ UpperHalfPlane.I) z₀ =
        ballThetaSeries (stdHermLattice 2) UpperHalfPlane.I z₀ := by
  intro z₀
  have hsq : ballSqNorm z₀ = 1 / 4 := by
    rw [ballSqNorm_def, Fin.sum_univ_two]
    simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hz₀ : IsInUnitBall z₀ := by
    rw [isInUnitBall_iff, hsq]
    norm_num
  have hgap : ballBoundaryGap z₀ = 3 / 4 := by
    rw [ballBoundaryGap_def, hsq]
    norm_num
  have hspec := (ballMajorant_spectral_bounds (r := 1 / 2) (by norm_num) (by norm_num)
    (by rw [hsq]; norm_num) (stdPosVec (0 : Fin 2))).1
  have hspec' : (1 / 3 : ℝ) * euclidNormSq (stdPosVec (0 : Fin 2)) ≤
      ballMajorant z₀ (stdPosVec (0 : Fin 2)) := by
    norm_num at hspec
    exact hspec
  have hcoerc : ∀ v : Fin 6 → ℤ,
      (1 : ℝ) * (∑ j : Fin 6, (v j : ℝ) ^ 2) ≤ euclidNormSq (stdHermLattice 2 v) := fun v ↦ by
    rw [one_mul, euclidNormSq_stdHermLattice]
  have hsum := summable_ballThetaTerm (stdHermLattice 2) one_pos hcoerc UpperHalfPlane.I hz₀
  have hcont := continuousAt_ballThetaSeries (stdHermLattice 2) one_pos hcoerc UpperHalfPlane.I hz₀
  have hper := ballThetaSeries_vadd_two_int (stdHermLattice 2)
    (exists_int_sigQuad_stdHermLattice 2) 1 UpperHalfPlane.I z₀
  simp only [mul_one, Int.cast_ofNat] at hper
  exact ⟨hz₀, hgap, hspec', hsum, hcont, hper⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallTheta
