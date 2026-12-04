module

public import PaperLib.Probability.LogSobolev.HolleyStroock
public import PaperLib.Probability.LogSobolev.Herbst

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Otto–Reznikoff Matrix Algebra, Transport–Covariance, and Lipschitz-Tilt Bounds

This module provides the linear-algebraic and analytic core for the Otto–Reznikoff global
logarithmic Sobolev theorem (`PaperLib.Probability.LogSobolev.OttoReznikoff`):

1. **Otto–Reznikoff matrix and symmetric M-matrix sweep algebra** (`Matrix.ottoReznikoff`,
   `Matrix.sweepStepVec`): whenever a symmetric matrix `A : Matrix ι ι ℝ` has positive diagonal,
   nonpositive off-diagonal entries, and positive definite lower bound `c • 1 ≤ A` (`0 < c`),
   `A⁻¹` is entrywise nonnegative, `u ⬝ᵥ A⁻¹ *ᵥ u ≤ c⁻¹ * (u ⬝ᵥ u)`, the
   single-site Gauss–Seidel sweep step `Matrix.sweepStepVec` satisfies the identity
   `(sweepStepVec A i u) ⬝ᵥ A⁻¹ *ᵥ (sweepStepVec A i u) + (u i) ^ 2 / A i i =`
   `u ⬝ᵥ A⁻¹ *ᵥ u`, and cyclic sweeps converge coordinatewise to `0`.
2. **Transport–covariance and Lipschitz-tilt bounds**: combining `LogSobolevInequality` with
   Herbst's sub-Gaussian integrability (`Herbst.lean`) and Kantorovich–Rubinstein duality yields
   extension of `LogSobolevInequality` to bounded `C¹` functions with bounded derivatives, the
   covariance inequality
   `‖∫ g • φ dμ - (∫ g dμ) • ∫ φ dμ‖` ≤
   `K * √(2 * C * (∫ g dμ) * μ.entropy g)`,
   the Lipschitz-tilt KL bound `klDiv (μ.tilted ψ) μ ≤ C * L² / 2`, and the Wasserstein shift
   bound `W₁(μ.tilted ψ, μ) ≤ C * L`.

## Main declarations

* `Matrix.ottoReznikoff`, `Matrix.ottoReznikoff_def`, `Matrix.ottoReznikoff_apply_self`,
  `Matrix.ottoReznikoff_apply_ne`, `Matrix.isHermitian_ottoReznikoff`,
  `Matrix.posSemidef_ottoReznikoff_sub_smul_one_of_rowSum_le`,
  `Matrix.smul_one_le_ottoReznikoff_of_rowSum_le`.
* `Matrix.sweepStepVec`, `Matrix.sweepStepVec_def`, `Matrix.sweepStepVec_apply_self`,
  `Matrix.sweepStepVec_apply_ne`, `Matrix.sweepStepVec_nonneg`,
  `Matrix.le_dotProduct_mulVec_of_smul_one_le`, `Matrix.isUnit_det_of_le_dotProduct_mulVec`,
  `Matrix.dotProduct_inv_mulVec_le_of_le_dotProduct_mulVec`,
  `Matrix.nonneg_inv_apply_of_nonpos_offDiag`, `Matrix.dotProduct_inv_mulVec_mono`,
  `Matrix.sweepStepVec_dotProduct_inv_eq`, `Matrix.tendsto_zero_of_sweep_bound`.
* `MeasureTheory.Measure.LogSobolevInequality.apply_of_contDiff_one_of_bdd`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_integral_mul_sub_le`,
  `MeasureTheory.Measure.LogSobolevInequality.norm_integral_smul_sub_le`,
  `MeasureTheory.Measure.LogSobolevInequality.klDiv_tilted_le`,
  `MeasureTheory.Measure.LogSobolevInequality.wassersteinEDist_tilted_le`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Convolution ENNReal Matrix MatrixOrder NNReal Topology

/-! ### Part 1: Otto–Reznikoff matrix, M-matrix inverse positivity, and sweep algebra -/

namespace Matrix

section OttoReznikoffMatrix

/-- The Otto–Reznikoff interaction matrix with diagonal `lam i` and off-diagonal entries
`-(β * κ i j)` (`i ≠ j`). -/
@[expose] def ottoReznikoff {ι : Type*} [DecidableEq ι] (β : ℝ) (lam : ι → ℝ)
    (κ : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then lam i else -(β * κ i j)

/-- Definitional unfolding of `Matrix.ottoReznikoff`. -/
theorem ottoReznikoff_def {ι : Type*} [DecidableEq ι] (β : ℝ) (lam : ι → ℝ)
    (κ : ι → ι → ℝ) :
    ottoReznikoff β lam κ = Matrix.of fun i j ↦ if i = j then lam i else -(β * κ i j) := rfl

/-- Diagonal evaluation of `Matrix.ottoReznikoff`. -/
@[simp, grind =]
theorem ottoReznikoff_apply_self {ι : Type*} [DecidableEq ι] (β : ℝ) (lam : ι → ℝ)
    (κ : ι → ι → ℝ) (i : ι) : ottoReznikoff β lam κ i i = lam i := by
  simp [ottoReznikoff_def]

/-- Off-diagonal evaluation of `Matrix.ottoReznikoff`. -/
@[simp, grind =]
theorem ottoReznikoff_apply_ne {ι : Type*} [DecidableEq ι] (β : ℝ) (lam : ι → ℝ)
    (κ : ι → ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ottoReznikoff β lam κ i j = -(β * κ i j) := by
  simp [ottoReznikoff_def, hij]

/-- Symmetry of `Matrix.ottoReznikoff` when `κ` is symmetric. -/
theorem isHermitian_ottoReznikoff {ι : Type*} [DecidableEq ι] (β : ℝ) (lam : ι → ℝ)
    {κ : ι → ι → ℝ} (hκ : ∀ i j, κ i j = κ j i) :
    (ottoReznikoff β lam κ).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, hκ j i]

/-- **Gershgorin PSD spectral margin for `Matrix.ottoReznikoff`**. -/
theorem posSemidef_ottoReznikoff_sub_smul_one_of_rowSum_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {β c : ℝ} {lam : ι → ℝ} {κ : ι → ι → ℝ}
    (hκ : ∀ i j, κ i j = κ j i)
    (hrow : ∀ i : ι, c + ∑ j ∈ Finset.univ.erase i, |β * κ i j| ≤ lam i) :
    (ottoReznikoff β lam κ - c • (1 : Matrix ι ι ℝ)).PosSemidef := by
  refine (isHermitian_ottoReznikoff β lam hκ).posSemidef_sub_smul_one_of_rowSum_le fun i ↦ ?_
  rw [ottoReznikoff_apply_self, Finset.sum_congr rfl fun j hj ↦ by
    rw [ottoReznikoff_apply_ne _ _ _ (Finset.ne_of_mem_erase hj).symm, abs_neg]]
  exact hrow i

/-- **Gershgorin Loewner bound** `c • 1 ≤ Matrix.ottoReznikoff β lam κ`. -/
theorem smul_one_le_ottoReznikoff_of_rowSum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β c : ℝ} {lam : ι → ℝ} {κ : ι → ι → ℝ} (hκ : ∀ i j, κ i j = κ j i)
    (hrow : ∀ i : ι, c + ∑ j ∈ Finset.univ.erase i, |β * κ i j| ≤ lam i) :
    c • (1 : Matrix ι ι ℝ) ≤ ottoReznikoff β lam κ :=
  Matrix.le_iff.mpr (posSemidef_ottoReznikoff_sub_smul_one_of_rowSum_le hκ hrow)

end OttoReznikoffMatrix

section SweepStepVec

variable {ι : Type*} [DecidableEq ι]

/-- Single-site Gauss–Seidel sweep linear operator on `ι → ℝ` associated with
`A : Matrix ι ι ℝ` at coordinate `i`: sets entry `i` to `0` and replaces `u j` (`j ≠ i`) by
`u j - (A j i / A i i) * u i`. -/
@[expose] def sweepStepVec (A : Matrix ι ι ℝ) (i : ι) (u : ι → ℝ) : ι → ℝ :=
  fun j ↦ if j = i then 0 else u j - (A j i / A i i) * u i

/-- Definitional unfolding of `Matrix.sweepStepVec`. -/
theorem sweepStepVec_def (A : Matrix ι ι ℝ) (i : ι) (u : ι → ℝ) :
    sweepStepVec A i u = fun j ↦ if j = i then 0 else u j - (A j i / A i i) * u i := rfl

/-- Evaluation of `Matrix.sweepStepVec` at the updated coordinate `i`. -/
@[simp, grind =]
theorem sweepStepVec_apply_self (A : Matrix ι ι ℝ) (i : ι) (u : ι → ℝ) :
    sweepStepVec A i u i = 0 := by
  simp [sweepStepVec_def]

/-- Evaluation of `Matrix.sweepStepVec` at a coordinate `j ≠ i`. -/
@[simp, grind =]
theorem sweepStepVec_apply_ne (A : Matrix ι ι ℝ) {i j : ι} (hji : j ≠ i) (u : ι → ℝ) :
    sweepStepVec A i u j = u j - (A j i / A i i) * u i := by
  simp [sweepStepVec_def, hji]

/-- Nonnegativity preservation of `Matrix.sweepStepVec` when `A i i > 0` and `A j i ≤ 0`
for `j ≠ i`. -/
theorem sweepStepVec_nonneg {A : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < A i i)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {i : ι} {u : ι → ℝ} (hu : ∀ j, 0 ≤ u j)
    (j : ι) :
    0 ≤ sweepStepVec A i u j := by
  by_cases hji : j = i
  · subst hji; simp
  · rw [sweepStepVec_apply_ne A hji, sub_eq_add_neg, neg_mul_eq_neg_mul, ← neg_div]
    exact add_nonneg (hu j) (mul_nonneg (div_nonneg (neg_nonneg.mpr (hoff j i hji))
      (hdiag i).le) (hu i))

end SweepStepVec

section MMatrixSweep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extracting `c * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z` from `c • 1 ≤ A`. -/
theorem le_dotProduct_mulVec_of_smul_one_le {A : Matrix ι ι ℝ} {c : ℝ}
    (hA : c • (1 : Matrix ι ι ℝ) ≤ A) (z : ι → ℝ) :
    c * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z := by
  have hpsd := (Matrix.le_iff.mp hA).dotProduct_mulVec_nonneg z
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
  exact hpsd

/-- A matrix satisfying `c * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z` for `0 < c` has a unit
determinant. -/
theorem isUnit_det_of_le_dotProduct_mulVec {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hpd : ∀ z : ι → ℝ, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z) : IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hzero : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hle : c * ((u - v) ⬝ᵥ (u - v)) ≤ 0 := by simpa [hzero] using hpd (u - v)
  have hdot : (u - v) ⬝ᵥ (u - v) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hc)
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  have hsq : ∀ i, (u i - v i) * (u i - v i) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp hdot i (Finset.mem_univ i)
  ext i
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (hsq i))

/-- Upper quadratic-form bound for the inverse:
`u ⬝ᵥ A⁻¹ *ᵥ u ≤ c⁻¹ * (u ⬝ᵥ u)`. -/
theorem dotProduct_inv_mulVec_le_of_le_dotProduct_mulVec {A : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 < c) (hpd : ∀ z : ι → ℝ, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z)
    (u : ι → ℝ) :
    u ⬝ᵥ A⁻¹ *ᵥ u ≤ c⁻¹ * (u ⬝ᵥ u) := by
  have hdet := isUnit_det_of_le_dotProduct_mulVec hc hpd
  let z : ι → ℝ := A⁻¹ *ᵥ u
  have hAz : A *ᵥ z = u := by
    dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hcz : c * (z ⬝ᵥ z) ≤ u ⬝ᵥ z := by
    calc c * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z := hpd z
      _ = z ⬝ᵥ u := by rw [hAz]
      _ = u ⬝ᵥ z := dotProduct_comm z u
  have hnn : 0 ≤ u ⬝ᵥ z :=
    (mul_nonneg hc.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i))).trans hcz
  have hcs : (u ⬝ᵥ z) ^ 2 ≤ (u ⬝ᵥ u) * (z ⬝ᵥ z) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u z
  rcases hnn.eq_or_lt with h0 | hpos
  · change u ⬝ᵥ z ≤ c⁻¹ * (u ⬝ᵥ u)
    rw [← h0]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  · have hmul : c * (u ⬝ᵥ z) ^ 2 ≤ (u ⬝ᵥ u) * (u ⬝ᵥ z) := by
      calc c * (u ⬝ᵥ z) ^ 2
          ≤ c * ((u ⬝ᵥ u) * (z ⬝ᵥ z)) := mul_le_mul_of_nonneg_left hcs hc.le
        _ = (u ⬝ᵥ u) * (c * (z ⬝ᵥ z)) := by ring
        _ ≤ (u ⬝ᵥ u) * (u ⬝ᵥ z) := mul_le_mul_of_nonneg_left hcz
            (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    have hle' : (u ⬝ᵥ z) * c ≤ u ⬝ᵥ u := by nlinarith
    exact (le_inv_mul_iff₀' hc).mpr hle'

/-- **M-matrix inverse nonnegativity**: if `A` has nonpositive off-diagonal entries and
`c * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z` (`0 < c`), then every entry of `A⁻¹` is nonnegative. -/
theorem nonneg_inv_apply_of_nonpos_offDiag {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hpd : ∀ z : ι → ℝ, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (i j : ι) : 0 ≤ A⁻¹ i j := by
  have hdet := isUnit_det_of_le_dotProduct_mulVec hc hpd
  let z : ι → ℝ := fun k ↦ A⁻¹ k j
  let zp : ι → ℝ := fun k ↦ max (z k) 0
  let zn : ι → ℝ := fun k ↦ max (-z k) 0
  have hz_eq : z = zp - zn := funext fun k ↦ by
    dsimp [zp, zn]; rcases le_total 0 (z k) with h | h <;> simp [h]
  have hAz (k : ι) : (A *ᵥ z) k = if k = j then 1 else 0 := by
    have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv A hdet) k) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, z] using hmul
  have hzn_nn : 0 ≤ zn ⬝ᵥ (A *ᵥ z) := Finset.sum_nonneg fun k _ ↦ by
    refine mul_nonneg (le_max_right _ _) ?_
    rw [hAz k]; split_ifs <;> norm_num
  have hcross : zn ⬝ᵥ (A *ᵥ zp) ≤ 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦ ?_
    by_cases hab : a = b
    · subst hab
      have h0 : zn a * zp a = 0 := by
        dsimp [zn, zp]; rcases le_total 0 (z a) with h | h <;> simp [h]
      have heq : zn a * (A a a * zp a) = (zn a * zp a) * A a a := by ring
      rw [heq, h0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
        (mul_nonpos_of_nonpos_of_nonneg (hoff a b hab) (le_max_right _ _))
  have hzn_pd : c * (zn ⬝ᵥ zn) ≤ zn ⬝ᵥ (A *ᵥ zn) := hpd zn
  have heq : zn ⬝ᵥ (A *ᵥ z) = zn ⬝ᵥ (A *ᵥ zp) - zn ⬝ᵥ (A *ᵥ zn) := by
    rw [hz_eq, Matrix.mulVec_sub, dotProduct_sub]
  have hzn_dot0 : zn ⬝ᵥ zn = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)
    nlinarith
  have hzn0 : zn i = 0 := by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (zn k)).mp
      hzn_dot0 i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hsq
  by_contra hlt
  push Not at hlt
  have : zn i = -z i := max_eq_left (neg_nonneg.mpr hlt.le)
  linarith

/-- Monotonicity of `u ↦ u ⬝ᵥ A⁻¹ *ᵥ u` on coordinatewise-nonnegative vectors when
`0 ≤ A⁻¹`. -/
theorem dotProduct_inv_mulVec_mono {A : Matrix ι ι ℝ} (hinv : ∀ i j, 0 ≤ A⁻¹ i j)
    {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) :
    u ⬝ᵥ A⁻¹ *ᵥ u ≤ v ⬝ᵥ A⁻¹ *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hvj : 0 ≤ v j := (hu j).trans (huv j)
  have h1 : u i * (A⁻¹ i j * u j) ≤ u i * (A⁻¹ i j * v j) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (huv j) (hinv i j)) (hu i)
  have h2 : u i * (A⁻¹ i j * v j) ≤ v i * (A⁻¹ i j * v j) :=
    mul_le_mul_of_nonneg_right (huv i) (mul_nonneg (hinv i j) hvj)
  exact h1.trans h2

/-- **Exact Gauss–Seidel sweep algebraic identity**: for symmetric invertible `A` with
`A i i ≠ 0`,
`sweepStepVec A i u ⬝ᵥ A⁻¹ *ᵥ sweepStepVec A i u + u i ^ 2 / A i i =`
`u ⬝ᵥ A⁻¹ *ᵥ u`. -/
theorem sweepStepVec_dotProduct_inv_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hdet : IsUnit A.det) {i : ι} (hii : A i i ≠ 0) (u : ι → ℝ) :
    sweepStepVec A i u ⬝ᵥ A⁻¹ *ᵥ sweepStepVec A i u + u i ^ 2 / A i i =
      u ⬝ᵥ A⁻¹ *ᵥ u := by
  let v : ι → ℝ := Pi.single i (u i / A i i)
  have hw_eq : sweepStepVec A i u = u - A *ᵥ v := by
    ext j
    have hAv : (A *ᵥ v) j = A j i * (u i / A i i) := by
      simp [Matrix.mulVec, dotProduct, v, Pi.single_apply]
    by_cases hji : j = i
    · subst hji
      rw [sweepStepVec_apply_self, Pi.sub_apply, hAv, mul_div_cancel₀ _ hii, sub_self]
    · rw [sweepStepVec_apply_ne A hji, Pi.sub_apply, hAv]
      ring
  have hAinvAv : A⁻¹ *ᵥ (A *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  have hAAinvu : A *ᵥ (A⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hsym : Aᵀ = A := by simpa using hA.eq
  have hcross : (A *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ u) = u ⬝ᵥ v := by
    rw [← Matrix.vecMul_transpose, hsym, ← Matrix.dotProduct_mulVec, hAAinvu, dotProduct_comm]
  have huv : u ⬝ᵥ v = u i ^ 2 / A i i := by
    simp [dotProduct, v, Pi.single_apply]; ring
  have hvAv : (A *ᵥ v) ⬝ᵥ v = u i ^ 2 / A i i := by
    simp [dotProduct, Matrix.mulVec, v, Pi.single_apply]
    field_simp [hii]
  rw [hw_eq, Matrix.mulVec_sub, hAinvAv, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    hcross, huv, hvAv]
  ring

/-- **Cyclic sweep convergence**: if a sequence `u : ℕ → Fin N → ℝ` (`0 < N`) of
nonnegative vectors satisfies `u (k + 1) ⟨k % N, _⟩ = 0` and
`u (k + 1) j ≤ sweepStepVec A ⟨k % N, _⟩ (u k) j` for a symmetric positive-definite M-matrix
`A`, then the cumulative step energy is bounded by `u 0 ⬝ᵥ A⁻¹ *ᵥ u 0` and every coordinate
`u k j` converges to `0`. -/
theorem tendsto_zero_of_sweep_bound {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ z, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z)
    (hdiag : ∀ i, 0 < A i i) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    {u : ℕ → Fin N → ℝ} (hu_nn : ∀ k j, 0 ≤ u k j)
    (hu_zero : ∀ k : ℕ, u (k + 1) ⟨k % N, Nat.mod_lt k hN⟩ = 0)
    (hu_step : ∀ k j, u (k + 1) j ≤ sweepStepVec A ⟨k % N, Nat.mod_lt k hN⟩ (u k) j) :
    (∀ M : ℕ, ∑ k ∈ Finset.range M,
        u k ⟨k % N, Nat.mod_lt k hN⟩ ^ 2 /
          A ⟨k % N, Nat.mod_lt k hN⟩ ⟨k % N, Nat.mod_lt k hN⟩ ≤
        u 0 ⬝ᵥ A⁻¹ *ᵥ u 0) ∧
      ∀ j : Fin N, Tendsto (fun k ↦ u k j) atTop (𝓝 0) := by
  have hdet := isUnit_det_of_le_dotProduct_mulVec hc hpd
  have hinv := nonneg_inv_apply_of_nonpos_offDiag hc hpd hoff
  let Q : (Fin N → ℝ) → ℝ := fun w ↦ w ⬝ᵥ A⁻¹ *ᵥ w
  have hQ_nn (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j) : 0 ≤ Q w :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i)
      (show 0 ≤ ∑ j, A⁻¹ i j * w j from
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv i j) (hw j))
  have hQ_step (k : ℕ) :
      Q (u (k + 1)) +
        u k ⟨k % N, Nat.mod_lt k hN⟩ ^ 2 /
          A ⟨k % N, Nat.mod_lt k hN⟩ ⟨k % N, Nat.mod_lt k hN⟩ ≤
        Q (u k) := by
    let ik : Fin N := ⟨k % N, Nat.mod_lt k hN⟩
    have hmono : Q (u (k + 1)) ≤ Q (sweepStepVec A ik (u k)) :=
      dotProduct_inv_mulVec_mono hinv (hu_nn (k + 1)) (hu_step k)
    calc Q (u (k + 1)) + u k ik ^ 2 / A ik ik
        ≤ Q (sweepStepVec A ik (u k)) + u k ik ^ 2 / A ik ik := add_le_add hmono le_rfl
      _ = Q (u k) := sweepStepVec_dotProduct_inv_eq hA hdet (hdiag ik).ne' (u k)
  have hsum_le (M : ℕ) :
      (∑ k ∈ Finset.range M,
        u k ⟨k % N, Nat.mod_lt k hN⟩ ^ 2 /
          A ⟨k % N, Nat.mod_lt k hN⟩ ⟨k % N, Nat.mod_lt k hN⟩) +
        Q (u M) ≤ Q (u 0) := by
    induction M with
    | zero => simp [Q]
    | succ M ih =>
        rw [Finset.sum_range_succ]
        linarith [hQ_step M]
  have hbound (M : ℕ) :
      ∑ k ∈ Finset.range M,
        u k ⟨k % N, Nat.mod_lt k hN⟩ ^ 2 /
          A ⟨k % N, Nat.mod_lt k hN⟩ ⟨k % N, Nat.mod_lt k hN⟩ ≤
        Q (u 0) :=
    le_trans (le_add_of_nonneg_right (hQ_nn (u M) (hu_nn M))) (hsum_le M)
  refine ⟨hbound, fun j ↦ ?_⟩
  let lamMax : ℝ := Finset.univ.sup' ⟨j, Finset.mem_univ j⟩ (fun i ↦ A i i)
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le (hdiag j) (Finset.le_sup' (fun i ↦ A i i) (Finset.mem_univ j))
  have hA_le_lamMax (i : Fin N) : A i i ≤ lamMax :=
    Finset.le_sup' (fun i ↦ A i i) (Finset.mem_univ i)
  have hsummable : Summable (fun k : ℕ ↦
      u k ⟨k % N, Nat.mod_lt k hN⟩ ^ 2 /
        A ⟨k % N, Nat.mod_lt k hN⟩ ⟨k % N, Nat.mod_lt k hN⟩) :=
    summable_of_sum_range_le
      (fun k ↦ div_nonneg (sq_nonneg _) (hdiag ⟨k % N, Nat.mod_lt k hN⟩).le) hbound
  have htend_sq_div : Tendsto (fun k : ℕ ↦
      u k ⟨k % N, Nat.mod_lt k hN⟩ ^ 2 /
        A ⟨k % N, Nat.mod_lt k hN⟩ ⟨k % N, Nat.mod_lt k hN⟩)
      atTop (𝓝 0) := hsummable.tendsto_atTop_zero
  have htend_sq :
      Tendsto (fun k : ℕ ↦ u k ⟨k % N, Nat.mod_lt k hN⟩ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using htend_sq_div.const_mul lamMax)
    let ik : Fin N := ⟨k % N, Nat.mod_lt k hN⟩
    have h1 := mul_le_mul_of_nonneg_left (hA_le_lamMax ik)
      (div_nonneg (sq_nonneg (u k ik)) (hdiag ik).le)
    rw [div_mul_cancel₀ _ (hdiag ik).ne'] at h1
    simpa [mul_comm] using h1
  have htend_diag : Tendsto (fun k : ℕ ↦ u k ⟨k % N, Nat.mod_lt k hN⟩) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (hu_nn k _)
  let Cstep : ℝ :=
    Finset.univ.sup' ⟨j, Finset.mem_univ j⟩ fun a ↦
      Finset.univ.sup' ⟨j, Finset.mem_univ j⟩ fun b ↦ |A a b / A b b|
  have hCstep_nonneg : 0 ≤ Cstep :=
    le_trans (abs_nonneg _) (le_trans (Finset.le_sup' (fun b ↦ |A j b / A b b|)
      (Finset.mem_univ j)) (Finset.le_sup' (fun a ↦ Finset.univ.sup' ⟨j, Finset.mem_univ j⟩
      fun b ↦ |A a b / A b b|) (Finset.mem_univ j)))
  have hstep_le (k : ℕ) : u (k + 1) j ≤ u k j + Cstep * u k ⟨k % N, Nat.mod_lt k hN⟩ := by
    let ik : Fin N := ⟨k % N, Nat.mod_lt k hN⟩
    by_cases hj : j = ik
    · have hz : u (k + 1) j = 0 := hj ▸ hu_zero k
      rw [hz]
      exact add_nonneg (hu_nn k j) (mul_nonneg hCstep_nonneg (hu_nn k ik))
    · refine (hu_step k j).trans ?_
      rw [sweepStepVec_apply_ne A hj, sub_eq_add_neg, neg_mul_eq_neg_mul]
      have hC : -(A j ik / A ik ik) ≤ Cstep :=
        (le_abs_self _).trans ((abs_neg _).le.trans (le_trans
          (Finset.le_sup' (fun b ↦ |A j b / A b b|) (Finset.mem_univ ik))
          (Finset.le_sup' (f := fun a ↦ Finset.univ.sup' ⟨j, Finset.mem_univ j⟩
            fun b ↦ |A a b / A b b|) (Finset.mem_univ j))))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hC (hu_nn k ik))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / ((N : ℝ) * (Cstep + 2)) := div_pos hε (by positivity)
  obtain ⟨K₀, hK₀⟩ :=
    Metric.tendsto_atTop.mp htend_diag (ε / ((N : ℝ) * (Cstep + 2))) hδ
  refine ⟨K₀ + N, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (Nat.le_add_left N K₀).trans hn
  let m : ℕ := n - 1
  let r : ℕ := m % N
  let s : ℕ := if j.val ≤ r then (m / N) * N + j.val else (m / N - 1) * N + j.val
  have hm_eq : (m / N) * N + r = m := by
    rw [mul_comm]; exact Nat.div_add_mod m N
  have hr : r < N := Nat.mod_lt m hN
  have hs_le_m : s ≤ m := by
    dsimp [s]
    split_ifs with hjr
    · omega
    · have hm_pos : N ≤ m := by
        by_contra hlt
        have : m / N = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_le hlt)
        rw [this, zero_mul, zero_add] at hm_eq
        omega
      have hdiv : 1 ≤ m / N := Nat.div_pos hm_pos hN
      have hmul : (m / N - 1) * N = (m / N) * N - N := by
        rw [Nat.sub_mul, one_mul]
      omega
  have hs_ge : n - N ≤ s := by
    dsimp [s]
    split_ifs with hjr
    · omega
    · have hm_pos : N ≤ m := by
        by_contra hlt
        have : m / N = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_le hlt)
        rw [this, zero_mul, zero_add] at hm_eq
        omega
      have hmul : (m / N - 1) * N = (m / N) * N - N := by
        rw [Nat.sub_mul, one_mul]
      omega
  have hs_mod : s % N = j.val := by
    dsimp [s]
    split_ifs <;> rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hs_zero : u (s + 1) j = 0 := by
    have hidx : (⟨s % N, Nat.mod_lt s hN⟩ : Fin N) = j := Fin.ext hs_mod
    simpa [hidx] using hu_zero s
  have hsum_step (t : ℕ) (ht : s + 1 ≤ t) :
      u t j ≤ ∑ k ∈ Finset.Ico (s + 1) t, Cstep * u k ⟨k % N, Nat.mod_lt k hN⟩ := by
    induction t with
    | zero => omega
    | succ t ih =>
        rcases eq_or_lt_of_le ht with hst | hst
        · rw [← hst, hs_zero]; simp
        · have ht1 : s + 1 ≤ t := Nat.lt_succ_iff.mp hst
          rw [Finset.sum_Ico_succ_top ht1]
          exact (hstep_le t).trans (add_le_add (ih ht1) le_rfl)
  have hn_gt : s + 1 ≤ n := by omega
  have hbound_n :
      u n j ≤ ∑ k ∈ Finset.Ico (s + 1) n, Cstep * u k ⟨k % N, Nat.mod_lt k hN⟩ :=
    hsum_step n hn_gt
  have hterm_le : ∀ k ∈ Finset.Ico (s + 1) n,
      Cstep * u k ⟨k % N, Nat.mod_lt k hN⟩ ≤
        (Cstep + 1) * (ε / ((N : ℝ) * (Cstep + 2))) := by
    intro k hk
    have hk_ge : K₀ ≤ k := by
      have hk1 : s + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      omega
    have hlt := hK₀ k hk_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn k _)] at hlt
    exact (mul_le_mul_of_nonneg_left hlt.le hCstep_nonneg).trans
      (mul_le_mul_of_nonneg_right (by linarith) hδ.le)
  have hcard : (Finset.Ico (s + 1) n).card ≤ N := by
    rw [Nat.card_Ico]; omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn n j)]
  calc u n j
      ≤ ∑ k ∈ Finset.Ico (s + 1) n, Cstep * u k ⟨k % N, Nat.mod_lt k hN⟩ := hbound_n
    _ ≤ ∑ _k ∈ Finset.Ico (s + 1) n, (Cstep + 1) * (ε / ((N : ℝ) * (Cstep + 2))) :=
        Finset.sum_le_sum hterm_le
    _ = ((Finset.Ico (s + 1) n).card : ℝ) *
          ((Cstep + 1) * (ε / ((N : ℝ) * (Cstep + 2)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * ((Cstep + 1) * (ε / ((N : ℝ) * (Cstep + 2)))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = ((Cstep + 1) / (Cstep + 2)) * ε := by
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have hCne : Cstep + 2 ≠ 0 := by linarith
        field_simp [hNne, hCne]
    _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hε
    _ = ε := one_mul ε

end MMatrixSweep

end Matrix

/-! ### Part 2: `C¹` LSI extension, transport–covariance, and Lipschitz-tilt bounds -/

namespace MeasureTheory.Measure

section C1AndTransportCovariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Extension of `LogSobolevInequality` to bounded `C¹` functions with bounded gradient** on a
finite-dimensional real Borel normed space, proved by `ContDiffBump` mollification and bounded
dominated convergence. -/
theorem LogSobolevInequality.apply_of_contDiff_one_of_bdd {μ : Measure E} [IsProbabilityMeasure μ]
    {C : ℝ} (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {M B : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B) :
    μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hB0 : 0 ≤ B := (norm_nonneg (fderiv ℝ f 0)).trans (hB 0)
  let μh : Measure E := Measure.addHaar
  let φ (n : ℕ) : ContDiffBump (0 : E) :=
    ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity, by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact inv_strictAnti₀ (by positivity) (by linarith)⟩
  let fn (n : ℕ) : E → ℝ := (φ n).normed μh ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μh] f
  have hfn_cinf (n : ℕ) : ContDiff ℝ ∞ (fn n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((φ n).contDiff_normed (n := (⊤ : ℕ∞))) hf.continuous.locallyIntegrable
  have hfn_eq (n : ℕ) (x : E) : fn n x = ∫ y, (φ n).normed μh y * f (x - y) ∂μh := by
    simp [fn, convolution_def]
  have hfn_bdd (n : ℕ) (x : E) : |fn n x| ≤ M := by
    have hint : Integrable (fun y ↦ (φ n).normed μh y • f (x - y)) μh := by
      refine ((φ n).integrable_normed.const_mul M).mono'
        (((((φ n).contDiff_normed (n := 0)).continuous).smul
          (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed y), Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) ((φ n).nonneg_normed y)
    calc |fn n x|
        = ‖∫ y, (φ n).normed μh y • f (x - y) ∂μh‖ := by rfl
      _ ≤ ∫ y, ‖(φ n).normed μh y • f (x - y)‖ ∂μh :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, (φ n).normed μh y * M ∂μh := by
          refine integral_mono hint.norm ((φ n).integrable_normed.mul_const M) fun y ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed y), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM _) ((φ n).nonneg_normed y)
      _ = M := by rw [integral_mul_const, (φ n).integral_normed, one_mul]
  have hfn_deriv (n : ℕ) (x : E) :
      fderiv ℝ (fn n) x =
        ((φ n).normed μh ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μh] fderiv ℝ f) x := by
    have hfd : HasFDerivAt (fun z ↦ ∫ y, (φ n).normed μh y * f (z - y) ∂μh)
        (∫ y, (φ n).normed μh y • fderiv ℝ f (x - y) ∂μh) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun z y ↦ (φ n).normed μh y * f (z - y))
        (F' := fun z y ↦ (φ n).normed μh y • fderiv ℝ f (z - y))
        (s := univ) univ_mem
        (.of_forall fun z ↦ ((((φ n).contDiff_normed (n := 0)).continuous).mul
          (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        ?hFint ?hF'meas ?hbound ((φ n).integrable_normed.mul_const B) ?hdiff
      case hFint =>
        refine ((φ n).integrable_normed.const_mul M).mono'
          ((((φ n).contDiff_normed (n := 0)).continuous).mul
            (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ n).nonneg_normed y), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM _) ((φ n).nonneg_normed y)
      case hF'meas =>
        exact ((((φ n).contDiff_normed (n := 0)).continuous).smul
          ((hf.continuous_fderiv one_ne_zero).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      case hbound =>
        refine .of_forall fun y z _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hB _) ((φ n).nonneg_normed y)
      case hdiff =>
        refine .of_forall fun y z _ ↦ ?_
        have hd1 : HasFDerivAt (fun w ↦ f (w - y)) (fderiv ℝ f (z - y)) z :=
          ((hf.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z
            ((hasFDerivAt_id z).sub_const y)).congr_fderiv (by simp)
        exact (hd1.const_smul ((φ n).normed μh y)).congr_of_eventuallyEq
          (.of_forall fun w ↦ by simp [smul_eq_mul])
    have hfn_fun : fn n = fun z ↦ ∫ y, (φ n).normed μh y * f (z - y) ∂μh :=
      funext (hfn_eq n)
    have hconv_eq :
        ((φ n).normed μh ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μh] fderiv ℝ f) x =
          ∫ y, (φ n).normed μh y • fderiv ℝ f (x - y) ∂μh := by
      simp [convolution_def]
    rw [hfn_fun, hconv_eq]
    exact hfd.fderiv
  have hfn_deriv_bdd (n : ℕ) (x : E) : ‖fderiv ℝ (fn n) x‖ ≤ B := by
    have hconv_eq :
        ((φ n).normed μh ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μh] fderiv ℝ f) x =
          ∫ y, (φ n).normed μh y • fderiv ℝ f (x - y) ∂μh := by
      simp [convolution_def]
    rw [hfn_deriv n x, hconv_eq]
    have hint : Integrable (fun y ↦ (φ n).normed μh y • fderiv ℝ f (x - y)) μh :=
      ((φ n).integrable_normed.mul_const B).mono'
        ((((φ n).contDiff_normed (n := 0)).continuous).smul
          ((hf.continuous_fderiv one_ne_zero).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable (.of_forall fun y ↦ by
              rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed y)]
              exact mul_le_mul_of_nonneg_left (hB _) ((φ n).nonneg_normed y))
    calc ‖∫ y, (φ n).normed μh y • fderiv ℝ f (x - y) ∂μh‖
        ≤ ∫ y, ‖(φ n).normed μh y • fderiv ℝ f (x - y)‖ ∂μh :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, (φ n).normed μh y * B ∂μh :=
          integral_mono hint.norm ((φ n).integrable_normed.mul_const B) fun y ↦ by
            rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed y)]
            exact mul_le_mul_of_nonneg_left (hB _) ((φ n).nonneg_normed y)
      _ = B := by rw [integral_mul_const, (φ n).integral_normed, one_mul]
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ fn n x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ (fn n) x‖ ^ 2 ∂μ :=
    hLSI.apply (fn n) (hfn_cinf n)
      (MemLp.of_bound ((hfn_cinf n).continuous_fderiv (by simp)).norm.aestronglyMeasurable B
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hfn_deriv_bdd n x))
      (Integrable.of_bound
        ((hfn_cinf n).continuous.pow 2).aestronglyMeasurable
        (M ^ 2) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfn_bdd n x) 2))
      (Integrable.of_bound
        (continuous_mul_log.comp
          (show Continuous fun x ↦ fn n x ^ 2 from
            (hfn_cinf n).continuous.pow 2)).aestronglyMeasurable
        (M ^ 2 * |Real.log (M ^ 2)| + 1) (.of_forall fun x ↦ by
          have hsq : fn n x ^ 2 ∈ Icc (0 : ℝ) (M ^ 2) :=
            ⟨sq_nonneg _, by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfn_bdd n x) 2⟩
          rw [Real.norm_eq_abs]
          rcases le_or_gt (fn n x ^ 2) 1 with h1 | h1
          · have hmul : |fn n x ^ 2 * Real.log (fn n x ^ 2)| ≤ 1 := by
              rcases eq_or_ne (fn n x ^ 2) 0 with h0 | h0
              · simp [h0]
              · have hp : 0 < fn n x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
                have hle : |fn n x ^ 2 * Real.log (fn n x ^ 2)| =
                    -(fn n x ^ 2 * Real.log (fn n x ^ 2)) := by
                  rw [abs_of_nonpos
                    (mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le h1))]
                rw [hle]
                have := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
                rw [Real.log_inv] at this
                nlinarith [mul_le_mul_of_nonneg_left this hp.le, mul_inv_cancel₀ hp.ne']
            linarith [mul_nonneg (sq_nonneg M) (abs_nonneg (Real.log (M ^ 2)))]
          · have hM1 : 1 < M ^ 2 := h1.trans_le hsq.2
            have hlog : 0 ≤ Real.log (fn n x ^ 2) := Real.log_nonneg h1.le
            have hlogM : Real.log (fn n x ^ 2) ≤ Real.log (M ^ 2) :=
              Real.log_le_log (by linarith) hsq.2
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hlog]
            have h12 := mul_le_mul hsq.2 (hlogM.trans (le_abs_self _)) hlog (sq_nonneg M)
            linarith))
  have hrOut : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) := by
    simpa [φ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim_val (x : E) : Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := μh) hrOut hf.continuous x
  have hlim_der (x : E) :
      Tendsto (fun n ↦ fderiv ℝ (fn n) x) atTop (𝓝 (fderiv ℝ f x)) := by
    simp_rw [hfn_deriv]
    exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := μh) hrOut
      (hf.continuous_fderiv one_ne_zero) x
  obtain ⟨Kml, hKml⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
      continuous_mul_log.continuousOn
  have hlim_ent : Tendsto (fun n ↦ μ.entropy (fun x ↦ fn n x ^ 2)) atTop
      (𝓝 (μ.entropy (fun x ↦ f x ^ 2))) := by
    simp_rw [Measure.entropy_def]
    refine (tendsto_integral_of_dominated_convergence (fun _ ↦ Kml)
      (fun n ↦ (continuous_mul_log.comp
        (show Continuous fun x ↦ fn n x ^ 2 from
          (hfn_cinf n).continuous.pow 2)).aestronglyMeasurable)
      (integrable_const Kml) (fun n ↦ .of_forall fun x ↦ hKml _ ⟨sq_nonneg _,
        sq_le_sq.mpr (by simpa [abs_of_nonneg hM0] using hfn_bdd n x)⟩)
      (.of_forall fun x ↦ continuous_mul_log.continuousAt.tendsto.comp
        ((hlim_val x).pow 2))).sub ?_
    refine continuous_mul_log.continuousAt.tendsto.comp ?_
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun n ↦ (show Continuous fun x ↦ fn n x ^ 2 from
        (hfn_cinf n).continuous.pow 2).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM0] using hfn_bdd n x))
      (.of_forall fun x ↦ (hlim_val x).pow 2)
  have hlim_en : Tendsto (fun n ↦ 2 * C * ∫ x, ‖fderiv ℝ (fn n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)) :=
    (tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ 2)
      (fun n ↦ ((hfn_cinf n).continuous_fderiv (by simp)).norm.pow 2 |>.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hfn_deriv_bdd n x) 2)
      (.of_forall fun x ↦ (hlim_der x).norm.pow 2)).const_mul (2 * C)
  exact le_of_tendsto_of_tendsto' hlim_ent hlim_en hstep

/-- **Transport–covariance inequality (scalar form)**: if `μ` is a probability measure on a
finite-dimensional real Borel normed space satisfying `LogSobolevInequality μ C` (`0 ≤ C`),
`g ≥ 0` has `g` and `g * log g` integrable, and `φ : E → ℝ` is `K`-Lipschitz, then `g * φ`
is `μ`-integrable and
`|∫ g * φ dμ - (∫ g dμ) * ∫ φ dμ| ≤ K * √(2 * C * (∫ g dμ) * μ.entropy g)`. -/
theorem LogSobolevInequality.abs_integral_mul_sub_le {μ : Measure E} [IsProbabilityMeasure μ]
    {C : ℝ} (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {g : E → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hg : Integrable g μ)
    (hglog : Integrable (fun y ↦ g y * Real.log (g y)) μ)
    {K : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith K φ) :
    Integrable (fun y ↦ g y * φ y) μ ∧
      |∫ y, g y * φ y ∂μ - (∫ y, g y ∂μ) * ∫ y, φ y ∂μ| ≤
        (K : ℝ) * √(2 * C * (∫ y, g y ∂μ) * μ.entropy g) := by
  let C' : ℝ≥0 := ⟨C, hC⟩
  have hLSI' : μ.LogSobolevInequality C' := hLSI
  have hm0 : 0 ≤ ∫ y, g y ∂μ := integral_nonneg hg0
  have hφ_int : Integrable φ μ := hLSI'.integrable_of_lipschitzWith hφ
  rcases hm0.eq_or_lt with hm_zero | hm_pos
  · have hg_ae : g =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall hg0) hg).mp hm_zero.symm
    have hgφ_ae : (fun y ↦ g y * φ y) =ᵐ[μ] fun _ ↦ 0 :=
      hg_ae.mono fun y hy ↦ by simp [hy]
    refine ⟨(integrable_zero E ℝ μ).congr hgφ_ae.symm, ?_⟩
    rw [integral_congr_ae hgφ_ae, integral_zero, ← hm_zero, zero_mul, sub_zero, abs_zero]
    positivity
  · set m : ℝ := ∫ y, g y ∂μ
    have hgn0 : 0 ≤ᵐ[μ] fun y ↦ g y / m := .of_forall fun y ↦ div_nonneg (hg0 y) hm_pos.le
    have hgn : Integrable (fun y ↦ g y / m) μ := hg.div_const m
    have hgn_int : ∫ y, g y / m ∂μ = 1 := by rw [integral_div, div_self hm_pos.ne']
    have hgnlog : Integrable (fun y ↦ (g y / m) * Real.log (g y / m)) μ := by
      have heq : (fun y ↦ (g y / m) * Real.log (g y / m)) =
          fun y ↦ (g y * Real.log (g y)) / m - (Real.log m / m) * g y := by
        ext y
        rcases eq_or_ne (g y) 0 with hgy | hgy
        · simp [hgy]
        · rw [Real.log_div hgy hm_pos.ne']; ring
      rw [heq]; exact (hglog.div_const m).sub (hg.const_mul _)
    let ν : Measure E := μ.withDensity fun y ↦ ENNReal.ofReal (g y / m)
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hgn hgn0, hgn_int, ENNReal.ofReal_one]⟩
    have hexp_norm : Integrable (fun y ↦ Real.exp (1 * ‖y‖)) μ :=
      hLSI'.integrable_exp_mul_of_lipschitzWith
        (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
          simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y) 1
    have hgn_norm_int : Integrable (fun y ↦ (g y / m) * ‖y‖) μ := by
      have hklf : Integrable (fun y ↦ klFun (g y / m)) μ :=
        (hgnlog.add (integrable_const 1)).sub hgn
      refine (hklf.add (hexp_norm.sub (integrable_const 1))).mono'
        (hgn.aestronglyMeasurable.mul continuous_norm.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (div_nonneg (hg0 y) hm_pos.le) (norm_nonneg _))]
      simpa [one_mul] using TauCeti.mul_sub_exp_sub_one_le_klFun
        (div_nonneg (hg0 y) hm_pos.le) ‖y‖
    have hgφ_int : Integrable (fun y ↦ g y * φ y) μ := by
      have hgnφ : Integrable (fun y ↦ (g y / m) * φ y) μ := by
        refine ((hgn.const_mul |φ 0|).add (hgn_norm_int.const_mul K)).mono'
          (hgn.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
          (.of_forall fun y ↦ ?_)
        have hφy : |φ y| ≤ |φ 0| + (K : ℝ) * ‖y‖ := by
          have hd := hφ.dist_le_mul y 0
          rw [Real.dist_eq, dist_zero_right] at hd
          linarith [(abs_sub_abs_le_abs_sub (φ y) (φ 0)).trans hd]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hg0 y) hm_pos.le)]
        calc (g y / m) * |φ y| ≤ (g y / m) * (|φ 0| + (K : ℝ) * ‖y‖) :=
              mul_le_mul_of_nonneg_left hφy (div_nonneg (hg0 y) hm_pos.le)
          _ = |φ 0| * (g y / m) + (K : ℝ) * ((g y / m) * ‖y‖) := by ring
      refine (hgnφ.const_mul m).congr (.of_forall fun y ↦ ?_)
      dsimp; rw [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
    refine ⟨hgφ_int, ?_⟩
    have hφ_int_ν : Integrable φ ν := by
      rw [integrable_withDensity_iff_integrable_smul₀' hgn.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hgφ_int.const_mul m⁻¹).congr (.of_forall fun y ↦ ?_)
      simp only [ENNReal.toReal_ofReal (div_nonneg (hg0 y) hm_pos.le), smul_eq_mul]
      ring
    have hint_ν : ∫ y, φ y ∂ν = (∫ y, g y * φ y ∂μ) / m := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hgn.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have heq : (fun y ↦ (ENNReal.ofReal (g y / m)).toReal • φ y) =
          fun y ↦ (g y * φ y) / m := by
        ext y; rw [ENNReal.toReal_ofReal (div_nonneg (hg0 y) hm_pos.le), smul_eq_mul]; ring
      rw [heq, integral_div]
    rcases eq_or_lt_of_le (K.coe_nonneg) with hK0 | hK_pos
    · have hconst (y : E) : φ y = φ 0 := by
        have hd := hφ.dist_le_mul y 0
        rw [← hK0, zero_mul, dist_le_zero] at hd
        exact hd
      have hint1 : ∫ y, g y * φ y ∂μ = m * φ 0 := by
        simp_rw [hconst]; rw [integral_mul_const]
      have hint2 : ∫ y, φ y ∂μ = φ 0 := by
        simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hint1, hint2, sub_self, abs_zero, ← hK0, zero_mul]
    · have hgn_int_pos : 0 < ∫ y, g y / m ∂μ := by rw [hgn_int]; exact zero_lt_one
      have hbridge := ofReal_entropy_eq_mul_klDiv_withDensity hgn0 hgn hgnlog hgn_int_pos
      rw [hgn_int] at hbridge
      have hν_eq : (μ.withDensity fun x ↦ ENNReal.ofReal (g x / m / 1)) = ν := by
        simp_rw [div_one]; rfl
      have hent_scale : μ.entropy (fun y ↦ g y / m) = m⁻¹ * μ.entropy g := by
        have heq : (fun y ↦ g y / m) = fun y ↦ m⁻¹ * g y := funext fun y ↦ by ring
        rw [heq]; exact entropy_const_mul (inv_nonneg.mpr hm_pos.le) hg hglog
      rw [hν_eq, ENNReal.ofReal_one, one_mul, hent_scale] at hbridge
      have hkl_ne : klDiv ν μ ≠ ⊤ := by
        rw [← hbridge]; exact ENNReal.ofReal_ne_top
      have hwkl := hLSI'.wassersteinEDist_sq_le_klDiv hν_prob hkl_ne
      have hw1_sq : ENNReal.ofReal m * TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤
          ENNReal.ofReal (2 * C * μ.entropy g) := by
        calc ENNReal.ofReal m * TauCeti.wassersteinEDist 1 ν μ ^ 2
            ≤ ENNReal.ofReal m * (2 * (C' : ℝ≥0∞) * klDiv ν μ) :=
              mul_le_mul_right hwkl (ENNReal.ofReal m)
          _ = 2 * (C' : ℝ≥0∞) *
                (ENNReal.ofReal m * ENNReal.ofReal (m⁻¹ * μ.entropy g)) := by
              rw [← hbridge]; ring
          _ = 2 * (C' : ℝ≥0∞) * ENNReal.ofReal (μ.entropy g) := by
              rw [← ENNReal.ofReal_mul hm_pos.le, ← mul_assoc,
                mul_inv_cancel₀ hm_pos.ne', one_mul]
          _ = ENNReal.ofReal (2 * C * μ.entropy g) := by
              rw [← ENNReal.ofReal_coe_nnreal,
                show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
              rfl
      have hkr_pos : ENNReal.ofReal ((∫ y, φ y ∂ν - ∫ y, φ y ∂μ) / K) ≤
          TauCeti.wassersteinEDist 1 ν μ := by
        have hLip1 : LipschitzWith 1 (fun y ↦ (K : ℝ)⁻¹ * φ y) := by
          refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
          rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
            abs_of_pos (inv_pos.mpr hK_pos)]
          have hd := hφ.dist_le_mul x y
          rw [Real.dist_eq] at hd
          calc (K : ℝ)⁻¹ * |φ x - φ y| ≤ (K : ℝ)⁻¹ * ((K : ℝ) * dist x y) :=
                mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hK_pos.le)
            _ = dist x y := inv_mul_cancel_left₀ hK_pos.ne' _
        have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip1
          (hφ_int_ν.const_mul (K : ℝ)⁻¹) (hφ_int.const_mul (K : ℝ)⁻¹)
        rwa [integral_const_mul, integral_const_mul, ← mul_sub, inv_mul_eq_div] at hkr
      have hkr_neg : ENNReal.ofReal (-(∫ y, φ y ∂ν - ∫ y, φ y ∂μ) / K) ≤
          TauCeti.wassersteinEDist 1 ν μ := by
        have hLip1 : LipschitzWith 1 (fun y ↦ (K : ℝ)⁻¹ * (-φ y)) := by
          refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
          rw [NNReal.coe_one, one_mul, Real.dist_eq,
            show (K : ℝ)⁻¹ * (-φ x) - (K : ℝ)⁻¹ * (-φ y) =
              -(K : ℝ)⁻¹ * (φ x - φ y) by ring,
            abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hK_pos)]
          have hd := hφ.dist_le_mul x y
          rw [Real.dist_eq] at hd
          calc (K : ℝ)⁻¹ * |φ x - φ y| ≤ (K : ℝ)⁻¹ * ((K : ℝ) * dist x y) :=
                mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hK_pos.le)
            _ = dist x y := inv_mul_cancel_left₀ hK_pos.ne' _
        have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip1
          (hφ_int_ν.neg.const_mul (K : ℝ)⁻¹) (hφ_int.neg.const_mul (K : ℝ)⁻¹)
        rw [integral_const_mul, integral_const_mul, integral_neg, integral_neg] at hkr
        rwa [show (K : ℝ)⁻¹ * -(∫ y, φ y ∂ν) - (K : ℝ)⁻¹ * -(∫ y, φ y ∂μ) =
          -(∫ y, φ y ∂ν - ∫ y, φ y ∂μ) / (K : ℝ) by ring] at hkr
      have hkr_abs : ENNReal.ofReal (|∫ y, φ y ∂ν - ∫ y, φ y ∂μ| / K) ≤
          TauCeti.wassersteinEDist 1 ν μ := by
        rcases le_total 0 (∫ y, φ y ∂ν - ∫ y, φ y ∂μ) with h | h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_nonpos h]; exact hkr_neg
      have hdiff_le : ENNReal.ofReal |∫ y, φ y ∂ν - ∫ y, φ y ∂μ| ≤
          ENNReal.ofReal K * TauCeti.wassersteinEDist 1 ν μ := by
        calc ENNReal.ofReal |∫ y, φ y ∂ν - ∫ y, φ y ∂μ|
            = ENNReal.ofReal K * ENNReal.ofReal (|∫ y, φ y ∂ν - ∫ y, φ y ∂μ| / K) := by
              rw [← ENNReal.ofReal_mul hK_pos.le, mul_div_cancel₀ _ hK_pos.ne']
          _ ≤ ENNReal.ofReal K * TauCeti.wassersteinEDist 1 ν μ := mul_le_mul_right hkr_abs _
      have hsq_enn : ENNReal.ofReal ((∫ y, g y * φ y ∂μ - m * ∫ y, φ y ∂μ) ^ 2) ≤
          ENNReal.ofReal ((K : ℝ) ^ 2 * (2 * C * m * μ.entropy g)) := by
        have hdiff_eq : |∫ y, g y * φ y ∂μ - m * ∫ y, φ y ∂μ| =
            m * |∫ y, φ y ∂ν - ∫ y, φ y ∂μ| := by
          rw [hint_ν, show (∫ y, g y * φ y ∂μ) / m - ∫ y, φ y ∂μ =
            (∫ y, g y * φ y ∂μ - m * ∫ y, φ y ∂μ) / m by field_simp [hm_pos.ne'],
            abs_div, abs_of_pos hm_pos, mul_div_cancel₀ _ hm_pos.ne']
        rw [← sq_abs, hdiff_eq, mul_pow, ENNReal.ofReal_mul (sq_nonneg m),
          ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow hm_pos.le]
        calc ENNReal.ofReal m ^ 2 * ENNReal.ofReal |∫ y, φ y ∂ν - ∫ y, φ y ∂μ| ^ 2
            ≤ ENNReal.ofReal m ^ 2 * (ENNReal.ofReal K * TauCeti.wassersteinEDist 1 ν μ) ^ 2 :=
              mul_le_mul_right (pow_le_pow_left' hdiff_le 2) _
          _ = ENNReal.ofReal K ^ 2 * ENNReal.ofReal m *
                (ENNReal.ofReal m * TauCeti.wassersteinEDist 1 ν μ ^ 2) := by ring
          _ ≤ ENNReal.ofReal K ^ 2 * ENNReal.ofReal m *
                ENNReal.ofReal (2 * C * μ.entropy g) :=
              mul_le_mul_right hw1_sq _
          _ = ENNReal.ofReal ((K : ℝ) ^ 2 * (2 * C * m * μ.entropy g)) := by
              have hent_nn : 0 ≤ μ.entropy g := entropy_nonneg (.of_forall hg0) hg hglog
              rw [← ENNReal.ofReal_pow hK_pos.le, ← ENNReal.ofReal_mul (sq_nonneg _),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      have hsq_real : (∫ y, g y * φ y ∂μ - m * ∫ y, φ y ∂μ) ^ 2 ≤
          (K : ℝ) ^ 2 * (2 * C * m * μ.entropy g) := by
        have hent_nn : 0 ≤ μ.entropy g := entropy_nonneg (.of_forall hg0) hg hglog
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsq_enn
      calc |∫ y, g y * φ y ∂μ - m * ∫ y, φ y ∂μ|
          = √((∫ y, g y * φ y ∂μ - m * ∫ y, φ y ∂μ) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √((K : ℝ) ^ 2 * (2 * C * m * μ.entropy g)) := Real.sqrt_le_sqrt hsq_real
        _ = (K : ℝ) * √(2 * C * m * μ.entropy g) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK_pos.le]

/-- **Transport–covariance inequality (Banach-space form)**: for any `K`-Lipschitz map
`φ : E → F` into a real Banach space `F`,
`‖∫ g • φ dμ - (∫ g dμ) • ∫ φ dμ‖` ≤
`K * √(2 * C * (∫ g dμ) * μ.entropy g)`. -/
theorem LogSobolevInequality.norm_integral_smul_sub_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {g : E → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hg : Integrable g μ) (hglog : Integrable (fun y ↦ g y * Real.log (g y)) μ)
    {K : ℝ≥0} {φ : E → F} (hφ : LipschitzWith K φ) (hφ_int : Integrable φ μ)
    (hgφ_int : Integrable (fun y ↦ g y • φ y) μ) :
    ‖∫ y, g y • φ y ∂μ - (∫ y, g y ∂μ) • ∫ y, φ y ∂μ‖ ≤
      (K : ℝ) * √(2 * C * (∫ y, g y ∂μ) * μ.entropy g) := by
  let v : F := ∫ y, g y • φ y ∂μ - (∫ y, g y ∂μ) • ∫ y, φ y ∂μ
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv, norm_zero]; positivity
  · obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
    have hℓφ : LipschitzWith K (fun y ↦ ℓ (φ y)) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, ← map_sub]
      calc ‖ℓ (φ x - φ y)‖ ≤ ‖ℓ‖ * ‖φ x - φ y‖ := ℓ.le_opNorm _
        _ = dist (φ x) (φ y) := by rw [hℓ_norm, one_mul, dist_eq_norm]
        _ ≤ (K : ℝ) * dist x y := hφ.dist_le_mul x y
    have hcov := (hLSI.abs_integral_mul_sub_le hC hg0 hg hglog hℓφ).2
    have hℓv : ℓ v =
        ∫ y, g y * ℓ (φ y) ∂μ - (∫ y, g y ∂μ) * ∫ y, ℓ (φ y) ∂μ := by
      have h1 : ℓ (∫ y, g y • φ y ∂μ) = ∫ y, g y * ℓ (φ y) ∂μ := by
        rw [← ContinuousLinearMap.integral_comp_comm ℓ hgφ_int]
        exact integral_congr_ae (.of_forall fun y ↦ by simp [smul_eq_mul])
      have h2 : ℓ ((∫ y, g y ∂μ) • ∫ y, φ y ∂μ) =
          (∫ y, g y ∂μ) * ∫ y, ℓ (φ y) ∂μ := by
        rw [_root_.map_smul, smul_eq_mul, ← ContinuousLinearMap.integral_comp_comm ℓ hφ_int]
      dsimp [v]; rw [map_sub, h1, h2]
    have hnorm : ‖v‖ = |ℓ v| := by
      rw [hℓ_apply]; exact (abs_of_nonneg (norm_nonneg v)).symm
    rw [hnorm, hℓv]
    exact hcov

/-- Smooth `1`-Lipschitz odd saturation bump on `ℝ` for `OttoReznikoff`. -/
private def satBumpOR (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private lemma contDiff_satBumpOR : ContDiff ℝ ∞ satBumpOR :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma satBumpOR_nonneg (u : ℝ) : 0 ≤ satBumpOR u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBumpOR_le_one (u : ℝ) : satBumpOR u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private def smoothSatOR (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, satBumpOR u

private lemma smoothSatOR_apply (t : ℝ) :
    smoothSatOR t = ∫ u in (0 : ℝ)..t, satBumpOR u := rfl

private lemma hasDerivAt_smoothSatOR (t : ℝ) : HasDerivAt smoothSatOR (satBumpOR t) t :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_satBumpOR.continuous.intervalIntegrable 0 t)
    (contDiff_satBumpOR.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBumpOR.continuous.continuousAt

private lemma contDiff_smoothSatOR : ContDiff ℝ ∞ smoothSatOR :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSatOR t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSatOR t).deriv] using contDiff_satBumpOR⟩

private lemma abs_smoothSatOR_le_min (t : ℝ) : |smoothSatOR t| ≤ min |t| 2 := by
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothSatOR s ∧ smoothSatOR s ≤ min s 2 := by
    have hle {a : ℝ} (ha : 0 ≤ a) : smoothSatOR a ≤ a :=
      (intervalIntegral.integral_mono_on ha (contDiff_satBumpOR.continuous.intervalIntegrable 0 a)
        intervalIntegrable_const fun u _ ↦ satBumpOR_le_one u).trans_eq (by simp)
    refine ⟨intervalIntegral.integral_nonneg hs fun u _ ↦ satBumpOR_nonneg u,
      le_min (hle hs) ?_⟩
    rcases le_or_gt s 2 with hs2 | hs2
    · exact (hle hs).trans hs2
    · have h0 : ∫ u in (2 : ℝ)..s, satBumpOR u = 0 := by
        rw [intervalIntegral.integral_of_le hs2.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          simp [satBumpOR, Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (contDiff_satBumpOR.continuous.intervalIntegrable (μ := volume) 0 2)
        (contDiff_satBumpOR.continuous.intervalIntegrable (μ := volume) 2 s)
      change smoothSatOR 2 + ∫ u in (2 : ℝ)..s, satBumpOR u = smoothSatOR s at hsp
      rw [← hsp, h0, add_zero]; exact hle zero_le_two
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hpos ht).1, abs_of_nonneg ht]; exact (hpos ht).2
  · have hev (u : ℝ) : satBumpOR (-u) = satBumpOR u := by
      simp [satBumpOR, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
    have hodd : smoothSatOR t = -smoothSatOR (-t) := by
      have hc := intervalIntegral.integral_comp_neg (f := satBumpOR) (a := (0 : ℝ)) (b := t)
      simp only [neg_zero, hev] at hc
      rw [smoothSatOR_apply, smoothSatOR_apply, hc, intervalIntegral.integral_symm]
    rw [hodd, abs_neg, abs_of_nonneg (hpos (neg_nonneg.mpr ht)).1, abs_of_nonpos ht]
    exact (hpos (neg_nonneg.mpr ht)).2

private lemma smoothSatOR_eq_self {t : ℝ} (ht : |t| ≤ 1) : smoothSatOR t = t := by
  have h1 : ∀ u ∈ uIcc (0 : ℝ) t, satBumpOR u = 1 := fun u hu ↦ by
    have habs : |u| ≤ 1 := by
      rcases le_total 0 t with ht0 | ht0
      · rw [uIcc_of_le ht0] at hu
        exact abs_le.mpr ⟨by linarith [hu.1], hu.2.trans (abs_le.mp ht).2⟩
      · rw [uIcc_of_ge ht0] at hu
        exact abs_le.mpr ⟨(abs_le.mp ht).1.trans hu.1, by linarith [hu.2]⟩
    have hle := abs_le.mp habs
    simp [satBumpOR, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - u),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + u)]
  rw [smoothSatOR, intervalIntegral.integral_congr h1]; simp

/-- **Lipschitz-tilt Kullback–Leibler divergence bound**: if `μ` satisfies
`LogSobolevInequality C` (`0 ≤ C`) and `ψ : E → ℝ` is `L`-Lipschitz, then
`klDiv (μ.tilted ψ) μ ≤ ENNReal.ofReal (C * L² / 2)`. -/
theorem LogSobolevInequality.klDiv_tilted_le {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {L : ℝ≥0} {ψ : E → ℝ}
    (hψ : LipschitzWith L ψ) :
    InformationTheory.klDiv (μ.tilted ψ) μ ≤ ENNReal.ofReal (C * (L : ℝ) ^ 2 / 2) := by
  let C' : ℝ≥0 := ⟨C, hC⟩
  have hLSI' : μ.LogSobolevInequality C' := hLSI
  have hψ_exp_pos : Integrable (fun y ↦ Real.exp (1 * ψ y)) μ :=
    hLSI'.integrable_exp_mul_of_lipschitzWith hψ 1
  have hψ_exp_neg : Integrable (fun y ↦ Real.exp ((-1) * ψ y)) μ :=
    hLSI'.integrable_exp_mul_of_lipschitzWith hψ (-1)
  have hψ_exp2_pos : Integrable (fun y ↦ Real.exp (2 * ψ y)) μ :=
    hLSI'.integrable_exp_mul_of_lipschitzWith hψ 2
  have hψ_exp2_neg : Integrable (fun y ↦ Real.exp ((-2) * ψ y)) μ :=
    hLSI'.integrable_exp_mul_of_lipschitzWith hψ (-2)
  have hexp_int : Integrable (fun y ↦ Real.exp (ψ y)) μ := by simpa using hψ_exp_pos
  have hZ_pos : 0 < ∫ y, Real.exp (ψ y) ∂μ := integral_exp_pos hexp_int
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  choose χ hχc hχL hχd using fun n : ℕ ↦
    hψ.exists_contDiff_lipschitzWith_dist_lt (ε := ε n) (by positivity)
  let φ (n : ℕ) (y : E) : ℝ := ((n : ℝ) + 1) * smoothSatOR (χ n y / ((n : ℝ) + 1))
  have hφ_cinf (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    contDiff_const.mul (contDiff_smoothSatOR.comp ((hχc n).div_const _))
  have hφ_bdd (n : ℕ) (y : E) : |φ n y| ≤ 2 * ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_mul, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_smoothSatOR_le_min _).trans (min_le_right _ _)) hn.le
  have hφ_le_ψ (n : ℕ) (y : E) : |φ n y| ≤ |ψ y| + 1 := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : |φ n y| ≤ |χ n y| := by
      rw [abs_mul, abs_of_pos hn]
      have hmin := (abs_smoothSatOR_le_min (χ n y / ((n : ℝ) + 1))).trans (min_le_left _ _)
      rw [abs_div, abs_of_pos hn] at hmin
      exact (mul_le_mul_of_nonneg_left hmin hn.le).trans_eq (mul_div_cancel₀ _ hn.ne')
    have h2 : |χ n y - ψ y| ≤ 1 := by
      rw [← Real.dist_eq]
      exact (hχd n y).le.trans
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
    linarith [abs_sub_abs_le_abs_sub (χ n y) (ψ y)]
  have hφ_grad (n : ℕ) (y : E) : ‖fderiv ℝ (φ n) y‖ ≤ L := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hd1 : HasFDerivAt (fun z ↦ χ n z / ((n : ℝ) + 1))
        ((((n : ℝ) + 1)⁻¹) • fderiv ℝ (χ n) y) y := by
      simpa [div_eq_inv_mul] using ((hχc n).differentiable (by simp) y).hasFDerivAt.const_mul
        ((n : ℝ) + 1)⁻¹
    have hd2 : HasFDerivAt (φ n)
        (satBumpOR (χ n y / ((n : ℝ) + 1)) • fderiv ℝ (χ n) y) y := by
      have hcomp := (hasDerivAt_smoothSatOR _).comp_hasFDerivAt y hd1
      have hmul := hcomp.const_mul ((n : ℝ) + 1)
      refine hmul.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul]
      field_simp [hn.ne']
    rw [hd2.fderiv, norm_smul, Real.norm_of_nonneg (satBumpOR_nonneg _)]
    exact (mul_le_mul (satBumpOR_le_one _) (norm_fderiv_le_of_lipschitz ℝ (hχL n))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hstep (n : ℕ) :
      μ.entropy (fun y ↦ Real.exp (φ n y)) ≤
        (C * (L : ℝ) ^ 2 / 2) * ∫ y, Real.exp (φ n y) ∂μ := by
    let hn : E → ℝ := fun y ↦ Real.exp (φ n y / 2)
    have hns : ContDiff ℝ ∞ hn := ((hφ_cinf n).div_const 2).exp
    have hn_sq (y : E) : hn y ^ 2 = Real.exp (φ n y) := by
      dsimp [hn]; rw [pow_two, Real.exp_half_mul_exp_half]
    have hn_grad (y : E) : ‖fderiv ℝ hn y‖ ≤ (L : ℝ) / 2 * hn y := by
      have heq : hn = fun z ↦ Real.exp (((2⁻¹ : ℝ) • φ n) z) := by
        ext z; simp [hn, div_eq_inv_mul]
      have hd := ((hφ_cinf n).differentiable (by simp) y).hasFDerivAt.const_smul (2⁻¹ : ℝ)
      rw [heq, fderiv_exp hd.differentiableAt,
        fderiv_const_smul ((hφ_cinf n).differentiable (by simp) y),
        norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
      have hexp_eq : Real.exp (((2⁻¹ : ℝ) • φ n) y) = hn y := by simp [hn, div_eq_inv_mul]
      dsimp only
      rw [hexp_eq]
      calc hn y * (2⁻¹ * ‖fderiv ℝ (φ n) y‖)
          ≤ hn y * (2⁻¹ * (L : ℝ)) := by gcongr; exact hφ_grad n y
        _ = (L : ℝ) / 2 * hn y := by ring
    have hmem : MemLp (fun y ↦ ‖fderiv ℝ hn y‖) 2 μ := by
      refine MemLp.of_bound (hns.continuous_fderiv (by simp)).norm.aestronglyMeasurable
        ((L : ℝ) / 2 * Real.exp ((n : ℝ) + 1)) (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (hn_grad y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      linarith [(abs_le.mp (hφ_bdd n y)).2]
    have hn2_int : Integrable (fun y ↦ hn y ^ 2) μ :=
      Integrable.of_bound (hns.continuous.pow 2).aestronglyMeasurable
        (Real.exp (2 * ((n : ℝ) + 1))) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hn_sq]
          exact Real.exp_le_exp.mpr (abs_le.mp (hφ_bdd n y)).2)
    have hn2log_int : Integrable (fun y ↦ hn y ^ 2 * Real.log (hn y ^ 2)) μ :=
      Integrable.of_bound (continuous_mul_log.comp (hns.continuous.pow 2)).aestronglyMeasurable
        (Real.exp (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1))) (.of_forall fun y ↦ by
          rw [hn_sq, Real.log_exp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hφ_bdd n y)).2) (hφ_bdd n y)
            (abs_nonneg _) (by positivity))
    have hlsi := hLSI.apply hn hns hmem hn2_int hn2log_int
    have hgrad_sq :
        ∫ y, ‖fderiv ℝ hn y‖ ^ 2 ∂μ ≤
          ((L : ℝ) ^ 2 / 4) * ∫ y, Real.exp (φ n y) ∂μ := by
      calc ∫ y, ‖fderiv ℝ hn y‖ ^ 2 ∂μ
          ≤ ∫ y, ((L : ℝ) ^ 2 / 4 * Real.exp (φ n y)) ∂μ := by
            refine integral_mono hmem.integrable_sq ?_ fun y ↦ ?_
            · exact (hn2_int.congr (.of_forall fun y ↦ hn_sq y)).const_mul _
            · calc ‖fderiv ℝ hn y‖ ^ 2 ≤ ((L : ℝ) / 2 * hn y) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) (hn_grad y) 2
                _ = (L : ℝ) ^ 2 / 4 * hn y ^ 2 := by ring
                _ = (L : ℝ) ^ 2 / 4 * Real.exp (φ n y) := by rw [hn_sq]
        _ = ((L : ℝ) ^ 2 / 4) * ∫ y, Real.exp (φ n y) ∂μ := integral_const_mul _ _
    simp_rw [hn_sq] at hlsi
    calc μ.entropy (fun y ↦ Real.exp (φ n y))
        ≤ 2 * C * ∫ y, ‖fderiv ℝ hn y‖ ^ 2 ∂μ := hlsi
      _ ≤ 2 * C * (((L : ℝ) ^ 2 / 4) * ∫ y, Real.exp (φ n y) ∂μ) :=
          mul_le_mul_of_nonneg_left hgrad_sq (by positivity)
      _ = (C * (L : ℝ) ^ 2 / 2) * ∫ y, Real.exp (φ n y) ∂μ := by ring
  have hlim_pt (y : E) : Tendsto (fun n ↦ φ n y) atTop (𝓝 (ψ y)) := by
    obtain ⟨M, hM⟩ := exists_nat_gt |ψ y|
    have hev : ∀ᶠ n in atTop, φ n y = χ n y := by
      refine eventually_atTop.mpr ⟨M + 2, fun n hn ↦ ?_⟩
      have h1 : |χ n y| ≤ |ψ y| + 1 := by
        have hd := (hχd n y).le
        rw [Real.dist_eq] at hd
        have he1 : ε n ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        linarith [abs_sub_abs_le_abs_sub (χ n y) (ψ y)]
      have h2 : |χ n y / ((n : ℝ) + 1)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
          div_le_one (by positivity)]
        have hnM : (M : ℝ) + 2 ≤ n := by exact_mod_cast hn
        linarith
      rw [show φ n y = ((n : ℝ) + 1) * smoothSatOR (χ n y / ((n : ℝ) + 1)) from rfl,
        smoothSatOR_eq_self h2, mul_div_cancel₀ _ (by positivity)]
    have hχ_lim : Tendsto (fun n ↦ χ n y) atTop (𝓝 (ψ y)) :=
      tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hχd n y).le)
          (by simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact hχ_lim.congr' (hev.mono fun n hn ↦ hn.symm)
  have hdom1 :
      Integrable (fun y ↦ Real.exp 1 * (Real.exp (1 * ψ y) + Real.exp ((-1) * ψ y))) μ :=
    (hψ_exp_pos.add hψ_exp_neg).const_mul _
  have hdom2 :
      Integrable (fun y ↦ Real.exp 2 * (Real.exp (2 * ψ y) + Real.exp ((-2) * ψ y))) μ :=
    (hψ_exp2_pos.add hψ_exp2_neg).const_mul _
  have hlim_Z :
      Tendsto (fun n ↦ ∫ y, Real.exp (φ n y) ∂μ) atTop
        (𝓝 (∫ y, Real.exp (ψ y) ∂μ)) :=
    tendsto_integral_of_dominated_convergence _
      (fun n ↦ (Real.continuous_exp.comp (hφ_cinf n).continuous).aestronglyMeasurable)
      hdom1 (fun n ↦ .of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (φ n y) ≤ Real.exp (|ψ y| + 1) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_le_ψ n y))
        have hsum : Real.exp |ψ y| ≤ Real.exp (1 * ψ y) + Real.exp ((-1) * ψ y) := by
          rcases abs_choice (ψ y) with h | h <;> rw [h]
          · simp only [one_mul]; linarith [Real.exp_pos ((-1) * ψ y)]
          · simp only [neg_one_mul]; linarith [Real.exp_pos (1 * ψ y)]
        calc Real.exp (φ n y) ≤ Real.exp (|ψ y| + 1) := hexp
          _ = Real.exp 1 * Real.exp |ψ y| := by rw [Real.exp_add, mul_comm]
          _ ≤ Real.exp 1 * (Real.exp (1 * ψ y) + Real.exp ((-1) * ψ y)) :=
              mul_le_mul_of_nonneg_left hsum (Real.exp_pos 1).le)
      (.of_forall fun y ↦ (Real.continuous_exp.tendsto _).comp (hlim_pt y))
  have hlim_ent : Tendsto (fun n ↦ μ.entropy (fun y ↦ Real.exp (φ n y))) atTop
      (𝓝 (μ.entropy (fun y ↦ Real.exp (ψ y)))) := by
    simp_rw [Measure.entropy_def]
    refine (tendsto_integral_of_dominated_convergence _
      (fun n ↦ ((Real.continuous_exp.comp (hφ_cinf n).continuous).mul
        (hφ_cinf n).continuous).aestronglyMeasurable.congr
        (.of_forall fun y ↦ by simp [Real.log_exp]))
      hdom2 (fun n ↦ .of_forall fun y ↦ by
        rw [Real.log_exp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hlin : |φ n y| ≤ Real.exp (|ψ y| + 1) := by
          have := Real.add_one_le_exp (|ψ y| + 1)
          linarith [hφ_le_ψ n y]
        have hexp : Real.exp (φ n y) ≤ Real.exp (|ψ y| + 1) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_le_ψ n y))
        have hsum2 : Real.exp (2 * |ψ y|) ≤ Real.exp (2 * ψ y) + Real.exp ((-2) * ψ y) := by
          rcases abs_choice (ψ y) with h | h <;> rw [h]
          · linarith [Real.exp_pos ((-2) * ψ y)]
          · rw [show 2 * -ψ y = (-2) * ψ y by ring]; linarith [Real.exp_pos (2 * ψ y)]
        calc Real.exp (φ n y) * |φ n y|
            ≤ Real.exp (|ψ y| + 1) * Real.exp (|ψ y| + 1) :=
              mul_le_mul hexp hlin (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp 2 * Real.exp (2 * |ψ y|) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp 2 * (Real.exp (2 * ψ y) + Real.exp ((-2) * ψ y)) :=
              mul_le_mul_of_nonneg_left hsum2 (Real.exp_pos 2).le)
      (.of_forall fun y ↦ by
        simp_rw [Real.log_exp]
        exact ((Real.continuous_exp.tendsto _).comp (hlim_pt y)).mul (hlim_pt y))).sub
      (continuous_mul_log.continuousAt.tendsto.comp hlim_Z)
  have hent_le : μ.entropy (fun y ↦ Real.exp (ψ y)) ≤
      (C * (L : ℝ) ^ 2 / 2) * ∫ y, Real.exp (ψ y) ∂μ :=
    le_of_tendsto_of_tendsto' hlim_ent (hlim_Z.const_mul _) hstep
  have hψ_exp_mul : Integrable (fun y ↦ Real.exp (ψ y) * ψ y) μ :=
    hdom2.mono' ((Real.continuous_exp.comp hψ.continuous).mul hψ.continuous).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hlin : |ψ y| ≤ Real.exp (|ψ y| + 1) := by
          have := Real.add_one_le_exp (|ψ y| + 1); linarith
        have hexp : Real.exp (ψ y) ≤ Real.exp (|ψ y| + 1) :=
          Real.exp_le_exp.mpr (by linarith [le_abs_self (ψ y)])
        have hsum2 : Real.exp (2 * |ψ y|) ≤ Real.exp (2 * ψ y) + Real.exp ((-2) * ψ y) := by
          rcases abs_choice (ψ y) with h | h <;> rw [h]
          · linarith [Real.exp_pos ((-2) * ψ y)]
          · rw [show 2 * -ψ y = (-2) * ψ y by ring]; linarith [Real.exp_pos (2 * ψ y)]
        calc Real.exp (ψ y) * |ψ y| ≤ Real.exp (|ψ y| + 1) * Real.exp (|ψ y| + 1) :=
              mul_le_mul hexp hlin (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp 2 * Real.exp (2 * |ψ y|) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp 2 * (Real.exp (2 * ψ y) + Real.exp ((-2) * ψ y)) :=
              mul_le_mul_of_nonneg_left hsum2 (Real.exp_pos 2).le)
  have hlog_int : Integrable (fun y ↦ (Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂μ) *
      Real.log (Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂μ)) μ := by
    have heq : (fun y ↦ (Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂μ) *
        Real.log (Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂μ)) =
        fun y ↦ (Real.exp (ψ y) * ψ y) / (∫ z, Real.exp (ψ z) ∂μ) -
          (Real.log (∫ z, Real.exp (ψ z) ∂μ) / ∫ z, Real.exp (ψ z) ∂μ) *
            Real.exp (ψ y) := by
      ext y
      rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      ring
    rw [heq]; exact (hψ_exp_mul.div_const _).sub (hexp_int.const_mul _)
  have h1_int : ∫ y, Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂μ ∂μ = 1 := by
    rw [integral_div, div_self hZ_pos.ne']
  have htilted_eq : μ.tilted ψ =
      μ.withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂μ)) := rfl
  rw [htilted_eq, klDiv_withDensity_eq_ofReal_entropy
    (.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le)
    (hexp_int.div_const _) hlog_int h1_int]
  apply ENNReal.ofReal_le_ofReal
  have hent_scale : μ.entropy (fun y ↦ Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂μ) =
      (∫ z, Real.exp (ψ z) ∂μ)⁻¹ * μ.entropy (fun y ↦ Real.exp (ψ y)) := by
    have hlog_raw : Integrable (fun y ↦ Real.exp (ψ y) * Real.log (Real.exp (ψ y))) μ := by
      simpa only [Real.log_exp] using hψ_exp_mul
    have heq : (fun y ↦ Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂μ) =
        fun y ↦ (∫ z, Real.exp (ψ z) ∂μ)⁻¹ * Real.exp (ψ y) := funext fun y ↦ by ring
    rw [heq]
    exact entropy_const_mul (inv_nonneg.mpr hZ_pos.le) hexp_int hlog_raw
  rw [hent_scale]
  calc (∫ z, Real.exp (ψ z) ∂μ)⁻¹ * μ.entropy (fun y ↦ Real.exp (ψ y))
      ≤ (∫ z, Real.exp (ψ z) ∂μ)⁻¹ *
          ((C * (L : ℝ) ^ 2 / 2) * ∫ y, Real.exp (ψ y) ∂μ) :=
        mul_le_mul_of_nonneg_left hent_le (inv_nonneg.mpr hZ_pos.le)
    _ = C * (L : ℝ) ^ 2 / 2 := by
        rw [← mul_assoc, mul_comm _ (C * (L : ℝ) ^ 2 / 2), mul_assoc,
          inv_mul_cancel₀ hZ_pos.ne', mul_one]

/-- **Lipschitz-tilt `W₁` Wasserstein bound**: if `μ` satisfies
`LogSobolevInequality C` (`0 ≤ C`) and `ψ : E → ℝ` is `L`-Lipschitz, then
`TauCeti.wassersteinEDist 1 (μ.tilted ψ) μ ≤ ENNReal.ofReal (C * L)`. -/
theorem LogSobolevInequality.wassersteinEDist_tilted_le {μ : Measure E} [IsProbabilityMeasure μ]
    {C : ℝ} (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {L : ℝ≥0} {ψ : E → ℝ}
    (hψ : LipschitzWith L ψ) :
    TauCeti.wassersteinEDist 1 (μ.tilted ψ) μ ≤ ENNReal.ofReal (C * (L : ℝ)) := by
  let C' : ℝ≥0 := ⟨C, hC⟩
  have hLSI' : μ.LogSobolevInequality C' := hLSI
  have hexp : Integrable (fun y ↦ Real.exp (ψ y)) μ := by
    simpa using hLSI'.integrable_exp_mul_of_lipschitzWith hψ 1
  have hprob : IsProbabilityMeasure (μ.tilted ψ) := isProbabilityMeasure_tilted hexp
  have hkl := hLSI.klDiv_tilted_le hC hψ
  have hkl_ne : InformationTheory.klDiv (μ.tilted ψ) μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hw2 := hLSI'.wassersteinEDist_sq_le_klDiv hprob hkl_ne
  have hsq :
      TauCeti.wassersteinEDist 1 (μ.tilted ψ) μ ^ 2 ≤ ENNReal.ofReal (C * (L : ℝ)) ^ 2 := by
    calc TauCeti.wassersteinEDist 1 (μ.tilted ψ) μ ^ 2
        ≤ 2 * (C' : ℝ≥0∞) * InformationTheory.klDiv (μ.tilted ψ) μ := hw2
      _ ≤ 2 * (C' : ℝ≥0∞) * ENNReal.ofReal (C * (L : ℝ) ^ 2 / 2) :=
          mul_le_mul_right hkl _
      _ = ENNReal.ofReal (2 * C * (C * (L : ℝ) ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_coe_nnreal, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
          rfl
      _ = ENNReal.ofReal ((C * (L : ℝ)) ^ 2) := by congr 1; ring
      _ = ENNReal.ofReal (C * (L : ℝ)) ^ 2 := ENNReal.ofReal_pow (by positivity) 2
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_two] at hsq
  exact (ENNReal.rpow_le_rpow_iff zero_lt_two).mp hsq

end C1AndTransportCovariance

end MeasureTheory.Measure
