module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import PaperLib.Probability.RandomMatrix.SekiguchiOperator
public import PaperLib.Probability.RandomMatrix.SuperbosonizationConst
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Combinatorics.SymmetricFunction.Jack.SekiguchiDunkl
import PaperLib.Probability.RandomMatrix.DysonCholesky
import PaperLib.Probability.RandomMatrix.DysonFourier
import PaperLib.Probability.RandomMatrix.DysonLaplacianPairing
import PaperLib.Probability.RandomMatrix.DysonSekiguchiBessel
import PaperLib.Probability.RandomMatrix.DysonSpectral
import PaperLib.Probability.RandomMatrix.DysonWeylIntegration
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Random Matrix Harmonic Analysis on Dyson Hermitian Spaces

Canonical harmonic analysis infrastructure on Dyson Hermitian matrix spaces `DysonHermMatrix β N`,
unconditional proofs under standard Lean axioms of Ingham--Siegel regularized Fourier inversion,
Weyl eigenvalue integration, and the Sekiguchi differential operator eigenvalue identity, together
with iterated eigenvalue corollaries, dimension-one base cases, and hypothesis-sharpness
counterexamples across the three Dyson symmetry classes $\beta \in \{1, 2, 4\}$.

## Main definitions

* `ProbabilityTheory.dysonHermAd`: unitary conjugation action of `DysonUnitaryGroup β N` on
  `DysonHermMatrix β N`.
* `ProbabilityTheory.dysonHermDiag`: real diagonal spectral embedding into `DysonHermMatrix β N`.
* `ProbabilityTheory.dysonHermToEuclidean` and `ProbabilityTheory.dysonHermToEuclideanLinear`:
  canonical homeomorphism and real linear isomorphism from `DysonHermMatrix β N` to
  `EuclideanSpace ℝ (Fin (β.realDimHerm N))`.
* `ProbabilityTheory.dysonHermFourier`: matrix Fourier transform on `DysonHermMatrix β c`.
* `ProbabilityTheory.dysonDetInvShift`: branch-cut-free regularized inverse determinant power
  $\det(-i(\sigma + i\varepsilon I))^{-a/\gamma_1(\beta)}$.
* `ProbabilityTheory.dysonHermVandermonde`: real Hermitian eigenvalue Vandermonde factor
  $\prod_{n < m} |r_n - r_m|^{\beta}$.

## Main results

* `ProbabilityTheory.inghamSiegel_herm_det_inv_fourier`: Ingham--Siegel regularized matrix Fourier
  inversion identity on `DysonHermMatrix β c`, proved via spectral diagonalization, Cholesky change
  of variables on the positive-definite cone, and weighted Schwartz Fourier inversion.
* `ProbabilityTheory.dysonHerm_weyl_integral`: Weyl Hermitian eigenvalue integration formula on
  `DysonHermMatrix β d`, proved via Dumitriu--Edelman Householder tridiagonalization, the
  tridiagonal-spectral moment Jacobian, and Haar-averaged Weyl chamber symmetrization.
* `ProbabilityTheory.sekiguchi_matrixBessel_eigenvalue`: Sekiguchi differential operator
  eigenvalue equation for `matrixBessel`, proved via the algebraic Sekiguchi--Dunkl identity,
  radial Dyson--Gaussian Laplacian pairing on homogeneous Taylor polynomials, and complex
  polynomial/power-series continuation.
* `ProbabilityTheory.sekiguchiDiffOp_iterate_matrixBessel`,
  `ProbabilityTheory.dysonHerm_weyl_integral_dim_one`,
  `ProbabilityTheory.sekiguchi_matrixBessel_eigenvalue_dim_one`,
  `ProbabilityTheory.sekiguchi_matrixBessel_eigenvalue_witness`,
  `ProbabilityTheory.inghamSiegel_sharpness_a_lt_c`, and
  `ProbabilityTheory.dysonHerm_weyl_sharpness_noninvariant`: iterated eigenvalue corollary,
  dimension-one base cases, non-vacuity witness, and hypothesis-sharpness counterexamples.

## References

* A. E. Ingham, *An integral which occurs in statistics*, Proc. Cambridge Philos. Soc. **29**
  (1933), 271--276.
* C. L. Siegel, *Über die analytische Theorie der quadratischen Formen*, Ann. of Math. **36**
  (1935), 527--606.
* J. Sekiguchi, *Zonal spherical functions on some symmetric spaces*, Publ. RIMS Kyoto Univ.
  **12** (1977), 455--459.
* I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. **43** (2002),
  5830--5847.
* P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs **34**,
  Princeton University Press, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Measure PaperLib Set Topology
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### Section 1: Canonical Helper Definitions and API -/

/-- Unitary conjugation by `U : DysonUnitaryGroup β N` preserves `dysonHermSubmodule β N`. -/
theorem conj_mem_dysonHermSubmodule (β : DysonIndex) {N : ℕ}
    (U : DysonUnitaryGroup β N) (H : DysonHermMatrix β N) :
    (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
      (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
      star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) ∈
      dysonHermSubmodule β N := by
  let Um : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ := U
  let Hm : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ := H
  rw [mem_dysonHermSubmodule_iff]
  refine ⟨?_, ?_⟩
  · change (Um * Hm * star Um)ᴴ = Um * Hm * star Um
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    change (star Um)ᴴ * (Hmᴴ * Umᴴ) = Um * Hm * star Um
    rw [H.isHermitian.eq, ← Matrix.star_eq_conjTranspose, star_star,
      ← Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  · rcases β.eq_cases with rfl | rfl | rfl
    · have hUmem : Um ∈ dysonUnitaryCarrier DysonIndex.orthogonal N :=
        DysonUnitaryGroup.mem_carrier_iff.mp U.2
      rw [dysonUnitaryCarrier_def] at hUmem
      simp only [DysonIndex.orthogonal_val, ↓reduceIte] at hUmem
      have hUreal : Um.map star = Um := hUmem.2
      have hstarUt : (star Um)ᵀ = Um := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_transpose, hUreal]
      have hUstarT : Umᵀ = star Um := by
        rw [← Matrix.transpose_inj, Matrix.transpose_transpose]; exact hstarUt.symm
      have hHt : Hmᵀ = Hm := (isDysonSelfDual_orthogonal_iff Hm).mp H.isDysonSelfDual
      change IsDysonSelfDual DysonIndex.orthogonal N (Um * Hm * star Um)
      rw [isDysonSelfDual_orthogonal_iff, Matrix.transpose_mul, Matrix.transpose_mul,
        hstarUt, hHt, hUstarT, Matrix.mul_assoc]
    · exact isDysonSelfDual_unitary _
    · have hUmem : Um ∈ dysonUnitaryCarrier DysonIndex.symplectic N :=
        DysonUnitaryGroup.mem_carrier_iff.mp U.2
      rw [dysonUnitaryCarrier_def] at hUmem
      simp only [DysonIndex.symplectic_val, ↓reduceIte] at hUmem
      let J := dysonSymplecticForm DysonIndex.symplectic N
      have hUsymp : Um * J * Umᵀ = J := hUmem.2
      have hJT : Jᵀ = -J := by
        dsimp only [J]; rw [dysonSymplecticForm_transpose, DysonIndex.symplectic_val]; simp
      have hJsq : J * J = -1 := by
        dsimp only [J]; rw [dysonSymplecticForm_sq, DysonIndex.symplectic_val]; simp
      have hJtJ : Jᵀ * J = 1 := by rw [hJT, neg_mul, hJsq, neg_neg]
      have hUtstar : Umᵀ * (star Um)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, DysonUnitaryGroup.star_mul_self U, Matrix.transpose_one]
      have hstarUt : (star Um)ᵀ = J * Um * Jᵀ := by
        calc (star Um)ᵀ = (Jᵀ * J) * (star Um)ᵀ := by rw [hJtJ, Matrix.one_mul]
          _ = Jᵀ * (Um * J * Umᵀ) * (star Um)ᵀ := by rw [hUsymp]
          _ = Jᵀ * Um * J * (Umᵀ * (star Um)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = J * Um * Jᵀ := by rw [hUtstar, Matrix.mul_one, hJT]; simp
      have hUT : Umᵀ = Jᵀ * star Um * J := by
        calc Umᵀ = Jᵀ * (J * Umᵀ) := by rw [← Matrix.mul_assoc, hJtJ, Matrix.one_mul]
          _ = Jᵀ * ((star Um * Um) * J * Umᵀ) := by
                rw [DysonUnitaryGroup.star_mul_self U, Matrix.one_mul]
          _ = Jᵀ * star Um * (Um * J * Umᵀ) := by simp only [Matrix.mul_assoc]
          _ = Jᵀ * star Um * J := by rw [hUsymp]
      have hHt : Hmᵀ = J * Hm * Jᵀ := (isDysonSelfDual_symplectic_iff Hm).mp H.isDysonSelfDual
      have hJTsq : Jᵀ * Jᵀ = -1 := by rw [hJT, neg_mul, mul_neg, neg_neg, hJsq]
      change IsDysonSelfDual DysonIndex.symplectic N (Um * Hm * star Um)
      rw [isDysonSelfDual_symplectic_iff, Matrix.transpose_mul, Matrix.transpose_mul,
        hstarUt, hHt, hUT]
      calc J * Um * Jᵀ * (J * Hm * Jᵀ * (Jᵀ * star Um * J))
          = J * Um * (Jᵀ * J) * Hm * (Jᵀ * Jᵀ) * star Um * J := by simp only [Matrix.mul_assoc]
        _ = J * (Um * Hm * star Um) * Jᵀ := by
              rw [hJtJ, hJTsq, hJT]; simp only [Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
                Matrix.mul_assoc]

/-- Unitary conjugation $H \mapsto U H U^*$ of `DysonHermMatrix β N` by
`U : DysonUnitaryGroup β N`. -/
def dysonHermAd (β : DysonIndex) {N : ℕ} (U : DysonUnitaryGroup β N)
    (H : DysonHermMatrix β N) : DysonHermMatrix β N :=
  ⟨(U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
      (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
      star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ),
    conj_mem_dysonHermSubmodule β U H⟩

theorem dysonHermAd_def (β : DysonIndex) {N : ℕ} (U : DysonUnitaryGroup β N)
    (H : DysonHermMatrix β N) :
    dysonHermAd β U H =
      ⟨(U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
          (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
          star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ),
        conj_mem_dysonHermSubmodule β U H⟩ := by rfl

@[simp] theorem dysonHermAd_coe (β : DysonIndex) {N : ℕ} (U : DysonUnitaryGroup β N)
    (H : DysonHermMatrix β N) :
    ((dysonHermAd β U H : DysonHermMatrix β N) :
        Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) =
      (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) := by rfl

@[simp] theorem dysonHermAd_one (β : DysonIndex) {N : ℕ} (H : DysonHermMatrix β N) :
    dysonHermAd β 1 H = H := by ext i j; simp

/-- Multiplicativity of the conjugation action `dysonHermAd`. -/
theorem dysonHermAd_mul (β : DysonIndex) {N : ℕ} (U V : DysonUnitaryGroup β N)
    (H : DysonHermMatrix β N) :
    dysonHermAd β (U * V) H = dysonHermAd β U (dysonHermAd β V H) := by
  ext i j; simp [star_mul, Matrix.mul_assoc]

/-- Joint continuity of `dysonHermAd` on `DysonUnitaryGroup β N × DysonHermMatrix β N`. -/
@[fun_prop] theorem continuous_dysonHermAd (β : DysonIndex) (N : ℕ) :
    Continuous (fun p : DysonUnitaryGroup β N × DysonHermMatrix β N ↦
      dysonHermAd β p.1 p.2) := by
  rw [continuous_induced_rng]
  have hU : Continuous (fun p : DysonUnitaryGroup β N × DysonHermMatrix β N ↦
      (p.1 : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have hH : Continuous (fun p : DysonUnitaryGroup β N × DysonHermMatrix β N ↦
      (p.2 : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((hU.mul hH).mul hU.star)

/-- Real block-diagonal matrices `dysonDiagBlock β (fun i ↦ (r i : ℂ))` lie in
`dysonHermSubmodule β N`. -/
theorem dysonDiagBlock_mem_dysonHermSubmodule (β : DysonIndex) {N : ℕ}
    (r : Fin N → ℝ) :
    dysonDiagBlock β (fun i ↦ (r i : ℂ)) ∈ dysonHermSubmodule β N := by
  rw [mem_dysonHermSubmodule_iff]; refine ⟨?_, ?_⟩
  · change (dysonDiagBlock β (fun i ↦ (r i : ℂ)))ᴴ = dysonDiagBlock β (fun i ↦ (r i : ℂ))
    ext i j; rw [Matrix.conjTranspose_apply, dysonDiagBlock_def]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · rcases β.eq_cases with rfl | rfl | rfl
    · rw [isDysonSelfDual_orthogonal_iff, dysonDiagBlock_def, Matrix.diagonal_transpose]
    · exact isDysonSelfDual_unitary _
    · rw [isDysonSelfDual_symplectic_iff]
      let D := dysonDiagBlock DysonIndex.symplectic (fun i ↦ (r i : ℂ))
      let J := dysonSymplecticForm DysonIndex.symplectic N
      have hDt : Dᵀ = D := by dsimp only [D]; rw [dysonDiagBlock_def, Matrix.diagonal_transpose]
      have hcomm : D * J = J * D := dysonDiagBlock_symplectic_comm (fun i ↦ (r i : ℂ))
      have hJT : Jᵀ = -J := by
        dsimp only [J]; rw [dysonSymplecticForm_transpose, DysonIndex.symplectic_val]; simp
      have hJsq : J * J = -1 := by
        dsimp only [J]; rw [dysonSymplecticForm_sq, DysonIndex.symplectic_val]; simp
      have hJJt : J * Jᵀ = 1 := by rw [hJT, mul_neg, hJsq, neg_neg]
      calc Dᵀ = D * (J * Jᵀ) := by rw [hDt, hJJt, Matrix.mul_one]
        _ = (D * J) * Jᵀ := by rw [Matrix.mul_assoc]
        _ = J * D * Jᵀ := by rw [hcomm]

/-- Canonical embedding of real eigenvalue vectors `r : Fin N → ℝ` as block-diagonal matrices
in `DysonHermMatrix β N`. -/
def dysonHermDiag (β : DysonIndex) {N : ℕ} (r : Fin N → ℝ) : DysonHermMatrix β N :=
  ⟨dysonDiagBlock β (fun i ↦ (r i : ℂ)), dysonDiagBlock_mem_dysonHermSubmodule β r⟩

theorem dysonHermDiag_def (β : DysonIndex) {N : ℕ} (r : Fin N → ℝ) :
    dysonHermDiag β r =
      ⟨dysonDiagBlock β (fun i ↦ (r i : ℂ)), dysonDiagBlock_mem_dysonHermSubmodule β r⟩ := by rfl

@[simp] theorem dysonHermDiag_coe (β : DysonIndex) {N : ℕ} (r : Fin N → ℝ) :
    ((dysonHermDiag β r : DysonHermMatrix β N) :
        Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) =
      dysonDiagBlock β (fun i ↦ (r i : ℂ)) := by rfl

@[simp] theorem dysonHermDiag_zero (β : DysonIndex) (N : ℕ) :
    dysonHermDiag β (0 : Fin N → ℝ) = 0 := by
  ext i j; rw [dysonHermDiag_coe, dysonDiagBlock_def]; by_cases h : i = j <;> simp [h]

@[simp] theorem dysonHermDiag_add (β : DysonIndex) {N : ℕ} (r₁ r₂ : Fin N → ℝ) :
    dysonHermDiag β (r₁ + r₂) = dysonHermDiag β r₁ + dysonHermDiag β r₂ := by
  ext i j
  rw [Submodule.coe_add, Matrix.add_apply, dysonHermDiag_coe, dysonHermDiag_coe,
    dysonHermDiag_coe, dysonDiagBlock_def, dysonDiagBlock_def, dysonDiagBlock_def]
  by_cases h : i = j <;> simp [h]

@[simp] theorem dysonHermDiag_smul (β : DysonIndex) {N : ℕ} (c : ℝ) (r : Fin N → ℝ) :
    dysonHermDiag β (c • r) = c • dysonHermDiag β r := by
  ext i j
  rw [SetLike.val_smul, Matrix.smul_apply, dysonHermDiag_coe, dysonHermDiag_coe,
    dysonDiagBlock_def, dysonDiagBlock_def]
  by_cases h : i = j <;> simp [h]

/-- Trace of a diagonal Dyson Hermitian matrix `dysonHermDiag β r`. -/
theorem dysonHermDiag_trace (β : DysonIndex) {N : ℕ} (r : Fin N → ℝ) :
    Matrix.trace (dysonHermDiag β r :
        Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) =
      (β.gamma2 : ℂ) * ∑ n : Fin N, (r n : ℂ) := by
  rw [dysonHermDiag_coe, trace_dysonDiagBlock]

/-- Continuity of `dysonHermDiag β`. -/
@[fun_prop] theorem continuous_dysonHermDiag (β : DysonIndex) (N : ℕ) :
    Continuous (dysonHermDiag β : (Fin N → ℝ) → DysonHermMatrix β N) := by
  rw [continuous_induced_rng]; refine continuous_matrix fun i j ↦ ?_
  dsimp only [Function.comp_def]; simp_rw [dysonHermDiag_coe, dysonDiagBlock_def]
  by_cases hij : i = j
  · subst hij
    simpa [Function.comp_def, Matrix.diagonal_apply_eq] using
      Complex.continuous_ofReal.comp (continuous_apply _)
  · simpa [Matrix.diagonal_apply_ne _ hij] using continuous_const

/-- Canonical homeomorphism identifying `DysonHermMatrix β N` with Euclidean space
`EuclideanSpace ℝ (Fin (β.realDimHerm N))`. -/
def dysonHermToEuclidean (β : DysonIndex) (N : ℕ) :
    DysonHermMatrix β N ≃ₜ EuclideanSpace ℝ (Fin (β.realDimHerm N)) where
  toEquiv := (DysonHermMatrix.coordEquiv β N).toEquiv.trans
    (WithLp.equiv 2 (Fin (β.realDimHerm N) → ℝ)).symm
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (β.realDimHerm N) ↦ ℝ)).comp
      (DysonHermMatrix.continuous_coordEquiv β N)
  continuous_invFun :=
    (DysonHermMatrix.continuous_coordEquiv_symm β N).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin (β.realDimHerm N) ↦ ℝ))

theorem dysonHermToEuclidean_def (β : DysonIndex) (N : ℕ) :
    dysonHermToEuclidean β N =
      { toEquiv := (DysonHermMatrix.coordEquiv β N).toEquiv.trans
          (WithLp.equiv 2 (Fin (β.realDimHerm N) → ℝ)).symm
        continuous_toFun :=
          (PiLp.continuous_toLp 2 (fun _ : Fin (β.realDimHerm N) ↦ ℝ)).comp
            (DysonHermMatrix.continuous_coordEquiv β N)
        continuous_invFun :=
          (DysonHermMatrix.continuous_coordEquiv_symm β N).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin (β.realDimHerm N) ↦ ℝ)) } := by rfl

@[simp] theorem dysonHermToEuclidean_apply (β : DysonIndex) (N : ℕ) (H : DysonHermMatrix β N) :
    dysonHermToEuclidean β N H = WithLp.toLp 2 (DysonHermMatrix.coordEquiv β N H) := by rfl

@[simp] theorem dysonHermToEuclidean_symm_apply (β : DysonIndex) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (β.realDimHerm N))) :
    (dysonHermToEuclidean β N).symm x =
      (DysonHermMatrix.coordEquiv β N).symm (WithLp.ofLp x) := by rfl

/-- Canonical real linear isomorphism identifying `DysonHermMatrix β N` with
`EuclideanSpace ℝ (Fin (β.realDimHerm N))`. -/
def dysonHermToEuclideanLinear (β : DysonIndex) (N : ℕ) :
    DysonHermMatrix β N ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (β.realDimHerm N)) :=
  (DysonHermMatrix.coordEquiv β N).trans (WithLp.linearEquiv 2 ℝ (Fin (β.realDimHerm N) → ℝ)).symm

theorem dysonHermToEuclideanLinear_def (β : DysonIndex) (N : ℕ) :
    dysonHermToEuclideanLinear β N =
      (DysonHermMatrix.coordEquiv β N).trans
        (WithLp.linearEquiv 2 ℝ (Fin (β.realDimHerm N) → ℝ)).symm := by rfl

@[simp] theorem dysonHermToEuclideanLinear_apply (β : DysonIndex) (N : ℕ)
    (H : DysonHermMatrix β N) :
    dysonHermToEuclideanLinear β N H =
      WithLp.toLp 2 (DysonHermMatrix.coordEquiv β N H) := by rfl

@[simp] theorem dysonHermToEuclideanLinear_symm_apply (β : DysonIndex) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (β.realDimHerm N))) :
    (dysonHermToEuclideanLinear β N).symm x =
      (DysonHermMatrix.coordEquiv β N).symm (WithLp.ofLp x) := by rfl

/-- `dysonHermToEuclidean` and `dysonHermToEuclideanLinear` agree pointwise. -/
theorem dysonHermToEuclidean_eq_linear (β : DysonIndex) (N : ℕ) (H : DysonHermMatrix β N) :
    dysonHermToEuclidean β N H = dysonHermToEuclideanLinear β N H := by rfl

/-- Pushing forward `dysonHermVolume β N` along `dysonHermToEuclidean β N` yields the
canonical Lebesgue measure `volume` on `EuclideanSpace ℝ (Fin (β.realDimHerm N))`. -/
theorem dysonHermVolume_map_dysonHermToEuclidean (β : DysonIndex) (N : ℕ) :
    Measure.map (dysonHermToEuclidean β N) (dysonHermVolume β N) = volume := by
  rw [dysonHermVolume_def, Measure.map_map (dysonHermToEuclidean β N).continuous.measurable
    (DysonHermMatrix.continuous_coordEquiv_symm β N).measurable]
  have hcomp :
      (dysonHermToEuclidean β N ∘ (DysonHermMatrix.coordEquiv β N).symm) =
        ⇑(MeasurableEquiv.toLp 2 (Fin (β.realDimHerm N) → ℝ)) := by ext x i; simp
  rw [hcomp]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (β.realDimHerm N))).symm.map_eq

/-- Change-of-variables identity converting an integral over `DysonHermMatrix β N` with respect
to `dysonHermVolume β N` into a Euclidean integral over
`EuclideanSpace ℝ (Fin (β.realDimHerm N))`. -/
theorem dysonHerm_integral_coord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : DysonIndex) (N : ℕ) (f : EuclideanSpace ℝ (Fin (β.realDimHerm N)) → F) :
    ∫ H : DysonHermMatrix β N, f (dysonHermToEuclidean β N H) ∂(dysonHermVolume β N) =
      ∫ x : EuclideanSpace ℝ (Fin (β.realDimHerm N)), f x := by
  rw [← dysonHermVolume_map_dysonHermToEuclidean β N]
  exact ((dysonHermToEuclidean β N).toMeasurableEquiv.measurableEmbedding.integral_map f).symm

/-- Matrix Fourier transform of `f : DysonHermMatrix β c → ℂ` evaluated at `σ`. -/
def dysonHermFourier (β : DysonIndex) (c : ℕ) (f : DysonHermMatrix β c → ℂ)
    (σ : DysonHermMatrix β c) : ℂ :=
  ∫ ρ : DysonHermMatrix β c, f ρ * Complex.exp (-Complex.I * Matrix.trace
    ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
      (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ))) ∂(dysonHermVolume β c)

theorem dysonHermFourier_def (β : DysonIndex) (c : ℕ) (f : DysonHermMatrix β c → ℂ)
    (σ : DysonHermMatrix β c) :
    dysonHermFourier β c f σ =
      ∫ ρ : DysonHermMatrix β c, f ρ * Complex.exp (-Complex.I * Matrix.trace
        ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
          (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ))) ∂(dysonHermVolume β c) := by
  rfl

/-- Branch-cut-free principal right-half-plane power
$\det(-i(\sigma + i\varepsilon I))^{-a/\gamma_1(\beta)}$ defined via logarithmic path
integration along $t \in [0, 1]$. -/
def dysonDetInvShift (β : DysonIndex) (c a : ℕ) (ε : ℝ) (σ : DysonHermMatrix β c) : ℂ :=
  (((Real.rpow ε (-((β.gamma2 * c * a : ℝ) / (β.gamma1 : ℝ))) : ℝ) : ℂ)) *
    Complex.exp (((a : ℂ) / (β.gamma1 : ℂ)) * Complex.I *
      ∫ t in (0 : ℝ)..1, Matrix.trace
        (((ε : ℂ) • 1 - (t : ℂ) • (Complex.I •
          (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))⁻¹ *
          (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))

theorem dysonDetInvShift_def (β : DysonIndex) (c a : ℕ) (ε : ℝ) (σ : DysonHermMatrix β c) :
    dysonDetInvShift β c a ε σ =
      (((Real.rpow ε (-((β.gamma2 * c * a : ℝ) / (β.gamma1 : ℝ))) : ℝ) : ℂ)) *
        Complex.exp (((a : ℂ) / (β.gamma1 : ℂ)) * Complex.I *
          ∫ t in (0 : ℝ)..1, Matrix.trace
            (((ε : ℂ) • 1 - (t : ℂ) • (Complex.I •
              (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))⁻¹ *
              (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ))) := by rfl

/-- Evaluation of `dysonDetInvShift` at the zero matrix $\sigma = 0$ for $\varepsilon > 0$. -/
theorem dysonDetInvShift_zero (β : DysonIndex) (c a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    dysonDetInvShift β c a ε 0 =
      (ε : ℂ) ^ (-((β.gamma2 : ℂ) * (c : ℂ) * (a : ℂ) / (β.gamma1 : ℂ))) := by
  rw [dysonDetInvShift_def]
  simp only [ZeroMemClass.coe_zero, smul_zero, sub_zero, Matrix.trace_zero,
    intervalIntegral.integral_zero, mul_zero, Complex.exp_zero, mul_one]
  change ((ε ^ (-((β.gamma2 * c * a : ℝ) / (β.gamma1 : ℝ))) : ℝ) : ℂ) =
    (ε : ℂ) ^ (-((β.gamma2 : ℂ) * (c : ℂ) * (a : ℂ) / (β.gamma1 : ℂ)))
  rw [Complex.ofReal_cpow hε.le]; push_cast; rfl

private lemma scalar_one_inv {n : Type*} [Fintype n] [DecidableEq n] {z : ℂ} (hz : z ≠ 0) :
    (z • (1 : Matrix n n ℂ))⁻¹ = z⁻¹ • (1 : Matrix n n ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hz, one_smul]

/-- Exact evaluation of `dysonDetInvShift` in dimension $c = 1$ via the complex logarithm
fundamental theorem of calculus along $t \in [0, 1]$. -/
theorem dysonDetInvShift_dim_one (β : DysonIndex) (a : ℕ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    dysonDetInvShift β 1 a ε (dysonHermDiag β (fun _ : Fin 1 ↦ x)) =
      ((ε : ℂ) - Complex.I * (x : ℂ)) ^ (-((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ))) := by
  rw [dysonDetInvShift_def]
  have hdiag : ((dysonHermDiag β (fun _ : Fin 1 ↦ x) : DysonHermMatrix β 1) :
      Matrix (Fin (β.gamma2 * 1)) (Fin (β.gamma2 * 1)) ℂ) =
      (x : ℂ) • (1 : Matrix (Fin (β.gamma2 * 1)) (Fin (β.gamma2 * 1)) ℂ) := by
    ext i j; rw [dysonHermDiag_coe, dysonDiagBlock_def]
    by_cases hij : i = j <;> simp [hij]
  have hz_ne : ∀ t : ℝ, (ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ) ≠ 0 := by
    intro t ht; have hre := congrArg Complex.re ht; simp at hre; linarith
  have htr : ∀ t : ℝ,
      Matrix.trace
        (((ε : ℂ) • (1 : Matrix (Fin (β.gamma2 * 1)) (Fin (β.gamma2 * 1)) ℂ) -
          (t : ℂ) • (Complex.I •
            ((dysonHermDiag β (fun _ : Fin 1 ↦ x) : DysonHermMatrix β 1) :
              Matrix (Fin (β.gamma2 * 1)) (Fin (β.gamma2 * 1)) ℂ)))⁻¹ *
          ((dysonHermDiag β (fun _ : Fin 1 ↦ x) : DysonHermMatrix β 1) :
            Matrix (Fin (β.gamma2 * 1)) (Fin (β.gamma2 * 1)) ℂ)) =
        (β.gamma2 : ℂ) * ((x : ℂ) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) := by
    intro t; rw [hdiag]
    have hmat :
        (ε : ℂ) • (1 : Matrix (Fin (β.gamma2 * 1)) (Fin (β.gamma2 * 1)) ℂ) -
          (t : ℂ) • (Complex.I • ((x : ℂ) • 1)) =
        ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ)) • 1 := by
      rw [smul_smul, smul_smul, ← sub_smul]; congr 1; ring
    rw [hmat, scalar_one_inv (hz_ne t), Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, mul_one, smul_eq_mul,
      div_eq_inv_mul]
    ring
  simp_rw [htr]
  have hcurve : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (ε : ℂ) - Complex.I * (s : ℂ) * (x : ℂ))
        (-Complex.I * (x : ℂ)) t := fun t ↦ by
    have hsub := (hasDerivAt_const t (ε : ℂ)).sub
      ((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (x : ℂ)))
    convert hsub using 1
    · funext s; dsimp only [id, Pi.sub_apply]; ring
    · simp
  have hlogDeriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.log ((ε : ℂ) - Complex.I * (s : ℂ) * (x : ℂ)))
        ((-Complex.I * (x : ℂ)) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) t := fun t _ ↦
    (hcurve t).clog_real (by rw [Complex.mem_slitPlane_iff]; left; simp [hε])
  have hint_deriv : IntervalIntegrable
      (fun t : ℝ ↦ (-Complex.I * (x : ℂ)) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ)))
      volume 0 1 :=
    (Continuous.continuousOn (continuous_const.div (continuous_const.sub
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      hz_ne)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlogDeriv hint_deriv
  have hlog_int :
      ∫ t in (0 : ℝ)..1,
        (β.gamma2 : ℂ) * ((x : ℂ) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) =
      Complex.I * (β.gamma2 : ℂ) *
        (Complex.log ((ε : ℂ) - Complex.I * (x : ℂ)) - Complex.log (ε : ℂ)) := by
    have hrewrite :
        (fun t : ℝ ↦ (β.gamma2 : ℂ) *
          ((x : ℂ) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ)))) =
        fun t : ℝ ↦ (Complex.I * (β.gamma2 : ℂ)) *
          ((-Complex.I * (x : ℂ)) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) := by
      ext t
      calc (β.gamma2 : ℂ) * ((x : ℂ) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ)))
          = (-(Complex.I * Complex.I) * (β.gamma2 : ℂ)) *
              ((x : ℂ) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) := by
                rw [Complex.I_mul_I, neg_neg, one_mul]
        _ = (Complex.I * (β.gamma2 : ℂ)) *
              ((-Complex.I * (x : ℂ)) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) := by ring
    rw [hrewrite, intervalIntegral.integral_const_mul]
    simpa [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, sub_zero] using
      congrArg (fun z ↦ Complex.I * (β.gamma2 : ℂ) * z) hftc
  rw [hlog_int]
  set w : ℂ := -((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ))
  have hexp_arg :
      ((a : ℂ) / (β.gamma1 : ℂ)) * Complex.I *
        (Complex.I * (β.gamma2 : ℂ) *
          (Complex.log ((ε : ℂ) - Complex.I * (x : ℂ)) - Complex.log (ε : ℂ))) =
      Complex.log ((ε : ℂ) - Complex.I * (x : ℂ)) * w - Complex.log (ε : ℂ) * w := by
    dsimp only [w]
    calc ((a : ℂ) / (β.gamma1 : ℂ)) * Complex.I * (Complex.I * (β.gamma2 : ℂ) *
          (Complex.log ((ε : ℂ) - Complex.I * (x : ℂ)) - Complex.log (ε : ℂ)))
        = (Complex.I * Complex.I) * ((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ)) *
            (Complex.log ((ε : ℂ) - Complex.I * (x : ℂ)) - Complex.log (ε : ℂ)) := by ring
      _ = Complex.log ((ε : ℂ) - Complex.I * (x : ℂ)) *
            (-((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ))) -
            Complex.log (ε : ℂ) * (-((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ))) := by
              rw [Complex.I_mul_I]; ring
  rw [hexp_arg, Complex.exp_sub,
    ← Complex.cpow_def_of_ne_zero (by simpa using hz_ne 1),
    ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne')]
  have hpre :
      (((ε ^ (-((β.gamma2 : ℝ) * (1 : ℝ) * (a : ℝ) / (β.gamma1 : ℝ))) : ℝ) : ℂ)) =
        (ε : ℂ) ^ w := by
    rw [Complex.ofReal_cpow hε.le]; dsimp only [w]; push_cast; simp
  have heps_ne : (ε : ℂ) ^ w ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hε.ne'))
  change ((ε ^ (-((β.gamma2 * (1 : ℕ) * a : ℝ) / (β.gamma1 : ℝ))) : ℝ) : ℂ) *
      (((ε : ℂ) - Complex.I * (x : ℂ)) ^ w / (ε : ℂ) ^ w) = ((ε : ℂ) - Complex.I * (x : ℂ)) ^ w
  have hcast_eq : -((β.gamma2 * (1 : ℕ) * a : ℝ) / (β.gamma1 : ℝ)) =
      -((β.gamma2 : ℝ) * (1 : ℝ) * (a : ℝ) / (β.gamma1 : ℝ)) := by push_cast; rfl
  rw [hcast_eq, hpre, mul_div_cancel₀ _ heps_ne]

/-- Real Hermitian eigenvalue Vandermonde product $\prod_{0 \le n < m < d} |r_n - r_m|^\beta$. -/
def dysonHermVandermonde (β : DysonIndex) (d : ℕ) (r : Fin d → ℝ) : ℝ :=
  ∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |r n - r m| ^ (β : ℝ)

theorem dysonHermVandermonde_def (β : DysonIndex) (d : ℕ) (r : Fin d → ℝ) :
    dysonHermVandermonde β d r =
      ∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |r n - r m| ^ (β : ℝ) := by rfl

@[simp] theorem dysonHermVandermonde_zero (β : DysonIndex) (r : Fin 0 → ℝ) :
    dysonHermVandermonde β 0 r = 1 := by simp [dysonHermVandermonde_def]

@[simp] theorem dysonHermVandermonde_one (β : DysonIndex) (r : Fin 1 → ℝ) :
    dysonHermVandermonde β 1 r = 1 := by simp [dysonHermVandermonde_def]

/-! ### Section 2: Atomic Published Random Matrix Harmonic Analysis Pillars -/

private lemma posDef_dysonConj_iff (β : DysonIndex) (c : ℕ) (U : DysonUnitaryGroup β c)
    (ρ : DysonHermMatrix β c) :
    ((dysonConjLinearEquiv β c U ρ : DysonHermMatrix β c) :
        Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).PosDef ↔
      (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).PosDef := by
  let Um : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ := U
  have hmulVec_inj : Function.Injective Um.mulVec := by
    intro x y hxy
    have h1 := congrArg (star Um).mulVec hxy
    simpa [Matrix.mulVec_mulVec, Um, DysonUnitaryGroup.star_mul_self] using h1
  have hvecMul_inj : Function.Injective (fun v ↦ v ᵥ* Um) := by
    intro x y hxy
    have h1 := congrArg (fun v ↦ v ᵥ* star Um) hxy
    simpa [Matrix.vecMul_vecMul, Um, DysonUnitaryGroup.mul_star_self] using h1
  constructor
  · intro h
    have hconj := h.conjTranspose_mul_mul_same hmulVec_inj
    rw [dysonConjLinearEquiv_coe] at hconj
    have heq : Umᴴ * (Um * (ρ : Matrix _ _ ℂ) * star Um) * Um = (ρ : Matrix _ _ ℂ) := by
      rw [← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      simp only [Um, DysonUnitaryGroup.star_mul_self, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_one]
    rwa [heq] at hconj
  · intro h
    rw [dysonConjLinearEquiv_coe, Matrix.star_eq_conjTranspose]
    exact h.mul_mul_conjTranspose_same hvecMul_inj

private lemma integral_wishart_laplace_dysonHerm (β : DysonIndex) (c a : ℕ) (hca : c ≤ a)
    {ε : ℝ} (hε : 0 < ε) (σ : DysonHermMatrix β c) :
    ∫ ρ in {ρ : DysonHermMatrix β c |
        (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).PosDef},
      ((Real.rpow (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det.re
        (superbosonizationKappa β a c 0) : ℝ) : ℂ) *
        Complex.exp (-(ε : ℂ) *
          Matrix.trace (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)) *
        Complex.exp (Complex.I * Matrix.trace
          ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
            (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
      ∂(dysonHermVolume β c) =
      (((((2 * Real.pi / (β.gamma2 : ℝ)) ^ c *
          (Real.pi / (β.gamma2 : ℝ)) ^ ((β : ℕ) * (c * (c - 1) / 2))) /
          inghamSiegelConst β (a - c) c) : ℝ) : ℂ) *
        dysonDetInvShift β c a ε σ := by
  obtain ⟨U, r, hσ⟩ := exists_dysonUnitaryGroup_conj_dysonDiagBlock β c σ
  let P : Set (DysonHermMatrix β c) :=
    {ρ : DysonHermMatrix β c |
      (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).PosDef}
  let e : DysonHermMatrix β c ≃ᵐ DysonHermMatrix β c :=
    ((dysonConjLinearEquiv β c U).toContinuousLinearEquiv.toHomeomorph).toMeasurableEquiv
  have hmp : MeasurePreserving e (dysonHermVolume β c) (dysonHermVolume β c) :=
    measurePreserving_dysonConj β c U
  have hpre : e ⁻¹' P = P := by
    ext ρ; exact posDef_dysonConj_iff β c U ρ
  have hchange :=
    hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun ρ : DysonHermMatrix β c ↦
        ((Real.rpow (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det.re
          (superbosonizationKappa β a c 0) : ℝ) : ℂ) *
          Complex.exp (-(ε : ℂ) *
            Matrix.trace (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)) *
          Complex.exp (Complex.I * Matrix.trace
            ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
              (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))) P
  rw [hpre] at hchange
  rw [← hchange]
  have hdet_conj : ∀ ρ : DysonHermMatrix β c,
      ((e ρ : DysonHermMatrix β c) :
        Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det =
      (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det := fun ρ ↦ by
    change ((dysonConjLinearEquiv β c U ρ).val).det = _
    rw [dysonConjLinearEquiv_coe, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, DysonUnitaryGroup.mul_star_self, Matrix.det_one, one_mul]
  have htr_conj : ∀ ρ : DysonHermMatrix β c,
      Matrix.trace ((e ρ : DysonHermMatrix β c) :
        Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) =
      Matrix.trace (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) := fun ρ ↦ by
    change Matrix.trace ((dysonConjLinearEquiv β c U ρ).val) = _
    rw [dysonConjLinearEquiv_coe, Matrix.trace_mul_cycle, DysonUnitaryGroup.star_mul_self,
      Matrix.one_mul]
  have htr_mul : ∀ ρ : DysonHermMatrix β c,
      Matrix.trace (((e ρ : DysonHermMatrix β c) :
          Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
        (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)) =
      Matrix.trace ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
        dysonDiagBlock β (fun i ↦ (r i : ℂ))) := fun ρ ↦ by
    change Matrix.trace ((dysonConjLinearEquiv β c U ρ).val * σ.val) = _
    rw [dysonConjLinearEquiv_coe, hσ]
    have hprod : (U : Matrix _ _ ℂ) * (ρ : Matrix _ _ ℂ) * star (U : Matrix _ _ ℂ) *
        ((U : Matrix _ _ ℂ) * dysonDiagBlock β (fun i ↦ (r i : ℂ)) * star (U : Matrix _ _ ℂ)) =
        (U : Matrix _ _ ℂ) * ((ρ : Matrix _ _ ℂ) * dysonDiagBlock β (fun i ↦ (r i : ℂ))) *
          star (U : Matrix _ _ ℂ) := by
      let Um : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ := U
      change Um * (ρ : Matrix _ _ ℂ) * star Um *
          (Um * dysonDiagBlock β (fun i ↦ (r i : ℂ)) * star Um) =
        Um * ((ρ : Matrix _ _ ℂ) * dysonDiagBlock β (fun i ↦ (r i : ℂ))) * star Um
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star Um) Um, DysonUnitaryGroup.star_mul_self U, Matrix.one_mul]
    rw [hprod, Matrix.trace_mul_cycle, DysonUnitaryGroup.star_mul_self, Matrix.one_mul]
  have hfun :
      (fun ρ : DysonHermMatrix β c ↦
        ((Real.rpow ((e ρ : DysonHermMatrix β c) :
            Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det.re
          (superbosonizationKappa β a c 0) : ℝ) : ℂ) *
          Complex.exp (-(ε : ℂ) *
            Matrix.trace ((e ρ : DysonHermMatrix β c) :
              Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)) *
          Complex.exp (Complex.I * Matrix.trace
            (((e ρ : DysonHermMatrix β c) :
                Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
              (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))) =
      fun ρ : DysonHermMatrix β c ↦
        ((Real.rpow (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det.re
          (superbosonizationKappa β a c 0) : ℝ) : ℂ) *
          Complex.exp (-(ε : ℂ) *
            Matrix.trace (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) +
            Complex.I * Matrix.trace
              ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                dysonDiagBlock β (fun i ↦ (r i : ℂ)))) := by
    ext ρ; rw [hdet_conj, htr_conj, htr_mul, mul_assoc, ← Complex.exp_add]
  rw [hfun, integral_dysonHerm_posDef_wishart_laplace_diag β c a hca hε r,
    ← dysonDetInvShift_eval_spectral β c a hε U r σ hσ, dysonDetInvShift_def]

/-- **Ingham--Siegel regularized Hermitian matrix Fourier inversion identity** (Ingham 1933,
*Proc. Cambridge Philos. Soc.* 29, 271--276; Siegel 1935, *Ann. of Math.* 36, 527--606,
Lemma 1; Fyodorov 2002, *Nucl. Phys. B* 621, 643--674): for $c \le a$, $\varepsilon > 0$, and any
Schwartz test function $g$ on $\mathcal{H}_\beta(c)$, integrating the matrix Fourier transform
against the regularized inverse determinant $\det(-i(\sigma + i\varepsilon I))^{-a/\gamma_1(\beta)}$
evaluates to $G_{a-c, c}^{(\beta)}$ times the Wishart integral over positive definite matrices
$\rho \in \mathcal{H}_\beta(c)$. -/
theorem inghamSiegel_herm_det_inv_fourier
    (β : DysonIndex) (c a : ℕ) (hca : c ≤ a) {ε : ℝ} (hε : 0 < ε)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin (β.realDimHerm c))) ℂ) :
    ∫ σ : DysonHermMatrix β c,
      dysonHermFourier β c (fun ρ ↦ g (dysonHermToEuclidean β c ρ)) σ *
        dysonDetInvShift β c a ε σ ∂(dysonHermVolume β c) =
      (inghamSiegelConst β (a - c) c : ℂ) *
        ∫ ρ in {ρ : DysonHermMatrix β c |
            (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).PosDef},
          g (dysonHermToEuclidean β c ρ) *
            ((Real.rpow (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det.re
              (superbosonizationKappa β a c 0) : ℝ) : ℂ) *
            Complex.exp (-(ε : ℂ) *
              Matrix.trace (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ))
          ∂(dysonHermVolume β c) := by
  let P : Set (DysonHermMatrix β c) :=
    {ρ : DysonHermMatrix β c |
      (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).PosDef}
  let C_inv : ℝ := (2 * Real.pi / (β.gamma2 : ℝ)) ^ c *
    (Real.pi / (β.gamma2 : ℝ)) ^ ((β : ℕ) * (c * (c - 1) / 2))
  have hC_pos : 0 < C_inv := by
    have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
    dsimp only [C_inv]; positivity
  have hG_pos : 0 < inghamSiegelConst β (a - c) c := inghamSiegelConst_pos β (a - c) c
  let fhat : DysonHermMatrix β c → ℂ :=
    dysonHermFourier β c (fun ρ ↦ g (dysonHermToEuclidean β c ρ))
  let w : DysonHermMatrix β c → ℂ := fun ρ ↦
    ((Real.rpow (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det.re
      (superbosonizationKappa β a c 0) : ℝ) : ℂ) *
      Complex.exp (-(ε : ℂ) *
        Matrix.trace (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ))
  have hdet_eq : ∀ σ : DysonHermMatrix β c,
      dysonDetInvShift β c a ε σ =
        ((inghamSiegelConst β (a - c) c / C_inv : ℝ) : ℂ) *
          ∫ ρ in P, w ρ * Complex.exp (Complex.I * Matrix.trace
            ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
              (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
            ∂(dysonHermVolume β c) := fun σ ↦ by
    have hlap := integral_wishart_laplace_dysonHerm β c a hca hε σ
    have hcoeff : ((inghamSiegelConst β (a - c) c / C_inv : ℝ) : ℂ) *
        ((C_inv / inghamSiegelConst β (a - c) c : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]; norm_cast; field_simp [hC_pos.ne', hG_pos.ne']
    calc dysonDetInvShift β c a ε σ
        = ((inghamSiegelConst β (a - c) c / C_inv : ℝ) : ℂ) *
            (((C_inv / inghamSiegelConst β (a - c) c : ℝ) : ℂ) *
              dysonDetInvShift β c a ε σ) := by
            rw [← mul_assoc, hcoeff, one_mul]
      _ = _ := by rw [← hlap]
  have hfhat_eq : fhat = fun σ : DysonHermMatrix β c ↦
      ∫ ρ : DysonHermMatrix β c,
        g (WithLp.toLp 2 (DysonHermMatrix.coordEquiv β c ρ)) *
          Complex.exp (-Complex.I * Matrix.trace
            ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
              (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
        ∂(dysonHermVolume β c) := by
    funext σ; rw [show fhat σ = dysonHermFourier β c (fun ρ ↦ g (dysonHermToEuclidean β c ρ)) σ
      from rfl, dysonHermFourier_def]; rfl
  have hfhat_int : Integrable fhat (dysonHermVolume β c) := by
    rw [hfhat_eq]; exact integrable_dysonHerm_fourier_schwartz β c g
  have hw_int : Integrable w ((dysonHermVolume β c).restrict P) :=
    integrableOn_dysonHerm_posDef_det_rpow_mul_exp β c a hca hε
  have hphase_meas : Measurable (fun p : DysonHermMatrix β c × DysonHermMatrix β c ↦
      Complex.exp (Complex.I * Matrix.trace
        ((p.2 : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
          (p.1 : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))) := by
    have hfun : (fun p : DysonHermMatrix β c × DysonHermMatrix β c ↦
        Complex.exp (Complex.I * Matrix.trace
          ((p.2 : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
            (p.1 : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))) =
      fun p ↦ Complex.exp (Complex.I * ∑ i : Fin (β.realDimHerm c),
        ((dysonHermTraceWeight β c i * DysonHermMatrix.coordEquiv β c p.2 i *
          DysonHermMatrix.coordEquiv β c p.1 i : ℝ) : ℂ)) := by
      ext p; rw [DysonHermMatrix.trace_mul_eq_sum_coordEquiv]
    rw [hfun]
    have hc1 : Measurable (fun p : DysonHermMatrix β c × DysonHermMatrix β c ↦
        DysonHermMatrix.coordEquiv β c p.1) :=
      (DysonHermMatrix.continuous_coordEquiv β c).measurable.comp measurable_fst
    have hc2 : Measurable (fun p : DysonHermMatrix β c × DysonHermMatrix β c ↦
        DysonHermMatrix.coordEquiv β c p.2) :=
      (DysonHermMatrix.continuous_coordEquiv β c).measurable.comp measurable_snd
    refine Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ Complex.continuous_ofReal.measurable.comp ?_))
    exact (measurable_const.mul ((measurable_pi_apply i).comp hc2)).mul
      ((measurable_pi_apply i).comp hc1)
  have hphase_norm : ∀ ρ σ : DysonHermMatrix β c,
      ‖Complex.exp (Complex.I * Matrix.trace
        ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
          (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))‖ = 1 := fun ρ σ ↦ by
    rw [DysonHermMatrix.trace_mul_eq_sum_coordEquiv, ← Complex.ofReal_sum, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hprod_int : Integrable
      (fun p : DysonHermMatrix β c × DysonHermMatrix β c ↦
        fhat p.1 * (w p.2 * Complex.exp (Complex.I * Matrix.trace
          ((p.2 : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
            (p.1 : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))))
      ((dysonHermVolume β c).prod ((dysonHermVolume β c).restrict P)) := by
    have hdom : Integrable (fun p : DysonHermMatrix β c × DysonHermMatrix β c ↦
        ‖fhat p.1‖ * ‖w p.2‖)
        ((dysonHermVolume β c).prod ((dysonHermVolume β c).restrict P)) :=
      hfhat_int.norm.mul_prod hw_int.norm
    have haesm : AEStronglyMeasurable
        (fun p : DysonHermMatrix β c × DysonHermMatrix β c ↦
          fhat p.1 * (w p.2 * Complex.exp (Complex.I * Matrix.trace
            ((p.2 : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
              (p.1 : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))))
        ((dysonHermVolume β c).prod ((dysonHermVolume β c).restrict P)) :=
      (hfhat_int.aestronglyMeasurable.comp_fst).mul
        ((hw_int.aestronglyMeasurable.comp_snd).mul hphase_meas.aestronglyMeasurable)
    refine hdom.mono' haesm (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, hphase_norm, mul_one]
  calc ∫ σ : DysonHermMatrix β c, fhat σ * dysonDetInvShift β c a ε σ ∂(dysonHermVolume β c)
      = ∫ σ : DysonHermMatrix β c,
          ((inghamSiegelConst β (a - c) c / C_inv : ℝ) : ℂ) *
            (fhat σ * ∫ ρ in P, w ρ * Complex.exp (Complex.I * Matrix.trace
              ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
              ∂(dysonHermVolume β c)) ∂(dysonHermVolume β c) := by
          refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
          dsimp only; rw [hdet_eq σ]; ring
    _ = ((inghamSiegelConst β (a - c) c / C_inv : ℝ) : ℂ) *
          ∫ σ : DysonHermMatrix β c, ∫ ρ in P,
            fhat σ * (w ρ * Complex.exp (Complex.I * Matrix.trace
              ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ))))
            ∂(dysonHermVolume β c) ∂(dysonHermVolume β c) := by
          rw [integral_const_mul]
          congr 1; refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
          exact (integral_const_mul (fhat σ) _).symm
    _ = ((inghamSiegelConst β (a - c) c / C_inv : ℝ) : ℂ) *
          ∫ ρ in P, ∫ σ : DysonHermMatrix β c,
            fhat σ * (w ρ * Complex.exp (Complex.I * Matrix.trace
              ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ))))
            ∂(dysonHermVolume β c) ∂(dysonHermVolume β c) := by
          congr 1; exact integral_integral_swap hprod_int
    _ = ((inghamSiegelConst β (a - c) c / C_inv : ℝ) : ℂ) *
          ∫ ρ in P, w ρ * ((C_inv : ℂ) * g (dysonHermToEuclidean β c ρ))
            ∂(dysonHermVolume β c) := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun ρ ↦ ?_)
          dsimp only
          have hpull : (∫ σ : DysonHermMatrix β c,
              fhat σ * (w ρ * Complex.exp (Complex.I * Matrix.trace
                ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                  (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ))))
              ∂(dysonHermVolume β c)) =
              w ρ * ∫ σ : DysonHermMatrix β c,
                fhat σ * Complex.exp (Complex.I * Matrix.trace
                  ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                    (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
                ∂(dysonHermVolume β c) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_); ring
          rw [hpull]
          congr 1
          rw [hfhat_eq]
          simpa only [dysonHermToEuclidean_apply, C_inv] using
            dysonHerm_fourier_inversion_schwartz β c g ρ
    _ = (inghamSiegelConst β (a - c) c : ℂ) *
          ∫ ρ in P, g (dysonHermToEuclidean β c ρ) * w ρ ∂(dysonHermVolume β c) := by
          have hpullC : (∫ ρ in P, w ρ * ((C_inv : ℂ) * g (dysonHermToEuclidean β c ρ))
              ∂(dysonHermVolume β c)) =
              (C_inv : ℂ) * ∫ ρ in P, g (dysonHermToEuclidean β c ρ) * w ρ
                ∂(dysonHermVolume β c) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun ρ ↦ ?_); ring
          rw [hpullC, ← mul_assoc]
          congr 1
          rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hC_pos.ne']
    _ = (inghamSiegelConst β (a - c) c : ℂ) *
          ∫ ρ in P,
            g (dysonHermToEuclidean β c ρ) *
              ((Real.rpow (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det.re
                (superbosonizationKappa β a c 0) : ℝ) : ℂ) *
              Complex.exp (-(ε : ℂ) *
                Matrix.trace (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ))
            ∂(dysonHermVolume β c) := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun ρ ↦ ?_)
          dsimp only [w]; ring

/-- **Weyl Hermitian eigenvalue integration formula** (Weyl 1939, *The Classical Groups*,
Princeton Univ. Press; Mehta 2004, *Random Matrices*, 3rd ed., Academic Press, Ch. 3,
Theorem 3.3.1): every integrable $U^{(\beta)}(d)$-invariant function on `DysonHermMatrix β d`
integrates to `dysonFlagUnitRatio β d` times the radial eigenvalue integral against
`dysonHermVandermonde β d`. -/
theorem dysonHerm_weyl_integral
    (β : DysonIndex) (d : ℕ) (f : DysonHermMatrix β d → ℂ)
    (hf : Integrable f (dysonHermVolume β d))
    (hinv : ∀ (U : DysonUnitaryGroup β d) (H : DysonHermMatrix β d),
      f (dysonHermAd β U H) = f H) :
    ∫ H : DysonHermMatrix β d, f H ∂(dysonHermVolume β d) =
      (dysonFlagUnitRatio β d : ℂ) *
        ∫ r : Fin d → ℝ, f (dysonHermDiag β r) * (dysonHermVandermonde β d r : ℂ) := by
  have hinv' : ∀ (U : DysonUnitaryGroup β d) (H : DysonHermMatrix β d),
      f (dysonConjLinearEquiv β d U H) = f H := by
    intro U H
    have heq : dysonConjLinearEquiv β d U H = dysonHermAd β U H := by
      ext i j; rw [dysonConjLinearEquiv_coe, dysonHermAd_coe]
    rw [heq, hinv U H]
  have hdiag : ∀ (r : Fin d → ℝ) (H : DysonHermMatrix β d),
      (H : Matrix (Fin (β.gamma2 * d)) (Fin (β.gamma2 * d)) ℂ) =
        dysonDiagBlock β (fun i ↦ (r i : ℂ)) →
      f H = f (dysonHermDiag β r) := by
    intro r H hH
    congr 1; exact Subtype.ext hH
  simpa only [dysonHermVandermonde_def] using
    integral_dysonHerm_of_conjInvariant β d f (fun r ↦ f (dysonHermDiag β r)) hf hinv' hdiag

/-- **Sekiguchi eigenvalue theorem for ordinary matrix Bessel functions** (Sekiguchi 1977,
*Publ. Res. Inst. Math. Sci.* 12, Suppl., 455--459; Debiard 1983, *C. R. Acad. Sci. Paris
Sér. I Math.* 296, 529--532; Macdonald 1995, *Symmetric Functions and Hall Polynomials*, 2nd
ed., Oxford Univ. Press, Ch. VI; Okounkov--Olshanski 1997, *Math. Res. Lett.* 4, 69--78;
Guhr--Kohler 2002, *J. Math. Phys.* 43, 2707--2740): for every Dyson index
$\beta \in \{1, 2, 4\}$ and $d \in \mathbb{N}$, the Sekiguchi differential operator
$D_{d r}^{(\tilde{\beta})}$ acts on $x \mapsto \varphi_d^{(\tilde{\beta})}(x, s)$ by
multiplication by $(i \gamma_1(\beta))^d \prod_{n=0}^{d-1} s_n$. -/
theorem sekiguchi_matrixBessel_eigenvalue
    (β : DysonIndex) (d : ℕ) (r : Fin d → ℝ) (s : Fin d → ℂ) :
    sekiguchiDiffOp β d
      (fun x : Fin d → ℝ ↦ matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s) r =
      (Complex.I * (β.gamma1 : ℂ)) ^ d * (∏ n : Fin d, s n) *
        matrixBessel β.dual d (fun i ↦ (r i : ℂ)) s := by
  refine sekiguchiDiffOp_matrixBessel_of_real_term_eigenvalue β d ?_ r s
  intro m x t
  have hfun : (fun y : Fin d → ℝ ↦
      dysonBesselTerm β.dual d m (fun i ↦ (y i : ℂ)) (fun i ↦ (t i : ℂ))) =
      fun y : Fin d → ℝ ↦ ((MvPolynomial.eval y (dysonBesselPoly β.dual d m t) : ℝ) : ℂ) := by
    funext y; rw [dysonBesselTerm_def, eval_dysonBesselPoly]
  rw [hfun, sekiguchiSmoothDet_eval_mvPolynomial, sekiguchiPolyDet_dysonBesselPoly]
  split_ifs with hdm
  · rw [MvPolynomial.smul_eq_C_mul, map_mul, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_vandermondeDesc]
    simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sub]
    rw [dysonBesselTerm_def, ← eval_dysonBesselPoly, vandermondeDiff_def, mul_assoc]
  · simp

/-! ### Section 3: Corollaries of the Harmonic Analysis Theorems -/

private lemma fderiv_const_mul_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (f : E → ℂ) (x : E) :
    fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc
    have hconst : fderiv ℝ (fun y ↦ (0 : ℂ) * f y) x = 0 := by
      have : (fun y ↦ (0 : ℂ) * f y) = fun _ ↦ (0 : ℂ) := by ext y; simp
      rw [this]; exact (hasFDerivAt_const (0 : ℂ) x).fderiv
    rw [hconst]; ext v; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := by
        intro h; apply hf
        have h' : (fun y ↦ c⁻¹ * (c * f y)) = f := by ext y; simp [hc]
        rw [← h']; exact h.const_mul c⁻¹
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf]
      ext v; simp

private lemma sekiguchiRowOp_const_mul (β : DysonIndex) {d : ℕ} (n : Fin d) (k : ℕ)
    (c : ℂ) (g : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) :
    sekiguchiRowOp β n k (fun x ↦ c * g x) r = c * sekiguchiRowOp β n k g r := by
  rw [sekiguchiRowOp_def, sekiguchiRowOp_def, fderiv_const_mul_uncond]
  simp only [smul_apply, smul_eq_mul]; ring

private lemma sekiguchiSmoothRowOp_const_mul (β : DysonIndex) {d : ℕ} (n : Fin d) (k : ℕ)
    (c : ℂ) (g : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) :
    sekiguchiSmoothRowOp β n k (fun x ↦ c * g x) r =
      c * sekiguchiSmoothRowOp β n k g r := by
  cases k with
  | zero => simp [sekiguchiSmoothRowOp_def, fderiv_const_mul_uncond]
  | succ k =>
    simp only [sekiguchiSmoothRowOp_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]; ring

private lemma foldr_sekiguchiRowOp_const_mul (β : DysonIndex) {d : ℕ} (k : Fin d → ℕ)
    (c : ℂ) (f : (Fin d → ℝ) → ℂ) (l : List (Fin d)) :
    (l.foldr (fun n g ↦ sekiguchiRowOp β n (k n) g) (fun x ↦ c * f x)) =
      fun x ↦ c * (l.foldr (fun n g ↦ sekiguchiRowOp β n (k n) g) f) x := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    ext x; change sekiguchiRowOp β n (k n) _ x = c * sekiguchiRowOp β n (k n) _ x
    rw [ih, sekiguchiRowOp_const_mul]

private lemma foldr_sekiguchiSmoothRowOp_const_mul (β : DysonIndex) {d : ℕ} (k : Fin d → ℕ)
    (c : ℂ) (f : (Fin d → ℝ) → ℂ) (l : List (Fin d)) :
    (l.foldr (fun n g ↦ sekiguchiSmoothRowOp β n (k n) g) (fun x ↦ c * f x)) =
      fun x ↦ c * (l.foldr (fun n g ↦ sekiguchiSmoothRowOp β n (k n) g) f) x := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    ext x; change sekiguchiSmoothRowOp β n (k n) _ x = c * sekiguchiSmoothRowOp β n (k n) _ x
    rw [ih, sekiguchiSmoothRowOp_const_mul]

private lemma sekiguchiRawDet_const_mul (β : DysonIndex) (d : ℕ) (c : ℂ)
    (f : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) :
    sekiguchiRawDet β d (fun x ↦ c * f x) r = c * sekiguchiRawDet β d f r := by
  rw [sekiguchiRawDet_def, sekiguchiRawDet_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [foldr_sekiguchiRowOp_const_mul]; ring

private lemma sekiguchiSmoothDet_const_mul (β : DysonIndex) (d : ℕ) (c : ℂ)
    (f : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) :
    sekiguchiSmoothDet β d (fun x ↦ c * f x) r = c * sekiguchiSmoothDet β d f r := by
  rw [sekiguchiSmoothDet_def, sekiguchiSmoothDet_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [foldr_sekiguchiSmoothRowOp_const_mul]; ring

private lemma nhdsWithin_sekiguchiRegularLocus_neBot (d : ℕ) (r : Fin d → ℝ) :
    (𝓝[sekiguchiRegularLocus d] r).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  let M : ℝ := ∑ n : Fin d, (|r n|⁻¹ + ∑ m : Fin d, |r n - r m|⁻¹)
  obtain ⟨k, hk⟩ := exists_nat_gt ((d + 1 : ℝ) * (ε⁻¹ + M + 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  let x : Fin d → ℝ := fun n ↦ r n + ((n.1 + 1 : ℕ) : ℝ) / (k : ℝ)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ add_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hdist : dist r x < ε := by
    rw [dist_comm, dist_pi_lt_iff hε]
    intro n
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity), div_lt_iff₀ hk_pos]
    have hn1 : ((n.1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast n.isLt
    have h2 : (d + 1 : ℝ) * ε⁻¹ < (k : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hk
    calc
      ((n.1 + 1 : ℕ) : ℝ) < (d + 1 : ℝ) := by linarith
      _ = (d + 1 : ℝ) * ε⁻¹ * ε := by field_simp [hε.ne']
      _ < (k : ℝ) * ε := by gcongr
      _ = ε * (k : ℝ) := mul_comm _ _
  have hx_mem : x ∈ sekiguchiRegularLocus d := by
    rw [mem_sekiguchiRegularLocus_iff]
    refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩
    · by_cases hrn : r n = 0
      · dsimp only [x]; rw [hrn, zero_add]; positivity
      · intro hzero
        have heq : |r n| = ((n.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
          rw [eq_neg_of_add_eq_zero_left hzero, abs_neg, abs_of_pos (by positivity)]
        have hinv : |r n|⁻¹ ≤ M :=
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans
            (Finset.single_le_sum (f := fun i : Fin d ↦ |r i|⁻¹ + ∑ m : Fin d, |r i - r m|⁻¹)
              (fun _ _ ↦ add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
              (Finset.mem_univ n))
        have hk_big : (d + 1 : ℝ) * |r n|⁻¹ < (k : ℝ) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hinv (by positivity))
            (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr hε])
              (by positivity)) hk)
        have hlt : ((n.1 + 1 : ℕ) : ℝ) / (k : ℝ) < |r n| := by
          rw [div_lt_iff₀ hk_pos]
          have hrn_pos : 0 < |r n| := abs_pos.mpr hrn
          have hn1 : ((n.1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast n.isLt
          calc ((n.1 + 1 : ℕ) : ℝ) < (d + 1 : ℝ) := by linarith
            _ = (d + 1 : ℝ) * |r n|⁻¹ * |r n| := by field_simp [hrn_pos.ne']
            _ < (k : ℝ) * |r n| := by gcongr
            _ = |r n| * (k : ℝ) := mul_comm _ _
        linarith
    · by_cases hrnm : r n = r m
      · intro heq; dsimp only [x] at heq; rw [hrnm, add_left_cancel_iff] at heq
        have heq' : ((n.1 + 1 : ℕ) : ℝ) = ((m.1 + 1 : ℕ) : ℝ) := by
          simpa [div_mul_cancel₀ _ hk_pos.ne'] using congrArg (· * (k : ℝ)) heq
        exact hnm (Fin.ext (by exact_mod_cast Nat.succ.inj (Nat.cast_injective heq')))
      · intro heq; dsimp only [x] at heq
        have hdiff : r n - r m = (((m.1 + 1 : ℕ) : ℝ) - ((n.1 + 1 : ℕ) : ℝ)) / (k : ℝ) := by
          rw [sub_div]; push_cast at heq ⊢; linarith
        have hbound : |r n - r m| ≤ (d : ℝ) / (k : ℝ) := by
          rw [hdiff, abs_div, abs_of_pos hk_pos]
          refine div_le_div_of_nonneg_right ?_ hk_pos.le
          have hn : ((n.1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast n.isLt
          have hm : ((m.1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast m.isLt
          rw [abs_sub_le_iff]; constructor <;> linarith
        have hinv : |r n - r m|⁻¹ ≤ M :=
          ((Finset.single_le_sum (f := fun m' : Fin d ↦ |r n - r m'|⁻¹)
              (fun _ _ ↦ by positivity) (Finset.mem_univ m)).trans
            (le_add_of_nonneg_left (by positivity))).trans
            (Finset.single_le_sum (f := fun i : Fin d ↦ |r i|⁻¹ + ∑ m' : Fin d, |r i - r m'|⁻¹)
              (fun _ _ ↦ add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
              (Finset.mem_univ n))
        have hk_big : (d + 1 : ℝ) * |r n - r m|⁻¹ < (k : ℝ) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hinv (by positivity))
            (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr hε])
              (by positivity)) hk)
        have hlt : (d : ℝ) / (k : ℝ) < |r n - r m| := by
          rw [div_lt_iff₀ hk_pos]
          have hpos : 0 < |r n - r m| := abs_pos.mpr (sub_ne_zero.mpr hrnm)
          calc (d : ℝ) < (d + 1 : ℝ) := by linarith
            _ = (d + 1 : ℝ) * |r n - r m|⁻¹ * |r n - r m| := by field_simp [hpos.ne']
            _ < (k : ℝ) * |r n - r m| := by gcongr
            _ = |r n - r m| * (k : ℝ) := mul_comm _ _
        linarith
  exact ⟨x, hx_mem, hdist⟩

/-- Iterated Sekiguchi differential operator eigenvalue identity for `matrixBessel`. -/
theorem sekiguchiDiffOp_iterate_matrixBessel
    (β : DysonIndex) (d : ℕ) (k : ℕ) (r : Fin d → ℝ) (s : Fin d → ℂ) :
    ((fun f ↦ sekiguchiDiffOp β d f)^[k])
      (fun x : Fin d → ℝ ↦ matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s) r =
      ((Complex.I * (β.gamma1 : ℂ)) ^ d * (∏ n : Fin d, s n)) ^ k *
        matrixBessel β.dual d (fun i ↦ (r i : ℂ)) s := by
  let g : (Fin d → ℝ) → ℂ := fun x ↦ matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s
  let eig : ℂ := (Complex.I * (β.gamma1 : ℂ)) ^ d * (∏ n : Fin d, s n)
  change ((fun f ↦ sekiguchiDiffOp β d f)^[k]) g r = eig ^ k * g r
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show ((fun f ↦ sekiguchiDiffOp β d f)^[k]) g = fun x : Fin d → ℝ ↦ eig ^ k * g x from
        funext ih]
    have hscale : ∀ (C : ℂ) (x : Fin d → ℝ),
        sekiguchiDiffOp β d (fun y ↦ C * g y) x = C * (eig * g x) := by
      intro C x; rw [sekiguchiDiffOp_def]; split_ifs with huniq
      · rw [sekiguchiSmoothDet_const_mul, mul_div_assoc]
        have heig := sekiguchi_matrixBessel_eigenvalue β d x s
        rw [sekiguchiDiffOp_def, ite_eq_left_iff.mpr (fun h ↦ absurd huniq h)] at heig
        change sekiguchiSmoothDet β d g x / vandermondeDiff d x = eig * g x at heig; rw [heig]
      · have hne : (𝓝[sekiguchiRegularLocus d] x).NeBot :=
          nhdsWithin_sekiguchiRegularLocus_neBot d x
        have heq_on : ∀ y ∈ sekiguchiRegularLocus d,
            C * (eig * g y) = sekiguchiRawDet β d (fun z ↦ C * g z) y / vandermondeDiff d y := by
          intro y hy; rw [sekiguchiRawDet_const_mul, mul_div_assoc]
          have heig := sekiguchi_matrixBessel_eigenvalue β d y s
          rw [sekiguchiDiffOp_eq_of_mem_regularLocus β d g hy] at heig
          change sekiguchiRawDet β d g y / vandermondeDiff d y = eig * g y at heig; rw [heig]
        have hg_cont : Continuous g :=
          (differentiable_matrixBessel_left β.dual d s).continuous.comp
            (continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i))
        have htend : Tendsto (fun y : Fin d → ℝ ↦ C * (eig * g y))
            (𝓝[sekiguchiRegularLocus d] x) (𝓝 (C * (eig * g x))) :=
          ((continuous_const.mul (continuous_const.mul hg_cont)).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
        exact (htend.congr' (eventually_mem_nhdsWithin.mono heq_on)).limUnder_eq
    rw [hscale (eig ^ k) r]; ring

/-! ### Section 4: Unmarked Dimension-One Base Cases and Sharpness Counterexamples -/

/-- Unconditional dimension-one specialization ($d = 1$) of `dysonHerm_weyl_integral` proved under
standard Lean axioms. -/
theorem dysonHerm_weyl_integral_dim_one
    (β : DysonIndex) (f : DysonHermMatrix β 1 → ℂ)
    (hf : Integrable f (dysonHermVolume β 1)) :
    ∫ H : DysonHermMatrix β 1, f H ∂(dysonHermVolume β 1) =
      (dysonFlagUnitRatio β 1 : ℂ) *
        ∫ r : Fin 1 → ℝ, f (dysonHermDiag β r) * (dysonHermVandermonde β 1 r : ℂ) := by
  have hflag : dysonFlagUnitRatio β 1 = 1 := by
    rw [dysonFlagUnitRatio_def, Finset.Icc_self, Finset.prod_singleton]
    have hG : Real.Gamma (((β : ℕ) : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr β.pos) two_pos)).ne'
    simp [hG]
  let e : Fin (β.realDimHerm 1) ≃ Fin 1 := finCongr β.realDimHerm_one
  let Φ : (Fin (β.realDimHerm 1) → ℝ) ≃ᵐ (Fin 1 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin 1 ↦ ℝ) e
  have hdiag_eq : ∀ r : Fin 1 → ℝ,
      (DysonHermMatrix.coordEquiv β 1).symm (Φ.symm r) = dysonHermDiag β r := by
    intro r; rw [LinearEquiv.symm_apply_eq]; ext i
    have hPhi_symm : Φ.symm r i = r 0 := by
      change (Equiv.piCongrLeft (fun _ : Fin 1 ↦ ℝ) e).symm r i = r 0
      rw [Equiv.piCongrLeft_symm_apply, Fin.eq_zero (e i)]
    rw [hPhi_symm, DysonHermMatrix.coordEquiv_dim_one_apply, dysonHermDiag_coe,
      dysonDiagBlock_def, Matrix.diagonal_apply_eq]
    simp
  have hmp : MeasurePreserving Φ volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin 1 ↦ ℝ) e
  have hf_ae :
      AEStronglyMeasurable f (Measure.map (DysonHermMatrix.coordEquiv β 1).symm volume) := by
    rw [← dysonHermVolume_def]; exact hf.aestronglyMeasurable
  rw [hflag, Complex.ofReal_one, one_mul, dysonHermVolume_def,
    MeasureTheory.integral_map
      (DysonHermMatrix.continuous_coordEquiv_symm β 1).measurable.aemeasurable hf_ae,
    ← hmp.symm.integral_comp' (fun x ↦ f ((DysonHermMatrix.coordEquiv β 1).symm x))]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only; rw [hdiag_eq r, dysonHermVandermonde_one, Complex.ofReal_one, mul_one]

/-- Unconditional dimension-one specialization ($d = 1$) of `sekiguchi_matrixBessel_eigenvalue`
proved under standard Lean axioms. -/
theorem sekiguchi_matrixBessel_eigenvalue_dim_one
    (β : DysonIndex) (r : Fin 1 → ℝ) (s : Fin 1 → ℂ) :
    sekiguchiDiffOp β 1
      (fun x : Fin 1 → ℝ ↦ matrixBessel β.dual 1 (fun i ↦ (x i : ℂ)) s) r =
      (Complex.I * (β.gamma1 : ℂ)) ^ 1 * (∏ n : Fin 1, s n) *
        matrixBessel β.dual 1 (fun i ↦ (r i : ℂ)) s := by
  simpa [pow_one, Fintype.prod_unique] using sekiguchiDiffOp_matrixBessel_one β r s

/-- Non-degenerate unconditional witness for `sekiguchi_matrixBessel_eigenvalue` at $d = 1$,
$r = (1)$, and $s = (1)$, proved under standard Lean axioms. -/
theorem sekiguchi_matrixBessel_eigenvalue_witness (β : DysonIndex) :
    sekiguchiDiffOp β 1
        (fun x : Fin 1 → ℝ ↦ matrixBessel β.dual 1 (fun i ↦ (x i : ℂ)) (fun _ ↦ 1))
        (fun _ ↦ 1) =
      (Complex.I * (β.gamma1 : ℂ)) ^ 1 * (∏ _ : Fin 1, (1 : ℂ)) *
        matrixBessel β.dual 1 (fun _ ↦ ((1 : ℝ) : ℂ)) (fun _ ↦ 1) ∧
    matrixBessel β.dual 1 (fun _ ↦ ((1 : ℝ) : ℂ)) (fun _ ↦ 1) ≠ 0 ∧
    (Complex.I * (β.gamma1 : ℂ)) ^ 1 * (∏ _ : Fin 1, (1 : ℂ)) *
      matrixBessel β.dual 1 (fun _ ↦ ((1 : ℝ) : ℂ)) (fun _ ↦ 1) ≠ 0 := by
  have heig := sekiguchi_matrixBessel_eigenvalue_dim_one β (fun _ ↦ 1) (fun _ ↦ 1)
  have hval : matrixBessel β.dual 1 (fun _ ↦ ((1 : ℝ) : ℂ)) (fun _ ↦ 1) =
      Complex.exp (Complex.I * (β.gamma1 : ℂ)) := by
    rw [matrixBessel_dim_one, β.gamma2_dual]
    simp
  have hmb_ne : matrixBessel β.dual 1 (fun _ ↦ ((1 : ℝ) : ℂ)) (fun _ ↦ 1) ≠ 0 := by
    rw [hval]
    exact Complex.exp_ne_zero _
  have hγ_ne : (β.gamma1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr β.gamma1_pos.ne'
  have hrhs_ne :
      (Complex.I * (β.gamma1 : ℂ)) ^ 1 * (∏ _ : Fin 1, (1 : ℂ)) *
        matrixBessel β.dual 1 (fun _ ↦ ((1 : ℝ) : ℂ)) (fun _ ↦ 1) ≠ 0 := by
    simp only [pow_one, Fintype.prod_unique, mul_one]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hγ_ne) hmb_ne
  exact ⟨heig, hmb_ne, hrhs_ne⟩

/-- Sharpness of the hypothesis $c \le a$ in `inghamSiegel_herm_det_inv_fourier`: for $\beta = 2$,
$c = 1$, $a = 0$, the superbosonization exponent is $\kappa_{0,1,0}^{(2)} = -1$, and the radial
integrand $e^{-x} x^{-1}$ is not Lebesgue integrable on $(0, \infty)$. -/
theorem inghamSiegel_sharpness_a_lt_c :
    ¬ IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x⁻¹) (Set.Ioi 0) := by
  intro h
  have hIoc : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x⁻¹) (Set.Ioc 0 1) :=
    h.mono_set Set.Ioc_subset_Ioi_self
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-1) * x⁻¹) (Set.Ioc 0 1) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun x hx ↦ hx.1.ne')
  have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-1) * x⁻¹) (Set.Ioc 0 1) := by
    refine hIoc.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hx.1.le))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.2]))
      (inv_nonneg.mpr hx.1.le)
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc 0 1) := by
    have hmul := hdom.const_mul (Real.exp 1)
    have hfun : (fun x : ℝ ↦ Real.exp 1 * (Real.exp (-1) * x⁻¹)) = fun x : ℝ ↦ x⁻¹ := by
      ext x; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hfun] at hmul
  have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_int
  rw [intervalIntegrable_inv_iff] at hint
  rcases hint with h01 | hnot
  · norm_num at h01
  · exact hnot (Set.left_mem_uIcc)

/-- Sharpness of $U^{(\beta)}(d)$-invariance in `dysonHerm_weyl_integral`: for $\beta = 2$ and
$d = 2$, there exists a concrete integrable function on `DysonHermMatrix DysonIndex.unitary 2`
that vanishes on all `dysonHermDiag` matrices yet has nonzero integral over `dysonHermVolume`,
violating the Weyl integration formula. -/
theorem dysonHerm_weyl_sharpness_noninvariant :
    ∃ f : DysonHermMatrix DysonIndex.unitary 2 → ℂ,
      Integrable f (dysonHermVolume DysonIndex.unitary 2) ∧
        (∀ r : Fin 2 → ℝ, f (dysonHermDiag DysonIndex.unitary r) = 0) ∧
        ∫ H : DysonHermMatrix DysonIndex.unitary 2, f H
          ∂(dysonHermVolume DysonIndex.unitary 2) ≠ 0 ∧
        ∫ H : DysonHermMatrix DysonIndex.unitary 2, f H ∂(dysonHermVolume DysonIndex.unitary 2) ≠
          (dysonFlagUnitRatio DysonIndex.unitary 2 : ℂ) *
            ∫ r : Fin 2 → ℝ, f (dysonHermDiag DysonIndex.unitary r) *
              (dysonHermVandermonde DysonIndex.unitary 2 r : ℂ) := by
  let c := DysonHermMatrix.coordEquiv DysonIndex.unitary 2
  let i0 : Fin (DysonIndex.unitary.gamma2 * 2) := ⟨0, by decide⟩
  let i1 : Fin (DysonIndex.unitary.gamma2 * 2) := ⟨1, by decide⟩
  let G : (Fin (DysonIndex.unitary.realDimHerm 2) → ℝ) → ℝ := fun x ↦
    ‖((c.symm x : DysonHermMatrix DysonIndex.unitary 2) :
        Matrix (Fin (DysonIndex.unitary.gamma2 * 2))
          (Fin (DysonIndex.unitary.gamma2 * 2)) ℂ) i0 i1‖ ^ 2 *
      Real.exp (-∑ i : Fin (DysonIndex.unitary.realDimHerm 2), (x i) ^ 2)
  let f : DysonHermMatrix DysonIndex.unitary 2 → ℂ := fun H ↦ (G (c H) : ℂ)
  have hG_cont : Continuous G := by
    refine Continuous.mul ?_ (Real.continuous_exp.comp (continuous_neg.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2)))
    exact (continuous_norm.comp ((continuous_subtype_val.comp
      (DysonHermMatrix.continuous_coordEquiv_symm DysonIndex.unitary 2)).matrix_elem i0 i1)).pow 2
  have hG_int : Integrable G (volume : Measure (Fin (DysonIndex.unitary.realDimHerm 2) → ℝ)) := by
    let L : (Fin (DysonIndex.unitary.realDimHerm 2) → ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun x ↦
          ((c.symm x : DysonHermMatrix DysonIndex.unitary 2) :
            Matrix (Fin (DysonIndex.unitary.gamma2 * 2))
              (Fin (DysonIndex.unitary.gamma2 * 2)) ℂ) i0 i1
        map_add' := fun x y ↦ by simp [map_add, Submodule.coe_add]
        map_smul' := fun r x ↦ by simp [map_smul, SetLike.val_smul] }
    let C₀ : ℝ := ∑ i : Fin (DysonIndex.unitary.realDimHerm 2), ‖L (Pi.single i 1)‖ ^ 2
    have hL_bound : ∀ x : Fin (DysonIndex.unitary.realDimHerm 2) → ℝ,
        ‖L x‖ ^ 2 ≤ C₀ * ∑ i : Fin (DysonIndex.unitary.realDimHerm 2), (x i) ^ 2 := by
      intro x
      have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hLx : L x = ∑ i, x i • L (Pi.single i (1 : ℝ)) := by
        nth_rw 1 [hx]; rw [_root_.map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ _root_.map_smul L (x i) (Pi.single i (1 : ℝ))
      have hnorm : ‖L x‖ ≤ ∑ i, |x i| * ‖L (Pi.single i (1 : ℝ))‖ := by
        rw [hLx]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs])
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin _))
        (fun i ↦ ‖L (Pi.single i (1 : ℝ))‖) (fun i ↦ |x i|)
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
        (by simpa [C₀, mul_comm, sq_abs] using hcs)
    let bound : (Fin (DysonIndex.unitary.realDimHerm 2) → ℝ) → ℝ := fun x ↦
      (2 * C₀) * ∏ i : Fin (DysonIndex.unitary.realDimHerm 2), Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2)
    have hbound_int : Integrable bound volume := by
      have hpi_int := Integrable.fintype_prod (fun _ : Fin (DysonIndex.unitary.realDimHerm 2) ↦
        integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
      rw [← MeasureTheory.volume_pi] at hpi_int; exact hpi_int.const_mul (2 * C₀)
    refine hbound_int.mono' hG_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    let u : ℝ := ∑ i : Fin (DysonIndex.unitary.realDimHerm 2), (x i) ^ 2
    have h2u : u ≤ 2 * Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have hexp_prod : Real.exp (-(1 / 2 : ℝ) * u) =
        ∏ i : Fin (DysonIndex.unitary.realDimHerm 2), Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2) := by
      dsimp only [u]; rw [Finset.mul_sum, Real.exp_sum]
    have hC0 : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc G x = ‖L x‖ ^ 2 * Real.exp (-u) := rfl
      _ ≤ (C₀ * u) * Real.exp (-u) := mul_le_mul_of_nonneg_right (hL_bound x) (Real.exp_pos _).le
      _ ≤ (C₀ * (2 * Real.exp (u / 2))) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2u hC0) (Real.exp_pos _).le
      _ = (2 * C₀) * Real.exp (-(1 / 2 : ℝ) * u) := by
            rw [← mul_assoc C₀ 2, mul_assoc (C₀ * 2), ← Real.exp_add, mul_comm C₀ 2,
              show u / 2 + -u = -(1 / 2 : ℝ) * u by ring]
      _ = bound x := by rw [hexp_prod]
  have hf_int : Integrable f (dysonHermVolume DysonIndex.unitary 2) := by
    rw [dysonHermVolume_def]
    have hGf : Integrable (fun H : DysonHermMatrix DysonIndex.unitary 2 ↦ G (c H))
        (Measure.map c.symm volume) := by
      rw [integrable_map_measure]
      · simpa [Function.comp_def] using hG_int
      · exact (hG_cont.comp (DysonHermMatrix.continuous_coordEquiv _ _)).aestronglyMeasurable
      · exact (DysonHermMatrix.continuous_coordEquiv_symm _ _).measurable.aemeasurable
    exact Complex.ofRealCLM.integrable_comp hGf
  have hf_diag : ∀ r : Fin 2 → ℝ, f (dysonHermDiag DysonIndex.unitary r) = 0 := by
    intro r; dsimp only [f, G]
    rw [c.symm_apply_apply, dysonHermDiag_coe, dysonDiagBlock_def,
      Matrix.diagonal_apply_ne _ (by decide)]
    simp
  have hG_pos : 0 < ∫ x : Fin (DysonIndex.unitary.realDimHerm 2) → ℝ, G x := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hG_int]
    let M₀ : Matrix (Fin (DysonIndex.unitary.gamma2 * 2))
        (Fin (DysonIndex.unitary.gamma2 * 2)) ℂ :=
      Matrix.of fun i j ↦ if i = j then (0 : ℂ) else 1
    have hM₀ : M₀ ∈ dysonHermSubmodule DysonIndex.unitary 2 := by
      rw [mem_dysonHermSubmodule_iff]
      refine ⟨?_, isDysonSelfDual_unitary _⟩
      change M₀ᴴ = M₀; ext i j
      simp only [M₀, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    let H₀ : DysonHermMatrix DysonIndex.unitary 2 := ⟨M₀, hM₀⟩
    have hG_H0 : 0 < G (c H₀) := by
      dsimp only [G]; rw [c.symm_apply_apply]
      have h01 : (H₀ : Matrix (Fin (DysonIndex.unitary.gamma2 * 2))
          (Fin (DysonIndex.unitary.gamma2 * 2)) ℂ) i0 i1 = 1 := by
        simp [H₀, M₀, i0, i1]
      rw [h01, norm_one, one_pow, one_mul]; exact Real.exp_pos _
    have hopen : IsOpen {x : Fin (DysonIndex.unitary.realDimHerm 2) → ℝ | 0 < G x} :=
      isOpen_lt continuous_const hG_cont
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨c H₀, hG_H0⟩)
      (measure_mono fun _ hx ↦ hx.ne')
  have hf_int_ne :
      ∫ H : DysonHermMatrix DysonIndex.unitary 2, f H
        ∂(dysonHermVolume DysonIndex.unitary 2) ≠ 0 := by
    have hf_ae : AEStronglyMeasurable f (Measure.map c.symm volume) := by
      rw [← dysonHermVolume_def]; exact hf_int.aestronglyMeasurable
    rw [dysonHermVolume_def, MeasureTheory.integral_map
      (DysonHermMatrix.continuous_coordEquiv_symm _ _).measurable.aemeasurable hf_ae]
    have hcomp : (fun x : Fin (DysonIndex.unitary.realDimHerm 2) → ℝ ↦ f (c.symm x)) =
        fun x ↦ (G x : ℂ) := by
      ext x; dsimp only [f]; rw [c.apply_symm_apply]
    change (∫ x : Fin (DysonIndex.unitary.realDimHerm 2) → ℝ, f (c.symm x)) ≠ 0
    have hre_int : (∫ x : Fin (DysonIndex.unitary.realDimHerm 2) → ℝ, (G x : ℂ)) =
        ((∫ x : Fin (DysonIndex.unitary.realDimHerm 2) → ℝ, G x : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hG_int
    rw [hcomp, hre_int]
    exact Complex.ofReal_ne_zero.mpr hG_pos.ne'
  refine ⟨f, hf_int, hf_diag, hf_int_ne, ?_⟩
  simp [hf_diag, hf_int_ne]

end ProbabilityTheory

end
