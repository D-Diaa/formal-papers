module

public import PaperLib.Probability.HypoellipticDiffusion.BoundaryLangevin
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Matrix Extraction, Controllability, and Exponential Contraction

This module develops the finite-dimensional linear-algebraic and matrix-exponential foundations for
hypoelliptic boundary-driven Langevin–Hamiltonian diffusions with $\mathbb{R}$-linear conservative
drift $A_0$ and bulk fields $X_k$.

## Main declarations

- `ProbabilityTheory.frobNormSq`, `ProbabilityTheory.coordProjMat`: Frobenius squared norm and
  single-coordinate orthogonal projection matrices.
- `ProbabilityTheory.BoundaryLangevinDiffusion.matA₀`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.matX`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.matM`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.matN`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.matD`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.matDAdj`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.matQ`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.vecB`: matrix representations of the linear-bulk
  Langevin drift, skew-symmetric bulk noise, Itô/adjoint drifts, bath covariance, and forcing.
- `ProbabilityTheory.BoundaryLangevinDiffusion.ctrlSubmodule`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.ctrlVec`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.ctrlSubmodule_card_eq_top`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.exists_ctrl_energy_lower_bound`: reduction of
  parabolic Hörmander bracket generation to finite-depth linear controllability and a quantitative
  lower bound on the controllability Gramian.
- `ProbabilityTheory.BoundaryLangevinDiffusion.dotProduct_exp_stepGenMat_bounds`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.frobNormSq_exp_stepGenMat_sub_taylor_le`:
  deterministic $\ell^2$ contraction/coercivity and polynomial-only Frobenius Taylor bounds.
- `ProbabilityTheory.BoundaryLangevinDiffusion.generatorAt_eq_linear_form`: explicit first- and
  second-order Fréchet expansion of the generator for linear-bulk diffusions.
-/

@[expose] public section

open Set Filter Topology Matrix
open scoped ContDiff NNReal

namespace ProbabilityTheory

section MatrixAlgebraBasic

variable {ι : Type*} [Fintype ι]

/-- Squared Frobenius norm $\sum_{i, j} A_{ij}^2$ of a real square matrix. -/
def frobNormSq (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, (A i j) ^ 2

/-- Definitional formula for `ProbabilityTheory.frobNormSq`. -/
@[grind =]
lemma frobNormSq_apply (A : Matrix ι ι ℝ) :
    frobNormSq A = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := rfl

/-- Nonnegativity of `ProbabilityTheory.frobNormSq`. -/
lemma frobNormSq_nonneg (A : Matrix ι ι ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Frobenius squared norm of the zero matrix. -/
@[simp]
lemma frobNormSq_zero : frobNormSq (0 : Matrix ι ι ℝ) = 0 := by
  simp [frobNormSq_apply]

/-- Frobenius squared norm is invariant under transposition. -/
@[simp]
lemma frobNormSq_transpose (A : Matrix ι ι ℝ) : frobNormSq Aᵀ = frobNormSq A := by
  simpa [frobNormSq_apply] using Finset.sum_comm (f := fun i j : ι ↦ (A j i) ^ 2)

/-- Frobenius squared norm under scalar multiplication. -/
@[simp]
lemma frobNormSq_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  simp only [frobNormSq_apply, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- Frobenius squared norm under negation. -/
@[simp]
lemma frobNormSq_neg (A : Matrix ι ι ℝ) : frobNormSq (-A) = frobNormSq A := by
  simp [frobNormSq_apply]

/-- Parallelogram-style triangle bound for `frobNormSq (A + B)`. -/
lemma frobNormSq_add_le (A B : Matrix ι ι ℝ) :
    frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  simp only [frobNormSq_apply, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  nlinarith [sq_nonneg (A i j - B i j)]

/-- Triangle bound for `frobNormSq (A - B)`. -/
lemma frobNormSq_sub_le (A B : Matrix ι ι ℝ) :
    frobNormSq (A - B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  rw [sub_eq_add_neg]; simpa [frobNormSq_neg] using frobNormSq_add_le A (-B)

/-- Cauchy–Schwarz bound for finite sums of real vectors. -/
private lemma sq_dotProduct_le (u v : ι → ℝ) :
    (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Nonnegativity of `dotProduct v v`. -/
private lemma dotProduct_self_nonneg (v : ι → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- Characterization of `dotProduct v v = 0`. -/
lemma dotProduct_self_eq_zero {v : ι → ℝ} : dotProduct v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi : v i * v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp

/-- Equivalence between `dotProduct v v` and `∑ i, (v i) ^ 2`. -/
private lemma dotProduct_self_eq_sum_sq (v : ι → ℝ) : dotProduct v v = ∑ i : ι, (v i) ^ 2 := by
  simp [dotProduct, sq]

/-- Coordinatewise bound `(v i) ^ 2 ≤ dotProduct v v`. -/
lemma sq_le_dotProduct_self (v : ι → ℝ) (i : ι) : (v i) ^ 2 ≤ dotProduct v v := by
  rw [dotProduct_self_eq_sum_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)

/-- Sup-norm squared is bounded by the Euclidean squared norm. -/
lemma norm_sq_le_dotProduct_self (v : ι → ℝ) : ‖v‖ ^ 2 ≤ dotProduct v v := by
  have hle : ‖v‖ ≤ Real.sqrt (dotProduct v v) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (sq_le_dotProduct_self v i)
  exact (pow_le_pow_left₀ (norm_nonneg v) hle 2).trans_eq (Real.sq_sqrt (dotProduct_self_nonneg v))

/-- Euclidean squared norm is bounded by `card ι * ‖v‖ ^ 2`. -/
lemma dotProduct_self_le_card_mul_norm_sq (v : ι → ℝ) :
    dotProduct v v ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
  rw [dotProduct_self_eq_sum_sq]
  calc ∑ i : ι, (v i) ^ 2
      ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
    _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by simp

/-- Action of a matrix on a vector is bounded by the Frobenius norm. -/
lemma dotProduct_mulVec_self_le_frobNormSq (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    dotProduct (A.mulVec v) (A.mulVec v) ≤ frobNormSq A * dotProduct v v := by
  rw [dotProduct_self_eq_sum_sq, frobNormSq_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [Matrix.mulVec, dotProduct_self_eq_sum_sq] using sq_dotProduct_le (A i) v

/-- Submultiplicativity of `ProbabilityTheory.frobNormSq`. -/
lemma frobNormSq_mul_le (A B : Matrix ι ι ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  calc frobNormSq (A * B)
      = ∑ i : ι, ∑ j : ι, (∑ k : ι, A i k * B k j) ^ 2 := by
        simp [frobNormSq_apply, Matrix.mul_apply]
    _ ≤ ∑ i : ι, ∑ j : ι, (∑ k : ι, (A i k) ^ 2) * (∑ k : ι, (B k j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
    _ = (∑ i : ι, ∑ k : ι, (A i k) ^ 2) * (∑ j : ι, ∑ k : ι, (B k j) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = frobNormSq A * frobNormSq B := by
        rw [frobNormSq_apply, frobNormSq_apply, Finset.sum_comm (f := fun j k : ι ↦ (B k j) ^ 2)]

/-- Frobenius norm bound from an $\ell^2$ operator bound on vectors. -/
lemma frobNormSq_le_of_mulVec_le {A : Matrix ι ι ℝ} {C : ℝ}
    (hC : ∀ v : ι → ℝ, dotProduct (A.mulVec v) (A.mulVec v) ≤ C * dotProduct v v) :
    frobNormSq A ≤ (Fintype.card ι : ℝ) * C := by
  classical
  rw [frobNormSq_apply, Finset.sum_comm]
  calc ∑ j : ι, ∑ i : ι, (A i j) ^ 2
      = ∑ j : ι, dotProduct (A.mulVec (Pi.single j 1)) (A.mulVec (Pi.single j 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dotProduct_self_eq_sum_sq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    _ ≤ ∑ j : ι, C * dotProduct (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hC (Pi.single j 1)
    _ = (Fintype.card ι : ℝ) * C := by
        have h1 : ∀ j : ι, dotProduct (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) = 1 :=
          fun j ↦ by simp [dotProduct, Pi.single_apply]
        simp [h1]

/-- Entrywise bound `(A i j) ^ 2 ≤ frobNormSq A`. -/
lemma sq_entry_le_frobNormSq (A : Matrix ι ι ℝ) (i j : ι) :
    (A i j) ^ 2 ≤ frobNormSq A := by
  rw [frobNormSq_apply]
  exact (Finset.single_le_sum (fun c _ ↦ sq_nonneg (A i c)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg (A r c))
      (Finset.mem_univ i))

/-- A real matrix with vanishing quadratic form is skew-symmetric. -/
lemma transpose_eq_neg_of_dotProduct_mulVec_eq_zero {A : Matrix ι ι ℝ}
    (hA : ∀ x : ι → ℝ, ∑ i : ι, x i * A.mulVec x i = 0) : Aᵀ = -A := by
  classical
  have hquad : ∀ x : ι → ℝ, dotProduct x (A.mulVec x) = 0 := hA
  have hdiag : ∀ i : ι, A i i = 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hquad (Pi.single i 1)
  ext i j
  have hpol := hquad (Pi.single i 1 + Pi.single j 1)
  have hexp : dotProduct (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
      (A.mulVec (Pi.single i 1 + Pi.single j 1)) = A i i + A i j + A j i + A j j := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    have hpt : ∀ a b : ι, dotProduct (Pi.single a (1 : ℝ)) (A.mulVec (Pi.single b 1)) = A a b :=
      fun a b ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hpt i i, hpt i j, hpt j i, hpt j j]; ring
  rw [hexp, hdiag i, hdiag j] at hpol
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  linarith

/-- Fréchet derivative of an affine map `x ↦ A.mulVec x + c`. -/
lemma fderiv_mulVec_add (A : Matrix ι ι ℝ) (c x : ι → ℝ) :
    fderiv ℝ (fun y : ι → ℝ ↦ A.mulVec y + c) x =
      (A.mulVecLin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).toContinuousLinearMap := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := (A.mulVecLin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).toContinuousLinearMap
  have h1 : HasFDerivAt (fun y : ι → ℝ ↦ A.mulVec y) L x := L.hasFDerivAt
  have h2 : HasFDerivAt (fun _ : ι → ℝ ↦ c) 0 x := hasFDerivAt_const (𝕜 := ℝ) c x
  have h12 := (h1.fun_add h2).fderiv
  rw [add_zero] at h12
  exact h12

/-- Lie bracket of two affine vector fields on `ι → ℝ`. -/
lemma lieBracket_affine (A C : Matrix ι ι ℝ) (u v x : ι → ℝ) :
    VectorField.lieBracket ℝ (fun y ↦ A.mulVec y + u) (fun y ↦ C.mulVec y + v) x =
      (C * A - A * C).mulVec x + (C.mulVec u - A.mulVec v) := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [fderiv_mulVec_add C v x, fderiv_mulVec_add A u x]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  abel

end MatrixAlgebraBasic

section MatrixAlgebraDecidable

variable {ι : Type*} [DecidableEq ι]

/-- Single-coordinate orthogonal projection matrix $P_i = e_i e_i^T$. -/
def coordProjMat (i : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (Pi.single i (1 : ℝ))

/-- Definitional characterization of `ProbabilityTheory.coordProjMat`. -/
@[grind =]
lemma coordProjMat_def (i : ι) :
    coordProjMat i = Matrix.diagonal (Pi.single i (1 : ℝ)) := rfl

/-- `coordProjMat i` is symmetric. -/
@[simp]
lemma coordProjMat_transpose (i : ι) : (coordProjMat i)ᵀ = coordProjMat i := by
  simp [coordProjMat_def]

/-- Matrix representation `linToMat f i j = f (e_j) i` of an $\mathbb{R}$-linear map on `ι → ℝ`. -/
def linToMat (f : (ι → ℝ) → (ι → ℝ)) : Matrix ι ι ℝ :=
  fun i j ↦ f (Pi.single j 1) i

/-- Entrywise evaluation of `ProbabilityTheory.linToMat`. -/
@[simp, grind =]
lemma linToMat_apply (f : (ι → ℝ) → (ι → ℝ)) (i j : ι) :
    linToMat f i j = f (Pi.single j 1) i := rfl

variable [Fintype ι]

/-- Frobenius squared norm of the identity matrix equals `Fintype.card ι`. -/
@[simp]
lemma frobNormSq_one : frobNormSq (1 : Matrix ι ι ℝ) = (Fintype.card ι : ℝ) := by
  simp [frobNormSq_apply, Matrix.one_apply]

/-- Action of `coordProjMat i` on a vector $x$. -/
@[simp]
lemma coordProjMat_mulVec (i : ι) (x : ι → ℝ) :
    (coordProjMat i).mulVec x = x i • Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp [coordProjMat_def, Matrix.mulVec_diagonal]
  · simp [coordProjMat_def, Matrix.mulVec_diagonal, Pi.single_eq_of_ne h]

/-- Quadratic form of `coordProjMat i`. -/
lemma dotProduct_coordProjMat_mulVec (i : ι) (x : ι → ℝ) :
    dotProduct x ((coordProjMat i).mulVec x) = (x i) ^ 2 := by
  rw [coordProjMat_mulVec]
  simp [dotProduct, Pi.single_apply, sq]

/-- Matrix-vector multiplication by `linToMat f` recovers `f` when `f` is $\mathbb{R}$-linear. -/
lemma linToMat_mulVec {f : (ι → ℝ) → (ι → ℝ)} (hf : IsLinearMap ℝ f) (x : ι → ℝ) :
    (linToMat f).mulVec x = f x := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := hf.mk' f
  have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hL : f x = ∑ j : ι, x j • f (Pi.single j 1) := by
    conv_lhs => rw [hx]
    change L (∑ j : ι, x j • Pi.single j 1) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ L.map_smul (x j) (Pi.single j 1)
  ext i
  rw [hL, Finset.sum_apply]
  simp [Matrix.mulVec, dotProduct, linToMat_apply, mul_comm]

end MatrixAlgebraDecidable

section BoundaryLangevinMatrices

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix representation of `B.A₀`. -/
def BoundaryLangevinDiffusion.matA₀ (B : BoundaryLangevinDiffusion ι κ) : Matrix ι ι ℝ :=
  linToMat B.A₀

/-- Matrix representation of `B.X k`. -/
def BoundaryLangevinDiffusion.matX (B : BoundaryLangevinDiffusion ι κ) (k : κ) : Matrix ι ι ℝ :=
  linToMat (B.X k)

/-- Stratonovich linear drift matrix
$M = \alpha_{\mathrm{scale}} (A_0 - \frac{\tilde{\gamma}}{2}(P_{i_-} + P_{i_+}))$. -/
noncomputable def BoundaryLangevinDiffusion.matM (B : BoundaryLangevinDiffusion ι κ) :
    Matrix ι ι ℝ :=
  B.scale • (B.matA₀ - (B.γTilde / 2) • (coordProjMat B.iMinus + coordProjMat B.iPlus))

/-- Skew-symmetric bulk Stratonovich noise matrix $N_k = \sqrt{\alpha_{\mathrm{scale}} \gamma} X_k$.
-/
noncomputable def BoundaryLangevinDiffusion.matN (B : BoundaryLangevinDiffusion ι κ) (k : κ) :
    Matrix ι ι ℝ :=
  Real.sqrt (B.scale * B.γ) • B.matX k

/-- Itô linear drift matrix $D = M + \frac{1}{2} \sum_k N_k^2$. -/
noncomputable def BoundaryLangevinDiffusion.matD [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) :
    Matrix ι ι ℝ :=
  B.matM + (1 / 2 : ℝ) • ∑ k : κ, B.matN k * B.matN k

/-- Adjoint/inverse linear drift matrix $D' = -M + \frac{1}{2} \sum_k N_k^2$. -/
noncomputable def BoundaryLangevinDiffusion.matDAdj [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) : Matrix ι ι ℝ :=
  -B.matM + (1 / 2 : ℝ) • ∑ k : κ, B.matN k * B.matN k

/-- Boundary thermostat diffusion covariance matrix
$Q = \alpha_{\mathrm{scale}} \tilde{\gamma} (T_- P_{i_-} + T_+ P_{i_+})$. -/
noncomputable def BoundaryLangevinDiffusion.matQ (B : BoundaryLangevinDiffusion ι κ) :
    Matrix ι ι ℝ :=
  (B.scale * B.γTilde * (B.TMinus : ℝ)) • coordProjMat B.iMinus +
    (B.scale * B.γTilde * (B.TPlus : ℝ)) • coordProjMat B.iPlus

/-- Time-dependent boundary forcing vector $b(t) = \alpha_{\mathrm{scale}} \tau_{\mathrm{ext}}(t)
e_{i_+}$. -/
noncomputable def BoundaryLangevinDiffusion.vecB (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) :
    ι → ℝ :=
  (B.scale * B.τExt t) • Pi.single B.iPlus 1

@[simp, grind =] lemma BoundaryLangevinDiffusion.matA₀_def (B : BoundaryLangevinDiffusion ι κ) :
    B.matA₀ = linToMat B.A₀ := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.matX_def (B : BoundaryLangevinDiffusion ι κ)
    (k : κ) : B.matX k = linToMat (B.X k) := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.matM_def (B : BoundaryLangevinDiffusion ι κ) :
    B.matM = B.scale • (B.matA₀ - (B.γTilde / 2) •
      (coordProjMat B.iMinus + coordProjMat B.iPlus)) := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.matN_def (B : BoundaryLangevinDiffusion ι κ)
    (k : κ) : B.matN k = Real.sqrt (B.scale * B.γ) • B.matX k := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.matD_def [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) :
    B.matD = B.matM + (1 / 2 : ℝ) • ∑ k : κ, B.matN k * B.matN k := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.matDAdj_def [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) :
    B.matDAdj = -B.matM + (1 / 2 : ℝ) • ∑ k : κ, B.matN k * B.matN k := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.matQ_def (B : BoundaryLangevinDiffusion ι κ) :
    B.matQ = (B.scale * B.γTilde * (B.TMinus : ℝ)) • coordProjMat B.iMinus +
      (B.scale * B.γTilde * (B.TPlus : ℝ)) • coordProjMat B.iPlus := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.vecB_def (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ) : B.vecB t = (B.scale * B.τExt t) • Pi.single B.iPlus 1 := rfl

/-- `B.matA₀` acts as `B.A₀` when `B.A₀` is linear. -/
lemma BoundaryLangevinDiffusion.matA₀_mulVec (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (x : ι → ℝ) : B.matA₀.mulVec x = B.A₀ x :=
  linToMat_mulVec hA₀ x

/-- `B.matX k` acts as `B.X k` when `B.X k` is linear. -/
lemma BoundaryLangevinDiffusion.matX_mulVec (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (k : κ) (x : ι → ℝ) :
    (B.matX k).mulVec x = B.X k x :=
  linToMat_mulVec (hX k) x

/-- Skew-symmetry of `B.matA₀`. -/
lemma BoundaryLangevinDiffusion.matA₀_transpose (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) : B.matA₀ᵀ = -B.matA₀ :=
  transpose_eq_neg_of_dotProduct_mulVec_eq_zero fun x ↦ by
    rw [B.matA₀_mulVec hA₀ x]; exact B.sum_mul_A₀_eq_zero x

/-- Skew-symmetry of `B.matX k`. -/
lemma BoundaryLangevinDiffusion.matX_transpose (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (k : κ) : (B.matX k)ᵀ = -B.matX k :=
  transpose_eq_neg_of_dotProduct_mulVec_eq_zero fun x ↦ by
    rw [B.matX_mulVec hX k x]; exact B.sum_mul_X_eq_zero k x

/-- Skew-symmetry of `B.matN k`. -/
lemma BoundaryLangevinDiffusion.matN_transpose (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (k : κ) : (B.matN k)ᵀ = -B.matN k := by
  rw [BoundaryLangevinDiffusion.matN_def, Matrix.transpose_smul, B.matX_transpose hX k, smul_neg]

/-- Symmetric part of `B.matM`. -/
lemma BoundaryLangevinDiffusion.matM_add_transpose (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) :
    B.matM + B.matMᵀ = -(B.scale * B.γTilde) • (coordProjMat B.iMinus + coordProjMat B.iPlus) := by
  simp only [BoundaryLangevinDiffusion.matM_def, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_add, coordProjMat_transpose, B.matA₀_transpose hA₀]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Symmetry of `B.matQ`. -/
lemma BoundaryLangevinDiffusion.matQ_transpose (B : BoundaryLangevinDiffusion ι κ) :
    B.matQᵀ = B.matQ := by
  simp [BoundaryLangevinDiffusion.matQ_def]

/-- Quadratic form of `B.matQ`. -/
lemma BoundaryLangevinDiffusion.dotProduct_matQ_mulVec (B : BoundaryLangevinDiffusion ι κ)
    (v : ι → ℝ) :
    dotProduct v (B.matQ.mulVec v) =
      B.scale * B.γTilde * (B.TMinus : ℝ) * (v B.iMinus) ^ 2 +
        B.scale * B.γTilde * (B.TPlus : ℝ) * (v B.iPlus) ^ 2 := by
  rw [BoundaryLangevinDiffusion.matQ_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_coordProjMat_mulVec, dotProduct_coordProjMat_mulVec]
  simp only [smul_eq_mul]

/-- Exact Lyapunov/covariance drift identity for the inverse flow matrix `matDAdj`:
$D' + (D')^T + \sum_k N_k N_k^T = \alpha_{\mathrm{scale}} \tilde{\gamma} (P_{i_-} + P_{i_+})$. -/
lemma BoundaryLangevinDiffusion.matDAdj_add_transpose_add_noise [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    B.matDAdj + B.matDAdjᵀ + ∑ k : κ, B.matN k * (B.matN k)ᵀ =
      (B.scale * B.γTilde) • (coordProjMat B.iMinus + coordProjMat B.iPlus) := by
  have hNsqT : ∀ k : κ, (B.matN k * B.matN k)ᵀ = B.matN k * B.matN k := fun k ↦ by
    rw [Matrix.transpose_mul, B.matN_transpose hX k, neg_mul_neg]
  have hNNT : ∀ k : κ, B.matN k * (B.matN k)ᵀ = -(B.matN k * B.matN k) := fun k ↦ by
    rw [B.matN_transpose hX k, mul_neg]
  have hsumT : (∑ k : κ, B.matN k * B.matN k)ᵀ = ∑ k : κ, B.matN k * B.matN k := by
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hNsqT k
  have hM : -B.matM + -(B.matM)ᵀ =
      (B.scale * B.γTilde) • (coordProjMat B.iMinus + coordProjMat B.iPlus) := by
    have h := congrArg Neg.neg (B.matM_add_transpose hA₀)
    rw [neg_add, neg_smul, neg_neg] at h
    exact h
  rw [BoundaryLangevinDiffusion.matDAdj_def, Matrix.transpose_add, Matrix.transpose_neg,
    Matrix.transpose_smul, hsumT]
  simp_rw [hNNT, Finset.sum_neg_distrib]
  calc (-B.matM + (1 / 2 : ℝ) • ∑ k : κ, B.matN k * B.matN k) +
          (-B.matMᵀ + (1 / 2 : ℝ) • ∑ k : κ, B.matN k * B.matN k) +
          -(∑ k : κ, B.matN k * B.matN k)
      = (-B.matM + -B.matMᵀ) +
          ((1 / 2 : ℝ) + (1 / 2 : ℝ) - 1) • ∑ k : κ, B.matN k * B.matN k := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        ring
    _ = -B.matM + -B.matMᵀ := by norm_num
    _ = (B.scale * B.γTilde) • (coordProjMat B.iMinus + coordProjMat B.iPlus) := hM

/-- Affine formula for `B.stratonovichDriftAt t`. -/
lemma BoundaryLangevinDiffusion.stratonovichDriftAt_eq_affine
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀) (t : ℝ) (x : ι → ℝ) :
    B.stratonovichDriftAt t x = B.matM.mulVec x + B.vecB t := by
  rw [BoundaryLangevinDiffusion.stratonovichDriftAt_apply, BoundaryLangevinDiffusion.driftAt_apply,
    BoundaryLangevinDiffusion.matM_def, BoundaryLangevinDiffusion.vecB_def,
    Matrix.smul_mulVec, Matrix.sub_mulVec, B.matA₀_mulVec hA₀ x,
    Matrix.smul_mulVec, Matrix.add_mulVec, coordProjMat_mulVec, coordProjMat_mulVec]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Linear formula for the bulk Stratonovich diffusion fields `B.stratonovichDiffusion (Sum.inl k)`.
-/
lemma BoundaryLangevinDiffusion.stratonovichDiffusion_inl_eq_mulVec
    (B : BoundaryLangevinDiffusion ι κ) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (k : κ) (x : ι → ℝ) :
    B.stratonovichDiffusion (Sum.inl k) x = (B.matN k).mulVec x := by
  rw [BoundaryLangevinDiffusion.stratonovichDiffusion_inl, BoundaryLangevinDiffusion.matN_def,
    Matrix.smul_mulVec, B.matX_mulVec hX k x]

/-- Explicit first- and second-order Fréchet expansion of `B.generatorAt t F x` for linear-bulk
diffusions and $C^\infty$ observables $F$. -/
theorem BoundaryLangevinDiffusion.generatorAt_eq_linear_form [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (t : ℝ) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (x : ι → ℝ) :
    B.generatorAt t F x =
      fderiv ℝ F x (B.matD.mulVec x + B.vecB t) +
        (1 / 2 : ℝ) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) x ((B.matN k).mulVec x) ((B.matN k).mulVec x) +
        (1 / 2 : ℝ) * (B.scale * B.γTilde * (B.TMinus : ℝ) *
            fderiv ℝ (fderiv ℝ F) x (Pi.single B.iMinus 1) (Pi.single B.iMinus 1) +
          B.scale * B.γTilde * (B.TPlus : ℝ) *
            fderiv ℝ (fderiv ℝ F) x (Pi.single B.iPlus 1) (Pi.single B.iPlus 1)) := by
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  rw [← B.stratonovichDiffusionOp_eq_generatorAt t hF x, stratonovichDiffusionOp_apply]
  rw [vecFieldAct_eq_fderiv _ (hdF x), B.stratonovichDriftAt_eq_affine hA₀ t x]
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  have hbulk : ∀ k : κ,
      vecFieldAct (B.stratonovichDiffusion (Sum.inl k))
        (vecFieldAct (B.stratonovichDiffusion (Sum.inl k)) F) x =
      fderiv ℝ (fderiv ℝ F) x ((B.matN k).mulVec x) ((B.matN k).mulVec x) +
        fderiv ℝ F x (((B.matN k) * (B.matN k)).mulVec x) := fun k ↦ by
    let Nk : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
      ((B.matN k).mulVecLin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).toContinuousLinearMap
    have hact : vecFieldAct (B.stratonovichDiffusion (Sum.inl k)) F =
        fun y ↦ fderiv ℝ F y (Nk y) := by
      ext y
      rw [vecFieldAct_eq_fderiv _ (hdF y), B.stratonovichDiffusion_inl_eq_mulVec hX k y]
      rfl
    rw [hact, vecFieldAct_eq_fderiv _ ((hdfF x).clm_apply Nk.differentiableAt),
      fderiv_clm_apply (hdfF x) Nk.differentiableAt,
      B.stratonovichDiffusion_inl_eq_mulVec hX k x]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.fderiv]
    change fderiv ℝ F x ((B.matN k).mulVec ((B.matN k).mulVec x)) +
      fderiv ℝ (fderiv ℝ F) x ((B.matN k).mulVec x) ((B.matN k).mulVec x) = _
    rw [Matrix.mulVec_mulVec, add_comm]
  have hconst : ∀ (c : ℝ) (i : ι), 0 ≤ c →
      vecFieldAct (fun _ : ι → ℝ ↦ Real.sqrt c • Pi.single i 1)
        (vecFieldAct (fun _ : ι → ℝ ↦ Real.sqrt c • Pi.single i 1) F) x =
      c * fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single i 1) := fun c i hc ↦ by
    let w : ι → ℝ := Real.sqrt c • Pi.single i 1
    have hact : vecFieldAct (fun _ : ι → ℝ ↦ w) F = fun y ↦ fderiv ℝ F y w :=
      funext fun y ↦ vecFieldAct_eq_fderiv _ (hdF y)
    have hhd : HasFDerivAt (fun y ↦ fderiv ℝ F y w)
        ((fderiv ℝ (fderiv ℝ F) x).flip w) x := by
      simpa using (hdfF x).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    rw [hact, vecFieldAct_eq_fderiv _ hhd.differentiableAt, hhd.fderiv]
    simp only [ContinuousLinearMap.flip_apply, w, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt hc]
  have hTMinus_nn : 0 ≤ B.scale * B.γTilde * (B.TMinus : ℝ) := by
    have := B.scale_pos; have := B.γTilde_pos; positivity
  have hTPlus_nn : 0 ≤ B.scale * B.γTilde * (B.TPlus : ℝ) := by
    have := B.scale_pos; have := B.γTilde_pos; positivity
  have hinr_false : vecFieldAct (B.stratonovichDiffusion (Sum.inr false))
      (vecFieldAct (B.stratonovichDiffusion (Sum.inr false)) F) x =
      B.scale * B.γTilde * (B.TMinus : ℝ) *
        fderiv ℝ (fderiv ℝ F) x (Pi.single B.iMinus 1) (Pi.single B.iMinus 1) :=
    hconst _ B.iMinus hTMinus_nn
  have hinr_true : vecFieldAct (B.stratonovichDiffusion (Sum.inr true))
      (vecFieldAct (B.stratonovichDiffusion (Sum.inr true)) F) x =
      B.scale * B.γTilde * (B.TPlus : ℝ) *
        fderiv ℝ (fderiv ℝ F) x (Pi.single B.iPlus 1) (Pi.single B.iPlus 1) :=
    hconst _ B.iPlus hTPlus_nn
  simp_rw [hbulk]
  rw [hinr_false, hinr_true, Finset.sum_add_distrib]
  have hD : fderiv ℝ F x (B.matD.mulVec x + B.vecB t) =
      fderiv ℝ F x (B.matM.mulVec x + B.vecB t) +
        (1 / 2 : ℝ) * ∑ k : κ, fderiv ℝ F x ((B.matN k * B.matN k).mulVec x) := by
    rw [BoundaryLangevinDiffusion.matD_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sum_mulVec, add_right_comm, map_add, map_smul, map_sum, smul_eq_mul]
  rw [hD]; ring

end BoundaryLangevinMatrices

section Controllability

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Boundary thermostat basis vectors indexed by `Bool`: `false ↦ e_{i_-}`, `true ↦ e_{i_+}`. -/
def BoundaryLangevinDiffusion.bathBasisVec (B : BoundaryLangevinDiffusion ι κ) : Bool → (ι → ℝ)
  | false => Pi.single B.iMinus 1
  | true => Pi.single B.iPlus 1

@[simp, grind =] lemma BoundaryLangevinDiffusion.bathBasisVec_false
    (B : BoundaryLangevinDiffusion ι κ) : B.bathBasisVec false = Pi.single B.iMinus 1 := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.bathBasisVec_true
    (B : BoundaryLangevinDiffusion ι κ) : B.bathBasisVec true = Pi.single B.iPlus 1 := rfl

variable [Fintype κ]

/-- Elementary controllability operator: `none` applies `B.matDAdj`, while `some k` applies
`B.matN k`. -/
noncomputable def BoundaryLangevinDiffusion.ctrlOp (B : BoundaryLangevinDiffusion ι κ) :
    Option κ → (ι → ℝ) → (ι → ℝ)
  | none => B.matDAdj.mulVec
  | some k => (B.matN k).mulVec

@[simp, grind =] lemma BoundaryLangevinDiffusion.ctrlOp_none (B : BoundaryLangevinDiffusion ι κ)
    (v : ι → ℝ) : B.ctrlOp none v = B.matDAdj.mulVec v := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.ctrlOp_some (B : BoundaryLangevinDiffusion ι κ)
    (k : κ) (v : ι → ℝ) : B.ctrlOp (some k) v = (B.matN k).mulVec v := rfl

/-- Controllability word vector of depth $j$ obtained by iteratively applying `B.ctrlOp` along
`w : Fin j → Option κ` to a boundary thermostat vector `B.bathBasisVec b`. -/
noncomputable def BoundaryLangevinDiffusion.ctrlVec (B : BoundaryLangevinDiffusion ι κ) :
    ∀ {j : ℕ}, (Fin j → Option κ) → Bool → (ι → ℝ)
  | 0, _, b => B.bathBasisVec b
  | _ + 1, w, b => B.ctrlOp (w 0) (B.ctrlVec (fun r ↦ w r.succ) b)

@[simp, grind =] lemma BoundaryLangevinDiffusion.ctrlVec_zero (B : BoundaryLangevinDiffusion ι κ)
    (w : Fin 0 → Option κ) (b : Bool) : B.ctrlVec w b = B.bathBasisVec b := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.ctrlVec_succ (B : BoundaryLangevinDiffusion ι κ)
    {j : ℕ} (w : Fin (j + 1) → Option κ) (b : Bool) :
    B.ctrlVec w b = B.ctrlOp (w 0) (B.ctrlVec (fun r ↦ w r.succ) b) := rfl

/-- Controllability subspace $U_j$ generated up to depth $j$ from $\{e_{i_-}, e_{i_+}\}$ under
$D'$ and $(N_k)_{k \in \kappa}$. -/
noncomputable def BoundaryLangevinDiffusion.ctrlSubmodule (B : BoundaryLangevinDiffusion ι κ) :
    ℕ → Submodule ℝ (ι → ℝ)
  | 0 => Submodule.span ℝ {Pi.single B.iMinus (1 : ℝ), Pi.single B.iPlus (1 : ℝ)}
  | j + 1 => B.ctrlSubmodule j ⊔
      Submodule.map B.matDAdj.mulVecLin (B.ctrlSubmodule j) ⊔
      ⨆ k : κ, Submodule.map (B.matN k).mulVecLin (B.ctrlSubmodule j)

@[simp, grind =] lemma BoundaryLangevinDiffusion.ctrlSubmodule_zero
    (B : BoundaryLangevinDiffusion ι κ) :
    B.ctrlSubmodule 0 =
      Submodule.span ℝ {Pi.single B.iMinus (1 : ℝ), Pi.single B.iPlus (1 : ℝ)} := rfl

@[simp, grind =] lemma BoundaryLangevinDiffusion.ctrlSubmodule_succ
    (B : BoundaryLangevinDiffusion ι κ) (j : ℕ) :
    B.ctrlSubmodule (j + 1) = B.ctrlSubmodule j ⊔
      Submodule.map B.matDAdj.mulVecLin (B.ctrlSubmodule j) ⊔
      ⨆ k : κ, Submodule.map (B.matN k).mulVecLin (B.ctrlSubmodule j) := rfl

lemma BoundaryLangevinDiffusion.ctrlSubmodule_mono (B : BoundaryLangevinDiffusion ι κ) :
    Monotone B.ctrlSubmodule :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left.trans le_sup_left

private lemma BoundaryLangevinDiffusion.ctrlSubmodule_stable_of_eq
    (B : BoundaryLangevinDiffusion ι κ) {j : ℕ}
    (h : B.ctrlSubmodule (j + 1) = B.ctrlSubmodule j) :
    ∀ m : ℕ, B.ctrlSubmodule (j + m) = B.ctrlSubmodule j
  | 0 => rfl
  | m + 1 => by
    have hm := B.ctrlSubmodule_stable_of_eq h m
    calc B.ctrlSubmodule (j + (m + 1))
        = B.ctrlSubmodule ((j + m) + 1) := by rw [add_assoc]
      _ = B.ctrlSubmodule (j + m) ⊔
            Submodule.map B.matDAdj.mulVecLin (B.ctrlSubmodule (j + m)) ⊔
            ⨆ k : κ, Submodule.map (B.matN k).mulVecLin (B.ctrlSubmodule (j + m)) := rfl
      _ = B.ctrlSubmodule j ⊔ Submodule.map B.matDAdj.mulVecLin (B.ctrlSubmodule j) ⊔
            ⨆ k : κ, Submodule.map (B.matN k).mulVecLin (B.ctrlSubmodule j) := by rw [hm]
      _ = B.ctrlSubmodule (j + 1) := rfl
      _ = B.ctrlSubmodule j := h

/-- Stabilization of the ascending controllability chain at depth `Fintype.card ι`. -/
lemma BoundaryLangevinDiffusion.ctrlSubmodule_card_succ
    (B : BoundaryLangevinDiffusion ι κ) :
    B.ctrlSubmodule (Fintype.card ι + 1) = B.ctrlSubmodule (Fintype.card ι) := by
  by_cases h : ∃ j ≤ Fintype.card ι, B.ctrlSubmodule (j + 1) = B.ctrlSubmodule j
  · rcases h with ⟨j, hj, heq⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
    rw [hm, add_assoc, B.ctrlSubmodule_stable_of_eq heq (m + 1),
      B.ctrlSubmodule_stable_of_eq heq m]
  · push Not at h
    have hstrict : ∀ j ≤ Fintype.card ι, B.ctrlSubmodule j < B.ctrlSubmodule (j + 1) :=
      fun j hj ↦ lt_of_le_of_ne (B.ctrlSubmodule_mono (Nat.le_succ j)) (Ne.symm (h j hj))
    have hrank : ∀ j ≤ Fintype.card ι, j ≤ Module.finrank ℝ (B.ctrlSubmodule j) := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict m (Nat.le_of_succ_le hm))
        omega
    have htop : B.ctrlSubmodule (Fintype.card ι) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      refine le_antisymm (Submodule.finrank_le _) ?_
      have hdim : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := by simp
      rw [hdim]
      exact hrank (Fintype.card ι) le_rfl
    exact le_antisymm (by rw [htop]; exact le_top) (B.ctrlSubmodule_mono (Nat.le_succ _))

/-- Invariance of `B.ctrlSubmodule (Fintype.card ι)` under `B.matDAdj`, `B.matN k`, and `B.matM`.
-/
lemma BoundaryLangevinDiffusion.ctrlSubmodule_card_invariant
    (B : BoundaryLangevinDiffusion ι κ) :
    (∀ v ∈ B.ctrlSubmodule (Fintype.card ι),
      B.matDAdj.mulVec v ∈ B.ctrlSubmodule (Fintype.card ι)) ∧
    (∀ (k : κ) (v : ι → ℝ), v ∈ B.ctrlSubmodule (Fintype.card ι) →
      (B.matN k).mulVec v ∈ B.ctrlSubmodule (Fintype.card ι)) ∧
    (∀ v ∈ B.ctrlSubmodule (Fintype.card ι),
      B.matM.mulVec v ∈ B.ctrlSubmodule (Fintype.card ι)) := by
  set U := B.ctrlSubmodule (Fintype.card ι)
  have hstab : B.ctrlSubmodule (Fintype.card ι + 1) = U := B.ctrlSubmodule_card_succ
  have hD' : ∀ v ∈ U, B.matDAdj.mulVec v ∈ U := fun v hv ↦ by
    rw [← hstab, BoundaryLangevinDiffusion.ctrlSubmodule_succ]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv))
  have hN : ∀ (k : κ) (v : ι → ℝ), v ∈ U → (B.matN k).mulVec v ∈ U := fun k v hv ↦ by
    rw [← hstab, BoundaryLangevinDiffusion.ctrlSubmodule_succ]
    exact Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem hv))
  have hM : ∀ v ∈ U, B.matM.mulVec v ∈ U := fun v hv ↦ by
    have hident : B.matM = (1 / 2 : ℝ) • (∑ k : κ, B.matN k * B.matN k) - B.matDAdj := by
      rw [BoundaryLangevinDiffusion.matDAdj_def]; abel
    rw [hident, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
    refine U.sub_mem (U.smul_mem _ (U.sum_mem fun k _ ↦ ?_)) (hD' v hv)
    rw [← Matrix.mulVec_mulVec]
    exact hN k _ (hN k v hv)
  exact ⟨hD', hN, hM⟩

/-- Every iterated Lie bracket at time $0$ is affine with linear part preserving `U` and constant
term lying in `U`. -/
private lemma BoundaryLangevinDiffusion.iteratedBracketSet_affine_mem_ctrl
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∀ (r : ℕ) (W : (ι → ℝ) → (ι → ℝ)),
      W ∈ iteratedBracketSet (B.stratonovichDriftAt 0) B.stratonovichDiffusion r →
      ∃ (L : Matrix ι ι ℝ) (c : ι → ℝ),
        (∀ x, W x = L.mulVec x + c) ∧
        (∀ v ∈ B.ctrlSubmodule (Fintype.card ι), L.mulVec v ∈ B.ctrlSubmodule (Fintype.card ι)) ∧
        c ∈ B.ctrlSubmodule (Fintype.card ι) := by
  set U := B.ctrlSubmodule (Fintype.card ι)
  have hU0 : B.ctrlSubmodule 0 ≤ U := B.ctrlSubmodule_mono (Nat.zero_le _)
  have him : Pi.single B.iMinus (1 : ℝ) ∈ U := hU0 (Submodule.subset_span (by simp))
  have hip : Pi.single B.iPlus (1 : ℝ) ∈ U := hU0 (Submodule.subset_span (by simp))
  obtain ⟨_, hN_inv, hM_inv⟩ := B.ctrlSubmodule_card_invariant
  have hstep : ∀ {A L : Matrix ι ι ℝ} {u c : ι → ℝ},
      (∀ v ∈ U, A.mulVec v ∈ U) → u ∈ U →
      (∀ v ∈ U, L.mulVec v ∈ U) → c ∈ U →
      ∃ (L' : Matrix ι ι ℝ) (c' : ι → ℝ),
        (∀ x, VectorField.lieBracket ℝ (fun y ↦ A.mulVec y + u) (fun y ↦ L.mulVec y + c) x =
          L'.mulVec x + c') ∧
        (∀ v ∈ U, L'.mulVec v ∈ U) ∧ c' ∈ U := fun {A L u c} hA hu hL hc ↦
    ⟨L * A - A * L, L.mulVec u - A.mulVec c, fun x ↦ lieBracket_affine A L u c x,
      fun v hv ↦ by
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact U.sub_mem (hL _ (hA v hv)) (hA _ (hL v hv)),
      U.sub_mem (hL u hu) (hA c hc)⟩
  have hdiff : ∀ s : κ ⊕ Bool, ∃ (A : Matrix ι ι ℝ) (u : ι → ℝ),
      (∀ x, B.stratonovichDiffusion s x = A.mulVec x + u) ∧
      (∀ v ∈ U, A.mulVec v ∈ U) ∧ u ∈ U := fun s ↦ by
    cases s with
    | inl k =>
      exact ⟨B.matN k, 0, fun x ↦ by
        simpa using B.stratonovichDiffusion_inl_eq_mulVec hX k x, hN_inv k, U.zero_mem⟩
    | inr b =>
      cases b with
      | false =>
        exact ⟨0, Real.sqrt (B.scale * B.γTilde * (B.TMinus : ℝ)) • Pi.single B.iMinus 1,
          fun _ ↦ by simp, fun _ _ ↦ by simp, U.smul_mem _ him⟩
      | true =>
        exact ⟨0, Real.sqrt (B.scale * B.γTilde * (B.TPlus : ℝ)) • Pi.single B.iPlus 1,
          fun _ ↦ by simp, fun _ _ ↦ by simp, U.smul_mem _ hip⟩
  intro r
  induction r with
  | zero =>
    rintro W ⟨s, rfl⟩
    exact hdiff s
  | succ m ih =>
    intro W hW
    rcases hW with hW | ⟨Y, hY, ⟨s, rfl⟩ | rfl⟩
    · exact ih W hW
    · obtain ⟨A, u, hVeq, hA, hu⟩ := hdiff s
      obtain ⟨L, c, hYeq, hL, hc⟩ := ih Y hY
      rw [show B.stratonovichDiffusion s = fun y ↦ A.mulVec y + u from funext hVeq,
        show Y = fun y ↦ L.mulVec y + c from funext hYeq]
      exact hstep hA hu hL hc
    · obtain ⟨L, c, hYeq, hL, hc⟩ := ih Y hY
      rw [show B.stratonovichDriftAt 0 = fun y ↦ B.matM.mulVec y + B.vecB 0 from
          funext fun y ↦ B.stratonovichDriftAt_eq_affine hA₀ 0 y,
        show Y = fun y ↦ L.mulVec y + c from funext hYeq]
      exact hstep hM_inv (U.smul_mem _ hip) hL hc

/-- Parabolic Hörmander hypoellipticity implies full linear controllability at depth
`Fintype.card ι`: `B.ctrlSubmodule (Fintype.card ι) = ⊤`. -/
theorem BoundaryLangevinDiffusion.ctrlSubmodule_card_eq_top
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    B.ctrlSubmodule (Fintype.card ι) = ⊤ := by
  obtain ⟨r, hr⟩ := BoundaryLangevinDiffusion.IsHypoelliptic.hormander_stratonovich (B := B) 0 0
  rw [eq_top_iff, ← hr, iteratedBracketSpanAt_apply, Submodule.span_le]
  rintro _ ⟨W, hW, rfl⟩
  obtain ⟨L, c, hWeq, _, hc⟩ := B.iteratedBracketSet_affine_mem_ctrl hA₀ hX r W hW
  simpa [hWeq 0] using hc

/-- Explicit spanning description of `B.ctrlSubmodule j` by depth-`≤ j` controllability word
vectors `B.ctrlVec`. -/
lemma BoundaryLangevinDiffusion.ctrlSubmodule_eq_span_ctrlVec
    (B : BoundaryLangevinDiffusion ι κ) (j : ℕ) :
    B.ctrlSubmodule j =
      Submodule.span ℝ (⋃ m : Fin (j + 1),
        range fun p : (Fin m → Option κ) × Bool ↦ B.ctrlVec p.1 p.2) := by
  induction j with
  | zero =>
    rw [BoundaryLangevinDiffusion.ctrlSubmodule_zero]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro v (rfl | rfl)
      · exact Submodule.subset_span (mem_iUnion.mpr ⟨⟨0, Nat.zero_lt_one⟩,
          ⟨(Fin.elim0, false), rfl⟩⟩)
      · exact Submodule.subset_span (mem_iUnion.mpr ⟨⟨0, Nat.zero_lt_one⟩,
          ⟨(Fin.elim0, true), rfl⟩⟩)
    · rintro _ ⟨_, ⟨⟨m, hm⟩, rfl⟩, ⟨⟨w, b⟩, rfl⟩⟩
      have hm0 : m = 0 := Nat.lt_one_iff.mp hm
      subst hm0
      cases b <;> exact Submodule.subset_span (by simp)
  | succ n ih =>
    rw [BoundaryLangevinDiffusion.ctrlSubmodule_succ, ih]
    set S_n : Set (ι → ℝ) := ⋃ m : Fin (n + 1),
      range fun p : (Fin m → Option κ) × Bool ↦ B.ctrlVec p.1 p.2
    set S_s : Set (ι → ℝ) := ⋃ m : Fin (n + 2),
      range fun p : (Fin m → Option κ) × Bool ↦ B.ctrlVec p.1 p.2
    have hsub : S_n ⊆ S_s := by
      rintro v ⟨_, ⟨m, rfl⟩, hv⟩
      exact mem_iUnion.mpr ⟨m.castSucc, hv⟩
    have hmapOp : ∀ (op : Option κ),
        Submodule.map (match op with | none => B.matDAdj.mulVecLin | some k => (B.matN k).mulVecLin)
          (Submodule.span ℝ S_n) ≤ Submodule.span ℝ S_s := fun op ↦ by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rcases mem_iUnion.mp hv with ⟨⟨m, hm⟩, ⟨⟨w, b⟩, rfl⟩⟩
      let w' : Fin (m + 1) → Option κ := Fin.cons op w
      have htail : (fun r : Fin m ↦ w' r.succ) = w := funext fun r ↦ by simp [w']
      have heq : B.ctrlVec w' b =
          (match op with | none => B.matDAdj.mulVecLin | some k => (B.matN k).mulVecLin)
            (B.ctrlVec w b) := by
        rw [BoundaryLangevinDiffusion.ctrlVec_succ, htail]
        cases op <;> simp only [w', Fin.cons_zero, BoundaryLangevinDiffusion.ctrlOp_none,
          BoundaryLangevinDiffusion.ctrlOp_some, Matrix.mulVecLin_apply]
      exact Submodule.subset_span
        (mem_iUnion.mpr ⟨⟨m + 1, Nat.succ_lt_succ hm⟩, ⟨(w', b), heq⟩⟩)
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · exact sup_le (sup_le (Submodule.span_mono hsub) (hmapOp none))
        (iSup_le fun k ↦ hmapOp (some k))
    · rintro _ ⟨_, ⟨⟨m, hm⟩, rfl⟩, ⟨⟨w, b⟩, rfl⟩⟩
      change B.ctrlVec w b ∈ _
      cases m with
      | zero =>
        exact Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.subset_span (mem_iUnion.mpr ⟨⟨0, Nat.zero_lt_succ n⟩, ⟨(w, b), rfl⟩⟩)))
      | succ r =>
        have hr : r < n + 1 := Nat.lt_of_succ_lt_succ hm
        have hmem : B.ctrlVec (fun t : Fin r ↦ w t.succ) b ∈ Submodule.span ℝ S_n :=
          Submodule.subset_span (mem_iUnion.mpr ⟨⟨r, hr⟩, ⟨(fun t ↦ w t.succ, b), rfl⟩⟩)
        rw [BoundaryLangevinDiffusion.ctrlVec_succ]
        cases h0 : w 0 with
        | none =>
          exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hmem))
        | some k =>
          exact Submodule.mem_sup_right
            (Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem hmem))

/-- Quantitative controllability Gramian lower bound: under parabolic hypoellipticity, there is a
strictly positive constant $c_0 > 0$ such that the squared projections onto all depth-`≤ |ι|`
controllability word vectors dominate $c_0 \|y\|_2^2$ for every $y \in \mathbb{R}^\iota$. -/
theorem BoundaryLangevinDiffusion.exists_ctrl_energy_lower_bound
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ c₀ > 0, ∀ y : ι → ℝ,
      c₀ * dotProduct y y ≤
        ∑ m : Fin (Fintype.card ι + 1),
          ∑ w : Fin m → Option κ, ∑ b : Bool, (dotProduct (B.ctrlVec w b) y) ^ 2 := by
  let q : (ι → ℝ) → ℝ := fun y ↦
    ∑ m : Fin (Fintype.card ι + 1),
      ∑ w : Fin m → Option κ, ∑ b : Bool, (dotProduct (B.ctrlVec w b) y) ^ 2
  let S : Set (ι → ℝ) := {y : ι → ℝ | dotProduct y y = 1}
  have hq_cont : Continuous q := by fun_prop
  have hS_closed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hS_bdd : Bornology.IsBounded S :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖y‖ ^ 2 ≤ 1 := by
        have h1 : dotProduct y y = 1 := hy
        simpa [h1] using norm_sq_le_dotProduct_self y
      nlinarith [norm_nonneg y]⟩
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_nonempty : S.Nonempty :=
    ⟨Pi.single B.iMinus 1, by simp [S, dotProduct, Pi.single_apply]⟩
  obtain ⟨y₀, hy₀S, hy₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hq_cont.continuousOn
  have hq_pos : ∀ y ∈ S, 0 < q y := fun y hy ↦ by
    have hnn : 0 ≤ q y :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn fun hzero ↦ ?_
    have hzero' : q y = 0 := hzero.symm
    have horth : ∀ (m : Fin (Fintype.card ι + 1)) (w : Fin m → Option κ) (b : Bool),
        dotProduct (B.ctrlVec w b) y = 0 := fun m w b ↦ by
      have hm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hzero' m (Finset.mem_univ m)
      have hw := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hm w (Finset.mem_univ w)
      have hb := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hw b
        (Finset.mem_univ b)
      exact sq_eq_zero_iff.mp hb
    let φ : (ι → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ dotProduct v y
        map_add' := fun u v ↦ add_dotProduct u v y
        map_smul' := fun r v ↦ by simp [smul_dotProduct] }
    have hspan_top : Submodule.span ℝ (⋃ m : Fin (Fintype.card ι + 1),
        range fun p : (Fin m → Option κ) × Bool ↦ B.ctrlVec p.1 p.2) = ⊤ := by
      rw [← B.ctrlSubmodule_eq_span_ctrlVec (Fintype.card ι)]
      exact B.ctrlSubmodule_card_eq_top hA₀ hX
    have hker : (⊤ : Submodule ℝ (ι → ℝ)) ≤ LinearMap.ker φ := by
      rw [← hspan_top, Submodule.span_le]
      rintro _ ⟨_, ⟨m, rfl⟩, ⟨⟨w, b⟩, rfl⟩⟩
      exact horth m w b
    have hyy : dotProduct y y = 0 := hker trivial
    have : (1 : ℝ) = 0 := hy.symm.trans hyy
    norm_num at this
  refine ⟨q y₀, hq_pos y₀ hy₀S, fun y ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; simp [q]
  · have hnorm_pos : 0 < dotProduct y y :=
      lt_of_le_of_ne (dotProduct_self_nonneg y) (Ne.symm (mt dotProduct_self_eq_zero.mp hy0))
    set r : ℝ := Real.sqrt (dotProduct y y)
    have hunit : (r⁻¹ • y) ∈ S := by
      simp only [S, mem_ofPred_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
    have hmin : q y₀ ≤ q (r⁻¹ • y) := hy₀_min hunit
    have hhom : q (r⁻¹ • y) = (r ^ 2)⁻¹ * q y := by
      simp only [q, dotProduct_smul, smul_eq_mul, mul_pow, inv_pow, ← Finset.mul_sum]
    have hr2 : r ^ 2 = dotProduct y y := Real.sq_sqrt hnorm_pos.le
    rw [hhom, hr2, inv_mul_eq_div, le_div_iff₀ hnorm_pos] at hmin
    exact hmin

end Controllability

section MatrixExponentialDeriv

open NormedSpace
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise derivative of $s \mapsto (A^m \exp(s A))_{ij}$. -/
private lemma hasDerivAt_pow_mul_exp_smul_entry (A : Matrix ι ι ℝ) (m : ℕ) (s : ℝ) (i j : ι) :
    HasDerivAt (fun t : ℝ ↦ (A ^ m * exp (t • A)) i j)
      ((A ^ (m + 1) * exp (s • A)) i j) s := by
  have hexp : HasDerivAt (fun t : ℝ ↦ exp (t • A)) (A * exp (s • A)) s :=
    hasDerivAt_exp_smul_const' A s
  let ev : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (A ^ m * M) i j
        map_add' := fun X Y ↦ by simp [mul_add]
        map_smul' := fun r X ↦ by simp }
  have hd := ev.hasFDerivAt.comp_hasDerivAt s hexp
  have heq : ev (A * exp (s • A)) = (A ^ (m + 1) * exp (s • A)) i j := by
    change (A ^ m * (A * exp (s • A))) i j = _
    rw [← Matrix.mul_assoc, ← pow_succ]
  have hfun : (⇑ev ∘ fun t : ℝ ↦ exp (t • A)) = fun t : ℝ ↦ (A ^ m * exp (t • A)) i j := rfl
  rw [hfun] at hd
  exact heq ▸ hd

/-- Entrywise derivative of $s \mapsto (\exp(s A) v)_i$. -/
private lemma hasDerivAt_exp_smul_mulVec (A : Matrix ι ι ℝ) (v : ι → ℝ) (s : ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ (exp (t • A)).mulVec v i)
      ((A * exp (s • A)).mulVec v i) s := by
  have hrow : ∀ j : ι, HasDerivAt (fun t : ℝ ↦ exp (t • A) i j) ((A * exp (s • A)) i j) s :=
    fun j ↦ by simpa using hasDerivAt_pow_mul_exp_smul_entry A 0 s i j
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hrow j).mul_const (v j)
  simpa [Matrix.mulVec, dotProduct] using hsum

/-- Continuity of $s \mapsto (A^m \exp(s A))_{ij}$. -/
private lemma continuous_pow_mul_exp_smul_entry (A : Matrix ι ι ℝ) (m : ℕ) (i j : ι) :
    Continuous (fun s : ℝ ↦ (A ^ m * exp (s • A)) i j) :=
  continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_pow_mul_exp_smul_entry A m s i j).continuousAt

end MatrixExponentialDeriv

section MatrixExponentialBounds

open NormedSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Contraction and coercivity of `exp A` from two-sided bounds on the symmetric part `A + Aᵀ`.
-/
theorem dotProduct_exp_bounds_of_symm_part {A : Matrix ι ι ℝ} {c : ℝ}
    (hlo : ∀ u : ι → ℝ, -c * dotProduct u u ≤ dotProduct u ((A + Aᵀ).mulVec u))
    (hhi : ∀ u : ι → ℝ, dotProduct u ((A + Aᵀ).mulVec u) ≤ 0) (v : ι → ℝ) :
    Real.exp (-c) * dotProduct v v ≤ dotProduct ((exp A).mulVec v) ((exp A).mulVec v) ∧
      dotProduct ((exp A).mulVec v) ((exp A).mulVec v) ≤ dotProduct v v := by
  let u : ℝ → ι → ℝ := fun s ↦ (exp (s • A)).mulVec v
  let g : ℝ → ℝ := fun s ↦ dotProduct (u s) (u s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (dotProduct (u s) ((A + Aᵀ).mulVec (u s))) s := fun s ↦ by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hasDerivAt_exp_smul_mulVec A v s i).mul (hasDerivAt_exp_smul_mulVec A v s i)
    change HasDerivAt (fun t ↦ ∑ i : ι, u t i * u t i) _ s
    convert hsum using 1
    have hAu : (A * exp (s • A)).mulVec v = A.mulVec (u s) := by
      simp [u, Matrix.mulVec_mulVec]
    have hT : dotProduct (u s) (Aᵀ.mulVec (u s)) = dotProduct (A.mulVec (u s)) (u s) := by
      rw [dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hAu, Matrix.add_mulVec, dotProduct_add, hT]
    simp only [dotProduct]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hg0 : g 0 = dotProduct v v := by simp [g, u]
  have hg1 : g 1 = dotProduct ((exp A).mulVec v) ((exp A).mulVec v) := by simp [g, u]
  have hupper : g 1 ≤ g 0 := by
    have hanti : AntitoneOn g (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by rw [(hg_deriv s).deriv]; exact hhi (u s))
    exact hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hlower : Real.exp (-c) * g 0 ≤ g 1 := by
    let h : ℝ → ℝ := fun s ↦ Real.exp (c * s) * g s
    have hh_deriv : ∀ s : ℝ,
        HasDerivAt h (Real.exp (c * s) * (c * g s + dotProduct (u s) ((A + Aᵀ).mulVec (u s))))
          s := fun s ↦ by
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (Real.exp (c * s) * c) s := by
        simpa using ((hasDerivAt_id s).const_mul c).exp
      convert he.mul (hg_deriv s) using 1; ring
    have hmono : MonotoneOn h (Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hh_deriv s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by
          rw [(hh_deriv s).deriv]
          exact mul_nonneg (Real.exp_pos _).le (by linarith [hlo (u s)]))
    have h01 : h 0 ≤ h 1 :=
      hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [h, mul_zero, Real.exp_zero, one_mul, mul_one] at h01
    calc Real.exp (-c) * g 0
        ≤ Real.exp (-c) * (Real.exp c * g 1) :=
          mul_le_mul_of_nonneg_left h01 (Real.exp_pos _).le
      _ = g 1 := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact ⟨hg0 ▸ hg1 ▸ hlower, hg0 ▸ hg1 ▸ hupper⟩

/-- Single-step exponential generator matrix $A(h, \delta) = h M + \sum_k \delta_k N_k$. -/
noncomputable def BoundaryLangevinDiffusion.stepGenMat [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (h : ℝ) (δ : κ → ℝ) : Matrix ι ι ℝ :=
  h • B.matM + ∑ k : κ, δ k • B.matN k

@[simp, grind =] lemma BoundaryLangevinDiffusion.stepGenMat_def [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (h : ℝ) (δ : κ → ℝ) :
    B.stepGenMat h δ = h • B.matM + ∑ k : κ, δ k • B.matN k := rfl

/-- Symmetric part of `B.stepGenMat h δ`: independent of the Brownian increment `δ`. -/
lemma BoundaryLangevinDiffusion.stepGenMat_add_transpose [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (h : ℝ) (δ : κ → ℝ) :
    B.stepGenMat h δ + (B.stepGenMat h δ)ᵀ =
      -(h * (B.scale * B.γTilde)) • (coordProjMat B.iMinus + coordProjMat B.iPlus) := by
  rw [BoundaryLangevinDiffusion.stepGenMat_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_sum]
  have hN : ∑ k : κ, (δ k • B.matN k)ᵀ = -(∑ k : κ, δ k • B.matN k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_smul, B.matN_transpose hX k, smul_neg]
  rw [hN]
  calc (h • B.matM + ∑ k : κ, δ k • B.matN k) + (h • B.matMᵀ + -∑ k : κ, δ k • B.matN k)
      = h • (B.matM + B.matMᵀ) := by rw [smul_add]; abel
    _ = h • (-(B.scale * B.γTilde) • (coordProjMat B.iMinus + coordProjMat B.iPlus)) := by
        rw [B.matM_add_transpose hA₀]
    _ = -(h * (B.scale * B.γTilde)) • (coordProjMat B.iMinus + coordProjMat B.iPlus) := by
        rw [smul_smul, mul_neg]

private lemma BoundaryLangevinDiffusion.dotProduct_symm_stepGenMat_bounds [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) (u : ι → ℝ) :
    -(h * (B.scale * B.γTilde)) * dotProduct u u ≤
        dotProduct u ((B.stepGenMat h δ + (B.stepGenMat h δ)ᵀ).mulVec u) ∧
      dotProduct u ((B.stepGenMat h δ + (B.stepGenMat h δ)ᵀ).mulVec u) ≤ 0 := by
  have hcoeff_nn : 0 ≤ h * (B.scale * B.γTilde) := by
    have := B.scale_pos; have := B.γTilde_pos; positivity
  have hquad : dotProduct u ((B.stepGenMat h δ + (B.stepGenMat h δ)ᵀ).mulVec u) =
      -(h * (B.scale * B.γTilde)) * ((u B.iMinus) ^ 2 + (u B.iPlus) ^ 2) := by
    rw [B.stepGenMat_add_transpose hA₀ hX h δ, Matrix.smul_mulVec, Matrix.add_mulVec,
      dotProduct_smul, dotProduct_add, dotProduct_coordProjMat_mulVec,
      dotProduct_coordProjMat_mulVec, smul_eq_mul]
  have hpair_le : (u B.iMinus) ^ 2 + (u B.iPlus) ^ 2 ≤ dotProduct u u := by
    rw [dotProduct_self_eq_sum_sq]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({B.iMinus, B.iPlus}))
      fun i _ _ ↦ sq_nonneg (u i)
    rwa [Finset.sum_pair B.iMinus_ne_iPlus] at hsum
  rw [hquad]
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (u B.iMinus), sq_nonneg (u B.iPlus)]⟩

/-- Deterministic $\ell^2$ contraction and coercivity for `exp (B.stepGenMat h δ)` when `h ≥ 0`. -/
theorem BoundaryLangevinDiffusion.dotProduct_exp_stepGenMat_bounds [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) (v : ι → ℝ) :
    Real.exp (-(h * (B.scale * B.γTilde))) * dotProduct v v ≤
        dotProduct ((exp (B.stepGenMat h δ)).mulVec v) ((exp (B.stepGenMat h δ)).mulVec v) ∧
      dotProduct ((exp (B.stepGenMat h δ)).mulVec v) ((exp (B.stepGenMat h δ)).mulVec v) ≤
        dotProduct v v :=
  dotProduct_exp_bounds_of_symm_part (c := h * (B.scale * B.γTilde))
    (fun u ↦ (B.dotProduct_symm_stepGenMat_bounds hA₀ hX hh δ u).1)
    (fun u ↦ (B.dotProduct_symm_stepGenMat_bounds hA₀ hX hh δ u).2) v

/-- Deterministic $\ell^2$ bounds for the inverse exponential step `exp (-B.stepGenMat h δ)`. -/
theorem BoundaryLangevinDiffusion.dotProduct_exp_neg_stepGenMat_bounds [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) (v : ι → ℝ) :
    dotProduct v v ≤
        dotProduct ((exp (-B.stepGenMat h δ)).mulVec v) ((exp (-B.stepGenMat h δ)).mulVec v) ∧
      dotProduct ((exp (-B.stepGenMat h δ)).mulVec v) ((exp (-B.stepGenMat h δ)).mulVec v) ≤
        Real.exp (h * (B.scale * B.γTilde)) * dotProduct v v := by
  set A := B.stepGenMat h δ
  set w : ι → ℝ := (exp (-A)).mulVec v
  have hw : (exp A).mulVec w = v := by
    simp only [w, Matrix.mulVec_mulVec]
    rw [← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right, add_neg_cancel, exp_zero,
      Matrix.one_mulVec]
  obtain ⟨hlo, hhi⟩ := B.dotProduct_exp_stepGenMat_bounds hA₀ hX hh δ w
  rw [hw] at hlo hhi
  refine ⟨hhi, ?_⟩
  calc dotProduct w w
      = Real.exp (h * (B.scale * B.γTilde)) *
          (Real.exp (-(h * (B.scale * B.γTilde))) * dotProduct w w) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (h * (B.scale * B.γTilde)) * dotProduct v v :=
        mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le

/-- Same $\ell^2$ contraction and coercivity for the transpose `(exp (B.stepGenMat h δ))ᵀ`. -/
theorem BoundaryLangevinDiffusion.dotProduct_exp_stepGenMat_transpose_bounds [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) (v : ι → ℝ) :
    Real.exp (-(h * (B.scale * B.γTilde))) * dotProduct v v ≤
        dotProduct ((exp (B.stepGenMat h δ))ᵀ.mulVec v) ((exp (B.stepGenMat h δ))ᵀ.mulVec v) ∧
      dotProduct ((exp (B.stepGenMat h δ))ᵀ.mulVec v) ((exp (B.stepGenMat h δ))ᵀ.mulVec v) ≤
        dotProduct v v := by
  rw [← Matrix.exp_transpose]
  have hsym : (B.stepGenMat h δ)ᵀ + ((B.stepGenMat h δ)ᵀ)ᵀ =
      B.stepGenMat h δ + (B.stepGenMat h δ)ᵀ := by rw [Matrix.transpose_transpose, add_comm]
  refine dotProduct_exp_bounds_of_symm_part (c := h * (B.scale * B.γTilde)) (fun u ↦ ?_)
    (fun u ↦ ?_) v
  · rw [hsym]; exact (B.dotProduct_symm_stepGenMat_bounds hA₀ hX hh δ u).1
  · rw [hsym]; exact (B.dotProduct_symm_stepGenMat_bounds hA₀ hX hh δ u).2

/-- Frobenius norm bound `frobNormSq (exp (B.stepGenMat h δ)) ≤ Fintype.card ι` for `h ≥ 0`. -/
lemma BoundaryLangevinDiffusion.frobNormSq_exp_stepGenMat_le [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) :
    frobNormSq (exp (B.stepGenMat h δ)) ≤ (Fintype.card ι : ℝ) := by
  simpa using frobNormSq_le_of_mulVec_le (C := 1) fun v ↦ by
    simpa using (B.dotProduct_exp_stepGenMat_bounds hA₀ hX hh δ v).2

/-- Frobenius norm bound for the inverse step `exp (-B.stepGenMat h δ)` when `h ≥ 0`. -/
lemma BoundaryLangevinDiffusion.frobNormSq_exp_neg_stepGenMat_le [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) :
    frobNormSq (exp (-B.stepGenMat h δ)) ≤
      (Fintype.card ι : ℝ) * Real.exp (h * (B.scale * B.γTilde)) :=
  frobNormSq_le_of_mulVec_le fun v ↦ (B.dotProduct_exp_neg_stepGenMat_bounds hA₀ hX hh δ v).2

/-- Partial Taylor polynomial $\sum_{m=0}^{k} \frac{1}{m!} A^m$ of `exp A`. -/
noncomputable def expTaylorPoly (A : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) • A ^ m

@[simp, grind =] lemma expTaylorPoly_def (A : Matrix ι ι ℝ) (k : ℕ) :
    expTaylorPoly A k = ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) • A ^ m := rfl

lemma expTaylorPoly_zero (A : Matrix ι ι ℝ) : expTaylorPoly A 0 = 1 := by
  simp [expTaylorPoly_def]

lemma expTaylorPoly_one (A : Matrix ι ι ℝ) : expTaylorPoly A 1 = 1 + A := by
  simp [expTaylorPoly_def, Finset.sum_range_succ]

lemma expTaylorPoly_two (A : Matrix ι ι ℝ) :
    expTaylorPoly A 2 = 1 + A + (2 : ℝ)⁻¹ • (A * A) := by
  simp [expTaylorPoly_def, Finset.sum_range_succ, pow_two]

lemma expTaylorPoly_three (A : Matrix ι ι ℝ) :
    expTaylorPoly A 3 = 1 + A + (2 : ℝ)⁻¹ • (A * A) + (6 : ℝ)⁻¹ • (A * A * A) := by
  simp [expTaylorPoly_def, Finset.sum_range_succ, pow_succ, Nat.factorial]

/-- Entrywise integral remainder formula for the matrix exponential Taylor expansion. -/
private lemma exp_sub_expTaylorPoly_entry (A : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    (exp A - expTaylorPoly A k) i j =
      ∫ s in (0 : ℝ)..1, ((1 - s) ^ k / (k.factorial : ℝ)) * (A ^ (k + 1) * exp (s • A)) i j := by
  let H : ℝ → ℝ := fun s ↦
    ∑ m ∈ Finset.range (k + 1), ((1 - s) ^ m / (m.factorial : ℝ)) * (A ^ m * exp (s • A)) i j
  have hH_deriv : ∀ s : ℝ,
      HasDerivAt H (((1 - s) ^ k / (k.factorial : ℝ)) * (A ^ (k + 1) * exp (s • A)) i j) s := by
    intro s
    have hpoly : ∀ m : ℕ,
        HasDerivAt (fun t : ℝ ↦ (1 - t) ^ m / (m.factorial : ℝ))
          (if m = 0 then 0 else -((1 - s) ^ (m - 1) / ((m - 1).factorial : ℝ))) s := by
      intro m
      cases m with
      | zero => simpa using hasDerivAt_const s (1 : ℝ)
      | succ n =>
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        have h2 := (h1.pow (n + 1)).div_const (((n + 1).factorial : ℝ))
        convert h2 using 1
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
    have hsum := HasDerivAt.fun_sum (u := Finset.range (k + 1)) fun m _ ↦
      (hpoly m).mul (hasDerivAt_pow_mul_exp_smul_entry A m s i j)
    convert hsum using 1
    let g : ℕ → ℝ := fun m ↦ ((1 - s) ^ m / (m.factorial : ℝ)) * (A ^ (m + 1) * exp (s • A)) i j
    have htel : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1),
        ((if m = 0 then 0 else -g (m - 1)) + g m) = g N := fun N ↦ by
      induction N with
      | zero => simp [g]
      | succ n ihn => rw [Finset.sum_range_succ, ihn]; simp
    have hsum_eq : ∑ m ∈ Finset.range (k + 1),
        ((if m = 0 then 0 else -g (m - 1)) + g m) =
      ∑ m ∈ Finset.range (k + 1),
        ((if m = 0 then 0 else -((1 - s) ^ (m - 1) / ((m - 1).factorial : ℝ))) *
            (A ^ m * exp (s • A)) i j +
          ((1 - s) ^ m / (m.factorial : ℝ)) * (A ^ (m + 1) * exp (s • A)) i j) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      cases m with
      | zero => simp [g]
      | succ n => simp [g]
    rw [← hsum_eq, htel k]
  have hcont : Continuous (fun s : ℝ ↦
      ((1 - s) ^ k / (k.factorial : ℝ)) * (A ^ (k + 1) * exp (s • A)) i j) :=
    (((continuous_const.sub continuous_id).pow k).div_const _).mul
      (continuous_pow_mul_exp_smul_entry A (k + 1) i j)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH_deriv s)
    (hcont.intervalIntegrable 0 1)
  have hH1 : H 1 = exp A i j := by
    simp only [H, sub_self, one_smul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; simp [zero_pow hm]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0
  have hH0 : H 0 = expTaylorPoly A k i j := by
    simp only [H, sub_zero, one_pow, one_div, zero_smul, exp_zero, mul_one, expTaylorPoly_def,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simpa [hH1, hH0] using hftc.symm

/-- Polynomial-only Frobenius Taylor remainder bound for `exp A - expTaylorPoly A k` given a uniform
Frobenius bound `M` along the segment `s ∈ [0, 1]`. -/
theorem frobNormSq_exp_sub_expTaylorPoly_le {A : Matrix ι ι ℝ} {M : ℝ} (k : ℕ)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, frobNormSq (exp (s • A)) ≤ M) :
    frobNormSq (exp A - expTaylorPoly A k) ≤
      (M / ((k.factorial : ℝ) ^ 2)) * (frobNormSq A) ^ (k + 1) := by
  have hpow : ∀ n : ℕ, frobNormSq (A ^ (n + 1)) ≤ (frobNormSq A) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact (frobNormSq_mul_le (A ^ (m + 1)) A).trans
        (mul_le_mul_of_nonneg_right ih (frobNormSq_nonneg A))
  have hbound : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      frobNormSq (((1 - s) ^ k / (k.factorial : ℝ)) • (A ^ (k + 1) * exp (s • A))) ≤
        (M / ((k.factorial : ℝ) ^ 2)) * (frobNormSq A) ^ (k + 1) := fun s hs ↦ by
    rw [frobNormSq_smul, div_pow]
    have h1s : (1 - s) ^ k ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
    have h1s_nn : 0 ≤ (1 - s) ^ k := pow_nonneg (by linarith [hs.2]) k
    have hcoeff : ((1 - s) ^ k) ^ 2 / (k.factorial : ℝ) ^ 2 ≤ 1 / (k.factorial : ℝ) ^ 2 := by
      gcongr; nlinarith
    have hmat : frobNormSq (A ^ (k + 1) * exp (s • A)) ≤ (frobNormSq A) ^ (k + 1) * M :=
      (frobNormSq_mul_le _ _).trans (mul_le_mul (hpow k) (hM s hs) (frobNormSq_nonneg _)
        (pow_nonneg (frobNormSq_nonneg A) _))
    calc ((1 - s) ^ k) ^ 2 / (k.factorial : ℝ) ^ 2 * frobNormSq (A ^ (k + 1) * exp (s • A))
        ≤ (1 / (k.factorial : ℝ) ^ 2) * ((frobNormSq A) ^ (k + 1) * M) :=
          mul_le_mul hcoeff hmat (frobNormSq_nonneg _) (by positivity)
      _ = (M / ((k.factorial : ℝ) ^ 2)) * (frobNormSq A) ^ (k + 1) := by ring
  have hcs_int : ∀ (f : ℝ → ℝ), Continuous f →
      (∫ s in (0 : ℝ)..1, f s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (f s) ^ 2 := fun f hf ↦ by
    have hsub : 0 ≤ ∫ s in (0 : ℝ)..1, (f s - ∫ t in (0 : ℝ)..1, f t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hexp : ∫ s in (0 : ℝ)..1, (f s - ∫ t in (0 : ℝ)..1, f t) ^ 2 =
        (∫ s in (0 : ℝ)..1, (f s) ^ 2) - (∫ t in (0 : ℝ)..1, f t) ^ 2 := by
      set c := ∫ t in (0 : ℝ)..1, f t
      have hsq : (fun s : ℝ ↦ (f s - c) ^ 2) = fun s ↦ ((f s) ^ 2 - (2 * c) * f s) + c ^ 2 :=
        funext fun s ↦ by ring
      have h1 : IntervalIntegrable (fun s : ℝ ↦ (f s) ^ 2) MeasureTheory.volume 0 1 :=
        (hf.pow 2).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun s : ℝ ↦ (2 * c) * f s) MeasureTheory.volume 0 1 :=
        (continuous_const.mul hf).intervalIntegrable 0 1
      have h3 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) MeasureTheory.volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      rw [hsq, intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [sub_zero, one_smul, c]; ring
    linarith
  have hcont_entry : ∀ i j : ι, Continuous (fun s : ℝ ↦
      ((1 - s) ^ k / (k.factorial : ℝ)) * (A ^ (k + 1) * exp (s • A)) i j) := fun i j ↦
    (((continuous_const.sub continuous_id).pow k).div_const _).mul
      (continuous_pow_mul_exp_smul_entry A (k + 1) i j)
  rw [frobNormSq_apply]
  calc ∑ i : ι, ∑ j : ι, ((exp A - expTaylorPoly A k) i j) ^ 2
      ≤ ∑ i : ι, ∑ j : ι,
          ∫ s in (0 : ℝ)..1,
            (((1 - s) ^ k / (k.factorial : ℝ)) * (A ^ (k + 1) * exp (s • A)) i j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [exp_sub_expTaylorPoly_entry A k i j]
        exact hcs_int _ (hcont_entry i j)
    _ = ∫ s in (0 : ℝ)..1,
          frobNormSq (((1 - s) ^ k / (k.factorial : ℝ)) • (A ^ (k + 1) * exp (s • A))) := by
        have hinner : ∀ i : ι,
            ∑ j : ι, ∫ s in (0 : ℝ)..1,
              (((1 - s) ^ k / (k.factorial : ℝ)) * (A ^ (k + 1) * exp (s • A)) i j) ^ 2 =
            ∫ s in (0 : ℝ)..1,
              ∑ j : ι, (((1 - s) ^ k / (k.factorial : ℝ)) * (A ^ (k + 1) * exp (s • A)) i j) ^ 2 :=
          fun i ↦ (intervalIntegral.integral_finsetSum fun j _ ↦
            ((hcont_entry i j).pow 2).intervalIntegrable 0 1).symm
        simp_rw [hinner]
        have hcont_row : ∀ i : ι, Continuous (fun s : ℝ ↦
            ∑ j : ι, (((1 - s) ^ k / (k.factorial : ℝ)) * (A ^ (k + 1) * exp (s • A)) i j) ^ 2) :=
          fun i ↦ by fun_prop
        rw [← intervalIntegral.integral_finsetSum fun i _ ↦ (hcont_row i).intervalIntegrable 0 1]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [frobNormSq_apply]
    _ ≤ ∫ _s in (0 : ℝ)..1, (M / ((k.factorial : ℝ) ^ 2)) * (frobNormSq A) ^ (k + 1) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_
          (continuous_const.intervalIntegrable 0 1) fun s hs ↦ hbound s hs
        have hcont_frob : Continuous (fun s : ℝ ↦
            frobNormSq (((1 - s) ^ k / (k.factorial : ℝ)) • (A ^ (k + 1) * exp (s • A)))) := by
          have : (fun s : ℝ ↦ frobNormSq
              (((1 - s) ^ k / (k.factorial : ℝ)) • (A ^ (k + 1) * exp (s • A)))) =
              fun s ↦ ∑ i : ι, ∑ j : ι,
                (((1 - s) ^ k / (k.factorial : ℝ)) * (A ^ (k + 1) * exp (s • A)) i j) ^ 2 :=
            funext fun s ↦ by simp [frobNormSq_apply]
          rw [this]
          fun_prop
        exact hcont_frob.intervalIntegrable 0 1
    _ = (M / ((k.factorial : ℝ) ^ 2)) * (frobNormSq A) ^ (k + 1) := by simp

/-- Polynomial-only Frobenius Taylor remainder bound for `exp (B.stepGenMat h δ)` when `h ≥ 0`. -/
theorem BoundaryLangevinDiffusion.frobNormSq_exp_stepGenMat_sub_taylor_le [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) (k : ℕ) :
    frobNormSq (exp (B.stepGenMat h δ) - expTaylorPoly (B.stepGenMat h δ) k) ≤
      ((Fintype.card ι : ℝ) / ((k.factorial : ℝ) ^ 2)) *
        (frobNormSq (B.stepGenMat h δ)) ^ (k + 1) :=
  frobNormSq_exp_sub_expTaylorPoly_le k fun s hs ↦ by
    have hsmul : s • B.stepGenMat h δ = B.stepGenMat (s * h) (fun j ↦ s * δ j) := by
      rw [BoundaryLangevinDiffusion.stepGenMat_def, BoundaryLangevinDiffusion.stepGenMat_def,
        smul_add, Finset.smul_sum]
      simp_rw [smul_smul]
    rw [hsmul]
    exact B.frobNormSq_exp_stepGenMat_le hA₀ hX (mul_nonneg hs.1 hh) _

/-- Polynomial-only Frobenius Taylor remainder bound for `exp (-B.stepGenMat h δ)` when `h ≥ 0`. -/
theorem BoundaryLangevinDiffusion.frobNormSq_exp_neg_stepGenMat_sub_taylor_le [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) (k : ℕ) :
    frobNormSq (exp (-B.stepGenMat h δ) - expTaylorPoly (-B.stepGenMat h δ) k) ≤
      (((Fintype.card ι : ℝ) * Real.exp (h * (B.scale * B.γTilde))) / ((k.factorial : ℝ) ^ 2)) *
        (frobNormSq (B.stepGenMat h δ)) ^ (k + 1) := by
  have h1 := frobNormSq_exp_sub_expTaylorPoly_le (A := -B.stepGenMat h δ)
    (M := (Fintype.card ι : ℝ) * Real.exp (h * (B.scale * B.γTilde))) k fun s hs ↦ by
    have hsmul : s • (-B.stepGenMat h δ) = -B.stepGenMat (s * h) (fun j ↦ s * δ j) := by
      rw [smul_neg, BoundaryLangevinDiffusion.stepGenMat_def,
        BoundaryLangevinDiffusion.stepGenMat_def, smul_add, Finset.smul_sum]
      simp_rw [smul_smul]
    rw [hsmul]
    refine (B.frobNormSq_exp_neg_stepGenMat_le hA₀ hX (mul_nonneg hs.1 hh) _).trans ?_
    have hcoeff : 0 ≤ B.scale * B.γTilde := (mul_pos B.scale_pos B.γTilde_pos).le
    gcongr
    nlinarith [hs.2]
  simpa only [frobNormSq_neg] using h1

end MatrixExponentialBounds

end ProbabilityTheory
