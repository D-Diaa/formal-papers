module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Foundational Orthonormal Frame and Hasimoto Evolution Carriers

Canonical Euclidean and complexified 3-vector frame algebra, special-orthogonal equivariance of
cross products and right-handed oriented frames, the spacetime Hasimoto frame system, the
Schrödinger map onto $\mathbb{S}^2$, the Da Rios binormal curvature flow, and the $t = 0$ singular
trace differential system.

## Main declarations

- **Euclidean & complexified 3D vector and frame algebra**:
  `VortexFilament.reVec`, `VortexFilament.imVec`, `VortexFilament.conjVec`,
  `VortexFilament.ofRealVec`, `VortexFilament.mulVecComplex`,
  `VortexFilament.norm_sq_toLp_real`, `VortexFilament.norm_toLp_real`,
  `VortexFilament.norm_sq_toLp_complex`, `VortexFilament.norm_toLp_complex`,
  `VortexFilament.dotProduct_mulVec_of_mem_orthogonalGroup`,
  `VortexFilament.norm_toLp_mulVec_of_mem_orthogonalGroup`,
  `VortexFilament.cross_mulVec_of_mem_specialOrthogonalGroup`,
  `VortexFilament.IsComplexOrthonormalPair`, `VortexFilament.IsOrthonormalFrame`,
  `VortexFilament.IsOrientedOrthonormalFrame`, `VortexFilament.modulationPhase`,
  `VortexFilament.modulatedNormal`.
- **Hasimoto frame system, Schrödinger map, binormal flow, and trace ODE**:
  `VortexFilament.hasDerivAt_dotProduct`, `VortexFilament.hasDerivAt_crossProduct`,
  `VortexFilament.hasDerivAt_normSq`, `VortexFilament.tangentSpaceRHS`,
  `VortexFilament.normalSpaceRHS`, `VortexFilament.tangentTimeRHS`,
  `VortexFilament.normalTimeRHS`, `VortexFilament.SatisfiesHasimotoSpaceSystem`,
  `VortexFilament.SatisfiesHasimotoTimeSystem`, `VortexFilament.SatisfiesHasimotoFrameSystem`,
  `VortexFilament.SatisfiesSchrodingerMap`, `VortexFilament.SatisfiesBinormalFlow`,
  `VortexFilament.IsArclengthParametrized`, `VortexFilament.traceCurvatureCoeff`,
  `VortexFilament.traceTangentRHS`, `VortexFilament.traceNormalRHS`,
  `VortexFilament.SatisfiesTraceSystem`.
-/

@[expose] public section

namespace VortexFilament

/-! ### 1. Complexified Euclidean Vector Algebra and Orthonormal Frames -/

section ComplexVectorAlgebra

open Complex Matrix

variable {ι : Type*}

/-- Componentwise real part of a complex vector `N : ι → ℂ`. -/
def reVec (N : ι → ℂ) : ι → ℝ := fun i ↦ (N i).re

/-- Componentwise imaginary part of a complex vector `N : ι → ℂ`. -/
def imVec (N : ι → ℂ) : ι → ℝ := fun i ↦ (N i).im

/-- Componentwise complex conjugate of a complex vector `N : ι → ℂ`. -/
def conjVec (N : ι → ℂ) : ι → ℂ := fun i ↦ starRingEnd ℂ (N i)

/-- Componentwise embedding of a real vector `v : ι → ℝ` into `ι → ℂ`. -/
def ofRealVec (v : ι → ℝ) : ι → ℂ := fun i ↦ (v i : ℂ)

/-- Action of a real matrix `R : Matrix ι ι ℝ` on a complex vector `N : ι → ℂ` via
`R.map Complex.ofReal`. -/
def mulVecComplex [Fintype ι] (R : Matrix ι ι ℝ) (N : ι → ℂ) : ι → ℂ :=
  (R.map Complex.ofReal).mulVec N

@[simp] lemma reVec_apply (N : ι → ℂ) (i : ι) : reVec N i = (N i).re := rfl

@[simp] lemma imVec_apply (N : ι → ℂ) (i : ι) : imVec N i = (N i).im := rfl

@[simp] lemma conjVec_apply (N : ι → ℂ) (i : ι) : conjVec N i = starRingEnd ℂ (N i) := rfl

@[simp] lemma ofRealVec_apply (v : ι → ℝ) (i : ι) : ofRealVec v i = (v i : ℂ) := rfl

@[simp] lemma mulVecComplex_apply [Fintype ι] (R : Matrix ι ι ℝ) (N : ι → ℂ) (i : ι) :
    mulVecComplex R N i = ∑ j, (R i j : ℂ) * N j := rfl

@[simp] lemma reVec_zero : reVec (0 : ι → ℂ) = 0 := by ext i; simp

@[simp] lemma imVec_zero : imVec (0 : ι → ℂ) = 0 := by ext i; simp

@[simp] lemma conjVec_zero : conjVec (0 : ι → ℂ) = 0 := by ext i; simp

@[simp] lemma ofRealVec_zero : ofRealVec (0 : ι → ℝ) = 0 := by ext i; simp

@[simp] lemma reVec_add (M N : ι → ℂ) : reVec (M + N) = reVec M + reVec N := by ext i; simp

@[simp] lemma imVec_add (M N : ι → ℂ) : imVec (M + N) = imVec M + imVec N := by ext i; simp

@[simp] lemma conjVec_add (M N : ι → ℂ) : conjVec (M + N) = conjVec M + conjVec N := by ext i; simp

@[simp] lemma ofRealVec_add (u v : ι → ℝ) : ofRealVec (u + v) = ofRealVec u + ofRealVec v := by
  ext i; simp

@[simp] lemma reVec_sub (M N : ι → ℂ) : reVec (M - N) = reVec M - reVec N := by ext i; simp

@[simp] lemma imVec_sub (M N : ι → ℂ) : imVec (M - N) = imVec M - imVec N := by ext i; simp

@[simp] lemma conjVec_sub (M N : ι → ℂ) : conjVec (M - N) = conjVec M - conjVec N := by ext i; simp

@[simp] lemma ofRealVec_sub (u v : ι → ℝ) : ofRealVec (u - v) = ofRealVec u - ofRealVec v := by
  ext i; simp

@[simp] lemma reVec_neg (N : ι → ℂ) : reVec (-N) = -reVec N := by ext i; simp

@[simp] lemma imVec_neg (N : ι → ℂ) : imVec (-N) = -imVec N := by ext i; simp

@[simp] lemma conjVec_neg (N : ι → ℂ) : conjVec (-N) = -conjVec N := by ext i; simp

@[simp] lemma ofRealVec_neg (v : ι → ℝ) : ofRealVec (-v) = -ofRealVec v := by ext i; simp

@[simp] lemma reVec_real_smul (r : ℝ) (N : ι → ℂ) : reVec (r • N) = r • reVec N := by ext i; simp

@[simp] lemma imVec_real_smul (r : ℝ) (N : ι → ℂ) : imVec (r • N) = r • imVec N := by ext i; simp

@[simp] lemma conjVec_real_smul (r : ℝ) (N : ι → ℂ) : conjVec (r • N) = r • conjVec N := by
  ext i; simp [Complex.real_smul]

@[simp] lemma ofRealVec_smul (r : ℝ) (v : ι → ℝ) : ofRealVec (r • v) = r • ofRealVec v := by
  ext i; simp [Complex.real_smul]

@[simp] lemma reVec_smul (c : ℂ) (N : ι → ℂ) : reVec (c • N) = c.re • reVec N - c.im • imVec N := by
  ext i; simp [Complex.mul_re]

@[simp] lemma imVec_smul (c : ℂ) (N : ι → ℂ) : imVec (c • N) = c.re • imVec N + c.im • reVec N := by
  ext i; simp [Complex.mul_im]

@[simp] lemma conjVec_smul (c : ℂ) (N : ι → ℂ) :
    conjVec (c • N) = starRingEnd ℂ c • conjVec N := by ext i; simp

@[simp] lemma reVec_conjVec (N : ι → ℂ) : reVec (conjVec N) = reVec N := by ext i; simp

@[simp] lemma imVec_conjVec (N : ι → ℂ) : imVec (conjVec N) = -imVec N := by ext i; simp

@[simp] lemma conjVec_conjVec (N : ι → ℂ) : conjVec (conjVec N) = N := by ext i; simp

@[simp] lemma reVec_ofRealVec (v : ι → ℝ) : reVec (ofRealVec v) = v := by ext i; simp

@[simp] lemma imVec_ofRealVec (v : ι → ℝ) : imVec (ofRealVec v) = 0 := by ext i; simp

@[simp] lemma conjVec_ofRealVec (v : ι → ℝ) : conjVec (ofRealVec v) = ofRealVec v := by ext i; simp

@[simp] lemma ofRealVec_reVec_add_I_smul_imVec (N : ι → ℂ) :
    ofRealVec (reVec N) + I • ofRealVec (imVec N) = N := by
  ext i; simp [mul_comm I, Complex.re_add_im]

/-- Real part of a complex vector rotated by `exp (I * θ)`. -/
lemma reVec_cexp_I_mul_smul (θ : ℝ) (N : ι → ℂ) :
    reVec (Complex.exp (I * θ) • N) = Real.cos θ • reVec N - Real.sin θ • imVec N := by
  simp [Complex.exp_re, Complex.exp_im]

/-- Imaginary part of a complex vector rotated by `exp (I * θ)`. -/
lemma imVec_cexp_I_mul_smul (θ : ℝ) (N : ι → ℂ) :
    imVec (Complex.exp (I * θ) • N) = Real.cos θ • imVec N + Real.sin θ • reVec N := by
  simp [Complex.exp_re, Complex.exp_im]

/-- Real part of a complex vector rotated by `exp (-I * θ)`. -/
lemma reVec_cexp_neg_I_mul_smul (θ : ℝ) (N : ι → ℂ) :
    reVec (Complex.exp (-I * θ) • N) = Real.cos θ • reVec N + Real.sin θ • imVec N := by
  simp [Complex.exp_re, Complex.exp_im]

/-- Imaginary part of a complex vector rotated by `exp (-I * θ)`. -/
lemma imVec_cexp_neg_I_mul_smul (θ : ℝ) (N : ι → ℂ) :
    imVec (Complex.exp (-I * θ) • N) = Real.cos θ • imVec N - Real.sin θ • reVec N := by
  simp [Complex.exp_re, Complex.exp_im, sub_eq_add_neg]

private lemma cexp_neg_phase_inv (θ : ℝ) (N : ι → ℂ) :
    Complex.exp (I * (-θ : ℝ)) • (Complex.exp (I * θ) • N) = N := by
  rw [smul_smul, ← Complex.exp_add, show I * ((-θ : ℝ) : ℂ) + I * (θ : ℂ) = 0 by push_cast; ring,
    Complex.exp_zero, one_smul]

section FintypeAlgebra

variable [Fintype ι]

@[simp] lemma reVec_mulVecComplex (R : Matrix ι ι ℝ) (N : ι → ℂ) :
    reVec (mulVecComplex R N) = R.mulVec (reVec N) := by ext i; simp [Matrix.mulVec, dotProduct]

@[simp] lemma imVec_mulVecComplex (R : Matrix ι ι ℝ) (N : ι → ℂ) :
    imVec (mulVecComplex R N) = R.mulVec (imVec N) := by ext i; simp [Matrix.mulVec, dotProduct]

@[simp] lemma mulVecComplex_one [DecidableEq ι] (N : ι → ℂ) :
    mulVecComplex (1 : Matrix ι ι ℝ) N = N := by
  rw [mulVecComplex, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one,
    Matrix.one_mulVec]

@[simp] lemma mulVecComplex_add (R : Matrix ι ι ℝ) (M N : ι → ℂ) :
    mulVecComplex R (M + N) = mulVecComplex R M + mulVecComplex R N := Matrix.mulVec_add _ M N

@[simp] lemma mulVecComplex_sub (R : Matrix ι ι ℝ) (M N : ι → ℂ) :
    mulVecComplex R (M - N) = mulVecComplex R M - mulVecComplex R N := Matrix.mulVec_sub _ M N

@[simp] lemma mulVecComplex_neg (R : Matrix ι ι ℝ) (N : ι → ℂ) :
    mulVecComplex R (-N) = -mulVecComplex R N := by
  ext i; simp [mulVecComplex, Matrix.mulVec, dotProduct]

@[simp] lemma mulVecComplex_smul (R : Matrix ι ι ℝ) (c : ℂ) (N : ι → ℂ) :
    mulVecComplex R (c • N) = c • mulVecComplex R N := Matrix.mulVec_smul _ c N

/-- The squared Euclidean $L^2$ norm of `v : ι → ℝ` equals `v ⬝ᵥ v`. -/
lemma norm_sq_toLp_real (v : ι → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]

/-- The Euclidean $L^2$ norm of `v : ι → ℝ` equals `Real.sqrt (v ⬝ᵥ v)`. -/
lemma norm_toLp_real (v : ι → ℝ) : ‖WithLp.toLp 2 v‖ = Real.sqrt (v ⬝ᵥ v) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_real]

/-- The squared Euclidean $L^2$ norm of `N : ι → ℂ` equals `∑ i, Complex.normSq (N i)`. -/
lemma norm_sq_toLp_complex (N : ι → ℂ) :
    ‖WithLp.toLp 2 N‖ ^ 2 = ∑ i, Complex.normSq (N i) := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Complex.normSq_eq_norm_sq]

/-- The squared Euclidean $L^2$ norm of `N : ι → ℂ` equals
`reVec N ⬝ᵥ reVec N + imVec N ⬝ᵥ imVec N`. -/
lemma norm_sq_toLp_complex_eq_dotProduct (N : ι → ℂ) :
    ‖WithLp.toLp 2 N‖ ^ 2 = reVec N ⬝ᵥ reVec N + imVec N ⬝ᵥ imVec N := by
  rw [norm_sq_toLp_complex]
  simp only [Complex.normSq_apply, dotProduct, reVec_apply, imVec_apply, Finset.sum_add_distrib]

/-- The Euclidean $L^2$ norm of `N : ι → ℂ` equals `Real.sqrt (∑ i, Complex.normSq (N i))`. -/
lemma norm_toLp_complex (N : ι → ℂ) :
    ‖WithLp.toLp 2 N‖ = Real.sqrt (∑ i, Complex.normSq (N i)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_complex]

/-- Embedding a real vector into `ι → ℂ` preserves its Euclidean $L^2$ norm. -/
lemma norm_toLp_ofRealVec (v : ι → ℝ) : ‖WithLp.toLp 2 (ofRealVec v)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 v)),
    norm_sq_toLp_complex_eq_dotProduct, norm_sq_toLp_real]
  simp

/-- Orthogonal matrices `R ∈ Matrix.orthogonalGroup ι ℝ` preserve the real dot product. -/
lemma dotProduct_mulVec_of_mem_orthogonalGroup [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (u v : ι → ℝ) :
    R.mulVec u ⬝ᵥ R.mulVec v = u ⬝ᵥ v := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hR
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hRtR, one_mulVec]

/-- Orthogonal matrices `R ∈ Matrix.orthogonalGroup ι ℝ` preserve the Euclidean $L^2$ norm on
`ι → ℝ`. -/
lemma norm_toLp_mulVec_of_mem_orthogonalGroup [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (v : ι → ℝ) :
    ‖WithLp.toLp 2 (R.mulVec v)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [norm_toLp_real, norm_toLp_real, dotProduct_mulVec_of_mem_orthogonalGroup hR]

/-- Orthogonal matrices `R ∈ Matrix.orthogonalGroup ι ℝ` preserve the Euclidean $L^2$ norm on
`ι → ℂ` under `mulVecComplex`. -/
lemma norm_toLp_mulVecComplex_of_mem_orthogonalGroup [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (N : ι → ℂ) :
    ‖WithLp.toLp 2 (mulVecComplex R N)‖ = ‖WithLp.toLp 2 N‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 N)),
    norm_sq_toLp_complex_eq_dotProduct, norm_sq_toLp_complex_eq_dotProduct, reVec_mulVecComplex,
    imVec_mulVecComplex, dotProduct_mulVec_of_mem_orthogonalGroup hR,
    dotProduct_mulVec_of_mem_orthogonalGroup hR]

end FintypeAlgebra

end ComplexVectorAlgebra

section OrthonormalFrames

open Complex Filter Matrix Topology

/-- Every special orthogonal matrix `R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ` is equivariant
with respect to the 3D cross product: `(R.mulVec u) ⨯₃ (R.mulVec v) = R.mulVec (u ⨯₃ v)`. -/
theorem cross_mulVec_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    R.mulVec u ⨯₃ R.mulVec v = R.mulVec (u ⨯₃ v) := by
  have htriple : ∀ w : Fin 3 → ℝ,
      (R.mulVec u ⨯₃ R.mulVec v) ⬝ᵥ R.mulVec w = R.det * ((u ⨯₃ v) ⬝ᵥ w) := fun w ↦ by
    simp only [Matrix.mulVec, dotProduct, cross_apply, Matrix.det_fin_three,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hdet : R.det = 1 := hR.2
  set d : Fin 3 → ℝ := R.mulVec u ⨯₃ R.mulVec v - R.mulVec (u ⨯₃ v)
  have hRRt : R * Rᵀ = 1 := hR.1.2
  have hd_mul : R.mulVec (Rᵀ.mulVec d) = d := by rw [Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]
  have hd_dot : d ⬝ᵥ d = 0 := by
    calc d ⬝ᵥ d = (R.mulVec u ⨯₃ R.mulVec v) ⬝ᵥ R.mulVec (Rᵀ.mulVec d) -
          R.mulVec (u ⨯₃ v) ⬝ᵥ R.mulVec (Rᵀ.mulVec d) := by
            rw [← sub_dotProduct, hd_mul]
      _ = 0 := by
        rw [htriple, hdet, one_mul, dotProduct_mulVec_of_mem_orthogonalGroup hR.1, sub_self]
  have hnorm : ‖WithLp.toLp 2 d‖ = 0 := by rw [norm_toLp_real, hd_dot, Real.sqrt_zero]
  exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm))

/-- A complex vector `N : Fin 3 → ℂ` is a complex orthonormal pair if `reVec N` and `imVec N` are
orthogonal unit vectors in $\mathbb{R}^3$. -/
def IsComplexOrthonormalPair (N : Fin 3 → ℂ) : Prop :=
  reVec N ⬝ᵥ reVec N = 1 ∧ imVec N ⬝ᵥ imVec N = 1 ∧ reVec N ⬝ᵥ imVec N = 0

@[simp] lemma isComplexOrthonormalPair_iff {N : Fin 3 → ℂ} :
    IsComplexOrthonormalPair N ↔
      reVec N ⬝ᵥ reVec N = 1 ∧ imVec N ⬝ᵥ imVec N = 1 ∧ reVec N ⬝ᵥ imVec N = 0 := Iff.rfl

namespace IsComplexOrthonormalPair
variable {N : Fin 3 → ℂ}

/-- Real part `reVec N` has unit Euclidean dot product. -/
lemma re_dotProduct_re (hN : IsComplexOrthonormalPair N) : reVec N ⬝ᵥ reVec N = 1 := hN.1

/-- Imaginary part `imVec N` has unit Euclidean dot product. -/
lemma im_dotProduct_im (hN : IsComplexOrthonormalPair N) : imVec N ⬝ᵥ imVec N = 1 := hN.2.1

/-- Real and imaginary parts of `N` are orthogonal. -/
lemma re_dotProduct_im (hN : IsComplexOrthonormalPair N) : reVec N ⬝ᵥ imVec N = 0 := hN.2.2

/-- Imaginary and real parts of `N` are orthogonal. -/
lemma im_dotProduct_re (hN : IsComplexOrthonormalPair N) : imVec N ⬝ᵥ reVec N = 0 := by
  rw [dotProduct_comm, hN.re_dotProduct_im]

/-- Euclidean $L^2$ norm of `reVec N` equals `1`. -/
lemma norm_toLp_reVec (hN : IsComplexOrthonormalPair N) : ‖WithLp.toLp 2 (reVec N)‖ = 1 := by
  rw [norm_toLp_real, hN.re_dotProduct_re, Real.sqrt_one]

/-- Euclidean $L^2$ norm of `imVec N` equals `1`. -/
lemma norm_toLp_imVec (hN : IsComplexOrthonormalPair N) : ‖WithLp.toLp 2 (imVec N)‖ = 1 := by
  rw [norm_toLp_real, hN.im_dotProduct_im, Real.sqrt_one]

/-- Squared Euclidean $L^2$ norm of `N` equals `2`. -/
lemma norm_sq_toLp (hN : IsComplexOrthonormalPair N) : ‖WithLp.toLp 2 N‖ ^ 2 = 2 := by
  rw [norm_sq_toLp_complex_eq_dotProduct, hN.re_dotProduct_re, hN.im_dotProduct_im]; norm_num

/-- Euclidean $L^2$ norm of `N` equals `Real.sqrt 2`. -/
lemma norm_toLp (hN : IsComplexOrthonormalPair N) : ‖WithLp.toLp 2 N‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), hN.norm_sq_toLp]

/-- Complex conjugation preserves `IsComplexOrthonormalPair`. -/
lemma conjVec (hN : IsComplexOrthonormalPair N) :
    IsComplexOrthonormalPair (VortexFilament.conjVec N) :=
  ⟨by simpa using hN.re_dotProduct_re, by simpa using hN.im_dotProduct_im,
    by simpa using hN.re_dotProduct_im⟩
end IsComplexOrthonormalPair

/-- Complex conjugation preserves `IsComplexOrthonormalPair` as an equivalence. -/
lemma isComplexOrthonormalPair_conjVec_iff {N : Fin 3 → ℂ} :
    IsComplexOrthonormalPair (conjVec N) ↔ IsComplexOrthonormalPair N :=
  ⟨fun h ↦ by simpa using h.conjVec, fun h ↦ h.conjVec⟩

/-- Standard complex orthonormal pair `![0, 1, I]` in `ℂ³`. -/
def stdComplexOrthonormalPair : Fin 3 → ℂ := ![0, 1, I]

/-- `stdComplexOrthonormalPair` satisfies `IsComplexOrthonormalPair`. -/
lemma isComplexOrthonormalPair_stdComplexOrthonormalPair :
    IsComplexOrthonormalPair stdComplexOrthonormalPair := by
  rw [isComplexOrthonormalPair_iff]
  simp [stdComplexOrthonormalPair, vec3_dotProduct, reVec, imVec]

/-- A pair `(T, N)` forms an orthonormal frame of $\mathbb{R}^3$ if `(T, reVec N, imVec N)` is an
orthonormal triple in $\mathbb{R}^3$. -/
def IsOrthonormalFrame (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) : Prop :=
  T ⬝ᵥ T = 1 ∧ reVec N ⬝ᵥ reVec N = 1 ∧ imVec N ⬝ᵥ imVec N = 1 ∧
    T ⬝ᵥ reVec N = 0 ∧ T ⬝ᵥ imVec N = 0 ∧ reVec N ⬝ᵥ imVec N = 0

@[simp] lemma isOrthonormalFrame_iff {T : Fin 3 → ℝ} {N : Fin 3 → ℂ} :
    IsOrthonormalFrame T N ↔
      T ⬝ᵥ T = 1 ∧ reVec N ⬝ᵥ reVec N = 1 ∧ imVec N ⬝ᵥ imVec N = 1 ∧
        T ⬝ᵥ reVec N = 0 ∧ T ⬝ᵥ imVec N = 0 ∧ reVec N ⬝ᵥ imVec N = 0 := Iff.rfl

/-- `IsOrthonormalFrame T N` holds iff `T` is a unit vector orthogonal to `reVec N` and `imVec N`,
and `N` satisfies `IsComplexOrthonormalPair`. -/
lemma isOrthonormalFrame_iff_isComplexOrthonormalPair {T : Fin 3 → ℝ} {N : Fin 3 → ℂ} :
    IsOrthonormalFrame T N ↔
      T ⬝ᵥ T = 1 ∧ IsComplexOrthonormalPair N ∧ T ⬝ᵥ reVec N = 0 ∧ T ⬝ᵥ imVec N = 0 := by
  simp only [IsOrthonormalFrame, IsComplexOrthonormalPair]; tauto

namespace IsOrthonormalFrame
variable {T : Fin 3 → ℝ} {N : Fin 3 → ℂ}

/-- Unit dot product `T ⬝ᵥ T = 1` of the tangent vector. -/
lemma dotProduct_self (h : IsOrthonormalFrame T N) : T ⬝ᵥ T = 1 := h.1

/-- Underlying `IsComplexOrthonormalPair N` of an orthonormal frame. -/
lemma isComplexOrthonormalPair (h : IsOrthonormalFrame T N) : IsComplexOrthonormalPair N :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩

/-- Unit dot product `reVec N ⬝ᵥ reVec N = 1`. -/
lemma re_dotProduct_re (h : IsOrthonormalFrame T N) : reVec N ⬝ᵥ reVec N = 1 := h.2.1

/-- Unit dot product `imVec N ⬝ᵥ imVec N = 1`. -/
lemma im_dotProduct_im (h : IsOrthonormalFrame T N) : imVec N ⬝ᵥ imVec N = 1 := h.2.2.1

/-- Orthogonality `T ⬝ᵥ reVec N = 0`. -/
lemma dotProduct_reVec (h : IsOrthonormalFrame T N) : T ⬝ᵥ reVec N = 0 := h.2.2.2.1

/-- Orthogonality `T ⬝ᵥ imVec N = 0`. -/
lemma dotProduct_imVec (h : IsOrthonormalFrame T N) : T ⬝ᵥ imVec N = 0 := h.2.2.2.2.1

/-- Orthogonality `reVec N ⬝ᵥ imVec N = 0`. -/
lemma re_dotProduct_im (h : IsOrthonormalFrame T N) : reVec N ⬝ᵥ imVec N = 0 := h.2.2.2.2.2

/-- Unit Euclidean $L^2$ norm of `T`. -/
lemma norm_toLp_tangent (h : IsOrthonormalFrame T N) : ‖WithLp.toLp 2 T‖ = 1 := by
  rw [norm_toLp_real, h.dotProduct_self, Real.sqrt_one]

/-- Orthogonal matrices preserve `IsOrthonormalFrame`. -/
lemma mulVec_of_mem_orthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (h : IsOrthonormalFrame T N) :
    IsOrthonormalFrame (R.mulVec T) (mulVecComplex R N) := by
  simp only [isOrthonormalFrame_iff, reVec_mulVecComplex, imVec_mulVecComplex,
    dotProduct_mulVec_of_mem_orthogonalGroup hR]
  exact h
end IsOrthonormalFrame

/-- A pair `(T, N)` is a right-handed oriented orthonormal frame of $\mathbb{R}^3$ if it is an
orthonormal frame with `T ⨯₃ reVec N = imVec N` and `T ⨯₃ imVec N = -reVec N`. -/
def IsOrientedOrthonormalFrame (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) : Prop :=
  IsOrthonormalFrame T N ∧ T ⨯₃ reVec N = imVec N ∧ T ⨯₃ imVec N = -reVec N

@[simp] lemma isOrientedOrthonormalFrame_iff {T : Fin 3 → ℝ} {N : Fin 3 → ℂ} :
    IsOrientedOrthonormalFrame T N ↔
      IsOrthonormalFrame T N ∧ T ⨯₃ reVec N = imVec N ∧ T ⨯₃ imVec N = -reVec N := Iff.rfl

namespace IsOrientedOrthonormalFrame
variable {T : Fin 3 → ℝ} {N : Fin 3 → ℂ}

/-- Underlying `IsOrthonormalFrame T N`. -/
lemma isOrthonormalFrame (h : IsOrientedOrthonormalFrame T N) : IsOrthonormalFrame T N := h.1

/-- Right-handed cross product `T ⨯₃ reVec N = imVec N`. -/
lemma cross_reVec (h : IsOrientedOrthonormalFrame T N) : T ⨯₃ reVec N = imVec N := h.2.1

/-- Right-handed cross product `T ⨯₃ imVec N = -reVec N`. -/
lemma cross_imVec (h : IsOrientedOrthonormalFrame T N) : T ⨯₃ imVec N = -reVec N := h.2.2

/-- Cyclic cross product `reVec N ⨯₃ imVec N = T`. -/
lemma reVec_cross_imVec (h : IsOrientedOrthonormalFrame T N) : reVec N ⨯₃ imVec N = T := by
  rw [← h.cross_reVec, cross_cross_eq_smul_sub_smul', h.1.re_dotProduct_re, h.1.dotProduct_reVec,
    one_smul, zero_smul, sub_zero]

/-- Special orthogonal matrices preserve `IsOrientedOrthonormalFrame`. -/
lemma mulVec_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : IsOrientedOrthonormalFrame T N) :
    IsOrientedOrthonormalFrame (R.mulVec T) (mulVecComplex R N) := by
  refine ⟨h.1.mulVec_of_mem_orthogonalGroup hR.1, ?_, ?_⟩
  · rw [reVec_mulVecComplex, imVec_mulVecComplex, cross_mulVec_of_mem_specialOrthogonalGroup hR,
      h.cross_reVec]
  · rw [reVec_mulVecComplex, imVec_mulVecComplex, cross_mulVec_of_mem_specialOrthogonalGroup hR,
      h.cross_imVec, Matrix.mulVec_neg]
end IsOrientedOrthonormalFrame

/-- Standard unit tangent vector `![1, 0, 0]` in $\mathbb{R}^3$. -/
def stdTangentVec : Fin 3 → ℝ := ![1, 0, 0]

/-- `(stdTangentVec, stdComplexOrthonormalPair)` forms an orthonormal frame of $\mathbb{R}^3$. -/
lemma isOrthonormalFrame_std :
    IsOrthonormalFrame stdTangentVec stdComplexOrthonormalPair := by
  rw [isOrthonormalFrame_iff]
  simp [stdTangentVec, stdComplexOrthonormalPair, Fin.sum_univ_three, dotProduct]

/-- `(stdTangentVec, stdComplexOrthonormalPair)` is a right-handed oriented orthonormal frame. -/
lemma isOrientedOrthonormalFrame_std :
    IsOrientedOrthonormalFrame stdTangentVec stdComplexOrthonormalPair := by
  refine ⟨isOrthonormalFrame_std, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [stdTangentVec, stdComplexOrthonormalPair, cross_apply])

/-- Logarithmic modulation phase $\Phi(t, x) = a^2 \log(|x| / \sqrt{t})$. -/
noncomputable def modulationPhase (a t x : ℝ) : ℝ :=
  a ^ 2 * Real.log (|x| / Real.sqrt t)

/-- Unfolding lemma for `modulationPhase`. -/
lemma modulationPhase_def (a t x : ℝ) :
    modulationPhase a t x = a ^ 2 * Real.log (|x| / Real.sqrt t) := rfl

/-- Modulated normal vector $\tilde{N}(t, x) = e^{i \Phi(t, x)} N(t, x)$. -/
noncomputable def modulatedNormal (a t x : ℝ) (N : Fin 3 → ℂ) : Fin 3 → ℂ :=
  Complex.exp (I * modulationPhase a t x) • N

@[simp] lemma modulatedNormal_apply (a t x : ℝ) (N : Fin 3 → ℂ) (i : Fin 3) :
    modulatedNormal a t x N i = Complex.exp (I * modulationPhase a t x) * N i := rfl

/-- Rotating a complex orthonormal pair by `exp (I * θ)` preserves `IsComplexOrthonormalPair`. -/
lemma IsComplexOrthonormalPair.cexp_I_mul_smul (θ : ℝ) {N : Fin 3 → ℂ}
    (hN : IsComplexOrthonormalPair N) :
    IsComplexOrthonormalPair (Complex.exp (I * θ) • N) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_, ?_⟩
  · simp only [reVec_cexp_I_mul_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm (imVec N) (reVec N), hN.re_dotProduct_re,
      hN.im_dotProduct_im, hN.re_dotProduct_im]
    linarith
  · simp only [imVec_cexp_I_mul_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm (imVec N) (reVec N), hN.re_dotProduct_re,
      hN.im_dotProduct_im, hN.re_dotProduct_im]
    linarith
  · simp only [reVec_cexp_I_mul_smul, imVec_cexp_I_mul_smul, sub_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm (imVec N) (reVec N),
      hN.re_dotProduct_re, hN.im_dotProduct_im, hN.re_dotProduct_im]
    ring

/-- `IsComplexOrthonormalPair` is invariant under phase rotation `exp (I * θ) • N`. -/
lemma IsComplexOrthonormalPair.cexp_I_mul_smul_iff (θ : ℝ) (N : Fin 3 → ℂ) :
    IsComplexOrthonormalPair (Complex.exp (I * θ) • N) ↔ IsComplexOrthonormalPair N :=
  ⟨fun h ↦ by rw [← cexp_neg_phase_inv θ N]; exact h.cexp_I_mul_smul (-θ),
    IsComplexOrthonormalPair.cexp_I_mul_smul θ⟩

/-- `IsComplexOrthonormalPair` is invariant under `exp (-I * θ) • N`. -/
lemma IsComplexOrthonormalPair.cexp_neg_I_mul_smul_iff (θ : ℝ) (N : Fin 3 → ℂ) :
    IsComplexOrthonormalPair (Complex.exp (-I * θ) • N) ↔ IsComplexOrthonormalPair N := by
  rw [show -I * (θ : ℂ) = I * ((-θ : ℝ) : ℂ) by push_cast; ring,
    IsComplexOrthonormalPair.cexp_I_mul_smul_iff]

/-- `modulatedNormal a t x N` is a complex orthonormal pair iff `N` is. -/
lemma isComplexOrthonormalPair_modulatedNormal_iff (a t x : ℝ) (N : Fin 3 → ℂ) :
    IsComplexOrthonormalPair (modulatedNormal a t x N) ↔ IsComplexOrthonormalPair N :=
  IsComplexOrthonormalPair.cexp_I_mul_smul_iff (modulationPhase a t x) N

/-- Phase rotation of `N` preserves `IsOrthonormalFrame T N`. -/
lemma IsOrthonormalFrame.cexp_I_mul_smul (θ : ℝ) {T : Fin 3 → ℝ} {N : Fin 3 → ℂ}
    (h : IsOrthonormalFrame T N) :
    IsOrthonormalFrame T (Complex.exp (I * θ) • N) := by
  rw [isOrthonormalFrame_iff_isComplexOrthonormalPair] at h ⊢
  rcases h with ⟨hT, hN, hTre, hTim⟩
  refine ⟨hT, hN.cexp_I_mul_smul θ, ?_, ?_⟩
  · simp [dotProduct_sub, dotProduct_smul, hTre, hTim]
  · simp [dotProduct_add, dotProduct_smul, hTre, hTim]

/-- `IsOrthonormalFrame T N` is invariant under phase rotation `exp (I * θ) • N`. -/
lemma IsOrthonormalFrame.cexp_I_mul_smul_iff (θ : ℝ) (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    IsOrthonormalFrame T (Complex.exp (I * θ) • N) ↔ IsOrthonormalFrame T N :=
  ⟨fun h ↦ by rw [← cexp_neg_phase_inv θ N]; exact h.cexp_I_mul_smul (-θ),
    IsOrthonormalFrame.cexp_I_mul_smul θ⟩

/-- `(T, modulatedNormal a t x N)` is an orthonormal frame iff `(T, N)` is. -/
lemma isOrthonormalFrame_modulatedNormal_iff (a t x : ℝ) (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    IsOrthonormalFrame T (modulatedNormal a t x N) ↔ IsOrthonormalFrame T N :=
  IsOrthonormalFrame.cexp_I_mul_smul_iff (modulationPhase a t x) T N

/-- Phase rotation preserves `IsOrientedOrthonormalFrame`. -/
lemma IsOrientedOrthonormalFrame.cexp_I_mul_smul (θ : ℝ) {T : Fin 3 → ℝ} {N : Fin 3 → ℂ}
    (h : IsOrientedOrthonormalFrame T N) :
    IsOrientedOrthonormalFrame T (Complex.exp (I * θ) • N) := by
  refine ⟨h.1.cexp_I_mul_smul θ, ?_, ?_⟩
  · rw [reVec_cexp_I_mul_smul, imVec_cexp_I_mul_smul, map_sub, map_smul, map_smul,
      h.cross_reVec, h.cross_imVec, smul_neg, sub_neg_eq_add]
  · rw [reVec_cexp_I_mul_smul, imVec_cexp_I_mul_smul, map_add, map_smul, map_smul,
      h.cross_reVec, h.cross_imVec, smul_neg, neg_sub, sub_eq_add_neg, add_comm]

/-- `IsOrientedOrthonormalFrame T N` is invariant under phase rotation `exp (I * θ) • N`. -/
lemma IsOrientedOrthonormalFrame.cexp_I_mul_smul_iff (θ : ℝ) (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    IsOrientedOrthonormalFrame T (Complex.exp (I * θ) • N) ↔ IsOrientedOrthonormalFrame T N :=
  ⟨fun h ↦ by rw [← cexp_neg_phase_inv θ N]; exact h.cexp_I_mul_smul (-θ),
    IsOrientedOrthonormalFrame.cexp_I_mul_smul θ⟩

/-- `IsComplexOrthonormalPair` is closed under limits along any nontrivial filter. -/
lemma IsComplexOrthonormalPair.of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → Fin 3 → ℂ} {N_inf : Fin 3 → ℂ} (hF : Tendsto F l (nhds N_inf))
    (hpair : ∀ᶠ x in l, IsComplexOrthonormalPair (F x)) :
    IsComplexOrthonormalPair N_inf := by
  have hdot : ∀ {u v : (Fin 3 → ℂ) → (Fin 3 → ℝ)},
      Continuous u → Continuous v → Continuous (fun N ↦ u N ⬝ᵥ v N) := fun hu hv ↦
    continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv)
  have hreVec : Continuous (reVec : (Fin 3 → ℂ) → (Fin 3 → ℝ)) :=
    continuous_pi fun i ↦ Complex.continuous_re.comp (continuous_apply i)
  have himVec : Continuous (imVec : (Fin 3 → ℂ) → (Fin 3 → ℝ)) :=
    continuous_pi fun i ↦ Complex.continuous_im.comp (continuous_apply i)
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (((hdot hreVec hreVec).tendsto N_inf).comp hF)
      (tendsto_const_nhds.congr' (hpair.mono fun _ hx ↦ hx.re_dotProduct_re.symm))
  · exact tendsto_nhds_unique (((hdot himVec himVec).tendsto N_inf).comp hF)
      (tendsto_const_nhds.congr' (hpair.mono fun _ hx ↦ hx.im_dotProduct_im.symm))
  · exact tendsto_nhds_unique (((hdot hreVec himVec).tendsto N_inf).comp hF)
      (tendsto_const_nhds.congr' (hpair.mono fun _ hx ↦ hx.re_dotProduct_im.symm))

/-- `IsOrthonormalFrame` is closed under limits along any nontrivial filter. -/
lemma IsOrthonormalFrame.of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {FT : α → Fin 3 → ℝ} {FN : α → Fin 3 → ℂ} {T_inf : Fin 3 → ℝ} {N_inf : Fin 3 → ℂ}
    (hT : Tendsto FT l (nhds T_inf)) (hN : Tendsto FN l (nhds N_inf))
    (hframe : ∀ᶠ x in l, IsOrthonormalFrame (FT x) (FN x)) :
    IsOrthonormalFrame T_inf N_inf := by
  rw [isOrthonormalFrame_iff_isComplexOrthonormalPair]
  have hpair := IsComplexOrthonormalPair.of_tendsto hN
    (hframe.mono fun _ h ↦ h.isComplexOrthonormalPair)
  have hre : Tendsto (fun x ↦ reVec (FN x)) l (nhds (reVec N_inf)) :=
    tendsto_pi_nhds.mpr fun i ↦ (Complex.continuous_re.tendsto _).comp (tendsto_pi_nhds.mp hN i)
  have him : Tendsto (fun x ↦ imVec (FN x)) l (nhds (imVec N_inf)) :=
    tendsto_pi_nhds.mpr fun i ↦ (Complex.continuous_im.tendsto _).comp (tendsto_pi_nhds.mp hN i)
  have hdot : ∀ {u v : α → Fin 3 → ℝ} {u₀ v₀ : Fin 3 → ℝ},
      Tendsto u l (nhds u₀) → Tendsto v l (nhds v₀) →
      Tendsto (fun x ↦ u x ⬝ᵥ v x) l (nhds (u₀ ⬝ᵥ v₀)) := fun hu hv ↦ by
    simp only [dotProduct, Fin.sum_univ_three]
    exact (((tendsto_pi_nhds.mp hu 0).mul (tendsto_pi_nhds.mp hv 0)).add
      ((tendsto_pi_nhds.mp hu 1).mul (tendsto_pi_nhds.mp hv 1))).add
      ((tendsto_pi_nhds.mp hu 2).mul (tendsto_pi_nhds.mp hv 2))
  exact ⟨tendsto_nhds_unique (hdot hT hT)
      (tendsto_const_nhds.congr' (hframe.mono fun _ h ↦ h.dotProduct_self.symm)),
    hpair,
    tendsto_nhds_unique (hdot hT hre)
      (tendsto_const_nhds.congr' (hframe.mono fun _ h ↦ h.dotProduct_reVec.symm)),
    tendsto_nhds_unique (hdot hT him)
      (tendsto_const_nhds.congr' (hframe.mono fun _ h ↦ h.dotProduct_imVec.symm))⟩

/-- `IsOrientedOrthonormalFrame` is closed under limits along any nontrivial filter. -/
lemma IsOrientedOrthonormalFrame.of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {FT : α → Fin 3 → ℝ} {FN : α → Fin 3 → ℂ} {T_inf : Fin 3 → ℝ} {N_inf : Fin 3 → ℂ}
    (hT : Tendsto FT l (nhds T_inf)) (hN : Tendsto FN l (nhds N_inf))
    (hframe : ∀ᶠ x in l, IsOrientedOrthonormalFrame (FT x) (FN x)) :
    IsOrientedOrthonormalFrame T_inf N_inf := by
  have horth := IsOrthonormalFrame.of_tendsto hT hN (hframe.mono fun _ h ↦ h.1)
  have hre : Tendsto (fun x ↦ reVec (FN x)) l (nhds (reVec N_inf)) :=
    tendsto_pi_nhds.mpr fun i ↦ (Complex.continuous_re.tendsto _).comp (tendsto_pi_nhds.mp hN i)
  have him : Tendsto (fun x ↦ imVec (FN x)) l (nhds (imVec N_inf)) :=
    tendsto_pi_nhds.mpr fun i ↦ (Complex.continuous_im.tendsto _).comp (tendsto_pi_nhds.mp hN i)
  have hcross : ∀ {u v : α → Fin 3 → ℝ} {u₀ v₀ : Fin 3 → ℝ},
      Tendsto u l (nhds u₀) → Tendsto v l (nhds v₀) →
      Tendsto (fun x ↦ u x ⨯₃ v x) l (nhds (u₀ ⨯₃ v₀)) := fun hu hv ↦ by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i <;> simp only [cross_apply, Fin.isValue] <;>
      exact ((tendsto_pi_nhds.mp hu _).mul (tendsto_pi_nhds.mp hv _)).sub
        ((tendsto_pi_nhds.mp hu _).mul (tendsto_pi_nhds.mp hv _))
  exact ⟨horth,
    tendsto_nhds_unique (hcross hT hre)
      (him.congr' (hframe.mono fun _ h ↦ h.cross_reVec.symm)),
    tendsto_nhds_unique (hcross hT him)
      ((hre.neg).congr' (hframe.mono fun _ h ↦ h.cross_imVec.symm))⟩

/-- Frobenius row-norm conservation law: for any orthonormal frame `(T, N)` and coordinate
`i : Fin 3`, `T i ^ 2 + Complex.normSq (N i) = 1`. -/
lemma IsOrthonormalFrame.sq_add_normSq_eq_one {T : Fin 3 → ℝ} {N : Fin 3 → ℂ}
    (h : IsOrthonormalFrame T N) (i : Fin 3) :
    T i ^ 2 + Complex.normSq (N i) = 1 := by
  set u := reVec N; set v := imVec N
  have htr :
      (T 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2 - 1) ^ 2 + (T 1 ^ 2 + u 1 ^ 2 + v 1 ^ 2 - 1) ^ 2 +
        (T 2 ^ 2 + u 2 ^ 2 + v 2 ^ 2 - 1) ^ 2 + 2 * (T 0 * T 1 + u 0 * u 1 + v 0 * v 1) ^ 2 +
        2 * (T 0 * T 2 + u 0 * u 2 + v 0 * v 2) ^ 2 +
        2 * (T 1 * T 2 + u 1 * u 2 + v 1 * v 2) ^ 2 =
      (T ⬝ᵥ T - 1) ^ 2 + (u ⬝ᵥ u - 1) ^ 2 + (v ⬝ᵥ v - 1) ^ 2 +
        2 * (T ⬝ᵥ u) ^ 2 + 2 * (T ⬝ᵥ v) ^ 2 + 2 * (u ⬝ᵥ v) ^ 2 := by
    simp only [Fin.sum_univ_three, dotProduct, Fin.isValue]; ring
  rw [h.dotProduct_self, h.re_dotProduct_re, h.im_dotProduct_im, h.dotProduct_reVec,
    h.dotProduct_imVec, h.re_dotProduct_im] at htr
  have h0 := sq_nonneg (T 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2 - 1)
  have h1 := sq_nonneg (T 1 ^ 2 + u 1 ^ 2 + v 1 ^ 2 - 1)
  have h2 := sq_nonneg (T 2 ^ 2 + u 2 ^ 2 + v 2 ^ 2 - 1)
  have h01 := sq_nonneg (T 0 * T 1 + u 0 * u 1 + v 0 * v 1)
  have h02 := sq_nonneg (T 0 * T 2 + u 0 * u 2 + v 0 * v 2)
  have h12 := sq_nonneg (T 1 * T 2 + u 1 * u 2 + v 1 * v 2)
  have hcoord : T i ^ 2 + u i ^ 2 + v i ^ 2 = 1 := by
    fin_cases i
    · exact show T 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2 = 1 by
        linarith [sq_eq_zero_iff.mp (show (T 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2 - 1) ^ 2 = 0 by linarith)]
    · exact show T 1 ^ 2 + u 1 ^ 2 + v 1 ^ 2 = 1 by
        linarith [sq_eq_zero_iff.mp (show (T 1 ^ 2 + u 1 ^ 2 + v 1 ^ 2 - 1) ^ 2 = 0 by linarith)]
    · exact show T 2 ^ 2 + u 2 ^ 2 + v 2 ^ 2 = 1 by
        linarith [sq_eq_zero_iff.mp (show (T 2 ^ 2 + u 2 ^ 2 + v 2 ^ 2 - 1) ^ 2 = 0 by linarith)]
  rw [Complex.normSq_apply]
  simp only [u, v, reVec_apply, imVec_apply, sq] at hcoord
  linarith

/-- Row-norm conservation law for `modulatedNormal`:
`T i ^ 2 + Complex.normSq (modulatedNormal a t x N i) = 1`. -/
lemma IsOrthonormalFrame.sq_add_normSq_modulatedNormal_eq_one (a t x : ℝ)
    {T : Fin 3 → ℝ} {N : Fin 3 → ℂ} (h : IsOrthonormalFrame T N) (i : Fin 3) :
    T i ^ 2 + Complex.normSq (modulatedNormal a t x N i) = 1 :=
  ((isOrthonormalFrame_modulatedNormal_iff a t x T N).mpr h).sq_add_normSq_eq_one i

/-- For any complex orthonormal pair `N` and real phase `Θ`, `reVec (exp (I * Θ) • N)` has unit
Euclidean $L^2$ norm. -/
lemma IsComplexOrthonormalPair.norm_toLp_reVec_cexp_I_mul_smul (Θ : ℝ) {N : Fin 3 → ℂ}
    (hN : IsComplexOrthonormalPair N) :
    ‖WithLp.toLp 2 (reVec (Complex.exp (I * Θ) • N))‖ = 1 :=
  (hN.cexp_I_mul_smul Θ).norm_toLp_reVec

end OrthonormalFrames

/-! ### 2. Hasimoto Frame System, Schrödinger Map, Binormal Flow, and Trace ODE -/

section HasimotoAndFlows

open Complex Filter Matrix Topology

/-- Componentwise derivative of `reVec ∘ N`. -/
lemma hasDerivAt_reVec {ι : Type*} {N : ℝ → ι → ℂ} {N' : ι → ℂ} {x : ℝ}
    (hN : HasDerivAt N N' x) : HasDerivAt (fun y ↦ reVec (N y)) (reVec N') x :=
  hasDerivAt_pi.mpr fun i ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_pi.mp hN) i)

/-- Componentwise derivative of `imVec ∘ N`. -/
lemma hasDerivAt_imVec {ι : Type*} {N : ℝ → ι → ℂ} {N' : ι → ℂ} {x : ℝ}
    (hN : HasDerivAt N N' x) : HasDerivAt (fun y ↦ imVec (N y)) (imVec N') x :=
  hasDerivAt_pi.mpr fun i ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_pi.mp hN) i)

/-- Product rule for the real Euclidean dot product `u y ⬝ᵥ v y`. -/
lemma hasDerivAt_dotProduct {ι : Type*} [Fintype ι] {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y ↦ u y ⬝ᵥ v y) (u' ⬝ᵥ v x + u x ⬝ᵥ v') x := by
  have hsum : HasDerivAt (fun y ↦ ∑ i : ι, u y i * v y i)
      (∑ i : ι, (u' i * v x i + u x i * v' i)) x :=
    HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.mp hu) i).mul ((hasDerivAt_pi.mp hv) i)
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum

/-- Product rule for the 3D Euclidean cross product `u y ⨯₃ v y`. -/
lemma hasDerivAt_crossProduct {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y ↦ u y ⨯₃ v y) (u' ⨯₃ v x + u x ⨯₃ v') x := by
  have hc : ∀ i : Fin 3, HasDerivAt (fun y ↦ u y i) (u' i) x := hasDerivAt_pi.mp hu
  have hc' : ∀ i : Fin 3, HasDerivAt (fun y ↦ v y i) (v' i) x := hasDerivAt_pi.mp hv
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · convert ((hc 1).mul (hc' 2)).sub ((hc 2).mul (hc' 1)) using 1
    · ext y; simp [cross_apply]
    · simp [cross_apply]; ring
  · convert ((hc 2).mul (hc' 0)).sub ((hc 0).mul (hc' 2)) using 1
    · ext y; simp [cross_apply]
    · simp [cross_apply]; ring
  · convert ((hc 0).mul (hc' 1)).sub ((hc 1).mul (hc' 0)) using 1
    · ext y; simp [cross_apply]
    · simp [cross_apply]; ring

/-- Derivative of `y ↦ Complex.normSq (f y)`. -/
lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ Complex.normSq (f y))
      (2 * (f x).re * f'.re + 2 * (f x).im * f'.im) x := by
  have hre : HasDerivAt (fun y ↦ (f y).re) f'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him : HasDerivAt (fun y ↦ (f y).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hfun : (fun y ↦ Complex.normSq (f y)) = fun y ↦ (f y).re ^ 2 + (f y).im ^ 2 := by
    ext y; simp [Complex.normSq_apply, sq]
  rw [hfun]; convert (hre.pow 2).add (him.pow 2) using 1; ring

/-- Spatial evolution law $\Re(\overline{\psi} N)$ for $T_x$ in the Hasimoto frame system. -/
def tangentSpaceRHS (ψ : ℂ) (N : Fin 3 → ℂ) : Fin 3 → ℝ := reVec (starRingEnd ℂ ψ • N)

/-- Unfolding lemma for `tangentSpaceRHS`. -/
lemma tangentSpaceRHS_def (ψ : ℂ) (N : Fin 3 → ℂ) :
    tangentSpaceRHS ψ N = reVec (starRingEnd ℂ ψ • N) := rfl

/-- Spatial evolution law $-\psi T$ for $N_x$ in the Hasimoto frame system. -/
def normalSpaceRHS (ψ : ℂ) (T : Fin 3 → ℝ) : Fin 3 → ℂ := -(ψ • ofRealVec T)

/-- Unfolding lemma for `normalSpaceRHS`. -/
lemma normalSpaceRHS_def (ψ : ℂ) (T : Fin 3 → ℝ) :
    normalSpaceRHS ψ T = -(ψ • ofRealVec T) := rfl

/-- Temporal evolution law $\Im(\overline{\psi_x} N)$ for $T_t$ in the Hasimoto frame system. -/
def tangentTimeRHS (ψ_x : ℂ) (N : Fin 3 → ℂ) : Fin 3 → ℝ := imVec (starRingEnd ℂ ψ_x • N)

/-- Unfolding lemma for `tangentTimeRHS`. -/
lemma tangentTimeRHS_def (ψ_x : ℂ) (N : Fin 3 → ℂ) :
    tangentTimeRHS ψ_x N = imVec (starRingEnd ℂ ψ_x • N) := rfl

/-- Temporal evolution law $-i \psi_x T - i \frac{a^2 - t |\psi|^2}{2t} N$ for $N_t$. -/
noncomputable def normalTimeRHS (a t : ℝ) (ψ ψ_x : ℂ) (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    Fin 3 → ℂ :=
  -(Complex.I * ψ_x) • ofRealVec T -
    (Complex.I * (((a ^ 2 - t * Complex.normSq ψ) / (2 * t) : ℝ) : ℂ)) • N

/-- Unfolding lemma for `normalTimeRHS`. -/
lemma normalTimeRHS_def (a t : ℝ) (ψ ψ_x : ℂ) (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    normalTimeRHS a t ψ ψ_x T N =
      -(Complex.I * ψ_x) • ofRealVec T -
        (Complex.I * (((a ^ 2 - t * Complex.normSq ψ) / (2 * t) : ℝ) : ℂ)) • N := rfl

/-- Real-imaginary decomposition of `tangentSpaceRHS`. -/
lemma tangentSpaceRHS_eq (ψ : ℂ) (N : Fin 3 → ℂ) :
    tangentSpaceRHS ψ N = ψ.re • reVec N + ψ.im • imVec N := by
  ext i; simp [tangentSpaceRHS, sub_neg_eq_add]

@[simp] lemma reVec_normalSpaceRHS (ψ : ℂ) (T : Fin 3 → ℝ) :
    reVec (normalSpaceRHS ψ T) = -(ψ.re • T) := by ext i; simp [normalSpaceRHS]

@[simp] lemma imVec_normalSpaceRHS (ψ : ℂ) (T : Fin 3 → ℝ) :
    imVec (normalSpaceRHS ψ T) = -(ψ.im • T) := by ext i; simp [normalSpaceRHS]

/-- Real-imaginary decomposition of `tangentTimeRHS`. -/
lemma tangentTimeRHS_eq (ψ_x : ℂ) (N : Fin 3 → ℂ) :
    tangentTimeRHS ψ_x N = ψ_x.re • imVec N - ψ_x.im • reVec N := by
  ext i; simp [tangentTimeRHS, sub_eq_add_neg]

/-- Real part of `normalTimeRHS`. -/
lemma reVec_normalTimeRHS (a t : ℝ) (ψ ψ_x : ℂ) (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    reVec (normalTimeRHS a t ψ ψ_x T N) =
      ψ_x.im • T + ((a ^ 2 - t * Complex.normSq ψ) / (2 * t)) • imVec N := by
  ext i
  simp only [normalTimeRHS, reVec_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    ofRealVec_apply, imVec_apply, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Imaginary part of `normalTimeRHS`. -/
lemma imVec_normalTimeRHS (a t : ℝ) (ψ ψ_x : ℂ) (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    imVec (normalTimeRHS a t ψ ψ_x T N) =
      -(ψ_x.re • T) - ((a ^ 2 - t * Complex.normSq ψ) / (2 * t)) • reVec N := by
  ext i
  simp only [normalTimeRHS, imVec_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    ofRealVec_apply, reVec_apply, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

@[simp] lemma tangentSpaceRHS_zero_left (N : Fin 3 → ℂ) : tangentSpaceRHS 0 N = 0 := by
  ext i; simp [tangentSpaceRHS]

@[simp] lemma normalSpaceRHS_zero_left (T : Fin 3 → ℝ) : normalSpaceRHS 0 T = 0 := by
  ext i; simp [normalSpaceRHS]

@[simp] lemma tangentTimeRHS_zero_left (N : Fin 3 → ℂ) : tangentTimeRHS 0 N = 0 := by
  ext i; simp [tangentTimeRHS]

/-- Spatial Hasimoto ODE system $T_x = \Re(\overline{\psi} N)$, $N_x = -\psi T$ at $x$. -/
def SatisfiesHasimotoSpaceSystem (ψ : ℝ → ℂ) (T : ℝ → Fin 3 → ℝ) (N : ℝ → Fin 3 → ℂ)
    (x : ℝ) : Prop :=
  HasDerivAt T (tangentSpaceRHS (ψ x) (N x)) x ∧ HasDerivAt N (normalSpaceRHS (ψ x) (T x)) x

@[simp] lemma satisfiesHasimotoSpaceSystem_iff {ψ : ℝ → ℂ} {T : ℝ → Fin 3 → ℝ}
    {N : ℝ → Fin 3 → ℂ} {x : ℝ} :
    SatisfiesHasimotoSpaceSystem ψ T N x ↔
      HasDerivAt T (tangentSpaceRHS (ψ x) (N x)) x ∧
        HasDerivAt N (normalSpaceRHS (ψ x) (T x)) x := Iff.rfl

/-- Temporal Hasimoto ODE system at $t \neq 0$. -/
def SatisfiesHasimotoTimeSystem (a : ℝ) (ψ ψ_x : ℝ → ℂ) (T : ℝ → Fin 3 → ℝ)
    (N : ℝ → Fin 3 → ℂ) (t : ℝ) : Prop :=
  t ≠ 0 ∧
    HasDerivAt T (tangentTimeRHS (ψ_x t) (N t)) t ∧
    HasDerivAt N (normalTimeRHS a t (ψ t) (ψ_x t) (T t) (N t)) t

@[simp] lemma satisfiesHasimotoTimeSystem_iff {a : ℝ} {ψ ψ_x : ℝ → ℂ} {T : ℝ → Fin 3 → ℝ}
    {N : ℝ → Fin 3 → ℂ} {t : ℝ} :
    SatisfiesHasimotoTimeSystem a ψ ψ_x T N t ↔
      t ≠ 0 ∧
        HasDerivAt T (tangentTimeRHS (ψ_x t) (N t)) t ∧
        HasDerivAt N (normalTimeRHS a t (ψ t) (ψ_x t) (T t) (N t)) t := Iff.rfl

/-- Combined spacetime Hasimoto frame system at $(t, x)$. -/
def SatisfiesHasimotoFrameSystem (a : ℝ) (ψ : ℝ → ℝ → ℂ)
    (T : ℝ → ℝ → Fin 3 → ℝ) (N : ℝ → ℝ → Fin 3 → ℂ) (t x : ℝ) : Prop :=
  SatisfiesHasimotoSpaceSystem (ψ t) (T t) (N t) x ∧
    SatisfiesHasimotoTimeSystem a (fun s ↦ ψ s x) (fun s ↦ deriv (ψ s) x)
      (fun s ↦ T s x) (fun s ↦ N s x) t

@[simp] lemma satisfiesHasimotoFrameSystem_iff {a : ℝ} {ψ : ℝ → ℝ → ℂ} {T : ℝ → ℝ → Fin 3 → ℝ}
    {N : ℝ → ℝ → Fin 3 → ℂ} {t x : ℝ} :
    SatisfiesHasimotoFrameSystem a ψ T N t x ↔
      SatisfiesHasimotoSpaceSystem (ψ t) (T t) (N t) x ∧
        SatisfiesHasimotoTimeSystem a (fun s ↦ ψ s x) (fun s ↦ deriv (ψ s) x)
          (fun s ↦ T s x) (fun s ↦ N s x) t := Iff.rfl

/-- Right-hand side $T \wedge T_{xx}$ of the Schrödinger map onto $\mathbb{S}^2$. -/
def schrodingerMapRHS (T T_xx : Fin 3 → ℝ) : Fin 3 → ℝ := T ⨯₃ T_xx

/-- Unfolding lemma for `schrodingerMapRHS`. -/
lemma schrodingerMapRHS_def (T T_xx : Fin 3 → ℝ) : schrodingerMapRHS T T_xx = T ⨯₃ T_xx := rfl

/-- Pointwise PDE predicate for the Schrödinger map $T_t = T \wedge T_{xx}$ at $(t, x)$. -/
def SatisfiesSchrodingerMap (T : ℝ → ℝ → Fin 3 → ℝ) (t x : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ T s x) t ∧
    DifferentiableAt ℝ (T t) x ∧
    DifferentiableAt ℝ (deriv (T t)) x ∧
    deriv (fun s ↦ T s x) t = schrodingerMapRHS (T t x) (deriv (deriv (T t)) x)

@[simp] lemma satisfiesSchrodingerMap_iff {T : ℝ → ℝ → Fin 3 → ℝ} {t x : ℝ} :
    SatisfiesSchrodingerMap T t x ↔
      DifferentiableAt ℝ (fun s ↦ T s x) t ∧
        DifferentiableAt ℝ (T t) x ∧
        DifferentiableAt ℝ (deriv (T t)) x ∧
        deriv (fun s ↦ T s x) t = T t x ⨯₃ deriv (deriv (T t)) x := Iff.rfl

/-- Algebraic second-derivative jet identity $\Re(\overline{\psi_x} N - |\psi|^2 T) =
\Re(\overline{\psi_x} N) - |\psi|^2 T$ along the Hasimoto system. -/
lemma secondDeriv_tangent_jet (ψ ψ_x : ℂ) (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    reVec (starRingEnd ℂ ψ_x • N + starRingEnd ℂ ψ • normalSpaceRHS ψ T) =
      tangentSpaceRHS ψ_x N - Complex.normSq ψ • T := by
  ext i
  simp only [tangentSpaceRHS, normalSpaceRHS, reVec_apply, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

/-- Cross product of $T$ with $T_{xx} = \Re(\overline{\psi_x} N) - |\psi|^2 T$ equals
$\Im(\overline{\psi_x} N)$ on any right-handed oriented orthonormal frame. -/
theorem cross_secondDeriv_tangent_eq_tangentTimeRHS {T : Fin 3 → ℝ} {N : Fin 3 → ℂ}
    (h : IsOrientedOrthonormalFrame T N) (ψ ψ_x : ℂ) :
    T ⨯₃ (tangentSpaceRHS ψ_x N - Complex.normSq ψ • T) = tangentTimeRHS ψ_x N := by
  rw [tangentSpaceRHS_eq, tangentTimeRHS_eq]
  simp only [LinearMap.map_sub, LinearMap.map_add, LinearMap.map_smul, cross_self, smul_zero,
    sub_zero, h.cross_reVec, h.cross_imVec, smul_neg]
  abel

/-- Second spatial derivative formula $T_{xx} = \Re(\overline{\psi_x} N) - |\psi|^2 T$ for any
local solution of `SatisfiesHasimotoSpaceSystem`. -/
theorem hasDerivAt_deriv_tangent_of_hasimoto {ψ : ℝ → ℂ} {ψ_x : ℂ}
    {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ} {x : ℝ}
    (hloc : ∀ᶠ y in 𝓝 x, SatisfiesHasimotoSpaceSystem ψ T N y)
    (hψ : HasDerivAt ψ ψ_x x) :
    HasDerivAt (deriv T) (tangentSpaceRHS ψ_x (N x) - Complex.normSq (ψ x) • T x) x := by
  have hx : SatisfiesHasimotoSpaceSystem ψ T N x := hloc.self_of_nhds
  have heq : deriv T =ᶠ[𝓝 x] fun y ↦ reVec (starRingEnd ℂ (ψ y) • N y) :=
    hloc.mono fun _ hy ↦ hy.1.deriv
  have hconj : HasDerivAt (fun y ↦ starRingEnd ℂ (ψ y)) (starRingEnd ℂ ψ_x) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hψ
  have hsmul : HasDerivAt (fun y ↦ starRingEnd ℂ (ψ y) • N y)
      (starRingEnd ℂ ψ_x • N x + starRingEnd ℂ (ψ x) • normalSpaceRHS (ψ x) (T x)) x :=
    hasDerivAt_pi.mpr fun i ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        hconj.fun_mul ((hasDerivAt_pi.mp hx.2) i)
  have hre := hasDerivAt_reVec hsmul
  rw [secondDeriv_tangent_jet] at hre
  exact hre.congr_of_eventuallyEq heq

/-- Pointwise derivation of the Schrödinger map $T_t = T \wedge T_{xx}$ from Hasimoto frame
derivatives and right-handed frame orientation. -/
theorem satisfiesSchrodingerMap_of_hasimoto {T : ℝ → ℝ → Fin 3 → ℝ} {N : ℝ → ℝ → Fin 3 → ℂ}
    {ψ : ℝ → ℝ → ℂ} {t x : ℝ}
    (horient : IsOrientedOrthonormalFrame (T t x) (N t x))
    (hTt : HasDerivAt (fun s ↦ T s x) (tangentTimeRHS (deriv (ψ t) x) (N t x)) t)
    (hTx : DifferentiableAt ℝ (T t) x)
    (hTxx : HasDerivAt (deriv (T t))
      (tangentSpaceRHS (deriv (ψ t) x) (N t x) - Complex.normSq (ψ t x) • T t x) x) :
    SatisfiesSchrodingerMap T t x := by
  rw [satisfiesSchrodingerMap_iff]
  refine ⟨hTt.differentiableAt, hTx, hTxx.differentiableAt, ?_⟩
  rw [hTt.deriv, hTxx.deriv, cross_secondDeriv_tangent_eq_tangentTimeRHS horient]

/-- Any right-handed oriented spacetime Hasimoto frame solution with differentiable curvature $\psi$
satisfies the Schrödinger map $T_t = T \wedge T_{xx}$. -/
theorem satisfiesSchrodingerMap_of_satisfiesHasimotoFrameSystem {a : ℝ} {ψ : ℝ → ℝ → ℂ}
    {T : ℝ → ℝ → Fin 3 → ℝ} {N : ℝ → ℝ → Fin 3 → ℂ} {t x : ℝ}
    (horient : IsOrientedOrthonormalFrame (T t x) (N t x))
    (hframe : SatisfiesHasimotoFrameSystem a ψ T N t x)
    (hloc : ∀ᶠ y in 𝓝 x, SatisfiesHasimotoSpaceSystem (ψ t) (T t) (N t) y)
    (hψ : DifferentiableAt ℝ (ψ t) x) :
    SatisfiesSchrodingerMap T t x :=
  satisfiesSchrodingerMap_of_hasimoto horient hframe.2.2.1 hframe.1.1.differentiableAt
    (hasDerivAt_deriv_tangent_of_hasimoto hloc hψ.hasDerivAt)

/-- Right-hand side $\chi_x \wedge \chi_{xx}$ of the Da Rios binormal flow equation. -/
def binormalFlowRHS (χ_x χ_xx : Fin 3 → ℝ) : Fin 3 → ℝ := χ_x ⨯₃ χ_xx

/-- Unfolding lemma for `binormalFlowRHS`. -/
lemma binormalFlowRHS_def (χ_x χ_xx : Fin 3 → ℝ) : binormalFlowRHS χ_x χ_xx = χ_x ⨯₃ χ_xx := rfl

@[simp] lemma binormalFlowRHS_zero_left (χ_xx : Fin 3 → ℝ) : binormalFlowRHS 0 χ_xx = 0 := by
  rw [binormalFlowRHS_def, LinearMap.map_zero₂]

@[simp] lemma binormalFlowRHS_zero_right (χ_x : Fin 3 → ℝ) : binormalFlowRHS χ_x 0 = 0 := by
  rw [binormalFlowRHS_def, LinearMap.map_zero]

@[simp] lemma binormalFlowRHS_self (v : Fin 3 → ℝ) : binormalFlowRHS v v = 0 := by
  rw [binormalFlowRHS_def, cross_self]

/-- Pointwise PDE predicate for the Da Rios binormal flow $\chi_t = \chi_x \wedge \chi_{xx}$. -/
def SatisfiesBinormalFlow (χ : ℝ → ℝ → Fin 3 → ℝ) (t x : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ χ s x) t ∧
    DifferentiableAt ℝ (χ t) x ∧
    DifferentiableAt ℝ (deriv (χ t)) x ∧
    deriv (fun s ↦ χ s x) t = binormalFlowRHS (deriv (χ t) x) (deriv (deriv (χ t)) x)

@[simp] lemma satisfiesBinormalFlow_iff {χ : ℝ → ℝ → Fin 3 → ℝ} {t x : ℝ} :
    SatisfiesBinormalFlow χ t x ↔
      DifferentiableAt ℝ (fun s ↦ χ s x) t ∧
        DifferentiableAt ℝ (χ t) x ∧
        DifferentiableAt ℝ (deriv (χ t)) x ∧
        deriv (fun s ↦ χ s x) t = deriv (χ t) x ⨯₃ deriv (deriv (χ t)) x := Iff.rfl

/-- Arclength parametrization predicate $|\chi_x(x)|^2 = 1$ for all $x \in \mathbb{R}$. -/
def IsArclengthParametrized (χ : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ x, deriv χ x ⬝ᵥ deriv χ x = 1

@[simp] lemma isArclengthParametrized_iff {χ : ℝ → Fin 3 → ℝ} :
    IsArclengthParametrized χ ↔ ∀ x, deriv χ x ⬝ᵥ deriv χ x = 1 := Iff.rfl

/-- Unit Euclidean $L^2$ norm of `deriv χ x` for an arclength-parametrized curve. -/
lemma IsArclengthParametrized.norm_toLp_deriv {χ : ℝ → Fin 3 → ℝ}
    (harc : IsArclengthParametrized χ) (x : ℝ) :
    ‖WithLp.toLp 2 (deriv χ x)‖ = 1 := by
  rw [norm_toLp_real, harc x, Real.sqrt_one]

/-- Spatial derivative $\partial_x \Phi(a, t, x) = a^2 / x$ for $t > 0$ and $x \neq 0$. -/
lemma hasDerivAt_modulationPhase_x (a : ℝ) {t x : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    HasDerivAt (modulationPhase a t) (a ^ 2 / x) x := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have heq : (fun y : ℝ ↦ a ^ 2 * (Real.log |y| - Real.log (Real.sqrt t))) =ᶠ[𝓝 x]
      modulationPhase a t := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (congr_arg (a ^ 2 * ·) (Real.log_div (abs_ne_zero.mpr hy) hsqrt_pos.ne')).symm
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log |y| - Real.log (Real.sqrt t)) x⁻¹ x := by
    simpa using (Real.hasDerivAt_log hx).sub_const (Real.log (Real.sqrt t))
  have hmul : HasDerivAt (fun y : ℝ ↦ a ^ 2 * (Real.log |y| - Real.log (Real.sqrt t)))
      (a ^ 2 / x) x := by convert hlog.const_mul (a ^ 2) using 1; ring
  exact hmul.congr_of_eventuallyEq heq.symm

/-- Spatial derivative of the modulation factor $\exp(i \Phi(a, t, x))$ for $t > 0$, $x \neq 0$. -/
lemma hasDerivAt_cexp_modulationPhase_x (a : ℝ) {t x : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (I * (modulationPhase a t y : ℂ)))
      ((I * ((a ^ 2 / x : ℝ) : ℂ)) * Complex.exp (I * (modulationPhase a t x : ℂ))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (modulationPhase a t y : ℂ)) ((a ^ 2 / x : ℝ) : ℂ) x :=
    HasDerivAt.ofReal_comp (hasDerivAt_modulationPhase_x a ht hx)
  simpa [mul_comm] using (h1.const_mul I).cexp

/-- Spatial derivative $\partial_x \tilde{N} = e^{i \Phi}(-\psi T + \frac{i a^2}{x} N)$ of the
modulated normal vector along the Hasimoto system for $t > 0$ and $x \neq 0$. -/
theorem hasDerivAt_modulatedNormal_x (a : ℝ) {t x : ℝ} (ht : 0 < t) (hx : x ≠ 0)
    {ψ : ℝ → ℂ} {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hN : HasDerivAt N (normalSpaceRHS (ψ x) (T x)) x) :
    HasDerivAt (fun y ↦ modulatedNormal a t y (N y))
      (Complex.exp (I * (modulationPhase a t x : ℂ)) •
        (normalSpaceRHS (ψ x) (T x) + (I * ((a ^ 2 / x : ℝ) : ℂ)) • N x)) x := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hprod := (hasDerivAt_cexp_modulationPhase_x a ht hx).mul ((hasDerivAt_pi.mp hN) i)
  simp_rw [modulatedNormal_apply]
  convert hprod using 1
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-- Effective curvature coefficient $\overline{\widehat{f_+}(x / 2)} e^{i a^2 \log |x|}$ of the
$t = 0$ trace ODE system. -/
noncomputable def traceCurvatureCoeff (a : ℝ) (f_hat : ℝ → ℂ) (x : ℝ) : ℂ :=
  starRingEnd ℂ (f_hat (x / 2)) * Complex.exp (I * ((a ^ 2 * Real.log |x| : ℝ) : ℂ))

/-- Unfolding lemma for `traceCurvatureCoeff`. -/
lemma traceCurvatureCoeff_def (a : ℝ) (f_hat : ℝ → ℂ) (x : ℝ) :
    traceCurvatureCoeff a f_hat x =
      starRingEnd ℂ (f_hat (x / 2)) *
        Complex.exp (I * ((a ^ 2 * Real.log |x| : ℝ) : ℂ)) := rfl

/-- Right-hand side $\Re(\widehat{f_+}(x / 2) e^{-i a^2 \log |x|} \tilde{N}_0(x))$ for $T_0'(x)$. -/
noncomputable def traceTangentRHS (a : ℝ) (f_hat : ℝ → ℂ) (x : ℝ) (tildeN₀ : Fin 3 → ℂ) :
    Fin 3 → ℝ :=
  reVec ((f_hat (x / 2) * Complex.exp (-I * ((a ^ 2 * Real.log |x| : ℝ) : ℂ))) • tildeN₀)

/-- Unfolding lemma for `traceTangentRHS`. -/
lemma traceTangentRHS_def (a : ℝ) (f_hat : ℝ → ℂ) (x : ℝ) (tildeN₀ : Fin 3 → ℂ) :
    traceTangentRHS a f_hat x tildeN₀ =
      reVec ((f_hat (x / 2) * Complex.exp (-I * ((a ^ 2 * Real.log |x| : ℝ) : ℂ))) • tildeN₀) := rfl

/-- Right-hand side $-\overline{\widehat{f_+}(x / 2)} e^{i a^2 \log |x|} T_0(x)$ for
$\tilde{N}_0'(x)$. -/
noncomputable def traceNormalRHS (a : ℝ) (f_hat : ℝ → ℂ) (x : ℝ) (T₀ : Fin 3 → ℝ) :
    Fin 3 → ℂ :=
  -(traceCurvatureCoeff a f_hat x • ofRealVec T₀)

/-- Unfolding lemma for `traceNormalRHS`. -/
lemma traceNormalRHS_def (a : ℝ) (f_hat : ℝ → ℂ) (x : ℝ) (T₀ : Fin 3 → ℝ) :
    traceNormalRHS a f_hat x T₀ = -(traceCurvatureCoeff a f_hat x • ofRealVec T₀) := rfl

@[simp] lemma traceCurvatureCoeff_zero (a x : ℝ) : traceCurvatureCoeff a (fun _ ↦ 0) x = 0 := by
  simp [traceCurvatureCoeff]

@[simp] lemma traceCurvatureCoeff_zero_left (f_hat : ℝ → ℂ) (x : ℝ) :
    traceCurvatureCoeff 0 f_hat x = starRingEnd ℂ (f_hat (x / 2)) := by
  simp [traceCurvatureCoeff]

/-- Identification of `traceTangentRHS` as `tangentSpaceRHS` with `traceCurvatureCoeff`. -/
lemma traceTangentRHS_eq_tangentSpaceRHS (a : ℝ) (f_hat : ℝ → ℂ) (x : ℝ)
    (tildeN₀ : Fin 3 → ℂ) :
    traceTangentRHS a f_hat x tildeN₀ =
      tangentSpaceRHS (traceCurvatureCoeff a f_hat x) tildeN₀ := by
  unfold traceTangentRHS tangentSpaceRHS traceCurvatureCoeff
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj]
  simp

/-- Identification of `traceNormalRHS` as `normalSpaceRHS` with `traceCurvatureCoeff`. -/
lemma traceNormalRHS_eq_normalSpaceRHS (a : ℝ) (f_hat : ℝ → ℂ) (x : ℝ) (T₀ : Fin 3 → ℝ) :
    traceNormalRHS a f_hat x T₀ = normalSpaceRHS (traceCurvatureCoeff a f_hat x) T₀ := rfl

/-- Predicate stating that $(T_0, \tilde{N}_0)$ satisfies the $t = 0$ trace ODE system at
$x \neq 0$. -/
def SatisfiesTraceSystem (a : ℝ) (f_hat : ℝ → ℂ) (T₀ : ℝ → Fin 3 → ℝ)
    (tildeN₀ : ℝ → Fin 3 → ℂ) (x : ℝ) : Prop :=
  x ≠ 0 ∧
    HasDerivAt T₀ (traceTangentRHS a f_hat x (tildeN₀ x)) x ∧
    HasDerivAt tildeN₀ (traceNormalRHS a f_hat x (T₀ x)) x

@[simp] lemma satisfiesTraceSystem_iff {a : ℝ} {f_hat : ℝ → ℂ} {T₀ : ℝ → Fin 3 → ℝ}
    {tildeN₀ : ℝ → Fin 3 → ℂ} {x : ℝ} :
    SatisfiesTraceSystem a f_hat T₀ tildeN₀ x ↔
      x ≠ 0 ∧
        HasDerivAt T₀ (traceTangentRHS a f_hat x (tildeN₀ x)) x ∧
        HasDerivAt tildeN₀ (traceNormalRHS a f_hat x (T₀ x)) x := Iff.rfl

/-- At $x \neq 0$, `SatisfiesTraceSystem` is equivalent to `SatisfiesHasimotoSpaceSystem` with
curvature `traceCurvatureCoeff a f_hat`. -/
lemma satisfiesTraceSystem_iff_satisfiesHasimotoSpaceSystem (a : ℝ) (f_hat : ℝ → ℂ)
    (T₀ : ℝ → Fin 3 → ℝ) (tildeN₀ : ℝ → Fin 3 → ℂ) {x : ℝ} (hx : x ≠ 0) :
    SatisfiesTraceSystem a f_hat T₀ tildeN₀ x ↔
      SatisfiesHasimotoSpaceSystem (traceCurvatureCoeff a f_hat) T₀ tildeN₀ x := by
  simp only [satisfiesTraceSystem_iff, satisfiesHasimotoSpaceSystem_iff,
    traceTangentRHS_eq_tangentSpaceRHS, traceNormalRHS_eq_normalSpaceRHS, and_iff_right hx]

end HasimotoAndFlows

end VortexFilament

end
