module

public import PaperLib.Analysis.Normed.BilinearTensor.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.HadamardProduct

/-!
# Hilbert Tensor Operator-Norm Multiplicativity and the Matrix Vectorization Isometry

This module establishes two foundational Hilbert-space and matrix-analysis results over any
`RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$):

1. **Multiplicativity of the operator norm on algebraic inner-product tensor products**
   (Kadison & Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. I, Prop. 2.6.12):
   for bounded linear maps $f \colon E \to F$ and $g \colon G \to H$ between inner product spaces,
   $\|f \otimes g\| = \|f\|\,\|g\|$, without completeness or finite-dimensionality assumptions,
   together with isometric operator-norm preservation for $f \otimes \mathrm{id}_G$ and
   $\mathrm{id}_E \otimes g$ on nontrivial factors.
2. **Column-vectorization Hilbert–Schmidt isometry and Magnus–Neudecker Kronecker intertwining**
   (Magnus & Neudecker, *Matrix Differential Calculus with Applications in Statistics and
   Econometrics*, Ch. 2; Horn & Johnson, *Topics in Matrix Analysis*, §4.3):
   column-stacking `Matrix.vec` defines a linear isometric equivalence
   `PaperLib.Matrix.vecLinearIsometryEquiv : Matrix m n 𝕜 ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (n × m)` from
   the Frobenius Hilbert space of $m \times n$ matrices onto $\ell^2(n \times m, \mathbb{K})$
   intertwining the two-sided multiplication operator
   `PaperLib.Matrix.mulLeftRightCLM P Q : R ↦ P * R * Q` with $Q^{\mathsf{T}} \otimes P$, yielding
   its Hilbert–Schmidt adjoint $S \mapsto P^* S Q^*$ and exact operator norm
   $\|R \mapsto P R Q\|_{\mathrm{F} \to \mathrm{F}} = \|P\|_{2 \to 2}\,\|Q\|_{2 \to 2}$.

## Main definitions

* `PaperLib.Matrix.vecLinearIsometryEquiv`: column-stacking linear isometric equivalence from
  Frobenius `Matrix m n 𝕜` to `EuclideanSpace 𝕜 (n × m)`.
* `PaperLib.Matrix.mulLeftRightCLM`: continuous two-sided multiplication operator `R ↦ P * R * Q`.

## Main results

* `PaperLib.TensorProduct.nnnorm_mapL`, `PaperLib.ContinuousLinearMap.nnnorm_rTensor`,
  `PaperLib.ContinuousLinearMap.nnnorm_lTensor`: `ℝ≥0` operator-norm multiplicativity on
  inner-product tensor products.
* `PaperLib.Matrix.vecLinearIsometryEquiv_conj_mulLeftRightCLM`,
  `PaperLib.Matrix.inner_mulLeftRightCLM`,
  `PaperLib.Matrix.adjoint_vecLinearIsometryEquiv_conj_mulLeftRightCLM`,
  `PaperLib.Matrix.norm_mulLeftRightCLM`,
  `PaperLib.Matrix.norm_mulLeftRightCLM_eq_toEuclideanCLM`,
  `PaperLib.Matrix.norm_mulLeftRightCLM_one_right`,
  `PaperLib.Matrix.norm_mulLeftRightCLM_one_left`: Magnus–Neudecker Kronecker intertwining,
  Hilbert–Schmidt adjoint, and exact operator norm.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge Univ. Press, 1991,
  DOI `10.1017/cbo9780511840371`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge Univ. Press, 1985,
  DOI `10.1017/cbo9780511810817`.
* A. J. Laub, *Matrix Analysis for Scientists and Engineers*, SIAM, 2004,
  DOI `10.1137/1.9780898717907`.
-/

public section

open scoped TensorProduct

/-! ### Multiplicativity of the Operator Norm on Inner-Product Tensor Products -/

section TensorOperatorNorm

variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

namespace PaperLib.TensorProduct

/-- Nonnegative real operator-norm multiplicativity `‖TensorProduct.mapL f g‖₊ = ‖f‖₊ * ‖g‖₊`
for bounded linear maps between inner product spaces. -/
theorem nnnorm_mapL (f : E →L[𝕜] F) (g : G →L[𝕜] H) :
    ‖_root_.TensorProduct.mapL f g‖₊ = ‖f‖₊ * ‖g‖₊ :=
  Subtype.ext <| _root_.TensorProduct.norm_mapL f g

end PaperLib.TensorProduct

namespace PaperLib.ContinuousLinearMap

/-- Nonnegative real operator-norm identity `‖f.rTensor G‖₊ = ‖f‖₊` for nontrivial `G`. -/
theorem nnnorm_rTensor [Nontrivial G] (f : E →L[𝕜] F) : ‖f.rTensor G‖₊ = ‖f‖₊ :=
  Subtype.ext <| _root_.ContinuousLinearMap.norm_rTensor f

/-- Nonnegative real operator-norm identity `‖g.lTensor E‖₊ = ‖g‖₊` for nontrivial `E`. -/
theorem nnnorm_lTensor [Nontrivial E] (g : G →L[𝕜] H) : ‖g.lTensor E‖₊ = ‖g‖₊ :=
  Subtype.ext <| _root_.ContinuousLinearMap.norm_lTensor g

end PaperLib.ContinuousLinearMap

end TensorOperatorNorm

/-! ### Column-Vectorization Isometry and Magnus–Neudecker Kronecker Representation -/

namespace PaperLib.Matrix

open _root_.Matrix

section L2KroneckerHelper

open scoped _root_.Matrix _root_.Matrix.Norms.L2Operator Kronecker

private lemma opNorm_toEuclideanLin_kronecker_transpose
    {𝕜 l m n p : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (P : Matrix l m 𝕜) (Q : Matrix n p 𝕜) :
    ‖(toEuclideanLin (𝕜 := 𝕜) (m := p × l) (n := n × m)).trans
      LinearMap.toContinuousLinearMap (Qᵀ ⊗ₖ P)‖ =
      ‖(toEuclideanLin (𝕜 := 𝕜) (m := l) (n := m)).trans
        LinearMap.toContinuousLinearMap P‖ *
      ‖(toEuclideanLin (𝕜 := 𝕜) (m := n) (n := p)).trans
        LinearMap.toContinuousLinearMap Q‖ := by
  simp only [← l2_opNorm_def]
  rw [l2_opNorm_kronecker, l2_opNorm_transpose, mul_comm]

end L2KroneckerHelper

section FrobeniusBimodule

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius PaperLib.Matrix.Norms.Frobenius
  Kronecker InnerProductSpace

section VecIsometry

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private noncomputable def vecLinearEquiv :
    Matrix m n 𝕜 ≃ₗ[𝕜] EuclideanSpace 𝕜 (n × m) where
  toFun X := WithLp.toLp 2 X.vec
  invFun v := _root_.Matrix.of fun i j ↦ v.ofLp (j, i)
  left_inv X := by ext i j; rfl
  right_inv v := by ext ⟨j, i⟩; rfl
  map_add' X Y := by ext ⟨j, i⟩; rfl
  map_smul' c X := by ext ⟨j, i⟩; rfl

private lemma inner_vecLinearEquiv (X Y : Matrix m n 𝕜) :
    ⟪vecLinearEquiv X, vecLinearEquiv Y⟫_𝕜 = ⟪X, Y⟫_𝕜 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, ← star_vec_dotProduct_vec]
  simp only [vecLinearEquiv, LinearEquiv.coe_mk, PiLp.inner_apply, dotProduct,
    RCLike.inner_apply', RCLike.star_def, Pi.star_apply]
  rfl

/-- The column-stacking linear isometric equivalence identifying the Frobenius Hilbert space
`Matrix m n 𝕜` with `EuclideanSpace 𝕜 (n × m)` via `X ↦ WithLp.toLp 2 X.vec`. -/
noncomputable def vecLinearIsometryEquiv :
    Matrix m n 𝕜 ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (n × m) where
  toLinearEquiv := vecLinearEquiv
  norm_map' X := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜), inner_vecLinearEquiv]

/-- Definitional characterization of `PaperLib.Matrix.vecLinearIsometryEquiv`. -/
theorem vecLinearIsometryEquiv_def (X : Matrix m n 𝕜) :
    vecLinearIsometryEquiv X = WithLp.toLp 2 X.vec := by rfl

/-- Underlying function characterization `(vecLinearIsometryEquiv X).ofLp = X.vec`. -/
@[simp]
theorem ofLp_vecLinearIsometryEquiv (X : Matrix m n 𝕜) :
    (vecLinearIsometryEquiv X).ofLp = X.vec := by rfl

/-- Coordinatewise evaluation of `PaperLib.Matrix.vecLinearIsometryEquiv`. -/
theorem vecLinearIsometryEquiv_apply (X : Matrix m n 𝕜) (p : n × m) :
    vecLinearIsometryEquiv X p = X p.2 p.1 := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.vecLinearIsometryEquiv.symm`. -/
@[simp]
theorem vecLinearIsometryEquiv_symm_apply (v : EuclideanSpace 𝕜 (n × m)) (i : m) (j : n) :
    vecLinearIsometryEquiv.symm v i j = v (j, i) := by rfl

private lemma inner_vecLinearIsometryEquiv (X Y : Matrix m n 𝕜) :
    ⟪vecLinearIsometryEquiv X, vecLinearIsometryEquiv Y⟫_𝕜 = ⟪X, Y⟫_𝕜 :=
  inner_vecLinearEquiv X Y

end VecIsometry

section MulLeftRight

variable {𝕜 l m n p : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] [Fintype p]

/-- Continuous linear map on Frobenius matrix spaces sending `R : Matrix m n 𝕜` to `P * R * Q`. -/
noncomputable def mulLeftRightCLM (P : Matrix l m 𝕜) (Q : Matrix n p 𝕜) :
    Matrix m n 𝕜 →L[𝕜] Matrix l p 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun R ↦ P * R * Q
      map_add' := fun R₁ R₂ ↦ by rw [_root_.Matrix.mul_add, _root_.Matrix.add_mul]
      map_smul' := fun c R ↦ by simp [_root_.Matrix.mul_smul, _root_.Matrix.smul_mul] }
    (‖P‖ * ‖Q‖)
    fun R ↦ by
      calc
        ‖P * R * Q‖ ≤ ‖P * R‖ * ‖Q‖ := frobenius_norm_mul (P * R) Q
        _ ≤ (‖P‖ * ‖R‖) * ‖Q‖ :=
          mul_le_mul_of_nonneg_right (frobenius_norm_mul P R) (norm_nonneg Q)
        _ = ‖P‖ * ‖Q‖ * ‖R‖ := by ring

/-- Definitional expansion of `PaperLib.Matrix.mulLeftRightCLM`. -/
theorem mulLeftRightCLM_def (P : Matrix l m 𝕜) (Q : Matrix n p 𝕜) :
    mulLeftRightCLM P Q =
      LinearMap.mkContinuous
        { toFun := fun R ↦ P * R * Q
          map_add' := fun R₁ R₂ ↦ by rw [_root_.Matrix.mul_add, _root_.Matrix.add_mul]
          map_smul' := fun c R ↦ by simp [_root_.Matrix.mul_smul, _root_.Matrix.smul_mul] }
        (‖P‖ * ‖Q‖)
        (fun R ↦ (frobenius_norm_mul (P * R) Q).trans <|
          (mul_le_mul_of_nonneg_right (frobenius_norm_mul P R) (norm_nonneg Q)).trans_eq
            (by ring)) := by rfl

/-- Evaluation of `PaperLib.Matrix.mulLeftRightCLM`: `mulLeftRightCLM P Q R = P * R * Q`. -/
@[simp]
theorem mulLeftRightCLM_apply (P : Matrix l m 𝕜) (Q : Matrix n p 𝕜) (R : Matrix m n 𝕜) :
    mulLeftRightCLM P Q R = P * R * Q := by rfl

/-- Additivity of `PaperLib.Matrix.mulLeftRightCLM` in the left factor `P`. -/
theorem mulLeftRightCLM_add_left (P₁ P₂ : Matrix l m 𝕜) (Q : Matrix n p 𝕜) :
    mulLeftRightCLM (P₁ + P₂) Q = mulLeftRightCLM P₁ Q + mulLeftRightCLM P₂ Q := by
  ext R i j
  simp [_root_.Matrix.add_mul]

/-- Additivity of `PaperLib.Matrix.mulLeftRightCLM` in the right factor `Q`. -/
theorem mulLeftRightCLM_add_right (P : Matrix l m 𝕜) (Q₁ Q₂ : Matrix n p 𝕜) :
    mulLeftRightCLM P (Q₁ + Q₂) = mulLeftRightCLM P Q₁ + mulLeftRightCLM P Q₂ := by
  ext R i j
  simp [_root_.Matrix.mul_add]

/-- Scalar linearity of `PaperLib.Matrix.mulLeftRightCLM` in the left factor `P`. -/
theorem mulLeftRightCLM_smul_left (c : 𝕜) (P : Matrix l m 𝕜) (Q : Matrix n p 𝕜) :
    mulLeftRightCLM (c • P) Q = c • mulLeftRightCLM P Q := by
  ext R i j
  simp

/-- Scalar linearity of `PaperLib.Matrix.mulLeftRightCLM` in the right factor `Q`. -/
theorem mulLeftRightCLM_smul_right (c : 𝕜) (P : Matrix l m 𝕜) (Q : Matrix n p 𝕜) :
    mulLeftRightCLM P (c • Q) = c • mulLeftRightCLM P Q := by
  ext R i j
  simp

/-- Left annihilation `mulLeftRightCLM 0 Q = 0`. -/
@[simp]
theorem mulLeftRightCLM_zero_left (Q : Matrix n p 𝕜) :
    mulLeftRightCLM (0 : Matrix l m 𝕜) Q = 0 := by
  ext R i j
  simp

/-- Right annihilation `mulLeftRightCLM P 0 = 0`. -/
@[simp]
theorem mulLeftRightCLM_zero_right (P : Matrix l m 𝕜) :
    mulLeftRightCLM P (0 : Matrix n p 𝕜) = 0 := by
  ext R i j
  simp

/-- Two-sided identity `mulLeftRightCLM 1 1 = ContinuousLinearMap.id 𝕜 (Matrix m n 𝕜)`. -/
@[simp]
theorem mulLeftRightCLM_one_one [DecidableEq m] [DecidableEq n] :
    mulLeftRightCLM (1 : Matrix m m 𝕜) (1 : Matrix n n 𝕜) =
      ContinuousLinearMap.id 𝕜 (Matrix m n 𝕜) := by
  ext R i j
  simp

/-- Composition law for two-sided matrix multiplication operators:
`(mulLeftRightCLM P₁ Q₁).comp (mulLeftRightCLM P₂ Q₂) = mulLeftRightCLM (P₁ * P₂) (Q₂ * Q₁)`. -/
theorem mulLeftRightCLM_comp {k q : Type*} [Fintype k] [Fintype q]
    (P₁ : Matrix k l 𝕜) (Q₁ : Matrix p q 𝕜) (P₂ : Matrix l m 𝕜) (Q₂ : Matrix n p 𝕜) :
    (mulLeftRightCLM P₁ Q₁).comp (mulLeftRightCLM P₂ Q₂) =
      mulLeftRightCLM (P₁ * P₂) (Q₂ * Q₁) := by
  ext R i j
  simp [_root_.Matrix.mul_assoc]

/-- **Magnus–Neudecker Kronecker intertwining identity**: conjugating `mulLeftRightCLM P Q` by the
column-vectorization Hilbert–Schmidt isometry `vecLinearIsometryEquiv` yields the Euclidean
Kronecker operator `Qᵀ ⊗ₖ P`. -/
theorem vecLinearIsometryEquiv_conj_mulLeftRightCLM [DecidableEq m] [DecidableEq n]
    (P : Matrix l m 𝕜) (Q : Matrix n p 𝕜) :
    (vecLinearIsometryEquiv (𝕜 := 𝕜) (m := l) (n := p)).toContinuousLinearMap ∘L
      mulLeftRightCLM P Q ∘L
      (vecLinearIsometryEquiv (𝕜 := 𝕜) (m := m) (n := n)).symm.toContinuousLinearMap =
      (toEuclideanLin (𝕜 := 𝕜) (m := p × l) (n := n × m)).trans
        LinearMap.toContinuousLinearMap (Qᵀ ⊗ₖ P) := by
  ext v ⟨j, i⟩
  let X : Matrix m n 𝕜 := (vecLinearIsometryEquiv (𝕜 := 𝕜) (m := m) (n := n)).symm v
  have hXvec : X.vec = v.ofLp := by
    have h := congrArg WithLp.ofLp
      ((vecLinearIsometryEquiv (𝕜 := 𝕜) (m := m) (n := n)).apply_symm_apply v)
    simpa only [ofLp_vecLinearIsometryEquiv] using h
  have hkron : (P * X * Q).vec = (Qᵀ ⊗ₖ P) *ᵥ v.ofLp := by
    have h := (kronecker_mulVec_vec P X Qᵀ).symm
    rwa [transpose_transpose, hXvec] at h
  simp only [ContinuousLinearMap.comp_apply, LinearEquiv.trans_apply,
    LinearMap.coe_toContinuousLinearMap', mulLeftRightCLM_apply, toLpLin_apply, WithLp.ofLp_toLp]
  exact congrFun ((ofLp_vecLinearIsometryEquiv (P * X * Q)).trans hkron) (j, i)

/-- With respect to the Frobenius inner product, `mulLeftRightCLM Pᴴ Qᴴ` is the Hilbert–Schmidt
formal adjoint of `mulLeftRightCLM P Q`:
`⟪mulLeftRightCLM P Q R, S⟫_𝕜 = ⟪R, mulLeftRightCLM Pᴴ Qᴴ S⟫_𝕜`. -/
theorem inner_mulLeftRightCLM (P : Matrix l m 𝕜) (Q : Matrix n p 𝕜)
    (R : Matrix m n 𝕜) (S : Matrix l p 𝕜) :
    ⟪mulLeftRightCLM P Q R, S⟫_𝕜 = ⟪R, mulLeftRightCLM Pᴴ Qᴴ S⟫_𝕜 := by
  simp only [mulLeftRightCLM_apply, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_mul]
  calc
    (Qᴴ * (Rᴴ * Pᴴ) * S).trace = (Qᴴ * (Rᴴ * Pᴴ * S)).trace := by
      simp only [_root_.Matrix.mul_assoc]
    _ = (Rᴴ * Pᴴ * S * Qᴴ).trace := trace_mul_comm Qᴴ (Rᴴ * Pᴴ * S)
    _ = (Rᴴ * (Pᴴ * S * Qᴴ)).trace := by simp only [_root_.Matrix.mul_assoc]

/-- Hilbert–Schmidt adjoint formula on vectorized coordinates: the `ContinuousLinearMap.adjoint`
of `vecLinearIsometryEquiv ∘L mulLeftRightCLM P Q ∘L vecLinearIsometryEquiv.symm` equals the
vectorized conjugation of `mulLeftRightCLM Pᴴ Qᴴ`. -/
theorem adjoint_vecLinearIsometryEquiv_conj_mulLeftRightCLM
    (P : Matrix l m 𝕜) (Q : Matrix n p 𝕜) :
    ContinuousLinearMap.adjoint
      ((vecLinearIsometryEquiv (𝕜 := 𝕜) (m := l) (n := p)).toContinuousLinearMap ∘L
        mulLeftRightCLM P Q ∘L
        (vecLinearIsometryEquiv (𝕜 := 𝕜) (m := m) (n := n)).symm.toContinuousLinearMap) =
      (vecLinearIsometryEquiv (𝕜 := 𝕜) (m := m) (n := n)).toContinuousLinearMap ∘L
        mulLeftRightCLM Pᴴ Qᴴ ∘L
        (vecLinearIsometryEquiv (𝕜 := 𝕜) (m := l) (n := p)).symm.toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  rw [← (vecLinearIsometryEquiv (𝕜 := 𝕜) (m := m) (n := n)).apply_symm_apply y,
    inner_vecLinearIsometryEquiv, LinearIsometryEquiv.symm_apply_apply]
  have h : ⟪mulLeftRightCLM Pᴴ Qᴴ (vecLinearIsometryEquiv.symm x),
      vecLinearIsometryEquiv.symm y⟫_𝕜 =
      ⟪vecLinearIsometryEquiv.symm x, mulLeftRightCLM P Q (vecLinearIsometryEquiv.symm y)⟫_𝕜 := by
    simpa only [conjTranspose_conjTranspose] using
      inner_mulLeftRightCLM Pᴴ Qᴴ
        (vecLinearIsometryEquiv.symm x) (vecLinearIsometryEquiv.symm y)
  rw [h, ← inner_vecLinearIsometryEquiv, LinearIsometryEquiv.apply_symm_apply]

private lemma opNorm_conj_linearIsometryEquiv_le
    {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [FiniteDimensional 𝕜 E₂]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    (u₁ : E₁ ≃ₗᵢ[𝕜] F₁) (u₂ : E₂ ≃ₗᵢ[𝕜] F₂) (S : E₁ →L[𝕜] E₂) :
    ‖u₂.toContinuousLinearMap ∘L S ∘L u₁.symm.toContinuousLinearMap‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun y ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, u₂.norm_map]
  exact (S.le_opNorm (u₁.symm y)).trans_eq (by rw [u₁.symm.norm_map])

private lemma opNorm_conj_linearIsometryEquiv
    {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [FiniteDimensional 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [FiniteDimensional 𝕜 E₂]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
    (e₁ : E₁ ≃ₗᵢ[𝕜] F₁) (e₂ : E₂ ≃ₗᵢ[𝕜] F₂) (T : E₁ →L[𝕜] E₂) :
    ‖e₂.toContinuousLinearMap ∘L T ∘L e₁.symm.toContinuousLinearMap‖ = ‖T‖ := by
  refine le_antisymm (opNorm_conj_linearIsometryEquiv_le e₁ e₂ T) ?_
  have hinv : e₂.symm.toContinuousLinearMap ∘L
      (e₂.toContinuousLinearMap ∘L T ∘L e₁.symm.toContinuousLinearMap) ∘L
      e₁.symm.symm.toContinuousLinearMap = T := by
    ext x
    simp
  simpa only [hinv] using opNorm_conj_linearIsometryEquiv_le e₁.symm e₂.symm
    (e₂.toContinuousLinearMap ∘L T ∘L e₁.symm.toContinuousLinearMap)

/-- **Exact Hilbert–Schmidt operator norm of two-sided matrix multiplication**: for rectangular
matrices $P \in M_{l \times m}(\mathbb{K})$ and $Q \in M_{n \times p}(\mathbb{K})$, the operator
norm of `mulLeftRightCLM P Q` between Frobenius spaces equals the product of the Euclidean
spectral norms $\|P\|_{2 \to 2}\,\|Q\|_{2 \to 2}$. -/
theorem norm_mulLeftRightCLM [DecidableEq m] [DecidableEq p]
    (P : Matrix l m 𝕜) (Q : Matrix n p 𝕜) :
    ‖mulLeftRightCLM P Q‖ =
      ‖(toEuclideanLin (𝕜 := 𝕜) (m := l) (n := m)).trans LinearMap.toContinuousLinearMap P‖ *
      ‖(toEuclideanLin (𝕜 := 𝕜) (m := n) (n := p)).trans LinearMap.toContinuousLinearMap Q‖ := by
  classical
  have h1 : ‖(vecLinearIsometryEquiv (𝕜 := 𝕜) (m := l) (n := p)).toContinuousLinearMap ∘L
      mulLeftRightCLM P Q ∘L
      (vecLinearIsometryEquiv (𝕜 := 𝕜) (m := m) (n := n)).symm.toContinuousLinearMap‖ =
      ‖mulLeftRightCLM P Q‖ :=
    opNorm_conj_linearIsometryEquiv
      (vecLinearIsometryEquiv (𝕜 := 𝕜) (m := m) (n := n))
      (vecLinearIsometryEquiv (𝕜 := 𝕜) (m := l) (n := p))
      (mulLeftRightCLM P Q)
  rw [← h1, vecLinearIsometryEquiv_conj_mulLeftRightCLM,
    opNorm_toEuclideanLin_kronecker_transpose]

/-- For square matrices $P \in M_{m \times m}(\mathbb{K})$ and $Q \in M_{n \times n}(\mathbb{K})$,
the Frobenius operator norm of `mulLeftRightCLM P Q` equals
`‖toEuclideanCLM (𝕜 := 𝕜) (n := m) P‖ * ‖toEuclideanCLM (𝕜 := 𝕜) (n := n) Q‖`. -/
theorem norm_mulLeftRightCLM_eq_toEuclideanCLM [DecidableEq m] [DecidableEq n]
    (P : Matrix m m 𝕜) (Q : Matrix n n 𝕜) :
    ‖mulLeftRightCLM P Q‖ =
      ‖toEuclideanCLM (𝕜 := 𝕜) (n := m) P‖ * ‖toEuclideanCLM (𝕜 := 𝕜) (n := n) Q‖ :=
  norm_mulLeftRightCLM P Q

/-- Left-multiplication operator norm on nonempty right index sets:
`‖mulLeftRightCLM P (1 : Matrix n n 𝕜)‖ = ‖toEuclideanCLM (𝕜 := 𝕜) (n := m) P‖`. -/
theorem norm_mulLeftRightCLM_one_right [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : Matrix m m 𝕜) :
    ‖mulLeftRightCLM P (1 : Matrix n n 𝕜)‖ = ‖toEuclideanCLM (𝕜 := 𝕜) (n := m) P‖ := by
  have : Nontrivial (EuclideanSpace 𝕜 n) := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    exact ⟨PiLp.single 2 j₀ (1 : 𝕜), 0, fun h ↦
      (one_ne_zero (α := 𝕜)) (by simpa using congrArg (· j₀) h)⟩
  rw [norm_mulLeftRightCLM_eq_toEuclideanCLM, map_one (toEuclideanCLM (𝕜 := 𝕜) (n := n)),
    norm_one, mul_one]

/-- Right-multiplication operator norm on nonempty left index sets:
`‖mulLeftRightCLM (1 : Matrix m m 𝕜) Q‖ = ‖toEuclideanCLM (𝕜 := 𝕜) (n := n) Q‖`. -/
theorem norm_mulLeftRightCLM_one_left [DecidableEq m] [DecidableEq n] [Nonempty m]
    (Q : Matrix n n 𝕜) :
    ‖mulLeftRightCLM (1 : Matrix m m 𝕜) Q‖ = ‖toEuclideanCLM (𝕜 := 𝕜) (n := n) Q‖ := by
  have : Nontrivial (EuclideanSpace 𝕜 m) := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    exact ⟨PiLp.single 2 i₀ (1 : 𝕜), 0, fun h ↦
      (one_ne_zero (α := 𝕜)) (by simpa using congrArg (· i₀) h)⟩
  rw [norm_mulLeftRightCLM_eq_toEuclideanCLM, map_one (toEuclideanCLM (𝕜 := 𝕜) (n := m)),
    norm_one, one_mul]

end MulLeftRight

/-! ### Concrete `Fin 2` Complex Non-Vacuity and Strict Separation Witness -/

section Witness

private lemma l2_opNorm_toEuclideanCLM_diagonal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (v : n → 𝕜) :
    ‖toEuclideanCLM (𝕜 := 𝕜) (n := n) (diagonal v)‖ = ‖v‖ :=
  l2_opNorm_diagonal v

/-- Concrete $2 \times 2$ complex non-vacuity and strict separation witness: for the distinct
diagonal matrices $P = \mathrm{diag}(2, 1)$ and $Q = \mathrm{diag}(1, 3 i)$ in
$M_{2 \times 2}(\mathbb{C})$, the Frobenius bimodule operator `mulLeftRightCLM P Q` has exact
operator norm $6$, strictly below the naive Frobenius product
$\|P\|_{\mathrm{F}}\,\|Q\|_{\mathrm{F}} = \sqrt{50}$. -/
private theorem norm_mulLeftRightCLM_fin_two_witness :
    let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), 1]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 3 * Complex.I]
    P ≠ Q ∧ ‖mulLeftRightCLM P Q‖ = 6 ∧ ‖mulLeftRightCLM P Q‖ < ‖P‖ * ‖Q‖ := by
  dsimp only
  set P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), 1]
  set Q : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 3 * Complex.I]
  have hP_ne_Q : P ≠ Q := by
    intro h
    have h00 : P 0 0 = Q 0 0 := congrFun (congrFun h 0) 0
    simp [P, Q] at h00
  have hvP : ‖![(2 : ℂ), 1]‖ = 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(2 : ℂ), 1] 0
  have hvQ : ‖![(1 : ℂ), 3 * Complex.I]‖ = 3 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp
    · simpa using norm_le_pi_norm ![(1 : ℂ), 3 * Complex.I] 1
  have hnorm : ‖mulLeftRightCLM P Q‖ = 6 := by
    rw [norm_mulLeftRightCLM_eq_toEuclideanCLM, l2_opNorm_toEuclideanCLM_diagonal,
      l2_opNorm_toEuclideanCLM_diagonal, hvP, hvQ]
    norm_num
  have hP_sq : ‖P‖ ^ 2 = 5 := by
    rw [frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [P]
    norm_num
  have hQ_sq : ‖Q‖ ^ 2 = 10 := by
    rw [frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Q]
    norm_num
  have hlt : ‖mulLeftRightCLM P Q‖ < ‖P‖ * ‖Q‖ := by
    rw [hnorm]
    have hPQ_nonneg : 0 ≤ ‖P‖ * ‖Q‖ := mul_nonneg (norm_nonneg P) (norm_nonneg Q)
    nlinarith [sq_nonneg (‖P‖ * ‖Q‖ - 6),
      show (‖P‖ * ‖Q‖) ^ 2 = 50 by rw [mul_pow, hP_sq, hQ_sq]; norm_num]
  exact ⟨hP_ne_Q, hnorm, hlt⟩

end Witness

end FrobeniusBimodule

end PaperLib.Matrix
