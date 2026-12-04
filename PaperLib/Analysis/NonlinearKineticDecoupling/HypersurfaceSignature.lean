module

public import PaperLib.Analysis.NonlinearKineticDecoupling.CurvedHypersurface
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Matrix.PosDef

/-!
# Pinched Hessian Signature, Inertia Bounds, and Signature-Zero Decoupling

Standard Lean axioms spectral inertia and unit-cube Hessian signature infrastructure for
Bourgain–Demeter
decoupling on curved hypersurface graphs $\{(x, \varphi(x)) : x \in [-1, 1]^m\}$: symmetrized
matrix eigenvalues, positive and negative eigenvalue counts, unordered inertia index
$\sigma(H) = \min(\#\{\gamma_i < 0\}, \#\{\gamma_i > 0\}) \le \lfloor m / 2 \rfloor$, diagonal
matrix spectrum and sign counts, the unit-cube pinched Hessian signature predicate
`HasPinchedHessianSignatureOnUnitCube`, quantitative Gaussian curvature and signature-zero
definiteness consequences (deducing `bourgainDemeter_signature_hypersurface_l2_zero` under standard
Lean axioms),
and the model signature-$(m - k, k)$ hyperboloid together with null-ray vanishing and flat-phase
sharpness refutation.

## Main declarations

* Symmetrized matrix spectrum and unordered inertia index:
  `MeasureTheory.hypersurfaceSymmPart`, `MeasureTheory.hypersurfaceSymmPart_def`,
  `MeasureTheory.hypersurfaceSymmPart_apply`, `MeasureTheory.isSymm_hypersurfaceSymmPart`,
  `MeasureTheory.hypersurfaceSymmPart_eq_self`, `MeasureTheory.hypersurfaceSymmPart_neg`,
  `MeasureTheory.hypersurfaceSymmPart_smul`, `MeasureTheory.hypersurfaceSymmPart_diagonal`,
  `MeasureTheory.hypersurfaceSymmEigenvalues`, `MeasureTheory.hypersurfaceSymmEigenvalues_def`,
  `MeasureTheory.hypersurfaceSymmEigenvalues_eq_of_isSymm`,
  `MeasureTheory.det_eq_prod_hypersurfaceSymmEigenvalues`,
  `MeasureTheory.trace_eq_sum_hypersurfaceSymmEigenvalues`,
  `MeasureTheory.hypersurfaceNumNegEigenvalues`, `MeasureTheory.hypersurfaceNumNegEigenvalues_def`,
  `MeasureTheory.hypersurfaceNumPosEigenvalues`, `MeasureTheory.hypersurfaceNumPosEigenvalues_def`,
  `MeasureTheory.hypersurfaceSignature`, `MeasureTheory.hypersurfaceSignature_def`,
  `MeasureTheory.hypersurfaceNumNegEigenvalues_add_hypersurfaceNumPosEigenvalues_le`,
  `MeasureTheory.two_mul_hypersurfaceSignature_le`,
  `MeasureTheory.exists_hypersurfaceSymmEigenvalues_smul_eq`,
  `MeasureTheory.exists_hypersurfaceSymmEigenvalues_neg_eq`,
  `MeasureTheory.hypersurfaceNumNegEigenvalues_neg`,
  `MeasureTheory.hypersurfaceNumPosEigenvalues_neg`,
  `MeasureTheory.hypersurfaceSignature_neg`,
  `MeasureTheory.hypersurfaceNumNegEigenvalues_smul_of_pos`,
  `MeasureTheory.hypersurfaceNumPosEigenvalues_smul_of_pos`,
  `MeasureTheory.hypersurfaceSignature_smul_of_pos`,
  `MeasureTheory.exists_hypersurfaceSymmEigenvalues_diagonal_eq`,
  `MeasureTheory.hypersurfaceNumPosEigenvalues_diagonal`,
  `MeasureTheory.hypersurfaceNumNegEigenvalues_diagonal`,
  `MeasureTheory.hypersurfaceSignature_diagonal`,
  `MeasureTheory.hypersurfaceSymmEigenvalues_zero`.
* Unit-cube pinched Hessian signature predicate:
  `MeasureTheory.HasPinchedHessianSignatureOnUnitCube`,
  `MeasureTheory.hasPinchedHessianSignatureOnUnitCube_def`,
  `MeasureTheory.hasPinchedHessianSignatureOnUnitCube_iff`,
  `MeasureTheory.hasPinchedHessianSignatureOnUnitCube_congr`,
  `MeasureTheory.HasPinchedHessianSignatureOnUnitCube.two_mul_le`,
  `MeasureTheory.HasPinchedHessianSignatureOnUnitCube.mono_bounds`.
* Geometric consequences and signature-zero $\ell^2(L^p)$ decoupling:
  `MeasureTheory.HasPinchedHessianSignatureOnUnitCube.hasNonzeroGaussianCurvatureOnUnitCube`,
  `MeasureTheory.HasPinchedHessianSignatureOnUnitCube.hasDefiniteHessianOnUnitCube_of_zero`,
  `MeasureTheory.bourgainDemeter_signature_hypersurface_l2_zero`.
* Model signature-$(m - k, k)$ hyperboloid and flat counterexample:
  `MeasureTheory.hypersurfaceModelHyperboloid`, `MeasureTheory.hypersurfaceModelHyperboloid_def`,
  `MeasureTheory.hypersurfaceModelHyperboloid_apply`,
  `MeasureTheory.hypersurfaceModelHyperboloid_eq_zero_of_null`,
  `MeasureTheory.hypersurfaceHessianMatrix_modelHyperboloid`,
  `MeasureTheory.hasBoundedC3NormOnUnitCube_modelHyperboloid`,
  `MeasureTheory.hasPinchedHessianSignatureOnUnitCube_modelHyperboloid`,
  `MeasureTheory.not_hasPinchedHessianSignatureOnUnitCube_zero`.
-/

@[expose] public section

namespace MeasureTheory

/-! ### Symmetrized Matrix Spectrum and Unordered Inertia Index -/

section SymmetrizedMatrixSpectrum

open Matrix

/-- The symmetric part $\frac{1}{2}(H + H^T)$ of a real $m \times m$ matrix $H$. -/
noncomputable def hypersurfaceSymmPart {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (H + Hᵀ)

/-- Definitional unfolding of `hypersurfaceSymmPart`. -/
lemma hypersurfaceSymmPart_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceSymmPart H = (1 / 2 : ℝ) • (H + Hᵀ) := rfl

/-- Entrywise evaluation of `hypersurfaceSymmPart`. -/
@[simp, grind =]
lemma hypersurfaceSymmPart_apply {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    hypersurfaceSymmPart H i j = (1 / 2 : ℝ) * (H i j + H j i) := rfl

/-- The symmetric part `hypersurfaceSymmPart H` of any real $m \times m$ matrix $H$ is symmetric. -/
theorem isSymm_hypersurfaceSymmPart {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (hypersurfaceSymmPart H).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [hypersurfaceSymmPart_apply, add_comm]

/-- Every symmetric real $m \times m$ matrix equals its own symmetric part. -/
theorem hypersurfaceSymmPart_eq_self {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsSymm) :
    hypersurfaceSymmPart H = H := by
  ext i j; simp only [hypersurfaceSymmPart_apply, hH.apply j i]; ring

/-- Negation commutes with `hypersurfaceSymmPart`. -/
@[simp]
lemma hypersurfaceSymmPart_neg {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceSymmPart (-H) = -hypersurfaceSymmPart H := by
  ext i j; simp only [hypersurfaceSymmPart_apply, Matrix.neg_apply]; ring

/-- Real scalar multiplication commutes with `hypersurfaceSymmPart`. -/
@[simp]
lemma hypersurfaceSymmPart_smul {m : ℕ} (c : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceSymmPart (c • H) = c • hypersurfaceSymmPart H := by
  ext i j; simp only [hypersurfaceSymmPart_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- The symmetric part of any diagonal matrix `Matrix.diagonal d` is `Matrix.diagonal d`. -/
@[simp]
lemma hypersurfaceSymmPart_diagonal {m : ℕ} (d : Fin m → ℝ) :
    hypersurfaceSymmPart (Matrix.diagonal d) = Matrix.diagonal d :=
  hypersurfaceSymmPart_eq_self (Matrix.isSymm_diagonal d)

/-- Real eigenvalues of `hypersurfaceSymmPart H`, extracted via the spectral theorem for real
symmetric matrices. -/
noncomputable def hypersurfaceSymmEigenvalues {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) : Fin m → ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr (isSymm_hypersurfaceSymmPart H)).eigenvalues

/-- Definitional unfolding of `hypersurfaceSymmEigenvalues`. -/
lemma hypersurfaceSymmEigenvalues_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceSymmEigenvalues H =
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_hypersurfaceSymmPart H)).eigenvalues := rfl

/-- When $H$ is symmetric, `hypersurfaceSymmEigenvalues H` agrees with the Hermitian spectral
eigenvalues of $H$. -/
theorem hypersurfaceSymmEigenvalues_eq_of_isSymm {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsSymm) :
    hypersurfaceSymmEigenvalues H = (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues := by
  rw [hypersurfaceSymmEigenvalues_def, Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff,
    hypersurfaceSymmPart_eq_self hH]

/-- The determinant of a symmetric real $m \times m$ matrix equals the product of its
`hypersurfaceSymmEigenvalues`. -/
theorem det_eq_prod_hypersurfaceSymmEigenvalues {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsSymm) :
    H.det = ∏ i : Fin m, hypersurfaceSymmEigenvalues H i := by
  rw [hypersurfaceSymmEigenvalues_eq_of_isSymm hH]
  simpa using (Matrix.isHermitian_iff_isSymm.mpr hH).det_eq_prod_eigenvalues

/-- The trace of a symmetric real $m \times m$ matrix equals the sum of its
`hypersurfaceSymmEigenvalues`. -/
theorem trace_eq_sum_hypersurfaceSymmEigenvalues {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsSymm) :
    H.trace = ∑ i : Fin m, hypersurfaceSymmEigenvalues H i := by
  rw [hypersurfaceSymmEigenvalues_eq_of_isSymm hH]
  simpa using (Matrix.isHermitian_iff_isSymm.mpr hH).trace_eq_sum_eigenvalues

private noncomputable def hypersurfaceSymmEigenvector {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : Fin m → ℝ :=
  ((Matrix.isHermitian_iff_isSymm.mpr (isSymm_hypersurfaceSymmPart H)).eigenvectorBasis i).ofLp

private lemma mulVec_hypersurfaceSymmEigenvector_symmPart {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    hypersurfaceSymmPart H *ᵥ hypersurfaceSymmEigenvector H i =
      hypersurfaceSymmEigenvalues H i • hypersurfaceSymmEigenvector H i :=
  (Matrix.isHermitian_iff_isSymm.mpr (isSymm_hypersurfaceSymmPart H)).mulVec_eigenvectorBasis i

private lemma mulVec_hypersurfaceSymmEigenvector {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsSymm) (i : Fin m) :
    H *ᵥ hypersurfaceSymmEigenvector H i =
      hypersurfaceSymmEigenvalues H i • hypersurfaceSymmEigenvector H i := by
  simpa [hypersurfaceSymmPart_eq_self hH] using mulVec_hypersurfaceSymmEigenvector_symmPart H i

private lemma dotProduct_hypersurfaceSymmEigenvector_self {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    hypersurfaceSymmEigenvector H i ⬝ᵥ hypersurfaceSymmEigenvector H i = 1 := by
  have horth := orthonormal_iff_ite.mp
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_hypersurfaceSymmPart H)).eigenvectorBasis.orthonormal i i
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
  simpa [hypersurfaceSymmEigenvector] using horth

private lemma sum_sq_dotProduct_hypersurfaceSymmEigenvector {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    ∑ i : Fin m, (v ⬝ᵥ hypersurfaceSymmEigenvector H i) ^ 2 = v ⬝ᵥ v := by
  let b := (Matrix.isHermitian_iff_isSymm.mpr (isSymm_hypersurfaceSymmPart H)).eigenvectorBasis
  have hsq := congrArg (· ^ 2) (b.repr.norm_map (WithLp.toLp 2 v))
  rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq] at hsq
  have h1 : (∑ i : Fin m, ‖b.repr (WithLp.toLp 2 v) i‖ ^ 2) =
      ∑ i : Fin m, (v ⬝ᵥ hypersurfaceSymmEigenvector H i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Real.norm_eq_abs, sq_abs]
      rfl
  have h2 : (∑ i : Fin m, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m)) i‖ ^ 2) = v ⬝ᵥ v :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  exact h1.symm.trans (hsq.trans h2)

private lemma exists_dotProduct_hypersurfaceSymmEigenvector_ne_zero {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℝ) {v : Fin m → ℝ} (hv : v ≠ 0) :
    ∃ i : Fin m, v ⬝ᵥ hypersurfaceSymmEigenvector H i ≠ 0 := by
  by_contra h
  push Not at h
  have hsum : v ⬝ᵥ v = 0 := by
    rw [← sum_sq_dotProduct_hypersurfaceSymmEigenvector H v]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h i, zero_pow (by decide)]
  apply hv
  ext j
  have hle : v j * v j ≤ ∑ k : Fin m, v k * v k :=
    Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v k)) (Finset.mem_univ j)
  exact mul_self_eq_zero.mp (le_antisymm (hsum ▸ hle) (mul_self_nonneg (v j)))

private lemma dotProduct_mulVec_of_isSymm {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsSymm)
    (u v : Fin m → ℝ) :
    u ⬝ᵥ (H *ᵥ v) = (H *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hH.eq, dotProduct_comm]

private lemma hypersurfaceSymmEigenvector_ne_zero {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    hypersurfaceSymmEigenvector H i ≠ 0 := by
  intro h0
  have hself := dotProduct_hypersurfaceSymmEigenvector_self H i
  rw [h0, zero_dotProduct] at hself
  exact zero_ne_one hself

private lemma card_filter_eq_of_inner_imp {m : ℕ}
    (b₁ b₂ : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (P Q : Fin m → Prop) [DecidablePred P] [DecidablePred Q]
    (himp : ∀ i j, inner ℝ (b₁ i) (b₂ j) ≠ 0 → (P i ↔ Q j)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  have hparseval (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
      (x : EuclideanSpace ℝ (Fin m)) : ∑ j : Fin m, (inner ℝ (b j) x) ^ 2 = ‖x‖ ^ 2 := by
    have hsq := congrArg (· ^ 2) (b.repr.norm_map x)
    rw [PiLp.norm_sq_eq_of_L2] at hsq
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hsq
    rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have h1 : (∑ i ∈ Finset.univ.filter P, ∑ j ∈ Finset.univ.filter Q,
      (inner ℝ (b₁ i) (b₂ j)) ^ 2) = ((Finset.univ.filter P).card : ℝ) := by
    have hrow : ∀ i ∈ Finset.univ.filter P,
        ∑ j ∈ Finset.univ.filter Q, (inner ℝ (b₁ i) (b₂ j)) ^ 2 = 1 := fun i hi ↦ by
      have hsub : ∑ j ∈ Finset.univ.filter Q, (inner ℝ (b₁ i) (b₂ j)) ^ 2 =
          ∑ j : Fin m, (inner ℝ (b₂ j) (b₁ i)) ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjQ ↦ ?_).trans
          (Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm])
        have h0 : inner ℝ (b₁ i) (b₂ j) = 0 := by
          by_contra hne
          exact hjQ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, (himp i j hne).mp (Finset.mem_filter.mp hi).2⟩)
        rw [h0, zero_pow (by decide)]
      rw [hsub, hparseval b₂ (b₁ i), b₁.orthonormal.1 i, one_pow]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (∑ i ∈ Finset.univ.filter P, ∑ j ∈ Finset.univ.filter Q,
      (inner ℝ (b₁ i) (b₂ j)) ^ 2) = ((Finset.univ.filter Q).card : ℝ) := by
    rw [Finset.sum_comm]
    have hcol : ∀ j ∈ Finset.univ.filter Q,
        ∑ i ∈ Finset.univ.filter P, (inner ℝ (b₁ i) (b₂ j)) ^ 2 = 1 := fun j hj ↦ by
      have hsub : ∑ i ∈ Finset.univ.filter P, (inner ℝ (b₁ i) (b₂ j)) ^ 2 =
          ∑ i : Fin m, (inner ℝ (b₁ i) (b₂ j)) ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiP ↦ ?_
        have h0 : inner ℝ (b₁ i) (b₂ j) = 0 := by
          by_contra hne
          exact hiP (Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, (himp i j hne).mpr (Finset.mem_filter.mp hj).2⟩)
        rw [h0, zero_pow (by decide)]
      rw [hsub, hparseval b₁ (b₂ j), b₂.orthonormal.1 j, one_pow]
    rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h1.symm.trans h2

/-- Number of strictly negative eigenvalues of `hypersurfaceSymmPart H`. -/
noncomputable def hypersurfaceNumNegEigenvalues {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ hypersurfaceSymmEigenvalues H i < 0)).card

/-- Definitional unfolding of `hypersurfaceNumNegEigenvalues`. -/
lemma hypersurfaceNumNegEigenvalues_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceNumNegEigenvalues H =
      (Finset.univ.filter (fun i : Fin m ↦ hypersurfaceSymmEigenvalues H i < 0)).card := rfl

/-- Number of strictly positive eigenvalues of `hypersurfaceSymmPart H`. -/
noncomputable def hypersurfaceNumPosEigenvalues {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ 0 < hypersurfaceSymmEigenvalues H i)).card

/-- Definitional unfolding of `hypersurfaceNumPosEigenvalues`. -/
lemma hypersurfaceNumPosEigenvalues_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceNumPosEigenvalues H =
      (Finset.univ.filter (fun i : Fin m ↦ 0 < hypersurfaceSymmEigenvalues H i)).card := rfl

/-- Unordered spectral inertia index $\sigma(H) = \min(\#\{\gamma_i < 0\}, \#\{\gamma_i > 0\})$ of
`hypersurfaceSymmPart H`. -/
noncomputable def hypersurfaceSignature {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) : ℕ :=
  min (hypersurfaceNumNegEigenvalues H) (hypersurfaceNumPosEigenvalues H)

/-- Definitional unfolding of `hypersurfaceSignature`. -/
lemma hypersurfaceSignature_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceSignature H =
      min (hypersurfaceNumNegEigenvalues H) (hypersurfaceNumPosEigenvalues H) := rfl

/-- The sum of the strictly negative and strictly positive eigenvalue counts of any $m \times m$
matrix is at most $m$. -/
theorem hypersurfaceNumNegEigenvalues_add_hypersurfaceNumPosEigenvalues_le {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceNumNegEigenvalues H + hypersurfaceNumPosEigenvalues H ≤ m := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m ↦ hypersurfaceSymmEigenvalues H i < 0))
      (Finset.univ.filter (fun i : Fin m ↦ 0 < hypersurfaceSymmEigenvalues H i)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  rw [hypersurfaceNumNegEigenvalues_def, hypersurfaceNumPosEigenvalues_def,
    ← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Twice the unordered inertia index is at most the ambient dimension:
$2 \sigma(H) \le m$. -/
theorem two_mul_hypersurfaceSignature_le {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    2 * hypersurfaceSignature H ≤ m := by
  have h1 : hypersurfaceSignature H ≤ hypersurfaceNumNegEigenvalues H := min_le_left _ _
  have h2 : hypersurfaceSignature H ≤ hypersurfaceNumPosEigenvalues H := min_le_right _ _
  have h3 := hypersurfaceNumNegEigenvalues_add_hypersurfaceNumPosEigenvalues_le H
  omega

private lemma hypersurfaceSymmEigenvalues_smul_eq_of_dotProduct_ne_zero {m : ℕ} (c : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) {i j : Fin m}
    (hij : hypersurfaceSymmEigenvector (c • H) i ⬝ᵥ hypersurfaceSymmEigenvector H j ≠ 0) :
    hypersurfaceSymmEigenvalues (c • H) i = c * hypersurfaceSymmEigenvalues H j := by
  let u := hypersurfaceSymmEigenvector (c • H) i
  let v := hypersurfaceSymmEigenvector H j
  have h1 : (hypersurfaceSymmPart (c • H) *ᵥ u) ⬝ᵥ v =
      hypersurfaceSymmEigenvalues (c • H) i * (u ⬝ᵥ v) := by
    rw [mulVec_hypersurfaceSymmEigenvector_symmPart, smul_dotProduct, smul_eq_mul]
  have h2 : (hypersurfaceSymmPart (c • H) *ᵥ u) ⬝ᵥ v =
      c * hypersurfaceSymmEigenvalues H j * (u ⬝ᵥ v) := by
    rw [hypersurfaceSymmPart_smul, smul_mulVec, smul_dotProduct, smul_eq_mul,
      ← dotProduct_mulVec_of_isSymm (isSymm_hypersurfaceSymmPart H) u v,
      mulVec_hypersurfaceSymmEigenvector_symmPart, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_right_cancel₀ hij (h1.symm.trans h2)

/-- Every symmetrized eigenvalue of $c H$ equals $c$ times some symmetrized eigenvalue of $H$. -/
theorem exists_hypersurfaceSymmEigenvalues_smul_eq {m : ℕ} (c : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    ∃ j : Fin m, hypersurfaceSymmEigenvalues (c • H) i = c * hypersurfaceSymmEigenvalues H j := by
  obtain ⟨j, hj⟩ := exists_dotProduct_hypersurfaceSymmEigenvector_ne_zero H
    (hypersurfaceSymmEigenvector_ne_zero (c • H) i)
  exact ⟨j, hypersurfaceSymmEigenvalues_smul_eq_of_dotProduct_ne_zero c H hj⟩

/-- Every symmetrized eigenvalue of $-H$ is the negation of some symmetrized eigenvalue of $H$. -/
theorem exists_hypersurfaceSymmEigenvalues_neg_eq {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    ∃ j : Fin m, hypersurfaceSymmEigenvalues (-H) i = -hypersurfaceSymmEigenvalues H j := by
  rw [← neg_one_smul ℝ H]
  obtain ⟨j, hj⟩ := exists_hypersurfaceSymmEigenvalues_smul_eq (-1 : ℝ) H i
  exact ⟨j, by simpa using hj⟩

private lemma card_filter_smul_eq {m : ℕ} (c : ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
    (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P (c * x) ↔ Q x) :
    (Finset.univ.filter (fun i : Fin m ↦ P (hypersurfaceSymmEigenvalues (c • H) i))).card =
      (Finset.univ.filter (fun j : Fin m ↦ Q (hypersurfaceSymmEigenvalues H j))).card := by
  refine card_filter_eq_of_inner_imp
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_hypersurfaceSymmPart (c • H))).eigenvectorBasis
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_hypersurfaceSymmPart H)).eigenvectorBasis _ _
    fun i j hij ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hij
  rw [hypersurfaceSymmEigenvalues_smul_eq_of_dotProduct_ne_zero c H hij]
  exact hPQ _

/-- Negating $H$ swaps the strictly negative eigenvalue count with
`hypersurfaceNumPosEigenvalues`. -/
@[simp]
lemma hypersurfaceNumNegEigenvalues_neg {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceNumNegEigenvalues (-H) = hypersurfaceNumPosEigenvalues H := by
  rw [hypersurfaceNumNegEigenvalues_def, hypersurfaceNumPosEigenvalues_def, ← neg_one_smul ℝ H]
  exact card_filter_smul_eq (-1 : ℝ) H (· < 0) (0 < ·) fun x ↦ by simp

/-- Negating $H$ swaps the strictly positive eigenvalue count with
`hypersurfaceNumNegEigenvalues`. -/
@[simp]
lemma hypersurfaceNumPosEigenvalues_neg {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceNumPosEigenvalues (-H) = hypersurfaceNumNegEigenvalues H := by
  have h := hypersurfaceNumNegEigenvalues_neg (-H)
  rw [neg_neg] at h
  exact h.symm

/-- Negation invariance $\sigma(-H) = \sigma(H)$ of the unordered spectral inertia index. -/
@[simp]
theorem hypersurfaceSignature_neg {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceSignature (-H) = hypersurfaceSignature H := by
  rw [hypersurfaceSignature_def, hypersurfaceSignature_def, hypersurfaceNumNegEigenvalues_neg,
    hypersurfaceNumPosEigenvalues_neg, min_comm]

/-- Scaling by a strictly positive scalar preserves `hypersurfaceNumNegEigenvalues`. -/
theorem hypersurfaceNumNegEigenvalues_smul_of_pos {m : ℕ} {c : ℝ} (hc : 0 < c)
    (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceNumNegEigenvalues (c • H) = hypersurfaceNumNegEigenvalues H := by
  rw [hypersurfaceNumNegEigenvalues_def, hypersurfaceNumNegEigenvalues_def]
  exact card_filter_smul_eq c H (· < 0) (· < 0) fun _ ↦
    mul_neg_iff.trans (by simp [hc, not_lt_of_gt hc])

/-- Scaling by a strictly positive scalar preserves `hypersurfaceNumPosEigenvalues`. -/
theorem hypersurfaceNumPosEigenvalues_smul_of_pos {m : ℕ} {c : ℝ} (hc : 0 < c)
    (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceNumPosEigenvalues (c • H) = hypersurfaceNumPosEigenvalues H := by
  rw [hypersurfaceNumPosEigenvalues_def, hypersurfaceNumPosEigenvalues_def]
  exact card_filter_smul_eq c H (0 < ·) (0 < ·) fun _ ↦ mul_pos_iff_of_pos_left hc

/-- Scaling by a strictly positive scalar preserves `hypersurfaceSignature`. -/
theorem hypersurfaceSignature_smul_of_pos {m : ℕ} {c : ℝ} (hc : 0 < c)
    (H : Matrix (Fin m) (Fin m) ℝ) :
    hypersurfaceSignature (c • H) = hypersurfaceSignature H := by
  rw [hypersurfaceSignature_def, hypersurfaceSignature_def,
    hypersurfaceNumNegEigenvalues_smul_of_pos hc, hypersurfaceNumPosEigenvalues_smul_of_pos hc]

private lemma hypersurfaceSymmEigenvalues_diagonal_eq_of_apply_ne_zero {m : ℕ} (d : Fin m → ℝ)
    {i j : Fin m} (hij : hypersurfaceSymmEigenvector (Matrix.diagonal d) i j ≠ 0) :
    hypersurfaceSymmEigenvalues (Matrix.diagonal d) i = d j := by
  have hmv := congrFun (mulVec_hypersurfaceSymmEigenvector (Matrix.isSymm_diagonal d) i) j
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hmv
  exact mul_right_cancel₀ hij hmv.symm

/-- Every eigenvalue of `Matrix.diagonal d` equals one of the diagonal entries $d_j$. -/
theorem exists_hypersurfaceSymmEigenvalues_diagonal_eq {m : ℕ} (d : Fin m → ℝ) (i : Fin m) :
    ∃ j : Fin m, hypersurfaceSymmEigenvalues (Matrix.diagonal d) i = d j := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hypersurfaceSymmEigenvector_ne_zero (Matrix.diagonal d) i)
  exact ⟨j, hypersurfaceSymmEigenvalues_diagonal_eq_of_apply_ne_zero d hj⟩

private lemma card_filter_diagonal_eq {m : ℕ} (d : Fin m → ℝ)
    (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter
      (fun i : Fin m ↦ P (hypersurfaceSymmEigenvalues (Matrix.diagonal d) i))).card =
      (Finset.univ.filter (fun j : Fin m ↦ P (d j))).card := by
  refine card_filter_eq_of_inner_imp
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_hypersurfaceSymmPart (Matrix.diagonal d))).eigenvectorBasis
    (EuclideanSpace.basisFun (Fin m) ℝ) _ _ fun i j hij ↦ ?_
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, conj_trivial,
    one_mul] at hij
  rw [hypersurfaceSymmEigenvalues_diagonal_eq_of_apply_ne_zero d hij]

/-- The number of strictly positive eigenvalues of `Matrix.diagonal d` equals the count of
strictly positive diagonal entries. -/
@[simp]
theorem hypersurfaceNumPosEigenvalues_diagonal {m : ℕ} (d : Fin m → ℝ) :
    hypersurfaceNumPosEigenvalues (Matrix.diagonal d) =
      (Finset.univ.filter (fun j : Fin m ↦ 0 < d j)).card :=
  card_filter_diagonal_eq d (0 < ·)

/-- The number of strictly negative eigenvalues of `Matrix.diagonal d` equals the count of
strictly negative diagonal entries. -/
@[simp]
theorem hypersurfaceNumNegEigenvalues_diagonal {m : ℕ} (d : Fin m → ℝ) :
    hypersurfaceNumNegEigenvalues (Matrix.diagonal d) =
      (Finset.univ.filter (fun j : Fin m ↦ d j < 0)).card :=
  card_filter_diagonal_eq d (· < 0)

/-- The unordered inertia index of `Matrix.diagonal d` equals the minimum of its strictly negative
and strictly positive diagonal entry counts. -/
@[simp]
theorem hypersurfaceSignature_diagonal {m : ℕ} (d : Fin m → ℝ) :
    hypersurfaceSignature (Matrix.diagonal d) =
      min (Finset.univ.filter (fun j : Fin m ↦ d j < 0)).card
        (Finset.univ.filter (fun j : Fin m ↦ 0 < d j)).card := by
  rw [hypersurfaceSignature_def, hypersurfaceNumNegEigenvalues_diagonal,
    hypersurfaceNumPosEigenvalues_diagonal]

/-- Every symmetrized eigenvalue of the zero $m \times m$ matrix is $0$. -/
@[simp]
lemma hypersurfaceSymmEigenvalues_zero {m : ℕ} (i : Fin m) :
    hypersurfaceSymmEigenvalues (0 : Matrix (Fin m) (Fin m) ℝ) i = 0 := by
  rw [← Matrix.diagonal_zero]
  obtain ⟨j, hj⟩ := exists_hypersurfaceSymmEigenvalues_diagonal_eq (fun _ : Fin m ↦ (0 : ℝ)) i
  exact hj

end SymmetrizedMatrixSpectrum

/-! ### Unit-Cube Pinched Hessian Signature Predicate -/

section PinchedHessianSignature

/-- Quantitative pinched Hessian signature condition on $[-1, 1]^m$: $0 < c_1 \le c_2$, and at
every $x \in [-1, 1]^m$ all symmetrized eigenvalues $\gamma_i(x)$ of $D^2_{[-1, 1]^m} \varphi(x)$
satisfy $c_1 \le \lvert \gamma_i(x) \rvert \le c_2$ while the unordered inertia index equals $k$. -/
def HasPinchedHessianSignatureOnUnitCube (m k : ℕ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧
  ∀ x ∈ unitFreqCube m,
    (∀ i : Fin m,
      c₁ ≤ |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ x) i| ∧
      |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ x) i| ≤ c₂) ∧
    hypersurfaceSignature (hypersurfaceHessianMatrix φ x) = k

/-- Definitional unfolding of `HasPinchedHessianSignatureOnUnitCube`. -/
lemma hasPinchedHessianSignatureOnUnitCube_def (m k : ℕ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (c₁ c₂ : ℝ) :
    HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂ =
      (0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x ∈ unitFreqCube m,
        (∀ i : Fin m,
          c₁ ≤ |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ x) i| ∧
          |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ x) i| ≤ c₂) ∧
        hypersurfaceSignature (hypersurfaceHessianMatrix φ x) = k) := rfl

/-- Unfolding equivalence for `HasPinchedHessianSignatureOnUnitCube`. -/
@[simp, grind =]
lemma hasPinchedHessianSignatureOnUnitCube_iff {m k : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {c₁ c₂ : ℝ} :
    HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂ ↔
      0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x ∈ unitFreqCube m,
        (∀ i : Fin m,
          c₁ ≤ |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ x) i| ∧
          |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ x) i| ≤ c₂) ∧
        hypersurfaceSignature (hypersurfaceHessianMatrix φ x) = k := Iff.rfl

/-- `HasPinchedHessianSignatureOnUnitCube` depends only on the restriction
$\varphi|_{[-1, 1]^m}$. -/
theorem hasPinchedHessianSignatureOnUnitCube_congr {m k : ℕ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℝ} (h : Set.EqOn φ₁ φ₂ (unitFreqCube m))
    {c₁ c₂ : ℝ} :
    HasPinchedHessianSignatureOnUnitCube m k φ₁ c₁ c₂ ↔
      HasPinchedHessianSignatureOnUnitCube m k φ₂ c₁ c₂ :=
  and_congr_right' (and_congr_right' (forall₂_congr fun _ hx ↦ by
    rw [hypersurfaceHessianMatrix_congr h hx]))

/-- Any phase satisfying `HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂` necessarily has
$2 k \le m$. -/
theorem HasPinchedHessianSignatureOnUnitCube.two_mul_le {m k : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {c₁ c₂ : ℝ}
    (hsig : HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂) :
    2 * k ≤ m := by
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ unitFreqCube m :=
    interior_subset (zero_mem_interior_unitFreqCube m)
  rw [← (hsig.2.2 0 h0).2]
  exact two_mul_hypersurfaceSignature_le _

/-- Widening the spectral pinching interval $[c_1, c_2] \subseteq [c_1', c_2']$ with $c_1' > 0$
preserves `HasPinchedHessianSignatureOnUnitCube`. -/
theorem HasPinchedHessianSignatureOnUnitCube.mono_bounds {m k : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {c₁ c₂ c₁' c₂' : ℝ}
    (hsig : HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂)
    (hc₁' : 0 < c₁') (hle₁ : c₁' ≤ c₁) (hle₂ : c₂ ≤ c₂') :
    HasPinchedHessianSignatureOnUnitCube m k φ c₁' c₂' :=
  ⟨hc₁', hle₁.trans (hsig.2.1.trans hle₂), fun x hx ↦
    ⟨fun i ↦ ⟨hle₁.trans ((hsig.2.2 x hx).1 i).1, (((hsig.2.2 x hx).1 i).2).trans hle₂⟩,
      (hsig.2.2 x hx).2⟩⟩

end PinchedHessianSignature

/-! ### Geometric Consequences and Standard Lean axioms Signature-Zero Decoupling -/

section SignatureGeometryAndDecoupling

open scoped ContDiff SchwartzMap

/-- Every $C^3([-1, 1]^m)$ phase with pinched Hessian eigenvalues
$\lvert \gamma_i(x) \rvert \ge c_1$ has quantitative nonvanishing Gaussian curvature
$\lvert \det D^2_{[-1, 1]^m} \varphi(x) \rvert \ge \bigl(\max(1, c_1^{-m})\bigr)^{-1}$ across
$[-1, 1]^m$. -/
theorem HasPinchedHessianSignatureOnUnitCube.hasNonzeroGaussianCurvatureOnUnitCube {m k : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M c₁ c₂ : ℝ}
    (hsig : HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂)
    (hC3 : HasBoundedC3NormOnUnitCube m φ M) :
    HasNonzeroGaussianCurvatureOnUnitCube m φ (max 1 (c₁⁻¹ ^ m)) := by
  obtain ⟨_, hC3_on, _⟩ := hasBoundedC3NormOnUnitCube_iff.mp hC3
  have hc₁ : 0 < c₁ := hsig.1
  rw [hasNonzeroGaussianCurvatureOnUnitCube_iff]
  refine ⟨le_max_left _ _, fun x hx ↦ ?_⟩
  have hSymm : (hypersurfaceHessianMatrix φ x).IsSymm :=
    isSymm_hypersurfaceHessianMatrix_of_contDiffOn (hC3_on.of_le (by norm_num)) hx
  have hdet_abs : |(hypersurfaceHessianMatrix φ x).det| =
      ∏ i : Fin m, |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ x) i| := by
    rw [det_eq_prod_hypersurfaceSymmEigenvalues hSymm, Finset.abs_prod]
  have hprod_ge : c₁ ^ m ≤
      ∏ i : Fin m, |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ x) i| := by
    calc c₁ ^ m = ∏ _i : Fin m, c₁ := by simp
      _ ≤ ∏ i : Fin m, |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ x) i| :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hc₁.le) fun i _ ↦ ((hsig.2.2 x hx).1 i).1
  have hinv_le : (max 1 (c₁⁻¹ ^ m))⁻¹ ≤ c₁ ^ m := by
    have hpos : 0 < c₁ ^ m := pow_pos hc₁ m
    have hle : (c₁ ^ m)⁻¹ ≤ max 1 (c₁⁻¹ ^ m) := by rw [← inv_pow]; exact le_max_right _ _
    simpa using inv_anti₀ (inv_pos.mpr hpos) hle
  rw [hdet_abs]
  exact hinv_le.trans hprod_ge

private lemma posSemidef_and_trace_dichotomy_of_signature_zero {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsSymm) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hpinch : ∀ i : Fin m, c₁ ≤ |hypersurfaceSymmEigenvalues H i|)
    (hsig : hypersurfaceSignature H = 0) :
    (H.PosSemidef ∧ 0 < H.trace) ∨ ((-H).PosSemidef ∧ H.trace < 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmin : hypersurfaceNumNegEigenvalues H = 0 ∨ hypersurfaceNumPosEigenvalues H = 0 :=
    Nat.min_eq_zero_iff.mp (hypersurfaceSignature_def H ▸ hsig)
  rcases hmin with hneg0 | hpos0
  · left
    have hall_ge : ∀ i : Fin m, c₁ ≤ hypersurfaceSymmEigenvalues H i := fun i ↦ by
      have hnn : 0 ≤ hypersurfaceSymmEigenvalues H i := by
        by_contra hlt
        push Not at hlt
        have hmem : i ∈ Finset.univ.filter (fun j : Fin m ↦ hypersurfaceSymmEigenvalues H j < 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have hne : (Finset.univ.filter
            (fun j : Fin m ↦ hypersurfaceSymmEigenvalues H j < 0)).Nonempty := ⟨i, hmem⟩
        exact hne.card_pos.ne' (hypersurfaceNumNegEigenvalues_def H ▸ hneg0)
      simpa [abs_of_nonneg hnn] using hpinch i
    refine ⟨?_, ?_⟩
    · refine (Matrix.isHermitian_iff_isSymm.mpr hH).posSemidef_iff_eigenvalues_nonneg.mpr ?_
      rw [← hypersurfaceSymmEigenvalues_eq_of_isSymm hH]
      exact fun i ↦ hc₁.le.trans (hall_ge i)
    · rw [trace_eq_sum_hypersurfaceSymmEigenvalues hH]
      have hsum : (m : ℝ) * c₁ ≤ ∑ i : Fin m, hypersurfaceSymmEigenvalues H i := by
        calc (m : ℝ) * c₁ = ∑ _i : Fin m, c₁ := by simp
          _ ≤ ∑ i : Fin m, hypersurfaceSymmEigenvalues H i :=
              Finset.sum_le_sum fun i _ ↦ hall_ge i
      exact (mul_pos hm_pos hc₁).trans_le hsum
  · right
    have hall_le : ∀ i : Fin m, hypersurfaceSymmEigenvalues H i ≤ -c₁ := fun i ↦ by
      have hnp : hypersurfaceSymmEigenvalues H i ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hmem : i ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < hypersurfaceSymmEigenvalues H j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
        have hne : (Finset.univ.filter
            (fun j : Fin m ↦ 0 < hypersurfaceSymmEigenvalues H j)).Nonempty := ⟨i, hmem⟩
        exact hne.card_pos.ne' (hypersurfaceNumPosEigenvalues_def H ▸ hpos0)
      have habs := hpinch i
      rw [abs_of_nonpos hnp] at habs
      linarith
    refine ⟨?_, ?_⟩
    · refine (Matrix.isHermitian_iff_isSymm.mpr hH.neg).posSemidef_iff_eigenvalues_nonneg.mpr ?_
      rw [← hypersurfaceSymmEigenvalues_eq_of_isSymm hH.neg, Pi.le_def]
      intro i
      simp only [Pi.zero_apply]
      obtain ⟨j, hj⟩ := exists_hypersurfaceSymmEigenvalues_neg_eq H i
      linarith [hall_le j]
    · rw [trace_eq_sum_hypersurfaceSymmEigenvalues hH]
      have hsum : ∑ i : Fin m, hypersurfaceSymmEigenvalues H i ≤ -((m : ℝ) * c₁) := by
        calc ∑ i : Fin m, hypersurfaceSymmEigenvalues H i
            ≤ ∑ _i : Fin m, (-c₁) := Finset.sum_le_sum fun i _ ↦ hall_le i
          _ = -((m : ℝ) * c₁) := by simp
      exact hsum.trans_lt (neg_lt_zero.mpr (mul_pos hm_pos hc₁))

private lemma continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {t : Set α} {g : ι → α → ℝ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_trace_hypersurfaceHessianMatrix {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hC2 : ContDiffOn ℝ 2 φ (unitFreqCube m)) :
    ContinuousOn (fun x ↦ (hypersurfaceHessianMatrix φ x).trace) (unitFreqCube m) := by
  have hF : ContinuousOn (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m)) (unitFreqCube m) :=
    hC2.continuousOn_iteratedFDerivWithin (by norm_num) (uniqueDiffOn_unitFreqCube m)
  have heq : (fun x ↦ (hypersurfaceHessianMatrix φ x).trace) =
      fun x ↦ ∑ i : Fin m, iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
    ext x; simp [Matrix.trace, hypersurfaceHessianMatrix_apply]
  rw [heq]
  exact continuousOn_finset_sum_real Finset.univ fun i _ ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin m)) ℝ
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]).continuous.comp_continuousOn hF

/-- Every $C^3([-1, 1]^m)$ phase with pinched Hessian signature $k = 0$ on $[-1, 1]^m$ has
uniformly positive semidefinite or uniformly negative semidefinite Hessian across $[-1, 1]^m$. -/
theorem HasPinchedHessianSignatureOnUnitCube.hasDefiniteHessianOnUnitCube_of_zero {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M c₁ c₂ : ℝ}
    (hsig : HasPinchedHessianSignatureOnUnitCube m 0 φ c₁ c₂)
    (hC3 : HasBoundedC3NormOnUnitCube m φ M) :
    HasDefiniteHessianOnUnitCube m φ := by
  obtain ⟨_, hC3_on, _⟩ := hasBoundedC3NormOnUnitCube_iff.mp hC3
  have hC2_on : ContDiffOn ℝ 2 φ (unitFreqCube m) := hC3_on.of_le (by norm_num)
  rw [hasDefiniteHessianOnUnitCube_iff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl fun x hx ↦
      (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_hypersurfaceHessianMatrix_of_contDiffOn hC2_on hx)
      ).posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ Fin.elim0 i
  · have hc₁ : 0 < c₁ := hsig.1
    have hdich : ∀ x ∈ unitFreqCube m,
        ((hypersurfaceHessianMatrix φ x).PosSemidef ∧
          0 < (hypersurfaceHessianMatrix φ x).trace) ∨
        ((-hypersurfaceHessianMatrix φ x).PosSemidef ∧
          (hypersurfaceHessianMatrix φ x).trace < 0) := fun x hx ↦
      posSemidef_and_trace_dichotomy_of_signature_zero hm
        (isSymm_hypersurfaceHessianMatrix_of_contDiffOn hC2_on hx) hc₁
        (fun i ↦ ((hsig.2.2 x hx).1 i).1) (hsig.2.2 x hx).2
    have htr_cont : ContinuousOn (fun x ↦ (hypersurfaceHessianMatrix φ x).trace)
        (unitFreqCube m) :=
      continuousOn_trace_hypersurfaceHessianMatrix hC2_on
    have hpre : IsPreconnected (unitFreqCube m) := (convex_unitFreqCube m).isPreconnected
    have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ unitFreqCube m :=
      interior_subset (zero_mem_interior_unitFreqCube m)
    have hno_zero : ∀ z ∈ unitFreqCube m, (hypersurfaceHessianMatrix φ z).trace ≠ 0 :=
      fun z hz htr0 ↦ by
        rcases hdich z hz with ⟨_, hpos⟩ | ⟨_, hneg⟩ <;> linarith
    rcases hdich 0 h0 with ⟨_, htr0_pos⟩ | ⟨_, htr0_neg⟩
    · left
      intro x hx
      rcases hdich x hx with ⟨hpsd, _⟩ | ⟨_, htrx_neg⟩
      · exact hpsd
      · obtain ⟨z, hz, htrz⟩ := hpre.intermediate_value hx h0 htr_cont
          ⟨htrx_neg.le, htr0_pos.le⟩
        exact (hno_zero z hz htrz).elim
    · right
      intro x hx
      rcases hdich x hx with ⟨_, htrx_pos⟩ | ⟨hnpsd, _⟩
      · obtain ⟨z, hz, htrz⟩ := hpre.intermediate_value h0 hx htr_cont
          ⟨htr0_neg.le, htrx_pos.le⟩
        exact (hno_zero z hz htrz).elim
      · exact hnpsd

/-- Standard Lean axioms Bourgain–Demeter $\ell^2(L^p)$ decoupling for $C^3([-1, 1]^m)$
  hypersurfaces of
pinched Hessian signature $k = 0$ across $2 \le p \le \frac{2(m + 2)}{m}$, deduced from
`bourgainDemeter_definite_hypersurface_l2` via quantitative Gaussian curvature and connected-trace
sign coherence. -/
theorem bourgainDemeter_signature_hypersurface_l2_zero {m : ℕ} (hm : 1 ≤ m)
    {ε p M c₁ c₂ A : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
        HasBoundedC3NormOnUnitCube m φ M →
        HasPinchedHessianSignatureOnUnitCube m 0 φ c₁ c₂ →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ A 𝓣 f →
              HypersurfaceDecouplingBound 𝓣 f p 2 (C_dec * δ ^ (-ε)) := by
  obtain ⟨C_dim, _, hbd⟩ := bourgainDemeter_definite_hypersurface_l2 hm
  obtain ⟨C₀, hC₀_pos, hdec⟩ := hbd ε p M A hε hp2 hp_hi hM hA
  let K : ℝ := max (c₂ / c₁) (c₁⁻¹ ^ m)
  have hcond : 1 ≤ c₂ / c₁ := (one_le_div hc₁).mpr hc₁₂
  have hK_ge1 : 1 ≤ K := hcond.trans (le_max_left _ _)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  refine ⟨C₀ * K ^ C_dim, mul_pos hC₀_pos (Real.rpow_pos_of_pos hK_pos C_dim),
    fun δ hδ0 hδ1 φ hC3 hsig 𝓣 h𝓣 f hf ↦ ?_⟩
  have hK₀ : HasNonzeroGaussianCurvatureOnUnitCube m φ (max 1 (c₁⁻¹ ^ m)) :=
    hsig.hasNonzeroGaussianCurvatureOnUnitCube hC3
  have hK_curv : HasNonzeroGaussianCurvatureOnUnitCube m φ K := by
    rw [hasNonzeroGaussianCurvatureOnUnitCube_iff] at hK₀ ⊢
    refine ⟨hK_ge1, fun x hx ↦ ?_⟩
    have hle : max 1 (c₁⁻¹ ^ m) ≤ K := max_le_max_right _ hcond
    exact (inv_anti₀ (zero_lt_one.trans_le hK₀.1) hle).trans (hK₀.2 x hx)
  exact hdec K δ hK_ge1 hδ0 hδ1 φ hC3 hK_curv (hsig.hasDefiniteHessianOnUnitCube_of_zero hC3)
    𝓣 h𝓣 f hf

end SignatureGeometryAndDecoupling

/-! ### Model Signature-$(m - k, k)$ Hyperboloid and Flat Counterexample -/

section ModelHyperboloidAndSharpness

open scoped ContDiff RealInnerProductSpace

/-- Model quadratic hyperboloid $\varphi_{m, k}(x) = \frac{1}{2} \sum_{i < k} (-x_i^2) +
\frac{1}{2} \sum_{i \ge k} x_i^2$ of signature $(m - k, k)$ on $\mathbb{R}^m$. -/
noncomputable def hypersurfaceModelHyperboloid (m k : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, (if i.1 < k then -(1 : ℝ) else 1) * (x i) ^ 2

/-- Definitional unfolding of `hypersurfaceModelHyperboloid`. -/
lemma hypersurfaceModelHyperboloid_def (m k : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hypersurfaceModelHyperboloid m k x =
      (1 / 2 : ℝ) * ∑ i : Fin m, (if i.1 < k then -(1 : ℝ) else 1) * (x i) ^ 2 := rfl

/-- Pointwise evaluation formula for `hypersurfaceModelHyperboloid`. -/
@[simp, grind =]
lemma hypersurfaceModelHyperboloid_apply (m k : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hypersurfaceModelHyperboloid m k x =
      (1 / 2 : ℝ) * ∑ i : Fin m, (if i.1 < k then -(1 : ℝ) else 1) * (x i) ^ 2 := rfl

/-- When $2 k \le m$, pairing each negative-signature coordinate $x_j$ ($j < k$) with $x_{k + j}$
and setting all remaining coordinates $i \ge 2 k$ to zero produces an isotropic null vector on
which `hypersurfaceModelHyperboloid m k` vanishes identically. -/
theorem hypersurfaceModelHyperboloid_eq_zero_of_null {m k : ℕ} (hkm : 2 * k ≤ m)
    {x : EuclideanSpace ℝ (Fin m)}
    (hpair : ∀ j : Fin k, x ⟨k + j.1, by omega⟩ = x ⟨j.1, by omega⟩)
    (htail : ∀ i : Fin m, 2 * k ≤ i.1 → x i = 0) :
    hypersurfaceModelHyperboloid m k x = 0 := by
  rw [hypersurfaceModelHyperboloid_apply]
  let f₁ : Fin k → Fin m := fun j ↦ ⟨j.1, by omega⟩
  let f₂ : Fin k → Fin m := fun j ↦ ⟨k + j.1, by omega⟩
  have hf₁ : Function.Injective f₁ := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hf₂ : Function.Injective f₂ := fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))
  let S₁ : Finset (Fin m) := Finset.univ.image f₁
  let S₂ : Finset (Fin m) := Finset.univ.image f₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rcases Finset.mem_image.mp hi₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨j₂, _, heq⟩
    have hval : k + j₂.1 = j₁.1 := Fin.mk.inj heq
    omega
  have hsub : ∑ i : Fin m, (if i.1 < k then -(1 : ℝ) else 1) * (x i) ^ 2 =
      ∑ i ∈ S₁ ∪ S₂, (if i.1 < k then -(1 : ℝ) else 1) * (x i) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hge : 2 * k ≤ i.1 := by
      by_contra hlt
      apply hi
      rw [Finset.mem_union]
      by_cases hk : i.1 < k
      · exact Or.inl (Finset.mem_image.mpr ⟨⟨i.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      · refine Or.inr (Finset.mem_image.mpr ⟨⟨i.1 - k, by omega⟩, Finset.mem_univ _, ?_⟩)
        apply Fin.ext
        change k + (i.1 - k) = i.1
        omega
    rw [htail i hge]; simp
  rw [hsub, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hf₁ h),
    Finset.sum_image (fun _ _ _ _ h ↦ hf₂ h)]
  have hsum₁ : ∑ j : Fin k,
      (if (f₁ j).1 < k then -(1 : ℝ) else 1) * (x (f₁ j)) ^ 2 =
      -∑ j : Fin k, (x ⟨j.1, by omega⟩) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (f₁ j).1 < k := j.2
    rw [ite_eq_left hj, neg_one_mul]
  have hsum₂ : ∑ j : Fin k,
      (if (f₂ j).1 < k then -(1 : ℝ) else 1) * (x (f₂ j)) ^ 2 =
      ∑ j : Fin k, (x ⟨j.1, by omega⟩) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ ((f₂ j).1 < k) := by change ¬ (k + j.1 < k); omega
    rw [ite_eq_right hnot, one_mul]
    exact congrArg (· ^ 2) (hpair j)
  rw [hsum₁, hsum₂, neg_add_cancel, mul_zero]

private noncomputable def modelHyperboloidFDeriv (m k : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  ∑ i : Fin m, (if i.1 < k then -(1 : ℝ) else 1) •
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))

private lemma modelHyperboloidFDeriv_apply (m k : ℕ) (x v : EuclideanSpace ℝ (Fin m)) :
    modelHyperboloidFDeriv m k x v =
      ∑ i : Fin m, (if i.1 < k then -(1 : ℝ) else 1) * (x i * v i) := by
  simp only [modelHyperboloidFDeriv, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul, smul_eq_mul]

private lemma hasFDerivAt_modelHyperboloid (m k : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (hypersurfaceModelHyperboloid m k) (modelHyperboloidFDeriv m k x) x := by
  let L : Fin m → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    fun i ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hfun : hypersurfaceModelHyperboloid m k =
      fun y ↦ ∑ i : Fin m,
        ((1 / 2 : ℝ) * (if i.1 < k then -(1 : ℝ) else 1)) * (L i y * L i y) := by
    ext y
    rw [hypersurfaceModelHyperboloid_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [L, innerSL_apply_apply, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    ring
  rw [hfun]
  have hsum : HasFDerivAt
      (fun y ↦ ∑ i : Fin m,
        ((1 / 2 : ℝ) * (if i.1 < k then -(1 : ℝ) else 1)) * (L i y * L i y))
      (∑ i : Fin m, ((1 / 2 : ℝ) * (if i.1 < k then -(1 : ℝ) else 1)) •
        (L i x • L i + L i x • L i)) x := by
    have h0 := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (((L i).hasFDerivAt (x := x)).mul ((L i).hasFDerivAt (x := x))).const_mul
        ((1 / 2 : ℝ) * (if i.1 < k then -(1 : ℝ) else 1))
    convert h0 using 1
    ext y; simp [Finset.sum_apply]
  have hd_eq : (∑ i : Fin m, ((1 / 2 : ℝ) * (if i.1 < k then -(1 : ℝ) else 1)) •
      (L i x • L i + L i x • L i)) = modelHyperboloidFDeriv m k x := by
    ext v
    rw [modelHyperboloidFDeriv_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [L, smul_apply, add_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_left, conj_trivial, one_mul, smul_eq_mul]
    ring
  rwa [hd_eq] at hsum

private lemma contDiff_modelHyperboloid (m k : ℕ) :
    ContDiff ℝ ∞ (hypersurfaceModelHyperboloid m k) := by
  have hfun : hypersurfaceModelHyperboloid m k = fun y ↦
      (1 / 2 : ℝ) * ∑ i : Fin m, (if i.1 < k then -(1 : ℝ) else 1) *
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) y) ^ 2 := by
    ext y
    simp only [hypersurfaceModelHyperboloid_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [hfun]
  exact contDiff_const.mul <| ContDiff.sum fun i _ ↦
    contDiff_const.mul ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.pow 2)

/-- At every point $x \in [-1, 1]^m$, the unit-cube Hessian matrix of
`hypersurfaceModelHyperboloid m k` is the diagonal matrix
$\mathrm{diag}(-1, \dots, -1, 1, \dots, 1)$ with $k$ entries equal to $-1$ followed by $m - k$
entries equal to $+1$. -/
theorem hypersurfaceHessianMatrix_modelHyperboloid (m k : ℕ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ unitFreqCube m) :
    hypersurfaceHessianMatrix (hypersurfaceModelHyperboloid m k) x =
      Matrix.diagonal (fun i : Fin m ↦ if i.1 < k then -(1 : ℝ) else 1) := by
  rw [hypersurfaceHessianMatrix_of_hasFDerivAt_clm (hasFDerivAt_modelHyperboloid m k)
    ((contDiff_modelHyperboloid m k).of_le (by simp)).contDiffAt hx]
  ext i j
  rw [Matrix.of_apply, modelHyperboloidFDeriv_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro r _ hri
    have h0 : (EuclideanSpace.single i (1 : ℝ)) r = 0 := by simp [hri]
    rw [h0, zero_mul, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma norm_modelHyperboloidFDeriv_le_one (m k : ℕ) :
    ‖modelHyperboloidFDeriv m k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ ?_
  let u' : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ (if i.1 < k then -(1 : ℝ) else 1) * u i
  have hu'_norm : ‖u'‖ = ‖u‖ := by
    have hsq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖(if i.1 < k then -(1 : ℝ) else 1) * u i‖ ^ 2 = ‖u i‖ ^ 2
      rw [norm_mul]
      have h1 : ‖(if i.1 < k then -(1 : ℝ) else 1)‖ = 1 := by split_ifs <;> norm_num
      rw [h1, one_mul]
    nlinarith [norm_nonneg u', norm_nonneg u]
  have dinner : modelHyperboloidFDeriv m k u v = ⟪u', v⟫ := by
    rw [modelHyperboloidFDeriv_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u', RCLike.inner_apply, conj_trivial]
    ring
  rw [Real.norm_eq_abs, dinner, ← hu'_norm]
  exact abs_real_inner_le_norm u' v

private lemma norm_iteratedFDeriv_two_modelHyperboloid (m k : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖iteratedFDeriv ℝ 2 (hypersurfaceModelHyperboloid m k) x‖ =
      ‖modelHyperboloidFDeriv m k‖ := by
  have hfd : fderiv ℝ (hypersurfaceModelHyperboloid m k) = modelHyperboloidFDeriv m k := by
    ext y v; exact DFunLike.congr_fun (hasFDerivAt_modelHyperboloid m k y).fderiv v
  rw [← iteratedFDerivWithin_univ,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x), fderivWithin_univ,
    hfd, ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x),
    fderivWithin_univ, norm_iteratedFDerivWithin_zero, (modelHyperboloidFDeriv m k).fderiv]

private lemma norm_iteratedFDeriv_three_modelHyperboloid (m k : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖iteratedFDeriv ℝ 3 (hypersurfaceModelHyperboloid m k) x‖ = 0 := by
  let G := modelHyperboloidFDeriv m k
  have hfd : fderiv ℝ (hypersurfaceModelHyperboloid m k) = G := by
    ext y v; exact DFunLike.congr_fun (hasFDerivAt_modelHyperboloid m k y).fderiv v
  have hfd2 : fderiv ℝ (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) =
      fun _ ↦ G := by ext y v w; exact DFunLike.congr_fun (DFunLike.congr_fun G.fderiv v) w
  rw [← iteratedFDerivWithin_univ,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x), fderivWithin_univ,
    hfd, ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x),
    fderivWithin_univ, hfd2,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x), fderivWithin_univ,
    norm_iteratedFDerivWithin_zero, fderiv_const_apply, norm_zero]

/-- The model quadratic hyperboloid `hypersurfaceModelHyperboloid m k` has bounded $C^3([-1, 1]^m)$
norm at most $m + 2$. -/
theorem hasBoundedC3NormOnUnitCube_modelHyperboloid (m k : ℕ) :
    HasBoundedC3NormOnUnitCube m (hypersurfaceModelHyperboloid m k) ((m : ℝ) + 2) := by
  rw [hasBoundedC3NormOnUnitCube_iff_of_contDiff
    ((contDiff_modelHyperboloid m k).of_le (by simp))]
  have hG_le := norm_modelHyperboloidFDeriv_le_one m k
  refine ⟨by positivity, fun x hx ↦ ?_⟩
  have hx' := mem_unitFreqCube_iff_abs_le.mp hx
  have hsq_le : ∀ i : Fin m, (x i) ^ 2 ≤ 1 := fun i ↦ by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hx' i)
  have hnorm_sq : ‖x‖ ^ 2 ≤ (m : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]; exact hsq_le i).trans_eq (by simp)
  have hnorm : ‖x‖ ≤ (m : ℝ) + 1 := nonneg_le_nonneg_of_sq_le_sq (by positivity)
    (by simpa [sq] using
      (by nlinarith [Nat.cast_nonneg (α := ℝ) m] : ‖x‖ ^ 2 ≤ ((m : ℝ) + 1) ^ 2))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hypersurfaceModelHyperboloid_apply, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hsum_le : |∑ i : Fin m, (if i.1 < k then -(1 : ℝ) else 1) * (x i) ^ 2| ≤ (m : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
      have h1 : |if i.1 < k then -(1 : ℝ) else 1| = 1 := by split_ifs <;> norm_num
      rw [abs_mul, h1, one_mul, abs_of_nonneg (sq_nonneg _)]
      exact hsq_le i
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [(hasFDerivAt_modelHyperboloid m k x).fderiv]
    exact ((ContinuousLinearMap.le_opNorm _ x).trans
      (by simpa using mul_le_mul hG_le hnorm (norm_nonneg x) zero_le_one)).trans (by linarith)
  · rw [norm_iteratedFDeriv_two_modelHyperboloid m k x]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [norm_iteratedFDeriv_three_modelHyperboloid m k x]
    positivity

/-- Whenever $2 k \le m$, the model quadratic hyperboloid `hypersurfaceModelHyperboloid m k`
satisfies `HasPinchedHessianSignatureOnUnitCube m k` with exact pinching constants
$c_1 = c_2 = 1$. -/
theorem hasPinchedHessianSignatureOnUnitCube_modelHyperboloid {m k : ℕ} (hkm : 2 * k ≤ m) :
    HasPinchedHessianSignatureOnUnitCube m k (hypersurfaceModelHyperboloid m k) 1 1 := by
  let d : Fin m → ℝ := fun i ↦ if i.1 < k then -(1 : ℝ) else 1
  have hd_abs : ∀ j : Fin m, |d j| = 1 := fun j ↦ by
    change |if j.1 < k then -(1 : ℝ) else 1| = 1
    split_ifs <;> norm_num
  let f₁ : Fin k → Fin m := fun j ↦ ⟨j.1, by omega⟩
  have hf₁ : Function.Injective f₁ := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hneg_card : (Finset.univ.filter (fun j : Fin m ↦ d j < 0)).card = k := by
    have heq : Finset.univ.filter (fun j : Fin m ↦ d j < 0) = Finset.univ.image f₁ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        have hlt : i.1 < k := by
          change (if i.1 < k then -(1 : ℝ) else 1) < 0 at hi
          split_ifs at hi with h <;> linarith
        exact ⟨⟨i.1, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        change (if (f₁ j).1 < k then -(1 : ℝ) else 1) < 0
        rw [ite_eq_left j.2]
        norm_num
    rw [heq, Finset.card_image_of_injective _ hf₁, Finset.card_univ, Fintype.card_fin]
  have hpos_card : (Finset.univ.filter (fun j : Fin m ↦ 0 < d j)).card = m - k := by
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m ↦ d j < 0))
        (Finset.univ.filter (fun j : Fin m ↦ 0 < d j)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hunion : Finset.univ.filter (fun j : Fin m ↦ d j < 0) ∪
        Finset.univ.filter (fun j : Fin m ↦ 0 < d j) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, d]
      split_ifs <;> norm_num
    have htot : (Finset.univ.filter (fun j : Fin m ↦ d j < 0)).card +
        (Finset.univ.filter (fun j : Fin m ↦ 0 < d j)).card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨zero_lt_one, le_rfl, fun x hx ↦ ?_⟩
  rw [hypersurfaceHessianMatrix_modelHyperboloid m k hx]
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨j, hj⟩ := exists_hypersurfaceSymmEigenvalues_diagonal_eq d i
    rw [hj, hd_abs j]
    exact ⟨le_rfl, le_rfl⟩
  · rw [hypersurfaceSignature_diagonal, hneg_card, hpos_card]
    exact Nat.min_eq_left (by omega)

/-- Flat-phase sharpness refutation: for every $m \ge 1$, $k \in \mathbb{N}$, and
$c_1, c_2 \in \mathbb{R}$, the identically zero phase fails
`HasPinchedHessianSignatureOnUnitCube m k 0 c₁ c₂`. -/
theorem not_hasPinchedHessianSignatureOnUnitCube_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (c₁ c₂ : ℝ) :
    ¬ HasPinchedHessianSignatureOnUnitCube m k 0 c₁ c₂ := by
  intro h
  have hc₁ : 0 < c₁ := h.1
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ unitFreqCube m :=
    interior_subset (zero_mem_interior_unitFreqCube m)
  have hmat : hypersurfaceHessianMatrix (0 : EuclideanSpace ℝ (Fin m) → ℝ) 0 = 0 := by
    ext i j; simp [hypersurfaceHessianMatrix_apply]
  let i₀ : Fin m := ⟨0, hm⟩
  have hpinch := ((h.2.2 0 h0).1 i₀).1
  rw [hmat, hypersurfaceSymmEigenvalues_zero, abs_zero] at hpinch
  linarith

end ModelHyperboloidAndSharpness

end MeasureTheory
