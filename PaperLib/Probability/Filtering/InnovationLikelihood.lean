module

public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Gaussian Innovation Log-Likelihood and Spectral Identities

Single-step and $K$-step Gaussian innovation log-likelihood functionals, their state-space
specialization along the two-stage Kalman filter recursion, conventional constant-prefactor
rearrangements, univariate Gaussian density bridge, orthogonal-diagonal spectral decompositions,
and expected Mahalanobis quadratic-form and expected log-likelihood identities on probability
spaces.

## Main declarations

- `ProbabilityTheory.gaussianInnovLogLikelihoodStep`,
  `ProbabilityTheory.gaussianInnovLogLikelihood`,
  `ProbabilityTheory.gaussianInnovLogLikelihoodConst`,
  `ProbabilityTheory.stateSpaceInnovLogLikelihood`: single-step, $K$-step, normalization constant,
  and linear state-space Gaussian innovation log-likelihood functionals.
- `ProbabilityTheory.gaussianInnovLogLikelihood_eq_neg_half_mul`,
  `ProbabilityTheory.gaussianInnovLogLikelihood_eq_const_sub`: conventional $K$-step
  constant-prefactor rearrangements.
- `ProbabilityTheory.exp_gaussianInnovLogLikelihoodStep_eq_univariate`,
  `ProbabilityTheory.exp_gaussianInnovLogLikelihoodStep_eq_gaussianPDFReal`,
  `ProbabilityTheory.gaussianInnovLogLikelihood_one_fin_one_one_zero`,
  `ProbabilityTheory.gaussianInnovLogLikelihood_one_fin_one_one_zero_neg`,
  `ProbabilityTheory.exp_gaussianInnovLogLikelihood_one_fin_one_one_zero`: univariate Gaussian
  density bridge and sign-convention calibration at $K = 1$, $n_z = \mathrm{Fin}\,1$, $R_e = I_1$,
  $e = 0$.
- `ProbabilityTheory.det_eq_det_diagonal_of_orthogonal_diagonal`,
  `ProbabilityTheory.det_eq_prod_of_orthogonal_diagonal`,
  `ProbabilityTheory.inv_eq_of_orthogonal_diagonal`,
  `ProbabilityTheory.quadForm_eq_diagonal_of_orthogonal_diagonal`,
  `ProbabilityTheory.quadForm_eq_of_orthogonal_diagonal`,
  `ProbabilityTheory.gaussianInnovLogLikelihoodStep_eq_of_orthogonal_diagonal`,
  `ProbabilityTheory.gaussianInnovLogLikelihood_eq_of_orthogonal_diagonal`,
  `ProbabilityTheory.gaussianInnovLogLikelihoodStep_eq_sum_of_pos`,
  `ProbabilityTheory.gaussianInnovLogLikelihood_eq_sum_of_pos`: orthogonal-diagonal spectral
  identities and positive-eigenvalue scalar coordinate decompositions.
- `ProbabilityTheory.integrable_dotProduct_mulVec`,
  `ProbabilityTheory.integrable_gaussianInnovLogLikelihoodStep`,
  `ProbabilityTheory.integral_dotProduct_inv_mulVec`,
  `ProbabilityTheory.integral_gaussianInnovLogLikelihoodStep`,
  `ProbabilityTheory.integral_gaussianInnovLogLikelihood`: expected Mahalanobis quadratic form
  and expected single-step and $K$-step Gaussian innovation log-likelihood identities.
-/

open Matrix MeasureTheory

namespace ProbabilityTheory

section Definitions

/-- Normalization constant $c_0(K, n_z) = -\frac{1}{2} K |n_z| \log(2\pi)$ for the $K$-step
Gaussian innovation log-likelihood. -/
@[expose] public noncomputable def gaussianInnovLogLikelihoodConst (K : ℕ) (nz : Type*)
    [Fintype nz] : ℝ :=
  -(1 / 2 : ℝ) * (K * Fintype.card nz) * Real.log (2 * Real.pi)

/-- Definitional unfolding of `gaussianInnovLogLikelihoodConst K nz`. -/
public lemma gaussianInnovLogLikelihoodConst_def (K : ℕ) (nz : Type*) [Fintype nz] :
    gaussianInnovLogLikelihoodConst K nz =
      -(1 / 2 : ℝ) * (K * Fintype.card nz) * Real.log (2 * Real.pi) := rfl

variable {nz : Type*} [Fintype nz] [DecidableEq nz]

/-- Single-step Gaussian innovation log-likelihood
$\ell_{\mathrm{innov}}(R_e, e) = -\frac{1}{2}(|n_z|\log(2\pi) + \log(\det R_e)
+ e^\top R_e^{-1} e)$. -/
@[expose] public noncomputable def gaussianInnovLogLikelihoodStep (R_e : Matrix nz nz ℝ)
    (e : nz → ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    ((Fintype.card nz : ℝ) * Real.log (2 * Real.pi) + Real.log R_e.det + dotProduct e (R_e⁻¹ *ᵥ e))

/-- Definitional unfolding of `gaussianInnovLogLikelihoodStep R_e e`. -/
public lemma gaussianInnovLogLikelihoodStep_def (R_e : Matrix nz nz ℝ) (e : nz → ℝ) :
    gaussianInnovLogLikelihoodStep R_e e =
      -(1 / 2 : ℝ) * ((Fintype.card nz : ℝ) * Real.log (2 * Real.pi) + Real.log R_e.det +
        dotProduct e (R_e⁻¹ *ᵥ e)) := rfl

/-- Horizon-$K$ Gaussian innovation log-likelihood
$\mathcal{L}_K(R_e, e) = \sum_{k=0}^{K-1} \ell_{\mathrm{innov}}(R_{e,k}, e_k)$. -/
@[expose] public noncomputable def gaussianInnovLogLikelihood (K : ℕ) (R_e : ℕ → Matrix nz nz ℝ)
    (e : ℕ → nz → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, gaussianInnovLogLikelihoodStep (R_e k) (e k)

/-- Definitional unfolding of `gaussianInnovLogLikelihood K R_e e`. -/
public lemma gaussianInnovLogLikelihood_def (K : ℕ) (R_e : ℕ → Matrix nz nz ℝ) (e : ℕ → nz → ℝ) :
    gaussianInnovLogLikelihood K R_e e =
      ∑ k ∈ Finset.range K, gaussianInnovLogLikelihoodStep (R_e k) (e k) := rfl

/-- At horizon `0`, `gaussianInnovLogLikelihood 0 R_e e = 0`. -/
@[simp, grind =] public lemma gaussianInnovLogLikelihood_zero (R_e : ℕ → Matrix nz nz ℝ)
    (e : ℕ → nz → ℝ) : gaussianInnovLogLikelihood 0 R_e e = 0 := by
  simp [gaussianInnovLogLikelihood_def]

/-- Recursive step `gaussianInnovLogLikelihood (K + 1) R_e e` splits off step `K`. -/
@[simp, grind =] public lemma gaussianInnovLogLikelihood_succ (K : ℕ) (R_e : ℕ → Matrix nz nz ℝ)
    (e : ℕ → nz → ℝ) :
    gaussianInnovLogLikelihood (K + 1) R_e e =
      gaussianInnovLogLikelihood K R_e e + gaussianInnovLogLikelihoodStep (R_e K) (e K) := by
  rw [gaussianInnovLogLikelihood_def, Finset.sum_range_succ, ← gaussianInnovLogLikelihood_def]

/-- Conventional $K$-step Gaussian innovation log-likelihood decomposition separating the constant
$2\pi$-normalization term from the determinant and Mahalanobis sum. -/
public theorem gaussianInnovLogLikelihood_eq_neg_half_mul (K : ℕ) (R_e : ℕ → Matrix nz nz ℝ)
    (e : ℕ → nz → ℝ) :
    gaussianInnovLogLikelihood K R_e e =
      -((K * Fintype.card nz : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range K,
          (Real.log (R_e k).det + dotProduct (e k) ((R_e k)⁻¹ *ᵥ e k)) := by
  rw [gaussianInnovLogLikelihood_def]
  simp only [gaussianInnovLogLikelihoodStep_def, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Constant-prefactor form of the $K$-step Gaussian innovation log-likelihood with prefactor
$c_0(K, n_z) = -\frac{1}{2} K |n_z| \log(2\pi)$. -/
public theorem gaussianInnovLogLikelihood_eq_const_sub (K : ℕ) (R_e : ℕ → Matrix nz nz ℝ)
    (e : ℕ → nz → ℝ) :
    gaussianInnovLogLikelihood K R_e e =
      gaussianInnovLogLikelihoodConst K nz -
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range K,
          (Real.log (R_e k).det + dotProduct (e k) ((R_e k)⁻¹ *ᵥ e k)) := by
  rw [gaussianInnovLogLikelihood_eq_neg_half_mul, gaussianInnovLogLikelihoodConst_def]
  ring

end Definitions

section StateSpaceLogLikelihood

variable {nx nu nw nz : Type*} [Fintype nx] [Fintype nu] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]
  (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
  (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
  (R : ℕ → Matrix nz nz ℝ) (z : ℕ → nz → ℝ)

/-- State-space innovation log-likelihood
$\mathcal{L}_K((R_{e,k})_{k \in \mathbb{N}}, (e_k(z))_{k \in \mathbb{N}})$ associated to linear
state-space parameters and a measurement sequence `z`. -/
@[expose] public noncomputable def stateSpaceInnovLogLikelihood (K : ℕ) : ℝ :=
  gaussianInnovLogLikelihood K (seqInnovCov P₀ F G Θ H R)
    (seqInnovation m₀ P₀ F B u G Θ H R z)

/-- Definitional unfolding of `stateSpaceInnovLogLikelihood`. -/
public lemma stateSpaceInnovLogLikelihood_def (K : ℕ) :
    stateSpaceInnovLogLikelihood m₀ P₀ F B u G Θ H R z K =
      gaussianInnovLogLikelihood K (seqInnovCov P₀ F G Θ H R)
        (seqInnovation m₀ P₀ F B u G Θ H R z) := rfl

/-- At horizon `0`, `stateSpaceInnovLogLikelihood ... 0 = 0`. -/
@[simp, grind =] public lemma stateSpaceInnovLogLikelihood_zero :
    stateSpaceInnovLogLikelihood m₀ P₀ F B u G Θ H R z 0 = 0 :=
  gaussianInnovLogLikelihood_zero _ _

/-- Recursive step of `stateSpaceInnovLogLikelihood` at horizon `K + 1`. -/
@[simp, grind =] public lemma stateSpaceInnovLogLikelihood_succ (K : ℕ) :
    stateSpaceInnovLogLikelihood m₀ P₀ F B u G Θ H R z (K + 1) =
      stateSpaceInnovLogLikelihood m₀ P₀ F B u G Θ H R z K +
        gaussianInnovLogLikelihoodStep (seqInnovCov P₀ F G Θ H R K)
          (seqInnovation m₀ P₀ F B u G Θ H R z K) :=
  gaussianInnovLogLikelihood_succ K _ _

end StateSpaceLogLikelihood

section UnivariateDensityBridge

private lemma exp_neg_half_log {x : ℝ} (hx : 0 < x) :
    Real.exp (-(1 / 2 : ℝ) * Real.log x) = (Real.sqrt x)⁻¹ := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ← Real.exp_neg]
  congr 1
  ring

private lemma inv_unique_apply {nz : Type*} [Fintype nz] [DecidableEq nz] [Unique nz]
    {R_e : Matrix nz nz ℝ} (hR : R_e default default ≠ 0) :
    R_e⁻¹ default default = (R_e default default)⁻¹ := by
  have hmul : R_e * Matrix.of (fun _ _ : nz ↦ (R_e default default)⁻¹) = 1 := by
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ hR
  have hinv := Matrix.inv_eq_right_inv hmul
  simpa only [Matrix.of_apply] using congr_fun (congr_fun hinv default) default

/-- On a one-element measurement index set `[Unique nz]` with positive variance
$\sigma^2 = (R_e)_{\mathrm{default},\mathrm{default}} > 0$, the exponential of
`gaussianInnovLogLikelihoodStep R_e e` coincides pointwise with the univariate centered Gaussian
density $(2\pi\sigma^2)^{-1/2}\exp(-e_0^2 / (2\sigma^2))$. -/
theorem exp_gaussianInnovLogLikelihoodStep_eq_univariate {nz : Type*} [Fintype nz]
    [DecidableEq nz] [Unique nz] {R_e : Matrix nz nz ℝ} (hR : 0 < R_e default default)
    (e : nz → ℝ) :
    Real.exp (gaussianInnovLogLikelihoodStep R_e e) =
      (Real.sqrt (2 * Real.pi * R_e default default))⁻¹ *
        Real.exp (-(e default) ^ 2 / (2 * R_e default default)) := by
  have hdet : R_e.det = R_e default default := Matrix.det_unique R_e
  have hquad : dotProduct e (R_e⁻¹ *ᵥ e) = (e default) ^ 2 / R_e default default := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, inv_unique_apply hR.ne']
    ring
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have harg : gaussianInnovLogLikelihoodStep R_e e =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * R_e default default) +
        -(e default) ^ 2 / (2 * R_e default default) := by
    rw [gaussianInnovLogLikelihoodStep_def, Fintype.card_unique, Nat.cast_one, one_mul, hdet,
      hquad, Real.log_mul h2pi.ne' hR.ne']
    ring
  rw [harg, Real.exp_add, exp_neg_half_log (mul_pos h2pi hR)]

/-- On a one-element measurement index set `[Unique nz]` with positive variance
$\sigma^2 = (R_e)_{\mathrm{default},\mathrm{default}} > 0$, the exponential of
`gaussianInnovLogLikelihoodStep R_e e` coincides pointwise with Mathlib's univariate
`ProbabilityTheory.gaussianPDFReal`. -/
theorem exp_gaussianInnovLogLikelihoodStep_eq_gaussianPDFReal {nz : Type*} [Fintype nz]
    [DecidableEq nz] [Unique nz] {R_e : Matrix nz nz ℝ} (hR : 0 < R_e default default)
    (e : nz → ℝ) :
    Real.exp (gaussianInnovLogLikelihoodStep R_e e) =
      gaussianPDFReal 0 ⟨R_e default default, hR.le⟩ (e default) := by
  rw [exp_gaussianInnovLogLikelihoodStep_eq_univariate hR e,
    congr_fun (gaussianPDFReal_def 0 ⟨R_e default default, hR.le⟩) (e default)]
  simp only [sub_zero]
  rfl

/-- Sign-convention calibration at $K = 1$, $n_z = \mathrm{Fin}\,1$, $R_e = I_1$, and $e = 0$:
the Gaussian innovation log-likelihood equals $-\frac{1}{2}\log(2\pi)$. -/
theorem gaussianInnovLogLikelihood_one_fin_one_one_zero :
    gaussianInnovLogLikelihood 1 (fun _ : ℕ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
  rw [gaussianInnovLogLikelihood_succ, gaussianInnovLogLikelihood_zero, zero_add,
    gaussianInnovLogLikelihoodStep_def]
  simp only [Fintype.card_fin, Nat.cast_one, one_mul, Matrix.det_one, Real.log_one, add_zero,
    zero_dotProduct]

/-- Sign-convention calibration at $K = 1$, $n_z = \mathrm{Fin}\,1$, $R_e = I_1$, and $e = 0$:
the Gaussian innovation log-likelihood is strictly negative. -/
theorem gaussianInnovLogLikelihood_one_fin_one_one_zero_neg :
    gaussianInnovLogLikelihood 1 (fun _ : ℕ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0) < 0 := by
  rw [gaussianInnovLogLikelihood_one_fin_one_one_zero]
  have hlog : 0 < Real.log (2 * Real.pi) :=
    Real.log_pos (by linarith [Real.two_le_pi])
  linarith

/-- Density-normalization calibration at $K = 1$, $n_z = \mathrm{Fin}\,1$, $R_e = I_1$, and $e = 0$:
exponentiating the innovation log-likelihood yields $(2\pi)^{-1/2}$. -/
theorem exp_gaussianInnovLogLikelihood_one_fin_one_one_zero :
    Real.exp (gaussianInnovLogLikelihood 1
      (fun _ : ℕ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0)) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianInnovLogLikelihood_one_fin_one_one_zero]
  exact exp_neg_half_log (by positivity)

end UnivariateDensityBridge

section OrthogonalDiagonalSpectral

variable {nz : Type*} [Fintype nz] [DecidableEq nz]

private lemma inv_diagonal_eq {d : nz → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := nz) (α := ℝ) using 1
  congr 1
  funext i
  exact mul_inv_cancel₀ (hd i)

/-- Under an orthogonal-diagonal factorization $R_e = Q\,\mathrm{diag}(d)\,Q^\top$ with
$Q^\top Q = I$, $\det R_e = \det(\mathrm{diag}(d))$. -/
theorem det_eq_det_diagonal_of_orthogonal_diagonal {R_e Q : Matrix nz nz ℝ} {d : nz → ℝ}
    (hR : R_e = Q * Matrix.diagonal d * Qᵀ) (hQ : Qᵀ * Q = 1) :
    R_e.det = (Matrix.diagonal d).det := by
  have hQdet : Qᵀ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQ, Matrix.det_one]
  rw [hR, Matrix.det_mul, Matrix.det_mul]
  calc
    Q.det * (Matrix.diagonal d).det * Qᵀ.det = (Matrix.diagonal d).det * (Qᵀ.det * Q.det) := by
      ring
    _ = (Matrix.diagonal d).det := by rw [hQdet, mul_one]

/-- Under an orthogonal-diagonal factorization $R_e = Q\,\mathrm{diag}(d)\,Q^\top$ with
$Q^\top Q = I$, $\det R_e = \prod_{i \in n_z} d_i$. -/
theorem det_eq_prod_of_orthogonal_diagonal {R_e Q : Matrix nz nz ℝ} {d : nz → ℝ}
    (hR : R_e = Q * Matrix.diagonal d * Qᵀ) (hQ : Qᵀ * Q = 1) :
    R_e.det = ∏ i : nz, d i := by
  rw [det_eq_det_diagonal_of_orthogonal_diagonal hR hQ, Matrix.det_diagonal]

/-- Under an orthogonal-diagonal factorization $R_e = Q\,\mathrm{diag}(d)\,Q^\top$ with
$Q^\top Q = I$ and $d_i \neq 0$ for all $i$, $R_e^{-1} = Q\,\mathrm{diag}(d^{-1})\,Q^\top$. -/
theorem inv_eq_of_orthogonal_diagonal {R_e Q : Matrix nz nz ℝ} {d : nz → ℝ}
    (hR : R_e = Q * Matrix.diagonal d * Qᵀ) (hQ : Qᵀ * Q = 1) (hd : ∀ i, d i ≠ 0) :
    R_e⁻¹ = Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  refine Matrix.inv_eq_right_inv ?_
  rw [hR]
  calc
    Q * Matrix.diagonal d * Qᵀ * (Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ)
      = Q * (Matrix.diagonal d * ((Qᵀ * Q) * Matrix.diagonal (fun i ↦ (d i)⁻¹))) * Qᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Qᵀ := by
        rw [hQ, Matrix.one_mul]
    _ = Q * (1 : Matrix nz nz ℝ) * Qᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        have hdiag : Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) = (1 : Matrix nz nz ℝ) := by
          convert Matrix.diagonal_one (n := nz) (α := ℝ) using 1
          congr 1; funext i; exact mul_inv_cancel₀ (hd i)
        rw [hdiag]
    _ = 1 := by rw [Matrix.mul_one, hQQ]

/-- Under $R_e = Q\,\mathrm{diag}(d)\,Q^\top$ with $Q^\top Q = I$ and $d_i \neq 0$, the Mahalanobis
quadratic form reduces to the diagonal form in rotated coordinates $\bar{e} = Q^\top e$. -/
theorem quadForm_eq_diagonal_of_orthogonal_diagonal {R_e Q : Matrix nz nz ℝ} {d : nz → ℝ}
    (hR : R_e = Q * Matrix.diagonal d * Qᵀ) (hQ : Qᵀ * Q = 1) (hd : ∀ i, d i ≠ 0) (e : nz → ℝ) :
    dotProduct e (R_e⁻¹ *ᵥ e) = dotProduct (Qᵀ *ᵥ e) ((Matrix.diagonal d)⁻¹ *ᵥ (Qᵀ *ᵥ e)) := by
  rw [inv_eq_of_orthogonal_diagonal hR hQ hd, inv_diagonal_eq hd,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Under $R_e = Q\,\mathrm{diag}(d)\,Q^\top$ with $Q^\top Q = I$ and $d_i \neq 0$, the Mahalanobis
quadratic form splits coordinatewise as $\sum_i (Q^\top e)_i^2 / d_i$. -/
theorem quadForm_eq_of_orthogonal_diagonal {R_e Q : Matrix nz nz ℝ} {d : nz → ℝ}
    (hR : R_e = Q * Matrix.diagonal d * Qᵀ) (hQ : Qᵀ * Q = 1) (hd : ∀ i, d i ≠ 0) (e : nz → ℝ) :
    dotProduct e (R_e⁻¹ *ᵥ e) = ∑ i : nz, (Qᵀ *ᵥ e) i ^ 2 / d i := by
  rw [quadForm_eq_diagonal_of_orthogonal_diagonal hR hQ hd e, inv_diagonal_eq hd]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Single-step Gaussian innovation log-likelihood in orthogonal-diagonal matrix form
with $\bar{e} = Q^\top e$. -/
theorem gaussianInnovLogLikelihoodStep_eq_of_orthogonal_diagonal {R_e Q : Matrix nz nz ℝ}
    {d : nz → ℝ} (hR : R_e = Q * Matrix.diagonal d * Qᵀ) (hQ : Qᵀ * Q = 1) (hd : ∀ i, d i ≠ 0)
    (e : nz → ℝ) :
    gaussianInnovLogLikelihoodStep R_e e =
      -(1 / 2 : ℝ) * ((Fintype.card nz : ℝ) * Real.log (2 * Real.pi) +
        Real.log (Matrix.diagonal d).det +
        dotProduct (Qᵀ *ᵥ e) ((Matrix.diagonal d)⁻¹ *ᵥ (Qᵀ *ᵥ e))) := by
  rw [gaussianInnovLogLikelihoodStep_def, det_eq_det_diagonal_of_orthogonal_diagonal hR hQ,
    quadForm_eq_diagonal_of_orthogonal_diagonal hR hQ hd e]

/-- Horizon-$K$ Gaussian innovation log-likelihood in orthogonal-diagonal matrix form
with $\bar{e}_k = Q_k^\top e_k$. -/
theorem gaussianInnovLogLikelihood_eq_of_orthogonal_diagonal (K : ℕ) {R_e Q : ℕ → Matrix nz nz ℝ}
    {d : ℕ → nz → ℝ} (hR : ∀ k < K, R_e k = Q k * Matrix.diagonal (d k) * (Q k)ᵀ)
    (hQ : ∀ k < K, (Q k)ᵀ * Q k = 1) (hd : ∀ k < K, ∀ i, d k i ≠ 0) (e : ℕ → nz → ℝ) :
    gaussianInnovLogLikelihood K R_e e =
      -((K * Fintype.card nz : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range K,
          (Real.log (Matrix.diagonal (d k)).det +
            dotProduct ((Q k)ᵀ *ᵥ e k) ((Matrix.diagonal (d k))⁻¹ *ᵥ ((Q k)ᵀ *ᵥ e k))) := by
  rw [gaussianInnovLogLikelihood_eq_neg_half_mul]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < K := Finset.mem_range.mp hk
  rw [det_eq_det_diagonal_of_orthogonal_diagonal (hR k hk') (hQ k hk'),
    quadForm_eq_diagonal_of_orthogonal_diagonal (hR k hk') (hQ k hk') (hd k hk') (e k)]

/-- Single-step Gaussian innovation log-likelihood scalar coordinate decomposition under
strictly positive eigenvalues $d_i > 0$. -/
theorem gaussianInnovLogLikelihoodStep_eq_sum_of_pos {R_e Q : Matrix nz nz ℝ} {d : nz → ℝ}
    (hR : R_e = Q * Matrix.diagonal d * Qᵀ) (hQ : Qᵀ * Q = 1) (hd : ∀ i, 0 < d i) (e : nz → ℝ) :
    gaussianInnovLogLikelihoodStep R_e e =
      -((Fintype.card nz : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * ∑ i : nz, (Real.log (d i) + (Qᵀ *ᵥ e) i ^ 2 / d i) := by
  rw [gaussianInnovLogLikelihoodStep_def, det_eq_prod_of_orthogonal_diagonal hR hQ,
    Real.log_prod (fun i _ ↦ (hd i).ne'),
    quadForm_eq_of_orthogonal_diagonal hR hQ (fun i ↦ (hd i).ne') e,
    Finset.sum_add_distrib]
  ring

/-- Horizon-$K$ Gaussian innovation log-likelihood scalar coordinate decomposition under
strictly positive eigenvalues $d_{k,i} > 0$ for all $k < K$ and $i \in n_z$. -/
theorem gaussianInnovLogLikelihood_eq_sum_of_pos (K : ℕ) {R_e Q : ℕ → Matrix nz nz ℝ}
    {d : ℕ → nz → ℝ} (hR : ∀ k < K, R_e k = Q k * Matrix.diagonal (d k) * (Q k)ᵀ)
    (hQ : ∀ k < K, (Q k)ᵀ * Q k = 1) (hd : ∀ k < K, ∀ i, 0 < d k i) (e : ℕ → nz → ℝ) :
    gaussianInnovLogLikelihood K R_e e =
      -((K * Fintype.card nz : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, ∑ i : nz,
          (Real.log (d k i) + ((Q k)ᵀ *ᵥ e k) i ^ 2 / d k i) := by
  rw [gaussianInnovLogLikelihood_eq_neg_half_mul]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < K := Finset.mem_range.mp hk
  rw [det_eq_prod_of_orthogonal_diagonal (hR k hk') (hQ k hk'),
    Real.log_prod (fun i _ ↦ (hd k hk' i).ne'),
    quadForm_eq_of_orthogonal_diagonal (hR k hk') (hQ k hk') (fun i ↦ (hd k hk' i).ne') (e k),
    Finset.sum_add_distrib]

end OrthogonalDiagonalSpectral

section ExpectedLogLikelihood

variable {Ω nz : Type*} [MeasurableSpace Ω] [Fintype nz]

/-- Any quadratic form $\omega \mapsto e(\omega)^\top B\,e(\omega)$ of a coordinatewise $L^2(P)$
random vector is $P$-integrable. -/
theorem integrable_dotProduct_mulVec {P : Measure Ω} (B : Matrix nz nz ℝ) {e : Ω → nz → ℝ}
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) :
    Integrable (fun ω ↦ dotProduct (e ω) (B *ᵥ e ω)) P := by
  have hpt : (fun ω ↦ dotProduct (e ω) (B *ᵥ e ω)) =
      fun ω ↦ ∑ i : nz, ∑ j : nz, B i j * (e ω i * e ω j) := by
    funext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((he i).integrable_mul (he j)).const_mul (B i j)

/-- For a coordinatewise $L^2(P)$ random vector on a finite measure space, the single-step
Gaussian innovation log-likelihood $\omega \mapsto \ell_{\mathrm{innov}}(R_e, e(\omega))$ is
$P$-integrable. -/
theorem integrable_gaussianInnovLogLikelihoodStep [DecidableEq nz] {P : Measure Ω}
    [IsFiniteMeasure P] (R_e : Matrix nz nz ℝ) {e : Ω → nz → ℝ}
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) :
    Integrable (fun ω ↦ gaussianInnovLogLikelihoodStep R_e (e ω)) P := by
  simp only [gaussianInnovLogLikelihoodStep_def]
  exact ((integrable_const _).add (integrable_dotProduct_mulVec R_e⁻¹ he)).const_mul _

/-- Expected Mahalanobis quadratic form: if $e$ is a centered coordinatewise $L^2(P)$ random vector
on a probability space with invertible covariance $\mathrm{Cov}_P(e) = R_e$, then
$\mathbb{E}[e^\top R_e^{-1} e] = |n_z|$. -/
theorem integral_dotProduct_inv_mulVec [DecidableEq nz] {P : Measure Ω} [IsProbabilityMeasure P]
    {R_e : Matrix nz nz ℝ} {e : Ω → nz → ℝ} (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (hmean : vecMean P e = 0) (hcov : vecCov P e = R_e) (hR : IsUnit R_e) :
    ∫ ω, dotProduct (e ω) (R_e⁻¹ *ᵥ e ω) ∂P = Fintype.card nz := by
  have hquad := integral_sub_vecMean_dotProduct_mulVec (P := P) R_e⁻¹ he
  simp only [hmean, sub_zero, hcov] at hquad
  rw [hquad, Matrix.nonsing_inv_mul R_e (R_e.isUnit_iff_isUnit_det.mp hR), Matrix.trace_one]

/-- Expected single-step Gaussian innovation log-likelihood: if $e$ is a centered coordinatewise
$L^2(P)$ random vector on a probability space with invertible covariance
$\mathrm{Cov}_P(e) = R_e$, then
$\mathbb{E}[\ell_{\mathrm{innov}}(R_e, e)] =
-\frac{|n_z|}{2}(\log(2\pi) + 1) - \frac{1}{2}\log(\det R_e)$. -/
theorem integral_gaussianInnovLogLikelihoodStep [DecidableEq nz] {P : Measure Ω}
    [IsProbabilityMeasure P] {R_e : Matrix nz nz ℝ} {e : Ω → nz → ℝ}
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) (hmean : vecMean P e = 0)
    (hcov : vecCov P e = R_e) (hR : IsUnit R_e) :
    ∫ ω, gaussianInnovLogLikelihoodStep R_e (e ω) ∂P =
      -(Fintype.card nz : ℝ) / 2 * (Real.log (2 * Real.pi) + 1) -
        (1 / 2 : ℝ) * Real.log R_e.det := by
  have hint : Integrable (fun ω ↦ dotProduct (e ω) (R_e⁻¹ *ᵥ e ω)) P :=
    integrable_dotProduct_mulVec R_e⁻¹ he
  simp only [gaussianInnovLogLikelihoodStep_def]
  rw [integral_const_mul, integral_add (integrable_const _) hint, integral_const,
    probReal_univ, one_smul, integral_dotProduct_inv_mulVec he hmean hcov hR]
  ring

/-- Expected $K$-step Gaussian innovation log-likelihood: if $e_k$ is a centered coordinatewise
$L^2(P)$ random vector with invertible covariance $\mathrm{Cov}_P(e_k) = R_{e,k}$ for every
$k < K$, then
$\mathbb{E}[\mathcal{L}_K(R_e, e)] =
-\frac{K |n_z|}{2}(\log(2\pi) + 1) - \frac{1}{2}\sum_{k=0}^{K-1}\log(\det R_{e,k})$. -/
theorem integral_gaussianInnovLogLikelihood [DecidableEq nz] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : ℕ) {R_e : ℕ → Matrix nz nz ℝ} {e : ℕ → Ω → nz → ℝ}
    (he : ∀ k < K, ∀ i, MemLp (fun ω ↦ e k ω i) 2 P)
    (hmean : ∀ k < K, vecMean P (e k) = 0)
    (hcov : ∀ k < K, vecCov P (e k) = R_e k)
    (hR : ∀ k < K, IsUnit (R_e k)) :
    ∫ ω, gaussianInnovLogLikelihood K R_e (fun k ↦ e k ω) ∂P =
      -((K * Fintype.card nz : ℝ) / 2) * (Real.log (2 * Real.pi) + 1) -
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, Real.log (R_e k).det := by
  simp only [gaussianInnovLogLikelihood_def]
  rw [integral_finsetSum (Finset.range K) fun k hk ↦
    integrable_gaussianInnovLogLikelihoodStep (R_e k) (he k (Finset.mem_range.mp hk))]
  have hstep : ∀ k ∈ Finset.range K,
      ∫ ω, gaussianInnovLogLikelihoodStep (R_e k) (e k ω) ∂P =
        -(Fintype.card nz : ℝ) / 2 * (Real.log (2 * Real.pi) + 1) -
          (1 / 2 : ℝ) * Real.log (R_e k).det := fun k hk ↦ by
    have hk' := Finset.mem_range.mp hk
    exact integral_gaussianInnovLogLikelihoodStep (he k hk') (hmean k hk') (hcov k hk') (hR k hk')
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

end ExpectedLogLikelihood

section NonVacuityWitness

private def coupledInnovCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private noncomputable def hadamardOrth : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹

private def coupledEigvals : Fin 2 → ℝ := ![3, 1]

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma hadamardOrth_transpose_mul_self : hadamardOrthᵀ * hadamardOrth = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hadamardOrth,
      Matrix.of_apply, Matrix.one_apply, Fin.isValue] <;>
    norm_num [inv_sqrt_two_mul_self]

private lemma coupledInnovCov_eq_spectral :
    coupledInnovCov = hadamardOrth * Matrix.diagonal coupledEigvals * hadamardOrthᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      coupledInnovCov, hadamardOrth, coupledEigvals, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    (norm_num; nlinarith [inv_sqrt_two_mul_self])

private lemma posDef_coupledInnovCov : coupledInnovCov.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [coupledInnovCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ coupledInnovCov *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, coupledInnovCov,
      Matrix.of_apply, Fin.isValue]
    norm_num
    ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

/-- Non-vacuity witness on `Fin 2`: there exists a coupled non-diagonal symmetric positive-definite
matrix $R_e = Q\,\mathrm{diag}(d)\,Q^\top$ with orthogonal $Q$, strictly positive eigenvalues $d$,
and a centered $L^2$ random vector $e$ on a `[Nontrivial]` probability space realizing
$\mathrm{Cov}_P(e) = R_e$ together with the spectral coordinate decomposition, expected Mahalanobis
quadratic form, and expected Gaussian innovation log-likelihood identities. -/
theorem exists_orthogonal_diagonal_innovLogLikelihood_fin_two :
    ∃ (R_e Q : Matrix (Fin 2) (Fin 2) ℝ) (d e₀ : Fin 2 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (e : Ω → Fin 2 → ℝ),
      R_e 0 1 ≠ 0 ∧ R_e.PosDef ∧ R_e = Q * Matrix.diagonal d * Qᵀ ∧ Qᵀ * Q = 1 ∧
      (∀ i, 0 < d i) ∧ R_e.det = ∏ i, d i ∧
      gaussianInnovLogLikelihoodStep R_e e₀ =
        -((Fintype.card (Fin 2) : ℝ) / 2) * Real.log (2 * Real.pi) -
          (1 / 2 : ℝ) * ∑ i : Fin 2, (Real.log (d i) + (Qᵀ *ᵥ e₀) i ^ 2 / d i) ∧
      (∀ i, MemLp (fun ω ↦ e ω i) 2 P) ∧ vecMean P e = 0 ∧ vecCov P e = R_e ∧
      (∫ ω, dotProduct (e ω) (R_e⁻¹ *ᵥ e ω) ∂P = Fintype.card (Fin 2)) ∧
      (∫ ω, gaussianInnovLogLikelihoodStep R_e (e ω) ∂P =
        -(Fintype.card (Fin 2) : ℝ) / 2 * (Real.log (2 * Real.pi) + 1) -
          (1 / 2 : ℝ) * Real.log R_e.det) := by
  let P : Measure (Bool × Bool) :=
    (1 / 4 : ENNReal) •
      (Measure.dirac (true, true) + Measure.dirac (true, false) +
       Measure.dirac (false, true) + Measure.dirac (false, false))
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have hP_eval (f : Bool × Bool → ℝ) :
      ∫ ω, f ω ∂P = (1 / 4 : ℝ) * (f (true, true) + f (true, false) +
        f (false, true) + f (false, false)) := by
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  let z : Bool × Bool → Fin 2 → ℝ := fun p ↦
    ![Real.sqrt 3 * (if p.1 then (1 : ℝ) else -1), if p.2 then (1 : ℝ) else -1]
  let e : Bool × Bool → Fin 2 → ℝ := fun p ↦ hadamardOrth *ᵥ z p
  have hz_mem : ∀ i, MemLp (fun ω ↦ z ω i) 2 P := fun i ↦
    MemLp.of_discrete
  have hz_mean : vecMean P z = 0 := by
    ext i
    rw [vecMean_apply, hP_eval]
    fin_cases i <;> simp [z]
  have hz_cov : vecCov P z = Matrix.diagonal coupledEigvals := by
    ext i j
    rw [vecCov_apply, covariance, hP_eval, hP_eval, hP_eval]
    fin_cases i <;> fin_cases j <;>
      simp only [z, coupledEigvals, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] <;>
      norm_num
  have he_mem : ∀ i, MemLp (fun ω ↦ e ω i) 2 P :=
    memLp_mulVec hadamardOrth hz_mem
  have he_mean : vecMean P e = 0 := by
    rw [vecMean_mulVec hadamardOrth (fun i ↦ (hz_mem i).integrable one_le_two), hz_mean,
      Matrix.mulVec_zero]
  have he_cov : vecCov P e = coupledInnovCov := by
    rw [vecCov_mulVec hadamardOrth hz_mem, hz_cov, ← coupledInnovCov_eq_spectral]
  have hd_pos : ∀ i, 0 < coupledEigvals i := fun i ↦ by
    fin_cases i <;> simp [coupledEigvals]
  exact ⟨coupledInnovCov, hadamardOrth, coupledEigvals, ![1, -1], Bool × Bool, inferInstance,
    inferInstance, P, hP, e, by simp [coupledInnovCov], posDef_coupledInnovCov,
    coupledInnovCov_eq_spectral, hadamardOrth_transpose_mul_self, hd_pos,
    det_eq_prod_of_orthogonal_diagonal coupledInnovCov_eq_spectral hadamardOrth_transpose_mul_self,
    gaussianInnovLogLikelihoodStep_eq_sum_of_pos coupledInnovCov_eq_spectral
      hadamardOrth_transpose_mul_self hd_pos ![1, -1],
    he_mem, he_mean, he_cov,
    integral_dotProduct_inv_mulVec he_mem he_mean he_cov posDef_coupledInnovCov.isUnit,
    integral_gaussianInnovLogLikelihoodStep he_mem he_mean he_cov posDef_coupledInnovCov.isUnit⟩

end NonVacuityWitness

end ProbabilityTheory
