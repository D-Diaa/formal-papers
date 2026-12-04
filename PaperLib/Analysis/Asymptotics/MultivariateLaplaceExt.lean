module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Gaussian Integrals and Laplace's Method

This module develops multivariate real Gaussian integration, Hessian matrix calculus, and
leading-order multivariate Laplace's method on $\mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`):
1. Integrability and exact evaluation of multivariate real Gaussian integrals
   $\int_{\mathbb{R}^N} \exp(-\tfrac{1}{2} x^{\top} A x)\,\mathrm{d}x =
   \sqrt{(2\pi)^N / \det A}$ for every real positive-definite matrix $A$, via orthogonal
   diagonalization into one-dimensional Gaussian integrals.
2. The coordinate Hessian matrix `Asymptotics.hessianMatrix` of a function
   $\Phi : \mathbb{R}^N \to \mathbb{R}$, its symmetry and quadratic-form identity for $C^2$
   phases, positive-definiteness from lower curvature or global quadratic coercivity bounds, and
   the second-order scaling limit $\mu (\Phi(x_0 + \mu^{-1/2} y) - \Phi(x_0)) \to
   \tfrac{1}{2} D^2\Phi(x_0)(y, y)$.
3. Multivariate Laplace's method on $\mathbb{R}^N$ for Banach-space-valued amplitudes, scalar
   asymptotic equivalence $\sim$, the normalized-at-origin specialization, and the Laplace ratio
   limit $\int \mathrm{e}^{-\mu \Phi} f / \int \mathrm{e}^{-\mu \Phi} \to f(x_0)$.
4. Concrete nontrivial positive and sharpness negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Asymptotics.integrable_exp_neg_half_quadForm_posDef`,
  `Asymptotics.integral_exp_neg_half_quadForm_posDef`: integrability and exact value of the
  multivariate real Gaussian integral for positive-definite matrices.
- `Asymptotics.hessianMatrix`, `Asymptotics.hessianMatrix_def`, `Asymptotics.hessianMatrix_apply`,
  `Asymptotics.isHermitian_hessianMatrix`, `Asymptotics.dotProduct_mulVec_hessianMatrix`,
  `Asymptotics.posDef_hessianMatrix_of_lower_bound`,
  `Asymptotics.posDef_hessianMatrix_of_quadratic_lower_bound`,
  `Asymptotics.det_hessianMatrix_pos_of_quadratic_lower_bound`,
  `Asymptotics.tendsto_mul_sub_inv_sqrt_smul`: Hessian matrix API, positive-definiteness from
  quadratic lower bounds, and second-order scaling limit.
- `Asymptotics.tendsto_multivariateLaplace`,
  `Asymptotics.isEquivalent_multivariateLaplace`,
  `Asymptotics.isEquivalent_multivariateLaplace_zero`,
  `Asymptotics.tendsto_div_multivariateLaplace`: Banach-space-valued multivariate Laplace's method,
  scalar asymptotic equivalences, and Laplace ratio limit.
- `Asymptotics.isEquivalent_multivariateLaplace_half_norm_sq_fin2`,
  `Asymptotics.not_isEquivalent_multivariateLaplace_unnormalized_shift`,
  `Asymptotics.not_integrable_exp_neg_half_norm_sq_mul_exp_exp`: nontrivial positive and
  hypothesis-sharpness negative witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Pointwise

namespace Asymptotics

/-! ### 1. Multivariate Gaussian Integral for Positive-Definite Matrices -/

section MultivariateGaussian

private lemma dotProduct_mulVec_eigenvectorBasis_repr_symm {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (y : Fin N → ℝ) :
    dotProduct (hA.eigenvectorBasis.repr.symm (WithLp.toLp 2 y)).ofLp
      (A.mulVec (hA.eigenvectorBasis.repr.symm (WithLp.toLp 2 y)).ofLp) =
      ∑ i : Fin N, hA.eigenvalues i * (y i) ^ 2 := by
  let b := hA.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin N) := b.repr.symm (WithLp.toLp 2 y)
  have hx_sum : x = ∑ i : Fin N, y i • b i := by
    simpa [x] using (b.sum_repr_symm (WithLp.toLp 2 y)).symm
  have hmul : A.mulVec x.ofLp = (∑ i : Fin N, (y i * hA.eigenvalues i) • b i).ofLp := by
    have h1 : x.ofLp = ∑ i : Fin N, y i • (b i).ofLp := by rw [hx_sum]; ext k; simp
    rw [h1, Matrix.mulVec_sum]
    have hterm : ∀ i : Fin N, A.mulVec (y i • (b i).ofLp) =
        (y i * hA.eigenvalues i) • (b i).ofLp := fun i ↦ by
      rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul]
    simp_rw [hterm]; ext k; simp
  have hinner : dotProduct x.ofLp (A.mulVec x.ofLp) =
      inner ℝ x (∑ i : Fin N, (y i * hA.eigenvalues i) • b i) := by
    rw [hmul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  rw [hinner, hx_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  have hterm : ∀ j : Fin N, inner ℝ (y i • b i) ((y j * hA.eigenvalues j) • b j) =
      if j = i then hA.eigenvalues i * (y i) ^ 2 else 0 := fun j ↦ by
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hji : j = i
    · subst hji; simp [b.orthonormal.1 j]; ring
    · rw [b.orthonormal.2 (Ne.symm hji)]; simp [hji]
  simp_rw [hterm]; simp

private lemma exp_neg_half_quadForm_repr_symm {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (y : Fin N → ℝ) :
    Real.exp (-(1 / 2 : ℝ) * dotProduct
      (hA.eigenvectorBasis.repr.symm (WithLp.toLp 2 y)).ofLp
      (A.mulVec (hA.eigenvectorBasis.repr.symm (WithLp.toLp 2 y)).ofLp)) =
      ∏ i : Fin N, Real.exp (-(hA.eigenvalues i / 2) * (y i) ^ 2) := by
  rw [dotProduct_mulVec_eigenvectorBasis_repr_symm hA y, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring

/-- The multivariate real Gaussian density $x \mapsto \exp(-\tfrac{1}{2} x^{\top} A x)$ is
Lebesgue integrable on `EuclideanSpace ℝ (Fin N)` whenever $A$ is positive definite. -/
theorem integrable_exp_neg_half_quadForm_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (-(1 / 2 : ℝ) * dotProduct x.ofLp (A.mulVec x.ofLp))) volume := by
  let e : (Fin N → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin N) :=
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).trans
      hA.isHermitian.eigenvectorBasis.repr.symm.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin N)).trans
      hA.isHermitian.eigenvectorBasis.measurePreserving_repr_symm
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (-(1 / 2 : ℝ) * dotProduct x.ofLp (A.mulVec x.ofLp))) ∘ e) =
      fun y : Fin N → ℝ ↦
        ∏ i : Fin N, Real.exp (-(hA.isHermitian.eigenvalues i / 2) * (y i) ^ 2) :=
    funext fun y ↦ exp_neg_half_quadForm_repr_symm hA.isHermitian y
  rw [hcomp]
  exact Integrable.fintype_prod fun i ↦
    integrable_exp_neg_mul_sq (half_pos (hA.eigenvalues_pos i))

/-- Exact evaluation of the multivariate real Gaussian integral: for every positive-definite real
$N \times N$ matrix $A$,
$\int_{\mathbb{R}^N} \exp(-\tfrac{1}{2} x^{\top} A x)\,\mathrm{d}x =
\sqrt{(2\pi)^N / \det A}$. -/
theorem integral_exp_neg_half_quadForm_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) :
    (∫ x : EuclideanSpace ℝ (Fin N),
      Real.exp (-(1 / 2 : ℝ) * dotProduct x.ofLp (A.mulVec x.ofLp))) =
      Real.sqrt ((2 * Real.pi) ^ N / A.det) := by
  let e : (Fin N → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin N) :=
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).trans
      hA.isHermitian.eigenvectorBasis.repr.symm.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin N)).trans
      hA.isHermitian.eigenvectorBasis.measurePreserving_repr_symm
  rw [← hmp.integral_comp e.measurableEmbedding]
  simp_rw [show ∀ y : Fin N → ℝ,
      Real.exp (-(1 / 2 : ℝ) * dotProduct (e y).ofLp (A.mulVec (e y).ofLp)) =
        ∏ i : Fin N, Real.exp (-(hA.isHermitian.eigenvalues i / 2) * (y i) ^ 2) from
    fun y ↦ exp_neg_half_quadForm_repr_symm hA.isHermitian y]
  rw [integral_fintype_prod_volume_eq_prod (f := fun i (t : ℝ) ↦
    Real.exp (-(hA.isHermitian.eigenvalues i / 2) * t ^ 2))]
  simp_rw [show ∀ i : Fin N, (∫ x : ℝ, Real.exp (-(hA.isHermitian.eigenvalues i / 2) * x ^ 2)) =
      Real.sqrt (2 * Real.pi / hA.isHermitian.eigenvalues i) from fun i ↦ by
    rw [integral_gaussian]; congr 1; field_simp [(hA.eigenvalues_pos i).ne']]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ 2 * Real.pi / hA.isHermitian.eigenvalues i :=
    fun i _ ↦ div_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (hA.eigenvalues_pos i).le
  rw [← Real.sqrt_prod Finset.univ hnn, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hA.isHermitian.det_eq_prod_eigenvalues]
  simp

private lemma integrable_exp_neg_half_const_mul_norm_sq {N : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-c * ‖x‖ ^ 2)) volume := by
  have hA : (Matrix.diagonal (fun _ : Fin N ↦ (2 * c))).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ IsSelfAdjoint.all _))
      fun w hw ↦ by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
        have hsum : dotProduct (star w) ((Matrix.diagonal (fun _ : Fin N ↦ 2 * c)).mulVec w) =
            ∑ j : Fin N, (2 * c) * (w j) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum]
        exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_nonneg zero_le_two hc.le) (sq_nonneg _))
          ⟨i, Finset.mem_univ i, mul_pos (mul_pos zero_lt_two hc) (sq_pos_of_ne_zero hi)⟩
  refine (integrable_exp_neg_half_quadForm_posDef hA).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only; congr 1
  have hdot : dotProduct x.ofLp ((Matrix.diagonal (fun _ : Fin N ↦ 2 * c)).mulVec x.ofLp) =
      (2 * c) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot]; ring

end MultivariateGaussian

/-! ### 2. Coordinate Hessian Matrix and Second-Order Scaling Limit -/

section HessianMatrix

/-- The coordinate Hessian matrix of a scalar function $\Phi : \mathbb{R}^N \to \mathbb{R}$ at $x$,
with $(i, j)$-entry $D^2\Phi(x)(e_i, e_j)$. -/
@[expose] noncomputable def hessianMatrix {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional equation for `Asymptotics.hessianMatrix`. -/
theorem hessianMatrix_def {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    hessianMatrix Φ x = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

@[simp, grind =]
theorem hessianMatrix_apply {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    hessianMatrix Φ x i j =
      fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- The Hessian matrix of a function that is $C^2$ at $x$ is symmetric (Hermitian). -/
theorem isHermitian_hessianMatrix {N : ℕ} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hΦ : ContDiffAt ℝ 2 Φ x) :
    (hessianMatrix Φ x).IsHermitian := by
  have hsymm : IsSymmSndFDerivAt ℝ Φ x := hΦ.isSymmSndFDerivAt (by simp)
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, hessianMatrix_apply]
  exact hsymm (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Quadratic-form identity: $v^{\top} H_\Phi(x) v = D^2\Phi(x)(v, v)$ for every
$v \in \mathbb{R}^N$. -/
theorem dotProduct_mulVec_hessianMatrix {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x v : EuclideanSpace ℝ (Fin N)) :
    dotProduct v.ofLp ((hessianMatrix Φ x).mulVec v.ofLp) =
      fderiv ℝ (fderiv ℝ Φ) x v v := by
  have hv : v = ∑ i : Fin N, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    hessianMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A $C^2$ function whose second Fréchet derivative at $x$ satisfies the uniform lower bound
$\Lambda \|v\|^2 \le D^2\Phi(x)(v, v)$ ($\Lambda > 0$) has a positive-definite Hessian matrix at
$x$. -/
theorem posDef_hessianMatrix_of_lower_bound {N : ℕ} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {Λ : ℝ} (hΦ : ContDiffAt ℝ 2 Φ x) (hΛ : 0 < Λ)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin N),
      Λ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ Φ) x v v) :
    (hessianMatrix Φ x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_hessianMatrix hΦ) fun w hw ↦ ?_
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 w
  have hv_ne : v ≠ 0 := fun h ↦ hw (by simpa [v] using congrArg WithLp.ofLp h)
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have h1 : 0 < Λ * ‖v‖ ^ 2 := mul_pos hΛ hnorm_pos
  have h2 : Λ * ‖v‖ ^ 2 ≤ dotProduct w ((hessianMatrix Φ x).mulVec w) := by
    simpa [v] using (hbound v).trans_eq (dotProduct_mulVec_hessianMatrix Φ x v).symm
  simpa using h1.trans_le h2

private lemma directional_contDiffAt_two {N : ℕ} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hΦ : ContDiffAt ℝ 2 Φ x₀)
    (y : EuclideanSpace ℝ (Fin N)) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ Φ (x₀ + t • y)) 0 := by
  have hlin : ContDiffAt ℝ 2 (fun t : ℝ ↦ x₀ + t • y) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hΦ0 : ContDiffAt ℝ 2 Φ (x₀ + (0 : ℝ) • y) := by simpa using hΦ
  exact hΦ0.comp 0 hlin

private lemma directional_deriv_zero {N : ℕ} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hΦ : ContDiffAt ℝ 2 Φ x₀)
    (y : EuclideanSpace ℝ (Fin N)) :
    deriv (fun t : ℝ ↦ Φ (x₀ + t • y)) 0 = fderiv ℝ Φ x₀ y := by
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x₀
  have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ x₀) (x₀ + (0 : ℝ) • y) := by
    simpa using (hΦ.differentiableAt (by norm_num)).hasFDerivAt
  exact (hdΦ.comp_hasDerivAt 0 hline).deriv

private lemma directional_iteratedDeriv_two_zero {N : ℕ} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hΦ : ContDiffAt ℝ 2 Φ x₀)
    (y : EuclideanSpace ℝ (Fin N)) :
    iteratedDeriv 2 (fun t : ℝ ↦ Φ (x₀ + t • y)) 0 = fderiv ℝ (fderiv ℝ Φ) x₀ y y := by
  have hline_at : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ + s • y) y t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x₀
  obtain ⟨u, hu_nhds, hu_on⟩ := hΦ.contDiffOn (m := (2 : ℕ)) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hcont_line : Continuous (fun t : ℝ ↦ x₀ + t • y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • y ∈ Metric.ball x₀ r :=
    ((Metric.isOpen_ball (x := x₀) (ε := r)).preimage hcont_line).mem_nhds
      (by simpa using (Metric.mem_ball_self (x := x₀) hr_pos))
  have hderiv_ev : deriv (fun s : ℝ ↦ Φ (x₀ + s • y)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ fderiv ℝ Φ (x₀ + t • y) y := by
    filter_upwards [hmem] with t ht
    have hdiff : DifferentiableAt ℝ Φ (x₀ + t • y) :=
      ((hu_on.mono hr_sub).contDiffAt
        ((Metric.isOpen_ball (x := x₀) (ε := r)).mem_nhds ht)).differentiableAt (by norm_num)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t (hline_at t)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq]
  have hfderiv_c1 : ContDiffAt ℝ 1 (fderiv ℝ Φ) x₀ := by
    simpa using hΦ.fderiv_right (m := (1 : ℕ)) (by norm_num)
  have hfderiv_diff : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) x₀) (x₀ + (0 : ℝ) • y) := by
    simpa using (hfderiv_c1.differentiableAt one_ne_zero).hasFDerivAt
  have heval : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Φ (x₀ + t • y)) (fderiv ℝ (fderiv ℝ Φ) x₀ y) 0 :=
    hfderiv_diff.comp_hasDerivAt 0 (hline_at 0)
  have happly : HasDerivAt (fun t : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ y) (fderiv ℝ Φ (x₀ + t • y)))
      ((ContinuousLinearMap.apply ℝ ℝ y) (fderiv ℝ (fderiv ℝ Φ) x₀ y)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp_hasDerivAt 0 heval
  exact happly.deriv

private lemma directional_peano_quadratic {N : ℕ} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hΦ : ContDiffAt ℝ 2 Φ x₀) (hΦ_d1 : fderiv ℝ Φ x₀ = 0)
    (y : EuclideanSpace ℝ (Fin N)) :
    (fun t : ℝ ↦ Φ (x₀ + t • y) - Φ x₀ - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ Φ) x₀ y y * t ^ 2)
      =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ Φ (x₀ + t • y)
  have hg_c2 : ContDiffAt ℝ 2 g 0 := directional_contDiffAt_two hΦ y
  obtain ⟨u, hu_nhds, hu_on⟩ := hg_c2.contDiffOn (m := (2 : ℕ)) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have h0B : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr_pos
  have htaylor := taylor_isLittleO (convex_ball (0 : ℝ) r) h0B (hu_on.mono hr_sub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds h0B)] at htaylor
  refine (htaylor.congr_left fun t ↦ ?_).congr_right fun t ↦ by simp
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0B,
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0B,
    iteratedDeriv_one]
  have hg0 : g 0 = Φ x₀ := by simp [g]
  have hd1 : deriv g 0 = 0 := by rw [directional_deriv_zero hΦ y, hΦ_d1]; simp
  have hd2 : iteratedDeriv 2 g 0 = fderiv ℝ (fderiv ℝ Φ) x₀ y y :=
    directional_iteratedDeriv_two_zero hΦ y
  rw [hg0, hd1, hd2]
  simp only [Nat.factorial, smul_eq_mul, sub_zero]
  ring

/-- Second-order scaling limit along rays: if $\Phi$ is $C^2$ at $x_0$ with $D\Phi(x_0) = 0$, then
$\mu \bigl(\Phi(x_0 + \mu^{-1/2} y) - \Phi(x_0)\bigr) \to \tfrac{1}{2} D^2\Phi(x_0)(y, y)$ as
$\mu \to +\infty$ for every $y \in \mathbb{R}^N$. -/
theorem tendsto_mul_sub_inv_sqrt_smul {N : ℕ} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hΦ : ContDiffAt ℝ 2 Φ x₀) (hΦ_d1 : fderiv ℝ Φ x₀ = 0)
    (y : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun μ : ℝ ↦ μ * (Φ (x₀ + (Real.sqrt μ)⁻¹ • y) - Φ x₀)) atTop
      (𝓝 ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ Φ) x₀ y y)) := by
  have hpeano := directional_peano_quadratic hΦ hΦ_d1 y
  have hinv_sqrt : Tendsto (fun μ : ℝ ↦ (Real.sqrt μ)⁻¹) atTop (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦ (Real.sqrt_eq_rpow x).symm
    exact tendsto_inv_atTop_zero.comp hsqrt
  have hdiv : Tendsto (fun t : ℝ ↦
      (Φ (x₀ + t • y) - Φ x₀ - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ Φ) x₀ y y * t ^ 2) / t ^ 2)
      (𝓝 (0 : ℝ)) (𝓝 0) := hpeano.tendsto_div_nhds_zero
  have hcomp : Tendsto (fun μ : ℝ ↦
      (Φ (x₀ + (Real.sqrt μ)⁻¹ • y) - Φ x₀ -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ Φ) x₀ y y * ((Real.sqrt μ)⁻¹) ^ 2) /
      ((Real.sqrt μ)⁻¹) ^ 2) atTop (𝓝 0) := hdiv.comp hinv_sqrt
  have hadd := hcomp.add_const ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ Φ) x₀ y y)
  rw [zero_add] at hadd
  refine hadd.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ ?_)
  dsimp only
  have hsq : ((Real.sqrt μ)⁻¹) ^ 2 = μ⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hμ.le]
  rw [hsq, div_inv_eq_mul]
  field_simp [hμ.ne']
  ring

/-- If $\Phi$ is $C^2$ at $x_0$ with $D\Phi(x_0) = 0$ and satisfies the global quadratic lower
bound $\Phi(x_0) + \tfrac{\Lambda}{2} \|x - x_0\|^2 \le \Phi(x)$ ($\Lambda > 0$), then
$H_\Phi(x_0)$ is positive definite. -/
theorem posDef_hessianMatrix_of_quadratic_lower_bound {N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {Λ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ x₀) (hΦ_d1 : fderiv ℝ Φ x₀ = 0) (hΛ : 0 < Λ)
    (hΦ_quad : ∀ x, Φ x₀ + (Λ / 2) * ‖x - x₀‖ ^ 2 ≤ Φ x) :
    (hessianMatrix Φ x₀).PosDef := by
  refine posDef_hessianMatrix_of_lower_bound hΦ hΛ fun v ↦ ?_
  have hlim := tendsto_mul_sub_inv_sqrt_smul hΦ hΦ_d1 v
  have hle : (Λ / 2) * ‖v‖ ^ 2 ≤ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ Φ) x₀ v v := by
    refine ge_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ ?_)
    have hq := hΦ_quad (x₀ + (Real.sqrt μ)⁻¹ • v)
    have hnorm : ‖x₀ + (Real.sqrt μ)⁻¹ • v - x₀‖ ^ 2 = μ⁻¹ * ‖v‖ ^ 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_pow, inv_pow, Real.sq_sqrt hμ.le]
    rw [hnorm] at hq
    have hsub : (Λ / 2) * (μ⁻¹ * ‖v‖ ^ 2) ≤ Φ (x₀ + (Real.sqrt μ)⁻¹ • v) - Φ x₀ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hμ.le
    calc (Λ / 2) * ‖v‖ ^ 2
        = μ * ((Λ / 2) * (μ⁻¹ * ‖v‖ ^ 2)) := by field_simp [hμ.ne']
      _ ≤ μ * (Φ (x₀ + (Real.sqrt μ)⁻¹ • v) - Φ x₀) := hmul
  linarith

/-- Positivity of the Hessian determinant under a global quadratic lower bound at a $C^2$ critical
point. -/
theorem det_hessianMatrix_pos_of_quadratic_lower_bound {N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {Λ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ x₀) (hΦ_d1 : fderiv ℝ Φ x₀ = 0) (hΛ : 0 < Λ)
    (hΦ_quad : ∀ x, Φ x₀ + (Λ / 2) * ‖x - x₀‖ ^ 2 ≤ Φ x) :
    0 < (hessianMatrix Φ x₀).det :=
  (posDef_hessianMatrix_of_quadratic_lower_bound hΦ hΦ_d1 hΛ hΦ_quad).det_pos

end HessianMatrix

/-! ### 3. Multivariate Laplace's Method on `EuclideanSpace ℝ (Fin N)` -/

section MultivariateLaplace

private lemma integrable_exp_neg_mul_smul_of_quad_ge {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {Λ μ₀ μ : ℝ} (hΦ_meas : AEMeasurable Φ volume) (hΛ : 0 < Λ)
    (hΦ_quad : ∀ x, Φ x₀ + (Λ / 2) * ‖x - x₀‖ ^ 2 ≤ Φ x)
    {f : EuclideanSpace ℝ (Fin N) → E}
    (hf_int : Integrable (fun x ↦ Real.exp (-μ₀ * Φ x) • f x) volume) (hμ : μ₀ ≤ μ) :
    Integrable (fun x ↦ Real.exp (-μ * Φ x) • f x) volume := by
  have hident : ∀ x, Real.exp (-μ * Φ x) • f x =
      Real.exp (-(μ - μ₀) * Φ x) • (Real.exp (-μ₀ * Φ x) • f x) := fun x ↦ by
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.exp (-μ * Φ x) • f x) volume := by
    simp_rw [hident]
    exact (Real.continuous_exp.measurable.comp_aemeasurable
      (hΦ_meas.const_mul (-(μ - μ₀)))).aestronglyMeasurable.smul hf_int.aestronglyMeasurable
  refine Integrable.mono' (hf_int.norm.const_mul (Real.exp (-(μ - μ₀) * Φ x₀))) hmeas
    (Eventually.of_forall fun x ↦ ?_)
  rw [hident x, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hmin : Φ x₀ ≤ Φ x := by
    have : 0 ≤ (Λ / 2) * ‖x - x₀‖ ^ 2 := by positivity
    linarith [hΦ_quad x]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmin (neg_nonpos.mpr (sub_nonneg.mpr hμ))))
    (norm_nonneg _)

private lemma tendsto_rpow_mul_exp_neg_mul_zero (p : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun μ : ℝ ↦ μ ^ p * Real.exp (-c * μ)) atTop (𝓝 0) := by
  have hcomp := (isLittleO_rpow_exp_atTop p).comp_tendsto (tendsto_id.const_mul_atTop hc)
  have hlim := hcomp.tendsto_div_nhds_zero.const_mul (c ^ (-p))
  rw [mul_zero] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.mul_rpow hc.le hμ.le, Real.rpow_neg hc.le, neg_mul, Real.exp_neg]
  field_simp [(Real.rpow_pos_of_pos hc p).ne', (Real.exp_pos (c * μ)).ne']

private lemma tendsto_multivariateLaplace_tail {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {Λ μ₀ r : ℝ} (hΦ_meas : AEMeasurable Φ volume) (hΛ : 0 < Λ) (hr : 0 < r)
    (hΦ_quad : ∀ x, Φ x₀ + (Λ / 2) * ‖x - x₀‖ ^ 2 ≤ Φ x)
    {f : EuclideanSpace ℝ (Fin N) → E}
    (hf_int : Integrable (fun x ↦ Real.exp (-μ₀ * Φ x) • f x) volume) :
    Tendsto (fun μ : ℝ ↦ (μ ^ ((N : ℝ) / 2) * Real.exp (μ * Φ x₀)) •
      ∫ x in (Metric.ball x₀ r)ᶜ, Real.exp (-μ * Φ x) • f x) atTop (𝓝 0) := by
  let c : ℝ := (Λ / 2) * r ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  let I₀ : ℝ := ∫ x in (Metric.ball x₀ r)ᶜ, ‖Real.exp (-μ₀ * Φ x) • f x‖
  have hdecay : Tendsto (fun μ : ℝ ↦
      Real.exp (μ₀ * (Φ x₀ + c)) * I₀ * (μ ^ ((N : ℝ) / 2) * Real.exp (-c * μ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_zero ((N : ℝ) / 2) hc).const_mul
      (Real.exp (μ₀ * (Φ x₀ + c)) * I₀)
  refine squeeze_zero_norm' ?_ hdecay
  filter_upwards [eventually_ge_atTop (max μ₀ 1)] with μ hμ
  have hμ₀ : μ₀ ≤ μ := (le_max_left _ _).trans hμ
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hμ)
  have hint_μ : IntegrableOn (fun x ↦ Real.exp (-μ * Φ x) • f x) (Metric.ball x₀ r)ᶜ volume :=
    (integrable_exp_neg_mul_smul_of_quad_ge hΦ_meas hΛ hΦ_quad hf_int hμ₀).integrableOn
  have hnorm_bound : ‖∫ x in (Metric.ball x₀ r)ᶜ, Real.exp (-μ * Φ x) • f x‖ ≤
      Real.exp (-(μ - μ₀) * (Φ x₀ + c)) * I₀ := by
    calc ‖∫ x in (Metric.ball x₀ r)ᶜ, Real.exp (-μ * Φ x) • f x‖
        ≤ ∫ x in (Metric.ball x₀ r)ᶜ, ‖Real.exp (-μ * Φ x) • f x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in (Metric.ball x₀ r)ᶜ,
            Real.exp (-(μ - μ₀) * (Φ x₀ + c)) * ‖Real.exp (-μ₀ * Φ x) • f x‖ := by
          refine integral_mono_ae hint_μ.norm
            (hf_int.integrableOn.norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
          have hdist : r ≤ ‖x - x₀‖ := by
            simpa [Metric.mem_ball, dist_eq_norm] using hx
          have hΦx : Φ x₀ + c ≤ Φ x := by
            have hsq : r ^ 2 ≤ ‖x - x₀‖ ^ 2 := sq_le_sq' (by linarith) hdist
            have : c ≤ (Λ / 2) * ‖x - x₀‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (half_pos hΛ).le
            linarith [hΦ_quad x]
          have hident : Real.exp (-μ * Φ x) • f x =
              Real.exp (-(μ - μ₀) * Φ x) • (Real.exp (-μ₀ * Φ x) • f x) := by
            rw [smul_smul, ← Real.exp_add]; congr 2; ring
          rw [hident, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hΦx
              (neg_nonpos.mpr (sub_nonneg.mpr hμ₀)))) (norm_nonneg _)
      _ = Real.exp (-(μ - μ₀) * (Φ x₀ + c)) * I₀ := integral_const_mul _ _
  rw [norm_smul, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hμ_pos.le _) (Real.exp_pos _).le)]
  have hexp : Real.exp (μ * Φ x₀) * Real.exp (-(μ - μ₀) * (Φ x₀ + c)) =
      Real.exp (μ₀ * (Φ x₀ + c)) * Real.exp (-c * μ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc μ ^ ((N : ℝ) / 2) * Real.exp (μ * Φ x₀) *
        ‖∫ x in (Metric.ball x₀ r)ᶜ, Real.exp (-μ * Φ x) • f x‖
      ≤ μ ^ ((N : ℝ) / 2) * Real.exp (μ * Φ x₀) *
          (Real.exp (-(μ - μ₀) * (Φ x₀ + c)) * I₀) := by
        gcongr
    _ = Real.exp (μ₀ * (Φ x₀ + c)) * I₀ * (μ ^ ((N : ℝ) / 2) * Real.exp (-c * μ)) := by
        calc μ ^ ((N : ℝ) / 2) * Real.exp (μ * Φ x₀) *
              (Real.exp (-(μ - μ₀) * (Φ x₀ + c)) * I₀)
            = μ ^ ((N : ℝ) / 2) * (Real.exp (μ * Φ x₀) *
                Real.exp (-(μ - μ₀) * (Φ x₀ + c))) * I₀ := by ring
          _ = μ ^ ((N : ℝ) / 2) * (Real.exp (μ₀ * (Φ x₀ + c)) * Real.exp (-c * μ)) * I₀ := by
              rw [hexp]
          _ = Real.exp (μ₀ * (Φ x₀ + c)) * I₀ * (μ ^ ((N : ℝ) / 2) * Real.exp (-c * μ)) := by
              ring

private lemma integral_rescaled_ball_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {f : EuclideanSpace ℝ (Fin N) → E} {r μ : ℝ} (hμ : 0 < μ) :
    (∫ y : EuclideanSpace ℝ (Fin N),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt μ * r)).indicator
        (fun y ↦ Real.exp (-μ * (Φ (x₀ + (Real.sqrt μ)⁻¹ • y) - Φ x₀)) •
          f (x₀ + (Real.sqrt μ)⁻¹ • y)) y) =
      (μ ^ ((N : ℝ) / 2) * Real.exp (μ * Φ x₀)) •
        ∫ x in Metric.ball x₀ r, Real.exp (-μ * Φ x) • f x := by
  have hs_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hpow : μ ^ ((N : ℝ) / 2) = (Real.sqrt μ) ^ N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hμ.le]; congr 1; ring
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by
    simp [finrank_euclideanSpace]
  have hball_eq : (Real.sqrt μ)⁻¹ • Metric.ball (0 : EuclideanSpace ℝ (Fin N))
      (Real.sqrt μ * r) = Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hs_pos.ne'), inv_inv,
      Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hs_pos.le]
    exact ⟨fun h ↦ (mul_lt_mul_iff_right₀ hs_pos).mp h, fun h ↦ mul_lt_mul_of_pos_left h hs_pos⟩
  have hshift : (∫ x in Metric.ball x₀ r, Real.exp (-μ * Φ x) • f x) =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
        Real.exp (-μ * Φ (x₀ + z)) • f (x₀ + z) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_add_left_eq_self _ x₀]
    congr 1; ext z
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r
    · rw [indicator_of_mem (by simpa [Metric.mem_ball, dist_eq_norm] using hz :
        x₀ + z ∈ Metric.ball x₀ r), indicator_of_mem hz]
    · rw [indicator_of_notMem (by simpa [Metric.mem_ball, dist_eq_norm] using hz :
        x₀ + z ∉ Metric.ball x₀ r), indicator_of_notMem hz]
  rw [integral_indicator (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin N)))).measurableSet,
    Measure.setIntegral_comp_smul_of_pos volume
      (fun z : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-μ * (Φ (x₀ + z) - Φ x₀)) • f (x₀ + z))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt μ * r)) (inv_pos.mpr hs_pos),
    hfinrank, hball_eq, inv_pow, inv_inv, hshift, hpow, mul_smul]
  refine congrArg (fun v : E ↦ (Real.sqrt μ) ^ N • v) ?_
  rw [← integral_smul]
  refine setIntegral_congr_fun
    (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (ε := r)).measurableSet fun z _ ↦ ?_
  rw [smul_smul, ← Real.exp_add]; congr 2; ring

private lemma tendsto_multivariateLaplace_local {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {Λ μ₀ r M : ℝ} (hΦ_meas : AEMeasurable Φ volume)
    (hΦ_c2 : ContDiffAt ℝ 2 Φ x₀) (hΦ_d1 : fderiv ℝ Φ x₀ = 0) (hΛ : 0 < Λ) (hr : 0 < r)
    (hΦ_quad : ∀ x, Φ x₀ + (Λ / 2) * ‖x - x₀‖ ^ 2 ≤ Φ x)
    {f : EuclideanSpace ℝ (Fin N) → E} (hf_cont : ContinuousAt f x₀)
    (hf_int : Integrable (fun x ↦ Real.exp (-μ₀ * Φ x) • f x) volume)
    (hf_bdd : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M) :
    Tendsto (fun μ : ℝ ↦ (μ ^ ((N : ℝ) / 2) * Real.exp (μ * Φ x₀)) •
      ∫ x in Metric.ball x₀ r, Real.exp (-μ * Φ x) • f x) atTop
      (𝓝 (Real.sqrt ((2 * Real.pi) ^ N / (hessianMatrix Φ x₀).det) • f x₀)) := by
  let F : ℝ → EuclideanSpace ℝ (Fin N) → E := fun μ y ↦
    (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt μ * r)).indicator
      (fun y ↦ Real.exp (-μ * (Φ (x₀ + (Real.sqrt μ)⁻¹ • y) - Φ x₀)) •
        f (x₀ + (Real.sqrt μ)⁻¹ • y)) y
  let H : Matrix (Fin N) (Fin N) ℝ := hessianMatrix Φ x₀
  have hH_posDef : H.PosDef :=
    posDef_hessianMatrix_of_quadratic_lower_bound hΦ_c2 hΦ_d1 hΛ hΦ_quad
  let g_lim : EuclideanSpace ℝ (Fin N) → E := fun y ↦
    Real.exp (-(1 / 2 : ℝ) * dotProduct y.ofLp (H.mulVec y.ofLp)) • f x₀
  have hf_meas : AEStronglyMeasurable f volume := by
    have h1 : f = fun x ↦ Real.exp (μ₀ * Φ x) • (Real.exp (-μ₀ * Φ x) • f x) := by
      ext x; rw [smul_smul, ← Real.exp_add]; simp
    rw [h1]
    exact (Real.continuous_exp.measurable.comp_aemeasurable
      (hΦ_meas.const_mul μ₀)).aestronglyMeasurable.smul hf_int.aestronglyMeasurable
  have hF_meas : ∀ᶠ μ : ℝ in atTop, AEStronglyMeasurable (F μ) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    have hq_smul : QuasiMeasurePreserving (fun y : EuclideanSpace ℝ (Fin N) ↦
        x₀ + (Real.sqrt μ)⁻¹ • y) volume volume :=
      (measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (Real.sqrt_pos.mpr hμ).ne'))
    have hexp_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin N) ↦
        Real.exp (-μ * (Φ (x₀ + (Real.sqrt μ)⁻¹ • y) - Φ x₀))) volume :=
      (Real.continuous_exp.measurable.comp_aemeasurable
        (((hΦ_meas.comp_quasiMeasurePreserving hq_smul).sub aemeasurable_const).const_mul
          (-μ))).aestronglyMeasurable
    exact (hexp_meas.smul (hf_meas.comp_quasiMeasurePreserving hq_smul)).indicator
      Metric.isOpen_ball.measurableSet
  let bound : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max M 0 * Real.exp (-(Λ / 2) * ‖y‖ ^ 2)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_half_const_mul_norm_sq (half_pos hΛ)).const_mul (max M 0)
  have hF_bound : ∀ᶠ μ : ℝ in atTop, ∀ᵐ y : EuclideanSpace ℝ (Fin N), ‖F μ y‖ ≤ bound y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only [F, bound]
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt μ * r)
    · rw [indicator_of_mem hy, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hs_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
      have hmem_ball : x₀ + (Real.sqrt μ)⁻¹ • y ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
        have hy_lt : ‖y‖ < Real.sqrt μ * r := by simpa [Metric.mem_ball, dist_zero_right] using hy
        calc (Real.sqrt μ)⁻¹ * ‖y‖
            < (Real.sqrt μ)⁻¹ * (Real.sqrt μ * r) :=
              mul_lt_mul_of_pos_left hy_lt (inv_pos.mpr hs_pos)
          _ = r := by field_simp [hs_pos.ne']
      have hquad : (Λ / 2) * ‖y‖ ^ 2 ≤ μ * (Φ (x₀ + (Real.sqrt μ)⁻¹ • y) - Φ x₀) := by
        have hq := hΦ_quad (x₀ + (Real.sqrt μ)⁻¹ • y)
        have hnorm : ‖x₀ + (Real.sqrt μ)⁻¹ • y - x₀‖ ^ 2 = μ⁻¹ * ‖y‖ ^ 2 := by
          rw [add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow,
            Real.sq_sqrt hμ.le]
        rw [hnorm] at hq
        have hsub : (Λ / 2) * (μ⁻¹ * ‖y‖ ^ 2) ≤ Φ (x₀ + (Real.sqrt μ)⁻¹ • y) - Φ x₀ := by linarith
        calc (Λ / 2) * ‖y‖ ^ 2
            = μ * ((Λ / 2) * (μ⁻¹ * ‖y‖ ^ 2)) := by field_simp [hμ.ne']
          _ ≤ μ * (Φ (x₀ + (Real.sqrt μ)⁻¹ • y) - Φ x₀) := mul_le_mul_of_nonneg_left hsub hμ.le
      calc Real.exp (-μ * (Φ (x₀ + (Real.sqrt μ)⁻¹ • y) - Φ x₀)) *
            ‖f (x₀ + (Real.sqrt μ)⁻¹ • y)‖
          ≤ Real.exp (-(Λ / 2) * ‖y‖ ^ 2) * max M 0 :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith))
              ((hf_bdd _ hmem_ball).trans (le_max_left M 0)) (norm_nonneg _) (Real.exp_pos _).le
        _ = max M 0 * Real.exp (-(Λ / 2) * ‖y‖ ^ 2) := mul_comm _ _
    · rw [indicator_of_notMem hy, norm_zero]
      exact mul_nonneg (le_max_right M 0) (Real.exp_pos _).le
  have hF_lim : ∀ᵐ y : EuclideanSpace ℝ (Fin N), Tendsto (fun μ ↦ F μ y) atTop (𝓝 (g_lim y)) := by
    refine Eventually.of_forall fun y ↦ ?_
    have hsqrt_top : Tendsto (fun μ : ℝ ↦ Real.sqrt μ * r) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦
        (Real.sqrt_eq_rpow x).symm).atTop_mul_const hr
    have hmem_ev : ∀ᶠ μ : ℝ in atTop,
        y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt μ * r) :=
      (hsqrt_top.eventually_gt_atTop ‖y‖).mono fun _ hμ ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hμ
    have hexp_lim : Tendsto (fun μ : ℝ ↦
        Real.exp (-μ * (Φ (x₀ + (Real.sqrt μ)⁻¹ • y) - Φ x₀))) atTop
        (𝓝 (Real.exp (-(1 / 2 : ℝ) * dotProduct y.ofLp (H.mulVec y.ofLp)))) := by
      rw [dotProduct_mulVec_hessianMatrix Φ x₀ y, neg_mul]
      exact (Real.continuous_exp.tendsto _).comp
        ((tendsto_mul_sub_inv_sqrt_smul hΦ_c2 hΦ_d1 y).neg.congr fun μ ↦ by ring)
    have hf_lim : Tendsto (fun μ : ℝ ↦ f (x₀ + (Real.sqrt μ)⁻¹ • y)) atTop (𝓝 (f x₀)) := by
      have hinv_sqrt : Tendsto (fun μ : ℝ ↦ (Real.sqrt μ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
          fun x ↦ (Real.sqrt_eq_rpow x).symm)
      exact hf_cont.tendsto.comp (by simpa using tendsto_const_nhds.add (hinv_sqrt.smul_const y))
    refine (hexp_lim.smul hf_lim).congr' (hmem_ev.mono fun μ hμ ↦ ?_)
    dsimp only [F]; rw [indicator_of_mem hμ]
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
    hbound_int hF_lim
  have hlim_val : (∫ y : EuclideanSpace ℝ (Fin N), g_lim y) =
      Real.sqrt ((2 * Real.pi) ^ N / H.det) • f x₀ := by
    dsimp only [g_lim]
    rw [integral_smul_const, integral_exp_neg_half_quadForm_posDef hH_posDef]
  rw [hlim_val] at hdct
  exact hdct.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ integral_rescaled_ball_eq hμ)

/-- **Multivariate Laplace's Method on `EuclideanSpace ℝ (Fin N)` (Banach-space-valued form).**
Let $\Phi : \mathbb{R}^N \to \mathbb{R}$ be measurable, $C^2$ at $x_0$ with $D\Phi(x_0) = 0$, and
satisfy the global quadratic lower bound $\Phi(x_0) + \tfrac{\Lambda}{2}\|x - x_0\|^2 \le \Phi(x)$
($\Lambda > 0$). If $f : \mathbb{R}^N \to E$ into a real Banach space $E$ is continuous at $x_0$
and $x \mapsto \mathrm{e}^{-\mu_0 \Phi(x)} f(x)$ is Bochner integrable for some
$\mu_0 \in \mathbb{R}$, then
$\mu^{N/2} \mathrm{e}^{\mu \Phi(x_0)} \int_{\mathbb{R}^N} \mathrm{e}^{-\mu \Phi(x)} f(x)\,
\mathrm{d}x \to \sqrt{(2\pi)^N / \det H_\Phi(x_0)}\, f(x_0)$ as $\mu \to +\infty$. -/
theorem tendsto_multivariateLaplace {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {Λ μ₀ : ℝ} (hΦ_meas : AEMeasurable Φ volume) (hΦ_c2 : ContDiffAt ℝ 2 Φ x₀)
    (hΦ_d1 : fderiv ℝ Φ x₀ = 0) (hΛ : 0 < Λ)
    (hΦ_quad : ∀ x, Φ x₀ + (Λ / 2) * ‖x - x₀‖ ^ 2 ≤ Φ x)
    {f : EuclideanSpace ℝ (Fin N) → E} (hf_cont : ContinuousAt f x₀)
    (hf_int : Integrable (fun x ↦ Real.exp (-μ₀ * Φ x) • f x) volume) :
    Tendsto (fun μ : ℝ ↦ (μ ^ ((N : ℝ) / 2) * Real.exp (μ * Φ x₀)) •
      ∫ x : EuclideanSpace ℝ (Fin N), Real.exp (-μ * Φ x) • f x) atTop
      (𝓝 (Real.sqrt ((2 * Real.pi) ^ N / (hessianMatrix Φ x₀).det) • f x₀)) := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.continuousAt_iff.mp hf_cont 1 zero_lt_one
  have hf_bdd : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ ‖f x₀‖ + 1 := fun x hx ↦ by
    have hd : ‖f x - f x₀‖ < 1 := by
      simpa [dist_eq_norm] using hr_sub (Metric.mem_ball.mp hx)
    calc ‖f x‖ = ‖(f x - f x₀) + f x₀‖ := by simp
      _ ≤ ‖f x - f x₀‖ + ‖f x₀‖ := norm_add_le _ _
      _ ≤ ‖f x₀‖ + 1 := by linarith
  have hloc := tendsto_multivariateLaplace_local hΦ_meas hΦ_c2 hΦ_d1 hΛ hr hΦ_quad hf_cont hf_int
    hf_bdd
  have htail := tendsto_multivariateLaplace_tail hΦ_meas hΛ hr hΦ_quad hf_int
  have hsum := hloc.add htail
  rw [add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop μ₀).mono fun μ hμ ↦ ?_)
  dsimp only
  have hint := integrable_exp_neg_mul_smul_of_quad_ge hΦ_meas hΛ hΦ_quad hf_int hμ
  rw [← smul_add, integral_add_compl Metric.isOpen_ball.measurableSet hint]

/-- **Multivariate Laplace's Method on `EuclideanSpace ℝ (Fin N)` (scalar asymptotic
equivalence).** Under the hypotheses of `Asymptotics.tendsto_multivariateLaplace` for a real
amplitude $f$ with $f(x_0) \ne 0$,
$\int_{\mathbb{R}^N} \mathrm{e}^{-\mu \Phi(x)} f(x)\,\mathrm{d}x \sim
\frac{f(x_0)}{\mu^{N/2}} \mathrm{e}^{-\mu \Phi(x_0)} \sqrt{(2\pi)^N / \det H_\Phi(x_0)}$
as $\mu \to +\infty$. -/
theorem isEquivalent_multivariateLaplace {N : ℕ} {Φ f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {Λ μ₀ : ℝ} (hΦ_meas : AEMeasurable Φ volume)
    (hΦ_c2 : ContDiffAt ℝ 2 Φ x₀) (hΦ_d1 : fderiv ℝ Φ x₀ = 0) (hΛ : 0 < Λ)
    (hΦ_quad : ∀ x, Φ x₀ + (Λ / 2) * ‖x - x₀‖ ^ 2 ≤ Φ x)
    (hf_cont : ContinuousAt f x₀)
    (hf_int : Integrable (fun x ↦ Real.exp (-μ₀ * Φ x) * f x) volume) (hfx₀ : f x₀ ≠ 0) :
    (fun μ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin N), Real.exp (-μ * Φ x) * f x) ~[atTop]
      (fun μ ↦ (f x₀ / μ ^ ((N : ℝ) / 2)) * Real.exp (-μ * Φ x₀) *
        Real.sqrt ((2 * Real.pi) ^ N / (hessianMatrix Φ x₀).det)) := by
  have hlim := tendsto_multivariateLaplace hΦ_meas hΦ_c2 hΦ_d1 hΛ hΦ_quad hf_cont
    (by simpa [smul_eq_mul] using hf_int)
  simp only [smul_eq_mul] at hlim
  have hdet_pos : 0 < (hessianMatrix Φ x₀).det :=
    det_hessianMatrix_pos_of_quadratic_lower_bound hΦ_c2 hΦ_d1 hΛ hΦ_quad
  have hsqrt_pos : 0 < Real.sqrt ((2 * Real.pi) ^ N / (hessianMatrix Φ x₀).det) :=
    Real.sqrt_pos.mpr (div_pos (pow_pos (mul_pos zero_lt_two Real.pi_pos) N) hdet_pos)
  have hne : ∀ᶠ μ : ℝ in atTop,
      (f x₀ / μ ^ ((N : ℝ) / 2)) * Real.exp (-μ * Φ x₀) *
        Real.sqrt ((2 * Real.pi) ^ N / (hessianMatrix Φ x₀).det) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦
      mul_ne_zero
        (mul_ne_zero (div_ne_zero hfx₀ (Real.rpow_pos_of_pos hμ _).ne') (Real.exp_pos _).ne')
        hsqrt_pos.ne'
  rw [isEquivalent_iff_tendsto_one hne]
  have hdiv := hlim.div_const (Real.sqrt ((2 * Real.pi) ^ N / (hessianMatrix Φ x₀).det) * f x₀)
  rw [div_self (mul_ne_zero hsqrt_pos.ne' hfx₀)] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [show -μ * Φ x₀ = -(μ * Φ x₀) by ring, Real.exp_neg]
  field_simp [hfx₀, hsqrt_pos.ne', (Real.rpow_pos_of_pos hμ _).ne',
    (Real.exp_pos (μ * Φ x₀)).ne']

/-- **Normalized-at-origin Multivariate Laplace's Method.** When $x_0 = 0$ and $\Phi(0) = 0$, the
exponential prefactor drops out:
$\int_{\mathbb{R}^N} \mathrm{e}^{-\mu \Phi(x)} f(x)\,\mathrm{d}x \sim
\frac{f(0)}{\mu^{N/2}} \sqrt{(2\pi)^N / \det H_\Phi(0)}$ as $\mu \to +\infty$. -/
theorem isEquivalent_multivariateLaplace_zero {N : ℕ} {Φ f : EuclideanSpace ℝ (Fin N) → ℝ}
    {Λ μ₀ : ℝ} (hΦ_meas : AEMeasurable Φ volume) (hΦ_c2 : ContDiffAt ℝ 2 Φ 0)
    (hΦ_zero : Φ 0 = 0) (hΦ_d1 : fderiv ℝ Φ 0 = 0) (hΛ : 0 < Λ)
    (hΦ_quad : ∀ x, (Λ / 2) * ‖x‖ ^ 2 ≤ Φ x) (hf_cont : ContinuousAt f 0)
    (hf_int : Integrable (fun x ↦ Real.exp (-μ₀ * Φ x) * f x) volume) (hf0 : f 0 ≠ 0) :
    (fun μ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin N), Real.exp (-μ * Φ x) * f x) ~[atTop]
      (fun μ ↦ (f 0 / μ ^ ((N : ℝ) / 2)) *
        Real.sqrt ((2 * Real.pi) ^ N / (hessianMatrix Φ 0).det)) := by
  have hquad : ∀ x, Φ 0 + (Λ / 2) * ‖x - 0‖ ^ 2 ≤ Φ x := fun x ↦ by
    simpa [hΦ_zero] using hΦ_quad x
  have h := isEquivalent_multivariateLaplace hΦ_meas hΦ_c2 hΦ_d1 hΛ hquad hf_cont hf_int hf0
  refine h.congr_right (Eventually.of_forall fun μ ↦ ?_)
  simp [hΦ_zero]

/-- **Multivariate Laplace Ratio Limit.** Under the hypotheses of
`Asymptotics.tendsto_multivariateLaplace` (without assuming $\Phi(x_0) = 0$ or $f(x_0) \ne 0$),
the Gibbs expectation ratio satisfies
$\frac{\int_{\mathbb{R}^N} \mathrm{e}^{-\mu \Phi(x)} f(x)\,\mathrm{d}x}
{\int_{\mathbb{R}^N} \mathrm{e}^{-\mu \Phi(x)}\,\mathrm{d}x} \to f(x_0)$ as $\mu \to +\infty$. -/
theorem tendsto_div_multivariateLaplace {N : ℕ} {Φ f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {Λ μ₀ : ℝ} (hΦ_meas : AEMeasurable Φ volume)
    (hΦ_c2 : ContDiffAt ℝ 2 Φ x₀) (hΦ_d1 : fderiv ℝ Φ x₀ = 0) (hΛ : 0 < Λ)
    (hΦ_quad : ∀ x, Φ x₀ + (Λ / 2) * ‖x - x₀‖ ^ 2 ≤ Φ x)
    (hf_cont : ContinuousAt f x₀)
    (hf_int : Integrable (fun x ↦ Real.exp (-μ₀ * Φ x) * f x) volume) :
    Tendsto (fun μ : ℝ ↦
      (∫ x : EuclideanSpace ℝ (Fin N), Real.exp (-μ * Φ x) * f x) /
        ∫ x : EuclideanSpace ℝ (Fin N), Real.exp (-μ * Φ x))
      atTop (𝓝 (f x₀)) := by
  have hnum := tendsto_multivariateLaplace hΦ_meas hΦ_c2 hΦ_d1 hΛ hΦ_quad hf_cont
    (by simpa [smul_eq_mul] using hf_int)
  have h1_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (-(1 : ℝ) * Φ x) • (1 : ℝ)) volume := by
    have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
        Real.exp (-Φ x₀) * Real.exp (-(Λ / 2) * ‖x - x₀‖ ^ 2)) volume := by
      have hgauss := integrable_exp_neg_half_const_mul_norm_sq (N := N) (half_pos hΛ)
      have hshift : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
          Real.exp (-(Λ / 2) * ‖x - x₀‖ ^ 2)) volume := by
        simpa [sub_eq_add_neg] using hgauss.comp_add_right (-x₀)
      exact hshift.const_mul (Real.exp (-Φ x₀))
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦
        Real.exp (-(1 : ℝ) * Φ x) • (1 : ℝ)) volume := by
      have h1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦
          Real.exp (-(1 : ℝ) * Φ x)) volume :=
        (Real.continuous_exp.measurable.comp_aemeasurable
          (hΦ_meas.const_mul (-1))).aestronglyMeasurable
      simpa using h1
    refine Integrable.mono' hdom hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [smul_eq_mul, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hΦ_quad x])
  have hden := tendsto_multivariateLaplace hΦ_meas hΦ_c2 hΦ_d1 hΛ hΦ_quad
    (f := fun _ ↦ (1 : ℝ)) continuousAt_const h1_int
  simp only [smul_eq_mul, mul_one] at hnum hden
  have hdet_pos : 0 < (hessianMatrix Φ x₀).det :=
    det_hessianMatrix_pos_of_quadratic_lower_bound hΦ_c2 hΦ_d1 hΛ hΦ_quad
  have hsqrt_pos : 0 < Real.sqrt ((2 * Real.pi) ^ N / (hessianMatrix Φ x₀).det) :=
    Real.sqrt_pos.mpr (div_pos (pow_pos (mul_pos zero_lt_two Real.pi_pos) N) hdet_pos)
  have hdiv := hnum.div hden hsqrt_pos.ne'
  rw [mul_div_cancel_left₀ _ hsqrt_pos.ne'] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ ?_)
  dsimp only
  have hc_ne : μ ^ ((N : ℝ) / 2) * Real.exp (μ * Φ x₀) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hμ _).ne' (Real.exp_pos _).ne'
  exact mul_div_mul_left _ _ hc_ne

end MultivariateLaplace

/-! ### 4. Nontrivial Positive and Sharpness Negative Witnesses -/

section Witnesses

private lemma contDiff_half_norm_sq {N : ℕ} :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma fderiv_half_norm_sq {N : ℕ} :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ innerSL ℝ x := by
  ext x v
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  rw [h.fderiv]
  simp

private lemma fderiv_half_norm_sq_zero {N : ℕ} :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 0 = 0 := by
  rw [fderiv_half_norm_sq]
  ext v
  simp

private lemma hessianMatrix_half_norm_sq_zero {N : ℕ} :
    hessianMatrix (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 0 = 1 := by
  ext i j
  rw [hessianMatrix_apply, fderiv_half_norm_sq,
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin N))).fderiv]
  simp only [Matrix.one_apply]
  change inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
    if i = j then 1 else 0
  rw [EuclideanSpace.inner_single_left]
  by_cases hij : i = j <;> simp [hij]

/-- **Positive witness on `EuclideanSpace ℝ (Fin 2)`:** for $\Phi(x) = \tfrac{1}{2}\|x\|^2$ and
$f \equiv 1$, multivariate Laplace's method yields
$\int_{\mathbb{R}^2} \mathrm{e}^{-\mu \|x\|^2 / 2}\,\mathrm{d}x \sim 2\pi / \mu$ as
$\mu \to +\infty$. -/
theorem isEquivalent_multivariateLaplace_half_norm_sq_fin2 :
    (fun μ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2))) ~[atTop]
      (fun μ ↦ 2 * Real.pi / μ) := by
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hΦ_meas : AEMeasurable Φ volume :=
    (contDiff_half_norm_sq.continuous.measurable).aemeasurable
  have hΦ_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-(1 : ℝ) * Φ x) * (1 : ℝ)) volume := by
    simpa [Φ, mul_assoc] using integrable_exp_neg_half_const_mul_norm_sq (N := 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
  have h := isEquivalent_multivariateLaplace_zero (N := 2) (Φ := Φ) (f := fun _ ↦ (1 : ℝ))
    (Λ := 1) (μ₀ := 1) hΦ_meas contDiff_half_norm_sq.contDiffAt (by simp [Φ])
    fderiv_half_norm_sq_zero zero_lt_one (fun x ↦ by dsimp [Φ]; linarith) continuousAt_const
    hΦ_int one_ne_zero
  refine (h.congr_left (Eventually.of_forall fun μ ↦ by simp [Φ])).congr_right
    ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ ?_)
  dsimp only
  rw [show hessianMatrix Φ 0 = 1 from hessianMatrix_half_norm_sq_zero, Matrix.det_one, div_one,
    Real.sqrt_sq (mul_nonneg zero_le_two Real.pi_pos.le)]
  norm_num [Real.rpow_one]
  ring

/-- **Negative sharpness witness (unnormalized shift):** for $\Phi(x) = 1 + \tfrac{1}{2}\|x\|^2$ on
`EuclideanSpace ℝ (Fin 2)` ($\Phi(0) = 1 \ne 0$) and $f \equiv 1$, the integral does not satisfy
the unnormalized asymptotic $\sim 2\pi / \mu$ (the factor $\mathrm{e}^{-\mu \Phi(0)}$ cannot be
omitted). -/
theorem not_isEquivalent_multivariateLaplace_unnormalized_shift :
    ¬ ((fun μ : ℝ ↦
        ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-μ * (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2))) ~[atTop]
      (fun μ ↦ 2 * Real.pi / μ)) := by
  intro h
  have hne : ∀ᶠ μ : ℝ in atTop, 2 * Real.pi / μ ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦
      div_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hμ.ne'
  have h1 : Tendsto (fun μ : ℝ ↦
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-μ * (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2))) /
        (2 * Real.pi / μ)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne).mp h
  have hbase : Tendsto (fun μ : ℝ ↦
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2))) /
        (2 * Real.pi / μ)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne).mp isEquivalent_multivariateLaplace_half_norm_sq_fin2
  have hexp0 : Tendsto (fun μ : ℝ ↦ Real.exp (-μ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h0 : Tendsto (fun μ : ℝ ↦
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-μ * (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2))) /
        (2 * Real.pi / μ)) atTop (𝓝 0) := by
    have hm := hexp0.mul hbase
    rw [zero_mul] at hm
    refine hm.congr fun μ ↦ ?_
    have hfactor : ∀ x : EuclideanSpace ℝ (Fin 2),
        Real.exp (-μ * (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2)) =
          Real.exp (-μ) * Real.exp (-μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) := fun x ↦ by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hfactor]
    rw [integral_const_mul]
    ring
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- **Negative sharpness witness (failure of exponential integrability):** for
$\Phi(x) = \tfrac{1}{2}\|x\|^2$ and $f(x) = \exp(\exp(\|x\|^2))$ on `EuclideanSpace ℝ (Fin 2)`,
$f$ is continuous with $f(0) = \mathrm{e} \ne 0$, yet $x \mapsto \mathrm{e}^{-\mu \Phi(x)} f(x)$
is not integrable for any $\mu > 0$, so the Laplace integral vanishes identically by the Bochner
default and cannot satisfy the Laplace asymptotic. -/
theorem not_integrable_exp_neg_half_norm_sq_mul_exp_exp :
    (∀ μ : ℝ, 0 < μ →
      ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) * Real.exp (Real.exp (‖x‖ ^ 2))) volume) ∧
    ¬ ((fun μ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
        Real.exp (-μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) * Real.exp (Real.exp (‖x‖ ^ 2))) ~[atTop]
      (fun μ ↦ (Real.exp 1 / μ) * (2 * Real.pi))) := by
  have hnot_int : ∀ μ : ℝ, 0 < μ →
      ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) * Real.exp (Real.exp (‖x‖ ^ 2))) volume := by
    intro μ hμ hint
    let R : ℝ := max 1 (μ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hge1 : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ,
        (1 : ℝ) ≤ Real.exp (-μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) * Real.exp (Real.exp (‖x‖ ^ 2)) := by
      intro x hx
      have hnx : R ≤ ‖x‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      have hsq_ge : R ≤ ‖x‖ ^ 2 := by
        have h1 : 1 ≤ R := le_max_left _ _
        nlinarith
      have hexp_ge : 1 + ‖x‖ ^ 2 + (‖x‖ ^ 2) ^ 2 / 2 ≤ Real.exp (‖x‖ ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg ‖x‖) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have harg_nn : 0 ≤ -μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + Real.exp (‖x‖ ^ 2) := by
        have hμR : μ + 1 ≤ R := le_max_right _ _
        nlinarith [sq_nonneg ‖x‖]
      rw [← Real.exp_add]
      exact Real.one_le_exp harg_nn
    have hint_compl : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ volume := by
      refine Integrable.mono' hint.integrableOn aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
      rw [Real.norm_of_nonneg zero_le_one]
      exact hge1 x hx
    have hfin_compl : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ < ⊤ :=
      ((integrableOn_const_iff (C := (1 : ℝ))).mp hint_compl).resolve_left (by simp)
    have hfin_ball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) < ⊤ :=
      measure_ball_lt_top
    have hfin_univ : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
      rw [← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)]
      exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin_ball, hfin_compl⟩)
    exact absurd (measure_univ_of_isAddLeftInvariant
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))) hfin_univ.ne
  refine ⟨hnot_int, fun h ↦ ?_⟩
  have hne : ∀ᶠ μ : ℝ in atTop, (Real.exp 1 / μ) * (2 * Real.pi) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦
      mul_ne_zero (div_ne_zero (Real.exp_pos 1).ne' hμ.ne')
        (mul_ne_zero two_ne_zero Real.pi_pos.ne')
  have h1 := (isEquivalent_iff_tendsto_one hne).mp h
  have h0 : Tendsto (fun μ : ℝ ↦
      (∫ x : EuclideanSpace ℝ (Fin 2),
        Real.exp (-μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) * Real.exp (Real.exp (‖x‖ ^ 2))) /
        ((Real.exp 1 / μ) * (2 * Real.pi))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ ?_)
    dsimp only
    rw [integral_undef (hnot_int μ hμ), zero_div]
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

end Witnesses

end Asymptotics
