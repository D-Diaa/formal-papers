module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Moments.Variance

/-!
# Gaussian Jet Regularity: L² Closure, Pathwise Calculus, and Smooth Fields

This module develops mean-square closure of Gaussian laws on separable Banach spaces, pathwise
gradient and Hessian extractors for smooth random fields on `EuclideanSpace ℝ (Fin N)`, the
`IsSmoothGaussianField` / `IsSmoothGaussianProcess` classes together with linear reparametrization
and 1D identifications, and automatic joint Gaussianity and zero expectation of the second-order
jet `(X(t), ∇X(t), ∇²X(t))`.

For unit-variance, stationary, and isotropic derivative covariance identities, see
`PaperLib.Probability.StochasticProcess.GaussianJetCovariance`.

## Main declarations

* `ProbabilityTheory.HasGaussianLaw.memLp_two_of_tendsto_eLpNorm`,
  `ProbabilityTheory.HasGaussianLaw.of_tendsto_eLpNorm`,
  `ProbabilityTheory.HasGaussianLaw.tendsto_integral_of_tendsto_eLpNorm`,
  `ProbabilityTheory.HasGaussianLaw.integral_eq_zero_of_tendsto_eLpNorm`: closure of Gaussian laws,
  `L²` integrability, and Bochner expectations under `L²` limits.
* `ProbabilityTheory.fieldGrad`, `ProbabilityTheory.fieldHessian`: pathwise Euclidean gradient and
  Hessian matrix of a random field `X : EuclideanSpace ℝ (Fin N) → Ω → ℝ`.
* `ProbabilityTheory.isSymm_fieldHessian`, `ProbabilityTheory.isHermitian_fieldHessian`,
  `ProbabilityTheory.fieldGrad_comp_toEuclideanLin`,
  `ProbabilityTheory.fieldHessian_comp_toEuclideanLin`,
  `ProbabilityTheory.fieldGrad_fin_one_eq_deriv`,
  `ProbabilityTheory.fieldHessian_fin_one_eq_deriv_deriv`: Hessian symmetry, matrix chain rules,
  and `N = 1` scalar derivative identifications.
* `ProbabilityTheory.IsSmoothGaussianField`, `ProbabilityTheory.IsSmoothGaussianProcess`,
  `ProbabilityTheory.IsSmoothGaussianField.comp_clm`,
  `ProbabilityTheory.IsSmoothGaussianField.comp_matrix`,
  `ProbabilityTheory.isSmoothGaussianProcess_iff_isSmoothGaussianField`: smooth centered Gaussian
  field/process predicates, linear reparametrization closure, and 1D equivalence.
* `ProbabilityTheory.IsSmoothGaussianField.hasGaussianLaw_jet`,
  `ProbabilityTheory.IsSmoothGaussianField.hasGaussianLaw_fieldGrad`,
  `ProbabilityTheory.IsSmoothGaussianField.hasGaussianLaw_fieldHessian`,
  `ProbabilityTheory.IsSmoothGaussianField.integral_fieldGrad_eq_zero`,
  `ProbabilityTheory.IsSmoothGaussianField.integral_fieldHessian_eq_zero`: automatic joint
  Gaussianity, `L²(P)` integrability, and zero expectation of `(X(t), ∇X(t), ∇²X(t))`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.Elementwise NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Closure of Gaussian laws under `L²` convergence -/

section L2Closure

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

/-- If `Y_n` is a sequence of Gaussian random variables on a second-countable Banach space `F`
converging to `Y` in `L²(P)`, then `Y` belongs to `L²(P)`. -/
theorem HasGaussianLaw.memLp_two_of_tendsto_eLpNorm {Y_n : ℕ → Ω → F} {Y : Ω → F}
    (hYn : ∀ n, HasGaussianLaw (Y_n n) P)
    (hlim : Tendsto (fun n ↦ eLpNorm (Y_n n - Y) 2 P) atTop (𝓝 0)) :
    MemLp Y 2 P := by
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hsub_lp : MemLp (Y_n k - Y) 2 P := hk
  have heq : Y = Y_n k - (Y_n k - Y) := by ext x; simp
  rw [heq]
  exact (hYn k).memLp_two.sub hsub_lp

/-- If `Y_n` is a sequence of Gaussian random variables on a second-countable Banach space `F`
converging to `Y` in `L²(P)`, then the Bochner expectations `∫ ω, Y_n n ω ∂P` converge to
`∫ ω, Y ω ∂P`. -/
theorem HasGaussianLaw.tendsto_integral_of_tendsto_eLpNorm {Y_n : ℕ → Ω → F} {Y : Ω → F}
    (hYn : ∀ n, HasGaussianLaw (Y_n n) P)
    (hlim : Tendsto (fun n ↦ eLpNorm (Y_n n - Y) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, Y_n n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
  have := (hYn 0).isProbabilityMeasure
  have hY_int : Integrable Y P :=
    (HasGaussianLaw.memLp_two_of_tendsto_eLpNorm hYn hlim).integrable one_le_two
  have hnorm_lim : Tendsto (fun n ↦ ∫ ω, ‖(Y_n n - Y) ω‖ ∂P) atTop (𝓝 0) :=
    TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm one_le_two hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_lim
  rw [← integral_sub (hYn n).integrable hY_int]
  exact norm_integral_le_integral_norm (Y_n n - Y)

/-- If centered Gaussian random variables `Y_n` converge to `Y` in `L²(P)`, then `Y` is also
centered (`∫ ω, Y ω ∂P = 0`). -/
theorem HasGaussianLaw.integral_eq_zero_of_tendsto_eLpNorm {Y_n : ℕ → Ω → F} {Y : Ω → F}
    (hYn : ∀ n, HasGaussianLaw (Y_n n) P)
    (hlim : Tendsto (fun n ↦ eLpNorm (Y_n n - Y) 2 P) atTop (𝓝 0))
    (hzero : ∀ n, ∫ ω, Y_n n ω ∂P = 0) :
    ∫ ω, Y ω ∂P = 0 := by
  have htend := HasGaussianLaw.tendsto_integral_of_tendsto_eLpNorm hYn hlim
  simp_rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- **Closure of `HasGaussianLaw` under `L²` convergence**: if `Y_n : ℕ → Ω → F` is a sequence of
Gaussian random elements in a second-countable real Banach space `F`, `Y` is `P`-a.e. measurable,
and `eLpNorm (Y_n n - Y) 2 P → 0`, then `Y` has a Gaussian law under `P`. -/
theorem HasGaussianLaw.of_tendsto_eLpNorm {Y_n : ℕ → Ω → F} {Y : Ω → F}
    (hYn : ∀ n, HasGaussianLaw (Y_n n) P) (hY_meas : AEMeasurable Y P)
    (hlim : Tendsto (fun n ↦ eLpNorm (Y_n n - Y) 2 P) atTop (𝓝 0)) :
    HasGaussianLaw Y P := by
  have := (hYn 0).isProbabilityMeasure
  have hY_lp : MemLp Y 2 P := HasGaussianLaw.memLp_two_of_tendsto_eLpNorm hYn hlim
  refine ⟨hY_meas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let U_n : ℕ → Ω → ℝ := fun n ↦ L ∘ Y_n n
  let U : Ω → ℝ := L ∘ Y
  have hUn_gauss : ∀ n, HasGaussianLaw (U_n n) P := fun n ↦ (hYn n).map L
  have hUn_lp : ∀ n, MemLp (U_n n) 2 P := fun n ↦ (hUn_gauss n).memLp_two
  have hU_lp : MemLp U 2 P := L.comp_memLp' hY_lp
  have hU_lim : Tendsto (fun n ↦ eLpNorm (U_n n - U) 2 P) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ENNReal.ofReal ‖L‖ * eLpNorm (Y_n n - Y) 2 P) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal ‖L‖ ≠ ∞))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hUn_lp n).sub hU_lp).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_) 2
    simpa only [Pi.sub_apply, U_n, U, Function.comp_apply, ← map_sub] using
      L.le_opNorm (Y_n n ω - Y ω)
  have hmean : Tendsto (fun n ↦ ∫ ω, U_n n ω ∂P) atTop (𝓝 (∫ ω, U ω ∂P)) :=
    HasGaussianLaw.tendsto_integral_of_tendsto_eLpNorm hUn_gauss hU_lim
  have hvar : Tendsto (fun n ↦ Var[U_n n; P]) atTop (𝓝 (Var[U; P])) :=
    tendsto_variance_of_tendsto_eLpNorm_sub hU_lp hUn_lp hU_lim
  have hprob : TendstoInMeasure P U_n atTop U :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hU_lim
  have hdist : TendstoInDistribution U_n atTop U (fun _ ↦ P) P :=
    hprob.tendstoInDistribution fun n ↦ (hUn_gauss n).aemeasurable
  refine ⟨∫ ω, U ω ∂P, (Var[U; P]).toNNReal, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hY_meas]
  apply Measure.ext_of_charFun
  ext ξ
  have hcf := hdist.tendsto_charFun ξ
  have hcf_n : ∀ n, charFun (P.map (U_n n)) ξ =
      Complex.exp ((ξ : ℂ) * (∫ ω, U_n n ω ∂P : ℝ) * Complex.I -
        (Var[U_n n; P] : ℂ) * (ξ : ℂ) ^ 2 / 2) := fun n ↦ by
    rw [(hUn_gauss n).map_eq_gaussianReal, charFun_gaussianReal]
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  simp_rw [hcf_n] at hcf
  have hcf_lim : Tendsto (fun n ↦ Complex.exp ((ξ : ℂ) * (∫ ω, U_n n ω ∂P : ℝ) * Complex.I -
      (Var[U_n n; P] : ℂ) * (ξ : ℂ) ^ 2 / 2)) atTop
      (𝓝 (Complex.exp ((ξ : ℂ) * (∫ ω, U ω ∂P : ℝ) * Complex.I -
        (Var[U; P] : ℂ) * (ξ : ℂ) ^ 2 / 2))) := by
    have hm_c : Tendsto (fun n ↦ ((∫ ω, U_n n ω ∂P : ℝ) : ℂ)) atTop
        (𝓝 ((∫ ω, U ω ∂P : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hmean
    have hv_c : Tendsto (fun n ↦ (Var[U_n n; P] : ℂ)) atTop (𝓝 (Var[U; P] : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hvar
    have h1 : Tendsto (fun n ↦ (ξ : ℂ) * (∫ ω, U_n n ω ∂P : ℝ) * Complex.I) atTop
        (𝓝 ((ξ : ℂ) * (∫ ω, U ω ∂P : ℝ) * Complex.I)) :=
      (hm_c.const_mul (ξ : ℂ)).mul_const Complex.I
    have h2 : Tendsto (fun n ↦ (Var[U_n n; P] : ℂ) * (ξ : ℂ) ^ 2 / 2) atTop
        (𝓝 ((Var[U; P] : ℂ) * (ξ : ℂ) ^ 2 / 2)) :=
      (hv_c.mul_const ((ξ : ℂ) ^ 2)).div_const 2
    exact (Complex.continuous_exp.tendsto _).comp (h1.sub h2)
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)]
  exact tendsto_nhds_unique hcf hcf_lim

end L2Closure

/-! ### Pathwise partial derivatives, gradient, and Hessian of smooth random fields -/

section PathwiseJet

variable {Ω : Type*} {N : ℕ}

/-- **Pathwise Euclidean gradient** of a random field `X : EuclideanSpace ℝ (Fin N) → Ω → ℝ` at
parameter `t` and sample point `ω`, with `i`-th coordinate `fderiv ℝ (X · ω) t (single i 1)`. -/
noncomputable def fieldGrad (X : EuclideanSpace ℝ (Fin N) → Ω → ℝ)
    (t : EuclideanSpace ℝ (Fin N)) (ω : Ω) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ (X · ω) t (EuclideanSpace.single i 1)

/-- Definitional unfolding of `fieldGrad`. -/
theorem fieldGrad_def (X : EuclideanSpace ℝ (Fin N) → Ω → ℝ)
    (t : EuclideanSpace ℝ (Fin N)) (ω : Ω) :
    fieldGrad X t ω = WithLp.toLp 2 fun i ↦ fderiv ℝ (X · ω) t (EuclideanSpace.single i 1) :=
  rfl

@[simp, grind =]
theorem fieldGrad_apply (X : EuclideanSpace ℝ (Fin N) → Ω → ℝ)
    (t : EuclideanSpace ℝ (Fin N)) (ω : Ω) (i : Fin N) :
    fieldGrad X t ω i = fderiv ℝ (X · ω) t (EuclideanSpace.single i 1) :=
  rfl

/-- **Pathwise Hessian matrix** of a random field `X : EuclideanSpace ℝ (Fin N) → Ω → ℝ` at
parameter `t` and sample point `ω`, whose `(i, j)` entry is the directional derivative along `e_i`
of `s ↦ fderiv ℝ (X · ω) s (single j 1)`. -/
noncomputable def fieldHessian (X : EuclideanSpace ℝ (Fin N) → Ω → ℝ)
    (t : EuclideanSpace ℝ (Fin N)) (ω : Ω) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun s ↦ fderiv ℝ (X · ω) s (EuclideanSpace.single j 1)) t
      (EuclideanSpace.single i 1)

/-- Definitional unfolding of `fieldHessian`. -/
theorem fieldHessian_def (X : EuclideanSpace ℝ (Fin N) → Ω → ℝ)
    (t : EuclideanSpace ℝ (Fin N)) (ω : Ω) :
    fieldHessian X t ω = Matrix.of fun i j ↦
      fderiv ℝ (fun s ↦ fderiv ℝ (X · ω) s (EuclideanSpace.single j 1)) t
        (EuclideanSpace.single i 1) :=
  rfl

@[simp, grind =]
theorem fieldHessian_apply (X : EuclideanSpace ℝ (Fin N) → Ω → ℝ)
    (t : EuclideanSpace ℝ (Fin N)) (ω : Ω) (i j : Fin N) :
    fieldHessian X t ω i j =
      fderiv ℝ (fun s ↦ fderiv ℝ (X · ω) s (EuclideanSpace.single j 1)) t
        (EuclideanSpace.single i 1) :=
  rfl

/-- Each entry `(i, j)` of `fieldHessian X t ω` is the directional derivative along `e_i` of the
`j`-th gradient coordinate `s ↦ fieldGrad X s ω j`. -/
theorem fieldHessian_eq_fderiv_fieldGrad (X : EuclideanSpace ℝ (Fin N) → Ω → ℝ)
    (t : EuclideanSpace ℝ (Fin N)) (ω : Ω) (i j : Fin N) :
    fieldHessian X t ω i j = fderiv ℝ (fun s ↦ fieldGrad X s ω j) t (EuclideanSpace.single i 1) :=
  rfl

/-- Expansion of `fderiv ℝ (X · ω) t v` as the Euclidean inner product `⟪fieldGrad X t ω, v⟫`. -/
theorem fderiv_eq_inner_fieldGrad (X : EuclideanSpace ℝ (Fin N) → Ω → ℝ)
    (t v : EuclideanSpace ℝ (Fin N)) (ω : Ω) :
    fderiv ℝ (X · ω) t v = ⟪fieldGrad X t ω, v⟫ := by
  have hv : v = ∑ i : Fin N, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, RCLike.inner_apply, conj_trivial, fieldGrad_apply]

/-- For a `C²` sample path `s ↦ X s ω`, `(fieldHessian X t ω) i j` coincides with the second
Fréchet derivative `fderiv ℝ (fderiv ℝ (X · ω)) t (single i 1) (single j 1)`. -/
theorem fieldHessian_eq_sndFDeriv {X : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    {t : EuclideanSpace ℝ (Fin N)} {ω : Ω} (hX : ContDiff ℝ 2 (X · ω)) (i j : Fin N) :
    fieldHessian X t ω i j =
      fderiv ℝ (fderiv ℝ (X · ω)) t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hdf : DifferentiableAt ℝ (fderiv ℝ (X · ω)) t :=
    ((hX.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun s ↦ ev (fderiv ℝ (X · ω) s))
      (ev.comp (fderiv ℝ (fderiv ℝ (X · ω)) t)) t :=
    ev.hasFDerivAt.comp t hdf.hasFDerivAt
  rw [fieldHessian_apply]
  exact congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hcomp.fderiv

/-- **Symmetry of `fieldHessian`**: if `s ↦ X s ω` is `C²`, then `fieldHessian X t ω` is a
symmetric `N × N` matrix. -/
theorem isSymm_fieldHessian {X : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    {t : EuclideanSpace ℝ (Fin N)} {ω : Ω} (hX : ContDiff ℝ 2 (X · ω)) :
    (fieldHessian X t ω).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, fieldHessian_eq_sndFDeriv hX i j, fieldHessian_eq_sndFDeriv hX j i]
  exact ((hX.contDiffAt).isSymmSndFDerivAt (by simp)).eq _ _

/-- If `s ↦ X s ω` is `C²`, then `fieldHessian X t ω` is Hermitian over `ℝ`. -/
theorem isHermitian_fieldHessian {X : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    {t : EuclideanSpace ℝ (Fin N)} {ω : Ω} (hX : ContDiff ℝ 2 (X · ω)) :
    (fieldHessian X t ω).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_fieldHessian hX

/-- **Gradient chain rule under linear reparametrization**: for `A : Matrix (Fin N) (Fin N) ℝ` and
`Y t ω = X (A.toEuclideanLin t) ω`, if `ContDiff ℝ 2 (X · ω)`, then
`fieldGrad Y t ω = Aᵀ.toEuclideanLin (fieldGrad X (A.toEuclideanLin t) ω)`. -/
theorem fieldGrad_comp_toEuclideanLin {X : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    {t : EuclideanSpace ℝ (Fin N)} {ω : Ω} (A : Matrix (Fin N) (Fin N) ℝ)
    (hX : ContDiff ℝ 2 (X · ω)) :
    fieldGrad (fun s ω' ↦ X (A.toEuclideanLin s) ω') t ω =
      Aᵀ.toEuclideanLin (fieldGrad X (A.toEuclideanLin t) ω) := by
  let LA : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hLA_eq : ∀ s, A.toEuclideanLin s = LA s := fun _ ↦ rfl
  have hdf : DifferentiableAt ℝ (X · ω) (LA t) :=
    (hX.contDiffAt).differentiableAt (by norm_num)
  have hchain : HasFDerivAt (fun s ↦ X (LA s) ω) ((fderiv ℝ (X · ω) (LA t)).comp LA) t :=
    hdf.hasFDerivAt.comp t LA.hasFDerivAt
  ext i
  rw [fieldGrad_apply]
  simp_rw [hLA_eq]
  rw [hchain.fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_inner_fieldGrad]
  have hAe : (LA (EuclideanSpace.single i 1)).ofLp = A *ᵥ Pi.single i 1 := by
    rw [Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single]
  have hAT : (Aᵀ.toEuclideanLin (fieldGrad X (LA t) ω)).ofLp =
      Aᵀ *ᵥ (fieldGrad X (LA t) ω).ofLp :=
    Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) Aᵀ (fieldGrad X (LA t) ω)
  have hi := congrFun hAT i
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [show (LA (EuclideanSpace.single i 1) : Fin N → ℝ) = A *ᵥ Pi.single i 1 from hAe, hi]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]

/-- **Hessian chain rule under linear reparametrization**: for `A : Matrix (Fin N) (Fin N) ℝ` and
`Y t ω = X (A.toEuclideanLin t) ω`, if `ContDiff ℝ 2 (X · ω)`, then
`fieldHessian Y t ω = Aᵀ * fieldHessian X (A.toEuclideanLin t) ω * A`. -/
theorem fieldHessian_comp_toEuclideanLin {X : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    {t : EuclideanSpace ℝ (Fin N)} {ω : Ω} (A : Matrix (Fin N) (Fin N) ℝ)
    (hX : ContDiff ℝ 2 (X · ω)) :
    fieldHessian (fun s ω' ↦ X (A.toEuclideanLin s) ω') t ω =
      Aᵀ * fieldHessian X (A.toEuclideanLin t) ω * A := by
  let LA : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hLA_eq : ∀ s, A.toEuclideanLin s = LA s := fun _ ↦ rfl
  ext i j
  rw [fieldHessian_eq_fderiv_fieldGrad]
  have hgrad_eq : (fun s ↦ fieldGrad (fun s' ω' ↦ X (A.toEuclideanLin s') ω') s ω j) =
      fun s ↦ ∑ l : Fin N, A l j * fieldGrad X (LA s) ω l := by
    ext s
    rw [fieldGrad_comp_toEuclideanLin A hX]
    have hAT : (Aᵀ.toEuclideanLin (fieldGrad X (LA s) ω)).ofLp =
        Aᵀ *ᵥ (fieldGrad X (LA s) ω).ofLp :=
      Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) Aᵀ (fieldGrad X (LA s) ω)
    have hj := congrFun hAT j
    simp only [hLA_eq] at hj ⊢
    rw [hj]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hgrad_eq]
  have hdiff_l : ∀ l : Fin N, DifferentiableAt ℝ (fun u ↦ fieldGrad X u ω l) (LA t) := fun l ↦ by
    let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)
    have hdf : DifferentiableAt ℝ (fderiv ℝ (X · ω)) (LA t) :=
      ((hX.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact ev.differentiableAt.comp (LA t) hdf
  have hsum_deriv : HasFDerivAt (fun s ↦ ∑ l : Fin N, A l j * fieldGrad X (LA s) ω l)
      (∑ l : Fin N, A l j • ((fderiv ℝ (fun u ↦ fieldGrad X u ω l) (LA t)).comp LA)) t := by
    have hraw := HasFDerivAt.sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) ↦
      ((hdiff_l l).hasFDerivAt.comp t LA.hasFDerivAt).const_smul (A l j)
    convert hraw using 1
    ext s
    simp [Finset.sum_apply, Function.comp_apply]
  rw [hsum_deriv.fderiv, sum_apply]
  have hLA_single : LA (EuclideanSpace.single i 1) =
      ∑ k : Fin N, A k i • EuclideanSpace.single k (1 : ℝ) := by
    ext m
    have hAe : (LA (EuclideanSpace.single i 1)).ofLp = A *ᵥ Pi.single i 1 := by
      rw [Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single]
    have hm := congrFun hAe m
    change (LA (EuclideanSpace.single i 1)).ofLp m =
      (∑ k : Fin N, A k i • EuclideanSpace.single k (1 : ℝ)).ofLp m
    rw [hm]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    hLA_single, map_sum, map_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrhs : (Aᵀ * fieldHessian X (A.toEuclideanLin t) ω * A) i j =
      ∑ k : Fin N, ∑ l : Fin N,
        A k i * fieldHessian X (LA t) ω k l * A l j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hLA_eq]
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [fieldHessian_eq_fderiv_fieldGrad]
  ring

/-- **1D gradient identification (`N = 1`)**: under the canonical linear isometry
`τ ↦ EuclideanSpace.single 0 τ`, coordinate `0` of `fieldGrad` of a pulled-back scalar process
`W : ℝ → Ω → ℝ` equals `deriv (W · ω) τ` (unconditionally, including non-differentiable points). -/
theorem fieldGrad_fin_one_eq_deriv (W : ℝ → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    fieldGrad (fun (s : EuclideanSpace ℝ (Fin 1)) ω' ↦ W (s 0) ω')
      (EuclideanSpace.single (0 : Fin 1) τ) ω 0 = deriv (W · ω) τ := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  have hfun : (fun s : EuclideanSpace ℝ (Fin 1) ↦ W (s 0) ω) = (W · ω) ∘ e := rfl
  have he_τ : e (EuclideanSpace.single (0 : Fin 1) τ) = τ := by simp [e]
  have he_1 : e (EuclideanSpace.single (0 : Fin 1) 1) = 1 := by simp [e]
  rw [fieldGrad_apply, hfun, e.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, he_τ, he_1, ← deriv]

/-- **1D Hessian identification (`N = 1`)**: under `τ ↦ EuclideanSpace.single 0 τ`, entry `(0, 0)`
of `fieldHessian` of a pulled-back scalar process `W : ℝ → Ω → ℝ` equals `deriv (deriv (W · ω)) τ`
(unconditionally). -/
theorem fieldHessian_fin_one_eq_deriv_deriv (W : ℝ → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    fieldHessian (fun (s : EuclideanSpace ℝ (Fin 1)) ω' ↦ W (s 0) ω')
      (EuclideanSpace.single (0 : Fin 1) τ) ω 0 0 = deriv (deriv (W · ω)) τ := by
  have hgrad : (fun s : EuclideanSpace ℝ (Fin 1) ↦
      fieldGrad (fun (s' : EuclideanSpace ℝ (Fin 1)) ω' ↦ W (s' 0) ω') s ω 0) =
      fun s ↦ deriv (W · ω) (s 0) := by
    ext s
    have hs : s = EuclideanSpace.single (0 : Fin 1) (s 0) := by
      ext i; fin_cases i; simp
    conv_lhs => rw [hs]
    exact fieldGrad_fin_one_eq_deriv W (s 0) ω
  rw [fieldHessian_eq_fderiv_fieldGrad, hgrad]
  exact fieldGrad_fin_one_eq_deriv (fun u ω' ↦ deriv (W · ω') u) τ ω

/-- Dual 1D gradient identification: for any random field `X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ`,
`(fieldGrad X t ω) 0 = deriv (fun τ ↦ X (EuclideanSpace.single 0 τ) ω) (t 0)`. -/
theorem fieldGrad_fin_one_apply (X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ)
    (t : EuclideanSpace ℝ (Fin 1)) (ω : Ω) :
    fieldGrad X t ω 0 = deriv (fun τ ↦ X (EuclideanSpace.single (0 : Fin 1) τ) ω) (t 0) := by
  have hX : X = fun (s : EuclideanSpace ℝ (Fin 1)) ω' ↦
      X (EuclideanSpace.single (0 : Fin 1) (s 0)) ω' := by
    ext s ω'
    congr 1
    ext i; fin_cases i; simp
  have ht : t = EuclideanSpace.single (0 : Fin 1) (t 0) := by
    ext i; fin_cases i; simp
  conv_lhs => rw [hX, ht]
  exact fieldGrad_fin_one_eq_deriv (fun τ ω' ↦ X (EuclideanSpace.single (0 : Fin 1) τ) ω') (t 0) ω

/-- Dual 1D Hessian identification: for any random field `X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ`,
`(fieldHessian X t ω) 0 0 = deriv (deriv (fun τ ↦ X (EuclideanSpace.single 0 τ) ω)) (t 0)`. -/
theorem fieldHessian_fin_one_apply (X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ)
    (t : EuclideanSpace ℝ (Fin 1)) (ω : Ω) :
    fieldHessian X t ω 0 0 =
      deriv (deriv (fun τ ↦ X (EuclideanSpace.single (0 : Fin 1) τ) ω)) (t 0) := by
  have hX : X = fun (s : EuclideanSpace ℝ (Fin 1)) ω' ↦
      X (EuclideanSpace.single (0 : Fin 1) (s 0)) ω' := by
    ext s ω'
    congr 1
    ext i; fin_cases i; simp
  have ht : t = EuclideanSpace.single (0 : Fin 1) (t 0) := by
    ext i; fin_cases i; simp
  conv_lhs => rw [hX, ht]
  exact fieldHessian_fin_one_eq_deriv_deriv
    (fun τ ω' ↦ X (EuclideanSpace.single (0 : Fin 1) τ) ω') (t 0) ω

end PathwiseJet

/-! ### Smooth centered Gaussian fields and automatic joint `2`-jet Gaussianity -/

section SmoothGaussianField

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℕ}

/-- A random field `X : EuclideanSpace ℝ (Fin N) → Ω → ℝ` is a **smooth centered Gaussian field**
under `P` if it is a centered Gaussian process with `C³` sample paths whose iterated Fréchet
derivatives up to order `3` are locally dominated in `L²(P)` on every closed ball `{‖t‖ ≤ R}`. -/
structure IsSmoothGaussianField (X : EuclideanSpace ℝ (Fin N) → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- All finite-dimensional marginals of `X` are Gaussian under `P`. -/
  isGaussianProcess : IsGaussianProcess X P
  /-- `X` is centered (`E[X(t)] = 0`) at every parameter `t`. -/
  integral_eq_zero : ∀ t, ∫ ω, X t ω ∂P = 0
  /-- Every sample path `t ↦ X t ω` is of class `C³` on `EuclideanSpace ℝ (Fin N)`. -/
  contDiff : ∀ ω, ContDiff ℝ 3 (X · ω)
  /-- On every ball `{‖t‖ ≤ R}` (`0 ≤ R`), the operator norms of `iteratedFDeriv ℝ k (X · ω) t`
  for `k ≤ 3` are uniformly bounded by a random variable `M ∈ L²(P)`. -/
  exists_memLp_two_bound : ∀ R : ℝ, 0 ≤ R → ∃ M : Ω → ℝ, MemLp M 2 P ∧
    ∀ k ≤ 3, ∀ t, ‖t‖ ≤ R → ∀ ω, ‖iteratedFDeriv ℝ k (X · ω) t‖ ≤ M ω

/-- Equivalence characterization of `IsSmoothGaussianField`. -/
@[grind =]
theorem isSmoothGaussianField_iff {X : EuclideanSpace ℝ (Fin N) → Ω → ℝ} :
    IsSmoothGaussianField X P ↔
      IsGaussianProcess X P ∧
      (∀ t, ∫ ω, X t ω ∂P = 0) ∧
      (∀ ω, ContDiff ℝ 3 (X · ω)) ∧
      (∀ R : ℝ, 0 ≤ R → ∃ M : Ω → ℝ, MemLp M 2 P ∧
        ∀ k ≤ 3, ∀ t, ‖t‖ ≤ R → ∀ ω, ‖iteratedFDeriv ℝ k (X · ω) t‖ ≤ M ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- A one-dimensional stochastic process `W : ℝ → Ω → ℝ` is a **smooth centered Gaussian process**
under `P` if it is a centered Gaussian process with `C³` sample paths whose iterated scalar
derivatives up to order `3` are locally dominated in `L²(P)` on every interval `{|τ| ≤ R}`. -/
structure IsSmoothGaussianProcess (W : ℝ → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop where
  /-- All finite-dimensional marginals of `W` are Gaussian under `P`. -/
  isGaussianProcess : IsGaussianProcess W P
  /-- `W` is centered (`E[W(τ)] = 0`) at every `τ : ℝ`. -/
  integral_eq_zero : ∀ τ, ∫ ω, W τ ω ∂P = 0
  /-- Every sample path `τ ↦ W τ ω` is of class `C³` on `ℝ`. -/
  contDiff : ∀ ω, ContDiff ℝ 3 (W · ω)
  /-- On every interval `{|τ| ≤ R}` (`0 ≤ R`), `‖iteratedDeriv k (W · ω) τ‖` (`k ≤ 3`) is bounded
  by a random variable `M ∈ L²(P)`. -/
  exists_memLp_two_bound : ∀ R : ℝ, 0 ≤ R → ∃ M : Ω → ℝ, MemLp M 2 P ∧
    ∀ k ≤ 3, ∀ τ : ℝ, ‖τ‖ ≤ R → ∀ ω, ‖iteratedDeriv k (W · ω) τ‖ ≤ M ω

/-- Equivalence characterization of `IsSmoothGaussianProcess`. -/
@[grind =]
theorem isSmoothGaussianProcess_iff {W : ℝ → Ω → ℝ} :
    IsSmoothGaussianProcess W P ↔
      IsGaussianProcess W P ∧
      (∀ τ, ∫ ω, W τ ω ∂P = 0) ∧
      (∀ ω, ContDiff ℝ 3 (W · ω)) ∧
      (∀ R : ℝ, 0 ≤ R → ∃ M : Ω → ℝ, MemLp M 2 P ∧
        ∀ k ≤ 3, ∀ τ : ℝ, ‖τ‖ ≤ R → ∀ ω, ‖iteratedDeriv k (W · ω) τ‖ ≤ M ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- **Closure of `IsSmoothGaussianField` under continuous linear reparametrization**: if `X` is a
smooth centered Gaussian field on `EuclideanSpace ℝ (Fin N)` and `L` is a continuous linear map on
`EuclideanSpace ℝ (Fin N)`, then `(t, ω) ↦ X (L t) ω` is also a smooth centered Gaussian field. -/
theorem IsSmoothGaussianField.comp_clm {X : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    (hX : IsSmoothGaussianField X P)
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    IsSmoothGaussianField (fun t ω ↦ X (L t) ω) P where
  isGaussianProcess := hX.isGaussianProcess.comp_right L
  integral_eq_zero t := hX.integral_eq_zero (L t)
  contDiff ω := (hX.contDiff ω).comp L.contDiff
  exists_memLp_two_bound R hR := by
    obtain ⟨M, hM_lp, hM_bd⟩ :=
      hX.exists_memLp_two_bound (‖L‖ * R) (mul_nonneg (norm_nonneg L) hR)
    let C : ℝ := max 1 (‖L‖ ^ 3)
    refine ⟨fun ω ↦ C * M ω, hM_lp.const_mul C, fun k hk t ht ω ↦ ?_⟩
    have hLt : ‖L t‖ ≤ ‖L‖ * R :=
      (L.le_opNorm t).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg L))
    have hM_nonneg : 0 ≤ M ω :=
      (norm_nonneg (iteratedFDeriv ℝ 0 (X · ω) 0)).trans
        (hM_bd 0 (Nat.zero_le 3) 0 (by simpa using mul_nonneg (norm_nonneg L) hR) ω)
    have hcomp : iteratedFDeriv ℝ k (fun s ↦ X (L s) ω) t =
        (iteratedFDeriv ℝ k (X · ω) (L t)).compContinuousLinearMap (fun _ ↦ L) :=
      L.iteratedFDeriv_comp_right (hX.contDiff ω) t (by exact_mod_cast hk)
    have hpow_le : ‖L‖ ^ k ≤ C := by
      by_cases h1 : ‖L‖ ≤ 1
      · exact (pow_le_one₀ (norm_nonneg L) h1).trans (le_max_left 1 _)
      · push Not at h1
        exact (pow_le_pow_right₀ h1.le hk).trans (le_max_right 1 _)
    calc
      ‖iteratedFDeriv ℝ k (fun s ↦ X (L s) ω) t‖
          ≤ ‖iteratedFDeriv ℝ k (X · ω) (L t)‖ * ∏ _ : Fin k, ‖L‖ := by
            rw [hcomp]
            exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ k (X · ω) (L t)‖ * ‖L‖ ^ k := by simp
      _ ≤ M ω * C := mul_le_mul (hM_bd k hk (L t) hLt ω) hpow_le (by positivity) hM_nonneg
      _ = C * M ω := mul_comm _ _

/-- **Closure of `IsSmoothGaussianField` under matrix reparametrization** `t ↦ A.toEuclideanLin t`
for any `A : Matrix (Fin N) (Fin N) ℝ`. -/
theorem IsSmoothGaussianField.comp_matrix {X : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    (hX : IsSmoothGaussianField X P) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsSmoothGaussianField (fun t ω ↦ X (A.toEuclideanLin t) ω) P :=
  hX.comp_clm (Matrix.toEuclideanCLM (𝕜 := ℝ) A)

/-- **1D smooth Gaussian process bridge**: `W : ℝ → Ω → ℝ` satisfies `IsSmoothGaussianProcess W P`
if and only if its pullback `(s, ω) ↦ W (s 0) ω` on `EuclideanSpace ℝ (Fin 1)` satisfies
`IsSmoothGaussianField`. -/
theorem isSmoothGaussianProcess_iff_isSmoothGaussianField {W : ℝ → Ω → ℝ} :
    IsSmoothGaussianProcess W P ↔
      IsSmoothGaussianField (fun (s : EuclideanSpace ℝ (Fin 1)) ω ↦ W (s 0) ω) P := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toLinearEquiv
      norm_map' := fun s ↦ by
        simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs] }
  have he_apply : ∀ s : EuclideanSpace ℝ (Fin 1), e s = s 0 := fun _ ↦ rfl
  have he_symm : ∀ τ : ℝ, e.symm τ = EuclideanSpace.single (0 : Fin 1) τ := fun τ ↦ by
    ext i; fin_cases i; rfl
  refine ⟨fun hW ↦ ?_, fun hX ↦ ?_⟩
  · refine ⟨hW.isGaussianProcess.comp_right (fun s : EuclideanSpace ℝ (Fin 1) ↦ s 0),
      fun t ↦ hW.integral_eq_zero (t 0),
      fun ω ↦ (hW.contDiff ω).comp e.toContinuousLinearEquiv.contDiff,
      fun R hR ↦ ?_⟩
    obtain ⟨M, hM_lp, hM_bd⟩ := hW.exists_memLp_two_bound R hR
    refine ⟨M, hM_lp, fun k hk t ht ω ↦ ?_⟩
    have hnorm_eq : ‖iteratedFDeriv ℝ k (fun s : EuclideanSpace ℝ (Fin 1) ↦ W (s 0) ω) t‖ =
        ‖iteratedDeriv k (W · ω) (t 0)‖ := by
      have hfn : (fun s : EuclideanSpace ℝ (Fin 1) ↦ W (s 0) ω) = (W · ω) ∘ e := rfl
      rw [hfn, e.norm_iteratedFDeriv_comp_right (W · ω) t k, he_apply,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    rw [hnorm_eq]
    have ht0 : ‖t 0‖ ≤ R := by
      rw [← he_apply t, e.norm_map]
      exact ht
    exact hM_bd k hk (t 0) ht0 ω
  · refine ⟨?_, fun τ ↦ hX.integral_eq_zero (e.symm τ),
      fun ω ↦ ?_, fun R hR ↦ ?_⟩
    · convert hX.isGaussianProcess.comp_right e.symm using 1
      ext τ ω; simp [Function.comp_apply, he_symm]
    · have hfn : (W · ω) = (fun s : EuclideanSpace ℝ (Fin 1) ↦ W (s 0) ω) ∘ e.symm := by
        ext τ; simp [Function.comp_apply, he_symm]
      rw [hfn]
      exact (hX.contDiff ω).comp e.symm.toContinuousLinearEquiv.contDiff
    · obtain ⟨M, hM_lp, hM_bd⟩ := hX.exists_memLp_two_bound R hR
      refine ⟨M, hM_lp, fun k hk τ hτ ω ↦ ?_⟩
      have hnorm_eq : ‖iteratedDeriv k (W · ω) τ‖ =
          ‖iteratedFDeriv ℝ k (fun s : EuclideanSpace ℝ (Fin 1) ↦ W (s 0) ω) (e.symm τ)‖ := by
        rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have hfn : (W · ω) = (fun s : EuclideanSpace ℝ (Fin 1) ↦ W (s 0) ω) ∘ e.symm := by
          ext u; simp [Function.comp_apply, he_symm]
        conv_lhs => rw [hfn]
        rw [e.symm.norm_iteratedFDeriv_comp_right _ τ k]
      rw [hnorm_eq]
      have hsymm_norm : ‖e.symm τ‖ ≤ R := by rwa [e.symm.norm_map]
      exact hM_bd k hk (e.symm τ) hsymm_norm ω

namespace IsSmoothGaussianField

variable {X : EuclideanSpace ℝ (Fin N) → Ω → ℝ}

/-- Every smooth centered Gaussian field lives on a probability space. -/
theorem isProbabilityMeasure (hX : IsSmoothGaussianField X P) : IsProbabilityMeasure P :=
  hX.isGaussianProcess.isProbabilityMeasure

/-- Pointwise sample paths of a smooth centered Gaussian field are `C²`. -/
theorem contDiff_two (hX : IsSmoothGaussianField X P) (ω : Ω) : ContDiff ℝ 2 (X · ω) :=
  (hX.contDiff ω).of_le (by norm_num)

/-- Every marginal `X t` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_eval (hX : IsSmoothGaussianField X P) (t : EuclideanSpace ℝ (Fin N)) :
    HasGaussianLaw (X t) P :=
  hX.isGaussianProcess.hasGaussianLaw_eval t

/-- Every marginal `X t` belongs to `L²(P)`. -/
theorem memLp_two_eval (hX : IsSmoothGaussianField X P) (t : EuclideanSpace ℝ (Fin N)) :
    MemLp (X t) 2 P :=
  (hX.hasGaussianLaw_eval t).memLp_two

lemma norm_single_one_le (i : Fin N) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  exact hnorm.le

lemma norm_fderiv_le_of_ball {R : ℝ} {M : Ω → ℝ}
    (hM : ∀ k ≤ 3, ∀ s, ‖s‖ ≤ R → ∀ ω, ‖iteratedFDeriv ℝ k (X · ω) s‖ ≤ M ω)
    {s : EuclideanSpace ℝ (Fin N)} (hs : ‖s‖ ≤ R) (ω : Ω) :
    ‖fderiv ℝ (X · ω) s‖ ≤ M ω := by
  rw [← norm_iteratedFDeriv_one]
  exact hM 1 (by decide) s hs ω

lemma norm_fderiv_fieldGrad_le_of_ball (hX : IsSmoothGaussianField X P) {R : ℝ}
    {M : Ω → ℝ} (hM : ∀ k ≤ 3, ∀ s, ‖s‖ ≤ R → ∀ ω, ‖iteratedFDeriv ℝ k (X · ω) s‖ ≤ M ω)
    {s : EuclideanSpace ℝ (Fin N)} (hs : ‖s‖ ≤ R) (j : Fin N) (ω : Ω) :
    ‖fderiv ℝ (fun u ↦ fieldGrad X u ω j) s‖ ≤ M ω := by
  let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hdf : DifferentiableAt ℝ (fderiv ℝ (X · ω)) s :=
    (((hX.contDiff_two ω).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hcomp : HasFDerivAt (fun u ↦ ev (fderiv ℝ (X · ω) u))
      (ev.comp (fderiv ℝ (fderiv ℝ (X · ω)) s)) s :=
    ev.hasFDerivAt.comp s hdf.hasFDerivAt
  change ‖fderiv ℝ (fun u ↦ ev (fderiv ℝ (X · ω) u)) s‖ ≤ M ω
  rw [hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun v ↦ ?_
  · exact (norm_nonneg (iteratedFDeriv ℝ 2 (X · ω) s)).trans (hM 2 (by decide) s hs ω)
  · simp only [ContinuousLinearMap.comp_apply, ev, ContinuousLinearMap.apply_apply]
    have h2 : fderiv ℝ (fderiv ℝ (X · ω)) s v (EuclideanSpace.single j 1) =
        iteratedFDeriv ℝ 2 (X · ω) s ![v, EuclideanSpace.single j 1] := by
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [h2]
    calc
      ‖iteratedFDeriv ℝ 2 (X · ω) s ![v, EuclideanSpace.single j 1]‖
          ≤ ‖iteratedFDeriv ℝ 2 (X · ω) s‖ *
              ∏ m : Fin 2, ‖![v, EuclideanSpace.single j (1 : ℝ)] m‖ :=
            (iteratedFDeriv ℝ 2 (X · ω) s).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 (X · ω) s‖ * (‖v‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) := by
            simp [Fin.prod_univ_two]
      _ ≤ ‖iteratedFDeriv ℝ 2 (X · ω) s‖ * (‖v‖ * 1) := by
            gcongr; exact norm_single_one_le j
      _ ≤ M ω * ‖v‖ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (hM 2 (by decide) s hs ω) (norm_nonneg v)

lemma norm_fderiv_fieldHessian_le_of_ball (hX : IsSmoothGaussianField X P) {R : ℝ}
    {M : Ω → ℝ} (hM : ∀ k ≤ 3, ∀ s, ‖s‖ ≤ R → ∀ ω, ‖iteratedFDeriv ℝ k (X · ω) s‖ ≤ M ω)
    {s : EuclideanSpace ℝ (Fin N)} (hs : ‖s‖ ≤ R) (i j : Fin N) (ω : Ω) :
    ‖fderiv ℝ (fun u ↦ fieldHessian X u ω i j) s‖ ≤ M ω := by
  let ev_j : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  let ev_ij : (EuclideanSpace ℝ (Fin N) →L[ℝ] (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    ev_j.comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
      (EuclideanSpace.single i 1))
  have heq_fn : (fun u ↦ fieldHessian X u ω i j) =
      fun u ↦ ev_ij (fderiv ℝ (fderiv ℝ (X · ω)) u) := by
    ext u
    exact fieldHessian_eq_sndFDeriv (hX.contDiff_two ω) i j
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (X · ω))) s := by
    have hc2 : ContDiff ℝ 2 (fderiv ℝ (X · ω)) :=
      (hX.contDiff ω).fderiv_right (m := 2) (by norm_num)
    exact ((hc2.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun u ↦ ev_ij (fderiv ℝ (fderiv ℝ (X · ω)) u))
      (ev_ij.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ (X · ω))) s)) s :=
    ev_ij.hasFDerivAt.comp s hdf2.hasFDerivAt
  rw [heq_fn, hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun v ↦ ?_
  · exact (norm_nonneg (iteratedFDeriv ℝ 3 (X · ω) s)).trans (hM 3 (by decide) s hs ω)
  · simp only [ContinuousLinearMap.comp_apply, ev_ij, ev_j, ContinuousLinearMap.apply_apply]
    have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (X · ω))) s v
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        iteratedFDeriv ℝ 3 (X · ω) s
          ![v, EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
      rfl
    rw [h3]
    calc
      ‖iteratedFDeriv ℝ 3 (X · ω) s
          ![v, EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖
          ≤ ‖iteratedFDeriv ℝ 3 (X · ω) s‖ *
              ∏ m : Fin 3, ‖![v, EuclideanSpace.single i (1 : ℝ),
                EuclideanSpace.single j (1 : ℝ)] m‖ :=
            (iteratedFDeriv ℝ 3 (X · ω) s).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 3 (X · ω) s‖ *
            (‖v‖ * (‖EuclideanSpace.single i (1 : ℝ)‖ *
              ‖EuclideanSpace.single j (1 : ℝ)‖)) := by
            simp [Fin.prod_univ_three]
      _ ≤ ‖iteratedFDeriv ℝ 3 (X · ω) s‖ * (‖v‖ * (1 * 1)) := by
            gcongr
            · exact norm_single_one_le i
            · exact norm_single_one_le j
      _ ≤ M ω * ‖v‖ := by
            rw [mul_one, mul_one]
            exact mul_le_mul_of_nonneg_right (hM 3 (by decide) s hs ω) (norm_nonneg v)

private lemma abs_firstDiff_sub_fieldGrad_le (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) {M : Ω → ℝ}
    (hM : ∀ k ≤ 3, ∀ s, ‖s‖ ≤ ‖t‖ + 2 → ∀ ω, ‖iteratedFDeriv ℝ k (X · ω) s‖ ≤ M ω)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (i : Fin N) (ω : Ω) :
    ‖h⁻¹ * (X (t + h • EuclideanSpace.single i 1) ω - X t ω) - fieldGrad X t ω i‖ ≤
      M ω * h := by
  let ei : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  let g : ℝ → ℝ := fun τ ↦ X (t + τ • ei) ω - τ * fieldGrad X t ω i
  have hg_diff : ∀ τ ∈ Icc (0 : ℝ) h, DifferentiableAt ℝ g τ := fun τ _ ↦ by
    have hlin : DifferentiableAt ℝ (fun u : ℝ ↦ t + u • ei) τ :=
      differentiableAt_const _ |>.add (differentiableAt_id.smul_const ei)
    exact (((hX.contDiff ω).differentiable (by norm_num) _).comp τ hlin).sub
      (differentiableAt_id.mul_const _)
  have hg_deriv_bd : ∀ τ ∈ Icc (0 : ℝ) h, ‖deriv g τ‖ ≤ M ω * h := fun τ hτ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ t + u • ei) ei τ := by
      simpa using (hasDerivAt_id τ).smul_const ei |>.const_add t
    have hd1 : HasDerivAt (fun u : ℝ ↦ X (t + u • ei) ω)
        (fderiv ℝ (X · ω) (t + τ • ei) ei) τ :=
      (((hX.contDiff ω).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt τ hlin)
    have hd2 : HasDerivAt (fun u : ℝ ↦ u * fieldGrad X t ω i) (fieldGrad X t ω i) τ := by
      simpa using (hasDerivAt_id τ).mul_const (fieldGrad X t ω i)
    have hgd : HasDerivAt g (fieldGrad X (t + τ • ei) ω i - fieldGrad X t ω i) τ :=
      hd1.sub hd2
    rw [hgd.deriv]
    have hball_sub : ∀ u ∈ Metric.closedBall t 2, ‖u‖ ≤ ‖t‖ + 2 := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      linarith [norm_sub_rev u t, norm_le_norm_add_norm_sub' u t]
    have ht_mem : t ∈ Metric.closedBall t 2 := Metric.mem_closedBall_self (by norm_num)
    have hs_mem : t + τ • ei ∈ Metric.closedBall t 2 := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hτ.1]
      have hle1 : τ * ‖ei‖ ≤ τ :=
        (mul_le_mul_of_nonneg_left (norm_single_one_le i) hτ.1).trans_eq (mul_one τ)
      linarith [hτ.2, hh1]
    have hmvt := (convex_closedBall t 2).norm_image_sub_le_of_norm_fderiv_le
      (f := fun u ↦ fieldGrad X u ω i) (C := M ω)
      (fun u _ ↦ by
        let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ ei
        exact ev.differentiableAt.comp u
          ((((hX.contDiff_two ω).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero))
      (fun u hu ↦ hX.norm_fderiv_fieldGrad_le_of_ball hM (hball_sub u hu) i ω)
      ht_mem hs_mem
    have hM0 : 0 ≤ M ω :=
      (norm_nonneg (iteratedFDeriv ℝ 0 (X · ω) t)).trans
        (hM 0 (by decide) t (hball_sub t ht_mem) ω)
    have hstep_norm : ‖(t + τ • ei) - t‖ ≤ h := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
      exact (mul_le_mul_of_nonneg_left (norm_single_one_le i) hτ.1).trans (by linarith [hτ.2])
    exact hmvt.trans (mul_le_mul_of_nonneg_left hstep_norm hM0)
  have hmvt_g := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_deriv_le
    hg_diff hg_deriv_bd (left_mem_Icc.2 hh0.le) (right_mem_Icc.2 hh0.le)
  have hg_diff_val : g h - g 0 =
      X (t + h • ei) ω - X t ω - h * fieldGrad X t ω i := by
    simp [g]
    ring
  rw [hg_diff_val, sub_zero, Real.norm_of_nonneg hh0.le] at hmvt_g
  have hdiv : h⁻¹ * (X (t + h • ei) ω - X t ω) - fieldGrad X t ω i =
      h⁻¹ * (X (t + h • ei) ω - X t ω - h * fieldGrad X t ω i) := by
    field_simp [hh0.ne']
  change ‖h⁻¹ * (X (t + h • ei) ω - X t ω) - fieldGrad X t ω i‖ ≤ M ω * h
  rw [hdiv, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hh0.le)]
  calc
    h⁻¹ * ‖X (t + h • ei) ω - X t ω - h * fieldGrad X t ω i‖
        ≤ h⁻¹ * (M ω * h * h) := mul_le_mul_of_nonneg_left hmvt_g (inv_nonneg.2 hh0.le)
    _ = M ω * h := by field_simp [hh0.ne']

private lemma abs_secondDiff_sub_fieldHessian_le (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) {M : Ω → ℝ}
    (hM : ∀ k ≤ 3, ∀ s, ‖s‖ ≤ ‖t‖ + 2 → ∀ ω, ‖iteratedFDeriv ℝ k (X · ω) s‖ ≤ M ω)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (i j : Fin N) (ω : Ω) :
    ‖(h ^ 2)⁻¹ * (X (t + h • EuclideanSpace.single i 1 + h • EuclideanSpace.single j 1) ω -
        X (t + h • EuclideanSpace.single i 1) ω -
        X (t + h • EuclideanSpace.single j 1) ω + X t ω) - fieldHessian X t ω i j‖ ≤
      2 * M ω * h := by
  let ei : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1
  have hball_sub : ∀ u ∈ Metric.closedBall t 2, ‖u‖ ≤ ‖t‖ + 2 := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    linarith [norm_sub_rev u t, norm_le_norm_add_norm_sub' u t]
  have ht_mem : t ∈ Metric.closedBall t 2 := Metric.mem_closedBall_self (by norm_num)
  have hM0 : 0 ≤ M ω :=
    (norm_nonneg (iteratedFDeriv ℝ 0 (X · ω) t)).trans
      (hM 0 (by decide) t (hball_sub t ht_mem) ω)
  let ψ : ℝ → ℝ := fun τ ↦
    X (t + τ • ei + h • ej) ω - X (t + τ • ei) ω - τ * h * fieldHessian X t ω i j
  have hψ_diff : ∀ τ ∈ Icc (0 : ℝ) h, DifferentiableAt ℝ ψ τ := fun τ _ ↦ by
    have hlin1 : DifferentiableAt ℝ (fun u : ℝ ↦ t + u • ei + h • ej) τ :=
      (differentiableAt_const _ |>.add (differentiableAt_id.smul_const ei)).add
        (differentiableAt_const _)
    have hlin2 : DifferentiableAt ℝ (fun u : ℝ ↦ t + u • ei) τ :=
      differentiableAt_const _ |>.add (differentiableAt_id.smul_const ei)
    have hf := (hX.contDiff ω).differentiable (by norm_num)
    exact ((hf _).comp τ hlin1 |>.sub ((hf _).comp τ hlin2)).sub
      ((differentiableAt_id.mul_const h).mul_const _)
  have hψ_deriv_bd : ∀ τ ∈ Icc (0 : ℝ) h, ‖deriv ψ τ‖ ≤ 2 * M ω * h ^ 2 := fun τ hτ ↦ by
    have hlin1 : HasDerivAt (fun u : ℝ ↦ t + u • ei + h • ej) ei τ := by
      simpa using ((hasDerivAt_id τ).smul_const ei |>.const_add t).add_const (h • ej)
    have hlin2 : HasDerivAt (fun u : ℝ ↦ t + u • ei) ei τ := by
      simpa using (hasDerivAt_id τ).smul_const ei |>.const_add t
    have hd1 : HasDerivAt (fun u : ℝ ↦ X (t + u • ei + h • ej) ω)
        (fieldGrad X (t + τ • ei + h • ej) ω i) τ :=
      (((hX.contDiff ω).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt τ hlin1)
    have hd2 : HasDerivAt (fun u : ℝ ↦ X (t + u • ei) ω)
        (fieldGrad X (t + τ • ei) ω i) τ :=
      (((hX.contDiff ω).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt τ hlin2)
    have hd3 : HasDerivAt (fun u : ℝ ↦ u * h * fieldHessian X t ω i j)
        (h * fieldHessian X t ω i j) τ := by
      simpa [mul_assoc] using (hasDerivAt_id τ).mul_const (h * fieldHessian X t ω i j)
    have hψd : HasDerivAt ψ
        (fieldGrad X (t + τ • ei + h • ej) ω i - fieldGrad X (t + τ • ei) ω i -
          h * fieldHessian X t ω i j) τ :=
      (hd1.sub hd2).sub hd3
    rw [hψd.deriv]
    let s := t + τ • ei
    let η : ℝ → ℝ := fun σ ↦ fieldGrad X (s + σ • ej) ω i - σ * fieldHessian X t ω i j
    have hη_diff : ∀ σ ∈ Icc (0 : ℝ) h, DifferentiableAt ℝ η σ := fun σ _ ↦ by
      have hlin : DifferentiableAt ℝ (fun u : ℝ ↦ s + u • ej) σ :=
        differentiableAt_const _ |>.add (differentiableAt_id.smul_const ej)
      let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ei
      have hg_d : DifferentiableAt ℝ (fun u ↦ fieldGrad X u ω i) (s + σ • ej) :=
        ev.differentiableAt.comp _
          ((((hX.contDiff_two ω).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero)
      exact (hg_d.comp σ hlin).sub (differentiableAt_id.mul_const _)
    have hη_deriv_bd : ∀ σ ∈ Icc (0 : ℝ) h, ‖deriv η σ‖ ≤ 2 * M ω * h := fun σ hσ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ s + u • ej) ej σ := by
        simpa using (hasDerivAt_id σ).smul_const ej |>.const_add s
      let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ei
      have hg_d : DifferentiableAt ℝ (fun u ↦ fieldGrad X u ω i) (s + σ • ej) :=
        ev.differentiableAt.comp _
          ((((hX.contDiff_two ω).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero)
      have hd_η1 : HasDerivAt (fun u : ℝ ↦ fieldGrad X (s + u • ej) ω i)
          (fieldHessian X (s + σ • ej) ω j i) σ := by
        have hg_fd : HasFDerivAt (fun u ↦ fieldGrad X u ω i)
            (fderiv ℝ (fun u ↦ fieldGrad X u ω i) (s + σ • ej)) (s + σ • ej) := hg_d.hasFDerivAt
        exact hg_fd.comp_hasDerivAt σ hlin
      have hd_η2 : HasDerivAt (fun u : ℝ ↦ u * fieldHessian X t ω i j)
          (fieldHessian X t ω i j) σ := by
        simpa using (hasDerivAt_id σ).mul_const (fieldHessian X t ω i j)
      have hηd : HasDerivAt η (fieldHessian X (s + σ • ej) ω j i - fieldHessian X t ω i j) σ :=
        hd_η1.sub hd_η2
      rw [hηd.deriv]
      have hsymm1 : fieldHessian X (s + σ • ej) ω j i = fieldHessian X (s + σ • ej) ω i j :=
        congrFun (congrFun (isSymm_fieldHessian (hX.contDiff_two ω)) i) j
      rw [hsymm1]
      have hdist_le : ‖(s + σ • ej) - t‖ ≤ 2 * h := by
        have heq_sub : s + σ • ej - t = τ • ei + σ • ej := by simp [s]; abel
        rw [heq_sub]
        have h1 : ‖τ • ei‖ ≤ h := by
          rw [norm_smul, Real.norm_of_nonneg hτ.1]
          exact (mul_le_mul_of_nonneg_left (norm_single_one_le i) hτ.1).trans (by linarith [hτ.2])
        have h2 : ‖σ • ej‖ ≤ h := by
          rw [norm_smul, Real.norm_of_nonneg hσ.1]
          exact (mul_le_mul_of_nonneg_left (norm_single_one_le j) hσ.1).trans (by linarith [hσ.2])
        linarith [norm_add_le (τ • ei) (σ • ej)]
      have hu_mem : s + σ • ej ∈ Metric.closedBall t 2 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        linarith [hdist_le, hh1]
      have hmvt_H := (convex_closedBall t 2).norm_image_sub_le_of_norm_fderiv_le
        (f := fun u ↦ fieldHessian X u ω i j) (C := M ω)
        (fun u _ ↦ by
          let ev_j : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
            ContinuousLinearMap.apply ℝ ℝ ej
          let ev_ij :
              (EuclideanSpace ℝ (Fin N) →L[ℝ] (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
            ev_j.comp (ContinuousLinearMap.apply ℝ _ ei)
          have heq_fn : (fun w ↦ fieldHessian X w ω i j) =
              fun w ↦ ev_ij (fderiv ℝ (fderiv ℝ (X · ω)) w) := by
            ext w; exact fieldHessian_eq_sndFDeriv (hX.contDiff_two ω) i j
          rw [heq_fn]
          have hc2 : ContDiff ℝ 2 (fderiv ℝ (X · ω)) :=
            (hX.contDiff ω).fderiv_right (m := 2) (by norm_num)
          exact ev_ij.differentiableAt.comp u
            (((hc2.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
        (fun u hu ↦ hX.norm_fderiv_fieldHessian_le_of_ball hM (hball_sub u hu) i j ω)
        ht_mem hu_mem
      calc
        ‖fieldHessian X (s + σ • ej) ω i j - fieldHessian X t ω i j‖
            ≤ M ω * ‖(s + σ • ej) - t‖ := hmvt_H
        _ ≤ M ω * (2 * h) := mul_le_mul_of_nonneg_left hdist_le hM0
        _ = 2 * M ω * h := by ring
    have hmvt_η := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_deriv_le
      hη_diff hη_deriv_bd (left_mem_Icc.2 hh0.le) (right_mem_Icc.2 hh0.le)
    have hη_val : η h - η 0 =
        fieldGrad X (t + τ • ei + h • ej) ω i - fieldGrad X (t + τ • ei) ω i -
          h * fieldHessian X t ω i j := by
      simp [η, s]; ring
    rw [hη_val, sub_zero, Real.norm_of_nonneg hh0.le] at hmvt_η
    calc
      ‖fieldGrad X (t + τ • ei + h • ej) ω i - fieldGrad X (t + τ • ei) ω i -
          h * fieldHessian X t ω i j‖
          ≤ 2 * M ω * h * h := hmvt_η
      _ = 2 * M ω * h ^ 2 := by ring
  have hmvt_ψ := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_deriv_le
    hψ_diff hψ_deriv_bd (left_mem_Icc.2 hh0.le) (right_mem_Icc.2 hh0.le)
  have hψ_val : ψ h - ψ 0 =
      (X (t + h • ei + h • ej) ω - X (t + h • ei) ω - X (t + h • ej) ω + X t ω) -
        h ^ 2 * fieldHessian X t ω i j := by
    simp [ψ]
    ring
  rw [hψ_val, sub_zero, Real.norm_of_nonneg hh0.le] at hmvt_ψ
  have hsq_pos : 0 < h ^ 2 := sq_pos_of_pos hh0
  have hdiv : (h ^ 2)⁻¹ * (X (t + h • ei + h • ej) ω - X (t + h • ei) ω -
        X (t + h • ej) ω + X t ω) - fieldHessian X t ω i j =
      (h ^ 2)⁻¹ * ((X (t + h • ei + h • ej) ω - X (t + h • ei) ω -
        X (t + h • ej) ω + X t ω) - h ^ 2 * fieldHessian X t ω i j) := by
    field_simp [hsq_pos.ne']
  change ‖(h ^ 2)⁻¹ * (X (t + h • ei + h • ej) ω - X (t + h • ei) ω -
      X (t + h • ej) ω + X t ω) - fieldHessian X t ω i j‖ ≤ 2 * M ω * h
  rw [hdiv, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hsq_pos.le)]
  calc
    (h ^ 2)⁻¹ * ‖X (t + h • ei + h • ej) ω - X (t + h • ei) ω -
        X (t + h • ej) ω + X t ω - h ^ 2 * fieldHessian X t ω i j‖
        ≤ (h ^ 2)⁻¹ * (2 * M ω * h ^ 2 * h) :=
          mul_le_mul_of_nonneg_left hmvt_ψ (inv_nonneg.2 hsq_pos.le)
    _ = 2 * M ω * h := by field_simp [hsq_pos.ne']

lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- First-order finite-difference quotients `(n + 1) * (X (t + (n + 1)⁻¹ • e_i) ω - X t ω)`
converge in `L²(P)` to `fieldGrad X t · i`. -/
theorem tendsto_eLpNorm_firstDiff_fieldGrad (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    Tendsto (fun n : ℕ ↦ eLpNorm
      ((fun ω ↦ ((n : ℝ) + 1) *
        (X (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1) ω - X t ω)) -
        fun ω ↦ fieldGrad X t ω i) 2 P) atTop (𝓝 0) := by
  have := hX.isProbabilityMeasure
  obtain ⟨M, hM_lp, hM_bd⟩ := hX.exists_memLp_two_bound (‖t‖ + 2) (by positivity)
  let D_n : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) + 1) *
    (X (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1) ω - X t ω)
  have hDn_meas : ∀ n, AEStronglyMeasurable (D_n n) P := fun n ↦ by
    have h1 :=
      (hX.memLp_two_eval (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1)).aestronglyMeasurable
    have h2 := (hX.memLp_two_eval t).aestronglyMeasurable
    exact (h1.sub h2).const_mul ((n : ℝ) + 1)
  have hpt_bd : ∀ n ω, ‖D_n n ω - fieldGrad X t ω i‖ ≤ M ω * ((n : ℝ) + 1)⁻¹ := fun n ω ↦ by
    have hh0 : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
    have hh1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa [D_n, inv_inv] using hX.abs_firstDiff_sub_fieldGrad_le t hM_bd hh0 hh1 i ω
  have hpt_lim : ∀ ω, Tendsto (fun n ↦ D_n n ω) atTop (𝓝 (fieldGrad X t ω i)) := fun ω ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ ↦ M ω * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_nat_add_one.const_mul (M ω)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (hpt_bd · ω) h0
  have hg_meas : AEStronglyMeasurable (fun ω ↦ fieldGrad X t ω i) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hDn_meas (.of_forall hpt_lim)
  have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹ * eLpNorm M 2 P) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_inv_nat_add_one
    simpa using ENNReal.Tendsto.mul_const hinv (Or.inr hM_lp.eLpNorm_lt_top.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ zero_le) (fun n ↦ ?_)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hDn_meas n).sub hg_meas) (.of_forall fun ω ↦ ?_) 2
  calc
    ‖D_n n ω - fieldGrad X t ω i‖ ≤ M ω * ((n : ℝ) + 1)⁻¹ := hpt_bd n ω
    _ ≤ ((n : ℝ) + 1)⁻¹ * ‖M ω‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_abs_self (M ω) |>.trans_eq (Real.norm_eq_abs _).symm)
        (inv_nonneg.2 (by positivity))

/-- Second-order finite-difference quotients converge in `L²(P)` to `fieldHessian X t · i j`. -/
theorem tendsto_eLpNorm_secondDiff_fieldHessian (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    Tendsto (fun n : ℕ ↦ eLpNorm
      ((fun ω ↦ ((n : ℝ) + 1) ^ 2 *
        (X (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1 +
            ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1) ω -
          X (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1) ω -
          X (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1) ω + X t ω)) -
        fun ω ↦ fieldHessian X t ω i j) 2 P) atTop (𝓝 0) := by
  have := hX.isProbabilityMeasure
  obtain ⟨M, hM_lp, hM_bd⟩ := hX.exists_memLp_two_bound (‖t‖ + 2) (by positivity)
  let H_n : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) + 1) ^ 2 *
    (X (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1 +
        ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1) ω -
      X (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1) ω -
      X (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1) ω + X t ω)
  have hHn_meas : ∀ n, AEStronglyMeasurable (H_n n) P := fun n ↦ by
    let s12 := t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1 +
      ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1
    have h1 := (hX.memLp_two_eval s12).aestronglyMeasurable
    have h2 :=
      (hX.memLp_two_eval (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1)).aestronglyMeasurable
    have h3 :=
      (hX.memLp_two_eval (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1)).aestronglyMeasurable
    have h4 := (hX.memLp_two_eval t).aestronglyMeasurable
    exact (((h1.sub h2).sub h3).add h4).const_mul (((n : ℝ) + 1) ^ 2)
  have hpt_bd : ∀ n ω, ‖H_n n ω - fieldHessian X t ω i j‖ ≤ 2 * M ω * ((n : ℝ) + 1)⁻¹ :=
    fun n ω ↦ by
      have hh0 : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
      have hh1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hpow : (((n : ℝ) + 1)⁻¹ ^ 2)⁻¹ = ((n : ℝ) + 1) ^ 2 := by rw [inv_pow, inv_inv]
      simpa [H_n, hpow] using hX.abs_secondDiff_sub_fieldHessian_le t hM_bd hh0 hh1 i j ω
  have hpt_lim : ∀ ω, Tendsto (fun n ↦ H_n n ω) atTop (𝓝 (fieldHessian X t ω i j)) := fun ω ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ ↦ 2 * M ω * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_nat_add_one.const_mul (2 * M ω)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (hpt_bd · ω) h0
  have hH_meas : AEStronglyMeasurable (fun ω ↦ fieldHessian X t ω i j) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hHn_meas (.of_forall hpt_lim)
  have h0 : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (2 * ((n : ℝ) + 1)⁻¹) * eLpNorm M 2 P) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * ((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
      simpa using tendsto_inv_nat_add_one.const_mul (2 : ℝ)
    simpa using ENNReal.Tendsto.mul_const hinv (Or.inr hM_lp.eLpNorm_lt_top.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ zero_le) (fun n ↦ ?_)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hHn_meas n).sub hH_meas) (.of_forall fun ω ↦ ?_) 2
  calc
    ‖H_n n ω - fieldHessian X t ω i j‖ ≤ 2 * M ω * ((n : ℝ) + 1)⁻¹ := hpt_bd n ω
    _ ≤ 2 * ((n : ℝ) + 1)⁻¹ * ‖M ω‖ := by
      have hm_le : M ω ≤ ‖M ω‖ := le_abs_self (M ω) |>.trans_eq (Real.norm_eq_abs _).symm
      have hc0 : 0 ≤ 2 * ((n : ℝ) + 1)⁻¹ := by positivity
      nlinarith

/-- Coordinate-indexed `2`-jet family `(Unit ⊕ Fin N ⊕ (Fin N × Fin N)) → Ω → ℝ` of a random field
`X` at `t`: `inl ()` is `X t`, `inr (inl i)` is `fieldGrad X t · i`, and `inr (inr (i, j))` is
`fieldHessian X t · i j`. -/
noncomputable def jetCoords (X : EuclideanSpace ℝ (Fin N) → Ω → ℝ)
    (t : EuclideanSpace ℝ (Fin N)) :
    (Unit ⊕ Fin N ⊕ (Fin N × Fin N)) → Ω → ℝ
  | .inl () => X t
  | .inr (.inl i) => fun ω ↦ fieldGrad X t ω i
  | .inr (.inr p) => fun ω ↦ fieldHessian X t ω p.1 p.2

/-- Joint Gaussianity of the coordinate-indexed `2`-jet family `jetCoords X t`. -/
theorem hasGaussianLaw_jetCoords (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) :
    HasGaussianLaw (fun ω k ↦ jetCoords X t k ω) P := by
  classical
  let Idx := Unit ⊕ Fin N ⊕ (Fin N × Fin N)
  let h_step : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let D_n : ℕ → Fin N → Ω → ℝ := fun n i ω ↦
    ((n : ℝ) + 1) * (X (t + h_step n • EuclideanSpace.single i 1) ω - X t ω)
  let H_n : ℕ → Fin N → Fin N → Ω → ℝ := fun n i j ω ↦
    ((n : ℝ) + 1) ^ 2 *
      (X (t + h_step n • EuclideanSpace.single i 1 + h_step n • EuclideanSpace.single j 1) ω -
        X (t + h_step n • EuclideanSpace.single i 1) ω -
        X (t + h_step n • EuclideanSpace.single j 1) ω + X t ω)
  let Y_n : ℕ → Ω → (Idx → ℝ) := fun n ω k ↦ match k with
    | .inl () => X t ω
    | .inr (.inl i) => D_n n i ω
    | .inr (.inr p) => H_n n p.1 p.2 ω
  let Y : Ω → (Idx → ℝ) := fun ω k ↦ jetCoords X t k ω
  have hYn_gauss : ∀ n, HasGaussianLaw (Y_n n) P := fun n ↦ by
    let S0 : Finset (EuclideanSpace ℝ (Fin N)) := {t}
    let S1 : Finset (EuclideanSpace ℝ (Fin N)) :=
      Finset.univ.image fun i : Fin N ↦ t + h_step n • EuclideanSpace.single i 1
    let S2 : Finset (EuclideanSpace ℝ (Fin N)) :=
      (Finset.univ ×ˢ Finset.univ).image fun p : Fin N × Fin N ↦
        t + h_step n • EuclideanSpace.single p.1 1 + h_step n • EuclideanSpace.single p.2 1
    let I : Finset (EuclideanSpace ℝ (Fin N)) := S0 ∪ S1 ∪ S2
    have ht_mem : t ∈ I := by simp [I, S0]
    have hs1_mem : ∀ i : Fin N, t + h_step n • EuclideanSpace.single i 1 ∈ I := fun i ↦ by
      simp [I, S1]
    have hs2_mem : ∀ i j : Fin N,
        t + h_step n • EuclideanSpace.single i 1 + h_step n • EuclideanSpace.single j 1 ∈ I :=
      fun i j ↦ Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j), by simp, rfl⟩)
    let L_coord : Idx → ((I → ℝ) →L[ℝ] ℝ)
      | .inl () => ContinuousLinearMap.proj ⟨t, ht_mem⟩
      | .inr (.inl i) => ((n : ℝ) + 1) •
          (ContinuousLinearMap.proj ⟨_, hs1_mem i⟩ - ContinuousLinearMap.proj ⟨t, ht_mem⟩)
      | .inr (.inr p) => ((n : ℝ) + 1) ^ 2 •
          (ContinuousLinearMap.proj ⟨_, hs2_mem p.1 p.2⟩ -
            ContinuousLinearMap.proj ⟨_, hs1_mem p.1⟩ -
            ContinuousLinearMap.proj ⟨_, hs1_mem p.2⟩ +
            ContinuousLinearMap.proj ⟨t, ht_mem⟩)
    let Ltot : (I → ℝ) →L[ℝ] (Idx → ℝ) := ContinuousLinearMap.pi L_coord
    have heq : Y_n n = Ltot ∘ (fun ω ↦ I.restrict (X · ω)) := by
      ext ω k
      rcases k with ⟨⟩ | (i | ⟨i, j⟩)
      · simp [Y_n, Ltot, L_coord]
      · simp [Y_n, Ltot, L_coord, D_n]
      · simp only [Y_n, Ltot, Function.comp_apply, ContinuousLinearMap.pi_apply, L_coord,
          smul_apply, add_apply, sub_apply, ContinuousLinearMap.proj_apply, Finset.restrict_def,
          smul_eq_mul, H_n]
    rw [heq]
    exact (hX.isGaussianProcess.hasGaussianLaw I).map Ltot
  have hcoord_lim : ∀ k : Idx,
      Tendsto (fun n ↦ eLpNorm ((fun ω ↦ Y_n n ω k) - fun ω ↦ Y ω k) 2 P) atTop (𝓝 0) := by
    intro k
    rcases k with ⟨⟩ | (i | ⟨i, j⟩)
    · simp [Y_n, Y, jetCoords]
    · exact hX.tendsto_eLpNorm_firstDiff_fieldGrad t i
    · exact hX.tendsto_eLpNorm_secondDiff_fieldHessian t i j
  have hcoord_lp : ∀ k : Idx, MemLp (fun ω ↦ Y ω k) 2 P := fun k ↦
    HasGaussianLaw.memLp_two_of_tendsto_eLpNorm
      (fun n ↦ (hYn_gauss n).eval k) (hcoord_lim k)
  have hY_meas : AEMeasurable Y P :=
    AEMeasurable.of_eval fun k ↦ (hcoord_lp k).aemeasurable
  have hY_lim : Tendsto (fun n ↦ eLpNorm (Y_n n - Y) 2 P) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n ↦
        ∑ k : Idx, eLpNorm ((fun ω ↦ Y_n n ω k) - fun ω ↦ Y ω k) 2 P) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset Idx) fun k _ ↦ hcoord_lim k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have hdecomp : Y_n n - Y =
        ∑ k : Idx, fun ω ↦ Pi.single k (Y_n n ω k - Y ω k) := by
      ext ω m
      simp [Finset.sum_apply, Pi.single_apply]
    have hmeas_k : ∀ k : Idx,
        AEStronglyMeasurable (fun ω ↦ Pi.single (M := fun _ : Idx ↦ ℝ) k (Y_n n ω k - Y ω k)) P :=
      fun k ↦
        (ContinuousLinearMap.single ℝ (fun _ : Idx ↦ ℝ) k).continuous.comp_aestronglyMeasurable
          ((((hYn_gauss n).eval k).memLp_two.sub (hcoord_lp k)).aestronglyMeasurable)
    rw [hdecomp]
    calc
      eLpNorm (∑ k : Idx, fun ω ↦ Pi.single k (Y_n n ω k - Y ω k)) 2 P
          ≤ ∑ k : Idx,
              eLpNorm (fun ω ↦ Pi.single (M := fun _ : Idx ↦ ℝ) k (Y_n n ω k - Y ω k)) 2 P :=
            eLpNorm_sum_le one_le_two
      _ ≤ ∑ k : Idx, eLpNorm ((fun ω ↦ Y_n n ω k) - fun ω ↦ Y ω k) 2 P := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            simpa using eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 1) (hmeas_k k)
              (.of_forall fun ω ↦ by
                rw [one_mul, Pi.norm_single]
                rfl) 2
  exact HasGaussianLaw.of_tendsto_eLpNorm hYn_gauss hY_meas hY_lim

/-- **Automatic joint Gaussianity of the full `2`-jet `(X(t), (∇X(t), ∇²X(t)))`** of a smooth
centered Gaussian field at any parameter `t : EuclideanSpace ℝ (Fin N)`. -/
theorem hasGaussianLaw_jet (hX : IsSmoothGaussianField X P) (t : EuclideanSpace ℝ (Fin N)) :
    HasGaussianLaw (fun ω ↦ (X t ω, (fieldGrad X t ω, fieldHessian X t ω))) P := by
  let Idx := Unit ⊕ Fin N ⊕ (Fin N × Fin N)
  let L0 : (Idx → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inl ())
  let L1 : (Idx → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Sum.inr (Sum.inl i)))
  let L2_lin : (Idx → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ v (Sum.inr (Sum.inr (i, j)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL2_cont : Continuous L2_lin :=
    continuous_matrix fun i j ↦ continuous_apply (Sum.inr (Sum.inr (i, j)) : Idx)
  let L2 : (Idx → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ := ⟨L2_lin, hL2_cont⟩
  let Ltot : (Idx → ℝ) →L[ℝ] ℝ × (EuclideanSpace ℝ (Fin N) × Matrix (Fin N) (Fin N) ℝ) :=
    L0.prod (L1.prod L2)
  have hLtot_meas : Measurable Ltot := by
    refine Measurable.prodMk L0.continuous.measurable
      (Measurable.prodMk L1.continuous.measurable ?_)
    exact Measurable.of_eval_matrix _ fun i j ↦
      measurable_pi_apply (Sum.inr (Sum.inr (i, j)) : Idx)
  exact (hX.hasGaussianLaw_jetCoords t).map_of_measurable Ltot hLtot_meas

/-- Every gradient vector `fieldGrad X t` of a smooth centered Gaussian field has a Gaussian law. -/
theorem hasGaussianLaw_fieldGrad (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) :
    HasGaussianLaw (fieldGrad X t) P := by
  let Idx := Unit ⊕ Fin N ⊕ (Fin N × Fin N)
  let L1 : (Idx → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Sum.inr (Sum.inl i)))
  exact (hX.hasGaussianLaw_jetCoords t).map L1

/-- Every Hessian matrix `fieldHessian X t` of a smooth centered Gaussian field has a Gaussian
law. -/
theorem hasGaussianLaw_fieldHessian (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) :
    HasGaussianLaw (fieldHessian X t) P := by
  let Idx := Unit ⊕ Fin N ⊕ (Fin N × Fin N)
  let L2_lin : (Idx → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ v (Sum.inr (Sum.inr (i, j)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL2_cont : Continuous L2_lin :=
    continuous_matrix fun i j ↦ continuous_apply (Sum.inr (Sum.inr (i, j)) : Idx)
  let L2 : (Idx → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ := ⟨L2_lin, hL2_cont⟩
  have hL2_meas : Measurable L2 :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (Sum.inr (Sum.inr (i, j)) : Idx)
  exact (hX.hasGaussianLaw_jetCoords t).map_of_measurable L2 hL2_meas

/-- Every gradient coordinate `ω ↦ fieldGrad X t ω i` belongs to `L²(P)`. -/
theorem memLp_two_fieldGrad (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    MemLp (fun ω ↦ fieldGrad X t ω i) 2 P :=
  ((hX.hasGaussianLaw_jetCoords t).eval (.inr (.inl i))).memLp_two

/-- Every Hessian entry `ω ↦ fieldHessian X t ω i j` belongs to `L²(P)`. -/
theorem memLp_two_fieldHessian (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    MemLp (fun ω ↦ fieldHessian X t ω i j) 2 P :=
  ((hX.hasGaussianLaw_jetCoords t).eval (.inr (.inr (i, j)))).memLp_two

/-- **Zero mean of gradient coordinates**: `∫ ω, fieldGrad X t ω i ∂P = 0` for every smooth
centered Gaussian field. -/
theorem integral_fieldGrad_eq_zero (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ∫ ω, fieldGrad X t ω i ∂P = 0 := by
  let D_n : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) + 1) *
    (X (t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1) ω - X t ω)
  have hDn_gauss : ∀ n, HasGaussianLaw (D_n n) P := fun n ↦
    (hX.isGaussianProcess.hasGaussianLaw_fun_sub
      (s := t + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1) (t := t)).fun_smul ((n : ℝ) + 1)
  have hDn_zero : ∀ n, ∫ ω, D_n n ω ∂P = 0 := fun n ↦ by
    dsimp only [D_n]
    rw [integral_const_mul, integral_sub
      (hX.hasGaussianLaw_eval _).integrable (hX.hasGaussianLaw_eval t).integrable,
      hX.integral_eq_zero, hX.integral_eq_zero, sub_zero, mul_zero]
  exact HasGaussianLaw.integral_eq_zero_of_tendsto_eLpNorm hDn_gauss
    (hX.tendsto_eLpNorm_firstDiff_fieldGrad t i) hDn_zero

/-- **Zero mean of Hessian entries**: `∫ ω, fieldHessian X t ω i j ∂P = 0` for every smooth
centered Gaussian field. -/
theorem integral_fieldHessian_eq_zero (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    ∫ ω, fieldHessian X t ω i j ∂P = 0 := by
  let h_step : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let H_n : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) + 1) ^ 2 *
    (X (t + h_step n • EuclideanSpace.single i 1 + h_step n • EuclideanSpace.single j 1) ω -
      X (t + h_step n • EuclideanSpace.single i 1) ω -
      X (t + h_step n • EuclideanSpace.single j 1) ω + X t ω)
  have hHn_gauss : ∀ n, HasGaussianLaw (H_n n) P := fun n ↦ by
    classical
    let s12 := t + h_step n • EuclideanSpace.single i 1 + h_step n • EuclideanSpace.single j 1
    let s1 := t + h_step n • EuclideanSpace.single i 1
    let s2 := t + h_step n • EuclideanSpace.single j 1
    let I : Finset (EuclideanSpace ℝ (Fin N)) := {s12, s1, s2, t}
    let L : (I → ℝ) →L[ℝ] ℝ := ((n : ℝ) + 1) ^ 2 •
      (ContinuousLinearMap.proj ⟨s12, by simp [I]⟩ -
        ContinuousLinearMap.proj ⟨s1, by simp [I]⟩ -
        ContinuousLinearMap.proj ⟨s2, by simp [I]⟩ +
        ContinuousLinearMap.proj ⟨t, by simp [I]⟩)
    have heq : H_n n = L ∘ (fun ω ↦ I.restrict (X · ω)) := by
      ext ω
      simp only [H_n, L, Function.comp_apply, smul_apply, add_apply, sub_apply,
        ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul, s12, s1, s2]
    rw [heq]
    exact (hX.isGaussianProcess.hasGaussianLaw I).map L
  have hHn_zero : ∀ n, ∫ ω, H_n n ω ∂P = 0 := fun n ↦ by
    dsimp only [H_n]
    let s12 := t + h_step n • EuclideanSpace.single i 1 + h_step n • EuclideanSpace.single j 1
    let s1 := t + h_step n • EuclideanSpace.single i 1
    let s2 := t + h_step n • EuclideanSpace.single j 1
    have hi1 := (hX.hasGaussianLaw_eval s12).integrable
    have hi2 := (hX.hasGaussianLaw_eval s1).integrable
    have hi3 := (hX.hasGaussianLaw_eval s2).integrable
    have hi4 := (hX.hasGaussianLaw_eval t).integrable
    rw [integral_const_mul]
    have hint_eq : (∫ ω, (X s12 ω - X s1 ω - X s2 ω + X t ω) ∂P) = 0 := by
      have h_add := integral_add ((hi1.sub hi2).sub hi3) hi4
      have h_sub1 := integral_sub (hi1.sub hi2) hi3
      have h_sub2 := integral_sub hi1 hi2
      simp only [Pi.sub_apply] at h_add h_sub1 h_sub2
      rw [h_add, h_sub1, h_sub2, hX.integral_eq_zero, hX.integral_eq_zero, hX.integral_eq_zero,
        hX.integral_eq_zero]
      ring
    change _ * (∫ ω, (X s12 ω - X s1 ω - X s2 ω + X t ω) ∂P) = 0
    rw [hint_eq, mul_zero]
  exact HasGaussianLaw.integral_eq_zero_of_tendsto_eLpNorm hHn_gauss
    (hX.tendsto_eLpNorm_secondDiff_fieldHessian t i j) hHn_zero

end IsSmoothGaussianField

end SmoothGaussianField

end ProbabilityTheory
