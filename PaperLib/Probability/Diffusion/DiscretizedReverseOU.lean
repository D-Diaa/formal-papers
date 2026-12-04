module

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Tweedie
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Discretized Reverse Ornstein–Uhlenbeck Sampler and Tweedie Score Bounds

This module develops the multivariate Ornstein–Uhlenbeck (OU) forward diffusion semigroup on
`EuclideanSpace ℝ ι`, Tweedie's marginal score identity and compact-support score bounds, bridge
lemmas connecting to `OrnsteinUhlenbeckSmoothing` (`ouLaw`, `ouSmoothedPDF`, `ouReverseKernel`,
and $\nabla \log p_t = s_t$), radial sub-Gaussian tail bounds with constant sharpness, and the
discretized reverse-OU (DDPM) step kernel and backward chain law under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.ouForwardMean`, `ProbabilityTheory.ouForwardVar`,
  `ProbabilityTheory.ouForwardCov`, `ProbabilityTheory.ouForwardKernel`,
  `ProbabilityTheory.ouForwardKernel_add`, `ProbabilityTheory.ouMarginal`: multivariate forward OU
  Gaussian kernel, Chapman–Kolmogorov semigroup identity, and marginal law.
* `ProbabilityTheory.ouMarginalDensity`, `ProbabilityTheory.ouMarginalDensity_pos`,
  `ProbabilityTheory.ouTrueScore`, `ProbabilityTheory.measurable_ouTrueScore`,
  `ProbabilityTheory.ouTrueScore_dirac`,
  `ProbabilityTheory.norm_ouTrueScore_le_of_support_closedBall`,
  `ProbabilityTheory.ouKernelPDF_sqrt_ouForwardVar_eq`,
  `ProbabilityTheory.ouMarginalDensity_eq_ouSmoothedPDF`, `ProbabilityTheory.ouMarginal_eq_ouLaw`,
  `ProbabilityTheory.ouMarginal_eq_withDensity`,
  `ProbabilityTheory.hasGradientAt_log_ouMarginalDensity`,
  `ProbabilityTheory.gradient_log_ouMarginalDensity_eq_ouTrueScore`,
  `ProbabilityTheory.ouTrueScore_eq_ouReverseKernel`: marginal Gaussian mixture density, Tweedie
  score, compact-support norm bound, and equivalence with `OrnsteinUhlenbeckSmoothing`.
* `ProbabilityTheory.measureReal_norm_ge_le_two_mul_exp_of_support_closedBall`,
  `ProbabilityTheory.exists_support_closedBall_not_tail_quarter_sq`: compact-support radial
  sub-Gaussianity and boundary point-mass sharpness witness.
* `ProbabilityTheory.ouReverseStepMean`, `ProbabilityTheory.ouReverseStepVar`,
  `ProbabilityTheory.ouReverseStepKernel`, `ProbabilityTheory.ouReverseChainLaw`,
  `ProbabilityTheory.probTvDist_dirac_ouReverseChainLaw_eq_one`: discretized reverse-OU transition
  kernel, backward chain law, and Dirac singularity obstruction without early stopping.
-/

public section

open MeasureTheory Set Filter InformationTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace Gradient

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Multivariate Ornstein–Uhlenbeck Forward Process -/

section ForwardProcess

/-- Conditional mean $e^{-t} x_0$ of the standard multivariate Ornstein–Uhlenbeck forward process
at horizon $t \in \mathbb{R}$ starting from $x_0 \in \mathbb{R}^\iota$. -/
noncomputable def ouForwardMean {ι : Type*} (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  Real.exp (-t) • x₀

theorem ouForwardMean_def {ι : Type*} (t : ℝ) :
    ouForwardMean (ι := ι) t = fun x₀ ↦ Real.exp (-t) • x₀ := by rfl

@[simp, grind =]
theorem ouForwardMean_apply {ι : Type*} (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ouForwardMean t x₀ = Real.exp (-t) • x₀ := by rfl

theorem ouForwardMean_zero {ι : Type*} (x₀ : EuclideanSpace ℝ ι) :
    ouForwardMean 0 x₀ = x₀ := by simp

/-- Additive-horizon composition identity $m_{s+t}(x_0) = m_t(m_s(x_0))$. -/
theorem ouForwardMean_add {ι : Type*} (s t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ouForwardMean (s + t) x₀ = ouForwardMean t (ouForwardMean s x₀) := by
  simp only [ouForwardMean_apply, smul_smul, ← Real.exp_add]; congr 2; ring

private lemma continuous_ouForwardMean {ι : Type*} [Finite ι] (t : ℝ) :
    Continuous (ouForwardMean (ι := ι) t) := by
  have _ := Fintype.ofFinite ι
  rw [ouForwardMean_def]; exact continuous_id.const_smul (Real.exp (-t))

/-- Scalar conditional variance $\max(0, 1 - e^{-2t})$ of each coordinate of the standard
Ornstein–Uhlenbeck forward process at horizon $t \in \mathbb{R}$. -/
noncomputable def ouForwardVar (t : ℝ) : ℝ := max 0 (1 - Real.exp (-2 * t))

theorem ouForwardVar_def : ouForwardVar = fun t ↦ max 0 (1 - Real.exp (-2 * t)) := by rfl

@[grind =]
theorem ouForwardVar_apply (t : ℝ) : ouForwardVar t = max 0 (1 - Real.exp (-2 * t)) := by rfl

@[simp]
theorem ouForwardVar_zero : ouForwardVar 0 = 0 := by simp [ouForwardVar_apply]

/-- For $t \ge 0$, `ouForwardVar t` equals $1 - e^{-2t}$. -/
theorem ouForwardVar_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ouForwardVar t = 1 - Real.exp (-2 * t) := by
  rw [ouForwardVar_apply, max_eq_right]
  linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]

/-- Nonnegativity of `ProbabilityTheory.ouForwardVar` for all $t \in \mathbb{R}$. -/
theorem ouForwardVar_nonneg (t : ℝ) : 0 ≤ ouForwardVar t := le_max_left 0 _

/-- Strict positivity of `ProbabilityTheory.ouForwardVar` for $t > 0$. -/
theorem ouForwardVar_pos {t : ℝ} (ht : 0 < t) : 0 < ouForwardVar t := by
  rw [ouForwardVar_eq_of_nonneg ht.le]
  linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]

private lemma ouForwardVar_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : ouForwardVar t = 0 := by
  rw [ouForwardVar_apply, max_eq_left]; linarith [Real.one_le_exp (by linarith : 0 ≤ -2 * t)]

/-- Isotropic conditional covariance matrix $\mathrm{ouForwardVar}(t)\,I_\iota$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def ouForwardCov (ι : Type*) [DecidableEq ι] (t : ℝ) : Matrix ι ι ℝ :=
  ouForwardVar t • (1 : Matrix ι ι ℝ)

theorem ouForwardCov_def (ι : Type*) [DecidableEq ι] (t : ℝ) :
    ouForwardCov ι t = ouForwardVar t • (1 : Matrix ι ι ℝ) := by rfl

/-- Positive semidefiniteness of `ProbabilityTheory.ouForwardCov` for every $t \in \mathbb{R}$. -/
theorem posSemidef_ouForwardCov (ι : Type*) [Finite ι] [DecidableEq ι] (t : ℝ) :
    (ouForwardCov ι t).PosSemidef := by
  have _ := Fintype.ofFinite ι
  rw [ouForwardCov_def]; exact Matrix.PosSemidef.one.smul (ouForwardVar_nonneg t)

/-- Positive definiteness of `ProbabilityTheory.ouForwardCov` for $t > 0$. -/
theorem posDef_ouForwardCov (ι : Type*) [Finite ι] [DecidableEq ι] {t : ℝ} (ht : 0 < t) :
    (ouForwardCov ι t).PosDef := by
  have _ := Fintype.ofFinite ι
  rw [ouForwardCov_def]; exact Matrix.PosDef.one.smul (ouForwardVar_pos ht)

private lemma measurable_ouForwardStep {ι : Type*} [Finite ι] (t : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ouForwardMean t p.1 + √(ouForwardVar t) • p.2) := by
  have _ := Fintype.ofFinite ι
  exact (((continuous_ouForwardMean t).comp continuous_fst).add
    (continuous_snd.const_smul √(ouForwardVar t))).measurable

/-- Forward transition kernel $\kappa_t(x_0, \cdot) = \mathcal{N}(e^{-t} x_0, v_t I_\iota)$ of the
multivariate Ornstein–Uhlenbeck process on `EuclideanSpace ℝ ι`. -/
noncomputable def ouForwardKernel (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι)
    (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).map
    (fun p ↦ ouForwardMean t p.1 + √(ouForwardVar t) • p.2)

theorem ouForwardKernel_def (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℝ) :
    ouForwardKernel ι t =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι)
        (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).map
        (fun p ↦ ouForwardMean t p.1 + √(ouForwardVar t) • p.2) := by rfl

/-- `ProbabilityTheory.ouForwardKernel` is a Markov kernel for every $t \in \mathbb{R}$. -/
instance instIsMarkovKernelOuForwardKernel (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℝ) :
    IsMarkovKernel (ouForwardKernel ι t) := by
  rw [ouForwardKernel_def]; exact Kernel.IsMarkovKernel.map _ (measurable_ouForwardStep t)

private lemma map_dirac_prod_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (x : α) (ν : Measure β) [SFinite ν] {f : α × β → γ} (hf : Measurable f) :
    ((Measure.dirac x).prod ν).map f = ν.map (fun z ↦ f (x, z)) := by
  rw [Measure.dirac_prod, Measure.map_map hf (measurable_prodMk_left)]; rfl

@[simp, grind =]
theorem ouForwardKernel_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    ouForwardKernel ι t x₀ = multivariateGaussian (ouForwardMean t x₀) (ouForwardCov ι t) := by
  have hm := measurable_ouForwardStep (ι := ι) t
  rw [ouForwardKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, map_dirac_prod_eq _ _ hm]
  change (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map
      (fun z ↦ ouForwardMean t x₀ + √(ouForwardVar t) • z) = _
  rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one]
  simp [ouForwardCov_def, Real.sq_sqrt (ouForwardVar_nonneg t)]

@[simp]
theorem ouForwardKernel_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ouForwardKernel ι 0 = Kernel.id := by
  ext x₀ : 1
  rw [ouForwardKernel_apply, Kernel.id_apply, ouForwardMean_zero, ouForwardCov_def,
    ouForwardVar_zero, zero_smul, TauCeti.Probability.multivariateGaussian_zero_right]

private lemma bind_multivariateGaussian_ouForwardKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (t : ℝ) :
    (multivariateGaussian m₀ S₀).bind (ouForwardKernel ι t) =
      multivariateGaussian (ouForwardMean t m₀) (Real.exp (-2 * t) • S₀ + ouForwardCov ι t) := by
  let T : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun p ↦ ouForwardMean t p.1 + √(ouForwardVar t) • p.2
  have hT : Measurable T := measurable_ouForwardStep t
  change ouForwardKernel ι t ∘ₘ multivariateGaussian m₀ S₀ = _
  rw [ouForwardKernel_def, ← Measure.map_comp _ _ hT, ← Measure.compProd_eq_comp_prod,
    Measure.compProd_const]
  have hconv : ((multivariateGaussian m₀ S₀).prod
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).map T =
      ((multivariateGaussian m₀ S₀).map (fun y ↦ (0 : EuclideanSpace ℝ ι) + Real.exp (-t) • y)) ∗
        ((multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map
          (fun z ↦ (0 : EuclideanSpace ℝ ι) + √(ouForwardVar t) • z)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p; simp [T, ouForwardMean_apply]
  rw [hconv, TauCeti.Probability.map_add_smul_multivariateGaussian m₀ hS₀,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _
      (hS₀.smul (sq_nonneg _)) (Matrix.PosSemidef.one.smul (sq_nonneg _))]
  have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  simp [ouForwardMean_apply, ouForwardCov_def, hexp, Real.sq_sqrt (ouForwardVar_nonneg t)]

/-- Chapman–Kolmogorov semigroup identity $\kappa_{s+t} = \kappa_t \circ \kappa_s$ for
$s, t \ge 0$. -/
theorem ouForwardKernel_add (ι : Type*) [Fintype ι] [DecidableEq ι] {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouForwardKernel ι (s + t) = ouForwardKernel ι t ∘ₖ ouForwardKernel ι s := by
  ext x₀ : 1
  rw [ouForwardKernel_apply, Kernel.comp_apply, ouForwardKernel_apply,
    bind_multivariateGaussian_ouForwardKernel _ (posSemidef_ouForwardCov ι s), ouForwardMean_add]
  congr 1
  rw [ouForwardCov_def, ouForwardCov_def, ouForwardCov_def, smul_smul, ← add_smul,
    ouForwardVar_eq_of_nonneg (add_nonneg hs ht), ouForwardVar_eq_of_nonneg hs,
    ouForwardVar_eq_of_nonneg ht]
  congr 1
  have hexp : Real.exp (-2 * (s + t)) = Real.exp (-2 * t) * Real.exp (-2 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Marginal distribution $q_t = q_0 \kappa_t$ of the Ornstein–Uhlenbeck forward process. -/
noncomputable def ouMarginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  q₀.bind (ouForwardKernel ι t)

theorem ouMarginal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ) :
    ouMarginal q₀ t = q₀.bind (ouForwardKernel ι t) := by rfl

/-- If $q_0$ is a probability measure, then `ouMarginal q₀ t` is a probability measure. -/
instance instIsProbabilityMeasureOuMarginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q₀] (t : ℝ) :
    IsProbabilityMeasure (ouMarginal q₀ t) :=
  ⟨by rw [ouMarginal_def, Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]; simp⟩

@[simp]
theorem ouMarginal_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) :
    ouMarginal q₀ 0 = q₀ := by
  rw [ouMarginal_def, ouForwardKernel_zero]
  exact (Measure.bind_dirac_eq_map q₀ measurable_id).trans Measure.map_id

@[simp]
theorem ouMarginal_dirac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (t : ℝ) :
    ouMarginal (Measure.dirac x₀) t =
      multivariateGaussian (ouForwardMean t x₀) (ouForwardCov ι t) := by
  rw [ouMarginal_def, Measure.dirac_bind (Kernel.measurable _), ouForwardKernel_apply]

end ForwardProcess

/-! ### 2. Marginal Density, Tweedie True Score Formula, and Compact-Support Score Bound -/

section TweedieScore

private lemma det_smul_one (ι : Type*) [Fintype ι] [DecidableEq ι] (v : ℝ) :
    (v • (1 : Matrix ι ι ℝ)).det = v ^ Fintype.card ι := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]

private lemma inv_smul_one_of_pos (ι : Type*) [Fintype ι] [DecidableEq ι] {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix ι ι ℝ))⁻¹ = v⁻¹ • (1 : Matrix ι ι ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hv.ne', one_mul, one_smul]

private lemma toEuclideanLin_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (u : EuclideanSpace ℝ ι) :
    (c • (1 : Matrix ι ι ℝ)).toEuclideanLin u = c • u := by
  ext i; simp

private lemma multivariateGaussianPDFReal_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℝ} (hv : 0 < v) (m x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m (v • (1 : Matrix ι ι ℝ)) x =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(v⁻¹ * ‖x - m‖ ^ 2) / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [det_smul_one, inv_smul_one_of_pos ι hv, toEuclideanLin_smul_one, inner_smul_right,
    real_inner_self_eq_norm_sq]

private lemma multivariateGaussianPDFReal_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℝ} (hv : 0 < v) (m x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m (v • (1 : Matrix ι ι ℝ)) x ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by
  rw [multivariateGaussianPDFReal_smul_one hv]
  have hexp : Real.exp (-(v⁻¹ * ‖x - m‖ ^ 2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
  have hpos : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by positivity
  nlinarith

private lemma continuous_pdf_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℝ}
    (hv : 0 < v) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal p.1 (v • (1 : Matrix ι ι ℝ)) p.2) := by
  have heq : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal p.1 (v • (1 : Matrix ι ι ℝ)) p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) * Real.exp (-(v⁻¹ * ‖p.2 - p.1‖ ^ 2) / 2) := by
    funext p; exact multivariateGaussianPDFReal_smul_one hv p.1 p.2
  rw [heq]; fun_prop

private lemma integrable_ouForwardPDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure q₀] {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    Integrable (fun x₀ ↦
      TauCeti.Probability.multivariateGaussianPDFReal
        (ouForwardMean t x₀) (ouForwardCov ι t) x) q₀ := by
  have hv := ouForwardVar_pos ht
  have hcont : Continuous (fun x₀ : EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal
        (ouForwardMean t x₀) (ouForwardCov ι t) x) := by
    rw [ouForwardCov_def]
    exact (continuous_pdf_smul_one hv).comp ((continuous_ouForwardMean t).prodMk continuous_const)
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (ouForwardVar t ^ Fintype.card ι) ^ (-(1 : ℝ) / 2)) (ae_of_all _ fun x₀ ↦ ?_)
  rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _),
    ouForwardCov_def]
  exact multivariateGaussianPDFReal_smul_one_le hv _ _

/-- Marginal Lebesgue density $p_t(x) = \int \varphi_{e^{-t}x_0, v_t I}(x)\,\mathrm{d}q_0$. -/
noncomputable def ouMarginalDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x₀, TauCeti.Probability.multivariateGaussianPDFReal
    (ouForwardMean t x₀) (ouForwardCov ι t) x ∂q₀

theorem ouMarginalDensity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ) :
    ouMarginalDensity q₀ t = fun x ↦ ∫ x₀,
      TauCeti.Probability.multivariateGaussianPDFReal
        (ouForwardMean t x₀) (ouForwardCov ι t) x ∂q₀ := by rfl

@[simp, grind =]
theorem ouMarginalDensity_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    ouMarginalDensity q₀ t x = ∫ x₀,
      TauCeti.Probability.multivariateGaussianPDFReal
        (ouForwardMean t x₀) (ouForwardCov ι t) x ∂q₀ := by rfl

/-- For any probability measure $q_0$ and $t > 0$, `ouMarginalDensity q₀ t x` is strictly
positive. -/
theorem ouMarginalDensity_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure q₀] {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    0 < ouMarginalDensity q₀ t x := by
  rw [ouMarginalDensity_apply]
  have hpos : ∀ x₀, 0 < TauCeti.Probability.multivariateGaussianPDFReal
      (ouForwardMean t x₀) (ouForwardCov ι t) x := fun _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos (posDef_ouForwardCov ι ht).det_pos _ x
  rw [integral_pos_iff_support_of_nonneg (fun x₀ ↦ (hpos x₀).le)
    (integrable_ouForwardPDF q₀ ht x)]
  have hsupp : Function.support (fun x₀ ↦ TauCeti.Probability.multivariateGaussianPDFReal
      (ouForwardMean t x₀) (ouForwardCov ι t) x) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x₀ ↦ (hpos x₀).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Tweedie marginal score $s_t(x) = \nabla_x \log p_t(x)$ of the forward OU marginal law. -/
noncomputable def ouTrueScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (ouForwardVar t * ouMarginalDensity q₀ t x)⁻¹ •
    ∫ x₀, TauCeti.Probability.multivariateGaussianPDFReal
      (ouForwardMean t x₀) (ouForwardCov ι t) x • (ouForwardMean t x₀ - x) ∂q₀

theorem ouTrueScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ) :
    ouTrueScore q₀ t = fun x ↦ (ouForwardVar t * ouMarginalDensity q₀ t x)⁻¹ •
      ∫ x₀, TauCeti.Probability.multivariateGaussianPDFReal
        (ouForwardMean t x₀) (ouForwardCov ι t) x • (ouForwardMean t x₀ - x) ∂q₀ := by rfl

@[simp, grind =]
theorem ouTrueScore_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    ouTrueScore q₀ t x = (ouForwardVar t * ouMarginalDensity q₀ t x)⁻¹ •
      ∫ x₀, TauCeti.Probability.multivariateGaussianPDFReal
        (ouForwardMean t x₀) (ouForwardCov ι t) x • (ouForwardMean t x₀ - x) ∂q₀ := by rfl

/-- Borel measurability of `ProbabilityTheory.ouTrueScore` for any finite measure $q_0$. -/
theorem measurable_ouTrueScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure q₀] (t : ℝ) :
    Measurable (ouTrueScore q₀ t) := by
  by_cases ht : 0 < t
  · have hjoint : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        TauCeti.Probability.multivariateGaussianPDFReal
          (ouForwardMean t p.2) (ouForwardCov ι t) p.1) := by
      rw [ouForwardCov_def]
      exact (continuous_pdf_smul_one (ouForwardVar_pos ht)).comp
        (((continuous_ouForwardMean t).comp continuous_snd).prodMk continuous_fst)
    have hdens : Measurable (ouMarginalDensity q₀ t) := by
      rw [ouMarginalDensity_def]; exact hjoint.stronglyMeasurable.integral_prod_right.measurable
    have hnum_cont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        TauCeti.Probability.multivariateGaussianPDFReal
          (ouForwardMean t p.2) (ouForwardCov ι t) p.1 • (ouForwardMean t p.2 - p.1)) :=
      hjoint.smul (((continuous_ouForwardMean t).comp continuous_snd).sub continuous_fst)
    rw [ouTrueScore_def]
    exact ((measurable_const.mul hdens).inv).smul
      hnum_cont.stronglyMeasurable.integral_prod_right.measurable
  · have hzero : ouTrueScore q₀ t = fun _ ↦ 0 := by
      funext x
      rw [ouTrueScore_apply, ouForwardVar_eq_zero_of_nonpos (not_lt.mp ht), zero_mul, inv_zero,
        zero_smul]
    rw [hzero]; exact measurable_const

/-- Closed-form Tweedie score of a Dirac point mass $q_0 = \delta_{x_0}$ for $t > 0$. -/
theorem ouTrueScore_dirac {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ} (ht : 0 < t)
    (x₀ x : EuclideanSpace ℝ ι) :
    ouTrueScore (Measure.dirac x₀) t x =
      (1 - Real.exp (-2 * t))⁻¹ • (Real.exp (-t) • x₀ - x) := by
  have hpdf : TauCeti.Probability.multivariateGaussianPDFReal
      (ouForwardMean t x₀) (ouForwardCov ι t) x ≠ 0 :=
    (TauCeti.Probability.multivariateGaussianPDFReal_pos
      (posDef_ouForwardCov ι ht).det_pos _ x).ne'
  rw [ouTrueScore_apply, ouMarginalDensity_apply, integral_dirac, integral_dirac,
    ouForwardVar_eq_of_nonneg ht.le, mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ hpdf, mul_one,
    ouForwardMean_apply]

/-- Compact-support Tweedie score bound: if $q_0$ is a probability measure supported on
$\overline{B}(0, R)$ and $0 < t_0 \le t$, then $\|s_t(x)\| \le 2R / (1 - e^{-2 t_0})$ on
$\overline{B}(0, R)$. -/
theorem norm_ouTrueScore_le_of_support_closedBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure q₀] {R t₀ t : ℝ}
    (hR : 0 ≤ R) (hsupp : q₀ (Metric.closedBall 0 R)ᶜ = 0) (ht₀ : 0 < t₀) (htt : t₀ ≤ t)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Metric.closedBall 0 R) :
    ‖ouTrueScore q₀ t x‖ ≤ 2 * R / (1 - Real.exp (-2 * t₀)) := by
  have ht : 0 < t := ht₀.trans_le htt
  have hv₀ : 0 < 1 - Real.exp (-2 * t₀) := by
    simpa [ouForwardVar_eq_of_nonneg ht₀.le] using ouForwardVar_pos ht₀
  have hv_ge : 1 - Real.exp (-2 * t₀) ≤ ouForwardVar t := by
    rw [ouForwardVar_eq_of_nonneg ht.le]
    linarith [Real.exp_le_exp.mpr (by linarith : -2 * t ≤ -2 * t₀)]
  have hv_pos : 0 < ouForwardVar t := hv₀.trans_le hv_ge
  have hdens_pos : 0 < ouMarginalDensity q₀ t x := ouMarginalDensity_pos ht x
  have hx_norm : ‖x‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hx
  have hae_ball : ∀ᵐ x₀ ∂q₀, x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := by
    rw [ae_iff]; exact hsupp
  have hae_bound : ∀ᵐ x₀ ∂q₀,
      ‖TauCeti.Probability.multivariateGaussianPDFReal
          (ouForwardMean t x₀) (ouForwardCov ι t) x • (ouForwardMean t x₀ - x)‖ ≤
        (2 * R) * TauCeti.Probability.multivariateGaussianPDFReal
          (ouForwardMean t x₀) (ouForwardCov ι t) x := by
    filter_upwards [hae_ball] with x₀ hx₀
    have hx₀_norm : ‖x₀‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hx₀
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmean_le : ‖ouForwardMean t x₀‖ ≤ R := by
      rw [ouForwardMean_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      nlinarith [norm_nonneg x₀]
    have hdiff_le : ‖ouForwardMean t x₀ - x‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg
      (ouForwardMean t x₀) (ouForwardCov ι t) x
    rw [norm_smul, Real.norm_of_nonneg hpdf_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right hdiff_le hpdf_nn
  have hint_bound :
      ‖∫ x₀, TauCeti.Probability.multivariateGaussianPDFReal
          (ouForwardMean t x₀) (ouForwardCov ι t) x • (ouForwardMean t x₀ - x) ∂q₀‖ ≤
        (2 * R) * ouMarginalDensity q₀ t x := by
    refine (norm_integral_le_of_norm_le ((integrable_ouForwardPDF q₀ ht x).const_mul (2 * R))
      hae_bound).trans_eq ?_
    rw [integral_const_mul, ouMarginalDensity_apply]
  rw [ouTrueScore_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (ouForwardVar t * ouMarginalDensity q₀ t x)⁻¹ *
        ‖∫ x₀, TauCeti.Probability.multivariateGaussianPDFReal
            (ouForwardMean t x₀) (ouForwardCov ι t) x • (ouForwardMean t x₀ - x) ∂q₀‖
      ≤ (ouForwardVar t * ouMarginalDensity q₀ t x)⁻¹ * ((2 * R) * ouMarginalDensity q₀ t x) :=
        mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = 2 * R / ouForwardVar t := by field_simp [hv_pos.ne', hdens_pos.ne']
    _ ≤ 2 * R / (1 - Real.exp (-2 * t₀)) := div_le_div_of_nonneg_left (by positivity) hv₀ hv_ge

/-- For $t > 0$, `ouKernelPDF (√(ouForwardVar t)) x x₀` from `OrnsteinUhlenbeckSmoothing` agrees
with the isotropic Gaussian transition density of `ouForwardKernel ι t x₀` at `x`. -/
theorem ouKernelPDF_sqrt_ouForwardVar_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 < t) (x x₀ : EuclideanSpace ℝ ι) :
    ouKernelPDF (√(ouForwardVar t)) x x₀ =
      TauCeti.Probability.multivariateGaussianPDFReal
        (ouForwardMean t x₀) (ouForwardCov ι t) x := by
  set v := ouForwardVar t
  have hv : 0 < v := ouForwardVar_pos ht
  set σ := √v
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv.le
  have hv_eq : v = 1 - Real.exp (-2 * t) := ouForwardVar_eq_of_nonneg ht.le
  have h1s : 1 - σ ^ 2 = Real.exp (-2 * t) := by rw [hσ_sq, hv_eq]; ring
  have hsqrt1s : √(1 - σ ^ 2) = Real.exp (-t) := by
    rw [h1s, show -2 * t = (-t) + (-t) by ring, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_nonneg _)]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = (Fintype.card ι : ℝ) := by
    simp [finrank_euclideanSpace]
  rw [ouKernelPDF_of_pos hσ x x₀, hdim, hsqrt1s, hσ_sq, ouForwardCov_def,
    multivariateGaussianPDFReal_smul_one hv (ouForwardMean t x₀) x]
  have hrpow : (2 * Real.pi * v) ^ (-(Fintype.card ι : ℝ) / 2) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hv.le, ← Real.rpow_natCast v (Fintype.card ι),
      ← Real.rpow_mul hv.le]
    congr 2; ring
  have hexp : -‖x - Real.exp (-t) • x₀‖ ^ 2 / (2 * v) =
      -(v⁻¹ * ‖x - ouForwardMean t x₀‖ ^ 2) / 2 := by
    rw [ouForwardMean_apply]; field_simp [hv.ne']
  rw [hrpow, hexp]

/-- For $t > 0$, `ouMarginalDensity q₀ t` equals `ouSmoothedPDF q₀ (√(ouForwardVar t))`. -/
theorem ouMarginalDensity_eq_ouSmoothedPDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    ouMarginalDensity q₀ t x = ouSmoothedPDF q₀ (√(ouForwardVar t)) x := by
  rw [ouMarginalDensity_apply, ouSmoothedPDF_def]
  exact integral_congr_ae (ae_of_all _ fun x₀ ↦ (ouKernelPDF_sqrt_ouForwardVar_eq ht x x₀).symm)

/-- For $t \ge 0$ and any probability measure $q_0$, `ouMarginal q₀ t` equals
`ouLaw q₀ (√(ouForwardVar t))` from `OrnsteinUhlenbeckSmoothing`. -/
theorem ouMarginal_eq_ouLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q₀] {t : ℝ} (ht : 0 ≤ t) :
    ouMarginal q₀ t = ouLaw q₀ (√(ouForwardVar t)) := by
  set v := ouForwardVar t
  set σ := √v
  have hv_eq : v = 1 - Real.exp (-2 * t) := ouForwardVar_eq_of_nonneg ht
  have hv_nn : 0 ≤ v := ouForwardVar_nonneg t
  have h1s : 1 - σ ^ 2 = Real.exp (-2 * t) := by rw [Real.sq_sqrt hv_nn, hv_eq]; ring
  have hsqrt1s : √(1 - σ ^ 2) = Real.exp (-t) := by
    rw [h1s, show -2 * t = (-t) + (-t) by ring, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_nonneg _)]
  let T : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun p ↦ ouForwardMean t p.1 + √(ouForwardVar t) • p.2
  have hT_meas : Measurable T := measurable_ouForwardStep t
  have hT_eq : T = ouPerturb σ := by
    funext p; simp [T, ouPerturb_def, hsqrt1s, ouForwardMean_apply, σ, v]
  rw [ouMarginal_def, ouLaw_def, ← hT_eq]
  change ouForwardKernel ι t ∘ₘ q₀ = _
  rw [ouForwardKernel_def, ← Measure.map_comp _ _ hT_meas, ← Measure.compProd_eq_comp_prod,
    Measure.compProd_const, multivariateGaussian_zero_one]

/-- For $t > 0$ and any probability measure $q_0$, `ouMarginal q₀ t` has Lebesgue density
`ouMarginalDensity q₀ t`. -/
theorem ouMarginal_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q₀] {t : ℝ} (ht : 0 < t) :
    ouMarginal q₀ t =
      volume.withDensity fun x ↦ ENNReal.ofReal (ouMarginalDensity q₀ t x) := by
  rw [ouMarginal_eq_ouLaw q₀ ht.le,
    ouLaw_eq_withDensity q₀ (Real.sqrt_pos.mpr (ouForwardVar_pos ht))]
  exact withDensity_congr_ae
    (ae_of_all _ fun x ↦ by dsimp only; rw [ouMarginalDensity_eq_ouSmoothedPDF q₀ ht x])

/-- Fréchet differentiability and gradient of $y \mapsto \log p_t(y)$ equaling
`ouTrueScore q₀ t x` for any probability measure $q_0$ and $t > 0$. -/
theorem hasGradientAt_log_ouMarginalDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q₀] {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (ouMarginalDensity q₀ t y)) (ouTrueScore q₀ t x) x := by
  set v := ouForwardVar t
  have hv : 0 < v := ouForwardVar_pos ht
  set σ := √v
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv.le
  have hv_eq : v = 1 - Real.exp (-2 * t) := ouForwardVar_eq_of_nonneg ht.le
  have h1s : 1 - σ ^ 2 = Real.exp (-2 * t) := by rw [hσ_sq, hv_eq]; ring
  have hsqrt1s : √(1 - σ ^ 2) = Real.exp (-t) := by
    rw [h1s, show -2 * t = (-t) + (-t) by ring, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_nonneg _)]
  have hg := hasGradientAt_log_ouSmoothedPDF q₀ hσ x
  have hfun : (fun y ↦ Real.log (ouSmoothedPDF q₀ σ y)) =
      fun y ↦ Real.log (ouMarginalDensity q₀ t y) := by
    funext y; rw [ouMarginalDensity_eq_ouSmoothedPDF q₀ ht y]
  have hpt : (fun x₀ ↦ ouKernelPDF σ x x₀ • (-(σ ^ 2)⁻¹ • (x - √(1 - σ ^ 2) • x₀))) =
      fun x₀ ↦ v⁻¹ • (TauCeti.Probability.multivariateGaussianPDFReal
        (ouForwardMean t x₀) (ouForwardCov ι t) x • (ouForwardMean t x₀ - x)) := by
    funext x₀
    rw [ouKernelPDF_sqrt_ouForwardVar_eq ht x x₀, hsqrt1s, hσ_sq, ← ouForwardMean_apply t x₀]
    rw [neg_smul, smul_neg, smul_comm, ← smul_neg, ← smul_neg, neg_sub]
  have hvec :
      (ouSmoothedPDF q₀ σ x)⁻¹ •
        ∫ x₀, ouKernelPDF σ x x₀ • (-(σ ^ 2)⁻¹ • (x - √(1 - σ ^ 2) • x₀)) ∂q₀ =
      ouTrueScore q₀ t x := by
    rw [hpt, integral_smul, smul_smul, mul_comm (ouSmoothedPDF q₀ σ x)⁻¹, ← mul_inv]
    dsimp only [σ, v]
    rw [← ouMarginalDensity_eq_ouSmoothedPDF q₀ ht x, ouTrueScore_apply]
  rw [hfun, hvec] at hg
  exact hg

/-- Exact score-gradient identity $\nabla_x \log p_t(x) = s_t(x)$ for any probability measure
$q_0$ and $t > 0$. -/
theorem gradient_log_ouMarginalDensity_eq_ouTrueScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q₀] {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    ∇ (fun y ↦ Real.log (ouMarginalDensity q₀ t y)) x = ouTrueScore q₀ t x :=
  (hasGradientAt_log_ouMarginalDensity q₀ ht x).gradient

/-- Equivalence between `ouTrueScore q₀ t x` and the `OrnsteinUhlenbeckSmoothing` reverse-kernel
posterior expectation formula using `ouReverseKernel q₀ (√(ouForwardVar t)) x`. -/
theorem ouTrueScore_eq_ouReverseKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q₀] {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    ouTrueScore q₀ t x =
      -(ouForwardVar t)⁻¹ • x +
        (Real.exp (-t) / ouForwardVar t) •
          ∫ x₀, x₀ ∂(ouReverseKernel q₀ (√(ouForwardVar t)) x) := by
  set v := ouForwardVar t
  have hv : 0 < v := ouForwardVar_pos ht
  set σ := √v
  have hσ₀ : 0 < σ := Real.sqrt_pos.mpr hv
  have hv_eq : v = 1 - Real.exp (-2 * t) := ouForwardVar_eq_of_nonneg ht.le
  have hv_le : v ≤ 1 := by rw [hv_eq]; linarith [Real.exp_pos (-2 * t)]
  have hσ₁ : σ ≤ 1 := Real.sqrt_le_one.mpr hv_le
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv.le
  have h1s : 1 - σ ^ 2 = Real.exp (-2 * t) := by rw [hσ_sq, hv_eq]; ring
  have hsqrt1s : √(1 - σ ^ 2) = Real.exp (-t) := by
    rw [h1s, show -2 * t = (-t) + (-t) by ring, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_nonneg _)]
  have hgrad := gradient_log_ouSmoothedPDF_eq_ouReverseKernel q₀ hσ₀ hσ₁ x
  have hfun : (fun y ↦ Real.log (ouSmoothedPDF q₀ σ y)) =
      fun y ↦ Real.log (ouMarginalDensity q₀ t y) := by
    funext y; rw [ouMarginalDensity_eq_ouSmoothedPDF q₀ ht y]
  rw [hfun, gradient_log_ouMarginalDensity_eq_ouTrueScore q₀ ht x, hsqrt1s, hσ_sq] at hgrad
  exact hgrad

end TweedieScore

/-! ### 3. Compact-Support Radial Sub-Gaussianity and Sharpness Witness -/

section RadialSubGaussian

/-- Every probability measure $q_0$ on `EuclideanSpace ℝ ι` supported on $\overline{B}(0, R)$
($R > 0$) satisfies $q_0(\{\|x\| \ge r\}) \le 2 \exp(-(\log 2) r^2 / R^2)$ for all $r \ge 0$. -/
theorem measureReal_norm_ge_le_two_mul_exp_of_support_closedBall {ι : Type*} [Fintype ι]
    {q₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure q₀] {R : ℝ} (hR : 0 < R)
    (hsupp : q₀ (Metric.closedBall 0 R)ᶜ = 0) {r : ℝ} (hr : 0 ≤ r) :
    q₀.real {x | r ≤ ‖x‖} ≤ 2 * Real.exp (-Real.log 2 * r ^ 2 / R ^ 2) := by
  by_cases hrR : r ≤ R
  · have hdiv : r ^ 2 / R ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hR)).mpr (sq_le_sq' (by linarith) hrR)
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have harg : -Real.log 2 ≤ -Real.log 2 * r ^ 2 / R ^ 2 := by
      rw [neg_mul, neg_div, neg_le_neg_iff, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hdiv hlog).trans_eq (mul_one _)
    have hexp : (2 : ℝ)⁻¹ ≤ Real.exp (-Real.log 2 * r ^ 2 / R ^ 2) := by
      calc (2 : ℝ)⁻¹ = (Real.exp (Real.log 2))⁻¹ := by rw [Real.exp_log (by norm_num)]
        _ = Real.exp (-Real.log 2) := (Real.exp_neg _).symm
        _ ≤ Real.exp (-Real.log 2 * r ^ 2 / R ^ 2) := Real.exp_le_exp.mpr harg
    have hprob : q₀.real {x | r ≤ ‖x‖} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    linarith
  · push Not at hrR
    have hsub : {x : EuclideanSpace ℝ ι | r ≤ ‖x‖} ⊆ (Metric.closedBall 0 R)ᶜ := fun x hx hb ↦ by
      have hxb : ‖x‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hb
      have hrx : r ≤ ‖x‖ := hx
      linarith
    have hzero : q₀ {x | r ≤ ‖x‖} = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hsupp)
    rw [measureReal_def, hzero, ENNReal.toReal_zero]; positivity

/-- Boundary point-mass witness refuting the variance-proxy $(R/2)^2$ radial tail bound at
$r = R$. -/
theorem exists_support_closedBall_not_tail_quarter_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    {R : ℝ} (hR : 0 < R) :
    ∃ q₀ : Measure (EuclideanSpace ℝ ι), IsProbabilityMeasure q₀ ∧
      q₀ (Metric.closedBall 0 R)ᶜ = 0 ∧
      2 * Real.exp (-R ^ 2 / (R / 2) ^ 2) < q₀.real {x | R ≤ ‖x‖} := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let v : EuclideanSpace ℝ ι := R • EuclideanSpace.single i₀ (1 : ℝ)
  have he_norm : ‖(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ ι)‖ = 1 := by simp
  have hv_norm : ‖v‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, he_norm, mul_one]
  refine ⟨Measure.dirac v, inferInstance, ?_, ?_⟩
  · rw [Measure.dirac_apply' v measurableSet_closedBall.compl]
    have hv_mem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := by
      simp [Metric.mem_closedBall, dist_zero_right, hv_norm]
    simp [hv_mem]
  · have hmeas : MeasurableSet {x : EuclideanSpace ℝ ι | R ≤ ‖x‖} :=
      measurableSet_le measurable_const continuous_norm.measurable
    rw [measureReal_def, Measure.dirac_apply' v hmeas]
    have hv_in : v ∈ {x : EuclideanSpace ℝ ι | R ≤ ‖x‖} := by simp [hv_norm]
    simp only [Set.indicator_of_mem hv_in, Pi.one_apply, ENNReal.toReal_one]
    have hquot : -R ^ 2 / (R / 2) ^ 2 = -4 := by have := hR.ne'; field_simp; ring
    rw [hquot, Real.exp_neg]
    have hexp4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hinv : (Real.exp 4)⁻¹ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) hexp4
    linarith

end RadialSubGaussian

/-! ### 4. Discretized Reverse-OU Sampler, Early-Stopping Regularity, and Preprint Interface -/

section DiscretizedReverseOU

/-- Exponential-integrator reverse step mean $e^\Delta x + 2(e^\Delta - 1)\,\hat{s}(x)$. -/
noncomputable def ouReverseStepMean {ι : Type*} (Δ : ℝ)
    (sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  Real.exp Δ • x + (2 * (Real.exp Δ - 1)) • sHat x

theorem ouReverseStepMean_def {ι : Type*} (Δ : ℝ)
    (sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    ouReverseStepMean Δ sHat =
      fun x ↦ Real.exp Δ • x + (2 * (Real.exp Δ - 1)) • sHat x := by rfl

@[simp, grind =]
theorem ouReverseStepMean_apply {ι : Type*} (Δ : ℝ)
    (sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ouReverseStepMean Δ sHat x =
      Real.exp Δ • x + (2 * (Real.exp Δ - 1)) • sHat x := by rfl

private lemma measurable_ouReverseStepMean {ι : Type*} [Finite ι] (Δ : ℝ)
    {sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hs : Measurable sHat) :
    Measurable (ouReverseStepMean Δ sHat) := by
  have _ := Fintype.ofFinite ι
  rw [ouReverseStepMean_def]
  exact (measurable_id.const_smul (Real.exp Δ)).add (hs.const_smul (2 * (Real.exp Δ - 1)))

/-- Scalar reverse step variance $\max(0, e^{2\Delta} - 1)$. -/
noncomputable def ouReverseStepVar (Δ : ℝ) : ℝ := max 0 (Real.exp (2 * Δ) - 1)

theorem ouReverseStepVar_def : ouReverseStepVar = fun Δ ↦ max 0 (Real.exp (2 * Δ) - 1) := by rfl

@[grind =]
theorem ouReverseStepVar_apply (Δ : ℝ) :
    ouReverseStepVar Δ = max 0 (Real.exp (2 * Δ) - 1) := by rfl

@[simp]
theorem ouReverseStepVar_zero : ouReverseStepVar 0 = 0 := by simp [ouReverseStepVar_apply]

/-- For $\Delta \ge 0$, `ouReverseStepVar Δ` equals $e^{2\Delta} - 1$. -/
theorem ouReverseStepVar_eq_of_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ouReverseStepVar Δ = Real.exp (2 * Δ) - 1 := by
  rw [ouReverseStepVar_apply, max_eq_right]
  linarith [Real.one_le_exp (by linarith : 0 ≤ 2 * Δ)]

/-- Nonnegativity of `ProbabilityTheory.ouReverseStepVar`. -/
theorem ouReverseStepVar_nonneg (Δ : ℝ) : 0 ≤ ouReverseStepVar Δ := le_max_left 0 _

/-- Strict positivity of `ProbabilityTheory.ouReverseStepVar` for $\Delta > 0$. -/
theorem ouReverseStepVar_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < ouReverseStepVar Δ := by
  rw [ouReverseStepVar_eq_of_nonneg hΔ.le]
  linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * Δ)]

private lemma measurable_ouReverseStep {ι : Type*} [Finite ι] (Δ : ℝ)
    {sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hs : Measurable sHat) :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ouReverseStepMean Δ sHat p.1 + √(ouReverseStepVar Δ) • p.2) := by
  have _ := Fintype.ofFinite ι
  exact ((measurable_ouReverseStepMean Δ hs).comp measurable_fst).add
    (measurable_snd.const_smul √(ouReverseStepVar Δ))

/-- Single-step Markov transition kernel of the discretized reverse Ornstein–Uhlenbeck sampler,
falling back to the standard Gaussian kernel when $\hat{s}$ is not Borel measurable. -/
noncomputable def ouReverseStepKernel (ι : Type*) [Fintype ι] [DecidableEq ι] (Δ : ℝ)
    (sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) := by
  classical
  exact if Measurable sHat then
    (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι)
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).map
      (fun p ↦ ouReverseStepMean Δ sHat p.1 + √(ouReverseStepVar Δ) • p.2)
  else
    Kernel.const (EuclideanSpace ℝ ι) (multivariateGaussian 0 (1 : Matrix ι ι ℝ))

/-- `ProbabilityTheory.ouReverseStepKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelOuReverseStepKernel (ι : Type*) [Fintype ι] [DecidableEq ι] (Δ : ℝ)
    (sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsMarkovKernel (ouReverseStepKernel ι Δ sHat) := by
  classical
  dsimp [ouReverseStepKernel]
  split_ifs with hs
  · exact Kernel.IsMarkovKernel.map _ (measurable_ouReverseStep Δ hs)
  · infer_instance

/-- Pointwise evaluation of `ProbabilityTheory.ouReverseStepKernel` for measurable $\hat{s}$. -/
theorem ouReverseStepKernel_apply_of_measurable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) {sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hs : Measurable sHat)
    (x : EuclideanSpace ℝ ι) :
    ouReverseStepKernel ι Δ sHat x =
      multivariateGaussian (ouReverseStepMean Δ sHat x)
        (ouReverseStepVar Δ • (1 : Matrix ι ι ℝ)) := by
  classical
  have hm := measurable_ouReverseStep Δ hs
  have hker : ouReverseStepKernel ι Δ sHat =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι)
        (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).map
        (fun p ↦ ouReverseStepMean Δ sHat p.1 + √(ouReverseStepVar Δ) • p.2) := by
    dsimp [ouReverseStepKernel]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
  rw [hker, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    map_dirac_prod_eq _ _ hm]
  change (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map
      (fun z ↦ ouReverseStepMean Δ sHat x + √(ouReverseStepVar Δ) • z) = _
  rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one]
  simp [Real.sq_sqrt (ouReverseStepVar_nonneg Δ)]

/-- Fallback evaluation of `ProbabilityTheory.ouReverseStepKernel` when $\hat{s}$ is not
measurable. -/
theorem ouReverseStepKernel_apply_of_not_measurable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) {sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hs : ¬ Measurable sHat)
    (x : EuclideanSpace ℝ ι) :
    ouReverseStepKernel ι Δ sHat x = stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  have hker : ouReverseStepKernel ι Δ sHat =
      Kernel.const (EuclideanSpace ℝ ι) (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
    dsimp [ouReverseStepKernel]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs
  rw [hker, Kernel.const_apply, multivariateGaussian_zero_one]

/-- Terminal law of the $K$-step discretized reverse Ornstein–Uhlenbeck chain initialized from
`stdGaussian (EuclideanSpace ℝ ι)` at $t_K$ and stepped backward through $k = K - 1, \dots, 0$. -/
noncomputable def ouReverseChainLaw {ι : Type*} [Fintype ι] [DecidableEq ι] :
    {K : ℕ} → (Fin (K + 1) → ℝ) → (Fin K → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) →
      Measure (EuclideanSpace ℝ ι)
  | 0, _, _ => stdGaussian (EuclideanSpace ℝ ι)
  | _ + 1, t, sHat =>
      (ouReverseChainLaw (fun j ↦ t j.succ) (fun j ↦ sHat j.succ)).bind
        (ouReverseStepKernel ι (t (Fin.succ 0) - t (Fin.castSucc 0)) (sHat 0))

@[simp, grind =]
theorem ouReverseChainLaw_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : Fin 1 → ℝ) (sHat : Fin 0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    ouReverseChainLaw t sHat = stdGaussian (EuclideanSpace ℝ ι) := by rfl

@[simp, grind =]
theorem ouReverseChainLaw_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (t : Fin (K + 2) → ℝ) (sHat : Fin (K + 1) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    ouReverseChainLaw t sHat =
      (ouReverseChainLaw (fun j ↦ t j.succ) (fun j ↦ sHat j.succ)).bind
        (ouReverseStepKernel ι (t (Fin.succ 0) - t (Fin.castSucc 0)) (sHat 0)) := by rfl

/-- `ProbabilityTheory.ouReverseChainLaw` is unconditionally a Borel probability measure. -/
instance instIsProbabilityMeasureOuReverseChainLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (t : Fin (K + 1) → ℝ) (sHat : Fin K → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (ouReverseChainLaw t sHat) := by
  induction K with
  | zero => rw [ouReverseChainLaw_zero]; infer_instance
  | succ K ih =>
    have _ := ih (fun j ↦ t j.succ) (fun j ↦ sHat j.succ)
    exact ⟨by rw [ouReverseChainLaw_succ,
      Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]; simp⟩

/-- Dirac singularity obstruction without early stopping: for any $d > 0$, $K > 0$, strictly
increasing grid $t$, score sequence $\hat{s}$, and $x_0 \in \mathbb{R}^d$,
$d_{\mathrm{TV}}(\delta_{x_0}, \hat{p}) = 1$. -/
theorem probTvDist_dirac_ouReverseChainLaw_eq_one {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {t : Fin (K + 1) → ℝ} (ht : StrictMono t)
    (sHat : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    probTvDist (Measure.dirac x₀) (ouReverseChainLaw t sHat) = 1 := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [probTvDist_dirac_left]
  have hΔ : 0 < t (Fin.succ 0) - t (Fin.castSucc 0) :=
    sub_pos.mpr (ht (Fin.castSucc_lt_succ (i := 0)))
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) {x₀} = 0 := measure_singleton x₀
  have hstep_zero : ∀ y : EuclideanSpace ℝ (Fin d),
      ouReverseStepKernel (Fin d) (t (Fin.succ 0) - t (Fin.castSucc 0)) (sHat 0) y {x₀} = 0 := by
    intro y
    by_cases hs : Measurable (sHat 0)
    · rw [ouReverseStepKernel_apply_of_measurable _ hs,
        TauCeti.Probability.multivariateGaussian_eq_withDensity
          (Matrix.PosDef.one.smul (ouReverseStepVar_pos hΔ))]
      exact withDensity_absolutelyContinuous _ _ hvol
    · rw [ouReverseStepKernel_apply_of_not_measurable _ hs, ← multivariateGaussian_zero_one,
        TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one]
      exact withDensity_absolutelyContinuous _ _ hvol
  have hchain_zero : ouReverseChainLaw t sHat {x₀} = 0 := by
    rw [ouReverseChainLaw_succ,
      Measure.bind_apply (measurableSet_singleton x₀) (Kernel.aemeasurable _)]
    simp_rw [hstep_zero]; simp
  rw [measureReal_def, hchain_zero, ENNReal.toReal_zero, sub_zero]

end DiscretizedReverseOU

end ProbabilityTheory
