module

public import PaperLib.Probability.Concentration.AntiConcentration.PaleyZygmund
public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lazy Symmetrized Distributions and Zeroed-Out Symmetric Block Matrices

Paper-independent probability and matrix infrastructure for symmetrized differences,
lazy and truncated lazy symmetrized laws, active-interval probability lower bounds for
unit-variance sub-Gaussian distributions, characteristic-function nonnegativity, and
zeroed-out symmetric block matrices, proved under standard Lean axioms.

1. **Symmetrized differences** (`ProbabilityTheory.symmDiffMeasure`): the distribution of
   $\zeta - \zeta'$ for independent copies $\zeta, \zeta' \sim \mu$, its negation symmetry,
   and the characteristic-function identity
   $\int e^{itx}\,d\tilde{\mu}(x) = \left|\int e^{itx}\,d\mu(x)\right|^2 \ge 0$.
2. **Active-interval probability** (`ProbabilityTheory.symmIntervalProb`): the probability
   $\mathbb{P}(1 < |\tilde{\zeta}| < 16 B^2)$, together with the Paley–Zygmund lower bound
   $(128 B^4)^{-1}$ for unit-variance sub-Gaussian laws $\mu \in \Gamma_B$.
3. **Lazy and truncated lazy symmetrization** (`ProbabilityTheory.lazySymmMeasure`,
   `ProbabilityTheory.truncLazySymmMeasure`): product-pushforward laws of $\tilde{\zeta} Z_\nu$
   and $\mathbf{1}\{1 < |\tilde{\zeta}| < 16 B^2\}\,\tilde{\zeta} Z_\nu$ with
   $Z_\nu \sim \mathrm{Ber}(\nu)$, convex-combination decomposition, symmetry, cosine
   expectation lower bound $1 - \nu$, and nonzero-mass identity.
4. **Zeroed-out symmetric block matrices** (`Matrix.zeroedOutBlockMatrix`): the symmetric
   dilation $\mathrm{fromBlocks}(0, H^\top, H, 0)$ of a rectangular real matrix $H$, its
   entry API, symmetry, block matrix-vector product formula, and a nontrivial witness.

## Main declarations

* `ProbabilityTheory.symmDiffMeasure`, `ProbabilityTheory.symmDiffMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureSymmDiffMeasure`,
  `ProbabilityTheory.symmDiffMeasure_map_neg`,
  `ProbabilityTheory.integral_symmDiffMeasure_cexp_eq_normSq`,
  `ProbabilityTheory.integral_symmDiffMeasure_cos_eq_normSq`,
  `ProbabilityTheory.integral_symmDiffMeasure_cos_nonneg`.
* `ProbabilityTheory.symmIntervalProb`, `ProbabilityTheory.symmIntervalProb_def`,
  `ProbabilityTheory.symmIntervalProb_nonneg`, `ProbabilityTheory.symmIntervalProb_le_one`,
  `ProbabilityTheory.one_div_128_pow_four_le_symmIntervalProb`,
  `ProbabilityTheory.symmIntervalProb_rademacherMeasure_eq_half`,
  `ProbabilityTheory.one_div_128_le_symmIntervalProb_rademacherMeasure`,
  `ProbabilityTheory.symmIntervalProb_dirac_zero`.
* `ProbabilityTheory.lazySymmMeasure`, `ProbabilityTheory.lazySymmMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_lazySymmMeasure`,
  `ProbabilityTheory.lazySymmMeasure_eq_add`,
  `ProbabilityTheory.integral_lazySymmMeasure_cos_eq`,
  `ProbabilityTheory.integral_lazySymmMeasure_cos_ge`,
  `ProbabilityTheory.integral_lazySymmMeasure_cos_nonneg`,
  `ProbabilityTheory.lazySymmMeasure_map_neg`.
* `ProbabilityTheory.truncLazySymmMeasure`, `ProbabilityTheory.truncLazySymmMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_truncLazySymmMeasure`,
  `ProbabilityTheory.truncLazySymmMeasure_eq_add`,
  `ProbabilityTheory.truncLazySymmMeasure_real_ne_zero`,
  `ProbabilityTheory.truncLazySymmMeasure_map_neg`.
* `Matrix.zeroedOutBlockMatrix`, `Matrix.zeroedOutBlockMatrix_def`,
  `Matrix.zeroedOutBlockMatrix_apply_inl_inl`, `Matrix.zeroedOutBlockMatrix_apply_inl_inr`,
  `Matrix.zeroedOutBlockMatrix_apply_inr_inl`, `Matrix.zeroedOutBlockMatrix_apply_inr_inr`,
  `Matrix.isSymm_zeroedOutBlockMatrix`, `Matrix.zeroedOutBlockMatrix_mulVec`,
  `Matrix.zeroedOutBlockMatrix_mulVec_inl`, `Matrix.zeroedOutBlockMatrix_mulVec_inr`,
  `Matrix.zeroedOutBlockMatrix_witness`.
-/

public section
noncomputable section

open MeasureTheory PaperLib.ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Symmetrized difference measures -/

section SymmDiff

private lemma measurable_sub_prod : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2 :=
  measurable_fst.sub measurable_snd

/-- The symmetrized difference law of a measure $\mu$ on $\mathbb{R}$, defined as the pushforward
of $\mu \otimes \mu$ under $(x, y) \mapsto x - y$. -/
def symmDiffMeasure (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)

/-- Definitional unfolding of `ProbabilityTheory.symmDiffMeasure`. -/
theorem symmDiffMeasure_def (μ : Measure ℝ) :
    symmDiffMeasure μ = (μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2) := by rfl

/-- The symmetrized difference law of a probability measure on $\mathbb{R}$ is a probability
measure. -/
instance instIsProbabilityMeasureSymmDiffMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmDiffMeasure μ) := by
  rw [symmDiffMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_sub_prod.aemeasurable).mpr inferInstance

/-- Every symmetrized difference law of a probability measure is symmetric under negation. -/
theorem symmDiffMeasure_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (symmDiffMeasure μ).map Neg.neg = symmDiffMeasure μ := by
  rw [symmDiffMeasure_def, Measure.map_map measurable_neg measurable_sub_prod]
  have hcomp : Neg.neg ∘ (fun p : ℝ × ℝ ↦ p.1 - p.2) =
      (fun p : ℝ × ℝ ↦ p.1 - p.2) ∘ Prod.swap := by
    ext p
    simp [sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map measurable_sub_prod measurable_swap, Measure.prod_swap]

/-- The symmetrized difference law of a Dirac point mass $\delta_a$ is $\delta_0$. -/
theorem symmDiffMeasure_dirac (a : ℝ) :
    symmDiffMeasure (Measure.dirac a) = Measure.dirac 0 := by
  rw [symmDiffMeasure_def, Measure.dirac_prod_dirac, Measure.map_dirac' measurable_sub_prod,
    sub_self]

/-- The characteristic function of the symmetrized difference law equals the squared modulus of
the characteristic function of $\mu$:
$\int e^{itx}\,d\tilde{\mu}(x) = \left\|\int e^{itx}\,d\mu(x)\right\|^2$. -/
theorem integral_symmDiffMeasure_cexp_eq_normSq (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ∫ x, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂symmDiffMeasure μ =
      (‖∫ x, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂μ‖ ^ 2 : ℝ) := by
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [symmDiffMeasure_def,
    integral_map measurable_sub_prod.aemeasurable hcont.aestronglyMeasurable]
  have hsplit : (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))) =
      fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (p.2 : ℂ))) := by
    ext p
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, integral_prod_mul
    (f := fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
    (g := fun y : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))]
  have hconj : (fun y : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) =
      fun y : ℝ ↦ starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))) := by
    ext y
    rw [← Complex.exp_conj]
    congr 1
    simp [mul_assoc]
  rw [hconj, integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma integrable_cexp_mul (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) μ := by
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  have hrew : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

/-- The cosine expectation under a symmetrized difference law equals the squared modulus of the
characteristic function of $\mu$. -/
theorem integral_symmDiffMeasure_cos_eq_normSq (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ∫ x, Real.cos (t * x) ∂symmDiffMeasure μ =
      ‖∫ x, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂μ‖ ^ 2 := by
  have hre := congrArg Complex.re (integral_symmDiffMeasure_cexp_eq_normSq μ t)
  rw [Complex.ofReal_re] at hre
  have hcomm : Complex.re (∫ x, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂symmDiffMeasure μ) =
      ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).re ∂symmDiffMeasure μ :=
    (Complex.reCLM.integral_comp_comm (integrable_cexp_mul (symmDiffMeasure μ) t)).symm
  rw [hcomm] at hre
  have hcos : (fun x : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).re) =
      fun x : ℝ ↦ Real.cos (t * x) := by
    ext x
    have hrew : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.exp_ofReal_mul_I_re]
  simpa only [hcos] using hre

/-- Every symmetrized difference law of a probability measure has nonnegative cosine expectation
$\int \cos(tx)\,d\tilde{\mu}(x) \ge 0$ for all $t \in \mathbb{R}$. -/
theorem integral_symmDiffMeasure_cos_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    0 ≤ ∫ x, Real.cos (t * x) ∂symmDiffMeasure μ := by
  rw [integral_symmDiffMeasure_cos_eq_normSq]
  exact sq_nonneg _

end SymmDiff

/-! ### 2. Active-interval probability and Paley–Zygmund lower bound -/

section SymmIntervalProb

/-- The active-interval probability $\mathbb{P}(1 < |\tilde{\zeta}| < 16 B^2)$ of a symmetrized
difference variable $\tilde{\zeta} \sim \mathrm{symmDiffMeasure}(\mu)$. -/
def symmIntervalProb (μ : Measure ℝ) (B : ℝ) : ℝ :=
  (symmDiffMeasure μ).real {x : ℝ | 1 < |x| ∧ |x| < 16 * B ^ 2}

/-- Definitional unfolding of `ProbabilityTheory.symmIntervalProb`. -/
theorem symmIntervalProb_def (μ : Measure ℝ) (B : ℝ) :
    symmIntervalProb μ B =
      (symmDiffMeasure μ).real {x : ℝ | 1 < |x| ∧ |x| < 16 * B ^ 2} := by rfl

/-- The active-interval probability `symmIntervalProb μ B` is always nonnegative. -/
theorem symmIntervalProb_nonneg (μ : Measure ℝ) (B : ℝ) : 0 ≤ symmIntervalProb μ B := by
  rw [symmIntervalProb_def]
  exact measureReal_nonneg

/-- For a probability measure $\mu$, the active-interval probability is at most $1$. -/
theorem symmIntervalProb_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℝ) :
    symmIntervalProb μ B ≤ 1 := by
  rw [symmIntervalProb_def]
  exact measureReal_le_one

private lemma measurableSet_activeInterval (B : ℝ) :
    MeasurableSet {x : ℝ | 1 < |x| ∧ |x| < 16 * B ^ 2} :=
  (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)

/-- **Active-interval lower bound**: if $\mu \in \Gamma_B$ is a centered unit-variance
sub-Gaussian probability measure on $\mathbb{R}$, then
$(128 B^4)^{-1} \le \mathrm{symmIntervalProb}(\mu, B)$. -/
theorem one_div_128_pow_four_le_symmIntervalProb {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B : ℝ} (hμ : IsSubgaussianUnitVar id μ B) :
    1 / (128 * B ^ 4) ≤ symmIntervalProb μ B := by
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (μ.prod μ) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ (μ.prod μ) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hX : IsSubgaussianUnitVar (Prod.fst : ℝ × ℝ → ℝ) (μ.prod μ) B :=
    (HasLaw.isSubgaussianUnitVar_iff hfst).mpr hμ
  have hY : IsSubgaussianUnitVar (Prod.snd : ℝ × ℝ → ℝ) (μ.prod μ) B :=
    (HasLaw.isSubgaussianUnitVar_iff hsnd).mpr hμ
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) (μ.prod μ) :=
    indepFun_prod measurable_id measurable_id
  have hB_pos : 0 < B := hμ.pos_bound
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  have hB4_ge : (1 / 4 : ℝ) ≤ B ^ 4 := by nlinarith
  have hconst_le : 1 / (128 * B ^ 4) ≤
      4 * (1 - (1 / 2 : ℝ)) ^ 2 / (32 * B ^ 4 + 6) - 2 / (16 * B ^ 2) ^ 2 := by
    have h1 : 1 / (64 * B ^ 4) ≤ 1 / (32 * B ^ 4 + 6) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (128 * B ^ 4) = 1 / (64 * B ^ 4) - 2 / (16 * B ^ 2) ^ 2 := by
      field_simp [hB_pos.ne']; ring
    have h3 : 4 * (1 - (1 / 2 : ℝ)) ^ 2 / (32 * B ^ 4 + 6) = 1 / (32 * B ^ 4 + 6) := by ring
    linarith
  have hlb := hconst_le.trans (hX.measureReal_symm_mem_Ioo_ge hY hind (a := 1)
    (b := 16 * B ^ 2) (θ := 1 / 2) zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (by positivity))
  rw [symmIntervalProb_def, symmDiffMeasure_def, measureReal_def,
    Measure.map_apply measurable_sub_prod (measurableSet_activeInterval B)]
  simpa only [measureReal_def, preimage_ofPred_eq] using hlb

end SymmIntervalProb

/-! ### 3. Lazy symmetrized distributions -/

section LazySymm

private lemma measurable_mul_prod : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2 :=
  measurable_fst.mul measurable_snd

private lemma isFiniteMeasure_realBernoulliMeasure (ν : ℝ) :
    IsFiniteMeasure (realBernoulliMeasure ν) := by
  refine ⟨?_⟩
  rw [realBernoulliMeasure_def]
  simp [ENNReal.add_lt_top]

/-- The lazy symmetrized distribution of $\tilde{\zeta} Z_\nu$, where
$\tilde{\zeta} \sim \mathrm{symmDiffMeasure}(\mu)$ and $Z_\nu \sim \mathrm{Ber}(\nu)$ are
independent. -/
def lazySymmMeasure (μ : Measure ℝ) (ν : ℝ) : Measure ℝ :=
  ((symmDiffMeasure μ).prod (realBernoulliMeasure ν)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)

/-- Definitional unfolding of `ProbabilityTheory.lazySymmMeasure`. -/
theorem lazySymmMeasure_def (μ : Measure ℝ) (ν : ℝ) :
    lazySymmMeasure μ ν =
      ((symmDiffMeasure μ).prod (realBernoulliMeasure ν)).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) := by rfl

/-- For a probability measure $\mu$ and $\nu \in [0, 1]$, `lazySymmMeasure μ ν` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_lazySymmMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    IsProbabilityMeasure (lazySymmMeasure μ ν) := by
  have : IsProbabilityMeasure (realBernoulliMeasure ν) :=
    isProbabilityMeasure_realBernoulliMeasure hν0 hν1
  rw [lazySymmMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_mul_prod.aemeasurable).mpr inferInstance

/-- Convex-combination decomposition of the lazy symmetrized law:
`lazySymmMeasure μ ν = ENNReal.ofReal (1 - ν) • δ_0 + ENNReal.ofReal ν • symmDiffMeasure μ`. -/
theorem lazySymmMeasure_eq_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (ν : ℝ) :
    lazySymmMeasure μ ν =
      ENNReal.ofReal (1 - ν) • Measure.dirac 0 + ENNReal.ofReal ν • symmDiffMeasure μ := by
  classical
  have : IsFiniteMeasure (realBernoulliMeasure ν) := isFiniteMeasure_realBernoulliMeasure ν
  ext s hs
  rw [lazySymmMeasure_def, Measure.map_apply measurable_mul_prod hs,
    Measure.prod_apply_symm (measurable_mul_prod hs)]
  have hm : Measurable fun y : ℝ ↦
      symmDiffMeasure μ ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) :=
    measurable_measure_prodMk_right (measurable_mul_prod hs)
  rw [realBernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ hm, lintegral_dirac' _ hm]
  have h1 : (fun x : ℝ ↦ (x, (1 : ℝ))) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) = s := by
    ext x; simp
  have h0 : (fun x : ℝ ↦ (x, (0 : ℝ))) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) =
      if (0 : ℝ) ∈ s then Set.univ else ∅ := by
    ext x; by_cases h : (0 : ℝ) ∈ s <;> simp [h]
  rw [h1, h0, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs, add_comm]
  by_cases h : (0 : ℝ) ∈ s <;> simp [h]

/-- Cosine expectation identity for `lazySymmMeasure μ ν` when $\nu \in [0, 1]$:
$\int \cos(tx)\,d\mu_{\mathrm{lazy}}(x) = (1 - \nu) + \nu \int \cos(tx)\,d\tilde{\mu}(x)$. -/
theorem integral_lazySymmMeasure_cos_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (t : ℝ) :
    ∫ x, Real.cos (t * x) ∂lazySymmMeasure μ ν =
      (1 - ν) + ν * ∫ x, Real.cos (t * x) ∂symmDiffMeasure μ := by
  have hint_cos : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      Integrable (fun x : ℝ ↦ Real.cos (t * x)) ρ := fun ρ _ ↦
    Integrable.of_bound
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * x))
  have hdir : Integrable (fun x : ℝ ↦ Real.cos (t * x))
      (ENNReal.ofReal (1 - ν) • Measure.dirac (0 : ℝ)) :=
    (hint_cos (Measure.dirac 0)).smul_measure ENNReal.ofReal_ne_top
  have hsym : Integrable (fun x : ℝ ↦ Real.cos (t * x))
      (ENNReal.ofReal ν • symmDiffMeasure μ) :=
    (hint_cos (symmDiffMeasure μ)).smul_measure ENNReal.ofReal_ne_top
  rw [lazySymmMeasure_eq_add, integral_add_measure hdir hsym, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hν1),
    ENNReal.toReal_ofReal hν0, integral_dirac, mul_zero, Real.cos_zero, smul_eq_mul,
    smul_eq_mul, mul_one]

/-- Cosine expectation lower bound for the lazy symmetrized law:
$1 - \nu \le \int \cos(tx)\,d\mu_{\mathrm{lazy}}(x)$ for $\nu \in [0, 1]$ and $t \in \mathbb{R}$. -/
theorem integral_lazySymmMeasure_cos_ge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (t : ℝ) :
    1 - ν ≤ ∫ x, Real.cos (t * x) ∂lazySymmMeasure μ ν := by
  rw [integral_lazySymmMeasure_cos_eq μ hν0 hν1 t]
  linarith [mul_nonneg hν0 (integral_symmDiffMeasure_cos_nonneg μ t)]

/-- Nonnegativity of the cosine expectation of the lazy symmetrized law for $\nu \in [0, 1]$. -/
theorem integral_lazySymmMeasure_cos_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (t : ℝ) :
    0 ≤ ∫ x, Real.cos (t * x) ∂lazySymmMeasure μ ν :=
  (sub_nonneg.mpr hν1).trans (integral_lazySymmMeasure_cos_ge μ hν0 hν1 t)

/-- The lazy symmetrized law of a probability measure is symmetric under negation. -/
theorem lazySymmMeasure_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (ν : ℝ) :
    (lazySymmMeasure μ ν).map Neg.neg = lazySymmMeasure μ ν := by
  rw [lazySymmMeasure_eq_add, Measure.map_add _ _ measurable_neg,
    Measure.map_smul, Measure.map_smul, Measure.map_dirac' measurable_neg, neg_zero,
    symmDiffMeasure_map_neg]
  all_goals exact measurable_neg.aemeasurable

end LazySymm

/-! ### 4. Truncated lazy symmetrized distributions -/

section TruncLazySymm

private lemma measurable_trunc (B : ℝ) :
    Measurable fun x : ℝ ↦ if 1 < |x| ∧ |x| < 16 * B ^ 2 then x else 0 :=
  Measurable.ite (measurableSet_activeInterval B) measurable_id measurable_const

private lemma measurable_truncProd (B : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ if 1 < |p.1| ∧ |p.1| < 16 * B ^ 2 then p.1 * p.2 else 0 :=
  Measurable.ite (measurable_fst (measurableSet_activeInterval B))
    measurable_mul_prod measurable_const

/-- The truncated lazy symmetrized distribution of
$\mathbf{1}\{1 < |\tilde{\zeta}| < 16 B^2\}\,\tilde{\zeta} Z_\nu$, where
$\tilde{\zeta} \sim \mathrm{symmDiffMeasure}(\mu)$ and $Z_\nu \sim \mathrm{Ber}(\nu)$ are
independent. -/
def truncLazySymmMeasure (μ : Measure ℝ) (B ν : ℝ) : Measure ℝ :=
  ((symmDiffMeasure μ).prod (realBernoulliMeasure ν)).map
    (fun p : ℝ × ℝ ↦ if 1 < |p.1| ∧ |p.1| < 16 * B ^ 2 then p.1 * p.2 else 0)

/-- Definitional unfolding of `ProbabilityTheory.truncLazySymmMeasure`. -/
theorem truncLazySymmMeasure_def (μ : Measure ℝ) (B ν : ℝ) :
    truncLazySymmMeasure μ B ν =
      ((symmDiffMeasure μ).prod (realBernoulliMeasure ν)).map
        (fun p : ℝ × ℝ ↦ if 1 < |p.1| ∧ |p.1| < 16 * B ^ 2 then p.1 * p.2 else 0) := by rfl

/-- For a probability measure $\mu$ and $\nu \in [0, 1]$, `truncLazySymmMeasure μ B ν` is a
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_truncLazySymmMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (B : ℝ) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    IsProbabilityMeasure (truncLazySymmMeasure μ B ν) := by
  have : IsProbabilityMeasure (realBernoulliMeasure ν) :=
    isProbabilityMeasure_realBernoulliMeasure hν0 hν1
  rw [truncLazySymmMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_truncProd B).aemeasurable).mpr
    inferInstance

/-- Convex-combination decomposition of the truncated lazy symmetrized law. -/
theorem truncLazySymmMeasure_eq_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (B ν : ℝ) :
    truncLazySymmMeasure μ B ν =
      ENNReal.ofReal (1 - ν) • Measure.dirac 0 +
        ENNReal.ofReal ν •
          (symmDiffMeasure μ).map (fun x : ℝ ↦ if 1 < |x| ∧ |x| < 16 * B ^ 2 then x else 0) := by
  classical
  have : IsFiniteMeasure (realBernoulliMeasure ν) := isFiniteMeasure_realBernoulliMeasure ν
  ext s hs
  rw [truncLazySymmMeasure_def, Measure.map_apply (measurable_truncProd B) hs,
    Measure.prod_apply_symm ((measurable_truncProd B) hs)]
  have hm : Measurable fun y : ℝ ↦
      symmDiffMeasure μ ((fun x : ℝ ↦ (x, y)) ⁻¹'
        ((fun p : ℝ × ℝ ↦ if 1 < |p.1| ∧ |p.1| < 16 * B ^ 2 then p.1 * p.2 else 0) ⁻¹' s)) :=
    measurable_measure_prodMk_right ((measurable_truncProd B) hs)
  rw [realBernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ hm, lintegral_dirac' _ hm]
  have h1 : (fun x : ℝ ↦ (x, (1 : ℝ))) ⁻¹'
      ((fun p : ℝ × ℝ ↦ if 1 < |p.1| ∧ |p.1| < 16 * B ^ 2 then p.1 * p.2 else 0) ⁻¹' s) =
      (fun x : ℝ ↦ if 1 < |x| ∧ |x| < 16 * B ^ 2 then x else 0) ⁻¹' s := by
    ext x; simp
  have h0 : (fun x : ℝ ↦ (x, (0 : ℝ))) ⁻¹'
      ((fun p : ℝ × ℝ ↦ if 1 < |p.1| ∧ |p.1| < 16 * B ^ 2 then p.1 * p.2 else 0) ⁻¹' s) =
      if (0 : ℝ) ∈ s then Set.univ else ∅ := by
    ext x
    by_cases h : (0 : ℝ) ∈ s <;> simp [h]
  rw [h1, h0, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, Measure.map_apply (measurable_trunc B) hs, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, add_comm]
  by_cases h : (0 : ℝ) ∈ s <;> simp [h]

/-- The nonzero mass of `truncLazySymmMeasure μ B ν` equals
$\nu \cdot \mathrm{symmIntervalProb}(\mu, B)$ for every $\nu \ge 0$. -/
theorem truncLazySymmMeasure_real_ne_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (B : ℝ) {ν : ℝ} (hν0 : 0 ≤ ν) :
    (truncLazySymmMeasure μ B ν).real {x : ℝ | x ≠ 0} = ν * symmIntervalProb μ B := by
  have hset : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
  have hpre : (fun x : ℝ ↦ if 1 < |x| ∧ |x| < 16 * B ^ 2 then x else 0) ⁻¹' {x : ℝ | x ≠ 0} =
      {x : ℝ | 1 < |x| ∧ |x| < 16 * B ^ 2} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ hx ↦ by simp [hx] at h; linarith⟩
    · simp [h]
  rw [truncLazySymmMeasure_eq_add, measureReal_def, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hset, Measure.map_apply (measurable_trunc B) hset, hpre,
    symmIntervalProb_def, measureReal_def]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hν0]

/-- The truncated lazy symmetrized law of a probability measure is symmetric under negation. -/
theorem truncLazySymmMeasure_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (B ν : ℝ) :
    (truncLazySymmMeasure μ B ν).map Neg.neg = truncLazySymmMeasure μ B ν := by
  have : IsFiniteMeasure (realBernoulliMeasure ν) := isFiniteMeasure_realBernoulliMeasure ν
  rw [truncLazySymmMeasure_def, Measure.map_map measurable_neg (measurable_truncProd B)]
  have hcomp : Neg.neg ∘
        (fun p : ℝ × ℝ ↦ if 1 < |p.1| ∧ |p.1| < 16 * B ^ 2 then p.1 * p.2 else 0) =
      (fun p : ℝ × ℝ ↦ if 1 < |p.1| ∧ |p.1| < 16 * B ^ 2 then p.1 * p.2 else 0) ∘
        (Prod.map Neg.neg id) := by
    ext p
    simp only [Function.comp_apply, Prod.map, abs_neg]
    split_ifs <;> simp
  rw [hcomp, ← Measure.map_map (measurable_truncProd B) (measurable_neg.prodMap measurable_id),
    ← Measure.map_prod_map _ _ measurable_neg measurable_id, symmDiffMeasure_map_neg,
    Measure.map_id]

end TruncLazySymm

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- Explicit atomic decomposition of the symmetrized difference of the Rademacher law:
$\frac{1}{4}\delta_{-2} + \frac{1}{2}\delta_0 + \frac{1}{4}\delta_2$. -/
theorem symmDiffMeasure_rademacherMeasure :
    symmDiffMeasure TauCeti.Probability.rademacherMeasure =
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by
  ext s hs
  rw [symmDiffMeasure_def, Measure.map_apply measurable_sub_prod hs,
    Measure.prod_apply (measurable_sub_prod hs)]
  have hm : Measurable fun x : ℝ ↦
      TauCeti.Probability.rademacherMeasure
        (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s)) :=
    measurable_measure_prodMk_left (measurable_sub_prod hs)
  rw [TauCeti.Probability.rademacherMeasure_eq] at hm ⊢
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm, lintegral_dirac' _ hm]
  have hmeas_dir : ∀ a b : ℝ,
      Measure.dirac b (Prod.mk a ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s)) =
        s.indicator 1 (a - b) := fun a b ↦ by
    rw [Measure.dirac_apply' _ (measurable_prodMk_left (measurable_sub_prod hs))]
    rfl
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def,
    smul_eq_mul, hmeas_dir, Measure.dirac_apply' _ hs]
  have h12 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat]
  rw [h12]
  have hsub1 : (-1 : ℝ) - (-1) = 0 := by norm_num
  have hsub2 : (-1 : ℝ) - 1 = -2 := by norm_num
  have hsub3 : (1 : ℝ) - (-1) = 2 := by norm_num
  have hsub4 : (1 : ℝ) - 1 = 0 := by norm_num
  rw [hsub1, hsub2, hsub3, hsub4]
  have h22 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by simp))]
    norm_num
  have h44 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 2⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  by_cases hneg : (-2 : ℝ) ∈ s <;> by_cases hzero : (0 : ℝ) ∈ s <;>
    by_cases hpos : (2 : ℝ) ∈ s <;>
    simp [hneg, hzero, hpos, mul_add, h22, h44, add_comm, add_left_comm]

/-- Positive witness: the Rademacher law has active-interval probability exactly $1 / 2$ at
$B = 1$. -/
theorem symmIntervalProb_rademacherMeasure_eq_half :
    symmIntervalProb TauCeti.Probability.rademacherMeasure 1 = 1 / 2 := by
  rw [symmIntervalProb_def, symmDiffMeasure_rademacherMeasure, measureReal_def]
  have hs := measurableSet_activeInterval 1
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  have hneg : (-2 : ℝ) ∈ {x : ℝ | 1 < |x| ∧ |x| < 16 * 1 ^ 2} := by norm_num
  have hzero : (0 : ℝ) ∉ {x : ℝ | 1 < |x| ∧ |x| < 16 * 1 ^ 2} := by norm_num
  have hpos : (2 : ℝ) ∈ {x : ℝ | 1 < |x| ∧ |x| < 16 * 1 ^ 2} := by norm_num
  simp only [Set.indicator_of_mem hneg, Set.indicator_of_notMem hzero, Set.indicator_of_mem hpos,
    Pi.one_apply, mul_one, mul_zero, add_zero]
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num

/-- Positive witness verifying that `one_div_128_pow_four_le_symmIntervalProb` applies
nontrivially to the Rademacher law with $B = 1$. -/
theorem one_div_128_le_symmIntervalProb_rademacherMeasure :
    1 / 128 ≤ symmIntervalProb TauCeti.Probability.rademacherMeasure 1 := by
  simpa using one_div_128_pow_four_le_symmIntervalProb isSubgaussianUnitVar_rademacherMeasure

/-- Negative witness: the degenerate point mass $\delta_0$ has zero active-interval
probability at $B = 1$, showing that the unit-variance hypothesis cannot be dropped. -/
theorem symmIntervalProb_dirac_zero : symmIntervalProb (Measure.dirac 0) 1 = 0 := by
  rw [symmIntervalProb_def, symmDiffMeasure_dirac, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_activeInterval 1)]
  simp

end Witnesses

end ProbabilityTheory

/-! ### 6. Zeroed-out symmetric block matrices -/

namespace Matrix

/-- The zeroed-out symmetric block matrix $\begin{pmatrix} 0 & H^\top \\ H & 0 \end{pmatrix}$
associated to a real $m \times d$ matrix $H$. -/
def zeroedOutBlockMatrix {d m : ℕ} (H : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 Hᵀ H 0

/-- Definitional unfolding of `Matrix.zeroedOutBlockMatrix`. -/
theorem zeroedOutBlockMatrix_def {d m : ℕ} (H : Matrix (Fin m) (Fin d) ℝ) :
    zeroedOutBlockMatrix H = Matrix.fromBlocks 0 Hᵀ H 0 := by rfl

/-- The upper-left block of `zeroedOutBlockMatrix H` vanishes identically. -/
@[simp]
theorem zeroedOutBlockMatrix_apply_inl_inl {d m : ℕ} (H : Matrix (Fin m) (Fin d) ℝ)
    (i j : Fin d) :
    zeroedOutBlockMatrix H (Sum.inl i) (Sum.inl j) = 0 := by
  simp [zeroedOutBlockMatrix_def]

/-- The upper-right block of `zeroedOutBlockMatrix H` is $H^\top$. -/
@[simp]
theorem zeroedOutBlockMatrix_apply_inl_inr {d m : ℕ} (H : Matrix (Fin m) (Fin d) ℝ)
    (i : Fin d) (j : Fin m) :
    zeroedOutBlockMatrix H (Sum.inl i) (Sum.inr j) = H j i := by
  simp [zeroedOutBlockMatrix_def]

/-- The lower-left block of `zeroedOutBlockMatrix H` is $H$. -/
@[simp]
theorem zeroedOutBlockMatrix_apply_inr_inl {d m : ℕ} (H : Matrix (Fin m) (Fin d) ℝ)
    (i : Fin m) (j : Fin d) :
    zeroedOutBlockMatrix H (Sum.inr i) (Sum.inl j) = H i j := by
  simp [zeroedOutBlockMatrix_def]

/-- The lower-right block of `zeroedOutBlockMatrix H` vanishes identically. -/
@[simp]
theorem zeroedOutBlockMatrix_apply_inr_inr {d m : ℕ} (H : Matrix (Fin m) (Fin d) ℝ)
    (i j : Fin m) :
    zeroedOutBlockMatrix H (Sum.inr i) (Sum.inr j) = 0 := by
  simp [zeroedOutBlockMatrix_def]

/-- Every zeroed-out block matrix `zeroedOutBlockMatrix H` is symmetric. -/
theorem isSymm_zeroedOutBlockMatrix {d m : ℕ} (H : Matrix (Fin m) (Fin d) ℝ) :
    (zeroedOutBlockMatrix H).IsSymm := by
  simp [zeroedOutBlockMatrix_def, IsSymm, fromBlocks_transpose]

/-- Block matrix-vector multiplication identity:
`zeroedOutBlockMatrix H *ᵥ Sum.elim x y = Sum.elim (Hᵀ *ᵥ y) (H *ᵥ x)`. -/
theorem zeroedOutBlockMatrix_mulVec {d m : ℕ} (H : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (y : Fin m → ℝ) :
    zeroedOutBlockMatrix H *ᵥ Sum.elim x y = Sum.elim (Hᵀ *ᵥ y) (H *ᵥ x) := by
  rw [zeroedOutBlockMatrix_def, fromBlocks_mulVec]
  simp

/-- Upper-block coordinate of `zeroedOutBlockMatrix H *ᵥ Sum.elim x y`:
equals `(Hᵀ *ᵥ y) i`. -/
@[simp]
theorem zeroedOutBlockMatrix_mulVec_inl {d m : ℕ} (H : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (y : Fin m → ℝ) (i : Fin d) :
    (zeroedOutBlockMatrix H *ᵥ Sum.elim x y) (Sum.inl i) = (Hᵀ *ᵥ y) i := by
  rw [zeroedOutBlockMatrix_mulVec, Sum.elim_inl]

/-- Lower-block coordinate of `zeroedOutBlockMatrix H *ᵥ Sum.elim x y`:
equals `(H *ᵥ x) i`. -/
@[simp]
theorem zeroedOutBlockMatrix_mulVec_inr {d m : ℕ} (H : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    (zeroedOutBlockMatrix H *ᵥ Sum.elim x y) (Sum.inr i) = (H *ᵥ x) i := by
  rw [zeroedOutBlockMatrix_mulVec, Sum.elim_inr]

/-- Nontrivial $3 \times 3$ witness: there exists a nonzero $2 \times 1$ matrix $H$ whose
zeroed-out block dilation is symmetric with explicit off-diagonal entries $1$ and $2$. -/
theorem zeroedOutBlockMatrix_witness :
    ∃ H : Matrix (Fin 2) (Fin 1) ℝ,
      H ≠ 0 ∧
      (zeroedOutBlockMatrix H).IsSymm ∧
      zeroedOutBlockMatrix H (Sum.inr 0) (Sum.inl 0) = 1 ∧
      zeroedOutBlockMatrix H (Sum.inl 0) (Sum.inr 0) = 1 ∧
      zeroedOutBlockMatrix H (Sum.inr 1) (Sum.inl 0) = 2 ∧
      zeroedOutBlockMatrix H (Sum.inl 0) (Sum.inl 0) = 0 := by
  refine ⟨Matrix.of fun i _ ↦ (i : ℝ) + 1, ?_, isSymm_zeroedOutBlockMatrix _, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrFun (congrFun h0 0) 0
    simp at h
  · simp
  · simp
  · simp; norm_num
  · simp

end Matrix
