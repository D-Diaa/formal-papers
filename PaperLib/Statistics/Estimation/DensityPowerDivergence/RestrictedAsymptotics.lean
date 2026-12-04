module

public import PaperLib.Statistics.Estimation.DensityPowerDivergence.RestrictedEstimator
public import PaperLib.Statistics.Asymptotic.SalicruTest
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.MEstimator
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Topology.Instances.Matrix

/-!
# Asymptotic Normality, Chi-Squared Tests, and Open-Simplex Witness for Restricted MDPDEs

This module develops the stochastic asymptotic theory for unconstrained and linearly restricted
minimum density power divergence estimators (RMDPDEs) built on
`PaperLib.Statistics.Estimation.DensityPowerDivergence.RestrictedEstimator`:

1. **Test statistics and asymptotic scale (`dpdRaoStat`, `dpdSimpleRaoStat`,
   `dpdDivergenceTestStat`, `dpdDivergenceScale`)**: composite-null and simple-null DPD Rao-type
   score statistics, the two-parameter DPD divergence test statistic comparing unconstrained and
   restricted estimators, strict positivity of `dpdDivergenceScale`, and the classical unit-scale
   specialization `dpdDivergenceScale 0 0 π₀ W₀ m = 1`.
2. **Consistency and Bahadur linearizations in probability**: `tendsto_measureReal_norm_*`,
   `tendsto_measureReal_bahadur_multinomialMDPDE`,
   `tendsto_measureReal_bahadur_multinomialRestrictedMDPDE`, and
   `tendsto_measureReal_bahadur_score_at_restrictedMDPDE`.
3. **Asymptotic multivariate normality**: sandwich Gaussian limit of the unconstrained MDPDE,
   singular restricted sandwich Gaussian limit `N(0, P_β K_β P_β)` of the restricted MDPDE, and
   rank-one score limit `N(0, (Q_βᵀ K_β Q_β) m mᵀ)` at the restricted estimator.
4. **Chi-squared limit laws and upper-tail quantile calibration**: `χ²_1` limit of `dpdRaoStat`,
   `χ²_p` limit of `dpdSimpleRaoStat`, scaled `χ²_1` limit of `dpdDivergenceTestStat`, upper-tail
   quantile calibration for both Rao tests, and a concrete 2D open-simplex witness on `Fin 3`.

## Main declarations

* `PaperLib.ProbabilityTheory.dpdRaoStat`, `PaperLib.ProbabilityTheory.dpdSimpleRaoStat`,
  `PaperLib.ProbabilityTheory.dpdDivergenceTestStat`,
  `PaperLib.ProbabilityTheory.dpdDivergenceScale`,
  `PaperLib.ProbabilityTheory.dpdDivergenceScale_pos`,
  `PaperLib.ProbabilityTheory.dpdDivergenceScale_zero_zero`.
* `PaperLib.ProbabilityTheory.tendsto_measureReal_norm_multinomialMDPDE_sub_ge`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_norm_multinomialRestrictedMDPDE_sub_ge`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_bahadur_multinomialMDPDE`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_bahadur_multinomialRestrictedMDPDE`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_bahadur_score_at_restrictedMDPDE`.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_multinomialMDPDE`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_multinomialRestrictedMDPDE`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_score_at_restrictedMDPDE`.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_dpdRaoStat`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile_dpdRaoStat`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_dpdSimpleRaoStat`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile_dpdSimpleRaoStat`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_dpdDivergenceTestStat`.

## References

* A. Basu, I. R. Harris, N. L. Hjort, and M. C. Jones, *Robust and efficient estimation by
  minimising a density power divergence*, Biometrika **85** (1998), 549–559.
  DOI: `10.1093/biomet/85.3.549`.
* A. Basu, A. Mandal, N. Martín, and L. Pardo, *Generalized Wald-type tests based on minimum
  density power divergence estimators*, Statistics (2015).
  DOI: `10.1080/02331888.2015.1016435`.
* A. Basu, A. Mandal, N. Martín, and L. Pardo, *Testing composite hypothesis based on the
  density power divergence*, Sankhya B (2017). DOI: `10.1007/s13571-017-0143-0`.
* J. N. K. Rao and A. J. Scott, *On chi-squared tests for multiway contingency tables with cell
  proportions estimated from survey data*, Ann. Statist. **12** (1984), 46–60.
  DOI: `10.1214/aos/1176346391`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998.
  DOI: `10.1017/cbo9780511802256`.
-/

public section

open Convexity Filter MeasureTheory PaperLib.InformationTheory ProbabilityTheory Set
open TauCeti.Probability WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. DPD Rao Score and Two-Parameter Divergence Test Statistics -/

section TestStatistics

/-- Composite-null DPD Rao-type score statistic
`N * ⟪U_β(θ; pHat), Q_β(θ)⟫ * (⟪Q_β(θ), K_β(θ) Q_β(θ)⟫)⁻¹ * ⟪Q_β(θ), U_β(θ; pHat)⟫`. -/
noncomputable def dpdRaoStat {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] (N : ℕ) (β : ℝ) (π : EuclideanSpace ℝ I₀ → ι → ℝ)
    (W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ) (m θ : EuclideanSpace ℝ I₀) (pHat : ι → ℝ) : ℝ :=
  let J := dpdInfoMatrix β (π θ) (W θ)
  let K := dpdScoreCovMatrix β (π θ) (W θ)
  let Q := dpdConstraintQ J m
  let U := dpdScoreVec β (π θ) (W θ) pHat
  (N : ℝ) * ⟪U, Q⟫ * (⟪Q, K.toEuclideanLin Q⟫)⁻¹ * ⟪Q, U⟫

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdRaoStat`. -/
theorem dpdRaoStat_def {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] (N : ℕ) (β : ℝ) (π : EuclideanSpace ℝ I₀ → ι → ℝ)
    (W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ) (m θ : EuclideanSpace ℝ I₀) (pHat : ι → ℝ) :
    dpdRaoStat N β π W m θ pHat =
      let J := dpdInfoMatrix β (π θ) (W θ)
      let K := dpdScoreCovMatrix β (π θ) (W θ)
      let Q := dpdConstraintQ J m
      let U := dpdScoreVec β (π θ) (W θ) pHat
      (N : ℝ) * ⟪U, Q⟫ * (⟪Q, K.toEuclideanLin Q⟫)⁻¹ * ⟪Q, U⟫ := by rfl

/-- At sample size `N = 0`, `dpdRaoStat` vanishes identically. -/
@[simp, grind =]
theorem dpdRaoStat_zero {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] (β : ℝ) (π : EuclideanSpace ℝ I₀ → ι → ℝ)
    (W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ) (m θ : EuclideanSpace ℝ I₀) (pHat : ι → ℝ) :
    dpdRaoStat 0 β π W m θ pHat = 0 := by simp [dpdRaoStat]

/-- Simple-null DPD Rao-type score statistic `N * U_β(θ₀; pHat)ᵀ K_β(θ₀)⁻¹ U_β(θ₀; pHat)`. -/
noncomputable def dpdSimpleRaoStat {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] (N : ℕ) (β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ)
    (pHat : ι → ℝ) : ℝ :=
  (N : ℝ) * mahalanobisForm (dpdScoreCovMatrix β π₀ W₀) (dpdScoreVec β π₀ W₀ pHat)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdSimpleRaoStat`. -/
theorem dpdSimpleRaoStat_def {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] (N : ℕ) (β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ)
    (pHat : ι → ℝ) :
    dpdSimpleRaoStat N β π₀ W₀ pHat =
      (N : ℝ) * mahalanobisForm (dpdScoreCovMatrix β π₀ W₀) (dpdScoreVec β π₀ W₀ pHat) := by rfl

/-- At sample size `N = 0`, `dpdSimpleRaoStat` vanishes identically. -/
@[simp, grind =]
theorem dpdSimpleRaoStat_zero {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] (β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ) (pHat : ι → ℝ) :
    dpdSimpleRaoStat 0 β π₀ W₀ pHat = 0 := by simp [dpdSimpleRaoStat]

/-- Two-parameter scaled DPD test statistic `2 * N * discreteDPD τ (π θ₁) (π θ₂)`. -/
noncomputable def dpdDivergenceTestStat {ι I₀ : Type*} [Fintype ι] (N : ℕ) (τ : ℝ)
    (π : EuclideanSpace ℝ I₀ → ι → ℝ) (θ₁ θ₂ : EuclideanSpace ℝ I₀) : ℝ :=
  2 * (N : ℝ) * discreteDPD τ (π θ₁) (π θ₂)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdDivergenceTestStat`. -/
theorem dpdDivergenceTestStat_def {ι I₀ : Type*} [Fintype ι] (N : ℕ) (τ : ℝ)
    (π : EuclideanSpace ℝ I₀ → ι → ℝ) (θ₁ θ₂ : EuclideanSpace ℝ I₀) :
    dpdDivergenceTestStat N τ π θ₁ θ₂ = 2 * (N : ℝ) * discreteDPD τ (π θ₁) (π θ₂) := by rfl

/-- At sample size `N = 0`, `dpdDivergenceTestStat` vanishes identically. -/
@[simp, grind =]
theorem dpdDivergenceTestStat_zero {ι I₀ : Type*} [Fintype ι] (τ : ℝ)
    (π : EuclideanSpace ℝ I₀ → ι → ℝ) (θ₁ θ₂ : EuclideanSpace ℝ I₀) :
    dpdDivergenceTestStat 0 τ π θ₁ θ₂ = 0 := by simp [dpdDivergenceTestStat]

/-- Asymptotic chi-squared scale factor
`(1 + τ) * (Q_βᵀ J_τ Q_β) * ((J_β⁻¹ m)ᵀ K_β (J_β⁻¹ m))` for `dpdDivergenceTestStat`. -/
noncomputable def dpdDivergenceScale {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] (τ β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ)
    (m : EuclideanSpace ℝ I₀) : ℝ :=
  let Jβ := dpdInfoMatrix β π₀ W₀
  let Jτ := dpdInfoMatrix τ π₀ W₀
  let Kβ := dpdScoreCovMatrix β π₀ W₀
  let Qβ := dpdConstraintQ Jβ m
  (1 + τ) * ⟪Qβ, Jτ.toEuclideanLin Qβ⟫ *
    ⟪Jβ⁻¹.toEuclideanLin m, Kβ.toEuclideanLin (Jβ⁻¹.toEuclideanLin m)⟫

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdDivergenceScale`. -/
theorem dpdDivergenceScale_def {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] (τ β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ)
    (m : EuclideanSpace ℝ I₀) :
    dpdDivergenceScale τ β π₀ W₀ m =
      let Jβ := dpdInfoMatrix β π₀ W₀
      let Jτ := dpdInfoMatrix τ π₀ W₀
      let Kβ := dpdScoreCovMatrix β π₀ W₀
      let Qβ := dpdConstraintQ Jβ m
      (1 + τ) * ⟪Qβ, Jτ.toEuclideanLin Qβ⟫ *
        ⟪Jβ⁻¹.toEuclideanLin m, Kβ.toEuclideanLin (Jβ⁻¹.toEuclideanLin m)⟫ := by rfl

/-- Strict positivity of `dpdDivergenceScale` for `0 ≤ τ`, positive-definite `J_β, J_τ, K_β`,
and `m ≠ 0`. -/
theorem dpdDivergenceScale_pos {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] {τ β : ℝ} {π₀ : ι → ℝ} {W₀ : Matrix ι I₀ ℝ}
    {m : EuclideanSpace ℝ I₀} (hτ : 0 ≤ τ) (hJβ : (dpdInfoMatrix β π₀ W₀).PosDef)
    (hJτ : (dpdInfoMatrix τ π₀ W₀).PosDef) (hKβ : (dpdScoreCovMatrix β π₀ W₀).PosDef)
    (hm : m ≠ 0) : 0 < dpdDivergenceScale τ β π₀ W₀ m := by
  rw [dpdDivergenceScale_def]; dsimp only
  have h2 := inner_dpdConstraintQ_pos hJβ hJτ hm
  have hQ3 := inner_dpdConstraintQ_pos hJβ hKβ hm
  have hs := inner_inv_pos_of_posDef hJβ hm
  have h3_eq : ⟪(dpdInfoMatrix β π₀ W₀)⁻¹.toEuclideanLin m,
      (dpdScoreCovMatrix β π₀ W₀).toEuclideanLin ((dpdInfoMatrix β π₀ W₀)⁻¹.toEuclideanLin m)⟫ =
      ⟪m, (dpdInfoMatrix β π₀ W₀)⁻¹.toEuclideanLin m⟫ ^ 2 *
        ⟪dpdConstraintQ (dpdInfoMatrix β π₀ W₀) m,
          (dpdScoreCovMatrix β π₀ W₀).toEuclideanLin
            (dpdConstraintQ (dpdInfoMatrix β π₀ W₀) m)⟫ := by
    rw [dpdConstraintQ_def, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp [hs.ne']
  rw [h3_eq]; positivity

/-- At `τ = β = 0`, `dpdDivergenceScale 0 0 π₀ W₀ m = 1` whenever `π₀ > 0`, `∑ j, W₀ j r = 0`,
`W₀.mulVec` is injective, and `m ≠ 0`. -/
theorem dpdDivergenceScale_zero_zero {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] {π₀ : ι → ℝ} {W₀ : Matrix ι I₀ ℝ} {m : EuclideanSpace ℝ I₀}
    (hπ₀ : ∀ j, 0 < π₀ j) (hW_sum : ∀ r : I₀, ∑ j, W₀ j r = 0)
    (hW_inj : Function.Injective W₀.mulVec) (hm : m ≠ 0) :
    dpdDivergenceScale 0 0 π₀ W₀ m = 1 := by
  let J₀ := dpdInfoMatrix 0 π₀ W₀
  have hJ₀ : J₀.PosDef := posDef_dpdInfoMatrix 0 hπ₀ hW_inj
  have hK₀ : dpdScoreCovMatrix 0 π₀ W₀ = J₀ := dpdScoreCovMatrix_zero_eq_dpdInfoMatrix hπ₀ hW_sum
  have hs : 0 < ⟪m, J₀⁻¹.toEuclideanLin m⟫ := inner_inv_pos_of_posDef hJ₀ hm
  have hJJinv : J₀ * J₀⁻¹ = 1 := Matrix.mul_nonsing_inv J₀ (J₀.isUnit_iff_isUnit_det.mp hJ₀.isUnit)
  have hJ_Jinv_m : J₀.toEuclideanLin (J₀⁻¹.toEuclideanLin m) = m := by
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hJJinv]; simp
  have hJQ : ⟪dpdConstraintQ J₀ m, J₀.toEuclideanLin (dpdConstraintQ J₀ m)⟫ =
      (⟪m, J₀⁻¹.toEuclideanLin m⟫)⁻¹ := by
    rw [dpdConstraintQ_def, map_smul, hJ_Jinv_m, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (J₀⁻¹.toEuclideanLin m) m]
    field_simp [hs.ne']
  rw [dpdDivergenceScale_def]; dsimp only
  change (1 + 0) * ⟪dpdConstraintQ J₀ m, J₀.toEuclideanLin (dpdConstraintQ J₀ m)⟫ *
    ⟪J₀⁻¹.toEuclideanLin m,
      (dpdScoreCovMatrix 0 π₀ W₀).toEuclideanLin (J₀⁻¹.toEuclideanLin m)⟫ = 1
  rw [hK₀, hJ_Jinv_m, hJQ, real_inner_comm m (J₀⁻¹.toEuclideanLin m), add_zero, one_mul,
    inv_mul_cancel₀ (real_inner_comm m (J₀⁻¹.toEuclideanLin m) ▸ hs.ne')]

end TestStatistics

/-! ### 2. Consistency, Bahadur Linearizations, and Asymptotic Normality -/

section Asymptotics

variable {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
  {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {counts : (N : ℕ) → Ω N → ι → ℕ}
  {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
  {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀}
  {p₀ : Convexity.StdSimplex ℝ≥0 ι}

omit [DecidableEq ι] [Fintype I₀] [DecidableEq I₀] in
private lemma tendsto_measureReal_pow_norm_littleO
    {E : Type*} [NormedAddCommGroup E]
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N))
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j) (k : ℕ)
    {R : (ι → ℝ) → E} {scale : ℕ → ℝ}
    (hscale : ∀ N : ℕ, 0 ≤ scale N ∧ scale N = Real.sqrt (N : ℝ) ^ k)
    (hR : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ pHat : ι → ℝ,
      ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ < δ →
        ‖R pHat‖ ≤ η * ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ ^ k)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ scale N *
      ‖R (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)‖}) atTop (𝓝 0) := by
  classical
  have hclt := tendstoInDistribution_sqrt_smul_multinomialEmpiricalProb_sub hcounts
  rw [Metric.tendsto_nhds]; intro γ hγ
  obtain ⟨K, hK1, hK_ev⟩ := hclt.exists_eventually_measureReal_norm_ge_lt (half_pos hγ)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨δ, hδ_pos, hδ⟩ := hR (ε / (2 * K ^ k)) (by positivity)
  have hwlln := (tendsto_measureReal_norm_multinomialEmpiricalProb_sub_ge hcounts hδ_pos).eventually
    (gt_mem_nhds (half_pos hγ))
  filter_upwards [hK_ev, hwlln] with N hKN hδN
  have hπ_eq : multinomialSimplexVec p₀ = WithLp.toLp 2 (π θ₀) := by ext j; simp [hp₀ j]
  let S₁ : Set (Ω N) :=
    {ω | δ ≤ ‖multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p₀‖}
  let S₂ : Set (Ω N) := {ω | K ≤ ‖Real.sqrt (N : ℝ) •
    (multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p₀)‖}
  have hsub : {ω : Ω N | ε ≤ scale N *
      ‖R (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)‖} ⊆ S₁ ∪ S₂ := by
    intro ω hω; by_contra hnot
    simp only [S₁, S₂, mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hRle := hδ (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)
      (by simpa only [hπ_eq] using h1)
    have hpow_le : (Real.sqrt (N : ℝ) *
        ‖multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p₀‖) ^ k ≤ K ^ k :=
      pow_le_pow_left₀ (by positivity) (by
        simpa only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h2.le) k
    have hbound : scale N * ‖R (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)‖ < ε := by
      calc scale N * ‖R (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)‖
            ≤ scale N * ((ε / (2 * K ^ k)) *
                ‖multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p₀‖ ^ k) := by
              refine mul_le_mul_of_nonneg_left ?_ (hscale N).1
              simpa only [hπ_eq] using hRle
        _ = (ε / (2 * K ^ k)) * (Real.sqrt (N : ℝ) *
              ‖multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p₀‖) ^ k := by
              rw [(hscale N).2, mul_pow]; ring
        _ ≤ (ε / (2 * K ^ k)) * K ^ k := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = ε / 2 := by field_simp [pow_ne_zero k hK_pos.ne']
        _ < ε := half_lt_self hε
    exact not_le_of_gt hbound hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hm1 := measureReal_mono (μ := P N) hsub
  have hm2 := measureReal_union_le (μ := P N) S₁ S₂
  linarith

omit [DecidableEq ι] [Fintype I₀] [DecidableEq I₀] in
private lemma tendsto_measureReal_dist_ge_of_tendsto_nhds
    {E : Type*} [PseudoMetricSpace E]
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N))
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j) {T : (ι → ℝ) → E} {y₀ : E}
    (hT : Tendsto T (𝓝 (π θ₀)) (𝓝 y₀)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ dist (T (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)) y₀}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hT ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_norm_multinomialEmpiricalProb_sub_ge hcounts hδ_pos)
  by_contra hlt; rw [Set.mem_ofPred_eq, not_le] at hlt
  have hpi : dist (fun j ↦ multinomialEmpiricalProb N (counts N ω) j) (π θ₀) < δ :=
    (dist_pi_lt_iff hδ_pos).mpr fun j ↦ by
      have hle : |multinomialEmpiricalProb N (counts N ω) j - multinomialSimplexVec p₀ j| ≤
          ‖multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p₀‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p₀) j
      have hcoord : |multinomialEmpiricalProb N (counts N ω) j - π θ₀ j| < δ := by
        simpa only [multinomialSimplexVec_apply, hp₀ j] using hle.trans_lt hlt
      simpa only [Real.dist_eq] using hcoord
  exact not_le_of_gt (hδ hpi) hω

private lemma tendstoInDistribution_linear_score_clt
    {κ : Type*} [Fintype κ] [DecidableEq κ] (β : ℝ) (B : Matrix κ I₀ ℝ)
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ)
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N)) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ B.toEuclideanLin (Real.sqrt (N : ℝ) •
        dpdScoreVec β (π θ₀) (W θ₀) (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)))
      atTop (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) P
      (multivariateGaussian 0 (B * dpdScoreCovMatrix β (π θ₀) (W θ₀) * B.transpose)) := by
  have hp_eq : (fun j : ι ↦ (p₀.weights j : ℝ)) = π θ₀ := funext hp₀
  have hscore := tendstoInDistribution_sqrt_smul_dpdScoreVec β (W θ₀) hcounts
    (fun j ↦ hp₀ j ▸ hreg.pos hθ₀ j)
  rw [hp_eq] at hscore
  let T : EuclideanSpace ℝ I₀ →L[ℝ] EuclideanSpace ℝ κ :=
    LinearMap.toContinuousLinearMap B.toEuclideanLin
  have hcomp := hscore.continuous_comp T.continuous
  have hK_psd := (hreg.posDef_dpdScoreCovMatrix β hθ₀).posSemidef
  have hmap : (multivariateGaussian 0 (dpdScoreCovMatrix β (π θ₀) (W θ₀))).map (T ∘ id) =
      multivariateGaussian 0 (B * dpdScoreCovMatrix β (π θ₀) (W θ₀) * B.transpose) := by
    rw [show (T ∘ id) = fun z : EuclideanSpace ℝ I₀ ↦ B.toEuclideanLin z + 0 by
      ext z k; dsimp [T]; rw [add_zero],
      TauCeti.Probability.map_affine_multivariateGaussian 0 hK_psd B 0, map_zero, add_zero]
  have hpm : (⟨(multivariateGaussian 0 (dpdScoreCovMatrix β (π θ₀) (W θ₀))).map (T ∘ id),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ κ)) =
      ⟨(multivariateGaussian 0 (B * dpdScoreCovMatrix β (π θ₀) (W θ₀) * B.transpose)).map id,
        inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap.trans Measure.map_id.symm)
  exact ⟨hcomp.forall_aemeasurable, aemeasurable_id, hpm ▸ hcomp.tendsto⟩

omit [DecidableEq ι] in
/-- **Consistency in probability of the unconstrained MDPDE**. -/
theorem tendsto_measureReal_norm_multinomialMDPDE_sub_ge
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {β : ℝ} (hβ : 0 ≤ β)
    (θ_def : EuclideanSpace ℝ I₀) (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖multinomialMDPDE Θ θ_def β π
      (fun j ↦ multinomialEmpiricalProb N (counts N ω) j) - θ₀‖}) atTop (𝓝 0) := by
  simpa only [dist_eq_norm] using tendsto_measureReal_dist_ge_of_tendsto_nhds hcounts hp₀
    (exists_isMinOn_and_tendsto_multinomialMDPDE hreg hθ₀ hβ θ_def).2 hε

omit [DecidableEq ι] in
/-- **Consistency in probability of the linearly restricted MDPDE**. -/
theorem tendsto_measureReal_norm_multinomialRestrictedMDPDE_sub_ge
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {m : EuclideanSpace ℝ I₀} {d β : ℝ}
    (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀)
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖multinomialRestrictedMDPDE Θ θ_def β m d π
      (fun j ↦ multinomialEmpiricalProb N (counts N ω) j) - θ₀‖}) atTop (𝓝 0) := by
  simpa only [dist_eq_norm] using tendsto_measureReal_dist_ge_of_tendsto_nhds hcounts hp₀
    (exists_isMinOn_and_tendsto_multinomialRestrictedMDPDE hreg hθ₀ hnull hβ θ_def).2 hε

/-- **Bahadur expansion in probability of the unconstrained MDPDE**:
`√N • (θHat_N - θ₀) - J_β(θ₀)⁻¹ √N U_{β, N}(θ₀) → 0` in `(P N).real`-probability. -/
theorem tendsto_measureReal_bahadur_multinomialMDPDE
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {β : ℝ} (hβ : 0 ≤ β)
    (θ_def : EuclideanSpace ℝ I₀) (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖Real.sqrt (N : ℝ) •
        (multinomialMDPDE Θ θ_def β π (fun j ↦ multinomialEmpiricalProb N (counts N ω) j) - θ₀) -
      (dpdInfoMatrix β (π θ₀) (W θ₀))⁻¹.toEuclideanLin (Real.sqrt (N : ℝ) •
        dpdScoreVec β (π θ₀) (W θ₀) (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))‖})
      atTop (𝓝 0) := by
  have h := tendsto_measureReal_pow_norm_littleO hcounts hp₀ 1
    (scale := fun N ↦ Real.sqrt (N : ℝ)) (fun _ ↦ ⟨Real.sqrt_nonneg _, (pow_one _).symm⟩)
    (R := fun pHat ↦ (multinomialMDPDE Θ θ_def β π pHat - θ₀) -
      (dpdInfoMatrix β (π θ₀) (W θ₀))⁻¹.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat))
    (fun η hη ↦ by
      obtain ⟨_, δ, hδ_pos, hδ⟩ := exists_norm_multinomialMDPDE_sub_linear_le hreg hθ₀ hβ θ_def hη
      exact ⟨δ, hδ_pos, fun pHat hp ↦ by simpa only [pow_one] using (hδ pHat hp).2⟩) hε
  refine h.congr fun N ↦ congrArg ((P N).real) ?_
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- **Bahadur expansion in probability of the linearly restricted MDPDE**:
`√N • (θTilde_N - θ₀) - P_β(θ₀) √N U_{β, N}(θ₀) → 0` in `(P N).real`-probability. -/
theorem tendsto_measureReal_bahadur_multinomialRestrictedMDPDE
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {m : EuclideanSpace ℝ I₀} {d β : ℝ}
    (hm : m ≠ 0) (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀)
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖Real.sqrt (N : ℝ) •
        (multinomialRestrictedMDPDE Θ θ_def β m d π
          (fun j ↦ multinomialEmpiricalProb N (counts N ω) j) - θ₀) -
      (dpdConstraintP (dpdInfoMatrix β (π θ₀) (W θ₀)) m).toEuclideanLin (Real.sqrt (N : ℝ) •
        dpdScoreVec β (π θ₀) (W θ₀) (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))‖})
      atTop (𝓝 0) := by
  have h := tendsto_measureReal_pow_norm_littleO hcounts hp₀ 1
    (scale := fun N ↦ Real.sqrt (N : ℝ)) (fun _ ↦ ⟨Real.sqrt_nonneg _, (pow_one _).symm⟩)
    (R := fun pHat ↦ (multinomialRestrictedMDPDE Θ θ_def β m d π pHat - θ₀) -
      (dpdConstraintP (dpdInfoMatrix β (π θ₀) (W θ₀)) m).toEuclideanLin
        (dpdScoreVec β (π θ₀) (W θ₀) pHat))
    (fun η hη ↦ by
      obtain ⟨_, δ, hδ_pos, hδ⟩ :=
        exists_norm_multinomialRestrictedMDPDE_sub_linear_le hreg hθ₀ hm hnull hβ θ_def hη
      exact ⟨δ, hδ_pos, fun pHat hp ↦ by simpa only [pow_one] using (hδ pHat hp).2.1⟩) hε
  refine h.congr fun N ↦ congrArg ((P N).real) ?_
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- **Bahadur expansion in probability of the DPD score evaluated at the restricted MDPDE**:
`√N • U_{β, N}(θTilde_N) - ⟪Q_β(θ₀), √N • U_{β, N}(θ₀)⟫ • m → 0` in `(P N).real`-probability. -/
theorem tendsto_measureReal_bahadur_score_at_restrictedMDPDE
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {m : EuclideanSpace ℝ I₀} {d β : ℝ}
    (hm : m ≠ 0) (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀)
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖Real.sqrt (N : ℝ) •
        dpdScoreVec β
          (π (multinomialRestrictedMDPDE Θ θ_def β m d π
            (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)))
          (W (multinomialRestrictedMDPDE Θ θ_def β m d π
            (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)))
          (fun j ↦ multinomialEmpiricalProb N (counts N ω) j) -
      ⟪dpdConstraintQ (dpdInfoMatrix β (π θ₀) (W θ₀)) m, Real.sqrt (N : ℝ) •
        dpdScoreVec β (π θ₀) (W θ₀) (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)⟫ • m‖})
      atTop (𝓝 0) := by
  have h := tendsto_measureReal_pow_norm_littleO hcounts hp₀ 1
    (scale := fun N ↦ Real.sqrt (N : ℝ)) (fun _ ↦ ⟨Real.sqrt_nonneg _, (pow_one _).symm⟩)
    (R := fun pHat ↦ dpdScoreVec β (π (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))
        (W (multinomialRestrictedMDPDE Θ θ_def β m d π pHat)) pHat -
      ⟪dpdConstraintQ (dpdInfoMatrix β (π θ₀) (W θ₀)) m, dpdScoreVec β (π θ₀) (W θ₀) pHat⟫ • m)
    (fun η hη ↦ by
      obtain ⟨_, δ, hδ_pos, hδ⟩ :=
        exists_norm_multinomialRestrictedMDPDE_sub_linear_le hreg hθ₀ hm hnull hβ θ_def hη
      exact ⟨δ, hδ_pos, fun pHat hp ↦ by simpa only [pow_one] using (hδ pHat hp).2.2⟩) hε
  refine h.congr fun N ↦ congrArg ((P N).real) ?_
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [real_inner_smul_right, ← smul_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- **Asymptotic normality of the unconstrained MDPDE**:
`√N • (θHat_N - θ₀) → N(0, J_β(θ₀)⁻¹ K_β(θ₀) J_β(θ₀)⁻¹)` in distribution. -/
theorem tendstoInDistribution_multinomialMDPDE
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {β : ℝ} (hβ : 0 ≤ β)
    (θ_def : EuclideanSpace ℝ I₀) (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N)) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
        (multinomialMDPDE Θ θ_def β π (fun j ↦ multinomialEmpiricalProb N (counts N ω) j) - θ₀))
      atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) P
      (multivariateGaussian 0
        ((dpdInfoMatrix β (π θ₀) (W θ₀))⁻¹ * dpdScoreCovMatrix β (π θ₀) (W θ₀) *
          (dpdInfoMatrix β (π θ₀) (W θ₀))⁻¹)) := by
  have hsymm : (dpdInfoMatrix β (π θ₀) (W θ₀))⁻¹.transpose = (dpdInfoMatrix β (π θ₀) (W θ₀))⁻¹ :=
    Matrix.isHermitian_iff_isSymm.mp (hreg.posDef_dpdInfoMatrix β hθ₀).inv.isHermitian
  have hlin := tendstoInDistribution_linear_score_clt β (dpdInfoMatrix β (π θ₀) (W θ₀))⁻¹
    hreg hθ₀ hp₀ hcounts
  rw [hsymm] at hlin
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin
    (fun N ↦ aemeasurable_comp_multinomialEmpiricalProb (hcounts N).aemeasurable N
      fun pHat ↦ Real.sqrt (N : ℝ) • (multinomialMDPDE Θ θ_def β π pHat - θ₀)) fun ε hε ↦ ?_
  simpa only [dist_eq_norm] using
    tendsto_measureReal_bahadur_multinomialMDPDE hreg hθ₀ hβ θ_def hp₀ hcounts hε

/-- **Asymptotic normality of the linearly restricted MDPDE**:
`√N • (θTilde_N - θ₀) → N(0, dpdRestrictedCov J_β(θ₀) K_β(θ₀) m)` in distribution. -/
theorem tendstoInDistribution_multinomialRestrictedMDPDE
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {m : EuclideanSpace ℝ I₀} {d β : ℝ}
    (hm : m ≠ 0) (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀)
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N)) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
        (multinomialRestrictedMDPDE Θ θ_def β m d π
          (fun j ↦ multinomialEmpiricalProb N (counts N ω) j) - θ₀))
      atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) P
      (multivariateGaussian 0 (dpdRestrictedCov (dpdInfoMatrix β (π θ₀) (W θ₀))
        (dpdScoreCovMatrix β (π θ₀) (W θ₀)) m)) := by
  have hsymm : (dpdConstraintP (dpdInfoMatrix β (π θ₀) (W θ₀)) m).transpose =
      dpdConstraintP (dpdInfoMatrix β (π θ₀) (W θ₀)) m :=
    isSymm_dpdConstraintP (hreg.posDef_dpdInfoMatrix β hθ₀) m
  have hlin := tendstoInDistribution_linear_score_clt β
    (dpdConstraintP (dpdInfoMatrix β (π θ₀) (W θ₀)) m) hreg hθ₀ hp₀ hcounts
  rw [hsymm, ← dpdRestrictedCov_def] at hlin
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin
    (fun N ↦ aemeasurable_comp_multinomialEmpiricalProb (hcounts N).aemeasurable N
      fun pHat ↦ Real.sqrt (N : ℝ) • (multinomialRestrictedMDPDE Θ θ_def β m d π pHat - θ₀))
    fun ε hε ↦ ?_
  simpa only [dist_eq_norm] using
    tendsto_measureReal_bahadur_multinomialRestrictedMDPDE hreg hθ₀ hm hnull hβ θ_def hp₀ hcounts hε

/-- **Asymptotic normality of the DPD score at the restricted MDPDE**:
`√N • U_{β, N}(θTilde_N) → N(0, (⟪Q_β, K_β Q_β⟫) • m mᵀ)` in distribution. -/
theorem tendstoInDistribution_score_at_restrictedMDPDE
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {m : EuclideanSpace ℝ I₀} {d β : ℝ}
    (hm : m ≠ 0) (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀)
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N)) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • dpdScoreVec β
        (π (multinomialRestrictedMDPDE Θ θ_def β m d π
          (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)))
        (W (multinomialRestrictedMDPDE Θ θ_def β m d π
          (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)))
        (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))
      atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) P
      (multivariateGaussian 0
        (⟪dpdConstraintQ (dpdInfoMatrix β (π θ₀) (W θ₀)) m,
          (dpdScoreCovMatrix β (π θ₀) (W θ₀)).toEuclideanLin
            (dpdConstraintQ (dpdInfoMatrix β (π θ₀) (W θ₀)) m)⟫ •
          Matrix.vecMulVec m.ofLp m.ofLp)) := by
  let Q₀ := dpdConstraintQ (dpdInfoMatrix β (π θ₀) (W θ₀)) m
  let K₀ := dpdScoreCovMatrix β (π θ₀) (W θ₀)
  let B : Matrix I₀ I₀ ℝ := Matrix.vecMulVec m.ofLp Q₀.ofLp
  have hB_apply (v : EuclideanSpace ℝ I₀) : B.toEuclideanLin v = ⟪Q₀, v⟫ • m := by
    ext r
    simp only [B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hB_cov :
      B * K₀ * B.transpose = ⟪Q₀, K₀.toEuclideanLin Q₀⟫ • Matrix.vecMulVec m.ofLp m.ofLp := by
    ext r s
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    calc ∑ a, (∑ b, m r * Q₀ b * K₀ b a) * (m s * Q₀ a)
        = (∑ a, (∑ b, K₀ a b * Q₀ b) * Q₀ a) * (m r * m s) := by
          have hKsymm : ∀ a b, K₀ b a = K₀ a b := fun a b ↦
            congr_fun (congr_fun (isSymm_dpdScoreCovMatrix β (π θ₀) (W θ₀)).eq a) b
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [hKsymm a b]; ring
      _ = _ := rfl
  have hlin := tendstoInDistribution_linear_score_clt β B hreg hθ₀ hp₀ hcounts
  rw [hB_cov] at hlin; simp_rw [hB_apply] at hlin
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin
    (fun N ↦ aemeasurable_comp_multinomialEmpiricalProb (hcounts N).aemeasurable N
      fun pHat ↦ Real.sqrt (N : ℝ) • dpdScoreVec β
        (π (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))
        (W (multinomialRestrictedMDPDE Θ θ_def β m d π pHat)) pHat) fun ε hε ↦ ?_
  simpa only [dist_eq_norm] using
    tendsto_measureReal_bahadur_score_at_restrictedMDPDE hreg hθ₀ hm hnull hβ θ_def hp₀ hcounts hε

end Asymptotics

/-! ### 3. Chi-Squared Limit Laws for Rao Score and Two-Parameter DPD Tests -/

section ChiSquaredTests

variable {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
  {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {counts : (N : ℕ) → Ω N → ι → ℕ}
  {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
  {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀}
  {p₀ : Convexity.StdSimplex ℝ≥0 ι}

private lemma continuousAt_dpdConstraintQ_and_denom
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {m : EuclideanSpace ℝ I₀}
    (hm : m ≠ 0) (β : ℝ) :
    ContinuousAt (fun θ ↦ dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m) θ₀ ∧
    ContinuousAt (fun θ ↦ ⟪dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m,
      (dpdScoreCovMatrix β (π θ) (W θ)).toEuclideanLin
        (dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m)⟫) θ₀ := by
  have hW_at (j : ι) (r : I₀) : ContinuousAt (fun θ ↦ W θ j r) θ₀ :=
    (hreg.continuousOn_deriv j r).continuousAt (hreg.isOpen.mem_nhds hθ₀)
  have hpow_at (e : ℝ) (j : ι) : ContinuousAt (fun θ ↦ (π θ j) ^ e) θ₀ :=
    (hreg.continuousAt_apply hθ₀ j).rpow_const (Or.inl (hreg.pos hθ₀ j).ne')
  have hJ_at : ContinuousAt (fun θ ↦ dpdInfoMatrix β (π θ) (W θ)) θ₀ :=
    continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun s ↦ by
      simp_rw [dpdInfoMatrix_apply]
      exact tendsto_finsetSum _ fun j _ ↦ ((hW_at j r).mul (hpow_at (β - 1) j)).mul (hW_at j s)
  have hK_at : ContinuousAt (fun θ ↦ dpdScoreCovMatrix β (π θ) (W θ)) θ₀ :=
    continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun s ↦ by
      simp_rw [dpdScoreCovMatrix_apply]
      refine tendsto_finsetSum _ fun j _ ↦ (tendsto_finsetSum _ fun i _ ↦ (hW_at i r).mul ?_).mul
        (hW_at j s)
      have hdiag : ContinuousAt (fun θ ↦ if i = j then (π θ i) ^ (2 * β - 1) else 0) θ₀ := by
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]; exact hpow_at (2 * β - 1) j
        · simp only [hij, ↓reduceIte]; exact continuousAt_const
      exact hdiag.sub ((hpow_at β i).mul (hpow_at β j))
  have hJinv_at : ContinuousAt (fun θ ↦ (dpdInfoMatrix β (π θ) (W θ))⁻¹) θ₀ :=
    hJ_at.matrix_inv (hreg.posDef_dpdInfoMatrix β hθ₀).det_pos.ne'
  have hJinv_m_at : ContinuousAt
      (fun θ ↦ (dpdInfoMatrix β (π θ) (W θ))⁻¹.toEuclideanLin m) θ₀ := by
    have hcont_lin : Continuous (fun A : Matrix I₀ I₀ ℝ ↦ A.toEuclideanLin m) := by
      rw [show (fun A : Matrix I₀ I₀ ℝ ↦ A.toEuclideanLin m) = fun A ↦
          ∑ r : I₀, (∑ s : I₀, A r s * m s) • (EuclideanSpace.single r (1 : ℝ)) by
        ext A r; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]]
      exact continuous_finsetSum _ fun r _ ↦
        (continuous_finsetSum _ fun s _ ↦
          ((continuous_apply_apply r s).mul continuous_const)).smul continuous_const
    exact hcont_lin.continuousAt.comp hJinv_at
  have hQ_at : ContinuousAt (fun θ ↦ dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m) θ₀ := by
    simp_rw [dpdConstraintQ_def]
    exact ((continuousAt_const.inner hJinv_m_at).inv₀
      (inner_inv_pos_of_posDef (hreg.posDef_dpdInfoMatrix β hθ₀) hm).ne').smul hJinv_m_at
  refine ⟨hQ_at, ?_⟩
  have hquad_eq (θ : EuclideanSpace ℝ I₀) :
      ⟪dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m,
        (dpdScoreCovMatrix β (π θ) (W θ)).toEuclideanLin
          (dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m)⟫ =
        ∑ r : I₀, ∑ s : I₀, dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m r *
          (dpdScoreCovMatrix β (π θ) (W θ) r s *
            dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m s) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hquad_eq]
  exact tendsto_finsetSum _ fun r _ ↦ tendsto_finsetSum _ fun s _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.continuousAt.comp hQ_at).mul
      (((continuous_apply_apply r s).continuousAt.comp hK_at).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) s).continuous.continuousAt.comp hQ_at)))

private lemma tendstoInDistribution_std_inner_score
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (β : ℝ)
    {u : EuclideanSpace ℝ I₀} (hu : u ≠ 0) (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N)) :
    let K₀ := dpdScoreCovMatrix β (π θ₀) (W θ₀)
    let σ := Real.sqrt ⟪u, K₀.toEuclideanLin u⟫
    0 < ⟪u, K₀.toEuclideanLin u⟫ ∧
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ ⟪u, Real.sqrt (N : ℝ) •
        dpdScoreVec β (π θ₀) (W θ₀) (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)⟫ / σ)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let K₀ := dpdScoreCovMatrix β (π θ₀) (W θ₀)
  have hK₀ : K₀.PosDef := hreg.posDef_dpdScoreCovMatrix β hθ₀
  have hvar_pos : 0 < ⟪u, K₀.toEuclideanLin u⟫ := by
    have heq : ⟪u, K₀.toEuclideanLin u⟫ = u.ofLp ⬝ᵥ K₀.mulVec u.ofLp := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, mul_comm]
    rw [heq]
    simpa only [star_trivial] using hK₀.dotProduct_mulVec_pos fun h0 ↦
      hu (WithLp.ofLp_injective 2 h0)
  let σ := Real.sqrt ⟪u, K₀.toEuclideanLin u⟫
  have hp_eq : (fun j : ι ↦ (p₀.weights j : ℝ)) = π θ₀ := funext hp₀
  have hscore := tendstoInDistribution_sqrt_smul_dpdScoreVec β (W θ₀) hcounts
    (fun j ↦ hp₀ j ▸ hreg.pos hθ₀ j)
  rw [hp_eq] at hscore
  have hproj := hscore.continuous_comp (g := fun z : EuclideanSpace ℝ I₀ ↦ ⟪u, z⟫ / σ)
    ((continuous_const.inner continuous_id).div_const σ)
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ I₀ ↦ ⟪u, z⟫ / σ) (gaussianReal 0 1)
      (multivariateGaussian 0 K₀) := by
    have h1 := hasLaw_inner_right_multivariateGaussian hK₀.posSemidef
      (HasLaw.id (μ := multivariateGaussian 0 K₀)) u
    rw [inner_zero_left] at h1
    have h2 := gaussianReal_div_const h1 σ
    have hlaw_eq : gaussianReal (0 / σ) (NNReal.mk (u.ofLp ⬝ᵥ K₀.mulVec u.ofLp)
        (hK₀.posSemidef.dotProduct_mulVec_nonneg u.ofLp) / NNReal.mk (σ ^ 2) (sq_nonneg σ)) =
        gaussianReal 0 1 := by
      rw [zero_div]
      refine congrArg (gaussianReal 0) (NNReal.coe_injective ?_)
      have heq : u.ofLp ⬝ᵥ K₀.mulVec u.ofLp = ⟪u, K₀.toEuclideanLin u⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, mul_comm]
      change (u.ofLp ⬝ᵥ K₀.mulVec u.ofLp) / σ ^ 2 = 1
      rw [heq, Real.sq_sqrt hvar_pos.le, div_self hvar_pos.ne']
    have h2' : HasLaw (fun ω ↦ ⟪id ω, u⟫ / σ) (gaussianReal 0 1) (multivariateGaussian 0 K₀) :=
      hlaw_eq ▸ h2
    have hcomm : (fun z : EuclideanSpace ℝ I₀ ↦ ⟪u, z⟫ / σ) = fun z ↦ ⟪id z, u⟫ / σ := by
      ext z; dsimp; rw [real_inner_comm]
    rwa [hcomm]
  have hpm : (⟨(multivariateGaussian 0 K₀).map ((fun z ↦ ⟪u, z⟫ / σ) ∘ id), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw.map_eq.trans Measure.map_id.symm)
  exact ⟨hvar_pos, ⟨hproj.forall_aemeasurable, aemeasurable_id, hpm ▸ hproj.tendsto⟩⟩

/-- **Composite-null DPD Rao-type score test $\chi^2_1$ limit theorem**:
`dpdRaoStat N β π W m (θTilde_N) pHat_N` converges in distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_dpdRaoStat
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {m : EuclideanSpace ℝ I₀} {d β : ℝ}
    (hm : m ≠ 0) (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀)
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N)) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ dpdRaoStat N β π W m
        (multinomialRestrictedMDPDE Θ θ_def β m d π
          (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))
        (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))
      atTop (id : ℝ → ℝ) P (chiSquaredMeasure 1) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let J₀ := dpdInfoMatrix β (π θ₀) (W θ₀); let K₀ := dpdScoreCovMatrix β (π θ₀) (W θ₀)
  let Q₀ := dpdConstraintQ J₀ m
  have hJ₀ : J₀.PosDef := hreg.posDef_dpdInfoMatrix β hθ₀
  obtain ⟨hv_pos, hZ⟩ :=
    tendstoInDistribution_std_inner_score hreg hθ₀ β (dpdConstraintQ_ne_zero hJ₀ hm) hp₀ hcounts
  let σ := Real.sqrt ⟪Q₀, K₀.toEuclideanLin Q₀⟫
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  let θT (N : ℕ) (ω : Ω N) := multinomialRestrictedMDPDE Θ θ_def β m d π
    (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)
  let pH (N : ℕ) (ω : Ω N) := fun j ↦ multinomialEmpiricalProb N (counts N ω) j
  let X (N : ℕ) (ω : Ω N) : ℝ :=
    ⟪dpdScoreVec β (π (θT N ω)) (W (θT N ω)) (pH N ω),
      dpdConstraintQ (dpdInfoMatrix β (π (θT N ω)) (W (θT N ω))) m⟫ * Real.sqrt (N : ℝ)
  let X₀ (N : ℕ) (ω : Ω N) : ℝ :=
    ⟪Q₀, Real.sqrt (N : ℝ) • dpdScoreVec β (π θ₀) (W θ₀) (pH N ω)⟫
  let s (N : ℕ) (ω : Ω N) : ℝ :=
    ⟪dpdConstraintQ (dpdInfoMatrix β (π (θT N ω)) (W (θT N ω))) m,
      (dpdScoreCovMatrix β (π (θT N ω)) (W (θT N ω))).toEuclideanLin
        (dpdConstraintQ (dpdInfoMatrix β (π (θT N ω)) (W (θT N ω))) m)⟫
  have hX_diff (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun N ↦ (P N).real {ω | ε ≤ |X N ω - X₀ N ω|}) atTop (𝓝 0) := by
    obtain ⟨hQ_cont, _⟩ := continuousAt_dpdConstraintQ_and_denom hreg hθ₀ hm β
    have hscore_clt :=
      tendstoInDistribution_score_at_restrictedMDPDE hreg hθ₀ hm hnull hβ θ_def hp₀ hcounts
    rw [Metric.tendsto_nhds]; intro γ hγ
    obtain ⟨M, hM1, hM_ev⟩ :=
      hscore_clt.exists_eventually_measureReal_norm_ge_lt (by positivity : 0 < γ / 3)
    have hM_pos : 0 < M := zero_lt_one.trans_le hM1
    let C_Q : ℝ := ‖Q₀‖ + 1; have hCQ_pos : 0 < C_Q := by positivity
    obtain ⟨δ_Q, hδ_Q_pos, hδ_Q⟩ := Metric.continuousAt_iff.mp hQ_cont (ε / (3 * M)) (by positivity)
    have hcons := (tendsto_measureReal_norm_multinomialRestrictedMDPDE_sub_ge hreg hθ₀ hnull hβ
      θ_def hp₀ hcounts hδ_Q_pos).eventually (gt_mem_nhds (by positivity : 0 < γ / 3))
    have hbah := (tendsto_measureReal_bahadur_score_at_restrictedMDPDE hreg hθ₀ hm hnull hβ θ_def
      hp₀ hcounts (by positivity : 0 < ε / (3 * C_Q))).eventually
      (gt_mem_nhds (by positivity : 0 < γ / 3))
    filter_upwards [hM_ev, hcons, hbah] with N hMN hδN hbahN
    have hsub : {ω : Ω N | ε ≤ |X N ω - X₀ N ω|} ⊆
        {ω | δ_Q ≤ ‖θT N ω - θ₀‖} ∪ ({ω | M ≤ ‖Real.sqrt (N : ℝ) •
          dpdScoreVec β (π (θT N ω)) (W (θT N ω)) (pH N ω)‖} ∪
        {ω | ε / (3 * C_Q) ≤ ‖Real.sqrt (N : ℝ) •
          dpdScoreVec β (π (θT N ω)) (W (θT N ω)) (pH N ω) - X₀ N ω • m‖}) := by
      intro ω hω; by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
      obtain ⟨h1, h2, h3⟩ := hnot
      let Un := Real.sqrt (N : ℝ) • dpdScoreVec β (π (θT N ω)) (W (θT N ω)) (pH N ω)
      let Qn := dpdConstraintQ (dpdInfoMatrix β (π (θT N ω)) (W (θT N ω))) m
      have hX_eq : X N ω = ⟪Un, Qn⟫ := by
        dsimp [X, Un, Qn]; rw [real_inner_smul_left]; ring
      have hX₀_eq : X₀ N ω = ⟪X₀ N ω • m, Q₀⟫ := by
        rw [real_inner_smul_left, inner_dpdConstraintQ_eq_one hJ₀ hm, mul_one]
      have hQn_close : ‖Qn - Q₀‖ < ε / (3 * M) := by
        simpa only [dist_eq_norm] using hδ_Q (by rwa [dist_eq_norm])
      have ht1 : |⟪Un, Qn - Q₀⟫| ≤ ε / 3 := (abs_real_inner_le_norm Un (Qn - Q₀)).trans <|
        (mul_le_mul h2.le hQn_close.le (norm_nonneg _) hM_pos.le).trans_eq
          (by field_simp [hM_pos.ne'])
      have hQ_le : ‖Q₀‖ ≤ C_Q := by dsimp [C_Q]; linarith
      have ht2 : |⟪Un - X₀ N ω • m, Q₀⟫| ≤ ε / 3 := (abs_real_inner_le_norm _ Q₀).trans <|
        (mul_le_mul h3.le hQ_le (norm_nonneg _) (by positivity)).trans_eq
          (by field_simp [hCQ_pos.ne'])
      have hlt : |X N ω - X₀ N ω| < ε := by
        have hdecomp : X N ω - X₀ N ω = ⟪Un, Qn - Q₀⟫ + ⟪Un - X₀ N ω • m, Q₀⟫ := by
          calc X N ω - X₀ N ω = ⟪Un, Qn⟫ - ⟪X₀ N ω • m, Q₀⟫ := by rw [hX_eq, ← hX₀_eq]
            _ = ⟪Un, Qn - Q₀⟫ + ⟪Un - X₀ N ω • m, Q₀⟫ := by
              rw [inner_sub_right, inner_sub_left]; ring
        rw [hdecomp]
        linarith [abs_add_le ⟪Un, Qn - Q₀⟫ ⟪Un - X₀ N ω • m, Q₀⟫]
      exact not_le_of_gt hlt hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    let A₁ : Set (Ω N) := {ω | δ_Q ≤ ‖θT N ω - θ₀‖}
    let A₂ : Set (Ω N) := {ω | M ≤ ‖Real.sqrt (N : ℝ) •
      dpdScoreVec β (π (θT N ω)) (W (θT N ω)) (pH N ω)‖}
    let A₃ : Set (Ω N) := {ω | ε / (3 * C_Q) ≤ ‖Real.sqrt (N : ℝ) •
      dpdScoreVec β (π (θT N ω)) (W (θT N ω)) (pH N ω) - X₀ N ω • m‖}
    have hm1 : (P N).real {ω | ε ≤ |X N ω - X₀ N ω|} ≤ (P N).real (A₁ ∪ (A₂ ∪ A₃)) :=
      measureReal_mono hsub
    have hm2 := measureReal_union_le (μ := P N) A₁ (A₂ ∪ A₃)
    have hm3 := measureReal_union_le (μ := P N) A₂ A₃
    linarith
  have hX₀_dist : TendstoInDistribution X₀ atTop (fun z : ℝ ↦ σ * z) P (gaussianReal 0 1) := by
    have h := hZ.continuous_comp (g := fun z : ℝ ↦ σ * z) (continuous_const.mul continuous_id)
    have hpt : (fun (N : ℕ) ↦ (fun z : ℝ ↦ σ * z) ∘ fun ω ↦ ⟪Q₀, Real.sqrt (N : ℝ) •
        dpdScoreVec β (π θ₀) (W θ₀) (pH N ω)⟫ / σ) = X₀ := by
      ext N ω; exact mul_div_cancel₀ _ hσ_pos.ne'
    have hlim : (fun z : ℝ ↦ σ * z) ∘ id = fun z : ℝ ↦ σ * z := rfl
    exact ⟨hpt ▸ h.forall_aemeasurable, hlim ▸ h.aemeasurable_limit, hpt ▸ h.tendsto⟩
  have hX_dist : TendstoInDistribution X atTop (fun z : ℝ ↦ σ * z) P (gaussianReal 0 1) :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hX₀_dist
      (fun N ↦ aemeasurable_comp_multinomialEmpiricalProb (hcounts N).aemeasurable N
        fun pHat ↦ ⟪dpdScoreVec β (π (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))
          (W (multinomialRestrictedMDPDE Θ θ_def β m d π pHat)) pHat,
          dpdConstraintQ (dpdInfoMatrix β (π (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))
            (W (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))) m⟫ * Real.sqrt (N : ℝ))
      fun ε hε ↦ by simpa only [Real.dist_eq] using hX_diff ε hε
  have hs_cons (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun N ↦ (P N).real {ω | ε ≤ |s N ω - ⟪Q₀, K₀.toEuclideanLin Q₀⟫|}) atTop (𝓝 0) := by
    have ht_comp := (continuousAt_dpdConstraintQ_and_denom hreg hθ₀ hm β).2.tendsto.comp
      (exists_isMinOn_and_tendsto_multinomialRestrictedMDPDE hreg hθ₀ hnull hβ θ_def).2
    have h := tendsto_measureReal_dist_ge_of_tendsto_nhds hcounts hp₀ ht_comp hε
    exact h.congr fun N ↦ congrArg ((P N).real) (by ext ω; simp [Real.dist_eq, s, θT, J₀, K₀, Q₀])
  have hdiv := (hX_dist.continuous_comp (g := fun x : ℝ ↦ x ^ 2)
    (continuous_pow 2)).div_of_tendsto_measure_abs_sub_ge hv_pos.ne'
    (fun N ↦ aemeasurable_comp_multinomialEmpiricalProb (hcounts N).aemeasurable N
      fun pHat ↦ ⟪dpdConstraintQ (dpdInfoMatrix β (π (multinomialRestrictedMDPDE Θ θ_def β m d π
        pHat)) (W (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))) m,
        (dpdScoreCovMatrix β (π (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))
          (W (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))).toEuclideanLin
          (dpdConstraintQ (dpdInfoMatrix β (π (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))
            (W (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))) m)⟫)
    hs_cons
  have hstat_eq : (fun (N : ℕ) ω ↦ dpdRaoStat N β π W m (θT N ω) (pH N ω)) =
      fun N ω ↦ ((fun x : ℝ ↦ x ^ 2) ∘ X N) ω / s N ω := by
    ext N ω; simp only [dpdRaoStat_def, X, s, Function.comp_apply]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), real_inner_comm
      (dpdConstraintQ (dpdInfoMatrix β (π (θT N ω)) (W (θT N ω))) m)]; ring
  have hlim_eq : (fun ω' : ℝ ↦ ((fun x : ℝ ↦ x ^ 2) ∘ fun z : ℝ ↦ σ * z) ω' /
      ⟪Q₀, K₀.toEuclideanLin Q₀⟫) = fun z : ℝ ↦ z ^ 2 := by
    ext z; simp only [Function.comp_apply, mul_pow]
    have hsq : σ ^ 2 = ⟪Q₀, K₀.toEuclideanLin Q₀⟫ := Real.sq_sqrt hv_pos.le
    have hpos' : 0 < ⟪Q₀, K₀.toEuclideanLin Q₀⟫ := hv_pos
    rw [hsq]; field_simp [hpos'.ne']
  rw [hstat_eq]
  have hmap_eq : (gaussianReal 0 1).map (fun ω' : ℝ ↦ ((fun x : ℝ ↦ x ^ 2) ∘ fun z : ℝ ↦ σ * z) ω' /
      ⟪Q₀, K₀.toEuclideanLin Q₀⟫) = (chiSquaredMeasure 1).map id := by
    rw [hlim_eq, gaussianReal_map_sq, Measure.map_id]
  have hpm : (⟨(gaussianReal 0 1).map (fun ω' : ℝ ↦ ((fun x : ℝ ↦ x ^ 2) ∘ fun z : ℝ ↦ σ * z) ω' /
        ⟪Q₀, K₀.toEuclideanLin Q₀⟫), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(chiSquaredMeasure 1).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap_eq
  exact ⟨hdiv.forall_aemeasurable, aemeasurable_id, hpm ▸ hdiv.tendsto⟩

/-- **Upper-tail quantile calibration for the composite-null DPD Rao test**: for every `α ∈ (0, 1)`,
`(P N).real {ω | (chiSquaredMeasure 1).quantile (1 - α) < dpdRaoStat ...} → α`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_dpdRaoStat
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {m : EuclideanSpace ℝ I₀} {d β α : ℝ}
    (hm : m ≠ 0) (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (hα₀ : 0 < α) (hα₁ : α < 1)
    (θ_def : EuclideanSpace ℝ I₀) (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N)) :
    Tendsto (fun N ↦ (P N).real {ω | (chiSquaredMeasure 1).quantile (1 - α) <
      dpdRaoStat N β π W m
        (multinomialRestrictedMDPDE Θ θ_def β m d π
          (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))
        (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)}) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  exact tendsto_measureReal_gt_chiSquaredQuantile zero_lt_one hα₀ hα₁
    (tendstoInDistribution_dpdRaoStat hreg hθ₀ hm hnull hβ θ_def hp₀ hcounts) HasLaw.id

/-- **Simple-null DPD Rao-type score test $\chi^2_p$ limit theorem**:
`dpdSimpleRaoStat N β (π θ₀) (W θ₀) pHat_N → chiSquaredMeasure (Fintype.card I₀)`. -/
theorem tendstoInDistribution_dpdSimpleRaoStat
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (β : ℝ)
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N)) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card I₀)) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ dpdSimpleRaoStat N β (π θ₀) (W θ₀)
        (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))
      atTop (id : ℝ → ℝ) P (chiSquaredMeasure (Fintype.card I₀)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card I₀)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  let K₀ := dpdScoreCovMatrix β (π θ₀) (W θ₀)
  have hK₀ : K₀.PosDef := hreg.posDef_dpdScoreCovMatrix β hθ₀
  have hp_eq : (fun j : ι ↦ (p₀.weights j : ℝ)) = π θ₀ := funext hp₀
  have hscore := tendstoInDistribution_sqrt_smul_dpdScoreVec β (W θ₀) hcounts
    (fun j ↦ hp₀ j ▸ hreg.pos hθ₀ j)
  rw [hp_eq] at hscore
  have hcont_mah : Continuous (mahalanobisForm K₀) := by
    have heq : mahalanobisForm K₀ = fun z : EuclideanSpace ℝ I₀ ↦
        ‖((CFC.sqrt K₀)⁻¹).toEuclideanLin z‖ ^ 2 :=
      funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hK₀)
    rw [heq]; fun_prop
  have hcomp := hscore.continuous_comp hcont_mah
  have hstat_eq : (fun (N : ℕ) ω ↦ dpdSimpleRaoStat N β (π θ₀) (W θ₀)
        (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)) =
      fun (N : ℕ) ω ↦ mahalanobisForm K₀ (Real.sqrt (N : ℝ) •
        dpdScoreVec β (π θ₀) (W θ₀) (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)) := by
    ext N ω
    rw [dpdSimpleRaoStat_def, mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hpm : (⟨(multivariateGaussian 0 K₀).map (mahalanobisForm K₀ ∘ id), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(chiSquaredMeasure (Fintype.card I₀)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective
      ((map_mahalanobisForm_multivariateGaussian_zero hK₀).trans Measure.map_id.symm)
  rw [hstat_eq]
  exact ⟨hcomp.forall_aemeasurable, aemeasurable_id, hpm ▸ hcomp.tendsto⟩

/-- **Upper-tail quantile calibration for the simple-null DPD Rao test**: when
`0 < Fintype.card I₀` and `α ∈ (0, 1)`,
`(P N).real {ω | (chiSquaredMeasure |I₀|).quantile (1 - α) < dpdSimpleRaoStat ...} → α`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_dpdSimpleRaoStat
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (β : ℝ) {α : ℝ}
    (hI₀ : 0 < Fintype.card I₀) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N)) :
    Tendsto (fun N ↦ (P N).real {ω | (chiSquaredMeasure (Fintype.card I₀)).quantile (1 - α) <
      dpdSimpleRaoStat N β (π θ₀) (W θ₀)
        (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)}) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card I₀)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  exact tendsto_measureReal_gt_chiSquaredQuantile (Nat.cast_pos.mpr hI₀) hα₀ hα₁
    (tendstoInDistribution_dpdSimpleRaoStat hreg hθ₀ β hp₀ hcounts) HasLaw.id

/-- **Two-parameter DPD test statistic scaled $\chi^2_1$ limit theorem**: for `0 ≤ β`, `0 ≤ τ`,
`m ≠ 0`, and `⟪m, θ₀⟫ - d = 0`, `dpdDivergenceTestStat N τ π θHat_N θTilde_N` converges in
distribution to `(chiSquaredMeasure 1).map (dpdDivergenceScale τ β (π θ₀) (W θ₀) m * ·)`. -/
theorem tendstoInDistribution_dpdDivergenceTestStat
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) {m : EuclideanSpace ℝ I₀} {d β τ : ℝ}
    (hm : m ≠ 0) (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (hτ : 0 ≤ τ)
    (θ_def : EuclideanSpace ℝ I₀) (hp₀ : ∀ j, (p₀.weights j : ℝ) = π θ₀ j)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p₀) (P N)) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ dpdDivergenceTestStat N τ π
        (multinomialMDPDE Θ θ_def β π (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))
        (multinomialRestrictedMDPDE Θ θ_def β m d π
          (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)))
      atTop (id : ℝ → ℝ) P
      ((chiSquaredMeasure 1).map (dpdDivergenceScale τ β (π θ₀) (W θ₀) m * ·)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let Jβ := dpdInfoMatrix β (π θ₀) (W θ₀); let Jτ := dpdInfoMatrix τ (π θ₀) (W θ₀)
  let Kβ := dpdScoreCovMatrix β (π θ₀) (W θ₀)
  let Qβ := dpdConstraintQ Jβ m; let Pβ := dpdConstraintP Jβ m
  have hJβ : Jβ.PosDef := hreg.posDef_dpdInfoMatrix β hθ₀
  let u₀ : EuclideanSpace ℝ I₀ := Jβ⁻¹.toEuclideanLin m
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hpos := inner_inv_pos_of_posDef hJβ hm
    change 0 < ⟪m, u₀⟫ at hpos; rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨hv_pos, hZ⟩ := tendstoInDistribution_std_inner_score hreg hθ₀ β hu₀_ne hp₀ hcounts
  have hdiff_lin (v : EuclideanSpace ℝ I₀) :
      Jβ⁻¹.toEuclideanLin v - Pβ.toEuclideanLin v = ⟪u₀, v⟫ • Qβ := by
    have hsymm : Jβ⁻¹.transpose = Jβ⁻¹ := Matrix.isHermitian_iff_isSymm.mp hJβ.inv.isHermitian
    ext r
    simp only [Pβ, dpdConstraintP_def, Matrix.toLpLin_apply, Matrix.sub_mulVec, Pi.sub_apply,
      PiLp.sub_apply, sub_sub_cancel, PiLp.smul_apply, smul_eq_mul, hsymm, Matrix.mulVec,
      dotProduct, Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u₀]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hquad_Jτ (c : ℝ) :
      (1 + τ) * ∑ j : ι, (π θ₀ j) ^ (τ - 1) * (c * (W θ₀).mulVec Qβ.ofLp j) ^ 2 =
        (1 + τ) * ⟪Qβ, Jτ.toEuclideanLin Qβ⟫ * c ^ 2 := by
    have hsum_eq : ∑ j : ι, (π θ₀ j) ^ (τ - 1) * ((W θ₀).mulVec Qβ.ofLp j) ^ 2 =
        ⟪Qβ, Jτ.toEuclideanLin Qβ⟫ := by
      have hrhs : ⟪Qβ, Jτ.toEuclideanLin Qβ⟫ = ∑ r : I₀,
          (∑ s : I₀, (∑ j : ι, W θ₀ j r * (π θ₀ j) ^ (τ - 1) * W θ₀ j s) * Qβ s) * Qβ r := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [show Jτ r s = ∑ j : ι, W θ₀ j r * (π θ₀ j) ^ (τ - 1) * W θ₀ j s from
          dpdInfoMatrix_apply τ (π θ₀) (W θ₀) r s]
      rw [hrhs]
      simp only [Matrix.mulVec, dotProduct, sq]
      calc ∑ j : ι, (π θ₀ j) ^ (τ - 1) * ((∑ r, W θ₀ j r * Qβ r) * ∑ s, W θ₀ j s * Qβ s)
          = ∑ j : ι, ∑ r : I₀, ∑ s : I₀,
              (W θ₀ j r * (π θ₀ j) ^ (τ - 1) * W θ₀ j s * Qβ s) * Qβ r := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ = ∑ r : I₀, ∑ s : I₀, ∑ j : ι,
              (W θ₀ j r * (π θ₀ j) ^ (τ - 1) * W θ₀ j s * Qβ s) * Qβ r := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
    rw [← hsum_eq, mul_assoc, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  let θH (pHat : ι → ℝ) := multinomialMDPDE Θ θ_def β π pHat
  let θT (pHat : ι → ℝ) := multinomialRestrictedMDPDE Θ θ_def β m d π pHat
  let main (pHat : ι → ℝ) : ℝ :=
    (1 + τ) * ⟪Qβ, Jτ.toEuclideanLin Qβ⟫ * ⟪u₀, dpdScoreVec β (π θ₀) (W θ₀) pHat⟫ ^ 2
  have hdet_o2 (η : ℝ) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ pHat : ι → ℝ,
      ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ < δ →
        |2 * discreteDPD τ (π (θH pHat)) (π (θT pHat)) - main pHat| ≤
          η * ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ ^ 2 := by
    let W₀_clm : EuclideanSpace ℝ I₀ →L[ℝ] EuclideanSpace ℝ ι :=
      LinearMap.toContinuousLinearMap (W θ₀).toEuclideanLin
    let A₀_clm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ I₀ := LinearMap.toContinuousLinearMap
      ((W θ₀).transpose * Matrix.diagonal (fun j ↦ (π θ₀ j) ^ (β - 1))).toEuclideanLin
    obtain ⟨L1, δ_1, hδ_1_pos, h1⟩ :=
      exists_norm_multinomialMDPDE_sub_linear_le hreg hθ₀ hβ θ_def zero_lt_one
    obtain ⟨L2, δ_2, hδ_2_pos, h2⟩ :=
      exists_norm_multinomialRestrictedMDPDE_sub_linear_le hreg hθ₀ hm hnull hβ θ_def zero_lt_one
    let Lmax : ℝ := max (max L1 L2) 0 + 1
    let C_π : ℝ := (‖W₀_clm‖ + 1) * Lmax
    let C_d : ℝ := 2 * C_π + ‖W₀_clm‖ * ‖u₀‖ * ‖A₀_clm‖ * ‖Qβ‖ + 1
    let w_sum : ℝ := ∑ j : ι, (π θ₀ j) ^ (τ - 1)
    have hLmax_pos : 0 < Lmax := by dsimp [Lmax]; linarith [le_max_right (max L1 L2) 0]
    have hCπ_pos : 0 < C_π := by positivity
    have hCd_pos : 0 < C_d := by positivity
    have hw_nn : 0 ≤ w_sum := Finset.sum_nonneg fun j _ ↦
      (Real.rpow_pos_of_pos (hreg.pos hθ₀ j) _).le
    let C_w : ℝ := (1 + τ) * (w_sum + 1)
    have hCw_pos : 0 < C_w := by positivity
    let ε_q : ℝ := η / (8 * C_π ^ 2)
    obtain ⟨δ_q, hδ_q_pos, hquad⟩ :=
      exists_quad_approx_discreteDPD hτ (hreg.pos hθ₀) (by positivity : 0 < ε_q)
    let ε_π : ℝ := min 1 (η / (8 * C_w * C_d * Lmax))
    obtain ⟨δ_f, hδ_f_pos, hf⟩ := Metric.eventually_nhds_iff.mp
      ((hreg.hasFDerivAt_toLp hθ₀).isLittleO.bound (by positivity : 0 < ε_π))
    let ε_b : ℝ := η / (8 * C_w * C_d * (‖W₀_clm‖ + 1))
    obtain ⟨_, δ_b1, hδ_b1_pos, hb1⟩ :=
      exists_norm_multinomialMDPDE_sub_linear_le hreg hθ₀ hβ θ_def (by positivity : 0 < ε_b)
    obtain ⟨_, δ_b2, hδ_b2_pos, hb2⟩ := exists_norm_multinomialRestrictedMDPDE_sub_linear_le
      hreg hθ₀ hm hnull hβ θ_def (by positivity : 0 < ε_b)
    let δ : ℝ := min (min δ_1 δ_2) (min (min δ_b1 δ_b2) (min (δ_f / Lmax) (δ_q / C_π)))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ_1_pos hδ_2_pos) (lt_min
      (lt_min hδ_b1_pos hδ_b2_pos) (lt_min (div_pos hδ_f_pos hLmax_pos) (div_pos hδ_q_pos hCπ_pos)))
    refine ⟨δ, hδ_pos, fun pHat hpHat ↦ ?_⟩
    let Δp : EuclideanSpace ℝ ι := WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)
    have hL1_le : L1 ≤ Lmax := by
      have h1a := le_max_left L1 L2
      have h1b := le_max_left (max L1 L2) 0
      dsimp [Lmax]; linarith
    have hL2_le : L2 ≤ Lmax := by
      have h2a := le_max_right L1 L2
      have h2b := le_max_left (max L1 L2) 0
      dsimp [Lmax]; linarith
    have hθH_le : ‖θH pHat - θ₀‖ ≤ Lmax * ‖Δp‖ :=
      (h1 pHat (hpHat.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1.trans
        (mul_le_mul_of_nonneg_right hL1_le (norm_nonneg _))
    have hθT_le : ‖θT pHat - θ₀‖ ≤ Lmax * ‖Δp‖ :=
      (h2 pHat (hpHat.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).1.trans
        (mul_le_mul_of_nonneg_right hL2_le (norm_nonneg _))
    have hΔp_ltf : ‖Δp‖ < δ_f / Lmax :=
      hpHat.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hθH_f : dist (θH pHat) θ₀ < δ_f := by
      rw [dist_eq_norm]
      exact hθH_le.trans_lt ((mul_lt_mul_of_pos_left hΔp_ltf hLmax_pos).trans_eq
        (mul_div_cancel₀ _ hLmax_pos.ne'))
    have hθT_f : dist (θT pHat) θ₀ < δ_f := by
      rw [dist_eq_norm]
      exact hθT_le.trans_lt ((mul_lt_mul_of_pos_left hΔp_ltf hLmax_pos).trans_eq
        (mul_div_cancel₀ _ hLmax_pos.ne'))
    have hfH := hf hθH_f; have hfT := hf hθT_f
    have hπ_bound {θx : EuclideanSpace ℝ I₀}
        (hfx : ‖WithLp.toLp 2 (π θx) - WithLp.toLp 2 (π θ₀) - W₀_clm (θx - θ₀)‖ ≤
          ε_π * ‖θx - θ₀‖) (hθx : ‖θx - θ₀‖ ≤ Lmax * ‖Δp‖) :
        ‖WithLp.toLp 2 (π θx) - WithLp.toLp 2 (π θ₀)‖ ≤ C_π * ‖Δp‖ := by
      have hde : WithLp.toLp 2 (π θx) - WithLp.toLp 2 (π θ₀) = W₀_clm (θx - θ₀) +
          (WithLp.toLp 2 (π θx) - WithLp.toLp 2 (π θ₀) - W₀_clm (θx - θ₀)) := by abel
      rw [hde]
      have h1' : ‖W₀_clm (θx - θ₀) +
          (WithLp.toLp 2 (π θx) - WithLp.toLp 2 (π θ₀) - W₀_clm (θx - θ₀))‖ ≤
          (‖W₀_clm‖ + 1) * ‖θx - θ₀‖ := by
        calc ‖W₀_clm (θx - θ₀) +
              (WithLp.toLp 2 (π θx) - WithLp.toLp 2 (π θ₀) - W₀_clm (θx - θ₀))‖
            ≤ ‖W₀_clm‖ * ‖θx - θ₀‖ + 1 * ‖θx - θ₀‖ := (norm_add_le _ _).trans
              (add_le_add (W₀_clm.le_opNorm (θx - θ₀))
                (hfx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))))
          _ = (‖W₀_clm‖ + 1) * ‖θx - θ₀‖ := by ring
      exact h1'.trans (by
        dsimp [C_π]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hθx (by positivity))
    have hπH_le := hπ_bound hfH hθH_le; have hπT_le := hπ_bound hfT hθT_le
    have hcoord_lt {v : ι → ℝ} (hv : ‖WithLp.toLp 2 v - WithLp.toLp 2 (π θ₀)‖ ≤ C_π * ‖Δp‖)
        (j : ι) : |v j - π θ₀ j| < δ_q := by
      have hle : |v j - π θ₀ j| ≤ ‖WithLp.toLp 2 v - WithLp.toLp 2 (π θ₀)‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (WithLp.toLp 2 v - WithLp.toLp 2 (π θ₀)) j
      exact (hle.trans hv).trans_lt ((mul_lt_mul_of_pos_left (hpHat.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        hCπ_pos).trans_eq (mul_div_cancel₀ _ hCπ_pos.ne'))
    have hq_err := hquad (π (θH pHat)) (π (θT pHat)) (hcoord_lt hπH_le) (hcoord_lt hπT_le)
    have hsum_sq {v : ι → ℝ} (hv : ‖WithLp.toLp 2 v - WithLp.toLp 2 (π θ₀)‖ ≤ C_π * ‖Δp‖) :
        ∑ j : ι, (v j - π θ₀ j) ^ 2 ≤ (C_π * ‖Δp‖) ^ 2 := by
      have hsq : ‖WithLp.toLp 2 v - WithLp.toLp 2 (π θ₀)‖ ^ 2 ≤ (C_π * ‖Δp‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv 2
      rwa [EuclideanSpace.real_norm_sq_eq] at hsq
    have hstep1 : |2 * discreteDPD τ (π (θH pHat)) (π (θT pHat)) -
        (1 + τ) * ∑ j : ι, (π θ₀ j) ^ (τ - 1) * (π (θH pHat) j - π (θT pHat) j) ^ 2| ≤
        (η / 2) * ‖Δp‖ ^ 2 := by
      rw [show 2 * discreteDPD τ (π (θH pHat)) (π (θT pHat)) -
          (1 + τ) * ∑ j : ι, (π θ₀ j) ^ (τ - 1) * (π (θH pHat) j - π (θT pHat) j) ^ 2 =
          2 * (discreteDPD τ (π (θH pHat)) (π (θT pHat)) -
            ((1 + τ) / 2) * ∑ j : ι, (π θ₀ j) ^ (τ - 1) * (π (θH pHat) j - π (θT pHat) j) ^ 2)
          by ring, abs_mul, abs_of_pos two_pos]
      have hadd : ∑ j : ι, ((π (θH pHat) j - π θ₀ j) ^ 2 + (π (θT pHat) j - π θ₀ j) ^ 2) ≤
          2 * (C_π * ‖Δp‖) ^ 2 := by
        rw [Finset.sum_add_distrib]; linarith [hsum_sq hπH_le, hsum_sq hπT_le]
      exact (mul_le_mul_of_nonneg_left (hq_err.trans
        (mul_le_mul_of_nonneg_left hadd (by positivity))) zero_le_two).trans_eq
        (by dsimp [ε_q]; field_simp [hCπ_pos.ne']; ring)
    let c₀ : ℝ := ⟪u₀, dpdScoreVec β (π θ₀) (W θ₀) pHat⟫
    let v_act : EuclideanSpace ℝ ι := WithLp.toLp 2 (π (θH pHat)) - WithLp.toLp 2 (π (θT pHat))
    let v_lin : EuclideanSpace ℝ ι := c₀ • W₀_clm Qβ
    have hv_diff : ‖v_act - v_lin‖ ≤ (η / (2 * C_w * C_d)) * ‖Δp‖ := by
      have hlin_sub : W₀_clm ((θH pHat - θ₀) - (θT pHat - θ₀)) - v_lin =
          W₀_clm (((θH pHat - θ₀) - Jβ⁻¹.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat)) -
            ((θT pHat - θ₀) - Pβ.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat))) := by
        have h1' : W₀_clm (Jβ⁻¹.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat) -
            Pβ.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat)) = v_lin := by
          rw [hdiff_lin, map_smul]
        rw [← h1', ← map_sub]
        congr 1; abel
      have hdecomp : v_act - v_lin =
          (WithLp.toLp 2 (π (θH pHat)) - WithLp.toLp 2 (π θ₀) - W₀_clm (θH pHat - θ₀)) -
          (WithLp.toLp 2 (π (θT pHat)) - WithLp.toLp 2 (π θ₀) - W₀_clm (θT pHat - θ₀)) +
          (W₀_clm ((θH pHat - θ₀) - (θT pHat - θ₀)) - v_lin) := by
        rw [map_sub (f := W₀_clm) (θH pHat - θ₀) (θT pHat - θ₀)]; dsimp [v_act]; abel
      rw [hdecomp, hlin_sub]
      have hε_π_le : ε_π ≤ η / (8 * C_w * C_d * Lmax) := min_le_right _ _
      have ha1 : ‖WithLp.toLp 2 (π (θH pHat)) - WithLp.toLp 2 (π θ₀) - W₀_clm (θH pHat - θ₀)‖ ≤
          (η / (8 * C_w * C_d)) * ‖Δp‖ :=
        (hfH.trans (mul_le_mul hε_π_le hθH_le (norm_nonneg _) (by positivity))).trans_eq
          (by field_simp [hCw_pos.ne', hCd_pos.ne', hLmax_pos.ne'])
      have ha2 : ‖WithLp.toLp 2 (π (θT pHat)) - WithLp.toLp 2 (π θ₀) - W₀_clm (θT pHat - θ₀)‖ ≤
          (η / (8 * C_w * C_d)) * ‖Δp‖ :=
        (hfT.trans (mul_le_mul hε_π_le hθT_le (norm_nonneg _) (by positivity))).trans_eq
          (by field_simp [hCw_pos.ne', hCd_pos.ne', hLmax_pos.ne'])
      have ha3 : ‖W₀_clm (((θH pHat - θ₀) -
            Jβ⁻¹.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat)) -
          ((θT pHat - θ₀) - Pβ.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat)))‖ ≤
          (η / (4 * C_w * C_d)) * ‖Δp‖ := by
        have hb : ‖((θH pHat - θ₀) - Jβ⁻¹.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat)) -
            ((θT pHat - θ₀) - Pβ.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat))‖ ≤
            2 * ε_b * ‖Δp‖ :=
          ((norm_sub_le _ _).trans (add_le_add
            (hb1 pHat (hpHat.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
              (min_le_left _ _))))).2
            (hb2 pHat (hpHat.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
              (min_le_right _ _))))).2.1)).trans_eq (by dsimp [Δp]; ring)
        have hW_le : ‖W₀_clm‖ ≤ ‖W₀_clm‖ + 1 := by linarith
        have hW_pos : 0 < ‖W₀_clm‖ + 1 := by positivity
        exact ((W₀_clm.le_opNorm _).trans (mul_le_mul hW_le hb (norm_nonneg _)
          hW_pos.le)).trans_eq (by
            dsimp [ε_b]; field_simp [hCw_pos.ne', hCd_pos.ne', hW_pos.ne']; ring)
      let rH := WithLp.toLp 2 (π (θH pHat)) - WithLp.toLp 2 (π θ₀) - W₀_clm (θH pHat - θ₀)
      let rT := WithLp.toLp 2 (π (θT pHat)) - WithLp.toLp 2 (π θ₀) - W₀_clm (θT pHat - θ₀)
      let rB := W₀_clm (((θH pHat - θ₀) -
        Jβ⁻¹.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat)) -
        ((θT pHat - θ₀) - Pβ.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat)))
      calc ‖rH - rT + rB‖ ≤ ‖rH - rT‖ + ‖rB‖ := norm_add_le (rH - rT) rB
        _ ≤ ‖rH‖ + ‖rT‖ + ‖rB‖ := add_le_add (norm_sub_le rH rT) le_rfl
        _ ≤ (η / (8 * C_w * C_d)) * ‖Δp‖ + (η / (8 * C_w * C_d)) * ‖Δp‖ +
              (η / (4 * C_w * C_d)) * ‖Δp‖ := add_le_add (add_le_add ha1 ha2) ha3
        _ = (η / (2 * C_w * C_d)) * ‖Δp‖ := by field_simp [hCw_pos.ne', hCd_pos.ne']; ring
    have hv_sum_le : ‖v_act‖ + ‖v_lin‖ ≤ C_d * ‖Δp‖ := by
      have hv1 : ‖v_act‖ ≤ 2 * C_π * ‖Δp‖ := by
        rw [show v_act = (WithLp.toLp 2 (π (θH pHat)) - WithLp.toLp 2 (π θ₀)) -
          (WithLp.toLp 2 (π (θT pHat)) - WithLp.toLp 2 (π θ₀)) by dsimp [v_act]; abel]
        exact (norm_sub_le _ _).trans ((add_le_add hπH_le hπT_le).trans_eq (by ring))
      have hv2 : ‖v_lin‖ ≤ ‖W₀_clm‖ * ‖u₀‖ * ‖A₀_clm‖ * ‖Qβ‖ * ‖Δp‖ := by
        dsimp [v_lin, c₀]
        rw [norm_smul, Real.norm_eq_abs, dpdScoreVec_eq_toEuclideanLin_sub β (π θ₀) (W θ₀) pHat]
        exact (mul_le_mul ((abs_real_inner_le_norm u₀ (A₀_clm Δp)).trans
          (mul_le_mul_of_nonneg_left (A₀_clm.le_opNorm Δp) (norm_nonneg _))) (W₀_clm.le_opNorm Qβ)
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      dsimp [C_d]; linarith [norm_nonneg Δp]
    have hstep2 : |(1 + τ) * ∑ j : ι, (π θ₀ j) ^ (τ - 1) * (π (θH pHat) j - π (θT pHat) j) ^ 2 -
        main pHat| ≤ (η / 2) * ‖Δp‖ ^ 2 := by
      rw [show main pHat = (1 + τ) * ∑ j : ι, (π θ₀ j) ^ (τ - 1) * (v_lin j) ^ 2 by
        simpa only [main, c₀, v_lin, PiLp.smul_apply, smul_eq_mul, W₀_clm,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply] using (hquad_Jτ c₀).symm,
        ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by linarith : 0 < 1 + τ)]
      have hterm_le (j : ι) : |(π θ₀ j) ^ (τ - 1) * (v_act j) ^ 2 -
          (π θ₀ j) ^ (τ - 1) * (v_lin j) ^ 2| ≤
          (π θ₀ j) ^ (τ - 1) * (‖v_act - v_lin‖ * (‖v_act‖ + ‖v_lin‖)) := by
        rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hreg.pos hθ₀ j) _),
          show (v_act j) ^ 2 - (v_lin j) ^ 2 = (v_act j - v_lin j) * (v_act j + v_lin j) by ring,
          abs_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _))
          (Real.rpow_pos_of_pos (hreg.pos hθ₀ j) _).le
        · simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (v_act - v_lin) j
        · exact (abs_add_le _ _).trans (add_le_add
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v_act j)
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v_lin j))
      have hsum_le : |∑ j : ι, ((π θ₀ j) ^ (τ - 1) * (v_act j) ^ 2 -
          (π θ₀ j) ^ (τ - 1) * (v_lin j) ^ 2)| ≤ w_sum * (‖v_act - v_lin‖ * (‖v_act‖ + ‖v_lin‖)) :=
        by
          calc |∑ j : ι, ((π θ₀ j) ^ (τ - 1) * (v_act j) ^ 2 -
                  (π θ₀ j) ^ (τ - 1) * (v_lin j) ^ 2)|
              ≤ ∑ j : ι, |(π θ₀ j) ^ (τ - 1) * (v_act j) ^ 2 -
                  (π θ₀ j) ^ (τ - 1) * (v_lin j) ^ 2| := Finset.abs_sum_le_sum_abs _ Finset.univ
            _ ≤ ∑ j : ι, (π θ₀ j) ^ (τ - 1) * (‖v_act - v_lin‖ * (‖v_act‖ + ‖v_lin‖)) :=
                Finset.sum_le_sum fun j _ ↦ hterm_le j
            _ = w_sum * (‖v_act - v_lin‖ * (‖v_act‖ + ‖v_lin‖)) :=
                (Finset.sum_mul Finset.univ _ _).symm
      have hw_le : (1 + τ) * w_sum ≤ C_w := by dsimp [C_w]; linarith
      calc (1 + τ) * |∑ j : ι, ((π θ₀ j) ^ (τ - 1) * (v_act j) ^ 2 -
              (π θ₀ j) ^ (τ - 1) * (v_lin j) ^ 2)|
          ≤ (1 + τ) * (w_sum * (((η / (2 * C_w * C_d)) * ‖Δp‖) * (C_d * ‖Δp‖))) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul hv_diff hv_sum_le (by positivity) (by positivity)) hw_nn)) (by linarith)
        _ = ((1 + τ) * w_sum) * (((η / (2 * C_w * C_d)) * ‖Δp‖) * (C_d * ‖Δp‖)) := by ring
        _ ≤ C_w * (((η / (2 * C_w * C_d)) * ‖Δp‖) * (C_d * ‖Δp‖)) :=
            mul_le_mul_of_nonneg_right hw_le (by positivity)
        _ = (η / 2) * ‖Δp‖ ^ 2 := by field_simp [hCw_pos.ne', hCd_pos.ne']
    exact (abs_sub_le _ ((1 + τ) * ∑ j : ι, (π θ₀ j) ^ (τ - 1) *
      (π (θH pHat) j - π (θT pHat) j) ^ 2) _).trans (by linarith)
  have hdiff_prob (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun N ↦ (P N).real {ω | ε ≤ |dpdDivergenceTestStat N τ π
        (θH (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))
        (θT (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)) -
        (N : ℝ) * main (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)|}) atTop (𝓝 0) := by
    have h := tendsto_measureReal_pow_norm_littleO hcounts hp₀ 2 (scale := fun N ↦ (N : ℝ))
      (fun N ↦ ⟨Nat.cast_nonneg N, (Real.sq_sqrt (Nat.cast_nonneg N)).symm⟩)
      (R := fun pHat ↦ 2 * discreteDPD τ (π (θH pHat)) (π (θT pHat)) - main pHat) hdet_o2 hε
    refine h.congr fun N ↦ congrArg ((P N).real) ?_
    ext ω
    let pHat := fun j ↦ multinomialEmpiricalProb N (counts N ω) j
    have hmul : |2 * (N : ℝ) * discreteDPD τ (π (θH pHat)) (π (θT pHat)) - (N : ℝ) * main pHat| =
        (N : ℝ) * |2 * discreteDPD τ (π (θH pHat)) (π (θT pHat)) - main pHat| := by
      rw [show 2 * (N : ℝ) * discreteDPD τ (π (θH pHat)) (π (θT pHat)) - (N : ℝ) * main pHat =
          (N : ℝ) * (2 * discreteDPD τ (π (θH pHat)) (π (θT pHat)) - main pHat) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    simp only [Set.mem_ofPred_eq, dpdDivergenceTestStat_def, Real.norm_eq_abs]
    change ε ≤ (N : ℝ) * |2 * discreteDPD τ (π (θH pHat)) (π (θT pHat)) - main pHat| ↔
      ε ≤ |2 * (N : ℝ) * discreteDPD τ (π (θH pHat)) (π (θT pHat)) - (N : ℝ) * main pHat|
    rw [hmul]
  let c := dpdDivergenceScale τ β (π θ₀) (W θ₀) m
  have hmain_dist := hZ.continuous_comp (g := fun z : ℝ ↦ c * z ^ 2)
    (continuous_const.mul (continuous_pow 2))
  have hmain_eq : (fun (N : ℕ) ω ↦ (N : ℝ) *
      main (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)) =
      fun (N : ℕ) ω ↦ c * (⟪u₀, Real.sqrt (N : ℝ) • dpdScoreVec β (π θ₀) (W θ₀)
        (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)⟫ /
        Real.sqrt ⟪u₀, Kβ.toEuclideanLin u₀⟫) ^ 2 := by
    ext N ω
    dsimp only [main, c, dpdDivergenceScale, Jβ, Jτ, Kβ, Qβ, u₀]
    have hv_pos' : 0 < ⟪(dpdInfoMatrix β (π θ₀) (W θ₀))⁻¹.toEuclideanLin m,
        (dpdScoreCovMatrix β (π θ₀) (W θ₀)).toEuclideanLin
          ((dpdInfoMatrix β (π θ₀) (W θ₀))⁻¹.toEuclideanLin m)⟫ := hv_pos
    rw [div_pow, Real.sq_sqrt hv_pos'.le, real_inner_smul_right, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg N)]
    field_simp [hv_pos'.ne']
  have hlim_map : (gaussianReal 0 1).map ((fun z : ℝ ↦ c * z ^ 2) ∘ id) =
      (chiSquaredMeasure 1).map (c * ·) := by
    have hcomp : (fun z : ℝ ↦ c * z ^ 2) ∘ id = (c * ·) ∘ (fun z : ℝ ↦ z ^ 2) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sq]
  have hpm : (⟨(gaussianReal 0 1).map ((fun z : ℝ ↦ c * z ^ 2) ∘ id), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨((chiSquaredMeasure 1).map (c * ·)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlim_map.trans Measure.map_id.symm)
  have hmain_dist' : TendstoInDistribution
      (fun (N : ℕ) ω ↦ (N : ℝ) * main (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))
      atTop (id : ℝ → ℝ) P ((chiSquaredMeasure 1).map (c * ·)) := by
    rw [hmain_eq]; exact ⟨hmain_dist.forall_aemeasurable, aemeasurable_id, hpm ▸ hmain_dist.tendsto⟩
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hmain_dist'
    (fun N ↦ aemeasurable_comp_multinomialEmpiricalProb (hcounts N).aemeasurable N
      fun pHat ↦ dpdDivergenceTestStat N τ π (multinomialMDPDE Θ θ_def β π pHat)
        (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))
    fun ε hε ↦ by simpa only [Real.dist_eq] using hdiff_prob ε hε

end ChiSquaredTests

/-! ### 4. Concrete 2D Open-Simplex Witness Instantiating `IsRegularMultinomialModel` -/

/-- **Concrete 2D open-simplex witness** (`I₀ = Fin 2`, `ι = Fin 3`): on the open 2-simplex
`Θ = {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0 ∧ 0 < θ 1 ∧ θ 0 + θ 1 < 1}` with
`π θ = ![θ 0, θ 1, 1 - θ 0 - θ 1]`, constant full-column-rank Jacobian `W`, linear constraint
`θ 0 = θ 1` (`m = (1, -1)`, `d = 0`), and interior point `θ₀ = (1/4, 1/4)`, the model satisfies
`IsRegularMultinomialModel Θ π W` and every regularity and null-constraint hypothesis of the
restricted MDPDE asymptotic, Rao test, DPD test, and Gâteaux influence-function theorems. -/
private theorem exists_isRegularMultinomialModel_and_restricted_witness :
    ∃ (Θ : Set (EuclideanSpace ℝ (Fin 2))) (π : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ)
      (W : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 2) ℝ)
      (θ₀ m : EuclideanSpace ℝ (Fin 2)) (d : ℝ),
      IsRegularMultinomialModel Θ π W ∧ θ₀ ∈ Θ ∧ m ≠ 0 ∧ ⟪m, θ₀⟫ - d = 0 ∧
      ∀ β : ℝ, 0 ≤ β →
        (dpdInfoMatrix β (π θ₀) (W θ₀)).PosDef ∧
        (dpdScoreCovMatrix β (π θ₀) (W θ₀)).PosDef ∧
        0 < dpdDivergenceScale β β (π θ₀) (W θ₀) m ∧
        dpdDivergenceScale 0 0 (π θ₀) (W θ₀) m = 1 ∧
        ∀ Δ : Fin 3 → ℝ,
          ⟪m, dpdRestrictedIF β (π θ₀) (W θ₀) m Δ⟫ = 0 ∧
          HasDerivAt
            (fun ε : ℝ ↦ multinomialRestrictedMDPDE Θ θ₀ β m d π
              (fun j ↦ (1 - ε) * π θ₀ j + ε * Δ j))
            (dpdRestrictedIF β (π θ₀) (W θ₀) m Δ) 0 := by
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ θ 0 + θ 1 < 1}
  let π : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ := fun θ j ↦
    match j with | ⟨0, _⟩ => θ 0 | ⟨1, _⟩ => θ 1 | ⟨2, _⟩ => 1 - θ 0 - θ 1
  let W₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun j r ↦
    match j, r with
    | 0, 0 => 1 | 1, 0 => 0 | 2, 0 => -1 | 0, 1 => 0 | 1, 1 => 1 | 2, 1 => -1
  let W : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ W₀
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hopen : IsOpen Θ :=
    (isOpen_lt continuous_const p0.continuous).inter
      ((isOpen_lt continuous_const p1.continuous).inter
        (isOpen_lt (p0.continuous.add p1.continuous) continuous_const))
  have hsimplex : ∀ θ ∈ Θ, (∀ j, 0 < π θ j) ∧ ∑ j, π θ j = 1 := fun θ hθ ↦ by
    refine ⟨fun j ↦ ?_, by rw [Fin.sum_univ_three]; dsimp [π]; ring⟩
    fin_cases j <;> [exact hθ.1; exact hθ.2.1; (dsimp [π]; linarith [hθ.2.2])]
  have hfderiv : ∀ θ ∈ Θ, ∀ j : Fin 3, HasFDerivAt (fun θ' ↦ π θ' j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
        (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin)) θ := fun θ _ j ↦ by
    fin_cases j
    · refine p0.hasFDerivAt.congr_fderiv ?_; ext v
      simp [p0, W, W₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine p1.hasFDerivAt.congr_fderiv ?_; ext v
      simp [p1, W, W₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine (((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ).sub p0.hasFDerivAt).sub
        p1.hasFDerivAt).congr_fderiv ?_; ext v
      simp [p0, p1, W, W₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hinjW : ∀ θ ∈ Θ, Function.Injective (W θ).mulVec := fun _ _ x y hxy ↦ by
    have hx0 := congr_fun hxy 0; have hx1 := congr_fun hxy 1
    simp only [W, W₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at hx0 hx1
    exact funext (Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩)
  have hinjπ : Set.InjOn π Θ := fun x _ y _ hxy ↦ by
    have h0 := congr_fun hxy 0; have h1 := congr_fun hxy 1
    ext i; fin_cases i <;> [exact h0; exact h1]
  have hcoerc : ∀ η : ℝ, 0 < η → ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact K ∧ K ⊆ Θ ∧ ∀ θ ∈ Θ, θ ∉ K → ∃ j : Fin 3, π θ j ≤ η := fun η hη ↦ by
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {θ | η ≤ θ 0 ∧ η ≤ θ 1 ∧ θ 0 + θ 1 ≤ 1 - η}
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_const p0.continuous).inter
        ((isClosed_le continuous_const p1.continuous).inter
          (isClosed_le (p0.continuous.add p1.continuous) continuous_const))
    have hK_sub_ball : K ⊆ Metric.closedBall 0 2 := fun θ hθ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖θ‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [hθ.1, hθ.2.1, hθ.2.2]
      nlinarith [norm_nonneg θ]
    refine ⟨K, (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset hK_closed
      hK_sub_ball, fun θ hθ ↦ ⟨lt_of_lt_of_le hη hθ.1, lt_of_lt_of_le hη hθ.2.1,
        by linarith [hθ.2.2]⟩, fun θ _ hnotK ↦ ?_⟩
    by_contra hnone; push Not at hnone
    exact hnotK ⟨(hnone 0).le, (hnone 1).le, by have h2 := hnone 2; dsimp [π] at h2; linarith⟩
  have hreg : IsRegularMultinomialModel Θ π W :=
    isRegularMultinomialModel_iff.mpr
      ⟨hopen, hsimplex, hfderiv, fun _ _ ↦ continuousOn_const, hinjW, hinjπ, hcoerc⟩
  have hθ₀ : θ₀ ∈ Θ := by
    change 0 < (1 : ℝ) / 4 ∧ 0 < (1 : ℝ) / 4 ∧ (1 : ℝ) / 4 + 1 / 4 < 1
    norm_num
  have hm : m ≠ 0 := fun h0 ↦ by
    simpa [m] using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
  have hnull : ⟪m, θ₀⟫ - 0 = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_two, m, θ₀]
  refine ⟨Θ, π, W, θ₀, m, 0, hreg, hθ₀, hm, hnull, fun β hβ ↦ ?_⟩
  have hJ := hreg.posDef_dpdInfoMatrix β hθ₀
  have hK := hreg.posDef_dpdScoreCovMatrix β hθ₀
  exact ⟨hJ, hK, dpdDivergenceScale_pos hβ hJ hJ hK hm,
    dpdDivergenceScale_zero_zero (hreg.pos hθ₀) (hreg.sum_deriv_eq_zero hθ₀)
      (hreg.mulVec_injective hθ₀) hm,
    fun Δ ↦ ⟨inner_dpdRestrictedIF_eq_zero hJ m Δ,
      hasDerivAt_multinomialRestrictedMDPDE_contamination hreg hθ₀ hm hnull hβ θ₀ Δ⟩⟩

end PaperLib.ProbabilityTheory
