module

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.LinearModel.MultipleOLS

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.InfinitePi

/-!
# Random-Design Consistency, Asymptotic Normality, and Adaptive Weights of Multivariate OLS

Random-design asymptotic theory for the multivariate ordinary least-squares estimator
`ProbabilityTheory.streamOlsEstimate` over a finite predictor index type, combining
`ProbabilityTheory.multipleOlsEstimate`, Etemadi's strong law
(`ProbabilityTheory.strong_law_ae_real`), multivariate Lindeberg--Lévy CLT, random-matrix Slutsky
transfer, and Pólya uniform Gaussian anti-concentration.

## Main declarations

- `streamDesignMatrix`, `streamResponseVec`, `streamOlsEstimate`, `designSecondMomentMatrix`,
  `olsScoreCovMatrix` (`_def`, `_apply`, `_isSymm`, `_posSemidef`).
- `ae_tendsto_inv_mul_gramMatrix_streamDesignMatrix`,
  `ae_tendsto_inv_smul_gramMatrix_streamDesignMatrix`,
  `tendsto_measureReal_inv_mul_gramMatrix_streamDesignMatrix_sub`,
  `ae_eventually_posDef_gramMatrix_streamDesignMatrix`,
  `ae_eventually_isMinOn_olsObjective_iff_eq_streamOlsEstimate`,
  `tendsto_measureReal_not_posDef_gramMatrix_streamDesignMatrix`,
  `ae_tendsto_inv_gramMatrix_streamDesignMatrix`,
  `ae_tendsto_inv_gramMatrix_streamDesignMatrix_apply`,
  `tendsto_measureReal_inv_gramMatrix_streamDesignMatrix_sub`.
- `ae_tendsto_streamOlsEstimate`, `tendsto_measureReal_streamOlsEstimate_sub`,
  `posSemidef_sandwich_olsScoreCovMatrix`, `tendstoInDistribution_sqrt_streamOlsEstimate_sub`,
  `olsScoreCovMatrix_add_noise_eq_smul`, `sandwich_olsScoreCovMatrix_add_noise_eq_smul`,
  `pos_smul_inv_designSecondMomentMatrix_diag`,
  `tendstoInDistribution_sqrt_streamOlsEstimate_sub_homoscedastic`.
- `ae_tendsto_abs_streamOlsEstimate_rpow_neg`,
  `tendsto_measureReal_abs_streamOlsEstimate_rpow_neg`,
  `tendsto_measureReal_streamOlsEstimate_eq_zero_of_ne_zero`,
  `tendstoInDistribution_sqrt_mul_streamOlsEstimate_sub`,
  `tendstoInDistribution_sqrt_mul_streamOlsEstimate_of_eq_zero`,
  `tendsto_measureReal_streamOlsEstimate_eq_zero`,
  `tendsto_measureReal_mul_abs_streamOlsEstimate_rpow_neg_le`.
- `exists_gaussian_asymptoticOls_adaptive_weights_witness`,
  `exists_collinear_design_not_posDef_inconsistent_streamOlsEstimate`.
-/

public section

open Filter Finset Matrix MeasureTheory Set Topology WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Sample Design, Sample OLS Estimator, Second Moment, and Score Covariance -/

section SampleDesignDefs

variable {Ω κ : Type*}

/-- Empirical `n × κ` design matrix from the first `n` observations of `Z : ℕ → Ω → κ → ℝ`. -/
def streamDesignMatrix (Z : ℕ → Ω → κ → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin n) κ ℝ :=
  fun i j ↦ Z i ω j

lemma streamDesignMatrix_def (Z : ℕ → Ω → κ → ℝ) (n : ℕ) (ω : Ω) :
    streamDesignMatrix Z n ω = fun (i : Fin n) j ↦ Z i ω j := by rfl

@[simp, grind =]
lemma streamDesignMatrix_apply (Z : ℕ → Ω → κ → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) (j : κ) :
    streamDesignMatrix Z n ω i j = Z i ω j := by rfl

/-- Empirical `n`-sample response vector from the first `n` observations of `Y : ℕ → Ω → ℝ`. -/
def streamResponseVec (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ := fun i ↦ Y i ω

lemma streamResponseVec_def (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    streamResponseVec Y n ω = fun (i : Fin n) ↦ Y i ω := by rfl

@[simp, grind =]
lemma streamResponseVec_apply (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) :
    streamResponseVec Y n ω i = Y i ω := by rfl

/-- Entry `(j, k)` of `gramMatrix (streamDesignMatrix Z n ω)` as a `Finset.range n` sum. -/
lemma gramMatrix_streamDesignMatrix_apply (Z : ℕ → Ω → κ → ℝ) (n : ℕ) (ω : Ω) (j k : κ) :
    gramMatrix (streamDesignMatrix Z n ω) j k = ∑ i ∈ Finset.range n, Z i ω j * Z i ω k := by
  rw [gramMatrix_apply]
  simp only [streamDesignMatrix_apply]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω j * Z i ω k) n

end SampleDesignDefs

section SampleOlsDefs

variable {Ω κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Sample `n`-observation multivariate OLS estimator
`multipleOlsEstimate (streamDesignMatrix Z n ω) (streamResponseVec Y n ω)`. -/
noncomputable def streamOlsEstimate (Z : ℕ → Ω → κ → ℝ) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    κ → ℝ := multipleOlsEstimate (streamDesignMatrix Z n ω) (streamResponseVec Y n ω)

lemma streamOlsEstimate_def (Z : ℕ → Ω → κ → ℝ) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    streamOlsEstimate Z Y n ω =
      multipleOlsEstimate (streamDesignMatrix Z n ω) (streamResponseVec Y n ω) := by rfl

@[simp, grind =]
lemma streamOlsEstimate_apply (Z : ℕ → Ω → κ → ℝ) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (j : κ) :
    streamOlsEstimate Z Y n ω j = ((gramMatrix (streamDesignMatrix Z n ω))⁻¹ *ᵥ
      ((streamDesignMatrix Z n ω)ᵀ *ᵥ streamResponseVec Y n ω)) j := by
  rw [streamOlsEstimate_def, multipleOlsEstimate_apply]

end SampleOlsDefs

section PopulationMatrixDefs

variable {Ω κ : Type*} [MeasurableSpace Ω]

/-- Population predictor second-moment matrix $\Gamma = \mathbb{E}[Z_0 Z_0^{\mathsf{T}}]$. -/
noncomputable def designSecondMomentMatrix (P : Measure Ω) (Z₀ : Ω → κ → ℝ) : Matrix κ κ ℝ :=
  fun j k ↦ ∫ ω, Z₀ ω j * Z₀ ω k ∂P

lemma designSecondMomentMatrix_def (P : Measure Ω) (Z₀ : Ω → κ → ℝ) :
    designSecondMomentMatrix P Z₀ = fun j k ↦ ∫ ω, Z₀ ω j * Z₀ ω k ∂P := by rfl

@[simp, grind =]
lemma designSecondMomentMatrix_apply (P : Measure Ω) (Z₀ : Ω → κ → ℝ) (j k : κ) :
    designSecondMomentMatrix P Z₀ j k = ∫ ω, Z₀ ω j * Z₀ ω k ∂P := by rfl

/-- The population predictor second-moment matrix `designSecondMomentMatrix P Z₀` is symmetric. -/
theorem designSecondMomentMatrix_isSymm (P : Measure Ω) (Z₀ : Ω → κ → ℝ) :
    (designSecondMomentMatrix P Z₀).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, designSecondMomentMatrix_apply]; congr 1 with ω; ring

/-- Under `L²(P)` coordinates, `designSecondMomentMatrix P Z₀` is positive semidefinite. -/
theorem designSecondMomentMatrix_posSemidef [Finite κ] {P : Measure Ω} {Z₀ : Ω → κ → ℝ}
    (hLp : ∀ j : κ, MemLp (fun ω ↦ Z₀ ω j) 2 P) :
    (designSecondMomentMatrix P Z₀).PosSemidef := by
  cases nonempty_fintype κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (designSecondMomentMatrix_isSymm P Z₀)) fun v ↦ ?_
  have hint (j k : κ) : Integrable (fun ω ↦ v j * v k * (Z₀ ω j * Z₀ ω k)) P :=
    ((hLp j).integrable_mul (hLp k)).const_mul (v j * v k)
  have hquad : star v ⬝ᵥ (designSecondMomentMatrix P Z₀ *ᵥ v) =
      ∫ ω, (∑ j : κ, v j * Z₀ ω j) ^ 2 ∂P := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, designSecondMomentMatrix_apply,
      Finset.mul_sum]
    have hsum : (∑ j : κ, ∑ k : κ, v j * ((∫ ω, Z₀ ω j * Z₀ ω k ∂P) * v k)) =
        ∑ j : κ, ∑ k : κ, ∫ ω, v j * v k * (Z₀ ω j * Z₀ ω k) ∂P :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul]; ring
    rw [hsum, Finset.sum_congr rfl fun j _ ↦
      (integral_finsetSum Finset.univ fun k _ ↦ hint j k).symm,
      ← integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint j k]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; exact integral_nonneg fun _ ↦ sq_nonneg _

end PopulationMatrixDefs

section ScoreCovMatrixDefs

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]

/-- Population OLS score second-moment (Huber--White meat) matrix. -/
noncomputable def olsScoreCovMatrix (P : Measure Ω) (Z₀ : Ω → κ → ℝ) (Y₀ : Ω → ℝ)
    (θ_star : κ → ℝ) : Matrix κ κ ℝ :=
  fun j k ↦ ∫ ω, ((Y₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j) * ((Y₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω k) ∂P

lemma olsScoreCovMatrix_def (P : Measure Ω) (Z₀ : Ω → κ → ℝ) (Y₀ : Ω → ℝ) (θ_star : κ → ℝ) :
    olsScoreCovMatrix P Z₀ Y₀ θ_star = fun j k ↦
      ∫ ω, ((Y₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j) * ((Y₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω k) ∂P := by rfl

@[simp, grind =]
lemma olsScoreCovMatrix_apply (P : Measure Ω) (Z₀ : Ω → κ → ℝ) (Y₀ : Ω → ℝ) (θ_star : κ → ℝ)
    (j k : κ) : olsScoreCovMatrix P Z₀ Y₀ θ_star j k =
      ∫ ω, ((Y₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j) * ((Y₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω k) ∂P := by rfl

/-- The OLS score covariance matrix `olsScoreCovMatrix P Z₀ Y₀ θ_star` is symmetric. -/
theorem olsScoreCovMatrix_isSymm (P : Measure Ω) (Z₀ : Ω → κ → ℝ) (Y₀ : Ω → ℝ)
    (θ_star : κ → ℝ) : (olsScoreCovMatrix P Z₀ Y₀ θ_star).IsSymm := by
  change (designSecondMomentMatrix P (fun ω j ↦ (Y₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j)).IsSymm
  exact designSecondMomentMatrix_isSymm P _

/-- Under `L²(P)` score coordinates, `olsScoreCovMatrix P Z₀ Y₀ θ_star` is positive semidefinite. -/
theorem olsScoreCovMatrix_posSemidef {P : Measure Ω} {Z₀ : Ω → κ → ℝ} {Y₀ : Ω → ℝ}
    {θ_star : κ → ℝ}
    (hLpScore : ∀ j : κ, MemLp (fun ω ↦ (Y₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j) 2 P) :
    (olsScoreCovMatrix P Z₀ Y₀ θ_star).PosSemidef := by
  change (designSecondMomentMatrix P (fun ω j ↦ (Y₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j)).PosSemidef
  exact designSecondMomentMatrix_posSemidef hLpScore

/-- Under `L²(P)` score coordinates, `Γ⁻¹ * Ω_score * Γ⁻¹` is symmetric positive semidefinite. -/
theorem posSemidef_sandwich_olsScoreCovMatrix [DecidableEq κ] {P : Measure Ω} {Z₀ : Ω → κ → ℝ}
    {Y₀ : Ω → ℝ} {θ_star : κ → ℝ}
    (hLpScore : ∀ j : κ, MemLp (fun ω ↦ (Y₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j) 2 P) :
    ((designSecondMomentMatrix P Z₀)⁻¹ * olsScoreCovMatrix P Z₀ Y₀ θ_star *
      (designSecondMomentMatrix P Z₀)⁻¹).PosSemidef := by
  have htr : ((designSecondMomentMatrix P Z₀)⁻¹)ᵀ = (designSecondMomentMatrix P Z₀)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (designSecondMomentMatrix_isSymm P Z₀).eq]
  simpa only [htr] using posSemidef_mul_mul_transpose (olsScoreCovMatrix_posSemidef hLpScore)
    (designSecondMomentMatrix P Z₀)⁻¹

end ScoreCovMatrixDefs

/-! ### 2. Empirical Gram Strong Law, Eventual Positive Definiteness, and Inverse Convergence -/

section GramStrongLawAndInvertibility

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma aemeasurable_gramMatrix_streamDesignMatrix [Finite κ] {Z : ℕ → Ω → κ → ℝ}
    (hZ : ∀ i : ℕ, AEMeasurable (Z i) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ gramMatrix (streamDesignMatrix Z n ω)) P := by
  change AEMeasurable (fun ω (j : κ) (k : κ) ↦ gramMatrix (streamDesignMatrix Z n ω) j k) P
  refine aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_pi_iff.mpr fun k ↦ ?_
  simp_rw [gramMatrix_streamDesignMatrix_apply]
  exact Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦
    ((measurable_pi_apply j).comp_aemeasurable (hZ i)).mul
      ((measurable_pi_apply k).comp_aemeasurable (hZ i))

private lemma aemeasurable_inv_smul_gramMatrix_streamDesignMatrix [Finite κ] {Z : ℕ → Ω → κ → ℝ}
    (hZ : ∀ i : ℕ, AEMeasurable (Z i) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω)) P :=
  (continuous_const_smul (n : ℝ)⁻¹).measurable.comp_aemeasurable
    (aemeasurable_gramMatrix_streamDesignMatrix hZ n)

section GramSLLN

variable [Finite κ]

/-- **Empirical Gram strong law (entrywise form)**: almost surely
`(n : ℝ)⁻¹ * gramMatrix (streamDesignMatrix Z n ω) j k → designSecondMomentMatrix P (Z 0) j k`. -/
theorem ae_tendsto_inv_mul_gramMatrix_streamDesignMatrix {Z : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hLp : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P) :
    ∀ᵐ ω ∂P, ∀ j k : κ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * gramMatrix (streamDesignMatrix Z n ω) j k)
      atTop (𝓝 (designSecondMomentMatrix P (Z 0) j k)) := by
  rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
  let φ : (κ → ℝ) → ℝ := fun z ↦ z j * z k
  have hφ : Measurable φ := (measurable_pi_apply j).mul (measurable_pi_apply k)
  filter_upwards [strong_law_ae_real (fun i ω ↦ φ (Z i ω)) ((hLp j).integrable_mul (hLp k))
    (fun i₁ i₂ hne ↦ (hindep hne).comp hφ hφ) (fun i ↦ (hident i).comp hφ)] with ω hω
  rw [← designSecondMomentMatrix_apply] at hω
  exact hω.congr fun n ↦ by rw [gramMatrix_streamDesignMatrix_apply, div_eq_inv_mul]

/-- **Empirical Gram strong law (matrix form)**: almost surely
`(n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω) → designSecondMomentMatrix P (Z 0)`. -/
theorem ae_tendsto_inv_smul_gramMatrix_streamDesignMatrix {Z : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hLp : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω))
      atTop (𝓝 (designSecondMomentMatrix P (Z 0))) := by
  filter_upwards [ae_tendsto_inv_mul_gramMatrix_streamDesignMatrix hindep hident hLp] with ω hω
  exact tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦ hω j k

/-- **Eventual almost-sure positive definiteness of `gramMatrix (streamDesignMatrix Z n ω)`**. -/
theorem ae_eventually_posDef_gramMatrix_streamDesignMatrix {Z : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef)
    (hLp : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (gramMatrix (streamDesignMatrix Z n ω)).PosDef := by
  cases nonempty_fintype κ
  filter_upwards [ae_tendsto_inv_smul_gramMatrix_streamDesignMatrix hindep hident hLp] with ω hω
  have hherm : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω)).IsHermitian :=
    Eventually.of_forall fun n ↦ Matrix.isHermitian_iff_isSymm.mpr <| by
      rw [Matrix.IsSymm, Matrix.transpose_smul, (gramMatrix_isSymm _).eq]
  filter_upwards [hΓ.eventually_posDef_of_isHermitian hω hherm, eventually_ge_atTop 1]
    with n hn_pos hn1
  have hn_cast : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsmul : (n : ℝ) • ((n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω)) =
      gramMatrix (streamDesignMatrix Z n ω) := by
    rw [smul_smul, mul_inv_cancel₀ hn_cast.ne', one_smul]
  exact hsmul ▸ hn_pos.smul hn_cast

variable [IsProbabilityMeasure P]

/-- **Empirical Gram convergence in probability**: entrywise convergence in `P.real` probability. -/
theorem tendsto_measureReal_inv_mul_gramMatrix_streamDesignMatrix_sub {Z : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hLp : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P)
    (j k : κ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |(n : ℝ)⁻¹ * gramMatrix (streamDesignMatrix Z n ω) j k -
      designSecondMomentMatrix P (Z 0) j k|}) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ * gramMatrix (streamDesignMatrix Z n ω) j k) P := fun n ↦
    Matrix.measurable_apply.comp_aemeasurable <|
      aemeasurable_inv_smul_gramMatrix_streamDesignMatrix (fun i ↦ (hident i).aemeasurable_fst) n
  have hae := (ae_tendsto_inv_mul_gramMatrix_streamDesignMatrix hindep hident hLp).mono
    fun ω hω ↦ hω j k
  simpa only [Real.dist_eq] using tendsto_measureReal_dist_ge_of_tendsto_ae hmeas hae hε

/-- **Vanishing probability of sample Gram rank deficiency**. -/
theorem tendsto_measureReal_not_posDef_gramMatrix_streamDesignMatrix {Z : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef)
    (hLp : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ¬ (gramMatrix (streamDesignMatrix Z n ω)).PosDef})
      atTop (𝓝 0) := by
  let ind : Matrix κ κ ℝ → ℝ := Set.indicator {A | A.PosDef} 1
  have hind_meas : Measurable ind :=
    measurable_const.indicator TauCeti.measurableSet_setOfPred_posDef
  let X : ℕ → Ω → ℝ := fun n ω ↦ ind (gramMatrix (streamDesignMatrix Z n ω))
  have hX : ∀ n, AEMeasurable (X n) P := fun n ↦ hind_meas.comp_aemeasurable <|
    aemeasurable_gramMatrix_streamDesignMatrix (fun i ↦ (hident i).aemeasurable_fst) n
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, X n ω = (1 : ℝ) :=
    (ae_eventually_posDef_gramMatrix_streamDesignMatrix hindep hident hΓ hLp).mono fun _ hω ↦
      hω.mono fun _ hn ↦ Set.indicator_of_mem hn 1
  refine (tendsto_measureReal_ne_of_ae_eventually_eq hX (fun _ ↦ aemeasurable_const) hev).congr
    fun n ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, X, ind]
  by_cases hp : (gramMatrix (streamDesignMatrix Z n ω)).PosDef <;> simp [hp]

end GramSLLN

section DecidableGramInverse

variable [Fintype κ] [DecidableEq κ]

/-- **Eventual almost-sure strict global OLS minimizer uniqueness** on `Set.univ`. -/
theorem ae_eventually_isMinOn_olsObjective_iff_eq_streamOlsEstimate {Z : ℕ → Ω → κ → ℝ}
    (Y : ℕ → Ω → ℝ) (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef)
    (hLp : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ β : κ → ℝ,
      IsMinOn (olsObjective (streamDesignMatrix Z n ω) (streamResponseVec Y n ω)) Set.univ β ↔
        β = streamOlsEstimate Z Y n ω := by
  filter_upwards [ae_eventually_posDef_gramMatrix_streamDesignMatrix hindep hident hΓ hLp]
    with ω hω
  filter_upwards [hω] with n hn β; rw [streamOlsEstimate_def]
  exact isMinOn_olsObjective_iff_eq_multipleOlsEstimate
    (isUnit_iff_ne_zero.mpr hn.det_pos.ne') (streamResponseVec Y n ω) β

/-- **Almost-sure matrix convergence of the normalized sample Gram inverse**. -/
theorem ae_tendsto_inv_gramMatrix_streamDesignMatrix {Z : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef)
    (hLp : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω))⁻¹)
      atTop (𝓝 (designSecondMomentMatrix P (Z 0))⁻¹) :=
  (ae_tendsto_inv_smul_gramMatrix_streamDesignMatrix hindep hident hLp).mono fun _ hω ↦
    hΓ.tendsto_inv hω

/-- **Almost-sure entrywise convergence of the normalized sample Gram inverse**. -/
theorem ae_tendsto_inv_gramMatrix_streamDesignMatrix_apply {Z : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef)
    (hLp : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P) :
    ∀ᵐ ω ∂P, ∀ j k : κ,
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω))⁻¹ j k)
        atTop (𝓝 ((designSecondMomentMatrix P (Z 0))⁻¹ j k)) := by
  filter_upwards [ae_tendsto_inv_gramMatrix_streamDesignMatrix hindep hident hΓ hLp] with ω hω
  exact fun j k ↦ (Continuous.matrix_elem continuous_id j k).continuousAt.tendsto.comp hω

variable [IsProbabilityMeasure P]

/-- **Entrywise convergence in probability of the normalized sample Gram inverse**. -/
theorem tendsto_measureReal_inv_gramMatrix_streamDesignMatrix_sub {Z : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef)
    (hLp : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P) (j k : κ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real
      {ω | ε ≤ |((n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω))⁻¹ j k -
        (designSecondMomentMatrix P (Z 0))⁻¹ j k|}) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ ((n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω))⁻¹ j k) P :=
    fun n ↦ Matrix.measurable_apply.comp_aemeasurable <|
      TauCeti.measurable_matrix_inv.comp_aemeasurable <|
        aemeasurable_inv_smul_gramMatrix_streamDesignMatrix (fun i ↦ (hident i).aemeasurable_fst) n
  have hae := (ae_tendsto_inv_gramMatrix_streamDesignMatrix_apply hindep hident hΓ hLp).mono
    fun ω hω ↦ hω j k
  simpa only [Real.dist_eq] using tendsto_measureReal_dist_ge_of_tendsto_ae hmeas hae hε

end DecidableGramInverse

end GramStrongLawAndInvertibility

/-! ### 3. Strong Consistency and Root-`n` Huber--White Asymptotic Normality -/

section HomoscedasticScoreCovariance

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype κ]

private lemma measurable_dotProduct_fst (θ_star : κ → ℝ) :
    Measurable (fun p : (κ → ℝ) × ℝ ↦ p.1 ⬝ᵥ θ_star) :=
  Finset.measurable_sum Finset.univ fun k _ ↦ by
    have hk : Measurable (fun p : (κ → ℝ) × ℝ ↦ p.1 k) :=
      (measurable_pi_apply k).comp measurable_fst
    exact hk.mul_const (θ_star k)

private lemma measurable_scoreCoord (θ_star : κ → ℝ) (j : κ) :
    Measurable (fun p : (κ → ℝ) × ℝ ↦ (p.2 - p.1 ⬝ᵥ θ_star) * p.1 j) :=
  (measurable_snd.sub (measurable_dotProduct_fst θ_star)).mul
    ((measurable_pi_apply j).comp measurable_fst)

private lemma memLp_and_orth_add_noise {Z₀ : Ω → κ → ℝ} {ε₀ : Ω → ℝ} (θ_star : κ → ℝ)
    (hindep0 : IndepFun Z₀ ε₀ P) (hLpZ : ∀ j : κ, MemLp (fun ω ↦ Z₀ ω j) 2 P)
    (hLpε : MemLp ε₀ 2 P) (hmeanε : ∫ ω, ε₀ ω ∂P = 0) :
    (∀ j : κ, MemLp (fun ω ↦ (Z₀ ω ⬝ᵥ θ_star + ε₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j) 2 P) ∧
      (∀ j : κ, ∫ ω, (Z₀ ω ⬝ᵥ θ_star + ε₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j ∂P = 0) := by
  have hpt (j : κ) : (fun ω ↦ (Z₀ ω ⬝ᵥ θ_star + ε₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j) =
      fun ω ↦ ε₀ ω * Z₀ ω j := by ext ω; ring
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hpt j]
    refine (memLp_two_iff_integrable_sq
      (hLpε.aestronglyMeasurable.mul (hLpZ j).aestronglyMeasurable)).mpr ?_
    have hsq : (fun x : Ω ↦ (ε₀ * fun ω ↦ Z₀ ω j) x ^ 2) = fun ω ↦ ε₀ ω ^ 2 * Z₀ ω j ^ 2 := by
      ext ω; simp [Pi.mul_apply]; ring
    rw [hsq]
    exact (hindep0.symm.comp (measurable_id.pow_const 2)
      ((measurable_id.pow_const 2).comp (measurable_pi_apply j))).integrable_mul
      hLpε.integrable_sq (hLpZ j).integrable_sq
  · have hind_j : IndepFun ε₀ (fun ω ↦ Z₀ ω j) P :=
      hindep0.symm.comp measurable_id (measurable_pi_apply j)
    rw [hpt j, hind_j.integral_fun_mul_eq_mul_integral hLpε.aestronglyMeasurable
      (hLpZ j).aestronglyMeasurable, hmeanε, zero_mul]

/-- Under independent predictor `Z₀` and noise `ε₀` in `L²(P)`, the OLS score covariance matrix of
`Y₀ ω = Z₀ ω ⬝ᵥ θ_star + ε₀ ω` factors as `(∫ ω, (ε₀ ω) ^ 2 ∂P) • designSecondMomentMatrix P Z₀`. -/
theorem olsScoreCovMatrix_add_noise_eq_smul {Z₀ : Ω → κ → ℝ} {ε₀ : Ω → ℝ} (θ_star : κ → ℝ)
    (hindep0 : IndepFun Z₀ ε₀ P) (hLpZ : ∀ j : κ, MemLp (fun ω ↦ Z₀ ω j) 2 P)
    (hLpε : MemLp ε₀ 2 P) :
    olsScoreCovMatrix P Z₀ (fun ω ↦ Z₀ ω ⬝ᵥ θ_star + ε₀ ω) θ_star =
      (∫ ω, (ε₀ ω) ^ 2 ∂P) • designSecondMomentMatrix P Z₀ := by
  ext j k
  rw [olsScoreCovMatrix_apply, Matrix.smul_apply, smul_eq_mul, designSecondMomentMatrix_apply]
  have hpt : (fun ω ↦ ((Z₀ ω ⬝ᵥ θ_star + ε₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω j) *
      ((Z₀ ω ⬝ᵥ θ_star + ε₀ ω - Z₀ ω ⬝ᵥ θ_star) * Z₀ ω k)) =
      fun ω ↦ (ε₀ ω) ^ 2 * (Z₀ ω j * Z₀ ω k) := by ext ω; ring
  rw [hpt]
  exact (hindep0.symm.comp (measurable_id.pow_const 2)
    ((measurable_pi_apply j).mul (measurable_pi_apply k))).integral_fun_mul_eq_mul_integral
    hLpε.integrable_sq.aestronglyMeasurable
    ((hLpZ j).integrable_mul (hLpZ k)).aestronglyMeasurable

end HomoscedasticScoreCovariance

section ConsistencyAndAsymptoticNormality

variable {Ω κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma streamOlsEstimate_sub_eq_inv_gramMatrix_mulVec {Z : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    {θ_star : κ → ℝ} {n : ℕ} {ω : Ω} (hn : 1 ≤ n)
    (hG : (gramMatrix (streamDesignMatrix Z n ω)).PosDef) :
    streamOlsEstimate Z Y n ω - θ_star =
      ((n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • fun j : κ ↦
          ∑ i ∈ Finset.range n, (Y i ω - Z i ω ⬝ᵥ θ_star) * Z i ω j) := by
  let X := streamDesignMatrix Z n ω
  let r : Fin n → ℝ := fun i ↦ Y i ω - (X *ᵥ θ_star) i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hunit : IsUnit (gramMatrix X).det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hy_eq : streamResponseVec Y n ω = X *ᵥ θ_star + r := by ext i; simp [r, X]
  have hsub : streamOlsEstimate Z Y n ω - θ_star = (gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ r) := by
    rw [streamOlsEstimate_def, hy_eq, multipleOlsEstimate_mulVec_add hunit θ_star r,
      add_sub_cancel_left, multipleOlsEstimate_def]
  let Gn : Matrix κ κ ℝ := (n : ℝ)⁻¹ • gramMatrix X
  have hGn_unit : IsUnit Gn.det :=
    isUnit_iff_ne_zero.mpr (hG.smul (inv_pos.mpr hn_pos)).det_pos.ne'
  have hG_eq : gramMatrix X = (n : ℝ) • Gn := by
    dsimp [Gn]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hinv_smul (v : κ → ℝ) : (gramMatrix X)⁻¹ *ᵥ v = Gn⁻¹ *ᵥ ((n : ℝ)⁻¹ • v) := by
    have hmul : gramMatrix X *ᵥ (Gn⁻¹ *ᵥ ((n : ℝ)⁻¹ • v)) = v := by
      rw [hG_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul,
        mul_inv_cancel₀ hn_pos.ne', one_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hGn_unit, Matrix.one_mulVec]
    calc (gramMatrix X)⁻¹ *ᵥ v
      _ = (gramMatrix X)⁻¹ *ᵥ (gramMatrix X *ᵥ (Gn⁻¹ *ᵥ ((n : ℝ)⁻¹ • v))) := by rw [hmul]
      _ = Gn⁻¹ *ᵥ ((n : ℝ)⁻¹ • v) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hXtr : Xᵀ *ᵥ r =
      fun j : κ ↦ ∑ i ∈ Finset.range n, (Y i ω - Z i ω ⬝ᵥ θ_star) * Z i ω j := by
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, r, X,
      streamDesignMatrix_apply]
    have hf := Fin.sum_univ_eq_sum_range
      (fun i ↦ Z i ω j * (Y i ω - ∑ k : κ, Z i ω k * θ_star k)) n
    rw [hf]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsub, hinv_smul, hXtr]

variable [MeasurableSpace Ω] {P : Measure Ω}

private lemma aemeasurable_streamOlsEstimate {Z : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hZY : ∀ i : ℕ, AEMeasurable (fun ω ↦ (Z i ω, Y i ω)) P) (n : ℕ) :
    AEMeasurable (streamOlsEstimate Z Y n) P := by
  have hZ : ∀ i, AEMeasurable (Z i) P := fun i ↦ measurable_fst.comp_aemeasurable (hZY i)
  have hY : ∀ i, AEMeasurable (Y i) P := fun i ↦ measurable_snd.comp_aemeasurable (hZY i)
  have hGinv := TauCeti.measurable_matrix_inv.comp_aemeasurable
    (aemeasurable_gramMatrix_streamDesignMatrix hZ n)
  have hXty (k : κ) : AEMeasurable
      (fun ω ↦ ((streamDesignMatrix Z n ω)ᵀ *ᵥ streamResponseVec Y n ω) k) P := by
    have heq : (fun ω ↦ ((streamDesignMatrix Z n ω)ᵀ *ᵥ streamResponseVec Y n ω) k) =
        fun ω ↦ ∑ i : Fin n, Z i ω k * Y i ω := by ext ω; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply k).comp_aemeasurable (hZ i)).mul (hY i)
  refine aemeasurable_pi_iff.mpr fun j ↦ ?_
  have heq : (fun ω ↦ streamOlsEstimate Z Y n ω j) =
      fun ω ↦ ∑ k : κ, (gramMatrix (streamDesignMatrix Z n ω))⁻¹ j k *
        ((streamDesignMatrix Z n ω)ᵀ *ᵥ streamResponseVec Y n ω) k := by
    ext ω; simp [streamOlsEstimate_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
    (Matrix.measurable_apply.comp_aemeasurable hGinv).mul (hXty k)

/-- Under independent `Z₀` and `ε₀` in `L²(P)` with positive-definite `Γ`, the Huber--White
sandwich matrix of `Y₀ ω = Z₀ ω ⬝ᵥ θ_star + ε₀ ω` reduces to `(∫ ω, (ε₀ ω) ^ 2 ∂P) • Γ⁻¹`. -/
theorem sandwich_olsScoreCovMatrix_add_noise_eq_smul {Z₀ : Ω → κ → ℝ} {ε₀ : Ω → ℝ}
    (θ_star : κ → ℝ) (hindep0 : IndepFun Z₀ ε₀ P)
    (hΓ : (designSecondMomentMatrix P Z₀).PosDef) (hLpZ : ∀ j : κ, MemLp (fun ω ↦ Z₀ ω j) 2 P)
    (hLpε : MemLp ε₀ 2 P) :
    (designSecondMomentMatrix P Z₀)⁻¹ *
        olsScoreCovMatrix P Z₀ (fun ω ↦ Z₀ ω ⬝ᵥ θ_star + ε₀ ω) θ_star *
          (designSecondMomentMatrix P Z₀)⁻¹ =
      (∫ ω, (ε₀ ω) ^ 2 ∂P) • (designSecondMomentMatrix P Z₀)⁻¹ := by
  rw [olsScoreCovMatrix_add_noise_eq_smul θ_star hindep0 hLpZ hLpε, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓ.det_pos.ne'),
    Matrix.one_mul]

/-- Strictly positive diagonal asymptotic variances in the homoscedastic full-rank model. -/
theorem pos_smul_inv_designSecondMomentMatrix_diag {Z₀ : Ω → κ → ℝ} {ε₀ : Ω → ℝ}
    (hΓ : (designSecondMomentMatrix P Z₀).PosDef) (hvarε : 0 < ∫ ω, (ε₀ ω) ^ 2 ∂P) (j : κ) :
    0 < ((∫ ω, (ε₀ ω) ^ 2 ∂P) • (designSecondMomentMatrix P Z₀)⁻¹) j j := by
  let ej : κ → ℝ := Pi.single j (1 : ℝ)
  have hej_ne : ej ≠ 0 := fun h ↦ by
    have h1 := congrFun h j
    simp only [ej, Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hdiag_pos : 0 < (designSecondMomentMatrix P Z₀)⁻¹ j j := by
    have hpos := hΓ.inv.re_dotProduct_pos hej_ne
    have hquad : RCLike.re (star ej ⬝ᵥ ((designSecondMomentMatrix P Z₀)⁻¹ *ᵥ ej)) =
        (designSecondMomentMatrix P Z₀)⁻¹ j j := by
      simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
    rwa [hquad] at hpos
  rw [Matrix.smul_apply, smul_eq_mul]; exact mul_pos hvarε hdiag_pos

section ConsistencyAndCLT

/-- **Strong consistency of multivariate sample OLS** (`streamOlsEstimate Z Y n ω j → θ_star j`). -/
theorem ae_tendsto_streamOlsEstimate {Z : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ} {θ_star : κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P)
    (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef) (hLpZ : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P)
    (hint : ∀ j : κ, Integrable (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j) P)
    (horth : ∀ j : κ, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j ∂P = 0) :
    ∀ᵐ ω ∂P, ∀ j : κ, Tendsto (fun n : ℕ ↦ streamOlsEstimate Z Y n ω j) atTop (𝓝 (θ_star j)) := by
  have hindepZ : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P :=
    fun i j hij ↦ (hindep hij).comp measurable_fst measurable_fst
  have hidentZ : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦ (hident i).comp measurable_fst
  have hscore_slln : ∀ᵐ ω ∂P, ∀ k : κ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, (Y i ω - Z i ω ⬝ᵥ θ_star) * Z i ω k) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro k
    filter_upwards [strong_law_ae_real (fun i ω ↦ (Y i ω - Z i ω ⬝ᵥ θ_star) * Z i ω k) (hint k)
      (fun i₁ i₂ hne ↦ (hindep hne).comp (measurable_scoreCoord θ_star k)
        (measurable_scoreCoord θ_star k))
      (fun i ↦ (hident i).comp (measurable_scoreCoord θ_star k))] with ω hω
    rw [horth k] at hω; exact hω.congr fun n ↦ by rw [div_eq_inv_mul]
  filter_upwards [ae_eventually_posDef_gramMatrix_streamDesignMatrix hindepZ hidentZ hΓ hLpZ,
    ae_tendsto_inv_gramMatrix_streamDesignMatrix_apply hindepZ hidentZ hΓ hLpZ,
    hscore_slln] with ω hG_ev hGinv hS_lim
  intro j; rw [← tendsto_sub_nhds_zero_iff]
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ∑ k : κ,
      ((n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω))⁻¹ j k *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω - Z i ω ⬝ᵥ θ_star) * Z i ω k)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ k : κ, (designSecondMomentMatrix P (Z 0))⁻¹ j k * 0 := by simp
    rw [h0]; exact tendsto_finsetSum Finset.univ fun k _ ↦ (hGinv j k).mul (hS_lim k)
  refine hlim_rhs.congr' ?_
  filter_upwards [hG_ev, eventually_ge_atTop 1] with n hnG hn1
  simpa only [Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
    (congrFun (streamOlsEstimate_sub_eq_inv_gramMatrix_mulVec hn1 hnG) j).symm

variable [IsProbabilityMeasure P]

/-- **Consistency in probability of multivariate sample OLS**. -/
theorem tendsto_measureReal_streamOlsEstimate_sub {Z : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    {θ_star : κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P)
    (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef) (hLpZ : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P)
    (hint : ∀ j : κ, Integrable (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j) P)
    (horth : ∀ j : κ, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j ∂P = 0)
    (j : κ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |streamOlsEstimate Z Y n ω j - θ_star j|})
      atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω ↦ streamOlsEstimate Z Y n ω j) P := fun n ↦
    (measurable_pi_apply j).comp_aemeasurable <|
      aemeasurable_streamOlsEstimate (fun i ↦ (hident i).aemeasurable_fst) n
  have hae := (ae_tendsto_streamOlsEstimate hindep hident hΓ hLpZ hint horth).mono fun ω hω ↦ hω j
  simpa only [Real.dist_eq] using tendsto_measureReal_dist_ge_of_tendsto_ae hmeas hae hε

/-- **Root-`n` Huber--White sandwich asymptotic normality of multivariate sample OLS**. -/
theorem tendstoInDistribution_sqrt_streamOlsEstimate_sub {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    {θ_star : κ → ℝ} {W : Ω' → EuclideanSpace ℝ κ}
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P)
    (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef) (hLpZ : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P)
    (hLpScore : ∀ j : κ, MemLp (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j) 2 P)
    (horth : ∀ j : κ, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j ∂P = 0)
    (hW : HasLaw W (multivariateGaussian 0
      ((designSecondMomentMatrix P (Z 0))⁻¹ * olsScoreCovMatrix P (Z 0) (Y 0) θ_star *
        (designSecondMomentMatrix P (Z 0))⁻¹)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • WithLp.toLp 2 (streamOlsEstimate Z Y n ω - θ_star))
      atTop W (fun _ ↦ P) P' := by
  let Ψ : (κ → ℝ) × ℝ → EuclideanSpace ℝ κ :=
    fun p ↦ WithLp.toLp 2 (fun j : κ ↦ (p.2 - p.1 ⬝ᵥ θ_star) * p.1 j)
  have hΨ_meas : Measurable Ψ :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun j ↦ measurable_scoreCoord θ_star j)
  let U : ℕ → Ω → EuclideanSpace ℝ κ := fun i ω ↦ Ψ (Z i ω, Y i ω)
  have hU_Lp : MemLp (U 0) 2 P := by
    let e (j : κ) : ℝ →L[ℝ] EuclideanSpace ℝ κ :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (Pi.single j (1 : ℝ)))
    have hmem : MemLp (fun ω ↦ ∑ j : κ, e j ((Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j)) 2 P :=
      memLp_finsetSum Finset.univ fun j _ ↦ (e j).comp_memLp' (hLpScore j)
    have hU_eq : U 0 = fun ω ↦ ∑ j : κ, e j ((Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j) := by
      ext ω k
      change (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω k =
        (∑ j : κ, e j ((Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j)).ofLp k
      rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [e]
    exact hU_eq ▸ hmem
  have hU_mean : ∫ ω, U 0 ω ∂P = 0 := by
    ext j
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
      (hU_Lp.integrable one_le_two)
    change EuclideanSpace.proj (𝕜 := ℝ) j (∫ ω, U 0 ω ∂P) = 0; rw [← hproj]; exact horth j
  have hcov_eq : TauCeti.covMatrix (P.map (U 0)) = olsScoreCovMatrix P (Z 0) (Y 0) θ_star := by
    ext j k; rw [covMatrix_map_apply hU_Lp j k, covariance]
    change ∫ ω, (U 0 ω j - ∫ ω', U 0 ω' j ∂P) * (U 0 ω k - ∫ ω', U 0 ω' k ∂P) ∂P = _
    rw [horth j, horth k]; simp [U, Ψ, olsScoreCovMatrix_apply]
  let Ω_score := olsScoreCovMatrix P (Z 0) (Y 0) θ_star
  let μ_score : Measure (EuclideanSpace ℝ κ) := multivariateGaussian 0 Ω_score
  have hscore_clt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, U i ω)
      atTop (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (fun _ ↦ P) μ_score := by
    have hlaw_id : HasLaw (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
        (multivariateGaussian 0 (TauCeti.covMatrix (P.map (U 0)))) μ_score := by
      rw [hcov_eq]; exact HasLaw.id
    have hraw := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      (X := U) (hindep.comp (fun _ ↦ Ψ) (fun _ ↦ hΨ_meas))
      (fun i ↦ (hident i).comp hΨ_meas) hU_Lp hlaw_id
    simpa only [hU_mean, smul_zero, sub_zero] using hraw
  have hindepZ : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P :=
    fun i j hij ↦ (hindep.indepFun hij).comp measurable_fst measurable_fst
  have hidentZ : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦ (hident i).comp measurable_fst
  have hZY_meas : ∀ i, AEMeasurable (fun ω ↦ (Z i ω, Y i ω)) P :=
    fun i ↦ (hident i).aemeasurable_fst
  let A : ℕ → Ω → Matrix κ κ ℝ := fun n ω ↦ ((n : ℝ)⁻¹ • gramMatrix (streamDesignMatrix Z n ω))⁻¹
  let Γ := designSecondMomentMatrix P (Z 0)
  have hA_meas : ∀ n, AEMeasurable (A n) P := fun n ↦
    TauCeti.measurable_matrix_inv.comp_aemeasurable <|
      aemeasurable_inv_smul_gramMatrix_streamDesignMatrix
        (fun i ↦ measurable_fst.comp_aemeasurable (hZY_meas i)) n
  have hcov_tr : Γ⁻¹ * Ω_score * (Γ⁻¹)ᵀ = Γ⁻¹ * Ω_score * Γ⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (designSecondMomentMatrix_isSymm P (Z 0)).eq]
  have hW' : HasLaw W (multivariateGaussian 0 (Γ⁻¹ * Ω_score * (Γ⁻¹)ᵀ)) P' := by
    rw [hcov_tr]; exact hW
  have hAW_clt := tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    (olsScoreCovMatrix_posSemidef hLpScore) hscore_clt HasLaw.id hA_meas
    (ae_tendsto_inv_gramMatrix_streamDesignMatrix hindepZ hidentZ hΓ hLpZ) hW'
  have htarget_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ Real.sqrt (n : ℝ) • WithLp.toLp 2 (streamOlsEstimate Z Y n ω - θ_star)) P :=
    fun n ↦ (measurable_const_smul (Real.sqrt (n : ℝ))).comp_aemeasurable <|
      (WithLp.measurable_toLp 2 _).comp_aemeasurable <|
        (aemeasurable_streamOlsEstimate hZY_meas n).sub_const θ_star
  refine hAW_clt.congr_ae_eventually_eq htarget_meas ?_
  filter_upwards [ae_eventually_posDef_gramMatrix_streamDesignMatrix hindepZ hidentZ hΓ hLpZ]
    with ω hG_ev
  filter_upwards [hG_ev, eventually_ge_atTop 1] with n hnG hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_inv : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc Real.sqrt (n : ℝ) * (n : ℝ)⁻¹
      _ = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by rw [hsq]
      _ = (Real.sqrt (n : ℝ))⁻¹ := by field_simp [hsqrt_pos.ne']
  have hdec := streamOlsEstimate_sub_eq_inv_gramMatrix_mulVec (Y := Y) (θ_star := θ_star) hn1 hnG
  ext j; have hdec_j := congrFun hdec j
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, A] at hdec_j ⊢
  rw [hdec_j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  let Sk : ℝ := ∑ i ∈ Finset.range n, (Y i ω - Z i ω ⬝ᵥ θ_star) * Z i ω k
  change Real.sqrt (n : ℝ) * (A n ω j k * ((n : ℝ)⁻¹ * Sk)) =
    A n ω j k * ((Real.sqrt (n : ℝ))⁻¹ * Sk)
  calc Real.sqrt (n : ℝ) * (A n ω j k * ((n : ℝ)⁻¹ * Sk))
    _ = A n ω j k * ((Real.sqrt (n : ℝ) * (n : ℝ)⁻¹) * Sk) := by ring
    _ = A n ω j k * ((Real.sqrt (n : ℝ))⁻¹ * Sk) := by rw [hsqrt_inv]

/-- **Homoscedastic independent-noise root-`n` asymptotic normality of sample OLS**. -/
theorem tendstoInDistribution_sqrt_streamOlsEstimate_sub_homoscedastic {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → κ → ℝ} {ε : ℕ → Ω → ℝ} {θ_star : κ → ℝ} {W : Ω' → EuclideanSpace ℝ κ}
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, ε i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, ε i ω)) (fun ω ↦ (Z 0 ω, ε 0 ω)) P P)
    (hindep0 : IndepFun (Z 0) (ε 0) P) (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef)
    (hLpZ : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P) (hLpε : MemLp (ε 0) 2 P)
    (hmeanε : ∫ ω, ε 0 ω ∂P = 0)
    (hW : HasLaw W (multivariateGaussian 0
      ((∫ ω, (ε 0 ω) ^ 2 ∂P) • (designSecondMomentMatrix P (Z 0))⁻¹)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) •
      WithLp.toLp 2 (streamOlsEstimate Z (fun i ω' ↦ Z i ω' ⬝ᵥ θ_star + ε i ω') n ω - θ_star))
      atTop W (fun _ ↦ P) P' := by
  let Φ : (κ → ℝ) × ℝ → (κ → ℝ) × ℝ := fun p ↦ (p.1, p.1 ⬝ᵥ θ_star + p.2)
  have hΦ : Measurable Φ :=
    measurable_fst.prodMk ((measurable_dotProduct_fst θ_star).add measurable_snd)
  obtain ⟨hLpScore, horth⟩ := memLp_and_orth_add_noise θ_star hindep0 hLpZ hLpε hmeanε
  have hsand := sandwich_olsScoreCovMatrix_add_noise_eq_smul θ_star hindep0 hΓ hLpZ hLpε
  exact tendstoInDistribution_sqrt_streamOlsEstimate_sub
    (hindep.comp (fun _ ↦ Φ) (fun _ ↦ hΦ)) (fun i ↦ (hident i).comp hΦ) hΓ hLpZ hLpScore horth
    (by rw [hsand]; exact hW)

end ConsistencyAndCLT

end ConsistencyAndAsymptoticNormality

/-! ### 4. Adaptive Lasso / OAL / GOAL Inverse-Power Weight Corollaries -/

section AdaptiveWeights

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype κ] [DecidableEq κ]

/-- **Almost-sure convergence of active adaptive OLS weights** (`θ_star j ≠ 0`). -/
theorem ae_tendsto_abs_streamOlsEstimate_rpow_neg {Z : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    {θ_star : κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P)
    (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef) (hLpZ : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P)
    (hint : ∀ j : κ, Integrable (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j) P)
    (horth : ∀ j : κ, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j ∂P = 0)
    {j : κ} (hθj : θ_star j ≠ 0) (γ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ |streamOlsEstimate Z Y n ω j| ^ (-γ))
      atTop (𝓝 (|θ_star j| ^ (-γ))) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ |x| ^ (-γ)) (θ_star j) :=
    continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hθj))
  filter_upwards [ae_tendsto_streamOlsEstimate hindep hident hΓ hLpZ hint horth] with ω hω
  exact hcont.tendsto.comp (hω j)

variable [IsProbabilityMeasure P]

/-- **Convergence in probability of active adaptive OLS weights** (`θ_star j ≠ 0`). -/
theorem tendsto_measureReal_abs_streamOlsEstimate_rpow_neg {Z : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    {θ_star : κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P)
    (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef) (hLpZ : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P)
    (hint : ∀ j : κ, Integrable (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j) P)
    (horth : ∀ j : κ, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j ∂P = 0)
    {j : κ} (hθj : θ_star j ≠ 0) (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real
      {ω | ε ≤ |(|streamOlsEstimate Z Y n ω j| ^ (-γ)) - (|θ_star j| ^ (-γ))|}) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω ↦ |streamOlsEstimate Z Y n ω j| ^ (-γ)) P := fun n ↦
    (continuous_abs.measurable.pow_const (-γ)).comp_aemeasurable <|
      (measurable_pi_apply j).comp_aemeasurable <|
        aemeasurable_streamOlsEstimate (fun i ↦ (hident i).aemeasurable_fst) n
  have hae := ae_tendsto_abs_streamOlsEstimate_rpow_neg hindep hident hΓ hLpZ hint horth hθj γ
  simpa only [Real.dist_eq] using tendsto_measureReal_dist_ge_of_tendsto_ae hmeas hae hε

/-- **Vanishing zero-hit probability at an active coordinate** (`θ_star j ≠ 0`). -/
theorem tendsto_measureReal_streamOlsEstimate_eq_zero_of_ne_zero {Z : ℕ → Ω → κ → ℝ}
    {Y : ℕ → Ω → ℝ} {θ_star : κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P)
    (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef) (hLpZ : ∀ j : κ, MemLp (fun ω ↦ Z 0 ω j) 2 P)
    (hint : ∀ j : κ, Integrable (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j) P)
    (horth : ∀ j : κ, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j ∂P = 0)
    {j : κ} (hθj : θ_star j ≠ 0) :
    Tendsto (fun n : ℕ ↦ P.real {ω | streamOlsEstimate Z Y n ω j = 0}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_streamOlsEstimate_sub hindep hident hΓ hLpZ hint horth j
      (abs_pos.mpr hθj))
  simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hω, zero_sub, abs_neg]

/-- **Coordinatewise root-`n` Gaussian limit of sample OLS**. -/
theorem tendstoInDistribution_sqrt_mul_streamOlsEstimate_sub {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    {θ_star : κ → ℝ} {j : κ} {W : Ω' → ℝ} (hindep : iIndepFun (fun i ω ↦ (Z i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P)
    (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef) (hLpZ : ∀ k : κ, MemLp (fun ω ↦ Z 0 ω k) 2 P)
    (hLpScore : ∀ k : κ, MemLp (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω k) 2 P)
    (horth : ∀ k : κ, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω k ∂P = 0)
    (hW : HasLaw W (gaussianReal 0
      ⟨((designSecondMomentMatrix P (Z 0))⁻¹ * olsScoreCovMatrix P (Z 0) (Y 0) θ_star *
          (designSecondMomentMatrix P (Z 0))⁻¹) j j,
        (posSemidef_sandwich_olsScoreCovMatrix hLpScore).diag_nonneg⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (streamOlsEstimate Z Y n ω j - θ_star j))
      atTop W (fun _ ↦ P) P' := by
  let S_ols := (designSecondMomentMatrix P (Z 0))⁻¹ * olsScoreCovMatrix P (Z 0) (Y 0) θ_star *
    (designSecondMomentMatrix P (Z 0))⁻¹
  have hS_psd : S_ols.PosSemidef := posSemidef_sandwich_olsScoreCovMatrix hLpScore
  let μ_vec : Measure (EuclideanSpace ℝ κ) := multivariateGaussian 0 S_ols
  have hclt := tendstoInDistribution_sqrt_streamOlsEstimate_sub hindep hident hΓ hLpZ hLpScore
    horth (HasLaw.id (μ := μ_vec))
  let u : EuclideanSpace ℝ κ := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hproj := hclt.continuous_comp (g := fun z : EuclideanSpace ℝ κ ↦ ⟪z, u⟫)
    (continuous_id.inner continuous_const)
  have hlaw_u := hasLaw_inner_right_multivariateGaussian hS_psd (HasLaw.id (μ := μ_vec)) u
  have hv_eq : (⟨u.ofLp ⬝ᵥ S_ols.mulVec u.ofLp, hS_psd.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) =
      ⟨S_ols j j, hS_psd.diag_nonneg⟩ := by
    apply NNReal.coe_injective; simp [u, Pi.single_apply, Matrix.mulVec, dotProduct]
  rw [inner_zero_left, hv_eq] at hlaw_u
  have hpm : (⟨μ_vec.map (fun z : EuclideanSpace ℝ κ ↦ ⟪z, u⟫), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨P'.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw_u.map_eq.trans hW.map_eq.symm)
  have hpt : (fun (n : ℕ) ω ↦
      ⟪Real.sqrt (n : ℝ) • WithLp.toLp 2 (streamOlsEstimate Z Y n ω - θ_star), u⟫) =
      fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (streamOlsEstimate Z Y n ω j - θ_star j) := by
    ext n ω; simp [u, PiLp.inner_apply]
  have hproj' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (streamOlsEstimate Z Y n ω j - θ_star j))
      atTop (fun z : EuclideanSpace ℝ κ ↦ ⟪z, u⟫) (fun _ ↦ P) μ_vec := by
    rw [← hpt]; exact hproj
  exact ⟨hproj'.forall_aemeasurable, hW.aemeasurable, by rw [← hpm]; exact hproj'.tendsto⟩

/-- **Inactive-coordinate root-`n` Gaussian limit of sample OLS** (`θ_star j = 0`). -/
theorem tendstoInDistribution_sqrt_mul_streamOlsEstimate_of_eq_zero {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ} {θ_star : κ → ℝ} {j : κ} {W : Ω' → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P)
    (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef) (hLpZ : ∀ k : κ, MemLp (fun ω ↦ Z 0 ω k) 2 P)
    (hLpScore : ∀ k : κ, MemLp (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω k) 2 P)
    (horth : ∀ k : κ, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω k ∂P = 0) (hθj : θ_star j = 0)
    (hW : HasLaw W (gaussianReal 0
      ⟨((designSecondMomentMatrix P (Z 0))⁻¹ * olsScoreCovMatrix P (Z 0) (Y 0) θ_star *
          (designSecondMomentMatrix P (Z 0))⁻¹) j j,
        (posSemidef_sandwich_olsScoreCovMatrix hLpScore).diag_nonneg⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * streamOlsEstimate Z Y n ω j)
      atTop W (fun _ ↦ P) P' := by
  simpa only [hθj, sub_zero] using
    tendstoInDistribution_sqrt_mul_streamOlsEstimate_sub hindep hident hΓ hLpZ hLpScore horth hW

/-- **Vanishing zero-hit probability at an inactive coordinate with positive variance**. -/
theorem tendsto_measureReal_streamOlsEstimate_eq_zero {Z : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    {θ_star : κ → ℝ} {j : κ} (hindep : iIndepFun (fun i ω ↦ (Z i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P)
    (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef) (hLpZ : ∀ k : κ, MemLp (fun ω ↦ Z 0 ω k) 2 P)
    (hLpScore : ∀ k : κ, MemLp (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω k) 2 P)
    (horth : ∀ k : κ, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω k ∂P = 0) (hθj : θ_star j = 0)
    (hvar : 0 < ((designSecondMomentMatrix P (Z 0))⁻¹ * olsScoreCovMatrix P (Z 0) (Y 0) θ_star *
      (designSecondMomentMatrix P (Z 0))⁻¹) j j) :
    Tendsto (fun n : ℕ ↦ P.real {ω | streamOlsEstimate Z Y n ω j = 0}) atTop (𝓝 0) := by
  let vj : ℝ≥0 := ⟨((designSecondMomentMatrix P (Z 0))⁻¹ * olsScoreCovMatrix P (Z 0) (Y 0) θ_star *
      (designSecondMomentMatrix P (Z 0))⁻¹) j j,
    (posSemidef_sandwich_olsScoreCovMatrix hLpScore).diag_nonneg⟩
  let μ_lim : ProbabilityMeasure ℝ := (gaussianReal 0 vj).toProbabilityMeasure
  have : NullSingletonClass (μ_lim : Measure ℝ) :=
    nullSingletonClass_gaussianReal (NNReal.coe_ne_zero.mp hvar.ne')
  have hT := tendstoInDistribution_sqrt_mul_streamOlsEstimate_of_eq_zero hindep hident hΓ hLpZ
    hLpScore horth hθj (HasLaw.id (μ := gaussianReal 0 vj))
  have hId : ((gaussianReal 0 vj).map (id : ℝ → ℝ)).toProbabilityMeasure = μ_lim :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hweak : Tendsto (fun n : ℕ ↦ (P.map (fun ω ↦ Real.sqrt (n : ℝ) *
      streamOlsEstimate Z Y n ω j)).toProbabilityMeasure) atTop (𝓝 μ_lim) := by
    have ht : Tendsto (fun n : ℕ ↦ (P.map (fun ω ↦ Real.sqrt (n : ℝ) *
        streamOlsEstimate Z Y n ω j)).toProbabilityMeasure) atTop
        (𝓝 ((gaussianReal 0 vj).map (id : ℝ → ℝ)).toProbabilityMeasure) := hT.tendsto
    rwa [hId] at ht
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hev⟩ :=
    ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto hweak hε
  filter_upwards [hev] with n hn
  have h0 := hn 0; simp only [Measure.coe_toProbabilityMeasure, zero_sub, zero_add] at h0
  have hmap : (P.map (fun ω ↦ Real.sqrt (n : ℝ) * streamOlsEstimate Z Y n ω j)).real
      (Set.Icc (-η) η) = P.real {ω | Real.sqrt (n : ℝ) * streamOlsEstimate Z Y n ω j ∈
        Set.Icc (-η) η} := by
    rw [measureReal_def,
      Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n) measurableSet_Icc,
      measureReal_def]; rfl
  rw [hmap] at h0
  have hsub : {ω : Ω | streamOlsEstimate Z Y n ω j = 0} ⊆
      {ω : Ω | Real.sqrt (n : ℝ) * streamOlsEstimate Z Y n ω j ∈ Set.Icc (-η) η} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hω ⊢
    rw [hω, mul_zero]; exact ⟨by linarith, hη_pos.le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt h0

/-- **Divergence in probability of scaled inactive adaptive OLS weights**: when `θ_star j = 0`,
`0 < (Γ⁻¹ * Ω_score * Γ⁻¹) j j`, `0 < γ`, and `lam n * (n : ℝ) ^ (γ / 2 - α) → +∞`, for every
`M : ℝ`, `P.real {ω | (lam n / (n : ℝ) ^ α) * |streamOlsEstimate Z Y n ω j| ^ (-γ) ≤ M} → 0`. -/
theorem tendsto_measureReal_mul_abs_streamOlsEstimate_rpow_neg_le {Z : ℕ → Ω → κ → ℝ}
    {Y : ℕ → Ω → ℝ} {θ_star : κ → ℝ} {j : κ} {γ α : ℝ} {lam : ℕ → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P)
    (hΓ : (designSecondMomentMatrix P (Z 0)).PosDef) (hLpZ : ∀ k : κ, MemLp (fun ω ↦ Z 0 ω k) 2 P)
    (hLpScore : ∀ k : κ, MemLp (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω k) 2 P)
    (horth : ∀ k : κ, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω k ∂P = 0) (hθj : θ_star j = 0)
    (hvar : 0 < ((designSecondMomentMatrix P (Z 0))⁻¹ * olsScoreCovMatrix P (Z 0) (Y 0) θ_star *
      (designSecondMomentMatrix P (Z 0))⁻¹) j j)
    (hγ : 0 < γ) (hlam : Tendsto (fun n : ℕ ↦ lam n * (n : ℝ) ^ (γ / 2 - α)) atTop atTop)
    (M : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real
      {ω | (lam n / (n : ℝ) ^ α) * |streamOlsEstimate Z Y n ω j| ^ (-γ) ≤ M}) atTop (𝓝 0) := by
  let vj : ℝ≥0 := ⟨((designSecondMomentMatrix P (Z 0))⁻¹ * olsScoreCovMatrix P (Z 0) (Y 0) θ_star *
      (designSecondMomentMatrix P (Z 0))⁻¹) j j,
    (posSemidef_sandwich_olsScoreCovMatrix hLpScore).diag_nonneg⟩
  let T : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt (n : ℝ) * streamOlsEstimate Z Y n ω j
  have hT : TendstoInDistribution T atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 vj) :=
    tendstoInDistribution_sqrt_mul_streamOlsEstimate_of_eq_zero hindep hident hΓ hLpZ hLpScore
      horth hθj (HasLaw.id (μ := gaussianReal 0 vj))
  have hzero := tendsto_measureReal_streamOlsEstimate_eq_zero hindep hident hΓ hLpZ hLpScore horth
    hθj hvar
  let B : ℕ → ℝ := fun n ↦ lam n * (n : ℝ) ^ (γ / 2 - α)
  let r : ℕ → ℝ := fun n ↦ max (B n ^ (1 / γ)) 1
  have hr_pos (n : ℕ) : 0 < r n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hr_top : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_left _ _)
      ((tendsto_rpow_atTop (one_div_pos.mpr hγ)).comp hlam)
  let Y_aux : ℕ → Ω → ℝ := fun n ω ↦ (r n)⁻¹ * T n ω
  have hT_eq : (fun n ω ↦ r n • (Y_aux n ω - (0 : ℝ))) = T := by
    ext n ω; simp [Y_aux, mul_inv_cancel_left₀ (hr_pos n).ne']
  have hT' : TendstoInDistribution (fun n ω ↦ r n • (Y_aux n ω - (0 : ℝ))) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 vj) := by rw [hT_eq]; exact hT
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have htail := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr_top hT'
    (Real.rpow_pos_of_pos hM'_pos (-(1 / γ)))
  have hsum : Tendsto (fun n ↦ P.real {ω | streamOlsEstimate Z Y n ω j = 0} +
      P.real {ω | M' ^ (-(1 / γ)) ≤ ‖Y_aux n ω - 0‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using hzero.add htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hlam.eventually (eventually_ge_atTop 1)] with n hn1 hBn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hr_eq : r n = B n ^ (1 / γ) :=
    max_eq_left (Real.one_le_rpow hBn1 (one_div_nonneg.mpr hγ.le))
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_cases hβ0 : streamOlsEstimate Z Y n ω j = 0
  · exact Or.inl hβ0
  · refine Or.inr ?_
    have hT_abs : |T n ω| = (n : ℝ) ^ (1 / 2 : ℝ) * |streamOlsEstimate Z Y n ω j| := by
      dsimp [T]; rw [abs_mul, abs_of_pos hsqrt_pos, Real.sqrt_eq_rpow]
    have hT_pos : 0 < |T n ω| := by
      rw [hT_abs]; exact mul_pos (Real.rpow_pos_of_pos hn_pos _) (abs_pos.mpr hβ0)
    have hβ_eq : |streamOlsEstimate Z Y n ω j| = (n : ℝ) ^ (-(1 / 2 : ℝ)) * |T n ω| := by
      rw [hT_abs, ← mul_assoc, ← Real.rpow_add hn_pos]; norm_num
    have hscale : (lam n / (n : ℝ) ^ α) * |streamOlsEstimate Z Y n ω j| ^ (-γ) =
        B n * |T n ω| ^ (-γ) := by
      rw [hβ_eq, Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) hT_pos.le,
        ← Real.rpow_mul hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      have hexp : (-α) + -(1 / 2 : ℝ) * (-γ) = γ / 2 - α := by ring
      calc lam n * (n : ℝ) ^ (-α) * ((n : ℝ) ^ (-(1 / 2 : ℝ) * -γ) * |T n ω| ^ (-γ))
        _ = lam n * ((n : ℝ) ^ (-α) * (n : ℝ) ^ (-(1 / 2 : ℝ) * -γ)) * |T n ω| ^ (-γ) := by ring
        _ = B n * |T n ω| ^ (-γ) := by rw [← Real.rpow_add hn_pos, hexp]
    have hle_M' : B n * |T n ω| ^ (-γ) ≤ M' := hscale ▸ hω.trans (le_max_left M 1)
    rw [Real.rpow_neg hT_pos.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hT_pos γ)] at hle_M'
    have hdiv : B n * M'⁻¹ ≤ |T n ω| ^ γ := by rwa [mul_inv_le_iff₀ hM'_pos, mul_comm]
    have hrpow_le := Real.rpow_le_rpow
      (mul_nonneg (zero_le_one.trans hBn1) (inv_nonneg.mpr hM'_pos.le)) hdiv
      (one_div_nonneg.mpr hγ.le)
    rw [Real.mul_rpow (zero_le_one.trans hBn1) (inv_nonneg.mpr hM'_pos.le),
      Real.inv_rpow hM'_pos.le, ← Real.rpow_neg hM'_pos.le, ← hr_eq,
      ← Real.rpow_mul hT_pos.le, mul_one_div_cancel hγ.ne', Real.rpow_one] at hrpow_le
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hr_pos n))]
    rw [mul_comm] at hrpow_le
    exact (le_inv_mul_iff₀' (hr_pos n)).mpr hrpow_le

end AdaptiveWeights

/-! ### 5. Gaussian Non-Vacuity and Collinear Sharpness Witnesses -/

section Witnesses

private abbrev GaussRegStep := (Fin 2 → ℝ) × ℝ

private noncomputable def gaussRegSingleLaw : Measure GaussRegStep :=
  (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod (gaussianReal 0 1)

private instance : IsProbabilityMeasure gaussRegSingleLaw := by
  dsimp [gaussRegSingleLaw]; infer_instance

private abbrev GaussRegSampleSpace := ℕ → GaussRegStep

private noncomputable def gaussRegMeasure : Measure GaussRegSampleSpace :=
  Measure.infinitePi fun _ : ℕ ↦ gaussRegSingleLaw

private instance : IsProbabilityMeasure gaussRegMeasure := by
  dsimp [gaussRegMeasure]; infer_instance

private lemma map_gaussReg_fst :
    gaussRegMeasure.map (fun ω : GaussRegSampleSpace ↦ (ω 0).1) =
      Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
  have hc : (fun ω : GaussRegSampleSpace ↦ (ω 0).1) = Prod.fst ∘ fun ω ↦ ω 0 := rfl
  rw [hc, ← Measure.map_map measurable_fst (measurable_pi_apply 0), gaussRegMeasure,
    Measure.infinitePi_map_eval]
  exact Measure.fst_prod

private lemma hasLaw_gaussReg_coord (j : Fin 2) :
    HasLaw (fun ω : GaussRegSampleSpace ↦ (ω 0).1 j) (gaussianReal 0 1) gaussRegMeasure := by
  have hm0 : Measurable (fun ω : GaussRegSampleSpace ↦ (ω 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  refine ⟨((measurable_pi_apply j).comp hm0).aemeasurable, ?_⟩
  have hc : (fun ω : GaussRegSampleSpace ↦ (ω 0).1 j) =
      (fun x : Fin 2 → ℝ ↦ x j) ∘ fun ω ↦ (ω 0).1 := rfl
  rw [hc, ← Measure.map_map (measurable_pi_apply j) hm0, map_gaussReg_fst, Measure.pi_map_eval]
  simp [measure_univ]

private lemma hasLaw_gaussReg_noise :
    HasLaw (fun ω : GaussRegSampleSpace ↦ (ω 0).2) (gaussianReal 0 1) gaussRegMeasure := by
  refine ⟨(measurable_snd.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
  have hc : (fun ω : GaussRegSampleSpace ↦ (ω 0).2) = Prod.snd ∘ fun ω ↦ ω 0 := rfl
  rw [hc, ← Measure.map_map measurable_snd (measurable_pi_apply 0), gaussRegMeasure,
    Measure.infinitePi_map_eval]
  exact Measure.snd_prod

private lemma memLp_and_moments_stdGaussian {X : GaussRegSampleSpace → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) gaussRegMeasure) :
    MemLp X 2 gaussRegMeasure ∧ ∫ ω, X ω ∂gaussRegMeasure = 0 ∧
      ∫ ω, (X ω) ^ 2 ∂gaussRegMeasure = 1 := by
  have hLp : MemLp X 2 gaussRegMeasure :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp
      (hX.map_eq ▸ memLp_id_gaussianReal' 2 (by norm_num))
  have hmean : ∫ ω, X ω ∂gaussRegMeasure = 0 := by
    have h := integral_map hX.aemeasurable (aestronglyMeasurable_id (μ := gaussRegMeasure.map X))
    dsimp only [id] at h; rw [hX.map_eq, integral_id_gaussianReal] at h; exact h.symm
  have hvar : Var[X; gaussRegMeasure] = 1 := by
    have h := variance_map aemeasurable_id hX.aemeasurable
    rw [hX.map_eq, variance_id_gaussianReal] at h; simpa using h.symm
  rw [variance_eq_sub hLp, hmean] at hvar; norm_num at hvar; exact ⟨hLp, hmean, by linarith⟩

private lemma indepFun_gaussReg_fst_snd :
    IndepFun (fun ω : GaussRegSampleSpace ↦ (ω 0).1)
      (fun ω : GaussRegSampleSpace ↦ (ω 0).2) gaussRegMeasure := by
  have hm1 : Measurable (fun ω : GaussRegSampleSpace ↦ (ω 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  have hm2 : Measurable (fun ω : GaussRegSampleSpace ↦ (ω 0).2) :=
    measurable_snd.comp (measurable_pi_apply 0)
  refine (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mpr ?_
  have h1 : (fun ω : GaussRegSampleSpace ↦ ((ω 0).1, (ω 0).2)) = fun ω ↦ ω 0 := rfl
  rw [h1, map_gaussReg_fst, hasLaw_gaussReg_noise.map_eq, gaussRegMeasure,
    Measure.infinitePi_map_eval]; rfl

private lemma indepFun_gaussReg_coord_zero_one :
    IndepFun (fun ω : GaussRegSampleSpace ↦ (ω 0).1 0)
      (fun ω : GaussRegSampleSpace ↦ (ω 0).1 1) gaussRegMeasure := by
  have hm0 : Measurable (fun ω : GaussRegSampleSpace ↦ (ω 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (hasLaw_gaussReg_coord 0).aemeasurable (hasLaw_gaussReg_coord 1).aemeasurable).mpr ?_
  have hp : (fun ω : GaussRegSampleSpace ↦ ((ω 0).1 0, (ω 0).1 1)) =
      (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) ∘ fun ω ↦ (ω 0).1 := rfl
  rw [hp, ← Measure.map_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hm0,
    map_gaussReg_fst, (hasLaw_gaussReg_coord 0).map_eq, (hasLaw_gaussReg_coord 1).map_eq]
  have hpi := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable).mp <|
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id).indepFun
        (by decide : (0 : Fin 2) ≠ 1)
  simpa [Measure.pi_map_eval, measure_univ] using hpi

/-- **Concrete i.i.d. standard Gaussian sparse regression witness on `Fin 2`** (`θ_star = ![1, 0]`)
satisfying all active (`j = 0`) and inactive (`j = 1`) adaptive-weight hypotheses simultaneously. -/
theorem exists_gaussian_asymptoticOls_adaptive_weights_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℕ → Ω → Fin 2 → ℝ) (ε Y : ℕ → Ω → ℝ),
      let θ_star : Fin 2 → ℝ := ![1, 0]
      let lam : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (3 / 4 : ℝ)
      (∀ i ω, Y i ω = Z i ω ⬝ᵥ θ_star + ε i ω) ∧ iIndepFun (fun i ω ↦ (Z i ω, ε i ω)) P ∧
      (∀ i, IdentDistrib (fun ω ↦ (Z i ω, ε i ω)) (fun ω ↦ (Z 0 ω, ε 0 ω)) P P) ∧
      IndepFun (Z 0) (ε 0) P ∧ designSecondMomentMatrix P (Z 0) = 1 ∧
      (designSecondMomentMatrix P (Z 0)).PosDef ∧ olsScoreCovMatrix P (Z 0) (Y 0) θ_star = 1 ∧
      (∀ ε_tol : ℝ, 0 < ε_tol → Tendsto (fun n : ℕ ↦ P.real
        {ω | ε_tol ≤ |(|streamOlsEstimate Z Y n ω 0| ^ (-(1 : ℝ))) - 1|}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * streamOlsEstimate Z Y n ω 1)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω | streamOlsEstimate Z Y n ω 1 = 0}) atTop (𝓝 0) ∧
      (∀ M : ℝ, Tendsto (fun n : ℕ ↦ P.real
        {ω | (lam n / (n : ℝ) ^ (1 : ℝ)) * |streamOlsEstimate Z Y n ω 1| ^ (-(1 : ℝ)) ≤ M})
        atTop (𝓝 0)) := by
  let Z : ℕ → GaussRegSampleSpace → Fin 2 → ℝ := fun i ω ↦ (ω i).1
  let ε : ℕ → GaussRegSampleSpace → ℝ := fun i ω ↦ (ω i).2
  let θ_star : Fin 2 → ℝ := ![1, 0]
  let Y : ℕ → GaussRegSampleSpace → ℝ := fun i ω ↦ Z i ω ⬝ᵥ θ_star + ε i ω
  let lam : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (3 / 4 : ℝ)
  have hindep : iIndepFun (fun i ω ↦ (Z i ω, ε i ω)) gaussRegMeasure :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussRegSingleLaw)
  have hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, ε i ω)) (fun ω ↦ (Z 0 ω, ε 0 ω))
      gaussRegMeasure gaussRegMeasure :=
    fun i ↦ Measure.identDistrib_eval_infinitePi gaussRegSingleLaw i 0
  have hindep0 : IndepFun (Z 0) (ε 0) gaussRegMeasure := indepFun_gaussReg_fst_snd
  have hLpZ (j : Fin 2) : MemLp (fun ω ↦ Z 0 ω j) 2 gaussRegMeasure :=
    (memLp_and_moments_stdGaussian (hasLaw_gaussReg_coord j)).1
  obtain ⟨hLpε, hmeanε, hvarε⟩ := memLp_and_moments_stdGaussian hasLaw_gaussReg_noise
  have hΓ_eq : designSecondMomentMatrix gaussRegMeasure (Z 0) = 1 := by
    ext j k; fin_cases j <;> fin_cases k
    · simpa [designSecondMomentMatrix_apply, Z, sq] using
        (memLp_and_moments_stdGaussian (hasLaw_gaussReg_coord 0)).2.2
    · change ∫ ω : GaussRegSampleSpace, (ω 0).1 0 * (ω 0).1 1 ∂gaussRegMeasure = 0
      rw [indepFun_gaussReg_coord_zero_one.integral_fun_mul_eq_mul_integral
        (hLpZ 0).aestronglyMeasurable (hLpZ 1).aestronglyMeasurable,
        (memLp_and_moments_stdGaussian (hasLaw_gaussReg_coord 0)).2.1, zero_mul]
    · change ∫ ω : GaussRegSampleSpace, (ω 0).1 1 * (ω 0).1 0 ∂gaussRegMeasure = 0
      rw [indepFun_gaussReg_coord_zero_one.symm.integral_fun_mul_eq_mul_integral
        (hLpZ 1).aestronglyMeasurable (hLpZ 0).aestronglyMeasurable,
        (memLp_and_moments_stdGaussian (hasLaw_gaussReg_coord 1)).2.1, zero_mul]
    · simpa [designSecondMomentMatrix_apply, Z, sq] using
        (memLp_and_moments_stdGaussian (hasLaw_gaussReg_coord 1)).2.2
  have hΓ : (designSecondMomentMatrix gaussRegMeasure (Z 0)).PosDef :=
    hΓ_eq.symm ▸ Matrix.PosDef.one
  have hΩ_eq : olsScoreCovMatrix gaussRegMeasure (Z 0) (Y 0) θ_star = 1 := by
    rw [olsScoreCovMatrix_add_noise_eq_smul θ_star hindep0 hLpZ hLpε, hvarε, one_smul, hΓ_eq]
  have hsand_eq : (designSecondMomentMatrix gaussRegMeasure (Z 0))⁻¹ *
      olsScoreCovMatrix gaussRegMeasure (Z 0) (Y 0) θ_star *
        (designSecondMomentMatrix gaussRegMeasure (Z 0))⁻¹ = 1 := by
    rw [hΓ_eq, hΩ_eq, inv_one, Matrix.mul_one, Matrix.mul_one]
  let Φ : GaussRegStep → GaussRegStep := fun p ↦ (p.1, p.1 ⬝ᵥ θ_star + p.2)
  have hΦ : Measurable Φ :=
    measurable_fst.prodMk ((measurable_dotProduct_fst θ_star).add measurable_snd)
  have hindepZY := hindep.comp (fun _ ↦ Φ) (fun _ ↦ hΦ)
  have hidentZY := fun i ↦ (hident i).comp hΦ
  obtain ⟨hLpScore, horth⟩ := memLp_and_orth_add_noise θ_star hindep0 hLpZ hLpε hmeanε
  have hact (ε_tol : ℝ) (hε_tol : 0 < ε_tol) : Tendsto (fun n : ℕ ↦ gaussRegMeasure.real
      {ω | ε_tol ≤ |(|streamOlsEstimate Z Y n ω 0| ^ (-(1 : ℝ))) - 1|}) atTop (𝓝 0) := by
    have h := tendsto_measureReal_abs_streamOlsEstimate_rpow_neg (Y := Y)
      (fun i₁ i₂ hne ↦ hindepZY.indepFun hne) hidentZY hΓ hLpZ
      (fun k ↦ (hLpScore k).integrable one_le_two) horth
      (by simp [θ_star] : θ_star 0 ≠ 0) 1 hε_tol
    simpa only [θ_star, Matrix.cons_val_zero, abs_one, Real.one_rpow] using h
  have hv1 : (⟨((designSecondMomentMatrix gaussRegMeasure (Z 0))⁻¹ *
      olsScoreCovMatrix gaussRegMeasure (Z 0) (Y 0) θ_star *
        (designSecondMomentMatrix gaussRegMeasure (Z 0))⁻¹) 1 1,
      (posSemidef_sandwich_olsScoreCovMatrix hLpScore).diag_nonneg⟩ : ℝ≥0) = 1 := by
    ext; simp [hsand_eq]
  have hlaw1 : HasLaw (id : ℝ → ℝ) (gaussianReal 0
      ⟨((designSecondMomentMatrix gaussRegMeasure (Z 0))⁻¹ *
        olsScoreCovMatrix gaussRegMeasure (Z 0) (Y 0) θ_star *
          (designSecondMomentMatrix gaussRegMeasure (Z 0))⁻¹) 1 1,
        (posSemidef_sandwich_olsScoreCovMatrix hLpScore).diag_nonneg⟩) (gaussianReal 0 1) := by
    rw [hv1]; exact HasLaw.id
  have hclt1 := tendstoInDistribution_sqrt_mul_streamOlsEstimate_of_eq_zero (Y := Y) hindepZY
    hidentZY hΓ hLpZ hLpScore horth (by simp [θ_star] : θ_star 1 = 0) hlaw1
  have hvar1 : 0 < ((designSecondMomentMatrix gaussRegMeasure (Z 0))⁻¹ *
      olsScoreCovMatrix gaussRegMeasure (Z 0) (Y 0) θ_star *
        (designSecondMomentMatrix gaussRegMeasure (Z 0))⁻¹) 1 1 := by simp [hsand_eq]
  have hzero1 := tendsto_measureReal_streamOlsEstimate_eq_zero (Y := Y) hindepZY hidentZY hΓ hLpZ
    hLpScore horth (by simp [θ_star] : θ_star 1 = 0) hvar1
  have hlam_rate : Tendsto (fun n : ℕ ↦ lam n * (n : ℝ) ^ ((1 : ℝ) / 2 - 1)) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    dsimp [lam]; rw [← Real.rpow_add (Nat.cast_pos.mpr hn1)]; norm_num
  exact ⟨GaussRegSampleSpace, inferInstance, gaussRegMeasure, inferInstance, Z, ε, Y,
    fun _ _ ↦ rfl, hindep, hident, hindep0, hΓ_eq, hΓ, hΩ_eq, hact, hclt1, hzero1,
    fun M ↦ tendsto_measureReal_mul_abs_streamOlsEstimate_rpow_neg_le (Y := Y) hindepZY hidentZY
      hΓ hLpZ hLpScore horth (by simp [θ_star] : θ_star 1 = 0) hvar1 zero_lt_one hlam_rate M⟩

/-- **Rank-deficient collinear design sharpness counterexample on `Fin 2`**
(`Z i ω = ![X i ω, X i ω]`) where `designSecondMomentMatrix` fails `PosDef` and `streamOlsEstimate`
fails to converge to `![1, 1]`. -/
theorem exists_collinear_design_not_posDef_inconsistent_streamOlsEstimate :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : ℕ → Ω → ℝ),
      let Z : ℕ → Ω → Fin 2 → ℝ := fun i ω ↦ ![X i ω, X i ω]
      let θ_star : Fin 2 → ℝ := ![1, 1]
      iIndepFun (fun i ω ↦ (Z i ω, Y i ω)) P ∧
      (∀ i, IdentDistrib (fun ω ↦ (Z i ω, Y i ω)) (fun ω ↦ (Z 0 ω, Y 0 ω)) P P) ∧
      (∀ j : Fin 2, MemLp (fun ω ↦ Z 0 ω j) 2 P) ∧
      (∀ j : Fin 2, MemLp (fun ω ↦ (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j) 2 P) ∧
      (∀ j : Fin 2, ∫ ω, (Y 0 ω - Z 0 ω ⬝ᵥ θ_star) * Z 0 ω j ∂P = 0) ∧
      ¬ (designSecondMomentMatrix P (Z 0)).PosDef ∧ (∀ n ω, streamOlsEstimate Z Y n ω = 0) ∧
      ¬ (∀ᵐ ω ∂P, ∀ j : Fin 2,
        Tendsto (fun n : ℕ ↦ streamOlsEstimate Z Y n ω j) atTop (𝓝 (θ_star j))) ∧
      ¬ Tendsto (fun n : ℕ ↦ P.real
        {ω | (1 / 2 : ℝ) ≤ |streamOlsEstimate Z Y n ω 0 - θ_star 0|}) atTop (𝓝 0) := by
  let X : ℕ → GaussRegSampleSpace → ℝ := fun i ω ↦ (ω i).1 0
  let ε : ℕ → GaussRegSampleSpace → ℝ := fun i ω ↦ (ω i).2
  let Z : ℕ → GaussRegSampleSpace → Fin 2 → ℝ := fun i ω ↦ ![X i ω, X i ω]
  let θ_star : Fin 2 → ℝ := ![1, 1]
  let Y : ℕ → GaussRegSampleSpace → ℝ := fun i ω ↦ Z i ω ⬝ᵥ θ_star + ε i ω
  have hcol : Measurable (fun p : GaussRegStep ↦ (![p.1 0, p.1 0] : Fin 2 → ℝ)) := by
    have hp0 : Measurable (fun p : GaussRegStep ↦ p.1 0) :=
      (measurable_pi_apply (0 : Fin 2)).comp measurable_fst
    refine Measurable.of_eval fun j ↦ ?_
    fin_cases j <;> exact hp0
  let Ξ : GaussRegStep → GaussRegStep :=
    fun p ↦ (![p.1 0, p.1 0], (![p.1 0, p.1 0] : Fin 2 → ℝ) ⬝ᵥ θ_star + p.2)
  have hΞ : Measurable Ξ :=
    (measurable_fst.prodMk ((measurable_dotProduct_fst θ_star).add measurable_snd)).comp
      (hcol.prodMk measurable_snd)
  have hindepZY :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussRegSingleLaw)).comp
      (fun _ ↦ Ξ) (fun _ ↦ hΞ)
  have hidentZY := fun i ↦ (Measure.identDistrib_eval_infinitePi gaussRegSingleLaw i 0).comp hΞ
  obtain ⟨hX0_Lp, _, hX0_sq⟩ := memLp_and_moments_stdGaussian (hasLaw_gaussReg_coord 0)
  obtain ⟨hLpε, hmeanε, _⟩ := memLp_and_moments_stdGaussian hasLaw_gaussReg_noise
  have hLpZ : ∀ j : Fin 2, MemLp (fun ω ↦ Z 0 ω j) 2 gaussRegMeasure := fun j ↦ by
    fin_cases j <;> exact hX0_Lp
  have hindepZ0ε : IndepFun (Z 0) (ε 0) gaussRegMeasure := by
    have hdup : Measurable (fun u : Fin 2 → ℝ ↦ (![u 0, u 0] : Fin 2 → ℝ)) := by
      refine Measurable.of_eval fun j ↦ ?_; fin_cases j <;> exact measurable_pi_apply 0
    exact indepFun_gaussReg_fst_snd.comp hdup measurable_id
  obtain ⟨hLpScore, horth⟩ := memLp_and_orth_add_noise θ_star hindepZ0ε hLpZ hLpε hmeanε
  have hnot_posDef : ¬ (designSecondMomentMatrix gaussRegMeasure (Z 0)).PosDef := fun hpos ↦ by
    let v : Fin 2 → ℝ := ![1, -1]
    have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h (0 : Fin 2); norm_num [v] at h0
    have hq := hpos.re_dotProduct_pos hv_ne
    have hΓ_entry (j k : Fin 2) : designSecondMomentMatrix gaussRegMeasure (Z 0) j k = 1 := by
      fin_cases j <;> fin_cases k <;> simpa [designSecondMomentMatrix_apply, Z, X, sq] using hX0_sq
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hΓ_entry, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.re_to_real] at hq; norm_num at hq
  have hest_zero : ∀ n ω, streamOlsEstimate Z Y n ω = 0 := fun n ω ↦ by
    have hnot_inj : ¬ Function.Injective (streamDesignMatrix Z n ω).mulVec := fun hinj ↦ by
      have heq := hinj (a₁ := (![1, -1] : Fin 2 → ℝ)) (a₂ := 0) <| by
        ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Z]
      have h0 := congrFun heq (0 : Fin 2); norm_num at h0
    have hnot_unit : ¬ IsUnit (gramMatrix (streamDesignMatrix Z n ω)).det :=
      mt (isUnit_det_gramMatrix_iff_injective (streamDesignMatrix Z n ω)).mp hnot_inj
    rw [streamOlsEstimate_def, multipleOlsEstimate_def,
      Matrix.nonsing_inv_apply_not_isUnit _ hnot_unit, Matrix.zero_mulVec]
  have hnot_ae : ¬ (∀ᵐ ω ∂gaussRegMeasure, ∀ j : Fin 2,
      Tendsto (fun n : ℕ ↦ streamOlsEstimate Z Y n ω j) atTop (𝓝 (θ_star j))) := fun hae ↦ by
    obtain ⟨ω, hω⟩ := hae.exists; have h0 := hω 0
    simp only [hest_zero, Pi.zero_apply, θ_star, Matrix.cons_val_zero] at h0
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h0)
  have hnot_prob : ¬ Tendsto (fun n : ℕ ↦ gaussRegMeasure.real
      {ω | (1 / 2 : ℝ) ≤ |streamOlsEstimate Z Y n ω 0 - θ_star 0|}) atTop (𝓝 0) := fun hprob ↦ by
    have hconst : (fun n : ℕ ↦ gaussRegMeasure.real
        {ω | (1 / 2 : ℝ) ≤ |streamOlsEstimate Z Y n ω 0 - θ_star 0|}) = fun _ ↦ 1 := by
      ext n
      have huniv : {ω : GaussRegSampleSpace |
          (1 / 2 : ℝ) ≤ |streamOlsEstimate Z Y n ω 0 - θ_star 0|} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [hest_zero]; norm_num [θ_star]
      rw [huniv, probReal_univ]
    rw [hconst] at hprob; exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hprob)
  exact ⟨GaussRegSampleSpace, inferInstance, gaussRegMeasure, inferInstance, X, Y,
    hindepZY, hidentZY, hLpZ, hLpScore, horth, hnot_posDef, hest_zero, hnot_ae, hnot_prob⟩

end Witnesses

end ProbabilityTheory
