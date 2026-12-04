module

public import PaperLib.Optimization.Control.LQG.GaussianFilterMoments

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Integration

/-!
# Stationary LQG Second Moments Derived from Gaussian Shock Models

Defines `Optimization.IsStationaryLQGMoments` and `Optimization.IsStationaryLQGClosedLoopMoments`
and proves them unconditionally from `Optimization.IsGaussianLQGShocks` and a stationary or
stabilizing filter DARE solution whenever the extended-nonnegative expected cost
`Optimization.lqgExpectedCostENNReal` is finite (and without a separate finiteness hypothesis
for `Optimization.kalmanFeedbackPolicy` and `Optimization.lqgOptimalPolicy`).

## Main declarations

- `Optimization.IsStationaryLQGMoments`, `Optimization.isStationaryLQGMoments_iff`,
  `Optimization.IsStationaryLQGClosedLoopMoments`,
  `Optimization.isStationaryLQGClosedLoopMoments_def`.
- `Optimization.memLp_closedLoop_of_lqgExpectedCostENNReal_ne_top`,
  `Optimization.isStationaryLQGClosedLoopMoments_of_gaussian`,
  `Optimization.isStationaryLQGClosedLoopMoments_of_kalmanDARE`.
- `Optimization.memLp_kalmanFeedbackPolicy_of_gaussian`,
  `Optimization.integrable_lqgTrajectoryCost_kalmanFeedbackPolicy_of_gaussian`,
  `Optimization.lqgExpectedCostENNReal_kalmanFeedbackPolicy_ne_top`,
  `Optimization.lqgExpectedCostENNReal_lqgOptimalPolicy_ne_top`.
- `Optimization.exists_gaussianLQG_moments_fin_two_witness`.
-/

public section

open scoped Matrix RealInnerProductSpace
open MeasureTheory ProbabilityTheory WithLp

namespace Optimization

section StationaryMomentBundle

/-- **Stationary second-moment and orthogonality conditions** for a discrete-time LQG
trajectory `(x, xhat, ν, u)` over horizon `T` with state/control weights `(Q, R)`, value matrix
`P`, innovation state covariance `SigmaNu`, and estimation error covariance `Xi`. -/
structure IsStationaryLQGMoments {nx nu Ω : Type*} [Fintype nx] [Fintype nu]
    [MeasurableSpace Ω] (μ : Measure Ω) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (P SigmaNu Xi : Matrix nx nx ℝ) (T : ℕ)
    (x xhat ν : ℕ → Ω → nx → ℝ) (u : ℕ → Ω → nu → ℝ) : Prop where
  integrable_stateStage : ∀ t < T, Integrable (fun ω ↦ x t ω ⬝ᵥ (Q *ᵥ x t ω)) μ
  integrable_stageCost :
    ∀ t < T, Integrable (fun ω ↦ x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) μ
  integrable_terminalCost : Integrable (fun ω ↦ x T ω ⬝ᵥ (P *ᵥ x T ω)) μ
  integrable_filteredInit : Integrable (fun ω ↦ xhat 0 ω ⬝ᵥ (P *ᵥ xhat 0 ω)) μ
  integrable_filteredStage : ∀ t < T, Integrable (fun ω ↦ xhat t ω ⬝ᵥ (Q *ᵥ xhat t ω)) μ
  integrable_filteredTerminal : Integrable (fun ω ↦ xhat T ω ⬝ᵥ (P *ᵥ xhat T ω)) μ
  integrable_bellmanGap :
    ∀ t < T, Integrable (fun ω ↦ lqrBellmanGap A B Q R P (xhat t ω) (u t ω)) μ
  integrable_crossInnov :
    ∀ t < T, Integrable (fun ω ↦ (A *ᵥ xhat t ω + B *ᵥ u t ω) ⬝ᵥ (P *ᵥ ν t ω)) μ
  integrable_quadInnov : ∀ t < T, Integrable (fun ω ↦ ν t ω ⬝ᵥ (P *ᵥ ν t ω)) μ
  stage_orthog : ∀ t < T,
    ∫ ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) ∂μ = (∫ ω, xhat t ω ⬝ᵥ (Q *ᵥ xhat t ω) ∂μ) + (Q * Xi).trace
  terminal_orthog :
    ∫ ω, x T ω ⬝ᵥ (P *ᵥ x T ω) ∂μ = (∫ ω, xhat T ω ⬝ᵥ (P *ᵥ xhat T ω) ∂μ) + (P * Xi).trace
  init_filtered_cov : ∫ ω, xhat 0 ω ⬝ᵥ (P *ᵥ xhat 0 ω) ∂μ = (SigmaNu * P).trace
  crossInnov_orthog :
    ∀ t < T, ∫ ω, (A *ᵥ xhat t ω + B *ᵥ u t ω) ⬝ᵥ (P *ᵥ ν t ω) ∂μ = 0
  quadInnov_cov : ∀ t < T, ∫ ω, ν t ω ⬝ᵥ (P *ᵥ ν t ω) ∂μ = (SigmaNu * P).trace

/-- Definitional characterization of `IsStationaryLQGMoments`. -/
@[simp, grind =]
lemma isStationaryLQGMoments_iff {nx nu Ω : Type*} [Fintype nx] [Fintype nu]
    [MeasurableSpace Ω] (μ : Measure Ω) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (P SigmaNu Xi : Matrix nx nx ℝ) (T : ℕ)
    (x xhat ν : ℕ → Ω → nx → ℝ) (u : ℕ → Ω → nu → ℝ) :
    IsStationaryLQGMoments μ A B Q R P SigmaNu Xi T x xhat ν u ↔
      (∀ t < T, Integrable (fun ω ↦ x t ω ⬝ᵥ (Q *ᵥ x t ω)) μ) ∧
      (∀ t < T, Integrable (fun ω ↦ x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) μ) ∧
      Integrable (fun ω ↦ x T ω ⬝ᵥ (P *ᵥ x T ω)) μ ∧
      Integrable (fun ω ↦ xhat 0 ω ⬝ᵥ (P *ᵥ xhat 0 ω)) μ ∧
      (∀ t < T, Integrable (fun ω ↦ xhat t ω ⬝ᵥ (Q *ᵥ xhat t ω)) μ) ∧
      Integrable (fun ω ↦ xhat T ω ⬝ᵥ (P *ᵥ xhat T ω)) μ ∧
      (∀ t < T, Integrable (fun ω ↦ lqrBellmanGap A B Q R P (xhat t ω) (u t ω)) μ) ∧
      (∀ t < T, Integrable (fun ω ↦ (A *ᵥ xhat t ω + B *ᵥ u t ω) ⬝ᵥ (P *ᵥ ν t ω)) μ) ∧
      (∀ t < T, Integrable (fun ω ↦ ν t ω ⬝ᵥ (P *ᵥ ν t ω)) μ) ∧
      (∀ t < T,
        ∫ ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) ∂μ =
          (∫ ω, xhat t ω ⬝ᵥ (Q *ᵥ xhat t ω) ∂μ) + (Q * Xi).trace) ∧
      (∫ ω, x T ω ⬝ᵥ (P *ᵥ x T ω) ∂μ =
        (∫ ω, xhat T ω ⬝ᵥ (P *ᵥ xhat T ω) ∂μ) + (P * Xi).trace) ∧
      (∫ ω, xhat 0 ω ⬝ᵥ (P *ᵥ xhat 0 ω) ∂μ = (SigmaNu * P).trace) ∧
      (∀ t < T, ∫ ω, (A *ᵥ xhat t ω + B *ᵥ u t ω) ⬝ᵥ (P *ᵥ ν t ω) ∂μ = 0) ∧
      (∀ t < T, ∫ ω, ν t ω ⬝ᵥ (P *ᵥ ν t ω) ∂μ = (SigmaNu * P).trace) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

/-- Stationary second-moment conditions specialized to the closed-loop LQG rollout on canonical
`PurifiedRollout` trajectories and the stationary Kalman filter with gain
`Matrix.kalmanGain C S SigmaV`. -/
abbrev IsStationaryLQGClosedLoopMoments {nx nu ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq ny] [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (P S SigmaNu Xi : Matrix nx nx ℝ)
    (SigmaV : Matrix ny ny ℝ) (T : ℕ) (π : RandCausalPolicy nu ny Ωaux)
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ) : Prop :=
  IsStationaryLQGMoments μ A B Q R P SigmaNu Xi T
    (fun t ω ↦ lqgState A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t)
    (fun t ω ↦ kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
      (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
      (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t)
    (fun t ω ↦ kalmanInnovationNoise A B C (Matrix.kalmanGain C S SigmaV)
      (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
      (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t)
    (fun t ω ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t)

/-- Definitional characterization of `IsStationaryLQGClosedLoopMoments`. -/
theorem isStationaryLQGClosedLoopMoments_def {nx nu ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq ny] [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (P S SigmaNu Xi : Matrix nx nx ℝ)
    (SigmaV : Matrix ny ny ℝ) (T : ℕ) (π : RandCausalPolicy nu ny Ωaux)
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ) :
    IsStationaryLQGClosedLoopMoments μ A B C Q R P S SigmaNu Xi SigmaV T π aux x₀ w v ↔
      IsStationaryLQGMoments μ A B Q R P SigmaNu Xi T
        (fun t ω ↦ lqgState A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t)
        (fun t ω ↦ kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
          (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
          (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t)
        (fun t ω ↦ kalmanInnovationNoise A B C (Matrix.kalmanGain C S SigmaV)
          (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
          (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t)
        (fun t ω ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t) :=
  Iff.rfl

end StationaryMomentBundle

section MomentHelpers

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma symm_dotProduct_mulVec_comm {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsSymm) (u v : m → ℝ) : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma posDef_quad_lower_bound {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ι → ℝ, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z) := by
  classical
  by_cases hne : Nonempty ι
  · let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.1.eigenvalues
    refine ⟨c, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i, ?_⟩
    intro z
    let U : Matrix ι ι ℝ := hM.1.eigenvectorUnitary
    have hUDU : (U * Matrix.diagonal (fun i ↦ hM.1.eigenvalues i - c) * Uᴴ).PosSemidef :=
      (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
        sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))).mul_mul_conjTranspose_same U
    have hdiag : Matrix.diagonal (fun i ↦ hM.1.eigenvalues i - c) =
        Matrix.diagonal hM.1.eigenvalues - c • (1 : Matrix ι ι ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hspec0 := hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec0
    have hfn : (RCLike.ofReal ∘ hM.1.eigenvalues : ι → ℝ) = hM.1.eigenvalues := rfl
    have hspec : M = U * Matrix.diagonal hM.1.eigenvalues * Uᴴ := by
      change M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) * Uᴴ at hspec0
      rwa [hfn] at hspec0
    have hU : U * Uᴴ = (1 : Matrix ι ι ℝ) := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
    have heq : U * Matrix.diagonal (fun i ↦ hM.1.eigenvalues i - c) * Uᴴ =
        M - c • (1 : Matrix ι ι ℝ) := by
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, ← hspec, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU]
    rw [heq] at hUDU
    have hnonneg : 0 ≤ z ⬝ᵥ ((M - c • (1 : Matrix ι ι ℝ)) *ᵥ z) := by
      simpa only [star_trivial] using hUDU.dotProduct_mulVec_nonneg z
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hnonneg
  · rw [not_nonempty_iff] at hne
    refine ⟨1, one_pos, fun z ↦ by simp⟩

private lemma integrable_quadForm_of_memLp {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {μ : Measure Ω} (M : Matrix ι κ ℝ)
    {f : Ω → ι → ℝ} {g : Ω → κ → ℝ}
    (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 μ) (hg : ∀ j, MemLp (fun ω ↦ g ω j) 2 μ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) μ := by
  rw [show (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) = fun ω ↦ ∑ i : ι, f ω i * (M *ᵥ g ω) i from
    funext fun _ ↦ by simp [dotProduct]]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).integrable_mul (memLp_mulVec M hg i)

private lemma integral_dotProduct_eq_zero_of_indepFun
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ι → ℝ} {g : Ω → κ → ℝ} (M : Matrix ι κ ℝ)
    (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 μ) (hg : ∀ j, MemLp (fun ω ↦ g ω j) 2 μ)
    (hg0 : vecMean μ g = 0) (hind : f ⟂ᵢ[μ] g) :
    ∫ ω, f ω ⬝ᵥ (M *ᵥ g ω) ∂μ = 0 := by
  rw [show (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) = fun ω ↦ ∑ i : ι, f ω i * (M *ᵥ g ω) i from
    funext fun _ ↦ by simp [dotProduct],
    integral_finsetSum Finset.univ (f := fun i ω ↦ f ω i * (M *ᵥ g ω) i)
      fun i _ ↦ (hf i).integrable_mul (memLp_mulVec M hg i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hM_meas : Measurable (fun z : κ → ℝ ↦ (M *ᵥ z) i) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hcoord : (fun ω ↦ f ω i) ⟂ᵢ[μ] (fun ω ↦ (M *ᵥ g ω) i) :=
    hind.comp (measurable_pi_apply i) hM_meas
  have hzero : ∫ ω, (M *ᵥ g ω) i ∂μ = 0 := by
    have hi := congr_fun (vecMean_mulVec M (fun j ↦ (hg j).integrable (by simp))) i
    simpa [vecMean_apply, hg0, Matrix.mulVec_zero] using hi
  rw [IndepFun.integral_fun_mul_eq_mul_integral hcoord (hf i).aestronglyMeasurable
    (memLp_mulVec M hg i).aestronglyMeasurable, hzero, mul_zero]

private lemma integral_quadForm_eq_trace_vecCov {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : Matrix ι ι ℝ) {Z : Ω → ι → ℝ}
    (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 μ) (hmean : vecMean μ Z = 0) :
    ∫ ω, Z ω ⬝ᵥ (M *ᵥ Z ω) ∂μ = (M * vecCov μ Z).trace := by
  have hcoord : ∀ i j, ∫ ω, Z ω i * Z ω j ∂μ = vecCov μ Z j i := fun i j ↦ by
    have hcov := covariance_eq_sub (hZ i) (hZ j)
    have hi0 : μ[fun ω ↦ Z ω i] = 0 := by simpa [vecMean_apply] using congr_fun hmean i
    have hj0 : μ[fun ω ↦ Z ω j] = 0 := by simpa [vecMean_apply] using congr_fun hmean j
    rw [hi0, hj0, zero_mul, sub_zero] at hcov
    have hcov' : ∫ ω, Z ω i * Z ω j ∂μ = cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; μ] := hcov.symm
    rw [hcov', covariance_comm, ← vecCov_apply]
  rw [show (fun ω ↦ Z ω ⬝ᵥ (M *ᵥ Z ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (Z ω i * Z ω j) from
    funext fun ω ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
    integral_finsetSum Finset.univ
      (f := fun i ω ↦ ∑ j : ι, M i j * (Z ω i * Z ω j)) fun i _ ↦
        integrable_finsetSum Finset.univ (f := fun j ω ↦ M i j * (Z ω i * Z ω j)) fun j _ ↦
          ((hZ i).integrable_mul (hZ j)).const_mul (M i j)]
  simp_rw [show ∀ i : ι, ∫ ω, ∑ j : ι, M i j * (Z ω i * Z ω j) ∂μ =
      ∑ j : ι, ∫ ω, M i j * (Z ω i * Z ω j) ∂μ from fun i ↦
    integral_finsetSum Finset.univ (f := fun j ω ↦ M i j * (Z ω i * Z ω j)) fun j _ ↦
      ((hZ i).integrable_mul (hZ j)).const_mul (M i j),
    integral_const_mul]
  simp_rw [hcoord]
  rfl

private lemma integrable_and_orthog_quadForm {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M Xi : Matrix ι ι ℝ} (hM : M.IsSymm)
    {x xhat e : Ω → ι → ℝ} (hsplit : ∀ ω, x ω = xhat ω + e ω)
    (hxhat : ∀ i, MemLp (fun ω ↦ xhat ω i) 2 μ) (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 μ)
    (he_mean : vecMean μ e = 0) (he_cov : vecCov μ e = Xi) (hind : xhat ⟂ᵢ[μ] e) :
    ∫ ω, x ω ⬝ᵥ (M *ᵥ x ω) ∂μ = (∫ ω, xhat ω ⬝ᵥ (M *ᵥ xhat ω) ∂μ) + (M * Xi).trace := by
  have hpt : ∀ ω, x ω ⬝ᵥ (M *ᵥ x ω) =
      (xhat ω ⬝ᵥ (M *ᵥ xhat ω) + xhat ω ⬝ᵥ (M *ᵥ e ω)) +
        (e ω ⬝ᵥ (M *ᵥ xhat ω) + e ω ⬝ᵥ (M *ᵥ e ω)) := fun ω ↦ by
    rw [hsplit ω, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have hx1 := integrable_quadForm_of_memLp M hxhat hxhat
  have hc1 := integrable_quadForm_of_memLp M hxhat he
  have hc2 := integrable_quadForm_of_memLp M he hxhat
  have hx2 := integrable_quadForm_of_memLp M he he
  have horth1 : ∫ ω, xhat ω ⬝ᵥ (M *ᵥ e ω) ∂μ = 0 :=
    integral_dotProduct_eq_zero_of_indepFun M hxhat he he_mean hind
  have horth2 : ∫ ω, e ω ⬝ᵥ (M *ᵥ xhat ω) ∂μ = 0 := by
    have hfn : (fun ω ↦ e ω ⬝ᵥ (M *ᵥ xhat ω)) = fun ω ↦ xhat ω ⬝ᵥ (M *ᵥ e ω) :=
      funext fun ω ↦ symm_dotProduct_mulVec_comm hM (xhat ω) (e ω)
    rw [hfn, horth1]
  have herr : ∫ ω, e ω ⬝ᵥ (M *ᵥ e ω) ∂μ = (M * Xi).trace := by
    rw [integral_quadForm_eq_trace_vecCov M he he_mean, he_cov]
  have h1 := integral_add (hx1.add hc1) (hc2.add hx2)
  have h2 := integral_add hx1 hc1
  have h3 := integral_add hc2 hx2
  dsimp only [Pi.add_apply] at h1 h2 h3
  simp_rw [hpt]
  linarith

private lemma measurable_lqgFilteredAndControl_of_noiseOnlyPrefix
    {nx nu ny Ωaux : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [MeasurableSpace Ωaux]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ)
    {π : RandCausalPolicy nu ny Ωaux} (hπ : ∀ s, Measurable (Function.uncurry (π s)))
    (t : ℕ) :
    (∃ f : Ωaux × (Fin (t + 1) → ny → ℝ) → nx → ℝ, Measurable f ∧
      ∀ aux x₀ w v,
        kalmanFilteredState A B C F (lqgOutput A B C π aux x₀ w v)
          (lqgControl A B C π aux x₀ w v) t =
          f (aux, noiseOnlyOutputPrefix A C x₀ w v t)) ∧
    (∃ g : Ωaux × (Fin (t + 1) → ny → ℝ) → nu → ℝ, Measurable g ∧
      ∀ aux x₀ w v,
        lqgControl A B C π aux x₀ w v t = g (aux, noiseOnlyOutputPrefix A C x₀ w v t)) := by
  have hle : ∀ k ≤ t,
      (∃ fy : Ωaux × (Fin (t + 1) → ny → ℝ) → ny → ℝ, Measurable fy ∧
        ∀ aux x₀ w v, lqgOutput A B C π aux x₀ w v k =
          fy (aux, noiseOnlyOutputPrefix A C x₀ w v t)) ∧
      (∃ fu : Ωaux × (Fin (t + 1) → ny → ℝ) → nu → ℝ, Measurable fu ∧
        ∀ aux x₀ w v, lqgControl A B C π aux x₀ w v k =
          fu (aux, noiseOnlyOutputPrefix A C x₀ w v t)) := by
    intro k hk
    obtain ⟨gk, hgk_m, hgk_eq⟩ := exists_measurable_lqgOutputPrefix_of_noiseOnly A B C hπ k
    let proj : Ωaux × (Fin (t + 1) → ny → ℝ) → Ωaux × (Fin (k + 1) → ny → ℝ) :=
      fun p ↦ (p.1, fun r : Fin (k + 1) ↦ p.2 ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_succ hk)⟩)
    have hproj_m : Measurable proj :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun r ↦
        (measurable_pi_apply (⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_succ hk)⟩ :
          Fin (t + 1))).comp measurable_snd)
    have hpref_eq : ∀ aux x₀ w v,
        lqgOutputPrefix A B C π aux x₀ w v k =
          gk (proj (aux, noiseOnlyOutputPrefix A C x₀ w v t)) :=
      fun aux x₀ w v ↦ by
        rw [hgk_eq aux x₀ w v]
        congr 1; ext1
        · rfl
        · funext r; simp [proj, noiseOnlyOutputPrefix_apply]
    refine ⟨⟨fun p ↦ (gk (proj p)) (Fin.last k), (measurable_pi_apply _).comp (hgk_m.comp hproj_m),
        fun aux x₀ w v ↦ by rw [lqgOutput_apply, hpref_eq]⟩,
      ⟨fun p ↦ π k p.1 (gk (proj p)), (hπ k).comp (measurable_fst.prodMk (hgk_m.comp hproj_m)),
        fun aux x₀ w v ↦ by rw [lqgControl_eq, hpref_eq]⟩⟩
  have hxhat : ∀ k ≤ t,
      ∃ fx : Ωaux × (Fin (t + 1) → ny → ℝ) → nx → ℝ, Measurable fx ∧
        ∀ aux x₀ w v,
          kalmanFilteredState A B C F (lqgOutput A B C π aux x₀ w v)
            (lqgControl A B C π aux x₀ w v) k =
            fx (aux, noiseOnlyOutputPrefix A C x₀ w v t) := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨fy, hfy_m, hfy_eq⟩ := (hle 0 (Nat.zero_le t)).1
      refine ⟨fun p ↦ F *ᵥ fy p, ?_, fun aux x₀ w v ↦ by
        simp only [kalmanFilteredState_zero, hfy_eq]⟩
      exact measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp hfy_m)
    | succ k ih =>
      obtain ⟨fx, hfx_m, hfx_eq⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨fy, hfy_m, hfy_eq⟩ := (hle (k + 1) hk).1
      obtain ⟨fu, hfu_m, hfu_eq⟩ := (hle k (Nat.le_of_succ_le hk)).2
      let fx_xp : Ωaux × (Fin (t + 1) → ny → ℝ) → nx → ℝ :=
        fun p ↦ A *ᵥ fx p + B *ᵥ fu p
      have hxp_m : Measurable fx_xp :=
        (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp hfx_m)).add
          (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.mul ((measurable_pi_apply j).comp hfu_m))
      have hres_m : Measurable (fun p ↦ fy p - C *ᵥ fx_xp p) :=
        hfy_m.sub (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp hxp_m))
      refine ⟨fun p ↦ fx_xp p + F *ᵥ (fy p - C *ᵥ fx_xp p),
        hxp_m.add (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp hres_m)),
        fun aux x₀ w v ↦ by
          simp only [kalmanFilteredState_succ, hfx_eq, hfy_eq, hfu_eq, fx_xp]⟩
  exact ⟨hxhat t le_rfl, (hle t le_rfl).2⟩

end MomentHelpers

section GaussianClosedLoopMoments

/-- Any measurable causal policy with finite `lqgExpectedCostENNReal` under positive definite
`(Q, R)` and positive semidefinite `P` (with Gaussian `L^2` shocks `(x₀, w)`) induces coordinatewise
$L^2(\mu)$ closed-loop state `x_t` (`t ≤ T`) and control `u_t` (`t < T`) processes. -/
theorem memLp_closedLoop_of_lqgExpectedCostENNReal_ne_top
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {S SigmaW : Matrix nx nx ℝ}
    {SigmaV : Matrix ny ny ℝ} (T : ℕ)
    {π : RandCausalPolicy nu ny Ωaux} (hπ : ∀ t, Measurable (Function.uncurry (π t)))
    (hQ : Q.PosDef) (hP : P.PosSemidef) (hR : R.PosDef)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v)
    (hfin : lqgExpectedCostENNReal μ A B C Q P R T π aux x₀ w v ≠ ⊤) :
    (∀ t ≤ T, ∀ i, MemLp
      (fun ω ↦ lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t i) 2 μ) ∧
    (∀ t < T, ∀ j, MemLp
      (fun ω ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t j) 2 μ) := by
  have : IsProbabilityMeasure μ := hshocks.hasLaw_x₀.hasGaussianLaw.isProbabilityMeasure
  have hint := integrable_lqgTrajectoryCost_of_lqgExpectedCostENNReal_ne_top A B C T hπ
    hshocks.measurable_aux hshocks.measurable_x₀ hshocks.measurable_w hshocks.measurable_v
    hQ.posSemidef hP hR.posSemidef hfin
  obtain ⟨cQ, hcQ_pos, hcQ⟩ := posDef_quad_lower_bound hQ
  obtain ⟨cR, hcR_pos, hcR⟩ := posDef_quad_lower_bound hR
  have hx_lt : ∀ t < T, ∀ i, MemLp
      (fun ω ↦ lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t i) 2 μ := by
    intro t ht i
    have hm_x : Measurable (fun ω ↦
        lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t i) :=
      (measurable_pi_apply i).comp (measurable_lqgState A B C hπ
        hshocks.measurable_aux hshocks.measurable_x₀ hshocks.measurable_w hshocks.measurable_v t)
    rw [memLp_two_iff_integrable_sq hm_x.aestronglyMeasurable]
    refine (hint.const_mul cQ⁻¹).mono' (hm_x.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcost_ge : lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
        (Q *ᵥ lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) ≤
        lqgTrajectoryCost Q P R T
          (lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω))
          (lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω)) := by
      rw [lqgTrajectoryCost_apply]
      have hterm : lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
          (Q *ᵥ lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) ≤
          lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
            (Q *ᵥ lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) +
          lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
            (R *ᵥ lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) :=
        le_add_of_nonneg_right (posSemidef_quad_nonneg hR.posSemidef _)
      have hsum : lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
          (Q *ᵥ lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) +
          lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
            (R *ᵥ lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) ≤
          ∑ s ∈ Finset.range T,
            (lqgState A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s ⬝ᵥ
              (Q *ᵥ lqgState A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) +
            lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s ⬝ᵥ
              (R *ᵥ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)) :=
        Finset.single_le_sum (fun s _ ↦ add_nonneg (posSemidef_quad_nonneg hQ.posSemidef _)
          (posSemidef_quad_nonneg hR.posSemidef _)) (Finset.mem_range.mpr ht)
      linarith [posSemidef_quad_nonneg hP
        (lqgState A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) T)]
    have hsq : (lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t i) ^ 2 ≤
        lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
          lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t := by
      rw [dotProduct]
      simpa only [sq] using Finset.single_le_sum (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    have hbd := (hcQ _).trans hcost_ge
    rw [← le_inv_mul_iff₀ hcQ_pos] at hbd
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq.trans hbd
  have hu_lt : ∀ t < T, ∀ j, MemLp
      (fun ω ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t j) 2 μ := by
    intro t ht j
    have hm_u : Measurable (fun ω ↦
        lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t j) :=
      (measurable_pi_apply j).comp (measurable_lqgControl A B C hπ
        hshocks.measurable_aux hshocks.measurable_x₀ hshocks.measurable_w hshocks.measurable_v t)
    rw [memLp_two_iff_integrable_sq hm_u.aestronglyMeasurable]
    refine (hint.const_mul cR⁻¹).mono' (hm_u.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcost_ge : lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
        (R *ᵥ lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) ≤
        lqgTrajectoryCost Q P R T
          (lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω))
          (lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω)) := by
      rw [lqgTrajectoryCost_apply]
      have hterm : lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
          (R *ᵥ lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) ≤
          lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
            (Q *ᵥ lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) +
          lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
            (R *ᵥ lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) :=
        le_add_of_nonneg_left (posSemidef_quad_nonneg hQ.posSemidef _)
      have hsum : lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
          (Q *ᵥ lqgState A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) +
          lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
            (R *ᵥ lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) ≤
          ∑ s ∈ Finset.range T,
            (lqgState A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s ⬝ᵥ
              (Q *ᵥ lqgState A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) +
            lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s ⬝ᵥ
              (R *ᵥ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)) :=
        Finset.single_le_sum (fun s _ ↦ add_nonneg (posSemidef_quad_nonneg hQ.posSemidef _)
          (posSemidef_quad_nonneg hR.posSemidef _)) (Finset.mem_range.mpr ht)
      linarith [posSemidef_quad_nonneg hP
        (lqgState A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) T)]
    have hsq : (lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t j) ^ 2 ≤
        lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t ⬝ᵥ
          lqgControl A B C π (aux ω) (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t := by
      rw [dotProduct]
      simpa only [sq] using Finset.single_le_sum (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    have hbd := (hcR _).trans hcost_ge
    rw [← le_inv_mul_iff₀ hcR_pos] at hbd
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq.trans hbd
  refine ⟨fun t ht i ↦ ?_, hu_lt⟩
  rcases Nat.lt_or_eq_of_le ht with ht_lt | rfl
  · exact hx_lt t ht_lt i
  · cases t with
    | zero =>
      have hx₀ := (moments_of_hasLaw_multivariateGaussian hS (m := 0)
        (by simpa only [toLp_zero] using hshocks.hasLaw_x₀)).1
      simpa only [lqgState_zero] using hx₀ i
    | succ T' =>
      have hwT := (moments_of_hasLaw_multivariateGaussian hSigmaW (m := 0)
        (by simpa only [toLp_zero] using hshocks.hasLaw_w T')).1
      simp only [lqgState_succ, Pi.add_apply]
      exact ((memLp_mulVec A (hx_lt T' (Nat.lt_succ_self T')) i).add
        (memLp_mulVec B (hu_lt T' (Nat.lt_succ_self T')) i)).add (hwT i)

/-- **Derivation of `IsStationaryLQGClosedLoopMoments` from Gaussian shocks**: under
`IsGaussianLQGShocks`, the stationary filter DARE `S = kalmanCovStep A C SigmaW SigmaV S`,
nonsingular innovation covariance `C * S * Cᵀ + SigmaV`, positive definite `(Q, R)`, positive
semidefinite `P`, measurable causal policy `π`, and finite `lqgExpectedCostENNReal`, all 14
stationary moment, integrability, and orthogonality identities hold automatically. -/
theorem isStationaryLQGClosedLoopMoments_of_gaussian
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    (μ : Measure Ω) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) {P S SigmaW : Matrix nx nx ℝ}
    {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    (T : ℕ) (π : RandCausalPolicy nu ny Ωaux)
    (hπ : ∀ t, Measurable (Function.uncurry (π t)))
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v)
    (hfin : lqgExpectedCostENNReal μ A B C Q P R T π aux x₀ w v ≠ ⊤) :
    IsStationaryLQGClosedLoopMoments μ A B C Q R P S
      (kalmanInnovStateCov C SigmaV S) (Matrix.kalmanCovUpdate C S SigmaV) SigmaV
      T π aux x₀ w v := by
  have : IsProbabilityMeasure μ := hshocks.hasLaw_x₀.hasGaussianLaw.isProbabilityMeasure
  let F := Matrix.kalmanGain C S SigmaV
  let SigmaNu := kalmanInnovStateCov C SigmaV S
  let Xi := Matrix.kalmanCovUpdate C S SigmaV
  let x : ℕ → Ω → nx → ℝ := fun t ω ↦
    lqgState A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t
  let xhat : ℕ → Ω → nx → ℝ := fun t ω ↦
    kalmanFilteredState A B C F
      (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
      (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t
  let ν : ℕ → Ω → nx → ℝ := fun t ω ↦
    kalmanInnovationNoise A B C F
      (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
      (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t
  let u : ℕ → Ω → nu → ℝ := fun t ω ↦
    lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t
  let err : ℕ → Ω → nx → ℝ := fun t ω ↦
    noiseOnlyError A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t
  let νnat : ℕ → Ω → nx → ℝ := fun t ω ↦
    noiseOnlyInnov A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t
  obtain ⟨hx_mem, hu_mem⟩ :=
    memLp_closedLoop_of_lqgExpectedCostENNReal_ne_top A B C T hπ hQ hP hR hS hSigmaW hshocks hfin
  have herr_mem : ∀ t i, MemLp (fun ω ↦ err t ω i) 2 μ := fun t i ↦
    memLp_noiseOnlyError_of_gaussian A C F hS hSigmaW hSigmaV hshocks t i
  have hνnat_mem : ∀ t i, MemLp (fun ω ↦ νnat t ω i) 2 μ := fun t i ↦
    memLp_noiseOnlyInnov_of_gaussian A C F hS hSigmaW hSigmaV hshocks t i
  have hν_eq : ∀ t ω, ν t ω = νnat t ω := fun t ω ↦
    kalmanInnovationNoise_eq_noiseOnlyInnov A B C F π (aux ω) (x₀ ω)
      (fun r ↦ w r ω) (fun r ↦ v r ω) t
  have hν_mem : ∀ t i, MemLp (fun ω ↦ ν t ω i) 2 μ := fun t i ↦ by
    simpa only [hν_eq] using hνnat_mem t i
  have hx_split : ∀ t ω, x t ω = xhat t ω + err t ω := fun t ω ↦ by
    have hs := lqgState_sub_kalmanFilteredState_eq_noiseOnlyError A B C F π (aux ω) (x₀ ω)
      (fun r ↦ w r ω) (fun r ↦ v r ω) t
    change x t ω - xhat t ω = err t ω at hs
    rw [← hs]; abel
  have hxhat_mem : ∀ t ≤ T, ∀ i, MemLp (fun ω ↦ xhat t ω i) 2 μ := fun t ht i ↦ by
    have hsub : (fun ω ↦ xhat t ω i) = fun ω ↦ x t ω i - err t ω i := funext fun ω ↦ by
      have hs := hx_split t ω
      rw [hs]; simp
    rw [hsub]; exact (hx_mem t ht i).sub (herr_mem t i)
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.posSemidef.1
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.1
  have hxhat_indep_err : ∀ t, xhat t ⟂ᵢ[μ] err t := fun t ↦ by
    obtain ⟨fx, hfx_m, hfx_eq⟩ :=
      (measurable_lqgFilteredAndControl_of_noiseOnlyPrefix A B C F hπ t).1
    have hcomp := (noiseOnlyError_indepFun_aux_noiseOnlyOutputPrefix A C hS hSigmaW hSigmaV hunit
      hS_dare hshocks t).symm.comp hfx_m measurable_id
    have hlhs : (fun ω ↦ fx (aux ω, noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω)
        (fun s ↦ v s ω) t)) = xhat t := by
      funext ω; simp only [xhat, hfx_eq]
    dsimp only [err, F]
    simpa only [Function.comp_def, id_eq, hlhs] using hcomp
  have hx₀_mom := moments_of_hasLaw_multivariateGaussian hS (m := 0)
    (by simpa only [toLp_zero] using hshocks.hasLaw_x₀)
  have hv0_mom := moments_of_hasLaw_multivariateGaussian hSigmaV (m := 0)
    (by simpa only [toLp_zero] using hshocks.hasLaw_v 0)
  have hxhat0_eq : ∀ ω, xhat 0 ω = F *ᵥ (C *ᵥ x₀ ω + v 0 ω) := fun ω ↦ by
    simp only [xhat, kalmanFilteredState_zero, lqgOutput_zero]
  have hxhat0_mean : vecMean μ (xhat 0) = 0 := by
    have h0 : xhat 0 = fun ω ↦ F *ᵥ (C *ᵥ x₀ ω + v 0 ω) := funext hxhat0_eq
    rw [h0, vecMean_mulVec F (X := fun ω ↦ C *ᵥ x₀ ω + v 0 ω)
      (fun j ↦ ((memLp_mulVec C hx₀_mom.1 j).add (hv0_mom.1 j)).integrable (by simp)),
      vecMean_add (fun j ↦ (memLp_mulVec C hx₀_mom.1 j).integrable (by simp))
        (fun j ↦ (hv0_mom.1 j).integrable (by simp)),
      vecMean_mulVec C (fun i ↦ (hx₀_mom.1 i).integrable (by simp)), hx₀_mom.2.1, hv0_mom.2.1]
    simp
  have hxhat0_cov : vecCov μ (xhat 0) = SigmaNu := by
    have hx₀_v0 : x₀ ⟂ᵢ[μ] (v 0) :=
      hshocks.indep_x₀w_v.comp measurable_fst (measurable_pi_apply 0)
    have hxhat0_sub : xhat 0 = fun ω ↦ (F * C) *ᵥ x₀ ω - (-F) *ᵥ v 0 ω := funext fun ω ↦ by
      rw [hxhat0_eq ω, Matrix.mulVec_add, Matrix.neg_mulVec, sub_neg_eq_add, Matrix.mulVec_mulVec]
    dsimp only [SigmaNu]
    rw [hxhat0_sub, vecCov_mulVec_sub_mulVec_indep (F * C) (-F) hx₀_mom.1 hv0_mom.1 hx₀_v0,
      hx₀_mom.2.2, hv0_mom.2.2, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, kalmanInnovStateCov_def, Matrix.kalmanInnovationCov_def,
      Matrix.mul_add, Matrix.add_mul]
    dsimp only [F]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hcross_indep : ∀ t, (fun ω ↦ A *ᵥ xhat t ω + B *ᵥ u t ω) ⟂ᵢ[μ] ν t := fun t ↦ by
    obtain ⟨fx, hfx_m, hfx_eq⟩ :=
      (measurable_lqgFilteredAndControl_of_noiseOnlyPrefix A B C F hπ t).1
    obtain ⟨fu, hfu_m, hfu_eq⟩ :=
      (measurable_lqgFilteredAndControl_of_noiseOnlyPrefix A B C F hπ t).2
    let φ : Ωaux × (Fin (t + 1) → ny → ℝ) → nx → ℝ := fun p ↦ A *ᵥ fx p + B *ᵥ fu p
    have hφ_m : Measurable φ :=
      (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp hfx_m)).add
        (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp hfu_m))
    have hcomp := (noiseOnlyInnov_indepFun_aux_noiseOnlyOutputPrefix A C hS hSigmaW hSigmaV hunit
      hS_dare hshocks t).symm.comp hφ_m measurable_id
    have hlhs : (fun ω ↦ φ (aux ω, noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω)
        (fun s ↦ v s ω) t)) = fun ω ↦ A *ᵥ xhat t ω + B *ᵥ u t ω := by
      funext ω; simp only [φ, xhat, u, hfx_eq, hfu_eq]
    have hrhs : (fun ω ↦ noiseOnlyInnov A C (Matrix.kalmanGain C S SigmaV) (x₀ ω)
        (fun s ↦ w s ω) (fun s ↦ v s ω) t) = ν t := by
      funext ω; exact (hν_eq t ω).symm
    simpa only [Function.comp_def, id_eq, hlhs, hrhs] using hcomp
  refine
    { integrable_stateStage := fun t ht ↦
        integrable_quadForm_of_memLp Q (hx_mem t (le_of_lt ht)) (hx_mem t (le_of_lt ht))
      integrable_stageCost := fun t ht ↦
        (integrable_quadForm_of_memLp Q (hx_mem t (le_of_lt ht)) (hx_mem t (le_of_lt ht))).add
          (integrable_quadForm_of_memLp R (hu_mem t ht) (hu_mem t ht))
      integrable_terminalCost := integrable_quadForm_of_memLp P (hx_mem T le_rfl) (hx_mem T le_rfl)
      integrable_filteredInit :=
        integrable_quadForm_of_memLp P (hxhat_mem 0 (Nat.zero_le T)) (hxhat_mem 0 (Nat.zero_le T))
      integrable_filteredStage := fun t ht ↦
        integrable_quadForm_of_memLp Q (hxhat_mem t (le_of_lt ht)) (hxhat_mem t (le_of_lt ht))
      integrable_filteredTerminal :=
        integrable_quadForm_of_memLp P (hxhat_mem T le_rfl) (hxhat_mem T le_rfl)
      integrable_bellmanGap := fun t ht ↦ by
        have hxhat_next : ∀ i, MemLp (fun ω ↦ (A *ᵥ xhat t ω + B *ᵥ u t ω) i) 2 μ := fun i ↦
          (memLp_mulVec A (hxhat_mem t (le_of_lt ht)) i).add (memLp_mulVec B (hu_mem t ht) i)
        simp only [lqrBellmanGap_apply]
        exact (((integrable_quadForm_of_memLp Q (hxhat_mem t (le_of_lt ht))
          (hxhat_mem t (le_of_lt ht))).add (integrable_quadForm_of_memLp R (hu_mem t ht)
          (hu_mem t ht))).add (integrable_quadForm_of_memLp P hxhat_next hxhat_next)).sub
          (integrable_quadForm_of_memLp P (hxhat_mem t (le_of_lt ht)) (hxhat_mem t (le_of_lt ht)))
      integrable_crossInnov := fun t ht ↦ by
        have hxhat_next : ∀ i, MemLp (fun ω ↦ (A *ᵥ xhat t ω + B *ᵥ u t ω) i) 2 μ := fun i ↦
          (memLp_mulVec A (hxhat_mem t (le_of_lt ht)) i).add (memLp_mulVec B (hu_mem t ht) i)
        exact integrable_quadForm_of_memLp P hxhat_next (hν_mem t)
      integrable_quadInnov := fun t _ ↦ integrable_quadForm_of_memLp P (hν_mem t) (hν_mem t)
      stage_orthog := fun t ht ↦
        integrable_and_orthog_quadForm hQ_symm (hx_split t) (hxhat_mem t (le_of_lt ht))
          (herr_mem t) (vecMean_noiseOnlyError A C hS hSigmaW hSigmaV hunit hS_dare hshocks t)
          (vecCov_noiseOnlyError A C hS hSigmaW hSigmaV hunit hS_dare hshocks t)
          (hxhat_indep_err t)
      terminal_orthog :=
        integrable_and_orthog_quadForm hP_symm (hx_split T) (hxhat_mem T le_rfl)
          (herr_mem T) (vecMean_noiseOnlyError A C hS hSigmaW hSigmaV hunit hS_dare hshocks T)
          (vecCov_noiseOnlyError A C hS hSigmaW hSigmaV hunit hS_dare hshocks T)
          (hxhat_indep_err T)
      init_filtered_cov := by
        rw [integral_quadForm_eq_trace_vecCov P (hxhat_mem 0 (Nat.zero_le T)) hxhat0_mean,
          hxhat0_cov, Matrix.trace_mul_comm]
      crossInnov_orthog := fun t ht ↦ by
        have hxhat_next : ∀ i, MemLp (fun ω ↦ (A *ᵥ xhat t ω + B *ᵥ u t ω) i) 2 μ := fun i ↦
          (memLp_mulVec A (hxhat_mem t (le_of_lt ht)) i).add (memLp_mulVec B (hu_mem t ht) i)
        have hν_fn : ν t = fun ω ↦ noiseOnlyInnov A C (Matrix.kalmanGain C S SigmaV) (x₀ ω)
            (fun s ↦ w s ω) (fun s ↦ v s ω) t := funext (hν_eq t)
        have hν0 : vecMean μ (ν t) = 0 := by
          rw [hν_fn]
          exact vecMean_noiseOnlyInnov A C hS hSigmaW hSigmaV hunit hS_dare hshocks t
        exact integral_dotProduct_eq_zero_of_indepFun P hxhat_next (hν_mem t) hν0 (hcross_indep t)
      quadInnov_cov := fun t _ ↦ by
        have hν_fn : ν t = fun ω ↦ noiseOnlyInnov A C (Matrix.kalmanGain C S SigmaV) (x₀ ω)
            (fun s ↦ w s ω) (fun s ↦ v s ω) t := funext (hν_eq t)
        have hν0 : vecMean μ (ν t) = 0 := by
          rw [hν_fn]
          exact vecMean_noiseOnlyInnov A C hS hSigmaW hSigmaV hunit hS_dare hshocks t
        have hν_cov : vecCov μ (ν t) = SigmaNu := by
          rw [hν_fn]
          exact vecCov_noiseOnlyInnov A C hS hSigmaW hSigmaV hunit hS_dare hshocks t
        rw [integral_quadForm_eq_trace_vecCov P (hν_mem t) hν0, hν_cov, Matrix.trace_mul_comm] }

/-- **Derivation of `IsStationaryLQGClosedLoopMoments` from a stabilizing Kalman filter DARE**:
extracts `S.PosSemidef`, `kalmanCovStep A C SigmaW SigmaV S = S`, and `IsUnit` innovation
covariance from `Matrix.IsStabilizingKalmanDARE` and `(kalmanInnovationCov C S SigmaV).PosDef`. -/
theorem isStationaryLQGClosedLoopMoments_of_kalmanDARE
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    (μ : Measure Ω) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) {P S SigmaW : Matrix nx nx ℝ}
    {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hS_dare : Matrix.IsStabilizingKalmanDARE A C SigmaW SigmaV S)
    (hM_pos : (Matrix.kalmanInnovationCov C S SigmaV).PosDef)
    (T : ℕ) (π : RandCausalPolicy nu ny Ωaux)
    (hπ : ∀ t, Measurable (Function.uncurry (π t)))
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v)
    (hfin : lqgExpectedCostENNReal μ A B C Q P R T π aux x₀ w v ≠ ⊤) :
    IsStationaryLQGClosedLoopMoments μ A B C Q R P S
      (kalmanInnovStateCov C SigmaV S) (Matrix.kalmanCovUpdate C S SigmaV) SigmaV
      T π aux x₀ w v := by
  rw [Matrix.isStabilizingKalmanDARE_iff] at hS_dare
  exact isStationaryLQGClosedLoopMoments_of_gaussian μ A B C Q R hQ hR hP hS_dare.1 hSigmaW
    hSigmaV hM_pos.isUnit hS_dare.2.1 T π hπ aux x₀ w v hshocks hfin

end GaussianClosedLoopMoments

section FeedbackPolicyIntegrability

/-- Under any `IsGaussianLQGShocks` with positive semidefinite covariances, any linear Kalman
feedback policy `kalmanFeedbackPolicy A B C F K` produces coordinatewise $L^2(\mu)$ filtered states,
closed-loop controls, and closed-loop states at every finite horizon step `t`. -/
theorem memLp_kalmanFeedbackPolicy_of_gaussian
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (K : Matrix nu nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    (∀ i, MemLp (fun ω ↦ kalmanFilteredState A B C F
      (fun s ↦ lqgOutput A B C (kalmanFeedbackPolicy A B C F K) (aux ω) (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) s)
      (fun s ↦ lqgControl A B C (kalmanFeedbackPolicy A B C F K) (aux ω) (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) s) t i) 2 μ) ∧
    (∀ j, MemLp (fun ω ↦ lqgControl A B C (kalmanFeedbackPolicy A B C F K) (aux ω) (x₀ ω)
      (fun r ↦ w r ω) (fun r ↦ v r ω) t j) 2 μ) ∧
    (∀ i, MemLp (fun ω ↦ lqgState A B C (kalmanFeedbackPolicy A B C F K) (aux ω) (x₀ ω)
      (fun r ↦ w r ω) (fun r ↦ v r ω) t i) 2 μ) := by
  have : IsProbabilityMeasure μ := hshocks.hasLaw_x₀.hasGaussianLaw.isProbabilityMeasure
  let π := kalmanFeedbackPolicy (Ωaux := Ωaux) A B C F K
  have hx₀ := (moments_of_hasLaw_multivariateGaussian hS (m := 0)
    (by simpa only [toLp_zero] using hshocks.hasLaw_x₀)).1
  have hv0 := (moments_of_hasLaw_multivariateGaussian hSigmaV (m := 0)
    (by simpa only [toLp_zero] using hshocks.hasLaw_v 0)).1
  have hxhat : ∀ k i, MemLp (fun ω ↦ kalmanFilteredState A B C F
      (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
      (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) k i) 2 μ := by
    intro k
    induction k with
    | zero =>
      intro i
      have h0 : ∀ ω, kalmanFilteredState A B C F
          (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
          (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) 0 =
          F *ᵥ (C *ᵥ x₀ ω + v 0 ω) := fun ω ↦ by
        simp only [kalmanFilteredState_zero, lqgOutput_zero]
      simp_rw [h0]
      exact memLp_mulVec F (fun j ↦ (memLp_mulVec C hx₀ j).add (hv0 j)) i
    | succ k ih =>
      intro i
      have hsucc : (fun ω ↦ kalmanFilteredState A B C F
          (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
          (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) (k + 1) i) =
          fun ω ↦ ((A *ᵥ kalmanFilteredState A B C F
              (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
              (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) k +
            B *ᵥ (K *ᵥ kalmanFilteredState A B C F
              (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
              (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) k)) +
            noiseOnlyInnov A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) k) i := by
        funext ω
        rw [kalmanFilteredState_succ_eq_add_innov, lqgControl_kalmanFeedbackPolicy,
          kalmanInnovationNoise_eq_noiseOnlyInnov]
      rw [hsucc]
      exact ((memLp_mulVec A ih i).add (memLp_mulVec B (memLp_mulVec K ih) i)).add
        (memLp_noiseOnlyInnov_of_gaussian A C F hS hSigmaW hSigmaV hshocks k i)
  have hu : ∀ j, MemLp (fun ω ↦ lqgControl A B C π (aux ω) (x₀ ω)
      (fun r ↦ w r ω) (fun r ↦ v r ω) t j) 2 μ := fun j ↦ by
    have heq : (fun ω ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t j) =
        fun ω ↦ (K *ᵥ kalmanFilteredState A B C F
          (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
          (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t) j :=
      funext fun ω ↦ congr_fun (lqgControl_kalmanFeedbackPolicy A B C F K (aux ω) (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) t) j
    rw [heq]
    exact memLp_mulVec K (hxhat t) j
  have hx : ∀ i, MemLp (fun ω ↦ lqgState A B C π (aux ω) (x₀ ω)
      (fun r ↦ w r ω) (fun r ↦ v r ω) t i) 2 μ := fun i ↦ by
    have heq : (fun ω ↦ lqgState A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t i) =
        fun ω ↦ kalmanFilteredState A B C F
            (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
            (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t i +
          noiseOnlyError A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t i := funext fun ω ↦ by
      have hs := lqgState_sub_kalmanFilteredState_eq_noiseOnlyError A B C F π (aux ω) (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) t
      rw [← hs]; simp
    rw [heq]
    exact (hxhat t i).add (memLp_noiseOnlyError_of_gaussian A C F hS hSigmaW hSigmaV hshocks t i)
  exact ⟨hxhat t, hu, hx⟩

/-- Pathwise trajectory cost integrability for any linear Kalman feedback policy under
`IsGaussianLQGShocks`. -/
theorem integrable_lqgTrajectoryCost_kalmanFeedbackPolicy_of_gaussian
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (K : Matrix nu nx ℝ) (Q QT : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef) (T : ℕ)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) :
    Integrable (fun ω ↦ lqgTrajectoryCost Q QT R T
      (lqgState A B C (kalmanFeedbackPolicy A B C F K) (aux ω) (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω))
      (lqgControl A B C (kalmanFeedbackPolicy A B C F K) (aux ω) (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω))) μ := by
  have hm : ∀ t,
      (∀ j, MemLp (fun ω ↦ lqgControl A B C (kalmanFeedbackPolicy A B C F K) (aux ω) (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) t j) 2 μ) ∧
      (∀ i, MemLp (fun ω ↦ lqgState A B C (kalmanFeedbackPolicy A B C F K) (aux ω) (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) t i) 2 μ) := fun t ↦
    ⟨(memLp_kalmanFeedbackPolicy_of_gaussian A B C F K hS hSigmaW hSigmaV hshocks t).2.1,
     (memLp_kalmanFeedbackPolicy_of_gaussian A B C F K hS hSigmaW hSigmaV hshocks t).2.2⟩
  simp only [lqgTrajectoryCost_apply]
  exact (integrable_finsetSum (Finset.range T) fun t _ ↦
    (integrable_quadForm_of_memLp Q (hm t).2 (hm t).2).add
      (integrable_quadForm_of_memLp R (hm t).1 (hm t).1)).add
    (integrable_quadForm_of_memLp QT (hm T).2 (hm T).2)

/-- Unconditional finiteness of `lqgExpectedCostENNReal` for any linear Kalman feedback policy
`kalmanFeedbackPolicy A B C F K` under `IsGaussianLQGShocks` and positive semidefinite weights. -/
theorem lqgExpectedCostENNReal_kalmanFeedbackPolicy_ne_top
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (K : Matrix nu nx ℝ) {Q QT : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosSemidef)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef) (T : ℕ)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) :
    lqgExpectedCostENNReal μ A B C Q QT R T (kalmanFeedbackPolicy A B C F K) aux x₀ w v ≠ ⊤ := by
  rw [lqgExpectedCostENNReal_eq_ofReal A B C T _ aux x₀ w v hQ hQT hR
    (integrable_lqgTrajectoryCost_kalmanFeedbackPolicy_of_gaussian A B C F K Q QT R
      hS hSigmaW hSigmaV T hshocks)]
  exact ENNReal.ofReal_ne_top

/-- Unconditional finiteness of `lqgExpectedCostENNReal` for `lqgOptimalPolicy` under
`IsGaussianLQGShocks` and positive semidefinite weights. -/
theorem lqgExpectedCostENNReal_lqgOptimalPolicy_ne_top
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [Fintype nu] [DecidableEq nu] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) {Q QT : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} (P : Matrix nx nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosSemidef)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef) (T : ℕ)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) :
    lqgExpectedCostENNReal μ A B C Q QT R T (lqgOptimalPolicy A B C F R P) aux x₀ w v ≠ ⊤ := by
  simpa only [lqgOptimalPolicy_def] using
    lqgExpectedCostENNReal_kalmanFeedbackPolicy_ne_top A B C F (-(Matrix.lqrGain A B R P))
      hQ hQT hR hS hSigmaW hSigmaV T hshocks

end FeedbackPolicyIntegrability

section FinTwoGaussianWitness

/-- **Unconditional non-degenerate `Fin 2` Gaussian witness**: constructs a `[Nontrivial]`
probability space `(Ω, μ)` supporting `IsGaussianLQGShocks` with non-diagonal positive definite
`S, P, Q, SigmaW ≻ 0`, non-diagonal `B, C`, Schur-stable `IsStabilizingDARE` and
`IsStabilizingKalmanDARE`, and `IsStationaryLQGClosedLoopMoments` for `lqgOptimalPolicy` derived
purely from `IsGaussianLQGShocks` and the filter DARE. -/
theorem exists_gaussianLQG_moments_fin_two_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (A B C Q R P S SigmaW SigmaV : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Ω → Fin 2 → ℝ) (w v : ℕ → Ω → Fin 2 → ℝ),
      S 0 1 ≠ 0 ∧ P 0 1 ≠ 0 ∧ Q 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ C 0 1 ≠ 0 ∧
      Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧ S.PosDef ∧ SigmaW.PosDef ∧ SigmaV.PosDef ∧
      Matrix.IsStabilizingDARE A B Q R P ∧
      Matrix.IsStabilizingKalmanDARE A C SigmaW SigmaV S ∧
      (Matrix.kalmanInnovationCov C S SigmaV).PosDef ∧
      IsGaussianLQGShocks μ S SigmaW SigmaV (fun _ ↦ ()) x₀ w v ∧
      IsStationaryLQGClosedLoopMoments μ A B C Q R P S
        (kalmanInnovStateCov C SigmaV S) (Matrix.kalmanCovUpdate C S SigmaV) SigmaV 2
        (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P)
        (fun _ ↦ ()) x₀ w v := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, -1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, -1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![(3 : ℝ), 1; 1, 3]
  let P : Matrix (Fin 2) (Fin 2) ℝ := S
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(8 : ℝ), 4]
  let SigmaV : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(8 : ℝ), 4]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (7 / 8 : ℝ) • S
  let SigmaW : Matrix (Fin 2) (Fin 2) ℝ := (7 / 8 : ℝ) • S
  have hS_pos : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    · have hq : z ⬝ᵥ (S *ᵥ z) =
          (z 0 + z 1) ^ 2 + 2 * (z 0) ^ 2 + 2 * (z 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, S, Fin.sum_univ_two]; ring
      have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
        by_contra h; push Not at h; apply hz; ext i; fin_cases i <;> [exact h.1; exact h.2]
      rw [star_trivial, hq]
      rcases hne with h0 | h1
      · linarith [sq_nonneg (z 0 + z 1), sq_pos_of_ne_zero h0, sq_nonneg (z 1)]
      · linarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 0), sq_pos_of_ne_zero h1]
  have hQ_pos : Q.PosDef := hS_pos.smul (by norm_num)
  have hR_pos : R.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_diag : Matrix.kalmanInnovationCov C S SigmaV = Matrix.diagonal ![(16 : ℝ), 8] := by
    rw [Matrix.kalmanInnovationCov_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, C, S, SigmaV] <;> norm_num
  have hM_eq : Matrix.kalmanInnovationCov C S SigmaV = !![(16 : ℝ), 0; 0, 8] := by
    rw [hM_diag]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hMinv : (Matrix.kalmanInnovationCov C S SigmaV)⁻¹ = !![(1 / 16 : ℝ), 0; 0, 1 / 8] := by
    rw [hM_eq]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> simp
  have hM_pos : (Matrix.kalmanInnovationCov C S SigmaV).PosDef := by
    rw [hM_diag]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH_eq : Matrix.lqrControlHessian B R P = !![(16 : ℝ), 0; 0, 8] := by
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, B, R, P, S] <;> simp <;> norm_num
  have hHinv : (Matrix.lqrControlHessian B R P)⁻¹ = !![(1 / 16 : ℝ), 0; 0, 1 / 8] := by
    rw [hH_eq]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> simp
  have hCDARE : Matrix.IsStabilizingDARE A B Q R P := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨hS_pos.posSemidef, ?_, ?_⟩
    · rw [Matrix.riccatiStep_def, hHinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
          A, B, Q, P, S] <;> simp <;> norm_num
    · have hcl : A - B * Matrix.lqrGain A B R P = (1 / 4 : ℝ) • 1 := by
        rw [Matrix.lqrGain_def, hHinv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, A, B, P, S] <;>
          simp <;> norm_num
      rw [hcl]; exact Matrix.isSchurStable_smul_one (by norm_num)
  have hFDARE : Matrix.IsStabilizingKalmanDARE A C SigmaW SigmaV S := by
    rw [Matrix.isStabilizingKalmanDARE_iff]
    refine ⟨hS_pos.posSemidef, ?_, ?_⟩
    · rw [Matrix.kalmanCovStep_def, Matrix.kalmanCovUpdate_def, Matrix.kalmanGain_def, hMinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, A, C, SigmaW, S] <;>
        simp <;> norm_num
    · have hobs : A - A * Matrix.kalmanGain C S SigmaV * C = (1 / 4 : ℝ) • 1 := by
        rw [Matrix.kalmanGain_def, hMinv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, A, C, S] <;>
          simp <;> norm_num
      rw [hobs]; exact Matrix.isSchurStable_smul_one (by norm_num)
  let μFam : Unit ⊕ ℕ ⊕ ℕ → Measure (EuclideanSpace ℝ (Fin 2))
    | Sum.inl () => multivariateGaussian 0 S
    | Sum.inr (Sum.inl _) => multivariateGaussian 0 SigmaW
    | Sum.inr (Sum.inr _) => multivariateGaussian 0 SigmaV
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | _ | _) <;> dsimp only [μFam] <;> infer_instance
  have hSigmaW_pos : SigmaW.PosDef := hS_pos.smul (by norm_num)
  have hSigmaV_pos : SigmaV.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨Ω, mΩ, μ, X, hX_meas, hX_law, hX_ind, hμ⟩ :=
    exists_hasLaw_indepFun (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ EuclideanSpace ℝ (Fin 2)) μFam
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ (X (Sum.inl ()) ω).ofLp
  let w : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inl k)) ω).ofLp
  let v : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inr k)) ω).ofLp
  have hm_x₀ : Measurable x₀ :=
    (PiLp.continuous_ofLp 2 _).measurable.comp (hX_meas (Sum.inl ()))
  have hm_w : ∀ k, Measurable (w k) := fun k ↦
    (PiLp.continuous_ofLp 2 _).measurable.comp (hX_meas (Sum.inr (Sum.inl k)))
  have hm_v : ∀ k, Measurable (v k) := fun k ↦
    (PiLp.continuous_ofLp 2 _).measurable.comp (hX_meas (Sum.inr (Sum.inr k)))
  have hGauss : IsGaussianRealization 0 S (fun _ ↦ SigmaW) (fun _ ↦ SigmaV) μ x₀ w v := by
    refine ⟨by simpa [x₀, μFam, toLp_zero] using hX_law (Sum.inl ()),
      fun k ↦ by simpa [w, μFam] using hX_law (Sum.inr (Sum.inl k)),
      fun k ↦ by simpa [v, μFam] using hX_law (Sum.inr (Sum.inr k)), ?_⟩
    let g : (idx : Unit ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 2) →
        ShockSpace (Fin 2) (Fin 2) (Fin 2) idx
      | Sum.inl _ => ofLp | Sum.inr (Sum.inl _) => ofLp | Sum.inr (Sum.inr _) => ofLp
    have hg_meas : ∀ idx, Measurable (g idx) := by
      rintro (_ | _ | _) <;> exact (PiLp.continuous_ofLp 2 _).measurable
    convert hX_ind.comp g hg_meas using 1; ext idx; rcases idx with ⟨⟨⟩⟩ | k | k <;> rfl
  have hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV (fun _ : Ω ↦ ()) x₀ w v :=
    IsGaussianLQGShocks.of_isGaussianRealization S SigmaW SigmaV
      measurable_const hm_x₀ hm_w hm_v hGauss (indepFun_const_left () _)
  have hNontriv : Nontrivial Ω := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨ω₀⟩ := μ.nonempty_of_neZero
    have hv0 : v 0 = fun _ ↦ v 0 ω₀ := funext fun ω ↦ congr_arg (v 0) (Subsingleton.elim ω ω₀)
    have hcov := (moments_of_hasLaw_multivariateGaussian hSigmaV_pos.posSemidef (m := 0)
      (by simpa only [toLp_zero] using hshocks.hasLaw_v 0)).2.2
    have h00 := congr_fun (congr_fun hcov 0) 0
    rw [hv0, vecCov_const] at h00
    simp [SigmaV] at h00
  have hfin_opt : lqgExpectedCostENNReal μ A B C Q P R 2
      (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P) (fun _ ↦ ()) x₀ w v ≠ ⊤ :=
    lqgExpectedCostENNReal_lqgOptimalPolicy_ne_top A B C (Matrix.kalmanGain C S SigmaV) P
      hQ_pos.posSemidef hS_pos.posSemidef hR_pos.posSemidef hS_pos.posSemidef
      hSigmaW_pos.posSemidef hSigmaV_pos.posSemidef 2 hshocks
  have hmom := isStationaryLQGClosedLoopMoments_of_kalmanDARE μ A B C Q R hQ_pos hR_pos
    hS_pos.posSemidef hSigmaW_pos.posSemidef hSigmaV_pos.posSemidef hFDARE hM_pos 2
    (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P)
    (fun t ↦ measurable_lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P t)
    (fun _ ↦ ()) x₀ w v hshocks hfin_opt
  exact ⟨Ω, mΩ, hNontriv, μ, hμ, A, B, C, Q, R, P, S, SigmaW, SigmaV, x₀, w, v,
    by simp [S], by simp [P, S], by simp [Q, S], by simp [B], by simp [C],
    hQ_pos, hR_pos, hS_pos, hS_pos, hSigmaW_pos, hSigmaV_pos,
    hCDARE, hFDARE, hM_pos, hshocks, hmom⟩

end FinTwoGaussianWitness

end Optimization
