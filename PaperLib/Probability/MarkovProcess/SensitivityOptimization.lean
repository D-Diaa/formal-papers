module

public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Probability.MarkovProcess.ReverseDuality
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Markov Chain Sensitivity, Poisson Potentials, and Optimization

Stationary average reward theory, Poisson equations and normalized performance potentials,
Cao's performance difference equation and parametric sensitivity derivatives, interval optimality
corollaries, and block-upper-Hessenberg stationary factorizations for finite-state continuous-time
Markov chains (`Matrix.IsMarkovGenerator`):

1. **Stationary average reward and continuous-time ergodic limit**:
   `ProbabilityTheory.ctmcAvgReward` and the quantitative and asymptotic Cesàro ergodic averaging
   theorem `ProbabilityTheory.tendsto_cesaro_integral_vecMul_exp_smul` via matrix interval
   integrals and semigroup stochasticity.
2. **Continuous-time Poisson equation and performance potential**:
   `ProbabilityTheory.IsCTMCPoissonPotential`, `ProbabilityTheory.IsNormCTMCPoissonPotential`,
   `ProbabilityTheory.ctmcFundamentalShift`, `ProbabilityTheory.ctmcPotential`, invertibility from
   uniformized unichain structure (`ProbabilityTheory.isUnit_ctmcFundamentalShift_of_isUnichain`),
   stationary recovery, existence and uniqueness of normalized Poisson potentials, and affine reward
   invariance.
3. **Cao's performance difference equation, sensitivity derivative, and interval optimization**:
   `ProbabilityTheory.ctmc_performance_difference`, entrywise matrix-inverse continuity
   (`ProbabilityTheory.continuousAt_inv_of_isUnit`), exact parametric derivative
   `ProbabilityTheory.hasDerivAt_ctmcAvgReward`, and monotonicity, constancy, and
   boundary-optimality corollaries on `[0, 1]`.
4. **Block-upper-Hessenberg stationary factorization**: block stationary recursion and full
   characterization for finite block-upper-Hessenberg generators with level-0 resets.
5. **Non-vacuity and sharpness witnesses**: concrete two-state parameterized Markov generators and
   rewards on `Fin 2` (plus a block-upper-Hessenberg birth-death witness).

## Main declarations

* `ProbabilityTheory.ctmcAvgReward`, `ProbabilityTheory.abs_cesaro_integral_sub_ctmcAvgReward_le`,
  `ProbabilityTheory.tendsto_cesaro_integral_vecMul_exp_smul`.
* `ProbabilityTheory.IsCTMCPoissonPotential`, `ProbabilityTheory.IsNormCTMCPoissonPotential`,
  `ProbabilityTheory.ctmcFundamentalShift`,
  `ProbabilityTheory.isUnit_ctmcFundamentalShift_of_isUnichain`,
  `ProbabilityTheory.stationary_eq_ones_vecMul_inv_ctmcFundamentalShift`,
  `ProbabilityTheory.ctmcPotential`,
  `ProbabilityTheory.isNormCTMCPoissonPotential_ctmcPotential`,
  `ProbabilityTheory.eq_of_isNormCTMCPoissonPotential`,
  `ProbabilityTheory.ctmcPotential_add`, `ProbabilityTheory.ctmcPotential_smul`,
  `ProbabilityTheory.ctmcPotential_const_eq_zero`,
  `ProbabilityTheory.ctmcPotential_affine_reward`.
* `ProbabilityTheory.ctmc_performance_difference`,
  `ProbabilityTheory.continuousAt_inv_of_isUnit`,
  `ProbabilityTheory.hasDerivAt_ctmcAvgReward`,
  `ProbabilityTheory.strictMonoOn_of_deriv_pos_Ioo`,
  `ProbabilityTheory.strictAntiOn_of_deriv_neg_Ioo`,
  `ProbabilityTheory.constOn_of_deriv_zero_Ioo`,
  `ProbabilityTheory.unique_max_one_of_strictMonoOn`,
  `ProbabilityTheory.unique_max_zero_of_strictAntiOn`,
  `ProbabilityTheory.eq_zero_of_isLocalMax_Ioo`.
* `ProbabilityTheory.subBlock`, `ProbabilityTheory.IsBlockUpperHessenberg`,
  `ProbabilityTheory.blockHessenbergStep`,
  `ProbabilityTheory.blockHessenberg_succ_eq_of_vecMul_eq_zero`,
  `ProbabilityTheory.vecMul_eq_zero_iff_blockHessenberg`.
* `ProbabilityTheory.twoStatePerturbedGenerator`, `ProbabilityTheory.twoStatePerturbedReward`.
-/

@[expose] public section

open Filter Finset Matrix
open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Stationary average reward and continuous-time ergodic limit -/

section StationaryAverageReward

variable {S : Type*} [Fintype S]

/-- Stationary average reward `∑ x, π x * f x` of an observable `f : S → ℝ` under weight
vector `π : S → ℝ`. -/
def ctmcAvgReward (π f : S → ℝ) : ℝ :=
  ∑ x : S, π x * f x

/-- Definitional expansion of `ProbabilityTheory.ctmcAvgReward`. -/
lemma ctmcAvgReward_def (π f : S → ℝ) :
    ctmcAvgReward π f = ∑ x : S, π x * f x :=
  rfl

/-- Entrywise sum evaluation of `ProbabilityTheory.ctmcAvgReward`. -/
@[simp, grind =]
lemma ctmcAvgReward_apply (π f : S → ℝ) :
    ctmcAvgReward π f = ∑ x : S, π x * f x :=
  rfl

/-- Dot-product form of `ProbabilityTheory.ctmcAvgReward`. -/
lemma ctmcAvgReward_eq_dotProduct (π f : S → ℝ) :
    ctmcAvgReward π f = π ⬝ᵥ f :=
  rfl

/-- Additivity of `ProbabilityTheory.ctmcAvgReward` in the reward function. -/
lemma ctmcAvgReward_add (π f g : S → ℝ) :
    ctmcAvgReward π (f + g) = ctmcAvgReward π f + ctmcAvgReward π g := by
  simp only [ctmcAvgReward_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `ProbabilityTheory.ctmcAvgReward` in the reward function. -/
lemma ctmcAvgReward_sub (π f g : S → ℝ) :
    ctmcAvgReward π (f - g) = ctmcAvgReward π f - ctmcAvgReward π g := by
  simp only [ctmcAvgReward_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `ProbabilityTheory.ctmcAvgReward` in the reward function. -/
lemma ctmcAvgReward_smul (π : S → ℝ) (c : ℝ) (f : S → ℝ) :
    ctmcAvgReward π (c • f) = c * ctmcAvgReward π f := by
  simp only [ctmcAvgReward_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Average reward of a constant observable under a probability distribution. -/
lemma ctmcAvgReward_const {π : S → ℝ} (hπ : IsProbDist π) (c : ℝ) :
    ctmcAvgReward π (fun _ ↦ c) = c := by
  simp only [ctmcAvgReward_apply, ← Finset.sum_mul, hπ.sum_eq_one, one_mul]

/-- Average reward of `c • (1 : S → ℝ)` under a probability distribution. -/
lemma ctmcAvgReward_smul_one {π : S → ℝ} (hπ : IsProbDist π) (c : ℝ) :
    ctmcAvgReward π (c • (1 : S → ℝ)) = c := by
  simpa [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using ctmcAvgReward_const hπ c

/-- Monotonicity of `ProbabilityTheory.ctmcAvgReward` for nonnegative weight vectors. -/
lemma ctmcAvgReward_mono {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) {f g : S → ℝ}
    (hfg : ∀ x, f x ≤ g x) :
    ctmcAvgReward π f ≤ ctmcAvgReward π g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) (hπ x)

end StationaryAverageReward

section ErgodicLimit

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Quantitative finite-horizon bound for the continuous-time Cesàro average reward when the
Poisson equation `-Q *ᵥ g = f - ctmcAvgReward π f • 1` admits a solution `g`. -/
theorem abs_cesaro_integral_sub_ctmcAvgReward_le {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0)
    {f g : S → ℝ} (hg : -Q *ᵥ g = f - ctmcAvgReward π f • (1 : S → ℝ))
    {μ : S → ℝ} (hμ : IsProbDist μ) {T : ℝ} (hT : 0 < T) :
    |(T⁻¹ * ∫ t in (0 : ℝ)..T, (μ ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f) -
        ctmcAvgReward π f| ≤
      (2 * ∑ x : S, |g x|) / T := by
  set η : ℝ := ctmcAvgReward π f
  have hf_eq : f = η • (1 : S → ℝ) - Q *ᵥ g := by
    ext i
    have hi := congr_fun hg i
    simp only [Matrix.neg_mulVec, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one] at hi ⊢
    linarith
  have hpoint (t : ℝ) :
      (μ ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f - η =
        -(((μ - π) ᵥ* (NormedSpace.exp (t • Q) * Q)) ⬝ᵥ g) := by
    have hπ_exp : π ᵥ* NormedSpace.exp (t • Q) = π :=
      Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπ_stat t
    have hsub_exp : (μ - π) ᵥ* NormedSpace.exp (t • Q) =
        μ ᵥ* NormedSpace.exp (t • Q) - π := by
      rw [Matrix.sub_vecMul, hπ_exp]
    have hones : ((μ - π) ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ (1 : S → ℝ) = 0 := by
      rw [← Matrix.dotProduct_mulVec]
      have hexp1 : NormedSpace.exp (t • Q) *ᵥ (1 : S → ℝ) = 1 := by
        ext i
        simpa [Matrix.mulVec, dotProduct] using Matrix.sum_exp_smul_row_eq_one hQ.row_sum t i
      rw [hexp1]
      simp [dotProduct, Finset.sum_sub_distrib, hμ.sum_eq_one, hπ_prob.sum_eq_one]
    have hassoc : ((μ - π) ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ (Q *ᵥ g) =
        ((μ - π) ᵥ* (NormedSpace.exp (t • Q) * Q)) ⬝ᵥ g := by
      rw [← Matrix.dotProduct_mulVec (μ - π) (NormedSpace.exp (t • Q)) (Q *ᵥ g),
        Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    calc (μ ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f - η
        = (μ ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f - π ⬝ᵥ f := rfl
      _ = ((μ - π) ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f := by
            rw [hsub_exp, sub_dotProduct]
      _ = ((μ - π) ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ (η • (1 : S → ℝ) - Q *ᵥ g) := by
            rw [hf_eq]
      _ = η * (((μ - π) ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ (1 : S → ℝ)) -
            ((μ - π) ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ (Q *ᵥ g) := by
            rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      _ = -(((μ - π) ᵥ* (NormedSpace.exp (t • Q) * Q)) ⬝ᵥ g) := by
            rw [hones, mul_zero, zero_sub, hassoc]
  have hint_f : IntervalIntegrable
      (fun t : ℝ ↦ (μ ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f) MeasureTheory.volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    simp only [dotProduct, Matrix.vecMul]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_apply_apply i j).comp
          (Matrix.continuous_exp_smul Q))).mul continuous_const
  have hint_mat : ∀ i j : S, IntervalIntegrable
      (fun t : ℝ ↦ (NormedSpace.exp (t • Q) * Q) i j) MeasureTheory.volume 0 T :=
    fun i j ↦ Matrix.intervalIntegrable_matrix_mul_apply
      (Matrix.continuous_exp_smul Q) continuous_const 0 T i j
  have hint_eq :
      (∫ t in (0 : ℝ)..T, (μ ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f) - T * η =
        -(((μ - π) ᵥ* (NormedSpace.exp (T • Q) - 1)) ⬝ᵥ g) := by
    have hconst : ∫ _ in (0 : ℝ)..T, η = T * η := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← hconst, ← intervalIntegral.integral_sub hint_f intervalIntegrable_const]
    simp_rw [hpoint, intervalIntegral.integral_neg]
    congr 1
    have hexp_dot : ∀ x : ℝ, (μ - π) ᵥ* (NormedSpace.exp (x • Q) * Q) ⬝ᵥ g =
        ∑ j : S, (∑ i : S, (μ - π) i * (NormedSpace.exp (x • Q) * Q) i j) * g j :=
      fun _ ↦ rfl
    simp_rw [hexp_dot]
    rw [intervalIntegral.integral_finsetSum
      (f := fun j x ↦ (∑ i : S, (μ - π) i * (NormedSpace.exp (x • Q) * Q) i j) * g j)
      fun j _ ↦ by simpa using (IntervalIntegrable.sum Finset.univ fun i _ ↦
        (hint_mat i j).const_mul ((μ - π) i)).mul_const (g j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_finsetSum
      (f := fun i x ↦ (μ - π) i * (NormedSpace.exp (x • Q) * Q) i j)
      fun i _ ↦ by simpa using (hint_mat i j).const_mul ((μ - π) i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hftc := congr_fun (congr_fun
      (Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 T) i) j
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.sub_apply,
      Matrix.matrixIntervalIntegral_apply] at hftc
    rw [← hftc]
    rfl
  have hvec_eq : (μ - π) ᵥ* (NormedSpace.exp (T • Q) - 1) =
      μ ᵥ* NormedSpace.exp (T • Q) - μ := by
    rw [Matrix.sub_vecMul, Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_one,
      Matrix.vecMul_one, Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπ_stat T, sub_self,
      sub_zero]
  have hl1 : ∑ x : S, |(μ ᵥ* NormedSpace.exp (T • Q) - μ) x| ≤ 2 := by
    have hsto := Matrix.sum_abs_vecMul_exp_smul_le hQ hT.le μ
    have hsum_μ : ∑ x : S, |μ x| = 1 := by
      rw [Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg (hμ.nonneg x), hμ.sum_eq_one]
    calc ∑ x : S, |(μ ᵥ* NormedSpace.exp (T • Q) - μ) x|
        ≤ ∑ x : S, (|(μ ᵥ* NormedSpace.exp (T • Q)) x| + |μ x|) :=
          Finset.sum_le_sum fun x _ ↦ abs_sub _ _
      _ = ∑ x : S, |(μ ᵥ* NormedSpace.exp (T • Q)) x| + ∑ x : S, |μ x| :=
          Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add (hsto.trans_eq hsum_μ) hsum_μ.le
      _ = 2 := by norm_num
  have hdot_le : |((μ ᵥ* NormedSpace.exp (T • Q) - μ) ⬝ᵥ g)| ≤ 2 * ∑ x : S, |g x| := by
    set u := μ ᵥ* NormedSpace.exp (T • Q) - μ
    calc |u ⬝ᵥ g|
        = |∑ x : S, u x * g x| := rfl
      _ ≤ ∑ x : S, |u x * g x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : S, |u x| * |g x| := Finset.sum_congr rfl fun x _ ↦ abs_mul _ _
      _ ≤ ∑ x : S, (∑ y : S, |u y|) * |g x| :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun y _ ↦ abs_nonneg (u y)) (Finset.mem_univ x))
            (abs_nonneg (g x))
      _ = (∑ y : S, |u y|) * ∑ x : S, |g x| :=
          (Finset.mul_sum Finset.univ (fun x ↦ |g x|) (∑ y, |u y|)).symm
      _ ≤ 2 * ∑ x : S, |g x| :=
          mul_le_mul_of_nonneg_right hl1 (Finset.sum_nonneg fun x _ ↦ abs_nonneg (g x))
  have hfactor :
      T⁻¹ * (∫ t in (0 : ℝ)..T, (μ ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f) - η =
        T⁻¹ * ((∫ t in (0 : ℝ)..T, (μ ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f) - T * η) := by
    rw [mul_sub, inv_mul_cancel_left₀ hT.ne']
  rw [hfactor, hint_eq, hvec_eq, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr hT), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hdot_le hT.le

/-- **Continuous-time Cesàro ergodic averaging theorem**: for any Markov generator `Q`,
stationary probability distribution `π`, solution `g` to `-Q *ᵥ g = f - ctmcAvgReward π f • 1`,
and initial probability distribution `μ`, the time-averaged expected reward converges to
`ctmcAvgReward π f` as `T → ∞`. -/
theorem tendsto_cesaro_integral_vecMul_exp_smul {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0)
    {f g : S → ℝ} (hg : -Q *ᵥ g = f - ctmcAvgReward π f • (1 : S → ℝ))
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (μ ᵥ* NormedSpace.exp (t • Q)) ⬝ᵥ f)
      atTop (𝓝 (ctmcAvgReward π f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun T : ℝ ↦ (2 * ∑ x : S, |g x|) / T)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simpa [Real.norm_eq_abs] using
    abs_cesaro_integral_sub_ctmcAvgReward_le hQ hπ_prob hπ_stat hg hμ hT

end ErgodicLimit

/-! ### 2. Continuous-time Poisson equation and performance potential -/

section PoissonPotential

/-- A vector `g : S → ℝ` solves the continuous-time Poisson equation for rate matrix `Q`,
stationary distribution `π`, and reward `f` if `-Q *ᵥ g = f - ctmcAvgReward π f • 1`. -/
def IsCTMCPoissonPotential {S : Type*} [Fintype S] (Q : Matrix S S ℝ)
    (π f g : S → ℝ) : Prop :=
  -Q *ᵥ g = f - ctmcAvgReward π f • (1 : S → ℝ)

/-- Definitional expansion of `ProbabilityTheory.IsCTMCPoissonPotential`. -/
lemma isCTMCPoissonPotential_def {S : Type*} [Fintype S] (Q : Matrix S S ℝ)
    (π f g : S → ℝ) :
    IsCTMCPoissonPotential Q π f g = (-Q *ᵥ g = f - ctmcAvgReward π f • (1 : S → ℝ)) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsCTMCPoissonPotential`. -/
@[simp, grind =]
lemma isCTMCPoissonPotential_iff {S : Type*} [Fintype S] (Q : Matrix S S ℝ)
    (π f g : S → ℝ) :
    IsCTMCPoissonPotential Q π f g ↔ -Q *ᵥ g = f - ctmcAvgReward π f • (1 : S → ℝ) :=
  Iff.rfl

/-- A vector `g : S → ℝ` is a `π`-normalized continuous-time Poisson potential for `(Q, π, f)`
if it solves `-Q *ᵥ g = f - ctmcAvgReward π f • 1` and satisfies `π ⬝ᵥ g = 0`. -/
def IsNormCTMCPoissonPotential {S : Type*} [Fintype S] (Q : Matrix S S ℝ)
    (π f g : S → ℝ) : Prop :=
  IsCTMCPoissonPotential Q π f g ∧ π ⬝ᵥ g = 0

/-- Definitional expansion of `ProbabilityTheory.IsNormCTMCPoissonPotential`. -/
lemma isNormCTMCPoissonPotential_def {S : Type*} [Fintype S] (Q : Matrix S S ℝ)
    (π f g : S → ℝ) :
    IsNormCTMCPoissonPotential Q π f g =
      (IsCTMCPoissonPotential Q π f g ∧ π ⬝ᵥ g = 0) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsNormCTMCPoissonPotential`. -/
@[simp, grind =]
lemma isNormCTMCPoissonPotential_iff {S : Type*} [Fintype S] (Q : Matrix S S ℝ)
    (π f g : S → ℝ) :
    IsNormCTMCPoissonPotential Q π f g ↔
      IsCTMCPoissonPotential Q π f g ∧ π ⬝ᵥ g = 0 :=
  Iff.rfl

/-- Rank-one all-ones shifted negative generator `E - Q`, where `E` is the all-ones matrix. -/
def ctmcFundamentalShift {S : Type*} (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of (fun _ _ : S ↦ (1 : ℝ)) - Q

/-- Definitional expansion of `ProbabilityTheory.ctmcFundamentalShift`. -/
lemma ctmcFundamentalShift_def {S : Type*} (Q : Matrix S S ℝ) :
    ctmcFundamentalShift Q = Matrix.of (fun _ _ : S ↦ (1 : ℝ)) - Q :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.ctmcFundamentalShift`. -/
@[simp, grind =]
lemma ctmcFundamentalShift_apply {S : Type*} (Q : Matrix S S ℝ) (i j : S) :
    ctmcFundamentalShift Q i j = 1 - Q i j :=
  rfl

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Invertibility of `ctmcFundamentalShift Q` when a uniformized chain `Q.uniformizedChain Λ`
(`0 < Λ`) is unichain. -/
theorem isUnit_ctmcFundamentalShift_of_isUnichain {Q : Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hP : (Q.uniformizedChain Λ).IsUnichain) :
    IsUnit (ctmcFundamentalShift Q) := by
  have hshift : ctmcFundamentalShift Q =
      Λ • (1 - Q.uniformizedChain Λ + Λ⁻¹ • Matrix.of (fun _ _ : S ↦ (1 : ℝ))) := by
    have hsmul := Matrix.smul_uniformizedChain_sub_one Q hΛ.ne'
    ext i j
    have hij := congr_fun (congr_fun hsmul i) j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul] at hij
    simp only [ctmcFundamentalShift_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    have hcancel : Λ * (Λ⁻¹ * 1) = 1 := by
      rw [mul_one, mul_inv_cancel₀ hΛ.ne']
    linarith
  rw [hshift]
  have hunit_inner := hP.isUnit_one_sub_add_smul_ones (inv_ne_zero hΛ.ne')
  have hunit_alg : IsUnit (algebraMap ℝ (Matrix S S ℝ) Λ) :=
    (Ne.isUnit hΛ.ne').map (algebraMap ℝ (Matrix S S ℝ))
  simpa [Algebra.smul_def] using hunit_alg.mul hunit_inner

/-- Invertibility of `ctmcFundamentalShift Q` for an irreducible finite-state Markov generator
on a nonempty state space. -/
theorem isUnit_ctmcFundamentalShift_of_isIrreducible [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) :
    IsUnit (ctmcFundamentalShift Q) := by
  set Λ : ℝ := Q.maxDepartureRate + 1
  have hΛpos : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have hΛlt (i : S) : Q.departureRate i < Λ := by
    linarith [Matrix.departureRate_le_maxDepartureRate Q i]
  have hPsto := Matrix.isStochasticMatrix_uniformizedChain hQ hΛpos (fun i ↦ (hΛlt i).le)
  have hPirr := (hQ.isPrimitive_uniformizedChain_of_isIrreducible hIrr hΛlt).isIrreducible
  exact isUnit_ctmcFundamentalShift_of_isUnichain hΛpos (hPirr.isUnichain hPsto)

/-- Recovery of the stationary distribution from `(ctmcFundamentalShift Q)⁻¹`:
`π = (fun _ ↦ 1) ᵥ* (ctmcFundamentalShift Q)⁻¹`. -/
theorem stationary_eq_ones_vecMul_inv_ctmcFundamentalShift {Q : Matrix S S ℝ} {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0)
    (hUnit : IsUnit (ctmcFundamentalShift Q)) :
    π = (fun _ ↦ 1) ᵥ* (ctmcFundamentalShift Q)⁻¹ := by
  have hleft : π ᵥ* ctmcFundamentalShift Q = fun _ ↦ 1 := by
    ext j
    have hj := congr_fun hπ_stat j
    simp only [Matrix.vecMul, dotProduct, ctmcFundamentalShift_apply, mul_sub, mul_one,
      Finset.sum_sub_distrib, Pi.zero_apply] at hj ⊢
    rw [hj, hπ_prob.sum_eq_one, sub_zero]
  have hmul : ctmcFundamentalShift Q * (ctmcFundamentalShift Q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  calc π = π ᵥ* (1 : Matrix S S ℝ) := (Matrix.vecMul_one π).symm
    _ = π ᵥ* (ctmcFundamentalShift Q * (ctmcFundamentalShift Q)⁻¹) := by rw [hmul]
    _ = (π ᵥ* ctmcFundamentalShift Q) ᵥ* (ctmcFundamentalShift Q)⁻¹ :=
          (Matrix.vecMul_vecMul _ _ _).symm
    _ = (fun _ ↦ 1) ᵥ* (ctmcFundamentalShift Q)⁻¹ := by rw [hleft]

/-- The `π`-normalized continuous-time performance potential associated with `(Q, π, f)`:
`g₀ - (π ⬝ᵥ g₀) • 1` where `g₀ = (ctmcFundamentalShift Q)⁻¹ *ᵥ (f - ctmcAvgReward π f • 1)`. -/
noncomputable def ctmcPotential (Q : Matrix S S ℝ) (π f : S → ℝ) : S → ℝ :=
  let g₀ := (ctmcFundamentalShift Q)⁻¹ *ᵥ (f - ctmcAvgReward π f • (1 : S → ℝ))
  g₀ - (π ⬝ᵥ g₀) • (1 : S → ℝ)

/-- Definitional expansion of `ProbabilityTheory.ctmcPotential`. -/
lemma ctmcPotential_def (Q : Matrix S S ℝ) (π f : S → ℝ) :
    ctmcPotential Q π f =
      let g₀ := (ctmcFundamentalShift Q)⁻¹ *ᵥ (f - ctmcAvgReward π f • (1 : S → ℝ))
      g₀ - (π ⬝ᵥ g₀) • (1 : S → ℝ) :=
  rfl

/-- Existence of a `π`-normalized Poisson potential: `ctmcPotential Q π f` satisfies
`IsNormCTMCPoissonPotential Q π f (ctmcPotential Q π f)`. -/
theorem isNormCTMCPoissonPotential_ctmcPotential {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0)
    (hUnit : IsUnit (ctmcFundamentalShift Q)) (f : S → ℝ) :
    IsNormCTMCPoissonPotential Q π f (ctmcPotential Q π f) := by
  set b : S → ℝ := f - ctmcAvgReward π f • (1 : S → ℝ)
  set g₀ : S → ℝ := (ctmcFundamentalShift Q)⁻¹ *ᵥ b
  have hπ_rec := stationary_eq_ones_vecMul_inv_ctmcFundamentalShift hπ_prob hπ_stat hUnit
  have hπb : π ⬝ᵥ b = 0 := by
    simp only [b, dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul]
    simp [ctmcAvgReward_apply]
  have hsum_g₀ : ∑ j : S, g₀ j = 0 := by
    have h1g : (fun _ : S ↦ (1 : ℝ)) ⬝ᵥ g₀ = 0 := by
      calc (fun _ : S ↦ (1 : ℝ)) ⬝ᵥ g₀
          = ((fun _ : S ↦ (1 : ℝ)) ᵥ* (ctmcFundamentalShift Q)⁻¹) ⬝ᵥ b :=
            Matrix.dotProduct_mulVec _ _ _
        _ = π ⬝ᵥ b := by rw [← hπ_rec]
        _ = 0 := hπb
    simpa [dotProduct] using h1g
  have hmul : ctmcFundamentalShift Q * (ctmcFundamentalShift Q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hAg₀ : ctmcFundamentalShift Q *ᵥ g₀ = b := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hQg₀ : -Q *ᵥ g₀ = b := by
    ext i
    have hi := congr_fun hAg₀ i
    simp only [Matrix.mulVec, dotProduct, ctmcFundamentalShift_apply, sub_mul, one_mul,
      Finset.sum_sub_distrib, hsum_g₀, zero_sub] at hi
    simpa [Matrix.neg_mulVec, Matrix.mulVec, dotProduct] using hi
  have hQ1 : Q *ᵥ (1 : S → ℝ) = 0 := by
    change Q *ᵥ (fun _ ↦ 1) = 0
    exact hQ.mulVec_const 1
  rw [isNormCTMCPoissonPotential_iff, isCTMCPoissonPotential_iff]
  refine ⟨?_, ?_⟩
  · change -Q *ᵥ (g₀ - (π ⬝ᵥ g₀) • (1 : S → ℝ)) = b
    rw [Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, hQ1, smul_zero, sub_zero,
      ← Matrix.neg_mulVec, hQg₀]
  · change π ⬝ᵥ (g₀ - (π ⬝ᵥ g₀) • (1 : S → ℝ)) = 0
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul, sub_self]

/-- Uniqueness of `π`-normalized continuous-time Poisson potentials when
`ctmcFundamentalShift Q` is invertible. -/
theorem eq_of_isNormCTMCPoissonPotential {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0)
    (hUnit : IsUnit (ctmcFundamentalShift Q)) {f g : S → ℝ}
    (hg : IsNormCTMCPoissonPotential Q π f g) :
    g = ctmcPotential Q π f := by
  have hpot := isNormCTMCPoissonPotential_ctmcPotential hQ hπ_prob hπ_stat hUnit f
  set h : S → ℝ := g - ctmcPotential Q π f
  have hQh : Q *ᵥ h = 0 := by
    have h1 := hg.1
    have h2 := hpot.1
    rw [isCTMCPoissonPotential_iff, Matrix.neg_mulVec] at h1 h2
    rw [Matrix.mulVec_sub]
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hi1 hi2 ⊢
    linarith
  have hπh : π ⬝ᵥ h = 0 := by
    simp only [h, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have h1 := hg.2
    have h2 := hpot.2
    simp only [dotProduct] at h1 h2
    linarith
  have hA1 : ctmcFundamentalShift Q *ᵥ (1 : S → ℝ) = (Fintype.card S : ℝ) • (1 : S → ℝ) := by
    ext i
    have hi := hQ.row_sum i
    simp only [Matrix.mulVec, dotProduct, ctmcFundamentalShift_apply, Pi.one_apply, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.smul_apply,
      smul_eq_mul]
    linarith
  have hinv_mul : (ctmcFundamentalShift Q)⁻¹ * ctmcFundamentalShift Q = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hinv1 : (ctmcFundamentalShift Q)⁻¹ *ᵥ (1 : S → ℝ) =
      (Fintype.card S : ℝ)⁻¹ • (1 : S → ℝ) := by
    have : Nonempty S := hπ_prob.nonempty
    have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc (ctmcFundamentalShift Q)⁻¹ *ᵥ (1 : S → ℝ)
        = (Fintype.card S : ℝ)⁻¹ •
            ((ctmcFundamentalShift Q)⁻¹ *ᵥ ((Fintype.card S : ℝ) • (1 : S → ℝ))) := by
              rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hcard, one_smul]
      _ = (Fintype.card S : ℝ)⁻¹ •
            ((ctmcFundamentalShift Q)⁻¹ *ᵥ (ctmcFundamentalShift Q *ᵥ (1 : S → ℝ))) := by
              rw [hA1]
      _ = (Fintype.card S : ℝ)⁻¹ • (1 : S → ℝ) := by
              rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  have hAh : ctmcFundamentalShift Q *ᵥ h = (∑ j : S, h j) • (1 : S → ℝ) := by
    ext i
    have hi := congr_fun hQh i
    simp only [Matrix.mulVec, dotProduct, ctmcFundamentalShift_apply, sub_mul, one_mul,
      Finset.sum_sub_distrib, Pi.zero_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] at hi ⊢
    linarith
  have hh_const : h = ((∑ j : S, h j) * (Fintype.card S : ℝ)⁻¹) • (1 : S → ℝ) := by
    calc h = ((ctmcFundamentalShift Q)⁻¹ * ctmcFundamentalShift Q) *ᵥ h := by
            rw [hinv_mul, Matrix.one_mulVec]
      _ = (ctmcFundamentalShift Q)⁻¹ *ᵥ (ctmcFundamentalShift Q *ᵥ h) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = (ctmcFundamentalShift Q)⁻¹ *ᵥ ((∑ j : S, h j) • (1 : S → ℝ)) := by rw [hAh]
      _ = ((∑ j : S, h j) * (Fintype.card S : ℝ)⁻¹) • (1 : S → ℝ) := by
            rw [Matrix.mulVec_smul, hinv1, smul_smul]
  set c : ℝ := (∑ j : S, h j) * (Fintype.card S : ℝ)⁻¹
  have hc : c = 0 := by
    have hdot : π ⬝ᵥ (c • (1 : S → ℝ)) = 0 := by rwa [← hh_const]
    simpa [dotProduct, ← Finset.sum_mul, hπ_prob.sum_eq_one] using hdot
  have hh0 : h = 0 := by rw [hh_const, hc, zero_smul]
  exact sub_eq_zero.mp hh0

/-- Additivity of `ProbabilityTheory.ctmcPotential` in the reward function. -/
lemma ctmcPotential_add (Q : Matrix S S ℝ) (π f₁ f₂ : S → ℝ) :
    ctmcPotential Q π (f₁ + f₂) = ctmcPotential Q π f₁ + ctmcPotential Q π f₂ := by
  simp only [ctmcPotential_def]
  have hb : (f₁ + f₂) - ctmcAvgReward π (f₁ + f₂) • (1 : S → ℝ) =
      (f₁ - ctmcAvgReward π f₁ • (1 : S → ℝ)) + (f₂ - ctmcAvgReward π f₂ • (1 : S → ℝ)) := by
    rw [ctmcAvgReward_add, add_smul]
    abel
  rw [hb, Matrix.mulVec_add]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    dotProduct, mul_add, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `ProbabilityTheory.ctmcPotential` in the reward function. -/
lemma ctmcPotential_smul (Q : Matrix S S ℝ) (π : S → ℝ) (c : ℝ) (f : S → ℝ) :
    ctmcPotential Q π (c • f) = c • ctmcPotential Q π f := by
  simp only [ctmcPotential_def]
  have hb : c • f - ctmcAvgReward π (c • f) • (1 : S → ℝ) =
      c • (f - ctmcAvgReward π f • (1 : S → ℝ)) := by
    rw [ctmcAvgReward_smul, smul_sub, smul_smul]
  rw [hb, Matrix.mulVec_smul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, dotProduct]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Constant rewards have zero normalized performance potential under any probability
distribution. -/
lemma ctmcPotential_const_eq_zero (Q : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π) (c : ℝ) :
    ctmcPotential Q π (c • (1 : S → ℝ)) = 0 := by
  simp only [ctmcPotential_def, ctmcAvgReward_smul_one hπ c, sub_self, Matrix.mulVec_zero,
    dotProduct_zero, zero_smul]

/-- Affine reward invariance of `ProbabilityTheory.ctmcPotential`:
`ctmcPotential Q π (R • f₁ - c • 1) = R • ctmcPotential Q π f₁`. -/
lemma ctmcPotential_affine_reward (Q : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π)
    (R c : ℝ) (f₁ : S → ℝ) :
    ctmcPotential Q π (R • f₁ - c • (1 : S → ℝ)) = R • ctmcPotential Q π f₁ := by
  rw [sub_eq_add_neg, ← neg_smul, ctmcPotential_add, ctmcPotential_smul,
    ctmcPotential_const_eq_zero Q hπ (-c), add_zero]

end PoissonPotential

/-! ### 3. Cao's performance difference equation, sensitivity derivative, and optimization -/

section SensitivityAndOptimization

/-- **Cao's performance difference equation**: for any two rate matrices `Q, Q'` and reward
vectors `f, f'`, if `π'` satisfies `π' ᵥ* Q' = 0` and `∑ x, π' x = 1`, and `g` solves the
Poisson equation `-Q *ᵥ g = f - ctmcAvgReward π f • 1`, then
`ctmcAvgReward π' f' - ctmcAvgReward π f = π' ⬝ᵥ ((Q' - Q) *ᵥ g + (f' - f))`. -/
theorem ctmc_performance_difference {S : Type*} [Fintype S] {Q Q' : Matrix S S ℝ}
    {π π' f f' g : S → ℝ} (hπ' : π' ᵥ* Q' = 0) (hsum' : ∑ x : S, π' x = 1)
    (hg : IsCTMCPoissonPotential Q π f g) :
    ctmcAvgReward π' f' - ctmcAvgReward π f = π' ⬝ᵥ ((Q' - Q) *ᵥ g + (f' - f)) := by
  rw [isCTMCPoissonPotential_iff, Matrix.neg_mulVec] at hg
  have hf_eq : f = ctmcAvgReward π f • (1 : S → ℝ) - Q *ᵥ g := by
    ext i
    have hi := congr_fun hg i
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      at hi ⊢
    linarith
  have hQ'g : π' ⬝ᵥ (Q' *ᵥ g) = 0 := by
    rw [Matrix.dotProduct_mulVec, hπ', zero_dotProduct]
  have hη : π' ⬝ᵥ (ctmcAvgReward π f • (1 : S → ℝ)) = ctmcAvgReward π f := by
    simp only [dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.sum_mul,
      hsum', one_mul]
  have hπf : π' ⬝ᵥ f = ctmcAvgReward π f - π' ⬝ᵥ (Q *ᵥ g) := by
    conv_lhs => rhs; rw [hf_eq]
    rw [dotProduct_sub, hη]
  calc ctmcAvgReward π' f' - ctmcAvgReward π f
      = 0 - π' ⬝ᵥ (Q *ᵥ g) +
          (ctmcAvgReward π' f' - (ctmcAvgReward π f - π' ⬝ᵥ (Q *ᵥ g))) := by ring
    _ = π' ⬝ᵥ (Q' *ᵥ g) - π' ⬝ᵥ (Q *ᵥ g) + (π' ⬝ᵥ f' - π' ⬝ᵥ f) := by
          rw [hQ'g, hπf]; rfl
    _ = π' ⬝ᵥ (Q' *ᵥ g - Q *ᵥ g + (f' - f)) := by
          rw [dotProduct_add, dotProduct_sub, dotProduct_sub]
    _ = π' ⬝ᵥ ((Q' - Q) *ᵥ g + (f' - f)) := by rw [Matrix.sub_mulVec]

private lemma continuousAt_matrix_det {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℝ → Matrix S S ℝ} {p₀ : ℝ} (hcont : ContinuousAt A p₀) :
    ContinuousAt (fun p ↦ (A p).det) p₀ := by
  simp_rw [Matrix.det_apply]
  refine tendsto_finsetSum Finset.univ fun σ _ ↦ ?_
  exact (tendsto_finsetProd Finset.univ fun i _ ↦
    (continuous_apply_apply (σ i) i).continuousAt.comp hcont).const_smul _

private lemma continuousAt_matrix_adjugate {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℝ → Matrix S S ℝ} {p₀ : ℝ} (hcont : ContinuousAt A p₀) :
    ContinuousAt (fun p ↦ (A p).adjugate) p₀ := by
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  have hadj : ∀ p : ℝ, (A p).adjugate i j = ((A p).updateRow j (Pi.single i 1)).det :=
    fun p ↦ Matrix.adjugate_apply (A p) i j
  simp_rw [hadj]
  refine continuousAt_matrix_det ?_
  refine continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact continuousAt_const
  · simp only [Matrix.updateRow_ne hr]
    exact (continuous_apply_apply r c).continuousAt.comp hcont

private lemma matrix_inv_eq_inv_det_smul_adjugate {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hdet : M.det ≠ 0) :
    M⁻¹ = M.det⁻¹ • M.adjugate := by
  have hmul : M * (M.det⁻¹ • M.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  calc M⁻¹ = M⁻¹ * (1 : Matrix S S ℝ) := (Matrix.mul_one _).symm
    _ = M⁻¹ * (M * (M.det⁻¹ • M.adjugate)) := by rw [hmul]
    _ = (M⁻¹ * M) * (M.det⁻¹ • M.adjugate) := (Matrix.mul_assoc _ _ _).symm
    _ = M.det⁻¹ • M.adjugate := by
          rw [Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.one_mul]

/-- Local invertibility and continuity of matrix inversion `(A p)⁻¹` near a point `p₀` where
`A` is continuous and `A p₀` is invertible. -/
theorem continuousAt_inv_of_isUnit {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℝ → Matrix S S ℝ} {p₀ : ℝ} (hcont : ContinuousAt A p₀) (hunit : IsUnit (A p₀)) :
    (∀ᶠ p in 𝓝 p₀, IsUnit (A p)) ∧
      Tendsto (fun p ↦ (A p)⁻¹) (𝓝 p₀) (𝓝 (A p₀)⁻¹) := by
  have hdet0 : (A p₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hcont_det : ContinuousAt (fun p ↦ (A p).det) p₀ := continuousAt_matrix_det hcont
  have hev_det : ∀ᶠ p in 𝓝 p₀, (A p).det ≠ 0 := hcont_det.eventually_ne hdet0
  refine ⟨hev_det.mono fun p hp ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hp), ?_⟩
  have hcont_cramer : ContinuousAt (fun p ↦ (A p).det⁻¹ • (A p).adjugate) p₀ :=
    (hcont_det.inv₀ hdet0).smul (continuousAt_matrix_adjugate hcont)
  have heq0 : (A p₀)⁻¹ = (A p₀).det⁻¹ • (A p₀).adjugate :=
    matrix_inv_eq_inv_det_smul_adjugate hdet0
  rw [heq0]
  exact hcont_cramer.tendsto.congr'
    (hev_det.mono fun p hp ↦ (matrix_inv_eq_inv_det_smul_adjugate hp).symm)

/-- **Parametric sensitivity derivative of the stationary average reward**: if `Q` and `f` are
differentiable at `p₀` with derivatives `Q'` and `f'`, `ctmcFundamentalShift (Q p₀)` is
invertible, and `π p` is a stationary probability distribution of `Q p` in a neighborhood of
`p₀`, then `p ↦ ctmcAvgReward (π p) (f p)` has derivative
`π p₀ ⬝ᵥ (Q' *ᵥ ctmcPotential (Q p₀) (π p₀) (f p₀) + f')` at `p₀`. -/
theorem hasDerivAt_ctmcAvgReward {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Q' : Matrix S S ℝ} {π : ℝ → S → ℝ} {f : ℝ → S → ℝ} {f' : S → ℝ}
    {p₀ : ℝ} (hQ_deriv : ∀ i j : S, HasDerivAt (fun p ↦ Q p i j) (Q' i j) p₀)
    (hf_deriv : ∀ i : S, HasDerivAt (fun p ↦ f p i) (f' i) p₀)
    (hUnit : IsUnit (ctmcFundamentalShift (Q p₀)))
    (hev : ∀ᶠ p in 𝓝 p₀, (Q p).IsMarkovGenerator ∧ IsProbDist (π p) ∧ π p ᵥ* Q p = 0) :
    HasDerivAt (fun p ↦ ctmcAvgReward (π p) (f p))
      (π p₀ ⬝ᵥ (Q' *ᵥ ctmcPotential (Q p₀) (π p₀) (f p₀) + f')) p₀ := by
  obtain ⟨hQ₀, hπ₀_prob, hπ₀_stat⟩ := hev.self_of_nhds
  set g : S → ℝ := ctmcPotential (Q p₀) (π p₀) (f p₀)
  have hg_pot : IsCTMCPoissonPotential (Q p₀) (π p₀) (f p₀) g :=
    (isNormCTMCPoissonPotential_ctmcPotential hQ₀ hπ₀_prob hπ₀_stat hUnit (f p₀)).1
  have hcont_shift : ContinuousAt (fun p ↦ ctmcFundamentalShift (Q p)) p₀ := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    simp only [ctmcFundamentalShift_apply]
    exact continuousAt_const.sub (hQ_deriv i j).continuousAt
  obtain ⟨hunit_ev, hinv_tendsto⟩ := continuousAt_inv_of_isUnit hcont_shift hUnit
  have hπ_cont : ContinuousAt π p₀ := by
    have hrec_tendsto : Tendsto
        (fun p ↦ (fun _ : S ↦ (1 : ℝ)) ᵥ* (ctmcFundamentalShift (Q p))⁻¹)
        (𝓝 p₀) (𝓝 ((fun _ : S ↦ (1 : ℝ)) ᵥ* (ctmcFundamentalShift (Q p₀))⁻¹)) := by
      refine tendsto_pi_nhds.mpr fun j ↦ ?_
      simp only [Matrix.vecMul, dotProduct]
      exact tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_const_nhds.mul ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv_tendsto i)) j)
    have hπ₀_rec : π p₀ = (fun _ : S ↦ (1 : ℝ)) ᵥ* (ctmcFundamentalShift (Q p₀))⁻¹ :=
      stationary_eq_ones_vecMul_inv_ctmcFundamentalShift hπ₀_prob hπ₀_stat hUnit
    rw [← hπ₀_rec] at hrec_tendsto
    refine hrec_tendsto.congr' ?_
    filter_upwards [hev, hunit_ev] with p ⟨_, hπp_prob, hπp_stat⟩ hp_unit
    exact (stationary_eq_ones_vecMul_inv_ctmcFundamentalShift hπp_prob hπp_stat hp_unit).symm
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_lim : Tendsto (fun p : ℝ ↦
      ∑ i : S, π p i * (∑ j : S, slope (fun t ↦ Q t i j) p₀ p * g j +
        slope (fun t ↦ f t i) p₀ p))
      (𝓝[≠] p₀) (𝓝 (π p₀ ⬝ᵥ (Q' *ᵥ g + f'))) := by
    simp only [dotProduct, Pi.add_apply, Matrix.mulVec]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    refine (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_apply i).continuousAt.comp hπ_cont)).mul
      ?_
    refine Tendsto.add ?_ (hasDerivAt_iff_tendsto_slope.mp (hf_deriv i))
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      (hasDerivAt_iff_tendsto_slope.mp (hQ_deriv i j)).mul tendsto_const_nhds
  refine hslope_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev] with p ⟨_, hπp_prob, hπp_stat⟩
  have hdiff := ctmc_performance_difference hπp_stat hπp_prob.sum_eq_one hg_pot (f' := f p)
  simp only [slope_def_field, ctmcAvgReward_apply] at hdiff ⊢
  rw [hdiff]
  simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Matrix.mulVec, Matrix.sub_apply]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_assoc]
  congr 1
  rw [add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Strict monotonicity on `[0, 1]` from a strictly positive derivative on `(0, 1)`. -/
theorem strictMonoOn_of_deriv_pos_Ioo {φ φ' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < φ' x) :
    StrictMonoOn φ (Set.Icc 0 1) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab
    (hcont.mono (Set.Icc_subset_Icc ha.1 hb.2))
    (fun x hx ↦ hderiv x (Set.Ioo_subset_Ioo ha.1 hb.2 hx))
  have hc_pos : 0 < φ' c := hpos c (Set.Ioo_subset_Ioo ha.1 hb.2 hc)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub : 0 < φ b - φ a := by
    calc 0 < φ' c * (b - a) := mul_pos hc_pos hba
      _ = ((φ b - φ a) / (b - a)) * (b - a) := by rw [hslope]
      _ = φ b - φ a := div_mul_cancel₀ _ hba.ne'
  exact sub_pos.mp hsub

/-- Strict antitonicity on `[0, 1]` from a strictly negative derivative on `(0, 1)`. -/
theorem strictAntiOn_of_deriv_neg_Ioo {φ φ' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, φ' x < 0) :
    StrictAntiOn φ (Set.Icc 0 1) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab
    (hcont.mono (Set.Icc_subset_Icc ha.1 hb.2))
    (fun x hx ↦ hderiv x (Set.Ioo_subset_Ioo ha.1 hb.2 hx))
  have hc_neg : φ' c < 0 := hneg c (Set.Ioo_subset_Ioo ha.1 hb.2 hc)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub : φ b - φ a < 0 := by
    calc φ b - φ a = ((φ b - φ a) / (b - a)) * (b - a) := (div_mul_cancel₀ _ hba.ne').symm
      _ = φ' c * (b - a) := by rw [hslope]
      _ < 0 := mul_neg_of_neg_of_pos hc_neg hba
  exact sub_neg.mp hsub

/-- Constancy on `[0, 1]` from a vanishing derivative on `(0, 1)`. -/
theorem constOn_of_deriv_zero_Ioo {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ 0 x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, φ x = φ y := by
  have hlt_eq : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a < b → φ a = φ b := by
    intro a ha b hb hab
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hab
      (hcont.mono (Set.Icc_subset_Icc ha.1 hb.2))
      (fun x hx ↦ hderiv x (Set.Ioo_subset_Ioo ha.1 hb.2 hx))
    have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'
    have hsub : φ b - φ a = 0 := by
      calc φ b - φ a = ((φ b - φ a) / (b - a)) * (b - a) := (div_mul_cancel₀ _ hba).symm
        _ = 0 * (b - a) := by rw [← hslope]
        _ = 0 := zero_mul _
    exact (sub_eq_zero.mp hsub).symm
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hlt_eq x hx y hy hxy
  · rfl
  · exact (hlt_eq y hy x hx hyx).symm

/-- Unique global maximization at `1` on `[0, 1]` when `φ` is strictly increasing on `[0, 1]`. -/
theorem unique_max_one_of_strictMonoOn {φ : ℝ → ℝ} (hmono : StrictMonoOn φ (Set.Icc 0 1)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x ≤ φ 1 ∧ (φ x = φ 1 → x = 1) := by
  intro x hx
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact ⟨le_rfl, fun _ ↦ rfl⟩
  · have hlt_val := hmono hx h1 hlt
    exact ⟨hlt_val.le, fun heq ↦ False.elim (hlt_val.ne heq)⟩

/-- Unique global maximization at `0` on `[0, 1]` when `φ` is strictly decreasing on `[0, 1]`. -/
theorem unique_max_zero_of_strictAntiOn {φ : ℝ → ℝ} (hanti : StrictAntiOn φ (Set.Icc 0 1)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x ≤ φ 0 ∧ (φ x = φ 0 → x = 0) := by
  intro x hx
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  rcases eq_or_lt_of_le hx.1 with hzero | hlt
  · exact ⟨hzero ▸ le_rfl, fun _ ↦ hzero.symm⟩
  · have hlt_val := hanti h0 hx hlt
    exact ⟨hlt_val.le, fun heq ↦ False.elim (hlt_val.ne' heq.symm)⟩

/-- First-order interior stationarity: any maximizer on `(0, 1)` where `φ` has derivative `d`
satisfies `d = 0`. -/
theorem eq_zero_of_isLocalMax_Ioo {φ : ℝ → ℝ} {x d : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : IsMaxOn φ (Set.Ioo 0 1) x) (hderiv : HasDerivAt φ d x) :
    d = 0 :=
  (hmax.isLocalMax (isOpen_Ioo.mem_nhds hx)).hasDerivAt_eq_zero hderiv

end SensitivityAndOptimization

/-! ### 4. Block-upper-Hessenberg stationary factorization -/

section BlockUpperHessenberg

/-- Sub-block `Q_{k, j} : Matrix (α k) (α j) ℝ` of a block matrix indexed by
`(k : Fin (K + 1)) × α k`. -/
def subBlock {K : ℕ} {α : Fin (K + 1) → Type*}
    (Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ)
    (k j : Fin (K + 1)) : Matrix (α k) (α j) ℝ :=
  Matrix.of fun i i' ↦ Q ⟨k, i⟩ ⟨j, i'⟩

/-- Definitional expansion of `ProbabilityTheory.subBlock`. -/
lemma subBlock_def {K : ℕ} {α : Fin (K + 1) → Type*}
    (Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ)
    (k j : Fin (K + 1)) :
    subBlock Q k j = Matrix.of fun i i' ↦ Q ⟨k, i⟩ ⟨j, i'⟩ :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.subBlock`. -/
@[simp, grind =]
lemma subBlock_apply {K : ℕ} {α : Fin (K + 1) → Type*}
    (Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ)
    (k j : Fin (K + 1)) (i : α k) (i' : α j) :
    subBlock Q k j i i' = Q ⟨k, i⟩ ⟨j, i'⟩ :=
  rfl

/-- A block matrix `Q` indexed by `(k : Fin (K + 1)) × α k` is **block-upper-Hessenberg (with
level-0 resets)** if every off-block entry `Q ⟨k, i⟩ ⟨j, i'⟩` vanishes whenever
`j.val ≠ 0 ∧ j.val ≠ k.val ∧ j.val ≠ k.val + 1`. -/
def IsBlockUpperHessenberg {K : ℕ} {α : Fin (K + 1) → Type*}
    (Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ) : Prop :=
  ∀ (k j : Fin (K + 1)) (i : α k) (i' : α j),
    j.val ≠ 0 → j.val ≠ k.val → j.val ≠ k.val + 1 → Q ⟨k, i⟩ ⟨j, i'⟩ = 0

/-- Definitional expansion of `ProbabilityTheory.IsBlockUpperHessenberg`. -/
lemma isBlockUpperHessenberg_def {K : ℕ} {α : Fin (K + 1) → Type*}
    (Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ) :
    IsBlockUpperHessenberg Q =
      (∀ (k j : Fin (K + 1)) (i : α k) (i' : α j),
        j.val ≠ 0 → j.val ≠ k.val → j.val ≠ k.val + 1 → Q ⟨k, i⟩ ⟨j, i'⟩ = 0) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsBlockUpperHessenberg`. -/
@[simp, grind =]
lemma isBlockUpperHessenberg_iff {K : ℕ} {α : Fin (K + 1) → Type*}
    (Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ) :
    IsBlockUpperHessenberg Q ↔
      ∀ (k j : Fin (K + 1)) (i : α k) (i' : α j),
        j.val ≠ 0 → j.val ≠ k.val → j.val ≠ k.val + 1 → Q ⟨k, i⟩ ⟨j, i'⟩ = 0 :=
  Iff.rfl

/-- Forward block transition operator `B_k * (-Q_{k+1, k+1})⁻¹` from level `k` to level `k + 1`,
where `B_k = Q_{k, k+1}`. -/
noncomputable def blockHessenbergStep {K : ℕ} {α : Fin (K + 1) → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ)
    (k : Fin K) : Matrix (α k.castSucc) (α k.succ) ℝ :=
  subBlock Q k.castSucc k.succ * (-subBlock Q k.succ k.succ)⁻¹

/-- Definitional expansion of `ProbabilityTheory.blockHessenbergStep`. -/
lemma blockHessenbergStep_def {K : ℕ} {α : Fin (K + 1) → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ)
    (k : Fin K) :
    blockHessenbergStep Q k = subBlock Q k.castSucc k.succ * (-subBlock Q k.succ k.succ)⁻¹ :=
  rfl

private lemma vecMul_sigma_eq_sum {K : ℕ} {α : Fin (K + 1) → Type*}
    [∀ k, Fintype (α k)]
    (Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ)
    (π : ((k : Fin (K + 1)) × α k) → ℝ) (j : Fin (K + 1)) :
    (fun i' : α j ↦ (π ᵥ* Q) ⟨j, i'⟩) =
      ∑ k : Fin (K + 1), (fun i : α k ↦ π ⟨k, i⟩) ᵥ* subBlock Q k j := by
  ext i'
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, subBlock_apply]
  exact Fintype.sum_sigma (fun x : (k : Fin (K + 1)) × α k ↦ π x * Q x ⟨j, i'⟩)

private lemma vecMul_sigma_succ_eq_of_isBlockUpperHessenberg {K : ℕ} {α : Fin (K + 1) → Type*}
    [∀ k, Fintype (α k)]
    {Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ}
    (hQ : IsBlockUpperHessenberg Q)
    (π : ((k : Fin (K + 1)) × α k) → ℝ) (m : Fin K) :
    (fun i' : α m.succ ↦ (π ᵥ* Q) ⟨m.succ, i'⟩) =
      (fun i : α m.castSucc ↦ π ⟨m.castSucc, i⟩) ᵥ* subBlock Q m.castSucc m.succ +
        (fun i : α m.succ ↦ π ⟨m.succ, i⟩) ᵥ* subBlock Q m.succ m.succ := by
  classical
  rw [vecMul_sigma_eq_sum Q π m.succ]
  have hne : m.castSucc ≠ m.succ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp at hv
  have hzero : ∀ k ∈ (Finset.univ : Finset (Fin (K + 1))),
      k ≠ m.castSucc → k ≠ m.succ →
        (fun i : α k ↦ π ⟨k, i⟩) ᵥ* subBlock Q k m.succ = 0 := by
    intro k _ hk1 hk2
    ext i'
    simp only [Matrix.vecMul, dotProduct, subBlock_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv0 : (m.succ : Fin (K + 1)).val ≠ 0 := by simp
    have hvk : (m.succ : Fin (K + 1)).val ≠ k.val := fun h ↦ hk2 (Fin.ext h.symm)
    have hvk1 : (m.succ : Fin (K + 1)).val ≠ k.val + 1 := fun h ↦ hk1 (Fin.ext (by
      simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
      omega))
    rw [hQ k m.succ i i' hv0 hvk hvk1, mul_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m.castSucc)]
  have hm_mem : m.succ ∈ Finset.univ.erase m.castSucc :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m.succ⟩
  rw [← Finset.add_sum_erase _ _ hm_mem]
  have hrest : ∑ k ∈ (Finset.univ.erase m.castSucc).erase m.succ,
      (fun i : α k ↦ π ⟨k, i⟩) ᵥ* subBlock Q k m.succ = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk2 : k ≠ m.succ := Finset.ne_of_mem_erase hk
    have hk1 : k ≠ m.castSucc := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    exact hzero k (Finset.mem_univ k) hk1 hk2
  rw [hrest, add_zero]

/-- **Block-upper-Hessenberg stationary recursion and characterization**: for a
block-upper-Hessenberg matrix `Q` whose diagonal blocks `-Q_{k+1, k+1}` are invertible for all
`k : Fin K`, global stationarity `π ᵥ* Q = 0` holds if and only if the level-`0` boundary
equation `∑ k, π_k ᵥ* Q_{k, 0} = 0` holds and every higher block satisfies
`π_{k+1} = π_k ᵥ* (B_k * (-Q_{k+1, k+1})⁻¹)`. -/
theorem vecMul_eq_zero_iff_blockHessenberg {K : ℕ} {α : Fin (K + 1) → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ}
    (hQ : IsBlockUpperHessenberg Q)
    (hUnit : ∀ k : Fin K, IsUnit (-subBlock Q k.succ k.succ))
    (π : ((k : Fin (K + 1)) × α k) → ℝ) :
    π ᵥ* Q = 0 ↔
      (∑ k : Fin (K + 1), (fun i : α k ↦ π ⟨k, i⟩) ᵥ* subBlock Q k 0 = 0) ∧
        ∀ k : Fin K,
          (fun i : α k.succ ↦ π ⟨k.succ, i⟩) =
            (fun i : α k.castSucc ↦ π ⟨k.castSucc, i⟩) ᵥ* blockHessenbergStep Q k := by
  have hiff_all :
      π ᵥ* Q = 0 ↔
        (fun i' : α 0 ↦ (π ᵥ* Q) ⟨0, i'⟩) = 0 ∧
          ∀ m : Fin K, (fun i' : α m.succ ↦ (π ᵥ* Q) ⟨m.succ, i'⟩) = 0 := by
    constructor
    · intro h
      refine ⟨funext fun i' ↦ congr_fun h ⟨0, i'⟩, fun m ↦ funext fun i' ↦ congr_fun h ⟨m.succ, i'⟩⟩
    · rintro ⟨h0, hs⟩
      ext ⟨j, i'⟩
      induction j using Fin.cases with
      | zero => exact congr_fun h0 i'
      | succ m => exact congr_fun (hs m) i'
  rw [hiff_all, vecMul_sigma_eq_sum Q π 0]
  refine and_congr Iff.rfl (forall_congr' fun m ↦ ?_)
  rw [vecMul_sigma_succ_eq_of_isBlockUpperHessenberg hQ π m]
  set D : Matrix (α m.succ) (α m.succ) ℝ := -subBlock Q m.succ m.succ
  set B : Matrix (α m.castSucc) (α m.succ) ℝ := subBlock Q m.castSucc m.succ
  set v : α m.castSucc → ℝ := fun i ↦ π ⟨m.castSucc, i⟩
  set w : α m.succ → ℝ := fun i ↦ π ⟨m.succ, i⟩
  have hmulR : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp (hUnit m))
  have hmulL : D⁻¹ * D = 1 :=
    Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp (hUnit m))
  have hneg : w ᵥ* subBlock Q m.succ m.succ = -(w ᵥ* D) := by
    rw [Matrix.vecMul_neg, neg_neg]
  change v ᵥ* B + w ᵥ* subBlock Q m.succ m.succ = 0 ↔ w = v ᵥ* (B * D⁻¹)
  rw [hneg]
  constructor
  · intro h
    have hwd : w ᵥ* D = v ᵥ* B := by
      ext i
      have hi := congr_fun h i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
      linarith
    calc w = w ᵥ* (1 : Matrix (α m.succ) (α m.succ) ℝ) := (Matrix.vecMul_one w).symm
      _ = w ᵥ* (D * D⁻¹) := by rw [hmulR]
      _ = (w ᵥ* D) ᵥ* D⁻¹ := (Matrix.vecMul_vecMul _ _ _).symm
      _ = (v ᵥ* B) ᵥ* D⁻¹ := by rw [hwd]
      _ = v ᵥ* (B * D⁻¹) := Matrix.vecMul_vecMul _ _ _
  · intro hw
    have hwd : w ᵥ* D = v ᵥ* B := by
      calc w ᵥ* D = (v ᵥ* (B * D⁻¹)) ᵥ* D := by rw [hw]
        _ = v ᵥ* ((B * D⁻¹) * D) := Matrix.vecMul_vecMul _ _ _
        _ = v ᵥ* (B * (D⁻¹ * D)) := by rw [Matrix.mul_assoc]
        _ = v ᵥ* B := by rw [hmulL, Matrix.mul_one]
    rw [hwd, add_neg_cancel]

/-- Forward block stationary recursion for block-upper-Hessenberg matrices: if `π ᵥ* Q = 0`
and each diagonal block `-Q_{k+1, k+1}` is invertible, then
`π_{k+1} = π_k ᵥ* (B_k * (-Q_{k+1, k+1})⁻¹)` for every `k : Fin K`. -/
theorem blockHessenberg_succ_eq_of_vecMul_eq_zero {K : ℕ} {α : Fin (K + 1) → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {Q : Matrix ((k : Fin (K + 1)) × α k) ((k : Fin (K + 1)) × α k) ℝ}
    (hQ : IsBlockUpperHessenberg Q)
    (hUnit : ∀ k : Fin K, IsUnit (-subBlock Q k.succ k.succ))
    {π : ((k : Fin (K + 1)) × α k) → ℝ} (hstat : π ᵥ* Q = 0) (k : Fin K) :
    (fun i : α k.succ ↦ π ⟨k.succ, i⟩) =
      (fun i : α k.castSucc ↦ π ⟨k.castSucc, i⟩) ᵥ* blockHessenbergStep Q k :=
  ((vecMul_eq_zero_iff_blockHessenberg hQ hUnit π).mp hstat).2 k

end BlockUpperHessenberg

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Parameterized two-state continuous-time Markov generator on `Fin 2` with transition rate
`1 + p` from state `0` to state `1` and rate `1` from state `1` to state `0`. -/
def twoStatePerturbedGenerator (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -(1 + p)
    | 0, 1 => 1 + p
    | 1, 0 => 1
    | 1, 1 => -1

/-- Definitional expansion of `ProbabilityTheory.twoStatePerturbedGenerator`. -/
lemma twoStatePerturbedGenerator_def (p : ℝ) :
    twoStatePerturbedGenerator p =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -(1 + p)
        | 0, 1 => 1 + p
        | 1, 0 => 1
        | 1, 1 => -1 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.twoStatePerturbedGenerator`. -/
@[simp, grind =]
lemma twoStatePerturbedGenerator_apply (p : ℝ) (i j : Fin 2) :
    twoStatePerturbedGenerator p i j =
      match i, j with
      | 0, 0 => -(1 + p)
      | 0, 1 => 1 + p
      | 1, 0 => 1
      | 1, 1 => -1 :=
  rfl

/-- Parameterized reward vector on `Fin 2`: `R * (1 - p)` in state `0` and `0` in state `1`. -/
def twoStatePerturbedReward (R p : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then R * (1 - p) else 0

/-- Definitional expansion of `ProbabilityTheory.twoStatePerturbedReward`. -/
lemma twoStatePerturbedReward_def (R p : ℝ) :
    twoStatePerturbedReward R p = fun i : Fin 2 ↦ if i = 0 then R * (1 - p) else 0 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.twoStatePerturbedReward`. -/
@[simp, grind =]
lemma twoStatePerturbedReward_apply (R p : ℝ) (i : Fin 2) :
    twoStatePerturbedReward R p i = if i = 0 then R * (1 - p) else 0 :=
  rfl

/-- Exact stationary distribution `(1 / (2 + p), (1 + p) / (2 + p))` of
`twoStatePerturbedGenerator p`. -/
noncomputable def twoStatePerturbedStationary (p : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 1 / (2 + p) else (1 + p) / (2 + p)

/-- Entrywise evaluation of `ProbabilityTheory.twoStatePerturbedStationary`. -/
@[simp, grind =]
lemma twoStatePerturbedStationary_apply (p : ℝ) (i : Fin 2) :
    twoStatePerturbedStationary p i = if i = 0 then 1 / (2 + p) else (1 + p) / (2 + p) :=
  rfl

/-- For every `p ≥ -1`, `twoStatePerturbedGenerator p` is a Markov generator on `Fin 2`. -/
theorem isMarkovGenerator_twoStatePerturbedGenerator {p : ℝ} (hp : -1 ≤ p) :
    (twoStatePerturbedGenerator p).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, Fin.forall_fin_two.mpr
    ⟨by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two]⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all; linarith

/-- Negative witness: `twoStatePerturbedGenerator (-2)` fails `Matrix.IsMarkovGenerator` because
its `(0, 1)` off-diagonal entry is `-1 < 0`. -/
theorem not_isMarkovGenerator_twoStatePerturbedGenerator_neg_two :
    ¬ (twoStatePerturbedGenerator (-2)).IsMarkovGenerator := by
  intro h
  have hoff := h.offDiag (show (0 : Fin 2) ≠ 1 by decide)
  norm_num [twoStatePerturbedGenerator_apply] at hoff

/-- For every `p ≥ -1`, `twoStatePerturbedStationary p` is a stationary probability distribution
of `twoStatePerturbedGenerator p`. -/
theorem isProbDist_and_stationary_twoStatePerturbedStationary {p : ℝ} (hp : -1 ≤ p) :
    IsProbDist (twoStatePerturbedStationary p) ∧
      twoStatePerturbedStationary p ᵥ* twoStatePerturbedGenerator p = 0 := by
  have hpos : 0 < 2 + p := by linarith
  refine ⟨⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [twoStatePerturbedStationary_apply, ↓reduceIte]
    exact div_nonneg zero_le_one hpos.le
  · simp only [twoStatePerturbedStationary_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
    exact div_nonneg (by linarith) hpos.le
  · simp only [Fin.sum_univ_two, twoStatePerturbedStationary_apply, ↓reduceIte, Fin.isValue,
      one_ne_zero]
    field_simp
    ring
  · ext j
    fin_cases j <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, twoStatePerturbedStationary_apply,
        twoStatePerturbedGenerator_apply, ↓reduceIte, Fin.isValue, one_ne_zero, Pi.zero_apply] <;>
      field_simp <;>
      ring

/-- For every `p ≥ -1`, `ctmcFundamentalShift (twoStatePerturbedGenerator p)` is invertible. -/
theorem isUnit_ctmcFundamentalShift_twoStatePerturbedGenerator {p : ℝ} (hp : -1 ≤ p) :
    IsUnit (ctmcFundamentalShift (twoStatePerturbedGenerator p)) := by
  have hdet : (ctmcFundamentalShift (twoStatePerturbedGenerator p)).det = 2 * (2 + p) := by
    rw [Matrix.det_fin_two]
    simp [ctmcFundamentalShift_apply, twoStatePerturbedGenerator_apply]
    ring
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  exact Ne.isUnit (by linarith)

/-- Exact closed form of the normalized Poisson potential for `twoStatePerturbedGenerator p` and
`twoStatePerturbedReward R p`: `g 0 = R * (1 - p) * (1 + p) / (2 + p) ^ 2` and
`g 1 = -R * (1 - p) / (2 + p) ^ 2`. -/
theorem ctmcPotential_twoStatePerturbed {R p : ℝ} (hp : -1 ≤ p) :
    ctmcPotential (twoStatePerturbedGenerator p) (twoStatePerturbedStationary p)
      (twoStatePerturbedReward R p) =
        fun i : Fin 2 ↦
          if i = 0 then R * (1 - p) * (1 + p) / (2 + p) ^ 2
          else -(R * (1 - p)) / (2 + p) ^ 2 := by
  have hQ := isMarkovGenerator_twoStatePerturbedGenerator hp
  obtain ⟨hπ_prob, hπ_stat⟩ := isProbDist_and_stationary_twoStatePerturbedStationary hp
  have hUnit := isUnit_ctmcFundamentalShift_twoStatePerturbedGenerator hp
  set g : Fin 2 → ℝ := fun i : Fin 2 ↦
    if i = 0 then R * (1 - p) * (1 + p) / (2 + p) ^ 2
    else -(R * (1 - p)) / (2 + p) ^ 2
  have hpos : 0 < 2 + p := by linarith
  have hnorm : IsNormCTMCPoissonPotential (twoStatePerturbedGenerator p)
      (twoStatePerturbedStationary p) (twoStatePerturbedReward R p) g := by
    rw [isNormCTMCPoissonPotential_iff, isCTMCPoissonPotential_iff]
    refine ⟨funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩), ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.neg_apply,
        twoStatePerturbedGenerator_apply, twoStatePerturbedReward_apply,
        twoStatePerturbedStationary_apply, ctmcAvgReward_apply, g, Pi.sub_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ↓reduceIte, Fin.isValue,
        one_ne_zero]
      field_simp
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.neg_apply,
        twoStatePerturbedGenerator_apply, twoStatePerturbedReward_apply,
        twoStatePerturbedStationary_apply, ctmcAvgReward_apply, g, Pi.sub_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ↓reduceIte, Fin.isValue,
        one_ne_zero]
      field_simp
      ring
    · simp only [dotProduct, Fin.sum_univ_two, twoStatePerturbedStationary_apply, g, ↓reduceIte,
        Fin.isValue, one_ne_zero]
      field_simp
      ring
  exact (eq_of_isNormCTMCPoissonPotential hQ hπ_prob hπ_stat hUnit hnorm).symm

/-- Exact sensitivity derivative `hasDerivAt` and interval optimization / sharpness on `[0, 1]`
for `twoStatePerturbedGenerator` and `twoStatePerturbedReward`:
1. At every `p ≥ 0`, `p ↦ ctmcAvgReward (π p) (f R p)` has derivative `-3 * R / (2 + p) ^ 2`.
2. When `R < 0`, the average reward is strictly increasing on `[0, 1]` and uniquely maximized
   at `p = 1`.
3. When `R > 0`, the average reward is strictly decreasing on `[0, 1]` and uniquely maximized
   at `p = 0`.
4. Sharpness (`R = 0`): when `R = 0`, the average reward is identically `0` on `[0, 1]`. -/
theorem twoStatePerturbed_sensitivity_and_optimality (R : ℝ) :
    (∀ p : ℝ, 0 ≤ p →
      HasDerivAt
        (fun t ↦ ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward R t))
        (-3 * R / (2 + p) ^ 2) p) ∧
    (R < 0 → StrictMonoOn
      (fun t ↦ ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward R t))
      (Set.Icc 0 1)) ∧
    (0 < R → StrictAntiOn
      (fun t ↦ ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward R t))
      (Set.Icc 0 1)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward 0 t) = 0) := by
  have havg (S_R t : ℝ) (ht : 0 ≤ t) :
      ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward S_R t) =
        S_R * (1 - t) / (2 + t) := by
    have hpos : 0 < 2 + t := by linarith
    simp only [ctmcAvgReward_apply, Fin.sum_univ_two, twoStatePerturbedStationary_apply,
      twoStatePerturbedReward_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
    field_simp
    ring
  have hderiv_all (S_R p : ℝ) (hp : -1 < p) :
      HasDerivAt
        (fun t ↦ ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward S_R t))
        (-3 * S_R / (2 + p) ^ 2) p := by
    have hQ_deriv : ∀ i j : Fin 2,
        HasDerivAt (fun t ↦ twoStatePerturbedGenerator t i j)
          (Matrix.of (fun i j : Fin 2 ↦
            match i, j with | 0, 0 => (-1 : ℝ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0) i j) p := by
      rw [Fin.forall_fin_two]
      refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · exact ((hasDerivAt_id p).const_add (1 : ℝ)).neg
      · exact (hasDerivAt_id p).const_add (1 : ℝ)
      · exact hasDerivAt_const p 1
      · exact hasDerivAt_const p (-1)
    have hf_deriv : ∀ i : Fin 2,
        HasDerivAt (fun t ↦ twoStatePerturbedReward S_R t i)
          (if i = 0 then -S_R else 0) p := by
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · convert ((hasDerivAt_id p).const_sub (1 : ℝ)).const_mul S_R using 1
        · ext t; simp
        · simp
      · exact hasDerivAt_const p 0
    have hUnit := isUnit_ctmcFundamentalShift_twoStatePerturbedGenerator hp.le
    have hev : ∀ᶠ t in 𝓝 p,
        (twoStatePerturbedGenerator t).IsMarkovGenerator ∧
          IsProbDist (twoStatePerturbedStationary t) ∧
          twoStatePerturbedStationary t ᵥ* twoStatePerturbedGenerator t = 0 := by
      filter_upwards [eventually_gt_nhds hp] with t ht
      exact ⟨isMarkovGenerator_twoStatePerturbedGenerator ht.le,
        isProbDist_and_stationary_twoStatePerturbedStationary ht.le⟩
    have hd := hasDerivAt_ctmcAvgReward hQ_deriv hf_deriv hUnit hev
    have hpos : 0 < 2 + p := by linarith
    have hval :
        (twoStatePerturbedStationary p ⬝ᵥ
          ((Matrix.of fun i j : Fin 2 ↦
            match i, j with | 0, 0 => (-1 : ℝ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0) *ᵥ
            ctmcPotential (twoStatePerturbedGenerator p) (twoStatePerturbedStationary p)
              (twoStatePerturbedReward S_R p) +
            fun i : Fin 2 ↦ if i = 0 then -S_R else 0)) =
          -3 * S_R / (2 + p) ^ 2 := by
      rw [ctmcPotential_twoStatePerturbed hp.le]
      simp only [dotProduct, Pi.add_apply, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
        twoStatePerturbedStationary_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
      field_simp
      ring
    rwa [hval] at hd
  have hcont_Icc (S_R : ℝ) : ContinuousOn
      (fun t ↦ ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward S_R t))
      (Set.Icc 0 1) := by
    intro t ht
    exact (hderiv_all S_R t (by linarith [ht.1])).continuousAt.continuousWithinAt
  refine ⟨fun p hp ↦ hderiv_all R p (by linarith), fun hR ↦ ?_, fun hR ↦ ?_, fun t ht ↦ ?_⟩
  · refine strictMonoOn_of_deriv_pos_Ioo (hcont_Icc R)
      (fun x hx ↦ hderiv_all R x (by linarith [hx.1])) fun x hx ↦ ?_
    have hpos : 0 < (2 + x) ^ 2 := sq_pos_of_pos (by linarith [hx.1])
    exact div_pos (by linarith) hpos
  · refine strictAntiOn_of_deriv_neg_Ioo (hcont_Icc R)
      (fun x hx ↦ hderiv_all R x (by linarith [hx.1])) fun x hx ↦ ?_
    have hpos : 0 < (2 + x) ^ 2 := sq_pos_of_pos (by linarith [hx.1])
    exact div_neg_of_neg_of_pos (by linarith) hpos
  · rw [havg 0 t ht.1, zero_mul, zero_div]

/-- Concrete `K = 1` block-upper-Hessenberg birth-death witness instantiating
`vecMul_eq_zero_iff_blockHessenberg` and `blockHessenberg_succ_eq_of_vecMul_eq_zero`. -/
theorem blockHessenberg_birthDeath_witness :
    let α : Fin 2 → Type := fun _ ↦ Fin 1
    let Q : Matrix ((k : Fin 2) × α k) ((k : Fin 2) × α k) ℝ :=
      Matrix.of fun ⟨k, _⟩ ⟨j, _⟩ ↦
        match k.val, j.val with
        | 0, 0 => -2
        | 0, 1 => 2
        | 1, 0 => 3
        | 1, 1 => -3
        | _, _ => 0
    let π : ((k : Fin 2) × α k) → ℝ := fun ⟨k, _⟩ ↦ if k.val = 0 then 3 / 5 else 2 / 5
    IsBlockUpperHessenberg Q ∧
      (∀ k : Fin 1, IsUnit (-subBlock Q k.succ k.succ)) ∧
      π ᵥ* Q = 0 ∧
      (fun i : α (0 : Fin 1).succ ↦ π ⟨(0 : Fin 1).succ, i⟩) =
        (fun i : α (0 : Fin 1).castSucc ↦ π ⟨(0 : Fin 1).castSucc, i⟩) ᵥ*
          blockHessenbergStep Q 0 := by
  intro α Q π
  have hQ : IsBlockUpperHessenberg Q := by
    intro k j _ _ hj0 hjk hjk1
    fin_cases k <;> fin_cases j <;> simp_all
  have hUnit : ∀ k : Fin 1, IsUnit (-subBlock Q k.succ k.succ) := by
    rw [Fin.forall_fin_one]
    have hdet : (-subBlock Q (0 : Fin 1).succ (0 : Fin 1).succ).det = 3 := by
      rw [Matrix.det_unique]
      simp [subBlock_apply, Q]
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact Ne.isUnit (by norm_num)
  have hstat : π ᵥ* Q = 0 := by
    ext ⟨j, i'⟩
    fin_cases j <;> fin_cases i' <;>
      simp [Matrix.vecMul, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, Q, π] <;>
      norm_num
  exact ⟨hQ, hUnit, hstat, blockHessenberg_succ_eq_of_vecMul_eq_zero hQ hUnit hstat 0⟩

/-- Boundary optimality, Cao performance difference, and Cesàro ergodic averaging witnesses on
`Fin 2` for `twoStatePerturbedGenerator` and `twoStatePerturbedReward`. -/
theorem twoStatePerturbed_boundary_optima_and_difference :
    (∀ R : ℝ, R < 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward R t) ≤
        ctmcAvgReward (twoStatePerturbedStationary 1) (twoStatePerturbedReward R 1) ∧
      (ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward R t) =
        ctmcAvgReward (twoStatePerturbedStationary 1) (twoStatePerturbedReward R 1) → t = 1)) ∧
    (∀ R : ℝ, 0 < R → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward R t) ≤
        ctmcAvgReward (twoStatePerturbedStationary 0) (twoStatePerturbedReward R 0) ∧
      (ctmcAvgReward (twoStatePerturbedStationary t) (twoStatePerturbedReward R t) =
        ctmcAvgReward (twoStatePerturbedStationary 0) (twoStatePerturbedReward R 0) → t = 0)) ∧
    (ctmcAvgReward (twoStatePerturbedStationary 1) (twoStatePerturbedReward 1 1) -
        ctmcAvgReward (twoStatePerturbedStationary 0) (twoStatePerturbedReward 1 0) =
      twoStatePerturbedStationary 1 ⬝ᵥ
        ((twoStatePerturbedGenerator 1 - twoStatePerturbedGenerator 0) *ᵥ
          ctmcPotential (twoStatePerturbedGenerator 0) (twoStatePerturbedStationary 0)
            (twoStatePerturbedReward 1 0) +
          (twoStatePerturbedReward 1 1 - twoStatePerturbedReward 1 0))) ∧
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        (twoStatePerturbedStationary 1 ᵥ*
          NormedSpace.exp (t • twoStatePerturbedGenerator 0)) ⬝ᵥ
          twoStatePerturbedReward 1 0)
      atTop (𝓝 (ctmcAvgReward (twoStatePerturbedStationary 0)
        (twoStatePerturbedReward 1 0))) := by
  have hQ0 := isMarkovGenerator_twoStatePerturbedGenerator (by norm_num : (-1 : ℝ) ≤ 0)
  obtain ⟨hπ0_prob, hπ0_stat⟩ :=
    isProbDist_and_stationary_twoStatePerturbedStationary (by norm_num : (-1 : ℝ) ≤ 0)
  obtain ⟨hπ1_prob, hπ1_stat⟩ :=
    isProbDist_and_stationary_twoStatePerturbedStationary (by norm_num : (-1 : ℝ) ≤ 1)
  have hUnit0 :=
    isUnit_ctmcFundamentalShift_twoStatePerturbedGenerator (by norm_num : (-1 : ℝ) ≤ 0)
  have hpot := isNormCTMCPoissonPotential_ctmcPotential hQ0 hπ0_prob hπ0_stat hUnit0
    (twoStatePerturbedReward 1 0)
  refine ⟨fun R hR ↦ unique_max_one_of_strictMonoOn
      ((twoStatePerturbed_sensitivity_and_optimality R).2.1 hR),
    fun R hR ↦ unique_max_zero_of_strictAntiOn
      ((twoStatePerturbed_sensitivity_and_optimality R).2.2.1 hR),
    ctmc_performance_difference hπ1_stat hπ1_prob.sum_eq_one hpot.1,
    tendsto_cesaro_integral_vecMul_exp_smul hQ0 hπ0_prob hπ0_stat hpot.1 hπ1_prob⟩

end Witnesses

end ProbabilityTheory
