module

public import PaperLib.Probability.MarkovProcess.ResolventMatrix
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Probability.MarkovProcess.ContinuousMixing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Transient Cumulative Markov Rewards, Volterra Renewal, and Laplace Equations

Develops the transient cumulative Markov reward calculus
`V(t) = ∫ u in 0..t, NormedSpace.exp (u • Q) *ᵥ r` on finite-state continuous-time Markov chains
(building on `PaperLib.Probability.MarkovProcess.ResolventMatrix`):

1. **Effective reward rate and cumulative reward properties** (`ProbabilityTheory.ctmcRewardRate`,
   `ProbabilityTheory.ctmcCumReward`): holding-plus-jump reward rate, linearity and time-rate
   rescaling, nonnegativity and monotonicity under Metzler generators, linear growth
   `‖V(t)‖ ≤ t * ‖r‖` under Markov generators, semigroup additivity, and two-stage
   piecewise-homogeneous Markov composition.
2. **Differential equation, uniqueness, first-step conditioning, and Volterra renewal**
   (`ProbabilityTheory.ctmcCondFirstJump`): affine ODE `V'(t) = r + Q *ᵥ V(t)` with `V(0) = 0`
   and uniqueness on `[0, t]` and `ℝ`, first-step conditioning against
   `expMeasure (departureRate Q i)` yielding the Volterra renewal equation (and `r i * t` at
   absorbing states where `departureRate Q i = 0`).
3. **Laplace transform of cumulative reward and Lerch uniqueness**
   (`ProbabilityTheory.ctmcCumRewardLaplace`): integrability on `(0, ∞)` for `0 < s`, the
   resolvent linear system `(s • 1 - Q) *ᵥ \tilde{V}(s) = s⁻¹ • r` and componentwise departure-rate
   equations, and time-domain uniqueness via Lerch's theorem.
4. **Positive and sharpness witnesses** on `Matrix.flipGeneratorFinTwo` (`0 < s` vs `s = 0`) and
   `1 : Matrix (Fin 2) (Fin 2) ℝ` (failing `Matrix.IsMarkovGenerator`).

## Main declarations

* `ProbabilityTheory.ctmcRewardRate`, `ProbabilityTheory.ctmcCumReward`,
  `ProbabilityTheory.ctmcCumReward_add`, `ProbabilityTheory.ctmcCumReward_smul`,
  `ProbabilityTheory.ctmcCumReward_nonneg`, `ProbabilityTheory.norm_ctmcCumReward_le`,
  `ProbabilityTheory.ctmcCumReward_add_time`,
  `ProbabilityTheory.integral_vecMul_exp_smul_dotProduct`,
  `ProbabilityTheory.twoStageCumReward_eq`.
* `ProbabilityTheory.hasDerivAt_ctmcCumReward`,
  `ProbabilityTheory.eq_ctmcCumReward_of_hasDerivAt_of_Ioo`,
  `ProbabilityTheory.ctmcCondFirstJump`,
  `ProbabilityTheory.integral_ctmcCondFirstJump_expMeasure`,
  `ProbabilityTheory.ctmcCumReward_eq_volterra_of_pos_departureRate`,
  `ProbabilityTheory.ctmcCumReward_eq_integral_ctmcCondFirstJump_expMeasure`,
  `ProbabilityTheory.ctmcCumReward_eq_mul_of_departureRate_eq_zero`.
* `ProbabilityTheory.ctmcCumRewardLaplace`,
  `ProbabilityTheory.integrableOn_exp_neg_mul_ctmcCumReward_apply`,
  `ProbabilityTheory.ctmcResolventMat_mulVec_ctmcCumRewardLaplace`,
  `ProbabilityTheory.ctmcCumRewardLaplace_eq_smul_inv_mulVec`,
  `ProbabilityTheory.eqOn_ctmcCumReward_of_resolvent_laplace_eq`,
  `ProbabilityTheory.eq_ctmcCumReward_on_Ici_of_resolvent_laplace_eq`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Transient cumulative Markov reward, linearity, growth, and composition -/

section RewardRateAndCumReward
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Effective CTMC reward rate `r(i) = h(i) + ∑_{j ≠ i} Q(i, j) * c(i, j)` combining a state
holding rate `h` and jump-transition costs/rewards `c`. -/
def ctmcRewardRate (Q : Matrix S S ℝ) (h : S → ℝ) (c : S → S → ℝ) (i : S) : ℝ :=
  h i + ∑ j ∈ Finset.univ.erase i, Q i j * c i j

/-- Definitional expansion of `ProbabilityTheory.ctmcRewardRate`. -/
theorem ctmcRewardRate_def (Q : Matrix S S ℝ) (h : S → ℝ) (c : S → S → ℝ) :
    ctmcRewardRate Q h c = fun i ↦ h i + ∑ j ∈ Finset.univ.erase i, Q i j * c i j := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ctmcRewardRate`. -/
@[simp, grind =] theorem ctmcRewardRate_apply (Q : Matrix S S ℝ) (h : S → ℝ) (c : S → S → ℝ)
    (i : S) : ctmcRewardRate Q h c i = h i + ∑ j ∈ Finset.univ.erase i, Q i j * c i j := rfl

/-- With zero jump costs, `ctmcRewardRate` reduces to the holding rate `h`. -/
@[simp] theorem ctmcRewardRate_zero_cost (Q : Matrix S S ℝ) (h : S → ℝ) :
    ctmcRewardRate Q h 0 = h := by ext i; simp [ctmcRewardRate_apply]

/-- Additivity of `ProbabilityTheory.ctmcRewardRate` in `(h, c)`. -/
theorem ctmcRewardRate_add (Q : Matrix S S ℝ) (h₁ h₂ : S → ℝ) (c₁ c₂ : S → S → ℝ) :
    ctmcRewardRate Q (h₁ + h₂) (c₁ + c₂) = ctmcRewardRate Q h₁ c₁ + ctmcRewardRate Q h₂ c₂ := by
  ext i; simp only [ctmcRewardRate_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `ProbabilityTheory.ctmcRewardRate` in `(h, c)`. -/
theorem ctmcRewardRate_smul (Q : Matrix S S ℝ) (a : ℝ) (h : S → ℝ) (c : S → S → ℝ) :
    ctmcRewardRate Q (a • h) (a • c) = a • ctmcRewardRate Q h c := by
  ext i; simp only [ctmcRewardRate_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Nonnegativity of `ProbabilityTheory.ctmcRewardRate` for a Metzler matrix `Q`, nonnegative
holding rate `h`, and nonnegative off-diagonal jump costs `c`. -/
theorem ctmcRewardRate_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMetzler) {h : S → ℝ}
    (hh : ∀ i, 0 ≤ h i) {c : S → S → ℝ} (hc : ∀ i j, i ≠ j → 0 ≤ c i j) (i : S) :
    0 ≤ ctmcRewardRate Q h c i := by
  rw [ctmcRewardRate_apply]
  refine add_nonneg (hh i) (Finset.sum_nonneg fun j hj ↦ ?_)
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  exact mul_nonneg (hQ.offDiag hij) (hc i j hij)

/-- At an absorbing state (`Matrix.departureRate Q i = 0`) of a Metzler matrix `Q`, every
off-diagonal rate `Q i j` vanishes and `ctmcRewardRate Q h c i = h i`. -/
theorem ctmcRewardRate_eq_h_of_departureRate_eq_zero {Q : Matrix S S ℝ} (hQ : Q.IsMetzler)
    {i : S} (hν : Matrix.departureRate Q i = 0) (h : S → ℝ) (c : S → S → ℝ) :
    ctmcRewardRate Q h c i = h i := by
  rw [Matrix.departureRate_def,
    Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ hQ.offDiag (Finset.ne_of_mem_erase hj).symm] at hν
  rw [ctmcRewardRate_apply, Finset.sum_eq_zero fun j hj ↦ by rw [hν j hj, zero_mul], add_zero]

/-- Transient cumulative expected Markov reward
`V(t)_i = ∫ u in 0..t, (NormedSpace.exp (u • Q) *ᵥ r) i` over `[0, t]` starting at `i`. -/
noncomputable def ctmcCumReward (Q : Matrix S S ℝ) (r : S → ℝ) (t : ℝ) (i : S) : ℝ :=
  ∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • Q) *ᵥ r) i

/-- Definitional expansion of `ProbabilityTheory.ctmcCumReward`. -/
theorem ctmcCumReward_def (Q : Matrix S S ℝ) (r : S → ℝ) (t : ℝ) :
    ctmcCumReward Q r t = fun i ↦ ∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • Q) *ᵥ r) i := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ctmcCumReward`. -/
@[simp, grind =] theorem ctmcCumReward_apply (Q : Matrix S S ℝ) (r : S → ℝ) (t : ℝ) (i : S) :
    ctmcCumReward Q r t i = ∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • Q) *ᵥ r) i := rfl

private lemma continuous_exp_smul_mulVec_apply (Q : Matrix S S ℝ) (r : S → ℝ) (i : S) :
    Continuous (fun u : ℝ ↦ (NormedSpace.exp (u • Q) *ᵥ r) i) :=
  continuous_finsetSum _ fun j _ ↦
    ((continuous_apply_apply i j).comp (Matrix.continuous_exp_smul Q)).mul continuous_const

private lemma intervalIntegrable_exp_smul_mulVec_apply (Q : Matrix S S ℝ) (r : S → ℝ) (a b : ℝ)
    (i : S) :
    IntervalIntegrable (fun u : ℝ ↦ (NormedSpace.exp (u • Q) *ᵥ r) i) volume a b :=
  (continuous_exp_smul_mulVec_apply Q r i).intervalIntegrable a b

/-- Matrix interval integral representation
`ctmcCumReward Q r t = matrixIntervalIntegral ... *ᵥ r`. -/
theorem ctmcCumReward_eq_matrixIntervalIntegral_mulVec (Q : Matrix S S ℝ) (r : S → ℝ) (t : ℝ) :
    ctmcCumReward Q r t =
      Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q)) 0 t *ᵥ r := by
  ext i
  rw [ctmcCumReward_apply, Matrix.mulVec, dotProduct]
  simp_rw [Matrix.matrixIntervalIntegral_apply, Matrix.mulVec, dotProduct]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    ((Matrix.intervalIntegrable_apply_of_continuous
      (Matrix.continuous_exp_smul Q) 0 t i j).mul_const (r j))]
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_mul_const (r j) _

/-- At `t = 0`, `ProbabilityTheory.ctmcCumReward Q r 0` vanishes. -/
@[simp] theorem ctmcCumReward_zero_time (Q : Matrix S S ℝ) (r : S → ℝ) :
    ctmcCumReward Q r 0 = 0 := by ext i; simp [ctmcCumReward_apply]

/-- At zero reward rate `r = 0`, `ProbabilityTheory.ctmcCumReward Q 0 t` vanishes. -/
@[simp] theorem ctmcCumReward_zero_rate (Q : Matrix S S ℝ) (t : ℝ) :
    ctmcCumReward Q 0 t = 0 := by ext i; simp [ctmcCumReward_apply]

/-- Additivity of `ProbabilityTheory.ctmcCumReward` in the reward rate `r`. -/
theorem ctmcCumReward_add (Q : Matrix S S ℝ) (r₁ r₂ : S → ℝ) (t : ℝ) :
    ctmcCumReward Q (r₁ + r₂) t = ctmcCumReward Q r₁ t + ctmcCumReward Q r₂ t := by
  ext i; simp only [ctmcCumReward_apply, Pi.add_apply, Matrix.mulVec_add]
  exact intervalIntegral.integral_add
    (intervalIntegrable_exp_smul_mulVec_apply Q r₁ 0 t i)
    (intervalIntegrable_exp_smul_mulVec_apply Q r₂ 0 t i)

/-- Subtraction linearity of `ProbabilityTheory.ctmcCumReward` in the reward rate `r`. -/
theorem ctmcCumReward_sub (Q : Matrix S S ℝ) (r₁ r₂ : S → ℝ) (t : ℝ) :
    ctmcCumReward Q (r₁ - r₂) t = ctmcCumReward Q r₁ t - ctmcCumReward Q r₂ t := by
  ext i; simp only [ctmcCumReward_apply, Pi.sub_apply, Matrix.mulVec_sub]
  exact intervalIntegral.integral_sub
    (intervalIntegrable_exp_smul_mulVec_apply Q r₁ 0 t i)
    (intervalIntegrable_exp_smul_mulVec_apply Q r₂ 0 t i)

/-- Proportionality of `ProbabilityTheory.ctmcCumReward` in the reward rate `r`. -/
theorem ctmcCumReward_smul (Q : Matrix S S ℝ) (a : ℝ) (r : S → ℝ) (t : ℝ) :
    ctmcCumReward Q (a • r) t = a • ctmcCumReward Q r t := by
  ext i; simp only [ctmcCumReward_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
  exact intervalIntegral.integral_const_mul a _

/-- Simultaneous generator-rate time-rescaling:
`ctmcCumReward (α • Q) (α • r) t = ctmcCumReward Q r (α * t)`. -/
theorem ctmcCumReward_smul_rate_time (Q : Matrix S S ℝ) (r : S → ℝ) (α t : ℝ) :
    ctmcCumReward (α • Q) (α • r) t = ctmcCumReward Q r (α * t) := by
  by_cases hα : α = 0
  · rw [hα, zero_smul, zero_smul, zero_mul, ctmcCumReward_zero_time, ctmcCumReward_zero_rate]
  · ext i
    simp only [ctmcCumReward_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun v : ℝ ↦ (NormedSpace.exp (v • Q) *ᵥ r) i) hα (a := (0 : ℝ)) (b := t)
    rw [mul_zero] at hcomp
    have hmul := congr_arg (α * ·) hcomp
    rw [← intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hα,
      one_mul] at hmul
    refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans hmul
    rw [mul_comm u α]

/-- For a zero-row-sum matrix `Q` and constant reward rate `a`, `ctmcCumReward Q (fun _ ↦ a) t`
equals `fun _ ↦ a * t`. -/
theorem ctmcCumReward_const {Q : Matrix S S ℝ} (hrow : ∀ i, ∑ j, Q i j = 0) (a t : ℝ) :
    ctmcCumReward Q (fun _ ↦ a) t = fun _ ↦ a * t := by
  ext i; rw [ctmcCumReward_apply]
  have hpt : ∀ u : ℝ, (NormedSpace.exp (u • Q) *ᵥ fun _ ↦ a) i = a := fun u ↦ by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_mul, Matrix.sum_exp_smul_row_eq_one hrow u i,
      one_mul]
  simp_rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t a]

/-- Nonnegativity of `ProbabilityTheory.ctmcCumReward` for Metzler `Q`, `0 ≤ t`, and `r ≥ 0`. -/
theorem ctmcCumReward_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMetzler) {r : S → ℝ}
    (hr : ∀ i, 0 ≤ r i) {t : ℝ} (ht : 0 ≤ t) (i : S) : 0 ≤ ctmcCumReward Q r t i := by
  rw [ctmcCumReward_apply]
  exact intervalIntegral.integral_nonneg ht fun u hu ↦
    ((Matrix.isMetzler_iff_forall_exp_mulVec_nonneg Q).mp hQ u hu.1 r hr) i

/-- Monotonicity of `ProbabilityTheory.ctmcCumReward` in `r` for Metzler `Q` and `0 ≤ t`. -/
theorem ctmcCumReward_mono {Q : Matrix S S ℝ} (hQ : Q.IsMetzler) {r₁ r₂ : S → ℝ}
    (hrr : ∀ i, r₁ i ≤ r₂ i) {t : ℝ} (ht : 0 ≤ t) (i : S) :
    ctmcCumReward Q r₁ t i ≤ ctmcCumReward Q r₂ t i := by
  have hdiff : 0 ≤ ctmcCumReward Q (r₂ - r₁) t i :=
    ctmcCumReward_nonneg hQ (fun j ↦ sub_nonneg.mpr (hrr j)) ht i
  rwa [ctmcCumReward_sub, Pi.sub_apply, sub_nonneg] at hdiff

/-- Nonnegativity of `ctmcCumReward Q (ctmcRewardRate Q h c) t i` for Metzler `Q`, `0 ≤ t`,
`h ≥ 0`, and off-diagonal `c ≥ 0`. -/
theorem ctmcCumReward_rewardRate_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMetzler) {h : S → ℝ}
    (hh : ∀ i, 0 ≤ h i) {c : S → S → ℝ} (hc : ∀ i j, i ≠ j → 0 ≤ c i j) {t : ℝ} (ht : 0 ≤ t)
    (i : S) : 0 ≤ ctmcCumReward Q (ctmcRewardRate Q h c) t i :=
  ctmcCumReward_nonneg hQ (ctmcRewardRate_nonneg hQ hh hc) ht i

/-- Entrywise linear growth bound `|ctmcCumReward Q r t i| ≤ t * ‖r‖` for a Markov generator
`Q` and `0 ≤ t`. -/
theorem abs_ctmcCumReward_apply_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (r : S → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : S) : |ctmcCumReward Q r t i| ≤ t * ‖r‖ := by
  rw [ctmcCumReward_apply]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u : ℝ ↦ (NormedSpace.exp (u • Q) *ᵥ r) i) (a := (0 : ℝ)) (b := t) (C := ‖r‖)
    fun u hu ↦ by
      have hu0 : 0 ≤ u := (mem_Ioc.mp (Set.uIoc_of_le ht ▸ hu)).1.le
      exact (norm_le_pi_norm (NormedSpace.exp (u • Q) *ᵥ r) i).trans
        (Matrix.norm_exp_smul_mulVec_le hQ hu0 r)
  simpa [Real.norm_eq_abs, abs_of_nonneg ht, mul_comm] using hle

/-- **Linear growth bound**: `‖ctmcCumReward Q r t‖ ≤ t * ‖r‖` in the `ℓ_∞` sup norm for a Markov
generator `Q` and `0 ≤ t`. -/
theorem norm_ctmcCumReward_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (r : S → ℝ) {t : ℝ}
    (ht : 0 ≤ t) : ‖ctmcCumReward Q r t‖ ≤ t * ‖r‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg ht (norm_nonneg r))).mpr fun i ↦
    abs_ctmcCumReward_apply_le hQ r ht i

/-- Semigroup additivity of `ProbabilityTheory.ctmcCumReward`:
`V(t₁ + t₂) = V(t₁) + NormedSpace.exp (t₁ • Q) *ᵥ V(t₂)`. -/
theorem ctmcCumReward_add_time (Q : Matrix S S ℝ) (r : S → ℝ) (t₁ t₂ : ℝ) :
    ctmcCumReward Q r (t₁ + t₂) =
      ctmcCumReward Q r t₁ + NormedSpace.exp (t₁ • Q) *ᵥ ctmcCumReward Q r t₂ := by
  ext i; simp only [ctmcCumReward_apply, Pi.add_apply]
  rw [(intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_smul_mulVec_apply Q r 0 t₁ i)
    (intervalIntegrable_exp_smul_mulVec_apply Q r t₁ (t₁ + t₂) i)).symm]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_left
    (fun v : ℝ ↦ (NormedSpace.exp (v • Q) *ᵥ r) i) t₁ (a := (0 : ℝ)) (b := t₂)
  rw [add_zero] at hshift; rw [← hshift]
  have hexp_shift : ∀ v : ℝ, (NormedSpace.exp ((t₁ + v) • Q) *ᵥ r) i =
      ∑ j, NormedSpace.exp (t₁ • Q) i j * (NormedSpace.exp (v • Q) *ᵥ r) j := fun v ↦ by
    rw [Matrix.exp_add_smul, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  simp_rw [hexp_shift]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    (intervalIntegrable_exp_smul_mulVec_apply Q r 0 t₂ j).const_mul (NormedSpace.exp (t₁ • Q) i j)]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _

/-- Expected cumulative reward under initial distribution `π₀` over horizon `t₁ + t₂`. -/
theorem dotProduct_ctmcCumReward_add_time (Q : Matrix S S ℝ) (r π₀ : S → ℝ) (t₁ t₂ : ℝ) :
    π₀ ⬝ᵥ ctmcCumReward Q r (t₁ + t₂) =
      π₀ ⬝ᵥ ctmcCumReward Q r t₁ +
        (π₀ ᵥ* NormedSpace.exp (t₁ • Q)) ⬝ᵥ ctmcCumReward Q r t₂ := by
  rw [ctmcCumReward_add_time, dotProduct_add, Matrix.dotProduct_mulVec]

/-- Single-stage expected cumulative reward over `[0, t]` starting from initial distribution `π`
equals the integral of the transient expected reward rate `(π ᵥ* exp (u • Q)) ⬝ᵥ r`. -/
theorem integral_vecMul_exp_smul_dotProduct (Q : Matrix S S ℝ) (r π : S → ℝ) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, (π ᵥ* NormedSpace.exp (u • Q)) ⬝ᵥ r) = π ⬝ᵥ ctmcCumReward Q r t := by
  simp_rw [← Matrix.dotProduct_mulVec, dotProduct]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (intervalIntegrable_exp_smul_mulVec_apply Q r 0 t i).const_mul (π i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ctmcCumReward_apply]

/-- **Two-stage Markov composition**: piecewise-homogeneous expected cumulative reward with stage
`(Q₁, r₁)` on `[0, t₁]` and stage `(Q₂, r₂)` on `(t₁, t₁ + t₂]` starting from `π₀` equals
`π₀ ⬝ᵥ V₁(t₁) + (π₀ ᵥ* exp (t₁ • Q₁)) ⬝ᵥ V₂(t₂)`. -/
theorem twoStageCumReward_eq (Q₁ Q₂ : Matrix S S ℝ) (r₁ r₂ π₀ : S → ℝ) (t₁ t₂ : ℝ) :
    (∫ u in (0 : ℝ)..t₁, (π₀ ᵥ* NormedSpace.exp (u • Q₁)) ⬝ᵥ r₁) +
        (∫ u in (0 : ℝ)..t₂,
          ((π₀ ᵥ* NormedSpace.exp (t₁ • Q₁)) ᵥ* NormedSpace.exp (u • Q₂)) ⬝ᵥ r₂) =
      π₀ ⬝ᵥ ctmcCumReward Q₁ r₁ t₁ +
        (π₀ ᵥ* NormedSpace.exp (t₁ • Q₁)) ⬝ᵥ ctmcCumReward Q₂ r₂ t₂ := by
  rw [integral_vecMul_exp_smul_dotProduct Q₁ r₁ π₀ t₁,
    integral_vecMul_exp_smul_dotProduct Q₂ r₂ (π₀ ᵥ* NormedSpace.exp (t₁ • Q₁)) t₂]

end RewardRateAndCumReward

/-! ### 2. ODE, uniqueness, first-step conditioning, and Volterra renewal equation -/

section ODEAndRenewal
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Componentwise exponential derivative of `ProbabilityTheory.ctmcCumReward Q r`. -/
theorem hasDerivAt_ctmcCumReward_apply_exp (Q : Matrix S S ℝ) (r : S → ℝ) (t : ℝ) (i : S) :
    HasDerivAt (fun u : ℝ ↦ ctmcCumReward Q r u i) ((NormedSpace.exp (t • Q) *ᵥ r) i) t := by
  simp_rw [ctmcCumReward_apply]
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_exp_smul_mulVec_apply Q r 0 t i)
    ((continuous_exp_smul_mulVec_apply Q r i).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_exp_smul_mulVec_apply Q r i).continuousAt

/-- Vector-valued exponential derivative of `ProbabilityTheory.ctmcCumReward Q r`. -/
theorem hasDerivAt_ctmcCumReward_exp (Q : Matrix S S ℝ) (r : S → ℝ) (t : ℝ) :
    HasDerivAt (ctmcCumReward Q r) (NormedSpace.exp (t • Q) *ᵥ r) t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_ctmcCumReward_apply_exp Q r t i

/-- Algebraic semigroup-integral identity `NormedSpace.exp (t • Q) *ᵥ r = r + Q *ᵥ V(t)`. -/
theorem exp_smul_mulVec_eq_add_mulVec_ctmcCumReward (Q : Matrix S S ℝ) (r : S → ℝ) (t : ℝ) :
    NormedSpace.exp (t • Q) *ᵥ r = r + Q *ᵥ ctmcCumReward Q r t := by
  have hsub := Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 t
  rw [zero_smul, NormedSpace.exp_zero] at hsub
  have hcomm : Matrix.matrixIntervalIntegral (fun s ↦ NormedSpace.exp (s • Q) * Q) 0 t =
      Q * Matrix.matrixIntervalIntegral (fun s ↦ NormedSpace.exp (s • Q)) 0 t := by
    have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • Q) * Q) =
        fun s : ℝ ↦ Q * NormedSpace.exp (s • Q) := funext fun s ↦ Matrix.exp_smul_mul_self Q s
    rw [hfun, Matrix.matrixIntervalIntegral_const_mul Q fun k j ↦
      Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul Q) 0 t k j]
  rw [hcomm] at hsub
  have hmul := congr_arg (· *ᵥ r) hsub
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    ← ctmcCumReward_eq_matrixIntervalIntegral_mulVec Q r t] at hmul
  exact eq_add_of_sub_eq' hmul

/-- **Affine ODE for cumulative reward**: `d/dt V(t) = r + Q *ᵥ V(t)`. -/
theorem hasDerivAt_ctmcCumReward (Q : Matrix S S ℝ) (r : S → ℝ) (t : ℝ) :
    HasDerivAt (ctmcCumReward Q r) (r + Q *ᵥ ctmcCumReward Q r t) t := by
  rw [← exp_smul_mulVec_eq_add_mulVec_ctmcCumReward Q r t]
  exact hasDerivAt_ctmcCumReward_exp Q r t

/-- Componentwise affine ODE `d/dt V(t)_i = r i + (Q *ᵥ V(t)) i`. -/
theorem hasDerivAt_ctmcCumReward_apply (Q : Matrix S S ℝ) (r : S → ℝ) (t : ℝ) (i : S) :
    HasDerivAt (fun u : ℝ ↦ ctmcCumReward Q r u i) (r i + (Q *ᵥ ctmcCumReward Q r t) i) t := by
  simpa using hasDerivAt_pi.mp (hasDerivAt_ctmcCumReward Q r t) i

/-- Continuity of `t ↦ ctmcCumReward Q r t` on `ℝ`. -/
theorem continuous_ctmcCumReward (Q : Matrix S S ℝ) (r : S → ℝ) :
    Continuous (ctmcCumReward Q r) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ctmcCumReward_exp Q r t).continuousAt

/-- Componentwise continuity of `t ↦ ctmcCumReward Q r t i` on `ℝ`. -/
theorem continuous_ctmcCumReward_apply (Q : Matrix S S ℝ) (r : S → ℝ) (i : S) :
    Continuous (fun t : ℝ ↦ ctmcCumReward Q r t i) :=
  (continuous_apply i).comp (continuous_ctmcCumReward Q r)

private lemma hasDerivAt_exp_sub_mulVec_zero (Q : Matrix S S ℝ) (r : S → ℝ) {W : ℝ → S → ℝ}
    (t u : ℝ) (hu : HasDerivAt W (r + Q *ᵥ W u) u) :
    HasDerivAt (fun v : ℝ ↦ NormedSpace.exp ((t - v) • Q) *ᵥ (W v - ctmcCumReward Q r v)) 0 u := by
  rw [hasDerivAt_pi]; intro i
  have hDu : ∀ j : S, HasDerivAt (fun v : ℝ ↦ W v j - ctmcCumReward Q r v j)
      ((Q *ᵥ (W u - ctmcCumReward Q r u)) j) u := fun j ↦ by
    have h1 := hasDerivAt_pi.mp hu j
    have h2 := hasDerivAt_ctmcCumReward_apply Q r u j
    refine (h1.sub h2).congr_deriv ?_
    simp [Matrix.mulVec_sub]
  have hAu : ∀ j : S, HasDerivAt (fun v : ℝ ↦ NormedSpace.exp ((t - v) • Q) i j)
      (-((NormedSpace.exp ((t - u) • Q) * Q) i j)) u := fun j ↦ by
    simpa [Function.comp_def, mul_neg, neg_mul] using
      ((Matrix.hasDerivAt_exp_smul_const_apply Q (t - u) i j).comp u
        ((hasDerivAt_id u).const_sub t))
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
  have hterm (j : S) := (hAu j).mul (hDu j)
  refine (HasDerivAt.fun_sum fun j _ ↦ hterm j).congr_deriv ?_
  simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Pi.sub_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j k ↦ NormedSpace.exp ((t - u) • Q) i k * Q k j * (W u j - ctmcCumReward Q r u j))]
  simp_rw [mul_assoc]; ring

/-- **ODE uniqueness on `[0, t]`**: any `W` continuous on `[0, t]` with `W 0 = 0` solving
`W'(u) = r + Q *ᵥ W u` on `(0, t)` agrees with `ctmcCumReward Q r t` at `t`. -/
theorem eq_ctmcCumReward_of_hasDerivAt_of_Ioo (Q : Matrix S S ℝ) (r : S → ℝ) {W : ℝ → S → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hW0 : W 0 = 0) (hcont : ContinuousOn W (Icc 0 t))
    (hderiv : ∀ u ∈ Ioo (0 : ℝ) t, HasDerivAt W (r + Q *ᵥ W u) u) :
    W t = ctmcCumReward Q r t := by
  let Φ : ℝ → S → ℝ := fun u ↦ NormedSpace.exp ((t - u) • Q) *ᵥ (W u - ctmcCumReward Q r u)
  have hΦ_cont : ContinuousOn Φ (Icc 0 t) := by
    rw [continuousOn_pi]; intro i
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    have hA : Continuous (fun u : ℝ ↦ NormedSpace.exp ((t - u) • Q) i j) :=
      (continuous_apply_apply i j).comp
        ((Matrix.continuous_exp_smul Q).comp (continuous_const.sub continuous_id))
    exact hA.continuousOn.mul ((continuous_apply j).comp_continuousOn
      (hcont.sub (continuous_ctmcCumReward Q r).continuousOn))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hΦ_cont
    (fun u hu ↦ hasDerivAt_exp_sub_mulVec_zero Q r t u (hderiv u hu))
    (IntervalIntegrable.zero (a := 0) (b := t))
  simp only [intervalIntegral.integral_zero, Φ, sub_zero, hW0, ctmcCumReward_zero_time,
    sub_self, Matrix.mulVec_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Global ODE uniqueness: any `W` with `W 0 = 0` solving `W'(u) = r + Q *ᵥ W u` on `ℝ` equals
`ctmcCumReward Q r`. -/
theorem eq_ctmcCumReward_of_hasDerivAt (Q : Matrix S S ℝ) (r : S → ℝ) {W : ℝ → S → ℝ}
    (hW0 : W 0 = 0) (hderiv : ∀ u : ℝ, HasDerivAt W (r + Q *ᵥ W u) u) (t : ℝ) :
    W t = ctmcCumReward Q r t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u _ ↦ hasDerivAt_exp_sub_mulVec_zero Q r t u (hderiv u))
    (IntervalIntegrable.zero (a := 0) (b := t))
  simp only [intervalIntegral.integral_zero, sub_zero, hW0, ctmcCumReward_zero_time,
    sub_self, Matrix.mulVec_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Conditional expected cumulative Markov reward on `[0, t]` starting from state `i` given
that the first jump out of `i` occurs at time `x` (when `0 < Matrix.departureRate Q i`). -/
noncomputable def ctmcCondFirstJump (Q : Matrix S S ℝ) (h : S → ℝ) (c : S → S → ℝ)
    (W : ℝ → S → ℝ) (t : ℝ) (i : S) (x : ℝ) : ℝ :=
  if x ≤ t then
    h i * x +
      (∑ j ∈ Finset.univ.erase i, Q i j * (c i j + W (t - x) j)) /
        Matrix.departureRate Q i
  else h i * t

/-- Definitional expansion of `ProbabilityTheory.ctmcCondFirstJump`. -/
theorem ctmcCondFirstJump_def (Q : Matrix S S ℝ) (h : S → ℝ) (c : S → S → ℝ) (W : ℝ → S → ℝ)
    (t : ℝ) (i : S) :
    ctmcCondFirstJump Q h c W t i = fun x ↦
      if x ≤ t then
        h i * x +
          (∑ j ∈ Finset.univ.erase i, Q i j * (c i j + W (t - x) j)) /
            Matrix.departureRate Q i
      else h i * t := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ctmcCondFirstJump`. -/
@[simp, grind =] theorem ctmcCondFirstJump_apply (Q : Matrix S S ℝ) (h : S → ℝ) (c : S → S → ℝ)
    (W : ℝ → S → ℝ) (t : ℝ) (i : S) (x : ℝ) :
    ctmcCondFirstJump Q h c W t i x =
      if x ≤ t then
        h i * x +
          (∑ j ∈ Finset.univ.erase i, Q i j * (c i j + W (t - x) j)) /
            Matrix.departureRate Q i
      else h i * t := rfl

/-- Branch evaluation of `ProbabilityTheory.ctmcCondFirstJump` for `x ≤ t`. -/
theorem ctmcCondFirstJump_of_le (Q : Matrix S S ℝ) (h : S → ℝ) (c : S → S → ℝ) (W : ℝ → S → ℝ)
    {t x : ℝ} (hx : x ≤ t) (i : S) :
    ctmcCondFirstJump Q h c W t i x =
      h i * x +
        (∑ j ∈ Finset.univ.erase i, Q i j * (c i j + W (t - x) j)) /
          Matrix.departureRate Q i := by
  simp [ctmcCondFirstJump_apply, hx]

/-- Branch evaluation of `ProbabilityTheory.ctmcCondFirstJump` for `t < x`. -/
theorem ctmcCondFirstJump_of_gt (Q : Matrix S S ℝ) (h : S → ℝ) (c : S → S → ℝ) (W : ℝ → S → ℝ)
    {t x : ℝ} (hx : t < x) (i : S) :
    ctmcCondFirstJump Q h c W t i x = h i * t := by
  simp [ctmcCondFirstJump_apply, not_le.mpr hx]

private lemma integrable_weighted_ctmcCondFirstJump_Ioc {Q : Matrix S S ℝ} (h : S → ℝ)
    (c : S → S → ℝ) {W : ℝ → S → ℝ} {t : ℝ} (ht : 0 ≤ t) (i : S)
    (hW : ∀ j, ContinuousOn (fun u ↦ W u j) (Icc 0 t)) :
    IntegrableOn (fun x : ℝ ↦
      (Matrix.departureRate Q i * Real.exp (-Matrix.departureRate Q i * x)) *
        ctmcCondFirstJump Q h c W t i x) (Ioc 0 t) := by
  let ν := Matrix.departureRate Q i
  let g_in : ℝ → ℝ := fun x ↦ (ν * Real.exp (-ν * x)) *
    (h i * x + (∑ j ∈ Finset.univ.erase i, Q i j * (c i j + W (t - x) j)) / ν)
  have hcont : ContinuousOn g_in (Icc 0 t) :=
    ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
      ((Continuous.continuousOn (by fun_prop)).add (ContinuousOn.div_const
        (continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.mul continuousOn_const
          (ContinuousOn.add continuousOn_const ((hW j).comp (Continuous.continuousOn (by fun_prop))
            fun x (hx : x ∈ Icc 0 t) ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self t hx.1⟩))) _))
  have hint_iv : IntervalIntegrable g_in volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hcont.integrableOn_Icc
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hint_iv).congr_fun
    (fun x hx ↦ by dsimp only [g_in, ν]; rw [ctmcCondFirstJump_of_le Q h c W hx.2 i])
    measurableSet_Ioc

private lemma integrable_weighted_ctmcCondFirstJump_Ioi {Q : Matrix S S ℝ} (h : S → ℝ)
    (c : S → S → ℝ) (W : ℝ → S → ℝ) (t : ℝ) (i : S) (hν : 0 < Matrix.departureRate Q i) :
    IntegrableOn (fun x : ℝ ↦
      (Matrix.departureRate Q i * Real.exp (-Matrix.departureRate Q i * x)) *
        ctmcCondFirstJump Q h c W t i x) (Ioi t) := by
  have hbase : IntegrableOn (fun x : ℝ ↦
      (Matrix.departureRate Q i * (h i * t)) * Real.exp (-Matrix.departureRate Q i * x)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) t).const_mul _
  refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  rw [ctmcCondFirstJump_of_gt Q h c W (mem_Ioi.mp hx) i]; ring

/-- Integrability of `ctmcCondFirstJump Q h c W t i` under `expMeasure (departureRate Q i)` when
`0 < departureRate Q i`, `0 ≤ t`, and `W` is continuous on `[0, t]`. -/
theorem integrable_ctmcCondFirstJump_expMeasure (Q : Matrix S S ℝ) (h : S → ℝ) (c : S → S → ℝ)
    {W : ℝ → S → ℝ} {t : ℝ} (ht : 0 ≤ t) (i : S) (hν : 0 < Matrix.departureRate Q i)
    (hW : ∀ j, ContinuousOn (fun u ↦ W u j) (Icc 0 t)) :
    Integrable (ctmcCondFirstJump Q h c W t i) (expMeasure (Matrix.departureRate Q i)) := by
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hν,
    ← Ioc_union_Ioi_eq_Ioi ht]
  simp_rw [smul_eq_mul, ← neg_mul]
  exact (integrable_weighted_ctmcCondFirstJump_Ioc h c ht i hW).union
    (integrable_weighted_ctmcCondFirstJump_Ioi h c W t i hν)

private lemma integral_mul_exp_neg_mul_zero_to (ν t : ℝ) (hν : ν ≠ 0) :
    ∫ x in (0 : ℝ)..t, ν * x * Real.exp (-ν * x) =
      (1 - Real.exp (-ν * t)) / ν - t * Real.exp (-ν * t) := by
  have hderiv : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt (fun y : ℝ ↦ -(y + ν⁻¹) * Real.exp (-ν * y))
        (ν * x * Real.exp (-ν * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y + ν⁻¹)) (-1) x := by
      have h0 := ((hasDerivAt_id x).add_const ν⁻¹).neg
      exact h0.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-ν * y)) ((-ν) * Real.exp (-ν * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-ν)).exp
    refine (h1.mul h2).congr_deriv ?_
    linear_combination Real.exp (-ν * x) * mul_inv_cancel₀ hν
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  rw [mul_zero, Real.exp_zero, mul_one, zero_add]; field_simp [hν]; ring

private lemma integral_exp_neg_mul_zero_to (ν t : ℝ) (hν : ν ≠ 0) :
    ∫ x in (0 : ℝ)..t, Real.exp (-ν * x) = (1 - Real.exp (-ν * t)) / ν := by
  have hderiv : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt (fun y : ℝ ↦ -ν⁻¹ * Real.exp (-ν * y)) (Real.exp (-ν * x)) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-ν * y)) ((-ν) * Real.exp (-ν * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-ν)).exp
    refine (h2.const_mul (-ν⁻¹)).congr_deriv ?_
    linear_combination Real.exp (-ν * x) * inv_mul_cancel₀ hν
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  rw [mul_zero, Real.exp_zero, mul_one]; field_simp [hν]; ring

/-- **First-step exponential conditioning identity**: for `0 < departureRate Q i`, `0 ≤ t`, and
`W` continuous on `[0, t]`, integrating `ctmcCondFirstJump Q h c W t i` against `expMeasure ν_i`
yields the Volterra renewal expression. -/
theorem integral_ctmcCondFirstJump_expMeasure (Q : Matrix S S ℝ) (h : S → ℝ) (c : S → S → ℝ)
    {W : ℝ → S → ℝ} {t : ℝ} (ht : 0 ≤ t) (i : S) (hν : 0 < Matrix.departureRate Q i)
    (hW : ∀ j, ContinuousOn (fun u ↦ W u j) (Icc 0 t)) :
    ∫ x, ctmcCondFirstJump Q h c W t i x ∂(expMeasure (Matrix.departureRate Q i)) =
      (∫ x in (0 : ℝ)..t,
        (∑ j ∈ Finset.univ.erase i, Q i j * W (t - x) j) *
          Real.exp (-Matrix.departureRate Q i * x)) +
        ctmcRewardRate Q h c i / Matrix.departureRate Q i *
          (1 - Real.exp (-Matrix.departureRate Q i * t)) := by
  let ν := Matrix.departureRate Q i
  have hν_ne : ν ≠ 0 := hν.ne'
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hν]
  simp_rw [smul_eq_mul, ← neg_mul]
  change (∫ x in Ioi (0 : ℝ), (ν * Real.exp (-ν * x)) * ctmcCondFirstJump Q h c W t i x) = _
  rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (integrable_weighted_ctmcCondFirstJump_Ioc h c ht i hW)
    (integrable_weighted_ctmcCondFirstJump_Ioi h c W t i hν)]
  have htail : ∫ x in Ioi t, (ν * Real.exp (-ν * x)) * ctmcCondFirstJump Q h c W t i x =
      h i * t * Real.exp (-ν * t) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [ctmcCondFirstJump_of_gt Q h c W (mem_Ioi.mp hx) i],
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
        show (ν * Real.exp (-ν * x)) * (h i * t) = (ν * (h i * t)) * Real.exp (-ν * x) by ring,
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hν) t]
    dsimp only [ν]; field_simp [hν_ne]
  have hhead : ∫ x in Ioc (0 : ℝ) t, (ν * Real.exp (-ν * x)) * ctmcCondFirstJump Q h c W t i x =
      (∫ x in (0 : ℝ)..t,
        (∑ j ∈ Finset.univ.erase i, Q i j * W (t - x) j) * Real.exp (-ν * x)) +
        h i * ((1 - Real.exp (-ν * t)) / ν - t * Real.exp (-ν * t)) +
        (∑ j ∈ Finset.univ.erase i, Q i j * c i j) * ((1 - Real.exp (-ν * t)) / ν) := by
    rw [← intervalIntegral.integral_of_le ht]
    have heq : Set.EqOn
        (fun x : ℝ ↦ (ν * Real.exp (-ν * x)) * ctmcCondFirstJump Q h c W t i x)
        (fun x : ℝ ↦
          (∑ j ∈ Finset.univ.erase i, Q i j * W (t - x) j) * Real.exp (-ν * x) +
            h i * (ν * x * Real.exp (-ν * x)) +
            (∑ j ∈ Finset.univ.erase i, Q i j * c i j) * Real.exp (-ν * x))
        (Set.uIcc 0 t) := fun x hx ↦ by
      have hx' : x ∈ Icc 0 t := (Set.uIcc_of_le ht) ▸ hx
      dsimp only
      rw [ctmcCondFirstJump_of_le Q h c W hx'.2 i]
      simp_rw [mul_add, Finset.sum_add_distrib]; dsimp only [ν]; field_simp [hν_ne]; ring
    have hint1 : IntervalIntegrable (fun x : ℝ ↦
        (∑ j ∈ Finset.univ.erase i, Q i j * W (t - x) j) * Real.exp (-ν * x)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        ((continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
          ((hW j).comp (Continuous.continuousOn (by fun_prop)) fun x (hx : x ∈ Icc 0 t) ↦
            ⟨sub_nonneg.mpr hx.2, sub_le_self t hx.1⟩)).mul
          (Continuous.continuousOn (by fun_prop))).integrableOn_Icc
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_add (hint1.add (Continuous.intervalIntegrable (by fun_prop) 0 t))
        (Continuous.intervalIntegrable (by fun_prop) 0 t),
      intervalIntegral.integral_add hint1 (Continuous.intervalIntegrable (by fun_prop) 0 t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_mul_exp_neg_mul_zero_to ν t hν_ne, integral_exp_neg_mul_zero_to ν t hν_ne]
  rw [htail, hhead, ctmcRewardRate_apply]; ring

private lemma ctmcCumReward_integrating_factor_eq (Q : Matrix S S ℝ) (r : S → ℝ) (t : ℝ) (i : S)
    (hdiag : Q i i = -Matrix.departureRate Q i) :
    ctmcCumReward Q r t i =
      (∫ x in (0 : ℝ)..t,
        (∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r (t - x) j) *
          Real.exp (-Matrix.departureRate Q i * x)) +
        r i * ∫ x in (0 : ℝ)..t, Real.exp (-Matrix.departureRate Q i * x) := by
  let ν := Matrix.departureRate Q i
  let F : ℝ → ℝ := fun u ↦ Real.exp (ν * u) * ctmcCumReward Q r u i
  let F' : ℝ → ℝ := fun u ↦
    Real.exp (ν * u) * (r i + ∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r u j)
  have hderiv : ∀ u ∈ Set.uIcc 0 t, HasDerivAt F (F' u) u := fun u _ ↦ by
    have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (ν * v)) (ν * Real.exp (ν * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul ν).exp
    refine (hexp.mul (hasDerivAt_ctmcCumReward_apply Q r u i)).congr_deriv ?_
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j ↦ Q i j * ctmcCumReward Q r u j) (Finset.mem_univ i)
    have hmulvec : (Q *ᵥ ctmcCumReward Q r u) i = Q i i * ctmcCumReward Q r u i +
        ∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r u j := by
      rw [Matrix.mulVec, dotProduct, hsplit]
    rw [hmulvec, hdiag]; dsimp only [F', ν]; ring
  have hint_F' : IntervalIntegrable F' volume 0 t :=
    (Continuous.mul (by fun_prop) (continuous_const.add (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_ctmcCumReward_apply Q r j)))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_F'
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hmul_neg := congr_arg (fun z : ℝ ↦ Real.exp (-ν * t) * z) hftc
  have hlhs : Real.exp (-ν * t) * F t = ctmcCumReward Q r t i := by
    dsimp only [F]
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hlhs, ← intervalIntegral.integral_const_mul] at hmul_neg
  have hpt : (fun u : ℝ ↦ Real.exp (-ν * t) * F' u) = fun u : ℝ ↦
      (∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r u j) * Real.exp (-ν * (t - u)) +
        r i * Real.exp (-ν * (t - u)) := by
    ext u; dsimp only [F']
    have hexp_mul : Real.exp (-ν * t) * Real.exp (ν * u) = Real.exp (-ν * (t - u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← mul_assoc, hexp_mul]; ring
  have ha : IntervalIntegrable (fun u : ℝ ↦
      (∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r u j) *
        Real.exp (-ν * (t - u))) volume 0 t :=
    ((continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_ctmcCumReward_apply Q r j)).mul
        (by fun_prop)).intervalIntegrable 0 t
  rw [hpt, intervalIntegral.integral_add ha (Continuous.intervalIntegrable (by fun_prop) 0 t),
    intervalIntegral.integral_const_mul] at hmul_neg
  have hsub1 : (∫ x in (0 : ℝ)..t,
      (∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r (t - x) j) *
        Real.exp (-ν * x)) =
      ∫ u in (0 : ℝ)..t,
        (∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r u j) * Real.exp (-ν * (t - u)) := by
    have h := intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦
      (∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r y j) * Real.exp (-ν * (t - y))) t
      (a := (0 : ℝ)) (b := t)
    rw [sub_zero, sub_self] at h
    exact (intervalIntegral.integral_congr fun x _ ↦ by simp only [sub_sub_cancel]).trans h
  have hsub2 : (∫ x in (0 : ℝ)..t, Real.exp (-ν * x)) =
      ∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ Real.exp (-ν * (t - y))) t (a := (0 : ℝ)) (b := t)
    rw [sub_zero, sub_self] at h; simpa [sub_sub_cancel] using h
  change _ = (∫ x in (0 : ℝ)..t,
      (∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r (t - x) j) * Real.exp (-ν * x)) +
      r i * ∫ x in (0 : ℝ)..t, Real.exp (-ν * x)
  rw [hsub1, hsub2, hmul_neg]

/-- **Volterra renewal equation for transient cumulative reward** at a state with positive
departure rate (`0 < Matrix.departureRate Q i`). -/
theorem ctmcCumReward_eq_volterra_of_pos_departureRate {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (r : S → ℝ) (t : ℝ) {i : S} (hν : 0 < Matrix.departureRate Q i) :
    ctmcCumReward Q r t i =
      (∫ x in (0 : ℝ)..t,
        (∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r (t - x) j) *
          Real.exp (-Matrix.departureRate Q i * x)) +
        r i / Matrix.departureRate Q i * (1 - Real.exp (-Matrix.departureRate Q i * t)) := by
  rw [ctmcCumReward_integrating_factor_eq Q r t i (hQ.diag_eq_neg_departureRate i),
    integral_exp_neg_mul_zero_to (Matrix.departureRate Q i) t hν.ne']; ring

/-- **First-step probabilistic representation of cumulative reward**: for a Markov generator `Q`,
`0 < departureRate Q i`, and `0 ≤ t`, `ctmcCumReward Q (ctmcRewardRate Q h c) t i` equals the
expectation of `ctmcCondFirstJump` under `expMeasure (departureRate Q i)`. -/
theorem ctmcCumReward_eq_integral_ctmcCondFirstJump_expMeasure {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (h : S → ℝ) (c : S → S → ℝ) {t : ℝ} (ht : 0 ≤ t) {i : S}
    (hν : 0 < Matrix.departureRate Q i) :
    ctmcCumReward Q (ctmcRewardRate Q h c) t i =
      ∫ x, ctmcCondFirstJump Q h c (ctmcCumReward Q (ctmcRewardRate Q h c)) t i x
        ∂(expMeasure (Matrix.departureRate Q i)) := by
  rw [integral_ctmcCondFirstJump_expMeasure Q h c ht i hν
    (fun j ↦ (continuous_ctmcCumReward_apply Q (ctmcRewardRate Q h c) j).continuousOn)]
  exact ctmcCumReward_eq_volterra_of_pos_departureRate hQ (ctmcRewardRate Q h c) t hν

/-- **Volterra absorbing-state formula**: if `Matrix.departureRate Q i = 0`, then
`ctmcCumReward Q r t i = r i * t`. -/
theorem ctmcCumReward_eq_mul_of_departureRate_eq_zero {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (r : S → ℝ) (t : ℝ) {i : S}
    (hν : Matrix.departureRate Q i = 0) :
    ctmcCumReward Q r t i = r i * t := by
  rw [ctmcCumReward_integrating_factor_eq Q r t i (hQ.diag_eq_neg_departureRate i)]
  have hQij : ∀ j ∈ Finset.univ.erase i, Q i j = 0 := by
    rw [Matrix.departureRate_def,
      Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ hQ.offDiag (Finset.ne_of_mem_erase hj).symm] at hν
    exact hν
  have hsum0 : (fun x : ℝ ↦
      (∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumReward Q r (t - x) j) *
        Real.exp (-Matrix.departureRate Q i * x)) = fun _ ↦ 0 := by
    ext x; rw [Finset.sum_eq_zero fun j hj ↦ by rw [hQij j hj, zero_mul], zero_mul]
  have hconst1 : (fun x : ℝ ↦ Real.exp (-Matrix.departureRate Q i * x)) = fun _ ↦ 1 := by
    ext x; rw [hν, neg_zero, zero_mul, Real.exp_zero]
  rw [hsum0, hconst1, intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]; ring

/-- Absorbing-state holding reward formula: if `Matrix.departureRate Q i = 0`, then
`ctmcCumReward Q (ctmcRewardRate Q h c) t i = h i * t`. -/
theorem ctmcCumReward_rewardRate_eq_mul_of_departureRate_eq_zero {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (h : S → ℝ) (c : S → S → ℝ) (t : ℝ) {i : S}
    (hν : Matrix.departureRate Q i = 0) :
    ctmcCumReward Q (ctmcRewardRate Q h c) t i = h i * t := by
  rw [ctmcCumReward_eq_mul_of_departureRate_eq_zero hQ _ t hν,
    ctmcRewardRate_eq_h_of_departureRate_eq_zero hQ.isMetzler hν]

end ODEAndRenewal

/-! ### 3. Laplace transform of cumulative reward and Lerch uniqueness -/

section CumRewardLaplace
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Unilateral real Laplace transform of `t ↦ ctmcCumReward Q r t i` at frequency `s : ℝ`. -/
noncomputable def ctmcCumRewardLaplace (Q : Matrix S S ℝ) (r : S → ℝ) (s : ℝ) (i : S) : ℝ :=
  LaplaceTransform.realLaplaceTransform (fun t ↦ ctmcCumReward Q r t i) s

/-- Definitional expansion of `ProbabilityTheory.ctmcCumRewardLaplace`. -/
theorem ctmcCumRewardLaplace_def (Q : Matrix S S ℝ) (r : S → ℝ) (s : ℝ) :
    ctmcCumRewardLaplace Q r s =
      fun i ↦ LaplaceTransform.realLaplaceTransform (fun t ↦ ctmcCumReward Q r t i) s := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ctmcCumRewardLaplace`. -/
@[simp, grind =] theorem ctmcCumRewardLaplace_apply (Q : Matrix S S ℝ) (r : S → ℝ) (s : ℝ)
    (i : S) :
    ctmcCumRewardLaplace Q r s i =
      LaplaceTransform.realLaplaceTransform (fun t ↦ ctmcCumReward Q r t i) s := rfl

/-- Integral representation of `ProbabilityTheory.ctmcCumRewardLaplace Q r s i` over `(0, ∞)`. -/
theorem ctmcCumRewardLaplace_apply_eq_integral (Q : Matrix S S ℝ) (r : S → ℝ) (s : ℝ) (i : S) :
    ctmcCumRewardLaplace Q r s i =
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ctmcCumReward Q r t i := rfl

private lemma integrableOn_mul_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-s * t)) (Ioi 0) := by
  simpa [pow_one, neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hs

private lemma tendsto_mul_exp_neg_mul_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-s * t)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ s * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hs tendsto_id
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul).const_mul s⁻¹
  rw [mul_zero] at h1
  refine h1.congr fun t ↦ ?_
  simp only [Function.comp_apply, pow_one, neg_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

/-- Laplace integrability of `t ↦ Real.exp (-s * t) * ctmcCumReward Q r t i` on `(0, ∞)` for
`0 < s`. -/
theorem integrableOn_exp_neg_mul_ctmcCumReward_apply {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (r : S → ℝ) {s : ℝ} (hs : 0 < s) (i : S) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ctmcCumReward Q r t i) (Ioi 0) := by
  have hdom := (integrableOn_mul_exp_neg_mul_Ioi hs).const_mul ‖r‖
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-s * t) * ctmcCumReward Q r t i) :=
    (continuous_const.mul continuous_id).rexp.mul (continuous_ctmcCumReward_apply Q r i)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s * t) * |ctmcCumReward Q r t i|
      ≤ Real.exp (-s * t) * (t * ‖r‖) :=
        mul_le_mul_of_nonneg_left (abs_ctmcCumReward_apply_le hQ r (mem_Ioi.mp ht).le i)
          (Real.exp_pos _).le
    _ = ‖r‖ * (t * Real.exp (-s * t)) := by ring

/-- **Laplace transform linear equation**: for a Markov generator `Q` and `0 < s`,
`Matrix.ctmcResolventMat Q s *ᵥ ctmcCumRewardLaplace Q r s = s⁻¹ • r`. -/
theorem ctmcResolventMat_mulVec_ctmcCumRewardLaplace {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (r : S → ℝ) {s : ℝ} (hs : 0 < s) :
    Matrix.ctmcResolventMat Q s *ᵥ ctmcCumRewardLaplace Q r s = s⁻¹ • r := by
  ext i
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * ctmcCumReward Q r t i
  let g' : ℝ → ℝ := fun t ↦
    (-s) * (Real.exp (-s * t) * ctmcCumReward Q r t i) +
      Real.exp (-s * t) * r i +
      ∑ j, Q i j * (Real.exp (-s * t) * ctmcCumReward Q r t j)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := fun t _ ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) ((-s) * Real.exp (-s * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
    refine (hexp.mul (hasDerivAt_ctmcCumReward_apply Q r t i)).congr_deriv ?_
    dsimp only [g']
    simp only [Matrix.mulVec, dotProduct]
    rw [mul_add, Finset.mul_sum, ← add_assoc]
    refine congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    (((integrableOn_exp_neg_mul_ctmcCumReward_apply hQ r hs i).const_mul (-s)).add
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const (r i))).add
      (integrable_finsetSum Finset.univ fun j _ ↦
        (integrableOn_exp_neg_mul_ctmcCumReward_apply hQ r hs j).const_mul (Q i j))
  have htend : Tendsto g atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun t : ℝ ↦ ‖r‖ * (t * Real.exp (-s * t)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-s * t) * |ctmcCumReward Q r t i|
          ≤ Real.exp (-s * t) * (t * ‖r‖) :=
            mul_le_mul_of_nonneg_left (abs_ctmcCumReward_apply_le hQ r ht i) (Real.exp_pos _).le
        _ = ‖r‖ * (t * Real.exp (-s * t)) := by ring
    · simpa using (tendsto_mul_exp_neg_mul_atTop hs).const_mul ‖r‖
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htend
  have hg0 : g 0 = 0 := by simp [g]
  have hsum_int : ∫ t in Ioi (0 : ℝ), g' t =
      (-s) * ctmcCumRewardLaplace Q r s i + s⁻¹ * r i +
        ∑ j, Q i j * ctmcCumRewardLaplace Q r s j := by
    have h1 := integral_add
      (f := fun t : ℝ ↦
        (-s) * (Real.exp (-s * t) * ctmcCumReward Q r t i) + Real.exp (-s * t) * r i)
      (g := fun t : ℝ ↦ ∑ j, Q i j * (Real.exp (-s * t) * ctmcCumReward Q r t j))
      (((integrableOn_exp_neg_mul_ctmcCumReward_apply hQ r hs i).const_mul (-s)).add
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const (r i)))
      (integrable_finsetSum Finset.univ fun j _ ↦
        (integrableOn_exp_neg_mul_ctmcCumReward_apply hQ r hs j).const_mul (Q i j))
    have h2 := integral_add
      (f := fun t : ℝ ↦ (-s) * (Real.exp (-s * t) * ctmcCumReward Q r t i))
      (g := fun t : ℝ ↦ Real.exp (-s * t) * r i)
      ((integrableOn_exp_neg_mul_ctmcCumReward_apply hQ r hs i).const_mul (-s))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const (r i))
    have hrew : (∫ t in Ioi (0 : ℝ), g' t) = ∫ t in Ioi (0 : ℝ),
        ((-s) * (Real.exp (-s * t) * ctmcCumReward Q r t i) + Real.exp (-s * t) * r i) +
          ∑ j, Q i j * (Real.exp (-s * t) * ctmcCumReward Q r t j) := rfl
    rw [hrew, h1, h2, integral_const_mul, integral_mul_const,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0,
      integral_finsetSum Finset.univ fun j _ ↦
        (integrableOn_exp_neg_mul_ctmcCumReward_apply hQ r hs j).const_mul (Q i j)]
    simp_rw [integral_const_mul, ctmcCumRewardLaplace_apply_eq_integral]
    simp [div_eq_mul_inv]
  rw [hg0, sub_zero, hsum_int] at hftc
  rw [Matrix.ctmcResolventMat_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Explicit resolvent formula `ctmcCumRewardLaplace Q r s = s⁻¹ • ((ctmcResolventMat Q s)⁻¹ *ᵥ r)`
for a Markov generator `Q` and `0 < s`. -/
theorem ctmcCumRewardLaplace_eq_smul_inv_mulVec {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (r : S → ℝ) {s : ℝ} (hs : 0 < s) :
    ctmcCumRewardLaplace Q r s = s⁻¹ • ((Matrix.ctmcResolventMat Q s)⁻¹ *ᵥ r) := by
  have h := (Matrix.ctmcResolventMat_mulVec_eq_iff_eq_inv_mulVec hQ hs
    (ctmcCumRewardLaplace Q r s) (s⁻¹ • r)).mp
    (ctmcResolventMat_mulVec_ctmcCumRewardLaplace hQ r hs)
  simpa [Matrix.mulVec_smul] using h

/-- Transition-Laplace form
`ctmcCumRewardLaplace Q r s = s⁻¹ • (Matrix.ctmcTransitionLaplace Q s *ᵥ r)` for `0 < s`. -/
theorem ctmcCumRewardLaplace_eq_smul_transitionLaplace_mulVec {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (r : S → ℝ) {s : ℝ} (hs : 0 < s) :
    ctmcCumRewardLaplace Q r s = s⁻¹ • (Matrix.ctmcTransitionLaplace Q s *ᵥ r) := by
  rw [ctmcCumRewardLaplace_eq_smul_inv_mulVec hQ r hs,
    Matrix.ctmcTransitionLaplace_eq_inv_ctmcResolventMat hQ hs]

/-- Componentwise Laplace equation
`s * \tilde{V}_i(s) - ∑ j, Q i j * \tilde{V}_j(s) = s⁻¹ * r i` for `0 < s`. -/
theorem ctmcCumRewardLaplace_componentwise_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (r : S → ℝ) {s : ℝ} (hs : 0 < s) (i : S) :
    s * ctmcCumRewardLaplace Q r s i - ∑ j, Q i j * ctmcCumRewardLaplace Q r s j = s⁻¹ * r i := by
  have h := congr_fun (ctmcResolventMat_mulVec_ctmcCumRewardLaplace hQ r hs) i
  rwa [Matrix.ctmcResolventMat_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h

/-- Departure-rate componentwise Laplace equation for `ctmcCumRewardLaplace` when `0 < s`. -/
theorem ctmcCumRewardLaplace_departure_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (r : S → ℝ) {s : ℝ} (hs : 0 < s) (i : S) :
    (s + Matrix.departureRate Q i) * ctmcCumRewardLaplace Q r s i =
      s⁻¹ * r i + ∑ j ∈ Finset.univ.erase i, Q i j * ctmcCumRewardLaplace Q r s j := by
  have h := (Matrix.ctmcResolventMat_componentwise_mulVec_eq_iff hQ s
    (ctmcCumRewardLaplace Q r s) (s⁻¹ • r)).mp
    (ctmcResolventMat_mulVec_ctmcCumRewardLaplace hQ r hs) i
  rw [Pi.smul_apply, smul_eq_mul] at h
  linarith

/-- Frequency-domain uniqueness: any solution `u` to `ctmcResolventMat Q s *ᵥ u = s⁻¹ • r`
for `0 < s` equals `ctmcCumRewardLaplace Q r s`. -/
theorem ctmcCumRewardLaplace_eq_of_ctmcResolventMat_mulVec_eq {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (r : S → ℝ) {s : ℝ} (hs : 0 < s) {u : S → ℝ}
    (hu : Matrix.ctmcResolventMat Q s *ᵥ u = s⁻¹ • r) :
    u = ctmcCumRewardLaplace Q r s := by
  have h := (Matrix.ctmcResolventMat_mulVec_eq_iff_eq_inv_mulVec hQ hs u (s⁻¹ • r)).mp hu
  rw [ctmcCumRewardLaplace_eq_smul_inv_mulVec hQ r hs]
  simpa [Matrix.mulVec_smul] using h

/-- **Time-domain uniqueness via Lerch's theorem (direct Laplace equality)**: if `W` is
componentwise continuous on `(0, ∞)`, `t ↦ exp (-s₀ * t) * W t i` is integrable on `(0, ∞)` for
some `s₀ > 0`, and its Laplace transform agrees with `ctmcCumRewardLaplace Q r s` for all `s ≥ s₀`,
then `W t = ctmcCumReward Q r t` for all `t > 0`. -/
theorem eqOn_ctmcCumReward_of_laplace_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (r : S → ℝ)
    {W : ℝ → S → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hcont : ∀ i, ContinuousOn (fun t ↦ W t i) (Ioi 0))
    (hint : ∀ i, IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * W t i) (Ioi 0))
    (hlap : ∀ s ≥ s₀, ∀ i,
      LaplaceTransform.realLaplaceTransform (fun t ↦ W t i) s = ctmcCumRewardLaplace Q r s i) :
    ∀ t ∈ Ioi (0 : ℝ), W t = ctmcCumReward Q r t := by
  intro t ht
  ext i
  refine eq_of_laplace_eq_of_continuousOn (hcont i)
    (continuous_ctmcCumReward_apply Q r i).continuousOn
    (by simpa only [neg_mul] using hint i)
    (by simpa only [neg_mul] using integrableOn_exp_neg_mul_ctmcCumReward_apply hQ r hs₀ i)
    (fun s hs ↦ by
      have h1 := (hlap s hs i).trans (ctmcCumRewardLaplace_apply_eq_integral Q r s i)
      rw [LaplaceTransform.realLaplaceTransform_def] at h1
      simpa only [← neg_mul] using h1) ht

/-- **Time-domain uniqueness via Lerch's theorem (resolvent equation)**: if `W` is componentwise
continuous on `(0, ∞)` with `t ↦ exp (-s₀ * t) * W t i` integrable on `(0, ∞)` (`0 < s₀`) and
its Laplace transform solves `(s • 1 - Q) *ᵥ \tilde{W}(s) = s⁻¹ • r` for all `s ≥ s₀`, then
`W t = ctmcCumReward Q r t` for all `t > 0`. -/
theorem eqOn_ctmcCumReward_of_resolvent_laplace_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (r : S → ℝ) {W : ℝ → S → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hcont : ∀ i, ContinuousOn (fun t ↦ W t i) (Ioi 0))
    (hint : ∀ i, IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * W t i) (Ioi 0))
    (hsys : ∀ s ≥ s₀, Matrix.ctmcResolventMat Q s *ᵥ
      (fun i ↦ LaplaceTransform.realLaplaceTransform (fun t ↦ W t i) s) = s⁻¹ • r) :
    ∀ t ∈ Ioi (0 : ℝ), W t = ctmcCumReward Q r t := by
  refine eqOn_ctmcCumReward_of_laplace_eq hQ r hs₀ hcont hint fun s hs i ↦ ?_
  exact congr_fun (ctmcCumRewardLaplace_eq_of_ctmcResolventMat_mulVec_eq hQ r
    (lt_of_lt_of_le hs₀ hs) (hsys s hs)) i

/-- Extension of Lerch time-domain uniqueness to `[0, ∞)` when `W` is componentwise continuous on
`[0, ∞)`. -/
theorem eq_ctmcCumReward_on_Ici_of_resolvent_laplace_eq {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (r : S → ℝ) {W : ℝ → S → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hcont : ∀ i, ContinuousOn (fun t ↦ W t i) (Ici 0))
    (hint : ∀ i, IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * W t i) (Ioi 0))
    (hsys : ∀ s ≥ s₀, Matrix.ctmcResolventMat Q s *ᵥ
      (fun i ↦ LaplaceTransform.realLaplaceTransform (fun t ↦ W t i) s) = s⁻¹ • r) :
    ∀ t ∈ Ici (0 : ℝ), W t = ctmcCumReward Q r t := by
  have hIoi := eqOn_ctmcCumReward_of_resolvent_laplace_eq hQ r hs₀
    (fun i ↦ (hcont i).mono Ioi_subset_Ici_self) hint hsys
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
  · ext i
    have hW0 : Tendsto (fun u : ℝ ↦ W u i) (𝓝[>] 0) (𝓝 (W 0 i)) :=
      ((hcont i 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    have hV0 : Tendsto (fun u : ℝ ↦ ctmcCumReward Q r u i) (𝓝[>] 0)
        (𝓝 (ctmcCumReward Q r 0 i)) :=
      (continuous_ctmcCumReward_apply Q r i).continuousAt.continuousWithinAt
    have heq : (fun u : ℝ ↦ W u i) =ᶠ[𝓝[>] 0] fun u : ℝ ↦ ctmcCumReward Q r u i :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ congr_fun (hIoi x hx) i
    exact tendsto_nhds_unique hW0 (hV0.congr' heq.symm)
  · exact hIoi t hpos

end CumRewardLaplace

/-! ### 4. Positive and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Row dominance margin of `ctmcResolventMat flipGeneratorFinTwo s` equals `s` for `0 ≤ s`. -/
theorem rowDomMargin_ctmcResolventMat_flipGeneratorFinTwo {s : ℝ} (hs : 0 ≤ s) (i : Fin 2) :
    (Matrix.ctmcResolventMat Matrix.flipGeneratorFinTwo s).rowDomMargin i = s :=
  Matrix.rowDomMargin_ctmcResolventMat Matrix.isMarkovGenerator_flipGeneratorFinTwo hs i

/-- Strict row diagonal dominance and unit invertibility of
`ctmcResolventMat flipGeneratorFinTwo s` for `0 < s`. -/
theorem isUnit_ctmcResolventMat_flipGeneratorFinTwo {s : ℝ} (hs : 0 < s) :
    (Matrix.ctmcResolventMat Matrix.flipGeneratorFinTwo s).IsStrictlyRowDiagDominant ∧
      IsUnit (Matrix.ctmcResolventMat Matrix.flipGeneratorFinTwo s) :=
  ⟨Matrix.isStrictlyRowDiagDominant_ctmcResolventMat
      Matrix.isMarkovGenerator_flipGeneratorFinTwo hs,
    Matrix.isUnit_ctmcResolventMat Matrix.isMarkovGenerator_flipGeneratorFinTwo hs⟩

/-- Explicit determinant `det (ctmcResolventMat flipGeneratorFinTwo s) = s * (s + 2)`. -/
theorem det_ctmcResolventMat_flipGeneratorFinTwo (s : ℝ) :
    (Matrix.ctmcResolventMat Matrix.flipGeneratorFinTwo s).det = s * (s + 2) := by
  rw [Matrix.det_fin_two]
  norm_num [Matrix.ctmcResolventMat_apply, Matrix.flipGeneratorFinTwo_apply]; ring

/-- Closed form of `Matrix.ctmcTransitionLaplace Matrix.flipGeneratorFinTwo s` for `0 < s`. -/
theorem ctmcTransitionLaplace_flipGeneratorFinTwo_apply {s : ℝ} (hs : 0 < s) (i j : Fin 2) :
    Matrix.ctmcTransitionLaplace Matrix.flipGeneratorFinTwo s i j =
      if i = j then (s + 1) / (s * (s + 2)) else 1 / (s * (s + 2)) := by
  let v : Fin 2 → ℝ := fun k ↦ if i = k then (s + 1) / (s * (s + 2)) else 1 / (s * (s + 2))
  have hv : ∀ k : Fin 2, s * v k - ∑ l : Fin 2, v l * Matrix.flipGeneratorFinTwo l k =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i k := fun k ↦ by
    have hs2 : s + 2 ≠ 0 := by linarith
    fin_cases i <;> fin_cases k <;>
      simp only [v, Fin.sum_univ_two, Matrix.flipGeneratorFinTwo_apply, Matrix.one_apply] <;>
      norm_num <;> field_simp [hs.ne', hs2] <;> ring
  have hrow := ((Matrix.ctmcTransitionLaplace_row_eq_iff
    Matrix.isMarkovGenerator_flipGeneratorFinTwo hs i v).mp hv).symm
  simpa [v] using congr_fun hrow j

/-- Closed form of `ctmcCumReward Matrix.flipGeneratorFinTwo r t i` for arbitrary `r` and `t`. -/
theorem ctmcCumReward_flipGeneratorFinTwo_apply (r : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    ctmcCumReward Matrix.flipGeneratorFinTwo r t i =
      (r 0 + r 1) / 2 * t + (r i - r (1 - i)) / 4 * (1 - Real.exp (-2 * t)) := by
  let W : ℝ → Fin 2 → ℝ := fun u k ↦
    (r 0 + r 1) / 2 * u + (r k - r (1 - k)) / 4 * (1 - Real.exp (-2 * u))
  have hW0 : W 0 = 0 := by ext k; simp [W]
  have hderiv : ∀ u : ℝ, HasDerivAt W (r + Matrix.flipGeneratorFinTwo *ᵥ W u) u := fun u ↦ by
    rw [hasDerivAt_pi]; intro k
    have h1 : HasDerivAt (fun v : ℝ ↦ (r 0 + r 1) / 2 * v) ((r 0 + r 1) / 2) u := by
      simpa using (hasDerivAt_id u).const_mul ((r 0 + r 1) / 2)
    have h2 : HasDerivAt (fun v : ℝ ↦ 1 - Real.exp (-2 * v)) (2 * Real.exp (-2 * u)) u := by
      have he : HasDerivAt (fun v : ℝ ↦ Real.exp (-2 * v)) ((-2) * Real.exp (-2 * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-2 : ℝ)).exp
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub he
    refine (h1.add (h2.const_mul ((r k - r (1 - k)) / 4))).congr_deriv ?_
    fin_cases k <;>
      (simp only [W, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.flipGeneratorFinTwo_apply]; norm_num; ring)
  exact congr_fun (eq_ctmcCumReward_of_hasDerivAt Matrix.flipGeneratorFinTwo r hW0 hderiv t).symm i

/-- Closed form of `ctmcCumRewardLaplace Matrix.flipGeneratorFinTwo r s i` for `0 < s`. -/
theorem ctmcCumRewardLaplace_flipGeneratorFinTwo_apply (r : Fin 2 → ℝ) {s : ℝ} (hs : 0 < s)
    (i : Fin 2) :
    ctmcCumRewardLaplace Matrix.flipGeneratorFinTwo r s i =
      ((s + 1) * r i + r (1 - i)) / (s ^ 2 * (s + 2)) := by
  rw [ctmcCumRewardLaplace_eq_smul_transitionLaplace_mulVec
    Matrix.isMarkovGenerator_flipGeneratorFinTwo r hs]
  have hs2 : s + 2 ≠ 0 := by linarith
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      ctmcTransitionLaplace_flipGeneratorFinTwo_apply hs]
    norm_num; field_simp [hs.ne', hs2]
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      ctmcTransitionLaplace_flipGeneratorFinTwo_apply hs]
    norm_num; field_simp [hs.ne', hs2]; ring

/-- Concrete positive witness: for holding rates `![1, 0]` and unit jump costs on
`Matrix.flipGeneratorFinTwo`, `ctmcRewardRate = ![2, 1]` and
`ctmcCumRewardLaplace ... 1 0 = 5 / 3`. -/
theorem ctmcCumRewardLaplace_flipGeneratorFinTwo_witness :
    ctmcRewardRate Matrix.flipGeneratorFinTwo ![1, 0] (fun _ _ ↦ 1) = ![2, 1] ∧
      ctmcCumRewardLaplace Matrix.flipGeneratorFinTwo ![2, 1] 1 0 = 5 / 3 := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [ctmcRewardRate_apply, Matrix.flipGeneratorFinTwo_apply]
  · rw [ctmcCumRewardLaplace_flipGeneratorFinTwo_apply _ one_pos 0]; norm_num

/-- Sharpness at `s = 0`: `ctmcResolventMat flipGeneratorFinTwo 0` has determinant `0`, is not
strictly row diagonally dominant, and is not a unit. -/
theorem not_isUnit_ctmcResolventMat_flipGeneratorFinTwo_zero :
    (Matrix.ctmcResolventMat Matrix.flipGeneratorFinTwo 0).det = 0 ∧
      ¬ (Matrix.ctmcResolventMat Matrix.flipGeneratorFinTwo 0).IsStrictlyRowDiagDominant ∧
      ¬ IsUnit (Matrix.ctmcResolventMat Matrix.flipGeneratorFinTwo 0) := by
  have hdet : (Matrix.ctmcResolventMat Matrix.flipGeneratorFinTwo 0).det = 0 := by
    rw [det_ctmcResolventMat_flipGeneratorFinTwo]; norm_num
  refine ⟨hdet, fun hs ↦ hs.det_ne_zero hdet, fun hu ↦ ?_⟩
  have hdu : IsUnit (Matrix.ctmcResolventMat Matrix.flipGeneratorFinTwo 0).det :=
    hu.map Matrix.detMonoidHom
  rw [hdet] at hdu
  exact not_isUnit_zero hdu

/-- Sharpness at `s = 0`: `t ↦ Real.exp (-0 * t) * NormedSpace.exp (t • flipGeneratorFinTwo) 0 0`
is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_exp_smul_flipGeneratorFinTwo_zero :
    ¬ IntegrableOn (fun t : ℝ ↦
      Real.exp (-0 * t) * NormedSpace.exp (t • Matrix.flipGeneratorFinTwo) 0 0) (Ioi 0) := by
  intro hint
  have hnot : ¬ IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ioi 0) := by
    rw [integrableOn_const_iff]
    push Not
    exact ⟨by norm_num, by simp⟩
  refine hnot (hint.mono' (continuous_const.aestronglyMeasurable) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Matrix.exp_smul_flipGeneratorFinTwo_apply]
  simp only [↓reduceIte, neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  linarith [Real.exp_pos (-2 * t)]

/-- Sharpness of `Matrix.IsMarkovGenerator`: `Q = 1` on `Fin 2` is Metzler yet fails
`IsMarkovGenerator`, and at `s = 1 > 0` its resolvent `ctmcResolventMat 1 1 = 0` is not a unit. -/
theorem not_isUnit_ctmcResolventMat_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).IsMetzler ∧
      ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsMarkovGenerator ∧
      (Matrix.ctmcResolventMat (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).det = 0 ∧
      ¬ IsUnit (Matrix.ctmcResolventMat (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) := by
  have hres : Matrix.ctmcResolventMat (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 0 := by
    ext i j; simp [Matrix.ctmcResolventMat_apply]
  refine ⟨Matrix.isMetzler_one, Matrix.not_isMarkovGenerator_one_fin_two.2,
    by simp [hres], by simp [hres]⟩

/-- Sharpness of `Matrix.IsMarkovGenerator`: for `Q = 1` on `Fin 2`, even at `s = 1 > 0`,
`t ↦ Real.exp (-1 * t) * NormedSpace.exp (t • 1) 0 0 = 1` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_exp_neg_one_mul_exp_one_fin_two :
    ¬ IntegrableOn (fun t : ℝ ↦
      Real.exp (-1 * t) * NormedSpace.exp (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) (Ioi 0) := by
  have hfun : (fun t : ℝ ↦
      Real.exp (-1 * t) * NormedSpace.exp (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) =
      fun t : ℝ ↦ Real.exp (0 * t) := by
    ext t
    rw [Matrix.exp_smul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      ← Real.exp_add]
    congr 1; ring
  rw [hfun]
  exact fun h ↦ (TauCeti.integrableOn_exp_mul_Ioi_iff.mp h).false

/-- Sharpness of linear reward growth: for `Q = 1` on `Fin 2` (failing `IsMarkovGenerator`),
`‖ctmcCumReward 1 (fun _ ↦ 1) 1‖ > 1 = 1 * ‖fun _ : Fin 2 ↦ (1 : ℝ)‖`. -/
theorem one_lt_norm_ctmcCumReward_one_fin_two :
    1 < ‖ctmcCumReward (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) 1‖ := by
  have h0 : ctmcCumReward (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) 1 0 = Real.exp 1 - 1 := by
    rw [ctmcCumReward_apply]
    have hpt : (fun u : ℝ ↦
        (NormedSpace.exp (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ fun _ ↦ 1) 0) =
        fun u : ℝ ↦ Real.exp u := by
      ext u; simp [Matrix.exp_smul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp_rw [hpt, integral_exp, Real.exp_zero]
  have hgt : 1 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  exact hgt.trans_le ((le_abs_self _).trans (by
    simpa [← h0] using norm_le_pi_norm
      (ctmcCumReward (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) 1) 0))

end Witnesses

end ProbabilityTheory
