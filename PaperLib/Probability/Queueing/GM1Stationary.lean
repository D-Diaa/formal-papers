module

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import PaperLib.Probability.Queueing.MM1Waiting
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible
public import TauCeti.Probability.Kernel.PMF

import PaperLib.Probability.MarkovChain.PositiveRecurrence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Stationary Queue-Length and Waiting-Time Laws of the $G/M/1$ and $D/M/1$ Queues

This module develops the embedded arrival-epoch Markov chain of the single-server $G/M/1$ queue
with general interarrival distribution $\nu$ on $[0, \infty)$ and exponential service rate $\mu$,
its geometric stationary queue-length law, and the exact waiting-time distribution and sojourn-time
convexity of the deterministic-arrival $D/M/1$ queue via the principal Lambert $W$ branch:

1. **Embedded $G/M/1$ transition probabilities and Markov kernel**: arrival-epoch Poisson service
   probabilities `gm1ArrivalServiceProb`, row-normalized transition weights `gm1Transition`,
   row probability mass functions `gm1PMF`, and countable-state Markov kernel `gm1Kernel` on
   $\mathbb{N}$.
2. **Laplace transform, strict convexity, and unique geometric decay rate**: `gm1LaplaceTransform`,
   strict convexity `strictConvexOn_gm1LaplaceTransform` of
   $\eta \mapsto \mathcal{L}_\nu(\mu(1 - \eta))$ on $[0, 1]$, existence and uniqueness
   `existsUnique_gm1Root` of the subcritical root $\eta \in (0, 1)$, and `gm1DecayRate`.
3. **Geometric stationary distribution, global balance, irreducibility, and uniqueness**:
   `gm1StationaryPMF`, `gm1StationaryMeasure`, exact global balance
   `tsum_gm1Stationary_mul_transition`, kernel invariance `invariant_gm1Kernel`, counting-measure
   irreducibility `isIrreducible_gm1Kernel`, and uniqueness `eq_gm1StationaryMeasure_of_invariant`
   among invariant probability measures.
4. **Deterministic $D/M/1$ queue, Lambert $W$ decay rate, waiting-time law, and sojourn convexity**:
   `dm1DecayRate` expressed via `Real.lambertW`, equivalence with `gm1DecayRate` for Dirac
   interarrivals, `dm1WaitingMeasure`, cumulative distribution function, Erlang series expansion
   `hasSum_erlang_dm1WaitingMeasure`, mean and variance of waiting time, and `dm1MeanSystemDelay`
   with its derivative, strict anti-monotonicity, and strict convexity in service rate $\mu$.

## Main declarations

- `ProbabilityTheory.gm1ArrivalServiceProb`, `ProbabilityTheory.gm1Transition`,
  `ProbabilityTheory.gm1PMF`, `ProbabilityTheory.gm1Kernel`.
- `ProbabilityTheory.gm1LaplaceTransform`, `ProbabilityTheory.strictConvexOn_gm1LaplaceTransform`,
  `ProbabilityTheory.existsUnique_gm1Root`, `ProbabilityTheory.gm1DecayRate`.
- `ProbabilityTheory.gm1StationaryPMF`, `ProbabilityTheory.gm1StationaryMeasure`,
  `ProbabilityTheory.gm1StationaryMeasure_real_singleton`,
  `ProbabilityTheory.tsum_nat_mul_gm1StationaryPMF`,
  `ProbabilityTheory.tsum_gm1Stationary_mul_transition`, `ProbabilityTheory.invariant_gm1Kernel`,
  `ProbabilityTheory.isIrreducible_gm1Kernel`,
  `ProbabilityTheory.eq_gm1StationaryMeasure_of_invariant`.
- `ProbabilityTheory.dm1DecayRate`, `ProbabilityTheory.dm1DecayRate_eq_exp`,
  `ProbabilityTheory.dm1DecayRate_eq_gm1DecayRate`.
- `ProbabilityTheory.dm1WaitingMeasure`, `ProbabilityTheory.cdf_dm1WaitingMeasure`,
  `ProbabilityTheory.hasSum_erlang_dm1WaitingMeasure`,
  `ProbabilityTheory.integral_id_dm1WaitingMeasure`,
  `ProbabilityTheory.variance_id_dm1WaitingMeasure`.
- `ProbabilityTheory.dm1MeanSystemDelay`, `ProbabilityTheory.dm1MeanSystemDelay_eq_one_div_add`,
  `ProbabilityTheory.dm1MeanSystemDelay_eq_neg_div_log`,
  `ProbabilityTheory.hasDerivAt_dm1MeanSystemDelay`,
  `ProbabilityTheory.deriv_dm1MeanSystemDelay_neg`,
  `ProbabilityTheory.strictAntiOn_dm1MeanSystemDelay`,
  `ProbabilityTheory.hasDerivAt_deriv_dm1DecayRate`,
  `ProbabilityTheory.hasDerivAt_deriv_dm1MeanSystemDelay`,
  `ProbabilityTheory.deriv_deriv_dm1MeanSystemDelay_eq`,
  `ProbabilityTheory.deriv_deriv_dm1MeanSystemDelay_pos`,
  `ProbabilityTheory.strictConvexOn_dm1MeanSystemDelay`,
  `ProbabilityTheory.convexOn_dm1MeanSystemDelay`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Embedded $G/M/1$ Arrival-Epoch Markov Chain -/

section GM1Kernel

private lemma hasSum_exp_series (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  simpa [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private lemma hasSum_ennreal_ofReal {f : ℕ → ℝ} {a : ℝ} (hnn : ∀ n : ℕ, 0 ≤ f n)
    (hf : HasSum f a) :
    HasSum (fun n : ℕ ↦ ENNReal.ofReal (f n)) (ENNReal.ofReal a) := by
  simp_rw [ENNReal.ofReal]
  rw [ENNReal.hasSum_coe, NNReal.hasSum_iff_tendsto_nat]
  have hsum_eq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (f n).toNNReal) =
      fun N : ℕ ↦ (∑ n ∈ Finset.range N, f n).toNNReal := by
    ext N; rw [← Real.toNNReal_sum_of_nonneg fun n _ ↦ hnn n]
  rw [hsum_eq]
  exact continuous_real_toNNReal.continuousAt.tendsto.comp hf.tendsto_sum_nat

private lemma ae_nonneg_of_measure_Iio_zero {ν : Measure ℝ} (hν : ν (Iio 0) = 0) :
    ∀ᵐ t ∂ν, 0 ≤ t := by
  rw [ae_iff]; convert hν using 2; ext t; simp

private lemma integrable_exp_neg_mul {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun t : ℝ ↦ Real.exp (-s * t)) ν := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- Probability that `i` exponential service completions of rate `μ` occur during a single
interarrival period distributed according to `ν`. -/
def gm1ArrivalServiceProb (ν : Measure ℝ) (μ : ℝ) (i : ℕ) : ℝ :=
  ∫ t, Real.exp (-μ * t) * (μ * t) ^ i / (i.factorial : ℝ) ∂ν

/-- Definitional unfolding of `ProbabilityTheory.gm1ArrivalServiceProb`. -/
theorem gm1ArrivalServiceProb_def (ν : Measure ℝ) (μ : ℝ) (i : ℕ) :
    gm1ArrivalServiceProb ν μ i =
      ∫ t, Real.exp (-μ * t) * (μ * t) ^ i / (i.factorial : ℝ) ∂ν := rfl

/-- Evaluation of `gm1ArrivalServiceProb` at service rate `0` for a probability measure. -/
@[simp, grind =]
theorem gm1ArrivalServiceProb_zero_mu (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : ℕ) :
    gm1ArrivalServiceProb ν 0 i = if i = 0 then 1 else 0 := by
  rw [gm1ArrivalServiceProb_def]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [hi]

/-- Evaluation of `gm1ArrivalServiceProb` for a deterministic interarrival time
`Measure.dirac a`. -/
@[simp, grind =]
theorem gm1ArrivalServiceProb_dirac (a μ : ℝ) (i : ℕ) :
    gm1ArrivalServiceProb (Measure.dirac a) μ i =
      Real.exp (-μ * a) * (μ * a) ^ i / (i.factorial : ℝ) := by
  rw [gm1ArrivalServiceProb_def, integral_dirac]

/-- Nonnegativity of `gm1ArrivalServiceProb ν μ i` when `0 ≤ μ` and `ν` is supported on
`[0, ∞)`. -/
theorem gm1ArrivalServiceProb_nonneg {ν : Measure ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hν : ν (Iio 0) = 0) (i : ℕ) : 0 ≤ gm1ArrivalServiceProb ν μ i := by
  rw [gm1ArrivalServiceProb_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with t ht
  positivity

private lemma hasSum_pow_mul_gm1ArrivalServiceProb_aux {ν : Measure ℝ} {μ z : ℝ} (hμ : 0 ≤ μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun i : ℕ ↦ z ^ i * gm1ArrivalServiceProb ν μ i)
      (∫ t, Real.exp (-μ * (1 - z) * t) ∂ν) := by
  let F : ℕ → ℝ → ℝ := fun i t ↦ z ^ i * (Real.exp (-μ * t) * (μ * t) ^ i / (i.factorial : ℝ))
  let bound : ℕ → ℝ → ℝ := fun i t ↦
    Real.exp (-μ * max t 0) * (μ * max t 0) ^ i / (i.factorial : ℝ)
  have hpoint : ∀ t : ℝ, HasSum (fun i ↦ F i t) (Real.exp (-μ * (1 - z) * t)) := fun t ↦ by
    have hexp := (hasSum_exp_series (z * μ * t)).mul_left (Real.exp (-μ * t))
    have hfun : (fun i : ℕ ↦ Real.exp (-μ * t) * ((z * μ * t) ^ i / (i.factorial : ℝ))) =
        fun i : ℕ ↦ F i t := by ext i; simp only [F, mul_pow]; ring
    have hval : Real.exp (-μ * t) * Real.exp (z * μ * t) = Real.exp (-μ * (1 - z) * t) := by
      rw [← Real.exp_add]; ring_nf
    rwa [hfun, hval] at hexp
  have hbound_sum : ∀ t : ℝ, HasSum (fun i ↦ bound i t) 1 := fun t ↦ by
    have hexp := (hasSum_exp_series (μ * max t 0)).mul_left (Real.exp (-μ * max t 0))
    have hfun : (fun i : ℕ ↦
        Real.exp (-μ * max t 0) * ((μ * max t 0) ^ i / (i.factorial : ℝ))) =
        fun i : ℕ ↦ bound i t := by ext i; simp only [bound]; ring
    have hval : Real.exp (-μ * max t 0) * Real.exp (μ * max t 0) = 1 := by
      rw [← Real.exp_add, show -μ * max t 0 + μ * max t 0 = 0 by ring, Real.exp_zero]
    rwa [hfun, hval] at hexp
  have h_bound : ∀ i : ℕ, ∀ᵐ t ∂ν, ‖F i t‖ ≤ bound i t := fun i ↦ by
    filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with t ht
    rw [Real.norm_of_nonneg (by dsimp only [F]; positivity)]
    dsimp only [F, bound]
    rw [max_eq_left ht]
    have hterm_nn : 0 ≤ Real.exp (-μ * t) * (μ * t) ^ i / (i.factorial : ℝ) := by positivity
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hz0 hz1) hterm_nn
  have hbound_int : Integrable (fun t : ℝ ↦ ∑' i : ℕ, bound i t) ν := by
    simp [fun t ↦ (hbound_sum t).tsum_eq]
  have h_dom := hasSum_integral_of_dominated_convergence bound
    (fun i ↦ by dsimp only [F]; fun_prop) h_bound
    (ae_of_all ν fun t ↦ (hbound_sum t).summable) hbound_int (ae_of_all ν hpoint)
  refine h_dom.congr_fun fun i ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, gm1ArrivalServiceProb_def]

/-- Generating-function series identity for `gm1ArrivalServiceProb`: for `0 ≤ z ≤ 1`,
`∑' i, z ^ i * gm1ArrivalServiceProb ν μ i = ∫ t, Real.exp (-μ * (1 - z) * t) ∂ν`. -/
theorem tsum_pow_mul_gm1ArrivalServiceProb {ν : Measure ℝ} {μ z : ℝ} (hμ : 0 ≤ μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∑' i : ℕ, z ^ i * gm1ArrivalServiceProb ν μ i = ∫ t, Real.exp (-μ * (1 - z) * t) ∂ν :=
  (hasSum_pow_mul_gm1ArrivalServiceProb_aux hμ hν hz0 hz1).tsum_eq

/-- Summability of `gm1ArrivalServiceProb ν μ` to `1` when `0 ≤ μ`, `[IsProbabilityMeasure ν]`,
and `ν (Iio 0) = 0`. -/
theorem hasSum_gm1ArrivalServiceProb {ν : Measure ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) :
    HasSum (gm1ArrivalServiceProb ν μ) 1 := by
  simpa using hasSum_pow_mul_gm1ArrivalServiceProb_aux hμ hν zero_le_one le_rfl

/-- Total mass identity `∑' i, gm1ArrivalServiceProb ν μ i = 1` for `0 ≤ μ`,
`[IsProbabilityMeasure ν]`, and `ν (Iio 0) = 0`. -/
theorem tsum_gm1ArrivalServiceProb {ν : Measure ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) :
    ∑' i : ℕ, gm1ArrivalServiceProb ν μ i = 1 :=
  (hasSum_gm1ArrivalServiceProb hμ hν).tsum_eq

/-- One-step transition probability from state `j` to state `k` in the embedded arrival-epoch
Markov chain of the $G/M/1$ queue with interarrival distribution `ν` and service rate `μ`. -/
def gm1Transition (ν : Measure ℝ) (μ : ℝ) (j k : ℕ) : ℝ :=
  if k = 0 then 1 - ∑ i ∈ Finset.range (j + 1), gm1ArrivalServiceProb ν μ i
  else if k ≤ j + 1 then gm1ArrivalServiceProb ν μ (j + 1 - k) else 0

/-- Definitional unfolding of `ProbabilityTheory.gm1Transition`. -/
theorem gm1Transition_def (ν : Measure ℝ) (μ : ℝ) (j k : ℕ) :
    gm1Transition ν μ j k =
      if k = 0 then 1 - ∑ i ∈ Finset.range (j + 1), gm1ArrivalServiceProb ν μ i
      else if k ≤ j + 1 then gm1ArrivalServiceProb ν μ (j + 1 - k) else 0 := rfl

/-- Boundary transition weight `gm1Transition ν μ j 0` into the empty-queue state `0`. -/
@[simp, grind =]
theorem gm1Transition_zero (ν : Measure ℝ) (μ : ℝ) (j : ℕ) :
    gm1Transition ν μ j 0 = 1 - ∑ i ∈ Finset.range (j + 1), gm1ArrivalServiceProb ν μ i := by
  rw [gm1Transition_def, ite_eq_left rfl]

/-- Interior transition weight `gm1Transition ν μ j (k + 1)` when `k ≤ j`. -/
@[simp, grind =]
theorem gm1Transition_succ_of_le {ν : Measure ℝ} {μ : ℝ} {j k : ℕ} (hk : k ≤ j) :
    gm1Transition ν μ j (k + 1) = gm1ArrivalServiceProb ν μ (j - k) := by
  rw [gm1Transition_def, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left (Nat.succ_le_succ hk)]
  congr 1; omega

/-- Vanishing of upward jumps exceeding `+1`: `gm1Transition ν μ j k = 0` for `j + 1 < k`. -/
@[simp, grind =]
theorem gm1Transition_of_gt {ν : Measure ℝ} {μ : ℝ} {j k : ℕ} (hk : j + 1 < k) :
    gm1Transition ν μ j k = 0 := by
  rw [gm1Transition_def, ite_eq_right (by omega), ite_eq_right (not_le.mpr hk)]

/-- Nonnegativity of `gm1Transition ν μ j k` for `0 ≤ μ`, `[IsProbabilityMeasure ν]`, and
`ν (Iio 0) = 0`. -/
theorem gm1Transition_nonneg {ν : Measure ℝ} {μ : ℝ} (hμ : 0 ≤ μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (j k : ℕ) : 0 ≤ gm1Transition ν μ j k := by
  rcases k with _ | k
  · rw [gm1Transition_zero, sub_nonneg]
    have hsum := hasSum_gm1ArrivalServiceProb hμ hν
    simpa [hsum.tsum_eq] using hsum.summable.sum_le_tsum (Finset.range (j + 1))
      (fun i _ ↦ gm1ArrivalServiceProb_nonneg hμ hν i)
  · rcases le_or_gt k j with hk | hk
    · rw [gm1Transition_succ_of_le hk]; exact gm1ArrivalServiceProb_nonneg hμ hν (j - k)
    · rw [gm1Transition_of_gt (Nat.succ_lt_succ hk)]

/-- Each row `gm1Transition ν μ j` has sum `1`. -/
theorem hasSum_gm1Transition (ν : Measure ℝ) (μ : ℝ) (j : ℕ) :
    HasSum (gm1Transition ν μ j) 1 := by
  have hsupp : ∀ k : ℕ, k ∉ Finset.range (j + 2) → gm1Transition ν μ j k = 0 := fun k hk ↦
    gm1Transition_of_gt (not_lt.mp (Finset.mem_range.not.mp hk))
  have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hsupp
  have hsum_eq : ∑ k ∈ Finset.range (j + 2), gm1Transition ν μ j k = 1 := by
    rw [Finset.sum_range_succ' _ (j + 1), gm1Transition_zero]
    have hshift : ∑ k ∈ Finset.range (j + 1), gm1Transition ν μ j (k + 1) =
        ∑ k ∈ Finset.range (j + 1), gm1ArrivalServiceProb ν μ (j + 1 - 1 - k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [gm1Transition_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
          Nat.add_sub_cancel]
    rw [hshift, Finset.sum_range_reflect (gm1ArrivalServiceProb ν μ) (j + 1)]
    ring
  rwa [hsum_eq] at hfin

/-- Row-sum identity `∑' k, gm1Transition ν μ j k = 1`. -/
theorem tsum_gm1Transition (ν : Measure ℝ) (μ : ℝ) (j : ℕ) :
    ∑' k : ℕ, gm1Transition ν μ j k = 1 :=
  (hasSum_gm1Transition ν μ j).tsum_eq

/-- Row probability mass function on `ℕ` for state `j` of the embedded $G/M/1$ chain. -/
def gm1PMF (ν : Measure ℝ) (μ : ℝ) (hμ : 0 ≤ μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (j : ℕ) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (gm1Transition ν μ j k), (by
    simpa using hasSum_ennreal_ofReal (gm1Transition_nonneg hμ hν j)
      (hasSum_gm1Transition ν μ j))⟩

/-- Definitional unfolding of `ProbabilityTheory.gm1PMF`. -/
theorem gm1PMF_def (ν : Measure ℝ) (μ : ℝ) (hμ : 0 ≤ μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (j : ℕ) :
    gm1PMF ν μ hμ hν j = ⟨fun k ↦ ENNReal.ofReal (gm1Transition ν μ j k), (by
      simpa using hasSum_ennreal_ofReal (gm1Transition_nonneg hμ hν j)
        (hasSum_gm1Transition ν μ j))⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gm1PMF`. -/
@[simp, grind =]
theorem gm1PMF_apply (ν : Measure ℝ) (μ : ℝ) (hμ : 0 ≤ μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (j k : ℕ) :
    gm1PMF ν μ hμ hν j k = ENNReal.ofReal (gm1Transition ν μ j k) := rfl

/-- Embedded arrival-epoch Markov transition kernel on `ℕ` of a $G/M/1$ queue with interarrival
law `ν` supported on `[0, ∞)` and service rate `μ ≥ 0`. -/
def gm1Kernel (ν : Measure ℝ) (μ : ℝ) (hμ : 0 ≤ μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) : Kernel ℕ ℕ :=
  Kernel.ofPMF (gm1PMF ν μ hμ hν)

/-- Definitional unfolding of `ProbabilityTheory.gm1Kernel`. -/
theorem gm1Kernel_def (ν : Measure ℝ) (μ : ℝ) (hμ : 0 ≤ μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) :
    gm1Kernel ν μ hμ hν = Kernel.ofPMF (gm1PMF ν μ hμ hν) := rfl

/-- `gm1Kernel ν μ hμ hν` is a Markov kernel. -/
instance instIsMarkovKernelGm1Kernel (ν : Measure ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) :
    IsMarkovKernel (gm1Kernel ν μ hμ hν) := by
  rw [gm1Kernel_def]; infer_instance

/-- Extended-real singleton transition mass `(gm1Kernel ν μ hμ hν) j {k}`. -/
@[simp, grind =]
theorem gm1Kernel_apply_singleton (ν : Measure ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (j k : ℕ) :
    gm1Kernel ν μ hμ hν j {k} = ENNReal.ofReal (gm1Transition ν μ j k) := by
  rw [gm1Kernel_def, Kernel.ofPMF_apply_singleton, gm1PMF_apply]

/-- Real-valued singleton transition mass `(gm1Kernel ν μ hμ hν j).real {k}`. -/
@[simp, grind =]
theorem gm1Kernel_real_singleton (ν : Measure ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (j k : ℕ) :
    (gm1Kernel ν μ hμ hν j).real {k} = gm1Transition ν μ j k := by
  rw [measureReal_def, gm1Kernel_apply_singleton,
    ENNReal.toReal_ofReal (gm1Transition_nonneg hμ hν j k)]

end GM1Kernel

/-! ### 2. Laplace Transform, Strict Convexity, and Unique Subcritical Root -/

section LaplaceAndRoot

/-- Laplace–Stieltjes transform `∫ t, Real.exp (-s * t) ∂ν` of a measure `ν` on `ℝ`. -/
def gm1LaplaceTransform (ν : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ t, Real.exp (-s * t) ∂ν

/-- Definitional unfolding of `ProbabilityTheory.gm1LaplaceTransform`. -/
theorem gm1LaplaceTransform_def (ν : Measure ℝ) (s : ℝ) :
    gm1LaplaceTransform ν s = ∫ t, Real.exp (-s * t) ∂ν := rfl

/-- Evaluation of `gm1LaplaceTransform` at `s = 0` for a probability measure. -/
@[simp, grind =]
theorem gm1LaplaceTransform_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    gm1LaplaceTransform ν 0 = 1 := by
  simp [gm1LaplaceTransform_def]

/-- Evaluation of `gm1LaplaceTransform` for a Dirac point mass `Measure.dirac a`. -/
@[simp, grind =]
theorem gm1LaplaceTransform_dirac (a s : ℝ) :
    gm1LaplaceTransform (Measure.dirac a) s = Real.exp (-s * a) := by
  rw [gm1LaplaceTransform_def, integral_dirac]

/-- Strict convexity of `η ↦ gm1LaplaceTransform ν (μ * (1 - η))` on `[0, 1]` when `0 < μ`,
`[IsProbabilityMeasure ν]`, `ν (Iio 0) = 0`, and `ν (Ioi 0) ≠ 0`. -/
theorem strictConvexOn_gm1LaplaceTransform {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hν_pos : ν (Ioi 0) ≠ 0) :
    StrictConvexOn ℝ (Icc 0 1) (fun η ↦ gm1LaplaceTransform ν (μ * (1 - η))) := by
  refine ⟨convex_Icc 0 1, fun η₁ hη₁ η₂ hη₂ hne a b ha hb hab ↦ ?_⟩
  have hcomb : a * η₁ + b * η₂ ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hη₁ hη₂ ha.le hb.le hab
  have hi₁ := integrable_exp_neg_mul hν (mul_nonneg hμ.le (sub_nonneg.mpr hη₁.2))
  have hi₂ := integrable_exp_neg_mul hν (mul_nonneg hμ.le (sub_nonneg.mpr hη₂.2))
  have hic := integrable_exp_neg_mul hν (mul_nonneg hμ.le (sub_nonneg.mpr hcomb.2))
  let f₁ : ℝ → ℝ := fun t ↦ a * Real.exp (-(μ * (1 - η₁)) * t)
  let f₂ : ℝ → ℝ := fun t ↦ b * Real.exp (-(μ * (1 - η₂)) * t)
  let fc : ℝ → ℝ := fun t ↦ Real.exp (-(μ * (1 - (a * η₁ + b * η₂))) * t)
  let h : ℝ → ℝ := fun t ↦ f₁ t + f₂ t - fc t
  have hcomb_arg : ∀ t : ℝ, -(μ * (1 - (a * η₁ + b * η₂))) * t =
      a * (-(μ * (1 - η₁)) * t) + b * (-(μ * (1 - η₂)) * t) := fun t ↦ by
    rw [show a = 1 - b by linarith]; ring
  have h_nn : ∀ t : ℝ, 0 ≤ h t := fun t ↦ by
    dsimp only [h, f₁, f₂, fc]; rw [hcomb_arg t, sub_nonneg]
    simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ (-(μ * (1 - η₁)) * t))
      (mem_univ (-(μ * (1 - η₂)) * t)) ha.le hb.le hab
  have h_supp : Ioi (0 : ℝ) ⊆ Function.support h := fun t ht ↦ by
    have harg_ne : -(μ * (1 - η₁)) * t ≠ -(μ * (1 - η₂)) * t := fun heq ↦ hne <| by
      have h1 : μ * (1 - η₁) * t = μ * (1 - η₂) * t := by linarith
      linarith [mul_left_cancel₀ hμ.ne' (mul_right_cancel₀ (ne_of_gt ht) h1)]
    have hlt : fc t < f₁ t + f₂ t := by
      dsimp only [f₁, f₂, fc]; rw [hcomb_arg t]
      simpa [smul_eq_mul] using strictConvexOn_exp.2 (mem_univ (-(μ * (1 - η₁)) * t))
        (mem_univ (-(μ * (1 - η₂)) * t)) harg_ne ha hb hab
    exact Function.mem_support.mpr (sub_pos.mpr hlt).ne'
  have hint_pos : 0 < ∫ t, h t ∂ν :=
    (integral_pos_iff_support_of_nonneg_ae (ae_of_all ν h_nn)
      (((hi₁.const_mul a).add (hi₂.const_mul b)).sub hic)).mpr
      (pos_iff_ne_zero.mpr fun h0 ↦ hν_pos (measure_mono_null h_supp h0))
  have hint_eq : ∫ t, h t ∂ν =
      a * gm1LaplaceTransform ν (μ * (1 - η₁)) + b * gm1LaplaceTransform ν (μ * (1 - η₂)) -
        gm1LaplaceTransform ν (μ * (1 - (a * η₁ + b * η₂))) := by
    have hi12 : Integrable (fun t ↦ f₁ t + f₂ t) ν := (hi₁.const_mul a).add (hi₂.const_mul b)
    have h_fn : ∫ t, h t ∂ν = ∫ t, (f₁ t + f₂ t) - fc t ∂ν := rfl
    rw [h_fn, integral_sub hi12 hic, integral_add (hi₁.const_mul a) (hi₂.const_mul b)]
    simp only [integral_const_mul, gm1LaplaceTransform_def]
  simp only [smul_eq_mul]; linarith

private lemma measure_Ioi_zero_ne_zero_of_mul_integral_gt {ν : Measure ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hint : Integrable id ν) (hmean : 1 < μ * ∫ t, t ∂ν) :
    ν (Ioi 0) ≠ 0 := by
  have hint_pos : 0 < ∫ t, id t ∂ν := by dsimp [id]; nlinarith
  intro h0
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [setIntegral_measure_zero id h0, zero_add] at hsplit
  have hnonpos : ∫ t in (Ioi (0 : ℝ))ᶜ, id t ∂ν ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioi.compl fun t ht ↦ not_lt.mp ht
  linarith

private lemma continuousOn_gm1LaplaceTransform_Icc {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) :
    ContinuousOn (fun η ↦ gm1LaplaceTransform ν (μ * (1 - η))) (Icc 0 1) := by
  intro η₀ _
  have hcont_pt : ∀ t : ℝ, Continuous (fun η : ℝ ↦ Real.exp (-(μ * (1 - η)) * t)) :=
    fun t ↦ by fun_prop
  refine continuousWithinAt_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ))
    (Eventually.of_forall fun η ↦ by fun_prop) ?_ (integrable_const 1)
    (ae_of_all ν fun t ↦ (hcont_pt t).continuousWithinAt)
  filter_upwards [eventually_mem_nhdsWithin] with η hη
  filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsub : 0 ≤ 1 - η := sub_nonneg.mpr hη.2
  have hnn : 0 ≤ μ * (1 - η) * t := by positivity
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- Any fixed point `η ∈ [0, 1)` of `η ↦ gm1LaplaceTransform ν (μ * (1 - η))` when `0 ≤ μ`,
`[IsProbabilityMeasure ν]`, and `ν (Iio 0) = 0` is strictly positive. -/
theorem gm1Root_pos {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ η : ℝ} (hμ : 0 ≤ μ)
    (hν : ν (Iio 0) = 0) (hη : η ∈ Set.Ico (0 : ℝ) 1)
    (hfix : gm1LaplaceTransform ν (μ * (1 - η)) = η) :
    0 < η := by
  rcases eq_or_lt_of_le hη.1 with rfl | hpos
  · exfalso
    have hi : Integrable (fun t : ℝ ↦ Real.exp (-(μ * (1 - 0)) * t)) ν :=
      integrable_exp_neg_mul hν (by positivity)
    have hsupp : Function.support (fun t : ℝ ↦ Real.exp (-(μ * (1 - 0)) * t)) = univ := by
      ext t; simp
    have hsupp_pos : 0 < ν (Function.support fun t : ℝ ↦ Real.exp (-(μ * (1 - 0)) * t)) := by
      rw [hsupp]; simp
    have hint_pos : 0 < gm1LaplaceTransform ν (μ * (1 - 0)) :=
      (integral_pos_iff_support_of_nonneg_ae
        (ae_of_all ν fun t ↦ (Real.exp_pos _).le) hi).mpr hsupp_pos
    linarith
  · exact hpos

/-- Existence and uniqueness of the subcritical geometric decay rate `η ∈ [0, 1)` solving
`gm1LaplaceTransform ν (μ * (1 - η)) = η` when `0 < μ`, `[IsProbabilityMeasure ν]`,
`ν (Iio 0) = 0`, `Integrable id ν`, and `1 < μ * ∫ t, t ∂ν`. -/
theorem existsUnique_gm1Root {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (hint : Integrable id ν) (hmean : 1 < μ * ∫ t, t ∂ν) :
    ∃! η : ℝ, η ∈ Set.Ico (0 : ℝ) 1 ∧ gm1LaplaceTransform ν (μ * (1 - η)) = η := by
  let g : ℝ → ℝ := fun η ↦ gm1LaplaceTransform ν (μ * (1 - η))
  have hconv : StrictConvexOn ℝ (Icc 0 1) g := strictConvexOn_gm1LaplaceTransform hμ hν
    (measure_Ioi_zero_ne_zero_of_mul_integral_gt hμ hint hmean)
  have hg0 : 0 < g 0 := by
    have hi := integrable_exp_neg_mul hν (by positivity : 0 ≤ μ * (1 - 0))
    have hsupp : Function.support (fun t : ℝ ↦ Real.exp (-(μ * (1 - 0)) * t)) = univ := by
      ext t; simp
    exact (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all ν fun t ↦ (Real.exp_pos _).le) hi).mpr (by rw [hsupp]; simp)
  have hg1 : g 1 = 1 := by simp [g]
  let q : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 2) * (1 - Real.exp (-μ * (1 / ((n : ℝ) + 2)) * t))
  have hq_bound : ∀ n : ℕ, ∀ᵐ t ∂ν, ‖q n t‖ ≤ μ * ‖t‖ := fun n ↦ by
    filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with t ht
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hu_nn : 0 ≤ μ * (1 / ((n : ℝ) + 2)) * t := by positivity
    have hq_nn : 0 ≤ q n t := by
      dsimp only [q]
      rw [show -μ * (1 / ((n : ℝ) + 2)) * t = -(μ * (1 / ((n : ℝ) + 2)) * t) by ring]
      exact mul_nonneg hn_pos.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_nn)))
    rw [Real.norm_of_nonneg hq_nn, Real.norm_of_nonneg ht]
    have h1 : 1 - Real.exp (-(μ * (1 / ((n : ℝ) + 2)) * t)) ≤ μ * (1 / ((n : ℝ) + 2)) * t := by
      linarith [Real.add_one_le_exp (-(μ * (1 / ((n : ℝ) + 2)) * t))]
    dsimp only [q]
    rw [show -μ * (1 / ((n : ℝ) + 2)) * t = -(μ * (1 / ((n : ℝ) + 2)) * t) by ring]
    calc ((n : ℝ) + 2) * (1 - Real.exp (-(μ * (1 / ((n : ℝ) + 2)) * t)))
        ≤ ((n : ℝ) + 2) * (μ * (1 / ((n : ℝ) + 2)) * t) := mul_le_mul_of_nonneg_left h1 hn_pos.le
      _ = μ * t := by field_simp [hn_pos.ne']
  have hq_lim : ∀ᵐ t ∂ν, Tendsto (fun n : ℕ ↦ q n t) atTop (𝓝 (μ * t)) :=
    ae_of_all ν fun t ↦ by
      have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (-μ * x * t)) (-μ * t) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-μ)).mul_const t).exp
      have hseq_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp only [Function.comp_apply]; push_cast; ring
      have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Eventually.of_forall fun n ↦
          one_div_ne_zero (by positivity)⟩
      have hcomp := (hderiv.tendsto_slope_zero.comp hseq).neg
      rw [show -(-μ * t) = μ * t by ring] at hcomp
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      dsimp only [q, Function.comp_apply, slope_def_field]
      rw [zero_add, mul_zero, zero_mul, Real.exp_zero]; field_simp [hn_pos.ne']; ring
  have h_tend := tendsto_integral_of_dominated_convergence (fun t ↦ μ * ‖t‖)
    (fun n ↦ by dsimp only [q]; fun_prop) (hint.norm.const_mul μ) hq_bound hq_lim
  have hint_mu : ∫ t, μ * t ∂ν = μ * ∫ t, t ∂ν := integral_const_mul μ id
  rw [hint_mu] at h_tend
  obtain ⟨N, hN⟩ := (h_tend.eventually (eventually_gt_nhds hmean)).exists
  have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hint_qN : ∫ t, q N t ∂ν = ((N : ℝ) + 2) * (1 - g (1 - 1 / ((N : ℝ) + 2))) := by
    have hmu_n : 0 ≤ μ * (1 - (1 - 1 / ((N : ℝ) + 2))) :=
      mul_nonneg hμ.le (sub_nonneg.mpr (sub_le_self 1 (by positivity)))
    have hi2 : Integrable (fun t : ℝ ↦ Real.exp (-μ * (1 - (1 - 1 / ((N : ℝ) + 2))) * t)) ν := by
      simpa [neg_mul] using integrable_exp_neg_mul hν hmu_n
    rw [show q N = fun t ↦ ((N : ℝ) + 2) *
      (1 - Real.exp (-μ * (1 - (1 - 1 / ((N : ℝ) + 2))) * t)) from funext fun t ↦ by
        dsimp only [q]; ring_nf,
      integral_const_mul, integral_sub (integrable_const 1) hi2]
    simp [g, gm1LaplaceTransform_def]
  rw [hint_qN] at hN
  set η₁ : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hη₁_pos : 0 < η₁ := by dsimp only [η₁]; rw [sub_pos, div_lt_one hN_pos]; linarith
  have hη₁_lt : η₁ < 1 := by
    dsimp only [η₁]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity]
  have hgη₁ : g η₁ < η₁ := by
    have h1 : 1 / ((N : ℝ) + 2) < 1 - g η₁ := by rw [div_lt_iff₀ hN_pos]; linarith
    dsimp only [η₁]; linarith
  obtain ⟨η, hη_Icc, hη_eq⟩ := intermediate_value_Icc' hη₁_pos.le
    (((continuousOn_gm1LaplaceTransform_Icc hμ hν).mono
      (Icc_subset_Icc_right hη₁_lt.le)).sub continuousOn_id)
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (g η₁ - η₁) (g 0 - 0))
  have hη_Ico : η ∈ Set.Ico (0 : ℝ) 1 := ⟨hη_Icc.1, hη_Icc.2.trans_lt hη₁_lt⟩
  have hη_fix : g η = η := sub_eq_zero.mp hη_eq
  have h_no_two : ∀ x y : ℝ, x ∈ Set.Ico (0 : ℝ) 1 → y ∈ Set.Ico (0 : ℝ) 1 →
      g x = x → g y = y → x < y → False := fun x y hx hy hgx hgy hlt ↦ by
    set a : ℝ := (1 - y) / (1 - x)
    set b : ℝ := (y - x) / (1 - x)
    have hden : 0 < 1 - x := sub_pos.mpr hx.2
    have ha : 0 < a := div_pos (sub_pos.mpr hy.2) hden
    have hb : 0 < b := div_pos (sub_pos.mpr hlt) hden
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
    have hcomb : a * x + b * 1 = y := by dsimp only [a, b]; field_simp [hden.ne']; ring
    have hsc := hconv.2 (Ico_subset_Icc_self hx) (right_mem_Icc.mpr zero_le_one)
      (ne_of_lt hx.2) ha hb hab
    simp only [smul_eq_mul, hcomb, hgx, hgy, hg1] at hsc; linarith
  refine ⟨η, ⟨hη_Ico, hη_fix⟩, fun η' ⟨hη'_Ico, hη'_fix⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h_no_two η' η hη'_Ico hη_Ico hη'_fix hη_fix hlt
  · exact h_no_two η η' hη_Ico hη'_Ico hη_fix hη'_fix hlt

/-- Unique subcritical geometric decay rate `η ∈ (0, 1)` solving
`gm1LaplaceTransform ν (μ * (1 - η)) = η`, returning `0` if no root in `[0, 1)` exists. -/
def gm1DecayRate (ν : Measure ℝ) (μ : ℝ) : ℝ :=
  @dite ℝ (∃ η : ℝ, η ∈ Set.Ico (0 : ℝ) 1 ∧ gm1LaplaceTransform ν (μ * (1 - η)) = η)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `ProbabilityTheory.gm1DecayRate`. -/
theorem gm1DecayRate_def (ν : Measure ℝ) (μ : ℝ) :
    gm1DecayRate ν μ =
      @dite ℝ (∃ η : ℝ, η ∈ Set.Ico (0 : ℝ) 1 ∧ gm1LaplaceTransform ν (μ * (1 - η)) = η)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- When no root exists in `[0, 1)`, `gm1DecayRate ν μ` defaults to `0`. -/
@[simp, grind =]
theorem gm1DecayRate_of_not_exists {ν : Measure ℝ} {μ : ℝ}
    (h : ∀ η : ℝ, 0 ≤ η → η < 1 → gm1LaplaceTransform ν (μ * (1 - η)) ≠ η) :
    gm1DecayRate ν μ = 0 := by
  have hne : ¬ ∃ η : ℝ, η ∈ Set.Ico (0 : ℝ) 1 ∧ gm1LaplaceTransform ν (μ * (1 - η)) = η :=
    fun ⟨η, hη, hfix⟩ ↦ h η hη.1 hη.2 hfix
  rw [gm1DecayRate_def, dite_eq_right hne]

/-- Fixed-point equation satisfied by `gm1DecayRate ν μ` in the subcritical regime. -/
theorem gm1DecayRate_spec {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (hint : Integrable id ν) (hmean : 1 < μ * ∫ t, t ∂ν) :
    gm1LaplaceTransform ν (μ * (1 - gm1DecayRate ν μ)) = gm1DecayRate ν μ := by
  have hex := (existsUnique_gm1Root hμ hν hint hmean).exists
  rw [gm1DecayRate_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- In the subcritical regime, `gm1DecayRate ν μ` lies in the open unit interval `(0, 1)`. -/
theorem gm1DecayRate_mem_Ioo {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (hint : Integrable id ν) (hmean : 1 < μ * ∫ t, t ∂ν) :
    gm1DecayRate ν μ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hex := (existsUnique_gm1Root hμ hν hint hmean).exists
  have hmem : gm1DecayRate ν μ ∈ Set.Ico (0 : ℝ) 1 := by
    rw [gm1DecayRate_def, dite_eq_left hex]; exact (Classical.choose_spec hex).1
  exact ⟨gm1Root_pos hμ.le hν hmem (gm1DecayRate_spec hμ hν hint hmean), hmem.2⟩

/-- Identification of any root `η ∈ [0, 1)` of `gm1LaplaceTransform ν (μ * (1 - η)) = η` with
`gm1DecayRate ν μ`. -/
theorem eq_gm1DecayRate {ν : Measure ℝ} {μ η : ℝ} (hμ : 0 < μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (hint : Integrable id ν) (hmean : 1 < μ * ∫ t, t ∂ν)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) (hfix : gm1LaplaceTransform ν (μ * (1 - η)) = η) :
    η = gm1DecayRate ν μ :=
  (existsUnique_gm1Root hμ hν hint hmean).unique ⟨hη, hfix⟩
    ⟨Ioo_subset_Ico_self (gm1DecayRate_mem_Ioo hμ hν hint hmean),
      gm1DecayRate_spec hμ hν hint hmean⟩

end LaplaceAndRoot

/-! ### 3. Geometric Stationary Distribution, Global Balance, and Uniqueness -/

section GM1Stationary

/-- Geometric stationary probability mass function on `ℕ` assigning weight `(1 - η) * η ^ j` to
state `j` for `0 ≤ η < 1`. -/
def gm1StationaryPMF (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1) : PMF ℕ :=
  ⟨fun j ↦ ENNReal.ofReal ((1 - η) * η ^ j), (by
    have hgeom := (hasSum_geometric_of_lt_one hη0 hη1).mul_left (1 - η)
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hη1.ne')] at hgeom
    simpa using hasSum_ennreal_ofReal
      (fun j ↦ mul_nonneg (sub_nonneg.mpr hη1.le) (pow_nonneg hη0 j)) hgeom)⟩

/-- Definitional unfolding of `ProbabilityTheory.gm1StationaryPMF`. -/
theorem gm1StationaryPMF_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    gm1StationaryPMF η hη0 hη1 =
      ⟨fun j ↦ ENNReal.ofReal ((1 - η) * η ^ j), (by
        have hgeom := (hasSum_geometric_of_lt_one hη0 hη1).mul_left (1 - η)
        rw [mul_inv_cancel₀ (sub_ne_zero.mpr hη1.ne')] at hgeom
        simpa using hasSum_ennreal_ofReal
          (fun j ↦ mul_nonneg (sub_nonneg.mpr hη1.le) (pow_nonneg hη0 j)) hgeom)⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gm1StationaryPMF`. -/
@[simp, grind =]
theorem gm1StationaryPMF_apply (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1) (j : ℕ) :
    gm1StationaryPMF η hη0 hη1 j = ENNReal.ofReal ((1 - η) * η ^ j) := rfl

/-- Geometric stationary measure on `ℕ` with parameter `η`, equal to
`(gm1StationaryPMF η hη0 hη1).toMeasure` for `0 ≤ η < 1` and `0` otherwise. -/
def gm1StationaryMeasure (η : ℝ) : Measure ℕ :=
  if h : 0 ≤ η ∧ η < 1 then (gm1StationaryPMF η h.1 h.2).toMeasure else 0

/-- Definitional unfolding of `ProbabilityTheory.gm1StationaryMeasure`. -/
theorem gm1StationaryMeasure_def (η : ℝ) :
    gm1StationaryMeasure η =
      if h : 0 ≤ η ∧ η < 1 then (gm1StationaryPMF η h.1 h.2).toMeasure else 0 := rfl

/-- Evaluation of `gm1StationaryMeasure η` for `0 ≤ η < 1`. -/
theorem gm1StationaryMeasure_of_nonneg_of_lt {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    gm1StationaryMeasure η = (gm1StationaryPMF η hη0 hη1).toMeasure := by
  rw [gm1StationaryMeasure_def, dite_eq_left ⟨hη0, hη1⟩]

/-- For `0 ≤ η < 1`, `gm1StationaryMeasure η` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_gm1StationaryMeasure {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    IsProbabilityMeasure (gm1StationaryMeasure η) := by
  rw [gm1StationaryMeasure_of_nonneg_of_lt hη0 hη1]; infer_instance

/-- Extended-real singleton mass `gm1StationaryMeasure η {j}` for `0 ≤ η < 1`. -/
@[simp, grind =]
theorem gm1StationaryMeasure_apply_singleton {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (j : ℕ) :
    gm1StationaryMeasure η {j} = ENNReal.ofReal ((1 - η) * η ^ j) := by
  rw [gm1StationaryMeasure_of_nonneg_of_lt hη0 hη1,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), gm1StationaryPMF_apply]

/-- Real-valued singleton mass `(gm1StationaryMeasure η).real {j}` for `0 ≤ η < 1`. -/
@[simp, grind =]
theorem gm1StationaryMeasure_real_singleton {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (j : ℕ) :
    (gm1StationaryMeasure η).real {j} = (1 - η) * η ^ j := by
  rw [measureReal_def, gm1StationaryMeasure_apply_singleton hη0 hη1 j,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hη1.le) (pow_nonneg hη0 j))]

/-- Stationary queue-length mean `∑' j, (j : ℝ) * ((1 - η) * η ^ j) = η / (1 - η)` for
`0 ≤ η < 1`. -/
theorem tsum_nat_mul_gm1StationaryPMF {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∑' j : ℕ, (j : ℝ) * ((1 - η) * η ^ j) = η / (1 - η) := by
  have hnorm : ‖η‖ < 1 := by rw [Real.norm_of_nonneg hη0]; exact hη1
  have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (1 - η)
  have hfun : (fun j : ℕ ↦ (1 - η) * ((j : ℝ) * η ^ j)) =
      fun j : ℕ ↦ (j : ℝ) * ((1 - η) * η ^ j) := by
    ext j; ring
  have hval : (1 - η) * (η / (1 - η) ^ 2) = η / (1 - η) := by
    field_simp [sub_ne_zero.mpr hη1.ne']
  rw [hfun, hval] at hsum
  exact hsum.tsum_eq

private lemma partial_sum_gm1Stationary_zero (ν : Measure ℝ) (μ η : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 - η) * η ^ j * gm1Transition ν μ j 0 =
      (1 - η ^ N) - ∑ i ∈ Finset.range N, η ^ i * gm1ArrivalServiceProb ν μ i +
        η ^ N * ∑ i ∈ Finset.range N, gm1ArrivalServiceProb ν μ i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, gm1Transition_zero]
    simp only [Finset.sum_range_succ]
    ring

/-- Exact global balance equation for the embedded $G/M/1$ transition weights: whenever
`gm1LaplaceTransform ν (μ * (1 - η)) = η` with `0 ≤ η < 1`,
`∑' j, (1 - η) * η ^ j * gm1Transition ν μ j k = (1 - η) * η ^ k` for all `k : ℕ`. -/
theorem tsum_gm1Stationary_mul_transition {ν : Measure ℝ} {μ η : ℝ} (hμ : 0 ≤ μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hfix : gm1LaplaceTransform ν (μ * (1 - η)) = η) (k : ℕ) :
    ∑' j : ℕ, (1 - η) * η ^ j * gm1Transition ν μ j k = (1 - η) * η ^ k := by
  have hgen : HasSum (fun i : ℕ ↦ η ^ i * gm1ArrivalServiceProb ν μ i) η := by
    have h := hasSum_pow_mul_gm1ArrivalServiceProb_aux hμ hν hη0 hη1.le
    have hfix' : ∫ t, Real.exp (-μ * (1 - η) * t) ∂ν = η := by
      simpa [gm1LaplaceTransform_def, neg_mul] using hfix
    rwa [hfix'] at h
  rcases k with _ | m
  · have hnn : ∀ j : ℕ, 0 ≤ (1 - η) * η ^ j * gm1Transition ν μ j 0 := fun j ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hη1.le) (pow_nonneg hη0 j))
        (gm1Transition_nonneg hμ hν j 0)
    have hpow_lim := tendsto_pow_atTop_nhds_zero_of_lt_one hη0 hη1
    have hsum2 : Tendsto (fun N : ℕ ↦ η ^ N * ∑ i ∈ Finset.range N, gm1ArrivalServiceProb ν μ i)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun N ↦ mul_nonneg (pow_nonneg hη0 N)
        (Finset.sum_nonneg fun i _ ↦ gm1ArrivalServiceProb_nonneg hμ hν i)) (fun N ↦ ?_) hpow_lim
      have htot := hasSum_gm1ArrivalServiceProb hμ hν
      exact mul_le_of_le_one_right (pow_nonneg hη0 N) (by
        simpa [htot.tsum_eq] using htot.summable.sum_le_tsum (Finset.range N)
          (fun i _ ↦ gm1ArrivalServiceProb_nonneg hμ hν i))
    have htend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        (1 - η) * η ^ j * gm1Transition ν μ j 0) atTop (𝓝 ((1 - 0) - η + 0)) := by
      simp_rw [partial_sum_gm1Stationary_zero]
      exact ((tendsto_const_nhds.sub hpow_lim).sub hgen.tendsto_sum_nat).add hsum2
    simpa using ((hasSum_iff_tendsto_nat_of_nonneg hnn _).mpr (by simpa using htend)).tsum_eq
  · have hshift : HasSum (fun i : ℕ ↦ (1 - η) * η ^ (i + m) * gm1Transition ν μ (i + m) (m + 1))
        ((1 - η) * η ^ (m + 1)) := by
      rw [show (fun i : ℕ ↦ (1 - η) * η ^ (i + m) * gm1Transition ν μ (i + m) (m + 1)) =
        fun i : ℕ ↦ ((1 - η) * η ^ m) * (η ^ i * gm1ArrivalServiceProb ν μ i) from funext fun i ↦ by
          rw [gm1Transition_succ_of_le (Nat.le_add_left m i)]
          simp only [Nat.add_sub_cancel, pow_add]; ring]
      have h2 := hgen.mul_left ((1 - η) * η ^ m)
      rwa [show ((1 - η) * η ^ m) * η = (1 - η) * η ^ (m + 1) by ring] at h2
    have hzero_init : ∀ j < m, (1 - η) * η ^ j * gm1Transition ν μ j (m + 1) = 0 := fun j hj ↦ by
      rw [gm1Transition_of_gt (by omega), mul_zero]
    exact (hasSum_nat_add_iff' m).mp (by
      simpa [Finset.sum_eq_zero (fun j hj ↦ hzero_init j (Finset.mem_range.mp hj))]
        using hshift) |>.tsum_eq

/-- Stationarity of `gm1StationaryMeasure η` under `gm1Kernel ν μ hμ hν` whenever
`gm1LaplaceTransform ν (μ * (1 - η)) = η` and `0 ≤ η < 1`. -/
theorem invariant_gm1Kernel {ν : Measure ℝ} {μ : ℝ} (hμ : 0 ≤ μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hfix : gm1LaplaceTransform ν (μ * (1 - η)) = η) :
    (gm1Kernel ν μ hμ hν).Invariant (gm1StationaryMeasure η) := by
  rw [gm1Kernel_def, gm1StationaryMeasure_of_nonneg_of_lt hη0 hη1,
    Kernel.invariant_ofPMF_toMeasure_iff]
  intro k
  have hbal := tsum_gm1Stationary_mul_transition hμ hν hη0 hη1 hfix k
  have hnn : ∀ j : ℕ, 0 ≤ (1 - η) * η ^ j * gm1Transition ν μ j k := fun j ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hη1.le) (pow_nonneg hη0 j))
      (gm1Transition_nonneg hμ hν j k)
  have hsumm : Summable (fun j : ℕ ↦ (1 - η) * η ^ j * gm1Transition ν μ j k) := by
    refine Summable.of_nonneg_of_le hnn (fun j ↦ ?_)
      ((hasSum_geometric_of_lt_one hη0 hη1).mul_left (1 - η)).summable
    have htot := hasSum_gm1Transition ν μ j
    exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hη1.le) (pow_nonneg hη0 j)) (by
      simpa [htot.tsum_eq] using htot.summable.le_tsum k
        (fun m _ ↦ gm1Transition_nonneg hμ hν j m))
  have henn := (hasSum_ennreal_ofReal hnn (hbal ▸ hsumm.hasSum)).tsum_eq
  refine Eq.trans (tsum_congr fun j ↦ ?_) henn
  rw [gm1StationaryPMF_apply, gm1PMF_apply,
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hη1.le) (pow_nonneg hη0 j))]

/-- Counting-measure irreducibility of the embedded $G/M/1$ Markov kernel `gm1Kernel` in the
subcritical regime `0 < μ`, `ν (Iio 0) = 0`, `Integrable id ν`, `1 < μ * ∫ t, t ∂ν`. -/
theorem isIrreducible_gm1Kernel {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (hint : Integrable id ν) (hmean : 1 < μ * ∫ t, t ∂ν) :
    Kernel.IsIrreducible Measure.count (gm1Kernel ν μ hμ.le hν) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have ha0_pos : 0 < gm1ArrivalServiceProb ν μ 0 := by
    rw [gm1ArrivalServiceProb_def]
    have hi : Integrable
        (fun t : ℝ ↦ Real.exp (-μ * t) * (μ * t) ^ 0 / ((0 : ℕ).factorial : ℝ)) ν := by
      simpa using integrable_exp_neg_mul hν hμ.le
    refine (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all ν fun t ↦ by positivity) hi).mpr ?_
    have hsupp : Function.support
        (fun t : ℝ ↦ Real.exp (-μ * t) * (μ * t) ^ 0 / ((0 : ℕ).factorial : ℝ)) = univ := by
      ext t; simp
    rw [hsupp]; simp
  have ha2_pos : 0 < gm1ArrivalServiceProb ν μ 2 := by
    have hν_pos := measure_Ioi_zero_ne_zero_of_mul_integral_gt hμ hint hmean
    have hi2 : Integrable
        (fun t : ℝ ↦ Real.exp (-μ * t) * (μ * t) ^ 2 / ((2 : ℕ).factorial : ℝ)) ν := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
      filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      have hpow : (μ * t) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤ Real.exp (μ * t) := by
        simpa using Real.pow_div_factorial_le_exp (μ * t) (by positivity) 2
      calc Real.exp (-μ * t) * (μ * t) ^ 2 / ((2 : ℕ).factorial : ℝ)
          = Real.exp (-μ * t) * ((μ * t) ^ 2 / ((2 : ℕ).factorial : ℝ)) := by ring
        _ ≤ Real.exp (-μ * t) * Real.exp (μ * t) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    refine (integral_pos_iff_support_of_nonneg_ae ?_ hi2).mpr ?_
    · filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with t ht; positivity
    · exact pos_iff_ne_zero.mpr fun h0 ↦ hν_pos (measure_mono_null (fun t (ht : 0 < t) ↦
        Function.mem_support.mpr (by positivity)) h0)
  have h_up : ∀ m : ℕ, (gm1Kernel ν μ hμ.le hν).Reaches m (m + 1) := fun m ↦
    Kernel.reaches_of_pos (by
      rw [gm1Kernel_apply_singleton, gm1Transition_succ_of_le le_rfl, Nat.sub_self,
        ENNReal.ofReal_pos]
      exact ha0_pos)
  have h_down : ∀ m : ℕ, (gm1Kernel ν μ hμ.le hν).Reaches (m + 1) m := fun m ↦ by
    refine Kernel.reaches_of_pos ?_
    rw [gm1Kernel_apply_singleton, ENNReal.ofReal_pos]
    rcases m with _ | m
    · rw [gm1Transition_zero]
      have htot := hasSum_gm1ArrivalServiceProb hμ.le hν
      have hle : ∑ i ∈ Finset.range 3, gm1ArrivalServiceProb ν μ i ≤ 1 := by
        simpa [htot.tsum_eq] using htot.summable.sum_le_tsum (Finset.range 3)
          (fun i _ ↦ gm1ArrivalServiceProb_nonneg hμ.le hν i)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hle ⊢; linarith
    · rw [gm1Transition_succ_of_le (Nat.le_succ_of_le (Nat.le_succ m)),
        show m + 1 + 1 - m = 2 by omega]
      exact ha2_pos
  have h_add : ∀ (j d : ℕ), (gm1Kernel ν μ hμ.le hν).Reaches j (j + d) := fun j d ↦ by
    induction d with | zero => simp | succ d ih => exact ih.trans (h_up (j + d))
  have h_sub : ∀ (k d : ℕ), (gm1Kernel ν μ hμ.le hν).Reaches (k + d) k := fun k d ↦ by
    induction d with | zero => simp | succ d ih => exact (h_down (k + d)).trans ih
  intro j k
  rcases le_total j k with hjk | hkj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; exact h_add j d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj; exact h_sub k d

/-- Uniqueness of the stationary probability measure of `gm1Kernel ν μ hμ hν` in the subcritical
regime: every invariant probability measure coincides with
`gm1StationaryMeasure (gm1DecayRate ν μ)`. -/
theorem eq_gm1StationaryMeasure_of_invariant {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ : (gm1Kernel ν μ hμ.le hν).Invariant π) :
    π = gm1StationaryMeasure (gm1DecayRate ν μ) := by
  have _ := isIrreducible_gm1Kernel hμ hν hint hmean
  have hmem := gm1DecayRate_mem_Ioo hμ hν hint hmean
  have _ := isProbabilityMeasure_gm1StationaryMeasure hmem.1.le hmem.2
  exact hπ.eq_of_isProbabilityMeasure
    (invariant_gm1Kernel hμ.le hν hmem.1.le hmem.2 (gm1DecayRate_spec hμ hν hint hmean))

end GM1Stationary

/-! ### 4. Deterministic $D/M/1$ Queue, Waiting-Time Law, and Sojourn Convexity -/

section DM1Queue

private lemma neg_exp_neg_one_lt_mul_exp {w : ℝ} (hw : w < -1) :
    -Real.exp (-1) < w * Real.exp w := by
  have h1 : (-1 - w) + 1 < Real.exp (-1 - w) := Real.add_one_lt_exp (by linarith)
  have h2 : -w * Real.exp w < Real.exp (-1 - w) * Real.exp w :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos w)
  rw [← Real.exp_add, show -1 - w + w = (-1 : ℝ) by ring] at h2
  linarith

/-- Geometric decay rate `η = -(lam / mu) * Real.lambertW (-(mu / lam) * Real.exp (-(mu / lam)))`
of a deterministic-arrival $D/M/1$ queue with arrival rate `lam` and service rate `mu`. -/
def dm1DecayRate (lam mu : ℝ) : ℝ :=
  -(lam / mu) * Real.lambertW (-(mu / lam) * Real.exp (-(mu / lam)))

/-- Definitional unfolding of `ProbabilityTheory.dm1DecayRate`. -/
theorem dm1DecayRate_def (lam mu : ℝ) :
    dm1DecayRate lam mu =
      -(lam / mu) * Real.lambertW (-(mu / lam) * Real.exp (-(mu / lam))) := rfl

/-- Evaluation of `dm1DecayRate` at `lam = 0`. -/
@[simp, grind =]
theorem dm1DecayRate_zero_left (mu : ℝ) : dm1DecayRate 0 mu = 0 := by simp [dm1DecayRate_def]

/-- Evaluation of `dm1DecayRate` at `mu = 0`. -/
@[simp, grind =]
theorem dm1DecayRate_zero_right (lam : ℝ) : dm1DecayRate lam 0 = 0 := by simp [dm1DecayRate_def]

/-- At the critical boundary `lam = mu > 0`, `dm1DecayRate lam lam = 1`. -/
@[simp, grind =]
theorem dm1DecayRate_self {lam : ℝ} (hlam : 0 < lam) : dm1DecayRate lam lam = 1 := by
  rw [dm1DecayRate_def, div_self hlam.ne']; simp

private lemma dm1Arg_bounds {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    -Real.exp (-1) < -(mu / lam) * Real.exp (-(mu / lam)) ∧
      -(mu / lam) * Real.exp (-(mu / lam)) < 0 := by
  have hw : -(mu / lam) < -1 := by rw [neg_lt_neg_iff, one_lt_div hlam]; exact hmu
  exact ⟨neg_exp_neg_one_lt_mul_exp hw, mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)⟩

/-- Strict positivity of `dm1DecayRate lam mu` in the subcritical regime `0 < lam < mu`. -/
theorem dm1DecayRate_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    0 < dm1DecayRate lam mu := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  obtain ⟨hc1, hc2⟩ := dm1Arg_bounds hlam hmu
  have hW_neg : Real.lambertW (-(mu / lam) * Real.exp (-(mu / lam))) < 0 := by
    by_contra hnn; push Not at hnn
    linarith [(Real.lambertW_nonneg_iff hc1.le).mp hnn]
  rw [dm1DecayRate_def]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos hlam hmu_pos)) hW_neg

/-- Upper bound `dm1DecayRate lam mu < lam / mu` in the subcritical regime `0 < lam < mu`. -/
theorem dm1DecayRate_lt_div {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    dm1DecayRate lam mu < lam / mu := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  obtain ⟨hc1, _⟩ := dm1Arg_bounds hlam hmu
  rw [dm1DecayRate_def]
  calc -(lam / mu) * Real.lambertW (-(mu / lam) * Real.exp (-(mu / lam)))
      < -(lam / mu) * (-1) := mul_lt_mul_of_neg_left (Real.lambertW_neg_one_lt hc1)
        (neg_lt_zero.mpr (div_pos hlam hmu_pos))
    _ = lam / mu := by ring

/-- Strict upper bound `dm1DecayRate lam mu < 1` in the subcritical regime `0 < lam < mu`. -/
theorem dm1DecayRate_lt_one {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    dm1DecayRate lam mu < 1 :=
  (dm1DecayRate_lt_div hlam hmu).trans ((div_lt_one (hlam.trans hmu)).mpr hmu)

/-- Exponential fixed-point equation
`dm1DecayRate lam mu = Real.exp (-(mu / lam) * (1 - dm1DecayRate lam mu))` for `0 < lam < mu`. -/
theorem dm1DecayRate_eq_exp {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    dm1DecayRate lam mu = Real.exp (-(mu / lam) * (1 - dm1DecayRate lam mu)) := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  obtain ⟨hc1, _⟩ := dm1Arg_bounds hlam hmu
  set η : ℝ := dm1DecayRate lam mu
  have hw_eq : Real.lambertW (-(mu / lam) * Real.exp (-(mu / lam))) = -(mu / lam) * η := by
    dsimp only [η, dm1DecayRate]; field_simp [hlam.ne', hmu_pos.ne']
  have hmul := Real.lambertW_mul_exp hc1.le
  rw [hw_eq] at hmul
  have h1 : η * Real.exp (-(mu / lam) * η) = Real.exp (-(mu / lam)) :=
    mul_left_cancel₀ (neg_ne_zero.mpr (div_pos hmu_pos hlam).ne') (by linear_combination hmul)
  calc η = η * Real.exp (-(mu / lam) * η) * Real.exp ((mu / lam) * η) := by
        rw [mul_assoc, ← Real.exp_add, show -(mu / lam) * η + (mu / lam) * η = 0 by ring,
          Real.exp_zero, mul_one]
    _ = Real.exp (-(mu / lam)) * Real.exp ((mu / lam) * η) := by rw [h1]
    _ = Real.exp (-(mu / lam) * (1 - η)) := by rw [← Real.exp_add]; ring_nf

/-- Equivalence between `dm1DecayRate lam mu` and `gm1DecayRate (Measure.dirac (1 / lam)) mu` for
`0 < lam < mu`. -/
theorem dm1DecayRate_eq_gm1DecayRate {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    dm1DecayRate lam mu = gm1DecayRate (Measure.dirac (1 / lam)) mu := by
  have hν : (Measure.dirac (1 / lam)) (Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (not_lt.mpr (one_div_pos.mpr hlam).le)]
  have hmean : 1 < mu * ∫ t, t ∂(Measure.dirac (1 / lam)) := by
    rw [integral_dirac]
    simpa using (show 1 < mu * (1 / lam) by rw [mul_one_div]; exact (one_lt_div hlam).mpr hmu)
  have hfix : gm1LaplaceTransform (Measure.dirac (1 / lam)) (mu * (1 - dm1DecayRate lam mu)) =
      dm1DecayRate lam mu := by
    rw [gm1LaplaceTransform_dirac]
    convert (dm1DecayRate_eq_exp hlam hmu).symm using 2
    ring
  exact eq_gm1DecayRate (hlam.trans hmu) hν (integrable_dirac (by simp)) hmean
    ⟨(dm1DecayRate_pos hlam hmu).le, dm1DecayRate_lt_one hlam hmu⟩ hfix

/-- Stationary waiting-time distribution of the deterministic-arrival $D/M/1$ queue with arrival
rate `lam` and service rate `mu`, equal to `mm1WaitingMeasure (dm1DecayRate lam mu * mu) mu`. -/
def dm1WaitingMeasure (lam mu : ℝ) : Measure ℝ :=
  mm1WaitingMeasure (dm1DecayRate lam mu * mu) mu

/-- Definitional unfolding of `ProbabilityTheory.dm1WaitingMeasure`. -/
theorem dm1WaitingMeasure_def (lam mu : ℝ) :
    dm1WaitingMeasure lam mu = mm1WaitingMeasure (dm1DecayRate lam mu * mu) mu := rfl

private lemma dm1_effRate_bounds {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    0 ≤ dm1DecayRate lam mu * mu ∧ dm1DecayRate lam mu * mu < mu :=
  ⟨mul_nonneg (dm1DecayRate_pos hlam hmu).le (hlam.trans hmu).le,
    (mul_lt_iff_lt_one_left (hlam.trans hmu)).mpr (dm1DecayRate_lt_one hlam hmu)⟩

/-- In the subcritical regime `0 < lam < mu`, `dm1WaitingMeasure lam mu` is a Borel probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_dm1WaitingMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    IsProbabilityMeasure (dm1WaitingMeasure lam mu) := by
  obtain ⟨h1, h2⟩ := dm1_effRate_bounds hlam hmu
  rw [dm1WaitingMeasure_def]; exact isProbabilityMeasure_mm1WaitingMeasure h1 h2

/-- `dm1WaitingMeasure lam mu` assigns zero mass to `(-∞, 0)`. -/
@[simp, grind =]
theorem dm1WaitingMeasure_Iio_zero (lam mu : ℝ) :
    dm1WaitingMeasure lam mu (Iio 0) = 0 := by
  rw [dm1WaitingMeasure_def, mm1WaitingMeasure_Iio_zero]

/-- Real-valued atom mass `(dm1WaitingMeasure lam mu).real {0} = 1 - dm1DecayRate lam mu` in the
subcritical regime `0 < lam < mu`. -/
@[simp, grind =]
theorem dm1WaitingMeasure_real_singleton_zero {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    (dm1WaitingMeasure lam mu).real {0} = 1 - dm1DecayRate lam mu := by
  obtain ⟨h1, h2⟩ := dm1_effRate_bounds hlam hmu
  rw [dm1WaitingMeasure_def, mm1WaitingMeasure_real_singleton_zero h1 h2]
  field_simp [(hlam.trans hmu).ne']

/-- Closed-form cumulative distribution function of `dm1WaitingMeasure lam mu` for
`0 < lam < mu`. -/
theorem cdf_dm1WaitingMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) (t : ℝ) :
    cdf (dm1WaitingMeasure lam mu) t =
      if 0 ≤ t then
        1 - dm1DecayRate lam mu * Real.exp (-(mu * (1 - dm1DecayRate lam mu)) * t)
      else 0 := by
  obtain ⟨h1, h2⟩ := dm1_effRate_bounds hlam hmu
  rw [dm1WaitingMeasure_def, cdf_mm1WaitingMeasure h1 h2 t]
  split_ifs with ht
  · rw [mul_div_cancel_right₀ _ (hlam.trans hmu).ne']; ring_nf
  · rfl

private lemma erlang_intervalIntegral_eq (mu t : ℝ) (j : ℕ) :
    ∫ x in (0 : ℝ)..t, mu ^ (j + 1) * x ^ j / (j.factorial : ℝ) * Real.exp (-mu * x) =
      1 - Real.exp (-mu * t) * ∑ m ∈ Finset.range (j + 1), (mu * t) ^ m / (m.factorial : ℝ) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦
    1 - Real.exp (-mu * x) * ∑ m ∈ Finset.range (n + 1), (mu * x) ^ m / (m.factorial : ℝ)
  have hderiv : ∀ n : ℕ, ∀ x : ℝ, HasDerivAt (F n)
      (mu ^ (n + 1) * x ^ n / (n.factorial : ℝ) * Real.exp (-mu * x)) x := by
    intro n
    induction n with
    | zero =>
      intro x
      have hlin : HasDerivAt (fun y : ℝ ↦ -mu * y) (-mu) x := by
        simpa using (hasDerivAt_id x).const_mul (-mu)
      convert (hasDerivAt_const x (1 : ℝ)).sub hlin.exp using 1
      · ext y; simp [F]
      · simp; ring
    | succ n ih =>
      intro x
      have hlin : HasDerivAt (fun y : ℝ ↦ -mu * y) (-mu) x := by
        simpa using (hasDerivAt_id x).const_mul (-mu)
      have hlin2 : HasDerivAt (fun y : ℝ ↦ mu * y) mu x := by
        simpa using (hasDerivAt_id x).const_mul mu
      have hp : HasDerivAt (fun y : ℝ ↦ (mu * y) ^ (n + 1) / ((n + 1).factorial : ℝ))
          (((n + 1 : ℕ) : ℝ) * (mu * x) ^ n * mu / ((n + 1).factorial : ℝ)) x :=
        (hlin2.pow (n + 1)).div_const _
      have hterm := hlin.exp.mul hp
      rw [show F (n + 1) = fun y : ℝ ↦
        F n y - Real.exp (-mu * y) * ((mu * y) ^ (n + 1) / ((n + 1).factorial : ℝ)) from
          funext fun y ↦ by dsimp only [F]; rw [Finset.sum_range_succ _ (n + 1)]; ring]
      convert (ih x).sub hterm using 1
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv j x)
    ((by fun_prop : Continuous fun x : ℝ ↦
      mu ^ (j + 1) * x ^ j / (j.factorial : ℝ) * Real.exp (-mu * x)).intervalIntegrable 0 t)]
  have hF0 : F j 0 = 0 := by dsimp only [F]; rw [Finset.sum_range_succ']; simp
  rw [hF0, sub_zero]

private lemma partial_sum_erlang (mu t η : ℝ) (N : ℕ) :
    (1 - η) + ∑ j ∈ Finset.range N, (1 - η) * η ^ (j + 1) *
      (1 - Real.exp (-mu * t) * ∑ m ∈ Finset.range (j + 1), (mu * t) ^ m / (m.factorial : ℝ)) =
      1 - η * Real.exp (-mu * t) *
        ∑ m ∈ Finset.range N, (η * mu * t) ^ m / (m.factorial : ℝ) -
      η ^ (N + 1) *
        (1 - Real.exp (-mu * t) * ∑ m ∈ Finset.range N, (mu * t) ^ m / (m.factorial : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ _ N, ← add_assoc, ih, Finset.sum_range_succ _ N,
      Finset.sum_range_succ _ N, show (η * mu * t) ^ N = η ^ N * (mu * t) ^ N by ring]
    ring

/-- Erlang mixture series expansion of the $D/M/1$ stationary waiting-time cumulative distribution
function on `t ≥ 0`. -/
theorem hasSum_erlang_dm1WaitingMeasure {lam mu t : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (ht : 0 ≤ t) :
    (1 - dm1DecayRate lam mu) + ∑' j : ℕ, (1 - dm1DecayRate lam mu) *
      dm1DecayRate lam mu ^ (j + 1) *
      ∫ x in (0 : ℝ)..t, mu ^ (j + 1) * x ^ j / (j.factorial : ℝ) * Real.exp (-mu * x) =
      1 - dm1DecayRate lam mu * Real.exp (-(mu * (1 - dm1DecayRate lam mu)) * t) := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  set η : ℝ := dm1DecayRate lam mu
  have hη0 : 0 ≤ η := (dm1DecayRate_pos hlam hmu).le
  have hη1 : η < 1 := dm1DecayRate_lt_one hlam hmu
  let f : ℕ → ℝ := fun j ↦ (1 - η) * η ^ (j + 1) *
    ∫ x in (0 : ℝ)..t, mu ^ (j + 1) * x ^ j / (j.factorial : ℝ) * Real.exp (-mu * x)
  have hf_eq : ∀ j : ℕ, f j = (1 - η) * η ^ (j + 1) *
      (1 - Real.exp (-mu * t) *
        ∑ m ∈ Finset.range (j + 1), (mu * t) ^ m / (m.factorial : ℝ)) := fun j ↦ by
    dsimp only [f]; rw [erlang_intervalIntegral_eq]
  have h_le1 : ∀ N : ℕ, 0 ≤ 1 - Real.exp (-mu * t) *
      ∑ m ∈ Finset.range N, (mu * t) ^ m / (m.factorial : ℝ) ∧
      1 - Real.exp (-mu * t) *
        ∑ m ∈ Finset.range N, (mu * t) ^ m / (m.factorial : ℝ) ≤ 1 := fun N ↦ by
    have hsum := hasSum_exp_series (mu * t)
    have hnn : ∀ m : ℕ, 0 ≤ (mu * t) ^ m / (m.factorial : ℝ) := fun m ↦ by positivity
    have hsum_le : ∑ m ∈ Finset.range N, (mu * t) ^ m / (m.factorial : ℝ) ≤ Real.exp (mu * t) := by
      simpa [hsum.tsum_eq] using hsum.summable.sum_le_tsum (Finset.range N) (fun m _ ↦ hnn m)
    have hprod_le : Real.exp (-mu * t) *
        ∑ m ∈ Finset.range N, (mu * t) ^ m / (m.factorial : ℝ) ≤ 1 := by
      calc Real.exp (-mu * t) * ∑ m ∈ Finset.range N, (mu * t) ^ m / (m.factorial : ℝ)
          ≤ Real.exp (-mu * t) * Real.exp (mu * t) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    exact ⟨sub_nonneg.mpr hprod_le, sub_le_self 1
      (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun m _ ↦ hnn m))⟩
  have hf_nn : ∀ j : ℕ, 0 ≤ f j := fun j ↦ by
    rw [hf_eq]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hη1.le) (pow_nonneg hη0 (j + 1))) (h_le1 (j + 1)).1
  have hpow_lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hη0 hη1).comp (tendsto_add_atTop_nat 1)
  have hrem_lim : Tendsto (fun N : ℕ ↦ η ^ (N + 1) *
      (1 - Real.exp (-mu * t) * ∑ m ∈ Finset.range N, (mu * t) ^ m / (m.factorial : ℝ)))
      atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ mul_nonneg (pow_nonneg hη0 (N + 1)) (h_le1 N).1)
      (fun N ↦ mul_le_of_le_one_right (pow_nonneg hη0 (N + 1)) (h_le1 N).2) hpow_lim
  have hpart_lim : Tendsto (fun N : ℕ ↦ (1 - η) + ∑ j ∈ Finset.range N, f j) atTop
      (𝓝 (1 - η * Real.exp (-mu * t) * Real.exp (η * mu * t) - 0)) := by
    simp_rw [hf_eq, partial_sum_erlang]
    exact (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (hasSum_exp_series (η * mu * t)).tendsto_sum_nat)).sub hrem_lim
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, f j) atTop
      (𝓝 (η * (1 - Real.exp (-(mu * (1 - η)) * t)))) := by
    rw [show (fun N : ℕ ↦ ∑ j ∈ Finset.range N, f j) =
      fun N : ℕ ↦ ((1 - η) + ∑ j ∈ Finset.range N, f j) - (1 - η) from funext fun N ↦ by ring]
    have hexp : Real.exp (-mu * t) * Real.exp (η * mu * t) =
        Real.exp (-(mu * (1 - η)) * t) := by rw [← Real.exp_add]; ring_nf
    have hlim_eq : 1 - η * Real.exp (-mu * t) * Real.exp (η * mu * t) - 0 - (1 - η) =
        η * (1 - Real.exp (-(mu * (1 - η)) * t)) := by
      calc 1 - η * Real.exp (-mu * t) * Real.exp (η * mu * t) - 0 - (1 - η)
          = 1 - η * (Real.exp (-mu * t) * Real.exp (η * mu * t)) - (1 - η) := by ring
        _ = 1 - η * Real.exp (-(mu * (1 - η)) * t) - (1 - η) := by rw [hexp]
        _ = η * (1 - Real.exp (-(mu * (1 - η)) * t)) := by ring
    rw [← hlim_eq]
    exact hpart_lim.sub tendsto_const_nhds
  change (1 - η) + ∑' j : ℕ, f j = 1 - η * Real.exp (-(mu * (1 - η)) * t)
  rw [((hasSum_iff_tendsto_nat_of_nonneg hf_nn _).mpr hsum_lim).tsum_eq]
  ring

/-- Expected stationary waiting time `∫ x, x ∂dm1WaitingMeasure lam mu` in a subcritical
$D/M/1$ queue (`0 < lam < mu`). -/
theorem integral_id_dm1WaitingMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    ∫ x, x ∂dm1WaitingMeasure lam mu =
      dm1DecayRate lam mu / (mu * (1 - dm1DecayRate lam mu)) := by
  obtain ⟨h1, h2⟩ := dm1_effRate_bounds hlam hmu
  rw [dm1WaitingMeasure_def, integral_id_mm1WaitingMeasure h1 h2]
  field_simp [(hlam.trans hmu).ne', sub_ne_zero.mpr (dm1DecayRate_lt_one hlam hmu).ne']

/-- Stationary waiting-time variance `variance id (dm1WaitingMeasure lam mu)` in a subcritical
$D/M/1$ queue (`0 < lam < mu`). -/
theorem variance_id_dm1WaitingMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    variance id (dm1WaitingMeasure lam mu) =
      dm1DecayRate lam mu * (2 - dm1DecayRate lam mu) /
        (mu ^ 2 * (1 - dm1DecayRate lam mu) ^ 2) := by
  obtain ⟨h1, h2⟩ := dm1_effRate_bounds hlam hmu
  rw [dm1WaitingMeasure_def, variance_id_mm1WaitingMeasure h1 h2]
  field_simp [(hlam.trans hmu).ne', sub_ne_zero.mpr (dm1DecayRate_lt_one hlam hmu).ne']

/-- Expected total sojourn (system) time `1 / (mu * (1 - dm1DecayRate lam mu))` in a
deterministic-arrival $D/M/1$ queue with arrival rate `lam` and service rate `mu`. -/
def dm1MeanSystemDelay (lam mu : ℝ) : ℝ :=
  1 / (mu * (1 - dm1DecayRate lam mu))

/-- Definitional unfolding of `ProbabilityTheory.dm1MeanSystemDelay`. -/
theorem dm1MeanSystemDelay_def (lam mu : ℝ) :
    dm1MeanSystemDelay lam mu = 1 / (mu * (1 - dm1DecayRate lam mu)) := rfl

/-- Evaluation of `dm1MeanSystemDelay` at `mu = 0`. -/
@[simp, grind =]
theorem dm1MeanSystemDelay_zero_right (lam : ℝ) : dm1MeanSystemDelay lam 0 = 0 := by
  simp [dm1MeanSystemDelay_def]

/-- Decomposition of expected system delay into mean service time `1 / mu` plus expected waiting
time `dm1DecayRate lam mu / (mu * (1 - dm1DecayRate lam mu))`. -/
theorem dm1MeanSystemDelay_eq_one_div_add {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    dm1MeanSystemDelay lam mu =
      1 / mu + dm1DecayRate lam mu / (mu * (1 - dm1DecayRate lam mu)) := by
  rw [dm1MeanSystemDelay_def]
  field_simp [(hlam.trans hmu).ne', sub_ne_zero.mpr (dm1DecayRate_lt_one hlam hmu).ne']
  ring

/-- Logarithmic formula `dm1MeanSystemDelay lam mu = 1 / (-lam * Real.log (dm1DecayRate lam mu))`
for `0 < lam < mu`. -/
theorem dm1MeanSystemDelay_eq_neg_div_log {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    dm1MeanSystemDelay lam mu = 1 / (-lam * Real.log (dm1DecayRate lam mu)) := by
  have hlog : Real.log (dm1DecayRate lam mu) = -(mu / lam) * (1 - dm1DecayRate lam mu) := by
    conv_lhs => rw [dm1DecayRate_eq_exp hlam hmu]
    exact Real.log_exp _
  rw [dm1MeanSystemDelay_def, hlog]
  congr 1
  field_simp [hlam.ne']

private lemma hasDerivAt_dm1DecayRate {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    HasDerivAt (dm1DecayRate lam)
      (-(dm1DecayRate lam mu * (1 - dm1DecayRate lam mu) /
        (lam - mu * dm1DecayRate lam mu))) mu := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  obtain ⟨hc1, _⟩ := dm1Arg_bounds hlam hmu
  let g : ℝ → ℝ := fun m ↦ -(1 / lam) * m * Real.exp (-(1 / lam) * m)
  have hg_eq : g = fun m ↦ -(m / lam) * Real.exp (-(m / lam)) := by
    ext m; dsimp only [g]; rw [show -(1 / lam) * m = -(m / lam) by ring]
  have h1 : HasDerivAt (fun m : ℝ ↦ -(1 / lam) * m) (-(1 / lam)) mu := by
    simpa using (hasDerivAt_id mu).const_mul (-(1 / lam))
  have hg : HasDerivAt g ((-(1 / lam)) * Real.exp (-(1 / lam) * mu) +
      (-(1 / lam) * mu) * (Real.exp (-(1 / lam) * mu) * (-(1 / lam)))) mu := h1.mul h1.exp
  have hWg := (Real.hasDerivAt_lambertW (by rw [hg_eq]; exact hc1)).comp mu hg
  have hdiv := ((hasDerivAt_id mu).fun_inv hmu_pos.ne').const_mul (-lam)
  have hprod : (fun y : ℝ ↦ -lam * (id y)⁻¹) * (Real.lambertW ∘ g) = dm1DecayRate lam := by
    ext m; simp only [Pi.mul_apply, Function.comp_apply, id_eq, dm1DecayRate_def, hg_eq]; ring
  have hw_eq : Real.lambertW (g mu) = -(mu / lam) * dm1DecayRate lam mu := by
    rw [hg_eq, dm1DecayRate_def]; field_simp [hlam.ne', hmu_pos.ne']
  have hmul : (-(mu / lam) * dm1DecayRate lam mu) * Real.exp (-(mu / lam) * dm1DecayRate lam mu) =
      -(mu / lam) * Real.exp (-(mu / lam)) := by
    have hmul0 := Real.lambertW_mul_exp (x := g mu) (by rw [hg_eq]; exact hc1.le)
    rwa [hw_eq, hg_eq] at hmul0
  have hη_pos : 0 < dm1DecayRate lam mu := dm1DecayRate_pos hlam hmu
  have hexp_w : Real.exp (-(mu / lam) * dm1DecayRate lam mu) =
      Real.exp (-(mu / lam)) / dm1DecayRate lam mu :=
    eq_div_of_mul_eq hη_pos.ne' (by
      rw [mul_comm]
      exact mul_left_cancel₀ (neg_ne_zero.mpr (div_pos hmu_pos hlam).ne')
        (by linear_combination hmul))
  set D : ℝ := lam - mu * dm1DecayRate lam mu
  have hD_pos : 0 < D := by
    dsimp only [D]; linarith [(lt_div_iff₀' hmu_pos).mp (dm1DecayRate_lt_div hlam hmu)]
  have h1_w : 1 + -(mu / lam) * dm1DecayRate lam mu = D / lam := by
    dsimp only [D]; field_simp [hlam.ne']; ring
  convert hprod ▸ hdiv.mul hWg using 1
  dsimp only [Function.comp_apply, id_eq]
  rw [show -(1 / lam) * mu = -(mu / lam) by ring, hw_eq, Real.exp_neg, hexp_w, h1_w]
  field_simp [hlam.ne', hmu_pos.ne', hD_pos.ne', hη_pos.ne', Real.exp_ne_zero]
  dsimp only [D]; ring

/-- Derivative of `mu ↦ dm1MeanSystemDelay lam mu` on `(lam, ∞)` for `0 < lam`:
`-lam / (mu ^ 2 * (1 - dm1DecayRate lam mu) * (lam - mu * dm1DecayRate lam mu))`. -/
theorem hasDerivAt_dm1MeanSystemDelay {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    HasDerivAt (dm1MeanSystemDelay lam)
      (-lam / (mu ^ 2 * (1 - dm1DecayRate lam mu) * (lam - mu * dm1DecayRate lam mu))) mu := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hsub1 : 1 - dm1DecayRate lam mu ≠ 0 := sub_ne_zero.mpr (dm1DecayRate_lt_one hlam hmu).ne'
  have hsub_pos : 0 < lam - mu * dm1DecayRate lam mu := by
    linarith [(lt_div_iff₀' hmu_pos).mp (dm1DecayRate_lt_div hlam hmu)]
  have hsub2 : lam - mu * dm1DecayRate lam mu ≠ 0 := hsub_pos.ne'
  have hsub2' : -(dm1DecayRate lam mu * mu) + lam ≠ 0 := by intro h; linarith
  have hprod_der : HasDerivAt (fun m : ℝ ↦ m * (1 - dm1DecayRate lam m))
      (1 * (1 - dm1DecayRate lam mu) + mu * (0 - -(dm1DecayRate lam mu *
        (1 - dm1DecayRate lam mu) / (lam - mu * dm1DecayRate lam mu)))) mu :=
    (hasDerivAt_id mu).mul ((hasDerivAt_const mu (1 : ℝ)).sub (hasDerivAt_dm1DecayRate hlam hmu))
  rw [show dm1MeanSystemDelay lam = fun m : ℝ ↦ (m * (1 - dm1DecayRate lam m))⁻¹ from
    funext fun m ↦ by rw [dm1MeanSystemDelay_def, one_div]]
  convert hprod_der.inv (mul_ne_zero hmu_pos.ne' hsub1) using 1
  field_simp [hmu_pos.ne', hsub1, hsub2, hsub2']; ring

/-- Strict negativity of the derivative of `dm1MeanSystemDelay lam` on `(lam, ∞)` for `0 < lam`. -/
theorem deriv_dm1MeanSystemDelay_neg {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    deriv (dm1MeanSystemDelay lam) mu < 0 := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hsub1 : 0 < 1 - dm1DecayRate lam mu := sub_pos.mpr (dm1DecayRate_lt_one hlam hmu)
  have hsub2 : 0 < lam - mu * dm1DecayRate lam mu := by
    linarith [(lt_div_iff₀' hmu_pos).mp (dm1DecayRate_lt_div hlam hmu)]
  rw [(hasDerivAt_dm1MeanSystemDelay hlam hmu).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) (by positivity)

/-- Strict anti-monotonicity of `mu ↦ dm1MeanSystemDelay lam mu` on `(lam, ∞)` for `0 < lam`. -/
theorem strictAntiOn_dm1MeanSystemDelay {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (dm1MeanSystemDelay lam) (Set.Ioi lam) :=
  strictAntiOn_of_deriv_neg (convex_Ioi lam)
    (fun _ hmu ↦ (hasDerivAt_dm1MeanSystemDelay hlam hmu).continuousAt.continuousWithinAt)
    (fun mu hmu ↦ deriv_dm1MeanSystemDelay_neg hlam (by rwa [interior_Ioi] at hmu))

private lemma strictAntiOn_dm1DecayRate {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (dm1DecayRate lam) (Set.Ioi lam) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi lam)
    (fun _ hmu ↦ (hasDerivAt_dm1DecayRate hlam hmu).continuousAt.continuousWithinAt)
    (fun mu hmu ↦ ?_)
  rw [interior_Ioi] at hmu
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hη_pos : 0 < dm1DecayRate lam mu := dm1DecayRate_pos hlam hmu
  have hsub1 : 0 < 1 - dm1DecayRate lam mu := sub_pos.mpr (dm1DecayRate_lt_one hlam hmu)
  have hsub2 : 0 < lam - mu * dm1DecayRate lam mu := by
    linarith [(lt_div_iff₀' hmu_pos).mp (dm1DecayRate_lt_div hlam hmu)]
  rw [(hasDerivAt_dm1DecayRate hlam hmu).deriv, neg_lt_zero]; positivity

private lemma strictAntiOn_mul_dm1DecayRate {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (fun mu ↦ mu * dm1DecayRate lam mu) (Set.Ioi lam) := by
  intro mu₁ hmu₁ mu₂ hmu₂ hlt
  change mu₂ * dm1DecayRate lam mu₂ < mu₁ * dm1DecayRate lam mu₁
  have h_eq : ∀ mu > 0, mu * dm1DecayRate lam mu =
      -lam * Real.lambertW (-(mu / lam) * Real.exp (-(mu / lam))) := fun mu hm ↦ by
    rw [dm1DecayRate_def]; field_simp [hlam.ne', hm.ne']
  rw [h_eq mu₁ (hlam.trans hmu₁), h_eq mu₂ (hlam.trans hmu₂)]
  have hu1 : 1 < mu₁ / lam := (one_lt_div hlam).mpr hmu₁
  have hdiff : 0 < mu₂ / lam - mu₁ / lam := sub_pos.mpr (div_lt_div_of_pos_right hlt hlam)
  have hexp_ratio : (mu₂ / lam) / (mu₁ / lam) < Real.exp (mu₂ / lam) / Real.exp (mu₁ / lam) := by
    rw [← Real.exp_sub]
    have hmu₁_pos : 0 < mu₁ := hlam.trans hmu₁
    have hu1_pos : 0 < mu₁ / lam := zero_lt_one.trans hu1
    have h1 : (mu₂ / lam - mu₁ / lam) / (mu₁ / lam) < mu₂ / lam - mu₁ / lam :=
      div_lt_self hdiff hu1
    have h2 : (mu₂ / lam) / (mu₁ / lam) = 1 + (mu₂ / lam - mu₁ / lam) / (mu₁ / lam) := by
      field_simp [hmu₁_pos.ne', hu1_pos.ne', hlam.ne']; ring
    linarith [Real.add_one_lt_exp hdiff.ne']
  have hmul_lt : (mu₂ / lam) * Real.exp (-(mu₂ / lam)) <
      (mu₁ / lam) * Real.exp (-(mu₁ / lam)) := by
    rw [Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_lt_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
    linarith [(div_lt_div_iff₀ (zero_lt_one.trans hu1) (Real.exp_pos _)).mp hexp_ratio]
  exact mul_lt_mul_of_neg_left (Real.lambertW_strictMonoOn
    (dm1Arg_bounds hlam hmu₁).1.le (dm1Arg_bounds hlam hmu₂).1.le (by linarith))
    (neg_lt_zero.mpr hlam)

/-- Second derivative of `mu ↦ dm1DecayRate lam mu` on `(lam, ∞)` for `0 < lam`. -/
theorem hasDerivAt_deriv_dm1DecayRate {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    HasDerivAt (deriv (dm1DecayRate lam))
      (dm1DecayRate lam mu * (1 - dm1DecayRate lam mu) *
        (dm1DecayRate lam mu * (mu - lam) +
          (1 - 2 * dm1DecayRate lam mu) * (lam - mu * dm1DecayRate lam mu)) /
        (lam - mu * dm1DecayRate lam mu) ^ 3) mu := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  set η : ℝ := dm1DecayRate lam mu
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = lam - mu * η := ⟨_, rfl⟩
  have hD_pos : 0 < D := by
    rw [hD]; dsimp only [η]
    linarith [(lt_div_iff₀' hmu_pos).mp (dm1DecayRate_lt_div hlam hmu)]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hev : deriv (dm1DecayRate lam) =ᶠ[𝓝 mu] fun m : ℝ ↦
      -(dm1DecayRate lam m * (1 - dm1DecayRate lam m) / (lam - m * dm1DecayRate lam m)) := by
    filter_upwards [Ioi_mem_nhds hmu] with m hm
    exact (hasDerivAt_dm1DecayRate hlam hm).deriv
  have hη : HasDerivAt (dm1DecayRate lam) (-(η * (1 - η) / D)) mu := by
    rw [hD]; exact hasDerivAt_dm1DecayRate hlam hmu
  have hN := hη.mul ((hasDerivAt_const mu (1 : ℝ)).sub hη)
  have hden := (hasDerivAt_const mu lam).sub ((hasDerivAt_id mu).mul hη)
  have hq := (hN.div hden
    (by simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; rw [← hD]; exact hD_ne)).neg
  convert hq.congr_of_eventuallyEq hev using 1
  simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
  rw [show lam - mu * dm1DecayRate lam mu = D from hD.symm]
  field_simp [hD_ne]
  rw [hD]
  ring

/-- Second derivative of `mu ↦ dm1MeanSystemDelay lam mu` on `(lam, ∞)` for `0 < lam`. -/
theorem hasDerivAt_deriv_dm1MeanSystemDelay {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    HasDerivAt (deriv (dm1MeanSystemDelay lam))
      (lam * (2 * (lam - mu * dm1DecayRate lam mu) ^ 2 +
        mu ^ 2 * dm1DecayRate lam mu * (1 - dm1DecayRate lam mu)) /
        (mu ^ 3 * (1 - dm1DecayRate lam mu) * (lam - mu * dm1DecayRate lam mu) ^ 3)) mu := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  set η : ℝ := dm1DecayRate lam mu
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 - η := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = lam - mu * η := ⟨_, rfl⟩
  have hE_ne : E ≠ 0 := by rw [hE]; exact sub_ne_zero.mpr (dm1DecayRate_lt_one hlam hmu).ne'
  have hD_pos : 0 < D := by
    rw [hD]; dsimp only [η]
    linarith [(lt_div_iff₀' hmu_pos).mp (dm1DecayRate_lt_div hlam hmu)]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hden_ne : mu ^ 2 * (1 - η) * D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hmu_pos.ne') (by rwa [← hE])) hD_ne
  have hev : deriv (dm1MeanSystemDelay lam) =ᶠ[𝓝 mu] fun m : ℝ ↦
      -lam / (m ^ 2 * (1 - dm1DecayRate lam m) * (lam - m * dm1DecayRate lam m)) := by
    filter_upwards [Ioi_mem_nhds hmu] with m hm
    exact (hasDerivAt_dm1MeanSystemDelay hlam hm).deriv
  have hη : HasDerivAt (dm1DecayRate lam) (-(η * (1 - η) / D)) mu := by
    rw [hD]; exact hasDerivAt_dm1DecayRate hlam hmu
  have hden := (((hasDerivAt_id mu).pow 2).mul
    ((hasDerivAt_const mu (1 : ℝ)).sub hη)).mul
    ((hasDerivAt_const mu lam).sub ((hasDerivAt_id mu).mul hη))
  have hq := (hasDerivAt_const mu (-lam)).div hden
    (by simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq]; rw [← hD]; exact hden_ne)
  convert hq.congr_of_eventuallyEq hev using 1
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, mul_one]
  rw [show 1 - dm1DecayRate lam mu = E from hE.symm,
    show lam - mu * dm1DecayRate lam mu = D from hD.symm]
  field_simp [hmu_pos.ne', hE_ne, hD_ne]
  rw [hD, hE]
  ring

/-- Quotient-rule second-derivative formula for `dm1MeanSystemDelay lam` on `(lam, ∞)` for
`0 < lam`: expresses `deriv (deriv (dm1MeanSystemDelay lam)) mu` in terms of `dm1DecayRate lam mu`,
`deriv (dm1DecayRate lam) mu`, and `deriv (deriv (dm1DecayRate lam)) mu`. -/
theorem deriv_deriv_dm1MeanSystemDelay_eq {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    deriv (deriv (dm1MeanSystemDelay lam)) mu =
      deriv (deriv (dm1DecayRate lam)) mu / (mu * (1 - dm1DecayRate lam mu) ^ 2) +
        2 * deriv (dm1DecayRate lam) mu ^ 2 / (mu * (1 - dm1DecayRate lam mu) ^ 3) +
        2 / (mu ^ 3 * (1 - dm1DecayRate lam mu)) -
        2 * deriv (dm1DecayRate lam) mu / (mu ^ 2 * (1 - dm1DecayRate lam mu) ^ 2) := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  set η : ℝ := dm1DecayRate lam mu
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 - η := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = lam - mu * η := ⟨_, rfl⟩
  have hE_ne : E ≠ 0 := by rw [hE]; exact sub_ne_zero.mpr (dm1DecayRate_lt_one hlam hmu).ne'
  have hD_pos : 0 < D := by
    rw [hD]; dsimp only [η]
    linarith [(lt_div_iff₀' hmu_pos).mp (dm1DecayRate_lt_div hlam hmu)]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  rw [(hasDerivAt_deriv_dm1MeanSystemDelay hlam hmu).deriv,
    (hasDerivAt_deriv_dm1DecayRate hlam hmu).deriv, (hasDerivAt_dm1DecayRate hlam hmu).deriv]
  rw [show 1 - dm1DecayRate lam mu = E from hE.symm,
    show lam - mu * dm1DecayRate lam mu = D from hD.symm]
  field_simp [hmu_pos.ne', hE_ne, hD_ne]
  rw [hD, hE]
  ring

/-- Strict positivity of the second derivative of `dm1MeanSystemDelay lam` on `(lam, ∞)` for
`0 < lam`. -/
theorem deriv_deriv_dm1MeanSystemDelay_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    0 < deriv (deriv (dm1MeanSystemDelay lam)) mu := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hη_pos : 0 < dm1DecayRate lam mu := dm1DecayRate_pos hlam hmu
  have h1_pos : 0 < 1 - dm1DecayRate lam mu := sub_pos.mpr (dm1DecayRate_lt_one hlam hmu)
  have hD_pos : 0 < lam - mu * dm1DecayRate lam mu := by
    linarith [(lt_div_iff₀' hmu_pos).mp (dm1DecayRate_lt_div hlam hmu)]
  rw [(hasDerivAt_deriv_dm1MeanSystemDelay hlam hmu).deriv]
  positivity

/-- Strict convexity of `mu ↦ dm1MeanSystemDelay lam mu` on `(lam, ∞)` for `0 < lam`. -/
theorem strictConvexOn_dm1MeanSystemDelay {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ (Set.Ioi lam) (dm1MeanSystemDelay lam) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi lam)
    (fun _ hmu ↦ (hasDerivAt_dm1MeanSystemDelay hlam hmu).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro mu₁ hmu₁ mu₂ hmu₂ hlt
  have hmu₁_pos : 0 < mu₁ := hlam.trans hmu₁
  have hmu₂_pos : 0 < mu₂ := hlam.trans hmu₂
  rw [(hasDerivAt_dm1MeanSystemDelay hlam hmu₁).deriv,
    (hasDerivAt_dm1MeanSystemDelay hlam hmu₂).deriv]
  have hsq_pos : 0 < mu₁ ^ 2 := sq_pos_of_pos hmu₁_pos
  have h1_pos : 0 < 1 - dm1DecayRate lam mu₁ := sub_pos.mpr (dm1DecayRate_lt_one hlam hmu₁)
  have h2_pos : 0 < lam - mu₁ * dm1DecayRate lam mu₁ := by
    linarith [(lt_div_iff₀' hmu₁_pos).mp (dm1DecayRate_lt_div hlam hmu₁)]
  have hprod1_lt :
      mu₁ ^ 2 * (1 - dm1DecayRate lam mu₁) < mu₂ ^ 2 * (1 - dm1DecayRate lam mu₂) :=
    mul_lt_mul'' (sq_lt_sq' (by linarith) hlt)
      (sub_lt_sub_left (strictAntiOn_dm1DecayRate hlam hmu₁ hmu₂ hlt) 1) hsq_pos.le h1_pos.le
  have hden_lt :
      mu₁ ^ 2 * (1 - dm1DecayRate lam mu₁) * (lam - mu₁ * dm1DecayRate lam mu₁) <
        mu₂ ^ 2 * (1 - dm1DecayRate lam mu₂) * (lam - mu₂ * dm1DecayRate lam mu₂) :=
    mul_lt_mul'' hprod1_lt (sub_lt_sub_left (strictAntiOn_mul_dm1DecayRate hlam hmu₁ hmu₂ hlt) lam)
      (mul_pos hsq_pos h1_pos).le h2_pos.le
  have hdiv := div_lt_div_of_pos_left hlam (mul_pos (mul_pos hsq_pos h1_pos) h2_pos) hden_lt
  rw [neg_div, neg_div]; linarith

/-- Convexity of `mu ↦ dm1MeanSystemDelay lam mu` on `(lam, ∞)` for `0 < lam`. -/
theorem convexOn_dm1MeanSystemDelay {lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ (Set.Ioi lam) (dm1MeanSystemDelay lam) :=
  (strictConvexOn_dm1MeanSystemDelay hlam).convexOn

end DM1Queue

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for the embedded $D/M/1$ chain and waiting-time law at
`(lam, mu) = (1 / 2, 1)`: `dm1DecayRate (1 / 2) 1` lies in `(0, 1 / 2)`, equals
`gm1DecayRate (Measure.dirac 2) 1`, `gm1Kernel (Measure.dirac 2) 1` is irreducible, and
`dm1WaitingMeasure (1 / 2) 1` is a probability measure. -/
theorem dm1Queue_half_one_witness :
    dm1DecayRate (1 / 2) 1 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      dm1DecayRate (1 / 2) 1 = gm1DecayRate (Measure.dirac 2) 1 ∧
      Kernel.IsIrreducible Measure.count
        (gm1Kernel (Measure.dirac 2) 1 zero_le_one
          (by rw [Measure.dirac_apply' _ measurableSet_Iio,
            Set.indicator_of_notMem (by norm_num)])) ∧
      IsProbabilityMeasure (dm1WaitingMeasure (1 / 2) 1) := by
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  have hmu : (1 / 2 : ℝ) < 1 := by norm_num
  have hdirac : (Measure.dirac (1 / (1 / 2 : ℝ))) = Measure.dirac 2 := by norm_num
  have hν : (Measure.dirac (2 : ℝ)) (Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (by norm_num)]
  have hmean : (1 : ℝ) < 1 * ∫ t, t ∂(Measure.dirac (2 : ℝ)) := by
    rw [integral_dirac]; norm_num
  refine ⟨⟨dm1DecayRate_pos hlam hmu, ?_⟩, ?_,
    isIrreducible_gm1Kernel zero_lt_one hν (integrable_dirac (by simp)) hmean,
    isProbabilityMeasure_dm1WaitingMeasure hlam hmu⟩
  · simpa using dm1DecayRate_lt_div hlam hmu
  · simpa [hdirac] using dm1DecayRate_eq_gm1DecayRate hlam hmu

end Witnesses

end ProbabilityTheory

end
