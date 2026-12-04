module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Birkhoff
public import PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Meta.Megatheorem
import PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Basic
import PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Variance

/-!
# Pham's Conditioned Limit Theorems for Products of Positive Random Matrices

Direct standard-Lean-axiom proof of the Guivarc'h–Le Page positive asymptotic variance and
normalized second-moment convergence theorem
(`PaperLib.ProbabilityTheory.guivarchLePage_posMatrixWalk_secondMoment`), two canonical published
signed-walk `megatheorem` declarations
(`PaperLib.ProbabilityTheory.pham_signedPosMatrixHarmonicPotential`,
`PaperLib.ProbabilityTheory.pham_signedPosMatrixWalk_conditionedLimit`), and full Lean proofs of
all primal and dual harmonic-potential, survival-probability, and conditioned Rayleigh limit
theorems of Pham (2018) and Grama–Le Page–Peigné (2017) as `@[megatheorem_corollary]` consequences,
alongside unconditional standard-Lean-axiom base and sharpness benchmarks.

## Main results

- `PaperLib.ProbabilityTheory.pham_signedPosMatrixHarmonicPotential`: existence, one-step
  integrability, $\widetilde{P}_+^{(s)}$-harmonicity, uniform linear bounds, and asymptotic slope
  $1$ of the signed harmonic potential $V_{\nu, M}^{(s)}(x, a)$ for $s \in \{+1, -1\}$ under
  (H1), (H3), (H4), and $\sigma(\nu, M) > 0$.
- `PaperLib.ProbabilityTheory.pham_signedPosMatrixWalk_conditionedLimit`: unnormalized joint
  Rayleigh central limit theorem and uniform $O(n^{-1/2})$ persistence upper bound for the signed
  walk $S_n^{(s)}(x, a)$ ($s \in \{+1, -1\}$) under (H1), (H3), (H4), and $\sigma(\nu, M) > 0$.
- `PaperLib.ProbabilityTheory.guivarchLePage_posMatrixWalk_secondMoment`: strictly positive
  asymptotic standard deviation $\sigma(\nu, M) > 0$, square-integrability, and normalized
  second-moment convergence of $S_n(x, 0)$ (proved unconditionally under standard Lean axioms).
- `PaperLib.ProbabilityTheory.pham_posMatrixHarmonicPotential_harmonic`: convergence of truncated
  surviving expectations to $V_{\nu, M}(x, a)$ and $\widetilde{P}_+$-harmonicity.
- `PaperLib.ProbabilityTheory.pham_posMatrixHarmonicPotential_growth`: uniform linear two-sided
  bounds (including strict uniform positivity $c^{-1} \le V_{\nu, M}(x, a)$ via $m$-step
  $\widetilde{P}_+$-harmonic iteration on the uniform expansion set $\mathcal{E}_\delta$) and
  asymptotic slope $1$ for $V_{\nu, M}(x, a)$.
- `PaperLib.ProbabilityTheory.pham_posMatrixSurvivalProb_asymptotics`: survival-tail asymptotic
  equivalence $p_n(x, a) \sim \frac{2}{\sigma\sqrt{2\pi n}} V_{\nu, M}(x, a)$ and uniform
  harmonic upper bound.
- `PaperLib.ProbabilityTheory.pham_posMatrixDualSurvivalProb_bounds`: uniform $O(n^{-1/2})$ upper
  bounds for right and left dual survival probabilities via the $s = -1$ signed walk and transpose
  invariance of (H1), (H3), (H4), and $\sigma(\nu, M)$.
- `PaperLib.ProbabilityTheory.pham_condPosMatrixWalk_rayleigh_limit`: conditioned Rayleigh central
  limit theorem for $t > 0$.
- `PaperLib.ProbabilityTheory.posMatrixWalkStdDev_pos`,
  `PaperLib.ProbabilityTheory.posMatrixWalkVariance_pos`,
  `PaperLib.ProbabilityTheory.posMatrixWalkStdDev_sq`,
  `PaperLib.ProbabilityTheory.integrable_sq_posMatrixWalk_zero`,
  `PaperLib.ProbabilityTheory.tendsto_posMatrixWalk_secondMoment_zero`,
  `PaperLib.ProbabilityTheory.integrable_sq_posMatrixWalk`,
  `PaperLib.ProbabilityTheory.tendsto_posMatrixWalk_secondMoment`: positivity of $\sigma(\nu, M)$
  and shifted second-moment convergence for any initial height $a \in \mathbb{R}$ (standard Lean
  axioms).
- `PaperLib.ProbabilityTheory.tendsto_setIntegral_posMatrixWalk_survivalEvent`,
  `PaperLib.ProbabilityTheory.integrable_posMatrixHarmonicPotential_step`,
  `PaperLib.ProbabilityTheory.posMatrixKilledOp_posMatrixHarmonicPotential`,
  `PaperLib.ProbabilityTheory.monotoneOn_posMatrixHarmonicPotential`,
  `PaperLib.ProbabilityTheory.exists_posMatrixHarmonicPotential_bounds`,
  `PaperLib.ProbabilityTheory.posMatrixHarmonicPotential_pos`,
  `PaperLib.ProbabilityTheory.tendsto_posMatrixHarmonicPotential_div_atTop`: harmonicity,
  positivity, monotonicity, and linear growth of $V_{\nu, M}(x, a)$.
- `PaperLib.ProbabilityTheory.isEquivalent_posMatrixSurvivalProb`,
  `PaperLib.ProbabilityTheory.exists_sqrt_mul_posMatrixSurvivalProb_le`,
  `PaperLib.ProbabilityTheory.exists_posMatrixSurvivalProb_le_div_sqrt`,
  `PaperLib.ProbabilityTheory.exists_sqrt_mul_posMatrixDualSurvivalProb_le`,
  `PaperLib.ProbabilityTheory.exists_sqrt_mul_posMatrixLeftDualSurvivalProb_le`: survival-tail
  asymptotic equivalence and uniform primal/dual $O(n^{-1/2})$ upper bounds.
- `PaperLib.ProbabilityTheory.tendsto_condPosMatrixWalk_rayleighCDF_zero`,
  `PaperLib.ProbabilityTheory.tendsto_condPosMatrixWalk_rayleighCDF`,
  `PaperLib.ProbabilityTheory.tendsto_condPosMatrixWalk_rayleighCDF_of_nonneg`: conditioned Rayleigh
  limit theorem for $t = 0$, $t > 0$, and $t \ge 0$.
- `PaperLib.ProbabilityTheory.exists_criticalPosMatrixWalk_benchmark`,
  `PaperLib.ProbabilityTheory.exists_nonCriticalPosMatrixWalk_not_survival_div_sqrt`,
  `PaperLib.ProbabilityTheory.exists_reduciblePosMatrixWalk_not_stdDev_pos`: unconditional
  non-vacuity and hypothesis-sharpness benchmarks under standard Lean axioms.

## Implementation notes

The asymptotic variance theorem `guivarchLePage_posMatrixWalk_secondMoment` and its seven
downstream variance/second-moment corollaries are proved directly under standard Lean axioms via
Birkhoff contraction (`PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Birkhoff`), the
transfer-operator spectral gap (`PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Transfer`), and
the martingale-difference approximation
(`PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Variance`).
The five remaining conditioned-limit theorems of Pham (2018) are consolidated into two canonical
signed-walk `megatheorem`s (`pham_signedPosMatrixHarmonicPotential` and
`pham_signedPosMatrixWalk_conditionedLimit`) for $s \in \{+1, -1\}$ under (H1), (H3), (H4), and
$\sigma(\nu, M) > 0$. Because (H1), (H3), (H4), and $\sigma(\nu, M)$ are all invariant under
matrix transposition $y \mapsto M(y)^\top$, the left and right dual survival bounds both follow
from the $s = -1$ persistence bound; uniform positivity $c^{-1} \le V_{\nu, M}(x, a)$ follows from
$m$-step $\widetilde{P}_+$-harmonic iteration on the uniform expansion set $\mathcal{E}_\delta$;
and the primal survival-tail equivalence and conditioned Rayleigh limit follow by combining the
unnormalized joint Rayleigh limit with Markov's inequality on the upper tail $\{S_n > t\sqrt{n}\}$.

## References

- C. Pham, *Conditioned limit theorems for products of positive random matrices*,
  ALEA Lat. Am. J. Probab. Math. Stat. **15** (2018), 67–100,
  DOI: `10.30757/alea.v15-04`.
- I. Grama, É. Le Page, and M. Peigné, *Conditioned limit theorems for products of random
  matrices*, Probab. Theory Relat. Fields **168** (2017), 601–639,
  DOI: `10.1007/s00440-016-0719-z`.
- Y. Guivarc'h and É. Le Page, *Spectral gap properties for linear random walks and Pareto's
  asymptotics for affine stochastic recursions*,
  Ann. Inst. Henri Poincaré Probab. Stat. **52** (2016), 503–574,
  DOI: `10.1214/15-aihp668`.
- P. Bougerol and J. Lacroix, *Products of Random Matrices with Applications to Schrödinger
  Operators*, Progress in Probability and Statistics **8**, Birkhäuser, Boston (1985),
  DOI: `10.1007/978-1-4684-9172-2`.
- E. Seneta, *Non-negative Matrices and Markov Chains*, Springer, New York (1981),
  DOI: `10.1007/0-387-32792-4`.

## Tags

random matrices, conditioned limit theorem, harmonic potential, Rayleigh distribution
-/

public section

open Matrix Convexity MeasureTheory Filter Set
open scoped Topology Asymptotics

namespace PaperLib.ProbabilityTheory

/-! ### Canonical Signed-Walk Megatheorems (Grama–Le Page–Peigné 2017, Pham 2018) -/

/-- **Signed Killed Harmonic Potential for Positive-Matrix Random Walks**
(C. Pham, *Conditioned limit theorems for products of positive random matrices*,
*ALEA Lat. Am. J. Probab. Math. Stat.* **15** (2018), 67–100, DOI: `10.30757/alea.v15-04`,
Prop. 3.1; building on I. Grama, É. Le Page, and M. Peigné, *Conditioned limit theorems for
products of random matrices*, *Probab. Theory Relat. Fields* **168** (2017), 601–639,
DOI: `10.1007/s00440-016-0719-z`, Thm. 2.1): under hypotheses (H1), (H3), (H4), and
$\sigma(\nu, M) > 0$, for every sign $s \in \{+1, -1\}$:
1. for all $x \in \Delta_{p-1}$ and $a \ge 0$,
   $\int_{\mathcal{T}_n^{(s)}(x, a)} S_n^{(s)}(x, a)\,d\mathbb{P}_\nu \to V_{\nu, M}^{(s)}(x, a)$,
   the one-step killed potential is $\nu$-integrable, and
   $(\widetilde{P}_+^{(s)} V_{\nu, M}^{(s)})(x, a) = V_{\nu, M}^{(s)}(x, a)$;
2. there exist uniform constants $c, A > 0$ such that
   $a - A \le V_{\nu, M}^{(s)}(x, a) \le c(1 + a)$ for all $x \in \Delta_{p-1}$ and $a \ge 0$;
3. for every $x \in \Delta_{p-1}$, $V_{\nu, M}^{(s)}(x, a) / a \to 1$ as $a \to +\infty$. -/
megatheorem pham_signedPosMatrixHarmonicPotential {p : ℕ} [NeZero p] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) (hσ : 0 < posMatrixWalkStdDev ν mat)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)), ∀ a ≥ 0,
      Tendsto (fun n : ℕ ↦
        ∫ e in signedPosMatrixSurvivalEvent mat s x a n,
          signedPosMatrixWalk mat s x a n e ∂(iidSeqMeasure ν))
        atTop (𝓝 (signedPosMatrixHarmonicPotential ν mat s x a)) ∧
      Integrable (fun e ↦
        if 0 < a + s * posMatrixCocycle x (mat e) then
          signedPosMatrixHarmonicPotential ν mat s
            (projActRight x (mat e)) (a + s * posMatrixCocycle x (mat e))
        else 0) ν ∧
      signedPosMatrixKilledOp ν mat s (signedPosMatrixHarmonicPotential ν mat s) x a =
        signedPosMatrixHarmonicPotential ν mat s x a) ∧
    (∃ c > 0, ∃ A > 0,
      ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)), ∀ a ≥ 0,
        a - A ≤ signedPosMatrixHarmonicPotential ν mat s x a ∧
          signedPosMatrixHarmonicPotential ν mat s x a ≤ c * (1 + a)) ∧
    (∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      Tendsto (fun a ↦ signedPosMatrixHarmonicPotential ν mat s x a / a) atTop (𝓝 1))

/-- **Signed Conditioned Limit Theorem and Uniform Persistence Bound**
(C. Pham, *Conditioned limit theorems for products of positive random matrices*,
*ALEA Lat. Am. J. Probab. Math. Stat.* **15** (2018), 67–100, DOI: `10.30757/alea.v15-04`,
Thms. 1.1 & 1.2, Prop. 3.1; building on I. Grama, É. Le Page, and M. Peigné, *Conditioned limit
theorems for products of random matrices*, *Probab. Theory Relat. Fields* **168** (2017), 601–639,
DOI: `10.1007/s00440-016-0719-z`, Thms. 2.2 & 2.3): under hypotheses (H1), (H3), (H4), and
$\sigma(\nu, M) > 0$, for every sign $s \in \{+1, -1\}$:
1. for all $x \in \Delta_{p-1}$, $a \ge 0$, and $t > 0$,
   $\sqrt{n}\,(\mathbb{P}_\nu)_{\mathbb{R}}(\{S_n^{(s)}(x, a)/\sqrt{n} \le t\} \cap
   \mathcal{T}_n^{(s)}(x, a)) \to
   \frac{2}{\sigma(\nu, M)\sqrt{2\pi}} V_{\nu, M}^{(s)}(x, a)\,\Phi^+(t/\sigma(\nu, M))$;
2. there exists $c > 0$ such that $\sqrt{n}\,p_n^{(s)}(x, a) \le c(1 + a)$ for all
   $x \in \Delta_{p-1}$, $a \ge 0$, and $n \ge 1$. -/
megatheorem pham_signedPosMatrixWalk_conditionedLimit {p : ℕ} [NeZero p] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) (hσ : 0 < posMatrixWalkStdDev ν mat)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ a ≥ 0, ∀ t > 0,
        Tendsto (fun n : ℕ ↦
          Real.sqrt n * (iidSeqMeasure ν).real
            ({e | signedPosMatrixWalk mat s x a n e / Real.sqrt n ≤ t} ∩
              signedPosMatrixSurvivalEvent mat s x a n))
          atTop
          (𝓝 ((2 / (posMatrixWalkStdDev ν mat * Real.sqrt (2 * Real.pi))) *
            signedPosMatrixHarmonicPotential ν mat s x a *
            rayleighCDF (t / posMatrixWalkStdDev ν mat)))) ∧
    (∃ c > 0,
      ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
        ∀ a ≥ 0, ∀ n : ℕ, 1 ≤ n →
          Real.sqrt n * signedPosMatrixSurvivalProb ν mat s x a n ≤ c * (1 + a))

/-! ### Asymptotic Variance Theorem (Standard Lean Axioms) -/

/-- **Positive Asymptotic Variance and Normalized Second-Moment Convergence**
(Y. Guivarc'h and É. Le Page, *Spectral gap properties for linear random walks and Pareto's
asymptotics for affine stochastic recursions*, *Ann. Inst. Henri Poincaré Probab. Stat.* **52**
(2016), 503–574, DOI: `10.1214/15-aihp668`; C. Pham, *Conditioned limit theorems for products of
positive random matrices*, *ALEA Lat. Am. J. Probab. Math. Stat.* **15** (2018), 67–100,
DOI: `10.30757/alea.v15-04`, §2): under (H1)–(H5), $\sigma(\nu, M) > 0$, and for every
$x \in \Delta_{p-1}$, $S_n(x, 0)^2$ is $\mathbb{P}_\nu$-integrable for all $n \in \mathbb{N}$
with $n^{-1} \mathbb{E}[S_n(x, 0)^2] \to \sigma^2(\nu, M)$. -/
theorem guivarchLePage_posMatrixWalk_secondMoment {p : ℕ} [NeZero p] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    0 < posMatrixWalkStdDev ν mat ∧
      ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
        (∀ n : ℕ, Integrable (fun e ↦ (posMatrixWalk mat x 0 n e) ^ 2) (iidSeqMeasure ν)) ∧
        Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν))
          atTop (𝓝 (posMatrixWalkVariance ν mat)) :=
  ⟨posMatrixWalkStdDev_pos_of_expansion hmat hH.hasPosMatrixLogMoment hH.isUniformlyBounded
      hH.isCritical hH.hasUniformExpansion,
    posMatrixWalk_secondMoment_convergence hmat hH.hasPosMatrixLogMoment hH.isUniformlyBounded
      hH.isCritical⟩

/-! ### Private Reduction Helpers -/

private theorem measurableSet_posMatrixExpansionSet {p : ℕ} {E : Type*}
    [MeasurableSpace E] {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat)
    {δ : ℝ} (hδ : 0 < δ) :
    MeasurableSet {y : E | mat y ∈ posMatrixExpansionSet δ} := by
  have hEq : {y : E | mat y ∈ posMatrixExpansionSet δ} =
      (⋂ i : Fin p, ⋂ j : Fin p, {y : E | 0 ≤ mat y i j}) ∩
      (⋂ i : Fin p, {y : E | Real.exp δ ≤ ∑ j : Fin p, mat y i j}) := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_posMatrixExpansionSet_iff, isNonnegMatrix_iff,
      Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hnn, hcoc⟩
      refine ⟨hnn, fun i ↦ ?_⟩
      have hx : ((StdSimplex.single (R := ℝ) i).weights : Fin p → ℝ) ∈
          Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)) :=
        ⟨StdSimplex.single i, rfl⟩
      have h1 := hcoc _ hx
      rw [posMatrixCocycle_def] at h1
      have hv_eq : vecL1Norm (((StdSimplex.single (R := ℝ) i).weights : Fin p → ℝ) ᵥ* mat y) =
          ∑ j : Fin p, mat y i j := by
        rw [vecL1Norm_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hvm : (((StdSimplex.single (R := ℝ) i).weights : Fin p → ℝ) ᵥ* mat y) j =
            mat y i j := by
          simp [Matrix.vecMul, dotProduct, StdSimplex.single, Finsupp.single_apply]
        rw [hvm, abs_of_nonneg (hnn i j)]
      rw [hv_eq] at h1
      have hsum_nn : 0 ≤ ∑ j : Fin p, mat y i j := Finset.sum_nonneg fun j _ ↦ hnn i j
      rcases eq_or_lt_of_le hsum_nn with h0 | hpos
      · rw [← h0, Real.log_zero] at h1; linarith
      · exact (Real.le_log_iff_exp_le hpos).1 h1
    · rintro ⟨hnn, hrow⟩
      refine ⟨hnn, fun x hx ↦ ?_⟩
      obtain ⟨t, rfl⟩ := hx
      rw [posMatrixCocycle_def]
      have hv_eq : vecL1Norm ((t.weights : Fin p → ℝ) ᵥ* mat y) =
          ∑ i : Fin p, t.weights i * ∑ j : Fin p, mat y i j := by
        rw [vecL1Norm_def]
        have hterm : ∀ j : Fin p,
            |((t.weights : Fin p → ℝ) ᵥ* mat y) j| = ∑ i : Fin p, t.weights i * mat y i j :=
          fun j ↦ by
            have hnn_j : 0 ≤ ((t.weights : Fin p → ℝ) ᵥ* mat y) j := by
              rw [Matrix.vecMul, dotProduct]
              exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (t.nonneg i) (hnn i j)
            rw [abs_of_nonneg hnn_j, Matrix.vecMul, dotProduct]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      have hsum1 : ∑ i : Fin p, t.weights i = 1 := by
        have h1 : vecL1Norm (t.weights : Fin p → ℝ) = 1 :=
          vecL1Norm_eq_one_of_mem_stdSimplex ⟨t, rfl⟩
        rw [vecL1Norm_def] at h1
        simpa only [abs_of_nonneg (t.nonneg _)] using h1
      have hv_ge : Real.exp δ ≤ vecL1Norm ((t.weights : Fin p → ℝ) ᵥ* mat y) := by
        rw [hv_eq]
        calc Real.exp δ = (∑ i : Fin p, t.weights i) * Real.exp δ := by
              rw [hsum1, one_mul]
          _ = ∑ i : Fin p, t.weights i * Real.exp δ := Finset.sum_mul _ _ _
          _ ≤ ∑ i : Fin p, t.weights i * ∑ j : Fin p, mat y i j :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (t.nonneg i)
      exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos δ) hv_ge)).2 hv_ge
  rw [hEq]
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
    (MeasurableSet.iInter fun i ↦ ?_)
  · have hm : Measurable (fun y : E ↦ mat y i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hmat)
    exact measurableSet_le measurable_const hm
  · have hm : Measurable (fun y : E ↦ ∑ j : Fin p, mat y i j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hmat)
    exact measurableSet_le measurable_const hm

private theorem integrable_posMatrixWalk_zero {p : ℕ} [NeZero p] {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {mat : E → Matrix (Fin p) (Fin p) ℝ}
    (hmat : Measurable mat) {δ : ℝ} (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) (n : ℕ) :
    Integrable (posMatrixWalk mat x 0 n) (iidSeqMeasure ν) := by
  refine Integrable.mono'
    (g := fun e ↦ 1 + (posMatrixWalk mat x 0 n e) ^ 2)
    ((integrable_const (1 : ℝ)).add
      (((guivarchLePage_posMatrixWalk_secondMoment ν hmat hH).2 x hx).1 n))
    (measurable_posMatrixWalk hmat x 0 n).aestronglyMeasurable ?_
  filter_upwards with e
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|posMatrixWalk mat x 0 n e| - 1), abs_nonneg (posMatrixWalk mat x 0 n e),
    sq_abs (posMatrixWalk mat x 0 n e)]

private theorem integrable_posMatrixWalk {p : ℕ} [NeZero p] {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {mat : E → Matrix (Fin p) (Fin p) ℝ}
    (hmat : Measurable mat) {δ : ℝ} (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (a : ℝ) (n : ℕ) :
    Integrable (posMatrixWalk mat x a n) (iidSeqMeasure ν) := by
  have hEq : posMatrixWalk mat x a n = fun e ↦ a + posMatrixWalk mat x 0 n e :=
    funext fun e ↦ by
      have hs := posMatrixWalk_shift_a mat x 0 a n e
      simpa only [zero_add] using hs
  rw [hEq]
  exact (integrable_const a).add (integrable_posMatrixWalk_zero hmat hH hx n)

/-! ### Reduction of Pham's Theorems from the Two Signed-Walk Megatheorems -/

/-- **Existence and $\widetilde{P}_+$-Harmonicity of the Killed Potential**
(C. Pham, *Conditioned limit theorems for products of positive random matrices*,
*ALEA Lat. Am. J. Probab. Math. Stat.* **15** (2018), 67–100, DOI: `10.30757/alea.v15-04`,
Prop. 3.1): under (H1)–(H5), for every $x \in \Delta_{p-1}$ and $a \ge 0$,
$\int_{\mathcal{T}_n(x, a)} S_n(x, a)\,d\mathbb{P}_\nu \to V_{\nu, M}(x, a)$, the one-step killed
potential is $\nu$-integrable, and $(\widetilde{P}_+ V_{\nu, M})(x, a) = V_{\nu, M}(x, a)$. -/
@[megatheorem_corollary]
theorem pham_posMatrixHarmonicPotential_harmonic {p : ℕ} [NeZero p] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    (∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)), ∀ a ≥ 0,
      Tendsto (fun n : ℕ ↦ ∫ e in posMatrixSurvivalEvent mat x a n, posMatrixWalk mat x a n e
        ∂(iidSeqMeasure ν)) atTop (𝓝 (posMatrixHarmonicPotential ν mat x a))) ∧
    (∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)), ∀ a ≥ 0,
      Integrable (fun e ↦ if 0 < a + posMatrixCocycle x (mat e) then posMatrixHarmonicPotential
          ν mat (projActRight x (mat e)) (a + posMatrixCocycle x (mat e)) else 0) ν ∧
      posMatrixKilledOp ν mat (posMatrixHarmonicPotential ν mat) x a =
        posMatrixHarmonicPotential ν mat x a) := by
  have hσ := (guivarchLePage_posMatrixWalk_secondMoment ν hmat hH).1
  have hG := (pham_signedPosMatrixHarmonicPotential ν hmat hH.hasPosMatrixLogMoment
    hH.isUniformlyBounded hH.isCritical hσ (Or.inl rfl)).1
  refine ⟨fun x hx a ha ↦ ?_, fun x hx a ha ↦ ?_⟩
  · simpa only [signedPosMatrixSurvivalEvent_one, signedPosMatrixWalk_one,
      signedPosMatrixHarmonicPotential_one] using (hG x hx a ha).1
  · have hstep := (hG x hx a ha).2
    refine ⟨?_, ?_⟩
    · simpa only [one_mul, signedPosMatrixHarmonicPotential_one] using hstep.1
    · have hkill := hstep.2
      rw [signedPosMatrixKilledOp_one, signedPosMatrixHarmonicPotential_one] at hkill
      simpa only [signedPosMatrixHarmonicPotential_one] using
        (show posMatrixKilledOp ν mat (posMatrixHarmonicPotential ν mat) x a =
            posMatrixHarmonicPotential ν mat x a by
          have heq : signedPosMatrixHarmonicPotential ν mat 1 = posMatrixHarmonicPotential ν mat :=
            funext fun z ↦ funext fun b ↦ signedPosMatrixHarmonicPotential_one ν mat z b
          rwa [heq] at hkill)

/-- **Uniform Linear Growth Bounds and Asymptotic Slope of the Harmonic Potential**
(C. Pham, *Conditioned limit theorems for products of positive random matrices*,
*ALEA Lat. Am. J. Probab. Math. Stat.* **15** (2018), 67–100, DOI: `10.30757/alea.v15-04`,
Prop. 3.1): under (H1)–(H5), there exist $c, A > 0$ such that
$\max(c^{-1}, a - A) \le V_{\nu, M}(x, a) \le c(1 + a)$ for all $x \in \Delta_{p-1}$ and $a \ge 0$,
and $V_{\nu, M}(x, a) / a \to 1$ as $a \to +\infty$. -/
@[megatheorem_corollary]
theorem pham_posMatrixHarmonicPotential_growth {p : ℕ} [NeZero p] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    (∃ c > 0, ∃ A > 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ a ≥ 0, max c⁻¹ (a - A) ≤ posMatrixHarmonicPotential ν mat x a ∧
        posMatrixHarmonicPotential ν mat x a ≤ c * (1 + a)) ∧
    (∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      Tendsto (fun a ↦ posMatrixHarmonicPotential ν mat x a / a) atTop (𝓝 1)) := by
  have hσ := (guivarchLePage_posMatrixWalk_secondMoment ν hmat hH).1
  have hG := pham_signedPosMatrixHarmonicPotential ν hmat hH.hasPosMatrixLogMoment
    hH.isUniformlyBounded hH.isCritical hσ (Or.inl rfl)
  have hHarm := pham_posMatrixHarmonicPotential_harmonic ν hmat hH
  obtain ⟨c₀, hc₀, A, hA, hbd₀⟩ := hG.2.1
  simp only [signedPosMatrixHarmonicPotential_one] at hbd₀
  -- Nonnegativity of V(x, a) for all x ∈ Δ_{p-1}, a ≥ 0
  have hV_nn : ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ a ≥ 0, 0 ≤ posMatrixHarmonicPotential ν mat x a := by
    intro x hx a ha
    refine ge_of_tendsto (hHarm.1 x hx a ha) (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    exact setIntegral_nonneg (measurableSet_posMatrixSurvivalEvent hmat x a n)
      fun e he ↦ ((mem_posMatrixSurvivalEvent_iff _ _ _ _ _).1 he n hn le_rfl).le
  -- Uniform strict positivity via m-step P_+-harmonic iteration on posMatrixExpansionSet δ
  obtain ⟨hδ, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH.isUniformlyBounded
  obtain ⟨_, hp_pos⟩ := hasUniformPosMatrixExpansion_iff.1 hH.hasUniformExpansion
  set B : Set E := {y : E | mat y ∈ posMatrixExpansionSet δ}
  have hB_meas : MeasurableSet B := measurableSet_posMatrixExpansionSet hmat hδ
  set p_exp : ℝ := ν.real B
  have hiter : ∀ k : ℕ,
      ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)), ∀ a ≥ 0,
        p_exp ^ k * max 0 (a + (k : ℝ) * δ - A) ≤ posMatrixHarmonicPotential ν mat x a := by
    intro k
    induction k with
    | zero =>
      intro x hx a ha
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact max_le (hV_nn x hx a ha) (hbd₀ x hx a ha).1
    | succ k ih =>
      intro x hx a ha
      obtain ⟨hint, hkill⟩ := hHarm.2 x hx a ha
      set c_val : ℝ := p_exp ^ k * max 0 (a + ((k + 1 : ℕ) : ℝ) * δ - A)
      have hc_val_nn : 0 ≤ c_val :=
        mul_nonneg (pow_nonneg hp_pos.le k) (le_max_left 0 _)
      have hmono : ∫ y, B.indicator (fun _ ↦ c_val) y ∂ν ≤
          posMatrixKilledOp ν mat (posMatrixHarmonicPotential ν mat) x a := by
        rw [posMatrixKilledOp_def]
        refine integral_mono_ae ((integrable_const c_val).indicator hB_meas) hint ?_
        filter_upwards [hae] with y hy
        have hx' := projActRight_mem_stdSimplex hx hy.isAllowableMatrix
        by_cases hyB : y ∈ B
        · rw [Set.indicator_of_mem hyB]
          have hcoc : δ ≤ posMatrixCocycle x (mat y) :=
            (mem_posMatrixExpansionSet_iff.1 hyB).2 x hx
          have ha' : 0 < a + posMatrixCocycle x (mat y) := by linarith
          simp only [ha', ↓reduceIte]
          have hle_max : max 0 (a + ((k + 1 : ℕ) : ℝ) * δ - A) ≤
              max 0 ((a + posMatrixCocycle x (mat y)) + (k : ℝ) * δ - A) := by
            refine max_le_max_left 0 ?_
            push_cast; linarith
          exact (mul_le_mul_of_nonneg_left hle_max (pow_nonneg hp_pos.le k)).trans
            (ih _ hx' _ ha'.le)
        · rw [Set.indicator_of_notMem hyB]
          split_ifs with hpos
          · exact hV_nn _ hx' _ hpos.le
          · exact le_rfl
      have hlhs : ∫ y, B.indicator (fun _ ↦ c_val) y ∂ν =
          p_exp ^ (k + 1) * max 0 (a + ((k + 1 : ℕ) : ℝ) * δ - A) := by
        rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul]
        dsimp only [c_val, p_exp]
        rw [pow_succ']
        ring
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((A + 1) / δ)
  have hm_ge : A + 1 ≤ (m : ℝ) * δ := ((div_lt_iff₀ hδ).1 hm).le
  have hlow : ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ a ≥ 0, p_exp ^ m ≤ posMatrixHarmonicPotential ν mat x a := fun x hx a ha ↦ by
    have h1 : (1 : ℝ) ≤ max 0 (a + (m : ℝ) * δ - A) :=
      le_trans (by linarith) (le_max_right 0 _)
    have h2 : p_exp ^ m ≤ p_exp ^ m * max 0 (a + (m : ℝ) * δ - A) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (pow_nonneg hp_pos.le m)
    exact h2.trans (hiter m x hx a ha)
  have hp_m_pos : 0 < p_exp ^ m := pow_pos hp_pos m
  set c : ℝ := max c₀ (p_exp ^ m)⁻¹
  have hc_pos : 0 < c := lt_of_lt_of_le hc₀ (le_max_left _ _)
  refine ⟨⟨c, hc_pos, A, hA, fun x hx a ha ↦ ⟨?_, ?_⟩⟩, fun x hx ↦ ?_⟩
  · refine max_le ?_ (hbd₀ x hx a ha).1
    have hinv : c⁻¹ ≤ p_exp ^ m := by
      rw [inv_le_comm₀ hc_pos hp_m_pos]
      exact le_max_right _ _
    exact hinv.trans (hlow x hx a ha)
  · exact (hbd₀ x hx a ha).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · simpa only [signedPosMatrixHarmonicPotential_one] using hG.2.2 x hx

@[megatheorem_corollary]
private theorem tendsto_sqrt_mul_posMatrixSurvivalProb {p : ℕ} [NeZero p] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * posMatrixSurvivalProb ν mat x a n) atTop
      (𝓝 ((2 / (posMatrixWalkStdDev ν mat * Real.sqrt (2 * Real.pi))) *
        posMatrixHarmonicPotential ν mat x a)) := by
  have hσ := (guivarchLePage_posMatrixWalk_secondMoment ν hmat hH).1
  have hG2 := (pham_signedPosMatrixWalk_conditionedLimit ν hmat hH.hasPosMatrixLogMoment
    hH.isUniformlyBounded hH.isCritical hσ (Or.inl rfl)).1
  have hHarm := (pham_posMatrixHarmonicPotential_harmonic ν hmat hH).1 x hx a ha
  set σ := posMatrixWalkStdDev ν mat
  set V := posMatrixHarmonicPotential ν mat x a
  set L := (2 / (σ * Real.sqrt (2 * Real.pi))) * V
  have hV_nn : 0 ≤ V := by
    refine ge_of_tendsto hHarm (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    exact setIntegral_nonneg (measurableSet_posMatrixSurvivalEvent hmat x a n)
      fun e he ↦ ((mem_posMatrixSurvivalEvent_iff _ _ _ _ _).1 he n hn le_rfl).le
  have hL_nn : 0 ≤ L := by
    have : 0 < σ * Real.sqrt (2 * Real.pi) :=
      mul_pos hσ (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos))
    exact mul_nonneg (div_nonneg (by norm_num) this.le) hV_nn
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose threshold t > 0 so both Rayleigh tail and Markov upper tail are < ε / 3
  have hray : Tendsto (fun t : ℝ ↦ rayleighCDF (t / σ)) atTop (𝓝 1) :=
    tendsto_rayleighCDF_atTop.comp (tendsto_id.atTop_div_const hσ)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 hray) (ε / (3 * (L + 1))) (by positivity))
  set t : ℝ := max (max t₁ 1) (4 * (V + 1) / ε)
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    ((le_max_right _ _).trans (le_max_left _ _))
  have ht_ge1 : t₁ ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht_tail : L * (1 - rayleighCDF (t / σ)) < ε / 3 := by
    have h1 := ht₁ t ht_ge1
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 (rayleighCDF_lt_one _))] at h1
    calc L * (1 - rayleighCDF (t / σ))
        ≤ (L + 1) * (1 - rayleighCDF (t / σ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 (rayleighCDF_lt_one _).le)
      _ < (L + 1) * (ε / (3 * (L + 1))) :=
          mul_lt_mul_of_pos_left h1 (by linarith)
      _ = ε / 3 := by field_simp [show (L + 1 : ℝ) ≠ 0 by linarith]
  have ht_markov : t⁻¹ * (V + 1) < ε / 3 := by
    have hge : 4 * (V + 1) / ε ≤ t := le_max_right _ _
    have hmul : 4 * (V + 1) ≤ t * ε := (div_le_iff₀ hε).1 hge
    have h1 : t⁻¹ * (V + 1) ≤ ε / 4 := by
      rw [inv_mul_eq_div, div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  -- Apply G2(1) at threshold t and G1(1) for the surviving expectation
  have hjoint : Tendsto (fun n : ℕ ↦
      Real.sqrt n * (iidSeqMeasure ν).real
        ({e | posMatrixWalk mat x a n e / Real.sqrt n ≤ t} ∩
          posMatrixSurvivalEvent mat x a n))
      atTop (𝓝 (L * rayleighCDF (t / σ))) := by
    simpa only [signedPosMatrixWalk_one, signedPosMatrixSurvivalEvent_one,
      signedPosMatrixHarmonicPotential_one] using hG2 x hx a ha t ht_pos
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hjoint) (ε / 3) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hHarm) 1 zero_lt_one)
  refine eventually_atTop.2 ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_pos : 1 ≤ n := (le_max_right _ _).trans hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  set T : Set (ℕ → E) := posMatrixSurvivalEvent mat x a n
  set A : Set (ℕ → E) := {e | posMatrixWalk mat x a n e / Real.sqrt n ≤ t} ∩ T
  set B : Set (ℕ → E) := {e | t < posMatrixWalk mat x a n e / Real.sqrt n} ∩ T
  have hTm : MeasurableSet T := measurableSet_posMatrixSurvivalEvent hmat x a n
  have hm_div : Measurable (fun e ↦ posMatrixWalk mat x a n e / Real.sqrt n) :=
    (measurable_posMatrixWalk hmat x a n).div_const _
  have hAm : MeasurableSet A := (measurableSet_le hm_div measurable_const).inter hTm
  have hBm : MeasurableSet B := (measurableSet_lt measurable_const hm_div).inter hTm
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun e heA heB ↦
    not_lt_of_ge (Set.mem_ofPred_eq.mp heA.1) (Set.mem_ofPred_eq.mp heB.1)
  have hunion : A ∪ B = T := by
    ext e
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, hT⟩ | ⟨_, hT⟩) <;> exact hT
    · intro hT
      rcases le_or_gt (posMatrixWalk mat x a n e / Real.sqrt n) t with hle | hgt
      · exact Or.inl ⟨hle, hT⟩
      · exact Or.inr ⟨hgt, hT⟩
  have hsplit : posMatrixSurvivalProb ν mat x a n =
      (iidSeqMeasure ν).real A + (iidSeqMeasure ν).real B := by
    rw [posMatrixSurvivalProb_def]
    change (iidSeqMeasure ν).real T = _
    rw [← hunion, measureReal_union hdisj hBm]
  -- Markov's inequality on B ⊆ T
  have hB_le : Real.sqrt n * (iidSeqMeasure ν).real B ≤
      t⁻¹ * ∫ e in T, posMatrixWalk mat x a n e ∂(iidSeqMeasure ν) := by
    have hpt : ∀ e, B.indicator (fun _ ↦ t * Real.sqrt n) e ≤
        T.indicator (posMatrixWalk mat x a n) e := fun e ↦ by
      by_cases heB : e ∈ B
      · rw [Set.indicator_of_mem heB, Set.indicator_of_mem heB.2]
        exact ((lt_div_iff₀ hsqn_pos).1 heB.1).le
      · rw [Set.indicator_of_notMem heB]
        by_cases heT : e ∈ T
        · rw [Set.indicator_of_mem heT]
          exact ((mem_posMatrixSurvivalEvent_iff _ _ _ _ _).1 heT n hn_pos le_rfl).le
        · rw [Set.indicator_of_notMem heT]
    have hint_B : Integrable (B.indicator (fun _ ↦ t * Real.sqrt n)) (iidSeqMeasure ν) :=
      (integrable_const _).indicator hBm
    have hint_T : Integrable (T.indicator (posMatrixWalk mat x a n)) (iidSeqMeasure ν) :=
      (integrable_posMatrixWalk hmat hH hx a n).indicator hTm
    have hmono := integral_mono hint_B hint_T hpt
    rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, integral_indicator hTm] at hmono
    rw [inv_mul_eq_div, le_div_iff₀ ht_pos]
    linarith
  have hint_lt : ∫ e in T, posMatrixWalk mat x a n e ∂(iidSeqMeasure ν) < V + 1 := by
    have h2 := hN₂ n hn2
    rw [Real.dist_eq] at h2
    linarith [(abs_lt.1 h2).2]
  have hB_lt : Real.sqrt n * (iidSeqMeasure ν).real B < ε / 3 :=
    hB_le.trans_lt ((mul_lt_mul_of_pos_left hint_lt (inv_pos.2 ht_pos)).trans ht_markov)
  have hA_lt : |Real.sqrt n * (iidSeqMeasure ν).real A - L * rayleighCDF (t / σ)| < ε / 3 := by
    simpa only [Real.dist_eq] using hN₁ n hn1
  have hB_nn : 0 ≤ Real.sqrt n * (iidSeqMeasure ν).real B :=
    mul_nonneg hsqn_pos.le measureReal_nonneg
  rw [Real.dist_eq, hsplit, mul_add]
  have htri : |Real.sqrt n * (iidSeqMeasure ν).real A +
        Real.sqrt n * (iidSeqMeasure ν).real B - L| ≤
      |Real.sqrt n * (iidSeqMeasure ν).real B| +
      |Real.sqrt n * (iidSeqMeasure ν).real A - L * rayleighCDF (t / σ)| +
      |L * rayleighCDF (t / σ) - L| := by
    have hEq : Real.sqrt n * (iidSeqMeasure ν).real A +
        Real.sqrt n * (iidSeqMeasure ν).real B - L =
        Real.sqrt n * (iidSeqMeasure ν).real B +
        (Real.sqrt n * (iidSeqMeasure ν).real A - L * rayleighCDF (t / σ)) +
        (L * rayleighCDF (t / σ) - L) := by ring
    rw [hEq]
    calc |Real.sqrt n * (iidSeqMeasure ν).real B +
            (Real.sqrt n * (iidSeqMeasure ν).real A - L * rayleighCDF (t / σ)) +
            (L * rayleighCDF (t / σ) - L)|
        ≤ |Real.sqrt n * (iidSeqMeasure ν).real B +
            (Real.sqrt n * (iidSeqMeasure ν).real A - L * rayleighCDF (t / σ))| +
          |L * rayleighCDF (t / σ) - L| := abs_add_le _ _
      _ ≤ (|Real.sqrt n * (iidSeqMeasure ν).real B| +
            |Real.sqrt n * (iidSeqMeasure ν).real A - L * rayleighCDF (t / σ)|) +
          |L * rayleighCDF (t / σ) - L| := by gcongr; exact abs_add_le _ _
  have h3 : |L * rayleighCDF (t / σ) - L| = L * (1 - rayleighCDF (t / σ)) := by
    rw [abs_sub_comm, show L - L * rayleighCDF (t / σ) = L * (1 - rayleighCDF (t / σ)) by ring,
      abs_of_nonneg (mul_nonneg hL_nn (sub_nonneg.2 (rayleighCDF_lt_one _).le))]
  rw [abs_of_nonneg hB_nn, h3] at htri
  linarith

/-- **Survival-Tail Asymptotic Equivalence and Uniform Harmonic Upper Bound**
(C. Pham, *Conditioned limit theorems for products of positive random matrices*,
*ALEA Lat. Am. J. Probab. Math. Stat.* **15** (2018), 67–100, DOI: `10.30757/alea.v15-04`,
Thm. 1.1 & Prop. 3.1; building on I. Grama, É. Le Page, and M. Peigné, *Conditioned limit
theorems for products of random matrices*, *Probab. Theory Relat. Fields* **168** (2017), 601–639,
DOI: `10.1007/s00440-016-0719-z`): under (H1)–(H5),
$p_n(x, a) \sim \frac{2}{\sigma(\nu, M)\sqrt{2\pi n}} V_{\nu, M}(x, a)$ and there exists $c > 0$
such that $\sqrt{n}\,p_n(x, a) \le c\,V_{\nu, M}(x, a)$ for all $x \in \Delta_{p-1}$, $a \ge 0$,
and $n \ge 1$. -/
@[megatheorem_corollary]
theorem pham_posMatrixSurvivalProb_asymptotics {p : ℕ} [NeZero p] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    (∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)), ∀ a ≥ 0,
      (fun n : ℕ ↦ posMatrixSurvivalProb ν mat x a n) ~[atTop] (fun n : ℕ ↦
        (2 / (posMatrixWalkStdDev ν mat * Real.sqrt (2 * Real.pi * n))) *
          posMatrixHarmonicPotential ν mat x a)) ∧
    (∃ c > 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ a ≥ 0, ∀ n : ℕ, 1 ≤ n →
        Real.sqrt n * posMatrixSurvivalProb ν mat x a n ≤
          c * posMatrixHarmonicPotential ν mat x a) := by
  have hσ := (guivarchLePage_posMatrixWalk_secondMoment ν hmat hH).1
  obtain ⟨c₂, hc₂, A, hA, hV_bd⟩ := (pham_posMatrixHarmonicPotential_growth ν hmat hH).1
  obtain ⟨c₁, hc₁, hp_bd⟩ := (pham_signedPosMatrixWalk_conditionedLimit ν hmat
    hH.hasPosMatrixLogMoment hH.isUniformlyBounded hH.isCritical hσ (Or.inl rfl)).2
  refine ⟨fun x hx a ha ↦ ?_, ?_⟩
  · have hV_pos : 0 < posMatrixHarmonicPotential ν mat x a :=
      lt_of_lt_of_le (inv_pos.2 hc₂) ((le_max_left _ _).trans (hV_bd x hx a ha).1)
    set σ := posMatrixWalkStdDev ν mat
    set V := posMatrixHarmonicPotential ν mat x a
    set L := (2 / (σ * Real.sqrt (2 * Real.pi))) * V
    have hL_pos : 0 < L := by
      have : 0 < σ * Real.sqrt (2 * Real.pi) :=
        mul_pos hσ (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos))
      exact mul_pos (div_pos (by norm_num) this) hV_pos
    have hv_ne : ∀ᶠ n : ℕ in atTop,
        (2 / (σ * Real.sqrt (2 * Real.pi * n))) * V ≠ 0 :=
      eventually_atTop.2 ⟨1, fun n hn ↦ by
        have hpos : 0 < (2 / (σ * Real.sqrt (2 * Real.pi * n))) * V := by
          have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
          have hden : 0 < σ * Real.sqrt (2 * Real.pi * n) :=
            mul_pos hσ (Real.sqrt_pos.2 (by positivity))
          exact mul_pos (div_pos (by norm_num) hden) hV_pos
        exact hpos.ne'⟩
    rw [Asymptotics.isEquivalent_iff_tendsto_one hv_ne]
    have hlimL : Tendsto (fun n : ℕ ↦ Real.sqrt n * posMatrixSurvivalProb ν mat x a n)
        atTop (𝓝 L) :=
      tendsto_sqrt_mul_posMatrixSurvivalProb ν hmat hH hx ha
    have hdiv : Tendsto (fun n : ℕ ↦ (Real.sqrt n * posMatrixSurvivalProb ν mat x a n) / L)
        atTop (𝓝 1) := by
      simpa only [div_self hL_pos.ne'] using hlimL.div_const L
    refine hdiv.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [Pi.div_apply, L]
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsq2 : Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
      Real.sqrt_mul (by positivity) n
    rw [hsq2]
    have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))).ne'
    have hsqp_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)).ne'
    field_simp [hσ.ne', hV_pos.ne', hsqn_ne, hsqp_ne]
  · set K : ℝ := max c₂ 1 * (A + 2)
    have hK_pos : 0 < K := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (by linarith)
    refine ⟨c₁ * K, mul_pos hc₁ hK_pos, fun x hx a ha n hn ↦ ?_⟩
    have h1 := hp_bd x hx a ha n hn
    rw [signedPosMatrixSurvivalProb_one] at h1
    have hV := (hV_bd x hx a ha).1
    have h1a : 1 + a ≤ K * posMatrixHarmonicPotential ν mat x a := by
      have hV_low : c₂⁻¹ ≤ posMatrixHarmonicPotential ν mat x a := (le_max_left _ _).trans hV
      have hV_lin : a - A ≤ posMatrixHarmonicPotential ν mat x a := (le_max_right _ _).trans hV
      have hV_nn : 0 ≤ posMatrixHarmonicPotential ν mat x a := (inv_pos.2 hc₂).le.trans hV_low
      rcases le_or_gt a (A + 1) with hle | hgt
      · calc 1 + a ≤ A + 2 := by linarith
          _ = c₂ * (A + 2) * c₂⁻¹ := by field_simp [hc₂.ne']
          _ ≤ c₂ * (A + 2) * posMatrixHarmonicPotential ν mat x a :=
              mul_le_mul_of_nonneg_left hV_low (by positivity)
          _ ≤ K * posMatrixHarmonicPotential ν mat x a :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hV_nn
      · calc 1 + a = (a - A) + (A + 1) := by ring
          _ ≤ (a - A) + (A + 1) * (a - A) := by nlinarith
          _ = 1 * (A + 2) * (a - A) := by ring
          _ ≤ max c₂ 1 * (A + 2) * (a - A) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (by linarith)
          _ ≤ K * posMatrixHarmonicPotential ν mat x a :=
              mul_le_mul_of_nonneg_left hV_lin hK_pos.le
    calc Real.sqrt n * posMatrixSurvivalProb ν mat x a n
        ≤ c₁ * (1 + a) := h1
      _ ≤ c₁ * (K * posMatrixHarmonicPotential ν mat x a) :=
          mul_le_mul_of_nonneg_left h1a hc₁.le
      _ = c₁ * K * posMatrixHarmonicPotential ν mat x a := by ring

/-- **Uniform Right and Left Dual Survival Upper Bounds**
(C. Pham, *Conditioned limit theorems for products of positive random matrices*,
*ALEA Lat. Am. J. Probab. Math. Stat.* **15** (2018), 67–100, DOI: `10.30757/alea.v15-04`,
Prop. 3.1 & §3; building on I. Grama, É. Le Page, and M. Peigné, *Conditioned limit theorems for
products of random matrices*, *Probab. Theory Relat. Fields* **168** (2017), 601–639,
DOI: `10.1007/s00440-016-0719-z`): under (H1)–(H5), there exist uniform constants $c_1, c_2 > 0$
such that $\sqrt{n}\,p_n^+(x, -b) \le c_1 (1 + b)$ and
$\sqrt{n}\,p_n^{\prime +}(x, -b) \le c_2 (1 + b)$ for all $x \in \Delta_{p-1}$, $b \ge 0$, and
$n \ge 1$. -/
@[megatheorem_corollary]
theorem pham_posMatrixDualSurvivalProb_bounds {p : ℕ} [NeZero p] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    (∃ c > 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ b ≥ 0, ∀ n : ℕ, 1 ≤ n →
        Real.sqrt n * posMatrixDualSurvivalProb ν mat x (-b) n ≤ c * (1 + b)) ∧
    (∃ c > 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ b ≥ 0, ∀ n : ℕ, 1 ≤ n →
        Real.sqrt n * posMatrixLeftDualSurvivalProb ν mat x (-b) n ≤ c * (1 + b)) := by
  have hσ := (guivarchLePage_posMatrixWalk_secondMoment ν hmat hH).1
  constructor
  · obtain ⟨c, hc, hbd⟩ := (pham_signedPosMatrixWalk_conditionedLimit ν hmat
      hH.hasPosMatrixLogMoment hH.isUniformlyBounded hH.isCritical hσ (Or.inr rfl)).2
    refine ⟨c, hc, fun x hx b hb n hn ↦ ?_⟩
    rw [← signedPosMatrixSurvivalProb_neg_one]
    exact hbd x hx b hb n hn
  · have hmatT : Measurable (fun y : E ↦ (mat y)ᵀ) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hmat)
    have hH1T := hasPosMatrixLogMoment_transpose hmat hH.hasPosMatrixLogMoment
      hH.isUniformlyBounded
    have hH3T := isUniformlyBoundedPosMatrixLaw_transpose hH.isUniformlyBounded
    have hH4T := isCriticalPosMatrixLaw_transpose hmat hH.isCritical
    have hσT : 0 < posMatrixWalkStdDev ν (fun y ↦ (mat y)ᵀ) := by
      rwa [posMatrixWalkStdDev_transpose hmat hH.hasPosMatrixLogMoment
        hH.isUniformlyBounded hH.isCritical]
    obtain ⟨c, hc, hbd⟩ := (pham_signedPosMatrixWalk_conditionedLimit ν hmatT hH1T hH3T hH4T hσT
      (Or.inr rfl)).2
    refine ⟨c, hc, fun x hx b hb n hn ↦ ?_⟩
    rw [posMatrixLeftDualSurvivalProb_eq_transpose, ← signedPosMatrixSurvivalProb_neg_one]
    exact hbd x hx b hb n hn

/-- **Conditioned Rayleigh Central Limit Theorem for Positive Thresholds**
(C. Pham, *Conditioned limit theorems for products of positive random matrices*,
*ALEA Lat. Am. J. Probab. Math. Stat.* **15** (2018), 67–100, DOI: `10.30757/alea.v15-04`,
Thm. 1.2): under (H1)–(H5), for every $x \in \Delta_{p-1}$, $a \ge 0$, and $t > 0$,
$(\mathbb{P}_\nu)_{\mathbb{R}}(\{S_n(x, a) / \sqrt{n} \le t\} \cap \mathcal{T}_n(x, a)) /
p_n(x, a) \to \Phi^+(t / \sigma(\nu, M))$. -/
@[megatheorem_corollary]
theorem pham_condPosMatrixWalk_rayleigh_limit {p : ℕ} [NeZero p] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)), ∀ a ≥ 0, ∀ t > 0,
      Tendsto (fun n : ℕ ↦ (iidSeqMeasure ν).real ({e | posMatrixWalk mat x a n e /
        Real.sqrt n ≤ t} ∩ posMatrixSurvivalEvent mat x a n) / posMatrixSurvivalProb ν mat x a n)
        atTop (𝓝 (rayleighCDF (t / posMatrixWalkStdDev ν mat))) := by
  intro x hx a ha t ht
  have hσ := (guivarchLePage_posMatrixWalk_secondMoment ν hmat hH).1
  obtain ⟨c₂, hc₂, _, _, hV_bd⟩ := (pham_posMatrixHarmonicPotential_growth ν hmat hH).1
  have hV_pos : 0 < posMatrixHarmonicPotential ν mat x a :=
    lt_of_lt_of_le (inv_pos.2 hc₂) ((le_max_left _ _).trans (hV_bd x hx a ha).1)
  set σ := posMatrixWalkStdDev ν mat
  set V := posMatrixHarmonicPotential ν mat x a
  set L := (2 / (σ * Real.sqrt (2 * Real.pi))) * V
  have hL_pos : 0 < L := by
    have : 0 < σ * Real.sqrt (2 * Real.pi) :=
      mul_pos hσ (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos))
    exact mul_pos (div_pos (by norm_num) this) hV_pos
  have hnum : Tendsto (fun n : ℕ ↦
      Real.sqrt n * (iidSeqMeasure ν).real
        ({e | posMatrixWalk mat x a n e / Real.sqrt n ≤ t} ∩
          posMatrixSurvivalEvent mat x a n))
      atTop (𝓝 (L * rayleighCDF (t / σ))) := by
    simpa only [signedPosMatrixWalk_one, signedPosMatrixSurvivalEvent_one,
      signedPosMatrixHarmonicPotential_one] using
      (pham_signedPosMatrixWalk_conditionedLimit ν hmat hH.hasPosMatrixLogMoment
        hH.isUniformlyBounded hH.isCritical hσ (Or.inl rfl)).1 x hx a ha t ht
  have hden : Tendsto (fun n : ℕ ↦ Real.sqrt n * posMatrixSurvivalProb ν mat x a n)
      atTop (𝓝 L) :=
    tendsto_sqrt_mul_posMatrixSurvivalProb ν hmat hH hx ha
  have hquot := hnum.div hden hL_pos.ne'
  rw [mul_div_cancel_left₀ _ hL_pos.ne'] at hquot
  refine hquot.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  dsimp only [Pi.div_apply]
  have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))).ne'
  exact mul_div_mul_left _ _ hsqn_ne

section Unconditional

/-! ### Unconditional Base Case (Standard Lean Axioms) -/

/-- Unconditional $t = 0$ conditioned Rayleigh limit: for every matrix walk $(\nu, M)$, every
$x \in \mathbb{R}^p$, and every $a \in \mathbb{R}$, the event
$\{S_n(x, a) / \sqrt{n} \le 0\} \cap \mathcal{T}_n(x, a)$ is empty for $n \ge 1$, so the
conditioned probability vanishes identically and converges to $\Phi^+(0) = 0$. -/
theorem tendsto_condPosMatrixWalk_rayleighCDF_zero {p : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) (a : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (iidSeqMeasure ν).real
          ({e | posMatrixWalk mat x a n e / Real.sqrt n ≤ 0} ∩
            posMatrixSurvivalEvent mat x a n) /
          posMatrixSurvivalProb ν mat x a n)
      atTop (𝓝 (rayleighCDF 0)) := by
  rw [rayleighCDF_zero]
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hempty : {e | posMatrixWalk mat x a n e / Real.sqrt n ≤ 0} ∩
      posMatrixSurvivalEvent mat x a n = ∅ := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_posMatrixSurvivalEvent_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hle hsurv
    have hpos_walk := hsurv n hn le_rfl
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
    linarith [div_pos hpos_walk hsq]
  dsimp only
  simp [hempty]

end Unconditional

/-! ### Ergonomic Corollaries -/

section Corollaries

variable {p : ℕ} [NeZero p] {E : Type*} [MeasurableSpace E]
  {ν : Measure E} [IsProbabilityMeasure ν] {mat : E → Matrix (Fin p) (Fin p) ℝ}

/-- Strict positivity $\sigma(\nu, M) > 0$ under (H1)–(H5). -/
theorem posMatrixWalkStdDev_pos (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    0 < posMatrixWalkStdDev ν mat :=
  (guivarchLePage_posMatrixWalk_secondMoment ν hmat hH).1

/-- Strict positivity $\sigma^2(\nu, M) > 0$ under (H1)–(H5). -/
theorem posMatrixWalkVariance_pos (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    0 < posMatrixWalkVariance ν mat := by
  have h := posMatrixWalkStdDev_pos hmat hH
  rw [posMatrixWalkStdDev_def] at h
  exact Real.sqrt_pos.mp h

/-- Square identity $\sigma(\nu, M)^2 = \sigma^2(\nu, M)$ under (H1)–(H5). -/
theorem posMatrixWalkStdDev_sq (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    (posMatrixWalkStdDev ν mat) ^ 2 = posMatrixWalkVariance ν mat := by
  rw [posMatrixWalkStdDev_def]
  exact Real.sq_sqrt (posMatrixWalkVariance_pos hmat hH).le

/-- Square-integrability of $S_n(x, 0)$ for every $x \in \Delta_{p-1}$ and $n \in \mathbb{N}$. -/
theorem integrable_sq_posMatrixWalk_zero (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) (n : ℕ) :
    Integrable (fun e ↦ (posMatrixWalk mat x 0 n e) ^ 2) (iidSeqMeasure ν) :=
  ((guivarchLePage_posMatrixWalk_secondMoment ν hmat hH).2 x hx).1 n

/-- Normalized second-moment convergence $n^{-1} \mathbb{E}[S_n(x, 0)^2] \to \sigma^2(\nu, M)$
for every $x \in \Delta_{p-1}$. -/
theorem tendsto_posMatrixWalk_secondMoment_zero (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν))
      atTop (𝓝 (posMatrixWalkVariance ν mat)) :=
  ((guivarchLePage_posMatrixWalk_secondMoment ν hmat hH).2 x hx).2

/-- Square-integrability of $S_n(x, a)$ for every $x \in \Delta_{p-1}$, $a \in \mathbb{R}$, and
$n \in \mathbb{N}$. -/
theorem integrable_sq_posMatrixWalk (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (a : ℝ) (n : ℕ) :
    Integrable (fun e ↦ (posMatrixWalk mat x a n e) ^ 2) (iidSeqMeasure ν) := by
  have hEq : (fun e ↦ (posMatrixWalk mat x a n e) ^ 2) =
      fun e ↦ a ^ 2 + 2 * a * posMatrixWalk mat x 0 n e + (posMatrixWalk mat x 0 n e) ^ 2 := by
    ext e
    have hshift := posMatrixWalk_shift_a mat x 0 a n e
    simp only [zero_add] at hshift
    rw [hshift]; ring
  rw [hEq]
  exact ((integrable_const (a ^ 2)).add
    ((integrable_posMatrixWalk_zero hmat hH hx n).const_mul (2 * a))).add
    (integrable_sq_posMatrixWalk_zero hmat hH hx n)

/-- Shifted normalized second-moment convergence
$n^{-1} \mathbb{E}[S_n(x, a)^2] \to \sigma^2(\nu, M)$ for every $x \in \Delta_{p-1}$ and every
initial height $a \in \mathbb{R}$. -/
theorem tendsto_posMatrixWalk_secondMoment (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) (a : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x a n e) ^ 2 ∂(iidSeqMeasure ν))
      atTop (𝓝 (posMatrixWalkVariance ν mat)) := by
  have h1 : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, |posMatrixWalk mat x 0 n e| ∂(iidSeqMeasure ν))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ (2 * Real.sqrt n)⁻¹ *
        (1 + (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν)))
      (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩) ?_
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
      have hint_abs := (integrable_posMatrixWalk_zero hmat hH hx n).abs
      have hint_rhs : Integrable
          (fun e ↦ (Real.sqrt n / 2 : ℝ) + (posMatrixWalk mat x 0 n e) ^ 2 / (2 * Real.sqrt n))
          (iidSeqMeasure ν) :=
        (integrable_const _).add ((integrable_sq_posMatrixWalk_zero hmat hH hx n).div_const _)
      have hle_int : ∫ e, |posMatrixWalk mat x 0 n e| ∂(iidSeqMeasure ν) ≤
          (Real.sqrt n / 2) +
            (∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν)) / (2 * Real.sqrt n) := by
        calc ∫ e, |posMatrixWalk mat x 0 n e| ∂(iidSeqMeasure ν)
            ≤ ∫ e, ((Real.sqrt n / 2 : ℝ) +
                (posMatrixWalk mat x 0 n e) ^ 2 / (2 * Real.sqrt n)) ∂(iidSeqMeasure ν) := by
              refine integral_mono hint_abs hint_rhs fun e ↦ ?_
              have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
              rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero two_ne_zero hsqn.ne')]
              rw [le_div_iff₀ (by positivity)]
              nlinarith [sq_nonneg (|posMatrixWalk mat x 0 n e| - Real.sqrt n),
                sq_abs (posMatrixWalk mat x 0 n e), hsq]
          _ = (Real.sqrt n / 2) +
              (∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν)) / (2 * Real.sqrt n) := by
            rw [integral_add (integrable_const _)
              ((integrable_sq_posMatrixWalk_zero hmat hH hx n).div_const _), integral_const,
              integral_div]
            simp
      have hnn : 0 ≤ (n : ℝ)⁻¹ * ∫ e, |posMatrixWalk mat x 0 n e| ∂(iidSeqMeasure ν) :=
        mul_nonneg (inv_nonneg.2 hn_pos.le) (integral_nonneg fun _ ↦ abs_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc (n : ℝ)⁻¹ * ∫ e, |posMatrixWalk mat x 0 n e| ∂(iidSeqMeasure ν)
          ≤ (n : ℝ)⁻¹ * ((Real.sqrt n / 2) +
              (∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν)) / (2 * Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left hle_int (inv_nonneg.2 hn_pos.le)
        _ = (2 * Real.sqrt n)⁻¹ *
              (1 + (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν)) := by
            have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
            field_simp [hn_pos.ne', hsqn]
            nlinarith [hsq]
    · have hinv : Tendsto (fun n : ℕ ↦ (2 * Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
            (by norm_num : (0 : ℝ) < 2))
      simpa using hinv.mul (tendsto_const_nhds.add
        (tendsto_posMatrixWalk_secondMoment_zero hmat hH hx))
  have hcross : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, (2 * a * posMatrixWalk mat x 0 n e) ∂(iidSeqMeasure ν))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using h1.const_mul (2 * |a|))
    rw [integral_const_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)),
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have habs : |∫ e, posMatrixWalk mat x 0 n e ∂(iidSeqMeasure ν)| ≤
        ∫ e, |posMatrixWalk mat x 0 n e| ∂(iidSeqMeasure ν) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (posMatrixWalk mat x 0 n)
    calc (n : ℝ)⁻¹ * (2 * |a| * |∫ e, posMatrixWalk mat x 0 n e ∂(iidSeqMeasure ν)|)
        ≤ (n : ℝ)⁻¹ * (2 * |a| * ∫ e, |posMatrixWalk mat x 0 n e| ∂(iidSeqMeasure ν)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left habs (by positivity))
            (inv_nonneg.2 (Nat.cast_nonneg n))
      _ = 2 * |a| * ((n : ℝ)⁻¹ * ∫ e, |posMatrixWalk mat x 0 n e| ∂(iidSeqMeasure ν)) := by ring
  have hconst : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * a ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (a ^ 2)
  have hsum := (hconst.add hcross).add (tendsto_posMatrixWalk_secondMoment_zero hmat hH hx)
  simp only [zero_add] at hsum
  refine hsum.congr' (eventually_atTop.2 ⟨1, fun n _ ↦ ?_⟩)
  dsimp only
  have hint12 : Integrable (fun e ↦ a ^ 2 + 2 * a * posMatrixWalk mat x 0 n e) (iidSeqMeasure ν) :=
    (integrable_const (a ^ 2)).add ((integrable_posMatrixWalk_zero hmat hH hx n).const_mul (2 * a))
  have hint3 : Integrable (fun e ↦ (posMatrixWalk mat x 0 n e) ^ 2) (iidSeqMeasure ν) :=
    integrable_sq_posMatrixWalk_zero hmat hH hx n
  have hEq : (fun e ↦ (posMatrixWalk mat x a n e) ^ 2) =
      fun e ↦ (a ^ 2 + 2 * a * posMatrixWalk mat x 0 n e) + (posMatrixWalk mat x 0 n e) ^ 2 := by
    ext e
    have hshift := posMatrixWalk_shift_a mat x 0 a n e
    simp only [zero_add] at hshift
    rw [hshift]; ring
  rw [hEq, integral_add hint12 hint3, integral_add (integrable_const (a ^ 2))
      ((integrable_posMatrixWalk_zero hmat hH hx n).const_mul (2 * a)), integral_const]
  simp only [probReal_univ, one_smul]; ring

/-- Convergence $\int_{\mathcal{T}_n(x, a)} S_n(x, a)\,d\mathbb{P}_\nu \to V_{\nu, M}(x, a)$. -/
@[megatheorem_corollary]
theorem tendsto_setIntegral_posMatrixWalk_survivalEvent (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {a : ℝ} (ha : 0 ≤ a) :
    Tendsto
      (fun n : ℕ ↦
        ∫ e in posMatrixSurvivalEvent mat x a n, posMatrixWalk mat x a n e ∂(iidSeqMeasure ν))
      atTop (𝓝 (posMatrixHarmonicPotential ν mat x a)) :=
  (pham_posMatrixHarmonicPotential_harmonic ν hmat hH).1 x hx a ha

/-- One-step integrability of the killed potential $V_{\nu, M}$. -/
@[megatheorem_corollary]
theorem integrable_posMatrixHarmonicPotential_step (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {a : ℝ} (ha : 0 ≤ a) :
    Integrable
      (fun e ↦ if 0 < a + posMatrixCocycle x (mat e) then
        posMatrixHarmonicPotential ν mat (projActRight x (mat e)) (a + posMatrixCocycle x (mat e))
      else 0) ν :=
  ((pham_posMatrixHarmonicPotential_harmonic ν hmat hH).2 x hx a ha).1

/-- $\widetilde{P}_+$-harmonicity $(\widetilde{P}_+ V_{\nu, M})(x, a) = V_{\nu, M}(x, a)$. -/
@[megatheorem_corollary]
theorem posMatrixKilledOp_posMatrixHarmonicPotential (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {a : ℝ} (ha : 0 ≤ a) :
    posMatrixKilledOp ν mat (posMatrixHarmonicPotential ν mat) x a =
      posMatrixHarmonicPotential ν mat x a :=
  ((pham_posMatrixHarmonicPotential_harmonic ν hmat hH).2 x hx a ha).2

/-- Monotonicity of $a \mapsto V_{\nu, M}(x, a)$ on $[0, \infty)$, proved directly from harmonic
potential limit convergence and walk integrability. -/
@[megatheorem_corollary]
theorem monotoneOn_posMatrixHarmonicPotential (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    MonotoneOn (posMatrixHarmonicPotential ν mat x) (Set.Ici 0) := by
  intro a₁ ha₁ a₂ ha₂ ha₁₂
  have h1 := tendsto_setIntegral_posMatrixWalk_survivalEvent hmat hH hx (Set.mem_Ici.1 ha₁)
  have h2 := tendsto_setIntegral_posMatrixWalk_survivalEvent hmat hH hx (Set.mem_Ici.1 ha₂)
  refine le_of_tendsto_of_tendsto' h1 h2 fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp_rw [posMatrixSurvivalEvent_zero, setIntegral_univ]
    simp only [posMatrixWalk_def, matProdRange_self, Matrix.vecMul_one,
      vecL1Norm_eq_one_of_mem_stdSimplex hx, Real.log_one, add_zero, integral_const,
      probReal_univ, one_smul]
    exact ha₁₂
  · rw [← integral_indicator (measurableSet_posMatrixSurvivalEvent hmat x a₁ n),
      ← integral_indicator (measurableSet_posMatrixSurvivalEvent hmat x a₂ n)]
    refine integral_mono
      ((integrable_posMatrixWalk hmat hH hx a₁ n).indicator
        (measurableSet_posMatrixSurvivalEvent hmat x a₁ n))
      ((integrable_posMatrixWalk hmat hH hx a₂ n).indicator
        (measurableSet_posMatrixSurvivalEvent hmat x a₂ n)) fun e ↦ ?_
    have hle_walk : ∀ k, posMatrixWalk mat x a₁ k e ≤ posMatrixWalk mat x a₂ k e := fun k ↦ by
      rw [posMatrixWalk_def, posMatrixWalk_def]
      exact add_le_add_left ha₁₂ _
    by_cases he₁ : e ∈ posMatrixSurvivalEvent mat x a₁ n
    · have he₂ : e ∈ posMatrixSurvivalEvent mat x a₂ n :=
        (mem_posMatrixSurvivalEvent_iff _ _ _ _ _).2 fun k hk1 hkn ↦
          lt_of_lt_of_le ((mem_posMatrixSurvivalEvent_iff _ _ _ _ _).1 he₁ k hk1 hkn)
            (hle_walk k)
      rw [Set.indicator_of_mem he₁, Set.indicator_of_mem he₂]
      exact hle_walk n
    · rw [Set.indicator_of_notMem he₁]
      by_cases he₂ : e ∈ posMatrixSurvivalEvent mat x a₂ n
      · rw [Set.indicator_of_mem he₂]
        exact ((mem_posMatrixSurvivalEvent_iff _ _ _ _ _).1 he₂ n hn le_rfl).le
      · rw [Set.indicator_of_notMem he₂]

/-- Uniform two-sided linear bounds $\max(c^{-1}, a - A) \le V_{\nu, M}(x, a) \le c(1 + a)$. -/
@[megatheorem_corollary]
theorem exists_posMatrixHarmonicPotential_bounds (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    ∃ c > 0, ∃ A > 0,
      ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)), ∀ a ≥ 0,
        max c⁻¹ (a - A) ≤ posMatrixHarmonicPotential ν mat x a ∧
          posMatrixHarmonicPotential ν mat x a ≤ c * (1 + a) :=
  (pham_posMatrixHarmonicPotential_growth ν hmat hH).1

/-- Strict positivity $V_{\nu, M}(x, a) > 0$ for all $x \in \Delta_{p-1}$ and $a \ge 0$. -/
@[megatheorem_corollary]
theorem posMatrixHarmonicPotential_pos (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {a : ℝ} (ha : 0 ≤ a) : 0 < posMatrixHarmonicPotential ν mat x a := by
  obtain ⟨c, hc, _, _, hbd⟩ := exists_posMatrixHarmonicPotential_bounds hmat hH
  exact lt_of_lt_of_le (inv_pos.2 hc) ((le_max_left _ _).trans (hbd x hx a ha).1)

/-- Asymptotic linearity $V_{\nu, M}(x, a) / a \to 1$ as $a \to +\infty$. -/
@[megatheorem_corollary]
theorem tendsto_posMatrixHarmonicPotential_div_atTop (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    Tendsto (fun a ↦ posMatrixHarmonicPotential ν mat x a / a) atTop (𝓝 1) :=
  (pham_posMatrixHarmonicPotential_growth ν hmat hH).2 x hx

/-- Survival-tail asymptotic equivalence
$p_n(x, a) \sim \frac{2}{\sigma(\nu, M)\sqrt{2\pi n}} V_{\nu, M}(x, a)$. -/
@[megatheorem_corollary]
theorem isEquivalent_posMatrixSurvivalProb (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {a : ℝ} (ha : 0 ≤ a) :
    (fun n : ℕ ↦ posMatrixSurvivalProb ν mat x a n) ~[atTop]
      (fun n : ℕ ↦
        (2 / (posMatrixWalkStdDev ν mat * Real.sqrt (2 * Real.pi * n))) *
          posMatrixHarmonicPotential ν mat x a) :=
  (pham_posMatrixSurvivalProb_asymptotics ν hmat hH).1 x hx a ha

/-- Uniform harmonic-potential upper bound $\sqrt{n}\,p_n(x, a) \le c\,V_{\nu, M}(x, a)$. -/
@[megatheorem_corollary]
theorem exists_sqrt_mul_posMatrixSurvivalProb_le (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    ∃ c > 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ a ≥ 0, ∀ n : ℕ, 1 ≤ n →
        Real.sqrt n * posMatrixSurvivalProb ν mat x a n ≤
          c * posMatrixHarmonicPotential ν mat x a :=
  (pham_posMatrixSurvivalProb_asymptotics ν hmat hH).2

/-- Uniform linear survival upper bound $p_n(x, a) \le C (1 + a) / \sqrt{n}$. -/
@[megatheorem_corollary]
theorem exists_posMatrixSurvivalProb_le_div_sqrt (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    ∃ C > 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ a ≥ 0, ∀ n : ℕ, 1 ≤ n →
        posMatrixSurvivalProb ν mat x a n ≤ C * (1 + a) / Real.sqrt n := by
  obtain ⟨c₁, hc₁, hbd₁⟩ := exists_sqrt_mul_posMatrixSurvivalProb_le hmat hH
  obtain ⟨c₂, hc₂, _, _, hbd₂⟩ := exists_posMatrixHarmonicPotential_bounds hmat hH
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun x hx a ha n hn ↦ ?_⟩
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  rw [le_div_iff₀ hsq, mul_comm _ (Real.sqrt n)]
  exact (hbd₁ x hx a ha n hn).trans
    ((mul_le_mul_of_nonneg_left (hbd₂ x hx a ha).2 hc₁.le).trans_eq (by ring))

/-- Right dual survival upper bound $\sqrt{n}\,p_n^+(x, -b) \le c(1 + b)$. -/
@[megatheorem_corollary]
theorem exists_sqrt_mul_posMatrixDualSurvivalProb_le (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    ∃ c > 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ b ≥ 0, ∀ n : ℕ, 1 ≤ n →
        Real.sqrt n * posMatrixDualSurvivalProb ν mat x (-b) n ≤ c * (1 + b) :=
  (pham_posMatrixDualSurvivalProb_bounds ν hmat hH).1

/-- Left dual survival upper bound $\sqrt{n}\,p_n^{\prime +}(x, -b) \le c(1 + b)$. -/
@[megatheorem_corollary]
theorem exists_sqrt_mul_posMatrixLeftDualSurvivalProb_le (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    ∃ c > 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ b ≥ 0, ∀ n : ℕ, 1 ≤ n →
        Real.sqrt n * posMatrixLeftDualSurvivalProb ν mat x (-b) n ≤ c * (1 + b) :=
  (pham_posMatrixDualSurvivalProb_bounds ν hmat hH).2

/-- Conditioned Rayleigh limit for $t > 0$. -/
@[megatheorem_corollary]
theorem tendsto_condPosMatrixWalk_rayleighCDF (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun n : ℕ ↦
        (iidSeqMeasure ν).real
          ({e | posMatrixWalk mat x a n e / Real.sqrt n ≤ t} ∩
            posMatrixSurvivalEvent mat x a n) /
          posMatrixSurvivalProb ν mat x a n)
      atTop (𝓝 (rayleighCDF (t / posMatrixWalkStdDev ν mat))) :=
  pham_condPosMatrixWalk_rayleigh_limit ν hmat hH x hx a ha t ht

/-- Conditioned Rayleigh limit for all $t \ge 0$. -/
@[megatheorem_corollary]
theorem tendsto_condPosMatrixWalk_rayleighCDF_of_nonneg (hmat : Measurable mat) {δ : ℝ}
    (hH : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun n : ℕ ↦
        (iidSeqMeasure ν).real
          ({e | posMatrixWalk mat x a n e / Real.sqrt n ≤ t} ∩
            posMatrixSurvivalEvent mat x a n) /
          posMatrixSurvivalProb ν mat x a n)
      atTop (𝓝 (rayleighCDF (t / posMatrixWalkStdDev ν mat))) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simpa only [zero_div] using tendsto_condPosMatrixWalk_rayleighCDF_zero ν mat x a
  · exact tendsto_condPosMatrixWalk_rayleighCDF hmat hH hx ha hpos

end Corollaries

/-! ### Non-Vacuity Benchmark and Hypothesis Sharpness (Standard Lean Axioms) -/

/-- **Non-vacuity benchmark (under standard Lean axioms)**: there exist a probability measure on
`Bool` and a measurable matrix family $M : \mathrm{Bool} \to \mathbb{R}^{2 \times 2}$ satisfying
hypotheses (H1)--(H5) with $\delta = 1/2$, asymptotic variance and standard deviation
$\sigma^2(\nu, M) = \sigma(\nu, M) = 1$, and harmonic potential $V_{\nu, M}(x, 0) = 1/2$ and
$V_{\nu, M}(x, m) = m$ for all $x \in \Delta_1$ and integers $m \ge 1$. -/
theorem exists_criticalPosMatrixWalk_benchmark :
    ∃ (ν : Measure Bool) (_ : IsProbabilityMeasure ν) (mat : Bool → Matrix (Fin 2) (Fin 2) ℝ),
      Measurable mat ∧
      IsCriticalStronglyIrreduciblePosMatrixWalk ν mat (1 / 2) ∧
      posMatrixWalkVariance ν mat = 1 ∧
      posMatrixWalkStdDev ν mat = 1 ∧
      ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)),
        posMatrixHarmonicPotential ν mat x 0 = 1 / 2 ∧
        ∀ m : ℕ, 1 ≤ m → posMatrixHarmonicPotential ν mat x (m : ℝ) = m :=
  ⟨balMeasure, isProbabilityMeasure_balMeasure, balMatrix, measurable_balMatrix,
    isCriticalStronglyIrreduciblePosMatrixWalk_bal, posMatrixWalkVariance_bal_eq_one,
    posMatrixWalkStdDev_bal_eq_one, fun _ hx ↦
      ⟨posMatrixHarmonicPotential_bal_zero_eq_half hx, fun _ hm ↦
        posMatrixHarmonicPotential_bal_natCast hx hm⟩⟩

/-- **Sharpness of criticality (H4) (under standard Lean axioms)**: there exist a probability
measure on `Unit`, a measurable matrix family $M : \mathrm{Unit} \to \mathbb{R}^{2 \times 2}$,
and $\delta > 0$ satisfying (H1), (H2), (H3), and (H5) for which criticality (H4) fails and
$p_n(x, 0)$ does not admit any $O(n^{-1/2})$ upper bound. -/
theorem exists_nonCriticalPosMatrixWalk_not_survival_div_sqrt :
    ∃ (ν : Measure Unit) (_ : IsProbabilityMeasure ν) (mat : Unit → Matrix (Fin 2) (Fin 2) ℝ)
      (δ : ℝ),
      Measurable mat ∧
      HasPosMatrixLogMoment ν mat δ ∧
      IsStronglyIrreduciblePosMatrixLaw ν mat ∧
      IsUniformlyBoundedPosMatrixLaw ν mat δ ∧
      HasUniformPosMatrixExpansion ν mat δ ∧
      ¬ IsCriticalPosMatrixLaw ν mat ∧
      ¬ ∃ C > 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)),
        ∀ n : ℕ, 1 ≤ n → posMatrixSurvivalProb ν mat x 0 n ≤ C / Real.sqrt n :=
  let h := sharpness_supercritical_allOnes
  ⟨Measure.dirac (), inferInstance, constAllOnesMatrix, Real.log 2, measurable_of_finite _,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- **Sharpness of strong irreducibility (H2) and uniform expansion (H5) (under standard Lean
axioms)**: there exist a probability measure on `Unit`, a measurable matrix family
$M : \mathrm{Unit} \to \mathbb{R}^{2 \times 2}$, and $\delta > 0$ satisfying (H1), (H3), and (H4)
for which both (H2) and (H5) fail, $\sigma(\nu, M) = 0$, $V_{\nu, M}(x, 0) = 0$, and
$p_n^+(x, -1) = 1$ for all $x \in \Delta_1$ and $n \ge 1$. -/
theorem exists_reduciblePosMatrixWalk_not_stdDev_pos :
    ∃ (ν : Measure Unit) (_ : IsProbabilityMeasure ν) (mat : Unit → Matrix (Fin 2) (Fin 2) ℝ)
      (δ : ℝ),
      Measurable mat ∧
      HasPosMatrixLogMoment ν mat δ ∧
      IsUniformlyBoundedPosMatrixLaw ν mat δ ∧
      IsCriticalPosMatrixLaw ν mat ∧
      ¬ IsStronglyIrreduciblePosMatrixLaw ν mat ∧
      (∀ δ' : ℝ, ¬ HasUniformPosMatrixExpansion ν mat δ') ∧
      posMatrixWalkStdDev ν mat = 0 ∧
      ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)),
        posMatrixHarmonicPotential ν mat x 0 = 0 ∧
        ∀ n : ℕ, 1 ≤ n → posMatrixDualSurvivalProb ν mat x (-1) n = 1 :=
  let h := sharpness_degenerate_rankOneHalf
  ⟨Measure.dirac (), inferInstance, constHalfMatrix, 1, measurable_of_finite _,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun x hx ↦
      ⟨(h.2.2.2.2.2.2 x hx).1, fun n hn ↦ ((h.2.2.2.2.2.2 x hx).2 n hn).1⟩⟩

end PaperLib.ProbabilityTheory
