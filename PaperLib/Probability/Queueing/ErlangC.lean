module

public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.Queueing.InfiniteServer
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.Linear
import TauCeti.Probability.Kernel.Invariance

/-!
# The Continuous-Time $M/M/n$ (Erlang-C) Queueing System

Canonical continuous-time $M/M/n$ (Erlang-C) multiserver queueing process on $\mathbb{N}$ with
arrival rate $\lambda$, per-server service rate $\mu$, and $n$ servers: state-dependent departure
rate and infinitesimal generator, Erlang-C stationary law with Poisson dominance and stability
sharpness, uniformized discrete kernel and exact continuous-time Markov semigroup with
Radon–Nikodym density duality, and $L^2(\nu)$ Dirichlet form and energy dissipation identities.

## Main declarations

* `ProbabilityTheory.mmnDeathRate`, `ProbabilityTheory.mmnGenerator`: departure rate and
  infinitesimal generator, agreeing with `ProbabilityTheory.mmInfGenerator` for $q \le n$.
* `ProbabilityTheory.mmnStationaryWeight`, `ProbabilityTheory.mmnNormConst`,
  `ProbabilityTheory.mmnStationaryPMF`, `ProbabilityTheory.mmnStationaryMeasure`: Erlang-C
  stationary weights, normalizing constant, PMF, and probability measure.
* `ProbabilityTheory.mmnUnifRate`, `ProbabilityTheory.mmnUnifKernel`,
  `ProbabilityTheory.mmnKernel`: uniformized discrete Markov kernel and exact continuous-time
  transition kernel satisfying `ProbabilityTheory.IsMarkovSemigroup`.
* `ProbabilityTheory.mmnSemigroup`, `ProbabilityTheory.mmnDist`,
  `ProbabilityTheory.mmnDist_rnDeriv_eq_mmnSemigroup`: Markov semigroup, forward law evolution,
  and Radon–Nikodym density duality.
* `ProbabilityTheory.mmnDirichletForm`, `ProbabilityTheory.mmnDirichletForm_eq_neg_inner`,
  `ProbabilityTheory.hasDerivAt_integral_sq_mmnSemigroup`,
  `ProbabilityTheory.hasDerivAt_variance_mmnSemigroup`,
  `ProbabilityTheory.hasDerivAt_mmnDirichletForm_mmnSemigroup`: Dirichlet form and exact $L^2(\nu)$
  energy, variance, and Dirichlet-form dissipation derivatives.
-/

public section

open Finset Filter MeasureTheory Real
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Departure Rates and Infinitesimal Generator -/

section RatesAndGenerator

/-- State-dependent departure rate $\min(q, n)\,\mu$ of an $M/M/n$ queue at state $q$. -/
@[expose] def mmnDeathRate (n : ℕ) (mu : ℝ) (q : ℕ) : ℝ := (min q n : ℝ) * mu

@[simp, grind =] lemma mmnDeathRate_apply (n : ℕ) (mu : ℝ) (q : ℕ) :
    mmnDeathRate n mu q = (min q n : ℝ) * mu := rfl

@[grind =] lemma mmnDeathRate_zero_right (n : ℕ) (mu : ℝ) : mmnDeathRate n mu 0 = 0 := by simp

lemma mmnDeathRate_of_le {n q : ℕ} (hq : q ≤ n) (mu : ℝ) : mmnDeathRate n mu q = (q : ℝ) * mu := by
  rw [mmnDeathRate_apply, min_eq_left (Nat.cast_le.mpr hq)]

lemma mmnDeathRate_of_ge {n q : ℕ} (hq : n ≤ q) (mu : ℝ) : mmnDeathRate n mu q = (n : ℝ) * mu := by
  rw [mmnDeathRate_apply, min_eq_right (Nat.cast_le.mpr hq)]

lemma mmnDeathRate_nonneg (n : ℕ) {mu : ℝ} (hmu : 0 ≤ mu) (q : ℕ) : 0 ≤ mmnDeathRate n mu q :=
  mul_nonneg (le_min (Nat.cast_nonneg q) (Nat.cast_nonneg n)) hmu

lemma mmnDeathRate_pos {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) {mu : ℝ} (hmu : 0 < mu) :
    0 < mmnDeathRate n mu q :=
  mul_pos (lt_min (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hn)) hmu

lemma mmnDeathRate_le (n : ℕ) {mu : ℝ} (hmu : 0 ≤ mu) (q : ℕ) :
    mmnDeathRate n mu q ≤ (n : ℝ) * mu := mul_le_mul_of_nonneg_right (min_le_right _ _) hmu

/-- Infinitesimal generator $\mathcal{L}_{n,\lambda,\mu}$ of the $M/M/n$ queue on $\mathbb{N}$. -/
@[expose] def mmnGenerator (n : ℕ) (lam mu : ℝ) (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  lam * (f (q + 1) - f q) + mmnDeathRate n mu q * (f (q - 1) - f q)

@[simp, grind =] lemma mmnGenerator_apply (n : ℕ) (lam mu : ℝ) (f : ℕ → ℝ) (q : ℕ) :
    mmnGenerator n lam mu f q =
      lam * (f (q + 1) - f q) + mmnDeathRate n mu q * (f (q - 1) - f q) := rfl

lemma mmnGenerator_zero (n : ℕ) (lam mu : ℝ) (q : ℕ) : mmnGenerator n lam mu 0 q = 0 := by simp

/-- The $M/M/n$ generator vanishes on every constant observable. -/
theorem mmnGenerator_const (n : ℕ) (lam mu c : ℝ) (q : ℕ) :
    mmnGenerator n lam mu (fun _ ↦ c) q = 0 := by simp

lemma mmnGenerator_add (n : ℕ) (lam mu : ℝ) (f g : ℕ → ℝ) (q : ℕ) :
    mmnGenerator n lam mu (f + g) q = mmnGenerator n lam mu f q + mmnGenerator n lam mu g q := by
  simp only [mmnGenerator_apply, Pi.add_apply]; ring

lemma mmnGenerator_sub (n : ℕ) (lam mu : ℝ) (f g : ℕ → ℝ) (q : ℕ) :
    mmnGenerator n lam mu (f - g) q = mmnGenerator n lam mu f q - mmnGenerator n lam mu g q := by
  simp only [mmnGenerator_apply, Pi.sub_apply]; ring

lemma mmnGenerator_neg (n : ℕ) (lam mu : ℝ) (f : ℕ → ℝ) (q : ℕ) :
    mmnGenerator n lam mu (-f) q = -mmnGenerator n lam mu f q := by
  simp only [mmnGenerator_apply, Pi.neg_apply]; ring

lemma mmnGenerator_smul (n : ℕ) (lam mu c : ℝ) (f : ℕ → ℝ) (q : ℕ) :
    mmnGenerator n lam mu (c • f) q = c * mmnGenerator n lam mu f q := by
  simp only [mmnGenerator_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma mmnGenerator_add_const (n : ℕ) (lam mu c : ℝ) (f : ℕ → ℝ) (q : ℕ) :
    mmnGenerator n lam mu (fun k ↦ f k + c) q = mmnGenerator n lam mu f q := by
  simp only [mmnGenerator_apply]; ring

lemma mmnGenerator_sub_const (n : ℕ) (lam mu c : ℝ) (f : ℕ → ℝ) (q : ℕ) :
    mmnGenerator n lam mu (fun k ↦ f k - c) q = mmnGenerator n lam mu f q := by
  simp only [mmnGenerator_apply]; ring

/-- Below or at capacity ($q \le n$), `ProbabilityTheory.mmnGenerator` coincides with
`ProbabilityTheory.mmInfGenerator`. -/
theorem mmnGenerator_eq_mmInfGenerator_of_le {n q : ℕ} (hq : q ≤ n) (lam mu : ℝ) (f : ℕ → ℝ) :
    mmnGenerator n lam mu f q = mmInfGenerator lam mu f q := by
  rw [mmnGenerator_apply, mmnDeathRate_of_le hq, mmInfGenerator_apply]

end RatesAndGenerator

/-! ### 2. Erlang-C Stationary Distribution -/

section StationaryDistribution

/-- Unnormalized Erlang-C stationary weight $w_{n,\lambda,\mu}(q)$ of state $q \in \mathbb{N}$. -/
@[expose] noncomputable def mmnStationaryWeight (n : ℕ) (lam mu : ℝ) (q : ℕ) : ℝ :=
  if q < n then (lam / mu) ^ q / (q.factorial : ℝ)
  else ((lam / mu) ^ n / (n.factorial : ℝ)) * (lam / ((n : ℝ) * mu)) ^ (q - n)

lemma mmnStationaryWeight_def (n : ℕ) (lam mu : ℝ) (q : ℕ) :
    mmnStationaryWeight n lam mu q =
      if q < n then (lam / mu) ^ q / (q.factorial : ℝ)
      else ((lam / mu) ^ n / (n.factorial : ℝ)) * (lam / ((n : ℝ) * mu)) ^ (q - n) := rfl

lemma mmnStationaryWeight_of_lt {n q : ℕ} (hq : q < n) (lam mu : ℝ) :
    mmnStationaryWeight n lam mu q = (lam / mu) ^ q / (q.factorial : ℝ) := by
  simp only [mmnStationaryWeight_def, hq, ↓reduceIte]

lemma mmnStationaryWeight_of_ge {n q : ℕ} (hq : n ≤ q) (lam mu : ℝ) :
    mmnStationaryWeight n lam mu q =
      ((lam / mu) ^ n / (n.factorial : ℝ)) * (lam / ((n : ℝ) * mu)) ^ (q - n) := by
  simp only [mmnStationaryWeight_def, not_lt.mpr hq, ↓reduceIte]

lemma mmnStationaryWeight_of_le {n q : ℕ} (hq : q ≤ n) (lam mu : ℝ) :
    mmnStationaryWeight n lam mu q = (lam / mu) ^ q / (q.factorial : ℝ) := by
  rcases hq.lt_or_eq with hlt | rfl
  · exact mmnStationaryWeight_of_lt hlt lam mu
  · simp [mmnStationaryWeight_of_ge le_rfl]

lemma mmnStationaryWeight_pos {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (q : ℕ) : 0 < mmnStationaryWeight n lam mu q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hq : q < n
  · rw [mmnStationaryWeight_of_lt hq]; positivity
  · rw [mmnStationaryWeight_of_ge (not_lt.mp hq)]; positivity

/-- Detailed balance for the unnormalized Erlang-C weights:
$w(q)\,\lambda = w(q + 1)\,\min(q + 1, n)\,\mu$. -/
theorem mmnStationaryWeight_detailed_balance {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hmu : 0 < mu) (q : ℕ) :
    mmnStationaryWeight n lam mu q * lam =
      mmnStationaryWeight n lam mu (q + 1) * mmnDeathRate n mu (q + 1) := by
  have hmu0 : mu ≠ 0 := hmu.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  by_cases hq : q < n
  · rw [mmnStationaryWeight_of_lt hq, mmnStationaryWeight_of_le (Nat.succ_le_of_lt hq),
      mmnDeathRate_of_le (Nat.succ_le_of_lt hq), pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hfac : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  · have hnq : n ≤ q := not_lt.mp hq
    rw [mmnStationaryWeight_of_ge hnq, mmnStationaryWeight_of_ge (hnq.trans (Nat.le_succ q)),
      mmnDeathRate_of_ge (hnq.trans (Nat.le_succ q)), Nat.succ_sub hnq, pow_succ]; field_simp

/-- Normalizing constant $Z_{n,\lambda,\mu} = \sum_{q=0}^\infty w_{n,\lambda,\mu}(q)$. -/
@[expose] noncomputable def mmnNormConst (n : ℕ) (lam mu : ℝ) : ℝ :=
  ∑' q : ℕ, mmnStationaryWeight n lam mu q

lemma mmnNormConst_def (n : ℕ) (lam mu : ℝ) :
    mmnNormConst n lam mu = ∑' q : ℕ, mmnStationaryWeight n lam mu q := rfl

/-- The Erlang-C stationary probability mass function $\pi_{n,\lambda,\mu}(q)$. -/
@[expose] noncomputable def mmnStationaryPMF (n : ℕ) (lam mu : ℝ) (q : ℕ) : ℝ :=
  mmnStationaryWeight n lam mu q / mmnNormConst n lam mu

lemma mmnStationaryPMF_def (n : ℕ) (lam mu : ℝ) (q : ℕ) :
    mmnStationaryPMF n lam mu q = mmnStationaryWeight n lam mu q / mmnNormConst n lam mu := rfl

/-- Detailed balance for the Erlang-C stationary PMF. -/
theorem mmnStationaryPMF_detailed_balance {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hmu : 0 < mu) (q : ℕ) :
    mmnStationaryPMF n lam mu q * lam =
      mmnStationaryPMF n lam mu (q + 1) * mmnDeathRate n mu (q + 1) := by
  rw [mmnStationaryPMF_def, mmnStationaryPMF_def, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mmnStationaryWeight_detailed_balance hn hmu q]

/-- The Erlang-C stationary probability measure $\nu_{n,\lambda,\mu}$ on $\mathbb{N}$. -/
@[expose] noncomputable def mmnStationaryMeasure (n : ℕ) (lam mu : ℝ) : Measure ℕ :=
  Measure.sum fun q : ℕ ↦ ENNReal.ofReal (mmnStationaryPMF n lam mu q) • Measure.dirac q

@[simp] lemma mmnStationaryMeasure_apply_singleton (n : ℕ) (lam mu : ℝ) (q : ℕ) :
    mmnStationaryMeasure n lam mu {q} = ENNReal.ofReal (mmnStationaryPMF n lam mu q) := by
  rw [mmnStationaryMeasure, Measure.sum_apply _ (measurableSet_singleton q), tsum_eq_single q]
  · simp
  · intro r hr; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hr)]

private lemma factorial_mul_pow_le_factorial_add (n k : ℕ) :
    n.factorial * n ^ k ≤ (n + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (n + k + 1)]
    exact Nat.mul_le_mul ih (by omega)

section StableStationary

variable {n : ℕ} {lam mu : ℝ} (hn : 1 ≤ n) (hlam : 0 < lam) (hmu : 0 < mu)
  (hstab : lam < (n : ℝ) * mu)
include hn hlam hmu hstab

/-- Under $\lambda < n\mu$, the Erlang-C stationary weights are summable. -/
theorem summable_mmnStationaryWeight : Summable (mmnStationaryWeight n lam mu) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← summable_nat_add_iff n, show (fun k : ℕ ↦ mmnStationaryWeight n lam mu (k + n)) =
      fun k : ℕ ↦ ((lam / mu) ^ n / (n.factorial : ℝ)) * (lam / ((n : ℝ) * mu)) ^ k by
    ext k; rw [mmnStationaryWeight_of_ge (Nat.le_add_left n k), Nat.add_sub_cancel]]
  exact (summable_geometric_of_lt_one (div_nonneg hlam.le (mul_pos hn_pos hmu).le)
    ((div_lt_one (mul_pos hn_pos hmu)).mpr hstab)).mul_left _

/-- Closed-form Erlang-C normalizing constant $Z_{n,\lambda,\mu}$. -/
theorem mmnNormConst_eq :
    mmnNormConst n lam mu =
      (∑ q ∈ Finset.range n, (lam / mu) ^ q / (q.factorial : ℝ)) +
        ((lam / mu) ^ n / (n.factorial : ℝ)) / (1 - lam / ((n : ℝ) * mu)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mmnNormConst_def, ← (summable_mmnStationaryWeight hn hlam hmu hstab).sum_add_tsum_nat_add n]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun q hq ↦ mmnStationaryWeight_of_lt (Finset.mem_range.mp hq) lam mu) ?_
  rw [show (fun k : ℕ ↦ mmnStationaryWeight n lam mu (k + n)) =
      fun k : ℕ ↦ ((lam / mu) ^ n / (n.factorial : ℝ)) * (lam / ((n : ℝ) * mu)) ^ k by
    ext k; rw [mmnStationaryWeight_of_ge (Nat.le_add_left n k), Nat.add_sub_cancel],
    tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hlam.le (mul_pos hn_pos hmu).le)
      ((div_lt_one (mul_pos hn_pos hmu)).mpr hstab), ← div_eq_mul_inv]

/-- Under $\lambda < n\mu$, the Erlang-C normalizing constant is strictly positive. -/
theorem mmnNormConst_pos : 0 < mmnNormConst n lam mu :=
  (mmnStationaryWeight_pos hn hlam hmu 0).trans_le <|
    (summable_mmnStationaryWeight hn hlam hmu hstab).le_tsum 0 fun q _ ↦
      (mmnStationaryWeight_pos hn hlam hmu q).le

/-- The Erlang-C normalizing constant dominates $\exp(\lambda / \mu)$. -/
theorem exp_le_mmnNormConst : Real.exp (lam / mu) ≤ mmnNormConst n lam mu := by
  rw [show Real.exp (lam / mu) = ∑' q : ℕ, (lam / mu) ^ q / (q.factorial : ℝ) by
    rw [Real.exp_eq_exp_ℝ, (NormedSpace.expSeries_div_hasSum_exp (lam / mu)).tsum_eq],
    mmnNormConst_def]
  refine (Real.summable_pow_div_factorial (lam / mu)).tsum_le_tsum (fun q ↦ ?_)
    (summable_mmnStationaryWeight hn hlam hmu hstab)
  by_cases hq : q < n
  · rw [mmnStationaryWeight_of_lt hq]
  · have hnq : n ≤ q := not_lt.mp hq
    rw [mmnStationaryWeight_of_ge hnq]
    set k := q - n; have hqk : q = n + k := (Nat.add_sub_of_le hnq).symm
    have hfac : ((n.factorial : ℝ) * (n : ℝ) ^ k) ≤ (q.factorial : ℝ) := by
      have hnat := factorial_mul_pow_le_factorial_add n k; rw [← hqk] at hnat; exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine (div_le_div_of_nonneg_left (pow_nonneg (div_nonneg hlam.le hmu.le) q)
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hn_pos k)) hfac).trans_eq ?_
    rw [hqk, pow_add, show lam / ((n : ℝ) * mu) = (lam / mu) / (n : ℝ) by ring, div_pow]; ring

lemma mmnStationaryPMF_pos (q : ℕ) : 0 < mmnStationaryPMF n lam mu q :=
  div_pos (mmnStationaryWeight_pos hn hlam hmu q) (mmnNormConst_pos hn hlam hmu hstab)

/-- The Erlang-C stationary PMF sums to $1$ over $\mathbb{N}$. -/
theorem hasSum_mmnStationaryPMF : HasSum (mmnStationaryPMF n lam mu) 1 := by
  have hsum := ((summable_mmnStationaryWeight hn hlam hmu hstab).hasSum).div_const
    (mmnNormConst n lam mu)
  rwa [← mmnNormConst_def, div_self (mmnNormConst_pos hn hlam hmu hstab).ne'] at hsum

/-- Total mass identity $\sum_{q=0}^\infty \pi_{n,\lambda,\mu}(q) = 1$. -/
theorem tsum_mmnStationaryPMF : ∑' q : ℕ, mmnStationaryPMF n lam mu q = 1 :=
  (hasSum_mmnStationaryPMF hn hlam hmu hstab).tsum_eq

/-- Below or at capacity ($q \le n$), the Erlang-C stationary PMF is bounded above by the
$\mathrm{Poisson}(\lambda/\mu)$ probability mass. -/
theorem mmnStationaryPMF_le_poisson {q : ℕ} (hq : q ≤ n) :
    mmnStationaryPMF n lam mu q ≤
      Real.exp (-(lam / mu)) * (lam / mu) ^ q / (q.factorial : ℝ) := by
  rw [mmnStationaryPMF_def, mmnStationaryWeight_of_le hq]
  refine (div_le_div_of_nonneg_left
    (div_nonneg (pow_nonneg (div_nonneg hlam.le hmu.le) q) (Nat.cast_nonneg q.factorial))
    (Real.exp_pos (lam / mu)) (exp_le_mmnNormConst hn hlam hmu hstab)).trans_eq ?_
  rw [Real.exp_neg]; ring

lemma mmnStationaryMeasure_real_singleton (q : ℕ) :
    (mmnStationaryMeasure n lam mu).real {q} = mmnStationaryPMF n lam mu q := by
  rw [Measure.real, mmnStationaryMeasure_apply_singleton,
    ENNReal.toReal_ofReal (mmnStationaryPMF_pos hn hlam hmu hstab q).le]

lemma mmnStationaryMeasure_singleton_pos (q : ℕ) : 0 < mmnStationaryMeasure n lam mu {q} := by
  rw [mmnStationaryMeasure_apply_singleton]
  exact ENNReal.ofReal_pos.mpr (mmnStationaryPMF_pos hn hlam hmu hstab q)

/-- Under $\lambda < n\mu$, `ProbabilityTheory.mmnStationaryMeasure` is a probability measure. -/
theorem isProbabilityMeasure_mmnStationaryMeasure :
    IsProbabilityMeasure (mmnStationaryMeasure n lam mu) := by
  refine ⟨?_⟩
  rw [mmnStationaryMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun q ↦ (mmnStationaryPMF_pos hn hlam hmu hstab q).le)
    (hasSum_mmnStationaryPMF hn hlam hmu hstab).summable,
    tsum_mmnStationaryPMF hn hlam hmu hstab, ENNReal.ofReal_one]

end StableStationary

/-- For a single server ($n = 1$), the Erlang-C stationary PMF reduces to the $M/M/1$ geometric
distribution $\pi_{1,\lambda,\mu}(q) = (1 - \lambda/\mu)(\lambda/\mu)^q$. -/
theorem mmnStationaryPMF_one_eq {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hstab : lam < mu) (q : ℕ) :
    mmnStationaryPMF 1 lam mu q = (1 - lam / mu) * (lam / mu) ^ q := by
  have h1ρ : 1 - lam / mu ≠ 0 := (sub_pos.mpr ((div_lt_one hmu).mpr hstab)).ne'
  have hZ : mmnNormConst 1 lam mu = 1 / (1 - lam / mu) := by
    rw [mmnNormConst_eq le_rfl hlam hmu (by simpa using hstab)]
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one, one_mul]; field_simp; ring
  rw [mmnStationaryPMF_def, hZ, div_div_eq_mul_div, div_one, mul_comm]; congr 1
  cases q with
  | zero => simp [mmnStationaryWeight_of_lt]
  | succ k => rw [mmnStationaryWeight_of_ge (Nat.succ_le_succ (Nat.zero_le k))]; simp [pow_succ']

/-- Sharpness of $\lambda < n\mu$: if $\lambda \ge n\mu$ with $n \ge 1$ and $\lambda, \mu > 0$,
then `ProbabilityTheory.mmnStationaryWeight` is not summable. -/
theorem not_summable_mmnStationaryWeight_of_le {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hge : (n : ℝ) * mu ≤ lam) :
    ¬ Summable (mmnStationaryWeight n lam mu) := by
  intro hsum
  have hr_ge : 1 ≤ lam / ((n : ℝ) * mu) := (one_le_div (mul_pos (Nat.cast_pos.mpr hn) hmu)).mpr hge
  have hc_pos : 0 < (lam / mu) ^ n / (n.factorial : ℝ) := by positivity
  exact not_lt_of_ge (ge_of_tendsto (((summable_nat_add_iff n).mpr hsum).tendsto_atTop_zero)
    (Eventually.of_forall fun k ↦ by
      rw [mmnStationaryWeight_of_ge (Nat.le_add_left n k), Nat.add_sub_cancel]
      exact le_mul_of_one_le_right hc_pos.le (one_le_pow₀ hr_ge))) hc_pos

end StationaryDistribution

/-! ### 3. Uniformized Discrete Kernel and Continuous-Time Transition Semigroup -/

section UniformizedAndContinuousKernel

/-- Uniformization rate $\Lambda = \lambda + n\mu$ of the $M/M/n$ queue. -/
@[expose] def mmnUnifRate (n : ℕ) (lam mu : ℝ) : ℝ := lam + (n : ℝ) * mu

@[simp, grind =] lemma mmnUnifRate_apply (n : ℕ) (lam mu : ℝ) :
    mmnUnifRate n lam mu = lam + (n : ℝ) * mu := rfl

lemma mmnUnifRate_pos (n : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) :
    0 < mmnUnifRate n lam mu :=
  add_pos_of_pos_of_nonneg hlam (mul_nonneg (Nat.cast_nonneg n) hmu)

/-- Uniformized one-step transition kernel $K_{n,\lambda,\mu}$ of the $M/M/n$ queue. -/
@[expose] noncomputable def mmnUnifKernel (n : ℕ) (lam mu : ℝ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun q ↦
    ENNReal.ofReal (lam / mmnUnifRate n lam mu) • Measure.dirac (q + 1) +
    ENNReal.ofReal (mmnDeathRate n mu q / mmnUnifRate n lam mu) • Measure.dirac (q - 1) +
    ENNReal.ofReal (1 - (lam + mmnDeathRate n mu q) / mmnUnifRate n lam mu) • Measure.dirac q

lemma mmnUnifKernel_apply (n : ℕ) (lam mu : ℝ) (q : ℕ) :
    mmnUnifKernel n lam mu q =
      ENNReal.ofReal (lam / mmnUnifRate n lam mu) • Measure.dirac (q + 1) +
      ENNReal.ofReal (mmnDeathRate n mu q / mmnUnifRate n lam mu) • Measure.dirac (q - 1) +
      ENNReal.ofReal (1 - (lam + mmnDeathRate n mu q) / mmnUnifRate n lam mu) •
        Measure.dirac q := rfl

private lemma mmnUnifKernel_self_prob_nonneg (n : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (q : ℕ) :
    0 ≤ 1 - (lam + mmnDeathRate n mu q) / mmnUnifRate n lam mu := by
  rw [sub_nonneg, div_le_one (mmnUnifRate_pos n hlam hmu), mmnUnifRate_apply]
  linarith [mmnDeathRate_le n hmu q]

/-- For $\lambda > 0$ and $\mu \ge 0$, `ProbabilityTheory.mmnUnifKernel` is a Markov kernel. -/
theorem isMarkovKernel_mmnUnifKernel (n : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) :
    IsMarkovKernel (mmnUnifKernel n lam mu) := by
  refine ⟨fun q ↦ ⟨?_⟩⟩
  have hΛ := mmnUnifRate_pos n hlam hmu
  have h1 : 0 ≤ lam / mmnUnifRate n lam mu := div_nonneg hlam.le hΛ.le
  have h2 : 0 ≤ mmnDeathRate n mu q / mmnUnifRate n lam mu :=
    div_nonneg (mmnDeathRate_nonneg n hmu q) hΛ.le
  rw [mmnUnifKernel_apply]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add h1 h2,
    ← ENNReal.ofReal_add (add_nonneg h1 h2) (mmnUnifKernel_self_prob_nonneg n hlam hmu q),
    show lam / mmnUnifRate n lam mu + mmnDeathRate n mu q / mmnUnifRate n lam mu +
      (1 - (lam + mmnDeathRate n mu q) / mmnUnifRate n lam mu) = 1 by ring, ENNReal.ofReal_one]

/-- Single-step expectation identity $(P_K f)(q) = f(q) + \Lambda^{-1}(\mathcal{L} f)(q)$. -/
theorem markovStepOp_mmnUnifKernel (n : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (f : ℕ → ℝ) (q : ℕ) :
    markovStepOp (mmnUnifKernel n lam mu) f q =
      f q + (mmnUnifRate n lam mu)⁻¹ * mmnGenerator n lam mu f q := by
  have hΛ := mmnUnifRate_pos n hlam hmu
  have hi : ∀ (c : ℝ) (r : ℕ), Integrable f (ENNReal.ofReal c • Measure.dirac r) := fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [markovStepOp_apply, mmnUnifKernel_apply,
    integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg hlam.le hΛ.le),
    ENNReal.toReal_ofReal (div_nonneg (mmnDeathRate_nonneg n hmu q) hΛ.le),
    ENNReal.toReal_ofReal (mmnUnifKernel_self_prob_nonneg n hlam hmu q),
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mmnGenerator_apply]
  have hΛ0 : mmnUnifRate n lam mu ≠ 0 := hΛ.ne'; field_simp; ring

/-- Rescaling the uniformized difference generator by $\Lambda$ recovers
`ProbabilityTheory.mmnGenerator`. -/
theorem mmnUnifRate_mul_markovDiffGenerator (n : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (f : ℕ → ℝ) (q : ℕ) :
    mmnUnifRate n lam mu * markovDiffGenerator (mmnUnifKernel n lam mu) f q =
      mmnGenerator n lam mu f q := by
  rw [markovDiffGenerator_apply, markovStepOp_mmnUnifKernel n hlam hmu f q,
    add_sub_cancel_left, mul_inv_cancel_left₀ (mmnUnifRate_pos n hlam hmu).ne']

/-- Reversibility of `ProbabilityTheory.mmnUnifKernel` with respect to
`ProbabilityTheory.mmnStationaryMeasure`. -/
theorem isReversible_mmnUnifKernel {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) :
    (mmnUnifKernel n lam mu).IsReversible (mmnStationaryMeasure n lam mu) := by
  rw [Kernel.isReversible_iff_singleton]
  have hadj : ∀ k : ℕ, mmnStationaryMeasure n lam mu {k} * mmnUnifKernel n lam mu k {k + 1} =
      mmnStationaryMeasure n lam mu {k + 1} * mmnUnifKernel n lam mu (k + 1) {k} := fun k ↦ by
    have h1 : k - 1 ≠ k + 1 := by omega
    have h2 : k + 1 + 1 ≠ k := by omega
    have h3 : k ≠ k + 1 := by omega
    have h4 : k + 1 ≠ k := by omega
    simp only [mmnStationaryMeasure_apply_singleton, mmnUnifKernel_apply, FunLike.coe_add,
      Pi.add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_singleton, Pi.single_eq_same, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
      Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4, Pi.one_apply, Nat.add_sub_cancel, mul_zero,
      mul_one, add_zero, zero_add]
    rw [← ENNReal.ofReal_mul (mmnStationaryPMF_pos hn hlam hmu hstab k).le,
      ← ENNReal.ofReal_mul (mmnStationaryPMF_pos hn hlam hmu hstab (k + 1)).le]
    congr 1; rw [mul_div_assoc', mul_div_assoc', mmnStationaryPMF_detailed_balance hn hmu k]
  have hzero : ∀ {q r : ℕ}, r ≠ q + 1 → r ≠ q → q ≠ r + 1 → mmnUnifKernel n lam mu q {r} = 0 :=
    fun {q r} h1 h2 h3 ↦ by
      have hn1 : q + 1 ≠ r := h1.symm; have hn2 : q ≠ r := h2.symm; have hn3 : q - 1 ≠ r := by omega
      rw [mmnUnifKernel_apply]; simp [hn1, hn2, hn3]
  intro q r
  by_cases hqr : r = q
  · subst hqr; rfl
  · by_cases hsucc : r = q + 1
    · subst hsucc; exact hadj q
    · by_cases hpred : q = r + 1
      · subst hpred; exact (hadj r).symm
      · rw [hzero hsucc hqr hpred, hzero hpred (Ne.symm hqr) hsucc, mul_zero, mul_zero]

/-- Invariance of `ProbabilityTheory.mmnStationaryMeasure` under
`ProbabilityTheory.mmnUnifKernel`. -/
theorem invariant_mmnUnifKernel {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) :
    (mmnUnifKernel n lam mu).Invariant (mmnStationaryMeasure n lam mu) := by
  have := isMarkovKernel_mmnUnifKernel n hlam hmu.le
  exact (isReversible_mmnUnifKernel hn hlam hmu hstab).invariant

private lemma isReversible_pow_countable {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {κ : Kernel α α} {μ : Measure α}
    (hrev : κ.IsReversible μ) (k : ℕ) : (κ ^ k).IsReversible μ := by
  induction k with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.isReversible_iff_singleton]
    intro x y; by_cases hxy : x = y
    · subst hxy; rfl
    · simp [Kernel.id_apply, hxy, Ne.symm hxy]
  | succ k ih =>
    rw [Kernel.isReversible_iff_singleton] at hrev ih ⊢; intro x y
    have hcomp_l : (κ ^ (k + 1)) x {y} = ∑' z, κ x {z} * (κ ^ k) z {y} := by
      rw [pow_succ]; change ((κ ^ k) ∘ₖ κ) x {y} = _
      rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_countable']
      exact tsum_congr fun z ↦ mul_comm _ _
    have hcomp_r : (κ ^ (k + 1)) y {x} = ∑' z, (κ ^ k) y {z} * κ z {x} := by
      rw [pow_succ']; change (κ ∘ₖ (κ ^ k)) y {x} = _
      rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton x), lintegral_countable']
      exact tsum_congr fun z ↦ mul_comm _ _
    rw [hcomp_l, hcomp_r, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun z ↦ by
      rw [← mul_assoc, hrev x z, mul_right_comm, ih z y, mul_assoc]

/-- Exact continuous-time transition kernel $P_t$ of the $M/M/n$ queue defined via Poisson
uniformization of `ProbabilityTheory.mmnUnifKernel` for $t \ge 0$ (and `Kernel.id` for $t < 0$). -/
@[expose] noncomputable def mmnKernel (n : ℕ) (lam mu t : ℝ) : Kernel ℕ ℕ :=
  if 0 ≤ t then
    Kernel.ofFunOfCountable fun q ↦
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (Real.exp (-(mmnUnifRate n lam mu * t)) *
          (mmnUnifRate n lam mu * t) ^ k / (k.factorial : ℝ)) •
        ((mmnUnifKernel n lam mu ^ k) q)
  else Kernel.id

lemma mmnKernel_apply_of_nonneg (n : ℕ) (lam mu : ℝ) {t : ℝ} (ht : 0 ≤ t) (q : ℕ) :
    mmnKernel n lam mu t q =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (Real.exp (-(mmnUnifRate n lam mu * t)) *
          (mmnUnifRate n lam mu * t) ^ k / (k.factorial : ℝ)) •
        ((mmnUnifKernel n lam mu ^ k) q) := by
  simp only [mmnKernel, ht, ↓reduceIte]; rfl

lemma mmnKernel_apply_set (n : ℕ) (lam mu : ℝ) {t : ℝ} (ht : 0 ≤ t) (q : ℕ)
    {s : Set ℕ} (hs : MeasurableSet s) :
    mmnKernel n lam mu t q s =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(mmnUnifRate n lam mu * t)) *
        (mmnUnifRate n lam mu * t) ^ k / (k.factorial : ℝ)) *
        (mmnUnifKernel n lam mu ^ k) q s := by
  rw [mmnKernel_apply_of_nonneg n lam mu ht q, Measure.sum_apply _ hs]; simp only [smul_apply,
    smul_eq_mul]

private lemma poisson_weight_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ Real.exp (-r) * r ^ k / (k.factorial : ℝ) :=
  div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hr k)) (Nat.cast_nonneg _)

private lemma hasSum_poisson_weight (r : ℝ) :
    HasSum (fun k : ℕ ↦ Real.exp (-r) * r ^ k / (k.factorial : ℝ)) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r))
  rwa [show (fun k : ℕ ↦ Real.exp (-r) * (r ^ k / (k.factorial : ℝ))) =
      fun k : ℕ ↦ Real.exp (-r) * r ^ k / (k.factorial : ℝ) by ext k; ring,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

/-- For $t \ge 0$, $\lambda > 0$, and $\mu \ge 0$, `ProbabilityTheory.mmnKernel` is Markov. -/
theorem isMarkovKernel_mmnKernel (n : ℕ) {lam mu t : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    IsMarkovKernel (mmnKernel n lam mu t) := by
  have := isMarkovKernel_mmnUnifKernel n hlam hmu; refine ⟨fun q ↦ ⟨?_⟩⟩
  rw [mmnKernel_apply_set n lam mu ht q MeasurableSet.univ]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (poisson_weight_nonneg (mul_nonneg (mmnUnifRate_pos n hlam hmu).le ht))
    (hasSum_poisson_weight _).summable, (hasSum_poisson_weight _).tsum_eq, ENNReal.ofReal_one]

/-- At time $t = 0$, `ProbabilityTheory.mmnKernel` equals `Kernel.id`. -/
theorem mmnKernel_zero (n : ℕ) (lam mu : ℝ) : mmnKernel n lam mu 0 = Kernel.id := by
  ext q s hs; rw [mmnKernel_apply_set n lam mu le_rfl q hs, tsum_eq_single 0]
  · simp [Kernel.one_def]
  · intro k hk; simp [zero_pow hk]

private lemma sum_antidiagonal_poisson_weight (a b : ℝ) (m : ℕ) :
    (∑ jk ∈ Finset.antidiagonal m,
      (Real.exp (-a) * a ^ jk.1 / (jk.1.factorial : ℝ)) *
      (Real.exp (-b) * b ^ jk.2 / (jk.2.factorial : ℝ))) =
      Real.exp (-(a + b)) * (a + b) ^ m / (m.factorial : ℝ) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hchR : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hmj : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
  dsimp only; rw [neg_add, Real.exp_add]; field_simp; rw [← hchR]; ring

/-- Chapman–Kolmogorov semigroup law $P_{s + t} = P_t \circ_k P_s$ for $s, t \ge 0$. -/
theorem mmnKernel_add (n : ℕ) {lam mu s t : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    mmnKernel n lam mu (s + t) = mmnKernel n lam mu t ∘ₖ mmnKernel n lam mu s := by
  have hΛ : 0 ≤ mmnUnifRate n lam mu := (mmnUnifRate_pos n hlam hmu).le
  set K := mmnUnifKernel n lam mu
  set w : ℝ → ℕ → ℝ≥0∞ := fun u k ↦
    ENNReal.ofReal (Real.exp (-(mmnUnifRate n lam mu * u)) *
      (mmnUnifRate n lam mu * u) ^ k / (k.factorial : ℝ))
  refine Kernel.ext fun q ↦ Measure.ext_iff_singleton.mpr fun r ↦ ?_
  have hKcomp : ∀ j k : ℕ, ∑' y : ℕ, (K ^ j) q {y} * (K ^ k) y {r} = (K ^ (j + k)) q {r} := by
    intro j k; rw [add_comm j k, pow_add]; change _ = ((K ^ k) ∘ₖ (K ^ j)) q {r}
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton r), lintegral_countable']
    exact tsum_congr fun y ↦ mul_comm _ _
  have hrhs : (mmnKernel n lam mu t ∘ₖ mmnKernel n lam mu s) q {r} =
      ∑' p : ℕ × ℕ, w s p.1 * w t p.2 * (K ^ (p.1 + p.2)) q {r} := by
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton r), lintegral_countable']
    have h1 : (∑' y : ℕ, mmnKernel n lam mu t y {r} * mmnKernel n lam mu s q {y}) =
        ∑' y : ℕ, ∑' j : ℕ, ∑' k : ℕ, w s j * w t k * ((K ^ j) q {y} * (K ^ k) y {r}) :=
      tsum_congr fun y ↦ by
        rw [mul_comm, mmnKernel_apply_set n lam mu hs q (measurableSet_singleton y),
          mmnKernel_apply_set n lam mu ht y (measurableSet_singleton r), ← ENNReal.tsum_mul_right]
        exact tsum_congr fun j ↦ by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ by ring
    rw [h1, tsum_comm, show (∑' j : ℕ, ∑' y : ℕ, ∑' k : ℕ,
        w s j * w t k * ((K ^ j) q {y} * (K ^ k) y {r})) =
        ∑' j : ℕ, ∑' k : ℕ, w s j * w t k * (K ^ (j + k)) q {r} from tsum_congr fun j ↦ by
          rw [tsum_comm]; exact tsum_congr fun k ↦ by rw [ENNReal.tsum_mul_left, hKcomp j k]]
    exact (tsum_prod' (f := fun p : ℕ × ℕ ↦ w s p.1 * w t p.2 * (K ^ (p.1 + p.2)) q {r})).symm
  rw [hrhs, mmnKernel_apply_set n lam mu (add_nonneg hs ht) q (measurableSet_singleton r)]
  have hdiag : (∑' p : ℕ × ℕ, w s p.1 * w t p.2 * (K ^ (p.1 + p.2)) q {r}) =
      ∑' m : ℕ, (∑ jk ∈ Finset.antidiagonal m, w s jk.1 * w t jk.2) * (K ^ m) q {r} := by
    rw [← (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)).tsum_eq]
    simp_rw [Equiv.sigmaFiberEquiv_apply]
    rw [tsum_sigma fun m (p : {x : ℕ × ℕ // x.1 + x.2 = m}) ↦
      w s p.1.1 * w t p.1.2 * (K ^ (p.1.1 + p.1.2)) q {r}]
    refine tsum_congr fun m ↦ ?_
    let e : {x : ℕ × ℕ // x ∈ Finset.antidiagonal m} ≃ {x : ℕ × ℕ // x.1 + x.2 = m} :=
      Equiv.subtypeEquivRight fun _ ↦ Finset.mem_antidiagonal
    rw [← e.tsum_eq, tsum_fintype, show (∑ p : {x : ℕ × ℕ // x ∈ Finset.antidiagonal m},
        w s (e p).1.1 * w t (e p).1.2 * (K ^ ((e p).1.1 + (e p).1.2)) q {r}) =
        ∑ p : Finset.antidiagonal m, w s p.1.1 * w t p.1.2 * (K ^ m) q {r} from
      Finset.sum_congr rfl fun p _ ↦ by
        change w s p.1.1 * w t p.1.2 * (K ^ (p.1.1 + p.1.2)) q {r} = _
        rw [Finset.mem_antidiagonal.mp p.2],
      Finset.sum_coe_sort (Finset.antidiagonal m) (fun x ↦ w s x.1 * w t x.2 * (K ^ m) q {r}),
      ← Finset.sum_mul]
  rw [hdiag]; refine tsum_congr fun m ↦ congrArg (· * (K ^ m) q {r}) ?_; symm
  simp_rw [show ∀ jk : ℕ × ℕ, w s jk.1 * w t jk.2 = ENNReal.ofReal
    ((Real.exp (-(mmnUnifRate n lam mu * s)) * (mmnUnifRate n lam mu * s) ^ jk.1 /
        (jk.1.factorial : ℝ)) *
      (Real.exp (-(mmnUnifRate n lam mu * t)) * (mmnUnifRate n lam mu * t) ^ jk.2 /
        (jk.2.factorial : ℝ))) from fun jk ↦
      (ENNReal.ofReal_mul (poisson_weight_nonneg (mul_nonneg hΛ hs) jk.1)).symm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun jk _ ↦ mul_nonneg
    (poisson_weight_nonneg (mul_nonneg hΛ hs) jk.1)
    (poisson_weight_nonneg (mul_nonneg hΛ ht) jk.2),
    sum_antidiagonal_poisson_weight, ← mul_add]

/-- The $M/M/n$ transition kernel family forms a continuous-time Markov semigroup. -/
theorem isMarkovSemigroup_mmnKernel (n : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) :
    IsMarkovSemigroup (mmnKernel n lam mu) :=
  ⟨fun _ ht ↦ isMarkovKernel_mmnKernel n hlam hmu ht, mmnKernel_zero n lam mu,
    fun _ hs _ ht ↦ mmnKernel_add n hlam hmu hs ht⟩

/-- Reversibility of `ProbabilityTheory.mmnKernel` with respect to
`ProbabilityTheory.mmnStationaryMeasure`. -/
theorem isReversible_mmnKernel {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) (t : ℝ) :
    (mmnKernel n lam mu t).IsReversible (mmnStationaryMeasure n lam mu) := by
  by_cases ht : 0 ≤ t
  · rw [Kernel.isReversible_iff_singleton]; intro x y
    have hpow := fun k ↦ (Kernel.isReversible_iff_singleton.mp
      (isReversible_pow_countable (isReversible_mmnUnifKernel hn hlam hmu hstab) k)) x y
    rw [mmnKernel_apply_set n lam mu ht x (measurableSet_singleton y),
      mmnKernel_apply_set n lam mu ht y (measurableSet_singleton x),
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [mul_left_comm, hpow k, mul_left_comm]
  · simp only [mmnKernel, ht, ↓reduceIte, Kernel.isReversible_iff_singleton]
    intro x y; by_cases hxy : x = y
    · subst hxy; rfl
    · simp [Kernel.id_apply, hxy, Ne.symm hxy]

/-- Invariance of `ProbabilityTheory.mmnStationaryMeasure` under `ProbabilityTheory.mmnKernel`. -/
theorem invariant_mmnKernel {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) (t : ℝ) :
    (mmnKernel n lam mu t).Invariant (mmnStationaryMeasure n lam mu) := by
  by_cases ht : 0 ≤ t
  · have := isMarkovKernel_mmnKernel n hlam hmu.le ht
    exact (isReversible_mmnKernel hn hlam hmu hstab t).invariant
  · simp only [mmnKernel, ht, ↓reduceIte]; exact Measure.id_comp

end UniformizedAndContinuousKernel

/-! ### 4. Markov Semigroup, Distribution Evolution, and Radon–Nikodym Duality -/

section SemigroupAndDistribution

/-- Continuous-time Markov semigroup $(P_t f)(q) = \int f(y)\,P_t(q, \mathrm{d}y)$ of $M/M/n$. -/
@[expose] noncomputable def mmnSemigroup (n : ℕ) (lam mu t : ℝ) (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∫ y, f y ∂(mmnKernel n lam mu t q)

@[simp, grind =] lemma mmnSemigroup_apply (n : ℕ) (lam mu t : ℝ) (f : ℕ → ℝ) (q : ℕ) :
    mmnSemigroup n lam mu t f q = ∫ y, f y ∂(mmnKernel n lam mu t q) := rfl

lemma mmnSemigroup_zero (n : ℕ) (lam mu : ℝ) (f : ℕ → ℝ) (q : ℕ) :
    mmnSemigroup n lam mu 0 f q = f q := by
  rw [mmnSemigroup_apply, mmnKernel_zero, Kernel.id_apply, integral_dirac]

lemma mmnSemigroup_const (n : ℕ) {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (ht : 0 ≤ t) (c : ℝ) (q : ℕ) : mmnSemigroup n lam mu t (fun _ ↦ c) q = c := by
  have := isMarkovKernel_mmnKernel n hlam hmu ht
  rw [mmnSemigroup_apply, integral_const, probReal_univ, one_smul]

/-- Identification of `ProbabilityTheory.mmnSemigroup` with `ProbabilityTheory.poissonSemigroup`
of `ProbabilityTheory.mmnUnifKernel` at rescaled time $\Lambda t$ on bounded measurable $f$. -/
theorem mmnSemigroup_eq_poissonSemigroup (n : ℕ) {lam mu t : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) {f : ℕ → ℝ}
    (hf : IsBoundedMeasurable f) (q : ℕ) :
    mmnSemigroup n lam mu t f q =
      poissonSemigroup (mmnUnifKernel n lam mu) (mmnUnifRate n lam mu * t) f q := by
  have := isMarkovKernel_mmnKernel n hlam hmu ht
  have hr : 0 ≤ mmnUnifRate n lam mu * t := mul_nonneg (mmnUnifRate_pos n hlam hmu).le ht
  rw [mmnSemigroup_apply, mmnKernel_apply_of_nonneg n lam mu ht q,
    integral_sum_measure (by
      rw [← mmnKernel_apply_of_nonneg n lam mu ht q]; exact hf.integrable_finite),
    poissonSemigroup_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (poisson_weight_nonneg hr k), smul_eq_mul]; ring

/-- Forward time-$t$ distribution $\pi_t = P_t \circ_m \pi_0$ of the $M/M/n$ queue. -/
@[expose] noncomputable def mmnDist (n : ℕ) (lam mu t : ℝ) (π₀ : Measure ℕ) : Measure ℕ :=
  (mmnKernel n lam mu t) ∘ₘ π₀

lemma mmnDist_def (n : ℕ) (lam mu t : ℝ) (π₀ : Measure ℕ) :
    mmnDist n lam mu t π₀ = (mmnKernel n lam mu t) ∘ₘ π₀ := rfl

/-- Starting from a probability measure $\pi_0$, `ProbabilityTheory.mmnDist` is a probability
measure for every $t \ge 0$. -/
theorem isProbabilityMeasure_mmnDist (n : ℕ) {lam mu t : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    (π₀ : Measure ℕ) [IsProbabilityMeasure π₀] :
    IsProbabilityMeasure (mmnDist n lam mu t π₀) := by
  have := isMarkovKernel_mmnKernel n hlam hmu ht; rw [mmnDist_def]; infer_instance

lemma mmnDist_zero (n : ℕ) (lam mu : ℝ) (π₀ : Measure ℕ) : mmnDist n lam mu 0 π₀ = π₀ := by
  rw [mmnDist_def, mmnKernel_zero, Measure.id_comp]

lemma mmnDist_add (n : ℕ) {lam mu s t : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (π₀ : Measure ℕ) :
    mmnDist n lam mu (s + t) π₀ = mmnDist n lam mu t (mmnDist n lam mu s π₀) := by
  rw [mmnDist_def, mmnDist_def, mmnDist_def, mmnKernel_add n hlam hmu hs ht, Measure.comp_assoc]

private lemma ac_of_singleton_pos {μ ν : Measure ℕ} (hν : ∀ q, 0 < ν {q}) : μ ≪ ν :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hemp : s = ∅ := by
      by_contra hne; obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact (hν r).ne' (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hr)).trans_eq hs)
        bot_le)
    simp [hemp]

/-- Every time-$t$ law `ProbabilityTheory.mmnDist` is absolutely continuous with respect to
`ProbabilityTheory.mmnStationaryMeasure`. -/
theorem mmnDist_ac_stationary {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) (t : ℝ) (π₀ : Measure ℕ) :
    mmnDist n lam mu t π₀ ≪ mmnStationaryMeasure n lam mu :=
  ac_of_singleton_pos (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab)

private lemma rnDeriv_apply_eq_div_of_pos {μ ν : Measure ℕ}
    [IsFiniteMeasure ν] (hν : ∀ q, 0 < ν {q}) (q : ℕ) : μ.rnDeriv ν q = μ {q} / ν {q} := by
  have hset := Measure.setLIntegral_rnDeriv (ac_of_singleton_pos (μ := μ) hν) {q}
  rw [lintegral_singleton] at hset
  rw [← hset, ENNReal.mul_div_cancel_right (hν q).ne' (measure_ne_top ν {q})]

/-- Radon–Nikodym density evolution duality: for any initial probability measure $\pi_0$,
$t \in \mathbb{R}$, and $q \in \mathbb{N}$,
$(\mathrm{d}\pi_t / \mathrm{d}\nu)(q) = (P_t(\mathrm{d}\pi_0 / \mathrm{d}\nu))(q)$. -/
theorem mmnDist_rnDeriv_eq_mmnSemigroup {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) (t : ℝ)
    (π₀ : Measure ℕ) [IsProbabilityMeasure π₀] (q : ℕ) :
    ((mmnDist n lam mu t π₀).rnDeriv (mmnStationaryMeasure n lam mu) q).toReal =
      mmnSemigroup n lam mu t
        (fun y ↦ (π₀.rnDeriv (mmnStationaryMeasure n lam mu) y).toReal) q := by
  set ν := mmnStationaryMeasure n lam mu
  have hν_prob := isProbabilityMeasure_mmnStationaryMeasure hn hlam hmu hstab
  have hν_pos := mmnStationaryMeasure_singleton_pos hn hlam hmu hstab
  have hrev := Kernel.isReversible_iff_singleton.mp (isReversible_mmnKernel hn hlam hmu hstab t)
  have h_lint : (mmnDist n lam mu t π₀).rnDeriv ν q =
      ∫⁻ y, π₀.rnDeriv ν y ∂(mmnKernel n lam mu t q) := by
    have hmass : (mmnDist n lam mu t π₀) {q} =
        ν {q} * ∫⁻ y, π₀.rnDeriv ν y ∂(mmnKernel n lam mu t q) := by
      rw [mmnDist_def, Measure.bind_apply (measurableSet_singleton q)
        (mmnKernel n lam mu t).aemeasurable, lintegral_countable', lintegral_countable',
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun y ↦ ?_
      rw [rnDeriv_apply_eq_div_of_pos hν_pos y, mul_comm (mmnKernel n lam mu t y {q})]
      calc π₀ {y} * mmnKernel n lam mu t y {q}
          = (π₀ {y} / ν {y}) * (ν {y} * mmnKernel n lam mu t y {q}) := by
            rw [← mul_assoc, ENNReal.div_mul_cancel (hν_pos y).ne' (measure_ne_top ν {y})]
        _ = ν {q} * (π₀ {y} / ν {y} * mmnKernel n lam mu t q {y}) := by rw [hrev y q]; ring
    rw [rnDeriv_apply_eq_div_of_pos hν_pos q, hmass, mul_comm,
      ENNReal.mul_div_cancel_right (hν_pos q).ne' (measure_ne_top ν {q})]
  rw [mmnSemigroup_apply, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) Measurable.of_discrete.aestronglyMeasurable, h_lint]
  exact congrArg ENNReal.toReal <| lintegral_congr fun y ↦ (ENNReal.ofReal_toReal (by
    rw [rnDeriv_apply_eq_div_of_pos hν_pos y]
    exact ENNReal.div_ne_top (measure_ne_top _ _) (hν_pos y).ne')).symm

end SemigroupAndDistribution

/-! ### 5. Dirichlet Form, $L^2(\nu)$ Operator Theory, and Exact Dissipation -/

section DirichletFormAndDissipation

/-- Dirichlet form $\mathcal{E}_{n,\lambda,\mu}(f) = \sum_{q=0}^\infty \pi(q)\lambda
(f(q + 1) - f(q))^2$ of the $M/M/n$ queue. -/
@[expose] noncomputable def mmnDirichletForm (n : ℕ) (lam mu : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑' q : ℕ, mmnStationaryPMF n lam mu q * lam * (f (q + 1) - f q) ^ 2

lemma mmnDirichletForm_def (n : ℕ) (lam mu : ℝ) (f : ℕ → ℝ) :
    mmnDirichletForm n lam mu f =
      ∑' q : ℕ, mmnStationaryPMF n lam mu q * lam * (f (q + 1) - f q) ^ 2 := rfl

lemma mmnDirichletForm_nonneg {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) (f : ℕ → ℝ) :
    0 ≤ mmnDirichletForm n lam mu f :=
  tsum_nonneg fun q ↦
    mul_nonneg (mul_nonneg (mmnStationaryPMF_pos hn hlam hmu hstab q).le hlam.le) (sq_nonneg _)

lemma mmnDirichletForm_const (n : ℕ) (lam mu c : ℝ) :
    mmnDirichletForm n lam mu (fun _ ↦ c) = 0 := by simp [mmnDirichletForm_def]

lemma mmnDirichletForm_add_const (n : ℕ) (lam mu c : ℝ) (f : ℕ → ℝ) :
    mmnDirichletForm n lam mu (fun q ↦ f q + c) = mmnDirichletForm n lam mu f := by
  simp [mmnDirichletForm_def]

lemma mmnDirichletForm_smul (n : ℕ) (lam mu c : ℝ) (f : ℕ → ℝ) :
    mmnDirichletForm n lam mu (c • f) = c ^ 2 * mmnDirichletForm n lam mu f := by
  rw [mmnDirichletForm_def, mmnDirichletForm_def, ← tsum_mul_left]
  exact tsum_congr fun q ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma eq_of_ae_eq_of_singleton_pos {ν : Measure ℕ} (hν : ∀ q, 0 < ν {q})
    {f g : ℕ → ℝ} (hfg : f =ᵐ[ν] g) (q : ℕ) : f q = g q := by
  by_contra hne
  exact (hν q).ne' (le_antisymm
    ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans_eq (ae_iff.mp hfg)) bot_le)

private lemma summable_real_singleton_mul_of_integrable {μ : Measure ℕ} {f : ℕ → ℝ}
    (hf : Integrable f μ) : Summable (fun q : ℕ ↦ μ.real {q} * ‖f q‖) := by
  rw [← Measure.sum_smul_dirac μ] at hf; simpa only [Measure.real] using hf.summable_of_dirac

private lemma integral_comp_measure_eq {κ : Kernel ℕ ℕ} {μ : Measure ℕ} {f : ℕ → ℝ}
    (hf : Integrable f (κ ∘ₘ μ)) : ∫ z, f z ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [hcomp] at hf ⊢; simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma integrable_integral_comp_measure {κ : Kernel ℕ ℕ} {μ : Measure ℕ} {f : ℕ → ℝ}
    (hf : Integrable f (κ ∘ₘ μ)) : Integrable (fun x ↦ ∫ y, f y ∂(κ x)) μ := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [hcomp] at hf; simpa only [Kernel.const_apply] using hf.integral_comp

private lemma sq_integral_le_integral_sq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {f : ℕ → ℝ} (hf : MemLp f 2 μ) : (∫ y, f y ∂μ) ^ 2 ≤ ∫ y, f y ^ 2 ∂μ := by
  have hf1 := hf.integrable one_le_two; have hf2 := hf.integrable_sq; set c := ∫ y, f y ∂μ
  have hnn : 0 ≤ ∫ y, (f y - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun y ↦ f y ^ 2 - 2 * c * f y) μ := hf2.sub (hf1.const_mul (2 * c))
  rw [show (fun y ↦ (f y - c) ^ 2) = fun y ↦ (f y ^ 2 - 2 * c * f y) + c ^ 2 by ext y; ring,
    integral_add hsub (integrable_const (c ^ 2)), integral_sub hf2 (hf1.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  nlinarith

private lemma memLp_kernel_of_invariant {κ : Kernel ℕ ℕ}
    {ν : Measure ℕ} (hν : ∀ q, 0 < ν {q}) (hinv : κ.Invariant ν)
    {f : ℕ → ℝ} (hf : MemLp f 2 ν) (q : ℕ) : MemLp f 2 (κ q) := by
  rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  have hfin : ∫⁻ x, (∫⁻ y, ‖f y ^ 2‖ₑ ∂(κ x)) ∂ν < ⊤ := by
    rw [← Measure.lintegral_bind κ.aemeasurable Measurable.of_discrete.aemeasurable, hinv.def]
    exact hf.integrable_sq.2
  rw [lintegral_countable'] at hfin
  have hterm : (∫⁻ y, ‖f y ^ 2‖ₑ ∂(κ q)) * ν {q} < ⊤ := (le_tsum _ q).trans_lt hfin
  dsimp only [HasFiniteIntegral]; by_contra htop
  rw [not_lt_top_iff] at htop; rw [htop, ENNReal.top_mul (hν q).ne'] at hterm
  exact lt_irrefl ⊤ hterm

private lemma memLp_markovStepOp_of_invariant {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    {ν : Measure ℕ} (hν : ∀ q, 0 < ν {q}) (hinv : κ.Invariant ν)
    {f : ℕ → ℝ} (hf : MemLp f 2 ν) :
    MemLp (markovStepOp κ f) 2 ν ∧ ∫ q, (markovStepOp κ f q) ^ 2 ∂ν ≤ ∫ q, f q ^ 2 ∂ν := by
  have hsq_le : ∀ q, (markovStepOp κ f q) ^ 2 ≤ ∫ y, f y ^ 2 ∂(κ q) :=
    fun q ↦ sq_integral_le_integral_sq (memLp_kernel_of_invariant hν hinv hf q)
  have hf2_bind : Integrable (fun y ↦ f y ^ 2) (κ ∘ₘ ν) := by rw [hinv.def]; exact hf.integrable_sq
  have hg_int := integrable_integral_comp_measure hf2_bind
  have hPf2_int : Integrable (fun q ↦ (markovStepOp κ f q) ^ 2) ν :=
    hg_int.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_le q)
  refine ⟨(memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr hPf2_int,
    (integral_mono hPf2_int hg_int hsq_le).trans_eq ?_⟩
  rw [← integral_comp_measure_eq hf2_bind, hinv.def]

private lemma summable_prod_kernel_sq {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    {ν : Measure ℕ} {f : ℕ → ℝ} (hf : MemLp f 2 ν) :
    Summable (fun p : ℕ × ℕ ↦ ν.real {p.1} * (κ p.1).real {p.2} * f p.1 ^ 2) := by
  have h1 : Summable (fun x : ℕ ↦ ν.real {x} * f x ^ 2) :=
    (summable_real_singleton_mul_of_integrable hf.integrable_sq).congr fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine (summable_prod_of_nonneg fun p ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _)).mpr
    ⟨fun x ↦ ?_, ?_⟩
  · have hkx : Summable (fun y : ℕ ↦ (κ x).real {y}) := by
      simpa only [norm_one, mul_one] using
        summable_real_singleton_mul_of_integrable (integrable_const (1 : ℝ) (μ := κ x))
    exact (hkx.mul_left (ν.real {x} * f x ^ 2)).congr fun y ↦ by simp only [Measure.real]; ring
  · have hkx1 : ∀ x : ℕ, ∑' y : ℕ, (κ x).real {y} = 1 := fun x ↦ by
      simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one] using
        (integral_countable (integrable_const (1 : ℝ) (μ := κ x))).symm
    refine h1.congr fun x ↦ ?_; dsimp only
    rw [show (∑' y : ℕ, (ν {x}).toReal * ((κ x) {y}).toReal * f x ^ 2) =
        (ν.real {x} * f x ^ 2) * ∑' y : ℕ, (κ x).real {y} by
      rw [← tsum_mul_left]; exact tsum_congr fun y ↦ by simp only [Measure.real]; ring,
      hkx1 x, mul_one]

private lemma integral_mul_markovStepOp_of_reversible {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    {ν : Measure ℕ} (hν : ∀ q, 0 < ν {q}) (hrev : κ.IsReversible ν)
    {f g : ℕ → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ q, f q * markovStepOp κ g q ∂ν = ∫ q, markovStepOp κ f q * g q ∂ν := by
  have hinv := hrev.invariant
  have hf_k := memLp_kernel_of_invariant hν hinv hf
  have hg_k := memLp_kernel_of_invariant hν hinv hg
  have hPf := (memLp_markovStepOp_of_invariant hν hinv hf).1
  have hPg := (memLp_markovStepOp_of_invariant hν hinv hg).1
  have hrev_real : ∀ x y : ℕ, ν.real {x} * (κ x).real {y} = ν.real {y} * (κ y).real {x} :=
    fun x y ↦ by
      simpa only [Measure.real, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal (Kernel.isReversible_iff_singleton.mp hrev x y)
  have hdom_g : Summable (fun p : ℕ × ℕ ↦ ν.real {p.1} * (κ p.1).real {p.2} * g p.2 ^ 2) :=
    (((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ ↦
      ν.real {p.2} * (κ p.2).real {p.1} * g p.2 ^ 2)).mp
      (summable_prod_kernel_sq (κ := κ) hg)).congr fun p ↦ by rw [hrev_real p.1 p.2]
  have hsum_prod : Summable (Function.uncurry fun x y : ℕ ↦
      ν.real {x} * (κ x).real {y} * (f x * g y)) := by
    refine Summable.of_norm_bounded (((summable_prod_kernel_sq (κ := κ) hf).add hdom_g).mul_left
      (1 / 2)) fun p ↦ ?_
    have hcoeff : 0 ≤ ν.real {p.1} * (κ p.1).real {p.2} :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff]
    have hamgm : |f p.1 * g p.2| ≤ (1 / 2 : ℝ) * (f p.1 ^ 2 + g p.2 ^ 2) := by
      rw [abs_mul]; nlinarith [sq_nonneg (|f p.1| - |g p.2|), sq_abs (f p.1), sq_abs (g p.2)]
    exact (mul_le_mul_of_nonneg_left hamgm hcoeff).trans_eq (by ring)
  rw [integral_countable (f := fun q ↦ f q * markovStepOp κ g q) (hf.integrable_mul hPg),
    integral_countable (f := fun q ↦ markovStepOp κ f q * g q) (hPf.integrable_mul hg),
    show (∑' x : ℕ, ν.real {x} • (f x * markovStepOp κ g x)) =
        ∑' x : ℕ, ∑' y : ℕ, ν.real {x} * (κ x).real {y} * (f x * g y) from tsum_congr fun x ↦ by
      rw [smul_eq_mul, markovStepOp_apply, integral_countable ((hg_k x).integrable one_le_two),
        ← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr fun y ↦ by rw [smul_eq_mul]; ring,
    show (∑' y : ℕ, ν.real {y} • (markovStepOp κ f y * g y)) =
        ∑' y : ℕ, ∑' x : ℕ, ν.real {x} * (κ x).real {y} * (f x * g y) from tsum_congr fun y ↦ by
      rw [smul_eq_mul, markovStepOp_apply, integral_countable ((hf_k y).integrable one_le_two),
        ← tsum_mul_right, ← tsum_mul_left]
      exact tsum_congr fun x ↦ by
        rw [smul_eq_mul, ← mul_assoc, ← mul_assoc, ← hrev_real x y]; ring]
  exact hsum_prod.tsum_comm.symm

section StableL2Dissipation

variable {n : ℕ} {lam mu : ℝ} (hn : 1 ≤ n) (hlam : 0 < lam) (hmu : 0 < mu)
  (hstab : lam < (n : ℝ) * mu)
include hn hlam hmu hstab

/-- Every $f \in L^2(\nu)$ is integrable against $P_t(q, \cdot)$ for all $t \ge 0$. -/
theorem integrable_mmnKernel_of_memLp {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) (q : ℕ) :
    Integrable f (mmnKernel n lam mu t q) := by
  have := isMarkovKernel_mmnKernel n hlam hmu.le ht
  exact (memLp_kernel_of_invariant (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab)
    (invariant_mmnKernel hn hlam hmu hstab t) hf q).integrable one_le_two

/-- The $M/M/n$ semigroup maps $L^2(\nu)$ into $L^2(\nu)$ for every $t \ge 0$. -/
theorem memLp_mmnSemigroup {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    MemLp (mmnSemigroup n lam mu t f) 2 (mmnStationaryMeasure n lam mu) := by
  have := isMarkovKernel_mmnKernel n hlam hmu.le ht
  exact (memLp_markovStepOp_of_invariant (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab)
    (invariant_mmnKernel hn hlam hmu hstab t) hf).1

/-- $L^2(\nu)$ contractivity of `ProbabilityTheory.mmnSemigroup` for $t \ge 0$. -/
theorem integral_sq_mmnSemigroup_le {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    ∫ q, (mmnSemigroup n lam mu t f q) ^ 2 ∂(mmnStationaryMeasure n lam mu) ≤
      ∫ q, f q ^ 2 ∂(mmnStationaryMeasure n lam mu) := by
  have := isMarkovKernel_mmnKernel n hlam hmu.le ht
  exact (memLp_markovStepOp_of_invariant (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab)
    (invariant_mmnKernel hn hlam hmu hstab t) hf).2

/-- Mean conservation $\int P_t f\,\mathrm{d}\nu = \int f\,\mathrm{d}\nu$ for $f \in L^2(\nu)$. -/
theorem integral_mmnSemigroup_eq {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    ∫ q, mmnSemigroup n lam mu t f q ∂(mmnStationaryMeasure n lam mu) =
      ∫ q, f q ∂(mmnStationaryMeasure n lam mu) := by
  have := isProbabilityMeasure_mmnStationaryMeasure hn hlam hmu hstab
  have := isMarkovKernel_mmnKernel n hlam hmu.le ht
  have hf1 : Integrable f ((mmnKernel n lam mu t) ∘ₘ mmnStationaryMeasure n lam mu) := by
    rw [(invariant_mmnKernel hn hlam hmu hstab t).def]; exact hf.integrable one_le_two
  rw [show (∫ q, mmnSemigroup n lam mu t f q ∂(mmnStationaryMeasure n lam mu)) =
      ∫ y, f y ∂((mmnKernel n lam mu t) ∘ₘ mmnStationaryMeasure n lam mu) from
        (integral_comp_measure_eq hf1).symm, (invariant_mmnKernel hn hlam hmu hstab t).def]

/-- Self-adjointness of `ProbabilityTheory.mmnSemigroup` on $L^2(\nu)$ for $t \ge 0$. -/
theorem integral_mul_mmnSemigroup {t : ℝ} (ht : 0 ≤ t)
    {f g : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu))
    (hg : MemLp g 2 (mmnStationaryMeasure n lam mu)) :
    ∫ q, f q * mmnSemigroup n lam mu t g q ∂(mmnStationaryMeasure n lam mu) =
      ∫ q, mmnSemigroup n lam mu t f q * g q ∂(mmnStationaryMeasure n lam mu) := by
  have := isMarkovKernel_mmnKernel n hlam hmu.le ht
  exact integral_mul_markovStepOp_of_reversible
    (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab)
    (isReversible_mmnKernel hn hlam hmu hstab t) hf hg

/-- Semigroup law $P_{s + t} f = P_s(P_t f)$ on $L^2(\nu)$ for all $s, t \ge 0$. -/
theorem mmnSemigroup_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) (q : ℕ) :
    mmnSemigroup n lam mu (s + t) f q =
      mmnSemigroup n lam mu s (mmnSemigroup n lam mu t f) q := by
  have := isMarkovKernel_mmnKernel n hlam hmu.le hs
  have := isMarkovKernel_mmnKernel n hlam hmu.le ht
  have hint : Integrable f ((mmnKernel n lam mu t ∘ₖ mmnKernel n lam mu s) q) := by
    rw [← mmnKernel_add n hlam hmu.le hs ht]
    exact integrable_mmnKernel_of_memLp hn hlam hmu hstab (add_nonneg hs ht) hf q
  rw [mmnSemigroup_apply, mmnKernel_add n hlam hmu.le hs ht, Kernel.integral_comp hint]; rfl

/-- The $M/M/n$ infinitesimal generator maps $L^2(\nu)$ into $L^2(\nu)$. -/
theorem memLp_mmnGenerator {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    MemLp (mmnGenerator n lam mu f) 2 (mmnStationaryMeasure n lam mu) := by
  have := isMarkovKernel_mmnUnifKernel n hlam hmu.le
  have hKf := (memLp_markovStepOp_of_invariant
    (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab)
    (invariant_mmnUnifKernel hn hlam hmu hstab) hf).1
  exact ((hKf.sub hf).const_mul (mmnUnifRate n lam mu)).ae_eq (ae_of_all _ fun q ↦
    mmnUnifRate_mul_markovDiffGenerator n hlam hmu.le f q)

/-- Integration-by-parts identity for `ProbabilityTheory.mmnDirichletForm` on $L^2(\nu)$:
$\mathcal{E}_{n,\lambda,\mu}(f) = \sum_{q=0}^\infty \pi(q)\,f(q)\,(-\mathcal{L} f(q))$. -/
theorem mmnDirichletForm_eq_neg_inner {f : ℕ → ℝ}
    (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    Summable (fun q ↦ mmnStationaryPMF n lam mu q * f q * (-mmnGenerator n lam mu f q)) ∧
      mmnDirichletForm n lam mu f =
        ∑' q : ℕ, mmnStationaryPMF n lam mu q * f q * (-mmnGenerator n lam mu f q) := by
  set pmf := mmnStationaryPMF n lam mu
  have hpmf_nn : ∀ q, 0 ≤ pmf q := fun q ↦ (mmnStationaryPMF_pos hn hlam hmu hstab q).le
  have hf2_sum : Summable (fun q : ℕ ↦ pmf q * f q ^ 2) :=
    (summable_real_singleton_mul_of_integrable hf.integrable_sq).congr fun q ↦ by
      rw [mmnStationaryMeasure_real_singleton hn hlam hmu hstab q, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
  have hA : Summable (fun q : ℕ ↦ pmf q * lam * f q ^ 2) := by
    simpa [mul_assoc, mul_left_comm] using hf2_sum.mul_left lam
  have hB : Summable (fun q : ℕ ↦ pmf q * lam * f (q + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (mul_nonneg (hpmf_nn q) hlam.le)
      (sq_nonneg _)) (fun q ↦ ?_)
      (((summable_nat_add_iff 1).mpr hf2_sum).mul_left ((n : ℝ) * mu))
    rw [mmnStationaryPMF_detailed_balance hn hmu q]
    exact (show pmf (q + 1) * mmnDeathRate n mu (q + 1) * f (q + 1) ^ 2 =
        mmnDeathRate n mu (q + 1) * (pmf (q + 1) * f (q + 1) ^ 2) by ring) ▸
      mul_le_mul_of_nonneg_right (mmnDeathRate_le n hmu.le (q + 1))
        (mul_nonneg (hpmf_nn (q + 1)) (sq_nonneg _))
  have hC : Summable (fun q : ℕ ↦ pmf q * lam * (f q * f (q + 1))) := by
    refine Summable.of_norm_bounded ((hA.add hB).mul_left (1 / 2 : ℝ)) fun q ↦ ?_
    have hcoeff : 0 ≤ pmf q * lam := mul_nonneg (hpmf_nn q) hlam.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff, abs_mul]
    have hamgm : |f q| * |f (q + 1)| ≤ (1 / 2 : ℝ) * (f q ^ 2 + f (q + 1) ^ 2) := by
      nlinarith [sq_nonneg (|f q| - |f (q + 1)|), sq_abs (f q), sq_abs (f (q + 1))]
    exact (mul_le_mul_of_nonneg_left hamgm hcoeff).trans_eq (by ring)
  have hbirth : Summable (fun q : ℕ ↦ pmf q * lam * (f q ^ 2 - f q * f (q + 1))) := by
    simpa only [mul_sub] using hA.sub hC
  have hdeath : Summable (fun q : ℕ ↦
      pmf q * mmnDeathRate n mu q * (f q ^ 2 - f q * f (q - 1))) := by
    rw [← summable_nat_add_iff 1]
    exact (hB.sub hC).congr fun q ↦ by
      rw [Nat.add_sub_cancel, ← mmnStationaryPMF_detailed_balance hn hmu q]; ring
  have hgen_eq : (fun q : ℕ ↦ pmf q * f q * (-mmnGenerator n lam mu f q)) =
      fun q : ℕ ↦ pmf q * lam * (f q ^ 2 - f q * f (q + 1)) +
        pmf q * mmnDeathRate n mu q * (f q ^ 2 - f q * f (q - 1)) := by
    ext q; rw [mmnGenerator_apply]; ring
  refine ⟨hgen_eq ▸ hbirth.add hdeath, ?_⟩
  rw [hgen_eq, hbirth.tsum_add hdeath, hdeath.tsum_eq_zero_add]
  simp only [mmnDeathRate_zero_right, mul_zero, zero_mul, zero_add, Nat.add_sub_cancel]
  rw [mmnDirichletForm_def, show (fun q : ℕ ↦ pmf q * lam * (f (q + 1) - f q) ^ 2) =
      fun q ↦ (pmf q * lam * f q ^ 2 - pmf q * lam * (f q * f (q + 1))) +
        (pmf q * lam * f (q + 1) ^ 2 - pmf q * lam * (f q * f (q + 1))) by ext q; ring,
    (hA.sub hC).tsum_add (hB.sub hC)]
  exact congrArg₂ (· + ·) (tsum_congr fun q ↦ by ring)
    (tsum_congr fun q ↦ by rw [← mmnStationaryPMF_detailed_balance hn hmu q]; ring)

private noncomputable def mmnUnifOp :
    Lp ℝ 2 (mmnStationaryMeasure n lam mu) →L[ℝ] Lp ℝ 2 (mmnStationaryMeasure n lam mu) := by
  set ν := mmnStationaryMeasure n lam mu
  have := isMarkovKernel_mmnUnifKernel n hlam hmu.le
  have hν_pos := mmnStationaryMeasure_singleton_pos hn hlam hmu hstab
  have hinv := invariant_mmnUnifKernel hn hlam hmu hstab
  let toLpK : Lp ℝ 2 ν → Lp ℝ 2 ν :=
    fun u ↦ (memLp_markovStepOp_of_invariant hν_pos hinv (Lp.memLp u)).1.toLp _
  have htoLpK : ∀ u q, (toLpK u : ℕ → ℝ) q = markovStepOp (mmnUnifKernel n lam mu) u q :=
    fun u q ↦ eq_of_ae_eq_of_singleton_pos hν_pos
      ((memLp_markovStepOp_of_invariant hν_pos hinv (Lp.memLp u)).1.coeFn_toLp) q
  refine LinearMap.mkContinuous
    { toFun := toLpK
      map_add' := fun u v ↦ Lp.ext (ae_of_all _ fun q ↦ by
        rw [htoLpK (u + v) q, eq_of_ae_eq_of_singleton_pos hν_pos (Lp.coeFn_add (toLpK u) (toLpK v))
          q, Pi.add_apply, htoLpK u q, htoLpK v q,
          markovStepOp_congr _ (ae_of_all _ fun y ↦
            eq_of_ae_eq_of_singleton_pos hν_pos (Lp.coeFn_add u v) y),
          markovStepOp_add _
            ((memLp_kernel_of_invariant hν_pos hinv (Lp.memLp u) q).integrable one_le_two)
            ((memLp_kernel_of_invariant hν_pos hinv (Lp.memLp v) q).integrable one_le_two)])
      map_smul' := fun c u ↦ Lp.ext (ae_of_all _ fun q ↦ by
        rw [htoLpK (c • u) q, RingHom.id_apply,
          eq_of_ae_eq_of_singleton_pos hν_pos (Lp.coeFn_smul c (toLpK u)) q,
          Pi.smul_apply, smul_eq_mul, htoLpK u q,
          markovStepOp_congr _ (ae_of_all _ fun y ↦
            eq_of_ae_eq_of_singleton_pos hν_pos (Lp.coeFn_smul c u) y),
          markovStepOp_smul]) }
    1 fun u ↦ by
      rw [one_mul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ∀ w : Lp ℝ 2 ν, ‖w‖ ^ 2 = ∫ q, (w q) ^ 2 ∂ν := fun w ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; simp [sq])
      have hle : ‖toLpK u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [hsq (toLpK u), hsq u, show ∫ q, (toLpK u q) ^ 2 ∂ν =
            ∫ q, (markovStepOp (mmnUnifKernel n lam mu) u q) ^ 2 ∂ν from
          integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; rw [htoLpK u q])]
        exact (memLp_markovStepOp_of_invariant hν_pos hinv (Lp.memLp u)).2
      nlinarith [norm_nonneg (toLpK u), norm_nonneg u]

private lemma mmnUnifOp_apply_eval (u : Lp ℝ 2 (mmnStationaryMeasure n lam mu)) (q : ℕ) :
    (mmnUnifOp hn hlam hmu hstab u : ℕ → ℝ) q = markovStepOp (mmnUnifKernel n lam mu) u q := by
  have := isMarkovKernel_mmnUnifKernel n hlam hmu.le
  exact eq_of_ae_eq_of_singleton_pos (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab)
    ((memLp_markovStepOp_of_invariant (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab)
      (invariant_mmnUnifKernel hn hlam hmu hstab) (Lp.memLp u)).1.coeFn_toLp) q

private lemma mmnUnifOp_pow_apply_eval (k : ℕ)
    (u : Lp ℝ 2 (mmnStationaryMeasure n lam mu)) (q : ℕ) :
    ((mmnUnifOp hn hlam hmu hstab ^ k) u : ℕ → ℝ) q =
      ∫ y, u y ∂((mmnUnifKernel n lam mu ^ k) q) := by
  have := isMarkovKernel_mmnUnifKernel n hlam hmu.le
  induction k generalizing q with
  | zero => simp only [pow_zero, one_apply_eq_self, Kernel.one_def, Kernel.id_apply, integral_dirac]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mmnUnifOp_apply_eval hn hlam hmu hstab, markovStepOp_apply]
    have hcomp : (mmnUnifKernel n lam mu ^ (k + 1)) q =
        ((mmnUnifKernel n lam mu ^ k) ∘ₖ mmnUnifKernel n lam mu) q := by rw [pow_succ]; rfl
    have hint : Integrable u (((mmnUnifKernel n lam mu ^ k) ∘ₖ mmnUnifKernel n lam mu) q) := by
      rw [← hcomp]
      exact (memLp_kernel_of_invariant (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab)
        ((invariant_mmnUnifKernel hn hlam hmu hstab).pow (k + 1)) (Lp.memLp u) q).integrable
        one_le_two
    rw [hcomp, Kernel.integral_comp hint]; exact integral_congr_ae (ae_of_all _ fun y ↦ ih y)

private noncomputable def mmnGenOp :
    Lp ℝ 2 (mmnStationaryMeasure n lam mu) →L[ℝ] Lp ℝ 2 (mmnStationaryMeasure n lam mu) :=
  (mmnUnifRate n lam mu) • (mmnUnifOp hn hlam hmu hstab - ContinuousLinearMap.id ℝ _)

private lemma mmnGenOp_apply_eval (u : Lp ℝ 2 (mmnStationaryMeasure n lam mu)) (q : ℕ) :
    (mmnGenOp hn hlam hmu hstab u : ℕ → ℝ) q = mmnGenerator n lam mu u q := by
  have hν_pos := mmnStationaryMeasure_singleton_pos hn hlam hmu hstab
  dsimp only [mmnGenOp]
  rw [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    eq_of_ae_eq_of_singleton_pos hν_pos (Lp.coeFn_smul (mmnUnifRate n lam mu) _) q,
    Pi.smul_apply, smul_eq_mul,
    eq_of_ae_eq_of_singleton_pos hν_pos (Lp.coeFn_sub _ _) q, Pi.sub_apply,
    mmnUnifOp_apply_eval hn hlam hmu hstab u q, ← markovDiffGenerator_apply,
    mmnUnifRate_mul_markovDiffGenerator n hlam hmu.le]

private lemma mmnGenOp_isSymmetric :
    (mmnGenOp hn hlam hmu hstab : Lp ℝ 2 (mmnStationaryMeasure n lam mu) →ₗ[ℝ] _).IsSymmetric := by
  have := isMarkovKernel_mmnUnifKernel n hlam hmu.le
  intro u v
  have hKsym : ⟪mmnUnifOp hn hlam hmu hstab u, v⟫_ℝ = ⟪u, mmnUnifOp hn hlam hmu hstab v⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def,
      show ∫ q, ⟪(mmnUnifOp hn hlam hmu hstab u : ℕ → ℝ) q, v q⟫_ℝ ∂_ =
          ∫ q, markovStepOp (mmnUnifKernel n lam mu) u q * v q ∂(mmnStationaryMeasure n lam mu) from
        integral_congr_ae (ae_of_all _ fun q ↦ by
          dsimp only; rw [mmnUnifOp_apply_eval hn hlam hmu hstab, real_inner_eq_re_inner,
            RCLike.re_to_real, RCLike.inner_apply, conj_trivial, mul_comm]),
      show ∫ q, ⟪u q, (mmnUnifOp hn hlam hmu hstab v : ℕ → ℝ) q⟫_ℝ ∂_ =
          ∫ q, u q * markovStepOp (mmnUnifKernel n lam mu) v q ∂(mmnStationaryMeasure n lam mu) from
        integral_congr_ae (ae_of_all _ fun q ↦ by
          dsimp only; rw [mmnUnifOp_apply_eval hn hlam hmu hstab, real_inner_eq_re_inner,
            RCLike.re_to_real, RCLike.inner_apply, conj_trivial, mul_comm])]
    exact (integral_mul_markovStepOp_of_reversible
      (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab)
      (isReversible_mmnUnifKernel hn hlam hmu hstab) (Lp.memLp u) (Lp.memLp v)).symm
  dsimp only [ContinuousLinearMap.coe_coe, mmnGenOp]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, conj_trivial, hKsym]

private lemma exp_mmnGenOp_apply_eval {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) (q : ℕ) :
    (NormedSpace.exp (t • mmnGenOp hn hlam hmu hstab) (hf.toLp f) : ℕ → ℝ) q =
      mmnSemigroup n lam mu t f q := by
  set ν := mmnStationaryMeasure n lam mu; set Λ := mmnUnifRate n lam mu
  set K_op := mmnUnifOp hn hlam hmu hstab; set L_op := mmnGenOp hn hlam hmu hstab
  set u := hf.toLp f
  have hν_prob := isProbabilityMeasure_mmnStationaryMeasure hn hlam hmu hstab
  have hν_pos := mmnStationaryMeasure_singleton_pos hn hlam hmu hstab
  have hr : 0 ≤ Λ * t := mul_nonneg (mmnUnifRate_pos n hlam hmu.le).le ht
  have hu_eq : ∀ y, u y = f y := fun y ↦ eq_of_ae_eq_of_singleton_pos hν_pos hf.coeFn_toLp y
  have hexp_split : NormedSpace.exp (t • L_op) =
      Real.exp (-(Λ * t)) • NormedSpace.exp ((Λ * t) • K_op) := by
    let +nondep : NormedAlgebra ℚ (Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) := .restrictScalars ℚ ℝ _
    rw [show t • L_op = (-(Λ * t)) • (1 : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) + (Λ * t) • K_op by
        dsimp only [L_op, mmnGenOp]
        rw [smul_smul, mul_comm t Λ, smul_sub, sub_eq_neg_add, ← neg_smul]; rfl,
      NormedSpace.exp_add_of_commute (((Commute.one_left K_op).smul_left _).smul_right _),
      NormedSpace.exp_real_smul_one, smul_mul_assoc, one_mul]
  have hsum_u : HasSum (fun k : ℕ ↦
      (Real.exp (-(Λ * t)) * (Λ * t) ^ k / (k.factorial : ℝ)) • (K_op ^ k) u)
      (NormedSpace.exp (t • L_op) u) := by
    have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((Λ * t) • K_op)).map
      (ContinuousLinearMap.apply ℝ (Lp ℝ 2 ν) u)
      (ContinuousLinearMap.continuous _)).const_smul (Real.exp (-(Λ * t)))
    rw [ContinuousLinearMap.apply_apply, show Real.exp (-(Λ * t)) •
      (NormedSpace.exp ((Λ * t) • K_op) u) = NormedSpace.exp (t • L_op) u by
        rw [hexp_split, smul_apply]] at h1
    exact h1.congr_fun fun k ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply, smul_pow,
        smul_smul]; congr 1; ring
  have hmem_ind : MemLp (({q} : Set ℕ).indicator fun _ ↦ (1 : ℝ)) 2 ν :=
    memLp_indicator_const 2 (measurableSet_singleton q).nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top ν {q}))
  set eq_lp := hmem_ind.toLp _
  have heval_inner : ∀ w : Lp ℝ 2 ν, ⟪eq_lp, w⟫_ℝ = ν.real {q} * w q := fun w ↦ by
    rw [L2.inner_def, show ∫ x, ⟪eq_lp x, w x⟫_ℝ ∂ν =
        ∫ x, ({q} : Set ℕ).indicator (fun y ↦ w y) x ∂ν from integral_congr_ae (by
      filter_upwards [hmem_ind.coeFn_toLp] with x hx
      rw [hx, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial]
      by_cases hxq : x = q
      · subst hxq; simp
      · simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxq)]),
      integral_indicator (measurableSet_singleton q), integral_singleton, smul_eq_mul]
  have hsum_pt : HasSum (fun k : ℕ ↦
      (Real.exp (-(Λ * t)) * (Λ * t) ^ k / (k.factorial : ℝ)) *
        ∫ y, f y ∂((mmnUnifKernel n lam mu ^ k) q))
      ((NormedSpace.exp (t • L_op) u : ℕ → ℝ) q) := by
    have hinner := hsum_u.map (innerSL ℝ eq_lp) (innerSL ℝ eq_lp).continuous
    rw [innerSL_apply_apply, heval_inner] at hinner
    have hscaled : HasSum (fun k : ℕ ↦
        ν.real {q} * ((Real.exp (-(Λ * t)) * (Λ * t) ^ k / (k.factorial : ℝ)) *
          ∫ y, f y ∂((mmnUnifKernel n lam mu ^ k) q)))
        (ν.real {q} * (NormedSpace.exp (t • L_op) u : ℕ → ℝ) q) :=
      hinner.congr_fun fun k ↦ by
        rw [Function.comp_apply, innerSL_apply_apply, inner_smul_right, heval_inner,
          mmnUnifOp_pow_apply_eval hn hlam hmu hstab k u q,
          integral_congr_ae (ae_of_all _ hu_eq)]; ring
    have hνq_pos : 0 < ν.real {q} := by
      rw [mmnStationaryMeasure_real_singleton hn hlam hmu hstab q]
      exact mmnStationaryPMF_pos hn hlam hmu hstab q
    simpa only [inv_mul_cancel_left₀ hνq_pos.ne'] using hscaled.mul_left (ν.real {q})⁻¹
  have hsum_meas : HasSum (fun k : ℕ ↦
      (Real.exp (-(Λ * t)) * (Λ * t) ^ k / (k.factorial : ℝ)) *
        ∫ y, f y ∂((mmnUnifKernel n lam mu ^ k) q))
      (mmnSemigroup n lam mu t f q) := by
    have hint := integrable_mmnKernel_of_memLp hn hlam hmu hstab ht hf q
    rw [mmnKernel_apply_of_nonneg n lam mu ht q] at hint
    have hhs := hasSum_integral_measure hint
    rw [← mmnKernel_apply_of_nonneg n lam mu ht q] at hhs
    exact hhs.congr_fun fun k ↦ by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (poisson_weight_nonneg hr k), smul_eq_mul]
  exact hsum_pt.unique hsum_meas

private lemma inner_exp_mmnGenOp_self {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    ⟪NormedSpace.exp (t • mmnGenOp hn hlam hmu hstab) (hf.toLp f),
      NormedSpace.exp (t • mmnGenOp hn hlam hmu hstab) (hf.toLp f)⟫_ℝ =
      ∫ q, (mmnSemigroup n lam mu t f q) ^ 2 ∂(mmnStationaryMeasure n lam mu) := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun q ↦ by
    dsimp only; rw [exp_mmnGenOp_apply_eval hn hlam hmu hstab ht hf q,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

private lemma inner_neg_mmnGenOp_exp {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    ⟪(-mmnGenOp hn hlam hmu hstab)
        (NormedSpace.exp (t • mmnGenOp hn hlam hmu hstab) (hf.toLp f)),
      NormedSpace.exp (t • mmnGenOp hn hlam hmu hstab) (hf.toLp f)⟫_ℝ =
      mmnDirichletForm n lam mu (mmnSemigroup n lam mu t f) := by
  set w := NormedSpace.exp (t • mmnGenOp hn hlam hmu hstab) (hf.toLp f)
  have hw_eq : ∀ q, (w : ℕ → ℝ) q = mmnSemigroup n lam mu t f q :=
    exp_mmnGenOp_apply_eval hn hlam hmu hstab ht hf
  have hneg_eq : ∀ q, ((-mmnGenOp hn hlam hmu hstab) w : ℕ → ℝ) q =
      -mmnGenerator n lam mu (mmnSemigroup n lam mu t f) q := fun q ↦ by
    rw [neg_apply, eq_of_ae_eq_of_singleton_pos
      (mmnStationaryMeasure_singleton_pos hn hlam hmu hstab) (Lp.coeFn_neg _) q,
      Pi.neg_apply, mmnGenOp_apply_eval hn hlam hmu hstab w q]
    congr 1; simp only [mmnGenerator_apply, hw_eq]
  rw [L2.inner_def, integral_countable (L2.integrable_inner _ _),
    (mmnDirichletForm_eq_neg_inner hn hlam hmu hstab
      (memLp_mmnSemigroup hn hlam hmu hstab ht hf)).2]
  exact tsum_congr fun q ↦ by
    rw [mmnStationaryMeasure_real_singleton hn hlam hmu hstab q, smul_eq_mul, hneg_eq q, hw_eq q,
      real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial]; ring

/-- Right-hand / domain derivative on $[0, \infty)$ of the $L^2(\nu)$ second moment along the
$M/M/n$ semigroup for all $f \in L^2(\nu)$ and $t \ge 0$. -/
theorem hasDerivWithinAt_integral_sq_mmnSemigroup {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    HasDerivWithinAt
      (fun s ↦ ∫ q, (mmnSemigroup n lam mu s f q) ^ 2 ∂(mmnStationaryMeasure n lam mu))
      (-2 * mmnDirichletForm n lam mu (mmnSemigroup n lam mu t f)) (Set.Ici 0) t := by
  set L_op := mmnGenOp hn hlam hmu hstab
  have hd := ContinuousLinearMap.hasDerivAt_inner_exp_smul_apply_of_isSymmetric L_op
    (S := (1 : Lp ℝ 2 _ →L[ℝ] _)) (fun _ _ ↦ rfl) (hf.toLp f) t
  rw [show 2 * ⟪(1 : Lp ℝ 2 _ →L[ℝ] _) (L_op (NormedSpace.exp (t • L_op) (hf.toLp f))),
      NormedSpace.exp (t • L_op) (hf.toLp f)⟫_ℝ =
      -2 * mmnDirichletForm n lam mu (mmnSemigroup n lam mu t f) by
    rw [← inner_neg_mmnGenOp_exp hn hlam hmu hstab ht hf]
    simp only [one_apply_eq_self, neg_apply, inner_neg_left]; ring] at hd
  exact hd.hasDerivWithinAt.congr
    (fun _ hs ↦ by simpa only [one_apply_eq_self] using
      (inner_exp_mmnGenOp_self hn hlam hmu hstab hs hf).symm)
    (by simpa only [one_apply_eq_self] using (inner_exp_mmnGenOp_self hn hlam hmu hstab ht hf).symm)

/-- Continuity of $s \mapsto \int (P_s f)^2\,\mathrm{d}\nu$ on $[0, \infty)$ ($f \in L^2(\nu)$). -/
theorem continuousOn_integral_sq_mmnSemigroup
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    ContinuousOn (fun s ↦ ∫ q, (mmnSemigroup n lam mu s f q) ^ 2 ∂(mmnStationaryMeasure n lam mu))
      (Set.Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_integral_sq_mmnSemigroup hn hlam hmu hstab ht hf).continuousWithinAt

/-- Exact $L^2(\nu)$ energy dissipation derivative for every $f \in L^2(\nu)$ and $t > 0$. -/
theorem hasDerivAt_integral_sq_mmnSemigroup {t : ℝ} (ht : 0 < t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    HasDerivAt (fun s ↦ ∫ q, (mmnSemigroup n lam mu s f q) ^ 2 ∂(mmnStationaryMeasure n lam mu))
      (-2 * mmnDirichletForm n lam mu (mmnSemigroup n lam mu t f)) t :=
  (hasDerivWithinAt_integral_sq_mmnSemigroup hn hlam hmu hstab ht.le hf).hasDerivAt
    (Ici_mem_nhds ht)

private lemma variance_mmnSemigroup_eq_sub {s : ℝ} (hs : 0 ≤ s)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    variance (mmnSemigroup n lam mu s f) (mmnStationaryMeasure n lam mu) =
      (∫ q, (mmnSemigroup n lam mu s f q) ^ 2 ∂(mmnStationaryMeasure n lam mu)) -
        (∫ q, f q ∂(mmnStationaryMeasure n lam mu)) ^ 2 := by
  have := isProbabilityMeasure_mmnStationaryMeasure hn hlam hmu hstab
  rw [variance_eq_sub (memLp_mmnSemigroup hn hlam hmu hstab hs hf),
    integral_mmnSemigroup_eq hn hlam hmu hstab hs hf]; rfl

/-- Right-hand / domain derivative on $[0, \infty)$ of the stationary variance along the $M/M/n$
semigroup for all $f \in L^2(\nu)$ and $t \ge 0$. -/
theorem hasDerivWithinAt_variance_mmnSemigroup {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    HasDerivWithinAt
      (fun s ↦ variance (mmnSemigroup n lam mu s f) (mmnStationaryMeasure n lam mu))
      (-2 * mmnDirichletForm n lam mu (mmnSemigroup n lam mu t f)) (Set.Ici 0) t :=
  ((hasDerivWithinAt_integral_sq_mmnSemigroup hn hlam hmu hstab ht hf).sub_const _).congr
    (fun _ hs ↦ variance_mmnSemigroup_eq_sub hn hlam hmu hstab hs hf)
    (variance_mmnSemigroup_eq_sub hn hlam hmu hstab ht hf)

/-- Continuity of $s \mapsto \mathrm{Var}_\nu(P_s f)$ on $[0, \infty)$ for $f \in L^2(\nu)$. -/
theorem continuousOn_variance_mmnSemigroup
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    ContinuousOn (fun s ↦ variance (mmnSemigroup n lam mu s f) (mmnStationaryMeasure n lam mu))
      (Set.Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_variance_mmnSemigroup hn hlam hmu hstab ht hf).continuousWithinAt

/-- Exact stationary variance dissipation derivative for every $f \in L^2(\nu)$ and $t > 0$. -/
theorem hasDerivAt_variance_mmnSemigroup {t : ℝ} (ht : 0 < t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    HasDerivAt (fun s ↦ variance (mmnSemigroup n lam mu s f) (mmnStationaryMeasure n lam mu))
      (-2 * mmnDirichletForm n lam mu (mmnSemigroup n lam mu t f)) t :=
  (hasDerivWithinAt_variance_mmnSemigroup hn hlam hmu hstab ht.le hf).hasDerivAt (Ici_mem_nhds ht)

/-- Right-hand / domain derivative on $[0, \infty)$ of the Dirichlet form along the $M/M/n$
semigroup for all $f \in L^2(\nu)$ and $t \ge 0$. -/
theorem hasDerivWithinAt_mmnDirichletForm_mmnSemigroup {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    HasDerivWithinAt (fun s ↦ mmnDirichletForm n lam mu (mmnSemigroup n lam mu s f))
      (-2 * ∑' q : ℕ, mmnStationaryPMF n lam mu q *
        (mmnGenerator n lam mu (mmnSemigroup n lam mu t f) q) ^ 2) (Set.Ici 0) t := by
  set ν := mmnStationaryMeasure n lam mu; set L_op := mmnGenOp hn hlam hmu hstab
  set w := NormedSpace.exp (t • L_op) (hf.toLp f)
  have hw_eq : ∀ q, (w : ℕ → ℝ) q = mmnSemigroup n lam mu t f q :=
    exp_mmnGenOp_apply_eval hn hlam hmu hstab ht hf
  have hSymL := mmnGenOp_isSymmetric hn hlam hmu hstab
  have hSymNeg : ((-L_op : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).IsSymmetric :=
    fun u v ↦ by
      simp only [ContinuousLinearMap.coe_coe, neg_apply, inner_neg_left, inner_neg_right]
      exact congrArg Neg.neg (hSymL u v)
  have hd := ContinuousLinearMap.hasDerivAt_inner_exp_smul_apply_of_isSymmetric L_op hSymNeg
    (hf.toLp f) t
  rw [show 2 * ⟪(-L_op) (L_op w), w⟫_ℝ = -2 * ∑' q : ℕ, mmnStationaryPMF n lam mu q *
      (mmnGenerator n lam mu (mmnSemigroup n lam mu t f) q) ^ 2 by
    rw [neg_apply, inner_neg_left, hSymL.apply_clm, L2.inner_def,
      integral_countable (L2.integrable_inner _ _),
      show (∑' q : ℕ, ν.real {q} • ⟪(L_op w : ℕ → ℝ) q, (L_op w : ℕ → ℝ) q⟫_ℝ) =
          ∑' q : ℕ, mmnStationaryPMF n lam mu q *
            (mmnGenerator n lam mu (mmnSemigroup n lam mu t f) q) ^ 2 from tsum_congr fun q ↦ by
        rw [mmnStationaryMeasure_real_singleton hn hlam hmu hstab q, smul_eq_mul,
          real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
          mmnGenOp_apply_eval hn hlam hmu hstab w q]
        congr 2; simp only [mmnGenerator_apply, hw_eq]]; ring] at hd
  exact hd.hasDerivWithinAt.congr
    (fun _ hs ↦ (inner_neg_mmnGenOp_exp hn hlam hmu hstab hs hf).symm)
    (inner_neg_mmnGenOp_exp hn hlam hmu hstab ht hf).symm

/-- Continuity of $s \mapsto \mathcal{E}_{n,\lambda,\mu}(P_s f)$ on $[0, \infty)$ for
$f \in L^2(\nu)$. -/
theorem continuousOn_mmnDirichletForm_mmnSemigroup
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    ContinuousOn (fun s ↦ mmnDirichletForm n lam mu (mmnSemigroup n lam mu s f)) (Set.Ici 0) :=
  fun _ ht ↦
    (hasDerivWithinAt_mmnDirichletForm_mmnSemigroup hn hlam hmu hstab ht hf).continuousWithinAt

/-- Exact Dirichlet-energy dissipation derivative for every $f \in L^2(\nu)$ and $t > 0$. -/
theorem hasDerivAt_mmnDirichletForm_mmnSemigroup {t : ℝ} (ht : 0 < t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (mmnStationaryMeasure n lam mu)) :
    HasDerivAt (fun s ↦ mmnDirichletForm n lam mu (mmnSemigroup n lam mu s f))
      (-2 * ∑' q : ℕ, mmnStationaryPMF n lam mu q *
        (mmnGenerator n lam mu (mmnSemigroup n lam mu t f) q) ^ 2) t :=
  (hasDerivWithinAt_mmnDirichletForm_mmnSemigroup hn hlam hmu hstab ht.le hf).hasDerivAt
    (Ici_mem_nhds ht)

end StableL2Dissipation

end DirichletFormAndDissipation

end ProbabilityTheory
