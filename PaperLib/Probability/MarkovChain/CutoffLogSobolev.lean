module

public import PaperLib.Probability.MarkovChain.CheegerMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Reversible.SpectralGapMixing
public import PaperLib.Probability.MarkovChain.ReversibleSpectral
public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import PaperLib.Probability.MarkovProcess.LocalPoincare
public import PaperLib.Probability.MarkovProcess.VarentropyCutoff
public import PaperLib.Probability.MixingCutoff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Total-Variation Cut-Off, Discrete Log-Sobolev Inequalities, and Hypercontractivity

This module develops three interconnected pillars of quantitative Markov chain mixing on finite
state spaces under standard Lean axioms (companion tensorization, Bakry–Émery `Γ_2` criteria,
and sharpness counterexamples live in `PaperLib.Probability.MarkovChain.BakryEmeryMixing`):

1. **Reversible Spectral Lower Bounds & Peres Product Condition Necessity**:
   Any mean-zero eigenvalue `μ` of a reversible Markov matrix satisfies
   `(1 / 2 : ℝ) * |μ| ^ k ≤ P.maxTvDist π k`, yielding `(1 / 2) * λ_* ^ k ≤ d(k)` and the
   necessity of the Peres product condition `t_mix(ε) / t_rel → ∞` (and `t n * γ_* → ∞`)
   whenever Diaconis–Aldous total-variation cut-off holds.
2. **Discrete Log-Sobolev Inequality and Spectral Gap**:
   We define `Matrix.discreteEntropy`, `Matrix.IsDiscreteLogSobolev`, and
   `Matrix.discreteLogSobolevConst` using `Matrix.dirichletEnergy`, proving `2 * α ≤ γ(P)` via
   a second-order expansion `f = 1 + ε g`.
3. **Stroock–Varopoulos Inequality, Hypercontractivity, and `log log` Mixing Bound**:
   We establish the continuous-exponent finite-state Stroock–Varopoulos inequality for
   reversible stochastic matrices with nonnegative weights `π`, Diaconis–Saloff-Coste
   $L^2 \to L^q$ hypercontractivity for `NormedSpace.exp (t • (P - 1))`, and the
   `log log (1 / π_min)` continuous-time mixing-time bound.

## Main declarations

* `Matrix.pow_abs_meanZeroEigenvalues_le_maxTvDist`,
  `Matrix.half_mul_pow_secondEigenvalueAbs_le_maxTvDist`: reversible eigenfunction and second
  eigenvalue modulus total-variation lower bounds.
* `Matrix.hasCutoff_tendsto_mul_absSpectralGap_atTop`,
  `Matrix.hasCutoff_tendsto_mixingTime_div_relaxationTime_atTop`: necessity of Peres's product
  condition under total-variation cut-off.
* `Matrix.discreteEntropy`, `Matrix.discreteEntropy_eq_sum_sub`,
  `Matrix.discreteEntropy_nonneg`, `Matrix.discreteEntropy_smul_nonneg`: discrete entropy
  functional and basic properties.
* `Matrix.IsDiscreteLogSobolev`, `Matrix.discreteLogSobolevConst`,
  `Matrix.discreteLogSobolevConst_nonneg`,
  `Matrix.isDiscreteLogSobolev_discreteLogSobolevConst`,
  `Matrix.le_discreteLogSobolevConst_iff`: discrete Log-Sobolev inequality and optimal constant.
* `Matrix.two_mul_le_spectralGap_of_isDiscreteLogSobolev`,
  `Matrix.two_mul_discreteLogSobolevConst_le_spectralGap`: spectral gap lower bound
  `2 * α ≤ P.spectralGap`.
* `Matrix.lqNorm`, `Matrix.stroock_varopoulos_inequality`: weighted $\ell^q(\pi)$ norm and
  continuous-exponent Stroock–Varopoulos inequality.
* `Matrix.isMarkovGenerator_sub_one`, `Matrix.isReversibleMeasure_exp_smul_sub_one`,
  `Matrix.l2Norm_exp_smul_sub_one_mulVec_le`, `Matrix.l2Var_exp_smul_sub_one_mulVec_le`:
  continuous-time Markov semigroup `NormedSpace.exp (t • (P - 1))` reversibility and $\ell^2(\pi)$
  contraction.
* `Matrix.lqNorm_exp_smul_sub_one_mulVec_le_l2Norm`,
  `Matrix.l2Norm_exp_smul_sub_one_mulVec_le_lpNorm`: Diaconis–Saloff-Coste hypercontractivity.
* `Matrix.ctmcMaxTvDist_sub_one_le_log_log`, `Matrix.ctmcMixingTime_sub_one_le_log_log`:
  continuous-time `log log (1 / π_min)` mixing-time bound.
-/
public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

/-! ### 1. Reversible Eigenfunction Lower Bounds and Peres Product Condition -/

namespace Matrix

section ReversiblePeres

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Reversible eigenfunction total-variation lower bound: for any mean-zero eigenvalue `μ` of a
reversible stochastic matrix `P` with strictly positive stationary distribution `π`,
`(1 / 2 : ℝ) * |μ| ^ k ≤ P.maxTvDist π k`. -/
theorem pow_abs_meanZeroEigenvalues_le_maxTvDist {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (k : ℕ) :
    (1 / 2 : ℝ) * |meanZeroEigenvalues hP hrev hπ j| ^ k ≤ P.maxTvDist π k := by
  have : Nonempty S := hπ_prob.nonempty
  let f := rightEigenvec hP hrev hπ j; let r := meanZeroEigenvalues hP hrev hπ j
  have hpow : P ^ k *ᵥ f = (r ^ k) • f := Nat.rec (by simp) (fun m ih ↦ by
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, mulVec_rightEigenvec hP hrev hπ j,
      smul_smul, ← pow_succ]) k
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' univ_nonempty (fun x : S ↦ |f x|)
  set M : ℝ := |f x₀|
  have hM_ge (y : S) : |f y| ≤ M := hx₀.symm ▸ le_sup' (fun x : S ↦ |f x|) (mem_univ y)
  have hM_pos : 0 < M := lt_of_le_of_ne (abs_nonneg _) fun hM0 ↦
    rightEigenvec_ne_zero hP hrev hπ j (funext fun y ↦ abs_eq_zero.mp
      (le_antisymm ((hM_ge y).trans hM0.symm.le) (abs_nonneg _)))
  have hmean : ∑ y : S, π y * f y = 0 := pi_dotProduct_rightEigenvec hP hrev hπ j
  have hdiff : |(P ^ k *ᵥ f) x₀| ≤ M * (2 * tvDistVec ((P ^ k) x₀) π) := calc
    |(P ^ k *ᵥ f) x₀| = |∑ y : S, ((P ^ k) x₀ y - π y) * f y| := by
      simp only [mulVec, dotProduct, sub_mul, sum_sub_distrib, hmean, sub_zero]
    _ ≤ ∑ y : S, |(P ^ k) x₀ y - π y| * M := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun y _ ↦ (abs_mul ((P ^ k) x₀ y - π y) (f y)).symm ▸
          mul_le_mul_of_nonneg_left (hM_ge y) (abs_nonneg _))
    _ = M * (2 * tvDistVec ((P ^ k) x₀) π) := by rw [← sum_mul, tvDistVec_apply]; ring
  have hlhs : |(P ^ k *ᵥ f) x₀| = M * |r| ^ k := by
    rw [hpow, Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow, mul_comm]
  have htv : tvDistVec ((P ^ k) x₀) π ≤ P.maxTvDist π k :=
    (maxTvDist_eq_sup' P π k).symm ▸ le_sup' (fun x : S ↦ tvDistVec ((P ^ k) x) π) (mem_univ x₀)
  linarith [le_of_mul_le_mul_left (hlhs ▸ hdiff.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left htv (by norm_num)) hM_pos.le)) hM_pos]

/-- Whenever `1 < Fintype.card S`, a reversible Markov matrix satisfies
`(1 / 2 : ℝ) * P.secondEigenvalueAbs ^ k ≤ P.maxTvDist π k`. -/
theorem half_mul_pow_secondEigenvalueAbs_le_maxTvDist {P : Matrix S S ℝ} {π : S → ℝ}
    (hcard : 1 < Fintype.card S) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (k : ℕ) :
    (1 / 2 : ℝ) * P.secondEigenvalueAbs ^ k ≤ P.maxTvDist π k := by
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hcard
  linarith [pow_secondEigenvalueAbs_le_two_mul_maxTvDist hP hrev hπ_prob hπ k]

private lemma eventually_one_lt_card_of_hasCutoff {S : ℕ → Type*} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] {P : ∀ n, Matrix (S n) (S n) ℝ} {π : ∀ n, S n → ℝ}
    {t : ℕ → ℝ} (hP : ∀ n, IsStochasticMatrix (P n))
    (hrev : ∀ n, IsReversibleMeasure (P n) (π n)) (hπ : ∀ n, IsProbDist (π n))
    (hc : HasCutoff (fun n k ↦ (P n).maxTvDist (π n) k) t) :
    ∀ᶠ n in atTop, 1 < Fintype.card (S n) := by
  filter_upwards [(hc.tendsto_lower (ε := 1 / 2) (by norm_num) (by norm_num)).eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  by_contra hle; push Not at hle
  have hsub : Subsingleton (S n) := Fintype.card_le_one_iff_subsingleton.mp hle
  have hzero (k : ℕ) : (P n).maxTvDist (π n) k = 0 := le_antisymm
    (maxTvDist_le_of_forall le_rfl fun ν hν ↦ by
      have heq : ν = π n := funext fun x ↦ by
        have h1 := hν.sum_eq_one; have h2 := (hπ n).sum_eq_one
        simp only [Finset.sum_eq_single x (fun y _ hy ↦ absurd (Subsingleton.elim y x) hy)
          (fun hx' ↦ absurd (mem_univ x) hx')] at h1 h2; linarith
      rw [heq, (isStationaryMeasure_iff ((P n) ^ k) (π n)).mp
        (((hrev n).isStationaryMeasure (hP n)).pow k), tvDistVec_self]) (maxTvDist_nonneg _ _ _)
  rw [hzero] at hn; linarith

private lemma hasCutoff_shift {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ} (hc : HasCutoff d t) (N : ℕ) :
    HasCutoff (fun m k ↦ d (m + N) k) (fun m ↦ t (m + N)) := by
  rw [hasCutoff_iff] at hc ⊢
  exact ⟨hc.1.comp (tendsto_add_atTop_nat N),
    fun ε h0 h1 ↦ (hc.2.1 ε h0 h1).comp (tendsto_add_atTop_nat N),
    fun ε h0 h1 ↦ (hc.2.2 ε h0 h1).comp (tendsto_add_atTop_nat N)⟩

/-- **Peres Product Condition Necessity (cut-off scale)**: if a sequence of finite reversible
primitive Markov chains `(P n, π n)` exhibits Diaconis–Aldous total-variation cut-off at scale
`t n`, then `t n * (P n).absSpectralGap → ∞`. -/
theorem hasCutoff_tendsto_mul_absSpectralGap_atTop {S : ℕ → Type*} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] {P : ∀ n, Matrix (S n) (S n) ℝ} {π : ∀ n, S n → ℝ}
    {t : ℕ → ℝ} (hP : ∀ n, IsStochasticMatrix (P n)) (hPrim : ∀ n, (P n).IsPrimitive)
    (hrev : ∀ n, IsReversibleMeasure (P n) (π n)) (hπ : ∀ n, IsProbDist (π n))
    (hc : HasCutoff (fun n k ↦ (P n).maxTvDist (π n) k) t) :
    Tendsto (fun n ↦ t n * (P n).absSpectralGap) atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_one_lt_card_of_hasCutoff hP hrev hπ hc)
  have hshift := (hasCutoff_shift hc N).tendsto_mul_one_sub_atTop
    (lam := fun m ↦ (P (m + N)).secondEigenvalueAbs) (c₀ := 1 / 2) (by norm_num)
    fun m k ↦ half_mul_pow_secondEigenvalueAbs_le_maxTvDist (hN _ (Nat.le_add_left N m))
      (hP (m + N)) (hrev (m + N)) (hπ (m + N))
      ((hπ (m + N)).pos_of_isIrreducible_of_isStationaryMeasure (hPrim (m + N)).isIrreducible
        ((hrev (m + N)).isStationaryMeasure (hP (m + N)))) k
  simp_rw [← absSpectralGap_def] at hshift
  exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- **Peres Product Condition Necessity (mixing-to-relaxation ratio)**: if a sequence of finite
reversible primitive Markov chains `(P n, π n)` exhibits Diaconis–Aldous total-variation cut-off,
then for every `ε ∈ Set.Ioo 0 1`, `(P n).mixingTime (π n) ε / (P n).relaxationTime → ∞`. -/
theorem hasCutoff_tendsto_mixingTime_div_relaxationTime_atTop {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] {P : ∀ n, Matrix (S n) (S n) ℝ}
    {π : ∀ n, S n → ℝ} {t : ℕ → ℝ} (hP : ∀ n, IsStochasticMatrix (P n))
    (hPrim : ∀ n, (P n).IsPrimitive) (hrev : ∀ n, IsReversibleMeasure (P n) (π n))
    (hπ : ∀ n, IsProbDist (π n)) (hc : HasCutoff (fun n k ↦ (P n).maxTvDist (π n) k) t)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ ((P n).mixingTime (π n) ε : ℝ) / (P n).relaxationTime) atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_one_lt_card_of_hasCutoff hP hrev hπ hc)
  have hshift := (hasCutoff_shift hc N).tendsto_profileMixingTime_mul_one_sub_atTop
    (lam := fun m ↦ (P (m + N)).secondEigenvalueAbs) (c₀ := 1 / 2)
    (fun m ↦ maxTvDist_antitone (hP (m + N)) ((hrev (m + N)).isStationaryMeasure (hP (m + N))))
    (by norm_num) (fun m k ↦ half_mul_pow_secondEigenvalueAbs_le_maxTvDist
      (hN _ (Nat.le_add_left N m)) (hP (m + N)) (hrev (m + N)) (hπ (m + N))
      ((hπ (m + N)).pos_of_isIrreducible_of_isStationaryMeasure (hPrim (m + N)).isIrreducible
        ((hrev (m + N)).isStationaryMeasure (hP (m + N)))) k) hε.1 hε.2
  refine (tendsto_add_atTop_iff_nat N).mp (hshift.congr fun m ↦ ?_)
  rw [← absSpectralGap_def, relaxationTime_def, one_div, div_inv_eq_mul]; rfl

end ReversiblePeres

/-! ### 2. Discrete Entropy, Dirichlet Energy, Log-Sobolev Inequality, and Spectral Gap -/

section DiscreteLogSobolev

variable {S : Type*} [Fintype S]

/-- Discrete entropy of a nonnegative observable `g : S → ℝ` with respect to weights `π : S → ℝ`:
`∑ x, π x * g x * Real.log (g x / ∑ y, π y * g y)`, guarded to `0` when
`¬ (∀ x, 0 ≤ g x) ∨ ∑ y, π y * g y ≤ 0`, with `0 * Real.log 0 = 0`. -/
@[expose] noncomputable def discreteEntropy (π : S → ℝ) (g : S → ℝ) : ℝ :=
  if (∀ x, 0 ≤ g x) ∧ 0 < ∑ y : S, π y * g y then
    ∑ x : S, π x * g x * Real.log (g x / ∑ y : S, π y * g y)
  else 0

lemma discreteEntropy_def (π : S → ℝ) (g : S → ℝ) :
    discreteEntropy π g =
      if (∀ x, 0 ≤ g x) ∧ 0 < ∑ y : S, π y * g y then
        ∑ x : S, π x * g x * Real.log (g x / ∑ y : S, π y * g y)
      else 0 := rfl

lemma discreteEntropy_eq_sum {π g : S → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hm : 0 < ∑ y : S, π y * g y) :
    discreteEntropy π g = ∑ x : S, π x * g x * Real.log (g x / ∑ y : S, π y * g y) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hg, hm⟩ h

lemma discreteEntropy_eq_zero_of_neg {π g : S → ℝ}
    (h : ¬ ((∀ x, 0 ≤ g x) ∧ 0 < ∑ y : S, π y * g y)) :
    discreteEntropy π g = 0 := ite_eq_right_iff.mpr fun h' ↦ absurd h' h

@[simp, grind =]
lemma discreteEntropy_zero (π : S → ℝ) : discreteEntropy π 0 = 0 :=
  discreteEntropy_eq_zero_of_neg (by simp)

lemma discreteEntropy_const {π : S → ℝ} (hπ : IsProbDist π) (c : ℝ) :
    discreteEntropy π (fun _ ↦ c) = 0 := by
  have hm : ∑ y : S, π y * c = c := by rw [← sum_mul, hπ.sum_eq_one, one_mul]
  by_cases hc : 0 < c
  · rw [discreteEntropy_eq_sum (fun _ ↦ hc.le) (hm.symm ▸ hc), hm]; simp [div_self hc.ne']
  · exact discreteEntropy_eq_zero_of_neg fun ⟨_, h⟩ ↦ hc (hm ▸ h)

/-- Alternate form of `discreteEntropy` separating the mean-log term:
`discreteEntropy π g = ∑ x, π x * g x * log (g x) - (∑ y, π y * g y) * log (∑ y, π y * g y)`
when `∀ x, 0 ≤ g x` and `0 < ∑ y, π y * g y`. -/
theorem discreteEntropy_eq_sum_sub {π g : S → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hm : 0 < ∑ y : S, π y * g y) :
    discreteEntropy π g =
      ∑ x : S, π x * g x * Real.log (g x) -
        (∑ y : S, π y * g y) * Real.log (∑ y : S, π y * g y) := by
  set m := ∑ y : S, π y * g y
  rw [discreteEntropy_eq_sum hg hm]
  have hpt (x : S) : π x * g x * Real.log (g x / m) =
      π x * g x * Real.log (g x) - π x * g x * Real.log m := by
    rcases eq_or_lt_of_le (hg x) with hx0 | hxpos
    · simp [← hx0]
    · rw [Real.log_div hxpos.ne' hm.ne']; ring
  rw [sum_congr rfl fun x _ ↦ hpt x, sum_sub_distrib, ← sum_mul]

/-- Nonnegativity of `discreteEntropy` under a probability distribution `π`. -/
theorem discreteEntropy_nonneg {π : S → ℝ} (hπ : IsProbDist π) (g : S → ℝ) :
    0 ≤ discreteEntropy π g := by
  by_cases hcond : (∀ x, 0 ≤ g x) ∧ 0 < ∑ y : S, π y * g y
  · rcases hcond with ⟨hg, hm⟩; set m := ∑ y : S, π y * g y
    rw [discreteEntropy_eq_sum hg hm]
    have hpt (x : S) : π x * (g x / m - 1) ≤ π x * (g x / m * Real.log (g x / m)) :=
      mul_le_mul_of_nonneg_left (by
        have hnl := Real.negMulLog_le_one_sub_self (div_nonneg (hg x) hm.le)
        rw [Real.negMulLog_eq_neg] at hnl; linarith) (hπ.nonneg x)
    have hsum : 0 ≤ ∑ x : S, π x * (g x / m * Real.log (g x / m)) := by
      calc (0 : ℝ) = (∑ x : S, π x * g x) / m - ∑ x : S, π x := by
            rw [div_self hm.ne', hπ.sum_eq_one, sub_self]
        _ = ∑ x : S, π x * (g x / m - 1) := by
            simp_rw [mul_sub, mul_one, sum_sub_distrib, sum_div, mul_div_assoc]
        _ ≤ ∑ x : S, π x * (g x / m * Real.log (g x / m)) := sum_le_sum fun x _ ↦ hpt x
    rw [show ∑ x : S, π x * g x * Real.log (g x / m) =
        m * ∑ x : S, π x * (g x / m * Real.log (g x / m)) by
      rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by field_simp [hm.ne']]
    exact mul_nonneg hm.le hsum
  · rw [discreteEntropy_eq_zero_of_neg hcond]

/-- Positive homogeneity of `discreteEntropy` for `0 ≤ c`. -/
lemma discreteEntropy_smul_nonneg (π : S → ℝ) {c : ℝ} (hc : 0 ≤ c) (g : S → ℝ) :
    discreteEntropy π (c • g) = c * discreteEntropy π g := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · have hsum_c : ∑ y : S, π y * (c • g) y = c * ∑ y : S, π y * g y := by
      rw [mul_sum]; refine sum_congr rfl fun y _ ↦ ?_; simp [smul_eq_mul]; ring
    by_cases hcond : (∀ x, 0 ≤ g x) ∧ 0 < ∑ y : S, π y * g y
    · rcases hcond with ⟨hg, hm⟩
      have hcg : ∀ x, 0 ≤ (c • g) x := fun x ↦ mul_nonneg hc (hg x)
      have hcm : 0 < ∑ y : S, π y * (c • g) y := hsum_c.symm ▸ mul_pos hcpos hm
      rw [discreteEntropy_eq_sum hcg hcm, discreteEntropy_eq_sum hg hm, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [hsum_c, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hcpos.ne']; ring
    · have hcneg : ¬ ((∀ x, 0 ≤ (c • g) x) ∧ 0 < ∑ y : S, π y * (c • g) y) := fun ⟨h1, h2⟩ ↦
        hcond ⟨fun x ↦ nonneg_of_mul_nonneg_right (h1 x) hcpos,
          pos_of_mul_pos_right (hsum_c ▸ h2) hcpos.le⟩
      rw [discreteEntropy_eq_zero_of_neg hcond, discreteEntropy_eq_zero_of_neg hcneg, mul_zero]

/-- **Discrete Log-Sobolev Inequality** with constant `α`:
`α * discreteEntropy π (fun x ↦ f x ^ 2) ≤ P.dirichletEnergy π f` for all `f : S → ℝ`. -/
@[expose] def IsDiscreteLogSobolev (P : Matrix S S ℝ) (π : S → ℝ) (α : ℝ) : Prop :=
  ∀ f : S → ℝ, α * discreteEntropy π (fun x ↦ f x ^ 2) ≤ P.dirichletEnergy π f

lemma isDiscreteLogSobolev_def (P : Matrix S S ℝ) (π : S → ℝ) (α : ℝ) :
    P.IsDiscreteLogSobolev π α =
      ∀ f : S → ℝ, α * discreteEntropy π (fun x ↦ f x ^ 2) ≤ P.dirichletEnergy π f := rfl

lemma isDiscreteLogSobolev_iff (P : Matrix S S ℝ) (π : S → ℝ) (α : ℝ) :
    P.IsDiscreteLogSobolev π α ↔
      ∀ f : S → ℝ, α * discreteEntropy π (fun x ↦ f x ^ 2) ≤ P.dirichletEnergy π f := Iff.rfl

/-- Optimal discrete Log-Sobolev constant `α(P, π)` defined as the variational infimum
`inf { P.dirichletEnergy π f / discreteEntropy π (f^2) | 0 < discreteEntropy π (f^2) }`,
guarded to `0` when no observable has strictly positive entropy. -/
@[expose] noncomputable def discreteLogSobolevConst (P : Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if ∃ f : S → ℝ, 0 < discreteEntropy π (fun x ↦ f x ^ 2) then
    sInf ((fun f : S → ℝ ↦ P.dirichletEnergy π f / discreteEntropy π (fun x ↦ f x ^ 2)) ''
      {f : S → ℝ | 0 < discreteEntropy π (fun x ↦ f x ^ 2)})
  else 0

lemma discreteLogSobolevConst_def (P : Matrix S S ℝ) (π : S → ℝ)
    [Decidable (∃ f : S → ℝ, 0 < discreteEntropy π (fun x ↦ f x ^ 2))] :
    P.discreteLogSobolevConst π =
      if ∃ f : S → ℝ, 0 < discreteEntropy π (fun x ↦ f x ^ 2) then
        sInf ((fun f : S → ℝ ↦ P.dirichletEnergy π f / discreteEntropy π (fun x ↦ f x ^ 2)) ''
          {f : S → ℝ | 0 < discreteEntropy π (fun x ↦ f x ^ 2)})
      else 0 := by dsimp [discreteLogSobolevConst]; congr 1

theorem discreteLogSobolevConst_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x) :
    0 ≤ P.discreteLogSobolevConst π := by
  classical
  rw [discreteLogSobolevConst_def]; split_ifs
  · exact Real.sInf_nonneg fun _ ⟨f, hf, h⟩ ↦ h ▸
      div_nonneg (P.dirichletEnergy_nonneg hP hstat hπ f) hf.le
  · exact le_rfl

theorem isDiscreteLogSobolev_discreteLogSobolevConst {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) :
    P.IsDiscreteLogSobolev π (P.discreteLogSobolevConst π) := by
  classical
  intro f
  by_cases hex : ∃ g : S → ℝ, 0 < discreteEntropy π (fun x ↦ g x ^ 2)
  · have hbdd : BddBelow ((fun g : S → ℝ ↦ P.dirichletEnergy π g /
        discreteEntropy π (fun x ↦ g x ^ 2)) ''
        {g : S → ℝ | 0 < discreteEntropy π (fun x ↦ g x ^ 2)}) :=
      ⟨0, fun _ ⟨g, hg, h⟩ ↦ h ▸ div_nonneg (P.dirichletEnergy_nonneg hP hstat hπ_prob.nonneg g)
        hg.le⟩
    rcases eq_or_lt_of_le (discreteEntropy_nonneg hπ_prob (fun x ↦ f x ^ 2)) with hf0 | hfpos
    · rw [← hf0, mul_zero]; exact P.dirichletEnergy_nonneg hP hstat hπ_prob.nonneg f
    · rw [discreteLogSobolevConst_def, ite_eq_left_iff.mpr fun h ↦ absurd hex h]
      exact (le_div_iff₀ hfpos).mp (csInf_le hbdd ⟨f, hfpos, rfl⟩)
  · rw [le_antisymm (not_lt.mp fun h ↦ hex ⟨f, h⟩) (discreteEntropy_nonneg hπ_prob _), mul_zero]
    exact P.dirichletEnergy_nonneg hP hstat hπ_prob.nonneg f

theorem le_discreteLogSobolevConst_iff {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    (hex : ∃ f : S → ℝ, 0 < discreteEntropy π (fun x ↦ f x ^ 2)) {α : ℝ} :
    α ≤ P.discreteLogSobolevConst π ↔ P.IsDiscreteLogSobolev π α := by
  classical
  refine ⟨fun h f ↦ (mul_le_mul_of_nonneg_right h (discreteEntropy_nonneg hπ_prob _)).trans
    (isDiscreteLogSobolev_discreteLogSobolevConst hP hstat hπ_prob f), fun h ↦ ?_⟩
  rw [discreteLogSobolevConst_def, ite_eq_left_iff.mpr fun h' ↦ absurd hex h']
  rcases hex with ⟨f₀, hf₀⟩
  exact le_csInf ⟨_, ⟨f₀, hf₀, rfl⟩⟩ fun _ ⟨f, hf, heq⟩ ↦ heq ▸ (le_div_iff₀ hf).mpr (h f)

private lemma log_one_sub_ge_neg_cube {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    -v - v ^ 2 / 2 - v ^ 3 ≤ Real.log (1 - v) := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt φ (-1 / (1 - t) + 1 + t + 3 * t ^ 2) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa [neg_div] using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log
        (by change (1 : ℝ) - t ≠ 0; linarith [ht.2])
    have hd2 : HasDerivAt (fun s ↦ s + s ^ 2 / 2 + s ^ 3) (1 + t + 3 * t ^ 2) t :=
      ((hasDerivAt_id t).add (by simpa using ((hasDerivAt_pow 2 t).div_const 2))).add
        (by simpa using hasDerivAt_pow 3 t)
    exact (hd1.add hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp [φ]; ring) |>.congr_deriv (by ring)
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · refine ((ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
        change (1 : ℝ) - t ≠ 0; linarith [ht.2]).add continuousOn_id).add
        ((continuousOn_id.pow 2).div_const 2) |>.add (continuousOn_id.pow 3)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht; rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
      have h1t : 0 < 1 - t := by linarith [ht.2]
      rw [show -1 / (1 - t) + 1 + t + 3 * t ^ 2 = t ^ 2 * (2 - 3 * t) / (1 - t) by
        field_simp [h1t.ne']; ring]
      exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht.2])) h1t.le
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hv0, hv1⟩ hv0
  dsimp [φ] at h0; rw [sub_zero, Real.log_one] at h0; linarith

private lemma one_add_sq_mul_log_ge {ε g M : ℝ} (hε : 0 < ε) (hg : |g| ≤ M)
    (hεM : ε * M ≤ 1 / 2) :
    2 * (ε * g) + 3 * ε ^ 2 * g ^ 2 - 18 * ε ^ 3 * M ^ 3 ≤
      (1 + ε * g) ^ 2 * Real.log ((1 + ε * g) ^ 2) := by
  set u := ε * g
  have hM0 : 0 ≤ M := (abs_nonneg g).trans hg
  have hu_abs : |u| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hε]; exact (mul_le_mul_of_nonneg_left hg hε.le).trans hεM
  have hlog : u - u ^ 2 / 2 - |u| ^ 3 ≤ Real.log (1 + u) := by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      linarith [ProbabilityTheory.log_one_add_ge_sub_half_sq hu0, pow_nonneg hu0 3]
    · have hv1 : -u ≤ 1 / 2 := by rwa [abs_of_neg hu0] at hu_abs
      rw [abs_of_neg hu0, show 1 + u = 1 - -u by ring]
      linarith [log_one_sub_ge_neg_cube (by linarith) hv1]
  have hfx : (1 + u) ^ 2 * Real.log ((1 + u) ^ 2) = 2 * (1 + u) ^ 2 * Real.log (1 + u) := by
    rw [Real.log_pow, Nat.cast_ofNat]; ring
  have hu_b := abs_le.mp hu_abs
  have h1u : (1 + u) ^ 2 ≤ 9 / 4 := by nlinarith [hu_b.1, hu_b.2]
  have hcube : |u| ^ 3 ≤ ε ^ 3 * M ^ 3 := by
    rw [abs_mul, abs_of_pos hε, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hg 3) (pow_nonneg hε.le 3)
  have hu4 : u ^ 4 ≤ 4 * ε ^ 3 * M ^ 3 := by
    have hsq : u ^ 4 = |u| ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← sq_abs u]; ring
    have h3 : |u| ^ 4 ≤ |u| ^ 3 * (1 / 2) := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hu_abs (pow_nonneg (abs_nonneg u) 3)
    have : 0 ≤ ε ^ 3 * M ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_right hcube (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hrem : 2 * (1 + u) ^ 2 * |u| ^ 3 ≤ (9 / 2) * (ε ^ 3 * M ^ 3) := by
    nlinarith [pow_nonneg (abs_nonneg u) 3, h1u, hcube]
  have : 0 ≤ ε ^ 3 * M ^ 3 := by positivity
  rw [hfx]
  linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * (1 + u) ^ 2 by positivity),
    show 2 * (1 + u) ^ 2 * (u - u ^ 2 / 2 - |u| ^ 3) =
      2 * u + 3 * u ^ 2 - u ^ 4 - 2 * (1 + u) ^ 2 * |u| ^ 3 by ring,
    show u ^ 2 = ε ^ 2 * g ^ 2 by dsimp [u]; ring]

private lemma discreteEntropy_one_add_sq_ge {π g : S → ℝ} (hπ_prob : IsProbDist π)
    (hmean : ∑ x : S, π x * g x = 0) {ε M : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hM_ge : ∀ x, |g x| ≤ M) (hεM : ε * M ≤ 1 / 2) :
    let v := ∑ x : S, π x * g x ^ 2
    2 * ε ^ 2 * v - ε ^ 3 * (18 * M ^ 3 + 2 * v ^ 2 + 1) ≤
      discreteEntropy π (fun x ↦ (1 + ε * g x) ^ 2) := by
  intro v; set δ := ε ^ 2 * v
  have hv_nn : 0 ≤ v := sum_nonneg fun x _ ↦ mul_nonneg (hπ_prob.nonneg x) (sq_nonneg _)
  have hm : ∑ x : S, π x * (1 + ε * g x) ^ 2 = 1 + δ := by
    simp_rw [show ∀ x : S, π x * (1 + ε * g x) ^ 2 =
      π x + 2 * ε * (π x * g x) + ε ^ 2 * (π x * g x ^ 2) by intro x; ring,
      sum_add_distrib, ← mul_sum, hπ_prob.sum_eq_one, hmean]; ring
  have hm_pos : 0 < ∑ x : S, π x * (1 + ε * g x) ^ 2 := by rw [hm]; positivity
  have hsum_ent : 3 * δ - 18 * ε ^ 3 * M ^ 3 ≤
      ∑ x : S, π x * (1 + ε * g x) ^ 2 * Real.log ((1 + ε * g x) ^ 2) := by
    have hpt : 3 * δ - 18 * ε ^ 3 * M ^ 3 =
        ∑ x : S, π x * (2 * (ε * g x) + 3 * ε ^ 2 * g x ^ 2 - 18 * ε ^ 3 * M ^ 3) := by
      simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hπ_prob.sum_eq_one,
        one_mul]
      have h1 : ∑ x : S, π x * (2 * (ε * g x)) = 0 := by
        rw [show ∑ x : S, π x * (2 * (ε * g x)) = 2 * ε * ∑ x : S, π x * g x by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hmean, mul_zero]
      have h2 : ∑ x : S, π x * (3 * ε ^ 2 * g x ^ 2) = 3 * δ := by
        rw [show ∑ x : S, π x * (3 * ε ^ 2 * g x ^ 2) = 3 * ε ^ 2 * v by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]; ring
      rw [h1, h2, zero_add]
    exact hpt ▸ (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
      (one_add_sq_mul_log_ge hε (hM_ge x) hεM) (hπ_prob.nonneg x)).trans_eq
      (sum_congr rfl fun _ _ ↦ by ring)
  have hlog_δ : Real.log (1 + δ) ≤ δ := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + δ by positivity)
    linarith
  have hm_log : (1 + δ) * Real.log (1 + δ) ≤ δ + δ ^ 2 :=
    (mul_le_mul_of_nonneg_left hlog_δ (by positivity)).trans_eq (by ring)
  have hε43 : ε ^ 4 ≤ ε ^ 3 :=
    (mul_le_mul_of_nonneg_left hε1 (pow_nonneg hε.le 3)).trans_eq (mul_one _)
  have hδ_bound : δ ^ 2 ≤ ε ^ 3 * (2 * v ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hε43 (sq_nonneg v)
    have h2 : 0 ≤ ε ^ 3 * v ^ 2 := by positivity
    rw [show δ ^ 2 = ε ^ 4 * v ^ 2 by dsimp [δ]; ring]; linarith
  rw [discreteEntropy_eq_sum_sub (fun _ ↦ sq_nonneg _) hm_pos, hm]
  have : 0 ≤ ε ^ 3 := pow_nonneg hε.le 3
  linarith [show ε ^ 3 * (18 * M ^ 3 + 2 * v ^ 2 + 1) =
    18 * ε ^ 3 * M ^ 3 + ε ^ 3 * (2 * v ^ 2) + ε ^ 3 by ring]

/-- **LSI implies Spectral Gap**: if a reversible finite stochastic matrix `P` satisfies the
discrete Log-Sobolev inequality with constant `α`, then `2 * α ≤ P.spectralGap` (via the
second-order expansion `f = 1 + ε g`). -/
theorem two_mul_le_spectralGap_of_isDiscreteLogSobolev [DecidableEq S] [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) {α : ℝ}
    (hLSI : P.IsDiscreteLogSobolev π α) : 2 * α ≤ P.spectralGap := by
  rw [le_spectralGap_iff_forall_mul_l2Var_le hP hrev hπ_prob hπ]; intro g
  rcases le_or_gt α 0 with hα0 | hαpos
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (l2Var_nonneg hπ_prob g)).trans
      (dirichletEnergy_nonneg hP (hrev.isStationaryMeasure hP) hπ_prob.nonneg g)
  · set c := l2Inner π g (fun _ ↦ 1); let g₀ : S → ℝ := fun x ↦ g x - c
    have hg₀_mean : ∑ x : S, π x * g₀ x = 0 := by
      have h1 : ∑ x : S, π x * g x = c := by simp [c, l2Inner_def]
      simp_rw [g₀, mul_sub, sum_sub_distrib, ← sum_mul, hπ_prob.sum_eq_one, one_mul, h1, sub_self]
    rw [← l2Var_sub_const hπ_prob g c,
      ← P.dirichletEnergy_sub_const hP (hrev.isStationaryMeasure hP) g c]
    have hvar_sum : ∑ x : S, π x * g₀ x ^ 2 = l2Var π g₀ := by
      rw [l2Var_def, l2Inner_def, l2Inner_def]
      have h1 : ∑ x : S, π x * (g₀ x * 1) = 0 := by simpa [mul_one] using hg₀_mean
      rw [show ∑ x : S, π x * (g₀ x * g₀ x) = ∑ x : S, π x * g₀ x ^ 2 from
        sum_congr rfl fun _ _ ↦ by ring, h1, sq, zero_mul, sub_zero]
    set M := ∑ x : S, |g₀ x| + 1
    have hM1 : 1 ≤ M := by linarith [sum_nonneg fun x (_ : x ∈ univ) ↦ abs_nonneg (g₀ x)]
    have hM_pos : 0 < M := by positivity
    have hM_ge (x : S) : |g₀ x| ≤ M :=
      (Finset.single_le_sum (fun y _ ↦ abs_nonneg (g₀ y)) (mem_univ x)).trans (by linarith)
    have hbound : ∀ η > 0, 2 * α * l2Var π g₀ ≤ P.dirichletEnergy π g₀ + η := fun η hη ↦ by
      set C := 18 * M ^ 3 + 2 * (l2Var π g₀) ^ 2 + 1; have hC_pos : 0 < C := by positivity
      set ε : ℝ := min (1 / (2 * M)) (η / (α * C))
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hεM : ε * M ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (min_le_left _ _)
        hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
      have hε1 : ε ≤ 1 := (min_le_left _ _).trans (div_le_one_of_le₀ (by linarith) (by positivity))
      have hε_eta : α * ε * C ≤ η := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hαpos.le) hC_pos.le).trans_eq
        (by field_simp [hαpos.ne', hC_pos.ne'])
      let f : S → ℝ := fun x ↦ 1 + ε * g₀ x
      have hdir_f : P.dirichletEnergy π f = ε ^ 2 * P.dirichletEnergy π g₀ := by
        have h1 : P.dirichletEnergy π f = P.dirichletEnergy π (fun x ↦ ε * g₀ x) := by
          simpa [f] using (P.dirichletEnergy_sub_const hP (hrev.isStationaryMeasure hP) f 1).symm
        exact h1 ▸ P.dirichletEnergy_smul π ε g₀
      have hent := hvar_sum ▸ discreteEntropy_one_add_sq_ge hπ_prob hg₀_mean hε_pos hε1 hM_ge hεM
      have hlsi := hdir_f ▸ hLSI f
      have hdiv : 2 * α * l2Var π g₀ - α * ε * C ≤ P.dirichletEnergy π g₀ := by
        refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hε_pos)
        calc ε ^ 2 * (2 * α * l2Var π g₀ - α * ε * C)
            = α * (2 * ε ^ 2 * l2Var π g₀ - ε ^ 3 * C) := by ring
          _ ≤ α * discreteEntropy π (fun x ↦ f x ^ 2) := mul_le_mul_of_nonneg_left hent hαpos.le
          _ ≤ ε ^ 2 * P.dirichletEnergy π g₀ := hlsi
      linarith
    by_contra hlt; push Not at hlt
    linarith [hbound ((2 * α * l2Var π g₀ - P.dirichletEnergy π g₀) / 2) (by linarith)]

/-- Optimal discrete Log-Sobolev constant satisfies
`2 * P.discreteLogSobolevConst π ≤ P.spectralGap` unconditionally for reversible stochastic
matrices. -/
theorem two_mul_discreteLogSobolevConst_le_spectralGap [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    2 * P.discreteLogSobolevConst π ≤ P.spectralGap := by
  by_cases hnt : Nontrivial S
  · exact two_mul_le_spectralGap_of_isDiscreteLogSobolev hP hrev hπ_prob hπ
      (isDiscreteLogSobolev_discreteLogSobolevConst hP (hrev.isStationaryMeasure hP) hπ_prob)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hne := hπ_prob.nonempty
    have hconst0 : P.discreteLogSobolevConst π = 0 := by
      classical
      rw [discreteLogSobolevConst_def, ite_eq_right_iff.mpr]
      rintro ⟨f, hf⟩
      rw [show f = fun _ ↦ f hne.some from funext fun x ↦ congrArg f (Subsingleton.elim x _)] at hf
      simp [discreteEntropy_const hπ_prob] at hf
    rw [hconst0, mul_zero, spectralGap_of_subsingleton hP]; norm_num

end DiscreteLogSobolev

/-! ### 3. Stroock–Varopoulos Inequality, Hypercontractivity, and Mixing Bound -/

section Hypercontractivity

variable {S : Type*} [Fintype S]

/-- Weighted $L^q(\pi)$ norm on a finite state space:
`lqNorm π q f = (∑ x, π x * |f x| ^ q) ^ (1 / q)`. -/
@[expose] noncomputable def lqNorm (π : S → ℝ) (q : ℝ) (f : S → ℝ) : ℝ :=
  (∑ x : S, π x * |f x| ^ q) ^ (1 / q)

lemma lqNorm_def (π : S → ℝ) (q : ℝ) (f : S → ℝ) :
    lqNorm π q f = (∑ x : S, π x * |f x| ^ q) ^ (1 / q) := rfl

lemma lqNorm_nonneg {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (q : ℝ) (f : S → ℝ) : 0 ≤ lqNorm π q f :=
  Real.rpow_nonneg (sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (Real.rpow_nonneg (abs_nonneg _) _)) _

lemma lqNorm_two_eq_sqrt_l2Inner {π : S → ℝ} (f : S → ℝ) :
    lqNorm π 2 f = √(l2Inner π f f) := by
  rw [lqNorm_def, l2Inner_def, one_div, Real.sqrt_eq_rpow]
  norm_num only; congr 1; refine sum_congr rfl fun x _ ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]

private lemma scalar_stroock_varopoulos {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (4 * (q - 1) / q ^ 2) * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 ≤
      (a ^ (q - 1) - b ^ (q - 1)) * (a - b) := by
  wlog hba : b ≤ a generalizing a b
  · have h := this hb ha (le_of_not_ge hba)
    linarith [show (b ^ (q / 2) - a ^ (q / 2)) ^ 2 = (a ^ (q / 2) - b ^ (q / 2)) ^ 2 by ring,
      show (b ^ (q - 1) - a ^ (q - 1)) * (b - a) = (a ^ (q - 1) - b ^ (q - 1)) * (a - b) by ring]
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · have hq1 : 0 < q - 1 := by linarith
      have hq2 : 0 < q / 2 := by linarith
      rw [Real.zero_rpow hq2.ne', Real.zero_rpow hq1.ne', sub_zero, sub_zero, sub_zero,
        show (a ^ (q / 2)) ^ 2 = a ^ q by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; ring,
        show a ^ (q - 1) * a = a ^ q by
          calc a ^ (q - 1) * a = a ^ (q - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = a ^ (q - 1 + 1) := (Real.rpow_add (hb.trans_lt hlt) (q - 1) 1).symm
            _ = a ^ q := by congr 1; ring]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ha q)
        ((div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith [sq_nonneg (q - 2)]))
    · set c := 2 * (a ^ (q / 2) - b ^ (q / 2)) / (q * (a - b))
      have hsub : 0 < a - b := sub_pos.mpr hlt
      have hq0 : q ≠ 0 := by linarith
      have hq1 : q - 1 ≠ 0 := by linarith
      have hpos : ∀ x ∈ Set.uIcc b a, 0 < x := fun x hx ↦
        lt_of_lt_of_le hbpos ((Set.uIcc_of_le hba ▸ hx).1)
      have hc1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (q - 2)) volume b a :=
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos x hx).ne').intervalIntegrable
      have hc2 : IntervalIntegrable (fun x : ℝ ↦ 2 * c * x ^ (q / 2 - 1)) volume b a :=
        ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos x hx).ne').const_mul
          (2 * c)).intervalIntegrable
      have h_int1 : ∫ x in b..a, x ^ (q - 2) = (a ^ (q - 1) - b ^ (q - 1)) / (q - 1) := by
        simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
          simpa [hq1, show q - 1 - 1 = q - 2 by ring] using
            ((hasDerivAt_id x).rpow_const (Or.inl (hpos x hx).ne') (p := q - 1)).div_const
              (q - 1)) hc1
      have h_int2 : ∫ x in b..a, x ^ (q / 2 - 1) = (2 / q) * (a ^ (q / 2) - b ^ (q / 2)) := by
        simpa [mul_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦
          (((hasDerivAt_id x).rpow_const (Or.inl (hpos x hx).ne') (p := q / 2)).const_mul
            (2 / q)).congr_deriv (by dsimp only [id]; field_simp [hq0]))
          (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos x hx).ne').intervalIntegrable
      have hint_sq : 0 ≤ (∫ x in b..a, x ^ (q - 2)) - 2 * c * (∫ x in b..a, x ^ (q / 2 - 1)) +
          c ^ 2 * (a - b) := by
        have h0 : 0 ≤ ∫ x in b..a, (x ^ (q / 2 - 1) - c) ^ 2 :=
          intervalIntegral.integral_nonneg hba fun _ _ ↦ sq_nonneg _
        have hcongr : ∫ x in b..a, (x ^ (q / 2 - 1) - c) ^ 2 =
            ∫ x in b..a, (x ^ (q - 2) - 2 * c * x ^ (q / 2 - 1) + c ^ 2) :=
          intervalIntegral.integral_congr fun x hx ↦ by
            have hsq : (x ^ (q / 2 - 1)) ^ 2 = x ^ (q - 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x hx).le]; congr 1; ring
            linarith [show (x ^ (q / 2 - 1) - c) ^ 2 =
              (x ^ (q / 2 - 1)) ^ 2 - 2 * c * x ^ (q / 2 - 1) + c ^ 2 by ring]
        rwa [hcongr, intervalIntegral.integral_add (hc1.sub hc2) intervalIntegrable_const,
          intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const, smul_eq_mul,
          mul_comm (a - b) (c ^ 2), intervalIntegral.integral_const_mul] at h0
      rw [h_int1, h_int2] at hint_sq
      have hmul := mul_nonneg (mul_nonneg (show 0 ≤ q - 1 by linarith) hsub.le) hint_sq
      have hid : (q - 1) * (a - b) * ((a ^ (q - 1) - b ^ (q - 1)) / (q - 1) -
          2 * c * (2 / q * (a ^ (q / 2) - b ^ (q / 2))) + c ^ 2 * (a - b)) =
          (a ^ (q - 1) - b ^ (q - 1)) * (a - b) -
            (4 * (q - 1) / q ^ 2) * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 := by
        dsimp [c]; field_simp [hq0, hq1, hsub.ne']; ring
      linarith

/-- **Finite-State Stroock–Varopoulos Inequality**: for any reversible stochastic matrix `P` with
stationary weights `π ≥ 0`, any `1 < q`, and any nonnegative `u : S → ℝ`,
`(4 * (q - 1) / q ^ 2) * P.dirichletEnergy π (u ^ (q / 2)) ≤ P.dirichletForm π (u ^ (q - 1)) u`.
-/
theorem stroock_varopoulos_inequality {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    {q : ℝ} (hq : 1 < q) {u : S → ℝ} (hu : ∀ x, 0 ≤ u x) :
    (4 * (q - 1) / q ^ 2) * P.dirichletEnergy π (fun x ↦ u x ^ (q / 2)) ≤
      P.dirichletForm π (fun x ↦ u x ^ (q - 1)) u := by
  rw [P.dirichletEnergy_eq_half_sum_sq_sub hP (hrev.isStationaryMeasure hP),
    P.dirichletForm_eq_half_sum_mul_sub hP hrev,
    mul_left_comm (4 * (q - 1) / q ^ 2) (1 / 2 : ℝ), mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by norm_num)
  rw [mul_sum]; refine sum_le_sum fun y _ ↦ ?_
  calc (4 * (q - 1) / q ^ 2) * (π x * P x y * (u x ^ (q / 2) - u y ^ (q / 2)) ^ 2)
      = (π x * P x y) * ((4 * (q - 1) / q ^ 2) * (u x ^ (q / 2) - u y ^ (q / 2)) ^ 2) := by ring
    _ ≤ (π x * P x y) * ((u x ^ (q - 1) - u y ^ (q - 1)) * (u x - u y)) :=
        mul_le_mul_of_nonneg_left (scalar_stroock_varopoulos hq (hu x) (hu y))
          (mul_nonneg (hπ x) (hP.nonneg x y))

/-- For any stochastic matrix `P`, the continuous-time generator `P - 1` satisfies
`IsMarkovGenerator`. -/
theorem isMarkovGenerator_sub_one [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    (P - 1).IsMarkovGenerator := by
  rw [isMarkovGenerator_iff]
  refine ⟨fun i j hij ↦ by simp [one_apply_ne hij, hP.nonneg i j], fun i ↦ ?_⟩
  simp only [Matrix.sub_apply, sum_sub_distrib, hP.row_sum i, Matrix.one_apply,
    Finset.sum_ite_eq, mem_univ, ite_true, sub_self]

/-- `NormedSpace.exp (t • (P - 1))` preserves reversibility with respect to `π`. -/
theorem isReversibleMeasure_exp_smul_sub_one [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) (t : ℝ) :
    IsReversibleMeasure (NormedSpace.exp (t • (P - 1))) π := by
  intro x y
  have hunif : uniformizedChain (P - 1) 1 = P := by ext i j; simp [uniformizedChain_apply]
  have hx := (hasSum_exp_smul_uniformizedChain_apply (P - 1) (Λ := 1) one_ne_zero t x y).mul_left
    (π x)
  have hy := (hasSum_exp_smul_uniformizedChain_apply (P - 1) (Λ := 1) one_ne_zero t y x).mul_left
    (π y)
  have heq : (fun n : ℕ ↦ π x * (Real.exp (-(1 * t)) * ((1 * t) ^ n / ↑n.factorial) *
      (uniformizedChain (P - 1) 1 ^ n) x y)) =
      fun n : ℕ ↦ π y * (Real.exp (-(1 * t)) * ((1 * t) ^ n / ↑n.factorial) *
        (uniformizedChain (P - 1) 1 ^ n) y x) := by
    ext n; rw [hunif]; have hr := hrev.pow n x y
    calc π x * (Real.exp (-(1 * t)) * ((1 * t) ^ n / ↑n.factorial) * (P ^ n) x y)
        = (Real.exp (-(1 * t)) * ((1 * t) ^ n / ↑n.factorial)) * (π x * (P ^ n) x y) := by ring
      _ = (Real.exp (-(1 * t)) * ((1 * t) ^ n / ↑n.factorial)) * (π y * (P ^ n) y x) := by rw [hr]
      _ = π y * (Real.exp (-(1 * t)) * ((1 * t) ^ n / ↑n.factorial) * (P ^ n) y x) := by ring
  exact HasSum.unique hx (heq ▸ hy)

private lemma hasDerivAt_exp_sub_one_mulVec [DecidableEq S] (P : Matrix S S ℝ) (g : S → ℝ)
    (r : ℝ) (x : S) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • (P - 1)) *ᵥ g) x)
      (((P - 1) *ᵥ (NormedSpace.exp (r • (P - 1)) *ᵥ g)) x) r := by
  have hd := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_exp_smul_const_apply (P - 1) r x j).mul_const (g j)
  rw [show (∑ j : S, fun t : ℝ ↦ NormedSpace.exp (t • (P - 1)) x j * g j) =
      fun t ↦ (NormedSpace.exp (t • (P - 1)) *ᵥ g) x by ext t; simp [mulVec, dotProduct]] at hd
  exact hd.congr_deriv (by rw [exp_smul_mul_self, Matrix.mulVec_mulVec]; simp [mulVec, dotProduct])

private lemma vecMul_sub_one_eq_zero {P : Matrix S S ℝ} {π : S → ℝ} [DecidableEq S]
    (hstat : IsStationaryMeasure P π) : π ᵥ* (P - 1) = 0 := by
  ext j; have h1 := congrFun ((isStationaryMeasure_iff P π).mp hstat) j
  simp only [vecMul, dotProduct, Matrix.sub_apply, mul_sub, sum_sub_distrib, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, Pi.zero_apply] at h1 ⊢
  linarith

private lemma sum_mul_exp_mulVec [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : IsStationaryMeasure P π) (r : ℝ) (f : S → ℝ) :
    ∑ x : S, π x * (NormedSpace.exp (r • (P - 1)) *ᵥ f) x = ∑ y : S, π y * f y := by
  have hinv := vecMul_exp_smul_eq_self_of_vecMul_eq_zero (vecMul_sub_one_eq_zero hstat) r
  calc ∑ x : S, π x * (NormedSpace.exp (r • (P - 1)) *ᵥ f) x
      = ∑ y : S, (π ᵥ* NormedSpace.exp (r • (P - 1))) y * f y := by
        simp only [mulVec, vecMul, dotProduct, mul_sum, sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ y : S, π y * f y := by rw [hinv]

/-- Stationary $L^2(\pi)$ contraction for `NormedSpace.exp (s • (P - 1))` (`0 ≤ s`). -/
theorem l2Norm_exp_smul_sub_one_mulVec_le [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    {s : ℝ} (hs : 0 ≤ s) (f : S → ℝ) :
    lqNorm π 2 (NormedSpace.exp (s • (P - 1)) *ᵥ f) ≤ lqNorm π 2 f := by
  rw [lqNorm_two_eq_sqrt_l2Inner, lqNorm_two_eq_sqrt_l2Inner]; refine Real.sqrt_le_sqrt ?_
  have hHs := isStochasticMatrix_exp_smul (isMarkovGenerator_sub_one hP) hs
  have hpt (x : S) : ((NormedSpace.exp (s • (P - 1)) *ᵥ f) x) ^ 2 ≤
      (NormedSpace.exp (s • (P - 1)) *ᵥ (fun y ↦ f y ^ 2)) x := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun y ↦ NormedSpace.exp (s • (P - 1)) x y * f y)
      (f := fun y ↦ NormedSpace.exp (s • (P - 1)) x y)
      (g := fun y ↦ NormedSpace.exp (s • (P - 1)) x y * f y ^ 2)
      (fun y _ ↦ hHs.nonneg x y) (fun y _ ↦ mul_nonneg (hHs.nonneg x y) (sq_nonneg _))
      (fun y _ ↦ le_of_eq (by rw [mul_pow]; ring))
    rw [hHs.row_sum x, one_mul] at hcs; simpa [mulVec, dotProduct] using hcs
  calc l2Inner π (NormedSpace.exp (s • (P - 1)) *ᵥ f) (NormedSpace.exp (s • (P - 1)) *ᵥ f)
      = ∑ x : S, π x * ((NormedSpace.exp (s • (P - 1)) *ᵥ f) x) ^ 2 := by simp [l2Inner_def, sq]
    _ ≤ ∑ x : S, π x * (NormedSpace.exp (s • (P - 1)) *ᵥ (fun y ↦ f y ^ 2)) x :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hπ x)
    _ = l2Inner π f f := by rw [sum_mul_exp_mulVec hstat s _]; simp [l2Inner_def, sq]

/-- Continuous-time $L^2(\pi)$ Poincaré variance contraction:
`l2Var π (NormedSpace.exp (s • (P - 1)) *ᵥ g) ≤ Real.exp (-2 * P.spectralGap * s) * l2Var π g`. -/
theorem l2Var_exp_smul_sub_one_mulVec_le [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {s : ℝ} (hs : 0 ≤ s) (g : S → ℝ) :
    l2Var π (NormedSpace.exp (s • (P - 1)) *ᵥ g) ≤
      Real.exp (-2 * P.spectralGap * s) * l2Var π g := by
  let u : ℝ → S → ℝ := fun r ↦ NormedSpace.exp (r • (P - 1)) *ᵥ g
  have hmean_const (r : ℝ) : l2Inner π (u r) (fun _ ↦ 1) = l2Inner π g (fun _ ↦ 1) := by
    simp only [l2Inner_def, mul_one]; exact sum_mul_exp_mulVec (hrev.isStationaryMeasure hP) r g
  have hvar_deriv (r : ℝ) :
      HasDerivAt (fun t ↦ l2Var π (u t)) (-2 * P.dirichletEnergy π (u r)) r := by
    have hmean_d : HasDerivAt (fun t ↦ (l2Inner π (u t) (fun _ ↦ 1)) ^ 2) 0 r := by
      rw [show (fun t ↦ (l2Inner π (u t) (fun _ ↦ 1)) ^ 2) = fun _ ↦
        (l2Inner π g (fun _ ↦ 1)) ^ 2 from funext fun t ↦ by rw [hmean_const t]]
      exact hasDerivAt_const r _
    have hsq_d : HasDerivAt (fun t ↦ l2Inner π (u t) (u t))
        (2 * l2Inner π (u r) ((P - 1) *ᵥ u r)) r := by
      have hterm (x : S) : HasDerivAt (fun t ↦ π x * (u t x * u t x))
          (2 * (π x * (u r x * ((P - 1) *ᵥ u r) x))) r :=
        (((hasDerivAt_exp_sub_one_mulVec P g r x).mul
          (hasDerivAt_exp_sub_one_mulVec P g r x)).const_mul (π x)).congr_deriv (by
          dsimp only [u]; ring)
      have hd := HasDerivAt.sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
      rw [show (∑ x : S, fun t : ℝ ↦ π x * (u t x * u t x)) = fun t ↦ l2Inner π (u t) (u t) by
        ext t; simp [l2Inner_def]] at hd
      exact hd.congr_deriv (by simp [l2Inner_def, mul_sum])
    have hdir : l2Inner π (u r) ((P - 1) *ᵥ u r) = -P.dirichletEnergy π (u r) := by
      rw [dirichletEnergy_def, dirichletForm_def]
      simp only [l2Inner_def, sub_mulVec, one_mulVec, Pi.sub_apply]
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    have hfn : ((fun t ↦ l2Inner π (u t) (u t)) - fun t ↦ (l2Inner π (u t) (fun _ ↦ 1)) ^ 2) =
        fun t ↦ l2Var π (u t) := by ext t; simp [l2Var_def]
    exact (hfn ▸ (hsq_d.sub hmean_d)).congr_deriv (by rw [hdir]; ring)
  let γ := P.spectralGap; let Φ : ℝ → ℝ := fun r ↦ Real.exp (2 * γ * r) * l2Var π (u r)
  have hΦ_deriv (r : ℝ) : HasDerivAt Φ
      (2 * Real.exp (2 * γ * r) * (γ * l2Var π (u r) - P.dirichletEnergy π (u r))) r := by
    have hexp : HasDerivAt (fun t ↦ Real.exp (2 * γ * t)) (2 * γ * Real.exp (2 * γ * r)) r :=
      (((hasDerivAt_id r).const_mul (2 * γ)).exp).congr_deriv (by dsimp only [id]; ring)
    exact (hexp.mul (hvar_deriv r)).congr_deriv (by ring)
  have hΦ := (antitone_of_deriv_nonpos (fun r ↦ (hΦ_deriv r).differentiableAt) fun r ↦ by
    rw [(hΦ_deriv r).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (Real.exp_nonneg _))
      (sub_nonpos.mpr (P.spectralGap_mul_l2Var_le_dirichletEnergy hP hrev hπ_prob hπ (u r)))) hs
  dsimp [Φ, u] at hΦ
  rw [mul_zero, Real.exp_zero, one_mul, zero_smul, NormedSpace.exp_zero, one_mulVec] at hΦ
  calc l2Var π (NormedSpace.exp (s • (P - 1)) *ᵥ g)
      = Real.exp (-2 * γ * s) *
          (Real.exp (2 * γ * s) * l2Var π (NormedSpace.exp (s • (P - 1)) *ᵥ g)) := by
        rw [← mul_assoc, ← Real.exp_add, show -2 * γ * s + 2 * γ * s = 0 by ring, Real.exp_zero,
          one_mul]
    _ ≤ Real.exp (-2 * γ * s) * l2Var π g := mul_le_mul_of_nonneg_left hΦ (Real.exp_nonneg _)

private lemma exp_sub_one_mulVec_pos [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {t : ℝ} (ht : 0 ≤ t) {f : S → ℝ} (hf : ∀ x, 0 < f x)
    (x : S) : 0 < (NormedSpace.exp (t • (P - 1)) *ᵥ f) x := by
  have hQ := isMarkovGenerator_sub_one hP
  have hdep (i : S) : departureRate (P - 1) i ≤ 1 := by
    rw [departureRate_def, show ∑ j ∈ univ.erase i, (P - 1) i j = ∑ j ∈ univ.erase i, P i j from
      sum_congr rfl fun j hj ↦ by simp [one_apply_ne (mem_erase.mp hj).1.symm]]
    exact (sum_le_univ_sum_of_nonneg fun j ↦ hP.nonneg i j).trans_eq (hP.row_sum i)
  have hdiag := exp_smul_ge_exp_neg_mul_one hQ zero_le_one hdep ht x x
  simp only [one_apply_eq, mul_one] at hdiag
  have hHs := isStochasticMatrix_exp_smul hQ ht
  exact (mul_pos (Real.exp_pos _) (hf x)).trans_le ((mul_le_mul_of_nonneg_right hdiag
    (hf x).le).trans (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hHs.nonneg x y) (hf y).le)
      (mem_univ x)))

private lemma hypercontractivity_pos [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 0 < α) (hLSI : P.IsDiscreteLogSobolev π α)
    {f : S → ℝ} (hf : ∀ x, 0 < f x) {t : ℝ} (ht : 0 ≤ t) :
    lqNorm π (1 + Real.exp (4 * α * t)) (NormedSpace.exp (t • (P - 1)) *ᵥ f) ≤ lqNorm π 2 f := by
  let q : ℝ → ℝ := fun s ↦ 1 + Real.exp (4 * α * s)
  let u : ℝ → S → ℝ := fun s ↦ NormedSpace.exp (s • (P - 1)) *ᵥ f
  let G : ℝ → ℝ := fun s ↦ ∑ x : S, π x * (u s x) ^ (q s)
  let Φ : ℝ → ℝ := fun s ↦ (1 / q s) * Real.log (G s)
  have hq1 (s : ℝ) : 1 < q s := by dsimp [q]; linarith [Real.exp_pos (4 * α * s)]
  have hq0 (s : ℝ) : 0 < q s := by linarith [hq1 s]
  have hq_deriv (s : ℝ) : HasDerivAt q (4 * α * (q s - 1)) s := by
    have hd : HasDerivAt (fun r ↦ Real.exp (4 * α * r)) (4 * α * Real.exp (4 * α * s)) s :=
      (((hasDerivAt_id s).const_mul (4 * α)).exp).congr_deriv (by dsimp only [id]; ring)
    exact ((hasDerivAt_const s (1 : ℝ)).add hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [q]; ring)
  have hu_pos {s : ℝ} (hs : 0 ≤ s) (x : S) : 0 < u s x := exp_sub_one_mulVec_pos hP hs hf x
  have hG_pos {s : ℝ} (hs : 0 ≤ s) : 0 < G s := by
    obtain ⟨x₀, hx₀⟩ := hπ_prob.exists_pos
    exact lt_of_lt_of_le (mul_pos hx₀ (Real.rpow_pos_of_pos (hu_pos hs x₀) _))
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hπ x).le (Real.rpow_nonneg (hu_pos hs x).le _))
        (mem_univ x₀))
  have hΦ_deriv {s : ℝ} (hs : 0 ≤ s) :
      HasDerivAt Φ ((4 * α * (q s - 1) * discreteEntropy π (fun x ↦ u s x ^ q s) -
        q s ^ 2 * P.dirichletForm π (fun x ↦ u s x ^ (q s - 1)) (u s)) / (q s ^ 2 * G s)) s := by
    have hq_ne := (hq0 s).ne'; have hG_ne := (hG_pos hs).ne'
    have hG_deriv : HasDerivAt G (∑ x : S, π x * (((P - 1) *ᵥ u s) x * q s * (u s x) ^ (q s - 1) +
        (4 * α * (q s - 1)) * (u s x) ^ (q s) * Real.log (u s x))) s := by
      have hd := HasDerivAt.sum fun x (_ : x ∈ Finset.univ) ↦
        (((hasDerivAt_exp_sub_one_mulVec P f s x).rpow (hq_deriv s) (hu_pos hs x)).const_mul (π x))
      rwa [show (∑ x : S, fun r : ℝ ↦ π x * (u r x) ^ (q r)) = G by ext r; simp [G]] at hd
    have hd_inv : HasDerivAt (fun r ↦ 1 / q r) (-(4 * α * (q s - 1)) / q s ^ 2) s :=
      ((hasDerivAt_const s (1 : ℝ)).div (hq_deriv s) hq_ne).congr_deriv (by ring)
    have hprod := hd_inv.mul (hG_deriv.log hG_ne)
    rw [show ((fun r ↦ 1 / q r) * fun r ↦ Real.log (G r)) = Φ from rfl] at hprod
    have hent_eq : discreteEntropy π (fun x ↦ u s x ^ q s) =
        ∑ x : S, π x * (u s x ^ q s) * Real.log (u s x ^ q s) - G s * Real.log (G s) :=
      discreteEntropy_eq_sum_sub (fun x ↦ Real.rpow_nonneg (hu_pos hs x).le _) (hG_pos hs)
    have hdir_eq : P.dirichletForm π (fun x ↦ u s x ^ (q s - 1)) (u s) =
        -∑ x : S, π x * (u s x ^ (q s - 1) * ((P - 1) *ᵥ u s) x) := by
      rw [dirichletForm_def]; simp only [l2Inner_def, sub_mulVec, one_mulVec, Pi.sub_apply]
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    refine hprod.congr_deriv ?_
    have hs1 : ∑ x : S, π x * (((P - 1) *ᵥ u s) x * q s * u s x ^ (q s - 1)) =
        q s * ∑ x : S, π x * (u s x ^ (q s - 1) * ((P - 1) *ᵥ u s) x) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hs2 : ∑ x : S, π x * (4 * α * (q s - 1) * u s x ^ q s * Real.log (u s x)) =
        4 * α * (q s - 1) * ((∑ x : S, π x * (u s x ^ q s) * Real.log (u s x ^ q s)) / q s) := by
      rw [show (∑ x : S, π x * (4 * α * (q s - 1) * u s x ^ q s * Real.log (u s x))) =
        ∑ x : S, (4 * α * (q s - 1) / q s) * (π x * u s x ^ q s * Real.log (u s x ^ q s)) from
        sum_congr rfl fun x _ ↦ by rw [Real.log_rpow (hu_pos hs x) (q s)]; field_simp [hq_ne],
        ← mul_sum]; ring
    have hsplit : ∑ x : S, π x * (((P - 1) *ᵥ u s) x * q s * (u s x) ^ (q s - 1) +
          (4 * α * (q s - 1)) * (u s x) ^ (q s) * Real.log (u s x)) =
        -q s * P.dirichletForm π (fun x ↦ u s x ^ (q s - 1)) (u s) +
          4 * α * (q s - 1) * (∑ x : S, π x * (u s x ^ q s) * Real.log (u s x ^ q s)) / q s := by
      rw [hdir_eq]; simp_rw [mul_add, sum_add_distrib, hs1, hs2]; ring
    rw [hsplit, hent_eq]; field_simp [hq_ne, hG_ne]; ring
  have hanti : AntitoneOn Φ (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro s hs
      exact (hΦ_deriv hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hΦ_deriv hs.le).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs; rw [(hΦ_deriv hs.le).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (sq_nonneg _) (hG_pos hs.le).le)
      have hsv := mul_le_mul_of_nonneg_left (stroock_varopoulos_inequality hP hrev hπ_prob.nonneg
        (hq1 s) (fun x ↦ (hu_pos hs.le x).le)) (sq_nonneg (q s))
      have hq_ne := (hq0 s).ne'
      rw [show q s ^ 2 * (4 * (q s - 1) / q s ^ 2 *
          P.dirichletEnergy π (fun x ↦ u s x ^ (q s / 2))) =
          4 * (q s - 1) * P.dirichletEnergy π (fun x ↦ u s x ^ (q s / 2)) by
        field_simp [hq_ne]] at hsv
      have hlsi := hLSI (fun x ↦ u s x ^ (q s / 2))
      rw [show (fun x ↦ (u s x ^ (q s / 2)) ^ 2) = fun x ↦ u s x ^ q s from funext fun x ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hu_pos hs.le x).le]; congr 1; ring] at hlsi
      linarith [mul_le_mul_of_nonneg_left hlsi (show 0 ≤ 4 * (q s - 1) by linarith [hq1 s])]
  have hle := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hq_zero : q 0 = 2 := by dsimp [q]; norm_num
  have hlq_t : lqNorm π (q t) (u t) = Real.exp (Φ t) := by
    rw [lqNorm_def, show (fun x ↦ π x * |u t x| ^ q t) = fun x ↦ π x * u t x ^ q t from
      funext fun x ↦ by rw [abs_of_pos (hu_pos ht x)], Real.rpow_def_of_pos (hG_pos ht)]
    congr 1; dsimp [Φ]; ring
  have hlq_0 : lqNorm π 2 f = Real.exp (Φ 0) := by
    rw [lqNorm_def, show (fun x ↦ π x * |f x| ^ (2 : ℝ)) = fun x ↦ π x * u 0 x ^ q 0 from
      funext fun x ↦ by simp [u, hq_zero, abs_of_pos (hf x)], Real.rpow_def_of_pos (hG_pos le_rfl)]
    congr 1; dsimp [Φ]; rw [hq_zero]; ring
  rw [hlq_t, hlq_0]; exact Real.exp_le_exp.mpr hle

/-- **Diaconis–Saloff-Coste Hypercontractivity**: for a finite reversible stochastic matrix `P`
satisfying `P.IsDiscreteLogSobolev π α` (`α > 0`), any `2 ≤ q`, any
`t ≥ (1 / (4 * α)) * Real.log (q - 1)`, and any observable `f : S → ℝ`,
`lqNorm π q (NormedSpace.exp (t • (P - 1)) *ᵥ f) ≤ lqNorm π 2 f`. -/
theorem lqNorm_exp_smul_sub_one_mulVec_le_l2Norm [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 0 < α) (hLSI : P.IsDiscreteLogSobolev π α)
    {q t : ℝ} (hq : 2 ≤ q) (ht : (1 / (4 * α)) * Real.log (q - 1) ≤ t) (f : S → ℝ) :
    lqNorm π q (NormedSpace.exp (t • (P - 1)) *ᵥ f) ≤ lqNorm π 2 f := by
  set t₀ := (1 / (4 * α)) * Real.log (q - 1)
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hqt₀ : 1 + Real.exp (4 * α * t₀) = q := by
    rw [show 4 * α * t₀ = Real.log (q - 1) by dsimp [t₀]; field_simp [hα.ne'],
      Real.exp_log (by linarith)]; ring
  have hcore (g : S → ℝ) : lqNorm π q (NormedSpace.exp (t₀ • (P - 1)) *ᵥ g) ≤ lqNorm π 2 g := by
    have hε_bound : ∀ ε > 0, lqNorm π q (NormedSpace.exp (t₀ • (P - 1)) *ᵥ g) ≤
        lqNorm π 2 (fun x ↦ |g x| + ε) := fun ε hε ↦ by
      let gε : S → ℝ := fun x ↦ |g x| + ε
      have hpos_le := hqt₀ ▸ hypercontractivity_pos hP hrev hπ_prob hπ hα hLSI
        (fun x ↦ lt_of_le_of_lt (abs_nonneg _) (by linarith)) ht₀_nn (f := gε)
      have hHt := isStochasticMatrix_exp_smul (isMarkovGenerator_sub_one hP) ht₀_nn
      have hpt (x : S) : |(NormedSpace.exp (t₀ • (P - 1)) *ᵥ g) x| ≤
          (NormedSpace.exp (t₀ • (P - 1)) *ᵥ gε) x := by
        simp only [mulVec, dotProduct]
        calc |∑ y : S, NormedSpace.exp (t₀ • (P - 1)) x y * g y|
            ≤ ∑ y : S, |NormedSpace.exp (t₀ • (P - 1)) x y * g y| := abs_sum_le_sum_abs _ _
          _ = ∑ y : S, NormedSpace.exp (t₀ • (P - 1)) x y * |g y| :=
              sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hHt.nonneg x y)]
          _ ≤ ∑ y : S, NormedSpace.exp (t₀ • (P - 1)) x y * gε y :=
              sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (by dsimp [gε]; linarith)
                (hHt.nonneg x y)
      refine (Real.rpow_le_rpow (sum_nonneg fun x _ ↦ mul_nonneg (hπ x).le
        (Real.rpow_nonneg (abs_nonneg _) _)) (sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
          ((hpt x).trans (le_abs_self _)) (by linarith)) (hπ x).le) (by positivity)).trans hpos_le
    have htend : Tendsto (fun ε : ℝ ↦ lqNorm π 2 (fun x ↦ |g x| + ε)) (𝓝[>] 0)
        (𝓝 (lqNorm π 2 g)) := by
      rw [show lqNorm π 2 g = lqNorm π 2 (fun x ↦ |g x| + 0) by simp [lqNorm_def]]
      refine ((ContinuousAt.rpow (Continuous.continuousAt ?_) continuousAt_const
        (Or.inr (by norm_num))).tendsto).mono_left nhdsWithin_le_nhds
      refine Finset.induction_on (univ : Finset S) (by simpa using continuous_const)
        fun a s ha ih ↦ ?_
      rw [show (fun ε : ℝ ↦ ∑ x ∈ insert a s, π x * |(|g x| + ε)| ^ (2 : ℝ)) =
        fun ε : ℝ ↦ π a * |(|g a| + ε)| ^ (2 : ℝ) +
          ∑ x ∈ s, π x * |(|g x| + ε)| ^ (2 : ℝ) from funext fun ε ↦ Finset.sum_insert ha]
      exact (continuous_const.mul (((continuous_const.add continuous_id).abs).rpow_const
        fun _ ↦ Or.inr (by norm_num))).add ih
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hε_bound)
  rw [show NormedSpace.exp (t • (P - 1)) =
      NormedSpace.exp (t₀ • (P - 1)) * NormedSpace.exp ((t - t₀) • (P - 1)) by
    rw [← exp_add_smul, add_sub_cancel], ← mulVec_mulVec]
  exact (hcore _).trans (l2Norm_exp_smul_sub_one_mulVec_le hP (hrev.isStationaryMeasure hP)
    hπ_prob.nonneg (sub_nonneg.mpr ht) f)

/-- Dual hypercontractivity (`L^p(π) → L^2(π)`): for `1 < p ≤ 2` and
`t ≥ (1 / (4 * α)) * Real.log (1 / (p - 1))`,
`lqNorm π 2 (NormedSpace.exp (t • (P - 1)) *ᵥ g) ≤ lqNorm π p g`. -/
theorem l2Norm_exp_smul_sub_one_mulVec_le_lpNorm [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 0 < α) (hLSI : P.IsDiscreteLogSobolev π α)
    {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (ht : (1 / (4 * α)) * Real.log (1 / (p - 1)) ≤ t)
    (g : S → ℝ) : lqNorm π 2 (NormedSpace.exp (t • (P - 1)) *ᵥ g) ≤ lqNorm π p g := by
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hinv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hq2 : 2 ≤ q := (one_div_le_one_div (by linarith [hpq.symm.lt]) (by norm_num)).mp
    (by linarith [one_div_le_one_div_of_le (by linarith : 0 < p) hp2])
  have hq_sub : q - 1 = 1 / (p - 1) := by
    have hp0 : p ≠ 0 := by linarith
    have hq0 : q ≠ 0 := by linarith [hpq.symm.lt]
    have hp1' : p - 1 ≠ 0 := by linarith
    field_simp [hp0, hq0, hp1'] at hinv ⊢; nlinarith
  set f := NormedSpace.exp (t • (P - 1)) *ᵥ g
  have hrev_t := isReversibleMeasure_exp_smul_sub_one hrev t
  have hadj : l2Inner π f f = l2Inner π g (NormedSpace.exp (t • (P - 1)) *ᵥ f) := by
    rw [show f = NormedSpace.exp (t • (P - 1)) *ᵥ g from rfl, l2Inner_comm π _ f,
      ← l2Inner_mulVec_eq hrev_t f g, l2Inner_comm]
  have hholder : l2Inner π f f ≤
      lqNorm π p g * lqNorm π q (NormedSpace.exp (t • (P - 1)) *ᵥ f) := by
    rw [hadj, l2Inner_def, show ∑ x : S, π x * (g x * (NormedSpace.exp (t • (P - 1)) *ᵥ f) x) =
        ∑ x : S, (π x ^ (1 / p) * g x) * (π x ^ (1 / q) * (NormedSpace.exp (t • (P - 1)) *ᵥ f) x)
        from sum_congr rfl fun x _ ↦ by
          have hp : π x ^ (1 / p) * π x ^ (1 / q) = π x := by
            rw [← Real.rpow_add (hπ x), hinv, Real.rpow_one]
          calc π x * (g x * (NormedSpace.exp (t • (P - 1)) *ᵥ f) x)
              = (π x ^ (1 / p) * π x ^ (1 / q)) *
                  (g x * (NormedSpace.exp (t • (P - 1)) *ᵥ f) x) := by rw [hp]
            _ = (π x ^ (1 / p) * g x) *
                  (π x ^ (1 / q) * (NormedSpace.exp (t • (P - 1)) *ᵥ f) x) := by ring]
    refine (Real.inner_le_Lp_mul_Lq univ _ _ hpq).trans_eq ?_
    have hL (r : ℝ) (hr : r ≠ 0) (v : S → ℝ) :
        (∑ x : S, |π x ^ (1 / r) * v x| ^ r) ^ (1 / r) = lqNorm π r v := by
      rw [lqNorm_def]; congr 1; refine sum_congr rfl fun x _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hπ x).le _),
        Real.mul_rpow (Real.rpow_nonneg (hπ x).le _) (abs_nonneg _),
        ← Real.rpow_mul (hπ x).le, one_div_mul_cancel hr, Real.rpow_one]
    rw [hL p (by linarith) g, hL q (by linarith [hpq.symm.lt])
      (NormedSpace.exp (t • (P - 1)) *ᵥ f)]
  have hhyper := lqNorm_exp_smul_sub_one_mulVec_le_l2Norm hP hrev hπ_prob hπ hα hLSI hq2
    (hq_sub ▸ ht) f
  have hsq_le : lqNorm π 2 f * lqNorm π 2 f ≤ lqNorm π p g * lqNorm π 2 f := by
    rw [← sq, lqNorm_two_eq_sqrt_l2Inner, Real.sq_sqrt (l2Inner_self_nonneg hπ_prob.nonneg _)]
    exact hholder.trans (mul_le_mul_of_nonneg_left (by simpa [lqNorm_two_eq_sqrt_l2Inner] using
      hhyper) (lqNorm_nonneg hπ_prob.nonneg p g))
  rcases eq_or_lt_of_le (lqNorm_nonneg hπ_prob.nonneg 2 f) with hf0 | hfpos
  · rw [← hf0]; exact lqNorm_nonneg hπ_prob.nonneg p g
  · exact le_of_mul_le_mul_right hsq_le hfpos

/-- **Diaconis–Saloff-Coste Log-Sobolev Total-Variation Bound**: for a finite reversible stochastic
matrix `P` with `IsDiscreteLogSobolev P π α` (`α > 0`), `Nontrivial S`, and
`L = Real.log (1 / univ.inf' univ_nonempty π)`, if
`t₀ ≥ max 0 ((1 / (4 * α)) * Real.log L)` and `s ≥ 0`, then
`(P - 1).ctmcMaxTvDist π (t₀ + s) ≤ (1 / 2 : ℝ) * Real.exp (-(P.spectralGap * s) + 1)`. -/
theorem ctmcMaxTvDist_sub_one_le_log_log [DecidableEq S] [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 0 < α)
    (hLSI : P.IsDiscreteLogSobolev π α) {t₀ : ℝ} (ht₀_nn : 0 ≤ t₀)
    (ht₀ : (1 / (4 * α)) * Real.log (Real.log (1 / (univ.inf' univ_nonempty π))) ≤ t₀)
    {s : ℝ} (hs : 0 ≤ s) :
    (P - 1).ctmcMaxTvDist π (t₀ + s) ≤ (1 / 2 : ℝ) * Real.exp (-(P.spectralGap * s) + 1) := by
  classical
  set π_min := univ.inf' univ_nonempty π
  have hπmin_pos : 0 < π_min := by
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty π
    change π_min = π x₀ at hx₀; exact hx₀ ▸ hπ x₀
  have hπmin_le_half : π_min ≤ 1 / 2 := by
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne S
    have hsum2 : π x₀ + π x₁ ≤ 1 := by
      calc π x₀ + π x₁ = ∑ x ∈ ({x₀, x₁} : Finset S), π x := (Finset.sum_pair hne).symm
        _ ≤ ∑ x : S, π x := Finset.sum_le_univ_sum_of_nonneg hπ_prob.nonneg
        _ = 1 := hπ_prob.sum_eq_one
    linarith [Finset.inf'_le π (mem_univ x₀), Finset.inf'_le π (mem_univ x₁)]
  set L := Real.log (1 / π_min)
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num)
    ((one_div π_min).symm ▸ (le_inv_comm₀ (by norm_num) hπmin_pos).mpr (by linarith))
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL_ge
  refine ctmcMaxTvDist_le_of_forall (by positivity) fun ν hν ↦ ?_
  have hexp_tv_one : ∀ x₀ : S, tvDistVec (NormedSpace.exp ((t₀ + s) • (P - 1)) x₀) π ≤
      (1 / 2 : ℝ) * Real.exp (-(P.spectralGap * s) + 1) := fun x₀ ↦ by
    let g : S → ℝ := fun x ↦ if x = x₀ then 1 / π x₀ else 0
    let Hts := NormedSpace.exp ((t₀ + s) • (P - 1))
    have htv_eq : 2 * tvDistVec (Hts x₀) π = ∑ y : S, π y * |(Hts *ᵥ g) y - 1| := by
      rw [tvDistVec_apply, show 2 * (1 / 2 * ∑ y : S, |Hts x₀ y - π y|) =
        ∑ y : S, |Hts x₀ y - π y| by ring]
      refine sum_congr rfl fun y _ ↦ ?_
      have hrev_ts := isReversibleMeasure_exp_smul_sub_one hrev (t₀ + s) y x₀
      have hrow : (Hts *ᵥ g) y = Hts x₀ y / π y := by
        simp only [mulVec, dotProduct]
        simp_rw [show ∀ z : S, Hts y z * g z = if z = x₀ then Hts y x₀ / π x₀ else 0 from
          fun z ↦ by dsimp [g]; split_ifs with hz <;> [subst hz; simp]; ring,
          Finset.sum_ite_eq', mem_univ, ite_true]
        field_simp [(hπ x₀).ne', (hπ y).ne']; linarith [hrev_ts]
      rw [hrow, show Hts x₀ y - π y = π y * (Hts x₀ y / π y - 1) by field_simp [(hπ y).ne'],
        abs_mul, abs_of_pos (hπ y)]
    have hmean_ts : ∑ y : S, π y * (Hts *ᵥ g) y = 1 := by
      rw [sum_mul_exp_mulVec (hrev.isStationaryMeasure hP) (t₀ + s) g]
      simp_rw [show ∀ z : S, π z * g z = if z = x₀ then 1 else 0 from fun z ↦ by
        dsimp [g]; split_ifs with hz <;> [subst hz; simp]; field_simp [(hπ z).ne'],
        Finset.sum_ite_eq', mem_univ, ite_true]
    have hcs_var : (∑ y : S, π y * |(Hts *ᵥ g) y - 1|) ^ 2 ≤ l2Var π (Hts *ᵥ g) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun y ↦ √(π y))
        (fun y ↦ √(π y) * |(Hts *ᵥ g) y - 1|)
      have h1 : (∑ y : S, π y * |(Hts *ᵥ g) y - 1|) ^ 2 =
          (∑ y : S, √(π y) * (√(π y) * |(Hts *ᵥ g) y - 1|)) ^ 2 := by
        congr 1; exact sum_congr rfl fun y _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hπ y).le]
      have hsum1 : ∑ y : S, (√(π y)) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (hπ _).le]; exact hπ_prob.sum_eq_one
      have hsum2 : ∑ y : S, (√(π y) * |(Hts *ᵥ g) y - 1|) ^ 2 = l2Var π (Hts *ᵥ g) := by
        rw [show ∑ y : S, (√(π y) * |(Hts *ᵥ g) y - 1|) ^ 2 =
            ∑ y : S, π y * ((Hts *ᵥ g) y - 1) ^ 2 from
          sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (hπ y).le, sq_abs],
          l2Var_def, l2Inner_def, l2Inner_def]
        have hmean1 : ∑ y : S, π y * ((Hts *ᵥ g) y * 1) = 1 := by simpa [mul_one] using hmean_ts
        have hexp_sq : ∑ y : S, π y * ((Hts *ᵥ g) y - 1) ^ 2 =
            ∑ y : S, π y * ((Hts *ᵥ g) y * (Hts *ᵥ g) y) - 2 * 1 + 1 := by
          simp_rw [show ∀ y : S, π y * ((Hts *ᵥ g) y - 1) ^ 2 =
            π y * ((Hts *ᵥ g) y * (Hts *ᵥ g) y) - 2 * (π y * (Hts *ᵥ g) y) + π y by intro y; ring,
            sum_add_distrib, sum_sub_distrib, ← mul_sum, hmean_ts, hπ_prob.sum_eq_one]
        rw [hexp_sq, hmean1]; ring
      rw [← h1, hsum1, one_mul, hsum2] at hcs; exact hcs
    have hπx0_inv : 1 / π x₀ ≤ Real.exp L := by
      rw [Real.exp_log (one_div_pos.mpr hπmin_pos)]
      exact one_div_le_one_div_of_le hπmin_pos (Finset.inf'_le π (mem_univ x₀))
    have hhyper_t0 : lqNorm π 2 (NormedSpace.exp (t₀ • (P - 1)) *ᵥ g) ≤ Real.exp 1 := by
      by_cases hL1 : 1 ≤ L
      · set p : ℝ := 1 + 1 / L
        have hp1 : 1 < p := by dsimp [p]; linarith [one_div_pos.mpr hL_pos]
        have hp2 : p ≤ 2 := by dsimp [p]; linarith [div_le_one_of_le₀ hL1 hL_pos.le]
        have hpt₀ : (1 / (4 * α)) * Real.log (1 / (p - 1)) ≤ t₀ := by
          rw [show 1 / (p - 1) = L by dsimp [p]; ring_nf; field_simp [hL_pos.ne']]; exact ht₀
        have hdual := l2Norm_exp_smul_sub_one_mulVec_le_lpNorm hP hrev hπ_prob hπ hα hLSI hp1 hp2
          hpt₀ g
        have hp_pos : 0 < p := by linarith
        have h1p : 1 - 1 / p = 1 / (L + 1) := by dsimp [p]; field_simp [hL_pos.ne']; ring
        have hnorm_eq : lqNorm π p g = (1 / π x₀) ^ (1 - 1 / p) := by
          rw [lqNorm_def]
          have hsum_g : ∑ x : S, π x * |g x| ^ p = (1 / π x₀) ^ (p - 1) := by
            simp_rw [show ∀ x : S, π x * |g x| ^ p = if x = x₀ then (1 / π x₀) ^ (p - 1) else 0
              from fun x ↦ by
                dsimp [g]; split_ifs with hx
                · subst hx; rw [abs_of_pos (one_div_pos.mpr (hπ x))]
                  calc π x * (1 / π x) ^ p = (1 / π x) ^ (-1 : ℝ) * (1 / π x) ^ p := by
                        rw [Real.rpow_neg (one_div_nonneg.mpr (hπ x).le), Real.rpow_one, one_div,
                          inv_inv]
                    _ = (1 / π x) ^ (p - 1) := by
                        rw [← Real.rpow_add (one_div_pos.mpr (hπ x))]; ring_nf
                · simp [Real.zero_rpow hp_pos.ne'], Finset.sum_ite_eq', mem_univ, ite_true]
          rw [hsum_g, ← Real.rpow_mul (one_div_nonneg.mpr (hπ x₀).le)]; congr 1
          field_simp [hp_pos.ne']
        refine hdual.trans (hnorm_eq ▸ (Real.rpow_le_rpow (one_div_nonneg.mpr (hπ x₀).le) hπx0_inv
          (by rw [h1p]; positivity)).trans ?_)
        rw [h1p, ← Real.exp_mul, mul_one_div]
        exact Real.exp_le_exp.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
      · push Not at hL1
        have hL2_g : lqNorm π 2 g = √(1 / π x₀) := by
          rw [lqNorm_two_eq_sqrt_l2Inner, l2Inner_def]; congr 1
          simp_rw [show ∀ x : S, π x * (g x * g x) = if x = x₀ then 1 / π x₀ else 0 from fun x ↦ by
            dsimp [g]; split_ifs with hx <;> [subst hx; simp]; field_simp [(hπ x).ne'],
            Finset.sum_ite_eq', mem_univ, ite_true]
        exact (l2Norm_exp_smul_sub_one_mulVec_le hP (hrev.isStationaryMeasure hP)
          hπ_prob.nonneg ht₀_nn g).trans (hL2_g ▸ (Real.sqrt_le_sqrt hπx0_inv).trans
          ((show √(Real.exp L) = Real.exp (L / 2) by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
            ) ▸ Real.exp_le_exp.mpr (by linarith)))
    have hvar_s : l2Var π (Hts *ᵥ g) ≤
        Real.exp (-2 * P.spectralGap * s) * l2Var π (NormedSpace.exp (t₀ • (P - 1)) *ᵥ g) := by
      dsimp [Hts]; rw [add_comm t₀ s, exp_add_smul, ← mulVec_mulVec]
      exact l2Var_exp_smul_sub_one_mulVec_le hP hrev hπ_prob hπ hs _
    have hvar_t0_le : l2Var π (NormedSpace.exp (t₀ • (P - 1)) *ᵥ g) ≤
        lqNorm π 2 (NormedSpace.exp (t₀ • (P - 1)) *ᵥ g) ^ 2 := by
      rw [lqNorm_two_eq_sqrt_l2Inner, Real.sq_sqrt (l2Inner_self_nonneg hπ_prob.nonneg _),
        l2Var_def]
      linarith [sq_nonneg (l2Inner π (NormedSpace.exp (t₀ • (P - 1)) *ᵥ g) (fun _ ↦ 1))]
    have hsq_final : (2 * tvDistVec (Hts x₀) π) ^ 2 ≤
      (Real.exp (-(P.spectralGap * s) + 1)) ^ 2 := by
      rw [htv_eq]
      calc (∑ y : S, π y * |(Hts *ᵥ g) y - 1|) ^ 2 ≤ l2Var π (Hts *ᵥ g) := hcs_var
        _ ≤ Real.exp (-2 * P.spectralGap * s) * l2Var π (NormedSpace.exp (t₀ • (P - 1)) *ᵥ g) :=
            hvar_s
        _ ≤ Real.exp (-2 * P.spectralGap * s) *
              lqNorm π 2 (NormedSpace.exp (t₀ • (P - 1)) *ᵥ g) ^ 2 :=
            mul_le_mul_of_nonneg_left hvar_t0_le (Real.exp_nonneg _)
        _ ≤ Real.exp (-2 * P.spectralGap * s) * (Real.exp 1) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (lqNorm_nonneg hπ_prob.nonneg 2 _) hhyper_t0 2) (Real.exp_nonneg _)
        _ = (Real.exp (-(P.spectralGap * s) + 1)) ^ 2 := by
            rw [sq (Real.exp 1), sq (Real.exp (-(P.spectralGap * s) + 1)), ← mul_assoc,
              ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith [le_of_sq_le_sq hsq_final (Real.exp_nonneg _)]
  calc tvDistVec (ν ᵥ* NormedSpace.exp ((t₀ + s) • (P - 1))) π
      ≤ ∑ x₀ : S, ν x₀ * tvDistVec (NormedSpace.exp ((t₀ + s) • (P - 1)) x₀) π :=
        tvDistVec_vecMul_le_sum _ π hν
    _ ≤ ∑ x₀ : S, ν x₀ * ((1 / 2 : ℝ) * Real.exp (-(P.spectralGap * s) + 1)) :=
        sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_left (hexp_tv_one x₀) (hν.nonneg x₀)
    _ = (1 / 2 : ℝ) * Real.exp (-(P.spectralGap * s) + 1) := by
        rw [← sum_mul, hν.sum_eq_one, one_mul]

/-- **Diaconis–Saloff-Coste Continuous-Time Mixing Bound**: for a finite reversible stochastic
matrix `P` on `Nontrivial S` satisfying `IsDiscreteLogSobolev P π α` (`α > 0`), for every
`ε > 0`,
`(P - 1).ctmcMixingTime π ε ≤
  max 0 ((1 / (4 * α)) * Real.log (Real.log (1 / π_min))) + (1 / P.spectralGap) * max 0 (1 +
    Real.log (1 / (2 * ε)))`. -/
theorem ctmcMixingTime_sub_one_le_log_log [DecidableEq S] [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 0 < α)
    (hLSI : P.IsDiscreteLogSobolev π α) {ε : ℝ} (hε : 0 < ε) :
    (P - 1).ctmcMixingTime π ε ≤
      max 0 ((1 / (4 * α)) * Real.log (Real.log (1 / (univ.inf' univ_nonempty π)))) +
        (1 / P.spectralGap) * max 0 (1 + Real.log (1 / (2 * ε))) := by
  have hγ_pos : 0 < P.spectralGap := by
    linarith [two_mul_le_spectralGap_of_isDiscreteLogSobolev hP hrev hπ_prob hπ hLSI]
  set s := (1 / P.spectralGap) * max 0 (1 + Real.log (1 / (2 * ε)))
  have hs_nn : 0 ≤ s := mul_nonneg (by positivity) (le_max_left _ _)
  have hbound := ctmcMaxTvDist_sub_one_le_log_log hP hrev hπ_prob hπ hα hLSI (le_max_left _ _)
    (le_max_right _ _) hs_nn
  have hγs : 1 + Real.log (1 / (2 * ε)) ≤ P.spectralGap * s :=
    (le_max_right _ _).trans_eq (by dsimp [s]; field_simp [hγ_pos.ne'])
  rw [one_div, Real.log_inv] at hγs
  have hexp_le : (1 / 2 : ℝ) * Real.exp (-(P.spectralGap * s) + 1) ≤ ε :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)).trans_eq
      (by rw [Real.exp_log (by positivity)]; ring)
  exact ctmcMixingTime_le_of_ctmcMaxTvDist_le (add_nonneg (le_max_left _ _) hs_nn)
    (hbound.trans hexp_le)

end Hypercontractivity

end Matrix
