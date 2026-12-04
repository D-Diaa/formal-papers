module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Continuous-Time Markov Chain Mixing Times and Uniformization Bounds

Total-variation contraction, no-jump bounds, substochastic remainder total-variation bounds,
worst-case continuous-time total-variation distance (`Matrix.ctmcMaxTvDist`), continuous-time
mixing time (`Matrix.ctmcMixingTime`), Poisson uniformization convergence for primitive
uniformized chains, and exact two-state flip-generator witnesses.

## Main declarations

* `ProbabilityTheory.tvDistVec_smul_add_le`, `ProbabilityTheory.tvDistVec_vecMul_smul_add_le`,
  `ProbabilityTheory.tvDistVec_vecMul_le_of_smul_le`.
* `Matrix.isProbDist_vecMul_exp_smul`, `Matrix.tvDistVec_vecMul_exp_smul_le`,
  `Matrix.tvDistVec_vecMul_exp_smul_antitone`, `Matrix.exp_smul_ge_exp_neg_mul_one`,
  `Matrix.tvDistVec_vecMul_exp_smul_self_le`, `Matrix.tvDistVec_vecMul_exp_smul_self_le_mul`.
* `Matrix.ctmcMaxTvDist`, `Matrix.bddAbove_ctmcMaxTvDist_set`,
  `Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist`, `Matrix.ctmcMaxTvDist_eq_sup'`,
  `Matrix.ctmcMaxTvDist_le_iff`, `Matrix.ctmcMaxTvDist_antitone`,
  `Matrix.continuous_ctmcMaxTvDist`, `Matrix.ctmcMaxTvDist_scaled_exp_add_le`.
* `Matrix.ctmcMixingTime`, `Matrix.isClosed_ctmcMixingTime_set`, `Matrix.ctmcMixingTime_nonneg`,
  `Matrix.ctmcMixingTime_le_of_forall_le`, `Matrix.ctmcMixingTime_le_of_ctmcMaxTvDist_le`,
  `Matrix.tvDistVec_vecMul_exp_ctmcMixingTime_le`, `Matrix.ctmcMaxTvDist_ctmcMixingTime_le`,
  `Matrix.ctmcMaxTvDist_ctmcMixingTime_le_of_forall`,
  `Matrix.ctmcMaxTvDist_le_of_ctmcMixingTime_le`, `Matrix.ctmcMixingTime_le_iff`.
* `Matrix.tvDistVec_vecMul_exp_le_tsum_poisson`, `Matrix.tvDistVec_vecMul_exp_le_poisson_sum`,
  `Matrix.ctmcMaxTvDist_le_poisson_sum`, `Matrix.ctmcMaxTvDist_le_poisson_split`,
  `Matrix.tendsto_ctmcMaxTvDist_of_isPrimitive`,
  `Matrix.exists_tvDistVec_vecMul_exp_le_of_isPrimitive`,
  `Matrix.ctmcMaxTvDist_ctmcMixingTime_le_of_isPrimitive`,
  `Matrix.tvDistVec_vecMul_exp_ctmcMixingTime_le_of_isPrimitive`.
* `Matrix.uniformizedChain_flipGeneratorFinTwo_two`,
  `Matrix.isPrimitive_uniformizedChain_flipGeneratorFinTwo_two`,
  `Matrix.vecMul_flipGeneratorFinTwo_uniform`, `Matrix.exp_smul_flipGeneratorFinTwo_apply`,
  `Matrix.ctmcMaxTvDist_flipGeneratorFinTwo`,
  `Matrix.ctmcMixingTime_flipGeneratorFinTwo_of_le_half`,
  `Matrix.ctmcMixingTime_flipGeneratorFinTwo_of_half_le`,
  `Matrix.ctmcMixingTime_flipGeneratorFinTwo_pos`,
  `Matrix.not_ctmcMaxTvDist_flipGeneratorFinTwo_le_zero`.
-/

@[expose] public section

open scoped BigOperators Matrix Topology
open Filter Finset

/-! ### 1. Substochastic remainder total-variation bounds -/

namespace ProbabilityTheory

section SubstochasticRemainder
variable {S : Type*} [Fintype S]

/-- Total-variation remainder bound for a substochastic decomposition `w • μ + r`: if
`0 ≤ w ≤ 1`, `π` is a probability distribution, and `r ≥ 0` has total mass `1 - w`, then
`tvDistVec (w • μ + r) π ≤ w * tvDistVec μ π + (1 - w)`. -/
theorem tvDistVec_smul_add_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {μ r π : S → ℝ} (hπ : IsProbDist π) (hr_nn : ∀ x, 0 ≤ r x) (hr_sum : ∑ x, r x = 1 - w) :
    tvDistVec (w • μ + r) π ≤ w * tvDistVec μ π + (1 - w) := by
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hpt (x : S) : |(w • μ + r) x - π x| ≤ w * |μ x - π x| + (r x + (1 - w) * π x) := by
    have hrem : |r x - (1 - w) * π x| ≤ r x + (1 - w) * π x := (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hr_nn x), abs_of_nonneg (mul_nonneg h1w (hπ.nonneg x))])
    calc |(w • μ + r) x - π x|
        = |w * (μ x - π x) + (r x - (1 - w) * π x)| := by simp; ring_nf
      _ ≤ |w * (μ x - π x)| + |r x - (1 - w) * π x| := abs_add_le _ _
      _ ≤ w * |μ x - π x| + (r x + (1 - w) * π x) := by
          rw [abs_mul, abs_of_nonneg hw0]; linarith
  have hsum : ∑ x : S, |(w • μ + r) x - π x| ≤ w * (∑ x : S, |μ x - π x|) + 2 * (1 - w) := by
    calc ∑ x : S, |(w • μ + r) x - π x|
        ≤ ∑ x : S, (w * |μ x - π x| + (r x + (1 - w) * π x)) := sum_le_sum fun x _ ↦ hpt x
      _ = w * (∑ x : S, |μ x - π x|) + ((∑ x : S, r x) + (1 - w) * (∑ x : S, π x)) := by
          simp only [sum_add_distrib, mul_sum]
      _ = w * (∑ x : S, |μ x - π x|) + 2 * (1 - w) := by rw [hr_sum, hπ.sum_eq_one]; ring
  rw [tvDistVec_apply, tvDistVec_apply]; linarith

/-- Matrix substochastic remainder bound: if a row-stochastic matrix decomposes as `M = w • P + R`
with `0 ≤ w ≤ 1`, `P` row-stochastic, and `R` entrywise nonnegative, then for any probability
distributions `ν` and `π`, `tvDistVec (ν ᵥ* M) π ≤ w * tvDistVec (ν ᵥ* P) π + (1 - w)`. -/
theorem tvDistVec_vecMul_smul_add_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {M P R : Matrix S S ℝ} (hM : IsStochasticMatrix M) (hP : IsStochasticMatrix P)
    (hR : ∀ i j, 0 ≤ R i j) (hEq : M = w • P + R) {ν π : S → ℝ} (hν : IsProbDist ν)
    (hπ : IsProbDist π) : tvDistVec (ν ᵥ* M) π ≤ w * tvDistVec (ν ᵥ* P) π + (1 - w) := by
  have hrow (i : S) : ∑ j : S, R i j = 1 - w := by
    have h1 := hM.row_sum i
    rw [hEq] at h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hP.row_sum i, mul_one] at h1
    linarith
  rw [hEq, Matrix.vecMul_add, Matrix.vecMul_smul]
  refine tvDistVec_smul_add_le hw0 hw1 hπ
    (fun j ↦ sum_nonneg fun i _ ↦ mul_nonneg (hν.nonneg i) (hR i j)) ?_
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_comm]
  calc ∑ i : S, ∑ j : S, ν i * R i j
      = ∑ i : S, ν i * ∑ j : S, R i j := sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
    _ = 1 - w := by simp_rw [hrow, ← sum_mul, hν.sum_eq_one, one_mul]

/-- Entrywise dominance form of the substochastic remainder bound: if `M` and `P` are
row-stochastic and `w * P i j ≤ M i j` for all `i, j` (`0 ≤ w ≤ 1`), then
`tvDistVec (ν ᵥ* M) π ≤ w * tvDistVec (ν ᵥ* P) π + (1 - w)`. -/
theorem tvDistVec_vecMul_le_of_smul_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {M P : Matrix S S ℝ} (hM : IsStochasticMatrix M) (hP : IsStochasticMatrix P)
    (hle : ∀ i j, w * P i j ≤ M i j) {ν π : S → ℝ} (hν : IsProbDist ν) (hπ : IsProbDist π) :
    tvDistVec (ν ᵥ* M) π ≤ w * tvDistVec (ν ᵥ* P) π + (1 - w) :=
  tvDistVec_vecMul_smul_add_le hw0 hw1 hM hP (R := M - w • P)
    (fun i j ↦ sub_nonneg.mpr (hle i j)) (by simp) hν hπ

end SubstochasticRemainder

end ProbabilityTheory

/-! ### 2. Continuous-time total-variation contraction and no-jump bounds -/

namespace Matrix
open ProbabilityTheory

private lemma hasSum_poisson_weights (a : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-a) * (a ^ n / (n.factorial : ℝ))) 1 := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).mul_left (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring

private lemma poisson_weight_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ Real.exp (-a) * (a ^ n / (n.factorial : ℝ)) :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ha n) (Nat.cast_nonneg _))

section ContinuousContraction
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Forward evolution under a Markov generator preserves `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_vecMul_exp_smul {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) {μ : S → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (μ ᵥ* NormedSpace.exp (t • Q)) :=
  (isStochasticMatrix_exp_smul hQ ht).vecMul_isProbDist hμ

/-- Total-variation contraction for the continuous-time semigroup `NormedSpace.exp (t • Q)`. -/
theorem tvDistVec_vecMul_exp_smul_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) (μ ν : S → ℝ) :
    tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) (ν ᵥ* NormedSpace.exp (t • Q)) ≤ tvDistVec μ ν := by
  rw [tvDistVec_apply, tvDistVec_apply]
  exact mul_le_mul_of_nonneg_left (sum_abs_vecMul_exp_smul_sub_le hQ ht μ ν) (by norm_num)

/-- Monotonicity of distance to a stationary vector: if `π ᵥ* Q = 0`, then
`t ↦ tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π` is antitone on `ℝ`. -/
theorem tvDistVec_vecMul_exp_smul_antitone {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ : π ᵥ* Q = 0) (μ : S → ℝ) :
    Antitone (fun t : ℝ ↦ tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π) := by
  intro s t hst
  have hexp : NormedSpace.exp (t • Q) =
      NormedSpace.exp (s • Q) * NormedSpace.exp ((t - s) • Q) := by
    rw [← exp_add_smul, add_sub_cancel]
  calc tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π
      = tvDistVec ((μ ᵥ* NormedSpace.exp (s • Q)) ᵥ* NormedSpace.exp ((t - s) • Q))
          (π ᵥ* NormedSpace.exp ((t - s) • Q)) := by
        rw [hexp, ← vecMul_vecMul, vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπ (t - s)]
    _ ≤ tvDistVec (μ ᵥ* NormedSpace.exp (s • Q)) π :=
        tvDistVec_vecMul_exp_smul_le hQ (sub_nonneg.mpr hst) _ _

/-- No-jump entrywise lower bound: if `0 ≤ Λ` bounds every departure rate of a Markov generator
`Q` and `0 ≤ t`, then `e^{-(Λ t)} I ≤ exp (t • Q)` entrywise. -/
theorem exp_smul_ge_exp_neg_mul_one {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) {t : ℝ} (ht : 0 ≤ t) (i j : S) :
    Real.exp (-(Λ * t)) * (1 : Matrix S S ℝ) i j ≤ NormedSpace.exp (t • Q) i j := by
  rcases hΛ.eq_or_lt with rfl | hΛpos
  · have hQ0 : Q = 0 := by
      ext a b
      have hdep : departureRate Q a = 0 :=
        le_antisymm (hbound a) (departureRate_nonneg hQ.isMetzler a)
      by_cases hab : a = b
      · subst hab; rw [hQ.diag_eq_neg_departureRate a, hdep, neg_zero]; rfl
      · rw [departureRate_def] at hdep
        exact (sum_eq_zero_iff_of_nonneg fun c hc ↦
          hQ.offDiag (ne_of_mem_erase hc).symm).mp hdep b (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩)
    simp [hQ0]
  · have hsum := hasSum_exp_smul_uniformizedChain_apply Q hΛpos.ne' t i j
    have hnn : ∀ n : ℕ, 0 ≤ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (uniformizedChain Q Λ ^ n) i j := fun n ↦
      mul_nonneg (poisson_weight_nonneg (mul_nonneg hΛpos.le ht) n)
        ((isStochasticMatrix_uniformizedChain_pow hQ hΛpos hbound n).nonneg i j)
    simpa [pow_zero] using sum_le_hasSum ({0} : Finset ℕ) (fun n _ ↦ hnn n) hsum

/-- No-jump total-variation bound: `tvDistVec (μ ᵥ* exp (t • Q)) μ ≤ 1 - e^{-(Λ t)}` whenever
`0 ≤ Λ` bounds every departure rate of `Q` and `0 ≤ t`. -/
theorem tvDistVec_vecMul_exp_smul_self_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) {t : ℝ} (ht : 0 ≤ t)
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) μ ≤ 1 - Real.exp (-(Λ * t)) := by
  have hw0 : 0 ≤ Real.exp (-(Λ * t)) := (Real.exp_pos _).le
  have hw1 : Real.exp (-(Λ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hΛ ht))
  simpa [vecMul_one, tvDistVec_self] using tvDistVec_vecMul_le_of_smul_le hw0 hw1
    (isStochasticMatrix_exp_smul hQ ht) isStochasticMatrix_one
    (exp_smul_ge_exp_neg_mul_one hQ hΛ hbound ht) hμ hμ

/-- Linearized no-jump total-variation bound: `tvDistVec (μ ᵥ* exp (t • Q)) μ ≤ Λ * t`. -/
theorem tvDistVec_vecMul_exp_smul_self_le_mul {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) {t : ℝ} (ht : 0 ≤ t)
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) μ ≤ Λ * t :=
  (tvDistVec_vecMul_exp_smul_self_le hQ hΛ hbound ht hμ).trans
    (by linarith [Real.add_one_le_exp (-(Λ * t))])

end ContinuousContraction

/-! ### 3. Worst-case continuous-time TV distance and mixing time -/

section ContinuousMixingTime
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Worst-case continuous-time total-variation distance at time `t`:
`sup {tvDistVec (ν ᵥ* exp (t • Q)) π | IsProbDist ν}`. -/
noncomputable def ctmcMaxTvDist (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ ν : S → ℝ, IsProbDist ν ∧ r = tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π}

/-- Definitional expansion of `Matrix.ctmcMaxTvDist`. -/
lemma ctmcMaxTvDist_def (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) :
    Q.ctmcMaxTvDist π t = sSup {r : ℝ | ∃ ν : S → ℝ, IsProbDist ν ∧
      r = tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π} := rfl

/-- `Matrix.ctmcMaxTvDist` is nonnegative for all `Q`, `π`, and `t`. -/
lemma ctmcMaxTvDist_nonneg (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) : 0 ≤ Q.ctmcMaxTvDist π t :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ tvDistVec_nonneg _ _

private lemma ctmcMaxTvDist_le_sup'_aux [Nonempty S] (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ)
    {ν : S → ℝ} (hν : IsProbDist ν) : tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤
      univ.sup' univ_nonempty (fun x : S ↦ tvDistVec (NormedSpace.exp (t • Q) x) π) := by
  set M := univ.sup' univ_nonempty (fun x : S ↦ tvDistVec (NormedSpace.exp (t • Q) x) π)
  refine (tvDistVec_vecMul_le_sum (NormedSpace.exp (t • Q)) π hν).trans ?_
  calc ∑ x : S, ν x * tvDistVec (NormedSpace.exp (t • Q) x) π
      ≤ ∑ x : S, ν x * M := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (le_sup' (f := fun y ↦ tvDistVec (NormedSpace.exp (t • Q) y) π) (mem_univ x))
        (hν.nonneg x)
    _ = M := by rw [← sum_mul, hν.sum_eq_one, one_mul]

/-- The set defining `Matrix.ctmcMaxTvDist` is bounded above. -/
theorem bddAbove_ctmcMaxTvDist_set (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) :
    BddAbove {r : ℝ | ∃ ν : S → ℝ, IsProbDist ν ∧
      r = tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π} := by
  by_cases hE : IsEmpty S
  · exact ⟨0, fun _ ⟨_, _, hr⟩ ↦ by subst hr; simp [tvDistVec_apply]⟩
  · have := not_isEmpty_iff.mp hE
    exact ⟨_, fun _ ⟨ν, hν, hr⟩ ↦ hr ▸ ctmcMaxTvDist_le_sup'_aux Q π t hν⟩

/-- Every probability distribution `ν` has TV distance at most `Q.ctmcMaxTvDist π t`. -/
theorem tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ Q.ctmcMaxTvDist π t :=
  le_csSup (bddAbove_ctmcMaxTvDist_set Q π t) ⟨ν, hν, rfl⟩

/-- Upper bound for `Matrix.ctmcMaxTvDist` from a uniform nonnegative bound over distributions. -/
theorem ctmcMaxTvDist_le_of_forall {Q : Matrix S S ℝ} {π : S → ℝ} {t c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ν : S → ℝ, IsProbDist ν → tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ c) :
    Q.ctmcMaxTvDist π t ≤ c :=
  Real.sSup_le (fun _ ⟨ν, hν, hr⟩ ↦ hr ▸ h ν hν) hc

/-- On a nonempty finite state space, `ctmcMaxTvDist` equals the maximum over Dirac point masses. -/
theorem ctmcMaxTvDist_eq_sup' [Nonempty S] (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) :
    Q.ctmcMaxTvDist π t =
      univ.sup' univ_nonempty (fun x : S ↦ tvDistVec (NormedSpace.exp (t • Q) x) π) := by
  refine le_antisymm
    (Real.sSup_le (fun _ ⟨ν, hν, hr⟩ ↦ hr ▸ ctmcMaxTvDist_le_sup'_aux Q π t hν)
      ((tvDistVec_nonneg _ _).trans
        (le_sup' (f := fun x : S ↦ tvDistVec (NormedSpace.exp (t • Q) x) π)
          (mem_univ (Classical.arbitrary S)))))
    (sup'_le _ _ fun x _ ↦ ?_)
  exact (show Pi.single x (1 : ℝ) ᵥ* NormedSpace.exp (t • Q) = NormedSpace.exp (t • Q) x by
    ext y; simp [vecMul, dotProduct, Pi.single_apply]) ▸
    tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t (isProbDist_pi_single x)

/-- Upper-bound characterization of `ctmcMaxTvDist` on a nonempty finite state space. -/
theorem ctmcMaxTvDist_le_iff [Nonempty S] (Q : Matrix S S ℝ) (π : S → ℝ) (t c : ℝ) :
    Q.ctmcMaxTvDist π t ≤ c ↔
      ∀ ν : S → ℝ, IsProbDist ν → tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ c := by
  refine ⟨fun h ν hν ↦ (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t hν).trans h, fun h ↦ ?_⟩
  obtain ⟨x⟩ := ‹Nonempty S›
  exact ctmcMaxTvDist_le_of_forall
    ((tvDistVec_nonneg _ _).trans (h (Pi.single x 1) (isProbDist_pi_single x))) h

/-- Upper-bound characterization of `ctmcMaxTvDist` for nonnegative `c` (no `[Nonempty S]`). -/
theorem ctmcMaxTvDist_le_iff_of_nonneg (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) {c : ℝ}
    (hc : 0 ≤ c) : Q.ctmcMaxTvDist π t ≤ c ↔
      ∀ ν : S → ℝ, IsProbDist ν → tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ c :=
  ⟨fun h _ hν ↦ (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t hν).trans h,
    ctmcMaxTvDist_le_of_forall hc⟩

/-- For a Markov generator `Q`, `0 ≤ t`, and probability distribution `π`, `ctmcMaxTvDist ≤ 1`. -/
theorem ctmcMaxTvDist_le_one {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hπ : IsProbDist π) {t : ℝ} (ht : 0 ≤ t) : Q.ctmcMaxTvDist π t ≤ 1 :=
  ctmcMaxTvDist_le_of_forall zero_le_one fun _ hν ↦
    tvDistVec_le_one (isProbDist_vecMul_exp_smul hQ ht hν) hπ

/-- For a Markov generator `Q` with `π ᵥ* Q = 0`, `Q.ctmcMaxTvDist π` is antitone on `ℝ`. -/
theorem ctmcMaxTvDist_antitone {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) : Antitone (Q.ctmcMaxTvDist π) :=
  fun s _ hst ↦ ctmcMaxTvDist_le_of_forall (ctmcMaxTvDist_nonneg Q π s) fun ν hν ↦
    (tvDistVec_vecMul_exp_smul_antitone hQ hπ ν hst).trans
      (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π s hν)

private lemma continuous_tvDistVec_vecMul_exp_smul (Q : Matrix S S ℝ) (π ν : S → ℝ) :
    Continuous (fun t : ℝ ↦ tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π) := by
  have hrow (y : S) : Continuous (fun t : ℝ ↦ (ν ᵥ* NormedSpace.exp (t • Q)) y) := by
    simp only [vecMul, dotProduct]
    exact continuous_finsetSum univ fun x _ ↦
      continuous_const.mul ((continuous_apply_apply x y).comp (continuous_exp_smul Q))
  have hsum : Continuous (fun t : ℝ ↦ ∑ y : S, |(ν ᵥ* NormedSpace.exp (t • Q)) y - π y|) :=
    continuous_finsetSum univ fun y _ ↦ ((hrow y).sub continuous_const).abs
  simpa only [tvDistVec_apply] using hsum.const_mul (1 / 2 : ℝ)

private lemma continuous_finset_sup'_of_continuous {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun t : ℝ ↦ s.sup' hs (fun i ↦ f i t)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a s' ha hs' ih =>
    have heq : (fun t : ℝ ↦ (cons a s' ha).sup' (cons_nonempty ha) (fun i ↦ f i t)) =
        fun t : ℝ ↦ max (f a t) (s'.sup' hs' (fun i ↦ f i t)) := by ext t; exact sup'_cons hs' _
    rw [heq]; exact (hf a).max ih

/-- Continuity of `t ↦ Q.ctmcMaxTvDist π t` on all of `ℝ`. -/
theorem continuous_ctmcMaxTvDist (Q : Matrix S S ℝ) (π : S → ℝ) :
    Continuous (Q.ctmcMaxTvDist π) := by
  by_cases hE : IsEmpty S
  · have hzero : Q.ctmcMaxTvDist π = fun _ ↦ (0 : ℝ) := funext fun t ↦
      le_antisymm (ctmcMaxTvDist_le_of_forall le_rfl fun _ hν ↦
        (IsEmpty.false hν.nonempty.some).elim) (ctmcMaxTvDist_nonneg Q π t)
    rw [hzero]; exact continuous_const
  · have : Nonempty S := not_isEmpty_iff.mp hE
    rw [show Q.ctmcMaxTvDist π = fun t ↦
        univ.sup' univ_nonempty (fun x : S ↦ tvDistVec (NormedSpace.exp (t • Q) x) π) from
      funext fun t ↦ ctmcMaxTvDist_eq_sup' Q π t]
    refine continuous_finset_sup'_of_continuous univ_nonempty fun x ↦ ?_
    have heq (t : ℝ) : NormedSpace.exp (t • Q) x = Pi.single x (1 : ℝ) ᵥ* NormedSpace.exp (t • Q) :=
      by ext y; simp [vecMul, dotProduct, Pi.single_apply]
    simpa only [heq] using continuous_tvDistVec_vecMul_exp_smul Q π (Pi.single x (1 : ℝ))

/-- Continuous-time total-variation mixing time at threshold `ε`:
`sInf {t ≥ 0 | ∀ ν, IsProbDist ν → tvDistVec (ν ᵥ* exp (t • Q)) π ≤ ε}`. -/
noncomputable def ctmcMixingTime (Q : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ ν : S → ℝ, IsProbDist ν →
    tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ ε}

/-- Definitional expansion of `Matrix.ctmcMixingTime`. -/
lemma ctmcMixingTime_def (Q : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    Q.ctmcMixingTime π ε = sInf {t : ℝ | 0 ≤ t ∧ ∀ ν : S → ℝ, IsProbDist ν →
      tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ ε} := rfl

/-- `Matrix.ctmcMixingTime` is always nonnegative. -/
theorem ctmcMixingTime_nonneg (Q : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    0 ≤ Q.ctmcMixingTime π ε := Real.sInf_nonneg fun _ ht ↦ ht.1

/-- The feasible mixing-time set is closed in `ℝ`. -/
theorem isClosed_ctmcMixingTime_set (Q : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ ∀ ν : S → ℝ, IsProbDist ν →
      tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ ε} := by
  have heq : {t : ℝ | 0 ≤ t ∧ ∀ ν : S → ℝ, IsProbDist ν →
      tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ ε} = Set.Ici 0 ∩ ⋂ ν : S → ℝ,
        ⋂ (_ : IsProbDist ν), {t : ℝ | tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ ε} := by
    ext t; simp
  rw [heq]
  exact isClosed_Ici.inter (isClosed_iInter fun ν ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_tvDistVec_vecMul_exp_smul Q π ν) continuous_const)

/-- Upper bound for `ctmcMixingTime` from a witnessing time `t ≥ 0` meeting `ε` for every `ν`. -/
theorem ctmcMixingTime_le_of_forall_le {Q : Matrix S S ℝ} {π : S → ℝ} {ε t : ℝ} (ht : 0 ≤ t)
    (h : ∀ ν : S → ℝ, IsProbDist ν → tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ ε) :
    Q.ctmcMixingTime π ε ≤ t := csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht, h⟩

/-- Upper bound for `ctmcMixingTime` from `Q.ctmcMaxTvDist π t ≤ ε` (`0 ≤ t`). -/
theorem ctmcMixingTime_le_of_ctmcMaxTvDist_le {Q : Matrix S S ℝ} {π : S → ℝ} {ε t : ℝ}
    (ht : 0 ≤ t) (h : Q.ctmcMaxTvDist π t ≤ ε) : Q.ctmcMixingTime π ε ≤ t :=
  ctmcMixingTime_le_of_forall_le ht fun _ hν ↦
    (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t hν).trans h

/-- Attainment by closedness: whenever some `t ≥ 0` satisfies the uniform `ε`-bound, every
probability distribution `ν` satisfies `tvDistVec (ν ᵥ* exp (ctmcMixingTime • Q)) π ≤ ε`. -/
theorem tvDistVec_vecMul_exp_ctmcMixingTime_le {Q : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (hmix : ∃ t : ℝ, 0 ≤ t ∧ ∀ ν : S → ℝ, IsProbDist ν →
      tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ ε)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    tvDistVec (ν ᵥ* NormedSpace.exp (Q.ctmcMixingTime π ε • Q)) π ≤ ε :=
  ((isClosed_ctmcMixingTime_set Q π ε).csInf_mem hmix ⟨0, fun _ hs ↦ hs.1⟩).2 ν hν

/-- Attainment for `ctmcMaxTvDist`: if `∃ t ≥ 0, Q.ctmcMaxTvDist π t ≤ ε`, then
`Q.ctmcMaxTvDist π (Q.ctmcMixingTime π ε) ≤ ε`. -/
theorem ctmcMaxTvDist_ctmcMixingTime_le {Q : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (hmix : ∃ t : ℝ, 0 ≤ t ∧ Q.ctmcMaxTvDist π t ≤ ε) :
    Q.ctmcMaxTvDist π (Q.ctmcMixingTime π ε) ≤ ε := by
  obtain ⟨t, ht, htle⟩ := hmix
  exact ctmcMaxTvDist_le_of_forall ((ctmcMaxTvDist_nonneg Q π t).trans htle) fun ν hν ↦
    tvDistVec_vecMul_exp_ctmcMixingTime_le
      ⟨t, ht, fun μ hμ ↦ (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t hμ).trans htle⟩ hν

/-- Attainment for `ctmcMaxTvDist` on a nonempty state space from the `∀ ν` mixing witness. -/
theorem ctmcMaxTvDist_ctmcMixingTime_le_of_forall [Nonempty S] {Q : Matrix S S ℝ} {π : S → ℝ}
    {ε : ℝ} (hmix : ∃ t : ℝ, 0 ≤ t ∧ ∀ ν : S → ℝ, IsProbDist ν →
      tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ ε) :
    Q.ctmcMaxTvDist π (Q.ctmcMixingTime π ε) ≤ ε :=
  (ctmcMaxTvDist_le_iff Q π _ ε).mpr fun _ hν ↦ tvDistVec_vecMul_exp_ctmcMixingTime_le hmix hν

/-- Monotonicity beyond the mixing time: for `t ≥ Q.ctmcMixingTime π ε`,
`Q.ctmcMaxTvDist π t ≤ ε`. -/
theorem ctmcMaxTvDist_le_of_ctmcMixingTime_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ : π ᵥ* Q = 0) {ε t : ℝ}
    (hmix : ∃ s : ℝ, 0 ≤ s ∧ Q.ctmcMaxTvDist π s ≤ ε) (ht : Q.ctmcMixingTime π ε ≤ t) :
    Q.ctmcMaxTvDist π t ≤ ε :=
  (ctmcMaxTvDist_antitone hQ hπ ht).trans (ctmcMaxTvDist_ctmcMixingTime_le hmix)

/-- Threshold equivalence for `t ≥ 0`: `Q.ctmcMixingTime π ε ≤ t ↔ Q.ctmcMaxTvDist π t ≤ ε`. -/
theorem ctmcMixingTime_le_iff {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) {ε t : ℝ} (hmix : ∃ s : ℝ, 0 ≤ s ∧ Q.ctmcMaxTvDist π s ≤ ε)
    (ht : 0 ≤ t) : Q.ctmcMixingTime π ε ≤ t ↔ Q.ctmcMaxTvDist π t ≤ ε :=
  ⟨ctmcMaxTvDist_le_of_ctmcMixingTime_le hQ hπ hmix, ctmcMixingTime_le_of_ctmcMaxTvDist_le ht⟩

/-- Scaled-exponential substochastic remainder bound: if a row-stochastic matrix decomposes as
`M = e^{-(Λ (1 - c) τ)} • exp ((c * τ) • Q) + R` with `R ≥ 0`, `0 ≤ c ≤ 1`, `0 ≤ Λ`, `0 ≤ τ`,
then `tvDistVec (ν ᵥ* M) π` is bounded by `e^{-(Λ (1 - c) τ)} * ctmcMaxTvDist + (1 - e^{-...})`.
-/
theorem ctmcMaxTvDist_scaled_exp_add_le {Q M R : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hM : IsStochasticMatrix M) (hR : ∀ i j, 0 ≤ R i j) {Λ c τ : ℝ} (hΛ : 0 ≤ Λ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hτ : 0 ≤ τ)
    (hEq : M = Real.exp (-(Λ * (1 - c) * τ)) • NormedSpace.exp ((c * τ) • Q) + R)
    {ν π : S → ℝ} (hν : IsProbDist ν) (hπ : IsProbDist π) :
    tvDistVec (ν ᵥ* M) π ≤ Real.exp (-(Λ * (1 - c) * τ)) * Q.ctmcMaxTvDist π (c * τ) +
      (1 - Real.exp (-(Λ * (1 - c) * τ))) := by
  have hw0 : 0 ≤ Real.exp (-(Λ * (1 - c) * τ)) := (Real.exp_pos _).le
  have hw1 : Real.exp (-(Λ * (1 - c) * τ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (mul_nonneg hΛ (sub_nonneg.mpr hc1)) hτ))
  have hP := isStochasticMatrix_exp_smul hQ (mul_nonneg hc0 hτ)
  refine (tvDistVec_vecMul_smul_add_le hw0 hw1 hM hP hR hEq hν hπ).trans ?_
  gcongr; exact tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π (c * τ) hν

end ContinuousMixingTime

/-! ### 4. Poisson uniformization TV bounds and mixing for primitive chains -/

section UniformizationMixing
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Vectorwise Poisson uniformization TV bound: `tvDistVec (μ ᵥ* exp (t • Q)) π` is bounded above
by the Poisson-weighted series of discrete distances `tvDistVec (μ ᵥ* P_Λ^n) π`. -/
theorem tvDistVec_vecMul_exp_le_tsum_poisson {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) {t : ℝ} (ht : 0 ≤ t)
    (μ π : S → ℝ) : tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π ≤
      ∑' n : ℕ, Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
        tvDistVec (μ ᵥ* uniformizedChain Q Λ ^ n) π := by
  set P := uniformizedChain Q Λ
  set w : ℕ → ℝ := fun n ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))
  have hw_nn (n : ℕ) : 0 ≤ w n := poisson_weight_nonneg (mul_nonneg hΛ.le ht) n
  have hw_sum : HasSum w 1 := hasSum_poisson_weights (Λ * t)
  have hdiff_bdd (n : ℕ) (j : S) : |(μ ᵥ* P ^ n) j - π j| ≤ (∑ i : S, |μ i|) + |π j| := by
    have h1 : |(μ ᵥ* P ^ n) j| ≤ ∑ i : S, |μ i| :=
      (single_le_sum (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans
        (sum_abs_vecMul_le_of_isStochasticMatrix
          (isStochasticMatrix_uniformizedChain_pow hQ hΛ hbound n) μ)
    linarith [abs_sub ((μ ᵥ* P ^ n) j) (π j)]
  have hs_abs (j : S) : Summable (fun n : ℕ ↦ w n * |(μ ᵥ* P ^ n) j - π j|) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) (abs_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left (hdiff_bdd n j) (hw_nn n)) (hw_sum.summable.mul_right _)
  have hvec_hasSum (j : S) : HasSum (fun n : ℕ ↦ w n * (μ ᵥ* P ^ n) j)
      ((μ ᵥ* NormedSpace.exp (t • Q)) j) := by
    simp only [vecMul, dotProduct]
    have hi (i : S) : HasSum (fun n : ℕ ↦ w n * (μ i * (P ^ n) i j))
        (μ i * NormedSpace.exp (t • Q) i j) :=
      ((hasSum_exp_smul_uniformizedChain_apply Q hΛ.ne' t i j).mul_left (μ i)).congr_fun
        fun n ↦ by dsimp only [w, P]; ring
    simpa only [Finset.mul_sum] using hasSum_sum fun i _ ↦ hi i
  have hsub_hasSum (j : S) : HasSum (fun n : ℕ ↦ w n * ((μ ᵥ* P ^ n) j - π j))
      ((μ ᵥ* NormedSpace.exp (t • Q)) j - π j) := by
    simpa [one_mul, mul_sub] using (hvec_hasSum j).sub (hw_sum.mul_right (π j))
  have hj_le (j : S) : |(μ ᵥ* NormedSpace.exp (t • Q)) j - π j| ≤
      ∑' n : ℕ, w n * |(μ ᵥ* P ^ n) j - π j| := by
    rw [← (hsub_hasSum j).tsum_eq]
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn _)] using
      norm_tsum_le_tsum_norm (f := fun n ↦ w n * ((μ ᵥ* P ^ n) j - π j))
        (by simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn _)] using hs_abs j)
  have hsum_le : ∑ j : S, |(μ ᵥ* NormedSpace.exp (t • Q)) j - π j| ≤
      ∑' n : ℕ, w n * ∑ j : S, |(μ ᵥ* P ^ n) j - π j| := calc
    _ ≤ ∑ j : S, ∑' n : ℕ, w n * |(μ ᵥ* P ^ n) j - π j| := sum_le_sum fun j _ ↦ hj_le j
    _ = ∑' n : ℕ, ∑ j : S, w n * |(μ ᵥ* P ^ n) j - π j| := (Summable.tsum_finsetSum fun j _ ↦
        hs_abs j).symm
    _ = ∑' n : ℕ, w n * ∑ j : S, |(μ ᵥ* P ^ n) j - π j| := tsum_congr fun _ ↦ (mul_sum ..).symm
  rw [tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ j : S, |(μ ᵥ* NormedSpace.exp (t • Q)) j - π j|
      ≤ (1 / 2 : ℝ) * ∑' n : ℕ, w n * ∑ j : S, |(μ ᵥ* P ^ n) j - π j| :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = ∑' n : ℕ, w n * tvDistVec (μ ᵥ* P ^ n) π := by
        rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by rw [tvDistVec_apply]; ring

private lemma summable_poisson_maxTvDist {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) {t : ℝ} (ht : 0 ≤ t)
    (π : S → ℝ) : Summable fun n : ℕ ↦
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (uniformizedChain Q Λ).maxTvDist π n := by
  set P := uniformizedChain Q Λ
  set C : ℝ := (1 / 2 : ℝ) * (1 + ∑ j : S, |π j|)
  have hC : 0 ≤ C := mul_nonneg (by norm_num)
    (by linarith [sum_nonneg (s := univ) fun j _ ↦ abs_nonneg (π j)])
  have hbdd (n : ℕ) : P.maxTvDist π n ≤ C := maxTvDist_le_of_forall hC fun ν hν ↦ by
    have hprob := (isStochasticMatrix_uniformizedChain_pow hQ hΛ hbound n).vecMul_isProbDist hν
    rw [tvDistVec_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∑ j : S, |(ν ᵥ* P ^ n) j - π j|
        ≤ ∑ j : S, ((ν ᵥ* P ^ n) j + |π j|) := sum_le_sum fun j _ ↦
          (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hprob.nonneg j)])
      _ = 1 + ∑ j : S, |π j| := by rw [sum_add_distrib, hprob.sum_eq_one]
  exact Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (poisson_weight_nonneg (mul_nonneg hΛ.le ht) n) (maxTvDist_nonneg P π n))
    (fun n ↦ mul_le_mul_of_nonneg_left (hbdd n) (poisson_weight_nonneg (mul_nonneg hΛ.le ht) n))
    ((hasSum_poisson_weights (Λ * t)).summable.mul_right C)

/-- Poisson uniformization bound with `maxTvDist`: for `IsProbDist μ`,
`tvDistVec (μ ᵥ* exp (t • Q)) π ≤ ∑' n, w_n * (uniformizedChain Q Λ).maxTvDist π n`. -/
theorem tvDistVec_vecMul_exp_le_poisson_sum {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) {t : ℝ} (ht : 0 ≤ t)
    {μ : S → ℝ} (hμ : IsProbDist μ) (π : S → ℝ) :
    tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π ≤
      ∑' n : ℕ, Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (uniformizedChain Q Λ).maxTvDist π n := by
  refine (tvDistVec_vecMul_exp_le_tsum_poisson hQ hΛ hbound ht μ π).trans ?_
  have hs_max := summable_poisson_maxTvDist hQ hΛ hbound ht π
  have hs_vec : Summable fun n : ℕ ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
      tvDistVec (μ ᵥ* uniformizedChain Q Λ ^ n) π :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (poisson_weight_nonneg (mul_nonneg hΛ.le ht) n) (tvDistVec_nonneg _ _))
      (fun n ↦ mul_le_mul_of_nonneg_left (tvDistVec_vecMul_pow_le_maxTvDist _ π n hμ)
        (poisson_weight_nonneg (mul_nonneg hΛ.le ht) n)) hs_max
  exact hs_vec.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
    (tvDistVec_vecMul_pow_le_maxTvDist _ π n hμ)
    (poisson_weight_nonneg (mul_nonneg hΛ.le ht) n)) hs_max

/-- Worst-case Poisson uniformization TV bound for `Q.ctmcMaxTvDist π t`. -/
theorem ctmcMaxTvDist_le_poisson_sum {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) {t : ℝ} (ht : 0 ≤ t)
    (π : S → ℝ) : Q.ctmcMaxTvDist π t ≤
      ∑' n : ℕ, Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (uniformizedChain Q Λ).maxTvDist π n :=
  ctmcMaxTvDist_le_of_forall
    (tsum_nonneg fun n ↦ mul_nonneg (poisson_weight_nonneg (mul_nonneg hΛ.le ht) n)
      (maxTvDist_nonneg _ _ _))
    fun _ hν ↦ tvDistVec_vecMul_exp_le_poisson_sum hQ hΛ hbound ht hν π

/-- Finite tail-split bound at horizon `N`: if `π` is a stationary probability distribution for
`Q`, then `Q.ctmcMaxTvDist π t ≤ P_Λ.maxTvDist π N + ∑_{n < N} e^{-(Λ t)} (Λ t)^n / n!`. -/
theorem ctmcMaxTvDist_le_poisson_split {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) (hπ_prob : IsProbDist π) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    Q.ctmcMaxTvDist π t ≤ (uniformizedChain Q Λ).maxTvDist π N +
      ∑ n ∈ Finset.range N, Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) := by
  set P := uniformizedChain Q Λ
  set w : ℕ → ℝ := fun n ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))
  have hw_nn (n : ℕ) : 0 ≤ w n := poisson_weight_nonneg (mul_nonneg hΛ.le ht) n
  have hw_sum : HasSum w 1 := hasSum_poisson_weights (Λ * t)
  have hanti : Antitone (P.maxTvDist π) := maxTvDist_antitone
    (isStochasticMatrix_uniformizedChain hQ hΛ hbound)
    ((isStationaryMeasure_uniformizedChain_iff Q hΛ.ne' π).mpr hπ)
  have hs := summable_poisson_maxTvDist hQ hΛ hbound ht π
  have hsplit := (hs.sum_add_tsum_nat_add N).symm
  have hhead : ∑ n ∈ Finset.range N, w n * P.maxTvDist π n ≤ ∑ n ∈ Finset.range N, w n :=
    sum_le_sum fun n _ ↦ by
      have hle1 : P.maxTvDist π n ≤ 1 := maxTvDist_le_of_forall zero_le_one fun ν hν ↦
        tvDistVec_le_one ((isStochasticMatrix_uniformizedChain_pow hQ hΛ hbound n).vecMul_isProbDist
          hν) hπ_prob
      simpa [mul_one] using mul_le_mul_of_nonneg_left hle1 (hw_nn n)
  have hs_tail : Summable (fun k : ℕ ↦ w (k + N) * P.maxTvDist π N) :=
    ((summable_nat_add_iff N).mpr hw_sum.summable).mul_right _
  have htail_le : ∑' k : ℕ, w (k + N) * P.maxTvDist π (k + N) ≤ P.maxTvDist π N := by
    calc ∑' k : ℕ, w (k + N) * P.maxTvDist π (k + N)
        ≤ ∑' k : ℕ, w (k + N) * P.maxTvDist π N :=
          ((summable_nat_add_iff N).mpr hs).tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_left (hanti (Nat.le_add_left N k)) (hw_nn _)) hs_tail
      _ = (∑' k : ℕ, w (k + N)) * P.maxTvDist π N := tsum_mul_right
      _ ≤ 1 * P.maxTvDist π N := mul_le_mul_of_nonneg_right (by
          have hadd := hw_sum.summable.sum_add_tsum_nat_add N
          have hnn : 0 ≤ ∑ n ∈ Finset.range N, w n := sum_nonneg fun n _ ↦ hw_nn n
          linarith [hw_sum.tsum_eq]) (maxTvDist_nonneg P π N)
      _ = P.maxTvDist π N := one_mul _
  exact (ctmcMaxTvDist_le_poisson_sum hQ hΛ hbound ht π).trans
    (by linarith [hsplit, hhead, htail_le])

/-- Continuous-time convergence to equilibrium: if a uniformized chain `uniformizedChain Q Λ` is
primitive, then `Q.ctmcMaxTvDist π t → 0` as `t → ∞`. -/
theorem tendsto_ctmcMaxTvDist_of_isPrimitive {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ)
    (hPrim : (uniformizedChain Q Λ).IsPrimitive) {π : S → ℝ} (hπ : π ᵥ* Q = 0)
    (hπ_prob : IsProbDist π) : Tendsto (Q.ctmcMaxTvDist π) atTop (𝓝 0) := by
  set P := uniformizedChain Q Λ
  have hdisc := hPrim.tendsto_maxTvDist (isStochasticMatrix_uniformizedChain hQ hΛ hbound)
    ((isStationaryMeasure_uniformizedChain_iff Q hΛ.ne' π).mpr hπ) hπ_prob
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdisc) (ε / 2) (half_pos hε)
  have hPN : P.maxTvDist π N < ε / 2 := by
    simpa [P, Real.dist_eq, abs_of_nonneg (maxTvDist_nonneg P π N)] using hN N le_rfl
  have hterm (n : ℕ) : Tendsto (fun t : ℝ ↦
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (Tendsto.const_mul_atTop hΛ tendsto_id)
    have hdiv := hpow.div_const (n.factorial : ℝ)
    rw [zero_div] at hdiv
    exact hdiv.congr fun t ↦ by dsimp only [Function.comp_apply, id_eq]; ring
  have hfin : Tendsto (fun t : ℝ ↦ ∑ n ∈ Finset.range N,
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range N) fun n _ ↦ hterm n
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hfin) (ε / 2) (half_pos hε)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have htail : ∑ n ∈ Finset.range N, Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) <
      ε / 2 := by
    have hnn : 0 ≤ ∑ n ∈ Finset.range N, Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) :=
      sum_nonneg fun n _ ↦ poisson_weight_nonneg (mul_nonneg hΛ.le ht0) n
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hT t ((le_max_left T 0).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ctmcMaxTvDist_nonneg Q π t)]
  exact (ctmcMaxTvDist_le_poisson_split hQ hΛ hbound hπ hπ_prob ht0 N).trans_lt (by linarith)

/-- Existence of a finite uniform mixing time for a primitive uniformized CTMC (`0 < ε`). -/
theorem exists_tvDistVec_vecMul_exp_le_of_isPrimitive {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ)
    (hPrim : (uniformizedChain Q Λ).IsPrimitive) {π : S → ℝ} (hπ : π ᵥ* Q = 0)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ ν : S → ℝ, IsProbDist ν →
      tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ ε := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp
    (tendsto_ctmcMaxTvDist_of_isPrimitive hQ hΛ hbound hPrim hπ hπ_prob)) ε hε
  refine ⟨max T 0, le_max_right T 0, fun ν hν ↦ ?_⟩
  have hd : Q.ctmcMaxTvDist π (max T 0) ≤ ε := by
    simpa [Real.dist_eq, abs_of_nonneg (ctmcMaxTvDist_nonneg Q π (max T 0))] using
      (hT (max T 0) (le_max_left T 0)).le
  exact (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π (max T 0) hν).trans hd

/-- Unconditional attainment of `ctmcMaxTvDist` at `ctmcMixingTime` for a primitive uniformized
CTMC (`0 < ε`). -/
theorem ctmcMaxTvDist_ctmcMixingTime_le_of_isPrimitive {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ)
    (hPrim : (uniformizedChain Q Λ).IsPrimitive) {π : S → ℝ} (hπ : π ᵥ* Q = 0)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    Q.ctmcMaxTvDist π (Q.ctmcMixingTime π ε) ≤ ε := by
  obtain ⟨t, ht, hforall⟩ :=
    exists_tvDistVec_vecMul_exp_le_of_isPrimitive hQ hΛ hbound hPrim hπ hπ_prob hε
  exact ctmcMaxTvDist_ctmcMixingTime_le ⟨t, ht, ctmcMaxTvDist_le_of_forall hε.le hforall⟩

/-- Unconditional attainment of `tvDistVec` at `ctmcMixingTime` for a primitive uniformized CTMC
(`0 < ε`). -/
theorem tvDistVec_vecMul_exp_ctmcMixingTime_le_of_isPrimitive {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ)
    (hPrim : (uniformizedChain Q Λ).IsPrimitive) {π : S → ℝ} (hπ : π ᵥ* Q = 0)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) {ν : S → ℝ} (hν : IsProbDist ν) :
    tvDistVec (ν ᵥ* NormedSpace.exp (Q.ctmcMixingTime π ε • Q)) π ≤ ε :=
  (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π _ hν).trans
    (ctmcMaxTvDist_ctmcMixingTime_le_of_isPrimitive hQ hΛ hbound hPrim hπ hπ_prob hε)

end UniformizationMixing

/-! ### 5. Exact non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Uniformizing `flipGeneratorFinTwo` at `Λ = 2` yields the constant `1 / 2` stochastic matrix. -/
theorem uniformizedChain_flipGeneratorFinTwo_two (i j : Fin 2) :
    uniformizedChain flipGeneratorFinTwo 2 i j = 1 / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [uniformizedChain_apply, flipGeneratorFinTwo_apply]

/-- `uniformizedChain flipGeneratorFinTwo 2` is primitive (all entries are positive in `1` step). -/
theorem isPrimitive_uniformizedChain_flipGeneratorFinTwo_two :
    (uniformizedChain flipGeneratorFinTwo 2).IsPrimitive := by
  refine ⟨fun i j ↦ ?_, 1, Nat.one_pos, fun i j ↦ ?_⟩ <;>
    simp [uniformizedChain_flipGeneratorFinTwo_two]

/-- The uniform distribution `(1 / 2, 1 / 2)` is stationary for `flipGeneratorFinTwo`. -/
theorem vecMul_flipGeneratorFinTwo_uniform :
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ᵥ* flipGeneratorFinTwo = 0 := by
  ext j; fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_two, flipGeneratorFinTwo_apply]

private lemma uniformizedChain_flipGeneratorFinTwo_two_pow_succ (n : ℕ) :
    ∀ i j : Fin 2, (uniformizedChain flipGeneratorFinTwo 2 ^ (n + 1)) i j = 1 / 2 := by
  induction n with
  | zero => intro i j; simp [pow_one, uniformizedChain_flipGeneratorFinTwo_two]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih i 0, ih i 1,
      uniformizedChain_flipGeneratorFinTwo_two, uniformizedChain_flipGeneratorFinTwo_two]
    norm_num

/-- Explicit closed form for `NormedSpace.exp (t • flipGeneratorFinTwo)` on `Fin 2`:
diagonal entries `(1 + e^{-2t}) / 2`, off-diagonal entries `(1 - e^{-2t}) / 2`. -/
theorem exp_smul_flipGeneratorFinTwo_apply (t : ℝ) (i j : Fin 2) :
    NormedSpace.exp (t • flipGeneratorFinTwo) i j =
      if i = j then (1 + Real.exp (-2 * t)) / 2 else (1 - Real.exp (-2 * t)) / 2 := by
  set w : ℕ → ℝ := fun n ↦ Real.exp (-(2 * t)) * ((2 * t) ^ n / (n.factorial : ℝ))
  have hsum := hasSum_exp_smul_uniformizedChain_apply flipGeneratorFinTwo
    (by norm_num : (2 : ℝ) ≠ 0) t i j
  have hhalf : HasSum (fun n : ℕ ↦ w n * (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    simpa [one_mul] using (hasSum_poisson_weights (2 * t)).mul_right (1 / 2 : ℝ)
  have hdiff : HasSum (fun n : ℕ ↦
      if n = 0 then w 0 * ((if i = j then (1 : ℝ) else 0) - 1 / 2) else 0)
      (w 0 * ((if i = j then (1 : ℝ) else 0) - 1 / 2)) := hasSum_ite_eq 0 _
  have heq_fn : (fun n : ℕ ↦ w n * (uniformizedChain flipGeneratorFinTwo 2 ^ n) i j) =
      fun n : ℕ ↦ w n * (1 / 2 : ℝ) +
        if n = 0 then w 0 * ((if i = j then (1 : ℝ) else 0) - 1 / 2) else 0 := by
    funext n; cases n with
    | zero => simp only [pow_zero, ↓reduceIte, Matrix.one_apply]; ring
    | succ k => simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero,
        uniformizedChain_flipGeneratorFinTwo_two_pow_succ]
  have hex : NormedSpace.exp (t • flipGeneratorFinTwo) i j =
      1 / 2 + w 0 * ((if i = j then (1 : ℝ) else 0) - 1 / 2) :=
    hsum.unique (heq_fn ▸ hhalf.add hdiff)
  have hw0 : w 0 = Real.exp (-2 * t) := by dsimp only [w]; simp [neg_mul]
  rw [hex, hw0]; split_ifs <;> ring

/-- Exact worst-case TV distance for `flipGeneratorFinTwo`:
`ctmcMaxTvDist flipGeneratorFinTwo (1/2, 1/2) t = (1 / 2) * exp (-2 * t)` for all `t : ℝ`. -/
theorem ctmcMaxTvDist_flipGeneratorFinTwo (t : ℝ) :
    flipGeneratorFinTwo.ctmcMaxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t =
      (1 / 2 : ℝ) * Real.exp (-2 * t) := by
  rw [ctmcMaxTvDist_eq_sup']
  have hrow (x : Fin 2) : tvDistVec (NormedSpace.exp (t • flipGeneratorFinTwo) x)
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.exp (-2 * t) := by
    rw [tvDistVec_apply, Fin.sum_univ_two]
    have hexp : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hpos : |(1 + Real.exp (-2 * t)) / 2 - 1 / 2| = Real.exp (-2 * t) / 2 := by
      rw [show (1 + Real.exp (-2 * t)) / 2 - 1 / 2 = Real.exp (-2 * t) / 2 by ring,
        abs_of_pos (half_pos hexp)]
    have hneg : |(1 - Real.exp (-2 * t)) / 2 - 1 / 2| = Real.exp (-2 * t) / 2 := by
      rw [show (1 - Real.exp (-2 * t)) / 2 - 1 / 2 = -(Real.exp (-2 * t) / 2) by ring,
        abs_neg, abs_of_pos (half_pos hexp)]
    have hterm (y : Fin 2) :
        |NormedSpace.exp (t • flipGeneratorFinTwo) x y - 1 / 2| = Real.exp (-2 * t) / 2 := by
      rw [exp_smul_flipGeneratorFinTwo_apply]; split_ifs
      · exact hpos
      · exact hneg
    rw [hterm 0, hterm 1]; ring
  refine le_antisymm (sup'_le _ _ fun x _ ↦ (hrow x).le) ?_
  exact (hrow 0).symm.trans_le (le_sup' (f := fun x : Fin 2 ↦
    tvDistVec (NormedSpace.exp (t • flipGeneratorFinTwo) x) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))
    (mem_univ (0 : Fin 2)))

/-- Exact mixing time of `flipGeneratorFinTwo` for `0 < ε ≤ 1 / 2`:
`ctmcMixingTime flipGeneratorFinTwo (1/2, 1/2) ε = -(1 / 2) * Real.log (2 * ε)`. -/
theorem ctmcMixingTime_flipGeneratorFinTwo_of_le_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    flipGeneratorFinTwo.ctmcMixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ε =
      -(1 / 2 : ℝ) * Real.log (2 * ε) := by
  set t₀ : ℝ := -(1 / 2 : ℝ) * Real.log (2 * ε)
  have hlog : Real.log (2 * ε) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have ht₀ : 0 ≤ t₀ := by dsimp only [t₀]; nlinarith
  have hset : {t : ℝ | 0 ≤ t ∧ ∀ ν : Fin 2 → ℝ, IsProbDist ν →
      tvDistVec (ν ᵥ* NormedSpace.exp (t • flipGeneratorFinTwo))
        (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ≤ ε} = Set.Ici t₀ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici,
      ← ctmcMaxTvDist_le_iff flipGeneratorFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t ε,
      ctmcMaxTvDist_flipGeneratorFinTwo]
    constructor
    · rintro ⟨_, h⟩
      have h2 : -2 * t ≤ Real.log (2 * ε) :=
        (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
      dsimp only [t₀]; linarith
    · intro ht
      refine ⟨ht₀.trans ht, ?_⟩
      have h1 : Real.exp (-2 * t) ≤ 2 * ε := (Real.le_log_iff_exp_le (by linarith)).mp
        (by dsimp only [t₀] at ht; linarith)
      linarith
  rw [ctmcMixingTime_def, hset, csInf_Ici]

/-- Boundary regime (`ε ≥ 1 / 2`): `flipGeneratorFinTwo` already satisfies the threshold at `t = 0`,
so its mixing time equals `0`. -/
theorem ctmcMixingTime_flipGeneratorFinTwo_of_half_le {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    flipGeneratorFinTwo.ctmcMixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ε = 0 :=
  le_antisymm (ctmcMixingTime_le_of_ctmcMaxTvDist_le le_rfl
    (by rw [ctmcMaxTvDist_flipGeneratorFinTwo]; norm_num; exact hε)) (ctmcMixingTime_nonneg _ _ _)

/-- Non-vacuity witness: for `0 < ε < 1 / 2`, the continuous-time mixing time of
`flipGeneratorFinTwo` is strictly positive. -/
theorem ctmcMixingTime_flipGeneratorFinTwo_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    0 < flipGeneratorFinTwo.ctmcMixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ε := by
  rw [ctmcMixingTime_flipGeneratorFinTwo_of_le_half hε0 hε1.le]
  have hlog : Real.log (2 * ε) < 0 := Real.log_neg (by linarith) (by linarith)
  linarith

/-- Sharpness witness for `ε > 0`: for every `t : ℝ`, `flipGeneratorFinTwo` never reaches zero
total-variation distance in finite time (`ctmcMaxTvDist > 0`). -/
theorem not_ctmcMaxTvDist_flipGeneratorFinTwo_le_zero (t : ℝ) :
    ¬ flipGeneratorFinTwo.ctmcMaxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t ≤ 0 := by
  rw [ctmcMaxTvDist_flipGeneratorFinTwo]
  exact not_le.mpr (mul_pos (by norm_num) (Real.exp_pos _))

end Witnesses

end Matrix
