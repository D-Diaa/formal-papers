module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.Entropy.DistributedTesting.IProjection

/-!
# Finite-Space Mixture Bayesian Predictive Synthesis

Paper-independent formalization of finite-space mixture Bayesian predictive synthesis
(mixture-BPS), weighted agent reweighting, finite mixtures of probability mass functions,
equivariance and invariance preservation under bijections, and strict propriety of the
logarithmic scoring rule via Kullback--Leibler divergence on `PMF α`, proved entirely under
standard Lean axioms.

## Main declarations

* Weighted agent reweighting:
  `ProbabilityTheory.reweightNorm`, `ProbabilityTheory.reweightNorm_def`,
  `ProbabilityTheory.reweightNorm_nonneg`, `ProbabilityTheory.reweightNorm_const`,
  `ProbabilityTheory.reweightNorm_pos_of_pos`, `ProbabilityTheory.reweightPMF`,
  `ProbabilityTheory.reweightPMF_apply`, `ProbabilityTheory.reweightPMF_toReal_apply`,
  `ProbabilityTheory.reweightPMF_apply_ne_zero_iff`.
* Finite mixtures of probability mass functions:
  `ProbabilityTheory.mixturePMF`, `ProbabilityTheory.mixturePMF_apply`,
  `ProbabilityTheory.mixturePMF_toReal_apply`.
* Mixture-BPS synthesis and two-stage factorization:
  `ProbabilityTheory.mixtureBPSNorm`, `ProbabilityTheory.mixtureBPSNorm_def`,
  `ProbabilityTheory.mixtureBPSNorm_nonneg`, `ProbabilityTheory.mixtureBPSNorm_eq_sum_sum`,
  `ProbabilityTheory.mixtureBPSNorm_pos_of_sum_eq_one`,
  `ProbabilityTheory.updatedSynthesisWeights`, `ProbabilityTheory.updatedSynthesisWeights_def`,
  `ProbabilityTheory.updatedSynthesisWeights_apply`,
  `ProbabilityTheory.updatedSynthesisWeights_nonneg`,
  `ProbabilityTheory.sum_updatedSynthesisWeights_eq_one`,
  `ProbabilityTheory.mixtureBPSPMF`, `ProbabilityTheory.mixtureBPSPMF_apply`,
  `ProbabilityTheory.mixtureBPSPMF_toReal_apply`,
  `ProbabilityTheory.mixtureBPSPMF_eq_mixturePMF_reweightPMF`.
* Symmetry preservation under state-space and agent-index bijections:
  `ProbabilityTheory.reweightPMF_apply_equiv`, `ProbabilityTheory.mixturePMF_apply_equiv`,
  `ProbabilityTheory.mixtureBPSPMF_apply_equiv`,
  `ProbabilityTheory.mixtureBPSNorm_comp_equiv`,
  `ProbabilityTheory.mixtureBPSPMF_comp_equiv`.
* Logarithmic scoring rule and strict propriety:
  `ProbabilityTheory.expectedNegLogScore`, `ProbabilityTheory.expectedNegLogScore_def`,
  `ProbabilityTheory.expectedNegLogScore_sub_self_eq_toReal_klDiv`,
  `ProbabilityTheory.expectedNegLogScore_le_of_support_subset`,
  `ProbabilityTheory.expectedNegLogScore_eq_iff_eq`,
  `ProbabilityTheory.expectedNegLogScore_lt_of_ne`,
  `ProbabilityTheory.exists_mixtureBPSPMF_strict_logScore_witness`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### Private auxiliary lemmas for finite probability mass functions -/

private lemma pmf_toReal_pos {α : Type*} {p : PMF α} {a : α} (ha : p a ≠ 0) :
    0 < (p a).toReal := by
  refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm fun h0 ↦ ?_)
  rcases (ENNReal.toReal_eq_zero_iff (p a)).mp h0 with h | h
  · exact ha h
  · exact p.apply_ne_top a h

private lemma pmf_toReal_pos_iff {α : Type*} {p : PMF α} {a : α} :
    0 < (p a).toReal ↔ p a ≠ 0 := by
  constructor
  · intro h h0
    rw [h0, ENNReal.toReal_zero] at h
    exact lt_irrefl 0 h
  · exact pmf_toReal_pos

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have hsum : ∑ a : α, p a = 1 := (tsum_fintype (fun a : α ↦ p a)).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), hsum, ENNReal.toReal_one]

/-! ### Weighted agent reweighting -/

section Reweight

/-- Normalization constant `∑ a, w a * (p a).toReal` for reweighting a finite-space
probability mass function `p` by a real-valued weight function `w`. -/
def reweightNorm {α : Type*} [Fintype α] (p : PMF α) (w : α → ℝ) : ℝ :=
  ∑ a : α, w a * (p a).toReal

/-- Unfolding identity for `reweightNorm`. -/
theorem reweightNorm_def {α : Type*} [Fintype α] (p : PMF α) (w : α → ℝ) :
    reweightNorm p w = ∑ a : α, w a * (p a).toReal := by
  rfl

/-- Nonnegativity of `reweightNorm` for nonnegative weights. -/
theorem reweightNorm_nonneg {α : Type*} [Fintype α] (p : PMF α) {w : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) : 0 ≤ reweightNorm p w := by
  rw [reweightNorm_def]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) ENNReal.toReal_nonneg

/-- Reweighting by a constant function scales the normalization constant to that constant. -/
@[simp]
theorem reweightNorm_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    reweightNorm p (fun _ ↦ c) = c := by
  rw [reweightNorm_def, ← Finset.mul_sum, pmf_sum_toReal_eq_one, mul_one]

/-- Strictly positive weights yield a strictly positive reweighting normalization constant. -/
theorem reweightNorm_pos_of_pos {α : Type*} [Fintype α] (p : PMF α) {w : α → ℝ}
    (hw : ∀ a, 0 < w a) : 0 < reweightNorm p w := by
  rw [reweightNorm_def]
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  refine Finset.sum_pos' (fun a _ ↦ mul_nonneg (le_of_lt (hw a)) ENNReal.toReal_nonneg) ?_
  refine ⟨a₀, Finset.mem_univ a₀, mul_pos (hw a₀) (pmf_toReal_pos ?_)⟩
  exact (p.mem_support_iff a₀).mp ha₀

/-- Reweighted probability mass function obtained by multiplying a finite-space `PMF α` by a
nonnegative weight function `w` and normalizing by `reweightNorm p w`. -/
def reweightPMF {α : Type*} [Fintype α] (p : PMF α) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hZ : 0 < reweightNorm p w) : PMF α :=
  ⟨fun a ↦ ENNReal.ofReal (w a * (p a).toReal / reweightNorm p w), by
    have hnn : ∀ a ∈ (Finset.univ : Finset α),
        0 ≤ w a * (p a).toReal / reweightNorm p w :=
      fun a _ ↦ div_nonneg (mul_nonneg (hw a) ENNReal.toReal_nonneg) (le_of_lt hZ)
    have hsum : ∑ a : α, ENNReal.ofReal (w a * (p a).toReal / reweightNorm p w) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div, ← reweightNorm_def,
        div_self (ne_of_gt hZ), ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Pointwise evaluation of `reweightPMF`. -/
@[simp]
theorem reweightPMF_apply {α : Type*} [Fintype α] (p : PMF α) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hZ : 0 < reweightNorm p w) (a : α) :
    reweightPMF p w hw hZ a = ENNReal.ofReal (w a * (p a).toReal / reweightNorm p w) := by
  rfl

/-- Real-valued pointwise probability mass of `reweightPMF`. -/
theorem reweightPMF_toReal_apply {α : Type*} [Fintype α] (p : PMF α) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hZ : 0 < reweightNorm p w) (a : α) :
    (reweightPMF p w hw hZ a).toReal = w a * (p a).toReal / reweightNorm p w := by
  rw [reweightPMF_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (hw a) ENNReal.toReal_nonneg) (le_of_lt hZ)

/-- Support characterization of `reweightPMF`: an outcome carries positive mass if and only if
both its weight and base probability mass are strictly positive. -/
theorem reweightPMF_apply_ne_zero_iff {α : Type*} [Fintype α] (p : PMF α) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hZ : 0 < reweightNorm p w) (a : α) :
    reweightPMF p w hw hZ a ≠ 0 ↔ 0 < w a ∧ p a ≠ 0 := by
  rw [reweightPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right hZ]
  constructor
  · intro h
    have hwa : 0 < w a := by
      rcases lt_or_eq_of_le (hw a) with hlt | heq
      · exact hlt
      · rw [← heq, zero_mul] at h
        exact absurd h (lt_irrefl 0)
    have hpa : 0 < (p a).toReal := by
      rcases lt_or_eq_of_le (ENNReal.toReal_nonneg (a := p a)) with hlt | heq
      · exact hlt
      · rw [← heq, mul_zero] at h
        exact absurd h (lt_irrefl 0)
    exact ⟨hwa, pmf_toReal_pos_iff.mp hpa⟩
  · rintro ⟨hwa, hpa⟩
    exact mul_pos hwa (pmf_toReal_pos hpa)

end Reweight

/-! ### Finite mixtures of probability mass functions -/

section Mixture

/-- Finite convex mixture `∑ j, π j * p j` of a family of probability mass functions on an
arbitrary state space `α`. -/
def mixturePMF {α ι : Type*} [Fintype ι] (π : ι → ℝ) (p : ι → PMF α)
    (hπ : ∀ j, 0 ≤ π j) (hsum : ∑ j : ι, π j = 1) : PMF α :=
  ⟨fun a ↦ ∑ j : ι, ENNReal.ofReal (π j) * p j a, by
    have htsum : ∑' a : α, ∑ j : ι, ENNReal.ofReal (π j) * p j a = 1 := by
      rw [Summable.tsum_finsetSum (fun j _ ↦ CompleteLattice.summable)]
      simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hπ j), hsum, ENNReal.ofReal_one]
    rw [← htsum]
    exact CompleteLattice.summable.hasSum⟩

/-- Pointwise evaluation of `mixturePMF`. -/
@[simp]
theorem mixturePMF_apply {α ι : Type*} [Fintype ι] (π : ι → ℝ) (p : ι → PMF α)
    (hπ : ∀ j, 0 ≤ π j) (hsum : ∑ j : ι, π j = 1) (a : α) :
    mixturePMF π p hπ hsum a = ∑ j : ι, ENNReal.ofReal (π j) * p j a := by
  rfl

/-- Real-valued pointwise probability mass of `mixturePMF`. -/
theorem mixturePMF_toReal_apply {α ι : Type*} [Fintype ι] (π : ι → ℝ) (p : ι → PMF α)
    (hπ : ∀ j, 0 ≤ π j) (hsum : ∑ j : ι, π j = 1) (a : α) :
    (mixturePMF π p hπ hsum a).toReal = ∑ j : ι, π j * (p j a).toReal := by
  rw [mixturePMF_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ j)]
  · intro j _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((p j).apply_ne_top a)

end Mixture

/-! ### Finite-space mixture Bayesian predictive synthesis -/

section MixtureBPS

/-- Overall normalization constant `∑ j, π j * reweightNorm (p j) (w j)` for mixture Bayesian
predictive synthesis across a finite family of agents. -/
def mixtureBPSNorm {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ) : ℝ :=
  ∑ j : ι, π j * reweightNorm (p j) (w j)

/-- Unfolding identity for `mixtureBPSNorm`. -/
theorem mixtureBPSNorm_def {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ) :
    mixtureBPSNorm π p w = ∑ j : ι, π j * reweightNorm (p j) (w j) := by
  rfl

/-- Nonnegativity of `mixtureBPSNorm` for nonnegative synthesis and agent weights. -/
theorem mixtureBPSNorm_nonneg {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hw : ∀ j a, 0 ≤ w j a) :
    0 ≤ mixtureBPSNorm π p w := by
  rw [mixtureBPSNorm_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hπ j) (reweightNorm_nonneg (p j) (hw j))

/-- Double-sum representation of `mixtureBPSNorm` exchanging agent and state summation. -/
theorem mixtureBPSNorm_eq_sum_sum {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ) :
    mixtureBPSNorm π p w = ∑ a : α, ∑ j : ι, π j * w j a * (p j a).toReal := by
  rw [mixtureBPSNorm_def]
  simp_rw [reweightNorm_def, Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_comm

/-- Positivity of `mixtureBPSNorm` when synthesis weights lie on the simplex and every agent has
strictly positive reweighting normalizer. -/
theorem mixtureBPSNorm_pos_of_sum_eq_one {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hsum : ∑ j : ι, π j = 1)
    (hZa : ∀ j, 0 < reweightNorm (p j) (w j)) :
    0 < mixtureBPSNorm π p w := by
  rw [mixtureBPSNorm_def]
  have hex : ∃ j : ι, 0 < π j := by
    by_contra h
    push Not at h
    have hzero : ∑ j : ι, π j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (h j) (hπ j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hπ j) (le_of_lt (hZa j))) ?_
  exact ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hZa j₀)⟩

/-- Posterior synthesis weights updated by each agent's marginal reweighting normalizer. -/
def updatedSynthesisWeights {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ) (j : ι) : ℝ :=
  π j * reweightNorm (p j) (w j) / mixtureBPSNorm π p w

/-- Function-level unfolding identity for `updatedSynthesisWeights`. -/
theorem updatedSynthesisWeights_def {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ) :
    updatedSynthesisWeights π p w =
      fun j ↦ π j * reweightNorm (p j) (w j) / mixtureBPSNorm π p w := by
  rfl

/-- Pointwise evaluation of `updatedSynthesisWeights`. -/
@[simp]
theorem updatedSynthesisWeights_apply {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ) (j : ι) :
    updatedSynthesisWeights π p w j =
      π j * reweightNorm (p j) (w j) / mixtureBPSNorm π p w := by
  rfl

/-- Nonnegativity of `updatedSynthesisWeights`. -/
theorem updatedSynthesisWeights_nonneg {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hw : ∀ j a, 0 ≤ w j a) (j : ι) :
    0 ≤ updatedSynthesisWeights π p w j := by
  rw [updatedSynthesisWeights_apply]
  exact div_nonneg (mul_nonneg (hπ j) (reweightNorm_nonneg (p j) (hw j)))
    (mixtureBPSNorm_nonneg π p w hπ hw)

/-- The updated synthesis weights sum to `1` whenever `mixtureBPSNorm π p w` is positive. -/
theorem sum_updatedSynthesisWeights_eq_one {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ) (hZ : 0 < mixtureBPSNorm π p w) :
    ∑ j : ι, updatedSynthesisWeights π p w j = 1 := by
  simp_rw [updatedSynthesisWeights_apply]
  rw [← Finset.sum_div, ← mixtureBPSNorm_def, div_self (ne_of_gt hZ)]

/-- Synthesized probability mass function produced by finite-space mixture Bayesian predictive
synthesis. -/
def mixtureBPSPMF {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hw : ∀ j a, 0 ≤ w j a) (hZ : 0 < mixtureBPSNorm π p w) : PMF α :=
  ⟨fun a ↦ ENNReal.ofReal ((∑ j : ι, π j * w j a * (p j a).toReal) / mixtureBPSNorm π p w), by
    have hnn : ∀ a ∈ (Finset.univ : Finset α),
        0 ≤ (∑ j : ι, π j * w j a * (p j a).toReal) / mixtureBPSNorm π p w := fun a _ ↦
      div_nonneg
        (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (hπ j) (hw j a)) ENNReal.toReal_nonneg)
        (le_of_lt hZ)
    have hsum :
        ∑ a : α, ENNReal.ofReal ((∑ j : ι, π j * w j a * (p j a).toReal) /
          mixtureBPSNorm π p w) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div, ← mixtureBPSNorm_eq_sum_sum,
        div_self (ne_of_gt hZ), ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Pointwise evaluation of `mixtureBPSPMF`. -/
@[simp]
theorem mixtureBPSPMF_apply {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hw : ∀ j a, 0 ≤ w j a) (hZ : 0 < mixtureBPSNorm π p w) (a : α) :
    mixtureBPSPMF π p w hπ hw hZ a =
      ENNReal.ofReal ((∑ j : ι, π j * w j a * (p j a).toReal) / mixtureBPSNorm π p w) := by
  rfl

/-- Real-valued pointwise probability mass of `mixtureBPSPMF`. -/
theorem mixtureBPSPMF_toReal_apply {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hw : ∀ j a, 0 ≤ w j a) (hZ : 0 < mixtureBPSNorm π p w) (a : α) :
    (mixtureBPSPMF π p w hπ hw hZ a).toReal =
      (∑ j : ι, π j * w j a * (p j a).toReal) / mixtureBPSNorm π p w := by
  rw [mixtureBPSPMF_apply, ENNReal.toReal_ofReal]
  exact div_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hπ j) (hw j a)) ENNReal.toReal_nonneg)
    (le_of_lt hZ)

/-- Two-stage mixture factorization of mixture-BPS: normalizing the weighted mixture of agents
agrees identically with taking the convex mixture of individually reweighted agents under the
updated synthesis weights. -/
theorem mixtureBPSPMF_eq_mixturePMF_reweightPMF {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hw : ∀ j a, 0 ≤ w j a)
    (hZ : 0 < mixtureBPSNorm π p w) (hZa : ∀ j, 0 < reweightNorm (p j) (w j)) :
    mixtureBPSPMF π p w hπ hw hZ =
      mixturePMF (updatedSynthesisWeights π p w)
        (fun j ↦ reweightPMF (p j) (w j) (hw j) (hZa j))
        (updatedSynthesisWeights_nonneg π p w hπ hw)
        (sum_updatedSynthesisWeights_eq_one π p w hZ) := by
  ext a
  rw [mixtureBPSPMF_apply, mixturePMF_apply]
  have hterm : ∀ j : ι,
      ENNReal.ofReal (updatedSynthesisWeights π p w j) *
          reweightPMF (p j) (w j) (hw j) (hZa j) a =
        ENNReal.ofReal (π j * w j a * (p j a).toReal / mixtureBPSNorm π p w) := by
    intro j
    rw [reweightPMF_apply, ← ENNReal.ofReal_mul (updatedSynthesisWeights_nonneg π p w hπ hw j)]
    congr 1
    rw [updatedSynthesisWeights_apply]
    have hZj : reweightNorm (p j) (w j) ≠ 0 := ne_of_gt (hZa j)
    field_simp [hZj]
  simp_rw [hterm]
  have hnn : ∀ j ∈ (Finset.univ : Finset ι),
      0 ≤ π j * w j a * (p j a).toReal / mixtureBPSNorm π p w := fun j _ ↦
    div_nonneg (mul_nonneg (mul_nonneg (hπ j) (hw j a)) ENNReal.toReal_nonneg) (le_of_lt hZ)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, Finset.sum_div]

end MixtureBPS

/-! ### Symmetry and invariance preservation under bijections -/

section Equivariance

/-- Reweighting preserves state-space invariance under any bijection `σ : α ≃ α` leaving both
the base distribution and the weight function invariant. -/
theorem reweightPMF_apply_equiv {α : Type*} [Fintype α]
    (p : PMF α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hZ : 0 < reweightNorm p w)
    (σ : α ≃ α) (hp : ∀ a, p (σ a) = p a) (hwσ : ∀ a, w (σ a) = w a) (a : α) :
    reweightPMF p w hw hZ (σ a) = reweightPMF p w hw hZ a := by
  simp [reweightPMF_apply, hp a, hwσ a]

/-- Finite mixtures preserve state-space invariance under any bijection `σ : α ≃ α` leaving
every component distribution invariant. -/
theorem mixturePMF_apply_equiv {α ι : Type*} [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (hπ : ∀ j, 0 ≤ π j) (hsum : ∑ j : ι, π j = 1)
    (σ : α ≃ α) (hp : ∀ j a, p j (σ a) = p j a) (a : α) :
    mixturePMF π p hπ hsum (σ a) = mixturePMF π p hπ hsum a := by
  simp [mixturePMF_apply, hp]

/-- Mixture Bayesian predictive synthesis preserves state-space invariance under any bijection
`σ : α ≃ α` leaving every agent distribution and weight function invariant. -/
theorem mixtureBPSPMF_apply_equiv {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hw : ∀ j a, 0 ≤ w j a) (hZ : 0 < mixtureBPSNorm π p w)
    (σ : α ≃ α) (hp : ∀ j a, p j (σ a) = p j a) (hwσ : ∀ j a, w j (σ a) = w j a) (a : α) :
    mixtureBPSPMF π p w hπ hw hZ (σ a) = mixtureBPSPMF π p w hπ hw hZ a := by
  simp [mixtureBPSPMF_apply, hp, hwσ]

/-- The mixture-BPS normalization constant is invariant under relabeling the finite agent
index set by a bijection `τ : ι ≃ ι`. -/
theorem mixtureBPSNorm_comp_equiv {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ) (τ : ι ≃ ι) :
    mixtureBPSNorm (π ∘ τ) (p ∘ τ) (w ∘ τ) = mixtureBPSNorm π p w := by
  simp only [mixtureBPSNorm_def, Function.comp_apply]
  exact Equiv.sum_comp τ (fun j ↦ π j * reweightNorm (p j) (w j))

/-- The synthesized mixture-BPS distribution is invariant under relabeling the finite agent
index set by a bijection `τ : ι ≃ ι`. -/
theorem mixtureBPSPMF_comp_equiv {α ι : Type*} [Fintype α] [Fintype ι]
    (π : ι → ℝ) (p : ι → PMF α) (w : ι → α → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hw : ∀ j a, 0 ≤ w j a) (hZ : 0 < mixtureBPSNorm π p w)
    (τ : ι ≃ ι) :
    mixtureBPSPMF (π ∘ τ) (p ∘ τ) (w ∘ τ) (fun j ↦ hπ (τ j)) (fun j a ↦ hw (τ j) a)
        (by rwa [mixtureBPSNorm_comp_equiv]) =
      mixtureBPSPMF π p w hπ hw hZ := by
  ext a
  simp only [mixtureBPSPMF_apply, Function.comp_apply, mixtureBPSNorm_comp_equiv]
  congr 2
  exact Equiv.sum_comp τ (fun j ↦ π j * w j a * (p j a).toReal)

end Equivariance

/-! ### Logarithmic scoring rule and strict propriety -/

section LogScore

/-- Expected negative logarithmic score `∑ a, (g a).toReal * (-Real.log (f a).toReal)` of a
predictive distribution `f` evaluated under a reference distribution `g`. -/
def expectedNegLogScore {α : Type*} [Fintype α] (g f : PMF α) : ℝ :=
  ∑ a : α, (g a).toReal * (-Real.log (f a).toReal)

/-- Unfolding identity for `expectedNegLogScore`. -/
theorem expectedNegLogScore_def {α : Type*} [Fintype α] (g f : PMF α) :
    expectedNegLogScore g f = ∑ a : α, (g a).toReal * (-Real.log (f a).toReal) := by
  rfl

/-- On a finite alphabet with measurable singletons, whenever `g.support ⊆ f.support`, the
excess expected negative logarithmic score equals the real-valued Kullback--Leibler divergence
`klDiv g.toMeasure f.toMeasure`. -/
theorem expectedNegLogScore_sub_self_eq_toReal_klDiv {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (g f : PMF α) (hsupp : ∀ a, g a ≠ 0 → f a ≠ 0) :
    expectedNegLogScore g f - expectedNegLogScore g g =
      (InformationTheory.klDiv g.toMeasure f.toMeasure).toReal := by
  rw [PaperLib.InformationTheory.toReal_klDiv_pmf hsupp, expectedNegLogScore_def,
    expectedNegLogScore_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hga : g a = 0
  · simp [hga]
  · have hfa : f a ≠ 0 := hsupp a hga
    have hgpos : (g a).toReal ≠ 0 := ne_of_gt (pmf_toReal_pos hga)
    have hfpos : (f a).toReal ≠ 0 := ne_of_gt (pmf_toReal_pos hfa)
    rw [Real.log_div hgpos hfpos]
    ring

/-- Propriety of the logarithmic scoring rule: no distribution covering the support of `g`
achieves a strictly smaller expected negative logarithmic score than `g` itself. -/
theorem expectedNegLogScore_le_of_support_subset {α : Type*} [Fintype α]
    (g f : PMF α) (hsupp : ∀ a, g a ≠ 0 → f a ≠ 0) :
    expectedNegLogScore g g ≤ expectedNegLogScore g f := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hkl := expectedNegLogScore_sub_self_eq_toReal_klDiv g f hsupp
  have hnn : 0 ≤ (InformationTheory.klDiv g.toMeasure f.toMeasure).toReal :=
    ENNReal.toReal_nonneg
  linarith

/-- Strict propriety of the logarithmic scoring rule: among distributions covering the support
of `g`, equality of expected negative logarithmic scores holds if and only if `f = g`. -/
theorem expectedNegLogScore_eq_iff_eq {α : Type*} [Fintype α]
    (g f : PMF α) (hsupp : ∀ a, g a ≠ 0 → f a ≠ 0) :
    expectedNegLogScore g f = expectedNegLogScore g g ↔ f = g := by
  constructor
  · intro heq
    let _ : MeasurableSpace α := ⊤
    have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
    have hkl : (InformationTheory.klDiv g.toMeasure f.toMeasure).toReal = 0 := by
      rw [← expectedNegLogScore_sub_self_eq_toReal_klDiv g f hsupp, heq, sub_self]
    have hne_top : InformationTheory.klDiv g.toMeasure f.toMeasure ≠ ⊤ := by
      rw [PaperLib.InformationTheory.klDiv_pmf_eq_ofReal_sum hsupp]
      exact ENNReal.ofReal_ne_top
    have hzero : InformationTheory.klDiv g.toMeasure f.toMeasure = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp hkl with h | h
      · exact h
      · exact absurd h hne_top
    have hmeas : g.toMeasure = f.toMeasure :=
      (InformationTheory.klDiv_eq_zero_iff (μ := g.toMeasure) (ν := f.toMeasure)).mp hzero
    exact (PMF.toMeasure_inj.mp hmeas).symm
  · rintro rfl
    rfl

/-- Strict logarithmic-score gap for any distinct distribution covering the support of `g`. -/
theorem expectedNegLogScore_lt_of_ne {α : Type*} [Fintype α]
    (g f : PMF α) (hsupp : ∀ a, g a ≠ 0 → f a ≠ 0) (hne : f ≠ g) :
    expectedNegLogScore g g < expectedNegLogScore g f :=
  lt_of_le_of_ne (expectedNegLogScore_le_of_support_subset g f hsupp)
    (fun h ↦ hne ((expectedNegLogScore_eq_iff_eq g f hsupp).mp h.symm))

end LogScore

/-! ### Non-degenerate concrete witness on `Bool` -/

section Witness

private def witnessBoolPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q), by
    have hsum : ∑ b : Bool, (if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

private lemma witnessBoolPMF_apply_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    witnessBoolPMF q hq0 hq1 true = ENNReal.ofReal q := rfl

private lemma witnessBoolPMF_apply_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    witnessBoolPMF q hq0 hq1 false = ENNReal.ofReal (1 - q) := rfl

/-- Non-degenerate concrete witness on `Bool` with two distinct agent distributions and
non-constant agent weights, exhibiting exact mixture-BPS masses, two-stage factorization, and
a strict logarithmic-score gap between the synthesized distribution and the unweighted
mixture. -/
theorem exists_mixtureBPSPMF_strict_logScore_witness :
    ∃ (π : Bool → ℝ) (p : Bool → PMF Bool) (w : Bool → Bool → ℝ)
      (hπ : ∀ j, 0 ≤ π j) (hsum : ∑ j : Bool, π j = 1)
      (hw : ∀ j a, 0 ≤ w j a) (hZ : 0 < mixtureBPSNorm π p w)
      (hZa : ∀ j, 0 < reweightNorm (p j) (w j)),
      p false ≠ p true ∧
      (∀ j, w j true ≠ w j false) ∧
      (mixtureBPSPMF π p w hπ hw hZ true).toReal = 7 / 17 ∧
      (mixtureBPSPMF π p w hπ hw hZ false).toReal = 10 / 17 ∧
      mixtureBPSPMF π p w hπ hw hZ =
        mixturePMF (updatedSynthesisWeights π p w)
          (fun j ↦ reweightPMF (p j) (w j) (hw j) (hZa j))
          (updatedSynthesisWeights_nonneg π p w hπ hw)
          (sum_updatedSynthesisWeights_eq_one π p w hZ) ∧
      expectedNegLogScore (mixtureBPSPMF π p w hπ hw hZ) (mixtureBPSPMF π p w hπ hw hZ) <
        expectedNegLogScore (mixtureBPSPMF π p w hπ hw hZ) (mixturePMF π p hπ hsum) := by
  let π : Bool → ℝ := fun _ ↦ 1 / 2
  let p0 : PMF Bool := witnessBoolPMF (3 / 4) (by norm_num) (by norm_num)
  let p1 : PMF Bool := witnessBoolPMF (1 / 4) (by norm_num) (by norm_num)
  let p : Bool → PMF Bool := fun j ↦ if j then p1 else p0
  let w : Bool → Bool → ℝ := fun j a ↦
    if j then (if a then 1 else 3) else (if a then 2 else 1)
  have hπ : ∀ j, 0 ≤ π j := fun _ ↦ by norm_num [π]
  have hsum : ∑ j : Bool, π j = 1 := by
    rw [Fintype.sum_bool]
    norm_num [π]
  have hw : ∀ j a, 0 ≤ w j a := by
    intro j a
    cases j <;> cases a <;> norm_num [w]
  have hp0t : (p0 true).toReal = 3 / 4 := by
    rw [witnessBoolPMF_apply_true, ENNReal.toReal_ofReal (by norm_num)]
  have hp0f : (p0 false).toReal = 1 / 4 := by
    rw [witnessBoolPMF_apply_false, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hp1t : (p1 true).toReal = 1 / 4 := by
    rw [witnessBoolPMF_apply_true, ENNReal.toReal_ofReal (by norm_num)]
  have hp1f : (p1 false).toReal = 3 / 4 := by
    rw [witnessBoolPMF_apply_false, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hZ0 : reweightNorm (p false) (w false) = 7 / 4 := by
    rw [reweightNorm_def, Fintype.sum_bool]
    simp only [p, w, ↓reduceIte, Bool.false_eq_true, hp0t, hp0f]
    norm_num
  have hZ1 : reweightNorm (p true) (w true) = 5 / 2 := by
    rw [reweightNorm_def, Fintype.sum_bool]
    simp only [p, w, ↓reduceIte, Bool.false_eq_true, hp1t, hp1f]
    norm_num
  have hZa : ∀ j, 0 < reweightNorm (p j) (w j) := by
    intro j
    cases j
    · rw [hZ0]; norm_num
    · rw [hZ1]; norm_num
  have hZeq : mixtureBPSNorm π p w = 17 / 8 := by
    rw [mixtureBPSNorm_def, Fintype.sum_bool, hZ0, hZ1]
    norm_num [π]
  have hZ : 0 < mixtureBPSNorm π p w := by
    rw [hZeq]; norm_num
  have hpne : p false ≠ p true := by
    intro h
    have hval : (p false true).toReal = (p true true).toReal := by rw [h]
    simp only [p, ↓reduceIte, Bool.false_eq_true, hp0t, hp1t] at hval
    norm_num at hval
  have hwnc : ∀ j, w j true ≠ w j false := by
    intro j
    cases j <;> norm_num [w]
  have hmt : (mixtureBPSPMF π p w hπ hw hZ true).toReal = 7 / 17 := by
    rw [mixtureBPSPMF_toReal_apply, hZeq, Fintype.sum_bool]
    simp only [π, p, w, ↓reduceIte, Bool.false_eq_true, hp0t, hp1t]
    norm_num
  have hmf : (mixtureBPSPMF π p w hπ hw hZ false).toReal = 10 / 17 := by
    rw [mixtureBPSPMF_toReal_apply, hZeq, Fintype.sum_bool]
    simp only [π, p, w, ↓reduceIte, Bool.false_eq_true, hp0f, hp1f]
    norm_num
  have hmixt : (mixturePMF π p hπ hsum true).toReal = 1 / 2 := by
    rw [mixturePMF_toReal_apply, Fintype.sum_bool]
    simp only [π, p, ↓reduceIte, Bool.false_eq_true, hp0t, hp1t]
    norm_num
  have hmixf : (mixturePMF π p hπ hsum false).toReal = 1 / 2 := by
    rw [mixturePMF_toReal_apply, Fintype.sum_bool]
    simp only [π, p, ↓reduceIte, Bool.false_eq_true, hp0f, hp1f]
    norm_num
  have hsupp : ∀ a, mixtureBPSPMF π p w hπ hw hZ a ≠ 0 → mixturePMF π p hπ hsum a ≠ 0 := by
    intro a _
    refine pmf_toReal_pos_iff.mp ?_
    cases a
    · rw [hmixf]; norm_num
    · rw [hmixt]; norm_num
  have hne : mixturePMF π p hπ hsum ≠ mixtureBPSPMF π p w hπ hw hZ := by
    intro h
    have hval : (mixturePMF π p hπ hsum true).toReal =
        (mixtureBPSPMF π p w hπ hw hZ true).toReal := by rw [h]
    rw [hmixt, hmt] at hval
    norm_num at hval
  refine ⟨π, p, w, hπ, hsum, hw, hZ, hZa, hpne, hwnc, hmt, hmf,
    mixtureBPSPMF_eq_mixturePMF_reweightPMF π p w hπ hw hZ hZa,
    expectedNegLogScore_lt_of_ne _ _ hsupp hne⟩

end Witness

end ProbabilityTheory

end
