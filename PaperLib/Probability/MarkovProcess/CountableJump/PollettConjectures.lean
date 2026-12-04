/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.MarkovProcess.CountableJump.AbsorbingSemigroup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Pollett's Conjectures and Spectral-Edge Coefficient Kernels for Absorbing CTMCs

This module develops the structural predicates, Hilbert-fiber spectral-edge coefficient algebra, and
canonical open-conjecture `Prop` formulations for polynomial and regularly varying decay in
absorbing continuous-time Markov chains (Pollett 2022; Pollett 2026) under standard Lean axioms:

1. **Asymptotic decay and rank-one predicates**:
   `ProbabilityTheory.HasCommonRVDecay` (common fixed-state regular variation with exponent
   $\kappa > 0$ and slowly varying factor $L$), `ProbabilityTheory.IsRankOneKernel` (with vanishing
   $2 \times 2$ minors and positive/negative witnesses on `Bool`),
   `ProbabilityTheory.HasSubinvariantRankOneFactorization` ($\lambda$-subinvariant rank-one
   factorization $c_{ij} = A x_i m_j$), `ProbabilityTheory.HasSurvivalRVScale` (survival-probability
   regularly varying scale), and deduction of the Kingman decay parameter
   `ProbabilityTheory.HasCommonRVDecay.hasDecayParameter`.
2. **Spectral-edge Hilbert-fiber kernels (`ProbabilityTheory.IsEdgeInnerProductKernel`)**:
   positive semidefiniteness of the symmetrized edge kernel $\widetilde{c}_{ij} =
   \sqrt{m_i / m_j}\, c_{ij} = \langle \sqrt{m_i}\, V_i, \sqrt{m_j}\, V_j \rangle$, invariance of
   `ProbabilityTheory.IsRankOneKernel` under diagonal symmetrization, general collinearity
   characterization `ProbabilityTheory.isRankOneKernel_iff_subsingleton_or_exists_smul` in arbitrary
   real inner product spaces, and finite-dimensional span-rank characterization
   `ProbabilityTheory.isRankOneKernel_iff_finrank_span_le_one`.
3. **Canonical open conjectures (`def ... : Prop`)**:
   - `ProbabilityTheory.PollettCommonRVConjecture`: common fixed-state regularly varying residual
     conjecture (Pollett 2022; Pollett 2026).
   - `ProbabilityTheory.PollettGeneralMultichannelConjecture`: multichannel Hilbert-fiber spectral
     edge conjecture for reversible evanescent CTMCs.
   - `ProbabilityTheory.PollettMultiplicityOneConjecture`: multiplicity-one spectral-edge rank-one
     conjecture for reversible evanescent CTMCs, together with the unconditional implication
     `ProbabilityTheory.PollettGeneralMultichannelConjecture.pollettMultiplicityOneConjecture`.

## Main definitions

- `ProbabilityTheory.HasCommonRVDecay`
- `ProbabilityTheory.IsRankOneKernel`
- `ProbabilityTheory.HasSubinvariantRankOneFactorization`
- `ProbabilityTheory.HasSurvivalRVScale`
- `ProbabilityTheory.IsEdgeInnerProductKernel`
- `ProbabilityTheory.PollettCommonRVConjecture`
- `ProbabilityTheory.PollettGeneralMultichannelConjecture`
- `ProbabilityTheory.PollettMultiplicityOneConjecture`

## Main results

- `ProbabilityTheory.HasCommonRVDecay.hasDecayParameter`
- `ProbabilityTheory.det_two_eq_zero_of_isRankOneKernel`
- `ProbabilityTheory.HasSubinvariantRankOneFactorization.isRankOneKernel`
- `ProbabilityTheory.symmetrized_edgeInnerProduct_eq_inner`
- `ProbabilityTheory.quadForm_symmetrized_edgeInnerProduct_nonneg`
- `ProbabilityTheory.isRankOneKernel_symmetrized_iff`
- `ProbabilityTheory.isRankOneKernel_iff_subsingleton_or_exists_smul`
- `ProbabilityTheory.isRankOneKernel_iff_finrank_span_le_one`
- `ProbabilityTheory.PollettGeneralMultichannelConjecture.pollettMultiplicityOneConjecture`

## References

- P. K. Pollett, "Quasi-stationary distributions for queueing and other models",
  *Queueing Systems* 100 (2022), 241–243, `doi:10.1007/s11134-022-09750-1`.
- E. A. van Doorn and P. K. Pollett, "Quasi-stationary distributions for discrete-state models",
  *European Journal of Operational Research* 230 (2013), 1–14, `doi:10.1016/j.ejor.2013.01.032`.
- J. F. C. Kingman, "The exponential decay of Markov transition probabilities",
  *Proc. London Math. Soc.* (3) 13 (1963), 337–358, `doi:10.1112/plms/s3-13.1.337`.
- D. Vere-Jones, "Ergodic properties of nonnegative matrices. I",
  *Pacific J. Math.* 22 (1967), 361–386, `doi:10.2140/pjm.1967.22.361`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Asymptotic Decay Predicates and Rank-One Kernels -/

section StructuralPredicates

/-- Common fixed-state regularly varying decay on the transient class $C$: there exist $\kappa > 0$,
a slowly varying function $L$, and strictly positive coefficients $c_{ij} > 0$ such that
$e^{\lambda t} P_t(\mathrm{some}\,i, \mathrm{some}\,j) \sim c_{ij} t^{-\kappa} L(t)$ as
$t \to \infty$ for all $i, j \in C$. -/
@[expose]
def HasCommonRVDecay {C : Type*} (P : ℝ → Option C → Option C → ℝ) (lam κ : ℝ)
    (L : ℝ → ℝ) (c : C → C → ℝ) : Prop :=
  0 < κ ∧ Asymptotics.IsSlowlyVarying L ∧ (∀ i j, 0 < c i j) ∧
    ∀ i j : C,
      (fun t ↦ Real.exp (lam * t) * P t (some i) (some j)) ~[atTop]
        (fun t ↦ c i j * t ^ (-κ) * L t)

/-- Definitional unfolding of `ProbabilityTheory.HasCommonRVDecay`. -/
lemma hasCommonRVDecay_def {C : Type*} (P : ℝ → Option C → Option C → ℝ) (lam κ : ℝ)
    (L : ℝ → ℝ) (c : C → C → ℝ) :
    HasCommonRVDecay P lam κ L c =
      (0 < κ ∧ Asymptotics.IsSlowlyVarying L ∧ (∀ i j, 0 < c i j) ∧
        ∀ i j : C,
          (fun t ↦ Real.exp (lam * t) * P t (some i) (some j)) ~[atTop]
            (fun t ↦ c i j * t ^ (-κ) * L t)) := rfl

/-- Characterization of `ProbabilityTheory.HasCommonRVDecay`. -/
@[simp, grind =]
lemma hasCommonRVDecay_iff {C : Type*} {P : ℝ → Option C → Option C → ℝ} {lam κ : ℝ}
    {L : ℝ → ℝ} {c : C → C → ℝ} :
    HasCommonRVDecay P lam κ L c ↔
      0 < κ ∧ Asymptotics.IsSlowlyVarying L ∧ (∀ i j, 0 < c i j) ∧
        ∀ i j : C,
          (fun t ↦ Real.exp (lam * t) * P t (some i) (some j)) ~[atTop]
            (fun t ↦ c i j * t ^ (-κ) * L t) := Iff.rfl

private lemma tendsto_log_div_atTop_of_isSlowlyVarying {L : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (hmeas : Measurable L) :
    Tendsto (fun t ↦ Real.log (L t) / t) atTop (𝓝 0) := by
  have h_up := (hL.inv.tendsto_rpow_mul_atTop hmeas.inv zero_lt_one).eventually_gt_atTop 1
  have h_lo := (hL.tendsto_rpow_mul_atTop hmeas zero_lt_one).eventually_gt_atTop 1
  have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    have hsub := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [pow_one, one_mul, add_zero] using hsub
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL.eventually_pos, h_up, h_lo,
    Metric.tendsto_nhds.mp hlog_div ε hε] with t ht1 hLt h1 h2 hlt
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have h_le_t : L t ≤ t := by
    rw [Real.rpow_one] at h1
    have hm := mul_lt_mul_of_pos_right h1 hLt
    rw [one_mul, mul_assoc, inv_mul_cancel₀ hLt.ne', mul_one] at hm
    exact hm.le
  have h_inv_le : t⁻¹ ≤ L t := by
    rw [Real.rpow_one] at h2
    exact (inv_le_iff_one_le_mul₀' ht0).mpr h2.le
  have habs_log : |Real.log (L t)| ≤ Real.log t := by
    rw [abs_le]
    refine ⟨?_, Real.log_le_log hLt h_le_t⟩
    have hlog_inv := Real.log_le_log (inv_pos.mpr ht0) h_inv_le
    rwa [Real.log_inv] at hlog_inv
  rw [Real.dist_eq, sub_zero] at hlt ⊢
  rw [abs_div, abs_of_pos ht0]
  have hlt' : Real.log t / t < ε := by
    rwa [abs_div, abs_of_pos ht0, abs_of_pos (Real.log_pos ht1)] at hlt
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right habs_log ht0.le) hlt'

/-- Common regularly varying fixed-state decay with a Borel measurable slowly varying factor $L$ and
$\lambda \ge 0$ implies that $\lambda$ is the common Kingman decay parameter on $C$. -/
theorem HasCommonRVDecay.hasDecayParameter {C : Type*} {P : ℝ → Option C → Option C → ℝ}
    {lam κ : ℝ} {L : ℝ → ℝ} {c : C → C → ℝ}
    (h : HasCommonRVDecay P lam κ L c) (hlam : 0 ≤ lam) (hmeas : Measurable L) :
    HasDecayParameter P lam := by
  obtain ⟨_, hL, hc, heq⟩ := h
  refine ⟨hlam, fun i j ↦ ?_⟩
  -- Step 1: Control `log (L t) / t → 0` via Potter bounds, and normalize the asymptotic ratio.
  have hlog_L : Tendsto (fun t ↦ Real.log (L t) / t) atTop (𝓝 0) :=
    tendsto_log_div_atTop_of_isSlowlyVarying hL hmeas
  have h_ratio : Tendsto (fun t ↦ (Real.exp (lam * t) * P t (some i) (some j)) /
      (c i j * t ^ (-κ) * L t)) atTop (𝓝 1) := by
    have hne : ∀ᶠ t in atTop, c i j * t ^ (-κ) * L t ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with t ht hLt
      exact mul_ne_zero (mul_ne_zero (hc i j).ne' (Real.rpow_pos_of_pos ht _).ne') hLt.ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp (heq i j)
  -- Step 2: Combine logarithmic limits for the ratio, constant, power, and slowly varying factor.
  have hlog_ratio : Tendsto (fun t ↦ Real.log ((Real.exp (lam * t) * P t (some i) (some j)) /
      (c i j * t ^ (-κ) * L t)) / t) atTop (𝓝 0) := by
    have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp h_ratio
    rw [Real.log_one] at h1
    have h2 := h1.mul tendsto_inv_atTop_zero
    rw [zero_mul] at h2
    exact h2.congr fun t ↦ (div_eq_mul_inv _ t).symm
  have hlog_c : Tendsto (fun t : ℝ ↦ Real.log (c i j) / t) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := Real.log (c i j))).mul tendsto_inv_atTop_zero
    rw [mul_zero] at h1
    exact h1.congr fun t ↦ (div_eq_mul_inv _ t).symm
  have hlog_pow : Tendsto (fun t : ℝ ↦ (-κ * Real.log t) / t) atTop (𝓝 0) := by
    have hsub := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (-κ)
    simp only [pow_one, one_mul, add_zero, mul_zero] at hsub
    exact hsub.congr fun t ↦ by ring
  have hcomb := ((hlog_ratio.add hlog_c).add hlog_pow).add hlog_L
  simp only [add_zero] at hcomb
  have hcomb' := hcomb.sub (tendsto_const_nhds (x := lam))
  rw [zero_sub] at hcomb'
  refine hcomb'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
    h_ratio.eventually (Ioi_mem_nhds zero_lt_one)] with t ht hLt hrat_pos
  have hrhs_pos : 0 < c i j * t ^ (-κ) * L t :=
    mul_pos (mul_pos (hc i j) (Real.rpow_pos_of_pos ht _)) hLt
  have hlhs_pos : 0 < Real.exp (lam * t) * P t (some i) (some j) :=
    (div_pos_iff_of_pos_right hrhs_pos).mp hrat_pos
  have hP_pos : 0 < P t (some i) (some j) :=
    pos_of_mul_pos_right hlhs_pos (Real.exp_pos _).le
  rw [Real.log_div hlhs_pos.ne' hrhs_pos.ne',
    Real.log_mul (Real.exp_pos _).ne' hP_pos.ne', Real.log_exp,
    Real.log_mul (mul_pos (hc i j) (Real.rpow_pos_of_pos ht _)).ne' hLt.ne',
    Real.log_mul (hc i j).ne' (Real.rpow_pos_of_pos ht _).ne',
    Real.log_rpow ht]
  field_simp [ht.ne']
  ring

/-- Rank-one factorization predicate on a two-variable kernel $c : C \to C \to \mathbb{R}$:
$c_{ij} = u_i v_j$ for some functions $u, v : C \to \mathbb{R}$. -/
@[expose]
def IsRankOneKernel {C : Type*} (c : C → C → ℝ) : Prop :=
  ∃ u v : C → ℝ, ∀ i j, c i j = u i * v j

/-- Definitional unfolding of `ProbabilityTheory.IsRankOneKernel`. -/
lemma isRankOneKernel_def {C : Type*} (c : C → C → ℝ) :
    IsRankOneKernel c = (∃ u v : C → ℝ, ∀ i j, c i j = u i * v j) := rfl

/-- Characterization of `ProbabilityTheory.IsRankOneKernel`. -/
@[simp, grind =]
lemma isRankOneKernel_iff {C : Type*} {c : C → C → ℝ} :
    IsRankOneKernel c ↔ ∃ u v : C → ℝ, ∀ i j, c i j = u i * v j := Iff.rfl

/-- Every $2 \times 2$ principal minor $c_{ii} c_{jj} - c_{ij} c_{ji}$ of a rank-one kernel
vanishes. -/
theorem det_two_eq_zero_of_isRankOneKernel {C : Type*} {c : C → C → ℝ}
    (hc : IsRankOneKernel c) (i j : C) :
    c i i * c j j - c i j * c j i = 0 := by
  obtain ⟨u, v, huv⟩ := hc
  rw [huv i i, huv j j, huv i j, huv j i]
  ring

/-- Positive witness on `Bool`: the constant-$1$ kernel has rank one. -/
theorem isRankOneKernel_const_one_bool :
    IsRankOneKernel (fun (_ _ : Bool) ↦ (1 : ℝ)) :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ (mul_one 1).symm⟩

/-- Negative witness on `Bool`: the strictly positive symmetric kernel with diagonal $2$ and
off-diagonal $1$ does not have rank one. -/
theorem not_isRankOneKernel_two_one_bool :
    ¬ IsRankOneKernel (fun b₁ b₂ : Bool ↦ if b₁ = b₂ then (2 : ℝ) else 1) := by
  intro hc
  have hdet := det_two_eq_zero_of_isRankOneKernel hc true false
  norm_num at hdet

/-- Positive $\lambda$-subinvariant rank-one factorization $c_{ij} = A x_i m_j$, where $A > 0$,
$x$ is a $\lambda$-subinvariant right vector, and $m$ is a $\lambda$-subinvariant measure. -/
@[expose]
def HasSubinvariantRankOneFactorization {C : Type*} (P : ℝ → Option C → Option C → ℝ)
    (lam : ℝ) (c : C → C → ℝ) : Prop :=
  ∃ (A : ℝ) (x m : C → ℝ),
    0 < A ∧ IsLambdaSubinvariantVector P lam x ∧ IsLambdaSubinvariantMeasure P lam m ∧
      ∀ i j, c i j = A * x i * m j

/-- Definitional unfolding of `ProbabilityTheory.HasSubinvariantRankOneFactorization`. -/
lemma hasSubinvariantRankOneFactorization_def {C : Type*} (P : ℝ → Option C → Option C → ℝ)
    (lam : ℝ) (c : C → C → ℝ) :
    HasSubinvariantRankOneFactorization P lam c =
      (∃ (A : ℝ) (x m : C → ℝ),
        0 < A ∧ IsLambdaSubinvariantVector P lam x ∧ IsLambdaSubinvariantMeasure P lam m ∧
          ∀ i j, c i j = A * x i * m j) := rfl

/-- Characterization of `ProbabilityTheory.HasSubinvariantRankOneFactorization`. -/
@[simp, grind =]
lemma hasSubinvariantRankOneFactorization_iff {C : Type*} {P : ℝ → Option C → Option C → ℝ}
    {lam : ℝ} {c : C → C → ℝ} :
    HasSubinvariantRankOneFactorization P lam c ↔
      ∃ (A : ℝ) (x m : C → ℝ),
        0 < A ∧ IsLambdaSubinvariantVector P lam x ∧ IsLambdaSubinvariantMeasure P lam m ∧
          ∀ i j, c i j = A * x i * m j := Iff.rfl

/-- Every $\lambda$-subinvariant rank-one factorization defines a rank-one kernel. -/
theorem HasSubinvariantRankOneFactorization.isRankOneKernel {C : Type*}
    {P : ℝ → Option C → Option C → ℝ} {lam : ℝ} {c : C → C → ℝ}
    (h : HasSubinvariantRankOneFactorization P lam c) :
    IsRankOneKernel c := by
  obtain ⟨A, x, m, _, _, _, hc⟩ := h
  exact ⟨fun i ↦ A * x i, m, hc⟩

/-- Survival-probability regularly varying scale at decay parameter $\lambda$:
$e^{\lambda t} \mathbb{P}_i(T_0 > t) \sim B x_i t^{-\kappa_0} L_0(t)$ as $t \to \infty$ with
$B > 0$ and $L_0$ slowly varying. -/
@[expose]
def HasSurvivalRVScale {C : Type*} (P : ℝ → Option C → Option C → ℝ)
    (lam κ₀ : ℝ) (L₀ : ℝ → ℝ) (x : C → ℝ) (B : ℝ) : Prop :=
  0 < B ∧ Asymptotics.IsSlowlyVarying L₀ ∧
    ∀ i : C,
      (fun t ↦ Real.exp (lam * t) * absorbingSurvivalProb P i t) ~[atTop]
        (fun t ↦ B * x i * t ^ (-κ₀) * L₀ t)

/-- Definitional unfolding of `ProbabilityTheory.HasSurvivalRVScale`. -/
lemma hasSurvivalRVScale_def {C : Type*} (P : ℝ → Option C → Option C → ℝ)
    (lam κ₀ : ℝ) (L₀ : ℝ → ℝ) (x : C → ℝ) (B : ℝ) :
    HasSurvivalRVScale P lam κ₀ L₀ x B =
      (0 < B ∧ Asymptotics.IsSlowlyVarying L₀ ∧
        ∀ i : C,
          (fun t ↦ Real.exp (lam * t) * absorbingSurvivalProb P i t) ~[atTop]
            (fun t ↦ B * x i * t ^ (-κ₀) * L₀ t)) := rfl

/-- Characterization of `ProbabilityTheory.HasSurvivalRVScale`. -/
@[simp, grind =]
lemma hasSurvivalRVScale_iff {C : Type*} {P : ℝ → Option C → Option C → ℝ}
    {lam κ₀ : ℝ} {L₀ : ℝ → ℝ} {x : C → ℝ} {B : ℝ} :
    HasSurvivalRVScale P lam κ₀ L₀ x B ↔
      0 < B ∧ Asymptotics.IsSlowlyVarying L₀ ∧
        ∀ i : C,
          (fun t ↦ Real.exp (lam * t) * absorbingSurvivalProb P i t) ~[atTop]
            (fun t ↦ B * x i * t ^ (-κ₀) * L₀ t) := Iff.rfl

end StructuralPredicates

/-! ### 2. Spectral-Edge Hilbert-Fiber Kernels and Rank-One Collinearity -/

section EdgeInnerProductKernels

/-- Spectral-edge inner-product kernel representation $c_{ij} = m_j \langle V_i, V_j \rangle$ for a
reversibility measure $m : C \to \mathbb{R}$ and edge vectors $V : C \to K$ in a real inner product
space $K$. -/
@[expose]
def IsEdgeInnerProductKernel {C K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (m : C → ℝ) (V : C → K) (c : C → C → ℝ) : Prop :=
  ∀ i j : C, c i j = m j * ⟪V i, V j⟫

/-- Definitional unfolding of `ProbabilityTheory.IsEdgeInnerProductKernel`. -/
lemma isEdgeInnerProductKernel_def {C K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (m : C → ℝ) (V : C → K) (c : C → C → ℝ) :
    IsEdgeInnerProductKernel m V c = (∀ i j : C, c i j = m j * ⟪V i, V j⟫) := rfl

/-- Characterization of `ProbabilityTheory.IsEdgeInnerProductKernel`. -/
@[simp, grind =]
lemma isEdgeInnerProductKernel_iff {C K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {m : C → ℝ} {V : C → K} {c : C → C → ℝ} :
    IsEdgeInnerProductKernel m V c ↔ ∀ i j : C, c i j = m j * ⟪V i, V j⟫ := Iff.rfl

/-- Diagonal symmetrization identity for an edge inner-product kernel: for $m > 0$,
$\sqrt{m_i / m_j} \, (m_j \langle V_i, V_j \rangle) =
\langle \sqrt{m_i}\, V_i, \sqrt{m_j}\, V_j \rangle$. -/
theorem symmetrized_edgeInnerProduct_eq_inner {C K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {m : C → ℝ} (hm : ∀ i, 0 < m i) (V : C → K) (i j : C) :
    Real.sqrt (m i / m j) * (m j * ⟪V i, V j⟫) =
      ⟪Real.sqrt (m i) • V i, Real.sqrt (m j) • V j⟫ := by
  have hmi : 0 ≤ m i := (hm i).le
  have hmj : 0 < m j := hm j
  have hsqrt_j : Real.sqrt (m j) ≠ 0 := (Real.sqrt_pos.mpr hmj).ne'
  rw [Real.sqrt_div hmi, real_inner_smul_left, real_inner_smul_right]
  have hcancel : Real.sqrt (m i) / Real.sqrt (m j) * m j = Real.sqrt (m i) * Real.sqrt (m j) := by
    rw [div_mul_eq_mul_div, div_eq_iff hsqrt_j, mul_assoc, Real.mul_self_sqrt hmj.le]
  rw [← mul_assoc, hcancel, mul_assoc]

/-- Positive semidefiniteness of the symmetrized edge kernel
$\widetilde{c}_{ij} = \sqrt{m_i / m_j}\, (m_j \langle V_i, V_j \rangle)$ for every finite subset
$F \subseteq C$ and real weights $a : C \to \mathbb{R}$. -/
theorem quadForm_symmetrized_edgeInnerProduct_nonneg {C K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {m : C → ℝ} (hm : ∀ i, 0 < m i) (V : C → K)
    (F : Finset C) (a : C → ℝ) :
    0 ≤ ∑ i ∈ F, ∑ j ∈ F,
      a i * a j * (Real.sqrt (m i / m j) * (m j * ⟪V i, V j⟫)) := by
  simp_rw [symmetrized_edgeInnerProduct_eq_inner hm V]
  have heq : (∑ i ∈ F, ∑ j ∈ F, a i * a j * ⟪Real.sqrt (m i) • V i, Real.sqrt (m j) • V j⟫) =
      ⟪∑ i ∈ F, (a i) • (Real.sqrt (m i) • V i),
        ∑ j ∈ F, (a j) • (Real.sqrt (m j) • V j)⟫ := by
    symm
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [heq]
  exact real_inner_self_nonneg

/-- For any strictly positive measure $m : C \to \mathbb{R}$, a kernel $c : C \to C \to \mathbb{R}$
has rank one if and only if its diagonally symmetrized kernel
$\widetilde{c}_{ij} = \sqrt{m_i / m_j}\, c_{ij}$ has rank one. -/
theorem isRankOneKernel_symmetrized_iff {C : Type*} {m : C → ℝ} (hm : ∀ i, 0 < m i)
    (c : C → C → ℝ) :
    IsRankOneKernel c ↔ IsRankOneKernel (fun i j ↦ Real.sqrt (m i / m j) * c i j) := by
  refine ⟨fun ⟨u, v, huv⟩ ↦ ?_, fun ⟨u, v, huv⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ Real.sqrt (m i) * u i, fun j ↦ v j / Real.sqrt (m j), fun i j ↦ ?_⟩
    dsimp only
    rw [huv i j, Real.sqrt_div (hm i).le]
    ring
  · refine ⟨fun i ↦ u i / Real.sqrt (m i), fun j ↦ Real.sqrt (m j) * v j, fun i j ↦ ?_⟩
    dsimp only
    have hsi : Real.sqrt (m i) ≠ 0 := (Real.sqrt_pos.mpr (hm i)).ne'
    have hsj : Real.sqrt (m j) ≠ 0 := (Real.sqrt_pos.mpr (hm j)).ne'
    have hij : Real.sqrt (m i / m j) * c i j = u i * v j := huv i j
    rw [Real.sqrt_div (hm i).le] at hij
    have hmul : c i j = (Real.sqrt (m j) / Real.sqrt (m i)) * (u i * v j) := by
      rw [← hij]
      field_simp [hsi, hsj]
    rw [hmul]
    field_simp [hsi]

private lemma isRankOneKernel_inner_iff_exists_smul {C K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (W : C → K) :
    IsRankOneKernel (fun i j ↦ ⟪W i, W j⟫) ↔
      ∃ w : K, ∀ i : C, ∃ α : ℝ, W i = α • w := by
  refine ⟨fun hrank ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · by_cases hall : ∀ i : C, W i = 0
    · exact ⟨0, fun i ↦ ⟨0, by rw [zero_smul]; exact hall i⟩⟩
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      refine ⟨W i₀, fun i ↦ ?_⟩
      let d : ℝ := ⟪W i₀, W i₀⟫
      have hd_ne : d ≠ 0 := inner_self_ne_zero.mpr hi₀
      let α : ℝ := ⟪W i, W i₀⟫ / d
      refine ⟨α, ?_⟩
      have hmin : ⟪W i, W i⟫ * ⟪W i₀, W i₀⟫ - ⟪W i, W i₀⟫ * ⟪W i₀, W i⟫ = 0 :=
        det_two_eq_zero_of_isRankOneKernel hrank i i₀
      rw [real_inner_comm (W i) (W i₀)] at hmin
      have hself : ⟪W i - α • W i₀, W i - α • W i₀⟫ = 0 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm (W i) (W i₀)]
        simp only [α, d] at hmin hd_ne ⊢
        field_simp [hd_ne]
        linarith
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  · choose α hα using hw
    refine ⟨fun i ↦ α i * ⟪w, w⟫, α, fun i j ↦ ?_⟩
    dsimp only
    rw [hα i, hα j, real_inner_smul_left, real_inner_smul_right]
    ring

/-- **Hilbert-fiber rank-one characterization**: for $m > 0$ and $V : C \to K$ in any real inner
product space $K$, the edge kernel $c_{ij} = m_j \langle V_i, V_j \rangle$ has rank one if and only
if all rescaled edge vectors $\{\sqrt{m_i}\, V_i : i \in C\}$ are collinear with a single vector
$w \in K$. -/
theorem isRankOneKernel_iff_subsingleton_or_exists_smul {C K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] {m : C → ℝ} (hm : ∀ i, 0 < m i)
    (V : C → K) :
    IsRankOneKernel (fun i j ↦ m j * ⟪V i, V j⟫) ↔
      ∃ w : K, ∀ i : C, ∃ α : ℝ, Real.sqrt (m i) • V i = α • w := by
  rw [isRankOneKernel_symmetrized_iff hm]
  simp_rw [symmetrized_edgeInnerProduct_eq_inner hm V]
  exact isRankOneKernel_inner_iff_exists_smul (fun i ↦ Real.sqrt (m i) • V i)

/-- Finite-dimensional span-rank formulation: in a finite-dimensional real inner product space $K$,
the edge kernel $c_{ij} = m_j \langle V_i, V_j \rangle$ ($m > 0$) has rank one if and only if
$\dim_{\mathbb{R}} \mathrm{span}\{\sqrt{m_i}\, V_i : i \in C\} \le 1$. -/
theorem isRankOneKernel_iff_finrank_span_le_one {C K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    {m : C → ℝ} (hm : ∀ i, 0 < m i) (V : C → K) :
    IsRankOneKernel (fun i j ↦ m j * ⟪V i, V j⟫) ↔
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ Real.sqrt (m i) • V i)) ≤ 1 := by
  rw [isRankOneKernel_iff_subsingleton_or_exists_smul hm V]
  let S : Submodule ℝ K := Submodule.span ℝ (Set.range fun i ↦ Real.sqrt (m i) • V i)
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hsub : S ≤ Submodule.span ℝ ({w} : Set K) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨α, hα⟩ := hw i
      dsimp only
      rw [hα]
      exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton w))
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set K)) ≤ 1 :=
      (Submodule.finrank_le_one_iff_isPrincipal _).mpr ⟨w, rfl⟩
    exact (Submodule.finrank_mono hsub).trans h1
  · obtain ⟨w, hw⟩ := (Submodule.finrank_le_one_iff_isPrincipal S).mp hle
    refine ⟨w, fun i ↦ ?_⟩
    have hmem : Real.sqrt (m i) • V i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    rw [hw, Submodule.mem_span_singleton] at hmem
    obtain ⟨α, hα⟩ := hmem
    exact ⟨α, hα.symm⟩

end EdgeInnerProductKernels

/-! ### 3. Pollett's Open Conjectures on Absorbing Continuous-Time Markov Chains -/

section OpenConjectures

/-- **Pollett's Common Regular-Variation Conjecture** (Pollett 2022, *Queueing Systems* 100,
241--243; Pollett 2026): for every honest, irreducible, almost surely absorbed
continuous-time Markov chain on a nonempty countable transient state space `C` with decay parameter
$\lambda \ge 0$, if there exist states $i_0, j_0 \in C$ and an exponent $\kappa_0 > 1$ such that
$t \mapsto e^{\lambda t} P_t(\mathrm{some}\,i_0, \mathrm{some}\,j_0)$ is regularly varying of index
$-\kappa_0$ at $+\infty$, then there exist $\kappa > 1$, a slowly varying function $L$, and strictly
positive coefficients $c : C \to C \to \mathbb{R}$ satisfying `HasCommonRVDecay P lam κ L c`. -/
@[expose]
def PollettCommonRVConjecture : Prop :=
  ∀ (C : Type) [Countable C] [Nonempty C]
    (P : ℝ → Option C → Option C → ℝ) (lam : ℝ),
    IsHonestAbsorbingCTMC P →
    IsIrreducibleTransient P →
    IsAlmostSurelyAbsorbed P →
    HasDecayParameter P lam →
    (∃ (i₀ j₀ : C) (κ₀ : ℝ), 1 < κ₀ ∧
      Asymptotics.IsRegularlyVarying
        (fun t ↦ Real.exp (lam * t) * P t (some i₀) (some j₀)) (-κ₀)) →
    ∃ (κ : ℝ) (L : ℝ → ℝ) (c : C → C → ℝ),
      1 < κ ∧ HasCommonRVDecay P lam κ L c

/-- Definitional unfolding of `ProbabilityTheory.PollettCommonRVConjecture`. -/
lemma pollettCommonRVConjecture_def :
    PollettCommonRVConjecture =
      ∀ (C : Type) [Countable C] [Nonempty C]
        (P : ℝ → Option C → Option C → ℝ) (lam : ℝ),
        IsHonestAbsorbingCTMC P →
        IsIrreducibleTransient P →
        IsAlmostSurelyAbsorbed P →
        HasDecayParameter P lam →
        (∃ (i₀ j₀ : C) (κ₀ : ℝ), 1 < κ₀ ∧
          Asymptotics.IsRegularlyVarying
            (fun t ↦ Real.exp (lam * t) * P t (some i₀) (some j₀)) (-κ₀)) →
        ∃ (κ : ℝ) (L : ℝ → ℝ) (c : C → C → ℝ),
          1 < κ ∧ HasCommonRVDecay P lam κ L c := rfl

/-- Characterization of `ProbabilityTheory.PollettCommonRVConjecture`. -/
@[simp, grind =]
lemma pollettCommonRVConjecture_iff :
    PollettCommonRVConjecture ↔
      ∀ (C : Type) [Countable C] [Nonempty C]
        (P : ℝ → Option C → Option C → ℝ) (lam : ℝ),
        IsHonestAbsorbingCTMC P →
        IsIrreducibleTransient P →
        IsAlmostSurelyAbsorbed P →
        HasDecayParameter P lam →
        (∃ (i₀ j₀ : C) (κ₀ : ℝ), 1 < κ₀ ∧
          Asymptotics.IsRegularlyVarying
            (fun t ↦ Real.exp (lam * t) * P t (some i₀) (some j₀)) (-κ₀)) →
        ∃ (κ : ℝ) (L : ℝ → ℝ) (c : C → C → ℝ),
          1 < κ ∧ HasCommonRVDecay P lam κ L c := Iff.rfl

/-- **Pollett's General Multichannel Spectral-Edge Conjecture** (Pollett 2026):
let $(P, m)$ be an honest, irreducible, almost surely absorbed reversible CTMC on $C = \mathbb{N}$
admitting a measurable spectral kernel representation
$P_t(\mathrm{some}\,i, \mathrm{some}\,j) = m_j \int_{[\lambda, \infty)} e^{-t x}
K_{\mathrm{spec}}(i, j, x)\,\mathrm{d}\psi(x)$ ($t > 0$) with respect to a locally finite Borel
measure $\psi$ whose lower-edge mass satisfies $\psi([\lambda, \lambda + y]) \sim y^\kappa L(1/y)$
as $y \to 0^+$ ($\kappa > 0$, Borel measurable slowly varying $L$), where $K_{\mathrm{spec}}$ is
$\psi$-a.e. positive semidefinite on $[\lambda, \infty)$ and admits $\psi$-Cesàro edge inner-product
limits $\Gamma(\kappa + 1) \psi([\lambda, \lambda + y])^{-1}
\int_{[\lambda, \lambda + y]} K_{\mathrm{spec}}(i, j, x)\,\mathrm{d}\psi(x) \to
\langle V_i, V_j \rangle$
in a Hilbert space $K$ without assuming a finite channel decomposition or global channelwise
$L^1(e^{-t_0 x}\,\mathrm{d}\psi)$ domination. Then for every $i, j \in \mathbb{N}$,
$t^\kappa L(t)^{-1} e^{\lambda t} P_t(\mathrm{some}\,i, \mathrm{some}\,j) \to
m_j \langle V_i, V_j \rangle$ as $t \to \infty$. -/
@[expose]
def PollettGeneralMultichannelConjecture : Prop :=
  ∀ (P : ℝ → Option ℕ → Option ℕ → ℝ) (m : ℕ → ℝ) (lam κ : ℝ) (L : ℝ → ℝ)
    (ψ : Measure ℝ) [IsLocallyFiniteMeasure ψ]
    (K_spec : ℕ → ℕ → ℝ → ℝ)
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (V : ℕ → K),
    IsHonestAbsorbingCTMC P →
    IsIrreducibleTransient P →
    IsAlmostSurelyAbsorbed P →
    IsReversibleTransient P m →
    0 ≤ lam →
    0 < κ →
    Asymptotics.IsSlowlyVarying L →
    Measurable L →
    ((fun y ↦ ψ.real (Icc lam (lam + y))) ~[𝓝[>] 0] (fun y ↦ y ^ κ * L (1 / y))) →
    (∀ t > 0, ∀ i j : ℕ, IntegrableOn (fun x ↦ Real.exp (-t * x) * K_spec i j x) (Ici lam) ψ) →
    (∀ t > 0, ∀ i j : ℕ,
      P t (some i) (some j) = m j * ∫ x in Ici lam, Real.exp (-t * x) * K_spec i j x ∂ψ) →
    (∀ (F : Finset ℕ) (a : ℕ → ℝ),
      ∀ᵐ x ∂(ψ.restrict (Ici lam)), 0 ≤ ∑ i ∈ F, ∑ j ∈ F, a i * a j * K_spec i j x) →
    (∀ y > 0, ∀ i j : ℕ, IntegrableOn (K_spec i j) (Icc lam (lam + y)) ψ) →
    (∀ i j : ℕ,
      Tendsto (fun y ↦
        Real.Gamma (κ + 1) * (∫ x in Icc lam (lam + y), K_spec i j x ∂ψ) /
          ψ.real (Icc lam (lam + y)))
        (𝓝[>] 0) (𝓝 ⟪V i, V j⟫)) →
    ∀ i j : ℕ,
      Tendsto (fun t ↦ t ^ κ * (L t)⁻¹ * Real.exp (lam * t) * P t (some i) (some j))
        atTop (𝓝 (m j * ⟪V i, V j⟫))

/-- Definitional unfolding of `ProbabilityTheory.PollettGeneralMultichannelConjecture`. -/
lemma pollettGeneralMultichannelConjecture_def :
    PollettGeneralMultichannelConjecture =
      ∀ (P : ℝ → Option ℕ → Option ℕ → ℝ) (m : ℕ → ℝ) (lam κ : ℝ) (L : ℝ → ℝ)
        (ψ : Measure ℝ) [IsLocallyFiniteMeasure ψ]
        (K_spec : ℕ → ℕ → ℝ → ℝ)
        (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
        (V : ℕ → K),
        IsHonestAbsorbingCTMC P →
        IsIrreducibleTransient P →
        IsAlmostSurelyAbsorbed P →
        IsReversibleTransient P m →
        0 ≤ lam →
        0 < κ →
        Asymptotics.IsSlowlyVarying L →
        Measurable L →
        ((fun y ↦ ψ.real (Icc lam (lam + y))) ~[𝓝[>] 0] (fun y ↦ y ^ κ * L (1 / y))) →
        (∀ t > 0, ∀ i j : ℕ,
          IntegrableOn (fun x ↦ Real.exp (-t * x) * K_spec i j x) (Ici lam) ψ) →
        (∀ t > 0, ∀ i j : ℕ,
          P t (some i) (some j) = m j * ∫ x in Ici lam, Real.exp (-t * x) * K_spec i j x ∂ψ) →
        (∀ (F : Finset ℕ) (a : ℕ → ℝ),
          ∀ᵐ x ∂(ψ.restrict (Ici lam)), 0 ≤ ∑ i ∈ F, ∑ j ∈ F, a i * a j * K_spec i j x) →
        (∀ y > 0, ∀ i j : ℕ, IntegrableOn (K_spec i j) (Icc lam (lam + y)) ψ) →
        (∀ i j : ℕ,
          Tendsto (fun y ↦
            Real.Gamma (κ + 1) * (∫ x in Icc lam (lam + y), K_spec i j x ∂ψ) /
              ψ.real (Icc lam (lam + y)))
            (𝓝[>] 0) (𝓝 ⟪V i, V j⟫)) →
        ∀ i j : ℕ,
          Tendsto (fun t ↦ t ^ κ * (L t)⁻¹ * Real.exp (lam * t) * P t (some i) (some j))
            atTop (𝓝 (m j * ⟪V i, V j⟫)) := rfl

/-- Characterization of `ProbabilityTheory.PollettGeneralMultichannelConjecture`. -/
@[simp, grind =]
lemma pollettGeneralMultichannelConjecture_iff :
    PollettGeneralMultichannelConjecture ↔
      ∀ (P : ℝ → Option ℕ → Option ℕ → ℝ) (m : ℕ → ℝ) (lam κ : ℝ) (L : ℝ → ℝ)
        (ψ : Measure ℝ) [IsLocallyFiniteMeasure ψ]
        (K_spec : ℕ → ℕ → ℝ → ℝ)
        (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
        (V : ℕ → K),
        IsHonestAbsorbingCTMC P →
        IsIrreducibleTransient P →
        IsAlmostSurelyAbsorbed P →
        IsReversibleTransient P m →
        0 ≤ lam →
        0 < κ →
        Asymptotics.IsSlowlyVarying L →
        Measurable L →
        ((fun y ↦ ψ.real (Icc lam (lam + y))) ~[𝓝[>] 0] (fun y ↦ y ^ κ * L (1 / y))) →
        (∀ t > 0, ∀ i j : ℕ,
          IntegrableOn (fun x ↦ Real.exp (-t * x) * K_spec i j x) (Ici lam) ψ) →
        (∀ t > 0, ∀ i j : ℕ,
          P t (some i) (some j) = m j * ∫ x in Ici lam, Real.exp (-t * x) * K_spec i j x ∂ψ) →
        (∀ (F : Finset ℕ) (a : ℕ → ℝ),
          ∀ᵐ x ∂(ψ.restrict (Ici lam)), 0 ≤ ∑ i ∈ F, ∑ j ∈ F, a i * a j * K_spec i j x) →
        (∀ y > 0, ∀ i j : ℕ, IntegrableOn (K_spec i j) (Icc lam (lam + y)) ψ) →
        (∀ i j : ℕ,
          Tendsto (fun y ↦
            Real.Gamma (κ + 1) * (∫ x in Icc lam (lam + y), K_spec i j x ∂ψ) /
              ψ.real (Icc lam (lam + y)))
            (𝓝[>] 0) (𝓝 ⟪V i, V j⟫)) →
        ∀ i j : ℕ,
          Tendsto (fun t ↦ t ^ κ * (L t)⁻¹ * Real.exp (lam * t) * P t (some i) (some j))
            atTop (𝓝 (m j * ⟪V i, V j⟫)) := Iff.rfl

/-- **Pollett's Multiplicity-One Spectral-Edge Conjecture** (Pollett 2026):
under the reversible evanescent spectral representation hypotheses of
`PollettGeneralMultichannelConjecture`, if the limiting edge vectors span a one-dimensional subspace
generated by $w \ne 0$ in $K$ to which every state couples positively ($V_i = \alpha_i w$ with
$\alpha_i > 0$), then there exist a slowly varying function $L_*$ and a strictly positive rank-one
kernel $c : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ satisfying
`HasCommonRVDecay P lam κ L_* c ∧ IsRankOneKernel c`. -/
@[expose]
def PollettMultiplicityOneConjecture : Prop :=
  ∀ (P : ℝ → Option ℕ → Option ℕ → ℝ) (m : ℕ → ℝ) (lam κ : ℝ) (L_edge : ℝ → ℝ)
    (ψ : Measure ℝ) [IsLocallyFiniteMeasure ψ]
    (K_spec : ℕ → ℕ → ℝ → ℝ)
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (V : ℕ → K),
    IsHonestAbsorbingCTMC P →
    IsIrreducibleTransient P →
    IsAlmostSurelyAbsorbed P →
    IsReversibleTransient P m →
    0 ≤ lam →
    0 < κ →
    Asymptotics.IsSlowlyVarying L_edge →
    Measurable L_edge →
    ((fun y ↦ ψ.real (Icc lam (lam + y))) ~[𝓝[>] 0] (fun y ↦ y ^ κ * L_edge (1 / y))) →
    (∀ t > 0, ∀ i j : ℕ, IntegrableOn (fun x ↦ Real.exp (-t * x) * K_spec i j x) (Ici lam) ψ) →
    (∀ t > 0, ∀ i j : ℕ,
      P t (some i) (some j) = m j * ∫ x in Ici lam, Real.exp (-t * x) * K_spec i j x ∂ψ) →
    (∀ (F : Finset ℕ) (a : ℕ → ℝ),
      ∀ᵐ x ∂(ψ.restrict (Ici lam)), 0 ≤ ∑ i ∈ F, ∑ j ∈ F, a i * a j * K_spec i j x) →
    (∀ y > 0, ∀ i j : ℕ, IntegrableOn (K_spec i j) (Icc lam (lam + y)) ψ) →
    (∀ i j : ℕ,
      Tendsto (fun y ↦
        Real.Gamma (κ + 1) * (∫ x in Icc lam (lam + y), K_spec i j x ∂ψ) /
          ψ.real (Icc lam (lam + y)))
        (𝓝[>] 0) (𝓝 ⟪V i, V j⟫)) →
    (∃ (w : K) (α : ℕ → ℝ), w ≠ 0 ∧ (∀ i, 0 < α i) ∧ ∀ i, V i = α i • w) →
    ∃ (L : ℝ → ℝ) (c : ℕ → ℕ → ℝ),
      HasCommonRVDecay P lam κ L c ∧ IsRankOneKernel c

/-- Definitional unfolding of `ProbabilityTheory.PollettMultiplicityOneConjecture`. -/
lemma pollettMultiplicityOneConjecture_def :
    PollettMultiplicityOneConjecture =
      ∀ (P : ℝ → Option ℕ → Option ℕ → ℝ) (m : ℕ → ℝ) (lam κ : ℝ) (L_edge : ℝ → ℝ)
        (ψ : Measure ℝ) [IsLocallyFiniteMeasure ψ]
        (K_spec : ℕ → ℕ → ℝ → ℝ)
        (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
        (V : ℕ → K),
        IsHonestAbsorbingCTMC P →
        IsIrreducibleTransient P →
        IsAlmostSurelyAbsorbed P →
        IsReversibleTransient P m →
        0 ≤ lam →
        0 < κ →
        Asymptotics.IsSlowlyVarying L_edge →
        Measurable L_edge →
        ((fun y ↦ ψ.real (Icc lam (lam + y))) ~[𝓝[>] 0] (fun y ↦ y ^ κ * L_edge (1 / y))) →
        (∀ t > 0, ∀ i j : ℕ,
          IntegrableOn (fun x ↦ Real.exp (-t * x) * K_spec i j x) (Ici lam) ψ) →
        (∀ t > 0, ∀ i j : ℕ,
          P t (some i) (some j) = m j * ∫ x in Ici lam, Real.exp (-t * x) * K_spec i j x ∂ψ) →
        (∀ (F : Finset ℕ) (a : ℕ → ℝ),
          ∀ᵐ x ∂(ψ.restrict (Ici lam)), 0 ≤ ∑ i ∈ F, ∑ j ∈ F, a i * a j * K_spec i j x) →
        (∀ y > 0, ∀ i j : ℕ, IntegrableOn (K_spec i j) (Icc lam (lam + y)) ψ) →
        (∀ i j : ℕ,
          Tendsto (fun y ↦
            Real.Gamma (κ + 1) * (∫ x in Icc lam (lam + y), K_spec i j x ∂ψ) /
              ψ.real (Icc lam (lam + y)))
            (𝓝[>] 0) (𝓝 ⟪V i, V j⟫)) →
        (∃ (w : K) (α : ℕ → ℝ), w ≠ 0 ∧ (∀ i, 0 < α i) ∧ ∀ i, V i = α i • w) →
        ∃ (L : ℝ → ℝ) (c : ℕ → ℕ → ℝ),
          HasCommonRVDecay P lam κ L c ∧ IsRankOneKernel c := rfl

/-- Characterization of `ProbabilityTheory.PollettMultiplicityOneConjecture`. -/
@[simp, grind =]
lemma pollettMultiplicityOneConjecture_iff :
    PollettMultiplicityOneConjecture ↔
      ∀ (P : ℝ → Option ℕ → Option ℕ → ℝ) (m : ℕ → ℝ) (lam κ : ℝ) (L_edge : ℝ → ℝ)
        (ψ : Measure ℝ) [IsLocallyFiniteMeasure ψ]
        (K_spec : ℕ → ℕ → ℝ → ℝ)
        (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
        (V : ℕ → K),
        IsHonestAbsorbingCTMC P →
        IsIrreducibleTransient P →
        IsAlmostSurelyAbsorbed P →
        IsReversibleTransient P m →
        0 ≤ lam →
        0 < κ →
        Asymptotics.IsSlowlyVarying L_edge →
        Measurable L_edge →
        ((fun y ↦ ψ.real (Icc lam (lam + y))) ~[𝓝[>] 0] (fun y ↦ y ^ κ * L_edge (1 / y))) →
        (∀ t > 0, ∀ i j : ℕ,
          IntegrableOn (fun x ↦ Real.exp (-t * x) * K_spec i j x) (Ici lam) ψ) →
        (∀ t > 0, ∀ i j : ℕ,
          P t (some i) (some j) = m j * ∫ x in Ici lam, Real.exp (-t * x) * K_spec i j x ∂ψ) →
        (∀ (F : Finset ℕ) (a : ℕ → ℝ),
          ∀ᵐ x ∂(ψ.restrict (Ici lam)), 0 ≤ ∑ i ∈ F, ∑ j ∈ F, a i * a j * K_spec i j x) →
        (∀ y > 0, ∀ i j : ℕ, IntegrableOn (K_spec i j) (Icc lam (lam + y)) ψ) →
        (∀ i j : ℕ,
          Tendsto (fun y ↦
            Real.Gamma (κ + 1) * (∫ x in Icc lam (lam + y), K_spec i j x ∂ψ) /
              ψ.real (Icc lam (lam + y)))
            (𝓝[>] 0) (𝓝 ⟪V i, V j⟫)) →
        (∃ (w : K) (α : ℕ → ℝ), w ≠ 0 ∧ (∀ i, 0 < α i) ∧ ∀ i, V i = α i • w) →
        ∃ (L : ℝ → ℝ) (c : ℕ → ℕ → ℝ),
          HasCommonRVDecay P lam κ L c ∧ IsRankOneKernel c := Iff.rfl

/-- Unconditional implication: `PollettGeneralMultichannelConjecture` implies
`PollettMultiplicityOneConjecture` via the Hilbert-fiber collinearity theorem
`isRankOneKernel_iff_subsingleton_or_exists_smul`. -/
theorem PollettGeneralMultichannelConjecture.pollettMultiplicityOneConjecture
    (hGen : PollettGeneralMultichannelConjecture) :
    PollettMultiplicityOneConjecture := by
  intro P m lam κ L_edge ψ _ K_spec K _ _ _ V hP hirr habs hrev hlam hκ hL hmeas hψ hint_t hrep
    hpsd hint_loc hedge hmult1
  obtain ⟨w, α, hw_ne, hα_pos, hV⟩ := hmult1
  have hlim := hGen P m lam κ L_edge ψ K_spec K V hP hirr habs hrev hlam hκ hL hmeas hψ
    hint_t hrep hpsd hint_loc hedge
  let c : ℕ → ℕ → ℝ := fun i j ↦ m j * ⟪V i, V j⟫
  have hw_pos : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr hw_ne
  have hc_pos : ∀ i j : ℕ, 0 < c i j := fun i j ↦ by
    dsimp only [c]
    rw [hV i, hV j, real_inner_smul_left, real_inner_smul_right]
    exact mul_pos (hrev.1 j) (mul_pos (hα_pos i) (mul_pos (hα_pos j) hw_pos))
  have hrank : IsRankOneKernel c := by
    refine (isRankOneKernel_iff_subsingleton_or_exists_smul hrev.1 V).mpr ⟨w, fun i ↦ ?_⟩
    exact ⟨Real.sqrt (m i) * α i, by rw [hV i, smul_smul]⟩
  refine ⟨L_edge, c, ⟨hκ, hL, hc_pos, fun i j ↦ ?_⟩, hrank⟩
  have hne : ∀ᶠ t in atTop, c i j * t ^ (-κ) * L_edge t ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with t ht hLt
    exact mul_ne_zero (mul_ne_zero (hc_pos i j).ne' (Real.rpow_pos_of_pos ht _).ne') hLt.ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hdiv := (hlim i j).div_const (c i j)
  rw [div_self (hc_pos i j).ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with t ht hLt
  have ht_pow : t ^ (-κ) = (t ^ κ)⁻¹ := Real.rpow_neg ht.le κ
  have htk_ne : t ^ κ ≠ 0 := (Real.rpow_pos_of_pos ht κ).ne'
  dsimp only [Pi.div_apply]
  rw [ht_pow]
  field_simp [htk_ne, hLt.ne', (hc_pos i j).ne']

end OpenConjectures

end ProbabilityTheory
