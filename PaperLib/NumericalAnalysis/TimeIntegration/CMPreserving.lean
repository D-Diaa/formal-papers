module

public import PaperLib.NumericalAnalysis.TimeIntegration.WSGD
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Completely Monotonicity-Preserving Discrete Fractional Time-Stepping Schemes

Reusable theory for completely monotonicity-preserving ($\mathcal{CM}$-preserving)
discrete convolution Caputo time-stepping schemes on Banach spaces, real lattices, and $L^p$
spaces. Covers the discrete convolution Caputo operator $\mathcal{D}_\tau^\alpha$ and boundary
weights $\delta_n$, the exact Abel summation identity, the $\mathcal{CM}$-preserving weight class
`NumericalAnalysis.IsCMPreservingWeights` and its tail/integral consequences, verification for the
classical L1 scheme and the Grünwald–Letnikov scheme (built on `NumericalAnalysis.grunwaldCoeff`),
discrete fractional comparison principles, and the discrete $L^s$-norm Caputo inequality.

## Main declarations

- `NumericalAnalysis.discreteCaputoDelta`, `NumericalAnalysis.discreteCaputoDelta_def`,
  `NumericalAnalysis.discreteCaputoDelta_zero`, `NumericalAnalysis.discreteCaputoDelta_succ`,
  `NumericalAnalysis.discreteCaputoDelta_one`, `NumericalAnalysis.eq_discreteCaputoDelta_sub_succ`,
  `NumericalAnalysis.discreteCaputo`, `NumericalAnalysis.discreteCaputo_def`,
  `NumericalAnalysis.discreteCaputo_zero`, `NumericalAnalysis.discreteCaputo_eq_delta_add_sum`,
  `NumericalAnalysis.discreteCaputo_add`, `NumericalAnalysis.discreteCaputo_smul`,
  `NumericalAnalysis.discreteCaputo_sub`, `NumericalAnalysis.discreteCaputo_const`,
  `NumericalAnalysis.discreteCaputo_eq_sum_delta`:
  boundary weights $\delta_n = -\sum_{k=0}^{n-1} \omega_k$, the discrete convolution Caputo
  operator $\mathcal{D}_\tau^\alpha$, linearity, and exact Abel summation-by-parts identities.
- `NumericalAnalysis.IsCMPreservingWeights`,
  `NumericalAnalysis.IsCMPreservingWeights.discreteCaputoDelta_eq_tsum_tail`,
  `NumericalAnalysis.IsCMPreservingWeights.discreteCaputoDelta_neg`,
  `NumericalAnalysis.IsCMPreservingWeights.abs_omega_eq_neg`,
  `NumericalAnalysis.IsCMPreservingWeights.abs_delta_eq_neg`,
  `NumericalAnalysis.IsCMPreservingWeights.abs_discreteCaputoDelta_eq_tsum_abs`,
  `NumericalAnalysis.IsCMPreservingWeights.sum_abs_delta_le`:
  $\mathcal{CM}$-preserving weight predicate and its core sign, tail-series, and cumulative bound
  consequences.
- `NumericalAnalysis.l1Weight`, `NumericalAnalysis.l1Weight_zero`,
  `NumericalAnalysis.l1Weight_succ`, `NumericalAnalysis.discreteCaputoDelta_l1Weight_succ`,
  `NumericalAnalysis.discreteCaputoDelta_l1Weight`, `NumericalAnalysis.hasSum_l1Weight_zero`,
  `NumericalAnalysis.isCMPreservingWeights_l1Weight`:
  the classical L1 fractional weights and verification of the $\mathcal{CM}$-preserving
  axioms via two-step mean-value estimates.
- `NumericalAnalysis.discreteCaputoDelta_grunwaldCoeff`,
  `NumericalAnalysis.grunwaldCoeff_strictMonoOn`,
  `NumericalAnalysis.abs_discreteCaputoDelta_grunwaldCoeff_bounds`,
  `NumericalAnalysis.hasSum_grunwaldCoeff_zero`,
  `NumericalAnalysis.isCMPreservingWeights_grunwaldCoeff`:
  exact boundary-weight identity, strict monotonicity, two-sided algebraic decay bounds via
  harmonic sum estimates, zero infinite sum, and verification of `IsCMPreservingWeights` for the
  Grünwald–Letnikov weights `grunwaldCoeff`.
- `NumericalAnalysis.discreteCaputo_le_of_monotone`,
  `NumericalAnalysis.discreteCaputo_comparison`,
  `NumericalAnalysis.IsCMPreservingWeights.discreteCaputo_comparison`,
  `NumericalAnalysis.norm_Lp_rpow_mul_discreteCaputo_le_integral`,
  `NumericalAnalysis.norm_Lp_rpow_mul_discreteCaputo_le_integral_of_nonneg`:
  discrete fractional comparison principles with time-dependent monotone nonlinearities, the
  discrete $L^s$-norm Caputo inequality for $s > 1$ (including its nonnegative specialization),
  and positive/negative sharpness witnesses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NumericalAnalysis

/-! ### Discrete Convolution Caputo Operator and Boundary Weights -/

section DiscreteCaputoOperator

/-- Boundary weight $\delta_n = -\sum_{k=0}^{n-1} \omega_k$ associated with convolution weights
$\omega : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def discreteCaputoDelta (ω : ℕ → ℝ) (n : ℕ) : ℝ :=
  -∑ k ∈ Finset.range n, ω k

/-- Definitional unfolding of `discreteCaputoDelta`. -/
lemma discreteCaputoDelta_def (ω : ℕ → ℝ) (n : ℕ) :
    discreteCaputoDelta ω n = -∑ k ∈ Finset.range n, ω k := rfl

/-- At $n = 0$, the boundary weight $\delta_0$ vanishes. -/
@[simp, grind =]
lemma discreteCaputoDelta_zero (ω : ℕ → ℝ) : discreteCaputoDelta ω 0 = 0 := by
  simp [discreteCaputoDelta]

/-- Recurrence for the boundary weight: $\delta_{n+1} = \delta_n - \omega_n$. -/
@[simp, grind =]
lemma discreteCaputoDelta_succ (ω : ℕ → ℝ) (n : ℕ) :
    discreteCaputoDelta ω (n + 1) = discreteCaputoDelta ω n - ω n := by
  simp [discreteCaputoDelta, Finset.sum_range_succ]; ring

/-- At $n = 1$, the boundary weight equals $\delta_1 = -\omega_0$. -/
lemma discreteCaputoDelta_one (ω : ℕ → ℝ) : discreteCaputoDelta ω 1 = -ω 0 := by
  simp [discreteCaputoDelta]

/-- Recovering convolution weights as backward differences of boundary weights:
$\omega_k = \delta_k - \delta_{k+1}$. -/
theorem eq_discreteCaputoDelta_sub_succ (ω : ℕ → ℝ) (k : ℕ) :
    ω k = discreteCaputoDelta ω k - discreteCaputoDelta ω (k + 1) := by
  rw [discreteCaputoDelta_succ]; ring

/-- Discrete convolution Caputo operator of order $\alpha$ and step size $\tau$:
$\mathcal{D}_\tau^\alpha y^n = \tau^{-\alpha} \sum_{k=0}^n \omega_k (y^{n-k} - y^0)$. -/
noncomputable def discreteCaputo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℕ → ℝ) (α τ : ℝ) (y : ℕ → E) (n : ℕ) : E :=
  (τ ^ (-α)) • ∑ k ∈ Finset.range (n + 1), ω k • (y (n - k) - y 0)

/-- Definitional unfolding of `discreteCaputo`. -/
lemma discreteCaputo_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℕ → ℝ) (α τ : ℝ) (y : ℕ → E) (n : ℕ) :
    discreteCaputo ω α τ y n =
      (τ ^ (-α)) • ∑ k ∈ Finset.range (n + 1), ω k • (y (n - k) - y 0) := rfl

/-- At $n = 0$, the discrete Caputo operator vanishes identically. -/
@[simp, grind =]
lemma discreteCaputo_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℕ → ℝ) (α τ : ℝ) (y : ℕ → E) :
    discreteCaputo ω α τ y 0 = 0 := by
  simp [discreteCaputo]

/-- Boundary-separated expansion of the discrete Caputo operator:
$\mathcal{D}_\tau^\alpha y^n = \tau^{-\alpha} (\delta_n y^0 + \sum_{k=0}^{n-1} \omega_k y^{n-k})$.
-/
theorem discreteCaputo_eq_delta_add_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℕ → ℝ) (α τ : ℝ) (y : ℕ → E) (n : ℕ) :
    discreteCaputo ω α τ y n =
      (τ ^ (-α)) • (discreteCaputoDelta ω n • y 0 +
        ∑ k ∈ Finset.range n, ω k • y (n - k)) := by
  rw [discreteCaputo_def]
  congr 1
  rw [Finset.sum_range_succ, Nat.sub_self, sub_self, smul_zero, add_zero]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, discreteCaputoDelta_def,
    neg_smul, sub_eq_add_neg, add_comm]

/-- Additivity of the discrete Caputo operator in the sequence argument. -/
theorem discreteCaputo_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℕ → ℝ) (α τ : ℝ) (y z : ℕ → E) (n : ℕ) :
    discreteCaputo ω α τ (y + z) n =
      discreteCaputo ω α τ y n + discreteCaputo ω α τ z n := by
  simp only [discreteCaputo_def, Pi.add_apply, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show y (n - k) + z (n - k) - (y 0 + z 0) =
    (y (n - k) - y 0) + (z (n - k) - z 0) by abel, smul_add]

/-- Homogeneous scalar linearity of the discrete Caputo operator in the sequence argument. -/
theorem discreteCaputo_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℕ → ℝ) (α τ c : ℝ) (y : ℕ → E) (n : ℕ) :
    discreteCaputo ω α τ (c • y) n = c • discreteCaputo ω α τ y n := by
  simp only [discreteCaputo_def, Pi.smul_apply]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_sub, smul_comm]

/-- Subtractivity of the discrete Caputo operator in the sequence argument. -/
theorem discreteCaputo_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℕ → ℝ) (α τ : ℝ) (y z : ℕ → E) (n : ℕ) :
    discreteCaputo ω α τ (y - z) n =
      discreteCaputo ω α τ y n - discreteCaputo ω α τ z n := by
  rw [sub_eq_add_neg, discreteCaputo_add, show -z = (-1 : ℝ) • z by ext k; simp,
    discreteCaputo_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Constant sequences are annihilated by the discrete Caputo operator. -/
@[simp]
theorem discreteCaputo_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℕ → ℝ) (α τ : ℝ) (c : E) (n : ℕ) :
    discreteCaputo ω α τ (fun _ ↦ c) n = 0 := by
  simp [discreteCaputo]

/-- Exact Abel summation-by-parts identity for the discrete Caputo operator:
$\mathcal{D}_\tau^\alpha y^n = \tau^{-\alpha} \sum_{k=1}^n (-\delta_k)(y^{n+1-k} - y^{n-k})$. -/
theorem discreteCaputo_eq_sum_delta {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℕ → ℝ) (α τ : ℝ) (y : ℕ → E) (n : ℕ) :
    discreteCaputo ω α τ y n =
      (τ ^ (-α)) • ∑ k ∈ Finset.Icc 1 n,
        (-discreteCaputoDelta ω k) • (y (n + 1 - k) - y (n - k)) := by
  rw [discreteCaputo_def]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, sub_self, smul_zero, add_zero]
    let D : ℕ → ℝ := fun k ↦ -discreteCaputoDelta ω k
    let z : ℕ → E := fun k ↦ y (m + 1 - k) - y 0
    have hsplit : ∀ k ∈ Finset.range (m + 1),
        ω k • (y (m + 1 - k) - y 0) = D (k + 1) • z k - D k • z k := by
      intro k _
      dsimp only [D, z]
      rw [eq_discreteCaputoDelta_sub_succ ω k,
        show discreteCaputoDelta ω k - discreteCaputoDelta ω (k + 1) =
          (-discreteCaputoDelta ω (k + 1)) - (-discreteCaputoDelta ω k) by ring, sub_smul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hD0 : D 0 • z 0 = 0 := by simp [D]
    have hzm : D (m + 1) • z (m + 1) = 0 := by simp [z]
    have hshift : ∑ k ∈ Finset.range (m + 1), D k • z k =
        ∑ k ∈ Finset.range (m + 1), D (k + 1) • z (k + 1) := by
      have h1 : ∑ k ∈ Finset.range (m + 2), D k • z k =
          ∑ k ∈ Finset.range (m + 1), D k • z k := by
        rw [Finset.sum_range_succ, hzm, add_zero]
      rw [← h1, Finset.sum_range_succ', hD0, add_zero]
    rw [hshift, ← Finset.sum_sub_distrib]
    have hsub : ∑ k ∈ Finset.range (m + 1), (D (k + 1) • z k - D (k + 1) • z (k + 1)) =
        ∑ k ∈ Finset.range (m + 1),
          D (k + 1) • (y (m + 1 + 1 - (k + 1)) - y (m + 1 - (k + 1))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_sub]
      congr 1
      dsimp only [z]
      rw [show m + 1 + 1 - (k + 1) = m + 1 - k by omega]
      abel
    rw [hsub, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k]

end DiscreteCaputoOperator

/-! ### Completely Monotonicity-Preserving Weight Class -/

section CMPreservingWeights

/-- Completely monotonicity-preserving ($\mathcal{CM}$-preserving) discrete convolution weights
of order $\alpha \in (0, 1)$. -/
structure IsCMPreservingWeights (ω : ℕ → ℝ) (α : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_lt_one : α < 1
  w0_pos : 0 < ω 0
  wk_neg : ∀ k : ℕ, 1 ≤ k → ω k < 0
  wk_strictMono : StrictMonoOn ω (Set.Ici 1)
  hasSum_zero : HasSum ω 0
  exists_bounds : ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ C₃ ≤ C₄ ∧
    ∀ n : ℕ, 1 ≤ n →
      C₃ / (n : ℝ) ^ (1 + α) ≤ |ω n| ∧ |ω n| ≤ C₄ / (n : ℝ) ^ (1 + α) ∧
      C₃ / (n : ℝ) ^ α ≤ |discreteCaputoDelta ω n| ∧
        |discreteCaputoDelta ω n| ≤ C₄ / (n : ℝ) ^ α

private lemma sum_rpow_neg_le_div {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ α)⁻¹ ≤ (N : ℝ) ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hsplit : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ α)⁻¹ =
      1 + ∑ k ∈ Finset.range (N - 1), ((((k : ℝ) + 1 : ℝ) + 1) ^ α)⁻¹ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [Nat.add_sub_cancel, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel, Finset.sum_range_succ', add_comm]
    simp only [add_zero, Nat.cast_one, Real.one_rpow, inv_one, add_right_inj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring_nf
  let f : ℝ → ℝ := fun x ↦ ((x + 1) ^ α)⁻¹
  have hanti : AntitoneOn f (Set.Icc 0 (1 * ((N - 1 : ℕ) : ℝ))) := by
    intro x hx y hy hxy
    simp only [f]
    have hx1 : 0 < x + 1 := by linarith [hx.1]
    have hy1 : 0 < y + 1 := by linarith [hy.1]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx1 α)
      (Real.rpow_le_rpow hx1.le (by linarith) hα₀.le)
  have hint := (hanti.mul_sum_le_integral_le_mul_sum zero_le_one (N - 1)).1
  simp only [one_mul] at hint
  have hint_eq : ∫ x in (0 : ℝ)..((N - 1 : ℕ) : ℝ), f x =
      ((N : ℝ) ^ (1 - α) - 1) / (1 - α) := by
    have hshift : ∫ x in (0 : ℝ)..((N - 1 : ℕ) : ℝ), f x =
        ∫ u in (1 : ℝ)..(N : ℝ), u ^ (-α) := by
      have h1 : (∫ x in (0 : ℝ)..((N - 1 : ℕ) : ℝ), ((x + 1) ^ α)⁻¹) =
          ∫ x in (0 : ℝ)..((N - 1 : ℕ) : ℝ), (x + 1) ^ (-α) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        have hx0 : 0 ≤ x := by
          rw [Set.uIcc_of_le (Nat.cast_nonneg _)] at hx
          exact hx.1
        rw [Real.rpow_neg (by linarith)]
      rw [h1, intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (-α)) 1]
      rw [zero_add, Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
    rw [hshift, _root_.integral_rpow (Or.inl (by linarith)),
      show -α + 1 = 1 - α by ring, Real.one_rpow]
  rw [hsplit]
  have hle : (1 : ℝ) + ((N : ℝ) ^ (1 - α) - 1) / (1 - α) ≤ (N : ℝ) ^ (1 - α) / (1 - α) := by
    rw [← sub_nonneg]
    have hdiff : (N : ℝ) ^ (1 - α) / (1 - α) - (1 + ((N : ℝ) ^ (1 - α) - 1) / (1 - α)) =
        α / (1 - α) := by field_simp; ring
    rw [hdiff]
    positivity
  have hint' : ∑ k ∈ Finset.range (N - 1), ((((k : ℝ) + 1 : ℝ) + 1) ^ α)⁻¹ ≤
      ∫ x in (0 : ℝ)..((N - 1 : ℕ) : ℝ), f x := by
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) hint
    dsimp only [f]
    ring_nf
    exact le_rfl
  exact (add_le_add_right (hint'.trans_eq hint_eq) 1).trans hle

/-- Cumulative bound on $| \delta_k |$ for any weight sequence satisfying an upper
decay bound $|\delta_n| \le C_4 / n^\alpha$ with $0 < \alpha < 1$. -/
theorem sum_abs_delta_le_of_bound {ω : ℕ → ℝ} {α C₄ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ n : ℕ, 1 ≤ n → |discreteCaputoDelta ω n| ≤ C₄ / (n : ℝ) ^ α)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, |discreteCaputoDelta ω k| ≤
      C₄ * (N : ℝ) ^ (1 - α) / (1 - α) := by
  have hC₄ : 0 ≤ C₄ := by
    have h1 := hbd 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, div_one] at h1
    exact (abs_nonneg _).trans h1
  calc
    ∑ k ∈ Finset.Icc 1 N, |discreteCaputoDelta ω k|
        ≤ ∑ k ∈ Finset.Icc 1 N, C₄ * ((k : ℝ) ^ α)⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [← div_eq_mul_inv]
          exact hbd k (Finset.mem_Icc.mp hk).1
    _ = C₄ * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ α)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ C₄ * ((N : ℝ) ^ (1 - α) / (1 - α)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_le_div hα₀ hα₁ hN) hC₄
    _ = C₄ * (N : ℝ) ^ (1 - α) / (1 - α) := by ring

namespace IsCMPreservingWeights

variable {ω : ℕ → ℝ} {α : ℝ} (h : IsCMPreservingWeights ω α)
include h

/-- Tail-series identity for the boundary weights: $\delta_n = \sum_{k=0}^\infty \omega_{n+k}$. -/
theorem discreteCaputoDelta_eq_tsum_tail (n : ℕ) :
    discreteCaputoDelta ω n = ∑' k, ω (n + k) := by
  have hsum := h.hasSum_zero.summable.sum_add_tsum_nat_add n
  rw [h.hasSum_zero.tsum_eq] at hsum
  have heq : -∑ k ∈ Finset.range n, ω k = ∑' k, ω (k + n) :=
    (eq_neg_of_add_eq_zero_right hsum).symm
  rw [discreteCaputoDelta_def, heq]
  exact tsum_congr fun k ↦ by rw [add_comm]

/-- For $n \ge 1$, the boundary weight $\delta_n$ is strictly negative. -/
theorem discreteCaputoDelta_neg {n : ℕ} (hn : 1 ≤ n) :
    discreteCaputoDelta ω n < 0 := by
  rw [h.discreteCaputoDelta_eq_tsum_tail n]
  have hs : Summable (fun k ↦ -ω (n + k)) := by
    have h1 := ((h.hasSum_zero.summable).comp_injective (add_left_injective n)).neg
    exact h1.congr fun k ↦ by simp [add_comm]
  have hpos : 0 < -ω (n + 0) := neg_pos.mpr (h.wk_neg (n + 0) (by omega))
  have hle := hs.le_tsum 0 fun k _ ↦ (neg_pos.mpr (h.wk_neg (n + k) (by omega))).le
  rw [tsum_neg] at hle
  linarith

/-- For $k \ge 1$, $|\omega_k| = -\omega_k$. -/
theorem abs_omega_eq_neg {k : ℕ} (hk : 1 ≤ k) : |ω k| = -ω k :=
  abs_of_neg (h.wk_neg k hk)

/-- For $n \ge 1$, $|\delta_n| = -\delta_n$. -/
theorem abs_delta_eq_neg {n : ℕ} (hn : 1 ≤ n) :
    |discreteCaputoDelta ω n| = -discreteCaputoDelta ω n :=
  abs_of_neg (h.discreteCaputoDelta_neg hn)

/-- Absolute tail-series identity for $n \ge 1$:
$|\delta_n| = \sum_{k=0}^\infty |\omega_{n+k}|$. -/
theorem abs_discreteCaputoDelta_eq_tsum_abs {n : ℕ} (hn : 1 ≤ n) :
    |discreteCaputoDelta ω n| = ∑' k, |ω (n + k)| := by
  rw [h.abs_delta_eq_neg hn, h.discreteCaputoDelta_eq_tsum_tail n, ← tsum_neg]
  exact tsum_congr fun k ↦ (h.abs_omega_eq_neg (by omega)).symm

/-- Cumulative boundary-weight bound: for $N \ge 1$ and any upper constant $C_4$ satisfying
$|\delta_n| \le C_4 / n^\alpha$, $\sum_{k=1}^N |\delta_k| \le \frac{C_4 N^{1-\alpha}}{1-\alpha}$.
-/
theorem sum_abs_delta_le {C₄ : ℝ}
    (hbd : ∀ n : ℕ, 1 ≤ n → |discreteCaputoDelta ω n| ≤ C₄ / (n : ℝ) ^ α)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, |discreteCaputoDelta ω k| ≤
      C₄ * (N : ℝ) ^ (1 - α) / (1 - α) :=
  sum_abs_delta_le_of_bound h.alpha_pos h.alpha_lt_one hbd hN

/-- Existence of a positive cumulative boundary-weight constant $C_4 > 0$ from `exists_bounds`. -/
theorem exists_sum_abs_delta_le :
    ∃ C₄ > 0, ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ Finset.Icc 1 N, |discreteCaputoDelta ω k| ≤ C₄ * (N : ℝ) ^ (1 - α) / (1 - α) := by
  obtain ⟨C₃, C₄, hC₃, hC₃₄, hbd⟩ := h.exists_bounds
  exact ⟨C₄, hC₃.trans_le hC₃₄, fun N hN ↦
    h.sum_abs_delta_le (fun n hn ↦ (hbd n hn).2.2.2) hN⟩

end IsCMPreservingWeights

end CMPreservingWeights

/-! ### Private Helpers for Zero-Sum Series and Mean-Value Bounds -/

section PrivateCMHelpers

private lemma hasSum_zero_of_nonpos_tail {ω : ℕ → ℝ} (h0 : 0 ≤ ω 0)
    (hk : ∀ k : ℕ, 1 ≤ k → ω k ≤ 0)
    (hpart : ∀ n : ℕ, 1 ≤ n → 0 ≤ ∑ k ∈ Finset.range n, ω k)
    (htend : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ω k) atTop (𝓝 0)) :
    HasSum ω 0 := by
  have hnorm : Summable (fun k ↦ ‖ω k‖) := by
    refine summable_of_sum_range_le (c := 2 * ω 0) (fun k ↦ norm_nonneg _) fun n ↦ ?_
    cases n with
    | zero => simp [h0]
    | succ m =>
      rw [Finset.sum_range_succ', Real.norm_of_nonneg h0]
      have hsub : ∑ k ∈ Finset.range m, ‖ω (k + 1)‖ =
          -∑ k ∈ Finset.range m, ω (k + 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonpos (hk (k + 1) (by omega))]
      have hsum_pos : 0 ≤ ∑ k ∈ Finset.range (m + 1), ω k := hpart (m + 1) (by omega)
      rw [Finset.sum_range_succ'] at hsum_pos
      linarith
  exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr htend

private lemma hasDerivAt_sub_rpow_one_sub {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (1 - α) - t ^ (1 - α))
      ((1 - α) * ((x + 1) ^ (-α) - x ^ (-α))) x := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (1 - α))
      ((1 - α) * (x + 1) ^ ((1 - α) - 1)) x := by
    have hadd : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := by
      simpa using (hasDerivAt_id x).fun_add (hasDerivAt_const x 1)
    have hc := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hx1.ne')).comp x hadd
    rw [mul_one] at hc
    exact hc
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - α)) ((1 - α) * x ^ ((1 - α) - 1)) x :=
    Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hx.ne')
  convert h1.sub h2 using 1
  rw [show (1 - α) - 1 = -α by ring]
  ring

end PrivateCMHelpers

/-! ### Classical L1 Fractional Weights -/

section L1Scheme

/-- Classical L1 fractional difference weights $\omega_k^{(\alpha)}$ for order $\alpha$. -/
noncomputable def l1Weight (α : ℝ) : ℕ → ℝ
  | 0 => 1 / Real.Gamma (2 - α)
  | k + 1 =>
    (((k + 2 : ℝ) ^ (1 - α) - 2 * (k + 1 : ℝ) ^ (1 - α) + (k : ℝ) ^ (1 - α)) /
      Real.Gamma (2 - α))

/-- At $k = 0$, `l1Weight α 0 = 1 / Real.Gamma (2 - α)`. -/
@[simp, grind =]
lemma l1Weight_zero (α : ℝ) : l1Weight α 0 = 1 / Real.Gamma (2 - α) := rfl

/-- At $k + 1$, `l1Weight α (k + 1)` is the second difference of $x \mapsto x^{1-\alpha}$
normalized by $\Gamma(2 - \alpha)$. -/
@[simp, grind =]
lemma l1Weight_succ (α : ℝ) (k : ℕ) :
    l1Weight α (k + 1) =
      ((k + 2 : ℝ) ^ (1 - α) - 2 * (k + 1 : ℝ) ^ (1 - α) + (k : ℝ) ^ (1 - α)) /
        Real.Gamma (2 - α) := rfl

/-- Exact boundary-weight formula for the L1 scheme at index $n + 1$ when $\alpha < 1$. -/
theorem discreteCaputoDelta_l1Weight_succ {α : ℝ} (hα : α < 1) (n : ℕ) :
    discreteCaputoDelta (l1Weight α) (n + 1) =
      ((n : ℝ) ^ (1 - α) - ((n : ℝ) + 1) ^ (1 - α)) / Real.Gamma (2 - α) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne'
  induction n with
  | zero =>
    simp [Real.zero_rpow h1α, neg_div]
  | succ n ih =>
    rw [discreteCaputoDelta_succ, ih, l1Weight_succ]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    ring

/-- Exact boundary-weight formula for the L1 scheme for all $n \ge 1$ when $\alpha < 1$. -/
theorem discreteCaputoDelta_l1Weight {α : ℝ} (hα : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    discreteCaputoDelta (l1Weight α) n =
      (((n : ℝ) - 1) ^ (1 - α) - (n : ℝ) ^ (1 - α)) / Real.Gamma (2 - α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.cast_add, Nat.cast_one] using discreteCaputoDelta_l1Weight_succ hα m

private lemma l1Weight_neg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {k : ℕ} (hk : 1 ≤ k) :
    l1Weight α k < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  rw [l1Weight_succ]
  refine div_neg_of_neg_of_pos ?_ hG
  have hconc := Real.strictConcaveOn_rpow (p := 1 - α) (by linarith) (by linarith)
  have hm0 : (m : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg m
  have hm2 : (m : ℝ) + 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hne : (m : ℝ) ≠ (m : ℝ) + 2 := by linarith
  have hlt := hconc.2 hm0 hm2 hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  rw [show (1 / 2 : ℝ) * (m : ℝ) + 1 / 2 * ((m : ℝ) + 2) = (m : ℝ) + 1 by ring] at hlt
  linarith

private lemma l1Weight_strictMonoOn {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    StrictMonoOn (l1Weight α) (Set.Ici 1) := by
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  let h : ℝ → ℝ := fun x ↦ (x + 2) ^ (1 - α) - 2 * (x + 1) ^ (1 - α) + x ^ (1 - α)
  have hcont : ContinuousOn h (Set.Ici 0) := by
    have hc : Continuous h := by
      refine (((continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)).sub
        (continuous_const.mul ((continuous_id.add continuous_const).rpow_const fun _ ↦
          Or.inr (by linarith)))).add
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
    exact hc.continuousOn
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt h
        ((1 - α) * (((x + 2) ^ (-α) - (x + 1) ^ (-α)) - ((x + 1) ^ (-α) - x ^ (-α))))
        (interior (Set.Ici (0 : ℝ))) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hx1 : 0 < x + 1 := by linarith
    have h1 := hasDerivAt_sub_rpow_one_sub (α := α) hx1
    have h2 := hasDerivAt_sub_rpow_one_sub (α := α) hx0
    have h1' : HasDerivAt (fun t : ℝ ↦ (t + 2) ^ (1 - α) - (t + 1) ^ (1 - α))
        ((1 - α) * ((x + 2) ^ (-α) - (x + 1) ^ (-α))) x := by
      have hadd : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := by
        simpa using (hasDerivAt_id x).fun_add (hasDerivAt_const x 1)
      convert h1.comp x hadd using 1
      · ext t
        dsimp only [Function.comp_apply]
        rw [show t + 1 + 1 = t + 2 by ring]
      · rw [show x + 1 + 1 = x + 2 by ring]
        ring
    have hfun : h = fun t : ℝ ↦
        ((t + 2) ^ (1 - α) - (t + 1) ^ (1 - α)) - ((t + 1) ^ (1 - α) - t ^ (1 - α)) := by
      ext t; dsimp only [h]; ring
    rw [hfun]
    convert (h1'.sub h2).hasDerivWithinAt using 1
    ring
  have hpos : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      0 < (1 - α) * (((x + 2) ^ (-α) - (x + 1) ^ (-α)) - ((x + 1) ^ (-α) - x ^ (-α))) := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hdiff : DifferentiableOn ℝ (fun u : ℝ ↦ u ^ (-α)) (Set.Icc x (x + 2)) := by
      intro u hu
      exact (Real.hasDerivAt_rpow_const (p := -α)
        (Or.inl (hx0.trans_le hu.1).ne')).differentiableAt.differentiableWithinAt
    have hd_at : ∀ u ∈ Set.Ioo x (x + 2),
        HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * u ^ (-α - 1)) u := by
      intro u hu
      exact Real.hasDerivAt_rpow_const (p := -α) (Or.inl (hx0.trans hu.1).ne')
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-α))
      (fun u ↦ -α * u ^ (-α - 1)) (by linarith : x < x + 1)
      ((hdiff.mono (Set.Icc_subset_Icc_right (by linarith))).continuousOn)
      fun u hu ↦ hd_at u ⟨hu.1, hu.2.trans (by linarith)⟩
    obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-α))
      (fun u ↦ -α * u ^ (-α - 1)) (by linarith : x + 1 < x + 2)
      ((hdiff.mono (Set.Icc_subset_Icc_left (by linarith))).continuousOn)
      fun u hu ↦ hd_at u ⟨(by linarith [hu.1] : x < u), hu.2⟩
    rw [show x + 1 - x = 1 by ring, div_one] at hξeq
    rw [show x + 2 - (x + 1) = 1 by ring, div_one] at hηeq
    have hξη : ξ < η := hξ.2.trans hη.1
    have hξ_pos : 0 < ξ := hx0.trans hξ.1
    have hη_pos : 0 < η := hx0.trans (by linarith [hη.1])
    have hpow_lt : ξ ^ (1 + α) < η ^ (1 + α) :=
      Real.rpow_lt_rpow hξ_pos.le hξη (by linarith)
    have hinv_lt : η ^ (-α - 1) < ξ ^ (-α - 1) := by
      rw [show (-α - 1 : ℝ) = -(1 + α) by ring, Real.rpow_neg hη_pos.le,
        Real.rpow_neg hξ_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hξ_pos _) hpow_lt
    have hneg_lt : -α * ξ ^ (-α - 1) < -α * η ^ (-α - 1) :=
      mul_lt_mul_of_neg_left hinv_lt (neg_neg_of_pos hα₀)
    have h_inner : 0 < ((x + 2) ^ (-α) - (x + 1) ^ (-α)) - ((x + 1) ^ (-α) - x ^ (-α)) := by
      linarith
    exact mul_pos (by linarith) h_inner
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hcont hderiv hpos
  intro j hj k hk hjk
  rw [Set.mem_Ici] at hj hk
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [l1Weight_succ, l1Weight_succ]
  refine div_lt_div_of_pos_right ?_ hG
  exact hmono (Nat.cast_nonneg j') (Nat.cast_nonneg k')
    (Nat.cast_lt.mpr (by omega))

private lemma l1Weight_bounds {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ C₃ ≤ C₄ ∧
      ∀ n : ℕ, 1 ≤ n →
        C₃ / (n : ℝ) ^ (1 + α) ≤ |l1Weight α n| ∧ |l1Weight α n| ≤ C₄ / (n : ℝ) ^ (1 + α) ∧
        C₃ / (n : ℝ) ^ α ≤ |discreteCaputoDelta (l1Weight α) n| ∧
          |discreteCaputoDelta (l1Weight α) n| ≤ C₄ / (n : ℝ) ^ α := by
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h2pow : (2 : ℝ) ^ (1 - α) < 2 := by
    calc
      (2 : ℝ) ^ (1 - α) < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (by linarith)
      _ = 2 := Real.rpow_one 2
  let C₃ : ℝ := min ((2 - (2 : ℝ) ^ (1 - α)) / Real.Gamma (2 - α))
    (α * (1 - α) / (4 * Real.Gamma (2 - α)))
  let C₄ : ℝ := 4 / Real.Gamma (2 - α)
  have hC₃_pos : 0 < C₃ := by
    refine lt_min (div_pos (by linarith) hG) (div_pos (mul_pos hα₀ (by linarith)) (by positivity))
  have hC₃_le1 : C₃ ≤ α * (1 - α) / (4 * Real.Gamma (2 - α)) := min_le_right _ _
  have hC₃_le2 : C₃ ≤ (1 - α) / Real.Gamma (2 - α) := by
    refine hC₃_le1.trans ?_
    rw [show α * (1 - α) / (4 * Real.Gamma (2 - α)) =
      (α * (1 - α) / 4) / Real.Gamma (2 - α) by ring]
    refine div_le_div_of_nonneg_right ?_ hG.le
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hC₃₄ : C₃ ≤ C₄ := by
    refine hC₃_le2.trans (div_le_div_of_nonneg_right (by linarith) hG.le)
  refine ⟨C₃, C₄, hC₃_pos, hC₃₄, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_eq : |discreteCaputoDelta (l1Weight α) n| =
      ((n : ℝ) ^ (1 - α) - ((n : ℝ) - 1) ^ (1 - α)) / Real.Gamma (2 - α) := by
    rw [discreteCaputoDelta_l1Weight hα₁ hn]
    have hle : ((n : ℝ) - 1) ^ (1 - α) ≤ (n : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow (sub_nonneg.mpr (by exact_mod_cast hn)) (by linarith) (by linarith)
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hG.le), ← neg_div,
      neg_sub]
  have hδ_bounds : C₃ / (n : ℝ) ^ α ≤ |discreteCaputoDelta (l1Weight α) n| ∧
      |discreteCaputoDelta (l1Weight α) n| ≤ C₄ / (n : ℝ) ^ α := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.ne'
      simp only [hδ_eq, Nat.cast_one, sub_self, Real.zero_rpow h1α, Real.one_rpow, sub_zero,
        div_one]
      exact ⟨hC₃_le2.trans (div_le_div_of_nonneg_right (by linarith) hG.le),
        div_le_div_of_nonneg_right (by norm_num) hG.le⟩
    · have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Set.Icc ((n : ℝ) - 1) n) :=
        (Real.continuous_rpow_const (by linarith)).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo ((n : ℝ) - 1) n,
          HasDerivAt (fun u : ℝ ↦ u ^ (1 - α)) ((1 - α) * t ^ (-α)) t := by
        intro t ht
        convert Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (hn1_pos.trans ht.1).ne') using 1
        rw [show 1 - α - 1 = -α by ring]
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (1 - α))
        (fun t ↦ (1 - α) * t ^ (-α)) (by linarith : (n : ℝ) - 1 < n) hcont hderiv
      rw [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, div_one] at hξeq
      have hξ_pos : 0 < ξ := hn1_pos.trans hξ.1
      have hξ_lo : (n : ℝ) ^ (-α) ≤ ξ ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
      have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hξ_hi : ξ ^ (-α) ≤ ((n : ℝ) / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hn_half.trans hξ.1.le) (by linarith)
      have h2α : (2 : ℝ) ^ α ≤ 2 := by
        calc
          (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hα₁.le
          _ = 2 := Real.rpow_one 2
      have hhalf_eq : ((n : ℝ) / 2) ^ (-α) = (2 : ℝ) ^ α / (n : ℝ) ^ α := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow hn_pos.le (by positivity), inv_div]
      rw [hδ_eq, ← hξeq]
      constructor
      · calc
          C₃ / (n : ℝ) ^ α ≤ ((1 - α) / Real.Gamma (2 - α)) / (n : ℝ) ^ α :=
                div_le_div_of_nonneg_right hC₃_le2 (Real.rpow_nonneg hn_pos.le _)
          _ = ((1 - α) * (n : ℝ) ^ (-α)) / Real.Gamma (2 - α) := by
                rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
          _ ≤ (1 - α) * ξ ^ (-α) / Real.Gamma (2 - α) := by
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hξ_lo (by linarith)) hG.le
      · calc
          (1 - α) * ξ ^ (-α) / Real.Gamma (2 - α)
              ≤ (1 - α) * ((2 : ℝ) ^ α / (n : ℝ) ^ α) / Real.Gamma (2 - α) := by
                refine div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hξ_hi.trans_eq hhalf_eq) (by linarith)) hG.le
          _ ≤ (1 * (2 / (n : ℝ) ^ α)) / Real.Gamma (2 - α) := by
                refine div_le_div_of_nonneg_right ?_ hG.le
                exact mul_le_mul (by linarith)
                  (div_le_div_of_nonneg_right h2α (Real.rpow_nonneg hn_pos.le _))
                  (by positivity) zero_le_one
          _ ≤ C₄ / (n : ℝ) ^ α := by
                rw [show (1 : ℝ) * (2 / (n : ℝ) ^ α) / Real.Gamma (2 - α) =
                  (2 / Real.Gamma (2 - α)) / (n : ℝ) ^ α by ring]
                exact div_le_div_of_nonneg_right
                  (div_le_div_of_nonneg_right (by norm_num) hG.le)
                  (Real.rpow_nonneg hn_pos.le _)
  have hw_bounds : C₃ / (n : ℝ) ^ (1 + α) ≤ |l1Weight α n| ∧
      |l1Weight α n| ≤ C₄ / (n : ℝ) ^ (1 + α) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [abs_of_neg (l1Weight_neg hα₀ hα₁ hn), l1Weight_succ, ← neg_div]
    rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk_pos
    · have hk0' : k = 0 := hk0.symm
      subst hk0'
      have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.ne'
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow, mul_one,
        Real.zero_rpow h1α, add_zero, div_one]
      have heq : -((2 : ℝ) ^ (1 - α) - 2) / Real.Gamma (2 - α) =
          (2 - (2 : ℝ) ^ (1 - α)) / Real.Gamma (2 - α) := by ring
      rw [heq]
      have h2pow_ge : 1 ≤ (2 : ℝ) ^ (1 - α) := Real.one_le_rpow one_le_two (by linarith)
      exact ⟨min_le_left _ _, div_le_div_of_nonneg_right (by linarith) hG.le⟩
    · have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      let g : ℝ → ℝ := fun t ↦ (t + 1) ^ (1 - α) - t ^ (1 - α)
      have hg_cont : ContinuousOn g (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        ((Real.continuous_rpow_const (by linarith)).comp (continuous_id.add continuous_const) |>.sub
          (Real.continuous_rpow_const (by linarith))).continuousOn
      have hg_deriv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
          HasDerivAt g ((1 - α) * ((t + 1) ^ (-α) - t ^ (-α))) t := fun t ht ↦
        hasDerivAt_sub_rpow_one_sub (by linarith [ht.1])
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g
        (fun t ↦ (1 - α) * ((t + 1) ^ (-α) - t ^ (-α))) (by linarith) hg_cont hg_deriv
      rw [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, div_one] at hξeq
      have hξ_pos : 0 < ξ := by linarith [hξ.1]
      have hφ_cont : ContinuousOn (fun u : ℝ ↦ u ^ (-α)) (Set.Icc ξ (ξ + 1)) := by
        intro u hu
        exact (Real.continuousAt_rpow_const u (-α)
          (Or.inl (hξ_pos.trans_le hu.1).ne')).continuousWithinAt
      have hφ_deriv : ∀ u ∈ Set.Ioo ξ (ξ + 1),
          HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * u ^ (-α - 1)) u := fun u hu ↦
        Real.hasDerivAt_rpow_const (p := -α) (Or.inl (hξ_pos.trans hu.1).ne')
      obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-α))
        (fun u ↦ -α * u ^ (-α - 1)) (by linarith) hφ_cont hφ_deriv
      rw [add_sub_cancel_left, div_one] at hηeq
      have hη_pos : 0 < η := hξ_pos.trans hη.1
      have hnum_eq' : -((k + 2 : ℝ) ^ (1 - α) - 2 * (k + 1 : ℝ) ^ (1 - α) + (k : ℝ) ^ (1 - α)) =
          α * (1 - α) * η ^ (-(1 + α)) := by
        have hsub : -((k + 2 : ℝ) ^ (1 - α) - 2 * (k + 1 : ℝ) ^ (1 - α) + (k : ℝ) ^ (1 - α)) =
            -(g (k + 1) - g k) := by
          dsimp only [g]
          rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
          ring
        have hpow_neg : -( -α * η ^ (-α - 1)) = α * η ^ (-(1 + α)) := by
          rw [show (-α - 1 : ℝ) = -(1 + α) by ring]
          ring
        rw [hsub, ← hξeq, show -((1 - α) * ((ξ + 1) ^ (-α) - ξ ^ (-α))) =
          (1 - α) * -((ξ + 1) ^ (-α) - ξ ^ (-α)) by ring, ← hηeq, hpow_neg]
        ring
      rw [hnum_eq']
      have hn_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hη_lo : ((k : ℝ) + 1) / 2 ≤ η := by
        have : (k : ℝ) < η := hξ.1.trans hη.1
        linarith
      have hη_hi : η ≤ 2 * ((k : ℝ) + 1) := by
        have : η < (k : ℝ) + 2 := by linarith [hη.2, hξ.2]
        linarith
      have h2_1α : (2 : ℝ) ^ (1 + α) ≤ 4 := by
        calc
          (2 : ℝ) ^ (1 + α) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 4 := by norm_num
      constructor
      · have hη_pow : (2 * ((k + 1 : ℕ) : ℝ)) ^ (-(1 + α)) ≤ η ^ (-(1 + α)) :=
          Real.rpow_le_rpow_of_nonpos hη_pos (by rw [hn_eq]; exact hη_hi) (by linarith)
        have hη_pow' : (1 / 4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (1 + α) ≤ η ^ (-(1 + α)) := by
          refine le_trans ?_ hη_pow
          rw [Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity),
            mul_inv, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (one_div (4 : ℝ) ▸ inv_anti₀ (by positivity) h2_1α)
            (Real.rpow_nonneg (by positivity) _)
        calc
          C₃ / ((k + 1 : ℕ) : ℝ) ^ (1 + α)
              ≤ (α * (1 - α) / (4 * Real.Gamma (2 - α))) / ((k + 1 : ℕ) : ℝ) ^ (1 + α) :=
                div_le_div_of_nonneg_right hC₃_le1 (Real.rpow_nonneg (by positivity) _)
          _ = α * (1 - α) * ((1 / 4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (1 + α)) /
                Real.Gamma (2 - α) := by ring
          _ ≤ α * (1 - α) * η ^ (-(1 + α)) / Real.Gamma (2 - α) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hη_pow' (mul_nonneg hα₀.le (by linarith))) hG.le
      · have hη_pow : η ^ (-(1 + α)) ≤ (((k + 1 : ℕ) : ℝ) / 2) ^ (-(1 + α)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [hn_eq]; exact hη_lo) (by linarith)
        have hη_pow' : η ^ (-(1 + α)) ≤ 4 / ((k + 1 : ℕ) : ℝ) ^ (1 + α) := by
          refine hη_pow.trans ?_
          rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity),
            inv_div]
          exact div_le_div_of_nonneg_right h2_1α (Real.rpow_nonneg (by positivity) _)
        have hα1α : α * (1 - α) ≤ 1 := by nlinarith
        calc
          α * (1 - α) * η ^ (-(1 + α)) / Real.Gamma (2 - α)
              ≤ 1 * (4 / ((k + 1 : ℕ) : ℝ) ^ (1 + α)) / Real.Gamma (2 - α) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul hα1α hη_pow' (Real.rpow_nonneg hη_pos.le _) zero_le_one) hG.le
          _ = C₄ / ((k + 1 : ℕ) : ℝ) ^ (1 + α) := by simp only [C₄]; ring
  exact ⟨hw_bounds.1, hw_bounds.2, hδ_bounds.1, hδ_bounds.2⟩

/-- For $\alpha \in (0, 1)$, the L1 fractional weights sum to $0$. -/
theorem hasSum_l1Weight_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    HasSum (l1Weight α) 0 := by
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨_, C₄, hC₄_pos, _, hbd⟩ := l1Weight_bounds hα₀ hα₁
  refine hasSum_zero_of_nonpos_tail (div_pos one_pos hG).le
    (fun k hk ↦ (l1Weight_neg hα₀ hα₁ hk).le) (fun n hn ↦ ?_) ?_
  · rw [show ∑ k ∈ Finset.range n, l1Weight α k = -discreteCaputoDelta (l1Weight α) n by
      rw [discreteCaputoDelta_def, neg_neg], discreteCaputoDelta_l1Weight hα₁ hn]
    have hle : ((n : ℝ) - 1) ^ (1 - α) ≤ (n : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow (sub_nonneg.mpr (by exact_mod_cast hn)) (by linarith) (by linarith)
    rw [← neg_div, neg_sub]
    exact div_nonneg (sub_nonneg.mpr hle) hG.le
  · have hlim : Tendsto (fun n : ℕ ↦ C₄ / (n : ℝ) ^ α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop hα₀).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, show ∑ k ∈ Finset.range n, l1Weight α k =
      -discreteCaputoDelta (l1Weight α) n by rw [discreteCaputoDelta_def, neg_neg], abs_neg]
    exact (hbd n hn).2.2.2

/-- For every $\alpha \in (0, 1)$, the L1 weights satisfy `IsCMPreservingWeights`. -/
theorem isCMPreservingWeights_l1Weight {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsCMPreservingWeights (l1Weight α) α where
  alpha_pos := hα₀
  alpha_lt_one := hα₁
  w0_pos := div_pos one_pos (Real.Gamma_pos_of_pos (by linarith))
  wk_neg _ hk := l1Weight_neg hα₀ hα₁ hk
  wk_strictMono := l1Weight_strictMonoOn hα₀ hα₁
  hasSum_zero := hasSum_l1Weight_zero hα₀ hα₁
  exists_bounds := l1Weight_bounds hα₀ hα₁

end L1Scheme

/-! ### Grünwald–Letnikov Weights -/

section GrunwaldScheme

/-- Exact boundary-weight identity for the Grünwald–Letnikov coefficients when $\alpha \ne 0$:
$\delta_n = \frac{n}{\alpha} g_n^{(\alpha)}$. -/
theorem discreteCaputoDelta_grunwaldCoeff {α : ℝ} (hα : α ≠ 0) (n : ℕ) :
    discreteCaputoDelta (grunwaldCoeff α) n = (n : ℝ) / α * grunwaldCoeff α n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [discreteCaputoDelta_succ, ih, grunwaldCoeff_succ]
    have hn1 : (n : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp
    ring

/-- Strict monotonicity of the negative-tail Grünwald coefficients on $[1, \infty)$ for
$\alpha \in (0, 1)$. -/
theorem grunwaldCoeff_strictMonoOn {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    StrictMonoOn (grunwaldCoeff α) (Set.Ici 1) := by
  have hstep : ∀ j : ℕ, 1 ≤ j → grunwaldCoeff α j < grunwaldCoeff α (j + 1) := by
    intro j hj
    have hneg : grunwaldCoeff α j < 0 := grunwaldCoeff_neg_of_pos hα₀ hα₁ hj
    have hfac : 1 - (α + 1) / ((j : ℝ) + 1) < 1 := by
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := Nat.cast_add_one_pos j
      linarith [div_pos (by linarith : 0 < α + 1) hj1]
    rw [grunwaldCoeff_succ]
    nlinarith
  intro j hj k hk hjk
  rw [Set.mem_Ici] at hj hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  induction d with
  | zero => exact hstep j hj
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hstep (j + d + 1) (by omega)
    rw [show j + (d + 1) + 1 = j + d + 1 + 1 by omega]
    exact h1.trans h2

private lemma abs_discreteCaputoDelta_grunwaldCoeff_eq_prod {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    |discreteCaputoDelta (grunwaldCoeff α) n| =
      ∏ j ∈ Finset.Ico 1 n, (1 - α / (j : ℝ)) := by
  have hneg : ∀ m : ℕ, 1 ≤ m → discreteCaputoDelta (grunwaldCoeff α) m < 0 := by
    intro m hm
    rw [discreteCaputoDelta_grunwaldCoeff hα₀.ne' m]
    exact mul_neg_of_pos_of_neg (div_pos (Nat.cast_pos.mpr hm) hα₀)
      (grunwaldCoeff_neg_of_pos hα₀ hα₁ hm)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have ih' := ih hm1
    rw [Finset.prod_Ico_succ_top hm1, ← ih', abs_of_neg (hneg (m + 1) hm1),
      abs_of_neg (hneg (m + 2) (by omega)), discreteCaputoDelta_grunwaldCoeff hα₀.ne' (m + 2),
      discreteCaputoDelta_grunwaldCoeff hα₀.ne' (m + 1), grunwaldCoeff_succ]
    push_cast
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

/-- Two-sided algebraic decay bounds for the Grünwald–Letnikov boundary weights:
$(1 - \alpha) e^{-\alpha} / n^\alpha \le |\delta_n| \le 1 / n^\alpha$ for all $n \ge 1$. -/
theorem abs_discreteCaputoDelta_grunwaldCoeff_bounds {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 - α) * Real.exp (-α) / (n : ℝ) ^ α ≤ |discreteCaputoDelta (grunwaldCoeff α) n| ∧
      |discreteCaputoDelta (grunwaldCoeff α) n| ≤ 1 / (n : ℝ) ^ α := by
  rw [abs_discreteCaputoDelta_grunwaldCoeff_eq_prod hα₀ hα₁ hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhi : ∏ j ∈ Finset.Ico 1 n, (1 - α / (j : ℝ)) ≤ 1 / (n : ℝ) ^ α := by
    have hfac : ∀ j ∈ Finset.Ico 1 n, 0 ≤ 1 - α / (j : ℝ) := fun j hj ↦ by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have hle : ∏ j ∈ Finset.Ico 1 n, (1 - α / (j : ℝ)) ≤
        ∏ j ∈ Finset.Ico 1 n, Real.exp (-α / (j : ℝ)) := by
      refine Finset.prod_le_prod₀ hfac fun j _ ↦ ?_
      rw [show 1 - α / (j : ℝ) = -α / (j : ℝ) + 1 by ring]
      exact Real.add_one_le_exp (-α / (j : ℝ))
    have hexp_eq : ∏ j ∈ Finset.Ico 1 n, Real.exp (-α / (j : ℝ)) =
        Real.exp (-α * ∑ j ∈ Finset.Ico 1 n, (j : ℝ)⁻¹) := by
      rw [← Real.exp_sum, Finset.mul_sum]
      simp_rw [div_eq_mul_inv]
    have hharm : Real.log (n : ℝ) ≤ ∑ j ∈ Finset.Ico 1 n, (j : ℝ)⁻¹ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hlog := log_add_one_le_harmonic m
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hlog
      simpa only [Rat.cast_inv, Rat.cast_natCast, Finset.Ico_add_one_right_eq_Icc,
        Nat.cast_add, Nat.cast_one] using hlog
    have hexp_bound : Real.exp (-α * ∑ j ∈ Finset.Ico 1 n, (j : ℝ)⁻¹) ≤
        Real.exp (-α * Real.log (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonpos_left hharm (neg_nonpos.mpr hα₀.le)
    have hrpow_eq : Real.exp (-α * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ α := by
      rw [Real.rpow_def_of_pos hn_pos, one_div, ← Real.exp_neg]
      ring_nf
    exact hle.trans (hexp_eq.symm ▸ hexp_bound.trans_eq hrpow_eq)
  have hlo : (1 - α) * Real.exp (-α) / (n : ℝ) ^ α ≤
      ∏ j ∈ Finset.Ico 1 n, (1 - α / (j : ℝ)) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_one, Real.one_rpow, div_one]
      have hexp : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    · have hsplit : ∏ j ∈ Finset.Ico 1 n, (1 - α / (j : ℝ)) =
          (1 - α) * ∏ j ∈ Finset.Ico 2 n, (1 - α / (j : ℝ)) := by
        rw [Finset.prod_eq_prod_Ico_succ_bot hn2]
        simp
      have hfac_lo : ∀ j ∈ Finset.Ico 2 n,
          Real.exp (-α / ((j : ℝ) - 1)) ≤ 1 - α / (j : ℝ) := by
        intro j hj
        have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
        have hjα_pos : (0 : ℝ) < (j : ℝ) - α := by linarith
        have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
        have h1α_pos : 0 < 1 - α / (j : ℝ) := by rw [sub_pos, div_lt_one hj_pos]; linarith
        have hinv_le : (1 - α / (j : ℝ))⁻¹ ≤ Real.exp (α / ((j : ℝ) - 1)) := by
          calc
            (1 - α / (j : ℝ))⁻¹ = α / ((j : ℝ) - α) + 1 := by field_simp; ring
            _ ≤ α / ((j : ℝ) - 1) + 1 := by gcongr
            _ ≤ Real.exp (α / ((j : ℝ) - 1)) := Real.add_one_le_exp _
        rw [neg_div, Real.exp_neg]
        exact inv_le_of_inv_le₀ h1α_pos hinv_le
      have hprod_lo : ∏ j ∈ Finset.Ico 2 n, Real.exp (-α / ((j : ℝ) - 1)) ≤
          ∏ j ∈ Finset.Ico 2 n, (1 - α / (j : ℝ)) :=
        Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) hfac_lo
      have hexp_eq : ∏ j ∈ Finset.Ico 2 n, Real.exp (-α / ((j : ℝ) - 1)) =
          Real.exp (-α * ∑ j ∈ Finset.Ico 1 (n - 1), (j : ℝ)⁻¹) := by
        rw [← Real.exp_sum, Finset.mul_sum, show Finset.Ico 2 n = Finset.Ico (1 + 1) ((n - 1) + 1)
          by congr 1; omega, ← Finset.sum_Ico_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
      have hharm : ∑ j ∈ Finset.Ico 1 (n - 1), (j : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
        have hle := harmonic_le_one_add_log m
        rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hle
        simp only [Rat.cast_inv, Rat.cast_natCast] at hle ⊢
        rw [show m + Nat.succ 1 - 1 = m + 1 by omega, Finset.Ico_add_one_right_eq_Icc]
        refine hle.trans (add_le_add le_rfl ?_)
        rcases eq_or_ne m 0 with rfl | hm0
        · simp only [CharP.cast_eq_zero, Real.log_zero, Nat.succ_eq_add_one, Nat.reduceAdd,
            zero_add, Nat.cast_ofNat]
          exact Real.log_nonneg (by norm_num)
        · exact Real.log_le_log (by positivity) (by norm_cast; omega)
      have hexp_bound : Real.exp (-α * (1 + Real.log (n : ℝ))) ≤
          Real.exp (-α * ∑ j ∈ Finset.Ico 1 (n - 1), (j : ℝ)⁻¹) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hharm (neg_nonpos.mpr hα₀.le))
      have hpow_eq : Real.exp (-α * (1 + Real.log (n : ℝ))) = Real.exp (-α) / (n : ℝ) ^ α := by
        rw [mul_add, mul_one, Real.exp_add, Real.rpow_def_of_pos hn_pos, div_eq_mul_inv,
          ← Real.exp_neg]
        congr 2
        ring
      rw [hsplit]
      calc
        (1 - α) * Real.exp (-α) / (n : ℝ) ^ α =
            (1 - α) * (Real.exp (-α) / (n : ℝ) ^ α) := by ring
        _ ≤ (1 - α) * ∏ j ∈ Finset.Ico 2 n, (1 - α / (j : ℝ)) :=
            mul_le_mul_of_nonneg_left
              ((hpow_eq.symm ▸ hexp_bound).trans (hexp_eq.symm ▸ hprod_lo)) (by linarith)
  exact ⟨hlo, hhi⟩

/-- For $\alpha \in (0, 1)$, the Grünwald–Letnikov weights sum to $0$. -/
theorem hasSum_grunwaldCoeff_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    HasSum (grunwaldCoeff α) 0 := by
  refine hasSum_zero_of_nonpos_tail (by simp)
    (fun k hk ↦ (grunwaldCoeff_neg_of_pos hα₀ hα₁ hk).le) (fun n hn ↦ ?_) ?_
  · rw [show ∑ k ∈ Finset.range n, grunwaldCoeff α k =
      -discreteCaputoDelta (grunwaldCoeff α) n by rw [discreteCaputoDelta_def, neg_neg],
      discreteCaputoDelta_grunwaldCoeff hα₀.ne' n]
    have hneg := grunwaldCoeff_neg_of_pos hα₀ hα₁ hn
    have hpos : 0 < (n : ℝ) / α := div_pos (Nat.cast_pos.mpr hn) hα₀
    nlinarith
  · have hlim : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop hα₀).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, show ∑ k ∈ Finset.range n, grunwaldCoeff α k =
      -discreteCaputoDelta (grunwaldCoeff α) n by rw [discreteCaputoDelta_def, neg_neg], abs_neg]
    exact (abs_discreteCaputoDelta_grunwaldCoeff_bounds hα₀ hα₁ hn).2

/-- For every $\alpha \in (0, 1)$, the Grünwald–Letnikov coefficients satisfy
`IsCMPreservingWeights`. -/
theorem isCMPreservingWeights_grunwaldCoeff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsCMPreservingWeights (grunwaldCoeff α) α where
  alpha_pos := hα₀
  alpha_lt_one := hα₁
  w0_pos := by simp
  wk_neg _ hk := grunwaldCoeff_neg_of_pos hα₀ hα₁ hk
  wk_strictMono := grunwaldCoeff_strictMonoOn hα₀ hα₁
  hasSum_zero := hasSum_grunwaldCoeff_zero hα₀ hα₁
  exists_bounds := by
    let C₃ : ℝ := α * (1 - α) * Real.exp (-α)
    have hC₃_pos : 0 < C₃ := mul_pos (mul_pos hα₀ (by linarith)) (Real.exp_pos _)
    have hexp_le : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hC₃_le : C₃ ≤ (1 - α) * Real.exp (-α) := by
      dsimp only [C₃]
      nlinarith [Real.exp_pos (-α)]
    have hC₃_le1 : C₃ ≤ 1 := hC₃_le.trans (by nlinarith)
    refine ⟨C₃, 1, hC₃_pos, hC₃_le1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨hδ_lo, hδ_hi⟩ := abs_discreteCaputoDelta_grunwaldCoeff_bounds hα₀ hα₁ hn
    have hg_eq : |grunwaldCoeff α n| = α / (n : ℝ) * |discreteCaputoDelta (grunwaldCoeff α) n| := by
      rw [discreteCaputoDelta_grunwaldCoeff hα₀.ne' n, abs_mul, abs_div,
        abs_of_pos hn_pos, abs_of_pos hα₀]
      field_simp
    have hpow_mul : (n : ℝ) ^ (1 + α) = (n : ℝ) * (n : ℝ) ^ α := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    refine ⟨?_, ?_, ?_, hδ_hi⟩
    · rw [hg_eq, hpow_mul]
      calc
        C₃ / ((n : ℝ) * (n : ℝ) ^ α) =
            (α / (n : ℝ)) * ((1 - α) * Real.exp (-α) / (n : ℝ) ^ α) := by
              dsimp only [C₃]; ring
        _ ≤ α / (n : ℝ) * |discreteCaputoDelta (grunwaldCoeff α) n| :=
            mul_le_mul_of_nonneg_left hδ_lo (div_nonneg hα₀.le hn_pos.le)
    · rw [hg_eq, hpow_mul]
      calc
        α / (n : ℝ) * |discreteCaputoDelta (grunwaldCoeff α) n| ≤
            α / (n : ℝ) * (1 / (n : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left hδ_hi (div_nonneg hα₀.le hn_pos.le)
        _ = α / ((n : ℝ) * (n : ℝ) ^ α) := by ring
        _ ≤ 1 / ((n : ℝ) * (n : ℝ) ^ α) :=
            div_le_div_of_nonneg_right hα₁.le (by positivity)
    · exact (div_le_div_of_nonneg_right hC₃_le (Real.rpow_nonneg hn_pos.le _)).trans hδ_lo

end GrunwaldScheme

/-! ### Discrete Fractional Comparison Principle and $L^s$-Norm Inequality -/

section ComparisonAndLpInequality

/-- Discrete fractional comparison principle for convolution weights with $\omega_0 > 0$,
$\omega_k \le 0$ ($k \ge 1$), $\delta_n \le 0$ ($n \ge 1$), positive step size $\tau > 0$,
and time-dependent monotone nonlinearities $g_n$. -/
theorem discreteCaputo_le_of_monotone {ω : ℕ → ℝ} (hω₀ : 0 < ω 0) (hωk : ∀ k : ℕ, 1 ≤ k → ω k ≤ 0)
    (hδ : ∀ n : ℕ, 1 ≤ n → discreteCaputoDelta ω n ≤ 0) {α τ : ℝ} (hτ : 0 < τ)
    (g : ℕ → ℝ → ℝ) (hg : ∀ n : ℕ, 1 ≤ n → Monotone (g n)) {u w : ℕ → ℝ} (h0 : u 0 ≤ w 0)
    (hle : ∀ n : ℕ, 1 ≤ n → discreteCaputo ω α τ u n + g n (u n) ≤
      discreteCaputo ω α τ w n + g n (w n)) :
    ∀ n : ℕ, u n ≤ w n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      set n := m + 1
      have hn : 1 ≤ n := by omega
      have hdiff : discreteCaputo ω α τ (u - w) n + (g n (u n) - g n (w n)) ≤ 0 := by
        have h1 := hle n hn
        rw [discreteCaputo_sub]
        linarith
      rw [discreteCaputo_eq_delta_add_sum, smul_eq_mul] at hdiff
      have hsplit : ∑ k ∈ Finset.range (m + 1), ω k • (u - w) (m + 1 - k) =
          ω 0 * (u n - w n) +
            ∑ k ∈ Finset.range m, ω (k + 1) * (u (m - k) - w (m - k)) := by
        rw [Finset.sum_range_succ', add_comm]
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Pi.sub_apply, smul_eq_mul, n]
      have htail : 0 ≤ ∑ k ∈ Finset.range m, ω (k + 1) * (u (m - k) - w (m - k)) := by
        refine Finset.sum_nonneg fun k _ ↦ ?_
        have hik : u (m - k) ≤ w (m - k) := ih (m - k) (by omega)
        exact mul_nonneg_of_nonpos_of_nonpos (hωk (k + 1) (by omega)) (sub_nonpos.mpr hik)
      have hinit : 0 ≤ discreteCaputoDelta ω n • (u - w) 0 := by
        rw [smul_eq_mul, Pi.sub_apply]
        exact mul_nonneg_of_nonpos_of_nonpos (hδ n hn) (sub_nonpos.mpr h0)
      have hτ_pos : 0 < τ ^ (-α) := Real.rpow_pos_of_pos hτ (-α)
      rw [hsplit] at hdiff
      have hmain : τ ^ (-α) * (ω 0 * (u n - w n)) + (g n (u n) - g n (w n)) ≤ 0 := by
        have : τ ^ (-α) * (ω 0 * (u n - w n)) ≤
            τ ^ (-α) * (discreteCaputoDelta ω n • (u - w) 0 +
              (ω 0 * (u n - w n) +
                ∑ k ∈ Finset.range m, ω (k + 1) * (u (m - k) - w (m - k)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
        linarith
      by_contra hlt
      push Not at hlt
      have hg_nonneg : 0 ≤ g n (u n) - g n (w n) := sub_nonneg.mpr (hg n hn hlt.le)
      have hpos : 0 < τ ^ (-α) * (ω 0 * (u n - w n)) :=
        mul_pos hτ_pos (mul_pos hω₀ (sub_pos.mpr hlt))
      linarith

/-- Subsolution/supersolution comparison principle: if $u_0 \le w_0$,
$\mathcal{D}_\tau^\alpha u^n + g_n(u^n) \le 0$, and $0 \le \mathcal{D}_\tau^\alpha w^n + g_n(w^n)$
for all $n \ge 1$, then $u_n \le w_n$ for all $n$. -/
theorem discreteCaputo_comparison {ω : ℕ → ℝ} (hω₀ : 0 < ω 0) (hωk : ∀ k : ℕ, 1 ≤ k → ω k ≤ 0)
    (hδ : ∀ n : ℕ, 1 ≤ n → discreteCaputoDelta ω n ≤ 0) {α τ : ℝ} (hτ : 0 < τ)
    (g : ℕ → ℝ → ℝ) (hg : ∀ n : ℕ, 1 ≤ n → Monotone (g n)) {u w : ℕ → ℝ} (h0 : u 0 ≤ w 0)
    (hsub : ∀ n : ℕ, 1 ≤ n → discreteCaputo ω α τ u n + g n (u n) ≤ 0)
    (hsup : ∀ n : ℕ, 1 ≤ n → 0 ≤ discreteCaputo ω α τ w n + g n (w n)) :
    ∀ n : ℕ, u n ≤ w n :=
  discreteCaputo_le_of_monotone hω₀ hωk hδ hτ g hg h0 fun n hn ↦
    (hsub n hn).trans (hsup n hn)

/-- Subsolution/supersolution comparison principle specialized to `IsCMPreservingWeights`. -/
theorem IsCMPreservingWeights.discreteCaputo_comparison {ω : ℕ → ℝ} {α : ℝ}
    (h : IsCMPreservingWeights ω α) {τ : ℝ} (hτ : 0 < τ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ n : ℕ, 1 ≤ n → Monotone (g n)) {u w : ℕ → ℝ} (h0 : u 0 ≤ w 0)
    (hsub : ∀ n : ℕ, 1 ≤ n → discreteCaputo ω α τ u n + g n (u n) ≤ 0)
    (hsup : ∀ n : ℕ, 1 ≤ n → 0 ≤ discreteCaputo ω α τ w n + g n (w n)) :
    ∀ n : ℕ, u n ≤ w n :=
  NumericalAnalysis.discreteCaputo_comparison h.w0_pos
    (fun k hk ↦ (h.wk_neg k hk).le) (fun _ hn ↦ (h.discreteCaputoDelta_neg hn).le)
    hτ g hg h0 hsub hsup

private lemma norm_Lp_rpow_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : ℝ} (hs : 1 < s) (f : Lp ℝ (ENNReal.ofReal s) μ) :
    ‖f‖ ^ s = ∫ x, |(f : X → ℝ) x| ^ s ∂μ := by
  have hs_pos : 0 < s := by linarith
  have hp0 : ENNReal.ofReal s ≠ 0 := by simp [hs_pos]
  have hp_top : ENNReal.ofReal s ≠ ∞ := ENNReal.ofReal_ne_top
  have hmem := Lp.memLp f
  have hnorm : ‖f‖ = (∫ x, |(f : X → ℝ) x| ^ s ∂μ) ^ s⁻¹ := by
    rw [Lp.norm_def, hmem.eLpNorm_eq_integral_rpow_norm hp0 hp_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hs_pos.le]
    simp_rw [Real.norm_eq_abs]
  rw [hnorm]
  exact Real.rpow_inv_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hs_pos.ne'

private lemma integral_abs_rpow_sub_two_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : ℝ} (hs : 1 < s) (f g : Lp ℝ (ENNReal.ofReal s) μ) :
    Integrable (fun x ↦ |(f : X → ℝ) x| ^ (s - 2) * (f : X → ℝ) x * (g : X → ℝ) x) μ ∧
      ∫ x, |(f : X → ℝ) x| ^ (s - 2) * (f : X → ℝ) x * (g : X → ℝ) x ∂μ ≤
        ‖f‖ ^ (s - 1) * ‖g‖ := by
  have hp_ge : Fact (1 ≤ ENNReal.ofReal s) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs.le⟩
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  let q : ℝ := s / (s - 1)
  have hsq : Real.HolderConjugate s q := Real.HolderConjugate.conjExponent hs
  have hqs : Real.HolderConjugate q s := hsq.symm
  let v : X → ℝ := fun x ↦ |(f : X → ℝ) x| ^ (s - 2) * (f : X → ℝ) x
  have hv_norm : ∀ x : X, ‖v x‖ = |(f : X → ℝ) x| ^ (s - 1) := by
    intro x
    dsimp only [v]
    rcases eq_or_ne ((f : X → ℝ) x) 0 with hx0 | hx0
    · simp [hx0, Real.zero_rpow hs1_pos.ne']
    · have hax : 0 < |(f : X → ℝ) x| := abs_pos.mpr hx0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hax.le _)]
      nth_rw 2 [← Real.rpow_one |(f : X → ℝ) x|]
      rw [← Real.rpow_add hax]
      congr 1
      ring
  have hv_meas : AEStronglyMeasurable v μ :=
    (((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const (s - 2)).mul
      (Lp.aestronglyMeasurable f).aemeasurable).aestronglyMeasurable
  have hv_mem : MemLp v (ENNReal.ofReal q) μ := by
    have hdiv := (Lp.memLp f).norm_rpow_div (ENNReal.ofReal (s - 1))
    rw [ENNReal.toReal_ofReal hs1_pos.le, ← ENNReal.ofReal_div_of_pos hs1_pos] at hdiv
    refine (memLp_norm_iff hv_meas).mp ?_
    simpa only [hv_norm, Real.norm_eq_abs] using hdiv
  have hconj : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal s) :=
    ⟨by rw [inv_one]; exact hqs.inv_add_inv_ennreal⟩
  have hint : Integrable (fun x ↦ v x * (g : X → ℝ) x) μ :=
    hv_mem.integrable_mul (Lp.memLp g)
  have hholder := integral_mul_norm_le_Lp_mul_Lq hqs hv_mem (Lp.memLp g)
  have hv_q_int : (∫ x, ‖v x‖ ^ q ∂μ) ^ (1 / q) = ‖f‖ ^ (s - 1) := by
    have hvq : ∀ x : X, ‖v x‖ ^ q = |(f : X → ℝ) x| ^ s := by
      intro x
      rw [hv_norm x, ← Real.rpow_mul (abs_nonneg _), hsq.sub_one_mul_conj]
    simp_rw [hvq, ← norm_Lp_rpow_eq_integral hs f, ← Real.rpow_mul (norm_nonneg f)]
    congr 1
    have h1q : 1 / q = (s - 1) / s := by
      rw [one_div, ← hsq.one_sub_inv]
      field_simp
    rw [h1q]
    field_simp
  have hg_s_int : (∫ x, ‖(g : X → ℝ) x‖ ^ s ∂μ) ^ (1 / s) = ‖g‖ := by
    simp_rw [Real.norm_eq_abs, ← norm_Lp_rpow_eq_integral hs g, ← Real.rpow_mul (norm_nonneg g),
      mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  have hle_abs : ∫ x, v x * (g : X → ℝ) x ∂μ ≤ ∫ x, ‖v x‖ * ‖(g : X → ℝ) x‖ ∂μ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    dsimp only
    rw [_root_.norm_mul]
  refine ⟨hint, hle_abs.trans (hholder.trans_eq ?_)⟩
  rw [hv_q_int, hg_s_int]

/-- Discrete $L^s$-norm Caputo inequality for $s > 1$: for convolution weights satisfying
$\omega_k \le 0$ ($k \ge 1$) and $\delta_n \le 0$ ($n \ge 1$) and $\tau > 0$,
$\|U^n\|_{L^s}^{s-1} \mathcal{D}_\tau^\alpha \|U\|_{L^s}^n \le
\int |U^n|^{s-2} U^n \mathcal{D}_\tau^\alpha U^n\,d\mu$. -/
theorem norm_Lp_rpow_mul_discreteCaputo_le_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : ℝ} (hs : 1 < s) (U : ℕ → Lp ℝ (ENNReal.ofReal s) μ) {ω : ℕ → ℝ}
    (hωk : ∀ k : ℕ, 1 ≤ k → ω k ≤ 0) (hδ : ∀ n : ℕ, 1 ≤ n → discreteCaputoDelta ω n ≤ 0)
    {α τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    ‖U n‖ ^ (s - 1) * discreteCaputo ω α τ (fun j ↦ ‖U j‖) n ≤
      ∫ x, |((U n : X → ℝ) x)| ^ (s - 2) * ((U n : X → ℝ) x) *
        ⇑(discreteCaputo ω α τ U n) x ∂μ := by
  have hp_ge : Fact (1 ≤ ENNReal.ofReal s) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs.le⟩
  let v : X → ℝ := fun x ↦ |(U n : X → ℝ) x| ^ (s - 2) * (U n : X → ℝ) x
  have hpair (j : ℕ) := integral_abs_rpow_sub_two_mul_le hs (U n) (U j)
  have hdiag : ∫ x, v x * (U n : X → ℝ) x ∂μ = ‖U n‖ ^ (s - 1) * ‖U n‖ := by
    have hpt : ∀ x : X, v x * (U n : X → ℝ) x = |(U n : X → ℝ) x| ^ s := by
      intro x
      dsimp only [v]
      rcases eq_or_ne ((U n : X → ℝ) x) 0 with hx0 | hx0
      · simp [hx0, Real.zero_rpow (by linarith : s ≠ 0)]
      · have hax : 0 < |(U n : X → ℝ) x| := abs_pos.mpr hx0
        rw [mul_assoc, ← sq ((U n : X → ℝ) x), ← sq_abs ((U n : X → ℝ) x),
          ← Real.rpow_natCast _ 2, ← Real.rpow_add hax]
        congr 1
        norm_num
    simp_rw [hpt, ← norm_Lp_rpow_eq_integral hs (U n)]
    nth_rw 3 [← Real.rpow_one ‖U n‖]
    rw [← Real.rpow_add_of_nonneg (norm_nonneg (U n)) (by linarith) zero_le_one,
      sub_add_cancel]
  have hsum_terms : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range n,
      ⇑(ω k • U (n - k)) x = ω k * (U (n - k) : X → ℝ) x := by
    rw [Filter.eventually_all_finset]
    intro k _
    filter_upwards [Lp.coeFn_smul (ω k) (U (n - k))] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  have hcoe : ⇑(discreteCaputo ω α τ U n) =ᵐ[μ] fun x ↦
      τ ^ (-α) * (discreteCaputoDelta ω n * (U 0 : X → ℝ) x +
        ∑ k ∈ Finset.range n, ω k * (U (n - k) : X → ℝ) x) := by
    rw [discreteCaputo_eq_delta_add_sum]
    filter_upwards [Lp.coeFn_smul (τ ^ (-α))
      (discreteCaputoDelta ω n • U 0 + ∑ k ∈ Finset.range n, ω k • U (n - k)),
      Lp.coeFn_add (discreteCaputoDelta ω n • U 0) (∑ k ∈ Finset.range n, ω k • U (n - k)),
      Lp.coeFn_smul (discreteCaputoDelta ω n) (U 0),
      Lp.coeFn_finsetSum (Finset.range n) (fun k ↦ ω k • U (n - k)),
      hsum_terms] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, Pi.add_apply, hx3, Pi.smul_apply, smul_eq_mul,
      hx4, Finset.sum_apply]
    congr 2
    exact Finset.sum_congr rfl hx5
  have hint_eq : ∫ x, v x * ⇑(discreteCaputo ω α τ U n) x ∂μ =
      τ ^ (-α) * (discreteCaputoDelta ω n * ∫ x, v x * (U 0 : X → ℝ) x ∂μ +
        ∑ k ∈ Finset.range n, ω k * ∫ x, v x * (U (n - k) : X → ℝ) x ∂μ) := by
    have hcongr : (fun x ↦ v x * ⇑(discreteCaputo ω α τ U n) x) =ᵐ[μ]
        fun x ↦ τ ^ (-α) * (discreteCaputoDelta ω n * (v x * (U 0 : X → ℝ) x) +
          ∑ k ∈ Finset.range n, ω k * (v x * (U (n - k) : X → ℝ) x)) := by
      filter_upwards [hcoe] with x hx
      rw [hx]
      simp only [mul_add, Finset.mul_sum]
      rw [show v x * (τ ^ (-α) * (discreteCaputoDelta ω n * (U 0 : X → ℝ) x)) =
        τ ^ (-α) * (discreteCaputoDelta ω n * (v x * (U 0 : X → ℝ) x)) by ring]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [integral_congr_ae hcongr, integral_const_mul,
      integral_add ((hpair 0).1.const_mul _)
        (integrable_finsetSum _ fun k _ ↦ (hpair (n - k)).1.const_mul _),
      integral_const_mul, integral_finsetSum _ fun k _ ↦ (hpair (n - k)).1.const_mul _]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [hint_eq, discreteCaputo_eq_delta_add_sum, smul_eq_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ.le (-α))
  rw [mul_add, Finset.mul_sum]
  refine add_le_add ?_ ?_
  · rw [smul_eq_mul, ← mul_assoc, mul_comm (‖U n‖ ^ (s - 1)), mul_assoc]
    exact mul_le_mul_of_nonpos_left (hpair 0).2 (hδ n hn)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.sub_zero]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
    · rw [smul_eq_mul, ← mul_assoc, mul_comm (‖U (m + 1)‖ ^ (s - 1)), mul_assoc]
      exact mul_le_mul_of_nonpos_left (hpair (m + 1 - (k + 1))).2 (hωk (k + 1) (by omega))
    · rw [smul_eq_mul, ← mul_assoc, mul_comm (‖U (m + 1)‖ ^ (s - 1)), mul_assoc, hdiag]

/-- Nonnegative specialization of `norm_Lp_rpow_mul_discreteCaputo_le_integral`: when $U^n \ge 0$
almost everywhere, $|U^n|^{s-2} U^n = (U^n)^{s-1}$ almost everywhere. -/
theorem norm_Lp_rpow_mul_discreteCaputo_le_integral_of_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : ℝ} (hs : 1 < s) (U : ℕ → Lp ℝ (ENNReal.ofReal s) μ) {ω : ℕ → ℝ}
    (hωk : ∀ k : ℕ, 1 ≤ k → ω k ≤ 0) (hδ : ∀ n : ℕ, 1 ≤ n → discreteCaputoDelta ω n ≤ 0)
    {α τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n)
    (hUn : (0 : X → ℝ) ≤ᵐ[μ] (U n : X → ℝ)) :
    ‖U n‖ ^ (s - 1) * discreteCaputo ω α τ (fun j ↦ ‖U j‖) n ≤
      ∫ x, ((U n : X → ℝ) x) ^ (s - 1) *
        ⇑(discreteCaputo ω α τ U n) x ∂μ := by
  refine (norm_Lp_rpow_mul_discreteCaputo_le_integral hs U hωk hδ hτ hn).trans_eq ?_
  refine integral_congr_ae ?_
  filter_upwards [hUn] with x hx
  have hx' : 0 ≤ (U n : X → ℝ) x := hx
  rcases eq_or_lt_of_le hx' with hx0 | hx_pos
  · simp [← hx0, Real.zero_rpow (by linarith : s - 1 ≠ 0)]
  · rw [abs_of_pos hx_pos]
    nth_rw 2 [← Real.rpow_one ((U n : X → ℝ) x)]
    rw [← Real.rpow_add hx_pos, show s - 2 + 1 = s - 1 by ring]

/-- Discrete $L^s$-norm Caputo inequality for `IsCMPreservingWeights`. -/
theorem IsCMPreservingWeights.norm_Lp_rpow_mul_discreteCaputo_le_integral {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {s : ℝ} (hs : 1 < s)
    (U : ℕ → Lp ℝ (ENNReal.ofReal s) μ) {ω : ℕ → ℝ} {α : ℝ}
    (h : IsCMPreservingWeights ω α) {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    ‖U n‖ ^ (s - 1) * discreteCaputo ω α τ (fun j ↦ ‖U j‖) n ≤
      ∫ x, |((U n : X → ℝ) x)| ^ (s - 2) * ((U n : X → ℝ) x) *
        ⇑(discreteCaputo ω α τ U n) x ∂μ :=
  NumericalAnalysis.norm_Lp_rpow_mul_discreteCaputo_le_integral hs U
    (fun k hk ↦ (h.wk_neg k hk).le) (fun _ hm ↦ (h.discreteCaputoDelta_neg hm).le) hτ hn

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Positive benchmark witness: the L1 weights at $\alpha = 1/2$ are $\mathcal{CM}$-preserving. -/
theorem isCMPreservingWeights_l1Weight_half :
    IsCMPreservingWeights (l1Weight (1 / 2)) (1 / 2) :=
  isCMPreservingWeights_l1Weight (by norm_num) (by norm_num)

/-- Positive benchmark witness: the Grünwald–Letnikov weights at $\alpha = 1/2$ are
$\mathcal{CM}$-preserving. -/
theorem isCMPreservingWeights_grunwaldCoeff_half :
    IsCMPreservingWeights (grunwaldCoeff (1 / 2)) (1 / 2) :=
  isCMPreservingWeights_grunwaldCoeff (by norm_num) (by norm_num)

/-- Negative sharpness witness: at order $\alpha = 1$, `grunwaldCoeff 1` fails
`IsCMPreservingWeights` (both $\alpha < 1$ and strict negativity for $k \ge 2$ fail). -/
theorem not_isCMPreservingWeights_grunwaldCoeff_one :
    ¬ IsCMPreservingWeights (grunwaldCoeff 1) 1 := by
  intro h
  linarith [h.alpha_lt_one]

/-- Negative sharpness witness at fractional order $\alpha = 1/2$: `grunwaldCoeff 1` fails
`IsCMPreservingWeights (grunwaldCoeff 1) (1 / 2)` because $g_2^{(1)} = 0$. -/
theorem not_isCMPreservingWeights_grunwaldCoeff_one_half :
    ¬ IsCMPreservingWeights (grunwaldCoeff 1) (1 / 2) := by
  intro h
  have h2 := h.wk_neg 2 (by omega)
  rw [grunwaldCoeff_two] at h2
  norm_num at h2

end ComparisonAndLpInequality

end NumericalAnalysis
