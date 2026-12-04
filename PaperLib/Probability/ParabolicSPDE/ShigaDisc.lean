module

public import PaperLib.Probability.FunctionalLimit.BrokenLine
public import PaperLib.Probability.ParabolicSPDE.ShigaScheme

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positivity-Preserving Discrete Euler–Semigroup Scheme and Interpolations

This module defines the compactly supported initial-data cutoff `shigaInitCutoff`, the explicit
positivity-preserving Euler–semigroup scheme `shigaDiscU` and its discrete stochastic convolution
`shigaDiscZ`, proves nonnegativity, deterministic exponential-in-steps upper bounds, spatial
continuity, finite-coordinate factorization, and the exact discrete Duhamel identity, and builds
the piecewise-linear space-time interpolations `shigaInterpZ`, `shigaInterpU` together with the
aligned Donsker walk blocks `shigaBetaBlock` and `shigaWBlock`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Heat-Flow Linearity Helpers and Initial-Data Cutoff -/

section InitCutoff

lemma shigaHeatFlow_const_mul {t : ℝ} (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    shigaHeatFlow t (fun y ↦ c * f y) x = c * shigaHeatFlow t f x := by
  by_cases hpos : 0 < t
  · simp only [shigaHeatFlow_of_pos hpos]
    have hmul : (fun y : ℝ ↦ heatKernel t (x - y) * (c * f y)) =
        fun y : ℝ ↦ c * (heatKernel t (x - y) * f y) := by ext y; ring
    rw [hmul, integral_const_mul]
  · simp only [shigaHeatFlow_of_nonpos (not_lt.1 hpos)]

lemma shigaHeatFlow_sum {ι : Type*} (s : Finset ι) {t : ℝ} (f : ι → ℝ → ℝ)
    (hmeas : ∀ i ∈ s, AEStronglyMeasurable (f i) volume) {M : ℝ}
    (hM : ∀ i ∈ s, ∀ y, |f i y| ≤ M) (x : ℝ) :
    shigaHeatFlow t (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, shigaHeatFlow t (f i) x := by
  by_cases hpos : 0 < t
  · simp only [shigaHeatFlow_of_pos hpos, mul_sum]
    refine integral_finsetSum s fun i hi ↦ ?_
    refine integrable_heatKernel_mul_of_exp_bound hpos (hmeas i hi) (lam := 0) (C := M) ?_ x
    intro y; simpa using hM i hi y
  · simp only [shigaHeatFlow_of_nonpos (not_lt.1 hpos)]

/-- Compactly supported cutoff approximation `u₀(x) · shigaCutoff (n + 1) x` of the initial
profile `u₀`. -/
def shigaInitCutoff (u₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  u₀ x * shigaCutoff (n + 1 : ℝ) x

@[simp] lemma shigaInitCutoff_of_abs_le (u₀ : ℝ → ℝ) {n : ℕ} {x : ℝ}
    (hx : |x| ≤ n + 1) : shigaInitCutoff u₀ n x = u₀ x := by
  simp [shigaInitCutoff, shigaCutoff_of_abs_le hx]

@[simp] lemma shigaInitCutoff_of_abs_ge (u₀ : ℝ → ℝ) {n : ℕ} {x : ℝ}
    (hx : (n + 1 : ℝ) + 1 ≤ |x|) : shigaInitCutoff u₀ n x = 0 := by
  simp [shigaInitCutoff, shigaCutoff_of_abs_ge hx]

lemma shigaInitCutoff_nonneg {u₀ : ℝ → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x)
    (n : ℕ) (x : ℝ) : 0 ≤ shigaInitCutoff u₀ n x :=
  mul_nonneg (hu₀ x) (shigaCutoff_nonneg _ x)

lemma shigaInitCutoff_le {u₀ : ℝ → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x) (n : ℕ) (x : ℝ) :
    shigaInitCutoff u₀ n x ≤ u₀ x := by
  calc u₀ x * shigaCutoff (n + 1 : ℝ) x ≤ u₀ x * 1 :=
        mul_le_mul_of_nonneg_left (shigaCutoff_le_one _ x) (hu₀ x)
    _ = u₀ x := mul_one _

lemma continuous_shigaInitCutoff {u₀ : ℝ → ℝ} (hu₀ : Continuous u₀) (n : ℕ) :
    Continuous (shigaInitCutoff u₀ n) :=
  hu₀.mul (continuous_shigaCutoff _)

lemma hasCompactSupport_shigaInitCutoff (u₀ : ℝ → ℝ) (n : ℕ) :
    HasCompactSupport (shigaInitCutoff u₀ n) :=
  (hasCompactSupport_shigaCutoff (n + 1 : ℝ)).mul_left

lemma exists_bound_shigaInitCutoff {u₀ : ℝ → ℝ} (hu₀ : Continuous u₀) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |shigaInitCutoff u₀ n x| ≤ M := by
  obtain ⟨M, hM⟩ := (continuous_shigaInitCutoff hu₀ n).bounded_above_of_compact_support
    (hasCompactSupport_shigaInitCutoff u₀ n)
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx : |shigaInitCutoff u₀ n x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
  exact hx.trans (le_max_left _ _)

end InitCutoff

/-! ### Section 2: Positivity-Preserving Discrete Euler–Semigroup Scheme -/

section DiscreteScheme

/-- Single-step Rademacher noise increment before applying the heat semigroup `P_{δ_n}`. -/
def shigaNoiseTerm (γ : ℝ) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n j : ℕ)
    (U : ShigaCoin → ℝ → ℝ) (ω : ShigaCoin) (y : ℝ) : ℝ :=
  √(shigaStepSize b M_h n) *
    (∑ k ∈ range (n + 1),
      shigaSigma γ (n + 1 : ℝ) (U ω y) * shigaBasisClamp b n k y * shigaXi j k ω +
     ∑ k ∈ range (n + 1), U ω y * h k y * shigaEta j k ω)

/-- Pre-heat-flow Euler update `U + shigaNoiseTerm ... U`. -/
def shigaPreStep (γ : ℝ) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n j : ℕ)
    (U : ShigaCoin → ℝ → ℝ) (ω : ShigaCoin) (y : ℝ) : ℝ :=
  U ω y + shigaNoiseTerm γ b h M_h n j U ω y

lemma abs_shigaNoiseTerm_le_half {γ : ℝ}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n j : ℕ) {U : ShigaCoin → ℝ → ℝ} {ω : ShigaCoin} {y : ℝ} (hU : 0 ≤ U ω y) :
    |shigaNoiseTerm γ b h M_h n j U ω y| ≤ (1 / 2 : ℝ) * U ω y := by
  have hc0 : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  have hsum1 : |∑ k ∈ range (n + 1),
      shigaSigma γ (n + 1 : ℝ) (U ω y) * shigaBasisClamp b n k y * shigaXi j k ω| ≤
      U ω y * ∑ k ∈ range (n + 1), shigaBasisBound b n k * (n + 1 : ℝ) := by
    calc |∑ k ∈ range (n + 1),
            shigaSigma γ (n + 1 : ℝ) (U ω y) * shigaBasisClamp b n k y * shigaXi j k ω|
        ≤ ∑ k ∈ range (n + 1),
            |shigaSigma γ (n + 1 : ℝ) (U ω y) * shigaBasisClamp b n k y * shigaXi j k ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range (n + 1), U ω y * (shigaBasisBound b n k * (n + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_mul, abs_shigaXi, mul_one,
            abs_of_nonneg (shigaSigma_nonneg hc0)]
          have h1 : shigaSigma γ (n + 1 : ℝ) (U ω y) ≤ (n + 1 : ℝ) * U ω y :=
            shigaSigma_le_mul hU
          have h2 : |shigaBasisClamp b n k y| ≤ shigaBasisBound b n k :=
            abs_shigaBasisClamp_le b n k y
          have h3 : shigaSigma γ (n + 1 : ℝ) (U ω y) * |shigaBasisClamp b n k y| ≤
              ((n + 1 : ℝ) * U ω y) * shigaBasisBound b n k :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hc0 hU)
          linarith
      _ = U ω y * ∑ k ∈ range (n + 1), shigaBasisBound b n k * (n + 1 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
  have hsum2 : |∑ k ∈ range (n + 1), U ω y * h k y * shigaEta j k ω| ≤
      U ω y * ∑ _k ∈ range (n + 1), √(max M_h 0) := by
    calc |∑ k ∈ range (n + 1), U ω y * h k y * shigaEta j k ω|
        ≤ ∑ k ∈ range (n + 1), |U ω y * h k y * shigaEta j k ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range (n + 1), U ω y * √(max M_h 0) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_mul, abs_shigaEta, mul_one, abs_of_nonneg hU]
          exact mul_le_mul_of_nonneg_left (hh k y) hU
      _ = U ω y * ∑ _k ∈ range (n + 1), √(max M_h 0) := (Finset.mul_sum _ _ _).symm
  unfold shigaNoiseTerm
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  set S : ℝ := ∑ k ∈ range (n + 1), (shigaBasisBound b n k * (n + 1 : ℝ) + √(max M_h 0))
  have hadd : |∑ k ∈ range (n + 1),
        shigaSigma γ (n + 1 : ℝ) (U ω y) * shigaBasisClamp b n k y * shigaXi j k ω +
      ∑ k ∈ range (n + 1), U ω y * h k y * shigaEta j k ω| ≤ U ω y * S := by
    calc _ ≤ |∑ k ∈ range (n + 1),
              shigaSigma γ (n + 1 : ℝ) (U ω y) * shigaBasisClamp b n k y * shigaXi j k ω| +
            |∑ k ∈ range (n + 1), U ω y * h k y * shigaEta j k ω| := abs_add_le _ _
      _ ≤ U ω y * ∑ k ∈ range (n + 1), shigaBasisBound b n k * (n + 1 : ℝ) +
          U ω y * ∑ _k ∈ range (n + 1), √(max M_h 0) := add_le_add hsum1 hsum2
      _ = U ω y * S := by simp only [S, Finset.sum_add_distrib, mul_add]
  calc √(shigaStepSize b M_h n) *
        |∑ k ∈ range (n + 1),
            shigaSigma γ (n + 1 : ℝ) (U ω y) * shigaBasisClamp b n k y * shigaXi j k ω +
          ∑ k ∈ range (n + 1), U ω y * h k y * shigaEta j k ω|
      ≤ √(shigaStepSize b M_h n) * (U ω y * S) :=
        mul_le_mul_of_nonneg_left hadd (sqrt_nonneg _)
    _ = (√(shigaStepSize b M_h n) * S) * U ω y := by ring
    _ ≤ (1 / 2 : ℝ) * U ω y :=
        mul_le_mul_of_nonneg_right (sqrt_shigaStepSize_mul_coeff_le_half b M_h n) hU

lemma shigaPreStep_nonneg {γ : ℝ} (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n j : ℕ) {U : ShigaCoin → ℝ → ℝ} {ω : ShigaCoin} {y : ℝ} (hU : 0 ≤ U ω y) :
    0 ≤ shigaPreStep γ b h M_h n j U ω y := by
  have h1 := (abs_le.1 (abs_shigaNoiseTerm_le_half (γ := γ) b hh n j hU)).1
  unfold shigaPreStep; linarith

lemma shigaPreStep_le {γ : ℝ} (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n j : ℕ) {U : ShigaCoin → ℝ → ℝ} {ω : ShigaCoin} {y : ℝ} (hU : 0 ≤ U ω y) :
    shigaPreStep γ b h M_h n j U ω y ≤ (3 / 2 : ℝ) * U ω y := by
  have h2 := (abs_le.1 (abs_shigaNoiseTerm_le_half (γ := γ) b hh n j hU)).2
  unfold shigaPreStep; linarith

lemma measurable_shigaNoiseTerm_space {γ : ℝ}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) (M_h : ℝ) (n j : ℕ)
    {U : ShigaCoin → ℝ → ℝ} {ω : ShigaCoin} (hU_meas : Measurable (U ω)) :
    Measurable (shigaNoiseTerm γ b h M_h n j U ω) := by
  unfold shigaNoiseTerm
  refine measurable_const.mul (Measurable.add ?_ ?_)
  · refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact (((measurable_shigaSigma γ _).comp hU_meas).mul
      (measurable_shigaBasisClamp b n k)).mul measurable_const
  · refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact (hU_meas.mul (hh_meas k)).mul measurable_const

/-- Explicit positivity-preserving Euler–semigroup scheme `U^{(n)}_m(ω, x)`. -/
def shigaDiscU (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) : ℕ → ShigaCoin → ℝ → ℝ
  | 0, _, x => shigaInitCutoff u₀ n x
  | m + 1, ω, x =>
      shigaHeatFlow (shigaStepSize b M_h n)
        (shigaPreStep γ b h M_h n m (shigaDiscU γ u₀ b h M_h n m) ω) x

@[simp] lemma shigaDiscU_zero (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (ω : ShigaCoin) (x : ℝ) :
    shigaDiscU γ u₀ b h M_h n 0 ω x = shigaInitCutoff u₀ n x := rfl

lemma shigaDiscU_succ (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n m : ℕ) (ω : ShigaCoin) (x : ℝ) :
    shigaDiscU γ u₀ b h M_h n (m + 1) ω x =
      shigaHeatFlow (shigaStepSize b M_h n)
        (shigaPreStep γ b h M_h n m (shigaDiscU γ u₀ b h M_h n m) ω) x := rfl

/-- Discrete stochastic convolution `Z^{(n)}_m(ω, x)`. -/
def shigaDiscZ (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n m : ℕ) (ω : ShigaCoin) (x : ℝ) : ℝ :=
  ∑ j ∈ range m,
    shigaHeatFlow (((m - j : ℕ) : ℝ) * shigaStepSize b M_h n)
      (shigaNoiseTerm γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω) x

@[simp] lemma shigaDiscZ_zero (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (ω : ShigaCoin) (x : ℝ) :
    shigaDiscZ γ u₀ b h M_h n 0 ω x = 0 := by
  simp [shigaDiscZ]

lemma shigaDiscU_nonneg {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) : ∀ m ω x, 0 ≤ shigaDiscU γ u₀ b h M_h n m ω x := by
  intro m
  induction m with
  | zero => intro _ x; exact shigaInitCutoff_nonneg hu₀ n x
  | succ m ih =>
    intro ω x
    rw [shigaDiscU_succ]
    exact shigaHeatFlow_nonneg (fun y ↦ shigaPreStep_nonneg b hh n m (ih ω y)) x

lemma shigaDiscU_le_pow {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) {M₀ : ℝ} (hM₀ : ∀ x, shigaInitCutoff u₀ n x ≤ M₀) :
    ∀ m ω x, shigaDiscU γ u₀ b h M_h n m ω x ≤ (3 / 2 : ℝ) ^ m * M₀ := by
  intro m
  induction m with
  | zero => intro _ x; simpa using hM₀ x
  | succ m ih =>
    intro ω x
    rw [shigaDiscU_succ]
    have hbdd : ∀ y, |shigaPreStep γ b h M_h n m (shigaDiscU γ u₀ b h M_h n m) ω y| ≤
        (3 / 2 : ℝ) ^ (m + 1) * M₀ := fun y ↦ by
      have hnn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh n m ω y
      have hpre_nn := shigaPreStep_nonneg (γ := γ) b hh n m hnn
      rw [abs_of_nonneg hpre_nn]
      calc shigaPreStep γ b h M_h n m (shigaDiscU γ u₀ b h M_h n m) ω y
          ≤ (3 / 2 : ℝ) * shigaDiscU γ u₀ b h M_h n m ω y := shigaPreStep_le b hh n m hnn
        _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ m * M₀) :=
            mul_le_mul_of_nonneg_left (ih ω y) (by norm_num)
        _ = (3 / 2 : ℝ) ^ (m + 1) * M₀ := by rw [pow_succ']; ring
    exact (le_abs_self _).trans (abs_shigaHeatFlow_le_of_bounded hbdd x)

lemma continuous_shigaDiscU {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n : ℕ) :
    ∀ m ω, Continuous (shigaDiscU γ u₀ b h M_h n m ω) := by
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  have hM₀' : ∀ x, shigaInitCutoff u₀ n x ≤ M₀ :=
    fun x ↦ (le_abs_self _).trans (hM₀ x)
  intro m
  induction m with
  | zero => intro _; exact continuous_shigaInitCutoff hu₀_cont n
  | succ m ih =>
    intro ω
    have hpre_meas : Measurable (shigaPreStep γ b h M_h n m (shigaDiscU γ u₀ b h M_h n m) ω) :=
      (ih ω).measurable.add (measurable_shigaNoiseTerm_space b hh_meas M_h n m (ih ω).measurable)
    have hpre_bdd : ∀ y, |shigaPreStep γ b h M_h n m (shigaDiscU γ u₀ b h M_h n m) ω y| ≤
        (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ m * M₀) := fun y ↦ by
      have hnn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n m ω y
      rw [abs_of_nonneg (shigaPreStep_nonneg b hh_bdd n m hnn)]
      exact (shigaPreStep_le b hh_bdd n m hnn).trans
        (mul_le_mul_of_nonneg_left
          (shigaDiscU_le_pow hu₀_nn b hh_bdd n hM₀' m ω y) (by norm_num))
    exact continuous_shigaHeatFlow_space_of_bounded (shigaStepSize_pos b M_h n)
      hpre_meas.aestronglyMeasurable hpre_bdd

/-- Finite-coordinate factorization of `shigaDiscU`: at step `m`, `shigaDiscU ... m ω` depends on
`ω` solely through the first `m * (2 * (n + 1))` linearized coin flips. -/
lemma shigaDiscU_factors_prefix (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) :
    ∀ m : ℕ, ∃ Φ : (Fin (m * (2 * (n + 1))) → Bool) → ℝ → ℝ,
      ∀ ω x, shigaDiscU γ u₀ b h M_h n m ω x =
        Φ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) x := by
  let K : ℕ := n + 1
  intro m
  induction m with
  | zero => exact ⟨fun _ x ↦ shigaInitCutoff u₀ n x, fun _ _ ↦ rfl⟩
  | succ m ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    let proj : (Fin ((m + 1) * (2 * K)) → Bool) → (Fin (m * (2 * K)) → Bool) :=
      fun v i ↦ v ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_le_mul_right _ (Nat.le_succ m))⟩
    let preFun : (Fin ((m + 1) * (2 * K)) → Bool) → ℝ → ℝ := fun v y ↦
      Φ (proj v) y + √(shigaStepSize b M_h n) *
        (∑ k ∈ (range K).attach,
          shigaSigma γ (K : ℝ) (Φ (proj v) y) * shigaBasisClamp b n k.1 y *
            rademacherVal (v ⟨m * (2 * K) + 2 * k.1, by
              have hk : k.1 < K := Finset.mem_range.1 k.2
              have hstep : (m + 1) * (2 * K) = m * (2 * K) + 2 * K := Nat.succ_mul m (2 * K)
              omega⟩) +
         ∑ k ∈ (range K).attach,
          Φ (proj v) y * h k.1 y *
            rademacherVal (v ⟨m * (2 * K) + (2 * k.1 + 1), by
              have hk : k.1 < K := Finset.mem_range.1 k.2
              have hstep : (m + 1) * (2 * K) = m * (2 * K) + 2 * K := Nat.succ_mul m (2 * K)
              omega⟩))
    refine ⟨fun v x ↦ shigaHeatFlow (shigaStepSize b M_h n) (preFun v) x, fun ω x ↦ ?_⟩
    rw [shigaDiscU_succ]
    congr 1
    ext y
    have hproj : proj (shigaCoinPrefix K ((m + 1) * (2 * K)) ω) =
        shigaCoinPrefix K (m * (2 * K)) ω := rfl
    simp only [shigaPreStep, shigaNoiseTerm, preFun, hproj, ← hΦ ω y, K]
    refine congrArg (fun z ↦ _ + √(shigaStepSize b M_h n) * z) (congrArg₂ (· + ·) ?_ ?_)
    · rw [← Finset.sum_attach (range (n + 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.1 < n + 1 := Finset.mem_range.1 k.2
      simp only [shigaCoinPrefix_apply, shigaXi_def, shigaCoinIdx_even m hk, Nat.cast_add_one]
    · rw [← Finset.sum_attach (range (n + 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.1 < n + 1 := Finset.mem_range.1 k.2
      simp only [shigaCoinPrefix_apply, shigaEta_def, shigaCoinIdx_odd m hk]

/-- Any functional of the spatial slice `shigaDiscU ... m ω` is strongly measurable with respect
to `shigaCoinFiltration (n + 1) (m * (2 * (n + 1)))`. -/
lemma stronglyMeasurable_comp_shigaDiscU (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n m : ℕ) {α : Type*} [TopologicalSpace α]
    (F : (ℝ → ℝ) → α) :
    StronglyMeasurable[shigaCoinFiltration (n + 1) (m * (2 * (n + 1)))]
      (fun ω ↦ F (shigaDiscU γ u₀ b h M_h n m ω)) := by
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_factors_prefix γ u₀ b h M_h n m
  have heq : (fun ω ↦ F (shigaDiscU γ u₀ b h M_h n m ω)) =
      (fun v ↦ F (Φ v)) ∘ shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) := by
    ext ω; congr 1; ext x; exact hΦ ω x
  rw [heq]
  exact StronglyMeasurable.of_discrete.comp_measurable
    (comap_measurable (shigaCoinPrefix (n + 1) (m * (2 * (n + 1)))))

/-- Any functional of `shigaDiscU ... m ω` into any measurable space is measurable with respect
to `shigaCoinFiltration (n + 1) (m * (2 * (n + 1)))`. -/
lemma measurable_comp_shigaDiscU (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n m : ℕ) {α : Type*} [MeasurableSpace α]
    (F : (ℝ → ℝ) → α) :
    Measurable[shigaCoinFiltration (n + 1) (m * (2 * (n + 1)))]
      (fun ω ↦ F (shigaDiscU γ u₀ b h M_h n m ω)) := by
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_factors_prefix γ u₀ b h M_h n m
  have heq : (fun ω ↦ F (shigaDiscU γ u₀ b h M_h n m ω)) =
      (fun v ↦ F (Φ v)) ∘ shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) := by
    ext ω; congr 1; ext x; exact hΦ ω x
  rw [heq]
  exact (measurable_of_countable (fun v ↦ F (Φ v))).comp
    (comap_measurable (shigaCoinPrefix (n + 1) (m * (2 * (n + 1)))))

/-- Exact discrete Duhamel formula:
`U^{(n)}_m(ω, x) = P_{m δ_n}(u_{0,n})(x) + Z^{(n)}_m(ω, x)`. -/
theorem shigaDiscU_eq_heatFlow_add_discZ {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n : ℕ) :
    ∀ m ω x, shigaDiscU γ u₀ b h M_h n m ω x =
      shigaHeatFlow ((m : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x +
        shigaDiscZ γ u₀ b h M_h n m ω x := by
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  have hM₀' : ∀ x, shigaInitCutoff u₀ n x ≤ M₀ :=
    fun x ↦ (le_abs_self _).trans (hM₀ x)
  have hδpos : 0 < shigaStepSize b M_h n := shigaStepSize_pos b M_h n
  intro m
  induction m with
  | zero => intro ω x; simp
  | succ m ih =>
    intro ω x
    have hU_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω
    have hU_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n m ω
    have hU_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' m ω
    have hN_meas := measurable_shigaNoiseTerm_space (γ := γ) b hh_meas M_h n m hU_cont.measurable
    set B : ℝ := (3 / 2 : ℝ) ^ m * M₀
    have hB : 0 ≤ B := by positivity
    have hU_bdd : ∀ y, |shigaDiscU γ u₀ b h M_h n m ω y| ≤ B * exp (0 * |y|) :=
      fun y ↦ by simpa [B, abs_of_nonneg (hU_nn y)] using hU_le y
    have hN_bdd : ∀ y, |shigaNoiseTerm γ b h M_h n m (shigaDiscU γ u₀ b h M_h n m) ω y| ≤
        B * exp (0 * |y|) := fun y ↦ by
      have h1 := abs_shigaNoiseTerm_le_half (γ := γ) b hh_bdd n m (hU_nn y)
      have h2 := hU_le y
      simp only [zero_mul, exp_zero, mul_one]; linarith
    rw [shigaDiscU_succ]
    have hadd := shigaHeatFlow_add (t := shigaStepSize b M_h n) hU_cont.aestronglyMeasurable
      hN_meas.aestronglyMeasurable hU_bdd hN_bdd x
    change shigaHeatFlow (shigaStepSize b M_h n)
        (fun y ↦ shigaDiscU γ u₀ b h M_h n m ω y +
          shigaNoiseTerm γ b h M_h n m (shigaDiscU γ u₀ b h M_h n m) ω y) x = _
    rw [hadd]
    have hUm_eq : shigaDiscU γ u₀ b h M_h n m ω = fun y ↦
        shigaHeatFlow ((m : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) y +
          shigaDiscZ γ u₀ b h M_h n m ω y := by ext y; exact ih ω y
    have hInit_meas : AEStronglyMeasurable
        (shigaHeatFlow ((m : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n)) volume := by
      by_cases hm0 : m = 0
      · subst hm0
        have heq : shigaHeatFlow ((0 : ℕ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) =
            shigaInitCutoff u₀ n := by ext y; simp
        rw [heq]; exact (continuous_shigaInitCutoff hu₀_cont n).aestronglyMeasurable
      · have hpos : 0 < (m : ℝ) * shigaStepSize b M_h n := by
          have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
          positivity
        exact (continuous_shigaHeatFlow_space_of_bounded hpos
          (continuous_shigaInitCutoff hu₀_cont n).aestronglyMeasurable hM₀).aestronglyMeasurable
    have hZ_term_meas : ∀ j ∈ range m, AEStronglyMeasurable
        (shigaHeatFlow (((m - j : ℕ) : ℝ) * shigaStepSize b M_h n)
          (shigaNoiseTerm γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω)) volume := by
      intro j hj
      have hjlt : j < m := Finset.mem_range.1 hj
      have hpos : 0 < ((m - j : ℕ) : ℝ) * shigaStepSize b M_h n := by
        have : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hjlt)
        positivity
      have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
      have hNj_meas := measurable_shigaNoiseTerm_space (γ := γ) b hh_meas M_h n j
        hUj_cont.measurable
      have hNj_bdd : ∀ y,
          |shigaNoiseTerm γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω y| ≤ B := by
        intro y
        have h1 := abs_shigaNoiseTerm_le_half (γ := γ) b hh_bdd n j
          (shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω y)
        have h2 := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω y
        have hpow : (3 / 2 : ℝ) ^ j ≤ (3 / 2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) hjlt.le
        have h3 : (3 / 2 : ℝ) ^ j * M₀ ≤ B := mul_le_mul_of_nonneg_right hpow hM₀0
        linarith
      exact (continuous_shigaHeatFlow_space_of_bounded hpos hNj_meas.aestronglyMeasurable
        hNj_bdd).aestronglyMeasurable
    have hZ_meas : AEStronglyMeasurable (shigaDiscZ γ u₀ b h M_h n m ω) volume := by
      have heq : shigaDiscZ γ u₀ b h M_h n m ω = fun y ↦
          ∑ j ∈ range m, shigaHeatFlow (((m - j : ℕ) : ℝ) * shigaStepSize b M_h n)
            (shigaNoiseTerm γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω) y := rfl
      rw [heq]
      exact Finset.aestronglyMeasurable_fun_sum (range m) hZ_term_meas
    have hC_big : (m + 1 : ℝ) * B ≥ 0 := by positivity
    have hInit_bdd : ∀ y,
        |shigaHeatFlow ((m : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) y| ≤
          ((m + 1 : ℝ) * B) * exp (0 * |y|) := fun y ↦ by
      simp only [zero_mul, exp_zero, mul_one]
      have h1 := abs_shigaHeatFlow_le_of_bounded (t := (m : ℝ) * shigaStepSize b M_h n) hM₀ y
      have h2 : M₀ ≤ B := le_mul_of_one_le_left hM₀0 (one_le_pow₀ (by norm_num))
      have h3 : B ≤ (m + 1 : ℝ) * B :=
        le_mul_of_one_le_left hB (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    have hZ_term_bdd : ∀ j ∈ range m, ∀ y,
        |shigaHeatFlow (((m - j : ℕ) : ℝ) * shigaStepSize b M_h n)
          (shigaNoiseTerm γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω) y| ≤ B := by
      intro j hj y
      have hjlt : j < m := Finset.mem_range.1 hj
      refine abs_shigaHeatFlow_le_of_bounded (fun z ↦ ?_) y
      have h1 := abs_shigaNoiseTerm_le_half (γ := γ) b hh_bdd n j
        (shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω z)
      have h2 := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω z
      have hpow : (3 / 2 : ℝ) ^ j ≤ (3 / 2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hjlt.le
      have h3 : (3 / 2 : ℝ) ^ j * M₀ ≤ B := mul_le_mul_of_nonneg_right hpow hM₀0
      linarith
    have hZ_bdd : ∀ y, |shigaDiscZ γ u₀ b h M_h n m ω y| ≤
        ((m + 1 : ℝ) * B) * exp (0 * |y|) := fun y ↦ by
      simp only [zero_mul, exp_zero, mul_one]
      calc |shigaDiscZ γ u₀ b h M_h n m ω y|
          ≤ ∑ j ∈ range m, |shigaHeatFlow (((m - j : ℕ) : ℝ) * shigaStepSize b M_h n)
              (shigaNoiseTerm γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω) y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ range m, B := Finset.sum_le_sum fun j hj ↦ hZ_term_bdd j hj y
        _ = (m : ℝ) * B := by simp
        _ ≤ (m + 1 : ℝ) * B := mul_le_mul_of_nonneg_right (by linarith) hB
    rw [hUm_eq, shigaHeatFlow_add hInit_meas hZ_meas hInit_bdd hZ_bdd x]
    have hsemi_init :
        shigaHeatFlow (shigaStepSize b M_h n)
          (shigaHeatFlow ((m : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n)) x =
        shigaHeatFlow (((m + 1 : ℕ) : ℝ) * shigaStepSize b M_h n)
          (shigaInitCutoff u₀ n) x := by
      rw [shigaHeatFlow_semigroup hδpos.le (by positivity)
        (continuous_shigaInitCutoff hu₀_cont n).aestronglyMeasurable le_rfl hM₀0
        (fun y ↦ by simpa using hM₀ y) x]
      congr 1; push_cast; ring
    have hsemi_Z :
        shigaHeatFlow (shigaStepSize b M_h n) (shigaDiscZ γ u₀ b h M_h n m ω) x =
        ∑ j ∈ range m,
          shigaHeatFlow (((m + 1 - j : ℕ) : ℝ) * shigaStepSize b M_h n)
            (shigaNoiseTerm γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω) x := by
      change shigaHeatFlow (shigaStepSize b M_h n)
          (fun y ↦ ∑ j ∈ range m,
            shigaHeatFlow (((m - j : ℕ) : ℝ) * shigaStepSize b M_h n)
              (shigaNoiseTerm γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω) y) x = _
      rw [shigaHeatFlow_sum (range m) _ hZ_term_meas hZ_term_bdd x]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.1 hj
      have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
      have hNj_meas := measurable_shigaNoiseTerm_space (γ := γ) b hh_meas M_h n j
        hUj_cont.measurable
      have hNj_bdd : ∀ y,
          |shigaNoiseTerm γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω y| ≤
            B * exp (0 * |y|) := fun y ↦ by
        simp only [zero_mul, exp_zero, mul_one]
        have h1 := abs_shigaNoiseTerm_le_half (γ := γ) b hh_bdd n j
          (shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω y)
        have h2 := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω y
        have hpow : (3 / 2 : ℝ) ^ j ≤ (3 / 2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) hjlt.le
        have h3 : (3 / 2 : ℝ) ^ j * M₀ ≤ B := mul_le_mul_of_nonneg_right hpow hM₀0
        linarith
      rw [shigaHeatFlow_semigroup hδpos.le (by positivity) hNj_meas.aestronglyMeasurable
        le_rfl hB hNj_bdd x]
      congr 1
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub]; push_cast; ring
    rw [hsemi_init, hsemi_Z, add_assoc]
    congr 1
    rw [shigaDiscZ, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul]

/-- Explicit double-sum expansion of `shigaDiscZ` into Rademacher noise channels `(ξ, η)`. -/
theorem shigaDiscZ_eq_double_sum {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n m : ℕ) (ω : ShigaCoin) (x : ℝ) :
    shigaDiscZ γ u₀ b h M_h n m ω x =
      ∑ j ∈ range m,
        (∑ k ∈ range (n + 1),
          (√(shigaStepSize b M_h n) *
            ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * shigaStepSize b M_h n) (x - y) *
              (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
                shigaBasisClamp b n k y)) * shigaXi j k ω +
         ∑ k ∈ range (n + 1),
          (√(shigaStepSize b M_h n) *
            ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * shigaStepSize b M_h n) (x - y) *
              (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) * shigaEta j k ω) := by
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  have hM₀' : ∀ y, shigaInitCutoff u₀ n y ≤ M₀ :=
    fun y ↦ (le_abs_self _).trans (hM₀ y)
  have hδpos : 0 < shigaStepSize b M_h n := shigaStepSize_pos b M_h n
  unfold shigaDiscZ
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < m := Finset.mem_range.1 hj
  set τ : ℝ := ((m - j : ℕ) : ℝ) * shigaStepSize b M_h n
  have hτpos : 0 < τ := by
    have : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hjlt)
    positivity
  have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
  have hUj_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω
  have hUj_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω
  set B : ℝ := (3 / 2 : ℝ) ^ j * M₀
  have hB0 : 0 ≤ B := by positivity
  have hint_xi : ∀ k ∈ range (n + 1), Integrable (fun y : ℝ ↦
      heatKernel τ (x - y) *
        (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
          shigaBasisClamp b n k y * shigaXi j k ω)) := fun k _ ↦ by
    have hmeas : Measurable (fun y : ℝ ↦
        shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
          shigaBasisClamp b n k y * shigaXi j k ω) :=
      (((measurable_shigaSigma γ _).comp hUj_cont.measurable).mul
        (measurable_shigaBasisClamp b n k)).mul measurable_const
    refine integrable_heatKernel_mul_of_exp_bound hτpos hmeas.aestronglyMeasurable
      (lam := 0) (C := ((n + 1 : ℝ) * B) * shigaBasisBound b n k) (fun y ↦ ?_) x
    simp only [zero_mul, exp_zero, mul_one]
    rw [abs_mul, abs_mul, abs_shigaXi, mul_one,
      abs_of_nonneg (shigaSigma_nonneg (by positivity))]
    exact mul_le_mul ((shigaSigma_le_mul (hUj_nn y)).trans
      (mul_le_mul_of_nonneg_left (hUj_le y) (by positivity)))
      (abs_shigaBasisClamp_le b n k y) (abs_nonneg _) (by positivity)
  have hint_eta : ∀ k ∈ range (n + 1), Integrable (fun y : ℝ ↦
      heatKernel τ (x - y) * (shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaEta j k ω)) :=
    fun k _ ↦ by
      have hmeas : Measurable (fun y : ℝ ↦
          shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaEta j k ω) :=
        (hUj_cont.measurable.mul (hh_meas k)).mul measurable_const
      refine integrable_heatKernel_mul_of_exp_bound hτpos hmeas.aestronglyMeasurable
        (lam := 0) (C := B * √(max M_h 0)) (fun y ↦ ?_) x
      simp only [zero_mul, exp_zero, mul_one]
      rw [abs_mul, abs_mul, abs_shigaEta, mul_one, abs_of_nonneg (hUj_nn y)]
      exact mul_le_mul (hUj_le y) (hh_bdd k y) (abs_nonneg _) hB0
  change shigaHeatFlow τ (fun y ↦ √(shigaStepSize b M_h n) *
    (∑ k ∈ range (n + 1),
      shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
        shigaBasisClamp b n k y * shigaXi j k ω +
     ∑ k ∈ range (n + 1), shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaEta j k ω)) x = _
  rw [shigaHeatFlow_const_mul, shigaHeatFlow_of_pos hτpos]
  simp_rw [mul_add, mul_sum]
  rw [integral_add (integrable_finsetSum _ hint_xi) (integrable_finsetSum _ hint_eta),
    integral_finsetSum _ hint_xi, integral_finsetSum _ hint_eta, mul_add, Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun y : ℝ ↦ heatKernel τ (x - y) *
        (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
          shigaBasisClamp b n k y * shigaXi j k ω)) =
        fun y : ℝ ↦ (heatKernel τ (x - y) *
          (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
            shigaBasisClamp b n k y)) * shigaXi j k ω := by ext y; ring
    rw [hmul, integral_mul_const, mul_assoc]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun y : ℝ ↦ heatKernel τ (x - y) *
        (shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaEta j k ω)) =
        fun y : ℝ ↦ (heatKernel τ (x - y) *
          (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) * shigaEta j k ω := by ext y; ring
    rw [hmul, integral_mul_const, mul_assoc]

end DiscreteScheme

/-! ### Section 3: Piecewise-Linear Time Interpolation and Aligned Donsker Blocks -/

section InterpolationAndWalks

/-- Piecewise-linear interpolation in time on the grid `j / N` (`N ≥ 1`). -/
def linInterpTime (N : ℕ) (F : ℕ → ℝ → ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  let u : ℝ := (N : ℝ) * (t : ℝ)
  let j : ℕ := ⌊u⌋₊
  let θ : ℝ := u - (j : ℝ)
  (1 - θ) * F j x + θ * F (j + 1) x

@[simp] lemma linInterpTime_zero (N : ℕ) (F : ℕ → ℝ → ℝ) (x : ℝ) :
    linInterpTime N F 0 x = F 0 x := by
  simp [linInterpTime]

lemma linInterpTime_node {N : ℕ} (hN : 1 ≤ N) (F : ℕ → ℝ → ℝ) (j : ℕ) {t : ℝ≥0}
    (ht : (t : ℝ) = (j : ℝ) / (N : ℝ)) (x : ℝ) :
    linInterpTime N F t x = F j x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  unfold linInterpTime
  dsimp only
  rw [ht, mul_div_cancel₀ _ hNpos.ne', Nat.floor_natCast]
  ring

lemma linInterpTime_eq_on_Icc {N : ℕ} (hN : 1 ≤ N) (F : ℕ → ℝ → ℝ) (j : ℕ)
    {t : ℝ≥0} (ht₁ : (j : ℝ) / (N : ℝ) ≤ (t : ℝ))
    (ht₂ : (t : ℝ) ≤ ((j : ℝ) + 1) / (N : ℝ)) (x : ℝ) :
    linInterpTime N F t x =
      (1 - ((N : ℝ) * (t : ℝ) - (j : ℝ))) * F j x +
        ((N : ℝ) * (t : ℝ) - (j : ℝ)) * F (j + 1) x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hu₁ : (j : ℝ) ≤ (N : ℝ) * (t : ℝ) := by
    have := (div_le_iff₀ hNpos).1 ht₁; linarith
  have hu₂ : (N : ℝ) * (t : ℝ) ≤ (j : ℝ) + 1 := by
    have := (le_div_iff₀ hNpos).1 ht₂; linarith
  rcases eq_or_lt_of_le hu₂ with heq | hlt
  · have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := Nat.cast_add_one j
    dsimp only [linInterpTime]
    rw [heq, ← hcast, Nat.floor_natCast, hcast]
    ring
  · have hfl : ⌊(N : ℝ) * (t : ℝ)⌋₊ = j :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hu₁)).2 ⟨hu₁, hlt⟩
    dsimp only [linInterpTime]
    rw [hfl]

lemma linInterpTime_nonneg {N : ℕ} {F : ℕ → ℝ → ℝ} (hF : ∀ j x, 0 ≤ F j x)
    (t : ℝ≥0) (x : ℝ) : 0 ≤ linInterpTime N F t x := by
  unfold linInterpTime
  have hu0 : 0 ≤ (N : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg N) t.2
  have hθ0 : 0 ≤ (N : ℝ) * (t : ℝ) - (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) :=
    sub_nonneg.2 (Nat.floor_le hu0)
  have hθ1 : (N : ℝ) * (t : ℝ) - (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ 1 := by
    have := Nat.lt_floor_add_one ((N : ℝ) * (t : ℝ))
    linarith
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hθ1) (hF _ x)) (mul_nonneg hθ0 (hF _ x))

lemma linInterpTime_add (N : ℕ) (F G : ℕ → ℝ → ℝ) (t : ℝ≥0) (x : ℝ) :
    linInterpTime N (fun j y ↦ F j y + G j y) t x =
      linInterpTime N F t x + linInterpTime N G t x := by
  unfold linInterpTime; ring

private lemma continuousOn_linInterpTime_strip {N : ℕ} (hN : 1 ≤ N) {F : ℕ → ℝ → ℝ}
    (hF : ∀ j, Continuous (F j)) :
    ∀ K : ℕ, ContinuousOn (fun p : ℝ≥0 × ℝ ↦ linInterpTime N F p.1 p.2)
      {p : ℝ≥0 × ℝ | (p.1 : ℝ) ≤ (K : ℝ) / (N : ℝ)} := by
  intro K
  induction K with
  | zero =>
    have hsub : {p : ℝ≥0 × ℝ | (p.1 : ℝ) ≤ ((0 : ℕ) : ℝ) / (N : ℝ)} =
        {p : ℝ≥0 × ℝ | p.1 = 0} := by
      ext p; simp only [Set.mem_ofPred_eq, Nat.cast_zero, zero_div]
      exact ⟨fun h ↦ NNReal.eq (le_antisymm h p.1.2), fun h ↦ by simp [h]⟩
    rw [hsub]
    refine ((hF 0).comp continuous_snd).continuousOn.congr fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq] at hp
    simp [hp]
  | succ K ih =>
    let S₁ : Set (ℝ≥0 × ℝ) := {p : ℝ≥0 × ℝ | (p.1 : ℝ) ≤ (K : ℝ) / (N : ℝ)}
    let S₂ : Set (ℝ≥0 × ℝ) := {p : ℝ≥0 × ℝ |
      (K : ℝ) / (N : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) / (N : ℝ)}
    have hunion : {p : ℝ≥0 × ℝ |
        (p.1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) / (N : ℝ)} = S₁ ∪ S₂ := by
      ext p
      simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        rcases le_total (p.1 : ℝ) ((K : ℝ) / (N : ℝ)) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h⟩
      · rintro (h | ⟨_, h⟩)
        · refine h.trans ?_
          exact div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N)
        · exact h
    have hcl₁ : IsClosed S₁ :=
      isClosed_le (NNReal.continuous_coe.comp continuous_fst) continuous_const
    have hcl₂ : IsClosed S₂ :=
      (isClosed_le continuous_const (NNReal.continuous_coe.comp continuous_fst)).inter
        (isClosed_le (NNReal.continuous_coe.comp continuous_fst) continuous_const)
    have hcont₂ : ContinuousOn (fun p : ℝ≥0 × ℝ ↦ linInterpTime N F p.1 p.2) S₂ := by
      have haff : Continuous (fun p : ℝ≥0 × ℝ ↦
          (1 - ((N : ℝ) * (p.1 : ℝ) - (K : ℝ))) * F K p.2 +
            ((N : ℝ) * (p.1 : ℝ) - (K : ℝ)) * F (K + 1) p.2) := by
        have hθ : Continuous (fun p : ℝ≥0 × ℝ ↦ (N : ℝ) * (p.1 : ℝ) - (K : ℝ)) :=
          (continuous_const.mul (NNReal.continuous_coe.comp continuous_fst)).sub continuous_const
        exact ((continuous_const.sub hθ).mul ((hF K).comp continuous_snd)).add
          (hθ.mul ((hF (K + 1)).comp continuous_snd))
      refine haff.continuousOn.congr fun p hp ↦ ?_
      exact linInterpTime_eq_on_Icc hN F K hp.1 (by simpa [Nat.cast_add_one] using hp.2) p.2
    rw [hunion]
    exact ih.union_of_isClosed hcont₂ hcl₁ hcl₂

lemma continuous_linInterpTime {N : ℕ} (hN : 1 ≤ N) {F : ℕ → ℝ → ℝ}
    (hF : ∀ j, Continuous (F j)) :
    Continuous (fun p : ℝ≥0 × ℝ ↦ linInterpTime N F p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  let K : ℕ := ⌊(N : ℝ) * (t₀ : ℝ)⌋₊ + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have htlt : (t₀ : ℝ) < (K : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hNpos]
    have hlt := Nat.lt_floor_add_one ((N : ℝ) * (t₀ : ℝ))
    have hcast : (K : ℝ) = (⌊(N : ℝ) * (t₀ : ℝ)⌋₊ : ℝ) + 1 := Nat.cast_add_one _
    linarith
  have hmem :
      {p : ℝ≥0 × ℝ | (p.1 : ℝ) ≤ (K : ℝ) / (N : ℝ)} ∈ 𝓝 (t₀, x₀) := by
    refine Filter.mem_of_superset
      ((isOpen_lt (NNReal.continuous_coe.comp continuous_fst) continuous_const).mem_nhds htlt) ?_
    intro p hp; exact hp.le
  exact (continuousOn_linInterpTime_strip hN hF K).continuousAt hmem

/-- Piecewise-linearly interpolated discrete stochastic convolution `Z^{(n)}(t, ω, x)`. -/
def shigaInterpZ (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : ShigaCoin) (x : ℝ) : ℝ :=
  linInterpTime (shigaStepsPerUnit b M_h n) (fun m ↦ shigaDiscZ γ u₀ b h M_h n m ω) t x

/-- Piecewise-linearly interpolated discrete solution `u^{(n)}(t, ω, x)`. -/
def shigaInterpU (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : ShigaCoin) (x : ℝ) : ℝ :=
  linInterpTime (shigaStepsPerUnit b M_h n) (fun m ↦ shigaDiscU γ u₀ b h M_h n m ω) t x

/-- Piecewise-linearly interpolated deterministic heat-flow term `P^{(n)} u_{0,n}(t, x)`. -/
def shigaInterpInit (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n : ℕ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  linInterpTime (shigaStepsPerUnit b M_h n)
    (fun m ↦ shigaHeatFlow ((m : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n)) t x

@[simp] lemma shigaInterpZ_zero (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (ω : ShigaCoin) (x : ℝ) :
    shigaInterpZ γ u₀ b h M_h n 0 ω x = 0 := by
  simp [shigaInterpZ]

@[simp] lemma shigaInterpU_zero (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (ω : ShigaCoin) (x : ℝ) :
    shigaInterpU γ u₀ b h M_h n 0 ω x = shigaInitCutoff u₀ n x := by
  simp [shigaInterpU]

lemma shigaInterpU_nonneg {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) (t : ℝ≥0) (ω : ShigaCoin) (x : ℝ) :
    0 ≤ shigaInterpU γ u₀ b h M_h n t ω x :=
  linInterpTime_nonneg (fun m y ↦ shigaDiscU_nonneg hu₀ b hh n m ω y) t x

lemma shigaInterpU_eq_init_add_Z {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) (t : ℝ≥0) (ω : ShigaCoin) (x : ℝ) :
    shigaInterpU γ u₀ b h M_h n t ω x =
      shigaInterpInit u₀ b M_h n t x + shigaInterpZ γ u₀ b h M_h n t ω x := by
  unfold shigaInterpU shigaInterpInit shigaInterpZ
  rw [← linInterpTime_add]
  congr 1
  ext m y
  exact shigaDiscU_eq_heatFlow_add_discZ hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω y

lemma continuous_shigaInterpU {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n : ℕ) (ω : ShigaCoin) :
    Continuous (fun p : ℝ≥0 × ℝ ↦ shigaInterpU γ u₀ b h M_h n p.1 ω p.2) :=
  continuous_linInterpTime (shigaStepsPerUnit_pos b M_h n) fun m ↦
    continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω

lemma continuous_shigaInterpZ {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n : ℕ) (ω : ShigaCoin) :
    Continuous (fun p : ℝ≥0 × ℝ ↦ shigaInterpZ γ u₀ b h M_h n p.1 ω p.2) := by
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  refine continuous_linInterpTime (shigaStepsPerUnit_pos b M_h n) fun m ↦ ?_
  have hsub : shigaDiscZ γ u₀ b h M_h n m ω = fun x ↦
      shigaDiscU γ u₀ b h M_h n m ω x -
        shigaHeatFlow ((m : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x := by
    ext x
    have hd := shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
      hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω x
    linarith
  rw [hsub]
  refine (continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω).sub ?_
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : shigaHeatFlow ((0 : ℕ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) =
        shigaInitCutoff u₀ n := by ext x; simp
    rw [h0]
    exact continuous_shigaInitCutoff hu₀_cont n
  · have hpos : 0 < (m : ℝ) * shigaStepSize b M_h n := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
      have := shigaStepSize_pos b M_h n
      positivity
    exact continuous_shigaHeatFlow_space_of_bounded hpos
      (continuous_shigaInitCutoff hu₀_cont n).aestronglyMeasurable hM₀

/-- Aligned unit-time Donsker walk block `m` for noise mode `k` of the first channel `β`. -/
def shigaBetaBlock (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) (ω : ShigaCoin) : C(unitInterval, ℝ) :=
  donskerWalk (shigaStepsPerUnit b M_h n)
    (fun i ω' ↦ shigaXi (m * shigaStepsPerUnit b M_h n + i) k ω') ω

/-- Aligned unit-time Donsker walk block `m` for noise mode `k` of the second channel `w`. -/
def shigaWBlock (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) (ω : ShigaCoin) : C(unitInterval, ℝ) :=
  donskerWalk (shigaStepsPerUnit b M_h n)
    (fun i ω' ↦ shigaEta (m * shigaStepsPerUnit b M_h n + i) k ω') ω

@[simp] lemma shigaBetaBlock_apply_zero (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) (ω : ShigaCoin) :
    shigaBetaBlock b M_h n k m ω 0 = 0 :=
  donskerWalk_apply_zero _ _ _

@[simp] lemma shigaWBlock_apply_zero (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) (ω : ShigaCoin) :
    shigaWBlock b M_h n k m ω 0 = 0 :=
  donskerWalk_apply_zero _ _ _

lemma measurable_shigaBetaBlock (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) : Measurable (shigaBetaBlock b M_h n k m) :=
  measurable_donskerWalk fun _ ↦ measurable_shigaXi _ k

lemma measurable_shigaWBlock (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) : Measurable (shigaWBlock b M_h n k m) :=
  measurable_donskerWalk fun _ ↦ measurable_shigaEta _ k

end InterpolationAndWalks

end ProbabilityTheory.Shiga
