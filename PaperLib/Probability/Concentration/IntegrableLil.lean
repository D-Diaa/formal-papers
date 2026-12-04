module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Hartman–Wintner Upper Law of the Iterated Logarithm for $L^2$ I.I.D. Sequences

This module proves the Hartman–Wintner upper law of the iterated logarithm (under standard Lean
axioms) for mutually independent, identically distributed, centered real random variables and
finite-dimensional real inner-product random vectors with finite second moment (`MemLp (X 0) 2 μ`):

1. **Level-$\sqrt{i}$ truncation and Borel–Cantelli tail control**: splitting $X_i = Y_i + W_i$ at
   threshold $\sqrt{i}$ gives
   $\sum_{i = 0}^\infty \mu(\{|X_i| > \sqrt{i}\}) \le 1 + \mathbb{E}[X_0^2] < \infty$,
   so $W_i(\omega) = 0$ eventually almost surely, while the centering bias
   $\sum_{i < n} |\mathbb{E}[W_i]|$ is $O(\sqrt{n}) = O(\sqrt{n \log \log n})$.
2. **Dyadic secondary truncation, Ottaviani–Bernstein, and Tonelli shell summation**: on dyadic
   blocks $[2^k, 2^{k + 1})$ ($k \ge 8$), splitting the centered truncated variables at
   $a_k = \sqrt{2^{k + 1} / \log k}$ separates a uniformly bounded component (controlled by
   Ottaviani's maximal inequality and Bennett/Bernstein exponential concentration at rate
   $O(k^{-2})$) from an $L^2$ shell component $\{a_k < |X_i| \le \sqrt{i}\}$ (controlled by
   Ottaviani's maximal inequality, Chebyshev's inequality, and Tonelli's theorem with geometric
   shell overlap multiplicity at most $2$).
3. **Scalar and finite-dimensional inner-product upper LIL**: establishes almost-sure eventual
   bounds $|S_n(\omega)| \le C \sqrt{n \log \log n}$ for scalar sequences and
   $\|S_n(\omega)\| \le C \sqrt{n \log \log n}$ (plus uniform linear-form bounds) for
   finite-dimensional inner-product random vectors, accompanied by a concrete `[Nontrivial]`
   product-space witness.

## Main declarations

- `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_sum_range_le_of_memLp_two`: scalar
  Hartman–Wintner upper LIL for centered i.i.d. $L^2$ sequences.
- `ProbabilityTheory.iIndepFun.exists_ae_eventually_norm_sum_range_le_of_memLp_two`,
  `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_inner_sum_range_le_of_memLp_two`:
  finite-dimensional real inner-product norm and uniform linear-form upper LIL for centered
  i.i.d. $L^2$ random vectors.
- `ProbabilityTheory.exists_nontrivial_integrable_lil_witness`: concrete `[Nontrivial]` scalar and
  planar product-space witness under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### 1. Level-$\sqrt{i}$ truncation and Borel–Cantelli tail bounds -/

section TruncatedTailBounds

private noncomputable def truncSqRt (i : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ Real.sqrt (i : ℝ) then x else 0

private noncomputable def tailSqRt (i : ℕ) (x : ℝ) : ℝ :=
  if Real.sqrt (i : ℝ) < |x| then x else 0

private lemma measurable_truncSqRt (i : ℕ) : Measurable (truncSqRt i) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

private lemma measurable_tailSqRt (i : ℕ) : Measurable (tailSqRt i) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_id measurable_const

private lemma truncSqRt_add_tailSqRt (i : ℕ) (x : ℝ) :
    truncSqRt i x + tailSqRt i x = x := by
  simp only [truncSqRt, tailSqRt]
  split_ifs with h1 h2
  · linarith
  · simp
  · simp
  · linarith

private lemma abs_truncSqRt_le_abs (i : ℕ) (x : ℝ) : |truncSqRt i x| ≤ |x| := by
  simp only [truncSqRt]; split_ifs <;> simp

private lemma abs_tailSqRt_le_abs (i : ℕ) (x : ℝ) : |tailSqRt i x| ≤ |x| := by
  simp only [tailSqRt]; split_ifs <;> simp

private lemma integrable_comp_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X μ) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hle : ∀ x, |φ x| ≤ |x|) :
    Integrable (fun ω ↦ φ (X ω)) μ :=
  hX.norm.mono (hφ.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hle (X ω))

private lemma integrable_comp_sq_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hle : ∀ x, |φ x| ≤ |x|) :
    Integrable (fun ω ↦ φ (X ω) ^ 2) μ :=
  hX.integrable_sq.mono ((hφ.pow_const 2).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_sq, Real.norm_eq_abs, abs_sq]
      rw [← sq_abs (φ (X ω)), ← sq_abs (X ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle (X ω)) 2)

private lemma tsum_nat_add_eq_tsum_ite (f : ℕ → ℝ≥0∞) (k₀ : ℕ) :
    (∑' m : ℕ, f (k₀ + m)) = ∑' k : ℕ, if k₀ ≤ k then f k else 0 := by
  have h := (add_right_injective k₀).tsum_eq (f := fun k ↦ if k₀ ≤ k then f k else 0) fun k hk ↦ by
    by_cases hle : k₀ ≤ k
    · exact ⟨k - k₀, Nat.add_sub_of_le hle⟩
    · exfalso
      apply hk
      simp [hle]
  simpa using h

private lemma abs_tailSqRt_le_sq_div_sqrt {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    |tailSqRt i x| ≤ x ^ 2 / Real.sqrt (i : ℝ) := by
  have hi_pos : (0 : ℝ) < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  simp only [tailSqRt]
  split_ifs with h
  · rw [le_div_iff₀ hi_pos, ← sq_abs]
    nlinarith [abs_nonneg x]
  · rw [abs_zero]
    positivity

private lemma tsum_measure_nat_add_one_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg : AEMeasurable g μ) :
    (∑' m : ℕ, μ {ω : Ω | (m + 1 : ℝ) ≤ g ω}) ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
  let g₀ : Ω → ℝ := hg.mk g
  have hg₀_meas : Measurable g₀ := hg.measurable_mk
  have hg₀_ae : g =ᵐ[μ] g₀ := hg.ae_eq_mk
  have hmeas_set : ∀ m : ℕ, MeasurableSet {ω : Ω | (m + 1 : ℝ) ≤ g₀ ω} := fun m ↦
    measurableSet_le measurable_const hg₀_meas
  have hset_eq : ∀ m : ℕ, μ {ω : Ω | (m + 1 : ℝ) ≤ g ω} = μ {ω : Ω | (m + 1 : ℝ) ≤ g₀ ω} := by
    intro m
    refine measure_congr ?_
    filter_upwards [hg₀_ae] with ω hω
    simp [hω]
  have hpt : ∀ ω : Ω,
      (∑' m : ℕ, ({x : Ω | (m + 1 : ℝ) ≤ g₀ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω)) ≤
        ENNReal.ofReal (g₀ ω) := by
    intro ω
    by_cases hnonneg : 0 ≤ g₀ ω
    · let N : ℕ := Nat.floor (g₀ ω)
      have h_ind : ∀ m : ℕ,
          {x : Ω | (m + 1 : ℝ) ≤ g₀ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
            if m < N then 1 else 0 := by
        intro m
        by_cases hm : m < N
        · have hle : (m + 1 : ℝ) ≤ g₀ ω := by
            have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
            push_cast at hm1
            exact hm1.trans (Nat.floor_le hnonneg)
          simp [Set.indicator_of_mem, hle, hm]
        · have hlt : g₀ ω < (m + 1 : ℝ) := by
            have h1 : g₀ ω < (N : ℝ) + 1 := Nat.lt_floor_add_one (g₀ ω)
            have h2 : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by
              have : N ≤ m := not_lt.mp hm
              exact_mod_cast Nat.succ_le_succ this
            linarith
          simp [Set.indicator_of_notMem, not_le.mpr hlt, hm]
      simp_rw [h_ind]
      have htsum_eq : (∑' m : ℕ, if m < N then (1 : ℝ≥0∞) else 0) = (N : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · rw [Finset.sum_congr rfl fun m hm ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hm) h]
          simp
        · intro m hm
          rw [Finset.mem_range, not_lt] at hm
          simp [not_lt.mpr hm]
      rw [htsum_eq, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le hnonneg)
    · have hneg : g₀ ω < 0 := not_le.mp hnonneg
      have hzero : ∀ m : ℕ,
          {x : Ω | (m + 1 : ℝ) ≤ g₀ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 0 := by
        intro m
        have hnot : ¬ ((m + 1 : ℝ) ≤ g₀ ω) := by
          have : (0 : ℝ) < (m + 1 : ℝ) := by positivity
          linarith
        simp [Set.indicator_of_notMem, hnot]
      simp [hzero]
  have h_lint_eq : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ = ∫⁻ ω, ENNReal.ofReal (g₀ ω) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hg₀_ae] with ω hω
    simp [hω]
  calc
    (∑' m : ℕ, μ {ω : Ω | (m + 1 : ℝ) ≤ g ω})
      = ∑' m : ℕ, μ {ω : Ω | (m + 1 : ℝ) ≤ g₀ ω} := by simp_rw [hset_eq]
    _ = ∑' m : ℕ, ∫⁻ ω, {x : Ω | (m + 1 : ℝ) ≤ g₀ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
        congr 1; ext m
        rw [lintegral_indicator (hmeas_set m), setLIntegral_const, one_mul]
    _ = ∫⁻ ω, ∑' m : ℕ,
          {x : Ω | (m + 1 : ℝ) ≤ g₀ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ :=
        (lintegral_tsum fun m ↦ (measurable_const.indicator (hmeas_set m)).aemeasurable).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (g₀ ω) ∂μ := lintegral_mono hpt
    _ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := h_lint_eq.symm

private lemma ae_eventually_tailSqRt_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, tailSqRt i (X i ω) = 0 := by
  let A : ℕ → Set Ω := fun i ↦ {ω : Ω | Real.sqrt (i : ℝ) < |X i ω|}
  have hA_eq : ∀ i : ℕ, μ (A i) = μ {ω : Ω | Real.sqrt (i : ℝ) < |X 0 ω|} := fun i ↦ by
    have hset : MeasurableSet {x : ℝ | Real.sqrt (i : ℝ) < |x|} :=
      measurableSet_lt measurable_const measurable_norm
    simpa [A, Set.preimage] using (hident i).measure_mem_eq hset
  have hsub : ∀ m : ℕ,
      {ω : Ω | Real.sqrt ((m + 1 : ℕ) : ℝ) < |X 0 ω|} ⊆ {ω : Ω | (m + 1 : ℝ) ≤ X 0 ω ^ 2} := by
    intro m ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 < |X 0 ω| ^ 2 :=
      pow_lt_pow_left₀ hω (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (Nat.cast_nonneg _), sq_abs, Nat.cast_add, Nat.cast_one] at h1
    exact h1.le
  have hsq_int : Integrable (fun ω ↦ X 0 ω ^ 2) μ := hX0.integrable_sq
  have h_fin : ∫⁻ ω, ENNReal.ofReal (X 0 ω ^ 2) ∂μ < ∞ := by
    have h_enorm : (fun ω ↦ ENNReal.ofReal (X 0 ω ^ 2)) = fun ω ↦ ‖X 0 ω ^ 2‖ₑ := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [h_enorm]
    exact hsq_int.hasFiniteIntegral
  have hsum_shift : (∑' m : ℕ, μ (A (m + 1))) < ∞ := by
    calc
      (∑' m : ℕ, μ (A (m + 1)))
        = ∑' m : ℕ, μ {ω : Ω | Real.sqrt ((m + 1 : ℕ) : ℝ) < |X 0 ω|} := by simp_rw [hA_eq]
      _ ≤ ∑' m : ℕ, μ {ω : Ω | (m + 1 : ℝ) ≤ X 0 ω ^ 2} :=
          tsum_le_tsum fun m ↦ measure_mono (hsub m)
      _ ≤ ∫⁻ ω, ENNReal.ofReal (X 0 ω ^ 2) ∂μ :=
          tsum_measure_nat_add_one_le_lintegral hsq_int.aemeasurable
      _ < ∞ := h_fin
  have hsum_all : (∑' i : ℕ, μ (A i)) ≠ ∞ := by
    rw [tsum_eq_add_tsum_ite (0 : ℕ)]
    refine ENNReal.add_ne_top.mpr ⟨measure_ne_top μ (A 0), ?_⟩
    convert hsum_shift.ne using 1
    have h1 : (fun m : ℕ ↦ μ (A (m + 1))) = fun m : ℕ ↦ μ (A (1 + m)) := by
      ext m; rw [Nat.add_comm m 1]
    rw [h1, tsum_nat_add_eq_tsum_ite (fun k ↦ μ (A k)) 1]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [hk]
  filter_upwards [ae_eventually_notMem hsum_all] with ω hω
  refine hω.mono fun i hi ↦ ?_
  simp only [A, Set.mem_ofPred_eq, not_lt] at hi
  simp [tailSqRt, not_lt.mpr hi]

private lemma ae_eventually_abs_sum_tailSqRt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, tailSqRt i (X i ω)| ≤
        1 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hll_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_one_le_log_log] with n hn
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg n) hn)
  filter_upwards [ae_eventually_tailSqRt_eq_zero hident hX0] with ω hω
  obtain ⟨I, hI⟩ := eventually_atTop.mp hω
  let B : ℝ := ∑ i ∈ Finset.range I, |tailSqRt i (X i ω)|
  filter_upwards [eventually_ge_atTop I, hll_top.eventually_ge_atTop B] with n hnI hnB
  have hsum_eq : ∑ i ∈ Finset.range n, tailSqRt i (X i ω) =
      ∑ i ∈ Finset.range I, tailSqRt i (X i ω) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hnI) fun i _ hiI ↦ ?_
    rw [Finset.mem_range, not_lt] at hiI
    exact hI i hiI
  rw [hsum_eq, one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans hnB

private lemma abs_integral_tailSqRt_zero_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX0 : MemLp X 2 μ) :
    |∫ ω, tailSqRt 0 (X ω) ∂μ| ≤ ∫ ω, X ω ^ 2 ∂μ + 1 := by
  have hW_int := integrable_comp_of_abs_le (hX0.integrable one_le_two)
    (measurable_tailSqRt 0) (abs_tailSqRt_le_abs 0)
  have hpt : ∀ ω : Ω, |tailSqRt 0 (X ω)| ≤ X ω ^ 2 + 1 := fun ω ↦ by
    calc
      |tailSqRt 0 (X ω)| ≤ |X ω| := abs_tailSqRt_le_abs 0 (X ω)
      _ ≤ |X ω| ^ 2 + 1 := by nlinarith [sq_nonneg (|X ω| - 1)]
      _ = X ω ^ 2 + 1 := by rw [sq_abs]
  calc
    |∫ ω, tailSqRt 0 (X ω) ∂μ| ≤ ∫ ω, |tailSqRt 0 (X ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (X ω ^ 2 + 1) ∂μ :=
        integral_mono hW_int.abs (hX0.integrable_sq.add (integrable_const 1)) hpt
    _ = ∫ ω, X ω ^ 2 ∂μ + 1 := by rw [integral_add hX0.integrable_sq (integrable_const 1)]; simp

private lemma abs_integral_tailSqRt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) {i : ℕ} (hi : 1 ≤ i) :
    |∫ ω, tailSqRt i (X i ω) ∂μ| ≤ (∫ ω, X 0 ω ^ 2 ∂μ) / Real.sqrt (i : ℝ) := by
  have hXi_mem : MemLp (X i) 2 μ := (hident i).symm.memLp_snd hX0
  have hW_int := integrable_comp_of_abs_le (hXi_mem.integrable one_le_two)
    (measurable_tailSqRt i) (abs_tailSqRt_le_abs i)
  calc
    |∫ ω, tailSqRt i (X i ω) ∂μ| ≤ ∫ ω, |tailSqRt i (X i ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, X i ω ^ 2 / Real.sqrt (i : ℝ) ∂μ :=
        integral_mono hW_int.abs (hXi_mem.integrable_sq.div_const _) fun ω ↦
          abs_tailSqRt_le_sq_div_sqrt hi (X i ω)
    _ = (∫ ω, X i ω ^ 2 ∂μ) / Real.sqrt (i : ℝ) := integral_div _ _
    _ = (∫ ω, X 0 ω ^ 2 ∂μ) / Real.sqrt (i : ℝ) := by rw [(hident i).sq.integral_eq]

private lemma inv_sqrt_le_two_mul_sub_sqrt {i : ℕ} (hi : 1 ≤ i) :
    1 / Real.sqrt (i : ℝ) ≤ 2 * (Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) := by
  have hi_pos : (0 : ℝ) < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hprev_nn : 0 ≤ Real.sqrt ((i - 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hprev_le : Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ Real.sqrt (i : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le i 1)
  have hsum_pos : 0 < Real.sqrt (i : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ) := by linarith
  have hdiff_sq :
      (Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) *
        (Real.sqrt (i : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ)) = 1 := by
    have h1 : Real.sqrt (i : ℝ) ^ 2 - Real.sqrt ((i - 1 : ℕ) : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        Nat.cast_sub hi, Nat.cast_one]
      ring
    linarith
  calc
    1 / Real.sqrt (i : ℝ) ≤ 2 / (Real.sqrt (i : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ hi_pos hsum_pos]; linarith
    _ = 2 * (Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) := by
      rw [div_eq_iff hsum_pos.ne']; linarith

private lemma sum_Ico_one_inv_sqrt_le (n : ℕ) :
    (∑ i ∈ Finset.Ico 1 n, 1 / Real.sqrt (i : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
  rcases le_or_gt n 1 with hn1 | hn1
  · rw [Finset.Ico_eq_empty_of_le hn1, Finset.sum_empty]
    positivity
  · have h_tel : ∀ m : ℕ, 1 ≤ m →
        (∑ i ∈ Finset.Ico 1 m, 1 / Real.sqrt (i : ℝ)) ≤ 2 * Real.sqrt ((m - 1 : ℕ) : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk]
        have hstep := inv_sqrt_le_two_mul_sub_sqrt hk
        have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub]; linarith
    exact (h_tel n (by omega)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1))
        (by norm_num))

private lemma sum_range_abs_integral_tailSqRt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) {n : ℕ} (hn : 16 ≤ n) :
    (∑ i ∈ Finset.range n, |∫ ω, tailSqRt i (X i ω) ∂μ|) ≤
      (3 * (∫ ω, X 0 ω ^ 2 ∂μ) + 1) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let σ₀sq : ℝ := ∫ ω, X 0 ω ^ 2 ∂μ
  have hσ₀sq_nn : 0 ≤ σ₀sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hll_ge : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := (one_lt_log_log_of_sixteen_le hn).le
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg n) hll_ge)
  have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h_rest : (∑ i ∈ Finset.Ico 1 n, |∫ ω, tailSqRt i (X i ω) ∂μ|) ≤
      σ₀sq * (2 * Real.sqrt (n : ℝ)) := by
    calc
      (∑ i ∈ Finset.Ico 1 n, |∫ ω, tailSqRt i (X i ω) ∂μ|)
        ≤ ∑ i ∈ Finset.Ico 1 n, σ₀sq / Real.sqrt (i : ℝ) :=
            Finset.sum_le_sum fun i hi ↦
              abs_integral_tailSqRt_le hident hX0 (Finset.mem_Ico.mp hi).1
      _ = σ₀sq * ∑ i ∈ Finset.Ico 1 n, 1 / Real.sqrt (i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ σ₀sq * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_one_inv_sqrt_le n) hσ₀sq_nn
  calc
    |∫ ω, tailSqRt 0 (X 0 ω) ∂μ| + ∑ i ∈ Finset.Ico 1 n, |∫ ω, tailSqRt i (X i ω) ∂μ|
      ≤ (σ₀sq + 1) + σ₀sq * (2 * Real.sqrt (n : ℝ)) :=
        add_le_add (abs_integral_tailSqRt_zero_le hX0) h_rest
    _ ≤ (σ₀sq + 1) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) +
          2 * σ₀sq * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by nlinarith
    _ = (3 * σ₀sq + 1) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring

end TruncatedTailBounds

/-! ### 2. Dyadic secondary truncation, Ottaviani–Bernstein, and Tonelli shell bounds -/

section DyadicBlockSplitting

private noncomputable def dyadicThresh (k : ℕ) : ℝ :=
  Real.sqrt ((2 ^ (k + 1) : ℝ) / Real.log (k : ℝ))

private noncomputable def smallTrunc (k i : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ min (dyadicThresh k) (Real.sqrt (i : ℝ)) then x else 0

private noncomputable def shellTrunc (k i : ℕ) (x : ℝ) : ℝ :=
  if dyadicThresh k < |x| ∧ |x| ≤ Real.sqrt (i : ℝ) then x else 0

private noncomputable def truncVar {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (μ : Measure Ω) (i : ℕ) (ω : Ω) : ℝ :=
  truncSqRt i (X i ω) - ∫ ω', truncSqRt i (X i ω') ∂μ

private noncomputable def smallVar {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (μ : Measure Ω) (k i : ℕ) (ω : Ω) : ℝ :=
  smallTrunc k i (X i ω) - ∫ ω', smallTrunc k i (X i ω') ∂μ

private noncomputable def shellVar {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (μ : Measure Ω) (k i : ℕ) (ω : Ω) : ℝ :=
  shellTrunc k i (X i ω) - ∫ ω', shellTrunc k i (X i ω') ∂μ

private lemma two_lt_log_of_eight_le {k : ℕ} (hk : 8 ≤ k) : 2 < Real.log (k : ℝ) := by
  have hexp2 : Real.exp 2 < (8 : ℝ) := by
    calc
      Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (27183 / 10000 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos _).le
            (by norm_num)
      _ < (8 : ℝ) := by norm_num
  have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp2.trans_le hk8)

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < (2 : ℝ) := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      calc
        (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
        _ = (2 : ℝ) ^ 2 := by norm_num
    exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hsq
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

private lemma dyadicThresh_pos {k : ℕ} (hk : 8 ≤ k) : 0 < dyadicThresh k := by
  have hlog : 0 < Real.log (k : ℝ) := lt_trans zero_lt_two (two_lt_log_of_eight_le hk)
  exact Real.sqrt_pos.mpr (div_pos (by positivity) hlog)

private lemma measurable_smallTrunc (k i : ℕ) : Measurable (smallTrunc k i) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

private lemma measurable_shellTrunc (k i : ℕ) : Measurable (shellTrunc k i) :=
  Measurable.ite
    ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const))
    measurable_id measurable_const

private lemma smallTrunc_add_shellTrunc (k i : ℕ) (x : ℝ) :
    smallTrunc k i x + shellTrunc k i x = truncSqRt i x := by
  simp only [smallTrunc, shellTrunc, truncSqRt]
  by_cases h1 : |x| ≤ dyadicThresh k
  · by_cases h2 : |x| ≤ Real.sqrt (i : ℝ)
    · simp [le_min h1 h2, not_lt.mpr h1, h2]
    · have hnot : ¬ (|x| ≤ min (dyadicThresh k) (Real.sqrt (i : ℝ))) := by
        rw [le_min_iff]; tauto
      simp [hnot, h2]
  · by_cases h2 : |x| ≤ Real.sqrt (i : ℝ)
    · have hnot : ¬ (|x| ≤ min (dyadicThresh k) (Real.sqrt (i : ℝ))) := by
        rw [le_min_iff]; tauto
      simp [hnot, lt_of_not_ge h1, h2]
    · have hnot : ¬ (|x| ≤ min (dyadicThresh k) (Real.sqrt (i : ℝ))) := by
        rw [le_min_iff]; tauto
      simp [hnot, h2]

private lemma abs_smallTrunc_le_dyadicThresh {k : ℕ} (hk : 8 ≤ k) (i : ℕ) (x : ℝ) :
    |smallTrunc k i x| ≤ dyadicThresh k := by
  simp only [smallTrunc]
  split_ifs with h
  · exact (le_min_iff.mp h).1
  · rw [abs_zero]; exact (dyadicThresh_pos hk).le

private lemma abs_smallTrunc_le_abs (k i : ℕ) (x : ℝ) : |smallTrunc k i x| ≤ |x| := by
  simp only [smallTrunc]; split_ifs <;> simp

private lemma abs_shellTrunc_le_abs (k i : ℕ) (x : ℝ) : |shellTrunc k i x| ≤ |x| := by
  simp only [shellTrunc]; split_ifs <;> simp

private lemma integrable_centered_sq_and_var_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_sq : Integrable (fun ω ↦ f ω ^ 2) μ) :
    Integrable (fun ω ↦ (f ω - ∫ ω', f ω' ∂μ) ^ 2) μ ∧
      ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have hf_mem : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf_meas).mpr hf_sq
  have hf_int : Integrable f μ := hf_mem.integrable one_le_two
  set m : ℝ := ∫ ω', f ω' ∂μ
  have hc_mem : MemLp (fun ω ↦ f ω - m) 2 μ := hf_mem.sub (memLp_const m)
  have hc_sq : Integrable (fun ω ↦ (f ω - m) ^ 2) μ := hc_mem.integrable_sq
  have hid : ∀ ω : Ω, (f ω - m) ^ 2 = f ω ^ 2 - 2 * m * f ω + m ^ 2 := fun _ ↦ by ring
  have h1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) μ := hf_sq.sub (hf_int.const_mul (2 * m))
  have h_eq : ∫ ω, (f ω - m) ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - m ^ 2 := by
    simp_rw [hid]
    rw [integral_add h1 (integrable_const (m ^ 2)),
      integral_sub hf_sq (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    dsimp only [m]
    ring
  exact ⟨hc_sq, by linarith [sq_nonneg m]⟩

private lemma truncVar_eq_smallVar_add_shellVar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hX0 : MemLp (X 0) 2 μ)
    (k i : ℕ) (ω : Ω) :
    truncVar X μ i ω = smallVar X μ k i ω + shellVar X μ k i ω := by
  have hXi_int : Integrable (X i) μ := ((hident i).symm.memLp_snd hX0).integrable one_le_two
  have hU_int := integrable_comp_of_abs_le hXi_int (measurable_smallTrunc k i)
    (abs_smallTrunc_le_abs k i)
  have hZ_int := integrable_comp_of_abs_le hXi_int (measurable_shellTrunc k i)
    (abs_shellTrunc_le_abs k i)
  have hint_eq : ∫ ω', truncSqRt i (X i ω') ∂μ =
      (∫ ω', smallTrunc k i (X i ω') ∂μ) + ∫ ω', shellTrunc k i (X i ω') ∂μ := by
    have hfn : (fun ω' ↦ truncSqRt i (X i ω')) =
        fun ω' ↦ smallTrunc k i (X i ω') + shellTrunc k i (X i ω') :=
      funext fun ω' ↦ (smallTrunc_add_shellTrunc k i (X i ω')).symm
    rw [hfn, integral_add hU_int hZ_int]
  dsimp only [truncVar, smallVar, shellVar]
  rw [← smallTrunc_add_shellTrunc k i (X i ω), hint_eq]
  ring

private lemma measureReal_smallBlock_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) {k : ℕ} (hk : 8 ≤ k) :
    let S : ℝ := (∫ ω, X 0 ω ^ 2 ∂μ) + 1
    μ.real {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
      8 * S * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
        |∑ i ∈ Finset.range n, smallVar X μ k i ω|} ≤
      (8 / 3 : ℝ) * (k : ℝ) ^ (-2 : ℝ) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  intro S
  let Nk : ℕ := 2 ^ (k + 1)
  have hNk_pos : (0 : ℝ) < (Nk : ℝ) := by dsimp only [Nk]; positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_two (two_lt_log_of_eight_le hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ₀_nn : 0 ≤ ∫ ω, X 0 ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hS_ge_one : 1 ≤ S := by dsimp only [S]; linarith
  have hS_pos : 0 < S := by linarith
  let b : ℝ := 2 * dyadicThresh k
  have hb_pos : 0 < b := mul_pos two_pos (dyadicThresh_pos hk)
  have hU_meas : ∀ i, AEMeasurable (smallVar X μ k i) μ := fun i ↦
    ((measurable_smallTrunc k i).sub measurable_const).comp_aemeasurable
      (hident i).aestronglyMeasurable_fst.aemeasurable
  have hU_indep : iIndepFun (smallVar X μ k) μ :=
    hind.comp (fun i x ↦ smallTrunc k i x - ∫ ω', smallTrunc k i (X i ω') ∂μ)
      fun i ↦ (measurable_smallTrunc k i).sub measurable_const
  have hU_props : ∀ i,
      (∫ ω, smallVar X μ k i ω ∂μ = 0) ∧
      (∀ ω, |smallVar X μ k i ω| ≤ b) ∧
      (∫ ω, smallVar X μ k i ω ^ 2 ∂μ ≤ S ^ 2) := by
    intro i
    have hXi_mem : MemLp (X i) 2 μ := (hident i).symm.memLp_snd hX0
    have hU0_int := integrable_comp_of_abs_le (hXi_mem.integrable one_le_two)
      (measurable_smallTrunc k i) (abs_smallTrunc_le_abs k i)
    have hU0_sq := integrable_comp_sq_of_abs_le hXi_mem
      (measurable_smallTrunc k i) (abs_smallTrunc_le_abs k i)
    obtain ⟨_, hc_var⟩ := integrable_centered_sq_and_var_le hU0_int.aestronglyMeasurable hU0_sq
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [smallVar]
      rw [integral_sub hU0_int (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
        one_mul, sub_self]
    · intro ω
      have hm_le : |∫ ω', smallTrunc k i (X i ω') ∂μ| ≤ dyadicThresh k := by
        calc
          |∫ ω', smallTrunc k i (X i ω') ∂μ|
            ≤ ∫ ω', |smallTrunc k i (X i ω')| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _ω', dyadicThresh k ∂μ :=
              integral_mono hU0_int.abs (integrable_const _) fun ω' ↦
                abs_smallTrunc_le_dyadicThresh hk i (X i ω')
          _ = dyadicThresh k := by simp
      calc
        |smallVar X μ k i ω|
          ≤ |smallTrunc k i (X i ω)| + |∫ ω', smallTrunc k i (X i ω') ∂μ| := abs_sub _ _
        _ ≤ dyadicThresh k + dyadicThresh k :=
            add_le_add (abs_smallTrunc_le_dyadicThresh hk i (X i ω)) hm_le
        _ = b := by dsimp only [b]; ring
    · have h0_le_Xi : ∫ ω, smallTrunc k i (X i ω) ^ 2 ∂μ ≤ ∫ ω, X i ω ^ 2 ∂μ := by
        refine integral_mono hU0_sq hXi_mem.integrable_sq fun ω ↦ ?_
        rw [← sq_abs (smallTrunc k i (X i ω)), ← sq_abs (X i ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_smallTrunc_le_abs k i (X i ω)) 2
      have hσ_le : ∫ ω, X 0 ω ^ 2 ∂μ ≤ S ^ 2 := by dsimp only [S]; nlinarith
      exact hc_var.trans (h0_le_Xi.trans ((hident i).sq.integral_eq.le.trans hσ_le))
  let α : ℝ := 2 * S * Real.sqrt (Nk : ℝ)
  let β : ℝ := 6 * S * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ))
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hαβ_le : α + β ≤ 8 * S * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) := by
    have hsqrt_le : Real.sqrt (Nk : ℝ) ≤ Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) :=
      Real.sqrt_le_sqrt
        (le_mul_of_one_le_right hNk_pos.le (by linarith [two_lt_log_of_eight_le hk]))
    dsimp only [α, β]; nlinarith
  have htail : ∀ j ≤ Nk,
      μ.real {ω : Ω | α ≤ ‖∑ i ∈ Finset.Ico j Nk, smallVar X μ k i ω‖} ≤ 1 / 4 := by
    intro j hj
    let s : Finset ℕ := Finset.Ico j Nk
    have hmem_s : ∀ i ∈ s, MemLp (smallVar X μ k i) 2 μ := fun i _ ↦
      MemLp.of_bound (hU_meas i).aestronglyMeasurable b
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using (hU_props i).2.1 ω)
    have hsum_sq : Integrable (fun ω ↦ ‖∑ i ∈ s, smallVar X μ k i ω‖ ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using (memLp_finsetSum s hmem_s).integrable_sq
    have hortho : ∫ ω, ‖∑ i ∈ s, smallVar X μ k i ω‖ ^ 2 ∂μ =
        ∑ i ∈ s, ∫ ω, ‖smallVar X μ k i ω‖ ^ 2 ∂μ :=
      TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hmem_s (fun i _ ↦ (hU_props i).1)
        fun i _ m _ him ↦ hU_indep.indepFun him
    have hvar_sum : ∫ ω, ‖∑ i ∈ s, smallVar X μ k i ω‖ ^ 2 ∂μ ≤ (Nk : ℝ) * S ^ 2 := by
      rw [hortho]
      calc
        ∑ i ∈ s, ∫ ω, ‖smallVar X μ k i ω‖ ^ 2 ∂μ
          = ∑ i ∈ s, ∫ ω, smallVar X μ k i ω ^ 2 ∂μ := by simp only [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _i ∈ s, S ^ 2 := Finset.sum_le_sum fun i _ ↦ (hU_props i).2.2
        _ = (s.card : ℝ) * S ^ 2 := by simp
        _ ≤ (Nk : ℝ) * S ^ 2 := by
            gcongr; exact_mod_cast (show s.card ≤ Nk by rw [Nat.card_Ico]; omega)
    have hα_sq : α ^ 2 = 4 * (Nk : ℝ) * S ^ 2 := by
      dsimp only [α]; rw [mul_pow, mul_pow, Real.sq_sqrt hNk_pos.le]; ring
    have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hsum_sq hα_pos
    have hreal : μ.real {ω : Ω | α ≤ ‖∑ i ∈ s, smallVar X μ k i ω‖} ≤
        (∫ ω, ‖∑ i ∈ s, smallVar X μ k i ω‖ ^ 2 ∂μ) / α ^ 2 := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦
        sq_nonneg _) (sq_pos_of_pos hα_pos).le)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    calc
      μ.real {ω : Ω | α ≤ ‖∑ i ∈ s, smallVar X μ k i ω‖}
        ≤ (∫ ω, ‖∑ i ∈ s, smallVar X μ k i ω‖ ^ 2 ∂μ) / α ^ 2 := hreal
      _ ≤ ((Nk : ℝ) * S ^ 2) / (4 * (Nk : ℝ) * S ^ 2) := by
          rw [hα_sq]; exact div_le_div_of_nonneg_right hvar_sum (by positivity)
      _ = 1 / 4 := by field_simp [hNk_pos.ne', hS_pos.ne']
  have h_ott := measureReal_exists_add_le_norm_sum_range_le_of_tail_le hU_meas hU_indep Nk
    (α := α) (β := β) (c := 1 / 4) htail
  have h_sub_event :
      {ω : Ω | ∃ n ≤ Nk, 8 * S * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) ≤
        |∑ i ∈ Finset.range n, smallVar X μ k i ω|} ⊆
      {ω : Ω | ∃ n ≤ Nk, α + β ≤ ‖∑ i ∈ Finset.range n, smallVar X μ k i ω‖} := by
    intro ω ⟨n, hn, hge⟩
    exact ⟨n, hn, by rw [Real.norm_eq_abs]; exact hαβ_le.trans hge⟩
  have h_ott_le :
      μ.real {ω : Ω | ∃ n ≤ Nk, 8 * S * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) ≤
        |∑ i ∈ Finset.range n, smallVar X μ k i ω|} ≤
      (4 / 3 : ℝ) * μ.real {ω : Ω | β ≤ |∑ i ∈ Finset.range Nk, smallVar X μ k i ω|} := by
    have h1 : (3 / 4 : ℝ) *
        μ.real {ω : Ω | ∃ n ≤ Nk, α + β ≤ ‖∑ i ∈ Finset.range n, smallVar X μ k i ω‖} ≤
        μ.real {ω : Ω | β ≤ |∑ i ∈ Finset.range Nk, smallVar X μ k i ω|} := by
      norm_num at h_ott
      simpa only [Real.norm_eq_abs] using h_ott
    have h2 : μ.real {ω : Ω | ∃ n ≤ Nk, 8 * S * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) ≤
        |∑ i ∈ Finset.range n, smallVar X μ k i ω|} ≤
        μ.real {ω : Ω | ∃ n ≤ Nk, α + β ≤ ‖∑ i ∈ Finset.range n, smallVar X μ k i ω‖} :=
      measureReal_mono h_sub_event
    linarith
  let v : ℝ := ∑ i ∈ Finset.range Nk, ∫ ω, smallVar X μ k i ω ^ 2 ∂μ
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h_bern_tail : μ.real {ω : Ω | β ≤ |∑ i ∈ Finset.range Nk, smallVar X μ k i ω|} ≤
      2 * (k : ℝ) ^ (-2 : ℝ) := by
    rcases hv_nn.eq_or_lt with hv0 | hv_pos
    · have hmem : ∀ i ∈ Finset.range Nk, MemLp (smallVar X μ k i) 2 μ := fun i _ ↦
        MemLp.of_bound (hU_meas i).aestronglyMeasurable b
          (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using (hU_props i).2.1 ω)
      have hzero := TauCeti.ae_sum_eq_zero_of_sum_integral_sq_eq_zero hmem hv0.symm
      have hnull : μ.real {ω : Ω | β ≤ |∑ i ∈ Finset.range Nk, smallVar X μ k i ω|} = 0 := by
        rw [measureReal_eq_zero_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        intro heq; rw [heq, abs_zero] at hω; linarith
      rw [hnull]; positivity
    · have hv_le : v ≤ (Nk : ℝ) * S ^ 2 := by
        calc
          v ≤ ∑ _i ∈ Finset.range Nk, S ^ 2 := Finset.sum_le_sum fun i _ ↦ (hU_props i).2.2
          _ = (Nk : ℝ) * S ^ 2 := by simp
      have hNk_cast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 ^ (k + 1) : ℝ) := by push_cast; rfl
      have hbβ_eq : b * β = 12 * S * (Nk : ℝ) := by
        dsimp only [b, β, dyadicThresh, Nk]
        rw [hNk_cast]
        calc
          2 * Real.sqrt ((2 ^ (k + 1) : ℝ) / Real.log (k : ℝ)) *
              (6 * S * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)))
            = 12 * S * (Real.sqrt ((2 ^ (k + 1) : ℝ) / Real.log (k : ℝ)) *
                Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ))) := by ring
          _ = 12 * S * Real.sqrt
                (((2 ^ (k + 1) : ℝ) / Real.log (k : ℝ)) *
                  ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ))) := by
              rw [← Real.sqrt_mul (by positivity)]
          _ = 12 * S * Real.sqrt ((2 ^ (k + 1) : ℝ) ^ 2) := by
              congr 2; field_simp [hlogk_pos.ne']
          _ = 12 * S * (2 ^ (k + 1) : ℝ) := by rw [Real.sqrt_sq (by positivity)]
      have h_den_le : 2 * (v + b * β / 3) ≤ 10 * (Nk : ℝ) * S ^ 2 := by
        have hS_le_sq : S ≤ S ^ 2 := by nlinarith
        have h_extra : (Nk : ℝ) * S ≤ (Nk : ℝ) * S ^ 2 :=
          mul_le_mul_of_nonneg_left hS_le_sq hNk_pos.le
        linarith
      have hβ_sq : β ^ 2 = 36 * S ^ 2 * (Nk : ℝ) * Real.log (k : ℝ) := by
        dsimp only [β]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h_exp_ge : 2 * Real.log (k : ℝ) ≤ β ^ 2 / (2 * (v + b * β / 3)) := by
        have h_den_pos : 0 < 2 * (v + b * β / 3) := by positivity
        calc
          2 * Real.log (k : ℝ) ≤ (18 / 5 : ℝ) * Real.log (k : ℝ) := by nlinarith
          _ = β ^ 2 / (10 * (Nk : ℝ) * S ^ 2) := by
              rw [hβ_sq]; field_simp [hNk_pos.ne', hS_pos.ne']; ring
          _ ≤ β ^ 2 / (2 * (v + b * β / 3)) :=
              div_le_div_of_nonneg_left (sq_nonneg β) h_den_pos h_den_le
      have h_bennett := (hU_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
        (s := Finset.range Nk) (fun i _ ↦ hU_meas i) (fun i _ ↦ (hU_props i).1)
        (fun i _ ↦ ae_of_all _ (hU_props i).2.1) hb_pos hv_pos hβ_pos.le).trans
        (mul_le_mul_of_nonneg_left
          (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hβ_pos.le) (by norm_num))
      refine h_bennett.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      calc
        Real.exp (-β ^ 2 / (2 * (v + b * β / 3)))
          ≤ Real.exp (-(2 * Real.log (k : ℝ))) := by
              apply Real.exp_le_exp.mpr; rw [neg_div, neg_le_neg_iff]; exact h_exp_ge
        _ = (k : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos]; congr 1; ring
  have hNk_cast' : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 ^ (k + 1) : ℝ) := by push_cast; rfl
  have h_goal_eq :
      μ.real {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
        8 * S * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
          |∑ i ∈ Finset.range n, smallVar X μ k i ω|} =
      μ.real {ω : Ω | ∃ n ≤ Nk, 8 * S * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) ≤
        |∑ i ∈ Finset.range n, smallVar X μ k i ω|} := by
    dsimp only [Nk]; rw [hNk_cast']
  rw [h_goal_eq]
  calc
    μ.real {ω : Ω | ∃ n ≤ Nk, 8 * S * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) ≤
        |∑ i ∈ Finset.range n, smallVar X μ k i ω|}
      ≤ (4 / 3 : ℝ) * μ.real {ω : Ω | β ≤ |∑ i ∈ Finset.range Nk, smallVar X μ k i ω|} := h_ott_le
    _ ≤ (4 / 3 : ℝ) * (2 * (k : ℝ) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_bern_tail (by norm_num)
    _ = (8 / 3 : ℝ) * (k : ℝ) ^ (-2 : ℝ) := by ring

private noncomputable def shellIndicatorSq (k : ℕ) (x : ℝ) : ℝ :=
  if dyadicThresh k < |x| ∧ |x| ≤ Real.sqrt (2 ^ (k + 1) : ℝ) then x ^ 2 else 0

private lemma measurable_shellIndicatorSq (k : ℕ) : Measurable (shellIndicatorSq k) :=
  Measurable.ite
    ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const))
    (measurable_id.pow_const 2) measurable_const

private lemma shellIndicatorSq_nonneg (k : ℕ) (x : ℝ) : 0 ≤ shellIndicatorSq k x := by
  simp only [shellIndicatorSq]; split_ifs
  · exact sq_nonneg x
  · exact le_rfl

private lemma shellIndicatorSq_le_sq (k : ℕ) (x : ℝ) : shellIndicatorSq k x ≤ x ^ 2 := by
  simp only [shellIndicatorSq]; split_ifs
  · exact le_rfl
  · exact sq_nonneg x

private lemma shellTrunc_sq_le_shellIndicatorSq {k i : ℕ} (hi : i ≤ 2 ^ (k + 1)) (x : ℝ) :
    shellTrunc k i x ^ 2 ≤ shellIndicatorSq k x := by
  simp only [shellTrunc, shellIndicatorSq]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    have hsqrt : Real.sqrt (i : ℝ) ≤ Real.sqrt (2 ^ (k + 1) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hi)
    exact h2 ⟨h1.1, h1.2.trans hsqrt⟩
  · simp [sq_nonneg]
  · simp

private lemma tsum_inv_log_shellIndicatorSq_le (x : ℝ) :
    (∑' k : ℕ, ENNReal.ofReal
      (if 8 ≤ k then (1 / Real.log (k : ℝ)) * shellIndicatorSq k x else 0)) ≤
      ENNReal.ofReal (2 * x ^ 2) := by
  let P : ℕ → Prop := fun k ↦
    8 ≤ k ∧ dyadicThresh k < |x| ∧ |x| ≤ Real.sqrt (2 ^ (k + 1) : ℝ)
  classical
  have hterm_le : ∀ k : ℕ,
      ENNReal.ofReal (if 8 ≤ k then (1 / Real.log (k : ℝ)) * shellIndicatorSq k x else 0) ≤
        ENNReal.ofReal (if P k then (1 / Real.log (k : ℝ)) * x ^ 2 else 0) := by
    intro k
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hk8 : 8 ≤ k
    · by_cases hsh : dyadicThresh k < |x| ∧ |x| ≤ Real.sqrt (2 ^ (k + 1) : ℝ) <;>
        simp [P, shellIndicatorSq, hk8, hsh]
    · simp [P, hk8]
  by_cases hex : ∃ k : ℕ, P k
  · let k₀ : ℕ := Nat.find hex
    have hk₀ : P k₀ := Nat.find_spec hex
    have hx_sq_le : x ^ 2 ≤ (2 ^ (k₀ + 1) : ℝ) := by
      have h1 : |x| ^ 2 ≤ Real.sqrt (2 ^ (k₀ + 1) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg x) hk₀.2.2 2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h1
    have hgeom : ∀ m : ℕ,
        ENNReal.ofReal (if P (k₀ + m) then (1 / Real.log ((k₀ + m : ℕ) : ℝ)) * x ^ 2 else 0) ≤
          ENNReal.ofReal (((1 / 2 : ℝ) ^ m) * x ^ 2) := by
      intro m
      refine ENNReal.ofReal_le_ofReal ?_
      split_ifs with hm
      · have hlog_pos : 0 < Real.log ((k₀ + m : ℕ) : ℝ) :=
          lt_trans zero_lt_two (two_lt_log_of_eight_le hm.1)
        have h_lt : (2 ^ (k₀ + m + 1) : ℝ) / Real.log ((k₀ + m : ℕ) : ℝ) < x ^ 2 := by
          have h1 : dyadicThresh (k₀ + m) ^ 2 < |x| ^ 2 :=
            pow_lt_pow_left₀ hm.2.1 (dyadicThresh_pos hm.1).le two_ne_zero
          dsimp only [dyadicThresh] at h1
          rwa [Real.sq_sqrt (by positivity), sq_abs] at h1
        have h_inv_le : 1 / Real.log ((k₀ + m : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
          have h2 : (2 ^ (k₀ + m + 1) : ℝ) < (2 ^ (k₀ + 1) : ℝ) * Real.log ((k₀ + m : ℕ) : ℝ) := by
            have h3 : (2 ^ (k₀ + m + 1) : ℝ) < x ^ 2 * Real.log ((k₀ + m : ℕ) : ℝ) :=
              (div_lt_iff₀ hlog_pos).mp h_lt
            nlinarith
          have hpow_eq : (2 ^ (k₀ + m + 1) : ℝ) = (2 ^ (k₀ + 1) : ℝ) * (2 : ℝ) ^ m := by
            rw [show k₀ + m + 1 = (k₀ + 1) + m by omega, pow_add]
          rw [hpow_eq] at h2
          have h2m : (2 : ℝ) ^ m < Real.log ((k₀ + m : ℕ) : ℝ) :=
            lt_of_mul_lt_mul_left h2 (by positivity)
          calc
            1 / Real.log ((k₀ + m : ℕ) : ℝ) ≤ 1 / (2 : ℝ) ^ m :=
              one_div_le_one_div_of_le (by positivity) h2m.le
            _ = (1 / 2 : ℝ) ^ m := by rw [one_div_pow]
        exact mul_le_mul_of_nonneg_right h_inv_le (sq_nonneg x)
      · positivity
    have h_shift :
        (∑' k : ℕ, ENNReal.ofReal (if P k then (1 / Real.log (k : ℝ)) * x ^ 2 else 0)) =
          ∑' m : ℕ, ENNReal.ofReal
            (if P (k₀ + m) then (1 / Real.log ((k₀ + m : ℕ) : ℝ)) * x ^ 2 else 0) := by
      rw [tsum_nat_add_eq_tsum_ite
        (fun k ↦ ENNReal.ofReal (if P k then (1 / Real.log (k : ℝ)) * x ^ 2 else 0)) k₀]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : k₀ ≤ k
      · simp [hk]
      · have hnot : ¬ P k := Nat.find_min hex (not_le.mp hk)
        simp [hk, hnot]
    have h_geom_tsum :
        (∑' m : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ m) * x ^ 2)) = ENNReal.ofReal (2 * x ^ 2) := by
      have h_summ : Summable (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m) * x ^ 2) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (x ^ 2)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) h_summ]
      congr 1
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    calc
      (∑' k : ℕ, ENNReal.ofReal
          (if 8 ≤ k then (1 / Real.log (k : ℝ)) * shellIndicatorSq k x else 0))
        ≤ ∑' k : ℕ, ENNReal.ofReal (if P k then (1 / Real.log (k : ℝ)) * x ^ 2 else 0) :=
            tsum_le_tsum hterm_le
      _ = ∑' m : ℕ, ENNReal.ofReal
            (if P (k₀ + m) then (1 / Real.log ((k₀ + m : ℕ) : ℝ)) * x ^ 2 else 0) := h_shift
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ m) * x ^ 2) := tsum_le_tsum hgeom
      _ = ENNReal.ofReal (2 * x ^ 2) := h_geom_tsum
  · have hall_zero : ∀ k : ℕ,
        ENNReal.ofReal
          (if 8 ≤ k then (1 / Real.log (k : ℝ)) * shellIndicatorSq k x else 0) = 0 := by
      intro k
      have hnot : ¬ P k := fun h ↦ hex ⟨k, h⟩
      have hval : (if 8 ≤ k then (1 / Real.log (k : ℝ)) * shellIndicatorSq k x else 0) = 0 := by
        simp only [P, shellIndicatorSq] at hnot ⊢
        split_ifs with h1 h2
        · exfalso; exact hnot ⟨h1, h2⟩
        · ring
        · rfl
      rw [hval, ENNReal.ofReal_zero]
    simp only [hall_zero, tsum_zero, zero_le]

private lemma measureReal_shellBlock_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) {k : ℕ} (hk : 8 ≤ k) :
    μ.real {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
      4 * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
        |∑ i ∈ Finset.range n, shellVar X μ k i ω|} ≤
      (1 / Real.log (k : ℝ)) * ∫ ω, shellIndicatorSq k (X 0 ω) ∂μ := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let Nk : ℕ := 2 ^ (k + 1)
  have hNk_pos : (0 : ℝ) < (Nk : ℝ) := by dsimp only [Nk]; positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_two (two_lt_log_of_eight_le hk)
  let Ik : ℝ := ∫ ω, shellIndicatorSq k (X 0 ω) ∂μ
  have hIk_nn : 0 ≤ Ik := integral_nonneg fun ω ↦ shellIndicatorSq_nonneg k (X 0 ω)
  have hZ_meas : ∀ i, AEMeasurable (shellVar X μ k i) μ := fun i ↦
    ((measurable_shellTrunc k i).sub measurable_const).comp_aemeasurable
      (hident i).aestronglyMeasurable_fst.aemeasurable
  have hZ_indep : iIndepFun (shellVar X μ k) μ :=
    hind.comp (fun i x ↦ shellTrunc k i x - ∫ ω', shellTrunc k i (X i ω') ∂μ)
      fun i ↦ (measurable_shellTrunc k i).sub measurable_const
  have hInd_int : Integrable (fun ω ↦ shellIndicatorSq k (X 0 ω)) μ :=
    hX0.integrable_sq.mono
      ((measurable_shellIndicatorSq k).comp_aemeasurable hX0.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (shellIndicatorSq_nonneg k (X 0 ω)),
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact shellIndicatorSq_le_sq k (X 0 ω))
  have hZ_props : ∀ i ∈ Finset.range Nk,
      MemLp (shellVar X μ k i) 2 μ ∧
      (∫ ω, shellVar X μ k i ω ∂μ = 0) ∧
      (∫ ω, shellVar X μ k i ω ^ 2 ∂μ ≤ Ik) := by
    intro i hi
    have hi_le : i ≤ Nk := (Finset.mem_range.mp hi).le
    have hXi_mem : MemLp (X i) 2 μ := (hident i).symm.memLp_snd hX0
    have hZ0_int := integrable_comp_of_abs_le (hXi_mem.integrable one_le_two)
      (measurable_shellTrunc k i) (abs_shellTrunc_le_abs k i)
    have hZ0_sq := integrable_comp_sq_of_abs_le hXi_mem
      (measurable_shellTrunc k i) (abs_shellTrunc_le_abs k i)
    obtain ⟨hc_sq, hc_var⟩ := integrable_centered_sq_and_var_le hZ0_int.aestronglyMeasurable hZ0_sq
    refine ⟨(memLp_two_iff_integrable_sq (hZ_meas i).aestronglyMeasurable).mpr hc_sq, ?_, ?_⟩
    · dsimp only [shellVar]
      rw [integral_sub hZ0_int (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
        one_mul, sub_self]
    · have hInd_i_int : Integrable (fun ω ↦ shellIndicatorSq k (X i ω)) μ :=
        ((hident i).comp (measurable_shellIndicatorSq k)).symm.integrable_snd hInd_int
      have h_le_i : ∫ ω, shellTrunc k i (X i ω) ^ 2 ∂μ ≤ ∫ ω, shellIndicatorSq k (X i ω) ∂μ :=
        integral_mono hZ0_sq hInd_i_int fun ω ↦ shellTrunc_sq_le_shellIndicatorSq hi_le _
      have h_eq_0 : ∫ ω, shellIndicatorSq k (X i ω) ∂μ = Ik :=
        ((hident i).comp (measurable_shellIndicatorSq k)).integral_eq
      exact hc_var.trans (h_le_i.trans h_eq_0.le)
  let Wk : ℝ := ∑ i ∈ Finset.range Nk, ∫ ω, shellVar X μ k i ω ^ 2 ∂μ
  have hWk_nn : 0 ≤ Wk := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hWk_le : Wk ≤ (Nk : ℝ) * Ik := by
    calc
      Wk ≤ ∑ _i ∈ Finset.range Nk, Ik := Finset.sum_le_sum fun i hi ↦ (hZ_props i hi).2.2
      _ = (Nk : ℝ) * Ik := by simp
  have hNk_cast' : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 ^ (k + 1) : ℝ) := by push_cast; rfl
  have h_goal_eq :
      μ.real {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
        4 * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
          |∑ i ∈ Finset.range n, shellVar X μ k i ω|} =
      μ.real {ω : Ω | ∃ n ≤ Nk, 4 * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) ≤
        |∑ i ∈ Finset.range n, shellVar X μ k i ω|} := by
    dsimp only [Nk]; rw [hNk_cast']
  rw [h_goal_eq]
  by_cases h_small : Wk ≤ (Nk : ℝ) * Real.log (k : ℝ)
  · let α : ℝ := 2 * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ))
    have hα_pos : 0 < α := by positivity
    have hα_sq : α ^ 2 = 4 * (Nk : ℝ) * Real.log (k : ℝ) := by
      dsimp only [α]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h_cheb_Ico : ∀ j ≤ Nk,
        μ.real {ω : Ω | α ≤ ‖∑ i ∈ Finset.Ico j Nk, shellVar X μ k i ω‖} ≤
          Wk / (4 * (Nk : ℝ) * Real.log (k : ℝ)) := by
      intro j hj
      let s : Finset ℕ := Finset.Ico j Nk
      have hs_sub : s ⊆ Finset.range Nk := Finset.subset_iff.mpr fun i hi ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      have hmem_s : ∀ i ∈ s, MemLp (shellVar X μ k i) 2 μ := fun i hi ↦ (hZ_props i (hs_sub hi)).1
      have hsum_sq : Integrable (fun ω ↦ ‖∑ i ∈ s, shellVar X μ k i ω‖ ^ 2) μ := by
        simpa only [Real.norm_eq_abs, sq_abs] using (memLp_finsetSum s hmem_s).integrable_sq
      have hortho : ∫ ω, ‖∑ i ∈ s, shellVar X μ k i ω‖ ^ 2 ∂μ =
          ∑ i ∈ s, ∫ ω, ‖shellVar X μ k i ω‖ ^ 2 ∂μ :=
        TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hmem_s
          (fun i hi ↦ (hZ_props i (hs_sub hi)).2.1) fun i _ m _ him ↦ hZ_indep.indepFun him
      have hvar_le : ∫ ω, ‖∑ i ∈ s, shellVar X μ k i ω‖ ^ 2 ∂μ ≤ Wk := by
        rw [hortho]
        simp only [Real.norm_eq_abs, sq_abs]
        exact Finset.sum_le_sum_of_subset_of_nonneg hs_sub
          fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hsum_sq hα_pos
      have hreal : μ.real {ω : Ω | α ≤ ‖∑ i ∈ s, shellVar X μ k i ω‖} ≤
          (∫ ω, ‖∑ i ∈ s, shellVar X μ k i ω‖ ^ 2 ∂μ) / α ^ 2 := by
        simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦
          sq_nonneg _) (sq_pos_of_pos hα_pos).le)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rw [hα_sq] at hreal
      exact hreal.trans (div_le_div_of_nonneg_right hvar_le (by positivity))
    have htail : ∀ j ≤ Nk,
        μ.real {ω : Ω | α ≤ ‖∑ i ∈ Finset.Ico j Nk, shellVar X μ k i ω‖} ≤ 1 / 4 := by
      intro j hj
      refine (h_cheb_Ico j hj).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h_ott := measureReal_exists_le_norm_sum_range_le_of_tail_le hZ_meas hZ_indep Nk
      (α := α) (c := 1 / 4) htail
    have h_N_bound : μ.real {ω : Ω | α ≤ ‖∑ i ∈ Finset.range Nk, shellVar X μ k i ω‖} ≤
        Wk / (4 * (Nk : ℝ) * Real.log (k : ℝ)) := by
      simpa only [Finset.range_eq_Ico] using h_cheb_Ico 0 (Nat.zero_le Nk)
    have h_ott' :
        μ.real {ω : Ω | ∃ n ≤ Nk, 4 * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) ≤
          |∑ i ∈ Finset.range n, shellVar X μ k i ω|} ≤
        (4 / 3 : ℝ) * μ.real {ω : Ω | α ≤ ‖∑ i ∈ Finset.range Nk, shellVar X μ k i ω‖} := by
      have h2α : 2 * α = 4 * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) := by dsimp only [α]; ring
      have h1 := h_ott
      norm_num at h1
      simp only [h2α, Real.norm_eq_abs] at h1 ⊢
      linarith
    calc
      μ.real {ω : Ω | ∃ n ≤ Nk, 4 * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) ≤
          |∑ i ∈ Finset.range n, shellVar X μ k i ω|}
        ≤ (4 / 3 : ℝ) * (Wk / (4 * (Nk : ℝ) * Real.log (k : ℝ))) :=
            h_ott'.trans (mul_le_mul_of_nonneg_left h_N_bound (by norm_num))
      _ = Wk / (3 * (Nk : ℝ) * Real.log (k : ℝ)) := by ring
      _ ≤ ((Nk : ℝ) * Ik) / ((Nk : ℝ) * Real.log (k : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = (1 / Real.log (k : ℝ)) * Ik := by field_simp [hNk_pos.ne', hlogk_pos.ne']
  · push Not at h_small
    have hprob1 :
        μ.real {ω : Ω | ∃ n ≤ Nk, 4 * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) ≤
          |∑ i ∈ Finset.range n, shellVar X μ k i ω|} ≤ 1 := by
      calc
        _ ≤ μ.real (Set.univ : Set Ω) := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have h1_lt : (1 : ℝ) < ((Nk : ℝ) * Ik) / ((Nk : ℝ) * Real.log (k : ℝ)) := by
      rw [one_lt_div (by positivity)]
      exact h_small.trans_le hWk_le
    calc
      μ.real {ω : Ω | ∃ n ≤ Nk, 4 * Real.sqrt ((Nk : ℝ) * Real.log (k : ℝ)) ≤
          |∑ i ∈ Finset.range n, shellVar X μ k i ω|}
        ≤ 1 := hprob1
      _ ≤ ((Nk : ℝ) * Ik) / ((Nk : ℝ) * Real.log (k : ℝ)) := h1_lt.le
      _ = (1 / Real.log (k : ℝ)) * Ik := by field_simp [hNk_pos.ne', hlogk_pos.ne']

private lemma summable_measureReal_shellBlock {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) :
    Summable (fun k : ℕ ↦
      if 8 ≤ k then
        μ.real {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
          4 * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
            |∑ i ∈ Finset.range n, shellVar X μ k i ω|}
      else 0) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let f : ℕ → Ω → ℝ := fun k ω ↦
    if 8 ≤ k then (1 / Real.log (k : ℝ)) * shellIndicatorSq k (X 0 ω) else 0
  have hf_nn : ∀ k ω, 0 ≤ f k ω := fun k ω ↦ by
    dsimp only [f]
    split_ifs with hk
    · have hlog : 0 < Real.log (k : ℝ) := lt_trans zero_lt_two (two_lt_log_of_eight_le hk)
      exact mul_nonneg (by positivity) (shellIndicatorSq_nonneg k (X 0 ω))
    · exact le_rfl
  have hf_meas : ∀ k, AEMeasurable (f k) μ := fun k ↦ by
    dsimp only [f]
    by_cases hk : 8 ≤ k
    · simp only [hk, ↓reduceIte]
      exact ((measurable_shellIndicatorSq k).comp_aemeasurable hX0.aemeasurable).const_mul _
    · simp only [hk, ↓reduceIte]; exact aemeasurable_const
  have hf_int : ∀ k, Integrable (f k) μ := fun k ↦ by
    dsimp only [f]
    by_cases hk : 8 ≤ k
    · simp only [hk, ↓reduceIte]
      have hInd : Integrable (fun ω ↦ shellIndicatorSq k (X 0 ω)) μ :=
        hX0.integrable_sq.mono
          ((measurable_shellIndicatorSq k).comp_aemeasurable hX0.aemeasurable).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (shellIndicatorSq_nonneg k (X 0 ω)),
              Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact shellIndicatorSq_le_sq k (X 0 ω))
      exact hInd.const_mul _
    · simp only [hk, ↓reduceIte]; exact integrable_zero Ω ℝ μ
  have h_2sq_fin : ∫⁻ ω, ENNReal.ofReal (2 * X 0 ω ^ 2) ∂μ < ∞ := by
    have h_2sq : Integrable (fun ω ↦ 2 * X 0 ω ^ 2) μ := hX0.integrable_sq.const_mul 2
    have h_enorm : (fun ω ↦ ENNReal.ofReal (2 * X 0 ω ^ 2)) = fun ω ↦ ‖2 * X 0 ω ^ 2‖ₑ := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [h_enorm]
    exact h_2sq.hasFiniteIntegral
  have htsum_ne_top :
      (∑' k : ℕ, ENNReal.ofReal
        (if 8 ≤ k then
          μ.real {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
            4 * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
              |∑ i ∈ Finset.range n, shellVar X μ k i ω|}
        else 0)) ≠ ∞ := by
    have h_le1 : ∀ k : ℕ,
        ENNReal.ofReal
          (if 8 ≤ k then
            μ.real {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
              4 * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
                |∑ i ∈ Finset.range n, shellVar X μ k i ω|}
          else 0) ≤
        ENNReal.ofReal (∫ ω, f k ω ∂μ) := by
      intro k
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [f]
      split_ifs with hk
      · rw [integral_const_mul]; exact measureReal_shellBlock_le hind hident hX0 hk
      · simp
    have h_eq_lint : ∀ k : ℕ, ENNReal.ofReal (∫ ω, f k ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (f k ω) ∂μ :=
      fun k ↦ ofReal_integral_eq_lintegral_ofReal (hf_int k) (ae_of_all _ (hf_nn k))
    have h_bound :
        (∑' k : ℕ, ENNReal.ofReal
          (if 8 ≤ k then
            μ.real {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
              4 * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
                |∑ i ∈ Finset.range n, shellVar X μ k i ω|}
          else 0)) ≤
        ∫⁻ ω, ENNReal.ofReal (2 * X 0 ω ^ 2) ∂μ := by
      calc
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (∫ ω, f k ω ∂μ) := tsum_le_tsum h_le1
        _ = ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂μ := by simp_rw [h_eq_lint]
        _ = ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (f k ω) ∂μ :=
            (lintegral_tsum fun k ↦ (hf_meas k).ennreal_ofReal).symm
        _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * X 0 ω ^ 2) ∂μ :=
            lintegral_mono fun ω ↦ tsum_inv_log_shellIndicatorSq_le (X 0 ω)
    exact ne_top_of_le_ne_top h_2sq_fin.ne h_bound
  exact (ENNReal.summable_toReal htsum_ne_top).congr fun k ↦ by
    rw [ENNReal.toReal_ofReal (by split_ifs <;> positivity)]

private lemma sqrt_two_pow_succ_mul_log_le {n : ℕ} (hn16 : 16 ≤ n)
    {k : ℕ} (hk8 : 8 ≤ k) (hk_le : 2 ^ k ≤ n) :
    Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
      2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_two (two_lt_log_of_eight_le hk8)
  have h2k_le_n : (2 ^ k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
  have h2k1_le : (2 ^ (k + 1) : ℝ) ≤ 2 * (n : ℝ) := by rw [pow_succ]; linarith
  have hsqrtk_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    have h1 : Real.sqrt (k : ℝ) ≤ (k : ℝ) / 2 := by
      have hsq : Real.sqrt (k : ℝ) ^ 2 ≤ ((k : ℝ) / 2) ^ 2 := by
        rw [Real.sq_sqrt hk_pos.le]
        have hk8r : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    have h2 : (k : ℝ) / 2 ≤ (k : ℝ) * Real.log 2 := by nlinarith [half_lt_log_two]
    exact h1.trans h2
  have hsqrtk_gt_one : 1 < Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < k))
  have hlog_n_ge : Real.sqrt (k : ℝ) ≤ Real.log (n : ℝ) := by
    calc
      Real.sqrt (k : ℝ) ≤ (k : ℝ) * Real.log 2 := hsqrtk_le
      _ = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h2k_le_n
  have hlogk_le : Real.log (k : ℝ) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    have h_half : Real.log (Real.sqrt (k : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (zero_lt_one.trans hsqrtk_gt_one) hlog_n_ge
    rw [Real.log_sqrt hk_pos.le] at h_half
    linarith
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    (one_lt_log_log_of_sixteen_le hn16).le.trans' zero_le_one
  calc
    Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ))
      ≤ Real.sqrt ((2 * (n : ℝ)) * (2 * Real.log (Real.log (n : ℝ)))) :=
          Real.sqrt_le_sqrt (mul_le_mul h2k1_le hlogk_le hlogk_pos.le (by positivity))
    _ = Real.sqrt (4 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by ring_nf
    _ = 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

private lemma ae_eventually_abs_sum_truncVar_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) :
    let S : ℝ := (∫ ω, X 0 ω ^ 2 ∂μ) + 1
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, truncVar X μ i ω| ≤
        (16 * S + 8) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  intro S
  let E₁ : ℕ → Set Ω := fun k ↦
    if 8 ≤ k then
      {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
        8 * S * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
          |∑ i ∈ Finset.range n, smallVar X μ k i ω|}
    else ∅
  let E₂ : ℕ → Set Ω := fun k ↦
    if 8 ≤ k then
      {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
        4 * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) ≤
          |∑ i ∈ Finset.range n, shellVar X μ k i ω|}
    else ∅
  have h_sum1 : Summable (fun k : ℕ ↦ μ.real (E₁ k)) := by
    have h_p : Summable (fun k : ℕ ↦ (8 / 3 : ℝ) * ((k + 8 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
      have hp := ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
        (add_left_injective 8)).mul_left (8 / 3 : ℝ)
      refine hp.congr fun k ↦ ?_
      simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg (k + 8))]
    refine (summable_nat_add_iff 8).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ ?_) h_p)
    have hk8 : 8 ≤ k + 8 := Nat.le_add_left 8 k
    dsimp only [E₁]; simp only [hk8, ↓reduceIte]
    exact measureReal_smallBlock_le hind hident hX0 hk8
  have h_sum2 : Summable (fun k : ℕ ↦ μ.real (E₂ k)) := by
    refine (summable_measureReal_shellBlock hind hident hX0).congr fun k ↦ ?_
    dsimp only [E₂]; split_ifs <;> simp
  have hae1 : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E₁ k := by
    have h_eq : (fun k ↦ ENNReal.ofReal (μ.real (E₁ k))) = fun k ↦ μ (E₁ k) :=
      funext fun k ↦ ofReal_measureReal
    exact ae_eventually_notMem (by simpa only [h_eq] using h_sum1.tsum_ofReal_ne_top)
  have hae2 : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E₂ k := by
    have h_eq : (fun k ↦ ENNReal.ofReal (μ.real (E₂ k))) = fun k ↦ μ (E₂ k) :=
      funext fun k ↦ ofReal_measureReal
    exact ae_eventually_notMem (by simpa only [h_eq] using h_sum2.tsum_ofReal_ne_top)
  filter_upwards [hae1, hae2] with ω hω1 hω2
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω1
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hω2
  let K : ℕ := max 8 (max K₁ K₂)
  filter_upwards [eventually_ge_atTop (max 16 (2 ^ K))] with n hn
  have hn16 : 16 ≤ n := (le_max_left 16 (2 ^ K)).trans hn
  have hn2K : 2 ^ K ≤ n := (le_max_right 16 (2 ^ K)).trans hn
  let k : ℕ := Nat.log 2 n
  have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hK_le_k : K ≤ k := by
    by_contra hlt
    have hk_lt_K : k + 1 ≤ K := by omega
    have h_absurd : n < 2 ^ K := hk_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hk_lt_K)
    omega
  have hk8 : 8 ≤ k := (le_max_left 8 _).trans hK_le_k
  have hk_K₁ : K₁ ≤ k := ((le_max_left K₁ K₂).trans (le_max_right 8 _)).trans hK_le_k
  have hk_K₂ : K₂ ≤ k := ((le_max_right K₁ K₂).trans (le_max_right 8 _)).trans hK_le_k
  have hnot1 := hK₁ k hk_K₁
  have hnot2 := hK₂ k hk_K₂
  dsimp only [E₁] at hnot1; dsimp only [E₂] at hnot2
  simp only [hk8, ↓reduceIte, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot1 hnot2
  have h_sum_split : ∑ i ∈ Finset.range n, truncVar X μ i ω =
      (∑ i ∈ Finset.range n, smallVar X μ k i ω) +
        ∑ i ∈ Finset.range n, shellVar X μ k i ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ truncVar_eq_smallVar_add_shellVar hident hX0 k i ω
  have hS_pos : 0 < S := by
    dsimp only [S]; linarith [integral_nonneg (μ := μ) fun ω' ↦ sq_nonneg (X 0 ω')]
  calc
    |∑ i ∈ Finset.range n, truncVar X μ i ω|
      ≤ |∑ i ∈ Finset.range n, smallVar X μ k i ω| +
          |∑ i ∈ Finset.range n, shellVar X μ k i ω| := by rw [h_sum_split]; exact abs_add_le _ _
    _ ≤ (8 * S + 4) * Real.sqrt ((2 ^ (k + 1) : ℝ) * Real.log (k : ℝ)) := by
        linarith [(hnot1 n hk_lt.le).le, (hnot2 n hk_lt.le).le]
    _ ≤ (8 * S + 4) * (2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (sqrt_two_pow_succ_mul_log_le hn16 hk8 hk_le) (by positivity)
    _ = (16 * S + 8) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring

end DyadicBlockSplitting

/-! ### 3. Scalar and finite-dimensional inner-product Hartman–Wintner upper LIL -/

section MainTheorems

namespace iIndepFun

/-- **Scalar Hartman–Wintner upper law of the iterated logarithm**: if `(X i)` is a mutually
independent, identically distributed sequence of centered real random variables with finite second
moment (`MemLp (X 0) 2 μ`), then there exists a deterministic constant `C > 0` such that almost
surely eventually `|∑ i ∈ Finset.range n, X i ω| ≤ C * √(n * log (log n))`. -/
theorem exists_ae_eventually_abs_sum_range_le_of_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let σ₀sq : ℝ := ∫ ω, X 0 ω ^ 2 ∂μ
  let S : ℝ := σ₀sq + 1
  have hσ₀sq_nn : 0 ≤ σ₀sq := integral_nonneg fun _ ↦ sq_nonneg _
  let C : ℝ := (16 * S + 8) + 1 + (3 * σ₀sq + 1)
  have hC_pos : 0 < C := by dsimp only [C, S]; linarith
  refine ⟨C, hC_pos, ?_⟩
  have h_decomp : ∀ (i : ℕ) (ω : Ω),
      X i ω = truncVar X μ i ω + tailSqRt i (X i ω) - ∫ ω', tailSqRt i (X i ω') ∂μ := by
    intro i ω
    have hXi_int : Integrable (X i) μ := ((hident i).symm.memLp_snd hX0).integrable one_le_two
    have hY_int := integrable_comp_of_abs_le hXi_int (measurable_truncSqRt i)
      (abs_truncSqRt_le_abs i)
    have hW_int := integrable_comp_of_abs_le hXi_int (measurable_tailSqRt i)
      (abs_tailSqRt_le_abs i)
    have hmean_i : ∫ ω', X i ω' ∂μ = 0 := (hident i).integral_eq.trans hmean
    have hsum_int : (∫ ω', truncSqRt i (X i ω') ∂μ) + (∫ ω', tailSqRt i (X i ω') ∂μ) = 0 := by
      have hfn : (fun ω' ↦ truncSqRt i (X i ω') + tailSqRt i (X i ω')) = X i :=
        funext fun ω' ↦ truncSqRt_add_tailSqRt i (X i ω')
      rw [← integral_add hY_int hW_int, hfn, hmean_i]
    have hpt : X i ω = truncSqRt i (X i ω) + tailSqRt i (X i ω) :=
      (truncSqRt_add_tailSqRt i (X i ω)).symm
    dsimp only [truncVar]
    linarith
  filter_upwards [ae_eventually_abs_sum_truncVar_le hind hident hX0,
    ae_eventually_abs_sum_tailSqRt_le hident hX0] with ω hω_V hω_W
  filter_upwards [hω_V, hω_W, eventually_ge_atTop 16] with n hn_V hn_W hn16
  have hsum_eq : ∑ i ∈ Finset.range n, X i ω =
      (∑ i ∈ Finset.range n, truncVar X μ i ω) +
        (∑ i ∈ Finset.range n, tailSqRt i (X i ω)) -
        ∑ i ∈ Finset.range n, ∫ ω', tailSqRt i (X i ω') ∂μ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ h_decomp i ω
  have hn_bias := sum_range_abs_integral_tailSqRt_le hident hX0 hn16
  calc
    |∑ i ∈ Finset.range n, X i ω|
      = |(∑ i ∈ Finset.range n, truncVar X μ i ω) +
          (∑ i ∈ Finset.range n, tailSqRt i (X i ω)) -
          ∑ i ∈ Finset.range n, ∫ ω', tailSqRt i (X i ω') ∂μ| := by rw [hsum_eq]
    _ ≤ |(∑ i ∈ Finset.range n, truncVar X μ i ω) +
          (∑ i ∈ Finset.range n, tailSqRt i (X i ω))| +
          |∑ i ∈ Finset.range n, ∫ ω', tailSqRt i (X i ω') ∂μ| := abs_sub _ _
    _ ≤ |∑ i ∈ Finset.range n, truncVar X μ i ω| +
          |∑ i ∈ Finset.range n, tailSqRt i (X i ω)| +
          ∑ i ∈ Finset.range n, |∫ ω', tailSqRt i (X i ω') ∂μ| := by
        gcongr
        · exact abs_add_le _ _
        · exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (16 * S + 8) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) +
          1 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) +
          (3 * σ₀sq + 1) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        dsimp only [S, σ₀sq] at hn_V hn_bias ⊢; linarith
    _ = C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by dsimp only [C]; ring

/-- **Finite-dimensional inner-product norm upper law of the iterated logarithm**: if `(X i)` is a
mutually independent, identically distributed sequence of centered random vectors in a
finite-dimensional real inner-product space `E` with finite second moment (`MemLp (X 0) 2 μ`),
then there exists a deterministic constant `C > 0` such that almost surely eventually
`‖∑ i ∈ Finset.range n, X i ω‖ ≤ C * √(n * log (log n))`. Works uniformly even when
`Module.finrank ℝ E = 0`. -/
theorem exists_ae_eventually_norm_sum_range_le_of_memLp_two
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop,
      ‖∑ i ∈ Finset.range n, X i ω‖ ≤
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have h_coord : ∀ j : Fin (Module.finrank ℝ E),
      ∃ Cj > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop,
        |∑ i ∈ Finset.range n, ⟪e j, X i ω⟫| ≤
          Cj * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    intro j
    have hcont_inner : Continuous (fun x : E ↦ ⟪e j, x⟫) :=
      continuous_const.inner continuous_id
    have hind_j : iIndepFun (fun i ω ↦ ⟪e j, X i ω⟫) μ :=
      hind.comp (fun _ x ↦ ⟪e j, x⟫) fun _ ↦ hcont_inner.measurable
    have hident_j : ∀ i, IdentDistrib (fun ω ↦ ⟪e j, X i ω⟫) (fun ω ↦ ⟪e j, X 0 ω⟫) μ μ :=
      fun i ↦ (hident i).comp hcont_inner.measurable
    have hX0_j : MemLp (fun ω ↦ ⟪e j, X 0 ω⟫) 2 μ := by
      refine hX0.norm.mono' (hcont_inner.comp_aestronglyMeasurable hX0.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      calc
        ‖⟪e j, X 0 ω⟫‖ = |⟪e j, X 0 ω⟫| := Real.norm_eq_abs _
        _ ≤ ‖e j‖ * ‖X 0 ω‖ := abs_real_inner_le_norm _ _
        _ = ‖X 0 ω‖ := by rw [e.norm_eq_one, one_mul]
    have hmean_j : ∫ ω, ⟪e j, X 0 ω⟫ ∂μ = 0 := by
      rw [integral_inner (hX0.integrable one_le_two) (e j), hmean, inner_zero_right]
    exact hind_j.exists_ae_eventually_abs_sum_range_le_of_memLp_two hident_j hX0_j hmean_j
  choose Cj hCj_pos hCj_ae using h_coord
  let Ccoord : ℝ := 1 + ∑ j : Fin (Module.finrank ℝ E), Cj j
  have hCcoord_pos : 0 < Ccoord := by
    dsimp only [Ccoord]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hCj_pos j).le]
  have hCj_le : ∀ j : Fin (Module.finrank ℝ E), Cj j ≤ Ccoord := fun j ↦ by
    have hle : Cj j ≤ ∑ k : Fin (Module.finrank ℝ E), Cj k :=
      Finset.single_le_sum (fun k _ ↦ (hCj_pos k).le) (Finset.mem_univ j)
    dsimp only [Ccoord]; linarith
  let C : ℝ := (Real.sqrt (Module.finrank ℝ E) + 1) * Ccoord
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [ae_all_iff.mpr hCj_ae] with ω hω
  rw [← eventually_all] at hω
  filter_upwards [hω, eventually_ge_atTop 16] with n hn hn16
  have h_prod_nn : 0 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg n) ((one_lt_log_log_of_sixteen_le hn16).le.trans' zero_le_one)
  let M : ℝ := Ccoord * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have h_sum_sq : ‖∑ i ∈ Finset.range n, X i ω‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) * M ^ 2 := by
    rw [← e.sum_sq_inner_right]
    calc
      ∑ j : Fin (Module.finrank ℝ E), ⟪e j, ∑ i ∈ Finset.range n, X i ω⟫ ^ 2
        = ∑ j : Fin (Module.finrank ℝ E), (∑ i ∈ Finset.range n, ⟪e j, X i ω⟫) ^ 2 := by
          simp_rw [inner_sum]
      _ ≤ ∑ _j : Fin (Module.finrank ℝ E), M ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← sq_abs]
          have h_abs_le : |∑ i ∈ Finset.range n, ⟪e j, X i ω⟫| ≤ M :=
            (hn j).trans (mul_le_mul_of_nonneg_right (hCj_le j) (Real.sqrt_nonneg _))
          exact pow_le_pow_left₀ (abs_nonneg _) h_abs_le 2
      _ = (Module.finrank ℝ E : ℝ) * M ^ 2 := by simp
  calc
    ‖∑ i ∈ Finset.range n, X i ω‖
      ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) * M ^ 2) := Real.le_sqrt_of_sq_le h_sum_sq
    _ = Real.sqrt (Module.finrank ℝ E) * M := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_nn]
    _ ≤ (Real.sqrt (Module.finrank ℝ E) + 1) * M := by gcongr; linarith
    _ = C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by dsimp only [C, M]; ring

/-- **Finite-dimensional uniform linear-form upper law of the iterated logarithm**: there exists
a deterministic constant `C > 0` such that almost surely there exists `N : ℕ` with
`∀ n ≥ N, ∀ v : E, |⟪v, ∑ i ∈ Finset.range n, X i ω⟫| ≤ C * ‖v‖ * √(n * log (log n))`. -/
theorem exists_ae_eventually_abs_inner_sum_range_le_of_memLp_two
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, ∀ v : E,
      |⟪v, ∑ i ∈ Finset.range n, X i ω⟫| ≤
        C * ‖v‖ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hC, hae⟩ := hind.exists_ae_eventually_norm_sum_range_le_of_memLp_two hident hX0 hmean
  refine ⟨C, hC, ?_⟩
  filter_upwards [hae] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  refine ⟨N, fun n hn v ↦ ?_⟩
  calc
    |⟪v, ∑ i ∈ Finset.range n, X i ω⟫|
      ≤ ‖v‖ * ‖∑ i ∈ Finset.range n, X i ω‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hN n hn) (norm_nonneg v)
    _ = C * ‖v‖ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring

end iIndepFun

end MainTheorems

/-! ### 4. Concrete `[Nontrivial]` positive witness -/

section Witnesses

private lemma ae_abs_eval_eq_one_rademacher (k : ℕ) :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      |ω k| = 1 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  have hev : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi _ k
  filter_upwards [hev.quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)] with ω hω
  rcases hω with h | h <;> simp [show ω k = _ from h]

/-- **Positive `[Nontrivial]` integrable LIL witness**: on the infinite Rademacher product space
`(ℕ → ℝ, (rademacherMeasure)^ℕ)`, both the scalar coordinate sequence `X i ω = ω i` and the
planar vector sequence `Y i ω = ω i • (e₀ + 2 • e₁)` in `EuclideanSpace ℝ (Fin 2)` are mutually
independent, identically distributed, centered, and square-integrable (`MemLp _ 2`), and satisfy
the scalar and inner-product integrable upper LIL conclusions. -/
theorem exists_nontrivial_integrable_lil_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ)
      (Y : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
        IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
        MemLp (X 0) 2 P ∧ (∫ ω, X 0 ω ∂P = 0) ∧
        (∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
          |∑ i ∈ Finset.range n, X i ω| ≤
            C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
        iIndepFun Y P ∧ (∀ i, IdentDistrib (Y i) (Y 0) P P) ∧
        MemLp (Y 0) 2 P ∧ (∫ ω, Y 0 ω ∂P = 0) ∧
        (∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
          ‖∑ i ∈ Finset.range n, Y i ω‖ ≤
            C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (1 : ℝ) + (2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  let Y : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i • v₀
  have hev (i : ℕ) :
      MeasurePreserving (fun ω : ℕ → ℝ ↦ ω i) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi _ i
  have hmX (i : ℕ) : Measurable (X i) := measurable_pi_apply i
  have hindX : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hidentX (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    (hev i).hasLaw.identDistrib (hev 0).hasLaw
  have hX0 : MemLp (X 0) 2 P := by
    refine MemLp.of_bound (hmX 0).aestronglyMeasurable 1 ?_
    filter_upwards [ae_abs_eval_eq_one_rademacher 0] with ω hω
    simpa [X, Real.norm_eq_abs] using hω.le
  have hmeanX : ∫ ω, X 0 ω ∂P = 0 := by
    have hint : ∫ ω, ω 0 ∂P = ∫ x : ℝ, x ∂P.map (fun ω : ℕ → ℝ ↦ ω 0) :=
      (integral_map (hev 0).measurable.aemeasurable continuous_id.aestronglyMeasurable).symm
    rw [show ∫ ω, X 0 ω ∂P = ∫ ω, ω 0 ∂P from rfl, hint, (hev 0).map_eq,
      TauCeti.Probability.integral_id_rademacherMeasure]
  have hlilX := hindX.exists_ae_eventually_abs_sum_range_le_of_memLp_two hidentX hX0 hmeanX
  have hcontY : Continuous (fun r : ℝ ↦ r • v₀) := continuous_id.smul continuous_const
  have hmY (i : ℕ) : Measurable (Y i) := hcontY.measurable.comp (measurable_pi_apply i)
  have hindY : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ r ↦ r • v₀) fun _ ↦ hcontY.measurable
  have hidentY (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    (hidentX i).comp hcontY.measurable
  have hY0 : MemLp (Y 0) 2 P := by
    refine MemLp.of_bound (hmY 0).aestronglyMeasurable ‖v₀‖ ?_
    filter_upwards [ae_abs_eval_eq_one_rademacher 0] with ω hω
    simp [Y, norm_smul, hω]
  have hmeanY : ∫ ω, Y 0 ω ∂P = 0 := by
    have hint : ∫ ω, ω 0 • v₀ ∂P = ∫ r : ℝ, r • v₀ ∂P.map (fun ω : ℕ → ℝ ↦ ω 0) :=
      (integral_map (hev 0).measurable.aemeasurable hcontY.aestronglyMeasurable).symm
    rw [show ∫ ω, Y 0 ω ∂P = ∫ ω, ω 0 • v₀ ∂P from rfl, hint, (hev 0).map_eq,
      TauCeti.Probability.integral_rademacherMeasure]
    simp
  have hlilY := hindY.exists_ae_eventually_norm_sum_range_le_of_memLp_two hidentY hY0 hmeanY
  exact ⟨P, X, Y, inferInstance, inferInstance, inferInstance, inferInstance,
    hindX, hidentX, hX0, hmeanX, hlilX, hindY, hidentY, hY0, hmeanY, hlilY⟩

end Witnesses

end ProbabilityTheory
