module

public import PaperLib.Probability.Diffusion.PathSpaceDuhamel
public import PaperLib.Probability.FunctionalLimit.Modulus
public import TauCeti.Probability.Martingale.MaximalInequality.L2

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Discrete Burkholder 4th-Moment Inequality and Polygonal Martingale Tightness

This module proves the discrete Burkholder 4th-moment inequality, Doob's maximal 4th-moment bound
for discrete martingale differences, and tightness of rate-`c n` piecewise-linear polygonal
martingale paths on `C(Set.Icc (0 : ℝ) N, ℝ)` and `C(Set.Icc (0 : ℝ) N, ℝ × ℝ)`.

## Main declarations

* `ProbabilityTheory.integral_sum_pow_four_le_of_martingale_diff`: discrete Burkholder 4th-moment
  inequality `∫ (∑_{k < m} d_k)^4 ≤ 4 A² m² + 3 B m`.
* `ProbabilityTheory.integral_pow_four_partialSups_abs_sum_le`: Doob–Burkholder maximal
  4th-moment bound `∫ (max_{k ≤ m} |∑_{j < k} d_j|)^4 ≤ 16 A² m² + 12 B m`.
* `ProbabilityTheory.measureReal_exists_le_abs_sum_ge_le_of_martingale_diff`: maximal tail bound.
* `ProbabilityTheory.polygonalPath`, `ProbabilityTheory.polygonalPathIcc`: rate-`c` piecewise-linear
  polygonal partial-sum path in `C(ℝ≥0, E)` and its restriction to `C(Set.Icc (0 : ℝ) N, E)`.
* `ProbabilityTheory.isTightMeasureSet_polygonalPath_Icc_of_martingale_diff`: tightness of
  rate-`c n` polygonal martingale paths on `C(Set.Icc (0 : ℝ) N, ℝ)`.
* `ProbabilityTheory.isTightMeasureSet_polygonalPath_prod_Icc`: product tightness on
  `C(Set.Icc (0 : ℝ) N, ℝ × ℝ)`.
* `ProbabilityTheory.polygonalTrajectory`,
  `ProbabilityTheory.dist_stepPath_polygonalTrajectory_le`,
  `ProbabilityTheory.abs_polygonalTrajectory_sub_ouDuhamelMap_le`,
  `ProbabilityTheory.abs_state_le_discrete_gronwall`:
  continuous piecewise-linear trajectory interpolation, pathwise Langevin–Duhamel perturbation
  bound, and discrete integrating-factor Grönwall state bound.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section BurkholderAndPolygonalTightness

private lemma add_pow_four_le_aux (a b : ℝ) :
    (a + b) ^ 4 ≤ a ^ 4 + 4 * a ^ 3 * b + 8 * a ^ 2 * b ^ 2 + 3 * b ^ 4 := by
  nlinarith [sq_nonneg (b * (a - b))]

private lemma abs_cube_mul_le_pow_four (a b : ℝ) :
    |a ^ 3 * b| ≤ (3 / 4 : ℝ) * a ^ 4 + (1 / 4 : ℝ) * b ^ 4 := by
  have h1 : 0 ≤ (|a| - |b|) ^ 2 * (3 * a ^ 2 + 2 * |a| * |b| + b ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
  rw [abs_mul, abs_pow]; nlinarith [ha2, hb2, abs_nonneg a, abs_nonneg b]

private lemma integrable_pow_four_of_memLp {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {f : Ω₀ → ℝ} (hf : MemLp f (4 : ℕ) μ) : Integrable (fun ω ↦ f ω ^ 4) μ := by
  refine (hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (.of_forall fun ω ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs]
  calc |f ω| ^ 4 = (|f ω| ^ 2) ^ 2 := by ring
    _ = (f ω ^ 2) ^ 2 := by rw [sq_abs]
    _ = f ω ^ 4 := by ring

private lemma memLp_two_of_memLp_four {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {f : Ω₀ → ℝ} (hf : MemLp f (4 : ℕ) μ) : MemLp f 2 μ :=
  hf.mono_exponent (by norm_num)

private lemma memLp_two_sq_of_memLp_four {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {f : Ω₀ → ℝ} (hf : MemLp f (4 : ℕ) μ) : MemLp (fun ω ↦ f ω ^ 2) 2 μ :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr <|
    (integrable_pow_four_of_memLp hf).congr (.of_forall fun ω ↦ by
      change f ω ^ 4 = (f ω ^ 2) ^ 2; ring)

/-- **Discrete Burkholder 4th-moment inequality**: if `d : ℕ → Ω₀ → ℝ` is a martingale difference
sequence with `d k ∈ L⁴(μ)` (`k < m`), `μ[d k ^ 2 | ℱ k] ≤ A` a.s., and `∫ (d k)^4 ∂μ ≤ B`
(`0 ≤ A`), then
`∫ ω, (∑ k ∈ Finset.range m, d k ω) ^ 4 ∂μ ≤ 4 * A ^ 2 * (m : ℝ) ^ 2 + 3 * B * (m : ℝ)`. -/
theorem integral_sum_pow_four_le_of_martingale_diff
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ₀} {d : ℕ → Ω₀ → ℝ} {m : ℕ} {A B : ℝ}
    (hA : 0 ≤ A)
    (hd_adapt : ∀ k < m, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd_lp : ∀ k < m, MemLp (d k) (4 : ℕ) μ)
    (hd_zero : ∀ k < m, μ[d k | ℱ k] =ᵐ[μ] 0)
    (hd_sq : ∀ k < m, ∀ᵐ ω ∂μ, (μ[fun ω' ↦ d k ω' ^ 2 | ℱ k]) ω ≤ A)
    (hd_four : ∀ k < m, ∫ ω, d k ω ^ 4 ∂μ ≤ B) :
    ∫ ω, (∑ k ∈ Finset.range m, d k ω) ^ 4 ∂μ ≤
      4 * A ^ 2 * (m : ℝ) ^ 2 + 3 * B * (m : ℝ) := by
  let S : ℕ → Ω₀ → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, d j ω
  have hS_sm (k : ℕ) (hk : k ≤ m) : StronglyMeasurable[ℱ k] (S k) :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hd_adapt j ((Finset.mem_range.mp hj).trans_le hk)).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
  have hS_lp (k : ℕ) (hk : k ≤ m) : MemLp (S k) (4 : ℕ) μ :=
    memLp_finsetSum _ fun j hj ↦ hd_lp j ((Finset.mem_range.mp hj).trans_le hk)
  have hS_sq_le (k : ℕ) (hk : k ≤ m) : ∫ ω, S k ω ^ 2 ∂μ ≤ A * (k : ℝ) := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      have hSk2 := memLp_two_of_memLp_four (hS_lp k hk_lt.le)
      have hdk2 := memLp_two_of_memLp_four (hd_lp k hk_lt)
      have hcross_int : Integrable (fun ω ↦ S k ω * d k ω) μ := hSk2.integrable_mul hdk2
      have hcross_zero : ∫ ω, S k ω * d k ω ∂μ = 0 := by
        rw [← integral_condExp (ℱ.le k)]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (hS_sm k hk_lt.le) hcross_int
          (hdk2.integrable one_le_two), hd_zero k hk_lt] with ω h1 h2
        change μ[S k * d k | ℱ k] ω = 0; rw [h1]; simp [h2]
      have hdk_sq_le : ∫ ω, d k ω ^ 2 ∂μ ≤ A := by
        rw [← integral_condExp (ℱ.le k)]
        exact (integral_mono_ae integrable_condExp (integrable_const A)
          (hd_sq k hk_lt)).trans_eq (by simp)
      have hsum_int :
          ∫ ω, S (k + 1) ω ^ 2 ∂μ =
            (∫ ω, S k ω ^ 2 ∂μ) + (∫ ω, d k ω ^ 2 ∂μ) + 2 * ∫ ω, S k ω * d k ω ∂μ := by
        have h1 : (fun ω ↦ S (k + 1) ω ^ 2) =
            fun ω ↦ (S k ω ^ 2 + d k ω ^ 2) + 2 * (S k ω * d k ω) := by
          ext ω; simp only [S, Finset.sum_range_succ]; ring
        rw [h1,
          integral_add (f := fun ω ↦ S k ω ^ 2 + d k ω ^ 2)
            (g := fun ω ↦ 2 * (S k ω * d k ω))
            (hSk2.integrable_sq.add hdk2.integrable_sq) (hcross_int.const_mul 2),
          integral_add (f := fun ω ↦ S k ω ^ 2) (g := fun ω ↦ d k ω ^ 2)
            hSk2.integrable_sq hdk2.integrable_sq,
          integral_const_mul]
      rw [hsum_int, hcross_zero]; push_cast; linarith [ih hk_lt.le]
  have hS_four_rec (k : ℕ) (hk : k ≤ m) :
      ∫ ω, S k ω ^ 4 ∂μ ≤ 4 * A ^ 2 * (k : ℝ) ^ 2 + 3 * B * (k : ℝ) := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      have hSk4 := integrable_pow_four_of_memLp (hS_lp k hk_lt.le)
      have hdk4 := integrable_pow_four_of_memLp (hd_lp k hk_lt)
      have hS3d_int : Integrable (fun ω ↦ S k ω ^ 3 * d k ω) μ :=
        Integrable.mono' ((hSk4.const_mul (3 / 4 : ℝ)).add (hdk4.const_mul (1 / 4 : ℝ)))
          (((hS_sm k hk_lt.le).mono (ℱ.le k)).pow 3 |>.mul
            ((hd_adapt k hk_lt).mono (ℱ.le (k + 1)))).aestronglyMeasurable
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_cube_mul_le_pow_four _ _)
      have hS3d_zero : ∫ ω, S k ω ^ 3 * d k ω ∂μ = 0 := by
        rw [← integral_condExp (ℱ.le k)]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [condExp_mul_of_stronglyMeasurable_left ((hS_sm k hk_lt.le).pow 3) hS3d_int
          ((memLp_two_of_memLp_four (hd_lp k hk_lt)).integrable one_le_two),
          hd_zero k hk_lt] with ω h1 h2
        change μ[(S k ^ 3) * d k | ℱ k] ω = 0; rw [h1]; simp [h2]
      have hS2d2_int : Integrable (fun ω ↦ S k ω ^ 2 * d k ω ^ 2) μ :=
        (memLp_two_sq_of_memLp_four (hS_lp k hk_lt.le)).integrable_mul
          (memLp_two_sq_of_memLp_four (hd_lp k hk_lt))
      have hS2d2_le : ∫ ω, S k ω ^ 2 * d k ω ^ 2 ∂μ ≤ A ^ 2 * (k : ℝ) := by
        rw [← integral_condExp (ℱ.le k)]
        have hpull := condExp_mul_of_stronglyMeasurable_left ((hS_sm k hk_lt.le).pow 2) hS2d2_int
          (memLp_two_of_memLp_four (hd_lp k hk_lt)).integrable_sq
        have hle_ae : μ[fun ω ↦ S k ω ^ 2 * d k ω ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ A * S k ω ^ 2 := by
          filter_upwards [hpull, hd_sq k hk_lt] with ω hp hsq
          change μ[(S k ^ 2) * (fun ω' ↦ d k ω' ^ 2) | ℱ k] ω ≤ A * S k ω ^ 2
          rw [hp]; simp only [Pi.mul_apply, Pi.pow_apply]; rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        calc ∫ ω, (μ[fun ω' ↦ S k ω' ^ 2 * d k ω' ^ 2 | ℱ k]) ω ∂μ
            ≤ ∫ ω, A * S k ω ^ 2 ∂μ := integral_mono_ae integrable_condExp
              ((memLp_two_of_memLp_four (hS_lp k hk_lt.le)).integrable_sq.const_mul A) hle_ae
          _ = A * ∫ ω, S k ω ^ 2 ∂μ := integral_const_mul A _
          _ ≤ A * (A * (k : ℝ)) := mul_le_mul_of_nonneg_left (hS_sq_le k hk_lt.le) hA
          _ = A ^ 2 * (k : ℝ) := by ring
      have hrhs_int : Integrable (fun ω ↦
          ((S k ω ^ 4 + 4 * (S k ω ^ 3 * d k ω)) + 8 * (S k ω ^ 2 * d k ω ^ 2)) +
            3 * d k ω ^ 4) μ :=
        ((hSk4.add (hS3d_int.const_mul 4)).add (hS2d2_int.const_mul 8)).add (hdk4.const_mul 3)
      have hmono : ∫ ω, S (k + 1) ω ^ 4 ∂μ ≤ ∫ ω,
          (((S k ω ^ 4 + 4 * (S k ω ^ 3 * d k ω)) + 8 * (S k ω ^ 2 * d k ω ^ 2)) +
            3 * d k ω ^ 4) ∂μ :=
        integral_mono (integrable_pow_four_of_memLp (hS_lp (k + 1) hk)) hrhs_int fun ω ↦ by
          dsimp only [S]; rw [Finset.sum_range_succ]
          linarith [add_pow_four_le_aux (∑ j ∈ Finset.range k, d j ω) (d k ω)]
      have hrhs_eq :
          (∫ ω, (((S k ω ^ 4 + 4 * (S k ω ^ 3 * d k ω)) + 8 * (S k ω ^ 2 * d k ω ^ 2)) +
              3 * d k ω ^ 4) ∂μ) =
            (∫ ω, S k ω ^ 4 ∂μ) + 8 * (∫ ω, S k ω ^ 2 * d k ω ^ 2 ∂μ) +
              3 * ∫ ω, d k ω ^ 4 ∂μ := by
        rw [integral_add
            (f := fun ω ↦ (S k ω ^ 4 + 4 * (S k ω ^ 3 * d k ω)) + 8 * (S k ω ^ 2 * d k ω ^ 2))
            (g := fun ω ↦ 3 * d k ω ^ 4)
            ((hSk4.add (hS3d_int.const_mul 4)).add (hS2d2_int.const_mul 8)) (hdk4.const_mul 3),
          integral_add (f := fun ω ↦ S k ω ^ 4 + 4 * (S k ω ^ 3 * d k ω))
            (g := fun ω ↦ 8 * (S k ω ^ 2 * d k ω ^ 2))
            (hSk4.add (hS3d_int.const_mul 4)) (hS2d2_int.const_mul 8),
          integral_add (f := fun ω ↦ S k ω ^ 4) (g := fun ω ↦ 4 * (S k ω ^ 3 * d k ω))
            hSk4 (hS3d_int.const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul, hS3d_zero]; ring
      have hih := ih hk_lt.le; have hd4 := hd_four k hk_lt; push_cast
      nlinarith [hmono, hrhs_eq, hih, hS2d2_le, hd4, sq_nonneg A]
  exact hS_four_rec m le_rfl

/-- **Doob–Burkholder maximal 4th-moment inequality** for discrete martingale differences. -/
theorem integral_pow_four_partialSups_abs_sum_le
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ₀} {d : ℕ → Ω₀ → ℝ} {m : ℕ} {A B : ℝ}
    (hA : 0 ≤ A)
    (hd_adapt : ∀ k < m, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd_lp : ∀ k < m, MemLp (d k) (4 : ℕ) μ)
    (hd_zero : ∀ k < m, μ[d k | ℱ k] =ᵐ[μ] 0)
    (hd_sq : ∀ k < m, ∀ᵐ ω ∂μ, (μ[fun ω' ↦ d k ω' ^ 2 | ℱ k]) ω ≤ A)
    (hd_four : ∀ k < m, ∫ ω, d k ω ^ 4 ∂μ ≤ B) :
    ∫ ω, (partialSups (fun k ω' ↦ |∑ j ∈ Finset.range (min k m), d j ω'|) m ω) ^ 4 ∂μ ≤
      16 * A ^ 2 * (m : ℝ) ^ 2 + 12 * B * (m : ℝ) := by
  let d' : ℕ → Ω₀ → ℝ := fun k ω ↦ if k < m then d k ω else 0
  have hd'_adapt (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (d' k) := by
    by_cases hk : k < m
    · simpa [d', hk] using hd_adapt k hk
    · simp only [d', hk, ↓reduceIte]; exact stronglyMeasurable_zero
  have hd'_lp (k : ℕ) : MemLp (d' k) (4 : ℕ) μ := by
    by_cases hk : k < m
    · simpa [d', hk] using hd_lp k hk
    · simp [d', hk]
  have hd'_zero (k : ℕ) : μ[d' k | ℱ k] =ᵐ[μ] 0 := by
    by_cases hk : k < m
    · simpa [d', hk] using hd_zero k hk
    · simp only [d', hk, ↓reduceIte]; exact (condExp_zero (μ := μ) (m := ℱ k) (E := ℝ)).eventuallyEq
  let M : ℕ → Ω₀ → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, d' j ω
  have hM_eq (k : ℕ) (ω : Ω₀) : M k ω = ∑ j ∈ Finset.range (min k m), d j ω := by
    dsimp only [M, d']
    rcases le_total k m with hkm | hmk
    · rw [min_eq_left hkm]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_range.mp hj).trans_le hkm]
    · rw [min_eq_right hmk, ← Finset.sum_range_add_sum_Ico _ hmk]
      have htail : ∑ j ∈ Finset.Ico m k, (if j < m then d j ω else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [not_lt.mpr (Finset.mem_Ico.mp hj).1]
      rw [htail, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
  have hM_sm (k : ℕ) : StronglyMeasurable[ℱ k] (M k) :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hd'_adapt j).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
  have hM_lp (k : ℕ) : MemLp (M k) (4 : ℕ) μ := memLp_finsetSum _ fun j _ ↦ hd'_lp j
  let f : ℕ → Ω₀ → ℝ := fun k ω ↦ (M k ω) ^ 2
  have hf_sub : Submartingale f ℱ μ := by
    refine submartingale_of_condExp_sub_nonneg_nat (fun k ↦ (hM_sm k).pow 2)
      (fun k ↦ (memLp_two_of_memLp_four (hM_lp k)).integrable_sq) fun k ↦ ?_
    have hMk2 := memLp_two_of_memLp_four (hM_lp k)
    have hdk2 := memLp_two_of_memLp_four (hd'_lp k)
    have hcross_int : Integrable (fun ω ↦ M k ω * d' k ω) μ := hMk2.integrable_mul hdk2
    have hexp : f (k + 1) - f k = (2 : ℝ) • (fun ω ↦ M k ω * d' k ω) + fun ω ↦ d' k ω ^ 2 := by
      ext ω; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, M,
        Finset.sum_range_succ]; ring
    rw [hexp]
    have hadd := condExp_add (hcross_int.smul (2 : ℝ)) hdk2.integrable_sq (ℱ k)
    have hsmul := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ M k ω * d' k ω) (ℱ k)
    have hpull := condExp_mul_of_stronglyMeasurable_left (hM_sm k) hcross_int
      (hdk2.integrable one_le_two)
    have hnonneg : 0 ≤ᵐ[μ] μ[fun ω ↦ d' k ω ^ 2 | ℱ k] :=
      condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [hadd, hsmul, hpull, hd'_zero k, hnonneg] with ω ha hs hp h0 hnn
    have hcross0 : μ[fun ω' ↦ M k ω' * d' k ω' | ℱ k] ω = 0 := by
      change μ[M k * d' k | ℱ k] ω = 0; rw [hp]; simp [h0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha hs hnn ⊢
    rw [ha, hs, hcross0, mul_zero, zero_add]; exact hnn
  have hdoob := hf_sub.integral_sq_partialSups_le (fun _ ↦ .of_forall fun _ ↦ sq_nonneg _) m
    (memLp_two_sq_of_memLp_four (hM_lp m))
  have hsup_eq (ω : Ω₀) :
      (partialSups (fun k ω' ↦ |∑ j ∈ Finset.range (min k m), d j ω'|) m ω) ^ 4 =
        (partialSups f m ω) ^ 2 := by
    let g : ℕ → Ω₀ → ℝ := fun k ω' ↦ |∑ j ∈ Finset.range (min k m), d j ω'|
    have hps : (partialSups g m ω) ^ 2 = partialSups f m ω := by
      apply le_antisymm
      · have hsup_g : partialSups g m ω =
            (Finset.Iic m).sup' Finset.nonempty_Iic (fun k ↦ g k ω) := by
          rw [partialSups_apply, Finset.sup'_apply]
        have hsup_f : partialSups f m ω =
            (Finset.Iic m).sup' Finset.nonempty_Iic (fun k ↦ f k ω) := by
          rw [partialSups_apply, Finset.sup'_apply]
        rw [hsup_g, hsup_f]
        obtain ⟨k, hk, hmax⟩ :=
          Finset.exists_mem_eq_sup' (s := Finset.Iic m) Finset.nonempty_Iic (fun k ↦ g k ω)
        rw [hmax]
        have hgk : (g k ω) ^ 2 = f k ω := by dsimp only [g, f]; rw [sq_abs, ← hM_eq k ω]
        rw [hgk]; exact Finset.le_sup' (f := fun k ↦ f k ω) hk
      · have hsup_f : partialSups f m ω =
            (Finset.Iic m).sup' Finset.nonempty_Iic (fun k ↦ f k ω) := by
          rw [partialSups_apply, Finset.sup'_apply]
        rw [hsup_f]
        refine Finset.sup'_le _ _ fun k hk ↦ ?_
        have hle : g k ω ≤ partialSups g m ω := le_partialSups_of_le g (Finset.mem_Iic.mp hk) ω
        have hfk : f k ω = (g k ω) ^ 2 := by dsimp only [g, f]; rw [hM_eq k ω, sq_abs]
        rw [hfk]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    calc (partialSups g m ω) ^ 4 = ((partialSups g m ω) ^ 2) ^ 2 := by ring
      _ = (partialSups f m ω) ^ 2 := by rw [hps]
  simp_rw [hsup_eq]
  rw [show (fun ω ↦ (f m ω) ^ 2) = fun ω ↦ (∑ j ∈ Finset.range m, d j ω) ^ 4 by
    ext ω; dsimp only [f]; rw [hM_eq m ω, min_self]; ring] at hdoob
  linarith [integral_sum_pow_four_le_of_martingale_diff hA hd_adapt hd_lp hd_zero hd_sq hd_four]

/-- Maximal tail bound from `integral_pow_four_partialSups_abs_sum_le`. -/
theorem measureReal_exists_le_abs_sum_ge_le_of_martingale_diff
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ₀} {d : ℕ → Ω₀ → ℝ} {m : ℕ} {A B η : ℝ}
    (hA : 0 ≤ A) (hη : 0 < η)
    (hd_adapt : ∀ k < m, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd_lp : ∀ k < m, MemLp (d k) (4 : ℕ) μ)
    (hd_zero : ∀ k < m, μ[d k | ℱ k] =ᵐ[μ] 0)
    (hd_sq : ∀ k < m, ∀ᵐ ω ∂μ, (μ[fun ω' ↦ d k ω' ^ 2 | ℱ k]) ω ≤ A)
    (hd_four : ∀ k < m, ∫ ω, d k ω ^ 4 ∂μ ≤ B) :
    μ.real {ω | ∃ k ≤ m, η ≤ |∑ j ∈ Finset.range k, d j ω|} ≤
      (16 * A ^ 2 * (m : ℝ) ^ 2 + 12 * B * (m : ℝ)) / η ^ 4 := by
  let g : ℕ → Ω₀ → ℝ := fun k ω ↦ |∑ j ∈ Finset.range (min k m), d j ω|
  let G : Ω₀ → ℝ := fun ω ↦ (partialSups g m ω) ^ 4
  have hG_int : Integrable G μ := by
    have hps_lp : MemLp (partialSups g m) (4 : ℕ) μ := by
      rw [partialSups_apply]
      exact Finset.sup'_induction _ _ (p := fun h ↦ MemLp h (4 : ℕ) μ)
        (fun _ hf _ hg ↦ hf.sup hg) fun k _ ↦
          (memLp_finsetSum _ fun j hj ↦
            hd_lp j ((Finset.mem_range.mp hj).trans_le (min_le_right k m))).abs
    exact integrable_pow_four_of_memLp hps_lp
  have hsub : {ω | ∃ k ≤ m, η ≤ |∑ j ∈ Finset.range k, d j ω|} ⊆ {ω | η ^ 4 ≤ G ω} := by
    rintro ω ⟨k, hk, hle⟩
    exact pow_le_pow_left₀ hη.le
      ((by simpa [g, min_eq_left hk] using hle : η ≤ g k ω).trans (le_partialSups_of_le g hk ω)) 4
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ by positivity) hG_int (η ^ 4)
  exact (measureReal_mono hsub).trans ((le_div_iff₀' (pow_pos hη 4)).mpr
    (hmarkov.trans (integral_pow_four_partialSups_abs_sum_le hA hd_adapt hd_lp hd_zero
      hd_sq hd_four)))

private lemma polygonalAux_eq_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (K : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (K : ℝ) ((K : ℝ) + 1)) :
    ∑ j ∈ Finset.range ⌊u⌋₊, x j + (u - (⌊u⌋₊ : ℝ)) • x ⌊u⌋₊ =
      ∑ j ∈ Finset.range K, x j + (u - (K : ℝ)) • x K := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := Nat.cast_add_one K
    rw [← hcast, Nat.floor_natCast, Finset.sum_range_succ, sub_self, zero_smul,
      add_zero, hcast, add_sub_cancel_left, one_smul]
  · simp [(Nat.floor_eq_iff ((Nat.cast_nonneg K).trans hu.1)).mpr ⟨hu.1, hlt⟩]

private lemma continuousOn_polygonal_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) :
    ∀ K : ℕ, ContinuousOn (fun u : ℝ ↦ ∑ j ∈ Finset.range ⌊u⌋₊, x j + (u - (⌊u⌋₊ : ℝ)) • x ⌊u⌋₊)
      (Set.Icc 0 (K : ℝ))
  | 0 => by rw [Nat.cast_zero, Set.Icc_self]; exact continuousOn_singleton _ _
  | K + 1 => by
      rw [Nat.cast_add_one, ← Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg K) (by linarith)]
      refine (continuousOn_polygonal_Icc x K).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      exact ContinuousOn.congr (by fun_prop) fun u hu ↦ polygonalAux_eq_on_Icc x K hu

/-- Continuity of the piecewise-linear polygonal path `u ↦ ∑_{j < ⌊max c 0 * u⌋₊} x j + ...`. -/
theorem continuous_polygonalPath_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : ℕ → E) :
    Continuous (fun u : ℝ≥0 ↦
      ∑ j ∈ Finset.range ⌊max c 0 * (u : ℝ)⌋₊, x j +
        (max c 0 * (u : ℝ) - (⌊max c 0 * (u : ℝ)⌋₊ : ℝ)) • x ⌊max c 0 * (u : ℝ)⌋₊) := by
  rw [continuous_iff_continuousAt]; intro u₀
  obtain ⟨K, hK⟩ := exists_nat_gt (max c 0 * (u₀ : ℝ))
  have hK1 : max c 0 * (u₀ : ℝ) < ((K + 1 : ℕ) : ℝ) :=
    hK.trans_le (by exact_mod_cast Nat.le_succ K)
  have hmul_cont : Continuous (fun u : ℝ≥0 ↦ max c 0 * (u : ℝ)) :=
    continuous_const.mul NNReal.continuous_coe
  let S : Set ℝ≥0 := {u : ℝ≥0 | max c 0 * (u : ℝ) ≤ ((K + 1 : ℕ) : ℝ)}
  have hmem : S ∈ 𝓝 u₀ :=
    Filter.mem_of_superset ((isOpen_lt hmul_cont continuous_const).mem_nhds hK1) fun _ h ↦ h.le
  have hmaps : Set.MapsTo (fun u : ℝ≥0 ↦ max c 0 * (u : ℝ)) S (Set.Icc 0 ((K + 1 : ℕ) : ℝ)) :=
    fun u hu ↦ ⟨mul_nonneg (le_max_right c 0) u.coe_nonneg, hu⟩
  exact ((continuousOn_polygonal_Icc x (K + 1)).comp hmul_cont.continuousOn hmaps).continuousAt hmem

/-- Half-line piecewise-linear polygonal partial-sum path in `C(ℝ≥0, E)` at clock rate `c : ℝ`
(guarded with `max c 0`). -/
noncomputable def polygonalPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : ℕ → E) : C(ℝ≥0, E) :=
  ⟨fun u : ℝ≥0 ↦ ∑ j ∈ Finset.range ⌊max c 0 * (u : ℝ)⌋₊, x j +
      (max c 0 * (u : ℝ) - (⌊max c 0 * (u : ℝ)⌋₊ : ℝ)) • x ⌊max c 0 * (u : ℝ)⌋₊,
    continuous_polygonalPath_aux c x⟩

/-- Definitional expansion of `ProbabilityTheory.polygonalPath`. -/
theorem polygonalPath_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : ℕ → E) :
    ⇑(polygonalPath c x) = fun u : ℝ≥0 ↦
      ∑ j ∈ Finset.range ⌊max c 0 * (u : ℝ)⌋₊, x j +
        (max c 0 * (u : ℝ) - (⌊max c 0 * (u : ℝ)⌋₊ : ℝ)) • x ⌊max c 0 * (u : ℝ)⌋₊ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.polygonalPath` for `0 ≤ c`. -/
@[simp, grind =]
theorem polygonalPath_apply_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (x : ℕ → E) (u : ℝ≥0) :
    polygonalPath c x u =
      ∑ j ∈ Finset.range ⌊c * (u : ℝ)⌋₊, x j +
        (c * (u : ℝ) - (⌊c * (u : ℝ)⌋₊ : ℝ)) • x ⌊c * (u : ℝ)⌋₊ := by
  simp [polygonalPath, max_eq_left hc]

/-- At `u = 0`, `polygonalPath c x 0 = 0`. -/
@[simp, grind =]
theorem polygonalPath_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : ℕ → E) : polygonalPath c x 0 = 0 := by simp [polygonalPath]

/-- Node evaluation of `polygonalPath c x` at `k / c` when `0 < c`. -/
theorem polygonalPath_node {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (x : ℕ → E) (k : ℕ) :
    polygonalPath c x (Real.toNNReal ((k : ℝ) / c)) = ∑ j ∈ Finset.range k, x j := by
  rw [polygonalPath_apply_of_nonneg hc.le, Real.coe_toNNReal _ (by positivity)]
  simp [mul_div_cancel₀ _ hc.ne']

/-- Additivity of `polygonalPath c` in the increment sequence `x`. -/
theorem polygonalPath_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x y : ℕ → E) : polygonalPath c (x + y) = polygonalPath c x + polygonalPath c y := by
  ext u; simp only [polygonalPath, ContinuousMap.coe_mk, ContinuousMap.add_apply, Pi.add_apply,
    Finset.sum_add_distrib, smul_add]; abel

/-- Remainder bound between `polygonalPath c x u` and `∑ j < ⌊c * u⌋₊, x j` when `0 ≤ c`. -/
theorem norm_polygonalPath_sub_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (x : ℕ → E) (u : ℝ≥0) :
    ‖polygonalPath c x u - ∑ j ∈ Finset.range ⌊c * (u : ℝ)⌋₊, x j‖ ≤ ‖x ⌊c * (u : ℝ)⌋₊‖ := by
  rw [polygonalPath_apply_of_nonneg hc, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Nat.lt_floor_add_one (c * (u : ℝ))])

/-- Restriction of `polygonalPath c x` to the compact interval `Set.Icc (0 : ℝ) N`. -/
noncomputable def polygonalPathIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (c : ℝ) (x : ℕ → E) : C(Set.Icc (0 : ℝ) (N : ℝ), E) :=
  ContinuousMap.restrictIccReal N (polygonalPath c x)

/-- Pointwise evaluation of `polygonalPathIcc N c x` for `0 ≤ c`. -/
@[simp, grind =]
theorem polygonalPathIcc_apply_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (x : ℕ → E) (t : Set.Icc (0 : ℝ) (N : ℝ)) :
    polygonalPathIcc N c x t =
      ∑ j ∈ Finset.range ⌊c * t.1⌋₊, x j + (c * t.1 - (⌊c * t.1⌋₊ : ℝ)) • x ⌊c * t.1⌋₊ := by
  have h := polygonalPath_apply_of_nonneg hc x (⟨t.1, t.2.1⟩ : ℝ≥0)
  exact h

/-- At the left endpoint `0`, `polygonalPathIcc N c x ⟨0, ...⟩ = 0`. -/
@[simp, grind =]
theorem polygonalPathIcc_apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (c : ℝ) (x : ℕ → E) :
    polygonalPathIcc N c x ⟨0, left_mem_Icc.mpr (Nat.cast_nonneg N)⟩ = 0 := by
  change polygonalPath c x 0 = 0; exact polygonalPath_zero c x

/-- Borel measurability of `ω ↦ polygonalPath c (fun k ↦ X k ω)`. -/
theorem measurable_polygonalPath {Ω₀ E : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (c : ℝ) {X : ℕ → Ω₀ → E}
    (hX : ∀ k, Measurable (X k)) : Measurable (fun ω ↦ polygonalPath c (fun k ↦ X k ω)) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]; intro u _
  simp only [polygonalPath_def]
  exact (Finset.measurable_sum _ fun j _ ↦ hX j).add ((hX _).const_smul _)

/-- `μ`-a.e. measurability of `ω ↦ polygonalPath c (fun k ↦ X k ω)`. -/
theorem aemeasurable_polygonalPath {Ω₀ E : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (c : ℝ) {X : ℕ → Ω₀ → E}
    (hX : ∀ k, AEMeasurable (X k) μ) :
    AEMeasurable (fun ω ↦ polygonalPath c (fun k ↦ X k ω)) μ := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]; intro u _
  simp only [polygonalPath_def]
  exact (Finset.aemeasurable_fun_sum _ fun j _ ↦ hX j).add ((hX _).const_smul _)

private lemma dist_polygonal_sum_le_norm_sum_Ico {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) {a b : ℕ} {u : ℝ}
    (hu₀ : (a : ℝ) ≤ u) (hub : u ≤ (b : ℝ)) :
    ∃ r, a ≤ r ∧ r ≤ b + 1 ∧
      dist (∑ j ∈ Finset.range ⌊u⌋₊, x j + (u - (⌊u⌋₊ : ℝ)) • x ⌊u⌋₊)
        (∑ i ∈ Finset.range a, x i) ≤ ‖∑ i ∈ Finset.Ico a r, x i‖ := by
  have hu_nn : 0 ≤ u := (Nat.cast_nonneg a).trans hu₀
  let q : ℕ := ⌊u⌋₊
  have ha_le_q : a ≤ q := (Nat.le_floor_iff hu_nn).mpr hu₀
  have hq_le_b : q ≤ b := Nat.floor_le_of_le hub
  let θ : ℝ := u - (q : ℝ)
  have hθ₀ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hu_nn)
  have hθ₁ : θ ≤ 1 := by linarith [Nat.lt_floor_add_one u]
  have hconv : (∑ j ∈ Finset.range q, x j + θ • x q) - ∑ i ∈ Finset.range a, x i =
      (1 - θ) • (∑ i ∈ Finset.Ico a q, x i) + θ • (∑ i ∈ Finset.Ico a (q + 1), x i) := by
    rw [Finset.sum_Ico_eq_sub _ ha_le_q, Finset.sum_Ico_eq_sub _ (ha_le_q.trans (Nat.le_succ q)),
      Finset.sum_range_succ]
    simp only [smul_sub, smul_add, sub_smul, one_smul]; abel
  have hnorm_le : dist (∑ j ∈ Finset.range q, x j + θ • x q) (∑ i ∈ Finset.range a, x i) ≤
      max ‖∑ i ∈ Finset.Ico a q, x i‖ ‖∑ i ∈ Finset.Ico a (q + 1), x i‖ := by
    rw [dist_eq_norm, hconv]
    calc ‖(1 - θ) • (∑ i ∈ Finset.Ico a q, x i) + θ • (∑ i ∈ Finset.Ico a (q + 1), x i)‖
        ≤ ‖(1 - θ) • (∑ i ∈ Finset.Ico a q, x i)‖ + ‖θ • (∑ i ∈ Finset.Ico a (q + 1), x i)‖ :=
          norm_add_le _ _
      _ = (1 - θ) * ‖∑ i ∈ Finset.Ico a q, x i‖ + θ * ‖∑ i ∈ Finset.Ico a (q + 1), x i‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hθ₁), abs_of_nonneg hθ₀]
      _ ≤ (1 - θ) * max ‖∑ i ∈ Finset.Ico a q, x i‖ ‖∑ i ∈ Finset.Ico a (q + 1), x i‖ +
            θ * max ‖∑ i ∈ Finset.Ico a q, x i‖ ‖∑ i ∈ Finset.Ico a (q + 1), x i‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ₁))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ₀)
      _ = max ‖∑ i ∈ Finset.Ico a q, x i‖ ‖∑ i ∈ Finset.Ico a (q + 1), x i‖ := by ring
  rcases le_total ‖∑ i ∈ Finset.Ico a q, x i‖ ‖∑ i ∈ Finset.Ico a (q + 1), x i‖ with hle | hle
  · rw [max_eq_right hle] at hnorm_le
    exact ⟨q + 1, ha_le_q.trans (Nat.le_succ q), Nat.succ_le_succ hq_le_b, hnorm_le⟩
  · rw [max_eq_left hle] at hnorm_le
    exact ⟨q, ha_le_q, hq_le_b.trans (Nat.le_succ b), hnorm_le⟩

private lemma polygonalPathIcc_grid_excursion {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N m : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (x : ℕ → E) (j : Fin m) {t : Set.Icc (0 : ℝ) (N : ℝ)}
    (ht₁ : (j : ℝ) * ((N : ℝ) / m) ≤ t.1) (ht₂ : t.1 ≤ ((j : ℝ) + 1) * ((N : ℝ) / m)) :
    let a := ⌊c * ((j : ℝ) * ((N : ℝ) / m))⌋₊
    let L := ⌊c * ((N : ℝ) / m)⌋₊ + 3
    ∃ k ≤ L,
      dist (polygonalPathIcc N c x t)
        (polygonalPathIcc N c x ⟨(j : ℝ) * ((N : ℝ) / m),
          ⟨by positivity, by
            rw [mul_div_left_comm]
            exact mul_le_of_le_one_right (Nat.cast_nonneg N)
              (div_le_one_of_le₀ (Nat.cast_le.mpr j.isLt.le) (Nat.cast_nonneg m))⟩⟩) ≤
        2 * ‖∑ i ∈ Finset.Ico a (a + k), x i‖ := by
  intro a L
  let u₀ : ℝ := c * ((j : ℝ) * ((N : ℝ) / m))
  let u₁ : ℝ := c * (((j : ℝ) + 1) * ((N : ℝ) / m))
  let b : ℕ := a + ⌊c * ((N : ℝ) / m)⌋₊ + 2
  have ha_le_u₀ : (a : ℝ) ≤ u₀ := Nat.floor_le (by positivity)
  have hu₁_le_b : u₁ ≤ (b : ℝ) := by
    have heq : u₁ = u₀ + c * ((N : ℝ) / m) := by dsimp [u₀, u₁]; ring
    have h1 := Nat.lt_floor_add_one u₀; have h2 := Nat.lt_floor_add_one (c * ((N : ℝ) / m))
    have ha_eq : (a : ℝ) = (⌊u₀⌋₊ : ℝ) := rfl
    dsimp only [b]; push_cast; linarith
  obtain ⟨r₁, hr₁a, hr₁b, hd₁⟩ := dist_polygonal_sum_le_norm_sum_Ico x
    (ha_le_u₀.trans (mul_le_mul_of_nonneg_left ht₁ hc))
    ((mul_le_mul_of_nonneg_left ht₂ hc).trans hu₁_le_b)
  obtain ⟨r₂, hr₂a, hr₂b, hd₂⟩ := dist_polygonal_sum_le_norm_sum_Ico x ha_le_u₀
    ((mul_le_mul_of_nonneg_left (by gcongr; linarith) hc).trans hu₁_le_b)
  simp only [polygonalPathIcc_apply_of_nonneg N hc]
  have htri := dist_triangle_right
    (∑ i ∈ Finset.range ⌊c * t.1⌋₊, x i + (c * t.1 - (⌊c * t.1⌋₊ : ℝ)) • x ⌊c * t.1⌋₊)
    (∑ i ∈ Finset.range ⌊u₀⌋₊, x i + (u₀ - (⌊u₀⌋₊ : ℝ)) • x ⌊u₀⌋₊)
    (∑ i ∈ Finset.range a, x i)
  rcases le_total ‖∑ i ∈ Finset.Ico a r₁, x i‖ ‖∑ i ∈ Finset.Ico a r₂, x i‖ with hle | hle
  · refine ⟨r₂ - a, by omega, ?_⟩; rw [Nat.add_sub_of_le hr₂a]; linarith
  · refine ⟨r₁ - a, by omega, ?_⟩; rw [Nat.add_sub_of_le hr₁a]; linarith

private lemma setOf_modulusOfContinuity_Icc_subset_iUnion {N m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ (N : ℝ) / m) (η : ℝ) :
    {γ : C(Set.Icc (0 : ℝ) (N : ℝ), ℝ) | η ≤ γ.modulusOfContinuity δ} ⊆
      ⋃ j : Fin m, {γ : C(Set.Icc (0 : ℝ) (N : ℝ), ℝ) | ∃ t : Set.Icc (0 : ℝ) (N : ℝ),
        ((j : ℝ) * ((N : ℝ) / m) ≤ t.1 ∧ t.1 ≤ ((j : ℝ) + 1) * ((N : ℝ) / m)) ∧
          η / 3 ≤ dist (γ t) (γ ⟨(j : ℝ) * ((N : ℝ) / m),
            ⟨by positivity, by
              rw [mul_div_left_comm]
              exact mul_le_of_le_one_right (Nat.cast_nonneg N)
                (div_le_one_of_le₀ (Nat.cast_le.mpr j.isLt.le) (Nat.cast_nonneg m))⟩⟩)} := by
  intro γ hγη; change η ≤ γ.modulusOfContinuity δ at hγη
  let xPt : Fin m → Set.Icc (0 : ℝ) (N : ℝ) := fun j ↦ ⟨(j : ℝ) * ((N : ℝ) / m),
    ⟨by positivity, by
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right (Nat.cast_nonneg N)
        (div_le_one_of_le₀ (Nat.cast_le.mpr j.isLt.le) (Nat.cast_nonneg m))⟩⟩
  have hcell_max : ∀ j : Fin m, ∃ tj : Set.Icc (0 : ℝ) (N : ℝ),
      ((j : ℝ) * ((N : ℝ) / m) ≤ tj.1 ∧ tj.1 ≤ ((j : ℝ) + 1) * ((N : ℝ) / m)) ∧
        ∀ t : Set.Icc (0 : ℝ) (N : ℝ),
          ((j : ℝ) * ((N : ℝ) / m) ≤ t.1 ∧ t.1 ≤ ((j : ℝ) + 1) * ((N : ℝ) / m)) →
            dist (γ t) (γ (xPt j)) ≤ dist (γ tj) (γ (xPt j)) := fun j ↦ by
    let Cj : Set (Set.Icc (0 : ℝ) (N : ℝ)) :=
      {t | (j : ℝ) * ((N : ℝ) / m) ≤ t.1 ∧ t.1 ≤ ((j : ℝ) + 1) * ((N : ℝ) / m)}
    have hCj_comp : IsCompact Cj :=
      ((isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)).isCompact
    have hxPt_mem : xPt j ∈ Cj :=
      ⟨le_rfl, by change (j : ℝ) * ((N : ℝ) / m) ≤ ((j : ℝ) + 1) * ((N : ℝ) / m); gcongr; linarith⟩
    obtain ⟨tj, htj_mem, htj_max⟩ :=
      hCj_comp.exists_isMaxOn ⟨xPt j, hxPt_mem⟩ (γ.continuous.dist continuous_const).continuousOn
    exact ⟨tj, htj_mem, fun t ht ↦ htj_max ht⟩
  choose tj htj_mem htj_max using hcell_max
  obtain ⟨j₀, -, hj₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin m ↦ dist (γ (tj j)) (γ (xPt j)))
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
  have hmod : γ.modulusOfContinuity δ ≤ 3 * dist (γ (tj j₀)) (γ (xPt j₀)) := by
    refine ContinuousMap.modulusOfContinuity_le_three_mul_of_grid (Nat.cast_nonneg N) γ hm hδ₀
      (by simpa using hδ) dist_nonneg fun j t ht ↦ ?_
    have ht' : (j : ℝ) * ((N : ℝ) / m) ≤ t.1 ∧ t.1 ≤ ((j : ℝ) + 1) * ((N : ℝ) / m) := by
      simpa [zero_add, sub_zero] using ht
    convert (htj_max j t ht').trans (hj₀_max j (Finset.mem_univ j)) using 3; ext; simp [xPt]
  exact Set.mem_iUnion.mpr ⟨j₀, tj j₀, htj_mem j₀, by linarith [hγη.trans hmod]⟩

private lemma exists_delta_modulusOfContinuity_le_single {T E : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [PseudoMetricSpace E]
    (Q : Measure C(T, E)) [IsFiniteMeasure Q] {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, Q {γ | η ≤ γ.modulusOfContinuity δ} ≤ ε := by
  let A (k : ℕ) : Set C(T, E) := {γ | η ≤ γ.modulusOfContinuity (1 / ((k : ℝ) + 1))}
  have hA_anti : Antitone A := fun _ _ hk γ hγ ↦
    le_trans hγ (γ.modulusOfContinuity_mono (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  have hA_inter : (⋂ k : ℕ, A k) = ∅ := by
    ext γ; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    have htend := γ.tendsto_modulusOfContinuity_zero.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 η hη).exists
    exact ⟨k, not_le.mpr hk⟩
  have htend_Q : Tendsto (fun k ↦ Q (A k)) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ := Q) (s := A)
      (fun k ↦ (measurableSet_le measurable_const
        (ContinuousMap.measurable_modulusOfContinuity _)).nullMeasurableSet)
      hA_anti ⟨0, measure_ne_top Q _⟩
    rwa [hA_inter, measure_empty] at hlim
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend_Q).2 ε hε).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk.le⟩

private lemma exists_delta_modulusOfContinuity_le_fin {T E : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [PseudoMetricSpace E]
    (Q : ℕ → Measure C(T, E)) [∀ n, IsFiniteMeasure (Q n)]
    {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) (n₀ : ℕ) :
    ∃ δ > 0, ∀ n < n₀, Q n {γ | η ≤ γ.modulusOfContinuity δ} ≤ ε := by
  induction n₀ with
  | zero => exact ⟨1, zero_lt_one, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ n₀ ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_delta_modulusOfContinuity_le_single (Q n₀) hη hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun n hn ↦ ?_⟩
    have hsub₁ : {γ : C(T, E) | η ≤ γ.modulusOfContinuity (min δ₁ δ₂)} ⊆
        {γ | η ≤ γ.modulusOfContinuity δ₁} :=
      fun γ hγ ↦ le_trans hγ (γ.modulusOfContinuity_mono (min_le_left _ _))
    have hsub₂ : {γ : C(T, E) | η ≤ γ.modulusOfContinuity (min δ₁ δ₂)} ⊆
        {γ | η ≤ γ.modulusOfContinuity δ₂} :=
      fun γ hγ ↦ le_trans hγ (γ.modulusOfContinuity_mono (min_le_right _ _))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact (measure_mono hsub₁).trans (hδ₁ n hlt)
    · exact (measure_mono hsub₂).trans hδ₂

/-- **Tightness of rate-`c n` polygonal martingale paths on `C([0, N], ℝ)`**. -/
theorem isTightMeasureSet_polygonalPath_Icc_of_martingale_diff
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {d : (n : ℕ) → ℕ → Ω n → ℝ}
    {c B : ℕ → ℝ} {A : ℝ} (N : ℕ)
    (hc_pos : ∀ n, 0 < c n) (hc_top : Tendsto c atTop atTop)
    (hA : 0 ≤ A) (hB_nn : ∀ n, 0 ≤ B n) (hB_lim : Tendsto B atTop (𝓝 0))
    (hd_adapt : ∀ n k, StronglyMeasurable[ℱ n (k + 1)] (d n k))
    (hd_lp : ∀ n, ∀ k ≤ ⌊c n * (N : ℝ)⌋₊ + 3, MemLp (d n k) (4 : ℕ) (P n))
    (hd_zero : ∀ n, ∀ k ≤ ⌊c n * (N : ℝ)⌋₊ + 3, (P n)[d n k | ℱ n k] =ᵐ[P n] 0)
    (hd_sq : ∀ n, ∀ k ≤ ⌊c n * (N : ℝ)⌋₊ + 3,
      ∀ᵐ ω ∂P n, ((P n)[fun ω' ↦ d n k ω' ^ 2 | ℱ n k]) ω ≤ A / c n)
    (hd_four : ∀ n, ∀ k ≤ ⌊c n * (N : ℝ)⌋₊ + 3, ∫ ω, d n k ω ^ 4 ∂P n ≤ B n / c n) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (P n).map (fun ω ↦ polygonalPathIcc N (c n) (fun k ↦ d n k ω))) := by
  let W (n : ℕ) (ω : Ω n) : C(Set.Icc (0 : ℝ) (N : ℝ), ℝ) :=
    polygonalPathIcc N (c n) (fun k ↦ d n k ω)
  have hW_ae (n : ℕ) : AEMeasurable (W n) (P n) :=
    (ContinuousMap.continuous_restrictIccReal N).measurable.comp_aemeasurable
      (aemeasurable_polygonalPath (c n) fun k ↦
        ((hd_adapt n k).mono ((ℱ n).le (k + 1))).aemeasurable)
  have hW_prob (n : ℕ) : IsProbabilityMeasure ((P n).map (W n)) :=
    (Measure.isProbabilityMeasure_map_iff (hW_ae n)).mpr inferInstance
  rw [isTightMeasureSet_continuousMap_Icc_iff_eval_left_and_modulus (Nat.cast_nonneg N)]
  refine ⟨?_, ?_⟩
  · have heval0 (n : ℕ) : ((P n).map (W n)).map
        (fun γ : C(Set.Icc (0 : ℝ) (N : ℝ), ℝ) ↦ γ ⟨0, left_mem_Icc.mpr (Nat.cast_nonneg N)⟩) =
        Measure.dirac 0 := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (ContinuousMap.measurable_eval _).aemeasurable (hW_ae n)]
      have hzero : ((fun γ : C(Set.Icc (0 : ℝ) (N : ℝ), ℝ) ↦
          γ ⟨0, left_mem_Icc.mpr (Nat.cast_nonneg N)⟩) ∘ W n) = fun _ ↦ (0 : ℝ) := by
        ext ω; exact polygonalPathIcc_apply_zero N (c n) _
      simp [hzero]
    have himg : ((fun Q : Measure C(Set.Icc (0 : ℝ) (N : ℝ), ℝ) ↦
        Q.map (fun γ ↦ γ ⟨0, left_mem_Icc.mpr (Nat.cast_nonneg N)⟩)) ''
          Set.range fun n ↦ (P n).map (W n)) = {Measure.dirac 0} := by
      ext ν; constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; simp [heval0 n]
      · rintro rfl; exact ⟨(P 0).map (W 0), ⟨0, rfl⟩, heval0 0⟩
    rw [himg]; exact isTightMeasureSet_singleton
  · rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · intro η hη ε _; refine ⟨1, zero_lt_one, ?_⟩; rintro _ ⟨n, rfl⟩
      have hemp : {γ : C(Set.Icc (0 : ℝ) ((0 : ℕ) : ℝ), ℝ) | η ≤ γ.modulusOfContinuity 1} = ∅ := by
        ext γ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have h0 : γ.modulusOfContinuity 1 ≤ 0 := by
          rw [ContinuousMap.modulusOfContinuity_le_iff zero_le_one le_rfl]
          intro s t _
          have hs : s = t := Subtype.ext (by
            have hs1 := s.2.1; have hs2 := s.2.2; have ht1 := t.2.1; have ht2 := t.2.2
            norm_num at hs2 ht2; linarith)
          subst hs; simp
        linarith
      simp [hemp]
    · intro η hη ε hε
      have hε_real : 0 < (min ε 1).toReal :=
        ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
          ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
      let ε₀ : ℝ := (min ε 1).toReal
      let C_num : ℝ := 256 * A ^ 2 * (N : ℝ) ^ 2 + 1
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (C_num * (6 / η) ^ 4 / (ε₀ / 2))
      let m : ℕ := max m₀ 1
      have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right m₀ 1)
      have hNm_pos : 0 < (N : ℝ) / m := by positivity
      have hev_c : ∀ᶠ n in atTop, (m : ℝ) / (N : ℝ) ≤ c n := hc_top.eventually_ge_atTop _
      have hev_B : ∀ᶠ n in atTop, (48 * B n * (N : ℝ)) * (6 / η) ^ 4 < ε₀ / 2 := by
        have h0 : Tendsto (fun n ↦ (48 * B n * (N : ℝ)) * (6 / η) ^ 4) atTop (𝓝 0) := by
          simpa using (hB_lim.const_mul 48 |>.mul_const (N : ℝ)).mul_const ((6 / η) ^ 4)
        exact (tendsto_order.mp h0).2 (ε₀ / 2) (half_pos hε_real)
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hev_c.and hev_B)
      have htail_bound : ∀ n ≥ n₀,
          ((P n).map (W n)) {γ | η ≤ γ.modulusOfContinuity ((N : ℝ) / m)} ≤ ε := by
        intro n hn; obtain ⟨hcn_m, hBn_small⟩ := hn₀ n hn
        rw [Measure.map_apply_of_aemeasurable (hW_ae n)
          (measurableSet_le measurable_const (ContinuousMap.measurable_modulusOfContinuity _))]
        let L : ℕ := ⌊c n * ((N : ℝ) / m)⌋₊ + 3
        let a (j : Fin m) : ℕ := ⌊c n * ((j : ℝ) * ((N : ℝ) / m))⌋₊
        have hsub : W n ⁻¹' {γ | η ≤ γ.modulusOfContinuity ((N : ℝ) / m)} ⊆
            ⋃ j : Fin m, {ω | ∃ k ≤ L, η / 6 ≤ |∑ i ∈ Finset.Ico (a j) (a j + k), d n i ω|} := by
          intro ω hω
          rcases Set.mem_iUnion.mp
            (setOf_modulusOfContinuity_Icc_subset_iUnion hm_pos hNm_pos.le le_rfl η hω) with
            ⟨j, t, ⟨ht₁, ht₂⟩, hdist_ge⟩
          obtain ⟨k, hkL, hex⟩ := polygonalPathIcc_grid_excursion (hc_pos n).le
            (fun i ↦ d n i ω) j ht₁ ht₂
          rw [Real.norm_eq_abs] at hex
          exact Set.mem_iUnion.mpr ⟨j, k, hkL, by linarith⟩
        have hblock_real (j : Fin m) :
            (P n).real {ω | ∃ k ≤ L, η / 6 ≤ |∑ i ∈ Finset.Ico (a j) (a j + k), d n i ω|} ≤
              (16 * (A / c n) ^ 2 * (L : ℝ) ^ 2 + 12 * (B n / c n) * (L : ℝ)) / (η / 6) ^ 4 := by
          let 𝒢 : Filtration ℕ (mΩ n) :=
            ⟨fun k ↦ ℱ n (a j + k), fun _ _ hkl ↦ (ℱ n).mono (Nat.add_le_add_left hkl _),
              fun k ↦ (ℱ n).le _⟩
          have hcn_nn : 0 ≤ c n := (hc_pos n).le
          have hajL_le (k : ℕ) (hk : k < L) : a j + k ≤ ⌊c n * (N : ℝ)⌋₊ + 3 := by
            have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
            have hsum_real : c n * ((j : ℝ) * ((N : ℝ) / m)) + c n * ((N : ℝ) / m) ≤
                c n * (N : ℝ) := by
              calc c n * ((j : ℝ) * ((N : ℝ) / m)) + c n * ((N : ℝ) / m)
                  = c n * (N : ℝ) * (((j : ℝ) + 1) / m) := by ring
                _ ≤ c n * (N : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hj1 (Nat.cast_nonneg m))
                      (mul_nonneg hcn_nn (Nat.cast_nonneg N))
                _ = c n * (N : ℝ) := mul_one _
            have haj_fl : a j + ⌊c n * ((N : ℝ) / m)⌋₊ ≤ ⌊c n * (N : ℝ)⌋₊ :=
              (Nat.le_floor_iff (mul_nonneg hcn_nn (Nat.cast_nonneg N))).mpr (by
                push_cast
                have hfl1 : (a j : ℝ) ≤ c n * ((j : ℝ) * ((N : ℝ) / m)) :=
                  Nat.floor_le (mul_nonneg hcn_nn (mul_nonneg (Nat.cast_nonneg _) hNm_pos.le))
                have hfl2 : (⌊c n * ((N : ℝ) / m)⌋₊ : ℝ) ≤ c n * ((N : ℝ) / m) :=
                  Nat.floor_le (mul_nonneg hcn_nn hNm_pos.le)
                linarith)
            dsimp only [L] at hk; omega
          have hbound := measureReal_exists_le_abs_sum_ge_le_of_martingale_diff
            (μ := P n) (ℱ := 𝒢) (d := fun k ω ↦ d n (a j + k) ω) (m := L)
            (A := A / c n) (B := B n / c n) (η := η / 6)
            (div_nonneg hA hcn_nn) (by positivity)
            (fun k _ ↦ by simpa [𝒢, Nat.add_assoc] using hd_adapt n (a j + k))
            (fun k hk ↦ hd_lp n _ (hajL_le k hk)) (fun k hk ↦ hd_zero n _ (hajL_le k hk))
            (fun k hk ↦ hd_sq n _ (hajL_le k hk)) (fun k hk ↦ hd_four n _ (hajL_le k hk))
          refine (measureReal_congr (.of_forall fun ω ↦ ?_)).trans_le hbound
          simp only [Set.mem_ofPred_eq]
          refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        have hL_le : (L : ℝ) ≤ 4 * c n * ((N : ℝ) / m) := by
          have hcNm_ge_one : 1 ≤ c n * ((N : ℝ) / m) := by
            have hN_pos_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
            have := mul_le_mul_of_nonneg_right hcn_m
              (div_nonneg hN_pos_real.le (Nat.cast_nonneg m))
            rwa [div_mul_div_cancel₀ hN_pos_real.ne',
              div_self (Nat.cast_pos.mpr hm_pos).ne'] at this
          dsimp only [L]; push_cast
          linarith [Nat.floor_le (mul_nonneg (hc_pos n).le hNm_pos.le)]
        have htot_real : (P n).real (W n ⁻¹' {γ | η ≤ γ.modulusOfContinuity ((N : ℝ) / m)}) ≤
            ε₀ := by
          calc (P n).real (W n ⁻¹' {γ | η ≤ γ.modulusOfContinuity ((N : ℝ) / m)})
              ≤ (P n).real (⋃ j : Fin m,
                  {ω | ∃ k ≤ L, η / 6 ≤ |∑ i ∈ Finset.Ico (a j) (a j + k), d n i ω|}) :=
                measureReal_mono hsub
            _ ≤ ∑ j : Fin m, (P n).real
                  {ω | ∃ k ≤ L, η / 6 ≤ |∑ i ∈ Finset.Ico (a j) (a j + k), d n i ω|} :=
                measureReal_iUnion_fintype_le _
            _ ≤ ∑ _ : Fin m,
                  (16 * (A / c n) ^ 2 * (L : ℝ) ^ 2 + 12 * (B n / c n) * (L : ℝ)) /
                    (η / 6) ^ 4 :=
                Finset.sum_le_sum fun j _ ↦ hblock_real j
            _ = ((m : ℝ) * (16 * (A / c n) ^ 2 * (L : ℝ) ^ 2) +
                  (m : ℝ) * (12 * (B n / c n) * (L : ℝ))) * (6 / η) ^ 4 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  div_eq_mul_inv]; ring
            _ ≤ ε₀ / 2 + ε₀ / 2 := by
                have hcn_pos := hc_pos n; have hm_pos_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
                have hterm1 : (m : ℝ) * (16 * (A / c n) ^ 2 * (L : ℝ) ^ 2) ≤ C_num / (m : ℝ) := by
                  have hL2 : (L : ℝ) ^ 2 ≤ 16 * (c n) ^ 2 * ((N : ℝ) / m) ^ 2 :=
                    (pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2).trans_eq (by ring)
                  calc (m : ℝ) * (16 * (A / c n) ^ 2 * (L : ℝ) ^ 2)
                      ≤ (m : ℝ) * (16 * (A / c n) ^ 2 * (16 * (c n) ^ 2 * ((N : ℝ) / m) ^ 2)) := by
                        gcongr
                    _ = 256 * A ^ 2 * (N : ℝ) ^ 2 / (m : ℝ) := by
                        field_simp [hcn_pos.ne', hm_pos_real.ne']; ring
                    _ ≤ C_num / (m : ℝ) := by dsimp [C_num]; gcongr; linarith
                have h1_lt : (C_num / (m : ℝ)) * (6 / η) ^ 4 < ε₀ / 2 := by
                  have hm_gt : C_num * (6 / η) ^ 4 / (ε₀ / 2) < (m : ℝ) :=
                    hm₀.trans_le (by exact_mod_cast le_max_left m₀ 1)
                  rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos_real]
                  linarith [(div_lt_iff₀ (half_pos hε_real)).mp hm_gt]
                have hterm2 : (m : ℝ) * (12 * (B n / c n) * (L : ℝ)) ≤ 48 * B n * (N : ℝ) := by
                  have hBn := hB_nn n
                  calc (m : ℝ) * (12 * (B n / c n) * (L : ℝ))
                      ≤ (m : ℝ) * (12 * (B n / c n) * (4 * c n * ((N : ℝ) / m))) := by gcongr
                    _ = 48 * B n * (N : ℝ) := by field_simp [hcn_pos.ne', hm_pos_real.ne']; ring
                rw [add_mul]
                exact add_le_add
                  ((mul_le_mul_of_nonneg_right hterm1 (by positivity)).trans h1_lt.le)
                  ((mul_le_mul_of_nonneg_right hterm2 (by positivity)).trans hBn_small.le)
            _ = ε₀ := add_halves ε₀
        calc P n (W n ⁻¹' {γ | η ≤ γ.modulusOfContinuity ((N : ℝ) / m)})
            = ENNReal.ofReal ((P n).real
                (W n ⁻¹' {γ | η ≤ γ.modulusOfContinuity ((N : ℝ) / m)})) :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal ε₀ := ENNReal.ofReal_le_ofReal htot_real
          _ = min ε 1 := ENNReal.ofReal_toReal ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
          _ ≤ ε := min_le_left ε 1
      obtain ⟨δ_fin, hδ_fin_pos, hδ_fin⟩ :=
        exists_delta_modulusOfContinuity_le_fin (fun n ↦ (P n).map (W n)) hη hε n₀
      refine ⟨min ((N : ℝ) / m) δ_fin, lt_min hNm_pos hδ_fin_pos, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hsub_fin : {γ : C(Set.Icc (0 : ℝ) (N : ℝ), ℝ) |
          η ≤ γ.modulusOfContinuity (min ((N : ℝ) / m) δ_fin)} ⊆
          {γ | η ≤ γ.modulusOfContinuity δ_fin} :=
        fun γ hγ ↦ le_trans hγ (γ.modulusOfContinuity_mono (min_le_right _ _))
      have hsub_tail : {γ : C(Set.Icc (0 : ℝ) (N : ℝ), ℝ) |
          η ≤ γ.modulusOfContinuity (min ((N : ℝ) / m) δ_fin)} ⊆
          {γ | η ≤ γ.modulusOfContinuity ((N : ℝ) / m)} :=
        fun γ hγ ↦ le_trans hγ (γ.modulusOfContinuity_mono (min_le_left _ _))
      by_cases hn : n < n₀
      · exact (measure_mono hsub_fin).trans (hδ_fin n hn)
      · exact (measure_mono hsub_tail).trans (htail_bound n (Nat.le_of_not_lt hn))

/-- **Product tightness on `C([0, N], ℝ × ℝ)`**: pairing two tight families on
`C(Set.Icc (0 : ℝ) N, ℝ)` yields a tight family on `C(Set.Icc (0 : ℝ) N, ℝ × ℝ)`. -/
theorem isTightMeasureSet_polygonalPath_prod_Icc
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {N : ℕ} {X₁ X₂ : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) (N : ℝ), ℝ)}
    (hX₁_ae : ∀ n, AEMeasurable (X₁ n) (P n)) (hX₂_ae : ∀ n, AEMeasurable (X₂ n) (P n))
    (hT₁ : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X₁ n)))
    (hT₂ : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X₂ n))) :
    IsTightMeasureSet (Set.range fun n ↦
      (P n).map (fun ω ↦ (X₁ n ω).prodMk (X₂ n ω))) := by
  let pairMap : C(Set.Icc (0 : ℝ) (N : ℝ), ℝ) × C(Set.Icc (0 : ℝ) (N : ℝ), ℝ) →
      C(Set.Icc (0 : ℝ) (N : ℝ), ℝ × ℝ) := fun p ↦ p.1.prodMk p.2
  have hpair_cont : Continuous pairMap :=
    ContinuousMap.continuous_of_continuous_uncurry pairMap <|
      (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
        (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT₁ hT₂ ⊢
  intro ε hε; have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨K₁, hK₁, hK₁S⟩ := hT₁ (ε / 2) hε2; obtain ⟨K₂, hK₂, hK₂S⟩ := hT₂ (ε / 2) hε2
  refine ⟨pairMap '' (K₁ ×ˢ K₂), (hK₁.prod hK₂).image hpair_cont, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hprod_ae : AEMeasurable (fun ω ↦ (X₁ n ω).prodMk (X₂ n ω)) (P n) :=
    hpair_cont.measurable.comp_aemeasurable ((hX₁_ae n).prodMk (hX₂_ae n))
  rw [Measure.map_apply_of_aemeasurable hprod_ae
    ((hK₁.prod hK₂).image hpair_cont).isClosed.measurableSet.compl]
  have hsub : (fun ω ↦ (X₁ n ω).prodMk (X₂ n ω)) ⁻¹' (pairMap '' (K₁ ×ˢ K₂))ᶜ ⊆
      X₁ n ⁻¹' K₁ᶜ ∪ X₂ n ⁻¹' K₂ᶜ := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hω ⟨(X₁ n ω, X₂ n ω), ⟨hnot.1, hnot.2⟩, rfl⟩
  calc P n ((fun ω ↦ (X₁ n ω).prodMk (X₂ n ω)) ⁻¹' (pairMap '' (K₁ ×ˢ K₂))ᶜ)
      ≤ P n (X₁ n ⁻¹' K₁ᶜ ∪ X₂ n ⁻¹' K₂ᶜ) := measure_mono hsub
    _ ≤ P n (X₁ n ⁻¹' K₁ᶜ) + P n (X₂ n ⁻¹' K₂ᶜ) := measure_union_le _ _
    _ = ((P n).map (X₁ n)) K₁ᶜ + ((P n).map (X₂ n)) K₂ᶜ := by
        rw [Measure.map_apply_of_aemeasurable (hX₁_ae n) hK₁.isClosed.measurableSet.compl,
          Measure.map_apply_of_aemeasurable (hX₂_ae n) hK₂.isClosed.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hK₁S _ ⟨n, rfl⟩) (hK₂S _ ⟨n, rfl⟩)
    _ = ε := ENNReal.add_halves ε

end BurkholderAndPolygonalTightness

/-! ### Pathwise Langevin Perturbation and Duhamel Comparison -/

section PathwiseLangevinComparison

/-- Continuous piecewise-linear trajectory `u ↦ x 0 + polygonalPath c (fun k ↦ x (k + 1) - x k) u`
interpolating a discrete trajectory `x : ℕ → E` at clock rate `c`. -/
noncomputable def polygonalTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : ℕ → E) : C(ℝ≥0, E) :=
  ContinuousMap.const ℝ≥0 (x 0) + polygonalPath c (fun k ↦ x (k + 1) - x k)

/-- Definitional expansion of `ProbabilityTheory.polygonalTrajectory`. -/
theorem polygonalTrajectory_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : ℕ → E) :
    polygonalTrajectory c x =
      ContinuousMap.const ℝ≥0 (x 0) + polygonalPath c (fun k ↦ x (k + 1) - x k) := rfl

@[simp, grind =]
theorem polygonalTrajectory_apply_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (x : ℕ → E) (u : ℝ≥0) :
    polygonalTrajectory c x u =
      x ⌊c * (u : ℝ)⌋₊ +
        (c * (u : ℝ) - (⌊c * (u : ℝ)⌋₊ : ℝ)) • (x (⌊c * (u : ℝ)⌋₊ + 1) - x ⌊c * (u : ℝ)⌋₊) := by
  have htel : ∀ k : ℕ, x 0 + ∑ j ∈ Finset.range k, (x (j + 1) - x j) = x k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih, add_sub_cancel]
  simp only [polygonalTrajectory, ContinuousMap.add_apply, ContinuousMap.const_apply,
    polygonalPath_apply_of_nonneg hc, ← add_assoc, htel]

@[simp, grind =]
theorem polygonalTrajectory_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : ℕ → E) : polygonalTrajectory c x 0 = x 0 := by
  simp [polygonalTrajectory]

/-- Uniform discrepancy between `SkorokhodSpace.stepPath c x u` and `polygonalTrajectory c x u`
for `0 ≤ c`: bounded by the single-step increment norm `‖x (⌊c * u⌋₊ + 1) - x ⌊c * u⌋₊‖`. -/
theorem dist_stepPath_polygonalTrajectory_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (x : ℕ → E) (u : ℝ≥0) :
    dist (SkorokhodSpace.stepPath c x u) (polygonalTrajectory c x u) ≤
      ‖x (⌊c * (u : ℝ)⌋₊ + 1) - x ⌊c * (u : ℝ)⌋₊‖ := by
  rw [SkorokhodSpace.stepPath_apply_of_nonneg hc, polygonalTrajectory_apply_of_nonneg hc,
    dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Nat.lt_floor_add_one (c * (u : ℝ))])

private lemma intervalIntegrable_floor_mul {c : ℝ} (hc : 0 ≤ c) (x : ℕ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ x ⌊c * s⌋₊) volume a b := by
  let fS : SkorokhodSpace ℝ := ⟨fun t : ℝ≥0 ↦ x ⌊c * (t : ℝ)⌋₊, isCadlag_floor_mul x hc⟩
  refine (fS.intervalIntegrable a b).congr fun s hs ↦ ?_
  rw [Set.uIoc_of_le hab] at hs
  change fS s.toNNReal = x ⌊c * s⌋₊
  simp [fS, Real.coe_toNNReal s (ha.trans hs.1.le)]

private lemma integral_polygonalTrajectory_sub_sum_le {c : ℝ} (hc : 0 < c) (x : ℕ → ℝ)
    (u : ℝ≥0) :
    |(∫ s in (0 : ℝ)..(u : ℝ), polygonalTrajectory c x s.toNNReal) -
        (1 / c) * ∑ j ∈ Finset.range ⌊c * (u : ℝ)⌋₊, x j| ≤
      (u : ℝ) *
          (Finset.Iic ⌊c * (u : ℝ)⌋₊).sup' Finset.nonempty_Iic
            (fun j ↦ |x (j + 1) - x j|) +
        (1 / c) * |x ⌊c * (u : ℝ)⌋₊| := by
  set k : ℕ := ⌊c * (u : ℝ)⌋₊
  set M : ℝ := (Finset.Iic k).sup' Finset.nonempty_Iic (fun j ↦ |x (j + 1) - x j|)
  have hstep_int : IntervalIntegrable (fun s : ℝ ↦ x ⌊c * s⌋₊) volume 0 (u : ℝ) :=
    intervalIntegrable_floor_mul hc.le x le_rfl u.coe_nonneg
  have hpoly_int : IntervalIntegrable (fun s : ℝ ↦ polygonalTrajectory c x s.toNNReal)
      volume 0 (u : ℝ) :=
    ((polygonalTrajectory c x).continuous.comp
      continuous_real_toNNReal).intervalIntegrable 0 (u : ℝ)
  have hstep_sum : ∀ m : ℕ,
      ∫ s in (0 : ℝ)..((m : ℝ) / c), x ⌊c * s⌋₊ = (1 / c) * ∑ j ∈ Finset.range m, x j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hle : (m : ℝ) / c ≤ ((m : ℝ) + 1) / c :=
        div_le_div_of_nonneg_right (by linarith) hc.le
      have h1 := intervalIntegrable_floor_mul hc.le x le_rfl (div_nonneg (Nat.cast_nonneg m) hc.le)
      have h2 := intervalIntegrable_floor_mul hc.le x (div_nonneg (Nat.cast_nonneg m) hc.le) hle
      rw [Nat.cast_add_one, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih,
        Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∫ s in ((m : ℝ) / c)..(((m : ℝ) + 1) / c), x ⌊c * s⌋₊ =
          ∫ _ in ((m : ℝ) / c)..(((m : ℝ) + 1) / c), x m := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [ae_iff]
        have hsub : {s : ℝ | ¬ (s ∈ Set.uIoc ((m : ℝ) / c) (((m : ℝ) + 1) / c) →
            x ⌊c * s⌋₊ = x m)} ⊆ {(((m : ℝ) + 1) / c)} := fun s hs ↦ by
          rw [Set.mem_ofPred_eq, not_imp, Set.uIoc_of_le hle] at hs
          rcases eq_or_lt_of_le hs.1.2 with rfl | hlt
          · exact rfl
          · exfalso; apply hs.2; congr 1
            have hs_nn : 0 ≤ c * s :=
              mul_nonneg hc.le ((div_nonneg (Nat.cast_nonneg m) hc.le).trans hs.1.1.le)
            refine (Nat.floor_eq_iff hs_nn).mpr ⟨?_, ?_⟩
            · have := mul_le_mul_of_nonneg_left hs.1.1.le hc.le
              rwa [mul_div_cancel₀ _ hc.ne'] at this
            · have := mul_lt_mul_of_pos_left hlt hc
              rwa [mul_div_cancel₀ _ hc.ne'] at this
        exact measure_mono_null hsub (measure_singleton _)
      rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hc.ne']; ring
  have hstep_rem : |(∫ s in (0 : ℝ)..(u : ℝ), x ⌊c * s⌋₊) -
      (1 / c) * ∑ j ∈ Finset.range k, x j| ≤ (1 / c) * |x k| := by
    have hk_le : (k : ℝ) / c ≤ (u : ℝ) :=
      (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
    have hu_lt : (u : ℝ) < ((k : ℝ) + 1) / c :=
      (lt_div_iff₀ hc).mpr (by rw [mul_comm]; exact Nat.lt_floor_add_one (c * (u : ℝ)))
    have h1 := intervalIntegrable_floor_mul hc.le x le_rfl (div_nonneg (Nat.cast_nonneg k) hc.le)
    have h2 := intervalIntegrable_floor_mul hc.le x (div_nonneg (Nat.cast_nonneg k) hc.le) hk_le
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hstep_sum k, add_sub_cancel_left]
    have hconst : ∫ s in ((k : ℝ) / c)..(u : ℝ), x ⌊c * s⌋₊ =
        ∫ _ in ((k : ℝ) / c)..(u : ℝ), x k := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_iff]
      have hsub : {s : ℝ | ¬ (s ∈ Set.uIoc ((k : ℝ) / c) (u : ℝ) →
          x ⌊c * s⌋₊ = x k)} ⊆ ∅ := fun s hs ↦ by
        rw [Set.mem_ofPred_eq, not_imp, Set.uIoc_of_le hk_le] at hs
        apply hs.2; congr 1
        have hs_nn : 0 ≤ c * s :=
          mul_nonneg hc.le ((div_nonneg (Nat.cast_nonneg k) hc.le).trans hs.1.1.le)
        refine (Nat.floor_eq_iff hs_nn).mpr ⟨?_, ?_⟩
        · have := mul_le_mul_of_nonneg_left hs.1.1.le hc.le
          rwa [mul_div_cancel₀ _ hc.ne'] at this
        · have := mul_lt_mul_of_pos_left (hs.1.2.trans_lt hu_lt) hc
          rwa [mul_div_cancel₀ _ hc.ne'] at this
      exact measure_mono_null hsub measure_empty
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hk_le)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hdiff : ((k : ℝ) + 1) / c - (k : ℝ) / c = 1 / c := by ring
    linarith [hu_lt]
  have hpoly_step : |(∫ s in (0 : ℝ)..(u : ℝ), polygonalTrajectory c x s.toNNReal) -
      ∫ s in (0 : ℝ)..(u : ℝ), x ⌊c * s⌋₊| ≤ (u : ℝ) * M := by
    rw [← intervalIntegral.integral_sub hpoly_int hstep_int]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (u : ℝ))
      (f := fun s : ℝ ↦ polygonalTrajectory c x s.toNNReal - x ⌊c * s⌋₊) (C := M) fun s hs ↦ by
        rw [Set.uIoc_of_le u.coe_nonneg] at hs
        have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
        have hd := dist_stepPath_polygonalTrajectory_le hc.le x s.toNNReal
        rw [SkorokhodSpace.stepPath_apply_of_nonneg hc.le, dist_comm, Real.dist_eq, hcoe] at hd
        rw [Real.norm_eq_abs]
        have hfl_le : ⌊c * s⌋₊ ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hc.le)
        exact hd.trans (Finset.le_sup' (f := fun j ↦ |x (j + 1) - x j|)
          (Finset.mem_Iic.mpr hfl_le))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg u.coe_nonneg] at hnorm
    linarith
  have hsplit : (∫ s in (0 : ℝ)..(u : ℝ), polygonalTrajectory c x s.toNNReal) -
      (1 / c) * ∑ j ∈ Finset.range k, x j =
      ((∫ s in (0 : ℝ)..(u : ℝ), polygonalTrajectory c x s.toNNReal) -
        ∫ s in (0 : ℝ)..(u : ℝ), x ⌊c * s⌋₊) +
      ((∫ s in (0 : ℝ)..(u : ℝ), x ⌊c * s⌋₊) - (1 / c) * ∑ j ∈ Finset.range k, x j) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hpoly_step hstep_rem)

/-- **Pathwise Duhamel comparison for discrete Doob-decomposed Langevin trajectories**:
if a discrete trajectory `x : ℕ → ℝ` has increments decomposed as
`x (j + 1) - x j = -(α / c) * x j + r j + d j` (`0 < c`), then on any compact horizon `[0, T]`
every `u ≤ T` satisfies a quantitative bound between `polygonalTrajectory c x u` and
`ouDuhamelMap α (x 0, polygonalPath c d) u` controlled by the drift remainder sum, maximum step
size, and maximum state bound up to step `⌊c * T⌋₊`. -/
theorem abs_polygonalTrajectory_sub_ouDuhamelMap_le {c : ℝ} (hc : 0 < c) (α : ℝ)
    (x d r : ℕ → ℝ) (hdecomp : ∀ j, x (j + 1) - x j = -(α / c) * x j + r j + d j)
    {T : ℝ≥0} {u : ℝ≥0} (hu : u ≤ T) :
    let K : ℕ := ⌊c * (T : ℝ)⌋₊
    let M_inc : ℝ := (Finset.Iic K).sup' Finset.nonempty_Iic (fun j ↦ |x (j + 1) - x j|)
    let M_x : ℝ := (Finset.Iic K).sup' Finset.nonempty_Iic (fun j ↦ |x j|)
    let M_r : ℝ := ∑ j ∈ Finset.range (K + 1), |r j|
    |polygonalTrajectory c x u - ouDuhamelMap α (x 0, polygonalPath c d) u| ≤
      (1 + |α| * (T : ℝ) * Real.exp (|α| * (T : ℝ))) *
        (M_r + (|α| / c) * M_x + |α| * ((T : ℝ) * M_inc + (1 / c) * M_x)) := by
  intro K M_inc M_x M_r
  let Z : C(ℝ≥0, ℝ) := polygonalTrajectory c x
  have hZ0 : Z 0 = x 0 := polygonalTrajectory_zero c x
  let W : C(ℝ≥0, ℝ) :=
    ⟨fun t ↦ Z t - Z 0 + α * ∫ s in (0 : ℝ)..(t : ℝ), Z s.toNNReal,
      (Z.continuous.sub continuous_const).add (continuous_const.mul <|
        (intervalIntegral.continuous_primitive (fun a b ↦
          (Z.continuous.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp
          NNReal.continuous_coe)⟩
  have hZ_eq : Z = ouDuhamelMap α (x 0, W) := by
    rw [← hZ0]; exact eq_ouDuhamelMap_of_langevin_perturbation α Z
  let δ : ℝ := M_r + (|α| / c) * M_x + |α| * ((T : ℝ) * M_inc + (1 / c) * M_x)
  have hMx_nn : 0 ≤ M_x :=
    (abs_nonneg (x 0)).trans
      (Finset.le_sup' (f := fun j ↦ |x j|) (Finset.mem_Iic.mpr (Nat.zero_le K)))
  have hMinc_nn : 0 ≤ M_inc :=
    (abs_nonneg (x 1 - x 0)).trans
      (Finset.le_sup' (f := fun j ↦ |x (j + 1) - x j|) (Finset.mem_Iic.mpr (Nat.zero_le K)))
  have hMr_nn : 0 ≤ M_r := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hδ_nn : 0 ≤ δ := by positivity
  have hw_bd : ∀ s ≤ T, |W s - polygonalPath c d s| ≤ δ := fun s hs ↦ by
    set ks : ℕ := ⌊c * (s : ℝ)⌋₊
    set θ : ℝ := c * (s : ℝ) - (ks : ℝ)
    have hθ₀ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hθ₁ : θ ≤ 1 := by linarith [Nat.lt_floor_add_one (c * (s : ℝ))]
    have hks_le : ks ≤ K := Nat.floor_mono (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr hs) hc.le)
    have hpoly_sub : Z s - Z 0 - polygonalPath c d s =
        -(α / c) * (∑ j ∈ Finset.range ks, x j + θ * x ks) +
          (∑ j ∈ Finset.range ks, r j + θ * r ks) := by
      have hinc_eq : (fun j ↦ x (j + 1) - x j) =
          (fun j ↦ -(α / c) * x j + r j) + d := funext hdecomp
      have hZ_sub : Z s - Z 0 = polygonalPath c (fun j ↦ x (j + 1) - x j) s := by
        simp [Z, polygonalTrajectory]
      rw [hZ_sub, hinc_eq, polygonalPath_add]
      simp only [ContinuousMap.add_apply, add_sub_cancel_right,
        polygonalPath_apply_of_nonneg hc.le, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [ks, θ]; ring
    have hW_diff : W s - polygonalPath c d s =
        (∑ j ∈ Finset.range ks, r j + θ * r ks) - (α / c) * θ * x ks +
          α * ((∫ t in (0 : ℝ)..(s : ℝ), Z t.toNNReal) -
            (1 / c) * ∑ j ∈ Finset.range ks, x j) := by
      change (Z s - Z 0 + α * ∫ t in (0 : ℝ)..(s : ℝ), Z t.toNNReal) - polygonalPath c d s = _
      linear_combination hpoly_sub
    have hr_bd : |∑ j ∈ Finset.range ks, r j + θ * r ks| ≤ M_r := by
      calc |∑ j ∈ Finset.range ks, r j + θ * r ks|
          ≤ |∑ j ∈ Finset.range ks, r j| + |θ * r ks| := abs_add_le _ _
        _ ≤ (∑ j ∈ Finset.range ks, |r j|) + 1 * |r ks| :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (by
              rw [abs_mul, abs_of_nonneg hθ₀]; exact mul_le_mul_of_nonneg_right hθ₁ (abs_nonneg _))
        _ = ∑ j ∈ Finset.range (ks + 1), |r j| := by rw [Finset.sum_range_succ, one_mul]
        _ ≤ M_r := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ hks_le)) fun _ _ _ ↦ abs_nonneg _
    have hx_ks : |x ks| ≤ M_x :=
      Finset.le_sup' (f := fun j ↦ |x j|) (Finset.mem_Iic.mpr hks_le)
    have hdr_theta : |(α / c) * θ * x ks| ≤ (|α| / c) * M_x := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hc, abs_of_nonneg hθ₀]
      calc (|α| / c) * θ * |x ks| ≤ (|α| / c) * 1 * M_x :=
            mul_le_mul (mul_le_mul_of_nonneg_left hθ₁ (by positivity)) hx_ks
              (abs_nonneg _) (by positivity)
        _ = (|α| / c) * M_x := by ring
    have hint_rem := integral_polygonalTrajectory_sub_sum_le hc x s
    have hsup_inc : (Finset.Iic ks).sup' Finset.nonempty_Iic
        (fun j ↦ |x (j + 1) - x j|) ≤ M_inc :=
      Finset.sup'_le _ _ fun j hj ↦ Finset.le_sup' (f := fun i ↦ |x (i + 1) - x i|)
        (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hj).trans hks_le))
    have hint_bd : |α * ((∫ t in (0 : ℝ)..(s : ℝ), Z t.toNNReal) -
        (1 / c) * ∑ j ∈ Finset.range ks, x j)| ≤
        |α| * ((T : ℝ) * M_inc + (1 / c) * M_x) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (hint_rem.trans ?_) (abs_nonneg α)
      exact add_le_add
        (mul_le_mul (NNReal.coe_le_coe.mpr hs) hsup_inc
          ((abs_nonneg _).trans (Finset.le_sup' (f := fun j ↦ |x (j + 1) - x j|)
            (Finset.mem_Iic.mpr (Nat.zero_le ks)))) T.coe_nonneg)
        (mul_le_mul_of_nonneg_left hx_ks (by positivity))
    rw [hW_diff]
    have htri1 := abs_add_le
      ((∑ j ∈ Finset.range ks, r j + θ * r ks) - (α / c) * θ * x ks)
      (α * ((∫ t in (0 : ℝ)..(s : ℝ), Z t.toNNReal) - (1 / c) * ∑ j ∈ Finset.range ks, x j))
    have htri2 := abs_sub (∑ j ∈ Finset.range ks, r j + θ * r ks) ((α / c) * θ * x ks)
    dsimp only [δ]; linarith
  have hduh := abs_ouDuhamelMap_sub_le_of_le α (y₁ := x 0) (y₂ := x 0) hδ_nn hw_bd hu
  rw [← hZ_eq] at hduh
  rw [sub_self, abs_zero, mul_zero, zero_add] at hduh
  exact hduh

/-- **Discrete integrating-factor Grönwall bound** for Doob-decomposed Langevin trajectories
`x (j + 1) - x j = -(α / c) * x j + r j + d j` (`0 < c`): at any step `k : ℕ`, `|x k|` is bounded
by `exp(|α| * k / c)` times `|x 0| + ∑_{i < k} |r i| + 2 max_{m ≤ k} |∑_{j < m} d j|`. -/
theorem abs_state_le_discrete_gronwall {c α : ℝ} (hc : 0 < c) {x d r : ℕ → ℝ}
    (hdecomp : ∀ j, x (j + 1) - x j = -(α / c) * x j + r j + d j) (k : ℕ) :
    |x k| ≤ Real.exp (|α| * ((k : ℝ) / c)) *
      (|x 0| + ∑ i ∈ Finset.range k, |r i| +
        2 * (Finset.Iic k).sup' Finset.nonempty_Iic (fun m ↦ |∑ j ∈ Finset.range m, d j|)) := by
  let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, d j
  let M_S : ℕ → ℝ := fun m ↦ (Finset.Iic m).sup' Finset.nonempty_Iic (fun i ↦ |S i|)
  let y : ℕ → ℝ := fun m ↦ x m - S m
  have hy_rec (j : ℕ) : y (j + 1) = (1 - α / c) * y j - (α / c) * S j + r j := by
    dsimp only [y, S]; rw [Finset.sum_range_succ]; linarith [hdecomp j]
  have h1_add : ∀ m : ℕ, (1 + |α| / c) ^ m ≤ Real.exp (|α| * ((m : ℝ) / c)) := fun m ↦ by
    calc (1 + |α| / c) ^ m ≤ (Real.exp (|α| / c)) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (|α| / c)]) m
      _ = Real.exp ((m : ℝ) * (|α| / c)) := (Real.exp_nat_mul (|α| / c) m).symm
      _ = Real.exp (|α| * ((m : ℝ) / c)) := by congr 1; ring
  have hy_bd : ∀ m : ℕ, |y m| ≤ (1 + |α| / c) ^ m * |x 0| +
      ∑ i ∈ Finset.range m, (1 + |α| / c) ^ (m - 1 - i) * ((|α| / c) * M_S m + |r i|) := by
    intro m; induction m with
    | zero => simp [y, S]
    | succ m ih =>
      have hcoef : |1 - α / c| ≤ 1 + |α| / c :=
        (abs_sub 1 (α / c)).trans_eq (by rw [abs_one, abs_div, abs_of_pos hc])
      have hSj_le : |S m| ≤ M_S (m + 1) :=
        Finset.le_sup' (f := fun i ↦ |S i|) (Finset.mem_Iic.mpr (Nat.le_succ m))
      have hMS_mono : M_S m ≤ M_S (m + 1) :=
        Finset.sup'_le _ _ fun i hi ↦ Finset.le_sup' (f := fun l ↦ |S l|)
          (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans (Nat.le_succ m)))
      have step_abs : |y (m + 1)| ≤ (1 + |α| / c) * |y m| + ((|α| / c) * M_S (m + 1) + |r m|) := by
        rw [hy_rec m]
        have ht1 := abs_add_le ((1 - α / c) * y m - (α / c) * S m) (r m)
        have ht2 := abs_sub ((1 - α / c) * y m) ((α / c) * S m)
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hc] at ht2
        linarith [mul_le_mul_of_nonneg_right hcoef (abs_nonneg (y m)),
          mul_le_mul_of_nonneg_left hSj_le (show 0 ≤ |α| / c by positivity)]
      calc |y (m + 1)|
          ≤ (1 + |α| / c) * ((1 + |α| / c) ^ m * |x 0| +
              ∑ i ∈ Finset.range m, (1 + |α| / c) ^ (m - 1 - i) * ((|α| / c) * M_S m + |r i|)) +
              ((|α| / c) * M_S (m + 1) + |r m|) :=
            step_abs.trans (add_le_add_left (mul_le_mul_of_nonneg_left ih (by positivity)) _)
        _ ≤ (1 + |α| / c) ^ (m + 1) * |x 0| +
              (∑ i ∈ Finset.range m, (1 + |α| / c) ^ (m - i) *
                ((|α| / c) * M_S (m + 1) + |r i|) +
              (1 + |α| / c) ^ 0 * ((|α| / c) * M_S (m + 1) + |r m|)) := by
            rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum, pow_zero, one_mul, add_assoc]
            refine add_le_add_right (add_le_add_left (Finset.sum_le_sum fun i hi ↦ ?_) _) _
            have hi_lt : i < m := Finset.mem_range.mp hi
            rw [← mul_assoc, show (1 + |α| / c) * (1 + |α| / c) ^ (m - 1 - i) =
              (1 + |α| / c) ^ (m - i) by rw [← pow_succ']; congr 1; omega]
            exact mul_le_mul_of_nonneg_left
              (add_le_add_left (mul_le_mul_of_nonneg_left hMS_mono (by positivity)) _)
              (by positivity)
        _ = (1 + |α| / c) ^ (m + 1) * |x 0| +
              ∑ i ∈ Finset.range (m + 1), (1 + |α| / c) ^ (m + 1 - 1 - i) *
                ((|α| / c) * M_S (m + 1) + |r i|) := by
            simp only [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self]
  have hsum_geom : ∑ i ∈ Finset.range k, (1 + |α| / c) ^ (k - 1 - i) * (|α| / c) =
      (1 + |α| / c) ^ k - 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Nat.add_sub_cancel]
      have hsplit : ∑ i ∈ Finset.range (k + 1), (1 + |α| / c) ^ (k - i) * (|α| / c) =
          (1 + |α| / c) * (∑ i ∈ Finset.range k, (1 + |α| / c) ^ (k - 1 - i) * (|α| / c)) +
            |α| / c := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < k := Finset.mem_range.mp hi
        rw [← mul_assoc, ← pow_succ']; congr 2; omega
      rw [hsplit, ih, pow_succ']; ring
  have hMS_nn : 0 ≤ M_S k :=
    (abs_nonneg (S 0)).trans (Finset.le_sup' (f := fun i ↦ |S i|)
      (Finset.mem_Iic.mpr (Nat.zero_le k)))
  have hy_k : |y k| ≤ Real.exp (|α| * ((k : ℝ) / c)) * |x 0| +
      Real.exp (|α| * ((k : ℝ) / c)) * ∑ i ∈ Finset.range k, |r i| +
      (Real.exp (|α| * ((k : ℝ) / c)) - 1) * M_S k := by
    have hsum_split : ∑ i ∈ Finset.range k, (1 + |α| / c) ^ (k - 1 - i) *
        ((|α| / c) * M_S k + |r i|) ≤
        ((1 + |α| / c) ^ k - 1) * M_S k +
          Real.exp (|α| * ((k : ℝ) / c)) * ∑ i ∈ Finset.range k, |r i| := by
      have h1 : ∑ i ∈ Finset.range k, (1 + |α| / c) ^ (k - 1 - i) *
          ((|α| / c) * M_S k + |r i|) =
          (∑ i ∈ Finset.range k, (1 + |α| / c) ^ (k - 1 - i) * (|α| / c)) * M_S k +
            ∑ i ∈ Finset.range k, (1 + |α| / c) ^ (k - 1 - i) * |r i| := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hsum_geom]
      refine add_le_add_right ?_ _; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (pow_le_pow_right₀ (by linarith [div_nonneg (abs_nonneg α) hc.le]) (by omega)).trans
        (h1_add k)
    calc |y k|
        ≤ (1 + |α| / c) ^ k * |x 0| + (((1 + |α| / c) ^ k - 1) * M_S k +
            Real.exp (|α| * ((k : ℝ) / c)) * ∑ i ∈ Finset.range k, |r i|) :=
          (hy_bd k).trans (add_le_add_right hsum_split _)
      _ ≤ Real.exp (|α| * ((k : ℝ) / c)) * |x 0| +
            (((Real.exp (|α| * ((k : ℝ) / c)) - 1) * M_S k) +
              Real.exp (|α| * ((k : ℝ) / c)) * ∑ i ∈ Finset.range k, |r i|) :=
          add_le_add (mul_le_mul_of_nonneg_right (h1_add k) (abs_nonneg _))
            (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith [h1_add k]) hMS_nn) _)
      _ = Real.exp (|α| * ((k : ℝ) / c)) * |x 0| +
            Real.exp (|α| * ((k : ℝ) / c)) * ∑ i ∈ Finset.range k, |r i| +
            (Real.exp (|α| * ((k : ℝ) / c)) - 1) * M_S k := by ring
  have hSk_le : |S k| ≤ M_S k :=
    Finset.le_sup' (f := fun i ↦ |S i|) (Finset.mem_Iic.mpr le_rfl)
  have hexp_ge_one : 1 ≤ Real.exp (|α| * ((k : ℝ) / c)) := Real.one_le_exp (by positivity)
  rw [show x k = y k + S k by dsimp [y]; ring]
  calc |y k + S k| ≤ |y k| + |S k| := abs_add_le _ _
    _ ≤ (Real.exp (|α| * ((k : ℝ) / c)) * |x 0| +
          Real.exp (|α| * ((k : ℝ) / c)) * ∑ i ∈ Finset.range k, |r i| +
          (Real.exp (|α| * ((k : ℝ) / c)) - 1) * M_S k) + M_S k := add_le_add hy_k hSk_le
    _ ≤ Real.exp (|α| * ((k : ℝ) / c)) *
          (|x 0| + ∑ i ∈ Finset.range k, |r i| + 2 * M_S k) := by nlinarith

end PathwiseLangevinComparison

end ProbabilityTheory
