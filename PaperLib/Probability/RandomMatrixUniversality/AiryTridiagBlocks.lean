module

public import PaperLib.Probability.RandomMatrixUniversality.AiryTridiagCoupling
public import PaperLib.Probability.FunctionalLimit.MaximalInequality

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Block Decomposition and High-Probability Good Event for Coupled GOE Tridiagonal Matrices

Establishes the unit-block partition below the cutoff `M_N = coupledCutoffIdx N`, proves vanishing
in probability for the entrywise maxima (`coupledDiag`, `coupledSubdiagErr`, `coupledGaussZ`) and
for all block partial sums `coupledBlockSum` simultaneously (`tendsto_prob_not_isAiryGoodEvent`),
and provides the deterministic discrete block summation-by-parts estimate
(`abs_block_weighted_sum_le`).

## Main definitions

* `ProbabilityTheory.coupledBlockStart`: grid index `⌊n / airyMesh N⌋₊` of unit block `n`.
* `ProbabilityTheory.coupledCutoffBlocks`: number `⌊N^{2/3} / 3⌋₊` of full unit blocks.
* `ProbabilityTheory.coupledCutoffIdx`: block-aligned cutoff index
  `M_N = coupledBlockStart N (coupledCutoffBlocks N)`.
* `ProbabilityTheory.coupledBlockSum`: scaled partial sum `N^{-1/6} ∑_{j < r} Y_{k_n + j}` inside
  block `n`.
* `ProbabilityTheory.IsAiryGoodEvent`: high-probability good event of parameter `c > 0`.

## Main results

* `ProbabilityTheory.measureReal_abs_ge_le_integral_pow_two_mul`: even-moment Markov inequality.
* `ProbabilityTheory.tendsto_prob_max_diag_ge`,
  `ProbabilityTheory.tendsto_prob_max_subdiagErr_ge`,
  `ProbabilityTheory.tendsto_prob_max_gaussZ_ge`: vanishing entrywise maxima.
* `ProbabilityTheory.tendsto_prob_coupledBlockSum_ge`: uniform block-oscillation residual bound.
* `ProbabilityTheory.tendsto_prob_not_isAiryGoodEvent`: `P(¬ IsAiryGoodEvent N c) → 0`.
* `ProbabilityTheory.abs_block_weighted_sum_le`: discrete block summation-by-parts bound.

## References

* J. A. Ramírez, B. Rider, and B. Virág, *Beta ensembles, stochastic Airy spectrum, and a
  diffusion*, J. Amer. Math. Soc. 24 (2011), 919--944.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### Even-moment Markov inequality and entrywise maxima -/

/-- Even-moment Markov inequality in `Measure.real` form: for measurable `X` with integrable
`(X ·)^(2m)` and `η > 0`, `P.real {|X| ≥ η} ≤ E[X^(2m)] / η^(2m)`. -/
theorem measureReal_abs_ge_le_integral_pow_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hmeas : Measurable X) (m : ℕ)
    (hint : Integrable (fun ω ↦ (X ω) ^ (2 * m)) P) {η : ℝ} (hη : 0 < η) :
    P.real {ω | η ≤ |X ω|} ≤ (∫ ω, (X ω) ^ (2 * m) ∂P) / η ^ (2 * m) := by
  let S : Set Ω := {ω | η ≤ |X ω|}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hmeas)
  have hind_int : Integrable (S.indicator (fun _ : Ω ↦ η ^ (2 * m))) P :=
    (integrable_const (η ^ (2 * m))).indicator hS
  have hle_pt : ∀ ω, S.indicator (fun _ : Ω ↦ η ^ (2 * m)) ω ≤ (X ω) ^ (2 * m) := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have hpow : η ^ (2 * m) ≤ |X ω| ^ (2 * m) := pow_le_pow_left₀ hη.le hω (2 * m)
      have hev : |X ω| ^ (2 * m) = (X ω) ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      linarith
    · rw [Set.indicator_of_notMem hω]
      exact Even.pow_nonneg (even_two_mul m) (X ω)
  have hmono := integral_mono hind_int hint hle_pt
  rw [integral_indicator_const _ hS, smul_eq_mul] at hmono
  exact (le_div_iff₀ (pow_pos hη (2 * m))).mpr hmono

/-- The maximum rescaled diagonal entry `N^{-1/2} max_i |coupledDiag N · i|` vanishes in
probability. -/
theorem tendsto_prob_max_diag_ge {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N ↦ airyCouplingMeasure.real
      {p | ∃ i : Fin N, c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledDiag N p i|}) atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      airyCouplingMeasure.real
        {p | ∃ i : Fin N, c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledDiag N p i|} ≤
        12 / (c ^ 4 * (N : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hη : 0 < c * (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    have hset : {p | ∃ i : Fin N, c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledDiag N p i|} =
        ⋃ i ∈ (Finset.univ : Finset (Fin N)),
          {p | c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledDiag N p i|} := by
      ext p; simp
    rw [hset]
    have hunion := measureReal_biUnion_finset_le (μ := airyCouplingMeasure)
      (Finset.univ : Finset (Fin N))
      (fun i ↦ {p | c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledDiag N p i|})
    have hterm (i : Fin N) :
        airyCouplingMeasure.real {p | c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledDiag N p i|} ≤
          12 / (c ^ 4 * (N : ℝ) ^ 2) := by
      have hm := measureReal_abs_ge_le_integral_pow_two_mul
        ((measurable_pi_apply i).comp (measurable_coupledDiag N)) 2
        (integrable_pow_four_coupledDiag hN i) hη
      dsimp only [Function.comp_apply] at hm
      rw [show 2 * 2 = 4 from rfl, integral_pow_four_coupledDiag hN i] at hm
      have hpow : (c * (N : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 = c ^ 4 * (N : ℝ) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) 4, ← Real.rpow_mul hNpos.le]
        norm_num
      rwa [hpow] at hm
    calc airyCouplingMeasure.real
          (⋃ i ∈ (Finset.univ : Finset (Fin N)),
            {p | c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledDiag N p i|})
        ≤ ∑ i : Fin N, airyCouplingMeasure.real
            {p | c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledDiag N p i|} := hunion
      _ ≤ ∑ _i : Fin N, (12 / (c ^ 4 * (N : ℝ) ^ 2)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (N : ℝ) * (12 / (c ^ 4 * (N : ℝ) ^ 2)) := by simp
      _ = 12 / (c ^ 4 * (N : ℝ)) := by field_simp [hNpos.ne', hc.ne']
  have hzero : Tendsto (fun N : ℕ ↦ 12 / (c ^ 4 * (N : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have heq : (fun N : ℕ ↦ 12 / (c ^ 4 * (N : ℝ))) = fun N : ℕ ↦ (12 / c ^ 4) * ((N : ℝ))⁻¹ := by
      funext N; ring
    rw [heq]
    simpa using hinv.const_mul (12 / c ^ 4)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hzero

/-- The maximum rescaled subdiagonal error `N^{-1/2} max_i |coupledSubdiagErr N · i|` vanishes in
probability. -/
theorem tendsto_prob_max_subdiagErr_ge {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N ↦ airyCouplingMeasure.real
      {p | ∃ i : Fin (N - 1), c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledSubdiagErr N p i|})
      atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      airyCouplingMeasure.real
        {p | ∃ i : Fin (N - 1), c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledSubdiagErr N p i|} ≤
        60 / (c ^ 4 * (N : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hη : 0 < c * (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    have hset : {p | ∃ i : Fin (N - 1),
          c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledSubdiagErr N p i|} =
        ⋃ i ∈ (Finset.univ : Finset (Fin (N - 1))),
          {p | c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledSubdiagErr N p i|} := by
      ext p; simp
    rw [hset]
    have hunion := measureReal_biUnion_finset_le (μ := airyCouplingMeasure)
      (Finset.univ : Finset (Fin (N - 1)))
      (fun i ↦ {p | c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledSubdiagErr N p i|})
    have hterm (i : Fin (N - 1)) :
        airyCouplingMeasure.real {p | c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledSubdiagErr N p i|} ≤
          60 / (c ^ 4 * (N : ℝ) ^ 2) := by
      have hm := measureReal_abs_ge_le_integral_pow_two_mul
        ((measurable_pi_apply i).comp (measurable_coupledSubdiagErr N)) 2
        (integrable_pow_four_coupledSubdiagErr hN i) hη
      dsimp only [Function.comp_apply] at hm
      rw [show 2 * 2 = 4 from rfl] at hm
      have hpow : (c * (N : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 = c ^ 4 * (N : ℝ) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) 4, ← Real.rpow_mul hNpos.le]
        norm_num
      rw [hpow] at hm
      exact hm.trans (div_le_div_of_nonneg_right (integral_pow_four_coupledSubdiagErr_le hN i)
        (by positivity))
    have hcard : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    calc airyCouplingMeasure.real
          (⋃ i ∈ (Finset.univ : Finset (Fin (N - 1))),
            {p | c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledSubdiagErr N p i|})
        ≤ ∑ i : Fin (N - 1), airyCouplingMeasure.real
            {p | c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledSubdiagErr N p i|} := hunion
      _ ≤ ∑ _i : Fin (N - 1), (60 / (c ^ 4 * (N : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((N - 1 : ℕ) : ℝ) * (60 / (c ^ 4 * (N : ℝ) ^ 2)) := by simp
      _ ≤ (N : ℝ) * (60 / (c ^ 4 * (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 60 / (c ^ 4 * (N : ℝ)) := by field_simp [hNpos.ne', hc.ne']
  have hzero : Tendsto (fun N : ℕ ↦ 60 / (c ^ 4 * (N : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have heq : (fun N : ℕ ↦ 60 / (c ^ 4 * (N : ℝ))) = fun N : ℕ ↦ (60 / c ^ 4) * ((N : ℝ))⁻¹ := by
      funext N; ring
    rw [heq]
    simpa using hinv.const_mul (60 / c ^ 4)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hzero

/-- The maximum rescaled Gaussian variable `N^{-1/6} max_i |coupledGaussZ N · i|` vanishes in
probability (via 8th moments). -/
theorem tendsto_prob_max_gaussZ_ge {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N ↦ airyCouplingMeasure.real
      {p | ∃ i : Fin N, c * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ |coupledGaussZ N p i|}) atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      airyCouplingMeasure.real
        {p | ∃ i : Fin N, c * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ |coupledGaussZ N p i|} ≤
        (105 / c ^ 8) * airyMesh N := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hη : 0 < c * (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    have hset : {p | ∃ i : Fin N, c * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ |coupledGaussZ N p i|} =
        ⋃ i ∈ (Finset.univ : Finset (Fin N)),
          {p | c * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ |coupledGaussZ N p i|} := by
      ext p; simp
    rw [hset]
    have hunion := measureReal_biUnion_finset_le (μ := airyCouplingMeasure)
      (Finset.univ : Finset (Fin N))
      (fun i ↦ {p | c * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ |coupledGaussZ N p i|})
    have hpow : (c * (N : ℝ) ^ ((1 : ℝ) / 6)) ^ 8 = c ^ 8 * (N : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 6)) 8, ← Real.rpow_mul hNpos.le]
      congr 2; norm_num
    have hterm (i : Fin N) :
        airyCouplingMeasure.real {p | c * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ |coupledGaussZ N p i|} ≤
          105 / (c ^ 8 * (N : ℝ) ^ ((4 : ℝ) / 3)) := by
      have hm := measureReal_abs_ge_le_integral_pow_two_mul
        ((measurable_pi_apply i).comp (measurable_coupledGaussZ N)) 4
        (integrable_pow_eight_coupledGaussZ hN i) hη
      dsimp only [Function.comp_apply] at hm
      rw [show 2 * 4 = 8 from rfl, integral_pow_eight_coupledGaussZ hN i, hpow] at hm
      exact hm
    have hrat : (N : ℝ) / (N : ℝ) ^ ((4 : ℝ) / 3) = airyMesh N := by
      rw [airyMesh_def]
      conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hNpos]
      congr 1; norm_num
    calc airyCouplingMeasure.real
          (⋃ i ∈ (Finset.univ : Finset (Fin N)),
            {p | c * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ |coupledGaussZ N p i|})
        ≤ ∑ i : Fin N, airyCouplingMeasure.real
            {p | c * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ |coupledGaussZ N p i|} := hunion
      _ ≤ ∑ _i : Fin N, (105 / (c ^ 8 * (N : ℝ) ^ ((4 : ℝ) / 3))) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (N : ℝ) * (105 / (c ^ 8 * (N : ℝ) ^ ((4 : ℝ) / 3))) := by simp
      _ = (105 / c ^ 8) * ((N : ℝ) / (N : ℝ) ^ ((4 : ℝ) / 3)) := by ring
      _ = (105 / c ^ 8) * airyMesh N := by rw [hrat]
  have hzero : Tendsto (fun N : ℕ ↦ (105 / c ^ 8) * airyMesh N) atTop (𝓝 0) := by
    simpa using tendsto_airyMesh.const_mul (105 / c ^ 8)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hzero

/-! ### Unit-block partition and cutoff geometry -/

/-- Starting grid index `k_n = ⌊n / airyMesh N⌋₊` of unit block `n`. -/
def coupledBlockStart (N n : ℕ) : ℕ := ⌊(n : ℝ) / airyMesh N⌋₊

/-- Definitional unfolding of `ProbabilityTheory.coupledBlockStart`. -/
theorem coupledBlockStart_def (N n : ℕ) : coupledBlockStart N n = ⌊(n : ℝ) / airyMesh N⌋₊ := by rfl

/-- Block `0` starts at index `0`. -/
@[simp]
theorem coupledBlockStart_zero (N : ℕ) : coupledBlockStart N 0 = 0 := by
  simp [coupledBlockStart]

/-- Number of full unit blocks `K_N = ⌊N^{2/3} / 3⌋₊` below the cutoff. -/
def coupledCutoffBlocks (N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((2 : ℝ) / 3) / 3⌋₊

/-- Definitional unfolding of `ProbabilityTheory.coupledCutoffBlocks`. -/
theorem coupledCutoffBlocks_def (N : ℕ) :
    coupledCutoffBlocks N = ⌊(N : ℝ) ^ ((2 : ℝ) / 3) / 3⌋₊ := by rfl

/-- Cutoff index `M_N = coupledBlockStart N (coupledCutoffBlocks N)` aligned to full blocks. -/
def coupledCutoffIdx (N : ℕ) : ℕ := coupledBlockStart N (coupledCutoffBlocks N)

/-- Definitional unfolding of `ProbabilityTheory.coupledCutoffIdx`. -/
theorem coupledCutoffIdx_def (N : ℕ) :
    coupledCutoffIdx N = coupledBlockStart N (coupledCutoffBlocks N) := by rfl

theorem coupledBlockStart_mono (N : ℕ) : Monotone (coupledBlockStart N) := by
  intro m n hmn
  by_cases hN : N = 0
  · subst hN; simp [coupledBlockStart, airyMesh_def]
  · exact Nat.floor_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn)
      (airyMesh_pos (Nat.one_le_iff_ne_zero.mpr hN)).le)

theorem coupledBlockStart_mul_mesh_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    ((coupledBlockStart N n : ℕ) : ℝ) * airyMesh N ≤ (n : ℝ) := by
  have hh := airyMesh_pos hN
  exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hh.le))

theorem lt_coupledBlockStart_add_one_mul_mesh {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (n : ℝ) < (((coupledBlockStart N n : ℕ) + 1 : ℕ) : ℝ) * airyMesh N := by
  have hh := airyMesh_pos hN
  have hlt := Nat.lt_floor_add_one ((n : ℝ) / airyMesh N)
  have h1 : (n : ℝ) < ((coupledBlockStart N n : ℝ) + 1) * airyMesh N := (div_lt_iff₀ hh).mp hlt
  simpa [Nat.cast_add, Nat.cast_one] using h1

theorem rpow_one_third_ge_two {N : ℕ} (hN : 8 ≤ N) : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    have hpow : ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul zero_le_two]
      norm_num
    simpa [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using hpow
  rw [← h8]
  exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN) (by norm_num)

theorem rpow_one_third_ge_four {N : ℕ} (hN : 64 ≤ N) : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have h64 : (64 : ℝ) ^ ((1 : ℝ) / 3) = 4 := by
    have hpow : ((4 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 4 := by
      rw [← Real.rpow_natCast (4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    simpa [show (4 : ℝ) ^ (3 : ℕ) = 64 by norm_num] using hpow
  rw [← h64]
  exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN) (by norm_num)

theorem rpow_two_thirds_ge_sixteen {N : ℕ} (hN : 64 ≤ N) :
    (16 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
  have h4 := rpow_one_third_ge_four hN
  have hsq : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1; norm_num
  nlinarith

theorem airyMesh_le_half {N : ℕ} (hN : 8 ≤ N) : airyMesh N ≤ 1 / 2 := by
  have h1 : 1 ≤ N := by omega
  have h2 := rpow_one_third_ge_two hN
  rw [← inv_inv (airyMesh N), airyMesh_inv_eq h1]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
  linarith

theorem airyMesh_le_quarter {N : ℕ} (hN : 64 ≤ N) : airyMesh N ≤ 1 / 4 := by
  have h1 : 1 ≤ N := by omega
  have h4 := rpow_one_third_ge_four hN
  rw [← inv_inv (airyMesh N), airyMesh_inv_eq h1]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
  linarith

theorem coupledBlockStart_lt_succ {N : ℕ} (hN : 8 ≤ N) (n : ℕ) :
    coupledBlockStart N n < coupledBlockStart N (n + 1) := by
  have h1 : 1 ≤ N := by omega
  have hh := airyMesh_pos h1
  have hle := coupledBlockStart_mul_mesh_le h1 n
  have hlt := lt_coupledBlockStart_add_one_mul_mesh h1 (n + 1)
  have hhalf := airyMesh_le_half hN
  have hdiff : ((coupledBlockStart N n : ℕ) : ℝ) * airyMesh N <
      ((coupledBlockStart N (n + 1) : ℕ) : ℝ) * airyMesh N := by
    push_cast at hlt ⊢; linarith
  exact_mod_cast lt_of_mul_lt_mul_right hdiff hh.le

theorem coupledBlockLen_ge {N : ℕ} (hN : 8 ≤ N) (n : ℕ) :
    (1 / 2 : ℝ) * (airyMesh N)⁻¹ ≤
      ((coupledBlockStart N (n + 1) - coupledBlockStart N n : ℕ) : ℝ) := by
  have h1 : 1 ≤ N := by omega
  have hh := airyMesh_pos h1
  have hlt_blk := coupledBlockStart_lt_succ hN n
  have hle := coupledBlockStart_mul_mesh_le h1 n
  have hlt := lt_coupledBlockStart_add_one_mul_mesh h1 (n + 1)
  have hhalf := airyMesh_le_half hN
  rw [Nat.cast_sub hlt_blk.le]
  have hmul : (1 / 2 : ℝ) ≤
      (((coupledBlockStart N (n + 1) : ℕ) : ℝ) - ((coupledBlockStart N n : ℕ) : ℝ)) *
        airyMesh N := by
    push_cast at hlt ⊢; linarith
  have hmul' := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hh.le)
  rwa [mul_assoc, mul_inv_cancel₀ hh.ne', mul_one] at hmul'

theorem coupledBlockLen_le {N : ℕ} (hN : 8 ≤ N) (n : ℕ) :
    ((coupledBlockStart N (n + 1) - coupledBlockStart N n : ℕ) : ℝ) ≤
      2 * (airyMesh N)⁻¹ := by
  have h1 : 1 ≤ N := by omega
  have hh := airyMesh_pos h1
  have hlt_blk := coupledBlockStart_lt_succ hN n
  have hle := coupledBlockStart_mul_mesh_le h1 (n + 1)
  have hlt := lt_coupledBlockStart_add_one_mul_mesh h1 n
  have hhalf := airyMesh_le_half hN
  rw [Nat.cast_sub hlt_blk.le]
  have hmul : (((coupledBlockStart N (n + 1) : ℕ) : ℝ) - ((coupledBlockStart N n : ℕ) : ℝ)) *
      airyMesh N ≤ 2 := by
    push_cast at hlt hle ⊢; linarith
  have hmul' := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hh.le)
  rwa [mul_assoc, mul_inv_cancel₀ hh.ne', mul_one] at hmul'

theorem block_elem_mesh_bounds {N : ℕ} (hN : 1 ≤ N) {n i : ℕ}
    (hlo : coupledBlockStart N n ≤ i) (hhi : i < coupledBlockStart N (n + 1)) :
    (n : ℝ) < ((i + 1 : ℕ) : ℝ) * airyMesh N ∧
      ((i + 1 : ℕ) : ℝ) * airyMesh N ≤ (n : ℝ) + 1 := by
  have hh := airyMesh_pos hN
  constructor
  · have hlt := lt_coupledBlockStart_add_one_mul_mesh hN n
    have hstep : (((coupledBlockStart N n + 1 : ℕ) : ℝ)) ≤ ((i + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hlo 1
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hstep hh.le)
  · have hle := coupledBlockStart_mul_mesh_le hN (n + 1)
    have hstep : ((i + 1 : ℕ) : ℝ) ≤ ((coupledBlockStart N (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast hhi
    calc ((i + 1 : ℕ) : ℝ) * airyMesh N
        ≤ ((coupledBlockStart N (n + 1) : ℕ) : ℝ) * airyMesh N :=
          mul_le_mul_of_nonneg_right hstep hh.le
      _ ≤ ((n + 1 : ℕ) : ℝ) := hle
      _ = (n : ℝ) + 1 := by push_cast; ring

theorem coupledCutoffBlocks_ge_five {N : ℕ} (hN : 64 ≤ N) : 5 ≤ coupledCutoffBlocks N := by
  have h16 := rpow_two_thirds_ge_sixteen hN
  exact Nat.le_floor (by norm_num; linarith)

theorem three_mul_coupledCutoffIdx_le {N : ℕ} (hN : 1 ≤ N) :
    3 * coupledCutoffIdx N ≤ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh := airyMesh_pos hN
  have h1 : ((coupledCutoffIdx N : ℕ) : ℝ) * airyMesh N ≤ ((coupledCutoffBlocks N : ℕ) : ℝ) :=
    coupledBlockStart_mul_mesh_le hN (coupledCutoffBlocks N)
  have h2 : ((coupledCutoffBlocks N : ℕ) : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) / 3 :=
    Nat.floor_le (by positivity)
  have h3 : ((coupledCutoffIdx N : ℕ) : ℝ) ≤
      ((N : ℝ) ^ ((2 : ℝ) / 3) / 3) * (airyMesh N)⁻¹ := by
    have := mul_le_mul_of_nonneg_right (h1.trans h2) (inv_nonneg.mpr hh.le)
    rwa [mul_assoc, mul_inv_cancel₀ hh.ne', mul_one] at this
  have hprod : (N : ℝ) ^ ((2 : ℝ) / 3) * (airyMesh N)⁻¹ = (N : ℝ) := by
    rw [airyMesh_inv_eq hN, ← Real.rpow_add hNpos]
    norm_num
  have hreal : (3 : ℝ) * ((coupledCutoffIdx N : ℕ) : ℝ) ≤ (N : ℝ) := by
    calc (3 : ℝ) * ((coupledCutoffIdx N : ℕ) : ℝ)
        ≤ (3 : ℝ) * (((N : ℝ) ^ ((2 : ℝ) / 3) / 3) * (airyMesh N)⁻¹) := by linarith
      _ = (N : ℝ) ^ ((2 : ℝ) / 3) * (airyMesh N)⁻¹ := by ring
      _ = (N : ℝ) := hprod
  exact_mod_cast hreal

theorem coupledCutoffIdx_lt_half {N : ℕ} (hN : 64 ≤ N) : coupledCutoffIdx N < N / 2 := by
  have h3 := three_mul_coupledCutoffIdx_le (by omega : 1 ≤ N)
  omega

theorem coupledCutoffIdx_le_pred {N : ℕ} (hN : 64 ≤ N) : coupledCutoffIdx N ≤ N - 1 := by
  have h := coupledCutoffIdx_lt_half hN
  omega

theorem airyMesh_inv_sq_mul_one_sub_ratio_ge_tail {N : ℕ} (hN : 64 ≤ N) {i : Fin (N - 1)}
    (hi : coupledCutoffIdx N ≤ i.val) :
    (1 / 8 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤
      (airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i) := by
  have h1 : 1 ≤ N := by omega
  have hh := airyMesh_pos h1
  have h16 := rpow_two_thirds_ge_sixteen hN
  have hK : (1 / 4 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) < ((coupledCutoffBlocks N : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ ((2 : ℝ) / 3) / 3)
    change (N : ℝ) ^ ((2 : ℝ) / 3) / 3 < ((coupledCutoffBlocks N : ℕ) : ℝ) + 1 at hfl
    linarith
  have hM := lt_coupledBlockStart_add_one_mul_mesh h1 (coupledCutoffBlocks N)
  have hstep : (((coupledCutoffIdx N + 1 : ℕ) : ℝ)) ≤ ((i.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hi 1
  have hge := airyMesh_inv_sq_mul_one_sub_ratio_ge h1 i
  have hmul : (1 / 4 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ ((i.val + 1 : ℕ) : ℝ) * airyMesh N := by
    calc (1 / 4 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)
        ≤ ((coupledCutoffBlocks N : ℕ) : ℝ) := hK.le
      _ ≤ (((coupledCutoffIdx N + 1 : ℕ) : ℝ)) * airyMesh N := hM.le
      _ ≤ ((i.val + 1 : ℕ) : ℝ) * airyMesh N := mul_le_mul_of_nonneg_right hstep hh.le
  linarith

/-! ### Block partial sums and high-probability good event -/

/-- Scaled partial sum `N^{-1/6} ∑_{j < r} Y_{k_n + j}` of centered residuals inside block `n`. -/
def coupledBlockSum (N : ℕ) (p : AiryCouplingSpace) (n r : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 : ℝ) / 6) *
    ∑ j ∈ Finset.range r,
      if h : coupledBlockStart N n + j < N - 1 then
        coupledCenteredRes N p ⟨coupledBlockStart N n + j, h⟩
      else 0

/-- Definitional unfolding of `ProbabilityTheory.coupledBlockSum`. -/
theorem coupledBlockSum_def (N : ℕ) (p : AiryCouplingSpace) (n r : ℕ) :
    coupledBlockSum N p n r =
      (N : ℝ) ^ (-(1 : ℝ) / 6) *
        ∑ j ∈ Finset.range r,
          if h : coupledBlockStart N n + j < N - 1 then
            coupledCenteredRes N p ⟨coupledBlockStart N n + j, h⟩
          else 0 := by rfl

/-- The empty block partial sum vanishes. -/
@[simp]
theorem coupledBlockSum_zero (N : ℕ) (p : AiryCouplingSpace) (n : ℕ) :
    coupledBlockSum N p n 0 = 0 := by
  simp [coupledBlockSum]

/-- High-probability good event of parameter `c` for the coupled GOE tridiagonal matrix. -/
def IsAiryGoodEvent (N : ℕ) (c : ℝ) (p : AiryCouplingSpace) : Prop :=
  (∀ i : Fin N, |coupledDiag N p i| ≤ c * (N : ℝ) ^ ((1 : ℝ) / 2)) ∧
  (∀ i : Fin (N - 1), |coupledSubdiagErr N p i| ≤ c * (N : ℝ) ^ ((1 : ℝ) / 2)) ∧
  (∀ i : Fin N, |coupledGaussZ N p i| ≤ c * (N : ℝ) ^ ((1 : ℝ) / 6)) ∧
  (∀ n < coupledCutoffBlocks N, ∀ r ≤ coupledBlockStart N (n + 1) - coupledBlockStart N n,
    |coupledBlockSum N p n r| ≤ c * (1 + (n : ℝ)) ^ ((3 : ℝ) / 8))

/-- Definitional unfolding of `ProbabilityTheory.IsAiryGoodEvent`. -/
theorem isAiryGoodEvent_def (N : ℕ) (c : ℝ) (p : AiryCouplingSpace) :
    IsAiryGoodEvent N c p ↔
      (∀ i : Fin N, |coupledDiag N p i| ≤ c * (N : ℝ) ^ ((1 : ℝ) / 2)) ∧
      (∀ i : Fin (N - 1), |coupledSubdiagErr N p i| ≤ c * (N : ℝ) ^ ((1 : ℝ) / 2)) ∧
      (∀ i : Fin N, |coupledGaussZ N p i| ≤ c * (N : ℝ) ^ ((1 : ℝ) / 6)) ∧
      (∀ n < coupledCutoffBlocks N, ∀ r ≤ coupledBlockStart N (n + 1) - coupledBlockStart N n,
        |coupledBlockSum N p n r| ≤ c * (1 + (n : ℝ)) ^ ((3 : ℝ) / 8)) := by rfl

/-- Increasing the parameter `c` enlarges `IsAiryGoodEvent`. -/
theorem IsAiryGoodEvent.mono {N : ℕ} {c₁ c₂ : ℝ} {p : AiryCouplingSpace} (hc : c₁ ≤ c₂)
    (hp : IsAiryGoodEvent N c₁ p) : IsAiryGoodEvent N c₂ p := by
  refine ⟨fun i ↦ (hp.1 i).trans (mul_le_mul_of_nonneg_right hc (by positivity)),
    fun i ↦ (hp.2.1 i).trans (mul_le_mul_of_nonneg_right hc (by positivity)),
    fun i ↦ (hp.2.2.1 i).trans (mul_le_mul_of_nonneg_right hc (by positivity)),
    fun n hn r hr ↦ (hp.2.2.2 n hn r hr).trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

/-- Shifting a finite independent family by `k` and padding with `0` preserves `iIndepFun`. -/
private lemma iIndepFun_shift_scale_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} {Y : Fin M → Ω → ℝ} (hind : iIndepFun Y P) (a : ℝ) (k : ℕ) :
    iIndepFun (fun j : ℕ ↦ fun ω ↦ if h : k + j < M then a * Y ⟨k + j, h⟩ ω else 0) P := by
  let X : ℕ → Ω → ℝ := fun j ω ↦ if h : k + j < M then a * Y ⟨k + j, h⟩ ω else 0
  have hind_mul : iIndepFun (fun i : Fin M ↦ fun ω ↦ a * Y i ω) P :=
    hind.comp (fun _ x ↦ a * x) (fun _ ↦ measurable_const.mul measurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hzero : ∃ j ∈ S, ¬ (k + j < M) ∧ (0 : ℝ) ∉ sets j
  · rcases hzero with ⟨j₀, hj₀S, hj₀out, h0not⟩
    have hemp : X j₀ ⁻¹' sets j₀ = ∅ := by
      ext ω; simp [X, hj₀out, h0not]
    have hL : (⋂ j ∈ S, X j ⁻¹' sets j) = ∅ :=
      Set.eq_empty_of_subset_empty ((Set.biInter_subset_of_mem hj₀S).trans hemp.subset)
    rw [hL, measure_empty]
    symm
    exact Finset.prod_eq_zero hj₀S (by rw [hemp, measure_empty])
  · push Not at hzero
    let Sin : Finset ℕ := S.filter (fun j ↦ k + j < M)
    have hSin_mem : ∀ j, j ∈ Sin ↔ j ∈ S ∧ k + j < M := fun j ↦ Finset.mem_filter
    have hpre_out : ∀ j ∈ S, ¬ (k + j < M) → X j ⁻¹' sets j = Set.univ := by
      intro j hjS hjout
      ext ω; simp [X, hjout, hzero j hjS (not_lt.mp hjout)]
    have hInter : (⋂ j ∈ S, X j ⁻¹' sets j) = ⋂ j ∈ Sin, X j ⁻¹' sets j := by
      ext ω
      simp only [Set.mem_iInter, hSin_mem]
      constructor
      · intro h j hj; exact h j hj.1
      · intro h j hjS
        by_cases hlt : k + j < M
        · exact h j ⟨hjS, hlt⟩
        · rw [hpre_out j hjS hlt]; trivial
    have hProd : ∏ j ∈ S, P (X j ⁻¹' sets j) = ∏ j ∈ Sin, P (X j ⁻¹' sets j) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun j ↦ k + j < M)]
      have hone : ∏ j ∈ S.filter (fun j ↦ ¬ k + j < M), P (X j ⁻¹' sets j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hj' := Finset.mem_filter.mp hj
          rw [hpre_out j hj'.1 hj'.2, measure_univ]
      rw [hone, mul_one]
    rw [hInter, hProd]
    let T : Finset (Fin M) := Sin.attach.image fun j ↦ ⟨k + j.1, ((hSin_mem j.1).mp j.2).2⟩
    let tsets : Fin M → Set ℝ := fun i ↦ if k ≤ i.val then sets (i.val - k) else Set.univ
    have htsets : ∀ i ∈ T, MeasurableSet (tsets i) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨⟨j, hj⟩, _, rfl⟩
      have hk : k ≤ k + j := Nat.le_add_right k j
      have hsub : k + j - k = j := Nat.add_sub_cancel_left k j
      simpa [tsets, hk, hsub] using hsets j ((hSin_mem j).mp hj).1
    have hfin := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_mul) T (sets := tsets) htsets
    have hInter_eq : (⋂ j ∈ Sin, X j ⁻¹' sets j) =
        ⋂ i ∈ T, (fun ω ↦ a * Y i ω) ⁻¹' tsets i := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h i hi
        rcases Finset.mem_image.mp hi with ⟨⟨j, hj⟩, _, rfl⟩
        have hlt : k + j < M := ((hSin_mem j).mp hj).2
        have hmem := h j hj
        simp only [X, hlt, dite_true] at hmem
        simpa [tsets, Nat.le_add_right k j, Nat.add_sub_cancel_left k j] using hmem
      · intro h j hj
        have hlt : k + j < M := ((hSin_mem j).mp hj).2
        have hiT : (⟨k + j, hlt⟩ : Fin M) ∈ T :=
          Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
        have hmem := h ⟨k + j, hlt⟩ hiT
        simp only [tsets, Nat.le_add_right k j, ite_true, Nat.add_sub_cancel_left k j] at hmem
        simpa [X, hlt] using hmem
    have hProd_eq : ∏ j ∈ Sin, P (X j ⁻¹' sets j) =
        ∏ i ∈ T, P ((fun ω ↦ a * Y i ω) ⁻¹' tsets i) := by
      refine Finset.prod_bij (fun j hj ↦ (⟨k + j, ((hSin_mem j).mp hj).2⟩ : Fin M)) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
      · intro j₁ _ j₂ _ h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      · intro i hi
        rcases Finset.mem_image.mp hi with ⟨⟨j, hj⟩, _, rfl⟩
        exact ⟨j, hj, rfl⟩
      · intro j hj
        have hlt : k + j < M := ((hSin_mem j).mp hj).2
        congr 1
        ext ω
        simp [X, hlt, tsets, Nat.le_add_right k j, Nat.add_sub_cancel_left k j]
    rw [hInter_eq, hProd_eq, hfin]

/-- Telescoping tail sum bound `∑_{n ∈ [L, K)} (1 + n)^{-3/2} ≤ 2 / √L` for `1 ≤ L`. -/
private lemma sum_rpow_neg_three_halves_le {L K : ℕ} (hL : 1 ≤ L) :
    ∑ n ∈ Finset.Ico L K, (1 + (n : ℝ)) ^ (-(3 : ℝ) / 2) ≤ 2 / Real.sqrt (L : ℝ) := by
  have hterm (n : ℕ) (hn : 1 ≤ n) :
      (1 + (n : ℝ)) ^ (-(3 : ℝ) / 2) ≤
        2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsn1_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hpow : (1 + (n : ℝ)) ^ (-(3 : ℝ) / 2) =
        1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      rw [show (1 + (n : ℝ)) = (n : ℝ) + 1 by ring,
        show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hpos.le, ← one_div]
      congr 1
      rw [show (3 : ℝ) / 2 = (1 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow, Nat.cast_add, Nat.cast_one]
    have ha2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hb2 : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
      Real.mul_self_sqrt (by linarith)
    have hdiff : 2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n : ℝ) + 1) =
        2 / (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) *
          (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ))) := by
      have hsum_pos : 0 < Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ) := by positivity
      field_simp [hsn_pos.ne', hsn1_pos.ne', hsum_pos.ne']
      nlinarith [ha2, hb2]
    rw [hdiff]
    have hden_le : Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) *
        (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)) ≤
        2 * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
      have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      nlinarith [hb2, mul_nonneg hsn_pos.le hsn1_pos.le]
    have hden_pos : 0 < Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) *
        (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)) := by positivity
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    linarith
  by_cases hLK : L ≤ K
  · have htele : ∑ j ∈ Finset.range (K - L),
        (2 / Real.sqrt ((L + j : ℕ) : ℝ) - 2 / Real.sqrt ((L + j + 1 : ℕ) : ℝ)) =
        2 / Real.sqrt (L : ℝ) - 2 / Real.sqrt ((L + (K - L) : ℕ) : ℝ) := by
      have hrew : ∑ j ∈ Finset.range (K - L),
          (2 / Real.sqrt ((L + j : ℕ) : ℝ) - 2 / Real.sqrt ((L + j + 1 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.range (K - L),
            (2 / Real.sqrt ((L + j : ℕ) : ℝ) - 2 / Real.sqrt ((L + (j + 1) : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.add_assoc]
      rw [hrew]
      simpa using Finset.sum_range_sub' (fun j ↦ 2 / Real.sqrt ((L + j : ℕ) : ℝ)) (K - L)
    calc ∑ n ∈ Finset.Ico L K, (1 + (n : ℝ)) ^ (-(3 : ℝ) / 2)
        ≤ ∑ n ∈ Finset.Ico L K, (2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun n hn ↦ hterm n (hL.trans (Finset.mem_Ico.mp hn).1)
      _ = ∑ j ∈ Finset.range (K - L),
            (2 / Real.sqrt ((L + j : ℕ) : ℝ) - 2 / Real.sqrt ((L + j + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_Ico_eq_sum_range]
      _ = 2 / Real.sqrt (L : ℝ) - 2 / Real.sqrt ((L + (K - L) : ℕ) : ℝ) := htele
      _ ≤ 2 / Real.sqrt (L : ℝ) := by
          have : 0 ≤ 2 / Real.sqrt ((L + (K - L) : ℕ) : ℝ) := by positivity
          linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Scaled block residual summand `X_j = N^{-1/6} Y_{k_n + j}` (padded by `0`). -/
private def blockResTerm (N n j : ℕ) (p : AiryCouplingSpace) : ℝ :=
  if h : coupledBlockStart N n + j < N - 1 then
    (N : ℝ) ^ (-(1 : ℝ) / 6) * coupledCenteredRes N p ⟨coupledBlockStart N n + j, h⟩
  else 0

/-- Helper establishing independence, variance, and fourth-moment bounds for `blockResTerm`. -/
private lemma blockResTerm_props {N : ℕ} (hN : 64 ≤ N) {δv : ℝ} (hδv : 0 < δv)
    (hvar_small : ∀ i : Fin (N - 1), i.val < coupledCutoffIdx N →
      Var[fun p ↦ coupledCenteredRes N p i; airyCouplingMeasure] < 2 * δv)
    {n : ℕ} (hn : n < coupledCutoffBlocks N) :
    let mn := coupledBlockStart N (n + 1) - coupledBlockStart N n
    iIndepFun (blockResTerm N n) airyCouplingMeasure ∧
    (∀ j < mn, MemLp (blockResTerm N n j) 4 airyCouplingMeasure) ∧
    (∀ j < mn, ∫ p, blockResTerm N n j p ∂airyCouplingMeasure = 0) ∧
    (∑ j ∈ Finset.range mn, Var[blockResTerm N n j; airyCouplingMeasure] ≤ 4 * δv) ∧
    (∀ r ≤ mn, ∀ p, coupledBlockSum N p n r = ∑ j ∈ Finset.range r, blockResTerm N n j p) ∧
    (∫ p, (∑ j ∈ Finset.range mn, blockResTerm N n j p) ^ 4 ∂airyCouplingMeasure ≤ 780000) := by
  intro mn
  have hN1 : 1 ≤ N := by omega
  have hN8 : 8 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hh := airyMesh_pos hN1
  have hkn_add : coupledBlockStart N n + mn = coupledBlockStart N (n + 1) :=
    Nat.add_sub_of_le (coupledBlockStart_lt_succ hN8 n).le
  have hkn_le_M : coupledBlockStart N (n + 1) ≤ coupledCutoffIdx N := coupledBlockStart_mono N hn
  have hM_le : coupledCutoffIdx N ≤ N - 1 := coupledCutoffIdx_le_pred hN
  have hlt_N1 : ∀ j < mn, coupledBlockStart N n + j < N - 1 := fun j hj ↦ by omega
  have hlt_M : ∀ j < mn, coupledBlockStart N n + j < coupledCutoffIdx N := fun j hj ↦ by omega
  have hindX : iIndepFun (blockResTerm N n) airyCouplingMeasure :=
    iIndepFun_shift_scale_zero (iIndepFun_coupledCenteredRes hN1) ((N : ℝ) ^ (-(1 : ℝ) / 6))
      (coupledBlockStart N n)
  have hL4 : ∀ j < mn, MemLp (blockResTerm N n j) 4 airyCouplingMeasure := fun j hj ↦ by
    have heq : blockResTerm N n j = fun p ↦
        (N : ℝ) ^ (-(1 : ℝ) / 6) *
          coupledCenteredRes N p ⟨coupledBlockStart N n + j, hlt_N1 j hj⟩ := by
      funext p; simp [blockResTerm, hlt_N1 j hj]
    rw [heq]
    exact (memLp_four_coupledCenteredRes hN1 ⟨coupledBlockStart N n + j, hlt_N1 j hj⟩).const_mul _
  have hmean : ∀ j < mn, ∫ p, blockResTerm N n j p ∂airyCouplingMeasure = 0 := fun j hj ↦ by
    have heq : blockResTerm N n j = fun p ↦
        (N : ℝ) ^ (-(1 : ℝ) / 6) *
          coupledCenteredRes N p ⟨coupledBlockStart N n + j, hlt_N1 j hj⟩ := by
      funext p; simp [blockResTerm, hlt_N1 j hj]
    rw [heq, integral_const_mul,
      integral_coupledCenteredRes hN1 ⟨coupledBlockStart N n + j, hlt_N1 j hj⟩, mul_zero]
  have hvar_sum : ∑ j ∈ Finset.range mn, Var[blockResTerm N n j; airyCouplingMeasure] ≤ 4 * δv := by
    have hsq : ((N : ℝ) ^ (-(1 : ℝ) / 6)) ^ 2 = airyMesh N := by
      rw [airyMesh_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]
      congr 1; norm_num
    have hmn_le : (mn : ℝ) ≤ 2 * (airyMesh N)⁻¹ := coupledBlockLen_le hN8 n
    have hterm (j : ℕ) (hj : j ∈ Finset.range mn) :
        Var[blockResTerm N n j; airyCouplingMeasure] ≤ airyMesh N * (2 * δv) := by
      have hjlt := Finset.mem_range.mp hj
      have heq : blockResTerm N n j = fun p ↦
          (N : ℝ) ^ (-(1 : ℝ) / 6) *
            coupledCenteredRes N p ⟨coupledBlockStart N n + j, hlt_N1 j hjlt⟩ := by
        funext p; simp [blockResTerm, hlt_N1 j hjlt]
      rw [heq, variance_const_mul, hsq]
      exact mul_le_mul_of_nonneg_left
        (hvar_small ⟨coupledBlockStart N n + j, hlt_N1 j hjlt⟩ (hlt_M j hjlt)).le hh.le
    calc ∑ j ∈ Finset.range mn, Var[blockResTerm N n j; airyCouplingMeasure]
        ≤ ∑ _j ∈ Finset.range mn, (airyMesh N * (2 * δv)) := Finset.sum_le_sum hterm
      _ = (mn : ℝ) * (airyMesh N * (2 * δv)) := by simp
      _ ≤ (2 * (airyMesh N)⁻¹) * (airyMesh N * (2 * δv)) :=
          mul_le_mul_of_nonneg_right hmn_le (mul_nonneg hh.le (by positivity))
      _ = 4 * δv := by field_simp [hh.ne']; ring
  have hsum_eq : ∀ r ≤ mn, ∀ p,
      coupledBlockSum N p n r = ∑ j ∈ Finset.range r, blockResTerm N n j p := by
    intro r _ p
    rw [coupledBlockSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [blockResTerm]
    split_ifs <;> ring
  have hmom4 :
      ∫ p, (∑ j ∈ Finset.range mn, blockResTerm N n j p) ^ 4 ∂airyCouplingMeasure ≤ 780000 := by
    have hmeasX : ∀ j, Measurable (blockResTerm N n j) := fun j ↦ by
      by_cases h : coupledBlockStart N n + j < N - 1
      · have heq : blockResTerm N n j = fun p ↦
            (N : ℝ) ^ (-(1 : ℝ) / 6) * coupledCenteredRes N p ⟨coupledBlockStart N n + j, h⟩ := by
          funext p; simp [blockResTerm, h]
        rw [heq]
        exact measurable_const.mul ((measurable_pi_apply _).comp (measurable_coupledCenteredRes N))
      · have heq : blockResTerm N n j = fun _ ↦ (0 : ℝ) := by funext p; simp [blockResTerm, h]
        rw [heq]; exact measurable_const
    have hpow4 : ((N : ℝ) ^ (-(1 : ℝ) / 6)) ^ 4 = (airyMesh N) ^ 2 := by
      rw [airyMesh_def, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hNpos.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]
      congr 1; norm_num
    have hbd4 : ∀ j < mn, ∫ p, (blockResTerm N n j p) ^ 4 ∂airyCouplingMeasure ≤
        (airyMesh N) ^ 2 * 65000 := fun j hj ↦ by
      have heq : (fun p ↦ (blockResTerm N n j p) ^ 4) = fun p ↦
          ((N : ℝ) ^ (-(1 : ℝ) / 6)) ^ 4 *
            (coupledCenteredRes N p ⟨coupledBlockStart N n + j, hlt_N1 j hj⟩) ^ 4 := by
        funext p; simp [blockResTerm, hlt_N1 j hj, mul_pow]
      rw [heq, integral_const_mul, hpow4]
      exact mul_le_mul_of_nonneg_left
        (integral_pow_four_coupledCenteredRes_le hN1 ⟨coupledBlockStart N n + j, hlt_N1 j hj⟩)
        (sq_nonneg _)
    have hsum4 := integral_pow_four_sum_le hindX hmeasX (by positivity) hL4 hmean hbd4
    have hmn_le : (mn : ℝ) ≤ 2 * (airyMesh N)⁻¹ := coupledBlockLen_le hN8 n
    have hmn_sq : (mn : ℝ) ^ 2 ≤ 4 * (airyMesh N)⁻¹ ^ 2 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg mn) hmn_le 2
      linarith
    calc ∫ p, (∑ j ∈ Finset.range mn, blockResTerm N n j p) ^ 4 ∂airyCouplingMeasure
        ≤ 3 * (mn : ℝ) ^ 2 * ((airyMesh N) ^ 2 * 65000) := hsum4
      _ ≤ 3 * (4 * (airyMesh N)⁻¹ ^ 2) * ((airyMesh N) ^ 2 * 65000) := by gcongr
      _ = 780000 := by field_simp [hh.ne']; norm_num
  exact ⟨hindX, hL4, hmean, hvar_sum, hsum_eq, hmom4⟩

/-- Uniform block-oscillation residual bound: for every `c > 0`, the probability that any block
partial sum below the cutoff exceeds `c (1 + n)^{3/8}` tends to `0`. -/
theorem tendsto_prob_coupledBlockSum_ge {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N ↦ airyCouplingMeasure.real
      {p | ∃ n < coupledCutoffBlocks N,
        ∃ r ≤ coupledBlockStart N (n + 1) - coupledBlockStart N n,
          c * (1 + (n : ℝ)) ^ ((3 : ℝ) / 8) ≤ |coupledBlockSum N p n r|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C4 : ℝ := 32 * 780000 / c ^ 4
  have hC4_pos : 0 < C4 := by positivity
  obtain ⟨L0, hL0⟩ := exists_nat_gt ((4 * C4 / ε) ^ 2)
  let L : ℕ := max L0 1
  have hL1 : 1 ≤ L := le_max_right _ _
  have hL_tail : C4 * (2 / Real.sqrt (L : ℝ)) < ε / 2 := by
    have hLgt : (4 * C4 / ε) ^ 2 < (L : ℝ) :=
      hL0.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    have hsq : 4 * C4 / ε < Real.sqrt (L : ℝ) := by
      have h := Real.sqrt_lt_sqrt (sq_nonneg _) hLgt
      rwa [Real.sqrt_sq (by positivity)] at h
    have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL1)
    rw [show C4 * (2 / Real.sqrt (L : ℝ)) = 2 * C4 / Real.sqrt (L : ℝ) by ring,
      div_lt_iff₀ hsqrt_pos]
    have := (div_lt_iff₀ hε).mp hsq
    linarith
  let δv : ℝ := min (c ^ 2 / 32) (ε * c ^ 2 / (64 * (L : ℝ)))
  have hδv_pos : 0 < δv := lt_min (by positivity) (by
    have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    positivity)
  obtain ⟨m0, hm0⟩ := Metric.tendsto_atTop.mp tendsto_chiQuantile_L2 δv hδv_pos
  refine ⟨max 64 (2 * m0 + 2), fun N hN ↦ ?_⟩
  have hN64 : 64 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNm : 2 * m0 + 2 ≤ N := (le_max_right _ _).trans hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hvar_small : ∀ i : Fin (N - 1), i.val < coupledCutoffIdx N →
      Var[fun p ↦ coupledCenteredRes N p i; airyCouplingMeasure] < 2 * δv := by
    intro i hi
    have hlt_half := coupledCutoffIdx_lt_half hN64
    have hm_ge : m0 ≤ N - 1 - i.val := by omega
    have hq := hm0 (N - 1 - i.val) hm_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hq
    exact (variance_coupledCenteredRes_le hN1 i).trans_lt (by linarith)
  let K := coupledCutoffBlocks N
  let A (n : ℕ) : Set AiryCouplingSpace :=
    {p | ∃ r ≤ coupledBlockStart N (n + 1) - coupledBlockStart N n,
      c * (1 + (n : ℝ)) ^ ((3 : ℝ) / 8) ≤ |coupledBlockSum N p n r|}
  have hset_eq : {p | ∃ n < K,
      ∃ r ≤ coupledBlockStart N (n + 1) - coupledBlockStart N n,
        c * (1 + (n : ℝ)) ^ ((3 : ℝ) / 8) ≤ |coupledBlockSum N p n r|} =
      ⋃ n ∈ Finset.range K, A n := by
    ext p; simp [A]
  rw [hset_eq]
  have hA_low (n : ℕ) (hn : n < K) :
      airyCouplingMeasure.real (A n) ≤ 32 * δv / c ^ 2 := by
    obtain ⟨hindX, hL4, hmean, hvar_sum, hsum_eq, _⟩ :=
      blockResTerm_props hN64 hδv_pos hvar_small hn
    let mn := coupledBlockStart N (n + 1) - coupledBlockStart N n
    have hL2 : ∀ j < mn, MemLp (blockResTerm N n j) 2 airyCouplingMeasure :=
      fun j hj ↦ (hL4 j hj).mono_exponent (by norm_num)
    have h1le : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ ((3 : ℝ) / 8) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hsub : A n ⊆ {p | ∃ r ≤ mn, c ≤ |∑ j ∈ Finset.range r, blockResTerm N n j p|} := by
      intro p ⟨r, hr, hge⟩
      refine ⟨r, hr, ?_⟩
      rw [← hsum_eq r hr p]
      exact (le_mul_of_one_le_right hc.le h1le).trans hge
    have hvar_c : ∑ j ∈ Finset.range mn, Var[blockResTerm N n j; airyCouplingMeasure] ≤
        c ^ 2 / 8 := by
      have h1 : δv ≤ c ^ 2 / 32 := min_le_left _ _
      exact hvar_sum.trans (by linarith)
    have hott := measureReal_exists_le_abs_sum_ge_le_two_mul_of_variance
      hindX hL2 hmean hc hvar_c
    let S : AiryCouplingSpace → ℝ := fun p ↦ ∑ j ∈ Finset.range mn, blockResTerm N n j p
    have hS_L2 : MemLp S 2 airyCouplingMeasure :=
      memLp_finsetSum _ fun j hj ↦ hL2 j (Finset.mem_range.mp hj)
    have hS_mean : ∫ p, S p ∂airyCouplingMeasure = 0 := by
      rw [integral_finsetSum _ fun j hj ↦ (hL2 j (Finset.mem_range.mp hj)).integrable one_le_two]
      exact Finset.sum_eq_zero fun j hj ↦ hmean j (Finset.mem_range.mp hj)
    have hS_var : Var[S; airyCouplingMeasure] ≤ 4 * δv := by
      have hpair : Set.Pairwise (Finset.range mn : Set ℕ)
          fun i j ↦ blockResTerm N n i ⟂ᵢ[airyCouplingMeasure] blockResTerm N n j :=
        fun i _ j _ hij ↦ hindX.indepFun hij
      have hvs := IndepFun.variance_sum (s := Finset.range mn)
        (fun j hj ↦ hL2 j (Finset.mem_range.mp hj)) hpair
      have hSeq : S = ∑ j ∈ Finset.range mn, blockResTerm N n j := by
        funext p; simp [S]
      rw [hSeq, hvs]
      exact hvar_sum
    have hcheb : airyCouplingMeasure.real {p | c / 2 ≤ |S p|} ≤ 4 * δv / (c / 2) ^ 2 := by
      have hch := meas_ge_le_variance_div_sq hS_L2 (half_pos hc)
      rw [hS_mean] at hch
      simp only [sub_zero] at hch
      have hto : airyCouplingMeasure.real {p | c / 2 ≤ |S p|} ≤
          Var[S; airyCouplingMeasure] / (c / 2) ^ 2 := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hch).trans
          (by rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))])
      exact hto.trans (div_le_div_of_nonneg_right hS_var (sq_nonneg _))
    calc airyCouplingMeasure.real (A n)
        ≤ airyCouplingMeasure.real
            {p | ∃ r ≤ mn, c ≤ |∑ j ∈ Finset.range r, blockResTerm N n j p|} :=
          measureReal_mono hsub
      _ ≤ 2 * airyCouplingMeasure.real {p | c / 2 ≤ |S p|} := hott
      _ ≤ 2 * (4 * δv / (c / 2) ^ 2) := by linarith
      _ = 32 * δv / c ^ 2 := by field_simp [hc.ne']; ring
  have hA_high (n : ℕ) (hn : n < K) :
      airyCouplingMeasure.real (A n) ≤ C4 * (1 + (n : ℝ)) ^ (-(3 : ℝ) / 2) := by
    obtain ⟨hindX, hL4, hmean, hvar_sum, hsum_eq, hmom4⟩ :=
      blockResTerm_props hN64 hδv_pos hvar_small hn
    let mn := coupledBlockStart N (n + 1) - coupledBlockStart N n
    have hL2 : ∀ j < mn, MemLp (blockResTerm N n j) 2 airyCouplingMeasure :=
      fun j hj ↦ (hL4 j hj).mono_exponent (by norm_num)
    let ηn : ℝ := c * (1 + (n : ℝ)) ^ ((3 : ℝ) / 8)
    have h1n_pos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have hηn_pos : 0 < ηn := by positivity
    have h1le : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ ((3 : ℝ) / 8) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hc_le_ηn : c ≤ ηn := le_mul_of_one_le_right hc.le h1le
    have hvar_ηn : ∑ j ∈ Finset.range mn, Var[blockResTerm N n j; airyCouplingMeasure] ≤
        ηn ^ 2 / 8 := by
      have h1 : δv ≤ c ^ 2 / 32 := min_le_left _ _
      have hcsq : c ^ 2 ≤ ηn ^ 2 := pow_le_pow_left₀ hc.le hc_le_ηn 2
      exact hvar_sum.trans (by linarith)
    have hott := measureReal_exists_le_abs_sum_ge_le_two_mul_of_variance
      hindX hL2 hmean hηn_pos hvar_ηn
    have hA_eq : A n = {p | ∃ r ≤ mn, ηn ≤ |∑ j ∈ Finset.range r, blockResTerm N n j p|} := by
      ext p
      refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
      rw [hsum_eq r hr p]
    let S : AiryCouplingSpace → ℝ := fun p ↦ ∑ j ∈ Finset.range mn, blockResTerm N n j p
    have hS_meas : Measurable S := by
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      by_cases h : coupledBlockStart N n + j < N - 1
      · have heq : blockResTerm N n j = fun p ↦
            (N : ℝ) ^ (-(1 : ℝ) / 6) * coupledCenteredRes N p ⟨coupledBlockStart N n + j, h⟩ := by
          funext p; simp [blockResTerm, h]
        rw [heq]
        exact measurable_const.mul ((measurable_pi_apply _).comp (measurable_coupledCenteredRes N))
      · have heq : blockResTerm N n j = fun _ ↦ (0 : ℝ) := by funext p; simp [blockResTerm, h]
        rw [heq]; exact measurable_const
    have hS_L4 : MemLp S 4 airyCouplingMeasure :=
      memLp_finsetSum _ fun j hj ↦ hL4 j (Finset.mem_range.mp hj)
    have hS4_int : Integrable (fun p ↦ (S p) ^ 4) airyCouplingMeasure := by
      have h := hS_L4.integrable_norm_rpow (by norm_num) (by norm_num)
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      have h4 : ((4 : ℝ≥0∞)).toReal = ((4 : ℕ) : ℝ) := by norm_num
      dsimp only
      rw [h4, Real.rpow_natCast, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl,
        pow_mul, pow_mul, sq_abs]
    have hmk := measureReal_abs_ge_le_integral_pow_two_mul hS_meas 2 hS4_int (half_pos hηn_pos)
    rw [show 2 * 2 = 4 from rfl] at hmk
    have hη4 : (ηn / 2) ^ 4 = (c ^ 4 / 16) * (1 + (n : ℝ)) ^ ((3 : ℝ) / 2) := by
      dsimp only [ηn]
      rw [div_pow, mul_pow, ← Real.rpow_natCast ((1 + (n : ℝ)) ^ ((3 : ℝ) / 8)) 4,
        ← Real.rpow_mul h1n_pos.le]
      norm_num; ring
    have hmk' : airyCouplingMeasure.real {p | ηn / 2 ≤ |S p|} ≤
        780000 / ((c ^ 4 / 16) * (1 + (n : ℝ)) ^ ((3 : ℝ) / 2)) := by
      rw [hη4] at hmk
      exact hmk.trans (div_le_div_of_nonneg_right hmom4 (by positivity))
    calc airyCouplingMeasure.real (A n)
        ≤ 2 * airyCouplingMeasure.real {p | ηn / 2 ≤ |S p|} := by rw [hA_eq]; exact hott
      _ ≤ 2 * (780000 / ((c ^ 4 / 16) * (1 + (n : ℝ)) ^ ((3 : ℝ) / 2))) := by linarith
      _ = C4 * (1 + (n : ℝ)) ^ (-(3 : ℝ) / 2) := by
          dsimp only [C4]
          rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg h1n_pos.le]
          have hne : (1 + (n : ℝ)) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1n_pos _).ne'
          field_simp [hc.ne', hne]; ring
  have hunion := measureReal_biUnion_finset_le (μ := airyCouplingMeasure) (Finset.range K) A
  have hsplit : ∑ n ∈ Finset.range K, airyCouplingMeasure.real (A n) =
      ∑ n ∈ (Finset.range K).filter (· < L), airyCouplingMeasure.real (A n) +
      ∑ n ∈ (Finset.range K).filter (fun n ↦ ¬ n < L), airyCouplingMeasure.real (A n) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlow_sum : ∑ n ∈ (Finset.range K).filter (· < L), airyCouplingMeasure.real (A n) ≤
      ε / 2 := by
    have hcard : (((Finset.range K).filter (· < L)).card : ℝ) ≤ (L : ℝ) := by
      have hsub : (Finset.range K).filter (· < L) ⊆ Finset.range L := fun n hn ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hδ2 : δv ≤ ε * c ^ 2 / (64 * (L : ℝ)) := min_le_right _ _
    have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    calc ∑ n ∈ (Finset.range K).filter (· < L), airyCouplingMeasure.real (A n)
        ≤ ∑ _n ∈ (Finset.range K).filter (· < L), (32 * δv / c ^ 2) :=
          Finset.sum_le_sum fun n hn ↦ hA_low n (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
      _ = (((Finset.range K).filter (· < L)).card : ℝ) * (32 * δv / c ^ 2) := by simp
      _ ≤ (L : ℝ) * (32 * δv / c ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (L : ℝ) * (32 * (ε * c ^ 2 / (64 * (L : ℝ))) / c ^ 2) := by gcongr
      _ = ε / 2 := by field_simp [hc.ne', hLp.ne']; ring
  have hhigh_sum :
      ∑ n ∈ (Finset.range K).filter (fun n ↦ ¬ n < L), airyCouplingMeasure.real (A n) < ε / 2 := by
    have hfilt : (Finset.range K).filter (fun n ↦ ¬ n < L) = Finset.Ico L K := by
      ext n; simp [Finset.mem_Ico, not_lt, and_comm]
    rw [hfilt]
    calc ∑ n ∈ Finset.Ico L K, airyCouplingMeasure.real (A n)
        ≤ ∑ n ∈ Finset.Ico L K, C4 * (1 + (n : ℝ)) ^ (-(3 : ℝ) / 2) :=
          Finset.sum_le_sum fun n hn ↦ hA_high n (Finset.mem_Ico.mp hn).2
      _ = C4 * ∑ n ∈ Finset.Ico L K, (1 + (n : ℝ)) ^ (-(3 : ℝ) / 2) := by rw [Finset.mul_sum]
      _ ≤ C4 * (2 / Real.sqrt (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_three_halves_le hL1) hC4_pos.le
      _ < ε / 2 := hL_tail
  linarith

/-- For every `c > 0`, the complement of `IsAiryGoodEvent N c` has probability tending to `0`. -/
theorem tendsto_prob_not_isAiryGoodEvent {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N ↦ airyCouplingMeasure.real {p | ¬ IsAiryGoodEvent N c p}) atTop (𝓝 0) := by
  let E1 (N : ℕ) : Set AiryCouplingSpace :=
    {p | ∃ i : Fin N, c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledDiag N p i|}
  let E2 (N : ℕ) : Set AiryCouplingSpace :=
    {p | ∃ i : Fin (N - 1), c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ |coupledSubdiagErr N p i|}
  let E3 (N : ℕ) : Set AiryCouplingSpace :=
    {p | ∃ i : Fin N, c * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ |coupledGaussZ N p i|}
  let E4 (N : ℕ) : Set AiryCouplingSpace :=
    {p | ∃ n < coupledCutoffBlocks N,
      ∃ r ≤ coupledBlockStart N (n + 1) - coupledBlockStart N n,
        c * (1 + (n : ℝ)) ^ ((3 : ℝ) / 8) ≤ |coupledBlockSum N p n r|}
  have hsub (N : ℕ) : {p | ¬ IsAiryGoodEvent N c p} ⊆ E1 N ∪ E2 N ∪ E3 N ∪ E4 N := by
    intro p hp
    rw [Set.mem_ofPred_eq, isAiryGoodEvent_def] at hp
    by_contra hnot
    simp only [Set.mem_union, not_or, E1, E2, E3, E4, Set.mem_ofPred_eq, not_exists, not_and,
      not_le] at hnot
    exact hp ⟨fun i ↦ (hnot.1.1.1 i).le, fun i ↦ (hnot.1.1.2 i).le, fun i ↦ (hnot.1.2 i).le,
      fun n hn r hr ↦ (hnot.2 n hn r hr).le⟩
  have hle (N : ℕ) : airyCouplingMeasure.real {p | ¬ IsAiryGoodEvent N c p} ≤
      airyCouplingMeasure.real (E1 N) + airyCouplingMeasure.real (E2 N) +
      airyCouplingMeasure.real (E3 N) + airyCouplingMeasure.real (E4 N) := by
    have h1 := measureReal_mono (μ := airyCouplingMeasure) (hsub N)
    have h2 := measureReal_union_le (μ := airyCouplingMeasure) (E1 N ∪ E2 N ∪ E3 N) (E4 N)
    have h3 := measureReal_union_le (μ := airyCouplingMeasure) (E1 N ∪ E2 N) (E3 N)
    have h4 := measureReal_union_le (μ := airyCouplingMeasure) (E1 N) (E2 N)
    linarith
  have hsum : Tendsto (fun N ↦ airyCouplingMeasure.real (E1 N) + airyCouplingMeasure.real (E2 N) +
      airyCouplingMeasure.real (E3 N) + airyCouplingMeasure.real (E4 N)) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (((tendsto_prob_max_diag_ge hc).add (tendsto_prob_max_subdiagErr_ge hc)).add
        (tendsto_prob_max_gaussZ_ge hc)).add (tendsto_prob_coupledBlockSum_ge hc)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle hsum

/-! ### Discrete block summation by parts and block partition sum identity -/

/-- Exact summation by parts for a zero-endpoint sequence `R` (`R 0 = 0`, `R (k + 1) = 0`). -/
private lemma sum_diff_mul_eq_neg_sum_mul_diff (k : ℕ) (R w : ℕ → ℝ) (h0 : R 0 = 0)
    (h1 : R (k + 1) = 0) :
    ∑ j ∈ Finset.range (k + 1), (R (j + 1) - R j) * w j =
      - ∑ j ∈ Finset.range k, R (j + 1) * (w (j + 1) - w j) := by
  have hexp : ∑ j ∈ Finset.range (k + 1), (R (j + 1) - R j) * w j =
      (∑ j ∈ Finset.range (k + 1), R (j + 1) * w j) -
        ∑ j ∈ Finset.range (k + 1), R j * w j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, Finset.sum_range_succ (fun j ↦ R (j + 1) * w j) k, h1, zero_mul, add_zero,
    Finset.sum_range_succ' (fun j ↦ R j * w j) k, h0, zero_mul, add_zero,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Block summation-by-parts bound: any weighted sum `∑_{j < b - a} Δ_{a+j} v_{a+j}` is controlled
by the maximal partial sum `B` of `Δ` on `[a, b)` via the average weight and total variation of
`v` strictly inside `[a, b)`. -/
theorem abs_block_weighted_sum_le {a b : ℕ} (hab : a < b) (Δ v : ℕ → ℝ) {B : ℝ}
    (hB : ∀ r ≤ b - a, |∑ j ∈ Finset.range r, Δ (a + j)| ≤ B) :
    |∑ j ∈ Finset.range (b - a), Δ (a + j) * v (a + j)| ≤
      (B / ((b - a : ℕ) : ℝ)) * (∑ j ∈ Finset.range (b - a), |v (a + j)|) +
      (2 * B) * (∑ j ∈ Finset.range (b - a - 1), |v (a + j + 1) - v (a + j)|) := by
  let m := b - a
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hab
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let S : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.range r, Δ (a + j)
  let tot : ℝ := S m
  let R : ℕ → ℝ := fun r ↦ S r - (r : ℝ) * (tot / (m : ℝ))
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le m))
  have hR0 : R 0 = 0 := by simp [R, S]
  have hRm : R m = 0 := by
    dsimp only [R, tot]
    field_simp [hm_real.ne']; ring
  have hR_diff (j : ℕ) : R (j + 1) - R j = Δ (a + j) - tot / (m : ℝ) := by
    dsimp only [R, S]
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hR_le (r : ℕ) (hr : r ≤ m) : |R r| ≤ 2 * B := by
    dsimp only [R]
    have h1 := hB r hr
    have h2 := hB m le_rfl
    have hr_le : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_real).mpr (Nat.cast_le.mpr hr)
    have htri := abs_sub (S r) ((r : ℝ) * (tot / (m : ℝ)))
    have hmul_abs : |(r : ℝ) * (tot / (m : ℝ))| = ((r : ℝ) / (m : ℝ)) * |tot| := by
      rw [show (r : ℝ) * (tot / (m : ℝ)) = ((r : ℝ) / (m : ℝ)) * tot by ring, abs_mul,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg r) hm_real.le)]
    rw [hmul_abs] at htri
    have hprod : ((r : ℝ) / (m : ℝ)) * |tot| ≤ 1 * B :=
      mul_le_mul hr_le h2 (abs_nonneg _) zero_le_one
    linarith
  have hsplit : ∑ j ∈ Finset.range m, Δ (a + j) * v (a + j) =
      (tot / (m : ℝ)) * (∑ j ∈ Finset.range m, v (a + j)) +
        ∑ j ∈ Finset.range m, (R (j + 1) - R j) * v (a + j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hR_diff j]; ring
  have hsbp : ∑ j ∈ Finset.range m, (R (j + 1) - R j) * v (a + j) =
      - ∑ j ∈ Finset.range (m - 1), R (j + 1) * (v (a + j + 1) - v (a + j)) := by
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    conv_lhs => rw [hm_eq]
    rw [hm_eq] at hRm
    simpa [Nat.add_assoc] using sum_diff_mul_eq_neg_sum_mul_diff (m - 1) R (fun j ↦ v (a + j))
      hR0 hRm
  rw [hsplit, hsbp]
  have h1 : |(tot / (m : ℝ)) * (∑ j ∈ Finset.range m, v (a + j))| ≤
      (B / (m : ℝ)) * (∑ j ∈ Finset.range m, |v (a + j)|) := by
    rw [abs_mul, abs_div, abs_of_pos hm_real]
    exact mul_le_mul (div_le_div_of_nonneg_right (hB m le_rfl) hm_real.le)
      (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (div_nonneg hB_nn hm_real.le)
  have h2 : |- ∑ j ∈ Finset.range (m - 1), R (j + 1) * (v (a + j + 1) - v (a + j))| ≤
      (2 * B) * (∑ j ∈ Finset.range (m - 1), |v (a + j + 1) - v (a + j)|) := by
    rw [abs_neg, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [abs_mul]
    have hjlt : j + 1 ≤ m := by have := Finset.mem_range.mp hj; omega
    exact mul_le_mul_of_nonneg_right (hR_le (j + 1) hjlt) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Splits a filtered sum over `i < coupledCutoffIdx N` into full blocks `n < K_N`. -/
theorem sum_lt_cutoff_eq_sum_blocks {N : ℕ} (hN : 8 ≤ N)
    (hM : coupledCutoffIdx N ≤ N - 1) (f : Fin (N - 1) → ℝ) :
    ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N, f i =
      ∑ n ∈ Finset.range (coupledCutoffBlocks N),
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          if h : coupledBlockStart N n + j < N - 1 then
            f ⟨coupledBlockStart N n + j, h⟩
          else 0 := by
  let g (i : ℕ) : ℝ := if h : i < N - 1 then f ⟨i, h⟩ else 0
  have h1 : ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N, f i =
      ∑ i ∈ Finset.range (coupledCutoffIdx N), g i := by
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h; exact Fin.ext h
    · intro i hi
      have hilt : i < coupledCutoffIdx N := Finset.mem_range.mp hi
      exact ⟨⟨i, hilt.trans_le hM⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, rfl⟩
    · intro i _; simp [g, i.isLt]
  rw [h1]
  have hind : ∀ k : ℕ, ∑ i ∈ Finset.range (coupledBlockStart N k), g i =
      ∑ n ∈ Finset.range k,
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          g (coupledBlockStart N n + j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : coupledBlockStart N k ≤ coupledBlockStart N (k + 1) :=
        (coupledBlockStart_lt_succ hN k).le
      have hadd : ∑ i ∈ Finset.range (coupledBlockStart N (k + 1)), g i =
          ∑ i ∈ Finset.range (coupledBlockStart N k), g i +
            ∑ j ∈ Finset.range (coupledBlockStart N (k + 1) - coupledBlockStart N k),
              g (coupledBlockStart N k + j) := by
        conv_lhs =>
          rw [show coupledBlockStart N (k + 1) =
            coupledBlockStart N k + (coupledBlockStart N (k + 1) - coupledBlockStart N k) by omega]
        exact Finset.sum_range_add g _ _
      rw [hadd, ih, Finset.sum_range_succ]
  exact hind (coupledCutoffBlocks N)

end ProbabilityTheory
