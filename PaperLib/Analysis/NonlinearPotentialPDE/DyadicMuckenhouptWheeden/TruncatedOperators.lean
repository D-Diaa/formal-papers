/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.ShiftedDyadicGrid
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential

/-!
# Truncated Continuous and Dyadic Potentials on Shifted Dyadic Grids

This module defines the $R$-truncated continuous Riesz potential, fractional maximal function, and
their $3^N$-grid shifted dyadic counterparts (`dyadicRieszPotential`, `dyadicFracMax`,
`dyadicWolffGridPotential`) on `EuclideanSpace ℝ (Fin N)`, and proves measurability, pointwise
comparability with `TauCeti.truncatedWolffPotential`, and $L^1$ integrability.

## Main declarations

* `TauCeti.PDE.rieszPotentialTrunc`, `TauCeti.PDE.fracMaxTrunc`,
  `TauCeti.PDE.dyadicRieszPotential`, `TauCeti.PDE.dyadicFracMax`,
  `TauCeti.PDE.dyadicWolffGridPotential`: truncated continuous and dyadic potential/maximal
  operators with `_def`, zero-measure, and nonpositive-radius `@[simp]` lemmas.
* `TauCeti.PDE.measurable_rieszPotentialTrunc`, `TauCeti.PDE.measurable_fracMaxTrunc`,
  `TauCeti.PDE.measurable_dyadicRieszPotential`, `TauCeti.PDE.measurable_dyadicFracMax`,
  `TauCeti.PDE.measurable_dyadicWolffGridPotential`: measurability for arbitrary measures.
* `TauCeti.PDE.dyadicFracMax_le_fracMaxTrunc`,
  `TauCeti.PDE.rieszPotentialTrunc_le_sum_dyadicRieszPotential_add_fracMaxTrunc`,
  `TauCeti.PDE.truncatedWolffPotential_le_sum_dyadicWolffGridPotential_add_fracMaxTrunc`:
  pointwise domination between continuous and shifted-dyadic operators.
* `TauCeti.PDE.lintegral_dyadicRieszPotential_le`,
  `TauCeti.PDE.lintegral_dyadicRieszPotential_lt_top`: $L^1(dx)$ integrability bound.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Truncated Continuous and Dyadic Operators -/

section TruncatedOperators

/-- $R$-truncated Riesz potential $\int_{B(x, R)} \lVert x - y \rVert_e^{p - N}\,d\nu(y)$ on
`EuclideanSpace ℝ (Fin N)`. -/
def rieszPotentialTrunc {N : ℕ} (p R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ∫⁻ y in Metric.ball x R, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν

/-- Definitional unfolding of `rieszPotentialTrunc`. -/
theorem rieszPotentialTrunc_def {N : ℕ} (p R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialTrunc p R ν x = ∫⁻ y in Metric.ball x R, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν :=
  (rfl)

/-- $R$-truncated fractional maximal function
$\sup_{0 < t \le R} t^{p - N} \nu(B(x, t))$ on `EuclideanSpace ℝ (Fin N)`. -/
def fracMaxTrunc {N : ℕ} (p R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t ∧ t ≤ R), ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t)

/-- Definitional unfolding of `fracMaxTrunc`. -/
theorem fracMaxTrunc_def {N : ℕ} (p R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    fracMaxTrunc p R ν x =
      ⨆ (t : ℝ) (_ : 0 < t ∧ t ≤ R), ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t) :=
  (rfl)

/-- Dyadic $R$-truncated Riesz potential $\sum_{2^k \le R} (2^k)^{p - N} \nu(Q^e_k(x))$. -/
def dyadicRieszPotential {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ∑' k : ℤ, if (2 : ℝ) ^ k ≤ R then
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
      ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))
  else 0

/-- Definitional unfolding of `dyadicRieszPotential`. -/
theorem dyadicRieszPotential_def {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    dyadicRieszPotential e p R ν x =
      ∑' k : ℤ, if (2 : ℝ) ^ k ≤ R then
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))
      else 0 :=
  (rfl)

/-- Dyadic $R$-truncated fractional maximal function
$\sup_{2^k \le R} (2^k)^{p - N} \nu(Q^e_k(x))$. -/
def dyadicFracMax {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (_ : (2 : ℝ) ^ k ≤ R),
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
      ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))

/-- Definitional unfolding of `dyadicFracMax`. -/
theorem dyadicFracMax_def {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    dyadicFracMax e p R ν x =
      ⨆ (k : ℤ) (_ : (2 : ℝ) ^ k ≤ R),
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) :=
  (rfl)

/-- Dyadic $R$-truncated Hedberg–Wolff grid potential
$\sum_{2^k \le R} ((2^k)^{p - N} \nu(Q^e_k(x)))^{1/(p - 1)}$. -/
def dyadicWolffGridPotential {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ∑' k : ℤ, if (2 : ℝ) ^ k ≤ R then
    (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
      ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) ^ (1 / (p - 1))
  else 0

/-- Definitional unfolding of `dyadicWolffGridPotential`. -/
theorem dyadicWolffGridPotential_def {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    dyadicWolffGridPotential e p R ν x =
      ∑' k : ℤ, if (2 : ℝ) ^ k ≤ R then
        (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) ^ (1 / (p - 1))
      else 0 :=
  (rfl)

section BasicSimp

variable {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin N)))
  (x : EuclideanSpace ℝ (Fin N))

@[simp]
theorem rieszPotentialTrunc_zero :
    rieszPotentialTrunc p R (0 : Measure (EuclideanSpace ℝ (Fin N))) x = 0 := by
  simp [rieszPotentialTrunc_def]

@[simp]
theorem fracMaxTrunc_zero :
    fracMaxTrunc p R (0 : Measure (EuclideanSpace ℝ (Fin N))) x = 0 := by
  simp [fracMaxTrunc_def]

@[simp]
theorem dyadicRieszPotential_zero :
    dyadicRieszPotential e p R (0 : Measure (EuclideanSpace ℝ (Fin N))) x = 0 := by
  simp [dyadicRieszPotential_def]

@[simp]
theorem dyadicFracMax_zero :
    dyadicFracMax e p R (0 : Measure (EuclideanSpace ℝ (Fin N))) x = 0 := by
  simp [dyadicFracMax_def]

@[simp]
theorem dyadicWolffGridPotential_zero {p : ℝ} (hp : 1 < p) :
    dyadicWolffGridPotential e p R (0 : Measure (EuclideanSpace ℝ (Fin N))) x = 0 := by
  rw [dyadicWolffGridPotential_def, tsum_eq_zero_iff]
  intro k
  split_ifs
  · rw [FunLike.coe_zero, Pi.zero_apply, mul_zero,
      ENNReal.zero_rpow_of_pos (div_pos one_pos (sub_pos.mpr hp))]
  · rfl

@[simp]
theorem rieszPotentialTrunc_of_nonpos {R : ℝ} (hR : R ≤ 0) :
    rieszPotentialTrunc p R ν x = 0 := by
  rw [rieszPotentialTrunc_def, Metric.ball_eq_empty.mpr hR, Measure.restrict_empty,
    lintegral_zero_measure]

@[simp]
theorem fracMaxTrunc_of_nonpos {R : ℝ} (hR : R ≤ 0) :
    fracMaxTrunc p R ν x = 0 := by
  rw [fracMaxTrunc_def]
  refine le_antisymm (iSup₂_le fun t ht ↦ ?_) zero_le
  exfalso
  linarith [ht.1, ht.2]

@[simp]
theorem dyadicRieszPotential_of_nonpos {R : ℝ} (hR : R ≤ 0) :
    dyadicRieszPotential e p R ν x = 0 := by
  rw [dyadicRieszPotential_def, tsum_eq_zero_iff]
  intro k
  exact ite_eq_right_iff.mpr fun hk ↦
    absurd (hk.trans hR) (not_le_of_gt (zpow_pos two_pos k))

@[simp]
theorem dyadicFracMax_of_nonpos {R : ℝ} (hR : R ≤ 0) :
    dyadicFracMax e p R ν x = 0 := by
  rw [dyadicFracMax_def]
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) zero_le
  exact absurd (hk.trans hR) (not_le_of_gt (zpow_pos two_pos k))

@[simp]
theorem dyadicWolffGridPotential_of_nonpos {R : ℝ} (hR : R ≤ 0) :
    dyadicWolffGridPotential e p R ν x = 0 := by
  rw [dyadicWolffGridPotential_def, tsum_eq_zero_iff]
  intro k
  exact ite_eq_right_iff.mpr fun hk ↦
    absurd (hk.trans hR) (not_le_of_gt (zpow_pos two_pos k))

end BasicSimp

end TruncatedOperators

/-! ### 2. Measurability of Truncated Continuous and Dyadic Operators -/

section Measurability

private lemma measurable_tsum_ennreal {α β : Type*} [MeasurableSpace α] [Countable β]
    {f : β → α → ℝ≥0∞} (hf : ∀ b, Measurable (f b)) :
    Measurable fun x ↦ ∑' b, f b x := by
  have heq : (fun x ↦ ∑' b, f b x) = fun x ↦ ⨆ s : Finset β, ∑ b ∈ s, f b x := by
    ext x
    exact tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun b _ ↦ hf b

private lemma measurable_measure_shiftedDyadicCube {N : ℕ} (e : Fin N → Fin 3) (k : ℤ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    Measurable fun x ↦ ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) := by
  have heq : (fun x ↦ ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) =
      fun x ↦ ∑' m : Fin N → ℤ,
        (shiftedDyadicCube e k m).indicator (fun _ ↦ ν (shiftedDyadicCube e k m)) x := by
    ext x
    symm
    refine (tsum_eq_single (shiftedDyadicIndex e k x) fun m hm ↦
      indicator_of_notMem (fun hx ↦ hm (mem_shiftedDyadicCube.1 hx).symm) _).trans ?_
    exact indicator_of_mem (mem_shiftedDyadicCube_self e k x) _
  rw [heq]
  exact measurable_tsum_ennreal fun m ↦
    measurable_const.indicator (measurableSet_shiftedDyadicCube e k m)

private lemma measurable_dyadicRieszTerm {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (k : ℤ) :
    Measurable fun x ↦ if (2 : ℝ) ^ k ≤ R then
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
        ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))
    else 0 := by
  by_cases hk : (2 : ℝ) ^ k ≤ R
  · simp only [hk, ↓reduceIte]
    exact measurable_const.mul (measurable_measure_shiftedDyadicCube e k ν)
  · simp only [hk, ↓reduceIte]
    exact measurable_const

/-- Measurability of `dyadicRieszPotential e p R ν`. -/
theorem measurable_dyadicRieszPotential {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    Measurable (dyadicRieszPotential e p R ν) :=
  measurable_tsum_ennreal (measurable_dyadicRieszTerm e p R ν)

/-- Measurability of `dyadicFracMax e p R ν`. -/
theorem measurable_dyadicFracMax {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    Measurable (dyadicFracMax e p R ν) :=
  Measurable.iSup fun k ↦ Measurable.iSup fun _ ↦
    measurable_const.mul (measurable_measure_shiftedDyadicCube e k ν)

/-- Measurability of `dyadicWolffGridPotential e p R ν`. -/
theorem measurable_dyadicWolffGridPotential {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    Measurable (dyadicWolffGridPotential e p R ν) := by
  refine measurable_tsum_ennreal fun k ↦ ?_
  by_cases hk : (2 : ℝ) ^ k ≤ R
  · simp only [hk, ↓reduceIte]
    exact (measurable_const.mul (measurable_measure_shiftedDyadicCube e k ν)).pow_const _
  · simp only [hk, ↓reduceIte]
    exact measurable_const

private lemma lowerSemicontinuous_measure_ball {N : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin N))) {t : ℝ} (ht : 0 < t) :
    LowerSemicontinuous fun x : EuclideanSpace ℝ (Fin N) ↦ ν (Metric.ball x t) := by
  intro x c hc
  dsimp only at hc ⊢
  have hunion : Metric.ball x t =
      ⋃ n : ℕ, Metric.ball x (t * (1 - 1 / ((n : ℝ) + 2))) := by
    ext y
    simp only [Metric.mem_ball, Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_gt (t / (t - dist y x))
      refine ⟨n, ?_⟩
      have hsub : 0 < t - dist y x := sub_pos.mpr hy
      have hn2 : t / (t - dist y x) < (n : ℝ) + 2 := by linarith
      have hdiv : 1 / ((n : ℝ) + 2) < (t - dist y x) / t := by
        rw [div_lt_div_iff₀ (by positivity) ht, one_mul, mul_comm]
        exact (div_lt_iff₀ hsub).mp hn2
      have hdiv' : t * (1 / ((n : ℝ) + 2)) < t - dist y x := by
        calc t * (1 / ((n : ℝ) + 2)) < t * ((t - dist y x) / t) :=
              mul_lt_mul_of_pos_left hdiv ht
          _ = t - dist y x := mul_div_cancel₀ _ ht.ne'
      linarith
    · rintro ⟨n, hy⟩
      refine hy.trans_le ?_
      have h1 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by
        linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
  have hmono : Monotone fun n : ℕ ↦ Metric.ball x (t * (1 - 1 / ((n : ℝ) + 2))) := by
    intro m n hmn
    refine Metric.ball_subset_ball ?_
    have hmnr : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hmnr
    nlinarith
  have hsup : ν (Metric.ball x t) =
      ⨆ n : ℕ, ν (Metric.ball x (t * (1 - 1 / ((n : ℝ) + 2)))) := by
    rw [hunion, hmono.measure_iUnion]
  rw [hsup] at hc
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hc
  set s : ℝ := t * (1 - 1 / ((n : ℝ) + 2))
  have hs_lt : s < t := by
    have hpos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr (by positivity)
    nlinarith
  filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hs_lt)] with y hy
  refine hn.trans_le (measure_mono (Metric.ball_subset_ball' ?_))
  rw [dist_comm]
  linarith [Metric.mem_ball.mp hy]

private lemma lowerSemicontinuous_const_mul {α : Type*} [TopologicalSpace α] (c : ℝ≥0∞)
    {f : α → ℝ≥0∞} (hf : LowerSemicontinuous f) : LowerSemicontinuous fun x ↦ c * f x := by
  intro x b hb
  dsimp only at hb ⊢
  rcases eq_or_ne c 0 with rfl | hc0
  · simp at hb
  · rcases eq_or_ne c ∞ with rfl | hctop
    · have hfx : 0 < f x := by
        by_contra h0
        rw [not_lt, nonpos_iff_eq_zero] at h0
        simp [h0] at hb
      filter_upwards [hf x 0 hfx] with y hy
      simpa [ENNReal.top_mul hy.ne'] using hb.trans_le le_top
    · have hb' : b / c < f x := by
        rw [ENNReal.div_lt_iff (.inl hc0) (.inl hctop), mul_comm]
        exact hb
      filter_upwards [hf x (b / c) hb'] with y hy
      have hy' : b / c < f y := hy
      rwa [ENNReal.div_lt_iff (.inl hc0) (.inl hctop), mul_comm] at hy'

/-- Measurability of `fracMaxTrunc p R ν`. -/
theorem measurable_fracMaxTrunc {N : ℕ} (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    Measurable (fracMaxTrunc p R ν) := by
  have hlsc : LowerSemicontinuous (fracMaxTrunc p R ν) := by
    rw [show fracMaxTrunc p R ν =
        fun x ↦ ⨆ t : {t : ℝ // 0 < t ∧ t ≤ R},
          ENNReal.ofReal (t.1 ^ (p - (N : ℝ))) * ν (Metric.ball x t.1) from by
      ext x
      simp only [fracMaxTrunc_def, iSup_subtype]]
    refine lowerSemicontinuous_iSup fun t ↦ ?_
    exact lowerSemicontinuous_const_mul _ (lowerSemicontinuous_measure_ball ν t.2.1)
  exact hlsc.measurable

private lemma lowerSemicontinuous_rieszKernel {N : ℕ} (p R : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    LowerSemicontinuous fun x : EuclideanSpace ℝ (Fin N) ↦
      (Metric.ball x R).indicator (fun z ↦ ‖x - z‖ₑ ^ (p - (N : ℝ))) y := by
  intro x c hc
  dsimp only at hc ⊢
  by_cases hy : y ∈ Metric.ball x R
  · rw [indicator_of_mem hy] at hc
    have hball_nhds : ∀ᶠ x' in 𝓝 x, y ∈ Metric.ball x' R := by
      have hdist : dist x y < R := by rwa [Metric.mem_ball, dist_comm] at hy
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hdist)] with x' hx'
      rw [Metric.mem_ball]
      calc dist y x' = dist x' y := dist_comm _ _
        _ ≤ dist x' x + dist x y := dist_triangle _ _ _
        _ < (R - dist x y) + dist x y := by gcongr; exact Metric.mem_ball.mp hx'
        _ = R := by ring
    have hpow_lsc : ∀ᶠ x' in 𝓝 x, c < ‖x' - y‖ₑ ^ (p - (N : ℝ)) := by
      have hcont : Continuous fun z : EuclideanSpace ℝ (Fin N) ↦
          ‖z - y‖ₑ ^ (p - (N : ℝ)) :=
        ENNReal.continuous_rpow_const.comp
          (continuous_eNorm.comp (continuous_id.sub continuous_const))
      exact (hcont.tendsto x).eventually (lt_mem_nhds hc)
    filter_upwards [hball_nhds, hpow_lsc] with x' hx'_ball hx'_pow
    rwa [indicator_of_mem hx'_ball]
  · rw [indicator_of_notMem hy] at hc
    exact absurd hc not_lt_zero

/-- Measurability of `rieszPotentialTrunc p R ν`. -/
theorem measurable_rieszPotentialTrunc {N : ℕ} (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    Measurable (rieszPotentialTrunc p R ν) := by
  have hlsc : LowerSemicontinuous (rieszPotentialTrunc p R ν) := by
    rw [lowerSemicontinuous_iff_le_liminf]
    intro x
    let K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
      fun z y ↦ (Metric.ball z R).indicator (fun w ↦ ‖z - w‖ₑ ^ (p - (N : ℝ))) y
    have hK_lsc : ∀ y, K x y ≤ liminf (fun z ↦ K z y) (𝓝 x) := fun y ↦
      (lowerSemicontinuous_rieszKernel p R y).le_liminf x
    calc rieszPotentialTrunc p R ν x
        = ∫⁻ y, K x y ∂ν := by
          rw [rieszPotentialTrunc_def, ← lintegral_indicator measurableSet_ball]
      _ ≤ ∫⁻ y, liminf (fun z ↦ K z y) (𝓝 x) ∂ν := lintegral_mono hK_lsc
      _ ≤ liminf (fun z ↦ ∫⁻ y, K z y ∂ν) (𝓝 x) := by
          refine lintegral_liminf_le fun z ↦ ?_
          have hfn_meas : Measurable fun y : EuclideanSpace ℝ (Fin N) ↦
              ‖z - y‖ₑ ^ (p - (N : ℝ)) :=
            ((continuous_const.sub continuous_id).eNorm.measurable).pow_const _
          exact hfn_meas.indicator measurableSet_ball
      _ = liminf (rieszPotentialTrunc p R ν) (𝓝 x) := by
          congr 1
          ext z
          rw [rieszPotentialTrunc_def, ← lintegral_indicator measurableSet_ball]
  exact hlsc.measurable

end Measurability

/-! ### 3. Comparability and $L^1$ Integrability -/

section Comparability

/-- Pointwise domination of `dyadicFracMax e p R_cut ν x` by `fracMaxTrunc p R ν x` whenever
`√N · R_cut ≤ R` (`N ≥ 1`). -/
theorem dyadicFracMax_le_fracMaxTrunc {N : ℕ} [NeZero N] (e : Fin N → Fin 3) {p R_cut R : ℝ}
    (hR : Real.sqrt N * R_cut ≤ R) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    dyadicFracMax e p R_cut ν x ≤
      ENNReal.ofReal ((Real.sqrt N) ^ ((N : ℝ) - p)) * fracMaxTrunc p R ν x := by
  rw [dyadicFracMax_def]
  refine iSup₂_le fun k hk ↦ ?_
  have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  set t : ℝ := Real.sqrt N * (2 : ℝ) ^ k
  have ht_pos : 0 < t := mul_pos hNpos h2k
  have ht_le : t ≤ R := (mul_le_mul_of_nonneg_left hk hNpos.le).trans hR
  have hball : shiftedDyadicCube e k (shiftedDyadicIndex e k x) ⊆ Metric.ball x t :=
    shiftedDyadicCube_subset_ball (mem_shiftedDyadicCube_self e k x)
  have hpow : ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) =
      (Real.sqrt N) ^ ((N : ℝ) - p) * t ^ (p - (N : ℝ)) := by
    rw [show t = Real.sqrt N * (2 : ℝ) ^ k from rfl, Real.mul_rpow hNpos.le h2k.le, ← mul_assoc,
      ← Real.rpow_add hNpos, show (N : ℝ) - p + (p - (N : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
  calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
        ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))
      ≤ ENNReal.ofReal ((Real.sqrt N) ^ ((N : ℝ) - p) * t ^ (p - (N : ℝ))) *
          ν (Metric.ball x t) := by
        rw [hpow]
        gcongr
    _ = ENNReal.ofReal ((Real.sqrt N) ^ ((N : ℝ) - p)) *
          (ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t)) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hNpos.le _), mul_assoc]
    _ ≤ ENNReal.ofReal ((Real.sqrt N) ^ ((N : ℝ) - p)) * fracMaxTrunc p R ν x := by
        gcongr
        exact le_iSup₂_of_le t ⟨ht_pos, ht_le⟩ le_rfl

private lemma lintegral_singleton_enorm_sub_rpow_le_fracMaxTrunc {N : ℕ} {p R : ℝ}
    (hpN : p < (N : ℝ)) (hR : 0 < R) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    ∫⁻ y in ({x} : Set (EuclideanSpace ℝ (Fin N))), ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν ≤
      fracMaxTrunc p R ν x := by
  have hpN_neg : p - (N : ℝ) < 0 := sub_neg.mpr hpN
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg hpN_neg, smul_eq_mul, mul_comm]
  have htop : (⨆ (t : ℝ) (_ : 0 < t ∧ t ≤ R), ENNReal.ofReal (t ^ (p - (N : ℝ)))) = ∞ := by
    rw [eq_top_iff]
    refine le_iSup_iff.mpr fun b hb ↦ ?_
    by_contra hlt
    rw [not_le] at hlt
    lift b to ℝ≥0 using hlt.ne
    set M : ℝ := max (b : ℝ) 1
    have hM : 0 < 2 * M := by positivity
    set t : ℝ := min (R / 2) ((2 * M) ^ (-(1 / ((N : ℝ) - p))))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_le : t ≤ R := (min_le_left _ _).trans (by linarith)
    have ht_pow : 2 * M ≤ t ^ (p - (N : ℝ)) := by
      have hsub_ne : (N : ℝ) - p ≠ 0 := sub_ne_zero.mpr hpN.ne'
      have hpow_eq : ((2 * M) ^ (-(1 / ((N : ℝ) - p)))) ^ (p - (N : ℝ)) = 2 * M := by
        rw [← Real.rpow_mul hM.le]
        have hexp : -(1 / ((N : ℝ) - p)) * (p - (N : ℝ)) = 1 := by
          field_simp [hsub_ne]
          ring
        rw [hexp, Real.rpow_one]
      calc 2 * M = ((2 * M) ^ (-(1 / ((N : ℝ) - p)))) ^ (p - (N : ℝ)) := hpow_eq.symm
        _ ≤ t ^ (p - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos ht_pos (min_le_right _ _) hpN_neg.le
    have hle : ENNReal.ofReal (t ^ (p - (N : ℝ))) ≤ b :=
      iSup_le_iff.mp (hb t) ⟨ht_pos, ht_le⟩
    have hgt' : (b : ℝ≥0∞) < ENNReal.ofReal (t ^ (p - (N : ℝ))) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      have hb_lt : (b : ℝ) < 2 * M := by
        have h1 : (b : ℝ) ≤ M := le_max_left _ _
        have h2 : (1 : ℝ) ≤ M := le_max_right _ _
        linarith
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hb_lt.trans_le ht_pow)
    exact not_lt_of_ge hle hgt'
  calc ∞ * ν {x}
      = (⨆ (t : ℝ) (_ : 0 < t ∧ t ≤ R), ENNReal.ofReal (t ^ (p - (N : ℝ)))) * ν {x} := by
        rw [htop]
    _ = ⨆ (t : ℝ) (_ : 0 < t ∧ t ≤ R),
          ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν {x} := by
        simp only [ENNReal.iSup_mul]
    _ ≤ fracMaxTrunc p R ν x := by
        refine iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht ?_
        gcongr
        exact Set.singleton_subset_iff.2 (Metric.mem_ball_self ht.1)

private lemma zpow_sub_one_rpow_eq {N : ℕ} {p : ℝ} (j : ℤ) :
    ((2 : ℝ) ^ (j - 1)) ^ (p - (N : ℝ)) =
      8 ^ ((N : ℝ) - p) * ((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ)) := by
  have h2j_eq : (2 : ℝ) ^ (j - 1) = (8 : ℝ)⁻¹ * (2 : ℝ) ^ (j + 2) := by
    rw [show j + 2 = (j - 1) + 3 by ring, zpow_add₀ two_ne_zero]
    norm_num; ring
  rw [h2j_eq, Real.mul_rpow (by norm_num) (by positivity),
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]

private lemma tsum_subtype_le_mul_sum_tsum {N : ℕ} (R_cut : ℝ) (C : ℝ≥0∞)
    (g : ℤ → ℝ≥0∞) (f : (Fin N → Fin 3) → ℤ → ℝ≥0∞)
    (hg : ∀ j : ℤ, (2 : ℝ) ^ (j + 2) ≤ R_cut → g j ≤ C * ∑ e, f e (j + 2)) :
    ∑' j : {j : ℤ | (2 : ℝ) ^ (j + 2) ≤ R_cut}, g j.1 ≤
      C * ∑ e : Fin N → Fin 3, ∑' k : ℤ, if (2 : ℝ) ^ k ≤ R_cut then f e k else 0 := by
  let J : Set ℤ := {j : ℤ | (2 : ℝ) ^ (j + 2) ≤ R_cut}
  calc ∑' j : J, g j.1
      = ∑' j : ℤ, J.indicator g j := tsum_subtype J g
    _ ≤ ∑' j : ℤ, if (2 : ℝ) ^ (j + 2) ≤ R_cut then C * ∑ e, f e (j + 2) else 0 := by
        refine tsum_le_tsum fun j ↦ ?_
        by_cases hj : j ∈ J
        · simp only [Set.indicator_of_mem hj]
          split_ifs with hj'
          · exact hg j hj'
          · exact absurd hj hj'
        · simp only [Set.indicator_of_notMem hj]
          split_ifs with hj'
          · exact absurd hj' hj
          · exact le_rfl
    _ = C * ∑' j : ℤ, ∑ e : Fin N → Fin 3,
          (if (2 : ℝ) ^ (j + 2) ≤ R_cut then f e (j + 2) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1; ext j
        split_ifs <;> simp
    _ = C * ∑ e : Fin N → Fin 3, ∑' k : ℤ, if (2 : ℝ) ^ k ≤ R_cut then f e k else 0 := by
        congr 1
        rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        exact (Equiv.addRight (2 : ℤ)).tsum_eq fun k ↦
          if (2 : ℝ) ^ k ≤ R_cut then f e k else 0

private lemma lintegral_inner_ball_le_sum_dyadicRiesz {N : ℕ} {p R R_cut : ℝ} (hpN : p < (N : ℝ))
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    ∫⁻ y in {y ∈ Metric.ball x R | 0 < dist x y ∧ dist x y < R_cut / 8},
        ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν ≤
      ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
        ∑ e : Fin N → Fin 3, dyadicRieszPotential e p R_cut ν x := by
  let S₁ : Set (EuclideanSpace ℝ (Fin N)) :=
    {y ∈ Metric.ball x R | 0 < dist x y ∧ dist x y < R_cut / 8}
  let A : ℤ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun j ↦ {y | (2 : ℝ) ^ (j - 1) ≤ dist x y ∧ dist x y < (2 : ℝ) ^ j}
  have hS₁_sub : S₁ ⊆ ⋃ (j : ℤ) (_ : (2 : ℝ) ^ (j + 2) ≤ R_cut), A j := fun y hy ↦ by
    obtain ⟨m, hm⟩ := exists_mem_Ico_zpow hy.2.1 one_lt_two
    refine Set.mem_iUnion.2 ⟨m + 1, Set.mem_iUnion.2 ⟨?_, by simpa [A] using hm⟩⟩
    rw [show (m + 1) + 2 = m + 3 by ring, zpow_add₀ two_ne_zero]
    norm_num; linarith [hm.1, hy.2.2]
  have hA_term : ∀ j : ℤ, (2 : ℝ) ^ (j + 2) ≤ R_cut →
      ∫⁻ y in A j, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν ≤
        ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
          ∑ e : Fin N → Fin 3,
            ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
              ν (shiftedDyadicCube e (j + 2) (shiftedDyadicIndex e (j + 2) x)) := by
    intro j _
    obtain ⟨e₀, m₀, hsub₀⟩ := exists_shiftedDyadicCube_ball_zpow_subset x j
    have hm₀ : m₀ = shiftedDyadicIndex e₀ (j + 2) x :=
      (mem_shiftedDyadicCube.1 (hsub₀ (Metric.mem_ball_self (zpow_pos two_pos j)))).symm
    rw [hm₀] at hsub₀
    have hA_sub_ball : A j ⊆ Metric.ball x ((2 : ℝ) ^ j) := fun y hy ↦ by
      rw [Metric.mem_ball, dist_comm]; exact hy.2
    have h2jm : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := zpow_pos two_pos (j - 1)
    have hpt : ∀ y ∈ A j, ‖x - y‖ₑ ^ (p - (N : ℝ)) ≤
        ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
          ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) := fun y hy ↦ by
      rw [← eDist_eq_eNorm_sub, edist_dist,
        ENNReal.ofReal_rpow_of_pos (h2jm.trans_le hy.1)]
      calc ENNReal.ofReal (dist x y ^ (p - (N : ℝ)))
          ≤ ENNReal.ofReal (((2 : ℝ) ^ (j - 1)) ^ (p - (N : ℝ))) :=
            ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos h2jm hy.1 (sub_nonpos.mpr hpN.le))
        _ = ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
              ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) := by
            rw [zpow_sub_one_rpow_eq j, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    calc ∫⁻ y in A j, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν
        ≤ ∫⁻ _y in A j, ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
            ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) ∂ν := by
          refine setLIntegral_mono' ?_ hpt
          have hcont : Continuous fun y : EuclideanSpace ℝ (Fin N) ↦ dist x y :=
            continuous_const.dist continuous_id
          exact (measurableSet_le measurable_const hcont.measurable).inter
            (measurableSet_lt hcont.measurable measurable_const)
      _ = ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
            (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) * ν (A j)) := by
          rw [setLIntegral_const, mul_assoc]
      _ ≤ ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
            (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
              ν (shiftedDyadicCube e₀ (j + 2) (shiftedDyadicIndex e₀ (j + 2) x))) := by
          gcongr
          exact Set.Subset.trans hA_sub_ball hsub₀
      _ ≤ ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
            ∑ e : Fin N → Fin 3,
              ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
                ν (shiftedDyadicCube e (j + 2) (shiftedDyadicIndex e (j + 2) x)) := by
          gcongr
          exact Finset.single_le_sum (f := fun e : Fin N → Fin 3 ↦
            ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
              ν (shiftedDyadicCube e (j + 2) (shiftedDyadicIndex e (j + 2) x)))
            (fun _ _ ↦ zero_le) (Finset.mem_univ e₀)
  let J : Set ℤ := {j : ℤ | (2 : ℝ) ^ (j + 2) ≤ R_cut}
  calc ∫⁻ y in S₁, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν
      ≤ ∫⁻ y in ⋃ j : J, A j.1, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν := by
        refine lintegral_mono_set (hS₁_sub.trans ?_)
        intro y hy
        simp only [Set.mem_iUnion] at hy ⊢
        obtain ⟨j, hj, hyA⟩ := hy
        exact ⟨⟨j, hj⟩, hyA⟩
    _ ≤ ∑' j : J, ∫⁻ y in A j.1, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
          ∑ e : Fin N → Fin 3, dyadicRieszPotential e p R_cut ν x := by
        simp_rw [dyadicRieszPotential_def]
        exact tsum_subtype_le_mul_sum_tsum R_cut (ENNReal.ofReal (8 ^ ((N : ℝ) - p)))
          (fun j ↦ ∫⁻ y in A j, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν)
          (fun e k ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) hA_term

/-- Pointwise domination of the truncated Riesz potential `rieszPotentialTrunc p R ν x` by the
sum over the `3^N` shifted dyadic grids of `dyadicRieszPotential e p (R / √N) ν x` plus
`fracMaxTrunc p R ν x` (`N ≥ 1`, `p < N`, `R > 0`). -/
theorem rieszPotentialTrunc_le_sum_dyadicRieszPotential_add_fracMaxTrunc {N : ℕ} [NeZero N]
    {p R : ℝ} (hpN : p < (N : ℝ)) (hR : 0 < R) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialTrunc p R ν x ≤
      ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
          ∑ e : Fin N → Fin 3, dyadicRieszPotential e p (R / Real.sqrt N) ν x +
        ENNReal.ofReal (1 + (8 * Real.sqrt N) ^ ((N : ℝ) - p)) * fracMaxTrunc p R ν x := by
  have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  set R_cut : ℝ := R / Real.sqrt N
  set S₀ : Set (EuclideanSpace ℝ (Fin N)) := {x}
  set S₁ : Set (EuclideanSpace ℝ (Fin N)) :=
    {y ∈ Metric.ball x R | 0 < dist x y ∧ dist x y < R_cut / 8}
  set S₂ : Set (EuclideanSpace ℝ (Fin N)) :=
    {y ∈ Metric.ball x R | R_cut / 8 ≤ dist x y}
  have hcov : Metric.ball x R ⊆ S₀ ∪ S₁ ∪ S₂ := fun y hy ↦ by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
    · exact Or.inl (Or.inl (Set.mem_singleton_iff.mpr (dist_eq_zero.mp h0.symm).symm))
    · by_cases hlt : dist x y < R_cut / 8
      · exact Or.inl (Or.inr ⟨hy, hpos, hlt⟩)
      · exact Or.inr ⟨hy, not_lt.mp hlt⟩
  have hsplit : rieszPotentialTrunc p R ν x ≤
      (∫⁻ y in S₀, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν) +
        (∫⁻ y in S₁, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν) +
          (∫⁻ y in S₂, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν) := by
    rw [rieszPotentialTrunc_def]
    calc ∫⁻ y in Metric.ball x R, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν
        ≤ ∫⁻ y in S₀ ∪ S₁ ∪ S₂, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν := lintegral_mono_set hcov
      _ ≤ (∫⁻ y in S₀ ∪ S₁, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν) +
            (∫⁻ y in S₂, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν) := lintegral_union_le _ _ _
      _ ≤ _ := add_le_add (lintegral_union_le _ _ _) le_rfl
  have hS₀ : ∫⁻ y in S₀, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν ≤ fracMaxTrunc p R ν x :=
    lintegral_singleton_enorm_sub_rpow_le_fracMaxTrunc hpN hR ν x
  have hS₁ : ∫⁻ y in S₁, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν ≤
      ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
        ∑ e : Fin N → Fin 3, dyadicRieszPotential e p R_cut ν x :=
    lintegral_inner_ball_le_sum_dyadicRiesz hpN ν x
  have hS₂ : ∫⁻ y in S₂, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν ≤
      ENNReal.ofReal ((8 * Real.sqrt N) ^ ((N : ℝ) - p)) * fracMaxTrunc p R ν x := by
    have hpt : ∀ y ∈ S₂, ‖x - y‖ₑ ^ (p - (N : ℝ)) ≤
        ENNReal.ofReal ((8 * Real.sqrt N) ^ ((N : ℝ) - p)) *
          ENNReal.ofReal (R ^ (p - (N : ℝ))) := fun y hy ↦ by
      have hdy : R_cut / 8 ≤ dist x y := hy.2
      have hrcut8 : 0 < R_cut / 8 := by positivity
      rw [← eDist_eq_eNorm_sub, edist_dist,
        ENNReal.ofReal_rpow_of_pos (hrcut8.trans_le hdy)]
      calc ENNReal.ofReal (dist x y ^ (p - (N : ℝ)))
          ≤ ENNReal.ofReal ((R_cut / 8) ^ (p - (N : ℝ))) :=
            ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos hrcut8 hdy (sub_nonpos.mpr hpN.le))
        _ = ENNReal.ofReal ((8 * Real.sqrt N) ^ ((N : ℝ) - p)) *
              ENNReal.ofReal (R ^ (p - (N : ℝ))) := by
            have hrc8_eq : R_cut / 8 = (8 * Real.sqrt N)⁻¹ * R := by
              simp only [R_cut]; ring
            rw [hrc8_eq, Real.mul_rpow (by positivity) hR.le,
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub,
              ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    calc ∫⁻ y in S₂, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν
        ≤ ∫⁻ _y in S₂, ENNReal.ofReal ((8 * Real.sqrt N) ^ ((N : ℝ) - p)) *
            ENNReal.ofReal (R ^ (p - (N : ℝ))) ∂ν := setLIntegral_mono' (by measurability) hpt
      _ = ENNReal.ofReal ((8 * Real.sqrt N) ^ ((N : ℝ) - p)) *
            (ENNReal.ofReal (R ^ (p - (N : ℝ))) * ν S₂) := by
          rw [setLIntegral_const, mul_assoc]
      _ ≤ ENNReal.ofReal ((8 * Real.sqrt N) ^ ((N : ℝ) - p)) *
            (ENNReal.ofReal (R ^ (p - (N : ℝ))) * ν (Metric.ball x R)) := by
          gcongr
          exact fun _ hy ↦ hy.1
      _ ≤ ENNReal.ofReal ((8 * Real.sqrt N) ^ ((N : ℝ) - p)) * fracMaxTrunc p R ν x := by
          gcongr
          exact le_iSup₂_of_le R ⟨hR, le_rfl⟩ le_rfl
  calc rieszPotentialTrunc p R ν x
      ≤ (∫⁻ y in S₀, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν) +
          (∫⁻ y in S₁, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν) +
          (∫⁻ y in S₂, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν) := hsplit
    _ ≤ fracMaxTrunc p R ν x +
          ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
            ∑ e : Fin N → Fin 3, dyadicRieszPotential e p R_cut ν x +
          ENNReal.ofReal ((8 * Real.sqrt N) ^ ((N : ℝ) - p)) * fracMaxTrunc p R ν x :=
        add_le_add (add_le_add hS₀ hS₁) hS₂
    _ = ENNReal.ofReal (8 ^ ((N : ℝ) - p)) *
            ∑ e : Fin N → Fin 3, dyadicRieszPotential e p R_cut ν x +
          ENNReal.ofReal (1 + (8 * Real.sqrt N) ^ ((N : ℝ) - p)) * fracMaxTrunc p R ν x := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
        ring

private lemma setLIntegral_Ioc_inv_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ r in Set.Ioc a b, (ENNReal.ofReal r)⁻¹ = ENNReal.ofReal (Real.log (b / a)) := by
  have hcongr : ∫⁻ r in Set.Ioc a b, (ENNReal.ofReal r)⁻¹ =
      ∫⁻ r in Set.Ioc a b, ENNReal.ofReal r⁻¹ :=
    setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦
      (ENNReal.ofReal_inv_of_pos (ha.trans hr.1)).symm
  have hint : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioc a b) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact intervalIntegral.intervalIntegrable_inv
      (fun r hr ↦ (ha.trans_le ((uIcc_of_le hab ▸ hr).1)).ne') continuousOn_id
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun r : ℝ ↦ r⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      using inv_nonneg.2 (ha.trans hr.1).le
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

private lemma setLIntegral_Ico_zpow_two_inv (k : ℤ) :
    ∫⁻ r in Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (ENNReal.ofReal r)⁻¹ =
      ENNReal.ofReal (Real.log 2) := by
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
    rw [zpow_add_one₀ two_ne_zero]; linarith
  rw [setLIntegral_congr Ico_ae_eq_Ioc, setLIntegral_Ioc_inv_eq_log hk hle,
    zpow_add_one₀ two_ne_zero, mul_div_cancel_left₀ _ hk.ne']

private lemma lintegral_Ioc_inner_le_sum_dyadicWolff {N : ℕ} {p R_cut : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    ∫⁻ r in Set.Ioc 0 (R_cut / 8), TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r ≤
      ENNReal.ofReal (Real.log 2 * (8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) *
        ∑ e : Fin N → Fin 3, dyadicWolffGridPotential e p R_cut ν x := by
  have hβ : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (sub_pos.mpr hp).le
  let J : Set ℤ := {j : ℤ | (2 : ℝ) ^ (j + 2) ≤ R_cut}
  have hcov : Set.Ioc 0 (R_cut / 8) ⊆
      ⋃ j : J, Set.Ico ((2 : ℝ) ^ (j.1 - 1)) ((2 : ℝ) ^ j.1) := fun r hr ↦ by
    obtain ⟨m, hm⟩ := exists_mem_Ico_zpow hr.1 one_lt_two
    refine Set.mem_iUnion.2 ⟨⟨m + 1, ?_⟩, by simpa using hm⟩
    simp only [J, Set.mem_ofPred_eq]
    rw [show (m + 1) + 2 = m + 3 by ring, zpow_add₀ two_ne_zero]
    norm_num; linarith [hm.1, show r ≤ R_cut / 8 from hr.2]
  have hIco_term : ∀ j : ℤ, (2 : ℝ) ^ (j + 2) ≤ R_cut →
      ∫⁻ r in Set.Ico ((2 : ℝ) ^ (j - 1)) ((2 : ℝ) ^ j),
          TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r ≤
        ENNReal.ofReal (Real.log 2 * (8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) *
          ∑ e : Fin N → Fin 3,
            (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
              ν (shiftedDyadicCube e (j + 2) (shiftedDyadicIndex e (j + 2) x))) ^
                (1 / (p - 1)) := by
    intro j _
    obtain ⟨e₀, m₀, hsub₀⟩ := exists_shiftedDyadicCube_ball_zpow_subset x j
    have hm₀ : m₀ = shiftedDyadicIndex e₀ (j + 2) x :=
      (mem_shiftedDyadicCube.1 (hsub₀ (Metric.mem_ball_self (zpow_pos two_pos j)))).symm
    rw [hm₀] at hsub₀
    have h2jm : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := zpow_pos two_pos (j - 1)
    have hpt : ∀ r ∈ Set.Ico ((2 : ℝ) ^ (j - 1)) ((2 : ℝ) ^ j),
        TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r ≤
          (ENNReal.ofReal ((8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) *
            (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
              ν (shiftedDyadicCube e₀ (j + 2) (shiftedDyadicIndex e₀ (j + 2) x))) ^
                (1 / (p - 1))) * (ENNReal.ofReal r)⁻¹ := fun r hr ↦ by
      rw [TauCeti.wolffIntegrand_def, div_eq_mul_inv, one_mul]
      gcongr
      have hpow_le : r ^ (p - (N : ℝ)) ≤
          8 ^ ((N : ℝ) - p) * ((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos h2jm hr.1 (sub_nonpos.mpr hpN.le)).trans_eq
          (zpow_sub_one_rpow_eq j)
      have hball_le : ν (Metric.ball x r) ≤
          ν (shiftedDyadicCube e₀ (j + 2) (shiftedDyadicIndex e₀ (j + 2) x)) :=
        measure_mono ((Metric.ball_subset_ball hr.2.le).trans hsub₀)
      calc (ν (Metric.ball x r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
          ≤ (ν (shiftedDyadicCube e₀ (j + 2) (shiftedDyadicIndex e₀ (j + 2) x)) *
              ENNReal.ofReal (8 ^ ((N : ℝ) - p) *
                ((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) :=
            ENNReal.rpow_le_rpow (mul_le_mul' hball_le (ENNReal.ofReal_le_ofReal hpow_le)) hβ
        _ = ENNReal.ofReal ((8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) *
              (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
                ν (shiftedDyadicCube e₀ (j + 2) (shiftedDyadicIndex e₀ (j + 2) x))) ^
                  (1 / (p - 1)) := by
            have hrpow : ENNReal.ofReal (8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1)) =
                ENNReal.ofReal ((8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) :=
              ENNReal.ofReal_rpow_of_pos (by positivity)
            rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc,
              mul_comm (ν _) (ENNReal.ofReal (8 ^ ((N : ℝ) - p))), mul_assoc,
              mul_comm (ν _) (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ)))),
              ENNReal.mul_rpow_of_nonneg _ _ hβ, hrpow]
    have hlog := setLIntegral_Ico_zpow_two_inv (j - 1)
    rw [sub_add_cancel] at hlog
    calc ∫⁻ r in Set.Ico ((2 : ℝ) ^ (j - 1)) ((2 : ℝ) ^ j),
            TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r
        ≤ ∫⁻ r in Set.Ico ((2 : ℝ) ^ (j - 1)) ((2 : ℝ) ^ j),
            (ENNReal.ofReal ((8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) *
              (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
                ν (shiftedDyadicCube e₀ (j + 2) (shiftedDyadicIndex e₀ (j + 2) x))) ^
                  (1 / (p - 1))) * (ENNReal.ofReal r)⁻¹ :=
          setLIntegral_mono' measurableSet_Ico hpt
      _ = (ENNReal.ofReal ((8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) *
            (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
              ν (shiftedDyadicCube e₀ (j + 2) (shiftedDyadicIndex e₀ (j + 2) x))) ^
                (1 / (p - 1))) * ENNReal.ofReal (Real.log 2) := by
          rw [lintegral_const_mul _ (by fun_prop), hlog]
      _ ≤ ENNReal.ofReal (Real.log 2 * (8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) *
            ∑ e : Fin N → Fin 3,
              (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
                ν (shiftedDyadicCube e (j + 2) (shiftedDyadicIndex e (j + 2) x))) ^
                  (1 / (p - 1)) := by
          rw [ENNReal.ofReal_mul (Real.log_nonneg one_le_two), mul_right_comm,
            mul_comm (ENNReal.ofReal ((8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))))
              (ENNReal.ofReal (Real.log 2))]
          gcongr
          exact Finset.single_le_sum (f := fun e : Fin N → Fin 3 ↦
            (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (p - (N : ℝ))) *
              ν (shiftedDyadicCube e (j + 2) (shiftedDyadicIndex e (j + 2) x))) ^
                (1 / (p - 1)))
            (fun _ _ ↦ zero_le) (Finset.mem_univ e₀)
  calc ∫⁻ r in Set.Ioc 0 (R_cut / 8), TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r
      ≤ ∫⁻ r in ⋃ j : J, Set.Ico ((2 : ℝ) ^ (j.1 - 1)) ((2 : ℝ) ^ j.1),
          TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r := lintegral_mono_set hcov
    _ ≤ ∑' j : J, ∫⁻ r in Set.Ico ((2 : ℝ) ^ (j.1 - 1)) ((2 : ℝ) ^ j.1),
          TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r := lintegral_iUnion_le _ _
    _ ≤ ENNReal.ofReal (Real.log 2 * (8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) *
          ∑ e : Fin N → Fin 3, dyadicWolffGridPotential e p R_cut ν x := by
        simp_rw [dyadicWolffGridPotential_def]
        exact tsum_subtype_le_mul_sum_tsum R_cut
          (ENNReal.ofReal (Real.log 2 * (8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))))
          (fun j ↦ ∫⁻ r in Set.Ico ((2 : ℝ) ^ (j - 1)) ((2 : ℝ) ^ j),
            TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r)
          (fun e k ↦ (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) ^ (1 / (p - 1))) hIco_term

/-- Pointwise domination of `TauCeti.truncatedWolffPotential ν 1 p N R x` by the sum over
the `3^N` shifted dyadic grids of `dyadicWolffGridPotential e p (R / √N) ν x` plus
`(fracMaxTrunc p R ν x)^(1/(p - 1))` (`N ≥ 1`, `1 < p < N`, `R > 0`). -/
theorem truncatedWolffPotential_le_sum_dyadicWolffGridPotential_add_fracMaxTrunc
    {N : ℕ} [NeZero N] {p R : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ)) (hR : 0 < R)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x ≤
      ENNReal.ofReal (Real.log 2 * (8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) *
          ∑ e : Fin N → Fin 3, dyadicWolffGridPotential e p (R / Real.sqrt N) ν x +
        ENNReal.ofReal (Real.log (8 * Real.sqrt N)) *
          fracMaxTrunc p R ν x ^ (1 / (p - 1)) := by
  have hN1 : (1 : ℝ) ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt
      (show (1 : ℝ) ≤ N by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N))
  have hNpos : (0 : ℝ) < Real.sqrt N := by linarith
  set R_cut : ℝ := R / Real.sqrt N
  set r₀ : ℝ := R_cut / 8
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le : r₀ ≤ R := by
    calc r₀ = R / (8 * Real.sqrt N) := by simp only [r₀, R_cut]; ring
      _ ≤ R / 1 := div_le_div_of_nonneg_left hR.le zero_lt_one (by linarith)
      _ = R := div_one R
  have hsplit : TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x =
      (∫⁻ r in Set.Ioc 0 r₀, TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r) +
        (∫⁻ r in Set.Ioc r₀ R, TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r) := by
    rw [TauCeti.truncatedWolffPotential_def, ← Set.Ioc_union_Ioc_eq_Ioc hr₀_pos.le hr₀_le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have houter : ∫⁻ r in Set.Ioc r₀ R, TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r ≤
      ENNReal.ofReal (Real.log (8 * Real.sqrt N)) * fracMaxTrunc p R ν x ^ (1 / (p - 1)) := by
    have hpt : ∀ r ∈ Set.Ioc r₀ R,
        TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r ≤
          fracMaxTrunc p R ν x ^ (1 / (p - 1)) * (ENNReal.ofReal r)⁻¹ := fun r hr ↦ by
      rw [TauCeti.wolffIntegrand_def, div_eq_mul_inv, one_mul]
      gcongr
      rw [mul_comm]
      exact le_iSup₂_of_le r ⟨hr₀_pos.trans hr.1, hr.2⟩ le_rfl
    calc ∫⁻ r in Set.Ioc r₀ R, TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r
        ≤ ∫⁻ r in Set.Ioc r₀ R,
            fracMaxTrunc p R ν x ^ (1 / (p - 1)) * (ENNReal.ofReal r)⁻¹ :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = fracMaxTrunc p R ν x ^ (1 / (p - 1)) * ∫⁻ r in Set.Ioc r₀ R, (ENNReal.ofReal r)⁻¹ :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (Real.log (8 * Real.sqrt N)) * fracMaxTrunc p R ν x ^ (1 / (p - 1)) := by
          rw [setLIntegral_Ioc_inv_eq_log hr₀_pos hr₀_le, mul_comm]
          congr 2
          simp only [r₀, R_cut]
          field_simp [hNpos.ne']
  rw [hsplit]
  exact add_le_add (lintegral_Ioc_inner_le_sum_dyadicWolff hp hpN ν x) houter

private lemma lintegral_measure_shiftedDyadicCube_eq_univ {N : ℕ} (e : Fin N → Fin 3) (k : ℤ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    (∫⁻ x, ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) ∂volume) =
      ENNReal.ofReal ((2 ^ k) ^ N) * ν Set.univ := by
  have hdecomp : (fun x : EuclideanSpace ℝ (Fin N) ↦
      ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) =
      fun x ↦ ∑' m : Fin N → ℤ,
        (shiftedDyadicCube e k m).indicator (fun _ ↦ ν (shiftedDyadicCube e k m)) x := by
    ext x; symm
    refine (tsum_eq_single (shiftedDyadicIndex e k x) fun m hm ↦
      indicator_of_notMem (fun hx ↦ hm (mem_shiftedDyadicCube.1 hx).symm) _).trans ?_
    exact indicator_of_mem (mem_shiftedDyadicCube_self e k x) _
  rw [hdecomp, lintegral_tsum fun m ↦ (measurable_const.indicator
    (measurableSet_shiftedDyadicCube e k m)).aemeasurable]
  have hind : ∀ m : Fin N → ℤ,
      (∫⁻ x, (shiftedDyadicCube e k m).indicator (fun _ ↦ ν (shiftedDyadicCube e k m)) x ∂volume) =
        ENNReal.ofReal ((2 ^ k) ^ N) * ν (shiftedDyadicCube e k m) := fun m ↦ by
    rw [lintegral_indicator (measurableSet_shiftedDyadicCube e k m), setLIntegral_const,
      volume_shiftedDyadicCube, mul_comm]
  simp_rw [hind, ENNReal.tsum_mul_left]
  have hdisj : Pairwise (Disjoint on fun m : Fin N → ℤ ↦ shiftedDyadicCube e k m) :=
    fun _ _ hne ↦ disjoint_shiftedDyadicCube.mpr hne
  have hunion : ⋃ m : Fin N → ℤ, shiftedDyadicCube e k m = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, mem_shiftedDyadicCube, Set.mem_univ, iff_true]
    exact ⟨shiftedDyadicIndex e k x, rfl⟩
  rw [← measure_iUnion hdisj fun m ↦ measurableSet_shiftedDyadicCube e k m, hunion]

/-- $L^1(dx)$ integrability bound for `dyadicRieszPotential e p R_cut ν` when `p > 0` and
`R_cut > 0`. -/
theorem lintegral_dyadicRieszPotential_le {N : ℕ} (e : Fin N → Fin 3) {p R_cut : ℝ} (hp : 0 < p)
    (hR : 0 < R_cut) (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    ∫⁻ x, dyadicRieszPotential e p R_cut ν x ∂volume ≤
      ENNReal.ofReal (R_cut ^ p / (1 - (2 : ℝ) ^ (-p))) * ν Set.univ := by
  have hterm : ∀ k : ℤ,
      (∫⁻ x, (if (2 : ℝ) ^ k ≤ R_cut then
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))
        else 0) ∂volume) =
        (if (2 : ℝ) ^ k ≤ R_cut then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) *
          ν Set.univ := fun k ↦ by
    by_cases hk : (2 : ℝ) ^ k ≤ R_cut
    · simp only [hk, ↓reduceIte]
      rw [lintegral_const_mul _ (measurable_measure_shiftedDyadicCube e k ν),
        lintegral_measure_shiftedDyadicCube_eq_univ,
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      congr 2
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
      rw [← Real.rpow_natCast ((2 : ℝ) ^ k) N, ← Real.rpow_add h2k]
      congr 1; ring
    · simp [hk]
  simp_rw [dyadicRieszPotential_def]
  rw [lintegral_tsum fun k ↦ (measurable_dyadicRieszTerm e p R_cut ν k).aemeasurable]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  gcongr
  obtain ⟨k₀, hk₀⟩ := exists_mem_Ico_zpow hR one_lt_two
  have hle_iff : ∀ k : ℤ, (2 : ℝ) ^ k ≤ R_cut ↔ k ≤ k₀ := fun k ↦
    ⟨fun hk ↦ by_contra fun hlt ↦ by
      have hpow : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ k :=
        zpow_le_zpow_right₀ one_le_two (not_le.mp hlt)
      linarith [hk₀.2],
     fun hk ↦ (zpow_le_zpow_right₀ one_le_two hk).trans hk₀.1⟩
  have hreidx : ∑' k : ℤ, (if (2 : ℝ) ^ k ≤ R_cut then
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) =
      ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ p * ((2 : ℝ) ^ (-p)) ^ n) := by
    simp_rw [hle_iff]
    let S : Set ℤ := {k : ℤ | k ≤ k₀}
    let φ : ℕ ≃ S :=
      { toFun := fun n ↦ ⟨k₀ - n, by simp [S]⟩
        invFun := fun k ↦ (k₀ - k.1).toNat
        left_inv := fun n ↦ by simp
        right_inv := fun k ↦ by ext; dsimp; have hk : k.1 ≤ k₀ := k.2; omega }
    have hind_eq : (fun k : ℤ ↦ if k ≤ k₀ then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) =
        S.indicator fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) := by
      ext k; simp [S, Set.indicator]
    rw [hind_eq, (tsum_subtype S fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ p)).symm, ← φ.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    congr 1
    rw [show (φ n).1 = k₀ - (n : ℤ) from rfl, zpow_sub₀ two_ne_zero, zpow_natCast, div_eq_mul_inv,
      Real.mul_rpow (zpow_nonneg zero_le_two k₀) (inv_nonneg.mpr (pow_nonneg zero_le_two n)),
      Real.inv_rpow (pow_nonneg zero_le_two n), ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ) p, Real.rpow_mul zero_le_two,
      Real.rpow_natCast, ← inv_pow, ← Real.rpow_neg zero_le_two]
  have hlt1 : (2 : ℝ) ^ (-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp)
  have hnn_term : ∀ n : ℕ, 0 ≤ ((2 : ℝ) ^ k₀) ^ p * ((2 : ℝ) ^ (-p)) ^ n :=
    fun _ ↦ by positivity
  have hgeom : Summable fun n : ℕ ↦ ((2 : ℝ) ^ k₀) ^ p * ((2 : ℝ) ^ (-p)) ^ n :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hlt1).mul_left _
  rw [hreidx, ← ENNReal.ofReal_tsum_of_nonneg hnn_term hgeom,
    tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hlt1,
    ← div_eq_mul_inv]
  refine ENNReal.ofReal_le_ofReal ?_
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hlt1.le)
  exact Real.rpow_le_rpow (zpow_nonneg zero_le_two k₀) hk₀.1 hp.le

/-- Finiteness of the $L^1(dx)$ integral of `dyadicRieszPotential e p R_cut ν` for any finite
measure `ν` (`p > 0`, `R_cut > 0`). -/
theorem lintegral_dyadicRieszPotential_lt_top {N : ℕ} (e : Fin N → Fin 3) {p R_cut : ℝ} (hp : 0 < p)
    (hR : 0 < R_cut) {ν : Measure (EuclideanSpace ℝ (Fin N))} (hν : ν Set.univ < ∞) :
    ∫⁻ x, dyadicRieszPotential e p R_cut ν x ∂volume < ∞ :=
  (lintegral_dyadicRieszPotential_le e hp hR ν).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν)

end Comparability

end TauCeti.PDE
