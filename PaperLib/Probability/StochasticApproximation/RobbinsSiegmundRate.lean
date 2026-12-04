module

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial Convergence Rates for Robbins–Siegmund Almost-Supermartingales

This module develops polynomial almost-sure convergence rate bounds for nonnegative
Robbins–Siegmund almost-supermartingales driven by multiplicative dissipation `D_n = α_n V_n`,
following Karandikar and Vidyasagar (2024, Theorem 5.2):

1. **Eventwise and global polynomial rate theorems**
   (`MeasureTheory.IsAlmostSupermartingale.ae_tendsto_rpow_mul_zero_on_event`,
   `MeasureTheory.IsAlmostSupermartingale.ae_tendsto_rpow_mul_zero`): if
   `(V, β, (fun n ω ↦ α n ω * V n ω), ξ)` is a Robbins–Siegmund almost-supermartingale quadruple
   on a finite measure space, `η ∈ (0, 1)`, and `T ≥ 1` satisfies `η * n⁻¹ ≤ α n ω` almost surely
   for all `n ≥ T`, then for almost every `ω` with `∑_{n=0}^∞ β_n(ω) < ∞`,
   `∑_{n=0}^∞ (n + 1)^η ξ_n(ω) < ∞`, and `∑_{k=0}^∞ (α_{k+T}(ω) - η (k + T)⁻¹) = +∞`, we have
   `n^η V_n(ω) → 0` as `n → ∞`.
2. **Examples and weighted-summability sharpness counterexample**
   (`MeasureTheory.exists_nontrivial_isAlmostSupermartingale_rate_zero`,
   `MeasureTheory.exists_isAlmostSupermartingale_not_rate_of_non_summable_weight`): an explicit
   process `V_n(ω) = (if ω then 2 else 1) / (n + 1)` achieving `n^η V_n(ω) → 0` for every
   `η ∈ (0, 1)` on the fair-coin probability space over `Bool`, together with a counterexample
   showing that `∑ (n + 1)^η ξ_n < ∞` cannot be weakened to `∑ ξ_n < ∞`.

## Main declarations

* `MeasureTheory.IsAlmostSupermartingale.ae_tendsto_rpow_mul_zero_on_event`,
  `MeasureTheory.IsAlmostSupermartingale.ae_tendsto_rpow_mul_zero`: eventwise and global
  almost-sure `o(n^{-η})` polynomial rate theorems for Robbins–Siegmund almost-supermartingales.
* `MeasureTheory.exists_nontrivial_isAlmostSupermartingale_rate_zero`,
  `MeasureTheory.exists_isAlmostSupermartingale_not_rate_of_non_summable_weight`: explicit
  rate example and weighted-noise sharpness counterexample on `Bool`.
-/

public section

open Filter Set
open scoped ENNReal Topology MeasureTheory

namespace MeasureTheory

/-! ### Polynomial convergence rate for Robbins–Siegmund almost-supermartingales -/

section PolynomialRate

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {V β α ξ : ℕ → Ω → ℝ}

private lemma rpow_add_two_le_mul_add_one_add_div {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (t : ℕ) :
    ((t : ℝ) + 2) ^ η ≤ ((t : ℝ) + 1) ^ η * (1 + η / ((t : ℝ) + 1)) := by
  have ht1 : 0 < (t : ℝ) + 1 := by positivity
  have ht2 : (t : ℝ) + 2 = ((t : ℝ) + 1) * (1 + 1 / ((t : ℝ) + 1)) := by
    field_simp [ht1.ne']; ring
  have hbernoulli : (1 + 1 / ((t : ℝ) + 1)) ^ η ≤ 1 + η / ((t : ℝ) + 1) := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hη0 (sub_nonneg.mpr hη1)
      (by positivity : 0 ≤ 1 + 1 / ((t : ℝ) + 1)) zero_le_one (add_sub_cancel η 1)
    rw [Real.one_rpow, mul_one] at hgm
    linarith [show η * (1 + 1 / ((t : ℝ) + 1)) + (1 - η) * 1 = 1 + η / ((t : ℝ) + 1) by ring]
  rw [ht2, Real.mul_rpow ht1.le (by positivity)]
  exact mul_le_mul_of_nonneg_left hbernoulli (Real.rpow_nonneg ht1.le η)

private lemma rpow_add_two_le_two_mul_rpow_add_one {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (t : ℕ) :
    ((t : ℝ) + 2) ^ η ≤ 2 * ((t : ℝ) + 1) ^ η := by
  have ht1 : 0 < (t : ℝ) + 1 := by positivity
  have hdiv : η / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one ht1]
    linarith [Nat.cast_nonneg (α := ℝ) t]
  calc ((t : ℝ) + 2) ^ η
      ≤ ((t : ℝ) + 1) ^ η * (1 + η / ((t : ℝ) + 1)) :=
          rpow_add_two_le_mul_add_one_add_div hη0 hη1 t
    _ ≤ ((t : ℝ) + 1) ^ η * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht1.le η)
    _ = 2 * ((t : ℝ) + 1) ^ η := by ring

private lemma rpow_add_two_mul_one_add_sub_le
    {η b a v : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hb0 : 0 ≤ b) (hv0 : 0 ≤ v)
    {t : ℕ} (ht1 : 1 ≤ t) (ha_ge : η * (t : ℝ)⁻¹ ≤ a) :
    ((t : ℝ) + 2) ^ η * ((1 + b) * v - a * v) ≤
      ((t : ℝ) + 1) ^ η *
        ((1 + 2 * b) * v - (a - η * (t : ℝ)⁻¹) * v) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.succ_le_iff.mp ht1)
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h_rpow_pos : 0 < ((t : ℝ) + 1) ^ η := Real.rpow_pos_of_pos ht1_pos η
  have h_div_le : η / ((t : ℝ) + 1) ≤ η * (t : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ht_pos (by linarith)) hη0.le
  have h_step : ((t : ℝ) + 2) ^ η ≤ ((t : ℝ) + 1) ^ η * (1 + η * (t : ℝ)⁻¹) :=
    (rpow_add_two_le_mul_add_one_add_div hη0.le hη1 t).trans
      (mul_le_mul_of_nonneg_left (by linarith) h_rpow_pos.le)
  have h_two : ((t : ℝ) + 2) ^ η ≤ 2 * ((t : ℝ) + 1) ^ η :=
    rpow_add_two_le_two_mul_rpow_add_one hη0.le hη1 t
  have ha0 : 0 ≤ a := (mul_nonneg hη0.le (inv_nonneg.mpr ht_pos.le)).trans ha_ge
  have h_prod_le : (1 + η * (t : ℝ)⁻¹) * (1 - a) ≤ 1 - (a - η * (t : ℝ)⁻¹) := by
    nlinarith [mul_nonneg (mul_nonneg hη0.le (inv_nonneg.mpr ht_pos.le)) ha0]
  have h_split : (1 + b) * v - a * v = (1 - a) * v + b * v := by ring
  rw [h_split, mul_add]
  have h_term2 : ((t : ℝ) + 2) ^ η * (b * v) ≤ ((t : ℝ) + 1) ^ η * (2 * b * v) := by
    calc ((t : ℝ) + 2) ^ η * (b * v)
        ≤ (2 * ((t : ℝ) + 1) ^ η) * (b * v) :=
            mul_le_mul_of_nonneg_right h_two (mul_nonneg hb0 hv0)
      _ = ((t : ℝ) + 1) ^ η * (2 * b * v) := by ring
  have h_rhs_split :
      ((t : ℝ) + 1) ^ η * ((1 + 2 * b) * v - (a - η * (t : ℝ)⁻¹) * v) =
        ((t : ℝ) + 1) ^ η * ((1 - (a - η * (t : ℝ)⁻¹)) * v) +
          ((t : ℝ) + 1) ^ η * (2 * b * v) := by ring
  rcases le_total 0 (1 - a) with h1a_nn | h1a_neg
  · have h_term1 : ((t : ℝ) + 2) ^ η * ((1 - a) * v) ≤
        ((t : ℝ) + 1) ^ η * ((1 - (a - η * (t : ℝ)⁻¹)) * v) := by
      calc ((t : ℝ) + 2) ^ η * ((1 - a) * v)
          ≤ (((t : ℝ) + 1) ^ η * (1 + η * (t : ℝ)⁻¹)) * ((1 - a) * v) :=
              mul_le_mul_of_nonneg_right h_step (mul_nonneg h1a_nn hv0)
        _ = ((t : ℝ) + 1) ^ η * (((1 + η * (t : ℝ)⁻¹) * (1 - a)) * v) := by ring
        _ ≤ ((t : ℝ) + 1) ^ η * ((1 - (a - η * (t : ℝ)⁻¹)) * v) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h_prod_le hv0) h_rpow_pos.le
    linarith
  · have h_rpow_mono : ((t : ℝ) + 1) ^ η ≤ ((t : ℝ) + 2) ^ η :=
      Real.rpow_le_rpow ht1_pos.le (by linarith) hη0.le
    have h_term1 : ((t : ℝ) + 2) ^ η * ((1 - a) * v) ≤
        ((t : ℝ) + 1) ^ η * ((1 - (a - η * (t : ℝ)⁻¹)) * v) := by
      calc ((t : ℝ) + 2) ^ η * ((1 - a) * v)
          ≤ ((t : ℝ) + 1) ^ η * ((1 - a) * v) :=
              mul_le_mul_of_nonpos_right h_rpow_mono (mul_nonpos_of_nonpos_of_nonneg h1a_neg hv0)
        _ ≤ ((t : ℝ) + 1) ^ η * ((1 - (a - η * (t : ℝ)⁻¹)) * v) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (by linarith [mul_nonneg hη0.le (inv_nonneg.mpr ht_pos.le)]) hv0)
                h_rpow_pos.le
    linarith

private def shiftFiltration (ℱ : Filtration ℕ mΩ) (T : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (k + T)
  mono' _ _ hmn := ℱ.mono (Nat.add_le_add_right hmn T)
  le' k := ℱ.le (k + T)

private lemma isAlmostSupermartingale_rescaled_shift
    (h : IsAlmostSupermartingale V β (fun n ω ↦ α n ω * V n ω) ξ ℱ μ)
    (hα_adp : StronglyAdapted ℱ α)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {T : ℕ} (hT : 1 ≤ T)
    (hα_ge : ∀ n ≥ T, ∀ᵐ ω ∂μ, η * (n : ℝ)⁻¹ ≤ α n ω) :
    IsAlmostSupermartingale
      (fun k ω ↦ ((k + T : ℕ) + 1 : ℝ) ^ η * V (k + T) ω)
      (fun k ω ↦ 2 * β (k + T) ω)
      (fun k ω ↦ max (α (k + T) ω - η * (k + T : ℝ)⁻¹) 0 *
        (((k + T : ℕ) + 1 : ℝ) ^ η * V (k + T) ω))
      (fun k ω ↦ ((k + T : ℕ) + 2 : ℝ) ^ η * ξ (k + T) ω)
      (shiftFiltration ℱ T) μ := by
  rw [isAlmostSupermartingale_iff]
  refine ⟨fun k ↦ stronglyMeasurable_const.mul (h.stronglyAdapted_V (k + T)),
    fun k ↦ stronglyMeasurable_const.mul (h.stronglyAdapted_β (k + T)),
    fun k ↦ ?_,
    fun k ↦ stronglyMeasurable_const.mul (h.stronglyAdapted_ξ (k + T)),
    fun k ↦ (h.integrable_V (k + T)).const_mul _,
    fun k ↦ ?_,
    fun k ↦ ?_,
    fun k ↦ ?_,
    fun k ↦ ?_,
    fun k ↦ ?_⟩
  · have hsub : StronglyMeasurable[ℱ (k + T)]
        (fun ω ↦ α (k + T) ω - η * (k + T : ℝ)⁻¹) :=
      (hα_adp (k + T)).sub stronglyMeasurable_const
    have hmax : StronglyMeasurable[ℱ (k + T)]
        (fun ω ↦ max (α (k + T) ω - η * (k + T : ℝ)⁻¹) 0) :=
      @StronglyMeasurable.sup _ _ _ _ (ℱ (k + T)) _ _ _ hsub stronglyMeasurable_const
    exact hmax.mul (stronglyMeasurable_const.mul (h.stronglyAdapted_V (k + T)))
  · filter_upwards [h.ae_nonneg_V (k + T)] with ω hV
    exact mul_nonneg (Real.rpow_nonneg (by positivity) η) hV
  · filter_upwards [h.ae_nonneg_β (k + T)] with ω hβ
    exact mul_nonneg zero_le_two hβ
  · filter_upwards [h.ae_nonneg_V (k + T)] with ω hV
    exact mul_nonneg (le_max_right _ _) (mul_nonneg (Real.rpow_nonneg (by positivity) η) hV)
  · filter_upwards [h.ae_nonneg_ξ (k + T)] with ω hξ
    exact mul_nonneg (Real.rpow_nonneg (by positivity) η) hξ
  · have hpull : μ[fun ω ↦ ((k + T : ℕ) + 2 : ℝ) ^ η * V (k + T + 1) ω | ℱ (k + T)] =ᵐ[μ]
        fun ω ↦ ((k + T : ℕ) + 2 : ℝ) ^ η * μ[V (k + T + 1) | ℱ (k + T)] ω := by
      rw [show (fun ω ↦ ((k + T : ℕ) + 2 : ℝ) ^ η * V (k + T + 1) ω) =
        (((k + T : ℕ) + 2 : ℝ) ^ η) • V (k + T + 1) by ext; simp [smul_eq_mul]]
      filter_upwards [condExp_smul (((k + T : ℕ) + 2 : ℝ) ^ η) (V (k + T + 1)) (ℱ (k + T))] with ω h
      simpa [smul_eq_mul] using h
    have hscale_eq : ((k + 1 + T : ℕ) + 1 : ℝ) ^ η = ((k + T : ℕ) + 2 : ℝ) ^ η := by
      congr 1; push_cast; ring
    change μ[fun ω ↦ ((k + 1 + T : ℕ) + 1 : ℝ) ^ η * V (k + 1 + T) ω | ℱ (k + T)] ≤ᵐ[μ] _
    have hV_eq : (fun ω ↦ ((k + 1 + T : ℕ) + 1 : ℝ) ^ η * V (k + 1 + T) ω) =
        fun ω ↦ ((k + T : ℕ) + 2 : ℝ) ^ η * V (k + T + 1) ω := by
      ext ω
      rw [hscale_eq, show k + 1 + T = k + T + 1 by omega]
    rw [hV_eq]
    filter_upwards [hpull, h.condExp_le (k + T), h.ae_nonneg_β (k + T),
      h.ae_nonneg_V (k + T), hα_ge (k + T) (Nat.le_add_left T k)] with ω hp hcond hβ hV hα
    rw [hp]
    have hpos2 : 0 ≤ ((k + T : ℕ) + 2 : ℝ) ^ η := Real.rpow_nonneg (by positivity) η
    have h1 := mul_le_mul_of_nonneg_left hcond hpos2
    have h2 := rpow_add_two_mul_one_add_sub_le hη0 hη1 hβ hV
      (hT.trans (Nat.le_add_left T k)) hα
    push_cast at hpos2 h1 h2 hα ⊢
    have hmax_eq : max (α (k + T) ω - η * ((k : ℝ) + T)⁻¹) 0 =
        α (k + T) ω - η * ((k : ℝ) + T)⁻¹ :=
      max_eq_left (sub_nonneg.mpr hα)
    rw [hmax_eq]
    linarith [show (((k : ℝ) + T) + 2) ^ η *
      ((1 + β (k + T) ω) * V (k + T) ω - α (k + T) ω * V (k + T) ω + ξ (k + T) ω) =
      (((k : ℝ) + T) + 2) ^ η *
        ((1 + β (k + T) ω) * V (k + T) ω - α (k + T) ω * V (k + T) ω) +
      (((k : ℝ) + T) + 2) ^ η * ξ (k + T) ω by ring]

/-- **Polynomial convergence rate for Robbins–Siegmund almost-supermartingales (eventwise form)**:
for a Robbins–Siegmund quadruple `(V, β, (fun n ω ↦ α n ω * V n ω), ξ)` on a finite measure space
with strongly adapted `α`, `η ∈ (0, 1)`, and a threshold `T ≥ 1` such that `η * n⁻¹ ≤ α n ω`
holds `μ`-almost surely for every `n ≥ T`, for `μ`-almost every `ω`, if `∑ n, β n ω < ∞`,
`∑ n, (n + 1)^η * ξ n ω < ∞`, and `∑ k, (α (k + T) ω - η * (k + T)⁻¹) = +∞`, then
`n^η * V n ω → 0` as `n → ∞`. -/
theorem IsAlmostSupermartingale.ae_tendsto_rpow_mul_zero_on_event [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β (fun n ω ↦ α n ω * V n ω) ξ ℱ μ)
    (hα_adp : StronglyAdapted ℱ α)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {T : ℕ} (hT : 1 ≤ T)
    (hα_ge : ∀ n ≥ T, ∀ᵐ ω ∂μ, η * (n : ℝ)⁻¹ ≤ α n ω) :
    ∀ᵐ ω ∂μ,
      Summable (fun n : ℕ ↦ β n ω) →
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ η * ξ n ω) →
      ¬ Summable (fun k : ℕ ↦ α (k + T) ω - η * (k + T : ℝ)⁻¹) →
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ η * V n ω) atTop (𝓝 0) := by
  have hshift := isAlmostSupermartingale_rescaled_shift h hα_adp hη0 hη1.le hT hα_ge
  have hrs := IsAlmostSupermartingale.ae_summable_and_exists_tendsto_on_event hshift
  filter_upwards [hrs, ae_all_iff.mpr h.ae_nonneg_V, ae_all_iff.mpr h.ae_nonneg_ξ,
    ae_all_iff.mpr fun k ↦ hα_ge (k + T) (Nat.le_add_left T k)] with ω hω hV hξ hα hβ_sum hξ_sum
    hα_div
  have hβ_shift : Summable (fun k : ℕ ↦ 2 * β (k + T) ω) :=
    ((summable_nat_add_iff T).mpr hβ_sum).mul_left 2
  have hξ_shift : Summable (fun k : ℕ ↦ ((k + T : ℕ) + 2 : ℝ) ^ η * ξ (k + T) ω) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) η) (hξ (k + T)))
      (fun k ↦ ?_) (((summable_nat_add_iff T).mpr hξ_sum).mul_left 2)
    have h2 := rpow_add_two_le_two_mul_rpow_add_one hη0.le hη1.le (k + T)
    calc ((k + T : ℕ) + 2 : ℝ) ^ η * ξ (k + T) ω
        ≤ (2 * ((k + T : ℕ) + 1 : ℝ) ^ η) * ξ (k + T) ω :=
            mul_le_mul_of_nonneg_right h2 (hξ (k + T))
      _ = 2 * (((k + T : ℕ) + 1 : ℝ) ^ η * ξ (k + T) ω) := by ring
  obtain ⟨hD_sum, v, hv_nn, hv_lim⟩ := hω hβ_shift hξ_shift
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
    obtain ⟨K, hK⟩ := (hv_lim.eventually (lt_mem_nhds (half_lt_self hv_pos))).exists_forall_of_atTop
    have hα' (i : ℕ) : η * ((i : ℝ) + T)⁻¹ ≤ α (i + T) ω := by
      simpa only [Nat.cast_add] using hα i
    have h_tail : Summable (fun j : ℕ ↦
        (v / 2) * (α (j + K + T) ω - η * ((j + K : ℕ) + T : ℝ)⁻¹)) := by
      refine Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (half_pos hv_pos).le (sub_nonneg.mpr (hα' (j + K))))
        (fun j ↦ ?_) ((summable_nat_add_iff K).mpr hD_sum)
      have hmax : max (α (j + K + T) ω - η * ((j + K : ℕ) + T : ℝ)⁻¹) 0 =
          α (j + K + T) ω - η * ((j + K : ℕ) + T : ℝ)⁻¹ :=
        max_eq_left (sub_nonneg.mpr (hα' (j + K)))
      rw [hmax, mul_comm (v / 2)]
      exact mul_le_mul_of_nonneg_left (hK (j + K) (Nat.le_add_left K j)).le
        (sub_nonneg.mpr (hα' (j + K)))
    have h_shift_sum : Summable (fun j : ℕ ↦
        α (j + K + T) ω - η * ((j + K : ℕ) + T : ℝ)⁻¹) :=
      (summable_mul_left_iff (half_pos hv_pos).ne').mp h_tail
    have h_full_sum : Summable (fun k : ℕ ↦ α (k + T) ω - η * (k + T : ℝ)⁻¹) :=
      (summable_nat_add_iff K).mp <| by
        simpa only [Nat.add_assoc, Nat.cast_add, add_assoc] using h_shift_sum
    exact hα_div h_full_sum
  rw [hv_zero] at hv_lim
  have h_all : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ η * V n ω) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat T).mp <| by
      simpa only [Nat.cast_add] using hv_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_all
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) η) (hV n))
    (fun n ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) hη0.le) (hV n))

/-- **Polynomial convergence rate for Robbins–Siegmund almost-supermartingales (global almost-sure
form)**: if `(V, β, (fun n ω ↦ α n ω * V n ω), ξ)` is a Robbins–Siegmund quadruple on a finite
measure space with strongly adapted `α`, `η ∈ (0, 1)`, a threshold `T ≥ 1` such that
`η * n⁻¹ ≤ α n ω` almost surely for all `n ≥ T`, `∑ n, β n ω < ∞` almost surely,
`∑ n, (n + 1)^η * ξ n ω < ∞` almost surely, and `∑ k, (α (k + T) ω - η * (k + T)⁻¹) = +∞`
almost surely, then `n^η * V n ω → 0` almost surely. -/
theorem IsAlmostSupermartingale.ae_tendsto_rpow_mul_zero [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β (fun n ω ↦ α n ω * V n ω) ξ ℱ μ)
    (hα_adp : StronglyAdapted ℱ α)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {T : ℕ} (hT : 1 ≤ T)
    (hα_ge : ∀ n ≥ T, ∀ᵐ ω ∂μ, η * (n : ℝ)⁻¹ ≤ α n ω)
    (hβ : ∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦ β n ω))
    (hξ : ∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ η * ξ n ω))
    (hα_div : ∀ᵐ ω ∂μ, ¬ Summable (fun k : ℕ ↦ α (k + T) ω - η * (k + T : ℝ)⁻¹)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ η * V n ω) atTop (𝓝 0) := by
  filter_upwards [h.ae_tendsto_rpow_mul_zero_on_event hα_adp hη0 hη1 hT hα_ge,
    hβ, hξ, hα_div] with ω hω hβω hξω hαω
  exact hω hβω hξω hαω

end PolynomialRate

/-! ### Examples and weighted-noise sharpness counterexample -/

section Witnesses

private noncomputable def fairCoinRateMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance isProbabilityMeasure_fairCoinRateMeasure :
    IsProbabilityMeasure fairCoinRateMeasure := by
  constructor
  simp only [fairCoinRateMeasure, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma bool_stronglyMeasurable (f : Bool → ℝ) :
    StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f :=
  (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable

/-- Explicit example on the fair-coin probability space over `Bool`: the harmonic-decay process
`V n ω = (if ω then 2 else 1) / (n + 1)` with `α n ω = (n + 2)⁻¹`, `β = 0`, and `ξ = 0` forms a
non-constant Robbins–Siegmund quadruple satisfying `n^η * V n ω → 0` for every `η ∈ (0, 1)`. -/
theorem exists_nontrivial_isAlmostSupermartingale_rate_zero :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (V β α ξ : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      IsAlmostSupermartingale V β (fun n ω ↦ α n ω * V n ω) ξ ℱ μ ∧
      V 0 true ≠ V 0 false ∧
      ∀ η ∈ Ioo (0 : ℝ) 1, ∀ ω : Bool,
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ η * V n ω) atTop (𝓝 0) := by
  let V : ℕ → Bool → ℝ := fun n ω ↦ (if ω then (2 : ℝ) else 1) / ((n : ℝ) + 1)
  let α : ℕ → Bool → ℝ := fun n _ ↦ ((n : ℝ) + 2)⁻¹
  refine ⟨fairCoinRateMeasure, Filtration.const ℕ ⊤ le_rfl, V, 0, α, 0, inferInstance,
    isAlmostSupermartingale_iff.mpr
      ⟨fun _ ↦ bool_stronglyMeasurable _, fun _ ↦ bool_stronglyMeasurable _,
        fun _ ↦ bool_stronglyMeasurable _, fun _ ↦ bool_stronglyMeasurable _,
        fun _ ↦ Integrable.of_finite,
        fun _ ↦ ae_of_all _ fun ω ↦ by dsimp [V]; cases ω <;> positivity,
        fun _ ↦ EventuallyLE.rfl,
        fun _ ↦ ae_of_all _ fun ω ↦ by dsimp [V, α]; cases ω <;> positivity,
        fun _ ↦ EventuallyLE.rfl, fun n ↦ ?_⟩,
    by simp [V], fun η ⟨hη0, hη1⟩ ω ↦ ?_⟩
  · rw [condExp_of_stronglyMeasurable ((Filtration.const ℕ ⊤ le_rfl).le n)
      (bool_stronglyMeasurable _) Integrable.of_finite]
    refine ae_of_all _ fun ω ↦ le_of_eq ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    dsimp [V, α]
    push_cast
    field_simp [hn1, hn2]
    ring
  · have h_rpow_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (η - 1)) atTop (𝓝 0) := by
      have h_eq : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (η - 1)) =
          fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 - η)) := by
        ext n; congr 1; ring
      rw [h_eq]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hη1)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h_squeeze : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ η / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rpow_zero
        (fun n ↦ div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) η) (by positivity))
        (fun n ↦ ?_)
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      calc (n : ℝ) ^ η / ((n : ℝ) + 1)
          ≤ ((n : ℝ) + 1) ^ η / ((n : ℝ) + 1) :=
              div_le_div_of_nonneg_right
                (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) hη0.le) hn1.le
        _ = ((n : ℝ) + 1) ^ (η - 1) := by
              rw [Real.rpow_sub hn1, Real.rpow_one]
    have h_eq : (fun n : ℕ ↦ (n : ℝ) ^ η * V n ω) =
        fun n : ℕ ↦ (if ω then (2 : ℝ) else 1) * ((n : ℝ) ^ η / ((n : ℝ) + 1)) := by
      ext n; dsimp [V]; ring
    rw [h_eq]
    simpa only [mul_zero] using h_squeeze.const_mul (if ω then (2 : ℝ) else 1)

/-- Sharpness counterexample for the weighted-noise summability condition on `Bool`: with
`V n ω = (n + 1) ^ (-1 / 2)`, `α n ω = (n + 2)⁻¹`, `β = 0`, and
`ξ n ω = V (n + 1) ω - (1 - α n ω) * V n ω`, `(V, β, α * V, ξ)` is a Robbins–Siegmund quadruple
with `∑ n, ξ n ω < ∞`, yet for `η = 3 / 4` the weighted series `∑ n, (n + 1)^η * ξ n ω` diverges
and `n ^ (3 / 4) * V n ω → +∞` rather than `0`. -/
theorem exists_isAlmostSupermartingale_not_rate_of_non_summable_weight :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (V β α ξ : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      IsAlmostSupermartingale V β (fun n ω ↦ α n ω * V n ω) ξ ℱ μ ∧
      (∀ ω : Bool, Summable (fun n : ℕ ↦ ξ n ω)) ∧
      (∀ ω : Bool, ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (3 / 4 : ℝ) * ξ n ω)) ∧
      ∀ ω : Bool, ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ) * V n ω) atTop (𝓝 0) := by
  let V : ℕ → Bool → ℝ := fun n _ ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  let α : ℕ → Bool → ℝ := fun n _ ↦ ((n : ℝ) + 2)⁻¹
  let ξ : ℕ → Bool → ℝ := fun n _ ↦
    ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - (1 - ((n : ℝ) + 2)⁻¹) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  have hξ_nonneg : ∀ n : ℕ, 0 ≤ ξ n false := fun n ↦ by
    have hu : 0 < (n : ℝ) + 1 := by positivity
    have hv : 0 < (n : ℝ) + 2 := by positivity
    have h1 : 1 - ((n : ℝ) + 2)⁻¹ = ((n : ℝ) + 1) * ((n : ℝ) + 2)⁻¹ := by
      field_simp [hv.ne']; ring
    have hpow : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hu.le (by norm_num : (1 : ℝ) + -(1 / 2 : ℝ) ≠ 0)]
      norm_num
    dsimp [ξ]
    rw [h1, show ((n : ℝ) + 1) * ((n : ℝ) + 2)⁻¹ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) =
      (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) * ((n : ℝ) + 2)⁻¹ by ring, hpow]
    have h_step : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have h_le : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ ((n : ℝ) + 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hu.le (by linarith) (by norm_num)
      calc ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ))
          ≤ ((n : ℝ) + 2) ^ (1 / 2 : ℝ) * ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right h_le (Real.rpow_nonneg hv.le _)
        _ = ((n : ℝ) + 2) ^ ((1 / 2 : ℝ) + -(1 / 2 : ℝ)) :=
              (Real.rpow_add hv _ _).symm
        _ = 1 := by norm_num
    have h_pos : 0 < ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hv _
    have h_mul := mul_le_mul_of_nonneg_right h_step h_pos.le
    rw [one_mul, mul_assoc, ← Real.rpow_add hv] at h_mul
    norm_num at h_mul
    rw [Real.rpow_neg_one] at h_mul
    linarith
  have hξ_sum : ∀ ω : Bool, Summable (fun n : ℕ ↦ ξ n ω) := fun ω ↦ by
    have h_base : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
      have h_p : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
      refine ((summable_nat_add_iff 1).mpr h_p).congr fun n ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
    refine Summable.of_nonneg_of_le
      (fun n ↦ by cases ω <;> exact hξ_nonneg n) (fun n ↦ ?_) h_base
    have hu : 0 < (n : ℝ) + 1 := by positivity
    have hv : 0 < (n : ℝ) + 2 := by positivity
    have h_mono : ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hu (by linarith) (by norm_num)
    have h_inv : ((n : ℝ) + 2)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := inv_anti₀ hu (by linarith)
    have h_eq : ξ n ω = ξ n false := by cases ω <;> rfl
    rw [h_eq]
    dsimp [ξ]
    calc ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ)) -
            (1 - ((n : ℝ) + 2)⁻¹) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
        ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) -
            (1 - ((n : ℝ) + 2)⁻¹) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by linarith
      _ = ((n : ℝ) + 2)⁻¹ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h_inv (Real.rpow_nonneg hu.le _)
      _ = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hu]
            norm_num
  have h_not_tendsto : ∀ ω : Bool,
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ) * V n ω) atTop (𝓝 0) := by
    intro ω hlim
    have h_top : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ))
        atTop atTop :=
      Tendsto.const_mul_atTop (Real.rpow_pos_of_pos two_pos _)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    have h_le_ev : ∀ᶠ n : ℕ in atTop,
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) ≤
          (n : ℝ) ^ (3 / 4 : ℝ) * V n ω := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
      have h_v : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ V n ω := by
        dsimp [V]
        rw [← Real.mul_rpow two_pos.le hn.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]) (by norm_num)
      calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
          = (n : ℝ) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
              rw [mul_left_comm, ← Real.rpow_add hn]
              norm_num
        _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * V n ω :=
              mul_le_mul_of_nonneg_left h_v (Real.rpow_nonneg hn.le _)
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_mono' atTop h_le_ev h_top) 0 hlim
  have h_rs : IsAlmostSupermartingale V 0 (fun n ω ↦ α n ω * V n ω) ξ
      (Filtration.const ℕ ⊤ le_rfl) fairCoinRateMeasure := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨fun _ ↦ bool_stronglyMeasurable _, fun _ ↦ bool_stronglyMeasurable _,
      fun _ ↦ bool_stronglyMeasurable _, fun _ ↦ bool_stronglyMeasurable _,
      fun _ ↦ Integrable.of_finite,
      fun _ ↦ ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _,
      fun _ ↦ EventuallyLE.rfl,
      fun _ ↦ ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _),
      fun _ ↦ ae_of_all _ fun ω ↦ by cases ω <;> exact hξ_nonneg _, fun n ↦ ?_⟩
    rw [condExp_of_stronglyMeasurable ((Filtration.const ℕ ⊤ le_rfl).le n)
      (bool_stronglyMeasurable _) Integrable.of_finite]
    refine ae_of_all _ fun _ ↦ le_of_eq ?_
    dsimp [V, α, ξ]
    push_cast
    ring_nf
  refine ⟨fairCoinRateMeasure, Filtration.const ℕ ⊤ le_rfl, V, 0, α, ξ, inferInstance, h_rs,
    hξ_sum, fun ω h_wsum ↦ ?_, h_not_tendsto⟩
  have h_not_div : ¬ Summable (fun k : ℕ ↦ α (k + 6) ω - (3 / 4 : ℝ) * (k + 6 : ℝ)⁻¹) := by
    have h_p : ¬ Summable (fun k : ℕ ↦ (1 / 8 : ℝ) * ((k : ℝ) + 8)⁻¹) := by
      rw [summable_mul_left_iff (by norm_num : (1 / 8 : ℝ) ≠ 0)]
      intro hsum
      have h_harm : Summable (fun k : ℕ ↦ ((k : ℝ))⁻¹) :=
        (summable_nat_add_iff 8).mp <| by
          simpa only [Nat.cast_add, Nat.cast_ofNat] using hsum
      exact Real.not_summable_natCast_inv h_harm
    intro hsum
    have h_ev : ∀ᶠ k : ℕ in atTop,
        (1 / 8 : ℝ) * ((k : ℝ) + 8)⁻¹ ≤ α (k + 6) ω - (3 / 4 : ℝ) * (k + 6 : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 6] with k hk
      have hk6 : (0 : ℝ) < (k : ℝ) + 6 := by positivity
      have hk8 : (0 : ℝ) < (k : ℝ) + 8 := by positivity
      have hk_real : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp [α]
      push_cast
      rw [show (k : ℝ) + 6 + 2 = (k : ℝ) + 8 by ring, le_sub_iff_add_le]
      have h_lhs : (1 / 8 : ℝ) * ((k : ℝ) + 8)⁻¹ + (3 / 4 : ℝ) * ((k : ℝ) + 6)⁻¹ =
          (7 * (k : ℝ) + 54) / (8 * ((k : ℝ) + 8) * ((k : ℝ) + 6)) := by
        field_simp [hk6.ne', hk8.ne']; ring
      have h_rhs : ((k : ℝ) + 8)⁻¹ =
          (8 * ((k : ℝ) + 6)) / (8 * ((k : ℝ) + 8) * ((k : ℝ) + 6)) := by
        field_simp [hk6.ne', hk8.ne']
      rw [h_lhs, h_rhs]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    obtain ⟨K, hK⟩ := eventually_atTop.mp h_ev
    have h_shift := Summable.of_nonneg_of_le
      (fun j ↦ by positivity)
      (fun j ↦ hK (j + K) (Nat.le_add_left K j))
      ((summable_nat_add_iff K).mpr hsum)
    exact h_p ((summable_nat_add_iff K).mp h_shift)
  have h_rate : ∀ᵐ ω' ∂fairCoinRateMeasure,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ) * V n ω') atTop (𝓝 0) := by
    filter_upwards [h_rs.ae_tendsto_rpow_mul_zero_on_event
      (fun _ ↦ bool_stronglyMeasurable _) (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1) (by decide : 1 ≤ 6)
      (fun n hn ↦ ae_of_all _ fun _ ↦ by
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp [α]
        have h_lhs : (3 / 4 : ℝ) * (n : ℝ)⁻¹ =
            (3 * (n : ℝ) + 6) / (4 * (n : ℝ) * ((n : ℝ) + 2)) := by
          field_simp [hn0.ne', hn2.ne']; ring
        have h_rhs : ((n : ℝ) + 2)⁻¹ =
            (4 * (n : ℝ)) / (4 * (n : ℝ) * ((n : ℝ) + 2)) := by
          field_simp [hn0.ne', hn2.ne']
        rw [h_lhs, h_rhs]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity))] with ω' hω'
    have h_eqV : ∀ m : ℕ, V m ω' = V m ω := fun _ ↦ rfl
    have h_eqξ : ∀ m : ℕ, ξ m ω' = ξ m ω := fun _ ↦ rfl
    have h_eqα : ∀ m : ℕ, α m ω' = α m ω := fun _ ↦ rfl
    simp only [h_eqV, h_eqξ, h_eqα] at hω'
    exact hω' summable_zero h_wsum (by simpa using h_not_div)
  have h_le : fairCoinRateMeasure {ω} ≤
      fairCoinRateMeasure {ω' : Bool | ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ) * V n ω')
        atTop (𝓝 0)} := by
    refine measure_mono fun ω' hω' ↦ ?_
    rw [mem_singleton_iff] at hω'
    subst hω'
    exact h_not_tendsto ω'
  have h_zero : fairCoinRateMeasure
      {ω' : Bool | ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ) * V n ω') atTop (𝓝 0)} = 0 :=
    ae_iff.mp h_rate
  have h_atom : fairCoinRateMeasure {ω} ≠ 0 := by
    cases ω <;> simp [fairCoinRateMeasure]
  rw [h_zero] at h_le
  exact h_atom (nonpos_iff_eq_zero.mp h_le)

end Witnesses

end MeasureTheory
