module

public import PaperLib.Optimization.InventoryControl.KConvexity
public import PaperLib.Optimization.InventoryControl.LinearOptimality

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Sequences

/-!
# Stochastic Inventory Control: Vanishing-Discount Relative Value Envelope

Schäl's vanishing-discount relative value envelope for infinite-horizon discounted `(s, S)`
dynamic programming and the finite-horizon Abelian-Cesàro inequality connecting Cesàro partial
sums to `(1 - β)`-scaled discounted sums.

## Main declarations

- `Optimization.InventoryControl.vanishing_discount_sS_envelope`: existence of stationary
  thresholds `s_star ≤ S_star`, average cost `ρ_star ≥ 0`, and a Borel-measurable finite relative
  value envelope `hInf : ℝ → ℝ≥0∞` satisfying the `(s_star, S_star)` superharmonic Bellman
  inequality everywhere, together with a discount sequence `β_seq → 1⁻` along which
  `(1 - β_seq k) * discBellmanVal K (β_seq k) L ν x` asymptotically dominates `ρ_star`.
- `Optimization.InventoryControl.abelian_cesaro_bound`: finite-horizon Abelian-Cesàro inequality
  bounding `(1 - β) * ∑_{k < M_hor} β^k * a k` in terms of Cesàro partial-sum bounds without
  infinite series.
- `Optimization.InventoryControl.bernoulliStepLaw_vanishing_discount_witness`: concrete non-vacuity
  witness for `vanishing_discount_sS_envelope` under `bernoulliStepLaw` and quadratic holding cost.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

/-! ### 1. Vanishing-discount relative value envelope -/

section VanishingDiscount

private noncomputable def ballInf (r : ℝ) (H : ℝ → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  ⨅ z : {z : ℝ // |z - u| < r}, H z.1

private lemma measurable_ballInf {r : ℝ} (H : ℝ → ℝ≥0∞) : Measurable (ballInf r H) := by
  refine measurable_of_Iio fun c ↦ IsOpen.measurableSet ?_
  rw [Metric.isOpen_iff]
  intro u hu
  change ballInf r H u < c at hu
  dsimp only [ballInf] at hu
  obtain ⟨⟨z, hzu⟩, hHz⟩ := iInf_lt_iff.mp hu
  refine ⟨r - |z - u|, sub_pos.mpr hzu, fun u' hu' ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hu'
  have hzu' : |z - u'| < r := by linarith [abs_sub_le z u u', abs_sub_comm u' u]
  change ballInf r H u' < c
  dsimp only [ballInf]
  exact (iInf_le_of_le (⟨z, hzu'⟩ : {z : ℝ // |z - u'| < r}) le_rfl).trans_lt hHz

private lemma pos_measure_tail_of_pos_mean {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]
    (hpos : 0 < ∫ w : ℝ≥0, (w : ℝ) ∂ν) :
    let δ := (∫ w : ℝ≥0, (w : ℝ) ∂ν) / 2
    0 < δ ∧ 0 < (ν {w : ℝ≥0 | δ ≤ (w : ℝ)}).toReal := by
  intro δ
  have hδ : 0 < δ := half_pos hpos
  refine ⟨hδ, ?_⟩
  by_contra hle
  have h0_tr : (ν {w : ℝ≥0 | δ ≤ (w : ℝ)}).toReal = 0 :=
    le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
  have hlt_top : ν {w : ℝ≥0 | δ ≤ (w : ℝ)} < ⊤ := measure_lt_top ν _
  have h0_m : ν {w : ℝ≥0 | δ ≤ (w : ℝ)} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp h0_tr |>.resolve_right hlt_top.ne
  have hae : ∀ᵐ w : ℝ≥0 ∂ν, (w : ℝ) < δ := by
    rw [ae_iff]; simpa only [not_lt] using h0_m
  by_cases hint : Integrable (fun w : ℝ≥0 ↦ (w : ℝ)) ν
  · have hle_int : (∫ w : ℝ≥0, (w : ℝ) ∂ν) ≤ ∫ _w : ℝ≥0, δ ∂ν :=
      integral_mono_ae hint (integrable_const δ) (hae.mono fun _ hw ↦ hw.le)
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      at hle_int
    dsimp only [δ] at hle_int
    linarith
  · rw [integral_undef hint] at hpos; exact lt_irrefl 0 hpos

/-- Vanishing-discount relative value envelope (Schäl's method): for any regular holding cost `r`,
setup cost `K ≥ 0`, and bounded probability measure `ν` on `ℝ≥0` with positive mean, there exist
stationary thresholds `s_star ≤ S_star`, optimal average cost `ρ_star ≥ 0`, a Borel-measurable
finite relative value envelope `hInf : ℝ → ℝ≥0∞` satisfying the `(s_star, S_star)` superharmonic
Bellman inequality everywhere, and a discount sequence `β_seq → 1⁻` along which
`(1 - β_seq k) * discBellmanVal K (β_seq k) L ν x` asymptotically dominates `ρ_star`. -/
theorem vanishing_discount_sS_envelope {K : ℝ} {r : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hr : IsRegularHoldingCost r)
    (hν_bdd_R : ∃ B : ℝ, ∀ᵐ w : ℝ≥0 ∂ν, (w : ℝ) ≤ B)
    (hν_bdd : ∃ M₀ : ℝ≥0, ∀ᵐ w : ℝ≥0 ∂ν, w ≤ M₀)
    (hmean_pos : 0 < ∫ w : ℝ≥0, (w : ℝ) ∂ν) :
    let L := expectedHoldingCost r ν
    ∃ s_star S_star ρ_star : ℝ, ∃ hInf : ℝ → ℝ≥0∞, ∃ β_seq : ℕ → ℝ,
      s_star ≤ S_star ∧ 0 ≤ ρ_star ∧
      Measurable hInf ∧ (∀ u, hInf u < ⊤) ∧
      (∀ x : ℝ,
        let y := if x < s_star then S_star else x
        ENNReal.ofReal ((if x < y then K else 0) + L y) +
            ∫⁻ w : ℝ≥0, hInf (y - (w : ℝ)) ∂ν ≤
          ENNReal.ofReal ρ_star + hInf x) ∧
      (∀ k, β_seq k ∈ Set.Ico 0 1) ∧
      Tendsto (fun k ↦ 1 - β_seq k) atTop (𝓝 0) ∧
      (∀ (x : ℝ) {ε : ℝ}, 0 < ε → ∀ᶠ k in atTop,
        ρ_star - ε ≤ (1 - β_seq k) * discBellmanVal K (β_seq k) L ν x) := by
  intro L
  have hL_nn : ∀ y, 0 ≤ L y := expectedHoldingCost_nonneg hr
  have hL_conv : ConvexOn ℝ Set.univ L := expectedHoldingCost_convexOn hr hν_bdd_R
  have hL_lim : Tendsto L (cocompact ℝ) atTop := expectedHoldingCost_tendsto_cocompact hr hν_bdd_R
  have hL_cont : Continuous L := expectedHoldingCost_continuous hr hν_bdd_R
  let β : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hβ_mem : ∀ n, β n ∈ Set.Ico 0 1 := fun n ↦ by
    dsimp only [β]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hge : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, by linarith [one_div_pos.mpr hpos]⟩
    have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
    linarith
  have hβ_ge_half : ∀ n, 1 / 2 ≤ β n := fun n ↦ by
    dsimp only [β]
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  let V : ℕ → ℝ → ℝ := fun n ↦ discBellmanVal K (β n) L ν
  have hV_cont : ∀ n, Continuous (V n) := fun n ↦
    discBellmanVal_continuous hK (hβ_mem n) hL_nn hL_conv hL_lim hν_bdd
  have hV_nn : ∀ n x, 0 ≤ V n x := fun n ↦
    discBellmanVal_nonneg hK (hβ_mem n) hL_nn hL_conv hL_lim hν_bdd
  have hopt_all : ∀ n, ∃ s S : ℝ, s ≤ S ∧ ∀ x : ℝ,
      let y := if x < s then S else x
      x ≤ y ∧ V n x = (if x < y then K else 0) + L y + β n * ∫ w : ℝ≥0, V n (y - (w : ℝ)) ∂ν ∧
      ∀ z ≥ x, V n x ≤ (if x < z then K else 0) + L z + β n * ∫ w : ℝ≥0, V n (z - (w : ℝ)) ∂ν :=
    fun n ↦ discBellmanVal_sS_optimal hK (hβ_mem n) hL_nn hL_conv hL_lim hν_bdd
  choose s_seq S_seq hsS_seq hopt_seq using hopt_all
  have hVS_eq : ∀ n, V n (S_seq n) = L (S_seq n) + β n * ∫ w : ℝ≥0, V n (S_seq n - (w : ℝ)) ∂ν :=
    fun n ↦ by
      have h1 := (hopt_seq n (S_seq n)).2.1
      rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (hsS_seq n) h).elim,
        ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim, zero_add] at h1
      exact h1
  have hV_le_s : ∀ n x, x ≤ s_seq n → V n x = K + V n (S_seq n) := fun n x hx ↦ by
    have hlt : ∀ j : ℕ, V n (x - 1 / ((j : ℝ) + 1)) = K + V n (S_seq n) := fun j ↦ by
      set u := x - 1 / ((j : ℝ) + 1)
      have hus : u < s_seq n := by
        have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        dsimp only [u]; linarith
      have huS : u < S_seq n := lt_of_lt_of_le hus (hsS_seq n)
      have h1 := (hopt_seq n u).2.1
      rw [ite_eq_left_iff.mpr fun h ↦ (h hus).elim,
        ite_eq_left_iff.mpr fun h ↦ (h huS).elim] at h1
      linarith [hVS_eq n]
    have htend_u : Tendsto (fun j : ℕ ↦ x - 1 / ((j : ℝ) + 1)) atTop (𝓝 x) := by
      have hsub := tendsto_const_nhds (x := x).sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero] using hsub
    have htend_V : Tendsto (fun j : ℕ ↦ V n (x - 1 / ((j : ℝ) + 1))) atTop (𝓝 (V n x)) :=
      ((hV_cont n).tendsto x).comp htend_u
    exact tendsto_nhds_unique htend_V (tendsto_const_nhds.congr fun j ↦ (hlt j).symm)
  have hV_min : ∀ n x, V n (S_seq n) ≤ V n x := fun n x ↦ by
    rcases le_or_gt x (s_seq n) with hx | hx
    · rw [hV_le_s n x hx]; linarith
    · have h1 := hV_le_s n (s_seq n - 1) (by linarith)
      have h2 := (hopt_seq n (s_seq n - 1)).2.2 x (by linarith)
      rw [ite_eq_left_iff.mpr fun h ↦ (h (by linarith : s_seq n - 1 < x)).elim] at h2
      have h3 := (hopt_seq n x).2.1
      rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx.le h).elim,
        ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim, zero_add] at h3
      linarith
  let h : ℕ → ℝ → ℝ := fun n x ↦ V n x - V n (S_seq n)
  let ρ : ℕ → ℝ := fun n ↦ (1 - β n) * V n (S_seq n)
  have hh_nn : ∀ n x, 0 ≤ h n x := fun n x ↦ sub_nonneg.mpr (hV_min n x)
  have hh_cont : ∀ n, Continuous (h n) := fun n ↦ (hV_cont n).sub continuous_const
  have hh_le_s : ∀ n x, x ≤ s_seq n → h n x = K := fun n x hx ↦ by
    dsimp only [h]; linarith [hV_le_s n x hx]
  have hh_le_S : ∀ n x, x ≤ S_seq n → h n x ≤ K := fun n x hx ↦ by
    have h1 := (hopt_seq n x).2.2 (S_seq n) hx
    have hif : (if x < S_seq n then K else 0) ≤ K := by split_ifs <;> linarith
    dsimp only [h]; linarith [hVS_eq n]
  have hint_V : ∀ n z, Integrable (fun w : ℝ≥0 ↦ V n (z - (w : ℝ))) ν := fun n z ↦
    integrable_sub_of_continuous ν (hV_cont n) hν_bdd z
  have hint_h : ∀ n z, Integrable (fun w : ℝ≥0 ↦ h n (z - (w : ℝ))) ν := fun n z ↦
    integrable_sub_of_continuous ν (hh_cont n) hν_bdd z
  have hint_Vh_eq : ∀ n z,
      (∫ w : ℝ≥0, V n (z - (w : ℝ)) ∂ν) = (∫ w : ℝ≥0, h n (z - (w : ℝ)) ∂ν) + V n (S_seq n) :=
    fun n z ↦ by
      have hsub := integral_sub (hint_V n z) (integrable_const (V n (S_seq n)))
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        at hsub
      dsimp only [h]; linarith
  have hh_bellman_le : ∀ n x z, x ≤ z →
      ρ n + h n x ≤ (if x < z then K else 0) + L z + β n * ∫ w : ℝ≥0, h n (z - (w : ℝ)) ∂ν :=
    fun n x z hxz ↦ by
      have h1 := (hopt_seq n x).2.2 z hxz
      rw [hint_Vh_eq n z] at h1
      dsimp only [ρ, h]; linarith
  have hh_bellman_eq : ∀ n x,
      let y := if x < s_seq n then S_seq n else x
      ρ n + h n x = (if x < y then K else 0) + L y + β n * ∫ w : ℝ≥0, h n (y - (w : ℝ)) ∂ν :=
    fun n x ↦ by
      intro y
      have h1 := (hopt_seq n x).2.1
      change V n x = (if x < y then K else 0) + L y + β n * ∫ w : ℝ≥0, V n (y - (w : ℝ)) ∂ν at h1
      rw [hint_Vh_eq n y] at h1
      dsimp only [ρ, h]; linarith
  have hρ_nn : ∀ n, 0 ≤ ρ n := fun n ↦
    mul_nonneg (sub_nonneg.mpr (hβ_mem n).2.le) (hV_nn n (S_seq n))
  have hρ_le : ∀ n, ρ n ≤ K + L 0 := fun n ↦ by
    set I_n : ℝ := ∫ w : ℝ≥0, V n (-(w : ℝ)) ∂ν
    have hint_neg : Integrable (fun w : ℝ≥0 ↦ V n (-(w : ℝ))) ν := by
      simpa [zero_sub] using hint_V n 0
    have hpt : ∀ w : ℝ≥0, V n (-(w : ℝ)) ≤ K + L 0 + β n * I_n := fun w ↦ by
      have hw_le : -(w : ℝ) ≤ 0 := neg_nonpos.mpr w.coe_nonneg
      have h1 := (hopt_seq n (-(w : ℝ))).2.2 0 hw_le
      have hif : (if -(w : ℝ) < 0 then K else 0) ≤ K := by split_ifs <;> linarith
      have h0_eq : (∫ v : ℝ≥0, V n (0 - (v : ℝ)) ∂ν) = I_n := by simp [I_n]
      rw [h0_eq] at h1; linarith
    have hI_le : I_n ≤ K + L 0 + β n * I_n := by
      have hle := integral_mono hint_neg (integrable_const (K + L 0 + β n * I_n)) hpt
      simpa [I_n] using hle
    have hVS_le_I : V n (S_seq n) ≤ I_n := by
      have hle := integral_mono (integrable_const (V n (S_seq n))) hint_neg
        (fun w ↦ hV_min n (-(w : ℝ)))
      simpa [I_n] using hle
    have h1m : 0 ≤ 1 - β n := sub_nonneg.mpr (hβ_mem n).2.le
    dsimp only [ρ]
    calc (1 - β n) * V n (S_seq n)
        ≤ (1 - β n) * I_n := mul_le_mul_of_nonneg_left hVS_le_I h1m
      _ ≤ K + L 0 := by linarith
  obtain ⟨R_top, hR_top⟩ := eventually_atTop.mp
    ((hL_lim.mono_left atTop_le_cocompact).eventually (eventually_gt_atTop (2 * K + L 0)))
  obtain ⟨R_bot, hR_bot⟩ := eventually_atBot.mp
    ((hL_lim.mono_left atBot_le_cocompact).eventually (eventually_gt_atTop (2 * K + L 0)))
  let R : ℝ := max 1 (max R_top (-R_bot))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL_sublevel : ∀ y : ℝ, L y ≤ 2 * K + L 0 → y ∈ Set.Icc (-R) R := fun y hy ↦ by
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hy_bot : y ≤ R_bot := by
        have : -R_bot ≤ R := (le_max_right R_top (-R_bot)).trans (le_max_right 1 _)
        linarith
      linarith [hR_bot y hy_bot]
    · by_contra hgt; push Not at hgt
      have hy_top : R_top ≤ y :=
        ((le_max_left R_top (-R_bot)).trans (le_max_right 1 _)).trans hgt.le
      linarith [hR_top y hy_top]
  have hS_mem : ∀ n, S_seq n ∈ Set.Icc (-R) R := fun n ↦ by
    refine hL_sublevel (S_seq n) ?_
    have h1 := hh_bellman_eq n (S_seq n)
    dsimp only at h1
    rw [ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl _ (lt_of_lt_of_le hlt (hsS_seq n))).elim,
      ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl _ hlt).elim, zero_add] at h1
    have hhS0 : h n (S_seq n) = 0 := sub_self _
    have hint_nn : 0 ≤ β n * ∫ w : ℝ≥0, h n (S_seq n - (w : ℝ)) ∂ν :=
      mul_nonneg (hβ_mem n).1 (integral_nonneg fun w ↦ hh_nn n _)
    linarith [hρ_le n]
  have hs_mem : ∀ n, s_seq n ∈ Set.Icc (-R) R := fun n ↦ by
    refine hL_sublevel (s_seq n) ?_
    have h1 := hh_bellman_eq n (s_seq n)
    dsimp only at h1
    rw [ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl _ hlt).elim,
      ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl _ hlt).elim, zero_add] at h1
    have hhs : h n (s_seq n) = K := hh_le_s n (s_seq n) le_rfl
    have hint_K : (∫ w : ℝ≥0, h n (s_seq n - (w : ℝ)) ∂ν) = K := by
      have hcongr : (fun w : ℝ≥0 ↦ h n (s_seq n - (w : ℝ))) = fun _ ↦ K := by
        ext w; exact hh_le_s n _ (sub_le_self _ w.coe_nonneg)
      rw [hcongr, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hhs, hint_K] at h1
    have hβ0 : 0 ≤ β n := (hβ_mem n).1
    nlinarith [hρ_le n]
  obtain ⟨hδ_pos, hp_pos⟩ := pos_measure_tail_of_pos_mean hmean_pos
  set δ : ℝ := (∫ w : ℝ≥0, (w : ℝ) ∂ν) / 2
  set S_tail : Set ℝ≥0 := {w : ℝ≥0 | δ ≤ (w : ℝ)}
  set p_tail : ℝ := (ν S_tail).toReal
  have hms_tail : MeasurableSet S_tail :=
    measurableSet_le measurable_const NNReal.continuous_coe.measurable
  have hp_le_one : p_tail ≤ 1 := by
    have hle : ν S_tail ≤ 1 := by simpa using measure_mono (μ := ν) (Set.subset_univ S_tail)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  have hp_compl : (ν S_tailᶜ).toReal = 1 - p_tail := by
    rw [prob_compl_eq_one_sub hms_tail, ENNReal.toReal_sub_of_le
      (by simpa using measure_mono (μ := ν) (Set.subset_univ S_tail)) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hh_step_bdd : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ n y, y ≤ -R + (k : ℝ) * δ → h n y ≤ M_k := by
    intro k
    induction k with
    | zero =>
      refine ⟨K, hK, fun n y hy ↦ hh_le_S n y ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero] at hy
      exact hy.trans (hS_mem n).1
    | succ k ih =>
      obtain ⟨M_k, hMk_nn, hMk⟩ := ih
      set B₀ : ℝ := -R + (k : ℝ) * δ
      have hne_Icc : (Set.Icc (-R) (B₀ + δ)).Nonempty :=
        Set.nonempty_Icc.mpr (by
          dsimp only [B₀]
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ_pos.le, hδ_pos])
      obtain ⟨z_L, _, hz_L⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hL_cont.continuousOn
      set L_max : ℝ := max 0 (L z_L)
      let M_next : ℝ := max (max K M_k) ((L_max + M_k) / p_tail)
      have hMn_nn : 0 ≤ M_next := le_trans (le_max_left K M_k |>.trans' hK) (le_max_left _ _)
      refine ⟨M_next, hMn_nn, fun n y hy ↦ ?_⟩
      have hy' : y ≤ B₀ + δ := by
        dsimp only [B₀] at *; push_cast at hy; linarith
      obtain ⟨x_max, hx_mem, hx_max⟩ :=
        isCompact_Icc.exists_isMaxOn hne_Icc (hh_cont n).continuousOn
      have hall_le : ∀ u ≤ B₀ + δ, h n u ≤ max K (h n x_max) := fun u hu ↦ by
        rcases lt_or_ge u (-R) with hlt | hge
        · exact (hh_le_S n u (hlt.le.trans (hS_mem n).1)).trans (le_max_left _ _)
        · exact (hx_max ⟨hge, hu⟩).trans (le_max_right _ _)
      refine (hall_le y hy').trans (max_le (le_trans (le_max_left K M_k) (le_max_left _ _)) ?_)
      by_cases hsmall : h n x_max ≤ max K M_k
      · exact hsmall.trans (le_max_left _ _)
      push Not at hsmall
      have hgt_K : K < h n x_max := lt_of_le_of_lt (le_max_left K M_k) hsmall
      have hmax_eq : max K (h n x_max) = h n x_max := max_eq_right hgt_K.le
      have hsplit := (integral_add_compl hms_tail (hint_h n x_max)).symm
      have hint_tail : ∫ w in S_tail, h n (x_max - (w : ℝ)) ∂ν ≤ p_tail * M_k := by
        have h1 : ∀ w ∈ S_tail, h n (x_max - (w : ℝ)) ≤ M_k := fun w hw ↦ by
          have hw_ge : δ ≤ (w : ℝ) := hw
          exact hMk n _ (by linarith [hx_mem.2])
        calc ∫ w in S_tail, h n (x_max - (w : ℝ)) ∂ν
            ≤ ∫ _w in S_tail, M_k ∂ν :=
              setIntegral_mono_on (hint_h n x_max).integrableOn
                (integrable_const M_k).integrableOn hms_tail h1
          _ = p_tail * M_k := by
              rw [setIntegral_const, measureReal_def, smul_eq_mul]
      have hint_compl : ∫ w in S_tailᶜ, h n (x_max - (w : ℝ)) ∂ν ≤ (1 - p_tail) * h n x_max := by
        have h1 : ∀ w ∈ S_tailᶜ, h n (x_max - (w : ℝ)) ≤ h n x_max := fun w _ ↦ by
          have hu_le : x_max - (w : ℝ) ≤ B₀ + δ := by linarith [hx_mem.2, w.coe_nonneg]
          simpa only [hmax_eq] using hall_le _ hu_le
        calc ∫ w in S_tailᶜ, h n (x_max - (w : ℝ)) ∂ν
            ≤ ∫ _w in S_tailᶜ, h n x_max ∂ν :=
              setIntegral_mono_on (hint_h n x_max).integrableOn
                (integrable_const (h n x_max)).integrableOn hms_tail.compl h1
          _ = (1 - p_tail) * h n x_max := by
              rw [setIntegral_const, measureReal_def, hp_compl, smul_eq_mul]
      have hbell := hh_bellman_le n x_max x_max le_rfl
      rw [ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl _ hlt).elim, zero_add] at hbell
      have hβ_le : β n * ∫ w : ℝ≥0, h n (x_max - (w : ℝ)) ∂ν ≤
          ∫ w : ℝ≥0, h n (x_max - (w : ℝ)) ∂ν :=
        mul_le_of_le_one_left (integral_nonneg fun w ↦ hh_nn n _) (hβ_mem n).2.le
      have hLx_le : L x_max ≤ L_max := (hz_L hx_mem).trans (le_max_right 0 _)
      have hineq : p_tail * h n x_max ≤ L_max + M_k := by
        have hpM : p_tail * M_k ≤ 1 * M_k := mul_le_mul_of_nonneg_right hp_le_one hMk_nn
        linarith [hρ_nn n, hbell, hβ_le, hsplit, hint_tail, hint_compl]
      exact ((le_div_iff₀ hp_pos).mpr (by linarith [hineq])).trans (le_max_right _ _)
  have hh_bdd : ∀ A : ℝ, ∃ M_A : ℝ, 0 ≤ M_A ∧ ∀ n y, y ≤ A → h n y ≤ M_A := fun A ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt ((A + R) / δ)
    obtain ⟨M_k, hMk_nn, hMk⟩ := hh_step_bdd k
    refine ⟨M_k, hMk_nn, fun n y hy ↦ hMk n y ?_⟩
    have hk' : A + R < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
    linarith
  let box : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc 0 (K + L 0))
  have hbox_cpt : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨s_star, S_star, ρ_star⟩, hstar_mem, φ, hφ_mono, hφ_tend⟩ :=
    hbox_cpt.tendsto_subseq (x := fun n ↦ (s_seq n, S_seq n, ρ n))
      (fun n ↦ ⟨hs_mem n, hS_mem n, hρ_nn n, hρ_le n⟩)
  have hs_tend : Tendsto (fun k ↦ s_seq (φ k)) atTop (𝓝 s_star) :=
    continuous_fst.tendsto _ |>.comp hφ_tend
  have hS_tend : Tendsto (fun k ↦ S_seq (φ k)) atTop (𝓝 S_star) :=
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp hφ_tend
  have hρ_tend : Tendsto (fun k ↦ ρ (φ k)) atTop (𝓝 ρ_star) :=
    (continuous_snd.comp continuous_snd).tendsto _ |>.comp hφ_tend
  have hsS_star : s_star ≤ S_star :=
    le_of_tendsto_of_tendsto hs_tend hS_tend (Eventually.of_forall fun k ↦ hsS_seq (φ k))
  have hρ_star_nn : 0 ≤ ρ_star := hstar_mem.2.2.1
  let g_env : ℕ → ℝ → ℝ≥0∞ := fun m ↦
    ballInf (1 / ((m : ℝ) + 1)) fun z ↦ ⨅ k : {k : ℕ // m ≤ k}, ENNReal.ofReal (h (φ k.1) z)
  let hInf : ℝ → ℝ≥0∞ := fun u ↦ ⨆ m : ℕ, g_env m u
  have hm_hInf : Measurable hInf := by
    refine measurable_of_Iic fun c ↦ ?_
    have hEq : hInf ⁻¹' Set.Iic c = ⋂ m : ℕ, {u : ℝ | g_env m u ≤ c} := by
      ext u; simp [hInf, iSup_le_iff]
    rw [hEq]
    exact MeasurableSet.iInter fun m ↦ measurableSet_le (measurable_ballInf _) measurable_const
  have hhInf_lt_top : ∀ u : ℝ, hInf u < ⊤ := fun u ↦ by
    obtain ⟨M_u, _, hMu⟩ := hh_bdd u
    have hle : hInf u ≤ ENNReal.ofReal M_u := by
      refine iSup_le fun m ↦ ?_
      have hu_ball : |u - u| < 1 / ((m : ℝ) + 1) := by
        simp only [sub_self, abs_zero]; positivity
      refine (iInf_le_of_le ⟨u, hu_ball⟩ ?_).trans
        (ENNReal.ofReal_le_ofReal (hMu (φ m) u le_rfl))
      exact iInf_le_of_le ⟨m, le_rfl⟩ le_rfl
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hhInf_liminf_le : ∀ (u : ℝ) (ψ : ℕ → ℕ) (z : ℕ → ℝ),
      Tendsto ψ atTop atTop → Tendsto z atTop (𝓝 u) →
      hInf u ≤ Filter.liminf (fun j ↦ ENNReal.ofReal (h (φ (ψ j)) (z j))) atTop := by
    intro u ψ z hψ hz
    refine iSup_le fun m ↦ ?_
    have hr_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hev_z : ∀ᶠ j in atTop, |z j - u| < 1 / ((m : ℝ) + 1) := by
      filter_upwards [Metric.tendsto_nhds.mp hz _ hr_pos] with j hj
      simpa only [Real.dist_eq] using hj
    have hev_ψ : ∀ᶠ j in atTop, m ≤ ψ j := hψ.eventually (eventually_ge_atTop m)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_z, hev_ψ] with j hjz hjψ
    exact (iInf_le_of_le ⟨z j, hjz⟩ le_rfl).trans (iInf_le_of_le ⟨ψ j, hjψ⟩ le_rfl)
  have h1mβ_tend : Tendsto (fun k ↦ 1 - β (φ k)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ 1 - β n) atTop (𝓝 0) := by
      have h1 : (fun n : ℕ ↦ 1 - β n) = fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        ext n; dsimp only [β]; push_cast; ring
      rw [h1]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    exact hbase.comp hφ_mono.tendsto_atTop
  have hβφ_tend : Tendsto (fun k ↦ β (φ k)) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub h1mβ_tend
    simpa using h1
  have hsuper : ∀ x : ℝ,
      let y := if x < s_star then S_star else x
      ENNReal.ofReal ((if x < y then K else 0) + L y) +
          ∫⁻ w : ℝ≥0, hInf (y - (w : ℝ)) ∂ν ≤
        ENNReal.ofReal ρ_star + hInf x := by
    intro x y
    by_cases hxs : x < s_star
    · have hy_eq : y = S_star := ite_eq_left_iff.mpr fun h ↦ (h hxs).elim
      have hx_lt_y : x < y := hy_eq ▸ lt_of_lt_of_le hxs hsS_star
      have hhInf_x_ge : ENNReal.ofReal K ≤ hInf x := by
        obtain ⟨m, hm⟩ := exists_nat_gt (2 / (s_star - x))
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hrad : 1 / ((m : ℝ) + 1) < (s_star - x) / 2 := by
          rw [div_lt_div_iff₀ hm_pos zero_lt_two]
          have h1 : 2 < (m : ℝ) * (s_star - x) := (div_lt_iff₀ (sub_pos.mpr hxs)).mp hm
          nlinarith [sub_pos.mpr hxs]
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
          ((Metric.tendsto_nhds.mp hs_tend ((s_star - x) / 2) (half_pos (sub_pos.mpr hxs))))
        let M := max m K₀
        refine le_iSup_of_le M ?_
        refine le_iInf fun ⟨z, hz⟩ ↦ le_iInf fun ⟨k, hk⟩ ↦ ?_
        have hrad_M : 1 / ((M : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le hm_pos
            (by linarith [show (m : ℝ) ≤ M by exact_mod_cast le_max_left m K₀])
        have hsk : |s_seq (φ k) - s_star| < (s_star - x) / 2 := by
          simpa only [Real.dist_eq] using hK₀ k ((le_max_right m K₀).trans hk)
        have hzs : z ≤ s_seq (φ k) := by
          have hz1 : z - x < 1 / ((m : ℝ) + 1) := (le_abs_self _).trans_lt (hz.trans_le hrad_M)
          have hs1 : -(s_seq (φ k) - s_star) < (s_star - x) / 2 :=
            (neg_le_abs _).trans_lt hsk
          linarith
        rw [hh_le_s (φ k) z hzs]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_r : (0 : ℝ) < ε := ENNReal.coe_pos.mp (ENNReal.coe_pos.mpr hε)
      set I_seq : ℕ → ℝ := fun k ↦ ∫ w : ℝ≥0, h (φ k) (S_seq (φ k) - (w : ℝ)) ∂ν
      have hI_eq : ∀ k, I_seq k = (ρ (φ k) - L (S_seq (φ k))) / β (φ k) := fun k ↦ by
        have h1 := hh_bellman_eq (φ k) (S_seq (φ k))
        dsimp only at h1
        rw [ite_eq_right_iff.mpr fun hlt ↦
            (lt_irrefl _ (lt_of_lt_of_le hlt (hsS_seq (φ k)))).elim,
          ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl _ hlt).elim, zero_add] at h1
        have hhS0 : h (φ k) (S_seq (φ k)) = 0 := sub_self _
        have hβ_pos : 0 < β (φ k) := lt_of_lt_of_le (by norm_num) (hβ_ge_half (φ k))
        rw [eq_div_iff hβ_pos.ne']
        dsimp only [I_seq]; linarith
      have hI_tend : Tendsto I_seq atTop (𝓝 (ρ_star - L S_star)) := by
        have hdiv : Tendsto (fun k ↦ (ρ (φ k) - L (S_seq (φ k))) / β (φ k)) atTop
            (𝓝 ((ρ_star - L S_star) / 1)) :=
          (hρ_tend.sub ((hL_cont.tendsto S_star).comp hS_tend)).div hβφ_tend one_ne_zero
        rw [div_one] at hdiv
        exact hdiv.congr fun k ↦ (hI_eq k).symm
      have hfatou : ∫⁻ w : ℝ≥0, hInf (S_star - (w : ℝ)) ∂ν ≤
          Filter.liminf (fun k ↦ ∫⁻ w : ℝ≥0,
            ENNReal.ofReal (h (φ k) (S_seq (φ k) - (w : ℝ))) ∂ν) atTop := by
        calc ∫⁻ w : ℝ≥0, hInf (S_star - (w : ℝ)) ∂ν
            ≤ ∫⁻ w : ℝ≥0, Filter.liminf (fun k ↦
                ENNReal.ofReal (h (φ k) (S_seq (φ k) - (w : ℝ)))) atTop ∂ν :=
              lintegral_mono fun w ↦
                hhInf_liminf_le _ id _ tendsto_id (hS_tend.sub_const (w : ℝ))
          _ ≤ _ := lintegral_liminf_le fun k ↦ ENNReal.measurable_ofReal.comp
                ((hh_cont (φ k)).measurable.comp
                  (measurable_const.sub NNReal.continuous_coe.measurable))
      have hlim_le : Filter.liminf (fun k ↦ ∫⁻ w : ℝ≥0,
            ENNReal.ofReal (h (φ k) (S_seq (φ k) - (w : ℝ))) ∂ν) atTop ≤
          ENNReal.ofReal (ρ_star - L S_star + (ε : ℝ)) := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [Metric.tendsto_nhds.mp hI_tend (ε : ℝ) hε_r] with k hk
        rw [Real.dist_eq] at hk
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_h (φ k) (S_seq (φ k)))
          (Eventually.of_forall fun w ↦ hh_nn (φ k) _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (I_seq k - (ρ_star - L S_star))])
      have hdiff_nn : 0 ≤ ρ_star - L S_star :=
        ge_of_tendsto' hI_tend fun k ↦ integral_nonneg fun w ↦ hh_nn (φ k) _
      rw [ite_eq_left_iff.mpr fun h ↦ (h hx_lt_y).elim, hy_eq]
      calc ENNReal.ofReal (K + L S_star) + ∫⁻ w : ℝ≥0, hInf (S_star - (w : ℝ)) ∂ν
          ≤ ENNReal.ofReal (K + L S_star) + ENNReal.ofReal (ρ_star - L S_star + (ε : ℝ)) :=
            add_le_add le_rfl (hfatou.trans hlim_le)
        _ = ENNReal.ofReal K + ENNReal.ofReal (L S_star) +
              ENNReal.ofReal (ρ_star - L S_star + (ε : ℝ)) := by
            rw [ENNReal.ofReal_add hK (hL_nn S_star)]
        _ ≤ ENNReal.ofReal K + ENNReal.ofReal (ρ_star + (ε : ℝ)) := by
            rw [add_assoc]
            refine add_le_add le_rfl ?_
            rw [← ENNReal.ofReal_add (hL_nn S_star) (by linarith)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal ρ_star + ENNReal.ofReal K + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add hρ_star_nn ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
            ac_rfl
        _ ≤ ENNReal.ofReal ρ_star + hInf x + (ε : ℝ≥0∞) := by gcongr
    · have hsx : s_star ≤ x := le_of_not_gt hxs
      have hy_eq : y = x := ite_eq_right_iff.mpr fun h ↦ (hxs h).elim
      rw [hy_eq, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim, zero_add]
      set a_val : ℝ := (hInf x).toReal
      have ha_nn : 0 ≤ a_val := ENNReal.toReal_nonneg
      have ha_eq : ENNReal.ofReal a_val = hInf x := ENNReal.ofReal_toReal (hhInf_lt_top x).ne
      have hex_seq : ∀ j : ℕ, ∃ (z : ℝ) (k : ℕ),
          |z - x| < 1 / ((j : ℝ) + 1) ∧ j ≤ k ∧
          h (φ k) z ≤ a_val + 1 / ((j : ℝ) + 1) := fun j ↦ by
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        have hlt1 : g_env j x < hInf x + ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
          (le_iSup (fun m ↦ g_env m x) j).trans_lt
            (ENNReal.lt_add_right (hhInf_lt_top x).ne hpos.ne')
        dsimp only [g_env, ballInf] at hlt1
        obtain ⟨⟨z, hz⟩, hlt2⟩ := iInf_lt_iff.mp hlt1
        obtain ⟨⟨k, hk⟩, hlt3⟩ := iInf_lt_iff.mp hlt2
        rw [← ha_eq, ← ENNReal.ofReal_add ha_nn (by positivity)] at hlt3
        have hreal : h (φ k) z ≤ a_val + 1 / ((j : ℝ) + 1) := by
          by_contra hgt; push Not at hgt
          exact not_le_of_gt hlt3 (ENNReal.ofReal_le_ofReal hgt.le)
        exact ⟨z, k, hz, hk, hreal⟩
      choose z_seq k_seq hz_seq hk_seq hh_seq using hex_seq
      let z' : ℕ → ℝ := fun j ↦ max (z_seq j) (s_seq (φ (k_seq j)))
      have hk_tend : Tendsto k_seq atTop atTop := tendsto_atTop_mono hk_seq tendsto_id
      have hz_tend : Tendsto z_seq atTop (𝓝 x) := by
        rw [Metric.tendsto_nhds]
        intro δ_r hδ_r
        obtain ⟨J, hJ⟩ := exists_nat_gt (1 / δ_r)
        refine eventually_atTop.mpr ⟨J, fun j hj ↦ ?_⟩
        rw [Real.dist_eq]
        refine (hz_seq j).trans ?_
        have h1 : 1 / δ_r < (j : ℝ) + 1 :=
          hJ.trans_le (by linarith [show (J : ℝ) ≤ j by exact_mod_cast hj])
        exact (div_lt_iff₀ (by positivity)).mpr
          ((div_lt_iff₀ hδ_r).mp h1 |>.trans_eq (mul_comm _ _))
      have hz'_tend : Tendsto z' atTop (𝓝 x) := by
        have hmax := hz_tend.max (hs_tend.comp hk_tend)
        rwa [max_eq_left hsx] at hmax
      have hz'_ge_s : ∀ j, s_seq (φ (k_seq j)) ≤ z' j := fun j ↦ le_max_right _ _
      have hh_z'_eq : ∀ j, h (φ (k_seq j)) (z' j) = h (φ (k_seq j)) (z_seq j) := fun j ↦ by
        dsimp only [z']
        rcases le_or_gt (s_seq (φ (k_seq j))) (z_seq j) with hle | hlt
        · rw [max_eq_left hle]
        · rw [max_eq_right hlt.le, hh_le_s _ _ le_rfl, hh_le_s _ _ hlt.le]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_r : (0 : ℝ) < ε := ENNReal.coe_pos.mp (ENNReal.coe_pos.mpr hε)
      set I'_seq : ℕ → ℝ := fun j ↦ ∫ w : ℝ≥0, h (φ (k_seq j)) (z' j - (w : ℝ)) ∂ν
      have hI'_le : ∀ j, I'_seq j ≤
          (ρ (φ (k_seq j)) + a_val + 1 / ((j : ℝ) + 1) - L (z' j)) / β (φ (k_seq j)) := fun j ↦ by
        have h1 := hh_bellman_eq (φ (k_seq j)) (z' j)
        dsimp only at h1
        rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (hz'_ge_s j) hlt).elim,
          ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl _ hlt).elim, zero_add, hh_z'_eq j] at h1
        have hβ_pos : 0 < β (φ (k_seq j)) :=
          lt_of_lt_of_le (by norm_num) (hβ_ge_half (φ (k_seq j)))
        rw [le_div_iff₀ hβ_pos, mul_comm]
        dsimp only [I'_seq]; linarith [hh_seq j]
      have hU_tend : Tendsto (fun j : ℕ ↦
          (ρ (φ (k_seq j)) + a_val + 1 / ((j : ℝ) + 1) - L (z' j)) / β (φ (k_seq j)))
          atTop (𝓝 (ρ_star + a_val - L x)) := by
        have hnum : Tendsto (fun j : ℕ ↦
            ρ (φ (k_seq j)) + a_val + 1 / ((j : ℝ) + 1) - L (z' j))
            atTop (𝓝 (ρ_star + a_val + 0 - L x)) :=
          (((hρ_tend.comp hk_tend).add_const a_val).add
            tendsto_one_div_add_atTop_nhds_zero_nat).sub ((hL_cont.tendsto x).comp hz'_tend)
        have hden : Tendsto (fun j : ℕ ↦ β (φ (k_seq j))) atTop (𝓝 1) :=
          hβφ_tend.comp hk_tend
        have hdiv : Tendsto
            ((fun j : ℕ ↦ ρ (φ (k_seq j)) + a_val + 1 / ((j : ℝ) + 1) - L (z' j)) /
              fun j : ℕ ↦ β (φ (k_seq j)))
            atTop (𝓝 ((ρ_star + a_val + 0 - L x) / 1)) :=
          hnum.div hden one_ne_zero
        rw [add_zero, div_one] at hdiv
        exact hdiv.congr fun _ ↦ rfl
      have hdiff2_nn : 0 ≤ ρ_star + a_val - L x :=
        ge_of_tendsto' hU_tend fun j ↦ (integral_nonneg fun w ↦ hh_nn _ _).trans (hI'_le j)
      have hfatou : ∫⁻ w : ℝ≥0, hInf (x - (w : ℝ)) ∂ν ≤
          Filter.liminf (fun j ↦ ∫⁻ w : ℝ≥0,
            ENNReal.ofReal (h (φ (k_seq j)) (z' j - (w : ℝ))) ∂ν) atTop := by
        calc ∫⁻ w : ℝ≥0, hInf (x - (w : ℝ)) ∂ν
            ≤ ∫⁻ w : ℝ≥0, Filter.liminf (fun j ↦
                ENNReal.ofReal (h (φ (k_seq j)) (z' j - (w : ℝ)))) atTop ∂ν :=
              lintegral_mono fun w ↦
                hhInf_liminf_le _ k_seq _ hk_tend (hz'_tend.sub_const (w : ℝ))
          _ ≤ _ := lintegral_liminf_le fun j ↦ ENNReal.measurable_ofReal.comp
                ((hh_cont (φ (k_seq j))).measurable.comp
                  (measurable_const.sub NNReal.continuous_coe.measurable))
      have hlim_le : Filter.liminf (fun j ↦ ∫⁻ w : ℝ≥0,
            ENNReal.ofReal (h (φ (k_seq j)) (z' j - (w : ℝ))) ∂ν) atTop ≤
          ENNReal.ofReal (ρ_star + a_val - L x + (ε : ℝ)) := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [Metric.tendsto_nhds.mp hU_tend (ε : ℝ) hε_r] with j hj
        rw [Real.dist_eq] at hj
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_h (φ (k_seq j)) (z' j))
          (Eventually.of_forall fun w ↦ hh_nn _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [hI'_le j, le_abs_self
          ((ρ (φ (k_seq j)) + a_val + 1 / ((j : ℝ) + 1) - L (z' j)) / β (φ (k_seq j)) -
            (ρ_star + a_val - L x))]
      calc ENNReal.ofReal (L x) + ∫⁻ w : ℝ≥0, hInf (x - (w : ℝ)) ∂ν
          ≤ ENNReal.ofReal (L x) + ENNReal.ofReal (ρ_star + a_val - L x + (ε : ℝ)) :=
            add_le_add le_rfl (hfatou.trans hlim_le)
        _ ≤ ENNReal.ofReal (ρ_star + a_val + (ε : ℝ)) := by
            rw [← ENNReal.ofReal_add (hL_nn x) (by linarith)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal ρ_star + hInf x + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (add_nonneg hρ_star_nn ha_nn) ε.coe_nonneg,
              ENNReal.ofReal_add hρ_star_nn ha_nn, ha_eq, ENNReal.ofReal_coe_nnreal]
  refine ⟨s_star, S_star, ρ_star, hInf, fun k ↦ β (φ k), hsS_star, hρ_star_nn, hm_hInf,
    hhInf_lt_top, hsuper, fun k ↦ hβ_mem (φ k), h1mβ_tend, fun x ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hρ_tend ε hε] with k hk
  rw [Real.dist_eq] at hk
  have hle_Vx : ρ (φ k) ≤ (1 - β (φ k)) * discBellmanVal K (β (φ k)) L ν x :=
    mul_le_mul_of_nonneg_left (hV_min (φ k) x) (sub_nonneg.mpr (hβ_mem (φ k)).2.le)
  linarith [neg_abs_le (ρ (φ k) - ρ_star)]

/-- Finite-horizon Abelian-Cesàro inequality: if nonnegative stage terms `a : ℕ → ℝ` have partial
sums `∑_{k < n} a k ≤ S₀ + n * C` (`0 ≤ S₀`, `0 ≤ C`) for all `n : ℕ`, then for every
`β ∈ [0, 1)` and horizon `M_hor : ℕ`,
`(1 - β) * ∑_{k < M_hor} β^k * a k ≤ (1 - β) * S₀ + C`. -/
theorem abelian_cesaro_bound {a : ℕ → ℝ} {S₀ C β : ℝ}
    (hS₀ : 0 ≤ S₀) (hC : 0 ≤ C) (hβ : β ∈ Set.Ico 0 1)
    (hpart : ∀ n : ℕ, (∑ k ∈ Finset.range n, a k) ≤ S₀ + (n : ℝ) * C) (M_hor : ℕ) :
    (1 - β) * (∑ k ∈ Finset.range M_hor, β ^ k * a k) ≤ (1 - β) * S₀ + C := by
  have h1m : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2.le
  rcases M_hor with _ | M
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]; positivity
  let P : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, a k
  have h_byparts : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), β ^ k * a k =
      (1 - β) * (∑ k ∈ Finset.range m, β ^ k * P (k + 1)) + β ^ m * P (m + 1) := by
    intro m
    induction m with
    | zero => simp [P]
    | succ m ih =>
      have ha_diff : ∀ j, a j = P (j + 1) - P j := fun j ↦ by simp [P, Finset.sum_range_succ]
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ha_diff (m + 1), pow_succ]
      ring
  have h_geom : ∀ m : ℕ, (1 - β) * (∑ k ∈ Finset.range m, β ^ k) = 1 - β ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h_arith_geom : ∀ m : ℕ,
      (1 - β) ^ 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) * β ^ k) +
        (1 - β) * ((m : ℝ) + 1) * β ^ m = 1 - β ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      calc (1 - β) ^ 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) * β ^ k) +
            (1 - β) ^ 2 * (((m : ℝ) + 1) * β ^ m) +
            (1 - β) * (((m + 1 : ℕ) : ℝ) + 1) * β ^ (m + 1)
          = ((1 - β) ^ 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) * β ^ k) +
              (1 - β) * ((m : ℝ) + 1) * β ^ m) +
            ((1 - β) ^ 2 * (((m : ℝ) + 1) * β ^ m) +
              (1 - β) * (((m + 1 : ℕ) : ℝ) + 1) * (β ^ m * β) -
              (1 - β) * ((m : ℝ) + 1) * β ^ m) := by rw [pow_succ]; ring
        _ = (1 - β ^ (m + 1)) + (β ^ (m + 1) - β ^ (m + 2)) := by
              rw [ih]; push_cast; rw [pow_succ, pow_succ]; ring
        _ = 1 - β ^ (m + 2) := by ring
  have hsum_le : ∑ k ∈ Finset.range (M + 1), β ^ k * a k ≤
      (1 - β) * (∑ k ∈ Finset.range M, β ^ k * (S₀ + ((k : ℝ) + 1) * C)) +
        β ^ M * (S₀ + ((M : ℝ) + 1) * C) := by
    rw [h_byparts M]
    refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (by simpa [P] using hpart (k + 1)) (pow_nonneg hβ.1 k)) h1m)
      (mul_le_mul_of_nonneg_left (by simpa [P] using hpart (M + 1)) (pow_nonneg hβ.1 M))
  have h_alg : (1 - β) * ((1 - β) * (∑ k ∈ Finset.range M, β ^ k * (S₀ + ((k : ℝ) + 1) * C)) +
      β ^ M * (S₀ + ((M : ℝ) + 1) * C)) =
      S₀ * ((1 - β) * ((1 - β) * ∑ k ∈ Finset.range M, β ^ k) + (1 - β) * β ^ M) +
      C * ((1 - β) ^ 2 * (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * β ^ k) +
        (1 - β) * ((M : ℝ) + 1) * β ^ M) := by
    have hsplit : (∑ k ∈ Finset.range M, β ^ k * (S₀ + ((k : ℝ) + 1) * C)) =
        S₀ * (∑ k ∈ Finset.range M, β ^ k) +
        C * (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * β ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]; ring
  calc (1 - β) * (∑ k ∈ Finset.range (M + 1), β ^ k * a k)
      ≤ (1 - β) * ((1 - β) * (∑ k ∈ Finset.range M, β ^ k * (S₀ + ((k : ℝ) + 1) * C)) +
          β ^ M * (S₀ + ((M : ℝ) + 1) * C)) := mul_le_mul_of_nonneg_left hsum_le h1m
    _ = (1 - β) * S₀ + C * (1 - β ^ (M + 1)) := by
          rw [h_alg, h_geom M, h_arith_geom M]; ring
    _ ≤ (1 - β) * S₀ + C * 1 := by
          gcongr; linarith [pow_nonneg hβ.1 (M + 1)]
    _ = (1 - β) * S₀ + C := by ring

/-- Concrete non-vacuity witness: the fair Bernoulli step law `(1/2) δ₀ + (1/2) δ₁` on `ℝ≥0` with
setup cost `K = 1` and quadratic holding cost `r(z) = z^2` satisfies all hypotheses of
`vanishing_discount_sS_envelope` and admits a finite superharmonic relative value envelope. -/
theorem bernoulliStepLaw_vanishing_discount_witness :
    let ν : Measure ℝ≥0 := ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) + ((1 / 2 : ℝ≥0∞) • Measure.dirac 1)
    ∃ s_star S_star ρ_star : ℝ, ∃ hInf : ℝ → ℝ≥0∞,
      s_star ≤ S_star ∧ 0 ≤ ρ_star ∧ (∀ u, hInf u < ⊤) ∧
      ∀ x : ℝ,
        let y := if x < s_star then S_star else x
        ENNReal.ofReal ((if x < y then (1 : ℝ) else 0) +
            expectedHoldingCost (twoLocationBernoulliProblem.r 0) ν y) +
            ∫⁻ w : ℝ≥0, hInf (y - (w : ℝ)) ∂ν ≤
          ENNReal.ofReal ρ_star + hInf x := by
  intro ν
  obtain ⟨_, hr, _, _, _⟩ := twoLocationBernoulliProblem_regular
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, ENNReal.add_halves]
  have hbdd_NN : ∃ M₀ : ℝ≥0, ∀ᵐ w : ℝ≥0 ∂ν, w ≤ M₀ := by
    refine ⟨1, ?_⟩
    rw [ae_iff]
    simp [ν]
  have hbdd_R : ∃ B : ℝ, ∀ᵐ w : ℝ≥0 ∂ν, (w : ℝ) ≤ B := by
    obtain ⟨M₀, hM₀⟩ := hbdd_NN
    refine ⟨M₀, ?_⟩
    filter_upwards [hM₀] with w hw using by exact_mod_cast hw
  have hmean_pos : 0 < ∫ w : ℝ≥0, (w : ℝ) ∂ν := by
    have h1 : (∫⁻ w : ℝ≥0, ENNReal.ofReal (w : ℝ) ∂ν) = 1 / 2 := by
      have hm_f : Measurable (fun w : ℝ≥0 ↦ ENNReal.ofReal (w : ℝ)) :=
        ENNReal.measurable_ofReal.comp NNReal.continuous_coe.measurable
      dsimp only [ν]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hm_f, lintegral_dirac' _ hm_f]
      simp
    obtain ⟨M₀, hM₀⟩ := hbdd_NN
    have hint : Integrable (fun w : ℝ≥0 ↦ (w : ℝ)) ν := by
      refine Integrable.of_bound NNReal.continuous_coe.measurable.aestronglyMeasurable M₀ ?_
      filter_upwards [hM₀] with w hw
      rw [Real.norm_of_nonneg w.coe_nonneg]
      exact_mod_cast hw
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w ↦ w.coe_nonneg)
      hint.aestronglyMeasurable, h1]
    norm_num
  obtain ⟨s_star, S_star, ρ_star, hInf, _, hsS, hρ, _, hfin, hsup, _, _, _⟩ :=
    vanishing_discount_sS_envelope zero_le_one (hr 0) hbdd_R hbdd_NN hmean_pos
  exact ⟨s_star, S_star, ρ_star, hInf, hsS, hρ, hfin, hsup⟩

end VanishingDiscount

end Optimization.InventoryControl
