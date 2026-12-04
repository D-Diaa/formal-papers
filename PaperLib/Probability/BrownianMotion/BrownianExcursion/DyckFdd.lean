module

public import PaperLib.Probability.BrownianMotion.BrownianExcursion.DyckFddLocal
public import PaperLib.Probability.FunctionalLimit.PathConvergence

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Finite-Dimensional Weak Convergence of Uniform Dyck Excursions

This module proves that the finite-dimensional distributions of `uniformDyckMeasure n` at any
finite set of interior times `I ⊆ Set.Ioo (0 : unitInterval) 1` converge weakly as `n → ∞` to the
corresponding finite-dimensional distributions of `stdBrownianExcursionMeasure`:

1. **Riemann-sum convergence on compact boxes (`tendsto_riemann_box`)**:
   covering `∏ [δ, M]` with pairwise disjoint parity-aligned hypercubes of side `2 / √(2 * n)` and
   applying `uniform_dyckFddMass_ratio` yields
   `∑_{a ∈ gridBox n t δ M} h(a / √(2 * n)) * dyckFddMass n t a →`
   `∫_{∏ [δ, M]} h * excursionDensity t`.
2. **Tail exhaustion and weak convergence (`tendsto_map_evalFinset_uniformDyckMeasure`)**:
   taking `h = 1` exhausts total mass on large compact boxes; combining with the `1 / √(2 * n)`
   polygonal interpolation error (`abs_dyckExcursion_sub_walk_le`) and
   `map_eval_stdBrownianExcursionMeasure_eq_withDensity` proves weak convergence of `evalFinset I`
   marginals for all finite interior time sets `I ⊆ Set.Ioo (0 : unitInterval) 1`.

## Main declarations

* `ProbabilityTheory.tendsto_map_evalFinset_uniformDyckMeasure`.

## References

* D. Aldous, *The Continuum Random Tree. III*, Ann. Probab. 21 (1993), 248–289,
  DOI:10.1214/aop/1176989404.
* W. D. Kaigh, *An invariance principle for random walk conditioned by a late return to zero*,
  Ann. Probab. 4 (1976), 115–121, DOI:10.1214/aop/1176996188.
* L. Takács, *A Bernoulli excursion and its various applications*, Adv. Appl. Probab. 23 (1991),
  557–585, DOI:10.1017/s0001867800023739.

## Tags

Dyck excursion, finite-dimensional distributions, Riemann sum, weak convergence
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace PaperLib.BrownianExcursion

/-! ### 3. Riemann-Sum Convergence on Compact Positive Boxes -/

private def gridCoord (n k : ℕ) (δ M : ℝ) : Finset ℕ :=
  (Finset.range (2 * n + 1)).filter fun a ↦
    (k + a) % 2 = 0 ∧
      δ ≤ (a : ℝ) / Real.sqrt (2 * (n : ℝ)) ∧ (a : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ M

private def gridBox (n : ℕ) {m : ℕ} (t : Fin (m + 1) → unitInterval) (δ M : ℝ) :
    Finset (Fin (m + 1) → ℕ) :=
  Fintype.piFinset fun i ↦ gridCoord n ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ δ M

private def gridCell (n : ℕ) {m : ℕ} (a : Fin (m + 1) → ℕ) : Set (Fin (m + 1) → ℝ) :=
  Set.univ.pi fun i ↦
    Set.Ico (((a i : ℝ) - 1) / Real.sqrt (2 * (n : ℝ)))
      (((a i : ℝ) + 1) / Real.sqrt (2 * (n : ℝ)))

private lemma pairwiseDisjoint_gridCell (n : ℕ) {m : ℕ} (t : Fin (m + 1) → unitInterval)
    (δ M : ℝ) :
    Set.PairwiseDisjoint (gridBox n t δ M : Set (Fin (m + 1) → ℕ)) (gridCell n) := by
  intro a ha b hb hab
  have ha' : a ∈ gridBox n t δ M := Finset.mem_coe.mp ha
  have hb' : b ∈ gridBox n t δ M := Finset.mem_coe.mp hb
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  have hex : ∃ i, a i ≠ b i := by
    by_contra hall
    push Not at hall
    exact hab (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hai := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha' i)).right.left
  have hbi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hb' i)).right.left
  have hxa_i := hxa i (Set.mem_univ i)
  have hxb_i := hxb i (Set.mem_univ i)
  have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := by
    by_contra hle
    have h0 : Real.sqrt (2 * (n : ℝ)) = 0 := le_antisymm (le_of_not_gt hle) (Real.sqrt_nonneg _)
    simp [h0] at hxa_i
  have h1 : (a i : ℝ) - 1 < (b i : ℝ) + 1 := by
    have := lt_of_le_of_lt hxa_i.left hxb_i.right
    exact (div_lt_div_iff_of_pos_right hsq_pos).mp this
  have h2 : (b i : ℝ) - 1 < (a i : ℝ) + 1 := by
    have := lt_of_le_of_lt hxb_i.left hxa_i.right
    exact (div_lt_div_iff_of_pos_right hsq_pos).mp this
  have h1nat : a i < b i + 2 := by
    exact_mod_cast (by push_cast; linarith : (a i : ℝ) < ((b i + 2 : ℕ) : ℝ))
  have h2nat : b i < a i + 2 := by
    exact_mod_cast (by push_cast; linarith : (b i : ℝ) < ((a i + 2 : ℕ) : ℝ))
  omega

private lemma volume_gridCell {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (a : Fin (m + 1) → ℕ) :
    (volume (gridCell n a)).toReal = (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) := by
  have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * n))
  unfold gridCell
  rw [Real.volume_pi_Ico_toReal]
  · simp_rw [show ∀ i : Fin (m + 1),
      ((a i : ℝ) + 1) / Real.sqrt (2 * (n : ℝ)) - ((a i : ℝ) - 1) / Real.sqrt (2 * (n : ℝ)) =
        2 / Real.sqrt (2 * (n : ℝ)) from fun i ↦ by ring]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i
    exact div_le_div_of_nonneg_right (by linarith) hsq_pos.le

private lemma tendsto_riemann_box {m : ℕ} {t : Fin (m + 1) → unitInterval}
    (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ)) (ht1 : (t (Fin.last m) : ℝ) < 1)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ < M)
    {h : (Fin (m + 1) → ℝ) → ℝ} (hh : Continuous h) :
    Tendsto
      (fun n : ℕ ↦ ∑ a ∈ gridBox n t δ M,
        h (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a)
      atTop
      (𝓝 (∫ x in Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Icc δ M),
        h x * excursionDensity t x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc δ M
  let B_big : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (δ / 2) (M + 1)
  have hB_big_compact : IsCompact B_big := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let φ : (Fin (m + 1) → ℝ) → ℝ := fun x ↦ h x * excursionDensity t x
  have hB_big_pos : B_big ⊆ {x : Fin (m + 1) → ℝ | ∀ i, 0 < x i} := fun x hx i ↦
    lt_of_lt_of_le (by positivity) (hx i (Set.mem_univ i)).left
  have hφ_cont : ContinuousOn φ B_big :=
    hh.continuousOn.mul ((continuousOn_excursionDensity t).mono hB_big_pos)
  have hh_bd : ∃ K_h : ℝ, 0 < K_h ∧ ∀ x ∈ B_big, |h x| ≤ K_h := by
    obtain ⟨C, hC⟩ := hB_big_compact.exists_bound_of_continuousOn hh.continuousOn
    exact ⟨max C 1, by positivity, fun x hx ↦
      (Real.norm_eq_abs (h x) ▸ hC x hx).trans (le_max_left _ _)⟩
  obtain ⟨K_h, hKh_pos, hKh⟩ := hh_bd
  have hφ_bd : ∃ K_φ : ℝ, 0 < K_φ ∧ ∀ x ∈ B_big, |φ x| ≤ K_φ := by
    obtain ⟨C, hC⟩ := hB_big_compact.exists_bound_of_continuousOn hφ_cont
    exact ⟨max C 1, by positivity, fun x hx ↦
      (Real.norm_eq_abs (φ x) ▸ hC x hx).trans (le_max_left _ _)⟩
  obtain ⟨K_φ, hKφ_pos, hKφ⟩ := hφ_bd
  have hV_big : 0 < (volume B_big).toReal + 1 := by positivity
  set V : ℝ := (volume B_big).toReal + 1
  -- Uniform continuity of `φ` on compact `B_big`
  have huc := hB_big_compact.uniformContinuousOn_of_continuous hφ_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r_uc, hr_uc_pos, hr_uc⟩ := huc (ε / (3 * V)) (by positivity)
  -- Uniform local CLT ratio bound
  obtain ⟨N_clt, hN_clt⟩ := uniform_dyckFddMass_ratio ht ht0 ht1 hδ hδM.le
    (show 0 < ε / (3 * K_h * V) by positivity)
  -- Shrinking shell volume `(M - δ + 2 s)^(m+1) - (M - δ - 4 s)^(m+1) → 0`
  have hshell_tend : Tendsto (fun s : ℝ ↦ (M - δ + 2 * s) ^ (m + 1) - (M - δ - 4 * s) ^ (m + 1))
      (𝓝 0) (𝓝 0) := by
    have hcont : Continuous
        (fun s : ℝ ↦ (M - δ + 2 * s) ^ (m + 1) - (M - δ - 4 * s) ^ (m + 1)) := by
      fun_prop
    simpa using hcont.tendsto 0
  obtain ⟨r_sh, hr_sh_pos, hr_sh⟩ := Metric.tendsto_nhds_nhds.mp hshell_tend
    (ε / (3 * K_φ)) (by positivity)
  set r_s : ℝ := min (min (δ / 4) ((M - δ) / 8)) (min (min 1 (r_uc / 2)) (min r_sh (1 / (M + 2))))
  have hM_pos : 0 < M := lt_trans hδ hδM
  have hrs_pos : 0 < r_s :=
    lt_min (lt_min (by positivity) (by linarith))
      (lt_min (lt_min zero_lt_one (by positivity)) (lt_min hr_sh_pos (by positivity)))
  obtain ⟨N_s, hN_s⟩ := Metric.tendsto_atTop.mp tendsto_inv_sqrt_two_mul r_s hrs_pos
  refine ⟨max (max N_clt N_s) 2, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr hn_pos
  set s_n : ℝ := 1 / Real.sqrt (2 * (n : ℝ))
  have hsn_pos : 0 < s_n := by positivity
  have hsn_lt : s_n < r_s := by
    have h := hN_s n (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos hsn_pos] at h
  have hsn_δ : s_n < δ / 4 := lt_of_lt_of_le hsn_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hsn_Mδ : s_n < (M - δ) / 8 :=
    lt_of_lt_of_le hsn_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hsn_1 : s_n < 1 := lt_of_lt_of_le hsn_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hsn_uc : s_n < r_uc / 2 := lt_of_lt_of_le hsn_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hsn_sh : s_n < r_sh := lt_of_lt_of_le hsn_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hsn_M2 : s_n < 1 / (M + 2) := lt_of_lt_of_le hsn_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  let U : Set (Fin (m + 1) → ℝ) := ⋃ a ∈ gridBox n t δ M, gridCell n a
  let B_in : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (δ + 2 * s_n) (M - 2 * s_n)
  let B_out : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (δ - s_n) (M + s_n)
  have hcell_sub_out : ∀ a ∈ gridBox n t δ M, gridCell n a ⊆ B_out := by
    intro a ha x hx i _
    have hai := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha i)).right.right
    have hxi := hx i (Set.mem_univ i)
    dsimp only at hxi
    have hlo_eq : ((a i : ℝ) - 1) / Real.sqrt (2 * (n : ℝ)) =
        (a i : ℝ) / Real.sqrt (2 * (n : ℝ)) - s_n := by dsimp [s_n]; ring
    have hhi_eq : ((a i : ℝ) + 1) / Real.sqrt (2 * (n : ℝ)) =
        (a i : ℝ) / Real.sqrt (2 * (n : ℝ)) + s_n := by dsimp [s_n]; ring
    rw [hlo_eq, hhi_eq] at hxi
    exact ⟨by linarith [hai.left, hxi.left], by linarith [hai.right, hxi.right]⟩
  have hU_sub_out : U ⊆ B_out := Set.iUnion₂_subset hcell_sub_out
  have hout_sub_big : B_out ⊆ B_big := fun x hx i _ ↦
    ⟨by linarith [(hx i (Set.mem_univ i)).left], by linarith [(hx i (Set.mem_univ i)).right]⟩
  have hB_sub_out : B ⊆ B_out := fun x hx i _ ↦
    ⟨by linarith [(hx i (Set.mem_univ i)).left], by linarith [(hx i (Set.mem_univ i)).right]⟩
  have hin_sub_B : B_in ⊆ B := fun x hx i _ ↦
    ⟨by linarith [(hx i (Set.mem_univ i)).left], by linarith [(hx i (Set.mem_univ i)).right]⟩
  have hin_sub_U : B_in ⊆ U := by
    intro x hx
    let a : Fin (m + 1) → ℕ := fun i ↦
      let p : ℕ := ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ % 2
      2 * ⌊(x i * Real.sqrt (2 * (n : ℝ)) + 1 - (p : ℝ)) / 2⌋₊ + p
    have ha_mem : a ∈ gridBox n t δ M := by
      rw [gridBox, Fintype.mem_piFinset]
      intro i
      rw [gridCoord, Finset.mem_filter, Finset.mem_range]
      set p : ℕ := ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ % 2
      have hp_le : p ≤ 1 := by omega
      have hxi := hx i (Set.mem_univ i)
      have hu_ge : 2 ≤ x i * Real.sqrt (2 * (n : ℝ)) := by
        have h1 : 2 * s_n ≤ x i := by linarith [hxi.left]
        have := mul_le_mul_of_nonneg_right h1 hsq_pos.le
        have heq : 2 * s_n * Real.sqrt (2 * (n : ℝ)) = 2 := by
          dsimp [s_n]; field_simp [hsq_pos.ne']
        linarith
      have harg_nn : 0 ≤ (x i * Real.sqrt (2 * (n : ℝ)) + 1 - (p : ℝ)) / 2 := by
        have : (p : ℝ) ≤ 1 := by exact_mod_cast hp_le
        linarith
      have hfl_le := Nat.floor_le harg_nn
      have hfl_gt := Nat.lt_floor_add_one ((x i * Real.sqrt (2 * (n : ℝ)) + 1 - (p : ℝ)) / 2)
      have ha_real : (a i : ℝ) =
          2 * (⌊(x i * Real.sqrt (2 * (n : ℝ)) + 1 - (p : ℝ)) / 2⌋₊ : ℝ) + (p : ℝ) := by
        dsimp [a, p]; push_cast; ring
      have ha_lo_u : x i * Real.sqrt (2 * (n : ℝ)) - 1 < (a i : ℝ) := by linarith
      have ha_hi_u : (a i : ℝ) ≤ x i * Real.sqrt (2 * (n : ℝ)) + 1 := by linarith
      have ha_div_lo : δ ≤ (a i : ℝ) / Real.sqrt (2 * (n : ℝ)) := by
        have : x i - s_n < (a i : ℝ) / Real.sqrt (2 * (n : ℝ)) := by
          rw [lt_div_iff₀ hsq_pos]
          have : (x i - s_n) * Real.sqrt (2 * (n : ℝ)) = x i * Real.sqrt (2 * (n : ℝ)) - 1 := by
            dsimp [s_n]; field_simp [hsq_pos.ne']
          linarith
        linarith [hxi.left]
      have ha_div_hi : (a i : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ M := by
        have : (a i : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ x i + s_n := by
          rw [div_le_iff₀ hsq_pos]
          have : (x i + s_n) * Real.sqrt (2 * (n : ℝ)) = x i * Real.sqrt (2 * (n : ℝ)) + 1 := by
            dsimp [s_n]; field_simp [hsq_pos.ne']
          linarith
        linarith [hxi.right]
      have ha_lt_2n : a i < 2 * n + 1 := by
        have hM_lt : M < Real.sqrt (2 * (n : ℝ)) := by
          have := (div_lt_div_iff₀ hsq_pos (by positivity : (0 : ℝ) < M + 2)).mp hsn_M2
          linarith
        have hreal_lt : (a i : ℝ) < (2 * n + 1 : ℝ) := by
          have h1 : (a i : ℝ) ≤ M * Real.sqrt (2 * (n : ℝ)) := (div_le_iff₀ hsq_pos).mp ha_div_hi
          have h2 : M * Real.sqrt (2 * (n : ℝ)) ≤
              Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hM_lt.le hsq_pos.le
          rw [Real.mul_self_sqrt hn_pos.le] at h2
          linarith
        exact_mod_cast hreal_lt
      exact ⟨ha_lt_2n, by dsimp [a, p]; omega, ha_div_lo, ha_div_hi⟩
    refine Set.mem_iUnion₂.mpr ⟨a, ha_mem, fun i _ ↦ ?_⟩
    set p : ℕ := ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ % 2
    have hp_le : p ≤ 1 := by omega
    have hxi := hx i (Set.mem_univ i)
    have hu_ge : 2 ≤ x i * Real.sqrt (2 * (n : ℝ)) := by
      have h1 : 2 * s_n ≤ x i := by linarith [hxi.left]
      have := mul_le_mul_of_nonneg_right h1 hsq_pos.le
      have heq : 2 * s_n * Real.sqrt (2 * (n : ℝ)) = 2 := by
        dsimp [s_n]; field_simp [hsq_pos.ne']
      linarith
    have harg_nn : 0 ≤ (x i * Real.sqrt (2 * (n : ℝ)) + 1 - (p : ℝ)) / 2 := by
      have : (p : ℝ) ≤ 1 := by exact_mod_cast hp_le
      linarith
    have hfl_le := Nat.floor_le harg_nn
    have hfl_gt := Nat.lt_floor_add_one ((x i * Real.sqrt (2 * (n : ℝ)) + 1 - (p : ℝ)) / 2)
    have ha_real : (a i : ℝ) =
        2 * (⌊(x i * Real.sqrt (2 * (n : ℝ)) + 1 - (p : ℝ)) / 2⌋₊ : ℝ) + (p : ℝ) := by
      dsimp [a, p]; push_cast; ring
    constructor
    · rw [div_le_iff₀ hsq_pos]; linarith
    · rw [lt_div_iff₀ hsq_pos]; linarith
  -- Measurability & integrability of `φ` on `B_big` and cells
  have hcell_meas : ∀ a : Fin (m + 1) → ℕ, MeasurableSet (gridCell n a) := fun a ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun a _ ↦ hcell_meas a
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB_in_meas : MeasurableSet B_in := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB_out_meas : MeasurableSet B_out := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hφ_int_big : IntegrableOn φ B_big volume :=
    hφ_cont.integrableOn_compact hB_big_compact
  -- Step 1: Total cell volume `∑ vol(cell a) = (volume U).toReal ≤ (volume B_big).toReal`
  have hU_vol_eq : (volume U).toReal =
      ∑ a ∈ gridBox n t δ M, (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) := by
    have hdisj := pairwiseDisjoint_gridCell n t δ M
    rw [measure_biUnion_finset hdisj (fun a _ ↦ hcell_meas a),
      ENNReal.toReal_sum (fun a _ ↦ by
        exact ne_of_lt (lt_of_le_of_lt (measure_mono ((hcell_sub_out a ‹_›).trans hout_sub_big))
          hB_big_compact.measure_lt_top))]
    exact Finset.sum_congr rfl fun a _ ↦ volume_gridCell hn1 a
  have hU_vol_le : (volume U).toReal ≤ V := by
    have h1 : (volume U).toReal ≤ (volume B_big).toReal :=
      ENNReal.toReal_mono hB_big_compact.measure_lt_top.ne
        (measure_mono (hU_sub_out.trans hout_sub_big))
    linarith
  -- Step 2: Local CLT error `≤ ε / 3`
  have hpart1 :
      |∑ a ∈ gridBox n t δ M, h (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a -
        ∑ a ∈ gridBox n t δ M, φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
          (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1)| ≤ ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ gridBox n t δ M,
        |h (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a -
          φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
            (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1)| ≤
          (ε / (3 * V)) * (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) := by
      intro a ha
      set xa : Fin (m + 1) → ℝ := fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))
      have hxa_big : xa ∈ B_big := fun i _ ↦ by
        have hai := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha i)).right.right
        exact ⟨by linarith [hai.left], by linarith [hai.right]⟩
      have hclt := hN_clt n (by omega) a
        (fun i ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha i)).right.left)
        (fun i ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha i)).right.right.left)
        (fun i ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha i)).right.right.right)
      have hpow_pos : 0 < (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) := by positivity
      have hrew : h xa * dyckFddMass n t a - φ xa * (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) =
          h xa * (dyckFddMass n t a / (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) -
            excursionDensity t xa) * (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) := by
        dsimp [φ]; field_simp [hpow_pos.ne']
      rw [hrew, abs_mul, abs_mul, abs_of_pos hpow_pos]
      calc |h xa| * |dyckFddMass n t a / (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) -
              excursionDensity t xa| * (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1)
          ≤ K_h * (ε / (3 * K_h * V)) * (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hKh xa hxa_big) hclt (abs_nonneg _) hKh_pos.le) hpow_pos.le
        _ = (ε / (3 * V)) * (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) := by
            field_simp [hKh_pos.ne', hV_big.ne']
    calc ∑ a ∈ gridBox n t δ M,
          |h (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a -
            φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
              (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1)|
        ≤ ∑ _a ∈ gridBox n t δ M, (ε / (3 * V)) * (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) :=
          Finset.sum_le_sum hterm
      _ = (ε / (3 * V)) * (volume U).toReal := by rw [← Finset.mul_sum, hU_vol_eq]
      _ ≤ (ε / (3 * V)) * V := mul_le_mul_of_nonneg_left hU_vol_le (by positivity)
      _ = ε / 3 := by field_simp [hV_big.ne']
  -- Step 3: Riemann-sum cell approximation `|∑ φ(xa) * vol - ∫_U φ| ≤ ε / 3`
  have hpart2 :
      |∑ a ∈ gridBox n t δ M, φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
          (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) - ∫ x in U, φ x| ≤ ε / 3 := by
    have hdisj := pairwiseDisjoint_gridCell n t δ M
    have hint_cell : ∀ a ∈ gridBox n t δ M, IntegrableOn φ (gridCell n a) volume := fun a ha ↦
      hφ_int_big.mono_set ((hcell_sub_out a ha).trans hout_sub_big)
    rw [integral_biUnion_finset (gridBox n t δ M) (fun a _ ↦ hcell_meas a) hdisj hint_cell,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ gridBox n t δ M,
        |φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
            (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) - ∫ x in gridCell n a, φ x| ≤
          (ε / (3 * V)) * (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) := by
      intro a ha
      set xa : Fin (m + 1) → ℝ := fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))
      have hxa_big : xa ∈ B_big := fun i _ ↦ by
        have hai := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha i)).right.right
        exact ⟨by linarith [hai.left], by linarith [hai.right]⟩
      have hconst_int : φ xa * (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) =
          ∫ _x in gridCell n a, φ xa := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_gridCell hn1 a, mul_comm]
      rw [hconst_int, ← integral_sub (integrableOn_const (hs :=
        (lt_of_le_of_lt (measure_mono ((hcell_sub_out a ha).trans hout_sub_big))
          hB_big_compact.measure_lt_top).ne)) (hint_cell a ha)]
      have hpt : ∀ x ∈ gridCell n a, ‖φ xa - φ x‖ ≤ ε / (3 * V) := fun x hx ↦ by
        have hx_big : x ∈ B_big := hout_sub_big (hcell_sub_out a ha hx)
        have hdist : dist xa x < r_uc := by
          refine lt_of_le_of_lt ?_ (show s_n < r_uc by linarith)
          rw [dist_pi_le_iff hsn_pos.le]
          intro i
          rw [Real.dist_eq, abs_le]
          have hxi := hx i (Set.mem_univ i)
          dsimp only at hxi
          have hlo_eq : ((a i : ℝ) - 1) / Real.sqrt (2 * (n : ℝ)) = xa i - s_n := by
            dsimp [xa, s_n]; ring
          have hhi_eq : ((a i : ℝ) + 1) / Real.sqrt (2 * (n : ℝ)) = xa i + s_n := by
            dsimp [xa, s_n]; ring
          rw [hlo_eq, hhi_eq] at hxi
          exact ⟨by linarith [hxi.right], by linarith [hxi.left]⟩
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hr_uc xa hxa_big x hx_big hdist).le
      have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (lt_of_le_of_lt (measure_mono ((hcell_sub_out a ha).trans hout_sub_big))
          (hB_big_compact.measure_lt_top (μ := volume))) hpt
      rwa [Real.norm_eq_abs, Measure.real_def, volume_gridCell hn1 a] at hbd
    calc ∑ a ∈ gridBox n t δ M,
          |φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
              (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) - ∫ x in gridCell n a, φ x|
        ≤ ∑ _a ∈ gridBox n t δ M, (ε / (3 * V)) * (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) :=
          Finset.sum_le_sum hterm
      _ = (ε / (3 * V)) * (volume U).toReal := by rw [← Finset.mul_sum, hU_vol_eq]
      _ ≤ (ε / (3 * V)) * V := mul_le_mul_of_nonneg_left hU_vol_le (by positivity)
      _ = ε / 3 := by field_simp [hV_big.ne']
  -- Step 4: Boundary shell error `|∫_U φ - ∫_B φ| < ε / 3`
  have hpart3_lt : |(∫ x in U, φ x) - ∫ x in B, φ x| < ε / 3 := by
    have hU_int : IntegrableOn φ U volume := hφ_int_big.mono_set (hU_sub_out.trans hout_sub_big)
    have hB_int : IntegrableOn φ B volume := hφ_int_big.mono_set (hB_sub_out.trans hout_sub_big)
    have hUB_sub : U \ B ⊆ B_out \ B_in := Set.sdiff_subset_sdiff hU_sub_out hin_sub_B
    have hBU_sub : B \ U ⊆ B_out \ B_in := Set.sdiff_subset_sdiff hB_sub_out hin_sub_U
    have hshell_vol : (volume (B_out \ B_in)).toReal =
        (M - δ + 2 * s_n) ^ (m + 1) - (M - δ - 4 * s_n) ^ (m + 1) := by
      have hin_sub_out : B_in ⊆ B_out := hin_sub_B.trans hB_sub_out
      have hfin_in : volume B_in ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (hin_sub_out.trans hout_sub_big))
          hB_big_compact.measure_lt_top).ne
      have hfin_out : volume B_out ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hout_sub_big) hB_big_compact.measure_lt_top).ne
      rw [measure_sdiff hin_sub_out hB_in_meas.nullMeasurableSet hfin_in,
        ENNReal.toReal_sub_of_le (measure_mono hin_sub_out) hfin_out]
      have hv_out : (volume B_out).toReal = (M - δ + 2 * s_n) ^ (m + 1) := by
        dsimp [B_out]
        rw [Set.pi_univ_Icc, Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
        ring
      have hv_in : (volume B_in).toReal = (M - δ - 4 * s_n) ^ (m + 1) := by
        dsimp [B_in]
        rw [Set.pi_univ_Icc, Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
        ring
      rw [hv_out, hv_in]
    have hshell_lt : (volume (B_out \ B_in)).toReal < ε / (3 * K_φ) := by
      rw [hshell_vol]
      have h := hr_sh (show dist s_n 0 < r_sh by rwa [Real.dist_eq, sub_zero, abs_of_pos hsn_pos])
      rw [Real.dist_eq, sub_zero] at h
      exact (le_abs_self _).trans_lt h
    have hdiff_eq : (∫ x in U, φ x) - (∫ x in B, φ x) =
        (∫ x in U \ B, φ x) - (∫ x in B \ U, φ x) := by
      have h1 : (∫ x in U, φ x) = (∫ x in U ∩ B, φ x) + (∫ x in U \ B, φ x) := by
        rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
          (hU_meas.diff hB_meas) (hU_int.mono_set Set.inter_subset_left)
          (hU_int.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
      have h2 : (∫ x in B, φ x) = (∫ x in U ∩ B, φ x) + (∫ x in B \ U, φ x) := by
        rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_left)
          (hB_meas.diff hU_meas) (hB_int.mono_set Set.inter_subset_right)
          (hB_int.mono_set Set.sdiff_subset), Set.inter_comm U B, Set.inter_union_sdiff]
      linarith
    have hb1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := U \ B) (C := K_φ)
      (lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans (hU_sub_out.trans hout_sub_big)))
        (hB_big_compact.measure_lt_top (μ := volume)))
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hKφ x (hout_sub_big (hU_sub_out hx.left)))
    have hb2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := B \ U) (C := K_φ)
      (lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans (hB_sub_out.trans hout_sub_big)))
        (hB_big_compact.measure_lt_top (μ := volume)))
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hKφ x (hout_sub_big (hB_sub_out hx.left)))
    rw [Real.norm_eq_abs, Measure.real_def] at hb1 hb2
    have hdisj_diff : Disjoint (U \ B) (B \ U) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.right h1.left
    have hunion_sub : (U \ B) ∪ (B \ U) ⊆ B_out \ B_in := Set.union_subset hUB_sub hBU_sub
    have hfin_sh : volume (B_out \ B_in) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans hout_sub_big))
        hB_big_compact.measure_lt_top).ne
    have hvol_add : (volume (U \ B)).toReal + (volume (B \ U)).toReal ≤
        (volume (B_out \ B_in)).toReal := by
      have hfin1 : volume (U \ B) ≠ ⊤ := ne_top_of_le_ne_top hfin_sh (measure_mono hUB_sub)
      have hfin2 : volume (B \ U) ≠ ⊤ := ne_top_of_le_ne_top hfin_sh (measure_mono hBU_sub)
      rw [← ENNReal.toReal_add hfin1 hfin2, ← measure_union hdisj_diff (hB_meas.diff hU_meas)]
      exact ENNReal.toReal_mono hfin_sh (measure_mono hunion_sub)
    rw [hdiff_eq]
    calc |(∫ x in U \ B, φ x) - (∫ x in B \ U, φ x)|
        ≤ |∫ x in U \ B, φ x| + |∫ x in B \ U, φ x| := abs_sub _ _
      _ ≤ K_φ * ((volume (U \ B)).toReal + (volume (B \ U)).toReal) := by linarith
      _ ≤ K_φ * (volume (B_out \ B_in)).toReal := mul_le_mul_of_nonneg_left hvol_add hKφ_pos.le
      _ < K_φ * (ε / (3 * K_φ)) := mul_lt_mul_of_pos_left hshell_lt hKφ_pos
      _ = ε / 3 := by field_simp [hKφ_pos.ne']
  rw [Real.dist_eq]
  have htot := abs_add_le
    ((∑ a ∈ gridBox n t δ M, h (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a) -
      (∑ a ∈ gridBox n t δ M, φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
        (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1)))
    (((∑ a ∈ gridBox n t δ M, φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
        (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1)) - ∫ x in U, φ x) +
      ((∫ x in U, φ x) - ∫ x in B, φ x))
  have htot2 := abs_add_le
    ((∑ a ∈ gridBox n t δ M, φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
        (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1)) - ∫ x in U, φ x)
    ((∫ x in U, φ x) - ∫ x in B, φ x)
  have hrew :
      (∑ a ∈ gridBox n t δ M, h (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a) -
        ∫ x in B, φ x =
      ((∑ a ∈ gridBox n t δ M,
          h (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a) -
        (∑ a ∈ gridBox n t δ M, φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
          (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1))) +
      (((∑ a ∈ gridBox n t δ M, φ (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) *
          (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1)) - ∫ x in U, φ x) +
        ((∫ x in U, φ x) - ∫ x in B, φ x)) := by ring
  rw [hrew]
  linarith only [htot, htot2, hpart1, hpart2, hpart3_lt]

/-! ### 4. Weak Convergence of Finite-Dimensional Distributions -/

private lemma tendsto_map_eval_strictMono_uniformDyckMeasure {m : ℕ}
    {t : Fin (m + 1) → unitInterval} (ht : StrictMono t)
    (ht0 : 0 < (t 0 : ℝ)) (ht1 : (t (Fin.last m) : ℝ) < 1) :
    let Φ : C(unitInterval, ℝ) → (Fin (m + 1) → ℝ) := fun γ i ↦ γ (t i)
    Tendsto (fun n ↦ (uniformDyckMeasure n).map Φ) atTop
      (𝓝 (stdBrownianExcursionMeasure.map Φ)) := by
  intro Φ
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦ continuous_eval_const (t i)
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C_g : ℝ := ‖g‖ + 1
  have hCg_pos : 0 < C_g := by positivity
  have hg_bd : ∀ x, |g x| ≤ C_g := fun x ↦ by
    have := BoundedContinuousFunction.norm_coe_le_norm g x
    rw [Real.norm_eq_abs] at this
    linarith
  set η : ℝ := ε / (10 * C_g)
  have hη_pos : 0 < η := by positivity
  -- Identify limit measure via `map_eval_stdBrownianExcursionMeasure_eq_withDensity`
  let μ_lim : Measure (Fin (m + 1) → ℝ) := (stdBrownianExcursionMeasure : Measure _).map Φ
  have hμ_lim_eq : μ_lim = volume.withDensity (fun x ↦ ENNReal.ofReal (excursionDensity t x)) :=
    map_eval_stdBrownianExcursionMeasure_eq_withDensity ht ht0 ht1
  have hμ_prob : IsProbabilityMeasure μ_lim :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  have hd_meas : Measurable (fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (excursionDensity t x)) :=
    ENNReal.measurable_ofReal.comp (measurable_excursionDensity t)
  -- Exhaust total mass of `μ_lim` on compact boxes `B_k = [1/(k+2), k+2]^{m+1}`
  let B_seq : ℕ → Set (Fin (m + 1) → ℝ) := fun k ↦
    Set.univ.pi fun _ ↦ Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2)
  have hB_mono : Monotone B_seq := fun j k hjk x hx i _ ↦ by
    have hle : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have hxi := hx i (Set.mem_univ i)
    exact ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hxi.left,
      le_trans hxi.right (by linarith)⟩
  have hB_union : (⋃ k : ℕ, B_seq k) = {x : Fin (m + 1) → ℝ | ∀ i, 0 < x i} := by
    ext x
    simp only [Set.mem_iUnion, B_seq, Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩ i
      exact lt_of_lt_of_le (by positivity) (hk i).left
    · intro hx
      have hex_lo : ∀ i, ∃ k : ℕ, 1 / ((k : ℝ) + 2) ≤ x i := fun i ↦ by
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / x i)
        refine ⟨k, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ (hx i)).mp hk
        nlinarith [hx i]
      have hex_hi : ∀ i, ∃ k : ℕ, x i ≤ (k : ℝ) + 2 := fun i ↦ by
        obtain ⟨k, hk⟩ := exists_nat_gt (x i)
        exact ⟨k, by linarith⟩
      choose k1 hk1 using hex_lo
      choose k2 hk2 using hex_hi
      let K : ℕ := max (Finset.univ.sup k1) (Finset.univ.sup k2)
      refine ⟨K, fun i ↦ ⟨?_, ?_⟩⟩
      · have hle : (k1 i : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)
        exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (hk1 i)
      · have hle : (k2 i : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
        linarith [hk2 i]
  have hμ_pos_orth : μ_lim {x : Fin (m + 1) → ℝ | ∀ i, 0 < x i} = 1 := by
    have hcompl : μ_lim ({x : Fin (m + 1) → ℝ | ∀ i, 0 < x i}ᶜ) = 0 := by
      have hopen : IsOpen {x : Fin (m + 1) → ℝ | ∀ i, 0 < x i} := by
        have heq : {x : Fin (m + 1) → ℝ | ∀ i, 0 < x i} =
            ⋂ i : Fin (m + 1), {x : Fin (m + 1) → ℝ | 0 < x i} := by ext x; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
      rw [hμ_lim_eq, withDensity_apply _ hopen.measurableSet.compl]
      refine setLIntegral_eq_zero hopen.measurableSet.compl ?_
      intro x hx
      dsimp only
      rw [excursionDensity_of_not_pos t hx, ENNReal.ofReal_zero]
      rfl
    have hopen : IsOpen {x : Fin (m + 1) → ℝ | ∀ i, 0 < x i} := by
      have heq : {x : Fin (m + 1) → ℝ | ∀ i, 0 < x i} =
          ⋂ i : Fin (m + 1), {x : Fin (m + 1) → ℝ | 0 < x i} := by ext x; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
    have hadd := measure_add_measure_compl (μ := μ_lim) hopen.measurableSet
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hB_tend : Tendsto (fun k : ℕ ↦ (μ_lim (B_seq k)).toReal) atTop (𝓝 1) := by
    have h1 := MeasureTheory.tendsto_measure_iUnion_atTop hB_mono (μ := μ_lim)
    rw [hB_union, hμ_pos_orth] at h1
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hB_tend η hη_pos
  set δ : ℝ := 1 / ((k₀ : ℝ) + 2)
  set M : ℝ := (k₀ : ℝ) + 2
  have hδ_pos : 0 < δ := by positivity
  have hδM : δ < M := by
    dsimp [δ, M]
    have hge : (2 : ℝ) ≤ (k₀ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
    have h1 : 1 / ((k₀ : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hge
    linarith
  let B : Set (Fin (m + 1) → ℝ) := B_seq k₀
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hμB_ge : 1 - η < (μ_lim B).toReal := by
    have h := hk₀ k₀ le_rfl
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).left]
  -- Integral identities with `excursionDensity t`
  have hd_int_univ : Integrable (excursionDensity t) volume := by
    refine ⟨(measurable_excursionDensity t).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x, ‖excursionDensity t x‖ₑ) = μ_lim Set.univ := by
      rw [hμ_lim_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal (excursionDensity_nonneg ht x)]
    rw [heq, measure_univ]
    exact ENNReal.one_lt_top
  have hB_int_dens : (∫ x in B, excursionDensity t x) = (μ_lim B).toReal := by
    rw [hμ_lim_eq, withDensity_apply _ hB_meas,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ excursionDensity_nonneg ht x)
        (measurable_excursionDensity t).aestronglyMeasurable]
  have hg_int_lim : (∫ x, g x ∂(stdBrownianExcursionMeasure.map Φ)) =
      ∫ x, g x * excursionDensity t x := by
    have hcoe : ((stdBrownianExcursionMeasure.map Φ : ProbabilityMeasure _) :
        Measure (Fin (m + 1) → ℝ)) = μ_lim := by
      rw [ProbabilityMeasure.toMeasure_map]
    rw [hcoe, hμ_lim_eq, integral_withDensity_eq_integral_toReal_smul hd_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (excursionDensity_nonneg ht x), smul_eq_mul, mul_comm]
  have hlim_tail : |(∫ x, g x * excursionDensity t x) -
      ∫ x in B, g x * excursionDensity t x| ≤ C_g * η := by
    have hg_int_all : Integrable (fun x ↦ g x * excursionDensity t x) volume := by
      refine hd_int_univ.bdd_mul (c := C_g) g.continuous.aestronglyMeasurable ?_
      exact .of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bd x
    have hsplit := integral_add_compl hB_meas hg_int_all
    have hsub : (∫ x, g x * excursionDensity t x) - (∫ x in B, g x * excursionDensity t x) =
        ∫ x in Bᶜ, g x * excursionDensity t x := by linarith
    rw [hsub]
    calc |∫ x in Bᶜ, g x * excursionDensity t x|
        ≤ ∫ x in Bᶜ, |g x * excursionDensity t x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Bᶜ, C_g * excursionDensity t x := by
          refine setIntegral_mono_on ?_ (hd_int_univ.const_mul C_g).integrableOn hB_meas.compl ?_
          · exact hg_int_all.abs.integrableOn
          · intro x _
            rw [abs_mul, abs_of_nonneg (excursionDensity_nonneg ht x)]
            exact mul_le_mul_of_nonneg_right (hg_bd x) (excursionDensity_nonneg ht x)
      _ = C_g * (∫ x in Bᶜ, excursionDensity t x) := integral_const_mul _ _
      _ = C_g * (μ_lim Bᶜ).toReal := by
          congr 1
          rw [hμ_lim_eq, withDensity_apply _ hB_meas.compl,
            integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ excursionDensity_nonneg ht x)
              (measurable_excursionDensity t).aestronglyMeasurable]
      _ ≤ C_g * η := by
          refine mul_le_mul_of_nonneg_left ?_ hCg_pos.le
          have hadd := measure_add_measure_compl (μ := μ_lim) hB_meas
          rw [measure_univ] at hadd
          have htoReal : (μ_lim B).toReal + (μ_lim Bᶜ).toReal = 1 := by
            rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hadd,
              ENNReal.toReal_one]
          linarith
  -- Uniform continuity of `g` on compact `B_ext := [δ/2, M+1]^{m+1}`
  let B_ext : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (δ / 2) (M + 1)
  have huc_g := (isCompact_univ_pi fun _ : Fin (m + 1) ↦ isCompact_Icc (a := δ / 2) (b := M + 1))
    |>.uniformContinuousOn_of_continuous g.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_g
  obtain ⟨r_g, hr_g_pos, hr_g⟩ := huc_g (ε / 5) (by positivity)
  -- Apply `tendsto_riemann_box` for `h = 1` (mass exhaustion) and `h = g`
  have hmass_tend := tendsto_riemann_box ht ht0 ht1 hδ_pos hδM
    (h := fun _ ↦ (1 : ℝ)) continuous_const
  simp_rw [one_mul] at hmass_tend
  rw [hB_int_dens] at hmass_tend
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hmass_tend η hη_pos
  have hg_tend := tendsto_riemann_box ht ht0 ht1 hδ_pos hδM g.continuous
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hg_tend (ε / 5) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp tendsto_inv_sqrt_two_mul
    (min (min (δ / 2) 1) (r_g / 2)) (lt_min (lt_min (by positivity) zero_lt_one) (by positivity))
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * n))
  have hinv_lt : 1 / Real.sqrt (2 * (n : ℝ)) < min (min (δ / 2) 1) (r_g / 2) := by
    have h := hN₃ n (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
  -- Rewrite LHS integral as finite average over `lukasiewiczWords n`
  have hlhs_int : (∫ x, g x ∂((uniformDyckMeasure n).map Φ)) =
      (catalan n : ℝ)⁻¹ * ∑ w ∈ lukasiewiczWords n, g (Φ (dyckExcursion n w)) := by
    have hcoe : (((uniformDyckMeasure n).map Φ : ProbabilityMeasure _) :
        Measure (Fin (m + 1) → ℝ)) = (uniformDyckMeasure n : Measure _).map Φ := by
      rw [ProbabilityMeasure.toMeasure_map]
    rw [hcoe, integral_map hΦ_meas.aemeasurable g.continuous.aestronglyMeasurable,
      integral_uniformDyckMeasure]
  -- Partition `lukasiewiczWords n` into words landing in `gridBox n t δ M` vs outside
  let evalNat : (Fin (2 * n + 1) → Bool) → (Fin (m + 1) → ℕ) :=
    fun w i ↦ (binaryWalkPos 0 w ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊).toNat
  let W_in : Finset (Fin (2 * n + 1) → Bool) :=
    (lukasiewiczWords n).filter fun w ↦ evalNat w ∈ gridBox n t δ M
  let W_out : Finset (Fin (2 * n + 1) → Bool) :=
    (lukasiewiczWords n).filter fun w ↦ evalNat w ∉ gridBox n t δ M
  have hcat_pos : (0 : ℝ) < (catalan n : ℝ) := by
    have h := succ_mul_catalan_eq_centralBinom n
    exact_mod_cast Nat.pos_of_mul_pos_left (h ▸ Nat.centralBinom_pos n)
  have hevalNat_cast : ∀ w ∈ lukasiewiczWords n, ∀ i : Fin (m + 1),
      (evalNat w i : ℤ) = binaryWalkPos 0 w ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ := by
    intro w hw i
    have hk_le : ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ ≤ 2 * n := by
      rw [← Nat.cast_le (α := ℝ)]
      calc (⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ : ℝ)
          ≤ (2 * (n : ℝ)) * (t i : ℝ) :=
            Nat.floor_le (mul_nonneg (by positivity) (t i).property.left)
        _ ≤ (2 * (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left (t i).property.right (by positivity)
        _ = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    exact Int.toNat_of_nonneg ((mem_lukasiewiczWords.mp hw).right _ hk_le)
  have hfiber : ∀ a ∈ gridBox n t δ M,
      (W_in.filter fun w ↦ evalNat w = a) =
        (lukasiewiczWords n).filter fun w ↦
          ∀ i, binaryWalkPos 0 w ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ = (a i : ℤ) := by
    intro a ha
    ext w
    simp only [W_in, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hw, _⟩, rfl⟩
      exact ⟨hw, fun i ↦ (hevalNat_cast w hw i).symm⟩
    · rintro ⟨hw, hwalk⟩
      have heq : evalNat w = a := funext fun i ↦ by
        have h1 := hevalNat_cast w hw i
        have h2 := hwalk i
        omega
      exact ⟨⟨hw, heq ▸ ha⟩, heq⟩
  have hWin_mass : (W_in.card : ℝ) / (catalan n : ℝ) =
      ∑ a ∈ gridBox n t δ M, dyckFddMass n t a := by
    have hcard : W_in.card = ∑ a ∈ gridBox n t δ M, (W_in.filter fun w ↦ evalNat w = a).card :=
      Finset.card_eq_sum_card_fiberwise (f := evalNat) (s := W_in) (t := gridBox n t δ M)
        (fun w hw ↦ (Finset.mem_filter.mp hw).right)
    rw [hcard]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hfiber a ha, dyckFddMass_def]
  have hWin_sum_g :
      (catalan n : ℝ)⁻¹ * ∑ w ∈ W_in,
          g (fun i ↦ (evalNat w i : ℝ) / Real.sqrt (2 * (n : ℝ))) =
        ∑ a ∈ gridBox n t δ M,
          g (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a := by
    have hsum :
        (∑ a ∈ gridBox n t δ M, ∑ w ∈ W_in.filter (fun w ↦ evalNat w = a),
          g (fun i ↦ (evalNat w i : ℝ) / Real.sqrt (2 * (n : ℝ)))) =
        ∑ w ∈ W_in, g (fun i ↦ (evalNat w i : ℝ) / Real.sqrt (2 * (n : ℝ))) :=
      Finset.sum_fiberwise_of_maps_to (s := W_in) (t := gridBox n t δ M) (g := evalNat)
        (fun w hw ↦ (Finset.mem_filter.mp hw).right) _
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).right],
      Finset.sum_const, nsmul_eq_mul, hfiber a ha, dyckFddMass_def]
    ring
  have hWout_mass : (W_out.card : ℝ) / (catalan n : ℝ) ≤ 2 * η := by
    have hcard_sum : W_in.card + W_out.card = catalan n := by
      have hdisj : Disjoint W_in W_out := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact (Finset.mem_filter.mp h2).right (Finset.mem_filter.mp h1).right
      have hunion : W_in ∪ W_out = lukasiewiczWords n := by
        ext w
        simp only [W_in, W_out, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_lukasiewiczWords]
    have h1 : (W_in.card : ℝ) / (catalan n : ℝ) + (W_out.card : ℝ) / (catalan n : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, hcard_sum, div_self hcat_pos.ne']
    have hmass_close := hN₁ n (by omega)
    rw [Real.dist_eq] at hmass_close
    have h2 : (μ_lim B).toReal - η < ∑ a ∈ gridBox n t δ M, dyckFddMass n t a := by
      linarith [(abs_lt.mp hmass_close).left]
    rw [← hWin_mass] at h2
    linarith
  -- Split `∑_{w ∈ lukasiewiczWords n} g(Φ(dyckExcursion n w))` into `W_in` and `W_out`
  have hsum_split :
      (∑ w ∈ lukasiewiczWords n, g (Φ (dyckExcursion n w))) =
        (∑ w ∈ W_in, g (Φ (dyckExcursion n w))) + (∑ w ∈ W_out, g (Φ (dyckExcursion n w))) := by
    exact (Finset.sum_filter_add_sum_filter_not (lukasiewiczWords n)
      (fun w ↦ evalNat w ∈ gridBox n t δ M) _).symm
  -- Interpolation error on `W_in`: `≤ ε / 5`
  have hinterp :
      |(catalan n : ℝ)⁻¹ * ∑ w ∈ W_in, g (Φ (dyckExcursion n w)) -
        (catalan n : ℝ)⁻¹ * ∑ w ∈ W_in,
          g (fun i ↦ (evalNat w i : ℝ) / Real.sqrt (2 * (n : ℝ)))| ≤ ε / 5 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hcat_pos)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    have hpt : ∀ w ∈ W_in,
        |g (Φ (dyckExcursion n w)) - g (fun i ↦ (evalNat w i : ℝ) / Real.sqrt (2 * (n : ℝ)))| ≤
          ε / 5 := by
      intro w hw
      have hw_luk : w ∈ lukasiewiczWords n := (Finset.mem_filter.mp hw).left
      have hw_box : evalNat w ∈ gridBox n t δ M := (Finset.mem_filter.mp hw).right
      set yw : Fin (m + 1) → ℝ := fun i ↦ (evalNat w i : ℝ) / Real.sqrt (2 * (n : ℝ))
      have hcoord_diff : ∀ i : Fin (m + 1), |Φ (dyckExcursion n w) i - yw i| ≤
          1 / Real.sqrt (2 * (n : ℝ)) := fun i ↦ by
        have hcast : (binaryWalkPos 0 w ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ : ℝ) = (evalNat w i : ℝ) := by
          exact_mod_cast (hevalNat_cast w hw_luk i).symm
        simpa [Φ, yw, hcast] using abs_dyckExcursion_sub_walk_le hn1 w (t i)
      have hyw_ext : yw ∈ B_ext := fun i _ ↦ by
        have hai := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hw_box i)).right.right
        exact ⟨by linarith [hai.left], by linarith [hai.right]⟩
      have hΦw_ext : Φ (dyckExcursion n w) ∈ B_ext := fun i _ ↦ by
        have hai := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hw_box i)).right.right
        have hd := abs_le.mp (hcoord_diff i)
        have hinv_δ : 1 / Real.sqrt (2 * (n : ℝ)) < δ / 2 :=
          lt_of_lt_of_le hinv_lt (le_trans (min_le_left _ _) (min_le_left _ _))
        have hinv_1 : 1 / Real.sqrt (2 * (n : ℝ)) < 1 :=
          lt_of_lt_of_le hinv_lt (le_trans (min_le_left _ _) (min_le_right _ _))
        exact ⟨by linarith [hai.left, hd.left], by linarith [hai.right, hd.right]⟩
      have hdist : dist (Φ (dyckExcursion n w)) yw < r_g := by
        have hinv_r : 1 / Real.sqrt (2 * (n : ℝ)) < r_g / 2 :=
          lt_of_lt_of_le hinv_lt (min_le_right _ _)
        refine lt_of_le_of_lt ?_ (show 1 / Real.sqrt (2 * (n : ℝ)) < r_g by linarith)
        rw [dist_pi_le_iff (by positivity)]
        intro i; rw [Real.dist_eq]; exact hcoord_diff i
      rw [← Real.dist_eq]
      exact (hr_g _ hΦw_ext _ hyw_ext hdist).le
    have hcard_le : (W_in.card : ℝ) ≤ (catalan n : ℝ) := by
      have h := Finset.card_filter_le (lukasiewiczWords n) (fun w ↦ evalNat w ∈ gridBox n t δ M)
      rw [card_lukasiewiczWords] at h
      exact_mod_cast h
    calc (catalan n : ℝ)⁻¹ * ∑ w ∈ W_in,
            |g (Φ (dyckExcursion n w)) - g (fun i ↦ (evalNat w i : ℝ) / Real.sqrt (2 * (n : ℝ)))|
        ≤ (catalan n : ℝ)⁻¹ * ∑ _w ∈ W_in, (ε / 5) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = ((W_in.card : ℝ) / (catalan n : ℝ)) * (ε / 5) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (ε / 5) :=
          mul_le_mul_of_nonneg_right ((div_le_one hcat_pos).mpr hcard_le) (by positivity)
      _ = ε / 5 := one_mul _
  -- Tail contribution on `W_out`: `≤ 2 * C_g * η = ε / 5`
  have htail_out : |(catalan n : ℝ)⁻¹ * ∑ w ∈ W_out, g (Φ (dyckExcursion n w))| ≤ 2 * C_g * η := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcat_pos)]
    calc (catalan n : ℝ)⁻¹ * |∑ w ∈ W_out, g (Φ (dyckExcursion n w))|
        ≤ (catalan n : ℝ)⁻¹ * ∑ w ∈ W_out, |g (Φ (dyckExcursion n w))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (catalan n : ℝ)⁻¹ * ∑ _w ∈ W_out, C_g :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ hg_bd _) (by positivity)
      _ = C_g * ((W_out.card : ℝ) / (catalan n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ C_g * (2 * η) := mul_le_mul_of_nonneg_left hWout_mass hCg_pos.le
      _ = 2 * C_g * η := by ring
  have hbox_close :
      |∑ a ∈ gridBox n t δ M,
          g (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a -
        ∫ x in B, g x * excursionDensity t x| < ε / 5 := by
    have h := hN₂ n (by omega)
    rwa [Real.dist_eq] at h
  -- Combine all four pieces: `ε/5 + ε/5 + ε/5 + ε/10 = 7ε/10 < ε`
  rw [Real.dist_eq, hlhs_int, hg_int_lim, hsum_split, mul_add]
  have hCη : C_g * η = ε / 10 := by dsimp [η]; field_simp [hCg_pos.ne']
  have h1 :
      (catalan n : ℝ)⁻¹ * ∑ w ∈ W_in, g (Φ (dyckExcursion n w)) +
        (catalan n : ℝ)⁻¹ * ∑ w ∈ W_out, g (Φ (dyckExcursion n w)) -
        ∫ x, g x * excursionDensity t x =
      ((catalan n : ℝ)⁻¹ * ∑ w ∈ W_in, g (Φ (dyckExcursion n w)) -
        (catalan n : ℝ)⁻¹ * ∑ w ∈ W_in,
          g (fun i ↦ (evalNat w i : ℝ) / Real.sqrt (2 * (n : ℝ)))) +
      ((catalan n : ℝ)⁻¹ * ∑ w ∈ W_out, g (Φ (dyckExcursion n w))) +
      ((∑ a ∈ gridBox n t δ M,
          g (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a -
        ∫ x in B, g x * excursionDensity t x) -
        ((∫ x, g x * excursionDensity t x) - ∫ x in B, g x * excursionDensity t x)) := by
    rw [hWin_sum_g]; ring
  rw [h1]
  have htri1 := abs_add_le
    (((catalan n : ℝ)⁻¹ * ∑ w ∈ W_in, g (Φ (dyckExcursion n w)) -
      (catalan n : ℝ)⁻¹ * ∑ w ∈ W_in,
        g (fun i ↦ (evalNat w i : ℝ) / Real.sqrt (2 * (n : ℝ)))) +
      ((catalan n : ℝ)⁻¹ * ∑ w ∈ W_out, g (Φ (dyckExcursion n w))))
    ((∑ a ∈ gridBox n t δ M,
        g (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a -
      ∫ x in B, g x * excursionDensity t x) -
      ((∫ x, g x * excursionDensity t x) - ∫ x in B, g x * excursionDensity t x))
  have htri2 := abs_add_le
    ((catalan n : ℝ)⁻¹ * ∑ w ∈ W_in, g (Φ (dyckExcursion n w)) -
      (catalan n : ℝ)⁻¹ * ∑ w ∈ W_in,
        g (fun i ↦ (evalNat w i : ℝ) / Real.sqrt (2 * (n : ℝ))))
    ((catalan n : ℝ)⁻¹ * ∑ w ∈ W_out, g (Φ (dyckExcursion n w)))
  have htri3 := abs_sub
    (∑ a ∈ gridBox n t δ M,
        g (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) * dyckFddMass n t a -
      ∫ x in B, g x * excursionDensity t x)
    ((∫ x, g x * excursionDensity t x) - ∫ x in B, g x * excursionDensity t x)
  linarith only [htri1, htri2, htri3, hinterp, htail_out, hbox_close, hlim_tail, hCη, hε]

/-- **Finite-dimensional weak convergence of uniform Dyck excursions**:
for every finite subset `I ⊆ Set.Ioo (0 : unitInterval) 1`, the `I`-marginal laws of
`uniformDyckMeasure n` converge weakly as `n → ∞` to the corresponding `I`-marginal law of
`stdBrownianExcursionMeasure`. -/
theorem tendsto_map_evalFinset_uniformDyckMeasure (I : Finset unitInterval)
    (hI : (↑I : Set unitInterval) ⊆ Set.Ioo (0 : unitInterval) 1) :
    Tendsto (fun n ↦ (uniformDyckMeasure n).map (ContinuousMap.evalFinset I)) atTop
      (𝓝 (stdBrownianExcursionMeasure.map (ContinuousMap.evalFinset I))) := by
  by_cases hne : I.Nonempty
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, I.card = m + 1 := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
    let e : Fin (m + 1) ≃o I := I.orderIsoOfFin hm
    let t : Fin (m + 1) → unitInterval := fun i ↦ (e i).val
    have ht : StrictMono t := fun i j hij ↦ Subtype.coe_lt_coe.mpr (e.strictMono hij)
    have ht0 : 0 < (t 0 : ℝ) := by
      have hmem : t 0 ∈ Set.Ioo (0 : unitInterval) 1 := hI (Finset.mem_coe.mpr (e 0).property)
      exact Subtype.coe_lt_coe.mpr hmem.left
    have ht1 : (t (Fin.last m) : ℝ) < 1 := by
      have hmem : t (Fin.last m) ∈ Set.Ioo (0 : unitInterval) 1 :=
        hI (Finset.mem_coe.mpr (e (Fin.last m)).property)
      exact Subtype.coe_lt_coe.mpr hmem.right
    let Φ : C(unitInterval, ℝ) → (Fin (m + 1) → ℝ) := fun γ i ↦ γ (t i)
    let ψ : (Fin (m + 1) → ℝ) → (I → ℝ) := fun x j ↦ x (e.symm j)
    have hΦ_meas : Measurable Φ := (continuous_pi fun i ↦
      continuous_eval_const (t i)).measurable
    have hψ_cont : Continuous ψ := continuous_pi fun j ↦ continuous_apply (e.symm j)
    have hψ_meas : Measurable ψ := hψ_cont.measurable
    have hcomp : ψ ∘ Φ = ContinuousMap.evalFinset I := by
      ext γ j
      simp [ψ, Φ, t, ContinuousMap.evalFinset_apply]
    have htend := tendsto_map_eval_strictMono_uniformDyckMeasure ht ht0 ht1
    have hpush := ((ProbabilityMeasure.continuous_map_of_measurable hψ_cont hψ_meas).tendsto
      (stdBrownianExcursionMeasure.map Φ)).comp htend
    have hrew : ∀ P : ProbabilityMeasure C(unitInterval, ℝ),
        (P.map Φ).map ψ = P.map (ContinuousMap.evalFinset I) := fun P ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hψ_meas hΦ_meas, hcomp]
    rw [hrew stdBrownianExcursionMeasure] at hpush
    exact hpush.congr fun n ↦ hrew (uniformDyckMeasure n)
  · have hIempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hsub : Subsingleton (I → ℝ) := by
      subst hIempty; infer_instance
    have huniq : ∀ P Q : ProbabilityMeasure (I → ℝ), P = Q := fun P Q ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x₀, hx₀⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x x₀ ▸ hx₀
        rw [hs, measure_univ, measure_univ]
    have hconst : (fun n ↦ (uniformDyckMeasure n).map (ContinuousMap.evalFinset I)) =
        fun _ ↦ stdBrownianExcursionMeasure.map (ContinuousMap.evalFinset I) :=
      funext fun n ↦ huniq _ _
    rw [hconst]
    exact tendsto_const_nhds

end PaperLib.BrownianExcursion

end
