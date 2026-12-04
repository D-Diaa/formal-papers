/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.Integral.Spaces
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Hölder Embeddings, Endpoint Constancy, and Strict Separation for `J_{α, β}[0, 1]`

This module establishes the scale-sharp Hölder-modulus estimates and canonical `HolderWith`
inclusion `J_{α, β}[0, 1] ⊆ C^α[0, 1]`, right-hand vanishing of `integralHolderFunctional` at `0`,
constancy of the endpoint space `J_{1, β}[0, 1]`, Hölder continuity of power profiles `t ↦ t ^ γ`
(`0 < γ ≤ 1`) on `unitInterval`, and strict separation witnesses proving
`⋃_{γ ∈ (α, 1]} C^γ[0, 1] ⊊ J_{α, β}[0, 1] ⊊ C^α[0, 1]` for `0 < α < 1` and `α ≤ β`.

## Main declarations

* `IntegralHolder.modulusOfContinuity_le_rpow_of_memIntegralHolder_of_le_half`,
  `IntegralHolder.modulusOfContinuity_le_rpow_of_memIntegralHolder`,
  `IntegralHolder.embeddingConst_nonneg`, `IntegralHolder.holderWith_of_memIntegralHolder`:
  Hölder modulus bounds and `HolderWith` inclusion `J_{α, β}[0, 1] ⊆ C^α[0, 1]`.
* `IntegralHolder.tendsto_integralHolderFunctional_nhdsGT_zero`: vanishing
  `lim_{s → 0⁺} j_{α, β}(x, [0, s]) = 0` for `x ∈ J_{α, β}[0, 1]`.
* `IntegralHolder.eq_const_of_memIntegralHolder_one`: every `x ∈ J_{1, β}[0, 1]` (`1 ≤ β`) is
  constant on `unitInterval`.
* `IntegralHolder.rpowMap`, `IntegralHolder.holderWith_rpow_unitInterval`,
  `IntegralHolder.not_memIntegralHolder_rpow_of_le`,
  `IntegralHolder.not_memIntegralHolder_rpow_self`,
  `IntegralHolder.exists_holderWith_not_memIntegralHolder`,
  `IntegralHolder.exists_memIntegralHolder_not_holderWith`: power profiles `t ↦ t ^ γ` on `[0, 1]`
  and strict separation between `J_{α, β}[0, 1]` and classical Hölder classes.
-/

@[expose] public section

namespace IntegralHolder

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section HolderInclusion

/-- On `(0, 1 / 2]`, every function `x` with `MemIntegralHolder α β x` (`0 < α ≤ β`) satisfies the
sharp half-scale Hölder modulus bound with prefactor `2 ^ α * (β / (2 ^ β - 1)) ^ (α / β)`. -/
theorem modulusOfContinuity_le_rpow_of_memIntegralHolder_of_le_half {α β : ℝ} (hα0 : 0 < α)
    (hαβ : α ≤ β) {x : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) {σ : ℝ}
    (hσ : σ ∈ Set.Ioc 0 (1 / 2)) :
    x.modulusOfContinuity σ ≤
      (2 : ℝ) ^ α * (β / ((2 : ℝ) ^ β - 1)) ^ (α / β) * integralHolderSemiNorm α β x * σ ^ α := by
  have hβ0 : 0 < β := hα0.trans_le hαβ
  have hx1 : integralHolderFunctional α β x 1 ≠ ⊤ := (memIntegralHolder_iff α β x).mp hx
  have hmono := integralHolderFunctional_mono α β x (by linarith [hσ.2] : 2 * σ ≤ 1)
  have hhalf := modulusOfContinuity_half_le_integralHolderFunctional hα0 hαβ
    (mul_pos zero_lt_two hσ.1) (hmono.trans_lt hx1.lt_top).ne
  rw [show (2 * σ) / 2 = σ by ring, Real.mul_rpow zero_le_two hσ.1.le] at hhalf
  have hsemi : ((integralHolderFunctional α β x (2 * σ)).toReal) ^ (α / β) ≤
      integralHolderSemiNorm α β x := by
    rw [integralHolderSemiNorm_def]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hx1 hmono)
      (div_pos hα0 hβ0).le
  have hsub_pos : 0 < (2 : ℝ) ^ β - 1 := sub_pos.mpr
    (by simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβ0)
  have hpref_nn : 0 ≤ (2 : ℝ) ^ α * σ ^ α * (β / ((2 : ℝ) ^ β - 1)) ^ (α / β) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two α) (Real.rpow_nonneg hσ.1.le α))
      (Real.rpow_nonneg (div_nonneg hβ0.le hsub_pos.le) _)
  exact (hhalf.trans (mul_le_mul_of_nonneg_left hsemi hpref_nn)).trans_eq (by ring)

/-- On `(0, 1]`, every function `x` with `MemIntegralHolder α β x` (`0 < α ≤ β`) satisfies
`x.modulusOfContinuity σ ≤ embeddingConst α β * integralHolderSemiNorm α β x * σ ^ α`. -/
theorem modulusOfContinuity_le_rpow_of_memIntegralHolder {α β : ℝ} (hα0 : 0 < α)
    (hαβ : α ≤ β) {x : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) {σ : ℝ}
    (hσ : σ ∈ Set.Ioc 0 1) :
    x.modulusOfContinuity σ ≤
      embeddingConst α β * integralHolderSemiNorm α β x * σ ^ α := by
  have hβ0 : 0 < β := hα0.trans_le hαβ
  have hx1 : integralHolderFunctional α β x 1 ≠ ⊤ := (memIntegralHolder_iff α β x).mp hx
  have hmono := integralHolderFunctional_mono α β x hσ.2
  have hhalf := modulusOfContinuity_half_le_integralHolderFunctional hα0 hαβ hσ.1
    (hmono.trans_lt hx1.lt_top).ne
  have hsemi : ((integralHolderFunctional α β x σ).toReal) ^ (α / β) ≤
      integralHolderSemiNorm α β x := by
    rw [integralHolderSemiNorm_def]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hx1 hmono)
      (div_pos hα0 hβ0).le
  have hsub_pos : 0 < (2 : ℝ) ^ β - 1 := sub_pos.mpr
    (by simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβ0)
  have hhalf_le : x.modulusOfContinuity (σ / 2) ≤
      σ ^ α * (β / ((2 : ℝ) ^ β - 1)) ^ (α / β) * integralHolderSemiNorm α β x :=
    hhalf.trans (mul_le_mul_of_nonneg_left hsemi (mul_nonneg (Real.rpow_nonneg hσ.1.le α)
      (Real.rpow_nonneg (div_nonneg hβ0.le hsub_pos.le) _)))
  have hsplit : x.modulusOfContinuity σ ≤ 2 * x.modulusOfContinuity (σ / 2) := by
    simpa only [add_halves, two_mul] using
      ContinuousMap.modulusOfContinuity_add_le zero_le_one x (half_pos hσ.1).le (half_pos hσ.1).le
  exact (hsplit.trans (mul_le_mul_of_nonneg_left hhalf_le zero_le_two)).trans_eq
    (by rw [embeddingConst_def]; ring)

/-- Nonnegativity of `embeddingConst α β` whenever `0 < α ≤ β`. -/
theorem embeddingConst_nonneg {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) : 0 ≤ embeddingConst α β := by
  have hβ0 : 0 < β := hα0.trans_le hαβ
  have hsub_pos : 0 < (2 : ℝ) ^ β - 1 := sub_pos.mpr
    (by simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβ0)
  rw [embeddingConst_def]
  exact mul_nonneg zero_le_two (Real.rpow_nonneg (div_nonneg hβ0.le hsub_pos.le) _)

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (h : ∀ x y : X, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderWith C r f := fun x y ↦ by
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-- Every function `x` with `MemIntegralHolder α β x` (`0 < α ≤ β`) is `α`-Hölder continuous on
`unitInterval` with constant `embeddingConst α β * integralHolderSemiNorm α β x`. -/
theorem holderWith_of_memIntegralHolder {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β)
    {x : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) :
    HolderWith ⟨embeddingConst α β * integralHolderSemiNorm α β x,
      mul_nonneg (embeddingConst_nonneg hα0 hαβ) (integralHolderSemiNorm_nonneg α β x)⟩
      ⟨α, hα0.le⟩ x :=
  holderWith_of_dist_le fun s t ↦ by
    change dist (x s) (x t) ≤
      (embeddingConst α β * integralHolderSemiNorm α β x) * dist s t ^ α
    rcases eq_or_ne s t with rfl | hst
    · simp only [dist_self, Real.zero_rpow hα0.ne', mul_zero, le_rfl]
    · have hdist_le : dist s t ≤ 1 := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact abs_sub_le_iff.mpr ⟨by linarith [s.2.1, s.2.2, t.2.1, t.2.2],
          by linarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩
      exact (ContinuousMap.dist_le_modulusOfContinuity dist_nonneg le_rfl).trans
        (modulusOfContinuity_le_rpow_of_memIntegralHolder hα0 hαβ hx ⟨dist_pos.mpr hst, hdist_le⟩)

end HolderInclusion

section VanishingAndConstancy

private lemma tendsto_integralHolderFunctional_one_div_succ {α β : ℝ}
    {x : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) :
    Tendsto (fun n : ℕ ↦ integralHolderFunctional α β x (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  let f : ℝ → ℝ≥0∞ := fun σ ↦
    ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α))
  have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const _).mul (x.modulusOfContinuity_mono.measurable.pow_const _))
  let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hs_le : ∀ n : ℕ, s n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hrepr : ∀ n : ℕ, integralHolderFunctional α β x (s n) =
      ∫⁻ σ in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Ioc 0 (s n)) f σ := fun n ↦ by
    rw [lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc_right (hs_le n)),
      integralHolderFunctional_def, integralHolderFunctionalOn_def]
  change Tendsto (fun n ↦ integralHolderFunctional α β x (s n)) atTop (𝓝 0)
  simp_rw [hrepr]
  have hlim := MeasureTheory.tendsto_lintegral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun n ↦ Set.indicator (Set.Ioc 0 (s n)) f) (f := 0) f
    (fun n ↦ hf_meas.indicator measurableSet_Ioc)
    (fun n ↦ Eventually.of_forall fun σ ↦ Set.indicator_le_self _ _ σ)
    (by
      have hx' := (memIntegralHolder_iff α β x).mp hx
      rwa [integralHolderFunctional_def, integralHolderFunctionalOn_def] at hx')
    ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hσ.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : s n < σ :=
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          |>.trans_lt hN)
      exact (Set.indicator_of_notMem
        (fun (hmem : σ ∈ Set.Ioc 0 (s n)) ↦ not_le.mpr hlt hmem.2) f).symm)
  simpa only [Pi.zero_apply, lintegral_zero] using hlim

/-- For every `x` with `MemIntegralHolder α β x`, the functional `integralHolderFunctional α β x s`
tends to `0` as `s → 0⁺` (`𝓝[>] 0`). -/
theorem tendsto_integralHolderFunctional_nhdsGT_zero {α β : ℝ} {x : C(unitInterval, ℝ)}
    (hx : MemIntegralHolder α β x) :
    Tendsto (integralHolderFunctional α β x) (𝓝[>] 0) (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := ((tendsto_integralHolderFunctional_one_div_succ hx).eventually
      (gt_mem_nhds hε)).exists
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))] with s hs
    exact (integralHolderFunctional_mono α β x hs.2.le).trans hN.le

private lemma sum_lintegral_unit_dyadic_shells_le (f : ℝ → ℝ≥0∞) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        ∫⁻ σ in Set.Ioc ((2⁻¹ : ℝ) ^ (k + 1)) ((2⁻¹ : ℝ) ^ k), f σ ≤
      ∫⁻ σ in Set.Ioc (0 : ℝ) 1, f σ := by
  let J : ℕ → Set ℝ := fun k ↦ Set.Ioc ((2⁻¹ : ℝ) ^ (k + 1)) ((2⁻¹ : ℝ) ^ k)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) J := by
    intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro σ hσi hσj
    dsimp only [J] at hσi hσj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hp : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ (i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
      linarith [hσi.1, hσj.2]
    · have hp : (2⁻¹ : ℝ) ^ i ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
      linarith [hσj.1, hσi.2]
  rw [← lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc]
  refine lintegral_mono_set fun σ hσ ↦ ?_
  obtain ⟨k, _, hσk⟩ := Set.mem_iUnion₂.mp hσ
  exact ⟨(pow_pos (by norm_num) _).trans hσk.1,
    hσk.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩

private lemma integralHolder_diverges_of_shell_lower {f : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hpt : ∀ (k : ℕ), ∀ σ ∈ Set.Ioc ((2⁻¹ : ℝ) ^ (k + 1)) ((2⁻¹ : ℝ) ^ k),
      ENNReal.ofReal (c * (2 : ℝ) ^ k) ≤ f σ) :
    ∫⁻ σ in Set.Ioc (0 : ℝ) 1, f σ = ⊤ := by
  by_contra hne
  have hshell : ∀ k : ℕ, ENNReal.ofReal (c / 2) ≤
      ∫⁻ σ in Set.Ioc ((2⁻¹ : ℝ) ^ (k + 1)) ((2⁻¹ : ℝ) ^ k), f σ := fun k ↦ by
    have hmeas : volume (Set.Ioc ((2⁻¹ : ℝ) ^ (k + 1)) ((2⁻¹ : ℝ) ^ k)) =
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) := by
      rw [Real.volume_Ioc]; congr 1; rw [pow_succ]; ring
    calc ENNReal.ofReal (c / 2)
        = ENNReal.ofReal (c * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (k + 1)) := by
            congr 1; rw [pow_succ, inv_pow, ← mul_assoc, mul_assoc c,
              mul_inv_cancel₀ (pow_ne_zero k two_ne_zero)]; ring
      _ = ∫⁻ _ in Set.Ioc ((2⁻¹ : ℝ) ^ (k + 1)) ((2⁻¹ : ℝ) ^ k),
            ENNReal.ofReal (c * (2 : ℝ) ^ k) := by
            rw [setLIntegral_const, hmeas,
              ENNReal.ofReal_mul (mul_nonneg hc.le (pow_nonneg zero_le_two k))]
      _ ≤ ∫⁻ σ in Set.Ioc ((2⁻¹ : ℝ) ^ (k + 1)) ((2⁻¹ : ℝ) ^ k), f σ :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono (hpt k))
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫⁻ σ in Set.Ioc (0 : ℝ) 1, f σ).toReal / (c / 2))
  have hsum : (N : ℝ≥0∞) * ENNReal.ofReal (c / 2) ≤ ∫⁻ σ in Set.Ioc (0 : ℝ) 1, f σ := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal (c / 2)
        = ∑ _k ∈ Finset.range N, ENNReal.ofReal (c / 2) := by simp
      _ ≤ ∑ k ∈ Finset.range N,
            ∫⁻ σ in Set.Ioc ((2⁻¹ : ℝ) ^ (k + 1)) ((2⁻¹ : ℝ) ^ k), f σ :=
          Finset.sum_le_sum fun k _ ↦ hshell k
      _ ≤ ∫⁻ σ in Set.Ioc (0 : ℝ) 1, f σ := sum_lintegral_unit_dyadic_shells_le f N
  have hreal := ENNReal.toReal_mono hne hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (half_pos hc).le] at hreal
  linarith [(div_lt_iff₀ (half_pos hc)).mp hN]

/-- For `1 ≤ β`, every function in the endpoint integral-type Hölder space `J_{1, β}[0, 1]` is
constant on `unitInterval`. -/
theorem eq_const_of_memIntegralHolder_one {β : ℝ} (hβ : 1 ≤ β) {x : C(unitInterval, ℝ)}
    (hx : MemIntegralHolder 1 β x) (t s : unitInterval) : x t = x s := by
  by_contra hne
  let d : ℝ := |x t - x s|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hd_le_one : d ≤ x.modulusOfContinuity 1 := by
    have hdist : dist t s ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨by linarith [t.2.1, t.2.2, s.2.1, s.2.2],
        by linarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩
    simpa only [d, Real.dist_eq] using
      ContinuousMap.dist_le_modulusOfContinuity (γ := x) zero_le_one hdist
  refine (memIntegralHolder_iff 1 β x).mp hx ?_
  rw [integralHolderFunctional_def, integralHolderFunctionalOn_def]
  refine integralHolder_diverges_of_shell_lower (c := (d / 2) ^ β)
    (Real.rpow_pos_of_pos (half_pos hd) β) fun k σ hσ ↦ ENNReal.ofReal_le_ofReal ?_
  have hσ_pos : 0 < σ := (pow_pos (by norm_num) (k + 1)).trans hσ.1
  have hnsmul : x.modulusOfContinuity 1 ≤
      ((2 ^ (k + 1) : ℕ) : ℝ) * x.modulusOfContinuity ((2⁻¹ : ℝ) ^ (k + 1)) := by
    have h1 : (1 : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (k + 1) := by
      push_cast; rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero (k + 1) two_ne_zero)]
    exact (congrArg x.modulusOfContinuity h1).le.trans
      (ContinuousMap.modulusOfContinuity_nsmul_le zero_le_one x (2 ^ (k + 1))
        (pow_nonneg (by norm_num) _))
  have hmod_low : (d / 2) * σ ≤ x.modulusOfContinuity σ := by
    have hk1 : d * (2⁻¹ : ℝ) ^ (k + 1) ≤ x.modulusOfContinuity ((2⁻¹ : ℝ) ^ (k + 1)) := by
      refine (le_of_eq (by push_cast; rw [inv_pow, div_eq_mul_inv])).trans
        ((div_le_iff₀ (by positivity : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ))).mpr
          ((hd_le_one.trans hnsmul).trans_eq (mul_comm _ _)))
    exact ((mul_le_mul_of_nonneg_left hσ.2 (half_pos hd).le).trans_eq
      (by rw [pow_succ]; ring)).trans (hk1.trans (x.modulusOfContinuity_mono hσ.1.le))
  have hrpow : (d / 2) ^ β * σ ^ β ≤ (x.modulusOfContinuity σ) ^ (β / 1) := by
    rw [div_one, ← Real.mul_rpow (half_pos hd).le hσ_pos.le]
    exact Real.rpow_le_rpow (mul_nonneg (half_pos hd).le hσ_pos.le) hmod_low hβ0.le
  have hker : (2 : ℝ) ^ k ≤ σ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← inv_inv ((2 : ℝ) ^ k), ← inv_pow]; exact inv_anti₀ hσ_pos hσ.2
  calc (d / 2) ^ β * (2 : ℝ) ^ k
      ≤ (d / 2) ^ β * σ ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left hker (Real.rpow_nonneg (half_pos hd).le β)
    _ = σ ^ (-(β + 1)) * ((d / 2) ^ β * σ ^ β) := by
        rw [mul_left_comm, ← Real.rpow_add hσ_pos]; congr 2; ring
    _ ≤ σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / 1) :=
        mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hσ_pos.le _)

end VanishingAndConstancy

section PowerWitnessesAndStrictSeparation

/-- Continuous power profile `t ↦ (t : ℝ) ^ (γ : ℝ)` on `unitInterval` for `γ : ℝ≥0`. -/
noncomputable def rpowMap (γ : ℝ≥0) : C(unitInterval, ℝ) where
  toFun t := (t : ℝ) ^ (γ : ℝ)
  continuous_toFun := by
    rcases eq_or_lt_of_le γ.coe_nonneg with h0 | hpos
    · simpa only [← h0, Real.rpow_zero] using continuous_const
    · exact continuous_subtype_val.rpow_const fun _ ↦ Or.inr hpos.le

/-- Definitional evaluation of `IntegralHolder.rpowMap`. -/
theorem rpowMap_def (γ : ℝ≥0) (t : unitInterval) : rpowMap γ t = (t : ℝ) ^ (γ : ℝ) := rfl

@[simp, grind =]
theorem rpowMap_apply (γ : ℝ≥0) (t : unitInterval) : rpowMap γ t = (t : ℝ) ^ (γ : ℝ) := rfl

private lemma rpow_add_le_add_rpow_of_le_one {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (u + v) ^ p ≤ u ^ p + v ^ p := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with hzero | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0 hv0; simp [Real.zero_rpow hp0.ne']
  · let t : ℝ := u / (u + v); let w : ℝ := v / (u + v)
    have ht0 : 0 ≤ t := div_nonneg hu hpos.le
    have hw0 : 0 ≤ w := div_nonneg hv hpos.le
    have hsum : 1 ≤ t ^ p + w ^ p := by
      have htw : t + w = 1 := by dsimp [t, w]; rw [← add_div, div_self hpos.ne']
      linarith [Real.self_le_rpow_of_le_one ht0 (div_le_one_of_le₀ (by linarith) hpos.le) hp1,
        Real.self_le_rpow_of_le_one hw0 (div_le_one_of_le₀ (by linarith) hpos.le) hp1]
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hpos.le p)
    rwa [mul_one, mul_add, ← Real.mul_rpow hpos.le ht0, ← Real.mul_rpow hpos.le hw0,
      mul_div_cancel₀ u hpos.ne', mul_div_cancel₀ v hpos.ne'] at hmul

/-- For `0 < γ ≤ 1`, the power map `rpowMap ⟨γ, hγ0.le⟩` (`t ↦ (t : ℝ) ^ γ`) on `unitInterval`
satisfies `HolderWith 1 ⟨γ, hγ0.le⟩`. -/
theorem holderWith_rpow_unitInterval {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    HolderWith 1 (⟨γ, hγ0.le⟩ : ℝ≥0) (rpowMap (⟨γ, hγ0.le⟩ : ℝ≥0)) :=
  holderWith_of_dist_le fun s t ↦ by
    have hle_of_le : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ^ γ - a ^ γ ≤ (b - a) ^ γ :=
      fun a b ha hab ↦ by
        have hadd := rpow_add_le_add_rpow_of_le_one ha (sub_nonneg.mpr hab) hγ0 hγ1
        rw [add_sub_cancel] at hadd; linarith
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    change |(s : ℝ) ^ γ - (t : ℝ) ^ γ| ≤ |(s : ℝ) - (t : ℝ)| ^ γ
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow s.2.1 hst hγ0.le)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hle_of_le s.1 t.1 s.2.1 hst
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow t.2.1 hts hγ0.le)),
        abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hle_of_le t.1 s.1 t.2.1 hts

/-- For `0 < γ ≤ α` and `α ≤ β`, the power map `t ↦ (t : ℝ) ^ γ` does not belong to
`J_{α, β}[0, 1]`. -/
theorem not_memIntegralHolder_rpow_of_le {α β γ : ℝ} (hγ0 : 0 < γ) (hγα : γ ≤ α) (hαβ : α ≤ β) :
    ¬ MemIntegralHolder α β (rpowMap (⟨γ, hγ0.le⟩ : ℝ≥0)) := by
  have hα0 : 0 < α := hγ0.trans_le hγα
  let x : C(unitInterval, ℝ) := rpowMap (⟨γ, hγ0.le⟩ : ℝ≥0)
  change ¬ MemIntegralHolder α β x
  rw [memIntegralHolder_iff, not_not, integralHolderFunctional_def, integralHolderFunctionalOn_def]
  refine integralHolder_diverges_of_shell_lower (c := 1) zero_lt_one fun k σ hσ ↦
    ENNReal.ofReal_le_ofReal ?_
  have hσ_pos : 0 < σ := (pow_pos (by norm_num) (k + 1)).trans hσ.1
  have hσ_le : σ ≤ 1 := hσ.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  let tσ : unitInterval := ⟨σ, ⟨hσ_pos.le, hσ_le⟩⟩
  have hmod_ge : σ ^ α ≤ x.modulusOfContinuity σ := by
    have hle := ContinuousMap.dist_le_modulusOfContinuity (γ := x) hσ_pos.le
      (by simp [tσ, Subtype.dist_eq, abs_of_pos hσ_pos] : dist tσ (0 : unitInterval) ≤ σ)
    have hxt : x tσ = σ ^ γ := rfl
    have hx0 : x 0 = 0 := Real.zero_rpow hγ0.ne'
    rw [Real.dist_eq, hxt, hx0, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hσ_pos γ)] at hle
    exact (Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le hγα).trans hle
  have hrpow : σ ^ β ≤ (x.modulusOfContinuity σ) ^ (β / α) := by
    rw [show σ ^ β = (σ ^ α) ^ (β / α) by rw [← Real.rpow_mul hσ_pos.le, mul_div_cancel₀ β hα0.ne']]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hσ_pos.le α) hmod_ge
      (div_pos (hα0.trans_le hαβ) hα0).le
  have hker : (2 : ℝ) ^ k ≤ σ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← inv_inv ((2 : ℝ) ^ k), ← inv_pow]; exact inv_anti₀ hσ_pos hσ.2
  calc 1 * (2 : ℝ) ^ k = (2 : ℝ) ^ k := one_mul _
    _ ≤ σ ^ (-1 : ℝ) := hker
    _ = σ ^ (-(β + 1)) * σ ^ β := by rw [← Real.rpow_add hσ_pos]; congr 1; ring
    _ ≤ σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α) :=
        mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hσ_pos.le _)

/-- For `0 < α ≤ β`, the critical power function `t ↦ t ^ α` on `unitInterval` does not belong to
`J_{α, β}[0, 1]`. -/
theorem not_memIntegralHolder_rpow_self {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) :
    ¬ MemIntegralHolder α β
      ⟨fun t : unitInterval ↦ (t : ℝ) ^ α,
        continuous_subtype_val.rpow_const fun _ ↦ Or.inr hα0.le⟩ :=
  not_memIntegralHolder_rpow_of_le hα0 le_rfl hαβ

/-- Strict separation `J_{α, β}[0, 1] ⊊ C^γ[0, 1]` for `0 < γ ≤ α ≤ 1` and `α ≤ β`: there exists
a `1`-bounded `γ`-Hölder map on `unitInterval` not belonging to `J_{α, β}[0, 1]`. -/
theorem exists_holderWith_not_memIntegralHolder {α β γ : ℝ} (hγ0 : 0 < γ) (hγα : γ ≤ α)
    (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    ∃ x : C(unitInterval, ℝ), HolderWith 1 ⟨γ, hγ0.le⟩ x ∧ ¬ MemIntegralHolder α β x :=
  ⟨rpowMap (⟨γ, hγ0.le⟩ : ℝ≥0), holderWith_rpow_unitInterval hγ0 (hγα.trans hα1),
    not_memIntegralHolder_rpow_of_le hγ0 hγα hαβ⟩

/-- Strict separation `⋃_{γ ∈ (α, 1]} C^γ[0, 1] ⊊ J_{α, β}[0, 1]` for `0 < α < γ ≤ 1` and
`α ≤ β`: for every `γ ∈ (α, 1]`, there exists `x ∈ J_{α, β}[0, 1]` that fails to be `γ`-Hölder
with any constant `C : ℝ≥0`. -/
theorem exists_memIntegralHolder_not_holderWith {α β γ : ℝ} (hα0 : 0 < α) (hαγ : α < γ)
    (hγ1 : γ ≤ 1) (hαβ : α ≤ β) :
    ∃ x : C(unitInterval, ℝ),
      MemIntegralHolder α β x ∧ ∀ C : ℝ≥0, ¬ HolderWith C ⟨γ, (hα0.trans hαγ).le⟩ x := by
  let μ : ℝ := (α + γ) / 2
  have hμ0 : 0 < μ := by dsimp [μ]; linarith
  have hαμ : α < μ := by dsimp [μ]; linarith
  have hμγ : μ < γ := by dsimp [μ]; linarith
  have hμ1 : μ ≤ 1 := by dsimp [μ]; linarith
  let x : C(unitInterval, ℝ) := rpowMap (⟨μ, hμ0.le⟩ : ℝ≥0)
  have hxH : HolderWith 1 (⟨μ, hμ0.le⟩ : ℝ≥0) x := holderWith_rpow_unitInterval hμ0 hμ1
  have hxMem : MemIntegralHolder α β x :=
    memIntegralHolder_of_modulus_le_rpow hα0 hαμ hαβ (L := 1) fun σ hσ ↦
      (x.modulusOfContinuity_le_iff hσ.1.le (mul_nonneg zero_le_one
        (Real.rpow_nonneg hσ.1.le μ))).mpr fun s t hst ↦ by
        have hle := hxH.dist_le_of_le hst
        rwa [NNReal.coe_one] at hle
  refine ⟨x, hxMem, fun C hC ↦ ?_⟩
  let B : ℝ := (C : ℝ) + 2
  have hB1 : 1 < B := by dsimp [B]; linarith [C.coe_nonneg]
  have hsub_pos : 0 < γ - μ := sub_pos.mpr hμγ
  let s : ℝ := B ^ (-(1 / (γ - μ)))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (zero_lt_one.trans hB1) _
  have hs_le : s ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hB1.le
    (neg_nonpos.mpr (div_nonneg zero_le_one hsub_pos.le))).trans_eq (Real.rpow_zero B)
  let t : unitInterval := ⟨s, ⟨hs_pos.le, hs_le⟩⟩
  have hdist : dist (x t) (x 0) ≤ (C : ℝ) * dist t 0 ^ γ := hC.dist_le t 0
  have hxt : x t = s ^ μ := rfl
  have hx0 : x 0 = 0 := Real.zero_rpow hμ0.ne'
  have hdist_rhs : dist t 0 = s := by simp [t, Subtype.dist_eq, abs_of_pos hs_pos]
  rw [Real.dist_eq, hxt, hx0, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hs_pos μ),
    hdist_rhs] at hdist
  have hsplit : s ^ γ = s ^ μ * s ^ (γ - μ) := by
    rw [← Real.rpow_add hs_pos, add_sub_cancel]
  rw [hsplit, ← mul_assoc, mul_comm (C : ℝ) (s ^ μ), mul_assoc] at hdist
  have hcancel : 1 ≤ (C : ℝ) * s ^ (γ - μ) :=
    (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hs_pos μ)).mp (by simpa using hdist)
  have hs_pow : s ^ (γ - μ) = B⁻¹ := by
    dsimp [s]; rw [← Real.rpow_mul (zero_lt_one.trans hB1).le,
      show -(1 / (γ - μ)) * (γ - μ) = -1 by field_simp [hsub_pos.ne'], Real.rpow_neg_one]
  rw [hs_pow] at hcancel
  have hB_le : B ≤ (C : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hcancel (zero_lt_one.trans hB1).le
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ (zero_lt_one.trans hB1).ne', mul_one] at hm
  dsimp [B] at hB_le; linarith

end PowerWitnessesAndStrictSeparation

end IntegralHolder
