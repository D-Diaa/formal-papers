/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff

import PaperLib.Analysis.NonlinearPotentialPDE.DyadicBesselCapacity.DyadicMartingaleMax
import PaperLib.Analysis.NonlinearPotentialPDE.DyadicBesselCapacity.FiniteTreeCapacity
import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.GoodLambda

/-!
# Phuc–Verbitsky Bessel Capacity Domination to Localized Wolff Testing

This module proves implication `(2) → (3)` of the Phuc–Verbitsky four-way Lane–Emden equivalence:

1. **Inner regularity extension of Bessel capacity domination**: for a finite measure `μ` on `Ω`
   supported in a compact subset `K ⊆ Ω` satisfying `SatisfiesBesselCapacityCond p q Ω μ`, the
   domination `μ (E ∩ K) ≤ C₁ * besselCapacity p (q / (q - p + 1)) (E ∩ K)` extends from compact
   subsets of `Ω` to arbitrary measurable sets `E`.
2. **Uniform finite-tree `L^{s'}` trace inequality**: combining the extended Bessel capacity
   condition, dyadic layer-cake summation, `hansson_finiteDyadicRiesz_le`, Tonelli
   self-adjointness (`lintegral_finiteDyadicRieszFn_eq`), and Hölder's inequality yields a bound
   `∫⁻ finiteDyadicRiesz e p k₀ M ν ^ s' ≤ C_unif * ν Set.univ` uniform in `e`, `M`, `x₀`, `r`,
   with `C_unif` independent of `K` and `μ`.
3. **Capacity-to-Wolff implication `(2) → (3)`**
   (`PaperLib.satisfiesWolffTestingCond_of_besselCapacityCond`): passing `M → ∞` via monotone
   convergence (`tendsto_finiteDyadicRiesz_dyadicRieszPotential`), summing over the `3 ^ N` shifted
   dyadic grids (`fracMaxTrunc_le_sum_dyadicRieszPotential`), applying Muckenhoupt–Wheeden
   (`truncatedWolffPotential_lq_le_fracMax`) on compact subsets `K ⊆ Ω`, and taking an
   inner-regular compact exhaustion of bounded measurable `Ω` establishes
   `SatisfiesWolffTestingCond p q Ω μ`.
4. **Bounded-density corollary** (`PaperLib.satisfiesWolffTestingCond_withDensity_of_le`): any
   upper-bounded nonnegative density on a bounded measurable set `Ω ⊆ ℝ^N` satisfies
   `SatisfiesWolffTestingCond p q Ω`.

## Main declarations

* `PaperLib.satisfiesWolffTestingCond_of_besselCapacityCond`: Phuc–Verbitsky implication
  `(2) → (3)` from `SatisfiesBesselCapacityCond` to `SatisfiesWolffTestingCond` on bounded
  measurable sets.
* `PaperLib.satisfiesWolffTestingCond_withDensity_of_le`: bounded-density Wolff testing criterion
  on bounded measurable sets.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open TauCeti.PDE
open scoped ENNReal NNReal Topology

namespace PaperLib

/-! ### 1. Inner Regularity Extension and Uniform Finite-Tree Trace Bound -/

section TraceBound

private lemma measure_inter_le_mul_besselCapacity {N : ℕ} {p q C₁ : ℝ}
    {Ω K : Set (EuclideanSpace ℝ (Fin N))} (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (hμΩ : μ Ω < ⊤)
    (hC₁ : ∀ F, IsCompact F → F ⊆ Ω →
      μ F ≤ ENNReal.ofReal C₁ * besselCapacity p (q / (q - p + 1)) F)
    {E : Set (EuclideanSpace ℝ (Fin N))} (hE : MeasurableSet E) :
    μ (E ∩ K) ≤ ENNReal.ofReal C₁ * besselCapacity p (q / (q - p + 1)) (E ∩ K) := by
  let μK : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict K
  have : IsFiniteMeasure μK := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hK_sub).trans_lt hμΩ⟩
  rw [← Measure.restrict_apply hE, hE.measure_eq_iSup_isCompact μK]
  refine iSup₂_le fun F hFE ↦ iSup_le fun hF_comp ↦ ?_
  rw [Measure.restrict_apply hF_comp.measurableSet]
  exact (hC₁ (F ∩ K) (hF_comp.inter hK_comp) (Set.inter_subset_right.trans hK_sub)).trans
    (mul_le_mul_of_nonneg_left
      (besselCapacity_mono p _ (Set.inter_subset_inter_left K hFE)) zero_le)

private lemma exists_zpow_lt_le {t : ℝ} (ht : 0 < t) :
    ∃ k : ℤ, (2 : ℝ) ^ k < t ∧ t ≤ (2 : ℝ) ^ (k + 1) := by
  obtain ⟨j, hj1, hj2⟩ := exists_mem_Ico_zpow ht one_lt_two
  rcases hj1.eq_or_lt with heq | hlt
  · refine ⟨j - 1, ?_, ?_⟩
    · rw [← heq]
      exact zpow_lt_zpow_right₀ one_lt_two (by omega)
    · rw [sub_add_cancel, heq]
  · exact ⟨j, hlt, hj2.le⟩

private lemma finiteDyadicRieszFn_rpow_lt_top {N : ℕ} (e : Fin N → Fin 3) (p s' : ℝ) (k₀ : ℤ)
    (M : ℕ) {ν : Measure (EuclideanSpace ℝ (Fin N))} (hν : ν Set.univ < ⊤)
    (hs'1 : 0 ≤ s' - 1) (y : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicRieszFn e p k₀ M (fun x ↦ finiteDyadicRiesz e p k₀ M ν x ^ (s' - 1)) y < ⊤ := by
  let B₀ : ℝ≥0∞ := (∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) * ν Set.univ
  have hB₀_lt : B₀ < ⊤ := ENNReal.mul_lt_top
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top) hν
  have hpt : ∀ x, finiteDyadicRiesz e p k₀ M ν x ^ (s' - 1) ≤ B₀ ^ (s' - 1) := fun x ↦ by
    refine ENNReal.rpow_le_rpow ?_ hs'1
    dsimp only [B₀]
    rw [finiteDyadicRiesz_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _))
      zero_le
  rw [finiteDyadicRieszFn_def, finiteDyadicRiesz_def]
  refine ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [withDensity_apply _ (measurableSet_shiftedDyadicCube e k _)]
  calc ∫⁻ x in shiftedDyadicCube e k (shiftedDyadicIndex e k y),
          finiteDyadicRiesz e p k₀ M ν x ^ (s' - 1) ∂volume
      ≤ ∫⁻ _x in shiftedDyadicCube e k (shiftedDyadicIndex e k y), B₀ ^ (s' - 1) ∂volume :=
        setLIntegral_mono' (measurableSet_shiftedDyadicCube e k _) fun x _ ↦ hpt x
    _ = B₀ ^ (s' - 1) * volume (shiftedDyadicCube e k (shiftedDyadicIndex e k y)) :=
        setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs'1 hB₀_lt.ne)
        (volume_shiftedDyadicCube_ne_top e k _).lt_top

private lemma lintegral_finiteDyadicRiesz_rpow_le_of_besselCapacity {N : ℕ} [NeZero N]
    {p q R₀ C₁ : ℝ} (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hq : p - 1 < q)
    (hR₀ : 0 < R₀) (hC₁_nn : 0 ≤ C₁)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (hμΩ : μ Ω < ⊤)
    (hC₁ : ∀ F, IsCompact F → F ⊆ Ω →
      μ F ≤ ENNReal.ofReal C₁ * besselCapacity p (q / (q - p + 1)) F) :
    ∃ C_unif : ℝ, 0 ≤ C_unif ∧ ∀ (K : Set (EuclideanSpace ℝ (Fin N))),
      IsCompact K → K ⊆ Ω →
      ∀ (e : Fin N → Fin 3) (k₀ : ℤ), (2 : ℝ) ^ k₀ ≤ R₀ →
      ∀ (M : ℕ) {ν : Measure (EuclideanSpace ℝ (Fin N))},
        ν ≤ μ.restrict K →
        ∫⁻ x, finiteDyadicRiesz e p k₀ M ν x ^ (q / (p - 1)) ∂volume ≤
          ENNReal.ofReal C_unif * ν Set.univ := by
  have hp : 0 < p := zero_lt_one.trans hp1
  let s' : ℝ := q / (p - 1)
  let s : ℝ := q / (q - p + 1)
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < q := by linarith
  have hq_sub : 0 < q - p + 1 := by linarith
  have hs : 1 < s := (one_lt_div hq_sub).mpr (by linarith)
  have hs' : 1 < s' := (one_lt_div hp1_pos).mpr hq
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs'0 : 0 < s' := zero_lt_one.trans hs'
  have hs'1 : 0 < s' - 1 := sub_pos.mpr hs'
  have hconj : 1 / s + 1 / s' = 1 := by
    dsimp only [s, s']
    field_simp [hq0.ne', hq_sub.ne', hp1_pos.ne']
    ring
  have hs_conj : s.HolderConjugate s' :=
    Real.holderConjugate_iff.mpr ⟨hs, by rw [one_div, one_div] at hconj; exact hconj⟩
  have hss'_mul : (s' - 1) * s = s' := by
    dsimp only [s, s']
    field_simp [hq_sub.ne', hp1_pos.ne']
    ring
  obtain ⟨C_H, hC_H_pos, hH⟩ :=
    hansson_finiteDyadicRiesz_le (N := N) hp hpN hs hs' hconj hR₀
  let C_unif : ℝ := ((2 : ℝ) ^ s * C₁ * C_H) ^ (s' / s)
  have hC_unif_nn : 0 ≤ C_unif := Real.rpow_nonneg (by positivity) _
  refine ⟨C_unif, hC_unif_nn, fun K hK_comp hK_sub e k₀ hk₀ M ν hν_le ↦ ?_⟩
  have hν_fin : ν Set.univ < ⊤ := by
    calc ν Set.univ ≤ (μ.restrict K) Set.univ := hν_le Set.univ
      _ = μ K := Measure.restrict_apply_univ K
      _ ≤ μ Ω := measure_mono hK_sub
      _ < ⊤ := hμΩ
  have hν_supp : ν Kᶜ = 0 := by
    refine le_antisymm ((hν_le Kᶜ).trans_eq ?_) zero_le
    rw [Measure.restrict_apply hK_comp.measurableSet.compl, Set.compl_inter_self, measure_empty]
  let J : ℝ≥0∞ := ∫⁻ x, finiteDyadicRiesz e p k₀ M ν x ^ s' ∂volume
  have hJ_lt : J < ⊤ :=
    lintegral_finiteDyadicRiesz_rpow_lt_top e p k₀ M hν_supp hK_comp.isBounded hν_fin hs'0
  by_cases hJ0 : J = 0
  · rw [show ∫⁻ x, finiteDyadicRiesz e p k₀ M ν x ^ s' ∂volume = J from rfl, hJ0]
    exact zero_le
  let g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
    fun x ↦ finiteDyadicRiesz e p k₀ M ν x ^ (s' - 1)
  have hg_meas : Measurable g := (measurable_finiteDyadicRiesz e p k₀ M ν).pow_const _
  have hg_s : ∫⁻ x, g x ^ s ∂volume = J := by
    refine lintegral_congr fun x ↦ ?_
    dsimp only [g]
    rw [← ENNReal.rpow_mul, hss'_mul]
  let u : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := finiteDyadicRieszFn e p k₀ M g
  have hu_meas : Measurable u := measurable_finiteDyadicRieszFn e p k₀ M g
  have hlayer : ∫⁻ y, u y ^ s ∂ν ≤ ENNReal.ofReal ((2 : ℝ) ^ s * C₁ * C_H) * J := by
    let E : ℤ → Set (EuclideanSpace ℝ (Fin N)) :=
      fun k ↦ {y ∈ K | ENNReal.ofReal ((2 : ℝ) ^ k) < u y}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
      hK_comp.measurableSet.inter (measurableSet_lt measurable_const hu_meas)
    have hpt : ∀ y ∈ K, u y ^ s ≤ ENNReal.ofReal ((2 : ℝ) ^ s) *
        ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * (E k).indicator 1 y := by
      intro y hyK
      by_cases hy0 : u y = 0
      · simp [hy0, ENNReal.zero_rpow_of_pos hs0]
      have hy_top : u y < ⊤ := finiteDyadicRieszFn_rpow_lt_top e p s' k₀ M hν_fin hs'1.le y
      have hy_pos : 0 < (u y).toReal := ENNReal.toReal_pos hy0 hy_top.ne
      obtain ⟨k, hk1, hk2⟩ := exists_zpow_lt_le hy_pos
      have hyE : y ∈ E k := ⟨hyK, by
        rw [← ENNReal.ofReal_toReal hy_top.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hy_pos).mpr hk1⟩
      have hpow_le :
          u y ^ s ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) := by
        rw [← ENNReal.ofReal_toReal hy_top.ne, ENNReal.ofReal_rpow_of_nonneg hy_pos.le hs0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two s)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (u y).toReal ^ s ≤ ((2 : ℝ) ^ (k + 1)) ^ s :=
              Real.rpow_le_rpow hy_pos.le hk2 hs0.le
          _ = (2 : ℝ) ^ s * ((2 : ℝ) ^ k) ^ s := by
              rw [zpow_add_one₀ two_ne_zero, mul_comm ((2 : ℝ) ^ k) 2,
                Real.mul_rpow zero_le_two (zpow_nonneg zero_le_two k)]
      have hterm : ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * (E k).indicator 1 y ≤
          ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * (E j).indicator 1 y :=
        le_tsum (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * (E j).indicator 1 y) k
      calc u y ^ s ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) := hpow_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
              (ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * (E k).indicator 1 y) := by
            rw [Set.indicator_of_mem hyE, Pi.one_apply, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hterm zero_le
    have hae_K : ∀ᵐ y ∂ν, y ∈ K := ae_iff.mpr hν_supp
    have hsum_int : ∫⁻ y, (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) *
        (E k).indicator 1 y) ∂ν =
        ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * ν (E k) := by
      rw [lintegral_tsum (f := fun k y ↦
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * (E k).indicator 1 y) fun k ↦
        (measurable_const.mul (measurable_one.indicator (hE_meas k))).aemeasurable]
      refine tsum_congr fun k ↦ ?_
      rw [lintegral_const_mul _ (measurable_one.indicator (hE_meas k)),
        lintegral_indicator (hE_meas k)]
      simp
    have htsum_le : ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * ν (E k) ≤
        ENNReal.ofReal (C₁ * C_H) * J := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      by_cases hF : F.Nonempty
      · let k_min : ℤ := F.min' hF
        let k_max : ℤ := F.max' hF
        have hF_sub : F ⊆ Finset.Icc k_min k_max := fun k hk ↦
          Finset.mem_Icc.mpr ⟨F.min'_le k hk, F.le_max' k hk⟩
        have hνE : ∀ k : ℤ, ν (E k) ≤ ENNReal.ofReal C₁ * besselCapacity p s (E k) := fun k ↦ by
          have hEK : E k ∩ K = E k := Set.inter_eq_left.mpr fun _ hx ↦ hx.1
          calc ν (E k) ≤ (μ.restrict K) (E k) := hν_le (E k)
            _ = μ (E k ∩ K) := Measure.restrict_apply (hE_meas k)
            _ ≤ ENNReal.ofReal C₁ * besselCapacity p s (E k ∩ K) :=
                measure_inter_le_mul_besselCapacity hK_comp hK_sub hμΩ hC₁ (hE_meas k)
            _ = ENNReal.ofReal C₁ * besselCapacity p s (E k) := by rw [hEK]
        calc ∑ k ∈ F, ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * ν (E k)
            ≤ ∑ k ∈ Finset.Icc k_min k_max,
                ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * ν (E k) := Finset.sum_le_sum_of_subset hF_sub
          _ ≤ ∑ k ∈ Finset.Icc k_min k_max, ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) *
                (ENNReal.ofReal C₁ * besselCapacity p s (E k)) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hνE k) zero_le
          _ = ENNReal.ofReal C₁ * ∑ k ∈ Finset.Icc k_min k_max,
                ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * besselCapacity p s (E k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C_H * ∫⁻ x, g x ^ s ∂volume) :=
              mul_le_mul_of_nonneg_left (hH e k₀ hk₀ M hK_comp hg_meas k_min k_max) zero_le
          _ = ENNReal.ofReal (C₁ * C_H) * J := by
              rw [hg_s, ← mul_assoc, ← ENNReal.ofReal_mul hC₁_nn]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
        exact zero_le
    calc ∫⁻ y, u y ^ s ∂ν
        ≤ ∫⁻ y, ENNReal.ofReal ((2 : ℝ) ^ s) * ∑' k : ℤ,
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * (E k).indicator 1 y ∂ν :=
          lintegral_mono_ae (hae_K.mono hpt)
      _ = ENNReal.ofReal ((2 : ℝ) ^ s) * ∑' k : ℤ,
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * ν (E k) := by
          rw [lintegral_const_mul _ (Measurable.tsum (f := fun k y ↦
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * (E k).indicator 1 y) fun k ↦
            measurable_const.mul (measurable_one.indicator (hE_meas k))), hsum_int]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * (ENNReal.ofReal (C₁ * C_H) * J) :=
          mul_le_mul_of_nonneg_left htsum_le zero_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ s * C₁ * C_H) * J := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc ((2 : ℝ) ^ s)]
  have hJ_eq : J = ∫⁻ y, u y ∂ν := by
    have hsplit : (fun x ↦ finiteDyadicRiesz e p k₀ M ν x ^ s') =
        fun x ↦ g x * finiteDyadicRiesz e p k₀ M ν x := by
      ext x
      dsimp only [g]
      calc finiteDyadicRiesz e p k₀ M ν x ^ s'
          = finiteDyadicRiesz e p k₀ M ν x ^ ((s' - 1) + 1) := by ring_nf
        _ = finiteDyadicRiesz e p k₀ M ν x ^ (s' - 1) * finiteDyadicRiesz e p k₀ M ν x ^ 1 :=
            ENNReal.rpow_add_of_nonneg _ _ hs'1.le zero_le_one
        _ = _ := by rw [ENNReal.rpow_one]
    dsimp only [J, u]
    rw [hsplit, ← lintegral_finiteDyadicRieszFn_eq e p k₀ M ν hg_meas]
  have hJ_holder : J ≤ (∫⁻ y, u y ^ s ∂ν) ^ (1 / s) * (ν Set.univ) ^ (1 / s') := by
    calc J = ∫⁻ y, u y * (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) y ∂ν := by
          simp only [hJ_eq, Pi.one_apply, mul_one]
      _ ≤ (∫⁻ y, u y ^ s ∂ν) ^ (1 / s) *
            (∫⁻ _y, (1 : ℝ≥0∞) ^ s' ∂ν) ^ (1 / s') :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq ν hs_conj hu_meas.aemeasurable
            measurable_one.aemeasurable
      _ = (∫⁻ y, u y ^ s ∂ν) ^ (1 / s) * (ν Set.univ) ^ (1 / s') := by
          simp
  have hJ_self : J ≤ (ENNReal.ofReal ((2 : ℝ) ^ s * C₁ * C_H) ^ (1 / s) *
      (ν Set.univ) ^ (1 / s')) * J ^ (1 / s) := by
    calc J ≤ (∫⁻ y, u y ^ s ∂ν) ^ (1 / s) * (ν Set.univ) ^ (1 / s') := hJ_holder
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ s * C₁ * C_H) * J) ^ (1 / s) * (ν Set.univ) ^ (1 / s') :=
          mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hlayer (by positivity)) zero_le
      _ = (ENNReal.ofReal ((2 : ℝ) ^ s * C₁ * C_H) ^ (1 / s) * (ν Set.univ) ^ (1 / s')) *
            J ^ (1 / s) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring
  have hJs_pos : 0 < J ^ (1 / s) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hJ0) hJ_lt.ne
  have hJs_top : J ^ (1 / s) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hJ_lt.ne).ne
  have hJ_split : J ^ (1 / s') * J ^ (1 / s) = J := by
    rw [← ENNReal.rpow_add _ _ hJ0 hJ_lt.ne, add_comm (1 / s') (1 / s), hconj, ENNReal.rpow_one]
  have hJ_div : J ^ (1 / s') ≤
      ENNReal.ofReal ((2 : ℝ) ^ s * C₁ * C_H) ^ (1 / s) * (ν Set.univ) ^ (1 / s') := by
    calc J ^ (1 / s')
        = (J ^ (1 / s') * J ^ (1 / s)) * (J ^ (1 / s))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hJs_pos.ne' hJs_top, mul_one]
      _ = J * (J ^ (1 / s))⁻¹ := by rw [hJ_split]
      _ ≤ ((ENNReal.ofReal ((2 : ℝ) ^ s * C₁ * C_H) ^ (1 / s) * (ν Set.univ) ^ (1 / s')) *
            J ^ (1 / s)) * (J ^ (1 / s))⁻¹ := mul_le_mul_left hJ_self _
      _ = _ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hJs_pos.ne' hJs_top, mul_one]
  calc J = (J ^ (1 / s')) ^ s' := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs'0.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ s * C₁ * C_H) ^ (1 / s) * (ν Set.univ) ^ (1 / s')) ^ s' :=
        ENNReal.rpow_le_rpow hJ_div hs'0.le
    _ = ENNReal.ofReal C_unif * ν Set.univ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs'0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hs'0.ne', ENNReal.rpow_one, one_div_mul_eq_div,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hs'0.le hs0.le)]

end TraceBound

/-! ### 2. Phuc–Verbitsky Implication `(2) → (3)` -/

section CapacityToWolff

private lemma rpow_finsetSum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    (∑ i ∈ s, f i) ^ q ≤ (s.card : ℝ≥0∞) ^ q * ∑ i ∈ s, f i ^ q := by
  have h1 : ∀ i ∈ s, f i ≤ (∑ j ∈ s, f j ^ q) ^ (1 / q) := fun i hi ↦ by
    calc f i = (f i ^ q) ^ (1 / q) := by
          rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow
            (Finset.single_le_sum (f := fun j ↦ f j ^ q) (fun _ _ ↦ zero_le) hi) (by positivity)
  calc (∑ i ∈ s, f i) ^ q
      ≤ (∑ _i ∈ s, (∑ j ∈ s, f j ^ q) ^ (1 / q)) ^ q :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum h1) hq.le
    _ = ((s.card : ℝ≥0∞) * (∑ j ∈ s, f j ^ q) ^ (1 / q)) ^ q := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (s.card : ℝ≥0∞) ^ q * ∑ j ∈ s, f j ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div,
          inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]

/-- **Phuc–Verbitsky `(2) → (3)`: Bessel capacity domination implies localized Wolff testing.**
For `N ≥ 1`, `1 < p < N`, `q > p - 1`, any bounded measurable set `Ω ⊆ ℝ^N`, and any measure `μ`
finite on `Ω` (`μ Ω < ⊤`), if `SatisfiesBesselCapacityCond p q Ω μ`, then
`SatisfiesWolffTestingCond p q Ω μ`. When `Metric.diam Ω = 0` (which under `Bornology.IsBounded Ω`
occurs only when `Ω.Subsingleton`), the truncated Wolff potential vanishes identically. -/
theorem satisfiesWolffTestingCond_of_besselCapacityCond {N : ℕ} [NeZero N] {p q : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hq : p - 1 < q)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (hμΩ : μ Ω < ⊤)
    (hcap : SatisfiesBesselCapacityCond p q Ω μ) :
    SatisfiesWolffTestingCond p q Ω μ := by
  rw [satisfiesWolffTestingCond_iff]
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < q := by linarith
  by_cases hdiam : Metric.diam Ω ≤ 0
  · refine ⟨0, le_rfl, fun x₀ r _ ↦ ?_⟩
    have h2diam : 2 * Metric.diam Ω ≤ 0 := by linarith
    have h0 : ∀ x, TauCeti.truncatedWolffPotential (μ.restrict (Metric.ball x₀ r ∩ Ω)) 1 p (N : ℝ)
        (2 * Metric.diam Ω) x ^ q = 0 := fun x ↦ by
      rw [TauCeti.truncatedWolffPotential_of_nonpos _ _ _ _ h2diam, ENNReal.zero_rpow_of_pos hq0]
    simp [h0]
  have _ := hΩb
  have hdiam_pos : 0 < Metric.diam Ω := not_le.mp hdiam
  let Rstar : ℝ := 2 * Metric.diam Ω
  have hRstar_pos : 0 < Rstar := mul_pos two_pos hdiam_pos
  have hk₀_ex : ∃ k₀ : ℤ, 6 * Rstar ≤ (2 : ℝ) ^ k₀ ∧ (2 : ℝ) ^ k₀ ≤ 12 * Rstar := by
    obtain ⟨j, hj1, hj2⟩ := exists_mem_Ico_zpow (mul_pos (by norm_num : (0 : ℝ) < 6) hRstar_pos)
      one_lt_two
    refine ⟨j + 1, hj2.le, ?_⟩
    rw [zpow_add_one₀ two_ne_zero]
    linarith
  obtain ⟨k₀, hk₀_lo, hk₀_le⟩ := hk₀_ex
  let R₀ : ℝ := 12 * Rstar
  have hR₀_pos : 0 < R₀ := by positivity
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := satisfiesBesselCapacityCond_iff.mp hcap
  let s' : ℝ := q / (p - 1)
  have hs' : 1 < s' := (one_lt_div hp1_pos).mpr hq
  have hs'0 : 0 < s' := zero_lt_one.trans hs'
  have hsq : s' * (p - 1) = q := div_mul_cancel₀ q hp1_pos.ne'
  obtain ⟨C_unif, _, htrace⟩ :=
    lintegral_finiteDyadicRiesz_rpow_le_of_besselCapacity hp1 hpN hq hR₀_pos hC₁_nn hμΩ hC₁
  obtain ⟨C_mw, hC_mw_pos, hmw⟩ :=
    truncatedWolffPotential_lq_le_fracMax (N := N) hp1 hpN hs'
  let C_grid : ℝ := ((6 : ℝ) ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s' *
    ((3 : ℕ) ^ N : ℝ) * C_unif
  let C₂ : ℝ := C_mw * C_grid
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg hC_mw_pos.le (by positivity)
  have hcompact_bound : ∀ K : Set (EuclideanSpace ℝ (Fin N)),
      IsCompact K → K ⊆ Ω → ∀ (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ), 0 < r →
      ∫⁻ x in Metric.ball x₀ r,
        TauCeti.truncatedWolffPotential (μ.restrict (Metric.ball x₀ r ∩ K)) 1 p (N : ℝ) Rstar x ^ q
          ∂volume ≤
        ENNReal.ofReal C₂ * μ (Metric.ball x₀ r ∩ K) := by
    intro K hK_comp hK_sub x₀ r _
    let ν : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict (Metric.ball x₀ r ∩ K)
    have hν_le : ν ≤ μ.restrict K := by
      calc ν = (μ.restrict K).restrict (Metric.ball x₀ r) := by
            rw [Measure.restrict_restrict measurableSet_ball]
        _ ≤ μ.restrict K := Measure.restrict_le_self
    have hν_univ : ν Set.univ = μ (Metric.ball x₀ r ∩ K) := by
      dsimp only [ν]
      rw [Measure.restrict_apply_univ]
    have hdyadic_le : ∀ e : Fin N → Fin 3,
        ∫⁻ x, dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x ^ s' ∂volume ≤
          ENNReal.ofReal C_unif * ν Set.univ := fun e ↦ by
      have hm : ∀ M : ℕ, Measurable fun x ↦ finiteDyadicRiesz e p k₀ M ν x ^ s' := fun M ↦
        (measurable_finiteDyadicRiesz e p k₀ M ν).pow_const s'
      have hmono : Monotone fun M : ℕ ↦ fun x ↦ finiteDyadicRiesz e p k₀ M ν x ^ s' :=
        fun M₁ M₂ hM x ↦ ENNReal.rpow_le_rpow (finiteDyadicRiesz_mono_M e p k₀ ν hM x) hs'0.le
      have htend : ∀ x, Tendsto (fun M : ℕ ↦ finiteDyadicRiesz e p k₀ M ν x ^ s') atTop
          (nhds (dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x ^ s')) := fun x ↦
        ((ENNReal.continuous_rpow_const (y := s')).tendsto _).comp
          (tendsto_finiteDyadicRiesz_dyadicRieszPotential e p k₀ ν x)
      have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
        (fun M ↦ (hm M).aemeasurable) (ae_of_all _ fun x _ _ hM ↦ hmono hM x)
        (ae_of_all _ htend)
      exact le_of_tendsto' hlim fun M ↦ htrace K hK_comp hK_sub e k₀ hk₀_le M hν_le
    have hfrac_le : ∫⁻ x, fracMaxTrunc p Rstar ν x ^ s' ∂volume ≤
        ENNReal.ofReal C_grid * ν Set.univ := by
      have hpt : ∀ x, fracMaxTrunc p Rstar ν x ^ s' ≤
          ENNReal.ofReal (((6 : ℝ) ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s') *
            ∑ e : Fin N → Fin 3, dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x ^ s' := fun x ↦ by
        have h0 := ENNReal.rpow_le_rpow
          (fracMaxTrunc_le_sum_dyadicRieszPotential hpN.le hk₀_lo ν x) hs'0.le
        have hsum := rpow_finsetSum_le (Finset.univ : Finset (Fin N → Fin 3))
          (fun e ↦ dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x) hs'0
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
        have h6 : (ENNReal.ofReal ((6 : ℝ) ^ ((N : ℝ) - p))) ^ s' =
            ENNReal.ofReal (((6 : ℝ) ^ ((N : ℝ) - p)) ^ s') :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hs'0.le
        have h3 : ((3 ^ N : ℕ) : ℝ≥0∞) ^ s' = ENNReal.ofReal (((3 : ℕ) ^ N : ℝ) ^ s') := by
          rw [← ENNReal.ofReal_natCast (3 ^ N),
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hs'0.le, Nat.cast_pow, Nat.cast_ofNat]
        calc fracMaxTrunc p Rstar ν x ^ s'
            ≤ (ENNReal.ofReal ((6 : ℝ) ^ ((N : ℝ) - p)) *
                ∑ e : Fin N → Fin 3, dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x) ^ s' := h0
          _ = ENNReal.ofReal ((6 : ℝ) ^ ((N : ℝ) - p)) ^ s' *
                (∑ e : Fin N → Fin 3, dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x) ^ s' :=
              ENNReal.mul_rpow_of_nonneg _ _ hs'0.le
          _ ≤ ENNReal.ofReal (((6 : ℝ) ^ ((N : ℝ) - p)) ^ s') *
                (((3 ^ N : ℕ) : ℝ≥0∞) ^ s' *
                  ∑ e : Fin N → Fin 3, dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x ^ s') := by
              rw [h6]; gcongr
          _ = ENNReal.ofReal (((6 : ℝ) ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s') *
                ∑ e : Fin N → Fin 3, dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x ^ s' := by
              rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      calc ∫⁻ x, fracMaxTrunc p Rstar ν x ^ s' ∂volume
          ≤ ∫⁻ x, ENNReal.ofReal (((6 : ℝ) ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s') *
              ∑ e : Fin N → Fin 3, dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x ^ s' ∂volume :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (((6 : ℝ) ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s') *
              ∑ e : Fin N → Fin 3,
                ∫⁻ x, dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x ^ s' ∂volume := by
            rw [lintegral_const_mul _ (Finset.measurable_sum _ fun e _ ↦
              (measurable_dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν).pow_const _),
              lintegral_finsetSum _ fun e _ ↦
                (measurable_dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν).pow_const _]
        _ ≤ ENNReal.ofReal (((6 : ℝ) ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s') *
              ∑ _e : Fin N → Fin 3, ENNReal.ofReal C_unif * ν Set.univ := by
            gcongr with e _; exact hdyadic_le e
        _ = ENNReal.ofReal C_grid * ν Set.univ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, C_grid]
            rw [← ENNReal.ofReal_natCast (3 ^ N),
              ← mul_assoc (ENNReal.ofReal ((3 ^ N : ℕ) : ℝ)) (ENNReal.ofReal C_unif),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← mul_assoc (ENNReal.ofReal (((6 : ℝ) ^ ((N : ℝ) - p)) ^ s' * _))
                (ENNReal.ofReal (((3 ^ N : ℕ) : ℝ) * C_unif)),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; push_cast; ring
    calc ∫⁻ x in Metric.ball x₀ r,
            TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) Rstar x ^ q ∂volume
        ≤ ∫⁻ x, TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) Rstar x ^ q ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) Rstar x ^ (s' * (p - 1)) ∂volume := by
          rw [hsq]
      _ ≤ ENNReal.ofReal C_mw * ∫⁻ x, fracMaxTrunc p Rstar ν x ^ s' ∂volume := hmw hRstar_pos ν
      _ ≤ ENNReal.ofReal C_mw * (ENNReal.ofReal C_grid * ν Set.univ) :=
          mul_le_mul_of_nonneg_left hfrac_le zero_le
      _ = ENNReal.ofReal C₂ * μ (Metric.ball x₀ r ∩ K) := by
          rw [hν_univ, ← mul_assoc, ← ENNReal.ofReal_mul hC_mw_pos.le]
  by_cases hμ0 : μ Ω = 0
  · refine ⟨0, le_rfl, fun x₀ r _ ↦ ?_⟩
    have hν0 : μ.restrict (Metric.ball x₀ r ∩ Ω) = 0 := by
      rw [Measure.restrict_eq_zero]
      exact le_antisymm ((measure_mono Set.inter_subset_right).trans hμ0.le) zero_le
    simp [hν0, TauCeti.truncatedWolffPotential_zero _ hp1, ENNReal.zero_rpow_of_pos hq0]
  have hμ_ne : μ Ω ≠ 0 := hμ0
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict Ω
  have : IsFiniteMeasure μΩ := ⟨by rw [Measure.restrict_apply_univ]; exact hμΩ⟩
  have hiSup : μ Ω = ⨆ K ⊆ Ω, ⨆ (_ : IsCompact K), μ K := by
    have h := hΩm.measure_eq_iSup_isCompact μΩ
    rw [Measure.restrict_apply' hΩm, Set.inter_self] at h
    rw [h]
    refine iSup_congr fun K ↦ iSup_congr fun hKΩ ↦ iSup_congr fun _ ↦ ?_
    rw [Measure.restrict_apply' hΩm, Set.inter_eq_left.mpr hKΩ]
  have hF_ex : ∀ n : ℕ, ∃ F : Set (EuclideanSpace ℝ (Fin N)),
      F ⊆ Ω ∧ IsCompact F ∧ μ (Ω \ F) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    let ε : ℝ≥0∞ := min (μ Ω / 2) (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    have hε_pos : 0 < ε := lt_min (ENNReal.div_pos hμ_ne (by norm_num))
      (ENNReal.ofReal_pos.mpr (by positivity))
    have hlt : μ Ω - ε < ⨆ K ⊆ Ω, ⨆ (_ : IsCompact K), μ K := by
      rw [← hiSup]
      exact ENNReal.sub_lt_self hμΩ.ne hμ_ne hε_pos.ne'
    obtain ⟨F, hF_sub, hF_comp, hF_gt⟩ := by simpa only [lt_iSup_iff] using hlt
    refine ⟨F, hF_sub, hF_comp, ?_⟩
    have hsplit : μ F + μ (Ω \ F) = μ Ω := by
      rw [← measure_union (disjoint_sdiff_self_right) (hΩm.diff hF_comp.measurableSet),
        Set.union_sdiff_cancel hF_sub]
    have hsub_le : μ Ω - ε ≤ μ F := hF_gt.le
    calc μ (Ω \ F) = μ Ω - μ F := by
          rw [← hsplit, ENNReal.add_sub_cancel_left ((measure_mono hF_sub).trans_lt hμΩ).ne]
      _ ≤ ε := tsub_le_iff_tsub_le.mp hsub_le
      _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := min_le_right _ _
  choose F hF_sub hF_comp hF_diff using hF_ex
  let K : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦ ⋃ i ∈ Finset.range (n + 1), F i
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
    (Finset.range (n + 1)).isCompact_biUnion fun i _ ↦ hF_comp i
  have hK_sub : ∀ n, K n ⊆ Ω := fun n ↦
    Set.iUnion₂_subset fun i _ ↦ hF_sub i
  have hK_mono : Monotone K := fun m n hmn ↦
    Set.biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hK_null : μ (Ω \ ⋃ n, K n) = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ ?_
    have hFK : F n ⊆ K n := Set.subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hKU : K n ⊆ ⋃ m, K m := Set.subset_iUnion K n
    exact (measure_mono (Set.sdiff_subset_sdiff_right (hFK.trans hKU))).trans (hF_diff n)
  refine ⟨C₂, hC₂_nn, fun x₀ r hr ↦ ?_⟩
  let ν : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict (Metric.ball x₀ r ∩ Ω)
  let νn : ℕ → Measure (EuclideanSpace ℝ (Fin N)) :=
    fun n ↦ μ.restrict (Metric.ball x₀ r ∩ K n)
  have hνn_mono : Monotone νn := fun m n hmn ↦
    Measure.restrict_mono (Set.inter_subset_inter_right _ (hK_mono hmn)) le_rfl
  have hνn_tend : ∀ {S : Set (EuclideanSpace ℝ (Fin N))}, MeasurableSet S →
      Tendsto (fun n ↦ νn n S) atTop (𝓝 (ν S)) := by
    intro S hSm
    have hS_eq : ν S = ⨆ n, νn n S := by
      have hsub1 : (S ∩ (Metric.ball x₀ r ∩ Ω)) ⊆
          (S ∩ (Metric.ball x₀ r ∩ ⋃ n, K n)) ∪ (Ω \ ⋃ n, K n) := by
        rintro x ⟨hxS, hxb, hxΩ⟩
        by_cases hxU : x ∈ ⋃ n, K n
        · exact Or.inl ⟨hxS, hxb, hxU⟩
        · exact Or.inr ⟨hxΩ, hxU⟩
      have hsub2 : (S ∩ (Metric.ball x₀ r ∩ ⋃ n, K n)) ⊆ S ∩ (Metric.ball x₀ r ∩ Ω) :=
        Set.inter_subset_inter_right _ (Set.inter_subset_inter_right _ (Set.iUnion_subset hK_sub))
      have hU_eq : S ∩ (Metric.ball x₀ r ∩ ⋃ n, K n) = ⋃ n, (S ∩ (Metric.ball x₀ r ∩ K n)) := by
        ext x; simp
      have hmonoS : Monotone fun n ↦ S ∩ (Metric.ball x₀ r ∩ K n) := fun m n hmn ↦
        Set.inter_subset_inter_right _ (Set.inter_subset_inter_right _ (hK_mono hmn))
      have hmeas_eq : ν S = μ (S ∩ (Metric.ball x₀ r ∩ ⋃ n, K n)) := by
        rw [Measure.restrict_apply hSm]
        refine le_antisymm ?_ (measure_mono hsub2)
        calc μ (S ∩ (Metric.ball x₀ r ∩ Ω))
            ≤ μ ((S ∩ (Metric.ball x₀ r ∩ ⋃ n, K n)) ∪ (Ω \ ⋃ n, K n)) := measure_mono hsub1
          _ ≤ μ (S ∩ (Metric.ball x₀ r ∩ ⋃ n, K n)) + μ (Ω \ ⋃ n, K n) := measure_union_le _ _
          _ = μ (S ∩ (Metric.ball x₀ r ∩ ⋃ n, K n)) := by rw [hK_null, add_zero]
      rw [hmeas_eq, hU_eq, hmonoS.measure_iUnion]
      refine iSup_congr fun n ↦ ?_
      rw [Measure.restrict_apply hSm]
    rw [hS_eq]
    exact tendsto_atTop_iSup fun m n hmn ↦ hνn_mono hmn S
  have hW_mono : Monotone fun n ↦ TauCeti.truncatedWolffPotential (νn n) 1 p (N : ℝ) Rstar :=
    fun m n hmn x ↦ TauCeti.truncatedWolffPotential_mono (hνn_mono hmn) 1 hp1 (N : ℝ) Rstar x
  have hW_tend : ∀ x, Tendsto
      (fun n ↦ TauCeti.truncatedWolffPotential (νn n) 1 p (N : ℝ) Rstar x) atTop
      (𝓝 (TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) Rstar x)) := fun x ↦ by
    have hm : ∀ n, AEMeasurable (TauCeti.wolffIntegrand (νn n) 1 p (N : ℝ) x)
        (volume.restrict (Ioc 0 Rstar)) := fun n ↦ by
      refine Measurable.aemeasurable ?_
      have hball_meas : Measurable fun t : ℝ ↦ νn n (Metric.ball x t) :=
        Monotone.measurable fun t₁ t₂ ht ↦ measure_mono (Metric.ball_subset_ball ht)
      have heq : TauCeti.wolffIntegrand (νn n) 1 p (N : ℝ) x = fun t ↦
          (νn n (Metric.ball x t) * ENNReal.ofReal (t ^ (1 * p - (N : ℝ)))) ^ (1 / (p - 1)) /
            ENNReal.ofReal t := funext fun t ↦ TauCeti.wolffIntegrand_def (νn n) 1 p (N : ℝ) x t
      rw [heq]
      exact ((hball_meas.mul (ENNReal.continuous_ofReal.measurable.comp
        (measurable_id.pow_const _))).pow_const _).div
        (ENNReal.continuous_ofReal.measurable.comp measurable_id)
    have hmono : ∀ t, Monotone fun n ↦ TauCeti.wolffIntegrand (νn n) 1 p (N : ℝ) x t :=
      fun t m n hmn ↦ TauCeti.wolffIntegrand_mono (hνn_mono hmn) 1 hp1 (N : ℝ) x t
    have htend : ∀ᵐ t ∂(volume.restrict (Ioc 0 Rstar)),
        Tendsto (fun n ↦ TauCeti.wolffIntegrand (νn n) 1 p (N : ℝ) x t) atTop
          (𝓝 (TauCeti.wolffIntegrand ν 1 p (N : ℝ) x t)) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      simp_rw [TauCeti.wolffIntegrand_def]
      have hb := hνn_tend (measurableSet_ball (x := x) (ε := t))
      have hmul := ENNReal.Tendsto.mul_const hb (b := ENNReal.ofReal (t ^ (1 * p - (N : ℝ))))
        (Or.inr ENNReal.ofReal_ne_top)
      have hpow := ((ENNReal.continuous_rpow_const (y := 1 / (p - 1))).tendsto _).comp hmul
      exact ENNReal.Tendsto.div_const hpow (b := ENNReal.ofReal t)
        (Or.inr (ENNReal.ofReal_pos.mpr ht.1).ne')
    simp_rw [TauCeti.truncatedWolffPotential_def]
    exact lintegral_tendsto_of_tendsto_of_monotone hm
      (ae_of_all _ fun t _ _ hmn ↦ hmono t hmn) htend
  have hWq_lim := lintegral_tendsto_of_tendsto_of_monotone
    (μ := volume.restrict (Metric.ball x₀ r))
    (fun n ↦ ((measurable_truncatedWolffPotential hp1 (νn n)).pow_const q).aemeasurable)
    (ae_of_all _ fun x _ _ hmn ↦ ENNReal.rpow_le_rpow (hW_mono hmn x) hq0.le)
    (ae_of_all _ fun x ↦ ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp (hW_tend x))
  refine le_of_tendsto' hWq_lim fun n ↦ ?_
  calc ∫⁻ x in Metric.ball x₀ r,
          TauCeti.truncatedWolffPotential (νn n) 1 p (N : ℝ) Rstar x ^ q ∂volume
      ≤ ENNReal.ofReal C₂ * μ (Metric.ball x₀ r ∩ K n) :=
        hcompact_bound (K n) (hK_comp n) (hK_sub n) x₀ r hr
    _ ≤ ENNReal.ofReal C₂ * μ (Metric.ball x₀ r ∩ Ω) :=
        mul_le_mul_of_nonneg_left
          (measure_mono (Set.inter_subset_inter_right _ (hK_sub n))) zero_le

end CapacityToWolff

/-! ### 3. Bounded-Density Wolff Testing Criterion -/

section BoundedDensity

/-- Every upper-bounded nonnegative density `f ≤ M` on a bounded measurable set `Ω ⊆ ℝ^N`
satisfies `SatisfiesWolffTestingCond p q Ω (volume.withDensity fun x ↦ ENNReal.ofReal (f x))`
for `1 < p < N` and `q > p - 1`. -/
theorem satisfiesWolffTestingCond_withDensity_of_le {N : ℕ} [NeZero N] {p q M : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hq : p - 1 < q) (hM : 0 ≤ M)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ x ∈ Ω, f x ≤ M) :
    SatisfiesWolffTestingCond p q Ω (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hμΩ : μ Ω < ⊤ := by
    rw [withDensity_apply _ hΩm]
    calc ∫⁻ x in Ω, ENNReal.ofReal (f x) ∂volume
        ≤ ∫⁻ _x in Ω, ENNReal.ofReal M ∂volume :=
          setLIntegral_mono' hΩm fun x hx ↦ ENNReal.ofReal_le_ofReal (hf x hx)
      _ = ENNReal.ofReal M * volume Ω := setLIntegral_const Ω _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩb.measure_lt_top
  exact satisfiesWolffTestingCond_of_besselCapacityCond hp1 hpN hq hΩm hΩb hμΩ
    (satisfiesBesselCapacityCond_withDensity_of_le hp1 hq hM hf)

example :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let Ω : Set E3 := Metric.ball 0 1
    let μ : Measure E3 :=
      volume.withDensity fun x ↦ ENNReal.ofReal ((Metric.closedBall (0 : E3) (1 / 2)).indicator 1 x)
    0 < μ Ω ∧ μ Ω < ⊤ ∧
      SatisfiesBesselCapacityCond 2 4 Ω μ ∧
      SatisfiesWolffTestingCond 2 4 Ω μ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Ω : Set E3 := Metric.ball 0 1
  let K : Set E3 := Metric.closedBall 0 (1 / 2)
  let μ : Measure E3 := volume.withDensity fun x ↦ ENNReal.ofReal (K.indicator 1 x)
  have hK_sub : K ⊆ Ω := Metric.closedBall_subset_ball (by norm_num)
  have hμ_pos : 0 < μ Ω := by
    rw [withDensity_apply _ measurableSet_ball]
    have hball_pos : 0 < volume K :=
      (measure_ball_pos volume (0 : E3) (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    calc 0 < volume K := hball_pos
      _ = ∫⁻ _x in K, (1 : ℝ≥0∞) ∂volume := (setLIntegral_one K).symm
      _ = ∫⁻ x in K, ENNReal.ofReal (K.indicator 1 x) ∂volume := by
          refine setLIntegral_congr_fun measurableSet_closedBall fun x hx ↦ ?_
          simp [hx]
      _ ≤ ∫⁻ x in Ω, ENNReal.ofReal (K.indicator 1 x) ∂volume :=
          lintegral_mono_set hK_sub
  have hμ_lt : μ Ω < ⊤ := by
    rw [withDensity_apply _ measurableSet_ball]
    calc ∫⁻ x in Ω, ENNReal.ofReal (K.indicator 1 x) ∂volume
        ≤ ∫⁻ _x in Ω, (1 : ℝ≥0∞) ∂volume := by
          refine setLIntegral_mono' measurableSet_ball fun x _ ↦ ?_
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
      _ = volume Ω := setLIntegral_one Ω
      _ < ⊤ := measure_ball_lt_top
  have hcap : SatisfiesBesselCapacityCond 2 4 Ω μ :=
    satisfiesBesselCapacityCond_withDensity_of_le (M := 1) one_lt_two (by norm_num) zero_le_one
      fun x _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
  exact ⟨hμ_pos, hμ_lt, hcap, satisfiesWolffTestingCond_withDensity_of_le (N := 3)
    one_lt_two (by norm_num) (by norm_num) zero_le_one measurableSet_ball Metric.isBounded_ball
    fun x _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x⟩

end BoundedDensity

end PaperLib
