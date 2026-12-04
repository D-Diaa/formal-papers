/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Quantization.Defs
public import PaperLib.Geometry.Riemannian.Quantization.Hexagonal

import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure

/-!
# Quantization Energy Positivity, Base Case, and Clustered Sharpness

This module establishes foundational properties of geometric power-`r` quantization energy on
Riemannian manifolds under standard Lean axioms: infinitude of positive-dimensional nonempty
boundaryless manifolds (`PaperLib.Manifold.infinite_of_pos_finrank_boundaryless`), strict
positivity of `PaperLib.Metric.quantizationEnergy (TauCeti.riemannianVolume I M)` for nonempty
finite configurations on compact `C¹` Riemannian manifolds
(`PaperLib.Manifold.quantizationEnergy_pos_of_infinite`,
`PaperLib.Manifold.quantizationEnergy_pos`), the unconditional `n = 1` base case for `1`-point
quantization minimizers (`PaperLib.Manifold.isQuantizationMinimizer_one_delone_and_energy_pos`), and
a sharpness counterexample showing that the `n`-point clustered sequence
`PaperLib.Manifold.clusteredHexagonalSeq` on `UnitAddTorus.HexagonalTorus` fails
`PaperLib.Manifold.IsAsympRegularHexagonal`
(`PaperLib.Manifold.not_isAsympRegularHexagonal_clusteredHexagonalSeq`) when asymptotic
quantization-energy optimality is dropped.

## Main results

* `PaperLib.Manifold.infinite_of_pos_finrank_boundaryless`: every nonempty boundaryless
  topological manifold modeled on a positive-dimensional real normed space is infinite.
* `PaperLib.Manifold.quantizationEnergy_pos_of_infinite`,
  `PaperLib.Manifold.quantizationEnergy_pos`: strict positivity of
  `PaperLib.Metric.quantizationEnergy (TauCeti.riemannianVolume I M)` for nonempty finite
  configurations on compact `C¹` Riemannian manifolds.
* `PaperLib.Manifold.isQuantizationMinimizer_one_delone_and_energy_pos`: unconditional `n = 1` base
  case for `1`-point quantization minimizers.
* `PaperLib.Manifold.not_isAsympRegularHexagonal_clusteredHexagonalSeq`: sharpness counterexample
  refuting `PaperLib.Manifold.IsAsympRegularHexagonal` for `O(n⁻²)` clustered configurations when
  asymptotic energy optimality is dropped.

## References

* S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*, Lecture
  Notes in Mathematics 1730, Springer, 2000, DOI `10.1007/bfb0103945`.
* P. M. Gruber, *Optimal configurations of finite sets in Riemannian 2-manifolds*, Geometriae
  Dedicata **84** (2001), no. 1–3, 271–320.
* P. M. Gruber, *Optimum quantization and its applications*, Advances in Mathematics **186** (2004),
  no. 2, 456–497, DOI `10.1016/j.aim.2003.07.017`.
-/

public section

noncomputable section

open Bundle Function MeasureTheory Set Manifold
open scoped ContDiff Manifold PiLp Topology

universe u

namespace PaperLib

namespace Manifold

/-! ### Positivity of Quantization Energy, Base Case `n = 1`, and Clustered Sharpness -/

section UnconditionalFoundations

/-- Every nonempty boundaryless manifold modeled on a positive-dimensional real normed space is
infinite. -/
theorem infinite_of_pos_finrank_boundaryless
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [Nonempty M] :
    Infinite M := by
  obtain ⟨p⟩ := ‹Nonempty M›
  have hnt : Nontrivial E := Module.finrank_pos_iff.mp hdim
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e := extChartAt I p
  have hopen : IsOpen e.target := isOpen_extChartAt_target p
  have hp_mem : e p ∈ e.target := mem_extChartAt_target p
  obtain ⟨δ, hδ, hball⟩ := _root_.Metric.isOpen_iff.mp hopen (e p) hp_mem
  let γ (k : ℕ) : E := e p + (δ / (2 * ((k : ℝ) + 1) * ‖v‖)) • v
  have hγ_mem : ∀ k : ℕ, γ k ∈ e.target := fun k ↦ by
    apply hball
    rw [_root_.Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (by positivity)]
    have hsimp : δ / (2 * ((k : ℝ) + 1) * ‖v‖) * ‖v‖ = δ / (2 * ((k : ℝ) + 1)) := by
      field_simp [hnorm.ne']
    rw [hsimp]
    have hden : (2 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc δ / (2 * ((k : ℝ) + 1)) ≤ δ / 2 :=
          div_le_div_of_nonneg_left hδ.le (by positivity) hden
      _ < δ := half_lt_self hδ
  refine Infinite.of_injective (fun k : ℕ ↦ e.symm (γ k)) fun j k hjk ↦ ?_
  have hγ_eq : γ j = γ k := e.symm.injOn (hγ_mem j) (hγ_mem k) hjk
  have hsmul : (δ / (2 * ((j : ℝ) + 1) * ‖v‖)) • v = (δ / (2 * ((k : ℝ) + 1) * ‖v‖)) • v :=
    add_left_cancel hγ_eq
  have hscal : δ / (2 * ((j : ℝ) + 1) * ‖v‖) = δ / (2 * ((k : ℝ) + 1) * ‖v‖) :=
    smul_left_injective ℝ hv hsmul
  have hj_pos : (0 : ℝ) < 2 * ((j : ℝ) + 1) * ‖v‖ := by positivity
  have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) * ‖v‖ := by positivity
  have hden_eq : 2 * ((j : ℝ) + 1) * ‖v‖ = 2 * ((k : ℝ) + 1) * ‖v‖ := by
    have h1 := (div_eq_div_iff hj_pos.ne' hk_pos.ne').mp hscal
    nlinarith [hδ]
  have hjk_real : (j : ℝ) = (k : ℝ) := by
    have h2 : 2 * ((j : ℝ) + 1) = 2 * ((k : ℝ) + 1) := mul_right_cancel₀ hnorm.ne' hden_eq
    linarith
  exact_mod_cast hjk_real

private lemma isOpenPosMeasure_riemannianVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type u} [TopologicalSpace M] [LindelofSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    (TauCeti.riemannianVolume I M).IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨α, hα⟩ := hne
  let V : Set M := U ∩ (chartAt H α).source
  have hV_open : IsOpen V := hU.inter (chartAt H α).open_source
  have hV_sub : V ⊆ (chartAt H α).source := Set.inter_subset_right
  have hV_ne : V.Nonempty := ⟨α, hα, mem_chart_source H α⟩
  have hpos : 0 < TauCeti.riemannianVolume I M V := by
    rw [TauCeti.riemannianVolume_apply_of_subset (I := I) hV_sub]
    exact TauCeti.chartRiemannianVolume_pos_of_isOpen_subset_source (I := I) α hV_open hV_sub hV_ne
  exact ne_of_gt (hpos.trans_le (measure_mono Set.inter_subset_left))

/-- On any compact infinite `C¹` Riemannian manifold, every nonempty finite configuration `Y` has
strictly positive quantization energy for every exponent `r ≥ 0`. -/
theorem quantizationEnergy_pos_of_infinite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type u} [MetricSpace M] [CompactSpace M] [Infinite M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {r : ℝ} (hr : 0 ≤ r) {Y : Finset M} (hY : Y.Nonempty) :
    0 < PaperLib.Metric.quantizationEnergy (TauCeti.riemannianVolume I M) r Y := by
  have _ : (TauCeti.riemannianVolume I M).IsOpenPosMeasure :=
    isOpenPosMeasure_riemannianVolume (M := M) I
  exact PaperLib.Metric.quantizationEnergy_pos_of_infinite (TauCeti.riemannianVolume I M) hr hY

/-- On any compact nonempty boundaryless `C¹` Riemannian manifold of positive dimension, every
nonempty finite configuration `Y` has strictly positive quantization energy for `r ≥ 0`. -/
theorem quantizationEnergy_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [MetricSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {r : ℝ} (hr : 0 ≤ r) {Y : Finset M} (hY : Y.Nonempty) :
    0 < PaperLib.Metric.quantizationEnergy (TauCeti.riemannianVolume I M) r Y := by
  have _ : Infinite M := infinite_of_pos_finrank_boundaryless hdim I
  exact quantizationEnergy_pos_of_infinite I hr hY

/-- **Base case `n = 1` under standard Lean axioms.** On a compact nonempty boundaryless `C¹`
Riemannian manifold of dimension at least `1`, the ambient diameter is strictly positive and every
`1`-point quantization minimizer `Y` (`r ≥ 0`) has strictly positive quantization energy and
satisfies the `n = 1` Delone separation and diameter-covering bounds. -/
theorem isQuantizationMinimizer_one_delone_and_energy_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [MetricSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {r : ℝ} (hr : 0 ≤ r) {Y : Finset M}
    (hmin : PaperLib.Metric.IsQuantizationMinimizer (TauCeti.riemannianVolume I M) r 1 Y) :
    0 < _root_.Metric.diam (Set.univ : Set M) ∧
      0 < PaperLib.Metric.quantizationEnergy (TauCeti.riemannianVolume I M) r Y ∧
      (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → _root_.Metric.diam (Set.univ : Set M) ≤ dist y y') ∧
      (∀ x : M, ∃ y ∈ Y, dist y x ≤ _root_.Metric.diam (Set.univ : Set M)) := by
  have _ : Infinite M := infinite_of_pos_finrank_boundaryless hdim I
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne M
  have hdiam : 0 < _root_.Metric.diam (Set.univ : Set M) :=
    (dist_pos.mpr hne).trans_le
      (_root_.Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₁) (mem_univ x₂))
  have hcard : Y.card = 1 := ((PaperLib.Metric.isQuantizationMinimizer_iff).mp hmin).left
  obtain ⟨y₀, rfl⟩ := Finset.card_eq_one.mp hcard
  have hpos : 0 < PaperLib.Metric.quantizationEnergy (TauCeti.riemannianVolume I M) r {y₀} :=
    quantizationEnergy_pos hdim I hr (Finset.singleton_nonempty y₀)
  obtain ⟨hsep, hcov⟩ := PaperLib.Metric.singleton_separation_and_covering_le_diam y₀
    (_root_.Metric.diam (Set.univ : Set M))
  exact ⟨hdiam, hpos, hsep, hcov⟩

/-- **Sharpness of asymptotic optimality in Gruber's hexagonal crystallization theorem.** Although
`(clusteredHexagonalSeq n).card = n` for every `n : ℕ` on `UnitAddTorus.HexagonalTorus`, dropping
asymptotic quantization-energy optimality allows `O(n⁻²)` clustering that refutes
`PaperLib.Manifold.IsAsympRegularHexagonal` (proved under standard Lean axioms). -/
theorem not_isAsympRegularHexagonal_clusteredHexagonalSeq :
    ¬ IsAsympRegularHexagonal (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        clusteredHexagonalSeq := by
  classical
  let I₀ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  rw [isAsympRegularHexagonal_iff]
  rintro ⟨ε, -, -, ho⟩
  have hbound := ho.bound (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨N₀, hN₀⟩ := hbound
  let n : ℕ := max 8 N₀
  have hn8 : 8 ≤ n := le_max_left 8 N₀
  have hnN : N₀ ≤ n := le_max_right 8 N₀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdist_lt : ∀ y ∈ clusteredHexagonalSeq n, ∀ w ∈ clusteredHexagonalSeq n,
      dist y w < (11 / 10 : ℝ) * hexagonalSpacing I₀ UnitAddTorus.HexagonalTorus n := by
    intro y hy w hw
    rw [clusteredHexagonalSeq_def] at hy hw
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [clusteredHexagonalPoint_def, clusteredHexagonalPoint_def, hexagonalSpacing_hexagonalTorus]
    have hle := UnitAddTorus.dist_mkLatticeTorus_le UnitAddTorus.hexBasisCLE
      !₂[(j : ℝ) / (4 * (n : ℝ) ^ 2), 0] !₂[(k : ℝ) / (4 * (n : ℝ) ^ 2), 0] 0
    have hzero :
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun i : Fin 2 ↦ (((0 : Fin 2 → ℤ) i : ℤ) : ℝ)) =
          0 := by
      ext i; simp
    rw [hzero, map_zero, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hle
    have h0 : (!₂[(j : ℝ) / (4 * (n : ℝ) ^ 2), 0] -
        !₂[(k : ℝ) / (4 * (n : ℝ) ^ 2), 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 =
        ((j : ℝ) - (k : ℝ)) / (4 * (n : ℝ) ^ 2) := by
      simp [sub_div]
    have h1 : (!₂[(j : ℝ) / (4 * (n : ℝ) ^ 2), 0] -
        !₂[(k : ℝ) / (4 * (n : ℝ) ^ 2), 0] : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := by
      simp
    rw [h0, h1] at hle
    simp only [Real.norm_eq_abs, abs_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (abs_nonneg _)] at hle
    have hjk_le : |(j : ℝ) - (k : ℝ)| ≤ (n : ℝ) := by
      have hjr : (j : ℝ) < n := by exact_mod_cast hj_lt
      have hkr : (k : ℝ) < n := by exact_mod_cast hk_lt
      exact abs_sub_le_iff.mpr
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
    have hstep1 : |((j : ℝ) - (k : ℝ)) / (4 * (n : ℝ) ^ 2)| ≤ 1 / (4 * (n : ℝ)) := by
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 4 * (n : ℝ) ^ 2)]
      calc |(j : ℝ) - (k : ℝ)| / (4 * (n : ℝ) ^ 2)
          ≤ (n : ℝ) / (4 * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hjk_le (by positivity)
        _ = 1 / (4 * (n : ℝ)) := by field_simp [hn_pos.ne']
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
    have hstep2 : 1 / (4 * (n : ℝ)) < (11 / 10 : ℝ) * (1 / Real.sqrt n) := by
      have hinv : 1 / (n : ℝ) ≤ 1 / Real.sqrt n :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsqrt_le
      calc 1 / (4 * (n : ℝ)) = (1 / 4 : ℝ) * (1 / (n : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * (1 / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ < (11 / 10 : ℝ) * (1 / Real.sqrt n) :=
          mul_lt_mul_of_pos_right (by norm_num) (one_div_pos.mpr (Real.sqrt_pos.mpr hn_pos))
    exact hle.trans_lt (hstep1.trans_lt hstep2)
  have hno_nice : ∀ y ∈ clusteredHexagonalSeq n,
      ¬ IsNiceHexagonalPoint I₀ (ε n) n (clusteredHexagonalSeq n) y := by
    intro y hy hnice
    rw [isNiceHexagonalPoint_iff] at hnice
    rcases hnice with ⟨-, z, -, -, hball, -⟩
    have hsub : clusteredHexagonalSeq n ⊆ insert y (Finset.univ.image z) := by
      intro w hw
      have hw_inter : w ∈ _root_.Metric.ball y ((11 / 10 : ℝ) *
          hexagonalSpacing I₀ UnitAddTorus.HexagonalTorus n) ∩
          (clusteredHexagonalSeq n : Set UnitAddTorus.HexagonalTorus) :=
        ⟨_root_.Metric.mem_ball'.mpr (hdist_lt y hy w hw), hw⟩
      rw [hball] at hw_inter
      rcases hw_inter with rfl | ⟨j, rfl⟩
      · exact Finset.mem_insert_self w _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem z (Finset.mem_univ j))
    have hcard_le : (clusteredHexagonalSeq n).card ≤ 7 := by
      calc (clusteredHexagonalSeq n).card
          ≤ (insert y (Finset.univ.image z)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.image z).card + 1 := Finset.card_insert_le y _
        _ ≤ (Finset.univ : Finset (Fin 6)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = 7 := by simp
    rw [card_clusteredHexagonalSeq] at hcard_le
    omega
  have hfilter_eq :
      @Finset.filter UnitAddTorus.HexagonalTorus
        (fun y ↦ ¬ IsNiceHexagonalPoint I₀ (ε n) n (clusteredHexagonalSeq n) y)
        (Classical.decPred _) (clusteredHexagonalSeq n) = clusteredHexagonalSeq n :=
    @Finset.filter_true_of_mem _ _ (Classical.decPred _) _ hno_nice
  have hn_bound := hN₀ n hnN
  rw [hfilter_eq, card_clusteredHexagonalSeq, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn_bound
  linarith

end UnconditionalFoundations

end Manifold

end PaperLib
