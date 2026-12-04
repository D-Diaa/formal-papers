module

public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteSimilarity.Basic
public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.MeasureTheory.Geometric.SelfSimilarCovering

import Mathlib.Topology.Baire.Lemmas

/-!
# Packing-to-Box Coincidence and Falconer's Implicit Theorem for Self-Similar Sets

This module develops two foundational dimension coincidences on $\mathbb{R}$ and complete metric
spaces:

1. **Tricot–Baire packing-to-upper-box coincidence**:
   - `Metric.upperBoxDim_le_of_packingPreMeasure_ne_top`: any subset $E$ with finite
     $s$-dimensional packing pre-measure ($P^s_0(E) < \infty$, $s \in \mathbb{R}_{\ge 0}$) has
     $\overline{\dim}_{\mathrm{B}}(E) \le s$.
   - `Metric.packingDim_eq_upperBoxDim_of_forall_isOpen_inter`: for any closed subset $E$ of a
     complete metric space satisfying $\overline{\dim}_{\mathrm{B}}(E) \le
     \overline{\dim}_{\mathrm{B}}(E \cap U)$ for every open set $U$ meeting $E$, Baire's category
     theorem yields $\dim_{\mathrm{P}}(E) = \overline{\dim}_{\mathrm{B}}(E)$.
   - `Dynamics.packingDim_infiniteAttractor_eq_upperBoxDim`: every Fernau attractor $J$ of a
     uniformly contracting countable 1D similarity IFS satisfies
     $\dim_{\mathrm{P}}(J) = \overline{\dim}_{\mathrm{B}}(J)$ without requiring any separation
     condition.

2. **Falconer's Implicit Theorem for arbitrary finite 1D self-similar attractors**:
   - `Dynamics.dimH_attractor_eq_upperBoxDim` and `Dynamics.packingDim_attractor_eq_upperBoxDim`:
     for every finite 1D contracting-similarity IFS $\{S_i\}_{i \in \iota}$ (with arbitrary
     overlaps, without requiring the Open Set Condition), its compact attractor $K$ satisfies
     $\dim_{\mathrm{H}}(K) = \dim_{\mathrm{P}}(K) = \overline{\dim}_{\mathrm{B}}(K)$.

## Main declarations

- `Metric.upperBoxDim_le_of_packingPreMeasure_ne_top`,
  `Metric.packingDim_eq_upperBoxDim_of_forall_isOpen_inter`.
- `Dynamics.packingDim_infiniteAttractor_eq_upperBoxDim`,
  `Dynamics.dimH_attractor_eq_upperBoxDim`,
  `Dynamics.packingDim_attractor_eq_upperBoxDim`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Tricot–Baire Packing-to-Upper-Box Coincidence -/

namespace Metric

section TricotBaire

private lemma separated_card_le_of_packingPreMeasureAux_lt {X : Type*} [PseudoMetricSpace X]
    {s : ℝ≥0} {δ₀ : ℝ} {E : Set X} {M₀ : ℝ≥0}
    (hM₀ : MeasureTheory.packingPreMeasureAux (s : ℝ) δ₀ E < (M₀ : ℝ≥0∞))
    {ρ : ℝ≥0} (hρ_pos : 0 < ρ) (hρ_le : (ρ : ℝ) ≤ δ₀) {F : Finset X}
    (hFE : (F : Set X) ⊆ E) (hF_sep : IsSeparated ((2 * ρ : ℝ≥0) : ℝ≥0∞) (F : Set X)) :
    (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) ≤ (M₀ : ℝ≥0∞) := by
  let e : Fin F.card ≃ F := (Finset.equivFin F).symm
  let x : Fin F.card → X := fun i ↦ (e i).1
  have hp : IsClosedBallPacking δ₀ E x (fun _ ↦ (ρ : ℝ)) := by
    refine ⟨fun i ↦ hFE (e i).2, fun _ ↦ ⟨hρ_pos, hρ_le⟩,
      fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
    rw [mem_closedBall] at hzi hzj
    have hx_ne : x i ≠ x j := (Subtype.val_injective.comp e.injective).ne hij
    have hsep_ij : ((2 * ρ : ℝ≥0) : ℝ≥0∞) < edist (x i) (x j) := hF_sep (e i).2 (e j).2 hx_ne
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat] at hsep_ij
    have h2ρ_lt : 2 * (ρ : ℝ) < dist (x i) (x j) := by
      by_contra! hle
      exact hsep_ij.not_ge (ENNReal.ofReal_le_ofReal hle)
    have htri := dist_triangle (x i) z (x j); rw [dist_comm (x i) z] at htri; linarith
  have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) =
      ∑ _ : Fin F.card, ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (hsum ▸ MeasureTheory.le_packingPreMeasureAux_of_isClosedBallPacking hp).trans hM₀.le

private lemma packingNumber_ne_top_and_card_le {X : Type*} [PseudoMetricSpace X]
    {s : ℝ≥0} {δ₀ : ℝ} {E : Set X} {M₀ : ℝ≥0}
    (hM₀ : MeasureTheory.packingPreMeasureAux (s : ℝ) δ₀ E < (M₀ : ℝ≥0∞))
    {ρ : ℝ≥0} (hρ_pos : 0 < ρ) (hρ_le : (ρ : ℝ) ≤ δ₀) :
    packingNumber (2 * ρ) E ≠ ⊤ ∧
      ((maximalSeparatedSet (2 * ρ) E).encard : ℝ≥0∞) ≤
        (M₀ : ℝ≥0∞) * ENNReal.ofReal ((2 * (ρ : ℝ))⁻¹) ^ (s : ℝ) := by
  have h2ρ_pos : 0 < 2 * (ρ : ℝ) := mul_pos zero_lt_two hρ_pos
  let B : ℕ := ⌊(M₀ : ℝ) * (2 * (ρ : ℝ)) ^ (-(s : ℝ))⌋₊
  have hcard_le : ∀ F : Finset X, (F : Set X) ⊆ E →
      IsSeparated ((2 * ρ : ℝ≥0) : ℝ≥0∞) (F : Set X) → F.card ≤ B := fun F hFE hF_sep ↦ by
    have hmul := separated_card_le_of_packingPreMeasureAux_lt hM₀ hρ_pos hρ_le hFE hF_sep
    rw [ENNReal.ofReal_rpow_of_pos h2ρ_pos, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff M₀.coe_nonneg] at hmul
    refine Nat.le_floor ?_
    rw [Real.rpow_neg h2ρ_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h2ρ_pos _)]
    exact hmul
  have hp_le : packingNumber (2 * ρ) E ≤ B := by
    refine iSup₂_le fun S hSE ↦ iSup_le fun hS_sep ↦ ?_
    by_cases hS_fin : S.Finite
    · rw [hS_fin.encard_eq_coe_toFinset_card]
      exact Nat.cast_le.mpr (hcard_le hS_fin.toFinset (by simpa) (by simpa))
    · obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hS_fin (B + 1)
      exact absurd (hFcard ▸ hcard_le F (hFS.trans hSE) (hS_sep.subset hFS)) (by omega)
  have hp_ne_top : packingNumber (2 * ρ) E ≠ ⊤ := (hp_le.trans_lt (ENat.natCast_lt_top B)).ne
  have hfin : (maximalSeparatedSet (2 * ρ) E).Finite :=
    Set.encard_ne_top_iff.mp (encard_maximalSeparatedSet hp_ne_top ▸ hp_ne_top)
  refine ⟨hp_ne_top, ?_⟩
  rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
  have hmul := separated_card_le_of_packingPreMeasureAux_lt hM₀ hρ_pos hρ_le
    (by rw [hfin.coe_toFinset]; exact maximalSeparatedSet_subset)
    (by rw [hfin.coe_toFinset]; exact isSeparated_maximalSeparatedSet)
  have hpos_pow : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_pos h2ρ_pos]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h2ρ_pos _)
  have hne_top_pow : ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) ≠ ⊤ := by
    rw [ENNReal.ofReal_rpow_of_pos h2ρ_pos]; exact ENNReal.ofReal_ne_top
  have hdiv : ((hfin.toFinset.card : ℝ≥0∞)) ≤
      (M₀ : ℝ≥0∞) / ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hpos_pow.ne') (Or.inl hne_top_pow)).mpr hmul
  rw [div_eq_mul_inv] at hdiv
  have hinv_eq : (M₀ : ℝ≥0∞) * (ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ))⁻¹ =
      (M₀ : ℝ≥0∞) * ENNReal.ofReal ((2 * (ρ : ℝ))⁻¹) ^ (s : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_pos h2ρ_pos,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos h2ρ_pos _),
      ← Real.inv_rpow h2ρ_pos.le, ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr h2ρ_pos)]
  exact hinv_eq ▸ hdiv

/-- Any subset $E \subseteq X$ of a pseudometric space with finite $s$-dimensional packing
pre-measure ($s \in \mathbb{R}_{\ge 0}$) satisfies $\overline{\dim}_{\mathrm{B}}(E) \le s$. -/
theorem upperBoxDim_le_of_packingPreMeasure_ne_top {X : Type*} [PseudoMetricSpace X]
    {s : ℝ≥0} {E : Set X} (h : MeasureTheory.packingPreMeasure (s : ℝ) E ≠ ⊤) :
    upperBoxDim E ≤ s := by
  let M₀ : ℝ≥0 := (MeasureTheory.packingPreMeasure (s : ℝ) E).toNNReal + 1
  have hM₀_lt : MeasureTheory.packingPreMeasure (s : ℝ) E < (M₀ : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal h, ENNReal.coe_lt_coe]
    exact lt_add_one _
  obtain ⟨δ₀, hδ₀, hM₀⟩ := MeasureTheory.packingPreMeasure_lt_iff.mp hM₀_lt
  let δ₀nn : ℝ≥0 := ⟨δ₀, hδ₀.le⟩
  have hδ₀nn_pos : 0 < δ₀nn := hδ₀
  let ρ₀ : ℝ≥0 := min δ₀nn 1
  have hρ₀_pos : 0 < ρ₀ := lt_min hδ₀nn_pos zero_lt_one
  have hρ₀_le : (ρ₀ : ℝ) ≤ δ₀ := min_le_left _ _
  obtain ⟨hp0_ne_top, _⟩ := packingNumber_ne_top_and_card_le hM₀ hρ₀_pos hρ₀_le
  have hcov0 := isCover_maximalSeparatedSet hp0_ne_top
  have hfin0 : (maximalSeparatedSet (2 * ρ₀) E).Finite :=
    Set.encard_ne_top_iff.mp (encard_maximalSeparatedSet hp0_ne_top ▸ hp0_ne_top)
  have hEbdd : Bornology.IsBounded E := by
    classical
    let F₀ : Finset X := hfin0.toFinset
    have hsub : E ⊆ ⋃ y ∈ F₀, closedBall y (2 * (ρ₀ : ℝ)) := by
      rw [isCover_iff_subset_iUnion_closedBall] at hcov0
      simpa [F₀, hfin0.coe_toFinset, NNReal.coe_mul] using hcov0
    have hbu : ∀ S : Finset X, Bornology.IsBounded (⋃ y ∈ S, closedBall y (2 * (ρ₀ : ℝ))) :=
      fun S ↦ S.induction_on (by simp) fun a S _ ih ↦ by
        simpa [Finset.set_biUnion_insert] using isBounded_closedBall.union ih
    exact (hbu F₀).subset hsub
  let K₀ : ℝ≥0 := max 1 ⟨(2 * δ₀)⁻¹, by positivity⟩
  let C : ℝ≥0 := M₀ * K₀ ^ (s : ℝ)
  refine upperBoxDim_le_of_hasBoxScaling (C := C) ⟨hEbdd, fun ε hε0 hε1 ↦ ?_⟩
  let ρ : ℝ≥0 := min (ε / 2) δ₀nn
  have hρ_pos : 0 < ρ := lt_min (half_pos hε0) hδ₀nn_pos
  have hρ_le : (ρ : ℝ) ≤ δ₀ := min_le_right _ _
  have h2ρ_le_ε : 2 * ρ ≤ ε := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [show (ρ : ℝ) ≤ (ε : ℝ) / 2 from min_le_left _ _]
  obtain ⟨hp_ne_top, hcard_le⟩ := packingNumber_ne_top_and_card_le hM₀ hρ_pos hρ_le
  have hcov_le_pack : (coveringNumber ε E : ℝ≥0∞) ≤
      ((maximalSeparatedSet (2 * ρ) E).encard : ℝ≥0∞) := by
    rw [encard_maximalSeparatedSet hp_ne_top]
    exact ENat.toENNReal_mono
      ((coveringNumber_anti h2ρ_le_ε).trans (coveringNumber_le_packingNumber _ _))
  have h2ρ_pos : 0 < 2 * (ρ : ℝ) := mul_pos zero_lt_two hρ_pos
  have hε_real_pos : (0 : ℝ) < ε := hε0
  have hinv_le : (2 * (ρ : ℝ))⁻¹ ≤ (K₀ : ℝ) * (ε : ℝ)⁻¹ := by
    have h1_le_inv : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := one_le_inv₀ hε_real_pos |>.mpr hε1
    have h2ρ_ge : min ((ε : ℝ) / 2) δ₀ ≤ (ρ : ℝ) := le_rfl
    have hmul_ge : min (ε : ℝ) (2 * δ₀) ≤ 2 * (ρ : ℝ) := by
      rcases le_total ((ε : ℝ) / 2) δ₀ with hle | hle
      · have hmin1 : (ρ : ℝ) = (ε : ℝ) / 2 := min_eq_left hle
        rw [hmin1]; linarith [min_le_left (ε : ℝ) (2 * δ₀)]
      · have hmin2 : (ρ : ℝ) = δ₀ := min_eq_right hle
        rw [hmin2]; linarith [min_le_right (ε : ℝ) (2 * δ₀)]
    have hpos_min : 0 < min (ε : ℝ) (2 * δ₀) := lt_min hε_real_pos (by linarith)
    refine (inv_anti₀ hpos_min hmul_ge).trans ?_
    rcases le_total (ε : ℝ) (2 * δ₀) with hle | hle
    · rw [min_eq_left hle]
      exact le_mul_of_one_le_left (inv_nonneg.mpr hε_real_pos.le)
        (by exact_mod_cast le_max_left 1 (⟨(2 * δ₀)⁻¹, by positivity⟩ : ℝ≥0))
    · rw [min_eq_right hle]
      have hK_ge : (2 * δ₀)⁻¹ ≤ (K₀ : ℝ) := by
        exact_mod_cast le_max_right 1 (⟨(2 * δ₀)⁻¹, by positivity⟩ : ℝ≥0)
      calc (2 * δ₀)⁻¹ = (2 * δ₀)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (K₀ : ℝ) * (ε : ℝ)⁻¹ := mul_le_mul hK_ge h1_le_inv zero_le_one K₀.coe_nonneg
  have hpow_le : ENNReal.ofReal ((2 * (ρ : ℝ))⁻¹) ^ (s : ℝ) ≤
      ((K₀ ^ (s : ℝ) * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr h2ρ_pos), ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrp := Real.rpow_le_rpow (inv_pos.mpr h2ρ_pos).le hinv_le s.coe_nonneg
    rw [Real.mul_rpow (K₀.coe_nonneg) (inv_nonneg.mpr hε_real_pos.le)] at hrp
    simpa [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv] using hrp
  calc (coveringNumber ε E : ℝ≥0∞)
      ≤ ((maximalSeparatedSet (2 * ρ) E).encard : ℝ≥0∞) := hcov_le_pack
    _ ≤ (M₀ : ℝ≥0∞) * ENNReal.ofReal ((2 * (ρ : ℝ))⁻¹) ^ (s : ℝ) := hcard_le
    _ ≤ (M₀ : ℝ≥0∞) * ((K₀ ^ (s : ℝ) * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) :=
        mul_right_mono hpow_le
    _ = ((C * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) := by
        simp [C, mul_assoc]

/-- **Tricot–Baire Packing-to-Box Coincidence**: if $E \subseteq X$ is a closed subset of a
complete metric space such that every nonempty open intersection $E \cap U$ has
$\overline{\dim}_{\mathrm{B}}(E) \le \overline{\dim}_{\mathrm{B}}(E \cap U)$, then
$\dim_{\mathrm{P}}(E) = \overline{\dim}_{\mathrm{B}}(E)$. -/
theorem packingDim_eq_upperBoxDim_of_forall_isOpen_inter {X : Type*} [MetricSpace X]
    [CompleteSpace X] {E : Set X} (hEc : IsClosed E)
    (hloc : ∀ U : Set X, IsOpen U → (E ∩ U).Nonempty → upperBoxDim E ≤ upperBoxDim (E ∩ U)) :
    packingDim E = upperBoxDim E := by
  refine le_antisymm (packingDim_le_upperBoxDim E) ?_
  by_contra! hlt
  obtain ⟨s, hp_lt, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨t, hEt, hsum⟩ :
      ∃ t : ℕ → Set X, E ⊆ ⋃ n, t n ∧
        (∑' n, MeasureTheory.packingPreMeasure (s : ℝ) (t n)) < 1 := by
    simpa only [MeasureTheory.packingOuterMeasure_apply, iInf_lt_iff, exists_prop] using
      (show MeasureTheory.packingOuterMeasure (s : ℝ) E < 1 by
        simp [packingOuterMeasure_of_packingDim_lt hp_lt])
  rcases eq_empty_or_nonempty E with rfl | hEne
  · simp at hs_lt
  have : Nonempty E := hEne.to_subtype
  have : CompleteSpace E := hEc.isComplete.completeSpace_coe
  let F : ℕ → Set E := fun n ↦ ((↑) : E → X) ⁻¹' closure (t n)
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦ isClosed_closure.preimage continuous_subtype_val
  have hF_univ : (⋃ n, F n) = univ := by
    ext ⟨x, hx⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases mem_iUnion.mp (hEt hx) with ⟨n, hxn⟩
    exact ⟨n, subset_closure hxn⟩
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_univ
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F n))
  have hx₀U : x₀.1 ∈ E ∩ U := ⟨x₀.2, (Set.ext_iff.mp hUeq x₀).mpr hx₀⟩
  have hsub_cl : E ∩ U ⊆ closure (t n) := fun y ⟨hyE, hyU⟩ ↦ by
    have h1 : (⟨y, hyE⟩ : E) ∈ ((↑) : E → X) ⁻¹' U := hyU
    rw [hUeq] at h1
    exact @interior_subset E _ (F n) ⟨y, hyE⟩ h1
  have hpre_ne_top : MeasureTheory.packingPreMeasure (s : ℝ) (closure (t n)) ≠ ⊤ := by
    rw [MeasureTheory.packingPreMeasure_closure]
    exact ((le_tsum (fun k ↦ MeasureTheory.packingPreMeasure (s : ℝ) (t k)) n).trans_lt
      (hsum.trans ENNReal.one_lt_top)).ne
  have hle_s : upperBoxDim E ≤ s := calc
    upperBoxDim E ≤ upperBoxDim (E ∩ U) := hloc U hUo ⟨x₀.1, hx₀U⟩
    _ ≤ upperBoxDim (closure (t n)) := upperBoxDim_mono hsub_cl
    _ ≤ s := upperBoxDim_le_of_packingPreMeasure_ne_top hpre_ne_top
  exact hs_lt.not_ge hle_s

end TricotBaire

end Metric

/-! ### Section 2: Packing Dimension of Infinite Self-Similar Fernau Attractors -/

namespace Dynamics

section InfiniteAttractorPacking

private lemma wordProd_le_pow {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) {s : ℝ}
    (hs : ∀ i, r i ≤ s) (w : Word ι) : wordProd r w ≤ s ^ w.length := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordProd_cons, List.length_cons, pow_succ']
    exact mul_le_mul (hs i) ih (wordProd_nonneg hr0 u) ((hr0 i).trans (hs i))

private lemma biLipschitzWith_wordMap {ι : Type*} {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) (w : Word ι) :
    let c : ℝ≥0 := ⟨wordProd r w, wordProd_nonneg (fun i ↦ (hsim i).pos.le) w⟩
    BiLipschitzWith c⁻¹ c (wordMap ϕ w) := by
  intro c
  have hc_ne : wordProd r w ≠ 0 := (wordProd_pos (fun i ↦ (hsim i).pos) w).ne'
  have hc_eq : (c : ℝ) = wordProd r w := rfl
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [edist_dist, edist_dist, IsContractingSimilarity.dist_wordMap hsim,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, ← ENNReal.ofReal_mul (by positivity), hc_eq,
      ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  · rw [edist_dist, edist_dist, IsContractingSimilarity.dist_wordMap hsim,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), hc_eq]

/-- Every Fernau attractor $J$ of a uniformly contracting countable 1D similarity IFS
satisfies $\dim_{\mathrm{P}}(J) = \overline{\dim}_{\mathrm{B}}(J)$ (without requiring OSC). -/
theorem packingDim_infiniteAttractor_eq_upperBoxDim {ι : Type*} [Nonempty ι] {r : ι → ℝ}
    {ϕ : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0)) :
    Metric.packingDim (infiniteAttractor ϕ) = Metric.upperBoxDim (infiniteAttractor ϕ) := by
  refine Metric.packingDim_eq_upperBoxDim_of_forall_isOpen_inter isClosed_closure
    fun U hUo ⟨x, hxJ, hxU⟩ ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
  have hJc := isCompact_infiniteAttractor hsim hs1 hs hbdd
  have hs0 : 0 ≤ s := (hsim (Classical.arbitrary ι)).pos.le.trans (hs (Classical.arbitrary ι))
  obtain ⟨y, ⟨ω, rfl⟩, hxy⟩ := Metric.mem_closure_iff.mp hxJ (ε / 2) (half_pos hε)
  let D := diam (infiniteAttractor ϕ) + 1
  have hD : 0 < D := by positivity
  have htend : Tendsto (fun n : ℕ ↦ s ^ n * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const D
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
  let w : Word ι := seqRestrict ω n
  have himg_sub : wordMap ϕ w '' infiniteLimitSet ϕ ⊆ infiniteAttractor ϕ ∩ U := by
    rintro _ ⟨z, ⟨τ, rfl⟩, rfl⟩
    refine ⟨subset_closure (mem_infiniteLimitSet_iff.mpr ⟨seqAppendWord w τ,
      simCodingMap_seqAppendWord_of_le hsim hs1 hs hbdd w τ⟩), hball ?_⟩
    rw [mem_ball]
    have hy_eq : simCodingMap ϕ ω = wordMap ϕ w (simCodingMap ϕ (seqShift^[n] ω)) := by
      conv_lhs => rw [← seqAppendWord_seqRestrict_seqShift ω n,
        simCodingMap_seqAppendWord_of_le hsim hs1 hs hbdd]
    have hdz : dist (wordMap ϕ w (simCodingMap ϕ τ)) (simCodingMap ϕ ω) < ε / 2 := by
      rw [hy_eq, IsContractingSimilarity.dist_wordMap hsim]
      have hp : wordProd r w ≤ s ^ n := by
        simpa [w] using (wordProd_le_pow (fun i ↦ (hsim i).pos.le) hs (seqRestrict ω n)).trans_eq
          (congrArg (s ^ ·) (length_seqRestrict ω n))
      have hd : dist (simCodingMap ϕ τ) (simCodingMap ϕ (seqShift^[n] ω)) ≤ D :=
        (dist_le_diam_of_mem hJc.isBounded (subset_closure ⟨τ, rfl⟩)
          (subset_closure ⟨_, rfl⟩)).trans (by linarith)
      exact (mul_le_mul hp hd dist_nonneg (pow_nonneg hs0 n)).trans_lt hn
    have htri := dist_triangle (wordMap ϕ w (simCodingMap ϕ τ)) (simCodingMap ϕ ω) x
    rw [dist_comm x (simCodingMap ϕ ω)] at hxy
    exact htri.trans_lt (by linarith)
  calc Metric.upperBoxDim (infiniteAttractor ϕ)
      = Metric.upperBoxDim (infiniteLimitSet ϕ) := Metric.upperBoxDim_closure _
    _ = Metric.upperBoxDim (wordMap ϕ w '' infiniteLimitSet ϕ) :=
        (BiLipschitzOnWith.upperBoxDim_image
          (biLipschitzWith_wordMap hsim w).biLipschitzOnWith).symm
    _ ≤ Metric.upperBoxDim (infiniteAttractor ϕ ∩ U) := Metric.upperBoxDim_mono himg_sub

end InfiniteAttractorPacking

/-! ### Section 3: Falconer's Implicit Theorem for Arbitrary Finite 1D Self-Similar Sets -/

section FalconerImplicit

private lemma exists_zoom_word_subset_closedBall {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i)) :
    let K : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)
    0 < diam K →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ K, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∃ w : Word ι,
        wordMap S w '' K ⊆ closedBall x ρ ∧
        c₀ * ρ ≤ wordProd r w ∧ wordProd r w ≤ 1 / 2 := by
  intro K hd_pos
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  let d := diam K
  let c₀ : ℝ := min (rmin / 2) (rmin / (2 * d))
  have hc₀_pos : 0 < c₀ := lt_min (half_pos hrmin0) (div_pos hrmin0 (by positivity))
  refine ⟨c₀, hc₀_pos, fun x hxK ρ hρ0 hρ1 ↦ ?_⟩
  dsimp only [K] at hxK
  rw [← range_simCodingMap_eq_attractor hsim] at hxK
  obtain ⟨ω, rfl⟩ := hxK
  let u : ℝ := min (1 / 2) (ρ / (2 * d))
  have hu_mem : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos hρ0 (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨w, ⟨hw_mem, hseq⟩, _⟩ :=
    existsUnique_stoppingWords_prefix (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
      (⟨hu_mem.1, hu_mem.2.le⟩ : u ∈ Ioc (0 : ℝ) 1) ω
  have hw_bd := wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    ⟨hu_mem.1, hu_mem.2.le⟩ hw_mem
  have hKc : IsCompact K :=
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
  refine ⟨w, ?_, ?_, hw_bd.2.trans (min_le_left _ _)⟩
  · rintro _ ⟨z, hzK, rfl⟩
    rw [mem_closedBall]
    have hω_eq : seqAppendWord w (seqShift^[w.length] ω) = ω := by
      conv_lhs => rw [← hseq]
      simpa [length_seqRestrict] using seqAppendWord_seqRestrict_seqShift ω w.length
    have hx_eq : simCodingMap S ω = wordMap S w (simCodingMap S (seqShift^[w.length] ω)) := by
      conv_lhs => rw [← hω_eq, simCodingMap_seqAppendWord hsim]
    have hyK : simCodingMap S (seqShift^[w.length] ω) ∈ K := by
      dsimp only [K]; rw [← range_simCodingMap_eq_attractor hsim]; exact ⟨_, rfl⟩
    rw [hx_eq, IsContractingSimilarity.dist_wordMap hsim]
    have hrw_le : wordProd r w ≤ ρ / (2 * d) := hw_bd.2.trans (min_le_right _ _)
    have hdist_z : dist z (simCodingMap S (seqShift^[w.length] ω)) ≤ d :=
      dist_le_diam_of_mem hKc.isBounded hzK hyK
    calc wordProd r w * dist z (simCodingMap S (seqShift^[w.length] ω))
        ≤ (ρ / (2 * d)) * d := mul_le_mul hrw_le hdist_z dist_nonneg (by positivity)
      _ = ρ / 2 := by dsimp [d]; field_simp [hd_pos.ne']
      _ ≤ ρ := by linarith
  · have hcρ_le : c₀ * ρ ≤ rmin * u := by
      rcases le_total (1 / 2 : ℝ) (ρ / (2 * d)) with hle | hle
      · dsimp [u]; rw [min_eq_left hle]
        have h1 : c₀ * ρ ≤ (rmin / 2) * 1 :=
          mul_le_mul (min_le_left _ _) hρ1 hρ0.le (half_pos hrmin0).le
        linarith
      · dsimp [u]; rw [min_eq_right hle]
        calc c₀ * ρ ≤ (rmin / (2 * d)) * ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ0.le
          _ = rmin * (ρ / (2 * d)) := by ring
    exact hcρ_le.trans hw_bd.1.le

/-- **Falconer's Implicit Theorem (Hausdorff vs Upper Box Dimension)**: for every finite 1D
contracting-similarity IFS $\{S_i\}_{i \in \iota}$ (without requiring the Open Set Condition),
its attractor $K$ satisfies $\dim_{\mathrm{H}}(K) = \overline{\dim}_{\mathrm{B}}(K)$. -/
theorem dimH_attractor_eq_upperBoxDim {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i)) :
    let K : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)
    dimH K = Metric.upperBoxDim K := by
  intro K
  refine le_antisymm (Metric.dimH_le_upperBoxDim K) ?_
  have hKc : IsCompact K :=
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
  have hKne : K.Nonempty :=
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.nonempty
  rcases eq_or_lt_of_le (diam_nonneg (s := K)) with hd0 | hd_pos
  · have hsub : K.Subsingleton := fun x hx y hy ↦
      dist_le_zero.mp ((dist_le_diam_of_mem hKc.isBounded hx hy).trans_eq hd0.symm)
    rw [hsub.finite.upperBoxDim_eq_zero]
    exact zero_le
  · obtain ⟨c₀, hc₀_pos, hzoom⟩ := exists_zoom_word_subset_closedBall hsim hd_pos
    by_contra! hlt
    obtain ⟨t, hdim_lt, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have ht_pos : 0 < (t : ℝ) :=
      NNReal.coe_pos.mpr (ENNReal.coe_lt_coe.mp (zero_le.trans_lt hdim_lt))
    let K₁ : ℝ≥0 := max 2 ⟨2 * c₀⁻¹, by positivity⟩
    let C : ℝ≥0 := max 2 (2 * K₁ ^ (t : ℝ))
    have hnot_box : ¬ Metric.HasBoxScaling C t K := fun hbox ↦
      ht_lt.not_ge (Metric.upperBoxDim_le_of_hasBoxScaling hbox)
    rw [Metric.hasBoxScaling_iff, not_and_or] at hnot_box
    rcases hnot_box with hnot_bdd | hnot_cov
    · exact absurd hKc.isBounded hnot_bdd
    push Not at hnot_cov
    obtain ⟨ε₀, hε₀_pos, hε₀_le1, hcov_gt⟩ := hnot_cov
    have hp_ne_top : Metric.packingNumber ε₀ K ≠ ⊤ := by
      obtain ⟨u, _, hu_cov⟩ := hKc.elim_nhds_subcover (fun x ↦ ball x ((ε₀ : ℝ) / 2))
        fun x _ ↦ ball_mem_nhds x (half_pos hε₀_pos)
      have hp_le : Metric.packingNumber ε₀ K ≤ u.card := by
        refine iSup₂_le fun S hSK ↦ iSup_le fun hS_sep ↦ ?_
        have hsub_cov : ∀ y ∈ S, ∃ x ∈ u, y ∈ ball x ((ε₀ : ℝ) / 2) := fun y hy ↦ by
          obtain ⟨x, hx, hxb⟩ := mem_iUnion₂.mp (hu_cov (hSK hy))
          exact ⟨x, hx, hxb⟩
        choose φ hφ_mem hφ_ball using fun y : S ↦ hsub_cov y.1 y.2
        have hφ_inj : Function.Injective (fun y : S ↦ (⟨φ y, hφ_mem y⟩ : u)) := by
          rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
          by_contra hne
          have hsep : (ε₀ : ℝ≥0∞) < edist y₁ y₂ :=
            hS_sep hy₁ hy₂ (fun h ↦ hne (Subtype.ext h))
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
          have hlt_dist := (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr
            (fun h ↦ hne (Subtype.ext h)))).mp hsep
          have hb1 := mem_ball.mp (hφ_ball ⟨y₁, hy₁⟩)
          have hb2 := mem_ball.mp (hφ_ball ⟨y₂, hy₂⟩)
          have hx_eq : φ ⟨y₁, hy₁⟩ = φ ⟨y₂, hy₂⟩ := congrArg Subtype.val heq
          dsimp only at hb1 hb2 hlt_dist
          rw [hx_eq] at hb1
          have htri := dist_triangle y₁ (φ ⟨y₂, hy₂⟩) y₂
          rw [dist_comm (φ ⟨y₂, hy₂⟩) y₂] at htri
          linarith
        simpa using ENat.card_le_card_of_injective hφ_inj
      exact (hp_le.trans_lt (ENat.natCast_lt_top u.card)).ne
    have hfin : (maximalSeparatedSet ε₀ K).Finite :=
      Set.encard_ne_top_iff.mp (encard_maximalSeparatedSet hp_ne_top ▸ hp_ne_top)
    let F : Finset ℝ := hfin.toFinset
    have hFK : (F : Set ℝ) ⊆ K := by
      simpa [F, hfin.coe_toFinset] using maximalSeparatedSet_subset (ε := ε₀) (A := K)
    have hF_sep : Metric.IsSeparated (ε₀ : ℝ≥0∞) (F : Set ℝ) := by
      simpa [F, hfin.coe_toFinset] using isSeparated_maximalSeparatedSet (ε := ε₀) (A := K)
    have hF_card_gt : ((C * ε₀⁻¹ ^ (t : ℝ) : ℝ≥0) : ℝ≥0∞) < (F.card : ℝ≥0∞) := by
      refine hcov_gt.trans_le ?_
      rw [← ENat.toENNReal_coe, ← hfin.encard_eq_coe_toFinset_card,
        encard_maximalSeparatedSet hp_ne_top]
      exact ENat.toENNReal_mono (Metric.coveringNumber_le_packingNumber ε₀ K)
    have hF_card_real : (C : ℝ) * (ε₀ : ℝ)⁻¹ ^ (t : ℝ) < (F.card : ℝ) := by
      have hcoe : (((C * ε₀⁻¹ ^ (t : ℝ) : ℝ≥0) : ℝ)) < (F.card : ℝ) := by
        exact_mod_cast hF_card_gt
      simpa [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv] using hcoe
    have hε₀_real_pos : (0 : ℝ) < ε₀ := hε₀_pos
    have h1_le_invε : (1 : ℝ) ≤ (ε₀ : ℝ)⁻¹ := one_le_inv₀ hε₀_real_pos |>.mpr hε₀_le1
    have h2_le_F : 2 ≤ F.card := by
      have hC2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_left 2 (2 * K₁ ^ (t : ℝ))
      have hpow1 : (1 : ℝ) ≤ (ε₀ : ℝ)⁻¹ ^ (t : ℝ) := Real.one_le_rpow h1_le_invε ht_pos.le
      have hgt1 : (1 : ℝ) < (F.card : ℝ) := by nlinarith
      exact_mod_cast (by linarith : (1 : ℝ) < (F.card : ℝ))
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    have : Nonempty F := ⟨⟨hF_ne.choose, hF_ne.choose_spec⟩⟩
    let ρ : ℝ := (ε₀ : ℝ) / 2
    have hρ_pos : 0 < ρ := half_pos hε₀_real_pos
    have hρ_le1 : ρ ≤ 1 := by
      have h1 : (ε₀ : ℝ) ≤ 1 := hε₀_le1
      dsimp [ρ]; linarith
    choose w hw_sub hw_lo hw_hi using fun x : F ↦ hzoom x.1 (hFK x.2) ρ hρ_pos hρ_le1
    let rT : F → ℝ := fun x ↦ wordProd r (w x)
    let T : F → ℝ → ℝ := fun x ↦ wordMap S (w x)
    have hsimT : ∀ x : F, IsContractingSimilarity (rT x) (T x) := fun x ↦
      ⟨wordProd_pos (fun i ↦ (hsim i).pos) (w x), (hw_hi x).trans_lt (by norm_num),
        fun u v ↦ IsContractingSimilarity.dist_wordMap hsim (w x) u v⟩
    have hT_maps : ∀ x : F, MapsTo (T x) K K := fun x y hy ↦ by
      dsimp only [K] at hy ⊢
      rw [← range_simCodingMap_eq_attractor hsim] at hy ⊢
      obtain ⟨τ, rfl⟩ := hy
      exact ⟨seqAppendWord (w x) τ, simCodingMap_seqAppendWord hsim (w x) τ⟩
    let KT : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity hsimT).attractor : Set ℝ)
    have hKT_sub : KT ⊆ K := by
      dsimp only [KT]
      rw [IsHyperbolicIFSWith.attractor_eq]
      exact attractor_subset_of_mapsTo (isHyperbolicIFS_of_isContractingSimilarity hsimT)
        hKc.isClosed hKne hT_maps
    have hT_disj : Pairwise fun x y : F ↦ Disjoint (T x '' K) (T y '' K) := fun x y hxy ↦ by
      refine disjoint_left.mpr fun z hzx hzy ↦ ?_
      have hzx' := mem_closedBall.mp (hw_sub x hzx)
      have hzy' := mem_closedBall.mp (hw_sub y hzy)
      dsimp [ρ] at hzx' hzy'
      have hsep : (ε₀ : ℝ≥0∞) < edist x.1 y.1 := hF_sep x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
      have hlt_d := (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr
        (fun h ↦ hxy (Subtype.ext h)))).mp hsep
      have htri := dist_triangle x.1 z y.1
      rw [dist_comm x.1 z] at htri
      linarith
    let P : Finset (F × F) := Finset.univ.filter fun p : F × F ↦ p.1 ≠ p.2
    have hP_ne : P.Nonempty := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
      exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h ↦ hab (congrArg Subtype.val h)⟩⟩
    have hη_pos_each : ∀ p ∈ P, 0 < Metric.setInfDist (T p.1 '' K) (T p.2 '' K) := by
      intro p hp
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      obtain ⟨u, hu, v, hv, heq⟩ := Metric.exists_mem_dist_eq_setInfDist
        (hKne.image (T p.1)) (hKne.image (T p.2))
        (hKc.image (hsimT p.1).continuous) (hKc.image (hsimT p.2).continuous)
      rw [← heq]
      exact dist_pos.mpr fun huv ↦ disjoint_left.mp (hT_disj hp_ne) hu (huv ▸ hv)
    let η : ℝ := P.inf' hP_ne fun p ↦ Metric.setInfDist (T p.1 '' K) (T p.2 '' K)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hP_ne).mpr hη_pos_each
    have hoscT : SatisfiesOSC T := by
      refine ⟨Metric.thickening (η / 3) KT, Metric.isOpen_thickening, ?_, ?_, ?_, ?_⟩
      · have hKTc : IsCompact KT :=
          (isHyperbolicIFSWith_of_isContractingSimilarity hsimT).attractor.isCompact
        obtain ⟨R₀, hR₀⟩ := hKTc.isBounded.subset_closedBall 0
        refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R₀ + η / 3)).subset
          fun z hz ↦ ?_
        obtain ⟨k, hkKT, hzk⟩ := Metric.mem_thickening_iff.mp hz
        rw [mem_closedBall]
        exact (dist_triangle z k 0).trans
          ((add_le_add hzk.le (mem_closedBall.mp (hR₀ hkKT))).trans_eq (add_comm _ _))
      · obtain ⟨k₀, hk₀⟩ :=
          (isHyperbolicIFSWith_of_isContractingSimilarity hsimT).attractor.nonempty
        exact ⟨k₀, Metric.mem_thickening_iff.mpr ⟨k₀, hk₀, by rw [dist_self]; positivity⟩⟩
      · rintro x _ ⟨z, hz, rfl⟩
        obtain ⟨k, hkKT, hzk⟩ := Metric.mem_thickening_iff.mp hz
        have hTxk : T x k ∈ KT := by
          dsimp only [KT]
          rw [IsHyperbolicIFSWith.attractor_eq]
          exact image_attractor_subset (isHyperbolicIFS_of_isContractingSimilarity hsimT) x
            (mem_image_of_mem (T x) (by rw [← IsHyperbolicIFSWith.attractor_eq]; exact hkKT))
        refine Metric.mem_thickening_iff.mpr ⟨T x k, hTxk, ?_⟩
        rw [(hsimT x).dist_eq]
        have hr1 : rT x < 1 := (hsimT x).lt_one
        nlinarith [dist_nonneg (x := z) (y := k)]
      · intro x y hxy
        rw [disjoint_left]
        rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hw2⟩
        obtain ⟨k₁, hk₁, hzk₁⟩ := Metric.mem_thickening_iff.mp hz₁
        obtain ⟨k₂, hk₂, hzk₂⟩ := Metric.mem_thickening_iff.mp hz₂
        have hd1 : dist (T x z₁) (T x k₁) < η / 3 := by
          rw [(hsimT x).dist_eq]
          have hr1 : rT x < 1 := (hsimT x).lt_one
          nlinarith [dist_nonneg (x := z₁) (y := k₁)]
        have hd2 : dist (T x z₁) (T y k₂) < η / 3 := by
          rw [← hw2, (hsimT y).dist_eq]
          have hr1 : rT y < 1 := (hsimT y).lt_one
          nlinarith [dist_nonneg (x := z₂) (y := k₂)]
        have htri := dist_triangle (T x k₁) (T x z₁) (T y k₂)
        rw [dist_comm (T x k₁) (T x z₁)] at htri
        have hinf : η ≤ dist (T x k₁) (T y k₂) :=
          (Finset.inf'_le (fun p : F × F ↦ Metric.setInfDist (T p.1 '' K) (T p.2 '' K))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩)).trans
            (Metric.setInfDist_le_dist (mem_image_of_mem _ (hKT_sub hk₁))
              (mem_image_of_mem _ (hKT_sub hk₂)))
        linarith
    have hdim_inf := dimH_infiniteLimitSet_eq_sInf hsimT (by norm_num : (1 / 2 : ℝ) < 1)
      hw_hi (Set.finite_range _).isBounded hoscT
    have hinf_sub_KT : infiniteLimitSet T ⊆ KT := by
      rintro _ ⟨τ, rfl⟩
      dsimp only [KT]
      rw [← range_simCodingMap_eq_attractor hsimT]
      exact ⟨τ, rfl⟩
    have hsum_t_gt : 1 < ∑ x : F, rT x ^ (t : ℝ) := by
      have hK1_ge : 2 * c₀⁻¹ ≤ (K₁ : ℝ) := by
        exact_mod_cast le_max_right 2 (⟨2 * c₀⁻¹, by positivity⟩ : ℝ≥0)
      have hinv_cρ : (c₀ * ρ)⁻¹ ≤ (K₁ : ℝ) * (ε₀ : ℝ)⁻¹ := by
        rw [show (c₀ * ρ)⁻¹ = (2 * c₀⁻¹) * (ε₀ : ℝ)⁻¹ by dsimp [ρ]; field_simp]
        exact mul_le_mul_of_nonneg_right hK1_ge (inv_nonneg.mpr hε₀_real_pos.le)
      have hcρ_pos : 0 < c₀ * ρ := mul_pos hc₀_pos hρ_pos
      have hpow_ge : ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ)) ≤ (c₀ * ρ) ^ (t : ℝ) := by
        have hrew : ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ)) =
            (((K₁ : ℝ) * (ε₀ : ℝ)⁻¹)⁻¹) ^ (t : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
        rw [hrew]
        exact Real.rpow_le_rpow (by positivity) (inv_le_of_inv_le₀ hcρ_pos hinv_cρ) ht_pos.le
      have hterm_ge : ∀ x : F, ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ)) ≤ rT x ^ (t : ℝ) := fun x ↦
        hpow_ge.trans (Real.rpow_le_rpow hcρ_pos.le (hw_lo x) ht_pos.le)
      have hsum_ge : (F.card : ℝ) * ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ)) ≤
          ∑ x : F, rT x ^ (t : ℝ) := by
        calc (F.card : ℝ) * ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ))
            = ∑ _ : F, ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ)) := by
                simp [nsmul_eq_mul]
          _ ≤ ∑ x : F, rT x ^ (t : ℝ) := Finset.sum_le_sum fun x _ ↦ hterm_ge x
      have hC_ge : 2 * (K₁ : ℝ) ^ (t : ℝ) ≤ (C : ℝ) := by
        exact_mod_cast le_max_right 2 (2 * K₁ ^ (t : ℝ))
      have hprod_gt : 1 < (F.card : ℝ) * ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ)) := by
        have hpos_rhs : 0 < ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ)) := by positivity
        have h1 : 2 ≤ (C : ℝ) * (ε₀ : ℝ)⁻¹ ^ (t : ℝ) * ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ)) := by
          rw [Real.mul_rpow K₁.coe_nonneg (inv_nonneg.mpr hε₀_real_pos.le)]
          have hK_cancel : (K₁ : ℝ) ^ (t : ℝ) * (K₁ : ℝ) ^ (-(t : ℝ)) = 1 := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < K₁), add_neg_cancel, Real.rpow_zero]
          have hε_cancel : (ε₀ : ℝ)⁻¹ ^ (t : ℝ) * (ε₀ : ℝ)⁻¹ ^ (-(t : ℝ)) = 1 := by
            rw [← Real.rpow_add (inv_pos.mpr hε₀_real_pos), add_neg_cancel, Real.rpow_zero]
          calc (2 : ℝ) ≤ (2 * (K₁ : ℝ) ^ (t : ℝ)) * (K₁ : ℝ) ^ (-(t : ℝ)) * 1 := by
                rw [mul_assoc 2, hK_cancel, mul_one, mul_one]
            _ ≤ (C : ℝ) * (K₁ : ℝ) ^ (-(t : ℝ)) *
                  ((ε₀ : ℝ)⁻¹ ^ (t : ℝ) * (ε₀ : ℝ)⁻¹ ^ (-(t : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hC_ge (by positivity))
                  hε_cancel.ge zero_le_one (by positivity)
            _ = (C : ℝ) * (ε₀ : ℝ)⁻¹ ^ (t : ℝ) *
                  ((K₁ : ℝ) ^ (-(t : ℝ)) * (ε₀ : ℝ)⁻¹ ^ (-(t : ℝ))) := by ring
        have h2 : (C : ℝ) * (ε₀ : ℝ)⁻¹ ^ (t : ℝ) * ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ)) <
            (F.card : ℝ) * ((K₁ : ℝ) * (ε₀ : ℝ)⁻¹) ^ (-(t : ℝ)) :=
          mul_lt_mul_of_pos_right hF_card_real hpos_rhs
        linarith
      exact hprod_gt.trans_le hsum_ge
    have ht_le_dim : (t : ℝ≥0∞) ≤ dimH (infiniteLimitSet T) := by
      rw [hdim_inf]
      refine le_iInf₂ fun u hu ↦ ENNReal.coe_le_coe.mpr (le_of_not_gt fun hut ↦ ?_)
      have hle_sum : ∑ x : F, rT x ^ (t : ℝ) ≤ ∑ x : F, rT x ^ (u : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow_of_exponent_ge (hsimT x).pos
          (hsimT x).lt_one.le (by exact_mod_cast hut.le)
      have hu_real : ∑ x : F, rT x ^ (u : ℝ) ≤ 1 := by
        rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
          Real.rpow_nonneg (hsimT x).pos.le _)] at hu
        exact ENNReal.ofReal_le_one.mp hu
      linarith
    exact hdim_lt.not_ge (ht_le_dim.trans ((dimH_mono hinf_sub_KT).trans (dimH_mono hKT_sub)))

/-- For every finite 1D contracting-similarity IFS $\{S_i\}_{i \in \iota}$ (without requiring the
Open Set Condition), its attractor $K$ satisfies
$\dim_{\mathrm{P}}(K) = \overline{\dim}_{\mathrm{B}}(K)$. -/
theorem packingDim_attractor_eq_upperBoxDim {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i)) :
    let K : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)
    Metric.packingDim K = Metric.upperBoxDim K := by
  intro K
  exact le_antisymm (Metric.packingDim_le_upperBoxDim K)
    ((dimH_attractor_eq_upperBoxDim hsim).symm.trans_le (Metric.dimH_le_packingDim K))

end FalconerImplicit

end Dynamics

end
