/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.RankOneAutomorphism
public import PaperLib.Dynamics.KoopmanOperator.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Rank-One Autocorrelation, Koopman Level Indicators, and $L^2$ Density

Base autocorrelation bounds and zero-wraparound exact counts for rank-one cutting-and-stacking
towers, together with the unitary `Lp ℂ 2 halfLineVolume` Koopman operator
`RankOne.Tower.koopman`, level and base indicator vectors (`RankOne.Tower.indicatorLevel`,
`RankOne.Tower.indicatorBase`), their forward/backward shift laws, base decomposition along
`subOffsets`, inner-product autocorrelation representation, and `L²`-density of the span of
tower level indicators. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `RankOne.Tower.koopman`: unitary `Lp ℂ 2 halfLineVolume` Koopman equivalence induced by
  `T.aut hInf`.
- `RankOne.Tower.indicatorLevel`: normalized `L²(halfLineVolume)` indicator of stage-`j` level
  `l < T.height j`.
- `RankOne.Tower.indicatorBase`: normalized `L²(halfLineVolume)` indicator of the stage-`j` base
  `T.base j`.

## Main results

- `RankOne.Tower.halfLineVolume_iterate_level_inter_towerSet_eq_zero`: zero-wraparound vanishing
  for `T.height m ≤ T.spacers m i`.
- `RankOne.Tower.autocorr_base_eq_of_height_le_spacers`: exact zero-wraparound base
  autocorrelation formula.
- `RankOne.Tower.autocorr_base_ge`: unconditional lower bound on base autocorrelations.
- `RankOne.Tower.inner_indicatorLevel`, `RankOne.Tower.inner_indicatorLevel_same`,
  `RankOne.Tower.norm_indicatorLevel_sq`, `RankOne.Tower.norm_indicatorLevel`,
  `RankOne.Tower.norm_indicatorBase_sq`: orthogonality and `L²` norm identities for level and base
  indicators.
- `RankOne.Tower.koopman_symm_iterate_indicatorLevel`,
  `RankOne.Tower.koopman_iterate_indicatorLevel`: forward and backward Koopman shift laws on level
  indicators.
- `RankOne.Tower.indicatorBase_eq_sum_subOffsets`,
  `RankOne.Tower.indicatorBase_eq_sum_koopman_subOffsets`,
  `RankOne.Tower.inner_indicatorBase_koopman_symm_iterate`: base decomposition along `subOffsets`
  and inner-product representation of base autocorrelations.
- `RankOne.Tower.topologicalClosure_iSup_span_indicatorLevel_eq_top`: `L²` density of the closed
  linear span of all tower level indicators.

## References

- Jon Aaronson, *An Introduction to Infinite Ergodic Theory*, Mathematical Surveys and
  Monographs, vol. 50, American Mathematical Society, Providence, RI, 1997,
  `doi:10.1090/surv/050`.
- Sébastien Ferenczi, *Systems of finite rank*, Colloq. Math. **73** (1997), no. 1, 35–65,
  `doi:10.4064/cm-73-1-35-65`.
- Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics, vol. 79,
  Springer, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.

## Tags

rank-one transformation, cutting-and-stacking, autocorrelation, Koopman operator, ergodic theory
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology symmDiff

namespace RankOne

private lemma ae_eq_inter_left {μ : Measure ℝ} {A B C : Set ℝ} (h : B =ᵐ[μ] C) :
    (A ∩ B : Set ℝ) =ᵐ[μ] (A ∩ C : Set ℝ) := by
  filter_upwards [h] with x hx
  exact and_congr_right fun _ ↦ hx

private lemma halfLineVolume_le_volume (s : Set ℝ) : halfLineVolume s ≤ volume s := by
  rw [halfLineVolume_def]
  exact Measure.restrict_le_self _

private lemma halfLineVolume_Ico_ne_top (a b : ℝ) : halfLineVolume (Set.Ico a b) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (halfLineVolume_le_volume _)

private lemma ae_eq_inter_Ici_halfLineVolume {s : Set ℝ} (hs : MeasurableSet s) :
    (s : Set ℝ) =ᵐ[halfLineVolume] (s ∩ Set.Ici (0 : ℝ) : Set ℝ) := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [halfLineVolume_def, Measure.restrict_apply (hs.diff (hs.inter measurableSet_Ici))]
    have hemp : (s \ (s ∩ Set.Ici (0 : ℝ))) ∩ Set.Ici 0 = ∅ := by ext x; simp
    rw [hemp, measure_empty]
  · rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]

namespace Tower

/-! ### 1. Zero-Wraparound Autocorrelation Formula and Unconditional Lower Bound -/

/-- Zero-wraparound property: when `∀ m i, T.height m ≤ T.spacers m i`, pushing a stage-`m` level
`l < T.height m` forward by `k < T.height m` steps with `T.height m ≤ l + k` lands inside
stage-`m` spacers, hence disjoint from `T.towerSet m` up to a null set. -/
theorem halfLineVolume_iterate_level_inter_towerSet_eq_zero (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (hSp : ∀ m i, T.height m ≤ T.spacers m i)
    {m l k : ℕ} (hl : l < T.height m) (hk : k < T.height m) (hlk : T.height m ≤ l + k) :
    halfLineVolume (((T.aut hInf)^[k]) '' T.level m l ∩ T.towerSet m) = 0 := by
  rw [T.level_split hl, Set.image_iUnion, Set.iUnion_inter]
  refine measure_iUnion_null fun p ↦ ?_
  set u := l + k - T.height m
  have hu : u < T.spacers m p := lt_of_lt_of_le (by omega : u < T.height m) (hSp m p)
  have hl' : T.colOffset m p + l + k = T.colOffset m p + T.height m + u := by omega
  have hlt : T.colOffset m p + l + k < T.height (m + 1) := by
    rw [hl']
    exact lt_of_lt_of_le (by rw [T.colOffset_succ_of_lt p.isLt]; exact Nat.add_lt_add_left hu _)
      (T.colOffset_succ_le_height p.isLt)
  rw [Set.inter_comm,
    measure_congr (ae_eq_inter_left (A := T.towerSet m) (T.aut_iterate_level_ae hInf hlt)), hl']
  have hemp : T.towerSet m ∩ T.level (m + 1) (T.colOffset m p + T.height m + u) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hx₁, hx₂⟩ ↦ by
      have hxlt := ((T.mem_towerSet_iff m _).mp hx₁).2
      linarith [(T.spacer_level_subset_Ico p.isLt hu hx₂).1]
  rw [hemp, measure_empty]

private lemma halfLineVolume_base_inter_iterate_eq_sum (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) {J j k : ℕ} (hJj : J ≤ j) :
    halfLineVolume (T.base J ∩ ((T.aut hInf)^[k]) '' T.base J) =
      ∑ q ∈ T.subOffsets J (j + 1) ×ˢ T.subOffsets J (j + 1),
        halfLineVolume (T.level (j + 1) q.2 ∩ ((T.aut hInf)^[k]) '' T.level (j + 1) q.1) := by
  have hS_sub : ∀ a ∈ T.subOffsets J (j + 1), a < T.height (j + 1) := fun a ha ↦
    T.mem_subOffsets_lt_height ha (Nat.le_succ_of_le hJj)
  have hset : T.base J ∩ ((T.aut hInf)^[k]) '' T.base J =
      ⋃ a ∈ T.subOffsets J (j + 1), ⋃ b ∈ T.subOffsets J (j + 1),
        (T.level (j + 1) b ∩ ((T.aut hInf)^[k]) '' T.level (j + 1) a) := by
    conv_lhs => rw [T.base_eq_biUnion_subOffsets (Nat.le_succ_of_le hJj), Set.image_iUnion₂]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨⟨b, hb, hxb⟩, ⟨a, ha, hxa⟩⟩ ↦ ⟨a, ha, b, hb, hxb, hxa⟩,
      fun ⟨a, ha, b, hb, hxb, hxa⟩ ↦ ⟨⟨b, hb, hxb⟩, ⟨a, ha, hxa⟩⟩⟩
  have hmeas_img : ∀ a, MeasurableSet (((T.aut hInf)^[k]) '' T.level (j + 1) a) := fun a ↦ by
    rw [T.aut_iterate_image_eq_preimage hInf k]
    exact ((T.aut hInf).symm.measurable.iterate k) (T.measurableSet_level (j + 1) a)
  have hdis_a : (T.subOffsets J (j + 1) : Set ℕ).PairwiseDisjoint fun a ↦
      ⋃ b ∈ T.subOffsets J (j + 1),
        (T.level (j + 1) b ∩ ((T.aut hInf)^[k]) '' T.level (j + 1) a) := fun a₁ ha₁ a₂ ha₂ hne ↦
    Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ by
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image, exists_prop] at hy₁ hy₂
      rcases hy₁ with ⟨_, _, _, x₁, hx₁, rfl⟩
      rcases hy₂ with ⟨_, _, _, x₂, hx₂, heq⟩
      exact Set.disjoint_left.mp (T.disjoint_level (hS_sub a₁ ha₁) (hS_sub a₂ ha₂) hne)
        hx₁ ((((T.aut hInf).injective.iterate k) heq.symm) ▸ hx₂)
  rw [hset, Finset.sum_product, measure_biUnion_finset hdis_a fun a _ ↦
    MeasurableSet.biUnion (T.subOffsets J (j + 1)).countable_toSet fun b _ ↦
      (T.measurableSet_level (j + 1) b).inter (hmeas_img a)]
  refine Finset.sum_congr rfl fun a _ ↦ measure_biUnion_finset (fun b₁ hb₁ b₂ hb₂ hne ↦
    (T.disjoint_level (hS_sub b₁ hb₁) (hS_sub b₂ hb₂) hne).mono
      Set.inter_subset_left Set.inter_subset_left) fun b _ ↦
        (T.measurableSet_level (j + 1) b).inter (hmeas_img a)

private lemma width_succ_div_width (T : Tower) {J j : ℕ} (hJj : J ≤ j) :
    T.width (j + 1) / T.width J = (((T.subOffsets J j).card * T.cuts j : ℕ) : ℝ)⁻¹ := by
  have hprod : ((T.subOffsets J j).card * T.cuts j) * T.cutProd J = T.cutProd (j + 1) := by
    rw [cutProd_succ, ← T.card_subOffsets_mul_cutProd hJj]; ring
  have hJ0 : (T.cutProd J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (T.cutProd_pos J).ne'
  have hc0 : (((T.subOffsets J j).card * T.cuts j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.mul_pos (T.card_subOffsets_pos J j) (by have := T.two_le_cuts j; omega)).ne'
  rw [width_def, width_def, ← hprod, Nat.cast_mul]
  field_simp [hJ0, hc0]

/-- Exact zero-wraparound base autocorrelation formula: when `∀ m i, T.height m ≤ T.spacers m i`,
for `J ≤ j` and `k < T.height (j + 1)`, the normalized autocorrelation of `T.base J` at lag `k`
equals the exact fraction of matching subcopy-and-subcolumn pairs. -/
theorem autocorr_base_eq_of_height_le_spacers (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (hSp : ∀ m i, T.height m ≤ T.spacers m i)
    {J j k : ℕ} (hJj : J ≤ j) (hk : k < T.height (j + 1)) :
    (halfLineVolume (T.base J ∩ ((T.aut hInf)^[k]) '' T.base J)).toReal / T.width J =
      ((((T.subOffsets J j ×ˢ T.subOffsets J j) ×ˢ
          (Finset.range (T.cuts j) ×ˢ Finset.range (T.cuts j))).filter
          (fun p ↦ p.1.1 + T.colOffset j p.2.1 + k = p.1.2 + T.colOffset j p.2.2)).card : ℝ) /
        ((T.subOffsets J j).card * T.cuts j : ℝ) := by
  classical
  -- Step 1: Evaluate each stage-`(j + 1)` level overlap using the zero-wraparound vanishing lemma.
  have hS_sub : ∀ a ∈ T.subOffsets J (j + 1), a < T.height (j + 1) := fun a ha ↦
    T.mem_subOffsets_lt_height ha (Nat.le_succ_of_le hJj)
  have hterm : ∀ q ∈ T.subOffsets J (j + 1) ×ˢ T.subOffsets J (j + 1),
      halfLineVolume (T.level (j + 1) q.2 ∩ ((T.aut hInf)^[k]) '' T.level (j + 1) q.1) =
        if q.1 + k = q.2 then ENNReal.ofReal (T.width (j + 1)) else 0 := fun ⟨a, b⟩ hq ↦ by
    rcases Finset.mem_product.mp hq with ⟨ha, hb⟩
    have ha_lt := hS_sub a ha
    have hb_lt := hS_sub b hb
    by_cases hak : a + k < T.height (j + 1)
    · rw [measure_congr (ae_eq_inter_left (A := T.level (j + 1) b)
        (T.aut_iterate_level_ae hInf hak))]
      split_ifs with heq
      · rw [heq, Set.inter_self, T.halfLineVolume_level hb_lt]
      · rw [(T.disjoint_level hb_lt hak (Ne.symm heq)).inter_eq, measure_empty]
    · simp only [show a + k ≠ b by omega, ↓reduceIte]
      have hsub : T.level (j + 1) b ∩ ((T.aut hInf)^[k]) '' T.level (j + 1) a ⊆
          ((T.aut hInf)^[k]) '' T.level (j + 1) a ∩ T.towerSet (j + 1) := fun _ hx ↦
        ⟨hx.2, T.level_subset_towerSet hb_lt hx.1⟩
      exact measure_mono_null hsub
        (T.halfLineVolume_iterate_level_inter_towerSet_eq_zero hInf hSp ha_lt hk (not_lt.mp hak))
  -- Step 2: Sum over `subOffsets J (j + 1)` and reindex via `subOffsets J j` and `cuts j`.
  have hvol : halfLineVolume (T.base J ∩ ((T.aut hInf)^[k]) '' T.base J) =
      ((((T.subOffsets J (j + 1) ×ˢ T.subOffsets J (j + 1)).filter
        (fun q ↦ q.1 + k = q.2)).card : ℕ) : ℝ≥0∞) * ENNReal.ofReal (T.width (j + 1)) := by
    rw [T.halfLineVolume_base_inter_iterate_eq_sum hInf hJj, Finset.sum_congr rfl hterm,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hcard_eq :
      ((T.subOffsets J (j + 1) ×ˢ T.subOffsets J (j + 1)).filter (fun q ↦ q.1 + k = q.2)).card =
        (((T.subOffsets J j ×ˢ T.subOffsets J j) ×ˢ
          (Finset.range (T.cuts j) ×ˢ Finset.range (T.cuts j))).filter
          (fun p ↦ p.1.1 + T.colOffset j p.2.1 + k = p.1.2 + T.colOffset j p.2.2)).card := by
    symm
    refine Finset.card_bij
      (fun p _ ↦ (p.1.1 + T.colOffset j p.2.1, p.1.2 + T.colOffset j p.2.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨(T.mem_subOffsets_succ_iff hJj).mpr ⟨p.1.1, hp.1.1.1, p.2.1, hp.1.2.1, rfl⟩,
        (T.mem_subOffsets_succ_iff hJj).mpr ⟨p.1.2, hp.1.1.2, p.2.2, hp.1.2.2, rfl⟩⟩, hp.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      have h1 := T.subOffsets_add_colOffset_inj hJj hp₁.1.1.1 hp₂.1.1.1 hp₁.1.2.1 hp₂.1.2.1
        (Prod.mk.inj heq).1
      have h2 := T.subOffsets_add_colOffset_inj hJj hp₁.1.1.2 hp₂.1.1.2 hp₁.1.2.2 hp₂.1.2.2
        (Prod.mk.inj heq).2
      ext <;> first | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      rcases (T.mem_subOffsets_succ_iff hJj).mp hq.1.1 with ⟨a₁, ha₁, i₁, hi₁, h1⟩
      rcases (T.mem_subOffsets_succ_iff hJj).mp hq.1.2 with ⟨a₂, ha₂, i₂, hi₂, h2⟩
      exact ⟨((a₁, a₂), (i₁, i₂)), by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨ha₁, ha₂⟩, ⟨hi₁, hi₂⟩⟩, by rw [h1, h2]; exact hq.2⟩, Prod.ext h1 h2⟩
  -- Step 3: Normalize by `T.width J` using `width_succ_div_width`.
  rw [hvol, hcard_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (T.width_pos (j + 1)).le, mul_div_assoc, T.width_succ_div_width hJj,
    Nat.cast_mul, div_eq_mul_inv]

/-- Unconditional lower bound on base autocorrelations valid for any rank-one tower `T` without
extra spacer-height assumptions. -/
theorem autocorr_base_ge (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {J j k : ℕ} (hJj : J ≤ j) :
    ((((Finset.range (T.cuts j) ×ˢ Finset.range (T.cuts j)).filter
        (fun p ↦ p.1 < p.2 ∧ T.colOffset j p.2 - T.colOffset j p.1 = k)).card : ℝ) /
        (T.cuts j : ℝ)) ≤
      (halfLineVolume (T.base J ∩ ((T.aut hInf)^[k]) '' T.base J)).toReal / T.width J := by
  classical
  -- Step 1: Inject matching column pairs `(i₁, i₂)` across all subcopies `a ∈ T.subOffsets J j`.
  let F := (Finset.range (T.cuts j) ×ˢ Finset.range (T.cuts j)).filter
    (fun p ↦ p.1 < p.2 ∧ T.colOffset j p.2 - T.colOffset j p.1 = k)
  let φ : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun x ↦ (x.1 + T.colOffset j x.2.1, x.1 + T.colOffset j x.2.2)
  have hφ_mem : ∀ x ∈ T.subOffsets J j ×ˢ F,
      φ x ∈ T.subOffsets J (j + 1) ×ˢ T.subOffsets J (j + 1) := fun x hx ↦ by
    simp only [Finset.mem_product, F, Finset.mem_filter, Finset.mem_range] at hx
    exact Finset.mem_product.mpr
      ⟨(T.mem_subOffsets_succ_iff hJj).mpr ⟨x.1, hx.1, x.2.1, hx.2.1.1, rfl⟩,
       (T.mem_subOffsets_succ_iff hJj).mpr ⟨x.1, hx.1, x.2.2, hx.2.1.2, rfl⟩⟩
  have hφ_inj : ∀ x₁ ∈ T.subOffsets J j ×ˢ F, ∀ x₂ ∈ T.subOffsets J j ×ˢ F,
      φ x₁ = φ x₂ → x₁ = x₂ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    simp only [Finset.mem_product, F, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have h1 :=
      T.subOffsets_add_colOffset_inj hJj hx₁.1 hx₂.1 hx₁.2.1.1 hx₂.2.1.1 (Prod.mk.inj heq).1
    have h2 :=
      T.subOffsets_add_colOffset_inj hJj hx₁.1 hx₂.1 hx₁.2.1.2 hx₂.2.1.2 (Prod.mk.inj heq).2
    exact Prod.ext h1.1 (Prod.ext h1.2 h2.2)
  -- Step 2: Lower-bound the overlap measure by the injected matching summands and normalize.
  have hle_enn :
      (((T.subOffsets J j).card * F.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal (T.width (j + 1)) ≤
        halfLineVolume (T.base J ∩ ((T.aut hInf)^[k]) '' T.base J) := by
    rw [T.halfLineVolume_base_inter_iterate_eq_sum hInf hJj, ← Finset.card_product,
      ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans_le <| by
      rw [← Finset.sum_image hφ_inj]
      exact Finset.sum_le_sum_of_subset fun _ hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
        exact hφ_mem x hx
    have hmem := hφ_mem x hx
    simp only [Finset.mem_product, F, Finset.mem_filter, Finset.mem_range] at hx
    have hlt2 : (φ x).2 < T.height (j + 1) :=
      T.mem_subOffsets_lt_height (Finset.mem_product.mp hmem).2 (Nat.le_succ_of_le hJj)
    have hoff_lt := T.strictMono_colOffset j hx.2.2.1
    have hadd : (φ x).1 + k = (φ x).2 := by dsimp [φ]; omega
    rw [measure_congr (ae_eq_inter_left (A := T.level (j + 1) (φ x).2)
      (T.aut_iterate_level_ae hInf (j := j + 1) (l := (φ x).1) (k := k) (by omega))),
      hadd, Set.inter_self, T.halfLineVolume_level hlt2]
  have hle_real := ENNReal.toReal_mono
    (ne_top_of_le_ne_top (by rw [T.halfLineVolume_base J]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_left)) hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (T.width_pos (j + 1)).le] at hle_real
  have hcard_pos : ((T.subOffsets J j).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (T.card_subOffsets_pos J j).ne'
  have hcuts_pos : (T.cuts j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := T.two_le_cuts j; omega)
  refine le_trans ?_ (div_le_div_of_nonneg_right hle_real (T.width_pos J).le)
  rw [mul_div_assoc, T.width_succ_div_width hJj, Nat.cast_mul, Nat.cast_mul]
  field_simp [hcard_pos, hcuts_pos]
  rfl

/-! ### 2. Unitary $L^2$ Koopman Operator and Level Indicators -/

/-- Unitary `L²(halfLineVolume)` Koopman equivalence induced by `T.aut hInf`. -/
noncomputable def koopman (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    Lp ℂ 2 halfLineVolume ≃ₗᵢ[ℂ] Lp ℂ 2 halfLineVolume :=
  koopmanL2Equiv (T.measurePreserving_aut hInf) (T.measurePreserving_aut_symm hInf)
    (EventuallyEq.of_eq (funext (T.aut hInf).apply_symm_apply))

/-- Definitional unfolding of `RankOne.Tower.koopman`. -/
lemma koopman_def (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    T.koopman hInf = koopmanL2Equiv (T.measurePreserving_aut hInf)
      (T.measurePreserving_aut_symm hInf)
      (EventuallyEq.of_eq (funext (T.aut hInf).apply_symm_apply)) := by rfl

/-- Evaluation of `T.koopman hInf` on `φ : Lp ℂ 2 halfLineVolume`. -/
@[simp] lemma koopman_apply (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    (φ : Lp ℂ 2 halfLineVolume) :
    T.koopman hInf φ =
      Lp.compMeasurePreserving (T.aut hInf) (T.measurePreserving_aut hInf) φ := by
  rw [koopman_def, koopmanL2Equiv_apply]

/-- Evaluation of the inverse `(T.koopman hInf).symm` on `φ : Lp ℂ 2 halfLineVolume`. -/
@[simp] lemma koopman_symm_apply (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    (φ : Lp ℂ 2 halfLineVolume) :
    (T.koopman hInf).symm φ =
      Lp.compMeasurePreserving (T.aut hInf).symm (T.measurePreserving_aut_symm hInf) φ := by
  rw [koopman_def, koopmanL2Equiv_symm_apply]

private lemma halfLineVolume_level_ne_top (T : Tower) (j l : ℕ) :
    halfLineVolume (T.level j l) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [T.volume_level]; exact ENNReal.ofReal_ne_top)
    (halfLineVolume_le_volume _)

/-- Normalized `L²(halfLineVolume)` indicator function of stage-`j` level `l < T.height j`. -/
noncomputable def indicatorLevel (T : Tower) (j l : ℕ) (hl : l < T.height j) :
    Lp ℂ 2 halfLineVolume :=
  indicatorConstLp 2 (T.measurableSet_level j l)
    (by rw [T.halfLineVolume_level hl]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

/-- Definitional unfolding of `RankOne.Tower.indicatorLevel`. -/
lemma indicatorLevel_def (T : Tower) (j l : ℕ) (hl : l < T.height j) :
    T.indicatorLevel j l hl =
      indicatorConstLp 2 (T.measurableSet_level j l)
        (by rw [T.halfLineVolume_level hl]; exact ENNReal.ofReal_ne_top) (1 : ℂ) := by rfl

/-- Almost-everywhere evaluation of `T.indicatorLevel j l hl`. -/
theorem coeFn_indicatorLevel (T : Tower) (j l : ℕ) (hl : l < T.height j) :
    ⇑(T.indicatorLevel j l hl) =ᵐ[halfLineVolume] (T.level j l).indicator fun _ ↦ (1 : ℂ) :=
  indicatorConstLp_coeFn

/-- Inner product of two level indicators in `Lp ℂ 2 halfLineVolume`. -/
theorem inner_indicatorLevel (T : Tower) {j₁ l₁ j₂ l₂ : ℕ}
    (h₁ : l₁ < T.height j₁) (h₂ : l₂ < T.height j₂) :
    ⟪T.indicatorLevel j₁ l₁ h₁, T.indicatorLevel j₂ l₂ h₂⟫_ℂ =
      ((halfLineVolume (T.level j₁ l₁ ∩ T.level j₂ l₂)).toReal : ℂ) := by
  rw [indicatorLevel_def, indicatorLevel_def,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one (hs := T.measurableSet_level j₁ l₁)
      (ht := T.measurableSet_level j₂ l₂)
      (hμs := by rw [T.halfLineVolume_level h₁]; exact ENNReal.ofReal_ne_top)
      (hμt := by rw [T.halfLineVolume_level h₂]; exact ENNReal.ofReal_ne_top)]
  simp [Measure.real]

/-- Same-stage level indicators are orthogonal (`⟪1_{j, l₁}, 1_{j, l₂}⟫ = δ_{l₁, l₂} w_j`). -/
theorem inner_indicatorLevel_same (T : Tower) {j l₁ l₂ : ℕ}
    (h₁ : l₁ < T.height j) (h₂ : l₂ < T.height j) :
    ⟪T.indicatorLevel j l₁ h₁, T.indicatorLevel j l₂ h₂⟫_ℂ =
      if l₁ = l₂ then (T.width j : ℂ) else 0 := by
  rw [T.inner_indicatorLevel h₁ h₂]
  split_ifs with heq
  · subst heq
    rw [Set.inter_self, T.halfLineVolume_level h₁, ENNReal.toReal_ofReal (T.width_pos j).le]
  · rw [(T.disjoint_level h₁ h₂ heq).inter_eq, measure_empty, ENNReal.toReal_zero,
      Complex.ofReal_zero]

/-- Squared `L²` norm of `T.indicatorLevel j l hl` equals `T.width j`. -/
theorem norm_indicatorLevel_sq (T : Tower) {j l : ℕ} (hl : l < T.height j) :
    ‖T.indicatorLevel j l hl‖ ^ 2 = T.width j := by
  have hre : RCLike.re ⟪T.indicatorLevel j l hl, T.indicatorLevel j l hl⟫_ℂ = T.width j := by
    rw [T.inner_indicatorLevel_same hl hl]
    simp only [↓reduceIte, RCLike.re_to_complex, Complex.ofReal_re]
  simpa [norm_sq_eq_re_inner (𝕜 := ℂ)] using hre

/-- `L²` norm of `T.indicatorLevel j l hl` equals `Real.sqrt (T.width j)`. -/
theorem norm_indicatorLevel (T : Tower) {j l : ℕ} (hl : l < T.height j) :
    ‖T.indicatorLevel j l hl‖ = Real.sqrt (T.width j) := by
  rw [← T.norm_indicatorLevel_sq hl, Real.sqrt_sq (norm_nonneg _)]

/-- Indicator of the stage-`j` base `T.base j` in `Lp ℂ 2 halfLineVolume`. -/
noncomputable def indicatorBase (T : Tower) (j : ℕ) : Lp ℂ 2 halfLineVolume :=
  T.indicatorLevel j 0 (T.height_pos j)

/-- Definitional unfolding of `RankOne.Tower.indicatorBase`. -/
lemma indicatorBase_def (T : Tower) (j : ℕ) :
    T.indicatorBase j = T.indicatorLevel j 0 (T.height_pos j) := by rfl

/-- Stage-`j` level `0` indicator coincides with the `indicatorConstLp` of `T.base j`. -/
lemma indicatorLevel_zero (T : Tower) (j : ℕ) :
    T.indicatorLevel j 0 (T.height_pos j) =
      indicatorConstLp 2 (T.measurableSet_base j)
        (by rw [T.halfLineVolume_base j]; exact ENNReal.ofReal_ne_top) (1 : ℂ) := by
  rw [indicatorLevel_def, indicatorConstLp_inj _ _ _ _ one_ne_zero, T.base_def]

/-- Expression of `T.indicatorBase j` as `indicatorConstLp` on `T.base j`. -/
lemma indicatorBase_eq_indicatorConstLp (T : Tower) (j : ℕ) :
    T.indicatorBase j =
      indicatorConstLp 2 (T.measurableSet_base j)
        (by rw [T.halfLineVolume_base j]; exact ENNReal.ofReal_ne_top) (1 : ℂ) :=
  T.indicatorLevel_zero j

/-- Squared `L²` norm of `T.indicatorBase j` equals `T.width j`. -/
theorem norm_indicatorBase_sq (T : Tower) (j : ℕ) : ‖T.indicatorBase j‖ ^ 2 = T.width j := by
  rw [indicatorBase_def, T.norm_indicatorLevel_sq (T.height_pos j)]

private lemma koopman_symm_iterate_indicatorConstLp (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (k : ℕ) {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : halfLineVolume s ≠ ∞) :
    ((T.koopman hInf).symm^[k]) (indicatorConstLp 2 hs hμs (1 : ℂ)) =
      indicatorConstLp 2 (((T.aut hInf).symm.measurable.iterate k) hs)
        (by
          rwa [((T.measurePreserving_aut_symm hInf).iterate k).measure_preimage
            hs.nullMeasurableSet]) (1 : ℂ) := by
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, koopman_symm_apply,
      Lp.indicatorConstLp_compMeasurePreserving, indicatorConstLp_inj _ _ _ _ one_ne_zero]
    exact EventuallyEqSet.of_eq (by rw [Function.iterate_succ, Set.preimage_comp])

/-- Backward Koopman shifts `(T.koopman hInf).symm^[k]` advance level indicators upward by `k`
levels while remaining inside stage `j`. -/
theorem koopman_symm_iterate_indicatorLevel (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) {j l k : ℕ} (hl : l < T.height j)
    (hlk : l + k < T.height j) :
    ((T.koopman hInf).symm^[k]) (T.indicatorLevel j l hl) = T.indicatorLevel j (l + k) hlk := by
  rw [indicatorLevel_def, T.koopman_symm_iterate_indicatorConstLp hInf k, indicatorLevel_def,
    indicatorConstLp_inj _ _ _ _ one_ne_zero, ← T.aut_iterate_image_eq_preimage hInf k]
  exact T.aut_iterate_level_ae hInf hlk

/-- Forward Koopman iterates `(T.koopman hInf)^[k]` pull stage-`j` level `l + k` back to level
`l`. -/
theorem koopman_iterate_indicatorLevel (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) {j l k : ℕ} (hl : l < T.height j)
    (hlk : l + k < T.height j) :
    ((T.koopman hInf)^[k]) (T.indicatorLevel j (l + k) hlk) = T.indicatorLevel j l hl := by
  rw [← T.koopman_symm_iterate_indicatorLevel hInf hl hlk]
  exact Function.RightInverse.iterate (T.koopman hInf).apply_symm_apply k _

private lemma halfLineVolume_biUnion_level_ne_top (T : Tower) (j : ℕ) (S : Finset ℕ) :
    halfLineVolume (⋃ l ∈ S, T.level j l) ≠ ∞ := by
  have hfin : ∀ l ∈ S, halfLineVolume (T.level j l) < ∞ := fun l _ ↦
    (T.halfLineVolume_level_ne_top j l).lt_top
  exact ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr hfin).ne (measure_biUnion_finset_le S _)

private lemma indicatorConstLp_biUnion_level_eq_sum (T : Tower) (j : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (T.height j)) :
    indicatorConstLp 2
        (MeasurableSet.biUnion S.countable_toSet fun l _ ↦ T.measurableSet_level j l)
        (T.halfLineVolume_biUnion_level_ne_top j S) (1 : ℂ) =
      ∑ l ∈ S.attach, T.indicatorLevel j l.1 (Finset.mem_range.mp (hS l.2)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.attach_empty, Finset.sum_empty]
    trans indicatorConstLp 2 MeasurableSet.empty (by simp : halfLineVolume ∅ ≠ ∞) (1 : ℂ)
    · rw [indicatorConstLp_inj _ _ _ _ one_ne_zero]; simp
    · exact indicatorConstLp_empty
  | insert a S ha ih =>
    have ha_lt : a < T.height j := Finset.mem_range.mp (hS (Finset.mem_insert_self a S))
    have hS' : S ⊆ Finset.range (T.height j) := hS.trans' (Finset.subset_insert a S)
    have hdis : Disjoint (T.level j a) (⋃ l ∈ S, T.level j l) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        T.disjoint_level ha_lt (Finset.mem_range.mp (hS' hb)) (fun heq ↦ ha (heq ▸ hb))
    have hm1 := T.measurableSet_level j a
    have hm2 := MeasurableSet.biUnion S.countable_toSet fun l _ ↦ T.measurableSet_level j l
    have hμ1 : halfLineVolume (T.level j a) ≠ ∞ := T.halfLineVolume_level_ne_top j a
    have hμ2 := T.halfLineVolume_biUnion_level_ne_top j S
    have hsum_eq :
        indicatorConstLp 2
            (MeasurableSet.biUnion (insert a S).countable_toSet
              fun l _ ↦ T.measurableSet_level j l)
            (T.halfLineVolume_biUnion_level_ne_top j (insert a S)) (1 : ℂ) =
          indicatorConstLp 2 (hm1.union hm2)
            (measure_union_lt_top hμ1.lt_top hμ2.lt_top).ne (1 : ℂ) := by
      rw [indicatorConstLp_inj _ _ _ _ one_ne_zero]; simp
    rw [hsum_eq, indicatorConstLp_disjoint_union hm1 hm2 hμ1 hμ2 hdis (1 : ℂ), ih hS']
    have hinj : ∀ x ∈ S.attach, ∀ y ∈ S.attach,
        (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : {l // l ∈ insert a S}) =
          ⟨y.1, Finset.mem_insert_of_mem y.2⟩ → x = y := fun _ _ _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
    rw [Finset.attach_insert, Finset.sum_insert (by
      simp only [Finset.mem_image]
      rintro ⟨x, _, h⟩
      exact ha (Subtype.mk.inj h ▸ x.2)), Finset.sum_image hinj]
    simp only [indicatorLevel_def]

/-- Base indicator decomposition: for `J ≤ j`, `T.indicatorBase J` equals the finite sum of the
stage-`j` level indicators indexed by `T.subOffsets J j`. -/
theorem indicatorBase_eq_sum_subOffsets (T : Tower) {J j : ℕ} (hJj : J ≤ j) :
    T.indicatorBase J =
      ∑ a ∈ (T.subOffsets J j).attach,
        T.indicatorLevel j a.1 (T.mem_subOffsets_lt_height a.2 hJj) := by
  have hsub : T.subOffsets J j ⊆ Finset.range (T.height j) := fun a ha ↦
    Finset.mem_range.mpr (T.mem_subOffsets_lt_height ha hJj)
  rw [← T.indicatorConstLp_biUnion_level_eq_sum j (T.subOffsets J j) hsub,
    T.indicatorBase_eq_indicatorConstLp, indicatorConstLp_inj _ _ _ _ one_ne_zero]
  exact EventuallyEqSet.of_eq (by ext x; simp [T.base_eq_biUnion_subOffsets hJj])

/-- Base indicator decomposition as a sum of Koopman iterates of `T.indicatorBase j`. -/
theorem indicatorBase_eq_sum_koopman_subOffsets (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) {J j : ℕ} (hJj : J ≤ j) :
    T.indicatorBase J =
      ∑ a ∈ T.subOffsets J j, ((T.koopman hInf).symm^[a]) (T.indicatorBase j) := by
  rw [T.indicatorBase_eq_sum_subOffsets hJj]
  symm
  rw [← Finset.sum_attach (T.subOffsets J j)
    (fun a ↦ ((T.koopman hInf).symm^[a]) (T.indicatorBase j))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hlt := T.mem_subOffsets_lt_height a.2 hJj
  simpa [indicatorBase_def, Nat.zero_add] using
    T.koopman_symm_iterate_indicatorLevel hInf (j := j) (l := 0) (k := a.1)
      (T.height_pos j) (by simpa using hlt)

/-- Inner product representation of base autocorrelations in `Lp ℂ 2 halfLineVolume`. -/
theorem inner_indicatorBase_koopman_symm_iterate (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (J k : ℕ) :
    ⟪T.indicatorBase J, ((T.koopman hInf).symm^[k]) (T.indicatorBase J)⟫_ℂ =
      ((halfLineVolume (T.base J ∩ ((T.aut hInf)^[k]) '' T.base J)).toReal : ℂ) := by
  have hμb : halfLineVolume (T.base J) ≠ ∞ := by
    rw [T.halfLineVolume_base J]; exact ENNReal.ofReal_ne_top
  have hμbk : halfLineVolume (((T.aut hInf).symm^[k]) ⁻¹' T.base J) ≠ ∞ := by
    rwa [((T.measurePreserving_aut_symm hInf).iterate k).measure_preimage
      (T.measurableSet_base J).nullMeasurableSet]
  rw [T.indicatorBase_eq_indicatorConstLp,
    T.koopman_symm_iterate_indicatorConstLp hInf k,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one (hs := T.measurableSet_base J)
      (ht := ((T.aut hInf).symm.measurable.iterate k) (T.measurableSet_base J))
      (hμs := hμb) (hμt := hμbk),
    ← T.aut_iterate_image_eq_preimage hInf k]
  simp [Measure.real]

/-! ### 3. $L^2$ Density of Tower Level Indicators -/

private noncomputable abbrev levelSpan (T : Tower) : Submodule ℂ (Lp ℂ 2 halfLineVolume) :=
  ⨆ j : ℕ, Submodule.span ℂ
    {v : Lp ℂ 2 halfLineVolume |
      ∃ (l : ℕ) (hl : l < T.height j), v = T.indicatorLevel j l hl}

private lemma mem_level_iff (T : Tower) (j l : ℕ) (x : ℝ) :
    x ∈ T.level j l ↔ T.levelLeft j l ≤ x ∧ x < T.levelLeft j l + T.width j := by
  rw [T.level_def, Set.mem_Ico]

private lemma halfLineVolume_towerSet_ne_top (T : Tower) (m : ℕ) :
    halfLineVolume (T.towerSet m) ≠ ∞ := by
  rw [T.towerSet_def]
  exact halfLineVolume_Ico_ne_top 0 _

private lemma indicatorConstLp_mem_of_monotone_iUnion {S : Submodule ℂ (Lp ℂ 2 halfLineVolume)}
    (hS : IsClosed (S : Set (Lp ℂ 2 halfLineVolume))) {U : Set ℝ} (hUm : MeasurableSet U)
    (hUμ : halfLineVolume U ≠ ∞) {g : ℕ → Set ℝ} (hg_mono : Monotone g)
    (hg_sub : ∀ n, g n ⊆ U) (hgm : ∀ n, MeasurableSet (g n))
    (hgμ : ∀ n, halfLineVolume (g n) ≠ ∞) (hcover : U ⊆ ⋃ n, g n)
    (hg_mem : ∀ n, indicatorConstLp 2 (hgm n) (hgμ n) (1 : ℂ) ∈ S) :
    indicatorConstLp 2 hUm hUμ (1 : ℂ) ∈ S := by
  have hinter_empty : (⋂ n : ℕ, U \ g n) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false,
      not_forall, not_and, not_not]
    by_cases hx : x ∈ U
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcover hx)
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  have htend : Tendsto (fun n ↦ halfLineVolume (g n ∆ U)) atTop (𝓝 0) := by
    have hconv : (fun n ↦ halfLineVolume (g n ∆ U)) = fun n ↦ halfLineVolume (U \ g n) :=
      funext fun n ↦ by rw [symmDiff_of_le (hg_sub n)]
    rw [hconv]
    have ht := tendsto_measure_iInter_atTop (μ := halfLineVolume) (s := fun n ↦ U \ g n)
      (fun n ↦ (hUm.diff (hgm n)).nullMeasurableSet)
      (fun _ _ hle ↦ Set.sdiff_subset_sdiff_right (hg_mono hle))
      ⟨0, ne_top_of_le_ne_top hUμ (measure_mono Set.sdiff_subset)⟩
    simpa [Function.comp_def, hinter_empty] using ht
  exact hS.mem_of_tendsto
    (tendsto_indicatorConstLp_set (E := ℂ) (p := 2) (hs := hUm) (hμs := hUμ) (c := (1 : ℂ))
      (ht := hgm) (hμt := hgμ) (by simp) htend)
    (Eventually.of_forall hg_mem)

private lemma indicatorConstLp_Ico_mem_closure_span (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) {a b : ℝ} (ha : 0 ≤ a) :
    indicatorConstLp 2 measurableSet_Ico (halfLineVolume_Ico_ne_top a b) (1 : ℂ) ∈
      (T.levelSpan).topologicalClosure := by
  classical
  set S := (T.levelSpan).topologicalClosure
  -- Step 1: Approximate `[a, b)` from inside by unions `U j` of stage-`j` levels.
  let I : ℕ → Finset ℕ := fun j ↦
    (Finset.range (T.height j)).filter fun l ↦ T.level j l ⊆ Set.Ico a b
  let U : ℕ → Set ℝ := fun j ↦ ⋃ l ∈ I j, T.level j l
  have hUm : ∀ j, MeasurableSet (U j) := fun j ↦
    MeasurableSet.biUnion (I j).countable_toSet fun l _ ↦ T.measurableSet_level j l
  have hUμ : ∀ j, halfLineVolume (U j) ≠ ∞ := fun j ↦
    T.halfLineVolume_biUnion_level_ne_top j (I j)
  have hUm_mem : ∀ j, indicatorConstLp 2 (hUm j) (hUμ j) (1 : ℂ) ∈ S := fun j ↦ by
    rw [T.indicatorConstLp_biUnion_level_eq_sum j (I j) (Finset.filter_subset _ _)]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨l.1, _, rfl⟩))
  -- Step 2: Bound `halfLineVolume (U j ∆ [a, b))` by at most two boundary levels `2 * width j`.
  have h2w : Tendsto (fun j ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (T.width j)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal T.tendsto_width_zero)
      (a := (2 : ℝ≥0∞)) (Or.inr ENNReal.ofNat_ne_top)
  have hdiff_bound : ∀ j, b ≤ T.towerMeasure j →
      halfLineVolume (U j ∆ Set.Ico a b) ≤ 2 * ENNReal.ofReal (T.width j) := fun j hbj ↦ by
    let O := (Finset.range (T.height j)).filter fun l ↦ (T.level j l ∩ Set.Ico a b).Nonempty
    have hU_sub : U j ⊆ Set.Ico a b :=
      Set.iUnion₂_subset fun _ hl ↦ (Finset.mem_filter.mp hl).2
    have hIco_sub : Set.Ico a b \ U j ⊆ ⋃ l ∈ O \ I j, T.level j l := fun x ⟨hxab, hxU⟩ ↦ by
      have hxt : x ∈ T.towerSet j :=
        (T.mem_towerSet_iff j x).mpr ⟨le_trans ha hxab.1, lt_of_lt_of_le hxab.2 hbj⟩
      rw [← T.biUnion_level_eq_towerSet j, Set.mem_iUnion₂] at hxt
      rcases hxt with ⟨l, hl, hxl⟩
      have hlO : l ∈ O := Finset.mem_filter.mpr ⟨hl, x, hxl, hxab⟩
      have hlI : l ∉ I j := fun hmem ↦ hxU (Set.mem_iUnion₂.mpr ⟨l, hmem, hxl⟩)
      exact Set.mem_iUnion₂.mpr ⟨l, Finset.mem_sdiff.mpr ⟨hlO, hlI⟩, hxl⟩
    have hcard_sdiff : (O \ I j).card ≤ 2 := by
      have hle1 : ∀ p : ℝ, ((O \ I j).filter fun l ↦ p ∈ T.level j l).card ≤ 1 := fun p ↦
        Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦ by
          by_contra hne
          rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter] at h₁ h₂
          exact Set.disjoint_left.mp (T.pairwiseDisjoint_level j (Finset.mem_coe.mpr h₁.1.1.1)
            (Finset.mem_coe.mpr h₂.1.1.1) hne) h₁.2 h₂.2
      have hunion : O \ I j ⊆ ((O \ I j).filter fun l ↦ a ∈ T.level j l) ∪
          ((O \ I j).filter fun l ↦ b ∈ T.level j l) := fun l hl ↦ by
        have hl' := hl
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hl'
        rcases hl'.1.2 with ⟨x, hxl, hxa, hxb⟩
        rcases Set.not_subset.mp (fun h ↦ hl'.2 ⟨hl'.1.1, h⟩) with ⟨y, hyl, hyab⟩
        rw [mem_level_iff] at hxl hyl
        rw [Set.mem_Ico, not_and_or] at hyab
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        exact hyab.elim
          (fun h ↦ Or.inl ⟨hl, by
            rw [mem_level_iff]
            exact ⟨by linarith [hyl.1, not_le.mp h], by linarith [hxa, hxl.2]⟩⟩)
          (fun h ↦ Or.inr ⟨hl, by
            rw [mem_level_iff]
            exact ⟨by linarith [hxl.1, hxb], by linarith [hyl.2, not_lt.mp h]⟩⟩)
      exact (Finset.card_le_card hunion).trans
        ((Finset.card_union_le _ _).trans (add_le_add (hle1 a) (hle1 b)))
    rw [symmDiff_of_le hU_sub]
    refine (measure_mono hIco_sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hle_sum : ∑ l ∈ O \ I j, halfLineVolume (T.level j l) ≤
        ((O \ I j).card : ℝ≥0∞) * ENNReal.ofReal (T.width j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hl).1).1
      rw [T.halfLineVolume_level hlt]
    refine hle_sum.trans ?_
    gcongr
    exact_mod_cast hcard_sdiff
  -- Step 3: Pass to the `L²` limit as `j → ∞` inside the closed submodule `S`.
  have htend_set : Tendsto (fun j ↦ halfLineVolume (U j ∆ Set.Ico a b)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2w
      (Eventually.of_forall fun _ ↦ bot_le)
      (by filter_upwards [tendsto_atTop.mp hInf b] with j hbj using hdiff_bound j hbj)
  have htend_lp := tendsto_indicatorConstLp_set (E := ℂ) (p := 2) (hs := measurableSet_Ico)
    (hμs := halfLineVolume_Ico_ne_top a b) (c := (1 : ℂ)) (ht := hUm) (hμt := hUμ)
    (by simp) htend_set
  exact (T.levelSpan).isClosed_topologicalClosure.mem_of_tendsto htend_lp
    (Eventually.of_forall hUm_mem)

private lemma indicatorConstLp_inter_towerSet_mem_closure_span (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (m : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
    indicatorConstLp 2 (hs.inter (T.measurableSet_towerSet m))
        (ne_top_of_le_ne_top (T.halfLineVolume_towerSet_ne_top m)
          (measure_mono Set.inter_subset_right)) (1 : ℂ) ∈
      (T.levelSpan).topologicalClosure := by
  classical
  let S := (T.levelSpan).topologicalClosure
  have htower_fin := T.halfLineVolume_towerSet_ne_top m
  have hfin : ∀ t : Set ℝ, halfLineVolume (t ∩ T.towerSet m) ≠ ∞ := fun t ↦
    ne_top_of_le_ne_top htower_fin (measure_mono Set.inter_subset_right)
  have htower_mem :
      indicatorConstLp 2 (T.measurableSet_towerSet m) htower_fin (1 : ℂ) ∈ S := by
    have heq : indicatorConstLp 2 (T.measurableSet_towerSet m) htower_fin (1 : ℂ) =
        indicatorConstLp 2 measurableSet_Ico (halfLineVolume_Ico_ne_top 0 (T.towerMeasure m))
          (1 : ℂ) := by
      rw [indicatorConstLp_inj _ _ _ _ one_ne_zero]
      exact EventuallyEqSet.of_eq (Set.ext fun x ↦ T.mem_towerSet_iff m x)
    rw [heq]
    exact T.indicatorConstLp_Ico_mem_closure_span hInf le_rfl
  -- Induct on Borel sets `s` generated by the π-system of half-open intervals `[l, u)`.
  refine MeasurableSpace.induction_on_inter
    (C := fun t htm ↦ indicatorConstLp 2 (htm.inter (T.measurableSet_towerSet m))
      (hfin t) (1 : ℂ) ∈ S)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ico ℝ)) (isPiSystem_Ico id id)
    ?_ ?_ ?_ ?_ s hs
  · convert S.zero_mem
    simp only [Set.empty_inter, indicatorConstLp_empty]
  · rintro _ ⟨l, u, _, rfl⟩
    let a := max l 0
    let b := min u (T.towerMeasure m)
    have heq : Set.Ico l u ∩ T.towerSet m = Set.Ico a b := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico, T.mem_towerSet_iff, a, b, max_le_iff, lt_min_iff]
      tauto
    have heqLp :
        indicatorConstLp 2 (measurableSet_Ico.inter (T.measurableSet_towerSet m))
            (hfin (Set.Ico l u)) (1 : ℂ) =
          indicatorConstLp 2 (measurableSet_Ico (a := a) (b := b))
            (halfLineVolume_Ico_ne_top a b) (1 : ℂ) := by
      rw [indicatorConstLp_inj _ _ _ _ one_ne_zero, heq]
    rw [heqLp]
    exact T.indicatorConstLp_Ico_mem_closure_span hInf (le_max_right l 0)
  · intro t htm iht
    have hdis : Disjoint (t ∩ T.towerSet m) (tᶜ ∩ T.towerSet m) :=
      Set.disjoint_left.mpr fun _ ⟨ht, _⟩ ⟨htc, _⟩ ↦ htc ht
    have hunion :
        indicatorConstLp 2 (T.measurableSet_towerSet m) htower_fin (1 : ℂ) =
          indicatorConstLp 2 (htm.inter (T.measurableSet_towerSet m)) (hfin t) (1 : ℂ) +
            indicatorConstLp 2 (htm.compl.inter (T.measurableSet_towerSet m))
              (hfin tᶜ) (1 : ℂ) := by
      rw [← indicatorConstLp_disjoint_union (htm.inter (T.measurableSet_towerSet m))
        (htm.compl.inter (T.measurableSet_towerSet m)) (hfin t) (hfin tᶜ) hdis (1 : ℂ),
        indicatorConstLp_inj _ _ _ _ one_ne_zero]
      exact EventuallyEqSet.of_eq (by ext x; by_cases hx : x ∈ t <;> simp [hx])
    rw [eq_sub_of_add_eq' hunion.symm]
    exact S.sub_mem htower_mem iht
  · intro f hdis hfm ihf
    let g : ℕ → Set ℝ := fun N ↦ ⋃ i ∈ Finset.range N, (f i ∩ T.towerSet m)
    have hgm : ∀ N, MeasurableSet (g N) := fun N ↦
      MeasurableSet.biUnion (Finset.range N).countable_toSet fun i _ ↦
        (hfm i).inter (T.measurableSet_towerSet m)
    have hgμ : ∀ N, halfLineVolume (g N) ≠ ∞ := fun N ↦
      ne_top_of_le_ne_top htower_fin
        (measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right))
    have hgm_mem : ∀ N, indicatorConstLp 2 (hgm N) (hgμ N) (1 : ℂ) ∈ S := fun N ↦ by
      induction N with
      | zero =>
        convert S.zero_mem
        rw [← indicatorConstLp_empty (μ := halfLineVolume) (p := 2) (c := (1 : ℂ)),
          indicatorConstLp_inj _ _ _ _ one_ne_zero]
        simp [g]
      | succ N ih =>
        have hdisN : Disjoint (g N) (f N ∩ T.towerSet m) :=
          Set.disjoint_iUnion₂_left.mpr fun i hi ↦
            (hdis (Finset.mem_range.mp hi).ne).mono Set.inter_subset_left Set.inter_subset_left
        have hstep :
            indicatorConstLp 2 (hgm (N + 1)) (hgμ (N + 1)) (1 : ℂ) =
              indicatorConstLp 2 (hgm N) (hgμ N) (1 : ℂ) +
                indicatorConstLp 2 ((hfm N).inter (T.measurableSet_towerSet m))
                  (hfin (f N)) (1 : ℂ) := by
          rw [← indicatorConstLp_disjoint_union (hgm N)
            ((hfm N).inter (T.measurableSet_towerSet m)) (hgμ N) (hfin (f N)) hdisN (1 : ℂ),
            indicatorConstLp_inj _ _ _ _ one_ne_zero]
          exact EventuallyEqSet.of_eq (by
            simp only [g, Finset.range_add_one, Finset.mem_insert, Set.iUnion_iUnion_eq_or_left,
              Set.union_comm])
        rw [hstep]
        exact S.add_mem ih (ihf N)
    refine indicatorConstLp_mem_of_monotone_iUnion (T.levelSpan).isClosed_topologicalClosure
      ((MeasurableSet.iUnion hfm).inter (T.measurableSet_towerSet m))
      (hfin (⋃ i, f i))
      (fun _ _ hle ↦ Set.biUnion_subset_biUnion_left fun _ hi ↦
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hle))
      (fun _ ↦ Set.iUnion₂_subset fun i _ ↦ Set.inter_subset_inter_left _ (Set.subset_iUnion f i))
      hgm hgμ ?_ hgm_mem
    intro x hx
    rw [Set.mem_inter_iff, Set.mem_iUnion] at hx
    rcases hx with ⟨⟨i, hxi⟩, hxm⟩
    exact Set.mem_iUnion.mpr ⟨i + 1, Set.mem_iUnion₂.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hxi, hxm⟩⟩

/-- Density of tower level spans: the closed linear span of all `T.indicatorLevel j l hl` is the
whole space `Lp ℂ 2 halfLineVolume`. -/
theorem topologicalClosure_iSup_span_indicatorLevel_eq_top (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) :
    (⨆ j : ℕ, Submodule.span ℂ
      {v : Lp ℂ 2 halfLineVolume |
        ∃ (l : ℕ) (hl : l < T.height j), v = T.indicatorLevel j l hl}).topologicalClosure =
      ⊤ := by
  let S := (T.levelSpan).topologicalClosure
  -- Step 1: Exhaust every finite-measure indicator `c • 1_s` by stage-`m` tower sets.
  have hind : ∀ (c : ℂ) {s : Set ℝ} (hs : MeasurableSet s) (hμs : halfLineVolume s < ∞),
      indicatorConstLp 2 hs hμs.ne c ∈ S := by
    intro c s hs hμs
    let v : Lp ℂ 2 halfLineVolume := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
    have hsmul : indicatorConstLp 2 hs hμs.ne c = c • v := by
      have h1 :
          ⇑(indicatorConstLp 2 hs hμs.ne c) =ᵐ[halfLineVolume] s.indicator fun _ ↦ c :=
        indicatorConstLp_coeFn
      have h2 : ⇑(c • v) =ᵐ[halfLineVolume] fun x ↦ c • v x := Lp.coeFn_smul c v
      have h3 : ⇑v =ᵐ[halfLineVolume] s.indicator fun _ ↦ (1 : ℂ) := indicatorConstLp_coeFn
      apply Lp.ext
      filter_upwards [h1, h2, h3] with x hx1 hxsmul hx2
      rw [hx1, hxsmul, hx2]
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hsmul]
    refine S.smul_mem c ?_
    let s₀ := s ∩ Set.Ici 0
    have hs₀m : MeasurableSet s₀ := hs.inter measurableSet_Ici
    have hs₀μ : halfLineVolume s₀ ≠ ∞ :=
      ne_top_of_le_ne_top hμs.ne (measure_mono Set.inter_subset_left)
    have heq_s : v = indicatorConstLp 2 hs₀m hs₀μ (1 : ℂ) := by
      rw [indicatorConstLp_inj _ _ _ _ one_ne_zero]
      exact ae_eq_inter_Ici_halfLineVolume hs
    rw [heq_s]
    let t : ℕ → Set ℝ := fun m ↦ s ∩ T.towerSet m
    have htm : ∀ m, MeasurableSet (t m) := fun m ↦ hs.inter (T.measurableSet_towerSet m)
    have htμ : ∀ m, halfLineVolume (t m) ≠ ∞ := fun m ↦
      ne_top_of_le_ne_top hμs.ne (measure_mono Set.inter_subset_left)
    refine indicatorConstLp_mem_of_monotone_iUnion (T.levelSpan).isClosed_topologicalClosure
      hs₀m hs₀μ
      (fun _ _ hle ↦ Set.inter_subset_inter_right _ fun x hx ↦ by
        rw [mem_towerSet_iff] at hx ⊢
        exact ⟨hx.1, lt_of_lt_of_le hx.2 (T.strictMono_towerMeasure.monotone hle)⟩)
      (fun m _ ⟨hxs, hxt⟩ ↦ ⟨hxs, ((T.mem_towerSet_iff m _).mp hxt).1⟩)
      htm htμ ?_ (fun m ↦ by convert T.indicatorConstLp_inter_towerSet_mem_closure_span hInf m s hs)
    rintro x ⟨hxs, hx0⟩
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp hInf (x + 1)).exists
    exact Set.mem_iUnion.mpr ⟨m, hxs, (T.mem_towerSet_iff m x).mpr ⟨hx0, by linarith⟩⟩
  -- Step 2: Conclude by density of `Lp.simpleFunc` in `Lp ℂ 2 halfLineVolume`.
  have hsf : ∀ f : Lp.simpleFunc ℂ 2 halfLineVolume, (f : Lp ℂ 2 halfLineVolume) ∈ S := by
    intro f
    induction f using Lp.simpleFunc.induction (p := 2) (by norm_num) (by simp) with
    | indicatorConst c hs hμs => exact hind c hs hμs
    | add _ _ _ ihf ihg => exact S.add_mem ihf ihg
  refine eq_top_iff.mpr fun f _ ↦ ?_
  have hdense :=
    (Lp.simpleFunc.denseRange (E := ℂ) (μ := halfLineVolume) (p := 2) (by simp)).closure_range
  have hmem : f ∈ closure (Set.range ((↑) : Lp.simpleFunc ℂ 2 halfLineVolume →
      Lp ℂ 2 halfLineVolume)) := by rw [hdense]; trivial
  exact ((T.levelSpan).isClosed_topologicalClosure.closure_subset_iff.mpr
    (Set.range_subset_iff.mpr hsf)) hmem

end Tower

end RankOne
