module

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Maximum Coverage, Coverage Ratio Inequalities, and Deterministic Greedy Selection

Analytic theory of the coverage ratio `ϱ(x) = 1 - (1 - 1 / x)^x`, submodularity and
exact-budget attainment for weighted `k`-set coverage, and deterministic lexicographic greedy
`(1 - (1 - 1 / k)^k)`-approximation with an explicit tightness example at budget `k = 2`.

## Main definitions

* `PaperLib.Optimization.coverageRatio`: continuous coverage ratio `1 - (1 - 1 / x) ^ x`.
* `PaperLib.Optimization.coverageRatioNat`: discrete coverage ratio `1 - (1 - 1 / k) ^ k`.
* `PaperLib.Optimization.coveredSet`: finite union of sets selected by an index subset `I`.
* `PaperLib.Optimization.weightedCoverage`: total weight of elements covered by `I`.
* `PaperLib.Optimization.elemFreq`: number of sets in a family containing a given element.
* `PaperLib.Optimization.maxCoverageOpt`: optimal `k`-set weighted coverage value.
* `PaperLib.Optimization.greedyMaxCoverageStep`, `PaperLib.Optimization.greedyMaxCoverageSeq`,
  `PaperLib.Optimization.greedyMaxCoverage`: deterministic lexicographic greedy set selection.

## Main results

* `PaperLib.Optimization.coverageRatio_strictAntiOn`,
  `PaperLib.Optimization.one_sub_exp_neg_one_lt_coverageRatio`,
  `PaperLib.Optimization.coverageRatio_mul_le_one_sub_rpow`,
  `PaperLib.Optimization.tendsto_coverageRatio_atTop`: analytic profile of `coverageRatio`.
* `PaperLib.Optimization.isSubmodular_weightedCoverage`: submodularity of weighted coverage.
* `PaperLib.Optimization.exists_card_eq_weightedCoverage_eq_maxCoverageOpt`: exact-cardinality
  attainment for `k ≤ m`.
* `PaperLib.Optimization.card_greedyMaxCoverage`,
  `PaperLib.Optimization.coverageRatioNat_mul_maxCoverageOpt_le_greedyMaxCoverage`,
  `PaperLib.Optimization.tightMaxCoverageFamily_greedy_eq_three_quarters`: greedy cardinality,
  approximation guarantee, and tightness at `k = 2`.

## References

* G. L. Nemhauser, L. A. Wolsey, and M. L. Fisher, *An analysis of approximations for maximizing
  submodular set functions—I*, Mathematical Programming 14(1):265–294, 1978,
  doi:10.1007/BF01588971.
* D. S. Hochbaum and A. Pathria, *Analysis of the greedy approach in problems of maximum
  $k$-coverage*, Naval Research Logistics 45(6):615–627, 1998.

## Tags

maximum coverage, submodular optimization, greedy algorithm, approximation ratio
-/

public section

namespace PaperLib.Optimization

/-! ### Continuous and discrete coverage ratio functions -/

section CoverageRatio

/-- The continuous coverage ratio function `ϱ(x) = 1 - (1 - 1 / x) ^ x` on `ℝ`. -/
@[expose] noncomputable def coverageRatio (x : ℝ) : ℝ := 1 - (1 - 1 / x) ^ x

/-- The discrete coverage ratio `ϱ_ℕ(k) = 1 - (1 - 1 / k) ^ k` on `ℕ`. -/
@[expose] noncomputable def coverageRatioNat (k : ℕ) : ℝ := 1 - (1 - 1 / (k : ℝ)) ^ k

/-- Agreement of `coverageRatio` and `coverageRatioNat` at natural numbers. -/
@[simp, grind =] theorem coverageRatio_natCast (k : ℕ) :
    coverageRatio (k : ℝ) = coverageRatioNat k := by
  rw [coverageRatio, coverageRatioNat, Real.rpow_natCast]

/-- Complement identity `1 - coverageRatio x = (1 - 1 / x) ^ x`. -/
theorem one_sub_coverageRatio (x : ℝ) : 1 - coverageRatio x = (1 - 1 / x) ^ x := by
  rw [coverageRatio]; ring

/-- Complement identity `1 - coverageRatioNat k = (1 - 1 / k) ^ k`. -/
theorem one_sub_coverageRatioNat (k : ℕ) :
    1 - coverageRatioNat k = (1 - 1 / (k : ℝ)) ^ k := by
  rw [coverageRatioNat]; ring

/-- At `k = 0`, `coverageRatioNat 0 = 0`. -/
@[simp, grind =] theorem coverageRatioNat_zero : coverageRatioNat 0 = 0 := by
  simp [coverageRatioNat]

/-- At `k = 1`, `coverageRatioNat 1 = 1`. -/
@[simp, grind =] theorem coverageRatioNat_one : coverageRatioNat 1 = 1 := by
  norm_num [coverageRatioNat]

/-- At budget `k = 2`, the discrete coverage ratio equals `3 / 4`. -/
theorem coverageRatioNat_two : coverageRatioNat 2 = 3 / 4 := by norm_num [coverageRatioNat]

/-- At budget `k = 3`, the discrete coverage ratio equals `19 / 27`. -/
theorem coverageRatioNat_three : coverageRatioNat 3 = 19 / 27 := by norm_num [coverageRatioNat]

/-- At `x = 1`, `coverageRatio 1 = 1`. -/
@[simp, grind =] theorem coverageRatio_one : coverageRatio 1 = 1 := by
  simpa using (coverageRatio_natCast 1).trans coverageRatioNat_one

/-- At `x = 2`, the continuous coverage ratio equals `3 / 4`. -/
theorem coverageRatio_two : coverageRatio 2 = 3 / 4 := by
  simpa using (coverageRatio_natCast 2).trans coverageRatioNat_two

/-- For every `x ≥ 1`, `coverageRatio x` is strictly positive. -/
theorem coverageRatio_pos {x : ℝ} (hx : 1 ≤ x) : 0 < coverageRatio x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [coverageRatio, sub_pos]
  exact Real.rpow_lt_one (sub_nonneg.mpr (div_le_one_of_le₀ hx hx0.le))
    (sub_lt_self 1 (one_div_pos.mpr hx0)) hx0

/-- For every `x ≥ 1`, `coverageRatio x` is nonnegative. -/
theorem coverageRatio_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ coverageRatio x := (coverageRatio_pos hx).le

/-- For every `x ≥ 1`, `coverageRatio x ≤ 1`. -/
theorem coverageRatio_le_one {x : ℝ} (hx : 1 ≤ x) : coverageRatio x ≤ 1 := by
  rw [coverageRatio, sub_le_self_iff]
  exact Real.rpow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hx (zero_le_one.trans hx))) x

/-- For every `x > 1`, `coverageRatio x < 1`. -/
theorem coverageRatio_lt_one {x : ℝ} (hx : 1 < x) : coverageRatio x < 1 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [coverageRatio, sub_lt_self_iff]
  exact Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hx0).mpr hx)) x

/-- For every `k ≥ 1`, `coverageRatioNat k` is strictly positive. -/
theorem coverageRatioNat_pos {k : ℕ} (hk : 1 ≤ k) : 0 < coverageRatioNat k := by
  rw [← coverageRatio_natCast]; exact coverageRatio_pos (Nat.one_le_cast.mpr hk)

/-- For every `k ≥ 1`, `coverageRatioNat k` is nonnegative. -/
theorem coverageRatioNat_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ coverageRatioNat k :=
  (coverageRatioNat_pos hk).le

/-- For every `k ≥ 1`, `coverageRatioNat k ≤ 1`. -/
theorem coverageRatioNat_le_one {k : ℕ} (hk : 1 ≤ k) : coverageRatioNat k ≤ 1 := by
  rw [← coverageRatio_natCast]; exact coverageRatio_le_one (Nat.one_le_cast.mpr hk)

private lemma strictMonoOn_mul_log_one_sub_inv :
    StrictMonoOn (fun t : ℝ ↦ t * (Real.log (t - 1) - Real.log t)) (Set.Ioi 1) := by
  let φ : ℝ → ℝ := fun t ↦ t * (Real.log (t - 1) - Real.log t)
  let φ' : ℝ → ℝ := fun t ↦ 1 * (Real.log (t - 1) - Real.log t) + t * ((t - 1)⁻¹ - t⁻¹)
  have hderiv : ∀ t ∈ Set.Ioi (1 : ℝ), HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have ht1 : 0 < t - 1 := sub_pos.mpr ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog1 : HasDerivAt (fun s : ℝ ↦ Real.log (s - 1)) (t - 1)⁻¹ t := by
      simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).log ht1.ne'
    exact (hasDerivAt_id t).mul (hlog1.sub (Real.hasDerivAt_log ht0.ne'))
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [isOpen_Ioi.interior_eq] at ht; rw [(hderiv t ht).deriv]
  have ht1 : 0 < t - 1 := sub_pos.mpr ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hquot_gt : 1 < t / (t - 1) := (one_lt_div ht1).mpr (sub_lt_self t zero_lt_one)
  have hlog_lt := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hquot_gt) hquot_gt.ne'
  rw [Real.log_div ht0.ne' ht1.ne'] at hlog_lt
  have halg1 : t / (t - 1) - 1 = 1 / (t - 1) := by field_simp [ht1.ne']; ring
  have halg2 : t * ((t - 1)⁻¹ - t⁻¹) = 1 / (t - 1) := by field_simp [ht0.ne', ht1.ne']; ring
  dsimp [φ']; linarith

/-- **Strict Antitonicity of the Coverage Ratio**: `coverageRatio x < coverageRatio y` for
`1 ≤ y < x`. -/
theorem coverageRatio_lt_coverageRatio {x y : ℝ} (hy : 1 ≤ y) (hyx : y < x) :
    coverageRatio x < coverageRatio y := by
  rcases hy.eq_or_lt with rfl | hy1
  · rw [coverageRatio_one]; exact coverageRatio_lt_one hyx
  · have hx1 : 1 < x := hy1.trans hyx
    have hlog_eq : ∀ {t : ℝ}, 1 < t →
        (1 - 1 / t) ^ t = Real.exp (t * (Real.log (t - 1) - Real.log t)) := fun {t} ht ↦ by
      have ht0 : 0 < t := zero_lt_one.trans ht
      have ht1 : 0 < t - 1 := sub_pos.mpr ht
      have hsub : 1 - 1 / t = (t - 1) / t := by field_simp [ht0.ne']
      rw [hsub, Real.rpow_def_of_pos (div_pos ht1 ht0), Real.log_div ht1.ne' ht0.ne', mul_comm]
    rw [coverageRatio, coverageRatio, hlog_eq hx1, hlog_eq hy1, sub_lt_sub_iff_left,
      Real.exp_lt_exp]
    exact strictMonoOn_mul_log_one_sub_inv hy1 hx1 hyx

/-- `coverageRatio` is strictly antitone on `[1, ∞)`. -/
theorem coverageRatio_strictAntiOn : StrictAntiOn coverageRatio (Set.Ici 1) :=
  fun _ hy _ _ hyx ↦ coverageRatio_lt_coverageRatio hy hyx

/-- `coverageRatio` is antitone on `[1, ∞)`. -/
theorem coverageRatio_antiOn : AntitoneOn coverageRatio (Set.Ici 1) :=
  coverageRatio_strictAntiOn.antitoneOn

/-- Monotone inequality `coverageRatio x ≤ coverageRatio y` for `1 ≤ y ≤ x`. -/
theorem coverageRatio_le_coverageRatio {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    coverageRatio x ≤ coverageRatio y := coverageRatio_antiOn hy (hy.trans hyx) hyx

/-- Strict antitonicity of `coverageRatioNat`: `coverageRatioNat m < coverageRatioNat k` for
`1 ≤ k < m`. -/
theorem coverageRatioNat_lt_coverageRatioNat {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    coverageRatioNat m < coverageRatioNat k := by
  rw [← coverageRatio_natCast, ← coverageRatio_natCast]
  exact coverageRatio_lt_coverageRatio (Nat.one_le_cast.mpr hk) (Nat.cast_lt.mpr hkm)

/-- Antitonicity of `coverageRatioNat`: `coverageRatioNat m ≤ coverageRatioNat k` for
`1 ≤ k ≤ m`. -/
theorem coverageRatioNat_le_coverageRatioNat {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    coverageRatioNat m ≤ coverageRatioNat k := by
  rcases hkm.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (coverageRatioNat_lt_coverageRatioNat hk hlt).le

/-- **Strict Exponential Lower Bound**: for every `x ≥ 1`, `1 - Real.exp (-1) < coverageRatio x`. -/
theorem one_sub_exp_neg_one_lt_coverageRatio {x : ℝ} (hx : 1 ≤ x) :
    1 - Real.exp (-1) < coverageRatio x := by
  rcases hx.eq_or_lt with rfl | hx1
  · rw [coverageRatio_one, sub_lt_self_iff]; exact Real.exp_pos (-1)
  · have hx0 : 0 < x := zero_lt_one.trans hx1
    have hu_pos : 0 < 1 - 1 / x := sub_pos.mpr ((div_lt_one hx0).mpr hx1)
    have hu_lt : 1 - 1 / x < 1 := sub_lt_self 1 (one_div_pos.mpr hx0)
    have hlog : Real.log (1 - 1 / x) < -(1 / x) := by
      linarith [Real.log_lt_sub_one_of_pos hu_pos hu_lt.ne]
    have hmul : Real.log (1 - 1 / x) * x < -1 := by
      have h1 := mul_lt_mul_of_pos_right hlog hx0
      have h2 : -(1 / x) * x = -1 := by field_simp [hx0.ne']
      rwa [h2] at h1
    rw [coverageRatio, sub_lt_sub_iff_left, Real.rpow_def_of_pos hu_pos]
    exact Real.exp_lt_exp.mpr hmul

/-- Non-strict exponential lower bound `1 - Real.exp (-1) ≤ coverageRatio x` for `x ≥ 1`. -/
theorem one_sub_exp_neg_one_le_coverageRatio {x : ℝ} (hx : 1 ≤ x) :
    1 - Real.exp (-1) ≤ coverageRatio x := (one_sub_exp_neg_one_lt_coverageRatio hx).le

/-- Strict exponential lower bound `1 - Real.exp (-1) < coverageRatioNat k` for `k ≥ 1`. -/
theorem one_sub_exp_neg_one_lt_coverageRatioNat {k : ℕ} (hk : 1 ≤ k) :
    1 - Real.exp (-1) < coverageRatioNat k := by
  rw [← coverageRatio_natCast]; exact one_sub_exp_neg_one_lt_coverageRatio (Nat.one_le_cast.mpr hk)

/-- Non-strict exponential lower bound `1 - Real.exp (-1) ≤ coverageRatioNat k` for `k ≥ 1`. -/
theorem one_sub_exp_neg_one_le_coverageRatioNat {k : ℕ} (hk : 1 ≤ k) :
    1 - Real.exp (-1) ≤ coverageRatioNat k := (one_sub_exp_neg_one_lt_coverageRatioNat hk).le

/-- For `y ≥ 1`, the function `t ↦ 1 - (1 - t / y) ^ y` is concave on `[0, y]`. -/
theorem concaveOn_one_sub_one_sub_div_rpow {y : ℝ} (hy : 1 ≤ y) :
    ConcaveOn ℝ (Set.Icc 0 y) (fun t ↦ 1 - (1 - t / y) ^ y) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  refine ⟨convex_Icc 0 y, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hu₁ : (0 : ℝ) ≤ 1 - x₁ / y := sub_nonneg.mpr ((div_le_one hy0).mpr hx₁.2)
  have hu₂ : (0 : ℝ) ≤ 1 - x₂ / y := sub_nonneg.mpr ((div_le_one hy0).mpr hx₂.2)
  have hconv := (convexOn_rpow hy).2 hu₁ hu₂ ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have hlin : 1 - (a * x₁ + b * x₂) / y = a * (1 - x₁ / y) + b * (1 - x₂ / y) := by
    calc
      1 - (a * x₁ + b * x₂) / y = (a + b) - (a * x₁ + b * x₂) / y := by rw [hab]
      _ = a * (1 - x₁ / y) + b * (1 - x₂ / y) := by ring
  rw [hlin]; linarith

/-- **Concave Chord Inequality**: `coverageRatio y * x ≤ 1 - (1 - x / y) ^ y` for `x ∈ [0, 1]` and
`1 ≤ y`. -/
theorem coverageRatio_mul_le_one_sub_rpow {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : 1 ≤ y) :
    coverageRatio y * x ≤ 1 - (1 - x / y) ^ y := by
  have h1y : (0 : ℝ) ≤ 1 - 1 / y := sub_nonneg.mpr (div_le_one_of_le₀ hy (zero_le_one.trans hy))
  have hconv := (convexOn_rpow hy).2 (le_refl (0 : ℝ) |>.trans zero_le_one) h1y
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, Real.one_rpow] at hconv
  have hlin : (1 - x) * 1 + x * (1 - 1 / y) = 1 - x / y := by ring
  rw [hlin] at hconv; rw [coverageRatio]; linarith

/-- Discrete concave chord inequality: `coverageRatioNat k * x ≤ 1 - (1 - x / k) ^ k` for `1 ≤ k`
and `x ∈ [0, 1]`. -/
theorem coverageRatioNat_mul_le_one_sub_pow {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : x ∈ Set.Icc 0 1) :
    coverageRatioNat k * x ≤ 1 - (1 - x / (k : ℝ)) ^ k := by
  have h := coverageRatio_mul_le_one_sub_rpow hx (Nat.one_le_cast.mpr hk)
  rwa [coverageRatio_natCast, Real.rpow_natCast] at h

/-- **Asymptotic Limit of `coverageRatioNat`**: `coverageRatioNat k → 1 - exp(-1)` as `k → ∞`. -/
theorem tendsto_coverageRatioNat_atTop :
    Filter.Tendsto coverageRatioNat Filter.atTop (nhds (1 - Real.exp (-1))) :=
  (tendsto_const_nhds (x := (1 : ℝ)).sub (Real.tendsto_one_add_div_pow_exp (-1))).congr fun k ↦ by
    simp [coverageRatioNat, sub_eq_add_neg, neg_div]

/-- **Asymptotic Limit of `coverageRatio`**: `coverageRatio x → 1 - exp(-1)` as `x → ∞`. -/
theorem tendsto_coverageRatio_atTop :
    Filter.Tendsto coverageRatio Filter.atTop (nhds (1 - Real.exp (-1))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_coverageRatioNat_atTop.comp tendsto_nat_floor_atTop) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact one_sub_exp_neg_one_le_coverageRatio hx
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
    dsimp only [Function.comp_apply]; rw [← coverageRatio_natCast]
    exact coverageRatio_le_coverageRatio (Nat.one_le_cast.mpr hfl1)
      (Nat.floor_le (zero_le_one.trans hx))

end CoverageRatio

/-! ### Weighted set coverage, submodularity, and exact-cardinality attainment -/

section WeightedCoverage
variable {U : Type*} [DecidableEq U] {m : ℕ}

/-- The finite set of elements covered by an index subset `I ⊆ Fin m` under family `S`. -/
@[expose] def coveredSet (S : Fin m → Finset U) (I : Finset (Fin m)) : Finset U := I.biUnion S

/-- Membership characterization for `coveredSet`. -/
theorem mem_coveredSet_iff {S : Fin m → Finset U} {I : Finset (Fin m)} {u : U} :
    u ∈ coveredSet S I ↔ ∃ i ∈ I, u ∈ S i := Finset.mem_biUnion

/-- The empty index subset covers no elements. -/
@[simp, grind =] theorem coveredSet_empty (S : Fin m → Finset U) :
    coveredSet S ∅ = ∅ := Finset.biUnion_empty

/-- A singleton index subset `{i}` covers `S i`. -/
@[simp, grind =] theorem coveredSet_singleton (S : Fin m → Finset U) (i : Fin m) :
    coveredSet S {i} = S i := Finset.singleton_biUnion

/-- Inserting an index `i` into `I` unions `S i` into `coveredSet S I`. -/
@[simp, grind =] theorem coveredSet_insert (S : Fin m → Finset U) (i : Fin m)
    (I : Finset (Fin m)) : coveredSet S (insert i I) = S i ∪ coveredSet S I := Finset.biUnion_insert

/-- `coveredSet` distributes over finite unions of index sets. -/
theorem coveredSet_union (S : Fin m → Finset U) (A B : Finset (Fin m)) :
    coveredSet S (A ∪ B) = coveredSet S A ∪ coveredSet S B := by
  ext u; simp [coveredSet, or_and_right, exists_or]

/-- `coveredSet S` is monotone with respect to subset inclusion. -/
theorem coveredSet_mono (S : Fin m → Finset U) : Monotone (coveredSet S) := fun _ _ hAB _ hu ↦ by
  rcases mem_coveredSet_iff.mp hu with ⟨i, hi, huS⟩; exact mem_coveredSet_iff.mpr ⟨i, hAB hi, huS⟩

/-- Intersection subinclusion for `coveredSet`. -/
theorem coveredSet_inter_subset (S : Fin m → Finset U) (A B : Finset (Fin m)) :
    coveredSet S (A ∩ B) ⊆ coveredSet S A ∩ coveredSet S B :=
  Finset.subset_inter (coveredSet_mono S Finset.inter_subset_left)
    (coveredSet_mono S Finset.inter_subset_right)

/-- Subadditivity of covered-set cardinality: `(coveredSet S I).card ≤ ∑ i ∈ I, (S i).card`. -/
theorem card_coveredSet_le_sum_card (S : Fin m → Finset U) (I : Finset (Fin m)) :
    (coveredSet S I).card ≤ ∑ i ∈ I, (S i).card := by
  rw [coveredSet]; exact Finset.card_biUnion_le

/-- On pairwise-disjoint sets, `(coveredSet S I).card = ∑ i ∈ I, (S i).card`. -/
theorem card_coveredSet_of_pairwiseDisjoint (S : Fin m → Finset U) {I : Finset (Fin m)}
    (h : (I : Set (Fin m)).PairwiseDisjoint S) :
    (coveredSet S I).card = ∑ i ∈ I, (S i).card := by
  rw [coveredSet, Finset.card_biUnion h]

/-- Total weight of all elements covered by `I` under weight function `w : U → ℝ`. -/
@[expose] def weightedCoverage (w : U → ℝ) (S : Fin m → Finset U) (I : Finset (Fin m)) : ℝ :=
  ∑ u ∈ coveredSet S I, w u

/-- The empty index set has zero weighted coverage. -/
@[simp, grind =] theorem weightedCoverage_empty (w : U → ℝ) (S : Fin m → Finset U) :
    weightedCoverage w S ∅ = 0 := by simp [weightedCoverage]

/-- A singleton index set `{i}` has weighted coverage `∑ u ∈ S i, w u`. -/
@[simp, grind =] theorem weightedCoverage_singleton (w : U → ℝ) (S : Fin m → Finset U)
    (i : Fin m) : weightedCoverage w S {i} = ∑ u ∈ S i, w u := by simp [weightedCoverage]

/-- Under unit weights, `weightedCoverage` equals the cardinality of `coveredSet`. -/
@[simp, grind =] theorem weightedCoverage_one (S : Fin m → Finset U) (I : Finset (Fin m)) :
    weightedCoverage (fun _ ↦ 1) S I = ((coveredSet S I).card : ℝ) := by simp [weightedCoverage]

/-- Indicator-sum formula for `weightedCoverage` over a finite universe `[Fintype U]`. -/
theorem weightedCoverage_eq_sum_ite [Fintype U] (w : U → ℝ) (S : Fin m → Finset U)
    (I : Finset (Fin m)) :
    weightedCoverage w S I = ∑ u : U, if u ∈ coveredSet S I then w u else 0 := by
  rw [weightedCoverage, ← Finset.sum_filter]; congr 1; ext u; simp

/-- Marginal weighted coverage of `B` given `A`:
`weightedCoverage w S (A ∪ B) - weightedCoverage w S A` equals
`∑ u ∈ coveredSet S B \ coveredSet S A, w u`. -/
theorem weightedCoverage_union_sub_eq_sum_sdiff (w : U → ℝ) (S : Fin m → Finset U)
    (A B : Finset (Fin m)) :
    weightedCoverage w S (A ∪ B) - weightedCoverage w S A =
      ∑ u ∈ coveredSet S B \ coveredSet S A, w u := by
  rw [weightedCoverage, weightedCoverage, coveredSet_union,
    ← Finset.sum_sdiff (Finset.subset_union_left : coveredSet S A ⊆ _)]
  have h : (coveredSet S A ∪ coveredSet S B) \ coveredSet S A =
      coveredSet S B \ coveredSet S A := by ext u; simp
  rw [h]; ring

/-- When all element weights are nonnegative, `weightedCoverage w S I ≥ 0`. -/
theorem weightedCoverage_nonneg {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U)
    (I : Finset (Fin m)) : 0 ≤ weightedCoverage w S I := Finset.sum_nonneg fun u _ ↦ hw u

/-- When all element weights are nonnegative, `weightedCoverage w S` is monotone. -/
theorem weightedCoverage_mono {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U) :
    Monotone (weightedCoverage w S) :=
  fun _ _ hAB ↦ Finset.sum_le_sum_of_subset_of_nonneg (coveredSet_mono S hAB) fun u _ _ ↦ hw u

/-- **Submodularity of Weighted Set Coverage**: when `∀ u, 0 ≤ w u`, `weightedCoverage w S` is
submodular (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`). -/
theorem isSubmodular_weightedCoverage {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (weightedCoverage w S) :=
  Cslib.Algorithms.Lean.Submodular.isSubmodular_weightedCoverage S hw

/-- The frequency of an element `u : U` in `S`: the number of indices `i` with `u ∈ S i`. -/
@[expose] def elemFreq (S : Fin m → Finset U) (u : U) : ℕ :=
  (Finset.univ.filter fun i ↦ u ∈ S i).card

/-- Filter-cardinality characterization of `elemFreq`. -/
theorem elemFreq_eq_card_filter (S : Fin m → Finset U) (u : U) :
    elemFreq S u = (Finset.univ.filter fun i ↦ u ∈ S i).card := rfl

/-- Every element's frequency in `S : Fin m → Finset U` is at most `m`. -/
theorem elemFreq_le (S : Fin m → Finset U) (u : U) : elemFreq S u ≤ m := by
  simpa [elemFreq] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i ↦ u ∈ S i)

/-- An element has frequency zero iff it belongs to no set in `S`. -/
theorem elemFreq_eq_zero_iff {S : Fin m → Finset U} {u : U} :
    elemFreq S u = 0 ↔ ∀ i, u ∉ S i := by
  simp [elemFreq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- The optimal value of weighted Maximum `k`-Set Coverage: the maximum of `weightedCoverage w S I`
over `{I : Finset (Fin m) | I.card ≤ k}`. -/
noncomputable def maxCoverageOpt (w : U → ℝ) (S : Fin m → Finset U) (k : ℕ) : ℝ :=
  ((Finset.univ : Finset (Finset (Fin m))).filter fun I ↦ I.card ≤ k).sup'
    ⟨∅, by simp⟩ (weightedCoverage w S)

/-- Every subset `I` with `I.card ≤ k` has coverage at most `maxCoverageOpt w S k`. -/
theorem weightedCoverage_le_maxCoverageOpt (w : U → ℝ) (S : Fin m → Finset U) {k : ℕ}
    {I : Finset (Fin m)} (hI : I.card ≤ k) :
    weightedCoverage w S I ≤ maxCoverageOpt w S k := by
  rw [maxCoverageOpt]; exact Finset.le_sup' (weightedCoverage w S) (by simp [hI])

/-- Upper-bound characterization of `maxCoverageOpt w S k`. -/
theorem maxCoverageOpt_le_iff {w : U → ℝ} {S : Fin m → Finset U} {k : ℕ} {c : ℝ} :
    maxCoverageOpt w S k ≤ c ↔ ∀ I : Finset (Fin m), I.card ≤ k → weightedCoverage w S I ≤ c :=
  ⟨fun h _ hI ↦ (weightedCoverage_le_maxCoverageOpt w S hI).trans h, fun h ↦ by
    rw [maxCoverageOpt]; exact Finset.sup'_le _ _ fun I hI ↦ h I (Finset.mem_filter.mp hI).2⟩

/-- There exists a feasible subset `I` with `I.card ≤ k` attaining `maxCoverageOpt w S k`. -/
theorem exists_card_le_weightedCoverage_eq_maxCoverageOpt (w : U → ℝ) (S : Fin m → Finset U)
    (k : ℕ) :
    ∃ I : Finset (Fin m), I.card ≤ k ∧ weightedCoverage w S I = maxCoverageOpt w S k := by
  obtain ⟨I, hmem, heq⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Finset (Fin m))).filter fun I ↦ I.card ≤ k)
    ⟨∅, by simp⟩ (weightedCoverage w S)
  exact ⟨I, (Finset.mem_filter.mp hmem).2, heq.symm⟩

/-- `maxCoverageOpt w S k` is always nonnegative because `∅` has cardinality `0 ≤ k`. -/
theorem maxCoverageOpt_nonneg (w : U → ℝ) (S : Fin m → Finset U) (k : ℕ) :
    0 ≤ maxCoverageOpt w S k := by
  simpa using weightedCoverage_le_maxCoverageOpt w S (I := ∅) (Nat.zero_le k)

/-- At budget `k = 0`, `maxCoverageOpt w S 0 = 0`. -/
@[simp, grind =] theorem maxCoverageOpt_zero (w : U → ℝ) (S : Fin m → Finset U) :
    maxCoverageOpt w S 0 = 0 := by
  refine le_antisymm (maxCoverageOpt_le_iff.mpr fun I hI ↦ ?_) (maxCoverageOpt_nonneg w S 0)
  rcases Finset.card_eq_zero.mp (Nat.le_zero.mp hI) with rfl; simp

/-- `maxCoverageOpt w S` is monotone in the cardinality budget `k`. -/
theorem maxCoverageOpt_mono (w : U → ℝ) (S : Fin m → Finset U) : Monotone (maxCoverageOpt w S) :=
  fun _ _ hk ↦ maxCoverageOpt_le_iff.mpr fun _ hI ↦ weightedCoverage_le_maxCoverageOpt w S
    (hI.trans hk)

/-- When `m ≤ k` and `∀ u, 0 ≤ w u`, `maxCoverageOpt w S k` equals `weightedCoverage w S univ`. -/
theorem maxCoverageOpt_eq_univ_of_le {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U)
    {k : ℕ} (hmk : m ≤ k) : maxCoverageOpt w S k = weightedCoverage w S Finset.univ :=
  le_antisymm
    (maxCoverageOpt_le_iff.mpr fun I _ ↦ weightedCoverage_mono hw S (Finset.subset_univ I))
    (weightedCoverage_le_maxCoverageOpt w S (by simpa using hmk))

/-- **Exact-Cardinality Attainment**: when `∀ u, 0 ≤ w u` and `k ≤ m`, there exists `I` with
`I.card = k` attaining `weightedCoverage w S I = maxCoverageOpt w S k`. -/
theorem exists_card_eq_weightedCoverage_eq_maxCoverageOpt {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    (S : Fin m → Finset U) {k : ℕ} (hkm : k ≤ m) :
    ∃ I : Finset (Fin m), I.card = k ∧ weightedCoverage w S I = maxCoverageOpt w S k := by
  obtain ⟨I₀, hI₀_le, hI₀_eq⟩ := exists_card_le_weightedCoverage_eq_maxCoverageOpt w S k
  obtain ⟨I, hI₀I, hI_card⟩ := Finset.exists_superset_card_eq hI₀_le (by simpa using hkm)
  refine ⟨I, hI_card, le_antisymm (weightedCoverage_le_maxCoverageOpt w S hI_card.le) ?_⟩
  rw [← hI₀_eq]; exact weightedCoverage_mono hw S hI₀I

/-- **Exact-Cardinality Supremum Equality**: when `∀ u, 0 ≤ w u` and `k ≤ m`, `maxCoverageOpt w S k`
is the greatest value of `weightedCoverage w S I` over `{I : Finset (Fin m) | I.card = k}`. -/
theorem isGreatest_card_eq_maxCoverageOpt {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U)
    {k : ℕ} (hkm : k ≤ m) :
    IsGreatest (weightedCoverage w S '' {I : Finset (Fin m) | I.card = k})
      (maxCoverageOpt w S k) := by
  obtain ⟨I, hcard, heq⟩ := exists_card_eq_weightedCoverage_eq_maxCoverageOpt hw S hkm
  refine ⟨⟨I, hcard, heq⟩, ?_⟩
  rintro _ ⟨J, (hJ : J.card = k), rfl⟩; exact weightedCoverage_le_maxCoverageOpt w S hJ.le

/-- When `∀ u, 0 ≤ w u` and `k ≤ m`, `maxCoverageOpt w S k` equals `sup'` on `powersetCard k`. -/
theorem maxCoverageOpt_eq_sup'_powersetCard {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    (S : Fin m → Finset U) {k : ℕ} (hkm : k ≤ m) :
    maxCoverageOpt w S k =
      ((Finset.univ : Finset (Fin m)).powersetCard k).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hkm)) (weightedCoverage w S) := by
  apply le_antisymm
  · obtain ⟨I, hcard, heq⟩ := exists_card_eq_weightedCoverage_eq_maxCoverageOpt hw S hkm
    rw [← heq]
    exact Finset.le_sup' (weightedCoverage w S)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hcard⟩)
  · exact Finset.sup'_le _ _ fun I hI ↦
      weightedCoverage_le_maxCoverageOpt w S (Finset.mem_powersetCard.mp hI).2.le

/-! ### Deterministic lexicographic greedy algorithm and `(1 - (1 - 1/k)^k)` guarantee -/

/-- One deterministic greedy coverage step: if `Finset.univ \ I` is nonempty, adjoin the
smallest-index remaining set `j ∉ I` maximizing `weightedCoverage w S (insert j I)`; otherwise
return `I`. -/
noncomputable def greedyMaxCoverageStep (w : U → ℝ) (S : Fin m → Finset U)
    (I : Finset (Fin m)) : Finset (Fin m) :=
  if hR : (Finset.univ \ I).Nonempty then
    insert (((Finset.univ \ I).filter fun j ↦
      ∀ j' ∈ Finset.univ \ I,
        weightedCoverage w S (insert j' I) ≤ weightedCoverage w S (insert j I)).min'
          (by
            obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ \ I)
              (fun j ↦ weightedCoverage w S (insert j I)) hR
            exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax⟩⟩)) I
  else
    I

/-- When `Finset.univ \ I` is nonempty, `greedyMaxCoverageStep` inserts the unique smallest-index
maximizer `j ∉ I`. -/
theorem exists_mem_greedyMaxCoverageStep {w : U → ℝ} {S : Fin m → Finset U} {I : Finset (Fin m)}
    (hR : (Finset.univ \ I).Nonempty) :
    ∃ j ∈ Finset.univ \ I,
      greedyMaxCoverageStep w S I = insert j I ∧
      (∀ j' ∈ Finset.univ \ I,
        weightedCoverage w S (insert j' I) ≤ weightedCoverage w S (insert j I)) ∧
      (∀ j' ∈ Finset.univ \ I,
        (∀ j'' ∈ Finset.univ \ I,
          weightedCoverage w S (insert j'' I) ≤ weightedCoverage w S (insert j' I)) →
        j ≤ j') := by
  let M := (Finset.univ \ I).filter fun j ↦
    ∀ j' ∈ Finset.univ \ I,
      weightedCoverage w S (insert j' I) ≤ weightedCoverage w S (insert j I)
  have hM : M.Nonempty := by
    obtain ⟨j, hj, hmax⟩ :=
      Finset.exists_max_image (Finset.univ \ I) (fun j ↦ weightedCoverage w S (insert j I)) hR
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax⟩⟩
  let j := M.min' hM
  rcases Finset.mem_filter.mp (Finset.min'_mem M hM) with ⟨hjR, hjmax⟩
  refine ⟨j, hjR, by simp [greedyMaxCoverageStep, hR, M, j], hjmax, fun j' hj'R hj'max ↦ ?_⟩
  exact Finset.min'_le M j' (Finset.mem_filter.mpr ⟨hj'R, hj'max⟩)

/-- Every greedy step returns a superset of its input `I`. -/
theorem subset_greedyMaxCoverageStep (w : U → ℝ) (S : Fin m → Finset U) (I : Finset (Fin m)) :
    I ⊆ greedyMaxCoverageStep w S I := by
  by_cases hR : (Finset.univ \ I).Nonempty
  · obtain ⟨j, _, heq, _, _⟩ := exists_mem_greedyMaxCoverageStep (w := w) (S := S) hR
    rw [heq]; exact Finset.subset_insert j I
  · simp [greedyMaxCoverageStep, hR]

/-- Iterated deterministic greedy coverage sequence starting from `∅`. -/
noncomputable def greedyMaxCoverageSeq (w : U → ℝ) (S : Fin m → Finset U) : ℕ → Finset (Fin m)
  | 0 => ∅
  | i + 1 => greedyMaxCoverageStep w S (greedyMaxCoverageSeq w S i)

/-- At step `0`, the greedy sequence starts at `∅`. -/
@[simp, grind =] theorem greedyMaxCoverageSeq_zero (w : U → ℝ) (S : Fin m → Finset U) :
    greedyMaxCoverageSeq w S 0 = ∅ := by rfl

/-- Recursive unfolding of `greedyMaxCoverageSeq` at `i + 1`. -/
theorem greedyMaxCoverageSeq_succ (w : U → ℝ) (S : Fin m → Finset U) (i : ℕ) :
    greedyMaxCoverageSeq w S (i + 1) =
      greedyMaxCoverageStep w S (greedyMaxCoverageSeq w S i) := by rfl

/-- Deterministic greedy Maximum `k`-Set Coverage selector (`k` greedy iterations). -/
noncomputable def greedyMaxCoverage (w : U → ℝ) (S : Fin m → Finset U) (k : ℕ) : Finset (Fin m) :=
  greedyMaxCoverageSeq w S k

/-- At budget `k = 0`, `greedyMaxCoverage` returns `∅`. -/
@[simp, grind =] theorem greedyMaxCoverage_zero (w : U → ℝ) (S : Fin m → Finset U) :
    greedyMaxCoverage w S 0 = ∅ := by rfl

/-- `greedyMaxCoverageSeq w S` is monotone under subset inclusion. -/
theorem greedyMaxCoverageSeq_mono (w : U → ℝ) (S : Fin m → Finset U) :
    Monotone (greedyMaxCoverageSeq w S) :=
  monotone_nat_of_le_succ fun i ↦ subset_greedyMaxCoverageStep w S (greedyMaxCoverageSeq w S i)

/-- **Exact Output Cardinality**: `(greedyMaxCoverage w S k).card = min k m`. -/
@[simp, grind =] theorem card_greedyMaxCoverage (w : U → ℝ) (S : Fin m → Finset U) (k : ℕ) :
    (greedyMaxCoverage w S k).card = min k m := by
  rw [greedyMaxCoverage]
  induction k with
  | zero => simp
  | succ i ih =>
    rw [greedyMaxCoverageSeq_succ]
    by_cases him : i < m
    · have hcard_i : (greedyMaxCoverageSeq w S i).card = i := by omega
      have hR : (Finset.univ \ greedyMaxCoverageSeq w S i).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro hsub
        have heq : greedyMaxCoverageSeq w S i = Finset.univ :=
          Finset.eq_univ_of_forall fun x ↦ hsub (Finset.mem_univ x)
        have : m = i := by simpa [heq] using hcard_i
        omega
      obtain ⟨j, hjR, heq, _, _⟩ := exists_mem_greedyMaxCoverageStep (w := w) (S := S) hR
      rw [heq, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hjR).2, hcard_i]; omega
    · have hcard_i : (greedyMaxCoverageSeq w S i).card = m := by omega
      have heq_univ : greedyMaxCoverageSeq w S i = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard_i)
      have hR : ¬ (Finset.univ \ greedyMaxCoverageSeq w S i).Nonempty := by simp [heq_univ]
      simp only [greedyMaxCoverageStep, hR, ↓reduceDIte, hcard_i]; omega

/-- The greedy output always has cardinality at most `k`. -/
theorem card_greedyMaxCoverage_le (w : U → ℝ) (S : Fin m → Finset U) (k : ℕ) :
    (greedyMaxCoverage w S k).card ≤ k := by
  rw [card_greedyMaxCoverage]; exact Nat.min_le_left k m

/-- When `k ≤ m`, `greedyMaxCoverage w S k` selects an exact `k`-element subset. -/
theorem card_greedyMaxCoverage_of_le (w : U → ℝ) (S : Fin m → Finset U) {k : ℕ} (hkm : k ≤ m) :
    (greedyMaxCoverage w S k).card = k := by
  rw [card_greedyMaxCoverage, Nat.min_eq_left hkm]

private lemma greedy_gap_le_pow {P : ℝ} {A : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hstep : ∀ i < k, (1 : ℝ) / k * (P - ∑ j ∈ Finset.range i, A j) ≤ A i) :
    ∀ n ≤ k, P - ∑ j ∈ Finset.range n, A j ≤ (1 - (1 : ℝ) / k) ^ n * P := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hbase : 0 ≤ 1 - (1 : ℝ) / k := sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr hk)
    hk_pos.le)
  intro n
  induction n with
  | zero => intro _; simp
  | succ i ih =>
    intro hik
    have hi : i < k := by omega
    have hprev := ih (by omega)
    have hsi := hstep i hi
    rw [Finset.sum_range_succ, pow_succ']
    calc
      P - (∑ j ∈ Finset.range i, A j + A i) = (P - ∑ j ∈ Finset.range i, A j) - A i := by ring
      _ ≤ (1 - (1 : ℝ) / k) * (P - ∑ j ∈ Finset.range i, A j) := by linarith
      _ ≤ (1 - (1 : ℝ) / k) * ((1 - (1 : ℝ) / k) ^ i * P) :=
        mul_le_mul_of_nonneg_left hprev hbase
      _ = (1 - (1 : ℝ) / k) * (1 - (1 : ℝ) / k) ^ i * P := by ring

/-- **Greedy Maximum `k`-Set Coverage Guarantee**: for `∀ u, 0 ≤ w u` and `1 ≤ k`,
`coverageRatioNat k * maxCoverageOpt w S k ≤ weightedCoverage w S (greedyMaxCoverage w S k)`. -/
theorem coverageRatioNat_mul_maxCoverageOpt_le_greedyMaxCoverage {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    (S : Fin m → Finset U) {k : ℕ} (hk : 1 ≤ k) :
    coverageRatioNat k * maxCoverageOpt w S k ≤
      weightedCoverage w S (greedyMaxCoverage w S k) := by
  obtain ⟨Istar, hIstar_card, hIstar_opt⟩ :=
    exists_card_le_weightedCoverage_eq_maxCoverageOpt w S k
  let f := weightedCoverage w S
  have hsubmod := isSubmodular_weightedCoverage hw S
  have hmono := weightedCoverage_mono hw S
  let seq := greedyMaxCoverageSeq w S
  let A : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
  have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n, A j = f (seq n) := fun n ↦ by
    induction n with
    | zero => simp [f, seq]
    | succ j ih => rw [Finset.sum_range_succ, ih]; dsimp [A]; ring
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hstep : ∀ i < k, (1 : ℝ) / k * (maxCoverageOpt w S k - ∑ j ∈ Finset.range i, A j) ≤ A i := by
    intro i _
    rw [htel i, ← hIstar_opt]
    have hAi_nonneg : 0 ≤ A i :=
      sub_nonneg.mpr (hmono (subset_greedyMaxCoverageStep w S (seq i)))
    by_cases hsub : Istar ⊆ seq i
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hk_pos.le)
        (sub_nonpos.mpr (hmono hsub))).trans hAi_nonneg
    · have hD_ne : (Istar \ seq i).Nonempty := Finset.sdiff_nonempty.mpr hsub
      have hR_ne : (Finset.univ \ seq i).Nonempty :=
        hD_ne.mono (Finset.sdiff_subset_sdiff (Finset.subset_univ Istar) subset_rfl)
      obtain ⟨jstar, _, hj_eq, hj_max, _⟩ :=
        exists_mem_greedyMaxCoverageStep (w := w) (S := S) hR_ne
      let D := Istar \ seq i
      have hD_card : D.card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hIstar_card
      have hsub_gain := hsubmod.sub_le_sum_marginalGain_of_monotone hmono (seq i) Istar
      have h3 : ∑ j ∈ D, Cslib.Algorithms.Lean.Submodular.marginalGain f (seq i) j ≤
          (D.card : ℝ) * A i := by
        have hterm : ∀ j ∈ D, Cslib.Algorithms.Lean.Submodular.marginalGain f (seq i) j ≤ A i :=
          fun j hjD ↦ by
            have hjR : j ∈ Finset.univ \ seq i :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hjD).2⟩
            dsimp [A, seq, f, Cslib.Algorithms.Lean.Submodular.marginalGain]
            rw [greedyMaxCoverageSeq_succ, hj_eq]
            exact sub_le_sub_right (hj_max j hjR) _
        calc
          ∑ j ∈ D, Cslib.Algorithms.Lean.Submodular.marginalGain f (seq i) j ≤ ∑ _j ∈ D, A i :=
            Finset.sum_le_sum hterm
          _ = (D.card : ℝ) * A i := by rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : (D.card : ℝ) * A i ≤ (k : ℝ) * A i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hD_card) hAi_nonneg
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk_pos]
      linarith
  have hgap := greedy_gap_le_pow hk hstep k le_rfl
  rw [htel k] at hgap
  rw [coverageRatioNat, greedyMaxCoverage]
  linarith

/-- Exponential `(1 - exp (-1))` greedy approximation corollary for Maximum `k`-Set Coverage. -/
theorem one_sub_exp_neg_one_mul_maxCoverageOpt_le_greedyMaxCoverage {w : U → ℝ}
    (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U) {k : ℕ} (hk : 1 ≤ k) :
    (1 - Real.exp (-1)) * maxCoverageOpt w S k ≤
      weightedCoverage w S (greedyMaxCoverage w S k) :=
  (mul_le_mul_of_nonneg_right (one_sub_exp_neg_one_le_coverageRatioNat hk)
    (maxCoverageOpt_nonneg w S k)).trans
      (coverageRatioNat_mul_maxCoverageOpt_le_greedyMaxCoverage hw S hk)

end WeightedCoverage

/-! ### Explicit tightness example at `m = 3, k = 2` achieving exact `3 / 4` -/

section TightnessExample

/-- Canonical 3-set family on `Fin 4` illustrating tightness of greedy 2-set coverage at `3 / 4`:
`S 0 = {0, 1}`, `S 1 = {0, 2}`, `S 2 = {1, 3}`. -/
@[expose] def tightMaxCoverageFamily : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {1, 3}

/-- On `tightMaxCoverageFamily` with unit weights and `k = 2`, `maxCoverageOpt = 4` whereas
`greedyMaxCoverage` selects `{0, 1}` of coverage `3 = (3 / 4) * 4`. -/
theorem tightMaxCoverageFamily_greedy_eq_three_quarters :
    maxCoverageOpt (fun _ : Fin 4 ↦ (1 : ℝ)) tightMaxCoverageFamily 2 = 4 ∧
      greedyMaxCoverage (fun _ : Fin 4 ↦ (1 : ℝ)) tightMaxCoverageFamily 2 = {0, 1} ∧
      weightedCoverage (fun _ : Fin 4 ↦ (1 : ℝ)) tightMaxCoverageFamily
          (greedyMaxCoverage (fun _ : Fin 4 ↦ (1 : ℝ)) tightMaxCoverageFamily 2) =
        coverageRatioNat 2 *
          maxCoverageOpt (fun _ : Fin 4 ↦ (1 : ℝ)) tightMaxCoverageFamily 2 := by
  let w : Fin 4 → ℝ := fun _ ↦ 1
  have hcov_12 : weightedCoverage w tightMaxCoverageFamily ({1, 2} : Finset (Fin 3)) = 4 := by
    rw [weightedCoverage_one]
    exact_mod_cast (by decide :
      (coveredSet tightMaxCoverageFamily ({1, 2} : Finset (Fin 3))).card = 4)
  have hopt : maxCoverageOpt w tightMaxCoverageFamily 2 = 4 := by
    refine le_antisymm (maxCoverageOpt_le_iff.mpr fun I _ ↦ ?_) ?_
    · rw [weightedCoverage_one]
      exact_mod_cast (Finset.card_le_univ (coveredSet tightMaxCoverageFamily I))
    · rw [← hcov_12]; exact weightedCoverage_le_maxCoverageOpt w tightMaxCoverageFamily (by decide)
  have hstep0 : ∀ j : Fin 3, weightedCoverage w tightMaxCoverageFamily {j} = 2 := fun j ↦ by
    fin_cases j <;>
      · rw [weightedCoverage_one]
        exact_mod_cast (by decide : (coveredSet tightMaxCoverageFamily _).card = 2)
  have hseq1 : greedyMaxCoverageSeq w tightMaxCoverageFamily 1 = {0} := by
    rw [greedyMaxCoverageSeq_succ, greedyMaxCoverageSeq_zero]
    obtain ⟨j, _, heq, _, hjmin⟩ := exists_mem_greedyMaxCoverageStep (w := w)
      (S := tightMaxCoverageFamily) (I := ∅) ⟨0, by decide⟩
    have hj_eq : j = 0 := le_antisymm (hjmin 0 (by decide) fun _ _ ↦ by simp [hstep0])
      (Fin.zero_le j)
    simpa [hj_eq] using heq
  have hstep1 : ∀ j ∈ (Finset.univ \ ({0} : Finset (Fin 3))),
      weightedCoverage w tightMaxCoverageFamily (insert j ({0} : Finset (Fin 3))) = 3 := by
    intro j hj
    fin_cases j
    · simp at hj
    · rw [weightedCoverage_one]
      exact_mod_cast (by decide :
        (coveredSet tightMaxCoverageFamily (insert (1 : Fin 3) {0})).card = 3)
    · rw [weightedCoverage_one]
      exact_mod_cast (by decide :
        (coveredSet tightMaxCoverageFamily (insert (2 : Fin 3) {0})).card = 3)
  have hseq2 : greedyMaxCoverage w tightMaxCoverageFamily 2 = {0, 1} := by
    rw [greedyMaxCoverage, greedyMaxCoverageSeq_succ, hseq1]
    obtain ⟨j, hjR, heq, _, hjmin⟩ := exists_mem_greedyMaxCoverageStep (w := w)
      (S := tightMaxCoverageFamily) (I := {0}) ⟨1, by decide⟩
    have hj1 : j ≤ 1 := hjmin 1 (by decide) fun j'' hj'' ↦ by
      rw [hstep1 j'' hj'', hstep1 1 (by decide)]
    have hj_ne0 : j ≠ 0 := by simpa using (Finset.mem_sdiff.mp hjR).2
    have hj_eq : j = 1 := by omega
    rw [heq, hj_eq]; decide
  have hcov_01 : weightedCoverage w tightMaxCoverageFamily ({0, 1} : Finset (Fin 3)) = 3 := by
    rw [weightedCoverage_one]
    exact_mod_cast (by decide :
      (coveredSet tightMaxCoverageFamily ({0, 1} : Finset (Fin 3))).card = 3)
  refine ⟨hopt, hseq2, ?_⟩
  rw [hseq2, hcov_01, hopt, coverageRatioNat_two]; norm_num

example :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nontrivial U)
      (w : U → ℝ) (S : Fin 3 → Finset U),
      (∀ u, 0 < w u) ∧ 0 < maxCoverageOpt w S 2 ∧
      weightedCoverage w S (greedyMaxCoverage w S 2) =
        coverageRatioNat 2 * maxCoverageOpt w S 2 := by
  refine ⟨Fin 4, inferInstance, inferInstance, inferInstance, fun _ ↦ 1, tightMaxCoverageFamily,
    fun _ ↦ zero_lt_one, ?_, tightMaxCoverageFamily_greedy_eq_three_quarters.2.2⟩
  rw [tightMaxCoverageFamily_greedy_eq_three_quarters.1]; norm_num

end TightnessExample

end PaperLib.Optimization
