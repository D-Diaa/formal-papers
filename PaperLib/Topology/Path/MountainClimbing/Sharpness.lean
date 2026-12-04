module

public import PaperLib.Topology.Path.MountainClimbing.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Finset.Sort

/-!
# Mountain Climbing Multi-Bump Profiles and Sharpness Counterexamples
(`PaperLib.Topology.Path.MountainClimbing.Sharpness`)

This module provides positive and negative witnesses for `IsPiecewiseStrictMonoOn`
(`flatShelfMountain`, `exists_isPiecewiseStrictMonoOn_and_not`), concrete non-unimodal multi-bump
and real-analytic mountain climbing witnesses (`multiBumpMountain`,
`exists_multi_bump_mountain_climbing_strict`, `exists_analytic_mountain_climbing_strict`), and a
sharpness counterexample (`twoEqualSummits`, `exists_two_equal_summits_obstruction`) showing that
the strict summit inequality on the opposing flank in `exists_mountain_climbing_peak` cannot be
weakened.

## Main declarations

- `flatShelfMountain`, `flatShelfMountain_def`, `flatShelfMountain_eq_one`,
  `not_isPiecewiseStrictMonoOn_of_const_on`, `exists_isPiecewiseStrictMonoOn_and_not`
- `multiBumpMountain`, `multiBumpMountain_def`, `multiBumpMountain_apply_le_one`,
  `multiBumpMountain_apply_one_two`, `multiBumpMountain_apply_two_three`,
  `multiBumpMountain_apply_gt_three`, `exists_multi_bump_mountain_climbing_strict`
- `exists_analytic_mountain_climbing_strict`
- `twoEqualSummits`, `twoEqualSummits_def`, `twoEqualSummits_apply_le_one`,
  `twoEqualSummits_apply_one_two`, `twoEqualSummits_apply_two_three`,
  `twoEqualSummits_apply_gt_three`,
  `exists_two_equal_summits_obstruction`
-/

@[expose] public section

open Set
/-! ### 4. Nontrivial Witnesses and Hypothesis-Sharpness Counterexamples -/

namespace MountainClimbing

/-- Concrete continuous flat-shelf function on `[0, 3]` (`x ↦ min x 1 + max (x - 2) 0`), which
is constantly `1` on `[1, 2]` and therefore fails `IsPiecewiseStrictMonoOn` on `[0, 3]`. -/
def flatShelfMountain (x : ℝ) : ℝ :=
  min x 1 + max (x - 2) 0

theorem flatShelfMountain_def (x : ℝ) :
    flatShelfMountain x = min x 1 + max (x - 2) 0 := rfl

@[simp, grind =]
theorem flatShelfMountain_eq_one {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    flatShelfMountain x = 1 := by
  rw [flatShelfMountain_def, min_eq_right hx1, max_eq_right (by linarith)]
  ring

/-- Non-vacuity and non-tautology witnesses for `IsPiecewiseStrictMonoOn`: `id` is piecewise
strictly monotone on `[0, 1]`, while `flatShelfMountain` is continuous on `[0, 3]` yet fails
`IsPiecewiseStrictMonoOn` because it is constant on `[1, 2]`. -/
theorem exists_isPiecewiseStrictMonoOn_and_not :
    (∃ f : ℝ → ℝ, IsPiecewiseStrictMonoOn f 0 1) ∧
      (∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 3) ∧ ¬ IsPiecewiseStrictMonoOn g 0 3) := by
  refine ⟨⟨id, strictMono_id.strictMonoOn (Icc 0 1) |>.isPiecewiseStrictMonoOn zero_lt_one
    continuous_id.continuousOn⟩, ⟨flatShelfMountain, ?_, ?_⟩⟩
  · exact (continuous_id.min continuous_const).add
      ((continuous_id.sub continuous_const).max continuous_const) |>.continuousOn
  · rintro ⟨_, _, n, hn, t, ht0, htn, ht, hpiece⟩
    let S : Finset ℝ := insert 1 (insert 2 ((Finset.univ.image t).filter fun x ↦ 1 ≤ x ∧ x ≤ 2))
    have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_self _ _
    have h2S : (2 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hSsub : (S : Set ℝ) ⊆ Icc 1 2 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl, by norm_num⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨by norm_num, le_rfl⟩
        · exact (Finset.mem_filter.mp hx).2
    have h2card : 2 ≤ S.card := by
      have hp : ({1, 2} : Finset ℝ) ⊆ S := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h1S
        · exact Finset.mem_singleton.mp hx ▸ h2S
      exact (Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2)).symm ▸ Finset.card_le_card hp
    set k := S.card - 1
    have hk_pos : 0 < k := by omega
    have hk_eq : S.card = k + 1 := by omega
    let e := S.orderEmbOfFin hk_eq
    have he0_lt : e 0 < e ⟨1, by omega⟩ := e.strictMono (Fin.mk_lt_mk.mpr zero_lt_one)
    have h0mem := hSsub (Finset.orderEmbOfFin_mem S hk_eq 0)
    have h1mem := hSsub (Finset.orderEmbOfFin_mem S hk_eq ⟨1, by omega⟩)
    obtain ⟨i, hi⟩ := IsPiecewiseStrictMonoOn.Icc_subset_piece_of_no_interior hn ht0 htn ht
      (by linarith [h0mem.1]) he0_lt (by linarith [h1mem.2]) fun j hj ↦ by
      have hjS : t j ∈ S := Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          h0mem.1.trans hj.1.le, hj.2.le.trans h1mem.2⟩
      have hjr : t j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S hk_eq]; exact hjS
      rcases hjr with ⟨q, hq⟩
      have hq1 : (0 : ℕ) < (q : ℕ) := e.strictMono.lt_iff_lt.mp (hq ▸ hj.1)
      have hq2 : (q : ℕ) < 1 := e.strictMono.lt_iff_lt.mp (hq ▸ hj.2)
      omega
    have h0_eq : flatShelfMountain (e 0) = 1 := flatShelfMountain_eq_one h0mem.1 h0mem.2
    have h1_eq : flatShelfMountain (e ⟨1, by omega⟩) = 1 := flatShelfMountain_eq_one h1mem.1 h1mem.2
    rcases hpiece i with hm | ha
    · have := hm (hi (left_mem_Icc.mpr he0_lt.le)) (hi (right_mem_Icc.mpr he0_lt.le)) he0_lt
      linarith
    · have := ha (hi (left_mem_Icc.mpr he0_lt.le)) (hi (right_mem_Icc.mpr he0_lt.le)) he0_lt
      linarith

/-- Concrete non-unimodal multi-bump piecewise affine mountain profile on `[0, 4]` with
intermediate peak `1` at `x = 1`, valley `1/2` at `x = 2`, global summit `2` at `x = 3`, and
base `0` at `x = 0` and `x = 4`. -/
noncomputable def multiBumpMountain (x : ℝ) : ℝ :=
  if x ≤ 1 then x
  else if x ≤ 2 then 3 / 2 - x / 2
  else if x ≤ 3 then 3 * x / 2 - 5 / 2
  else 8 - 2 * x

theorem multiBumpMountain_def (x : ℝ) :
    multiBumpMountain x =
      if x ≤ 1 then x
      else if x ≤ 2 then 3 / 2 - x / 2
      else if x ≤ 3 then 3 * x / 2 - 5 / 2
      else 8 - 2 * x :=
  rfl

@[simp, grind =]
theorem multiBumpMountain_apply_le_one {x : ℝ} (hx : x ≤ 1) : multiBumpMountain x = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =]
theorem multiBumpMountain_apply_one_two {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) :
    multiBumpMountain x = 3 / 2 - x / 2 := by
  rw [multiBumpMountain_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hx1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx2 h)]

@[simp, grind =]
theorem multiBumpMountain_apply_two_three {x : ℝ} (hx2 : 2 < x) (hx3 : x ≤ 3) :
    multiBumpMountain x = 3 * x / 2 - 5 / 2 := by
  rw [multiBumpMountain_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt (by linarith))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hx2)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx3 h)]

@[simp, grind =]
theorem multiBumpMountain_apply_gt_three {x : ℝ} (hx3 : 3 < x) :
    multiBumpMountain x = 8 - 2 * x := by
  rw [multiBumpMountain_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt (by linarith))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt (by linarith))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hx3))]

private lemma isPiecewiseStrictMonoOn_multiBumpMountain :
    IsPiecewiseStrictMonoOn multiBumpMountain 0 4 := by
  have h01 : IsPiecewiseStrictMonoOn multiBumpMountain 0 1 := by
    refine (StrictMonoOn.isPiecewiseStrictMonoOn ?_ zero_lt_one ?_)
    · intro x hx y hy hxy
      simpa [hx.2, hy.2] using hxy
    · refine continuousOn_id.congr fun x hx ↦ ?_
      simp [hx.2]
  have h12 : IsPiecewiseStrictMonoOn multiBumpMountain 1 2 := by
    refine (StrictAntiOn.isPiecewiseStrictMonoOn ?_ (by norm_num) ?_)
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hx.1 with rfl | hx1
      · rw [multiBumpMountain_apply_le_one le_rfl, multiBumpMountain_apply_one_two hxy hy.2]
        linarith
      · rw [multiBumpMountain_apply_one_two hx1 hx.2,
          multiBumpMountain_apply_one_two (hx1.trans hxy) hy.2]
        linarith
    · refine (continuousOn_const.sub (continuousOn_id.div_const 2) :
        ContinuousOn (fun x : ℝ ↦ (3 / 2 : ℝ) - x / 2) (Icc 1 2)).congr fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hx1
      · norm_num
      · simp [hx1, hx.2]
  have h23 : IsPiecewiseStrictMonoOn multiBumpMountain 2 3 := by
    refine (StrictMonoOn.isPiecewiseStrictMonoOn ?_ (by norm_num) ?_)
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hx.1 with rfl | hx2
      · rw [multiBumpMountain_apply_one_two (by norm_num) le_rfl,
          multiBumpMountain_apply_two_three hxy hy.2]
        linarith
      · rw [multiBumpMountain_apply_two_three hx2 hx.2,
          multiBumpMountain_apply_two_three (hx2.trans hxy) hy.2]
        linarith
    · refine ((((continuousOn_const.mul continuousOn_id).div_const 2).sub continuousOn_const :
          ContinuousOn (fun x : ℝ ↦ (3 : ℝ) * x / 2 - 5 / 2) (Icc 2 3))).congr fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hx2
      · norm_num
      · simp [hx2, hx.2]
  have h34 : IsPiecewiseStrictMonoOn multiBumpMountain 3 4 := by
    refine (StrictAntiOn.isPiecewiseStrictMonoOn ?_ (by norm_num) ?_)
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hx.1 with rfl | hx3
      · rw [multiBumpMountain_apply_two_three (by norm_num) le_rfl,
          multiBumpMountain_apply_gt_three hxy]
        linarith
      · rw [multiBumpMountain_apply_gt_three hx3,
          multiBumpMountain_apply_gt_three (hx3.trans hxy)]
        linarith
    · refine ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id) :
          ContinuousOn (fun x : ℝ ↦ (8 : ℝ) - 2 * x) (Icc 3 4))).congr fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hx3
      · norm_num
      · simp [hx3]
  exact ((h01.trans h12).trans h23).trans h34

/-- Concrete non-unimodal multi-bump mountain climbing witness: `multiBumpMountain` is not
monotone on `[0, 3]` (since `multiBumpMountain 2 = 1/2 < 1 = multiBumpMountain 1`) yet admits
strict-interior equal-altitude climbing paths meeting at the unique summit `x = 3`. -/
theorem exists_multi_bump_mountain_climbing_strict :
    multiBumpMountain 2 < multiBumpMountain 1 ∧
      ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
        γ₁ 0 = 0 ∧ γ₂ 0 = 4 ∧ γ₁ 1 = 3 ∧ γ₂ 1 = 3 ∧
        (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioo 0 3 ∧ γ₂ s ∈ Ioo 3 4) ∧
        (∀ s ∈ Icc 0 1, multiBumpMountain (γ₁ s) = multiBumpMountain (γ₂ s)) := by
  have hnonmono : multiBumpMountain 2 < multiBumpMountain 1 := by norm_num [multiBumpMountain]
  refine ⟨hnonmono, exists_mountain_climbing_peak_strict isPiecewiseStrictMonoOn_multiBumpMountain
    (by norm_num : (3 : ℝ) ∈ Ioo 0 4) (by norm_num [multiBumpMountain]) ?_ ?_ ?_⟩
  · intro x hx
    have h0 : multiBumpMountain 0 = 0 := by norm_num [multiBumpMountain]
    have h3 : multiBumpMountain 3 = 2 := by norm_num [multiBumpMountain]
    rw [h0, h3]
    by_cases hx1 : x ≤ 1
    · rw [multiBumpMountain_apply_le_one hx1]; exact ⟨hx.1, by linarith⟩
    · push Not at hx1
      by_cases hx2 : x ≤ 2
      · rw [multiBumpMountain_apply_one_two hx1 hx2]; exact ⟨by linarith, by linarith⟩
      · push Not at hx2
        by_cases hx3 : x ≤ 3
        · rw [multiBumpMountain_apply_two_three hx2 hx3]; exact ⟨by linarith, by linarith⟩
        · push Not at hx3
          rw [multiBumpMountain_apply_gt_three hx3]; exact ⟨by linarith [hx.2], by linarith⟩
  · intro x hx
    have h3 : multiBumpMountain 3 = 2 := by norm_num [multiBumpMountain]
    rw [h3]
    by_cases hx1 : x ≤ 1
    · rw [multiBumpMountain_apply_le_one hx1]; linarith
    · push Not at hx1
      by_cases hx2 : x ≤ 2
      · rw [multiBumpMountain_apply_one_two hx1 hx2]; linarith
      · push Not at hx2
        rw [multiBumpMountain_apply_two_three hx2 hx.2.le]; linarith [hx.2]
  · intro x hx
    have h3 : multiBumpMountain 3 = 2 := by norm_num [multiBumpMountain]
    rw [h3, multiBumpMountain_apply_gt_three hx.1]
    linarith [hx.1]

/-- Real-analytic mountain climbing witness on `[-1, 1]`: `x ↦ 1 - x ^ 2` satisfies all
hypotheses of `exists_mountain_climbing_peak_strict_of_analyticOnNhd` with summit `0`. -/
theorem exists_analytic_mountain_climbing_strict :
    ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = -1 ∧ γ₂ 0 = 1 ∧ γ₁ 1 = 0 ∧ γ₂ 1 = 0 ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioo (-1) 0 ∧ γ₂ s ∈ Ioo 0 1) ∧
      (∀ s ∈ Icc 0 1, (1 - (γ₁ s) ^ 2 : ℝ) = 1 - (γ₂ s) ^ 2) := by
  have han : AnalyticOnNhd ℝ (fun x : ℝ ↦ (1 : ℝ) - x ^ 2) univ :=
    analyticOnNhd_const (𝕜 := ℝ) (v := (1 : ℝ)) |>.sub (analyticOnNhd_id.pow 2)
  refine exists_mountain_climbing_peak_strict_of_analyticOnNhd han isPreconnected_univ
    (subset_univ _) (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) (by norm_num) ?_ ?_ ?_
  · intro x hx
    have hxsq : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have hxsq0 : 0 ≤ x ^ 2 := sq_nonneg x
    constructor <;> linarith
  · intro x hx
    have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx.2.ne
    linarith
  · intro x hx
    have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx.1.ne'
    linarith

/-- Concrete two-equal-summits profile on `[0, 4]` (`(0,0) → (1,1) → (2,1/2) → (3,1) → (4,0)`):
satisfies all hypotheses of `exists_mountain_climbing_peak` at `x_M = 3` except the strict
left-flank inequality (`twoEqualSummits 1 = 1 = twoEqualSummits 3`), forcing any equal-altitude
climbing path from `0` and `4` to `3` to leave `(3, 4)` at the intermediate summit. -/
noncomputable def twoEqualSummits (x : ℝ) : ℝ :=
  if x ≤ 1 then x
  else if x ≤ 2 then 3 / 2 - x / 2
  else if x ≤ 3 then x / 2 - 1 / 2
  else 4 - x

theorem twoEqualSummits_def (x : ℝ) :
    twoEqualSummits x =
      if x ≤ 1 then x
      else if x ≤ 2 then 3 / 2 - x / 2
      else if x ≤ 3 then x / 2 - 1 / 2
      else 4 - x :=
  rfl

@[simp, grind =]
theorem twoEqualSummits_apply_le_one {x : ℝ} (hx : x ≤ 1) : twoEqualSummits x = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =]
theorem twoEqualSummits_apply_one_two {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) :
    twoEqualSummits x = 3 / 2 - x / 2 := by
  rw [twoEqualSummits_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hx1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx2 h)]

@[simp, grind =]
theorem twoEqualSummits_apply_two_three {x : ℝ} (hx2 : 2 < x) (hx3 : x ≤ 3) :
    twoEqualSummits x = x / 2 - 1 / 2 := by
  rw [twoEqualSummits_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt (by linarith))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hx2)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx3 h)]

@[simp, grind =]
theorem twoEqualSummits_apply_gt_three {x : ℝ} (hx3 : 3 < x) :
    twoEqualSummits x = 4 - x := by
  rw [twoEqualSummits_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt (by linarith))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt (by linarith))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hx3))]

private lemma isPiecewiseStrictMonoOn_twoEqualSummits :
    IsPiecewiseStrictMonoOn twoEqualSummits 0 4 := by
  have h01 : IsPiecewiseStrictMonoOn twoEqualSummits 0 1 := by
    refine (StrictMonoOn.isPiecewiseStrictMonoOn ?_ zero_lt_one ?_)
    · intro x hx y hy hxy
      simpa [hx.2, hy.2] using hxy
    · refine continuousOn_id.congr fun x hx ↦ ?_
      simp [hx.2]
  have h12 : IsPiecewiseStrictMonoOn twoEqualSummits 1 2 := by
    refine (StrictAntiOn.isPiecewiseStrictMonoOn ?_ (by norm_num) ?_)
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hx.1 with rfl | hx1
      · rw [twoEqualSummits_apply_le_one le_rfl, twoEqualSummits_apply_one_two hxy hy.2]
        linarith
      · rw [twoEqualSummits_apply_one_two hx1 hx.2,
          twoEqualSummits_apply_one_two (hx1.trans hxy) hy.2]
        linarith
    · refine (continuousOn_const.sub (continuousOn_id.div_const 2) :
        ContinuousOn (fun x : ℝ ↦ (3 / 2 : ℝ) - x / 2) (Icc 1 2)).congr fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hx1
      · norm_num
      · simp [hx1, hx.2]
  have h23 : IsPiecewiseStrictMonoOn twoEqualSummits 2 3 := by
    refine (StrictMonoOn.isPiecewiseStrictMonoOn ?_ (by norm_num) ?_)
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hx.1 with rfl | hx2
      · rw [twoEqualSummits_apply_one_two (by norm_num) le_rfl,
          twoEqualSummits_apply_two_three hxy hy.2]
        linarith
      · rw [twoEqualSummits_apply_two_three hx2 hx.2,
          twoEqualSummits_apply_two_three (hx2.trans hxy) hy.2]
        linarith
    · refine (((continuousOn_id.div_const 2).sub continuousOn_const :
          ContinuousOn (fun x : ℝ ↦ x / 2 - 1 / 2) (Icc 2 3))).congr fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hx2
      · norm_num
      · simp [hx2, hx.2]
  have h34 : IsPiecewiseStrictMonoOn twoEqualSummits 3 4 := by
    refine (StrictAntiOn.isPiecewiseStrictMonoOn ?_ (by norm_num) ?_)
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hx.1 with rfl | hx3
      · rw [twoEqualSummits_apply_two_three (by norm_num) le_rfl,
          twoEqualSummits_apply_gt_three hxy]
        linarith
      · rw [twoEqualSummits_apply_gt_three hx3,
          twoEqualSummits_apply_gt_three (hx3.trans hxy)]
        linarith
    · refine ((continuousOn_const.sub continuousOn_id :
          ContinuousOn (fun x : ℝ ↦ (4 : ℝ) - x) (Icc 3 4))).congr fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hx3
      · norm_num
      · simp [hx3]
  exact ((h01.trans h12).trans h23).trans h34

/-- **Sharpness Counterexample (Two Equal Summits)**: `twoEqualSummits` satisfies every
hypothesis of `exists_mountain_climbing_peak` at `x_M = 3` except the strict left-flank inequality
(`twoEqualSummits 1 = 1 = twoEqualSummits 3`), and no continuous equal-altitude paths from `0` and
`4` to `3` can keep the second climber in `(3, 4)` for all `s ∈ (0, 1)`. -/
theorem exists_two_equal_summits_obstruction :
    IsPiecewiseStrictMonoOn twoEqualSummits 0 4 ∧
      (3 : ℝ) ∈ Ioo 0 4 ∧
      twoEqualSummits 0 = twoEqualSummits 4 ∧
      (∀ x ∈ Ioo (0 : ℝ) 4, twoEqualSummits 0 < twoEqualSummits x ∧
        twoEqualSummits x ≤ twoEqualSummits 3) ∧
      twoEqualSummits 1 = twoEqualSummits 3 ∧
      ¬ ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
        γ₁ 0 = 0 ∧ γ₂ 0 = 4 ∧ γ₁ 1 = 3 ∧ γ₂ 1 = 3 ∧
        (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioc 0 3 ∧ γ₂ s ∈ Ioo 3 4) ∧
        (∀ s ∈ Icc 0 1, twoEqualSummits (γ₁ s) = twoEqualSummits (γ₂ s)) := by
  refine ⟨isPiecewiseStrictMonoOn_twoEqualSummits, by norm_num, by norm_num [twoEqualSummits],
    ?_, by norm_num [twoEqualSummits], ?_⟩
  · intro x hx
    have h0 : twoEqualSummits 0 = 0 := by norm_num [twoEqualSummits]
    have h3 : twoEqualSummits 3 = 1 := by norm_num [twoEqualSummits]
    rw [h0, h3]
    by_cases hx1 : x ≤ 1
    · rw [twoEqualSummits_apply_le_one hx1]; exact ⟨hx.1, hx1⟩
    · push Not at hx1
      by_cases hx2 : x ≤ 2
      · rw [twoEqualSummits_apply_one_two hx1 hx2]; exact ⟨by linarith, by linarith⟩
      · push Not at hx2
        by_cases hx3 : x ≤ 3
        · rw [twoEqualSummits_apply_two_three hx2 hx3]; exact ⟨by linarith, by linarith⟩
        · push Not at hx3
          rw [twoEqualSummits_apply_gt_three hx3]; exact ⟨by linarith [hx.2], by linarith⟩
  · rintro ⟨γ₁, γ₂, hc₁, _, hγ₁0, _, hγ₁1, _, hmem, heq⟩
    have h1_mem : (1 : ℝ) ∈ Icc (γ₁ 0) (γ₁ 1) := by rw [hγ₁0, hγ₁1]; norm_num
    obtain ⟨s₀, hs₀_icc, hs₀_eq⟩ := intermediate_value_Icc zero_le_one hc₁ h1_mem
    have hs₀_ne0 : s₀ ≠ 0 := by rintro rfl; linarith [hγ₁0, hs₀_eq]
    have hs₀_ne1 : s₀ ≠ 1 := by rintro rfl; linarith [hγ₁1, hs₀_eq]
    have hs₀_ioo : s₀ ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hs₀_icc.1 hs₀_ne0.symm,
      lt_of_le_of_ne hs₀_icc.2 hs₀_ne1⟩
    have hγ₂_mem := (hmem s₀ hs₀_ioo).2
    have heq_s₀ := heq s₀ hs₀_icc
    rw [hs₀_eq, twoEqualSummits_apply_le_one le_rfl,
      twoEqualSummits_apply_gt_three hγ₂_mem.1] at heq_s₀
    linarith [hγ₂_mem.1]

end MountainClimbing

end
