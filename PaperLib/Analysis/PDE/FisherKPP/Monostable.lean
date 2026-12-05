/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave

import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Weak Fisher--KPP and Compact Monostable Reaction Nonlinearities

This module extends the Fisher--KPP reaction-diffusion theory from `IsFisherKPP` (which requires
monotonicity of `s ↦ f s / s`) to the strictly broader classes of weak Fisher--KPP nonlinearities
`IsWeakFisherKPP` (`f s / s ≤ kppDerivZero f` on `(0, 1]`) and compact monostable nonlinearities
`IsCompactMonostable` (`0 < kppDerivZero f` on `C¹([0, 1])` with `f 0 = f 1 = 0` and `f > 0` on
`(0, 1)`), proved under standard Lean axioms.

For general positive reactions on `(0, 1)`, any traveling front `IsTravelingFront f c φ` has
strictly negative derivative and strictly positive speed `c > 0`; under `IsCompactMonostable f`,
every traveling front satisfies the universal speed lower bound `kppMinimalSpeed f ≤ c` via an
`arctan` Riccati comparison argument. Using parameterized planar autonomous shooting on the
invariant wedge `0 < v ≤ (c / 2) u` for any secant upper bound `∀ s ∈ (0, 1], f s / s ≤ M`
(`M > 0`), we prove existence of a front at speed `c = 2 √M` normalized by `φ 0 = 1 / 2`. This
recovers the minimal-speed front `weakKppFront f` (unique up to translation) for every
`IsWeakFisherKPP f` and yields traveling fronts at some speed `c ≥ kppMinimalSpeed f` for every
`IsCompactMonostable f`. Benchmark polynomial separation witnesses strictly distinguish
`IsFisherKPP ⊊ IsWeakFisherKPP ⊊ IsCompactMonostable` and exclude superlinear reactions.

## Main declarations

* `PDE.IsWeakFisherKPP`: weak Fisher--KPP reaction condition on `C¹([0, 1])`.
* `PDE.IsCompactMonostable`: compact monostable reaction condition (`0 < kppDerivZero f`).
* `PDE.isWeakFisherKPP_of_isFisherKPP`, `PDE.IsWeakFisherKPP.isCompactMonostable`:
  hierarchy inclusions into weak Fisher--KPP and compact monostable reactions.
* `PDE.IsCompactMonostable.exists_lipschitzWith_kppExt`,
  `PDE.IsCompactMonostable.exists_div_le`: global Lipschitz regularity and secant upper
  bounds for compact monostable reactions.
* `PDE.deriv_neg_of_isTravelingFront_of_pos_on_Ioo`: strict negativity of the derivative for
  traveling fronts of positive reactions on `(0, 1)`.
* `PDE.pos_speed_of_isTravelingFront`: unconditional positivity `0 < c` of any traveling
  front speed for positive reactions on `(0, 1)`.
* `PDE.minimalSpeed_le_of_isTravelingFront`: lower bound `kppMinimalSpeed f ≤ c` for every
  traveling front of a compact monostable reaction.
* `PDE.exists_isTravelingFront_of_div_le`: shooting existence of a traveling front of speed
  `2 * √M` normalized by `φ 0 = 1 / 2` under `∀ s ∈ (0, 1], f s / s ≤ M`.
* `PDE.exists_isTravelingFront_minimalSpeed_of_isWeakFisherKPP`,
  `PDE.weakKppFront`, `PDE.eq_shift_of_isTravelingFront_of_pos_on_Ioo`,
  `PDE.weakKppFront_eq_kppFront`: minimal-speed front existence and translation uniqueness
  for monostable reactions.
* `PDE.exists_isTravelingFront_of_isCompactMonostable`: existence of a traveling front at
  some speed `c ≥ kppMinimalSpeed f` for every compact monostable reaction.
* `PDE.isWeakFisherKPP_logistic`,
  `PDE.exists_isWeakFisherKPP_not_isFisherKPP`,
  `PDE.exists_isCompactMonostable_not_isWeakFisherKPP`,
  `PDE.not_isCompactMonostable_superlinear`: strict separation and benchmark witnesses.
-/

public section

noncomputable section

namespace PDE

open Set Filter TauCeti.PDE
open scoped NNReal Topology

/-! ### Private analytic helpers -/

section Helpers

private lemma kppDerivZero_mul_id {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    kppDerivZero (fun s ↦ s * g s) = g 0 := by
  have hd : HasDerivAt (fun s ↦ s * g s) (g 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ 0 := mem_compl_singleton_iff.mp hs
    simp [slope_def_field, hne]
  rw [kppDerivZero_def]
  exact hd.hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) 0 (left_mem_Icc.mpr zero_le_one))

private lemma kppDerivZero_congr {f g : ℝ → ℝ} (hfg : EqOn f g (Icc 0 1)) :
    kppDerivZero f = kppDerivZero g := by
  rw [kppDerivZero_def, kppDerivZero_def]
  exact derivWithin_congr hfg (hfg (left_mem_Icc.mpr zero_le_one))

private lemma kppExt_eq_comp_projIcc {f : ℝ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0) (s : ℝ) :
    kppExt f s = f (projIcc 0 1 zero_le_one s) := by
  by_cases hs0 : s < 0
  · rw [kppExt_of_neg hs0, projIcc_of_le_left _ hs0.le, h0]
  · push Not at hs0
    by_cases hs1 : 1 < s
    · rw [kppExt_of_gt_one hs1, projIcc_of_right_le _ hs1.le, h1]
    · push Not at hs1
      have hs : s ∈ Icc 0 1 := ⟨hs0, hs1⟩
      rw [kppExt_of_mem_Icc hs, projIcc_of_mem _ hs]

private lemma exists_lipschitzOnWith_of_contDiffOn {f : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 f (Icc 0 1)) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Icc 0 1) := by
  have hcont_deriv : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hcd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_deriv
  let L : ℝ≥0 := Real.toNNReal C
  have hdiff : DifferentiableOn ℝ f (Icc 0 1) := hcd.differentiableOn (by norm_num)
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, ‖derivWithin f (Icc 0 1) x‖₊ ≤ L := fun x hx ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hC x hx).trans (le_max_left _ _)
  exact ⟨L, (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_derivWithin_le
    (fun x hx ↦ hdiff x hx) hbound⟩

private lemma exists_lipschitzWith_kppExt_of_contDiffOn {f : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    ∃ L : ℝ≥0, LipschitzWith L (kppExt f) := by
  obtain ⟨L, hlipOn⟩ := exists_lipschitzOnWith_of_contDiffOn hcd
  refine ⟨L, fun x y ↦ ?_⟩
  rw [kppExt_eq_comp_projIcc h0 h1 x, kppExt_eq_comp_projIcc h0 h1 y]
  have hxy := hlipOn (projIcc 0 1 zero_le_one x).2 (projIcc 0 1 zero_le_one y).2
  have hproj := LipschitzWith.projIcc zero_le_one x y
  simp only [ENNReal.coe_one, one_mul] at hproj
  exact hxy.trans (mul_le_mul_right hproj (L : ENNReal))

private lemma kppExt_nonneg_of_pos_on_Ioo {f : ℝ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hpos : ∀ s ∈ Ioo 0 1, 0 < f s) (s : ℝ) : 0 ≤ kppExt f s := by
  by_cases hs : s ∈ Icc 0 1
  · rw [kppExt_of_mem_Icc hs]
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact h0.ge
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · exact h1.ge
      · exact (hpos s ⟨hs0, hs1⟩).le
  · rw [kppExt_def, ite_eq_right hs]

private lemma kppExt_le_mul_of_div_le {f : ℝ → ℝ} (h0 : f 0 = 0) {M : ℝ} (hM : 0 ≤ M)
    (hdiv : ∀ s ∈ Ioc 0 1, f s / s ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    kppExt f s ≤ M * s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [kppExt_of_mem_Icc (left_mem_Icc.mpr zero_le_one), h0, mul_zero]
  · by_cases hs1 : s ≤ 1
    · rw [kppExt_of_mem_Icc ⟨hs, hs1⟩]
      exact (div_le_iff₀ hpos).mp (hdiv s ⟨hpos, hs1⟩)
    · push Not at hs1
      rw [kppExt_of_gt_one hs1]
      exact mul_nonneg hM hs

private lemma kppExt_le_of_div_le {f : ℝ → ℝ} (h0 : f 0 = 0) {M : ℝ} (hM : 0 ≤ M)
    (hdiv : ∀ s ∈ Ioc 0 1, f s / s ≤ M) (s : ℝ) :
    kppExt f s ≤ M := by
  by_cases hs : s ∈ Icc 0 1
  · exact (kppExt_le_mul_of_div_le h0 hM hdiv hs.1).trans
      ((mul_le_mul_of_nonneg_left hs.2 hM).trans_eq (mul_one M))
  · rw [kppExt_def, ite_eq_right hs]
    exact hM

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp

private lemma tendsto_atTop_sInf_of_antitoneOn {u : ℝ → ℝ}
    (hu_anti : AntitoneOn u (Ici 0)) (hu_lb : ∀ t ≥ 0, 0 ≤ u t) :
    Tendsto u atTop (𝓝 (sInf (u '' Ici 0))) := by
  have ht := tendsto_atTop_ciInf (f := fun t : Ici (0 : ℝ) ↦ u t)
    (fun s t hst ↦ hu_anti s.2 t.2 hst) ⟨0, by rintro _ ⟨t, rfl⟩; exact hu_lb t.1 t.2⟩
  rw [iInf, show range (fun t : Ici (0 : ℝ) ↦ u t) = u '' Ici 0 from by ext; simp] at ht
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨⟨N, hN⟩, hN'⟩ := ht ε hε
  exact ⟨N, fun t ht' ↦ hN' ⟨t, hN.trans ht'⟩ ht'⟩

end Helpers

/-! ### Weak Fisher--KPP and compact monostable predicates -/

/-- A function `f : ℝ → ℝ` satisfies the weak Fisher--KPP condition if it is of class `C¹` on
`[0, 1]`, vanishes at `0` and `1`, is strictly positive on `(0, 1)`, and satisfies
`f s / s ≤ kppDerivZero f` for every `s ∈ (0, 1]`. -/
def IsWeakFisherKPP (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
    (∀ s ∈ Ioo 0 1, 0 < f s) ∧ (∀ s ∈ Ioc 0 1, f s / s ≤ kppDerivZero f)

theorem isWeakFisherKPP_def (f : ℝ → ℝ) :
    IsWeakFisherKPP f =
      (ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
        (∀ s ∈ Ioo 0 1, 0 < f s) ∧ (∀ s ∈ Ioc 0 1, f s / s ≤ kppDerivZero f)) := by
  rfl

@[simp, grind =]
theorem isWeakFisherKPP_iff (f : ℝ → ℝ) :
    IsWeakFisherKPP f ↔
      ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
        (∀ s ∈ Ioo 0 1, 0 < f s) ∧ (∀ s ∈ Ioc 0 1, f s / s ≤ kppDerivZero f) :=
  Iff.rfl

section WeakFisherKPPAPI

variable {f : ℝ → ℝ}

theorem IsWeakFisherKPP.contDiffOn (hf : IsWeakFisherKPP f) : ContDiffOn ℝ 1 f (Icc 0 1) := hf.1

theorem IsWeakFisherKPP.continuousOn (hf : IsWeakFisherKPP f) : ContinuousOn f (Icc 0 1) :=
  hf.1.continuousOn

theorem IsWeakFisherKPP.map_zero (hf : IsWeakFisherKPP f) : f 0 = 0 := hf.2.1

theorem IsWeakFisherKPP.map_one (hf : IsWeakFisherKPP f) : f 1 = 0 := hf.2.2.1

theorem IsWeakFisherKPP.pos_of_mem_Ioo (hf : IsWeakFisherKPP f) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    0 < f s := hf.2.2.2.1 s hs

theorem IsWeakFisherKPP.nonneg_of_mem_Icc (hf : IsWeakFisherKPP f) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 ≤ f s := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · simp [hf.map_zero]
  · rcases eq_or_lt_of_le hs.2 with rfl | h1
    · simp [hf.map_one]
    · exact (hf.pos_of_mem_Ioo ⟨h0, h1⟩).le

theorem IsWeakFisherKPP.div_le_kppDerivZero (hf : IsWeakFisherKPP f) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    f s / s ≤ kppDerivZero f := hf.2.2.2.2 s hs

/-- The weak Fisher--KPP property depends only on the values of `f` on `[0, 1]`. -/
theorem isWeakFisherKPP_congr {g : ℝ → ℝ} (hfg : EqOn f g (Icc 0 1)) :
    IsWeakFisherKPP f ↔ IsWeakFisherKPP g := by
  have h0 : f 0 = g 0 := hfg (left_mem_Icc.mpr zero_le_one)
  have h1 : f 1 = g 1 := hfg (right_mem_Icc.mpr zero_le_one)
  have hd : kppDerivZero f = kppDerivZero g := kppDerivZero_congr hfg
  simp only [isWeakFisherKPP_iff, h0, h1, hd, contDiffOn_congr hfg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ?_ ?_
  · exact forall₂_congr fun s hs ↦ by rw [hfg (Ioo_subset_Icc_self hs)]
  · exact forall₂_congr fun s hs ↦ by rw [hfg (Ioc_subset_Icc_self hs)]

end WeakFisherKPPAPI

/-- A function `f : ℝ → ℝ` is a compact monostable reaction if it is of class `C¹` on `[0, 1]`,
vanishes at `0` and `1`, is strictly positive on `(0, 1)`, and has strictly positive right-hand
derivative `0 < kppDerivZero f` at `0`. -/
def IsCompactMonostable (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
    (∀ s ∈ Ioo 0 1, 0 < f s) ∧ 0 < kppDerivZero f

theorem isCompactMonostable_def (f : ℝ → ℝ) :
    IsCompactMonostable f =
      (ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
        (∀ s ∈ Ioo 0 1, 0 < f s) ∧ 0 < kppDerivZero f) := by
  rfl

@[simp, grind =]
theorem isCompactMonostable_iff (f : ℝ → ℝ) :
    IsCompactMonostable f ↔
      ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
        (∀ s ∈ Ioo 0 1, 0 < f s) ∧ 0 < kppDerivZero f :=
  Iff.rfl

section CompactMonostableAPI

variable {f : ℝ → ℝ}

theorem IsCompactMonostable.contDiffOn (hf : IsCompactMonostable f) :
    ContDiffOn ℝ 1 f (Icc 0 1) := hf.1

theorem IsCompactMonostable.continuousOn (hf : IsCompactMonostable f) : ContinuousOn f (Icc 0 1) :=
  hf.1.continuousOn

theorem IsCompactMonostable.map_zero (hf : IsCompactMonostable f) : f 0 = 0 := hf.2.1

theorem IsCompactMonostable.map_one (hf : IsCompactMonostable f) : f 1 = 0 := hf.2.2.1

theorem IsCompactMonostable.pos_of_mem_Ioo (hf : IsCompactMonostable f) {s : ℝ}
    (hs : s ∈ Ioo 0 1) : 0 < f s := hf.2.2.2.1 s hs

theorem IsCompactMonostable.nonneg_of_mem_Icc (hf : IsCompactMonostable f) {s : ℝ}
    (hs : s ∈ Icc 0 1) : 0 ≤ f s := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · simp [hf.map_zero]
  · rcases eq_or_lt_of_le hs.2 with rfl | h1
    · simp [hf.map_one]
    · exact (hf.pos_of_mem_Ioo ⟨h0, h1⟩).le

theorem IsCompactMonostable.derivWithin_pos (hf : IsCompactMonostable f) : 0 < kppDerivZero f :=
  hf.2.2.2.2

theorem IsCompactMonostable.minimalSpeed_pos (hf : IsCompactMonostable f) :
    0 < kppMinimalSpeed f := by
  rw [kppMinimalSpeed_def]
  exact mul_pos two_pos (Real.sqrt_pos.mpr hf.derivWithin_pos)

/-- A compact monostable reaction is differentiable within `[0, 1]` at `0` with derivative
`kppDerivZero f`. -/
theorem IsCompactMonostable.hasDerivWithinAt_zero (hf : IsCompactMonostable f) :
    HasDerivWithinAt f (kppDerivZero f) (Icc 0 1) 0 := by
  have hdiff : DifferentiableOn ℝ f (Icc 0 1) :=
    hf.contDiffOn.differentiableOn (by norm_num)
  rw [kppDerivZero_def]
  exact (hdiff 0 (left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt

/-- For a compact monostable reaction `f`, the secant quotient `f s / s` converges to
`kppDerivZero f` as `s → 0⁺`. -/
theorem IsCompactMonostable.tendsto_div_nhdsGT_zero (hf : IsCompactMonostable f) :
    Tendsto (fun s ↦ f s / s) (𝓝[>] 0) (𝓝 (kppDerivZero f)) := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope).mp hf.hasDerivWithinAt_zero
  have hset : Icc (0 : ℝ) 1 \ {0} = Ioc 0 1 := Icc_sdiff_left
  rw [hset, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at hslope
  refine hslope.congr fun s ↦ ?_
  simp [slope, hf.map_zero, div_eq_inv_mul]

/-- The compact monostable property depends only on the values of `f` on `[0, 1]`. -/
theorem isCompactMonostable_congr {g : ℝ → ℝ} (hfg : EqOn f g (Icc 0 1)) :
    IsCompactMonostable f ↔ IsCompactMonostable g := by
  have h0 : f 0 = g 0 := hfg (left_mem_Icc.mpr zero_le_one)
  have h1 : f 1 = g 1 := hfg (right_mem_Icc.mpr zero_le_one)
  have hd : kppDerivZero f = kppDerivZero g := kppDerivZero_congr hfg
  simp only [isCompactMonostable_iff, h0, h1, hd, contDiffOn_congr hfg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ?_ Iff.rfl
  exact forall₂_congr fun s hs ↦ by rw [hfg (Ioo_subset_Icc_self hs)]

end CompactMonostableAPI

/-! ### Hierarchy and regularity lemmas -/

section Hierarchy

variable {f : ℝ → ℝ}

/-- Every Fisher--KPP nonlinearity is a weak Fisher--KPP nonlinearity. -/
theorem isWeakFisherKPP_of_isFisherKPP (hf : IsFisherKPP f) : IsWeakFisherKPP f :=
  ⟨hf.contDiffOn, hf.map_zero, hf.map_one, fun _ hs ↦ hf.pos_of_mem_Ioo hs,
    fun _ hs ↦ hf.div_le_kppDerivZero hs⟩

/-- Every weak Fisher--KPP nonlinearity has strictly positive right-hand derivative at `0`. -/
theorem IsWeakFisherKPP.derivWithin_pos (hf : IsWeakFisherKPP f) : 0 < kppDerivZero f := by
  have hhalf_oo : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hle : 2 * f (1 / 2) ≤ kppDerivZero f := by
    have h := hf.div_le_kppDerivZero (Ioo_subset_Ioc_self hhalf_oo)
    linarith
  exact (mul_pos two_pos (hf.pos_of_mem_Ioo hhalf_oo)).trans_le hle

/-- Every weak Fisher--KPP nonlinearity has strictly positive minimal spreading speed
`kppMinimalSpeed f > 0`. -/
theorem IsWeakFisherKPP.minimalSpeed_pos (hf : IsWeakFisherKPP f) : 0 < kppMinimalSpeed f := by
  rw [kppMinimalSpeed_def]
  exact mul_pos two_pos (Real.sqrt_pos.mpr hf.derivWithin_pos)

/-- Linear KPP upper bound for weak Fisher--KPP reactions:
`kppExt f s ≤ kppDerivZero f * s` for all `s ≥ 0`. -/
theorem IsWeakFisherKPP.kppExt_le_mul_derivZero (hf : IsWeakFisherKPP f) {s : ℝ} (hs : 0 ≤ s) :
    kppExt f s ≤ kppDerivZero f * s :=
  kppExt_le_mul_of_div_le hf.map_zero hf.derivWithin_pos.le
    (fun _ ht ↦ hf.div_le_kppDerivZero ht) hs

/-- Every weak Fisher--KPP nonlinearity is a compact monostable reaction. -/
theorem IsWeakFisherKPP.isCompactMonostable (hf : IsWeakFisherKPP f) : IsCompactMonostable f :=
  ⟨hf.contDiffOn, hf.map_zero, hf.map_one, fun _ hs ↦ hf.pos_of_mem_Ioo hs, hf.derivWithin_pos⟩

/-- The zero-extension `kppExt f` of a compact monostable reaction is everywhere nonnegative. -/
theorem IsCompactMonostable.kppExt_nonneg (hf : IsCompactMonostable f) (s : ℝ) :
    0 ≤ kppExt f s :=
  kppExt_nonneg_of_pos_on_Ioo hf.map_zero hf.map_one (fun _ hs ↦ hf.pos_of_mem_Ioo hs) s

/-- The zero-extension `kppExt f` of a compact monostable reaction is globally Lipschitz
continuous on `ℝ`. -/
theorem IsCompactMonostable.exists_lipschitzWith_kppExt (hf : IsCompactMonostable f) :
    ∃ L : ℝ≥0, LipschitzWith L (kppExt f) :=
  exists_lipschitzWith_kppExt_of_contDiffOn hf.contDiffOn hf.map_zero hf.map_one

/-- The zero-extension `kppExt f` of a compact monostable reaction is globally continuous on `ℝ`. -/
theorem IsCompactMonostable.continuous_kppExt (hf : IsCompactMonostable f) :
    Continuous (kppExt f) := by
  obtain ⟨_, hL⟩ := hf.exists_lipschitzWith_kppExt
  exact hL.continuous

/-- The zero-extension `kppExt f` of a compact monostable reaction is uniformly bounded on `ℝ`. -/
theorem IsCompactMonostable.exists_bound_kppExt (hf : IsCompactMonostable f) :
    ∃ M : ℝ, ∀ s : ℝ, |kppExt f s| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, fun s ↦ ?_⟩
  rw [kppExt_eq_comp_projIcc hf.map_zero hf.map_one s, ← Real.norm_eq_abs]
  exact hM _ (projIcc 0 1 zero_le_one s).2

/-- Every compact monostable reaction admits a positive uniform secant bound `M > 0` such that
`f s / s ≤ M` for all `s ∈ (0, 1]`. -/
theorem IsCompactMonostable.exists_div_le (hf : IsCompactMonostable f) :
    ∃ M > 0, ∀ s ∈ Ioc 0 1, f s / s ≤ M := by
  obtain ⟨L, hlipOn⟩ := exists_lipschitzOnWith_of_contDiffOn hf.contDiffOn
  refine ⟨max (kppDerivZero f) (L : ℝ), lt_of_lt_of_le hf.derivWithin_pos (le_max_left _ _),
    fun s hs ↦ ?_⟩
  have hdist := hlipOn.dist_le_mul s (Ioc_subset_Icc_self hs) 0 (left_mem_Icc.mpr zero_le_one)
  rw [Real.dist_eq, hf.map_zero, sub_zero, Real.dist_eq, sub_zero, abs_of_pos hs.1] at hdist
  exact ((div_le_iff₀ hs.1).mpr ((le_abs_self _).trans hdist)).trans (le_max_right _ _)

end Hierarchy

/-! ### General traveling-front properties and speed lower bound -/

section TravelingFrontBounds

/-- For any reaction strictly positive on `(0, 1)`, every traveling front has strictly negative
derivative everywhere on `ℝ`. -/
theorem deriv_neg_of_isTravelingFront_of_pos_on_Ioo {f : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTravelingFront f c φ) (hf_pos : ∀ s ∈ Ioo 0 1, 0 < f s) (s : ℝ) :
    deriv φ s < 0 := by
  have hnonpos : ∀ t : ℝ, deriv φ t ≤ 0 := fun t ↦ by
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hφ.differentiable t).hasDerivAt
    refine le_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx) with hlt | hgt
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hφ.strictAnti.antitone hlt.le))
        (sub_nonpos.mpr hlt.le)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hφ.strictAnti.antitone hgt.le))
        (sub_nonneg.mpr hgt.le)
  by_contra hnot
  push Not at hnot
  have hzero : deriv φ s = 0 := le_antisymm (hnonpos s) hnot
  have hmax : IsLocalMax (deriv φ) s :=
    Eventually.of_forall fun t ↦ (hnonpos t).trans_eq hzero.symm
  have hd2 : deriv (deriv φ) s = 0 := hmax.deriv_eq_zero
  have hode := hφ.ode s
  rw [hd2, hzero, mul_zero, add_zero, zero_add,
    kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo s))] at hode
  linarith [hf_pos (φ s) (hφ.mem_Ioo s)]

/-- **Strict positivity of traveling-front speeds.** For any reaction strictly positive on `(0, 1)`,
every traveling front `IsTravelingFront f c φ` has speed `0 < c`. -/
theorem pos_speed_of_isTravelingFront {f : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTravelingFront f c φ) (hf_pos : ∀ s ∈ Ioo 0 1, 0 < f s) :
    0 < c := by
  let g : ℝ → ℝ := fun s ↦ deriv φ s + c * φ s
  have hg_deriv : ∀ s, HasDerivAt g (-f (φ s)) s := fun s ↦ by
    have hode := hφ.ode s
    rw [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo s))] at hode
    convert ((hφ.differentiable_deriv s).hasDerivAt).add
      ((hφ.differentiable s).hasDerivAt.const_mul c) using 1
    linarith
  have hg_anti : StrictAnti g := strictAnti_of_deriv_neg fun s ↦ by
    rw [(hg_deriv s).deriv]
    exact neg_neg_of_pos (hf_pos (φ s) (hφ.mem_Ioo s))
  have hden : 0 < 2 + |c| := by positivity
  have hg1_nn : 0 ≤ g 1 := by
    by_contra hlt
    push Not at hlt
    set δ := (-g 1) / (2 + |c|)
    have hδ : 0 < δ := div_pos (neg_pos.mpr hlt) hden
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφ.tendsto_atTop δ hδ
    set N := max N₀ 1
    have hbd : ∀ s ≥ N, |φ s| < δ := fun s hs ↦ by
      simpa [Real.dist_eq] using hN₀ s ((le_max_left N₀ 1).trans hs)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ)
      (by linarith : N < N + 1) hφ.continuous.continuousOn
      (fun s _ ↦ (hφ.differentiable s).hasDerivAt)
    have hderiv_ξ : deriv φ ξ = φ (N + 1) - φ N := by rw [hξeq, add_sub_cancel_left, div_one]
    have hgξ : |g ξ| ≤ |φ (N + 1)| + |φ N| + |c| * |φ ξ| := by
      rw [show g ξ = φ (N + 1) - φ N + c * φ ξ from by dsimp only [g]; rw [hderiv_ξ]]
      exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact abs_sub _ _)
    have hbd_mul : |φ (N + 1)| + |φ N| + |c| * |φ ξ| < -g 1 := by
      have h1 := hbd (N + 1) (by linarith)
      have h2 := hbd N le_rfl
      have h3 := mul_le_mul_of_nonneg_left (hbd ξ hξ.1.le).le (abs_nonneg c)
      have hmul : δ + δ + |c| * δ = -g 1 := by dsimp only [δ]; field_simp [hden.ne']; ring
      linarith
    have h1ξ : g 1 < g ξ := by linarith [(abs_lt.mp (hgξ.trans_lt hbd_mul)).1]
    exact absurd (hg_anti (by linarith [hξ.1, le_max_right N₀ 1] : 1 < ξ)) (not_lt_of_gt h1ξ)
  have hgc_le : g (-1) ≤ c := by
    by_contra hgt
    push Not at hgt
    set δ := (g (-1) - c) / (2 + |c|)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) hden
    obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp
      (hφ.tendsto_atBot.eventually (Metric.ball_mem_nhds 1 hδ))
    set M := min M₀ (-1)
    have hbd : ∀ s ≤ M, |φ s - 1| < δ := fun s hs ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using hM₀ s (hs.trans (min_le_left M₀ (-1)))
    obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ)
      (by linarith : M - 1 < M) hφ.continuous.continuousOn
      (fun s _ ↦ (hφ.differentiable s).hasDerivAt)
    have hderiv_η : deriv φ η = φ M - φ (M - 1) := by rw [hηeq, sub_sub_cancel, div_one]
    have hgη : |g η - c| ≤ |φ M - 1| + |φ (M - 1) - 1| + |c| * |φ η - 1| := by
      rw [show g η - c = (φ M - 1) - (φ (M - 1) - 1) + c * (φ η - 1) from by
        dsimp only [g]; rw [hderiv_η]; ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact abs_sub _ _)
    have hbd_mul : |φ M - 1| + |φ (M - 1) - 1| + |c| * |φ η - 1| < g (-1) - c := by
      have h1 := hbd M le_rfl
      have h2 := hbd (M - 1) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left (hbd η hη.2.le).le (abs_nonneg c)
      have hmul : δ + δ + |c| * δ = g (-1) - c := by
        dsimp only [δ]; field_simp [hden.ne']; ring
      linarith
    have hη_neg1 : g η < g (-1) := by linarith [(abs_lt.mp (hgη.trans_lt hbd_mul)).2]
    exact absurd (hg_anti (by linarith [hη.2, min_le_right M₀ (-1)] : η < -1))
      (not_lt_of_gt hη_neg1)
  have h1_neg1 : g 1 < g (-1) := hg_anti (by norm_num : (-1 : ℝ) < 1)
  linarith

/-- For a compact monostable reaction, every traveling front has strictly positive speed. -/
theorem IsCompactMonostable.pos_speed_of_isTravelingFront {f : ℝ → ℝ}
    (hf : IsCompactMonostable f) {c : ℝ} {φ : ℝ → ℝ} (hφ : IsTravelingFront f c φ) : 0 < c :=
  _root_.PDE.pos_speed_of_isTravelingFront hφ fun _ hs ↦ hf.pos_of_mem_Ioo hs

/-- **Universal minimal-speed lower bound for compact monostable fronts.**
For every compact monostable reaction `f`, any traveling front `IsTravelingFront f c φ` has speed
`kppMinimalSpeed f ≤ c`. -/
theorem minimalSpeed_le_of_isTravelingFront {f : ℝ → ℝ} (hf : IsCompactMonostable f)
    {c : ℝ} {φ : ℝ → ℝ} (hφ : IsTravelingFront f c φ) :
    kppMinimalSpeed f ≤ c := by
  by_contra hlt
  push Not at hlt
  have hc_pos : 0 < c := hf.pos_speed_of_isTravelingFront hφ
  have hsq : c ^ 2 < 4 * kppDerivZero f := by
    rw [← kppMinimalSpeed_sq hf.derivWithin_pos.le]
    nlinarith
  set r := (c ^ 2 / 4 + kppDerivZero f) / 2
  have hr_gt : c ^ 2 / 4 < r := by dsimp only [r]; linarith
  have hr_lt : r < kppDerivZero f := by dsimp only [r]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hf.tendsto_div_nhdsGT_zero.eventually (Ioi_mem_nhds hr_lt)))
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually (Iio_mem_nhds hδ_pos))
  have hfr : ∀ s ≥ S, r ≤ f (φ s) / φ s := fun s hs ↦ by
    have hmem := hφ.mem_Ioo s
    have hdist : dist (φ s) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hmem.1]
      exact hS s hs
    exact (hδ hdist hmem.1).le
  let w : ℝ → ℝ := fun s ↦ deriv φ s / φ s
  have hw_deriv : ∀ s : ℝ,
      HasDerivAt w (-(w s) ^ 2 - c * w s - f (φ s) / φ s) s := fun s ↦ by
    have hne : φ s ≠ 0 := (hφ.mem_Ioo s).1.ne'
    have hd := (hφ.differentiable_deriv s).hasDerivAt.div (hφ.differentiable s).hasDerivAt hne
    have hode := hφ.ode s
    rw [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo s))] at hode
    have hode' : deriv (deriv φ) s = -c * deriv φ s - f (φ s) := by linarith
    convert hd using 1
    dsimp only [w]
    rw [hode']
    field_simp [hne]
    ring
  set a := Real.sqrt (r - c ^ 2 / 4)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hr_gt)
  have ha_sq : a ^ 2 = r - c ^ 2 / 4 := Real.sq_sqrt (sub_pos.mpr hr_gt).le
  let θ : ℝ → ℝ := fun s ↦ Real.arctan ((w s + c / 2) / a)
  let θ' : ℝ → ℝ := fun s ↦
    1 / (1 + ((w s + c / 2) / a) ^ 2) * ((-(w s) ^ 2 - c * w s - f (φ s) / φ s) / a)
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ (θ' s) s := fun s ↦
    (((hw_deriv s).add_const (c / 2)).div_const a).arctan
  have hθ_le : ∀ s ≥ S, θ' s ≤ -a := fun s hs ↦ by
    have hden_pos : 0 < 1 + ((w s + c / 2) / a) ^ 2 := by positivity
    have hnum_le : -(w s) ^ 2 - c * w s - f (φ s) / φ s ≤ -((w s + c / 2) ^ 2 + a ^ 2) := by
      linarith [hfr s hs, ha_sq]
    have hid : -((w s + c / 2) ^ 2 + a ^ 2) / a = -a * (1 + ((w s + c / 2) / a) ^ 2) := by
      field_simp [ha_pos.ne']; ring
    have hstep := div_le_div_of_nonneg_right hnum_le ha_pos.le
    rw [hid] at hstep
    calc θ' s
        ≤ 1 / (1 + ((w s + c / 2) / a) ^ 2) * (-a * (1 + ((w s + c / 2) / a) ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = -a := by field_simp [hden_pos.ne']
  set T := S + Real.pi / a + 1
  have hST : S < T := by dsimp only [T]; linarith [div_pos Real.pi_pos ha_pos]
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope θ θ' hST
    (fun s _ ↦ (hθ_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hθ_deriv s)
  have hslope : (θ T - θ S) / (T - S) ≤ -a := hξeq ▸ hθ_le ξ hξ.1.le
  rw [div_le_iff₀ (sub_pos.mpr hST)] at hslope
  have hmul : -a * (T - S) = -Real.pi - a := by dsimp only [T]; field_simp [ha_pos.ne']; ring
  linarith [Real.neg_pi_div_two_lt_arctan ((w T + c / 2) / a),
    Real.arctan_lt_pi_div_two ((w S + c / 2) / a)]

end TravelingFrontBounds

/-! ### Parameterized planar shooting existence -/

section MonostableShooting

private lemma exists_first_zero_of_continuousOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (ha : 0 < g a) (hneg : ∃ x ∈ Icc a b, g x ≤ 0) :
    ∃ x₀ ∈ Ioc a b, g x₀ = 0 ∧ ∀ x ∈ Icc a x₀, 0 ≤ g x := by
  let S : Set ℝ := Icc a b ∩ g ⁻¹' Iic 0
  have hSbdd : BddBelow S := ⟨a, fun x hx ↦ hx.1.1⟩
  have hSclosed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set x₀ := sInf S
  have hx₀ : x₀ ∈ S := hSclosed.csInf_mem hneg hSbdd
  have hx₀_gt : a < x₀ := lt_of_le_of_ne hx₀.1.1 fun h ↦ by
    have hga : g a ≤ 0 := h ▸ hx₀.2
    linarith
  have hnn_lt : ∀ x ∈ Ico a x₀, 0 < g x := fun x hx ↦ by
    by_contra h
    push Not at h
    exact not_le_of_gt hx.2 (csInf_le hSbdd ⟨⟨hx.1, hx.2.le.trans hx₀.1.2⟩, h⟩)
  have hgx₀_nn : 0 ≤ g x₀ := by
    have htend : Tendsto g (𝓝[Ico a x₀] x₀) (𝓝 (g x₀)) := (hg x₀ hx₀.1).tendsto.mono_left
      (nhdsWithin_mono x₀ fun x hx ↦ ⟨hx.1, hx.2.le.trans hx₀.1.2⟩)
    have hne : (𝓝[Ico a x₀] x₀).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hx₀_gt]; infer_instance
    exact ge_of_tendsto htend
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hnn_lt x hx).le)
  refine ⟨x₀, ⟨hx₀_gt, hx₀.1.2⟩, le_antisymm hx₀.2 hgx₀_nn, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact hgx₀_nn
  · exact (hnn_lt x ⟨hx.1, hlt⟩).le

private lemma exists_pos_lower_bound_kppExt {f : ℝ → ℝ} (hcd : ContDiffOn ℝ 1 f (Icc 0 1))
    (hpos : ∀ s ∈ Ioo 0 1, 0 < f s) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ m > 0, ∀ s ∈ Icc a b, m ≤ kppExt f s := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩
    (hcd.continuousOn.mono fun s hs ↦ Ioo_subset_Icc_self (hsub hs))
  refine ⟨f s₀, hpos s₀ (hsub hs₀), fun s hs ↦ ?_⟩
  rw [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hsub hs))]
  exact hmin hs

private def monostableField (f : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2, kppExt f p.1 - c * p.2)

private lemma lipschitzWith_monostableField {f : ℝ → ℝ} (hcd : ContDiffOn ℝ 1 f (Icc 0 1))
    (h0 : f 0 = 0) (h1 : f 1 = 0) (c : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (monostableField f c) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_kppExt_of_contDiffOn hcd h0 h1
  refine ⟨L + ‖c‖₊ + 1, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  have hm : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_of_le_left dist_nonneg
  have h1' : dist (-p.2) (-q.2) ≤ ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [dist_neg_neg]
    exact (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans
      (le_mul_of_one_le_left hm (by linarith [L.coe_nonneg, norm_nonneg c]))
  have hL' : |kppExt f p.1 - kppExt f q.1| ≤ (L : ℝ) * dist p.1 q.1 := by
    simpa [Real.dist_eq] using hL.dist_le_mul p.1 q.1
  have h2 : dist (kppExt f p.1 - c * p.2) (kppExt f q.1 - c * q.2) ≤
      ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [Real.dist_eq, show (kppExt f p.1 - c * p.2) - (kppExt f q.1 - c * q.2) =
        (kppExt f p.1 - kppExt f q.1) - c * (p.2 - q.2) by ring]
    have htri : |kppExt f p.1 - kppExt f q.1 - c * (p.2 - q.2)| ≤
        (L : ℝ) * dist p.1 q.1 + |c| * dist p.2 q.2 :=
      (abs_sub _ _).trans (add_le_add hL' (by rw [abs_mul, Real.dist_eq]))
    have hmax1 : (L : ℝ) * dist p.1 q.1 ≤ (L : ℝ) * max (dist p.1 q.1) (dist p.2 q.2) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) L.coe_nonneg
    have hmax2 : |c| * dist p.2 q.2 ≤ |c| * max (dist p.1 q.1) (dist p.2 q.2) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg c)
    rw [Real.norm_eq_abs]
    nlinarith [L.coe_nonneg, abs_nonneg c]
  simpa [monostableField, NNReal.coe_add, NNReal.coe_one, coe_nnNorm] using max_le h1' h2

private lemma hasDerivAt_fst_monostableFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (ODE.globalSolution (monostableField f c) hK p₀ s).1)
      (-(ODE.globalSolution (monostableField f c) hK p₀ t).2) t :=
  (ODE.hasDerivAt_globalSolution (monostableField f c) hK p₀ t).fst

private lemma hasDerivAt_snd_monostableFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (ODE.globalSolution (monostableField f c) hK p₀ s).2)
      (kppExt f (ODE.globalSolution (monostableField f c) hK p₀ t).1 -
        c * (ODE.globalSolution (monostableField f c) hK p₀ t).2) t :=
  (ODE.hasDerivAt_globalSolution (monostableField f c) hK p₀ t).snd

private lemma contDiff_fst_monostableFlow {f : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0) {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) (p₀ : ℝ × ℝ) :
    ContDiff ℝ 2 (fun s ↦ (ODE.globalSolution (monostableField f c) hK p₀ s).1) := by
  obtain ⟨_, hL⟩ := exists_lipschitzWith_kppExt_of_contDiffOn hcd h0 h1
  let u := fun s ↦ (ODE.globalSolution (monostableField f c) hK p₀ s).1
  let v := fun s ↦ (ODE.globalSolution (monostableField f c) hK p₀ s).2
  have hu' : deriv u = fun t ↦ -v t :=
    funext fun t ↦ (hasDerivAt_fst_monostableFlow hK p₀ t).deriv
  have hv_deriv : ∀ t, HasDerivAt (fun s ↦ -v s) (-(kppExt f (u t) - c * v t)) t :=
    fun t ↦ (hasDerivAt_snd_monostableFlow hK p₀ t).neg
  have hcd1 : ContDiff ℝ 1 (deriv u) := by
    rw [hu', contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hv_deriv t).differentiableAt, ?_⟩
    rw [show deriv (fun s ↦ -v s) = fun t ↦ -(kppExt f (u t) - c * v t) from
      funext fun t ↦ (hv_deriv t).deriv]
    exact ((hL.continuous.comp (ODE.continuous_globalSolution_apply _ hK p₀).fst).sub
      (continuous_const.mul (ODE.continuous_globalSolution_apply _ hK p₀).snd)).neg
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) u := by
    rw [contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hasDerivAt_fst_monostableFlow hK p₀ t).differentiableAt, by simp, hcd1⟩
  exact_mod_cast h2

private lemma ode_fst_monostableFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    deriv (deriv (fun s ↦ (ODE.globalSolution (monostableField f c) hK p₀ s).1)) t +
      c * deriv (fun s ↦ (ODE.globalSolution (monostableField f c) hK p₀ s).1) t +
      kppExt f (ODE.globalSolution (monostableField f c) hK p₀ t).1 = 0 := by
  let u := fun s ↦ (ODE.globalSolution (monostableField f c) hK p₀ s).1
  let v := fun s ↦ (ODE.globalSolution (monostableField f c) hK p₀ s).2
  have hu' : deriv u = fun s ↦ -v s :=
    funext fun s ↦ (hasDerivAt_fst_monostableFlow hK p₀ s).deriv
  have hd2 : deriv (deriv u) t = -(kppExt f (u t) - c * v t) := by
    rw [hu']; exact (hasDerivAt_snd_monostableFlow hK p₀ t).neg.deriv
  rw [hd2, congrFun hu' t]; ring

private lemma monotone_exp_mul_snd_monostableFlow {f : ℝ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hpos : ∀ s ∈ Ioo 0 1, 0 < f s) {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) (p₀ : ℝ × ℝ) :
    Monotone (fun t ↦ Real.exp (c * t) *
      (ODE.globalSolution (monostableField f c) hK p₀ t).2) := by
  have hderiv : ∀ t, HasDerivAt
      (fun s ↦ Real.exp (c * s) * (ODE.globalSolution (monostableField f c) hK p₀ s).2)
      (Real.exp (c * t) * kppExt f (ODE.globalSolution (monostableField f c) hK p₀ t).1) t :=
    fun t ↦ by
      convert (hasDerivAt_exp_mul c t).mul (hasDerivAt_snd_monostableFlow hK p₀ t) using 1
      ring
  exact monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
    rw [(hderiv t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (kppExt_nonneg_of_pos_on_Ioo h0 h1 hpos _)

private lemma hasDerivAt_snd_sub_mul_fst_monostableFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (ODE.globalSolution (monostableField f c) hK p₀ s).2 -
        c * (ODE.globalSolution (monostableField f c) hK p₀ s).1)
      (kppExt f (ODE.globalSolution (monostableField f c) hK p₀ t).1) t := by
  convert (hasDerivAt_snd_monostableFlow hK p₀ t).sub
    ((hasDerivAt_fst_monostableFlow hK p₀ t).const_mul c) using 1
  ring

private lemma dist_monostableFlow_lt {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) {t gap α₀ α : ℝ} (ht : t < 0)
    (hα : dist α α₀ < gap / Real.exp ((K : ℝ) * |t|)) {r : ℝ} (hr : r ∈ Icc t 0) :
    dist (ODE.globalSolution (monostableField f c) hK (1 / 2, α) r)
      (ODE.globalSolution (monostableField f c) hK (1 / 2, α₀) r) < gap := by
  have habs : |r| ≤ |t| := by rw [abs_of_nonpos hr.2, abs_of_neg ht]; linarith [hr.1]
  have h1 := ODE.dist_globalSolution_le (monostableField f c) hK (1 / 2, α) (1 / 2, α₀) r
  rw [show dist ((1 / 2 : ℝ), α) ((1 / 2 : ℝ), α₀) = dist α α₀ by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]] at h1
  have hE : 0 < Real.exp ((K : ℝ) * |t|) := Real.exp_pos _
  have h2 : Real.exp ((K : ℝ) * |r|) ≤ Real.exp ((K : ℝ) * |t|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs K.coe_nonneg)
  exact h1.trans_lt ((mul_le_mul_of_nonneg_left h2 dist_nonneg).trans_lt ((lt_div_iff₀ hE).mp hα))

private lemma monostableFlow_forward_behavior {f : ℝ → ℝ} (hcd : ContDiffOn ℝ 1 f (Icc 0 1))
    (h0 : f 0 = 0) (h1 : f 1 = 0) (hpos : ∀ s ∈ Ioo 0 1, 0 < f s)
    {M : ℝ} (hM : 0 < M) (hdiv : ∀ s ∈ Ioc 0 1, f s / s ≤ M) {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f (2 * Real.sqrt M)))
    {α : ℝ} (hα : α ∈ Ioc 0 ((2 * Real.sqrt M) / 4)) :
    (∀ t ≥ 0,
        0 < (ODE.globalSolution (monostableField f (2 * Real.sqrt M)) hK (1 / 2, α) t).1 ∧
        (ODE.globalSolution (monostableField f (2 * Real.sqrt M)) hK (1 / 2, α) t).1 ≤ 1 / 2 ∧
        0 < (ODE.globalSolution (monostableField f (2 * Real.sqrt M)) hK (1 / 2, α) t).2 ∧
        (ODE.globalSolution (monostableField f (2 * Real.sqrt M)) hK (1 / 2, α) t).2 ≤
          (2 * Real.sqrt M) / 2 *
            (ODE.globalSolution (monostableField f (2 * Real.sqrt M)) hK (1 / 2, α) t).1) ∧
    Tendsto (fun t ↦ (ODE.globalSolution (monostableField f (2 * Real.sqrt M))
        hK (1 / 2, α) t).1) atTop (𝓝 0) := by
  set c := 2 * Real.sqrt M
  set a := c / 2
  have hc_pos : 0 < c := mul_pos two_pos (Real.sqrt_pos.mpr hM)
  have ha_sq : a ^ 2 = M := by
    have hsq : c ^ 2 = 4 * M := by dsimp only [c]; rw [mul_pow, Real.sq_sqrt hM.le]; ring
    dsimp only [a]; nlinarith
  let u := fun s ↦ (ODE.globalSolution (monostableField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (monostableField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hu_cont : Continuous u := (ODE.continuous_globalSolution_apply _ hK _).fst
  have hv_pos : ∀ t ≥ 0, 0 < v t := fun t ht ↦ by
    have hmono := monotone_exp_mul_snd_monostableFlow h0 h1 hpos hK (1 / 2, α) ht
    simp only [mul_zero, Real.exp_zero, one_mul, ODE.globalSolution_zero] at hmono
    have hexp : 0 < Real.exp (c * t) := Real.exp_pos _
    change Real.exp (c * t) * v t ≥ α at hmono
    nlinarith [hα.1]
  have hg_deriv : ∀ t, HasDerivAt (fun s ↦ Real.exp (a * s) * (a * u s - v s))
      (Real.exp (a * t) * (a ^ 2 * u t - kppExt f (u t))) t := fun t ↦ by
    have hw : HasDerivAt (fun s ↦ a * u s - v s) (a * (-v t) - (kppExt f (u t) - c * v t)) t :=
      ((hasDerivAt_fst_monostableFlow hK (1 / 2, α) t).const_mul a).fun_sub
        (hasDerivAt_snd_monostableFlow hK (1 / 2, α) t)
    convert (hasDerivAt_exp_mul a t).mul hw using 1
    dsimp only [a, u, v]; ring
  have hg_mono : ∀ {T : ℝ}, 0 ≤ T → (∀ t ∈ Icc 0 T, 0 ≤ u t) →
      ∀ t ∈ Icc 0 T, v t ≤ a * u t := by
    intro T hT hu_nn t ht
    have hmono : MonotoneOn (fun s ↦ Real.exp (a * s) * (a * u s - v s)) (Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hg_deriv s).deriv]
          have hlin := kppExt_le_mul_of_div_le h0 hM.le hdiv (hu_nn s (interior_subset hs))
          rw [← ha_sq] at hlin
          exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hlin)
    have h0t := hmono (left_mem_Icc.mpr hT) ht ht.1
    simp only [mul_zero, Real.exp_zero, one_mul, hu0, hv0] at h0t
    have hg0 : 0 ≤ a * (1 / 2) - α := by dsimp only [a, c]; linarith [hα.2]
    have hexp : 0 < Real.exp (a * t) := Real.exp_pos _
    nlinarith
  have hu_pos : ∀ t ≥ 0, 0 < u t := fun T hT ↦ by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, hu_zero, hu_nn⟩ := exists_first_zero_of_continuousOn
      hu_cont.continuousOn (by rw [hu0]; norm_num) ⟨T, right_mem_Icc.mpr hT, hnot⟩
    have hv_le := hg_mono ht₀.1.le hu_nn t₀ (right_mem_Icc.mpr ht₀.1.le)
    rw [hu_zero, mul_zero] at hv_le
    linarith [hv_pos t₀ ht₀.1.le]
  have hu_anti : AntitoneOn u (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hu_cont.continuousOn
      (fun t _ ↦ (hasDerivAt_fst_monostableFlow hK _ t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hasDerivAt_fst_monostableFlow hK _ t).deriv]
        exact neg_nonpos.mpr (hv_pos t (interior_subset ht)).le
  have hwedge : ∀ t ≥ 0, 0 < u t ∧ u t ≤ 1 / 2 ∧ 0 < v t ∧ v t ≤ a * u t := fun t ht ↦
    ⟨hu_pos t ht, (hu_anti self_mem_Ici ht ht).trans_eq hu0, hv_pos t ht,
      hg_mono ht (fun s hs ↦ (hu_pos s hs.1).le) t (right_mem_Icc.mpr ht)⟩
  refine ⟨hwedge, ?_⟩
  have hbdd : BddBelow (u '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hu_pos t ht).le⟩
  set L := sInf (u '' Ici 0)
  have htendL : Tendsto u atTop (𝓝 L) :=
    tendsto_atTop_sInf_of_antitoneOn hu_anti fun t ht ↦ (hu_pos t ht).le
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_nn : 0 ≤ L := le_csInf ⟨u 0, ⟨0, self_mem_Ici, rfl⟩⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact (hu_pos t ht).le)
    have hL_le : L ≤ 1 / 2 := hu0 ▸ csInf_le hbdd ⟨0, self_mem_Ici, rfl⟩
    obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt hcd hpos
      (lt_of_le_of_ne hL_nn (Ne.symm hne)) hL_le (by norm_num)
    set T := (c + 1) / m
    have hT_pos : 0 < T := by positivity
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ v r - c * u r)
      (fun r ↦ kppExt f (u r)) hT_pos
      (fun s _ ↦ (hasDerivAt_snd_sub_mul_fst_monostableFlow hK _ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hasDerivAt_snd_sub_mul_fst_monostableFlow hK _ s)
    have hge : m ≤ kppExt f (u ξ) := hm (u ξ)
      ⟨csInf_le hbdd ⟨ξ, hξ.1.le, rfl⟩, (hwedge ξ hξ.1.le).2.1⟩
    rw [hξeq, le_div_iff₀ (by linarith : (0 : ℝ) < T - 0), hv0, hu0] at hge
    have hmT : m * (T - 0) = c + 1 := by dsimp only [T]; field_simp [hm_pos.ne']; ring
    have hTw := hwedge T hT_pos.le
    dsimp only [a] at hTw; nlinarith [hα.1]
  rwa [hL_zero] at htendL

private def monostableShootA {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) : Set ℝ :=
  {α | ∃ t < 0, (ODE.globalSolution (monostableField f c) hK (1 / 2, α) t).2 < 0 ∧
    ∀ r ∈ Icc t 0, (ODE.globalSolution (monostableField f c) hK (1 / 2, α) r).1 < 1}

private def monostableShootB {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) : Set ℝ :=
  {α | ∃ t < 0, 1 < (ODE.globalSolution (monostableField f c) hK (1 / 2, α) t).1 ∧
    ∀ r ∈ Icc t 0, 0 < (ODE.globalSolution (monostableField f c) hK (1 / 2, α) r).2}

private lemma disjoint_monostableShootA_B {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) :
    Disjoint (monostableShootA hK) (monostableShootB hK) := by
  rw [Set.disjoint_left]
  rintro α ⟨t₁, ht₁, _, hu₁⟩ ⟨t₂, ht₂, hu₂, hv₂⟩
  rcases le_total t₁ t₂ with h12 | h21
  · linarith [hu₁ t₂ ⟨h12, ht₂.le⟩]
  · linarith [hv₂ t₁ ⟨h21, ht₁.le⟩]

private lemma isOpen_monostableShootA {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) : IsOpen (monostableShootA hK) := by
  rw [Metric.isOpen_iff]
  rintro α₀ ⟨t, ht, hv_neg, hu_lt⟩
  let fl₀ := ODE.globalSolution (monostableField f c) hK (1 / 2, α₀)
  obtain ⟨r₀, hr₀, hrmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, right_mem_Icc.mpr ht.le⟩
    (ODE.continuous_globalSolution_apply _ hK (1 / 2, α₀)).fst.continuousOn
  set M := (fl₀ r₀).1
  set gap := min (1 - M) (-(fl₀ t).2)
  refine ⟨gap / Real.exp ((K : ℝ) * |t|),
    div_pos (lt_min (sub_pos.mpr (hu_lt r₀ hr₀)) (neg_pos.mpr hv_neg)) (Real.exp_pos _),
    fun α hα ↦ ?_⟩
  rw [Metric.mem_ball] at hα
  refine ⟨t, ht, ?_, fun r hr ↦ ?_⟩
  · have hvd := (le_max_right _ _).trans_lt
      (by simpa [Prod.dist_eq] using dist_monostableFlow_lt hK ht hα (left_mem_Icc.mpr ht.le))
    rw [Real.dist_eq, abs_lt] at hvd; linarith [min_le_right (1 - M) (-(fl₀ t).2)]
  · have hud := (le_max_left _ _).trans_lt
      (by simpa [Prod.dist_eq] using dist_monostableFlow_lt hK ht hα hr)
    rw [Real.dist_eq, abs_lt] at hud
    have hle1 : (fl₀ r).1 ≤ M := hrmax hr
    linarith [min_le_left (1 - M) (-(fl₀ t).2)]

private lemma isOpen_monostableShootB {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c)) : IsOpen (monostableShootB hK) := by
  rw [Metric.isOpen_iff]
  rintro α₀ ⟨t, ht, hu_gt, hv_pos⟩
  let fl₀ := ODE.globalSolution (monostableField f c) hK (1 / 2, α₀)
  obtain ⟨r₀, hr₀, hrmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, right_mem_Icc.mpr ht.le⟩
    (ODE.continuous_globalSolution_apply _ hK (1 / 2, α₀)).snd.continuousOn
  set m := (fl₀ r₀).2
  set gap := min ((fl₀ t).1 - 1) m
  refine ⟨gap / Real.exp ((K : ℝ) * |t|),
    div_pos (lt_min (sub_pos.mpr hu_gt) (hv_pos r₀ hr₀)) (Real.exp_pos _), fun α hα ↦ ?_⟩
  rw [Metric.mem_ball] at hα
  refine ⟨t, ht, ?_, fun r hr ↦ ?_⟩
  · have hud := (le_max_left _ _).trans_lt
      (by simpa [Prod.dist_eq] using dist_monostableFlow_lt hK ht hα (left_mem_Icc.mpr ht.le))
    rw [Real.dist_eq, abs_lt] at hud; linarith [min_le_left ((fl₀ t).1 - 1) m]
  · have hvd := (le_max_right _ _).trans_lt
      (by simpa [Prod.dist_eq] using dist_monostableFlow_lt hK ht hα hr)
    rw [Real.dist_eq, abs_lt] at hvd
    have hle1 : m ≤ (fl₀ r).2 := hrmin hr
    linarith [min_le_right ((fl₀ t).1 - 1) m]

private lemma monostableShootA_inter_nonempty {f : ℝ → ℝ} (hcd : ContDiffOn ℝ 1 f (Icc 0 1))
    (h0 : f 0 = 0) (h1 : f 1 = 0) (hpos : ∀ s ∈ Ioo 0 1, 0 < f s)
    {M : ℝ} (hM : 0 < M) {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f (2 * Real.sqrt M))) :
    (Ioc 0 ((2 * Real.sqrt M) / 4) ∩ monostableShootA hK).Nonempty := by
  set c := 2 * Real.sqrt M
  have hc_pos : 0 < c := mul_pos two_pos (Real.sqrt_pos.mpr hM)
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt hcd hpos
    (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  set α := min (c / 4) (min (Real.exp (-c) / 4) (Real.exp (-c) * m / 2))
  have hα_pos : 0 < α := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hα_exp : α * Real.exp c ≤ 1 / 4 := by
    have h1' : α ≤ Real.exp (-c) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1' (Real.exp_pos c).le
    rwa [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have hα_m : α < Real.exp (-c) * m := by
    have h1' : α ≤ Real.exp (-c) * m / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [show (0 : ℝ) < Real.exp (-c) * m by positivity]
  let u := fun s ↦ (ODE.globalSolution (monostableField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (monostableField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hv_ub : ∀ s ∈ Icc (-1 : ℝ) 0, v s ≤ α * Real.exp c := fun s hs ↦ by
    have hmono := monotone_exp_mul_snd_monostableFlow h0 h1 hpos hK (1 / 2, α) hs.2
    simp only [mul_zero, Real.exp_zero, one_mul, ODE.globalSolution_zero] at hmono
    change Real.exp (c * s) * v s ≤ α at hmono
    have h1' : v s ≤ α * Real.exp (-(c * s)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; linarith
    exact h1'.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hs.1, hc_pos])) hα_pos.le)
  have hu_ub : ∀ r ∈ Icc (-1 : ℝ) 0, u r ≤ 3 / 4 := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rw [hu0]; norm_num
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ -v s) hlt
        (fun s _ ↦ (hasDerivAt_fst_monostableFlow hK _ s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hasDerivAt_fst_monostableFlow hK _ s)
      have hslope : -(α * Real.exp c) ≤ (u 0 - u r) / (0 - r) := by
        rw [← hξeq]; linarith [hv_ub ξ ⟨hr.1.trans hξ.1.le, hξ.2.le⟩]
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 0 - r), hu0] at hslope
      nlinarith [hr.1, mul_pos hα_pos (Real.exp_pos c)]
  have hex_neg : ∃ t ∈ Icc (-1 : ℝ) 0, v t < 0 := by
    by_contra hnot; push Not at hnot
    have hanti : AntitoneOn u (Icc (-1) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
        (ODE.continuous_globalSolution_apply _ hK _).fst.continuousOn
        (fun s _ ↦ (hasDerivAt_fst_monostableFlow hK _ s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [(hasDerivAt_fst_monostableFlow hK _ s).deriv]
          exact neg_nonpos.mpr (hnot s (interior_subset hs))
    have hderiv_w : ∀ s, HasDerivAt (fun r ↦ Real.exp (c * r) * v r)
        (Real.exp (c * s) * kppExt f (u s)) s := fun s ↦ by
      convert (hasDerivAt_exp_mul c s).mul (hasDerivAt_snd_monostableFlow hK _ s) using 1; ring
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Real.exp (c * r) * v r)
      (fun s ↦ Real.exp (c * s) * kppExt f (u s)) (by norm_num : (-1 : ℝ) < 0)
      (fun s _ ↦ (hderiv_w s).continuousAt.continuousWithinAt) (fun s _ ↦ hderiv_w s)
    have hξmem : ξ ∈ Icc (-1 : ℝ) 0 := Ioo_subset_Icc_self hξ
    have hfξ : m ≤ kppExt f (u ξ) := hm (u ξ)
      ⟨hu0 ▸ hanti hξmem (right_mem_Icc.mpr (by norm_num)) hξmem.2, hu_ub ξ hξmem⟩
    have hprod : Real.exp (-c) * m ≤ Real.exp (c * ξ) * kppExt f (u ξ) :=
      mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hξmem.1, hc_pos])) hfξ
        hm_pos.le (Real.exp_pos _).le
    rw [hξeq] at hprod
    simp only [mul_zero, Real.exp_zero, one_mul, hv0, mul_neg_one, sub_neg_eq_add,
      zero_add, div_one] at hprod
    linarith [mul_nonneg (Real.exp_pos (-c)).le (hnot (-1) (left_mem_Icc.mpr (by norm_num)))]
  obtain ⟨t, ht, hvt⟩ := hex_neg
  have ht_neg : t < 0 := lt_of_le_of_ne ht.2 fun h0' ↦ by rw [h0', hv0] at hvt; linarith
  exact ⟨α, ⟨hα_pos, min_le_left _ _⟩, t, ht_neg, hvt,
    fun r hr ↦ (hu_ub r ⟨ht.1.trans hr.1, hr.2⟩).trans_lt (by norm_num)⟩

private lemma monostableShootB_inter_nonempty {f : ℝ → ℝ} (h0 : f 0 = 0)
    {M : ℝ} (hM : 0 < M) (hdiv : ∀ s ∈ Ioc 0 1, f s / s ≤ M) {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f (2 * Real.sqrt M))) :
    (Ioc 0 ((2 * Real.sqrt M) / 4) ∩ monostableShootB hK).Nonempty := by
  set c := 2 * Real.sqrt M
  have hc_pos : 0 < c := mul_pos two_pos (Real.sqrt_pos.mpr hM)
  let u := fun s ↦ (ODE.globalSolution (monostableField f c) hK (1 / 2, c / 4) s).1
  let v := fun s ↦ (ODE.globalSolution (monostableField f c) hK (1 / 2, c / 4) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = c / 4 := by simp [v]
  have hsq : M = c ^ 2 / 4 := by
    have hc2 : c ^ 2 = 4 * M := by dsimp only [c]; rw [mul_pow, Real.sq_sqrt hM.le]; ring
    linarith
  have hderiv_q : ∀ t, HasDerivAt (fun s ↦ Real.exp (c * s) * (v s - c / 4))
      (Real.exp (c * t) * (kppExt f (u t) - M)) t := fun t ↦ by
    convert (hasDerivAt_exp_mul c t).mul ((hasDerivAt_snd_monostableFlow hK _ t).sub_const (c / 4))
      using 1
    rw [hsq]; ring
  have hanti_q : Antitone (fun s ↦ Real.exp (c * s) * (v s - c / 4)) :=
    antitone_of_deriv_nonpos (fun t ↦ (hderiv_q t).differentiableAt) fun t ↦ by
      rw [(hderiv_q t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (kppExt_le_of_div_le h0 hM.le hdiv _))
  have hv_lb : ∀ r ≤ 0, c / 4 ≤ v r := fun r hr ↦ by
    have h1' := hanti_q hr
    simp only [mul_zero, Real.exp_zero, hv0, sub_self, mul_zero] at h1'
    nlinarith [Real.exp_pos (c * r)]
  set t₀ := -(4 / c)
  have ht₀_neg : t₀ < 0 := neg_neg_of_pos (by positivity)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ -v s) ht₀_neg
    (fun s _ ↦ (hasDerivAt_fst_monostableFlow hK _ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_fst_monostableFlow hK _ s)
  have hslope : (u 0 - u t₀) / (0 - t₀) ≤ -(c / 4) := by
    rw [← hξeq]; linarith [hv_lb ξ hξ.2.le]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 0 - t₀), hu0] at hslope
  have hprod : -(c / 4) * (0 - t₀) = -1 := by dsimp only [t₀]; field_simp [hc_pos.ne']; ring
  exact ⟨c / 4, ⟨by positivity, le_rfl⟩, t₀, ht₀_neg, by linarith, fun r hr ↦
    (by positivity : (0 : ℝ) < c / 4).trans_le (hv_lb r hr.2)⟩

private lemma eventually_neg_nhdsLT_of_hasDerivAt_pos {g : ℝ → ℝ} {t₀ dg : ℝ}
    (hg : HasDerivAt g dg t₀) (ht₀ : g t₀ = 0) (hdg : 0 < dg) :
    ∀ᶠ t in 𝓝[<] t₀, g t < 0 := by
  have hslope : Tendsto (fun t ↦ (g t - g t₀) / (t - t₀)) (𝓝[<] t₀) (𝓝 dg) :=
    ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono t₀ fun _ hx ↦ ne_of_lt hx)).congr fun _ ↦ slope_def_field _ _ _
  filter_upwards [hslope.eventually (Ioi_mem_nhds hdg), self_mem_nhdsWithin] with t ht hlt
  rw [ht₀, sub_zero] at ht
  exact ((div_pos_iff.mp ht).resolve_left fun h ↦ not_lt_of_gt (sub_neg.mpr hlt) h.2).1

private lemma exists_lt_of_eventually_nhdsLT {g : ℝ → ℝ} {t₀ b : ℝ}
    (hg : ContinuousAt g t₀) (hb : g t₀ < b) {P : ℝ → Prop} (hP : ∀ᶠ t in 𝓝[<] t₀, P t) :
    ∃ t < t₀, P t ∧ ∀ r ∈ Icc t t₀, g r < b := by
  obtain ⟨δ, _, hball⟩ := Metric.eventually_nhds_iff.mp (hg.eventually (Iio_mem_nhds hb))
  obtain ⟨t, ⟨hPt, ht_gt⟩, ht_lt⟩ :=
    ((hP.and (Ioo_mem_nhdsLT (a := t₀ - δ) (by linarith))).and self_mem_nhdsWithin).exists
  exact ⟨t, ht_lt, hPt, fun r hr ↦
    hball (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]; linarith [hr.1, ht_gt.1])⟩

private lemma monostableFlow_backward_invariance {f : ℝ → ℝ} (h1 : f 1 = 0)
    (hpos : ∀ s ∈ Ioo 0 1, 0 < f s) {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (monostableField f c))
    {α : ℝ} (hα : α ∈ Ioc 0 (c / 4))
    (hαA : α ∉ monostableShootA hK) (hαB : α ∉ monostableShootB hK) :
    ∀ t ≤ 0,
      0 < (ODE.globalSolution (monostableField f c) hK (1 / 2, α) t).2 ∧
      (ODE.globalSolution (monostableField f c) hK (1 / 2, α) t).1 < 1 := by
  let u := fun s ↦ (ODE.globalSolution (monostableField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (monostableField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hu_cont : Continuous u := (ODE.continuous_globalSolution_apply _ hK _).fst
  have hv_cont : Continuous v := (ODE.continuous_globalSolution_apply _ hK _).snd
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t | t ≤ 0 ∧ (v t ≤ 0 ∨ 1 ≤ u t)}
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hbad⟩ := hnot
    exact ⟨t, ht, if hv : v t ≤ 0 then Or.inl hv else Or.inr (hbad (not_le.mp hv))⟩
  have hSbdd : BddAbove S := ⟨0, fun t ht ↦ ht.1⟩
  have hSclosed : IsClosed S := isClosed_Iic.inter
    ((isClosed_le hv_cont continuous_const).union (isClosed_le continuous_const hu_cont))
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hSclosed.csSup_mem hSne hSbdd
  have ht₀_neg : t₀ < 0 := lt_of_le_of_ne ht₀_mem.1 fun h0' ↦ by
    rcases ht₀_mem.2 with hv | hu
    · rw [h0', hv0] at hv; linarith [hα.1]
    · rw [h0', hu0] at hu; norm_num at hu
  have hgood : ∀ r ∈ Ioc t₀ 0, 0 < v r ∧ u r < 1 := fun r hr ↦ by
    have hr_not : r ∉ S := fun hmem ↦ not_le_of_gt hr.1 (le_csSup hSbdd hmem)
    simp only [S, mem_ofPred_eq, not_and, not_or, not_le] at hr_not
    exact hr_not hr.2
  have hv₀_nn : 0 ≤ v t₀ := ge_of_tendsto
    (hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioc_mem_nhdsGT ht₀_neg] with r hr; exact (hgood r hr).1.le)
  have hu₀_le : u t₀ ≤ 1 := le_of_tendsto
    (hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioc_mem_nhdsGT ht₀_neg] with r hr; exact (hgood r hr).2.le)
  have hu_anti_seg : AntitoneOn u (Icc t₀ 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ 0) hu_cont.continuousOn
      (fun s _ ↦ (hasDerivAt_fst_monostableFlow hK _ s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hasDerivAt_fst_monostableFlow hK _ s).deriv]
        exact neg_nonpos.mpr (hgood s ⟨hs.1, hs.2.le⟩).1.le
  have hu₀_ge : 1 / 2 ≤ u t₀ :=
    hu0 ▸ hu_anti_seg (left_mem_Icc.mpr ht₀_neg.le) (right_mem_Icc.mpr ht₀_neg.le) ht₀_neg.le
  by_cases hv_zero : v t₀ = 0
  · by_cases hu_one : u t₀ = 1
    · have hconst : ∀ s : ℝ,
          HasDerivAt (fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ))) (monostableField f c (1, 0)) s :=
        fun s ↦ by
          rw [show monostableField f c (1, 0) = (0, 0) by simp [monostableField, h1]]
          exact hasDerivAt_const s ((1 : ℝ), (0 : ℝ))
      have hflow := ODE.globalSolution_add (monostableField f c) hK (1 / 2, α) t₀ (-t₀)
      rw [add_neg_cancel, ODE.globalSolution_zero,
        show ODE.globalSolution (monostableField f c) hK (1 / 2, α) t₀ = (1, 0) from
          Prod.ext hu_one hv_zero,
        ← ODE.eq_globalSolution (monostableField f c) hK hconst] at hflow
      have hfst := congrArg Prod.fst hflow; norm_num at hfst
    · have hu₀_lt : u t₀ < 1 := lt_of_le_of_ne hu₀_le hu_one
      have hv'_pos : 0 < kppExt f (u t₀) - c * v t₀ := by
        rw [hv_zero, mul_zero, sub_zero, kppExt_of_mem_Icc ⟨by linarith, hu₀_lt.le⟩]
        exact hpos (u t₀) ⟨by linarith, hu₀_lt⟩
      obtain ⟨t, ht_lt, hv_t, hu_seg⟩ := exists_lt_of_eventually_nhdsLT
        hu_cont.continuousAt hu₀_lt (eventually_neg_nhdsLT_of_hasDerivAt_pos
          (hasDerivAt_snd_monostableFlow hK (1 / 2, α) t₀) hv_zero hv'_pos)
      exact hαA ⟨t, ht_lt.trans ht₀_neg, hv_t, fun r hr ↦
        if hle : r ≤ t₀ then hu_seg r ⟨hr.1, hle⟩ else (hgood r ⟨lt_of_not_ge hle, hr.2⟩).2⟩
  · have hv₀_pos : 0 < v t₀ := lt_of_le_of_ne hv₀_nn (Ne.symm hv_zero)
    have hu_one : u t₀ = 1 :=
      le_antisymm hu₀_le (ht₀_mem.2.resolve_left (not_le_of_gt hv₀_pos))
    have hev_1mu := eventually_neg_nhdsLT_of_hasDerivAt_pos
      ((hasDerivAt_fst_monostableFlow hK (1 / 2, α) t₀).const_sub 1)
      (sub_eq_zero.mpr hu_one.symm) (by linarith)
    have hev_u : ∀ᶠ t in 𝓝[<] t₀, 1 < u t :=
      hev_1mu.mono fun t ht ↦ by dsimp only [u]; linarith
    obtain ⟨t, ht_lt, hu_t, hv_seg⟩ := exists_lt_of_eventually_nhdsLT
      hv_cont.continuousAt.neg (by linarith : -v t₀ < 0) hev_u
    exact hαB ⟨t, ht_lt.trans ht₀_neg, hu_t, fun r hr ↦ by
      rcases le_or_gt r t₀ with hle | hgt
      · have hneg := hv_seg r ⟨hr.1, hle⟩
        simp only [Pi.neg_apply] at hneg
        linarith
      · exact (hgood r ⟨hgt, hr.2⟩).1⟩

/-- **Parameterized shooting existence of monostable traveling fronts.**
Let `f ∈ C¹([0, 1])` satisfy `f 0 = f 1 = 0`, `f > 0` on `(0, 1)`, and the uniform secant bound
`f s / s ≤ M` on `(0, 1]` for some `M > 0`. Then `f` admits a `C²` traveling front `φ` of speed
`2 * √M` normalized by `φ 0 = 1 / 2`. -/
theorem exists_isTravelingFront_of_div_le {f : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hpos : ∀ s ∈ Ioo 0 1, 0 < f s) {M : ℝ} (hM : 0 < M)
    (hdiv : ∀ s ∈ Ioc 0 1, f s / s ≤ M) :
    ∃ φ : ℝ → ℝ, IsTravelingFront f (2 * Real.sqrt M) φ ∧ φ 0 = 1 / 2 := by
  set c := 2 * Real.sqrt M
  have hc_pos : 0 < c := mul_pos two_pos (Real.sqrt_pos.mpr hM)
  obtain ⟨K, hK⟩ := lipschitzWith_monostableField hcd h0 h1 c
  have hex_star : ∃ α ∈ Ioc 0 (c / 4),
      α ∉ monostableShootA hK ∧ α ∉ monostableShootB hK := by
    by_contra hnot; push Not at hnot
    have hcov : Ioc 0 (c / 4) ⊆ monostableShootA hK ∪ monostableShootB hK := fun α hα ↦ by
      by_cases hA : α ∈ monostableShootA hK
      · exact Or.inl hA
      · exact Or.inr (hnot α hα hA)
    obtain ⟨α, -, hαA, hαB⟩ := isPreconnected_Ioc (a := (0 : ℝ)) (b := c / 4) _ _
      (isOpen_monostableShootA hK) (isOpen_monostableShootB hK) hcov
      (monostableShootA_inter_nonempty hcd h0 h1 hpos hM hK)
      (monostableShootB_inter_nonempty h0 hM hdiv hK)
    exact Set.disjoint_left.mp (disjoint_monostableShootA_B hK) hαA hαB
  obtain ⟨α, hα, hαA, hαB⟩ := hex_star
  let u := fun s ↦ (ODE.globalSolution (monostableField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (monostableField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  obtain ⟨hfwd, htend_top⟩ := monostableFlow_forward_behavior hcd h0 h1 hpos hM hdiv hK hα
  have hbwd := monostableFlow_backward_invariance h1 hpos hK hα hαA hαB
  have hv_all : ∀ t : ℝ, 0 < v t := fun t ↦
    if ht : 0 ≤ t then (hfwd t ht).2.2.1 else (hbwd t (le_of_not_ge ht)).1
  have hu_strictAnti : StrictAnti u := strictAnti_of_deriv_neg fun t ↦ by
    rw [(hasDerivAt_fst_monostableFlow hK _ t).deriv]; exact neg_neg_of_pos (hv_all t)
  have hu_Ioo : ∀ t : ℝ, u t ∈ Ioo 0 1 := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact ⟨(hfwd t ht).1, (hfwd t ht).2.1.trans_lt (by norm_num)⟩
    · exact ⟨by linarith [hu0 ▸ hu_strictAnti.antitone ht], (hbwd t ht).2⟩
  have htend_bot : Tendsto u atBot (𝓝 1) := by
    have hbdd_top : BddAbove (range fun t : ℝ ↦ u (-t)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact (hu_Ioo (-t)).2.le⟩
    set L := ⨆ t : ℝ, u (-t)
    have htendL : Tendsto (fun t : ℝ ↦ u (-t)) atTop (𝓝 L) :=
      tendsto_atTop_ciSup (fun _ _ hab ↦ hu_strictAnti.antitone (neg_le_neg hab)) hbdd_top
    have hL_ge : 1 / 2 ≤ L := by
      simpa [hu0] using le_ciSup hbdd_top 0
    have hL_le : L ≤ 1 := ciSup_le fun t ↦ (hu_Ioo (-t)).2.le
    have hL_one : L = 1 := by
      by_contra hne
      obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt hcd hpos
        (by norm_num) hL_ge (lt_of_le_of_ne hL_le hne)
      set T := -((c + α + 1) / m)
      have hT_neg : T < 0 := neg_neg_of_pos (div_pos (by linarith [hα.1]) hm_pos)
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ v r - c * u r)
        (fun s ↦ kppExt f (u s)) hT_neg
        (fun s _ ↦
          (hasDerivAt_snd_sub_mul_fst_monostableFlow hK _ s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hasDerivAt_snd_sub_mul_fst_monostableFlow hK _ s)
      have hfξ : m ≤ kppExt f (u ξ) := hm (u ξ)
        ⟨hu0 ▸ hu_strictAnti.antitone hξ.2.le, by simpa using le_ciSup hbdd_top (-ξ)⟩
      rw [hξeq, le_div_iff₀ (by linarith : (0 : ℝ) < 0 - T), hv0, hu0] at hfξ
      have hmT : m * (0 - T) = c + α + 1 := by dsimp only [T]; field_simp [hm_pos.ne']; ring
      nlinarith [(hu_Ioo T).2, hv_all T]
    rw [hL_one] at htendL
    simpa [Function.comp_def] using htendL.comp tendsto_neg_atBot_atTop
  exact ⟨u, (isTravelingFront_iff f c u).mpr ⟨contDiff_fst_monostableFlow hcd h0 h1 hK _, hu_Ioo,
    hu_strictAnti, htend_bot, htend_top, ode_fst_monostableFlow hK _⟩, hu0⟩

/-- **Existence of a minimal-speed traveling front for weak Fisher--KPP reactions.**
Every weak Fisher--KPP nonlinearity `f` admits a `C²` traveling front `φ` of minimal speed
`kppMinimalSpeed f` normalized by `φ 0 = 1 / 2`. -/
theorem exists_isTravelingFront_minimalSpeed_of_isWeakFisherKPP {f : ℝ → ℝ}
    (hf : IsWeakFisherKPP f) :
    ∃ φ : ℝ → ℝ, IsTravelingFront f (kppMinimalSpeed f) φ ∧ φ 0 = 1 / 2 := by
  rw [kppMinimalSpeed_def]
  exact exists_isTravelingFront_of_div_le hf.contDiffOn hf.map_zero hf.map_one
    (fun _ hs ↦ hf.pos_of_mem_Ioo hs) hf.derivWithin_pos fun _ hs ↦ hf.div_le_kppDerivZero hs

/-- The canonical minimal-speed weak Fisher--KPP traveling front associated with `f`, normalized by
`weakKppFront f 0 = 1 / 2` when `IsWeakFisherKPP f`, and identically `0` otherwise. -/
def weakKppFront (f : ℝ → ℝ) : ℝ → ℝ :=
  @dite _ (IsWeakFisherKPP f) (Classical.propDecidable _)
    (fun hf ↦ (exists_isTravelingFront_minimalSpeed_of_isWeakFisherKPP hf).choose)
    (fun _ ↦ fun _ ↦ 0)

theorem isTravelingFront_weakKppFront {f : ℝ → ℝ} (hf : IsWeakFisherKPP f) :
    IsTravelingFront f (kppMinimalSpeed f) (weakKppFront f) := by
  rw [weakKppFront, dite_eq_left hf]
  exact (exists_isTravelingFront_minimalSpeed_of_isWeakFisherKPP hf).choose_spec.1

@[grind =]
theorem weakKppFront_zero {f : ℝ → ℝ} (hf : IsWeakFisherKPP f) : weakKppFront f 0 = 1 / 2 := by
  rw [weakKppFront, dite_eq_left hf]
  exact (exists_isTravelingFront_minimalSpeed_of_isWeakFisherKPP hf).choose_spec.2

/-- Existence of a traveling front of speed `c ≥ kppMinimalSpeed f` for every compact monostable
reaction `f`. -/
theorem exists_isTravelingFront_of_isCompactMonostable {f : ℝ → ℝ}
    (hf : IsCompactMonostable f) :
    ∃ c ≥ kppMinimalSpeed f, ∃ φ : ℝ → ℝ, IsTravelingFront f c φ ∧ φ 0 = 1 / 2 := by
  obtain ⟨M, hM, hdiv⟩ := hf.exists_div_le
  obtain ⟨φ, hφ, hφ0⟩ := exists_isTravelingFront_of_div_le hf.contDiffOn hf.map_zero hf.map_one
    (fun _ hs ↦ hf.pos_of_mem_Ioo hs) hM hdiv
  exact ⟨2 * Real.sqrt M, minimalSpeed_le_of_isTravelingFront hf hφ, φ, hφ, hφ0⟩

end MonostableShooting

/-! ### General uniqueness up to translation -/

section MonostableUniqueness

private lemma continuousAt_invFun_front {f : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTravelingFront f c φ) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    ContinuousAt (Function.invFun φ) y := by
  set g := Function.invFun φ
  have hfg : ∀ z ∈ Ioo 0 1, φ (g z) = z := fun z hz ↦
    Function.invFun_eq (show z ∈ range φ by rwa [hφ.range_eq_Ioo])
  rw [Metric.continuousAt_iff]
  intro ε hε
  set t := g y
  have ht : φ t = y := hfg y hy
  have hlo : φ (t + ε / 2) < y := ht ▸ hφ.strictAnti (by linarith)
  have hhi : y < φ (t - ε / 2) := ht ▸ hφ.strictAnti (by linarith)
  set δ := min (y - φ (t + ε / 2)) (φ (t - ε / 2) - y)
  refine ⟨δ, lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi), fun z hz ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hz ⊢
  have hz_lo : φ (t + ε / 2) < z := by
    linarith [min_le_left (y - φ (t + ε / 2)) (φ (t - ε / 2) - y)]
  have hz_hi : z < φ (t - ε / 2) := by
    linarith [min_le_right (y - φ (t + ε / 2)) (φ (t - ε / 2) - y)]
  have hz_mem : z ∈ Ioo 0 1 := ⟨(hφ.mem_Ioo _).1.trans hz_lo, hz_hi.trans (hφ.mem_Ioo _).2⟩
  have hgz_lt : g z < t + ε / 2 := by
    by_contra hnot; push Not at hnot; linarith [hfg z hz_mem ▸ hφ.strictAnti.antitone hnot]
  have hgz_gt : t - ε / 2 < g z := by
    by_contra hnot; push Not at hnot; linarith [hfg z hz_mem ▸ hφ.strictAnti.antitone hnot]
  constructor <;> linarith

private lemma hasDerivAt_phaseSpeed {f : ℝ → ℝ} (hpos : ∀ s ∈ Ioo 0 1, 0 < f s)
    {c : ℝ} {φ : ℝ → ℝ} (hφ : IsTravelingFront f c φ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fun y ↦ -deriv φ (Function.invFun φ y))
      (c - f u / (-deriv φ (Function.invFun φ u))) u := by
  set g := Function.invFun φ
  have hfg : ∀ᶠ y in 𝓝 u, φ (g y) = y :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun y hy ↦
      Function.invFun_eq (show y ∈ range φ by rwa [hφ.range_eq_Ioo])
  have hgu : φ (g u) = u := Function.invFun_eq (show u ∈ range φ by rwa [hφ.range_eq_Ioo])
  have hd_neg : deriv φ (g u) < 0 := deriv_neg_of_isTravelingFront_of_pos_on_Ioo hφ hpos (g u)
  have hg_deriv : HasDerivAt g (deriv φ (g u))⁻¹ u :=
    (hφ.differentiable (g u)).hasDerivAt.of_local_left_inverse
      (continuousAt_invFun_front hφ hu) hd_neg.ne hfg
  have hcomp : HasDerivAt (fun y ↦ -deriv φ (g y))
      (-deriv (deriv φ) (g u) * (deriv φ (g u))⁻¹) u :=
    (hφ.differentiable_deriv (g u)).hasDerivAt.neg.comp u hg_deriv
  have hode := hφ.ode (g u)
  rw [hgu, kppExt_of_mem_Icc (Ioo_subset_Icc_self hu)] at hode
  have hval : -deriv (deriv φ) (g u) * (deriv φ (g u))⁻¹ = c - f u / (-deriv φ (g u)) := by
    have hne : deriv φ (g u) ≠ 0 := hd_neg.ne
    have hne' : -deriv φ (g u) ≠ 0 := neg_ne_zero.mpr hne
    field_simp [hne, hne']; linarith
  rwa [hval] at hcomp

private lemma neg_deriv_zero_le_of_pos_on_Ioo {f : ℝ → ℝ} (hpos : ∀ s ∈ Ioo 0 1, 0 < f s)
    {c : ℝ} {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : IsTravelingFront f c ψ₁) (hψ₂ : IsTravelingFront f c ψ₂)
    (hz₁ : ψ₁ 0 = 1 / 2) (hz₂ : ψ₂ 0 = 1 / 2) :
    -deriv ψ₁ 0 ≤ -deriv ψ₂ 0 := by
  by_contra hlt; push Not at hlt
  let V₁ : ℝ → ℝ := fun u ↦ -deriv ψ₁ (Function.invFun ψ₁ u)
  let V₂ : ℝ → ℝ := fun u ↦ -deriv ψ₂ (Function.invFun ψ₂ u)
  let D : ℝ → ℝ := fun u ↦ V₁ u - V₂ u
  have hV_pos : ∀ u ∈ Ioo 0 1, 0 < V₁ u ∧ 0 < V₂ u := fun u _ ↦
    ⟨neg_pos.mpr (deriv_neg_of_isTravelingFront_of_pos_on_Ioo hψ₁ hpos _),
      neg_pos.mpr (deriv_neg_of_isTravelingFront_of_pos_on_Ioo hψ₂ hpos _)⟩
  have hD_half : 0 < D (1 / 2) := by
    have h1' := hz₁ ▸ Function.leftInverse_invFun hψ₁.strictAnti.injective 0
    have h2' := hz₂ ▸ Function.leftInverse_invFun hψ₂.strictAnti.injective 0
    dsimp only [D, V₁, V₂]; rw [h1', h2']; linarith
  have hD_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt D (f u / (V₁ u * V₂ u) * D u) u := fun u hu ↦ by
    have hsub := (hasDerivAt_phaseSpeed hpos hψ₁ hu).fun_sub (hasDerivAt_phaseSpeed hpos hψ₂ hu)
    have hval : c - f u / V₁ u - (c - f u / V₂ u) = f u / (V₁ u * V₂ u) * D u := by
      have h1' : V₁ u ≠ 0 := (hV_pos u hu).1.ne'
      have h2' : V₂ u ≠ 0 := (hV_pos u hu).2.ne'
      dsimp only [D]; field_simp [h1', h2']; ring
    rwa [hval] at hsub
  have hD_cont : ContinuousOn D (Ico (1 / 2) 1) := fun u hu ↦
    (hD_deriv u ⟨by linarith [hu.1], hu.2⟩).continuousAt.continuousWithinAt
  have hD_pos : ∀ u ∈ Ico (1 / 2) 1, 0 < D u := fun u₁ hu₁ ↦ by
    by_contra hnot; push Not at hnot
    have hsub : Icc (1 / 2) u₁ ⊆ Ico (1 / 2) 1 := fun u hu ↦ ⟨hu.1, hu.2.trans_lt hu₁.2⟩
    obtain ⟨u₀, hu₀, hDu₀, hDnn⟩ := exists_first_zero_of_continuousOn
      (hD_cont.mono hsub) hD_half ⟨u₁, right_mem_Icc.mpr hu₁.1, hnot⟩
    have hmono : MonotoneOn D (Icc (1 / 2) u₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) u₀)
        (hD_cont.mono fun u hu ↦ hsub ⟨hu.1, hu.2.trans hu₀.2⟩)
        (fun u hu ↦ (hD_deriv u ⟨by linarith [(interior_subset hu).1],
          ((interior_subset hu).2.trans hu₀.2).trans_lt hu₁.2⟩
          ).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          have hum := interior_subset hu
          have huoo : u ∈ Ioo 0 1 := ⟨by linarith [hum.1], (hum.2.trans hu₀.2).trans_lt hu₁.2⟩
          rw [(hD_deriv u huoo).deriv]
          exact mul_nonneg (div_nonneg (hpos u huoo).le
            (mul_pos (hV_pos u huoo).1 (hV_pos u huoo).2).le) (hDnn u hum)
    linarith [hmono (left_mem_Icc.mpr hu₀.1.le) (right_mem_Icc.mpr hu₀.1.le) hu₀.1.le]
  have hD_mono : MonotoneOn D (Ico (1 / 2) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2) 1) hD_cont
      (fun u hu ↦ (hD_deriv u ⟨by linarith [(interior_subset hu).1], (interior_subset hu).2⟩
        ).differentiableAt.differentiableWithinAt) fun u hu ↦ by
        have hum := interior_subset hu
        have huoo : u ∈ Ioo 0 1 := ⟨by linarith [hum.1], hum.2⟩
        rw [(hD_deriv u huoo).deriv]
        exact mul_nonneg (div_nonneg (hpos u huoo).le
          (mul_pos (hV_pos u huoo).1 (hV_pos u huoo).2).le) (hD_pos u hum).le
  set d := D (1 / 2)
  have hslope_le : ∀ t ≤ 0, deriv ψ₁ t ≤ -d := fun t ht ↦ by
    have hut : ψ₁ t ∈ Ico (1 / 2) 1 := ⟨hz₁ ▸ hψ₁.strictAnti.antitone ht, (hψ₁.mem_Ioo t).2⟩
    have hDt : d ≤ D (ψ₁ t) := hD_mono ⟨le_rfl, by norm_num⟩ hut hut.1
    have hV1t : V₁ (ψ₁ t) = -deriv ψ₁ t := by
      dsimp only [V₁]; rw [Function.leftInverse_invFun hψ₁.strictAnti.injective t]
    have hV2t : 0 < V₂ (ψ₁ t) := (hV_pos (ψ₁ t) ⟨by linarith [hut.1], hut.2⟩).2
    dsimp only [D] at hDt; linarith
  set T := -(1 / d)
  have hT_neg : T < 0 := neg_neg_of_pos (by positivity)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope ψ₁ (deriv ψ₁) hT_neg
    hψ₁.continuous.continuousOn (fun s _ ↦ (hψ₁.differentiable s).hasDerivAt)
  have h1' : (ψ₁ 0 - ψ₁ T) / (0 - T) ≤ -d := hξeq ▸ hslope_le ξ hξ.2.le
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 0 - T), hz₁] at h1'
  have hprod : -d * (0 - T) = -1 := by dsimp only [T]; field_simp [hD_half.ne']; ring
  rw [hprod] at h1'; linarith [(hψ₁.mem_Ioo T).2]

private lemma hasDerivAt_monostableField_pair {f : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTravelingFront f c φ) (t : ℝ) :
    HasDerivAt (fun r ↦ (φ r, -deriv φ r)) (monostableField f c (φ t, -deriv φ t)) t := by
  have h1 : HasDerivAt φ (monostableField f c (φ t, -deriv φ t)).1 t := by
    simpa [monostableField] using (hφ.differentiable t).hasDerivAt
  have h2 : HasDerivAt (fun r ↦ -deriv φ r) (monostableField f c (φ t, -deriv φ t)).2 t := by
    convert (hφ.differentiable_deriv t).hasDerivAt.neg using 1
    dsimp only [monostableField]; linarith [hφ.ode t]
  exact h1.prodMk h2

/-- **Uniqueness up to translation for general monostable traveling fronts.**
Let `f ∈ C¹([0, 1])` satisfy `f 0 = f 1 = 0` and `f > 0` on `(0, 1)`. Any two traveling fronts
`ψ₁, ψ₂` of the same speed `c` with `ψ₁ s₀ = 1 / 2` and `ψ₂ 0 = 1 / 2` satisfy
`ψ₁ (s + s₀) = ψ₂ s` for all `s : ℝ`. -/
theorem eq_shift_of_isTravelingFront_of_pos_on_Ioo {f : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hpos : ∀ s ∈ Ioo 0 1, 0 < f s) {c : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsTravelingFront f c ψ₁) (hψ₂ : IsTravelingFront f c ψ₂)
    {s₀ : ℝ} (hs₀ : ψ₁ s₀ = 1 / 2) (h₂0 : ψ₂ 0 = 1 / 2) (s : ℝ) :
    ψ₁ (s + s₀) = ψ₂ s := by
  let φ₁ := fun t ↦ ψ₁ (t + s₀)
  have h₁ : IsTravelingFront f c φ₁ := hψ₁.shift s₀
  have h0₁ : φ₁ 0 = 1 / 2 := by simpa [φ₁] using hs₀
  have hderiv_eq : deriv φ₁ 0 = deriv ψ₂ 0 := by
    linarith [neg_deriv_zero_le_of_pos_on_Ioo hpos h₁ hψ₂ h0₁ h₂0,
      neg_deriv_zero_le_of_pos_on_Ioo hpos hψ₂ h₁ h₂0 h0₁]
  obtain ⟨K, hK⟩ := lipschitzWith_monostableField hcd h0 h1 c
  have heq₁ := ODE.eq_globalSolution (monostableField f c) hK (hasDerivAt_monostableField_pair h₁)
  have heq₂ := ODE.eq_globalSolution (monostableField f c) hK (hasDerivAt_monostableField_pair hψ₂)
  have hinit : (φ₁ 0, -deriv φ₁ 0) = (ψ₂ 0, -deriv ψ₂ 0) :=
    Prod.ext (h0₁.trans h₂0.symm) (by rw [hderiv_eq])
  rw [hinit, ← heq₂] at heq₁
  exact congrArg Prod.fst (congrFun heq₁ s)

/-- Uniqueness up to translation for the minimal-speed weak Fisher--KPP front `weakKppFront f`. -/
theorem eq_shift_weakKppFront_of_isWeakFisherKPP {f : ℝ → ℝ} (hf : IsWeakFisherKPP f)
    {ψ : ℝ → ℝ} (hψ : IsTravelingFront f (kppMinimalSpeed f) ψ) {s₀ : ℝ}
    (hs₀ : ψ s₀ = 1 / 2) (s : ℝ) :
    ψ (s + s₀) = weakKppFront f s :=
  eq_shift_of_isTravelingFront_of_pos_on_Ioo hf.contDiffOn hf.map_zero hf.map_one
    (fun _ hs ↦ hf.pos_of_mem_Ioo hs) hψ (isTravelingFront_weakKppFront hf) hs₀
    (weakKppFront_zero hf) s

/-- For any Fisher--KPP nonlinearity `f`, `weakKppFront f` agrees with `kppFront f` everywhere. -/
theorem weakKppFront_eq_kppFront {f : ℝ → ℝ} (hf : IsFisherKPP f) (s : ℝ) :
    weakKppFront f s = kppFront f s := by
  have hweak := isWeakFisherKPP_of_isFisherKPP hf
  simpa using eq_shift_kppFront_of_isTravelingFront hf
    (isTravelingFront_weakKppFront hweak) (weakKppFront_zero hweak) s

end MonostableUniqueness

/-! ### Concrete witnesses and strict separation examples -/

section SeparationWitnesses

/-- The classical logistic reaction `s ↦ s * (1 - s)` is a weak Fisher--KPP nonlinearity. -/
theorem isWeakFisherKPP_logistic : IsWeakFisherKPP (fun s : ℝ ↦ s * (1 - s)) :=
  isWeakFisherKPP_of_isFisherKPP isFisherKPP_logistic

/-- Strict separation `IsFisherKPP ⊊ IsWeakFisherKPP`: the polynomial
`s ↦ s * (1 - s) * (1 - 4 * s + 6 * s ^ 2)` satisfies `IsWeakFisherKPP` with `kppDerivZero = 1`,
yet fails monotonicity of `s ↦ f s / s` between `1 / 3` and `2 / 3`, and admits a minimal-speed
traveling front of speed `2`. -/
theorem exists_isWeakFisherKPP_not_isFisherKPP :
    ∃ f : ℝ → ℝ, IsWeakFisherKPP f ∧ ¬ IsFisherKPP f ∧
      IsTravelingFront f 2 (weakKppFront f) ∧ weakKppFront f 0 = 1 / 2 := by
  let f : ℝ → ℝ := fun s ↦ s * (1 - s) * (1 - 4 * s + 6 * s ^ 2)
  have hderiv : kppDerivZero f = 1 := by
    rw [show f = fun s ↦ s * ((1 - s) * (1 - 4 * s + 6 * s ^ 2)) from funext fun s ↦ by ring,
      kppDerivZero_mul_id (by fun_prop)]; norm_num
  have hf_weak : IsWeakFisherKPP f := by
    refine ⟨?_, by norm_num [f], by norm_num [f], ?_, ?_⟩
    · exact (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)).mul
        ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).add
          (contDiffOn_const.mul (contDiffOn_id.pow 2)))
    · intro s hs
      have hq : 0 < 1 - 4 * s + 6 * s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 3)]
      exact mul_pos (mul_pos hs.1 (sub_pos.mpr hs.2)) hq
    · intro s hs
      rw [hderiv]; dsimp only [f]; rw [mul_assoc, mul_div_cancel_left₀ _ hs.1.ne']
      nlinarith [hs.1, sq_nonneg (s - 5 / 6)]
  have hnot : ¬ IsFisherKPP f := fun hf ↦ by
    have hanti :=
      hf.antitoneOn_div (a := 1 / 3) (by norm_num) (b := 2 / 3) (by norm_num) (by norm_num)
    dsimp only [f] at hanti; norm_num at hanti
  have hspeed : kppMinimalSpeed f = 2 := by rw [kppMinimalSpeed_def, hderiv, Real.sqrt_one, mul_one]
  refine ⟨f, hf_weak, hnot, ?_, weakKppFront_zero hf_weak⟩
  simpa [hspeed] using isTravelingFront_weakKppFront hf_weak

/-- Strict separation `IsWeakFisherKPP ⊊ IsCompactMonostable`: the polynomial
`s ↦ s * (1 - s) * (1 + 4 * s)` satisfies `IsCompactMonostable` with `kppDerivZero = 1`, violates
`f s / s ≤ kppDerivZero f` at `s = 1 / 2`, and admits a traveling front of speed `c ≥ 2`. -/
theorem exists_isCompactMonostable_not_isWeakFisherKPP :
    ∃ f : ℝ → ℝ, IsCompactMonostable f ∧ ¬ IsWeakFisherKPP f ∧
      ∃ c ≥ 2, ∃ φ : ℝ → ℝ, IsTravelingFront f c φ ∧ φ 0 = 1 / 2 := by
  let f : ℝ → ℝ := fun s ↦ s * (1 - s) * (1 + 4 * s)
  have hderiv : kppDerivZero f = 1 := by
    rw [show f = fun s ↦ s * ((1 - s) * (1 + 4 * s)) from funext fun s ↦ by ring,
      kppDerivZero_mul_id (by fun_prop)]; norm_num
  have hf_cm : IsCompactMonostable f := by
    refine ⟨?_, by norm_num [f], by norm_num [f], ?_, ?_⟩
    · exact (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)).mul
        (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
    · exact fun s hs ↦ mul_pos (mul_pos hs.1 (sub_pos.mpr hs.2)) (by linarith [hs.1])
    · rw [hderiv]; norm_num
  have hnot : ¬ IsWeakFisherKPP f := fun hf ↦ by
    have hdiv := hf.div_le_kppDerivZero (s := 1 / 2) (by norm_num)
    rw [hderiv] at hdiv; dsimp only [f] at hdiv; norm_num at hdiv
  have hspeed : kppMinimalSpeed f = 2 := by rw [kppMinimalSpeed_def, hderiv, Real.sqrt_one, mul_one]
  refine ⟨f, hf_cm, hnot, ?_⟩
  simpa [hspeed] using exists_isTravelingFront_of_isCompactMonostable hf_cm

/-- The superlinear monostable reaction `s ↦ s ^ 2 * (1 - s)` is not compact monostable because
its right-hand derivative at `0` vanishes. -/
theorem not_isCompactMonostable_superlinear :
    ¬ IsCompactMonostable (fun s : ℝ ↦ s ^ 2 * (1 - s)) := by
  intro hf
  have h0 : kppDerivZero (fun s : ℝ ↦ s ^ 2 * (1 - s)) = 0 := by
    rw [show (fun s : ℝ ↦ s ^ 2 * (1 - s)) = fun s ↦ s * (s * (1 - s)) from funext fun s ↦ by ring,
      kppDerivZero_mul_id (by fun_prop)]; norm_num
  linarith [hf.derivWithin_pos]

end SeparationWitnesses

end PDE
