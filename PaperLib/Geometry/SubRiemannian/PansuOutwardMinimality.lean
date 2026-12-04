module

public import PaperLib.Geometry.SubRiemannian.QuantitativeOutwardMinimality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pansu Balls in Class `ℬ` and Quantitative Outward Minimality in `ℍ¹`

Membership of the Pansu ball `pansuBall R` (`R > 0`) in the horizontal calibration class `ℬ`
(`IsClassB`) with constant horizontal mean curvature `δ = H₀ = 2 / R`, together with global
outward minimality and quantitative outward-minimizing inequalities for `pansuBall R`:

- `isClassB_pansuBall`: `IsClassB (pansuBall R) (2 / R) (2 / R)` for `R > 0`.
- `isOutwardMinimizing_pansuBall` and `isOutwardMinimizing_symmLeftMul_pansuBall`.
- `horizPerim_inter_pansuBall_le`: `P_ℍ(G ∩ B_P^R) ≤ P_ℍ(G)`.
- `pansuBall_horizPerim_ge_add_volume_sdiff` and
  `pansuBall_horizPerim_ge_inter_add_volume_sdiff`.

## Main declarations

- `Heisenberg.isClassB_pansuBall`, `Heisenberg.isOutwardMinimizing_pansuBall`,
  `Heisenberg.isOutwardMinimizing_symmLeftMul_pansuBall`,
  `Heisenberg.horizPerim_inter_pansuBall_le`,
  `Heisenberg.pansuBall_horizPerim_ge_add_volume_sdiff`,
  `Heisenberg.pansuBall_horizPerim_ge_inter_add_volume_sdiff`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Real

noncomputable section

namespace Heisenberg

/-! ### 1. Pansu Balls in Class `ℬ` and Quantitative Outward Minimality -/

section PansuClassB

private def pansuAngleMap (α : ℝ) : ℝ := (2 * α + Real.sin (2 * α)) / 8

private lemma hasDerivAt_pansuAngleMap (α : ℝ) :
    HasDerivAt pansuAngleMap ((Real.cos α) ^ 2 / 2) α := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 α := by
    simpa using (hasDerivAt_id α).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (2 * Real.cos (2 * α)) α := by
    have hs := (Real.hasDerivAt_sin (2 * α)).comp α h1
    refine hs.congr_deriv ?_; ring
  refine (((h1.add h2).div_const 8)).congr_deriv ?_
  rw [Real.cos_two_mul]; ring

private lemma pansuAngleMap_neg (α : ℝ) : pansuAngleMap (-α) = -pansuAngleMap α := by
  simp [pansuAngleMap, Real.sin_neg]; ring

private lemma pansuAngleMap_eq_pansuProfile {α : ℝ} (h0 : 0 ≤ α) (hpi : α ≤ π / 2) :
    pansuAngleMap α = pansuProfile 1 (Real.cos α) := by
  rw [pansuProfile_def, div_one, Real.arccos_cos h0 (by linarith [Real.pi_pos]),
    one_pow,
    show 1 - Real.cos α ^ 2 = Real.sin α ^ 2 by nlinarith [Real.sin_sq_add_cos_sq α],
    Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
  rw [pansuAngleMap, Real.sin_two_mul]; ring

private lemma continuous_pansuAngleMap : Continuous pansuAngleMap := by
  change Continuous (fun α : ℝ ↦ (2 * α + Real.sin (2 * α)) / 8); fun_prop

private lemma strictMonoOn_pansuAngleMap :
    StrictMonoOn pansuAngleMap (Icc (-(π / 2)) (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_pansuAngleMap.continuousOn ?_
  intro α hα
  rw [interior_Icc] at hα
  rw [(hasDerivAt_pansuAngleMap α).deriv]
  exact div_pos (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hα)) two_pos

private lemma pansuAngleMap_neg_pi_div_two : pansuAngleMap (-(π / 2)) = -(π / 8) := by
  simp only [pansuAngleMap, show 2 * (-(π / 2)) = -π by ring, Real.sin_neg, Real.sin_pi]
  ring

private lemma pansuAngleMap_pi_div_two : pansuAngleMap (π / 2) = π / 8 := by
  simp only [pansuAngleMap, show 2 * (π / 2) = π by ring, Real.sin_pi]
  ring

private lemma pansuAngleMap_mapsTo_Ioo :
    MapsTo pansuAngleMap (Ioo (-(π / 2)) (π / 2)) (Ioo (-(π / 8)) (π / 8)) := by
  intro α hα
  exact ⟨pansuAngleMap_neg_pi_div_two ▸ strictMonoOn_pansuAngleMap
      (left_mem_Icc.mpr (by linarith [Real.pi_pos])) ⟨hα.1.le, hα.2.le⟩ hα.1,
    pansuAngleMap_pi_div_two ▸ strictMonoOn_pansuAngleMap ⟨hα.1.le, hα.2.le⟩
      (right_mem_Icc.mpr (by linarith [Real.pi_pos])) hα.2⟩

private def pansuEqInv (z : ℝ) : ℝ :=
  Function.invFunOn pansuAngleMap (Ioo (-(π / 2)) (π / 2)) z

private lemma pansuEqInv_spec {z : ℝ} (hz : z ∈ Ioo (-(π / 8)) (π / 8)) :
    pansuEqInv z ∈ Ioo (-(π / 2)) (π / 2) ∧ pansuAngleMap (pansuEqInv z) = z := by
  have himg : Ioo (-(π / 8)) (π / 8) ⊆ pansuAngleMap '' Ioo (-(π / 2)) (π / 2) := by
    simpa [pansuAngleMap_neg_pi_div_two, pansuAngleMap_pi_div_two] using
      intermediate_value_Ioo (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2)
        continuous_pansuAngleMap.continuousOn
  obtain ⟨α, hα, hαz⟩ := himg hz
  exact Function.invFunOn_pos ⟨α, hα, hαz⟩

private lemma pansuEqInv_pansuAngleMap {α : ℝ} (hα : α ∈ Ioo (-(π / 2)) (π / 2)) :
    pansuEqInv (pansuAngleMap α) = α :=
  (strictMonoOn_pansuAngleMap.mono Ioo_subset_Icc_self).injOn
    (pansuEqInv_spec (pansuAngleMap_mapsTo_Ioo hα)).1 hα
    (pansuEqInv_spec (pansuAngleMap_mapsTo_Ioo hα)).2

private lemma pansuEqInv_neg {z : ℝ} (hz : z ∈ Ioo (-(π / 8)) (π / 8)) :
    pansuEqInv (-z) = -pansuEqInv z := by
  have hz' : -z ∈ Ioo (-(π / 8)) (π / 8) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have h1 := pansuEqInv_spec hz
  have h2 := pansuEqInv_spec hz'
  refine (strictMonoOn_pansuAngleMap.mono Ioo_subset_Icc_self).injOn h2.1
    ⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩ ?_
  rw [h2.2, pansuAngleMap_neg, h1.2]

private lemma pansuEqInv_zero : pansuEqInv 0 = 0 := by
  have h0 : pansuAngleMap 0 = 0 := by simp [pansuAngleMap]
  have hmem : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simpa [h0] using pansuEqInv_pansuAngleMap hmem

private lemma strictMonoOn_pansuEqInv : StrictMonoOn pansuEqInv (Ioo (-(π / 8)) (π / 8)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have h1 := pansuEqInv_spec hz₁
  have h2 := pansuEqInv_spec hz₂
  by_contra hle; push Not at hle
  have hge := (strictMonoOn_pansuAngleMap.mono Ioo_subset_Icc_self).monotoneOn
    h2.1 h1.1 hle
  rw [h1.2, h2.2] at hge
  linarith

private lemma pansuEqInv_nonneg_of_nonneg {z : ℝ} (hz : z ∈ Ioo (-(π / 8)) (π / 8))
    (hz0 : 0 ≤ z) : 0 ≤ pansuEqInv z := by
  rw [← pansuEqInv_zero]
  exact strictMonoOn_pansuEqInv.monotoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hz hz0

private lemma continuousOn_pansuEqInv : ContinuousOn pansuEqInv (Ioo (-(π / 8)) (π / 8)) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hs : Ioo (-(π / 8)) (π / 8) ∈ 𝓝 z := isOpen_Ioo.mem_nhds hz
  have hcl : closure (pansuEqInv '' Ioo (-(π / 8)) (π / 8)) ∈ 𝓝 (pansuEqInv z) := by
    have himg : pansuEqInv '' Ioo (-(π / 8)) (π / 8) = Ioo (-(π / 2)) (π / 2) := by
      ext α; constructor
      · rintro ⟨w, hw, rfl⟩; exact (pansuEqInv_spec hw).1
      · intro hα
        exact ⟨pansuAngleMap α, pansuAngleMap_mapsTo_Ioo hα, pansuEqInv_pansuAngleMap hα⟩
    rw [himg]
    exact mem_of_superset (isOpen_Ioo.mem_nhds (pansuEqInv_spec hz).1) subset_closure
  exact strictMonoOn_pansuEqInv.continuousAt_of_closure_image_mem_nhds hs hcl

private lemma hasDerivAt_pansuEqInv {z : ℝ} (hz : z ∈ Ioo (-(π / 8)) (π / 8)) :
    HasDerivAt pansuEqInv (2 / Real.cos (pansuEqInv z) ^ 2) z := by
  have hspec := pansuEqInv_spec hz
  have hcos : Real.cos (pansuEqInv z) ^ 2 / 2 ≠ 0 :=
    (div_pos (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hspec.1)) two_pos).ne'
  have hcont : ContinuousAt pansuEqInv z :=
    continuousOn_pansuEqInv.continuousAt (isOpen_Ioo.mem_nhds hz)
  have hev : ∀ᶠ y in 𝓝 z, pansuAngleMap (pansuEqInv y) = y :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun y hy ↦ (pansuEqInv_spec hy).2
  refine ((hasDerivAt_pansuAngleMap (pansuEqInv z)).of_local_left_inverse
    hcont hcos hev).congr_deriv ?_
  field_simp

private lemma contDiffOn_pansuEqInv : ContDiffOn ℝ 2 pansuEqInv (Ioo (-(π / 8)) (π / 8)) := by
  have hd1 : ContDiffOn ℝ 1 pansuEqInv (Ioo (-(π / 8)) (π / 8)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun z hz ↦ (hasDerivAt_pansuEqInv hz).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    have hc : ContinuousOn (fun z : ℝ ↦ 2 / Real.cos (pansuEqInv z) ^ 2)
        (Ioo (-(π / 8)) (π / 8)) :=
      continuousOn_const.div ((Real.continuous_cos.continuousOn.comp
        continuousOn_pansuEqInv (mapsTo_univ _ _)).pow 2)
        fun z hz ↦ (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo (pansuEqInv_spec hz).1)).ne'
    exact hc.congr fun z hz ↦ (hasDerivAt_pansuEqInv hz).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hd1.differentiableOn one_ne_zero, by simp, ?_⟩
  have hderiv1 : ContDiffOn ℝ 1 (fun z : ℝ ↦ 2 / Real.cos (pansuEqInv z) ^ 2)
      (Ioo (-(π / 8)) (π / 8)) :=
    contDiffOn_const.div ((Real.contDiff_cos.comp_contDiffOn hd1).pow 2)
      fun z hz ↦ (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo (pansuEqInv_spec hz).1)).ne'
  exact hderiv1.congr fun z hz ↦ (hasDerivAt_pansuEqInv hz).deriv

private lemma strictAntiOn_pansuProfile_one : StrictAntiOn (pansuProfile 1) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (by rw [funext (pansuProfile_def 1)]; fun_prop : Continuous (pansuProfile 1)).continuousOn ?_
  intro t ht; rw [interior_Icc] at ht
  rw [(hasDerivAt_pansuProfile zero_lt_one (by rw [abs_of_pos ht.1]; exact ht.2)).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ht.1))
    (mul_pos two_pos (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])))

private lemma pansuProfile_one_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ pansuProfile 1 r := by
  rw [← pansuProfile_self one_ne_zero]
  exact strictAntiOn_pansuProfile_one.antitoneOn ⟨hr0, hr1⟩ ⟨zero_le_one, le_rfl⟩ hr1

private lemma pansuProfile_one_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    pansuProfile 1 r ≤ π / 8 := by
  simpa using strictAntiOn_pansuProfile_one.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1⟩ hr0

private lemma pansuEq_lt_zero_iff {p : ℝ × ℝ × ℝ} (hz : |p.2.2| < π / 8) :
    p.1 ^ 2 + p.2.1 ^ 2 - Real.cos (pansuEqInv p.2.2) ^ 2 < 0 ↔ p ∈ pansuBall 1 := by
  have hz_mem : p.2.2 ∈ Ioo (-(π / 8)) (π / 8) := abs_lt.mp hz
  have hspec := pansuEqInv_spec hz_mem
  have hcos_pos : 0 < Real.cos (pansuEqInv p.2.2) := Real.cos_pos_of_mem_Ioo hspec.1
  have habs_α : |pansuEqInv p.2.2| ∈ Ico 0 (π / 2) :=
    ⟨abs_nonneg _, abs_lt.mpr hspec.1⟩
  have hprof_eq : pansuProfile 1 (Real.cos (pansuEqInv p.2.2)) = |p.2.2| := by
    have hcos_eq : Real.cos |pansuEqInv p.2.2| = Real.cos (pansuEqInv p.2.2) := Real.cos_abs _
    rw [← hcos_eq, ← pansuAngleMap_eq_pansuProfile habs_α.1 habs_α.2.le]
    rcases le_total 0 p.2.2 with hz0 | hz0
    · have ha0 : 0 ≤ pansuEqInv p.2.2 := pansuEqInv_nonneg_of_nonneg hz_mem hz0
      rw [abs_of_nonneg ha0, hspec.2, abs_of_nonneg hz0]
    · have ha0 : pansuEqInv p.2.2 ≤ 0 := by
        have := pansuEqInv_nonneg_of_nonneg ⟨by linarith [hz_mem.2], by linarith [hz_mem.1]⟩
          (neg_nonneg.mpr hz0)
        rw [pansuEqInv_neg hz_mem] at this; linarith
      rw [abs_of_nonpos ha0, pansuAngleMap_neg, hspec.2, abs_of_nonpos hz0]
  rw [mem_pansuBall_iff, one_pow, sub_neg]
  set r2 := p.1 ^ 2 + p.2.1 ^ 2
  set c := Real.cos (pansuEqInv p.2.2)
  constructor
  · intro hlt
    have hr1 : r2 < 1 := hlt.trans_le (Real.cos_sq_le_one _)
    have hsqrt_lt : √r2 < c := by
      rw [← Real.sqrt_sq hcos_pos.le]; exact Real.sqrt_lt_sqrt (by positivity) hlt
    refine ⟨hr1, ?_⟩
    rw [← hprof_eq]
    have hsq1 : √r2 ≤ 1 := Real.sqrt_le_one.mpr hr1.le
    exact strictAntiOn_pansuProfile_one ⟨Real.sqrt_nonneg _, hsq1⟩
      ⟨hcos_pos.le, Real.cos_le_one _⟩ hsqrt_lt
  · rintro ⟨hr1, hz_lt⟩
    rw [← hprof_eq] at hz_lt
    have hsqrt_lt : √r2 < c := by
      by_contra hge; push Not at hge
      have := strictAntiOn_pansuProfile_one.antitoneOn ⟨hcos_pos.le, Real.cos_le_one _⟩
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hr1.le⟩ hge
      linarith
    have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq

private def pansuPoleProf (u : ℝ) : ℝ :=
  if u ≤ 0 then (π / 8) ^ 2
  else if u < 0.97 then
    (1 - Real.smoothTransition ((u - 0.95) / 0.02)) * (pansuProfile 1 √u) ^ 2
  else 0

private lemma pansuPoleProf_eq_sq {u : ℝ} (hu0 : 0 ≤ u) (hu95 : u ≤ 0.95) :
    pansuPoleProf u = (pansuProfile 1 √u) ^ 2 := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp [pansuPoleProf]
  · have htr : Real.smoothTransition ((u - 0.95) / 0.02) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    simp [pansuPoleProf, hpos.not_ge, show u < 0.97 by linarith, htr]

private lemma pansuPoleProf_eq_zero {u : ℝ} (hu : 0.97 ≤ u) : pansuPoleProf u = 0 := by
  have hn0 : ¬ u ≤ 0 := by linarith
  have hn97 : ¬ u < 0.97 := not_lt.mpr hu
  simp [pansuPoleProf, hn0, hn97]

private lemma pansuPoleProf_le_of_ge {u : ℝ} (hu : 0.95 ≤ u) :
    pansuPoleProf u ≤ (pansuProfile 1 √0.95) ^ 2 := by
  have h1 : 0 ≤ (pansuProfile 1 √0.95) ^ 2 := sq_nonneg _
  by_cases hlt : u < 0.97
  · have hu_pos : 0 < u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hsm : 1 - Real.smoothTransition ((u - 0.95) / 0.02) ≤ 1 := by
      linarith [Real.smoothTransition.nonneg ((u - 0.95) / 0.02)]
    have hp_le : pansuProfile 1 √u ≤ pansuProfile 1 √0.95 :=
      strictAntiOn_pansuProfile_one.antitoneOn
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by norm_num)⟩
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hu1⟩ (Real.sqrt_le_sqrt hu)
    have hp_nn : 0 ≤ pansuProfile 1 √u :=
      pansuProfile_one_nonneg (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hu1)
    simp only [pansuPoleProf, hu_pos.not_ge, ↓reduceIte, hlt]
    calc (1 - Real.smoothTransition ((u - 0.95) / 0.02)) * (pansuProfile 1 √u) ^ 2
        ≤ 1 * (pansuProfile 1 √u) ^ 2 := mul_le_mul_of_nonneg_right hsm (sq_nonneg _)
      _ = (pansuProfile 1 √u) ^ 2 := one_mul _
      _ ≤ (pansuProfile 1 √0.95) ^ 2 := pow_le_pow_left₀ hp_nn hp_le 2
  · rw [pansuPoleProf_eq_zero (not_lt.mp hlt)]; exact h1

private lemma pansuProfile_sqrt095_lt : pansuProfile 1 √0.95 < 0.15 := by
  have hcos : Real.cos 0.3 < √0.95 := by
    have hsin_lb : (0.15 : ℝ) - (0.15 : ℝ) ^ 3 / 6 ≤ Real.sin 0.15 :=
      Real.sin_ge_sub_cube (by norm_num)
    have hcos_eq : Real.cos 0.3 = 1 - 2 * Real.sin 0.15 ^ 2 := by
      have h := Real.cos_two_mul 0.15
      have hsq : Real.cos 0.15 ^ 2 = 1 - Real.sin 0.15 ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq 0.15]
      rw [show (0.3 : ℝ) = 2 * 0.15 by norm_num, h, hsq]; ring
    have hsin_sq : ((0.15 : ℝ) - (0.15 : ℝ) ^ 3 / 6) ^ 2 ≤ Real.sin 0.15 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hsin_lb 2
    have h1 : 1 - 2 * ((0.15 : ℝ) - (0.15 : ℝ) ^ 3 / 6) ^ 2 < √(0.95 : ℝ) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hprof_lt : pansuProfile 1 √0.95 < pansuProfile 1 (Real.cos 0.3) := by
    have hmem1 : Real.cos 0.3 ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩, Real.cos_le_one _⟩
    have hmem2 : √(0.95 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by norm_num)⟩
    exact strictAntiOn_pansuProfile_one hmem1 hmem2 hcos
  have hg_eq : pansuProfile 1 (Real.cos 0.3) = pansuAngleMap 0.3 :=
    (pansuAngleMap_eq_pansuProfile (by norm_num) (by linarith [Real.pi_gt_three])).symm
  have hsin_lt : Real.sin (2 * 0.3) < 2 * 0.3 := Real.sin_lt (by norm_num)
  have hg_lt : pansuAngleMap 0.3 < 0.15 := by dsimp [pansuAngleMap]; linarith
  linarith

private def pansuPoleProfDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if u < 0.97 then
    -(deriv Real.smoothTransition ((u - 0.95) / 0.02) / 0.02) * (pansuProfile 1 √u) ^ 2 -
      (1 - Real.smoothTransition ((u - 0.95) / 0.02)) *
        (pansuProfile 1 √u * √u / (2 * √(1 - u)))
  else 0

private lemma pansuPoleProfDeriv_nonpos (u : ℝ) : pansuPoleProfDeriv u ≤ 0 := by
  dsimp only [pansuPoleProfDeriv]
  split_ifs with h1 h2
  · exact le_rfl
  · have hsm_pos : 0 ≤ deriv Real.smoothTransition ((u - 0.95) / 0.02) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hp_nn : 0 ≤ pansuProfile 1 √u :=
      pansuProfile_one_nonneg (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith))
    have h1m : 0 ≤ 1 - Real.smoothTransition ((u - 0.95) / 0.02) := by
      linarith [Real.smoothTransition.le_one ((u - 0.95) / 0.02)]
    have ha : 0 ≤ deriv Real.smoothTransition ((u - 0.95) / 0.02) / 0.02 *
        (pansuProfile 1 √u) ^ 2 := by positivity
    have hb : 0 ≤ (1 - Real.smoothTransition ((u - 0.95) / 0.02)) *
        (pansuProfile 1 √u * √u / (2 * √(1 - u))) := by positivity
    linarith
  · exact le_rfl

private lemma pansuPoleProf_deriv_formula {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt
      (fun t ↦ (1 - Real.smoothTransition ((t - 0.95) / 0.02)) * (pansuProfile 1 √t) ^ 2)
      (-(deriv Real.smoothTransition ((u - 0.95) / 0.02) / 0.02) * (pansuProfile 1 √u) ^ 2 -
        (1 - Real.smoothTransition ((u - 0.95) / 0.02)) *
          (pansuProfile 1 √u * √u / (2 * √(1 - u)))) u := by
  have hs_pos : 0 < √u := Real.sqrt_pos.mpr hu0
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √u)) u := Real.hasDerivAt_sqrt hu0.ne'
  have hp_d : HasDerivAt (fun t ↦ pansuProfile 1 √t)
      ((-u / (2 * √(1 - u))) * (1 / (2 * √u))) u := by
    have hp := hasDerivAt_pansuProfile zero_lt_one (by
      rw [abs_of_pos hs_pos]; exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith))
    refine (hp.comp u hsqrt).congr_deriv ?_
    rw [one_pow, Real.sq_sqrt hu0.le]
  have hp2 : HasDerivAt (fun t ↦ (pansuProfile 1 √t) ^ 2)
      (-(pansuProfile 1 √u * √u / (2 * √(1 - u)))) u := by
    refine (hp_d.pow 2).congr_deriv ?_
    have hsq : u = √u * √u := (Real.mul_self_sqrt hu0.le).symm
    have hs1 : √(1 - u) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hu1)).ne'
    nth_rw 2 [hsq]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hs_pos.ne', hs1]
  have hsm_d : HasDerivAt (fun t : ℝ ↦ 1 - Real.smoothTransition ((t - 0.95) / 0.02))
      (-(deriv Real.smoothTransition ((u - 0.95) / 0.02) / 0.02)) u := by
    have hst := (Real.smoothTransition.contDiffAt (n := 1)
      (x := (u - 0.95) / 0.02)).differentiableAt one_ne_zero |>.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ (t - 0.95) / 0.02) (1 / 0.02) u := by
      simpa using ((hasDerivAt_id u).sub_const 0.95).div_const 0.02
    refine ((hst.comp u hlin).const_sub 1).congr_deriv ?_; ring
  refine (hsm_d.mul hp2).congr_deriv ?_; ring

private lemma contDiffOn_pansuPoleProf_pos : ContDiffOn ℝ 2 pansuPoleProf (Ioi 0) := by
  intro u (hu : 0 < u)
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge u 0.98 with hu98 | hu98
  · have hev : pansuPoleProf =ᶠ[𝓝 u]
        fun t ↦ (1 - Real.smoothTransition ((t - 0.95) / 0.02)) * (pansuProfile 1 √t) ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hu, hu98⟩] with t ht
      rcases lt_or_ge t 0.97 with ht97 | ht97
      · simp [pansuPoleProf, ht.1.not_ge, ht97]
      · have h1 : 1 ≤ (t - 0.95) / 0.02 := (one_le_div (by norm_num)).mpr (by linarith)
        rw [pansuPoleProf_eq_zero ht97, Real.smoothTransition.one_of_one_le h1, sub_self, zero_mul]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hsm : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 - Real.smoothTransition ((t - 0.95) / 0.02)) u :=
      contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp u (by fun_prop))
    have hsq : ContDiffAt ℝ 2 Real.sqrt u := Real.contDiffAt_sqrt hu.ne'
    have harc : ContDiffAt ℝ 2 Real.arccos √u :=
      Real.contDiffAt_arccos (ne_of_gt (lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg u)))
        (ne_of_lt ((Real.sqrt_lt' zero_lt_one).mpr (by linarith)))
    have hrem : ContDiffAt ℝ 2 (fun r : ℝ ↦ √(1 - r ^ 2)) √u := by
      refine (Real.contDiffAt_sqrt ?_).comp √u (by fun_prop)
      rw [Real.sq_sqrt hu.le]; linarith
    have hp1 : ContDiffAt ℝ 2 (pansuProfile 1) √u := by
      have heq : pansuProfile 1 = fun r : ℝ ↦
          (1 / 4) * Real.arccos r + (1 / 4) * r * √(1 - r ^ 2) :=
        funext fun r ↦ by rw [pansuProfile_def]; simp
      rw [heq]
      exact (contDiffAt_const.mul harc).add ((contDiffAt_const.mul contDiffAt_id).mul hrem)
    exact hsm.mul ((hp1.comp u hsq).pow 2)
  · have hev : pansuPoleProf =ᶠ[𝓝 u] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds (by linarith : (0.97 : ℝ) < u)] with t ht
      exact pansuPoleProf_eq_zero (le_of_lt ht)
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma hasDerivAt_pansuPoleProf (u : ℝ) :
    HasDerivAt pansuPoleProf (pansuPoleProfDeriv u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : pansuPoleProfDeriv u = 0 := by simp [pansuPoleProfDeriv, hu.le]
    rw [heq]
    refine (hasDerivAt_const u ((π / 8) ^ 2)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with t (ht : t < 0)
    simp [pansuPoleProf, ht.le]
  · have heq : pansuPoleProfDeriv 0 = 0 := by simp [pansuPoleProfDeriv]
    rw [heq, hasDerivAt_iff_tendsto_slope]
    have hsm : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        slope pansuPoleProf 0 t =
          if t ≤ 0 then 0 else ((pansuProfile 1 √t) ^ 2 - (π / 8) ^ 2) / t := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 0.95))] with t ht
      by_cases ht0 : t ≤ 0
      · simp [slope_def_field, pansuPoleProf, ht0]
      · simp only [ht0, ↓reduceIte, slope_def_field, sub_zero,
          pansuPoleProf_eq_sq (le_of_not_ge ht0) (le_of_lt ht)]
        simp [pansuPoleProf]
    have hnorm : Tendsto (fun t : ℝ ↦ if t ≤ 0 then 0
        else ((pansuProfile 1 √t) ^ 2 - (π / 8) ^ 2) / t) (𝓝[≠] 0) (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun t : ℝ ↦ 2 * (π / 8) * (√|t| / (2 * √0.5)))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
          ⟨by norm_num, by norm_num⟩ : Ioo (-0.5 : ℝ) 0.5 ∈ 𝓝 0)] with
            t (ht : -0.5 < t ∧ t < 0.5)
        by_cases ht0 : t ≤ 0
        · simp only [ht0, ↓reduceIte, sub_self, norm_zero]; positivity
        · have ht_pos : 0 < t := lt_of_not_ge ht0
          simp only [ht0, ↓reduceIte, sub_zero, Real.norm_eq_abs]
          have h1 : ∀ s ∈ Icc (0 : ℝ) √t,
              HasDerivWithinAt (fun r ↦ (pansuProfile 1 r) ^ 2)
                (2 * pansuProfile 1 s * (-s ^ 2 / (2 * √(1 - s ^ 2)))) (Icc 0 √t) s := by
            intro s (hs : 0 ≤ s ∧ s ≤ √t)
            have hs_lt : |s| < 1 := by
              rw [abs_of_nonneg hs.1]
              exact lt_of_le_of_lt hs.2 ((Real.sqrt_lt' zero_lt_one).mpr (by linarith [ht.2]))
            exact ((hasDerivAt_pansuProfile zero_lt_one hs_lt).pow 2).hasDerivWithinAt.congr_deriv
              (by rw [one_pow]; ring)
          have hbd : ∀ s ∈ Ico (0 : ℝ) √t,
              ‖2 * pansuProfile 1 s * (-s ^ 2 / (2 * √(1 - s ^ 2)))‖ ≤
                2 * (π / 8) * (t / (2 * √0.5)) := fun s (hs : 0 ≤ s ∧ s < √t) ↦ by
            have hs1 : s ≤ √t := hs.2.le
            have hs2 : s ^ 2 ≤ t := by
              simpa [Real.sq_sqrt ht_pos.le] using pow_le_pow_left₀ hs.1 hs1 2
            have hs_lt1 : s ≤ 1 :=
              hs1.trans ((Real.sqrt_lt' zero_lt_one).mpr (by linarith [ht.2])).le
            have hp_nn : 0 ≤ pansuProfile 1 s := pansuProfile_one_nonneg hs.1 hs_lt1
            have hp_le : pansuProfile 1 s ≤ π / 8 := pansuProfile_one_le hs.1 hs_lt1
            have hsq_ge : √0.5 ≤ √(1 - s ^ 2) := Real.sqrt_le_sqrt (by linarith [ht.2])
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
              abs_of_nonneg hp_nn, abs_div, abs_neg, abs_of_nonneg (sq_nonneg s),
              abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [ht.2])))]
            gcongr
          have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' h1 hbd √t
            ⟨Real.sqrt_nonneg _, le_rfl⟩
          simp only [pansuProfile_zero, one_pow, mul_one, Real.norm_eq_abs, sub_zero] at hmvt
          rw [abs_div, abs_of_pos ht_pos]
          refine (div_le_div_of_nonneg_right hmvt ht_pos.le).trans_eq ?_
          field_simp [ht_pos.ne']
      · have hc : Continuous (fun t : ℝ ↦ 2 * (π / 8) * (√|t| / (2 * √0.5))) := by
          fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact hnorm.congr' (EventuallyEq.symm hsm)
  · rcases lt_or_ge u 0.98 with hu98 | hu98
    · have hev : pansuPoleProf =ᶠ[𝓝 u] fun t ↦
          (1 - Real.smoothTransition ((t - 0.95) / 0.02)) * (pansuProfile 1 √t) ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hu, hu98⟩] with t ht
        rcases lt_or_ge t 0.97 with ht97 | ht97
        · simp [pansuPoleProf, ht.1.not_ge, ht97]
        · have h1 : 1 ≤ (t - 0.95) / 0.02 := (one_le_div (by norm_num)).mpr (by linarith)
          rw [pansuPoleProf_eq_zero ht97, Real.smoothTransition.one_of_one_le h1, sub_self,
            zero_mul]
      have hd := (pansuPoleProf_deriv_formula hu (by linarith)).congr_of_eventuallyEq hev
      rcases lt_or_ge u 0.97 with hu97 | hu97
      · simpa [pansuPoleProfDeriv, hu.not_ge, hu97] using hd
      · have h1 : 1 ≤ (u - 0.95) / 0.02 := (one_le_div (by norm_num)).mpr (by linarith)
        have htr : Real.smoothTransition ((u - 0.95) / 0.02) = 1 :=
          Real.smoothTransition.one_of_one_le h1
        have hmax : IsLocalMax Real.smoothTransition ((u - 0.95) / 0.02) :=
          Eventually.of_forall fun x ↦ by simpa [htr] using Real.smoothTransition.le_one x
        have htr' : deriv Real.smoothTransition ((u - 0.95) / 0.02) = 0 := hmax.deriv_eq_zero
        have hval : pansuPoleProfDeriv u = 0 := by
          simp [pansuPoleProfDeriv, hu.not_ge, not_lt.mpr hu97]
        rw [hval]
        simpa [htr, htr'] using hd
    · have heq : pansuPoleProfDeriv u = 0 := by
        simp [pansuPoleProfDeriv, show ¬ u ≤ 0 by linarith, show ¬ u < 0.97 by linarith]
      rw [heq]
      refine (hasDerivAt_const u 0).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by linarith : (0.97 : ℝ) < u)] with t ht
      exact pansuPoleProf_eq_zero (le_of_lt ht)

private lemma contDiff_one_pansuPoleProf : ContDiff ℝ 1 pansuPoleProf := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_pansuPoleProf u).differentiableAt, ?_⟩
  rw [show deriv pansuPoleProf = pansuPoleProfDeriv from
    funext fun u ↦ (hasDerivAt_pansuPoleProf u).deriv, continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : pansuPoleProfDeriv =ᶠ[𝓝 u] 0 := by
      filter_upwards [Iio_mem_nhds hu] with t (ht : t < 0)
      simp [pansuPoleProfDeriv, ht.le]
    exact continuousAt_const.congr hev.symm
  · have h0 : pansuPoleProfDeriv 0 = 0 := by simp [pansuPoleProfDeriv]
    rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ ↦ π / 8 * √|t| / (2 * √0.5))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [Ioo_mem_nhds (by norm_num : (-0.5 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 0.5)] with t (ht : -0.5 < t ∧ t < 0.5)
      rcases le_or_gt t 0 with ht0 | ht0
      · have hd : pansuPoleProfDeriv t = 0 := by simp [pansuPoleProfDeriv, ht0]
        rw [hd, sub_zero, norm_zero]; positivity
      · have htr : Real.smoothTransition ((t - 0.95) / 0.02) = 0 :=
          Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by norm_num))
        have htr' : deriv Real.smoothTransition ((t - 0.95) / 0.02) = 0 :=
          Real.smoothTransition.deriv_of_neg
            (div_neg_of_neg_of_pos (by linarith [ht.2]) (by norm_num))
        have hval : pansuPoleProfDeriv t = -(pansuProfile 1 √t * √t / (2 * √(1 - t))) := by
          simp [pansuPoleProfDeriv, ht0.not_ge, show t < 0.97 by linarith [ht.2], htr, htr']
        rw [hval, sub_zero, norm_neg]
        have hp_nn : 0 ≤ pansuProfile 1 √t :=
          pansuProfile_one_nonneg (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith [ht.2]))
        have hp_le : pansuProfile 1 √t ≤ π / 8 :=
          pansuProfile_one_le (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith [ht.2]))
        have hsq_ge : √0.5 ≤ √(1 - t) := Real.sqrt_le_sqrt (by linarith [ht.2])
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos ht0]
        gcongr
    · have hc : Continuous (fun t : ℝ ↦ π / 8 * √|t| / (2 * √0.5)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto
  · have hcont : ContinuousOn (deriv pansuPoleProf) (Ioi 0) :=
      contDiffOn_pansuPoleProf_pos.continuousOn_deriv_of_isOpen isOpen_Ioi (by decide)
    have heq : deriv pansuPoleProf = pansuPoleProfDeriv :=
      funext fun t ↦ (hasDerivAt_pansuPoleProf t).deriv
    rw [heq] at hcont
    exact hcont.continuousAt (isOpen_Ioi.mem_nhds hu)

private def pansuPoleF (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.2 ^ 2 - pansuPoleProf (p.1 ^ 2 + p.2.1 ^ 2)

private lemma pansuPoleF_lt_zero_iff {p : ℝ × ℝ × ℝ} (hz : 0.15 ≤ |p.2.2|) :
    pansuPoleF p < 0 ↔ p ∈ pansuBall 1 := by
  have hp_lt := pansuProfile_sqrt095_lt
  have hsq_lt : (pansuProfile 1 √0.95) ^ 2 < 0.15 ^ 2 := by
    have hp_nn : 0 ≤ pansuProfile 1 √0.95 :=
      pansuProfile_one_nonneg (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by norm_num))
    nlinarith
  have hz2 : 0.15 ^ 2 ≤ p.2.2 ^ 2 := by
    rw [← sq_abs p.2.2]; exact pow_le_pow_left₀ (by norm_num) hz 2
  rw [pansuPoleF, sub_neg, mem_pansuBall_iff, one_pow]
  constructor
  · intro hlt
    have hr95 : p.1 ^ 2 + p.2.1 ^ 2 < 0.95 := by
      by_contra hge; push Not at hge
      linarith [pansuPoleProf_le_of_ge hge]
    rw [pansuPoleProf_eq_sq (by positivity) hr95.le] at hlt
    have hp_nn : 0 ≤ pansuProfile 1 √(p.1 ^ 2 + p.2.1 ^ 2) :=
      pansuProfile_one_nonneg (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith))
    refine ⟨by linarith, ?_⟩
    rw [← sq_abs p.2.2] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 hp_nn hlt
  · rintro ⟨hr1, hzp⟩
    have hr95 : p.1 ^ 2 + p.2.1 ^ 2 < 0.95 := by
      by_contra hge; push Not at hge
      have := strictAntiOn_pansuProfile_one.antitoneOn
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by norm_num)⟩
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hr1.le⟩ (Real.sqrt_le_sqrt hge)
      linarith
    rw [pansuPoleProf_eq_sq (by positivity) hr95.le, ← sq_abs p.2.2]
    exact pow_lt_pow_left₀ hzp (abs_nonneg _) two_ne_zero

private lemma pansuPoleF_eq_zero_iff {p : ℝ × ℝ × ℝ} (hz : 0.15 ≤ |p.2.2|) :
    pansuPoleF p = 0 ↔
      p.1 ^ 2 + p.2.1 ^ 2 < 1 ∧ |p.2.2| = pansuProfile 1 √(p.1 ^ 2 + p.2.1 ^ 2) := by
  have hp_lt := pansuProfile_sqrt095_lt
  have hsq_lt : (pansuProfile 1 √0.95) ^ 2 < 0.15 ^ 2 := by
    have hp_nn : 0 ≤ pansuProfile 1 √0.95 :=
      pansuProfile_one_nonneg (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by norm_num))
    nlinarith
  have hz2 : 0.15 ^ 2 ≤ p.2.2 ^ 2 := by
    rw [← sq_abs p.2.2]; exact pow_le_pow_left₀ (by norm_num) hz 2
  rw [pansuPoleF, sub_eq_zero]
  constructor
  · intro heq
    have hr95 : p.1 ^ 2 + p.2.1 ^ 2 < 0.95 := by
      by_contra hge; push Not at hge
      linarith [pansuPoleProf_le_of_ge hge]
    rw [pansuPoleProf_eq_sq (by positivity) hr95.le] at heq
    have hp_nn : 0 ≤ pansuProfile 1 √(p.1 ^ 2 + p.2.1 ^ 2) :=
      pansuProfile_one_nonneg (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith))
    refine ⟨by linarith, ?_⟩
    rw [← sq_abs p.2.2] at heq
    exact (sq_eq_sq₀ (abs_nonneg _) hp_nn).mp heq
  · rintro ⟨hr1, hzp⟩
    have hr95 : p.1 ^ 2 + p.2.1 ^ 2 < 0.95 := by
      by_contra hge; push Not at hge
      have := strictAntiOn_pansuProfile_one.antitoneOn
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by norm_num)⟩
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hr1.le⟩ (Real.sqrt_le_sqrt hge)
      linarith
    rw [pansuPoleProf_eq_sq (by positivity) hr95.le, ← sq_abs p.2.2, hzp]

private lemma pansuPoleF_fderiv (p : ℝ × ℝ × ℝ) :
    fderiv ℝ pansuPoleF p =
      (-2 * p.1 * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2)) •
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
      (-2 * p.2.1 * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2)) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
      (2 * p.2.2) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by
  have h1 := ((hasDerivAt_pow 2 p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
  have h2 := ((hasDerivAt_pow 2 p.2.1).hasFDerivAt.comp p
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
  have h3 := ((hasDerivAt_pow 2 p.2.2).hasFDerivAt.comp p
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
  have hp := (hasDerivAt_pansuPoleProf (p.1 ^ 2 + p.2.1 ^ 2)).hasFDerivAt.comp p (h1.add h2)
  have htot : HasFDerivAt pansuPoleF _ p := h3.sub hp
  rw [htot.fderiv]
  ext <;> simp

private lemma pansuEq_fderiv {p : ℝ × ℝ × ℝ} (hz : |p.2.2| < 0.35) :
    let F_eq : ℝ × ℝ × ℝ → ℝ :=
      fun q ↦ q.1 ^ 2 + q.2.1 ^ 2 - Real.cos (pansuEqInv q.2.2) ^ 2
    fderiv ℝ F_eq p =
      (2 * p.1) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
      (2 * p.2.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
      (4 * Real.sin (pansuEqInv p.2.2) / Real.cos (pansuEqInv p.2.2)) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by
  intro F_eq
  have h035 : (0.35 : ℝ) < π / 8 := by linarith [Real.pi_gt_three]
  have hz_pi : p.2.2 ∈ Ioo (-(π / 8)) (π / 8) := abs_lt.mp (hz.trans h035)
  have hcos_pos : 0 < Real.cos (pansuEqInv p.2.2) :=
    Real.cos_pos_of_mem_Ioo (pansuEqInv_spec hz_pi).1
  have hdz : HasDerivAt (fun z : ℝ ↦ -(Real.cos (pansuEqInv z) ^ 2))
      (4 * Real.sin (pansuEqInv p.2.2) / Real.cos (pansuEqInv p.2.2)) p.2.2 := by
    have hinv_d := hasDerivAt_pansuEqInv hz_pi
    have hcos_d := (Real.hasDerivAt_cos (pansuEqInv p.2.2)).comp p.2.2 hinv_d
    refine (hcos_d.pow 2).neg.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp_apply]
    field_simp [hcos_pos.ne']; ring
  have h1 := ((hasDerivAt_pow 2 p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
  have h2 := ((hasDerivAt_pow 2 p.2.1).hasFDerivAt.comp p
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
  have h3 := hdz.hasFDerivAt.comp p
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have htot : HasFDerivAt F_eq _ p := (h1.add h2).add h3
  rw [htot.fderiv]
  ext <;> simp

private lemma pansuEq_eq_zero_iff {p : ℝ × ℝ × ℝ} (hz : |p.2.2| < 0.35) :
    p.1 ^ 2 + p.2.1 ^ 2 - Real.cos (pansuEqInv p.2.2) ^ 2 = 0 ↔
      p.1 ^ 2 + p.2.1 ^ 2 ≤ 1 ∧ |p.2.2| = pansuProfile 1 √(p.1 ^ 2 + p.2.1 ^ 2) := by
  have h035 : (0.35 : ℝ) < π / 8 := by linarith [Real.pi_gt_three]
  have hz_pi : p.2.2 ∈ Ioo (-(π / 8)) (π / 8) := abs_lt.mp (hz.trans h035)
  have hspec := pansuEqInv_spec hz_pi
  have hcos_pos : 0 < Real.cos (pansuEqInv p.2.2) := Real.cos_pos_of_mem_Ioo hspec.1
  have habs_α : |pansuEqInv p.2.2| ∈ Ico 0 (π / 2) := ⟨abs_nonneg _, abs_lt.mpr hspec.1⟩
  have hprof_eq : pansuProfile 1 (Real.cos (pansuEqInv p.2.2)) = |p.2.2| := by
    have hcos_eq : Real.cos |pansuEqInv p.2.2| = Real.cos (pansuEqInv p.2.2) := Real.cos_abs _
    rw [← hcos_eq, ← pansuAngleMap_eq_pansuProfile habs_α.1 habs_α.2.le]
    rcases le_total 0 p.2.2 with hz0 | hz0
    · rw [abs_of_nonneg (pansuEqInv_nonneg_of_nonneg hz_pi hz0), hspec.2, abs_of_nonneg hz0]
    · have ha0 : pansuEqInv p.2.2 ≤ 0 := by
        have := pansuEqInv_nonneg_of_nonneg ⟨by linarith [hz_pi.2], by linarith [hz_pi.1]⟩
          (neg_nonneg.mpr hz0)
        rw [pansuEqInv_neg hz_pi] at this; linarith
      rw [abs_of_nonpos ha0, pansuAngleMap_neg, hspec.2, abs_of_nonpos hz0]
  rw [sub_eq_zero]
  constructor
  · intro heq
    have hr1 : p.1 ^ 2 + p.2.1 ^ 2 ≤ 1 := heq ▸ Real.cos_sq_le_one _
    have hsq : √(p.1 ^ 2 + p.2.1 ^ 2) = Real.cos (pansuEqInv p.2.2) := by
      rw [heq, Real.sqrt_sq hcos_pos.le]
    rw [hsq, hprof_eq]; exact ⟨hr1, rfl⟩
  · rintro ⟨hr1, hzp⟩
    rw [← hprof_eq] at hzp
    have hsqrt_eq : √(p.1 ^ 2 + p.2.1 ^ 2) = Real.cos (pansuEqInv p.2.2) :=
      strictAntiOn_pansuProfile_one.injOn ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hr1⟩
        ⟨hcos_pos.le, Real.cos_le_one _⟩ hzp.symm
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt_eq
    simpa [Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2.1 ^ 2)] using hsq

private lemma pansuEq_rad_deriv_pos {p : ℝ × ℝ × ℝ} (hz : |p.2.2| < 0.35)
    (h0 : p.1 ^ 2 + p.2.1 ^ 2 - Real.cos (pansuEqInv p.2.2) ^ 2 = 0) :
    let F_eq : ℝ × ℝ × ℝ → ℝ :=
      fun q ↦ q.1 ^ 2 + q.2.1 ^ 2 - Real.cos (pansuEqInv q.2.2) ^ 2
    0 < fderiv ℝ F_eq p (parabolicRadialField p) := by
  intro F_eq
  have h035 : (0.35 : ℝ) < π / 8 := by linarith [Real.pi_gt_three]
  have hz_pi : p.2.2 ∈ Ioo (-(π / 8)) (π / 8) := abs_lt.mp (hz.trans h035)
  have hspec := pansuEqInv_spec hz_pi
  have hcos_pos : 0 < Real.cos (pansuEqInv p.2.2) := Real.cos_pos_of_mem_Ioo hspec.1
  have hr2 : p.1 ^ 2 + p.2.1 ^ 2 = Real.cos (pansuEqInv p.2.2) ^ 2 := sub_eq_zero.mp h0
  have hsin_prod : 0 ≤ p.2.2 * Real.sin (pansuEqInv p.2.2) := by
    rcases le_total 0 p.2.2 with hz0 | hz0
    · exact mul_nonneg hz0 (Real.sin_nonneg_of_nonneg_of_le_pi
        (pansuEqInv_nonneg_of_nonneg hz_pi hz0) (by linarith [hspec.1.2]))
    · have ha0 : pansuEqInv p.2.2 ≤ 0 := by
        have := pansuEqInv_nonneg_of_nonneg ⟨by linarith [hz_pi.2], by linarith [hz_pi.1]⟩
          (neg_nonneg.mpr hz0)
        rw [pansuEqInv_neg hz_pi] at this; linarith
      have hs0 : Real.sin (pansuEqInv p.2.2) ≤ 0 := by
        rw [← neg_nonneg, ← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr ha0) (by linarith [hspec.1.1])
      exact mul_nonneg_of_nonpos_of_nonpos hz0 hs0
  rw [pansuEq_fderiv hz]
  simp only [parabolicRadialField_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hval : 2 * p.1 * p.1 + 2 * p.2.1 * p.2.1 +
      4 * Real.sin (pansuEqInv p.2.2) / Real.cos (pansuEqInv p.2.2) * (2 * p.2.2) =
      2 * (p.1 ^ 2 + p.2.1 ^ 2) +
        8 * (p.2.2 * Real.sin (pansuEqInv p.2.2)) / Real.cos (pansuEqInv p.2.2) := by ring
  rw [hval]
  have hpos1 : 0 < 2 * (p.1 ^ 2 + p.2.1 ^ 2) := by
    rw [hr2]; exact mul_pos two_pos (sq_pos_of_pos hcos_pos)
  have hnn2 : 0 ≤ 8 * (p.2.2 * Real.sin (pansuEqInv p.2.2)) / Real.cos (pansuEqInv p.2.2) :=
    div_nonneg (mul_nonneg (by norm_num) hsin_prod) hcos_pos.le
  linarith

private lemma pansuPoleF_rad_deriv_pos {p : ℝ × ℝ × ℝ} (hz : 0.15 ≤ |p.2.2|) :
    0 < fderiv ℝ pansuPoleF p (parabolicRadialField p) := by
  rw [pansuPoleF_fderiv]
  simp only [parabolicRadialField_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hval : -2 * p.1 * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2) * p.1 +
      -2 * p.2.1 * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 + 2 * p.2.2 * (2 * p.2.2) =
      -2 * (p.1 ^ 2 + p.2.1 ^ 2) * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2) +
        4 * p.2.2 ^ 2 := by ring
  rw [hval]
  have hnonneg : 0 ≤ -2 * (p.1 ^ 2 + p.2.1 ^ 2) * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1])
      (pansuPoleProfDeriv_nonpos _)
  have hz2 : 0 < 4 * p.2.2 ^ 2 := by
    have hpos : 0 < |p.2.2| := lt_of_lt_of_le (by norm_num) hz
    rw [← sq_abs p.2.2]; positivity
  linarith

private def pansuDefiningFun1 (p : ℝ × ℝ × ℝ) : ℝ :=
  let θ := Real.smoothTransition ((p.2.2 ^ 2 - 0.04) / 0.05)
  let F_eq := p.1 ^ 2 + p.2.1 ^ 2 - Real.cos (pansuEqInv p.2.2) ^ 2
  (1 - θ) * F_eq + θ * pansuPoleF p

private lemma pansuDefiningFun1_eq_pole {p : ℝ × ℝ × ℝ} (hz : 0.31 ≤ |p.2.2|) :
    pansuDefiningFun1 =ᶠ[𝓝 p] pansuPoleF := by
  have hcont : Continuous fun q : ℝ × ℝ × ℝ ↦ |q.2.2| := by fun_prop
  filter_upwards [hcont.continuousAt.eventually
    (Ioi_mem_nhds (by linarith : (0.305 : ℝ) < |p.2.2|))] with q (hq : 0.305 < |q.2.2|)
  have hq2 : 0.09 < q.2.2 ^ 2 := by rw [← sq_abs q.2.2]; nlinarith
  have h1 : 1 ≤ (q.2.2 ^ 2 - 0.04) / 0.05 := (one_le_div (by norm_num)).mpr (by linarith)
  simp [pansuDefiningFun1, Real.smoothTransition.one_of_one_le h1]

private lemma contDiffAt_pansuEq_fun {p : ℝ × ℝ × ℝ} (hz : |p.2.2| < 0.35) :
    ContDiffAt ℝ 2
      (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2 - Real.cos (pansuEqInv q.2.2) ^ 2) p := by
  have h035 : (0.35 : ℝ) < π / 8 := by linarith [Real.pi_gt_three]
  have hz_pi : p.2.2 ∈ Ioo (-(π / 8)) (π / 8) := abs_lt.mp (hz.trans h035)
  have hcd_inv : ContDiffAt ℝ 2 pansuEqInv p.2.2 :=
    contDiffOn_pansuEqInv.contDiffAt (isOpen_Ioo.mem_nhds hz_pi)
  have hcos : ContDiffAt ℝ 2 (fun z : ℝ ↦ Real.cos (pansuEqInv z)) p.2.2 :=
    (Real.contDiff_cos (n := 2)).contDiffAt.comp p.2.2 hcd_inv
  have hproj : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p := by fun_prop
  have hcos3 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ Real.cos (pansuEqInv q.2.2)) p :=
    ContDiffAt.comp (g := fun z : ℝ ↦ Real.cos (pansuEqInv z)) p hcos hproj
  exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2) p).sub
    (hcos3.pow 2)

private lemma pansuDefiningFun1_contDiff : ContDiff ℝ 1 pansuDefiningFun1 := by
  rw [contDiff_iff_contDiffAt]; intro p
  rcases lt_or_ge |p.2.2| 0.33 with hz | hz
  · have hF_eq : ContDiffAt ℝ 1
        (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2 - Real.cos (pansuEqInv q.2.2) ^ 2) p :=
      (contDiffAt_pansuEq_fun (by linarith)).of_le (by decide)
    have hθ : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦
        Real.smoothTransition ((q.2.2 ^ 2 - 0.04) / 0.05)) p :=
      Real.smoothTransition.contDiffAt.comp p (by fun_prop)
    have hPole : ContDiffAt ℝ 1 pansuPoleF p := by
      change ContDiffAt ℝ 1
        (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ 2 - pansuPoleProf (q.1 ^ 2 + q.2.1 ^ 2)) p
      exact (by fun_prop : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ 2) p).sub
        (contDiff_one_pansuPoleProf.contDiffAt.comp p (by fun_prop))
    exact ((contDiffAt_const.sub hθ).mul hF_eq).add (hθ.mul hPole)
  · have hz31 : 0.31 ≤ |p.2.2| := by linarith
    have hPole : ContDiffAt ℝ 1 pansuPoleF p := by
      change ContDiffAt ℝ 1
        (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ 2 - pansuPoleProf (q.1 ^ 2 + q.2.1 ^ 2)) p
      exact (by fun_prop : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ 2) p).sub
        (contDiff_one_pansuPoleProf.contDiffAt.comp p (by fun_prop))
    exact hPole.congr_of_eventuallyEq (pansuDefiningFun1_eq_pole hz31)

private lemma pansuDefiningFun1_contDiffOn_offZAxis :
    ContDiffOn ℝ 2 pansuDefiningFun1 {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hPole2 : ContDiffAt ℝ 2 pansuPoleF p := by
    have hpos : 0 < p.1 ^ 2 + p.2.1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hp)
    have hpr : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2) p := by fun_prop
    have hprof : ContDiffAt ℝ 2 pansuPoleProf (p.1 ^ 2 + p.2.1 ^ 2) :=
      contDiffOn_pansuPoleProf_pos.contDiffAt (Ioi_mem_nhds hpos)
    have hcomp2 :
        ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ pansuPoleProf (q.1 ^ 2 + q.2.1 ^ 2)) p :=
      ContDiffAt.comp (g := pansuPoleProf) p hprof hpr
    change ContDiffAt ℝ 2
      (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ 2 - pansuPoleProf (q.1 ^ 2 + q.2.1 ^ 2)) p
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ 2) p).sub hcomp2
  rcases lt_or_ge |p.2.2| 0.33 with hz | hz
  · have hF_eq : ContDiffAt ℝ 2
        (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2 - Real.cos (pansuEqInv q.2.2) ^ 2) p :=
      contDiffAt_pansuEq_fun (by linarith)
    have hθ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦
        Real.smoothTransition ((q.2.2 ^ 2 - 0.04) / 0.05)) p :=
      Real.smoothTransition.contDiffAt.comp p (by fun_prop)
    exact ((contDiffAt_const.sub hθ).mul hF_eq).add (hθ.mul hPole2)
  · have hz31 : 0.31 ≤ |p.2.2| := by linarith
    exact hPole2.congr_of_eventuallyEq (pansuDefiningFun1_eq_pole hz31)

private lemma pansuDefiningFun1_lt_zero_iff (p : ℝ × ℝ × ℝ) :
    pansuDefiningFun1 p < 0 ↔ p ∈ pansuBall 1 := by
  have h035 : (0.35 : ℝ) < π / 8 := by linarith [Real.pi_gt_three]
  by_cases hz_hi : 0.31 ≤ |p.2.2|
  · have h1 : 1 ≤ (p.2.2 ^ 2 - 0.04) / 0.05 := by
      rw [one_le_div (by norm_num), ← sq_abs p.2.2]; nlinarith
    have heq : pansuDefiningFun1 p = pansuPoleF p := by
      simp [pansuDefiningFun1, Real.smoothTransition.one_of_one_le h1]
    rw [heq]; exact pansuPoleF_lt_zero_iff (by linarith)
  · push Not at hz_hi
    have h035_hi : |p.2.2| < 0.35 := lt_trans hz_hi (by norm_num)
    by_cases hz_lo : |p.2.2| < 0.19
    · have h0 : (p.2.2 ^ 2 - 0.04) / 0.05 ≤ 0 := by
        rw [div_nonpos_iff]; right; refine ⟨?_, by norm_num⟩
        rw [← sq_abs p.2.2]; nlinarith [abs_nonneg p.2.2]
      have heq : pansuDefiningFun1 p =
          p.1 ^ 2 + p.2.1 ^ 2 - Real.cos (pansuEqInv p.2.2) ^ 2 := by
        simp [pansuDefiningFun1, Real.smoothTransition.zero_of_nonpos h0]
      rw [heq]; exact pansuEq_lt_zero_iff (hz_lo.trans (by linarith))
    · push Not at hz_lo
      set θ := Real.smoothTransition ((p.2.2 ^ 2 - 0.04) / 0.05)
      set F_eq := p.1 ^ 2 + p.2.1 ^ 2 - Real.cos (pansuEqInv p.2.2) ^ 2
      have hθ0 : 0 ≤ θ := Real.smoothTransition.nonneg _
      have hθ1 : θ ≤ 1 := Real.smoothTransition.le_one _
      have hiff1 : F_eq < 0 ↔ p ∈ pansuBall 1 := pansuEq_lt_zero_iff (h035_hi.trans h035)
      have hiff2 : pansuPoleF p < 0 ↔ p ∈ pansuBall 1 := pansuPoleF_lt_zero_iff (by linarith)
      change (1 - θ) * F_eq + θ * pansuPoleF p < 0 ↔ p ∈ pansuBall 1
      constructor
      · intro h
        by_contra hnot
        have hge1 : 0 ≤ F_eq := not_lt.mp (fun hlt ↦ hnot (hiff1.mp hlt))
        have hge2 : 0 ≤ pansuPoleF p := not_lt.mp (fun hlt ↦ hnot (hiff2.mp hlt))
        linarith [mul_nonneg (sub_nonneg.mpr hθ1) hge1, mul_nonneg hθ0 hge2]
      · intro hp
        have hlt1 : F_eq < 0 := hiff1.mpr hp
        have hlt2 : pansuPoleF p < 0 := hiff2.mpr hp
        rcases eq_or_lt_of_le hθ0 with h0 | hpos
        · rw [← h0, sub_zero, one_mul, zero_mul, add_zero]; exact hlt1
        · exact add_neg_of_nonpos_of_neg
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ1) hlt1.le)
            (mul_neg_of_pos_of_neg hpos hlt2)

private lemma pansuDefiningFun1_deriv_at_zero {p : ℝ × ℝ × ℝ}
    (h0 : pansuDefiningFun1 p = 0) :
    0 < fderiv ℝ pansuDefiningFun1 p (parabolicRadialField p) ∧
    (p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizGrad pansuDefiningFun1 p ≠ 0) := by
  let F_eq : ℝ × ℝ × ℝ → ℝ :=
    fun q ↦ q.1 ^ 2 + q.2.1 ^ 2 - Real.cos (pansuEqInv q.2.2) ^ 2
  by_cases hz_hi : 0.31 ≤ |p.2.2|
  · have hev := pansuDefiningFun1_eq_pole hz_hi
    have hfd_eq : fderiv ℝ pansuDefiningFun1 p = fderiv ℝ pansuPoleF p := hev.fderiv_eq
    refine ⟨hfd_eq ▸ pansuPoleF_rad_deriv_pos (by linarith), fun hp_ne h0g ↦ ?_⟩
    have hgx : derivX pansuPoleF p = -2 * p.1 * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2) -
        p.2.1 * p.2.2 := by
      rw [derivX_def, pansuPoleF_fderiv]; simp [vecX_def]; ring
    have hgy : derivY pansuPoleF p = -2 * p.2.1 * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2) +
        p.1 * p.2.2 := by
      rw [derivY_def, pansuPoleF_fderiv]; simp [vecY_def]; ring
    have hgrad_eq : horizGrad pansuDefiningFun1 p = horizGrad pansuPoleF p := by
      ext <;> simp [horizGrad_def, derivX_def, derivY_def, hfd_eq]
    rw [hgrad_eq] at h0g
    have hcomb : -p.2.1 * (horizGrad pansuPoleF p).1 + p.1 * (horizGrad pansuPoleF p).2 =
        (p.1 ^ 2 + p.2.1 ^ 2) * p.2.2 := by
      rw [horizGrad_def]; dsimp only; rw [hgx, hgy]; ring
    rw [h0g] at hcomb
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at hcomb
    have hz_ne : p.2.2 ≠ 0 := by intro h; rw [h, abs_zero] at hz_hi; linarith
    exact absurd hcomb.symm (mul_ne_zero hp_ne hz_ne)
  · push Not at hz_hi
    have h035 : (0.35 : ℝ) < π / 8 := by linarith [Real.pi_gt_three]
    have h035_hi : |p.2.2| < 0.35 := lt_trans hz_hi (by norm_num)
    have hF_eq_cd : ContDiffAt ℝ 1 F_eq p := (contDiffAt_pansuEq_fun h035_hi).of_le (by decide)
    have hθ_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦
        Real.smoothTransition ((q.2.2 ^ 2 - 0.04) / 0.05)) p :=
      Real.smoothTransition.contDiffAt.comp p (by fun_prop)
    have hPole_cd : ContDiffAt ℝ 1 pansuPoleF p := by
      change ContDiffAt ℝ 1
        (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ 2 - pansuPoleProf (q.1 ^ 2 + q.2.1 ^ 2)) p
      exact (by fun_prop : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ 2) p).sub
        (contDiff_one_pansuPoleProf.contDiffAt.comp p (by fun_prop))
    let θfun : ℝ × ℝ × ℝ → ℝ :=
      fun q ↦ Real.smoothTransition ((q.2.2 ^ 2 - 0.04) / 0.05)
    have hdθ : HasFDerivAt θfun (fderiv ℝ θfun p) p :=
      (hθ_cd.differentiableAt one_ne_zero).hasFDerivAt
    have hdF : HasFDerivAt F_eq (fderiv ℝ F_eq p) p :=
      (hF_eq_cd.differentiableAt one_ne_zero).hasFDerivAt
    have hdP : HasFDerivAt pansuPoleF (fderiv ℝ pansuPoleF p) p :=
      (hPole_cd.differentiableAt one_ne_zero).hasFDerivAt
    have hd_comb : HasFDerivAt pansuDefiningFun1
        (((1 - θfun p) • fderiv ℝ F_eq p + (-F_eq p) • fderiv ℝ θfun p) +
          (θfun p • fderiv ℝ pansuPoleF p + pansuPoleF p • fderiv ℝ θfun p)) p := by
      have h1 : HasFDerivAt (((fun _ ↦ 1) - θfun) * F_eq)
          ((1 - θfun p) • fderiv ℝ F_eq p + (-F_eq p) • fderiv ℝ θfun p) p := by
        convert ((hasFDerivAt_const (1 : ℝ) p).sub hdθ).mul hdF using 1
        simp [smul_neg, neg_smul]
      exact h1.add (hdθ.mul hdP)
    have hθ0 : 0 ≤ θfun p := Real.smoothTransition.nonneg _
    have hθ1 : θfun p ≤ 1 := Real.smoothTransition.le_one _
    have hF0_and_P0 : F_eq p = 0 ∧ (0 < θfun p → pansuPoleF p = 0) := by
      by_cases hz_lo : |p.2.2| < 0.19
      · have h0_le : (p.2.2 ^ 2 - 0.04) / 0.05 ≤ 0 := by
          rw [div_nonpos_iff]; right
          exact ⟨by rw [← sq_abs p.2.2]; nlinarith [abs_nonneg p.2.2], by norm_num⟩
        have hθz : θfun p = 0 := Real.smoothTransition.zero_of_nonpos h0_le
        refine ⟨by simpa [pansuDefiningFun1, θfun, F_eq, hθz] using h0, fun hpos ↦ ?_⟩
        linarith
      · push Not at hz_lo
        have h1 := pansuEq_lt_zero_iff (h035_hi.trans h035) (p := p)
        have h2 := pansuPoleF_lt_zero_iff (by linarith) (p := p)
        have h1z := pansuEq_eq_zero_iff h035_hi (p := p)
        have h2z := pansuPoleF_eq_zero_iff (by linarith) (p := p)
        change (1 - θfun p) * F_eq p + θfun p * pansuPoleF p = 0 at h0
        have hFeq_not_neg : ¬ F_eq p < 0 := fun hlt ↦ by
          have hlt2 := h2.mpr (h1.mp hlt)
          rcases eq_or_lt_of_le hθ0 with h0t | hpost
          · rw [← h0t, sub_zero, one_mul, zero_mul, add_zero] at h0; linarith
          · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ1) hlt.le,
              mul_neg_of_pos_of_neg hpost hlt2]
        have hP_nn : 0 ≤ pansuPoleF p := not_lt.mp fun hlt ↦ hFeq_not_neg (h1.mpr (h2.mp hlt))
        have hFeq_nn : 0 ≤ F_eq p := not_lt.mp hFeq_not_neg
        have hterm1 : (1 - θfun p) * F_eq p = 0 := by
          linarith [mul_nonneg (sub_nonneg.mpr hθ1) hFeq_nn, mul_nonneg hθ0 hP_nn]
        have hterm2 : θfun p * pansuPoleF p = 0 := by linarith
        rcases mul_eq_zero.mp hterm1 with h1t | hFeq0
        · have hθ_eq1 : θfun p = 1 := by linarith
          have hP0 : pansuPoleF p = 0 := by simpa [hθ_eq1] using hterm2
          have hz2 := h2z.mp hP0
          exact ⟨h1z.mpr ⟨hz2.1.le, hz2.2⟩, fun _ ↦ hP0⟩
        · exact ⟨hFeq0, fun hpos ↦ (mul_eq_zero.mp hterm2).resolve_left hpos.ne'⟩
    have hfd_val : fderiv ℝ pansuDefiningFun1 p =
        (1 - θfun p) • fderiv ℝ F_eq p + θfun p • fderiv ℝ pansuPoleF p := by
      rw [hd_comb.fderiv, hF0_and_P0.1, neg_zero, zero_smul, add_zero]
      rcases eq_or_lt_of_le hθ0 with h0t | hpost
      · have hθz : θfun p = 0 := h0t.symm
        have hfdθ : fderiv ℝ θfun p = 0 := by
          have harg_d : HasDerivAt (fun z : ℝ ↦ (z ^ 2 - 0.04) / 0.05)
              (2 * p.2.2 / 0.05) p.2.2 :=
            (((hasDerivAt_pow 2 p.2.2).sub_const 0.04).div_const 0.05).congr_deriv (by ring)
          have hst_d : HasDerivAt (fun z : ℝ ↦ Real.smoothTransition ((z ^ 2 - 0.04) / 0.05))
              (deriv Real.smoothTransition ((p.2.2 ^ 2 - 0.04) / 0.05) * (2 * p.2.2 / 0.05))
              p.2.2 :=
            (((Real.smoothTransition.contDiff (n := 1)).differentiable
              one_ne_zero _).hasDerivAt).comp p.2.2 harg_d
          have hmin : IsLocalMin Real.smoothTransition ((p.2.2 ^ 2 - 0.04) / 0.05) :=
            Eventually.of_forall fun x ↦ by
              change θfun p ≤ Real.smoothTransition x
              rw [hθz]
              exact Real.smoothTransition.nonneg x
          have hst0 : deriv Real.smoothTransition ((p.2.2 ^ 2 - 0.04) / 0.05) = 0 :=
            hmin.deriv_eq_zero
          have htot_θ : HasFDerivAt θfun (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p := by
            have hsnd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
                ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
                  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
              hasFDerivAt_snd.comp p hasFDerivAt_snd
            have hcomp := hst_d.comp_hasFDerivAt p hsnd
            rw [hst0, zero_mul, zero_smul] at hcomp
            exact hcomp
          exact htot_θ.fderiv
        rw [hfdθ, smul_zero, add_zero, hθz, zero_smul, add_zero]
      · rw [hF0_and_P0.2 hpost, zero_smul, add_zero]
    refine ⟨?_, fun hp_ne h0g ↦ ?_⟩
    · rw [hfd_val, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      have hrad_F : 0 < fderiv ℝ F_eq p (parabolicRadialField p) :=
        pansuEq_rad_deriv_pos h035_hi hF0_and_P0.1
      rcases eq_or_lt_of_le hθ0 with h0t | hpost
      · rw [← h0t]; simpa using hrad_F
      · have hz_ge : 0.2 ≤ |p.2.2| := by
          by_contra hlt; push Not at hlt
          have h0_le : (p.2.2 ^ 2 - 0.04) / 0.05 ≤ 0 := by
            rw [div_nonpos_iff]; right
            exact ⟨by rw [← sq_abs p.2.2]; nlinarith [abs_nonneg p.2.2], by norm_num⟩
          have hθz : θfun p = 0 := Real.smoothTransition.zero_of_nonpos h0_le
          linarith
        have hrad_P : 0 < fderiv ℝ pansuPoleF p (parabolicRadialField p) :=
          pansuPoleF_rad_deriv_pos (by linarith)
        rcases eq_or_lt_of_le hθ1 with h1t | hltt
        · rw [h1t]; simpa using hrad_P
        · exact add_pos (mul_pos (sub_pos.mpr hltt) hrad_F) (mul_pos hpost hrad_P)
    · have hfdX : derivX pansuDefiningFun1 p =
          (1 - θfun p) * derivX F_eq p + θfun p * derivX pansuPoleF p := by
        rw [derivX_def, derivX_def, derivX_def, hfd_val]; simp
      have hfdY : derivY pansuDefiningFun1 p =
          (1 - θfun p) * derivY F_eq p + θfun p * derivY pansuPoleF p := by
        rw [derivY_def, derivY_def, derivY_def, hfd_val]; simp
      have hgx_F : derivX F_eq p =
          2 * p.1 - 2 * p.2.1 * (Real.sin (pansuEqInv p.2.2) / Real.cos (pansuEqInv p.2.2)) := by
        rw [derivX_def, pansuEq_fderiv h035_hi]; simp [vecX_def]; ring
      have hgy_F : derivY F_eq p =
          2 * p.2.1 + 2 * p.1 * (Real.sin (pansuEqInv p.2.2) / Real.cos (pansuEqInv p.2.2)) := by
        rw [derivY_def, pansuEq_fderiv h035_hi]; simp [vecY_def]; ring
      have hgx_P : derivX pansuPoleF p =
          -2 * p.1 * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2) - p.2.1 * p.2.2 := by
        rw [derivX_def, pansuPoleF_fderiv]; simp [vecX_def]; ring
      have hgy_P : derivY pansuPoleF p =
          -2 * p.2.1 * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2) + p.1 * p.2.2 := by
        rw [derivY_def, pansuPoleF_fderiv]; simp [vecY_def]; ring
      by_cases hz_lt3 : |p.2.2| < 0.3
      · have hlt1 : (p.2.2 ^ 2 - 0.04) / 0.05 < 1 := by
          rw [div_lt_one (by norm_num), ← sq_abs p.2.2]; nlinarith [abs_nonneg p.2.2]
        have hθ_lt1 : θfun p < 1 := Real.smoothTransition.lt_one_of_lt_one hlt1
        have hcomb : p.1 * (horizGrad pansuDefiningFun1 p).1 +
            p.2.1 * (horizGrad pansuDefiningFun1 p).2 =
            (1 - θfun p) * (2 * (p.1 ^ 2 + p.2.1 ^ 2)) +
            θfun p * (-2 * (p.1 ^ 2 + p.2.1 ^ 2) * pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2)) := by
          rw [horizGrad_def]; dsimp only; rw [hfdX, hfdY, hgx_F, hgy_F, hgx_P, hgy_P]; ring
        rw [h0g] at hcomb
        simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at hcomb
        have hr_pos : 0 < p.1 ^ 2 + p.2.1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hp_ne)
        have h1pos : 0 < (1 - θfun p) * (2 * (p.1 ^ 2 + p.2.1 ^ 2)) :=
          mul_pos (sub_pos.mpr hθ_lt1) (mul_pos two_pos hr_pos)
        have h2nn : 0 ≤ θfun p * (-2 * (p.1 ^ 2 + p.2.1 ^ 2) *
            pansuPoleProfDeriv (p.1 ^ 2 + p.2.1 ^ 2)) :=
          mul_nonneg hθ0
            (mul_nonneg_of_nonpos_of_nonpos (by linarith) (pansuPoleProfDeriv_nonpos _))
        linarith
      · push Not at hz_lt3
        have h1_le : 1 ≤ (p.2.2 ^ 2 - 0.04) / 0.05 := by
          rw [one_le_div (by norm_num), ← sq_abs p.2.2]; nlinarith
        have hθ_eq1 : θfun p = 1 := Real.smoothTransition.one_of_one_le h1_le
        have hcomb : -p.2.1 * (horizGrad pansuDefiningFun1 p).1 +
            p.1 * (horizGrad pansuDefiningFun1 p).2 = (p.1 ^ 2 + p.2.1 ^ 2) * p.2.2 := by
          rw [horizGrad_def]; dsimp only; rw [hfdX, hfdY, hθ_eq1, hgx_P, hgy_P]; ring
        rw [h0g] at hcomb
        simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at hcomb
        have hz_ne : p.2.2 ≠ 0 := by intro h; rw [h, abs_zero] at hz_lt3; linarith
        exact absurd hcomb.symm (mul_ne_zero hp_ne hz_ne)

private lemma pansuDefiningFun1_frontier (p : ℝ × ℝ × ℝ) :
    p ∈ frontier (pansuBall 1) ↔ pansuDefiningFun1 p = 0 := by
  rw [(isOpen_pansuBall 1).frontier_eq, Set.mem_sdiff]
  have hcl_sub : closure (pansuBall 1) ⊆ {q | pansuDefiningFun1 q ≤ 0} :=
    closure_minimal (fun q hq ↦ (pansuDefiningFun1_lt_zero_iff q |>.mpr hq).le)
      (isClosed_le pansuDefiningFun1_contDiff.continuous continuous_const)
  constructor
  · rintro ⟨hcl, hnot⟩
    exact le_antisymm (hcl_sub hcl)
      (not_lt.mp fun hlt ↦ hnot (pansuDefiningFun1_lt_zero_iff p |>.mp hlt))
  · intro h0
    refine ⟨?_, fun hm ↦ (pansuDefiningFun1_lt_zero_iff p |>.mpr hm).ne h0⟩
    have hrad := (pansuDefiningFun1_deriv_at_zero h0).1
    have hcomp : HasDerivAt (fun t : ℝ ↦ pansuDefiningFun1 (symmDilation t p))
        (fderiv ℝ pansuDefiningFun1 p (parabolicRadialField p)) 1 := by
      have hd : HasDerivAt (fun t : ℝ ↦ symmDilation t p) (parabolicRadialField p) 1 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * p.1) p.1 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const p.1
        have h2 : HasDerivAt (fun t : ℝ ↦ t * p.2.1) p.2.1 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const p.2.1
        have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * p.2.2) (2 * p.2.2) 1 := by
          simpa [pow_one] using (hasDerivAt_pow 2 (1 : ℝ)).mul_const p.2.2
        exact h1.prodMk (h2.prodMk h3)
      have hf : HasFDerivAt pansuDefiningFun1 (fderiv ℝ pansuDefiningFun1 p)
          (symmDilation (1 : ℝ) p) := by
        simpa [symmDilation_one] using
          (pansuDefiningFun1_contDiff.differentiable one_ne_zero p).hasFDerivAt
      exact hf.comp_hasDerivAt 1 hd
    have hslope : Tendsto (fun t : ℝ ↦ (pansuDefiningFun1 (symmDilation t p) - 0) / (t - 1))
        (𝓝[<] 1) (𝓝 (fderiv ℝ pansuDefiningFun1 p (parabolicRadialField p))) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
        (nhdsWithin_mono 1 (show Iio (1 : ℝ) ⊆ {1}ᶜ from fun _ hx ↦ hx.ne))
      refine h.congr fun t ↦ ?_
      simp [slope_def_field, symmDilation_one, h0]
    have hev_neg : ∀ᶠ t in 𝓝[<] (1 : ℝ), symmDilation t p ∈ pansuBall 1 := by
      filter_upwards [hslope.eventually (Ioi_mem_nhds hrad), self_mem_nhdsWithin] with t ht hlt
      have hsub : t - 1 < 0 := sub_neg.mpr hlt
      have hval : pansuDefiningFun1 (symmDilation t p) < 0 := by
        have hm := mul_neg_of_pos_of_neg ht hsub
        rwa [sub_zero, div_mul_cancel₀ _ hsub.ne] at hm
      exact (pansuDefiningFun1_lt_zero_iff _).mp hval
    have hcont : Continuous (fun t : ℝ ↦ symmDilation t p) := by
      change Continuous (fun t : ℝ ↦ (t * p.1, t * p.2.1, t ^ 2 * p.2.2)); fun_prop
    have hlim : Tendsto (fun t : ℝ ↦ symmDilation t p) (𝓝[<] 1) (𝓝 p) := by
      simpa [symmDilation_one] using (hcont.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    exact mem_closure_of_tendsto hlim hev_neg

private lemma pansuProfile_one_contDiffOn : ContDiffOn ℝ 2 (pansuProfile 1) (Ioo 0 1) := by
  intro r hr
  refine ContDiffAt.contDiffWithinAt ?_
  have harc : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.arccos (t / 1)) r := by
    have h1 : ContDiffAt ℝ 2 Real.arccos r :=
      Real.contDiffAt_arccos (ne_of_gt (by linarith [hr.1])) (ne_of_lt (by linarith [hr.2]))
    simpa only [div_one] using h1
  have hrem : ContDiffAt ℝ 2 (fun t : ℝ ↦ √(1 ^ 2 - t ^ 2)) r :=
    (Real.contDiffAt_sqrt (by nlinarith [hr.1, hr.2])).comp r (by fun_prop)
  have heq : pansuProfile 1 = fun t : ℝ ↦
      (1 / 4) * 1 ^ 2 * Real.arccos (t / 1) + (1 / 4) * t * √(1 ^ 2 - t ^ 2) :=
    funext (pansuProfile_def 1)
  rw [heq]
  exact (contDiffAt_const.mul harc).add ((contDiffAt_const.mul contDiffAt_id).mul hrem)

private lemma pansuProfile_one_surf_integrableOn :
    IntegrableOn (fun r ↦ r * √((deriv (pansuProfile 1) r) ^ 2 + r ^ 2 / 4))
      (Ioo 0 1) volume := by
  have hcongr : EqOn (fun r ↦ r * √((deriv (pansuProfile 1) r) ^ 2 + r ^ 2 / 4))
      (fun r ↦ (1 / 2) * (r ^ 2 / √(1 - r ^ 2))) (Ioo 0 1) := fun r hr ↦ by
    dsimp only
    have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsq_pos := Real.sqrt_pos.mpr hpos
    rw [(hasDerivAt_pansuProfile zero_lt_one (by rw [abs_of_pos hr.1]; exact hr.2)).deriv,
      show (-r ^ 2 / (2 * √(1 ^ 2 - r ^ 2))) ^ 2 + r ^ 2 / 4 =
        r ^ 2 / (4 * (1 - r ^ 2)) by
        rw [one_pow]; field_simp [hpos.ne', hsq_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr.1.le,
      show 4 * (1 - r ^ 2) = 2 ^ 2 * (1 - r ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [hsq_pos.ne']
  have hsub : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    simpa using (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num))).comp_sub_left
      1).symm
  have hint : IntegrableOn (fun r ↦ r ^ 2 / √(1 - r ^ 2)) (Ioo 0 1) volume := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hsub).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hRm : 0 < 1 - r := sub_pos.mpr hr.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnum : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    have hden : √(1 - r) ≤ √(1 - r ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr.1, hr.2])
    have hdiv : r ^ 2 / √(1 - r ^ 2) ≤ 1 / √(1 - r) := by gcongr
    refine hdiv.trans_eq ?_
    rw [Real.rpow_neg hRm.le, ← Real.sqrt_eq_rpow, one_div]
  exact IntegrableOn.congr_fun (hint.const_mul (1 / 2)) (fun _ hr ↦ (hcongr hr).symm)
    measurableSet_Ioo

private lemma isClassB_pansuBall_one : IsClassB (pansuBall 1) 2 2 := by
  have hBeq_ax : pansuBall 1 = axialDomain 1 (pansuProfile 1) := by ext; simp
  have hBeq_F : pansuBall 1 = {p | pansuDefiningFun1 p < 0} :=
    ext fun p ↦ (pansuDefiningFun1_lt_zero_iff p).symm
  have hFr : frontier (pansuBall 1) = {p | pansuDefiningFun1 p = 0} :=
    ext pansuDefiningFun1_frontier
  have hSt : IsStrictlyParabolicStarshaped (pansuBall 1) pansuDefiningFun1 :=
    ⟨pansuDefiningFun1_contDiff, isBounded_pansuBall 1, zero_mem_pansuBall zero_lt_one,
      hBeq_F, hFr, fun p hp ↦ (pansuDefiningFun1_deriv_at_zero (by rwa [hFr] at hp)).1⟩
  have hf_cont : ContinuousOn (pansuProfile 1) (Icc 0 1) :=
    (by rw [funext (pansuProfile_def 1)]; fun_prop : Continuous (pansuProfile 1)).continuousOn
  have hf_pos : ∀ r ∈ Ico 0 (1 : ℝ), 0 < pansuProfile 1 r := fun r hr ↦ by
    rw [pansuProfile_def]
    have h1 : 0 < Real.arccos (r / 1) := Real.arccos_pos.mpr (by linarith [hr.2])
    have h2 : 0 ≤ 1 / 4 * r * √(1 ^ 2 - r ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) hr.1) (Real.sqrt_nonneg _)
    nlinarith
  have hf_1 : pansuProfile 1 1 = 0 := pansuProfile_self one_ne_zero
  have hgrad : ∀ p ∈ frontier (pansuBall 1), p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 →
      horizGrad pansuDefiningFun1 p ≠ 0 := fun p hp hp_ne ↦
    (pansuDefiningFun1_deriv_at_zero (by rwa [hFr] at hp)).2 hp_ne
  refine ⟨by norm_num, le_rfl, 1, pansuProfile 1, pansuDefiningFun1, zero_lt_one, hBeq_ax,
    hf_cont, hf_pos, hf_1, pansuProfile_one_contDiffOn, pansuProfile_one_surf_integrableOn,
    hSt, pansuDefiningFun1_contDiffOn_offZAxis, fun p hp hp_ne ↦ ⟨hgrad p hp hp_ne, ?_⟩⟩
  exact levelSetHorizMeanCurv_mem_Icc_of_axialDomain zero_lt_one hf_cont hf_pos hf_1
    pansuProfile_one_contDiffOn
    (fun r hr ↦ by rw [axialHorizMeanCurv_pansuProfile hr.1 hr.2]; norm_num)
    pansuDefiningFun1_contDiffOn_offZAxis (hBeq_ax.symm.trans hBeq_F)
    (fun q hq hq_ne ↦ hgrad q (hBeq_ax ▸ hq) hq_ne) (hBeq_ax ▸ hp) hp_ne

/-- Every Pansu ball `pansuBall R` (`R > 0`) belongs to class `ℬ` with constant horizontal mean
curvature `δ = H₀ = 2 / R`. -/
theorem isClassB_pansuBall {R : ℝ} (hR : 0 < R) :
    IsClassB (pansuBall R) (2 / R) (2 / R) := by
  have hdil := isClassB_pansuBall_one.symmDilation hR
  have himg : Heisenberg.symmDilation R '' pansuBall 1 = pansuBall R := by
    change (fun p : ℝ × ℝ × ℝ ↦ (R * p.1, R * p.2.1, R ^ 2 * p.2.2)) '' pansuBall 1 =
      pansuBall R
    simpa [mul_one] using pansuBall_dilation hR 1
  rwa [himg] at hdil

/-- Every Pansu ball `pansuBall R` (`R > 0`) is globally outward minimizing in `ℍ¹`. -/
theorem isOutwardMinimizing_pansuBall {R : ℝ} (hR : 0 < R) :
    IsOutwardMinimizing (pansuBall R) univ :=
  (isClassB_pansuBall hR).isOutwardMinimizing

/-- Every left-translated Pansu ball `symmLeftMul g '' pansuBall R` (`R > 0`) is globally outward
minimizing in `ℍ¹`. -/
theorem isOutwardMinimizing_symmLeftMul_pansuBall {R : ℝ} (hR : 0 < R) (g : ℝ × ℝ × ℝ) :
    IsOutwardMinimizing (symmLeftMul g '' pansuBall R) univ :=
  (isOutwardMinimizing_pansuBall hR).image_symmLeftMul g

/-- Outward-minimizing intersection bound for Pansu balls:
`P_ℍ(G ∩ pansuBall R) ≤ P_ℍ(G)` for every `ℍ`-Caccioppoli set `G` and `R > 0`. -/
theorem horizPerim_inter_pansuBall_le {R : ℝ} (hR : 0 < R) {G : Set (ℝ × ℝ × ℝ)}
    (hG : IsCaccioppoliSet G) :
    horizPerim (G ∩ pansuBall R) univ ≤ horizPerim G univ :=
  le_self_add.trans ((isClassB_pansuBall hR).horizPerim_ge_inter_add_volume_sdiff_one hG)

/-- Explicit quantitative outward minimality (superset form) for Pansu balls:
`P_ℍ(B_P^R) + ((2 / R) / dilationSup (pansuBall R) F) * |F \ B_P^R| ≤ P_ℍ(F)`
for `F ⊇ B_P^R`. -/
theorem pansuBall_horizPerim_ge_add_volume_sdiff {R : ℝ} (hR : 0 < R)
    {F : Set (ℝ × ℝ × ℝ)} (hF : IsCaccioppoliSet F) (hBF : pansuBall R ⊆ F) :
    horizPerim (pansuBall R) univ +
        ENNReal.ofReal (2 / R) / dilationSup (pansuBall R) F * volume (F \ pansuBall R) ≤
      horizPerim F univ :=
  (isClassB_pansuBall hR).horizPerim_ge_add_volume_sdiff hF hBF

/-- Explicit quantitative outward minimality (general intersection form) for Pansu balls:
`P_ℍ(G ∩ B_P^R) + ((2 / R) / max (dilationSup (pansuBall R) G) 1) * |G \ B_P^R| ≤`
`P_ℍ(G)`. -/
theorem pansuBall_horizPerim_ge_inter_add_volume_sdiff {R : ℝ} (hR : 0 < R)
    {G : Set (ℝ × ℝ × ℝ)} (hG : IsCaccioppoliSet G) :
    horizPerim (G ∩ pansuBall R) univ +
        ENNReal.ofReal (2 / R) / max (dilationSup (pansuBall R) G) 1 *
          volume (G \ pansuBall R) ≤
      horizPerim G univ :=
  (isClassB_pansuBall hR).horizPerim_ge_inter_add_volume_sdiff_one hG

end PansuClassB

end Heisenberg

