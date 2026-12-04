/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticCriticalSet.PlaneTilt
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cubic-Hermite Radial Bumps and `C^{1,1}` Partitions of Unity

This file constructs the explicit `C^{1,1}` cubic-Hermite radial bump `radialBump` on `ℝ^d`
with arbitrary radii `0 ≤ r₁ < r₂` (equal to `1` on `closedBall z r₁` and `0` outside
`ball z r₂`) together with its explicit Fréchet derivative `radialBumpDeriv`, and the
associated finite `C^{1,1}` partition of unity `pouWeight Z r₁ r₂ z` on a finite center set
`Z ⊂ ℝ^d`, with explicit derivative and derivative-Lipschitz bounds in terms of both local
overlap multiplicity and the separation ratio `r₂ / r` of an `r`-separated net. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.EllipticCriticalSet.radialBump`: radial cubic-Hermite bump on `ℝ^d` with
  inner radius `r₁` and outer radius `r₂`.
* `PaperLib.Analysis.EllipticCriticalSet.radialBumpDeriv`: explicit Fréchet derivative of
  `radialBump`.
* `PaperLib.Analysis.EllipticCriticalSet.pouWeight`: normalized finite partition-of-unity weight.
* `PaperLib.Analysis.EllipticCriticalSet.pouWeightDeriv`: explicit Fréchet derivative of
  `pouWeight`.

## Main results

* `PaperLib.Analysis.EllipticCriticalSet.contDiff_radialBump`: `radialBump z r₁ r₂` is `C¹`
  with Lipschitz Fréchet derivative `radialBumpDeriv z r₁ r₂` (`radialBumpDeriv_lip`).
* `PaperLib.Analysis.EllipticCriticalSet.sum_pouWeight_le_one` and
  `PaperLib.Analysis.EllipticCriticalSet.sum_pouWeight_eq_one_of_mem`: partition-of-unity
  normalization bounds.
* `PaperLib.Analysis.EllipticCriticalSet.norm_pouWeightDeriv_le_of_card_le`,
  `PaperLib.Analysis.EllipticCriticalSet.pouWeight_lip_of_card_le`, and
  `PaperLib.Analysis.EllipticCriticalSet.pouWeightDeriv_lip_of_card_le`: `C^{1,1}` bounds in
  terms of local overlap multiplicity `M`.
* `PaperLib.Analysis.EllipticCriticalSet.norm_pouWeightDeriv_le`,
  `PaperLib.Analysis.EllipticCriticalSet.pouWeight_lip`, and
  `PaperLib.Analysis.EllipticCriticalSet.pouWeightDeriv_lip`: explicit `C^{1,1}` bounds for
  `r`-separated finite nets `Z`.

## References

* E. R. Reifenberg, *Solution of the Plateau problem for m-dimensional surfaces of varying
  topological type*, Acta Mathematica 104 (1960), 1–92.
* G. David and T. Toro, *Reifenberg parameterizations for sets with holes*, Mem. Amer. Math.
  Soc. 215 (2011), no. 1012.
* A. Naber and D. Valtorta, *Rectifiable-Reifenberg and the regularity of stationary and
  minimizing harmonic maps*, Ann. of Math. 185 (2017), 131–227.
-/

open scoped InnerProductSpace BigOperators
open Set Filter

namespace PaperLib.Analysis.EllipticCriticalSet

public section

private noncomputable def hermiteProfile (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if s < 1 then 1 - 3 * s ^ 2 + 2 * s ^ 3 else 0

private noncomputable def hermiteProfileDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s < 1 then 6 * s * (s - 1) else 0

private lemma hermiteProfile_bounds (s : ℝ) :
    0 ≤ hermiteProfile s ∧ hermiteProfile s ≤ 1 := by
  unfold hermiteProfile
  split_ifs with h0 h1
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h0
    have hfac : 1 - 3 * s ^ 2 + 2 * s ^ 3 = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    have hsub : 1 - (1 - 3 * s ^ 2 + 2 * s ^ 3) = s ^ 2 * (3 - 2 * s) := by ring
    constructor
    · rw [hfac]; nlinarith [sq_nonneg (1 - s)]
    · have : 0 ≤ s ^ 2 * (3 - 2 * s) := by nlinarith [sq_nonneg s]
      linarith
  · exact ⟨le_rfl, zero_le_one⟩

private lemma hermiteProfile_eq_one {s : ℝ} (hs : s ≤ 0) : hermiteProfile s = 1 := by
  unfold hermiteProfile; simp [hs]

private lemma hermiteProfile_eq_zero {s : ℝ} (hs : 1 ≤ s) : hermiteProfile s = 0 := by
  unfold hermiteProfile
  have h1 : ¬ s ≤ 0 := by linarith
  have h2 : ¬ s < 1 := not_lt.mpr hs
  simp [h1, h2]

private lemma hermiteProfileDeriv_eq_zero_of_le {s : ℝ} (hs : s ≤ 0) :
    hermiteProfileDeriv s = 0 := by
  unfold hermiteProfileDeriv; simp [hs]

private lemma hermiteProfileDeriv_eq_zero_of_ge {s : ℝ} (hs : 1 ≤ s) :
    hermiteProfileDeriv s = 0 := by
  unfold hermiteProfileDeriv
  have h1 : ¬ s ≤ 0 := by linarith
  have h2 : ¬ s < 1 := not_lt.mpr hs
  simp [h1, h2]

private lemma abs_hermiteProfileDeriv_le (s : ℝ) : |hermiteProfileDeriv s| ≤ 3 / 2 := by
  unfold hermiteProfileDeriv
  split_ifs with h0 h1
  · simp; norm_num
  · push Not at h0
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s - 1 / 2)]
  · simp; norm_num

private lemma hermiteProfileDeriv_lip (s₁ s₂ : ℝ) :
    |hermiteProfileDeriv s₁ - hermiteProfileDeriv s₂| ≤ 6 * |s₁ - s₂| := by
  let c : ℝ → ℝ := fun s ↦ max 0 (min 1 s)
  have hcl : ∀ s, hermiteProfileDeriv s = 6 * c s * (c s - 1) := fun s ↦ by
    unfold hermiteProfileDeriv
    dsimp only [c]
    split_ifs with h0 h1
    · have : max 0 (min 1 s) = 0 := by rw [min_eq_right (by linarith), max_eq_left h0]
      rw [this]; ring
    · push Not at h0
      have : max 0 (min 1 s) = s := by rw [min_eq_right h1.le, max_eq_right h0.le]
      rw [this]
    · push Not at h0 h1
      have : max 0 (min 1 s) = 1 := by rw [min_eq_left h1, max_eq_right zero_le_one]
      rw [this]; ring
  have hc_mem : ∀ s, 0 ≤ c s ∧ c s ≤ 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmin_lip : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    have h1 := le_abs_self (a - b)
    have h2 := neg_le_abs (a - b)
    rw [abs_le]
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self]; constructor <;> linarith [abs_nonneg (a - b)]
    · rw [min_eq_left ha, min_eq_right hb]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_left hb]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_right hb]; exact ⟨by linarith, by linarith⟩
  have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    have h1 := le_abs_self (a - b)
    have h2 := neg_le_abs (a - b)
    rw [abs_le]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith
    · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self]; constructor <;> linarith [abs_nonneg (a - b)]
  have hc_lip : |c s₁ - c s₂| ≤ |s₁ - s₂| :=
    (hmax_lip (min 1 s₁) (min 1 s₂)).trans (hmin_lip s₁ s₂)
  rw [hcl s₁, hcl s₂]
  have hfac : 6 * c s₁ * (c s₁ - 1) - 6 * c s₂ * (c s₂ - 1) =
      6 * (c s₁ - c s₂) * (c s₁ + c s₂ - 1) := by ring
  rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hsum_abs : |c s₁ + c s₂ - 1| ≤ 1 := by
    rw [abs_le]
    have h1 := hc_mem s₁
    have h2 := hc_mem s₂
    constructor <;> linarith
  calc 6 * |c s₁ - c s₂| * |c s₁ + c s₂ - 1|
      ≤ 6 * |c s₁ - c s₂| * 1 := by gcongr
    _ = 6 * |c s₁ - c s₂| := mul_one _
    _ ≤ 6 * |s₁ - s₂| := by gcongr

private lemma hasDerivAt_hermiteProfile (s : ℝ) :
    HasDerivAt hermiteProfile (hermiteProfileDeriv s) s := by
  have hpoly : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ 1 - 3 * t ^ 2 + 2 * t ^ 3) (6 * x * (x - 1)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - 3 * t ^ 2 + 2 * t ^ 3)
        (0 - 3 * (2 * x ^ (2 - 1)) + 2 * (3 * x ^ (3 - 1))) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 3)).add
        ((hasDerivAt_pow 3 x).const_mul 2)
    convert h1 using 1; ring
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have hd : hermiteProfileDeriv s = 0 := hermiteProfileDeriv_eq_zero_of_le hs0.le
    rw [hd]
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs0] with t ht
    exact hermiteProfile_eq_one (le_of_lt ht)
  · have hd : hermiteProfileDeriv 0 = 0 := hermiteProfileDeriv_eq_zero_of_le le_rfl
    rw [hd]
    have hL : HasDerivWithinAt hermiteProfile 0 (Iic (0 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
        (fun t ht ↦ hermiteProfile_eq_one ht) (hermiteProfile_eq_one le_rfl)
    have hR : HasDerivWithinAt hermiteProfile 0 (Ici (0 : ℝ)) 0 := by
      have h0 :
          HasDerivWithinAt (fun t : ℝ ↦ 1 - 3 * t ^ 2 + 2 * t ^ 3) 0 (Ici (0 : ℝ)) 0 := by
        simpa using (hpoly 0).hasDerivWithinAt (s := Ici (0 : ℝ))
      refine h0.congr_of_eventuallyEq ?_ (by simp [hermiteProfile])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with t ht1 ht0
      unfold hermiteProfile
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simp
      · have hnot : ¬ t ≤ 0 := not_le.mpr ht0'
        have ht1' : t < 1 := ht1
        simp [hnot, ht1']
    have hunion := hL.union hR
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hd : hermiteProfileDeriv s = 6 * s * (s - 1) := by
        unfold hermiteProfileDeriv; simp [not_le.mpr hs0, hs1]
      rw [hd]
      refine (hpoly s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs0 hs1] with t ⟨ht0, ht1⟩
      unfold hermiteProfile
      simp [not_le.mpr ht0, ht1]
    · have hd : hermiteProfileDeriv 1 = 0 := hermiteProfileDeriv_eq_zero_of_ge le_rfl
      rw [hd]
      have hL : HasDerivWithinAt hermiteProfile 0 (Iic (1 : ℝ)) 1 := by
        have h1 :
            HasDerivWithinAt (fun t : ℝ ↦ 1 - 3 * t ^ 2 + 2 * t ^ 3) 0 (Iic (1 : ℝ)) 1 := by
          simpa using (hpoly 1).hasDerivWithinAt (s := Iic (1 : ℝ))
        refine h1.congr_of_eventuallyEq ?_ (by norm_num [hermiteProfile])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with t ht0 ht1
        unfold hermiteProfile
        rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · norm_num
        · have hnot : ¬ t ≤ 0 := not_le.mpr ht0
          simp [hnot, ht1']
      have hR : HasDerivWithinAt hermiteProfile 0 (Ici (1 : ℝ)) 1 :=
        (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
          (fun t ht ↦ hermiteProfile_eq_zero ht) (hermiteProfile_eq_zero le_rfl)
      have hunion := hL.union hR
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion
    · have hd : hermiteProfileDeriv s = 0 := hermiteProfileDeriv_eq_zero_of_ge hs1.le
      rw [hd]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs1] with t ht
      exact hermiteProfile_eq_zero (le_of_lt ht)

private lemma sq_sub_sq_pos {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) :
    0 < r₂ ^ 2 - r₁ ^ 2 := by
  have h1 : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have h2 : 0 < r₂ + r₁ := lt_of_lt_of_le (lt_of_le_of_lt hr₁ hr₁₂) (le_add_of_nonneg_right hr₁)
  nlinarith [mul_pos h1 h2]

/-- Explicit `C^{1,1}` cubic-Hermite radial bump on `ℝ^d` equal to `1` on `closedBall z r₁` and
`0` outside `ball z r₂` when `0 ≤ r₁ < r₂`. -/
noncomputable def radialBump {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hermiteProfile ((‖y - z‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

/-- Explicit Fréchet derivative of `radialBump z r₁ r₂` at `y`. -/
noncomputable def radialBumpDeriv {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (2 / (r₂ ^ 2 - r₁ ^ 2) *
    hermiteProfileDeriv ((‖y - z‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))) • innerSL ℝ (y - z)

theorem radialBump_bounds {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialBump z r₁ r₂ y ∧ radialBump z r₁ r₂ y ≤ 1 :=
  hermiteProfile_bounds _

theorem radialBump_nonneg {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialBump z r₁ r₂ y :=
  (radialBump_bounds z r₁ r₂ y).1

theorem radialBump_le_one {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    radialBump z r₁ r₂ y ≤ 1 :=
  (radialBump_bounds z r₁ r₂ y).2

theorem radialBump_eq_one {d : ℕ} {z y : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hy : ‖y - z‖ ≤ r₁) :
    radialBump z r₁ r₂ y = 1 := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  refine hermiteProfile_eq_one ?_
  refine div_nonpos_of_nonpos_of_nonneg ?_ hΔ.le
  have hsq : ‖y - z‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  linarith

theorem radialBump_eq_zero {d : ℕ} {z y : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hy : r₂ ≤ ‖y - z‖) :
    radialBump z r₁ r₂ y = 0 := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  refine hermiteProfile_eq_zero ?_
  rw [one_le_div hΔ]
  have hsq : r₂ ^ 2 ≤ ‖y - z‖ ^ 2 := pow_le_pow_left₀ hr₂.le hy 2
  linarith

theorem hasFDerivAt_radialBump {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (radialBump z r₁ r₂) (radialBumpDeriv z r₁ r₂ y) y := by
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x - z)
      (ContinuousLinearMap.id ℝ _) y :=
    (hasFDerivAt_id y).sub_const z
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (y - z)) y := by
    have hinner : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - z, x - z⟫_ℝ)
        ((2 : ℝ) • innerSL ℝ (y - z)) y := by
      have h := hsub.inner ℝ hsub
      refine h.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, map_sub, smul_apply, sub_apply,
        innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm (y - z) v, inner_sub_left]
      ring
    refine hinner.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (real_inner_self_eq_norm_sq (x - z)).symm
  have harg : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x - z‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))
      ((r₂ ^ 2 - r₁ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (y - z))) y := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      (hsq.sub_const (r₁ ^ 2)).const_mul (r₂ ^ 2 - r₁ ^ 2)⁻¹
  have hcomp := (hasDerivAt_hermiteProfile
    ((‖y - z‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))).comp_hasFDerivAt y harg
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [radialBumpDeriv, smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

theorem differentiableAt_radialBump {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (radialBump z r₁ r₂) y :=
  (hasFDerivAt_radialBump z r₁ r₂ y).differentiableAt

theorem fderiv_radialBump {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (radialBump z r₁ r₂) y = radialBumpDeriv z r₁ r₂ y :=
  (hasFDerivAt_radialBump z r₁ r₂ y).fderiv

theorem radialBumpDeriv_eq_zero_of_le {d : ℕ} {z y : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hy : ‖y - z‖ ≤ r₁) :
    radialBumpDeriv z r₁ r₂ y = 0 := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have ht : (‖y - z‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ hΔ.le
    have hsq : ‖y - z‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    linarith
  simp [radialBumpDeriv, hermiteProfileDeriv_eq_zero_of_le ht]

theorem radialBumpDeriv_eq_zero_of_ge {d : ℕ} {z y : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hy : r₂ ≤ ‖y - z‖) :
    radialBumpDeriv z r₁ r₂ y = 0 := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  have ht : 1 ≤ (‖y - z‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2) := by
    rw [one_le_div hΔ]
    have hsq : r₂ ^ 2 ≤ ‖y - z‖ ^ 2 := pow_le_pow_left₀ hr₂.le hy 2
    linarith
  simp [radialBumpDeriv, hermiteProfileDeriv_eq_zero_of_ge ht]

theorem norm_radialBumpDeriv_le {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (y : EuclideanSpace ℝ (Fin d)) :
    ‖radialBumpDeriv z r₁ r₂ y‖ ≤ 3 * r₂ / (r₂ ^ 2 - r₁ ^ 2) := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  by_cases hy : r₂ ≤ ‖y - z‖
  · rw [radialBumpDeriv_eq_zero_of_ge hr₁ hr₁₂ hy, norm_zero]
    positivity
  · push Not at hy
    rw [radialBumpDeriv, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 / (r₂ ^ 2 - r₁ ^ 2)), innerSL_apply_norm]
    calc 2 / (r₂ ^ 2 - r₁ ^ 2) * |hermiteProfileDeriv _| * ‖y - z‖
        ≤ 2 / (r₂ ^ 2 - r₁ ^ 2) * (3 / 2) * r₂ := by
          gcongr
          exact abs_hermiteProfileDeriv_le _
      _ = 3 * r₂ / (r₂ ^ 2 - r₁ ^ 2) := by ring

/-- Global Lipschitz bound for `radialBump z r₁ r₂` when `0 ≤ r₁ < r₂`. -/
theorem radialBump_lip {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    |radialBump z r₁ r₂ y₁ - radialBump z r₁ r₂ y₂| ≤
      3 * r₂ / (r₂ ^ 2 - r₁ ^ 2) * ‖y₁ - y₂‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := radialBump z r₁ r₂) (s := Set.univ) (C := 3 * r₂ / (r₂ ^ 2 - r₁ ^ 2))
    (fun y _ ↦ differentiableAt_radialBump z r₁ r₂ y)
    (fun y _ ↦ by
      rw [fderiv_radialBump z r₁ r₂ y]
      exact norm_radialBumpDeriv_le z hr₁ hr₁₂ y)
    convex_univ (Set.mem_univ y₂) (Set.mem_univ y₁)
  simpa only [Real.norm_eq_abs] using h

private lemma radialBumpDeriv_lip_of_lt {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) {y₁ : EuclideanSpace ℝ (Fin d)} (hy₁ : ‖y₁ - z‖ < r₂)
    (y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖radialBumpDeriv z r₁ r₂ y₁ - radialBumpDeriv z r₁ r₂ y₂‖ ≤
      27 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  have hΔ_le : r₂ ^ 2 - r₁ ^ 2 ≤ r₂ ^ 2 := sub_le_self _ (sq_nonneg r₁)
  let t : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (‖y - z‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2)
  let c : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ 2 / (r₂ ^ 2 - r₁ ^ 2) * hermiteProfileDeriv (t y)
  by_cases hy₂ : ‖y₂ - z‖ < r₂
  · have hrew : radialBumpDeriv z r₁ r₂ y₁ - radialBumpDeriv z r₁ r₂ y₂ =
        (c y₁ - c y₂) • innerSL ℝ (y₁ - z) + c y₂ • innerSL ℝ (y₁ - y₂) := by
      ext v
      simp only [radialBumpDeriv, c, t, sub_apply, add_apply, smul_apply, smul_eq_mul,
        innerSL_apply_apply]
      have hsub : ⟪y₁ - z, v⟫_ℝ - ⟪y₂ - z, v⟫_ℝ = ⟪y₁ - y₂, v⟫_ℝ := by
        rw [← inner_sub_left]; congr 1; abel
      rw [← hsub]; ring
    rw [hrew]
    have htdiff : |t y₁ - t y₂| ≤ 2 * r₂ / (r₂ ^ 2 - r₁ ^ 2) * ‖y₁ - y₂‖ := by
      have h1 : t y₁ - t y₂ =
          (‖y₁ - z‖ - ‖y₂ - z‖) * (‖y₁ - z‖ + ‖y₂ - z‖) / (r₂ ^ 2 - r₁ ^ 2) := by
        dsimp only [t]; ring
      rw [h1, abs_div, abs_mul, abs_of_pos hΔ,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hlip : |‖y₁ - z‖ - ‖y₂ - z‖| ≤ ‖y₁ - y₂‖ := by
        simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y₁ - z) (y₂ - z)
      calc |‖y₁ - z‖ - ‖y₂ - z‖| * (‖y₁ - z‖ + ‖y₂ - z‖) / (r₂ ^ 2 - r₁ ^ 2)
          ≤ ‖y₁ - y₂‖ * (2 * r₂) / (r₂ ^ 2 - r₁ ^ 2) := by
            gcongr; linarith [hy₁, hy₂]
        _ = 2 * r₂ / (r₂ ^ 2 - r₁ ^ 2) * ‖y₁ - y₂‖ := by ring
    have hcdiff : |c y₁ - c y₂| ≤ 24 * r₂ / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by
      have h1 : c y₁ - c y₂ =
          2 / (r₂ ^ 2 - r₁ ^ 2) * (hermiteProfileDeriv (t y₁) - hermiteProfileDeriv (t y₂)) := by
        dsimp only [c]; ring
      rw [h1, abs_mul, abs_of_pos (by positivity : 0 < 2 / (r₂ ^ 2 - r₁ ^ 2))]
      calc 2 / (r₂ ^ 2 - r₁ ^ 2) * |hermiteProfileDeriv (t y₁) - hermiteProfileDeriv (t y₂)|
          ≤ 2 / (r₂ ^ 2 - r₁ ^ 2) * (6 * |t y₁ - t y₂|) := by
            gcongr; exact hermiteProfileDeriv_lip _ _
        _ ≤ 2 / (r₂ ^ 2 - r₁ ^ 2) * (6 * (2 * r₂ / (r₂ ^ 2 - r₁ ^ 2) * ‖y₁ - y₂‖)) := by gcongr
        _ = 24 * r₂ / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by field_simp [hΔ.ne']; ring
    have hc2 : |c y₂| ≤ 3 / (r₂ ^ 2 - r₁ ^ 2) := by
      dsimp only [c]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (r₂ ^ 2 - r₁ ^ 2))]
      calc 2 / (r₂ ^ 2 - r₁ ^ 2) * |hermiteProfileDeriv (t y₂)|
          ≤ 2 / (r₂ ^ 2 - r₁ ^ 2) * (3 / 2) := by gcongr; exact abs_hermiteProfileDeriv_le _
        _ = 3 / (r₂ ^ 2 - r₁ ^ 2) := by ring
    calc ‖(c y₁ - c y₂) • innerSL ℝ (y₁ - z) + c y₂ • innerSL ℝ (y₁ - y₂)‖
        ≤ ‖(c y₁ - c y₂) • innerSL ℝ (y₁ - z)‖ + ‖c y₂ • innerSL ℝ (y₁ - y₂)‖ :=
          norm_add_le _ _
      _ = |c y₁ - c y₂| * ‖y₁ - z‖ + |c y₂| * ‖y₁ - y₂‖ := by
          simp only [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
      _ ≤ (24 * r₂ / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖) * r₂ +
            (3 / (r₂ ^ 2 - r₁ ^ 2)) * ‖y₁ - y₂‖ := by
          gcongr
      _ = (24 * r₂ ^ 2 + 3 * (r₂ ^ 2 - r₁ ^ 2)) / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by
          field_simp [hΔ.ne']
      _ ≤ (24 * r₂ ^ 2 + 3 * r₂ ^ 2) / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by gcongr
      _ = 27 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by ring
  · push Not at hy₂
    rw [radialBumpDeriv_eq_zero_of_ge hr₁ hr₁₂ hy₂, sub_zero]
    have hdiff_one : 1 - t y₁ =
        (r₂ - ‖y₁ - z‖) * (r₂ + ‖y₁ - z‖) / (r₂ ^ 2 - r₁ ^ 2) := by
      dsimp only [t]
      field_simp [hΔ.ne']
      ring
    have hnn : 0 ≤ 1 - t y₁ := by
      rw [hdiff_one]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hy₁.le) (add_nonneg hr₂.le (norm_nonneg _)))
        hΔ.le
    have hgap : r₂ - ‖y₁ - z‖ ≤ ‖y₁ - y₂‖ := by
      have hlip : ‖y₂ - z‖ - ‖y₁ - z‖ ≤ ‖y₁ - y₂‖ := by
        calc ‖y₂ - z‖ - ‖y₁ - z‖
            ≤ |‖y₂ - z‖ - ‖y₁ - z‖| := le_abs_self _
          _ ≤ ‖(y₂ - z) - (y₁ - z)‖ := abs_norm_sub_norm_le _ _
          _ = ‖y₂ - y₁‖ := by congr 1; abel
          _ = ‖y₁ - y₂‖ := norm_sub_rev _ _
      linarith [hy₂, hlip]
    have ht1 : |t y₁ - 1| ≤ 2 * r₂ / (r₂ ^ 2 - r₁ ^ 2) * ‖y₁ - y₂‖ := by
      rw [abs_sub_comm, abs_of_nonneg hnn, hdiff_one]
      calc (r₂ - ‖y₁ - z‖) * (r₂ + ‖y₁ - z‖) / (r₂ ^ 2 - r₁ ^ 2)
          ≤ ‖y₁ - y₂‖ * (2 * r₂) / (r₂ ^ 2 - r₁ ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hgap (by linarith [hy₁]) (add_nonneg hr₂.le (norm_nonneg _))
                (norm_nonneg _))
              hΔ.le
        _ = 2 * r₂ / (r₂ ^ 2 - r₁ ^ 2) * ‖y₁ - y₂‖ := by ring
    have hc1 : |c y₁| ≤ 24 * r₂ / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by
      dsimp only [c]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (r₂ ^ 2 - r₁ ^ 2)),
        ← sub_zero (hermiteProfileDeriv (t y₁)), ← hermiteProfileDeriv_eq_zero_of_ge (s :=
          1) le_rfl]
      calc 2 / (r₂ ^ 2 - r₁ ^ 2) * |hermiteProfileDeriv (t y₁) - hermiteProfileDeriv 1|
          ≤ 2 / (r₂ ^ 2 - r₁ ^ 2) * (6 * |t y₁ - 1|) := by
            gcongr; exact hermiteProfileDeriv_lip _ _
        _ ≤ 2 / (r₂ ^ 2 - r₁ ^ 2) * (6 * (2 * r₂ / (r₂ ^ 2 - r₁ ^ 2) * ‖y₁ - y₂‖)) := by gcongr
        _ = 24 * r₂ / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by field_simp [hΔ.ne']; ring
    change ‖c y₁ • innerSL ℝ (y₁ - z)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    calc |c y₁| * ‖y₁ - z‖
        ≤ (24 * r₂ / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖) * r₂ := by
          gcongr
      _ = 24 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by ring
      _ ≤ 27 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by gcongr; norm_num

/-- Global Lipschitz bound for `radialBumpDeriv z r₁ r₂` when `0 ≤ r₁ < r₂`. -/
theorem radialBumpDeriv_lip {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖radialBumpDeriv z r₁ r₂ y₁ - radialBumpDeriv z r₁ r₂ y₂‖ ≤
      27 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  by_cases hy₁ : ‖y₁ - z‖ < r₂
  · exact radialBumpDeriv_lip_of_lt z hr₁ hr₁₂ hy₁ y₂
  · by_cases hy₂ : ‖y₂ - z‖ < r₂
    · rw [norm_sub_rev (radialBumpDeriv z r₁ r₂ y₁), norm_sub_rev y₁ y₂]
      exact radialBumpDeriv_lip_of_lt z hr₁ hr₁₂ hy₂ y₁
    · push Not at hy₁ hy₂
      rw [radialBumpDeriv_eq_zero_of_ge hr₁ hr₁₂ hy₁, radialBumpDeriv_eq_zero_of_ge hr₁ hr₁₂ hy₂,
        sub_self, norm_zero]
      positivity

theorem continuous_radialBumpDeriv {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) : Continuous (radialBumpDeriv z r₁ r₂) := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  rw [Metric.continuous_iff]
  intro y ε hε
  let C : ℝ := 27 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun x hx ↦ ?_⟩
  have hlip : dist (radialBumpDeriv z r₁ r₂ x) (radialBumpDeriv z r₁ r₂ y) ≤ C * dist x y := by
    simpa only [dist_eq_norm, C] using radialBumpDeriv_lip z hr₁ hr₁₂ x y
  calc dist (radialBumpDeriv z r₁ r₂ x) (radialBumpDeriv z r₁ r₂ y)
      ≤ C * dist x y := hlip
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hx hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- `radialBump z r₁ r₂` is `C¹` on `ℝ^d` whenever `0 ≤ r₁ < r₂`. -/
theorem contDiff_radialBump {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) : ContDiff ℝ 1 (radialBump z r₁ r₂) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ differentiableAt_radialBump z r₁ r₂ y, ?_⟩
  have hf : fderiv ℝ (radialBump z r₁ r₂) = radialBumpDeriv z r₁ r₂ := by
    ext1 y
    exact fderiv_radialBump z r₁ r₂ y
  rw [hf]
  exact continuous_radialBumpDeriv z hr₁ hr₁₂

private lemma one_le_prod_one_sub_add_sum {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 ≤ (∏ i ∈ s, (1 - a i)) + ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hxs : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 :=
      fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hx01 := ha x (Finset.mem_insert_self x s)
    have hP_le : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi ↦ by linarith [(hxs i hi).2])
        (fun i hi ↦ by linarith [(hxs i hi).1])
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    nlinarith [ih hxs]

private noncomputable def pouDenom {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d)))
    (r₁ r₂ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∏ w ∈ Z, (1 - radialBump w r₁ r₂ y)) + ∑ w ∈ Z, radialBump w r₁ r₂ y

/-- Normalized `C^{1,1}` partition-of-unity weight associated with `z` relative to finite center
set `Z` and radii `r₁`, `r₂`. -/
noncomputable def pouWeight {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d))) (r₁ r₂ : ℝ)
    (z y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  radialBump z r₁ r₂ y / pouDenom Z r₁ r₂ y

private lemma one_le_pouDenom {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d))) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : 1 ≤ pouDenom Z r₁ r₂ y :=
  one_le_prod_one_sub_add_sum Z (fun w ↦ radialBump w r₁ r₂ y)
    (fun w _ ↦ radialBump_bounds w r₁ r₂ y)

private lemma pouDenom_pos {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d))) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < pouDenom Z r₁ r₂ y :=
  lt_of_lt_of_le zero_lt_one (one_le_pouDenom Z r₁ r₂ y)

@[simp]
theorem pouWeight_empty {d : ℕ} (r₁ r₂ : ℝ) (z y : EuclideanSpace ℝ (Fin d)) :
    pouWeight ∅ r₁ r₂ z y = radialBump z r₁ r₂ y := by
  simp [pouWeight, pouDenom]

theorem pouWeight_nonneg {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d))) (r₁ r₂ : ℝ)
    (z y : EuclideanSpace ℝ (Fin d)) : 0 ≤ pouWeight Z r₁ r₂ z y :=
  div_nonneg (radialBump_nonneg z r₁ r₂ y) (pouDenom_pos Z r₁ r₂ y).le

theorem pouWeight_le_one {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d))) (r₁ r₂ : ℝ)
    (z y : EuclideanSpace ℝ (Fin d)) : pouWeight Z r₁ r₂ z y ≤ 1 := by
  unfold pouWeight
  exact (div_le_one (pouDenom_pos Z r₁ r₂ y)).mpr
    ((radialBump_le_one z r₁ r₂ y).trans (one_le_pouDenom Z r₁ r₂ y))

theorem pouWeight_eq_zero_of_le_norm {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d)))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) {z y : EuclideanSpace ℝ (Fin d)}
    (hy : r₂ ≤ ‖y - z‖) :
    pouWeight Z r₁ r₂ z y = 0 := by
  unfold pouWeight
  rw [radialBump_eq_zero hr₁ hr₁₂ hy, zero_div]

theorem sum_pouWeight_le_one {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d))) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ∑ z ∈ Z, pouWeight Z r₁ r₂ z y ≤ 1 := by
  unfold pouWeight
  rw [← Finset.sum_div, div_le_one (pouDenom_pos Z r₁ r₂ y)]
  have hprod_nn : 0 ≤ ∏ w ∈ Z, (1 - radialBump w r₁ r₂ y) :=
    Finset.prod_nonneg fun w _ ↦ by linarith [radialBump_le_one w r₁ r₂ y]
  unfold pouDenom; linarith

/-- The partition-of-unity weights sum to `1` on the union of `closedBall z₀ r₁` over `z₀ ∈ Z`
whenever `0 ≤ r₁ < r₂`. -/
theorem sum_pouWeight_eq_one_of_mem {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) {z₀ y : EuclideanSpace ℝ (Fin d)}
    (hz₀ : z₀ ∈ Z) (hy : ‖y - z₀‖ ≤ r₁) :
    ∑ z ∈ Z, pouWeight Z r₁ r₂ z y = 1 := by
  unfold pouWeight
  rw [← Finset.sum_div]
  have hprod0 : ∏ w ∈ Z, (1 - radialBump w r₁ r₂ y) = 0 := by
    refine Finset.prod_eq_zero hz₀ ?_
    rw [radialBump_eq_one hr₁ hr₁₂ hy, sub_self]
  have hden : pouDenom Z r₁ r₂ y = ∑ w ∈ Z, radialBump w r₁ r₂ y := by
    unfold pouDenom; rw [hprod0, zero_add]
  have hpos : 0 < ∑ w ∈ Z, radialBump w r₁ r₂ y := hden ▸ pouDenom_pos Z r₁ r₂ y
  rw [hden, div_self hpos.ne']

private lemma hasFDerivAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → E → ℝ)
    (f' : ι → E →L[ℝ] ℝ)
    (y : E) (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) y) :
    HasFDerivAt (fun x ↦ ∏ i ∈ s, f i x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j y) • f' i) y := by
  induction s using Finset.induction_on with
  | empty => simp [hasFDerivAt_const]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_smul]

private noncomputable def pouDenomDeriv {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d)))
    (r₁ r₂ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (∑ w ∈ Z, (∏ u ∈ Z.erase w, (1 - radialBump u r₁ r₂ y)) • (-radialBumpDeriv w r₁ r₂ y)) +
    ∑ w ∈ Z, radialBumpDeriv w r₁ r₂ y

/-- Explicit Fréchet derivative of `pouWeight Z r₁ r₂ z` at `y`. -/
noncomputable def pouWeightDeriv {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d))) (r₁ r₂ : ℝ)
    (z y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (pouDenom Z r₁ r₂ y)⁻¹ • radialBumpDeriv z r₁ r₂ y -
    (radialBump z r₁ r₂ y / pouDenom Z r₁ r₂ y ^ 2) • pouDenomDeriv Z r₁ r₂ y

private lemma hasFDerivAt_pouDenom {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d)))
    (r₁ r₂ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (pouDenom Z r₁ r₂) (pouDenomDeriv Z r₁ r₂ y) y := by
  have hprod : HasFDerivAt (fun x ↦ ∏ w ∈ Z, (1 - radialBump w r₁ r₂ x))
      (∑ w ∈ Z,
        (∏ u ∈ Z.erase w, (1 - radialBump u r₁ r₂ y)) • (-radialBumpDeriv w r₁ r₂ y)) y :=
    hasFDerivAt_finset_prod Z (fun w x ↦ 1 - radialBump w r₁ r₂ x)
      (fun w ↦ -radialBumpDeriv w r₁ r₂ y) y fun w _ ↦ by
        have h := (hasFDerivAt_const (1 : ℝ) y).fun_sub (hasFDerivAt_radialBump w r₁ r₂ y)
        simpa using h
  have hsum : HasFDerivAt (fun x ↦ ∑ w ∈ Z, radialBump w r₁ r₂ x)
      (∑ w ∈ Z, radialBumpDeriv w r₁ r₂ y) y :=
    HasFDerivAt.fun_sum fun w _ ↦ hasFDerivAt_radialBump w r₁ r₂ y
  exact hprod.add hsum

theorem hasFDerivAt_pouWeight {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d))) (r₁ r₂ : ℝ)
    (z y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (pouWeight Z r₁ r₂ z) (pouWeightDeriv Z r₁ r₂ z y) y := by
  have hinv : HasFDerivAt (fun x ↦ (pouDenom Z r₁ r₂ x)⁻¹)
      ((-(pouDenom Z r₁ r₂ y ^ 2)⁻¹) • pouDenomDeriv Z r₁ r₂ y) y :=
    (hasDerivAt_inv (pouDenom_pos Z r₁ r₂ y).ne').comp_hasFDerivAt y
      (hasFDerivAt_pouDenom Z r₁ r₂ y)
  have hmul := (hasFDerivAt_radialBump z r₁ r₂ y).mul hinv
  have hfun : pouWeight Z r₁ r₂ z = fun x ↦ radialBump z r₁ r₂ x * (pouDenom Z r₁ r₂ x)⁻¹ := by
    ext x; unfold pouWeight; exact div_eq_mul_inv _ _
  rw [hfun]
  convert hmul using 1
  ext v
  simp only [pouWeightDeriv, sub_apply, add_apply, smul_apply, smul_eq_mul]
  field_simp [(pouDenom_pos Z r₁ r₂ y).ne']
  ring

theorem differentiableAt_pouWeight {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d))) (r₁ r₂ : ℝ)
    (z y : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (pouWeight Z r₁ r₂ z) y :=
  (hasFDerivAt_pouWeight Z r₁ r₂ z y).differentiableAt

theorem pouWeightDeriv_eq_zero_of_ge {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d)))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) {z y : EuclideanSpace ℝ (Fin d)}
    (hy : r₂ ≤ ‖y - z‖) :
    pouWeightDeriv Z r₁ r₂ z y = 0 := by
  unfold pouWeightDeriv
  rw [radialBump_eq_zero hr₁ hr₁₂ hy, radialBumpDeriv_eq_zero_of_ge hr₁ hr₁₂ hy, zero_div,
    smul_zero, zero_smul, sub_self]

private lemma pouDenomDeriv_eq_filter {d : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d)))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) {y : EuclideanSpace ℝ (Fin d)}
    (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hA_sub : A ⊆ Z) (hA_cov : ∀ w ∈ Z, ‖y - w‖ < r₂ → w ∈ A) :
    pouDenomDeriv Z r₁ r₂ y = pouDenomDeriv A r₁ r₂ y := by
  unfold pouDenomDeriv
  congr 1
  · have hsum_sub :
        ∑ w ∈ Z, (∏ u ∈ Z.erase w, (1 - radialBump u r₁ r₂ y)) • (-radialBumpDeriv w r₁ r₂ y) =
        ∑ w ∈ A, (∏ u ∈ Z.erase w, (1 - radialBump u r₁ r₂ y)) •
          (-radialBumpDeriv w r₁ r₂ y) := by
      symm
      refine Finset.sum_subset hA_sub fun w hwZ hwA ↦ ?_
      have hge : r₂ ≤ ‖y - w‖ := by
        by_contra hlt; push Not at hlt; exact hwA (hA_cov w hwZ hlt)
      rw [radialBumpDeriv_eq_zero_of_ge hr₁ hr₁₂ hge, neg_zero, smul_zero]
    rw [hsum_sub]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    symm
    refine Finset.prod_subset (Finset.erase_subset_erase w hA_sub) fun u huZ huA ↦ ?_
    have huZ' : u ∈ Z := Finset.mem_of_mem_erase huZ
    have hne : u ≠ w := Finset.ne_of_mem_erase huZ
    have huA' : u ∉ A := fun h ↦ huA (Finset.mem_erase.mpr ⟨hne, h⟩)
    have hge : r₂ ≤ ‖y - u‖ := by
      by_contra hlt; push Not at hlt; exact huA' (hA_cov u huZ' hlt)
    rw [radialBump_eq_zero hr₁ hr₁₂ hge, sub_zero]
  · symm
    refine Finset.sum_subset hA_sub fun w hwZ hwA ↦ ?_
    have hge : r₂ ≤ ‖y - w‖ := by
      by_contra hlt; push Not at hlt; exact hwA (hA_cov w hwZ hlt)
    exact radialBumpDeriv_eq_zero_of_ge hr₁ hr₁₂ hge

private lemma norm_pouDenomDeriv_le_of_card_le {d : ℕ}
    {Z : Finset (EuclideanSpace ℝ (Fin d))} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    {y : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hcard : ((Z.filter (fun u ↦ ‖y - u‖ < r₂)).card : ℝ) ≤ M) :
    ‖pouDenomDeriv Z r₁ r₂ y‖ ≤ 2 * M * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  let B : ℝ := 3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)
  have hB : 0 ≤ B := by positivity
  let A := Z.filter (fun u ↦ ‖y - u‖ < r₂)
  rw [pouDenomDeriv_eq_filter Z hr₁ hr₁₂ A (Finset.filter_subset _ Z)
    fun w hw hlt ↦ Finset.mem_filter.mpr ⟨hw, hlt⟩]
  unfold pouDenomDeriv
  have h1 :
      ‖∑ w ∈ A, (∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y)) •
          (-radialBumpDeriv w r₁ r₂ y)‖ ≤ (A.card : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ w ∈ A,
          ‖(∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y)) • (-radialBumpDeriv w r₁ r₂ y)‖
        ≤ ∑ _w ∈ A, B := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, norm_neg]
          have hP0 : 0 ≤ ∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y) :=
            Finset.prod_nonneg fun u _ ↦ by linarith [radialBump_le_one u r₁ r₂ y]
          have hP1 : ∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y) ≤ 1 :=
            Finset.prod_le_one₀ (fun u _ ↦ by linarith [radialBump_le_one u r₁ r₂ y])
              (fun u _ ↦ by linarith [radialBump_nonneg u r₁ r₂ y])
          rw [abs_of_nonneg hP0]
          calc (∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y)) * ‖radialBumpDeriv w r₁ r₂ y‖
              ≤ 1 * B :=
                mul_le_mul hP1 (norm_radialBumpDeriv_le w hr₁ hr₁₂ y) (norm_nonneg _) zero_le_one
            _ = B := one_mul _
      _ = (A.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ‖∑ w ∈ A, radialBumpDeriv w r₁ r₂ y‖ ≤ (A.card : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ w ∈ A, ‖radialBumpDeriv w r₁ r₂ y‖
        ≤ ∑ _w ∈ A, B := Finset.sum_le_sum fun w _ ↦ norm_radialBumpDeriv_le w hr₁ hr₁₂ y
      _ = (A.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ‖(∑ w ∈ A, (∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y)) •
            (-radialBumpDeriv w r₁ r₂ y)) +
          ∑ w ∈ A, radialBumpDeriv w r₁ r₂ y‖
      ≤ (A.card : ℝ) * B + (A.card : ℝ) * B := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 * (A.card : ℝ) * B := by ring
    _ ≤ 2 * M * B := by gcongr

/-- Pointwise derivative norm bound for `pouWeight` in terms of local overlap multiplicity `M`. -/
theorem norm_pouWeightDeriv_le_of_card_le {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    {y : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hcard : ((Z.filter (fun u ↦ ‖y - u‖ < r₂)).card : ℝ) ≤ M)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖pouWeightDeriv Z r₁ r₂ z y‖ ≤ (1 + 2 * M) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) := by
  unfold pouWeightDeriv
  have hden : 1 ≤ pouDenom Z r₁ r₂ y := one_le_pouDenom Z r₁ r₂ y
  have hinv : (pouDenom Z r₁ r₂ y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
  have hdiv : radialBump z r₁ r₂ y / pouDenom Z r₁ r₂ y ^ 2 ≤ 1 := by
    have hsq : 1 ≤ pouDenom Z r₁ r₂ y ^ 2 := by nlinarith
    exact (div_le_one (by linarith)).mpr ((radialBump_le_one z r₁ r₂ y).trans hsq)
  calc ‖(pouDenom Z r₁ r₂ y)⁻¹ • radialBumpDeriv z r₁ r₂ y -
          (radialBump z r₁ r₂ y / pouDenom Z r₁ r₂ y ^ 2) • pouDenomDeriv Z r₁ r₂ y‖
      ≤ ‖(pouDenom Z r₁ r₂ y)⁻¹ • radialBumpDeriv z r₁ r₂ y‖ +
          ‖(radialBump z r₁ r₂ y / pouDenom Z r₁ r₂ y ^ 2) • pouDenomDeriv Z r₁ r₂ y‖ :=
        norm_sub_le _ _
    _ = (pouDenom Z r₁ r₂ y)⁻¹ * ‖radialBumpDeriv z r₁ r₂ y‖ +
          (radialBump z r₁ r₂ y / pouDenom Z r₁ r₂ y ^ 2) * ‖pouDenomDeriv Z r₁ r₂ y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (pouDenom_pos Z r₁ r₂ y)),
          abs_of_nonneg (div_nonneg (radialBump_nonneg z r₁ r₂ y) (sq_nonneg _))]
    _ ≤ 1 * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) +
          1 * (2 * M * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2))) := by
        gcongr
        · exact norm_radialBumpDeriv_le z hr₁ hr₁₂ y
        · exact norm_pouDenomDeriv_le_of_card_le hr₁ hr₁₂ hcard
    _ = (1 + 2 * M) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) := by ring

/-- Global Lipschitz bound for `pouWeight` in terms of uniform overlap multiplicity `M`. -/
theorem pouWeight_lip_of_card_le {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    {M : ℝ} (hcard : ∀ w : EuclideanSpace ℝ (Fin d),
      ((Z.filter (fun u ↦ ‖w - u‖ < r₂)).card : ℝ) ≤ M)
    (z y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    |pouWeight Z r₁ r₂ z y₁ - pouWeight Z r₁ r₂ z y₂| ≤
      (1 + 2 * M) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) * ‖y₁ - y₂‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := pouWeight Z r₁ r₂ z) (s := Set.univ)
    (C := (1 + 2 * M) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)))
    (fun y _ ↦ differentiableAt_pouWeight Z r₁ r₂ z y)
    (fun y _ ↦ by
      rw [(hasFDerivAt_pouWeight Z r₁ r₂ z y).fderiv]
      exact norm_pouWeightDeriv_le_of_card_le hr₁ hr₁₂ (hcard y) z)
    convex_univ (Set.mem_univ y₂) (Set.mem_univ y₁)
  simpa only [Real.norm_eq_abs] using h

private lemma abs_finset_prod_sub_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have has := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hbs := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hbx := hb x (Finset.mem_insert_self x s)
    have hPa : |∏ i ∈ s, a i| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i hi ↦ (has i hi).1)]
      exact Finset.prod_le_one₀ (fun i hi ↦ (has i hi).1) (fun i hi ↦ (has i hi).2)
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hrew : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hrew]
    calc |(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a x - b x) * ∏ i ∈ s, a i| +
            |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s, a i| + |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * 1 + 1 * ∑ i ∈ s, |a i - b i| := by
          gcongr
          · rw [abs_of_nonneg hbx.1]; exact hbx.2
          · exact ih has hbs
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := by ring

private lemma pouDenom_lip_of_card_le {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    {M : ℝ} (hcard : ∀ w : EuclideanSpace ℝ (Fin d),
      ((Z.filter (fun u ↦ ‖w - u‖ < r₂)).card : ℝ) ≤ M)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    |pouDenom Z r₁ r₂ y₁ - pouDenom Z r₁ r₂ y₂| ≤
      2 * M * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) * ‖y₁ - y₂‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := pouDenom Z r₁ r₂) (s := Set.univ)
    (C := 2 * M * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)))
    (fun y _ ↦ (hasFDerivAt_pouDenom Z r₁ r₂ y).differentiableAt)
    (fun y _ ↦ by
      rw [(hasFDerivAt_pouDenom Z r₁ r₂ y).fderiv]
      exact norm_pouDenomDeriv_le_of_card_le hr₁ hr₁₂ (hcard y))
    convex_univ (Set.mem_univ y₂) (Set.mem_univ y₁)
  simpa only [Real.norm_eq_abs] using h

private lemma pouDenomDeriv_lip_of_card_le {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    {M : ℝ} (hcard : ∀ w : EuclideanSpace ℝ (Fin d),
      ((Z.filter (fun u ↦ ‖w - u‖ < r₂)).card : ℝ) ≤ M)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖pouDenomDeriv Z r₁ r₂ y₁ - pouDenomDeriv Z r₁ r₂ y₂‖ ≤
      (4 * M ^ 2 + 12 * M) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) ^ 2 * ‖y₁ - y₂‖ := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  let B : ℝ := 3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)
  have hB : 0 ≤ B := by positivity
  have hB3 : 27 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2 = 3 * B ^ 2 := by
    dsimp only [B]; field_simp [hΔ.ne']; ring
  let A := Z.filter (fun u ↦ ‖y₁ - u‖ < r₂) ∪ Z.filter (fun u ↦ ‖y₂ - u‖ < r₂)
  have hA_sub : A ⊆ Z :=
    Finset.union_subset (Finset.filter_subset _ Z) (Finset.filter_subset _ Z)
  have hA_cov1 : ∀ w ∈ Z, ‖y₁ - w‖ < r₂ → w ∈ A := fun w hw hlt ↦
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hlt⟩)
  have hA_cov2 : ∀ w ∈ Z, ‖y₂ - w‖ < r₂ → w ∈ A := fun w hw hlt ↦
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hlt⟩)
  have hA_card : (A.card : ℝ) ≤ 2 * M := by
    have hle : A.card ≤ (Z.filter (fun u ↦ ‖y₁ - u‖ < r₂)).card +
        (Z.filter (fun u ↦ ‖y₂ - u‖ < r₂)).card := Finset.card_union_le _ _
    have hcast : (A.card : ℝ) ≤ ((Z.filter (fun u ↦ ‖y₁ - u‖ < r₂)).card : ℝ) +
        ((Z.filter (fun u ↦ ‖y₂ - u‖ < r₂)).card : ℝ) := by exact_mod_cast hle
    linarith [hcard y₁, hcard y₂]
  rw [pouDenomDeriv_eq_filter Z hr₁ hr₁₂ A hA_sub hA_cov1,
    pouDenomDeriv_eq_filter Z hr₁ hr₁₂ A hA_sub hA_cov2]
  unfold pouDenomDeriv
  have hrew :
      ((∑ w ∈ A, (∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₁)) •
          (-radialBumpDeriv w r₁ r₂ y₁)) +
        ∑ w ∈ A, radialBumpDeriv w r₁ r₂ y₁) -
      ((∑ w ∈ A, (∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₂)) •
          (-radialBumpDeriv w r₁ r₂ y₂)) +
        ∑ w ∈ A, radialBumpDeriv w r₁ r₂ y₂) =
      (∑ w ∈ A, ((∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₁)) •
          (-radialBumpDeriv w r₁ r₂ y₁) -
        (∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₂)) •
          (-radialBumpDeriv w r₁ r₂ y₂))) +
      ∑ w ∈ A, (radialBumpDeriv w r₁ r₂ y₁ - radialBumpDeriv w r₁ r₂ y₂) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; abel
  rw [hrew]
  have hpart2 : ‖∑ w ∈ A, (radialBumpDeriv w r₁ r₂ y₁ - radialBumpDeriv w r₁ r₂ y₂)‖ ≤
      3 * (A.card : ℝ) * B ^ 2 * ‖y₁ - y₂‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ w ∈ A, ‖radialBumpDeriv w r₁ r₂ y₁ - radialBumpDeriv w r₁ r₂ y₂‖
        ≤ ∑ _w ∈ A, (3 * B ^ 2 * ‖y₁ - y₂‖) :=
          Finset.sum_le_sum fun w _ ↦ by
            simpa only [hB3] using radialBumpDeriv_lip w hr₁ hr₁₂ y₁ y₂
      _ = (A.card : ℝ) * (3 * B ^ 2 * ‖y₁ - y₂‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 3 * (A.card : ℝ) * B ^ 2 * ‖y₁ - y₂‖ := by ring
  have hpart1 : ‖∑ w ∈ A, ((∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₁)) •
        (-radialBumpDeriv w r₁ r₂ y₁) -
        (∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₂)) • (-radialBumpDeriv w r₁ r₂ y₂))‖ ≤
      ((A.card : ℝ) ^ 2 + 3 * (A.card : ℝ)) * B ^ 2 * ‖y₁ - y₂‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ w ∈ A,
          ‖(∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₁)) • (-radialBumpDeriv w r₁ r₂ y₁) -
            (∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₂)) • (-radialBumpDeriv w r₁ r₂ y₂)‖
        ≤ ∑ _w ∈ A, (((A.card : ℝ) + 3) * B ^ 2 * ‖y₁ - y₂‖) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          let P₁ := ∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₁)
          let P₂ := ∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₂)
          have hP₂_nn : 0 ≤ P₂ :=
            Finset.prod_nonneg fun u _ ↦ by linarith [radialBump_le_one u r₁ r₂ y₂]
          have hP₂_le : P₂ ≤ 1 :=
            Finset.prod_le_one₀ (fun u _ ↦ by linarith [radialBump_le_one u r₁ r₂ y₂])
              (fun u _ ↦ by linarith [radialBump_nonneg u r₁ r₂ y₂])
          have hP_diff : |P₁ - P₂| ≤ (A.card : ℝ) * B * ‖y₁ - y₂‖ := by
            have h := abs_finset_prod_sub_le (A.erase w)
              (fun u ↦ 1 - radialBump u r₁ r₂ y₁) (fun u ↦ 1 - radialBump u r₁ r₂ y₂)
              (fun u _ ↦ ⟨by linarith [radialBump_le_one u r₁ r₂ y₁],
                by linarith [radialBump_nonneg u r₁ r₂ y₁]⟩)
              (fun u _ ↦ ⟨by linarith [radialBump_le_one u r₁ r₂ y₂],
                by linarith [radialBump_nonneg u r₁ r₂ y₂]⟩)
            calc |P₁ - P₂|
                ≤ ∑ u ∈ A.erase w,
                    |(1 - radialBump u r₁ r₂ y₁) - (1 - radialBump u r₁ r₂ y₂)| := h
              _ ≤ ∑ _u ∈ A.erase w, (B * ‖y₁ - y₂‖) := by
                  refine Finset.sum_le_sum fun u _ ↦ ?_
                  have hsub : (1 - radialBump u r₁ r₂ y₁) - (1 - radialBump u r₁ r₂ y₂) =
                      -(radialBump u r₁ r₂ y₁ - radialBump u r₁ r₂ y₂) := by ring
                  rw [hsub, abs_neg]
                  exact radialBump_lip u hr₁ hr₁₂ y₁ y₂
              _ = ((A.erase w).card : ℝ) * (B * ‖y₁ - y₂‖) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (A.card : ℝ) * (B * ‖y₁ - y₂‖) := by
                  gcongr; exact Finset.erase_subset _ _
              _ = (A.card : ℝ) * B * ‖y₁ - y₂‖ := by ring
          have hsplit :
              P₁ • (-radialBumpDeriv w r₁ r₂ y₁) - P₂ • (-radialBumpDeriv w r₁ r₂ y₂) =
              (P₁ - P₂) • (-radialBumpDeriv w r₁ r₂ y₁) +
                P₂ • (radialBumpDeriv w r₁ r₂ y₂ - radialBumpDeriv w r₁ r₂ y₁) := by
            ext v; simp; ring
          rw [hsplit]
          calc ‖(P₁ - P₂) • (-radialBumpDeriv w r₁ r₂ y₁) +
                  P₂ • (radialBumpDeriv w r₁ r₂ y₂ - radialBumpDeriv w r₁ r₂ y₁)‖
              ≤ ‖(P₁ - P₂) • (-radialBumpDeriv w r₁ r₂ y₁)‖ +
                  ‖P₂ • (radialBumpDeriv w r₁ r₂ y₂ - radialBumpDeriv w r₁ r₂ y₁)‖ :=
                norm_add_le _ _
            _ = |P₁ - P₂| * ‖radialBumpDeriv w r₁ r₂ y₁‖ +
                  P₂ * ‖radialBumpDeriv w r₁ r₂ y₁ - radialBumpDeriv w r₁ r₂ y₂‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  norm_neg, abs_of_nonneg hP₂_nn, norm_sub_rev]
            _ ≤ ((A.card : ℝ) * B * ‖y₁ - y₂‖) * B +
                  1 * (3 * B ^ 2 * ‖y₁ - y₂‖) := by
                gcongr
                · exact norm_radialBumpDeriv_le w hr₁ hr₁₂ y₁
                · simpa only [hB3] using radialBumpDeriv_lip w hr₁ hr₁₂ y₁ y₂
            _ = ((A.card : ℝ) + 3) * B ^ 2 * ‖y₁ - y₂‖ := by ring
      _ = (A.card : ℝ) * (((A.card : ℝ) + 3) * B ^ 2 * ‖y₁ - y₂‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((A.card : ℝ) ^ 2 + 3 * (A.card : ℝ)) * B ^ 2 * ‖y₁ - y₂‖ := by ring
  have hA_nn : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  calc ‖(∑ w ∈ A, ((∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₁)) •
            (-radialBumpDeriv w r₁ r₂ y₁) -
          (∏ u ∈ A.erase w, (1 - radialBump u r₁ r₂ y₂)) • (-radialBumpDeriv w r₁ r₂ y₂))) +
        ∑ w ∈ A, (radialBumpDeriv w r₁ r₂ y₁ - radialBumpDeriv w r₁ r₂ y₂)‖
      ≤ ((A.card : ℝ) ^ 2 + 3 * (A.card : ℝ)) * B ^ 2 * ‖y₁ - y₂‖ +
          3 * (A.card : ℝ) * B ^ 2 * ‖y₁ - y₂‖ :=
        (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
    _ = ((A.card : ℝ) ^ 2 + 6 * (A.card : ℝ)) * B ^ 2 * ‖y₁ - y₂‖ := by ring
    _ ≤ ((2 * M) ^ 2 + 6 * (2 * M)) * B ^ 2 * ‖y₁ - y₂‖ := by
        gcongr
    _ = (4 * M ^ 2 + 12 * M) * B ^ 2 * ‖y₁ - y₂‖ := by ring

/-- Global derivative-Lipschitz bound for `pouWeight` in terms of uniform overlap multiplicity
`M`. -/
theorem pouWeightDeriv_lip_of_card_le {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    {M : ℝ} (hcard : ∀ w : EuclideanSpace ℝ (Fin d),
      ((Z.filter (fun u ↦ ‖w - u‖ < r₂)).card : ℝ) ≤ M)
    (z y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖pouWeightDeriv Z r₁ r₂ z y₁ - pouWeightDeriv Z r₁ r₂ z y₂‖ ≤
      (12 * M ^ 2 + 16 * M + 3) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) ^ 2 * ‖y₁ - y₂‖ := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  let B : ℝ := 3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)
  have hB : 0 ≤ B := by positivity
  have hB3 : 27 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2 = 3 * B ^ 2 := by
    dsimp only [B]; field_simp [hΔ.ne']; ring
  have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hcard y₁)
  let D₁ := pouDenom Z r₁ r₂ y₁
  let D₂ := pouDenom Z r₁ r₂ y₂
  have hD₁ : 1 ≤ D₁ := one_le_pouDenom Z r₁ r₂ y₁
  have hD₂ : 1 ≤ D₂ := one_le_pouDenom Z r₁ r₂ y₂
  have hD₁p : 0 < D₁ := lt_of_lt_of_le zero_lt_one hD₁
  have hD₂p : 0 < D₂ := lt_of_lt_of_le zero_lt_one hD₂
  have hD_lip : |D₁ - D₂| ≤ 2 * M * B * ‖y₁ - y₂‖ :=
    pouDenom_lip_of_card_le hr₁ hr₁₂ hcard y₁ y₂
  have hinv_diff : |D₁⁻¹ - D₂⁻¹| ≤ 2 * M * B * ‖y₁ - y₂‖ := by
    have hrew : D₁⁻¹ - D₂⁻¹ = (D₂ - D₁) / (D₁ * D₂) := by
      field_simp [hD₁p.ne', hD₂p.ne']
    rw [hrew, abs_div, abs_sub_comm, abs_of_pos (mul_pos hD₁p hD₂p)]
    exact (div_le_self (abs_nonneg _) (by nlinarith)).trans hD_lip
  have hcoef_diff :
      |radialBump z r₁ r₂ y₁ / D₁ ^ 2 - radialBump z r₁ r₂ y₂ / D₂ ^ 2| ≤
        (1 + 4 * M) * B * ‖y₁ - y₂‖ := by
    have hrew : radialBump z r₁ r₂ y₁ / D₁ ^ 2 - radialBump z r₁ r₂ y₂ / D₂ ^ 2 =
        (radialBump z r₁ r₂ y₁ - radialBump z r₁ r₂ y₂) / D₁ ^ 2 +
          radialBump z r₁ r₂ y₂ * (D₂ - D₁) * (D₁ + D₂) / (D₁ ^ 2 * D₂ ^ 2) := by
      field_simp [hD₁p.ne', hD₂p.ne']; ring
    rw [hrew]
    have h1 :
        |(radialBump z r₁ r₂ y₁ - radialBump z r₁ r₂ y₂) / D₁ ^ 2| ≤ B * ‖y₁ - y₂‖ := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hD₁p)]
      exact (div_le_self (abs_nonneg _) (by nlinarith)).trans (radialBump_lip z hr₁ hr₁₂ y₁ y₂)
    have h2 : |radialBump z r₁ r₂ y₂ * (D₂ - D₁) * (D₁ + D₂) / (D₁ ^ 2 * D₂ ^ 2)| ≤
        4 * M * B * ‖y₁ - y₂‖ := by
      have hfrac : (D₁ + D₂) / (D₁ ^ 2 * D₂ ^ 2) ≤ 2 := by
        rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hD₁p) (sq_pos_of_pos hD₂p))]
        have hD1sq : D₁ ≤ D₁ ^ 2 := by nlinarith
        have hD2sq : D₂ ≤ D₂ ^ 2 := by nlinarith
        have h1sq : 1 ≤ D₁ ^ 2 := by nlinarith
        have h2sq : 1 ≤ D₂ ^ 2 := by nlinarith
        nlinarith
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (radialBump_nonneg z r₁ r₂ y₂),
        abs_sub_comm, abs_of_pos (add_pos hD₁p hD₂p),
        abs_of_pos (mul_pos (sq_pos_of_pos hD₁p) (sq_pos_of_pos hD₂p))]
      calc radialBump z r₁ r₂ y₂ * |D₁ - D₂| * (D₁ + D₂) / (D₁ ^ 2 * D₂ ^ 2)
          = radialBump z r₁ r₂ y₂ * |D₁ - D₂| * ((D₁ + D₂) / (D₁ ^ 2 * D₂ ^ 2)) := by ring
        _ ≤ 1 * (2 * M * B * ‖y₁ - y₂‖) * 2 := by
            gcongr
            exact radialBump_le_one z r₁ r₂ y₂
        _ = 4 * M * B * ‖y₁ - y₂‖ := by ring
    calc |(radialBump z r₁ r₂ y₁ - radialBump z r₁ r₂ y₂) / D₁ ^ 2 +
            radialBump z r₁ r₂ y₂ * (D₂ - D₁) * (D₁ + D₂) / (D₁ ^ 2 * D₂ ^ 2)|
        ≤ |(radialBump z r₁ r₂ y₁ - radialBump z r₁ r₂ y₂) / D₁ ^ 2| +
            |radialBump z r₁ r₂ y₂ * (D₂ - D₁) * (D₁ + D₂) / (D₁ ^ 2 * D₂ ^ 2)| :=
          abs_add_le _ _
      _ ≤ B * ‖y₁ - y₂‖ + 4 * M * B * ‖y₁ - y₂‖ := add_le_add h1 h2
      _ = (1 + 4 * M) * B * ‖y₁ - y₂‖ := by ring
  unfold pouWeightDeriv
  have hsplit : (D₁⁻¹ • radialBumpDeriv z r₁ r₂ y₁ -
        (radialBump z r₁ r₂ y₁ / D₁ ^ 2) • pouDenomDeriv Z r₁ r₂ y₁) -
      (D₂⁻¹ • radialBumpDeriv z r₁ r₂ y₂ -
        (radialBump z r₁ r₂ y₂ / D₂ ^ 2) • pouDenomDeriv Z r₁ r₂ y₂) =
      ((D₁⁻¹ - D₂⁻¹) • radialBumpDeriv z r₁ r₂ y₁ +
        D₂⁻¹ • (radialBumpDeriv z r₁ r₂ y₁ - radialBumpDeriv z r₁ r₂ y₂)) -
      ((radialBump z r₁ r₂ y₁ / D₁ ^ 2 - radialBump z r₁ r₂ y₂ / D₂ ^ 2) •
          pouDenomDeriv Z r₁ r₂ y₁ +
        (radialBump z r₁ r₂ y₂ / D₂ ^ 2) •
          (pouDenomDeriv Z r₁ r₂ y₁ - pouDenomDeriv Z r₁ r₂ y₂)) := by
    ext v; simp; ring
  change ‖(D₁⁻¹ • radialBumpDeriv z r₁ r₂ y₁ -
        (radialBump z r₁ r₂ y₁ / D₁ ^ 2) • pouDenomDeriv Z r₁ r₂ y₁) -
      (D₂⁻¹ • radialBumpDeriv z r₁ r₂ y₂ -
        (radialBump z r₁ r₂ y₂ / D₂ ^ 2) • pouDenomDeriv Z r₁ r₂ y₂)‖ ≤ _
  rw [hsplit]
  have hA : ‖(D₁⁻¹ - D₂⁻¹) • radialBumpDeriv z r₁ r₂ y₁ +
      D₂⁻¹ • (radialBumpDeriv z r₁ r₂ y₁ - radialBumpDeriv z r₁ r₂ y₂)‖ ≤
      (2 * M + 3) * B ^ 2 * ‖y₁ - y₂‖ := by
    calc ‖(D₁⁻¹ - D₂⁻¹) • radialBumpDeriv z r₁ r₂ y₁ +
            D₂⁻¹ • (radialBumpDeriv z r₁ r₂ y₁ - radialBumpDeriv z r₁ r₂ y₂)‖
        ≤ ‖(D₁⁻¹ - D₂⁻¹) • radialBumpDeriv z r₁ r₂ y₁‖ +
            ‖D₂⁻¹ • (radialBumpDeriv z r₁ r₂ y₁ - radialBumpDeriv z r₁ r₂ y₂)‖ :=
          norm_add_le _ _
      _ = |D₁⁻¹ - D₂⁻¹| * ‖radialBumpDeriv z r₁ r₂ y₁‖ +
            D₂⁻¹ * ‖radialBumpDeriv z r₁ r₂ y₁ - radialBumpDeriv z r₁ r₂ y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hD₂p)]
      _ ≤ (2 * M * B * ‖y₁ - y₂‖) * B + 1 * (3 * B ^ 2 * ‖y₁ - y₂‖) := by
          gcongr
          · exact norm_radialBumpDeriv_le z hr₁ hr₁₂ y₁
          · exact inv_le_one_of_one_le₀ hD₂
          · simpa only [hB3] using radialBumpDeriv_lip z hr₁ hr₁₂ y₁ y₂
      _ = (2 * M + 3) * B ^ 2 * ‖y₁ - y₂‖ := by ring
  have hBnd :
      ‖(radialBump z r₁ r₂ y₁ / D₁ ^ 2 - radialBump z r₁ r₂ y₂ / D₂ ^ 2) •
          pouDenomDeriv Z r₁ r₂ y₁ +
        (radialBump z r₁ r₂ y₂ / D₂ ^ 2) •
          (pouDenomDeriv Z r₁ r₂ y₁ - pouDenomDeriv Z r₁ r₂ y₂)‖ ≤
      (12 * M ^ 2 + 14 * M) * B ^ 2 * ‖y₁ - y₂‖ := by
    have hrb_div : radialBump z r₁ r₂ y₂ / D₂ ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hD₂p)).mpr ((radialBump_le_one z r₁ r₂ y₂).trans (by nlinarith))
    calc ‖(radialBump z r₁ r₂ y₁ / D₁ ^ 2 - radialBump z r₁ r₂ y₂ / D₂ ^ 2) •
              pouDenomDeriv Z r₁ r₂ y₁ +
            (radialBump z r₁ r₂ y₂ / D₂ ^ 2) •
              (pouDenomDeriv Z r₁ r₂ y₁ - pouDenomDeriv Z r₁ r₂ y₂)‖
        ≤ ‖(radialBump z r₁ r₂ y₁ / D₁ ^ 2 - radialBump z r₁ r₂ y₂ / D₂ ^ 2) •
              pouDenomDeriv Z r₁ r₂ y₁‖ +
            ‖(radialBump z r₁ r₂ y₂ / D₂ ^ 2) •
              (pouDenomDeriv Z r₁ r₂ y₁ - pouDenomDeriv Z r₁ r₂ y₂)‖ :=
          norm_add_le _ _
      _ = |radialBump z r₁ r₂ y₁ / D₁ ^ 2 - radialBump z r₁ r₂ y₂ / D₂ ^ 2| *
              ‖pouDenomDeriv Z r₁ r₂ y₁‖ +
            (radialBump z r₁ r₂ y₂ / D₂ ^ 2) *
              ‖pouDenomDeriv Z r₁ r₂ y₁ - pouDenomDeriv Z r₁ r₂ y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (radialBump_nonneg z r₁ r₂ y₂) (sq_nonneg _))]
      _ ≤ ((1 + 4 * M) * B * ‖y₁ - y₂‖) * (2 * M * B) +
            1 * ((4 * M ^ 2 + 12 * M) * B ^ 2 * ‖y₁ - y₂‖) := by
          gcongr
          · exact norm_pouDenomDeriv_le_of_card_le hr₁ hr₁₂ (hcard y₁)
          · exact pouDenomDeriv_lip_of_card_le hr₁ hr₁₂ hcard y₁ y₂
      _ = (12 * M ^ 2 + 14 * M) * B ^ 2 * ‖y₁ - y₂‖ := by ring
  calc ‖((D₁⁻¹ - D₂⁻¹) • radialBumpDeriv z r₁ r₂ y₁ +
          D₂⁻¹ • (radialBumpDeriv z r₁ r₂ y₁ - radialBumpDeriv z r₁ r₂ y₂)) -
        ((radialBump z r₁ r₂ y₁ / D₁ ^ 2 - radialBump z r₁ r₂ y₂ / D₂ ^ 2) •
            pouDenomDeriv Z r₁ r₂ y₁ +
          (radialBump z r₁ r₂ y₂ / D₂ ^ 2) •
            (pouDenomDeriv Z r₁ r₂ y₁ - pouDenomDeriv Z r₁ r₂ y₂))‖
      ≤ (2 * M + 3) * B ^ 2 * ‖y₁ - y₂‖ + (12 * M ^ 2 + 14 * M) * B ^ 2 * ‖y₁ - y₂‖ :=
        (norm_sub_le _ _).trans (add_le_add hA hBnd)
    _ = (12 * M ^ 2 + 16 * M + 3) * B ^ 2 * ‖y₁ - y₂‖ := by ring

private lemma card_filter_lt_le_of_separated {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r r₁ r₂ : ℝ} (hr : 0 < r) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    (w : EuclideanSpace ℝ (Fin d)) :
    ((Z.filter (fun u ↦ ‖w - u‖ < r₂)).card : ℝ) ≤ (2 * r₂ / r + 1) ^ d := by
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  exact card_separated_in_ball_le (y := w) hr hr₂.le
    (fun z₁ hz₁ z₂ hz₂ hne ↦ hsep z₁ (Finset.mem_of_mem_filter _ hz₁)
      z₂ (Finset.mem_of_mem_filter _ hz₂) hne)
    (fun z hz ↦ (Finset.mem_filter.mp hz).2)

private lemma one_le_packing_pow {d : ℕ} {r r₁ r₂ : ℝ}
    (hr : 0 < r) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) :
    (1 : ℝ) ≤ (2 * r₂ / r + 1) ^ d := by
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  refine one_le_pow₀ ?_
  have : 0 < 2 * r₂ / r := by positivity
  linarith

/-- Derivative norm bound for `pouWeight` on an `r`-separated finite net `Z`. -/
theorem norm_pouWeightDeriv_le {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r r₁ r₂ : ℝ} (hr : 0 < r) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    (z y : EuclideanSpace ℝ (Fin d)) :
    ‖pouWeightDeriv Z r₁ r₂ z y‖ ≤ 9 * (2 * r₂ / r + 1) ^ d * r₂ / (r₂ ^ 2 - r₁ ^ 2) := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  have hM1 : (1 : ℝ) ≤ (2 * r₂ / r + 1) ^ d := one_le_packing_pow hr hr₁ hr₁₂
  calc ‖pouWeightDeriv Z r₁ r₂ z y‖
      ≤ (1 + 2 * (2 * r₂ / r + 1) ^ d) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) :=
        norm_pouWeightDeriv_le_of_card_le hr₁ hr₁₂
          (card_filter_lt_le_of_separated hr hr₁ hr₁₂ hsep y) z
    _ ≤ (3 * (2 * r₂ / r + 1) ^ d) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) := by
        gcongr; linarith
    _ = 9 * (2 * r₂ / r + 1) ^ d * r₂ / (r₂ ^ 2 - r₁ ^ 2) := by ring

/-- Global Lipschitz bound for `pouWeight` on an `r`-separated finite net `Z`. -/
theorem pouWeight_lip {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r r₁ r₂ : ℝ} (hr : 0 < r) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    (z y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    |pouWeight Z r₁ r₂ z y₁ - pouWeight Z r₁ r₂ z y₂| ≤
      9 * (2 * r₂ / r + 1) ^ d * r₂ / (r₂ ^ 2 - r₁ ^ 2) * ‖y₁ - y₂‖ := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  have hM1 : (1 : ℝ) ≤ (2 * r₂ / r + 1) ^ d := one_le_packing_pow hr hr₁ hr₁₂
  calc |pouWeight Z r₁ r₂ z y₁ - pouWeight Z r₁ r₂ z y₂|
      ≤ (1 + 2 * (2 * r₂ / r + 1) ^ d) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) * ‖y₁ - y₂‖ :=
        pouWeight_lip_of_card_le hr₁ hr₁₂
          (card_filter_lt_le_of_separated hr hr₁ hr₁₂ hsep) z y₁ y₂
    _ ≤ (3 * (2 * r₂ / r + 1) ^ d) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) * ‖y₁ - y₂‖ := by
        gcongr; linarith
    _ = 9 * (2 * r₂ / r + 1) ^ d * r₂ / (r₂ ^ 2 - r₁ ^ 2) * ‖y₁ - y₂‖ := by ring

/-- Global derivative-Lipschitz bound for `pouWeight` on an `r`-separated finite net `Z`. -/
theorem pouWeightDeriv_lip {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r r₁ r₂ : ℝ} (hr : 0 < r) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    (z y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖pouWeightDeriv Z r₁ r₂ z y₁ - pouWeightDeriv Z r₁ r₂ z y₂‖ ≤
      279 * (2 * r₂ / r + 1) ^ (2 * d) * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by
  have hΔ : 0 < r₂ ^ 2 - r₁ ^ 2 := sq_sub_sq_pos hr₁ hr₁₂
  let M : ℝ := (2 * r₂ / r + 1) ^ d
  have hM1 : 1 ≤ M := one_le_packing_pow hr hr₁ hr₁₂
  have hMsq : M ^ 2 = (2 * r₂ / r + 1) ^ (2 * d) := by
    dsimp only [M]; rw [← pow_mul, mul_comm d 2]
  have hpoly : 12 * M ^ 2 + 16 * M + 3 ≤ 31 * M ^ 2 := by nlinarith
  calc ‖pouWeightDeriv Z r₁ r₂ z y₁ - pouWeightDeriv Z r₁ r₂ z y₂‖
      ≤ (12 * M ^ 2 + 16 * M + 3) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) ^ 2 * ‖y₁ - y₂‖ :=
        pouWeightDeriv_lip_of_card_le hr₁ hr₁₂
          (card_filter_lt_le_of_separated hr hr₁ hr₁₂ hsep) z y₁ y₂
    _ ≤ (31 * M ^ 2) * (3 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) ^ 2 * ‖y₁ - y₂‖ := by
        gcongr
    _ = 279 * (2 * r₂ / r + 1) ^ (2 * d) * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2 * ‖y₁ - y₂‖ := by
        rw [← hMsq]; field_simp [hΔ.ne']; ring

example :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.equiv (Fin 1) ℝ |>.symm (fun _ ↦ 1)
    let Z : Finset (EuclideanSpace ℝ (Fin 1)) := {0, e}
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → (1 : ℝ) ≤ ‖z₁ - z₂‖) ∧
    (∑ z ∈ Z, pouWeight Z 1 2 z 0 = 1) ∧
    ‖pouWeightDeriv Z 1 2 0 0‖ ≤ 9 * (2 * (2 : ℝ) / 1 + 1) ^ 1 * 2 / ((2 : ℝ) ^ 2 - 1 ^ 2) := by
  intro e Z
  have he_norm : ‖e‖ = 1 := by
    simp [e, EuclideanSpace.norm_eq]
  have hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → (1 : ℝ) ≤ ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂ hne
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
    · exact absurd rfl hne
    · simpa [norm_neg] using he_norm.ge
    · simpa using he_norm.ge
    · exact absurd rfl hne
  refine ⟨hsep, ?_, ?_⟩
  · exact sum_pouWeight_eq_one_of_mem zero_le_one one_lt_two
      (Finset.mem_insert_self 0 {e}) (by simp)
  · exact norm_pouWeightDeriv_le zero_lt_one zero_le_one one_lt_two hsep 0 0

end

end PaperLib.Analysis.EllipticCriticalSet
