/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.FractionalInterval.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Real-Interpolation $K$-Functional Equivalence and Localization on Bounded Intervals

Bochner first-order boundary spaces $H^1_{0,}(a, b; H)$ and $H^1_{,0}(a, b; H)$, Peetre
$K$-functional real-interpolation equivalence with $H^{1/2}_{0,}$ / $H^{1/2}_{,0}$ (universal
constants `2` and `18` independent of $b - a$ and $H$), 1D Carstensen–Faermann localization on
general and contiguous graded partitions, Hardy tail localization, and nontrivial witnesses on
$(0, 1)$ separating $H^{1/2}$ from $H^{1/2}_{0,}$.

## Main declarations

- `MeasureTheory.HasBochnerH1LeftZero`, `MeasureTheory.HasBochnerH1RightZero`,
  `MeasureTheory.kFuncSqLeftZero`, `MeasureTheory.kFuncSqRightZero`,
  `MeasureTheory.kInterpHalfLeftZeroEnergy`, `MeasureTheory.kInterpHalfRightZeroEnergy`.
- `MeasureTheory.kInterpHalfLeftZeroEnergy_le`, `MeasureTheory.leftHardyEnergy_le_kInterp`,
  `MeasureTheory.slobodeckijHalfEnergy_le_kInterp`, `MeasureTheory.h12LeftZeroEnergy_le`,
  `MeasureTheory.kInterpHalfRightZeroEnergy_le`, `MeasureTheory.h12RightZeroEnergy_le`.
- `MeasureTheory.slobodeckijHalfEnergy_le_localized`,
  `MeasureTheory.slobodeckijHalfEnergy_le_localized_graded`,
  `MeasureTheory.leftHardyEnergy_interval_le`, `MeasureTheory.rightHardyEnergy_interval_le`.
- `MeasureTheory.hasBochnerH1LeftZero_id_Ioo_zero_one`,
  `MeasureTheory.h12LeftZeroEnergy_id_Ioo_zero_one`,
  `MeasureTheory.kInterpHalfLeftZeroEnergy_id_ne_top`,
  `MeasureTheory.leftHardyEnergy_const_one_Ioo_zero_one`,
  `MeasureTheory.kInterpHalfLeftZeroEnergy_const_one_Ioo_zero_one`,
  `MeasureTheory.not_hasBochnerH1LeftZero_const_one`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology
open scoped ENNReal NNReal Interval

/-! ### Private elementary helpers -/

section Helpers

private lemma enorm_add_sq_le {H : Type*} [SeminormedAddCommGroup H] (x y : H) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  refine (pow_le_pow_left' (eNorm_add_le x y) 2).trans ?_
  lift ‖x‖ₑ to ℝ≥0 using eNorm_ne_top with p hp; lift ‖y‖ₑ to ℝ≥0 using eNorm_ne_top with q hq
  have h : (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
    exact_mod_cast (by push_cast; nlinarith [sq_nonneg ((p : ℝ) - q)] :
      ((p + q : ℝ≥0) : ℝ) ^ 2 ≤ 2 * (p : ℝ) ^ 2 + 2 * (q : ℝ) ^ 2)
  exact_mod_cast h

private lemma enorm_sub_sq_le {H : Type*} [SeminormedAddCommGroup H] (x y : H) :
    ‖x - y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  simpa [sub_eq_add_neg] using enorm_add_sq_le x (-y)

private lemma measurable_slobodeckijKernel {H : Type*} [SeminormedAddCommGroup H] {v : ℝ → H}
    (hv : StronglyMeasurable v) :
    Measurable fun p : ℝ × ℝ ↦ ‖v p.1 - v p.2‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2) :=
  (((hv.comp_measurable measurable_fst).sub (hv.comp_measurable measurable_snd)).eNorm.pow_const
    2).div (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal)

private lemma exists_sm_ae_eq {H : Type*} [TopologicalSpace H] [Zero H] {a b : ℝ} {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    ∃ v₀ : ℝ → H, StronglyMeasurable v₀ ∧ v =ᵐ[volume.restrict (Ioo a b)] v₀ :=
  ⟨(Ioo a b).indicator (hv.mk v), hv.stronglyMeasurable_mk.indicator measurableSet_Ioo, by
    filter_upwards [hv.ae_eq_mk, ae_restrict_mem measurableSet_Ioo] with t ht hm; simp [ht, hm]⟩

private lemma isFiniteMeasure_Ioo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma measurePreserving_sub_left_restrict (c : ℝ) {s t : Set ℝ} (ht : MeasurableSet t)
    (hpre : (fun x : ℝ ↦ c - x) ⁻¹' t = s) :
    MeasurePreserving (fun x : ℝ ↦ c - x) (volume.restrict s) (volume.restrict t) := by
  simpa only [hpre] using (Measure.measurePreserving_sub_left volume c).restrict_preimage ht

private lemma measurePreserving_sub_left_Ioo (c a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ c - t)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo (c - b) (c - a))) :=
  measurePreserving_sub_left_restrict c measurableSet_Ioo (by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
      linarith)

private lemma measurePreserving_timeReverse (a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ a + b - t)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo a b)) := by
  simpa only [add_sub_cancel_right, add_sub_cancel_left] using
    measurePreserving_sub_left_Ioo (a + b) a b

private lemma measurePreserving_sub_right_Ioo (a b c : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t - c)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo (a - c) (b - c))) := by
  have hpre : (fun t : ℝ ↦ t + (-c)) ⁻¹' Ioo (a - c) (b - c) = Ioo a b := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have h := (measurePreserving_add_right volume (-c)).restrict_preimage
    (s := Ioo (a - c) (b - c)) measurableSet_Ioo
  rw [hpre] at h; simpa only [← sub_eq_add_neg] using h

private lemma lintegral_enorm_sq_cauchy_schwarz {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have hsq := ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
    (f := fun _ : α ↦ (1 : ℝ≥0∞)) aemeasurable_const hf) (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at hsq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  simpa only [ENNReal.rpow_two] using hsq

private lemma setLIntegral_Ioi_inv_pow {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 < k) :
    ∫⁻ u in Ioi c, (ENNReal.ofReal (u ^ k))⁻¹ =
      ENNReal.ofReal ((k - 1 : ℝ)⁻¹) * (ENNReal.ofReal (c ^ (k - 1)))⁻¹ := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by have : (1 : ℝ) < k := Nat.one_lt_cast.mpr hk; linarith
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun u ↦ ENNReal.ofReal (u ^ (-(k : ℝ))))
      fun u hu ↦ by dsimp only; rw [← ENNReal.ofReal_inv_of_pos (pow_pos (hc.trans hu) k),
        Real.rpow_neg (hc.trans hu).le, Real.rpow_natCast],
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) hc)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ Real.rpow_nonneg (hc.trans hu).le _),
    integral_Ioi_rpow_of_lt (by linarith) hc]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [show -c ^ (-(k : ℝ) + 1) / (-(k : ℝ) + 1) = (k - 1 : ℝ)⁻¹ * (c ^ (k - 1))⁻¹ by
      rw [show -(k : ℝ) + 1 = -((k - 1 : ℕ) : ℝ) by linarith, Real.rpow_neg hc.le,
        Real.rpow_natCast, hcast, neg_div_neg_eq, div_eq_inv_mul],
    ENNReal.ofReal_mul (inv_nonneg.mpr hk1.le), ENNReal.ofReal_inv_of_pos (pow_pos hc _)]

private lemma setLIntegral_compl_Ioo_inv_sq {t δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ s in Iic (t - δ) ∪ Ici (t + δ), (ENNReal.ofReal ((t - s) ^ 2))⁻¹ =
      2 * (ENNReal.ofReal δ)⁻¹ := by
  have hL : ∫⁻ s in Iic (t - δ), (ENNReal.ofReal ((t - s) ^ 2))⁻¹ = (ENNReal.ofReal δ)⁻¹ := by
    have hmp := measurePreserving_sub_left_restrict t (s := Iic (t - δ)) (t := Ici δ)
      measurableSet_Ici (by ext s; simp only [mem_preimage, mem_Ici, mem_Iic]; exact
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    rw [hmp.lintegral_comp_emb (MeasurableEquiv.subLeft t).measurableEmbedding
        (fun u ↦ (ENNReal.ofReal (u ^ 2))⁻¹), Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      setLIntegral_Ioi_inv_pow hδ (by decide : 1 < 2)]; norm_num
  have hR : ∫⁻ s in Ici (t + δ), (ENNReal.ofReal ((t - s) ^ 2))⁻¹ = (ENNReal.ofReal δ)⁻¹ := by
    have hmp := measurePreserving_sub_left_restrict (2 * t) (s := Ici (t + δ)) (t := Iic (t - δ))
      measurableSet_Iic (by ext s; simp only [mem_preimage, mem_Iic, mem_Ici]; exact
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    rw [setLIntegral_congr_fun measurableSet_Ici
        (g := fun s ↦ (ENNReal.ofReal ((t - (2 * t - s)) ^ 2))⁻¹) (fun _ _ ↦ by ring_nf),
      hmp.lintegral_comp_emb (MeasurableEquiv.subLeft (2 * t)).measurableEmbedding
        (fun u ↦ (ENNReal.ofReal ((t - u) ^ 2))⁻¹), hL]
  rw [lintegral_union measurableSet_Ici
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ici.mp h2]),
    hL, hR, two_mul]

end Helpers

/-! ### Bochner $H^1_{0,}$ / $H^1_{,0}$ and $K$-functional equivalence -/

section KFunctional

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `HasBochnerH1LeftZero a b v w` states that `v ∈ H¹_{0,}(a, b; H)` with derivative
`w ∈ L²(a, b; H)` and `v t = ∫ s in a..t, w s` for all `t ∈ [a, b]`. -/
def HasBochnerH1LeftZero (a b : ℝ) (v w : ℝ → H) : Prop :=
  MemLp w 2 (volume.restrict (Ioo a b)) ∧ ∀ t ∈ Icc a b, v t = ∫ s in a..t, w s

theorem hasBochnerH1LeftZero_iff (a b : ℝ) (v w : ℝ → H) :
    HasBochnerH1LeftZero a b v w ↔
      MemLp w 2 (volume.restrict (Ioo a b)) ∧ ∀ t ∈ Icc a b, v t = ∫ s in a..t, w s := Iff.rfl

/-- `HasBochnerH1RightZero a b v w` states that `v ∈ H¹_{,0}(a, b; H)` with derivative
`w ∈ L²(a, b; H)` and `v t = -∫ s in t..b, w s` for all `t ∈ [a, b]`. -/
def HasBochnerH1RightZero (a b : ℝ) (v w : ℝ → H) : Prop :=
  MemLp w 2 (volume.restrict (Ioo a b)) ∧ ∀ t ∈ Icc a b, v t = -∫ s in t..b, w s

theorem hasBochnerH1RightZero_iff (a b : ℝ) (v w : ℝ → H) :
    HasBochnerH1RightZero a b v w ↔
      MemLp w 2 (volume.restrict (Ioo a b)) ∧ ∀ t ∈ Icc a b, v t = -∫ s in t..b, w s := Iff.rfl

/-- The squared Peetre $K_2$-functional at scale `h` for $(L^2(a, b; H), H^1_{0,}(a, b; H))$. -/
def kFuncSqLeftZero (a b h : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  ⨅ (g : ℝ → H) (w : ℝ → H) (_ : HasBochnerH1LeftZero a b g w),
    (∫⁻ t in Ioo a b, ‖v t - g t‖ₑ ^ 2) + ENNReal.ofReal (h ^ 2) * (∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2)

theorem kFuncSqLeftZero_def (a b h : ℝ) (v : ℝ → H) :
    kFuncSqLeftZero a b h v = ⨅ (g : ℝ → H) (w : ℝ → H) (_ : HasBochnerH1LeftZero a b g w),
      (∫⁻ t in Ioo a b, ‖v t - g t‖ₑ ^ 2) +
        ENNReal.ofReal (h ^ 2) * (∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2) := by rfl

/-- The squared Peetre $K_2$-functional at scale `h` for $(L^2(a, b; H), H^1_{,0}(a, b; H))$. -/
def kFuncSqRightZero (a b h : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  ⨅ (g : ℝ → H) (w : ℝ → H) (_ : HasBochnerH1RightZero a b g w),
    (∫⁻ t in Ioo a b, ‖v t - g t‖ₑ ^ 2) + ENNReal.ofReal (h ^ 2) * (∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2)

theorem kFuncSqRightZero_def (a b h : ℝ) (v : ℝ → H) :
    kFuncSqRightZero a b h v = ⨅ (g : ℝ → H) (w : ℝ → H) (_ : HasBochnerH1RightZero a b g w),
      (∫⁻ t in Ioo a b, ‖v t - g t‖ₑ ^ 2) +
        ENNReal.ofReal (h ^ 2) * (∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2) := by rfl

/-- The squared $(1/2, 2)$ real-interpolation energy $\int_0^\infty K_2(h, v)^2 h^{-2}\,dh$ for
$H^{1/2}_{0,}(a, b; H)$. -/
def kInterpHalfLeftZeroEnergy (a b : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0 : ℝ), kFuncSqLeftZero a b h v / ENNReal.ofReal (h ^ 2)

theorem kInterpHalfLeftZeroEnergy_def (a b : ℝ) (v : ℝ → H) : kInterpHalfLeftZeroEnergy a b v =
    ∫⁻ h in Ioi (0 : ℝ), kFuncSqLeftZero a b h v / ENNReal.ofReal (h ^ 2) := by rfl

/-- The squared $(1/2, 2)$ real-interpolation energy for $H^{1/2}_{,0}(a, b; H)$. -/
def kInterpHalfRightZeroEnergy (a b : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0 : ℝ), kFuncSqRightZero a b h v / ENNReal.ofReal (h ^ 2)

theorem kInterpHalfRightZeroEnergy_def (a b : ℝ) (v : ℝ → H) : kInterpHalfRightZeroEnergy a b v =
    ∫⁻ h in Ioi (0 : ℝ), kFuncSqRightZero a b h v / ENNReal.ofReal (h ^ 2) := by rfl

/-- The zero function belongs to $H^1_{0,}(a, b; H)$ with derivative `0`. -/
theorem hasBochnerH1LeftZero_zero (a b : ℝ) :
    HasBochnerH1LeftZero a b (0 : ℝ → H) (0 : ℝ → H) := ⟨MemLp.zero, fun _ _ ↦ by simp⟩

/-- The zero function belongs to $H^1_{,0}(a, b; H)$ with derivative `0`. -/
theorem hasBochnerH1RightZero_zero (a b : ℝ) :
    HasBochnerH1RightZero a b (0 : ℝ → H) (0 : ℝ → H) := ⟨MemLp.zero, fun _ _ ↦ by simp⟩

@[simp] theorem kFuncSqLeftZero_zero (a b h : ℝ) : kFuncSqLeftZero a b h (0 : ℝ → H) = 0 :=
  le_antisymm (iInf₂_le_of_le 0 0 (iInf_le_of_le (hasBochnerH1LeftZero_zero a b) (by simp))) zero_le

@[simp] theorem kFuncSqRightZero_zero (a b h : ℝ) : kFuncSqRightZero a b h (0 : ℝ → H) = 0 :=
  le_antisymm (iInf₂_le_of_le 0 0 (iInf_le_of_le (hasBochnerH1RightZero_zero a b) (by simp)))
    zero_le

@[simp] theorem kInterpHalfLeftZeroEnergy_zero (a b : ℝ) :
    kInterpHalfLeftZeroEnergy a b (0 : ℝ → H) = 0 := by simp [kInterpHalfLeftZeroEnergy_def]

@[simp] theorem kInterpHalfRightZeroEnergy_zero (a b : ℝ) :
    kInterpHalfRightZeroEnergy a b (0 : ℝ → H) = 0 := by simp [kInterpHalfRightZeroEnergy_def]

/-- Any admissible decomposition `HasBochnerH1LeftZero a b g w` upper-bounds `kFuncSqLeftZero`. -/
theorem kFuncSqLeftZero_le {a b h : ℝ} {v g w : ℝ → H} (hgw : HasBochnerH1LeftZero a b g w) :
    kFuncSqLeftZero a b h v ≤ (∫⁻ t in Ioo a b, ‖v t - g t‖ₑ ^ 2) +
      ENNReal.ofReal (h ^ 2) * (∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2) :=
  iInf₂_le_of_le g w (iInf_le _ hgw)

/-- `kFuncSqLeftZero` is monotone in the scale parameter `h ≥ 0`. -/
theorem kFuncSqLeftZero_mono (a b : ℝ) {h₁ h₂ : ℝ} (h1 : 0 ≤ h₁) (h12 : h₁ ≤ h₂) (v : ℝ → H) :
    kFuncSqLeftZero a b h₁ v ≤ kFuncSqLeftZero a b h₂ v :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ by gcongr

/-- Almost-everywhere congruence for `kFuncSqLeftZero`. -/
theorem kFuncSqLeftZero_congr_ae {a b h : ℝ} {u v : ℝ → H}
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    kFuncSqLeftZero a b h u = kFuncSqLeftZero a b h v := by
  simp only [kFuncSqLeftZero_def]
  congr 1; ext g; congr 1; ext w; congr 1; ext _; congr 1
  exact lintegral_congr_ae (huv.mono fun _ ht ↦ by dsimp only; rw [ht])

/-- Almost-everywhere congruence for `kInterpHalfLeftZeroEnergy`. -/
theorem kInterpHalfLeftZeroEnergy_congr_ae {a b : ℝ} {u v : ℝ → H}
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    kInterpHalfLeftZeroEnergy a b u = kInterpHalfLeftZeroEnergy a b v := by
  simp only [kInterpHalfLeftZeroEnergy_def, kFuncSqLeftZero_congr_ae huv]

/-- Time reversal intertwines `HasBochnerH1LeftZero` and `HasBochnerH1RightZero`. -/
theorem hasBochnerH1LeftZero_iff_rightZero_timeReverse (a b : ℝ) (g w : ℝ → H) :
    HasBochnerH1LeftZero a b g w ↔
      HasBochnerH1RightZero a b (fun t ↦ g (a + b - t)) (fun t ↦ -w (a + b - t)) := by
  have hmp := measurePreserving_timeReverse a b
  constructor
  · rintro ⟨hw, hftc⟩
    refine ⟨(hw.comp_measurePreserving hmp).neg, fun t ht ↦ ?_⟩
    dsimp only
    rw [hftc (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      intervalIntegral.integral_neg, neg_neg]
    simpa only [add_sub_cancel_right] using
      (intervalIntegral.integral_comp_sub_left w (a + b) (a := t) (b := b)).symm
  · rintro ⟨hw, hftc⟩
    have hw_pos : MemLp (fun t ↦ w (a + b - t)) 2 (volume.restrict (Ioo a b)) := by
      simpa only [Pi.neg_def, neg_neg] using hw.neg
    refine ⟨by simpa only [Function.comp_def, sub_sub_cancel] using
        hw_pos.comp_measurePreserving hmp, fun t ht ↦ ?_⟩
    have h1 := hftc (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    dsimp only at h1; rw [sub_sub_cancel, intervalIntegral.integral_neg, neg_neg] at h1; rw [h1]
    simpa only [add_sub_cancel_right, sub_sub_cancel] using
      intervalIntegral.integral_comp_sub_left w (a + b) (a := a + b - t) (b := b)

@[simp] theorem kFuncSqLeftZero_timeReverse (a b h : ℝ) (v : ℝ → H) :
    kFuncSqLeftZero a b h (fun t ↦ v (a + b - t)) = kFuncSqRightZero a b h v := by
  have hmp := measurePreserving_timeReverse a b
  have hemb := (MeasurableEquiv.subLeft (a + b)).measurableEmbedding
  refine le_antisymm ?_ ?_
  · refine le_iInf fun g ↦ le_iInf fun w ↦ le_iInf fun hgw ↦ ?_
    have hgw' : HasBochnerH1LeftZero a b (fun t ↦ g (a + b - t)) (fun t ↦ -w (a + b - t)) := by
      rw [hasBochnerH1LeftZero_iff_rightZero_timeReverse]; simpa only [sub_sub_cancel, neg_neg]
    refine (kFuncSqLeftZero_le hgw').trans_eq (congrArg₂ (· + ·)
      (hmp.lintegral_comp_emb hemb (fun u ↦ ‖v u - g u‖ₑ ^ 2))
      (congrArg _ (by simp_rw [eNorm_neg]; exact hmp.lintegral_comp_emb hemb (fun u ↦ ‖w u‖ₑ ^ 2))))
  · refine le_iInf fun g ↦ le_iInf fun w ↦ le_iInf fun hgw ↦
      iInf₂_le_of_le (fun t ↦ g (a + b - t)) (fun t ↦ -w (a + b - t))
        (iInf_le_of_le ((hasBochnerH1LeftZero_iff_rightZero_timeReverse a b g w).mp hgw)
          (le_of_eq (congrArg₂ (· + ·) ?_ (congrArg _ (by
            simp_rw [eNorm_neg]; exact hmp.lintegral_comp_emb hemb (fun u ↦ ‖w u‖ₑ ^ 2))))))
    simpa only [sub_sub_cancel] using
      hmp.lintegral_comp_emb hemb (fun u ↦ ‖v (a + b - u) - g u‖ₑ ^ 2)

@[simp] theorem kFuncSqRightZero_timeReverse (a b h : ℝ) (v : ℝ → H) :
    kFuncSqRightZero a b h (fun t ↦ v (a + b - t)) = kFuncSqLeftZero a b h v := by
  simpa only [sub_sub_cancel] using (kFuncSqLeftZero_timeReverse a b h (fun t ↦ v (a + b - t))).symm

@[simp] theorem kInterpHalfLeftZeroEnergy_timeReverse (a b : ℝ) (v : ℝ → H) :
    kInterpHalfLeftZeroEnergy a b (fun t ↦ v (a + b - t)) = kInterpHalfRightZeroEnergy a b v := by
  simp [kInterpHalfLeftZeroEnergy_def, kInterpHalfRightZeroEnergy_def]

@[simp] theorem kInterpHalfRightZeroEnergy_timeReverse (a b : ℝ) (v : ℝ → H) :
    kInterpHalfRightZeroEnergy a b (fun t ↦ v (a + b - t)) = kInterpHalfLeftZeroEnergy a b v := by
  simp [kInterpHalfLeftZeroEnergy_def, kInterpHalfRightZeroEnergy_def]

private lemma HasBochnerH1LeftZero.continuousOn {a b : ℝ} (hab : a < b) {g w : ℝ → H}
    (hgw : HasBochnerH1LeftZero a b g w) : ContinuousOn g (Icc a b) := by
  have := isFiniteMeasure_Ioo a b
  have hint : IntegrableOn w (uIcc a b) volume := by
    rw [uIcc_of_le hab.le, IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact hgw.1.integrable one_le_two
  exact (by simpa only [uIcc_of_le hab.le] using
    intervalIntegral.continuousOn_primitive_interval hint : ContinuousOn _ (Icc a b)).congr hgw.2

/-! #### Upper bound via left-shifted Steklov averages -/

private def leftSteklov (a h : ℝ) (v : ℝ → H) (t : ℝ) : H :=
  h⁻¹ • ∫ r in (0 : ℝ)..h, extendZeroLeft a v (t - r)

private def leftSteklovDeriv (a h : ℝ) (v : ℝ → H) (t : ℝ) : H :=
  h⁻¹ • (extendZeroLeft a v t - extendZeroLeft a v (t - h))

private lemma hasBochnerH1LeftZero_leftSteklov {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    {v : ℝ → H} (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    HasBochnerH1LeftZero a b (leftSteklov a h v) (leftSteklovDeriv a h v) := by
  have hmem := memLp_extendZeroLeft_Iio hab hv
  refine ⟨((hmem.mono_measure (Measure.restrict_mono Ioo_subset_Iio_self le_rfl)).sub
      ((hmem.mono_measure (Measure.restrict_mono (show Ioo (a - h) (b - h) ⊆ Iio b from
        fun _ hu ↦ lt_trans hu.2 (by linarith)) le_rfl)).comp_measurePreserving
        (measurePreserving_sub_right_Ioo a b h))).const_smul h⁻¹, fun t ht ↦ ?_⟩
  change h⁻¹ • ∫ r in (0 : ℝ)..h, extendZeroLeft a v (t - r) =
    ∫ s in a..t, h⁻¹ • (extendZeroLeft a v s - extendZeroLeft a v (s - h))
  rw [intervalIntegral.integral_smul]; congr 1
  have hint1 := intervalIntegrable_extendZeroLeft hab hab.le ht.2 hv
  have hint2 : IntervalIntegrable (fun s ↦ extendZeroLeft a v (s - h)) volume a t := by
    simpa only [sub_add_cancel] using (intervalIntegrable_extendZeroLeft hab (x := a - h)
      (y := t - h) (by linarith) (by linarith [ht.2]) hv).comp_sub_right h
  have hshift : ∫ u in (a - h)..(t - h), extendZeroLeft a v u =
      ∫ u in a..(t - h), extendZeroLeft a v u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_extendZeroLeft hab (by linarith) hab.le hv)
        (intervalIntegrable_extendZeroLeft hab hab.le (by linarith [ht.2]) hv),
      intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_zero_of_forall_eq_zero (t := Ioc (a - h) a)
        fun _ hu ↦ extendZeroLeft_of_le hu.2 v, zero_add]
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_comp_sub_right (extendZeroLeft a v) h, hshift,
    intervalIntegral.integral_interval_sub_left hint1
      (intervalIntegrable_extendZeroLeft hab hab.le (by linarith [ht.2]) hv)]
  simpa only [sub_zero] using
    intervalIntegral.integral_comp_sub_left (extendZeroLeft a v) t (a := 0) (b := h)

private lemma lintegral_Ioi_mul_lintegral_Ioo_swap {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x in Ioi (0 : ℝ), f x * ∫⁻ y in Ioo 0 x, g y =
      ∫⁻ y in Ioi (0 : ℝ), g y * ∫⁻ x in Ioi y, f x := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hioo (x : ℝ) : ∫⁻ y in Ioo 0 x, g y = ∫⁻ y, (Iio x).indicator g y ∂μ := by
    rw [show Ioo (0 : ℝ) x = Iio x ∩ Ioi 0 by ext y; simp [and_comm],
      ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  have hm_ind : Measurable fun p : ℝ × ℝ ↦ (Iio p.1).indicator g p.2 := by
    have heq : (fun p : ℝ × ℝ ↦ (Iio p.1).indicator g p.2) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p : ℝ × ℝ ↦ g p.2) := by
      ext p; by_cases h : p.2 < p.1 <;> simp [h]
    rw [heq]; exact (hg.comp measurable_snd).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  calc
    _ = ∫⁻ x, (∫⁻ y, f x * (Iio x).indicator g y ∂μ) ∂μ := by
          simp_rw [hioo]; congr with x; rw [lintegral_const_mul _ (hg.indicator measurableSet_Iio)]
    _ = ∫⁻ y, (∫⁻ x, g y * (Ioi y).indicator f x ∂μ) ∂μ := by
          rw [lintegral_lintegral_swap ((hf.comp measurable_fst).mul hm_ind).aemeasurable]
          exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ by
            by_cases hxy : y < x <;> simp [hxy, mul_comm]
    _ = ∫⁻ y in Ioi (0 : ℝ), g y * ∫⁻ x in Ioi y, f x :=
          setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
            rw [lintegral_const_mul _ (hf.indicator measurableSet_Ioi),
              lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
              inter_eq_left.mpr (Ioi_subset_Ioi hy.le)]

private lemma steklov_pointwise_bound [CompleteSpace H] {a b h : ℝ} (hab : a < b) (hh0 : 0 < h)
    {v₀ : ℝ → H} (hv₀_mem : MemLp v₀ 2 (volume.restrict (Ioo a b)))
    (hE_sm : StronglyMeasurable (extendZeroLeft a v₀)) :
    kFuncSqLeftZero a b h v₀ / ENNReal.ofReal (h ^ 2) ≤
      (ENNReal.ofReal (h ^ 3))⁻¹ *
        (∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h,
          ‖extendZeroLeft a v₀ t - extendZeroLeft a v₀ (t - r)‖ₑ ^ 2) +
      (ENNReal.ofReal (h ^ 2))⁻¹ *
        (∫⁻ t in Ioo a b, ‖extendZeroLeft a v₀ t - extendZeroLeft a v₀ (t - h)‖ₑ ^ 2) := by
  let E := extendZeroLeft a v₀
  have hK := kFuncSqLeftZero_le (h := h) (v := v₀)
    (hasBochnerH1LeftZero_leftSteklov hab hh0 hv₀_mem)
  have hterm1 : ∫⁻ t in Ioo a b, ‖v₀ t - leftSteklov a h v₀ t‖ₑ ^ 2 ≤
      (ENNReal.ofReal h)⁻¹ * ∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h, ‖E t - E (t - r)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh0).ne')]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hint_e : IntervalIntegrable (fun r ↦ E (t - r)) volume 0 h := by
      simpa only [sub_self, sub_sub_cancel] using (intervalIntegrable_extendZeroLeft hab
        (x := t - h) (y := t) (by linarith [ht.2]) ht.2.le hv₀_mem).comp_sub_left t |>.symm
    have hdiff : v₀ t - leftSteklov a h v₀ t = h⁻¹ • ∫ r in (0 : ℝ)..h, (E t - E (t - r)) := by
      have hconst : v₀ t = h⁻¹ • ∫ _ in (0 : ℝ)..h, v₀ t := by
        rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hh0.ne', one_smul]
      conv_lhs => rw [hconst]
      change (h⁻¹ • ∫ _ in (0 : ℝ)..h, v₀ t) - (h⁻¹ • ∫ r in (0 : ℝ)..h, E (t - r)) = _
      rw [← smul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const hint_e]
      exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by
        rw [show E t = v₀ t from extendZeroLeft_of_lt ht.1 v₀])
    rw [hdiff, eNorm_smul, mul_pow, intervalIntegral.integral_of_le hh0.le]
    have hcs := lintegral_enorm_sq_cauchy_schwarz (volume.restrict (Ioc 0 h))
      (f := fun r ↦ ‖E t - E (t - r)‖ₑ) ((stronglyMeasurable_const.sub
        (hE_sm.comp_measurable (measurable_const.sub measurable_id))).eNorm.aemeasurable)
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at hcs
    have hsq1 : ‖∫ r in Ioc 0 h, (E t - E (t - r))‖ₑ ^ 2 ≤
        ENNReal.ofReal h * ∫⁻ r in Ioo 0 h, ‖E t - E (t - r)‖ₑ ^ 2 :=
      (pow_le_pow_left' (eNorm_integral_le_lintegral_eNorm _) 2).trans
        (hcs.trans_eq (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]))
    refine (mul_le_mul_right hsq1 _).trans_eq ?_
    rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hh0.le), ENNReal.ofReal_inv_of_pos hh0, sq, mul_assoc,
      ← mul_assoc (ENNReal.ofReal h)⁻¹ (ENNReal.ofReal h) _,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh0).ne' ENNReal.ofReal_ne_top, one_mul]
  have hterm2 : ENNReal.ofReal (h ^ 2) * (∫⁻ t in Ioo a b, ‖leftSteklovDeriv a h v₀ t‖ₑ ^ 2) =
      ∫⁻ t in Ioo a b, ‖E t - E (t - h)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    change ENNReal.ofReal (h ^ 2) * ‖h⁻¹ • (E t - E (t - h))‖ₑ ^ 2 = _
    rw [eNorm_smul, mul_pow, ← mul_assoc, Real.eNorm_eq_ofReal (inv_nonneg.mpr hh0.le),
      ENNReal.ofReal_inv_of_pos hh0, ENNReal.ofReal_pow hh0.le, ← ENNReal.inv_pow,
      ENNReal.mul_inv_cancel (ENNReal.pow_ne_zero (ENNReal.ofReal_pos.mpr hh0).ne' 2)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), one_mul]
  refine (ENNReal.div_le_div_right (hK.trans (add_le_add hterm1 hterm2.le)) _).trans_eq ?_
  rw [ENNReal.add_div, div_eq_mul_inv, div_eq_mul_inv,
    mul_comm (∫⁻ t in Ioo a b, ‖E t - E (t - h)‖ₑ ^ 2) _, mul_comm (_ * _) _, ← mul_assoc]
  congr 2; rw [← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hh0)).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (sq_nonneg h),
    show h ^ 2 * h = h ^ 3 by ring]

/-- **Upper bound of the $K$-functional equivalence on $H^{1/2}_{0,}(a, b; H)$**:
for any `a < b` and `AEStronglyMeasurable` `v : ℝ → H` on `(a, b)`,
$$\int_0^\infty \frac{K_2(h, v)^2}{h^2}\,dh
  \le 2 \Bigl(|v|_{H^{1/2}(a, b; H)}^2 + \int_a^b \frac{\|v(t)\|^2}{t - a}\,dt\Bigr)$$
with universal constant `2` independent of `b - a` and `H`. -/
theorem kInterpHalfLeftZeroEnergy_le [CompleteSpace H] {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    kInterpHalfLeftZeroEnergy a b v ≤ 2 * h12LeftZeroEnergy a b v := by
  by_cases hfin : h12LeftZeroEnergy a b v = ⊤
  · rw [hfin, ENNReal.mul_top (by norm_num)]; exact le_top
  rcases exists_sm_ae_eq hv with ⟨v₀, hv₀_sm, hv₀_ae⟩
  rw [kInterpHalfLeftZeroEnergy_congr_ae hv₀_ae, h12LeftZeroEnergy_congr_ae hv₀_ae]
  have hv₀_mem : MemLp v₀ 2 (volume.restrict (Ioo a b)) :=
    memLp_two_of_leftHardyEnergy_ne_top hv₀_sm.aestronglyMeasurable fun htop ↦
      hfin (by rw [h12LeftZeroEnergy_def, leftHardyEnergy_congr_ae hv₀_ae, htop, add_top])
  let E : ℝ → H := extendZeroLeft a v₀
  have hE_sm : StronglyMeasurable E := stronglyMeasurable_extendZeroLeft hv₀_sm
  let F : ℝ → ℝ → ℝ≥0∞ := fun t r ↦ ‖E t - E (t - r)‖ₑ ^ 2
  have hF_meas : Measurable fun p : ℝ × ℝ ↦ F p.1 p.2 :=
    ((hE_sm.comp_measurable measurable_fst).sub
      (hE_sm.comp_measurable (measurable_fst.sub measurable_snd))).eNorm.pow_const 2
  let G : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ t in Ioo a b, F t r
  have hG_meas : Measurable G := hF_meas.lintegral_prod_left'
  have hI1 : ∫⁻ h in Ioi (0 : ℝ), (ENNReal.ofReal (h ^ 3))⁻¹ *
        (∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h, F t r) =
      ENNReal.ofReal (1 / 2) * ∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal (r ^ 2))⁻¹ * G r := by
    simp_rw [show ∀ h : ℝ, (∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h, F t r) = ∫⁻ r in Ioo 0 h, G r from
      fun _ ↦ lintegral_lintegral_swap hF_meas.aemeasurable]
    rw [lintegral_Ioi_mul_lintegral_Ioo_swap (f := fun h : ℝ ↦ (ENNReal.ofReal (h ^ 3))⁻¹)
        ((measurable_id.pow_const 3).ennreal_ofReal.inv) hG_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hc := setLIntegral_Ioi_inv_pow hr (by decide : 1 < 3)
    norm_num at hc; rw [hc, one_div]; ring
  have hhalf_energy :
      ∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal (r ^ 2))⁻¹ * G r ≤ h12LeftZeroEnergy a b v₀ := by
    rw [setLIntegral_congr_fun measurableSet_Ioi
          (g := fun r ↦ ∫⁻ t in Ioo a b, F t r * (ENNReal.ofReal (r ^ 2))⁻¹) fun r hr ↦ by
        rw [← lintegral_const_mul' _ _
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne')]
        exact lintegral_congr fun _ ↦ mul_comm _ _,
      lintegral_lintegral_swap ((hF_meas.comp (measurable_snd.prodMk measurable_fst)).mul
        ((measurable_fst.pow_const 2).ennreal_ofReal.inv)).aemeasurable]
    refine (setLIntegral_mono' measurableSet_Ioo
      (g := fun t ↦ (∫⁻ s in Iic a, ‖E t - E s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) +
        ∫⁻ s in Ioo a b, ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))
      fun t ht ↦ ?_).trans_eq ?_
    · have hmp_t := measurePreserving_sub_left_restrict t (s := Ioi 0) (t := Iio t)
        measurableSet_Iio (by ext r; simp only [mem_preimage, mem_Iio, mem_Ioi]; exact
          ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
      rw [setLIntegral_congr_fun measurableSet_Ioi
            (g := fun r ↦ ‖E t - E (t - r)‖ₑ ^ 2 / ENNReal.ofReal ((t - (t - r)) ^ 2))
            (fun _ _ ↦ by simp only [F, sub_sub_cancel, div_eq_mul_inv]),
        hmp_t.lintegral_comp_emb (MeasurableEquiv.subLeft t).measurableEmbedding
          (fun s ↦ ‖E t - E s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))]
      refine (lintegral_mono_set (show Iio t ⊆ Iic a ∪ Ioo a b from
        fun s hs ↦ (le_or_gt s a).imp id fun h ↦ ⟨h, hs.trans ht.2⟩)).trans_eq ?_
      rw [lintegral_union measurableSet_Ioo
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1)]
      exact congrArg _ (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [show E t = v₀ t from extendZeroLeft_of_lt ht.1 v₀,
          show E s = v₀ s from extendZeroLeft_of_lt hs.1 v₀])
    · rw [lintegral_add_left (measurable_slobodeckijKernel hE_sm).lintegral_prod_right',
        lintegral_cross_extendZeroLeft_eq_leftHardyEnergy a b v₀, h12LeftZeroEnergy_def,
        slobodeckijHalfEnergy_def, add_comm]
  have hmG2 : Measurable fun h : ℝ ↦ (ENNReal.ofReal (h ^ 2))⁻¹ * G h :=
    ((measurable_id.pow_const 2).ennreal_ofReal.inv).mul hG_meas
  calc
    kInterpHalfLeftZeroEnergy a b v₀
        ≤ ∫⁻ h in Ioi (0 : ℝ), ((ENNReal.ofReal (h ^ 3))⁻¹ *
            (∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h, F t r) + (ENNReal.ofReal (h ^ 2))⁻¹ * G h) :=
          setLIntegral_mono' measurableSet_Ioi fun _ hh ↦
            steklov_pointwise_bound hab hh hv₀_mem hE_sm
    _ = (ENNReal.ofReal (1 / 2) + 1) * ∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal (r ^ 2))⁻¹ * G r := by
          rw [lintegral_add_right _ hmG2, hI1]; ring
    _ ≤ 2 * h12LeftZeroEnergy a b v₀ := by
          refine mul_le_mul' ?_ hhalf_energy
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by
            simp, ← ENNReal.ofReal_add (by norm_num) zero_le_one]
          exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! #### Lower bound via direct integral-$K$-functional estimates -/

private lemma le_mul_kFuncSqLeftZero {a b h : ℝ} {v : ℝ → H} {c X : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hbd : ∀ g w, HasBochnerH1LeftZero a b g w →
      X ≤ c * ((∫⁻ t in Ioo a b, ‖v t - g t‖ₑ ^ 2) +
        ENNReal.ofReal (h ^ 2) * ∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2)) :
    X ≤ c * kFuncSqLeftZero a b h v := by
  have h1 : c⁻¹ * X ≤ kFuncSqLeftZero a b h v := le_iInf fun g ↦ le_iInf fun w ↦ le_iInf fun hgw ↦
    (mul_le_mul_right (hbd g w hgw) c⁻¹).trans_eq
      (by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul])
  simpa only [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul] using mul_le_mul_right h1 c

private lemma enorm_sq_bochner_primitive_le {a b s t : ℝ} {g w : ℝ → H}
    (hgw : HasBochnerH1LeftZero a b g w) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖g t - g s‖ₑ ^ 2 ≤ ENNReal.ofReal (t - s) * ∫⁻ u in Ioo s t, ‖w u‖ₑ ^ 2 := by
  have := isFiniteMeasure_Ioo a b
  have hint_ioc : IntegrableOn w (Ioc a b) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hgw.1.integrable one_le_two
  have hint_iv : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → IntervalIntegrable w volume x y :=
    fun x y hx hy ↦ intervalIntegrable_iff.mpr (hint_ioc.mono_set fun _ hu ↦
      ⟨(le_min hx.1 hy.1).trans_lt hu.1, hu.2.trans (max_le hx.2 hy.2)⟩)
  rw [show g t - g s = ∫ u in s..t, w u by
        rw [hgw.2 t ht, hgw.2 s hs]
        exact intervalIntegral.integral_interval_sub_left
          (hint_iv a t ⟨le_rfl, hs.1.trans hs.2⟩ ht) (hint_iv a s ⟨le_rfl, hs.1.trans hs.2⟩ hs),
    intervalIntegral.integral_of_le hst]
  have hcs := lintegral_enorm_sq_cauchy_schwarz (volume.restrict (Ioc s t))
    (hgw.1.aestronglyMeasurable.mono_measure (by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact Measure.restrict_mono
        (show Ioo s t ⊆ Ioo a b from fun _ hu ↦ ⟨hs.1.trans_lt hu.1, hu.2.trans_le ht.2⟩)
        le_rfl)).eNorm
  rw [Measure.restrict_apply_univ, Real.volume_Ioc] at hcs
  exact (pow_le_pow_left' (eNorm_integral_le_lintegral_eNorm _) 2).trans
    (hcs.trans_eq (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]))

/-- Left Hardy energy is bounded by twice the $(1/2, 2)$ $K$-interpolation energy. -/
theorem leftHardyEnergy_le_kInterp {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    leftHardyEnergy a b v ≤ 2 * kInterpHalfLeftZeroEnergy a b v := by
  rcases exists_sm_ae_eq hv with ⟨v₀, hv₀_sm, hv₀_ae⟩
  rw [leftHardyEnergy_congr_ae hv₀_ae, kInterpHalfLeftZeroEnergy_congr_ae hv₀_ae]
  have hton : leftHardyEnergy a b v₀ = ∫⁻ h in Ioi (0 : ℝ), (ENNReal.ofReal (h ^ 2))⁻¹ *
      ∫⁻ t in Ioo a b ∩ Iio (a + h), ‖v₀ t‖ₑ ^ 2 := by
    let S : Set (ℝ × ℝ) := {p | p.1 - a < p.2}
    have hm : Measurable fun p : ℝ × ℝ ↦
        S.indicator (fun p ↦ ‖v₀ p.1‖ₑ ^ 2 * (ENNReal.ofReal (p.2 ^ 2))⁻¹) p :=
      (((hv₀_sm.comp_measurable measurable_fst).eNorm.pow_const 2).mul
        ((measurable_snd.pow_const 2).ennreal_ofReal.inv)).indicator
        (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd)
    have hL : leftHardyEnergy a b v₀ = ∫⁻ t in Ioo a b, ∫⁻ h in Ioi (0 : ℝ),
        S.indicator (fun p ↦ ‖v₀ p.1‖ₑ ^ 2 * (ENNReal.ofReal (p.2 ^ 2))⁻¹) (t, h) := by
      rw [leftHardyEnergy_def]; refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hc := setLIntegral_Ioi_inv_pow (sub_pos.mpr ht.1) (by decide : 1 < 2); norm_num at hc
      rw [div_eq_mul_inv, ← hc, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
        ← inter_eq_left.mpr (Ioi_subset_Ioi (sub_pos.mpr ht.1).le),
        ← Measure.restrict_restrict measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      exact lintegral_congr fun h ↦ by by_cases hh : t - a < h <;> simp [S, hh]
    rw [hL, lintegral_lintegral_swap hm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun h hh ↦ ?_
    rw [← lintegral_const_mul' _ _
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hh)).ne'),
      inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    exact lintegral_congr fun t ↦ by
      by_cases ht : t < a + h
      · simp [S, ht, show t - a < h by linarith, mul_comm]
      · simp [S, ht, show ¬ (t - a < h) by linarith]
  rw [hton, kInterpHalfLeftZeroEnergy_def, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_mono' measurableSet_Ioi fun h hh ↦ ?_
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm (ENNReal.ofReal (h ^ 2))⁻¹ _]
  refine mul_le_mul_left (le_mul_kFuncSqLeftZero (by norm_num) (by simp) fun g w hgw ↦ ?_) _
  have hgm : AEMeasurable (fun t : ℝ ↦ 2 * ‖g t‖ₑ ^ 2)
      (volume.restrict (Ioo a b ∩ Iio (a + h))) :=
    ((((hgw.continuousOn hab).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (show Ioo a b ∩ Iio (a + h) ⊆ Icc a b from
        fun _ ht ↦ Ioo_subset_Icc_self ht.1) le_rfl)).eNorm.pow_const 2).const_mul 2
  have h1 : (∫⁻ t in Ioo a b ∩ Iio (a + h), ‖v₀ t‖ₑ ^ 2) ≤
      (∫⁻ t in Ioo a b ∩ Iio (a + h), 2 * ‖v₀ t - g t‖ₑ ^ 2) +
      (∫⁻ t in Ioo a b ∩ Iio (a + h), 2 * ‖g t‖ₑ ^ 2) := by
    rw [← lintegral_add_right' _ hgm]
    exact lintegral_mono fun t ↦ by
      simpa only [sub_add_cancel] using enorm_add_sq_le (v₀ t - g t) (g t)
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp), ← mul_add]
  refine mul_le_mul_right (add_le_add (lintegral_mono_set inter_subset_left) ?_) 2
  refine (setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Iio)
    (g := fun _ ↦ ENNReal.ofReal h * ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2) fun t ht ↦ ?_).trans ?_
  · have hbd := enorm_sq_bochner_primitive_le hgw ⟨le_rfl, hab.le⟩
      (Ioo_subset_Icc_self ht.1) ht.1.1.le
    rw [show g a = 0 by rw [hgw.2 a ⟨le_rfl, hab.le⟩]; simp, sub_zero] at hbd
    exact hbd.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [mem_Iio.mp ht.2]))
      (lintegral_mono_set fun _ hu ↦ ⟨hu.1, hu.2.trans ht.1.2⟩))
  · rw [setLIntegral_const, mul_assoc, mul_comm (∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2) _, ← mul_assoc,
      sq, ENNReal.ofReal_mul hh.le]
    exact mul_le_mul_left (mul_le_mul_right ((measure_mono
      (show Ioo a b ∩ Iio (a + h) ⊆ Ioo a (a + h) from fun _ ht ↦ ⟨ht.1.1, ht.2⟩)).trans_eq
        (by rw [Real.volume_Ioo, add_sub_cancel_left])) _) _

private lemma slobodeckijHalfEnergy_shift_le_kFuncSq {a b r : ℝ} (hab : a < b) (hr0 : 0 < r)
    {v₀ : ℝ → H} (hv₀_sm : StronglyMeasurable v₀) :
    ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2 ≤ 8 * kFuncSqLeftZero a b r v₀ := by
  refine le_mul_kFuncSqLeftZero (by norm_num) (by simp) fun g w hgw ↦ ?_
  have hg_ae : AEStronglyMeasurable g (volume.restrict (Ioo a b)) :=
    ((hgw.continuousOn hab).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hsub1 : Ioo (a + r) b ⊆ Ioo a b := fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hsub2 : Ioo a (b - r) ⊆ Ioo a b := fun _ ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hmp_r : MeasurePreserving (fun t : ℝ ↦ t - r)
      (volume.restrict (Ioo (a + r) b)) (volume.restrict (Ioo a (b - r))) := by
    simpa only [add_sub_cancel_right] using measurePreserving_sub_right_Ioo (a + r) b r
  have hm1 : AEMeasurable (fun t : ℝ ↦ 4 * ‖v₀ t - g t‖ₑ ^ 2)
      (volume.restrict (Ioo (a + r) b)) := (((hv₀_sm.aestronglyMeasurable.sub
    (hg_ae.mono_measure (Measure.restrict_mono hsub1 le_rfl))).eNorm.pow_const 2).const_mul 4)
  have hm2 : AEMeasurable (fun t : ℝ ↦ 4 * ‖v₀ (t - r) - g (t - r)‖ₑ ^ 2)
      (volume.restrict (Ioo (a + r) b)) :=
    ((((hv₀_sm.comp_measurable (measurable_id.sub measurable_const)).aestronglyMeasurable.sub
      ((hg_ae.mono_measure (Measure.restrict_mono hsub2 le_rfl)).comp_measurePreserving
        hmp_r)).eNorm.pow_const 2).const_mul 4)
  have hm12 : AEMeasurable
      (fun t : ℝ ↦ 4 * ‖v₀ t - g t‖ₑ ^ 2 + 4 * ‖v₀ (t - r) - g (t - r)‖ₑ ^ 2)
      (volume.restrict (Ioo (a + r) b)) := hm1.add hm2
  have hsplit : (∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2) ≤
      (∫⁻ t in Ioo (a + r) b, 4 * ‖v₀ t - g t‖ₑ ^ 2) +
      (∫⁻ t in Ioo (a + r) b, 4 * ‖v₀ (t - r) - g (t - r)‖ₑ ^ 2) +
      (∫⁻ t in Ioo (a + r) b, 2 * ‖g t - g (t - r)‖ₑ ^ 2) := by
    rw [← lintegral_add_left' hm1, ← lintegral_add_left' hm12]
    refine lintegral_mono fun t ↦ ?_
    rw [show v₀ t - v₀ (t - r) =
        ((v₀ t - g t) - (v₀ (t - r) - g (t - r))) + (g t - g (t - r)) by abel]
    exact (enorm_add_sq_le _ _).trans
      ((add_le_add (mul_le_mul_right (enorm_sub_sq_le _ _) 2) le_rfl).trans_eq (by ring))
  have hT1 : (∫⁻ t in Ioo (a + r) b, 4 * ‖v₀ t - g t‖ₑ ^ 2) ≤
      4 * ∫⁻ t in Ioo a b, ‖v₀ t - g t‖ₑ ^ 2 := by
    rw [lintegral_const_mul' _ _ (by simp)]; exact mul_le_mul_right (lintegral_mono_set hsub1) 4
  have hT2 : (∫⁻ t in Ioo (a + r) b, 4 * ‖v₀ (t - r) - g (t - r)‖ₑ ^ 2) ≤
      4 * ∫⁻ t in Ioo a b, ‖v₀ t - g t‖ₑ ^ 2 := by
    rw [lintegral_const_mul' _ _ (by simp), hmp_r.lintegral_comp_emb
        (MeasurableEquiv.subRight r).measurableEmbedding (fun u ↦ ‖v₀ u - g u‖ₑ ^ 2)]
    exact mul_le_mul_right (lintegral_mono_set hsub2) 4
  have hT3 : (∫⁻ t in Ioo (a + r) b, 2 * ‖g t - g (t - r)‖ₑ ^ 2) ≤
      2 * ENNReal.ofReal (r ^ 2) * ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2 := by
    rcases exists_sm_ae_eq hgw.1.aestronglyMeasurable with ⟨w₀, hw₀_sm, hw₀_ae⟩
    have hm_w : Measurable fun p : ℝ × ℝ ↦ ‖w₀ (p.1 - p.2)‖ₑ ^ 2 :=
      (hw₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).eNorm.pow_const 2
    have hw_ae_int : (∫⁻ u in Ioo a b, ‖w₀ u‖ₑ ^ 2) = ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2 :=
      lintegral_congr_ae (hw₀_ae.symm.mono fun _ hu ↦ by dsimp only; rw [hu])
    calc
      _ ≤ ∫⁻ t in Ioo (a + r) b, 2 * ENNReal.ofReal r * ∫⁻ ξ in Ioo 0 r, ‖w₀ (t - ξ)‖ₑ ^ 2 :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
              have hbd := enorm_sq_bochner_primitive_le (s := t - r) (t := t) hgw
                ⟨by linarith [ht.1], by linarith [ht.2]⟩ (Ioo_subset_Icc_self (hsub1 ht))
                (by linarith)
              rw [sub_sub_cancel] at hbd
              have hmp_ξ : MeasurePreserving (fun ξ : ℝ ↦ t - ξ)
                  (volume.restrict (Ioo 0 r)) (volume.restrict (Ioo (t - r) t)) := by
                simpa only [sub_zero] using measurePreserving_sub_left_Ioo t 0 r
              have hw_eq : (∫⁻ u in Ioo (t - r) t, ‖w u‖ₑ ^ 2) =
                  ∫⁻ ξ in Ioo 0 r, ‖w₀ (t - ξ)‖ₑ ^ 2 :=
                (lintegral_congr_ae (hw₀_ae.filter_mono (ae_mono (Measure.restrict_mono
                    (show Ioo (t - r) t ⊆ Ioo a b from
                      fun _ hu ↦ ⟨by linarith [ht.1, hu.1], hu.2.trans ht.2⟩) le_rfl))
                  |>.mono fun _ hu ↦ by rw [hu])).trans
                  (hmp_ξ.lintegral_comp_emb (MeasurableEquiv.subLeft t).measurableEmbedding
                    (fun u ↦ ‖w₀ u‖ₑ ^ 2)).symm
              rw [hw_eq] at hbd; rw [mul_assoc]; exact mul_le_mul_right hbd 2
      _ = 2 * ENNReal.ofReal r * ∫⁻ ξ in Ioo 0 r, ∫⁻ t in Ioo (a + r) b, ‖w₀ (t - ξ)‖ₑ ^ 2 := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),
              lintegral_lintegral_swap hm_w.aemeasurable]
      _ ≤ 2 * ENNReal.ofReal r * ∫⁻ _ in Ioo 0 r, ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2 :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun ξ hξ ↦ by
              rw [(measurePreserving_sub_right_Ioo (a + r) b ξ).lintegral_comp_emb
                  (MeasurableEquiv.subRight ξ).measurableEmbedding (fun u ↦ ‖w₀ u‖ₑ ^ 2),
                ← hw_ae_int]
              exact lintegral_mono_set (show Ioo (a + r - ξ) (b - ξ) ⊆ Ioo a b from
                fun _ hu ↦ ⟨by linarith [hu.1, hξ.2], by linarith [hu.2, hξ.1]⟩)) _
      _ = 2 * ENNReal.ofReal (r ^ 2) * ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2 := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, sq, ENNReal.ofReal_mul hr0.le]; ring
  refine (hsplit.trans (add_le_add (add_le_add hT1 hT2) hT3)).trans ?_
  rw [mul_assoc 2, show ∀ x y : ℝ≥0∞, 4 * x + 4 * x + 2 * y = 8 * x + 2 * y by intro _ _; ring,
    mul_add]
  exact add_le_add le_rfl (mul_le_mul_left (by norm_num) _)

/-- Slobodeckij energy is bounded by `16` times the $(1/2, 2)$ $K$-interpolation energy. -/
theorem slobodeckijHalfEnergy_le_kInterp {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    slobodeckijHalfEnergy a b v ≤ 16 * kInterpHalfLeftZeroEnergy a b v := by
  rcases exists_sm_ae_eq hv with ⟨v₀, hv₀_sm, hv₀_ae⟩
  rw [slobodeckijHalfEnergy_congr_ae hv₀_ae, kInterpHalfLeftZeroEnergy_congr_ae hv₀_ae,
    slobodeckijHalfEnergy_eq_shift hv₀_sm]
  have hmono :
      (∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal (r ^ 2))⁻¹ *
          ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2) ≤
        ∫⁻ r in Ioi (0 : ℝ), 8 * (kFuncSqLeftZero a b r v₀ / ENNReal.ofReal (r ^ 2)) :=
    setLIntegral_mono' measurableSet_Ioi fun r hr ↦ by
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm (ENNReal.ofReal (r ^ 2))⁻¹ _]
      exact mul_le_mul_left (slobodeckijHalfEnergy_shift_le_kFuncSq hab hr hv₀_sm) _
  refine (mul_le_mul_right hmono 2).trans_eq ?_
  rw [lintegral_const_mul' _ _ (by simp), kInterpHalfLeftZeroEnergy_def]; ring

/-- **Lower bound of the $K$-functional equivalence on $H^{1/2}_{0,}(a, b; H)$**:
for any `a < b` and `AEStronglyMeasurable` `v : ℝ → H` on `(a, b)`,
$$|v|_{H^{1/2}(a, b; H)}^2 + \int_a^b \frac{\|v(t)\|^2}{t - a}\,dt
  \le 18 \int_0^\infty \frac{K_2(h, v)^2}{h^2}\,dh$$
with universal constant `18` independent of `b - a` and `H`. -/
theorem h12LeftZeroEnergy_le {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    h12LeftZeroEnergy a b v ≤ 18 * kInterpHalfLeftZeroEnergy a b v := by
  rw [h12LeftZeroEnergy_def]
  exact (add_le_add (slobodeckijHalfEnergy_le_kInterp hab hv)
    (leftHardyEnergy_le_kInterp hab hv)).trans_eq (by ring)

/-- **Upper bound of the $K$-functional equivalence on $H^{1/2}_{,0}(a, b; H)$** (by time
reversal). -/
theorem kInterpHalfRightZeroEnergy_le [CompleteSpace H] {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    kInterpHalfRightZeroEnergy a b v ≤ 2 * h12RightZeroEnergy a b v := by
  simpa only [kInterpHalfLeftZeroEnergy_timeReverse, h12LeftZeroEnergy_timeReverse] using
    kInterpHalfLeftZeroEnergy_le hab (v := fun t ↦ v (a + b - t))
      (hv.comp_measurePreserving (measurePreserving_timeReverse a b))

/-- **Lower bound of the $K$-functional equivalence on $H^{1/2}_{,0}(a, b; H)$** (by time
reversal). -/
theorem h12RightZeroEnergy_le {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    h12RightZeroEnergy a b v ≤ 18 * kInterpHalfRightZeroEnergy a b v := by
  simpa only [kInterpHalfLeftZeroEnergy_timeReverse, h12LeftZeroEnergy_timeReverse] using
    h12LeftZeroEnergy_le hab (v := fun t ↦ v (a + b - t))
      (hv.comp_measurePreserving (measurePreserving_timeReverse a b))

end KFunctional

/-! ### 1D Carstensen–Faermann localization on graded interval partitions -/

section Localization

variable {H : Type*} [NormedAddCommGroup H]

private lemma slobodeckij_pair_le {A B : Set ℝ} {v₀ : ℝ → H} (hv₀ : StronglyMeasurable v₀) :
    (∫⁻ t in A, ∫⁻ s in B, ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) ≤
      2 * (∫⁻ t in A, ∫⁻ s in B, ‖v₀ t‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) +
      2 * (∫⁻ t in B, ∫⁻ s in A, ‖v₀ t‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) := by
  have hmG : Measurable fun p : ℝ × ℝ ↦ ‖v₀ p.1‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2) :=
    ((hv₀.comp_measurable measurable_fst).eNorm.pow_const 2).div
      (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal)
  have h1 : (∫⁻ t in A, ∫⁻ s in B, ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) ≤
      (∫⁻ t in A, ∫⁻ s in B, 2 * (‖v₀ t‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))) +
      (∫⁻ t in A, ∫⁻ s in B, 2 * (‖v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((s - t) ^ 2))) := by
    refine (lintegral_mono fun t ↦ ?_).trans_eq
      (lintegral_add_left (hmG.const_mul 2).lintegral_prod_right' _)
    have hm_t : Measurable fun s : ℝ ↦ 2 * (‖v₀ t‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) :=
      (measurable_const.div
        (((measurable_const.sub measurable_id).pow_const 2).ennreal_ofReal)).const_mul 2
    refine (lintegral_mono fun s ↦ ?_).trans_eq (lintegral_add_left hm_t _)
    rw [show (s - t) ^ 2 = (t - s) ^ 2 by ring, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ← mul_assoc, ← mul_assoc, ← add_mul]
    exact mul_le_mul_left (enorm_sub_sq_le (v₀ t) (v₀ s)) _
  refine h1.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · rw [← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_congr fun _ ↦ lintegral_const_mul' _ _ (by simp)
  · symm; rw [lintegral_lintegral_swap hmG.aemeasurable, ← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_congr fun _ ↦ (lintegral_const_mul' _ _ (by simp)).symm

/-- **1D Carstensen–Faermann localization on graded interval partitions**:
for any finite partition of `(a, b)` into disjoint open intervals `(l j, r j)` covering `(a, b)`
a.e., with grading constant `C_g > 0` and symmetric patch relation `adj` separating non-adjacent
intervals by at least `C_g⁻¹ * (r j - l j)`,
$$|v|_{H^{1/2}(a, b; H)}^2
  \le \sum_j \int_{I_j} \int_{\bigcup_{k \in \mathrm{adj}(j)} I_k}
      \frac{\|v(t) - v(s)\|^2}{(t - s)^2}\,ds\,dt
    + 8 C_g \sum_j (r_j - l_j)^{-1} \int_{I_j} \|v(t)\|^2\,dt.$$ -/
theorem slobodeckijHalfEnergy_le_localized {ι : Type*} [Fintype ι] {a b C_g : ℝ} (hCg : 0 < C_g)
    {l r : ι → ℝ} (hlr : ∀ j, l j < r j) (hsub : ∀ j, Ioo (l j) (r j) ⊆ Ioo a b)
    (hdisj : Pairwise fun j k ↦ Disjoint (Ioo (l j) (r j)) (Ioo (l k) (r k)))
    (hcover : volume (Ioo a b \ ⋃ j, Ioo (l j) (r j)) = 0)
    {adj : ι → ι → Prop} (hadj_symm : ∀ j k, adj j k → adj k j)
    (hsep : ∀ j k, ¬ adj j k →
      ∀ t ∈ Ioo (l j) (r j), ∀ s ∈ Ioo (l k) (r k), C_g⁻¹ * (r j - l j) ≤ |t - s|)
    {v : ℝ → H} (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    slobodeckijHalfEnergy a b v ≤
      (∑ j : ι, ∫⁻ t in Ioo (l j) (r j), ∫⁻ s in ⋃ k ∈ {k | adj j k}, Ioo (l k) (r k),
          ‖v t - v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) +
      ENNReal.ofReal (8 * C_g) *
        ∑ j : ι, ENNReal.ofReal (r j - l j)⁻¹ * ∫⁻ t in Ioo (l j) (r j), ‖v t‖ₑ ^ 2 := by
  classical
  rcases exists_sm_ae_eq hv with ⟨v₀, hv₀_sm, hv₀_ae⟩
  let I : ι → Set ℝ := fun j ↦ Ioo (l j) (r j)
  have hae_sub (j : ι) : v =ᵐ[volume.restrict (I j)] v₀ :=
    hv₀_ae.filter_mono (ae_mono (Measure.restrict_mono (hsub j) le_rfl))
  have hae_u (j : ι) : v =ᵐ[volume.restrict (⋃ k ∈ {k | adj j k}, I k)] v₀ :=
    hv₀_ae.filter_mono (ae_mono (Measure.restrict_mono (iUnion₂_subset fun k _ ↦ hsub k) le_rfl))
  rw [slobodeckijHalfEnergy_congr_ae hv₀_ae]
  simp_rw [show ∀ j, Ioo (l j) (r j) = I j from fun _ ↦ rfl,
    show ∀ j, (∫⁻ t in I j, ∫⁻ s in ⋃ k ∈ {k | adj j k}, I k,
        ‖v t - v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) =
      ∫⁻ t in I j, ∫⁻ s in ⋃ k ∈ {k | adj j k}, I k,
        ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) from fun j ↦
      lintegral_congr_ae ((hae_sub j).mono fun _ ht ↦
        lintegral_congr_ae ((hae_u j).mono fun _ hs ↦ by dsimp only; rw [ht, hs])),
    show ∀ j, ∫⁻ t in I j, ‖v t‖ₑ ^ 2 = ∫⁻ t in I j, ‖v₀ t‖ₑ ^ 2 from
      fun j ↦ lintegral_congr_ae ((hae_sub j).mono fun _ ht ↦ by dsimp only; rw [ht])]
  have hmK := measurable_slobodeckijKernel hv₀_sm
  have hmG : Measurable fun p : ℝ × ℝ ↦ ‖v₀ p.1‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2) :=
    ((hv₀_sm.comp_measurable measurable_fst).eNorm.pow_const 2).div
      (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal)
  have hsplit_all : slobodeckijHalfEnergy a b v₀ =
      ∑ j : ι, ∑ k : ι, ∫⁻ t in I j, ∫⁻ s in I k,
        ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) := by
    have hcov_ae : (Ioo a b : Set ℝ) =ᵐ[volume] ⋃ j : ι, I j :=
      ae_eq_set.mpr ⟨hcover, by rw [Set.sdiff_eq_empty.mpr (iUnion_subset hsub), measure_empty]⟩
    rw [slobodeckijHalfEnergy_def, Measure.restrict_congr_set hcov_ae,
      lintegral_iUnion (s := I) (fun _ ↦ measurableSet_Ioo) hdisj, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [lintegral_iUnion (s := I) (fun _ ↦ measurableSet_Ioo) hdisj, tsum_fintype]
    exact lintegral_finsetSum Finset.univ fun _ _ ↦ hmK.lintegral_prod_right'
  have hpart (j : ι) :
      (∑ k : ι, ∫⁻ t in I j, ∫⁻ s in I k, ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) =
        (∫⁻ t in I j, ∫⁻ s in ⋃ k ∈ {k | adj j k}, I k,
            ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) +
        ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ adj j k),
          ∫⁻ t in I j, ∫⁻ s in I k, ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (adj j)]
    congr 1; rw [← lintegral_finsetSum _ fun _ _ ↦ hmK.lintegral_prod_right']
    refine lintegral_congr fun _ ↦ ?_
    rw [show (⋃ k ∈ {k | adj j k}, I k) = ⋃ k ∈ Finset.univ.filter (adj j), I k by ext s; simp,
      lintegral_biUnion_finset (fun _ _ _ _ hne ↦ hdisj hne) (fun _ _ ↦ measurableSet_Ioo)]
  rw [hsplit_all]; simp_rw [hpart, Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  let F : ι → ι → ℝ≥0∞ :=
    fun j k ↦ ∫⁻ t in I j, ∫⁻ s in I k, ‖v₀ t‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)
  have hsym_sum : (∑ j : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ adj j k), F k j) =
      ∑ j : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ adj j k), F j k := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [show ¬ adj j k ↔ ¬ adj k j from
      ⟨fun h h' ↦ h (hadj_symm k j h'), fun h h' ↦ h (hadj_symm j k h')⟩]
  have hfar_one : (∑ j : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ adj j k), F j k) ≤
      ENNReal.ofReal (2 * C_g) *
        ∑ j : ι, ENNReal.ofReal (r j - l j)⁻¹ * ∫⁻ t in I j, ‖v₀ t‖ₑ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hδ : 0 < C_g⁻¹ * (r j - l j) := mul_pos (inv_pos.mpr hCg) (sub_pos.mpr (hlr j))
    rw [← lintegral_finsetSum _ fun _ _ ↦ hmG.lintegral_prod_right', ← mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    rw [← lintegral_biUnion_finset (fun _ _ _ _ hne ↦ hdisj hne) (fun _ _ ↦ measurableSet_Ioo)]
    have hsub_tail : (⋃ k ∈ Finset.univ.filter (fun k ↦ ¬ adj j k), I k) ⊆
        Iic (t - C_g⁻¹ * (r j - l j)) ∪ Ici (t + C_g⁻¹ * (r j - l j)) :=
      iUnion₂_subset fun k hk s hs ↦ by
        have hdist := hsep j k (Finset.mem_filter.mp hk).2 t ht s hs
        rcases le_or_gt s t with hst | hts
        · left; rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hdist; exact mem_Iic.mpr (by linarith)
        · right; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hts)] at hdist
          exact mem_Ici.mpr (by linarith)
    refine ((by simp_rw [div_eq_mul_inv]; exact lintegral_mono_set hsub_tail :
        _ ≤ ∫⁻ s in Iic (t - C_g⁻¹ * (r j - l j)) ∪ Ici (t + C_g⁻¹ * (r j - l j)),
          ‖v₀ t‖ₑ ^ 2 * (ENNReal.ofReal ((t - s) ^ 2))⁻¹).trans_eq ?_)
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
      setLIntegral_compl_Ioo_inv_sq hδ, ← ENNReal.ofReal_inv_of_pos hδ,
      show (C_g⁻¹ * (r j - l j))⁻¹ = C_g * (r j - l j)⁻¹ by field_simp,
      ENNReal.ofReal_mul hCg.le, ENNReal.ofReal_mul two_pos.le,
      show ENNReal.ofReal 2 = 2 by simp]; ring
  calc
    (∑ j : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ adj j k),
        ∫⁻ t in I j, ∫⁻ s in I k, ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))
        ≤ ∑ j : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ adj j k), (2 * F j k + 2 * F k j) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ slobodeckij_pair_le hv₀_sm
    _ = 4 * ∑ j : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ adj j k), F j k := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hsym_sum]; ring
    _ ≤ ENNReal.ofReal (8 * C_g) *
          ∑ j : ι, ENNReal.ofReal (r j - l j)⁻¹ * ∫⁻ t in I j, ‖v₀ t‖ₑ ^ 2 := by
          refine (mul_le_mul_right hfar_one 4).trans_eq ?_
          rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
            ← ENNReal.ofReal_mul (by norm_num), show 4 * (2 * C_g) = 8 * C_g by ring]

/-- **Carstensen–Faermann 1D localization on graded contiguous partitions**:
for a strictly increasing grid `x : Fin (n + 1) → ℝ` from `a` to `b` with neighbor grading
`C_g⁻¹ * |I_j| ≤ |I_k|` whenever `|j - k| = 1`, separation holds automatically for the
vertex-sharing adjacency `((j : ℤ) - k).natAbs ≤ 1`. -/
theorem slobodeckijHalfEnergy_le_localized_graded {n : ℕ} {a b C_g : ℝ} (hCg : 0 < C_g)
    {x : Fin (n + 1) → ℝ} (hmono : StrictMono x) (hx0 : x 0 = a) (hxn : x (Fin.last n) = b)
    (hgrade : ∀ j k : Fin n, ((j.val : ℤ) - k.val).natAbs = 1 →
      C_g⁻¹ * (x j.succ - x j.castSucc) ≤ x k.succ - x k.castSucc)
    {v : ℝ → H} (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    slobodeckijHalfEnergy a b v ≤
      (∑ j : Fin n, ∫⁻ t in Ioo (x j.castSucc) (x j.succ),
          ∫⁻ s in ⋃ k ∈ {k : Fin n | ((j.val : ℤ) - k.val).natAbs ≤ 1},
              Ioo (x k.castSucc) (x k.succ),
            ‖v t - v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) +
      ENNReal.ofReal (8 * C_g) *
        ∑ j : Fin n, ENNReal.ofReal (x j.succ - x j.castSucc)⁻¹ *
          ∫⁻ t in Ioo (x j.castSucc) (x j.succ), ‖v t‖ₑ ^ 2 := by
  refine slobodeckijHalfEnergy_le_localized hCg (l := fun j : Fin n ↦ x j.castSucc)
    (r := fun j : Fin n ↦ x j.succ) (adj := fun j k : Fin n ↦ ((j.val : ℤ) - k.val).natAbs ≤ 1)
    (fun j ↦ hmono j.castSucc_lt_succ)
    (fun j _ ht ↦ ⟨by rw [← hx0]; exact (hmono.monotone (Fin.zero_le _)).trans_lt ht.1,
      by rw [← hxn]; exact ht.2.trans_le (hmono.monotone (Fin.le_last _))⟩)
    (fun j k hjk ↦ Set.disjoint_left.mpr fun t htj htk ↦ by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · linarith [htj.2, htk.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · linarith [htk.2, htj.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)])
    ?_ (fun _ _ h ↦ by rwa [← Int.natAbs_neg, neg_sub]) ?_ hv
  · refine measure_mono_null (t := Set.range x) ?_ ((Set.countable_range x).measure_zero volume)
    intro t ⟨ht_ioo, ht_not⟩; by_contra hnot_ran
    have hex : ∃ m : ℕ, ∃ hm : m < n + 1, t < x ⟨m, hm⟩ :=
      ⟨n, Nat.lt_succ_self n, by simpa only [Fin.last] using (hxn ▸ ht_ioo.2)⟩
    classical
    let k := Nat.find hex; rcases Nat.find_spec hex with ⟨hk_lt, ht_lt⟩
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0
      have : t < a := by rw [← hx0]; convert ht_lt using 2; exact Fin.ext (Nat.le_zero.mp h0).symm
      linarith [ht_ioo.1]
    let j : Fin n := ⟨k - 1, by omega⟩
    exact ht_not (mem_iUnion.mpr ⟨j, lt_of_le_of_ne
      (not_lt.mp fun hlt ↦ Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hlt⟩)
      (fun h ↦ hnot_ran ⟨j.castSucc, h⟩), by
      rwa [show x j.succ = x ⟨k, hk_lt⟩ from congrArg x (Fin.ext (by simp [j]; omega))]⟩)
  · intro j k hnot t ht s hs
    rcases lt_or_gt_of_ne (show j.val ≠ k.val by omega) with hlt | hgt
    · let m : Fin n := ⟨j.val + 1, by omega⟩
      have h1 : x j.succ = x m.castSucc := congrArg x (Fin.ext (by simp [m]))
      have h2 : x m.succ ≤ x k.castSucc := hmono.monotone (Fin.le_iff_val_le_val.mpr (by
        simp only [Fin.val_succ, Fin.val_castSucc, m]; omega))
      rw [abs_sub_comm, abs_of_pos (by linarith [ht.2, hs.1, h1, h2, hmono m.castSucc_lt_succ])]
      linarith [ht.2, hs.1, h1, h2, hgrade j m (by simp only [m]; omega)]
    · let m : Fin n := ⟨j.val - 1, by omega⟩
      have h1 : x m.succ = x j.castSucc := congrArg x (Fin.ext (by simp [m]; omega))
      have h2 : x k.succ ≤ x m.castSucc := hmono.monotone (Fin.le_iff_val_le_val.mpr (by
        simp only [Fin.val_succ, Fin.val_castSucc, m]; omega))
      rw [abs_of_pos (by linarith [ht.1, hs.2, h1, h2, hmono m.castSucc_lt_succ])]
      linarith [ht.1, hs.2, h1, h2, hgrade j m (by simp only [m]; omega)]

/-- **Left Hardy tail localization**: on `(l, r)` separated from `a` by `a + C_g⁻¹ * (r - l) ≤ l`,
the left Hardy energy is bounded by `C_g * (r - l)⁻¹` times the `L²` energy. -/
theorem leftHardyEnergy_interval_le {a l r C_g : ℝ} (hCg : 0 < C_g) (hlr : l < r)
    (hsep : a + C_g⁻¹ * (r - l) ≤ l) (v : ℝ → H) :
    ∫⁻ t in Ioo l r, ‖v t‖ₑ ^ 2 / ENNReal.ofReal (t - a) ≤
      ENNReal.ofReal C_g * ENNReal.ofReal (r - l)⁻¹ * ∫⁻ t in Ioo l r, ‖v t‖ₑ ^ 2 := by
  have hδ : 0 < C_g⁻¹ * (r - l) := mul_pos (inv_pos.mpr hCg) (sub_pos.mpr hlr)
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  rw [div_eq_mul_inv, mul_comm]; refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_mul hCg.le, show C_g * (r - l)⁻¹ = (C_g⁻¹ * (r - l))⁻¹ by field_simp,
    ENNReal.ofReal_inv_of_pos hδ]
  exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith [ht.1]))

/-- **Right Hardy tail localization**: on `(l, r)` separated from `b` by `r + C_g⁻¹ * (r - l) ≤ b`,
the right Hardy energy is bounded by `C_g * (r - l)⁻¹` times the `L²` energy. -/
theorem rightHardyEnergy_interval_le {b l r C_g : ℝ} (hCg : 0 < C_g) (hlr : l < r)
    (hsep : r + C_g⁻¹ * (r - l) ≤ b) (v : ℝ → H) :
    ∫⁻ t in Ioo l r, ‖v t‖ₑ ^ 2 / ENNReal.ofReal (b - t) ≤
      ENNReal.ofReal C_g * ENNReal.ofReal (r - l)⁻¹ * ∫⁻ t in Ioo l r, ‖v t‖ₑ ^ 2 := by
  have h := leftHardyEnergy_interval_le (a := -b) (l := -r) (r := -l) hCg (by linarith)
    (by linarith) (fun t ↦ v (-t))
  have hmp : MeasurePreserving (fun t : ℝ ↦ -t)
      (volume.restrict (Ioo (-r) (-l))) (volume.restrict (Ioo l r)) := by
    simpa only [zero_sub, neg_neg] using measurePreserving_sub_left_Ioo 0 (-r) (-l)
  have hemb := (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [show -l - -r = r - l by ring] at h
  simp_rw [show ∀ t : ℝ, t - -b = b - (-t) from fun _ ↦ by ring] at h
  simpa only [hmp.lintegral_comp_emb hemb (fun u ↦ ‖v u‖ₑ ^ 2 / ENNReal.ofReal (b - u)),
    hmp.lintegral_comp_emb hemb (fun u ↦ ‖v u‖ₑ ^ 2)] using h

end Localization

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Positive witness: `id : ℝ → ℝ` belongs to `H^1_{0,}(0, 1; ℝ)` with derivative `1`. -/
theorem hasBochnerH1LeftZero_id_Ioo_zero_one :
    HasBochnerH1LeftZero (0 : ℝ) 1 (id : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) := by
  have := isFiniteMeasure_Ioo (0 : ℝ) 1; exact ⟨memLp_const 1, fun t _ ↦ by simp⟩

/-- Positive witness: `id : ℝ → ℝ` on `(0, 1)` has exact `h12LeftZeroEnergy` equal to `3 / 2`. -/
theorem h12LeftZeroEnergy_id_Ioo_zero_one :
    h12LeftZeroEnergy (0 : ℝ) 1 (id : ℝ → ℝ) = 1 + ENNReal.ofReal (1 / 2) := by
  rw [h12LeftZeroEnergy_def]; congr 1
  · rw [slobodeckijHalfEnergy_def]
    have hinner (t : ℝ) :
        (∫⁻ s in Ioo (0 : ℝ) 1, ‖t - s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) = 1 := by
      rw [lintegral_congr_ae (by
            filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))]
              with s hs
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
              ENNReal.div_self (ENNReal.ofReal_pos.mpr
                (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hs)))).ne' ENNReal.ofReal_ne_top]),
        setLIntegral_one, Real.volume_Ioo]; simp
    simp_rw [id_eq, hinner, setLIntegral_one, Real.volume_Ioo]; simp
  · rw [leftHardyEnergy_def, setLIntegral_congr_fun measurableSet_Ioo
        (g := fun t ↦ ENNReal.ofReal (id t)) fun t ht ↦ by
          dsimp only; rw [id_eq, sub_zero, Real.eNorm_eq_ofReal ht.1.le, sq,
            ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr ht.1).ne' ENNReal.ofReal_ne_top],
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (continuous_id.intervalIntegrable (0 : ℝ) 1))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦ ht.1.le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [id_eq]; rw [integral_id]; norm_num

/-- Positive witness: `id : ℝ → ℝ` on `(0, 1)` has finite `kInterpHalfLeftZeroEnergy`. -/
theorem kInterpHalfLeftZeroEnergy_id_ne_top :
    kInterpHalfLeftZeroEnergy (0 : ℝ) 1 (id : ℝ → ℝ) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_
    (kInterpHalfLeftZeroEnergy_le zero_lt_one continuous_id.aestronglyMeasurable)
  rw [h12LeftZeroEnergy_id_Ioo_zero_one]
  exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.ofReal_ne_top⟩)

/-- Sharpness witness: the constant function `1` on `(0, 1)` has infinite `leftHardyEnergy`. -/
theorem leftHardyEnergy_const_one_Ioo_zero_one :
    leftHardyEnergy (0 : ℝ) 1 (fun _ : ℝ ↦ (1 : ℝ)) = ⊤ := by
  rw [leftHardyEnergy_def, eq_top_iff]; refine le_of_forall_lt fun c hc ↦ ?_
  lift c to ℝ≥0 using hc.ne
  let ε : ℝ := Real.exp (-((c : ℝ) + 1))
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := by rw [Real.exp_lt_one_iff]; linarith [NNReal.coe_nonneg c]
  have hle : ENNReal.ofReal ((c : ℝ) + 1) ≤
      ∫⁻ t in Ioo (0 : ℝ) 1, ‖(1 : ℝ)‖ₑ ^ 2 / ENNReal.ofReal (t - 0) := by
    refine le_trans ?_
      (lintegral_mono_set (show Ioo ε 1 ⊆ Ioo 0 1 from fun _ ht ↦ ⟨hε0.trans ht.1, ht.2⟩))
    have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioo ε 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hε1.le).mp
        (intervalIntegral.intervalIntegrable_inv (fun _ ht ↦ (hε0.trans_le (by
          rw [uIcc_of_le hε1.le] at ht; exact ht.1)).ne') continuousOn_id)
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun t ↦ ENNReal.ofReal t⁻¹) fun _ ht ↦ by
          dsimp only
          rw [eNorm_one, one_pow, sub_zero, one_div, ENNReal.ofReal_inv_of_pos (hε0.trans ht.1)],
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦ inv_nonneg.mpr (hε0.trans ht.1).le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε1.le,
      integral_inv_of_pos hε0 zero_lt_one, Real.log_div one_ne_zero hε0.ne', Real.log_one,
      zero_sub, Real.log_exp, neg_neg]
  exact (by rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff
    (by positivity)).mpr (by linarith) : (c : ℝ≥0∞) < ENNReal.ofReal ((c : ℝ) + 1)).trans_le hle

/-- Sharpness witness: the constant function `1` on `(0, 1)` satisfies `MemSlobodeckijHalf` yet has
infinite `kInterpHalfLeftZeroEnergy` (hence fails to lie in `H^{1/2}_{0,}(0, 1; ℝ)`). -/
theorem kInterpHalfLeftZeroEnergy_const_one_Ioo_zero_one :
    MemSlobodeckijHalf (0 : ℝ) 1 (fun _ : ℝ ↦ (1 : ℝ)) ∧
      kInterpHalfLeftZeroEnergy (0 : ℝ) 1 (fun _ : ℝ ↦ (1 : ℝ)) = ⊤ := by
  have := isFiniteMeasure_Ioo (0 : ℝ) 1
  refine ⟨(memSlobodeckijHalf_iff _ _ _).mpr ⟨memLp_const 1, by simp⟩, ?_⟩
  have h1 := h12LeftZeroEnergy_le zero_lt_one
    (aestronglyMeasurable_const (b := (1 : ℝ)) (μ := volume.restrict (Ioo (0 : ℝ) 1)))
  rw [h12LeftZeroEnergy_def, slobodeckijHalfEnergy_const, zero_add,
    leftHardyEnergy_const_one_Ioo_zero_one, top_le_iff] at h1
  by_contra hne; exact ENNReal.mul_ne_top (by simp) hne h1

/-- Negative witness for `HasBochnerH1LeftZero`: the constant function `1` on `(0, 1)` admits no
`H¹_{0,}` derivative. -/
theorem not_hasBochnerH1LeftZero_const_one (w : ℝ → ℝ) :
    ¬ HasBochnerH1LeftZero (0 : ℝ) 1 (fun _ : ℝ ↦ (1 : ℝ)) w := fun h ↦ by
  have h0 := h.2 0 ⟨le_rfl, zero_le_one⟩; simp at h0

end Witnesses

end MeasureTheory
