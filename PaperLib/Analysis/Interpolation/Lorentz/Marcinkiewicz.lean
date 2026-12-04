module

public import PaperLib.Analysis.Interpolation.Lorentz.Rearrangement
public import PaperLib.Analysis.Interpolation.RestrictedWeakType.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import PaperLib.MeasureTheory.Function.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Hardy Integral Inequalities and Marcinkiewicz Interpolation on Lorentz Spaces

This module develops Hardy's weighted integral inequalities on `(0, ∞)`, bridges the Calderón
maximal Lorentz norm `eMaximalLorentzNorm` into `MeasureTheory.Lorentz`, defines quasi-linear,
weak-type, and restricted weak-type operators, and proves the full off-diagonal Lorentz-scale
Marcinkiewicz interpolation theorem together with strong `L^p → L^q` interpolation and Lorentz-space
boundedness of the Hardy–Littlewood maximal operator.

All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.Lorentz.hardy_lintegral_Ioi_le`, `hardy_conj_lintegral_Ioi_le`,
  `hardy_iSup_Ioi_le`, `hardy_conj_iSup_Ioi_le`.
* `MeasureTheory.Lorentz.eMaximalLorentzNorm`, `eMaximalLorentzNorm_add_le`,
  `eLorentzNorm_le_eMaximalLorentzNorm`, `eMaximalLorentzNorm_le_const_mul_eLorentzNorm`.
* `MeasureTheory.Lorentz.IsQuasilinear`, `IsWeakType`, `IsRestrictedWeakType`,
  `IsWeakType.isRestrictedWeakType`, `isRestrictedWeakType_iff_hasRestrictedWeakType`.
* `MeasureTheory.Lorentz.marcinkiewicz_lorentz_interpolation`,
  `marcinkiewicz_lorentz_interpolation_diagonal`, `marcinkiewicz_lp_interpolation`,
  `eLorentzNorm_maximalFunction_le`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Lorentz

/-! ### 1. Hardy's Integral Inequalities on `(0, ∞)` -/

section Hardy

private lemma measurable_ofReal_rpow (c : ℝ) : Measurable fun u : ℝ ↦ ENNReal.ofReal (u ^ c) :=
  ENNReal.measurable_ofReal.comp (measurable_id.pow_const c)

private lemma setLIntegral_Ioo_eq_of_pos (g : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioo (0 : ℝ) t, g s = ENNReal.ofReal t * ∫⁻ u in Ioo (0 : ℝ) 1, g (u * t) := by
  have hsub := TauCeti.setLIntegral_comp_mul_left_mul_rpow g ht
    (T := Ioo (0 : ℝ) 1) (S := Ioo (0 : ℝ) t) measurableSet_Ioo
    (fun s ↦ ⟨fun ⟨h0, h1⟩ ↦ ⟨mul_pos ht h0, by nlinarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨pos_of_mul_pos_right h0 ht.le, by nlinarith⟩⟩) (fun _ hs ↦ hs.1.le) 0
  simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_add, Real.rpow_neg_one,
    ENNReal.ofReal_inv_of_pos ht] at hsub
  rw [setLIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ show g (t * s) = g (s * t) by
    rw [mul_comm])] at hsub
  rw [hsub, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top,
    one_mul]

private lemma setLIntegral_Ioi_mul_inv_eq_of_pos (g : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioi t, g s * (ENNReal.ofReal s)⁻¹ =
      ∫⁻ u in Ioi (1 : ℝ), g (u * t) * (ENNReal.ofReal u)⁻¹ := by
  have hsub := TauCeti.setLIntegral_comp_mul_left_mul_rpow g ht
    (T := Ioi (1 : ℝ)) (S := Ioi t) measurableSet_Ioi
    (fun s ↦ ⟨fun hs ↦ by change 1 < s at hs; change t < t * s; nlinarith,
      fun hs ↦ by change t < t * s at hs; change 1 < s; nlinarith⟩)
    (fun _ hs ↦ zero_le_one.trans hs.le) (-1)
  have hL : ∫⁻ s in Ioi (1 : ℝ), g (t * s) * ENNReal.ofReal (s ^ (-1 : ℝ)) =
      ∫⁻ u in Ioi (1 : ℝ), g (u * t) * (ENNReal.ofReal u)⁻¹ :=
    setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hs), mul_comm t s]
  have hR : ∫⁻ s in Ioi t, g s * ENNReal.ofReal (s ^ (-1 : ℝ)) =
      ∫⁻ s in Ioi t, g s * (ENNReal.ofReal s)⁻¹ :=
    setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos (ht.trans hu)]
  rw [hL, hR] at hsub; simpa using hsub.symm

private lemma hardy_lintegral_Ioi_le_measurable {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t ^ (-r) * ∫⁻ s in Ioo (0 : ℝ) t, g s) ^ q *
        (ENNReal.ofReal t)⁻¹) ^ (1 / q) ≤
      ENNReal.ofReal r⁻¹ * (∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t ^ (1 - r) * g t) ^ q * (ENNReal.ofReal t)⁻¹) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let F : ℝ → ℝ → ℝ≥0∞ := fun t u ↦ ENNReal.ofReal t ^ (1 - r) * g (u * t)
  have hF_meas : Measurable (Function.uncurry F) :=
    ((ENNReal.measurable_ofReal.comp measurable_fst).pow_const _).mul
      (hg.comp (measurable_snd.mul measurable_fst))
  have hlhs : ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t ^ (-r) * ∫⁻ s in Ioo (0 : ℝ) t, g s) ^ q *
        (ENNReal.ofReal t)⁻¹ = ∫⁻ t, (∫⁻ u in Ioo (0 : ℝ) 1, F t u) ^ q ∂TauCeti.multHaar := by
    rw [lintegral_multHaar_eq (fun t ↦ (∫⁻ u in Ioo (0 : ℝ) 1, F t u) ^ q)
      ((hF_meas.lintegral_prod_right').pow_const q)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hpow : ENNReal.ofReal t ^ (-r) * ENNReal.ofReal t = ENNReal.ofReal t ^ (1 - r) := by
      have h1 : ENNReal.ofReal t ^ (-r) * ENNReal.ofReal t =
          ENNReal.ofReal t ^ (-r) * ENNReal.ofReal t ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
      rw [h1, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top,
        show -r + 1 = 1 - r by ring]
    rw [setLIntegral_Ioo_eq_of_pos g ht, ← mul_assoc, hpow,
      ← lintegral_const_mul _ (f := fun u ↦ g (u * t)) (hg.comp (measurable_id.mul_const t))]
  rw [hlhs]
  set I := ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t ^ (1 - r) * g t) ^ q * (ENNReal.ofReal t)⁻¹
  refine (TauCeti.lintegral_Lp_lintegral_le (μ := TauCeti.multHaar)
    (ν := volume.restrict (Ioo (0 : ℝ) 1)) hF_meas.aemeasurable hq).trans ?_
  have heval : ∀ u ∈ Ioo (0 : ℝ) 1,
      (∫⁻ t, F t u ^ q ∂TauCeti.multHaar) ^ (1 / q) = ENNReal.ofReal (u ^ (r - 1)) * I ^ (1 / q) :=
    fun u hu ↦ by
      have hu0 : 0 < u := hu.1
      have hu_ne0 : ENNReal.ofReal u ≠ 0 := (ENNReal.ofReal_pos.2 hu0).ne'
      rw [lintegral_multHaar_eq (fun t ↦ F t u ^ q) (((ENNReal.measurable_ofReal.pow_const _).mul
        (hg.comp (measurable_const.mul measurable_id))).pow_const q)]
      have hcongr : ∀ t ∈ Ioi (0 : ℝ), F t u ^ q * (ENNReal.ofReal t)⁻¹ =
          ENNReal.ofReal u ^ ((r - 1) * q) *
            ((ENNReal.ofReal (u * t) ^ (1 - r) * g (u * t)) ^ q * (ENNReal.ofReal t)⁻¹) := by
        intro t _
        have hpow : ENNReal.ofReal t ^ (1 - r) =
            ENNReal.ofReal u ^ (r - 1) * ENNReal.ofReal (u * t) ^ (1 - r) := by
          rw [ENNReal.ofReal_mul hu0.le,
            ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ← mul_assoc, ← ENNReal.rpow_add _ _ hu_ne0 ENNReal.ofReal_ne_top]; simp
        dsimp only [F]
        rw [hpow, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, mul_assoc]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hu_ne0 ENNReal.ofReal_ne_top),
        setLIntegral_Ioi_comp_mul_left_mul_inv (fun v ↦ (ENNReal.ofReal v ^ (1 - r) * g v) ^ q) hu0,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show (r - 1) * q * (1 / q) = r - 1 by field_simp [hq0.ne'],
        ENNReal.ofReal_rpow_of_pos hu0]
  rw [setLIntegral_congr_fun measurableSet_Ioo heval,
    lintegral_mul_const _ (measurable_ofReal_rpow (r - 1)),
    TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) zero_le_one]
  simp [sub_add_cancel, Real.one_rpow, one_div]

/-- **Forward weighted Hardy integral inequality on `(0, ∞)`** for `1 ≤ q < ∞` and `r > 0`. -/
theorem hardy_lintegral_Ioi_le {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    {q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t ^ (-r) * ∫⁻ s in Ioo (0 : ℝ) t, g s) ^ q *
          (ENNReal.ofReal t)⁻¹) ^ (1 / q) ≤
      ENNReal.ofReal r⁻¹ *
        (∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t ^ (1 - r) * g t) ^ q * (ENNReal.ofReal t)⁻¹) ^ (1 / q) := by
  have hEq := hg.ae_eq_mk
  rw [setLIntegral_congr_fun (g := fun t ↦ (ENNReal.ofReal t ^ (-r) *
        ∫⁻ s in Ioo (0 : ℝ) t, hg.mk g s) ^ q * (ENNReal.ofReal t)⁻¹) measurableSet_Ioi
      fun t _ ↦ by
        rw [lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hEq)],
    lintegral_congr_ae (f := fun t ↦ (ENNReal.ofReal t ^ (1 - r) * g t) ^ q * (ENNReal.ofReal t)⁻¹)
      (g := fun t ↦ (ENNReal.ofReal t ^ (1 - r) * hg.mk g t) ^ q * (ENNReal.ofReal t)⁻¹)
      (hEq.mono fun _ ht ↦ by dsimp only; rw [ht])]
  exact hardy_lintegral_Ioi_le_measurable hg.measurable_mk hq hr

private lemma hardy_conj_lintegral_Ioi_le_measurable {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t ^ r * ∫⁻ s in Ioi t, g s * (ENNReal.ofReal s)⁻¹) ^ q *
        (ENNReal.ofReal t)⁻¹) ^ (1 / q) ≤
      ENNReal.ofReal r⁻¹ * (∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t ^ r * g t) ^ q * (ENNReal.ofReal t)⁻¹) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let F : ℝ → ℝ → ℝ≥0∞ := fun t u ↦ ENNReal.ofReal t ^ r * (g (u * t) * (ENNReal.ofReal u)⁻¹)
  have hF_meas : Measurable (Function.uncurry F) :=
    ((ENNReal.measurable_ofReal.comp measurable_fst).pow_const _).mul
      ((hg.comp (measurable_snd.mul measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp measurable_snd).fun_inv)
  have hlhs : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t ^ r * ∫⁻ s in Ioi t, g s * (ENNReal.ofReal s)⁻¹) ^ q *
          (ENNReal.ofReal t)⁻¹ = ∫⁻ t, (∫⁻ u in Ioi (1 : ℝ), F t u) ^ q ∂TauCeti.multHaar := by
    rw [lintegral_multHaar_eq (fun t ↦ (∫⁻ u in Ioi (1 : ℝ), F t u) ^ q)
      ((hF_meas.lintegral_prod_right').pow_const q)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [setLIntegral_Ioi_mul_inv_eq_of_pos g ht,
      ← lintegral_const_mul _ (f := fun u ↦ g (u * t) * (ENNReal.ofReal u)⁻¹)
        ((hg.comp (measurable_id.mul_const t)).mul ENNReal.measurable_ofReal.fun_inv)]
  rw [hlhs]
  set I := ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t ^ r * g t) ^ q * (ENNReal.ofReal t)⁻¹
  refine (TauCeti.lintegral_Lp_lintegral_le (μ := TauCeti.multHaar)
    (ν := volume.restrict (Ioi (1 : ℝ))) hF_meas.aemeasurable hq).trans ?_
  have heval : ∀ u ∈ Ioi (1 : ℝ),
      (∫⁻ t, F t u ^ q ∂TauCeti.multHaar) ^ (1 / q) = ENNReal.ofReal (u ^ (-r - 1)) * I ^ (1 / q) :=
    fun u hu ↦ by
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hu_ne0 : ENNReal.ofReal u ≠ 0 := (ENNReal.ofReal_pos.2 hu0).ne'
      rw [lintegral_multHaar_eq (fun t ↦ F t u ^ q) (((ENNReal.measurable_ofReal.pow_const _).mul
        ((hg.comp (measurable_const.mul measurable_id)).mul measurable_const)).pow_const q)]
      have hcongr : ∀ t ∈ Ioi (0 : ℝ), F t u ^ q * (ENNReal.ofReal t)⁻¹ =
          ENNReal.ofReal u ^ ((-r - 1) * q) *
            ((ENNReal.ofReal (u * t) ^ r * g (u * t)) ^ q * (ENNReal.ofReal t)⁻¹) := fun t _ ↦ by
        have hpow : ENNReal.ofReal t ^ r * (ENNReal.ofReal u)⁻¹ =
            ENNReal.ofReal u ^ (-r - 1) * ENNReal.ofReal (u * t) ^ r := by
          rw [ENNReal.ofReal_mul hu0.le,
            ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ← mul_assoc, ← ENNReal.rpow_add _ _ hu_ne0 ENNReal.ofReal_ne_top,
            show -r - 1 + r = (-1 : ℝ) by ring, ENNReal.rpow_neg_one, mul_comm]
        dsimp only [F]
        rw [show ENNReal.ofReal t ^ r * (g (u * t) * (ENNReal.ofReal u)⁻¹) =
              (ENNReal.ofReal t ^ r * (ENNReal.ofReal u)⁻¹) * g (u * t) by ring,
          hpow, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, mul_assoc]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hu_ne0 ENNReal.ofReal_ne_top),
        setLIntegral_Ioi_comp_mul_left_mul_inv (fun v ↦ (ENNReal.ofReal v ^ r * g v) ^ q) hu0,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show (-r - 1) * q * (1 / q) = -r - 1 by field_simp [hq0.ne'],
        ENNReal.ofReal_rpow_of_pos hu0]
  rw [setLIntegral_congr_fun measurableSet_Ioi heval,
    lintegral_mul_const _ (measurable_ofReal_rpow (-r - 1)),
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) zero_lt_one,
    show -((1 : ℝ) ^ (-r - 1 + 1)) / (-r - 1 + 1) = r⁻¹ by
      rw [show -r - 1 + 1 = -r by ring, Real.one_rpow, neg_div_neg_eq, one_div]]

/-- **Backward (conjugate) weighted Hardy integral inequality on `(0, ∞)`** for `1 ≤ q < ∞` and
`r > 0`. -/
theorem hardy_conj_lintegral_Ioi_le {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    {q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t ^ r * ∫⁻ s in Ioi t, g s * (ENNReal.ofReal s)⁻¹) ^ q *
          (ENNReal.ofReal t)⁻¹) ^ (1 / q) ≤
      ENNReal.ofReal r⁻¹ *
        (∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t ^ r * g t) ^ q * (ENNReal.ofReal t)⁻¹) ^ (1 / q) := by
  have hEq := hg.ae_eq_mk
  rw [setLIntegral_congr_fun (g := fun t ↦ (ENNReal.ofReal t ^ r *
        ∫⁻ s in Ioi t, hg.mk g s * (ENNReal.ofReal s)⁻¹) ^ q * (ENNReal.ofReal t)⁻¹)
      measurableSet_Ioi fun t ht ↦ by
        congr 3; exact lintegral_congr_ae
          ((ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ lt_trans ht hs) hEq).mono
            fun _ hs ↦ by dsimp only; rw [hs]),
    lintegral_congr_ae (f := fun t ↦ (ENNReal.ofReal t ^ r * g t) ^ q * (ENNReal.ofReal t)⁻¹)
      (g := fun t ↦ (ENNReal.ofReal t ^ r * hg.mk g t) ^ q * (ENNReal.ofReal t)⁻¹)
      (hEq.mono fun _ ht ↦ by dsimp only; rw [ht])]
  exact hardy_conj_lintegral_Ioi_le_measurable hg.measurable_mk hq hr

/-- **Endpoint (`q = ∞`) forward weighted Hardy inequality on `(0, ∞)`** for `r > 0`. -/
theorem hardy_iSup_Ioi_le (g : ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t ^ (-r) * ∫⁻ s in Ioo (0 : ℝ) t, g s ≤
      ENNReal.ofReal r⁻¹ * ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t ^ (1 - r) * g t := by
  set M := ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t ^ (1 - r) * g t
  refine iSup₂_le fun t ht ↦ ?_
  have hle : ∫⁻ s in Ioo (0 : ℝ) t, g s ≤
      ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (r - 1)) * M :=
    setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun s hs ↦ by
      calc g s = ENNReal.ofReal (s ^ (r - 1)) * (ENNReal.ofReal s ^ (1 - r) * g s) := by
            rw [← ENNReal.ofReal_rpow_of_pos hs.1, ← mul_assoc,
              ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hs.1).ne' ENNReal.ofReal_ne_top]; simp
        _ ≤ ENNReal.ofReal (s ^ (r - 1)) * M := mul_le_mul_right
            (le_iSup₂ (f := fun u (_ : u ∈ Ioi (0 : ℝ)) ↦ ENNReal.ofReal u ^ (1 - r) * g u)
              s hs.1) _)
  calc ENNReal.ofReal t ^ (-r) * ∫⁻ s in Ioo (0 : ℝ) t, g s
      ≤ ENNReal.ofReal t ^ (-r) * ((∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (r - 1))) * M) := by
        rw [← lintegral_mul_const _ (measurable_ofReal_rpow (r - 1))]; exact mul_le_mul_right hle _
    _ = ENNReal.ofReal r⁻¹ * M := by
        rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) ht.le, sub_add_cancel, div_eq_mul_inv,
          ENNReal.ofReal_mul (Real.rpow_nonneg ht.le r), ← ENNReal.ofReal_rpow_of_pos ht,
          ← mul_assoc, ← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 ht).ne'
            ENNReal.ofReal_ne_top, neg_add_cancel, ENNReal.rpow_zero, one_mul]

/-- **Endpoint (`q = ∞`) backward weighted Hardy inequality on `(0, ∞)`** for `r > 0`. -/
theorem hardy_conj_iSup_Ioi_le (g : ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t ^ r * ∫⁻ s in Ioi t, g s * (ENNReal.ofReal s)⁻¹ ≤
      ENNReal.ofReal r⁻¹ * ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t ^ r * g t := by
  set M := ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t ^ r * g t
  refine iSup₂_le fun t ht ↦ ?_
  have hle : ∫⁻ s in Ioi t, g s * (ENNReal.ofReal s)⁻¹ ≤
      ∫⁻ s in Ioi t, ENNReal.ofReal (s ^ (-r - 1)) * M :=
    setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun s hs ↦ by
      have hs0 : 0 < s := lt_trans ht hs
      calc g s * (ENNReal.ofReal s)⁻¹
          = ENNReal.ofReal (s ^ (-r - 1)) * (ENNReal.ofReal s ^ r * g s) := by
            rw [← ENNReal.ofReal_rpow_of_pos hs0, ← mul_assoc,
              ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hs0).ne' ENNReal.ofReal_ne_top,
              show -r - 1 + r = (-1 : ℝ) by ring, ENNReal.rpow_neg_one, mul_comm]
        _ ≤ ENNReal.ofReal (s ^ (-r - 1)) * M := mul_le_mul_right
            (le_iSup₂ (f := fun u (_ : u ∈ Ioi (0 : ℝ)) ↦ ENNReal.ofReal u ^ r * g u) s hs0) _)
  calc ENNReal.ofReal t ^ r * ∫⁻ s in Ioi t, g s * (ENNReal.ofReal s)⁻¹
      ≤ ENNReal.ofReal t ^ r * ((∫⁻ s in Ioi t, ENNReal.ofReal (s ^ (-r - 1))) * M) := by
        rw [← lintegral_mul_const _ (measurable_ofReal_rpow (-r - 1))]; exact mul_le_mul_right hle _
    _ = ENNReal.ofReal r⁻¹ * M := by
        rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) ht,
          show -r - 1 + 1 = -r by ring, neg_div_neg_eq, div_eq_mul_inv,
          ENNReal.ofReal_mul (Real.rpow_nonneg ht.le (-r)), ← ENNReal.ofReal_rpow_of_pos ht,
          ← mul_assoc, ← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 ht).ne'
            ENNReal.ofReal_ne_top, add_neg_cancel, ENNReal.rpow_zero, one_mul]

end Hardy

/-! ### 2. Equivalence of `eLorentzNorm` with the Maximal Lorentz Norm (`f**`) -/

section MaximalNorm

/-- The **Calderón maximal Lorentz norm** `‖f‖_{L^{p,q}(μ)}^{**} : ℝ≥0∞`, replacing the
decreasing rearrangement `f*` in `eLorentzNorm` by the Hardy maximal rearrangement `f**`. -/
noncomputable def eMaximalLorentzNorm {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  MeasureTheory.eMaximalLorentzNorm f p q μ

/-- Definitional bridge between `MeasureTheory.Lorentz.eMaximalLorentzNorm` and
`MeasureTheory.eMaximalLorentzNorm`. -/
theorem eMaximalLorentzNorm_def {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eMaximalLorentzNorm f p q μ = MeasureTheory.eMaximalLorentzNorm f p q μ := by
  rfl

/-- `eMaximalLorentzNorm` vanishes on the zero function. -/
@[simp] theorem eMaximalLorentzNorm_zero {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [ESeminormedAddMonoid E] (p q : ℝ≥0∞) (μ : Measure α) :
    eMaximalLorentzNorm (0 : α → E) p q μ = 0 :=
  MeasureTheory.eMaximalLorentzNorm_zero p q μ

/-- `eMaximalLorentzNorm` vanishes on the zero measure. -/
@[simp] theorem eMaximalLorentzNorm_zero_measure {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) :
    eMaximalLorentzNorm f p q (0 : Measure α) = 0 :=
  MeasureTheory.eMaximalLorentzNorm_zero_measure f p q

/-- Almost-everywhere equal functions have equal maximal Lorentz norms. -/
theorem eMaximalLorentzNorm_congr_ae {α E : Type*} [MeasurableSpace α] [ENorm E]
    {f₁ f₂ : α → E} {μ : Measure α} (h : f₁ =ᵐ[μ] f₂) (p q : ℝ≥0∞) :
    eMaximalLorentzNorm f₁ p q μ = eMaximalLorentzNorm f₂ p q μ :=
  MeasureTheory.eMaximalLorentzNorm_congr_ae h p q

/-- Positive homogeneity of the maximal Lorentz norm under scalar multiplication. -/
theorem eMaximalLorentzNorm_const_smul {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (k : 𝕜) (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eMaximalLorentzNorm (k • f) p q μ = ‖k‖ₑ * eMaximalLorentzNorm f p q μ := by
  have hmax : maximalRearrangement (k • f) μ = fun s ↦ ‖k‖ₑ * maximalRearrangement f μ s :=
    funext fun s ↦ maximalRearrangement_const_smul k f μ s
  have hdef : ∀ g : α → E,
      eMaximalLorentzNorm g p q μ = lorentzRearrFunctional (maximalRearrangement g μ) p q :=
    fun g ↦ by
      rw [eMaximalLorentzNorm_def, MeasureTheory.eMaximalLorentzNorm_def,
        lorentzRearrFunctional_def]
      simp only [maximalRearrangement_def]
  rw [hdef (k • f), hdef f, hmax,
    lorentzRearrFunctional_const_mul (antitone_maximalRearrangement f μ).measurable]

/-- **Triangle inequality for `eMaximalLorentzNorm`**: for `p ≠ 0` and `1 ≤ q`, the maximal Lorentz
functional is subadditive on almost-everywhere strongly measurable functions. -/
theorem eMaximalLorentzNorm_add_le {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
    {μ : Measure α} {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq1 : 1 ≤ q) {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eMaximalLorentzNorm (f + g) p q μ ≤
      eMaximalLorentzNorm f p q μ + eMaximalLorentzNorm g p q μ :=
  MeasureTheory.eMaximalLorentzNorm_add_le hp0 hq1 hf hg

/-- Lower comparison: the Lorentz quasi-norm is bounded above by the maximal Lorentz norm. -/
theorem eLorentzNorm_le_eMaximalLorentzNorm {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm f p q μ ≤ eMaximalLorentzNorm f p q μ := by
  rw [eLorentzNorm_def, eMaximalLorentzNorm_def]
  exact MeasureTheory.eLorentzNorm_le_eMaximalLorentzNorm f p q μ

/-- **Normability equivalence for Lorentz spaces**: for `1 < p` and `1 ≤ q`, the maximal Lorentz
norm is controlled by the constant `p / (p - 1)` (or `1` when `p = ∞`) times `eLorentzNorm`. -/
theorem eMaximalLorentzNorm_le_const_mul_eLorentzNorm {α E : Type*} [MeasurableSpace α] [ENorm E]
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hq1 : 1 ≤ q) (f : α → E) (μ : Measure α) :
    eMaximalLorentzNorm f p q μ ≤
      (if p = ∞ then 1 else ENNReal.ofReal (p.toReal / (p.toReal - 1))) *
        eLorentzNorm f p q μ := by
  rw [eLorentzNorm_def, eMaximalLorentzNorm_def]
  exact MeasureTheory.eMaximalLorentzNorm_le_const_mul_eLorentzNorm hp1 hq1 f μ

end MaximalNorm

/-! ### 3. Quasi-Linear, Weak-Type, and Restricted Weak-Type Operators -/

section Operators

/-- An operator `T : (α → E) → (β → F)` is **quasi-linear with constant `K`** on `μ`-a.e. strongly
measurable functions if `‖T (f + g) y‖ₑ ≤ K * (‖T f y‖ₑ + ‖T g y‖ₑ)` for `ν`-a.e. `y`. -/
def IsQuasilinear {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] [Add E] [ENorm F]
    (T : (α → E) → β → F) (μ : Measure α) (ν : Measure β) (K : ℝ≥0∞) : Prop :=
  ∀ f g : α → E, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
    ∀ᵐ y ∂ν, ‖T (f + g) y‖ₑ ≤ K * (‖T f y‖ₑ + ‖T g y‖ₑ)

/-- Definitional unfolding of `MeasureTheory.Lorentz.IsQuasilinear`. -/
theorem isQuasilinear_def {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] [Add E] [ENorm F]
    (T : (α → E) → β → F) (μ : Measure α) (ν : Measure β) (K : ℝ≥0∞) :
    IsQuasilinear T μ ν K ↔
      ∀ f g : α → E, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
        ∀ᵐ y ∂ν, ‖T (f + g) y‖ₑ ≤ K * (‖T f y‖ₑ + ‖T g y‖ₑ) :=
  Iff.rfl

/-- Increasing the quasi-linearity constant preserves `IsQuasilinear`. -/
theorem IsQuasilinear.mono_const {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] [Add E] [ENorm F] {T : (α → E) → β → F}
    {μ : Measure α} {ν : Measure β} {K K' : ℝ≥0∞}
    (h : IsQuasilinear T μ ν K) (hK : K ≤ K') : IsQuasilinear T μ ν K' :=
  fun f g hf hg ↦ (h f g hf hg).mono fun _ hy ↦ hy.trans (mul_le_mul_left hK _)

/-- Every sublinear operator on `μ`-a.e. strongly measurable functions is quasi-linear with
constant `1`. -/
theorem isQuasilinear_of_sublinear {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] [Add E] [ENorm F] {T : (α → E) → β → F}
    {μ : Measure α} {ν : Measure β}
    (h : ∀ f g : α → E, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      ∀ᵐ y ∂ν, ‖T (f + g) y‖ₑ ≤ ‖T f y‖ₑ + ‖T g y‖ₑ) : IsQuasilinear T μ ν 1 :=
  fun f g hf hg ↦ (h f g hf hg).mono fun _ hy ↦ by simpa using hy

/-- An operator `T : (α → E) → (β → F)` is of **weak type `(p, q)` with constant `C`** if
`‖T f‖_{L^{q,∞}(ν)} ≤ C * ‖f‖_{L^p(μ)}` for every `f ∈ L^p(μ)`. -/
def IsWeakType {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] [ENorm E] [ENorm F]
    (T : (α → E) → β → F) (μ : Measure α) (ν : Measure β) (p q C : ℝ≥0∞) : Prop :=
  ∀ f : α → E, MemLp f p μ → eLorentzNorm (T f) q ∞ ν ≤ C * eLpNorm f p μ

/-- Definitional unfolding of `MeasureTheory.Lorentz.IsWeakType`. -/
theorem isWeakType_def {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] [ENorm E] [ENorm F]
    (T : (α → E) → β → F) (μ : Measure α) (ν : Measure β) (p q C : ℝ≥0∞) :
    IsWeakType T μ ν p q C ↔
      ∀ f : α → E, MemLp f p μ → eLorentzNorm (T f) q ∞ ν ≤ C * eLpNorm f p μ :=
  Iff.rfl

/-- Increasing the bound constant preserves `IsWeakType`. -/
theorem IsWeakType.mono_const {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] [ENorm E] [ENorm F] {T : (α → E) → β → F}
    {μ : Measure α} {ν : Measure β} {p q C C' : ℝ≥0∞}
    (h : IsWeakType T μ ν p q C) (hC : C ≤ C') : IsWeakType T μ ν p q C' :=
  fun f hf ↦ (h f hf).trans (mul_le_mul_left hC _)

/-- Every strong-type `(p, q)` operator with a.e. strongly measurable outputs is of weak type
`(p, q)` with the same constant. -/
theorem isWeakType_of_strongType {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] [ENorm E] [TopologicalSpace F] [ContinuousENorm F]
    {T : (α → E) → β → F} {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞}
    (hmeas : ∀ f : α → E, MemLp f p μ → AEStronglyMeasurable (T f) ν)
    (hstrong : ∀ f : α → E, MemLp f p μ → eLpNorm (T f) q ν ≤ C * eLpNorm f p μ) :
    IsWeakType T μ ν p q C := fun f hf ↦
  calc eLorentzNorm (T f) q ∞ ν
      ≤ eLorentzNorm (T f) q q ν := by
        rw [eLorentzNorm_def, eLorentzNorm_def]
        exact MeasureTheory.eLorentzNorm_top_right_le_same (T f) q ν
    _ = eLpNorm (T f) q ν := eLorentzNorm_same_eq_eLpNorm (hmeas f hf) q
    _ ≤ C * eLpNorm f p μ := hstrong f hf

/-- An operator `T : (α → E) → (β → F)` is of **restricted weak type `(p, q)` with constant `C`**
if `‖T (v · 1_A)‖_{L^{q,∞}(ν)} ≤ C * μ(A)^{1/p} * ‖v‖ₑ` for all measurable `A` of finite measure
and all `v : E`. -/
def IsRestrictedWeakType {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Zero E] [ENorm E] [ENorm F]
    (T : (α → E) → β → F) (μ : Measure α) (ν : Measure β) (p q C : ℝ≥0∞) : Prop :=
  ∀ (A : Set α) (v : E), MeasurableSet A → μ A < ∞ →
    eLorentzNorm (T (A.indicator fun _ ↦ v)) q ∞ ν ≤ C * μ A ^ (p⁻¹).toReal * ‖v‖ₑ

/-- Definitional unfolding of `MeasureTheory.Lorentz.IsRestrictedWeakType`. -/
theorem isRestrictedWeakType_def {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Zero E] [ENorm E] [ENorm F]
    (T : (α → E) → β → F) (μ : Measure α) (ν : Measure β) (p q C : ℝ≥0∞) :
    IsRestrictedWeakType T μ ν p q C ↔
      ∀ (A : Set α) (v : E), MeasurableSet A → μ A < ∞ →
        eLorentzNorm (T (A.indicator fun _ ↦ v)) q ∞ ν ≤ C * μ A ^ (p⁻¹).toReal * ‖v‖ₑ :=
  Iff.rfl

/-- Increasing the bound constant preserves `IsRestrictedWeakType`. -/
theorem IsRestrictedWeakType.mono_const {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Zero E] [ENorm E] [ENorm F] {T : (α → E) → β → F}
    {μ : Measure α} {ν : Measure β} {p q C C' : ℝ≥0∞}
    (h : IsRestrictedWeakType T μ ν p q C) (hC : C ≤ C') : IsRestrictedWeakType T μ ν p q C' :=
  fun A v hA hμA ↦ (h A v hA hμA).trans (mul_le_mul_left (mul_le_mul_left hC _) _)

/-- Every weak-type `(p, q)` operator on a seminormed additive group is of restricted weak type
`(p, q)` with the same constant. -/
theorem IsWeakType.isRestrictedWeakType {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [SeminormedAddCommGroup E] [ENorm F] {T : (α → E) → β → F}
    {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞}
    (h : IsWeakType T μ ν p q C) : IsRestrictedWeakType T μ ν p q C := by
  intro A v hA hμA
  have hle : eLpNorm (A.indicator fun _ ↦ v) p μ ≤ μ A ^ (p⁻¹).toReal * ‖v‖ₑ := by
    have hnorm :=
      eLpNorm_indicator_const_le (μ := μ) (p := p) (s := A) (c := v) hA.nullMeasurableSet
    rw [ENNReal.toReal_inv, ← one_div]
    simpa [mul_comm] using hnorm
  have hmem : MemLp (A.indicator fun _ ↦ v) p μ :=
    memLp_iff.2 (hle.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hμA.ne) eNorm_lt_top))
  calc eLorentzNorm (T (A.indicator fun _ ↦ v)) q ∞ ν
      ≤ C * eLpNorm (A.indicator fun _ ↦ v) p μ := h _ hmem
    _ ≤ C * (μ A ^ (p⁻¹).toReal * ‖v‖ₑ) := mul_le_mul_right hle _
    _ = C * μ A ^ (p⁻¹).toReal * ‖v‖ₑ := (mul_assoc _ _ _).symm

private lemma eLorentzNorm_mono_const_mul_ae {α E F : Type*} [MeasurableSpace α]
    [ENorm E] [ENorm F] {f : α → E} {g : α → F} {μ : Measure α} {c : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ c * ‖g x‖ₑ) (p q : ℝ≥0∞) :
    eLorentzNorm f p q μ ≤ c * eLorentzNorm g p q μ := by
  have hrearr : ∀ s : ℝ, decreasingRearrangement f μ s ≤ c * decreasingRearrangement g μ s := by
    intro s
    rcases eq_or_ne c 0 with rfl | _
    · have h0 : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 := h.mono fun _ hx ↦ le_antisymm (by simpa using hx) zero_le
      rw [zero_mul, decreasingRearrangement_le_iff, distributionFn_def,
        measure_mono_null (fun _ hx ↦ pos_iff_ne_zero.1 hx) (ae_iff.1 h0)]; exact zero_le
    · rw [decreasingRearrangement_le_iff]
      refine (show distributionFn f μ (c * decreasingRearrangement g μ s) ≤
          distributionFn g μ (decreasingRearrangement g μ s) by
        rw [distributionFn_def, distributionFn_def]
        exact measure_mono_ae (h.mono fun _ hx hlt ↦
          lt_of_mul_lt_mul_left' (lt_of_lt_of_le hlt hx))).trans
        (decreasingRearrangement_le_iff.1 le_rfl)
  rw [eLorentzNorm_def, MeasureTheory.eLorentzNorm_def, eLorentzNorm_def,
    MeasureTheory.eLorentzNorm_def, ← lorentzRearrFunctional_def, ← lorentzRearrFunctional_def,
    show (μ.decreasingRearrangement fun x ↦ ‖f x‖ₑ) = decreasingRearrangement f μ from
      funext fun s ↦ (decreasingRearrangement_def f μ s).symm,
    show (μ.decreasingRearrangement fun x ↦ ‖g x‖ₑ) = decreasingRearrangement g μ from
      funext fun s ↦ (decreasingRearrangement_def g μ s).symm]
  exact (lorentzRearrFunctional_mono hrearr p q).trans_eq
    (lorentzRearrFunctional_const_mul (measurable_decreasingRearrangement g μ) c p q)

/-- Bridge between `MeasureTheory.Lorentz.IsRestrictedWeakType` and
`MeasureTheory.HasRestrictedWeakType` for positively homogeneous operators on `ℝ≥0∞`-valued
functions. When `q = ∞`, `AEStronglyMeasurable` on indicators is assumed so that
`eLpNorm · ∞ ν = eLpNormEssSup · ν`. -/
theorem isRestrictedWeakType_iff_hasRestrictedWeakType {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞} (hq0 : q ≠ 0)
    (hscale : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) = fun y ↦ c * T g y)
    (hmeas : q = ∞ → ∀ A : Set α, MeasurableSet A → μ A < ∞ →
      AEStronglyMeasurable (T (A.indicator 1)) ν) :
    IsRestrictedWeakType T μ ν p q C ↔ HasRestrictedWeakType T μ ν p q C := by
  have hexp : (p⁻¹).toReal = 1 / p.toReal := by rw [ENNReal.toReal_inv, one_div]
  constructor
  · intro h
    rcases eq_or_ne q ∞ with rfl | hqtop
    · rw [hasRestrictedWeakType_top_right_iff]; intro A hA hμA
      have h1 : eLorentzNorm (T (A.indicator 1)) ∞ ∞ ν ≤ C * μ A ^ (p⁻¹).toReal * ‖(1 : ℝ≥0∞)‖ₑ :=
        h A 1 hA hμA
      rw [eLorentzNorm_def, eLorentzNorm_top_top_eq_eLpNormEssSup,
        ← eLpNorm_exponent_top (hmeas rfl A hA hμA)] at h1
      simpa [hexp] using h1
    · rw [hasRestrictedWeakType_iff_eLorentzNorm_le hq0 hqtop]; intro A hA hμA
      have h1 : eLorentzNorm (T (A.indicator 1)) q ∞ ν ≤ C * μ A ^ (p⁻¹).toReal * ‖(1 : ℝ≥0∞)‖ₑ :=
        h A 1 hA hμA
      simpa [hexp, eLorentzNorm_def] using h1
  · intro h A v hA hμA
    have hind : (A.indicator fun _ ↦ v) = fun x ↦ v * A.indicator (1 : α → ℝ≥0∞) x :=
      funext fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
    have hbase : eLorentzNorm (T (A.indicator 1)) q ∞ ν ≤ C * μ A ^ (p⁻¹).toReal := by
      rcases eq_or_ne q ∞ with rfl | hqtop
      · rw [hasRestrictedWeakType_top_right_iff] at h
        rw [eLorentzNorm_def, eLorentzNorm_top_top_eq_eLpNormEssSup, hexp]
        exact eLpNormEssSup_le_eLpNorm_top.trans (h A hA hμA)
      · rw [hasRestrictedWeakType_iff_eLorentzNorm_le hq0 hqtop] at h
        rw [eLorentzNorm_def, hexp]; exact h A hA hμA
    calc eLorentzNorm (T (A.indicator fun _ ↦ v)) q ∞ ν
        = eLorentzNorm (fun y ↦ v * T (A.indicator 1) y) q ∞ ν := by rw [hind, hscale]
      _ ≤ v * eLorentzNorm (T (A.indicator 1)) q ∞ ν :=
          eLorentzNorm_mono_const_mul_ae (.of_forall fun _ ↦ le_rfl) q ∞
      _ ≤ v * (C * μ A ^ (p⁻¹).toReal) := mul_le_mul_right hbase _
      _ = C * μ A ^ (p⁻¹).toReal * ‖v‖ₑ := by simp [mul_comm]

end Operators

/-! ### 4. Full Off-Diagonal & Lorentz-Scale Marcinkiewicz Interpolation Theorem -/

section Marcinkiewicz

private lemma ae_enorm_eq_zero_of_eLorentzNorm_eq_zero {α E : Type*} [MeasurableSpace α]
    [ENorm E] {f : α → E} {μ : Measure α} {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (h : eLorentzNorm f p q μ = 0) : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 := by
  have hrearr0 : ∀ s : ℝ, 0 < s → decreasingRearrangement f μ s = 0 := by
    rcases eq_or_ne q ∞ with rfl | hqtop
    · rw [eLorentzNorm_def, MeasureTheory.eLorentzNorm_top_right _ hp0] at h
      intro s hs
      have hle : ENNReal.ofReal s ^ (p⁻¹).toReal * decreasingRearrangement f μ s ≤ 0 := by
        rw [← h, decreasingRearrangement_def]
        exact le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) ↦
          ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) s hs
      exact (mul_eq_zero.1 (le_antisymm hle zero_le)).resolve_left
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hs) ENNReal.ofReal_ne_top).ne'
    · rw [eLorentzNorm_def, MeasureTheory.eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop] at h
      have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
      have hint0 : ∫⁻ s in Ioi (0 : ℝ),
          (ENNReal.ofReal s ^ (p⁻¹).toReal * decreasingRearrangement f μ s) ^ q.toReal *
            (ENNReal.ofReal s)⁻¹ = 0 := by
        by_contra hne
        have hpos := ENNReal.rpow_pos_of_nonneg (p := (q⁻¹).toReal)
          (pos_iff_ne_zero.2 hne) ENNReal.toReal_nonneg
        simp only [decreasingRearrangement_def] at hpos; exact hpos.ne' h
      have hae := (lintegral_eq_zero_iff ((((ENNReal.measurable_ofReal.pow_const _).mul
        (measurable_decreasingRearrangement f μ)).pow_const _).mul
          ENNReal.measurable_ofReal.fun_inv)).1 hint0
      intro s hs
      have hpos_meas : (volume.restrict (Ioi (0 : ℝ))) (Ioo (0 : ℝ) s) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self,
          Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.2 hs).ne'
      rcases not_subset.1 (fun hsub ↦ hpos_meas (measure_mono_null hsub hae)) with ⟨u, hu, hu0⟩
      simp only [mem_compl_iff, mem_ofPred_eq, Pi.zero_apply, Pi.mul_apply, not_not] at hu0
      have hu_pow := (mul_eq_zero.1 hu0).resolve_right (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      have hu_mul : ENNReal.ofReal u ^ (p⁻¹).toReal * decreasingRearrangement f μ u = 0 :=
        by_contra fun hne ↦ (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hne) hqpos.le).ne' hu_pow
      have hf_u := (mul_eq_zero.1 hu_mul).resolve_left
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hu.1) ENNReal.ofReal_ne_top).ne'
      exact le_antisymm ((antitone_decreasingRearrangement f μ hu.2.le).trans_eq hf_u) zero_le
  have hess : essSup (‖f ·‖ₑ) μ = 0 :=
    tendsto_nhds_unique (tendsto_decreasingRearrangement_nhdsGT_zero f μ)
      (tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with s hs; exact (hrearr0 s hs).symm)
  filter_upwards [ae_le_essSup (f := (‖f ·‖ₑ)) (μ := μ)] with x hx
  exact le_antisymm (hx.trans_eq hess) zero_le

private lemma eLorentzNorm_eq_zero_of_ae_enorm_eq_zero {α E : Type*} [MeasurableSpace α]
    [ENorm E] {f : α → E} {μ : Measure α} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) (p q : ℝ≥0∞) :
    eLorentzNorm f p q μ = 0 :=
  le_antisymm ((eLorentzNorm_mono_const_mul_ae (g := f) (c := 0)
    (h.mono fun _ hx ↦ by simp [hx]) p q).trans_eq (zero_mul _)) zero_le

private lemma decreasingRearrangement_le_mul_add_of_ae_le {β F : Type*} [MeasurableSpace β]
    [ENorm F] {ν : Measure β} {h h₀ h₁ : β → F} {K : ℝ≥0∞}
    (hle : ∀ᵐ y ∂ν, ‖h y‖ₑ ≤ K * (‖h₀ y‖ₑ + ‖h₁ y‖ₑ)) {t : ℝ} (ht : 0 < t) :
    decreasingRearrangement h ν t ≤
      K * (decreasingRearrangement h₀ ν (t / 2) + decreasingRearrangement h₁ ν (t / 2)) := by
  rw [decreasingRearrangement_le_iff]
  set c₀ := decreasingRearrangement h₀ ν (t / 2)
  set c₁ := decreasingRearrangement h₁ ν (t / 2)
  have hdist : distributionFn h ν (K * (c₀ + c₁)) ≤
      distributionFn h₀ ν c₀ + distributionFn h₁ ν c₁ := by
    rw [distributionFn_def, distributionFn_def, distributionFn_def]
    refine (measure_mono_ae (hle.mono fun y hy hlt ↦ ?_)).trans (measure_union_le _ _)
    have hadd : c₀ + c₁ < ‖h₀ y‖ₑ + ‖h₁ y‖ₑ := lt_of_mul_lt_mul_left' (lt_of_lt_of_le hlt hy)
    by_contra hnot
    rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_lt, not_lt] at hnot
    exact not_le_of_gt hadd (add_le_add hnot.1 hnot.2)
  calc distributionFn h ν (K * (c₀ + c₁))
      ≤ distributionFn h₀ ν c₀ + distributionFn h₁ ν c₁ := hdist
    _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) :=
        add_le_add (decreasingRearrangement_le_iff.1 le_rfl)
          (decreasingRearrangement_le_iff.1 le_rfl)
    _ = ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private lemma setLIntegral_Ioi_comp_rpow_mul_inv {H : ℝ → ℝ≥0∞} (hH : Measurable H)
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∫⁻ t in Ioi (0 : ℝ), H (t ^ σ) * (ENNReal.ofReal t)⁻¹ =
      ENNReal.ofReal |σ|⁻¹ * ∫⁻ v in Ioi (0 : ℝ), H v * (ENNReal.ofReal v)⁻¹ := by
  rw [← lintegral_multHaar_eq (fun t ↦ H (t ^ σ)) (hH.comp (measurable_id.pow_const σ)),
    ← lintegral_multHaar_eq H hH, ← TauCeti.map_volume_exp,
    lintegral_map (f := fun u ↦ H (u ^ σ)) (hH.comp (measurable_id.pow_const σ))
      Real.measurable_exp, lintegral_map hH Real.measurable_exp]
  have hcomp : (fun x : ℝ ↦ H (Real.exp x ^ σ)) = fun x ↦ H (Real.exp (σ * x)) :=
    funext fun x ↦ by rw [← Real.exp_mul, mul_comm]
  rw [hcomp, ← lintegral_map (f := fun x ↦ H (Real.exp x))
      (hH.comp Real.measurable_exp) (measurable_const_mul σ),
    Real.map_volume_mul_left hσ, lintegral_smul_measure, smul_eq_mul, abs_inv]

private lemma add_rpow_le_two_rpow_mul {x y : ℝ≥0∞} {α : ℝ} (hα : 0 ≤ α) :
    (x + y) ^ α ≤ ENNReal.ofReal (2 ^ α) * (x ^ α + y ^ α) := by
  calc (x + y) ^ α
      ≤ (2 * max x y) ^ α := ENNReal.rpow_le_rpow
        (by rw [two_mul]; exact add_le_add (le_max_left x y) (le_max_right x y)) hα
    _ = 2 ^ α * (max x y) ^ α := ENNReal.mul_rpow_of_nonneg _ _ hα
    _ ≤ ENNReal.ofReal (2 ^ α) * (x ^ α + y ^ α) := by
        rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        refine mul_le_mul_right ?_ _
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy]; exact le_add_left le_rfl
        · rw [max_eq_left hyx]; exact le_add_right le_rfl

private lemma ofReal_rpow_mul_pow_mul_inv {u a δ : ℝ} {x : ℝ≥0∞} (hu : 0 < u) (hδ : 0 ≤ δ) :
    (ENNReal.ofReal u ^ a * x) ^ δ * (ENNReal.ofReal u)⁻¹ =
      ENNReal.ofReal (u ^ (δ * a - 1)) * x ^ δ := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hδ, ← ENNReal.rpow_mul, mul_right_comm,
    ← ENNReal.rpow_neg_one,
    ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top,
    show a * δ + -1 = δ * a - 1 by ring, ENNReal.ofReal_rpow_of_pos hu]

private lemma decreasingRearrangement_le_rpow_mul_eLorentzNorm_top {α E : Type*} [MeasurableSpace α]
    [ENorm E] (f : α → E) {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) {u : ℝ} (hu : 0 < u) :
    decreasingRearrangement f μ u ≤ ENNReal.ofReal u ^ (-(p⁻¹).toReal) * eLorentzNorm f p ∞ μ := by
  have hle : ENNReal.ofReal u ^ (p⁻¹).toReal * decreasingRearrangement f μ u ≤
      eLorentzNorm f p ∞ μ := by
    rw [eLorentzNorm_def, MeasureTheory.eLorentzNorm_top_right _ hp0, decreasingRearrangement_def]
    exact le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) ↦
      ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) u hu
  calc decreasingRearrangement f μ u
      = ENNReal.ofReal u ^ (-(p⁻¹).toReal) *
          (ENNReal.ofReal u ^ (p⁻¹).toReal * decreasingRearrangement f μ u) := by
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top,
          neg_add_cancel, ENNReal.rpow_zero, one_mul]
    _ ≤ ENNReal.ofReal u ^ (-(p⁻¹).toReal) * eLorentzNorm f p ∞ μ := mul_le_mul_right hle _

private lemma ne_zero_of_inv_eq_convex {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) : p ≠ 0 := fun h ↦ by
  rw [h, ENNReal.inv_zero] at hp_eq
  exact (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hp₀0)),
     ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hp₁0))⟩).ne
    hp_eq.symm

private lemma toReal_inv_eq_convex {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal + θ * (p₁⁻¹).toReal := by
  have h := congrArg ENNReal.toReal
    (TauCeti.inv_eq_ofReal_of_inv_eq hp₀0 hp₁0 (Ioo_subset_Icc_self hθ) hp_eq)
  rwa [ENNReal.toReal_ofReal (add_nonneg
    (mul_nonneg (by linarith [hθ.2]) ENNReal.toReal_nonneg)
    (mul_nonneg hθ.1.le ENNReal.toReal_nonneg))] at h

private lemma marcinkiewicz_lorentz_interpolation_of_lt
    {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [SeminormedAddCommGroup E] [ENorm F]
    {T : (α → E) → β → F} {μ : Measure α} {ν : Measure β}
    {p₀ p₁ q₀ q₁ p q r K C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hplt : p₀ < p₁)
    (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0) (hqneq : q₀ ≠ q₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hr : 1 ≤ r)
    (hK : K ≠ ∞) (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hql : IsQuasilinear T μ ν K)
    (hT₀ : IsWeakType T μ ν p₀ q₀ C₀)
    (hT₁ : IsWeakType T μ ν p₁ q₁ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → E, AEStronglyMeasurable f μ →
      eLorentzNorm (T f) q r ν ≤ C * eLorentzNorm f p r μ := by
  rcases eq_or_ne K 0 with rfl | _
  · refine ⟨0, ENNReal.zero_ne_top, fun f hf ↦ ?_⟩
    have h0 : ∀ᵐ y ∂ν, ‖T f y‖ₑ = 0 :=
      (hql f 0 hf aestronglyMeasurable_zero).mono fun _ hy ↦ by
        rw [add_zero, zero_mul] at hy; exact le_antisymm hy zero_le
    rw [eLorentzNorm_eq_zero_of_ae_enorm_eq_zero h0]; exact zero_le
  have hp₀top : p₀ ≠ ∞ := hplt.ne_top
  have hp₀pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 hp₀top
  have hp0 : p ≠ 0 := ne_zero_of_inv_eq_convex hp₀0 hp₁0 hp_eq
  have hptop : p ≠ ∞ := fun hpt ↦ hp₀top ((TauCeti.eq_top_iff_of_inv_eq hθ hp_eq).1 hpt).1
  have hq0 : q ≠ 0 := ne_zero_of_inv_eq_convex hq₀0 hq₁0 hq_eq
  have hqtop : q ≠ ∞ := fun hqt ↦ by
    obtain ⟨h0, h1⟩ := (TauCeti.eq_top_iff_of_inv_eq hθ hq_eq).1 hqt
    exact hqneq (h0.trans h1.symm)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  set a₀ : ℝ := (p₀⁻¹).toReal; set a₁ : ℝ := (p₁⁻¹).toReal; set a : ℝ := (p⁻¹).toReal
  set b₀ : ℝ := (q₀⁻¹).toReal; set b₁ : ℝ := (q₁⁻¹).toReal; set b : ℝ := (q⁻¹).toReal
  have ha₀pos : 0 < a₀ := by
    change 0 < (p₀⁻¹).toReal; rw [ENNReal.toReal_inv]; exact inv_pos.2 hp₀pos
  have ha₁lt : a₁ < a₀ := by
    change (p₁⁻¹).toReal < (p₀⁻¹).toReal; rw [ENNReal.toReal_inv, ENNReal.toReal_inv]
    rcases eq_or_ne p₁ ∞ with rfl | hp₁top
    · simpa using inv_pos.2 hp₀pos
    · exact inv_strictAnti₀ hp₀pos (ENNReal.toReal_strict_mono hp₁top hplt)
  have ha_eq : a = (1 - θ) * a₀ + θ * a₁ := toReal_inv_eq_convex hp₀0 hp₁0 hθ hp_eq
  have hb_eq : b = (1 - θ) * b₀ + θ * b₁ := toReal_inv_eq_convex hq₀0 hq₁0 hθ hq_eq
  have hb_neq : b₀ ≠ b₁ := fun heq ↦
    hqneq (inv_inj.1 ((ENNReal.toReal_eq_toReal_iff'
      (ENNReal.inv_ne_top.2 hq₀0) (ENNReal.inv_ne_top.2 hq₁0)).1 heq))
  have ha_sub_pos : 0 < a₀ - a₁ := sub_pos.2 ha₁lt
  have ha₀a_pos : 0 < a₀ - a := by
    rw [show a₀ - a = θ * (a₀ - a₁) by linarith]; exact mul_pos hθ.1 ha_sub_pos
  have haa₁_pos : 0 < a - a₁ := by
    rw [show a - a₁ = (1 - θ) * (a₀ - a₁) by linarith]; exact mul_pos (sub_pos.2 hθ.2) ha_sub_pos
  set σ : ℝ := (b₀ - b₁) / (a₀ - a₁)
  have hσ_ne : σ ≠ 0 := div_ne_zero (sub_ne_zero.2 hb_neq) ha_sub_pos.ne'
  have hσ_mul : σ * (a₀ - a₁) = b₀ - b₁ := div_mul_cancel₀ _ ha_sub_pos.ne'
  have hσ_b₀ : b - b₀ = σ * (a - a₀) := by
    linear_combination hb_eq - σ * ha_eq + θ * hσ_mul
  have hσ_b₁ : b - b₁ = σ * (a - a₁) := by
    linear_combination hb_eq - σ * ha_eq - (1 - θ) * hσ_mul
  set δ : ℝ := min 1 p₀.toReal; set δe : ℝ≥0∞ := ENNReal.ofReal δ
  have hδpos : 0 < δ := lt_min zero_lt_one hp₀pos
  have hδle1 : δ ≤ 1 := min_le_left _ _
  have hδe0 : δe ≠ 0 := (ENNReal.ofReal_pos.2 hδpos).ne'
  have hδetop : δe ≠ ∞ := ENNReal.ofReal_ne_top
  have hδe_toReal : δe.toReal = δ := ENNReal.toReal_ofReal hδpos.le
  have hδe_inv_toReal : (δe⁻¹).toReal = 1 / δ := by rw [ENNReal.toReal_inv, hδe_toReal, one_div]
  have hδe_le_p₀ : δe ≤ p₀ := by
    rw [← ENNReal.ofReal_toReal hp₀top]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  set r₀ : ℝ := δ * (a₀ - a); set r₁ : ℝ := δ * (a - a₁)
  have hr₀pos : 0 < r₀ := mul_pos hδpos ha₀a_pos; have hr₁pos : 0 < r₁ := mul_pos hδpos haa₁_pos
  set B₀ : ℝ≥0∞ := ENNReal.ofReal ((δe.toReal / p₀.toReal) ^ ((δe⁻¹).toReal - a₀))
  set B₁ : ℝ≥0∞ :=
    if p₁ = ∞ then 1 else ENNReal.ofReal ((δe.toReal / p₁.toReal) ^ ((δe⁻¹).toReal - a₁))
  set D₀ : ℝ≥0∞ := ENNReal.ofReal ((δ * a₀) ^ (1 / δ))
  set D₁ : ℝ≥0∞ :=
    if p₁ = ∞ then 1 else ENNReal.ofReal ((2 ^ (1 / δ)) * ((δ * a₁)⁻¹ ^ (1 / δ)))
  set D₂ : ℝ≥0∞ := if p₁ = ∞ then 0 else ENNReal.ofReal (2 ^ (1 / δ))
  set A₀ : ℝ≥0∞ :=
    K * (ENNReal.ofReal (2 ^ b₀) * C₀ * B₀ + ENNReal.ofReal (2 ^ b₁) * C₁ * B₁ * D₁ * D₀)
  set A₁ : ℝ≥0∞ := K * (ENNReal.ofReal (2 ^ b₁) * C₁ * B₁ * D₂)
  set H₀C : ℝ≥0∞ := ENNReal.ofReal (r₀⁻¹ ^ (1 / δ))
  set H₁C : ℝ≥0∞ := ENNReal.ofReal (r₁⁻¹ ^ (1 / δ))
  set Cscale : ℝ≥0∞ := if r = ∞ then 1 else ENNReal.ofReal (|σ|⁻¹ ^ (1 / r.toReal))
  set C : ℝ≥0∞ := max 1 (K * (Cscale * (A₀ * H₀C + A₁ * H₁C)))
  have hB₁_nt : B₁ ≠ ∞ := by dsimp only [B₁]; split_ifs <;> simp
  have hD₁_nt : D₁ ≠ ∞ := by dsimp only [D₁]; split_ifs <;> simp
  have hD₂_nt : D₂ ≠ ∞ := by dsimp only [D₂]; split_ifs <;> simp
  have hCscale_nt : Cscale ≠ ∞ := by dsimp only [Cscale]; split_ifs <;> simp
  have hA₀_nt : A₀ ≠ ∞ := by dsimp only [A₀]; finiteness
  have hA₁_nt : A₁ ≠ ∞ := by dsimp only [A₁]; finiteness
  have hC_nt : C ≠ ∞ := by dsimp only [C]; finiteness
  refine ⟨C, hC_nt, fun f hf ↦ ?_⟩
  rcases eq_or_ne (eLorentzNorm f p r μ) ∞ with hinf | hfin
  · rw [hinf, ENNReal.mul_top (zero_lt_one.trans_le (le_max_left 1 _)).ne']; exact le_top
  rcases eq_or_ne (eLorentzNorm f p r μ) 0 with hzero | _
  · have hLp0 : eLpNorm f p₀ μ = 0 := by
      rw [← eLorentzNorm_same_eq_eLpNorm hf p₀]
      exact eLorentzNorm_eq_zero_of_ae_enorm_eq_zero
        (ae_enorm_eq_zero_of_eLorentzNorm_eq_zero hp0 hr0 hzero) p₀ p₀
    have hT0 : eLorentzNorm (T f) q₀ ∞ ν = 0 := by
      have := hT₀ f (memLp_iff.2 (by rw [hLp0]; exact ENNReal.zero_lt_top))
      rw [hLp0, mul_zero] at this; exact le_antisymm this zero_le
    rw [eLorentzNorm_eq_zero_of_ae_enorm_eq_zero
      (ae_enorm_eq_zero_of_eLorentzNorm_eq_zero hq₀0 ENNReal.top_ne_zero hT0)]
    exact zero_le
  set g : α → E := hf.mk f
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hg_norm_eq : eLorentzNorm g p r μ = eLorentzNorm f p r μ :=
    eLorentzNorm_congr_ae hf.ae_eq_mk.symm p r
  have hTf_le_Tg : eLorentzNorm (T f) q r ν ≤ K * eLorentzNorm (T g) q r ν := by
    have hdiff_ae : f - g =ᵐ[μ] 0 := hf.ae_eq_mk.mono fun x hx ↦ by
      change f x - g x = 0; rw [hx]; exact sub_self _
    have hdiff_Lp : eLpNorm (f - g) p₀ μ = 0 := by rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_zero]
    have hTdiff0 : eLorentzNorm (T (f - g)) q₀ ∞ ν = 0 := by
      have := hT₀ (f - g) (memLp_iff.2 (by rw [hdiff_Lp]; exact ENNReal.zero_lt_top))
      rw [hdiff_Lp, mul_zero] at this; exact le_antisymm this zero_le
    have hTdiff_ae := ae_enorm_eq_zero_of_eLorentzNorm_eq_zero hq₀0 ENNReal.top_ne_zero hTdiff0
    have hql_fg := hql g (f - g) hg_sm.aestronglyMeasurable (hf.sub hg_sm.aestronglyMeasurable)
    rw [show g + (f - g) = f by ext x; simp] at hql_fg
    refine eLorentzNorm_mono_const_mul_ae ?_ q r
    filter_upwards [hql_fg, hTdiff_ae] with y hy hy0
    simpa [hy0] using hy
  set M : ℝ≥0∞ := eLorentzNorm g p ∞ μ
  have hM_lt_top : M < ∞ := by
    have hleM : M ≤ ENNReal.ofReal ((r.toReal / p.toReal) ^ ((r⁻¹).toReal - (∞⁻¹).toReal)) *
        eLorentzNorm g p r μ := by
      rcases eq_or_ne r ∞ with rfl | _
      · simp [M]
      · exact eLorentzNorm_le_of_exponent_le g hp0 hptop hr0 le_top μ
    exact hleM.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [hg_norm_eq]; exact lt_top_iff_ne_top.2 hfin))
  have hrearr_le_M : ∀ u : ℝ, 0 < u →
      decreasingRearrangement g μ u ≤ ENNReal.ofReal u ^ (-a) * M :=
    fun _ hu ↦ decreasingRearrangement_le_rpow_mul_eLorentzNorm_top g hp0 hu
  let h₀ : ℝ → ℝ≥0∞ := fun u ↦
    (ENNReal.ofReal u ^ a₀ * decreasingRearrangement g μ u) ^ δ * (ENNReal.ofReal u)⁻¹
  let h₁ : ℝ → ℝ≥0∞ := fun u ↦ (ENNReal.ofReal u ^ a₁ * decreasingRearrangement g μ u) ^ δ
  have hh₀_meas : Measurable h₀ :=
    (((ENNReal.measurable_ofReal.pow_const _).mul
      (measurable_decreasingRearrangement g μ)).pow_const _).mul ENNReal.measurable_ofReal.fun_inv
  have hh₁_meas : Measurable h₁ :=
    ((ENNReal.measurable_ofReal.pow_const _).mul
      (measurable_decreasingRearrangement g μ)).pow_const _
  let F₀ : ℝ → ℝ≥0∞ := fun v ↦ (ENNReal.ofReal v ^ (-r₀) * ∫⁻ u in Ioo (0 : ℝ) v, h₀ u) ^ (1 / δ)
  let F₁ : ℝ → ℝ≥0∞ := fun v ↦
    (ENNReal.ofReal v ^ r₁ * ∫⁻ u in Ioi v, h₁ u * (ENNReal.ofReal u)⁻¹) ^ (1 / δ)
  have hpointwise : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal t ^ b * decreasingRearrangement (T g) ν t ≤
        A₀ * F₀ (t ^ σ) + A₁ * F₁ (t ^ σ) := by
    intro t ht
    have ht_ne0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
    set s : ℝ := t ^ σ
    have hs : 0 < s := Real.rpow_pos_of_pos ht σ
    have hs_ne0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
    have hs_eq : ENNReal.ofReal s = ENNReal.ofReal t ^ σ := (ENNReal.ofReal_rpow_of_pos ht).symm
    set γ : ℝ≥0∞ := decreasingRearrangement g μ s
    have hγ_lt_top : γ < ∞ := (hrearr_le_M s hs).trans_lt (ENNReal.mul_lt_top
      (lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero hs_ne0 ENNReal.ofReal_ne_top))
        hM_lt_top)
    set A : Set α := {x | γ < ‖g x‖ₑ}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hg_sm.eNorm
    set g₀ : α → E := A.indicator g; set g₁ : α → E := Aᶜ.indicator g
    have hg₀_sm : StronglyMeasurable g₀ := hg_sm.indicator hA
    have hg₁_sm : StronglyMeasurable g₁ := hg_sm.indicator hA.compl
    have hg₀_le : ∀ u, decreasingRearrangement g₀ μ u ≤ decreasingRearrangement g μ u :=
      decreasingRearrangement_mono fun x ↦ by by_cases hx : x ∈ A <;> simp [g₀, hx]
    have hg₀_zero : ∀ u, s ≤ u → decreasingRearrangement g₀ μ u = 0 := fun u hsu ↦
      le_antisymm ((decreasingRearrangement_le_iff (t := 0)).2 <| by
        calc distributionFn g₀ μ 0 = μ {x | 0 < ‖g₀ x‖ₑ} := distributionFn_def g₀ μ 0
          _ ≤ μ A := measure_mono fun x hx ↦ by by_contra hnx; simp [g₀, hnx] at hx
          _ = distributionFn g μ γ := (distributionFn_def g μ γ).symm
          _ ≤ ENNReal.ofReal s := decreasingRearrangement_le_iff.1 le_rfl
          _ ≤ ENNReal.ofReal u := ENNReal.ofReal_le_ofReal hsu) zero_le
    have hg₁_le : ∀ u, decreasingRearrangement g₁ μ u ≤ decreasingRearrangement g μ u :=
      decreasingRearrangement_mono fun x ↦ by by_cases hx : x ∈ A <;> simp [g₁, hx]
    have hg₁_le_γ_pt : ∀ x, ‖g₁ x‖ₑ ≤ γ := fun x ↦ by
      by_cases hx : x ∈ A
      · simp [g₁, hx]
      · simp only [g₁, indicator_of_mem (mem_compl hx)]; exact le_of_not_gt hx
    have hg₁_le_γ : ∀ u, decreasingRearrangement g₁ μ u ≤ γ := fun u ↦ by
      rw [decreasingRearrangement_le_iff, distributionFn_def,
        eq_empty_of_forall_notMem (s := {x | γ < ‖g₁ x‖ₑ})
          fun x hx ↦ not_lt_of_ge (hg₁_le_γ_pt x) hx]
      simp
    set I₀ : ℝ≥0∞ := ∫⁻ u in Ioo (0 : ℝ) s, h₀ u
    have hI₀_lt_top : I₀ < ∞ := by
      have hle : I₀ ≤ ∫⁻ u in Ioo (0 : ℝ) s, ENNReal.ofReal (u ^ (r₀ - 1)) * M ^ δ :=
        setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu ↦ by
          calc h₀ u
              ≤ (ENNReal.ofReal u ^ a₀ * (ENNReal.ofReal u ^ (-a) * M)) ^ δ *
                  (ENNReal.ofReal u)⁻¹ :=
                mul_le_mul_left (ENNReal.rpow_le_rpow
                  (mul_le_mul_right (hrearr_le_M u hu.1) _) hδpos.le) _
            _ = ENNReal.ofReal (u ^ (r₀ - 1)) * M ^ δ := by
                rw [← mul_assoc,
                  ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hu.1).ne' ENNReal.ofReal_ne_top,
                  ofReal_rpow_mul_pow_mul_inv hu.1 hδpos.le,
                  show δ * (a₀ + -a) - 1 = r₀ - 1 by dsimp only [r₀]; ring])
      refine hle.trans_lt ?_
      rw [lintegral_mul_const _ (measurable_ofReal_rpow _),
        TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hs.le]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hδpos.le hM_lt_top.ne)
    have hγ_absorb : ENNReal.ofReal s ^ a₀ * γ ≤ D₀ * I₀ ^ (1 / δ) := by
      have hlow : ENNReal.ofReal (s ^ (δ * a₀) / (δ * a₀)) * γ ^ δ ≤ I₀ := by
        have hint := TauCeti.lintegral_ofReal_rpow_Ioo (s := δ * a₀ - 1)
          (by linarith [mul_pos hδpos ha₀pos]) hs.le
        rw [sub_add_cancel] at hint
        rw [← hint, ← lintegral_mul_const _ (measurable_ofReal_rpow _)]
        refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu ↦ ?_)
        rw [← ofReal_rpow_mul_pow_mul_inv hu.1 hδpos.le]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow
          (mul_le_mul_right (antitone_decreasingRearrangement g μ hu.2.le) _) hδpos.le) _
      have hmul : (ENNReal.ofReal s ^ a₀ * γ) ^ δ ≤ ENNReal.ofReal (δ * a₀) * I₀ :=
        calc (ENNReal.ofReal s ^ a₀ * γ) ^ δ
            = ENNReal.ofReal (δ * a₀) * (ENNReal.ofReal (s ^ (δ * a₀) / (δ * a₀)) * γ ^ δ) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_pos hδpos ha₀pos).le,
                mul_div_cancel₀ _ (mul_pos hδpos ha₀pos).ne',
                ENNReal.mul_rpow_of_nonneg _ _ hδpos.le, ← ENNReal.rpow_mul,
                mul_comm a₀ δ, ENNReal.ofReal_rpow_of_pos hs]
          _ ≤ ENNReal.ofReal (δ * a₀) * I₀ := mul_le_mul_right hlow _
      have hrpow := ENNReal.rpow_le_rpow hmul (one_div_nonneg.2 hδpos.le)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hδpos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hδpos.le),
        ENNReal.ofReal_rpow_of_pos (mul_pos hδpos ha₀pos)] at hrpow
    have hg₀_Lp : eLpNorm g₀ p₀ μ ≤ B₀ * I₀ ^ (1 / δ) := by
      rw [← eLorentzNorm_same_eq_eLpNorm hg₀_sm.aestronglyMeasurable p₀]
      refine (eLorentzNorm_le_of_exponent_le g₀ hp₀0 hp₀top hδe0 hδe_le_p₀ μ).trans
        (mul_le_mul_right ?_ _)
      rw [eLorentzNorm_def, MeasureTheory.eLorentzNorm_eq_lintegral_rpow _ hp₀0 hδe0 hδetop,
        hδe_toReal, hδe_inv_toReal]
      refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hδpos.le)
      rw [← Ioc_union_Ioi_eq_Ioi hs.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
      have htail0 : ∫⁻ u in Ioi s,
          (ENNReal.ofReal u ^ a₀ * μ.decreasingRearrangement (‖g₀ ·‖ₑ) u) ^ δ *
            (ENNReal.ofReal u)⁻¹ = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ by
          rw [← decreasingRearrangement_def, hg₀_zero u hu.le, mul_zero,
            ENNReal.zero_rpow_of_pos hδpos, zero_mul])]
        simp
      rw [htail0, add_zero, ← setLIntegral_congr Ioo_ae_eq_Ioc]
      exact setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u _ ↦ by
        rw [← decreasingRearrangement_def]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right (hg₀_le u) _) hδpos.le) _)
    have hg₀_mem : MemLp g₀ p₀ μ := memLp_iff.2 (hg₀_Lp.trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hδpos.le)
        hI₀_lt_top.ne)))
    have hts_swap : ENNReal.ofReal t ^ (-b₁) * ENNReal.ofReal s ^ a₁ =
        ENNReal.ofReal t ^ (-b₀) * ENNReal.ofReal s ^ a₀ := by
      rw [hs_eq, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add _ _ ht_ne0 ENNReal.ofReal_ne_top,
        ← ENNReal.rpow_add _ _ ht_ne0 ENNReal.ofReal_ne_top,
        show -b₁ + σ * a₁ = -b₀ + σ * a₀ by linarith [hσ_mul]]
    have htb₀ : ENNReal.ofReal t ^ b * ENNReal.ofReal t ^ (-b₀) = ENNReal.ofReal s ^ (a - a₀) := by
      rw [← ENNReal.rpow_add _ _ ht_ne0 ENNReal.ofReal_ne_top, hs_eq, ← ENNReal.rpow_mul,
        show b + -b₀ = σ * (a - a₀) by linarith [hσ_b₀]]
    have htb₁ : ENNReal.ofReal t ^ b * ENNReal.ofReal t ^ (-b₁) = ENNReal.ofReal s ^ (a - a₁) := by
      rw [← ENNReal.rpow_add _ _ ht_ne0 ENNReal.ofReal_ne_top, hs_eq, ← ENNReal.rpow_mul,
        show b + -b₁ = σ * (a - a₁) by linarith [hσ_b₁]]
    set I₁ : ℝ≥0∞ := ∫⁻ u in Ioi s, h₁ u * (ENNReal.ofReal u)⁻¹
    have hg₁_mem_and_bound : MemLp g₁ p₁ μ ∧
        ENNReal.ofReal t ^ (-b₁) * eLpNorm g₁ p₁ μ ≤
          B₁ * D₁ * D₀ * (ENNReal.ofReal t ^ (-b₀) * I₀ ^ (1 / δ)) +
            B₁ * D₂ * (ENNReal.ofReal t ^ (-b₁) * I₁ ^ (1 / δ)) := by
      rcases eq_or_ne p₁ ∞ with rfl | hp₁top
      · have hg₁_Lp : eLpNorm g₁ ∞ μ ≤ γ := by
          rw [eLpNorm_exponent_top hg₁_sm.aestronglyMeasurable]
          exact essSup_le_of_ae_le γ (.of_forall hg₁_le_γ_pt)
        refine ⟨memLp_iff.2 (hg₁_Lp.trans_lt hγ_lt_top), ?_⟩
        simp only [B₁, D₁, D₂, ↓reduceIte, one_mul, mul_zero, zero_mul, add_zero]
        calc ENNReal.ofReal t ^ (-b₁) * eLpNorm g₁ ∞ μ
            ≤ ENNReal.ofReal t ^ (-b₁) * γ := mul_le_mul_right hg₁_Lp _
          _ = ENNReal.ofReal t ^ (-b₁) * ENNReal.ofReal s ^ a₁ * γ := by simp [a₁]
          _ = ENNReal.ofReal t ^ (-b₀) * (ENNReal.ofReal s ^ a₀ * γ) := by rw [hts_swap, mul_assoc]
          _ ≤ ENNReal.ofReal t ^ (-b₀) * (D₀ * I₀ ^ (1 / δ)) := mul_le_mul_right hγ_absorb _
          _ = D₀ * (ENNReal.ofReal t ^ (-b₀) * I₀ ^ (1 / δ)) := by ring
      · have hp₁pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁0 hp₁top
        have ha₁pos : 0 < a₁ := by
          change 0 < (p₁⁻¹).toReal; rw [ENNReal.toReal_inv]; exact inv_pos.2 hp₁pos
        have hI₁_lt_top : I₁ < ∞ := by
          have hle : I₁ ≤ ∫⁻ u in Ioi s, ENNReal.ofReal (u ^ (-r₁ - 1)) * M ^ δ :=
            setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun u hu ↦ by
              have hu0 : 0 < u := lt_trans hs hu
              calc h₁ u * (ENNReal.ofReal u)⁻¹
                  ≤ (ENNReal.ofReal u ^ a₁ * (ENNReal.ofReal u ^ (-a) * M)) ^ δ *
                      (ENNReal.ofReal u)⁻¹ :=
                    mul_le_mul_left (ENNReal.rpow_le_rpow
                      (mul_le_mul_right (hrearr_le_M u hu0) _) hδpos.le) _
                _ = ENNReal.ofReal (u ^ (-r₁ - 1)) * M ^ δ := by
                    rw [← mul_assoc,
                      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hu0).ne' ENNReal.ofReal_ne_top,
                      ofReal_rpow_mul_pow_mul_inv hu0 hδpos.le,
                      show δ * (a₁ + -a) - 1 = -r₁ - 1 by dsimp only [r₁]; ring])
          refine hle.trans_lt ?_
          rw [lintegral_mul_const _ (measurable_ofReal_rpow _),
            TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hs]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.rpow_lt_top_of_nonneg hδpos.le hM_lt_top.ne)
        have hB₁_eq : B₁ = ENNReal.ofReal ((δe.toReal / p₁.toReal) ^ ((δe⁻¹).toReal - a₁)) := by
          simp [B₁, hp₁top]
        have hD₁_eq : D₁ = ENNReal.ofReal ((2 ^ (1 / δ)) * ((δ * a₁)⁻¹ ^ (1 / δ))) := by
          simp [D₁, hp₁top]
        have hD₂_eq : D₂ = ENNReal.ofReal (2 ^ (1 / δ)) := by simp [D₂, hp₁top]
        have hg₁_Lp : eLpNorm g₁ p₁ μ ≤
            B₁ * (D₁ * (ENNReal.ofReal s ^ a₁ * γ) + D₂ * I₁ ^ (1 / δ)) := by
          rw [← eLorentzNorm_same_eq_eLpNorm hg₁_sm.aestronglyMeasurable p₁]
          refine (eLorentzNorm_le_of_exponent_le g₁ hp₁0 hp₁top hδe0 (hδe_le_p₀.trans hplt.le)
            μ).trans ?_
          rw [← hB₁_eq]
          refine mul_le_mul_right ?_ _
          rw [eLorentzNorm_def, MeasureTheory.eLorentzNorm_eq_lintegral_rpow _ hp₁0 hδe0 hδetop,
            hδe_toReal, hδe_inv_toReal, ← Ioc_union_Ioi_eq_Ioi hs.le,
            lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
            ← setLIntegral_congr Ioo_ae_eq_Ioc]
          have hhead : ∫⁻ u in Ioo (0 : ℝ) s,
              (ENNReal.ofReal u ^ a₁ * μ.decreasingRearrangement (‖g₁ ·‖ₑ) u) ^ δ *
                (ENNReal.ofReal u)⁻¹ ≤
              ENNReal.ofReal (δ * a₁)⁻¹ * (ENNReal.ofReal s ^ a₁ * γ) ^ δ := by
            have hhead_le : ∫⁻ u in Ioo (0 : ℝ) s,
                (ENNReal.ofReal u ^ a₁ * μ.decreasingRearrangement (‖g₁ ·‖ₑ) u) ^ δ *
                  (ENNReal.ofReal u)⁻¹ ≤
                ∫⁻ u in Ioo (0 : ℝ) s, ENNReal.ofReal (u ^ (δ * a₁ - 1)) * γ ^ δ :=
              setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu ↦ by
                rw [← decreasingRearrangement_def, ← ofReal_rpow_mul_pow_mul_inv hu.1 hδpos.le]
                exact mul_le_mul_left (ENNReal.rpow_le_rpow
                  (mul_le_mul_right (hg₁_le_γ u) _) hδpos.le) _)
            refine hhead_le.trans_eq ?_
            rw [lintegral_mul_const _ (measurable_ofReal_rpow _),
              TauCeti.lintegral_ofReal_rpow_Ioo (by linarith [mul_pos hδpos ha₁pos]) hs.le,
              sub_add_cancel, div_eq_mul_inv, mul_comm (s ^ (δ * a₁)),
              ENNReal.ofReal_mul (inv_nonneg.2 (mul_pos hδpos ha₁pos).le), mul_assoc,
              ← ENNReal.ofReal_rpow_of_pos hs, mul_comm δ a₁, ENNReal.rpow_mul,
              ENNReal.mul_rpow_of_nonneg _ _ hδpos.le]
          have htail : ∫⁻ u in Ioi s,
              (ENNReal.ofReal u ^ a₁ * μ.decreasingRearrangement (‖g₁ ·‖ₑ) u) ^ δ *
                (ENNReal.ofReal u)⁻¹ ≤ I₁ :=
            setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun u _ ↦ by
              rw [← decreasingRearrangement_def]
              exact mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right (hg₁_le u) _)
                hδpos.le) _)
          calc (_ + _) ^ (1 / δ)
              ≤ (ENNReal.ofReal (δ * a₁)⁻¹ * (ENNReal.ofReal s ^ a₁ * γ) ^ δ + I₁) ^ (1 / δ) :=
                ENNReal.rpow_le_rpow (add_le_add hhead htail) (one_div_nonneg.2 hδpos.le)
            _ ≤ ENNReal.ofReal (2 ^ (1 / δ)) *
                  ((ENNReal.ofReal (δ * a₁)⁻¹ * (ENNReal.ofReal s ^ a₁ * γ) ^ δ) ^ (1 / δ) +
                    I₁ ^ (1 / δ)) := add_rpow_le_two_rpow_mul (one_div_nonneg.2 hδpos.le)
            _ = D₁ * (ENNReal.ofReal s ^ a₁ * γ) + D₂ * I₁ ^ (1 / δ) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hδpos.le),
                  ← ENNReal.rpow_mul, mul_one_div_cancel hδpos.ne', ENNReal.rpow_one,
                  ENNReal.ofReal_rpow_of_pos (inv_pos.2 (mul_pos hδpos ha₁pos)), mul_add,
                  ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
                  hD₁_eq, hD₂_eq]
        refine ⟨memLp_iff.2 (hg₁_Lp.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hB₁_nt)
          (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hD₁_nt)
            (ENNReal.mul_lt_top (lt_top_iff_ne_top.2
              (ENNReal.rpow_ne_top_of_ne_zero hs_ne0 ENNReal.ofReal_ne_top)) hγ_lt_top),
            ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hD₂_nt)
              (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hδpos.le) hI₁_lt_top.ne)⟩))), ?_⟩
        calc ENNReal.ofReal t ^ (-b₁) * eLpNorm g₁ p₁ μ
            ≤ ENNReal.ofReal t ^ (-b₁) *
                (B₁ * (D₁ * (ENNReal.ofReal s ^ a₁ * γ) + D₂ * I₁ ^ (1 / δ))) :=
              mul_le_mul_right hg₁_Lp _
          _ = B₁ * D₁ * (ENNReal.ofReal t ^ (-b₀) * (ENNReal.ofReal s ^ a₀ * γ)) +
                B₁ * D₂ * (ENNReal.ofReal t ^ (-b₁) * I₁ ^ (1 / δ)) := by
              rw [show ENNReal.ofReal t ^ (-b₁) *
                  (B₁ * (D₁ * (ENNReal.ofReal s ^ a₁ * γ) + D₂ * I₁ ^ (1 / δ))) =
                B₁ * D₁ * (ENNReal.ofReal t ^ (-b₁) * ENNReal.ofReal s ^ a₁ * γ) +
                  B₁ * D₂ * (ENNReal.ofReal t ^ (-b₁) * I₁ ^ (1 / δ)) by ring,
                hts_swap, mul_assoc (ENNReal.ofReal t ^ (-b₀))]
          _ ≤ B₁ * D₁ * (ENNReal.ofReal t ^ (-b₀) * (D₀ * I₀ ^ (1 / δ))) +
                B₁ * D₂ * (ENNReal.ofReal t ^ (-b₁) * I₁ ^ (1 / δ)) :=
              add_le_add_left (mul_le_mul_right (mul_le_mul_right hγ_absorb _) _) _
          _ = B₁ * D₁ * D₀ * (ENNReal.ofReal t ^ (-b₀) * I₀ ^ (1 / δ)) +
                B₁ * D₂ * (ENNReal.ofReal t ^ (-b₁) * I₁ ^ (1 / δ)) := by ring
    have hweak_at : ∀ {u : α → E} {pu qu Cu : ℝ≥0∞}, qu ≠ 0 →
        IsWeakType T μ ν pu qu Cu → MemLp u pu μ →
        decreasingRearrangement (T u) ν (t / 2) ≤
          ENNReal.ofReal (2 ^ (qu⁻¹).toReal) * Cu *
            ENNReal.ofReal t ^ (-(qu⁻¹).toReal) * eLpNorm u pu μ :=
      fun {u pu qu Cu} hqu0 hTu hmemu ↦ by
      have hinv : ENNReal.ofReal (t / 2) ^ (-(qu⁻¹).toReal) =
          ENNReal.ofReal (2 ^ (qu⁻¹).toReal) * ENNReal.ofReal t ^ (-(qu⁻¹).toReal) := by
        rw [ENNReal.ofReal_rpow_of_pos (half_pos ht), Real.div_rpow ht.le zero_le_two,
          div_eq_mul_inv, Real.rpow_neg zero_le_two, inv_inv, mul_comm,
          ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ← ENNReal.ofReal_rpow_of_pos ht]
      calc decreasingRearrangement (T u) ν (t / 2)
          ≤ ENNReal.ofReal (t / 2) ^ (-(qu⁻¹).toReal) * eLorentzNorm (T u) qu ∞ ν :=
            decreasingRearrangement_le_rpow_mul_eLorentzNorm_top (T u) hqu0 (half_pos ht)
        _ ≤ ENNReal.ofReal (t / 2) ^ (-(qu⁻¹).toReal) * (Cu * eLpNorm u pu μ) :=
            mul_le_mul_right (hTu u hmemu) _
        _ = ENNReal.ofReal (2 ^ (qu⁻¹).toReal) * Cu *
              ENNReal.ofReal t ^ (-(qu⁻¹).toReal) * eLpNorm u pu μ := by rw [hinv]; ring
    have hql_split := hql g₀ g₁ hg₀_sm.aestronglyMeasurable hg₁_sm.aestronglyMeasurable
    rw [show g₀ + g₁ = g by ext x; by_cases hx : x ∈ A <;> simp [g₀, g₁, hx]] at hql_split
    have hF₀_eq : ENNReal.ofReal s ^ (a - a₀) * I₀ ^ (1 / δ) = F₀ s := by
      dsimp only [F₀]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hδpos.le), ← ENNReal.rpow_mul,
        show -r₀ * (1 / δ) = a - a₀ by dsimp only [r₀]; field_simp [hδpos.ne']; ring]
    have hF₁_eq : ENNReal.ofReal s ^ (a - a₁) * I₁ ^ (1 / δ) = F₁ s := by
      dsimp only [F₁]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hδpos.le), ← ENNReal.rpow_mul,
        show r₁ * (1 / δ) = a - a₁ by dsimp only [r₁]; field_simp [hδpos.ne']]
    calc ENNReal.ofReal t ^ b * decreasingRearrangement (T g) ν t
        ≤ ENNReal.ofReal t ^ b * (K * (decreasingRearrangement (T g₀) ν (t / 2) +
            decreasingRearrangement (T g₁) ν (t / 2))) :=
          mul_le_mul_right (decreasingRearrangement_le_mul_add_of_ae_le hql_split ht) _
      _ ≤ ENNReal.ofReal t ^ b *
            (K * (ENNReal.ofReal (2 ^ b₀) * C₀ * ENNReal.ofReal t ^ (-b₀) * eLpNorm g₀ p₀ μ +
              ENNReal.ofReal (2 ^ b₁) * C₁ * ENNReal.ofReal t ^ (-b₁) * eLpNorm g₁ p₁ μ)) :=
          mul_le_mul_right (mul_le_mul_right (add_le_add (hweak_at hq₀0 hT₀ hg₀_mem)
            (hweak_at hq₁0 hT₁ hg₁_mem_and_bound.1)) _) _
      _ ≤ ENNReal.ofReal t ^ b *
            (K * (ENNReal.ofReal (2 ^ b₀) * C₀ * ENNReal.ofReal t ^ (-b₀) * (B₀ * I₀ ^ (1 / δ)) +
              ENNReal.ofReal (2 ^ b₁) * C₁ *
                (B₁ * D₁ * D₀ * (ENNReal.ofReal t ^ (-b₀) * I₀ ^ (1 / δ)) +
                  B₁ * D₂ * (ENNReal.ofReal t ^ (-b₁) * I₁ ^ (1 / δ))))) :=
          mul_le_mul_right (mul_le_mul_right (add_le_add (mul_le_mul_right hg₀_Lp _) (by
            rw [mul_assoc (ENNReal.ofReal (2 ^ b₁) * C₁)]
            exact mul_le_mul_right hg₁_mem_and_bound.2 _)) _) _
      _ = A₀ * (ENNReal.ofReal t ^ b * ENNReal.ofReal t ^ (-b₀) * I₀ ^ (1 / δ)) +
            A₁ * (ENNReal.ofReal t ^ b * ENNReal.ofReal t ^ (-b₁) * I₁ ^ (1 / δ)) := by
          dsimp only [A₀, A₁]; ring
      _ = A₀ * F₀ s + A₁ * F₁ s := by rw [htb₀, htb₁, hF₀_eq, hF₁_eq]
  have hh₀_rhs : ∀ u ∈ Ioi (0 : ℝ),
      ENNReal.ofReal u ^ (1 - r₀) * h₀ u =
        (ENNReal.ofReal u ^ a * decreasingRearrangement g μ u) ^ δ := fun u hu ↦ by
    dsimp only [h₀]
    rw [ofReal_rpow_mul_pow_mul_inv hu hδpos.le, ← ENNReal.ofReal_rpow_of_pos hu, ← mul_assoc,
      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top,
      ENNReal.mul_rpow_of_nonneg _ _ hδpos.le, ← ENNReal.rpow_mul]
    congr 2; dsimp only [r₀]; ring
  have hh₁_rhs : ∀ u ∈ Ioi (0 : ℝ),
      ENNReal.ofReal u ^ r₁ * h₁ u =
        (ENNReal.ofReal u ^ a * decreasingRearrangement g μ u) ^ δ := fun u hu ↦ by
    dsimp only [h₁]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hδpos.le, ENNReal.mul_rpow_of_nonneg _ _ hδpos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← mul_assoc,
      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top]
    congr 2; dsimp only [r₁]; ring
  have hTg_bound : eLorentzNorm (T g) q r ν ≤ Cscale * (A₀ * H₀C + A₁ * H₁C) *
      eLorentzNorm g p r μ := by
    rcases eq_or_ne r ∞ with rfl | hrtop
    · rw [show Cscale = 1 by simp [Cscale], one_mul, eLorentzNorm_def,
        MeasureTheory.eLorentzNorm_top_right _ hq0]
      refine iSup₂_le fun t ht ↦ ?_
      rw [← decreasingRearrangement_def]
      refine (hpointwise t ht).trans ?_
      have hs : 0 < t ^ σ := Real.rpow_pos_of_pos ht σ
      have hsup_g : ∀ u ∈ Ioi (0 : ℝ), (ENNReal.ofReal u ^ a * decreasingRearrangement g μ u) ^ δ ≤
          eLorentzNorm g p ∞ μ ^ δ := fun u hu ↦ ENNReal.rpow_le_rpow (by
        rw [eLorentzNorm_def, MeasureTheory.eLorentzNorm_top_right _ hp0,
          decreasingRearrangement_def]
        exact le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) ↦
          ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖g ·‖ₑ) s) u hu) hδpos.le
      have hF₀_le : F₀ (t ^ σ) ≤ H₀C * eLorentzNorm g p ∞ μ :=
        (ENNReal.rpow_le_rpow ((le_iSup₂ (f := fun v (_ : v ∈ Ioi (0 : ℝ)) ↦
          ENNReal.ofReal v ^ (-r₀) * ∫⁻ u in Ioo (0 : ℝ) v, h₀ u) (t ^ σ) hs).trans
          ((hardy_iSup_Ioi_le h₀ hr₀pos).trans (mul_le_mul_right
            (iSup₂_le fun u hu ↦ by rw [hh₀_rhs u hu]; exact hsup_g u hu) _)))
          (one_div_nonneg.2 hδpos.le)).trans_eq (by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hδpos.le), ← ENNReal.rpow_mul,
            mul_one_div_cancel hδpos.ne', ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_pos (inv_pos.2 hr₀pos)])
      have hF₁_le : F₁ (t ^ σ) ≤ H₁C * eLorentzNorm g p ∞ μ :=
        (ENNReal.rpow_le_rpow ((le_iSup₂ (f := fun v (_ : v ∈ Ioi (0 : ℝ)) ↦
          ENNReal.ofReal v ^ r₁ * ∫⁻ u in Ioi v, h₁ u * (ENNReal.ofReal u)⁻¹) (t ^ σ) hs).trans
          ((hardy_conj_iSup_Ioi_le h₁ hr₁pos).trans (mul_le_mul_right
            (iSup₂_le fun u hu ↦ by rw [hh₁_rhs u hu]; exact hsup_g u hu) _)))
          (one_div_nonneg.2 hδpos.le)).trans_eq (by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hδpos.le), ← ENNReal.rpow_mul,
            mul_one_div_cancel hδpos.ne', ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_pos (inv_pos.2 hr₁pos)])
      exact (add_le_add (mul_le_mul_right hF₀_le _) (mul_le_mul_right hF₁_le _)).trans_eq (by ring)
    · have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr
      have hrpos : 0 < r.toReal := zero_lt_one.trans_le hr1
      have hrinv : (r⁻¹).toReal = 1 / r.toReal := by rw [ENNReal.toReal_inv, one_div]
      set Q : ℝ := r.toReal / δ
      have hQ1 : 1 ≤ Q := (one_le_div hδpos).2 (hδle1.trans hr1)
      have hCscale_eq : Cscale = ENNReal.ofReal (|σ|⁻¹ ^ (1 / r.toReal)) := by simp [Cscale, hrtop]
      have hF₀_meas : Measurable F₀ := by
        refine ((ENNReal.measurable_ofReal.pow_const _).mul ?_).pow_const _
        rw [show (fun v : ℝ ↦ ∫⁻ u in Ioo (0 : ℝ) v, h₀ u) =
            fun v ↦ ∫⁻ u, (Ioo (0 : ℝ) v).indicator h₀ u from
            funext fun v ↦ (lintegral_indicator measurableSet_Ioo _).symm]
        exact Measurable.lintegral_prod_right' ((hh₀_meas.comp measurable_snd).indicator
          ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_fst)))
      have hF₁_meas : Measurable F₁ := by
        refine ((ENNReal.measurable_ofReal.pow_const _).mul ?_).pow_const _
        rw [show (fun v : ℝ ↦ ∫⁻ u in Ioi v, h₁ u * (ENNReal.ofReal u)⁻¹) =
            fun v ↦ ∫⁻ u, (Ioi v).indicator (fun u ↦ h₁ u * (ENNReal.ofReal u)⁻¹) u from
            funext fun v ↦ (lintegral_indicator measurableSet_Ioi _).symm]
        exact Measurable.lintegral_prod_right' (((hh₁_meas.comp measurable_snd).mul
          (ENNReal.measurable_ofReal.comp measurable_snd).fun_inv).indicator
            (measurableSet_lt measurable_fst measurable_snd))
      have hδQ : δ * Q = r.toReal := mul_div_cancel₀ _ hδpos.ne'
      have h1div : 1 / r.toReal = (1 / Q) * (1 / δ) := by
        dsimp only [Q]; field_simp [hδpos.ne', hrpos.ne']
      have hF₀_hardy : (∫⁻ v in Ioi (0 : ℝ), F₀ v ^ r.toReal * (ENNReal.ofReal v)⁻¹) ^
          (1 / r.toReal) ≤ H₀C * eLorentzNorm g p r μ := by
        rw [setLIntegral_congr_fun (g := fun v ↦ (ENNReal.ofReal v ^ (-r₀) *
              ∫⁻ u in Ioo (0 : ℝ) v, h₀ u) ^ Q * (ENNReal.ofReal v)⁻¹) measurableSet_Ioi
              fun v _ ↦ by dsimp only [F₀, Q]; rw [← ENNReal.rpow_mul, one_div_mul_eq_div],
            h1div, ENNReal.rpow_mul]
        refine (ENNReal.rpow_le_rpow (hardy_lintegral_Ioi_le hh₀_meas.aemeasurable hQ1 hr₀pos)
          (one_div_nonneg.2 hδpos.le)).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hδpos.le),
          ENNReal.ofReal_rpow_of_pos (inv_pos.2 hr₀pos), ← ENNReal.rpow_mul, ← h1div, ← hrinv,
          eLorentzNorm_def, MeasureTheory.eLorentzNorm_eq_lintegral_rpow _ hp0 hr0 hrtop]
        exact le_of_eq (congrArg (H₀C * · ^ (r⁻¹).toReal) (setLIntegral_congr_fun measurableSet_Ioi
          fun u hu ↦ by rw [hh₀_rhs u hu, ← ENNReal.rpow_mul, hδQ, decreasingRearrangement_def]))
      have hF₁_hardy : (∫⁻ v in Ioi (0 : ℝ), F₁ v ^ r.toReal * (ENNReal.ofReal v)⁻¹) ^
          (1 / r.toReal) ≤ H₁C * eLorentzNorm g p r μ := by
        rw [setLIntegral_congr_fun (g := fun v ↦ (ENNReal.ofReal v ^ r₁ *
              ∫⁻ u in Ioi v, h₁ u * (ENNReal.ofReal u)⁻¹) ^ Q * (ENNReal.ofReal v)⁻¹)
              measurableSet_Ioi fun v _ ↦ by
                dsimp only [F₁, Q]; rw [← ENNReal.rpow_mul, one_div_mul_eq_div],
            h1div, ENNReal.rpow_mul]
        refine (ENNReal.rpow_le_rpow (hardy_conj_lintegral_Ioi_le hh₁_meas.aemeasurable hQ1 hr₁pos)
          (one_div_nonneg.2 hδpos.le)).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hδpos.le),
          ENNReal.ofReal_rpow_of_pos (inv_pos.2 hr₁pos), ← ENNReal.rpow_mul, ← h1div, ← hrinv,
          eLorentzNorm_def, MeasureTheory.eLorentzNorm_eq_lintegral_rpow _ hp0 hr0 hrtop]
        exact le_of_eq (congrArg (H₁C * · ^ (r⁻¹).toReal) (setLIntegral_congr_fun measurableSet_Ioi
          fun u hu ↦ by rw [hh₁_rhs u hu, ← ENNReal.rpow_mul, hδQ, decreasingRearrangement_def]))
      have hconst_pull : ∀ (A : ℝ≥0∞) (F : ℝ → ℝ≥0∞), Measurable F →
          (∫⁻ v in Ioi (0 : ℝ), (A * F v) ^ r.toReal * (ENNReal.ofReal v)⁻¹) ^ (1 / r.toReal) =
            A * (∫⁻ v in Ioi (0 : ℝ), F v ^ r.toReal * (ENNReal.ofReal v)⁻¹) ^ (1 / r.toReal) :=
        fun A F hFm ↦ by
          rw [setLIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hrpos.le, mul_assoc]),
            lintegral_const_mul (A ^ r.toReal) (f := fun v ↦ F v ^ r.toReal * (ENNReal.ofReal v)⁻¹)
              ((hFm.pow_const _).mul ENNReal.measurable_ofReal.fun_inv),
            ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hrpos.le),
            ← ENNReal.rpow_mul, mul_one_div_cancel hrpos.ne', ENNReal.rpow_one]
      have hmax0 : max (1 / r.toReal - 1) 0 = 0 :=
        max_eq_right (sub_nonpos.2 ((div_le_one hrpos).2 hr1))
      rw [eLorentzNorm_def, MeasureTheory.eLorentzNorm_eq_lintegral_rpow _ hq0 hr0 hrtop, hrinv]
      calc (∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t ^ b * ν.decreasingRearrangement (‖T g ·‖ₑ) t) ^
              r.toReal * (ENNReal.ofReal t)⁻¹) ^ (1 / r.toReal)
          ≤ (∫⁻ t in Ioi (0 : ℝ), (A₀ * F₀ (t ^ σ) + A₁ * F₁ (t ^ σ)) ^ r.toReal *
              (ENNReal.ofReal t)⁻¹) ^ (1 / r.toReal) :=
            ENNReal.rpow_le_rpow (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦ by
              rw [← decreasingRearrangement_def]
              exact mul_le_mul_left (ENNReal.rpow_le_rpow (hpointwise t ht) hrpos.le) _))
              (one_div_nonneg.2 hrpos.le)
        _ = Cscale * (∫⁻ v in Ioi (0 : ℝ),
              (A₀ * F₀ v + A₁ * F₁ v) ^ r.toReal * (ENNReal.ofReal v)⁻¹) ^ (1 / r.toReal) := by
            rw [setLIntegral_Ioi_comp_rpow_mul_inv (H := fun v ↦ (A₀ * F₀ v + A₁ * F₁ v) ^ r.toReal)
                (((measurable_const.mul hF₀_meas).add (measurable_const.mul hF₁_meas)).pow_const _)
                hσ_ne, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hrpos.le),
              ENNReal.ofReal_rpow_of_pos (inv_pos.2 (abs_pos.2 hσ_ne)), hCscale_eq]
        _ ≤ Cscale * ((∫⁻ v in Ioi (0 : ℝ), (A₀ * F₀ v) ^ r.toReal * (ENNReal.ofReal v)⁻¹) ^
              (1 / r.toReal) + (∫⁻ v in Ioi (0 : ℝ), (A₁ * F₁ v) ^ r.toReal *
              (ENNReal.ofReal v)⁻¹) ^ (1 / r.toReal)) := mul_le_mul_right
            ((logHaar_Lp_add_le (F := fun v ↦ A₀ * F₀ v) (G := fun v ↦ A₁ * F₁ v)
              (measurable_const.mul hF₀_meas) (measurable_const.mul hF₁_meas) hrpos).trans_eq
                (by rw [hmax0]; simp)) _
        _ ≤ Cscale * (A₀ * (H₀C * eLorentzNorm g p r μ) + A₁ * (H₁C * eLorentzNorm g p r μ)) := by
            rw [hconst_pull A₀ F₀ hF₀_meas, hconst_pull A₁ F₁ hF₁_meas]
            exact mul_le_mul_right
              (add_le_add (mul_le_mul_right hF₀_hardy _) (mul_le_mul_right hF₁_hardy _)) _
        _ = Cscale * (A₀ * H₀C + A₁ * H₁C) * eLorentzNorm g p r μ := by ring
  calc eLorentzNorm (T f) q r ν
      ≤ K * eLorentzNorm (T g) q r ν := hTf_le_Tg
    _ ≤ K * (Cscale * (A₀ * H₀C + A₁ * H₁C) * eLorentzNorm g p r μ) := mul_le_mul_right hTg_bound _
    _ = K * (Cscale * (A₀ * H₀C + A₁ * H₁C)) * eLorentzNorm f p r μ := by rw [hg_norm_eq]; ring
    _ ≤ C * eLorentzNorm f p r μ := mul_le_mul_left (le_max_right 1 _) _

/-- **Off-diagonal Lorentz-scale Marcinkiewicz interpolation theorem.** Let `T` be a quasi-linear
operator of weak types `(p₀, q₀)` and `(p₁, q₁)` with `p₀ ≠ p₁` and `q₀ ≠ q₁`. For every
`θ ∈ (0, 1)` and `1 ≤ r ≤ ∞`, with interpolated exponents
`1/p = (1 - θ)/p₀ + θ/p₁` and `1/q = (1 - θ)/q₀ + θ/q₁`, `T` extends boundedly from
`L^{p, r}(μ)` to `L^{q, r}(ν)`. -/
theorem marcinkiewicz_lorentz_interpolation
    {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [SeminormedAddCommGroup E] [ENorm F]
    {T : (α → E) → β → F} {μ : Measure α} {ν : Measure β}
    {p₀ p₁ q₀ q₁ p q r K C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hpneq : p₀ ≠ p₁)
    (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0) (hqneq : q₀ ≠ q₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hr : 1 ≤ r)
    (hK : K ≠ ∞) (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hql : IsQuasilinear T μ ν K)
    (hT₀ : IsWeakType T μ ν p₀ q₀ C₀)
    (hT₁ : IsWeakType T μ ν p₁ q₁ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → E, AEStronglyMeasurable f μ →
      eLorentzNorm (T f) q r ν ≤ C * eLorentzNorm f p r μ := by
  rcases lt_or_gt_of_ne hpneq with hplt | hpgt
  · exact marcinkiewicz_lorentz_interpolation_of_lt hp₀0 hp₁0 hplt hq₀0 hq₁0 hqneq hθ hr
      hK hC₀ hC₁ hp_eq hq_eq hql hT₀ hT₁
  · have hθ' : 1 - θ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hθ.2, sub_lt_self 1 hθ.1⟩
    have hp_eq' : p⁻¹ = ENNReal.ofReal (1 - (1 - θ)) * p₁⁻¹ + ENNReal.ofReal (1 - θ) * p₀⁻¹ := by
      rw [sub_sub_cancel, add_comm]; exact hp_eq
    have hq_eq' : q⁻¹ = ENNReal.ofReal (1 - (1 - θ)) * q₁⁻¹ + ENNReal.ofReal (1 - θ) * q₀⁻¹ := by
      rw [sub_sub_cancel, add_comm]; exact hq_eq
    exact marcinkiewicz_lorentz_interpolation_of_lt hp₁0 hp₀0 hpgt hq₁0 hq₀0 hqneq.symm hθ' hr
      hK hC₁ hC₀ hp_eq' hq_eq' hql hT₁ hT₀

end Marcinkiewicz

/-! ### 5. Corollaries & Concrete Application to the Hardy–Littlewood Maximal Operator -/

section Corollaries

/-- **Diagonal Lorentz-scale Marcinkiewicz interpolation**: if `T` is quasi-linear and of weak
types `(p₀, p₀)` and `(p₁, p₁)` with `p₀ ≠ p₁`, then `T` maps `L^{p, r}(μ)` boundedly into
`L^{p, r}(ν)` for every interpolated exponent `p` and every `1 ≤ r ≤ ∞`. -/
theorem marcinkiewicz_lorentz_interpolation_diagonal
    {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [SeminormedAddCommGroup E] [ENorm F]
    {T : (α → E) → β → F} {μ : Measure α} {ν : Measure β}
    {p₀ p₁ p r K C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hpneq : p₀ ≠ p₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hr : 1 ≤ r)
    (hK : K ≠ ∞) (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hql : IsQuasilinear T μ ν K)
    (hT₀ : IsWeakType T μ ν p₀ p₀ C₀)
    (hT₁ : IsWeakType T μ ν p₁ p₁ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → E, AEStronglyMeasurable f μ →
      eLorentzNorm (T f) p r ν ≤ C * eLorentzNorm f p r μ :=
  marcinkiewicz_lorentz_interpolation hp₀0 hp₁0 hpneq hp₀0 hp₁0 hpneq hθ hr
    hK hC₀ hC₁ hp_eq hp_eq hql hT₀ hT₁

/-- **Strong `L^p → L^q` Marcinkiewicz interpolation theorem** for `1 ≤ p ≤ q`. -/
theorem marcinkiewicz_lp_interpolation
    {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [SeminormedAddCommGroup E] [TopologicalSpace F] [ContinuousENorm F]
    {T : (α → E) → β → F} {μ : Measure α} {ν : Measure β}
    {p₀ p₁ q₀ q₁ p q K C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hpneq : p₀ ≠ p₁)
    (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0) (hqneq : q₀ ≠ q₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hK : K ≠ ∞) (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hql : IsQuasilinear T μ ν K)
    (hT₀ : IsWeakType T μ ν p₀ q₀ C₀)
    (hT₁ : IsWeakType T μ ν p₁ q₁ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → E,
      AEStronglyMeasurable f μ → AEStronglyMeasurable (T f) ν →
        eLpNorm (T f) q ν ≤ C * eLpNorm f p μ := by
  obtain ⟨C₀', hC₀'_top, hbound⟩ := marcinkiewicz_lorentz_interpolation hp₀0 hp₁0 hpneq
    hq₀0 hq₁0 hqneq hθ hp1 hK hC₀ hC₁ hp_eq hq_eq hql hT₀ hT₁
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp1.trans hpq)).ne'
  have hqtop : q ≠ ∞ := fun hqt ↦ by
    obtain ⟨h0, h1⟩ := (TauCeti.eq_top_iff_of_inv_eq hθ hq_eq).1 hqt
    exact hqneq (h0.trans h1.symm)
  set B : ℝ≥0∞ := ENNReal.ofReal ((p.toReal / q.toReal) ^ ((p⁻¹).toReal - (q⁻¹).toReal))
  refine ⟨B * C₀', ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₀'_top, fun f hf hTf ↦ ?_⟩
  calc eLpNorm (T f) q ν
      = eLorentzNorm (T f) q q ν := (eLorentzNorm_same_eq_eLpNorm hTf q).symm
    _ ≤ B * eLorentzNorm (T f) q p ν :=
        eLorentzNorm_le_of_exponent_le (T f) hq0 hqtop hp0 hpq ν
    _ ≤ B * (C₀' * eLorentzNorm f p p μ) := mul_le_mul_right (hbound f hf) _
    _ = B * C₀' * eLpNorm f p μ := by rw [eLorentzNorm_same_eq_eLpNorm hf p, mul_assoc]

/-- The Hardy–Littlewood maximal operator is quasi-linear with constant `1` on a.e. strongly
measurable functions. -/
theorem isQuasilinear_maximalFunction {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SeminormedAddCommGroup F] (μ : Measure E) :
    IsQuasilinear (TauCeti.maximalFunction μ : (E → F) → E → ℝ≥0∞) μ μ 1 :=
  isQuasilinear_of_sublinear fun f _ hf _ ↦ .of_forall fun x ↦ by
    simpa only [eNorm_eq_self] using TauCeti.maximalFunction_add_le hf.eNorm x

/-- The Hardy–Littlewood maximal operator on a finite-dimensional real normed space with an
additive Haar measure is of weak type `(1, 1)` with constant `4 ^ finrank ℝ E`. -/
theorem isWeakType_one_maximalFunction {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SeminormedAddCommGroup F]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsWeakType (TauCeti.maximalFunction μ : (E → F) → E → ℝ≥0∞) μ μ 1 1
      (4 ^ Module.finrank ℝ E) := by
  intro f hf
  rw [eLorentzNorm_top_right_eq_iSup_distributionFn _ one_ne_zero ENNReal.one_ne_top]
  refine iSup₂_le fun t _ ↦ ?_
  rw [distributionFn_def, inv_one, ENNReal.toReal_one, ENNReal.rpow_one,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simpa only [eNorm_eq_self] using
    TauCeti.mul_measure_lt_maximalFunction_le μ f (ENNReal.ofReal t)

/-- The Hardy–Littlewood maximal operator is of weak type `(∞, ∞)` with constant `1`. -/
theorem isWeakType_top_maximalFunction {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SeminormedAddCommGroup F] (μ : Measure E) :
    IsWeakType (TauCeti.maximalFunction μ : (E → F) → E → ℝ≥0∞) μ μ ∞ ∞ 1 := by
  intro f _
  rw [one_mul, eLorentzNorm_def, eLorentzNorm_top_top_eq_eLpNormEssSup]
  refine (essSup_le_of_ae_le (eLpNormEssSup f μ) (.of_forall fun x ↦ ?_)).trans
    eLpNormEssSup_le_eLpNorm_top
  simpa only [eNorm_eq_self] using TauCeti.maximalFunction_le_eLpNormEssSup μ f x

/-- **Boundedness of the Hardy–Littlewood maximal operator on Lorentz spaces `L^{p, r}`.**
On any finite-dimensional real normed space `E` with an additive Haar measure `μ`, for all
`1 < p < ∞` and `1 ≤ r ≤ ∞`, the maximal operator maps `L^{p, r}(μ)` boundedly into itself. -/
theorem eLorentzNorm_maximalFunction_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SeminormedAddCommGroup F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p r : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) (hr : 1 ≤ r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eLorentzNorm (TauCeti.maximalFunction μ f) p r μ ≤ C * eLorentzNorm f p r μ := by
  obtain ⟨θ, hθ, hp_eq⟩ := TauCeti.exists_inv_eq_of_mem_Ioo one_ne_zero
    (show p ∈ Ioo (1 : ℝ≥0∞) ∞ from ⟨hp1, lt_top_iff_ne_top.2 hptop⟩)
  exact marcinkiewicz_lorentz_interpolation_diagonal one_ne_zero ENNReal.top_ne_zero
    ENNReal.one_ne_top hθ hr ENNReal.one_ne_top
    (ENNReal.pow_ne_top (by norm_num)) ENNReal.one_ne_top hp_eq
    (isQuasilinear_maximalFunction μ)
    (isWeakType_one_maximalFunction μ)
    (isWeakType_top_maximalFunction μ)

end Corollaries

end MeasureTheory.Lorentz
