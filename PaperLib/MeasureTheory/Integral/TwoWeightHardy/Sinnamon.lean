module

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Maz'ya–Sinnamon Two-Weight Hardy Inequality (`1 < q < p < ∞`)

Maz'ya–Sinnamon two-weight constants (`hardySinnamonConst`, `hardySinnamonDualConst`, and their
conjugates), their exact Tonelli integration-by-parts identity, reciprocal involution under
`s ↦ s⁻¹`, comparison with Bradley's constant and endpoint local integrability, and the
Maz'ya–Sinnamon (1985/1991) characterization of two-weight `(L^p(ω), L^q(h))` boundedness for
the half-line Hardy and conjugate Hardy operators when `1 < q < p < ∞`.

## Main declarations

- Constants & Tonelli equivalence: `hardySinnamonConst`, `hardySinnamonDualConst`,
  `conjHardySinnamonConst`, `conjHardySinnamonDualConst`, `hardySinnamonDualConst_eq`,
  `hardySinnamonDualConst_lt_top_iff`, `conjHardySinnamonDualConst_eq`,
  `conjHardySinnamonDualConst_lt_top_iff`
- Power identities & involution: `lintegral_Ioo_mul_setLIntegral_Ioo_rpow_eq`,
  `lintegral_Ioi_mul_setLIntegral_Ioi_rpow_eq`, `hardySinnamonConst_inv_weights`,
  `hardySinnamonDualConst_inv_weights`
- Bradley comparison: `hardyBradleyConst_le_of_hardySinnamonConst`,
  `hardyBradleyConst_lt_top_of_hardySinnamonConst_lt_top`,
  `conjHardyBradleyConst_le_of_conjHardySinnamonConst`,
  `conjHardyBradleyConst_lt_top_of_conjHardySinnamonConst_lt_top`
- Maz'ya–Sinnamon (`eHardyOp` & `eConjHardyOp`): `lintegral_eHardyOp_rpow_mul_le_of_lt`,
  `hardySinnamonConst_rpow_le_of_eHardyOp_bound`,
  `exists_eHardyOp_bound_iff_hardySinnamonConst_lt_top`,
  `exists_eHardyOp_bound_iff_hardySinnamonDualConst_lt_top`,
  `lintegral_eConjHardyOp_rpow_mul_le_of_lt`,
  `conjHardySinnamonConst_rpow_le_of_eConjHardyOp_bound`,
  `exists_eConjHardyOp_bound_iff_conjHardySinnamonConst_lt_top`,
  `exists_eConjHardyOp_bound_iff_conjHardySinnamonDualConst_lt_top`
- Bochner corollaries & witnesses: `lintegral_enorm_hardyOp_rpow_mul_le_of_lt`,
  `lintegral_enorm_conjHardyOp_rpow_mul_le_of_lt`, `integral_abs_hardyOp_rpow_mul_le_of_lt`,
  `integral_abs_conjHardyOp_rpow_mul_le_of_lt`, `hardySinnamonConst_four_two_exp`,
  `hardySinnamonDualConst_four_two_exp`
-/

public section
namespace MeasureTheory
open Filter Set
open scoped ENNReal Topology

/-! ### Section 1: Maz'ya–Sinnamon Constants and Basic API -/

/-- Maz'ya–Sinnamon two-weight integral constant (`E_2^r`, `r = pq / (p - q)`) for `eHardyOp`. -/
noncomputable def hardySinnamonConst (p q : ℝ) (h ω : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioi t, h s) ^ (p / (p - q)) *
    (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) ^ (p * (q - 1) / (p - q)) *
    dualPowerWeightENNReal p ω t
/-- Dual Maz'ya–Sinnamon two-weight integral constant (`E_3^r`) for `eHardyOp`. -/
noncomputable def hardySinnamonDualConst (p q : ℝ) (h ω : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioi t, h s) ^ (q / (p - q)) * h t *
    (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) ^ (q * (p - 1) / (p - q))
/-- Maz'ya–Sinnamon two-weight integral constant for `eConjHardyOp`. -/
noncomputable def conjHardySinnamonConst (p q : ℝ) (h ω : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioo 0 t, h s) ^ (p / (p - q)) *
    (∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s) ^ (p * (q - 1) / (p - q)) *
    dualPowerWeightENNReal p ω t
/-- Dual Maz'ya–Sinnamon two-weight integral constant for `eConjHardyOp`. -/
noncomputable def conjHardySinnamonDualConst (p q : ℝ) (h ω : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioo 0 t, h s) ^ (q / (p - q)) * h t *
    (∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s) ^ (q * (p - 1) / (p - q))

theorem hardySinnamonConst_def (p q : ℝ) (h ω : ℝ → ℝ≥0∞) : hardySinnamonConst p q h ω =
    ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioi t, h s) ^ (p / (p - q)) *
      (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) ^ (p * (q - 1) / (p - q)) *
      dualPowerWeightENNReal p ω t := by rfl
theorem hardySinnamonDualConst_def (p q : ℝ) (h ω : ℝ → ℝ≥0∞) : hardySinnamonDualConst p q h ω =
    ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioi t, h s) ^ (q / (p - q)) * h t *
      (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) ^ (q * (p - 1) / (p - q)) := by rfl
theorem conjHardySinnamonConst_def (p q : ℝ) (h ω : ℝ → ℝ≥0∞) : conjHardySinnamonConst p q h ω =
    ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioo 0 t, h s) ^ (p / (p - q)) *
      (∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s) ^ (p * (q - 1) / (p - q)) *
      dualPowerWeightENNReal p ω t := by rfl
theorem conjHardySinnamonDualConst_def (p q : ℝ) (h ω : ℝ → ℝ≥0∞) :
    conjHardySinnamonDualConst p q h ω = ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioo 0 t, h s) ^
      (q / (p - q)) * h t *
      (∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s) ^ (q * (p - 1) / (p - q)) := by rfl

@[simp] theorem hardySinnamonDualConst_zero_left (p q : ℝ) (ω : ℝ → ℝ≥0∞) :
    hardySinnamonDualConst p q 0 ω = 0 := by simp [hardySinnamonDualConst_def]
@[simp] theorem conjHardySinnamonDualConst_zero_left (p q : ℝ) (ω : ℝ → ℝ≥0∞) :
    conjHardySinnamonDualConst p q 0 ω = 0 := by simp [conjHardySinnamonDualConst_def]
@[simp] theorem hardySinnamonConst_zero_left {p q : ℝ} (hp : 0 < p) (hqp : q < p) (ω : ℝ → ℝ≥0∞) :
    hardySinnamonConst p q 0 ω = 0 := by
  simp [hardySinnamonConst_def, ENNReal.zero_rpow_of_pos (div_pos hp (sub_pos.mpr hqp))]
@[simp] theorem conjHardySinnamonConst_zero_left {p q : ℝ} (hp : 0 < p) (hqp : q < p)
    (ω : ℝ → ℝ≥0∞) : conjHardySinnamonConst p q 0 ω = 0 := by
  simp [conjHardySinnamonConst_def, ENNReal.zero_rpow_of_pos (div_pos hp (sub_pos.mpr hqp))]

private lemma measurable_setLIntegral_Ioo (f : ℝ → ℝ≥0∞) :
    Measurable fun t : ℝ ↦ ∫⁻ s in Ioo 0 t, f s :=
  Monotone.measurable fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_right hab)
private lemma measurable_setLIntegral_Ioi (f : ℝ → ℝ≥0∞) :
    Measurable fun t : ℝ ↦ ∫⁻ s in Ioi t, f s :=
  Antitone.measurable fun _ _ hab ↦ lintegral_mono_set (Ioi_subset_Ioi hab)
private lemma setLIntegral_Ioi_congr_ae {f g : ℝ → ℝ≥0∞}
    (h : f =ᵐ[volume.restrict (Ioi 0)] g) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioi t, f s = ∫⁻ s in Ioi t, g s := by
  simpa only [eConjHardyOp_def] using eConjHardyOp_congr_ae h ht
private lemma setLIntegral_Ioo_congr_ae {f g : ℝ → ℝ≥0∞}
    (h : f =ᵐ[volume.restrict (Ioi 0)] g) (t : ℝ) :
    ∫⁻ s in Ioo 0 t, f s = ∫⁻ s in Ioo 0 t, g s := by
  simpa only [eHardyOp_def] using eHardyOp_congr_ae h t
private lemma dualPowerWeight_congr_ae {p : ℝ} {ω ω' : ℝ → ℝ≥0∞}
    (hω : ω =ᵐ[volume.restrict (Ioi 0)] ω') :
    dualPowerWeightENNReal p ω =ᵐ[volume.restrict (Ioi 0)] dualPowerWeightENNReal p ω' :=
  hω.mono fun _ hs ↦ by simp only [dualPowerWeightENNReal_def, hs]

section SinnamonConstAPI
variable {p q : ℝ} {h h' ω ω' : ℝ → ℝ≥0∞}
theorem hardySinnamonConst_congr_ae (hh : h =ᵐ[volume.restrict (Ioi 0)] h')
    (hω : ω =ᵐ[volume.restrict (Ioi 0)] ω') :
    hardySinnamonConst p q h ω = hardySinnamonConst p q h' ω' := lintegral_congr_ae <| by
  filter_upwards [hω, ae_restrict_mem measurableSet_Ioi] with t ht hm
  rw [setLIntegral_Ioi_congr_ae hh hm.le, setLIntegral_Ioo_congr_ae (dualPowerWeight_congr_ae hω),
    dualPowerWeightENNReal_def, dualPowerWeightENNReal_def, ht]
theorem hardySinnamonDualConst_congr_ae (hh : h =ᵐ[volume.restrict (Ioi 0)] h')
    (hω : ω =ᵐ[volume.restrict (Ioi 0)] ω') :
    hardySinnamonDualConst p q h ω = hardySinnamonDualConst p q h' ω' := lintegral_congr_ae <| by
  filter_upwards [hh, ae_restrict_mem measurableSet_Ioi] with t ht hm
  rw [setLIntegral_Ioi_congr_ae hh hm.le,
    setLIntegral_Ioo_congr_ae (dualPowerWeight_congr_ae hω), ht]
theorem conjHardySinnamonConst_congr_ae (hh : h =ᵐ[volume.restrict (Ioi 0)] h')
    (hω : ω =ᵐ[volume.restrict (Ioi 0)] ω') :
    conjHardySinnamonConst p q h ω = conjHardySinnamonConst p q h' ω' := lintegral_congr_ae <| by
  filter_upwards [hω, ae_restrict_mem measurableSet_Ioi] with t ht hm
  rw [setLIntegral_Ioo_congr_ae hh, setLIntegral_Ioi_congr_ae (dualPowerWeight_congr_ae hω) hm.le,
    dualPowerWeightENNReal_def, dualPowerWeightENNReal_def, ht]
theorem conjHardySinnamonDualConst_congr_ae (hh : h =ᵐ[volume.restrict (Ioi 0)] h')
    (hω : ω =ᵐ[volume.restrict (Ioi 0)] ω') :
    conjHardySinnamonDualConst p q h ω = conjHardySinnamonDualConst p q h' ω' :=
  lintegral_congr_ae <| by
    filter_upwards [hh, ae_restrict_mem measurableSet_Ioi] with t ht hm
    rw [setLIntegral_Ioo_congr_ae hh,
      setLIntegral_Ioi_congr_ae (dualPowerWeight_congr_ae hω) hm.le, ht]
end SinnamonConstAPI

/-! ### Section 2: 1D Monotone-Integral Power Identities and Tonelli Equivalence -/

private lemma iSup_mul_of_monotone {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
    ⨆ n : ℕ, a n * b n = (⨆ n : ℕ, a n) * (⨆ n : ℕ, b n) := by
  refine le_antisymm (iSup_le fun n ↦ mul_le_mul' (le_iSup a n) (le_iSup b n)) ?_
  rw [ENNReal.iSup_mul]; refine iSup_le fun i ↦ ?_; rw [ENNReal.mul_iSup]
  exact iSup_le fun j ↦ le_iSup_of_le (max i j)
    (mul_le_mul' (ha (le_max_left i j)) (hb (le_max_right i j)))

private lemma integrableOn_toReal_Ioc_of_le {σ : ℝ → ℝ≥0∞} {T : ℝ} {M : ℕ}
    (hσ : Measurable σ) (hM : ∀ s, σ s ≤ M) : IntegrableOn (fun s ↦ (σ s).toReal) (Ioc 0 T) :=
  ⟨hσ.ennreal_toReal.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_congr fun s ↦ by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hM s))]]
    exact (lintegral_mono hM).trans_lt <| by
      simpa using ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) ENNReal.ofReal_lt_top⟩

private lemma lintegral_Ioo_mul_setLIntegral_Ioo_rpow_eq_of_bounded {σ : ℝ → ℝ≥0∞} {T β : ℝ}
    {M : ℕ} (hσ : Measurable σ) (hM : ∀ s, σ s ≤ M) (hT : 0 < T) (hβ : 1 < β) :
    ENNReal.ofReal β * ∫⁻ s in Ioo 0 T, (∫⁻ r in Ioo 0 s, σ r) ^ (β - 1) * σ s =
      (∫⁻ s in Ioo 0 T, σ s) ^ β := by
  have hβ0 := zero_lt_one.trans hβ; have hβ1 := sub_pos.mpr hβ; let g := fun s ↦ (σ s).toReal
  have hg_of (s : ℝ) : ENNReal.ofReal (g s) = σ s :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hM s))
  have hI_nn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ∫ r in (0 : ℝ)..s, g r :=
    intervalIntegral.integral_nonneg hs fun _ _ ↦ ENNReal.toReal_nonneg
  have hg_int := integrableOn_toReal_Ioc_of_le (T := T) hσ hM
  have hgI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hg_int
  let U : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, g r
  have hU_ac := hgI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [hT.le])
  have hU_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : ENNReal.ofReal (U s) = ∫⁻ r in Ioo 0 s, σ r := by
    rw [show U s = ∫ r in Ioc 0 s, g r from intervalIntegral.integral_of_le hs.1,
      ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set (Ioc_subset_Ioc_right hs.2))
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
      setLIntegral_congr Ioo_ae_eq_Ioc.symm, lintegral_congr hg_of]
  have h_eq0 : ∫ s in Ioc 0 T, β * (U s) ^ (β - 1) * g s = (U T) ^ β := by
    rw [← intervalIntegral.integral_of_le hT.le]
    simpa [U, Real.zero_rpow hβ0.ne'] using (hU_ac.comp_of_contDiffAt (φ := fun y : ℝ ↦ y ^ β)
      fun _ _ ↦ Real.contDiffAt_rpow_const_of_le (n := 1) (by simpa using hβ.le)
      ).integral_eq_sub_of_ae_hasDerivAt (V := fun s ↦ β * (U s) ^ (β - 1) * g s) (by
        filter_upwards [hgI.ae_hasDerivAt_integral] with t ht hmem
        have hφ' : HasDerivAt (fun y : ℝ ↦ y ^ β) (β * (U t) ^ (β - 1)) (U t) := by
          simpa using Real.hasDerivAt_rpow_const (p := β) (x := U t) (Or.inr hβ.le)
        simpa [Function.comp_apply, mul_assoc] using
          hφ'.comp t (ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc))
  have hint0 : IntegrableOn (fun s ↦ β * (U s) ^ (β - 1) * g s) (Ioc 0 T) :=
    (hg_int.mul_continuousOn_of_subset (continuousOn_const.mul
      ((by simpa [uIcc_of_le hT.le] using hU_ac.continuousOn : ContinuousOn U (Icc 0 T)).rpow_const
        fun _ _ ↦ Or.inr hβ1.le)) measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc
  rw [← hU_eq ⟨hT.le, le_rfl⟩, ENNReal.ofReal_rpow_of_nonneg (hI_nn hT.le) hβ0.le, ← h_eq0,
    ofReal_integral_eq_lintegral_ofReal hint0 (ae_restrict_of_forall_mem measurableSet_Ioc
      fun _ hs ↦ mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg (hI_nn hs.1.le) _))
        ENNReal.toReal_nonneg),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [ENNReal.ofReal_mul (mul_nonneg hβ0.le (Real.rpow_nonneg (hI_nn hs.1.le) _)),
      ENNReal.ofReal_mul hβ0.le, ← ENNReal.ofReal_rpow_of_nonneg (hI_nn hs.1.le) hβ1.le,
      hU_eq ⟨hs.1.le, hs.2.le⟩, hg_of, mul_assoc]

/-- **Exact 1D monotone-integral power identity on `(0, T)`** for `β > 1`. -/
theorem lintegral_Ioo_mul_setLIntegral_Ioo_rpow_eq {σ : ℝ → ℝ≥0∞} {T β : ℝ}
    (hσ : AEMeasurable σ (volume.restrict (Ioo 0 T))) (hT : 0 < T) (hβ : 1 < β) :
    ENNReal.ofReal β * ∫⁻ s in Ioo 0 T, (∫⁻ r in Ioo 0 s, σ r) ^ (β - 1) * σ s =
      (∫⁻ s in Ioo 0 T, σ s) ^ β := by
  have hβ0 := zero_lt_one.trans hβ; have hβ1 := sub_pos.mpr hβ; let σ' := hσ.mk σ
  have hU_eq (s : ℝ) (hs : s ≤ T) : ∫⁻ r in Ioo 0 s, σ r = ∫⁻ r in Ioo 0 s, σ' r :=
    lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hs) hσ.ae_eq_mk)
  rw [lintegral_congr_ae (g := fun s ↦ (∫⁻ r in Ioo 0 s, σ' r) ^ (β - 1) * σ' s) (by
        filter_upwards [hσ.ae_eq_mk, ae_restrict_mem measurableSet_Ioo] with s hs hm
        rw [hs, hU_eq s hm.2.le]), hU_eq T le_rfl]
  let σn : ℕ → ℝ → ℝ≥0∞ := fun n s ↦ min (σ' s) n
  have hσn_m (n : ℕ) : Measurable (σn n) := hσ.measurable_mk.min measurable_const
  have hσn_mono : Monotone σn := fun _ _ h _ ↦ min_le_min_left _ (Nat.cast_le.mpr h)
  have hσn_sup (s : ℝ) : ⨆ n : ℕ, σn n s = σ' s := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hUn_sup (s : ℝ) : ⨆ n : ℕ, ∫⁻ r in Ioo 0 s, σn n r = ∫⁻ r in Ioo 0 s, σ' r := by
    rw [← lintegral_iSup hσn_m hσn_mono, lintegral_congr hσn_sup]
  rw [← hUn_sup T, ENNReal.iSup_rpow_of_pos hβ0]
  simp_rw [← lintegral_Ioo_mul_setLIntegral_Ioo_rpow_eq_of_bounded (hσn_m _)
    (fun _ ↦ min_le_right _ _) hT hβ]
  rw [← ENNReal.mul_iSup, ← lintegral_iSup (f := fun n s ↦ (∫⁻ r in Ioo 0 s, σn n r) ^ (β - 1) *
      σn n s) (fun n ↦ ((measurable_setLIntegral_Ioo _).pow_const _).mul (hσn_m n))
      (fun _ _ h _ ↦ mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono (hσn_mono h)) hβ1.le)
        (hσn_mono h _))]
  exact congrArg _ <| lintegral_congr fun s ↦ by
    rw [iSup_mul_of_monotone (fun _ _ h ↦ ENNReal.rpow_le_rpow (lintegral_mono (hσn_mono h)) hβ1.le)
      (fun _ _ h ↦ hσn_mono h s), ← ENNReal.iSup_rpow_of_pos hβ1, hUn_sup, hσn_sup]

private lemma aemeasurable_inv_mul_sq' {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    AEMeasurable (fun s ↦ f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) (volume.restrict (Ioi 0)) :=
  (aemeasurable_comp_inv_Ioi hf).mul
    (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2)).aemeasurable
private lemma aemeasurable_inv_weight {p : ℝ} {ω : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    AEMeasurable (fun t ↦ ω t⁻¹ * ENNReal.ofReal (t ^ (2 * (p - 1)))) (volume.restrict (Ioi 0)) :=
  (aemeasurable_comp_inv_Ioi hω).mul
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable

/-- **Exact dual tail 1D monotone-integral power identity on `(t, ∞)`** for `α > 1`. -/
theorem lintegral_Ioi_mul_setLIntegral_Ioi_rpow_eq {h : ℝ → ℝ≥0∞} {t α : ℝ}
    (hh : AEMeasurable h (volume.restrict (Ioi t))) (ht : 0 < t) (hα : 1 < α) :
    ENNReal.ofReal α * ∫⁻ s in Ioi t, (∫⁻ r in Ioi s, h r) ^ (α - 1) * h s =
      (∫⁻ s in Ioi t, h s) ^ α := by
  let σ : ℝ → ℝ≥0∞ := fun u ↦ h u⁻¹ * ENNReal.ofReal (u⁻¹ ^ 2); have ht' : 0 < t⁻¹ := inv_pos.mpr ht
  have hh_ind : AEMeasurable ((Ioi t).indicator h) (volume.restrict (Ioi 0)) :=
    (aemeasurable_indicator_iff measurableSet_Ioi).mpr <| by
      rwa [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ht.le)]
  have hσ_m : AEMeasurable σ (volume.restrict (Ioo 0 t⁻¹)) :=
    (((aemeasurable_comp_inv_Ioi hh_ind).mono_measure
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).congr (ae_restrict_of_forall_mem
      measurableSet_Ioo fun u hu ↦ indicator_of_mem (lt_inv_of_lt_inv₀ hu.1 hu.2) h)).mul
      (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2)).aemeasurable
  rw [show ∫⁻ s in Ioi t, (∫⁻ r in Ioi s, h r) ^ (α - 1) * h s =
        ∫⁻ u in Ioo 0 t⁻¹, (∫⁻ r in Ioo 0 u, σ r) ^ (α - 1) * σ u by
      have h1 := lintegral_Ioo_inv_comp ht' (fun s ↦ (∫⁻ r in Ioi s, h r) ^ (α - 1) * h s)
      rw [inv_inv] at h1; rw [← h1]
      exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [lintegral_Ioo_inv_comp hu.1 h]; simp only [σ, mul_assoc],
    show ∫⁻ s in Ioi t, h s = ∫⁻ u in Ioo 0 t⁻¹, σ u by
      simpa only [inv_inv] using (lintegral_Ioo_inv_comp ht' h).symm]
  exact lintegral_Ioo_mul_setLIntegral_Ioo_rpow_eq hσ_m ht' hα

private lemma sinnamon_tonelli_identity {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) {h σ : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hσ : AEMeasurable σ (volume.restrict (Ioi 0))) :
    ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioi t, h s) ^ (α - 1) * h t * (∫⁻ s in Ioo 0 t, σ s) ^ β =
      ENNReal.ofReal (β / α) * ∫⁻ s in Ioi (0 : ℝ),
        (∫⁻ t in Ioi s, h t) ^ α * (∫⁻ r in Ioo 0 s, σ r) ^ (β - 1) * σ s := by
  have hα0 := zero_lt_one.trans hα; have hβ0 := zero_lt_one.trans hβ
  let h' := hh.mk h; let σ' := hσ.mk σ
  set V : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ s in Ioi t, h' s; set U : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ r in Ioo 0 s, σ' r
  have hEq1 : ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioi t, h s) ^ (α - 1) * h t *
      (∫⁻ s in Ioo 0 t, σ s) ^ β = ∫⁻ t in Ioi (0 : ℝ), V t ^ (α - 1) * h' t * U t ^ β :=
    lintegral_congr_ae <| by
      filter_upwards [hh.ae_eq_mk, ae_restrict_mem measurableSet_Ioi] with t ht hm
      dsimp only [V, U]; rw [ht, setLIntegral_Ioi_congr_ae hh.ae_eq_mk hm.le,
        setLIntegral_Ioo_congr_ae hσ.ae_eq_mk]
  have hEq2 : ∫⁻ s in Ioi (0 : ℝ), (∫⁻ t in Ioi s, h t) ^ α * (∫⁻ r in Ioo 0 s, σ r) ^ (β - 1) *
      σ s = ∫⁻ s in Ioi (0 : ℝ), V s ^ α * U s ^ (β - 1) * σ' s := lintegral_congr_ae <| by
    filter_upwards [hσ.ae_eq_mk, ae_restrict_mem measurableSet_Ioi] with s hs hm
    dsimp only [V, U]; rw [hs, setLIntegral_Ioi_congr_ae hh.ae_eq_mk hm.le,
      setLIntegral_Ioo_congr_ae hσ.ae_eq_mk]
  rw [hEq1, hEq2]
  set F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ {q : ℝ × ℝ | q.2 < q.1}.indicator
    (fun q ↦ (V q.1 ^ (α - 1) * h' q.1) * (U q.2 ^ (β - 1) * σ' q.2)) p
  have hF_m : Measurable F := ((((measurable_setLIntegral_Ioi h').comp measurable_fst).pow_const _
    |>.mul (hh.measurable_mk.comp measurable_fst)).mul ((((measurable_setLIntegral_Ioo σ').comp
      measurable_snd).pow_const _).mul (hσ.measurable_mk.comp measurable_snd))).indicator
    (measurableSet_lt measurable_snd measurable_fst)
  have hL : ∫⁻ t in Ioi (0 : ℝ), V t ^ (α - 1) * h' t * U t ^ β =
      ENNReal.ofReal β * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), F (t, s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← lintegral_Ioo_mul_setLIntegral_Ioo_rpow_eq hσ.measurable_mk.aemeasurable ht hβ,
      mul_left_comm, ← lintegral_const_mul'' (f := fun s ↦ U s ^ (β - 1) * σ' s) _
        (((measurable_setLIntegral_Ioo σ').pow_const _).mul hσ.measurable_mk).aemeasurable]
    congr 1; rw [show Ioo 0 t = Iio t ∩ Ioi (0 : ℝ) by ext s; simp [and_comm],
      ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
    exact setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      by_cases hst : s < t <;> simp [F, hst]
  have hR : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), F (t, s) =
      ENNReal.ofReal α⁻¹ * ∫⁻ s in Ioi (0 : ℝ), V s ^ α * U s ^ (β - 1) * σ' s := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [show ∫⁻ t in Ioi (0 : ℝ), F (t, s) =
          ∫⁻ t in Ioi s, (V t ^ (α - 1) * h' t) * (U s ^ (β - 1) * σ' s) by
        conv_rhs => rw [← inter_eq_left.mpr (Ioi_subset_Ioi hs.le),
          ← Measure.restrict_restrict measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          by_cases hst : s < t <;> simp [F, hst],
      lintegral_mul_const _ (f := fun t ↦ V t ^ (α - 1) * h' t)
        (((measurable_setLIntegral_Ioi h').pow_const _).mul hh.measurable_mk),
      show ∫⁻ t in Ioi s, V t ^ (α - 1) * h' t = ENNReal.ofReal α⁻¹ * V s ^ α by
        rw [← lintegral_Ioi_mul_setLIntegral_Ioi_rpow_eq hh.measurable_mk.aemeasurable hs hα,
          ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hα0.le), inv_mul_cancel₀ hα0.ne',
          ENNReal.ofReal_one, one_mul]]; ring
  rw [hL, lintegral_lintegral_swap hF_m.aemeasurable, hR, ← mul_assoc,
    ← ENNReal.ofReal_mul hβ0.le, div_eq_mul_inv]

/-- **Exact Tonelli equivalence of `hardySinnamonDualConst` and `hardySinnamonConst`**. -/
theorem hardySinnamonDualConst_eq {p q : ℝ} (hq : 1 < q) (hqp : q < p) {h ω : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) : hardySinnamonDualConst p q h ω =
      ENNReal.ofReal (q * (p - 1) / p) * hardySinnamonConst p q h ω := by
  have hpq := sub_pos.mpr hqp; have hq0 := zero_lt_one.trans hq; have hp0 := hq0.trans hqp
  rw [hardySinnamonDualConst_def, hardySinnamonConst_def,
    show q * (p - 1) / p = q * (p - 1) / (p - q) / (p / (p - q)) by field_simp [hpq.ne', hp0.ne'],
    show q / (p - q) = p / (p - q) - 1 by field_simp [hpq.ne']; ring,
    show p * (q - 1) / (p - q) = q * (p - 1) / (p - q) - 1 by field_simp [hpq.ne']; ring]
  exact sinnamon_tonelli_identity ((one_lt_div hpq).mpr (by linarith))
    ((one_lt_div hpq).mpr (by nlinarith)) hh (aemeasurable_dualPowerWeightENNReal hω)
/-- Finiteness equivalence `hardySinnamonDualConst < ⊤ ↔ hardySinnamonConst < ⊤`. -/
theorem hardySinnamonDualConst_lt_top_iff {p q : ℝ} (hq : 1 < q) (hqp : q < p) {h ω : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    hardySinnamonDualConst p q h ω < ⊤ ↔ hardySinnamonConst p q h ω < ⊤ := by
  have hc : 0 < q * (p - 1) / p := div_pos (mul_pos (zero_lt_one.trans hq)
    (sub_pos.mpr (hq.trans hqp))) (zero_lt_one.trans (hq.trans hqp))
  rw [hardySinnamonDualConst_eq hq hqp hh hω, ENNReal.mul_lt_top_iff]
  simp only [(ENNReal.ofReal_pos.mpr hc).ne', ENNReal.ofReal_lt_top, true_and, false_or]
  exact ⟨fun h ↦ h.elim id (fun h0 ↦ by simp [h0]), Or.inl⟩

/-! ### Section 3: Reciprocal Involution `s ↦ s⁻¹` on `(0, ∞)` -/

private lemma dualPowerWeight_inv_mul {p : ℝ} (hp : 1 < p) (ω : ℝ → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    dualPowerWeightENNReal p (fun t ↦ ω t⁻¹ * ENNReal.ofReal (t ^ (2 * (p - 1)))) s =
      dualPowerWeightENNReal p ω s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2) := by
  have hp1 := sub_pos.mpr hp; have hpos : 0 < s ^ (2 * (p - 1)) := Real.rpow_pos_of_pos hs _
  simp only [dualPowerWeightENNReal_def]
  rw [ENNReal.rpow_neg, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp1).le,
    ENNReal.mul_inv (Or.inr (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp1).le
      ENNReal.ofReal_ne_top).ne) (Or.inr (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hpos)
      ENNReal.ofReal_ne_top).ne'), ← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
    ENNReal.ofReal_rpow_of_pos hpos, ← Real.rpow_mul hs.le, show 2 * (p - 1) * -(1 / (p - 1)) =
      -(2 : ℝ) by field_simp [hp1.ne'], Real.rpow_neg hs.le, Real.rpow_two, inv_pow]

private lemma ofReal_sq_mul_inv_sq {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (t⁻¹ ^ 2) = 1 := by
  rw [← ENNReal.ofReal_mul (sq_nonneg _), show t ^ 2 * t⁻¹ ^ 2 = 1 by field_simp [ht.ne'],
    ENNReal.ofReal_one]

/-- Transforming `(h, ω)` via `s ↦ s⁻¹` maps `hardySinnamonConst` to `conjHardySinnamonConst`. -/
theorem hardySinnamonConst_inv_weights {p q : ℝ} (hp : 1 < p) (h ω : ℝ → ℝ≥0∞) :
    hardySinnamonConst p q (fun t ↦ h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2))
      (fun t ↦ ω t⁻¹ * ENNReal.ofReal (t ^ (2 * (p - 1)))) = conjHardySinnamonConst p q h ω := by
  rw [hardySinnamonConst_def, conjHardySinnamonConst_def, ← lintegral_Ioi_zero_inv_comp]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [lintegral_Ioi_inv_comp (inv_pos.mpr ht) h, inv_inv, setLIntegral_congr_fun measurableSet_Ioo
    fun s hs ↦ dualPowerWeight_inv_mul hp ω hs.1, lintegral_Ioo_inv_comp (inv_pos.mpr ht)
    (dualPowerWeightENNReal p ω), inv_inv, dualPowerWeight_inv_mul hp ω (inv_pos.mpr ht), inv_inv,
    show ∀ a b c d e : ℝ≥0∞, a * b * (c * d) * e = a * b * c * (d * e) by intros; ring,
    ofReal_sq_mul_inv_sq ht, mul_one]

/-- Transforming `(h, ω)` via `s ↦ s⁻¹` maps `hardySinnamonDualConst` to
`conjHardySinnamonDualConst`. -/
theorem hardySinnamonDualConst_inv_weights {p q : ℝ} (hp : 1 < p) (h ω : ℝ → ℝ≥0∞) :
    hardySinnamonDualConst p q (fun t ↦ h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2))
      (fun t ↦ ω t⁻¹ * ENNReal.ofReal (t ^ (2 * (p - 1)))) =
      conjHardySinnamonDualConst p q h ω := by
  rw [hardySinnamonDualConst_def, conjHardySinnamonDualConst_def, ← lintegral_Ioi_zero_inv_comp]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [lintegral_Ioi_inv_comp (inv_pos.mpr ht) h, inv_inv, setLIntegral_congr_fun measurableSet_Ioo
    fun s hs ↦ dualPowerWeight_inv_mul hp ω hs.1, lintegral_Ioo_inv_comp (inv_pos.mpr ht)
    (dualPowerWeightENNReal p ω), inv_inv, show ∀ a b c d e : ℝ≥0∞,
    a * (b * c) * d * e = a * b * d * (c * e) by intros; ring, ofReal_sq_mul_inv_sq ht, mul_one]

/-- **Exact Tonelli equivalence of `conjHardySinnamonDualConst` and `conjHardySinnamonConst`**. -/
theorem conjHardySinnamonDualConst_eq {p q : ℝ} (hq : 1 < q) (hqp : q < p) {h ω : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) : conjHardySinnamonDualConst p q h ω =
      ENNReal.ofReal (q * (p - 1) / p) * conjHardySinnamonConst p q h ω := by
  rw [← hardySinnamonDualConst_inv_weights (hq.trans hqp),
    ← hardySinnamonConst_inv_weights (hq.trans hqp)]
  exact hardySinnamonDualConst_eq hq hqp (aemeasurable_inv_mul_sq' hh) (aemeasurable_inv_weight hω)

/-- Finiteness equivalence `conjHardySinnamonDualConst < ⊤ ↔ conjHardySinnamonConst < ⊤`. -/
theorem conjHardySinnamonDualConst_lt_top_iff {p q : ℝ} (hq : 1 < q) (hqp : q < p)
    {h ω : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    conjHardySinnamonDualConst p q h ω < ⊤ ↔ conjHardySinnamonConst p q h ω < ⊤ := by
  rw [← hardySinnamonDualConst_inv_weights (hq.trans hqp),
    ← hardySinnamonConst_inv_weights (hq.trans hqp)]
  exact hardySinnamonDualConst_lt_top_iff hq hqp (aemeasurable_inv_mul_sq' hh)
    (aemeasurable_inv_weight hω)

/-! ### Section 4: Bradley Comparison and Endpoint Local Integrability Consequences -/

section BradleyComparisonAndLocalIntegrability
variable {p q : ℝ} {h ω : ℝ → ℝ≥0∞}

/-- Bradley's supremum constant is bounded by the Maz'ya–Sinnamon constant (`1 < q < p`). -/
theorem hardyBradleyConst_le_of_hardySinnamonConst (hq : 1 < q) (hqp : q < p)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    hardyBradleyConst p q h ω ≤
      (ENNReal.ofReal (q * (p - 1) / (p - q)) * hardySinnamonConst p q h ω) ^
        ((p - q) / (p * q)) := by
  have hpq := sub_pos.mpr hqp; have hq0 := zero_lt_one.trans hq; have hp0 := hq0.trans hqp
  have hβ : 1 < q * (p - 1) / (p - q) := (one_lt_div hpq).mpr (by nlinarith)
  have hβ1 : q * (p - 1) / (p - q) - 1 = p * (q - 1) / (p - q) := by field_simp [hpq.ne']; ring
  have hrexp : 0 < (p - q) / (p * q) := div_pos hpq (mul_pos hp0 hq0)
  rw [hardyBradleyConst_le_iff]; intro t ht; set σ := dualPowerWeightENNReal p ω
  have hσ_m : AEMeasurable σ (volume.restrict (Ioo 0 t)) :=
    (aemeasurable_dualPowerWeightENNReal hω).mono_measure
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  have hstep : (∫⁻ s in Ioi t, h s) ^ (p / (p - q)) *
      (∫⁻ s in Ioo 0 t, σ s) ^ (q * (p - 1) / (p - q)) ≤
      ENNReal.ofReal (q * (p - 1) / (p - q)) * hardySinnamonConst p q h ω := by
    rw [← lintegral_Ioo_mul_setLIntegral_Ioo_rpow_eq hσ_m ht hβ, mul_left_comm,
      ← lintegral_const_mul'' (f := fun s ↦ (∫⁻ r in Ioo 0 s, σ r) ^
        (q * (p - 1) / (p - q) - 1) * σ s) _
        (((measurable_setLIntegral_Ioo _).pow_const _).aemeasurable.mul hσ_m)]
    gcongr; exact (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs ↦ by
      rw [hβ1, ← mul_assoc]; gcongr; exact hs.2.le)).trans (lintegral_mono_set Ioo_subset_Ioi_self)
  refine (le_of_eq ?_).trans (ENNReal.rpow_le_rpow hstep hrexp.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hrexp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 2 <;> field_simp [hpq.ne', hp0.ne', hq0.ne']

/-- Finiteness of `hardySinnamonConst` implies finiteness of `hardyBradleyConst`. -/
theorem hardyBradleyConst_lt_top_of_hardySinnamonConst_lt_top (hq : 1 < q) (hqp : q < p)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) (hE : hardySinnamonConst p q h ω < ⊤) :
    hardyBradleyConst p q h ω < ⊤ := (hardyBradleyConst_le_of_hardySinnamonConst hq hqp hω).trans_lt
  (ENNReal.rpow_lt_top_of_nonneg (div_pos (sub_pos.mpr hqp) (mul_pos
    (zero_lt_one.trans (hq.trans hqp)) (zero_lt_one.trans hq))).le
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE).ne)

/-- Conjugate Bradley's constant is bounded by `conjHardySinnamonConst` (`1 < q < p`). -/
theorem conjHardyBradleyConst_le_of_conjHardySinnamonConst (hq : 1 < q) (hqp : q < p)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) : conjHardyBradleyConst p q h ω ≤
      (ENNReal.ofReal (q * (p - 1) / (p - q)) * conjHardySinnamonConst p q h ω) ^
        ((p - q) / (p * q)) := by
  rw [← hardyBradleyConst_inv_weights (hq.trans hqp),
    ← hardySinnamonConst_inv_weights (hq.trans hqp)]
  exact hardyBradleyConst_le_of_hardySinnamonConst hq hqp (aemeasurable_inv_weight hω)

/-- Finiteness of `conjHardySinnamonConst` implies finiteness of `conjHardyBradleyConst`. -/
theorem conjHardyBradleyConst_lt_top_of_conjHardySinnamonConst_lt_top (hq : 1 < q) (hqp : q < p)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) (hE : conjHardySinnamonConst p q h ω < ⊤) :
    conjHardyBradleyConst p q h ω < ⊤ :=
  (conjHardyBradleyConst_le_of_conjHardySinnamonConst hq hqp hω).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (div_pos (sub_pos.mpr hqp) (mul_pos
      (zero_lt_one.trans (hq.trans hqp)) (zero_lt_one.trans hq))).le
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE).ne)

/-- Local integrability of `ω^(-1/(p-1))` on `(0, t)` when `hardySinnamonConst < ⊤`. -/
theorem setLIntegral_Ioo_dualPowerWeight_lt_top_of_hardySinnamonConst_lt_top (hq : 1 < q)
    (hqp : q < p) (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hE : hardySinnamonConst p q h ω < ⊤) {t : ℝ} (ht : 0 < t)
    (hh_pos : 0 < ∫⁻ s in Ioi t, h s) : ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s < ⊤ :=
  setLIntegral_Ioo_dualPowerWeight_lt_top_of_hardyBradleyConst_lt_top (hq.trans hqp)
    (zero_lt_one.trans hq) (hardyBradleyConst_lt_top_of_hardySinnamonConst_lt_top hq hqp hω hE) ht
    hh_pos
/-- Tail integrability of `h` on `(t, ∞)` when `hardySinnamonConst < ⊤`. -/
theorem setLIntegral_Ioi_lt_top_of_hardySinnamonConst_lt_top (hq : 1 < q) (hqp : q < p)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) (hE : hardySinnamonConst p q h ω < ⊤)
    {t : ℝ} (ht : 0 < t) (hW_pos : 0 < ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) :
    ∫⁻ s in Ioi t, h s < ⊤ := setLIntegral_Ioi_lt_top_of_hardyBradleyConst_lt_top (hq.trans hqp)
  (zero_lt_one.trans hq) (hardyBradleyConst_lt_top_of_hardySinnamonConst_lt_top hq hqp hω hE) ht
  hW_pos
/-- Tail integrability of `ω^(-1/(p-1))` on `(t, ∞)` when `conjHardySinnamonConst < ⊤`. -/
theorem setLIntegral_Ioi_dualPowerWeight_lt_top_of_conjHardySinnamonConst_lt_top (hq : 1 < q)
    (hqp : q < p) (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hE : conjHardySinnamonConst p q h ω < ⊤) {t : ℝ} (ht : 0 < t)
    (hh_pos : 0 < ∫⁻ s in Ioo 0 t, h s) : ∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s < ⊤ :=
  setLIntegral_Ioi_dualPowerWeight_lt_top_of_conjHardyBradleyConst_lt_top (hq.trans hqp)
    (zero_lt_one.trans hq)
    (conjHardyBradleyConst_lt_top_of_conjHardySinnamonConst_lt_top hq hqp hω hE) ht hh_pos
/-- Local integrability of `h` on `(0, t)` when `conjHardySinnamonConst < ⊤`. -/
theorem setLIntegral_Ioo_lt_top_of_conjHardySinnamonConst_lt_top (hq : 1 < q) (hqp : q < p)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) (hE : conjHardySinnamonConst p q h ω < ⊤)
    {t : ℝ} (ht : 0 < t) (hW_pos : 0 < ∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s) :
    ∫⁻ s in Ioo 0 t, h s < ⊤ := setLIntegral_Ioo_lt_top_of_conjHardyBradleyConst_lt_top
  (hq.trans hqp) (zero_lt_one.trans hq)
  (conjHardyBradleyConst_lt_top_of_conjHardySinnamonConst_lt_top hq hqp hω hE) ht hW_pos
end BradleyComparisonAndLocalIntegrability

/-! ### Section 5: Maz'ya–Sinnamon Theorem (`1 < q < p < ∞`) for `eHardyOp` -/

section SinnamonForward
variable {p q : ℝ} {h ω : ℝ → ℝ≥0∞}

private noncomputable def truncIoo (g : ℝ → ℝ≥0∞) (n : ℕ) : ℝ → ℝ≥0∞ :=
  (Ioo (0 : ℝ) ((n : ℝ) + 1)).indicator (fun r ↦ min (g r) n)
private lemma measurable_truncIoo {g : ℝ → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    Measurable (truncIoo g n) := (hg.min measurable_const).indicator measurableSet_Ioo
private lemma truncIoo_le_left (g : ℝ → ℝ≥0∞) (n : ℕ) (s : ℝ) : truncIoo g n s ≤ g s :=
  (indicator_le_self _ _ _).trans (min_le_left _ _)
private lemma truncate_Ioo_sup (g : ℝ → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    ⨆ n : ℕ, truncIoo g n s = g s := by
  refine le_antisymm (iSup_le fun _ ↦ truncIoo_le_left g _ s) ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt s
  have htop : (⊤ : ℝ≥0∞) = ⨆ k : ℕ, ((k + n₀ : ℕ) : ℝ≥0∞) := le_antisymm (by
    rw [← ENNReal.iSup_natCast]
    exact iSup_le fun k ↦ le_iSup_of_le k (Nat.cast_le.mpr (Nat.le_add_right k n₀))) le_top
  rw [show g s = ⨆ k : ℕ, min (g s) ((k + n₀ : ℕ) : ℝ≥0∞) by rw [← inf_iSup_eq, ← htop, inf_top_eq]]
  exact iSup_le fun k ↦ le_iSup_of_le (k + n₀) (by rw [truncIoo, indicator_of_mem
    (⟨hs, hn₀.trans_le (by push_cast; linarith)⟩ : s ∈ Ioo (0 : ℝ) (((k + n₀ : ℕ) : ℝ) + 1))])
private lemma truncate_Ioo_mono (g : ℝ → ℝ≥0∞) : Monotone (truncIoo g) := fun _ _ hle s ↦
  (indicator_le_indicator_of_subset (Ioo_subset_Ioo_right (by exact_mod_cast Nat.succ_le_succ hle))
    (fun _ ↦ bot_le) s).trans (indicator_le_indicator (min_le_min_left _ (Nat.cast_le.mpr hle)))

private lemma setLIntegral_Ioo_rpow_le_integral_Ioo {σ : ℝ → ℝ≥0∞} {a b β : ℝ}
    (hσ : AEMeasurable σ (volume.restrict (Ioi 0))) (ha : 0 < a) (hab : a < b) (hβ : 1 < β) :
    (∫⁻ s in Ioo a b, σ s) ^ β ≤
      ENNReal.ofReal β * ∫⁻ s in Ioo a b, (∫⁻ r in Ioo 0 s, σ r) ^ (β - 1) * σ s := by
  let τ : ℝ → ℝ≥0∞ := (Ioi a).indicator σ
  have hτ_m : AEMeasurable τ (volume.restrict (Ioo 0 b)) :=
    (hσ.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).indicator measurableSet_Ioi
  have hIoo : Ioi a ∩ Ioo 0 b = Ioo a b :=
    Set.ext fun _ ↦ ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ha.trans h1, h2⟩⟩
  rw [show ∫⁻ s in Ioo a b, σ s = ∫⁻ s in Ioo 0 b, τ s by
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hIoo],
    ← lintegral_Ioo_mul_setLIntegral_Ioo_rpow_eq hτ_m (ha.trans hab) hβ]
  refine mul_le_mul_right ?_ _
  rw [lintegral_congr (g := (Ioi a).indicator (fun s ↦ (∫⁻ r in Ioo 0 s, τ r) ^ (β - 1) * σ s))
      fun s ↦ by by_cases hs : s ∈ Ioi a <;> simp [τ, hs],
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hIoo]
  refine lintegral_mono fun s ↦ ?_; gcongr with r; exact indicator_le_self _ _ _

private lemma exists_dyadic_level_seq {F : ℝ → ℝ} {N : ℝ} (hN : 0 < N)
    (hF_cont : ContinuousOn F (Icc 0 N)) (hF_mono : MonotoneOn F (Ici 0))
    (hF0 : F 0 = 0) (hF_const : ∀ t, N ≤ t → F t = F N) (hL_pos : 0 < F N) :
    ∃ (x : ℕ → ℝ) (K : ℤ), StrictAnti x ∧ (∀ m, 0 < x m ∧ x m ≤ N) ∧
      (∀ m, F (x m) - F (x (m + 1)) = (2 : ℝ) ^ (K - (m : ℤ) - 1)) ∧
      ({t ∈ Ioi (0 : ℝ) | 0 < F t} ⊆
        ⋃ m : ℕ, match m with | 0 => Ici (x 0) | k + 1 => Ico (x (k + 1)) (x k)) ∧
      (∀ (m : ℕ) (t : ℝ),
        t ∈ (match m with | 0 => Ici (x 0) | k + 1 => Ico (x (k + 1)) (x k)) →
        F t ≤ 4 * (2 : ℝ) ^ (K - (m : ℤ) - 1)) := by
  have hlog2 := Real.log_pos one_lt_two; set K : ℤ := ⌈Real.log (F N) / Real.log 2⌉ - 1
  have hK1 : (2 : ℝ) ^ K < F N := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
    simpa only [Real.exp_log hL_pos] using Real.exp_lt_exp.mpr ((lt_div_iff₀ hlog2).mp (by
      push_cast [K]; linarith [Int.ceil_lt_add_one (Real.log (F N) / Real.log 2)]) :
      (K : ℝ) * Real.log 2 < Real.log (F N))
  have hK2 : F N ≤ (2 : ℝ) ^ (K + 1) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
    simpa only [Real.exp_log hL_pos] using Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp (by
      rw [sub_add_cancel]; exact Int.le_ceil _) : Real.log (F N) ≤ ((K + 1 : ℤ) : ℝ) * Real.log 2)
  let S : ℕ → Set ℝ := fun m ↦ {t ∈ Icc (0 : ℝ) N | (2 : ℝ) ^ (K - (m : ℤ)) ≤ F t}
  let x : ℕ → ℝ := fun m ↦ sInf (S m); have hS_bdd (m : ℕ) : BddBelow (S m) := ⟨0, fun _ h ↦ h.1.1⟩
  have hx_mem (m : ℕ) : x m ∈ S m :=
    (hF_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨N, ⟨hN.le, le_rfl⟩, (zpow_le_zpow_right₀ one_le_two (by omega)).trans hK1.le⟩ (hS_bdd m)
  have hx_pos (m : ℕ) : 0 < x m := lt_of_le_of_ne (hx_mem m).1.1 fun h0 ↦ by
    have := (hx_mem m).2; rw [← h0, hF0] at this; exact not_lt.mpr this (zpow_pos zero_lt_two _)
  have hx_val (m : ℕ) : F (x m) = (2 : ℝ) ^ (K - (m : ℤ)) := by
    refine le_antisymm ?_ (hx_mem m).2; by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((hF_cont (x m) (hx_mem m).1).eventually (Ioi_mem_nhds hgt)))
    let t' := max 0 (x m - δ / 2); have ht'_lt : t' < x m := max_lt (hx_pos m) (by linarith)
    have ht'_mem : t' ∈ Icc (0 : ℝ) N := ⟨le_max_left _ _, ht'_lt.le.trans (hx_mem m).1.2⟩
    refine not_lt.mpr (csInf_le (hS_bdd m) ⟨ht'_mem, (hball ?_ ht'_mem).le⟩) ht'_lt
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt), neg_sub]
    linarith [le_max_right (0 : ℝ) (x m - δ / 2)]
  have hx_anti : StrictAnti x := strictAnti_nat_of_succ_lt fun m ↦ by
    by_contra hle; push Not at hle
    have h1 := hF_mono (hx_mem m).1.1 (hx_mem (m + 1)).1.1 hle
    rw [hx_val m, hx_val (m + 1)] at h1
    exact not_lt.mpr h1 (zpow_lt_zpow_right₀ one_lt_two (by omega))
  refine ⟨x, K, hx_anti, fun m ↦ ⟨hx_pos m, (hx_mem m).1.2⟩, fun m ↦ ?_, ?_, fun m t ht ↦ ?_⟩
  · rw [hx_val m, hx_val (m + 1), show K - ((m + 1 : ℕ) : ℤ) = K - (m : ℤ) - 1 by push_cast; omega,
      show (2 : ℝ) ^ (K - (m : ℤ)) = (2 : ℝ) ^ (K - (m : ℤ) - 1) * 2 by
        rw [← zpow_add_one₀ two_ne_zero]; congr 1; omega]; ring
  · intro t ⟨ht0, hFt⟩
    by_cases hge : (2 : ℝ) ^ K ≤ F t
    · exact mem_iUnion.mpr ⟨0, (le_total t N).elim
        (fun hle ↦ csInf_le (hS_bdd 0) ⟨⟨ht0.le, hle⟩, by simpa using hge⟩)
        (fun hgt ↦ (hx_mem 0).1.2.trans hgt)⟩
    · push Not at hge
      have hltN : t < N := by by_contra h; push Not at h; rw [hF_const t h] at hge; linarith
      have hEx : ∃ n : ℕ, (2 : ℝ) ^ (K - ((n + 1 : ℕ) : ℤ)) ≤ F t := by
        obtain ⟨n, hn⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2⁻¹ : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).const_mul
          ((2 : ℝ) ^ K)).eventually (by simpa using gt_mem_nhds hFt)).exists
        exact ⟨n, le_trans (le_of_eq (by rw [Function.comp_apply, sub_eq_add_neg,
          zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, inv_pow])) hn.le⟩
      classical
      set n := Nat.find hEx with hn_def
      have hlt_n : F t < (2 : ℝ) ^ (K - (n : ℤ)) := by
        cases hn : n with
        | zero => simpa using hge
        | succ k => exact lt_of_not_ge (Nat.find_min hEx (by rw [← hn_def, hn]; omega))
      refine mem_iUnion.mpr ⟨n + 1, csInf_le (hS_bdd (n + 1)) ⟨⟨ht0.le, hltN.le⟩,
        Nat.find_spec hEx⟩, ?_⟩
      by_contra hge_xn; push Not at hge_xn
      have := hF_mono (hx_mem n).1.1 ht0.le hge_xn; rw [hx_val n] at this; linarith
  · have h4 : (2 : ℝ) ^ (K - (m : ℤ) + 1) = 4 * (2 : ℝ) ^ (K - (m : ℤ) - 1) := by
      rw [show K - (m : ℤ) + 1 = (K - (m : ℤ) - 1) + 2 by omega, zpow_add₀ two_ne_zero]; norm_num
      ring
    cases m with
    | zero =>
      have hFtL : F t ≤ F N := (le_total t N).elim (hF_mono ((hx_pos 0).le.trans ht) hN.le)
        (fun hge ↦ (hF_const t hge).le)
      simp only [Nat.cast_zero, sub_zero] at h4 ⊢; linarith
    | succ k =>
      have hFt_lt : F t < (2 : ℝ) ^ (K - (k : ℤ)) := by
        by_contra hge; push Not at hge
        exact not_lt.mpr (csInf_le (hS_bdd k)
          ⟨⟨(hx_pos (k + 1)).le.trans ht.1, ht.2.le.trans (hx_mem k).1.2⟩, hge⟩) ht.2
      rw [show K - ((k + 1 : ℕ) : ℤ) + 1 = K - (k : ℤ) by push_cast; omega] at h4; linarith

private lemma exists_dyadic_hardy_partition {q : ℝ} (hq0 : 0 < q) {f h : ℝ → ℝ≥0∞}
    {M : ℕ} {N : ℝ} (hN : 0 < N) (hf_m : Measurable f) (hf_bd : ∀ s, f s ≤ M)
    (hf_supp : ∀ s, N ≤ s → f s = 0) (hpos : 0 < ∫⁻ s in Ioo 0 N, f s) :
    ∃ x : ℕ → ℝ, StrictAnti x ∧ (∀ m, 0 < x m) ∧
      ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t ≤
        ENNReal.ofReal 4 ^ q * ∑' m : ℕ,
          (∫⁻ s in Ioo (x (m + 1)) (x m), f s) ^ q * ∫⁻ s in Ioi (x m), h s := by
  let g : ℝ → ℝ := fun s ↦ (f s).toReal
  have hg_of (s : ℝ) : ENNReal.ofReal (g s) = f s :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hf_bd s))
  have hg_int : IntegrableOn g (Ioc 0 N) := integrableOn_toReal_Ioc_of_le hf_m hf_bd
  let F : ℝ → ℝ := fun t ↦ ∫ s in Ioc 0 (min t N), g s
  have hF_eq {t : ℝ} (ht : 0 ≤ t) : ENNReal.ofReal (F t) = eHardyOp f t := by
    rw [eHardyOp_def, ofReal_integral_eq_lintegral_ofReal
        (hg_int.mono_set (Ioc_subset_Ioc_right (min_le_right _ _)))
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
      setLIntegral_congr Ioo_ae_eq_Ioc.symm, lintegral_congr hg_of]
    rcases le_total t N with hle | hge
    · rw [min_eq_left hle]
    · rw [min_eq_right hge, (Ioo_union_Ico_eq_Ioo hN hge).symm, lintegral_union measurableSet_Ico
        (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 N) (h2 : _ ∈ Ico N t) ↦ not_lt.mpr h2.1 h1.2),
        setLIntegral_congr_fun measurableSet_Ico fun s hs ↦ hf_supp s hs.1, lintegral_zero,
        add_zero]
  have hF_cont : ContinuousOn F (Icc 0 N) :=
    (show ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Icc 0 N) by
      simpa [uIcc_of_le hN.le] using (((intervalIntegrable_iff_integrableOn_Ioc_of_le hN.le).mpr
        hg_int).absolutelyContinuousOnInterval_intervalIntegral (c := 0)
        (by simp [hN.le])).continuousOn).congr fun t ht ↦ by
      simp only [F, min_eq_left ht.2]; exact (intervalIntegral.integral_of_le ht.1).symm
  obtain ⟨x, K, hx_anti, hx_bd, hx_diff, hcover, hJ_bd⟩ := exists_dyadic_level_seq hN hF_cont
    (fun _ _ _ _ hab ↦ setIntegral_mono_set
      (hg_int.mono_set (Ioc_subset_Ioc_right (min_le_right _ _)))
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      (Eventually.of_forall (Ioc_subset_Ioc_right (min_le_min hab le_rfl))))
    (by simp [F, min_eq_left hN.le])
    (fun t ht ↦ by dsimp only [F]; rw [min_eq_right ht, min_self])
    (by have h1 := hF_eq hN.le; rw [eHardyOp_def] at h1; rwa [← h1, ENNReal.ofReal_pos] at hpos)
  have hIoo_f (m : ℕ) : ∫⁻ s in Ioo (x (m + 1)) (x m), f s =
      ENNReal.ofReal ((2 : ℝ) ^ (K - (m : ℤ) - 1)) := by
    have hsplit : eHardyOp f (x m) =
        eHardyOp f (x (m + 1)) + ∫⁻ s in Ioo (x (m + 1)) (x m), f s := by
      simp only [eHardyOp_def, setLIntegral_congr Ioo_ae_eq_Ioc]
      rw [← Ioc_union_Ioc_eq_Ioc (hx_bd (m + 1)).1.le (hx_anti (Nat.lt_succ_self m)).le,
        lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr fun _
          (h1 : _ ∈ Ioc 0 (x (m + 1))) (h2 : _ ∈ Ioc (x (m + 1)) (x m)) ↦ not_lt.mpr h1.2 h2.1)]
    rw [← hF_eq (hx_bd m).1.le, ← hF_eq (hx_bd (m + 1)).1.le] at hsplit
    rw [← hx_diff m, ENNReal.ofReal_sub _ (setIntegral_nonneg measurableSet_Ioc
      fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact (ENNReal.sub_eq_of_eq_add ENNReal.ofReal_ne_top (by rw [add_comm]; exact hsplit)).symm
  let J : ℕ → Set ℝ := fun m ↦ match m with | 0 => Ici (x 0) | k + 1 => Ico (x (k + 1)) (x k)
  have hJ_sub (m : ℕ) : J m ⊆ Ici (x m) := by
    cases m <;> [exact Subset.rfl; exact Ico_subset_Ici_self]
  refine ⟨x, hx_anti, fun m ↦ (hx_bd m).1, ?_⟩
  set P : Set ℝ := {t ∈ Ioi (0 : ℝ) | 0 < eHardyOp f t}
  have hPm : MeasurableSet P :=
    measurableSet_Ioi.inter (measurableSet_lt measurable_const (measurable_eHardyOp f))
  calc ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t
      = ∫⁻ t in P, (eHardyOp f t) ^ q * h t := by
        conv_lhs => rw [← union_sdiff_cancel (fun _ (ht : _ ∈ P) ↦ ht.1)]
        rw [lintegral_union (measurableSet_Ioi.diff hPm) disjoint_sdiff_self_right,
          setLIntegral_congr_fun (measurableSet_Ioi.diff hPm) fun t ht ↦ by
            rw [nonpos_iff_eq_zero.mp (not_lt.mp fun hp ↦ ht.2 ⟨ht.1, hp⟩),
              ENNReal.zero_rpow_of_pos hq0, zero_mul], lintegral_zero, add_zero]
    _ ≤ ∫⁻ t in ⋃ m, J m, (eHardyOp f t) ^ q * h t :=
        lintegral_mono_set fun t (ht : t ∈ P) ↦ hcover ⟨ht.1, by
          have h1 := ht.2; rw [← hF_eq ht.1.le, ENNReal.ofReal_pos] at h1; exact h1⟩
    _ ≤ ∑' m : ℕ, ∫⁻ t in J m, (eHardyOp f t) ^ q * h t := lintegral_iUnion_le J _
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun m ↦ ?_
      calc ∫⁻ t in J m, (eHardyOp f t) ^ q * h t
          ≤ ∫⁻ t in J m, (ENNReal.ofReal 4 * ∫⁻ s in Ioo (x (m + 1)) (x m), f s) ^ q * h t :=
            setLIntegral_mono_ae' (by cases m; exacts [measurableSet_Ici, measurableSet_Ico])
              (ae_of_all _ fun t ht ↦ by
                gcongr; rw [← hF_eq ((hx_bd m).1.le.trans (hJ_sub m ht)), hIoo_f m,
                  ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
                exact ENNReal.ofReal_le_ofReal (hJ_bd m t ht))
        _ = ENNReal.ofReal 4 ^ q * (∫⁻ s in Ioo (x (m + 1)) (x m), f s) ^ q * ∫⁻ t in J m, h t := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, lintegral_const_mul' _ _
              (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
                (ENNReal.rpow_lt_top_of_nonneg hq0.le (hIoo_f m ▸ ENNReal.ofReal_ne_top))).ne]
        _ ≤ _ := by
          rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right
            ((lintegral_mono_set (hJ_sub m)).trans_eq (setLIntegral_congr Ioi_ae_eq_Ici.symm)) _) _

private lemma lintegral_eHardyOp_rpow_mul_le_of_bounded (hq : 1 < q) (hqp : q < p)
    {f : ℝ → ℝ≥0∞} {M : ℕ} {N : ℝ} (hN : 0 < N)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hfω : ∀ᵐ s ∂volume.restrict (Ioi 0), f s = 0 ∨ (0 < ω s ∧ ω s < ⊤))
    (hf_m : Measurable f) (hf_bd : ∀ s, f s ≤ M) (hf_supp : ∀ s, N ≤ s → f s = 0) :
    (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal (4 * (q * (p - 1) / (p - q)) ^ ((p - q) / (p * q))) *
        (hardySinnamonConst p q h ω) ^ ((p - q) / (p * q)) *
        (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p) := by
  have hp := hq.trans hqp; have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans hq
  have hpq := sub_pos.mpr hqp; have hp1 := sub_pos.mpr hp
  have hβ : 1 < q * (p - 1) / (p - q) := (one_lt_div hpq).mpr (by nlinarith)
  have hβ1 : q * (p - 1) / (p - q) - 1 = p * (q - 1) / (p - q) := by field_simp [hpq.ne']; ring
  set σ := dualPowerWeightENNReal p ω
  rcases eq_or_ne (∫⁻ s in Ioo 0 N, f s) 0 with hN0 | hNpos
  · suffices ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t = 0 by
      rw [this, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)]; exact bot_le
    refine (setLIntegral_congr_fun measurableSet_Ioi (g := 0) fun t _ ↦ ?_).trans lintegral_zero
    have hHt0 : eHardyOp f t = 0 := (le_total t N).elim
      (fun hle ↦ (eHardyOp_def f t).trans
        (le_antisymm ((lintegral_mono_set (Ioo_subset_Ioo_right hle)).trans_eq hN0) bot_le))
      (fun hge ↦ by
        rw [eHardyOp_def, (Ioo_union_Ico_eq_Ioo hN hge).symm, lintegral_union measurableSet_Ico
          (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 N) (h2 : _ ∈ Ico N t) ↦
            not_lt.mpr h2.1 h1.2), hN0, zero_add,
          setLIntegral_congr_fun measurableSet_Ico fun s hs ↦ hf_supp s hs.1, lintegral_zero])
    change eHardyOp f t ^ q * h t = 0; rw [hHt0, ENNReal.zero_rpow_of_pos hq0, zero_mul]
  obtain ⟨x, hx_anti, hx_pos, hstep1⟩ :=
    exists_dyadic_hardy_partition hq0 hN hf_m hf_bd hf_supp (pos_iff_ne_zero.mpr hNpos)
  have hsub (m : ℕ) : Ioo (x (m + 1)) (x m) ⊆ Ioi (0 : ℝ) := fun s hs ↦ (hx_pos (m + 1)).trans hs.1
  have hstep2 (m : ℕ) : (∫⁻ s in Ioo (x (m + 1)) (x m), f s) ^ q ≤
      (∫⁻ s in Ioo (x (m + 1)) (x m), f s ^ p * ω s) ^ (q / p) *
        (∫⁻ s in Ioo (x (m + 1)) (x m), σ s) ^ (q * (1 - 1 / p)) := by
    set p' := p / (p - 1); have hc : p.HolderConjugate p' := .conjExponent hp
    have hμ := Measure.restrict_mono (hsub m) (le_rfl : volume ≤ volume)
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (x (m + 1)) (x m))) hc
      (f := fun s ↦ f s * ω s ^ (1 / p)) (g := fun s ↦ ω s ^ (-(1 / p)))
      (hf_m.aemeasurable.mul ((hω.mono_measure hμ).pow_const _)) ((hω.mono_measure hμ).pow_const _)
    rw [lintegral_congr_ae (g := fun s ↦ (f s * ω s ^ (1 / p)) * ω s ^ (-(1 / p))) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub m) hfω] with s hs
      rcases hs with hf0 | ⟨h0, hlt⟩
      · simp [hf0]
      · rw [mul_assoc, ← ENNReal.rpow_add _ _ h0.ne' hlt.ne, add_neg_cancel, ENNReal.rpow_zero,
          mul_one])]
    refine (ENNReal.rpow_le_rpow hH hq0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_eq_div, show 1 / p' * q = q * (1 - 1 / p) by simp only [p']; field_simp [hp0.ne',
        hp1.ne']]
    congr 2
    · exact lintegral_congr fun _ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one]
    · exact lintegral_congr fun _ ↦ by
        simp only [σ, dualPowerWeightENNReal_def, p', ← ENNReal.rpow_mul]
        congr 1; field_simp [hp0.ne', hp1.ne']
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ Ioo (x (m + 1)) (x m)) := by
    intro i j hij; wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact Set.disjoint_left.mpr fun _ hsi hsj ↦ by
      linarith [hsi.1, hsj.2, hx_anti.antitone (Nat.succ_le_of_lt hlt)]
  let a : ℕ → ℝ≥0∞ := fun m ↦ (∫⁻ s in Ioo (x (m + 1)) (x m), f s ^ p * ω s) ^ (q / p)
  let b : ℕ → ℝ≥0∞ := fun m ↦
    (∫⁻ s in Ioo (x (m + 1)) (x m), σ s) ^ (q * (1 - 1 / p)) * ∫⁻ s in Ioi (x m), h s
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count (Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hq0).mpr hqp, by field_simp [hp0.ne', hq0.ne', hpq.ne']; ring⟩ :
      (p / q).HolderConjugate (p / (p - q)))
    (measurable_of_countable a).aemeasurable (measurable_of_countable b).aemeasurable
  simp only [lintegral_count] at hH
  have hA : ∑' m : ℕ, a m ^ (p / q) ≤ ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s := by
    simp_rw [show ∀ m, a m ^ (p / q) = ∫⁻ s in Ioo (x (m + 1)) (x m), f s ^ p * ω s from
      fun m ↦ by simp only [a, ← ENNReal.rpow_mul,
        show (q / p) * (p / q) = 1 by field_simp [hp0.ne', hq0.ne'], ENNReal.rpow_one]]
    rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj]
    exact lintegral_mono_set (iUnion_subset hsub)
  have hB : ∑' m : ℕ, b m ^ (p / (p - q)) ≤
      ENNReal.ofReal (q * (p - 1) / (p - q)) * hardySinnamonConst p q h ω := by
    refine (tsum_le_tsum (g := fun m ↦ ENNReal.ofReal (q * (p - 1) / (p - q)) *
        ∫⁻ s in Ioo (x (m + 1)) (x m), (∫⁻ r in Ioi s, h r) ^ (p / (p - q)) *
          (∫⁻ r in Ioo 0 s, σ r) ^ (p * (q - 1) / (p - q)) * σ s) fun m ↦ ?_).trans ?_
    · rw [show b m ^ (p / (p - q)) = (∫⁻ s in Ioi (x m), h s) ^ (p / (p - q)) *
            (∫⁻ s in Ioo (x (m + 1)) (x m), σ s) ^ (q * (p - 1) / (p - q)) by
          dsimp only [b]; rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hp0 hpq).le,
            ← ENNReal.rpow_mul, mul_comm]; congr 2; field_simp [hp0.ne', hpq.ne']]
      calc _ ≤ (∫⁻ s in Ioi (x m), h s) ^ (p / (p - q)) *
              (ENNReal.ofReal (q * (p - 1) / (p - q)) * ∫⁻ s in Ioo (x (m + 1)) (x m),
                (∫⁻ r in Ioo 0 s, σ r) ^ (q * (p - 1) / (p - q) - 1) * σ s) := by
            gcongr; exact setLIntegral_Ioo_rpow_le_integral_Ioo
              (aemeasurable_dualPowerWeightENNReal hω) (hx_pos (m + 1))
              (hx_anti (Nat.lt_succ_self m)) hβ
        _ = ENNReal.ofReal (q * (p - 1) / (p - q)) *
              ∫⁻ s in Ioo (x (m + 1)) (x m), (∫⁻ r in Ioi (x m), h r) ^ (p / (p - q)) *
                ((∫⁻ r in Ioo 0 s, σ r) ^ (p * (q - 1) / (p - q)) * σ s) := by
            rw [hβ1, mul_left_comm, ← lintegral_const_mul''
              (f := fun s ↦ (∫⁻ r in Ioo 0 s, σ r) ^ (p * (q - 1) / (p - q)) * σ s) _
              ((((measurable_setLIntegral_Ioo σ).pow_const _).aemeasurable).mul
                ((aemeasurable_dualPowerWeightENNReal (p := p) hω).mono_measure
                  (Measure.restrict_mono (hsub m) le_rfl)))]
        _ ≤ _ := mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioo
              (ae_of_all _ fun _ hs ↦ by rw [← mul_assoc]; gcongr; exact hs.2.le)) _
    · rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj,
        hardySinnamonConst_def]; gcongr; exact iUnion_subset hsub
  rw [one_div, ENNReal.rpow_inv_le_iff hq0]; rw [one_div_div, one_div_div] at hH
  refine (hstep1.trans (mul_le_mul_right ((tsum_le_tsum fun m ↦ by
      change _ ≤ a m * b m; simpa only [a, b, mul_assoc] using mul_le_mul_left (hstep2 m) _).trans
    (hH.trans (mul_le_mul' (ENNReal.rpow_le_rpow hA (div_pos hq0 hp0).le)
      (ENNReal.rpow_le_rpow hB (div_pos hpq hp0).le)))) _)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans hβ), ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ENNReal.mul_rpow_of_nonneg _ _ (div_pos hpq hp0).le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (p - q) / (p * q) * q = (p - q) / p by field_simp [hp0.ne', hq0.ne'],
    show 1 / p * q = q / p by ring]; ring

/-- **Maz'ya–Sinnamon Theorem (1985/1991), sufficiency (`eHardyOp`)** for arbitrary a.e. measurable
weights `h, ω : ℝ → ℝ≥0∞` and `1 < q < p < ∞`. -/
theorem lintegral_eHardyOp_rpow_mul_le_of_lt (hq : 1 < q) (hqp : q < p) {f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hE : hardySinnamonConst p q h ω < ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal (4 * (q * (p - 1) / (p - q)) ^ ((p - q) / (p * q))) *
        (hardySinnamonConst p q h ω) ^ ((p - q) / (p * q)) *
        (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p) := by
  have hp := hq.trans hqp; have hq0 := zero_lt_one.trans hq; have hp0 := hq0.trans hqp
  have hB := hardyBradleyConst_lt_top_of_hardySinnamonConst_lt_top hq hqp hω hE
  set S : Set ℝ := {t ∈ Ioi (0 : ℝ) | ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s < ⊤}
  have hSm : MeasurableSet S := measurableSet_Ioi.inter
    (measurableSet_lt (measurable_setLIntegral_Ioo (dualPowerWeightENNReal p ω)) measurable_const)
  let f₀ : ℝ → ℝ≥0∞ := S.indicator f; have hf₀ : AEMeasurable f₀ (volume.restrict (Ioi 0)) :=
    hf.indicator hSm
  have hLHS_le : ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t ≤
      ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f₀ t) ^ q * h t := by
    conv_lhs => rw [← union_sdiff_cancel (fun _ (ht : _ ∈ S) ↦ ht.1)]
    rw [lintegral_union (measurableSet_Ioi.diff hSm) disjoint_sdiff_self_right,
      lintegral_congr_ae (g := fun _ ↦ 0) (((lintegral_eq_zero_iff' (hh.mono_measure
        (Measure.restrict_mono sdiff_subset le_rfl))).mp
        (setLIntegral_Ioi_sdiff_dualPowerWeight_lt_top_eq_zero hp hq0 hB)).mono fun t ht ↦ by
        change eHardyOp f t ^ q * h t = 0; rw [show h t = 0 from ht, mul_zero]),
      lintegral_zero, add_zero]
    refine (setLIntegral_congr_fun hSm fun t ht ↦ ?_).le.trans (lintegral_mono_set fun _ hx ↦ hx.1)
    congr 2; rw [eHardyOp_def, eHardyOp_def]; exact setLIntegral_congr_fun measurableSet_Ioo
      fun s hs ↦ (indicator_of_mem (show s ∈ S from ⟨hs.1,
        (lintegral_mono_set (Ioo_subset_Ioo_right hs.2.le)).trans_lt ht.2⟩) f).symm
  have hf₀_ω : ∀ᵐ s ∂volume.restrict (Ioi 0), f₀ s = 0 ∨ (0 < ω s ∧ ω s < ⊤) := by
    have h1 := ae_restrict_of_ae (s := Ioi (0 : ℝ)) ((ae_restrict_iff' hSm).mp
      (ae_pos_of_setLIntegral_Ioo_dualPowerWeight_lt_top hp hω))
    filter_upwards [h1, ae_eq_zero_of_lintegral_rpow_mul_lt_top hp0 hω hf hf_fin] with s hpos htop
    by_cases hmem : s ∈ S
    · rcases eq_or_ne (ω s) ⊤ with hωt | hωt
      · exact Or.inl (by simp [f₀, hmem, htop hωt])
      · exact Or.inr ⟨hpos hmem, lt_top_iff_ne_top.mpr hωt⟩
    · exact Or.inl (indicator_of_notMem hmem _)
  let f' := hf₀.mk f₀; let h' := hh.mk h
  have hf'_ω : ∀ᵐ s ∂volume.restrict (Ioi 0), f' s = 0 ∨ (0 < ω s ∧ ω s < ⊤) := by
    filter_upwards [hf₀_ω, hf₀.ae_eq_mk] with s hs heq; rwa [heq] at hs
  have hEqL : ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f₀ t) ^ q * h t =
      ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f' t) ^ q * h' t := lintegral_congr_ae <|
    hh.ae_eq_mk.mono fun t ht ↦ by dsimp only; rw [eHardyOp_congr_ae hf₀.ae_eq_mk t, ht]
  have hI_sup : ⨆ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), (eHardyOp (truncIoo f' n) t) ^ q * h' t =
      ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f' t) ^ q * h' t := by
    rw [← lintegral_iSup (f := fun n t ↦ (eHardyOp (truncIoo f' n) t) ^ q * h' t)
      (fun n ↦ ((measurable_eHardyOp _).pow_const _).mul hh.measurable_mk)
      (fun _ _ hle t ↦ mul_le_mul_left (ENNReal.rpow_le_rpow
        (eHardyOp_mono (truncate_Ioo_mono f' hle) t) hq0.le) (h' t))]
    refine lintegral_congr fun t ↦ ?_
    rw [← ENNReal.iSup_mul, ← ENNReal.iSup_rpow_of_pos hq0]; congr 2; simp only [eHardyOp_def]
    rw [← lintegral_iSup (measurable_truncIoo hf₀.measurable_mk) (truncate_Ioo_mono f')]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ truncate_Ioo_sup f' hs.1
  refine (ENNReal.rpow_le_rpow hLHS_le (one_div_pos.mpr hq0).le).trans ?_
  rw [hEqL, hardySinnamonConst_congr_ae hh.ae_eq_mk EventuallyEq.rfl, ← hI_sup,
    ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hq0)]
  refine iSup_le fun n ↦ (lintegral_eHardyOp_rpow_mul_le_of_bounded (M := n) (N := (n : ℝ) + 1)
    hq hqp (by positivity) hω (hf'_ω.mono fun s hs ↦ hs.imp
      (fun h0 ↦ le_antisymm ((truncIoo_le_left f' n s).trans_eq h0) bot_le) id)
    (measurable_truncIoo hf₀.measurable_mk n)
    (fun _ ↦ (indicator_le_self _ _ _).trans (min_le_right _ _))
    (fun _ hs ↦ indicator_of_notMem (fun (hm : _ ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)) ↦
      not_lt.mpr hs hm.2) _)).trans ?_
  refine mul_le_mul_right (ENNReal.rpow_le_rpow ((lintegral_mono fun s ↦ mul_le_mul_left
    (ENNReal.rpow_le_rpow (truncIoo_le_left f' n s) hp0.le) _).trans
    ((lintegral_congr_ae (g := fun s ↦ f₀ s ^ p * ω s)
      (hf₀.ae_eq_mk.symm.mono fun _ hs ↦ by dsimp only [f']; rw [hs])).trans_le
      (lintegral_mono fun s ↦ by gcongr; exact indicator_le_self _ _ _)))
    (one_div_pos.mpr hp0).le) _

private lemma exists_pos_domain_of_eHardyOp_bound (hq : 1 < q) (hqp : q < p)
    {h' ω' : ℝ → ℝ≥0∞} (hω'_m : Measurable ω') {C : ℝ≥0∞}
    (hC' : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h' t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω' s) ^ (1 / p)) :
    ∃ D : Set ℝ, MeasurableSet D ∧ D ⊆ Ioi (0 : ℝ) ∧ (∀ t ∈ D, Ioo 0 t ⊆ D) ∧
      (∀ᵐ s ∂volume.restrict D, ω' s ≠ 0) ∧
      hardySinnamonConst p q h' ω' = ∫⁻ t in D, (∫⁻ s in Ioi t, h' s) ^ (p / (p - q)) *
        (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω' s) ^ (p * (q - 1) / (p - q)) *
        dualPowerWeightENNReal p ω' t := by
  have hp0 := zero_lt_one.trans (hq.trans hqp); have hq0 := zero_lt_one.trans hq
  set Z : Set ℝ := {s | ω' s = 0}; have hZm : MeasurableSet Z := hω'_m (measurableSet_singleton 0)
  set D : Set ℝ := {t ∈ Ioi (0 : ℝ) | volume (Ioo 0 t ∩ Z) = 0}
  have hDm : MeasurableSet D := measurableSet_Ioi.inter (measurableSet_eq_fun (Monotone.measurable
    fun _ _ h ↦ measure_mono (inter_subset_inter_left _ (Ioo_subset_Ioo_right h))) measurable_const)
  refine ⟨D, hDm, fun _ h ↦ h.1, fun _ ht _ hs ↦ ⟨hs.1,
    measure_mono_null (inter_subset_inter_left _ (Ioo_subset_Ioo_right hs.2.le)) ht.2⟩, ?_, ?_⟩
  · rw [ae_iff, Measure.restrict_apply' hDm,
      show {a | ¬ω' a ≠ 0} ∩ D = D ∩ Z by ext a; simp [Z, and_comm]]
    let M : Set ℝ := {s ∈ D | ∀ t ∈ D, t ≤ s}
    refine measure_mono_null (t := M ∪ ⋃ r : {r : ℚ // (r : ℝ) ∈ D}, Ioo 0 (r.1 : ℝ) ∩ Z)
      (fun s ⟨hsD, hsZ⟩ ↦ by
        by_cases hmax : ∀ t ∈ D, t ≤ s
        · exact Or.inl ⟨hsD, hmax⟩
        · push Not at hmax; obtain ⟨t, htD, hst⟩ := hmax
          obtain ⟨r, hsr, hrt⟩ := exists_rat_btwn hst
          exact Or.inr (mem_iUnion.mpr ⟨⟨r, hsD.1.trans hsr, measure_mono_null
            (inter_subset_inter_left _ (Ioo_subset_Ioo_right hrt.le)) htD.2⟩, ⟨hsD.1, hsr⟩, hsZ⟩))
      (measure_union_null ((Set.Subsingleton.countable fun _ (hx : _ ∈ M) _ (hy : _ ∈ M) ↦
        le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)).measure_zero _)
        (measure_iUnion_null fun r ↦ r.2.2))
  · rw [hardySinnamonConst_def]
    conv_lhs => rw [← union_sdiff_cancel (fun _ (h : _ ∈ D) ↦ h.1)]
    rw [lintegral_union (measurableSet_Ioi.diff hDm) disjoint_sdiff_self_right]
    suffices ∫⁻ t in Ioi (0 : ℝ) \ D, (∫⁻ s in Ioi t, h' s) ^ (p / (p - q)) *
        (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω' s) ^ (p * (q - 1) / (p - q)) *
        dualPowerWeightENNReal p ω' t = 0 by rw [this, add_zero]
    refine (setLIntegral_congr_fun (measurableSet_Ioi.diff hDm) (g := 0)
      fun t ⟨ht0, htD⟩ ↦ ?_).trans lintegral_zero
    let f : ℝ → ℝ≥0∞ := (Ioo 0 t ∩ Z).indicator 1
    have hbd := hC' f (measurable_const.indicator (measurableSet_Ioo.inter hZm))
    rw [show ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω' s = 0 from
        (setLIntegral_congr_fun measurableSet_Ioi (g := 0) fun s _ ↦ by
          by_cases hs : s ∈ Ioo 0 t ∩ Z
          · have hωs : ω' s = 0 := hs.2; simp [f, hs, hωs]
          · simp [f, hs, ENNReal.zero_rpow_of_pos hp0]).trans lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0), mul_zero] at hbd
    have hlow : (volume (Ioo 0 t ∩ Z)) ^ q * ∫⁻ r in Ioi t, h' r = 0 := le_antisymm (by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq0.le
        ((measure_mono inter_subset_left).trans_lt (by simp)).ne).ne]
      refine (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun r hr ↦ ?_)).trans
        ((lintegral_mono_set (Ioi_subset_Ioi ht0.le)).trans_eq
          ((ENNReal.rpow_eq_zero_iff_of_pos (one_div_pos.mpr hq0)).mp (le_antisymm hbd bot_le)))
      gcongr; rw [eHardyOp_def, lintegral_indicator (measurableSet_Ioo.inter hZm),
        Measure.restrict_restrict (measurableSet_Ioo.inter hZm),
        inter_eq_left.mpr (inter_subset_left.trans (Ioo_subset_Ioo_right hr.le))]; simp) bot_le
    change (∫⁻ s in Ioi t, h' s) ^ (p / (p - q)) * _ * _ = 0
    rw [(mul_eq_zero.mp hlow).resolve_left ((ENNReal.rpow_eq_zero_iff_of_pos hq0).not.mpr
      (fun h0 ↦ htD ⟨ht0, h0⟩)), ENNReal.zero_rpow_of_pos (div_pos hp0 (sub_pos.mpr hqp)),
      zero_mul, zero_mul]

private lemma hardySinnamonConst_truncated_step (hq : 1 < q) (hqp : q < p)
    {h' ω' hn σn : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hhn_m : Measurable hn)
    (hσn_m : Measurable σn) (hhn_le : ∀ t, hn t ≤ h' t)
    (hC' : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h' t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω' s) ^ (1 / p))
    (hRHS : ∫⁻ s in Ioi (0 : ℝ), ((∫⁻ r in Ioi s, hn r) ^ (1 / (p - q)) *
        (∫⁻ r in Ioo 0 s, σn r) ^ ((q - 1) / (p - q)) * σn s) ^ p * ω' s =
      ∫⁻ t in Ioi (0 : ℝ), (∫⁻ r in Ioi t, hn r) ^ (p / (p - q)) *
        (∫⁻ r in Ioo 0 t, σn r) ^ (p * (q - 1) / (p - q)) * σn t)
    (hIn_lt : ∫⁻ t in Ioi (0 : ℝ), (∫⁻ r in Ioi t, hn r) ^ (p / (p - q)) *
        (∫⁻ r in Ioo 0 t, σn r) ^ (p * (q - 1) / (p - q)) * σn t < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), (∫⁻ r in Ioi t, hn r) ^ (p / (p - q)) *
        (∫⁻ r in Ioo 0 t, σn r) ^ (p * (q - 1) / (p - q)) * σn t) ^ ((p - q) / (p * q)) ≤
      ENNReal.ofReal ((p - 1) / (p - q) * (p / (q * (p - 1))) ^ (1 / q)) * C := by
  have hp := hq.trans hqp; have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans hq
  have hpq := sub_pos.mpr hqp; have hp1 := sub_pos.mpr hp
  have hrexp : 0 < (p - q) / (p * q) := div_pos hpq (mul_pos hp0 hq0)
  set Un := fun t : ℝ ↦ ∫⁻ s in Ioo 0 t, σn s; set Vn := fun t : ℝ ↦ ∫⁻ s in Ioi t, hn s
  set In := ∫⁻ t in Ioi (0 : ℝ), Vn t ^ (p / (p - q)) * Un t ^ (p * (q - 1) / (p - q)) * σn t
  rcases eq_or_ne In 0 with hI0 | hI0
  · rw [hI0, ENNReal.zero_rpow_of_pos hrexp]; exact bot_le
  let fn : ℝ → ℝ≥0∞ := fun s ↦ Vn s ^ (1 / (p - q)) * Un s ^ ((q - 1) / (p - q)) * σn s
  have hfn_m : Measurable fn := (((measurable_setLIntegral_Ioi hn).pow_const _).mul
    ((measurable_setLIntegral_Ioo σn).pow_const _)).mul hσn_m
  have hH_low {t : ℝ} (ht : 0 < t) : ENNReal.ofReal ((p - q) / (p - 1)) * Vn t ^ (1 / (p - q)) *
      Un t ^ ((p - 1) / (p - q)) ≤ eHardyOp fn t := by
    rw [eHardyOp_def, ← lintegral_Ioo_mul_setLIntegral_Ioo_rpow_eq hσn_m.aemeasurable ht
        ((one_lt_div hpq).mpr (by linarith)),
      show (p - 1) / (p - q) - 1 = (q - 1) / (p - q) by field_simp [hpq.ne']; ring,
      show ∀ a b c d : ℝ≥0∞, a * b * (c * d) = (a * c) * (b * d) by intros; ring,
      show ENNReal.ofReal ((p - q) / (p - 1)) * ENNReal.ofReal ((p - 1) / (p - q)) = 1 by
        rw [← ENNReal.ofReal_mul (div_pos hpq hp1).le, show (p - q) / (p - 1) * ((p - 1) / (p - q))
          = 1 by field_simp [hpq.ne', hp1.ne'], ENNReal.ofReal_one], one_mul,
      ← lintegral_const_mul'' (f := fun s ↦ Un s ^ ((q - 1) / (p - q)) * σn s) _
        (((measurable_setLIntegral_Ioo σn).pow_const _).mul hσn_m).aemeasurable]
    refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs ↦ ?_)
    dsimp only [fn]; rw [← mul_assoc]; gcongr; exact lintegral_mono_set (Ioi_subset_Ioi hs.2.le)
  have hLHS : ENNReal.ofReal (((p - q) / (p - 1)) ^ q * (q * (p - 1) / p)) * In ≤
      ∫⁻ t in Ioi (0 : ℝ), (eHardyOp fn t) ^ q * h' t := by
    have hton := sinnamon_tonelli_identity (α := p / (p - q)) (β := q * (p - 1) / (p - q))
      ((one_lt_div hpq).mpr (by linarith)) ((one_lt_div hpq).mpr (by nlinarith))
      hhn_m.aemeasurable hσn_m.aemeasurable
    rw [show p / (p - q) - 1 = q / (p - q) by field_simp [hpq.ne']; ring,
      show q * (p - 1) / (p - q) - 1 = p * (q - 1) / (p - q) by field_simp [hpq.ne']; ring,
      show q * (p - 1) / (p - q) / (p / (p - q)) = q * (p - 1) / p by
        field_simp [hpq.ne', hp0.ne']] at hton
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hpq hp1).le _),
      ← ENNReal.ofReal_rpow_of_pos (div_pos hpq hp1), mul_assoc, ← hton,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top).ne]
    refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦
      le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.rpow_le_rpow (hH_low ht) hq0.le) (hhn_le t)))
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show 1 / (p - q) * q = q / (p - q) by ring,
      show (p - 1) / (p - q) * q = q * (p - 1) / (p - q) by ring]; ring
  have hbd := (ENNReal.rpow_le_rpow hLHS (one_div_pos.mpr hq0).le).trans
    ((hC' fn hfn_m).trans_eq (by rw [hRHS]))
  have hinv_c : ENNReal.ofReal ((p - 1) / (p - q) * (p / (q * (p - 1))) ^ (1 / q)) *
      ENNReal.ofReal (((p - q) / (p - 1)) ^ q * (q * (p - 1) / p)) ^ (1 / q) = 1 := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    convert ENNReal.ofReal_one
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hq0.ne', Real.rpow_one, mul_mul_mul_comm,
      ← Real.mul_rpow (by positivity) (by positivity),
      show (p - 1) / (p - q) * ((p - q) / (p - 1)) = 1 by field_simp [hpq.ne', hp1.ne'],
      show p / (q * (p - 1)) * (q * (p - 1) / p) = 1 by field_simp [hp0.ne', hq0.ne', hp1.ne'],
      Real.one_rpow, one_mul]
  refine (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hIn_lt.ne).ne'
    (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le hIn_lt.ne).ne).mp ?_
  rw [← ENNReal.rpow_add _ _ hI0 hIn_lt.ne,
    show (p - q) / (p * q) + 1 / p = 1 / q by field_simp [hp0.ne', hq0.ne']; ring,
    show In ^ (1 / q) = ENNReal.ofReal ((p - 1) / (p - q) * (p / (q * (p - 1))) ^ (1 / q)) *
      (ENNReal.ofReal (((p - q) / (p - 1)) ^ q * (q * (p - 1) / p)) * In) ^ (1 / q) by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le, ← mul_assoc, hinv_c, one_mul]]
  exact (mul_le_mul_right hbd _).trans_eq (by ring)

private lemma setLIntegral_le_mul_ofReal_of_supp {s : Set ℝ} {R : ℝ} {c : ℝ≥0∞}
    {g : ℝ → ℝ≥0∞} (hg : ∀ x, g x ≤ (Ioo 0 R).indicator (fun _ ↦ c) x) :
    ∫⁻ x in s, g x ≤ c * ENNReal.ofReal R :=
  (lintegral_mono hg).trans ((lintegral_indicator measurableSet_Ioo _).trans_le <| by
    rw [Measure.restrict_restrict measurableSet_Ioo]
    exact (lintegral_mono_set inter_subset_left).trans_eq
      (by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]))

/-- **Maz'ya–Sinnamon Theorem (1985/1991), necessity (`eHardyOp`)** for `1 < q < p < ∞`. -/
theorem hardySinnamonConst_rpow_le_of_eHardyOp_bound (hq : 1 < q) (hqp : q < p)
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) :
    (hardySinnamonConst p q h ω) ^ ((p - q) / (p * q)) ≤
      ENNReal.ofReal ((p - 1) / (p - q) * (p / (q * (p - 1))) ^ (1 / q)) * C := by
  have hp := hq.trans hqp; have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans hq
  have hpq := sub_pos.mpr hqp; have hp1 := sub_pos.mpr hp; have hq1 := sub_pos.mpr hq
  have hrexp := div_pos hpq (mul_pos hp0 hq0); have hp_div := div_pos hp0 hpq
  have hpq_div := div_pos (mul_pos hp0 hq1) hpq
  rcases eq_or_ne C ⊤ with rfl | hCtop
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos (div_pos hp1 hpq)
      (Real.rpow_pos_of_pos (div_pos hp0 (mul_pos hq0 hp1)) _))).ne']; exact le_top
  let h' := hh.mk h; let ω' := hω.mk ω; let σ' := dualPowerWeightENNReal p ω'
  have hσ'_m : Measurable σ' := by
    rw [show σ' = fun s ↦ (ω' s) ^ (-(1 / (p - 1))) from funext (dualPowerWeightENNReal_def p ω')]
    exact hω.measurable_mk.pow_const _
  rw [hardySinnamonConst_congr_ae hh.ae_eq_mk hω.ae_eq_mk]
  have hC' (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h' t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω' s) ^ (1 / p) := by
    simpa only [lintegral_congr_ae (hh.ae_eq_mk.mono fun t ht ↦
        congrArg (eHardyOp f t ^ q * ·) ht),
      lintegral_congr_ae (hω.ae_eq_mk.mono fun s hs ↦ congrArg (f s ^ p * ·) hs)] using hC f hf
  obtain ⟨D, hDm, hDsub, hDdown, hω'_pos_D, hE_eq_D⟩ :=
    exists_pos_domain_of_eHardyOp_bound hq hqp hω.measurable_mk hC'
  let A : ℕ → Set ℝ := fun n ↦ D ∩ Ioo (0 : ℝ) ((n : ℝ) + 1) ∩
    {s | (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ω' s) ∧ ω' s ≤ ((n + 1 : ℕ) : ℝ≥0∞)}
  have hAm (n : ℕ) : MeasurableSet (A n) := (hDm.inter measurableSet_Ioo).inter
    ((measurableSet_le measurable_const hω.measurable_mk).inter
      (measurableSet_le hω.measurable_mk measurable_const))
  let σn : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (A n).indicator σ'
  have hσn_m (n : ℕ) : Measurable (σn n) := hσ'_m.indicator (hAm n)
  have hσn_mono : Monotone σn := fun _ _ hle ↦ indicator_le_indicator_of_subset
    (fun _ ⟨⟨hsD, hs1, hs2⟩, h1, h2⟩ ↦ ⟨⟨hsD, hs1,
      hs2.trans_le (by exact_mod_cast Nat.succ_le_succ hle)⟩, le_trans (by gcongr) h1,
      h2.trans (by gcongr)⟩) (fun _ ↦ bot_le)
  have hσn_sup_D : ∀ᵐ s ∂volume.restrict D, ⨆ n : ℕ, σn n s = σ' s := by
    filter_upwards [hω'_pos_D, ae_restrict_mem hDm] with s hs0 hsD
    rcases eq_or_ne (ω' s) ⊤ with htop | htop
    · simp [show σ' s = 0 by simp only [σ', dualPowerWeightENNReal_def, htop]; exact
        ENNReal.top_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hp1)), σn]
    · obtain ⟨n₁, hn₁⟩ := exists_nat_gt s; obtain ⟨n₂, hn₂⟩ := ENNReal.exists_nat_gt htop
      obtain ⟨n₃, hn₃⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hs0)
      set m := max n₁ (max n₂ n₃)
      have hmem : s ∈ A m := ⟨⟨hsD, hDsub hsD,
          hn₁.trans_le (by exact_mod_cast (by omega : n₁ ≤ m + 1))⟩,
        ENNReal.inv_le_iff_inv_le.mpr (hn₃.le.trans (Nat.cast_le.mpr (by omega))),
        hn₂.le.trans (Nat.cast_le.mpr (by omega))⟩
      exact le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ _)
        (le_iSup_of_le m (by simp only [σn, indicator_of_mem hmem]; exact le_rfl))
  let In : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioi t, truncIoo h' n s) ^
    (p / (p - q)) * (∫⁻ s in Ioo 0 t, σn n s) ^ (p * (q - 1) / (p - q)) * σn n t
  have hIn_sup : ⨆ n : ℕ, In n = hardySinnamonConst p q h' ω' := by
    rw [hE_eq_D]
    have hV_m (t : ℝ) : Monotone fun n ↦ (∫⁻ s in Ioi t, truncIoo h' n s) ^ (p / (p - q)) :=
      fun _ _ hle ↦ ENNReal.rpow_le_rpow (lintegral_mono (truncate_Ioo_mono h' hle)) hp_div.le
    have hU_m (t : ℝ) : Monotone fun n ↦ (∫⁻ s in Ioo 0 t, σn n s) ^ (p * (q - 1) / (p - q)) :=
      fun _ _ hle ↦ ENNReal.rpow_le_rpow (lintegral_mono (hσn_mono hle)) hpq_div.le
    simp_rw [show ∀ n, In n = ∫⁻ t in D, (∫⁻ s in Ioi t, truncIoo h' n s) ^ (p / (p - q)) *
        (∫⁻ s in Ioo 0 t, σn n s) ^ (p * (q - 1) / (p - q)) * σn n t from fun n ↦ by
      dsimp only [In]; conv_lhs => rw [← union_sdiff_cancel hDsub]
      rw [lintegral_union (measurableSet_Ioi.diff hDm) disjoint_sdiff_self_right,
        (setLIntegral_congr_fun (measurableSet_Ioi.diff hDm) (g := 0) fun t ht ↦ by
          change _ * (A n).indicator σ' t = 0
          rw [indicator_of_notMem (fun (hm : t ∈ A n) ↦ ht.2 hm.1.1), mul_zero]).trans
          lintegral_zero, add_zero]]
    rw [← lintegral_iSup (f := fun n t ↦ (∫⁻ s in Ioi t, truncIoo h' n s) ^ (p / (p - q)) *
        (∫⁻ s in Ioo 0 t, σn n s) ^ (p * (q - 1) / (p - q)) * σn n t)
      (fun n ↦ (((measurable_setLIntegral_Ioi _).pow_const _).mul
        ((measurable_setLIntegral_Ioo _).pow_const _)).mul (hσn_m n))
      (fun _ _ hle t ↦ mul_le_mul' (mul_le_mul' (hV_m t hle) (hU_m t hle)) (hσn_mono hle t))]
    refine lintegral_congr_ae ?_
    filter_upwards [hσn_sup_D, ae_restrict_mem hDm] with t htσ htD
    rw [iSup_mul_of_monotone (fun _ _ hle ↦ mul_le_mul' (hV_m t hle) (hU_m t hle))
        (fun _ _ hle ↦ hσn_mono hle t), iSup_mul_of_monotone (hV_m t) (hU_m t),
      ← ENNReal.iSup_rpow_of_pos hp_div, ← ENNReal.iSup_rpow_of_pos hpq_div,
      ← lintegral_iSup (measurable_truncIoo hh.measurable_mk) (truncate_Ioo_mono h'),
      ← lintegral_iSup hσn_m hσn_mono, setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
        truncate_Ioo_sup h' ((hDsub htD).trans hs),
      lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (hDdown t htD) hσn_sup_D), htσ]
  rw [← hIn_sup, ENNReal.iSup_rpow_of_pos hrexp]; refine iSup_le fun n ↦ ?_
  have hσn_bd (s : ℝ) : σn n s ≤ (((n + 1 : ℕ) : ℝ≥0∞)) ^ (1 / (p - 1)) := by
    by_cases hs : s ∈ A n
    · simp only [σn, indicator_of_mem hs, σ', dualPowerWeightENNReal_def, ENNReal.rpow_neg,
        ← ENNReal.inv_rpow]
      exact ENNReal.rpow_le_rpow (by simpa using ENNReal.inv_le_inv.mpr hs.2.1)
        (one_div_pos.mpr hp1).le
    · simp [σn, hs]
  have hIn_lt : In n < ⊤ := by
    have hc1 := ENNReal.rpow_lt_top_of_nonneg (x := ((n + 1 : ℕ) : ℝ≥0∞))
      (one_div_pos.mpr hp1).le (ENNReal.natCast_ne_top _)
    have hUn_bd (t : ℝ) : ∫⁻ s in Ioo 0 t, σn n s ≤ _ * ENNReal.ofReal ((n : ℝ) + 1) :=
      setLIntegral_le_mul_ofReal_of_supp fun s ↦ by
        by_cases hs : s ∈ A n; · rw [indicator_of_mem hs.1.2]; exact hσn_bd s
        · simp [σn, hs]
    refine (setLIntegral_le_mul_ofReal_of_supp fun t ↦ by
      by_cases ht : t ∈ A n
      · rw [indicator_of_mem ht.1.2]
        exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow (setLIntegral_le_mul_ofReal_of_supp
          fun _ ↦ indicator_le_indicator (min_le_right _ _)) hp_div.le)
          (ENNReal.rpow_le_rpow (hUn_bd t) hpq_div.le)) (hσn_bd t)
      · simp [σn, ht]).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp_div.le (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        ENNReal.ofReal_lt_top).ne)
      (ENNReal.rpow_lt_top_of_nonneg hpq_div.le (ENNReal.mul_lt_top hc1
        ENNReal.ofReal_lt_top).ne)) hc1) ENNReal.ofReal_lt_top)
  refine hardySinnamonConst_truncated_step hq hqp (measurable_truncIoo hh.measurable_mk n) (hσn_m n)
    (truncIoo_le_left h' n) hC' (setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_) hIn_lt
  by_cases hs : s ∈ A n
  · simp only [σn, indicator_of_mem hs, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul, mul_assoc]
    rw [show 1 / (p - q) * p = p / (p - q) by ring,
      show (q - 1) / (p - q) * p = p * (q - 1) / (p - q) by ring,
      show σ' s ^ p * ω' s = σ' s by
        simp only [σ', dualPowerWeightENNReal_def, ← ENNReal.rpow_mul]
        nth_rw 2 [← ENNReal.rpow_one (ω' s)]
        rw [← ENNReal.rpow_add _ _ (lt_of_lt_of_le (ENNReal.inv_pos.mpr
          (ENNReal.natCast_ne_top _)) hs.2.1).ne' (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
          hs.2.2)]; congr 1; field_simp [hp1.ne']; ring]
  · simp [σn, hs, ENNReal.zero_rpow_of_pos hp0]

private lemma exists_op_bound_iff_const_lt_top {T : (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞} {E : ℝ≥0∞}
    (hq : 1 < q) (hqp : q < p) {c₁ c₂ : ℝ}
    (hnec : ∀ {C : ℝ≥0∞}, (∀ f : ℝ → ℝ≥0∞, Measurable f →
        (∫⁻ t in Ioi (0 : ℝ), (T f t) ^ q * h t) ^ (1 / q) ≤
          C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) →
      E ^ ((p - q) / (p * q)) ≤ ENNReal.ofReal c₁ * C)
    (hsuf : E < ⊤ → ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s < ⊤ →
      (∫⁻ t in Ioi (0 : ℝ), (T f t) ^ q * h t) ^ (1 / q) ≤
        ENNReal.ofReal c₂ * E ^ ((p - q) / (p * q)) *
          (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) :
    (∃ C < ⊤, ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      (∫⁻ t in Ioi (0 : ℝ), (T f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) ↔ E < ⊤ := by
  have hp0 := zero_lt_one.trans (hq.trans hqp)
  have hrexp : 0 < (p - q) / (p * q) :=
    div_pos (sub_pos.mpr hqp) (mul_pos hp0 (zero_lt_one.trans hq))
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦ lt_top_iff_ne_top.mpr ((ENNReal.rpow_eq_top_iff_of_pos hrexp).not.mp
      ((hnec fun f hf ↦ hC f hf.aemeasurable).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCtop)).ne),
    fun hE ↦ ⟨max (ENNReal.ofReal c₂ * E ^ ((p - q) / (p * q))) 1,
      max_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hrexp.le hE.ne)) ENNReal.one_lt_top,
      fun f hf ↦ by
        rcases eq_or_ne (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ⊤ with htop | hfin
        · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0),
            ENNReal.mul_top (pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))]
          exact le_top
        · exact (hsuf hE f hf (lt_top_iff_ne_top.mpr hfin)).trans
            (mul_le_mul_left (le_max_left _ _) _)⟩⟩

/-- **Maz'ya–Sinnamon Theorem (1985/1991), exact characterization (`eHardyOp`, `E_2`)** for
arbitrary a.e. measurable weights `h, ω : ℝ → ℝ≥0∞` and `1 < q < p < ∞`. -/
theorem exists_eHardyOp_bound_iff_hardySinnamonConst_lt_top (hq : 1 < q) (hqp : q < p)
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    (∃ C < ⊤, ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) ↔ hardySinnamonConst p q h ω < ⊤ :=
  exists_op_bound_iff_const_lt_top hq hqp (hardySinnamonConst_rpow_le_of_eHardyOp_bound hq hqp hh
    hω) (fun hE _ hf hf_fin ↦ lintegral_eHardyOp_rpow_mul_le_of_lt hq hqp hh hω hf hE hf_fin)
/-- **Maz'ya–Sinnamon Theorem (1985/1991), exact characterization (`eHardyOp`, `E_3`)** for
arbitrary a.e. measurable weights `h, ω : ℝ → ℝ≥0∞` and `1 < q < p < ∞`. -/
theorem exists_eHardyOp_bound_iff_hardySinnamonDualConst_lt_top (hq : 1 < q) (hqp : q < p)
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    (∃ C < ⊤, ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) ↔
      hardySinnamonDualConst p q h ω < ⊤ :=
  (exists_eHardyOp_bound_iff_hardySinnamonConst_lt_top hq hqp hh hω).trans
    (hardySinnamonDualConst_lt_top_iff hq hqp hh hω).symm
end SinnamonForward

/-! ### Section 6: Conjugate Maz'ya–Sinnamon Theorem (`1 < q < p < ∞`) for `eConjHardyOp` -/
section SinnamonConj
variable {p q : ℝ} {h ω : ℝ → ℝ≥0∞}

/-- **Conjugate Maz'ya–Sinnamon Theorem, sufficiency (`eConjHardyOp`)** for arbitrary a.e.
measurable weights `h, ω : ℝ → ℝ≥0∞` and `1 < q < p < ∞`. -/
theorem lintegral_eConjHardyOp_rpow_mul_le_of_lt (hq : 1 < q) (hqp : q < p) {f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) (hE : conjHardySinnamonConst p q h ω < ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal (4 * (q * (p - 1) / (p - q)) ^ ((p - q) / (p * q))) *
        (conjHardySinnamonConst p q h ω) ^ ((p - q) / (p * q)) *
        (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p) := by
  have hp := hq.trans hqp
  rw [show ∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ q * h t = ∫⁻ t in Ioi (0 : ℝ),
        (eHardyOp (fun s ↦ f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) t) ^ q *
          (h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2)) by
      rw [← lintegral_Ioi_zero_inv_comp (fun u ↦ (eConjHardyOp f u) ^ q * h u)]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [eHardyOp_inv_mul_sq f ht, mul_assoc],
    ← hardySinnamonConst_inv_weights hp h ω, ← lintegral_Ioi_rpow_mul_inv_weight hp f ω]
  exact lintegral_eHardyOp_rpow_mul_le_of_lt hq hqp (aemeasurable_inv_mul_sq' hh)
    (aemeasurable_inv_weight hω) (aemeasurable_inv_mul_sq' hf)
    (by rwa [hardySinnamonConst_inv_weights hp h ω])
    (by rwa [lintegral_Ioi_rpow_mul_inv_weight hp f ω])

/-- **Conjugate Maz'ya–Sinnamon Theorem, necessity (`eConjHardyOp`)** for `1 < q < p < ∞`. -/
theorem conjHardySinnamonConst_rpow_le_of_eConjHardyOp_bound (hq : 1 < q) (hqp : q < p)
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    {C : ℝ≥0∞} (hC : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) :
    (conjHardySinnamonConst p q h ω) ^ ((p - q) / (p * q)) ≤
      ENNReal.ofReal ((p - 1) / (p - q) * (p / (q * (p - 1))) ^ (1 / q)) * C := by
  have hp := hq.trans hqp; rw [← hardySinnamonConst_inv_weights hp h ω]
  refine hardySinnamonConst_rpow_le_of_eHardyOp_bound hq hqp (aemeasurable_inv_mul_sq' hh)
    (aemeasurable_inv_weight hω) fun g hg ↦ ?_
  let f := fun u ↦ g u⁻¹ * ENNReal.ofReal (u⁻¹ ^ 2)
  have hf_inv (s : ℝ) (hs : 0 < s) : f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2) = g s := by
    simp only [f, inv_inv, mul_assoc, ofReal_sq_mul_inv_sq hs, mul_one]
  rw [show ∫⁻ t in Ioi (0 : ℝ), (eHardyOp g t) ^ q * (h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2)) =
        ∫⁻ u in Ioi (0 : ℝ), (eConjHardyOp f u) ^ q * h u by
      rw [← lintegral_Ioi_zero_inv_comp (fun u ↦ (eConjHardyOp f u) ^ q * h u)]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [show eConjHardyOp f t⁻¹ = eHardyOp g t by
          rw [← eHardyOp_inv_mul_sq f ht, eHardyOp_def, eHardyOp_def]
          exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hf_inv s hs.1, mul_assoc],
    show ∫⁻ s in Ioi (0 : ℝ), g s ^ p * (ω s⁻¹ * ENNReal.ofReal (s ^ (2 * (p - 1)))) =
        ∫⁻ u in Ioi (0 : ℝ), f u ^ p * ω u by
      rw [← lintegral_Ioi_rpow_mul_inv_weight hp f ω]
      exact setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [hf_inv s hs]]
  exact hC f ((hg.comp measurable_inv).mul
    (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2)))

/-- **Conjugate Maz'ya–Sinnamon Theorem, exact characterization (`eConjHardyOp`, `E_2`)**. -/
theorem exists_eConjHardyOp_bound_iff_conjHardySinnamonConst_lt_top (hq : 1 < q) (hqp : q < p)
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    (∃ C < ⊤, ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      (∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) ↔
      conjHardySinnamonConst p q h ω < ⊤ := exists_op_bound_iff_const_lt_top hq hqp
  (conjHardySinnamonConst_rpow_le_of_eConjHardyOp_bound hq hqp hh hω)
  (fun hE _ hf hf_fin ↦ lintegral_eConjHardyOp_rpow_mul_le_of_lt hq hqp hh hω hf hE hf_fin)
/-- **Conjugate Maz'ya–Sinnamon Theorem, exact characterization (`eConjHardyOp`, `E_3`)**. -/
theorem exists_eConjHardyOp_bound_iff_conjHardySinnamonDualConst_lt_top (hq : 1 < q) (hqp : q < p)
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    (∃ C < ⊤, ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      (∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) ↔
      conjHardySinnamonDualConst p q h ω < ⊤ :=
  (exists_eConjHardyOp_bound_iff_conjHardySinnamonConst_lt_top hq hqp hh hω).trans
    (conjHardySinnamonDualConst_lt_top_iff hq hqp hh hω).symm
end SinnamonConj

/-! ### Section 7: Bochner / Real-Valued Corollaries -/
section BochnerSinnamon
variable {p q : ℝ}

/-- Extended-norm Maz'ya–Sinnamon inequality for `hardyOp` (`1 < q < p < ∞`). -/
theorem lintegral_enorm_hardyOp_rpow_mul_le_of_lt (hq : 1 < q) (hqp : q < p) {h ω : ℝ → ℝ≥0∞}
    {f : ℝ → ℝ} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hE : hardySinnamonConst p q h ω < ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), ‖hardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal (4 * (q * (p - 1) / (p - q)) ^ ((p - q) / (p * q))) *
        (hardySinnamonConst p q h ω) ^ ((p - q) / (p * q)) *
        (∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p * ω s) ^ (1 / p) :=
  (by have := zero_lt_one.trans hq; gcongr with t; exact enorm_hardyOp_le_eHardyOp_enorm f t :
    _ ≤ _).trans (lintegral_eHardyOp_rpow_mul_le_of_lt hq hqp hh hω hf.eNorm hE hf_fin)
/-- Extended-norm Maz'ya–Sinnamon inequality for `conjHardyOp` (`1 < q < p < ∞`). -/
theorem lintegral_enorm_conjHardyOp_rpow_mul_le_of_lt (hq : 1 < q) (hqp : q < p) {h ω : ℝ → ℝ≥0∞}
    {f : ℝ → ℝ} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hE : conjHardySinnamonConst p q h ω < ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), ‖conjHardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal (4 * (q * (p - 1) / (p - q)) ^ ((p - q) / (p * q))) *
        (conjHardySinnamonConst p q h ω) ^ ((p - q) / (p * q)) *
        (∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p * ω s) ^ (1 / p) :=
  (by have := zero_lt_one.trans hq; gcongr with t
      exact enorm_conjHardyOp_le_eConjHardyOp_enorm f t : _ ≤ _).trans
    (lintegral_eConjHardyOp_rpow_mul_le_of_lt hq hqp hh hω hf.eNorm hE hf_fin)

private lemma lintegral_enorm_rpow_mul_ofReal_eq' {r : ℝ} (hr : 0 ≤ r) {u w : ℝ → ℝ}
    (hw : ∀ᵐ x ∂volume.restrict (Ioi 0), 0 ≤ w x)
    (hi : IntegrableOn (fun x ↦ |u x| ^ r * w x) (Ioi 0)) :
    ∫⁻ x in Ioi (0 : ℝ), ‖u x‖ₑ ^ r * ENNReal.ofReal (w x) =
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), |u x| ^ r * w x) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (hw.mono fun _ hx ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx)]
  exact lintegral_congr_ae (hw.mono fun _ _ ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr, ENNReal.ofReal_mul (by positivity)])

private lemma integral_abs_rpow_mul_le_of_sinnamon (hq : 1 < q) (hqp : q < p)
    {h ω f T : ℝ → ℝ} {E : ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hh0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ h t) (hω0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ ω t)
    (hfin_f : IntegrableOn (fun s ↦ |f s| ^ p * ω s) (Ioi 0)) (hE : E < ⊤)
    (hmeas_T : AEMeasurable T (volume.restrict (Ioi 0)))
    (hmain : (∫⁻ t in Ioi (0 : ℝ), ‖T t‖ₑ ^ q * ENNReal.ofReal (h t)) ^ (1 / q) ≤
      ENNReal.ofReal (4 * (q * (p - 1) / (p - q)) ^ ((p - q) / (p * q))) * E ^ ((p - q) / (p * q)) *
        (∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p * ENNReal.ofReal (ω s)) ^ (1 / p)) :
    IntegrableOn (fun t ↦ |T t| ^ q * h t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), |T t| ^ q * h t) ^ (1 / q) ≤
        (4 * (q * (p - 1) / (p - q)) ^ ((p - q) / (p * q))) * E.toReal ^ ((p - q) / (p * q)) *
          (∫ s in Ioi (0 : ℝ), |f s| ^ p * ω s) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans (hq.trans hqp); have hq0 := zero_lt_one.trans hq
  have hpq := sub_pos.mpr hqp; have hrexp := div_pos hpq (mul_pos hp0 hq0)
  have hF_eq := lintegral_enorm_rpow_mul_ofReal_eq' hp0.le hω0 hfin_f
  have hint : IntegrableOn (fun t ↦ |T t| ^ q * h t) (Ioi 0) :=
    ⟨((hmeas_T.norm.pow_const q).mul hh).aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr_ae (g := fun t ↦ ‖T t‖ₑ ^ q * ENNReal.ofReal (h t))
        (hh0.mono fun _ ht ↦ by dsimp only; rw [Real.eNorm_eq_ofReal (mul_nonneg (by positivity)
          ht), ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le])]
      exact lt_top_iff_ne_top.mpr ((ENNReal.rpow_eq_top_iff_of_pos (one_div_pos.mpr hq0)).not.mp
        ((hmain.trans_eq (by rw [hF_eq])).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
          ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hrexp.le hE.ne))
          (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le ENNReal.ofReal_ne_top))).ne)⟩
  refine ⟨hint, ?_⟩
  have hI_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), |T t| ^ q * h t := setIntegral_nonneg_ae measurableSet_Ioi
    ((ae_restrict_iff' measurableSet_Ioi).mp (hh0.mono fun _ ht ↦ by positivity))
  have hF_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), |f s| ^ p * ω s := setIntegral_nonneg_ae measurableSet_Ioi
    ((ae_restrict_iff' measurableSet_Ioi).mp (hω0.mono fun _ hs ↦ mul_nonneg (by positivity) hs))
  have hc_nn : 0 ≤ 4 * (q * (p - 1) / (p - q)) ^ ((p - q) / (p * q)) := by
    have := sub_pos.mpr (hq.trans hqp); positivity
  rw [lintegral_enorm_rpow_mul_ofReal_eq' hq0.le hh0 hint, hF_eq,
    ENNReal.ofReal_rpow_of_nonneg hI_nn (one_div_pos.mpr hq0).le,
    ENNReal.ofReal_rpow_of_nonneg hF_nn (one_div_pos.mpr hp0).le, ← ENNReal.ofReal_toReal hE.ne,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hrexp.le, ← ENNReal.ofReal_mul hc_nn,
    ← ENNReal.ofReal_mul (mul_nonneg hc_nn (Real.rpow_nonneg ENNReal.toReal_nonneg _))] at hmain
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain

/-- Real-valued Bochner Maz'ya–Sinnamon inequality for `hardyOp` (`1 < q < p < ∞`). -/
theorem integral_abs_hardyOp_rpow_mul_le_of_lt (hq : 1 < q) (hqp : q < p) {h ω f : ℝ → ℝ}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hh0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ h t)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) (hω0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ ω t)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hfin_f : IntegrableOn (fun s ↦ |f s| ^ p * ω s) (Ioi 0))
    (hE : hardySinnamonConst p q (fun t ↦ ENNReal.ofReal (h t)) (fun t ↦ ENNReal.ofReal (ω t)) < ⊤)
    (hmeas_H : AEMeasurable (hardyOp f) (volume.restrict (Ioi 0))) :
    IntegrableOn (fun t ↦ |hardyOp f t| ^ q * h t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), |hardyOp f t| ^ q * h t) ^ (1 / q) ≤
        (4 * (q * (p - 1) / (p - q)) ^ ((p - q) / (p * q))) * (hardySinnamonConst p q
          (fun t ↦ ENNReal.ofReal (h t)) (fun t ↦ ENNReal.ofReal (ω t))).toReal ^
            ((p - q) / (p * q)) * (∫ s in Ioi (0 : ℝ), |f s| ^ p * ω s) ^ (1 / p) :=
  integral_abs_rpow_mul_le_of_sinnamon hq hqp hh hh0 hω0 hfin_f hE hmeas_H
    (lintegral_enorm_hardyOp_rpow_mul_le_of_lt hq hqp hh.ennreal_ofReal hω.ennreal_ofReal hf hE
      ((lintegral_enorm_rpow_mul_ofReal_eq' (zero_lt_one.trans (hq.trans hqp)).le hω0 hfin_f).symm ▸
        ENNReal.ofReal_lt_top))
/-- Real-valued Bochner Maz'ya–Sinnamon inequality for `conjHardyOp` (`1 < q < p < ∞`). -/
theorem integral_abs_conjHardyOp_rpow_mul_le_of_lt (hq : 1 < q) (hqp : q < p) {h ω f : ℝ → ℝ}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hh0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ h t)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) (hω0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ ω t)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hfin_f : IntegrableOn (fun s ↦ |f s| ^ p * ω s) (Ioi 0))
    (hE : conjHardySinnamonConst p q (fun t ↦ ENNReal.ofReal (h t))
      (fun t ↦ ENNReal.ofReal (ω t)) < ⊤)
    (hmeas_H : AEMeasurable (conjHardyOp f) (volume.restrict (Ioi 0))) :
    IntegrableOn (fun t ↦ |conjHardyOp f t| ^ q * h t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), |conjHardyOp f t| ^ q * h t) ^ (1 / q) ≤
        (4 * (q * (p - 1) / (p - q)) ^ ((p - q) / (p * q))) * (conjHardySinnamonConst p q
          (fun t ↦ ENNReal.ofReal (h t)) (fun t ↦ ENNReal.ofReal (ω t))).toReal ^
            ((p - q) / (p * q)) * (∫ s in Ioi (0 : ℝ), |f s| ^ p * ω s) ^ (1 / p) :=
  integral_abs_rpow_mul_le_of_sinnamon hq hqp hh hh0 hω0 hfin_f hE hmeas_H
    (lintegral_enorm_conjHardyOp_rpow_mul_le_of_lt hq hqp hh.ennreal_ofReal hω.ennreal_ofReal hf hE
      ((lintegral_enorm_rpow_mul_ofReal_eq' (zero_lt_one.trans (hq.trans hqp)).le hω0 hfin_f).symm ▸
        ENNReal.ofReal_lt_top))
end BochnerSinnamon

/-! ### Section 8: Concrete `p = 4, q = 2` Exponential Witnesses -/

private lemma lintegral_Ioi_exp_neg (t : ℝ) :
    ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-s)) = ENNReal.ofReal (Real.exp (-t)) := by
  have hint : IntegrableOn (fun s ↦ Real.exp (-s)) (Ioi t) := by
    simpa [neg_mul, one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) t
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  simpa [neg_mul, one_mul] using
    congrArg ENNReal.ofReal (integral_exp_mul_Ioi (a := -1) (by norm_num) t)

/-- Concrete witness (`p = 4, q = 2`): for `h(t) = e^(-t)` and `ω(t) = e^(3t)`,
`hardySinnamonConst 4 2 h ω = 1 / 30` (finite and strictly positive). -/
theorem hardySinnamonConst_four_two_exp :
    hardySinnamonConst 4 2 (fun t ↦ ENNReal.ofReal (Real.exp (-t)))
      (fun t ↦ ENNReal.ofReal (Real.exp (3 * t))) = ENNReal.ofReal (1 / 30) := by
  have hσ (s : ℝ) : dualPowerWeightENNReal 4 (fun t ↦ ENNReal.ofReal (Real.exp (3 * t))) s =
      ENNReal.ofReal (Real.exp (-s)) := by
    rw [dualPowerWeightENNReal_def, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  have hU (t : ℝ) (ht : 0 < t) : ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-s)) =
      ENNReal.ofReal (1 - Real.exp (-t)) := by
    rw [ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
    refine (ENNReal.sub_eq_of_eq_add ENNReal.ofReal_ne_top ?_).symm
    rw [show (1 : ℝ) = Real.exp (-0) by simp, ← lintegral_Ioi_exp_neg 0, ← lintegral_Ioi_exp_neg t,
      setLIntegral_congr Ioo_ae_eq_Ioc, ← lintegral_union measurableSet_Ioi
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 t) (h2 : _ ∈ Ioi t) ↦ not_lt.mpr h1.2 h2),
      Ioc_union_Ioi_eq_Ioi ht.le]
  have hrew (t : ℝ) : Real.exp (-t) ^ 2 * (1 - Real.exp (-t)) ^ 2 * Real.exp (-t) =
      Real.exp (-3 * t) - 2 * Real.exp (-4 * t) + Real.exp (-5 * t) := by
    rw [show Real.exp (-3 * t) = Real.exp (-t) ^ 3 by rw [← Real.exp_nat_mul]; congr 1; ring,
      show Real.exp (-4 * t) = Real.exp (-t) ^ 4 by rw [← Real.exp_nat_mul]; congr 1; ring,
      show Real.exp (-5 * t) = Real.exp (-t) ^ 5 by rw [← Real.exp_nat_mul]; congr 1; ring]; ring
  rw [hardySinnamonConst_def]
  trans ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-3 * t) - 2 * Real.exp (-4 * t) + Real.exp (-5 * t))
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp_rw [hσ, lintegral_Ioi_exp_neg, hU t ht]
    have h1 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [show (4 : ℝ) / (4 - 2) = 2 by norm_num, show (4 : ℝ) * (2 - 1) / (4 - 2) = 2 by norm_num,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_nonneg h1 (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.rpow_two, Real.rpow_two, hrew t]
  · have h3 := integrableOn_exp_mul_Ioi (a := -3) (by norm_num) 0
    have h4 := integrableOn_exp_mul_Ioi (a := -4) (by norm_num) 0
    have h5 := integrableOn_exp_mul_Ioi (a := -5) (by norm_num) 0
    have h34 : IntegrableOn (fun t ↦ Real.exp (-3 * t) - 2 * Real.exp (-4 * t)) (Ioi 0) :=
      h3.sub (h4.const_mul 2)
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun t ↦ Real.exp (-3 * t) -
        2 * Real.exp (-4 * t) + Real.exp (-5 * t)) (h34.add h5) (ae_of_all _ fun t ↦ by
        dsimp only; rw [← hrew t]; positivity), integral_add h34 h5,
      integral_sub h3 (h4.const_mul 2), integral_const_mul, integral_exp_mul_Ioi (by norm_num),
      integral_exp_mul_Ioi (by norm_num), integral_exp_mul_Ioi (by norm_num)]; congr 1; norm_num

/-- Concrete dual witness (`p = 4, q = 2`): `hardySinnamonDualConst 4 2 h ω = 1 / 20`. -/
theorem hardySinnamonDualConst_four_two_exp :
    hardySinnamonDualConst 4 2 (fun t ↦ ENNReal.ofReal (Real.exp (-t)))
      (fun t ↦ ENNReal.ofReal (Real.exp (3 * t))) = ENNReal.ofReal (1 / 20) := by
  rw [hardySinnamonDualConst_eq (by norm_num) (by norm_num) (by fun_prop) (by fun_prop),
    hardySinnamonConst_four_two_exp, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num

end MeasureTheory
