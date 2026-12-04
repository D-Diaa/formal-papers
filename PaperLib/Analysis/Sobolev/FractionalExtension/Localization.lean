/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalSobolev.Gagliardo
public import PaperLib.Analysis.Sobolev.GagliardoWsp

import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Whole-Space Bridge, Localization, and Positive-Clearance Zero Extension in $W^{s,2}$

For fractional orders `0 < s < 1` in the Hilbertian exponent `p = 2`, this module establishes:

1. **Whole-space bridge** between `TauCeti.MemWsp 2 s Set.univ` and `PaperLib.RealFracSobolev E s`:
   `TauCeti.RealFracSobolev.gagliardoEnergy_univ_toLp`, `TauCeti.RealFracSobolev.memWsp_univ`,
   `TauCeti.RealFracSobolev.ofMemWspUniv`, `TauCeti.RealFracSobolev.fracSeminormSq_ofMemWspUniv`,
   and `TauCeti.RealFracSobolev.norm_sq_ofMemWspUniv_le`.
2. **Affine-isometry invariance**: `MeasureTheory.gagliardoEnergy_image_affineIsometryEquiv` and
   `MeasureTheory.memWsp_image_affineIsometryEquiv_iff`.
3. **Bounded Lipschitz cutoff multiplication** (`MeasureTheory.exists_memWsp_smul_of_lipschitzOn`)
   and **positive-clearance zero extension**
   (`MeasureTheory.exists_memWsp_indicator_of_compact_subset`) in `W^{s,2}`.

## Main declarations

* `TauCeti.RealFracSobolev.gagliardoEnergy_univ_toLp`, `TauCeti.RealFracSobolev.memWsp_univ`,
  `TauCeti.RealFracSobolev.ofMemWspUniv`, `TauCeti.RealFracSobolev.ofMemWspUniv_def`,
  `TauCeti.RealFracSobolev.ofMemWspUniv_toLp_ae`,
  `TauCeti.RealFracSobolev.fracSeminormSq_ofMemWspUniv`,
  `TauCeti.RealFracSobolev.norm_sq_ofMemWspUniv_le`.
* `MeasureTheory.gagliardoEnergy_image_affineIsometryEquiv`,
  `MeasureTheory.memWsp_image_affineIsometryEquiv_iff`,
  `MeasureTheory.exists_memWsp_smul_of_lipschitzOn`,
  `MeasureTheory.exists_memWsp_indicator_of_compact_subset`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

/-! ### Private `L²` and radial kernel helpers -/

section PrivateHelpers

private theorem lintegral_enorm_sq_eq_ofReal_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal 2) μ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x : α, |f x| ^ 2 ∂μ) := by
  have hp0 : ENNReal.ofReal 2 ≠ 0 := by norm_num
  have hint : Integrable (fun x ↦ |f x| ^ 2) μ := by
    simpa only [ENNReal.toReal_ofReal zero_le_two, Real.rpow_two, Real.norm_eq_abs] using
      hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _)]

private theorem lintegral_enorm_sq_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal 2) μ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
  rw [lintegral_enorm_sq_eq_ofReal_integral hf]
  exact ENNReal.ofReal_ne_top

private theorem integral_abs_sq_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) : 0 ≤ ∫ x : α, |f x| ^ 2 ∂μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

private theorem enorm_add_sq_le (a b : ℝ) :
    ‖a + b‖ₑ ^ (2 : ℝ) ≤ 4 * (‖a‖ₑ ^ (2 : ℝ) + ‖b‖ₑ ^ (2 : ℝ)) := by
  have htri : ‖a + b‖ₑ ≤ 2 * max ‖a‖ₑ ‖b‖ₑ :=
    (eNorm_add_le a b).trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq
      (two_mul _).symm)
  calc ‖a + b‖ₑ ^ (2 : ℝ)
      ≤ (2 * max ‖a‖ₑ ‖b‖ₑ) ^ (2 : ℝ) := ENNReal.rpow_le_rpow htri zero_le_two
    _ = 4 * (max ‖a‖ₑ ‖b‖ₑ) ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]; norm_num
    _ ≤ 4 * (‖a‖ₑ ^ (2 : ℝ) + ‖b‖ₑ ^ (2 : ℝ)) := by
        refine mul_le_mul_right ?_ 4
        rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

private theorem setLIntegral_compl_closedBall_rpow_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    ∫⁻ h in (closedBall (0 : E) R)ᶜ,
      ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume < ⊤ := by
  have hint : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + α)))
      (closedBall (0 : E) R)ᶜ (volume : Measure E) :=
    (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) hR).mpr (by linarith)
  have hlt : ∫⁻ h in (closedBall (0 : E) R)ᶜ,
      ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + α))) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)]
    exact ENNReal.ofReal_lt_top
  refine (lintegral_congr_ae ?_).trans_lt hlt
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with h hh
  have hh0 : 0 < ‖h‖ := hR.trans (by simpa [mem_closedBall_zero_iff] using hh)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hh0]

private theorem setLIntegral_closedBall_rpow_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s R : ℝ} (hs : s < 1) (hR : 0 ≤ R) :
    ∫⁻ h in closedBall (0 : E) R,
      ‖h‖ₑ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * s)) ∂volume < ⊤ := by
  have hexp : -(Module.finrank ℝ E : ℝ) < 2 - ((Module.finrank ℝ E : ℝ) + 2 * s) := by linarith
  have h0 := setLIntegral_closedBall_enorm_sub_rpow (E := E) (mu := volume) hexp hR 0
  have heq : ∫⁻ h in closedBall (0 : E) R,
      ‖h‖ₑ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * s)) ∂volume =
      ∫⁻ h in closedBall (0 : E) R,
        ‖(0 : E) - h‖ₑ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * s)) ∂volume :=
    lintegral_congr fun h ↦ by simp [zero_sub]
  rw [heq, h0]
  exact ENNReal.ofReal_lt_top

end PrivateHelpers

end MeasureTheory

/-! ### 1. Whole-space bridge between `MemWsp 2 s Set.univ` and `RealFracSobolev` -/

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

section WholeSpaceBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Whole-space Gagliardo energy agrees with `RealFracSobolev.gagliardoLIntegral` for every
`v : Lp ℝ 2 volume`. -/
private theorem gagliardoEnergy_univ_eq_gagliardoLIntegral (s : ℝ)
    (v : Lp ℝ 2 (volume : Measure E)) :
    gagliardoEnergy 2 s Set.univ v = gagliardoLIntegral s v := by
  have hv_m : AEMeasurable (v : E → ℝ) volume := (Lp.aestronglyMeasurable v).aemeasurable
  have hv_eq : (v : E → ℝ) =ᵐ[volume] hv_m.mk v := hv_m.ae_eq_mk
  have hlhs : gagliardoEnergy 2 s Set.univ v = gagliardoEnergy 2 s Set.univ (hv_m.mk v) :=
    gagliardoEnergy_congr_ae (by simpa using hv_eq)
  have hrhs : gagliardoLIntegral s v =
      ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫⁻ x : E, ‖hv_m.mk v (x + h) - hv_m.mk v x‖ₑ ^ 2 ∂volume ∂volume := by
    rw [gagliardoLIntegral_def]
    refine lintegral_congr fun h ↦ congrArg _ (lintegral_congr_ae ?_)
    have hshift : (fun x : E ↦ (v : E → ℝ) (x + h)) =ᵐ[volume]
        fun x : E ↦ hv_m.mk v (x + h) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hv_eq
    filter_upwards [hv_eq, hshift] with x hx1 hx2
    rw [hx1]
    exact congrArg (fun a : ℝ ↦ ‖a - hv_m.mk v x‖ₑ ^ 2) hx2
  rw [hlhs, hrhs]
  generalize hu' : hv_m.mk v = u'
  have hu'_m : Measurable u' := hu' ▸ hv_m.measurable_mk
  rw [gagliardoEnergy_def, Measure.restrict_univ]
  have hinner_eq : ∀ x : E,
      ∫⁻ y : E, ‖u' x - u' y‖ₑ ^ (2 : ℝ) /
          ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂volume =
      ∫⁻ h : E, ‖u' (x + h) - u' x‖ₑ ^ (2 : ℝ) /
          ‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂volume := fun x ↦ by
    rw [← lintegral_add_left_eq_self (μ := (volume : Measure E))
      (fun y : E ↦ ‖u' x - u' y‖ₑ ^ (2 : ℝ) /
        ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) x]
    exact lintegral_congr fun h ↦ by simp only [sub_add_cancel_left, eNorm_neg, eNorm_sub_rev]
  simp_rw [hinner_eq]
  have hjoint : Measurable (fun z : E × E ↦
      ‖u' (z.1 + z.2) - u' z.1‖ₑ ^ (2 : ℝ) /
        ‖z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) :=
    ((((hu'_m.comp (measurable_fst.add measurable_snd)).sub
      (hu'_m.comp measurable_fst)).eNorm).pow_const (2 : ℝ)).div
      ((measurable_snd.eNorm).pow_const _)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  refine lintegral_congr fun h ↦ ?_
  have hm_x : Measurable (fun x : E ↦ ‖u' (x + h) - u' x‖ₑ ^ 2) :=
    (((hu'_m.comp (measurable_id.add measurable_const)).sub hu'_m).eNorm).pow_const 2
  rw [← lintegral_const_mul _ hm_x]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.rpow_two, div_eq_mul_inv, mul_comm, ← ENNReal.rpow_neg]

/-- Fourier--Gagliardo identity connecting `TauCeti.gagliardoEnergy 2 s Set.univ` of
`u : RealFracSobolev E s` to `u.fracSeminormSq` when `[Nontrivial E]` and `0 < s < 1`. -/
theorem gagliardoEnergy_univ_toLp [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : RealFracSobolev E s) :
    gagliardoEnergy 2 s Set.univ u.toLp =
      gagliardoConst E s * ENNReal.ofReal u.fracSeminormSq := by
  rw [gagliardoEnergy_univ_eq_gagliardoLIntegral, gagliardoLIntegral_eq_mul_fracSeminormSq hs0 hs1]

/-- Every element of `RealFracSobolev E s` (`[Nontrivial E]`, `0 < s < 1`) belongs to
`TauCeti.MemWsp 2 s Set.univ`. -/
theorem memWsp_univ [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : RealFracSobolev E s) :
    MemWsp 2 s Set.univ u.toLp := by
  rw [memWsp_iff, Measure.restrict_univ, ENNReal.ofReal_ofNat,
    gagliardoEnergy_univ_toLp hs0 hs1]
  exact ⟨Lp.memLp u.toLp, ENNReal.mul_ne_top (gagliardoConst_ne_top hs0 hs1) ENNReal.ofReal_ne_top⟩

private theorem memSobolev_of_memWsp_univ [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {w : E → ℝ} (hw : MemWsp 2 s Set.univ w) :
    let hw_lp : MemLp w 2 (volume : Measure E) := by
      simpa only [Measure.restrict_univ, ENNReal.ofReal_ofNat] using hw.memLp
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hw_lp.toLp w))) := by
  intro hw_lp
  set v : Lp ℝ 2 (volume : Measure E) := hw_lp.toLp w
  rw [memSobolev_iff_memLp_rpow_smul_fourier hs0.le]
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp v)
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hs0.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  have hgag_eq : gagliardoLIntegral s v = gagliardoEnergy 2 s Set.univ w := by
    rw [← gagliardoEnergy_univ_eq_gagliardoLIntegral]
    exact gagliardoEnergy_congr_ae (by simpa using hw_lp.coeFn_toLp)
  have hfour_lt :
      (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) < ⊤ := by
    have hmul : gagliardoConst E s *
        (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) ≠ ⊤ := by
      rw [← gagliardoLIntegral_eq_mul_fourier hs0 hs1 v, hgag_eq]
      exact hw.gagliardoEnergy_ne_top
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    exact hmul (by rw [hge, ENNReal.mul_top (gagliardoConst_pos (E := E) s).ne'])
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  have hpt : ∀ ξ : E, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
      ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
  simp_rw [hpt]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfour_lt.ne

/-- Construct an element of `RealFracSobolev E s` (`[Nontrivial E]`, `0 < s < 1`) from any whole-
space Gagliardo function `w` satisfying `TauCeti.MemWsp 2 s Set.univ w`. -/
def ofMemWspUniv [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {w : E → ℝ}
    (hw : MemWsp 2 s Set.univ w) : RealFracSobolev E s :=
  let hw_lp : MemLp w 2 (volume : Measure E) := by
    simpa only [Measure.restrict_univ, ENNReal.ofReal_ofNat] using hw.memLp
  ⟨hw_lp.toLp w, memSobolev_of_memWsp_univ hs0 hs1 hw⟩

/-- Definitional characterization of the `L²` carrier of `RealFracSobolev.ofMemWspUniv`. -/
theorem ofMemWspUniv_def [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {w : E → ℝ}
    (hw : MemWsp 2 s Set.univ w) :
    (ofMemWspUniv hs0 hs1 hw).toLp =
      (show MemLp w 2 (volume : Measure E) by
        simpa only [Measure.restrict_univ, ENNReal.ofReal_ofNat] using hw.memLp).toLp w := by
  rfl

/-- `(ofMemWspUniv hs0 hs1 hw).toLp` agrees almost everywhere with `w` on `E`. -/
theorem ofMemWspUniv_toLp_ae [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {w : E → ℝ}
    (hw : MemWsp 2 s Set.univ w) :
    ((ofMemWspUniv hs0 hs1 hw).toLp : E → ℝ) =ᵐ[volume] w := by
  rw [ofMemWspUniv_def]
  exact MemLp.coeFn_toLp _

/-- Exact homogeneous seminorm identity for `RealFracSobolev.ofMemWspUniv`. -/
theorem fracSeminormSq_ofMemWspUniv [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {w : E → ℝ} (hw : MemWsp 2 s Set.univ w) :
    (ofMemWspUniv hs0 hs1 hw).fracSeminormSq =
      ((gagliardoConst E s).toReal)⁻¹ * (gagliardoEnergy 2 s Set.univ w).toReal := by
  set U := ofMemWspUniv hs0 hs1 hw
  have hgag : gagliardoEnergy 2 s Set.univ w =
      gagliardoConst E s * ENNReal.ofReal U.fracSeminormSq := by
    rw [← gagliardoEnergy_univ_toLp hs0 hs1 U]
    exact gagliardoEnergy_congr_ae (by simpa using (ofMemWspUniv_toLp_ae hs0 hs1 hw).symm)
  have hc_pos : 0 < (gagliardoConst E s).toReal :=
    ENNReal.toReal_pos (gagliardoConst_pos (E := E) s).ne' (gagliardoConst_ne_top hs0 hs1)
  have hreal := congrArg ENNReal.toReal hgag
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal U.fracSeminormSq_nonneg] at hreal
  field_simp [hc_pos.ne']
  linarith

/-- Quantitative squared-norm bound for `RealFracSobolev.ofMemWspUniv`:
`‖ofMemWspUniv hs0 hs1 hw‖ ^ 2 ≤ max 1 ((gagliardoConst E s).toReal)⁻¹ *
  (∫ x, |w x| ^ 2 + (gagliardoEnergy 2 s Set.univ w).toReal)`. -/
theorem norm_sq_ofMemWspUniv_le [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {w : E → ℝ} (hw : MemWsp 2 s Set.univ w) :
    ‖ofMemWspUniv hs0 hs1 hw‖ ^ 2 ≤
      max 1 ((gagliardoConst E s).toReal)⁻¹ *
        (∫ x : E, |w x| ^ 2 ∂volume + (gagliardoEnergy 2 s Set.univ w).toReal) := by
  set U := ofMemWspUniv hs0 hs1 hw
  have hlp_sq : ‖U.toLp‖ ^ 2 = ∫ x : E, |w x| ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((ofMemWspUniv_toLp_ae hs0 hs1 hw).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs]
  rw [norm_sq_eq, fracSeminormSq_ofMemWspUniv hs0 hs1 hw, hlp_sq]
  set c : ℝ := ((gagliardoConst E s).toReal)⁻¹
  have h1 : 1 ≤ max 1 c := le_max_left 1 c
  have h2 : c ≤ max 1 c := le_max_right 1 c
  have hint_nn : 0 ≤ ∫ x : E, |w x| ^ 2 ∂volume := integral_nonneg fun _ ↦ sq_nonneg _
  have hgag_nn : 0 ≤ (gagliardoEnergy 2 s Set.univ w).toReal := ENNReal.toReal_nonneg
  nlinarith

end WholeSpaceBridge

end TauCeti.RealFracSobolev

namespace MeasureTheory

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

/-! ### 2. Affine-isometry invariance, cutoff multiplication, and zero extension -/

section CutoffAndZeroExtension

private theorem measurePreserving_restrict_affineIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ᵃⁱ[ℝ] E₂) (Ω : Set E₁) :
    MeasurePreserving e (volume.restrict Ω) (volume.restrict (e '' Ω)) := by
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨hemb.measurable, ?_⟩
  have hmap := hemb.restrict_map (volume : Measure E₁) (e '' Ω)
  rw [preimage_image_eq Ω e.injective, e.measurePreserving.map_eq] at hmap
  exact hmap.symm

/-- `TauCeti.gagliardoEnergy` is invariant under pushing the domain and pulling back the function
along an affine isometry equivalence between finite-dimensional real inner product spaces. -/
theorem gagliardoEnergy_image_affineIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ᵃⁱ[ℝ] E₂) (p s : ℝ) (Ω : Set E₁) (u : E₁ → ℝ) :
    gagliardoEnergy p s (e '' Ω) (u ∘ e.symm) = gagliardoEnergy p s Ω u := by
  have hdim : Module.finrank ℝ E₂ = Module.finrank ℝ E₁ :=
    LinearEquiv.finrank_eq (e.linear.symm : E₂ ≃ₗ[ℝ] E₁)
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmp_res := measurePreserving_restrict_affineIsometryEquiv e Ω
  rw [gagliardoEnergy_def, gagliardoEnergy_def, hdim, ← hmp_res.lintegral_comp_emb hemb]
  refine lintegral_congr fun x ↦ ?_
  rw [← hmp_res.lintegral_comp_emb hemb]
  refine lintegral_congr fun y ↦ ?_
  have hdist : ‖e x - e y‖ₑ = ‖x - y‖ₑ := by
    rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, e.isometry.edist_eq]
  simp only [Function.comp_apply, AffineIsometryEquiv.symm_apply_apply, hdist]

/-- `TauCeti.MemWsp` is invariant under pushing the domain and pulling back the function along an
affine isometry equivalence between finite-dimensional real inner product spaces. -/
theorem memWsp_image_affineIsometryEquiv_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ᵃⁱ[ℝ] E₂) (p s : ℝ) (Ω : Set E₁) (u : E₁ → ℝ) :
    MemWsp p s (e '' Ω) (u ∘ e.symm) ↔ MemWsp p s Ω u := by
  have hmp_res := measurePreserving_restrict_affineIsometryEquiv e Ω
  rw [memWsp_iff, memWsp_iff, gagliardoEnergy_image_affineIsometryEquiv]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def] using h.comp_measurePreserving hmp_res
  · have himg : e.symm '' (e '' Ω) = Ω := by
      ext x
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hx⟩ ↦ by simpa [← hx] using hz,
        fun hx ↦ ⟨e x, mem_image_of_mem e hx, e.symm_apply_apply x⟩⟩
    have hmp_symm := measurePreserving_restrict_affineIsometryEquiv e.symm (e '' Ω)
    rw [himg] at hmp_symm
    exact h.comp_measurePreserving hmp_symm

private theorem memLp_and_setIntegral_smul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : MeasurableSet Ω) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    {ψ u : E → ℝ} (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hψK : ∀ x ∈ Ω, ∀ y ∈ Ω, |ψ x - ψ y| ≤ K * ‖x - y‖)
    (hu : MemLp u (ENNReal.ofReal 2) (volume.restrict Ω)) :
    MemLp (ψ • u) (ENNReal.ofReal 2) (volume.restrict Ω) ∧
      ∫ x in Ω, |(ψ • u) x| ^ 2 ∂volume ≤ M ^ 2 * ∫ x in Ω, |u x| ^ 2 ∂volume := by
  have hψ_cont : ContinuousOn ψ Ω := by
    refine Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ⟨ε / (K + 1), by positivity,
      fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq]
    calc |ψ y - ψ x| ≤ K * dist y x := by simpa [dist_eq_norm] using hψK y hy x hx
      _ ≤ (K + 1) * dist y x := by gcongr; linarith
      _ < (K + 1) * (ε / (K + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict Ω) :=
    hψ_cont.aestronglyMeasurable hΩ
  have hsmul_lp : MemLp (ψ • u) (ENNReal.ofReal 2) (volume.restrict Ω) := by
    refine (hu.const_mul M).mono (hψ_meas.smul hu.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    change |ψ x * u x| ≤ |M * u x|
    rw [abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hψM x hx) (abs_nonneg _)
  refine ⟨hsmul_lp, ?_⟩
  have hint_u : Integrable (fun x ↦ |u x| ^ 2) (volume.restrict Ω) := by
    simpa only [ENNReal.toReal_ofReal zero_le_two, Real.rpow_two, Real.norm_eq_abs] using
      hu.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
  have hint_smul : Integrable (fun x ↦ |(ψ • u) x| ^ 2) (volume.restrict Ω) := by
    simpa only [ENNReal.toReal_ofReal zero_le_two, Real.rpow_two, Real.norm_eq_abs] using
      hsmul_lp.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
  rw [← integral_const_mul]
  refine setIntegral_mono_on hint_smul (hint_u.const_mul _) hΩ fun x hx ↦ ?_
  change |ψ x * u x| ^ 2 ≤ M ^ 2 * |u x| ^ 2
  rw [abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hψM x hx) 2) (sq_nonneg _)

private theorem gagliardoEnergy_smul_le_of_kernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s M : ℝ} {Ω : Set E} (hΩ : MeasurableSet Ω) {ψ u : E → ℝ}
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hu_m : AEMeasurable u (volume.restrict Ω))
    {Φ : E → ℝ≥0∞} (hΦ_meas : Measurable Φ)
    (hpt_Φ : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ≤ Φ (x - y)) :
    gagliardoEnergy 2 s Ω (ψ • u) ≤
      ENNReal.ofReal (4 * M ^ 2) * gagliardoEnergy 2 s Ω u +
        4 * (∫⁻ h : E, Φ h ∂volume) * ∫⁻ y in Ω, ‖u y‖ₑ ^ (2 : ℝ) ∂volume := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set u' : E → ℝ := hu_m.mk u
  have hu'_m : Measurable u' := hu_m.measurable_mk
  have hu_eq : u =ᵐ[volume.restrict Ω] u' := hu_m.ae_eq_mk
  have hsmul_eq : ψ • u =ᵐ[volume.restrict Ω] ψ • u' :=
    hu_eq.mono fun x hx ↦ congrArg (ψ x * ·) hx
  rw [gagliardoEnergy_congr_ae hsmul_eq, gagliardoEnergy_congr_ae hu_eq]
  have hl2_eq : ∫⁻ y in Ω, ‖u y‖ₑ ^ (2 : ℝ) ∂volume =
      ∫⁻ y in Ω, ‖u' y‖ₑ ^ (2 : ℝ) ∂volume :=
    lintegral_congr_ae (hu_eq.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hl2_eq, gagliardoEnergy_def, gagliardoEnergy_def]
  have hF1_m : Measurable (fun z : E × E ↦
      ENNReal.ofReal (4 * M ^ 2) *
        (‖u' z.1 - u' z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ (N + 2 * s))) :=
    measurable_const.mul (((((hu'_m.comp measurable_fst).sub
      (hu'_m.comp measurable_snd)).eNorm).pow_const (2 : ℝ)).div
      ((measurable_fst.sub measurable_snd).eNorm.pow_const _))
  have hF2_m : Measurable (fun z : E × E ↦ 4 * (‖u' z.2‖ₑ ^ (2 : ℝ) * Φ (z.1 - z.2))) :=
    measurable_const.mul ((((hu'_m.comp measurable_snd).eNorm).pow_const (2 : ℝ)).mul
      (hΦ_meas.comp (measurable_fst.sub measurable_snd)))
  have hpt : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖(ψ • u') x - (ψ • u') y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ≤
        ENNReal.ofReal (4 * M ^ 2) *
          (‖u' x - u' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s)) +
        4 * (‖u' y‖ₑ ^ (2 : ℝ) * Φ (x - y)) := fun x hx y hy ↦ by
    have hdecomp : (ψ • u') x - (ψ • u') y = ψ x * (u' x - u' y) + u' y * (ψ x - ψ y) := by
      change ψ x * u' x - ψ y * u' y = _; ring
    have hnum : ‖(ψ • u') x - (ψ • u') y‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (4 * M ^ 2) * ‖u' x - u' y‖ₑ ^ (2 : ℝ) +
          4 * (‖u' y‖ₑ ^ (2 : ℝ) * ‖ψ x - ψ y‖ₑ ^ (2 : ℝ)) := by
      rw [hdecomp]
      refine (enorm_add_sq_le _ _).trans ?_
      rw [mul_add, eNorm_mul, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← mul_assoc]
      gcongr
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hψM x hx) 2)
          (by positivity))
    refine (ENNReal.div_le_div_right hnum _).trans ?_
    rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    gcongr
    exact hpt_Φ x hx y hy
  have hstep1 :
      ∫⁻ x in Ω, ∫⁻ y in Ω,
        ‖(ψ • u') x - (ψ • u') y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume ∂volume ≤
      (∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal (4 * M ^ 2) *
        (‖u' x - u' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s)) ∂volume ∂volume) +
      (∫⁻ x in Ω, ∫⁻ y in Ω,
        4 * (‖u' y‖ₑ ^ (2 : ℝ) * Φ (x - y)) ∂volume ∂volume) := by
    refine (setLIntegral_mono' hΩ fun x hx ↦
      setLIntegral_mono' hΩ fun y hy ↦ hpt x hx y hy).trans_eq ?_
    have hinner_add : ∀ x : E,
        ∫⁻ y in Ω, (ENNReal.ofReal (4 * M ^ 2) *
            (‖u' x - u' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s)) +
          4 * (‖u' y‖ₑ ^ (2 : ℝ) * Φ (x - y))) ∂volume =
        (∫⁻ y in Ω, ENNReal.ofReal (4 * M ^ 2) *
          (‖u' x - u' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s)) ∂volume) +
        (∫⁻ y in Ω, 4 * (‖u' y‖ₑ ^ (2 : ℝ) * Φ (x - y)) ∂volume) := fun x ↦
      lintegral_add_left (hF1_m.comp measurable_prodMk_left) _
    simp_rw [hinner_add]
    exact lintegral_add_left (hF1_m.lintegral_prod_right' (ν := volume.restrict Ω)) _
  have hterm1 :
      ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal (4 * M ^ 2) *
        (‖u' x - u' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s)) ∂volume ∂volume =
      ENNReal.ofReal (4 * M ^ 2) *
        ∫⁻ x in Ω, ∫⁻ y in Ω,
          ‖u' x - u' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume ∂volume := by
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hterm2 :
      ∫⁻ x in Ω, ∫⁻ y in Ω, 4 * (‖u' y‖ₑ ^ (2 : ℝ) * Φ (x - y)) ∂volume ∂volume ≤
      4 * (∫⁻ h : E, Φ h ∂volume) * ∫⁻ y in Ω, ‖u' y‖ₑ ^ (2 : ℝ) ∂volume := by
    calc ∫⁻ x in Ω, ∫⁻ y in Ω, 4 * (‖u' y‖ₑ ^ (2 : ℝ) * Φ (x - y)) ∂volume ∂volume
        ≤ ∫⁻ x : E, ∫⁻ y in Ω, 4 * (‖u' y‖ₑ ^ (2 : ℝ) * Φ (x - y)) ∂volume ∂volume :=
          setLIntegral_le_lintegral Ω _
      _ = ∫⁻ y in Ω, ∫⁻ x : E, 4 * (‖u' y‖ₑ ^ (2 : ℝ) * Φ (x - y)) ∂volume ∂volume :=
          lintegral_lintegral_swap hF2_m.aemeasurable
      _ = ∫⁻ y in Ω, (4 * (∫⁻ h : E, Φ h ∂volume)) * ‖u' y‖ₑ ^ (2 : ℝ) ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          have hm_sub : Measurable (fun x : E ↦ Φ (x - y)) :=
            hΦ_meas.comp (measurable_id.sub measurable_const)
          have hmul_eq : (fun x : E ↦ 4 * (‖u' y‖ₑ ^ (2 : ℝ) * Φ (x - y))) =
              fun x ↦ (4 * ‖u' y‖ₑ ^ (2 : ℝ)) * Φ (x - y) :=
            funext fun _ ↦ (mul_assoc _ _ _).symm
          rw [hmul_eq, lintegral_const_mul _ hm_sub, lintegral_sub_right_eq_self Φ y]
          ring
      _ = 4 * (∫⁻ h : E, Φ h ∂volume) * ∫⁻ y in Ω, ‖u' y‖ₑ ^ (2 : ℝ) ∂volume :=
          lintegral_const_mul _ (hu'_m.eNorm.pow_const _)
  exact hstep1.trans (hterm1 ▸ add_le_add le_rfl hterm2)

/-- **Bounded Lipschitz cutoff multiplication in `W^{s,2}(Ω)`.**
If `0 < s < 1`, `Ω ⊆ E` is measurable, and `ψ : E → ℝ` is bounded by `M ≥ 0` and `K`-Lipschitz
(`K ≥ 0`) on `Ω`, then there exists `C > 0` (independent of `Ω` and `u`) such that for every
`u` satisfying `MemWsp 2 s Ω u`, `ψ • u` satisfies `MemWsp 2 s Ω (ψ • u)` with quantitative
`L²(Ω)` and Gagliardo-energy bound. -/
theorem exists_memWsp_smul_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s M K : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set E}, MeasurableSet Ω → ∀ {ψ u : E → ℝ},
      (∀ x ∈ Ω, |ψ x| ≤ M) → (∀ x ∈ Ω, ∀ y ∈ Ω, |ψ x - ψ y| ≤ K * ‖x - y‖) →
      MemWsp 2 s Ω u →
      MemWsp 2 s Ω (ψ • u) ∧
        ∫ x in Ω, |(ψ • u) x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (ψ • u)).toReal ≤
          C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨M ^ 2 + 1, by positivity, fun {Ω} hΩ {ψ u} hψM hψK hu ↦ ?_⟩
    obtain ⟨hsmul_lp, hl2_le⟩ := memLp_and_setIntegral_smul_le hΩ hM hK hψM hψK hu.memLp
    have hgag0 : ∀ f : E → ℝ, gagliardoEnergy 2 s Ω f = 0 := fun f ↦ by
      have hf : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
      rw [hf, gagliardoEnergy_const zero_lt_two]
    refine ⟨(memWsp_iff _ _ _ _).mpr ⟨hsmul_lp, by rw [hgag0]; exact ENNReal.zero_ne_top⟩, ?_⟩
    rw [hgag0, hgag0, ENNReal.toReal_zero, add_zero, add_zero]
    nlinarith [integral_abs_sq_nonneg (volume.restrict Ω) u]
  · set N : ℝ := (Module.finrank ℝ E : ℝ)
    set Φ : E → ℝ≥0∞ := fun h ↦
      if ‖h‖ ≤ 1 then ENNReal.ofReal (K ^ 2) * ‖h‖ₑ ^ (2 - (N + 2 * s))
      else ENNReal.ofReal (4 * M ^ 2) * ‖h‖ₑ ^ (-(N + 2 * s))
    have hΦ_meas : Measurable Φ := by
      refine Measurable.ite (measurableSet_le measurable_norm measurable_const) ?_ ?_
      · exact measurable_const.mul (measurable_id.eNorm.pow_const _)
      · exact measurable_const.mul (measurable_id.eNorm.pow_const _)
    have hI_near : ∫⁻ h in closedBall (0 : E) 1, Φ h ∂volume < ⊤ := by
      have heq : ∫⁻ h in closedBall (0 : E) 1, Φ h ∂volume =
          ENNReal.ofReal (K ^ 2) *
            ∫⁻ h in closedBall (0 : E) 1, ‖h‖ₑ ^ (2 - (N + 2 * s)) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun isClosed_closedBall.measurableSet fun h hh ↦ ?_
        have hh1 : ‖h‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hh
        simp only [Φ, hh1, ↓reduceIte]
      rw [heq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (setLIntegral_closedBall_rpow_lt_top hs1 zero_le_one)
    have hI_far : ∫⁻ h in (closedBall (0 : E) 1)ᶜ, Φ h ∂volume < ⊤ := by
      have heq : ∫⁻ h in (closedBall (0 : E) 1)ᶜ, Φ h ∂volume =
          ENNReal.ofReal (4 * M ^ 2) *
            ∫⁻ h in (closedBall (0 : E) 1)ᶜ, ‖h‖ₑ ^ (-(N + 2 * s)) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun h hh ↦ ?_
        have hh1 : ¬ ‖h‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hh
        simp only [Φ, hh1, ↓reduceIte]
      rw [heq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (setLIntegral_compl_closedBall_rpow_lt_top (by positivity : 0 < 2 * s) zero_lt_one)
    have hI_Φ_lt : ∫⁻ h : E, Φ h ∂volume < ⊤ := by
      rw [← lintegral_add_compl Φ (isClosed_closedBall (x := (0 : E)) (ε := 1)).measurableSet]
      exact ENNReal.add_lt_top.mpr ⟨hI_near, hI_far⟩
    set I_Φ : ℝ := (∫⁻ h : E, Φ h ∂volume).toReal
    set C : ℝ := M ^ 2 + 4 * M ^ 2 + 4 * I_Φ + 1
    refine ⟨C, by positivity, fun {Ω} hΩ {ψ u} hψM hψK hu ↦ ?_⟩
    obtain ⟨hsmul_lp, hl2_le⟩ := memLp_and_setIntegral_smul_le hΩ hM hK hψM hψK hu.memLp
    have hpt_Φ : ∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ≤ Φ (x - y) := fun x hx y hy ↦ by
      by_cases hxy : x = y
      · subst hxy; simp [ENNReal.zero_rpow_of_pos zero_lt_two]
      · have hene : ‖x - y‖ₑ ≠ 0 := eNorm_ne_zero.mpr (sub_ne_zero.mpr hxy)
        by_cases hle1 : ‖x - y‖ ≤ 1
        · simp only [Φ, hle1, ↓reduceIte]
          have hlip : ‖ψ x - ψ y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (K ^ 2) * ‖x - y‖ₑ ^ (2 : ℝ) := by
            rw [ENNReal.rpow_two, ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ofReal_norm,
              ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
              ← ENNReal.ofReal_mul (sq_nonneg K)]
            exact ENNReal.ofReal_le_ofReal (by
              calc |ψ x - ψ y| ^ 2 ≤ (K * ‖x - y‖) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) (hψK x hx y hy) 2
                _ = K ^ 2 * ‖x - y‖ ^ 2 := by ring)
          refine (ENNReal.div_le_div_right hlip _).trans_eq ?_
          rw [div_eq_mul_inv, mul_assoc, ← ENNReal.rpow_neg,
            ← ENNReal.rpow_add _ _ hene eNorm_ne_top, ← sub_eq_add_neg]
        · simp only [Φ, hle1, ↓reduceIte]
          have hbdd : ‖ψ x - ψ y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (4 * M ^ 2) := by
            rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : |ψ x - ψ y| ≤ 2 * M :=
              (abs_sub _ _).trans ((add_le_add (hψM x hx) (hψM y hy)).trans_eq (two_mul M).symm)
            calc |ψ x - ψ y| ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ = 4 * M ^ 2 := by ring
          refine (ENNReal.div_le_div_right hbdd _).trans_eq ?_
          rw [div_eq_mul_inv, ← ENNReal.rpow_neg]
    have hgag_le := gagliardoEnergy_smul_le_of_kernel hΩ hψM
      hu.memLp.aestronglyMeasurable.aemeasurable hΦ_meas hpt_Φ
    have hrhs_ne_top :
        ENNReal.ofReal (4 * M ^ 2) * gagliardoEnergy 2 s Ω u +
          4 * (∫⁻ h : E, Φ h ∂volume) * ∫⁻ y in Ω, ‖u y‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        hu.gagliardoEnergy_ne_top, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hI_Φ_lt.ne)
          (lintegral_enorm_sq_ne_top hu.memLp)⟩
    refine ⟨(memWsp_iff _ _ _ _).mpr
      ⟨hsmul_lp, ne_top_of_le_ne_top hrhs_ne_top hgag_le⟩, ?_⟩
    have hgag_real : (gagliardoEnergy 2 s Ω (ψ • u)).toReal ≤
        4 * M ^ 2 * (gagliardoEnergy 2 s Ω u).toReal +
          4 * I_Φ * ∫ y in Ω, |u y| ^ 2 ∂volume := by
      have h := ENNReal.toReal_mono hrhs_ne_top hgag_le
      rw [lintegral_enorm_sq_eq_ofReal_integral hu.memLp,
        ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.gagliardoEnergy_ne_top)
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hI_Φ_lt.ne) ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (integral_abs_sq_nonneg _ _)] at h
      exact h
    nlinarith [integral_abs_sq_nonneg (volume.restrict Ω) u,
      (ENNReal.toReal_nonneg : 0 ≤ (gagliardoEnergy 2 s Ω u).toReal),
      (ENNReal.toReal_nonneg : 0 ≤ I_Φ), sq_nonneg M]

/-- Positive metric clearance between a compact set `S` and the complement of an open superset
`U`. -/
private theorem exists_pos_clearance_of_compact_subset_open {E : Type*} [NormedAddCommGroup E]
    {S U : Set E} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∉ U, δ ≤ ‖x - y‖ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · choose r hr_pos hr_sub using fun z : S ↦ Metric.isOpen_iff.mp hU z.1 (hSU z.2)
    have hcov : S ⊆ ⋃ z : S, ball z.1 (r z / 2) := fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
    obtain ⟨t, ht_cov⟩ := hS.elim_finite_subcover (fun z : S ↦ ball z.1 (r z / 2))
      (fun _ ↦ isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hS_ne
      obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (ht_cov hx₀)
      exact ⟨z, hz⟩
    set δ : ℝ := t.inf' ht_ne (fun z ↦ r z / 2)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ half_pos (hr_pos z)
    refine ⟨δ, hδ_pos, fun x hx y hyU ↦ ?_⟩
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hx)
    have hy_not_ball : y ∉ ball z.1 (r z) := fun hyb ↦ hyU (hr_sub z hyb)
    have hyz : r z ≤ dist y z.1 := not_lt.mp (by simpa [mem_ball] using hy_not_ball)
    have hxz' : dist x z.1 < r z / 2 := mem_ball.mp hxz
    have htri : dist y z.1 ≤ dist y x + dist x z.1 := dist_triangle y x z.1
    have hδ_le : δ ≤ r z / 2 := Finset.inf'_le (fun z ↦ r z / 2) hzt
    rw [← dist_eq_norm, dist_comm]
    linarith

private theorem gagliardoEnergy_indicator_le_of_clearance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s δ : ℝ} (hδ_pos : 0 < δ) {A B S Ω' : Set E} (hA_meas : MeasurableSet A)
    (hB_meas : MeasurableSet B)
    (hS_meas : MeasurableSet S) (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = Ω')
    (hclr : ∀ x ∈ S, ∀ y ∈ B, δ ≤ ‖x - y‖) {w : E → ℝ}
    (hw0 : ∀ x ∈ A, x ∉ S → w x = 0) (hw_m : AEMeasurable w (volume.restrict A)) :
    let K_far : E → ℝ≥0∞ :=
      (closedBall (0 : E) (δ / 2))ᶜ.indicator
        (fun h ↦ ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))
    gagliardoEnergy 2 s Ω' (A.indicator w) ≤
      gagliardoEnergy 2 s A w +
        2 * (∫⁻ h : E, K_far h ∂volume) * ∫⁻ x in A, ‖w x‖ₑ ^ (2 : ℝ) ∂volume := by
  dsimp only
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set K_far : E → ℝ≥0∞ :=
    (closedBall (0 : E) (δ / 2))ᶜ.indicator (fun h ↦ ‖h‖ₑ ^ (-(N + 2 * s)))
  have hK_meas : Measurable K_far :=
    (measurable_id.eNorm.pow_const _).indicator isClosed_closedBall.measurableSet.compl
  set w' : E → ℝ := S.indicator (hw_m.mk w)
  have hw'_m : Measurable w' := hw_m.measurable_mk.indicator hS_meas
  have hw_eq : w =ᵐ[volume.restrict A] w' := by
    filter_upwards [hw_m.ae_eq_mk, ae_restrict_mem hA_meas] with x hx hxA
    by_cases hxS : x ∈ S
    · rw [show w' x = hw_m.mk w x from indicator_of_mem hxS _]; exact hx
    · rw [show w' x = 0 from indicator_of_notMem hxS _]; exact hw0 x hxA hxS
  have hv_eq : A.indicator w =ᵐ[volume.restrict Ω'] A.indicator w' :=
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hA_meas).mp hw_eq)
  set v' : E → ℝ := A.indicator w'
  have hv'_m : Measurable v' := hw'_m.indicator hA_meas
  have hcross_pt : ∀ x ∈ A, ∀ y ∈ B,
      ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ≤
        ‖w' x‖ₑ ^ (2 : ℝ) * K_far (y - x) := fun x hxA y hyB ↦ by
    rw [show v' x = w' x from indicator_of_mem hxA w',
      show v' y = 0 from indicator_of_notMem (Disjoint.notMem_of_mem_right hAB_disj hyB) w',
      sub_zero]
    by_cases hxS : x ∈ S
    · have hdist : δ ≤ ‖x - y‖ := hclr x hxS y hyB
      have hgt : δ / 2 < ‖y - x‖ := by rw [norm_sub_rev]; linarith
      have hmem_c : y - x ∈ (closedBall (0 : E) (δ / 2))ᶜ := by
        simpa only [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hgt
      rw [show K_far (y - x) = ‖y - x‖ₑ ^ (-(N + 2 * s)) from indicator_of_mem hmem_c _,
        eNorm_sub_rev x y, div_eq_mul_inv, ← ENNReal.rpow_neg]
    · rw [show w' x = 0 from indicator_of_notMem hxS _]
      simp [ENNReal.zero_rpow_of_pos zero_lt_two]
  have hcross_AB :
      ∫⁻ x in A, ∫⁻ y in B,
        ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume ∂volume ≤
      (∫⁻ h : E, K_far h ∂volume) * ∫⁻ x in A, ‖w' x‖ₑ ^ (2 : ℝ) ∂volume := by
    calc ∫⁻ x in A, ∫⁻ y in B,
          ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume ∂volume
        ≤ ∫⁻ x in A, ∫⁻ y in B, ‖w' x‖ₑ ^ (2 : ℝ) * K_far (y - x) ∂volume ∂volume :=
          setLIntegral_mono' hA_meas fun x hxA ↦
            setLIntegral_mono' hB_meas fun y hyB ↦ hcross_pt x hxA y hyB
      _ ≤ ∫⁻ x in A, ∫⁻ y : E, ‖w' x‖ₑ ^ (2 : ℝ) * K_far (y - x) ∂volume ∂volume :=
          lintegral_mono fun _ ↦ setLIntegral_le_lintegral B _
      _ = ∫⁻ x in A, (∫⁻ h : E, K_far h ∂volume) * ‖w' x‖ₑ ^ (2 : ℝ) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          have hm_sub : Measurable (fun y : E ↦ K_far (y - x)) :=
            hK_meas.comp (measurable_id.sub measurable_const)
          rw [lintegral_const_mul (‖w' x‖ₑ ^ (2 : ℝ)) hm_sub,
            lintegral_sub_right_eq_self K_far x, mul_comm]
      _ = (∫⁻ h : E, K_far h ∂volume) * ∫⁻ x in A, ‖w' x‖ₑ ^ (2 : ℝ) ∂volume :=
          lintegral_const_mul _ (hw'_m.eNorm.pow_const _)
  have hcross_BA :
      ∫⁻ x in B, ∫⁻ y in A,
        ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume ∂volume ≤
      (∫⁻ h : E, K_far h ∂volume) * ∫⁻ x in A, ‖w' x‖ₑ ^ (2 : ℝ) ∂volume := by
    have hjoint : Measurable (fun z : E × E ↦
        ‖v' z.1 - v' z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ (N + 2 * s)) :=
      ((((hv'_m.comp measurable_fst).sub
        (hv'_m.comp measurable_snd)).eNorm).pow_const (2 : ℝ)).div
        ((measurable_fst.sub measurable_snd).eNorm.pow_const _)
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    refine (lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_).trans_le hcross_AB
    rw [eNorm_sub_rev (v' x) (v' y), eNorm_sub_rev x y]
  have hBB_zero :
      ∫⁻ x in B, ∫⁻ y in B,
        ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume ∂volume = 0 := by
    have hpt0 : ∀ x ∈ B, ∀ y ∈ B,
        ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) = 0 := fun x hxB y hyB ↦ by
      rw [show v' x = 0 from indicator_of_notMem (Disjoint.notMem_of_mem_right hAB_disj hxB) w',
        show v' y = 0 from indicator_of_notMem (Disjoint.notMem_of_mem_right hAB_disj hyB) w',
        sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos zero_lt_two, ENNReal.zero_div]
    rw [setLIntegral_congr_fun hB_meas (fun x hxB ↦
      (setLIntegral_congr_fun hB_meas (fun y hyB ↦ hpt0 x hxB y hyB)).trans lintegral_zero),
      lintegral_zero]
  have hAA_eq :
      ∫⁻ x in A, ∫⁻ y in A,
        ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume ∂volume =
      gagliardoEnergy 2 s A w := by
    rw [gagliardoEnergy_congr_ae hw_eq, gagliardoEnergy_def]
    refine setLIntegral_congr_fun hA_meas fun x hxA ↦
      setLIntegral_congr_fun hA_meas fun y hyA ↦ ?_
    rw [show v' x = w' x from indicator_of_mem hxA w',
      show v' y = w' y from indicator_of_mem hyA w']
  rw [gagliardoEnergy_congr_ae hv_eq, gagliardoEnergy_def, ← hAB_union,
    lintegral_union hB_meas hAB_disj]
  have hsplit_inner : ∀ x : E,
      ∫⁻ y in A ∪ B,
        ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume =
      (∫⁻ y in A, ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume) +
      (∫⁻ y in B, ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume) := fun _ ↦
    lintegral_union hB_meas hAB_disj
  rw [lintegral_congr fun x ↦ hsplit_inner x,
    lintegral_congr fun x ↦ hsplit_inner x]
  have hm_innerA : Measurable (fun x : E ↦
      ∫⁻ y in A, ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume) :=
    (((((hv'_m.comp measurable_fst).sub
      (hv'_m.comp measurable_snd)).eNorm).pow_const (2 : ℝ)).div
      ((measurable_fst.sub measurable_snd).eNorm.pow_const _)).lintegral_prod_right'
      (ν := volume.restrict A)
  rw [lintegral_add_left hm_innerA, lintegral_add_left hm_innerA, hAA_eq, hBB_zero, add_zero]
  have hl2_w : ∫⁻ x in A, ‖w' x‖ₑ ^ (2 : ℝ) ∂volume =
      ∫⁻ x in A, ‖w x‖ₑ ^ (2 : ℝ) ∂volume :=
    lintegral_congr_ae (hw_eq.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  calc gagliardoEnergy 2 s A w +
        ∫⁻ x in A, ∫⁻ y in B,
          ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume ∂volume +
        ∫⁻ x in B, ∫⁻ y in A,
          ‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (N + 2 * s) ∂volume ∂volume
      ≤ gagliardoEnergy 2 s A w +
          (∫⁻ h : E, K_far h ∂volume) * ∫⁻ x in A, ‖w' x‖ₑ ^ (2 : ℝ) ∂volume +
          (∫⁻ h : E, K_far h ∂volume) * ∫⁻ x in A, ‖w' x‖ₑ ^ (2 : ℝ) ∂volume := by
        gcongr
    _ = gagliardoEnergy 2 s A w +
          2 * (∫⁻ h : E, K_far h ∂volume) * ∫⁻ x in A, ‖w x‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [hl2_w]; ring

/-- **Positive-clearance zero extension in `W^{s,2}`.**
Suppose `0 < s`, `U ⊆ E` is open, `S ⊆ U` is compact, and `Ω ⊆ Ω' ⊆ E` are measurable sets
satisfying `Ω' ∩ U = Ω ∩ U`. Then there exists `C > 0` (depending only on `E`, `s`, `U`, and `S`)
such that for every `w` satisfying `MemWsp 2 s (Ω ∩ U) w` and vanishing on `(Ω ∩ U) \ S`, the
extension by zero `(Ω ∩ U).indicator w` belongs to `MemWsp 2 s Ω'` with controlled energy. -/
theorem exists_memWsp_indicator_of_compact_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs0 : 0 < s) {U S : Set E} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω Ω' : Set E}, MeasurableSet Ω → MeasurableSet Ω' →
      Ω' ∩ U = Ω ∩ U → ∀ {w : E → ℝ},
      (∀ x ∈ Ω ∩ U, x ∉ S → w x = 0) → MemWsp 2 s (Ω ∩ U) w →
      let v := (Ω ∩ U).indicator w
      MemWsp 2 s Ω' v ∧
        ∫ x in Ω', |v x| ^ 2 ∂volume = ∫ x in Ω ∩ U, |w x| ^ 2 ∂volume ∧
        (gagliardoEnergy 2 s Ω' v).toReal ≤
          (gagliardoEnergy 2 s (Ω ∩ U) w).toReal + C * ∫ x in Ω ∩ U, |w x| ^ 2 ∂volume := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, zero_lt_one, fun {Ω Ω'} hΩ _ hinter {w} _ hw ↦ ?_⟩
    set v := (Ω ∩ U).indicator w
    have hOU : MeasurableSet (Ω ∩ U) := hΩ.inter hU.measurableSet
    have hOU_sub : Ω ∩ U ⊆ Ω' := hinter ▸ inter_subset_left
    have hv_lp : MemLp v (ENNReal.ofReal 2) (volume.restrict Ω') :=
      ((memLp_indicator_iff_restrict hOU.nullMeasurableSet).mpr hw.memLp).restrict Ω'
    have hgag0 : ∀ (D : Set E) (f : E → ℝ), gagliardoEnergy 2 s D f = 0 := fun D f ↦ by
      have hf : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
      rw [hf, gagliardoEnergy_const zero_lt_two]
    have hint_eq : ∫ x in Ω', |v x| ^ 2 ∂volume = ∫ x in Ω ∩ U, |w x| ^ 2 ∂volume := by
      have heq_fn : (fun x ↦ |v x| ^ 2) = (Ω ∩ U).indicator (fun x ↦ |w x| ^ 2) := by
        ext x; by_cases hx : x ∈ Ω ∩ U <;> simp [v, hx]
      rw [heq_fn, setIntegral_indicator hOU, inter_eq_right.mpr hOU_sub]
    refine ⟨(memWsp_iff _ _ _ _).mpr
      ⟨hv_lp, by rw [hgag0]; exact ENNReal.zero_ne_top⟩, hint_eq, ?_⟩
    rw [hgag0, hgag0, ENNReal.toReal_zero, zero_add, one_mul]
    exact integral_abs_sq_nonneg _ _
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_clearance_of_compact_subset_open hS hU hSU
    set N : ℝ := (Module.finrank ℝ E : ℝ)
    set K_far : E → ℝ≥0∞ :=
      (closedBall (0 : E) (δ / 2))ᶜ.indicator (fun h ↦ ‖h‖ₑ ^ (-(N + 2 * s)))
    have hI_δ_lt : ∫⁻ h : E, K_far h ∂volume < ⊤ := by
      rw [lintegral_indicator isClosed_closedBall.measurableSet.compl]
      exact setLIntegral_compl_closedBall_rpow_lt_top (by positivity : 0 < 2 * s) (half_pos hδ_pos)
    set I_δ : ℝ := (∫⁻ h : E, K_far h ∂volume).toReal
    refine ⟨2 * I_δ + 1, by positivity, fun {Ω Ω'} hΩ hΩ' hinter {w} hw0 hw ↦ ?_⟩
    set A : Set E := Ω ∩ U
    set B : Set E := Ω' \ U
    have hA_meas : MeasurableSet A := hΩ.inter hU.measurableSet
    have hB_meas : MeasurableSet B := hΩ'.diff hU.measurableSet
    have hAB_disj : Disjoint A B := disjoint_sdiff_self_right.mono_left inter_subset_right
    have hAB_union : A ∪ B = Ω' := by
      have h1 : (Ω' ∩ U) ∪ (Ω' \ U) = Ω' := inter_union_sdiff Ω' U
      rwa [hinter] at h1
    have hA_sub : A ⊆ Ω' := hAB_union ▸ subset_union_left
    set v : E → ℝ := A.indicator w
    have hv_lp : MemLp v (ENNReal.ofReal 2) (volume.restrict Ω') :=
      ((memLp_indicator_iff_restrict hA_meas.nullMeasurableSet).mpr hw.memLp).restrict Ω'
    have hint_eq : ∫ x in Ω', |v x| ^ 2 ∂volume = ∫ x in A, |w x| ^ 2 ∂volume := by
      have heq_fn : (fun x ↦ |v x| ^ 2) = A.indicator (fun x ↦ |w x| ^ 2) := by
        ext x; by_cases hx : x ∈ A <;> simp [v, hx]
      rw [heq_fn, setIntegral_indicator hA_meas, inter_eq_right.mpr hA_sub]
    have hgag_le : gagliardoEnergy 2 s Ω' v ≤
        gagliardoEnergy 2 s A w +
          2 * (∫⁻ h : E, K_far h ∂volume) * ∫⁻ x in A, ‖w x‖ₑ ^ (2 : ℝ) ∂volume :=
      gagliardoEnergy_indicator_le_of_clearance hδ_pos hA_meas hB_meas hS.isClosed.measurableSet
        hAB_disj hAB_union (fun x hxS y hyB ↦ hδ x hxS y hyB.2) hw0
        hw.memLp.aestronglyMeasurable.aemeasurable
    have hrhs_ne_top :
        gagliardoEnergy 2 s A w +
          2 * (∫⁻ h : E, K_far h ∂volume) * ∫⁻ x in A, ‖w x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hw.gagliardoEnergy_ne_top,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hI_δ_lt.ne)
          (lintegral_enorm_sq_ne_top hw.memLp)⟩
    refine ⟨(memWsp_iff _ _ _ _).mpr
      ⟨hv_lp, ne_top_of_le_ne_top hrhs_ne_top hgag_le⟩, hint_eq, ?_⟩
    have hreal := ENNReal.toReal_mono hrhs_ne_top hgag_le
    rw [lintegral_enorm_sq_eq_ofReal_integral hw.memLp,
      ENNReal.toReal_add hw.gagliardoEnergy_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hI_δ_lt.ne) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (integral_abs_sq_nonneg _ _)] at hreal
    linarith [integral_abs_sq_nonneg (volume.restrict A) w]

end CutoffAndZeroExtension

end MeasureTheory
