module

public import PaperLib.Analysis.FractionalSobolev.Gagliardo
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import PaperLib.MeasureTheory.Function.RieszRearrangement
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fractional Pólya–Szegő Inequality and Radial Strauss-Type Pointwise Decay

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E` and
fractional order `0 < s < 1`, this module establishes the symmetric decreasing (Schwarz)
rearrangement on `PaperLib.RealFracSobolev E s`, the fractional Pólya–Szegő seminorm and norm
inequalities, the Hardy–Littlewood rearrangement inequality against singular radial power weights,
and radial Strauss-type `L^q` pointwise decay estimates.

## Main declarations

* `TauCeti.RealFracSobolev.symmRearrFun`, `TauCeti.RealFracSobolev.symmRearrFun_def`,
  `TauCeti.RealFracSobolev.symmRearrFun_apply`, `TauCeti.RealFracSobolev.measurable_symmRearrFun`,
  `TauCeti.RealFracSobolev.symmRearrFun_nonneg`,
  `TauCeti.RealFracSobolev.symmRearrFun_eq_of_norm_eq`,
  `TauCeti.RealFracSobolev.symmRearrFun_le_of_norm_le_of_ne_zero`,
  `TauCeti.RealFracSobolev.symmRearrFun_le_of_norm_le`,
  `TauCeti.RealFracSobolev.eLpNorm_symmRearrFun`,
  `TauCeti.RealFracSobolev.memLp_symmRearrFun_iff`,
  `TauCeti.RealFracSobolev.memLp_two_symmRearrFun`,
  `TauCeti.RealFracSobolev.lintegral_norm_rpow_mul_symmRearrFun_le`,
  `TauCeti.RealFracSobolev.integral_norm_rpow_mul_symmRearrFun_le`:
  pointwise symmetric decreasing rearrangement of `|u.toLp|`, radiality, monotonicity, `L^p` norm
  preservation, and Hardy–Littlewood increase of singular radial power integrals.
* `TauCeti.RealFracSobolev.symmRearr`, `TauCeti.RealFracSobolev.symmRearr_toLp`,
  `TauCeti.RealFracSobolev.symmRearr_toLp_ae`, `TauCeti.RealFracSobolev.norm_symmRearr_toLp`,
  `TauCeti.RealFracSobolev.fracSeminormSq_symmRearr_le`,
  `TauCeti.RealFracSobolev.norm_symmRearr_le`:
  bundled symmetric decreasing rearrangement in `RealFracSobolev E s` (`0 < s < 1`) and fractional
  Pólya–Szegő inequality `[u*]_{H^s}² ≤ [u]_{H^s}²`.
* `TauCeti.RealFracSobolev.rpow_mul_volume_ball_le_integral_rpow`,
  `TauCeti.RealFracSobolev.exists_radial_decay_of_memLp`,
  `TauCeti.RealFracSobolev.symmRearrFun_sq_mul_volume_ball_le`,
  `TauCeti.RealFracSobolev.exists_radial_decay_symmRearrFun`:
  radial Strauss-type `L^q` ball-volume and power-law decay bounds and specialization to
  `symmRearrFun u`.
* `TauCeti.RealFracSobolev.exists_nonzero_symmRearr_fin2`:
  domain-authentic non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal _root_.Real Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section SymmRearrFun

variable {s : ℝ}

/-- Pointwise symmetric decreasing (Schwarz) rearrangement of `|u.toLp|` for
`u : RealFracSobolev E s`:
`(TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal |u.toLp y|) x).toReal`. -/
def symmRearrFun (u : RealFracSobolev E s) (x : E) : ℝ :=
  (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal |u.toLp y|) x).toReal

/-- Definitional formula for `RealFracSobolev.symmRearrFun`. -/
theorem symmRearrFun_def (u : RealFracSobolev E s) :
    symmRearrFun u =
      fun x ↦ (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal |u.toLp y|) x).toReal :=
  by rfl

@[simp, grind =]
theorem symmRearrFun_apply (u : RealFracSobolev E s) (x : E) :
    symmRearrFun u x =
      (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal |u.toLp y|) x).toReal :=
  by rfl

/-- `symmRearrFun u` is measurable on `E`. -/
@[fun_prop]
theorem measurable_symmRearrFun (u : RealFracSobolev E s) : Measurable (symmRearrFun u) :=
  ENNReal.measurable_toReal.comp (TauCeti.measurable_schwarzRearrangement volume _)

/-- `symmRearrFun u` is everywhere nonnegative. -/
theorem symmRearrFun_nonneg (u : RealFracSobolev E s) (x : E) : 0 ≤ symmRearrFun u x :=
  ENNReal.toReal_nonneg

/-- Radial symmetry of `symmRearrFun u`: points of equal norm have equal rearranged values. -/
theorem symmRearrFun_eq_of_norm_eq (u : RealFracSobolev E s) {x y : E} (h : ‖x‖ = ‖y‖) :
    symmRearrFun u x = symmRearrFun u y := by
  rw [symmRearrFun_apply, symmRearrFun_apply,
    TauCeti.schwarzRearrangement_eq_of_norm_eq volume _ h]

private theorem schwarzRearrangement_abs_toLp_ne_top_of_ne_zero (u : RealFracSobolev E s)
    {x : E} (hx : x ≠ 0) :
    TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal |u.toLp y|) x ≠ ∞ := by
  have hbr : 0 < volume (ball (0 : E) ‖x‖) := Metric.measure_ball_pos volume 0 (norm_pos_iff.mpr hx)
  set f : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |u.toLp y|
  have hf_meas : AEMeasurable f volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Lp.aestronglyMeasurable u.toLp).norm.aemeasurable
  have hfin : (∫⁻ y : E, f y ^ (2 : ℝ)) ≠ ∞ := by
    have hlt := (Lp.memLp u.toLp).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u.toLp)] at hlt
    simp only [ENNReal.toReal_ofNat, one_div] at hlt
    have hpt : (fun y : E ↦ f y ^ (2 : ℝ)) = fun y ↦ ‖u.toLp y‖ₑ ^ (2 : ℝ) := by
      ext y; simp [f, Real.eNorm_eq_ofReal_abs]
    intro htop
    rw [hpt] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact hlt.ne rfl
  set c : ℝ≥0∞ := ((∫⁻ y : E, f y ^ (2 : ℝ)) / volume (ball (0 : E) ‖x‖)) ^ (2 : ℝ)⁻¹ + 1
  have hc_fin : c ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.div_ne_top hfin hbr.ne'),
      ENNReal.one_ne_top⟩
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one le_add_self
  refine ne_top_of_le_ne_top hc_fin ?_
  rw [TauCeti.schwarzRearrangement_def]
  refine iSup₂_le fun t ht ↦ le_of_not_gt fun hct ↦ ?_
  have hcheb : volume {y | t < f y} ≤ (∫⁻ y : E, f y ^ (2 : ℝ)) / c ^ (2 : ℝ) :=
    (measure_mono fun _ hy ↦ ENNReal.rpow_le_rpow (hct.trans hy).le zero_le_two).trans
      (meas_ge_le_lintegral_div (hf_meas.pow_const 2) (ENNReal.rpow_pos hc_pos hc_fin).ne'
        (ENNReal.rpow_ne_top_of_nonneg zero_le_two hc_fin))
  have hcp_ge : (∫⁻ y : E, f y ^ (2 : ℝ)) / volume (ball (0 : E) ‖x‖) ≤ c ^ (2 : ℝ) := by
    calc (∫⁻ y : E, f y ^ (2 : ℝ)) / volume (ball (0 : E) ‖x‖)
        = (((∫⁻ y : E, f y ^ (2 : ℝ)) / volume (ball (0 : E) ‖x‖)) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      _ ≤ c ^ (2 : ℝ) := ENNReal.rpow_le_rpow le_self_add zero_le_two
  have hle : (∫⁻ y : E, f y ^ (2 : ℝ)) / c ^ (2 : ℝ) ≤ volume (ball (0 : E) ‖x‖) := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.rpow_pos hc_pos hc_fin).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg zero_le_two hc_fin)), mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hbr.ne') (Or.inl measure_ball_lt_top.ne)).1 hcp_ge
  exact ht.not_ge (hcheb.trans hle)

private theorem schwarzRearrangement_abs_toLp_zero_ne_top_of_subsingleton [Subsingleton E]
    (u : RealFracSobolev E s) :
    TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal |u.toLp y|) 0 ≠ ∞ := by
  have hconst : (fun y : E ↦ ENNReal.ofReal |u.toLp y|) =
      fun _ ↦ ENNReal.ofReal |u.toLp 0| := by ext y; rw [Subsingleton.elim y 0]
  rw [hconst, TauCeti.schwarzRearrangement_apply_zero]
  exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := |u.toLp 0|))
    (essSup_le_of_ae_le _ (.of_forall fun _ ↦ le_rfl))

private theorem ae_schwarzRearrangement_abs_toLp_ne_top (u : RealFracSobolev E s) :
    ∀ᵐ x ∂(volume : Measure E),
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal |u.toLp y|) x ≠ ∞ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact .of_forall fun x ↦ Subsingleton.elim x 0 ▸
      schwarzRearrangement_abs_toLp_zero_ne_top_of_subsingleton u
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure E)) 0)]
      with x hx using schwarzRearrangement_abs_toLp_ne_top_of_ne_zero u hx

/-- Radial monotonicity of `symmRearrFun u` away from the origin: for `x ≠ 0` and `‖x‖ ≤ ‖y‖`,
`symmRearrFun u y ≤ symmRearrFun u x` (without any boundedness hypothesis on `u`). -/
theorem symmRearrFun_le_of_norm_le_of_ne_zero (u : RealFracSobolev E s) {x y : E}
    (hx : x ≠ 0) (h : ‖x‖ ≤ ‖y‖) :
    symmRearrFun u y ≤ symmRearrFun u x := by
  rw [symmRearrFun_apply, symmRearrFun_apply]
  exact ENNReal.toReal_mono (schwarzRearrangement_abs_toLp_ne_top_of_ne_zero u hx)
    (TauCeti.schwarzRearrangement_le_of_norm_le volume _ h)

/-- Global radial monotonicity of `symmRearrFun u` when `u.toLp` is essentially bounded
(`eLpNorm u.toLp ∞ volume ≠ ∞`): `‖x‖ ≤ ‖y‖ → symmRearrFun u y ≤ symmRearrFun u x` for all
`x, y`. -/
theorem symmRearrFun_le_of_norm_le (u : RealFracSobolev E s)
    (hbdd : eLpNorm u.toLp ∞ volume ≠ ∞) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    symmRearrFun u y ≤ symmRearrFun u x := by
  rw [symmRearrFun_apply, symmRearrFun_apply]
  have htop : TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal |u.toLp z|) x ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (TauCeti.schwarzRearrangement_le_essSup volume _ x)
    have heq : essSup (fun z : E ↦ ENNReal.ofReal |u.toLp z|) volume =
        eLpNorm u.toLp ∞ volume := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u.toLp), eLpNormEssSup_eq_essSup_eNorm]
      congr 1; ext z; simp [Real.eNorm_eq_ofReal_abs]
    rwa [heq]
  exact ENNReal.toReal_mono htop (TauCeti.schwarzRearrangement_le_of_norm_le volume _ h)

private theorem enorm_symmRearrFun_ae (u : RealFracSobolev E s) :
    (fun x : E ↦ ‖symmRearrFun u x‖ₑ) =ᵐ[volume]
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal |u.toLp y|) := by
  filter_upwards [ae_schwarzRearrangement_abs_toLp_ne_top u] with x hx
  rw [symmRearrFun_apply, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hx]

/-- Preservation of all `L^p` seminorms (`p ∈ [0, ∞]`, in particular `1 ≤ p ≤ ∞`) under
`symmRearrFun`. -/
@[simp]
theorem eLpNorm_symmRearrFun (u : RealFracSobolev E s) (p : ℝ≥0∞) :
    eLpNorm (symmRearrFun u) p volume = eLpNorm u.toLp p volume := by
  have hm_abs : AEMeasurable (fun y : E ↦ ENNReal.ofReal |u.toLp y|) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Lp.aestronglyMeasurable u.toLp).norm.aemeasurable
  have h1 : eLpNorm (symmRearrFun u) p volume =
      eLpNorm (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal |u.toLp y|))
        p volume :=
    eLpNorm_congr_eNorm_ae (measurable_symmRearrFun u).aestronglyMeasurable
      (TauCeti.measurable_schwarzRearrangement volume _).aestronglyMeasurable
      ((enorm_symmRearrFun_ae u).mono fun x hx ↦ by dsimp only at hx; rw [hx, eNorm_eq_self])
  have h2 : eLpNorm (fun y : E ↦ ENNReal.ofReal |u.toLp y|) p volume = eLpNorm u.toLp p volume :=
    eLpNorm_congr_eNorm_ae hm_abs.aestronglyMeasurable (Lp.aestronglyMeasurable u.toLp)
      (.of_forall fun y ↦ by simp [Real.eNorm_eq_ofReal_abs])
  rw [h1, TauCeti.eLpNorm_schwarzRearrangement volume hm_abs p, h2]

/-- Preservation of `MemLp` membership (`p ∈ [0, ∞]`) under `symmRearrFun`. -/
@[simp]
theorem memLp_symmRearrFun_iff (u : RealFracSobolev E s) {p : ℝ≥0∞} :
    MemLp (symmRearrFun u) p volume ↔ MemLp u.toLp p volume := by
  rw [memLp_iff, memLp_iff, eLpNorm_symmRearrFun]

/-- In particular, `symmRearrFun u` belongs to `L²(E; ℝ)` for every `u : RealFracSobolev E s`. -/
theorem memLp_two_symmRearrFun (u : RealFracSobolev E s) :
    MemLp (symmRearrFun u) 2 volume :=
  (memLp_symmRearrFun_iff u).mpr (Lp.memLp u.toLp)

/-- Continuous radial truncation of `‖z‖ ^ (-b)` at height `M`:
`if z = 0 then M else min (‖z‖ ^ (-b)) M`. -/
private def cappedNormRpow (b M : ℝ) (z : E) : ℝ := by
  classical exact if z = 0 then M else min (‖z‖ ^ (-b)) M

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cappedNormRpow_nonneg {b M : ℝ} (hM : 0 ≤ M) (z : E) :
    0 ≤ cappedNormRpow b M z := by
  classical dsimp only [cappedNormRpow]; split_ifs <;> [exact hM; exact le_min (by positivity) hM]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cappedNormRpow_neg (b M : ℝ) (z : E) :
    cappedNormRpow b M (-z) = cappedNormRpow b M z := by
  classical simp [cappedNormRpow, norm_neg]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cappedNormRpow_antitone {b M : ℝ} (hb : 0 < b) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    cappedNormRpow b M y ≤ cappedNormRpow b M x := by
  classical
  dsimp only [cappedNormRpow]
  by_cases hx0 : x = 0
  · rw [ite_eq_left hx0]
    split_ifs <;> [exact le_rfl; exact min_le_right _ _]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [ite_eq_right hx0, ite_eq_right (norm_pos_iff.mp (hxpos.trans_le h))]
    exact min_le_min (Real.rpow_le_rpow_of_nonpos hxpos h (neg_nonpos.mpr hb.le)) le_rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_cappedNormRpow {b M : ℝ} (hb : 0 < b) (hM : 0 < M) :
    Continuous (cappedNormRpow (E := E) b M) := by
  classical
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    have hEq : cappedNormRpow (E := E) b M =ᶠ[𝓝 0] fun _ ↦ M := by
      filter_upwards [ball_mem_nhds (0 : E) (Real.rpow_pos_of_pos hM (-b⁻¹))] with z hz
      rw [mem_ball_zero_iff] at hz
      dsimp only [cappedNormRpow]
      split_ifs with hz0
      · rfl
      · refine min_eq_right ?_
        calc M = (M ^ (-b⁻¹)) ^ (-b) := by
              rw [← Real.rpow_mul hM.le, neg_mul_neg, inv_mul_cancel₀ hb.ne', Real.rpow_one]
          _ ≤ ‖z‖ ^ (-b) := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz0) hz.le
              (neg_nonpos.mpr hb.le)
    exact (continuousAt_congr hEq.symm).mp continuousAt_const
  · have hEq : cappedNormRpow (E := E) b M =ᶠ[𝓝 z₀] fun z ↦ min (‖z‖ ^ (-b)) M := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz₀] with z hz using ite_eq_right hz
    exact (continuousAt_congr hEq.symm).mp
      ((continuousAt_id.norm.rpow continuousAt_const
        (Or.inl (norm_ne_zero_iff.mpr hz₀))).min continuousAt_const)

private theorem schwarzRearrangement_norm_neg_rpow_eq_of_ne_zero [Nontrivial E] {b : ℝ}
    (hb : 0 < b) {x : E} (hx : x ≠ 0) :
    TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (‖z‖ ^ (-b))) x =
      ENNReal.ofReal (‖x‖ ^ (-b)) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hzero_ae : ∀ᵐ z : E ∂volume, z ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure E)) 0)
  refine le_antisymm (le_of_forall_lt fun t ht ↦ ?_) ?_
  · rw [TauCeti.lt_schwarzRearrangement_iff] at ht
    have hnot_sub : ¬ ({z : E | t < ENNReal.ofReal (‖z‖ ^ (-b))} ⊆ closedBall (0 : E) ‖x‖) :=
      fun hsub ↦ ht.not_ge ((measure_mono hsub).trans
        (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 ‖x‖).le)
    obtain ⟨z, hz_mem, hz_not⟩ := not_subset.mp hnot_sub
    have hnorm : ‖x‖ < ‖z‖ := by simpa only [mem_closedBall_zero_iff, not_le] using hz_not
    exact hz_mem.trans_le (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hxpos hnorm.le (neg_nonpos.mpr hb.le)))
  · set M : ℝ := ‖x‖ ^ (-b) + 1
    have hM : 0 < M := by positivity
    have hle_ae : (fun z : E ↦ ENNReal.ofReal (cappedNormRpow b M z)) ≤ᵐ[volume]
        fun z : E ↦ ENNReal.ofReal (‖z‖ ^ (-b)) := by
      filter_upwards [hzero_ae] with z hz
      classical dsimp only [cappedNormRpow]; rw [ite_eq_right hz]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have hval : ENNReal.ofReal (cappedNormRpow b M x) = ENNReal.ofReal (‖x‖ ^ (-b)) := by
      classical dsimp only [cappedNormRpow]; rw [ite_eq_right hx, min_eq_left (by linarith)]
    rw [← hval, ← MeasureTheory.schwarzRearrangement_eq_of_radial_antitone
      (continuous_cappedNormRpow hb hM) (fun _ _ hz ↦ cappedNormRpow_antitone hb hz) x]
    exact TauCeti.schwarzRearrangement_mono_ae volume hle_ae x

private theorem schwarzRearrangement_abs_rpow_eq {p : ℝ} (hp : 0 < p)
    (u : RealFracSobolev E s) :
    TauCeti.schwarzRearrangement volume (fun y : E ↦ ENNReal.ofReal (|u.toLp y| ^ p)) =ᵐ[volume]
      fun x : E ↦ ENNReal.ofReal (symmRearrFun u x ^ p) := by
  set f : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |u.toLp y|
  have hpow_eq : (fun y : E ↦ ENNReal.ofReal (|u.toLp y| ^ p)) = fun y ↦ f y ^ p := by
    ext y; exact (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le).symm
  have hrpow_comm : TauCeti.schwarzRearrangement volume (fun y : E ↦ f y ^ p) =
      fun x : E ↦ TauCeti.schwarzRearrangement volume f x ^ p := by
    ext x
    refine eq_of_forall_lt_iff fun t ↦ ?_
    rcases eq_or_ne t ∞ with rfl | ht_top
    · simp
    · rw [TauCeti.lt_schwarzRearrangement_iff]
      have hiff : ∀ a : ℝ≥0∞, t < a ^ p ↔ t ^ p⁻¹ < a := fun a ↦
        ⟨fun hta ↦ by
          simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne'] using
            ENNReal.rpow_lt_rpow hta (inv_pos.mpr hp),
         fun hta ↦ by
          simpa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne'] using ENNReal.rpow_lt_rpow hta hp⟩
      simp_rw [hiff]
      rw [← TauCeti.lt_schwarzRearrangement_iff]
  filter_upwards [ae_schwarzRearrangement_abs_toLp_ne_top u] with x hx
  rw [hpow_eq, hrpow_comm, symmRearrFun_apply,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hx]

/-- **Hardy–Littlewood rearrangement inequality for singular radial power weights (`∫⁻`)**:
for any `0 < b` and `0 < p`,
`∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-b) * |u.toLp x| ^ p) ≤
  ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-b) * symmRearrFun u x ^ p)`. -/
theorem lintegral_norm_rpow_mul_symmRearrFun_le {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    (u : RealFracSobolev E s) :
    (∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (-b) * |u.toLp x| ^ p)) ≤
      ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (-b) * symmRearrFun u x ^ p) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : ∀ g : E → ℝ, (fun x : E ↦ ENNReal.ofReal (‖x‖ ^ (-b) * g x)) = 0 := fun g ↦ by
      ext x
      rw [Subsingleton.elim x 0, norm_zero, Real.zero_rpow (neg_ne_zero.mpr hb.ne'), zero_mul,
        ENNReal.ofReal_zero, Pi.zero_apply]
    rw [h0, h0]
  · simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) (-b))]
    have hm1 : AEMeasurable (fun x : E ↦ ENNReal.ofReal (‖x‖ ^ (-b))) volume :=
      (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const (-b))).aemeasurable
    have hm2 : AEMeasurable (fun x : E ↦ ENNReal.ofReal (|u.toLp x| ^ p)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const p)
    refine (TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul volume hm1 hm2).trans_eq
      (lintegral_congr_ae ?_)
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure E)) 0),
      schwarzRearrangement_abs_rpow_eq hp u] with x hx0 hxp
    rw [schwarzRearrangement_norm_neg_rpow_eq_of_ne_zero hb hx0, hxp]

/-- **Hardy–Littlewood rearrangement inequality for singular radial power weights (Bochner `∫`)**:
for `0 < b` and `0 < p`, when both integrands are integrable on `E`,
`∫ x, ‖x‖ ^ (-b) * |u.toLp x| ^ p ≤ ∫ x, ‖x‖ ^ (-b) * symmRearrFun u x ^ p`. -/
theorem integral_norm_rpow_mul_symmRearrFun_le {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    (u : RealFracSobolev E s)
    (h_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u.toLp x| ^ p) volume)
    (h_int_rearr : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * symmRearrFun u x ^ p) volume) :
    (∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ p) ≤
      ∫ x : E, ‖x‖ ^ (-b) * symmRearrFun u x ^ p := by
  have hnn1 : 0 ≤ᵐ[volume] fun x : E ↦ ‖x‖ ^ (-b) * |u.toLp x| ^ p :=
    .of_forall fun _ ↦ by positivity
  have hnn2 : 0 ≤ᵐ[volume] fun x : E ↦ ‖x‖ ^ (-b) * symmRearrFun u x ^ p :=
    .of_forall fun x ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (symmRearrFun_nonneg u x) p)
  rw [integral_eq_lintegral_of_nonneg_ae hnn1 h_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn2 h_int_rearr.aestronglyMeasurable]
  exact ENNReal.toReal_mono
    (((hasFiniteIntegral_iff_ofReal hnn2).mp h_int_rearr.hasFiniteIntegral).ne)
    (lintegral_norm_rpow_mul_symmRearrFun_le hb hp u)

end SymmRearrFun

section FractionalPolyaSzego

private theorem integrable_cappedNormRpow [Nontrivial E] {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    Integrable (cappedNormRpow (E := E) ((Module.finrank ℝ E : ℝ) + 2 * s) M) volume := by
  set b : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hb : 0 < b := by positivity
  have hcont : Continuous (cappedNormRpow (E := E) b M) := continuous_cappedNormRpow hb hM
  have hball : IntegrableOn (cappedNormRpow (E := E) b M) (closedBall (0 : E) 1) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hcompl : IntegrableOn (cappedNormRpow (E := E) b M) (closedBall (0 : E) 1)ᶜ volume := by
    have hdom : IntegrableOn (fun z : E ↦ ‖z‖ ^ (-b)) (closedBall (0 : E) 1)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
        (s := -b) zero_lt_one).mpr (by dsimp only [b]; linarith)
    refine hdom.mono' hcont.aestronglyMeasurable.restrict
      ((ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mpr (.of_forall fun z hz ↦ ?_))
    rw [Real.norm_of_nonneg (cappedNormRpow_nonneg hM.le z)]
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ mem_closedBall_self zero_le_one)
    classical dsimp only [cappedNormRpow]; rw [ite_eq_right hz0]; exact min_le_left _ _
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) 1)]
  exact hball.union hcompl

private theorem lintegral_capped_diff_add_two_riesz {J v : E → ℝ}
    (hJ_cont : Continuous J) (hJ_symm : ∀ z, J (-z) = J z)
    (hv_nn : ∀ x, 0 ≤ v x) (hv_mem : MemLp v 2 volume) :
    (∫⁻ h : E, ENNReal.ofReal (J h) * ∫⁻ x : E, ENNReal.ofReal ((v (x + h) - v x) ^ 2)) +
      2 * (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (v x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (v y)) =
      2 * (∫⁻ h : E, ENNReal.ofReal (J h)) * ∫⁻ x : E, ENNReal.ofReal (v x ^ 2) := by
  let v₀ : E → ℝ := fun x ↦ max (hv_mem.aestronglyMeasurable.mk v x) 0
  have hv₀_meas : Measurable v₀ :=
    hv_mem.aestronglyMeasurable.measurable_mk.max measurable_const
  have hv₀_nn : ∀ x, 0 ≤ v₀ x := fun _ ↦ le_max_right _ _
  have hv_ae : v =ᵐ[volume] v₀ := hv_mem.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [v₀]; rw [← hx, max_eq_left (hv_nn x)]
  have hdiff_congr :
      (∫⁻ h : E, ENNReal.ofReal (J h) * ∫⁻ x : E, ENNReal.ofReal ((v (x + h) - v x) ^ 2)) =
      ∫⁻ h : E, ENNReal.ofReal (J h) * ∫⁻ x : E, ENNReal.ofReal ((v₀ (x + h) - v₀ x) ^ 2) := by
    refine lintegral_congr fun h ↦ congrArg (ENNReal.ofReal (J h) * ·) (lintegral_congr_ae ?_)
    filter_upwards [hv_ae, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      hv_ae] with x hx hxh
    simp only [Function.comp_apply] at hxh
    rw [hxh, hx]
  have hriesz_congr :
      (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (v x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (v y)) =
      ∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (v₀ x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (v₀ y) :=
    lintegral_congr_ae (hv_ae.mono fun x hx ↦ lintegral_congr_ae (hv_ae.mono fun y hy ↦ by
      dsimp only; rw [hx, hy]))
  have hsq_congr :
      (∫⁻ x : E, ENNReal.ofReal (v x ^ 2)) = ∫⁻ x : E, ENNReal.ofReal (v₀ x ^ 2) :=
    lintegral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hdiff_congr, hriesz_congr, hsq_congr]
  have hmJ : Measurable fun h : E ↦ ENNReal.ofReal (J h) :=
    ENNReal.measurable_ofReal.comp hJ_cont.measurable
  have hriesz_eq :
      (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (v₀ x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (v₀ y)) =
      ∫⁻ h : E, ENNReal.ofReal (J h) * ∫⁻ x : E, ENNReal.ofReal (v₀ (x + h) * v₀ x) := by
    have hinner : ∀ x : E,
        (∫⁻ y : E, ENNReal.ofReal (v₀ x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (v₀ y)) =
        ∫⁻ h : E, ENNReal.ofReal (J h) * ENNReal.ofReal (v₀ (x + h) * v₀ x) := fun x ↦ by
      rw [← lintegral_add_right_eq_self
        (fun y : E ↦ ENNReal.ofReal (v₀ x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (v₀ y)) x]
      refine lintegral_congr fun h ↦ ?_
      rw [show x - (h + x) = -h by abel, hJ_symm h, add_comm h x,
        ENNReal.ofReal_mul (hv₀_nn (x + h))]
      ring
    simp_rw [hinner]
    have hm_prod : Measurable fun p : E × E ↦
        ENNReal.ofReal (J p.2) * ENNReal.ofReal (v₀ (p.1 + p.2) * v₀ p.1) :=
      (hmJ.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
        ((hv₀_meas.comp (measurable_fst.add measurable_snd)).mul (hv₀_meas.comp measurable_fst)))
    rw [lintegral_lintegral_swap hm_prod.aemeasurable]
    exact lintegral_congr fun h ↦ lintegral_const_mul _
      (ENNReal.measurable_ofReal.comp ((hv₀_meas.comp (measurable_id.add_const h)).mul hv₀_meas))
  have hm_prod_term : Measurable fun h : E ↦
      ENNReal.ofReal (J h) * ∫⁻ x : E, ENNReal.ofReal (v₀ (x + h) * v₀ x) :=
    hmJ.mul (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp
      ((hv₀_meas.comp (measurable_snd.add measurable_fst)).mul (hv₀_meas.comp measurable_snd))))
  have hm_diff : Measurable fun h : E ↦
      ENNReal.ofReal (J h) * ∫⁻ x : E, ENNReal.ofReal ((v₀ (x + h) - v₀ x) ^ 2) :=
    hmJ.mul (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp
      (((hv₀_meas.comp (measurable_snd.add measurable_fst)).sub
        (hv₀_meas.comp measurable_snd)).pow_const 2)))
  rw [hriesz_eq, ← lintegral_const_mul 2 hm_prod_term, ← lintegral_add_left hm_diff]
  have hcomb : ∀ h : E,
      ENNReal.ofReal (J h) * (∫⁻ x : E, ENNReal.ofReal ((v₀ (x + h) - v₀ x) ^ 2)) +
        2 * (ENNReal.ofReal (J h) * ∫⁻ x : E, ENNReal.ofReal (v₀ (x + h) * v₀ x)) =
      ENNReal.ofReal (J h) * (2 * ∫⁻ x : E, ENNReal.ofReal (v₀ x ^ 2)) := fun h ↦ by
    have hm_d : Measurable fun x : E ↦ ENNReal.ofReal ((v₀ (x + h) - v₀ x) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (((hv₀_meas.comp (measurable_id.add_const h)).sub hv₀_meas).pow_const 2)
    have hm_p : Measurable fun x : E ↦ ENNReal.ofReal (v₀ (x + h) * v₀ x) :=
      ENNReal.measurable_ofReal.comp ((hv₀_meas.comp (measurable_id.add_const h)).mul hv₀_meas)
    have hm_s1 : Measurable fun x : E ↦ ENNReal.ofReal (v₀ (x + h) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((hv₀_meas.comp (measurable_id.add_const h)).pow_const 2)
    rw [show 2 * (ENNReal.ofReal (J h) * ∫⁻ x : E, ENNReal.ofReal (v₀ (x + h) * v₀ x)) =
        ENNReal.ofReal (J h) * (2 * ∫⁻ x : E, ENNReal.ofReal (v₀ (x + h) * v₀ x)) by ring,
      ← mul_add, ← lintegral_const_mul 2 hm_p, ← lintegral_add_left hm_d]
    congr 1
    have hpt : ∀ x : E,
        ENNReal.ofReal ((v₀ (x + h) - v₀ x) ^ 2) + 2 * ENNReal.ofReal (v₀ (x + h) * v₀ x) =
        ENNReal.ofReal (v₀ (x + h) ^ 2) + ENNReal.ofReal (v₀ x ^ 2) := fun x ↦ by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (sq_nonneg _)
          (mul_nonneg zero_le_two (mul_nonneg (hv₀_nn _) (hv₀_nn _))),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      congr 1; ring
    simp_rw [hpt]
    rw [lintegral_add_left hm_s1,
      lintegral_add_right_eq_self (fun x : E ↦ ENNReal.ofReal (v₀ x ^ 2)) h, two_mul]
  simp_rw [hcomb]
  rw [lintegral_mul_const _ hmJ]
  ring

private theorem lintegral_capped_diff_symmRearrFun_le [Nontrivial E] {s M : ℝ} (hs₀ : 0 < s)
    (hM : 0 < M) (u : RealFracSobolev E s) :
    (∫⁻ h : E, ENNReal.ofReal (cappedNormRpow ((Module.finrank ℝ E : ℝ) + 2 * s) M h) *
      ∫⁻ x : E, ENNReal.ofReal ((symmRearrFun u (x + h) - symmRearrFun u x) ^ 2)) ≤
    ∫⁻ h : E, ENNReal.ofReal (cappedNormRpow ((Module.finrank ℝ E : ℝ) + 2 * s) M h) *
      ∫⁻ x : E, ENNReal.ofReal ((|u.toLp (x + h)| - |u.toLp x|) ^ 2) := by
  set b : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hb : 0 < b := by positivity
  set J : E → ℝ := cappedNormRpow b M
  let v : E → ℝ := fun x ↦ |u.toLp x|
  let vS : E → ℝ := symmRearrFun u
  have hv_mem : MemLp v 2 volume := (Lp.memLp u.toLp).norm.congr_norm
    (Lp.aestronglyMeasurable u.toLp).norm (.of_forall fun x ↦ by simp [v])
  have hsq_eq : (∫⁻ x : E, ENNReal.ofReal (vS x ^ 2)) = ∫⁻ x : E, ENNReal.ofReal (v x ^ 2) := by
    have heLp := eLpNorm_symmRearrFun u 2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (measurable_symmRearrFun u).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable u.toLp)] at heLp
    simp only [ENNReal.toReal_ofNat, one_div] at heLp
    have h1 := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) heLp
    simp only [← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one] at h1
    have hc1 : (fun x : E ↦ ‖vS x‖ₑ ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (vS x ^ 2) := by
      ext x
      rw [Real.eNorm_eq_ofReal (symmRearrFun_nonneg u x),
        ENNReal.ofReal_rpow_of_nonneg (symmRearrFun_nonneg u x) zero_le_two, Real.rpow_two]
    have hc2 : (fun x : E ↦ ‖u.toLp x‖ₑ ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (v x ^ 2) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two]
    rwa [hc1, hc2] at h1
  have hsq_fin : (∫⁻ x : E, ENNReal.ofReal (v x ^ 2)) ≠ ∞ := by
    have hint : Integrable (fun x : E ↦ v x ^ 2) volume := by
      simpa [v, sq_abs] using (Lp.memLp u.toLp).integrable_sq
    exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mp
      hint.hasFiniteIntegral).ne
  have hJ_cont : Continuous J := continuous_cappedNormRpow hb hM
  have hJ_int : Integrable J volume := integrable_cappedNormRpow hs₀ hM
  have hJ_fin : (∫⁻ h : E, ENNReal.ofReal (J h)) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal (.of_forall (cappedNormRpow_nonneg hM.le))).mp
      hJ_int.hasFiniteIntegral).ne
  have hRHS_tot : 2 * (∫⁻ h : E, ENNReal.ofReal (J h)) *
      (∫⁻ x : E, ENNReal.ofReal (v x ^ 2)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hJ_fin) hsq_fin
  have hid_v := lintegral_capped_diff_add_two_riesz hJ_cont (cappedNormRpow_neg b M)
    (fun _ ↦ abs_nonneg _) hv_mem
  have hid_vS := lintegral_capped_diff_add_two_riesz hJ_cont (cappedNormRpow_neg b M)
    (symmRearrFun_nonneg u) (memLp_two_symmRearrFun u)
  rw [hsq_eq] at hid_vS
  have hriesz_le :
      (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (v x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (v y)) ≤
      ∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (vS x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (vS y) := by
    have hm_v : AEMeasurable (fun z : E ↦ ENNReal.ofReal (v z)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Lp.aestronglyMeasurable u.toLp).norm.aemeasurable
    have hm_J : AEMeasurable (fun z : E ↦ ENNReal.ofReal (J z)) volume :=
      (ENNReal.measurable_ofReal.comp hJ_cont.measurable).aemeasurable
    refine (MeasureTheory.lintegral_riesz_le_schwarzRearrangement hm_v hm_J hm_v).trans_eq ?_
    refine lintegral_congr_ae ((ae_schwarzRearrangement_abs_toLp_ne_top u).mono fun x hx ↦
      lintegral_congr_ae ((ae_schwarzRearrangement_abs_toLp_ne_top u).mono fun y hy ↦ ?_))
    dsimp only [v, vS]
    rw [MeasureTheory.schwarzRearrangement_eq_of_radial_antitone hJ_cont
      (fun _ _ hz ↦ cappedNormRpow_antitone hb hz) (x - y),
      symmRearrFun_apply, symmRearrFun_apply, ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hy]
  have h2riesz_le :
      2 * (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (v x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (v y)) ≤
      2 * (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (vS x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (vS y)) :=
    mul_le_mul_right hriesz_le 2
  have h2riesz_fin : 2 * (∫⁻ x : E, ∫⁻ y : E,
      ENNReal.ofReal (vS x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (vS y)) ≠ ∞ :=
    ne_top_of_le_ne_top hRHS_tot (le_add_self.trans_eq hid_vS)
  have h2riesz_v_fin : 2 * (∫⁻ x : E, ∫⁻ y : E,
      ENNReal.ofReal (v x) * ENNReal.ofReal (J (x - y)) * ENNReal.ofReal (v y)) ≠ ∞ :=
    ne_top_of_le_ne_top h2riesz_fin h2riesz_le
  rw [ENNReal.eq_sub_of_add_eq h2riesz_fin hid_vS, ENNReal.eq_sub_of_add_eq h2riesz_v_fin hid_v]
  exact tsub_le_tsub_left h2riesz_le _

private theorem gagliardoLIntegral_symmRearrLp_le [Nontrivial E] {s : ℝ} (hs₀ : 0 < s)
    (u : RealFracSobolev E s) :
    gagliardoLIntegral s ((memLp_two_symmRearrFun u).toLp (symmRearrFun u)) ≤
      gagliardoLIntegral s u.toLp := by
  set b : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hb : 0 < b := by positivity
  let v : E → ℝ := fun x ↦ |u.toLp x|
  let vS : E → ℝ := symmRearrFun u
  let lpS : Lp ℝ 2 (volume : Measure E) := (memLp_two_symmRearrFun u).toLp vS
  have hmono_k : ∀ g : E → ℝ,
      Monotone (fun k : ℕ ↦ fun h : E ↦ ENNReal.ofReal (cappedNormRpow b ((k : ℝ) + 1) h) *
        ∫⁻ x : E, ENNReal.ofReal ((g (x + h) - g x) ^ 2)) := fun g k₁ k₂ hk h ↦ by
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    classical
    dsimp only [cappedNormRpow]
    have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    split_ifs <;> [exact hle; exact min_le_min le_rfl hle]
  have hmeas_k : ∀ (g : E → ℝ), Measurable g → ∀ k : ℕ,
      Measurable (fun h : E ↦ ENNReal.ofReal (cappedNormRpow b ((k : ℝ) + 1) h) *
        ∫⁻ x : E, ENNReal.ofReal ((g (x + h) - g x) ^ 2)) := fun g hg k ↦
    (ENNReal.measurable_ofReal.comp
      (continuous_cappedNormRpow hb (by positivity)).measurable).mul
      (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp
        (((hg.comp (measurable_snd.add measurable_fst)).sub (hg.comp measurable_snd)).pow_const 2)))
  have hsup_ker : ∀ {h : E}, h ≠ 0 →
      (⨆ k : ℕ, ENNReal.ofReal (cappedNormRpow b ((k : ℝ) + 1) h)) = ‖h‖ₑ ^ (-b) := by
    intro h hh0
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hh0)]
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · classical dsimp only [cappedNormRpow]; rw [ite_eq_right hh0]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · obtain ⟨k, hk⟩ := exists_nat_gt (‖h‖ ^ (-b))
      refine le_iSup_of_le k ?_
      classical dsimp only [cappedNormRpow]; rw [ite_eq_right hh0, min_eq_left (by linarith)]
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure E)) 0)
  have hlhs_eq : gagliardoLIntegral s lpS =
      ⨆ k : ℕ, ∫⁻ h : E, ENNReal.ofReal (cappedNormRpow b ((k : ℝ) + 1) h) *
        ∫⁻ x : E, ENNReal.ofReal ((vS (x + h) - vS x) ^ 2) := by
    rw [← lintegral_iSup (hmeas_k vS (measurable_symmRearrFun u)) (hmono_k vS),
      gagliardoLIntegral_def]
    refine lintegral_congr_ae (hzero_ae.mono fun h hh0 ↦ ?_)
    dsimp only
    rw [← ENNReal.iSup_mul, hsup_ker hh0]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [(memLp_two_symmRearrFun u).coeFn_toLp,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (memLp_two_symmRearrFun u).coeFn_toLp] with x hx hxh
    simp only [Function.comp_apply] at hxh
    dsimp only [lpS, vS]
    rw [hxh, hx, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hrhs_le : (⨆ k : ℕ, ∫⁻ h : E, ENNReal.ofReal (cappedNormRpow b ((k : ℝ) + 1) h) *
        ∫⁻ x : E, ENNReal.ofReal ((v (x + h) - v x) ^ 2)) ≤ gagliardoLIntegral s u.toLp := by
    let u₀ : E → ℝ := (Lp.aestronglyMeasurable u.toLp).mk u.toLp
    let v₀ : E → ℝ := fun x ↦ |u₀ x|
    have hv₀_meas : Measurable v₀ := (Lp.aestronglyMeasurable u.toLp).measurable_mk.norm
    have hv_ae : v =ᵐ[volume] v₀ :=
      (Lp.aestronglyMeasurable u.toLp).ae_eq_mk.mono fun _ hx ↦ by dsimp only [v, v₀, u₀]; rw [hx]
    have hcongr_k : ∀ k : ℕ,
        (∫⁻ h : E, ENNReal.ofReal (cappedNormRpow b ((k : ℝ) + 1) h) *
          ∫⁻ x : E, ENNReal.ofReal ((v (x + h) - v x) ^ 2)) =
        ∫⁻ h : E, ENNReal.ofReal (cappedNormRpow b ((k : ℝ) + 1) h) *
          ∫⁻ x : E, ENNReal.ofReal ((v₀ (x + h) - v₀ x) ^ 2) := fun k ↦ by
      refine lintegral_congr fun h ↦ congrArg _ (lintegral_congr_ae ?_)
      filter_upwards [hv_ae,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hv_ae]
        with x hx hxh
      simp only [Function.comp_apply] at hxh
      rw [hxh, hx]
    simp_rw [hcongr_k]
    rw [← lintegral_iSup (hmeas_k v₀ hv₀_meas) (hmono_k v₀), gagliardoLIntegral_def]
    refine lintegral_mono_ae (hzero_ae.mono fun h hh0 ↦ ?_)
    rw [← ENNReal.iSup_mul, hsup_ker hh0]
    refine mul_le_mul_right (lintegral_mono_ae ?_) _
    filter_upwards [(Lp.aestronglyMeasurable u.toLp).ae_eq_mk,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (Lp.aestronglyMeasurable u.toLp).ae_eq_mk] with x hx hxh
    simp only [Function.comp_apply] at hxh
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, hxh, hx]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (v₀ (x + h) - v₀ x), ← sq_abs (u₀ (x + h) - u₀ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2
  rw [hlhs_eq]
  exact (iSup_mono fun k ↦ lintegral_capped_diff_symmRearrFun_le hs₀ (by positivity) u).trans
    hrhs_le

private theorem ennreal_le_of_mul_le_mul_left {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul] at h1

/-- Sobolev membership of `symmRearrFun u` for `0 < s < 1`. -/
theorem mem_sobolev_symmRearrFun {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (u : RealFracSobolev E s) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
        ((memLp_two_symmRearrFun u).toLp (symmRearrFun u)))) := by
  rw [memSobolev_iff_memLp_rpow_smul_fourier hs.le]
  set lpS : Lp ℝ 2 (volume : Measure E) := (memLp_two_symmRearrFun u).toLp (symmRearrFun u)
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp lpS)
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hs.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) = 0 := by
      ext ξ
      have hξ : ξ = 0 := Subsingleton.elim ξ 0
      simp [hξ, Real.zero_rpow hs.ne']
    rw [hzero]
    exact MemLp.zero
  · have hle_gag := gagliardoLIntegral_symmRearrLp_le hs u
    rw [gagliardoLIntegral_eq_mul_fourier hs hs₁ lpS,
      gagliardoLIntegral_eq_mul_fracSeminormSq hs hs₁ u] at hle_gag
    have hle_four :
        (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) ≤
          ENNReal.ofReal (fracSeminormSq u) :=
      ennreal_le_of_mul_le_mul_left (gagliardoConst_pos (E := E) s).ne'
        (gagliardoConst_ne_top hs hs₁) hle_gag
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    have hpt : ∀ ξ : E, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
      rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
    simp_rw [hpt]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hle_four.trans_lt ENNReal.ofReal_lt_top).ne

/-- **Symmetric decreasing (Schwarz) rearrangement in `RealFracSobolev E s`**: for `0 < s < 1`,
maps `u : RealFracSobolev E s` to the element `u.symmRearr hs hs₁ : RealFracSobolev E s` whose
`L²` representative is `symmRearrFun u`. -/
def symmRearr {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    RealFracSobolev E s :=
  ⟨(memLp_two_symmRearrFun u).toLp (symmRearrFun u), mem_sobolev_symmRearrFun hs hs₁ u⟩

/-- Definitional formula for `RealFracSobolev.symmRearr`. -/
theorem symmRearr_def {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    symmRearr hs hs₁ u =
      ⟨(memLp_two_symmRearrFun u).toLp (symmRearrFun u), mem_sobolev_symmRearrFun hs hs₁ u⟩ :=
  by rfl

/-- Underlying `L²` vector of `symmRearr hs hs₁ u`. -/
theorem symmRearr_toLp {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    (symmRearr hs hs₁ u).toLp = (memLp_two_symmRearrFun u).toLp (symmRearrFun u) :=
  by rfl

/-- The `L²` representative of `symmRearr hs hs₁ u` agrees almost everywhere with
`symmRearrFun u`. -/
theorem symmRearr_toLp_ae {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    ((symmRearr hs hs₁ u).toLp : E → ℝ) =ᵐ[volume] symmRearrFun u :=
  (memLp_two_symmRearrFun u).coeFn_toLp

/-- Preservation of the `L²` norm under `symmRearr`: `‖(symmRearr hs hs₁ u).toLp‖ = ‖u.toLp‖`.
-/
theorem norm_symmRearr_toLp {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    ‖(symmRearr hs hs₁ u).toLp‖ = ‖u.toLp‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  exact (eLpNorm_congr_ae (symmRearr_toLp_ae hs hs₁ u)).trans (eLpNorm_symmRearrFun u 2)

/-- **Fractional Pólya–Szegő inequality**: for `0 < s < 1` and `u : RealFracSobolev E s`,
symmetric decreasing rearrangement does not increase the homogeneous fractional seminorm squared:
`(symmRearr hs hs₁ u).fracSeminormSq ≤ u.fracSeminormSq`. -/
theorem fracSeminormSq_symmRearr_le {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (u : RealFracSobolev E s) :
    (symmRearr hs hs₁ u).fracSeminormSq ≤ u.fracSeminormSq := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ w : RealFracSobolev E s, fracSeminormSq w = 0 := fun w ↦ by
      rw [fracSeminormSq_eq_integral hs.le]
      refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
      have hξ : ξ = 0 := Subsingleton.elim ξ 0
      simp [hξ, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
    rw [hzero, hzero]
  · have hle_gag :
        gagliardoLIntegral s (symmRearr hs hs₁ u).toLp ≤ gagliardoLIntegral s u.toLp :=
      gagliardoLIntegral_symmRearrLp_le hs u
    rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs hs₁ (symmRearr hs hs₁ u),
      gagliardoLIntegral_eq_mul_fracSeminormSq hs hs₁ u] at hle_gag
    have hof := ennreal_le_of_mul_le_mul_left (gagliardoConst_pos (E := E) s).ne'
      (gagliardoConst_ne_top hs hs₁) hle_gag
    exact (ENNReal.ofReal_le_ofReal_iff (fracSeminormSq_nonneg u)).mp hof

/-- **Full `H^s` norm contraction under symmetric decreasing rearrangement**:
`‖symmRearr hs hs₁ u‖ ≤ ‖u‖` for `0 < s < 1`. -/
theorem norm_symmRearr_le {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    ‖symmRearr hs hs₁ u‖ ≤ ‖u‖ := by
  have hsq : ‖symmRearr hs hs₁ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, norm_symmRearr_toLp hs hs₁ u]
    linarith [fracSeminormSq_symmRearr_le hs hs₁ u]
  exact le_of_sq_le_sq hsq (norm_nonneg u)

end FractionalPolyaSzego

section RadialStraussDecay

/-- **Radial ball-volume Chebyshev inequality in `L^q(E)`**: for any nonnegative function
`f : E → ℝ` in `L^q(E)` (`0 < q`) that is radially nonincreasing away from the origin
(`∀ x ≠ 0, ∀ y, ‖x‖ ≤ ‖y‖ → f y ≤ f x`), every `x ≠ 0` satisfies
`f x ^ q * volume.real (ball 0 ‖x‖) ≤ ∫ y, |f y| ^ q`. -/
theorem rpow_mul_volume_ball_le_integral_rpow {f : E → ℝ} {q : ℝ} (hq : 0 < q)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_anti : ∀ x ≠ 0, ∀ y, ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    (hf_mem : MemLp f (ENNReal.ofReal q) volume) {x : E} (hx : x ≠ 0) :
    f x ^ q * volume.real (ball (0 : E) ‖x‖) ≤ ∫ y : E, |f y| ^ q := by
  have hint : Integrable (fun y : E ↦ |f y| ^ q) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
      (integrable_norm_rpow_iff hf_mem.aestronglyMeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top).mpr hf_mem
  have hzero_ae : ∀ᵐ y : E ∂volume.restrict (ball (0 : E) ‖x‖), y ≠ 0 := by
    have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
    exact ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure E)) 0))
  calc f x ^ q * volume.real (ball (0 : E) ‖x‖)
      = ∫ _ in ball (0 : E) ‖x‖, f x ^ q := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in ball (0 : E) ‖x‖, |f y| ^ q := by
          refine setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
            hint.integrableOn ?_
          filter_upwards [ae_restrict_mem measurableSet_ball, hzero_ae] with y hy hy0
          rw [mem_ball_zero_iff] at hy
          rw [abs_of_nonneg (hf_nn y)]
          exact Real.rpow_le_rpow (hf_nn x) (hf_anti y hy0 x hy.le) hq.le
    _ ≤ ∫ y : E, |f y| ^ q :=
          setIntegral_le_integral hint (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- **Radial Strauss-type `L^q` pointwise decay**: on a finite-dimensional real inner product space
`E` with `1 ≤ Module.finrank ℝ E`, for any nonnegative radially nonincreasing `f : E → ℝ` in
`L^q(E)` (`0 < q`), there exists `C > 0` such that `f x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / q)`
for every `x ≠ 0`. -/
theorem exists_radial_decay_of_memLp (hN : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {q : ℝ}
    (hq : 0 < q) (hf_nn : ∀ x, 0 ≤ f x) (hf_anti : ∀ x y : E, ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    (hf_mem : MemLp f (ENNReal.ofReal q) volume) :
    ∃ C > 0, ∀ x : E, x ≠ 0 → f x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / q) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (zero_lt_one.trans_le hN)
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set I : ℝ := ∫ y : E, |f y| ^ q
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let C : ℝ := ((I + 1) / volume.real (ball (0 : E) 1)) ^ q⁻¹
  refine ⟨C, Real.rpow_pos_of_pos (div_pos (by linarith) hω) _, fun x hx ↦ ?_⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hball := rpow_mul_volume_ball_le_integral_rpow hq hf_nn
    (fun z _ y hzy ↦ hf_anti z y hzy) hf_mem hx
  rw [(volume : Measure E).addHaar_real_ball_of_pos 0 hxpos] at hball
  have hfx_q : f x ^ q ≤ ((I + 1) / volume.real (ball (0 : E) 1)) * ‖x‖ ^ (-N) := by
    have hle_I1 : f x ^ q * (‖x‖ ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1)) ≤ I + 1 :=
      hball.trans (by linarith)
    rw [← le_div_iff₀ (by positivity)] at hle_I1
    refine hle_I1.trans_eq ?_
    rw [← Real.rpow_natCast ‖x‖ (Module.finrank ℝ E), Real.rpow_neg hxpos.le]
    dsimp only [N]
    field_simp [hω.ne']
  calc f x = (f x ^ q) ^ q⁻¹ := by
          rw [← Real.rpow_mul (hf_nn x), mul_inv_cancel₀ hq.ne', Real.rpow_one]
    _ ≤ (((I + 1) / volume.real (ball (0 : E) 1)) * ‖x‖ ^ (-N)) ^ q⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hf_nn x) _) hfx_q (inv_nonneg.mpr hq.le)
    _ = C * ‖x‖ ^ (-N / q) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hxpos.le,
            ← div_eq_mul_inv]

/-- Ball-volume Chebyshev bound for `symmRearrFun u`: for every `u : RealFracSobolev E s` and
`x ≠ 0`, `symmRearrFun u x ^ 2 * volume.real (ball 0 ‖x‖) ≤ ‖u.toLp‖ ^ 2`. -/
theorem symmRearrFun_sq_mul_volume_ball_le {s : ℝ} (u : RealFracSobolev E s) {x : E}
    (hx : x ≠ 0) :
    symmRearrFun u x ^ 2 * volume.real (ball (0 : E) ‖x‖) ≤ ‖u.toLp‖ ^ 2 := by
  have hm2 : MemLp (symmRearrFun u) (ENNReal.ofReal 2) volume := by
    simpa using memLp_two_symmRearrFun u
  have h1 := rpow_mul_volume_ball_le_integral_rpow two_pos (symmRearrFun_nonneg u)
    (fun z hz0 y hzy ↦ symmRearrFun_le_of_norm_le_of_ne_zero u hz0 hzy) hm2 hx
  rw [Real.rpow_two] at h1
  refine h1.trans_eq ?_
  have hnorm_eq : ‖(memLp_two_symmRearrFun u).toLp (symmRearrFun u)‖ = ‖u.toLp‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae (memLp_two_symmRearrFun u).coeFn_toLp).trans (eLpNorm_symmRearrFun u 2)
  rw [← hnorm_eq, norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def, RCLike.re_to_real]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_symmRearrFun u).coeFn_toLp] with y hy
  rw [hy, Real.rpow_two, sq_abs, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- **Radial Strauss-type `L²` pointwise decay for `symmRearrFun u`**: when
`1 ≤ Module.finrank ℝ E`, for every `u : RealFracSobolev E s` there exists `C > 0` such that
`symmRearrFun u x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / 2)` for every `x ≠ 0`. -/
theorem exists_radial_decay_symmRearrFun {s : ℝ} (hN : 1 ≤ Module.finrank ℝ E)
    (u : RealFracSobolev E s) :
    ∃ C > 0, ∀ x : E, x ≠ 0 →
      symmRearrFun u x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (zero_lt_one.trans_le hN)
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let C : ℝ := Real.sqrt ((‖u.toLp‖ ^ 2 + 1) / volume.real (ball (0 : E) 1))
  refine ⟨C, Real.sqrt_pos.mpr (div_pos (by positivity) hω), fun x hx ↦ ?_⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hball := symmRearrFun_sq_mul_volume_ball_le u hx
  rw [(volume : Measure E).addHaar_real_ball_of_pos 0 hxpos] at hball
  have hsq : symmRearrFun u x ^ 2 ≤
      ((‖u.toLp‖ ^ 2 + 1) / volume.real (ball (0 : E) 1)) * ‖x‖ ^ (-N) := by
    have hle : symmRearrFun u x ^ 2 * (‖x‖ ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1)) ≤
        ‖u.toLp‖ ^ 2 + 1 := hball.trans (by linarith)
    rw [← le_div_iff₀ (by positivity)] at hle
    refine hle.trans_eq ?_
    rw [← Real.rpow_natCast ‖x‖ (Module.finrank ℝ E), Real.rpow_neg hxpos.le]
    dsimp only [N]
    field_simp [hω.ne']
  have hrhs_sq : (C * ‖x‖ ^ (-N / 2)) ^ 2 =
      ((‖u.toLp‖ ^ 2 + 1) / volume.real (ball (0 : E) 1)) * ‖x‖ ^ (-N) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (‖x‖ ^ (-N / 2)) 2,
      ← Real.rpow_mul hxpos.le]
    congr 2; push_cast; ring
  exact le_of_sq_le_sq (hsq.trans_eq hrhs_sq.symm) (by positivity)

end RadialStraussDecay

section NonVacuityWitness

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: for `s = 1 / 2`, there exists a nonzero
`u : RealFracSobolev (EuclideanSpace ℝ (Fin 2)) (1 / 2)` supported outside the origin whose
symmetric decreasing rearrangement `u* = symmRearr ... u` is nonzero, preserves the `L²` norm,
contracts the fractional seminorm squared, and obeys `‖x‖⁻¹` radial pointwise decay. -/
theorem exists_nonzero_symmRearr_fin2 :
    let hs : (0 : ℝ) < 1 / 2 := by norm_num
    let hs₁ : (1 / 2 : ℝ) < 1 := by norm_num
    ∃ u : RealFracSobolev (EuclideanSpace ℝ (Fin 2)) (1 / 2),
      u ≠ 0 ∧ symmRearr hs hs₁ u ≠ 0 ∧
      ‖(symmRearr hs hs₁ u).toLp‖ = ‖u.toLp‖ ∧
      (symmRearr hs hs₁ u).fracSeminormSq ≤ u.fracSeminormSq ∧
      ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
        symmRearrFun u x ≤ C * ‖x‖ ^ (-1 : ℝ) := by
  intro hs hs₁
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
  obtain ⟨u, hu_ne, _, _, _⟩ :=
    exists_nonzero_supported_in_open (E := EuclideanSpace ℝ (Fin 2)) (s := 1 / 2)
      (Ω := ball x₀ 1) isOpen_ball ⟨x₀, mem_ball_self zero_lt_one⟩
  have huS_ne : symmRearr hs hs₁ u ≠ 0 := fun h0 ↦ by
    have hnorm := norm_symmRearr_toLp hs hs₁ u
    rw [h0, toLp_zero, norm_zero] at hnorm
    exact hu_ne (toLp_injective ((norm_eq_zero.mp hnorm.symm).trans toLp_zero.symm))
  obtain ⟨C, hC, hdec⟩ := exists_radial_decay_symmRearrFun
    (E := EuclideanSpace ℝ (Fin 2)) (s := 1 / 2) (by simp) u
  refine ⟨u, hu_ne, huS_ne, norm_symmRearr_toLp hs hs₁ u,
    fracSeminormSq_symmRearr_le hs hs₁ u, C, hC, fun x hx ↦ ?_⟩
  have h1 := hdec x hx
  rwa [finrank_euclideanSpace_fin, Nat.cast_ofNat,
    show -(2 : ℝ) / 2 = -1 by norm_num] at h1

end NonVacuityWitness

end TauCeti.RealFracSobolev
