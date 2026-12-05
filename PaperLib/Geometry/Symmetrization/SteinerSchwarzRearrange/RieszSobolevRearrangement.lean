module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Perimeter

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Real

/-!
# Symmetric Decreasing Rearrangement, Riesz–Sobolev, and Steiner Symmetrization

Reusable rearrangement and symmetrization inequalities on real normed and Euclidean spaces built on
`TauCeti.schwarzRearrangement` and `TauCeti.steinerSymmetrization` under standard Lean axioms:
layer-cake equimeasurability, Crandall–Tartar `Lᵖ` nonexpansivity, Lieb–Loss convex contraction,
Hardy–Littlewood inequality and centered-ball equality cases, 1D continuous Riesz–Sobolev
inequality, and Steiner diameter, parallel-body (`steinerSymmetrization_add_ball_subset`,
`volume_steinerSymmetrization_add_ball_le`), and perimeter contraction.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Topology
open ENNReal (ofReal)
open TauCeti (schwarzRearrangement steinerSymmetrization)
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace PaperLib.Geometry.RearrangePackingLaman

/-! ### Section 1: Layer-Cake Symmetric Decreasing Rearrangement and Equimeasurability -/
section LayerCake
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)

/-- Real-valued symmetric decreasing rearrangement of `u : E → ℝ` with respect to `μ`,
defined by truncating negative values via `ENNReal.ofReal`, applying `schwarzRearrangement`,
and mapping back to `ℝ` via `ENNReal.toReal` (which sends `∞` to `0`). -/
@[expose] def realSchwarzRearrangement (u : E → ℝ) (x : E) : ℝ :=
  (schwarzRearrangement μ (fun y ↦ ofReal (u y)) x).toReal

/-- Defining formula for `realSchwarzRearrangement`. -/
theorem realSchwarzRearrangement_def (u : E → ℝ) : realSchwarzRearrangement μ u =
    fun x ↦ (schwarzRearrangement μ (fun y ↦ ofReal (u y)) x).toReal := rfl

/-- Pointwise evaluation of `realSchwarzRearrangement`. -/
@[simp] theorem realSchwarzRearrangement_apply (u : E → ℝ) (x : E) :
    realSchwarzRearrangement μ u x =
      (schwarzRearrangement μ (fun y ↦ ofReal (u y)) x).toReal := rfl

/-- `realSchwarzRearrangement` is everywhere nonnegative. -/
theorem realSchwarzRearrangement_nonneg (u : E → ℝ) (x : E) :
    0 ≤ realSchwarzRearrangement μ u x := ENNReal.toReal_nonneg

/-- `realSchwarzRearrangement` is measurable. -/
@[fun_prop] theorem measurable_realSchwarzRearrangement [OpensMeasurableSpace E] (u : E → ℝ) :
    Measurable (realSchwarzRearrangement μ u) :=
  (TauCeti.measurable_schwarzRearrangement μ _).ennreal_toReal
variable [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- Layer-cake integral representation of Schwarz rearrangement via superlevel measures. -/
theorem layerCake_lintegral_schwarzRearrangement {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x, schwarzRearrangement μ f x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ofReal t < f x} := by
  rw [TauCeti.lintegral_schwarzRearrangement μ hf]
  simpa using TauCeti.lintegral_sub_eq_lintegral_measure_sdiff μ hf (g := fun _ ↦ 0)
    aemeasurable_const

/-- **Layer-cake symmetric decreasing rearrangement and equimeasurability.** -/
theorem layerCake_symmetricRearrangement_equimeasurable {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∀ t : ℝ≥0∞, μ {x | t < schwarzRearrangement μ f x} = μ {x | t < f x}) ∧
      (∫⁻ x, schwarzRearrangement μ f x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ofReal t < f x}) ∧
      (∀ p : ℝ, 0 < p → ∫⁻ x, schwarzRearrangement μ f x ^ p ∂μ = ∫⁻ x, f x ^ p ∂μ) ∧
      (∀ p : ℝ≥0∞, eLpNorm (schwarzRearrangement μ f) p μ = eLpNorm f p μ) :=
  ⟨TauCeti.addHaar_setOf_lt_schwarzRearrangement μ f, layerCake_lintegral_schwarzRearrangement μ hf,
    fun _ hp ↦ TauCeti.lintegral_rpow_schwarzRearrangement μ hf hp,
    TauCeti.eLpNorm_schwarzRearrangement μ hf⟩

private lemma ofReal_rSR_ae {u : E → ℝ} (hu : Integrable u μ) :
    (fun x ↦ ofReal (realSchwarzRearrangement μ u x)) =ᵐ[μ]
      schwarzRearrangement μ (fun y ↦ ofReal (u y)) :=
  hu.ae_schwarzRearrangement_ofReal_ne_top.mono fun _ ↦ ENNReal.ofReal_toReal

/-- Bochner integral preservation under `realSchwarzRearrangement`. -/
theorem integral_realSchwarzRearrangement {u : E → ℝ} (hu : Integrable u μ) (hu₀ : 0 ≤ᵐ[μ] u) :
    ∫ x, realSchwarzRearrangement μ u x ∂μ = ∫ x, u x ∂μ := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (realSchwarzRearrangement_def μ u ▸
    hu.toReal_schwarzRearrangement) (Eventually.of_forall (realSchwarzRearrangement_nonneg μ u))
  have h3 := (lintegral_congr_ae (ofReal_rSR_ae μ hu)).trans
    (TauCeti.lintegral_schwarzRearrangement μ hu.aemeasurable.ennreal_ofReal)
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (realSchwarzRearrangement_nonneg μ u))
    (integral_nonneg_of_ae hu₀)).1 (by rw [h1, h3, ofReal_integral_eq_lintegral_ofReal hu hu₀])

/-- `Lᵖ` seminorm preservation under `realSchwarzRearrangement`. -/
theorem eLpNorm_realSchwarzRearrangement {u : E → ℝ} (hu : Integrable u μ) (hu₀ : 0 ≤ᵐ[μ] u)
    (p : ℝ≥0∞) : eLpNorm (realSchwarzRearrangement μ u) p μ = eLpNorm u p μ := by
  rw [← eLpNorm_eNorm _ (measurable_realSchwarzRearrangement μ u).aestronglyMeasurable,
    ← eLpNorm_eNorm u hu.aestronglyMeasurable, eLpNorm_congr_ae ((ofReal_rSR_ae μ hu).mono fun x
      hx ↦ by dsimp only at hx; rw [Real.eNorm_eq_ofReal (realSchwarzRearrangement_nonneg μ u x),
        hx]), eLpNorm_congr_ae (hu₀.mono fun _ hx ↦ Real.eNorm_eq_ofReal hx)]
  exact TauCeti.eLpNorm_schwarzRearrangement μ hu.aemeasurable.ennreal_ofReal p
end LayerCake
private lemma ind_lt_flip {α : Type*} (u : α → ℝ≥0∞) (x : α) : (fun r : ℝ ↦
    {a | ofReal r < u a}.indicator (1 : α → ℝ≥0∞) x) = {r : ℝ | ofReal r < u x}.indicator 1 :=
  funext fun r ↦ by by_cases h : ofReal r < u x <;> simp [h]

private lemma meas_ind_lt_r {α : Type*} (u : α → ℝ≥0∞) (x : α) :
    Measurable fun r : ℝ ↦ {a | ofReal r < u a}.indicator (1 : α → ℝ≥0∞) x := by
  rw [ind_lt_flip]
  exact measurable_one.indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

private lemma layerCake_pointwise {α : Type*} (u : α → ℝ≥0∞) (z : α) :
    u z = ∫⁻ r in Ioi (0 : ℝ), {a | ofReal r < u a}.indicator 1 z := by
  have hm : MeasurableSet {r : ℝ | ofReal r < u z} :=
    (isOpen_lt ENNReal.continuous_ofReal continuous_const).measurableSet
  rw [ind_lt_flip, lintegral_indicator_one hm, Measure.restrict_apply hm]
  by_cases htop : u z = ∞; · simp [htop, ENNReal.ofReal_lt_top]
  have hu := ENNReal.ofReal_toReal htop
  rw [show {r : ℝ | ofReal r < u z} ∩ Ioi 0 = Ioo 0 (u z).toReal from ext fun r ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h2.le).1 (hu.symm ▸ h1)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hu ▸ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h1.le).2 h2, h1⟩⟩,
    Real.volume_Ioo, sub_zero, hu]

private lemma lintegral_mul_layerCake {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {g F : α → ℝ≥0∞} (hg : Measurable g) (hF : Measurable F) : ∫⁻ x, g x * F x ∂ν =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, {a | ofReal r < g a}.indicator 1 x * F x ∂ν := by
  have hm : Measurable fun p : α × ℝ ↦
      {q : α | ofReal p.2 < g q}.indicator (1 : α → ℝ≥0∞) p.1 * F p.1 := by
    rw [show (fun p : α × ℝ ↦ {q : α | ofReal p.2 < g q}.indicator (1 : α → ℝ≥0∞) p.1 * F p.1) =
      fun p ↦ {p : α × ℝ | ofReal p.2 < g p.1}.indicator 1 p * F p.1 from funext fun ⟨q, r⟩ ↦ by
      by_cases h : ofReal r < g q <;> simp [h]]
    exact (measurable_one.indicator (measurableSet_lt (ENNReal.measurable_ofReal.comp
      measurable_snd) (hg.comp measurable_fst))).mul (hF.comp measurable_fst)
  simp_rw [fun x : α ↦ show g x * F x = ∫⁻ r in Ioi (0 : ℝ),
      {a | ofReal r < g a}.indicator 1 x * F x by
    rw [lintegral_mul_const _ (meas_ind_lt_r g x), ← layerCake_pointwise g x]]
  exact lintegral_lintegral_swap hm.aemeasurable

/-! ### Section 2: `Lᵖ` Nonexpansivity and Lieb–Loss Convex Contraction -/
section ConvexContraction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Crandall–Tartar `Lᵖ` nonexpansivity of Schwarz rearrangement.** -/
theorem nonexpansive_lpContraction_rearrangement {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ edist (schwarzRearrangement μ f x) (schwarzRearrangement μ g x)) p μ ≤
      eLpNorm (fun x ↦ edist (f x) (g x)) p μ :=
  TauCeti.eLpNorm_edist_schwarzRearrangement_le μ hf hg hp

/-- Real-valued `Lᵖ` contraction of `realSchwarzRearrangement` for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_sub_realSchwarzRearrangement_le {u v : E → ℝ} (hu : Integrable u μ)
    (hv : Integrable v μ) (hu₀ : 0 ≤ᵐ[μ] u) (hv₀ : 0 ≤ᵐ[μ] v) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ realSchwarzRearrangement μ u x - realSchwarzRearrangement μ v x) p μ ≤
      eLpNorm (fun x ↦ u x - v x) p μ := by
  let S := realSchwarzRearrangement μ; let R := schwarzRearrangement μ
  have ed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : edist (ofReal a) (ofReal b) = ‖a - b‖ₑ := by
    rw [ENNReal.ofReal_eq_coe_nnreal ha, ENNReal.ofReal_eq_coe_nnreal hb, ENNReal.edist_coe]
    exact eDist_eq_eNorm_sub a b
  have hL : (fun x ↦ ‖(S u - S v) x‖ₑ) =ᵐ[μ] fun x ↦
      edist (R (fun y ↦ ofReal (u y)) x) (R (fun y ↦ ofReal (v y)) x) :=
    ((ofReal_rSR_ae μ hu).and (ofReal_rSR_ae μ hv)).mono fun x ⟨hxu, hxv⟩ ↦ by
      dsimp only at hxu hxv ⊢; rw [Pi.sub_apply, ← ed (realSchwarzRearrangement_nonneg μ u x)
        (realSchwarzRearrangement_nonneg μ v x), hxu, hxv]
  have hR : (fun x ↦ ‖(u - v) x‖ₑ) =ᵐ[μ] fun x ↦ edist (ofReal (u x)) (ofReal (v x)) :=
    (hu₀.and hv₀).mono fun x h ↦ by dsimp only at h ⊢; rw [Pi.sub_apply, ← ed h.1 h.2]
  change eLpNorm (S u - S v) p μ ≤ eLpNorm (u - v) p μ
  rw [← eLpNorm_eNorm _ ((measurable_realSchwarzRearrangement μ u).sub
      (measurable_realSchwarzRearrangement μ v)).aestronglyMeasurable, ← eLpNorm_eNorm _
    (hu.aestronglyMeasurable.sub hv.aestronglyMeasurable), eLpNorm_congr_ae hL, eLpNorm_congr_ae hR]
  exact nonexpansive_lpContraction_rearrangement μ hu.aemeasurable.ennreal_ofReal
    hv.aemeasurable.ennreal_ofReal hp

/-- **Truncated-difference (hinge) contraction.** -/
theorem lintegral_hinge_schwarzRearrangement_le {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (r : ℝ≥0∞) :
    ∫⁻ x, (schwarzRearrangement μ f x - schwarzRearrangement μ g x - r) ∂μ ≤
      ∫⁻ x, (f x - g x - r) ∂μ := by
  rw [show (fun x ↦ schwarzRearrangement μ f x - schwarzRearrangement μ g x - r) = fun x ↦
        (schwarzRearrangement μ f x - schwarzRearrangement μ (fun y ↦ g y + r) x) ^ (1 : ℝ) from
      funext fun x ↦ by rw [ENNReal.rpow_one, TauCeti.schwarzRearrangement_add_const, tsub_tsub],
    show (fun x ↦ f x - g x - r) = fun x ↦ (f x - (g x + r)) ^ (1 : ℝ) from
      funext fun x ↦ by rw [ENNReal.rpow_one, tsub_tsub]]
  exact TauCeti.lintegral_sub_rpow_schwarzRearrangement_le μ hf (hg.add_const r) le_rfl

private lemma indicator_ae_eq_of_set {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A A' : Set α} (hA : A =ᵐ[ν] A') : A.indicator (1 : α → ℝ≥0∞) =ᵐ[ν] A'.indicator 1 :=
  hA.mono fun _ hx ↦ by classical simp only [Set.indicator_apply, hx]

private lemma integral_le_of_lintegral_ofReal {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F G : α → ℝ} (hFm : AEStronglyMeasurable F ν) (hF0 : 0 ≤ᵐ[ν] F) (hGint : Integrable G ν)
    (hG0 : 0 ≤ᵐ[ν] G) (hle : ∫⁻ x, ofReal (F x) ∂ν ≤ ∫⁻ x, ofReal (G x) ∂ν) :
    ∫ x, F x ∂ν ≤ ∫ x, G x ∂ν := by
  have hR := (ofReal_integral_eq_lintegral_ofReal hGint hG0).symm
  have hFint : Integrable F ν := ⟨hFm, by rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae
    (hF0.mono fun _ hx ↦ Real.eNorm_eq_ofReal hx)]; exact hle.trans_lt (hR ▸ ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hFint hF0, hR] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hG0)).1 hle

private lemma lintegral_oneSided_convex_le {u v : E → ℝ} (hu : Integrable u μ)
    (hv : Integrable v μ) (hv₀ : 0 ≤ᵐ[μ] v) {φ : ℝ → ℝ} (hc : ConvexOn ℝ (Ici (0 : ℝ)) φ)
    (h0 : φ 0 = 0) (hnn : ∀ t ≥ 0, 0 ≤ φ t) :
    ∫⁻ x, ofReal (φ (max (realSchwarzRearrangement μ u x - realSchwarzRearrangement μ v x) 0)) ∂μ ≤
      ∫⁻ x, ofReal (φ (max (u x - v x) 0)) ∂μ := by
  let S := realSchwarzRearrangement μ
  have hdS : Measurable fun x ↦ max (S u x - S v x) 0 := ((measurable_realSchwarzRearrangement
    μ u).sub (measurable_realSchwarzRearrangement μ v)).max measurable_const
  have hd0 : AEMeasurable (fun x ↦ max (u x - v x) 0) μ :=
    (hu.aemeasurable.sub hv.aemeasurable).max aemeasurable_const
  have hcont : ContinuousOn φ (Ici 0) := hc.continuousOn_Ici <| Metric.continuousWithinAt_iff.2
    fun ε hε ↦ ⟨min 1 (ε / (φ 1 + 1)),
      lt_min one_pos (div_pos hε (by linarith [hnn 1 zero_le_one])), fun {y} hy0 hyδ ↦ by
      have hy' : y < min 1 (ε / (φ 1 + 1)) := by simpa [Real.dist_eq, abs_of_nonneg hy0] using hyδ
      have hcv := hc.2 (le_rfl : (0 : ℝ) ∈ Ici 0) (by norm_num : (1 : ℝ) ∈ Ici 0)
        (sub_nonneg.2 (hy'.trans_le (min_le_left _ _)).le) hy0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, h0] at hcv
      have := (lt_div_iff₀ (by linarith [hnn 1 zero_le_one])).1 (hy'.trans_le (min_le_right _ _))
      rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (hnn y hy0)]; nlinarith [hnn 1 zero_le_one]⟩
  let g (t : ℝ) : ℝ := if t ≤ 0 then 0 else derivWithin φ (Ioi t) t
  have hg_mono : Monotone g := fun a b hab ↦ by
    dsimp only [g]; split_ifs with ha hb hb; exacts [le_rfl, by
      push Not at hb; have h0d : 0 ≤ slope φ 0 b := by
        have := hnn b hb.le; rw [slope_def_field, sub_zero, h0, sub_zero]; positivity
      exact h0d.trans ((hc.slope_le_leftDeriv_of_mem_interior (le_rfl : (0 : ℝ) ∈ Ici 0)
        (by rw [interior_Ici]; exact hb) hb).trans (hc.leftDeriv_le_rightDeriv_of_mem_interior
        (by rw [interior_Ici]; exact hb))), by exfalso; linarith,
      (by simpa [interior_Ici] using hc.monotoneOn_rightDeriv : MonotoneOn
        (fun t ↦ derivWithin φ (Ioi t) t) (Ioi 0)) (not_le.1 ha) (not_le.1 hb) hab]
  have hg_nn (t : ℝ) : 0 ≤ g t := (by simp [g] : g (min 0 t) = 0) ▸ hg_mono (min_le_right 0 t)
  have hg_int (t : ℝ) : IntervalIntegrable g volume 0 t := (hg_mono.monotoneOn _).intervalIntegrable
  have hrep {w : E → ℝ} (hw_nn : ∀ x, 0 ≤ w x) (hw_m : AEMeasurable w μ) :
      ∫⁻ x, ofReal (φ (w x)) ∂μ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | 0 < t ∧ s < g t}.indicator 1 t * μ {a | t < w a} := by
    have hftc (r : ℝ) (hr : 0 ≤ r) : φ r = ∫ t in 0..r, g t := (eq_or_lt_of_le hr).elim
      (fun h ↦ by simp [← h, h0]) fun _ ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (hcont.mono (by
          rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)) (fun t ht ↦ by
          rw [min_eq_left hr, max_eq_right hr] at ht; simpa [g, not_le.2 ht.1] using
          hc.hasDerivWithinAt_rightDeriv_of_mem_interior (by rw [interior_Ici]; exact ht.1))
          (hg_int r), h0, sub_zero]
    simp_rw [fun x ↦ hftc (w x) (hw_nn x)]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hw_nn) hw_m (fun t _ ↦
        hg_int t) (Eventually.of_forall hg_nn), lintegral_congr (fun _ ↦ mul_comm _ _),
      lintegral_mul_layerCake hg_mono.measurable.ennreal_ofReal (Antitone.measurable fun _ _ h ↦
        measure_mono fun _ ha ↦ h.trans_lt ha)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦
      setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [show {a : ℝ | ofReal s < ofReal (g a)} = {a : ℝ | s < g a} from Set.ext fun _ ↦
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le, Set.indicator_apply, Set.indicator_apply]
    simp [ht]
  rw [hrep (fun _ ↦ le_max_right _ _) hdS.aemeasurable, hrep (fun _ ↦ le_max_right _ _) hd0]
  refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun s _ ↦ ?_)
  let T : Set ℝ := {t : ℝ | 0 < t ∧ s < g t}; by_cases hTne : T.Nonempty
  · set r := sInf T
    have heval {w : E → ℝ} (hw_m : AEMeasurable w μ) : ∫⁻ t in Ioi (0 : ℝ),
        T.indicator (1 : ℝ → ℝ≥0∞) t * μ {a | t < w a} = ∫⁻ x, ofReal (w x) - ofReal r ∂μ := by
      have hae : (fun t : ℝ ↦ T.indicator (1 : ℝ → ℝ≥0∞) t * μ {a | t < w a}) =ᵐ[
          volume.restrict (Ioi 0)] fun t ↦ μ ({a | ofReal t < ofReal (w a)} \
            {a | ofReal t < ofReal r}) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton r))] with t (ht0 : 0 < t) hne
        have hlt (y : ℝ) := ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le (q := y)
        rcases lt_or_gt_of_ne hne with htr | hrt
        · rw [Set.indicator_of_notMem fun htT ↦ htr.not_ge (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ htT),
            zero_mul, sdiff_eq_empty.2 (fun _ _ ↦ (hlt r).2 htr), measure_empty]
        · obtain ⟨t₀, ht₀, ht₀t⟩ := exists_lt_of_csInf_lt hTne hrt
          rw [Set.indicator_of_mem (show t ∈ T from ⟨ht₀.1.trans ht₀t, ht₀.2.trans_le
            (hg_mono ht₀t.le)⟩), Pi.one_apply, one_mul, show {a | ofReal t < ofReal (w a)} \
            {a | ofReal t < ofReal r} = {a | t < w a} from ext fun a ↦ by
            simp [hlt (w a), hlt r, hrt.not_gt]]
      rw [lintegral_congr_ae hae, ← TauCeti.lintegral_sub_eq_lintegral_measure_sdiff μ
        hw_m.ennreal_ofReal aemeasurable_const]
    have hsub (a b : ℝ) (hb : 0 ≤ b) :
        ofReal (max (a - b) 0) - ofReal r = ofReal a - ofReal b - ofReal r := by
      rcases le_total a b with h | h
      · rw [max_eq_right (sub_nonpos.2 h), ENNReal.ofReal_zero, zero_tsub,
          tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_tsub]
      · rw [max_eq_left (sub_nonneg.2 h), ENNReal.ofReal_sub _ hb]
    rw [heval hdS.aemeasurable, heval hd0, lintegral_congr_ae (((ofReal_rSR_ae μ hu).and
      (ofReal_rSR_ae μ hv)).mono fun x ⟨hxu, hxv⟩ ↦ (hsub _ _ (realSchwarzRearrangement_nonneg μ v
      x)).trans (by dsimp only at hxu hxv; rw [hxu, hxv])), lintegral_congr_ae (hv₀.mono fun x hxv ↦
      hsub _ _ hxv)]
    exact lintegral_hinge_schwarzRearrangement_le μ hu.aemeasurable.ennreal_ofReal
      hv.aemeasurable.ennreal_ofReal (ofReal r)
  · simp [show ∀ t, ¬ (0 < t ∧ s < g t) from fun t ht ↦ hTne ⟨t, ht⟩]

/-- **Lieb–Loss convex contraction (Theorem 3.5), Lebesgue integral form.** -/
theorem lintegral_convex_sub_schwarzRearrangement_le {u v : E → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) (hu₀ : 0 ≤ᵐ[μ] u) (hv₀ : 0 ≤ᵐ[μ] v)
    {J : ℝ → ℝ} (hJ : ConvexOn ℝ univ J) (hJ0 : J 0 = 0) (hJnn : ∀ t, 0 ≤ J t) :
    ∫⁻ x, ofReal (J (realSchwarzRearrangement μ u x - realSchwarzRearrangement μ v x)) ∂μ ≤
      ∫⁻ x, ofReal (J (u x - v x)) ∂μ := by
  have hsplit (a b : ℝ) : ofReal (J (a - b)) =
      ofReal (J (max (a - b) 0)) + ofReal (J (-max (b - a) 0)) := by
    rcases le_total b a with h | h <;> simp [h, hJ0]
  have hcontJ : Continuous J := by
    simpa [interior_univ, continuousOn_univ] using hJ.continuousOn_interior
  have hm1 : Measurable fun x ↦ ofReal (J (max (realSchwarzRearrangement μ u x -
      realSchwarzRearrangement μ v x) 0)) := (hcontJ.measurable.comp
    (((measurable_realSchwarzRearrangement μ u).sub (measurable_realSchwarzRearrangement μ v)).max
      measurable_const)).ennreal_ofReal
  have hm2 : AEMeasurable (fun x ↦ ofReal (J (max (u x - v x) 0))) μ :=
    (hcontJ.measurable.comp_aemeasurable ((hu.aemeasurable.sub hv.aemeasurable).max
      aemeasurable_const)).ennreal_ofReal
  simp_rw [hsplit]; rw [lintegral_add_left hm1, lintegral_add_left' hm2]
  exact add_le_add (lintegral_oneSided_convex_le μ hu hv hv₀ (hJ.subset (subset_univ _)
    (convex_Ici 0)) hJ0 fun t _ ↦ hJnn t) (lintegral_oneSided_convex_le μ hv hu hu₀
    ((hJ.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)).subset (subset_univ _) (convex_Ici 0))
    (by simp [hJ0]) fun t _ ↦ hJnn (-t))

/-- **Lieb–Loss convex contraction (Theorem 3.5), Bochner integral form.** -/
theorem integral_convex_sub_realSchwarzRearrangement_le {u v : E → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) (hu₀ : 0 ≤ᵐ[μ] u) (hv₀ : 0 ≤ᵐ[μ] v)
    {J : ℝ → ℝ} (hJ : ConvexOn ℝ univ J) (hJ0 : J 0 = 0) (hJnn : ∀ t, 0 ≤ J t)
    (hJint : Integrable (fun x ↦ J (u x - v x)) μ) :
    ∫ x, J (realSchwarzRearrangement μ u x - realSchwarzRearrangement μ v x) ∂μ ≤
      ∫ x, J (u x - v x) ∂μ :=
  integral_le_of_lintegral_ofReal ((by simpa [interior_univ, continuousOn_univ] using
    hJ.continuousOn_interior : Continuous J).measurable.comp ((measurable_realSchwarzRearrangement
      μ u).sub (measurable_realSchwarzRearrangement μ v))).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ hJnn _) hJint (Eventually.of_forall fun _ ↦ hJnn _)
    (lintegral_convex_sub_schwarzRearrangement_le μ hu hv hu₀ hv₀ hJ hJ0 hJnn)
end ConvexContraction

/-! ### Section 3: Hardy–Littlewood Rearrangement Inequality and Equality Characterization -/
private lemma setOf_zero_lt_ind {α : Type*} (Z : Set α) :
    {x : α | (0 : ℝ≥0∞) < Z.indicator (fun _ ↦ (1 : ℝ≥0∞)) x} = Z :=
  ext fun x ↦ by by_cases hx : x ∈ Z <;> simp [hx]

private lemma setOf_zero_lt_schwarz {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (Z : Set E) :
    {x : E | (0 : ℝ≥0∞) < schwarzRearrangement μ (Z.indicator fun _ ↦ (1 : ℝ≥0∞)) x} =
      {x : E | μ (ball (0 : E) ‖x‖) < μ Z} := by
  ext x; rw [mem_ofPred_eq, TauCeti.schwarzRearrangement_indicator, mem_ofPred_eq]
  by_cases hx : μ (ball (0 : E) ‖x‖) < μ Z <;> simp [hx]
section HardyLittlewood
private lemma lintegral_ind_mul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * A.indicator (fun _ ↦ 1) x ∂ν = ν (B ∩ A) := by
  rw [show (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * A.indicator (fun _ ↦ 1) x) =
      (B ∩ A).indicator 1 from funext fun x ↦ by classical by_cases hb : x ∈ B <;>
        by_cases ha : x ∈ A <;> simp [hb, ha], lintegral_indicator_one (hB.inter hA)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Hardy–Littlewood rearrangement inequality.** -/
theorem hardyLittlewood_rearrangement_integral_le {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) : ∫⁻ x, f x * g x ∂μ ≤
      ∫⁻ x, schwarzRearrangement μ f x * schwarzRearrangement μ g x ∂μ :=
  TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul μ hf hg

/-- **Hardy–Littlewood rearrangement inequality**, real Bochner integral form. -/
theorem hardyLittlewood_real_integral_le {u v : E → ℝ} (hu : Integrable u μ)
    (hv : Integrable v μ) (hu₀ : 0 ≤ᵐ[μ] u) (hv₀ : 0 ≤ᵐ[μ] v) (hprod : Integrable (fun x ↦
      realSchwarzRearrangement μ u x * realSchwarzRearrangement μ v x) μ) : ∫ x, u x * v x ∂μ ≤
      ∫ x, realSchwarzRearrangement μ u x * realSchwarzRearrangement μ v x ∂μ := by
  have hR : (fun x ↦ ofReal (realSchwarzRearrangement μ u x * realSchwarzRearrangement μ v x)) =ᵐ[μ]
      fun x ↦ schwarzRearrangement μ (fun y ↦ ofReal (u y)) x *
        schwarzRearrangement μ (fun y ↦ ofReal (v y)) x :=
    ((ofReal_rSR_ae μ hu).and (ofReal_rSR_ae μ hv)).mono fun x ⟨hxu, hxv⟩ ↦ by
      dsimp only at hxu hxv ⊢; rw [ENNReal.ofReal_mul (realSchwarzRearrangement_nonneg μ u x),
        hxu, hxv]
  refine integral_le_of_lintegral_ofReal (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    ((hu₀.and hv₀).mono fun _ h ↦ mul_nonneg h.1 h.2) hprod (Eventually.of_forall fun _ ↦
      mul_nonneg (realSchwarzRearrangement_nonneg μ _ _) (realSchwarzRearrangement_nonneg μ _ _)) ?_
  rw [lintegral_congr_ae (hu₀.mono fun _ h ↦ ENNReal.ofReal_mul h), lintegral_congr_ae hR]
  exact hardyLittlewood_rearrangement_integral_le μ hu.aemeasurable.ennreal_ofReal
    hv.aemeasurable.ennreal_ofReal

private lemma lintegral_schwarz_ind_mul {A B : Set E} :
    ∫⁻ x, schwarzRearrangement μ (B.indicator fun _ ↦ (1 : ℝ≥0∞)) x *
        schwarzRearrangement μ (A.indicator fun _ ↦ (1 : ℝ≥0∞)) x ∂μ = min (μ B) (μ A) := by
  rw [TauCeti.schwarzRearrangement_indicator, TauCeti.schwarzRearrangement_indicator]
  have hmb : Measurable fun x : E ↦ μ (ball (0 : E) ‖x‖) := (Monotone.measurable
    (f := fun r : ℝ ↦ μ (ball (0 : E) r)) fun _ _ h ↦ measure_mono (ball_subset_ball h)).comp
    measurable_norm
  rw [lintegral_ind_mul μ (measurableSet_lt hmb measurable_const) (measurableSet_lt hmb
    measurable_const), ← setOf_zero_lt_schwarz μ B, ← setOf_zero_lt_schwarz μ A,
    TauCeti.addHaar_inter_setOf_lt_schwarzRearrangement, setOf_zero_lt_ind, setOf_zero_lt_ind]

private lemma add_eq_iff_zero {a b c : ℝ≥0∞} (hc : c ≠ ∞) (h : a + b = c) : a = c ↔ b = 0 :=
  ⟨fun heq ↦ by rw [heq] at h; exact (ENNReal.add_right_inj hc).1 (h.trans (add_zero _).symm),
    fun h0 ↦ by rw [h0, add_zero] at h; exact h⟩

/-- **Hardy–Littlewood equality characterization for a centered ball indicator (`μ A ≤ μ B`).** -/
theorem hardyLittlewood_ball_indicator_eq_iff_le {R : ℝ} {A : Set E} (hA : MeasurableSet A)
    (hfin : μ A ≠ ∞) (hle : μ A ≤ μ (ball (0 : E) R)) :
    (∫⁻ x, (ball (0 : E) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * A.indicator (fun _ ↦ 1) x ∂μ =
      ∫⁻ x, schwarzRearrangement μ ((ball (0 : E) R).indicator fun _ ↦ 1) x *
        schwarzRearrangement μ (A.indicator fun _ ↦ 1) x ∂μ) ↔ μ (A \ ball (0 : E) R) = 0 := by
  rw [lintegral_ind_mul μ hA measurableSet_ball, lintegral_schwarz_ind_mul μ, min_eq_right hle,
    inter_comm]
  exact add_eq_iff_zero hfin (measure_inter_add_sdiff (t := ball (0 : E) R) A measurableSet_ball)

/-- **Hardy–Littlewood equality characterization for a centered ball indicator (`μ B ≤ μ A`).** -/
theorem hardyLittlewood_ball_indicator_eq_iff_ge {R : ℝ} {A : Set E} (hA : MeasurableSet A)
    (hle : μ (ball (0 : E) R) ≤ μ A) :
    (∫⁻ x, (ball (0 : E) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * A.indicator (fun _ ↦ 1) x ∂μ =
      ∫⁻ x, schwarzRearrangement μ ((ball (0 : E) R).indicator fun _ ↦ 1) x *
        schwarzRearrangement μ (A.indicator fun _ ↦ 1) x ∂μ) ↔ μ (ball (0 : E) R \ A) = 0 := by
  rw [lintegral_ind_mul μ hA measurableSet_ball, lintegral_schwarz_ind_mul μ, min_eq_left hle]
  exact add_eq_iff_zero (measure_ball_lt_top (μ := μ)).ne
    (measure_inter_add_sdiff (t := A) (ball (0 : E) R) hA)

/-- **Strict Hardy–Littlewood gap witness on `ℝ`.** -/
theorem exists_strict_hardyLittlewood_gap : ∃ f g : ℝ → ℝ≥0∞, Measurable f ∧ Measurable g ∧
    ∫⁻ x, f x * g x < ∫⁻ x, schwarzRearrangement volume f x * schwarzRearrangement volume g x := by
  refine ⟨(Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1), (Ioo (2 : ℝ) 3).indicator (fun _ ↦ 1),
    measurable_const.indicator measurableSet_Ioo, measurable_const.indicator measurableSet_Ioo, ?_⟩
  rw [lintegral_ind_mul volume measurableSet_Ioo measurableSet_Ioo, lintegral_schwarz_ind_mul,
    show Ioo (0 : ℝ) 1 ∩ Ioo 2 3 = ∅ from eq_empty_iff_forall_notMem.2 fun _ ⟨h1, h2⟩ ↦ by
      linarith [h1.2, h2.1], measure_empty, Real.volume_Ioo, Real.volume_Ioo]; norm_num
end HardyLittlewood

/-! ### Section 4: One-Dimensional Continuous Riesz–Sobolev Inequalities -/
section RieszSobolev1D

private def tripleInt (A B C : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x * B.indicator 1 y * C.indicator 1 (x - y)

private lemma tripleInt_congr_ae {A A' B B' C C' : Set ℝ}
    (hA : A =ᵐ[volume] A') (hB : B =ᵐ[volume] B') (hC : C =ᵐ[volume] C') :
    tripleInt A B C = tripleInt A' B' C' :=
  lintegral_congr_ae ((indicator_ae_eq_of_set hA).mono fun x hxA ↦ lintegral_congr_ae <| by
    filter_upwards [indicator_ae_eq_of_set hB, (Measure.measurePreserving_sub_left
      (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp (indicator_ae_eq_of_set hC)]
      with _ hyB hyC; dsimp only [Function.comp_apply] at hyC; rw [hxA, hyB, hyC])

private lemma tripleInt_mono {A A' B B' C C' : Set ℝ} (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') :
    tripleInt A B C ≤ tripleInt A' B' C' := lintegral_mono fun _ ↦ lintegral_mono fun _ ↦
  mul_le_mul' (mul_le_mul' (Set.indicator_le_indicator_of_subset hA (fun _ ↦ zero_le) _)
    (Set.indicator_le_indicator_of_subset hB (fun _ ↦ zero_le) _))
    (Set.indicator_le_indicator_of_subset hC (fun _ ↦ zero_le) _)

private lemma tripleInt_add_of_pt {A B C A₁ B₁ C₁ A₂ B₂ C₂ : Set ℝ} (hA₁ : MeasurableSet A₁)
    (hB₁ : MeasurableSet B₁) (hC₁ : MeasurableSet C₁)
    (hpt : ∀ x y : ℝ, A.indicator (1 : ℝ → ℝ≥0∞) x * B.indicator 1 y * C.indicator 1 (x - y) =
      A₁.indicator 1 x * B₁.indicator 1 y * C₁.indicator 1 (x - y) +
      A₂.indicator 1 x * B₂.indicator 1 y * C₂.indicator 1 (x - y)) :
    tripleInt A B C = tripleInt A₁ B₁ C₁ + tripleInt A₂ B₂ C₂ := by
  have hm₁ : Measurable fun p : ℝ × ℝ ↦ A₁.indicator (1 : ℝ → ℝ≥0∞) p.1 * B₁.indicator 1 p.2 *
      C₁.indicator 1 (p.1 - p.2) := (((measurable_const.indicator hA₁).comp measurable_fst).mul
    ((measurable_const.indicator hB₁).comp measurable_snd)).mul
    ((measurable_const.indicator hC₁).comp (measurable_fst.sub measurable_snd))
  unfold tripleInt
  simp_rw [fun x ↦ show (∫⁻ y : ℝ, A.indicator 1 x * B.indicator 1 y * C.indicator 1 (x - y)) =
      (∫⁻ y : ℝ, A₁.indicator 1 x * B₁.indicator 1 y * C₁.indicator 1 (x - y)) +
      (∫⁻ y : ℝ, A₂.indicator 1 x * B₂.indicator 1 y * C₂.indicator 1 (x - y)) by
    simp_rw [hpt x]; exact lintegral_add_left (hm₁.comp (measurable_const.prodMk measurable_id)) _]
  exact lintegral_add_left hm₁.lintegral_prod_right' _

private lemma tripleInt_union_left {A₁ A₂ B C : Set ℝ} (h1 : MeasurableSet A₁)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hd : Disjoint A₁ A₂) :
    tripleInt (A₁ ∪ A₂) B C = tripleInt A₁ B C + tripleInt A₂ B C :=
  tripleInt_add_of_pt h1 hB hC fun _ _ ↦ by rw [Set.indicator_union_of_disjoint hd]; dsimp; ring

private lemma tripleInt_union_mid {A B₁ B₂ C : Set ℝ} (hA : MeasurableSet A)
    (h1 : MeasurableSet B₁) (hC : MeasurableSet C) (hd : Disjoint B₁ B₂) :
    tripleInt A (B₁ ∪ B₂) C = tripleInt A B₁ C + tripleInt A B₂ C :=
  tripleInt_add_of_pt hA h1 hC fun _ _ ↦ by rw [Set.indicator_union_of_disjoint hd]; dsimp; ring

private lemma tripleInt_union_right {A B C₁ C₂ : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h1 : MeasurableSet C₁) (hd : Disjoint C₁ C₂) :
    tripleInt A B (C₁ ∪ C₂) = tripleInt A B C₁ + tripleInt A B C₂ :=
  tripleInt_add_of_pt hA hB h1 fun _ _ ↦ by rw [Set.indicator_union_of_disjoint hd]; dsimp; ring

private lemma tripleInt_univ_one {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    tripleInt A B univ = volume A * volume B ∧ tripleInt A univ B = volume A * volume B ∧
      tripleInt univ A B = volume A * volume B := by
  have hm : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hA
  have hn : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hB
  refine ⟨?_, ?_, ?_⟩ <;> simp only [tripleInt, Set.indicator_univ, Pi.one_apply, mul_one, one_mul]
  · simp_rw [lintegral_const_mul _ hn, lintegral_indicator_one hB, lintegral_mul_const _ hm,
      lintegral_indicator_one hA]
  · rw [lintegral_congr fun x ↦ by
      have hmx : Measurable fun y : ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (x - y) :=
        hn.comp (measurable_const.sub measurable_id)
      rw [lintegral_const_mul _ hmx, (Measure.measurePreserving_sub_left volume x).lintegral_comp
        hn, lintegral_indicator_one hB], lintegral_mul_const _ hm, lintegral_indicator_one hA]
  · rw [lintegral_lintegral_swap ((hm.comp measurable_snd).mul
        (hn.comp (measurable_fst.sub measurable_snd))).aemeasurable, lintegral_congr fun y ↦ by
      have hmy : Measurable fun x : ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (x - y) :=
        hn.comp (measurable_id.sub measurable_const)
      rw [lintegral_const_mul _ hmy, (measurePreserving_sub_right volume y).lintegral_comp hn,
        lintegral_indicator_one hB], lintegral_mul_const _ hm, lintegral_indicator_one hA]

private lemma tripleInt_perturb {A A' B B' C C' : Set ℝ} (hA : MeasurableSet A)
    (hA' : MeasurableSet A') (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (hC : MeasurableSet C) (hC' : MeasurableSet C') : tripleInt A B C ≤ tripleInt A' B' C' +
      (volume (A \ A') * volume B + volume (B \ B') * volume C + volume (C \ C') * volume A') := by
  classical
  have sd (X X' : Set ℝ) : X ⊆ X' ∪ (X \ X') := fun x h ↦ by by_cases x ∈ X' <;> simp_all
  have h1 : tripleInt A B C ≤ tripleInt A' B C + volume (A \ A') * volume B :=
    (tripleInt_mono (sd A A') .rfl .rfl).trans <| by
      rw [tripleInt_union_left hA' hB hC disjoint_sdiff_self_right]
      exact add_le_add_right ((tripleInt_mono .rfl .rfl (subset_univ _)).trans_eq
        (tripleInt_univ_one (hA.diff hA') hB).1) _
  have h2 : tripleInt A' B C ≤ tripleInt A' B' C + volume (B \ B') * volume C :=
    (tripleInt_mono .rfl (sd B B') .rfl).trans <| by
      rw [tripleInt_union_mid hA' hB' hC disjoint_sdiff_self_right]
      exact add_le_add_right ((tripleInt_mono (subset_univ _) .rfl .rfl).trans_eq
        (tripleInt_univ_one (hB.diff hB') hC).2.2) _
  have h3 : tripleInt A' B' C ≤ tripleInt A' B' C' + volume (C \ C') * volume A' :=
    (tripleInt_mono .rfl .rfl (sd C C')).trans <| by
      rw [tripleInt_union_right hA' hB' hC' disjoint_sdiff_self_right]
      exact add_le_add_right (((tripleInt_mono .rfl (subset_univ _) .rfl).trans_eq
        (tripleInt_univ_one hA' (hC.diff hC')).2.1).trans_eq (mul_comm _ _)) _
  exact ((h1.trans (add_le_add h2 le_rfl)).trans
    (add_le_add (add_le_add h3 le_rfl) le_rfl)).trans_eq (by ring)

private def triKernel (β γ w : ℝ) : ℝ := max 0 (min (min (2 * β) (2 * γ)) (β + γ - |w|))

private lemma tripleInt_Ioo (a b c : ℝ) {α β γ : ℝ} (hα : 0 ≤ α) :
    tripleInt (Ioo (a - α) (a + α)) (Ioo (b - β) (b + β)) (Ioo (c - γ) (c + γ)) =
      ofReal (∫ w in (a - b - c) - α..(a - b - c) + α, triKernel β γ w) := by
  have hinner (x : ℝ) : ∫⁻ y : ℝ, (Ioo (b - β) (b + β)).indicator (1 : ℝ → ℝ≥0∞) y *
      (Ioo (c - γ) (c + γ)).indicator 1 (x - y) = ofReal (triKernel β γ (x - b - c)) := by
    have hpt : (fun y : ℝ ↦ (Ioo (b - β) (b + β)).indicator (1 : ℝ → ℝ≥0∞) y *
        (Ioo (c - γ) (c + γ)).indicator 1 (x - y)) =
        (Ioo (max (b - β) (x - c - γ)) (min (b + β) (x - c + γ))).indicator 1 := by
      ext y; have heq : y ∈ Ioo (max (b - β) (x - c - γ)) (min (b + β) (x - c + γ)) ↔
          y ∈ Ioo (b - β) (b + β) ∧ x - y ∈ Ioo (c - γ) (c + γ) := by
        simp only [mem_Ioo, max_lt_iff, lt_min_iff]; constructor <;>
          rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
      rw [Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
      by_cases h1 : y ∈ Ioo (b - β) (b + β) <;>
        by_cases h2 : x - y ∈ Ioo (c - γ) (c + γ) <;> simp [heq, h1, h2]
    rw [hpt, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo,
      show min (b + β) (x - c + γ) - max (b - β) (x - c - γ) =
        min (min (2 * β) (2 * γ)) (β + γ - |x - b - c|) by
          rcases le_total 0 (x - b - c) with hw | hw <;> [rw [abs_of_nonneg hw];
            rw [abs_of_nonpos hw]] <;> simp only [min_def, max_def] <;> split_ifs <;> linarith]
    simp [triKernel]
  unfold tripleInt
  simp_rw [fun x : ℝ ↦ show (∫⁻ y : ℝ, (Ioo (a - α) (a + α)).indicator (1 : ℝ → ℝ≥0∞) x *
      (Ioo (b - β) (b + β)).indicator 1 y * (Ioo (c - γ) (c + γ)).indicator 1 (x - y)) =
      (Ioo (a - α) (a + α)).indicator (fun x ↦ ofReal (triKernel β γ (x - b - c))) x by
    by_cases hx : x ∈ Ioo (a - α) (a + α) <;> simp [hx, hinner x],
    lintegral_indicator measurableSet_Ioo]
  have hint : IntegrableOn (fun x : ℝ ↦ triKernel β γ (x - b - c)) (Ioo (a - α) (a + α)) volume :=
    (((continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))).comp
      ((continuous_id.sub continuous_const).sub continuous_const)).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ le_max_left _ _),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    show (fun x : ℝ ↦ triKernel β γ (x - b - c)) = fun x ↦ triKernel β γ (x - (b + c)) from
      funext fun _ ↦ by ring_nf, intervalIntegral.integral_comp_sub_right (triKernel β γ) (b + c)]
  congr 2 <;> ring

private lemma triConv_le_of_abs_le (β γ : ℝ) {α z₁ z₂ : ℝ} (hα : 0 ≤ α) (hz : |z₁| ≤ |z₂|) :
    (∫ w in z₂ - α..z₂ + α, triKernel β γ w) ≤ ∫ w in z₁ - α..z₁ + α, triKernel β γ w := by
  have habs_eq (z : ℝ) : (∫ w in |z| - α..|z| + α, triKernel β γ w) =
      ∫ w in z - α..z + α, triKernel β γ w := by
    rcases le_total 0 z with h | h; · rw [abs_of_nonneg h]
    · have hc := intervalIntegral.integral_comp_neg (f := triKernel β γ) (a := z - α) (b := z + α)
      simp_rw [show ∀ w, triKernel β γ (-w) = triKernel β γ w from fun _ ↦ by simp [triKernel]]
        at hc
      rw [abs_of_nonpos h, show -z - α = -(z + α) by ring, show -z + α = -(z - α) by ring]
      exact hc.symm
  rw [← habs_eq z₁, ← habs_eq z₂]; set u := |z₁|; set v := |z₂|
  have hc : Continuous (triKernel β γ) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (u - α) (v - α)) (hc.intervalIntegrable (v - α) (u + α))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (v - α) (u + α)) (hc.intervalIntegrable (u + α) (v + α))
  have hshift := intervalIntegral.integral_comp_add_right (triKernel β γ) (2 * α)
    (a := u - α) (b := v - α)
  rw [show u - α + 2 * α = u + α by ring, show v - α + 2 * α = v + α by ring] at hshift
  have hsub := intervalIntegral.integral_sub (μ := volume) (a := u - α) (b := v - α)
    (hc.intervalIntegrable _ _)
    ((hc.comp (continuous_id.add (continuous_const (y := 2 * α)))).intervalIntegrable _ _)
  dsimp only [Function.comp_def, id_eq, Pi.add_apply] at hsub
  have hnn : 0 ≤ ∫ w in u - α..v - α, (triKernel β γ w - triKernel β γ (w + 2 * α)) :=
    intervalIntegral.integral_nonneg (by linarith) fun w hw ↦ sub_nonneg.2 <| max_le_max_left 0 <|
      min_le_min_left _ <| sub_le_sub_left (by
        have hw0 : 0 ≤ w + 2 * α := by linarith [abs_nonneg z₁, hw.1]
        rw [abs_of_nonneg hw0]; exact abs_le.2 ⟨by linarith [abs_nonneg z₁, hw.1], by linarith⟩) _
  change (∫ w in u - α..v - α, triKernel β γ w - triKernel β γ (w + 2 * α)) = _ at hsub; linarith

private def slidePt (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - t * ((p.1 + p.2) / 2), p.2 - t * ((p.1 + p.2) / 2))

private lemma tripleInt_slidePt_le (p q s : ℝ × ℝ) (hp : p.1 < p.2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : tripleInt (Ioo p.1 p.2) (Ioo q.1 q.2) (Ioo s.1 s.2) ≤ tripleInt
      (Ioo (slidePt t p).1 (slidePt t p).2) (Ioo (slidePt t q).1 (slidePt t q).2)
      (Ioo (slidePt t s).1 (slidePt t s).2) := by
  have hIoo (u : ℝ) (r : ℝ × ℝ) : Ioo (slidePt u r).1 (slidePt u r).2 =
      Ioo ((1 - u) * ((r.1 + r.2) / 2) - (r.2 - r.1) / 2)
        ((1 - u) * ((r.1 + r.2) / 2) + (r.2 - r.1) / 2) := by congr 1 <;> dsimp [slidePt] <;> ring
  have h0 (r : ℝ × ℝ) : Ioo r.1 r.2 = Ioo (slidePt 0 r).1 (slidePt 0 r).2 := by simp [slidePt]
  rw [h0 p, h0 q, h0 s, hIoo 0 p, hIoo 0 q, hIoo 0 s, hIoo t p, hIoo t q, hIoo t s,
    tripleInt_Ioo _ _ _ (by linarith), tripleInt_Ioo _ _ _ (by linarith)]
  refine ENNReal.ofReal_le_ofReal (triConv_le_of_abs_le _ _ (by linarith) ?_)
  rw [show (1 - t) * ((p.1 + p.2) / 2) - (1 - t) * ((q.1 + q.2) / 2) - (1 - t) *
      ((s.1 + s.2) / 2) = (1 - t) * ((1 - 0) * ((p.1 + p.2) / 2) - (1 - 0) * ((q.1 + q.2) / 2) -
      (1 - 0) * ((s.1 + s.2) / 2)) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

private def ValidIntervals (L : List (ℝ × ℝ)) : Prop :=
  L.Pairwise (fun p q ↦ p.2 < q.1) ∧ ∀ p ∈ L, p.1 < p.2

private def intervalUnion (L : List (ℝ × ℝ)) : Set ℝ := ⋃ p ∈ L, Ioo p.1 p.2

private lemma measurableSet_intervalUnion (L : List (ℝ × ℝ)) : MeasurableSet (intervalUnion L) := by
  induction L with | nil => simp [intervalUnion] | cons _ _ ih =>
    simpa [intervalUnion] using measurableSet_Ioo.union ih

private lemma fold_intervalUnion (F : Set ℝ → ℝ≥0∞) (h0 : F ∅ = 0)
    (hadd : ∀ U V, MeasurableSet U → MeasurableSet V → Disjoint U V → F (U ∪ V) = F U + F V) :
    ∀ {X : List (ℝ × ℝ)}, X.Pairwise (fun p q ↦ p.2 ≤ q.1) →
      F (intervalUnion X) = (X.map fun p ↦ F (Ioo p.1 p.2)).sum
  | [], _ => by simpa [intervalUnion] using h0
  | p :: r, hX => by
    have hpw := List.pairwise_cons.1 hX
    have hd : Disjoint (Ioo p.1 p.2) (intervalUnion r) := Set.disjoint_left.2 fun _ hx1 hx2 ↦
      let ⟨q, hqr, hxq⟩ := mem_iUnion₂.1 hx2; by linarith [hx1.2, hpw.1 q hqr, hxq.1]
    rw [show intervalUnion (p :: r) = Ioo p.1 p.2 ∪ intervalUnion r by simp [intervalUnion],
      hadd _ _ measurableSet_Ioo (measurableSet_intervalUnion r) hd,
      fold_intervalUnion F h0 hadd hpw.2, List.map_cons, List.sum_cons]

private lemma tripleInt_intervalUnion {A B C : List (ℝ × ℝ)}
    (hA : A.Pairwise (fun p q ↦ p.2 ≤ q.1)) (hB : B.Pairwise (fun p q ↦ p.2 ≤ q.1))
    (hC : C.Pairwise (fun p q ↦ p.2 ≤ q.1)) : tripleInt (intervalUnion A) (intervalUnion B)
      (intervalUnion C) = (A.map fun p ↦ (B.map fun q ↦ (C.map fun s ↦
        tripleInt (Ioo p.1 p.2) (Ioo q.1 q.2) (Ioo s.1 s.2)).sum).sum).sum := by
  rw [fold_intervalUnion (fun X ↦ tripleInt X (intervalUnion B) (intervalUnion C))
    (by simp [tripleInt]) (fun _ _ hU _ ↦ tripleInt_union_left hU (measurableSet_intervalUnion B)
      (measurableSet_intervalUnion C)) hA]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  rw [fold_intervalUnion (fun X ↦ tripleInt (Ioo p.1 p.2) X (intervalUnion C))
    (by simp [tripleInt]) (fun _ _ hU _ ↦ tripleInt_union_mid measurableSet_Ioo hU
      (measurableSet_intervalUnion C)) hB]
  exact congrArg List.sum (List.map_congr_left fun q _ ↦
    fold_intervalUnion (fun X ↦ tripleInt (Ioo p.1 p.2) (Ioo q.1 q.2) X) (by simp [tripleInt])
      (fun _ _ hU _ ↦ tripleInt_union_right measurableSet_Ioo measurableSet_Ioo hU) hC)

private noncomputable def mergeSorted : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [] | [p] => [p]
  | p :: q :: r => if q.1 ≤ p.2 then mergeSorted ((p.1, max p.2 q.2) :: r)
    else p :: mergeSorted (q :: r)
termination_by L => L.length

private lemma mergeSorted_spec : ∀ L : List (ℝ × ℝ),
    L.Pairwise (fun p q ↦ p.1 ≤ q.1) → (∀ p ∈ L, p.1 < p.2) →
    ValidIntervals (mergeSorted L) ∧ (mergeSorted L).length ≤ L.length ∧
      (L.Pairwise (fun p q ↦ p.2 ≤ q.1) → ¬ L.Pairwise (fun p q ↦ p.2 < q.1) →
        (mergeSorted L).length < L.length) ∧
      (∀ c : ℝ, (∀ p ∈ L, c ≤ p.1) → ∀ u ∈ mergeSorted L, c ≤ u.1) ∧
      intervalUnion (mergeSorted L) =ᵐ[volume] intervalUnion L
  | [], _, _ => by simp only [mergeSorted]; exact ⟨⟨.nil, by simp⟩, le_rfl,
      fun _ h ↦ (h .nil).elim, fun _ _ _ h ↦ by simp at h, .rfl⟩
  | [p], _, hpos => by simp only [mergeSorted]; exact ⟨⟨List.pairwise_singleton _ _, fun _ hu ↦
      (List.mem_singleton.1 hu) ▸ hpos p (by simp)⟩, le_rfl, fun _ h ↦
      (h (List.pairwise_singleton _ _)).elim, fun _ hc _ hu ↦ (List.mem_singleton.1 hu) ▸
      hc p (by simp), .rfl⟩
  | p :: q :: r, hL, hpos => by
    have hpw := List.pairwise_cons.1 hL; have hpw2 := List.pairwise_cons.1 hpw.2
    have hp := hpos p (by simp); have hq := hpos q (by simp)
    rw [mergeSorted]; split_ifs with h
    · obtain ⟨hV, hlen, _, hfst, hae⟩ := mergeSorted_spec ((p.1, max p.2 q.2) :: r)
        (List.pairwise_cons.2 ⟨fun v hv ↦ hpw.1 v (by simp [hv]), hpw2.2⟩) fun v hv ↦
          (List.mem_cons.1 hv).elim (· ▸ lt_of_lt_of_le hp (le_max_left _ _))
            fun hvr ↦ hpos v (by simp [hvr])
      have hU : Ioo p.1 (max p.2 q.2) =ᵐ[volume] (Ioo p.1 p.2 ∪ Ioo q.1 q.2 : Set ℝ) := by
        have hpq : p.1 ≤ q.1 := hpw.1 q (by simp)
        refine ae_eq_set.2 ⟨measure_mono_null (fun x ⟨⟨hx1, hx2⟩, hn⟩ ↦ by_contra fun hne ↦ by
          simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hn
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd hx1 (not_lt.2 (hn.1.resolve_right hlt.not_ge))
          · exact absurd ((lt_max_iff.1 hx2).resolve_left hgt.not_gt)
              (not_lt.2 (hn.2.resolve_left (h.trans_lt hgt).not_ge))) (measure_singleton p.2),
          measure_mono_null (fun x ⟨hx, hn⟩ ↦ hn (hx.elim (fun h1 ↦ ⟨h1.1, h1.2.trans_le
            (le_max_left _ _)⟩) fun h2 ↦ ⟨hpq.trans_lt h2.1, h2.2.trans_le (le_max_right _ _)⟩))
            measure_empty⟩
      refine ⟨hV, by simp only [List.length_cons] at hlen ⊢; omega, fun _ _ ↦ by
        simp only [List.length_cons] at hlen ⊢; omega, fun c hc ↦ hfst c fun v hv ↦
        (List.mem_cons.1 hv).elim (· ▸ hc p (by simp)) fun hvr ↦ hc v (by simp [hvr]), ?_⟩
      simp only [intervalUnion, List.mem_cons, iUnion_iUnion_eq_or_left] at hae ⊢
      rw [← union_assoc]; exact hae.trans (EventuallyEqSet.union hU .rfl)
    · push Not at h
      obtain ⟨hV, hlen, hdrop, hfst, hae⟩ := mergeSorted_spec (q :: r)
        hpw.2 fun v hv ↦ hpos v (by simp [hv])
      refine ⟨⟨List.pairwise_cons.2 ⟨fun u hu ↦ h.trans_le (hfst q.1 (fun v hv ↦
          (List.mem_cons.1 hv).elim (· ▸ le_rfl) (hpw2.1 v)) u hu), hV.1⟩,
        fun u hu ↦ (List.mem_cons.1 hu).elim (· ▸ hp) (hV.2 u)⟩, by
        simp only [List.length_cons] at hlen ⊢; omega, fun hw hnot ↦ ?_, fun c hc u hu ↦
        (List.mem_cons.1 hu).elim (· ▸ hc p (by simp)) (hfst c (fun v hv ↦ hc v (by simp [hv])) u),
        ?_⟩
      · have hnot' : ¬ (q :: r).Pairwise (fun a b ↦ a.2 < b.1) := fun hqr ↦ hnot <|
          List.pairwise_cons.2 ⟨fun v hv ↦ (List.mem_cons.1 hv).elim (· ▸ h)
            fun hvr ↦ h.trans (hq.trans ((List.pairwise_cons.1 hqr).1 v hvr)), hqr⟩
        have := hdrop (List.pairwise_cons.1 hw).2 hnot'; simp only [List.length_cons] at *; omega
      · simp only [intervalUnion, List.mem_cons, iUnion_iUnion_eq_or_left] at hae ⊢
        exact EventuallyEqSet.union .rfl hae
termination_by L => L.length

private def minTouchTime : List (ℝ × ℝ) → ℝ
  | p :: q :: rest => min ((q.1 - p.2) / ((q.1 + q.2) / 2 - (p.1 + p.2) / 2))
      (minTouchTime (q :: rest))
  | _ => 1

private lemma minTouchTime_spec : ∀ {L : List (ℝ × ℝ)}, ValidIntervals L →
    0 < minTouchTime L ∧ minTouchTime L ≤ 1 ∧ (2 ≤ L.length → minTouchTime L < 1)
  | [], _ | [_], _ => by simp [minTouchTime]
  | p :: q :: _, hL => by
    have hpw := List.pairwise_cons.1 hL.1
    obtain ⟨hpos', _, _⟩ := minTouchTime_spec ⟨hpw.2, fun r hr ↦ hL.2 r (by simp [hr])⟩
    have hp := hL.2 p (by simp); have hq := hL.2 q (by simp); have hpq := hpw.1 q (by simp)
    have hden : 0 < (q.1 + q.2) / 2 - (p.1 + p.2) / 2 := by linarith
    have ht0 := (div_lt_one hden).2 (by linarith : q.1 - p.2 < (q.1 + q.2) / 2 - (p.1 + p.2) / 2)
    exact ⟨lt_min (div_pos (by linarith) hden) hpos', (min_le_left _ _).trans ht0.le,
      fun _ ↦ lt_of_le_of_lt (min_le_left _ _) ht0⟩

private lemma weak_slide {L : List (ℝ × ℝ)} (hL : ValidIntervals L) {t : ℝ}
    (ht1 : t ≤ minTouchTime L) :
    (L.map (slidePt t)).Pairwise (fun p q ↦ p.2 ≤ q.1) ∧ ∀ r ∈ L.map (slidePt t), r.1 < r.2 := by
  refine ⟨?_, fun r hr ↦ let ⟨p, hpL, hpr⟩ := List.mem_map.1 hr
    hpr ▸ by dsimp [slidePt]; linarith [hL.2 p hpL]⟩
  induction L with | nil => simp | cons p rest ih => cases rest with
    | nil => simp
    | cons q tail =>
      have hpw := List.pairwise_cons.1 hL.1
      have hih := ih ⟨hpw.2, fun r hr ↦ hL.2 r (by simp [hr])⟩ (ht1.trans (min_le_right _ _))
      have hp := hL.2 p (by simp); have hq := hL.2 q (by simp); have hpq := hpw.1 q (by simp)
      have hgap : (slidePt t p).2 ≤ (slidePt t q).1 := by
        have := (le_div_iff₀ (by linarith : 0 < (q.1 + q.2) / 2 - (p.1 + p.2) / 2)).1
          (ht1.trans (min_le_left _ _)); dsimp [slidePt]; linarith
      rw [List.map_cons, List.pairwise_cons]
      exact ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hgap) fun hrtail ↦ by
        have := (List.pairwise_cons.1 hih).1 r hrtail; dsimp [slidePt] at *; linarith, hih⟩

private lemma not_pairwise_lt_slide : ∀ {L : List (ℝ × ℝ)}, ValidIntervals L → 2 ≤ L.length →
    ¬ (L.map (slidePt (minTouchTime L))).Pairwise (fun p q ↦ p.2 < q.1)
  | [], _, h | [_], _, h => by simp at h
  | p :: q :: tail, hL, _ => fun hV ↦ by
    have hpw := List.pairwise_cons.1 hL.1; have hp := hL.2 p (by simp)
    have hq := hL.2 q (by simp); have hpq := hpw.1 q (by simp)
    have hden : 0 < (q.1 + q.2) / 2 - (p.1 + p.2) / 2 := by linarith
    set t₀ := (q.1 - p.2) / ((q.1 + q.2) / 2 - (p.1 + p.2) / 2); set t₁ := minTouchTime (q :: tail)
    rcases le_total t₀ t₁ with hle | hle
    · have hlt := (List.pairwise_cons.1 hV).1 (slidePt (minTouchTime (p :: q :: tail)) q) (by simp)
      rw [minTouchTime, min_eq_left hle] at hlt; dsimp [slidePt, t₀] at hlt
      have := div_mul_cancel₀ (q.1 - p.2) hden.ne'; linarith
    · have htl : 2 ≤ (q :: tail).length := by cases tail with
        | nil => have := (div_lt_one hden).2 (by linarith : q.1 - p.2 < _)
                 linarith [show t₁ = 1 from rfl]
        | cons _ _ => simp
      rw [show minTouchTime (p :: q :: tail) = t₁ by rw [minTouchTime, min_eq_right hle]] at hV
      exact not_pairwise_lt_slide ⟨hpw.2, fun r hr ↦ hL.2 r (by simp [hr])⟩ htl
        (List.pairwise_cons.1 hV).2

private def centerIoo (S : Set ℝ) : Set ℝ :=
  Ioo (-((volume S).toReal / 2)) ((volume S).toReal / 2)

private lemma list_map_sum_le {α : Type*} (L : List α) (f g : α → ℝ≥0∞) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with | nil => simp | cons a r ih =>
    exact add_le_add (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

private lemma rieszSobolev_validIntervals : ∀ n : ℕ, ∀ A B C : List (ℝ × ℝ),
    A.length + B.length + C.length = n → ValidIntervals A → ValidIntervals B → ValidIntervals C →
    tripleInt (intervalUnion A) (intervalUnion B) (intervalUnion C) ≤
      tripleInt (centerIoo (intervalUnion A)) (centerIoo (intervalUnion B))
        (centerIoo (intervalUnion C)) := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro A B C hn hA hB hC
    by_cases hbase : A.length ≤ 1 ∧ B.length ≤ 1 ∧ C.length ≤ 1
    · rcases hbase with ⟨hAl, hBl, hCl⟩; match A, B, C with
      | [], _, _ | _, [], _ | _, _, [] => simp [intervalUnion, tripleInt]
      | [p], [q], [s] =>
        have hp := hA.2 p (by simp); have hq := hB.2 q (by simp); have hs := hC.2 s (by simp)
        simp only [centerIoo, intervalUnion, List.mem_singleton, iUnion_iUnion_eq_left,
          Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ p.2 - p.1),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ q.2 - q.1),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ s.2 - s.1)]
        have hc (r : ℝ × ℝ) : Ioo (-((r.2 - r.1) / 2)) ((r.2 - r.1) / 2) =
            Ioo (slidePt 1 r).1 (slidePt 1 r).2 := by congr 1 <;> dsimp [slidePt] <;> ring
        rw [hc p, hc q, hc s]; exact tripleInt_slidePt_le p q s hp zero_le_one le_rfl
      | _ :: _ :: _, _, _ | _, _ :: _ :: _, _ | _, _, _ :: _ :: _ => simp at hAl hBl hCl
    · set t := min (minTouchTime A) (min (minTouchTime B) (minTouchTime C))
      obtain ⟨hAp, hA1, hAlt⟩ := minTouchTime_spec hA; obtain ⟨hBp, _, hBlt⟩ := minTouchTime_spec hB
      obtain ⟨hCp, _, hClt⟩ := minTouchTime_spec hC
      have ht0 : 0 ≤ t := (lt_min hAp (lt_min hBp hCp)).le
      have ht1 : t ≤ 1 := (min_le_left _ _).trans hA1
      have hlt : t < 1 := if h1 : 2 ≤ A.length then (min_le_left _ _).trans_lt (hAlt h1) else
        if h2 : 2 ≤ B.length then ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (hBlt h2)
        else ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (hClt (by omega))
      have hmv (L : List (ℝ × ℝ)) (hL : ValidIntervals L) (htL : t ≤ minTouchTime L) :
          (L.map (slidePt t)).Pairwise (fun p q ↦ p.2 ≤ q.1) ∧
            ValidIntervals (mergeSorted (L.map (slidePt t))) ∧
            (mergeSorted (L.map (slidePt t))).length ≤ L.length ∧
            (minTouchTime L = t → (mergeSorted (L.map (slidePt t))).length < L.length) ∧
            intervalUnion (mergeSorted (L.map (slidePt t))) =ᵐ[volume]
              intervalUnion (L.map (slidePt t)) ∧
            centerIoo (intervalUnion (mergeSorted (L.map (slidePt t)))) =
              centerIoo (intervalUnion L) := by
        obtain ⟨hWL, hpL⟩ := weak_slide hL htL
        obtain ⟨hVL, hlen, hdrop, _, hae⟩ := mergeSorted_spec _ (List.Pairwise.imp_of_mem
          (fun {a b} ha _ hab ↦ (hpL a ha).le.trans hab) hWL) hpL
        rw [List.length_map] at hlen hdrop
        have hvol : volume (intervalUnion (L.map (slidePt t))) = volume (intervalUnion L) := by
          rw [fold_intervalUnion _ measure_empty (fun _ _ _ hV hd ↦ measure_union hd hV) hWL,
            fold_intervalUnion _ measure_empty (fun _ _ _ hV hd ↦ measure_union hd hV)
              (hL.1.imp fun h ↦ h.le), List.map_map]
          exact congrArg List.sum (List.map_congr_left fun p _ ↦ by
            dsimp only [Function.comp_def, slidePt]; rw [Real.volume_Ioo, Real.volume_Ioo]
            congr 1; ring)
        refine ⟨hWL, hVL, hlen, fun ht ↦ hdrop hWL ?_, hae, by
          simp only [centerIoo, (measure_congr hae).trans hvol]⟩
        have h2 : 2 ≤ L.length := by
          match L with | _ :: _ :: _ => simp | [] | [_] => simp [minTouchTime] at ht; linarith
        exact ht ▸ not_pairwise_lt_slide hL h2
      obtain ⟨hWA, hVA', hlenA, hdropA, haeA, hcA⟩ := hmv A hA (min_le_left _ _)
      obtain ⟨hWB, hVB', hlenB, hdropB, haeB, hcB⟩ :=
        hmv B hB ((min_le_right _ _).trans (min_le_left _ _))
      obtain ⟨hWC, hVC', hlenC, hdropC, haeC, hcC⟩ :=
        hmv C hC ((min_le_right _ _).trans (min_le_right _ _))
      have hslide_le : tripleInt (intervalUnion A) (intervalUnion B) (intervalUnion C) ≤
          tripleInt (intervalUnion (A.map (slidePt t))) (intervalUnion (B.map (slidePt t)))
            (intervalUnion (C.map (slidePt t))) := by
        rw [tripleInt_intervalUnion (hA.1.imp fun h ↦ h.le) (hB.1.imp fun h ↦ h.le)
            (hC.1.imp fun h ↦ h.le), tripleInt_intervalUnion hWA hWB hWC]; simp only [List.map_map]
        exact list_map_sum_le A _ _ fun p hp0 ↦ list_map_sum_le B _ _ fun q _ ↦
          list_map_sum_le C _ _ fun s _ ↦ tripleInt_slidePt_le p q s (hA.2 p hp0) ht0 ht1
      have hstrict : (mergeSorted (A.map (slidePt t))).length +
          (mergeSorted (B.map (slidePt t))).length +
          (mergeSorted (C.map (slidePt t))).length < n := by
        rcases min_choice (minTouchTime A) (min (minTouchTime B) (minTouchTime C)) with h | h
        · have := hdropA h.symm; omega
        · rcases min_choice (minTouchTime B) (minTouchTime C) with h' | h'
          · have := hdropB (h.trans h').symm; omega
          · have := hdropC (h.trans h').symm; omega
      have hih := ih _ hstrict _ _ _ rfl hVA' hVB' hVC'; rw [hcA, hcB, hcC] at hih
      exact hslide_le.trans ((tripleInt_congr_ae haeA.symm haeB.symm haeC.symm).trans_le hih)

private lemma exists_validIntervals_symmDiff_lt {A : Set ℝ} (hA : MeasurableSet A)
    (hfin : volume A ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ L : List (ℝ × ℝ), ValidIntervals L ∧ volume (symmDiff A (intervalUnion L)) < ε := by
  classical
  have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε, ENNReal.ofNat_ne_top⟩
  obtain ⟨K, hKA, hK, hAK⟩ := hA.exists_isCompact_sdiff_lt hfin hε2
  obtain ⟨U, hAU, hUopen, _⟩ := Set.exists_isOpen_lt_add A hfin hε2
  have hUA : volume (U \ A) < ε / 2 := (ENNReal.add_lt_add_iff_left hfin).1 <| by
    rwa [← measure_union disjoint_sdiff_self_right (hUopen.measurableSet.diff hA),
      union_sdiff_cancel hAU]
  have hcov : ∀ x ∈ K, ∃ a b : ℝ, x ∈ Ioo a b ∧ Ioo a b ⊆ U := fun x hx ↦
    let ⟨δ, _, hsub⟩ := Metric.isOpen_iff.1 hUopen x (hAU (hKA hx))
    ⟨x - δ, x + δ, ⟨by linarith, by linarith⟩, fun y hy ↦ hsub (by
      simpa [Real.dist_eq, abs_lt] using ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩
  choose a b hab hsubU using fun x : K ↦ hcov x.1 x.2
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover
    (fun x ↦ if hx : x ∈ K then Ioo (a ⟨x, hx⟩) (b ⟨x, hx⟩) else ∅)
    (fun x hx ↦ by simp only [hx, ↓reduceDIte]; exact isOpen_Ioo.mem_nhds (hab ⟨x, hx⟩))
  let L₀ := (t.toList.filter (· ∈ K)).map fun x ↦
    if hx : x ∈ K then (a ⟨x, hx⟩, b ⟨x, hx⟩) else (0, 0)
  have hL₀ : ∀ p ∈ L₀, p.1 < p.2 ∧ Ioo p.1 p.2 ⊆ U := fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    have hxK : x ∈ K := of_decide_eq_true (List.mem_filter.1 hx).2
    simp only [hxK, ↓reduceDIte]; exact ⟨(hab ⟨x, hxK⟩).1.trans (hab ⟨x, hxK⟩).2, hsubU ⟨x, hxK⟩⟩
  let r : (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun p q ↦ p.1 ≤ q.1
  have : Std.Total r := ⟨fun p q ↦ le_total p.1 q.1⟩
  have : IsTrans (ℝ × ℝ) r := ⟨fun _ _ _ ↦ le_trans⟩
  let L₁ := List.insertionSort r L₀
  have hL₁_mem (p : ℝ × ℝ) : p ∈ L₁ ↔ p ∈ L₀ := (List.perm_insertionSort r L₀).mem_iff
  have hU_eq : intervalUnion L₁ = intervalUnion L₀ :=
    ext fun y ↦ by simp only [intervalUnion, mem_iUnion, exists_prop, hL₁_mem]
  have hKL₀ : K ⊆ intervalUnion L₀ := fun y hy ↦ by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy); by_cases hx : x ∈ K
    · exact mem_iUnion₂.2 ⟨(a ⟨x, hx⟩, b ⟨x, hx⟩), List.mem_map.2 ⟨x, List.mem_filter.2
        ⟨Finset.mem_toList.2 hxt, decide_eq_true hx⟩, by simp [hx]⟩, by simpa [hx] using hyx⟩
    · simp [hx] at hyx
  obtain ⟨hV, _, _, _, hae⟩ :=
    mergeSorted_spec L₁ (List.pairwise_insertionSort r L₀) fun p hp ↦ (hL₀ p ((hL₁_mem p).1 hp)).1
  have hsd : symmDiff A (intervalUnion L₀) ⊆ (A \ K) ∪ (U \ A) := fun y hy ↦
    (Set.mem_symmDiff.1 hy).elim (fun ⟨hyA, hyn⟩ ↦ .inl ⟨hyA, fun hyK ↦ hyn (hKL₀ hyK)⟩)
      fun ⟨hyL, hynA⟩ ↦ .inr ⟨iUnion₂_subset (fun p hp ↦ (hL₀ p hp).2) hyL, hynA⟩
  refine ⟨mergeSorted L₁, hV, ?_⟩
  rw [measure_congr (EventuallyEqSet.symmDiff (.rfl : A =ᵐ[volume] A) (hU_eq ▸ hae))]
  exact ((measure_mono hsd).trans (measure_union_le _ _)).trans_lt
    ((ENNReal.add_lt_add hAK hUA).trans_eq (ENNReal.add_halves ε))

private lemma setOf_ball_lt_eq_centerIoo (A : Set ℝ) (hfin : volume A ≠ ∞) :
    {x : ℝ | volume (ball (0 : ℝ) ‖x‖) < volume A} = centerIoo A := by
  ext x; simp only [centerIoo, mem_ofPred_eq, mem_Ioo, Real.norm_eq_abs, Real.ball_eq_Ioo,
    zero_sub, zero_add, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
  exact ⟨fun h ↦ ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩,
    fun ⟨h1, h2⟩ ↦ by linarith [abs_lt.2 ⟨h1, h2⟩]⟩

private lemma volume_ball_lt_eq (S : Set ℝ) :
    volume {x : ℝ | volume (ball (0 : ℝ) ‖x‖) < volume S} = volume S := by
  have h := TauCeti.addHaar_setOf_lt_schwarzRearrangement volume (S.indicator fun _ ↦ (1 : ℝ≥0∞)) 0
  rwa [setOf_zero_lt_schwarz, setOf_zero_lt_ind] at h

private lemma symmDiff_centerIoo_le {X U : Set ℝ} (hXf : volume X ≠ ∞) {ε : ℝ≥0∞}
    (hd : volume (symmDiff X U) < ε) (hε1 : ε ≤ 1) : volume U ≤ volume X + 1 ∧
      volume (centerIoo U \ {x : ℝ | volume (ball (0 : ℝ) ‖x‖) < volume X}) ≤ ε ∧
      volume (centerIoo U) ≤ volume X + 1 := by
  have hUX : volume U ≤ volume X + 1 := by
    classical
    exact (measure_mono fun x hx ↦ if h : x ∈ X then Or.inl h else Or.inr (Or.inr ⟨hx, h⟩)).trans
      ((measure_union_le X _).trans (add_le_add le_rfl (hd.le.trans hε1)))
  have hUf : volume U ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hXf, by norm_num⟩) hUX
  refine ⟨hUX, ?_, ?_⟩
  · rw [← setOf_ball_lt_eq_centerIoo U hUf]
    have h := TauCeti.addHaar_sdiff_setOf_lt_schwarzRearrangement volume
      (U.indicator fun _ ↦ (1 : ℝ≥0∞)) (X.indicator fun _ ↦ 1) 0 0
    simp only [setOf_zero_lt_schwarz, setOf_zero_lt_ind] at h
    classical
    rw [h]; exact (tsub_le_iff_right.2 ((measure_mono fun x hx ↦ if hy : x ∈ X then Or.inr hy else
      Or.inl (Or.inl ⟨hx, hy⟩)).trans (measure_union_le (symmDiff U X) X))).trans
      (by rw [symmDiff_comm]; exact hd.le)
  · rw [← setOf_ball_lt_eq_centerIoo U hUf, volume_ball_lt_eq]; exact hUX

/-- **One-dimensional Riesz–Sobolev triple convolution inequality for measurable sets.** -/
theorem rieszSobolev_set_lintegral_le {A B C : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * B.indicator (fun _ ↦ 1) y *
        C.indicator (fun _ ↦ 1) (x - y) ≤
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, schwarzRearrangement volume (A.indicator fun _ ↦ (1 : ℝ≥0∞)) x *
        schwarzRearrangement volume (B.indicator fun _ ↦ 1) y *
        schwarzRearrangement volume (C.indicator fun _ ↦ 1) (x - y) := by
  classical
  let Ss (X : Set ℝ) : Set ℝ := {x : ℝ | volume (ball (0 : ℝ) ‖x‖) < volume X}
  have hm_s (X : Set ℝ) : MeasurableSet (Ss X) := measurableSet_lt ((Monotone.measurable
    (f := fun r : ℝ ↦ volume (ball (0 : ℝ) r)) fun _ _ h ↦ measure_mono (ball_subset_ball h)).comp
    measurable_norm) measurable_const
  set A' := Ss A; set B' := Ss B; set C' := Ss C
  have hA' := hm_s A; have hB' := hm_s B; have hC' := hm_s C
  change tripleInt A B C ≤ _; rw [TauCeti.schwarzRearrangement_indicator,
    TauCeti.schwarzRearrangement_indicator, TauCeti.schwarzRearrangement_indicator]
  change tripleInt A B C ≤ tripleInt A' B' C'
  by_cases hinf : volume A = ∞ ∨ volume B = ∞ ∨ volume C = ∞
  · have hu {X : Set ℝ} (hX : volume X = ∞) : Ss X = univ := eq_univ_of_forall fun x ↦ by
      change volume (ball (0 : ℝ) ‖x‖) < volume X; rw [hX]; exact measure_ball_lt_top
    rcases hinf with hAi | hBi | hCi
    · rw [show A' = univ from hu hAi, (tripleInt_univ_one hB' hC').2.2, volume_ball_lt_eq,
        volume_ball_lt_eq]
      exact (tripleInt_mono (subset_univ _) .rfl .rfl).trans_eq (tripleInt_univ_one hB hC).2.2
    · rw [show B' = univ from hu hBi, (tripleInt_univ_one hA' hC').2.1, volume_ball_lt_eq,
        volume_ball_lt_eq]
      exact (tripleInt_mono .rfl (subset_univ _) .rfl).trans_eq (tripleInt_univ_one hA hC).2.1
    · rw [show C' = univ from hu hCi, (tripleInt_univ_one hA' hB').1, volume_ball_lt_eq,
        volume_ball_lt_eq]
      exact (tripleInt_mono .rfl .rfl (subset_univ _)).trans_eq (tripleInt_univ_one hA hB).1
  · push Not at hinf; obtain ⟨hAfin, hBfin, hCfin⟩ := hinf
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    set M : ℝ≥0∞ := volume A + volume B + volume C + 3
    have hMpos : M ≠ 0 := fun h ↦ by have : (3 : ℝ≥0∞) ≤ M := le_add_self; simp [h] at this
    have hMfin : M ≠ ∞ := by simp [M, hAfin, hBfin, hCfin]
    set ε : ℝ≥0∞ := min 1 ((δ : ℝ≥0∞) / (2 * M))
    have hε0 : ε ≠ 0 := ne_of_gt (lt_min one_pos (ENNReal.div_pos_iff.2
      ⟨ENNReal.coe_ne_zero.2 hδ.ne', ENNReal.mul_ne_top ENNReal.ofNat_ne_top hMfin⟩))
    obtain ⟨LA, hLA, hAd⟩ := exists_validIntervals_symmDiff_lt hA hAfin hε0
    obtain ⟨LB, hLB, hBd⟩ := exists_validIntervals_symmDiff_lt hB hBfin hε0
    obtain ⟨LC, hLC, hCd⟩ := exists_validIntervals_symmDiff_lt hC hCfin hε0
    set UA := intervalUnion LA; set UB := intervalUnion LB; set UC := intervalUnion LC
    obtain ⟨hvA, hcA, _⟩ := symmDiff_centerIoo_le hAfin hAd (min_le_left _ _)
    obtain ⟨_, hcB, hcvB⟩ := symmDiff_centerIoo_le hBfin hBd (min_le_left _ _)
    obtain ⟨_, hcC, hcvC⟩ := symmDiff_centerIoo_le hCfin hCd (min_le_left _ _)
    have sd {X U : Set ℝ} (hd : volume (symmDiff X U) < ε) : volume (X \ U) ≤ ε :=
      (measure_mono subset_union_left).trans hd.le
    have herr1 : volume (A \ UA) * volume B + volume (B \ UB) * volume C +
        volume (C \ UC) * volume UA ≤ ε * M :=
      (add_le_add (add_le_add (mul_le_mul_left (sd hAd) _) (mul_le_mul_left (sd hBd) _))
        (mul_le_mul (sd hCd) hvA zero_le zero_le)).trans ((show ε * volume B + ε * volume C +
        ε * (volume A + 1) = ε * (volume A + volume B + volume C + 1) by ring).trans_le
        (mul_le_mul_right (add_le_add_right (by norm_num) _) _))
    have herr2 : volume (centerIoo UA \ A') * volume (centerIoo UB) +
        volume (centerIoo UB \ B') * volume (centerIoo UC) +
        volume (centerIoo UC \ C') * volume A' ≤ ε * M :=
      (add_le_add (add_le_add (mul_le_mul hcA hcvB zero_le zero_le) (mul_le_mul hcB hcvC zero_le
        zero_le)) ((volume_ball_lt_eq A) ▸ mul_le_mul_left hcC _)).trans ((show ε * (volume B + 1) +
        ε * (volume C + 1) + ε * volume A = ε * (volume A + volume B + volume C + 2) by
        ring).trans_le (mul_le_mul_right (add_le_add_right (by norm_num) _) _))
    have h2εM : ε * M + ε * M ≤ (δ : ℝ≥0∞) := (show ε * M + ε * M = ε * (2 * M) by ring).trans_le
      ((mul_le_mul_left (min_le_right _ _) _).trans_eq (ENNReal.div_mul_cancel
        (mul_ne_zero two_ne_zero hMpos) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hMfin)))
    have hp1 := tripleInt_perturb hA (measurableSet_intervalUnion LA) hB
      (measurableSet_intervalUnion LB) hC (measurableSet_intervalUnion LC)
    have hp3 := tripleInt_perturb (A := centerIoo UA) (A' := A') (B := centerIoo UB) (B' := B')
      (C := centerIoo UC) (C' := C') measurableSet_Ioo hA' measurableSet_Ioo hB' measurableSet_Ioo
      hC'
    exact ((hp1.trans (add_le_add (rieszSobolev_validIntervals _ LA LB LC rfl hLA hLB hLC)
      herr1)).trans (add_le_add hp3 le_rfl)).trans (by
      rw [add_assoc]; exact add_le_add le_rfl ((add_le_add herr2 le_rfl).trans h2εM))

private lemma tripleInt_layerCake {u v w : ℝ → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    (hw : Measurable w) : (∫⁻ x : ℝ, ∫⁻ y : ℝ, u x * v y * w (x - y)) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        tripleInt {a | ofReal r < u a} {b | ofReal s < v b} {c | ofReal t < w c} := by
  let sl (φ : ℝ → ℝ≥0∞) (r x : ℝ) := {a | ofReal r < φ a}.indicator (1 : ℝ → ℝ≥0∞) x
  have hm {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (r : ℝ) : Measurable (sl φ r) :=
    measurable_one.indicator (measurableSet_lt measurable_const hφ)
  have huf : Measurable fun p : ℝ × ℝ ↦ u p.1 := hu.comp measurable_fst
  have hvf : Measurable fun p : ℝ × ℝ ↦ v p.2 := hv.comp measurable_snd
  have hwf : Measurable fun p : ℝ × ℝ ↦ w (p.1 - p.2) := hw.comp (measurable_fst.sub measurable_snd)
  have hvw : Measurable fun p : ℝ × ℝ ↦ v p.2 * w (p.1 - p.2) := hvf.mul hwf
  rw [(lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ mul_assoc _ _ _).trans (lintegral_prod
    (fun p : ℝ × ℝ ↦ u p.1 * (v p.2 * w (p.1 - p.2))) (huf.mul hvw).aemeasurable).symm,
    lintegral_mul_layerCake huf hvw]
  refine lintegral_congr fun r ↦ ?_
  have hsw : Measurable fun p : ℝ × ℝ ↦ sl u r p.1 * w (p.1 - p.2) :=
    ((hm hu r).comp measurable_fst).mul hwf
  rw [show (∫⁻ p : ℝ × ℝ, {a : ℝ × ℝ | ofReal r < u a.1}.indicator 1 p *
      (v p.2 * w (p.1 - p.2)) ∂volume.prod volume) = ∫⁻ p : ℝ × ℝ, v p.2 *
      (sl u r p.1 * w (p.1 - p.2)) ∂volume.prod volume from lintegral_congr fun ⟨x, y⟩ ↦ by
      by_cases hx : ofReal r < u x <;> simp [sl, hx], lintegral_mul_layerCake hvf hsw]
  refine lintegral_congr fun s ↦ ?_
  have hst : Measurable fun p : ℝ × ℝ ↦ sl u r p.1 * sl v s p.2 :=
    ((hm hu r).comp measurable_fst).mul ((hm hv s).comp measurable_snd)
  rw [show (∫⁻ p : ℝ × ℝ, {a : ℝ × ℝ | ofReal s < v a.2}.indicator 1 p *
      (sl u r p.1 * w (p.1 - p.2)) ∂volume.prod volume) = ∫⁻ p : ℝ × ℝ, w (p.1 - p.2) *
      (sl u r p.1 * sl v s p.2) ∂volume.prod volume from lintegral_congr fun ⟨x, y⟩ ↦ by
      by_cases hy : ofReal s < v y <;> simp [sl, hy]; ring, lintegral_mul_layerCake hwf hst]
  exact lintegral_congr fun t ↦ (lintegral_prod _ ((measurable_one.indicator (measurableSet_lt
    measurable_const hwf)).mul hst).aemeasurable).trans <| lintegral_congr fun x ↦
    lintegral_congr fun y ↦ by by_cases ht : ofReal t < w (x - y) <;> simp [sl, ht, mul_comm]

/-- **One-dimensional Riesz–Sobolev triple convolution inequality.** -/
theorem rieszSobolev_lintegral_le {f g h : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) (hh : AEMeasurable h volume) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g y * h (x - y) ≤
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, schwarzRearrangement volume f x *
        schwarzRearrangement volume g y * schwarzRearrangement volume h (x - y) := by
  rw [lintegral_congr_ae (hf.ae_eq_mk.mono fun x hfx ↦ lintegral_congr_ae <| by
      filter_upwards [hg.ae_eq_mk, (Measure.measurePreserving_sub_left
        (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp hh.ae_eq_mk] with _ hgy hhz
      dsimp only [Function.comp_apply] at hhz; rw [hfx, hgy, hhz]),
    TauCeti.schwarzRearrangement_congr_ae volume hf.ae_eq_mk,
    TauCeti.schwarzRearrangement_congr_ae volume hg.ae_eq_mk,
    TauCeti.schwarzRearrangement_congr_ae volume hh.ae_eq_mk]
  set f' := hf.mk f; set g' := hg.mk g; set h' := hh.mk h
  rw [tripleInt_layerCake hf.measurable_mk hg.measurable_mk hh.measurable_mk, tripleInt_layerCake
    (TauCeti.measurable_schwarzRearrangement volume f') (TauCeti.measurable_schwarzRearrangement
      volume g') (TauCeti.measurable_schwarzRearrangement volume h')]
  refine lintegral_mono fun r ↦ lintegral_mono fun s ↦ lintegral_mono fun t ↦ ?_
  rw [TauCeti.setOf_lt_schwarzRearrangement volume f', TauCeti.setOf_lt_schwarzRearrangement
    volume g', TauCeti.setOf_lt_schwarzRearrangement volume h']
  have hstep := rieszSobolev_set_lintegral_le (A := {a | ofReal r < f' a})
    (B := {b | ofReal s < g' b}) (C := {c | ofReal t < h' c})
    (measurableSet_lt measurable_const hf.measurable_mk)
    (measurableSet_lt measurable_const hg.measurable_mk)
    (measurableSet_lt measurable_const hh.measurable_mk)
  rwa [TauCeti.schwarzRearrangement_indicator, TauCeti.schwarzRearrangement_indicator,
    TauCeti.schwarzRearrangement_indicator] at hstep

/-- **One-dimensional Riesz–Sobolev triple convolution inequality**, real Bochner integral form. -/
theorem rieszSobolev_real_integral_le {f g h : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (hh : Integrable h volume)
    (hf₀ : 0 ≤ᵐ[volume] f) (hg₀ : 0 ≤ᵐ[volume] g) (hh₀ : 0 ≤ᵐ[volume] h)
    (hprod : Integrable (fun p : ℝ × ℝ ↦ realSchwarzRearrangement volume f p.1 *
      realSchwarzRearrangement volume g p.2 *
      realSchwarzRearrangement volume h (p.1 - p.2)) ((volume : Measure ℝ).prod volume)) :
    ∫ x : ℝ, f x * (∫ y : ℝ, g y * h (x - y)) ≤
      ∫ x : ℝ, realSchwarzRearrangement volume f x *
        (∫ y : ℝ, realSchwarzRearrangement volume g y *
          realSchwarzRearrangement volume h (x - y)) := by
  let S := realSchwarzRearrangement (volume : Measure ℝ)
  let R := schwarzRearrangement (volume : Measure ℝ)
  have hqsub : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2)
      ((volume : Measure ℝ).prod volume) volume := Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_sub_prod (volume : Measure ℝ) volume).quasiMeasurePreserving
  have hmL : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * h (p.1 - p.2))
      (volume.prod volume) := ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd)).mul
    (hh.aestronglyMeasurable.comp_quasiMeasurePreserving hqsub)
  have hle : ∫⁻ p : ℝ × ℝ, ofReal (f p.1 * g p.2 * h (p.1 - p.2)) ∂(volume.prod volume) ≤
      ∫⁻ p : ℝ × ℝ, ofReal (S f p.1 * S g p.2 * S h (p.1 - p.2)) ∂(volume.prod volume) := by
    rw [lintegral_prod _ hmL.aemeasurable.ennreal_ofReal,
      lintegral_prod _ hprod.aemeasurable.ennreal_ofReal]
    have hL : (fun x : ℝ ↦ ∫⁻ y : ℝ, ofReal (f x * g y * h (x - y))) =ᵐ[volume]
        fun x : ℝ ↦ ∫⁻ y : ℝ, ofReal (f x) * ofReal (g y) * ofReal (h (x - y)) :=
      hf₀.mono fun x hfx ↦ lintegral_congr_ae <| hg₀.mono fun y hgy ↦ by
        dsimp only; rw [ENNReal.ofReal_mul (mul_nonneg hfx hgy), ENNReal.ofReal_mul hfx]
    have hR : (fun x : ℝ ↦ ∫⁻ y : ℝ, ofReal (S f x * S g y * S h (x - y))) =ᵐ[volume]
        fun x : ℝ ↦ ∫⁻ y : ℝ, R (fun y ↦ ofReal (f y)) x *
          R (fun z ↦ ofReal (g z)) y * R (fun z ↦ ofReal (h z)) (x - y) :=
      (ofReal_rSR_ae volume hf).mono fun x hfx ↦ lintegral_congr_ae <| by
        filter_upwards [ofReal_rSR_ae volume hg, (Measure.measurePreserving_sub_left
          (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp (ofReal_rSR_ae volume hh)]
          with y hgy hhz
        dsimp only [Function.comp_apply] at hfx hgy hhz ⊢
        rw [ENNReal.ofReal_mul (mul_nonneg (realSchwarzRearrangement_nonneg volume f x)
          (realSchwarzRearrangement_nonneg volume g y)), ENNReal.ofReal_mul
          (realSchwarzRearrangement_nonneg volume f x), hfx, hgy, hhz]
    rw [lintegral_congr_ae hL, lintegral_congr_ae hR]
    exact rieszSobolev_lintegral_le hf.aemeasurable.ennreal_ofReal
      hg.aemeasurable.ennreal_ofReal hh.aemeasurable.ennreal_ofReal
  have hprod_nn : 0 ≤ᵐ[volume.prod volume] fun p : ℝ × ℝ ↦ f p.1 * g p.2 * h (p.1 - p.2) :=
    (Measure.quasiMeasurePreserving_fst.ae hf₀).mp <| (Measure.quasiMeasurePreserving_snd.ae
      hg₀).mp <| (hqsub.ae hh₀).mono fun _ h3 h2 h1 ↦ mul_nonneg (mul_nonneg h1 h2) h3
  have hprod_nn' (p : ℝ × ℝ) : 0 ≤ S f p.1 * S g p.2 * S h (p.1 - p.2) := mul_nonneg
    (mul_nonneg (realSchwarzRearrangement_nonneg volume f p.1)
      (realSchwarzRearrangement_nonneg volume g p.2)) (realSchwarzRearrangement_nonneg volume h _)
  have hprod_le := integral_le_of_lintegral_ofReal hmL hprod_nn hprod
    (Eventually.of_forall hprod_nn') hle
  have hL_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * h (p.1 - p.2)) (volume.prod volume) :=
    ⟨hmL, by rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae (hprod_nn.mono fun _ hp ↦
      Real.eNorm_eq_ofReal hp)]; exact lt_of_le_of_lt hle ((ofReal_integral_eq_lintegral_ofReal
        hprod (Eventually.of_forall hprod_nn')).symm ▸ ENNReal.ofReal_lt_top)⟩
  rw [integral_prod _ hL_int, integral_prod _ hprod] at hprod_le
  simpa only [mul_assoc, integral_const_mul] using hprod_le

/-- **Strict 1D Riesz–Sobolev gap witness on `ℝ`.** -/
theorem exists_strict_rieszSobolev_gap :
    ∃ f g h : ℝ → ℝ≥0∞, Measurable f ∧ Measurable g ∧ Measurable h ∧
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g y * h (x - y)) < ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        schwarzRearrangement volume f x * schwarzRearrangement volume g y *
          schwarzRearrangement volume h (x - y) := by
  refine ⟨(Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1), (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1),
    (Ioo (5 : ℝ) 6).indicator (fun _ ↦ 1), measurable_const.indicator measurableSet_Ioo,
    measurable_const.indicator measurableSet_Ioo, measurable_const.indicator measurableSet_Ioo, ?_⟩
  have h0 (x y : ℝ) : (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
      (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) y * (Ioo (5 : ℝ) 6).indicator (fun _ ↦ 1) (x - y) =
      0 := by by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> simp [hx, hy,
    show x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → x - y ∉ Ioo (5 : ℝ) 6 from fun hx hy h ↦ by
      linarith [hx.1, hx.2, hy.1, hy.2, h.1]]
  have h1 (a b : ℝ) (hab : b - a = 1) : {x : ℝ | volume (ball (0 : ℝ) ‖x‖) < volume (Ioo a b)} =
      Ioo (-(1/2 : ℝ)) (1/2) := by
    rw [setOf_ball_lt_eq_centerIoo _ (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),
      centerIoo, Real.volume_Ioo, hab]; norm_num
  simp only [h0, lintegral_zero, TauCeti.schwarzRearrangement_indicator, h1 0 1 (by norm_num),
    h1 5 6 (by norm_num)]
  change 0 < tripleInt (Ioo (-(1/2 : ℝ)) (1/2)) (Ioo (-(1/2 : ℝ)) (1/2)) (Ioo (-(1/2 : ℝ)) (1/2))
  rw [show Ioo (-(1/2 : ℝ)) (1/2) = Ioo (0 - 1/2 : ℝ) (0 + 1/2) by ring_nf,
    tripleInt_Ioo 0 0 0 (by norm_num), ENNReal.ofReal_pos]
  exact intervalIntegral.integral_pos (by norm_num) (continuous_const.max (continuous_const.min
    (continuous_const.sub continuous_abs))).continuousOn (fun _ _ ↦ le_max_left _ _)
    ⟨0, ⟨by norm_num, by norm_num⟩, by simp [triKernel]⟩
end RieszSobolev1D

/-! ### Section 5: Steiner Symmetrization Diameter, Minkowski Sums, and Outer Perimeter -/
section SteinerSymmetrization

/-- **Steiner symmetrization does not increase diameter** (`TauCeti.steinerSymmetrization`). -/
theorem diam_steinerSymmetrization_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (he : ‖e‖ = 1) {K : Set E} (hK : Bornology.IsBounded K) :
    diam (steinerSymmetrization e he K) ≤ diam K := by
  refine diam_le_of_forall_dist_le diam_nonneg fun x hx y hy ↦ ?_
  let q (z : E) : E := z - ⟪e, z⟫ • e; let fib (z : E) : Set ℝ := {t | q z + t • e ∈ K}
  have hqz (z : E) : q z = z - ⟪e, z⟫ • e := rfl
  have hsec (z : E) (hz : z ∈ steinerSymmetrization e he K) :
      (fib z).Nonempty ∧ |⟪e, z⟫| < (sSup (fib z) - sInf (fib z)) / 2 := by
    have hvol : volume {t : ℝ | z + t • e ∈ K} = volume (fib z) := by
      rw [show fib z = {t | z + (t - ⟪e, z⟫) • e ∈ K} from ext fun t ↦ by
        simp only [fib, mem_ofPred_eq, show q z + t • e = z + (t - ⟪e, z⟫) • e by rw [hqz]; module]]
      simpa [sub_eq_add_neg] using
        (measure_preimage_add_right (volume : Measure ℝ) (-⟪e, z⟫) {t | z + t • e ∈ K}).symm
    rw [TauCeti.mem_steinerSymmetrization_iff, mem_eball, edist_zero_right,
      Real.eNorm_eq_ofReal_abs, hvol] at hz
    have hne : (fib z).Nonempty := by_contra fun h ↦ by simp [not_nonempty_iff_eq_empty.1 h] at hz
    obtain ⟨R, hKR⟩ := hK.subset_closedBall (q z)
    have hbdd : Bornology.IsBounded (fib z) := isBounded_iff_forall_norm_le.2 ⟨R, fun _ ht ↦ by
      simpa [add_sub_cancel_left, norm_smul, he] using mem_closedBall_iff_norm.1 (hKR ht)⟩
    have hlt := hz.trans_le (ENNReal.div_le_div_right ((measure_mono fun _ ht ↦ mem_Icc.2
      ⟨csInf_le hbdd.bddBelow ht, le_csSup hbdd.bddAbove ht⟩).trans Real.volume_Icc.le) 2)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos (by positivity)] at hlt
    exact ⟨hne, (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.1 (zero_le.trans_lt hlt))).1 hlt⟩
  obtain ⟨⟨a₀, ha₀⟩, h2x⟩ := hsec x hx; obtain ⟨⟨b₀, hb₀⟩, h2y⟩ := hsec y hy
  have horth (r : ℝ) : ‖(q x - q y) + r • e‖ ^ 2 = ‖q x - q y‖ ^ 2 + r ^ 2 := by
    have h0 (z : E) : @inner ℝ E _ (q z) e = 0 := by
      simp [q, inner_sub_left, inner_smul_left, he, real_inner_comm]
    rw [norm_add_sq_real, inner_smul_right, inner_sub_left, h0 x, h0 y, sub_self, mul_zero,
      mul_zero, add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hdiam {a b : ℝ} (ha : a ∈ fib x) (hb : b ∈ fib y) : ‖q x - q y‖ ^ 2 + (a - b) ^ 2 ≤
      diam K ^ 2 := by
    rw [← horth (a - b), show (q x - q y) + (a - b) • e = (q x + a • e) - (q y + b • e) by module,
      ← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hK ha hb) 2
  set M := Real.sqrt (diam K ^ 2 - ‖q x - q y‖ ^ 2)
  have hba {u v : E} {u₀ v₀ : ℝ} (hu₀ : u₀ ∈ fib u) (hv₀ : v₀ ∈ fib v)
      (huv : ∀ {a b}, a ∈ fib u → b ∈ fib v → |a - b| ≤ M) : sSup (fib u) - sInf (fib v) ≤ M :=
    sub_le_iff_le_add.2 (csSup_le ⟨u₀, hu₀⟩ fun a ha ↦ by
      linarith [le_csInf ⟨v₀, hv₀⟩ fun _ b ↦ (by linarith [(abs_le.1 (huv ha b)).2] : a - M ≤ _)])
  have hba1 := hba ha₀ hb₀ fun ha hb ↦ Real.abs_le_sqrt (by linarith [hdiam ha hb])
  have hba2 := hba hb₀ ha₀ fun ha hb ↦
    (abs_sub_comm _ _).trans_le (Real.abs_le_sqrt (by linarith [hdiam hb ha]))
  have hsq : (⟪e, x⟫ - ⟪e, y⟫) ^ 2 ≤ diam K ^ 2 - ‖q x - q y‖ ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub ⟪e, x⟫ ⟪e, y⟫])
      2).trans_eq (Real.sq_sqrt (by linarith [hdiam ha₀ hb₀, sq_nonneg (a₀ - b₀)]))
  rw [dist_eq_norm, show x - y = (q x - q y) + (⟪e, x⟫ - ⟪e, y⟫) • e by rw [hqz x, hqz y]; module]
  exact le_of_sq_le_sq (by rw [horth]; linarith) diam_nonneg

/-- **Minkowski sum inclusion for Steiner symmetrization and open balls.** -/
theorem steinerSymmetrization_add_ball_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : E) (he : ‖e‖ = 1) (s : Set E) (r : ℝ) :
    steinerSymmetrization e he s + ball (0 : E) r ⊆
      steinerSymmetrization e he (s + ball (0 : E) r) := by
  simpa only [add_ball, zero_vadd] using TauCeti.thickening_steinerSymmetrization_subset e he s r

/-- **Volume contraction of outer parallel sets under Steiner symmetrization.** -/
theorem volume_steinerSymmetrization_add_ball_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E) (he : ‖e‖ = 1) (s : Set E) (r : ℝ) :
    volume (steinerSymmetrization e he s + ball (0 : E) r) ≤ volume (s + ball (0 : E) r) := by
  simpa only [add_ball, zero_vadd] using TauCeti.volume_thickening_steinerSymmetrization_le e he s r

/-- **Outer Minkowski perimeter** of `s : Set E` with respect to `μ`. -/
def minkowskiPerimeter {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] (μ : Measure E)
    (s : Set E) : ℝ≥0∞ := Filter.liminf (fun ε : ℝ ↦ μ (thickening ε s \ s) / ofReal ε) (𝓝[>] 0)

/-- Defining formula for `minkowskiPerimeter`. -/
theorem minkowskiPerimeter_def {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (s : Set E) : minkowskiPerimeter μ s =
      Filter.liminf (fun ε : ℝ ↦ μ (thickening ε s \ s) / ofReal ε) (𝓝[>] 0) := by
  delta minkowskiPerimeter; rfl

/-- **Outer Minkowski perimeter contraction under Steiner symmetrization** in finite dimension. -/
theorem minkowskiPerimeter_steinerSymmetrization_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E) (he : ‖e‖ = 1) {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) :
    minkowskiPerimeter volume (steinerSymmetrization e he s) ≤ minkowskiPerimeter volume s := by
  rw [minkowskiPerimeter_def, minkowskiPerimeter_def]; refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); refine ENNReal.div_le_div_right ?_ _
  rw [measure_sdiff (self_subset_thickening hε _) (TauCeti.nullMeasurableSet_steinerSymmetrization
      e he hs) ((TauCeti.volume_steinerSymmetrization e he hs).symm ▸ hfin),
    measure_sdiff (self_subset_thickening hε _) hs hfin,
    TauCeti.volume_steinerSymmetrization e he hs]
  exact tsub_le_tsub_right (TauCeti.volume_thickening_steinerSymmetrization_le e he s ε) _

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- **Strict diameter and outer-perimeter contraction witness** for Steiner symmetrization. -/
theorem exists_strict_steiner_diam_and_perimeter_contraction :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (e : EuclideanSpace ℝ (Fin 2)), ∃ (he : ‖e‖ = 1),
      MeasurableSet K ∧ Convex ℝ K ∧ Bornology.IsBounded K ∧
        diam (steinerSymmetrization e he K) < diam K ∧
        minkowskiPerimeter volume (steinerSymmetrization e he K) < minkowskiPerimeter volume K := by
  let e : R2 := EuclideanSpace.single 1 1; have he : ‖e‖ = 1 := by rw [PiLp.norm_single]; norm_num
  let box (A B : Set ℝ) : Set R2 := {p | p.ofLp 0 ∈ A ∧ p.ofLp 1 ∈ B}
  let K : Set R2 := {p | p.ofLp 0 ∈ Icc 0 1 ∧ p.ofLp 1 ∈ Icc (10 * p.ofLp 0) (10 * p.ofLp 0 + 1)}
  let S := steinerSymmetrization e he K; let pt (x y : ℝ) : R2 := WithLp.toLp 2 ![x, y]
  have hsq (p q : R2) : dist p q ^ 2 = (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 := by
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
  have hm (i : Fin 2) : Measurable fun p : R2 ↦ p.ofLp i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
  have hKm : MeasurableSet K := (measurableSet_Icc.preimage (hm 0)).inter ((measurableSet_le
    (measurable_const.mul (hm 0)) (hm 1)).inter (measurableSet_le (hm 1) ((measurable_const.mul
    (hm 0)).add measurable_const)))
  have hKconv : Convex ℝ K := fun _ hx _ hy _ _ _ _ _ ↦ by
    simp only [K, mem_ofPred_eq, mem_Icc, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hx hy ⊢; exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith,
        by nlinarith⟩
  have hKbdd : Bornology.IsBounded K := isBounded_iff_forall_norm_le.2 ⟨12, fun _ hp ↦
    le_of_sq_le_sq (by simp only [K, mem_ofPred_eq, mem_Icc] at hp; rw [PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two]; simp; nlinarith) (by norm_num)⟩
  have hK_S : S = box (Icc 0 1) (Ioo (-1 / 2) (1 / 2)) := ext fun p ↦ by
    simp only [S, box, mem_ofPred_eq, TauCeti.mem_steinerSymmetrization_iff, mem_eball,
      edist_zero_right, Real.eNorm_eq_ofReal_abs,
      show ⟪e, p⟫ = p.ofLp 1 by simp [e, EuclideanSpace.inner_single_left]]
    by_cases hx0 : p.ofLp 0 ∈ Icc 0 1
    · have hfib : {t : ℝ | p + t • e ∈ K} = Icc (10 * p.ofLp 0 - p.ofLp 1)
          (10 * p.ofLp 0 + 1 - p.ofLp 1) := ext fun t ↦ by
        change _ ∈ Icc 0 1 ∧ _ ∈ Icc _ _ ↔ t ∈ Icc _ _
        rw [show (p + t • e).ofLp 0 = p.ofLp 0 by simp [e],
          show (p + t • e).ofLp 1 = p.ofLp 1 + t by simp [e]]; simp only [hx0, true_and, mem_Icc]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
      rw [hfib, Real.volume_Icc, show 10 * p.ofLp 0 + 1 - p.ofLp 1 - (10 * p.ofLp 0 - p.ofLp 1) =
          1 by ring, ENNReal.ofReal_one, show (1 : ℝ≥0∞) / 2 = ofReal (1 / 2) by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2), ENNReal.ofReal_div_of_pos]
        norm_num, ENNReal.ofReal_lt_ofReal_iff (by norm_num), abs_lt, neg_div]
      exact ⟨fun h ↦ ⟨hx0, h⟩, (·.2)⟩
    · simp [show {t : ℝ | p + t • e ∈ K} = ∅ from eq_empty_iff_forall_notMem.2 fun _ h ↦
        hx0 (by simpa [K, e] using h.1), hx0]
  let ψ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)
  have hvol_eucl (T : Set R2) : volume T = (volume : Measure (ℝ × ℝ)) (ψ.symm ⁻¹' T) :=
    (((MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (Fin 2))).symm.measure_preimage_emb ψ.symm.measurableEmbedding T).symm
  have hbox (A B : Set ℝ) : volume (box A B) = volume A * volume B := by rw [hvol_eucl,
    show ψ.symm ⁻¹' box A B = A ×ˢ B by ext ⟨_, _⟩; rfl, Measure.volume_eq_prod, Measure.prod_prod]
  have hvol_S : volume S = 1 := by rw [hK_S, hbox, Real.volume_Icc, Real.volume_Ioo]; norm_num
  have hdiam_S : diam S ≤ 2 := by
    rw [hK_S]; refine diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ le_of_sq_le_sq ?_
      (by norm_num); simp only [box, mem_ofPred_eq, mem_Icc, mem_Ioo] at hx hy; rw [hsq]
    nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0 - 1), sq_nonneg (x.ofLp 0 - y.ofLp 0 + 1),
      sq_nonneg (x.ofLp 1 - y.ofLp 1 - 1), sq_nonneg (x.ofLp 1 - y.ofLp 1 + 1)]
  have hdiam_K : 10 ≤ diam K := (le_of_sq_le_sq (show (10 : ℝ) ^ 2 ≤ dist (pt 0 0) (pt 1 11) ^ 2
    by rw [hsq]; simp [pt]; norm_num) dist_nonneg).trans (dist_le_diam_of_mem hKbdd
      (by simp [K, pt]) (by simp [K, pt]; norm_num))
  have hper_S : minkowskiPerimeter volume S ≤ 5 := by
    rw [minkowskiPerimeter_def]; refine Filter.liminf_le_of_le (by isBoundedDefault) fun _ hb ↦
      ((Filter.Eventually.and ?_ hb).exists).elim fun _ ⟨h1, h2⟩ ↦ h2.trans h1
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, _⟩
    have hsub : thickening ε S ⊆ box (Ioo (-ε) (1 + ε)) (Ioo (-(1 / 2 + ε)) (1 / 2 + ε)) := by
      intro p hp; obtain ⟨q, hqK, hqp⟩ := mem_thickening_iff.1 hp; rw [hK_S] at hqK
      have h0 := abs_lt.1 ((PiLp.norm_apply_le (p - q) 0).trans_lt (dist_eq_norm p q ▸ hqp))
      have h1 := abs_lt.1 ((PiLp.norm_apply_le (p - q) 1).trans_lt (dist_eq_norm p q ▸ hqp))
      simp only [box, mem_ofPred_eq, mem_Icc, mem_Ioo, WithLp.ofLp_sub, Pi.sub_apply] at hqK h0 h1
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    refine ENNReal.div_le_of_le_mul ?_; rw [measure_sdiff (self_subset_thickening hε0 _)
      (TauCeti.nullMeasurableSet_steinerSymmetrization e he hKm.nullMeasurableSet)
      (hvol_S.symm ▸ ENNReal.one_ne_top), hvol_S, ← ENNReal.ofReal_one]
    refine (tsub_le_tsub_right ((measure_mono hsub).trans_eq <| by rw [hbox, Real.volume_Ioo,
      Real.volume_Ioo, show (1 + ε) - -ε = 1 + 2 * ε by ring, show (1 / 2 + ε) - -(1 / 2 + ε) =
      1 + 2 * ε by ring, ← ENNReal.ofReal_mul (by positivity)]) _).trans ?_
    rw [← ENNReal.ofReal_sub _ zero_le_one, ← ENNReal.ofReal_ofNat (n := 5),
      ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hper_K : 9 ≤ minkowskiPerimeter volume K := by
    rw [minkowskiPerimeter_def]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε ⟨hε0, _⟩
    let W : Set (ℝ × ℝ) := {q | q.2 ∈ Ioo 1 10 ∧ q.1 ∈ Ioo (q.2 / 10) (q.2 / 10 + ε)}
    have hmW : MeasurableSet W := (measurableSet_Ioo.preimage measurable_snd).inter
      ((measurableSet_lt (measurable_snd.div_const _) measurable_fst).inter (measurableSet_lt
        measurable_fst ((measurable_snd.div_const _).add measurable_const)))
    have hU_sub : W ⊆ ψ.symm ⁻¹' (thickening ε K \ K) := fun ⟨x, y⟩ ⟨hy, hx1, hx2⟩ ↦
      ⟨mem_thickening_iff.2 ⟨pt (y / 10) y, ⟨⟨by simp [pt]; linarith [hy.1],
        by simp [pt]; linarith [hy.2]⟩, ⟨by simp [pt]; linarith, by simp [pt]; linarith⟩⟩, by
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm, hsq]
        change Real.sqrt ((x - y / 10) ^ 2 + (y - y) ^ 2) < ε
        rw [sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
        linarith [show x < y / 10 + ε from hx2]⟩, fun h ↦ by
        have := h.2.1; change 10 * x ≤ y at this; linarith⟩
    have hU_vol : volume W = 9 * ofReal ε := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmW, show (fun y : ℝ ↦ volume
          ((fun x ↦ (x, y)) ⁻¹' W)) =
            (Ioo (1 : ℝ) 10).indicator fun _ ↦ ofReal ε from funext fun y ↦ by
        by_cases hy : y ∈ Ioo (1 : ℝ) 10
        · rw [Set.indicator_of_mem hy, show (fun x ↦ (x, y)) ⁻¹' W = Ioo (y / 10) (y / 10 + ε) by
            ext x; exact ⟨(·.2), fun h ↦ ⟨hy, h⟩⟩, Real.volume_Ioo]; ring_nf
        · rw [Set.indicator_of_notMem hy, show (fun x ↦ (x, y)) ⁻¹' W = ∅ by
            ext x; exact iff_of_false (fun h ↦ hy h.1) id, measure_empty],
        lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]; norm_num; ring
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hε0).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 (by rw [hvol_eucl, ← hU_vol]; exact measure_mono hU_sub)
  exact ⟨K, e, he, hKm, hKconv, hKbdd, hdiam_S.trans_lt (lt_of_lt_of_le (by norm_num) hdiam_K),
    hper_S.trans_lt (lt_of_lt_of_le (by norm_num) hper_K)⟩
end SteinerSymmetrization
end PaperLib.Geometry.RearrangePackingLaman
