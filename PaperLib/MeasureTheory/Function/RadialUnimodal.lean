/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Radial Unimodal Shift Inequalities (Davies's Lemma)

Unconditional proof under standard Lean axioms of Davies's radial unimodal shift inequality
(Davies 1987, Lemma 4) on any finite-dimensional real inner product space `E` equipped with
Lebesgue measure (`volume`), together with sharp strict-inequality criteria and concrete
`EuclideanSpace ℝ (Fin 2)` sharpness results:

$$\int_E f(\|z\|)\,h(\|z\|^2)\,dz \le \int_E f(\|z - a\|)\,h(\|z\|^2)\,dz$$

for measurable `f, h` with `f` monotone on `[0, ∞)` and `h` antitone on `[0, ∞)`.

## Main definitions

* `PaperLib.MeasureTheory.IsPointOfDecreaseOn`: `t₀ ≥ 0` is a point of strict decrease for
  `g : ℝ → ℝ` on `[0, ∞)` if `g v < g u` for `0 ≤ u < t₀ < v` when `t₀ > 0`, and `g v < g 0`
  for `v > 0` when `t₀ = 0`.

## Main results

* `PaperLib.MeasureTheory.lintegral_radial_shift_le`,
  `PaperLib.MeasureTheory.lintegral_radial_shift_lt`,
  `PaperLib.MeasureTheory.lintegral_radial_shift_lt_ofReal`: lower Lebesgue integral forms of
  Davies's radial unimodal shift inequality and strict-decrease criteria.
* `PaperLib.MeasureTheory.integral_radial_shift_le`,
  `PaperLib.MeasureTheory.integral_radial_shift_lt`,
  `PaperLib.MeasureTheory.integral_radial_shift_lt_of_strictAntiOn`: Bochner integral forms for
  integrable nonnegative functions on `E`.
* `PaperLib.MeasureTheory.exists_integral_radial_shift_strict_fin2`,
  `PaperLib.MeasureTheory.exists_integral_radial_shift_eq_at_zero_without_continuity`: existence of
  strict inequality on `EuclideanSpace ℝ (Fin 2)` and sharpness of right-continuity at `t₀ = 0`.

## References

* E. B. Davies, *Explicit Constants for Gaussian Upper Bounds on Heat Kernels*, Amer. J. Math.
  **109** (1987), no. 2, 319--333, doi:10.2307/2374577.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics, vol. 14, Amer.
  Math. Soc., Providence, RI, 2001, doi:10.1090/gsm/014, ISBN 0-8218-2783-9.
* A. Baernstein II, *Symmetrization in Analysis*, Cambridge Univ. Press, 2019,
  doi:10.1017/9781139020244.

## Tags

radial unimodal, Davies lemma, shift inequality, Gaussian, measure theory
-/

public section

noncomputable section

namespace PaperLib

open Filter Metric Set TauCeti Topology
open scoped ENNReal RealInnerProductSpace
open _root_.MeasureTheory

namespace MeasureTheory

/-! ### Points of decrease on `[0, ∞)` -/

section PointOfDecrease

/-- `t₀ ≥ 0` is a point of strict decrease for `g : ℝ → ℝ` on `[0, ∞)` if for `t₀ > 0`,
`g v < g u` whenever `0 ≤ u < t₀ < v`, and for `t₀ = 0`, `g v < g 0` whenever `v > 0`. -/
@[expose] def IsPointOfDecreaseOn (g : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  0 ≤ t₀ ∧
    (0 < t₀ → ∀ u ∈ Set.Ico 0 t₀, ∀ v ∈ Set.Ioi t₀, g v < g u) ∧
    (t₀ = 0 → ∀ v > 0, g v < g 0)

/-- Characterization of `PaperLib.MeasureTheory.IsPointOfDecreaseOn`. -/
theorem isPointOfDecreaseOn_iff (g : ℝ → ℝ) (t₀ : ℝ) :
    IsPointOfDecreaseOn g t₀ ↔
      0 ≤ t₀ ∧
        (0 < t₀ → ∀ u ∈ Set.Ico 0 t₀, ∀ v ∈ Set.Ioi t₀, g v < g u) ∧
        (t₀ = 0 → ∀ v > 0, g v < g 0) :=
  Iff.rfl

/-- Constructor for `PaperLib.MeasureTheory.IsPointOfDecreaseOn` at a positive threshold
`t₀ > 0`. -/
theorem isPointOfDecreaseOn_of_pos {g : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ u ∈ Set.Ico 0 t₀, ∀ v ∈ Set.Ioi t₀, g v < g u) :
    IsPointOfDecreaseOn g t₀ :=
  ⟨ht₀.le, fun _ ↦ h, fun h0 ↦ absurd h0 ht₀.ne'⟩

/-- Characterization of `PaperLib.MeasureTheory.IsPointOfDecreaseOn` at `0`. -/
theorem isPointOfDecreaseOn_zero_iff (g : ℝ → ℝ) :
    IsPointOfDecreaseOn g 0 ↔ ∀ v > 0, g v < g 0 :=
  ⟨fun h ↦ h.2.2 rfl, fun h ↦ ⟨le_rfl, fun h0 ↦ absurd h0 (lt_irrefl 0), fun _ ↦ h⟩⟩

/-- A point of decrease on `[0, ∞)` is nonnegative. -/
theorem IsPointOfDecreaseOn.nonneg {g : ℝ → ℝ} {t₀ : ℝ} (h : IsPointOfDecreaseOn g t₀) :
    0 ≤ t₀ :=
  h.1

/-- If `t₀` is a point of decrease for `g` and `0 ≤ u < t₀ < v`, then `g v < g u`. -/
theorem IsPointOfDecreaseOn.lt_of_lt_lt {g : ℝ → ℝ} {t₀ u v : ℝ}
    (h : IsPointOfDecreaseOn g t₀) (hu₀ : 0 ≤ u) (hu : u < t₀) (hv : t₀ < v) :
    g v < g u :=
  h.2.1 (hu₀.trans_lt hu) u ⟨hu₀, hu⟩ v hv

/-- If `0` is a point of decrease for `g` and `v > 0`, then `g v < g 0`. -/
theorem IsPointOfDecreaseOn.lt_of_zero_lt {g : ℝ → ℝ}
    (h : IsPointOfDecreaseOn g 0) {v : ℝ} (hv : 0 < v) : g v < g 0 :=
  h.2.2 rfl v hv

end PointOfDecrease

end MeasureTheory

namespace StrictAntiOn

/-- Every `t₀ ≥ 0` is a point of decrease for a function strictly antitone on `[0, ∞)`. -/
theorem isPointOfDecreaseOn {g : ℝ → ℝ}
    (hg : StrictAntiOn g (Set.Ici 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    PaperLib.MeasureTheory.IsPointOfDecreaseOn g t₀ :=
  ⟨ht₀,
    fun _ _ hu _ hv ↦ hg (mem_Ici.mpr hu.1) (mem_Ici.mpr (ht₀.trans hv.le)) (hu.2.trans hv),
    fun h0 _ hv ↦ hg (h0 ▸ mem_Ici.mpr le_rfl) (mem_Ici.mpr hv.le) (h0 ▸ hv)⟩

end StrictAntiOn

namespace MeasureTheory

/-! ### Reflection pairing and Davies (1987) Lemma 4 for `lintegral` -/

section LIntegralRadialShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ennreal_pair_add_defect_eq {a₀ a₁ b₀ b₁ : ℝ≥0∞}
    (ha : a₀ ≤ a₁) (hb : b₁ ≤ b₀) :
    a₁ * b₁ + a₀ * b₀ + (a₁ - a₀) * (b₀ - b₁) = a₀ * b₁ + a₁ * b₀ := by
  have h1 : (a₀ + (a₁ - a₀)) * b₁ + a₀ * (b₁ + (b₀ - b₁)) + (a₁ - a₀) * (b₀ - b₁) =
      a₁ * b₁ + a₀ * b₀ + (a₁ - a₀) * (b₀ - b₁) := by
    rw [add_tsub_cancel_of_le ha, add_tsub_cancel_of_le hb]
  have h2 : a₀ * b₁ + (a₀ + (a₁ - a₀)) * (b₁ + (b₀ - b₁)) = a₀ * b₁ + a₁ * b₀ := by
    rw [add_tsub_cancel_of_le ha, add_tsub_cancel_of_le hb]
  calc a₁ * b₁ + a₀ * b₀ + (a₁ - a₀) * (b₀ - b₁)
      = (a₀ + (a₁ - a₀)) * b₁ + a₀ * (b₁ + (b₀ - b₁)) + (a₁ - a₀) * (b₀ - b₁) := h1.symm
    _ = a₀ * b₁ + (a₀ + (a₁ - a₀)) * (b₁ + (b₀ - b₁)) := by ring
    _ = a₀ * b₁ + a₁ * b₀ := h2

private lemma lintegral_real_eq_lintegral_Ioi_add_sub (m : ℝ) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ t : ℝ, φ t = ∫⁻ s in Ioi (0 : ℝ), (φ (m + s) + φ (m - s)) := by
  have hpart : ∫⁻ t : ℝ, φ t = (∫⁻ t in Iic m, φ t) + (∫⁻ t in Ioi m, φ t) := by
    rw [← lintegral_add_compl φ measurableSet_Iic, compl_Iic]
  have hright : (∫⁻ t in Ioi m, φ t) = ∫⁻ s in Ioi (0 : ℝ), φ (m + s) := by
    have hmp := measurePreserving_add_left (volume : Measure ℝ) m
    have hpre : (fun s : ℝ ↦ m + s) ⁻¹' Ioi m = Ioi 0 := by
      ext s; simp [mem_Ioi]
    rw [← hmp.setLIntegral_comp_preimage_emb (Homeomorph.addLeft m).measurableEmbedding φ, hpre]
  have hleft : (∫⁻ t in Iic m, φ t) = ∫⁻ s in Ioi (0 : ℝ), φ (m - s) := by
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) m
    have hpre : (fun s : ℝ ↦ m - s) ⁻¹' Iio m = Ioi 0 := by
      ext s; simp [mem_Ioi]
    rw [setLIntegral_congr Iio_ae_eq_Iic.symm,
      ← hmp.setLIntegral_comp_preimage_emb (Homeomorph.subLeft m).measurableEmbedding φ, hpre]
  rw [hpart, hright, hleft, add_comm]
  exact (lintegral_add_left (hφ.comp (measurable_const.add measurable_id)) _).symm

private lemma lintegral_radial_shift_defect_eq {f h : ℝ → ℝ≥0∞}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hh_anti : AntitoneOn h (Set.Ici 0))
    {a : E} (ha : a ≠ 0) :
    let c : ℝ := ‖a‖
    let e : E := c⁻¹ • a
    let u₀ : (ℝ ∙ e)ᗮ → ℝ → ℝ := fun y s ↦ ‖y‖ ^ 2 + (s - c / 2) ^ 2
    let u₁ : (ℝ ∙ e)ᗮ → ℝ → ℝ := fun y s ↦ ‖y‖ ^ 2 + (s + c / 2) ^ 2
    let D : (ℝ ∙ e)ᗮ → ℝ → ℝ≥0∞ :=
      fun y s ↦ (f √(u₁ y s) - f √(u₀ y s)) * (h (u₀ y s) - h (u₁ y s))
    (∫⁻ z : E, f ‖z‖ * h (‖z‖ ^ 2)) +
        (∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ s in Ioi (0 : ℝ), D y s) =
      ∫⁻ z : E, f ‖z - a‖ * h (‖z‖ ^ 2) := by
  intro c e u₀ u₁ D
  -- Step 1: Decompose E ≃ (ℝ ∙ e)ᗮ × ℝ along the unit direction e = ‖a‖⁻¹ • a.
  have hc_pos : 0 < c := norm_pos_iff.mpr ha
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos, inv_mul_cancel₀ hc_pos.ne']
  have ha_eq : a = c • e := by
    simp only [e, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hmL : Measurable fun z : E ↦ f ‖z‖ * h (‖z‖ ^ 2) :=
    (hf_meas.comp continuous_norm.measurable).mul
      (hh_meas.comp (continuous_norm.pow 2).measurable)
  have hmR : Measurable fun z : E ↦ f ‖z - a‖ * h (‖z‖ ^ 2) :=
    (hf_meas.comp (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).mul
      (hh_meas.comp (continuous_norm.pow 2).measurable)
  rw [TauCeti.lintegral_eq_lintegral_lintegral_line e he hmL.aemeasurable,
    TauCeti.lintegral_eq_lintegral_lintegral_line e he hmR.aemeasurable]
  have hnorm_line : ∀ (y : (ℝ ∙ e)ᗮ) (t : ℝ),
      ‖(y : E) + t • e‖ = √(‖y‖ ^ 2 + t ^ 2) := fun y t ↦ by
    rw [← TauCeti.norm_add_smul_sq e he y t, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_shift : ∀ (y : (ℝ ∙ e)ᗮ) (t : ℝ),
      ‖(y : E) + t • e - a‖ = √(‖y‖ ^ 2 + (t - c) ^ 2) := fun y t ↦ by
    have hsub : (y : E) + t • e - a = (y : E) + (t - c) • e := by
      rw [ha_eq, sub_smul]; abel
    rw [hsub, hnorm_line]
  have hm_L_meas : Measurable fun y : (ℝ ∙ e)ᗮ ↦
      ∫⁻ t : ℝ, f ‖(y : E) + t • e‖ * h (‖(y : E) + t • e‖ ^ 2) := by
    have hcont : Continuous fun p : (ℝ ∙ e)ᗮ × ℝ ↦ (p.1 : E) + p.2 • e :=
      (continuous_subtype_val.comp continuous_fst).add (continuous_snd.smul continuous_const)
    exact Measurable.lintegral_prod_right' (hmL.comp hcont.measurable)
  rw [← lintegral_add_left hm_L_meas]
  refine lintegral_congr fun y ↦ ?_
  -- Step 2: Fold each line fiber around the midpoint c / 2 via t = c / 2 ± s (s > 0).
  let φL : ℝ → ℝ≥0∞ := fun t ↦ f √(‖y‖ ^ 2 + t ^ 2) * h (‖y‖ ^ 2 + t ^ 2)
  let φR : ℝ → ℝ≥0∞ := fun t ↦ f √(‖y‖ ^ 2 + (t - c) ^ 2) * h (‖y‖ ^ 2 + t ^ 2)
  have hφL_meas : Measurable φL :=
    (hf_meas.comp ((continuous_const.add (continuous_pow 2)).sqrt.measurable)).mul
      (hh_meas.comp (continuous_const.add (continuous_pow 2)).measurable)
  have hφR_meas : Measurable φR :=
    (hf_meas.comp
      ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).sqrt.measurable)).mul
      (hh_meas.comp (continuous_const.add (continuous_pow 2)).measurable)
  have hL_eq : (∫⁻ t : ℝ, f ‖(y : E) + t • e‖ * h (‖(y : E) + t • e‖ ^ 2)) =
      ∫⁻ t : ℝ, φL t :=
    lintegral_congr fun t ↦ by
      dsimp only [φL]
      rw [TauCeti.norm_add_smul_sq e he, hnorm_line]
  have hR_eq : (∫⁻ t : ℝ, f ‖(y : E) + t • e - a‖ * h (‖(y : E) + t • e‖ ^ 2)) =
      ∫⁻ t : ℝ, φR t :=
    lintegral_congr fun t ↦ by
      dsimp only [φR]
      rw [TauCeti.norm_add_smul_sq e he, hnorm_shift]
  rw [hL_eq, hR_eq, lintegral_real_eq_lintegral_Ioi_add_sub (c / 2) hφL_meas,
    lintegral_real_eq_lintegral_Ioi_add_sub (c / 2) hφR_meas]
  have hm_pair : Measurable fun s : ℝ ↦ φL (c / 2 + s) + φL (c / 2 - s) :=
    (hφL_meas.comp (continuous_const.add continuous_id).measurable).add
      (hφL_meas.comp (continuous_const.sub continuous_id).measurable)
  rw [← lintegral_add_left hm_pair]
  -- Step 3: Apply the pointwise ℝ≥0∞ reflection defect identity on s > 0.
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_pos : 0 < s := hs
  have hsq_lt : (s - c / 2) ^ 2 < (s + c / 2) ^ 2 := by
    have : 0 < 2 * s * c := by positivity
    linarith [show (s + c / 2) ^ 2 - (s - c / 2) ^ 2 = 2 * s * c by ring]
  have hu_le : u₀ y s ≤ u₁ y s := by
    dsimp only [u₀, u₁]; linarith
  have hu₀_nn : 0 ≤ u₀ y s := by positivity
  have hu₁_nn : 0 ≤ u₁ y s := by positivity
  have hsqrt_le : √(u₀ y s) ≤ √(u₁ y s) := Real.sqrt_le_sqrt hu_le
  have hf_le : f √(u₀ y s) ≤ f √(u₁ y s) :=
    hf_mono (mem_Ici.mpr (Real.sqrt_nonneg _)) (mem_Ici.mpr (Real.sqrt_nonneg _)) hsqrt_le
  have hh_le : h (u₁ y s) ≤ h (u₀ y s) :=
    hh_anti (mem_Ici.mpr hu₀_nn) (mem_Ici.mpr hu₁_nn) hu_le
  have hsub1 : (c / 2 + s) ^ 2 = (s + c / 2) ^ 2 := by ring
  have hsub2 : (c / 2 + s - c) ^ 2 = (s - c / 2) ^ 2 := by ring
  have hsub3 : (c / 2 - s) ^ 2 = (s - c / 2) ^ 2 := by ring
  have hsub4 : (c / 2 - s - c) ^ 2 = (s + c / 2) ^ 2 := by ring
  simpa only [φL, φR, D, u₀, u₁, hsub1, hsub2, hsub3, hsub4] using
    ennreal_pair_add_defect_eq hf_le hh_le

/-- **Davies (1987) Lemma 4 (`lintegral` form)**: on any finite-dimensional real inner product
space `E`, if `f, h : ℝ → ℝ≥0∞` are measurable with `f` monotone on `[0, ∞)` and `h` antitone on
`[0, ∞)`, then for every `a : E`,
$$\int_E f(\|z\|)\,h(\|z\|^2)\,dz \le \int_E f(\|z - a\|)\,h(\|z\|^2)\,dz.$$ -/
theorem lintegral_radial_shift_le {f h : ℝ → ℝ≥0∞}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hh_anti : AntitoneOn h (Set.Ici 0)) (a : E) :
    ∫⁻ z : E, f ‖z‖ * h (‖z‖ ^ 2) ≤ ∫⁻ z : E, f ‖z - a‖ * h (‖z‖ ^ 2) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [← lintegral_radial_shift_defect_eq hf_meas hh_meas hf_mono hh_anti ha]
    exact le_self_add

private lemma lintegral_prod_Ioi_pos_of_isOpen {e : E} {D : (ℝ ∙ e)ᗮ → ℝ → ℝ≥0∞}
    (hD_meas : Measurable fun p : (ℝ ∙ e)ᗮ × ℝ ↦ D p.1 p.2)
    {W : Set ((ℝ ∙ e)ᗮ × ℝ)} (hW_open : IsOpen W)
    {p₀ : (ℝ ∙ e)ᗮ × ℝ} (hp₀ : p₀ ∈ W)
    (hW_Ioi : ∀ p ∈ W, 0 < p.2) (hW_pos : ∀ p ∈ W, 0 < D p.1 p.2) :
    0 < ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ s in Ioi (0 : ℝ), D y s := by
  obtain ⟨U, V, hU_open, hV_open, hp₀U, hp₀V, hUV_sub⟩ :=
    isOpen_prod_iff.mp hW_open p₀.1 p₀.2 hp₀
  have hm_outer : Measurable fun y : (ℝ ∙ e)ᗮ ↦ ∫⁻ s in Ioi (0 : ℝ), D y s :=
    Measurable.lintegral_prod_right' hD_meas
  have hm_slice : ∀ y : (ℝ ∙ e)ᗮ, Measurable (D y) :=
    fun y ↦ hD_meas.comp (measurable_const.prodMk measurable_id)
  have hU_sub : U ⊆ Function.support fun y : (ℝ ∙ e)ᗮ ↦ ∫⁻ s in Ioi (0 : ℝ), D y s := by
    intro y hyU
    have hV_sub_Ioi : V ⊆ Ioi (0 : ℝ) := fun s hsV ↦ hW_Ioi (y, s) (hUV_sub ⟨hyU, hsV⟩)
    have hV_sub_supp : V ⊆ Function.support (D y) :=
      fun s hsV ↦ (hW_pos (y, s) (hUV_sub ⟨hyU, hsV⟩)).ne'
    have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨p₀.2, hp₀V⟩
    have hslice_pos : 0 < ∫⁻ s in V, D y s := by
      rw [setLIntegral_pos_iff (hm_slice y)]
      exact hV_pos.trans_le (measure_mono (subset_inter hV_sub_supp Subset.rfl))
    exact (hslice_pos.trans_le (lintegral_mono_set hV_sub_Ioi)).ne'
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨p₀.1, hp₀U⟩
  rw [lintegral_pos_iff_support hm_outer]
  exact hU_pos.trans_le (measure_mono hU_sub)

private lemma lintegral_defect_pos_of_pos {f h : ℝ → ℝ≥0∞} {e : E} {c t₀ : ℝ}
    (hc_pos : 0 < c) (ht₀_pos : 0 < t₀)
    (hf_dec : ∀ u ∈ Set.Ico 0 t₀, ∀ v ∈ Set.Ioi t₀, f √u < f √v)
    (hh_dec : ∀ u ∈ Set.Ico 0 t₀, ∀ v ∈ Set.Ioi t₀, h v < h u)
    {u₀ u₁ : (ℝ ∙ e)ᗮ × ℝ → ℝ}
    (hu₀_def : u₀ = fun p ↦ ‖p.1‖ ^ 2 + (p.2 - c / 2) ^ 2)
    (hu₁_def : u₁ = fun p ↦ ‖p.1‖ ^ 2 + (p.2 + c / 2) ^ 2)
    (hu₀_cont : Continuous u₀) (hu₁_cont : Continuous u₁)
    (hD_meas : Measurable fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      (f √(u₁ p) - f √(u₀ p)) * (h (u₀ p) - h (u₁ p))) :
    0 < ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ s in Ioi (0 : ℝ),
      (f √(u₁ (y, s)) - f √(u₀ (y, s))) * (h (u₀ (y, s)) - h (u₁ (y, s))) := by
  let s₀ : ℝ := max (c / 2) √t₀
  let W : Set ((ℝ ∙ e)ᗮ × ℝ) := {p | 0 < p.2 ∧ u₀ p < t₀ ∧ t₀ < u₁ p}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt hu₀_cont continuous_const).inter (isOpen_lt continuous_const hu₁_cont))
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (half_pos hc_pos) (le_max_left _ _)
  have hu₀_lt : u₀ (0, s₀) < t₀ := by
    rw [hu₀_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rcases le_total √t₀ (c / 2) with hle | hle
    · have : s₀ = c / 2 := max_eq_left hle
      rwa [this, sub_self, zero_pow two_ne_zero]
    · have : s₀ = √t₀ := max_eq_right hle
      rw [this]
      calc (√t₀ - c / 2) ^ 2 < (√t₀) ^ 2 := by
            exact sq_lt_sq' (by linarith) (sub_lt_self _ (half_pos hc_pos))
        _ = t₀ := Real.sq_sqrt ht₀_pos.le
  have hu₁_gt : t₀ < u₁ (0, s₀) := by
    rw [hu₁_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have h1 : √t₀ < s₀ + c / 2 := by linarith [le_max_right (c / 2) √t₀]
    have h2 : 0 ≤ √t₀ := Real.sqrt_nonneg _
    calc t₀ = (√t₀) ^ 2 := (Real.sq_sqrt ht₀_pos.le).symm
      _ < (s₀ + c / 2) ^ 2 := by nlinarith
  refine lintegral_prod_Ioi_pos_of_isOpen hD_meas hW_open
    (p₀ := ((0 : (ℝ ∙ e)ᗮ), s₀)) ⟨hs₀_pos, hu₀_lt, hu₁_gt⟩ (fun p hp ↦ hp.1)
    fun p hp ↦ ENNReal.mul_pos
      (tsub_pos_iff_lt.mpr (hf_dec _ ⟨by rw [hu₀_def]; positivity, hp.2.1⟩ _ hp.2.2)).ne'
      (tsub_pos_iff_lt.mpr (hh_dec _ ⟨by rw [hu₀_def]; positivity, hp.2.1⟩ _ hp.2.2)).ne'

private lemma lintegral_defect_pos_of_zero {f h : ℝ → ℝ≥0∞} {e : E} {c : ℝ}
    (hc_pos : 0 < c) (hf_mono : MonotoneOn f (Set.Ici 0)) (hh_anti : AntitoneOn h (Set.Ici 0))
    (hf_dec0 : ∀ v > 0, f 0 < f √v) (hh_dec0 : ∀ v > 0, h v < h 0)
    (hf_cont0 : ContinuousWithinAt (fun d ↦ f (√d)) (Set.Ici 0) 0)
    (hh_cont0 : ContinuousWithinAt h (Set.Ici 0) 0)
    {u₀ u₁ : (ℝ ∙ e)ᗮ × ℝ → ℝ}
    (hu₀_def : u₀ = fun p ↦ ‖p.1‖ ^ 2 + (p.2 - c / 2) ^ 2)
    (hu₁_def : u₁ = fun p ↦ ‖p.1‖ ^ 2 + (p.2 + c / 2) ^ 2)
    (hu₀_cont : Continuous u₀) (hu₁_cont : Continuous u₁)
    (hD_meas : Measurable fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      (f √(u₁ p) - f √(u₀ p)) * (h (u₀ p) - h (u₁ p))) :
    0 < ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ s in Ioi (0 : ℝ),
      (f √(u₁ (y, s)) - f √(u₀ (y, s))) * (h (u₀ (y, s)) - h (u₁ (y, s))) := by
  let v₀ : ℝ := c ^ 2 / 2
  have hv₀_pos : 0 < v₀ := by positivity
  have hf0_lt : f √0 < f √v₀ := by simpa only [Real.sqrt_zero] using hf_dec0 v₀ hv₀_pos
  have hh0_gt : h v₀ < h 0 := hh_dec0 v₀ hv₀_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hf_cont0.eventually (isOpen_Iio.mem_nhds hf0_lt))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hh_cont0.eventually (isOpen_Ioi.mem_nhds hh0_gt))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let W : Set ((ℝ ∙ e)ᗮ × ℝ) := {p | 0 < p.2 ∧ u₀ p < δ ∧ v₀ < u₁ p}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt hu₀_cont continuous_const).inter (isOpen_lt continuous_const hu₁_cont))
  have hp₀W : ((0 : (ℝ ∙ e)ᗮ), c / 2) ∈ W := by
    refine ⟨half_pos hc_pos, ?_, ?_⟩
    · simp [hu₀_def, hδ_pos]
    · rw [hu₁_def]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, v₀]
      nlinarith [sq_pos_of_pos hc_pos]
  refine lintegral_prod_Ioi_pos_of_isOpen hD_meas hW_open hp₀W
    (fun p hp ↦ hp.1) fun p hp ↦ ?_
  have hu₀_nn : 0 ≤ u₀ p := by rw [hu₀_def]; positivity
  have hu₀_dist : dist (u₀ p) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu₀_nn]
    exact hp.2.1
  have hf_u₀_lt : f √(u₀ p) < f √v₀ :=
    hδ₁ ⟨lt_of_lt_of_le hu₀_dist (min_le_left _ _), mem_Ici.mpr hu₀_nn⟩
  have hh_u₀_gt : h v₀ < h (u₀ p) :=
    hδ₂ ⟨lt_of_lt_of_le hu₀_dist (min_le_right _ _), mem_Ici.mpr hu₀_nn⟩
  have hf_v₀_le : f √v₀ ≤ f √(u₁ p) :=
    hf_mono (mem_Ici.mpr (Real.sqrt_nonneg _)) (mem_Ici.mpr (Real.sqrt_nonneg _))
      (Real.sqrt_le_sqrt hp.2.2.le)
  have hh_u₁_le : h (u₁ p) ≤ h v₀ :=
    hh_anti (mem_Ici.mpr hv₀_pos.le) (mem_Ici.mpr (hv₀_pos.le.trans hp.2.2.le)) hp.2.2.le
  exact ENNReal.mul_pos
    (tsub_pos_iff_lt.mpr (hf_u₀_lt.trans_le hf_v₀_le)).ne'
    (tsub_pos_iff_lt.mpr (hh_u₁_le.trans_lt hh_u₀_gt)).ne'

/-- **Strict Davies (1987) Lemma 4 (`lintegral` form)**: if `a ≠ 0`, the left-hand integral is
finite, and `f(√·)` and `h` share a point of strict decrease `t₀ ≥ 0` on `[0, ∞)` (with
right-continuity within `[0, ∞)` at `0` when `t₀ = 0`), then the inequality is strict. -/
theorem lintegral_radial_shift_lt {f h : ℝ → ℝ≥0∞}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hh_anti : AntitoneOn h (Set.Ici 0))
    {a : E} (ha : a ≠ 0)
    (hfin : (∫⁻ z : E, f ‖z‖ * h (‖z‖ ^ 2)) < ∞)
    (ht₀ : ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      (0 < t₀ →
        (∀ u ∈ Set.Ico 0 t₀, ∀ v ∈ Set.Ioi t₀, f √u < f √v) ∧
        (∀ u ∈ Set.Ico 0 t₀, ∀ v ∈ Set.Ioi t₀, h v < h u)) ∧
      (t₀ = 0 →
        (∀ v > 0, f 0 < f √v) ∧ (∀ v > 0, h v < h 0) ∧
        ContinuousWithinAt (fun d ↦ f (√d)) (Set.Ici 0) 0 ∧
        ContinuousWithinAt h (Set.Ici 0) 0)) :
    (∫⁻ z : E, f ‖z‖ * h (‖z‖ ^ 2)) < ∫⁻ z : E, f ‖z - a‖ * h (‖z‖ ^ 2) := by
  obtain ⟨t₀, ht₀_nn, hpos, hzero⟩ := ht₀
  have hc_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let c : ℝ := ‖a‖
  let e : E := c⁻¹ • a
  let u₀ : (ℝ ∙ e)ᗮ × ℝ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + (p.2 - c / 2) ^ 2
  let u₁ : (ℝ ∙ e)ᗮ × ℝ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + (p.2 + c / 2) ^ 2
  have hu₀_cont : Continuous u₀ :=
    ((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)
  have hu₁_cont : Continuous u₁ :=
    ((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_snd.add continuous_const).pow 2)
  have hD_meas : Measurable fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      (f √(u₁ p) - f √(u₀ p)) * (h (u₀ p) - h (u₁ p)) :=
    ((hf_meas.comp hu₁_cont.sqrt.measurable).sub
      (hf_meas.comp hu₀_cont.sqrt.measurable)).mul
      ((hh_meas.comp hu₀_cont.measurable).sub (hh_meas.comp hu₁_cont.measurable))
  have hD_pos : 0 < ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ s in Ioi (0 : ℝ),
      (f √(u₁ (y, s)) - f √(u₀ (y, s))) * (h (u₀ (y, s)) - h (u₁ (y, s))) := by
    rcases lt_or_eq_of_le ht₀_nn with ht₀_pos | rfl
    · obtain ⟨hf_dec, hh_dec⟩ := hpos ht₀_pos
      exact lintegral_defect_pos_of_pos hc_pos ht₀_pos hf_dec hh_dec rfl rfl hu₀_cont hu₁_cont
        hD_meas
    · obtain ⟨hf_dec0, hh_dec0, hf_cont0, hh_cont0⟩ := hzero rfl
      exact lintegral_defect_pos_of_zero hc_pos hf_mono hh_anti hf_dec0 hh_dec0 hf_cont0 hh_cont0
        rfl rfl hu₀_cont hu₁_cont hD_meas
  rw [← lintegral_radial_shift_defect_eq hf_meas hh_meas hf_mono hh_anti ha]
  exact ENNReal.lt_add_right hfin.ne hD_pos.ne'

/-- **Strict Davies (1987) Lemma 4 (`lintegral` of `ENNReal.ofReal` form)**: connects real-valued
functions satisfying `PaperLib.MeasureTheory.IsPointOfDecreaseOn` directly to
`PaperLib.MeasureTheory.lintegral_radial_shift_lt`. -/
theorem lintegral_radial_shift_lt_ofReal {f h : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hh_nn : ∀ t ≥ 0, 0 ≤ h t)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hh_anti : AntitoneOn h (Set.Ici 0))
    {a : E} (ha : a ≠ 0)
    (hfin : (∫⁻ z : E, ENNReal.ofReal (f ‖z‖) * ENNReal.ofReal (h (‖z‖ ^ 2))) < ∞)
    (ht₀ : ∃ t₀ : ℝ, IsPointOfDecreaseOn (fun d ↦ -(f (√d))) t₀ ∧
      IsPointOfDecreaseOn h t₀ ∧
      (t₀ = 0 → ContinuousWithinAt (fun d ↦ f (√d)) (Set.Ici 0) 0 ∧
        ContinuousWithinAt h (Set.Ici 0) 0)) :
    (∫⁻ z : E, ENNReal.ofReal (f ‖z‖) * ENNReal.ofReal (h (‖z‖ ^ 2))) <
      ∫⁻ z : E, ENNReal.ofReal (f ‖z - a‖) * ENNReal.ofReal (h (‖z‖ ^ 2)) := by
  obtain ⟨t₀, hf_dec, hh_dec, hcont⟩ := ht₀
  refine lintegral_radial_shift_lt (ENNReal.measurable_ofReal.comp hf_meas)
    (ENNReal.measurable_ofReal.comp hh_meas)
    (fun u hu v hv huv ↦ ENNReal.ofReal_le_ofReal (hf_mono hu hv huv))
    (fun u hu v hv huv ↦ ENNReal.ofReal_le_ofReal (hh_anti hu hv huv))
    ha hfin ⟨t₀, hf_dec.nonneg, ?_, ?_⟩
  · intro _
    refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
    · have hlt : f √u < f √v := by
        simpa only [neg_lt_neg_iff] using hf_dec.lt_of_lt_lt hu.1 hu.2 hv
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hf_nn _ (Real.sqrt_nonneg _)) hlt)).mpr
        hlt
    · have hlt : h v < h u := hh_dec.lt_of_lt_lt hu.1 hu.2 hv
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt (hh_nn _ (hf_dec.nonneg.trans hv.le)) hlt)).mpr hlt
  · intro ht₀_zero
    subst ht₀_zero
    obtain ⟨hf_c, hh_c⟩ := hcont rfl
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, ?_, ?_⟩
    · have hlt : f 0 < f √v := by
        simpa only [Real.sqrt_zero, neg_lt_neg_iff] using hf_dec.lt_of_zero_lt hv
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hf_nn 0 le_rfl) hlt)).mpr hlt
    · have hlt : h v < h 0 := hh_dec.lt_of_zero_lt hv
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hh_nn _ hv.le) hlt)).mpr hlt
    · exact ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt hf_c
    · exact ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt hh_c

end LIntegralRadialShift

/-! ### Bochner integral forms of Davies (1987) Lemma 4 -/

section BochnerRadialShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_radial_eq_toReal_lintegral {f h : ℝ → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hh_nn : ∀ t ≥ 0, 0 ≤ h t)
    {g : E → ℝ} (hg_nn : ∀ z : E, 0 ≤ g z)
    (hint : Integrable (fun z : E ↦ f (g z) * h (‖z‖ ^ 2))) :
    (∫ z : E, f (g z) * h (‖z‖ ^ 2)) =
      (∫⁻ z : E, ENNReal.ofReal (f (g z)) * ENNReal.ofReal (h (‖z‖ ^ 2))).toReal := by
  have hnonneg : 0 ≤ᵐ[volume] fun z : E ↦ f (g z) * h (‖z‖ ^ 2) :=
    .of_forall fun z ↦ mul_nonneg (hf_nn _ (hg_nn z)) (hh_nn _ (sq_nonneg _))
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hint.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun z ↦ ENNReal.ofReal_mul (hf_nn _ (hg_nn z))

private lemma lintegral_ofReal_radial_lt_top {f h : ℝ → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hh_nn : ∀ t ≥ 0, 0 ≤ h t)
    {g : E → ℝ} (hg_nn : ∀ z : E, 0 ≤ g z)
    (hint : Integrable (fun z : E ↦ f (g z) * h (‖z‖ ^ 2))) :
    (∫⁻ z : E, ENNReal.ofReal (f (g z)) * ENNReal.ofReal (h (‖z‖ ^ 2))) < ∞ := by
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦
    mul_nonneg (hf_nn _ (hg_nn z)) (hh_nn _ (sq_nonneg _)))] at hfin
  simpa only [ENNReal.ofReal_mul (hf_nn _ (hg_nn _))] using hfin

/-- **Davies (1987) Lemma 4 (Bochner integral form)**: on any finite-dimensional real inner
product space `E`, if `f, h : ℝ → ℝ` are measurable, nonnegative on `[0, ∞)`, with `f` monotone
on `[0, ∞)` and `h` antitone on `[0, ∞)`, and both sides are integrable, then for every `a : E`,
$$\int_E f(\|z\|)\,h(\|z\|^2)\,dz \le \int_E f(\|z - a\|)\,h(\|z\|^2)\,dz.$$ -/
theorem integral_radial_shift_le {f h : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hh_nn : ∀ t ≥ 0, 0 ≤ h t)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hh_anti : AntitoneOn h (Set.Ici 0)) (a : E)
    (hL_int : Integrable (fun z : E ↦ f ‖z‖ * h (‖z‖ ^ 2)))
    (hR_int : Integrable (fun z : E ↦ f ‖z - a‖ * h (‖z‖ ^ 2))) :
    (∫ z : E, f ‖z‖ * h (‖z‖ ^ 2)) ≤ ∫ z : E, f ‖z - a‖ * h (‖z‖ ^ 2) := by
  rw [integral_radial_eq_toReal_lintegral hf_nn hh_nn (fun _ ↦ norm_nonneg _) hL_int,
    integral_radial_eq_toReal_lintegral hf_nn hh_nn (fun _ ↦ norm_nonneg _) hR_int]
  have hR_fin : (∫⁻ z : E, ENNReal.ofReal (f ‖z - a‖) * ENNReal.ofReal (h (‖z‖ ^ 2))) ≠ ∞ :=
    (lintegral_ofReal_radial_lt_top hf_nn hh_nn (fun _ ↦ norm_nonneg _) hR_int).ne
  refine ENNReal.toReal_mono hR_fin ?_
  exact lintegral_radial_shift_le (ENNReal.measurable_ofReal.comp hf_meas)
    (ENNReal.measurable_ofReal.comp hh_meas)
    (fun u hu v hv huv ↦ ENNReal.ofReal_le_ofReal (hf_mono hu hv huv))
    (fun u hu v hv huv ↦ ENNReal.ofReal_le_ofReal (hh_anti hu hv huv)) a

/-- **Strict Davies (1987) Lemma 4 (Bochner integral form)**: if `a ≠ 0`, both integrands are
integrable, and `d ↦ -f(√d)` and `h` share a point of strict decrease `t₀ ≥ 0` on `[0, ∞)` (with
right-continuity within `[0, ∞)` at `0` when `t₀ = 0`), then
$$\int_E f(\|z\|)\,h(\|z\|^2)\,dz < \int_E f(\|z - a\|)\,h(\|z\|^2)\,dz.$$ -/
theorem integral_radial_shift_lt {f h : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hh_nn : ∀ t ≥ 0, 0 ≤ h t)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hh_anti : AntitoneOn h (Set.Ici 0))
    {a : E} (ha : a ≠ 0)
    (hL_int : Integrable (fun z : E ↦ f ‖z‖ * h (‖z‖ ^ 2)))
    (hR_int : Integrable (fun z : E ↦ f ‖z - a‖ * h (‖z‖ ^ 2)))
    (ht₀ : ∃ t₀ : ℝ, IsPointOfDecreaseOn (fun d ↦ -(f (√d))) t₀ ∧
      IsPointOfDecreaseOn h t₀ ∧
      (t₀ = 0 → ContinuousWithinAt (fun d ↦ f (√d)) (Set.Ici 0) 0 ∧
        ContinuousWithinAt h (Set.Ici 0) 0)) :
    (∫ z : E, f ‖z‖ * h (‖z‖ ^ 2)) < ∫ z : E, f ‖z - a‖ * h (‖z‖ ^ 2) := by
  rw [integral_radial_eq_toReal_lintegral hf_nn hh_nn (fun _ ↦ norm_nonneg _) hL_int,
    integral_radial_eq_toReal_lintegral hf_nn hh_nn (fun _ ↦ norm_nonneg _) hR_int]
  have hL_fin := lintegral_ofReal_radial_lt_top hf_nn hh_nn (fun _ ↦ norm_nonneg _) hL_int
  have hR_fin := lintegral_ofReal_radial_lt_top hf_nn hh_nn (fun _ ↦ norm_nonneg _) hR_int
  exact ENNReal.toReal_strict_mono hR_fin.ne
    (lintegral_radial_shift_lt_ofReal hf_meas hh_meas hf_nn hh_nn hf_mono hh_anti ha hL_fin ht₀)

/-- **Strict Davies (1987) Lemma 4 for monotone `f` right-continuous at `0` with `f 0 < f r`
and strictly antitone `h`**: selects a strictly positive threshold `t₀ > 0` where `f(√·)` rises
strictly across `t₀` and `h` drops strictly, avoiding any right-continuity assumption on `h`. -/
theorem integral_radial_shift_lt_of_strictAntiOn {f h : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hh_nn : ∀ t ≥ 0, 0 ≤ h t)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hh_anti : StrictAntiOn h (Set.Ici 0))
    (hf_cont0 : ContinuousWithinAt f (Set.Ici 0) 0) (hf_lt : ∃ r > 0, f 0 < f r)
    {a : E} (ha : a ≠ 0)
    (hL_int : Integrable (fun z : E ↦ f ‖z‖ * h (‖z‖ ^ 2)))
    (hR_int : Integrable (fun z : E ↦ f ‖z - a‖ * h (‖z‖ ^ 2))) :
    (∫ z : E, f ‖z‖ * h (‖z‖ ^ 2)) < ∫ z : E, f ‖z - a‖ * h (‖z‖ ^ 2) := by
  obtain ⟨r, hr_pos, hfr⟩ := hf_lt
  let m : ℝ := (f 0 + f r) / 2
  have hf0_lt_m : f 0 < m := by dsimp [m]; linarith
  have hm_lt_fr : m < f r := by dsimp [m]; linarith
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ m ≤ f s}
  have hS_ne : S.Nonempty := ⟨r, hr_pos.le, hm_lt_fr.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  let t₁ : ℝ := sInf S
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hf_cont0.eventually (isOpen_Iio.mem_nhds hf0_lt_m))
  have ht₁_ge : δ ≤ t₁ := le_csInf hS_ne fun s hs ↦ by
    by_contra! hs_lt
    have hdist : dist s 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact (hδ ⟨hdist, hs.1⟩).not_ge hs.2
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hδ_pos ht₁_ge
  let t₀ : ℝ := t₁ ^ 2
  have ht₀_pos : 0 < t₀ := sq_pos_of_pos ht₁_pos
  have hf_dec : IsPointOfDecreaseOn (fun d ↦ -(f (√d))) t₀ := by
    refine ⟨ht₀_pos.le, fun _ u hu v hv ↦ ?_, fun h0 ↦ absurd h0 ht₀_pos.ne'⟩
    rw [neg_lt_neg_iff]
    have hsqrt_u_lt : √u < t₁ := by
      by_contra! hle
      have hsq : t₁ ^ 2 ≤ u := by nlinarith [Real.sq_sqrt hu.1]
      exact (hu.2 : u < t₀).not_ge hsq
    have hfu_lt : f √u < m := by
      by_contra! hge
      have hmem : √u ∈ S := ⟨Real.sqrt_nonneg u, hge⟩
      exact hsqrt_u_lt.not_ge (csInf_le hS_bdd hmem)
    have hsqrt_v_gt : t₁ < √v := by
      by_contra! hle
      have hv_nn : 0 ≤ v := le_trans ht₀_pos.le (le_of_lt hv)
      have hsq : v ≤ t₁ ^ 2 := by nlinarith [Real.sq_sqrt hv_nn, Real.sqrt_nonneg v]
      exact (hv : t₀ < v).not_ge hsq
    obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne hsqrt_v_gt
    exact hfu_lt.trans_le (hsS.2.trans (hf_mono hsS.1 (Real.sqrt_nonneg v) hs_lt.le))
  exact integral_radial_shift_lt hf_meas hh_meas hf_nn hh_nn hf_mono hh_anti.antitoneOn ha
    hL_int hR_int ⟨t₀, hf_dec, PaperLib.StrictAntiOn.isPointOfDecreaseOn hh_anti ht₀_pos.le,
      fun h0 ↦ absurd h0 ht₀_pos.ne'⟩

end BochnerRadialShift

/-! ### Sharpness and strictness examples on `EuclideanSpace ℝ (Fin 2)` and `ℝ` -/

section SharpnessResults

private lemma integrable_exp_neg_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : E ↦ Real.exp (-c * ‖z‖ ^ 2)) := by
  have hbase : Integrable (fun z : E ↦ Real.exp (c / 4) * Real.exp (-(c * ‖z‖))) :=
    (TauCeti.integrable_exp_neg_mul_norm volume hc).const_mul (Real.exp (c / 4))
  have hm : Measurable fun z : E ↦ Real.exp (-c * ‖z‖ ^ 2) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_norm.pow 2).measurable)
  refine hbase.mono' hm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (‖z‖ - 1 / 2)]

private lemma integrable_min_sq_one_mul_gauss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : E) :
    Integrable (fun z : E ↦ min (‖z - a‖ ^ 2) 1 * Real.exp (-‖z‖ ^ 2 / 2)) := by
  have hgauss : Integrable (fun z : E ↦ Real.exp (-‖z‖ ^ 2 / 2)) := by
    simpa only [show ∀ z : E, -(1 / 2 : ℝ) * ‖z‖ ^ 2 = -‖z‖ ^ 2 / 2 from fun z ↦ by ring] using
      integrable_exp_neg_mul_norm_sq (E := E) (by norm_num : (0 : ℝ) < 1 / 2)
  have hcont : Continuous fun z : E ↦ min (‖z - a‖ ^ 2) 1 * Real.exp (-‖z‖ ^ 2 / 2) :=
    (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).min continuous_const).mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2))
  refine hgauss.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (min_le_right _ _)

private lemma strict_integrable_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Integrable (fun z : E ↦ min (‖z‖ ^ 2) 1 * Real.exp (-‖z‖ ^ 2 / 2)) := by
  simpa only [sub_zero] using integrable_min_sq_one_mul_gauss (0 : E)

private lemma strict_witness_hf_dec :
    IsPointOfDecreaseOn (fun d ↦ -min (√d ^ 2) (1 : ℝ)) (1 / 2) := by
  refine ⟨by norm_num, fun _ u hu v hv ↦ ?_, fun h0 ↦ by norm_num at h0⟩
  rw [neg_lt_neg_iff, Real.sq_sqrt hu.1, Real.sq_sqrt (by linarith [hu.1, hu.2, hv.out]),
    min_eq_left (by linarith [hu.2])]
  exact lt_min (hu.2.trans hv) (by linarith [hu.2])

private lemma strict_witness_hh_dec :
    IsPointOfDecreaseOn (fun d : ℝ ↦ Real.exp (-d / 2)) (1 / 2) :=
  PaperLib.StrictAntiOn.isPointOfDecreaseOn
    (fun u _ v _ huv ↦ Real.exp_lt_exp.mpr (by linarith)) (by norm_num)

private theorem integral_radial_shift_strict_fin2_witness
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) :
    0 < (∫ z : EuclideanSpace ℝ (Fin 2), min (‖z‖ ^ 2) 1 * Real.exp (-‖z‖ ^ 2 / 2)) ∧
      (∫ z : EuclideanSpace ℝ (Fin 2), min (‖z‖ ^ 2) 1 * Real.exp (-‖z‖ ^ 2 / 2)) <
        ∫ z : EuclideanSpace ℝ (Fin 2), min (‖z - a‖ ^ 2) 1 * Real.exp (-‖z‖ ^ 2 / 2) := by
  let f : ℝ → ℝ := fun s ↦ min (s ^ 2) 1
  let h : ℝ → ℝ := fun d ↦ Real.exp (-d / 2)
  have hf_cont : Continuous f := (continuous_pow 2).min continuous_const
  have hh_cont : Continuous h := Real.continuous_exp.comp (continuous_neg.div_const 2)
  have hf_nn : ∀ t ≥ 0, 0 ≤ f t := fun t _ ↦ le_min (sq_nonneg t) zero_le_one
  have hh_nn : ∀ t ≥ 0, 0 ≤ h t := fun t _ ↦ (Real.exp_pos _).le
  have hf_mono : MonotoneOn f (Set.Ici 0) := fun u hu v _ huv ↦
    min_le_min (pow_le_pow_left₀ hu huv 2) le_rfl
  have hh_anti : AntitoneOn h (Set.Ici 0) := fun u _ v _ huv ↦
    Real.exp_le_exp.mpr (by linarith)
  have hL_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z‖ * h (‖z‖ ^ 2)) :=
    strict_integrable_left
  have hR_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z - a‖ * h (‖z‖ ^ 2)) :=
    integrable_min_sq_one_mul_gauss a
  have hL_pos : 0 < ∫ z : EuclideanSpace ℝ (Fin 2), f ‖z‖ * h (‖z‖ ^ 2) := by
    rw [integral_pos_iff_support_of_nonneg
      (fun z ↦ mul_nonneg (hf_nn _ (norm_nonneg _)) (hh_nn _ (sq_nonneg _))) hL_int]
    obtain ⟨z₀, hz₀⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_one
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < f ‖z‖ * h (‖z‖ ^ 2)} :=
      isOpen_lt continuous_const
        ((hf_cont.comp continuous_norm).mul (hh_cont.comp (continuous_norm.pow 2)))
    have hz₀_mem : z₀ ∈ {z : EuclideanSpace ℝ (Fin 2) | 0 < f ‖z‖ * h (‖z‖ ^ 2)} := by
      simp only [mem_ofPred_eq, f, h, hz₀, one_pow, min_self, one_mul]
      exact Real.exp_pos _
    exact (hopen.measure_pos volume ⟨z₀, hz₀_mem⟩).trans_le
      (measure_mono fun z hz ↦ ne_of_gt hz)
  refine ⟨hL_pos, integral_radial_shift_lt hf_cont.measurable hh_cont.measurable
    hf_nn hh_nn hf_mono hh_anti ha hL_int hR_int
    ⟨1 / 2, strict_witness_hf_dec, strict_witness_hh_dec, fun h0 ↦ by norm_num at h0⟩⟩

/-- Existence of a strict radial-shift inequality on `EuclideanSpace ℝ (Fin 2)` with strictly
positive left-hand side and a common point of strict decrease. -/
theorem exists_integral_radial_shift_strict_fin2 :
    ∃ (f h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin 2)),
      Measurable f ∧ Measurable h ∧
      (∀ t ≥ 0, 0 ≤ f t) ∧ (∀ t ≥ 0, 0 ≤ h t) ∧
      MonotoneOn f (Set.Ici 0) ∧ AntitoneOn h (Set.Ici 0) ∧ a ≠ 0 ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z‖ * h (‖z‖ ^ 2)) ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z - a‖ * h (‖z‖ ^ 2)) ∧
      (∃ t₀ : ℝ, IsPointOfDecreaseOn (fun d ↦ -(f (√d))) t₀ ∧ IsPointOfDecreaseOn h t₀) ∧
      0 < (∫ z : EuclideanSpace ℝ (Fin 2), f ‖z‖ * h (‖z‖ ^ 2)) ∧
      (∫ z : EuclideanSpace ℝ (Fin 2), f ‖z‖ * h (‖z‖ ^ 2)) <
        ∫ z : EuclideanSpace ℝ (Fin 2), f ‖z - a‖ * h (‖z‖ ^ 2) := by
  obtain ⟨a, ha_norm⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_one
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let f : ℝ → ℝ := fun s ↦ min (s ^ 2) 1
  let h : ℝ → ℝ := fun d ↦ Real.exp (-d / 2)
  have hf_cont : Continuous f := (continuous_pow 2).min continuous_const
  have hh_cont : Continuous h := Real.continuous_exp.comp (continuous_neg.div_const 2)
  obtain ⟨hpos, hlt⟩ := integral_radial_shift_strict_fin2_witness ha
  exact ⟨f, h, a, hf_cont.measurable, hh_cont.measurable,
    fun t _ ↦ le_min (sq_nonneg t) zero_le_one, fun t _ ↦ (Real.exp_pos _).le,
    fun u hu v _ huv ↦ min_le_min (pow_le_pow_left₀ hu huv 2) le_rfl,
    fun u _ v _ huv ↦ Real.exp_le_exp.mpr (by linarith),
    ha, strict_integrable_left, integrable_min_sq_one_mul_gauss a,
    ⟨1 / 2, strict_witness_hf_dec, strict_witness_hh_dec⟩, hpos, hlt⟩

-- One-dimensional `t₀ = 0` continuous strict example on `ℝ`.
example {a : ℝ} (ha : a ≠ 0) :
    (∫ z : ℝ, min (‖z‖ ^ 2) 1 * Real.exp (-‖z‖ ^ 2 / 2)) <
      ∫ z : ℝ, min (‖z - a‖ ^ 2) 1 * Real.exp (-‖z‖ ^ 2 / 2) := by
  let f : ℝ → ℝ := fun s ↦ min (s ^ 2) 1
  let h : ℝ → ℝ := fun d ↦ Real.exp (-d / 2)
  have hf_cont : Continuous f := (continuous_pow 2).min continuous_const
  have hh_cont : Continuous h := Real.continuous_exp.comp (continuous_neg.div_const 2)
  have hf_dec0 : IsPointOfDecreaseOn (fun d ↦ -(f (√d))) 0 := by
    refine ⟨le_rfl, fun h0 ↦ absurd h0 (lt_irrefl 0), fun _ v hv ↦ ?_⟩
    rw [neg_lt_neg_iff]
    dsimp only [f]
    rw [Real.sqrt_zero, zero_pow two_ne_zero, min_eq_left zero_le_one, Real.sq_sqrt hv.le]
    exact lt_min hv zero_lt_one
  have hh_dec0 : IsPointOfDecreaseOn h 0 :=
    PaperLib.StrictAntiOn.isPointOfDecreaseOn
      (fun u _ v _ huv ↦ Real.exp_lt_exp.mpr (by linarith)) le_rfl
  exact integral_radial_shift_lt hf_cont.measurable hh_cont.measurable
    (fun t _ ↦ le_min (sq_nonneg t) zero_le_one) (fun t _ ↦ (Real.exp_pos _).le)
    (fun u hu v _ huv ↦ min_le_min (pow_le_pow_left₀ hu huv 2) le_rfl)
    (fun u _ v _ huv ↦ Real.exp_le_exp.mpr (by linarith))
    ha strict_integrable_left (integrable_min_sq_one_mul_gauss a)
    ⟨0, hf_dec0, hh_dec0, fun _ ↦
      ⟨(hf_cont.comp Real.continuous_sqrt).continuousWithinAt, hh_cont.continuousWithinAt⟩⟩

private theorem integral_radial_shift_eq_at_zero_without_continuity_witness
    (a : EuclideanSpace ℝ (Fin 2)) :
    let f : ℝ → ℝ := fun s ↦ if s = 0 then 0 else 1
    let h : ℝ → ℝ := fun d ↦ Real.exp (-d)
    Measurable f ∧ Measurable h ∧
      (∀ t ≥ 0, 0 ≤ f t) ∧ (∀ t ≥ 0, 0 ≤ h t) ∧
      MonotoneOn f (Set.Ici 0) ∧ AntitoneOn h (Set.Ici 0) ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z‖ * h (‖z‖ ^ 2)) ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z - a‖ * h (‖z‖ ^ 2)) ∧
      IsPointOfDecreaseOn (fun d ↦ -(f (√d))) 0 ∧ IsPointOfDecreaseOn h 0 ∧
      0 < (∫ z : EuclideanSpace ℝ (Fin 2), f ‖z‖ * h (‖z‖ ^ 2)) ∧
      (∫ z : EuclideanSpace ℝ (Fin 2), f ‖z‖ * h (‖z‖ ^ 2)) =
        ∫ z : EuclideanSpace ℝ (Fin 2), f ‖z - a‖ * h (‖z‖ ^ 2) := by
  intro f h
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hh_cont : Continuous h := Real.continuous_exp.comp continuous_neg
  have hf_nn : ∀ t ≥ 0, 0 ≤ f t := fun t _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hh_nn : ∀ t ≥ 0, 0 ≤ h t := fun t _ ↦ (Real.exp_pos _).le
  have hf_mono : MonotoneOn f (Set.Ici 0) := fun u hu v _ huv ↦ by
    by_cases hu0 : u = 0
    · simp only [f, hu0, ↓reduceIte]; split_ifs <;> norm_num
    · have hv0 : v ≠ 0 := by linarith [lt_of_le_of_ne hu (Ne.symm hu0)]
      simp only [f, hu0, ↓reduceIte, hv0, le_refl]
  have hh_anti : AntitoneOn h (Set.Ici 0) := fun u _ v _ huv ↦
    Real.exp_le_exp.mpr (neg_le_neg huv)
  have hgauss : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖z‖ ^ 2)) := by
    simpa only [neg_one_mul] using
      integrable_exp_neg_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) one_pos
  have hsing : ∀ x : EuclideanSpace ℝ (Fin 2), volume ({x} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    fun x ↦ measure_singleton x
  have hL_ae : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z‖ * h (‖z‖ ^ 2)) =ᵐ[volume]
      fun z : EuclideanSpace ℝ (Fin 2) ↦ h (‖z‖ ^ 2) := by
    have hne : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) ∂volume, z ≠ 0 := by
      rw [ae_iff]; simp [hsing 0]
    filter_upwards [hne] with z hz
    simp [f, norm_ne_zero_iff.mpr hz]
  have hR_ae : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z - a‖ * h (‖z‖ ^ 2)) =ᵐ[volume]
      fun z : EuclideanSpace ℝ (Fin 2) ↦ h (‖z‖ ^ 2) := by
    have hne : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) ∂volume, z ≠ a := by
      rw [ae_iff]; simp [hsing a]
    filter_upwards [hne] with z hz
    simp [f, norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)]
  have hL_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z‖ * h (‖z‖ ^ 2)) :=
    hgauss.congr hL_ae.symm
  have hR_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z - a‖ * h (‖z‖ ^ 2)) :=
    hgauss.congr hR_ae.symm
  have hf_dec : IsPointOfDecreaseOn (fun d ↦ -(f (√d))) 0 := by
    refine ⟨le_rfl, fun h0 ↦ absurd h0 (lt_irrefl 0), fun _ v hv ↦ ?_⟩
    have hv_ne : √v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    simp [f, hv_ne]
  have hh_dec : IsPointOfDecreaseOn h 0 :=
    PaperLib.StrictAntiOn.isPointOfDecreaseOn
      (fun u _ v _ huv ↦ Real.exp_lt_exp.mpr (neg_lt_neg huv)) le_rfl
  have hgauss_pos : 0 < ∫ z : EuclideanSpace ℝ (Fin 2), h (‖z‖ ^ 2) := by
    rw [integral_pos_iff_support_of_nonneg (fun z ↦ hh_nn _ (sq_nonneg _)) hgauss]
    have hsupp : Function.support (fun z : EuclideanSpace ℝ (Fin 2) ↦ h (‖z‖ ^ 2)) = univ := by
      ext z; simp [h, (Real.exp_pos _).ne']
    rw [hsupp]
    exact isOpen_univ.measure_pos volume univ_nonempty
  refine ⟨hf_meas, hh_cont.measurable, hf_nn, hh_nn, hf_mono, hh_anti, hL_int, hR_int,
    hf_dec, hh_dec, ?_, ?_⟩
  · rw [integral_congr_ae hL_ae]; exact hgauss_pos
  · rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae]

/-- Sharpness of right-continuity at `t₀ = 0`: on `EuclideanSpace ℝ (Fin 2)`, there exist
measurable nonnegative `f, h` (monotone and antitone on `[0, ∞)`, respectively) and `a ≠ 0`
such that `d ↦ -f(√d)` and `h` share `0` as a point of strict decrease, yet equality holds
between the unshifted and shifted integrals. -/
theorem exists_integral_radial_shift_eq_at_zero_without_continuity :
    ∃ (f h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin 2)),
      Measurable f ∧ Measurable h ∧
      (∀ t ≥ 0, 0 ≤ f t) ∧ (∀ t ≥ 0, 0 ≤ h t) ∧
      MonotoneOn f (Set.Ici 0) ∧ AntitoneOn h (Set.Ici 0) ∧ a ≠ 0 ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z‖ * h (‖z‖ ^ 2)) ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z - a‖ * h (‖z‖ ^ 2)) ∧
      IsPointOfDecreaseOn (fun d ↦ -(f (√d))) 0 ∧ IsPointOfDecreaseOn h 0 ∧
      0 < (∫ z : EuclideanSpace ℝ (Fin 2), f ‖z‖ * h (‖z‖ ^ 2)) ∧
      (∫ z : EuclideanSpace ℝ (Fin 2), f ‖z‖ * h (‖z‖ ^ 2)) =
        ∫ z : EuclideanSpace ℝ (Fin 2), f ‖z - a‖ * h (‖z‖ ^ 2) := by
  obtain ⟨a, ha_norm⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_one
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    integral_radial_shift_eq_at_zero_without_continuity_witness a
  exact ⟨_, _, a, h1, h2, h3, h4, h5, h6, ha, h7, h8, h9, h10, h11, h12⟩

end SharpnessResults

end MeasureTheory

end PaperLib
