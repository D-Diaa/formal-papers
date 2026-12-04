module

public import PaperLib.MeasureTheory.Integral.HardyInequality.OneDim

import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Classical Hardy Inequalities

Sharp two-dimensional classical Hardy averaging inequalities on `(0, ∞) × (0, ∞)` and on
bounded rectangles `(0, a) × (0, b)` for `1 < p` in both extended nonnegative (`ℝ≥0∞`) and real
Bochner (`ℝ`) settings, together with automatic local integrability and a concrete product
indicator witness.

## Main declarations

- Averaging operators & API: `PaperLib.MeasureTheory.eHardyAverage2D`,
  `PaperLib.MeasureTheory.hardyAverage2D`, `PaperLib.MeasureTheory.eHardyAverage2D_def`,
  `PaperLib.MeasureTheory.hardyAverage2D_def`, `PaperLib.MeasureTheory.eHardyAverage2D_zero`,
  `PaperLib.MeasureTheory.eHardyAverage2D_of_nonpos_left`,
  `PaperLib.MeasureTheory.eHardyAverage2D_of_nonpos_right`,
  `PaperLib.MeasureTheory.hardyAverage2D_zero`,
  `PaperLib.MeasureTheory.hardyAverage2D_of_zero_left`,
  `PaperLib.MeasureTheory.hardyAverage2D_of_zero_right`,
  `PaperLib.MeasureTheory.eHardyAverage2D_mono`,
  `PaperLib.MeasureTheory.eHardyAverage2D_mono_ae`,
  `PaperLib.MeasureTheory.eHardyAverage2D_congr_ae`,
  `PaperLib.MeasureTheory.eHardyAverage2D_eq_eHardyAverage_comp`,
  `PaperLib.MeasureTheory.hardyAverage2D_eq_inv_mul_intervalIntegral`,
  `PaperLib.MeasureTheory.measurable_eHardyAverage2D`,
  `PaperLib.MeasureTheory.enorm_hardyAverage2D_le_eHardyAverage2D_enorm`
- Sharp `ℝ≥0∞` 2D Hardy inequalities: `PaperLib.MeasureTheory.lintegral_eHardyAverage2D_rpow_le`,
  `PaperLib.MeasureTheory.lintegral_eHardyAverage2D_rpow_Ioo_le`
- Local integrability & Bochner 2D Hardy inequalities:
  `PaperLib.MeasureTheory.integrableOn_Ioo_prod_of_integrableOn_rpow_Ioi`,
  `PaperLib.MeasureTheory.integrableOn_Ioo_prod_of_integrableOn_rpow_Ioo`,
  `PaperLib.MeasureTheory.integrableOn_hardyAverage2D_rpow_Ioi`,
  `PaperLib.MeasureTheory.integral_hardyAverage2D_rpow_Ioi_le`,
  `PaperLib.MeasureTheory.integrableOn_hardyAverage2D_rpow_Ioo`,
  `PaperLib.MeasureTheory.integral_hardyAverage2D_rpow_Ioo_le`
- Non-vacuity & strict-inequality witness:
  `PaperLib.MeasureTheory.hardyAverage2D_indicator_Ioo_unit_prod_eq`,
  `PaperLib.MeasureTheory.hardyAverage2D_indicator_Ioo_unit_prod_lt_Ioi`

## Source correspondence

Standalone measure-theoretic module building on
`PaperLib.MeasureTheory.Integral.HardyInequality.OneDim` via Tonelli's theorem and iterated 1D
Hardy inequalities with sharp constant `(p / (p - 1)) ^ (2 * p)` for `1 < p`.
-/

public section
namespace PaperLib.MeasureTheory
open Filter _root_.MeasureTheory Set
open scoped ENNReal

/-! ### Section 1: Two-Dimensional Classical Hardy Averaging Operators and API -/

/-- Extended-nonnegative 2D Hardy averaging operator
`(A₂ f)(x, y) = (x * y)⁻¹ * ∫⁻ (s, t) in (0, x) × (0, y), f (s, t)`. -/
noncomputable def eHardyAverage2D (f : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (z.1 * z.2))⁻¹ * ∫⁻ w in Ioo 0 z.1 ×ˢ Ioo 0 z.2, f w

/-- Real-valued 2D Hardy averaging operator
`(A₂ f)(x, y) = (x * y)⁻¹ * ∫ (s, t) in (0, x) × (0, y), f (s, t)`. -/
noncomputable def hardyAverage2D (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 * z.2)⁻¹ * ∫ w in Ioo 0 z.1 ×ˢ Ioo 0 z.2, f w

/-- Definitional unfolding of `eHardyAverage2D`. -/
theorem eHardyAverage2D_def (f : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) :
    eHardyAverage2D f z = (ENNReal.ofReal (z.1 * z.2))⁻¹ * ∫⁻ w in Ioo 0 z.1 ×ˢ Ioo 0 z.2, f w :=
  by rfl

/-- Definitional unfolding of `hardyAverage2D`. -/
theorem hardyAverage2D_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hardyAverage2D f z = (z.1 * z.2)⁻¹ * ∫ w in Ioo 0 z.1 ×ˢ Ioo 0 z.2, f w := by rfl

@[simp] theorem eHardyAverage2D_zero (z : ℝ × ℝ) : eHardyAverage2D 0 z = 0 := by
  simp [eHardyAverage2D_def]

@[simp] theorem eHardyAverage2D_of_nonpos_left (f : ℝ × ℝ → ℝ≥0∞) {z : ℝ × ℝ} (hz : z.1 ≤ 0) :
    eHardyAverage2D f z = 0 := by
  simp [eHardyAverage2D_def, Ioo_eq_empty_of_le hz]

@[simp] theorem eHardyAverage2D_of_nonpos_right (f : ℝ × ℝ → ℝ≥0∞) {z : ℝ × ℝ} (hz : z.2 ≤ 0) :
    eHardyAverage2D f z = 0 := by
  simp [eHardyAverage2D_def, Ioo_eq_empty_of_le hz]

@[simp] theorem hardyAverage2D_zero (z : ℝ × ℝ) : hardyAverage2D 0 z = 0 := by
  simp [hardyAverage2D_def]

@[simp] theorem hardyAverage2D_of_zero_left (f : ℝ × ℝ → ℝ) (y : ℝ) :
    hardyAverage2D f (0, y) = 0 := by
  simp [hardyAverage2D_def]

@[simp] theorem hardyAverage2D_of_zero_right (f : ℝ × ℝ → ℝ) (x : ℝ) :
    hardyAverage2D f (x, 0) = 0 := by
  simp [hardyAverage2D_def]

/-- Pointwise monotonicity of `eHardyAverage2D`. -/
theorem eHardyAverage2D_mono {f g : ℝ × ℝ → ℝ≥0∞} (hfg : f ≤ g) (z : ℝ × ℝ) :
    eHardyAverage2D f z ≤ eHardyAverage2D g z := by
  rw [eHardyAverage2D_def, eHardyAverage2D_def]
  exact mul_le_mul_right (lintegral_mono hfg) _

/-- Almost-everywhere monotonicity of `eHardyAverage2D` on `(0, ∞) × (0, ∞)`. -/
theorem eHardyAverage2D_mono_ae {f g : ℝ × ℝ → ℝ≥0∞}
    (hfg : ∀ᵐ w ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), f w ≤ g w) (z : ℝ × ℝ) :
    eHardyAverage2D f z ≤ eHardyAverage2D g z := by
  rw [eHardyAverage2D_def, eHardyAverage2D_def]
  exact mul_le_mul_right (lintegral_mono_ae
    (ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono Ioo_subset_Ioi_self Ioo_subset_Ioi_self) hfg)) _

/-- Almost-everywhere congruence of `eHardyAverage2D` on `(0, ∞) × (0, ∞)`. -/
theorem eHardyAverage2D_congr_ae {f g : ℝ × ℝ → ℝ≥0∞}
    (hfg : ∀ᵐ w ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), f w = g w) (z : ℝ × ℝ) :
    eHardyAverage2D f z = eHardyAverage2D g z := by
  rw [eHardyAverage2D_def, eHardyAverage2D_def]
  congr 1
  exact lintegral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono Ioo_subset_Ioi_self Ioo_subset_Ioi_self) hfg)

/-- Iterated 1D representation of `eHardyAverage2D` on `(0, x) × (0, y)` (`0 < x`, `0 < y`)
for any a.e. measurable `f : ℝ × ℝ → ℝ≥0∞` on `(0, x) × (0, y)`. -/
theorem eHardyAverage2D_eq_eHardyAverage_comp (f : ℝ × ℝ → ℝ≥0∞) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hf : AEMeasurable f (volume.restrict (Ioo 0 x ×ˢ Ioo 0 y))) :
    eHardyAverage2D f (x, y) = eHardyAverage (fun s ↦ eHardyAverage (fun t ↦ f (s, t)) y) x := by
  rw [eHardyAverage2D_def, eHardyAverage_eq_inv_mul_lintegral]
  simp_rw [eHardyAverage_eq_inv_mul_lintegral]
  have hinv_top : (ENNReal.ofReal y)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hy).ne'
  rw [lintegral_const_mul' _ _ hinv_top, ← mul_assoc, ENNReal.ofReal_mul hx.le,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hx).ne') (Or.inl ENNReal.ofReal_ne_top)]
  congr 1
  rw [Measure.volume_eq_prod]
  exact setLIntegral_prod f (by rwa [← Measure.volume_eq_prod])

/-- Iterated interval-integral representation of `hardyAverage2D` for `0 ≤ x`, `0 ≤ y` when
`f` is integrable on `(0, x) × (0, y)`. -/
theorem hardyAverage2D_eq_inv_mul_intervalIntegral (f : ℝ × ℝ → ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : IntegrableOn f (Ioo 0 x ×ˢ Ioo 0 y)) :
    hardyAverage2D f (x, y) = (x * y)⁻¹ * ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, f (s, t) := by
  rw [hardyAverage2D_def, Measure.volume_eq_prod,
    setIntegral_prod f (by rwa [← Measure.volume_eq_prod]),
    intervalIntegral.integral_of_le hx, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy]

private lemma measurable_setLIntegral_Ioo_prod {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun z : ℝ × ℝ ↦ ∫⁻ w in Ioo 0 z.1 ×ˢ Ioo 0 z.2, f w := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.1.2}
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      ((measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd)
          (measurable_snd.comp measurable_fst))))
  have hF : Measurable (S.indicator (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ f p.2)) :=
    (hf.comp measurable_snd).indicator hS_m
  have h_eq : (fun z : ℝ × ℝ ↦ ∫⁻ w in Ioo 0 z.1 ×ˢ Ioo 0 z.2, f w) =
      fun z : ℝ × ℝ ↦ ∫⁻ w, S.indicator (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ f p.2) (z, w) := by
    ext z
    rw [← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ Ioo 0 z.1 ×ˢ Ioo 0 z.2
    · have hmem : (z, w) ∈ S := ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩
      simp [indicator_of_mem hw, indicator_of_mem hmem]
    · have hnot : (z, w) ∉ S := fun h ↦ hw ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
      simp [indicator_of_notMem hw, indicator_of_notMem hnot]
  rw [h_eq]
  exact hF.lintegral_prod_right'

/-- Measurability of `eHardyAverage2D f` for every measurable `f : ℝ × ℝ → ℝ≥0∞`. -/
theorem measurable_eHardyAverage2D {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (eHardyAverage2D f) := by
  have hfun : eHardyAverage2D f =
      fun z ↦ (ENNReal.ofReal (z.1 * z.2))⁻¹ * ∫⁻ w in Ioo 0 z.1 ×ˢ Ioo 0 z.2, f w :=
    funext (eHardyAverage2D_def f)
  rw [hfun]
  exact (ENNReal.measurable_ofReal.comp (measurable_fst.mul measurable_snd)).inv.mul
    (measurable_setLIntegral_Ioo_prod hf)

/-- Extended-norm domination of `hardyAverage2D f z` by
`eHardyAverage2D (fun w ↦ ‖f w‖ₑ) z` for `0 ≤ z.1` and `0 ≤ z.2`. -/
theorem enorm_hardyAverage2D_le_eHardyAverage2D_enorm (f : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    ‖hardyAverage2D f z‖ₑ ≤ eHardyAverage2D (fun w ↦ ‖f w‖ₑ) z := by
  rw [hardyAverage2D_def, eHardyAverage2D_def, eNorm_mul,
    Real.eNorm_eq_ofReal (inv_nonneg.mpr (mul_nonneg hz1 hz2))]
  rcases eq_or_lt_of_le (mul_nonneg hz1 hz2) with h0 | hpos
  · simp [← h0]
  · rw [ENNReal.ofReal_inv_of_pos hpos]
    exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm f) _

/-! ### Section 2: Sharp 2D `L^p` Hardy Inequalities in `ℝ≥0∞` -/

private lemma measurable_eHardyAverage_curry {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun z : ℝ × ℝ ↦ eHardyAverage (fun t ↦ f (z.1, t)) z.2 := by
  let S : Set ((ℝ × ℝ) × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1.2}
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
  have hF : Measurable (S.indicator (fun p : (ℝ × ℝ) × ℝ ↦ f (p.1.1, p.2))) :=
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator hS_m
  have hint : Measurable fun z : ℝ × ℝ ↦ ∫⁻ t in Ioo 0 z.2, f (z.1, t) := by
    have h_eq : (fun z : ℝ × ℝ ↦ ∫⁻ t in Ioo 0 z.2, f (z.1, t)) =
        fun z : ℝ × ℝ ↦ ∫⁻ t, S.indicator (fun p : (ℝ × ℝ) × ℝ ↦ f (p.1.1, p.2)) (z, t) := by
      ext z
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Ioo 0 z.2
      · simp [indicator_of_mem ht, indicator_of_mem (show (z, t) ∈ S from ht)]
      · simp [indicator_of_notMem ht, indicator_of_notMem (show (z, t) ∉ S from ht)]
    rw [h_eq]
    exact hF.lintegral_prod_right'
  have hfun : (fun z : ℝ × ℝ ↦ eHardyAverage (fun t ↦ f (z.1, t)) z.2) =
      fun z : ℝ × ℝ ↦ (ENNReal.ofReal z.2)⁻¹ * ∫⁻ t in Ioo 0 z.2, f (z.1, t) :=
    funext fun z ↦ eHardyAverage_eq_inv_mul_lintegral _ _
  rw [hfun]
  exact (ENNReal.measurable_ofReal.comp measurable_snd).inv.mul hint

private lemma lintegral_eHardyAverage2D_rpow_prod_le {p : ℝ} (hp : 1 < p)
    {s₁ s₂ : Set ℝ} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    (hs₁_pos : s₁ ⊆ Ioi (0 : ℝ)) (hs₂_pos : s₂ ⊆ Ioi (0 : ℝ))
    (hs_down : ∀ z ∈ s₁ ×ˢ s₂, Ioo 0 z.1 ×ˢ Ioo 0 z.2 ⊆ s₁ ×ˢ s₂)
    (h1 : ∀ {u : ℝ → ℝ≥0∞}, Measurable u →
      ∫⁻ x in s₁, (eHardyAverage u x) ^ p ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in s₁, u x ^ p)
    (h2 : ∀ {u : ℝ → ℝ≥0∞}, Measurable u →
      ∫⁻ y in s₂, (eHardyAverage u y) ^ p ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ y in s₂, u y ^ p)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (s₁ ×ˢ s₂))) :
    ∫⁻ z in s₁ ×ˢ s₂, (eHardyAverage2D f z) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ (2 * p)) * ∫⁻ z in s₁ ×ˢ s₂, f z ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let f₀ : ℝ × ℝ → ℝ≥0∞ := hf.mk f
  have hf₀_m : Measurable f₀ := hf.measurable_mk
  have hf₀_ae : ∀ᵐ z ∂volume.restrict (s₁ ×ˢ s₂), f z = f₀ z := hf.ae_eq_mk
  have hL_eq : ∫⁻ z in s₁ ×ˢ s₂, (eHardyAverage2D f z) ^ p =
      ∫⁻ z in s₁ ×ˢ s₂, (eHardyAverage2D f₀ z) ^ p := by
    refine setLIntegral_congr_fun (hs₁.prod hs₂) fun z hz ↦ ?_
    congr 1
    rw [eHardyAverage2D_def, eHardyAverage2D_def]
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (hs_down z hz) hf₀_ae)
  have hR_eq : ∫⁻ z in s₁ ×ˢ s₂, f z ^ p = ∫⁻ z in s₁ ×ˢ s₂, f₀ z ^ p :=
    lintegral_congr_ae (hf₀_ae.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hL_eq, hR_eq]
  let g : ℝ × ℝ → ℝ≥0∞ := fun z ↦ eHardyAverage (fun t ↦ f₀ (z.1, t)) z.2
  have hg_m : Measurable g := measurable_eHardyAverage_curry hf₀_m
  have hF_m : Measurable fun z : ℝ × ℝ ↦ (eHardyAverage2D f₀ z) ^ p :=
    (measurable_eHardyAverage2D hf₀_m).pow_const p
  have h_step1 : ∫⁻ z in s₁ ×ˢ s₂, (eHardyAverage2D f₀ z) ^ p =
      ∫⁻ y in s₂, ∫⁻ x in s₁, (eHardyAverage (fun s ↦ g (s, y)) x) ^ p := by
    rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hF_m.aemeasurable]
    refine setLIntegral_congr_fun hs₂ fun y hy ↦ ?_
    refine setLIntegral_congr_fun hs₁ fun x hx ↦ ?_
    rw [eHardyAverage2D_eq_eHardyAverage_comp f₀ (hs₁_pos hx) (hs₂_pos hy) hf₀_m.aemeasurable]
  have h_step2 : ∫⁻ y in s₂, ∫⁻ x in s₁, (eHardyAverage (fun s ↦ g (s, y)) x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ y in s₂, ∫⁻ s in s₁, g (s, y) ^ p := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hs₂ (Eventually.of_forall fun y _ ↦ ?_)
    exact h1 (hg_m.comp measurable_prodMk_right)
  have h_swap : ∫⁻ y in s₂, ∫⁻ s in s₁, g (s, y) ^ p =
      ∫⁻ s in s₁, ∫⁻ y in s₂, g (s, y) ^ p := by
    have hgp : Measurable fun z : ℝ × ℝ ↦ g z ^ p := hg_m.pow_const p
    rw [← setLIntegral_prod_symm (fun z ↦ g z ^ p) hgp.aemeasurable,
      setLIntegral_prod (fun z ↦ g z ^ p) hgp.aemeasurable]
  have h_step3 : ∫⁻ s in s₁, ∫⁻ y in s₂, g (s, y) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ z in s₁ ×ˢ s₂, f₀ z ^ p := by
    rw [Measure.volume_eq_prod, setLIntegral_prod _ (hf₀_m.pow_const p).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hs₁ (Eventually.of_forall fun s _ ↦ ?_)
    exact h2 (hf₀_m.comp measurable_prodMk_left)
  calc ∫⁻ z in s₁ ×ˢ s₂, (eHardyAverage2D f₀ z) ^ p
      = ∫⁻ y in s₂, ∫⁻ x in s₁, (eHardyAverage (fun s ↦ g (s, y)) x) ^ p := h_step1
    _ ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ y in s₂, ∫⁻ s in s₁, g (s, y) ^ p := h_step2
    _ = ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ s in s₁, ∫⁻ y in s₂, g (s, y) ^ p := by rw [h_swap]
    _ ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) *
          (ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ z in s₁ ×ˢ s₂, f₀ z ^ p) :=
        mul_le_mul_right h_step3 _
    _ = ENNReal.ofReal ((p / (p - 1)) ^ (2 * p)) * ∫⁻ z in s₁ ×ˢ s₂, f₀ z ^ p := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hp0 hp1).le p),
          ← Real.rpow_add (div_pos hp0 hp1), show p + p = 2 * p by ring]

/-- **Sharp 2D classical Hardy inequality on `(0, ∞) × (0, ∞)` in `ℝ≥0∞`**:
for `1 < p` and any a.e. measurable `f : ℝ × ℝ → ℝ≥0∞` on `(0, ∞) × (0, ∞)`, the `L^p` Lebesgue
integral of `eHardyAverage2D f` is bounded by
`ENNReal.ofReal ((p / (p - 1)) ^ (2 * p)) * ∫⁻ z in Ioi 0 ×ˢ Ioi 0, f z ^ p`. -/
theorem lintegral_eHardyAverage2D_rpow_le {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))) :
    ∫⁻ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (eHardyAverage2D f z) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ (2 * p)) *
        ∫⁻ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f z ^ p :=
  lintegral_eHardyAverage2D_rpow_prod_le hp measurableSet_Ioi measurableSet_Ioi
    Subset.rfl Subset.rfl (fun _ _ ↦ Set.prod_mono Ioo_subset_Ioi_self Ioo_subset_Ioi_self)
    (fun hu ↦ lintegral_eHardyAverage_rpow_le hp hu.aemeasurable)
    (fun hu ↦ lintegral_eHardyAverage_rpow_le hp hu.aemeasurable) hf

/-- **Sharp 2D classical Hardy inequality on `(0, a) × (0, b)` in `ℝ≥0∞`**:
for `1 < p`, `0 < a`, `0 < b`, and any a.e. measurable `f : ℝ × ℝ → ℝ≥0∞` on
`(0, a) × (0, b)`. -/
theorem lintegral_eHardyAverage2D_rpow_Ioo_le {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioo 0 a ×ˢ Ioo 0 b))) :
    ∫⁻ z in Ioo 0 a ×ˢ Ioo 0 b, (eHardyAverage2D f z) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ (2 * p)) * ∫⁻ z in Ioo 0 a ×ˢ Ioo 0 b, f z ^ p :=
  lintegral_eHardyAverage2D_rpow_prod_le hp measurableSet_Ioo measurableSet_Ioo
    Ioo_subset_Ioi_self Ioo_subset_Ioi_self
    (fun _ hz ↦ Set.prod_mono (Ioo_subset_Ioo_right hz.1.2.le) (Ioo_subset_Ioo_right hz.2.2.le))
    (fun hu ↦ lintegral_eHardyAverage_rpow_Ioo_le hp ha hu.aemeasurable)
    (fun hu ↦ lintegral_eHardyAverage_rpow_Ioo_le hp hb hu.aemeasurable) hf

/-! ### Section 3: Local Integrability and Bochner 2D `L^p` Hardy Inequalities -/

private lemma aestronglyMeasurable_of_nonneg_rpow_2d {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hf_nn : ∀ᵐ z ∂volume.restrict s, 0 ≤ f z)
    (hf_Lp : IntegrableOn (fun z ↦ f z ^ p) s) : AEStronglyMeasurable f (volume.restrict s) :=
  ((hf_Lp.aestronglyMeasurable.aemeasurable.pow_const p⁻¹).congr
    (hf_nn.mono fun _ hz ↦ Real.rpow_rpow_inv hz hp0.ne')).aestronglyMeasurable

private lemma integrableOn_Ioo_prod_of_nonneg_rpow_sub {s : Set (ℝ × ℝ)} {x y : ℝ}
    (hxy : Ioo 0 x ×ˢ Ioo 0 y ⊆ s) {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ᵐ w ∂volume.restrict s, 0 ≤ f w) (hf_Lp : IntegrableOn (fun w ↦ f w ^ p) s) :
    IntegrableOn f (Ioo 0 x ×ˢ Ioo 0 y) := by
  rcases le_or_gt x 0 with hx0 | _
  · rw [Ioo_eq_empty_of_le hx0, empty_prod]; exact integrableOn_empty
  rcases le_or_gt y 0 with hy0 | _
  · rw [Ioo_eq_empty_of_le hy0, prod_empty]; exact integrableOn_empty
  have hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 x ×ˢ Ioo 0 y)) :=
    (aestronglyMeasurable_of_nonneg_rpow_2d (zero_lt_one.trans hp) hf_nn hf_Lp).mono_set hxy
  have hf_abs_Lp : IntegrableOn (fun w ↦ |f w| ^ p) (Ioo 0 x ×ˢ Ioo 0 y) :=
    (hf_Lp.mono_set hxy).congr ((ae_restrict_of_ae_restrict_of_subset hxy hf_nn).mono fun w hw ↦ by
      dsimp only; rw [abs_of_nonneg hw])
  have hvol : volume (Ioo 0 x ×ˢ Ioo 0 y) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  have h1_Lp : IntegrableOn (fun _ : ℝ × ℝ ↦ |(1 : ℝ)| ^ (p / (p - 1))) (Ioo 0 x ×ˢ Ioo 0 y) :=
    integrableOn_const hvol.ne
  exact (integrable_abs_mul_of_integrable_rpow (.conjExponent hp) hf_m aestronglyMeasurable_const
    hf_abs_Lp h1_Lp).mono' hf_m (Eventually.of_forall fun w ↦ by simp)

/-- Automatic local integrability on `(0, x) × (0, y)` for nonnegative functions in
`L^p((0, ∞) × (0, ∞))` (`1 < p`). -/
theorem integrableOn_Ioo_prod_of_integrableOn_rpow_Ioi {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), 0 ≤ f z)
    (hf_Lp : IntegrableOn (fun z ↦ f z ^ p) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) (x y : ℝ) :
    IntegrableOn f (Ioo 0 x ×ˢ Ioo 0 y) :=
  integrableOn_Ioo_prod_of_nonneg_rpow_sub
    (Set.prod_mono Ioo_subset_Ioi_self Ioo_subset_Ioi_self) hp hf_nn hf_Lp

/-- Automatic `L^1` integrability on `(0, a) × (0, b)` for nonnegative functions in
`L^p((0, a) × (0, b))` (`1 < p`). -/
theorem integrableOn_Ioo_prod_of_integrableOn_rpow_Ioo {p a b : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ᵐ z ∂volume.restrict (Ioo 0 a ×ˢ Ioo 0 b), 0 ≤ f z)
    (hf_Lp : IntegrableOn (fun z ↦ f z ^ p) (Ioo 0 a ×ˢ Ioo 0 b)) :
    IntegrableOn f (Ioo 0 a ×ˢ Ioo 0 b) :=
  integrableOn_Ioo_prod_of_nonneg_rpow_sub Subset.rfl hp hf_nn hf_Lp

private lemma hardyAverage2D_nonneg_of_sub {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ᵐ w ∂volume.restrict s, 0 ≤ f w) {z : ℝ × ℝ} (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2)
    (hz_sub : Ioo 0 z.1 ×ˢ Ioo 0 z.2 ⊆ s) : 0 ≤ hardyAverage2D f z := by
  rw [hardyAverage2D_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hz1 hz2))
    (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hz_sub hf_nn))

private lemma ofReal_hardyAverage2D_eq_eHardyAverage2D {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ᵐ w ∂volume.restrict s, 0 ≤ f w) {z : ℝ × ℝ} (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2)
    (hz_sub : Ioo 0 z.1 ×ˢ Ioo 0 z.2 ⊆ s) (hf_int : IntegrableOn f (Ioo 0 z.1 ×ˢ Ioo 0 z.2)) :
    ENNReal.ofReal (hardyAverage2D f z) = eHardyAverage2D (fun w ↦ ENNReal.ofReal (f w)) z := by
  rcases eq_or_lt_of_le (mul_nonneg hz1 hz2) with h0 | hpos
  · have hcase : z.1 = 0 ∨ z.2 = 0 := mul_eq_zero.mp h0.symm
    rcases hcase with hz1_0 | hz2_0
    · have hz_eq : z = (0, z.2) := Prod.ext hz1_0 rfl
      rw [hz_eq]; simp
    · have hz_eq : z = (z.1, 0) := Prod.ext rfl hz2_0
      rw [hz_eq]; simp
  · rw [hardyAverage2D_def, eHardyAverage2D_def, ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      ENNReal.ofReal_inv_of_pos hpos,
      ofReal_integral_eq_lintegral_ofReal hf_int
        (ae_restrict_of_ae_restrict_of_subset hz_sub hf_nn)]

private lemma aestronglyMeasurable_hardyAverage2D_of_sub {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hs_pos : s ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    (hs_down : ∀ z ∈ s, Ioo 0 z.1 ×ˢ Ioo 0 z.2 ⊆ s) {p : ℝ} (hp0 : 0 < p) {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ᵐ w ∂volume.restrict s, 0 ≤ f w) (hf_Lp : IntegrableOn (fun w ↦ f w ^ p) s)
    (hf_loc : ∀ z ∈ s, IntegrableOn f (Ioo 0 z.1 ×ˢ Ioo 0 z.2)) :
    AEStronglyMeasurable (hardyAverage2D f) (volume.restrict s) := by
  have hf_m := aestronglyMeasurable_of_nonneg_rpow_2d hp0 hf_nn hf_Lp
  let f₀ : ℝ × ℝ → ℝ := hf_m.mk f
  have hf₀_m : Measurable f₀ := hf_m.stronglyMeasurable_mk.measurable
  have hm : Measurable fun z ↦ (eHardyAverage2D (fun w ↦ ENNReal.ofReal (f₀ w)) z).toReal :=
    (measurable_eHardyAverage2D (ENNReal.measurable_ofReal.comp hf₀_m)).ennreal_toReal
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hs] with z hz
  have hpos := hs_pos hz
  have hcongr : eHardyAverage2D (fun w ↦ ENNReal.ofReal (f₀ w)) z =
      eHardyAverage2D (fun w ↦ ENNReal.ofReal (f w)) z := by
    rw [eHardyAverage2D_def, eHardyAverage2D_def]
    congr 1
    exact lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (hs_down z hz)
      hf_m.ae_eq_mk).mono fun w hw ↦ by dsimp only; rw [hw])
  rw [hcongr, ← ofReal_hardyAverage2D_eq_eHardyAverage2D hf_nn hpos.1.le hpos.2.le
    (hs_down z hz) (hf_loc z hz), ENNReal.toReal_ofReal
    (hardyAverage2D_nonneg_of_sub hf_nn hpos.1.le hpos.2.le (hs_down z hz))]

private lemma integrableOn_hardyAverage2D_rpow_of_sub {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hs_pos : s ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    (hs_down : ∀ z ∈ s, Ioo 0 z.1 ×ˢ Ioo 0 z.2 ⊆ s) {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ᵐ z ∂volume.restrict s, 0 ≤ f z) (hf_Lp : IntegrableOn (fun z ↦ f z ^ p) s)
    (hf_loc : ∀ z ∈ s, IntegrableOn f (Ioo 0 z.1 ×ˢ Ioo 0 z.2))
    (h_enn : ∫⁻ z in s, (eHardyAverage2D (fun w ↦ ENNReal.ofReal (f w)) z) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ (2 * p)) * ∫⁻ z in s, (ENNReal.ofReal (f z)) ^ p) :
    IntegrableOn (fun z ↦ (hardyAverage2D f z) ^ p) s ∧
      ∫ z in s, (hardyAverage2D f z) ^ p ≤ (p / (p - 1)) ^ (2 * p) * ∫ z in s, f z ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc_nn : 0 ≤ (p / (p - 1)) ^ (2 * p) :=
    Real.rpow_nonneg (div_pos hp0 (sub_pos.mpr hp)).le (2 * p)
  have hF_m : AEStronglyMeasurable (fun z ↦ (hardyAverage2D f z) ^ p) (volume.restrict s) :=
    ((aestronglyMeasurable_hardyAverage2D_of_sub hs hs_pos hs_down hp0 hf_nn hf_Lp
      hf_loc).aemeasurable.pow_const p).aestronglyMeasurable
  have hf_enn_eq :
      ∫⁻ z in s, (ENNReal.ofReal (f z)) ^ p = ENNReal.ofReal (∫ z in s, f z ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_Lp (hf_nn.mono fun z hz ↦ Real.rpow_nonneg hz p)]
    exact lintegral_congr_ae (hf_nn.mono fun z hz ↦ by
      dsimp only; rw [ENNReal.ofReal_rpow_of_nonneg hz hp0.le])
  have hF_ofReal : ∫⁻ z in s, ENNReal.ofReal ((hardyAverage2D f z) ^ p) =
      ∫⁻ z in s, (eHardyAverage2D (fun w ↦ ENNReal.ofReal (f w)) z) ^ p := by
    refine setLIntegral_congr_fun hs fun z hz ↦ ?_
    have hpos := hs_pos hz
    have hnn := hardyAverage2D_nonneg_of_sub hf_nn hpos.1.le hpos.2.le (hs_down z hz)
    rw [← ENNReal.ofReal_rpow_of_nonneg hnn hp0.le,
      ofReal_hardyAverage2D_eq_eHardyAverage2D hf_nn hpos.1.le hpos.2.le
        (hs_down z hz) (hf_loc z hz)]
  have hF_fin : HasFiniteIntegral (fun z ↦ (hardyAverage2D f z) ^ p) (volume.restrict s) := by
    rw [HasFiniteIntegral, show ∫⁻ z in s, ‖(hardyAverage2D f z) ^ p‖ₑ =
        ∫⁻ z in s, ENNReal.ofReal ((hardyAverage2D f z) ^ p) from
      setLIntegral_congr_fun hs fun z hz ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg
        (hardyAverage2D_nonneg_of_sub hf_nn (hs_pos hz).1.le (hs_pos hz).2.le
          (hs_down z hz)) p), hF_ofReal]
    exact h_enn.trans_lt (by
      rw [hf_enn_eq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hF_int : IntegrableOn (fun z ↦ (hardyAverage2D f z) ^ p) s := ⟨hF_m, hF_fin⟩
  refine ⟨hF_int, ?_⟩
  have hF_nn : ∀ᵐ z ∂volume.restrict s, 0 ≤ (hardyAverage2D f z) ^ p :=
    (ae_restrict_mem hs).mono fun z hz ↦ Real.rpow_nonneg
      (hardyAverage2D_nonneg_of_sub hf_nn (hs_pos hz).1.le (hs_pos hz).2.le (hs_down z hz)) p
  have hf_int_nn : 0 ≤ ∫ z in s, f z ^ p :=
    integral_nonneg_of_ae (hf_nn.mono fun _ hz ↦ Real.rpow_nonneg hz p)
  have h_ofReal : ENNReal.ofReal (∫ z in s, (hardyAverage2D f z) ^ p) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ (2 * p) * ∫ z in s, f z ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF_int hF_nn, hF_ofReal, ENNReal.ofReal_mul hc_nn,
      ← hf_enn_eq]
    exact h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_nn hf_int_nn)).mp h_ofReal

private lemma hardyAverage2D_rpow_of_sub_Ioi {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), 0 ≤ f z)
    (hf_Lp : IntegrableOn (fun z ↦ f z ^ p) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :
    IntegrableOn (fun z ↦ (hardyAverage2D f z) ^ p) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∧
      ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (hardyAverage2D f z) ^ p ≤
        (p / (p - 1)) ^ (2 * p) * ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f z ^ p :=
  integrableOn_hardyAverage2D_rpow_of_sub (measurableSet_Ioi.prod measurableSet_Ioi) Subset.rfl
    (fun _ _ ↦ Set.prod_mono Ioo_subset_Ioi_self Ioo_subset_Ioi_self) hp hf_nn hf_Lp
    (fun z _ ↦ integrableOn_Ioo_prod_of_integrableOn_rpow_Ioi hp hf_nn hf_Lp z.1 z.2)
    (lintegral_eHardyAverage2D_rpow_le hp (aestronglyMeasurable_of_nonneg_rpow_2d
      (zero_lt_one.trans hp) hf_nn hf_Lp).aemeasurable.ennreal_ofReal)

private lemma hardyAverage2D_rpow_of_sub_Ioo {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    {f : ℝ × ℝ → ℝ} (hf_nn : ∀ᵐ z ∂volume.restrict (Ioo 0 a ×ˢ Ioo 0 b), 0 ≤ f z)
    (hf_Lp : IntegrableOn (fun z ↦ f z ^ p) (Ioo 0 a ×ˢ Ioo 0 b)) :
    IntegrableOn (fun z ↦ (hardyAverage2D f z) ^ p) (Ioo 0 a ×ˢ Ioo 0 b) ∧
      ∫ z in Ioo 0 a ×ˢ Ioo 0 b, (hardyAverage2D f z) ^ p ≤
        (p / (p - 1)) ^ (2 * p) * ∫ z in Ioo 0 a ×ˢ Ioo 0 b, f z ^ p :=
  integrableOn_hardyAverage2D_rpow_of_sub (measurableSet_Ioo.prod measurableSet_Ioo)
    (Set.prod_mono Ioo_subset_Ioi_self Ioo_subset_Ioi_self)
    (fun _ hz ↦ Set.prod_mono (Ioo_subset_Ioo_right hz.1.2.le) (Ioo_subset_Ioo_right hz.2.2.le))
    hp hf_nn hf_Lp
    (fun _ hz ↦ (integrableOn_Ioo_prod_of_integrableOn_rpow_Ioo hp hf_nn hf_Lp).mono_set
      (Set.prod_mono (Ioo_subset_Ioo_right hz.1.2.le) (Ioo_subset_Ioo_right hz.2.2.le)))
    (lintegral_eHardyAverage2D_rpow_Ioo_le hp ha hb (aestronglyMeasurable_of_nonneg_rpow_2d
      (zero_lt_one.trans hp) hf_nn hf_Lp).aemeasurable.ennreal_ofReal)

/-- **Automatic `L^p` integrability of `hardyAverage2D f` on `(0, ∞) × (0, ∞)`** (`1 < p`). -/
theorem integrableOn_hardyAverage2D_rpow_Ioi {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), 0 ≤ f z)
    (hf_Lp : IntegrableOn (fun z ↦ f z ^ p) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :
    IntegrableOn (fun z ↦ (hardyAverage2D f z) ^ p) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
  (hardyAverage2D_rpow_of_sub_Ioi hp hf_nn hf_Lp).1

/-- **Sharp 2D classical Bochner Hardy inequality on `(0, ∞) × (0, ∞)`** (`1 < p`). -/
theorem integral_hardyAverage2D_rpow_Ioi_le {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), 0 ≤ f z)
    (hf_Lp : IntegrableOn (fun z ↦ f z ^ p) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :
    ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (hardyAverage2D f z) ^ p ≤
      (p / (p - 1)) ^ (2 * p) * ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f z ^ p :=
  (hardyAverage2D_rpow_of_sub_Ioi hp hf_nn hf_Lp).2

/-- **Automatic `L^p` integrability of `hardyAverage2D f` on `(0, a) × (0, b)`**
(`1 < p`, `0 < a`, `0 < b`). -/
theorem integrableOn_hardyAverage2D_rpow_Ioo {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    {f : ℝ × ℝ → ℝ} (hf_nn : ∀ᵐ z ∂volume.restrict (Ioo 0 a ×ˢ Ioo 0 b), 0 ≤ f z)
    (hf_Lp : IntegrableOn (fun z ↦ f z ^ p) (Ioo 0 a ×ˢ Ioo 0 b)) :
    IntegrableOn (fun z ↦ (hardyAverage2D f z) ^ p) (Ioo 0 a ×ˢ Ioo 0 b) :=
  (hardyAverage2D_rpow_of_sub_Ioo hp ha hb hf_nn hf_Lp).1

/-- **Sharp 2D classical Bochner Hardy inequality on `(0, a) × (0, b)`**
(`1 < p`, `0 < a`, `0 < b`). -/
theorem integral_hardyAverage2D_rpow_Ioo_le {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    {f : ℝ × ℝ → ℝ} (hf_nn : ∀ᵐ z ∂volume.restrict (Ioo 0 a ×ˢ Ioo 0 b), 0 ≤ f z)
    (hf_Lp : IntegrableOn (fun z ↦ f z ^ p) (Ioo 0 a ×ˢ Ioo 0 b)) :
    ∫ z in Ioo 0 a ×ˢ Ioo 0 b, (hardyAverage2D f z) ^ p ≤
      (p / (p - 1)) ^ (2 * p) * ∫ z in Ioo 0 a ×ˢ Ioo 0 b, f z ^ p :=
  (hardyAverage2D_rpow_of_sub_Ioo hp ha hb hf_nn hf_Lp).2

/-! ### Section 4: Non-Vacuity and Strict-Inequality Witness -/

private lemma indicator_Ioo_unit_prod_eq_mul (w : ℝ × ℝ) :
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) w =
      (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) w.1 *
        (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) w.2 := by
  by_cases h1 : w.1 ∈ Ioo (0 : ℝ) 1 <;> by_cases h2 : w.2 ∈ Ioo (0 : ℝ) 1
  · simp [indicator_of_mem, h1, h2, show w ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from ⟨h1, h2⟩]
  · simp [indicator_of_notMem, h1, h2,
      show w ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from fun h ↦ h2 h.2]
  · simp [indicator_of_notMem, h1, h2,
      show w ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from fun h ↦ h1 h.1]
  · simp [indicator_of_notMem, h1, h2,
      show w ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from fun h ↦ h1 h.1]

private lemma hardyAverage2D_indicator_Ioo_unit_prod_factor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    hardyAverage2D ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) (x, y) =
      hardyAverage ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) x *
        hardyAverage ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) y := by
  let u₁ : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hprod : ∫ w in Ioo 0 x ×ˢ Ioo 0 y,
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) w =
      (∫ s in Ioo 0 x, u₁ s) * (∫ t in Ioo 0 y, u₁ t) := by
    have hcongr : ∫ w in Ioo 0 x ×ˢ Ioo 0 y,
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) w =
        ∫ w in Ioo 0 x ×ˢ Ioo 0 y, u₁ w.1 * u₁ w.2 :=
      setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun w _ ↦
        indicator_Ioo_unit_prod_eq_mul w
    rw [hcongr, Measure.volume_eq_prod, setIntegral_prod_mul u₁ u₁ (Ioo 0 x) (Ioo 0 y)]
  rw [hardyAverage2D_def, hprod, hardyAverage_eq_inv_mul_hardyOp u₁ hx.le,
    hardyAverage_eq_inv_mul_hardyOp u₁ hy.le, hardyOp_def, hardyOp_def, mul_inv]
  ring

/-- Exact `L^p((0, ∞) × (0, ∞))` evaluation on both sides of the 2D Hardy inequality at the
unit-square indicator `f = (Ioo 0 1 ×ˢ Ioo 0 1).indicator 1` for `1 < p`:
LHS evaluates to `(p / (p - 1)) ^ 2` and RHS evaluates to `(p / (p - 1)) ^ (2 * p)`. -/
theorem hardyAverage2D_indicator_Ioo_unit_prod_eq {p : ℝ} (hp : 1 < p) :
    ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      (hardyAverage2D ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) z) ^ p =
        (p / (p - 1)) ^ 2 ∧
    (p / (p - 1)) ^ (2 * p) *
      ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z) ^ p =
          (p / (p - 1)) ^ (2 * p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let u₁ : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  let u : ℝ × ℝ → ℝ := (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hu₁_nn : ∀ {x : ℝ}, 0 < x → 0 ≤ hardyAverage u₁ x := fun {x} hx ↦ by
    rw [hardyAverage_eq_inv_mul_hardyOp u₁ hx.le, hardyOp_def]
    exact mul_nonneg (inv_nonneg.mpr hx.le)
      (integral_nonneg fun s ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) s)
  have hLHS : ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (hardyAverage2D u z) ^ p =
      (p / (p - 1)) ^ 2 := by
    have hcongr : ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (hardyAverage2D u z) ^ p =
        ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          (hardyAverage u₁ z.1) ^ p * (hardyAverage u₁ z.2) ^ p := by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun z hz ↦ ?_
      rw [hardyAverage2D_indicator_Ioo_unit_prod_factor hz.1 hz.2,
        Real.mul_rpow (hu₁_nn hz.1) (hu₁_nn hz.2)]
    rw [hcongr, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun x ↦ hardyAverage u₁ x ^ p) (fun y ↦ hardyAverage u₁ y ^ p)
        (Ioi 0) (Ioi 0),
      integral_hardyAverage_indicator_Ioo_unit_rpow_Ioi hp, sq]
  have hRHS_int : ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), u z ^ p = 1 := by
    have hu_pow : (fun z : ℝ × ℝ ↦ u z ^ p) = u := by
      ext z; by_cases hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
      · simp [u, indicator_of_mem hz]
      · simp [u, indicator_of_notMem hz, Real.zero_rpow hp0.ne']
    have hu₁_int : ∫ x in Ioi (0 : ℝ), u₁ x = 1 := by
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le zero_le_one, sub_zero]
    have hcongr : ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), u z ^ p =
        ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), u₁ z.1 * u₁ z.2 := by
      rw [hu_pow]
      exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun z _ ↦
        indicator_Ioo_unit_prod_eq_mul z
    rw [hcongr, Measure.volume_eq_prod, setIntegral_prod_mul u₁ u₁ (Ioi 0) (Ioi 0), hu₁_int,
      mul_one]
  exact ⟨hLHS, by rw [hRHS_int, mul_one]⟩

/-- Concrete non-vacuity and strict-inequality witness for the 2D classical Hardy inequality on
`(0, ∞) × (0, ∞)` at `f = (Ioo 0 1 ×ˢ Ioo 0 1).indicator 1` for `1 < p`:
`(p / (p - 1)) ^ 2 < (p / (p - 1)) ^ (2 * p)`. -/
theorem hardyAverage2D_indicator_Ioo_unit_prod_lt_Ioi {p : ℝ} (hp : 1 < p) :
    ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      (hardyAverage2D ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) z) ^ p <
      (p / (p - 1)) ^ (2 * p) *
        ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z) ^ p := by
  obtain ⟨hLHS, hRHS⟩ := hardyAverage2D_indicator_Ioo_unit_prod_eq hp
  rw [hLHS, hRHS, ← Real.rpow_natCast (p / (p - 1)) 2]
  push_cast
  exact Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div (sub_pos.mpr hp)).mpr (by linarith))
    (by linarith)

end PaperLib.MeasureTheory
