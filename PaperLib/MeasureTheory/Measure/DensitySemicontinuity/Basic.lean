module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Concave and Convex Density Profiles, Extended Jensen, and Vague Convergence

Develops the profile classes and vague-convergence prerequisites for Radon–Nikodym density
semicontinuity on locally compact Hausdorff Borel spaces $X$:

1. **Concave vanishing profiles** (`IsConcaveVanishing`, `concaveDual`, `isConcaveVanishing_rpow`).
2. **Convex decreasing vanishing profiles** (`IsConvexDecreasingVanishing`) and the extended
   `ℝ≥0∞`-valued Jensen inequality (`IsConvexDecreasingVanishing.apply_average_mul_le_lintegral`).
3. **Vague convergence** (`VagueTendsto`, `VagueTendsto.limsup_measure_isCompact_le`,
   `VagueTendsto.limsup_setIntegral_le`).
4. **Shared density, Lusin, and null-level bisection helpers** used by the semicontinuity
   theorems in `PaperLib.MeasureTheory.Measure.DensitySemicontinuity.Semicontinuity`.

## Main declarations

- `IsConcaveVanishing`, `isConcaveVanishing_def`, `isConcaveVanishing_iff`,
  `IsConcaveVanishing.map_zero`, `IsConcaveVanishing.nonneg`, `IsConcaveVanishing.monotoneOn`,
  `IsConcaveVanishing.continuousOn`, `IsConcaveVanishing.mul_le_apply_mul`,
  `IsConcaveVanishing.antitoneOn_div`, `IsConcaveVanishing.le_add_mul`, `concaveDual`,
  `isConcaveVanishing_concaveDual`, `isConcaveVanishing_rpow`.
- `IsConvexDecreasingVanishing`, `isConvexDecreasingVanishing_def`,
  `isConvexDecreasingVanishing_iff`, `IsConvexDecreasingVanishing.antitoneOn`,
  `IsConvexDecreasingVanishing.pos`, `IsConvexDecreasingVanishing.ne_top`,
  `IsConvexDecreasingVanishing.continuousOn_Ioi`, `IsConvexDecreasingVanishing.continuousOn_Ici`,
  `IsConvexDecreasingVanishing.tendsto_zero`, `IsConvexDecreasingVanishing.tendsto_atTop`,
  `IsConvexDecreasingVanishing.apply_average_mul_le_lintegral`.
- `VagueTendsto`, `vagueTendsto_def`, `vagueTendsto_iff`,
  `VagueTendsto.limsup_measure_isCompact_le`, `VagueTendsto.limsup_setIntegral_le`.
-/

public section

noncomputable section

open Filter Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported

namespace MeasureTheory

/-! ### 1. Concave vanishing profiles -/

section ConcaveVanishing

/-- A profile `ζ : ℝ → ℝ` is concave and vanishing if it is concave and nonnegative on `[0, ∞)`,
tends to `0` from the right at `0` (in particular `ζ 0 = 0`), and satisfies `ζ(t) / t → 0` as
`t → +∞`. -/
@[expose]
def IsConcaveVanishing (ζ : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Ici 0) ζ ∧ (∀ t ≥ 0, 0 ≤ ζ t) ∧
    Tendsto ζ (𝓝[≥] 0) (𝓝 0) ∧ Tendsto (fun t ↦ ζ t / t) atTop (𝓝 0)

/-- Definitional unfolding of `MeasureTheory.IsConcaveVanishing`. -/
lemma isConcaveVanishing_def (ζ : ℝ → ℝ) :
    IsConcaveVanishing ζ =
      (ConcaveOn ℝ (Ici 0) ζ ∧ (∀ t ≥ 0, 0 ≤ ζ t) ∧
        Tendsto ζ (𝓝[≥] 0) (𝓝 0) ∧ Tendsto (fun t ↦ ζ t / t) atTop (𝓝 0)) := rfl

lemma isConcaveVanishing_iff {ζ : ℝ → ℝ} :
    IsConcaveVanishing ζ ↔
      ConcaveOn ℝ (Ici 0) ζ ∧ (∀ t ≥ 0, 0 ≤ ζ t) ∧
        Tendsto ζ (𝓝[≥] 0) (𝓝 0) ∧ Tendsto (fun t ↦ ζ t / t) atTop (𝓝 0) := Iff.rfl

namespace IsConcaveVanishing
variable {ζ : ℝ → ℝ}
lemma concaveOn (hζ : IsConcaveVanishing ζ) : ConcaveOn ℝ (Ici 0) ζ := hζ.1

lemma nonneg (hζ : IsConcaveVanishing ζ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ζ t := hζ.2.1 t ht

lemma tendsto_zero (hζ : IsConcaveVanishing ζ) : Tendsto ζ (𝓝[≥] 0) (𝓝 0) := hζ.2.2.1

lemma tendsto_div_atTop (hζ : IsConcaveVanishing ζ) : Tendsto (fun t ↦ ζ t / t) atTop (𝓝 0) :=
  hζ.2.2.2

lemma map_zero (hζ : IsConcaveVanishing ζ) : ζ 0 = 0 :=
  (tendsto_nhds_unique (hζ.tendsto_zero.mono_left (pure_le_nhdsWithin self_mem_Ici))
    (tendsto_pure_nhds ζ 0)).symm

/-- Every concave vanishing profile is nondecreasing on `[0, ∞)`. -/
lemma monotoneOn (hζ : IsConcaveVanishing ζ) : MonotoneOn ζ (Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  by_contra hgt; push Not at hgt
  have hdiff : 0 < ζ s - ζ t := sub_pos.mpr hgt; have hts : 0 < t - s := sub_pos.mpr hlt
  let u : ℝ := t + (t - s) * (ζ t + 1) / (ζ s - ζ t)
  have hu_gt : t < u := by
    have hζt : 0 ≤ ζ t := hζ.nonneg ht
    have hpos : 0 < (t - s) * (ζ t + 1) / (ζ s - ζ t) := by positivity
    linarith
  have hus : 0 < u - s := by linarith
  have hu0 : (0 : ℝ) ≤ u := by linarith [mem_Ici.mp ht]
  have hconc := hζ.concaveOn.2 hs (mem_Ici.mpr hu0) (div_nonneg (sub_nonneg.mpr hu_gt.le) hus.le)
    (div_nonneg hts.le hus.le) (by rw [← add_div, sub_add_sub_cancel, div_self hus.ne'])
  have hcomb : (u - t) / (u - s) * s + (t - s) / (u - s) * u = t := by field_simp [hus.ne']; ring
  simp only [smul_eq_mul, hcomb] at hconc
  have h1 : (u - t) * ζ s + (t - s) * ζ u ≤ (u - s) * ζ t := by
    have := mul_le_mul_of_nonneg_right hconc hus.le
    have : ((u - t) / (u - s) * ζ s + (t - s) / (u - s) * ζ u) * (u - s) =
        (u - t) * ζ s + (t - s) * ζ u := by field_simp [hus.ne']
    linarith
  have hkey : (u - t) * (ζ s - ζ t) = (t - s) * (ζ t + 1) := by
    have : u - t = (t - s) * (ζ t + 1) / (ζ s - ζ t) := by dsimp only [u]; ring
    rw [this, div_mul_cancel₀ _ hdiff.ne']
  nlinarith [mul_nonneg hts.le (hζ.nonneg hu0)]

/-- A concave vanishing profile is continuous on `[0, ∞)`. -/
lemma continuousOn (hζ : IsConcaveVanishing ζ) : ContinuousOn ζ (Ici 0) :=
  hζ.concaveOn.continuousOn_Ici (by rw [ContinuousWithinAt, hζ.map_zero]; exact hζ.tendsto_zero)

/-- Subhomogeneity at small scales: `r * ζ(t) ≤ ζ(r * t)` for `0 ≤ r ≤ 1` and `0 ≤ t`. -/
lemma mul_le_apply_mul (hζ : IsConcaveVanishing ζ) {r t : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 ≤ t) : r * ζ t ≤ ζ (r * t) := by
  have h := hζ.concaveOn.2 self_mem_Ici (mem_Ici.mpr ht) (sub_nonneg.mpr hr1) hr0 (by ring)
  simpa only [smul_eq_mul, mul_zero, zero_add, hζ.map_zero] using h

/-- The slope `t ↦ ζ(t) / t` is nonincreasing on `(0, ∞)`. -/
lemma antitoneOn_div (hζ : IsConcaveVanishing ζ) : AntitoneOn (fun t ↦ ζ t / t) (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : 0 < s := mem_Ioi.mp hs; have ht0 : 0 < t := mem_Ioi.mp ht
  have h := hζ.mul_le_apply_mul (div_nonneg hs0.le ht0.le) ((div_le_one ht0).mpr hst) ht0.le
  rw [div_mul_cancel₀ s ht0.ne'] at h; rw [div_le_div_iff₀ ht0 hs0]
  have := mul_le_mul_of_nonneg_right h ht0.le
  have : s / t * ζ t * t = ζ t * s := by field_simp [ht0.ne']
  linarith

/-- Affine majorization: `ζ(s) ≤ ζ(t) + (ζ(t) / t) * s` for all `s ≥ 0` and `t > 0`. -/
lemma le_add_mul (hζ : IsConcaveVanishing ζ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    ζ s ≤ ζ t + (ζ t / t) * s := by
  rcases le_or_gt s t with hst | hts
  · linarith [hζ.monotoneOn hs ht.le hst, mul_nonneg (div_nonneg (hζ.nonneg ht.le) ht.le) hs]
  · linarith [(div_le_iff₀ (lt_trans ht hts)).mp (hζ.antitoneOn_div ht (lt_trans ht hts) hts.le),
      hζ.nonneg ht.le]

lemma measurable_comp {α : Type*} [MeasurableSpace α] (hζ : IsConcaveVanishing ζ)
    {g : α → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) : Measurable (fun x ↦ ζ (g x)) := by
  have hcont : Continuous (fun t : ℝ ↦ ζ (max t 0)) :=
    hζ.continuousOn.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  exact (funext fun x ↦ by rw [max_eq_left (hg0 x)] :
    (fun x ↦ ζ (max (g x) 0)) = fun x ↦ ζ (g x)) ▸ hcont.measurable.comp hg
end IsConcaveVanishing

/-- The dual concave profile `t ↦ t * ζ(1 / t)` for `t > 0`, extended by `0` on `(-∞, 0]`. -/
@[expose]
def concaveDual (ζ : ℝ → ℝ) (t : ℝ) : ℝ := if t ≤ 0 then 0 else t * ζ (1 / t)

/-- Definitional unfolding of `MeasureTheory.concaveDual`. -/
lemma concaveDual_def (ζ : ℝ → ℝ) (t : ℝ) :
    concaveDual ζ t = if t ≤ 0 then 0 else t * ζ (1 / t) := rfl

@[simp, grind =]
lemma concaveDual_of_nonpos (ζ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : concaveDual ζ t = 0 := by
  simp [concaveDual, ht]

@[simp, grind =]
lemma concaveDual_of_pos (ζ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) : concaveDual ζ t = t * ζ (1 / t) := by
  simp [concaveDual, not_le.mpr ht]

/-- The dual transform preserves `IsConcaveVanishing`. -/
theorem isConcaveVanishing_concaveDual {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ) :
    IsConcaveVanishing (concaveDual ζ) := by
  refine ⟨⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun t ht ↦ ?_, ?_, ?_⟩
  · have hx0 : 0 ≤ x := mem_Ici.mp hx; have hy0 : 0 ≤ y := mem_Ici.mp hy
    simp only [smul_eq_mul]; set s := a * x + b * y with hs_def
    have hzero : ∀ c u : ℝ, c * u = 0 → c * concaveDual ζ u = 0 := fun c u hcu ↦ by
      rcases mul_eq_zero.mp hcu with rfl | rfl <;> simp
    have hsingle : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 < c * u → 0 ≤ u →
        c * concaveDual ζ u ≤ concaveDual ζ (c * u) := fun c u hc hc1 hcu hu0 ↦ by
      rw [concaveDual_of_pos ζ (pos_of_mul_pos_right hcu hc), concaveDual_of_pos ζ hcu, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hζ.monotoneOn (mem_Ici.mpr (by positivity))
        (mem_Ici.mpr (by positivity))
        (one_div_le_one_div_of_le hcu (mul_le_of_le_one_left hu0 hc1))) hcu.le
    rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0) : 0 ≤ s) with
        hs_eq | hs_pos
    · have hax : a * x = 0 := by linarith [mul_nonneg ha hx0, mul_nonneg hb hy0]
      rw [hzero a x hax, hzero b y (by linarith), add_zero, show s = 0 from hs_eq.symm,
        concaveDual_of_nonpos ζ le_rfl]
    · rcases eq_or_lt_of_le (mul_nonneg ha hx0) with hax0 | hax_pos
      · have hse : s = b * y := by linarith
        rw [hzero a x hax0.symm, zero_add, hse]
        exact hsingle b y hb (by linarith) (by linarith) hy0
      · rcases eq_or_lt_of_le (mul_nonneg hb hy0) with hby0 | hby_pos
        · have hse : s = a * x := by linarith
          rw [hzero b y hby0.symm, add_zero, hse]
          exact hsingle a x ha (by linarith) hax_pos hx0
        · have hx_pos : 0 < x := pos_of_mul_pos_right hax_pos ha
          have hy_pos : 0 < y := pos_of_mul_pos_right hby_pos hb
          rw [concaveDual_of_pos ζ hs_pos, concaveDual_of_pos ζ hx_pos, concaveDual_of_pos ζ hy_pos]
          have hconc := hζ.concaveOn.2 (mem_Ici.mpr (by positivity : (0 : ℝ) ≤ 1 / x))
            (mem_Ici.mpr (by positivity : (0 : ℝ) ≤ 1 / y)) (div_nonneg hax_pos.le hs_pos.le)
            (div_nonneg hby_pos.le hs_pos.le) (by rw [← add_div, ← hs_def, div_self hs_pos.ne'])
          have hcomb : a * x / s * (1 / x) + b * y / s * (1 / y) = 1 / s := by
            have h1 : a * x / s * (1 / x) = a / s := by field_simp [hx_pos.ne']
            have h2 : b * y / s * (1 / y) = b / s := by field_simp [hy_pos.ne']
            rw [h1, h2, ← add_div, hab]
          simp only [smul_eq_mul] at hconc; rw [hcomb] at hconc
          have hmul := mul_le_mul_of_nonneg_left hconc hs_pos.le
          have h1 : s * (a * x / s * ζ (1 / x)) = a * (x * ζ (1 / x)) := by
            rw [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne', mul_assoc]
          have h2 : s * (b * y / s * ζ (1 / y)) = b * (y * ζ (1 / y)) := by
            rw [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne', mul_assoc]
          rw [mul_add, h1, h2] at hmul; exact hmul
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · rw [concaveDual_of_pos ζ ht_pos]; exact mul_nonneg ht_pos.le (hζ.nonneg (by positivity))
  · have h_gt : Tendsto (concaveDual ζ) (𝓝[>] 0) (𝓝 0) := by
      have h_eq : (fun t ↦ ζ (1 / t) / (1 / t)) =ᶠ[𝓝[>] 0] concaveDual ζ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [concaveDual_of_pos ζ ht]; field_simp [ht.ne']
      have hinv : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝[>] 0) atTop := by
        simpa [one_div] using tendsto_inv_nhdsGT_zero
      exact (hζ.tendsto_div_atTop.comp hinv).congr' h_eq
    have h_sup : 𝓝[≥] (0 : ℝ) = 𝓝[>] 0 ⊔ pure 0 := by
      rw [← nhdsWithin_singleton, ← nhdsWithin_union,
        show Ioi (0 : ℝ) ∪ {0} = Ici 0 by ext x; simp [le_iff_lt_or_eq, eq_comm]]
    rw [h_sup]
    have hpure : Tendsto (concaveDual ζ) (pure 0) (𝓝 0) := by
      simpa [concaveDual_of_nonpos ζ le_rfl] using tendsto_pure_nhds (concaveDual ζ) 0
    exact h_gt.sup hpure
  · have h_eq : (fun t ↦ ζ (1 / t)) =ᶠ[atTop] (fun t ↦ concaveDual ζ t / t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [concaveDual_of_pos ζ ht, mul_div_cancel_left₀ _ ht.ne']
    exact (hζ.tendsto_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [one_div] using tendsto_inv_atTop_zero)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ one_div_nonneg.mpr ht))).congr' h_eq

/-- Power profiles `t ↦ t ^ p` with `0 < p < 1` are concave and vanishing. -/
theorem isConcaveVanishing_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsConcaveVanishing (fun t : ℝ ↦ t ^ p) := by
  refine ⟨Real.concaveOn_rpow hp0.le hp1.le, fun t ht ↦ Real.rpow_nonneg ht p, ?_, ?_⟩
  · exact (Real.zero_rpow hp0.ne' ▸
      (Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto).mono_left nhdsWithin_le_nhds
  · have h_eq : (fun t : ℝ ↦ t ^ (p - 1)) =ᶠ[atTop] (fun t : ℝ ↦ t ^ p / t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [Real.rpow_sub ht, Real.rpow_one]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < -(p - 1))).congr'
      (by simpa [neg_neg] using h_eq)

end ConcaveVanishing

/-! ### 2. Convex decreasing vanishing profiles and extended Jensen inequality -/

section ConvexDecreasingVanishing

/-- An extended-valued profile `ζ : ℝ → ℝ≥0∞` is convex, decreasing, and vanishing if it is
antitone and strictly positive on `[0, ∞)`, finite and real-convex on `(0, ∞)`, right-continuous
at `0` (allowing `ζ(0) = ∞`), and tends to `0` at `+∞`. -/
@[expose]
def IsConvexDecreasingVanishing (ζ : ℝ → ℝ≥0∞) : Prop :=
  AntitoneOn ζ (Ici 0) ∧ (∀ t ≥ 0, 0 < ζ t) ∧ (∀ t > 0, ζ t ≠ ⊤) ∧
    ConvexOn ℝ (Ioi 0) (fun t ↦ (ζ t).toReal) ∧
    Tendsto ζ (𝓝[>] 0) (𝓝 (ζ 0)) ∧ Tendsto ζ atTop (𝓝 0)

/-- Definitional unfolding of `MeasureTheory.IsConvexDecreasingVanishing`. -/
lemma isConvexDecreasingVanishing_def (ζ : ℝ → ℝ≥0∞) :
    IsConvexDecreasingVanishing ζ =
      (AntitoneOn ζ (Ici 0) ∧ (∀ t ≥ 0, 0 < ζ t) ∧ (∀ t > 0, ζ t ≠ ⊤) ∧
        ConvexOn ℝ (Ioi 0) (fun t ↦ (ζ t).toReal) ∧
        Tendsto ζ (𝓝[>] 0) (𝓝 (ζ 0)) ∧ Tendsto ζ atTop (𝓝 0)) := rfl

lemma isConvexDecreasingVanishing_iff {ζ : ℝ → ℝ≥0∞} :
    IsConvexDecreasingVanishing ζ ↔
      AntitoneOn ζ (Ici 0) ∧ (∀ t ≥ 0, 0 < ζ t) ∧ (∀ t > 0, ζ t ≠ ⊤) ∧
        ConvexOn ℝ (Ioi 0) (fun t ↦ (ζ t).toReal) ∧
        Tendsto ζ (𝓝[>] 0) (𝓝 (ζ 0)) ∧ Tendsto ζ atTop (𝓝 0) := Iff.rfl

namespace IsConvexDecreasingVanishing
variable {ζ : ℝ → ℝ≥0∞}
lemma antitoneOn (hζ : IsConvexDecreasingVanishing ζ) : AntitoneOn ζ (Ici 0) := hζ.1

lemma pos (hζ : IsConvexDecreasingVanishing ζ) {t : ℝ} (ht : 0 ≤ t) : 0 < ζ t := hζ.2.1 t ht

lemma ne_top (hζ : IsConvexDecreasingVanishing ζ) {t : ℝ} (ht : 0 < t) : ζ t ≠ ⊤ := hζ.2.2.1 t ht

lemma convexOn_toReal (hζ : IsConvexDecreasingVanishing ζ) :
    ConvexOn ℝ (Ioi 0) (fun t ↦ (ζ t).toReal) := hζ.2.2.2.1

lemma tendsto_zero (hζ : IsConvexDecreasingVanishing ζ) : Tendsto ζ (𝓝[>] 0) (𝓝 (ζ 0)) :=
  hζ.2.2.2.2.1

lemma tendsto_atTop (hζ : IsConvexDecreasingVanishing ζ) : Tendsto ζ atTop (𝓝 0) := hζ.2.2.2.2.2

/-- A convex decreasing vanishing profile is continuous on `(0, ∞)`. -/
lemma continuousOn_Ioi (hζ : IsConvexDecreasingVanishing ζ) : ContinuousOn ζ (Ioi 0) := by
  have hreal : ContinuousOn (fun t ↦ (ζ t).toReal) (Ioi 0) := by
    simpa [isOpen_Ioi.interior_eq] using hζ.convexOn_toReal.continuousOn_interior
  exact (ENNReal.continuous_ofReal.comp_continuousOn hreal).congr
    fun t ht ↦ (ENNReal.ofReal_toReal (hζ.ne_top ht)).symm

/-- A convex decreasing vanishing profile is continuous on `[0, ∞)` (into `ℝ≥0∞`). -/
lemma continuousOn_Ici (hζ : IsConvexDecreasingVanishing ζ) : ContinuousOn ζ (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · have h_sup : 𝓝[≥] (0 : ℝ) = 𝓝[>] 0 ⊔ pure 0 := by
      rw [← nhdsWithin_singleton, ← nhdsWithin_union,
        show Ioi (0 : ℝ) ∪ {0} = Ici 0 by ext y; simp [le_iff_lt_or_eq, eq_comm]]
    rw [ContinuousWithinAt, h_sup]; exact hζ.tendsto_zero.sup (tendsto_pure_nhds ζ 0)
  · exact (hζ.continuousOn_Ioi.continuousAt (Ioi_mem_nhds hx_pos)).continuousWithinAt

lemma measurable_comp {α : Type*} [MeasurableSpace α]
    (hζ : IsConvexDecreasingVanishing ζ) {g : α → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) :
    Measurable (fun x ↦ ζ (g x)) := by
  have hcont : Continuous (fun t : ℝ ↦ ζ (max t 0)) :=
    hζ.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ le_max_right t 0
  exact (funext fun x ↦ by rw [max_eq_left (hg0 x)] :
    (fun x ↦ ζ (max (g x) 0)) = fun x ↦ ζ (g x)) ▸ hcont.measurable.comp hg

/-- Extended `ℝ≥0∞`-valued Jensen inequality for convex decreasing vanishing profiles, valid even
when `ζ(0) = ∞`. -/
theorem apply_average_mul_le_lintegral {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] (hρ : ρ univ ≠ 0) (hζ : IsConvexDecreasingVanishing ζ)
    {f : α → ℝ} (hf_meas : AEMeasurable f ρ) (hf_nn : ∀ᵐ x ∂ρ, 0 ≤ f x)
    (hf_int : ∫⁻ x, ENNReal.ofReal (f x) ∂ρ ≠ ⊤) :
    ζ ((∫ x, f x ∂ρ) / ρ.real univ) * ρ univ ≤ ∫⁻ x, ζ (f x) ∂ρ := by
  have : NeZero ρ := ⟨fun h ↦ hρ (by simp [h])⟩
  have hρ_top : ρ univ ≠ ⊤ := measure_ne_top ρ univ
  have hρ_pos : 0 < ρ.real univ := ENNReal.toReal_pos hρ hρ_top
  have hf_int_real : Integrable f ρ :=
    (lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable hf_nn).mp hf_int
  set m : ℝ := (∫ x, f x ∂ρ) / ρ.real univ
  have hm0 : 0 ≤ m := div_nonneg (integral_nonneg_of_ae hf_nn) hρ_pos.le
  have h_eps : ∀ ε > 0, ζ (m + ε) * ρ univ ≤ ∫⁻ x, ζ (f x) ∂ρ := by
    intro ε hε
    let φ : ℝ → ℝ := fun t ↦ (ζ t).toReal
    have hφ_Ioi : ContinuousOn φ (Ioi 0) := by
      simpa [isOpen_Ioi.interior_eq] using hζ.convexOn_toReal.continuousOn_interior
    have hφ_cont : ContinuousOn φ (Ici ε) := hφ_Ioi.mono (Ici_subset_Ioi.mpr hε)
    have hfe_meas : AEStronglyMeasurable (fun x ↦ f x + ε) ρ :=
      hf_meas.aestronglyMeasurable.add
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : α ↦ ε) ρ)
    have hcomp_meas : AEStronglyMeasurable (fun x ↦ φ (f x + ε)) ρ := by
      have hcont_ext : Continuous (fun t : ℝ ↦ φ (max t ε)) :=
        hφ_cont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t ε
      refine (hcont_ext.comp_aestronglyMeasurable hfe_meas).congr ?_
      filter_upwards [hf_nn] with x hx
      have hle : ε ≤ f x + ε := by linarith
      simp [max_eq_left hle]
    have hcomp_int : Integrable (fun x ↦ φ (f x + ε)) ρ := by
      refine Integrable.mono' (integrable_const (φ ε)) hcomp_meas ?_
      filter_upwards [hf_nn] with x hx
      dsimp only [φ]; rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (hζ.ne_top hε)
        (hζ.antitoneOn (mem_Ici.mpr hε.le) (mem_Ici.mpr (by linarith)) (by linarith))
    have hj := (hζ.convexOn_toReal.subset (Ici_subset_Ioi.mpr hε) (convex_Ici ε)).map_average_le
      (f := fun x ↦ f x + ε) hφ_cont isClosed_Ici
      (hf_nn.mono fun x hx ↦ show f x + ε ∈ Ici ε from mem_Ici.mpr (by linarith))
      (hf_int_real.add (integrable_const ε)) hcomp_int
    have havg : (⨍ x, (f x + ε) ∂ρ) = m + ε := by
      rw [average_eq, integral_add hf_int_real (integrable_const ε), integral_const,
        smul_add, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      dsimp only [m]; field_simp [hρ_pos.ne']
    rw [havg, average_eq, smul_eq_mul] at hj
    have hmul : φ (m + ε) * ρ.real univ ≤ ∫ x, φ (f x + ε) ∂ρ := by
      have h1 := mul_le_mul_of_nonneg_right hj hρ_pos.le
      change φ (m + ε) * ρ.real univ ≤ (ρ.real univ)⁻¹ * (∫ x, φ (f x + ε) ∂ρ) * ρ.real univ at h1
      rwa [mul_assoc, mul_comm (∫ x, φ (f x + ε) ∂ρ), ← mul_assoc,
        inv_mul_cancel₀ hρ_pos.ne', one_mul] at h1
    have hof := ENNReal.ofReal_le_ofReal hmul
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hζ.ne_top (by linarith)),
      Measure.real_def, ENNReal.ofReal_toReal hρ_top,
      ofReal_integral_eq_lintegral_ofReal hcomp_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      at hof
    refine hof.trans (lintegral_mono_ae (hf_nn.mono fun x hx ↦ ?_))
    rw [ENNReal.ofReal_toReal (hζ.ne_top (by linarith))]
    exact hζ.antitoneOn (mem_Ici.mpr hx) (mem_Ici.mpr (by linarith)) (by linarith)
  have h_add0 : Tendsto (fun ε : ℝ ↦ m + ε) (𝓝 0) (𝓝 m) := by
    simpa [add_zero] using (tendsto_const_nhds (x := m)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have h_add : Tendsto (fun ε : ℝ ↦ m + ε) (𝓝[>] 0) (𝓝[Ici 0] m) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h_add0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε hε ↦ mem_Ici.mpr (by linarith [mem_Ioi.mp hε]))
  exact le_of_tendsto
    (ENNReal.Tendsto.mul_const ((hζ.continuousOn_Ici m hm0).tendsto.comp h_add) (Or.inr hρ_top))
    (eventually_nhdsWithin_of_forall h_eps)

end IsConvexDecreasingVanishing

end ConvexDecreasingVanishing

/-! ### 3. Vague convergence of Radon measures -/

section VagueConvergence

/-- A sequence of measures `μ : ℕ → Measure X` converges vaguely to `ν` if
`∫ β d(μ k) → ∫ β dν` for every compactly supported continuous function `β : C_c(X, ℝ)`. -/
@[expose]
def VagueTendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (ν : Measure X) : Prop :=
  ∀ β : C_c(X, ℝ), Tendsto (fun k ↦ ∫ x, β x ∂μ k) atTop (𝓝 (∫ x, β x ∂ν))

/-- Definitional unfolding of `MeasureTheory.VagueTendsto`. -/
lemma vagueTendsto_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (ν : Measure X) :
    VagueTendsto μ ν =
      ∀ β : C_c(X, ℝ), Tendsto (fun k ↦ ∫ x, β x ∂μ k) atTop (𝓝 (∫ x, β x ∂ν)) := rfl

lemma vagueTendsto_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : ℕ → Measure X} {ν : Measure X} :
    VagueTendsto μ ν ↔
      ∀ β : C_c(X, ℝ), Tendsto (fun k ↦ ∫ x, β x ∂μ k) atTop (𝓝 (∫ x, β x ∂ν)) := Iff.rfl

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Under vague convergence of locally finite measures with outer regular limit `ν`, compact sets
are upper semicontinuous: `limsup_k μ_k(C) ≤ ν(C)`. -/
theorem VagueTendsto.limsup_measure_isCompact_le {μ : ℕ → Measure X} {ν : Measure X}
    [∀ k, IsFiniteMeasureOnCompacts (μ k)] [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    (hμ : VagueTendsto μ ν) {C : Set X} (hC : IsCompact C) :
    limsup (fun k ↦ μ k C) atTop ≤ ν C := by
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨U, hCU, hUopen, hUr⟩ := Set.exists_isOpen_lt_of_lt C r hr
  obtain ⟨χ, hχ1, hχcomp, hχsub, hχrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC hUopen hCU
  let β : C_c(X, ℝ) := ⟨χ, hasCompactSupport_def.mpr hχcomp⟩
  have hχ_int : ∀ ρ : Measure X, [IsFiniteMeasureOnCompacts ρ] → Integrable (fun x ↦ χ x) ρ :=
    fun ρ _ ↦ χ.continuous.integrable_of_hasCompactSupport (hasCompactSupport_def.mpr hχcomp)
  have hβ_le : ∀ k, μ k C ≤ ENNReal.ofReal (∫ x, β x ∂μ k) := fun k ↦ by
    change μ k C ≤ ENNReal.ofReal (∫ x, χ x ∂μ k)
    rw [ofReal_integral_eq_lintegral_ofReal (hχ_int (μ k)) (ae_of_all _ fun x ↦ (hχrange x).1)]
    calc μ k C = ∫⁻ _ in C, 1 ∂μ k := by simp
      _ ≤ ∫⁻ x in C, ENNReal.ofReal (χ x) ∂μ k :=
        setLIntegral_mono_ae (χ.continuous.measurable.ennreal_ofReal).aemeasurable
          (Eventually.of_forall fun x hx ↦ by simp [hχ1 hx])
      _ ≤ ∫⁻ x, ENNReal.ofReal (χ x) ∂μ k := setLIntegral_le_lintegral C _
  have hν_le : ENNReal.ofReal (∫ x, β x ∂ν) ≤ ν U := by
    change ENNReal.ofReal (∫ x, χ x ∂ν) ≤ ν U
    rw [ofReal_integral_eq_lintegral_ofReal (hχ_int ν) (ae_of_all _ fun x ↦ (hχrange x).1)]
    calc ∫⁻ x, ENNReal.ofReal (χ x) ∂ν
        = ∫⁻ x in U, ENNReal.ofReal (χ x) ∂ν :=
          (setLIntegral_eq_of_support_subset fun x hx ↦
            hχsub (subset_tsupport _ fun h0 ↦ hx (by simp [h0]))).symm
      _ ≤ ∫⁻ _ in U, 1 ∂ν := setLIntegral_mono_ae aemeasurable_const
          (Eventually.of_forall fun x _ ↦ ENNReal.ofReal_le_one.mpr (hχrange x).2)
      _ = ν U := by simp
  have htend : Tendsto (fun k ↦ ENNReal.ofReal (∫ x, β x ∂μ k)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, β x ∂ν))) := (ENNReal.continuous_ofReal.tendsto _).comp (hμ β)
  exact (limsup_le_limsup (Eventually.of_forall hβ_le)).trans_lt
    (htend.limsup_eq ▸ hν_le.trans_lt hUr)

lemma VagueTendsto.isBoundedUnder_setIntegral {μ : ℕ → Measure X} {ν : Measure X}
    [∀ k, IsFiniteMeasureOnCompacts (μ k)] [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    (hμ : VagueTendsto μ ν) {C : Set X} (hC : IsCompact C)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ} (hw : ∀ k, Continuous (w k))
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x) (h_unif : TendstoUniformlyOn w w₀ atTop C) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ∫ x in C, w k x ∂μ k) := by
  have hνC_lt : ν C < ⊤ := hC.measure_lt_top
  have hμC_ev := eventually_lt_of_limsup_lt
    ((hμ.limsup_measure_isCompact_le hC).trans_lt (ENNReal.lt_add_right hνC_lt.ne one_ne_zero))
  obtain ⟨M, _, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, w₀ x ≤ M := by
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
    · obtain ⟨x₀, _, hmax⟩ := hC.exists_isMaxOn hCne hw₀.continuousOn
      exact ⟨w₀ x₀, hw₀_nn x₀, fun x hx ↦ hmax hx⟩
  refine ⟨(M + 1) * (ν.real C + 1), eventually_map.mpr ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h_unif) 1 zero_lt_one, hμC_ev] with k hk hμk
  have hμr : (μ k).real C ≤ ν.real C + 1 := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hνC_lt.ne, ENNReal.one_ne_top⟩) hμk.le
    rwa [ENNReal.toReal_add hνC_lt.ne ENNReal.one_ne_top, ENNReal.toReal_one] at h1
  calc ∫ x in C, w k x ∂μ k
      ≤ ∫ _ in C, (M + 1) ∂μ k := setIntegral_mono_on ((hw k).continuousOn.integrableOn_compact hC)
        (integrableOn_const hC.measure_lt_top.ne) hC.measurableSet fun x hx ↦ by
          have hd : |w₀ x - w k x| < 1 := by simpa [Real.dist_eq] using hk x hx
          linarith [(abs_lt.mp hd).1, hM x hx]
    _ = (μ k).real C * (M + 1) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (M + 1) * (ν.real C + 1) := by nlinarith

/-- Under vague convergence, integrals over a compact set against uniformly converging nonnegative
continuous weights satisfy `limsup_k ∫_C w_k dμ_k ≤ ∫_C w₀ dν`. -/
theorem VagueTendsto.limsup_setIntegral_le {μ : ℕ → Measure X} {ν : Measure X}
    [∀ k, IsFiniteMeasureOnCompacts (μ k)] [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    (hμ : VagueTendsto μ ν) {C : Set X} (hC : IsCompact C)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (h_unif : TendstoUniformlyOn w w₀ atTop C) :
    limsup (fun k ↦ ∫ x in C, w k x ∂μ k) atTop ≤ ∫ x in C, w₀ x ∂ν := by
  have hνC_lt : ν C < ⊤ := hC.measure_lt_top
  have hμC_real_ev : ∀ᶠ k in atTop, (μ k).real C ≤ ν.real C + 1 := by
    have h_ev := eventually_lt_of_limsup_lt
      ((hμ.limsup_measure_isCompact_le hC).trans_lt (ENNReal.lt_add_right hνC_lt.ne one_ne_zero))
    filter_upwards [h_ev] with k hk
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hνC_lt.ne, ENNReal.one_ne_top⟩) hk.le
    rwa [ENNReal.toReal_add hνC_lt.ne ENNReal.one_ne_top, ENNReal.toReal_one] at h1
  obtain ⟨K, hKcomp, hCK_nhds⟩ := exists_compact_superset hC
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, w₀ x ≤ M := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
    · obtain ⟨x₀, _, hmax⟩ := hKcomp.exists_isMaxOn hKne hw₀.continuousOn
      exact ⟨w₀ x₀, hw₀_nn x₀, fun x hx ↦ hmax hx⟩
  have h_seq_cobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ∫ x in C, w k x ∂μ k) :=
    (isBoundedUnder_of ⟨0, fun k ↦ setIntegral_nonneg hC.measurableSet fun x _ ↦ hw_nn k x⟩)
      |>.isCoboundedUnder_le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε₁ : ℝ := ε / (2 * (ν.real C + 2))
  let δ : ℝ := ε / (2 * (M + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have hδ : 0 < δ := by positivity
  obtain ⟨U₀, hCU₀, hU₀open, hU₀lt⟩ := Set.exists_isOpen_lt_of_lt C (ν C + ENNReal.ofReal δ)
    (ENNReal.lt_add_right hνC_lt.ne (ENNReal.ofReal_pos.mpr hδ).ne')
  let U : Set X := U₀ ∩ interior K; have hUopen : IsOpen U := hU₀open.inter isOpen_interior
  have hCU : C ⊆ U := subset_inter hCU₀ hCK_nhds
  have hUC_lt : ν (U \ C) ≤ ENNReal.ofReal δ := by
    have h1 : ν C + ν (U \ C) = ν U := by
      rw [← measure_union disjoint_sdiff_self_right (hUopen.measurableSet.diff hC.measurableSet),
        union_sdiff_cancel hCU]
    exact (ENNReal.add_le_add_iff_left hνC_lt.ne).mp
      (h1 ▸ (measure_mono inter_subset_left).trans hU₀lt.le)
  obtain ⟨χ, hχ1, hχcomp, hχsub, hχrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC hUopen hCU
  let β : C_c(X, ℝ) := ⟨⟨fun x ↦ w₀ x * χ x, hw₀.mul χ.continuous⟩,
    HasCompactSupport.mul_left (hasCompactSupport_def.mpr hχcomp)⟩
  have hβ_int_ν : Integrable (fun x ↦ β x) ν :=
    β.continuous.integrable_of_hasCompactSupport β.hasCompactSupport
  have hβ_ν_bound : ∫ x, β x ∂ν ≤ ∫ x in C, w₀ x ∂ν + ε / 2 := by
    have h_eq_U : ∫ x, β x ∂ν = ∫ x in U, β x ∂ν :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        Function.notMem_support.mp fun hm ↦
          hx (hχsub (subset_tsupport _ fun h0 ↦ hm (by simp [β, h0])))).symm
    have h_on_C : ∫ x in C, β x ∂ν = ∫ x in C, w₀ x ∂ν :=
      setIntegral_congr_fun hC.measurableSet fun x hx ↦ by simp [β, hχ1 hx]
    rw [h_eq_U, ← union_sdiff_cancel hCU, setIntegral_union disjoint_sdiff_self_right
      (hUopen.measurableSet.diff hC.measurableSet) hβ_int_ν.integrableOn hβ_int_ν.integrableOn,
      h_on_C]
    gcongr
    have h_diff_le : ν.real (U \ C) ≤ δ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUC_lt
      rwa [ENNReal.toReal_ofReal hδ.le] at h1
    calc ∫ x in U \ C, β x ∂ν
        ≤ ∫ _ in U \ C, M ∂ν := setIntegral_mono_on hβ_int_ν.integrableOn
          (integrableOn_const (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUC_lt))
          (hUopen.measurableSet.diff hC.measurableSet) fun x hx ↦ by
            have h1 := hM x (interior_subset hx.1.2)
            dsimp only [β, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
            nlinarith [hw₀_nn x, (hχrange x).1, (hχrange x).2]
      _ = ν.real (U \ C) * M := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ δ * M := mul_le_mul_of_nonneg_right h_diff_le hM0
      _ ≤ ε / 2 := by
          dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith
  have h_ev : ∀ᶠ k in atTop, ∫ x in C, w k x ∂μ k ≤ ∫ x, β x ∂μ k + ε₁ * (ν.real C + 1) := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h_unif) ε₁ hε₁, hμC_real_ev] with k hk hμk
    have hw₀_int : IntegrableOn w₀ C (μ k) := hw₀.continuousOn.integrableOn_compact hC
    have h1 : ∫ x in C, w k x ∂μ k ≤ ∫ x in C, (w₀ x + ε₁) ∂μ k :=
      setIntegral_mono_on ((hw k).continuousOn.integrableOn_compact hC)
        (hw₀_int.add (integrableOn_const hC.measure_lt_top.ne)) hC.measurableSet fun x hx ↦ by
          have hd : |w₀ x - w k x| < ε₁ := by simpa [Real.dist_eq] using hk x hx
          linarith [(abs_lt.mp hd).1]
    rw [integral_add hw₀_int (integrableOn_const hC.measure_lt_top.ne),
      setIntegral_const, smul_eq_mul] at h1
    have h2 : ∫ x in C, w₀ x ∂μ k ≤ ∫ x, β x ∂μ k :=
      (setIntegral_congr_fun hC.measurableSet fun x hx ↦ by simp [β, hχ1 hx]).trans_le
        (setIntegral_le_integral (β.continuous.integrable_of_hasCompactSupport β.hasCompactSupport)
          (ae_of_all _ fun x ↦ mul_nonneg (hw₀_nn x) (hχrange x).1))
    nlinarith
  have h_rhs : Tendsto (fun k ↦ ∫ x, β x ∂μ k + ε₁ * (ν.real C + 1)) atTop
      (𝓝 (∫ x, β x ∂ν + ε₁ * (ν.real C + 1))) := (hμ β).add tendsto_const_nhds
  have h_e1 : ε₁ * (ν.real C + 1) ≤ ε / 2 := by
    dsimp only [ε₁]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [ENNReal.toReal_nonneg (a := ν C)]
  calc limsup (fun k ↦ ∫ x in C, w k x ∂μ k) atTop
      ≤ ∫ x, β x ∂ν + ε₁ * (ν.real C + 1) :=
        h_rhs.limsup_eq ▸ limsup_le_limsup h_ev h_seq_cobdd h_rhs.isBoundedUnder_le
    _ ≤ ∫ x in C, w₀ x ∂ν + ε := by linarith

end VagueConvergence

/-! ### 4. Shared density, null-level bisection, and limit helpers -/

section SharedHelpers

lemma ennreal_le_liminf_add {u v : ℕ → ℝ≥0∞} :
    liminf u atTop + liminf v atTop ≤ liminf (fun k ↦ u k + v k) atTop := by
  by_cases h0 : liminf u atTop = 0 ∨ liminf v atTop = 0
  · rcases h0 with h | h
    · rw [h, zero_add]; exact liminf_le_liminf (Eventually.of_forall fun _ ↦ le_add_self)
    · rw [h, add_zero]; exact liminf_le_liminf (Eventually.of_forall fun _ ↦ le_self_add)
  · push Not at h0
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    obtain ⟨a, ha, b, hb, hcab⟩ := ENNReal.exists_lt_add_of_lt_add hc h0.1 h0.2
    refine hcab.le.trans (le_liminf_of_le (⟨⊤, fun _ _ ↦ le_top⟩ :
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ u k + v k)) ?_)
    filter_upwards [eventually_lt_of_lt_liminf ha, eventually_lt_of_lt_liminf hb] with k huk hvk
    exact (ENNReal.add_lt_add huk hvk).le

lemma limsup_const_mul_le_of_nonneg {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hge : IsBoundedUnder (· ≥ ·) atTop u) (hle : IsBoundedUnder (· ≤ ·) atTop u) :
    limsup (fun k ↦ c * u k) atTop ≤ c * limsup u atTop := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h_ev : ∀ᶠ k in atTop, u k < limsup u atTop + ε / c :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (div_pos hε hc_pos)) hle
  have h_ev2 : ∀ᶠ k in atTop, c * u k ≤ c * limsup u atTop + ε := by
    filter_upwards [h_ev] with k hk
    have := mul_lt_mul_of_pos_left hk hc_pos
    rw [mul_add, mul_div_cancel₀ _ hc_pos.ne'] at this; exact this.le
  obtain ⟨L, hL⟩ := hge; rw [eventually_map] at hL
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ c * u k) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨c * L, by
      rw [eventually_map]; exact hL.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hc⟩
  exact (limsup_le_limsup h_ev2 hcobdd
    (isBoundedUnder_const (a := c * limsup u atTop + ε))).trans_eq
    (limsup_const (c * limsup u atTop + ε))

lemma setLIntegral_iUnion_monotone {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {E : ℕ → Set α} (hEm : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    {g : α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in ⋃ n, E n, g x ∂ρ = ⨆ n, ∫⁻ x in E n, g x ∂ρ := by
  rw [← lintegral_indicator (MeasurableSet.iUnion hEm)]
  have h_eq : (⋃ n, E n).indicator g = fun x ↦ ⨆ n, (E n).indicator g x := by
    ext x; by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx; rw [indicator_of_mem hx]
      refine le_antisymm (le_iSup_of_le n (by simp [indicator_of_mem hn])) (iSup_le fun k ↦ ?_)
      by_cases hkx : x ∈ E k <;> simp [hkx]
    · rw [indicator_of_notMem hx]
      have h0 : ∀ k, (E k).indicator g x = 0 := fun k ↦
        indicator_of_notMem (fun hkx ↦ hx (mem_iUnion.mpr ⟨k, hkx⟩)) _
      exact (le_antisymm (iSup_le fun k ↦ (h0 k).le) bot_le).symm
  rw [h_eq, lintegral_iSup (fun n ↦ hg.indicator (hEm n)) fun m n hmn x ↦ by
    by_cases hx : x ∈ E m
    · simp [indicator_of_mem hx, indicator_of_mem (hmono hmn hx)]
    · simp [indicator_of_notMem hx]]
  simp_rw [lintegral_indicator (hEm _)]

lemma eventually_div_le_of_limsup_le {A B : ℕ → ℝ} {B₀ t r : ℝ}
    (hA_bdd : IsBoundedUnder (· ≤ ·) atTop A) (hA_ls : limsup A atTop ≤ t * B₀)
    (hB_tend : Tendsto B atTop (𝓝 B₀)) (hB₀ : 0 < B₀) (ht0 : 0 ≤ t) (htr : t < r) :
    ∀ᶠ k in atTop, 0 < B k ∧ A k / B k ≤ r := by
  have hr_pos : 0 < r := lt_of_le_of_lt ht0 htr
  have hA_ev := eventually_lt_of_limsup_lt
    (hA_ls.trans_lt (by nlinarith : t * B₀ < ((t + r) / 2) * B₀)) hA_bdd
  have hB_pos_ev : ∀ᶠ k in atTop, 0 < B k := hB_tend.eventually (lt_mem_nhds hB₀)
  have hB_ev : ∀ᶠ k in atTop, ((t + r) / (2 * r)) * B₀ < B k := hB_tend.eventually (lt_mem_nhds (by
    have : (t + r) / (2 * r) < 1 := (div_lt_one (by linarith)).mpr (by linarith); nlinarith))
  filter_upwards [hA_ev, hB_ev, hB_pos_ev] with k hAk hBk hBk_pos
  refine ⟨hBk_pos, (div_le_iff₀ hBk_pos).mpr ?_⟩
  have h1 : ((t + r) / 2) * B₀ = r * (((t + r) / (2 * r)) * B₀) := by field_simp [hr_pos.ne']
  nlinarith

lemma exists_null_level_in_Ioo {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsFiniteMeasure ρ] {φ : α → ℝ} (hφ : Measurable φ)
    {u v : ℝ} (huv : u < v) : ∃ c ∈ Ioo u v, ρ {x | φ x = c} = 0 := by
  let S : Set ℝ := {r : ℝ | ρ {x | φ x = r} ≠ 0}
  have hS_count : S.Countable := by
    have hsub : S ⊆ ⋃ n : ℕ, {r : ℝ | ((n : ℝ≥0∞) + 1)⁻¹ < ρ {x | φ x = r}} := fun r hr ↦ by
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr
      exact mem_iUnion.mpr ⟨n,
        lt_of_le_of_lt (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)) hn⟩
    refine (countable_iUnion fun n ↦ Set.Finite.countable ?_).mono hsub
    by_contra hinf
    let N : ℕ := Nat.floor ((ρ univ).toReal * ((n : ℝ) + 1)) + 2
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hdisj : PairwiseDisjoint (F : Set ℝ) (fun r ↦ {x | φ x = r}) := fun _ _ _ _ hne ↦
      disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hle : (N : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ ρ univ := by
      calc (N : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹
          = ∑ _r ∈ F, ((n : ℝ≥0∞) + 1)⁻¹ := by rw [Finset.sum_const, hFcard, nsmul_eq_mul]
        _ ≤ ∑ r ∈ F, ρ {x | φ x = r} := Finset.sum_le_sum fun r hr ↦ (hFsub hr).le
        _ = ρ (⋃ r ∈ F, {x | φ x = r}) :=
          (measure_biUnion_finset hdisj fun r _ ↦ hφ (measurableSet_singleton r)).symm
        _ ≤ ρ univ := measure_mono (subset_univ _)
    have hreal := ENNReal.toReal_mono (measure_ne_top ρ univ) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hreal
    have := Nat.lt_floor_add_one ((ρ univ).toReal * ((n : ℝ) + 1))
    dsimp only [N] at hreal; push_cast at hreal; linarith
  by_contra hnone; push Not at hnone
  exact (Cardinal.Real.Ioo_countable_iff.mp (hS_count.mono fun r hr ↦ hnone r hr)).not_gt huv

lemma tendsto_setIntegral_of_tendstoUniformlyOn {α : Type*} [MeasurableSpace α]
    {lam : Measure α} {S : Set α} (hSm : MeasurableSet S) (hSfin : lam S ≠ ⊤)
    {w : ℕ → α → ℝ} {w₀ : α → ℝ}
    (hw : ∀ k, IntegrableOn (w k) S lam) (hw₀ : IntegrableOn w₀ S lam)
    (h_unif : TendstoUniformlyOn w w₀ atTop S) :
    Tendsto (fun k ↦ ∫ x in S, w k x ∂lam) atTop (𝓝 (∫ x in S, w₀ x ∂lam)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (lam.real S + 1)
  obtain ⟨N, hN⟩ :=
    ((Metric.tendstoUniformlyOn_iff.mp h_unif) η (by positivity)).exists_forall_of_atTop
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hw k) hw₀]
  calc |∫ x in S, (w k x - w₀ x) ∂lam|
      ≤ ∫ x in S, |w k x - w₀ x| ∂lam := abs_integral_le_integral_abs
    _ ≤ ∫ _ in S, η ∂lam := setIntegral_mono_on ((hw k).sub hw₀).abs
        (integrableOn_const hSfin) hSm fun x hx ↦ by
          have hd := hN k hk x hx; rw [Real.dist_eq, abs_sub_comm] at hd; exact hd.le
    _ = lam.real S * η := by rw [setIntegral_const, smul_eq_mul]
    _ < ε := by
        dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := lam S)]

section BorelHelpers

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

lemma integrableOn_toReal_rnDeriv_mul {lam μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    {g : X → ℝ} (hg : ContinuousOn g K) (hg0 : ∀ x ∈ K, 0 ≤ g x) :
    IntegrableOn (fun x ↦ (μ.rnDeriv lam x).toReal * g x) K lam := by
  obtain ⟨M, _, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, g x ≤ M := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne hg
      exact ⟨g x₀, hg0 x₀ hx₀, fun x hx ↦ hmax hx⟩
  refine Integrable.mono' ((μ.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne).const_mul M)
    (((μ.measurable_rnDeriv lam).ennreal_toReal.aestronglyMeasurable).mul
      (hg.aestronglyMeasurable hK.measurableSet)) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hg0 x hx))]
  nlinarith [hM x hx, ENNReal.toReal_nonneg (a := μ.rnDeriv lam x)]

lemma setIntegral_toReal_rnDeriv_mul_le {lam μ : Measure X}
    [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x in K, (μ.rnDeriv lam x).toReal * g x ∂lam ≤ ∫ x in K, g x ∂μ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hK.measurableSet fun x _ ↦ hg0 x),
    ofReal_integral_eq_lintegral_ofReal
      (integrableOn_toReal_rnDeriv_mul hK hg.continuousOn fun x _ ↦ hg0 x)
      (ae_of_all _ fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 x)),
    ofReal_integral_eq_lintegral_ofReal (hg.continuousOn.integrableOn_compact hK)
      (ae_of_all _ fun x ↦ hg0 x)]
  calc ∫⁻ x in K, ENNReal.ofReal ((μ.rnDeriv lam x).toReal * g x) ∂lam
      = ∫⁻ x in K, (μ.rnDeriv lam * fun x ↦ ENNReal.ofReal (g x)) x ∂lam :=
        setLIntegral_congr_fun_ae hK.measurableSet ((μ.rnDeriv_lt_top lam).mono fun x hx _ ↦ by
          simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hx.ne])
    _ = ∫⁻ x in K, ENNReal.ofReal (g x) ∂(lam.withDensity (μ.rnDeriv lam)) :=
        (setLIntegral_withDensity_eq_setLIntegral_mul lam (μ.measurable_rnDeriv lam)
          hg.measurable.ennreal_ofReal hK.measurableSet).symm
    _ ≤ ∫⁻ x in K, ENNReal.ofReal (g x) ∂μ :=
        lintegral_mono' (Measure.restrict_mono subset_rfl (μ.withDensity_rnDeriv_le lam)) le_rfl

lemma setIntegral_toReal_rnDeriv_mul_eq {lam ν : Measure X}
    [SigmaFinite lam] [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν]
    {K : Set X} (hK : IsCompact K) (hsing : (ν.singularPart lam) K = 0)
    {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x in K, (ν.rnDeriv lam x).toReal * g x ∂lam = ∫ x in K, g x ∂ν := by
  rw [← ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg hK.measurableSet fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 x))
      (setIntegral_nonneg hK.measurableSet fun x _ ↦ hg0 x),
    ofReal_integral_eq_lintegral_ofReal
      (integrableOn_toReal_rnDeriv_mul hK hg.continuousOn fun x _ ↦ hg0 x)
      (ae_of_all _ fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 x)),
    ofReal_integral_eq_lintegral_ofReal (hg.continuousOn.integrableOn_compact hK)
      (ae_of_all _ fun x ↦ hg0 x)]
  have hrestr : ν.restrict K = (lam.withDensity (ν.rnDeriv lam)).restrict K := by
    conv_lhs => rw [ν.haveLebesgueDecomposition_add lam]
    rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hsing, zero_add]
  rw [hrestr, setLIntegral_withDensity_eq_setLIntegral_mul lam
    (ν.measurable_rnDeriv lam) hg.measurable.ennreal_ofReal hK.measurableSet]
  exact setLIntegral_congr_fun_ae hK.measurableSet ((ν.rnDeriv_lt_top lam).mono fun x hx _ ↦ by
    simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne])

lemma exists_isCompact_lusin_subset {lam : Measure X} [lam.Regular]
    {C C₀ : Set X} (hC : IsCompact C) (hC₀m : MeasurableSet C₀) (hC₀ : lam C₀ = 0)
    {φ : X → ℝ} (hφ : Measurable φ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ C \ C₀, IsCompact K ∧ lam (C \ K) < ε ∧ ContinuousOn φ K := by
  have hfin : lam (C \ C₀) ≠ ⊤ :=
    ne_top_of_le_ne_top hC.measure_lt_top.ne (measure_mono sdiff_subset)
  obtain ⟨K, hKsub, hKclosed, hKlam, hKcont⟩ :=
    hφ.exists_isClosed_measure_sdiff_lt_continuousOn
      (hC.measurableSet.diff hC₀m).nullMeasurableSet hfin hε
  refine ⟨K, hKsub, hC.of_isClosed_subset hKclosed (hKsub.trans sdiff_subset), ?_, hKcont⟩
  rwa [Set.sdiff_sdiff_comm, measure_sdiff_null hC₀] at hKlam

lemma limsup_setIntegral_rnDeriv_mul_le [LocallyCompactSpace X]
    {lam : Measure X} [SigmaFinite lam] [IsFiniteMeasureOnCompacts lam]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, IsFiniteMeasureOnCompacts (μ k)]
    {ν : Measure X} [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    (hμ : VagueTendsto μ ν) {K : Set X} (hK : IsCompact K) (hsing : (ν.singularPart lam) K = 0)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (h_unif : TendstoUniformlyOn w w₀ atTop K)
    {t : ℝ} (hφ_le : ∀ x ∈ K, (ν.rnDeriv lam x).toReal ≤ t) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ ∫ x in K, ((μ k).rnDeriv lam x).toReal * w k x ∂lam) ∧
    limsup (fun k ↦ ∫ x in K, ((μ k).rnDeriv lam x).toReal * w k x ∂lam) atTop ≤
      t * ∫ x in K, w₀ x ∂lam := by
  have hμ_bdd := hμ.isBoundedUnder_setIntegral hK hw hw₀ hw₀_nn h_unif
  have hA_le : ∀ k, ∫ x in K, ((μ k).rnDeriv lam x).toReal * w k x ∂lam ≤ ∫ x in K, w k x ∂μ k :=
    fun k ↦ setIntegral_toReal_rnDeriv_mul_le hK (hw k) (hw_nn k)
  obtain ⟨U, hU⟩ := hμ_bdd
  have hA_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ ∫ x in K, ((μ k).rnDeriv lam x).toReal * w k x ∂lam) :=
    ⟨U, (eventually_map.mp hU).mono fun k hk ↦ (hA_le k).trans hk⟩
  refine ⟨hA_bdd, ?_⟩
  have hA_cobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ ∫ x in K, ((μ k).rnDeriv lam x).toReal * w k x ∂lam) :=
    (isBoundedUnder_of ⟨0, fun k ↦ setIntegral_nonneg hK.measurableSet fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hw_nn k x)⟩).isCoboundedUnder_le
  calc limsup (fun k ↦ ∫ x in K, ((μ k).rnDeriv lam x).toReal * w k x ∂lam) atTop
      ≤ limsup (fun k ↦ ∫ x in K, w k x ∂μ k) atTop :=
        limsup_le_limsup (Eventually.of_forall hA_le) hA_cobdd ⟨U, hU⟩
    _ ≤ ∫ x in K, w₀ x ∂ν := hμ.limsup_setIntegral_le hK hw hw_nn hw₀ hw₀_nn h_unif
    _ = ∫ x in K, (ν.rnDeriv lam x).toReal * w₀ x ∂lam :=
        (setIntegral_toReal_rnDeriv_mul_eq hK hsing hw₀ hw₀_nn).symm
    _ ≤ ∫ x in K, t * w₀ x ∂lam := setIntegral_mono_on
        (integrableOn_toReal_rnDeriv_mul hK hw₀.continuousOn fun x _ ↦ hw₀_nn x)
        ((hw₀.continuousOn.integrableOn_compact hK).const_mul t) hK.measurableSet
        fun x hx ↦ mul_le_mul_of_nonneg_right (hφ_le x hx) (hw₀_nn x)
    _ = t * ∫ x in K, w₀ x ∂lam := integral_const_mul t _

lemma weightedRestrict_rnDeriv_props {lam μ : Measure X}
    [IsFiniteMeasureOnCompacts lam] [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    let ρ : Measure X := (lam.restrict K).withDensity (fun x ↦ ENNReal.ofReal (g x))
    ρ univ = ENNReal.ofReal (∫ x in K, g x ∂lam) ∧
    Integrable (fun x ↦ (μ.rnDeriv lam x).toReal) ρ ∧
    ∫ x, (μ.rnDeriv lam x).toReal ∂ρ = ∫ x in K, (μ.rnDeriv lam x).toReal * g x ∂lam := by
  intro ρ
  refine ⟨?_, ?_, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal (hg.continuousOn.integrableOn_compact hK)
        (ae_of_all _ hg0)]
  · rw [integrable_withDensity_iff_integrable_smul₀' (μ := lam.restrict K)
      hg.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact (funext fun x ↦ by rw [ENNReal.toReal_ofReal (hg0 x), smul_eq_mul, mul_comm] :
      (fun x ↦ (ENNReal.ofReal (g x)).toReal • (μ.rnDeriv lam x).toReal) =
        fun x ↦ (μ.rnDeriv lam x).toReal * g x) ▸
      integrableOn_toReal_rnDeriv_mul hK hg.continuousOn fun x _ ↦ hg0 x
  · rw [integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact setIntegral_congr_fun hK.measurableSet fun x _ ↦ by
      rw [ENNReal.toReal_ofReal (hg0 x), smul_eq_mul, mul_comm]

lemma compact_bisection_induction {lam : Measure X} [IsFiniteMeasureOnCompacts lam]
    {K : Set X} (hK : IsCompact K) {φ : X → ℝ} (hφm : Measurable φ) (hφ_cont : ContinuousOn φ K)
    {P : Set X → ℝ → ℝ → Prop} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hrange : ∀ x ∈ K, a ≤ φ x ∧ φ x ≤ b)
    (hbase : ∀ (L : Set X) (u v : ℝ), L ⊆ K → IsCompact L → a ≤ u → u ≤ v → v ≤ b →
      v - u < δ → (∀ x ∈ L, u ≤ φ x ∧ φ x ≤ v) → P L u v)
    (hstep : ∀ (L₁ L₂ : Set X) (u c v : ℝ), L₁ ⊆ K → L₂ ⊆ K → IsCompact L₁ → IsCompact L₂ →
      AEDisjoint lam L₁ L₂ → P L₁ u c → P L₂ c v → P (L₁ ∪ L₂) u v) :
    P K a b := by
  have hpow_gt : ∃ n : ℕ, b - a < (4 / 3 : ℝ) ^ n * δ := by
    rcases le_or_gt (b - a) 0 with h | h
    · exact ⟨0, by simp; linarith⟩
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ h) (by norm_num : (3 / 4 : ℝ) < 1)
      have hinv : ((3 / 4 : ℝ) ^ n)⁻¹ = (4 / 3 : ℝ) ^ n := by rw [← inv_pow]; norm_num
      have hpos : (0 : ℝ) < (3 / 4 : ℝ) ^ n := by positivity
      have h1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ h).mp hn) (inv_pos.mpr hpos)
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hinv] at h1
      exact ⟨n, h1⟩
  obtain ⟨n, hn⟩ := hpow_gt
  have hrec : ∀ (n : ℕ) (L : Set X) (u v : ℝ), L ⊆ K → IsCompact L → a ≤ u → u ≤ v → v ≤ b →
      v - u < (4 / 3 : ℝ) ^ n * δ → (∀ x ∈ L, u ≤ φ x ∧ φ x ≤ v) → P L u v := by
    intro n; induction n with
    | zero =>
      intro L u v hLK hL hau huv hvb hlen hrg
      exact hbase L u v hLK hL hau huv hvb (by simpa using hlen) hrg
    | succ n ih =>
      intro L u v hLK hL hau huv hvb hlen hrg
      by_cases hlt : v - u < δ
      · exact hbase L u v hLK hL hau huv hvb hlt hrg
      · have huv_lt : u < v := by linarith
        have : IsFiniteMeasure (lam.restrict L) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hL.measure_lt_top⟩
        obtain ⟨c, hc_mem, hc_null⟩ := exists_null_level_in_Ioo (ρ := lam.restrict L) hφm
          (show u + (v - u) / 4 < u + 3 * (v - u) / 4 by linarith)
        let L₁ := L ∩ {x | φ x ≤ c}; let L₂ := L ∩ {x | c ≤ φ x}
        have hL₁ : IsCompact L₁ := hL.of_isClosed_subset
          ((hφ_cont.mono hLK).preimage_isClosed_of_isClosed hL.isClosed isClosed_Iic)
          inter_subset_left
        have hL₂ : IsCompact L₂ := hL.of_isClosed_subset
          ((hφ_cont.mono hLK).preimage_isClosed_of_isClosed hL.isClosed isClosed_Ici)
          inter_subset_left
        have hunion : L₁ ∪ L₂ = L := by
          ext x; simp only [L₁, L₂, mem_union, mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun hx ↦ (le_total (φ x) c).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩
        have hae : AEDisjoint lam L₁ L₂ := by
          rw [AEDisjoint]; rw [Measure.restrict_apply' hL.measurableSet] at hc_null
          refine measure_mono_null (fun x hx ↦ ?_) hc_null
          exact ⟨le_antisymm hx.1.2 hx.2.2, hx.1.1⟩
        have huc : u ≤ c := by linarith [hc_mem.1, sub_pos.mpr huv_lt]
        have hcv : c ≤ v := by linarith [hc_mem.2, sub_pos.mpr huv_lt]
        have hpow : (4 / 3 : ℝ) ^ (n + 1) * δ = 4 / 3 * ((4 / 3 : ℝ) ^ n * δ) := by
          rw [pow_succ']; ring
        exact hunion ▸ hstep L₁ L₂ u c v (inter_subset_left.trans hLK) (inter_subset_left.trans hLK)
          hL₁ hL₂ hae
          (ih L₁ u c (inter_subset_left.trans hLK) hL₁ hau huc (hcv.trans hvb)
            (by linarith [hc_mem.2, hpow]) fun x hx ↦ ⟨(hrg x hx.1).1, hx.2⟩)
          (ih L₂ c v (inter_subset_left.trans hLK) hL₂ (hau.trans huc) hcv hvb
            (by linarith [hc_mem.1, hpow]) fun x hx ↦ ⟨hx.2, (hrg x hx.1).2⟩)
  exact hrec n K a b subset_rfl hK le_rfl hab le_rfl hn hrange

end BorelHelpers

end SharedHelpers

end MeasureTheory
