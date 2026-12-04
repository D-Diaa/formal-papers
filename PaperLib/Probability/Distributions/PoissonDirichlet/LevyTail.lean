module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Lévy Tail Functions, Inverse Bijections, and Parametric Tail Measures

General inversion, measure pushforward, linear-growth series summability, and canonical parametric
specializations for continuous strictly decreasing Lévy tail functions `L : (0, ∞) → (0, ∞)` with
`lim_{x → 0⁺} L(x) = +∞` and `lim_{x → +∞} L(x) = 0`:

1. **Continuous strictly decreasing Lévy tail bijections**: `IsLevyTail`, the canonical inverse
   `levyTailInv L y = inf {x > 0 : L(x) ≤ y}` (together with its supremum characterization
   `sup {x > 0 : L(x) ≥ y}` and the vanishing of the reversed infimum `inf {x > 0 : L(x) ≥ y} = 0`),
   and the pushforward Lévy measure `levyTailMeasure L`, including restriction to `(1, ∞)` and
   identification with `volume.withDensity` for integral tails.
2. **Cauchy condensation / linear-growth scaling summability**: equivalence between summability of
   `n ↦ L⁻¹(n + 1)` and summability of `n ↦ L⁻¹(γ_n / c)` along arbitrary sequences with
   `γ_n / (n + 1) → 1` and `c > 0`.
3. **Canonical parametric Lévy tails**:
   - Positive `α`-stable tail `alphaStableLevyTail α x = x⁻ᵃ` (`0 < α < 1`),
   - Gamma Lévy tail `gammaLevyTail θ x = θ ∫_{x}^{∞} u⁻¹ e⁻ᵘ du` (`0 < θ`),
   - Generalized gamma (Pitman–Yor) Lévy tail
     `genGammaLevyTail α x = (α / Γ(1 - α)) ∫_{x}^{∞} u⁻ᵃ⁻¹ e⁻ᵘ du` (`0 < α < 1`), including its
     exact Laplace exponent `(1 + λ)ᵃ - 1` and strict log-convexity shift ratio inequality.

## Main declarations

- `IsLevyTail`, `levyTailInv`, `levyTailMeasure`, `isLevyTail_of_integral_Ioi`.
- `IsLevyTail.bijOn_Ioi`, `IsLevyTail.apply_levyTailInv`, `IsLevyTail.levyTailInv_apply`,
  `IsLevyTail.isLevyTail_levyTailInv`, `IsLevyTail.levyTailInv_eq_sSup_ge`,
  `IsLevyTail.isGLB_setOf_ge_zero`.
- `IsLevyTail.levyTailMeasure_Ioi`, `IsLevyTail.levyTailMeasure_Ioc`,
  `IsLevyTail.sigmaFinite_levyTailMeasure`, `IsLevyTail.noAtoms_levyTailMeasure`,
  `IsLevyTail.map_levyTailInv_restrict_Ioi_one`, `IsLevyTail.levyTailMeasure_eq_withDensity`.
- `IsLevyTail.summable_levyTailInv_nat_of_asymptotic`,
  `IsLevyTail.summable_levyTailInv_div_of_summable_nat`.
- `alphaStableLevyTail`, `isLevyTail_alphaStableLevyTail`, `levyTailInv_alphaStableLevyTail`,
  `levyTailMeasure_alphaStableLevyTail`, `summable_levyTailInv_alphaStableLevyTail`.
- `gammaLevyTail`, `isLevyTail_gammaLevyTail`, `levyTailMeasure_gammaLevyTail`,
  `levyTailInv_gammaLevyTail_le_exp`, `exp_lt_levyTailInv_gammaLevyTail`,
  `summable_levyTailInv_gammaLevyTail`, `one_lt_levyTailInv_gammaLevyTail_twenty`.
- `genGammaLevyTail`, `isLevyTail_genGammaLevyTail`, `levyTailMeasure_genGammaLevyTail`,
  `genGammaLevyTail_le_rpow`, `levyTailInv_genGammaLevyTail_le`,
  `summable_levyTailInv_genGammaLevyTail`, `lintegral_one_sub_exp_genGammaLevyTail`,
  `integral_one_sub_exp_genGammaLevyTail`, `levyTailInv_genGammaLevyTail_add_div_lt`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Continuous strictly decreasing Lévy tail bijections and tail measures -/

section LevyTailBijection

/-- A function `L : ℝ → ℝ` is a continuous strictly decreasing Lévy tail on `(0, ∞)` if it is
continuous and strictly antitone on `(0, ∞)` with `lim_{x → 0⁺} L(x) = +∞` and
`lim_{x → +∞} L(x) = 0`. -/
def IsLevyTail (L : ℝ → ℝ) : Prop :=
  ContinuousOn L (Ioi 0) ∧ StrictAntiOn L (Ioi 0) ∧
    Tendsto L (𝓝[>] 0) atTop ∧ Tendsto L atTop (𝓝 0)

theorem isLevyTail_def (L : ℝ → ℝ) :
    IsLevyTail L = (ContinuousOn L (Ioi 0) ∧ StrictAntiOn L (Ioi 0) ∧
      Tendsto L (𝓝[>] 0) atTop ∧ Tendsto L atTop (𝓝 0)) := by rfl

@[grind =]
theorem isLevyTail_iff {L : ℝ → ℝ} :
    IsLevyTail L ↔ ContinuousOn L (Ioi 0) ∧ StrictAntiOn L (Ioi 0) ∧
      Tendsto L (𝓝[>] 0) atTop ∧ Tendsto L atTop (𝓝 0) := Iff.rfl

/-- Continuity on `(0, ∞)` of a Lévy tail. -/
theorem IsLevyTail.continuousOn {L : ℝ → ℝ} (hL : IsLevyTail L) : ContinuousOn L (Ioi 0) := hL.1

/-- Strict antitonicity on `(0, ∞)` of a Lévy tail. -/
theorem IsLevyTail.strictAntiOn {L : ℝ → ℝ} (hL : IsLevyTail L) : StrictAntiOn L (Ioi 0) := hL.2.1

/-- Divergence to `+∞` at `0⁺` of a Lévy tail. -/
theorem IsLevyTail.tendsto_nhdsGT_zero {L : ℝ → ℝ} (hL : IsLevyTail L) :
    Tendsto L (𝓝[>] 0) atTop := hL.2.2.1

/-- Vanishing at `+∞` of a Lévy tail. -/
theorem IsLevyTail.tendsto_atTop {L : ℝ → ℝ} (hL : IsLevyTail L) : Tendsto L atTop (𝓝 0) :=
  hL.2.2.2

/-- Every Lévy tail is strictly positive on `(0, ∞)`. -/
theorem IsLevyTail.pos {L : ℝ → ℝ} (hL : IsLevyTail L) {x : ℝ} (hx : 0 < x) : 0 < L x := by
  by_contra hle
  have hx1 : 0 < x + 1 := by linarith
  have hneg : L (x + 1) < 0 := (hL.strictAntiOn hx hx1 (by linarith)).trans_le (not_lt.mp hle)
  rcases ((hL.tendsto_atTop.eventually (Ioi_mem_nhds hneg)).and
    (eventually_ge_atTop (x + 1))).exists with ⟨w, hw_gt, hw_ge⟩
  exact not_lt_of_ge (hL.strictAntiOn.antitoneOn hx1 (hx1.trans_le hw_ge) hw_ge) hw_gt

/-- A Lévy tail restricts to a bijection from `(0, ∞)` onto `(0, ∞)`. -/
theorem IsLevyTail.bijOn_Ioi {L : ℝ → ℝ} (hL : IsLevyTail L) : BijOn L (Ioi 0) (Ioi 0) := by
  refine ⟨fun x hx ↦ hL.pos hx, hL.strictAntiOn.injOn, fun y hy ↦ ?_⟩
  rcases ((hL.tendsto_nhdsGT_zero.eventually_ge_atTop y).and self_mem_nhdsWithin).exists with
    ⟨a, hya, ha⟩
  rcases ((hL.tendsto_atTop.eventually (Iio_mem_nhds hy)).and (eventually_ge_atTop a)).exists with
    ⟨b, hby, hab⟩
  have hsub : Icc a b ⊆ Ioi 0 := fun z hz ↦ ha.trans_le hz.1
  rcases intermediate_value_Icc' hab (hL.continuousOn.mono hsub) ⟨hby.le, hya⟩ with ⟨x, hx, hLx⟩
  exact ⟨x, hsub hx, hLx⟩

/-- Canonical inverse on `(0, ∞)` of a Lévy tail `L : ℝ → ℝ`, defined for `y > 0` by
`inf {x > 0 : L(x) ≤ y}` and extended by `0` on `(-∞, 0]`. -/
def levyTailInv (L : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then sInf {x : ℝ | 0 < x ∧ L x ≤ y} else 0

theorem levyTailInv_def (L : ℝ → ℝ) (y : ℝ) :
    levyTailInv L y = if 0 < y then sInf {x : ℝ | 0 < x ∧ L x ≤ y} else 0 := by rfl

/-- Unfolding `levyTailInv L y` for `y > 0`. -/
theorem levyTailInv_of_pos {L : ℝ → ℝ} {y : ℝ} (hy : 0 < y) :
    levyTailInv L y = sInf {x : ℝ | 0 < x ∧ L x ≤ y} := ite_eq_left hy

@[simp, grind =]
theorem levyTailInv_of_nonpos {L : ℝ → ℝ} {y : ℝ} (hy : y ≤ 0) : levyTailInv L y = 0 :=
  ite_eq_right (not_lt_of_ge hy)

/-- Left inverse identity `L⁻¹(L(x)) = x` on `(0, ∞)` for a Lévy tail `L`. -/
theorem IsLevyTail.levyTailInv_apply {L : ℝ → ℝ} (hL : IsLevyTail L) {x : ℝ} (hx : 0 < x) :
    levyTailInv L (L x) = x := by
  rw [levyTailInv_of_pos (hL.pos hx)]
  have hset : {z : ℝ | 0 < z ∧ L z ≤ L x} = Ici x := by
    ext z; simp only [Set.mem_ofPred_eq, mem_Ici]
    refine ⟨fun ⟨hz, hle⟩ ↦ not_lt.mp fun hlt ↦ not_lt_of_ge hle (hL.strictAntiOn hz hx hlt),
      fun hxz ↦ ⟨hx.trans_le hxz, hL.strictAntiOn.antitoneOn hx (hx.trans_le hxz) hxz⟩⟩
  rw [hset, csInf_Ici]

/-- Strict positivity of `levyTailInv L y` for `y > 0`. -/
theorem IsLevyTail.levyTailInv_pos {L : ℝ → ℝ} (hL : IsLevyTail L) {y : ℝ} (hy : 0 < y) :
    0 < levyTailInv L y := by
  rcases hL.bijOn_Ioi.2.2 hy with ⟨x, hx, rfl⟩
  rwa [hL.levyTailInv_apply hx]

/-- Nonnegativity of `levyTailInv L y` for all `y : ℝ`. -/
theorem IsLevyTail.levyTailInv_nonneg {L : ℝ → ℝ} (hL : IsLevyTail L) (y : ℝ) :
    0 ≤ levyTailInv L y := by
  rcases le_or_gt y 0 with hy | hy
  · simp [hy]
  · exact (hL.levyTailInv_pos hy).le

/-- Right inverse identity `L(L⁻¹(y)) = y` on `(0, ∞)` for a Lévy tail `L`. -/
theorem IsLevyTail.apply_levyTailInv {L : ℝ → ℝ} (hL : IsLevyTail L) {y : ℝ} (hy : 0 < y) :
    L (levyTailInv L y) = y := by
  rcases hL.bijOn_Ioi.2.2 hy with ⟨x, hx, rfl⟩
  rw [hL.levyTailInv_apply hx]

/-- Order-reversing upper Galois equivalence `L⁻¹(y) ≤ x ↔ L(x) ≤ y` on `(0, ∞)`. -/
theorem IsLevyTail.levyTailInv_le_iff {L : ℝ → ℝ} (hL : IsLevyTail L) {y x : ℝ}
    (hy : 0 < y) (hx : 0 < x) : levyTailInv L y ≤ x ↔ L x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ not_lt.mp fun hlt ↦ not_le_of_gt ?_ h⟩
  · simpa only [hL.apply_levyTailInv hy] using
      hL.strictAntiOn.antitoneOn (hL.levyTailInv_pos hy) hx h
  · simpa only [hL.apply_levyTailInv hy] using hL.strictAntiOn hx (hL.levyTailInv_pos hy) hlt

/-- Order-reversing lower Galois equivalence `x ≤ L⁻¹(y) ↔ y ≤ L(x)` on `(0, ∞)`. -/
theorem IsLevyTail.le_levyTailInv_iff {L : ℝ → ℝ} (hL : IsLevyTail L) {y x : ℝ}
    (hy : 0 < y) (hx : 0 < x) : x ≤ levyTailInv L y ↔ y ≤ L x := by
  refine ⟨fun h ↦ ?_, fun h ↦ not_lt.mp fun hlt ↦ not_le_of_gt ?_ h⟩
  · simpa only [hL.apply_levyTailInv hy] using
      hL.strictAntiOn.antitoneOn hx (hL.levyTailInv_pos hy) h
  · simpa only [hL.apply_levyTailInv hy] using hL.strictAntiOn (hL.levyTailInv_pos hy) hx hlt

/-- Strict order-reversing equivalence `L⁻¹(y) < x ↔ L(x) < y` on `(0, ∞)`. -/
theorem IsLevyTail.levyTailInv_lt_iff {L : ℝ → ℝ} (hL : IsLevyTail L) {y x : ℝ}
    (hy : 0 < y) (hx : 0 < x) : levyTailInv L y < x ↔ L x < y := by
  rw [← not_le, hL.le_levyTailInv_iff hy hx, not_le]

/-- Strict order-reversing equivalence `x < L⁻¹(y) ↔ y < L(x)` on `(0, ∞)`. -/
theorem IsLevyTail.lt_levyTailInv_iff {L : ℝ → ℝ} (hL : IsLevyTail L) {y x : ℝ}
    (hy : 0 < y) (hx : 0 < x) : x < levyTailInv L y ↔ y < L x := by
  rw [← not_le, hL.levyTailInv_le_iff hy hx, not_le]

/-- `levyTailInv L` is strictly antitone on `(0, ∞)`. -/
theorem IsLevyTail.strictAntiOn_levyTailInv {L : ℝ → ℝ} (hL : IsLevyTail L) :
    StrictAntiOn (levyTailInv L) (Ioi 0) := fun _ hy₁ _ hy₂ hlt ↦ by
  rwa [hL.levyTailInv_lt_iff hy₂ (hL.levyTailInv_pos hy₁), hL.apply_levyTailInv hy₁]

/-- Supremum characterization `L⁻¹(y) = sup {x > 0 : y ≤ L(x)}` for `y > 0`. -/
theorem IsLevyTail.levyTailInv_eq_sSup_ge {L : ℝ → ℝ} (hL : IsLevyTail L) {y : ℝ} (hy : 0 < y) :
    levyTailInv L y = sSup {x : ℝ | 0 < x ∧ y ≤ L x} := by
  have hset : {x : ℝ | 0 < x ∧ y ≤ L x} = Ioc 0 (levyTailInv L y) := by
    ext x
    exact ⟨fun ⟨hx, hge⟩ ↦ ⟨hx, (hL.le_levyTailInv_iff hy hx).mpr hge⟩,
      fun ⟨hx, hle⟩ ↦ ⟨hx, (hL.le_levyTailInv_iff hy hx).mp hle⟩⟩
  rw [hset, csSup_Ioc (hL.levyTailInv_pos hy)]

/-- The greatest lower bound of `{x > 0 : y ≤ L(x)}` is `0`, showing that the reversed-inequality
infimum `inf {x > 0 : L(x) ≥ y}` collapses to `0` rather than `levyTailInv L y > 0`. -/
theorem IsLevyTail.isGLB_setOf_ge_zero {L : ℝ → ℝ} (hL : IsLevyTail L) {y : ℝ} (hy : 0 < y) :
    IsGLB {x : ℝ | 0 < x ∧ y ≤ L x} 0 := by
  have hset : {x : ℝ | 0 < x ∧ y ≤ L x} = Ioc 0 (levyTailInv L y) := by
    ext x
    exact ⟨fun ⟨hx, hge⟩ ↦ ⟨hx, (hL.le_levyTailInv_iff hy hx).mpr hge⟩,
      fun ⟨hx, hle⟩ ↦ ⟨hx, (hL.le_levyTailInv_iff hy hx).mp hle⟩⟩
  rw [hset]
  exact isGLB_Ioc (hL.levyTailInv_pos hy)

/-- `levyTailInv L y → +∞` as `y → 0⁺`. -/
theorem IsLevyTail.tendsto_levyTailInv_nhdsGT_zero {L : ℝ → ℝ} (hL : IsLevyTail L) :
    Tendsto (levyTailInv L) (𝓝[>] 0) atTop := by
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  have hm : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  refine mem_of_superset (Ioo_mem_nhdsGT (hL.pos hm)) fun y hy ↦ ?_
  exact (le_max_left b 1).trans ((hL.lt_levyTailInv_iff hy.1 hm).mpr hy.2).le

/-- `levyTailInv L y → 0` as `y → +∞`. -/
theorem IsLevyTail.tendsto_levyTailInv_atTop {L : ℝ → ℝ} (hL : IsLevyTail L) :
    Tendsto (levyTailInv L) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun y ↦ ha.trans_le (hL.levyTailInv_nonneg y),
    fun b hb ↦ (eventually_gt_atTop (L b)).mono fun y hy ↦
      (hL.levyTailInv_lt_iff ((hL.pos hb).trans hy) hb).mpr hy⟩

/-- Continuity on `(0, ∞)` of `levyTailInv L`. -/
theorem IsLevyTail.continuousOn_levyTailInv {L : ℝ → ℝ} (hL : IsLevyTail L) :
    ContinuousOn (levyTailInv L) (Ioi 0) := by
  refine isOpen_Ioi.continuousOn_iff.mpr fun y₀ (hy₀ : 0 < y₀) ↦ tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    let x : ℝ := max a (levyTailInv L y₀ / 2)
    have hx_pos : 0 < x := lt_of_lt_of_le (half_pos (hL.levyTailInv_pos hy₀)) (le_max_right _ _)
    have hx_lt : x < levyTailInv L y₀ := max_lt ha (half_lt_self (hL.levyTailInv_pos hy₀))
    refine Filter.mem_of_superset (Ioo_mem_nhds hy₀ ((hL.lt_levyTailInv_iff hy₀ hx_pos).mp hx_lt))
      fun y hy ↦ (le_max_left _ _).trans_lt ((hL.lt_levyTailInv_iff hy.1 hx_pos).mpr hy.2)
  · intro b hb
    have hb_pos : 0 < b := (hL.levyTailInv_pos hy₀).trans hb
    refine Filter.mem_of_superset (Ioi_mem_nhds ((hL.levyTailInv_lt_iff hy₀ hb_pos).mp hb))
      fun y (hy : L b < y) ↦ (hL.levyTailInv_lt_iff ((hL.pos hb_pos).trans hy) hb_pos).mpr hy

/-- The canonical inverse `levyTailInv L` of a Lévy tail is itself a Lévy tail. -/
theorem IsLevyTail.isLevyTail_levyTailInv {L : ℝ → ℝ} (hL : IsLevyTail L) :
    IsLevyTail (levyTailInv L) :=
  ⟨hL.continuousOn_levyTailInv, hL.strictAntiOn_levyTailInv,
    hL.tendsto_levyTailInv_nhdsGT_zero, hL.tendsto_levyTailInv_atTop⟩

/-- Borel measurability of `levyTailInv L` for any Lévy tail `L`. -/
@[fun_prop]
theorem IsLevyTail.measurable_levyTailInv {L : ℝ → ℝ} (hL : IsLevyTail L) :
    Measurable (levyTailInv L) := by
  refine measurable_of_Ioi fun a ↦ ?_
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hset : levyTailInv L ⁻¹' Ioi a = univ :=
      eq_univ_of_forall fun y ↦ ha.trans_le (hL.levyTailInv_nonneg y)
    rw [hset]; exact MeasurableSet.univ
  · have hset : levyTailInv L ⁻¹' Ioi 0 = Ioi 0 := by
      ext y
      refine ⟨fun (hy : 0 < levyTailInv L y) ↦ not_le.mp fun hle ↦ ?_,
        fun hy ↦ hL.levyTailInv_pos hy⟩
      simp [hle] at hy
    rw [hset]; exact measurableSet_Ioi
  · have hset : levyTailInv L ⁻¹' Ioi a = Ioo 0 (L a) := by
      ext y
      refine ⟨fun (hy : a < levyTailInv L y) ↦ ?_,
        fun ⟨hy₀, hyL⟩ ↦ (hL.lt_levyTailInv_iff hy₀ ha).mpr hyL⟩
      have hy₀ : 0 < y := not_le.mp fun hle ↦ by simp [hle] at hy; linarith
      exact ⟨hy₀, (hL.lt_levyTailInv_iff hy₀ ha).mp hy⟩
    rw [hset]; exact measurableSet_Ioo

/-- Pushforward under `levyTailInv L` of Lebesgue measure restricted to `(0, ∞)`. When
`IsLevyTail L` holds, this measure vanishes on `(-∞, 0]` and assigns mass `L(x)` to `(x, ∞)` for
every `x > 0`. -/
def levyTailMeasure (L : ℝ → ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioi 0)).map (levyTailInv L)

theorem levyTailMeasure_def (L : ℝ → ℝ) :
    levyTailMeasure L = ((volume : Measure ℝ).restrict (Ioi 0)).map (levyTailInv L) := by rfl

/-- `levyTailMeasure L` assigns zero mass to `(-∞, 0]`. -/
theorem IsLevyTail.levyTailMeasure_Iic_zero {L : ℝ → ℝ} (hL : IsLevyTail L) :
    levyTailMeasure L (Iic 0) = 0 := by
  rw [levyTailMeasure_def, Measure.map_apply hL.measurable_levyTailInv measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioi]
  have hemp : levyTailInv L ⁻¹' Iic 0 ∩ Ioi 0 = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y ⟨hle, hy⟩ ↦ not_lt_of_ge hle (hL.levyTailInv_pos hy)
  rw [hemp, measure_empty]

/-- For every `x > 0`, `levyTailMeasure L (Ioi x) = ENNReal.ofReal (L x)`. -/
theorem IsLevyTail.levyTailMeasure_Ioi {L : ℝ → ℝ} (hL : IsLevyTail L) {x : ℝ} (hx : 0 < x) :
    levyTailMeasure L (Ioi x) = ENNReal.ofReal (L x) := by
  rw [levyTailMeasure_def, Measure.map_apply hL.measurable_levyTailInv measurableSet_Ioi,
    Measure.restrict_apply' measurableSet_Ioi]
  have hset : levyTailInv L ⁻¹' Ioi x ∩ Ioi 0 = Ioo 0 (L x) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨hyx, hy⟩ ↦ ⟨hy, (hL.lt_levyTailInv_iff hy hx).mp hyx⟩,
      fun ⟨hy, hyL⟩ ↦ ⟨(hL.lt_levyTailInv_iff hy hx).mpr hyL, hy⟩⟩
  rw [hset, Real.volume_Ioo, sub_zero]

/-- For `0 < a ≤ b`, `levyTailMeasure L (Ioc a b) = ENNReal.ofReal (L a - L b)`. -/
theorem IsLevyTail.levyTailMeasure_Ioc {L : ℝ → ℝ} (hL : IsLevyTail L) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    levyTailMeasure L (Ioc a b) = ENNReal.ofReal (L a - L b) := by
  have hb : 0 < b := ha.trans_le hab
  rw [levyTailMeasure_def, Measure.map_apply hL.measurable_levyTailInv measurableSet_Ioc,
    Measure.restrict_apply' measurableSet_Ioi]
  have hset : levyTailInv L ⁻¹' Ioc a b ∩ Ioi 0 = Ico (L b) (L a) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioi, mem_Ico]
    refine ⟨fun ⟨⟨hay, hyb⟩, hy⟩ ↦ ⟨(hL.levyTailInv_le_iff hy hb).mp hyb,
        (hL.lt_levyTailInv_iff hy ha).mp hay⟩, fun ⟨hby, hya⟩ ↦ ?_⟩
    have hy : 0 < y := (hL.pos hb).trans_le hby
    exact ⟨⟨(hL.lt_levyTailInv_iff hy ha).mpr hya, (hL.levyTailInv_le_iff hy hb).mpr hby⟩, hy⟩
  rw [hset, Real.volume_Ico]

/-- `levyTailMeasure L` is `σ`-finite for every Lévy tail `L`. -/
theorem IsLevyTail.sigmaFinite_levyTailMeasure {L : ℝ → ℝ} (hL : IsLevyTail L) :
    SigmaFinite (levyTailMeasure L) := by
  refine ⟨⟨⟨fun n : ℕ ↦ Iic 0 ∪ Ioi (1 / ((n : ℝ) + 1)), fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · refine (measure_union_le _ _).trans_lt ?_
    rw [hL.levyTailMeasure_Iic_zero, zero_add, hL.levyTailMeasure_Ioi (by positivity)]
    exact ENNReal.ofReal_lt_top
  · refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    rcases le_or_gt x 0 with hx | hx
    · exact ⟨0, Or.inl hx⟩
    · rcases exists_nat_one_div_lt hx with ⟨n, hn⟩
      exact ⟨n, Or.inr hn⟩

/-- `levyTailMeasure L` is diffuse (atomless, `NullSingletonClass`) for every Lévy tail `L`. -/
theorem IsLevyTail.noAtoms_levyTailMeasure {L : ℝ → ℝ} (hL : IsLevyTail L) :
    NullSingletonClass (levyTailMeasure L) := by
  refine ⟨fun x ↦ ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · exact measure_mono_null (singleton_subset_iff.mpr hx) hL.levyTailMeasure_Iic_zero
  · rw [levyTailMeasure_def,
      Measure.map_apply hL.measurable_levyTailInv (measurableSet_singleton x),
      Measure.restrict_apply' measurableSet_Ioi]
    have hset : levyTailInv L ⁻¹' {x} ∩ Ioi 0 = {L x} := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioi]
      exact ⟨fun ⟨hyx, hy⟩ ↦ by rw [← hyx, hL.apply_levyTailInv hy],
        fun h ↦ by subst h; exact ⟨hL.levyTailInv_apply hx, hL.pos hx⟩⟩
    rw [hset, Real.volume_singleton]

private theorem measure_union_eq_right_of_null_left {μ : Measure ℝ} {s t : Set ℝ} (hs : μ s = 0) :
    μ (s ∪ t) = μ t :=
  le_antisymm ((measure_union_le s t).trans (by rw [hs, zero_add]))
    (measure_mono subset_union_right)

/-- Because `levyTailMeasure L` vanishes on `(-∞, 0]`, restricting it to `(0, b)` agrees with
restricting it to `(-∞, b)`. -/
theorem IsLevyTail.restrict_levyTailMeasure_Ioo_zero_eq_Iio {L : ℝ → ℝ} (hL : IsLevyTail L)
    (b : ℝ) : (levyTailMeasure L).restrict (Ioo 0 b) = (levyTailMeasure L).restrict (Iio b) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hsub : s ∩ Iio b = (s ∩ (Iio b ∩ Iic 0)) ∪ (s ∩ Ioo 0 b) := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_union, mem_Iic, mem_Ioo]
    exact ⟨fun ⟨hxs, hxb⟩ ↦ (le_or_gt x 0).imp (fun h ↦ ⟨hxs, hxb, h⟩) (fun h ↦ ⟨hxs, h, hxb⟩),
      fun h ↦ h.elim (fun ⟨hxs, hxb, _⟩ ↦ ⟨hxs, hxb⟩) (fun ⟨hxs, _, hxb⟩ ↦ ⟨hxs, hxb⟩)⟩
  have hnull : levyTailMeasure L (s ∩ (Iio b ∩ Iic 0)) = 0 :=
    measure_mono_null (fun _ (hx : _ ∈ s ∩ (Iio b ∩ Iic 0)) ↦ hx.2.2)
      hL.levyTailMeasure_Iic_zero
  rw [hsub, measure_union_eq_right_of_null_left hnull]

/-- Pushing forward Lebesgue measure on `(r, ∞)` (`r > 0`) under `levyTailInv L` yields
`levyTailMeasure L` restricted to `(0, L⁻¹(r))`. -/
theorem IsLevyTail.map_levyTailInv_restrict_Ioi {L : ℝ → ℝ} (hL : IsLevyTail L) {r : ℝ}
    (hr : 0 < r) :
    ((volume : Measure ℝ).restrict (Ioi r)).map (levyTailInv L) =
      (levyTailMeasure L).restrict (Ioo 0 (levyTailInv L r)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hL.measurable_levyTailInv hs, Measure.restrict_apply' measurableSet_Ioi,
    Measure.restrict_apply hs, levyTailMeasure_def,
    Measure.map_apply hL.measurable_levyTailInv (hs.inter measurableSet_Ioo),
    Measure.restrict_apply' measurableSet_Ioi]
  congr 1; ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
  refine ⟨fun ⟨hys, hyr⟩ ↦ ?_, fun ⟨⟨hys, _, hylt⟩, hy₀⟩ ↦ ⟨hys, ?_⟩⟩
  · have hy₀ : 0 < y := hr.trans hyr
    exact ⟨⟨hys, hL.levyTailInv_pos hy₀, hL.strictAntiOn_levyTailInv hr hy₀ hyr⟩, hy₀⟩
  · have hLr := (hL.levyTailInv_lt_iff hy₀ (hL.levyTailInv_pos hr)).mp hylt
    rwa [hL.apply_levyTailInv hr] at hLr

/-- Pushing forward Lebesgue measure on `(1, ∞)` under `levyTailInv L` yields `levyTailMeasure L`
restricted to `(0, L⁻¹(1))`. -/
theorem IsLevyTail.map_levyTailInv_restrict_Ioi_one {L : ℝ → ℝ} (hL : IsLevyTail L) :
    ((volume : Measure ℝ).restrict (Ioi 1)).map (levyTailInv L) =
      (levyTailMeasure L).restrict (Ioo 0 (levyTailInv L 1)) :=
  hL.map_levyTailInv_restrict_Ioi zero_lt_one

/-- Pushing forward Lebesgue measure on `(1, ∞)` under `levyTailInv L` also equals
`levyTailMeasure L` restricted to `(-∞, L⁻¹(1))`. -/
theorem IsLevyTail.map_levyTailInv_restrict_Ioi_one_eq_Iio {L : ℝ → ℝ} (hL : IsLevyTail L) :
    ((volume : Measure ℝ).restrict (Ioi 1)).map (levyTailInv L) =
      (levyTailMeasure L).restrict (Iio (levyTailInv L 1)) :=
  hL.map_levyTailInv_restrict_Ioi_one.trans
    (hL.restrict_levyTailMeasure_Ioo_zero_eq_Iio (levyTailInv L 1))

/-- **Density bridge for Lévy tail measures**: if `L(x) = ∫_{u > x} g(u) du` on `(0, ∞)` for a
nonnegative measurable density `g` vanishing on `(-∞, 0]` and integrable on `(x, ∞)` for all
`x > 0`, then `levyTailMeasure L = volume.withDensity (ENNReal.ofReal ∘ g)`. -/
theorem IsLevyTail.levyTailMeasure_eq_withDensity {L : ℝ → ℝ} (hL : IsLevyTail L) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_zero : ∀ x ≤ 0, g x = 0) (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_int : ∀ x > 0, IntegrableOn g (Ioi x))
    (hL_eq : ∀ x > 0, L x = ∫ u in Ioi x, g u) :
    levyTailMeasure L = volume.withDensity (fun u ↦ ENNReal.ofReal (g u)) := by
  let _ := hg_meas
  let μ := levyTailMeasure L
  let ν := volume.withDensity (fun u ↦ ENNReal.ofReal (g u))
  have hν_Iic : ν (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic fun u hu ↦ by rw [hg_zero u hu, ENNReal.ofReal_zero],
      lintegral_zero]
  have hν_Ioi {x : ℝ} (hx : 0 < x) : ν (Ioi x) = ENNReal.ofReal (L x) := by
    rw [withDensity_apply _ measurableSet_Ioi, hL_eq x hx,
      ofReal_integral_eq_lintegral_ofReal (hg_int x hx)
        ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun u hu ↦ hg_nn u (hx.trans hu))]
  have hrest {δ : ℝ} (hδ : 0 < δ) : μ.restrict (Ioi δ) = ν.restrict (Ioi δ) := by
    have hfin_μ : IsFiniteMeasure (μ.restrict (Ioi δ)) :=
      ⟨by rw [Measure.restrict_apply_univ, hL.levyTailMeasure_Ioi hδ]; exact ENNReal.ofReal_lt_top⟩
    refine Measure.ext_of_Ici (μ.restrict (Ioi δ)) (ν.restrict (Ioi δ)) fun a ↦ ?_
    rcases le_or_gt a δ with ha | ha
    · have hsub : Ici a ∩ Ioi δ = Ioi δ := inter_eq_right.mpr fun u hu ↦ ha.trans hu.le
      rw [Measure.restrict_apply measurableSet_Ici, Measure.restrict_apply measurableSet_Ici,
        hsub, hL.levyTailMeasure_Ioi hδ, hν_Ioi hδ]
    · have hsub : Ici a ∩ Ioi δ = Ici a := inter_eq_left.mpr fun u (hu : a ≤ u) ↦ ha.trans_le hu
      have hμ_sing : μ {a} = 0 := by
        let _ := hL.noAtoms_levyTailMeasure
        exact measure_singleton a
      have hν_sing : ν {a} = 0 := by
        rw [withDensity_apply _ (measurableSet_singleton a),
          setLIntegral_measure_zero _ _ Real.volume_singleton]
      have hIci : Ici a = {a} ∪ Ioi a := by ext u; simp [le_iff_eq_or_lt]
      rw [Measure.restrict_apply measurableSet_Ici, Measure.restrict_apply measurableSet_Ici,
        hsub, hIci, measure_union_eq_right_of_null_left hμ_sing,
        measure_union_eq_right_of_null_left hν_sing,
        hL.levyTailMeasure_Ioi (hδ.trans ha), hν_Ioi (hδ.trans ha)]
  refine Measure.ext fun s hs ↦ ?_
  have hsplit (ρ : Measure ℝ) (hρ0 : ρ (Iic 0) = 0) :
      ρ s = ⨆ n : ℕ, (ρ.restrict (Ioi (1 / ((n : ℝ) + 1)))) s := by
    have hunion : (⋃ n : ℕ, s ∩ Ioi (1 / ((n : ℝ) + 1))) = s ∩ Ioi 0 := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_Ioi]
      refine ⟨fun ⟨n, hxs, hxn⟩ ↦ ⟨hxs, (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans hxn⟩,
        fun ⟨hxs, hx⟩ ↦ ?_⟩
      rcases exists_nat_one_div_lt hx with ⟨n, hn⟩; exact ⟨n, hxs, hn⟩
    have hmono : Monotone (fun n : ℕ ↦ s ∩ Ioi (1 / ((n : ℝ) + 1))) := fun m n hmn x ⟨hxs, hxm⟩ ↦
      ⟨hxs, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) hxm⟩
    have hs_decomp : s = (s ∩ Iic 0) ∪ (s ∩ Ioi 0) := by
      ext x; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
      exact ⟨fun hx ↦ (le_or_gt x 0).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    calc ρ s = ρ ((s ∩ Iic 0) ∪ (s ∩ Ioi 0)) := by rw [← hs_decomp]
      _ = ρ (s ∩ Ioi 0) :=
          measure_union_eq_right_of_null_left (measure_mono_null inter_subset_right hρ0)
      _ = ⨆ n : ℕ, ρ (s ∩ Ioi (1 / ((n : ℝ) + 1))) := by rw [← hunion, hmono.measure_iUnion]
      _ = ⨆ n : ℕ, (ρ.restrict (Ioi (1 / ((n : ℝ) + 1)))) s :=
          iSup_congr fun n ↦ (Measure.restrict_apply hs).symm
  rw [hsplit μ hL.levyTailMeasure_Iic_zero, hsplit ν hν_Iic]
  exact iSup_congr fun n ↦ by rw [hrest (by positivity)]

/-- Sufficient criterion for `IsLevyTail L` from an integral representation `L(x) = ∫_{u > x} g(u)`
whose density `g` is strictly positive on `(0, ∞)`, integrable on `(x, ∞)` for every `x > 0`, and
bounded below by `c * u⁻¹` (`c > 0`) on `(0, 1]`. -/
theorem isLevyTail_of_integral_Ioi {L g : ℝ → ℝ} {c : ℝ}
    (hg_meas : Measurable g) (hg_pos : ∀ u > 0, 0 < g u)
    (hg_int : ∀ x > 0, IntegrableOn g (Ioi x))
    (hc : 0 < c) (hg_low : ∀ u ∈ Ioc (0 : ℝ) 1, c * u⁻¹ ≤ g u)
    (hL_eq : ∀ x > 0, L x = ∫ u in Ioi x, g u) :
    IsLevyTail L := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isOpen_Ioi.continuousOn_iff.mpr fun x₀ (hx₀ : 0 < x₀) ↦ ?_
    let δ : ℝ := x₀ / 2
    have hbound_int : Integrable ((Ioi δ).indicator g) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (hg_int δ (half_pos hx₀))
    have hlim : Tendsto (fun x : ℝ ↦ ∫ u, (Ioi x).indicator g u) (𝓝 x₀)
        (𝓝 (∫ u, (Ioi x₀).indicator g u)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u ↦ ‖(Ioi δ).indicator g u‖) ?_ ?_ hbound_int.norm ?_
      · exact Filter.eventually_of_mem (Ioi_mem_nhds (half_lt_self hx₀)) fun _ _ ↦
          (hg_meas.indicator measurableSet_Ioi).aestronglyMeasurable
      · refine Filter.eventually_of_mem (Ioi_mem_nhds (half_lt_self hx₀)) fun x (hx : δ < x) ↦
          ae_of_all _ fun u ↦ ?_
        by_cases hux : x < u
        · simp [mem_Ioi.mpr hux, mem_Ioi.mpr (hx.trans hux)]
        · simp [hux]
      · have hae : ∀ᵐ u : ℝ, u ≠ x₀ := by rw [ae_iff]; simp
        refine hae.mono fun u hu ↦ ?_
        rcases lt_or_gt_of_ne hu with hlt | hgt
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioi_mem_nhds hlt] with x hx
          simp [not_lt_of_ge hx.le, not_lt_of_ge hlt.le]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Iio_mem_nhds hgt] with x hx
          simp [mem_Ioi.mpr hx, mem_Ioi.mpr hgt]
    change Tendsto L (𝓝 x₀) (𝓝 (L x₀))
    rw [hL_eq x₀ hx₀, ← integral_indicator measurableSet_Ioi]
    refine hlim.congr' ?_
    filter_upwards [Ioi_mem_nhds hx₀] with x hx
    rw [integral_indicator measurableSet_Ioi, hL_eq x hx]
  · intro x hx y hy hxy
    have hdisj : Disjoint (Ioc x y) (Ioi y) :=
      disjoint_left.mpr fun u hu1 hu2 ↦ not_lt_of_ge hu1.2 hu2
    have hint_Ioc : IntegrableOn g (Ioc x y) := (hg_int x hx).mono_set fun u hu ↦ hu.1
    rw [hL_eq x hx, hL_eq y hy, (Ioc_union_Ioi_eq_Ioi hxy.le).symm,
      setIntegral_union hdisj measurableSet_Ioi hint_Ioc (hg_int y hy)]
    have hpos_int : 0 < ∫ u in Ioc x y, g u := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioc).mpr <|
          ae_of_all _ fun u hu ↦ (hg_pos u (hx.trans hu.1)).le) hint_Ioc]
      have hsupp : Function.support g ∩ Ioc x y = Ioc x y :=
        inter_eq_right.mpr fun u (hu : u ∈ Ioc x y) ↦ (hg_pos u (hx.trans hu.1)).ne'
      rw [hsupp, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
    linarith
  · have hlog : Tendsto (fun x : ℝ ↦ c * (-Real.log x)) (𝓝[>] 0) atTop :=
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop hc
    refine tendsto_atTop_mono' _ ?_ hlog
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x ⟨hx0, hx1⟩
    have hint_Ioc : IntegrableOn g (Ioc x 1) := (hg_int x hx0).mono_set fun u hu ↦ hu.1
    have hinv_int : IntegrableOn (fun u : ℝ ↦ c * u⁻¹) (Ioc x 1) :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun u (hu : u ∈ Icc x 1) ↦
        (hx0.trans_le hu.1).ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc c * (-Real.log x)
        = ∫ u in Ioc x 1, c * u⁻¹ := by
            rw [← intervalIntegral.integral_of_le hx1.le, intervalIntegral.integral_const_mul,
              integral_inv_of_pos hx0 zero_lt_one, div_eq_mul_inv, one_mul, Real.log_inv]
      _ ≤ ∫ u in Ioc x 1, g u :=
          setIntegral_mono_on hinv_int hint_Ioc measurableSet_Ioc fun u hu ↦
            hg_low u ⟨hx0.trans hu.1, hu.2⟩
      _ ≤ ∫ u in Ioi x, g u := by
          refine setIntegral_mono_set (hg_int x hx0) ?_
            (Eventually.of_forall fun u (hu : u ∈ Ioc x 1) ↦ hu.1)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact (hg_pos u (hx0.trans hu)).le
      _ = L x := (hL_eq x hx0).symm
  · have hbound_int : Integrable ((Ioi (1 : ℝ)).indicator g) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (hg_int 1 zero_lt_one)
    have hlim : Tendsto (fun x : ℝ ↦ ∫ u, (Ioi x).indicator g u) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u ↦ ‖(Ioi (1 : ℝ)).indicator g u‖) ?_ ?_ hbound_int.norm ?_
      · exact Eventually.of_forall fun _ ↦
          (hg_meas.indicator measurableSet_Ioi).aestronglyMeasurable
      · refine (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ae_of_all _ fun u ↦ ?_
        by_cases hux : x < u
        · simp [mem_Ioi.mpr hux, mem_Ioi.mpr (hx.trans_lt hux)]
        · simp [hux]
      · refine ae_of_all _ fun u ↦ tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop u] with x hx
        simp [not_lt_of_ge hx]
    rw [integral_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [integral_indicator measurableSet_Ioi, hL_eq x hx]

private theorem isLevyTail_and_withDensity_of_pos_density {L f : ℝ → ℝ} {c : ℝ}
    (hf_meas : Measurable fun u ↦ if 0 < u then f u else 0)
    (hf_pos : ∀ u > 0, 0 < f u) (hf_int : ∀ x > 0, IntegrableOn f (Ioi x))
    (hc : 0 < c) (hf_low : ∀ u ∈ Ioc (0 : ℝ) 1, c * u⁻¹ ≤ f u)
    (hL_eq : ∀ x > 0, L x = ∫ u in Ioi x, f u) :
    IsLevyTail L ∧ levyTailMeasure L =
      volume.withDensity (fun u ↦ ENNReal.ofReal (if 0 < u then f u else 0)) := by
  let g : ℝ → ℝ := fun u ↦ if 0 < u then f u else 0
  have hg_int (x : ℝ) (hx : 0 < x) : IntegrableOn g (Ioi x) :=
    IntegrableOn.congr_fun (hf_int x hx)
      (fun u (hu : x < u) ↦ (ite_eq_left (hx.trans hu)).symm) measurableSet_Ioi
  have hL_g (x : ℝ) (hx : 0 < x) : L x = ∫ u in Ioi x, g u := by
    rw [hL_eq x hx]
    exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : x < u) ↦
      (ite_eq_left (hx.trans hu)).symm
  have hL : IsLevyTail L := isLevyTail_of_integral_Ioi hf_meas
    (fun u hu ↦ by rw [ite_eq_left hu]; exact hf_pos u hu)
    hg_int hc (fun u hu ↦ by rw [ite_eq_left hu.1]; exact hf_low u hu) hL_g
  refine ⟨hL, hL.levyTailMeasure_eq_withDensity hf_meas
    (fun x hx ↦ ite_eq_right (not_lt_of_ge hx))
    (fun x hx ↦ by rw [ite_eq_left hx]; exact (hf_pos x hx).le) hg_int hL_g⟩

end LevyTailBijection

/-! ### 2. Cauchy condensation / linear-growth scaling summability -/

section ScalingSummability

private theorem summable_levyTailInv_div_two_mul {L : ℝ → ℝ} (hL : IsLevyTail L) {d : ℝ}
    (hd : 0 < d) (hsum : Summable fun n : ℕ ↦ levyTailInv L (((n : ℝ) + 1) / d)) :
    Summable fun n : ℕ ↦ levyTailInv L (((n : ℝ) + 1) / (2 * d)) := by
  let f : ℕ → ℝ := fun n ↦ levyTailInv L (((n : ℝ) + 1) / (2 * d))
  let g : ℕ → ℝ := fun k ↦ levyTailInv L (((k : ℝ) + 1) / d)
  rw [← summable_nat_add_iff 1]
  have hf_nn (n : ℕ) : 0 ≤ f n := hL.levyTailInv_nonneg _
  have h1 (k : ℕ) : f (2 * k + 1) = g k := by
    dsimp only [f, g]; congr 1; push_cast; field_simp [hd.ne']; ring
  have h2 (k : ℕ) : f (2 * k + 2) ≤ g k := by
    dsimp only [f, g]
    have hpos1 : 0 < ((k : ℝ) + 1) / d := by positivity
    have hle : ((k : ℝ) + 1) / d ≤ (((2 * k + 2 : ℕ) : ℝ) + 1) / (2 * d) := by
      rw [div_le_div_iff₀ hd (by positivity)]; push_cast; linarith
    exact hL.strictAntiOn_levyTailInv.antitoneOn hpos1 (hpos1.trans_le hle) hle
  refine summable_of_sum_range_le (fun n ↦ hf_nn (n + 1)) (c := 2 * ∑' k, g k) fun N ↦ ?_
  have hpair : ∀ m : ℕ, ∑ i ∈ Finset.range (2 * m), f (i + 1) =
      ∑ k ∈ Finset.range m, (f (2 * k + 1) + f (2 * k + 2)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        add_assoc]
  calc ∑ i ∈ Finset.range N, f (i + 1)
      ≤ ∑ i ∈ Finset.range (2 * N), f (i + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun i _ _ ↦ hf_nn (i + 1)
    _ = ∑ k ∈ Finset.range N, (f (2 * k + 1) + f (2 * k + 2)) := hpair N
    _ ≤ ∑ k ∈ Finset.range N, (g k + g k) :=
        Finset.sum_le_sum fun k _ ↦ add_le_add (h1 k).le (h2 k)
    _ = 2 * ∑ k ∈ Finset.range N, g k := by simp_rw [← two_mul, ← Finset.mul_sum]
    _ ≤ 2 * ∑' k, g k :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ hL.levyTailInv_nonneg _) (by norm_num)

/-- If `IsLevyTail L` and `∑ L⁻¹(γ₀ n) < ∞` along some sequence `γ₀` satisfying
`γ₀ n / (n + 1) → 1`, then `∑ L⁻¹(n + 1) < ∞`. -/
theorem IsLevyTail.summable_levyTailInv_nat_of_asymptotic {L : ℝ → ℝ} (hL : IsLevyTail L)
    {γ₀ : ℕ → ℝ} (hγ₀ : Tendsto (fun n : ℕ ↦ γ₀ n / ((n : ℝ) + 1)) atTop (𝓝 1))
    (hsum : Summable fun n : ℕ ↦ levyTailInv L (γ₀ n)) :
    Summable fun n : ℕ ↦ levyTailInv L ((n : ℝ) + 1) := by
  rcases Filter.eventually_atTop.mp
    (hγ₀.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
    with ⟨N₀, hN₀⟩
  have hdouble : Summable fun n : ℕ ↦ levyTailInv L (((n : ℝ) + 1) / (1 / 2 : ℝ)) := by
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ hL.levyTailInv_nonneg _) (fun n ↦ ?_)
      ((summable_nat_add_iff N₀).mpr hsum)
    obtain ⟨hlow, hhigh⟩ := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hpos_den : 0 < ((n + N₀ : ℕ) : ℝ) + 1 := by positivity
    have hγ_pos : 0 < γ₀ (n + N₀) := by have := (lt_div_iff₀ hpos_den).mp hlow; linarith
    have hγ_le : γ₀ (n + N₀) ≤ (((n + N₀ : ℕ) : ℝ) + 1) / (1 / 2 : ℝ) := by
      have := (div_lt_iff₀ hpos_den).mp hhigh; linarith
    exact hL.strictAntiOn_levyTailInv.antitoneOn hγ_pos (hγ_pos.trans_le hγ_le) hγ_le
  simpa only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, div_one] using
    summable_levyTailInv_div_two_mul hL (by norm_num : (0 : ℝ) < 1 / 2) hdouble

/-- If `IsLevyTail L` and `∑ L⁻¹(n + 1) < ∞`, then for every `c > 0` and every sequence `γ` with
`γ n / (n + 1) → 1`, `∑ L⁻¹(γ n / c) < ∞`. -/
theorem IsLevyTail.summable_levyTailInv_div_of_summable_nat {L : ℝ → ℝ} (hL : IsLevyTail L)
    (hsum : Summable fun n : ℕ ↦ levyTailInv L ((n : ℝ) + 1)) {c : ℝ} (hc : 0 < c)
    {γ : ℕ → ℝ} (hγ : Tendsto (fun n : ℕ ↦ γ n / ((n : ℝ) + 1)) atTop (𝓝 1)) :
    Summable fun n : ℕ ↦ levyTailInv L (γ n / c) := by
  have hpow_sum : ∀ m : ℕ, Summable fun n : ℕ ↦ levyTailInv L (((n : ℝ) + 1) / (2 : ℝ) ^ m) := by
    intro m; induction m with
    | zero => simpa using hsum
    | succ m ih =>
      simpa only [pow_succ'] using
        summable_levyTailInv_div_two_mul hL (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) ih
  rcases ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (2 * c)).exists with
    ⟨m, hm⟩
  rcases Filter.eventually_atTop.mp (hγ.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    with ⟨N₀, hN₀⟩
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ hL.levyTailInv_nonneg _) (fun n ↦ ?_)
    ((summable_nat_add_iff N₀).mpr (hpow_sum m))
  have hpos_den : 0 < ((n + N₀ : ℕ) : ℝ) + 1 := by positivity
  have hγ_ge : (((n + N₀ : ℕ) : ℝ) + 1) / 2 ≤ γ (n + N₀) := by
    have := (lt_div_iff₀ hpos_den).mp (hN₀ (n + N₀) (Nat.le_add_left N₀ n)); linarith
  have hpos_rhs : 0 < (((n + N₀ : ℕ) : ℝ) + 1) / (2 : ℝ) ^ m := by positivity
  have hle : (((n + N₀ : ℕ) : ℝ) + 1) / (2 : ℝ) ^ m ≤ γ (n + N₀) / c :=
    calc (((n + N₀ : ℕ) : ℝ) + 1) / (2 : ℝ) ^ m
        ≤ (((n + N₀ : ℕ) : ℝ) + 1) / (2 * c) :=
          div_le_div_of_nonneg_left hpos_den.le (by positivity) hm
      _ = ((((n + N₀ : ℕ) : ℝ) + 1) / 2) / c := by ring
      _ ≤ γ (n + N₀) / c := div_le_div_of_nonneg_right hγ_ge hc.le
  exact hL.strictAntiOn_levyTailInv.antitoneOn hpos_rhs (hpos_rhs.trans_le hle) hle

end ScalingSummability

/-! ### 3. Three canonical parametric Lévy tails -/

/-! #### 3(a). Positive `α`-stable Lévy tail (`0 < α < 1`) -/

section AlphaStable

/-- Positive `α`-stable Lévy tail `x ↦ x⁻ᵃ` for `0 < α < 1` and `x > 0` (`0` elsewhere). -/
def alphaStableLevyTail (α x : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < x then x ^ (-α) else 0

theorem alphaStableLevyTail_def (α x : ℝ) :
    alphaStableLevyTail α x = if 0 < α ∧ α < 1 ∧ 0 < x then x ^ (-α) else 0 := by rfl

/-- Evaluation of `alphaStableLevyTail α x` on `0 < α < 1` and `0 < x`. -/
theorem alphaStableLevyTail_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    alphaStableLevyTail α x = x ^ (-α) := ite_eq_left ⟨hα0, hα1, hx⟩

@[simp, grind =]
theorem alphaStableLevyTail_of_nonpos {α x : ℝ} (hx : x ≤ 0) :
    alphaStableLevyTail α x = 0 := ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2

/-- Integral representation `x⁻ᵃ = ∫_{u > x} α u⁻ᵃ⁻¹ du` for `0 < α < 1` and `x > 0`. -/
theorem alphaStableLevyTail_eq_integral {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    alphaStableLevyTail α x = ∫ u in Ioi x, α * u ^ (-α - 1) := by
  rw [alphaStableLevyTail_of_pos hα0 hα1 hx, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hx, show -α - 1 + 1 = -α by ring]
  field_simp [hα0.ne']

private theorem alphaStable_core {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsLevyTail (alphaStableLevyTail α) ∧
      levyTailMeasure (alphaStableLevyTail α) =
        volume.withDensity (fun u ↦ ENNReal.ofReal (if 0 < u then α * u ^ (-α - 1) else 0)) := by
  refine isLevyTail_and_withDensity_of_pos_density (c := α)
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)
    (fun u hu ↦ by positivity)
    (fun x hx ↦ (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hx).const_mul α)
    hα0 (fun u hu ↦ ?_) (fun x hx ↦ alphaStableLevyTail_eq_integral hα0 hα1 hx)
  have hpow : 1 ≤ u ^ (-α) := by
    rw [Real.rpow_neg hu.1.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hu.1 α)).mpr (Real.rpow_le_one hu.1.le hu.2 hα0.le)
  rw [sub_eq_add_neg, Real.rpow_add hu.1, Real.rpow_neg_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hα0.le hpow) (inv_nonneg.mpr hu.1.le)

/-- For `0 < α < 1`, `alphaStableLevyTail α` is a Lévy tail. -/
theorem isLevyTail_alphaStableLevyTail {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsLevyTail (alphaStableLevyTail α) := (alphaStable_core hα0 hα1).1

/-- Closed-form inverse `L⁻¹(y) = y⁻¹/ᵃ` of `alphaStableLevyTail α` on `(0, ∞)`. -/
theorem levyTailInv_alphaStableLevyTail {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 < y) :
    levyTailInv (alphaStableLevyTail α) y = y ^ (-1 / α) := by
  have hx : 0 < y ^ (-1 / α) := Real.rpow_pos_of_pos hy _
  have hLx : alphaStableLevyTail α (y ^ (-1 / α)) = y := by
    rw [alphaStableLevyTail_of_pos hα0 hα1 hx, ← Real.rpow_mul hy.le,
      show (-1 / α) * -α = 1 by field_simp [hα0.ne'], Real.rpow_one]
  conv_lhs => rw [← hLx]
  exact (isLevyTail_alphaStableLevyTail hα0 hα1).levyTailInv_apply hx

/-- Explicit density representation of `levyTailMeasure (alphaStableLevyTail α)` for `0 < α < 1`. -/
theorem levyTailMeasure_alphaStableLevyTail {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    levyTailMeasure (alphaStableLevyTail α) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (if 0 < u then α * u ^ (-α - 1) else 0)) :=
  (alphaStable_core hα0 hα1).2

/-- Summability of `n ↦ L⁻¹(n + 1) = (n + 1)⁻¹/ᵃ` for `0 < α < 1`. -/
theorem summable_levyTailInv_alphaStableLevyTail {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Summable fun n : ℕ ↦ levyTailInv (alphaStableLevyTail α) ((n : ℝ) + 1) := by
  have hpow : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 / α) :=
    (summable_nat_add_iff 1 (f := fun k : ℕ ↦ (k : ℝ) ^ (-1 / α))).mpr
      (Real.summable_nat_rpow.mpr (by rw [div_lt_iff₀ hα0]; linarith))
  refine hpow.congr fun n ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, levyTailInv_alphaStableLevyTail hα0 hα1 (by positivity)]

end AlphaStable

/-! #### 3(b). Gamma Lévy tail (`0 < θ`) -/

section GammaTail

/-- Gamma Lévy tail `θ ∫_{u > x} u⁻¹ e⁻ᵘ du` for `θ > 0` and `x > 0` (`0` elsewhere). -/
def gammaLevyTail (θ x : ℝ) : ℝ :=
  if 0 < θ ∧ 0 < x then θ * ∫ u in Ioi x, u⁻¹ * Real.exp (-u) else 0

theorem gammaLevyTail_def (θ x : ℝ) :
    gammaLevyTail θ x =
      if 0 < θ ∧ 0 < x then θ * ∫ u in Ioi x, u⁻¹ * Real.exp (-u) else 0 := by rfl

/-- Evaluation of `gammaLevyTail θ x` for `0 < θ` and `0 < x`. -/
theorem gammaLevyTail_of_pos {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    gammaLevyTail θ x = θ * ∫ u in Ioi x, u⁻¹ * Real.exp (-u) := ite_eq_left ⟨hθ, hx⟩

@[simp, grind =]
theorem gammaLevyTail_of_nonpos {θ x : ℝ} (hx : x ≤ 0) : gammaLevyTail θ x = 0 :=
  ite_eq_right fun h ↦ not_lt_of_ge hx h.2

private theorem integrableOn_inv_mul_exp_neg_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ u⁻¹ * Real.exp (-u)) (Ioi x) := by
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) x).const_mul x⁻¹).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : x < u)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hx.trans hu).le) (Real.exp_nonneg _)),
    neg_one_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hx hu.le) (Real.exp_nonneg _)

private theorem gamma_core {θ : ℝ} (hθ : 0 < θ) :
    IsLevyTail (gammaLevyTail θ) ∧
      levyTailMeasure (gammaLevyTail θ) =
        volume.withDensity
          (fun u ↦ ENNReal.ofReal (if 0 < u then θ * (u⁻¹ * Real.exp (-u)) else 0)) := by
  refine isLevyTail_and_withDensity_of_pos_density (c := θ * Real.exp (-1))
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)
    (fun u hu ↦ by positivity)
    (fun x hx ↦ (integrableOn_inv_mul_exp_neg_Ioi hx).const_mul θ)
    (by positivity) (fun u hu ↦ ?_)
    (fun x hx ↦ by rw [gammaLevyTail_of_pos hθ hx, ← integral_const_mul])
  calc θ * Real.exp (-1) * u⁻¹
      = θ * (u⁻¹ * Real.exp (-1)) := by ring
    _ ≤ θ * (u⁻¹ * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.2]))
            (inv_nonneg.mpr hu.1.le)) hθ.le

/-- For `θ > 0`, `gammaLevyTail θ` is a Lévy tail. -/
theorem isLevyTail_gammaLevyTail {θ : ℝ} (hθ : 0 < θ) : IsLevyTail (gammaLevyTail θ) :=
  (gamma_core hθ).1

/-- Explicit density representation of `levyTailMeasure (gammaLevyTail θ)` for `θ > 0`. -/
theorem levyTailMeasure_gammaLevyTail {θ : ℝ} (hθ : 0 < θ) :
    levyTailMeasure (gammaLevyTail θ) =
      volume.withDensity
        (fun u ↦ ENNReal.ofReal (if 0 < u then θ * (u⁻¹ * Real.exp (-u)) else 0)) :=
  (gamma_core hθ).2

/-- Upper bound `gammaLevyTail θ x ≤ θ * (-log x + e⁻¹)` for `0 < θ` and `0 < x ≤ 1`. -/
theorem gammaLevyTail_le_of_le_one {θ x : ℝ} (hθ : 0 < θ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    gammaLevyTail θ x ≤ θ * (-Real.log x + Real.exp (-1)) := by
  rw [gammaLevyTail_of_pos hθ hx0]
  refine mul_le_mul_of_nonneg_left ?_ hθ.le
  have hdisj : Disjoint (Ioc x 1) (Ioi 1) :=
    disjoint_left.mpr fun u hu1 hu2 ↦ not_lt_of_ge hu1.2 hu2
  have hint1 : IntegrableOn (fun u : ℝ ↦ u⁻¹ * Real.exp (-u)) (Ioc x 1) :=
    (integrableOn_inv_mul_exp_neg_Ioi hx0).mono_set fun u hu ↦ hu.1
  have hint2 := integrableOn_inv_mul_exp_neg_Ioi zero_lt_one
  rw [(Ioc_union_Ioi_eq_Ioi hx1).symm, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have h_inv_int : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc x 1) :=
    (continuousOn_inv₀.mono
      fun u (hu : u ∈ Icc x 1) ↦ (hx0.trans_le hu.1).ne').integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hb1 : ∫ u in Ioc x 1, u⁻¹ * Real.exp (-u) ≤ -Real.log x :=
    calc ∫ u in Ioc x 1, u⁻¹ * Real.exp (-u)
        ≤ ∫ u in Ioc x 1, u⁻¹ :=
          setIntegral_mono_on hint1 h_inv_int measurableSet_Ioc fun u hu ↦
            mul_le_of_le_one_right (inv_nonneg.mpr (hx0.trans hu.1).le)
              (Real.exp_le_one_iff.mpr (by linarith [hx0.trans hu.1]))
      _ = -Real.log x := by
          rw [← intervalIntegral.integral_of_le hx1, integral_inv_of_pos hx0 zero_lt_one,
            div_eq_mul_inv, one_mul, Real.log_inv]
  have hb2 : ∫ u in Ioi (1 : ℝ), u⁻¹ * Real.exp (-u) ≤ Real.exp (-1) :=
    calc ∫ u in Ioi (1 : ℝ), u⁻¹ * Real.exp (-u)
        ≤ ∫ u in Ioi (1 : ℝ), Real.exp (-1 * u) :=
          setIntegral_mono_on hint2 (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1)
            measurableSet_Ioi fun u (hu : 1 < u) ↦ by
              rw [neg_one_mul]
              exact mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ hu.le)
      _ = Real.exp (-1) := by
          rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1]
          norm_num
  exact add_le_add hb1 hb2

/-- Exponential upper bound on the inverse gamma Lévy tail: for `0 < θ` and `θ * e⁻¹ ≤ y`,
`L⁻¹(y) ≤ exp(e⁻¹ - y / θ)`. -/
theorem levyTailInv_gammaLevyTail_le_exp {θ y : ℝ} (hθ : 0 < θ) (hy : θ * Real.exp (-1) ≤ y) :
    levyTailInv (gammaLevyTail θ) y ≤ Real.exp (Real.exp (-1) - y / θ) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  let x : ℝ := Real.exp (Real.exp (-1) - y / θ)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_le_one : x ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hdiv : Real.exp (-1) ≤ y / θ := (le_div_iff₀ hθ).mpr (by linarith)
    linarith
  rw [(isLevyTail_gammaLevyTail hθ).levyTailInv_le_iff hy_pos hx_pos]
  calc gammaLevyTail θ x
      ≤ θ * (-Real.log x + Real.exp (-1)) := gammaLevyTail_le_of_le_one hθ hx_pos hx_le_one
    _ = y := by rw [Real.log_exp]; field_simp [hθ.ne']; ring

/-- Exponential lower bound on the inverse gamma Lévy tail: for `0 < θ` and `0 < y`,
`exp(-e * y / θ) < L⁻¹(y)`. -/
theorem exp_lt_levyTailInv_gammaLevyTail {θ y : ℝ} (hθ : 0 < θ) (hy : 0 < y) :
    Real.exp (-Real.exp 1 * y / θ) < levyTailInv (gammaLevyTail θ) y := by
  let x : ℝ := Real.exp (-Real.exp 1 * y / θ)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_lt_one : x < 1 := by
    rw [Real.exp_lt_one_iff, neg_mul, neg_div]
    exact neg_lt_zero.mpr (by positivity)
  rw [(isLevyTail_gammaLevyTail hθ).lt_levyTailInv_iff hy hx_pos, gammaLevyTail_of_pos hθ hx_pos]
  have hint1 : IntegrableOn (fun u : ℝ ↦ u⁻¹ * Real.exp (-u)) (Ioc x 1) :=
    (integrableOn_inv_mul_exp_neg_Ioi hx_pos).mono_set fun u hu ↦ hu.1
  have hint2 := integrableOn_inv_mul_exp_neg_Ioi zero_lt_one
  have hdisj : Disjoint (Ioc x 1) (Ioi 1) :=
    disjoint_left.mpr fun u hu1 hu2 ↦ not_lt_of_ge hu1.2 hu2
  have hpos2 : 0 < ∫ u in Ioi (1 : ℝ), u⁻¹ * Real.exp (-u) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr <|
        ae_of_all _ fun u (hu : 1 < u) ↦ by positivity) hint2]
    have hsupp : Function.support (fun u : ℝ ↦ u⁻¹ * Real.exp (-u)) ∩ Ioi 1 = Ioi 1 :=
      inter_eq_right.mpr fun u (hu : 1 < u) ↦ (by positivity : 0 < u⁻¹ * Real.exp (-u)).ne'
    rw [hsupp, Real.volume_Ioi]
    simp
  have h_inv_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-1) * u⁻¹) (Ioc x 1) :=
    (continuousOn_const.mul (continuousOn_inv₀.mono fun u (hu : u ∈ Icc x 1) ↦
      (hx_pos.trans_le hu.1).ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hlow1 : y / θ ≤ ∫ u in Ioc x 1, u⁻¹ * Real.exp (-u) :=
    calc y / θ
        = Real.exp (-1) * (-Real.log x) := by
            rw [Real.log_exp, Real.exp_neg]; field_simp [(Real.exp_pos 1).ne', hθ.ne']
      _ = ∫ u in Ioc x 1, Real.exp (-1) * u⁻¹ := by
            rw [← intervalIntegral.integral_of_le hx_lt_one.le,
              intervalIntegral.integral_const_mul, integral_inv_of_pos hx_pos zero_lt_one,
              div_eq_mul_inv, one_mul, Real.log_inv]
      _ ≤ ∫ u in Ioc x 1, u⁻¹ * Real.exp (-u) :=
            setIntegral_mono_on h_inv_int hint1 measurableSet_Ioc fun u hu ↦ by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.2]))
                (inv_nonneg.mpr (hx_pos.trans hu.1).le)
  have hsum_gt : y / θ < ∫ u in Ioi x, u⁻¹ * Real.exp (-u) := by
    rw [(Ioc_union_Ioi_eq_Ioi hx_lt_one.le).symm,
      setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    linarith
  rw [mul_comm]
  exact (div_lt_iff₀ hθ).mp hsum_gt

/-- Summability of `n ↦ L⁻¹(n + 1)` for the gamma Lévy tail (`θ > 0`). -/
theorem summable_levyTailInv_gammaLevyTail {θ : ℝ} (hθ : 0 < θ) :
    Summable fun n : ℕ ↦ levyTailInv (gammaLevyTail θ) ((n : ℝ) + 1) := by
  rcases exists_nat_gt (θ * Real.exp (-1)) with ⟨N₀, hN₀⟩
  rw [← summable_nat_add_iff N₀]
  have hgeom : Summable fun n : ℕ ↦
      Real.exp (Real.exp (-1) - (N₀ + 1 : ℝ) / θ) * (Real.exp (-θ⁻¹)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hθ)))).mul_left _
  refine Summable.of_nonneg_of_le
    (fun _ ↦ (isLevyTail_gammaLevyTail hθ).levyTailInv_nonneg _) (fun n ↦ ?_) hgeom
  have hy : θ * Real.exp (-1) ≤ ((n + N₀ : ℕ) : ℝ) + 1 := by push_cast; linarith [hN₀.le]
  refine (levyTailInv_gammaLevyTail_le_exp hθ hy).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; field_simp [hθ.ne']; ring

/-- Benchmark witness confirming that `levyTailInv (gammaLevyTail 20) 1` strictly exceeds `1`. -/
theorem one_lt_levyTailInv_gammaLevyTail_twenty :
    1 < levyTailInv (gammaLevyTail 20) 1 := by
  have h20 : (0 : ℝ) < 20 := by norm_num
  rw [(isLevyTail_gammaLevyTail h20).lt_levyTailInv_iff zero_lt_one zero_lt_one,
    gammaLevyTail_of_pos h20 zero_lt_one]
  have hint_Ioi := integrableOn_inv_mul_exp_neg_Ioi zero_lt_one
  have hint_Ioc : IntegrableOn (fun u : ℝ ↦ u⁻¹ * Real.exp (-u)) (Ioc 1 2) :=
    hint_Ioi.mono_set fun u hu ↦ hu.1
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)⁻¹ * Real.exp (-2)) (Ioc 1 2) :=
    integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hlow_Ioc : (2 : ℝ)⁻¹ * Real.exp (-2) ≤ ∫ u in Ioc (1 : ℝ) 2, u⁻¹ * Real.exp (-u) :=
    calc (2 : ℝ)⁻¹ * Real.exp (-2)
        = ∫ _ in Ioc (1 : ℝ) 2, (2 : ℝ)⁻¹ * Real.exp (-2) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc]; norm_num
      _ ≤ ∫ u in Ioc (1 : ℝ) 2, u⁻¹ * Real.exp (-u) :=
            setIntegral_mono_on hconst_int hint_Ioc measurableSet_Ioc fun u hu ↦
              mul_le_mul (inv_anti₀ (zero_lt_one.trans hu.1) hu.2)
                (Real.exp_le_exp.mpr (by linarith [hu.2])) (Real.exp_nonneg _)
                (inv_nonneg.mpr (zero_lt_one.trans hu.1).le)
  have hmono : ∫ u in Ioc (1 : ℝ) 2, u⁻¹ * Real.exp (-u) ≤
      ∫ u in Ioi (1 : ℝ), u⁻¹ * Real.exp (-u) := by
    refine setIntegral_mono_set hint_Ioi ?_ (Eventually.of_forall fun u (hu : u ∈ Ioc 1 2) ↦ hu.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u); positivity
  have hexp_ge : (3 / 4 : ℝ) ^ 8 ≤ Real.exp (-2) := by
    have h4 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
      simpa [show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num] using Real.add_one_le_exp (-1 / 4 : ℝ)
    calc (3 / 4 : ℝ) ^ 8 ≤ (Real.exp (-1 / 4)) ^ 8 := pow_le_pow_left₀ (by norm_num) h4 8
      _ = Real.exp (-2) := by rw [← Real.exp_nat_mul]; norm_num
  have h10 : 1 < 10 * Real.exp (-2) := by linarith [show (1 : ℝ) < 10 * (3 / 4 : ℝ) ^ 8 by norm_num]
  linarith

end GammaTail

/-! #### 3(c). Generalized Gamma / Pitman–Yor Lévy tail (`0 < α < 1`) -/

section GenGammaTail

/-- Generalized gamma (Pitman–Yor) Lévy tail `(α / Γ(1 - α)) ∫_{u > x} u⁻ᵃ⁻¹ e⁻ᵘ du` for
`0 < α < 1` and `x > 0` (`0` elsewhere). -/
def genGammaLevyTail (α x : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < x then
    (α / Real.Gamma (1 - α)) * ∫ u in Ioi x, u ^ (-α - 1) * Real.exp (-u)
  else 0

theorem genGammaLevyTail_def (α x : ℝ) :
    genGammaLevyTail α x = if 0 < α ∧ α < 1 ∧ 0 < x then
      (α / Real.Gamma (1 - α)) * ∫ u in Ioi x, u ^ (-α - 1) * Real.exp (-u) else 0 := by rfl

/-- Evaluation of `genGammaLevyTail α x` for `0 < α < 1` and `0 < x`. -/
theorem genGammaLevyTail_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    genGammaLevyTail α x =
      (α / Real.Gamma (1 - α)) * ∫ u in Ioi x, u ^ (-α - 1) * Real.exp (-u) :=
  ite_eq_left ⟨hα0, hα1, hx⟩

@[simp, grind =]
theorem genGammaLevyTail_of_nonpos {α x : ℝ} (hx : x ≤ 0) : genGammaLevyTail α x = 0 :=
  ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2

private theorem integrableOn_rpow_mul_exp_neg_Ioi {α x : ℝ} (hα0 : 0 < α) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-α - 1) * Real.exp (-u)) (Ioi x) := by
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hx).mono'
    (ContinuousOn.aestronglyMeasurable
      ((continuousOn_id.rpow_const fun u hu ↦ Or.inl (hx.trans hu).ne').mul
        (Real.continuous_exp.comp continuous_neg).continuousOn) measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : x < u)
  have hu_pos : 0 < u := hx.trans hu
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hu_pos.le _)
    (Real.exp_le_one_iff.mpr (by linarith))

private theorem genGamma_core {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsLevyTail (genGammaLevyTail α) ∧
      levyTailMeasure (genGammaLevyTail α) = volume.withDensity (fun u ↦ ENNReal.ofReal
        (if 0 < u then (α / Real.Gamma (1 - α)) * (u ^ (-α - 1) * Real.exp (-u)) else 0)) := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  let κ : ℝ := α / Real.Gamma (1 - α)
  have hκ : 0 < κ := div_pos hα0 hΓ
  refine isLevyTail_and_withDensity_of_pos_density (c := κ * Real.exp (-1))
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)
    (fun u hu ↦ by positivity)
    (fun x hx ↦ (integrableOn_rpow_mul_exp_neg_Ioi hα0 hx).const_mul κ)
    (by positivity) (fun u hu ↦ ?_)
    (fun x hx ↦ by rw [genGammaLevyTail_of_pos hα0 hα1 hx, ← integral_const_mul])
  have hpow : 1 ≤ u ^ (-α) := by
    rw [Real.rpow_neg hu.1.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hu.1 α)).mpr (Real.rpow_le_one hu.1.le hu.2 hα0.le)
  have hsplit : u ^ (-α - 1) = u ^ (-α) * u⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hu.1, Real.rpow_neg_one]
  rw [hsplit]
  calc κ * Real.exp (-1) * u⁻¹
      = κ * ((1 * u⁻¹) * Real.exp (-1)) := by ring
    _ ≤ κ * ((u ^ (-α) * u⁻¹) * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hu.1.le))
            (Real.exp_le_exp.mpr (by linarith [hu.2])) (Real.exp_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hu.1.le _) (inv_nonneg.mpr hu.1.le))) hκ.le

/-- For `0 < α < 1`, `genGammaLevyTail α` is a Lévy tail. -/
theorem isLevyTail_genGammaLevyTail {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsLevyTail (genGammaLevyTail α) := (genGamma_core hα0 hα1).1

/-- Explicit density representation of `levyTailMeasure (genGammaLevyTail α)` for `0 < α < 1`. -/
theorem levyTailMeasure_genGammaLevyTail {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    levyTailMeasure (genGammaLevyTail α) = volume.withDensity (fun u ↦ ENNReal.ofReal
      (if 0 < u then (α / Real.Gamma (1 - α)) * (u ^ (-α - 1) * Real.exp (-u)) else 0)) :=
  (genGamma_core hα0 hα1).2

/-- Power-law upper bound `genGammaLevyTail α x ≤ (1 / Γ(1 - α)) * x⁻ᵃ` on `(0, ∞)`. -/
theorem genGammaLevyTail_le_rpow {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    genGammaLevyTail α x ≤ (1 / Real.Gamma (1 - α)) * x ^ (-α) := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  rw [genGammaLevyTail_of_pos hα0 hα1 hx]
  calc (α / Real.Gamma (1 - α)) * ∫ u in Ioi x, u ^ (-α - 1) * Real.exp (-u)
      ≤ (α / Real.Gamma (1 - α)) * ∫ u in Ioi x, u ^ (-α - 1) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on (integrableOn_rpow_mul_exp_neg_Ioi hα0 hx)
            (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hx) measurableSet_Ioi
            fun u (hu : x < u) ↦ mul_le_of_le_one_right (Real.rpow_nonneg (hx.trans hu).le _)
              (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)
    _ = (1 / Real.Gamma (1 - α)) * x ^ (-α) := by
        rw [integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hx,
          show -α - 1 + 1 = -α by ring]
        field_simp [hα0.ne', hΓ.ne']

/-- Upper bound `L⁻¹(y) ≤ (Γ(1 - α) * y)⁻¹/ᵃ` on the inverse generalized gamma Lévy tail. -/
theorem levyTailInv_genGammaLevyTail_le {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 < y) :
    levyTailInv (genGammaLevyTail α) y ≤ (Real.Gamma (1 - α) * y) ^ (-1 / α) := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓy : 0 < Real.Gamma (1 - α) * y := mul_pos hΓ hy
  let x : ℝ := (Real.Gamma (1 - α) * y) ^ (-1 / α)
  have hx : 0 < x := Real.rpow_pos_of_pos hΓy _
  rw [(isLevyTail_genGammaLevyTail hα0 hα1).levyTailInv_le_iff hy hx]
  calc genGammaLevyTail α x
      ≤ (1 / Real.Gamma (1 - α)) * x ^ (-α) := genGammaLevyTail_le_rpow hα0 hα1 hx
    _ = y := by
        rw [← Real.rpow_mul hΓy.le, show (-1 / α) * -α = 1 by field_simp [hα0.ne'], Real.rpow_one]
        field_simp [hΓ.ne']

/-- Summability of `n ↦ L⁻¹(n + 1)` for the generalized gamma Lévy tail (`0 < α < 1`). -/
theorem summable_levyTailInv_genGammaLevyTail {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Summable fun n : ℕ ↦ levyTailInv (genGammaLevyTail α) ((n : ℝ) + 1) := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hdom : Summable fun n : ℕ ↦
      Real.Gamma (1 - α) ^ (-1 / α) * (((n + 1 : ℕ) : ℝ) ^ (-1 / α)) :=
    ((summable_nat_add_iff 1 (f := fun k : ℕ ↦ (k : ℝ) ^ (-1 / α))).mpr
      (Real.summable_nat_rpow.mpr (by rw [div_lt_iff₀ hα0]; linarith))).mul_left _
  refine Summable.of_nonneg_of_le
    (fun _ ↦ (isLevyTail_genGammaLevyTail hα0 hα1).levyTailInv_nonneg _) (fun n ↦ ?_) hdom
  refine (levyTailInv_genGammaLevyTail_le hα0 hα1 (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hΓ.le (by positivity), Nat.cast_add, Nat.cast_one]

/-- **Exact `lintegral` Laplace exponent** of the generalized gamma Lévy measure: for `0 < α < 1`
and `lam ≥ 0`,
`∫⁻ u, ENNReal.ofReal (1 - exp (-lam * u)) d(levyTailMeasure (genGammaLevyTail α)) =
ENNReal.ofReal ((1 + lam) ^ α - 1)`. -/
theorem lintegral_one_sub_exp_genGammaLevyTail {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 ≤ lam) :
    ∫⁻ u, ENNReal.ofReal (1 - Real.exp (-lam * u)) ∂levyTailMeasure (genGammaLevyTail α) =
      ENNReal.ofReal ((1 + lam) ^ α - 1) := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  let κ : ℝ := α / Real.Gamma (1 - α)
  have hκ : 0 < κ := div_pos hα0 hΓ
  let g : ℝ → ℝ := fun u ↦ if 0 < u then κ * (u ^ (-α - 1) * Real.exp (-u)) else 0
  have hg_meas : Measurable g := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hg_nn (u : ℝ) : 0 ≤ g u := by dsimp [g]; split_ifs <;> positivity
  rw [levyTailMeasure_genGammaLevyTail hα0 hα1,
    lintegral_withDensity_eq_lintegral_mul _ hg_meas.ennreal_ofReal (by fun_prop)]
  simp only [Pi.mul_apply]
  have hsplit_univ : ∫⁻ u : ℝ, ENNReal.ofReal (g u) * ENNReal.ofReal (1 - Real.exp (-lam * u)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * u)) * g u) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u ↦ ?_
    rcases le_or_gt u 0 with hu | hu
    · simp [g, not_lt_of_ge hu]
    · have hsub_nn : 0 ≤ 1 - Real.exp (-lam * u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le]))
      rw [indicator_of_mem (mem_Ioi.mpr hu), mul_comm (ENNReal.ofReal (g u)),
        ENNReal.ofReal_mul hsub_nn]
  rw [hsplit_univ]
  have hftc {u : ℝ} (hu : 0 < u) :
      ∫⁻ t in Ioo (0 : ℝ) lam, ENNReal.ofReal (u * Real.exp (-t * u)) =
        ENNReal.ofReal (1 - Real.exp (-lam * u)) := by
    have hderiv (t : ℝ) :
        HasDerivAt (fun v : ℝ ↦ -Real.exp (-v * u)) (u * Real.exp (-t * u)) t := by
      have h1 : HasDerivAt (fun v : ℝ ↦ -v * u) (-u) t := by
        simpa using ((hasDerivAt_id t).neg).mul_const u
      convert h1.exp.neg using 1; ring
    have hcont : Continuous fun t : ℝ ↦ u * Real.exp (-t * u) := by fun_prop
    have hint : ∫ t in (0 : ℝ)..lam, u * Real.exp (-t * u) = 1 - Real.exp (-lam * u) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hcont.intervalIntegrable _ _)]
      simp [sub_eq_add_neg, add_comm]
    rw [← hint, intervalIntegral.integral_of_le hlam, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
        (ae_of_all _ fun _ ↦ mul_nonneg hu.le (Real.exp_nonneg _))]
  let F : ℝ → ℝ → ℝ≥0∞ := fun u t ↦ ENNReal.ofReal (u * g u * Real.exp (-t * u))
  have hpm : Measurable (uncurry F) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_fst.mul (hg_meas.comp measurable_fst)).mul
        (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst))))
  have htonelli : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * u)) * g u) =
      ∫⁻ t in Ioo (0 : ℝ) lam, ∫⁻ u in Ioi (0 : ℝ), F u t := by
    rw [← lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict (Ioo (0 : ℝ) lam)) hpm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hmul (t : ℝ) : F u t = ENNReal.ofReal (g u) * ENNReal.ofReal (u * Real.exp (-t * u)) := by
      dsimp only [F]; rw [← ENNReal.ofReal_mul (hg_nn u)]; congr 1; ring
    simp_rw [hmul]
    rw [lintegral_const_mul _ (by fun_prop), hftc hu, ← ENNReal.ofReal_mul (hg_nn u), mul_comm]
  rw [htonelli]
  have hinner (t : ℝ) (ht : 0 < t) :
      ∫⁻ u in Ioi (0 : ℝ), F u t = ENNReal.ofReal (α * (1 + t) ^ (α - 1)) := by
    have hrate : 0 < 1 + t := by linarith
    have hform (u : ℝ) (hu : 0 < u) :
        u * g u * Real.exp (-t * u) = κ * (u ^ ((1 - α) - 1) * Real.exp (-((1 + t) * u))) := by
      dsimp only [g]; rw [ite_eq_left hu]
      have hpow : u * u ^ (-α - 1) = u ^ ((1 - α) - 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu]; congr 1; ring
      have hexp : Real.exp (-u) * Real.exp (-t * u) = Real.exp (-((1 + t) * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc u * (κ * (u ^ (-α - 1) * Real.exp (-u))) * Real.exp (-t * u)
          = κ * ((u * u ^ (-α - 1)) * (Real.exp (-u) * Real.exp (-t * u))) := by ring
        _ = κ * (u ^ ((1 - α) - 1) * Real.exp (-((1 + t) * u))) := by rw [hpow, hexp]
    have hint : IntegrableOn
        (fun u : ℝ ↦ κ * (u ^ ((1 - α) - 1) * Real.exp (-((1 + t) * u)))) (Ioi 0) :=
      (IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
          (s := (1 - α) - 1) (b := 1 + t) (by linarith) one_pos hrate)
        (fun u _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi).const_mul κ
    have hval : ∫ u in Ioi (0 : ℝ), κ * (u ^ ((1 - α) - 1) * Real.exp (-((1 + t) * u))) =
        α * (1 + t) ^ (α - 1) := by
      rw [integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1 - α) hrate,
        one_div, Real.inv_rpow hrate.le, ← Real.rpow_neg hrate.le, show -(1 - α) = α - 1 by ring]
      dsimp only [κ]; field_simp [hΓ.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ congrArg ENNReal.ofReal (hform u hu),
      ← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun u hu ↦
          mul_nonneg hκ.le (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _))), hval]
  rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hinner t ht.1]
  have hcont : ContinuousOn (fun t : ℝ ↦ α * (1 + t) ^ (α - 1)) (Icc 0 lam) :=
    continuousOn_const.mul
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun t (ht : t ∈ Icc 0 lam) ↦
        Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1]))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) lam,
      HasDerivAt (fun v : ℝ ↦ (1 + v) ^ α) (α * (1 + t) ^ (α - 1)) t := by
    intro t ht; rw [uIcc_of_le hlam] at ht
    have h1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 t := (hasDerivAt_id t).const_add 1
    convert h1.rpow_const (p := α) (Or.inl (by linarith [ht.1] : 1 + t ≠ 0)) using 1
    ring
  have hint_outer : ∫ t in (0 : ℝ)..lam, α * (1 + t) ^ (α - 1) = (1 + lam) ^ α - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc hlam)]; simp
  rw [← hint_outer, intervalIntegral.integral_of_le hlam, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun t ht ↦
        mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [ht.1]) _))]

/-- **Exact Bochner Laplace exponent** of the generalized gamma Lévy measure: for `0 < α < 1` and
`lam ≥ 0`,
`∫ u, (1 - exp (-lam * u)) d(levyTailMeasure (genGammaLevyTail α)) = (1 + lam) ^ α - 1`. -/
theorem integral_one_sub_exp_genGammaLevyTail {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 ≤ lam) :
    ∫ u, (1 - Real.exp (-lam * u)) ∂levyTailMeasure (genGammaLevyTail α) =
      (1 + lam) ^ α - 1 := by
  let μ := levyTailMeasure (genGammaLevyTail α)
  have hnn : 0 ≤ᵐ[μ] fun u : ℝ ↦ 1 - Real.exp (-lam * u) := by
    have hcompl : μ (Ioi (0 : ℝ))ᶜ = 0 := by
      rw [compl_Ioi]; exact (isLevyTail_genGammaLevyTail hα0 hα1).levyTailMeasure_Iic_zero
    filter_upwards [mem_ae_iff.mpr hcompl] with u (hu : 0 < u)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le]))
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop),
    lintegral_one_sub_exp_genGammaLevyTail hα0 hα1 hlam,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.one_le_rpow (by linarith) hα0.le))]

private theorem hasDerivAt_genGammaLevyTail {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    HasDerivAt (genGammaLevyTail α)
      (-((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x)))) x := by
  let h : ℝ → ℝ := fun u ↦ if 0 < u then u ^ (-α - 1) * Real.exp (-u) else 0
  let a : ℝ := x / 2
  have ha : 0 < a := half_pos hx
  have hax : a < x := half_lt_self hx
  have hmeas_h : Measurable h := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hcontAt_x : ContinuousAt h x := by
    have hcont_pos : ContinuousOn (fun u : ℝ ↦ u ^ (-α - 1) * Real.exp (-u)) (Ioi 0) :=
      (continuousOn_id.rpow_const fun u (hu : 0 < u) ↦ Or.inl hu.ne').mul
        (Real.continuous_exp.comp continuous_neg).continuousOn
    refine (hcont_pos.continuousAt (Ioi_mem_nhds hx)).congr ?_
    filter_upwards [Ioi_mem_nhds hx] with u hu; exact (ite_eq_left hu).symm
  have hint_a_h : IntegrableOn h (Ioi a) :=
    IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_Ioi hα0 ha)
      (fun u (hu : a < u) ↦ (ite_eq_left (ha.trans hu)).symm) measurableSet_Ioi
  have hint_ax : IntervalIntegrable h volume a x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).mpr (hint_a_h.mono_set fun _ hu ↦ hu.1)
  have hftc : HasDerivAt (fun z : ℝ ↦ ∫ u in a..z, h u) (x ^ (-α - 1) * Real.exp (-x)) x := by
    simpa only [h, ite_eq_left hx] using
      intervalIntegral.integral_hasDerivAt_right hint_ax
        hmeas_h.stronglyMeasurable.stronglyMeasurableAtFilter hcontAt_x
  have hsub_deriv :
      HasDerivAt (fun z : ℝ ↦ (α / Real.Gamma (1 - α)) * ((∫ u in Ioi a, h u) - ∫ u in a..z, h u))
        (-((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x)))) x := by
    convert ((hasDerivAt_const x (∫ u in Ioi a, h u)).sub hftc).const_mul (α / Real.Gamma (1 - α))
      using 1
    ring
  refine hsub_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hax] with z (hz : a < z)
  have hz_pos : 0 < z := ha.trans hz
  have hdisj : Disjoint (Ioc a z) (Ioi z) :=
    disjoint_left.mpr fun u hu1 hu2 ↦ not_lt_of_ge hu1.2 hu2
  have heq_z : ∫ u in Ioi z, u ^ (-α - 1) * Real.exp (-u) = ∫ u in Ioi z, h u :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : z < u) ↦
      (ite_eq_left (hz_pos.trans hu)).symm
  rw [genGammaLevyTail_of_pos hα0 hα1 hz_pos, heq_z, intervalIntegral.integral_of_le hz.le]
  congr 1
  rw [(Ioc_union_Ioi_eq_Ioi hz.le).symm,
    setIntegral_union hdisj measurableSet_Ioi (hint_a_h.mono_set fun _ hu ↦ hu.1)
      (hint_a_h.mono_set fun _ (hu : z < _) ↦ hz.trans hu)]
  ring

private theorem hasDerivAt_log_levyTailInv_genGammaLevyTail {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hy : 0 < y) :
    HasDerivAt (fun z : ℝ ↦ Real.log (levyTailInv (genGammaLevyTail α) z))
      (-(Real.Gamma (1 - α) / α) *
        (levyTailInv (genGammaLevyTail α) y ^ α *
          Real.exp (levyTailInv (genGammaLevyTail α) y))) y := by
  have hL := isLevyTail_genGammaLevyTail hα0 hα1
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  let x : ℝ := levyTailInv (genGammaLevyTail α) y
  have hx : 0 < x := hL.levyTailInv_pos hy
  have hinv_deriv : HasDerivAt (levyTailInv (genGammaLevyTail α))
      (-((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))))⁻¹ y :=
    HasDerivAt.of_local_left_inverse
      (hL.continuousOn_levyTailInv.continuousAt (Ioi_mem_nhds hy))
      (hasDerivAt_genGammaLevyTail hα0 hα1 hx)
      (neg_ne_zero.mpr (by positivity))
      (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun _ hz ↦ hL.apply_levyTailInv hz)
  convert hinv_deriv.log hx.ne' using 1
  change -(Real.Gamma (1 - α) / α) * (x ^ α * Real.exp x) =
    (-((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))))⁻¹ / x
  have hxpow : x * x ^ (-α - 1) = (x ^ α)⁻¹ := by
    conv_lhs => arg 1; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx, show 1 + (-α - 1) = -α by ring, Real.rpow_neg hx.le]
  symm
  calc (-((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))))⁻¹ / x
      = -((α / Real.Gamma (1 - α)) * ((x * x ^ (-α - 1)) * Real.exp (-x)))⁻¹ := by
          field_simp [hx.ne']
    _ = -(Real.Gamma (1 - α) / α) * (x ^ α * Real.exp x) := by
          rw [hxpow, Real.exp_neg]
          field_simp [hα0.ne', hΓ.ne', (Real.rpow_pos_of_pos hx α).ne', (Real.exp_pos x).ne']

/-- **Strict log-convexity shift ratio inequality** for the generalized gamma Lévy tail inverse:
for `0 < α < 1`, `0 < c`, and `0 < y₁ < y₂`,
`L⁻¹(c + y₁) / L⁻¹(c + y₂) < L⁻¹(y₁) / L⁻¹(y₂)`. -/
theorem levyTailInv_genGammaLevyTail_add_div_lt {α c y₁ y₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hy₁ : 0 < y₁) (hy : y₁ < y₂) :
    levyTailInv (genGammaLevyTail α) (c + y₁) / levyTailInv (genGammaLevyTail α) (c + y₂) <
      levyTailInv (genGammaLevyTail α) y₁ / levyTailInv (genGammaLevyTail α) y₂ := by
  have hL := isLevyTail_genGammaLevyTail hα0 hα1
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  let g := levyTailInv (genGammaLevyTail α)
  let h : ℝ := y₂ - y₁
  have hh : 0 < h := sub_pos.mpr hy
  let φ : ℝ → ℝ := fun z ↦ Real.log (g z)
  let ψ : ℝ → ℝ := fun t ↦ φ (t + h) - φ t
  let φ' : ℝ → ℝ := fun z ↦ -(Real.Gamma (1 - α) / α) * (g z ^ α * Real.exp (g z))
  have hφ_cont : ContinuousOn φ (Ioi 0) :=
    ContinuousOn.log hL.continuousOn_levyTailInv fun z hz ↦ (hL.levyTailInv_pos hz).ne'
  have hψ_cont : ContinuousOn ψ (Icc y₁ (c + y₁)) :=
    (hφ_cont.comp (continuous_id.add continuous_const).continuousOn
      fun t ht ↦ show 0 < t + h by linarith [ht.1]).sub
      (hφ_cont.mono fun t ht ↦ hy₁.trans_le ht.1)
  have hψ_mono : StrictMonoOn ψ (Icc y₁ (c + y₁)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc y₁ (c + y₁)) hψ_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := hy₁.trans ht.1
    have hth_pos : 0 < t + h := add_pos ht_pos hh
    have hshift : HasDerivAt (fun z : ℝ ↦ φ (z + h)) (φ' (t + h)) t := by
      have hid_add : HasDerivAt (fun z : ℝ ↦ z + h) 1 t := by
        simpa using (hasDerivAt_id t).add_const h
      have hcomp := (hasDerivAt_log_levyTailInv_genGammaLevyTail hα0 hα1 hth_pos).comp t hid_add
      simpa only [Function.comp_def, mul_one] using hcomp
    have hderiv_ψ : HasDerivAt ψ (φ' (t + h) - φ' t) t :=
      hshift.sub (hasDerivAt_log_levyTailInv_genGammaLevyTail hα0 hα1 ht_pos)
    rw [hderiv_ψ.deriv]
    have hg_lt : g (t + h) < g t :=
      hL.strictAntiOn_levyTailInv ht_pos hth_pos (lt_add_of_pos_right t hh)
    have hg_pos1 : 0 < g (t + h) := hL.levyTailInv_pos hth_pos
    have hprod_lt : g (t + h) ^ α * Real.exp (g (t + h)) < g t ^ α * Real.exp (g t) :=
      mul_lt_mul'' (Real.rpow_lt_rpow hg_pos1.le hg_lt hα0) (Real.exp_lt_exp.mpr hg_lt)
        (Real.rpow_nonneg hg_pos1.le α) (Real.exp_nonneg _)
    exact sub_pos.mpr (mul_lt_mul_of_neg_left hprod_lt (neg_lt_zero.mpr (div_pos hΓ hα0)))
  have hlt_ψ : ψ y₁ < ψ (c + y₁) :=
    hψ_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hy₂_pos : 0 < y₂ := hy₁.trans hy
  have hcy₁_pos : 0 < c + y₁ := by linarith
  have hcy₂_pos : 0 < c + y₂ := by linarith
  have hlog_lt : Real.log (g (c + y₁) / g (c + y₂)) < Real.log (g y₁ / g y₂) := by
    rw [Real.log_div (hL.levyTailInv_pos hcy₁_pos).ne' (hL.levyTailInv_pos hcy₂_pos).ne',
      Real.log_div (hL.levyTailInv_pos hy₁).ne' (hL.levyTailInv_pos hy₂_pos).ne']
    dsimp only [ψ, φ, h] at hlt_ψ
    rw [show y₁ + (y₂ - y₁) = y₂ by ring, show c + y₁ + (y₂ - y₁) = c + y₂ by ring] at hlt_ψ
    linarith
  exact (Real.log_lt_log_iff
    (div_pos (hL.levyTailInv_pos hcy₁_pos) (hL.levyTailInv_pos hcy₂_pos))
    (div_pos (hL.levyTailInv_pos hy₁) (hL.levyTailInv_pos hy₂_pos))).mp hlog_lt

end GenGammaTail

end PaperLib.ProbabilityTheory
