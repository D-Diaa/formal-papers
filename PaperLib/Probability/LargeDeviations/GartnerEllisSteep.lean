module

public import PaperLib.Probability.LargeDeviations.GartnerEllis
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Moments.Tilted

/-!
# The Steep One-Dimensional Gärtner–Ellis Theorem on Open Convex Domains

Restricted Legendre–Fenchel rate functional `gartnerEllisRateOn D Λ` of a limiting scaled
cumulant-generating function `Λ : ℝ → ℝ` on an effective domain `D : Set ℝ`, its lower
semicontinuity, convexity, linear coercivity and unconditional goodness whenever `D` is open and
`0 ∈ D`, and derivative-attainment identity; the steep one-dimensional Gärtner–Ellis theorem
(`hasWeakLDP_of_tendsto_cgfOn`, `isExponentiallyTight_of_tendsto_cgfOn`,
`hasLDP_of_tendsto_cgfOn`) on an open convex set `D` containing `0`; explicit rate evaluation
(`gartnerEllisRateOn_neg_log`) for `-r * log (1 - t / b)` on `Iio b`; and explicit non-entire LDP
examples for scaled Gamma measures (`hasLDP_gammaMeasure_scaled`) and empirical means of i.i.d.
exponential variables (`hasLDP_empiricalMean_expMeasure`).

## Main declarations

- `ProbabilityTheory.gartnerEllisRateOn`, `ProbabilityTheory.gartnerEllisRateOn_def`,
  `ProbabilityTheory.le_gartnerEllisRateOn`, `ProbabilityTheory.gartnerEllisRateOn_le_iff`,
  `ProbabilityTheory.gartnerEllisRateOn_univ`,
  `ProbabilityTheory.lowerSemicontinuous_gartnerEllisRateOn`,
  `ProbabilityTheory.gartnerEllisRateOn_combo_le`,
  `ProbabilityTheory.convexOn_gartnerEllisRateOn`,
  `ProbabilityTheory.exists_linear_le_gartnerEllisRateOn`,
  `ProbabilityTheory.isGoodRateFunction_gartnerEllisRateOn`,
  `ProbabilityTheory.gartnerEllisRateOn_deriv_eq`,
  `ProbabilityTheory.gartnerEllisRateOn_deriv_zero_eq_zero`.
- `ProbabilityTheory.eq_zero_of_tendsto_cgfOn`, `ProbabilityTheory.convexOn_of_tendsto_cgfOn`,
  `ProbabilityTheory.isExponentiallyTight_of_tendsto_cgfOn`,
  `ProbabilityTheory.hasWeakLDP_of_tendsto_cgfOn`, `ProbabilityTheory.hasLDP_of_tendsto_cgfOn`.
- `ProbabilityTheory.gartnerEllisRateOn_neg_log`, `ProbabilityTheory.hasLDP_gammaMeasure_scaled`,
  `ProbabilityTheory.hasLDP_empiricalMean_expMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Restricted Legendre–Fenchel Rate Function and Structural Properties -/

section RateFunction

/-- Restricted one-dimensional Legendre–Fenchel rate function
`Λ_D^*(x) = sup_{t ∈ D} (t x - Λ(t))` in `ℝ≥0∞`. -/
def gartnerEllisRateOn (D : Set ℝ) (Λ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  sSup ((fun t : ℝ ↦ ENNReal.ofReal (t * x - Λ t)) '' D)

/-- Definitional expansion of `gartnerEllisRateOn`. -/
theorem gartnerEllisRateOn_def (D : Set ℝ) (Λ : ℝ → ℝ) (x : ℝ) :
    gartnerEllisRateOn D Λ x = sSup ((fun t : ℝ ↦ ENNReal.ofReal (t * x - Λ t)) '' D) := by rfl

/-- Pointwise Legendre–Fenchel lower bound for `gartnerEllisRateOn` at `t ∈ D`. -/
theorem le_gartnerEllisRateOn (Λ : ℝ → ℝ) {D : Set ℝ} {t : ℝ} (ht : t ∈ D) (x : ℝ) :
    ENNReal.ofReal (t * x - Λ t) ≤ gartnerEllisRateOn D Λ x :=
  le_sSup ⟨t, ht, rfl⟩

/-- Characterization of upper bounds on `gartnerEllisRateOn D Λ x`. -/
theorem gartnerEllisRateOn_le_iff {D : Set ℝ} {Λ : ℝ → ℝ} {x : ℝ} {α : ℝ≥0∞} :
    gartnerEllisRateOn D Λ x ≤ α ↔ ∀ t ∈ D, ENNReal.ofReal (t * x - Λ t) ≤ α := by
  rw [gartnerEllisRateOn_def, sSup_le_iff]
  exact ⟨fun h t ht ↦ h (ENNReal.ofReal (t * x - Λ t)) ⟨t, ht, rfl⟩,
    fun h _ ⟨t, ht, hteq⟩ ↦ hteq ▸ h t ht⟩

/-- On `D = univ`, `gartnerEllisRateOn univ Λ` coincides with `gartnerEllisRate Λ`. -/
theorem gartnerEllisRateOn_univ (Λ : ℝ → ℝ) :
    gartnerEllisRateOn univ Λ = gartnerEllisRate Λ := by
  ext x; rw [gartnerEllisRateOn_def, gartnerEllisRate_def]

/-- `gartnerEllisRateOn D Λ` is lower semicontinuous on `ℝ` for every `D : Set ℝ` and `Λ`. -/
theorem lowerSemicontinuous_gartnerEllisRateOn (D : Set ℝ) (Λ : ℝ → ℝ) :
    LowerSemicontinuous (gartnerEllisRateOn D Λ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro α
  have h_eq : (gartnerEllisRateOn D Λ ⁻¹' Iic α) =
      ⋂ t ∈ D, (fun x : ℝ ↦ ENNReal.ofReal (t * x - Λ t)) ⁻¹' Iic α := by
    ext x; simp [gartnerEllisRateOn_le_iff]
  rw [h_eq]
  exact isClosed_biInter fun t _ ↦ isClosed_Iic.preimage
    (ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub continuous_const))

/-- Convexity inequality for `gartnerEllisRateOn D Λ` in `ℝ≥0∞` for `a + b = 1` in `ℝ≥0`. -/
theorem gartnerEllisRateOn_combo_le (D : Set ℝ) (Λ : ℝ → ℝ) {x y : ℝ} {a b : ℝ≥0}
    (hab : a + b = 1) :
    gartnerEllisRateOn D Λ ((a : ℝ) * x + (b : ℝ) * y) ≤
      (a : ℝ≥0∞) * gartnerEllisRateOn D Λ x + (b : ℝ≥0∞) * gartnerEllisRateOn D Λ y := by
  rw [gartnerEllisRateOn_le_iff]; intro t ht
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hsplit : t * ((a : ℝ) * x + (b : ℝ) * y) - Λ t =
      (a : ℝ) * (t * x - Λ t) + (b : ℝ) * (t * y - Λ t) := by
    linear_combination Λ t * habR
  calc ENNReal.ofReal (t * ((a : ℝ) * x + (b : ℝ) * y) - Λ t)
    _ ≤ ENNReal.ofReal ((a : ℝ) * (t * x - Λ t)) + ENNReal.ofReal ((b : ℝ) * (t * y - Λ t)) :=
        hsplit ▸ ENNReal.ofReal_add_le
    _ = (a : ℝ≥0∞) * ENNReal.ofReal (t * x - Λ t) +
          (b : ℝ≥0∞) * ENNReal.ofReal (t * y - Λ t) := by
        rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    _ ≤ (a : ℝ≥0∞) * gartnerEllisRateOn D Λ x + (b : ℝ≥0∞) * gartnerEllisRateOn D Λ y := by
        gcongr <;> exact le_gartnerEllisRateOn Λ ht _

/-- `gartnerEllisRateOn D Λ` is convex on `ℝ` (`ConvexOn ℝ≥0 univ`). -/
theorem convexOn_gartnerEllisRateOn (D : Set ℝ) (Λ : ℝ → ℝ) :
    ConvexOn ℝ≥0 univ (gartnerEllisRateOn D Λ) :=
  ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ by
    rw [NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    exact gartnerEllisRateOn_combo_le D Λ hab⟩

/-- Linear coercivity of `gartnerEllisRateOn D Λ` whenever `D` is open and `0 ∈ D`. -/
theorem exists_linear_le_gartnerEllisRateOn {D : Set ℝ} (hD : IsOpen D) (h0 : (0 : ℝ) ∈ D)
    (Λ : ℝ → ℝ) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 ≤ b ∧
      ∀ x : ℝ, ENNReal.ofReal (δ * |x| - b) ≤ gartnerEllisRateOn D Λ x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds h0)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hmem_pos : δ ∈ D := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]; exact half_lt_self hr)
  have hmem_neg : -δ ∈ D := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ]; exact half_lt_self hr)
  let b : ℝ := max (max (Λ δ) (Λ (-δ))) 0
  refine ⟨δ, b, hδ, le_max_right _ _, fun x ↦ ?_⟩
  rcases le_total 0 x with hx | hx
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_gartnerEllisRateOn Λ hmem_pos x)
    rw [abs_of_nonneg hx]
    linarith [(le_max_left _ _).trans (le_max_left _ _ : max (Λ δ) (Λ (-δ)) ≤ b)]
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_gartnerEllisRateOn Λ hmem_neg x)
    rw [abs_of_nonpos hx]
    have hle : max (Λ δ) (Λ (-δ)) ≤ b := le_max_left _ _
    linarith [(le_max_right _ _).trans hle]

/-- `gartnerEllisRateOn D Λ` is unconditionally a good rate function on `ℝ` whenever `D` is open
and `0 ∈ D`. -/
theorem isGoodRateFunction_gartnerEllisRateOn {D : Set ℝ} (hD : IsOpen D) (h0 : (0 : ℝ) ∈ D)
    (Λ : ℝ → ℝ) :
    IsGoodRateFunction (gartnerEllisRateOn D Λ) := by
  obtain ⟨δ, b, hδ, _, hcoerc⟩ := exists_linear_le_gartnerEllisRateOn hD h0 Λ
  refine ⟨lowerSemicontinuous_gartnerEllisRateOn D Λ, fun α hα ↦ ?_⟩
  lift α to ℝ≥0 using hα
  let R : ℝ := ((α : ℝ) + b) / δ
  refine (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    ((lowerSemicontinuous_gartnerEllisRateOn D Λ).isClosed_preimage _) fun x hx ↦ abs_le.mp ?_
  have hle : ENNReal.ofReal (δ * |x| - b) ≤ ENNReal.ofReal (α : ℝ) := by
    simpa [ENNReal.ofReal_coe_nnreal] using (hcoerc x).trans hx
  have hreal : δ * |x| - b ≤ (α : ℝ) := (le_total (δ * |x| - b) 0).elim (·.trans α.coe_nonneg)
    fun _ ↦ (ENNReal.ofReal_le_ofReal_iff α.coe_nonneg).mp hle
  exact (le_div_iff₀' hδ).mpr (by linarith)

private lemma mul_sub_le_of_convexOn_hasDerivAtOn {D : Set ℝ} {Λ : ℝ → ℝ}
    (hΛ : ConvexOn ℝ D Λ) {t x : ℝ} (ht : t ∈ D) (hderiv : HasDerivAt Λ x t)
    {s : ℝ} (hs : s ∈ D) :
    s * x - Λ s ≤ t * x - Λ t := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hslope := hΛ.slope_le_of_hasDerivAt hs ht hst hderiv
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hslope; linarith
  · exact le_rfl
  · have hslope := hΛ.le_slope_of_hasDerivAt ht hs hts hderiv
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hts)] at hslope; linarith

/-- For `Λ` convex on `D`, at any point `x = Λ'(t)` with `t ∈ D`, `gartnerEllisRateOn D Λ x`
attains its supremum at `t`. -/
theorem gartnerEllisRateOn_deriv_eq {D : Set ℝ} {Λ : ℝ → ℝ} (hΛ : ConvexOn ℝ D Λ)
    {t x : ℝ} (ht : t ∈ D) (hderiv : HasDerivAt Λ x t) :
    gartnerEllisRateOn D Λ x = ENNReal.ofReal (t * x - Λ t) :=
  le_antisymm (gartnerEllisRateOn_le_iff.mpr fun _ hs ↦
    ENNReal.ofReal_le_ofReal (mul_sub_le_of_convexOn_hasDerivAtOn hΛ ht hderiv hs))
    (le_gartnerEllisRateOn Λ ht x)

/-- If `Λ` is convex on `D` with `0 ∈ D`, `Λ 0 = 0`, and differentiable at `0`, then
`gartnerEllisRateOn D Λ (deriv Λ 0) = 0`. -/
theorem gartnerEllisRateOn_deriv_zero_eq_zero {D : Set ℝ} (h0D : (0 : ℝ) ∈ D) {Λ : ℝ → ℝ}
    (hΛ : ConvexOn ℝ D Λ) (h0 : Λ 0 = 0) (hdiff : DifferentiableAt ℝ Λ 0) :
    gartnerEllisRateOn D Λ (deriv Λ 0) = 0 := by
  rw [gartnerEllisRateOn_deriv_eq hΛ h0D hdiff.hasDerivAt, zero_mul, h0, sub_zero,
    ENNReal.ofReal_zero]

end RateFunction

/-! ### Convexity, Exponential Tightness, and Steep 1D Gärtner–Ellis Theorem -/

section GartnerEllisSteep

variable {ι : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure ℝ}

/-- If `ε i * cgf id (μ i) (t / ε i) → Λ t` for every `t ∈ D` with `0 ∈ D` along a nontrivial
filter `l` for probability measures `μ i`, then `Λ 0 = 0`. -/
theorem eq_zero_of_tendsto_cgfOn [∀ i, IsProbabilityMeasure (μ i)] {D : Set ℝ} (h0 : (0 : ℝ) ∈ D)
    {Λ : ℝ → ℝ}
    (hcgf : ∀ t ∈ D, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    Λ 0 = 0 :=
  tendsto_nhds_unique (hcgf 0 h0) (by simp [zero_div, cgf_zero, mul_zero])

/-- **Convexity of the limiting scaled CGF on a convex domain**: via Hölder's inequality for
`ENNReal.lintegral`, any pointwise limit `Λ t` of `ε i * cgf id (μ i) (t / ε i)` on a convex set
`D` is convex on `D`. -/
theorem convexOn_of_tendsto_cgfOn [∀ i, IsProbabilityMeasure (μ i)] {D : Set ℝ} (hD : Convex ℝ D)
    {Λ : ℝ → ℝ} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hint : ∀ t ∈ D, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t ∈ D, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    ConvexOn ℝ D Λ := by
  refine ⟨hD, fun t₁ ht₁D t₂ ht₂D a b ha hb hab ↦ ?_⟩
  have ht_mem : a * t₁ + b * t₂ ∈ D := by simpa [smul_eq_mul] using hD ht₁D ht₂D ha hb hab
  simp only [smul_eq_mul]
  have hev : ∀ᶠ i in l, (ε i : ℝ) * cgf id (μ i) ((a * t₁ + b * t₂) / (ε i : ℝ)) ≤
      a * ((ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) +
        b * ((ε i : ℝ) * cgf id (μ i) (t₂ / (ε i : ℝ))) := by
    filter_upwards [hε_pos, hint t₁ ht₁D, hint t₂ ht₂D, hint _ ht_mem] with i hi ht₁ ht₂ ht
    have he : 0 < (ε i : ℝ) := NNReal.coe_pos.mpr hi
    let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (exp ((t₁ / (ε i : ℝ)) * x))
    let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (exp ((t₂ / (ε i : ℝ)) * x))
    have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := μ i) (f := f) (g := g)
      (by fun_prop) (by fun_prop) ha hb hab
    have hlhs : ∫⁻ x, f x ^ a * g x ^ b ∂(μ i) =
        ENNReal.ofReal (mgf id (μ i) ((a * t₁ + b * t₂) / (ε i : ℝ))) := by
      have hfg : (fun x ↦ f x ^ a * g x ^ b) =
          fun x ↦ ENNReal.ofReal (exp (((a * t₁ + b * t₂) / (ε i : ℝ)) * x)) := by
        ext x; dsimp only [f, g]
        rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le ha,
          ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hb,
          ← exp_mul, ← exp_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        congr 2; ring
      rw [hfg, ← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun _ ↦ (exp_pos _).le)]; rfl
    have hrhs (s : ℝ) (hs : Integrable (fun x : ℝ ↦ exp ((s / (ε i : ℝ)) * x)) (μ i))
        (c : ℝ) (hc : 0 ≤ c) :
        (∫⁻ x, ENNReal.ofReal (exp ((s / (ε i : ℝ)) * x)) ∂(μ i)) ^ c =
          ENNReal.ofReal (mgf id (μ i) (s / (ε i : ℝ)) ^ c) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ fun _ ↦ (exp_pos _).le)]
      change (ENNReal.ofReal (mgf id (μ i) (s / (ε i : ℝ)))) ^ c = _
      rw [ENNReal.ofReal_rpow_of_nonneg mgf_nonneg hc]
    have hnn1 : 0 ≤ mgf id (μ i) (t₁ / (ε i : ℝ)) ^ a := rpow_nonneg mgf_nonneg a
    have hnn2 : 0 ≤ mgf id (μ i) (t₂ / (ε i : ℝ)) ^ b := rpow_nonneg mgf_nonneg b
    rw [hlhs, hrhs t₁ ht₁ a ha, hrhs t₂ ht₂ b hb, ← ENNReal.ofReal_mul hnn1] at hholder
    have hmgf_le : mgf id (μ i) ((a * t₁ + b * t₂) / (ε i : ℝ)) ≤
        mgf id (μ i) (t₁ / (ε i : ℝ)) ^ a * mgf id (μ i) (t₂ / (ε i : ℝ)) ^ b :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hnn1 hnn2)).mp hholder
    have hm1 : 0 < mgf id (μ i) (t₁ / (ε i : ℝ)) := mgf_pos ht₁
    have hm2 : 0 < mgf id (μ i) (t₂ / (ε i : ℝ)) := mgf_pos ht₂
    have hcgf_le : cgf id (μ i) ((a * t₁ + b * t₂) / (ε i : ℝ)) ≤
        a * cgf id (μ i) (t₁ / (ε i : ℝ)) + b * cgf id (μ i) (t₂ / (ε i : ℝ)) := by
      have hlog := Real.log_le_log (mgf_pos ht) hmgf_le
      rwa [log_mul (rpow_pos_of_pos hm1 a).ne' (rpow_pos_of_pos hm2 b).ne',
        log_rpow hm1, log_rpow hm2] at hlog
    calc (ε i : ℝ) * cgf id (μ i) ((a * t₁ + b * t₂) / (ε i : ℝ))
      _ ≤ (ε i : ℝ) * (a * cgf id (μ i) (t₁ / (ε i : ℝ)) +
            b * cgf id (μ i) (t₂ / (ε i : ℝ))) := mul_le_mul_of_nonneg_left hcgf_le he.le
      _ = _ := by ring
  exact le_of_tendsto_of_tendsto (hcgf _ ht_mem)
    (((hcgf t₁ ht₁D).const_mul a).add ((hcgf t₂ ht₂D).const_mul b)) hev

private lemma mul_log_le_of_measureReal_le_exp {ν : Measure ℝ} [IsFiniteMeasure ν] {S : Set ℝ}
    {e : ℝ≥0} (he : 0 < e) {y : ℝ} (hS : ν.real S ≤ exp y) :
    ((e : ℝ) : EReal) * ENNReal.log (ν S) ≤ (((e : ℝ) * y : ℝ) : EReal) := by
  have hlog : ENNReal.log (ν S) ≤ (y : EReal) := by
    calc ENNReal.log (ν S)
      _ = ENNReal.log (ENNReal.ofReal (ν.real S)) := by rw [ofReal_measureReal]
      _ ≤ ENNReal.log (ENNReal.ofReal (exp y)) := ENNReal.log_monotone (ENNReal.ofReal_le_ofReal hS)
      _ = (y : EReal) := by rw [ENNReal.log_ofReal_of_pos (exp_pos y), Real.log_exp]
  exact (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr he.le)).trans_eq
    (EReal.coe_mul _ _).symm

private lemma limsup_mul_log_Ici_le_of_tendsto [∀ i, IsProbabilityMeasure (μ i)]
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {t α : ℝ} (ht : 0 ≤ t)
    (hint_t : ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf_t : Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 α)) (x₀ : ℝ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | x₀ ≤ x})) l ≤
      ((-(t * x₀ - α) : ℝ) : EReal) := by
  have hev : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | x₀ ≤ x}) ≤
      (((ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ)) - t * x₀ : ℝ) : EReal) := by
    filter_upwards [hε_pos, hint_t] with i hi h_int
    have he : 0 < (ε i : ℝ) := NNReal.coe_pos.mpr hi
    refine (mul_log_le_of_measureReal_le_exp hi
      (measure_ge_le_exp_cgf (X := id) (μ := μ i) x₀ (div_nonneg ht he.le) h_int)).trans_eq ?_
    congr 1; field_simp [he.ne']; ring
  have hlim : Tendsto
      (fun i ↦ (((ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ)) - t * x₀ : ℝ) : EReal)) l
      (𝓝 ((-(t * x₀ - α) : ℝ) : EReal)) := by
    simpa [neg_sub] using EReal.tendsto_coe.mpr (hcgf_t.sub_const (t * x₀))
  exact (limsup_le_limsup hev).trans_eq hlim.limsup_eq

private lemma limsup_mul_log_Iic_le_of_tendsto [∀ i, IsProbabilityMeasure (μ i)]
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {t α : ℝ} (ht : t ≤ 0)
    (hint_t : ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf_t : Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 α)) (x₀ : ℝ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | x ≤ x₀})) l ≤
      ((-(t * x₀ - α) : ℝ) : EReal) := by
  have hev : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | x ≤ x₀}) ≤
      (((ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ)) - t * x₀ : ℝ) : EReal) := by
    filter_upwards [hε_pos, hint_t] with i hi h_int
    have he : 0 < (ε i : ℝ) := NNReal.coe_pos.mpr hi
    refine (mul_log_le_of_measureReal_le_exp hi (measure_le_le_exp_cgf (X := id) (μ := μ i) x₀
      (div_nonpos_of_nonpos_of_nonneg ht he.le) h_int)).trans_eq ?_
    congr 1; field_simp [he.ne']; ring
  have hlim : Tendsto
      (fun i ↦ (((ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ)) - t * x₀ : ℝ) : EReal)) l
      (𝓝 ((-(t * x₀ - α) : ℝ) : EReal)) := by
    simpa [neg_sub] using EReal.tendsto_coe.mpr (hcgf_t.sub_const (t * x₀))
  exact (limsup_le_limsup hev).trans_eq hlim.limsup_eq

private lemma limsup_mul_log_ball_le_of_tendsto [∀ i, IsProbabilityMeasure (μ i)]
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {t α : ℝ}
    (hint_t : ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf_t : Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 α)) (x δ : ℝ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l ≤
      ((-((t * x - α) - |t| * δ) : ℝ) : EReal) := by
  rcases le_total 0 t with ht | ht
  · have hsub : Metric.ball x δ ⊆ {y : ℝ | x - δ ≤ y} := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hy; simp only [mem_ofPred_eq]
      linarith [(abs_lt.mp hy).1]
    refine (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (EReal.coe_nonneg.mpr (ε i).2))).trans ?_
    refine (limsup_mul_log_Ici_le_of_tendsto hε_pos ht hint_t hcgf_t (x - δ)).trans_eq ?_
    rw [abs_of_nonneg ht]; congr 1; ring
  · have hsub : Metric.ball x δ ⊆ {y : ℝ | y ≤ x + δ} := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hy; simp only [mem_ofPred_eq]
      linarith [(abs_lt.mp hy).2]
    refine (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (EReal.coe_nonneg.mpr (ε i).2))).trans ?_
    refine (limsup_mul_log_Iic_le_of_tendsto hε_pos ht hint_t hcgf_t (x + δ)).trans_eq ?_
    rw [abs_of_nonpos ht]; congr 1; ring

/-- **Exponential tightness under finite limiting scaled CGF on an open neighborhood of `0`**:
Chernoff bounds at `t = ±δ ∈ D` imply exponential tightness on `ℝ`. -/
theorem isExponentiallyTight_of_tendsto_cgfOn [∀ i, IsProbabilityMeasure (μ i)] {D : Set ℝ}
    (hD : IsOpen D) (h0 : (0 : ℝ) ∈ D) {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hint : ∀ t ∈ D, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t ∈ D, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    IsExponentiallyTight l ε μ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds h0)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hmem_pos : δ ∈ D := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]; exact half_lt_self hr)
  have hmem_neg : -δ ∈ D := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ]; exact half_lt_self hr)
  rw [isExponentiallyTight_def]; intro M
  let R : ℝ := ((M : ℝ) + max (Λ δ) (Λ (-δ)) + 2) / δ
  refine ⟨Icc (-R) R, isCompact_Icc, ?_⟩
  have hsub : (Icc (-R) R)ᶜ ⊆ {x : ℝ | R ≤ x} ∪ {x : ℝ | x ≤ -R} := fun x hx ↦ by
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
    exact hx.elim (fun h ↦ Or.inr h.le) (fun h ↦ Or.inl h.le)
  have hmono : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Icc (-R) R)ᶜ)) l ≤
      max (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x : ℝ | R ≤ x})) l)
          (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x : ℝ | x ≤ -R})) l) :=
    (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (EReal.coe_nonneg.mpr (ε i).2))).trans_eq
      (limsup_mul_log_measure_union hε_tendsto μ _ _)
  have hδR : δ * R = (M : ℝ) + max (Λ δ) (Λ (-δ)) + 2 := by
    dsimp only [R]; field_simp [hδ.ne']
  refine hmono.trans_lt (max_lt ?_ ?_)
  · refine (limsup_mul_log_Ici_le_of_tendsto hε_pos hδ.le (hint δ hmem_pos)
      (hcgf δ hmem_pos) R).trans_lt ?_
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
    linarith [le_max_left (Λ δ) (Λ (-δ)), hδR]
  · refine (limsup_mul_log_Iic_le_of_tendsto hε_pos (neg_nonpos.mpr hδ.le)
      (hint (-δ) hmem_neg) (hcgf (-δ) hmem_neg) (-R)).trans_lt ?_
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
    linarith [le_max_right (Λ δ) (Λ (-δ)), hδR]

private lemma exists_mul_sub_gt_of_lt_gartnerEllisRateOn {D : Set ℝ} (h0 : (0 : ℝ) ∈ D)
    {Λ : ℝ → ℝ} (hΛ0 : Λ 0 = 0) {x r : ℝ} (hr : (r : EReal) < (gartnerEllisRateOn D Λ x : EReal)) :
    ∃ t ∈ D, r < t * x - Λ t := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨0, h0, by simpa [hΛ0] using hr0⟩
  · have hofReal : ENNReal.ofReal r < gartnerEllisRateOn D Λ x := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr0]
      exact hr
    obtain ⟨_, ⟨t, htD, rfl⟩, ht⟩ := lt_sSup_iff.mp hofReal
    have hpos : 0 < t * x - Λ t := by
      by_contra hle; push Not at hle
      simp [ENNReal.ofReal_of_nonpos hle] at ht
    exact ⟨t, htD, (ENNReal.ofReal_lt_ofReal_iff hpos).mp ht⟩

private lemma gartnerEllisOn_compact_upper_bound [∀ i, IsProbabilityMeasure (μ i)] {D : Set ℝ}
    (h0 : (0 : ℝ) ∈ D) {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hint : ∀ t ∈ D, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t ∈ D, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {K : Set ℝ} (hK : IsCompact K) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
      -(↑(sInf (gartnerEllisRateOn D Λ '' K)) : EReal) := by
  have hΛ0 : Λ 0 = 0 := eq_zero_of_tendsto_cgfOn h0 hcgf
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  have hball_spec : ∀ x : K, ∃ (t : ℝ) (_ : t ∈ D) (δ : ℝ), 0 < δ ∧
      ((-((t * (x : ℝ) - Λ t) - |t| * δ) : ℝ) : EReal) ≤ (r : EReal) := by
    intro ⟨x, hx⟩
    have hr' : -(r : EReal) < ↑(sInf (gartnerEllisRateOn D Λ '' K)) := EReal.neg_lt_of_neg_lt hr
    rw [← EReal.coe_neg] at hr'
    obtain ⟨t, htD, ht⟩ := exists_mul_sub_gt_of_lt_gartnerEllisRateOn h0 hΛ0
      (hr'.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (sInf_le (mem_image_of_mem _ hx))))
    let δ : ℝ := ((t * x - Λ t) + r) / (|t| + 1)
    refine ⟨t, htD, δ, div_pos (by linarith) (by positivity), EReal.coe_le_coe_iff.mpr ?_⟩
    have hmul : |t| * δ ≤ (t * x - Λ t) + r := by
      dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg t]
    linarith
  choose t htD δ hδ_pos hδ_bound using hball_spec
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball (x : ℝ) (δ x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  exact ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (measure_mono hs)) (EReal.coe_nonneg.mpr (ε i).2))).trans_eq
    (limsup_mul_log_measure_biUnion_finset hε_tendsto hε_pos μ s
      (fun x : K ↦ Metric.ball (x : ℝ) (δ x)))).trans (Finset.sup_le fun x _ ↦
        (limsup_mul_log_ball_le_of_tendsto hε_pos (hint (t x) (htD x)) (hcgf (t x) (htD x))
          x (δ x)).trans (hδ_bound x))

omit [l.NeBot] in
private lemma gartnerEllisOn_tilted_ball_ge_half [∀ i, IsProbabilityMeasure (μ i)] {D : Set ℝ}
    (hD_open : IsOpen D) {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hint : ∀ t ∈ D, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t ∈ D, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {t₁ x₁ r : ℝ} (ht₁D : t₁ ∈ D) (hderiv : HasDerivAt Λ x₁ t₁) (hr : 0 < r) :
    ∀ᶠ i in l, ENNReal.ofReal (1 / 2) ≤
      ((μ i).tilted (fun x : ℝ ↦ (t₁ / (ε i : ℝ)) * x)) (Metric.ball x₁ r) := by
  have hslope := Metric.tendsto_nhds.mp hderiv.tendsto_slope_zero (r / 2) (half_pos hr)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨ρ, hρ, hρ_spec⟩ := hslope
  obtain ⟨ρ_D, hρ_D, hball_D⟩ := Metric.isOpen_iff.mp hD_open t₁ ht₁D
  let u : ℝ := min ρ ρ_D / 2
  have hu : 0 < u := half_pos (lt_min hρ hρ_D)
  have hu_lt : u < ρ := (half_lt_self (lt_min hρ hρ_D)).trans_le (min_le_left _ _)
  have hu_lt_D : u < ρ_D := (half_lt_self (lt_min hρ hρ_D)).trans_le (min_le_right _ _)
  have htu_pos : t₁ + u ∈ D := hball_D (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hu]; exact hu_lt_D)
  have htu_neg : t₁ - u ∈ D := hball_D (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu]
    exact hu_lt_D)
  have hright_gap : u * r / 2 < u * (x₁ + r) - (Λ (t₁ + u) - Λ t₁) := by
    have hs := hρ_spec (y := u) (by rw [Real.dist_eq, sub_zero, abs_of_pos hu]; exact hu_lt) hu.ne'
    rw [Real.dist_eq, smul_eq_mul] at hs
    have hmul := mul_lt_mul_of_pos_left (abs_lt.mp hs).2 hu
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul] at hmul; linarith
  have hleft_gap : u * r / 2 < (-u) * (x₁ - r) - (Λ (t₁ - u) - Λ t₁) := by
    have hs := hρ_spec (y := -u) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hu]; exact hu_lt) (neg_ne_zero.mpr hu.ne')
    rw [Real.dist_eq, smul_eq_mul, show t₁ + -u = t₁ - u by ring] at hs
    have hmul := mul_lt_mul_of_pos_left (abs_lt.mp hs).1 hu
    have hcancel : u * ((-u)⁻¹ * (Λ (t₁ - u) - Λ t₁)) = -(Λ (t₁ - u) - Λ t₁) := by
      field_simp [hu.ne']
    rw [mul_sub, hcancel] at hmul; linarith
  let c : ℝ := u * r / 4
  have hc : 0 < c := by positivity
  have hev_log4 : ∀ᶠ i in l, (ε i : ℝ) * Real.log 4 ≤ c :=
    (Metric.tendsto_nhds.mp (by
      simpa using (NNReal.tendsto_coe.mpr hε_tendsto).mul_const (Real.log 4) :
      Tendsto (fun i ↦ (ε i : ℝ) * Real.log 4) l (𝓝 0)) c hc).mono fun i hi ↦ by
      rw [Real.dist_eq, sub_zero] at hi; exact (le_abs_self _).trans hi.le
  have hev_right : ∀ᶠ i in l, (ε i : ℝ) * cgf id (μ i) ((t₁ + u) / (ε i : ℝ)) -
      (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ)) ≤ u * (x₁ + r) - c :=
    ((hcgf (t₁ + u) htu_pos).sub (hcgf t₁ ht₁D)).eventually (ge_mem_nhds (by
      have hur : 0 < u * r := mul_pos hu hr; dsimp only [c]; linarith))
  have hev_left : ∀ᶠ i in l, (ε i : ℝ) * cgf id (μ i) ((t₁ - u) / (ε i : ℝ)) -
      (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ)) ≤ (-u) * (x₁ - r) - c :=
    ((hcgf (t₁ - u) htu_neg).sub (hcgf t₁ ht₁D)).eventually (ge_mem_nhds (by
      have hur : 0 < u * r := mul_pos hu hr; dsimp only [c]; linarith))
  filter_upwards [hε_pos, hint t₁ ht₁D, hint (t₁ + u) htu_pos, hint (t₁ - u) htu_neg,
    hev_log4, hev_right, hev_left] with i hi ht₁ ht_pos ht_neg h4 hR hL
  have he : 0 < (ε i : ℝ) := NNReal.coe_pos.mpr hi
  let Q : Measure ℝ := (μ i).tilted (fun x : ℝ ↦ (t₁ / (ε i : ℝ)) * x)
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_tilted ht₁
  have hQ_int (s : ℝ) (hs : Integrable (fun x : ℝ ↦ exp (((t₁ + s) / (ε i : ℝ)) * x)) (μ i)) :
      Integrable (fun x : ℝ ↦ exp ((s / (ε i : ℝ)) * x)) Q :=
    (integrable_tilted_iff ht₁ (fun x : ℝ ↦ exp ((s / (ε i : ℝ)) * x))).mpr
      (hs.congr (ae_of_all _ fun x ↦ by simp only [smul_eq_mul, ← exp_add]; congr 2; ring))
  have hQ_cgf (s : ℝ) (hs : Integrable (fun x : ℝ ↦ exp (((t₁ + s) / (ε i : ℝ)) * x)) (μ i)) :
      cgf id Q (s / (ε i : ℝ)) =
        cgf id (μ i) ((t₁ + s) / (ε i : ℝ)) - cgf id (μ i) (t₁ / (ε i : ℝ)) := by
    have hsum : t₁ / (ε i : ℝ) + s / (ε i : ℝ) = (t₁ + s) / (ε i : ℝ) := by ring
    simpa only [id_def, hsum] using TauCeti.cgf_tilted_mul (X := id) (μ := μ i)
      (t := t₁ / (ε i : ℝ)) (s := s / (ε i : ℝ)) ht₁ (hsum ▸ hs)
  have hlog4 : (1 / 4 : ℝ) = exp (-Real.log 4) := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  have htail_R : Q.real {x : ℝ | x₁ + r ≤ x} ≤ 1 / 4 := by
    refine (measure_ge_le_exp_cgf (X := id) (μ := Q) (x₁ + r) (div_nonneg hu.le he.le)
      (hQ_int u ht_pos)).trans ?_
    rw [hlog4, exp_le_exp, hQ_cgf u ht_pos]
    refine le_of_mul_le_mul_left ?_ he
    have hid : (ε i : ℝ) * (-(u / (ε i : ℝ)) * (x₁ + r) + (cgf id (μ i) ((t₁ + u) / (ε i : ℝ)) -
        cgf id (μ i) (t₁ / (ε i : ℝ)))) = ((ε i : ℝ) * cgf id (μ i) ((t₁ + u) / (ε i : ℝ)) -
          (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) - u * (x₁ + r) := by
      field_simp [he.ne']; ring
    linarith
  have htail_L : Q.real {x : ℝ | x ≤ x₁ - r} ≤ 1 / 4 := by
    refine (measure_le_le_exp_cgf (X := id) (μ := Q) (x₁ - r)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) he.le)
      (hQ_int (-u) (by simpa only [sub_eq_add_neg] using ht_neg))).trans ?_
    rw [hlog4, exp_le_exp, hQ_cgf (-u) (by simpa only [sub_eq_add_neg] using ht_neg)]
    refine le_of_mul_le_mul_left ?_ he
    have hid : (ε i : ℝ) * (-(-u / (ε i : ℝ)) * (x₁ - r) +
        (cgf id (μ i) ((t₁ + -u) / (ε i : ℝ)) - cgf id (μ i) (t₁ / (ε i : ℝ)))) =
        ((ε i : ℝ) * cgf id (μ i) ((t₁ - u) / (ε i : ℝ)) -
          (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) - (-u) * (x₁ - r) := by
      rw [← sub_eq_add_neg]; field_simp [he.ne']; ring
    linarith
  have hcompl : (Metric.ball x₁ r)ᶜ ⊆ {x : ℝ | x₁ + r ≤ x} ∪ {x : ℝ | x ≤ x₁ - r} := fun x hx ↦ by
    rw [mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt] at hx
    simp only [mem_union, mem_ofPred_eq]
    exact (le_abs.mp hx).imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hcompl_le : Q.real (Metric.ball x₁ r)ᶜ ≤ 1 / 2 :=
    (measureReal_mono hcompl).trans ((measureReal_union_le _ _).trans (by linarith))
  have hball_ge : 1 / 2 ≤ Q.real (Metric.ball x₁ r) := by
    have hsum := measureReal_add_measureReal_compl (μ := Q) (s := Metric.ball x₁ r)
      Metric.isOpen_ball.measurableSet
    rw [probReal_univ] at hsum; linarith
  rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hball_ge

private lemma gartnerEllisOn_ball_lower_of_hasDerivAt [∀ i, IsProbabilityMeasure (μ i)] {D : Set ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D) {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hint : ∀ t ∈ D, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t ∈ D, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {t₁ x₁ δ : ℝ} (ht₁D : t₁ ∈ D) (hderiv : HasDerivAt Λ x₁ t₁) (hδ : 0 < δ) :
    -(gartnerEllisRateOn D Λ x₁ : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x₁ δ))) l := by
  have hΛ_conv : ConvexOn ℝ D Λ := convexOn_of_tendsto_cgfOn hD_conv hε_pos hint hcgf
  have hΛ0 : Λ 0 = 0 := eq_zero_of_tendsto_cgfOn h0 hcgf
  have hrate_ereal :
      -(gartnerEllisRateOn D Λ x₁ : EReal) = ((-(t₁ * x₁ - Λ t₁) : ℝ) : EReal) := by
    rw [gartnerEllisRateOn_deriv_eq hΛ_conv ht₁D hderiv, EReal.coe_ennreal_ofReal,
      max_eq_left (by simpa [hΛ0] using mul_sub_le_of_convexOn_hasDerivAtOn hΛ_conv ht₁D hderiv h0),
      EReal.coe_neg]
  rw [hrate_ereal]
  by_contra hlt; push Not at hlt
  obtain ⟨z, hz_lim, hz_coe⟩ := EReal.exists_between_coe_real hlt
  rw [EReal.coe_lt_coe_iff] at hz_coe
  let α : ℝ := -(t₁ * x₁ - Λ t₁) - z
  have hα_def : α = -(t₁ * x₁ - Λ t₁) - z := rfl
  have hα : 0 < α := by linarith
  let r : ℝ := min δ (α / (2 * (|t₁| + 1)))
  have hr_pos : 0 < r := lt_min hδ (div_pos hα (by positivity))
  have htr : |t₁| * r ≤ α / 2 := calc |t₁| * r
    _ ≤ |t₁| * (α / (2 * (|t₁| + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
    _ ≤ (|t₁| + 1) * (α / (2 * (|t₁| + 1))) := by gcongr; linarith
    _ = α / 2 := by field_simp [show (|t₁| + 1 : ℝ) ≠ 0 by positivity]
  have hQ_ge := gartnerEllisOn_tilted_ball_ge_half hD_open hε_pos hε_tendsto hint hcgf
    ht₁D hderiv hr_pos
  have hev_cgf : ∀ᶠ i in l, Λ t₁ - α / 4 ≤ (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ)) :=
    (hcgf t₁ ht₁D).eventually (le_mem_nhds (by linarith))
  have hev_log2 : ∀ᶠ i in l, -(α / 4) ≤ (ε i : ℝ) * Real.log (1 / 2) :=
    (by simpa using (NNReal.tendsto_coe.mpr hε_tendsto).mul_const (Real.log (1 / 2)) :
      Tendsto (fun i ↦ (ε i : ℝ) * Real.log (1 / 2)) l (𝓝 0)).eventually
      (le_mem_nhds (by linarith))
  have hev_ball : ∀ᶠ i in l,
      (z : EReal) ≤ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x₁ δ)) := by
    filter_upwards [hε_pos, hint t₁ ht₁D, hQ_ge, hev_cgf, hev_log2] with i hi ht₁ hQ hcgf_le hlog2
    have he : 0 < (ε i : ℝ) := NNReal.coe_pos.mpr hi
    let A : ℝ := t₁ * x₁ - (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ)) + |t₁| * r
    have hQ_le : ((μ i).tilted (fun x : ℝ ↦ (t₁ / (ε i : ℝ)) * x)) (Metric.ball x₁ r) ≤
        ENNReal.ofReal (exp (A / (ε i : ℝ))) * μ i (Metric.ball x₁ r) := by
      change ((μ i).tilted (fun x : ℝ ↦ (t₁ / (ε i : ℝ)) * id x)) (Metric.ball x₁ r) ≤ _
      rw [tilted_mul_apply_cgf' (X := id) (t := t₁ / (ε i : ℝ))
        Metric.isOpen_ball.measurableSet ht₁, ← setLIntegral_const]
      refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx ↦
        ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hdiff : (t₁ / (ε i : ℝ)) * (x - x₁) ≤ |t₁| * r / (ε i : ℝ) := calc
        (t₁ / (ε i : ℝ)) * (x - x₁) ≤ |(t₁ / (ε i : ℝ)) * (x - x₁)| := le_abs_self _
        _ = (|t₁| / (ε i : ℝ)) * |x - x₁| := by rw [abs_mul, abs_div, abs_of_pos he]
        _ ≤ (|t₁| / (ε i : ℝ)) * r := mul_le_mul_of_nonneg_left hx.le (by positivity)
        _ = |t₁| * r / (ε i : ℝ) := by ring
      have hid : (t₁ / (ε i : ℝ)) * id x - cgf id (μ i) (t₁ / (ε i : ℝ)) =
          (t₁ * x₁ - (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) / (ε i : ℝ) +
            (t₁ / (ε i : ℝ)) * (x - x₁) := by simp only [id_def]; field_simp [he.ne']; ring
      have hA : A / (ε i : ℝ) = (t₁ * x₁ - (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) /
          (ε i : ℝ) + |t₁| * r / (ε i : ℝ) := by dsimp only [A]; ring
      linarith
    have hreal_ge : 1 / 2 ≤ exp (A / (ε i : ℝ)) * (μ i).real (Metric.ball x₁ r) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (exp_pos _).le measureReal_nonneg)).mp (by
        rw [ENNReal.ofReal_mul (exp_pos _).le, ofReal_measureReal]; exact hQ.trans hQ_le)
    have hμ_pos : 0 < (μ i).real (Metric.ball x₁ r) := by
      by_contra hle; push Not at hle
      rw [le_antisymm hle measureReal_nonneg, mul_zero] at hreal_ge; linarith
    have hlog_ge : Real.log (1 / 2) ≤ A / (ε i : ℝ) + Real.log ((μ i).real (Metric.ball x₁ r)) := by
      simpa [log_mul (exp_pos _).ne' hμ_pos.ne', log_exp] using
        Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hreal_ge
    have hmul_ge : (ε i : ℝ) * Real.log (1 / 2) - A ≤
        (ε i : ℝ) * Real.log ((μ i).real (Metric.ball x₁ r)) := by
      have hm := mul_le_mul_of_nonneg_left hlog_ge he.le
      rw [mul_add, mul_div_cancel₀ _ he.ne'] at hm; linarith
    have hA_def : A = t₁ * x₁ - (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ)) + |t₁| * r := rfl
    have hz_le_real : z ≤ (ε i : ℝ) * Real.log ((μ i).real (Metric.ball x₁ r)) := by
      linarith [hα_def, hA_def, htr, hcgf_le, hlog2, hmul_ge]
    refine (EReal.coe_le_coe_iff.mpr hz_le_real).trans ?_
    rw [EReal.coe_mul, ← ENNReal.log_ofReal_of_pos hμ_pos, ofReal_measureReal]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono (Metric.ball_subset_ball (min_le_left _ _))))
      (EReal.coe_nonneg.mpr hi.le)
  exact hz_lim.not_ge ((liminf_const (z : EReal)).symm.le.trans (liminf_le_liminf hev_ball))

private lemma gartnerEllisRateOn_le_of_between {D : Set ℝ} {Λ : ℝ → ℝ} {m : ℝ}
    (hm : gartnerEllisRateOn D Λ m = 0) {x y : ℝ} (hbet : (m ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ m)) :
    gartnerEllisRateOn D Λ x ≤ gartnerEllisRateOn D Λ y := by
  rcases eq_or_ne m y with rfl | hne
  · rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [le_antisymm h1 h2]
  · have ha_nn : 0 ≤ (y - x) / (y - m) := hbet.elim
      (fun ⟨hmx, hxy⟩ ↦ div_nonneg (sub_nonneg.mpr hxy)
        (sub_pos.mpr (lt_of_le_of_ne (hmx.trans hxy) hne)).le)
      (fun ⟨hyx, hxm⟩ ↦ div_nonneg_of_nonpos (sub_nonpos.mpr hyx)
        (sub_neg.mpr (lt_of_le_of_ne (hyx.trans hxm) hne.symm)).le)
    have hb_nn : 0 ≤ (x - m) / (y - m) := hbet.elim
      (fun ⟨hmx, hxy⟩ ↦ div_nonneg (sub_nonneg.mpr hmx)
        (sub_pos.mpr (lt_of_le_of_ne (hmx.trans hxy) hne)).le)
      (fun ⟨hyx, hxm⟩ ↦ div_nonneg_of_nonpos (sub_nonpos.mpr hxm)
        (sub_neg.mpr (lt_of_le_of_ne (hyx.trans hxm) hne.symm)).le)
    let a : ℝ≥0 := ⟨(y - x) / (y - m), ha_nn⟩; let b : ℝ≥0 := ⟨(x - m) / (y - m), hb_nn⟩
    have hne' : y - m ≠ 0 := sub_ne_zero.mpr hne.symm
    have hab : a + b = 1 := NNReal.eq (by
      change (y - x) / (y - m) + (x - m) / (y - m) = 1; field_simp [hne']; ring)
    have hx_eq : (a : ℝ) * m + (b : ℝ) * y = x := by
      change (y - x) / (y - m) * m + (x - m) / (y - m) * y = x; field_simp [hne']; ring
    have hb_le : (b : ℝ≥0∞) ≤ 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
      have habR : (a : ℝ) + (b : ℝ) = 1 := congrArg NNReal.toReal hab
      exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_one]; linarith [a.coe_nonneg])
    calc gartnerEllisRateOn D Λ x
      _ = gartnerEllisRateOn D Λ ((a : ℝ) * m + (b : ℝ) * y) := by rw [hx_eq]
      _ ≤ (a : ℝ≥0∞) * gartnerEllisRateOn D Λ m + (b : ℝ≥0∞) * gartnerEllisRateOn D Λ y :=
          gartnerEllisRateOn_combo_le D Λ hab
      _ = (b : ℝ≥0∞) * gartnerEllisRateOn D Λ y := by rw [hm, mul_zero, zero_add]
      _ ≤ 1 * gartnerEllisRateOn D Λ y := mul_le_mul_of_nonneg_right hb_le bot_le
      _ = gartnerEllisRateOn D Λ y := one_mul _

private lemma exists_mem_ball_hasDerivAtOn_le {D : Set ℝ} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D) {Λ : ℝ → ℝ} (hΛ_conv : ConvexOn ℝ D Λ)
    (hΛ_diff : DifferentiableOn ℝ Λ D) (hΛ0 : Λ 0 = 0)
    (hsteep_right : BddAbove D → ∀ M : ℝ, ∃ t ∈ D, M < deriv Λ t)
    (hsteep_left : BddBelow D → ∀ M : ℝ, ∃ t ∈ D, deriv Λ t < M)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hI : gartnerEllisRateOn D Λ x₀ ≠ ∞) :
    ∃ x₁ t₁ : ℝ, t₁ ∈ D ∧ x₁ ∈ Metric.ball x₀ δ ∧ HasDerivAt Λ x₁ t₁ ∧
      gartnerEllisRateOn D Λ x₁ ≤ gartnerEllisRateOn D Λ x₀ := by
  have hdiff_at : ∀ t ∈ D, DifferentiableAt ℝ Λ t := fun t ht ↦
    (hΛ_diff t ht).differentiableAt (hD_open.mem_nhds ht)
  by_cases hmem : x₀ ∈ (deriv Λ) '' D
  · obtain ⟨t₁, ht₁D, ht₁⟩ := hmem
    exact ⟨x₀, t₁, ht₁D, Metric.mem_ball_self hδ, ht₁ ▸ (hdiff_at t₁ ht₁D).hasDerivAt, le_rfl⟩
  · have hmono : MonotoneOn (deriv Λ) D := hΛ_conv.monotoneOn_deriv hdiff_at
    have hm0 : gartnerEllisRateOn D Λ (deriv Λ 0) = 0 :=
      gartnerEllisRateOn_deriv_zero_eq_zero h0 hΛ_conv hΛ0 (hdiff_at 0 h0)
    have hor := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hD_conv
      (fun t ht ↦ (hdiff_at t ht).hasDerivAt.hasDerivWithinAt) (fun t ht h ↦ hmem ⟨t, ht, h⟩)
    have hlt_top : gartnerEllisRateOn D Λ x₀ <
        ENNReal.ofReal ((gartnerEllisRateOn D Λ x₀).toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hI]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    rcases hor with hlt | hgt
    · by_cases hbdd : BddAbove D
      · obtain ⟨t, htD, ht_gt⟩ := hsteep_right hbdd x₀
        exact (lt_asymm ht_gt (hlt t htD)).elim
      · have hIci : Ici (0 : ℝ) ⊆ D := fun s hs ↦ by
          obtain ⟨b, hbD, hsb⟩ := not_bddAbove_iff.mp hbdd s
          exact hD_conv.ordConnected.out h0 hbD ⟨hs, hsb.le⟩
        obtain ⟨t₁, ht₁D, ht₁_nn, ht₁_gt⟩ : ∃ t₁ ∈ D, 0 ≤ t₁ ∧ x₀ - δ < deriv Λ t₁ := by
          by_contra hno; push Not at hno
          let t : ℝ := ((gartnerEllisRateOn D Λ x₀).toReal + 1) / δ
          have ht : 0 < t := div_pos (by positivity) hδ
          obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Λ ht
            (hΛ_diff.mono (Icc_subset_Ici_self.trans hIci)).continuousOn
            (hΛ_diff.mono (Ioo_subset_Icc_self.trans (Icc_subset_Ici_self.trans hIci)))
          have hc_le := hno c (hIci hc.1.le) hc.1.le
          rw [hslope, hΛ0, sub_zero, sub_zero, div_le_iff₀ ht] at hc_le
          have htd : (gartnerEllisRateOn D Λ x₀).toReal + 1 = t * δ := by
            dsimp only [t]; field_simp [hδ.ne']
          exact hlt_top.not_ge ((ENNReal.ofReal_le_ofReal (by linarith)).trans
            (le_gartnerEllisRateOn Λ (hIci ht.le) x₀))
        refine ⟨deriv Λ t₁, t₁, ht₁D, ?_, (hdiff_at t₁ ht₁D).hasDerivAt,
          gartnerEllisRateOn_le_of_between hm0
            (Or.inl ⟨hmono h0 ht₁D ht₁_nn, (hlt t₁ ht₁D).le⟩)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [hlt t₁ ht₁D]⟩
    · by_cases hbdd : BddBelow D
      · obtain ⟨t, htD, ht_lt⟩ := hsteep_left hbdd x₀
        exact (lt_asymm ht_lt (hgt t htD)).elim
      · have hIic : Iic (0 : ℝ) ⊆ D := fun s hs ↦ by
          obtain ⟨a, haD, has⟩ := not_bddBelow_iff.mp hbdd s
          exact hD_conv.ordConnected.out haD h0 ⟨has.le, hs⟩
        obtain ⟨t₁, ht₁D, ht₁_np, ht₁_lt⟩ : ∃ t₁ ∈ D, t₁ ≤ 0 ∧ deriv Λ t₁ < x₀ + δ := by
          by_contra hno; push Not at hno
          let t : ℝ := -(((gartnerEllisRateOn D Λ x₀).toReal + 1) / δ)
          have ht : t < 0 := neg_lt_zero.mpr (div_pos (by positivity) hδ)
          obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Λ ht
            (hΛ_diff.mono (Icc_subset_Iic_self.trans hIic)).continuousOn
            (hΛ_diff.mono (Ioo_subset_Icc_self.trans (Icc_subset_Iic_self.trans hIic)))
          have hc_ge := hno c (hIic hc.2.le) hc.2.le
          rw [hslope, hΛ0, zero_sub, zero_sub, le_div_iff₀ (neg_pos.mpr ht)] at hc_ge
          have htd : (-t) * δ = (gartnerEllisRateOn D Λ x₀).toReal + 1 := by
            dsimp only [t]; field_simp [hδ.ne']
          exact hlt_top.not_ge ((ENNReal.ofReal_le_ofReal (by linarith)).trans
            (le_gartnerEllisRateOn Λ (hIic ht.le) x₀))
        refine ⟨deriv Λ t₁, t₁, ht₁D, ?_, (hdiff_at t₁ ht₁D).hasDerivAt,
          gartnerEllisRateOn_le_of_between hm0
            (Or.inr ⟨(hgt t₁ ht₁D).le, hmono ht₁D h0 ht₁_np⟩)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hgt t₁ ht₁D], by linarith⟩

/-- **Weak steep one-dimensional Gärtner–Ellis theorem**: if `ε i * cgf id (μ i) (t / ε i) → Λ t`
for every `t ∈ D` on an open convex domain `D` containing `0`, where `Λ` is differentiable on `D`
and steep at any finite endpoint of `D`, then `μ` satisfies a weak large deviation principle with
rate function `gartnerEllisRateOn D Λ`. -/
theorem hasWeakLDP_of_tendsto_cgfOn [∀ i, IsProbabilityMeasure (μ i)] {D : Set ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D) {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hΛ_diff : DifferentiableOn ℝ Λ D)
    (hsteep_right : BddAbove D → ∀ M : ℝ, ∃ t ∈ D, M < deriv Λ t)
    (hsteep_left : BddBelow D → ∀ M : ℝ, ∃ t ∈ D, deriv Λ t < M)
    (hint : ∀ t ∈ D, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t ∈ D, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    HasWeakLDP l ε μ (gartnerEllisRateOn D Λ) where
  lowerSemicontinuous := lowerSemicontinuous_gartnerEllisRateOn D Λ
  lower_bound G hG := by
    rw [sInf_image, EReal.coe_ennreal_iInf, EReal.neg_le]
    refine le_iInf fun x₀ ↦ ?_
    rw [EReal.coe_ennreal_iInf]
    refine le_iInf fun hx₀G ↦ EReal.neg_le.mp ?_
    by_cases hI : gartnerEllisRateOn D Λ x₀ = ∞
    · simp [hI]
    · obtain ⟨δ, hδ, hball_G⟩ := Metric.isOpen_iff.mp hG x₀ hx₀G
      obtain ⟨x₁, t₁, ht₁D, hx₁_ball, hderiv, hrate_le⟩ :=
        exists_mem_ball_hasDerivAtOn_le hD_open hD_conv h0
          (convexOn_of_tendsto_cgfOn hD_conv hε_pos hint hcgf) hΛ_diff
          (eq_zero_of_tendsto_cgfOn h0 hcgf) hsteep_right hsteep_left hδ hI
      have hδ₁ : 0 < δ - dist x₁ x₀ := sub_pos.mpr (Metric.mem_ball.mp hx₁_ball)
      have hsub : Metric.ball x₁ (δ - dist x₁ x₀) ⊆ G := fun y hy ↦
        hball_G (Metric.ball_subset_ball' (by rw [sub_add_cancel]) hy)
      exact (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate_le)).trans
        ((gartnerEllisOn_ball_lower_of_hasDerivAt hD_open hD_conv h0 hε_pos hε_tendsto hint hcgf
          ht₁D hderiv hδ₁).trans (liminf_le_liminf (Eventually.of_forall fun i ↦
            mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
              (EReal.coe_nonneg.mpr (ε i).2))))
  upper_bound K hK := gartnerEllisOn_compact_upper_bound h0 hε_pos hε_tendsto hint hcgf hK

/-- **Steep one-dimensional Gärtner–Ellis theorem**: under the hypotheses of
`hasWeakLDP_of_tendsto_cgfOn`, exponential tightness upgrades the weak LDP to the full large
deviation principle `HasLDP l ε μ (gartnerEllisRateOn D Λ)`. -/
theorem hasLDP_of_tendsto_cgfOn [∀ i, IsProbabilityMeasure (μ i)] {D : Set ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D) {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hΛ_diff : DifferentiableOn ℝ Λ D)
    (hsteep_right : BddAbove D → ∀ M : ℝ, ∃ t ∈ D, M < deriv Λ t)
    (hsteep_left : BddBelow D → ∀ M : ℝ, ∃ t ∈ D, deriv Λ t < M)
    (hint : ∀ t ∈ D, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t ∈ D, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    HasLDP l ε μ (gartnerEllisRateOn D Λ) :=
  (hasWeakLDP_of_tendsto_cgfOn hD_open hD_conv h0 hε_pos hε_tendsto hΛ_diff
    hsteep_right hsteep_left hint hcgf).hasLDP_of_isExponentiallyTight hε_tendsto
    (isExponentiallyTight_of_tendsto_cgfOn hD_open h0 hε_pos hε_tendsto hint hcgf)

end GartnerEllisSteep

/-! ### Explicit Gamma Rate Evaluation and Steep Non-Entire LDP Examples -/

section Witnesses

/-- Exact restricted Legendre–Fenchel rate function of `t ↦ -r * log (1 - t / b)` on `Iio b`
for `b > 0` and `r > 0`. -/
theorem gartnerEllisRateOn_neg_log {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (x : ℝ) :
    gartnerEllisRateOn (Iio b) (fun t : ℝ ↦ -r * Real.log (1 - t / b)) x =
      if 0 < x then ENNReal.ofReal (b * x - r - r * Real.log (b * x / r)) else ∞ := by
  split_ifs with hx
  · let t₀ : ℝ := b - r / x
    have ht₀ : t₀ ∈ Iio b := mem_Iio.mpr (sub_lt_self b (div_pos hr hx))
    have h1_t₀ : 1 - t₀ / b = r / (b * x) := by
      dsimp only [t₀]; field_simp [hb.ne', hx.ne']; ring
    have heq_t₀ : t₀ * x - (-r * Real.log (1 - t₀ / b)) =
        b * x - r - r * Real.log (b * x / r) := by
      have hlog : Real.log (r / (b * x)) = -Real.log (b * x / r) := by
        rw [← Real.log_inv, inv_div]
      rw [h1_t₀, hlog]
      dsimp only [t₀]; field_simp [hx.ne']
    refine le_antisymm (gartnerEllisRateOn_le_iff.mpr fun t ht ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · have hbt : 0 < b - t := sub_pos.mpr (mem_Iio.mp ht)
      let u : ℝ := (b - t) * x / r
      have hu : 0 < u := div_pos (mul_pos hbt hx) hr
      have h1_t : 1 - t / b = (r / (b * x)) * u := by
        dsimp only [u]; field_simp [hb.ne', hx.ne', hr.ne']
      have hlog_le : Real.log (1 - t / b) ≤ -Real.log (b * x / r) + (u - 1) := by
        rw [h1_t, Real.log_mul (div_pos hr (mul_pos hb hx)).ne' hu.ne', ← Real.log_inv, inv_div]
        linarith [Real.log_le_sub_one_of_pos hu]
      have hru : r * u = (b - t) * x := by dsimp only [u]; field_simp [hr.ne']
      linarith [mul_le_mul_of_nonneg_left hlog_le hr.le]
    · exact (le_of_eq (congrArg ENNReal.ofReal heq_t₀.symm)).trans
        (le_gartnerEllisRateOn (fun t : ℝ ↦ -r * Real.log (1 - t / b)) ht₀ x)
  · push Not at hx
    refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
    lift c to ℝ≥0 using hc.ne_top
    let t : ℝ := -b * Real.exp (((c : ℝ) + 1) / r)
    have ht_nonpos : t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (exp_pos _).le
    have htD : t ∈ Iio b := mem_Iio.mpr (ht_nonpos.trans_lt hb)
    have h1_t : Real.exp (((c : ℝ) + 1) / r) < 1 - t / b := by
      have hid : 1 - t / b = 1 + Real.exp (((c : ℝ) + 1) / r) := by
        dsimp only [t]; field_simp [hb.ne']; ring
      linarith
    have hlog_gt : ((c : ℝ) + 1) / r < Real.log (1 - t / b) := by
      simpa only [Real.log_exp] using Real.log_lt_log (exp_pos _) h1_t
    have hval : (c : ℝ) + 1 < t * x - (-r * Real.log (1 - t / b)) := by
      have htx : 0 ≤ t * x := mul_nonneg_of_nonpos_of_nonpos ht_nonpos hx
      have hmul : (c : ℝ) + 1 < r * Real.log (1 - t / b) := by
        calc (c : ℝ) + 1 = r * (((c : ℝ) + 1) / r) := by field_simp [hr.ne']
          _ < r * Real.log (1 - t / b) := mul_lt_mul_of_pos_left hlog_gt hr
      linarith
    have hlt : (c : ℝ≥0∞) < ENNReal.ofReal (t * x - (-r * Real.log (1 - t / b))) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [c.coe_nonneg])).mpr (by linarith)
    exact hlt.trans_le (le_gartnerEllisRateOn (fun t : ℝ ↦ -r * Real.log (1 - t / b)) htD x)

/-- **Steep Gärtner–Ellis example on `Iio b`**: the rescaled Gamma family
`gammaMeasure ((n + 1) * r) ((n + 1) * b)` (`b > 0`, `r > 0`) at speed `((n + 1 : ℝ≥0))⁻¹`
satisfies all hypotheses of `hasLDP_of_tendsto_cgfOn` on the proper half-line `D = Iio b`,
with rate `if 0 < x then ENNReal.ofReal (b * x - r - r * log (b * x / r)) else ∞`. -/
theorem hasLDP_gammaMeasure_scaled {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ gammaMeasure (((n : ℝ) + 1) * r) (((n : ℝ) + 1) * b))
      (fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (b * x - r - r * Real.log (b * x / r)) else ∞) := by
  let ε : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℝ≥0))⁻¹
  let μ : ℕ → Measure ℝ := fun n ↦ gammaMeasure (((n : ℝ) + 1) * r) (((n : ℝ) + 1) * b)
  let Λ : ℝ → ℝ := fun t ↦ -r * Real.log (1 - t / b)
  have hprob (n : ℕ) : IsProbabilityMeasure (μ n) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)
  have hε_pos : ∀ᶠ n in atTop, 0 < ε n := Eventually.of_forall fun n ↦ by positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := NNReal.tendsto_coe.mp (by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hderiv : ∀ t ∈ Iio b, HasDerivAt Λ (r / (b - t)) t := fun t ht ↦ by
    have hbt : 0 < b - t := sub_pos.mpr (mem_Iio.mp ht)
    have h1t : 1 - t / b ≠ 0 := by
      have hid : 1 - t / b = (b - t) / b := by field_simp [hb.ne']
      rw [hid]; positivity
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s / b) (-b⁻¹) t := by
      simpa using ((hasDerivAt_id t).div_const b).const_sub (1 : ℝ)
    have hd2 := (hd1.log h1t).const_mul (-r)
    convert hd2 using 1
    field_simp [hb.ne', hbt.ne']
  have hΛ_diff : DifferentiableOn ℝ Λ (Iio b) := fun t ht ↦
    (hderiv t ht).differentiableAt.differentiableWithinAt
  have hsteep_right : BddAbove (Iio b) → ∀ M : ℝ, ∃ t ∈ Iio b, M < deriv Λ t := fun _ M ↦ by
    let m : ℝ := max M 0 + 1
    have hm : 0 < m := by positivity
    let t : ℝ := b - r / m
    have htD : t ∈ Iio b := mem_Iio.mpr (sub_lt_self b (div_pos hr hm))
    have hdt : deriv Λ t = m := by
      rw [(hderiv t htD).deriv]; dsimp only [t]; field_simp [hr.ne', hm.ne']; ring
    exact ⟨t, htD, by rw [hdt]; exact (le_max_left M 0).trans_lt (lt_add_one _)⟩
  have hsteep_left : BddBelow (Iio b) → ∀ M : ℝ, ∃ t ∈ Iio b, deriv Λ t < M := fun hbdd ↦
    absurd hbdd (not_bddBelow_Iio b)
  have hdiv (t : ℝ) (n : ℕ) : t / (ε n : ℝ) = ((n : ℝ) + 1) * t := by
    dsimp only [ε]
    simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, div_inv_eq_mul]
    ring
  have hint : ∀ t ∈ Iio b, ∀ᶠ n in atTop,
      Integrable (fun x : ℝ ↦ exp ((t / (ε n : ℝ)) * x)) (μ n) := fun t ht ↦
    Eventually.of_forall fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [hdiv t n]
      exact integrable_exp_mul_id_gammaMeasure (mul_pos hn hr) (mul_pos hn hb)
        (mul_lt_mul_of_pos_left (mem_Iio.mp ht) hn)
  have hcgf : ∀ t ∈ Iio b,
      Tendsto (fun n ↦ (ε n : ℝ) * cgf id (μ n) (t / (ε n : ℝ))) atTop (𝓝 (Λ t)) :=
    fun t ht ↦ tendsto_const_nhds.congr fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : t / (ε n : ℝ) < ((n : ℝ) + 1) * b := by
        rw [hdiv t n]; exact mul_lt_mul_of_pos_left (mem_Iio.mp ht) hn
      rw [cgf_id_gammaMeasure (mul_pos hn hr) (mul_pos hn hb) hlt, hdiv t n]
      have hfrac : ((n : ℝ) + 1) * t / (((n : ℝ) + 1) * b) = t / b := by field_simp [hn.ne']
      rw [hfrac]; dsimp only [ε, Λ]
      simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      field_simp [hn.ne']
  have hrate : gartnerEllisRateOn (Iio b) Λ =
      fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (b * x - r - r * Real.log (b * x / r)) else ∞ :=
    funext (gartnerEllisRateOn_neg_log hb hr)
  rw [← hrate]
  exact hasLDP_of_tendsto_cgfOn isOpen_Iio (convex_Iio b) (mem_Iio.mpr hb)
    hε_pos hε_tendsto hΛ_diff hsteep_right hsteep_left hint hcgf

/-- **Exponential empirical-mean LDP via the steep Gärtner–Ellis theorem**: empirical averages of
i.i.d. `expMeasure b` random variables (`b > 0`) satisfy the full LDP at speed `((n + 1 : ℝ≥0))⁻¹`
with rate `if 0 < x then ENNReal.ofReal (b * x - 1 - log (b * x)) else ∞`. -/
theorem hasLDP_empiricalMean_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : ℝ} (hb : 0 < b) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (expMeasure b) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω))
      (fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (b * x - 1 - Real.log (b * x)) else ∞) := by
  have hmap (n : ℕ) :
      P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) =
        gammaMeasure (((n : ℝ) + 1) * 1) (((n : ℝ) + 1) * b) := by
    have hsum_law : HasLaw (fun ω ↦ ∑ k ∈ Finset.range (n + 1), X k ω)
        (gammaMeasure ((n : ℝ) + 1) b) P := by
      have h := hindep.hasLaw_sum_gammaMeasure (s := Finset.range (n + 1)) hb
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun _ _ ↦ one_pos)
        (fun k _ ↦ by simpa only [expMeasure] using hlaw k)
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
        Nat.cast_one] using h
    have hcomp : (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) =
        (((n : ℝ) + 1)⁻¹ * ·) ∘ (fun ω ↦ ∑ k ∈ Finset.range (n + 1), X k ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
      hsum_law.aemeasurable, hsum_law.map_eq,
      gammaMeasure_map_const_mul (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
    congr 1
    · ring
    · rw [div_inv_eq_mul, mul_comm]
  simpa only [hmap, one_mul, div_one] using hasLDP_gammaMeasure_scaled hb one_pos

end Witnesses

end ProbabilityTheory

end
