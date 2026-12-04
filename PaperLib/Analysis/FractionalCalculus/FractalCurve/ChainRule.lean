module

public import PaperLib.Analysis.FractionalCalculus.FractalCurve.Derivative
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chain, Product, Special-Function, and Linearity Rules in Fractal Curve Calculus

Algebraic differentiation rules, general and classical chain rules, elementary special-function
differentiation rules, linearity of the Darboux $\mathfrak{F}^\alpha$-integral, and the
staircase change-of-variables formula reducing $\mathfrak{F}^\alpha$-integrals of compositions
$g \circ J$ to classical interval integrals.

## Main declarations

- `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.mul`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.mul_of_injOn`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_mul`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.inv`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.inv_of_injOn`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_inv`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.div`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.div_of_injOn`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_div`:
  product, reciprocal, and quotient rules for curve-domain $\mathfrak{F}^\alpha$-differentiation.
- `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.comp`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.comp_of_hasDerivAt_staircase`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_comp`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.comp_hasDerivAt`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.comp_hasDerivAt_of_injOn`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_comp_hasDerivAt`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.exp`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_exp`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.log`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_log`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.rpow_const`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_rpow_const`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.sin`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_sin`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.cos`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_cos`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.sqrt`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_sqrt`:
  general two-staircase chain rule, classical outer-derivative chain rule, and rules for
  $\exp$, $\log$, real powers, $\sin$, $\cos$, and $\sqrt{\cdot}$.
- `PaperLib.FractalCurveCalculus.isFIntegrableOn_neg`,
  `PaperLib.FractalCurveCalculus.fIntegral_neg`,
  `PaperLib.FractalCurveCalculus.isFIntegrableOn_const_smul`,
  `PaperLib.FractalCurveCalculus.fIntegral_const_smul`,
  `PaperLib.FractalCurveCalculus.isFIntegrableOn_add`,
  `PaperLib.FractalCurveCalculus.fIntegral_add`,
  `PaperLib.FractalCurveCalculus.isFIntegrableOn_sub`,
  `PaperLib.FractalCurveCalculus.fIntegral_sub`,
  `PaperLib.FractalCurveCalculus.fIntegral_mono`,
  `PaperLib.FractalCurveCalculus.fIntegral_comp_staircase_eq_intervalIntegral`,
  `PaperLib.FractalCurveCalculus.fIntegral_comp_staircaseFunction_eq_intervalIntegral`:
  linearity, monotonicity, and staircase substitution into classical interval integrals.
-/

public section

open Filter Set
open scoped Topology Interval

namespace PaperLib.FractalCurveCalculus

/-! ### Product, reciprocal, and quotient rules -/

section ProductQuotient

variable {X : Type*} [SeminormedAddCommGroup X]

private lemma tendsto_of_isFContinuousAt_staircase {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X}
    (hfc : IsFContinuousAt F f θ) :
    Tendsto f (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ) (𝓝 (f θ)) :=
  (isFContinuousAt_iff_continuousWithinAt.mp hfc).tendsto.mono_left
    (nhdsWithin_mono θ fun _ h ↦ h.1)

/-- Product rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.mul {F : Set X} {J : X → ℝ} {f g : X → ℝ} {θ : X} {d₁ d₂ : ℝ}
    (hf : HasFDerivCurveAt F J f θ d₁) (hg : HasFDerivCurveAt F J g θ d₂)
    (hfc : IsFContinuousAt F f θ) (hgc : IsFContinuousAt F g θ) :
    HasFDerivCurveAt F J (fun θ' ↦ f θ' * g θ') θ (d₁ * g θ + f θ * d₂) := by
  rw [hasFDerivCurveAt_iff_tendsto] at hf hg ⊢
  simp only [smul_eq_mul] at hf hg ⊢
  have hf_lim := tendsto_of_isFContinuousAt_staircase (J := J) hfc
  have hg_lim := tendsto_of_isFContinuousAt_staircase (J := J) hgc
  have hcomb :
      Tendsto (fun θ' ↦
        (((J θ' - J θ)⁻¹ * (f θ' - f θ)) * g θ' + f θ' * ((J θ' - J θ)⁻¹ * (g θ' - g θ)) +
          ((J θ' - J θ)⁻¹ * (f θ' - f θ)) * g θ + f θ * ((J θ' - J θ)⁻¹ * (g θ' - g θ))) / 2)
        (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ)
        (𝓝 ((d₁ * g θ + f θ * d₂ + d₁ * g θ + f θ * d₂) / 2)) :=
    ((((hf.mul hg_lim).add (hf_lim.mul hg)).add (hf.mul tendsto_const_nhds)).add
      (tendsto_const_nhds.mul hg)).div_const 2
  have hlim_eq :
      (d₁ * g θ + f θ * d₂ + d₁ * g θ + f θ * d₂) / 2 = d₁ * g θ + f θ * d₂ := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr fun θ' ↦ ?_
  ring

/-- Product rule for curve-domain $\mathfrak{F}^\alpha$-differentiation when `J` is continuous and
injective on `F` at `θ ∈ F`, inferring $\mathfrak{F}$-continuity automatically. -/
theorem HasFDerivCurveAt.mul_of_injOn {F : Set X} {J : X → ℝ} {f g : X → ℝ} {θ : X} {d₁ d₂ : ℝ}
    (hf : HasFDerivCurveAt F J f θ d₁) (hg : HasFDerivCurveAt F J g θ d₂)
    (hJcont : ContinuousWithinAt J F θ) (hJinj : Set.InjOn J F) (hθ : θ ∈ F) :
    HasFDerivCurveAt F J (fun θ' ↦ f θ' * g θ') θ (d₁ * g θ + f θ * d₂) :=
  hf.mul hg (hf.isFContinuousAt_of_injOn hJcont hJinj hθ)
    (hg.isFContinuousAt_of_injOn hJcont hJinj hθ)

/-- Product rule for `fDerivCurve` at a staircase accumulation point. -/
theorem fDerivCurve_mul {F : Set X} {J : X → ℝ} {f g : X → ℝ} {θ : X} {d₁ d₂ : ℝ}
    (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hf : HasFDerivCurveAt F J f θ d₁) (hg : HasFDerivCurveAt F J g θ d₂)
    (hfc : IsFContinuousAt F f θ) (hgc : IsFContinuousAt F g θ) :
    fDerivCurve F J (fun θ' ↦ f θ' * g θ') θ =
      fDerivCurve F J f θ * g θ + f θ * fDerivCurve F J g θ := by
  have := hacc
  rw [hf.fDerivCurve_eq, hg.fDerivCurve_eq, (hf.mul hg hfc hgc).fDerivCurve_eq]

/-- Product rule for `fDerivCurve` when `J` is continuous and injective on `F` at `θ ∈ F`. -/
theorem fDerivCurve_mul_of_injOn {F : Set X} {J : X → ℝ} {f g : X → ℝ} {θ : X} {d₁ d₂ : ℝ}
    (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hf : HasFDerivCurveAt F J f θ d₁) (hg : HasFDerivCurveAt F J g θ d₂)
    (hJcont : ContinuousWithinAt J F θ) (hJinj : Set.InjOn J F) (hθ : θ ∈ F) :
    fDerivCurve F J (fun θ' ↦ f θ' * g θ') θ =
      fDerivCurve F J f θ * g θ + f θ * fDerivCurve F J g θ :=
  fDerivCurve_mul hacc hf hg (hf.isFContinuousAt_of_injOn hJcont hJinj hθ)
    (hg.isFContinuousAt_of_injOn hJcont hJinj hθ)

/-- Reciprocal rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.inv {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) (hf0 : f θ ≠ 0) :
    HasFDerivCurveAt F J (fun θ' ↦ (f θ')⁻¹) θ (-d / (f θ) ^ 2) := by
  rw [hasFDerivCurveAt_iff_tendsto] at hf ⊢
  simp only [smul_eq_mul] at hf ⊢
  have hf_lim := tendsto_of_isFContinuousAt_staircase (J := J) hfc
  have hprod_ne : f θ * f θ ≠ 0 := mul_ne_zero hf0 hf0
  have hprod_tendsto :
      Tendsto (fun θ' ↦ (f θ' * f θ)⁻¹) (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ) (𝓝 ((f θ * f θ)⁻¹)) :=
    (hf_lim.mul tendsto_const_nhds).inv₀ hprod_ne
  have hlim :
      Tendsto (fun θ' ↦ -(((J θ' - J θ)⁻¹ * (f θ' - f θ)) * (f θ' * f θ)⁻¹))
        (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ) (𝓝 (-(d * (f θ * f θ)⁻¹))) :=
    (hf.mul hprod_tendsto).neg
  have hval : -(d * (f θ * f θ)⁻¹) = -d / (f θ) ^ 2 := by
    rw [sq, ← div_eq_mul_inv, neg_div]
  rw [hval] at hlim
  have hev_ne : ∀ᶠ θ' in 𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ, f θ' ≠ 0 :=
    hf_lim.eventually (isOpen_ne.mem_nhds hf0)
  refine hlim.congr' ?_
  filter_upwards [hev_ne] with θ' hθ'
  field_simp [hθ', hf0]
  ring

/-- Reciprocal rule for curve-domain $\mathfrak{F}^\alpha$-differentiation when `J` is continuous
and injective on `F` at `θ ∈ F`. -/
theorem HasFDerivCurveAt.inv_of_injOn {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hf : HasFDerivCurveAt F J f θ d) (hf0 : f θ ≠ 0)
    (hJcont : ContinuousWithinAt J F θ) (hJinj : Set.InjOn J F) (hθ : θ ∈ F) :
    HasFDerivCurveAt F J (fun θ' ↦ (f θ')⁻¹) θ (-d / (f θ) ^ 2) :=
  hf.inv (hf.isFContinuousAt_of_injOn hJcont hJinj hθ) hf0

/-- Reciprocal rule for `fDerivCurve` at a staircase accumulation point. -/
theorem fDerivCurve_inv {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) (hf0 : f θ ≠ 0) :
    fDerivCurve F J (fun θ' ↦ (f θ')⁻¹) θ = -fDerivCurve F J f θ / (f θ) ^ 2 := by
  have := hacc
  rw [hf.fDerivCurve_eq, (hf.inv hfc hf0).fDerivCurve_eq]

/-- Quotient rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.div {F : Set X} {J : X → ℝ} {f g : X → ℝ} {θ : X} {d₁ d₂ : ℝ}
    (hf : HasFDerivCurveAt F J f θ d₁) (hg : HasFDerivCurveAt F J g θ d₂)
    (hfc : IsFContinuousAt F f θ) (hgc : IsFContinuousAt F g θ) (hg0 : g θ ≠ 0) :
    HasFDerivCurveAt F J (fun θ' ↦ f θ' / g θ') θ ((d₁ * g θ - f θ * d₂) / (g θ) ^ 2) := by
  have hgc_inv : IsFContinuousAt F (fun θ' ↦ (g θ')⁻¹) θ :=
    isFContinuousAt_iff_continuousWithinAt.mpr
      ((isFContinuousAt_iff_continuousWithinAt.mp hgc).inv₀ hg0)
  have hmul := hf.mul (hg.inv hgc hg0) hfc hgc_inv
  have hval : d₁ * (g θ)⁻¹ + f θ * (-d₂ / (g θ) ^ 2) = (d₁ * g θ - f θ * d₂) / (g θ) ^ 2 := by
    field_simp [hg0]
    ring
  rw [hval] at hmul
  simpa only [div_eq_mul_inv] using hmul

/-- Quotient rule for curve-domain $\mathfrak{F}^\alpha$-differentiation when `J` is continuous and
injective on `F` at `θ ∈ F`. -/
theorem HasFDerivCurveAt.div_of_injOn {F : Set X} {J : X → ℝ} {f g : X → ℝ} {θ : X} {d₁ d₂ : ℝ}
    (hf : HasFDerivCurveAt F J f θ d₁) (hg : HasFDerivCurveAt F J g θ d₂) (hg0 : g θ ≠ 0)
    (hJcont : ContinuousWithinAt J F θ) (hJinj : Set.InjOn J F) (hθ : θ ∈ F) :
    HasFDerivCurveAt F J (fun θ' ↦ f θ' / g θ') θ ((d₁ * g θ - f θ * d₂) / (g θ) ^ 2) :=
  hf.div hg (hf.isFContinuousAt_of_injOn hJcont hJinj hθ)
    (hg.isFContinuousAt_of_injOn hJcont hJinj hθ) hg0

/-- Quotient rule for `fDerivCurve` at a staircase accumulation point. -/
theorem fDerivCurve_div {F : Set X} {J : X → ℝ} {f g : X → ℝ} {θ : X} {d₁ d₂ : ℝ}
    (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hf : HasFDerivCurveAt F J f θ d₁) (hg : HasFDerivCurveAt F J g θ d₂)
    (hfc : IsFContinuousAt F f θ) (hgc : IsFContinuousAt F g θ) (hg0 : g θ ≠ 0) :
    fDerivCurve F J (fun θ' ↦ f θ' / g θ') θ =
      (fDerivCurve F J f θ * g θ - f θ * fDerivCurve F J g θ) / (g θ) ^ 2 := by
  have := hacc
  rw [hf.fDerivCurve_eq, hg.fDerivCurve_eq, (hf.div hg hfc hgc hg0).fDerivCurve_eq]

end ProductQuotient

/-! ### Chain rules and special-function differentiation -/

section ChainRule

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

private lemma norm_sub_mul_le_of_hasDerivAt {g : ℝ → ℝ} {y₀ d₂ ε : ℝ}
    (hg : HasDerivAt g d₂ y₀) (hε : 0 < ε) :
    ∃ η > 0, ∀ y : ℝ, |y - y₀| < η → |g y - g y₀ - d₂ * (y - y₀)| ≤ ε * |y - y₀| := by
  have hslope := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hg) ε hε
  obtain ⟨η, hη, hlt⟩ := hslope
  refine ⟨η, hη, fun y hy ↦ ?_⟩
  by_cases hyeq : y = y₀
  · simp [hyeq]
  · have hq := hlt hyeq (by simpa only [Real.dist_eq] using hy)
    simp only [slope_def_field, Real.dist_eq] at hq
    have hfac : g y - g y₀ - d₂ * (y - y₀) = (y - y₀) * ((g y - g y₀) / (y - y₀) - d₂) := by
      have hne : y - y₀ ≠ 0 := sub_ne_zero.mpr hyeq
      field_simp [hne]
    rw [hfac, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hq.le (abs_nonneg _)

/-- General two-staircase chain rule for curve-domain $\mathfrak{F}^\alpha$-differentiation:
if `J₂ ∘ f` has $\mathfrak{F}^\alpha$-derivative `d₁` at `θ` with respect to `J₁` and `g` has
$\mathfrak{F}^\beta$-derivative `d₂` at `f θ` with respect to `J₂`, where `f` maps `F₁` into
`F₂`, is continuous within `F₁` at `θ`, and is injective on the `J₂`-fiber of `f θ` in `F₁`, then
`g ∘ f` has $\mathfrak{F}^\alpha$-derivative `d₂ * d₁` at `θ` with respect to `J₁`. -/
theorem HasFDerivCurveAt.comp {F₁ : Set X} {J₁ : X → ℝ} {f : X → Y} {F₂ : Set Y} {J₂ : Y → ℝ}
    {g : Y → ℝ} {θ : X} {d₁ d₂ : ℝ}
    (hf : HasFDerivCurveAt F₁ J₁ (J₂ ∘ f) θ d₁) (hg : HasFDerivCurveAt F₂ J₂ g (f θ) d₂)
    (hmaps : Set.MapsTo f F₁ F₂) (hfcont : ContinuousWithinAt f F₁ θ)
    (hfiber : ∀ θ' ∈ F₁, J₂ (f θ') = J₂ (f θ) → f θ' = f θ) :
    HasFDerivCurveAt F₁ J₁ (g ∘ f) θ (d₂ * d₁) := by
  by_cases hcol : ∀ δ > 0, ∃ θ' ∈ F₁, J₁ θ' ≠ J₁ θ ∧ ‖θ' - θ‖ < δ ∧ J₂ (f θ') = J₂ (f θ)
  · have hd₁ : d₁ = 0 := by
      rw [← norm_le_zero_iff, Real.norm_eq_abs]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hq⟩ := hasFDerivCurveAt_iff.mp hf ε hε
      obtain ⟨θ', hθ', hJ₁, hdist, hJ₂⟩ := hcol δ hδ
      have hres := hq θ' hθ' hJ₁ hdist
      simp only [Function.comp_apply, hJ₂, sub_self, smul_zero, zero_sub, norm_neg,
        Real.norm_eq_abs] at hres
      linarith
    rw [hd₁, mul_zero, hasFDerivCurveAt_iff]
    intro ε hε
    have hM : 0 < |d₂| + 1 := by linarith [abs_nonneg d₂]
    obtain ⟨δ₁, hδ₁, hq₁⟩ := hasFDerivCurveAt_iff.mp hf (ε / (|d₂| + 1)) (div_pos hε hM)
    obtain ⟨δ₂, hδ₂, hq₂⟩ := hasFDerivCurveAt_iff.mp hg 1 one_pos
    obtain ⟨δ₃, hδ₃, hf_close⟩ := Metric.continuousWithinAt_iff.mp hfcont δ₂ hδ₂
    refine ⟨min δ₁ δ₃, lt_min hδ₁ hδ₃, fun θ' hθ' hJ₁ hdist ↦ ?_⟩
    simp only [Function.comp_apply, smul_eq_mul, Real.norm_eq_abs, sub_zero]
    by_cases hJ₂ : J₂ (f θ') = J₂ (f θ)
    · rw [hfiber θ' hθ' hJ₂, sub_self, mul_zero, abs_zero]
      exact hε
    · have hf_dist : dist (f θ') (f θ) < δ₂ := by
        refine hf_close hθ' ?_
        rw [dist_eq_norm]
        exact hdist.trans_le (min_le_right _ _)
      have h2 := hq₂ (f θ') (hmaps hθ') hJ₂ (by simpa only [dist_eq_norm] using hf_dist)
      simp only [smul_eq_mul, Real.norm_eq_abs] at h2
      have h2_bound : |(J₂ (f θ') - J₂ (f θ))⁻¹ * (g (f θ') - g (f θ))| ≤ |d₂| + 1 := by
        have htri := abs_sub_abs_le_abs_sub
          ((J₂ (f θ') - J₂ (f θ))⁻¹ * (g (f θ') - g (f θ))) d₂
        linarith
      have h1 := hq₁ θ' hθ' hJ₁ (hdist.trans_le (min_le_left _ _))
      simp only [Function.comp_apply, hd₁, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h1
      have hfac :
          (J₁ θ' - J₁ θ)⁻¹ * (g (f θ') - g (f θ)) =
            ((J₂ (f θ') - J₂ (f θ))⁻¹ * (g (f θ') - g (f θ))) *
              ((J₁ θ' - J₁ θ)⁻¹ * (J₂ (f θ') - J₂ (f θ))) := by
        field_simp [sub_ne_zero.mpr hJ₁, sub_ne_zero.mpr hJ₂]
      rw [hfac, abs_mul]
      calc
        |(J₂ (f θ') - J₂ (f θ))⁻¹ * (g (f θ') - g (f θ))| *
            |(J₁ θ' - J₁ θ)⁻¹ * (J₂ (f θ') - J₂ (f θ))|
          ≤ (|d₂| + 1) * |(J₁ θ' - J₁ θ)⁻¹ * (J₂ (f θ') - J₂ (f θ))| := by gcongr
        _ < (|d₂| + 1) * (ε / (|d₂| + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε hM.ne'
  · push Not at hcol
    obtain ⟨δ₀, hδ₀, hne_J₂⟩ := hcol
    rw [hasFDerivCurveAt_iff_tendsto] at hf hg ⊢
    simp only [Function.comp_apply, smul_eq_mul] at hf hg ⊢
    have hf_lim :
        Tendsto f (𝓝[{θ' ∈ F₁ | J₁ θ' ≠ J₁ θ}] θ) (𝓝[{y ∈ F₂ | J₂ y ≠ J₂ (f θ)}] (f θ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f
        (hfcont.tendsto.mono_left (nhdsWithin_mono θ fun _ h ↦ h.1)) ?_
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨δ₀, hδ₀, fun θ' hdist hmem ↦ ⟨hmaps hmem.1, ?_⟩⟩
      exact hne_J₂ θ' hmem.1 hmem.2 (by simpa only [dist_eq_norm] using hdist)
    have hev_J₂ : ∀ᶠ θ' in 𝓝[{θ' ∈ F₁ | J₁ θ' ≠ J₁ θ}] θ, J₂ (f θ') ≠ J₂ (f θ) := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      exact ⟨δ₀, hδ₀, fun θ' hdist hmem ↦
        hne_J₂ θ' hmem.1 hmem.2 (by simpa only [dist_eq_norm] using hdist)⟩
    refine ((hg.comp hf_lim).mul hf).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_J₂] with θ' hmem hJ₂
    simp only [Function.comp_apply]
    field_simp [sub_ne_zero.mpr hmem.2, sub_ne_zero.mpr hJ₂]

/-- Chain rule for `fDerivCurve` under two staircases at accumulation points of `J₁` and `J₂`. -/
theorem fDerivCurve_comp {F₁ : Set X} {J₁ : X → ℝ} {f : X → Y} {F₂ : Set Y} {J₂ : Y → ℝ}
    {g : Y → ℝ} {θ : X} {d₁ d₂ : ℝ}
    (hacc₁ : (𝓝[{θ' ∈ F₁ | J₁ θ' ≠ J₁ θ}] θ).NeBot)
    (hacc₂ : (𝓝[{y ∈ F₂ | J₂ y ≠ J₂ (f θ)}] (f θ)).NeBot)
    (hf : HasFDerivCurveAt F₁ J₁ (J₂ ∘ f) θ d₁) (hg : HasFDerivCurveAt F₂ J₂ g (f θ) d₂)
    (hmaps : Set.MapsTo f F₁ F₂) (hfcont : ContinuousWithinAt f F₁ θ)
    (hfiber : ∀ θ' ∈ F₁, J₂ (f θ') = J₂ (f θ) → f θ' = f θ) :
    fDerivCurve F₁ J₁ (g ∘ f) θ =
      fDerivCurve F₂ J₂ g (f θ) * fDerivCurve F₁ J₁ (J₂ ∘ f) θ := by
  have := hacc₁
  have := hacc₂
  rw [hf.fDerivCurve_eq, hg.fDerivCurve_eq, (hf.comp hg hmaps hfcont hfiber).fDerivCurve_eq]

/-- Chain rule when the outer map `g : ℝ → ℝ` is classically differentiable at `f θ` and `f` is
$\mathfrak{F}$-continuous at `θ`. -/
theorem HasFDerivCurveAt.comp_hasDerivAt {F : Set X} {J : X → ℝ} {f : X → ℝ} {g : ℝ → ℝ}
    {θ : X} {d₁ d₂ : ℝ}
    (hg : HasDerivAt g d₂ (f θ)) (hf : HasFDerivCurveAt F J f θ d₁)
    (hfc : IsFContinuousAt F f θ) :
    HasFDerivCurveAt F J (g ∘ f) θ (d₂ * d₁) := by
  rw [hasFDerivCurveAt_iff]
  intro ε hε
  have hM₁ : 0 < |d₂| + 1 := by linarith [abs_nonneg d₂]
  have hM₂ : 0 < |d₁| + 1 := by linarith [abs_nonneg d₁]
  obtain ⟨η, hη, hg_lin⟩ := norm_sub_mul_le_of_hasDerivAt hg (div_pos hε (mul_pos two_pos hM₂))
  obtain ⟨δ₁, hδ₁, hf_close⟩ := hasFLimitAt_iff.mp (isFContinuousAt_iff.mp hfc) η hη
  obtain ⟨δ₂, hδ₂, hq₁⟩ := hasFDerivCurveAt_iff.mp hf (min 1 (ε / (2 * (|d₂| + 1))))
    (lt_min zero_lt_one (div_pos hε (mul_pos two_pos hM₁)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ' hθ' hJ hdist ↦ ?_⟩
  simp only [Function.comp_apply, smul_eq_mul, Real.norm_eq_abs]
  have hf_lt : |f θ' - f θ| < η := by
    simpa only [Real.norm_eq_abs] using hf_close θ' hθ' (hdist.trans_le (min_le_left _ _))
  have hq_err := hq₁ θ' hθ' hJ (hdist.trans_le (min_le_right _ _))
  simp only [smul_eq_mul, Real.norm_eq_abs] at hq_err
  have hq_err₁ : |(J θ' - J θ)⁻¹ * (f θ' - f θ) - d₁| < 1 :=
    hq_err.trans_le (min_le_left _ _)
  have hq_err₂ : |(J θ' - J θ)⁻¹ * (f θ' - f θ) - d₁| < ε / (2 * (|d₂| + 1)) :=
    hq_err.trans_le (min_le_right _ _)
  have hq_bound : |(J θ' - J θ)⁻¹ * (f θ' - f θ)| ≤ |d₁| + 1 := by
    have htri := abs_sub_abs_le_abs_sub ((J θ' - J θ)⁻¹ * (f θ' - f θ)) d₁
    linarith
  have hsplit :
      (J θ' - J θ)⁻¹ * (g (f θ') - g (f θ)) - d₂ * d₁ =
        (J θ' - J θ)⁻¹ * (g (f θ') - g (f θ) - d₂ * (f θ' - f θ)) +
          d₂ * ((J θ' - J θ)⁻¹ * (f θ' - f θ) - d₁) := by ring
  rw [hsplit]
  have hterm₁ :
      |(J θ' - J θ)⁻¹ * (g (f θ') - g (f θ) - d₂ * (f θ' - f θ))| ≤ ε / 2 := by
    rw [abs_mul]
    calc
      |(J θ' - J θ)⁻¹| * |g (f θ') - g (f θ) - d₂ * (f θ' - f θ)|
        ≤ |(J θ' - J θ)⁻¹| * (ε / (2 * (|d₁| + 1)) * |f θ' - f θ|) := by
          gcongr
          exact hg_lin (f θ') hf_lt
      _ = ε / (2 * (|d₁| + 1)) * |(J θ' - J θ)⁻¹ * (f θ' - f θ)| := by
          rw [abs_mul]; ring
      _ ≤ ε / (2 * (|d₁| + 1)) * (|d₁| + 1) := by gcongr
      _ = ε / 2 := by field_simp [hM₂.ne']
  have hterm₂ : |d₂ * ((J θ' - J θ)⁻¹ * (f θ' - f θ) - d₁)| < ε / 2 := by
    rw [abs_mul]
    calc
      |d₂| * |(J θ' - J θ)⁻¹ * (f θ' - f θ) - d₁|
        ≤ (|d₂| + 1) * |(J θ' - J θ)⁻¹ * (f θ' - f θ) - d₁| := by gcongr; linarith
      _ < (|d₂| + 1) * (ε / (2 * (|d₂| + 1))) := by gcongr
      _ = ε / 2 := by field_simp [hM₁.ne']
  calc
    |(J θ' - J θ)⁻¹ * (g (f θ') - g (f θ) - d₂ * (f θ' - f θ)) +
        d₂ * ((J θ' - J θ)⁻¹ * (f θ' - f θ) - d₁)|
      ≤ |(J θ' - J θ)⁻¹ * (g (f θ') - g (f θ) - d₂ * (f θ' - f θ))| +
          |d₂ * ((J θ' - J θ)⁻¹ * (f θ' - f θ) - d₁)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Two-staircase chain rule when `f : X → ℝ` has $\mathfrak{F}^\alpha$-derivative `d₁` at `θ`
and `J₂ : ℝ → ℝ` is classically differentiable at `f θ` with derivative `c`. -/
theorem HasFDerivCurveAt.comp_of_hasDerivAt_staircase {F₁ : Set X} {J₁ : X → ℝ} {f : X → ℝ}
    {F₂ : Set ℝ} {J₂ : ℝ → ℝ} {g : ℝ → ℝ} {θ : X} {d₁ d₂ c : ℝ}
    (hf : HasFDerivCurveAt F₁ J₁ f θ d₁) (hfc : IsFContinuousAt F₁ f θ)
    (hJ₂ : HasDerivAt J₂ c (f θ)) (hg : HasFDerivCurveAt F₂ J₂ g (f θ) d₂)
    (hmaps : Set.MapsTo f F₁ F₂)
    (hfiber : ∀ θ' ∈ F₁, J₂ (f θ') = J₂ (f θ) → f θ' = f θ) :
    HasFDerivCurveAt F₁ J₁ (g ∘ f) θ (d₂ * (c * d₁)) :=
  (hf.comp_hasDerivAt hJ₂ hfc).comp hg hmaps
    (isFContinuousAt_iff_continuousWithinAt.mp hfc) hfiber

/-- Classical outer-derivative chain rule when `J` is continuous and injective on `F` at `θ ∈ F`. -/
theorem HasFDerivCurveAt.comp_hasDerivAt_of_injOn {F : Set X} {J : X → ℝ} {f : X → ℝ} {g : ℝ → ℝ}
    {θ : X} {d₁ d₂ : ℝ}
    (hg : HasDerivAt g d₂ (f θ)) (hf : HasFDerivCurveAt F J f θ d₁)
    (hJcont : ContinuousWithinAt J F θ) (hJinj : Set.InjOn J F) (hθ : θ ∈ F) :
    HasFDerivCurveAt F J (g ∘ f) θ (d₂ * d₁) :=
  hf.comp_hasDerivAt hg (hf.isFContinuousAt_of_injOn hJcont hJinj hθ)

/-- Classical outer-derivative chain rule for `fDerivCurve` at a staircase accumulation point. -/
theorem fDerivCurve_comp_hasDerivAt {F : Set X} {J : X → ℝ} {f : X → ℝ} {g : ℝ → ℝ}
    {θ : X} {d₁ : ℝ} (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hg : DifferentiableAt ℝ g (f θ)) (hf : HasFDerivCurveAt F J f θ d₁)
    (hfc : IsFContinuousAt F f θ) :
    fDerivCurve F J (g ∘ f) θ = deriv g (f θ) * fDerivCurve F J f θ := by
  have := hacc
  rw [hf.fDerivCurve_eq, (hf.comp_hasDerivAt hg.hasDerivAt hfc).fDerivCurve_eq]

/-- Exponential rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.exp {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) :
    HasFDerivCurveAt F J (fun θ' ↦ Real.exp (f θ')) θ (Real.exp (f θ) * d) :=
  hf.comp_hasDerivAt (Real.hasDerivAt_exp (f θ)) hfc

/-- Exponential rule for `fDerivCurve` at a staircase accumulation point. -/
theorem fDerivCurve_exp {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) :
    fDerivCurve F J (fun θ' ↦ Real.exp (f θ')) θ = Real.exp (f θ) * fDerivCurve F J f θ := by
  have := hacc
  rw [hf.fDerivCurve_eq, (hf.exp hfc).fDerivCurve_eq]

/-- Logarithm rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.log {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) (hf0 : f θ ≠ 0) :
    HasFDerivCurveAt F J (fun θ' ↦ Real.log (f θ')) θ (d / f θ) := by
  have h := hf.comp_hasDerivAt (Real.hasDerivAt_log hf0) hfc
  rwa [inv_mul_eq_div] at h

/-- Logarithm rule for `fDerivCurve` at a staircase accumulation point. -/
theorem fDerivCurve_log {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) (hf0 : f θ ≠ 0) :
    fDerivCurve F J (fun θ' ↦ Real.log (f θ')) θ = fDerivCurve F J f θ / f θ := by
  have := hacc
  rw [hf.fDerivCurve_eq, (hf.log hfc hf0).fDerivCurve_eq]

/-- Real-power rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.rpow_const {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d p : ℝ}
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) (hp : f θ ≠ 0 ∨ 1 ≤ p) :
    HasFDerivCurveAt F J (fun θ' ↦ f θ' ^ p) θ (p * f θ ^ (p - 1) * d) :=
  hf.comp_hasDerivAt (Real.hasDerivAt_rpow_const hp) hfc

/-- Real-power rule for `fDerivCurve` at a staircase accumulation point. -/
theorem fDerivCurve_rpow_const {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d p : ℝ}
    (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) (hp : f θ ≠ 0 ∨ 1 ≤ p) :
    fDerivCurve F J (fun θ' ↦ f θ' ^ p) θ = p * f θ ^ (p - 1) * fDerivCurve F J f θ := by
  have := hacc
  rw [hf.fDerivCurve_eq, (hf.rpow_const hfc hp).fDerivCurve_eq]

/-- Sine rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.sin {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) :
    HasFDerivCurveAt F J (fun θ' ↦ Real.sin (f θ')) θ (Real.cos (f θ) * d) :=
  hf.comp_hasDerivAt (Real.hasDerivAt_sin (f θ)) hfc

/-- Sine rule for `fDerivCurve` at a staircase accumulation point. -/
theorem fDerivCurve_sin {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) :
    fDerivCurve F J (fun θ' ↦ Real.sin (f θ')) θ = Real.cos (f θ) * fDerivCurve F J f θ := by
  have := hacc
  rw [hf.fDerivCurve_eq, (hf.sin hfc).fDerivCurve_eq]

/-- Cosine rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.cos {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) :
    HasFDerivCurveAt F J (fun θ' ↦ Real.cos (f θ')) θ (-Real.sin (f θ) * d) :=
  hf.comp_hasDerivAt (Real.hasDerivAt_cos (f θ)) hfc

/-- Cosine rule for `fDerivCurve` at a staircase accumulation point. -/
theorem fDerivCurve_cos {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) :
    fDerivCurve F J (fun θ' ↦ Real.cos (f θ')) θ = -Real.sin (f θ) * fDerivCurve F J f θ := by
  have := hacc
  rw [hf.fDerivCurve_eq, (hf.cos hfc).fDerivCurve_eq]

/-- Square-root rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.sqrt {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) (hf0 : f θ ≠ 0) :
    HasFDerivCurveAt F J (fun θ' ↦ Real.sqrt (f θ')) θ (d / (2 * Real.sqrt (f θ))) := by
  have h := hf.comp_hasDerivAt (Real.hasDerivAt_sqrt hf0) hfc
  rwa [one_div, inv_mul_eq_div] at h

/-- Square-root rule for `fDerivCurve` at a staircase accumulation point. -/
theorem fDerivCurve_sqrt {F : Set X} {J : X → ℝ} {f : X → ℝ} {θ : X} {d : ℝ}
    (hacc : (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot)
    (hf : HasFDerivCurveAt F J f θ d) (hfc : IsFContinuousAt F f θ) (hf0 : f θ ≠ 0) :
    fDerivCurve F J (fun θ' ↦ Real.sqrt (f θ')) θ =
      fDerivCurve F J f θ / (2 * Real.sqrt (f θ)) := by
  have := hacc
  rw [hf.fDerivCurve_eq, (hf.sqrt hfc hf0).fDerivCurve_eq]

end ChainRule

/-! ### Linearity, monotonicity, and staircase substitution for `fIntegral` -/

section IntegralLinearity

variable {n : ℕ}

private lemma bddBelow_image_const_mul_of_nonneg {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b c : ℝ} (hc : 0 ≤ c)
    (hlo : BddBelow (f '' curveSection u a b)) :
    BddBelow ((fun θ ↦ c * f θ) '' curveSection u a b) := by
  obtain ⟨m, hm⟩ := hlo
  refine ⟨c * m, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact mul_le_mul_of_nonneg_left (hm ⟨θ, hθ, rfl⟩) hc

private lemma bddAbove_image_const_mul_of_nonneg {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b c : ℝ} (hc : 0 ≤ c)
    (hhi : BddAbove (f '' curveSection u a b)) :
    BddAbove ((fun θ ↦ c * f θ) '' curveSection u a b) := by
  obtain ⟨M, hM⟩ := hhi
  refine ⟨c * M, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact mul_le_mul_of_nonneg_left (hM ⟨θ, hθ, rfl⟩) hc

private lemma bddBelow_image_neg {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    (hhi : BddAbove (f '' curveSection u a b)) :
    BddBelow ((fun θ ↦ -f θ) '' curveSection u a b) := by
  obtain ⟨M, hM⟩ := hhi
  refine ⟨-M, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact neg_le_neg (hM ⟨θ, hθ, rfl⟩)

private lemma bddAbove_image_neg {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    (hlo : BddBelow (f '' curveSection u a b)) :
    BddAbove ((fun θ ↦ -f θ) '' curveSection u a b) := by
  obtain ⟨m, hm⟩ := hlo
  refine ⟨-m, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact neg_le_neg (hm ⟨θ, hθ, rfl⟩)

private lemma upperCurveBound_const_mul_of_pos {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {t₁ t₂ c : ℝ} (ht : t₁ ≤ t₂) (hc : 0 < c)
    (hhi : BddAbove (f '' curveSection u t₁ t₂)) :
    upperCurveBound u (fun θ ↦ c * f θ) t₁ t₂ = c * upperCurveBound u f t₁ t₂ := by
  refine le_antisymm ?_ ?_
  · exact upperCurveBound_le ht fun θ hθ ↦
      mul_le_mul_of_nonneg_left (le_upperCurveBound hhi hθ) hc.le
  · rw [mul_comm, ← le_div_iff₀ hc]
    refine upperCurveBound_le ht fun θ hθ ↦ ?_
    rw [le_div_iff₀ hc, mul_comm]
    exact le_upperCurveBound (bddAbove_image_const_mul_of_nonneg hc.le hhi) hθ

private lemma lowerCurveBound_const_mul_of_pos {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {t₁ t₂ c : ℝ} (ht : t₁ ≤ t₂) (hc : 0 < c)
    (hlo : BddBelow (f '' curveSection u t₁ t₂)) :
    lowerCurveBound u (fun θ ↦ c * f θ) t₁ t₂ = c * lowerCurveBound u f t₁ t₂ := by
  refine le_antisymm ?_ ?_
  · rw [mul_comm, ← div_le_iff₀ hc]
    refine le_lowerCurveBound ht fun θ hθ ↦ ?_
    rw [div_le_iff₀ hc, mul_comm]
    exact lowerCurveBound_le (bddBelow_image_const_mul_of_nonneg hc.le hlo) hθ
  · exact le_lowerCurveBound ht fun θ hθ ↦
      mul_le_mul_of_nonneg_left (lowerCurveBound_le hlo hθ) hc.le

private lemma upperCurveBound_neg {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hlo : BddBelow (f '' curveSection u t₁ t₂)) :
    upperCurveBound u (fun θ ↦ -f θ) t₁ t₂ = -lowerCurveBound u f t₁ t₂ := by
  refine le_antisymm ?_ ?_
  · exact upperCurveBound_le ht fun θ hθ ↦ neg_le_neg (lowerCurveBound_le hlo hθ)
  · rw [neg_le]
    refine le_lowerCurveBound ht fun θ hθ ↦ ?_
    rw [neg_le]
    exact le_upperCurveBound (bddAbove_image_neg hlo) hθ

private lemma lowerCurveBound_neg {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hhi : BddAbove (f '' curveSection u t₁ t₂)) :
    lowerCurveBound u (fun θ ↦ -f θ) t₁ t₂ = -upperCurveBound u f t₁ t₂ := by
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine upperCurveBound_le ht fun θ hθ ↦ ?_
    rw [le_neg]
    exact lowerCurveBound_le (bddBelow_image_neg hhi) hθ
  · exact le_lowerCurveBound ht fun θ hθ ↦ neg_le_neg (le_upperCurveBound hhi hθ)

private lemma lowerFSum_neg {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    (hhi : BddAbove (f '' curveSection u a b)) (P : IntervalSubdivision a b) :
    lowerFSum u S (fun θ ↦ -f θ) P = -upperFSum u S f P := by
  rw [lowerFSum_def, upperFSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhi_cell : BddAbove (f '' curveSection u (P.pts i.castSucc) (P.pts i.succ)) :=
    hhi.mono (Set.image_mono (curveSection_subset_of_Icc_subset u
      (Set.Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2)))
  rw [lowerCurveBound_neg (P.pts_castSucc_le_succ i) hhi_cell, neg_mul]

private lemma upperFSum_neg {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    (hlo : BddBelow (f '' curveSection u a b)) (P : IntervalSubdivision a b) :
    upperFSum u S (fun θ ↦ -f θ) P = -lowerFSum u S f P := by
  rw [upperFSum_def, lowerFSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlo_cell : BddBelow (f '' curveSection u (P.pts i.castSucc) (P.pts i.succ)) :=
    hlo.mono (Set.image_mono (curveSection_subset_of_Icc_subset u
      (Set.Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2)))
  rw [upperCurveBound_neg (P.pts_castSucc_le_succ i) hlo_cell, neg_mul]

private lemma lowerFSum_const_mul_of_pos {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b c : ℝ} (hc : 0 < c)
    (hlo : BddBelow (f '' curveSection u a b)) (P : IntervalSubdivision a b) :
    lowerFSum u S (fun θ ↦ c * f θ) P = c * lowerFSum u S f P := by
  rw [lowerFSum_def, lowerFSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlo_cell : BddBelow (f '' curveSection u (P.pts i.castSucc) (P.pts i.succ)) :=
    hlo.mono (Set.image_mono (curveSection_subset_of_Icc_subset u
      (Set.Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2)))
  rw [lowerCurveBound_const_mul_of_pos (P.pts_castSucc_le_succ i) hc hlo_cell, mul_assoc]

private lemma upperFSum_const_mul_of_pos {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b c : ℝ} (hc : 0 < c)
    (hhi : BddAbove (f '' curveSection u a b)) (P : IntervalSubdivision a b) :
    upperFSum u S (fun θ ↦ c * f θ) P = c * upperFSum u S f P := by
  rw [upperFSum_def, upperFSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhi_cell : BddAbove (f '' curveSection u (P.pts i.castSucc) (P.pts i.succ)) :=
    hhi.mono (Set.image_mono (curveSection_subset_of_Icc_subset u
      (Set.Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2)))
  rw [upperCurveBound_const_mul_of_pos (P.pts_castSucc_le_succ i) hc hhi_cell, mul_assoc]

/-- Negation preserves $\mathfrak{F}^\alpha$-integrability on `[a, b]`. -/
theorem isFIntegrableOn_neg {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hf : IsFIntegrableOn u S f a b) :
    IsFIntegrableOn u S (fun θ ↦ -f θ) a b := by
  obtain ⟨hlo, hhi, heq⟩ := isFIntegrableOn_iff.mp hf
  have hL_eq : lowerFIntegral u S (fun θ ↦ -f θ) a b = -upperFIntegral u S f a b := by
    rw [lowerFIntegral_def, upperFIntegral_def, Real.sInf_def, neg_neg]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_neg, lowerFSum_neg hhi]
    exact ⟨fun ⟨P, hP⟩ ↦ ⟨P, by linarith⟩, fun ⟨P, hx⟩ ↦ ⟨P, by linarith⟩⟩
  have hU_eq : upperFIntegral u S (fun θ ↦ -f θ) a b = -lowerFIntegral u S f a b := by
    rw [upperFIntegral_def, lowerFIntegral_def, Real.sInf_def]
    congr 2
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_neg, upperFSum_neg hlo]
    exact ⟨fun ⟨P, hP⟩ ↦ ⟨P, by linarith⟩, fun ⟨P, hx⟩ ↦ ⟨P, by linarith⟩⟩
  refine isFIntegrableOn_iff.mpr ⟨bddBelow_image_neg hhi, bddAbove_image_neg hlo, ?_⟩
  rw [hL_eq, hU_eq, heq]

/-- Negation rule for `fIntegral` on `[a, b]`. -/
theorem fIntegral_neg {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hf : IsFIntegrableOn u S f a b) :
    fIntegral u S (fun θ ↦ -f θ) a b = -fIntegral u S f a b := by
  obtain ⟨hlo, _, _⟩ := isFIntegrableOn_iff.mp hf
  have hneg := isFIntegrableOn_neg hf
  rw [hneg.fIntegral_eq_upperFIntegral, upperFIntegral_def, Real.sInf_def, fIntegral_def,
    lowerFIntegral_def]
  congr 2
  ext x
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_neg, upperFSum_neg hlo]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨P, by linarith⟩, fun ⟨P, hx⟩ ↦ ⟨P, by linarith⟩⟩

private lemma exists_subdivision_gap_lt {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b)) (hf : IsFIntegrableOn u S f a b) (hε : 0 < ε) :
    ∃ P : IntervalSubdivision a b, upperFSum u S f P - lowerFSum u S f P < ε := by
  obtain ⟨hlo, hhi, heq⟩ := isFIntegrableOn_iff.mp hf
  have hneL : (lowerFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))).Nonempty :=
    ⟨_, IntervalSubdivision.uniform hab 1 one_pos, Set.mem_univ _, rfl⟩
  have hneU : (upperFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))).Nonempty :=
    ⟨_, IntervalSubdivision.uniform hab 1 one_pos, Set.mem_univ _, rfl⟩
  have hltL : sSup (lowerFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))) - ε / 2 <
      sSup (lowerFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))) := by
    linarith [half_pos hε]
  have hgtU : sInf (upperFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))) <
      sInf (upperFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))) + ε / 2 := by
    linarith [half_pos hε]
  obtain ⟨_, ⟨P₁, -, rfl⟩, hP₁⟩ := exists_lt_of_lt_csSup hneL hltL
  obtain ⟨_, ⟨P₂, -, rfl⟩, hP₂⟩ := exists_lt_of_csInf_lt hneU hgtU
  rw [← lowerFIntegral_def] at hP₁
  rw [← upperFIntegral_def] at hP₂
  obtain ⟨P, hP₁R, hP₂R⟩ := exists_common_refinement P₁ P₂
  have hL := lowerFSum_le_of_isRefinement hS hlo hP₁R
  have hU := upperFSum_le_of_isRefinement hS hhi hP₂R
  exact ⟨P, by linarith⟩

private theorem isFIntegrableOn_const_mul_of_pos {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b)) (hf : IsFIntegrableOn u S f a b) (hc : 0 < c) :
    IsFIntegrableOn u S (fun θ ↦ c * f θ) a b := by
  obtain ⟨hlo, hhi, _⟩ := isFIntegrableOn_iff.mp hf
  refine isFIntegrableOn_of_forall_pos_exists_subdivision hab hS
    (bddBelow_image_const_mul_of_nonneg hc.le hlo)
    (bddAbove_image_const_mul_of_nonneg hc.le hhi) fun ε hε ↦ ?_
  obtain ⟨P, hP⟩ := exists_subdivision_gap_lt hab hS hf (div_pos hε hc)
  refine ⟨P, ?_⟩
  rw [upperFSum_const_mul_of_pos hc hhi P, lowerFSum_const_mul_of_pos hc hlo P, ← mul_sub]
  calc
    c * (upperFSum u S f P - lowerFSum u S f P) < c * (ε / c) :=
      mul_lt_mul_of_pos_left hP hc
    _ = ε := mul_div_cancel₀ ε hc.ne'

private theorem fIntegral_const_mul_of_pos {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b)) (hf : IsFIntegrableOn u S f a b) (hc : 0 < c) :
    fIntegral u S (fun θ ↦ c * f θ) a b = c * fIntegral u S f a b := by
  obtain ⟨hlo, hhi, _⟩ := isFIntegrableOn_iff.mp hf
  have hcf := isFIntegrableOn_const_mul_of_pos hab hS hf hc
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  obtain ⟨P, hP⟩ := exists_subdivision_gap_lt hab hS hf (div_pos hε hc)
  have hL_mul := lowerFSum_const_mul_of_pos (S := S) hc hlo P
  have hU_mul := upperFSum_const_mul_of_pos (S := S) hc hhi P
  have hcf_low := hcf.lowerFSum_le_fIntegral hS P
  have hcf_high := hcf.fIntegral_le_upperFSum hS P
  have hf_low := hf.lowerFSum_le_fIntegral hS P
  have hf_high := hf.fIntegral_le_upperFSum hS P
  have hc_gap : c * upperFSum u S f P - c * lowerFSum u S f P < ε := by
    rw [← mul_sub]
    calc
      c * (upperFSum u S f P - lowerFSum u S f P) < c * (ε / c) :=
        mul_lt_mul_of_pos_left hP hc
      _ = ε := mul_div_cancel₀ ε hc.ne'
  have hc_low : c * lowerFSum u S f P ≤ c * fIntegral u S f a b :=
    mul_le_mul_of_nonneg_left hf_low hc.le
  have hc_high : c * fIntegral u S f a b ≤ c * upperFSum u S f P :=
    mul_le_mul_of_nonneg_left hf_high hc.le
  rw [abs_le]
  constructor <;> linarith

/-- Scalar multiplication preserves $\mathfrak{F}^\alpha$-integrability on `[a, b]` for every
scalar `c : ℝ`. -/
theorem isFIntegrableOn_const_smul {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b)) (hf : IsFIntegrableOn u S f a b) (c : ℝ) :
    IsFIntegrableOn u S (fun θ ↦ c * f θ) a b := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hpos : 0 < -c := neg_pos.mpr hc
    have hfun : (fun θ ↦ c * f θ) = (fun θ ↦ -((-c) * f θ)) := by ext θ; ring
    rw [hfun]
    exact isFIntegrableOn_neg (isFIntegrableOn_const_mul_of_pos hab hS hf hpos)
  · simpa only [zero_mul] using isFIntegrableOn_const u S 0 hab
  · exact isFIntegrableOn_const_mul_of_pos hab hS hf hc

/-- Scalar multiplication rule for `fIntegral` on `[a, b]` for every scalar `c : ℝ`. -/
theorem fIntegral_const_smul {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b)) (hf : IsFIntegrableOn u S f a b) (c : ℝ) :
    fIntegral u S (fun θ ↦ c * f θ) a b = c * fIntegral u S f a b := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hpos : 0 < -c := neg_pos.mpr hc
    have hfun : (fun θ ↦ c * f θ) = (fun θ ↦ -((-c) * f θ)) := by ext θ; ring
    rw [hfun, fIntegral_neg (isFIntegrableOn_const_mul_of_pos hab hS hf hpos),
      fIntegral_const_mul_of_pos hab hS hf hpos]
    ring
  · simp only [zero_mul, fIntegral_const u S 0 hab]
  · exact fIntegral_const_mul_of_pos hab hS hf hc

private lemma lowerFSum_add_ge {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hlo_f : BddBelow (f '' curveSection u a b)) (hlo_g : BddBelow (g '' curveSection u a b))
    (P : IntervalSubdivision a b) :
    lowerFSum u S f P + lowerFSum u S g P ≤ lowerFSum u S (fun θ ↦ f θ + g θ) P := by
  rw [lowerFSum_def, lowerFSum_def, lowerFSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← add_mul]
  have hSnonneg : 0 ≤ S (P.pts i.succ) - S (P.pts i.castSucc) :=
    sub_nonneg.mpr (hS (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ)
      (P.pts_castSucc_le_succ i))
  have hsub_sec := curveSection_subset_of_Icc_subset u
    (Set.Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2)
  refine mul_le_mul_of_nonneg_right ?_ hSnonneg
  exact le_lowerCurveBound (P.pts_castSucc_le_succ i) fun θ hθ ↦
    add_le_add (lowerCurveBound_le (hlo_f.mono (Set.image_mono hsub_sec)) hθ)
      (lowerCurveBound_le (hlo_g.mono (Set.image_mono hsub_sec)) hθ)

private lemma upperFSum_add_le {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hhi_f : BddAbove (f '' curveSection u a b)) (hhi_g : BddAbove (g '' curveSection u a b))
    (P : IntervalSubdivision a b) :
    upperFSum u S (fun θ ↦ f θ + g θ) P ≤ upperFSum u S f P + upperFSum u S g P := by
  rw [upperFSum_def, upperFSum_def, upperFSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← add_mul]
  have hSnonneg : 0 ≤ S (P.pts i.succ) - S (P.pts i.castSucc) :=
    sub_nonneg.mpr (hS (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ)
      (P.pts_castSucc_le_succ i))
  have hsub_sec := curveSection_subset_of_Icc_subset u
    (Set.Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2)
  refine mul_le_mul_of_nonneg_right ?_ hSnonneg
  exact upperCurveBound_le (P.pts_castSucc_le_succ i) fun θ hθ ↦
    add_le_add (le_upperCurveBound (hhi_f.mono (Set.image_mono hsub_sec)) hθ)
      (le_upperCurveBound (hhi_g.mono (Set.image_mono hsub_sec)) hθ)

/-- Sum of two $\mathfrak{F}^\alpha$-integrable functions on `[a, b]` is
$\mathfrak{F}^\alpha$-integrable on `[a, b]`. -/
theorem isFIntegrableOn_add {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b))
    (hf : IsFIntegrableOn u S f a b) (hg : IsFIntegrableOn u S g a b) :
    IsFIntegrableOn u S (fun θ ↦ f θ + g θ) a b := by
  obtain ⟨hlo_f, hhi_f, _⟩ := isFIntegrableOn_iff.mp hf
  obtain ⟨hlo_g, hhi_g, _⟩ := isFIntegrableOn_iff.mp hg
  have ⟨mf, hmf⟩ := hlo_f
  have ⟨mg, hmg⟩ := hlo_g
  have ⟨Mf, hMf⟩ := hhi_f
  have ⟨Mg, hMg⟩ := hhi_g
  have hlo : BddBelow ((fun θ ↦ f θ + g θ) '' curveSection u a b) := by
    refine ⟨mf + mg, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact add_le_add (hmf ⟨θ, hθ, rfl⟩) (hmg ⟨θ, hθ, rfl⟩)
  have hhi : BddAbove ((fun θ ↦ f θ + g θ) '' curveSection u a b) := by
    refine ⟨Mf + Mg, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact add_le_add (hMf ⟨θ, hθ, rfl⟩) (hMg ⟨θ, hθ, rfl⟩)
  refine isFIntegrableOn_of_forall_pos_exists_subdivision hab hS hlo hhi fun ε hε ↦ ?_
  obtain ⟨P₁, hP₁⟩ := exists_subdivision_gap_lt hab hS hf (half_pos hε)
  obtain ⟨P₂, hP₂⟩ := exists_subdivision_gap_lt hab hS hg (half_pos hε)
  obtain ⟨P, hP₁R, hP₂R⟩ := exists_common_refinement P₁ P₂
  have hLf := lowerFSum_le_of_isRefinement hS hlo_f hP₁R
  have hUf := upperFSum_le_of_isRefinement hS hhi_f hP₁R
  have hLg := lowerFSum_le_of_isRefinement hS hlo_g hP₂R
  have hUg := upperFSum_le_of_isRefinement hS hhi_g hP₂R
  refine ⟨P, ?_⟩
  linarith [lowerFSum_add_ge hS hlo_f hlo_g P, upperFSum_add_le hS hhi_f hhi_g P]

/-- Additivity of `fIntegral` on `[a, b]`. -/
theorem fIntegral_add {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b))
    (hf : IsFIntegrableOn u S f a b) (hg : IsFIntegrableOn u S g a b) :
    fIntegral u S (fun θ ↦ f θ + g θ) a b = fIntegral u S f a b + fIntegral u S g a b := by
  obtain ⟨hlo_f, hhi_f, _⟩ := isFIntegrableOn_iff.mp hf
  obtain ⟨hlo_g, hhi_g, _⟩ := isFIntegrableOn_iff.mp hg
  have hfg := isFIntegrableOn_add hab hS hf hg
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  obtain ⟨P₁, hP₁⟩ := exists_subdivision_gap_lt hab hS hf (half_pos hε)
  obtain ⟨P₂, hP₂⟩ := exists_subdivision_gap_lt hab hS hg (half_pos hε)
  obtain ⟨P, hP₁R, hP₂R⟩ := exists_common_refinement P₁ P₂
  have hLf := lowerFSum_le_of_isRefinement hS hlo_f hP₁R
  have hUf := upperFSum_le_of_isRefinement hS hhi_f hP₁R
  have hLg := lowerFSum_le_of_isRefinement hS hlo_g hP₂R
  have hUg := upperFSum_le_of_isRefinement hS hhi_g hP₂R
  have hfg_low := (lowerFSum_add_ge hS hlo_f hlo_g P).trans (hfg.lowerFSum_le_fIntegral hS P)
  have hfg_high := (hfg.fIntegral_le_upperFSum hS P).trans (upperFSum_add_le hS hhi_f hhi_g P)
  have hf_low := hf.lowerFSum_le_fIntegral hS P
  have hf_high := hf.fIntegral_le_upperFSum hS P
  have hg_low := hg.lowerFSum_le_fIntegral hS P
  have hg_high := hg.fIntegral_le_upperFSum hS P
  rw [abs_le]
  constructor <;> linarith

/-- Difference of two $\mathfrak{F}^\alpha$-integrable functions on `[a, b]` is
$\mathfrak{F}^\alpha$-integrable on `[a, b]`. -/
theorem isFIntegrableOn_sub {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b))
    (hf : IsFIntegrableOn u S f a b) (hg : IsFIntegrableOn u S g a b) :
    IsFIntegrableOn u S (fun θ ↦ f θ - g θ) a b := by
  simpa only [sub_eq_add_neg] using isFIntegrableOn_add hab hS hf (isFIntegrableOn_neg hg)

/-- Difference rule for `fIntegral` on `[a, b]`. -/
theorem fIntegral_sub {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b))
    (hf : IsFIntegrableOn u S f a b) (hg : IsFIntegrableOn u S g a b) :
    fIntegral u S (fun θ ↦ f θ - g θ) a b = fIntegral u S f a b - fIntegral u S g a b := by
  simpa only [sub_eq_add_neg] using
    (fIntegral_add hab hS hf (isFIntegrableOn_neg hg)).trans (by rw [fIntegral_neg hg])

/-- Order monotonicity of `fIntegral` on `[a, b]`. -/
theorem fIntegral_mono {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b))
    (hf : IsFIntegrableOn u S f a b) (hg : IsFIntegrableOn u S g a b)
    (hle : ∀ θ ∈ curveSection u a b, f θ ≤ g θ) :
    fIntegral u S f a b ≤ fIntegral u S g a b := by
  obtain ⟨_, hhi_sub, _⟩ := isFIntegrableOn_iff.mp (isFIntegrableOn_sub hab hS hg hf)
  have hnonneg : 0 ≤ fIntegral u S (fun θ ↦ g θ - f θ) a b := by
    simpa only [zero_mul] using
      mul_sub_le_fIntegral hab hS hhi_sub fun θ hθ ↦ sub_nonneg.mpr (hle θ hθ)
  rw [fIntegral_sub hab hS hg hf] at hnonneg
  linarith

private lemma exists_dist_lt_of_continuousOn_injOn_curve {a b : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : ContinuousOn u (Set.Icc a b))
    (hinj : Set.InjOn u (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s ∈ Set.Icc a b, dist (u s) (u t) < δ → |s - t| < η := by
  let K : Set ℝ := Set.Icc a b ∩ {s : ℝ | η ≤ |s - t|}
  have hK_closed : IsClosed K :=
    isClosed_Icc.inter
      (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hK_compact : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed Set.inter_subset_left
  have hImg_closed : IsClosed (u '' K) :=
    (hK_compact.image_of_continuousOn (hu.mono Set.inter_subset_left)).isClosed
  have hnotmem : u t ∉ u '' K := by
    rintro ⟨s, ⟨hs_icc, hs_far⟩, hseq⟩
    have hst : s = t := hinj hs_icc ht hseq
    have hle : η ≤ |s - t| := hs_far
    rw [hst, sub_self, abs_zero] at hle
    exact not_lt_of_ge hle hη
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hImg_closed.isOpen_compl (u t) hnotmem
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  by_contra hge
  exact hball hdist ⟨s, ⟨hs, le_of_not_gt hge⟩, rfl⟩

/-- Staircase change-of-variables formula: for `a ≤ b`, a continuous parameterization `u` on
`[a, b]`, a strictly increasing continuous rise function `S` on `[a, b]` with `J ∘ u = S` on
`[a, b]`, and a continuous function `g` on `[S a, S b]`, the $\mathfrak{F}^\alpha$-integral of
`g ∘ J` along `(u, S)` over `[a, b]` equals the classical interval integral
`∫ s in (S a)..(S b), g s`. -/
theorem fIntegral_comp_staircase_eq_intervalIntegral
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hS_mono : StrictMonoOn S (Set.Icc a b)) (hS_cont : ContinuousOn S (Set.Icc a b))
    (hJ : ∀ t ∈ Set.Icc a b, J (u t) = S t)
    (hg : ContinuousOn g (Set.Icc (S a) (S b))) :
    fIntegral u S (g ∘ J) a b = ∫ s in (S a)..(S b), g s := by
  have hSab : S a ≤ S b :=
    hS_mono.monotoneOn (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hu_inj : Set.InjOn u (Set.Icc a b) := fun s₁ hs₁ s₂ hs₂ heq ↦
    hS_mono.injOn hs₁ hs₂ (by rw [← hJ s₁ hs₁, ← hJ s₂ hs₂, heq])
  have hJ_cont : ContinuousOn J (curveSection u a b) := by
    rw [Metric.continuousOn_iff]
    intro θ hθ ε hε
    obtain ⟨t, ht, rfl⟩ := mem_curveSection_iff.mp hθ
    obtain ⟨η, hη, hS_close⟩ := Metric.continuousOn_iff.mp hS_cont t ht ε hε
    obtain ⟨δ, hδ, hu_inv⟩ := exists_dist_lt_of_continuousOn_injOn_curve hu_cont hu_inj ht hη
    refine ⟨δ, hδ, fun θ' hθ' hdist ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_curveSection_iff.mp hθ'
    rw [hJ s hs, hJ t ht]
    exact hS_close s hs (by rw [Real.dist_eq]; exact hu_inv s hs hdist)
  have hJ_maps : Set.MapsTo J (curveSection u a b) (Set.Icc (S a) (S b)) := by
    intro θ hθ
    obtain ⟨t, ht, rfl⟩ := mem_curveSection_iff.mp hθ
    rw [hJ t ht]
    exact ⟨hS_mono.monotoneOn (Set.left_mem_Icc.mpr hab) ht ht.1,
      hS_mono.monotoneOn ht (Set.right_mem_Icc.mpr hab) ht.2⟩
  let gExt : ℝ → ℝ := fun s ↦ g (Set.projIcc (S a) (S b) hSab s)
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
      (Set.projIcc (S a) (S b) hSab s).2
  have hgExt_eq : ∀ s ∈ Set.Icc (S a) (S b), gExt s = g s := fun s hs ↦
    congrArg (fun x : Set.Icc (S a) (S b) ↦ g x.1) (Set.projIcc_of_mem hSab hs)
  let G : ℝ → ℝ := fun x ↦ ∫ s in (S a)..x, gExt s
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (gExt x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (hgExt_cont.intervalIntegrable _ _)
      (hgExt_cont.stronglyMeasurableAtFilter _ _)
      hgExt_cont.continuousAt
  have hGJ_deriv : ∀ t ∈ Set.Icc a b,
      HasFDerivCurveAt (curveSection u a b) J (G ∘ J) (u t) ((g ∘ J) (u t)) := by
    intro t ht
    have hθ : u t ∈ curveSection u a b := mem_curveSection_iff.mpr ⟨t, ht, rfl⟩
    have hJ_mem : J (u t) ∈ Set.Icc (S a) (S b) := hJ_maps hθ
    have hcomp := hasFDerivCurveAt_comp_staircase (hG_deriv (J (u t))) (hJ_cont (u t) hθ)
    rwa [hgExt_eq (J (u t)) hJ_mem] at hcomp
  have hgJ_cont : IsFContinuousOn (curveSection u a b) (g ∘ J) :=
    isFContinuousOn_iff_continuousOn.mpr (hg.comp hJ_cont hJ_maps)
  have hftc := fIntegral_fDerivCurve_eq_sub_of_hasFDerivCurveAt hab hu_cont hS_mono hS_cont hJ
    hGJ_deriv hgJ_cont
  rw [hftc]
  dsimp only [Function.comp_apply, G]
  rw [hJ b (Set.right_mem_Icc.mpr hab), hJ a (Set.left_mem_Icc.mpr hab),
    intervalIntegral.integral_same, sub_zero]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hSab] at hs
  exact hgExt_eq s hs

/-- Staircase change-of-variables formula specialized to `riseFunction` and
`staircaseFunction` for an injective continuous parameterization `u`. -/
theorem fIntegral_comp_staircaseFunction_eq_intervalIntegral
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ} {α p₀ a b : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hu_inj : Function.Injective u)
    (hS_mono : StrictMonoOn (riseFunction u α p₀) (Set.Icc a b))
    (hS_cont : ContinuousOn (riseFunction u α p₀) (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc (riseFunction u α p₀ a) (riseFunction u α p₀ b))) :
    fIntegral u (riseFunction u α p₀) (g ∘ staircaseFunction u α p₀) a b =
      ∫ s in (riseFunction u α p₀ a)..(riseFunction u α p₀ b), g s :=
  fIntegral_comp_staircase_eq_intervalIntegral hab hu_cont hS_mono hS_cont
    (fun t _ ↦ staircaseFunction_apply_param hu_inj α p₀ t) hg

end IntegralLinearity

/-! ### Non-vacuity and classical reduction witnesses -/

section Witnesses

/-- Along a unit-speed line `t ↦ t • v` (`‖v‖ = 1`) with linear staircase `J (s • v) = s`,
the exponential of `J` has $\mathfrak{F}^\alpha$-derivative `Real.exp t` at `t • v`. -/
theorem hasFDerivCurveAt_exp_staircase_smul_unit {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : ∀ s : ℝ, J (s • v) = s) (t : ℝ) :
    HasFDerivCurveAt (Set.range fun s : ℝ ↦ s • v) J (fun θ ↦ Real.exp (J θ)) (t • v)
      (Real.exp t) := by
  have hJ_deriv := hasFDerivCurveAt_staircase (Set.range fun s : ℝ ↦ s • v) J (t • v)
  have hJ_cont : IsFContinuousAt (Set.range fun s : ℝ ↦ s • v) J (t • v) := by
    rw [isFContinuousAt_iff_continuousWithinAt, Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    rintro _ ⟨s, rfl⟩ hdist
    rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs] at hdist
    rwa [Real.dist_eq, hJ s, hJ t]
  simpa only [hJ t, mul_one] using hJ_deriv.exp hJ_cont

/-- Along the unit-speed segment `u(t) = t • v` on `[0, 1]` with `S(t) = t` and `J(s • v) = s`,
the $\mathfrak{F}^\alpha$-integral of `J` equals `1 / 2`. -/
theorem fIntegral_staircase_smul_unit_unitInterval {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n))
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : ∀ s : ℝ, J (s • v) = s) :
    fIntegral (fun t : ℝ ↦ t • v) id J 0 1 = 1 / 2 := by
  have hu_cont : ContinuousOn (fun t : ℝ ↦ t • v) (Set.Icc (0 : ℝ) 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have hsubst := fIntegral_comp_staircase_eq_intervalIntegral (n := n)
    (by norm_num : (0 : ℝ) ≤ 1) hu_cont strictMonoOn_id continuousOn_id
    (fun t _ ↦ hJ t) (g := id) continuousOn_id
  simp only [Function.comp_def, id_eq] at hsubst
  rw [hsubst, integral_id]
  norm_num

end Witnesses

end PaperLib.FractalCurveCalculus
