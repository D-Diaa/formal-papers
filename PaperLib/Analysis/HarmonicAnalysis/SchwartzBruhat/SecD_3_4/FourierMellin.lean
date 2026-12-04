module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_4.StripSchwartz
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Fourier–Mellin Transform, Holomorphy, and Uniform Riemann–Lebesgue Estimates

Harmonic analysis of the Fourier–Mellin transform on a commutative locally compact second-countable
topological group `G` equipped with a modulation `M : ModulatedGroup G` and a Haar measure `μ`:

* Definition of `fourierMellin M μ ϕ c = ∫ g, ϕ g * c.eval g ∂μ` for strip-weighted Schwartz
  functions `ϕ : StripSchwartzFun M I`, Haar integrability on the vertical strip
  `M.quasiCharStrip I`, linearity, restriction invariance, and `L¹` / seminorm estimates including
  closed-interval endpoint domination.
* Differentiation under the integral sign along each vertical fiber `s ↦ M.quasiCharOfPair ω s`,
  yielding complex differentiability (`differentiableOn_fourierMellin_fiber`) and analyticity
  (`analyticOnNhd_fourierMellin_fiber`) on `{s : ℂ | s.re ∈ I}` whenever `I` is open.
* Integration by parts along one-parameter subgroups (`charSlope_mul_fourierMellin_eq_neg`) via
  Haar translation invariance, and the general symbol intertwining identity
  `symbol D c * fourierMellin M μ ϕ c = fourierMellin M μ (diffOp (formalAdjoint D) ϕ) c` for
  every invariant differential operator `D : invariantDiffOpAlgebra G`.
* Uniform Riemann–Lebesgue rapid decay estimates for von Neumann bounded and compact subsets of
  `StripSchwartzFun M (Set.Icc a b)` and `StripSchwartzFun M I` over compact subintervals, whole
  strips, individual kernel-subgroup fibers, and arbitrary powers of `‖symbol D c‖`.

## Main declarations

* `SchwartzBruhat.fourierMellin`, `SchwartzBruhat.fourierMellin_def`,
  `SchwartzBruhat.fourierMellin_zero`, `SchwartzBruhat.fourierMellin_neg`,
  `SchwartzBruhat.fourierMellin_smul`, `SchwartzBruhat.fourierMellin_restrict`,
  `SchwartzBruhat.integrable_normReal_rpow_mul_norm`,
  `SchwartzBruhat.integral_normReal_rpow_mul_norm_le`,
  `SchwartzBruhat.integrable_mul_quasiChar`, `SchwartzBruhat.fourierMellin_add`,
  `SchwartzBruhat.fourierMellin_sub`, `SchwartzBruhat.norm_fourierMellin_le`,
  `SchwartzBruhat.norm_fourierMellin_le_stripSeminorm`,
  `SchwartzBruhat.norm_fourierMellin_le_endpoints`,
  `SchwartzBruhat.norm_fourierMellin_le_endpoints_seminorm`.
* `SchwartzBruhat.hasDerivAt_fourierMellin_fiber`,
  `SchwartzBruhat.differentiableOn_fourierMellin_fiber`,
  `SchwartzBruhat.analyticOnNhd_fourierMellin_fiber`.
* `SchwartzBruhat.charSlope_mul_fourierMellin_eq_neg`,
  `SchwartzBruhat.symbol_mul_fourierMellin_eq`.
* `SchwartzBruhat.norm_symbol_mul_fourierMellin_le_endpoints`,
  `SchwartzBruhat.norm_symbol_mul_fourierMellin_le_endpoints_seminorm`,
  `SchwartzBruhat.uniform_riemann_lebesgue_Icc_mul`,
  `SchwartzBruhat.uniform_riemann_lebesgue_Icc`,
  `SchwartzBruhat.uniform_riemann_lebesgue_Icc_fiber`,
  `SchwartzBruhat.uniform_riemann_lebesgue_compact_subinterval_mul`,
  `SchwartzBruhat.uniform_riemann_lebesgue_compact_subinterval`,
  `SchwartzBruhat.uniform_riemann_lebesgue_compact_subinterval_fiber`,
  `SchwartzBruhat.uniform_riemann_lebesgue_isCompact_compact_subinterval_fiber`,
  `SchwartzBruhat.uniform_riemann_lebesgue_pow_Icc`,
  `SchwartzBruhat.uniform_riemann_lebesgue_pow_compact_subinterval`.

## Source correspondence

* Reusable harmonic analysis infrastructure for the Fourier–Mellin transform of strip-weighted
  Schwartz functions on modulated locally compact abelian groups, fiberwise holomorphy on
  open vertical strips, symbol intertwining by formal adjoints, and uniform Riemann–Lebesgue
  estimates on bounded and compact families.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace SchwartzBruhat

open PaperLib.LocallyConvex

/-! ### Private auxiliary lemmas -/

section Helpers

private lemma exp_mul_le_exp_add_exp_of_mem_Icc {a b σ u : ℝ} (hσ : σ ∈ Set.Icc a b) :
    Real.exp (σ * u) ≤ Real.exp (a * u) + Real.exp (b * u) := by
  rcases le_total 0 u with hu | hu
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ.2 hu), Real.exp_pos (a * u)]
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hσ.1 hu), Real.exp_pos (b * u)]

private lemma normReal_rpow_le_endpoints {G : Type*} [CommGroup G] [TopologicalSpace G]
    {a b σ : ℝ} (hσ : σ ∈ Set.Icc a b) (M : ModulatedGroup G) (g : G) :
    M.normReal g ^ σ ≤ M.normReal g ^ a + M.normReal g ^ b := by
  rw [Real.rpow_def_of_pos (M.normReal_pos g), Real.rpow_def_of_pos (M.normReal_pos g),
    Real.rpow_def_of_pos (M.normReal_pos g), ← M.logNorm_eq_log, mul_comm _ σ, mul_comm _ a,
    mul_comm _ b]
  exact exp_mul_le_exp_add_exp_of_mem_Icc hσ

private lemma one_add_abs_logNorm_le_shift {G : Type*} [CommGroup G] [TopologicalSpace G]
    (M : ModulatedGroup G) (b : OneParamSubgroup G) (g : G) {t : ℝ} (ht : |t| < 1) :
    1 + |M.logNorm g| ≤ (1 + |M.oneParamSlope b|) * (1 + |M.logNorm (g * b t)|) := by
  have hlog : M.logNorm g = M.logNorm (g * b t) - M.oneParamSlope b * t := by
    rw [M.logNorm_mul, M.logNorm_oneParam]
    ring
  have habs : |M.logNorm g| ≤ |M.logNorm (g * b t)| + |M.oneParamSlope b| := by
    calc
      |M.logNorm g| = |M.logNorm (g * b t) + -(M.oneParamSlope b * t)| := by
        rw [hlog, sub_eq_add_neg]
      _ ≤ |M.logNorm (g * b t)| + |-(M.oneParamSlope b * t)| := abs_add_le _ _
      _ = |M.logNorm (g * b t)| + |M.oneParamSlope b| * |t| := by rw [abs_neg, abs_mul]
      _ ≤ |M.logNorm (g * b t)| + |M.oneParamSlope b| * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.le (abs_nonneg _))
      _ = |M.logNorm (g * b t)| + |M.oneParamSlope b| := by rw [mul_one]
  nlinarith [abs_nonneg (M.oneParamSlope b), abs_nonneg (M.logNorm (g * b t))]

section TopGroupHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma norm_twist_apply (M : ModulatedGroup G) {I : Set ℝ} {a : ℝ} (ha : a ∈ I)
    (ϕ : StripSchwartzFun M I) (g : G) :
    ‖StripSchwartzFun.twist M I ha ϕ g‖ = M.normReal g ^ a * ‖ϕ g‖ := by
  rw [StripSchwartzFun.twist_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos (M.normReal_pos g),
    ← M.logNorm_eq_log, mul_comm a]

private lemma le_stripSeminorm_one (M : ModulatedGroup G) {I : Set ℝ} {a : ℝ} (ha : a ∈ I)
    (k : ℕ) (ϕ : StripSchwartzFun M I) (g : G) :
    (1 + |M.logNorm g|) ^ k * (Real.exp (a * M.logNorm g) * ‖ϕ g‖) ≤
      stripSeminorm M I ⟨a, ha⟩ k 1 ϕ := by
  have h : (1 + |M.logNorm g|) ^ k * ‖SmoothFun.mulNormPow M a ϕ.toSmoothFun g‖ ≤
      stripSeminorm M I ⟨a, ha⟩ k 1 ϕ := le_stripSeminorm M I ⟨a, ha⟩ k 1 ϕ g
  simpa only [SmoothFun.mulNormPow_apply, StripSchwartzFun.toSmoothFun_apply, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using h

private lemma hasDerivAt_mul_quasiCharOfPair (M : ModulatedGroup G)
    (ω : _root_.PontryaginDual M.kerSubgroup) (z : ℂ) (g : G) (s : ℂ) :
    HasDerivAt (fun w : ℂ ↦ z * (M.quasiCharOfPair ω w).eval g)
      ((M.logNorm g : ℂ) * z * (M.quasiCharOfPair ω s).eval g) s := by
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * (M.logNorm g : ℂ)))
      (Complex.exp (s * (M.logNorm g : ℂ)) * (M.logNorm g : ℂ)) s := by
    have hlin : HasDerivAt (fun w : ℂ ↦ w * (M.logNorm g : ℂ)) (M.logNorm g : ℂ) s := by
      simpa using (hasDerivAt_id s).mul_const (M.logNorm g : ℂ)
    exact hlin.cexp
  have hmul := hexp.const_mul (z * (ω (M.splittingEquiv g).1 : ℂ))
  have hfun : (fun w : ℂ ↦ z * (ω (M.splittingEquiv g).1 : ℂ) *
      Complex.exp (w * (M.logNorm g : ℂ))) =
      fun w : ℂ ↦ z * (M.quasiCharOfPair ω w).eval g :=
    funext fun w ↦ by rw [M.eval_quasiCharOfPair, mul_assoc]
  rw [hfun] at hmul
  convert hmul using 1
  rw [M.eval_quasiCharOfPair]
  ring

private lemma hasDerivAt_along_mul_quasiChar (b : OneParamSubgroup G) (f : SmoothFun G)
    (c : QuasiChar G) (g : G) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ f (g * b u) * c.eval (g * b u))
      (SmoothFun.dirDeriv b f (g * b t) * c.eval (g * b t) +
        f (g * b t) * (charSlope b c * c.eval (g * b t))) t := by
  have hf := SmoothFun.hasDerivAt_along_oneParam b f g t
  have hc : HasDerivAt (fun u : ℝ ↦ c.eval (g * b u)) (charSlope b c * c.eval (g * b t)) t := by
    have hmul := (hasDerivAt_quasiChar_oneParam b c t).const_mul (c.eval g)
    have hfun : (fun u : ℝ ↦ c.eval g * c.eval (b u)) = fun u : ℝ ↦ c.eval (g * b u) :=
      funext fun u ↦ (c.eval_mul g (b u)).symm
    rw [hfun] at hmul
    convert hmul using 1
    rw [c.eval_mul]
    ring
  exact hf.mul hc

private lemma stripDiffOp_neg (M : ModulatedGroup G) (I : Set ℝ) (D : invariantDiffOpAlgebra G)
    (ϕ : StripSchwartzFun M I) :
    StripSchwartzFun.diffOp M I (-D) ϕ = -StripSchwartzFun.diffOp M I D ϕ :=
  StripSchwartzFun.ext rfl

private lemma stripDiffOp_algebraMap (M : ModulatedGroup G) (I : Set ℝ) (z : ℂ)
    (ϕ : StripSchwartzFun M I) :
    StripSchwartzFun.diffOp M I (algebraMap ℂ (invariantDiffOpAlgebra G) z) ϕ = z • ϕ :=
  StripSchwartzFun.ext rfl

private lemma stripDiffOp_add (M : ModulatedGroup G) (I : Set ℝ)
    (D₁ D₂ : invariantDiffOpAlgebra G) (ϕ : StripSchwartzFun M I) :
    StripSchwartzFun.diffOp M I (D₁ + D₂) ϕ =
      StripSchwartzFun.diffOp M I D₁ ϕ + StripSchwartzFun.diffOp M I D₂ ϕ :=
  StripSchwartzFun.ext rfl

private lemma stripDiffOp_mul (M : ModulatedGroup G) (I : Set ℝ)
    (D₁ D₂ : invariantDiffOpAlgebra G) (ϕ : StripSchwartzFun M I) :
    StripSchwartzFun.diffOp M I (D₁ * D₂) ϕ =
      StripSchwartzFun.diffOp M I D₁ (StripSchwartzFun.diffOp M I D₂ ϕ) :=
  StripSchwartzFun.ext rfl

end TopGroupHelpers

end Helpers

/-! ### Definition and unconditional algebraic identities -/

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

/-- The Fourier–Mellin transform of a strip-weighted Schwartz function `ϕ` evaluated at a
quasi-character `c` with respect to a measure `μ`. -/
noncomputable def fourierMellin (M : ModulatedGroup G) (μ : Measure G) {I : Set ℝ}
    (ϕ : StripSchwartzFun M I) (c : QuasiChar G) : ℂ :=
  ∫ g : G, ϕ g * c.eval g ∂μ

/-- Definitional expansion of `fourierMellin`. -/
theorem fourierMellin_def (M : ModulatedGroup G) (μ : Measure G) {I : Set ℝ}
    (ϕ : StripSchwartzFun M I) (c : QuasiChar G) :
    fourierMellin M μ ϕ c = ∫ g : G, ϕ g * c.eval g ∂μ :=
  rfl

@[simp]
theorem fourierMellin_zero (M : ModulatedGroup G) (μ : Measure G) {I : Set ℝ} (c : QuasiChar G) :
    fourierMellin M μ (0 : StripSchwartzFun M I) c = 0 := by
  simp [fourierMellin_def]

@[simp]
theorem fourierMellin_neg (M : ModulatedGroup G) (μ : Measure G) {I : Set ℝ}
    (ϕ : StripSchwartzFun M I) (c : QuasiChar G) :
    fourierMellin M μ (-ϕ) c = -fourierMellin M μ ϕ c := by
  simp [fourierMellin_def, integral_neg]

@[simp]
theorem fourierMellin_smul (M : ModulatedGroup G) (μ : Measure G) {I : Set ℝ} (z : ℂ)
    (ϕ : StripSchwartzFun M I) (c : QuasiChar G) :
    fourierMellin M μ (z • ϕ) c = z * fourierMellin M μ ϕ c := by
  simp [fourierMellin_def, mul_assoc, integral_const_mul]

@[simp]
theorem fourierMellin_restrict (M : ModulatedGroup G) (μ : Measure G) {I J : Set ℝ}
    (hJI : J ⊆ I) (ϕ : StripSchwartzFun M I) (c : QuasiChar G) :
    fourierMellin M μ (StripSchwartzFun.restrict M hJI ϕ) c = fourierMellin M μ ϕ c :=
  rfl

end Basic

/-! ### Integrability, additivity, and `L¹` / seminorm estimates -/

section IntegrabilityAndBounds

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- For `ϕ : StripSchwartzFun M I` and `a ∈ I`, the real modulus-weighted function
`g ↦ M.normReal g ^ a * ‖ϕ g‖` is Haar-integrable. -/
theorem integrable_normReal_rpow_mul_norm (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {I : Set ℝ} (ϕ : StripSchwartzFun M I) {a : ℝ} (ha : a ∈ I) :
    Integrable (fun g : G ↦ M.normReal g ^ a * ‖ϕ g‖) μ := by
  simpa only [norm_twist_apply M ha ϕ] using
    ((StripSchwartzFun.twist M I ha ϕ).integrable M μ).norm

/-- Quantitative `L¹` bound for `g ↦ M.normReal g ^ a * ‖ϕ g‖` by the `(⟨a, ha⟩, 2, 1)` strip
seminorm. -/
theorem integral_normReal_rpow_mul_norm_le (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {I : Set ℝ} (ϕ : StripSchwartzFun M I) {a : ℝ} (ha : a ∈ I) :
    ∫ g : G, M.normReal g ^ a * ‖ϕ g‖ ∂μ ≤
      stripSeminorm M I ⟨a, ha⟩ 2 1 ϕ * ∫ g : G, (1 + |M.logNorm g|)⁻¹ ^ 2 ∂μ := by
  simpa only [norm_twist_apply M ha ϕ, stripSeminorm_apply] using
    (StripSchwartzFun.twist M I ha ϕ).integral_norm_le M μ

/-- For `ϕ : StripSchwartzFun M I` and `c ∈ M.quasiCharStrip I`, the Fourier–Mellin integrand
`g ↦ ϕ g * c.eval g` is Haar-integrable. -/
theorem integrable_mul_quasiChar (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {I : Set ℝ} (ϕ : StripSchwartzFun M I) {c : QuasiChar G} (hc : c ∈ M.quasiCharStrip I) :
    Integrable (fun g : G ↦ ϕ g * c.eval g) μ := by
  refine (integrable_normReal_rpow_mul_norm M μ ϕ hc).mono'
    (ϕ.continuous.mul c.continuous_eval).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [norm_mul, M.norm_eval_quasiChar_eq_rpow, mul_comm]

/-- Additivity of the Fourier–Mellin transform on the vertical strip `M.quasiCharStrip I`. -/
theorem fourierMellin_add (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure] {I : Set ℝ}
    (ϕ₁ ϕ₂ : StripSchwartzFun M I) {c : QuasiChar G} (hc : c ∈ M.quasiCharStrip I) :
    fourierMellin M μ (ϕ₁ + ϕ₂) c = fourierMellin M μ ϕ₁ c + fourierMellin M μ ϕ₂ c := by
  rw [fourierMellin_def, fourierMellin_def, fourierMellin_def,
    ← integral_add (integrable_mul_quasiChar M μ ϕ₁ hc) (integrable_mul_quasiChar M μ ϕ₂ hc)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp [add_mul]

/-- Subtractivity of the Fourier–Mellin transform on the vertical strip `M.quasiCharStrip I`. -/
theorem fourierMellin_sub (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure] {I : Set ℝ}
    (ϕ₁ ϕ₂ : StripSchwartzFun M I) {c : QuasiChar G} (hc : c ∈ M.quasiCharStrip I) :
    fourierMellin M μ (ϕ₁ - ϕ₂) c = fourierMellin M μ ϕ₁ c - fourierMellin M μ ϕ₂ c := by
  rw [fourierMellin_def, fourierMellin_def, fourierMellin_def,
    ← integral_sub (integrable_mul_quasiChar M μ ϕ₁ hc) (integrable_mul_quasiChar M μ ϕ₂ hc)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp [sub_mul]

/-- Basic `L¹` upper bound on the Fourier–Mellin transform at a quasi-character in the strip. -/
theorem norm_fourierMellin_le (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure] {I : Set ℝ}
    (ϕ : StripSchwartzFun M I) {c : QuasiChar G} (hc : c ∈ M.quasiCharStrip I) :
    ‖fourierMellin M μ ϕ c‖ ≤ ∫ g : G, M.normReal g ^ M.exponent c * ‖ϕ g‖ ∂μ := by
  rw [fourierMellin_def]
  refine norm_integral_le_of_norm_le (integrable_normReal_rpow_mul_norm M μ ϕ hc)
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [norm_mul, M.norm_eval_quasiChar_eq_rpow, mul_comm]

/-- Strip-seminorm upper bound on the Fourier–Mellin transform at a quasi-character in the strip. -/
theorem norm_fourierMellin_le_stripSeminorm (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {I : Set ℝ} (ϕ : StripSchwartzFun M I) {c : QuasiChar G} (hc : c ∈ M.quasiCharStrip I) :
    ‖fourierMellin M μ ϕ c‖ ≤
      stripSeminorm M I ⟨M.exponent c, hc⟩ 2 1 ϕ * ∫ g : G, (1 + |M.logNorm g|)⁻¹ ^ 2 ∂μ :=
  (norm_fourierMellin_le M μ ϕ hc).trans (integral_normReal_rpow_mul_norm_le M μ ϕ hc)

/-- Endpoint `L¹` domination of the Fourier–Mellin transform across a closed vertical strip
`[a, b]`. -/
theorem norm_fourierMellin_le_endpoints (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {a b : ℝ} (hab : a ≤ b) (ϕ : StripSchwartzFun M (Set.Icc a b)) {c : QuasiChar G}
    (hc : c ∈ M.quasiCharStrip (Set.Icc a b)) :
    ‖fourierMellin M μ ϕ c‖ ≤
      (∫ g : G, M.normReal g ^ a * ‖ϕ g‖ ∂μ) + ∫ g : G, M.normReal g ^ b * ‖ϕ g‖ ∂μ := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
  have hint_σ := integrable_normReal_rpow_mul_norm M μ ϕ hc
  have hint_a := integrable_normReal_rpow_mul_norm M μ ϕ ha
  have hint_b := integrable_normReal_rpow_mul_norm M μ ϕ hb
  refine (norm_fourierMellin_le M μ ϕ hc).trans ?_
  rw [← integral_add hint_a hint_b]
  refine integral_mono hint_σ (hint_a.add hint_b) fun g ↦ ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (normReal_rpow_le_endpoints hc M g) (norm_nonneg _)

/-- Endpoint strip-seminorm domination of the Fourier–Mellin transform across a closed vertical
strip `[a, b]`. -/
theorem norm_fourierMellin_le_endpoints_seminorm (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] {a b : ℝ} (hab : a ≤ b) (ϕ : StripSchwartzFun M (Set.Icc a b))
    {c : QuasiChar G} (hc : c ∈ M.quasiCharStrip (Set.Icc a b)) :
    ‖fourierMellin M μ ϕ c‖ ≤
      (stripSeminorm M (Set.Icc a b) ⟨a, Set.left_mem_Icc.mpr hab⟩ 2 1 ϕ +
        stripSeminorm M (Set.Icc a b) ⟨b, Set.right_mem_Icc.mpr hab⟩ 2 1 ϕ) *
        ∫ g : G, (1 + |M.logNorm g|)⁻¹ ^ 2 ∂μ := by
  rw [add_mul]
  exact (norm_fourierMellin_le_endpoints M μ hab ϕ hc).trans <|
    add_le_add (integral_normReal_rpow_mul_norm_le M μ ϕ (Set.left_mem_Icc.mpr hab))
      (integral_normReal_rpow_mul_norm_le M μ ϕ (Set.right_mem_Icc.mpr hab))

end IntegrabilityAndBounds

/-! ### Holomorphy and analyticity on open vertical strips -/

section Holomorphy

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Complex differentiability along a vertical fiber `s ↦ M.quasiCharOfPair ω s` at any interior
point `s₀` with `s₀.re ∈ I`, with explicit integral derivative. -/
theorem hasDerivAt_fourierMellin_fiber (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {I : Set ℝ} (hI : IsOpen I) (ϕ : StripSchwartzFun M I)
    (ω : _root_.PontryaginDual M.kerSubgroup) {s₀ : ℂ} (hs₀ : s₀.re ∈ I) :
    HasDerivAt (fun s : ℂ ↦ fourierMellin M μ ϕ (M.quasiCharOfPair ω s))
      (∫ g : G, (M.logNorm g : ℂ) * ϕ g * (M.quasiCharOfPair ω s₀).eval g ∂μ) s₀ := by
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hI s₀.re hs₀
  set δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hδ_lt : δ < ε := half_lt_self hε_pos
  set a₁ : ℝ := s₀.re - δ
  set a₂ : ℝ := s₀.re + δ
  have ha₁ : a₁ ∈ I := hε <| by
    rw [Metric.mem_ball, Real.dist_eq, show a₁ - s₀.re = -δ by dsimp [a₁]; ring, abs_neg,
      abs_of_pos hδ_pos]
    exact hδ_lt
  have ha₂ : a₂ ∈ I := hε <| by
    rw [Metric.mem_ball, Real.dist_eq, show a₂ - s₀.re = δ by dsimp [a₂]; ring, abs_of_pos hδ_pos]
    exact hδ_lt
  set C₁ : ℝ := stripSeminorm M I ⟨a₁, ha₁⟩ 3 1 ϕ
  set C₂ : ℝ := stripSeminorm M I ⟨a₂, ha₂⟩ 3 1 ϕ
  let F : ℂ → G → ℂ := fun s g ↦ ϕ g * (M.quasiCharOfPair ω s).eval g
  let F' : ℂ → G → ℂ := fun s g ↦ (M.logNorm g : ℂ) * ϕ g * (M.quasiCharOfPair ω s).eval g
  let bound : G → ℝ := fun g ↦ (C₁ + C₂) * (1 + |M.logNorm g|)⁻¹ ^ 2
  have hmain :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F') (bound := bound)
      (s := Metric.ball s₀ δ) (x₀ := s₀)
      (Metric.ball_mem_nhds s₀ hδ_pos)
      (Filter.Eventually.of_forall fun s ↦
        (ϕ.continuous.mul (M.quasiCharOfPair ω s).continuous_eval).aestronglyMeasurable)
      (integrable_mul_quasiChar M μ ϕ (by simpa using hs₀))
      ((((Complex.continuous_ofReal.comp M.continuous_logNorm).mul ϕ.continuous).mul
        (M.quasiCharOfPair ω s₀).continuous_eval).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun g s hs ↦ by
        have hre_dist : |s.re - s₀.re| < δ := by
          have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
          exact h1.trans_lt (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs)
        have hre_mem : s.re ∈ Set.Icc a₁ a₂ := by
          rw [abs_lt] at hre_dist
          exact ⟨by dsimp [a₁]; linarith, by dsimp [a₂]; linarith⟩
        have hpos : 0 < (1 + |M.logNorm g|) ^ 2 := by positivity
        dsimp only [F', bound]
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
        have hnorm : ‖(M.logNorm g : ℂ) * ϕ g * (M.quasiCharOfPair ω s).eval g‖ =
            |M.logNorm g| * ‖ϕ g‖ * Real.exp (s.re * M.logNorm g) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, M.norm_eval_quasiChar,
            M.exponent_quasiCharOfPair]
        rw [hnorm]
        have hstep1 : (1 + |M.logNorm g|) ^ 2 *
              (|M.logNorm g| * ‖ϕ g‖ * Real.exp (s.re * M.logNorm g)) ≤
            (1 + |M.logNorm g|) ^ 3 * (Real.exp (s.re * M.logNorm g) * ‖ϕ g‖) := by
          have hpow3 : (1 + |M.logNorm g|) ^ 3 = (1 + |M.logNorm g|) ^ 2 * (1 + |M.logNorm g|) := by
            ring
          rw [hpow3]
          have hle : |M.logNorm g| ≤ 1 + |M.logNorm g| := by linarith
          calc
            (1 + |M.logNorm g|) ^ 2 * (|M.logNorm g| * ‖ϕ g‖ * Real.exp (s.re * M.logNorm g))
              = (1 + |M.logNorm g|) ^ 2 * |M.logNorm g| *
                  (Real.exp (s.re * M.logNorm g) * ‖ϕ g‖) := by
                ring
            _ ≤ (1 + |M.logNorm g|) ^ 2 * (1 + |M.logNorm g|) *
                  (Real.exp (s.re * M.logNorm g) * ‖ϕ g‖) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
        have hstep2 : (1 + |M.logNorm g|) ^ 3 * (Real.exp (s.re * M.logNorm g) * ‖ϕ g‖) ≤
            (1 + |M.logNorm g|) ^ 3 * (Real.exp (a₁ * M.logNorm g) * ‖ϕ g‖) +
              (1 + |M.logNorm g|) ^ 3 * (Real.exp (a₂ * M.logNorm g) * ‖ϕ g‖) := by
          rw [← mul_add, ← add_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (exp_mul_le_exp_add_exp_of_mem_Icc hre_mem) (norm_nonneg _))
            (by positivity)
        exact hstep1.trans <| hstep2.trans <|
          add_le_add (le_stripSeminorm_one M ha₁ 3 ϕ g) (le_stripSeminorm_one M ha₂ 3 ϕ g))
      ((M.integrable_inv_one_add_abs_logNorm_sq μ).const_mul (C₁ + C₂))
      (Filter.Eventually.of_forall fun g s _ ↦ hasDerivAt_mul_quasiCharOfPair M ω (ϕ g) g s)
  exact hmain.2

/-- On an open exponent set `I`, the Fourier–Mellin transform is complex differentiable along every
vertical strip fiber `{s : ℂ | s.re ∈ I}`. -/
theorem differentiableOn_fourierMellin_fiber (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] {I : Set ℝ} (hI : IsOpen I) (ϕ : StripSchwartzFun M I)
    (ω : _root_.PontryaginDual M.kerSubgroup) :
    DifferentiableOn ℂ (fun s : ℂ ↦ fourierMellin M μ ϕ (M.quasiCharOfPair ω s))
      {s : ℂ | s.re ∈ I} :=
  fun _ hs₀ ↦
    (hasDerivAt_fourierMellin_fiber M μ hI ϕ ω hs₀).differentiableAt.differentiableWithinAt

/-- On an open exponent set `I`, the Fourier–Mellin transform is complex analytic on every vertical
strip fiber `{s : ℂ | s.re ∈ I}`. -/
theorem analyticOnNhd_fourierMellin_fiber (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] {I : Set ℝ} (hI : IsOpen I) (ϕ : StripSchwartzFun M I)
    (ω : _root_.PontryaginDual M.kerSubgroup) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ fourierMellin M μ ϕ (M.quasiCharOfPair ω s))
      {s : ℂ | s.re ∈ I} :=
  (differentiableOn_fourierMellin_fiber M μ hI ϕ ω).analyticOnNhd
    (hI.preimage Complex.continuous_re)

end Holomorphy

/-! ### Integration by parts and symbol intertwining -/

section SymbolIntertwining

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Integration by parts along a one-parameter subgroup `b` for the Fourier–Mellin transform. -/
theorem charSlope_mul_fourierMellin_eq_neg (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] {I : Set ℝ} (b : OneParamSubgroup G) (ϕ : StripSchwartzFun M I)
    {c : QuasiChar G} (hc : c ∈ M.quasiCharStrip I) :
    charSlope b c * fourierMellin M μ ϕ c =
      -fourierMellin M μ (StripSchwartzFun.diffOp M I (dirDerivOp b) ϕ) c := by
  let ψ : StripSchwartzFun M I := StripSchwartzFun.diffOp M I (dirDerivOp b) ϕ
  let F : ℝ → G → ℂ := fun t g ↦ ϕ (g * b t) * c.eval (g * b t)
  let F' : ℝ → G → ℂ := fun t g ↦
    ψ (g * b t) * c.eval (g * b t) + ϕ (g * b t) * (charSlope b c * c.eval (g * b t))
  set a : ℝ := M.exponent c
  set C₁ : ℝ := stripSeminorm M I ⟨a, hc⟩ 2 1 ψ
  set C₂ : ℝ := stripSeminorm M I ⟨a, hc⟩ 2 1 ϕ
  let K : ℝ := (1 + |M.oneParamSlope b|) ^ 2 * (C₁ + ‖charSlope b c‖ * C₂)
  let bound : G → ℝ := fun g ↦ K * (1 + |M.logNorm g|)⁻¹ ^ 2
  have hconst : (fun t : ℝ ↦ ∫ g : G, F t g ∂μ) = fun _ : ℝ ↦ fourierMellin M μ ϕ c := by
    funext t
    exact integral_mul_right_eq_self (fun x : G ↦ ϕ x * c.eval x) (b t)
  have hzero : HasDerivAt (fun t : ℝ ↦ ∫ g : G, F t g ∂μ) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const (0 : ℝ) (fourierMellin M μ ϕ c)
  have hderiv : HasDerivAt (fun t : ℝ ↦ ∫ g : G, F t g ∂μ) (∫ g : G, F' 0 g ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
      (bound := bound) (s := Metric.ball (0 : ℝ) 1) (x₀ := (0 : ℝ))
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Filter.Eventually.of_forall fun t ↦
        ((ϕ.continuous.comp (continuous_id.mul continuous_const)).mul
          (c.continuous_eval.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
      (by simpa [F] using integrable_mul_quasiChar M μ ϕ hc)
      (by
        have h0 : F' 0 = fun g : G ↦ ψ g * c.eval g + ϕ g * (charSlope b c * c.eval g) := by
          funext g
          simp [F']
        rw [h0]
        exact ((ψ.continuous.mul c.continuous_eval).add
          (ϕ.continuous.mul (continuous_const.mul c.continuous_eval))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun g t ht ↦ by
        have ht' : |t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
        set x : G := g * b t
        set val : ℂ := ψ x * c.eval x + ϕ x * (charSlope b c * c.eval x)
        have hpos : 0 < (1 + |M.logNorm g|) ^ 2 := by positivity
        dsimp only [F', bound, K]
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
        have hsq : (1 + |M.logNorm g|) ^ 2 ≤
            (1 + |M.oneParamSlope b|) ^ 2 * (1 + |M.logNorm x|) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (one_add_abs_logNorm_le_shift M b g ht') 2
        have hFx : (1 + |M.logNorm x|) ^ 2 * ‖val‖ ≤ C₁ + ‖charSlope b c‖ * C₂ := by
          have htri : ‖val‖ ≤ Real.exp (a * M.logNorm x) * ‖ψ x‖ +
              ‖charSlope b c‖ * (Real.exp (a * M.logNorm x) * ‖ϕ x‖) := by
            calc
              ‖val‖ ≤ ‖ψ x * c.eval x‖ + ‖ϕ x * (charSlope b c * c.eval x)‖ := norm_add_le _ _
              _ = Real.exp (a * M.logNorm x) * ‖ψ x‖ +
                    ‖charSlope b c‖ * (Real.exp (a * M.logNorm x) * ‖ϕ x‖) := by
                  rw [norm_mul, norm_mul, norm_mul, M.norm_eval_quasiChar]
                  dsimp [a]
                  ring
          have hwx : 0 ≤ (1 + |M.logNorm x|) ^ 2 := by positivity
          calc
            (1 + |M.logNorm x|) ^ 2 * ‖val‖
              ≤ (1 + |M.logNorm x|) ^ 2 * (Real.exp (a * M.logNorm x) * ‖ψ x‖) +
                  ‖charSlope b c‖ *
                    ((1 + |M.logNorm x|) ^ 2 * (Real.exp (a * M.logNorm x) * ‖ϕ x‖)) := by
                have hmul := mul_le_mul_of_nonneg_left htri hwx
                linarith
            _ ≤ C₁ + ‖charSlope b c‖ * C₂ :=
                add_le_add (le_stripSeminorm_one M hc 2 ψ x)
                  (mul_le_mul_of_nonneg_left (le_stripSeminorm_one M hc 2 ϕ x) (norm_nonneg _))
        calc
          (1 + |M.logNorm g|) ^ 2 * ‖val‖
            ≤ ((1 + |M.oneParamSlope b|) ^ 2 * (1 + |M.logNorm x|) ^ 2) * ‖val‖ :=
              mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
          _ = (1 + |M.oneParamSlope b|) ^ 2 * ((1 + |M.logNorm x|) ^ 2 * ‖val‖) := by ring
          _ ≤ (1 + |M.oneParamSlope b|) ^ 2 * (C₁ + ‖charSlope b c‖ * C₂) :=
              mul_le_mul_of_nonneg_left hFx (by positivity))
      ((M.integrable_inv_one_add_abs_logNorm_sq μ).const_mul K)
      (Filter.Eventually.of_forall fun g t _ ↦
        hasDerivAt_along_mul_quasiChar b ϕ.toSmoothFun c g t)).2
  have hsum_zero : ∫ g : G, F' 0 g ∂μ = 0 := hderiv.unique hzero
  have hint1 : Integrable (fun g : G ↦ ψ g * c.eval g) μ := integrable_mul_quasiChar M μ ψ hc
  have hint2 : Integrable (fun g : G ↦ charSlope b c * (ϕ g * c.eval g)) μ :=
    (integrable_mul_quasiChar M μ ϕ hc).const_mul (charSlope b c)
  have heval : ∫ g : G, F' 0 g ∂μ =
      fourierMellin M μ ψ c + charSlope b c * fourierMellin M μ ϕ c := by
    have hfun : F' 0 = fun g : G ↦ ψ g * c.eval g + charSlope b c * (ϕ g * c.eval g) := by
      funext g
      simp only [F', OneParamSubgroup.map_zero, mul_one]
      ring
    rw [hfun, integral_add hint1 hint2, integral_const_mul, ← fourierMellin_def,
      ← fourierMellin_def]
  rw [heval] at hsum_zero
  exact eq_neg_of_add_eq_zero_right hsum_zero

/-- Symbol intertwining identity for the Fourier–Mellin transform: multiplying the transform by
`symbol D c` corresponds to applying the formal adjoint `formalAdjoint D` to the test function. -/
theorem symbol_mul_fourierMellin_eq (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {I : Set ℝ} (D : invariantDiffOpAlgebra G) (ϕ : StripSchwartzFun M I) {c : QuasiChar G}
    (hc : c ∈ M.quasiCharStrip I) :
    symbol D c * fourierMellin M μ ϕ c =
      fourierMellin M μ (StripSchwartzFun.diffOp M I (formalAdjoint D) ϕ) c := by
  rcases D with ⟨D, hD⟩
  induction hD using Algebra.adjoin_induction generalizing ϕ with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    change symbol (dirDerivOp b) c * fourierMellin M μ ϕ c =
      fourierMellin M μ (StripSchwartzFun.diffOp M I (formalAdjoint (dirDerivOp b)) ϕ) c
    rw [symbol_dirDerivOp, formalAdjoint_dirDerivOp, stripDiffOp_neg, fourierMellin_neg]
    exact charSlope_mul_fourierMellin_eq_neg M μ b ϕ hc
  | algebraMap z =>
    change symbol (algebraMap ℂ (invariantDiffOpAlgebra G) z) c * fourierMellin M μ ϕ c =
      fourierMellin M μ (StripSchwartzFun.diffOp M I
        (formalAdjoint (algebraMap ℂ (invariantDiffOpAlgebra G) z)) ϕ) c
    rw [symbol_algebraMap, formalAdjoint_algebraMap, stripDiffOp_algebraMap, fourierMellin_smul]
  | add x y hx hy ihx ihy =>
    change symbol (⟨x, hx⟩ + ⟨y, hy⟩) c * fourierMellin M μ ϕ c =
      fourierMellin M μ (StripSchwartzFun.diffOp M I (formalAdjoint (⟨x, hx⟩ + ⟨y, hy⟩)) ϕ) c
    rw [symbol_add, add_mul, ihx ϕ, ihy ϕ, formalAdjoint_add, stripDiffOp_add,
      fourierMellin_add M μ _ _ hc]
  | mul x y hx hy ihx ihy =>
    change symbol (⟨x, hx⟩ * ⟨y, hy⟩) c * fourierMellin M μ ϕ c =
      fourierMellin M μ (StripSchwartzFun.diffOp M I (formalAdjoint (⟨x, hx⟩ * ⟨y, hy⟩)) ϕ) c
    rw [symbol_mul, mul_assoc, ihy ϕ, ihx _, formalAdjoint_mul, stripDiffOp_mul]

end SymbolIntertwining

/-! ### Uniform Riemann–Lebesgue estimates -/

section UniformRiemannLebesgue

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Endpoint `L¹` bound for `‖symbol D c‖ * ‖fourierMellin M μ ϕ c‖` over a closed strip `[a, b]`.
-/
theorem norm_symbol_mul_fourierMellin_le_endpoints (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] {a b : ℝ} (hab : a ≤ b) (D : invariantDiffOpAlgebra G)
    (ϕ : StripSchwartzFun M (Set.Icc a b)) {c : QuasiChar G}
    (hc : c ∈ M.quasiCharStrip (Set.Icc a b)) :
    ‖symbol D c‖ * ‖fourierMellin M μ ϕ c‖ ≤
      (∫ g : G, M.normReal g ^ a * ‖(formalAdjoint D).1 ϕ.toSmoothFun g‖ ∂μ) +
        ∫ g : G, M.normReal g ^ b * ‖(formalAdjoint D).1 ϕ.toSmoothFun g‖ ∂μ := by
  rw [← norm_mul, symbol_mul_fourierMellin_eq M μ D ϕ hc]
  simpa only [StripSchwartzFun.diffOp_apply] using
    norm_fourierMellin_le_endpoints M μ hab
      (StripSchwartzFun.diffOp M (Set.Icc a b) (formalAdjoint D) ϕ) hc

/-- Endpoint strip-seminorm bound for `‖symbol D c‖ * ‖fourierMellin M μ ϕ c‖` over a closed strip
`[a, b]`. -/
theorem norm_symbol_mul_fourierMellin_le_endpoints_seminorm (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] {a b : ℝ} (hab : a ≤ b) (D : invariantDiffOpAlgebra G)
    (ϕ : StripSchwartzFun M (Set.Icc a b)) {c : QuasiChar G}
    (hc : c ∈ M.quasiCharStrip (Set.Icc a b)) :
    ‖symbol D c‖ * ‖fourierMellin M μ ϕ c‖ ≤
      (stripSeminorm M (Set.Icc a b) ⟨a, Set.left_mem_Icc.mpr hab⟩ 2
          (M.shiftDiffOp a (formalAdjoint D)) ϕ +
        stripSeminorm M (Set.Icc a b) ⟨b, Set.right_mem_Icc.mpr hab⟩ 2
          (M.shiftDiffOp b (formalAdjoint D)) ϕ) *
        ∫ g : G, (1 + |M.logNorm g|)⁻¹ ^ 2 ∂μ := by
  rw [← norm_mul, symbol_mul_fourierMellin_eq M μ D ϕ hc]
  have h := norm_fourierMellin_le_endpoints_seminorm M μ hab
    (StripSchwartzFun.diffOp M (Set.Icc a b) (formalAdjoint D) ϕ) hc
  simpa only [stripSeminorm_diffOp, one_mul] using h

/-- **Uniform Riemann–Lebesgue lemma (multiplicative form on `[a, b]`).** On any von Neumann
bounded subset `B` of `StripSchwartzFun M (Set.Icc a b)`, `‖symbol D c‖ * ‖fourierMellin M μ ϕ c‖`
is uniformly bounded across `ϕ ∈ B` and `c ∈ M.quasiCharStrip (Set.Icc a b)`. -/
theorem uniform_riemann_lebesgue_Icc_mul (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {a b : ℝ} (hab : a ≤ b) (D : invariantDiffOpAlgebra G)
    {B : Set (StripSchwartzFun M (Set.Icc a b))} (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ϕ ∈ B, ∀ c ∈ M.quasiCharStrip (Set.Icc a b),
      ‖symbol D c‖ * ‖fourierMellin M μ ϕ c‖ ≤ C := by
  have hbdd := (isVonNBounded_stripSchwartzFun_iff M (Set.Icc a b)).mp hB
  obtain ⟨Ca, hCa⟩ := hbdd a (Set.left_mem_Icc.mpr hab) 2 (M.shiftDiffOp a (formalAdjoint D))
  obtain ⟨Cb, hCb⟩ := hbdd b (Set.right_mem_Icc.mpr hab) 2 (M.shiftDiffOp b (formalAdjoint D))
  set I₀ : ℝ := ∫ g : G, (1 + |M.logNorm g|)⁻¹ ^ 2 ∂μ
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  refine ⟨(max Ca 0 + max Cb 0) * I₀ + 1, by positivity, fun ϕ hϕ c hc ↦ ?_⟩
  have hle := norm_symbol_mul_fourierMellin_le_endpoints_seminorm M μ hab D ϕ hc
  have hsum : stripSeminorm M (Set.Icc a b) ⟨a, Set.left_mem_Icc.mpr hab⟩ 2
        (M.shiftDiffOp a (formalAdjoint D)) ϕ +
      stripSeminorm M (Set.Icc a b) ⟨b, Set.right_mem_Icc.mpr hab⟩ 2
        (M.shiftDiffOp b (formalAdjoint D)) ϕ ≤ max Ca 0 + max Cb 0 :=
    add_le_add ((hCa ϕ hϕ).trans (le_max_left _ _)) ((hCb ϕ hϕ).trans (le_max_left _ _))
  calc
    ‖symbol D c‖ * ‖fourierMellin M μ ϕ c‖
      ≤ (max Ca 0 + max Cb 0) * I₀ := hle.trans (mul_le_mul_of_nonneg_right hsum hI₀)
    _ ≤ (max Ca 0 + max Cb 0) * I₀ + 1 := by linarith

/-- **Uniform Riemann–Lebesgue lemma (quotient form on `[a, b]`).** On any von Neumann bounded
subset `B` of `StripSchwartzFun M (Set.Icc a b)`, `‖fourierMellin M μ ϕ c‖ ≤ C / ‖symbol D c‖`
uniformly whenever `symbol D c ≠ 0`. -/
theorem uniform_riemann_lebesgue_Icc (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {a b : ℝ} (hab : a ≤ b) (D : invariantDiffOpAlgebra G)
    {B : Set (StripSchwartzFun M (Set.Icc a b))} (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ϕ ∈ B, ∀ c ∈ M.quasiCharStrip (Set.Icc a b),
      symbol D c ≠ 0 → ‖fourierMellin M μ ϕ c‖ ≤ C / ‖symbol D c‖ := by
  obtain ⟨C, hC, hbound⟩ := uniform_riemann_lebesgue_Icc_mul M μ hab D hB
  refine ⟨C, hC, fun ϕ hϕ c hc hD ↦ ?_⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr hD), mul_comm]
  exact hbound ϕ hϕ c hc

/-- **Uniform Riemann–Lebesgue lemma on a vertical fiber over `[a, b]`.** -/
theorem uniform_riemann_lebesgue_Icc_fiber (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {a b : ℝ} (hab : a ≤ b) (D : invariantDiffOpAlgebra G)
    {B : Set (StripSchwartzFun M (Set.Icc a b))} (hB : Bornology.IsVonNBounded ℂ B)
    (ω : _root_.PontryaginDual M.kerSubgroup) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ ϕ ∈ B, ∀ c ∈ M.quasiCharStripFiber (Set.Icc a b) ω,
        M₀ ≤ ‖symbol D c‖ → ‖fourierMellin M μ ϕ c‖ ≤ C / ‖symbol D c‖ := by
  obtain ⟨C, hC, hbound⟩ := uniform_riemann_lebesgue_Icc M μ hab D hB
  exact ⟨C, hC, 1, zero_lt_one, fun ϕ hϕ c hc hM ↦
    hbound ϕ hϕ c hc.1 (norm_pos_iff.mp (by linarith))⟩

/-- **Uniform Riemann–Lebesgue lemma on a compact subinterval (multiplicative form).** -/
theorem uniform_riemann_lebesgue_compact_subinterval_mul (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] {I : Set ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (D : invariantDiffOpAlgebra G) {B : Set (StripSchwartzFun M I)}
    (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ϕ ∈ B, ∀ c ∈ M.quasiCharStrip (Set.Icc a₀ b₀),
      ‖symbol D c‖ * ‖fourierMellin M μ ϕ c‖ ≤ C := by
  have hB' : Bornology.IsVonNBounded ℂ ((StripSchwartzFun.restrict M hsub) '' B) :=
    hB.image (StripSchwartzFun.restrict M hsub)
  obtain ⟨C, hC, hbound⟩ := uniform_riemann_lebesgue_Icc_mul M μ hab D hB'
  refine ⟨C, hC, fun ϕ hϕ c hc ↦ ?_⟩
  simpa only [fourierMellin_restrict] using
    hbound (StripSchwartzFun.restrict M hsub ϕ) ⟨ϕ, hϕ, rfl⟩ c hc

/-- **Uniform Riemann–Lebesgue lemma on a compact subinterval (quotient form).** -/
theorem uniform_riemann_lebesgue_compact_subinterval (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] {I : Set ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (D : invariantDiffOpAlgebra G) {B : Set (StripSchwartzFun M I)}
    (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ϕ ∈ B, ∀ c ∈ M.quasiCharStrip (Set.Icc a₀ b₀),
      symbol D c ≠ 0 → ‖fourierMellin M μ ϕ c‖ ≤ C / ‖symbol D c‖ := by
  obtain ⟨C, hC, hbound⟩ := uniform_riemann_lebesgue_compact_subinterval_mul M μ hab hsub D hB
  refine ⟨C, hC, fun ϕ hϕ c hc hD ↦ ?_⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr hD), mul_comm]
  exact hbound ϕ hϕ c hc

/-- **Uniform Riemann–Lebesgue lemma on a vertical fiber over a compact subinterval.** -/
theorem uniform_riemann_lebesgue_compact_subinterval_fiber (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] {I : Set ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (D : invariantDiffOpAlgebra G) {B : Set (StripSchwartzFun M I)}
    (hB : Bornology.IsVonNBounded ℂ B) (ω : _root_.PontryaginDual M.kerSubgroup) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ ϕ ∈ B, ∀ c ∈ M.quasiCharStripFiber (Set.Icc a₀ b₀) ω,
        M₀ ≤ ‖symbol D c‖ → ‖fourierMellin M μ ϕ c‖ ≤ C / ‖symbol D c‖ := by
  obtain ⟨C, hC, hbound⟩ := uniform_riemann_lebesgue_compact_subinterval M μ hab hsub D hB
  exact ⟨C, hC, 1, zero_lt_one, fun ϕ hϕ c hc hM ↦
    hbound ϕ hϕ c hc.1 (norm_pos_iff.mp (by linarith))⟩

/-- **Uniform Riemann–Lebesgue lemma for a compact family on a vertical fiber over a compact
subinterval.** -/
theorem uniform_riemann_lebesgue_isCompact_compact_subinterval_fiber (M : ModulatedGroup G)
    (μ : Measure G) [μ.IsHaarMeasure] {I : Set ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hsub : Set.Icc a₀ b₀ ⊆ I) (D : invariantDiffOpAlgebra G) {K : Set (StripSchwartzFun M I)}
    (hK : IsCompact K) (ω : _root_.PontryaginDual M.kerSubgroup) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ ϕ ∈ K, ∀ c ∈ M.quasiCharStripFiber (Set.Icc a₀ b₀) ω,
        M₀ ≤ ‖symbol D c‖ → ‖fourierMellin M μ ϕ c‖ ≤ C / ‖symbol D c‖ :=
  uniform_riemann_lebesgue_compact_subinterval_fiber M μ hab hsub D (hK.isVonNBounded ℂ) ω

/-- **Higher-order uniform Riemann–Lebesgue estimate on `[a, b]`:** arbitrary powers
`‖symbol D c‖ ^ r * ‖fourierMellin M μ ϕ c‖` are uniformly bounded on von Neumann bounded subsets.
-/
theorem uniform_riemann_lebesgue_pow_Icc (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    (r : ℕ) {a b : ℝ} (hab : a ≤ b) (D : invariantDiffOpAlgebra G)
    {B : Set (StripSchwartzFun M (Set.Icc a b))} (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ϕ ∈ B, ∀ c ∈ M.quasiCharStrip (Set.Icc a b),
      ‖symbol D c‖ ^ r * ‖fourierMellin M μ ϕ c‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := uniform_riemann_lebesgue_Icc_mul M μ hab (D ^ r) hB
  refine ⟨C, hC, fun ϕ hϕ c hc ↦ ?_⟩
  simpa only [symbol_pow, norm_pow] using hbound ϕ hϕ c hc

/-- **Higher-order uniform Riemann–Lebesgue estimate on a compact subinterval:** arbitrary powers
`‖symbol D c‖ ^ r * ‖fourierMellin M μ ϕ c‖` are uniformly bounded on von Neumann bounded subsets.
-/
theorem uniform_riemann_lebesgue_pow_compact_subinterval (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] (r : ℕ) {I : Set ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (D : invariantDiffOpAlgebra G) {B : Set (StripSchwartzFun M I)}
    (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ϕ ∈ B, ∀ c ∈ M.quasiCharStrip (Set.Icc a₀ b₀),
      ‖symbol D c‖ ^ r * ‖fourierMellin M μ ϕ c‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := uniform_riemann_lebesgue_compact_subinterval_mul M μ hab hsub (D ^ r) hB
  refine ⟨C, hC, fun ϕ hϕ c hc ↦ ?_⟩
  simpa only [symbol_pow, norm_pow] using hbound ϕ hϕ c hc

end UniformRiemannLebesgue

end SchwartzBruhat
