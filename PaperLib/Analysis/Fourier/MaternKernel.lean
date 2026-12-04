module

public import PaperLib.Analysis.Sobolev.BesselKernel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Matérn Correlation Functions, Spectral Densities, and Bivariate Spectral Validity

Isotropic Matérn correlation functions `Real.maternCorrelation` on a finite-dimensional real inner
product space `E`, their exact heat-kernel subordination identity with `TauCeti.besselKernel`,
their angular-frequency Euclidean Fourier transform and inversion against the Matérn spectral
density `Real.maternSpectralDensity`, univariate positive definiteness in the sense of
`TauCeti.IsPositiveDefiniteSub`, and the bivariate Matérn spectral matrix with its pointwise
positive-semidefiniteness characterization via `Real.bivariateMaternSquaredCoherence` and the
Gneiting–Kleiber–Schlather (2010) cross-smoothness necessity condition `(ν₁ + ν₂) / 2 ≤ ν₁₂`.

## Main declarations

* `Real.maternCorrelation`, `Real.maternCorrelation_def`, `Real.maternCorrelation_zero`,
  `Real.maternCorrelation_neg`, `Real.maternCorrelation_of_ne_zero`,
  `Real.maternCorrelation_eq_of_norm_eq`, `Real.maternCorrelation_pos`,
  `Real.maternCorrelation_one_half`, `Real.maternCorrelation_three_halves`: Matérn correlation
  function, radiality, positivity, and half-integer closed forms.
* `Real.besselKernel_eq_mul_maternCorrelation`, `Real.continuous_maternCorrelation`,
  `Real.integrable_maternCorrelation`: exact bridge to `TauCeti.besselKernel`, continuity, and
  `L¹` integrability.
* `Real.maternSpectralDensity`, `Real.maternSpectralDensity_def`,
  `Real.maternSpectralDensity_pos`, `Real.maternSpectralDensity_neg`,
  `Real.maternSpectralDensity_eq_of_norm_eq`, `Real.continuous_maternSpectralDensity`,
  `Real.integrable_maternSpectralDensity`: Euclidean Matérn spectral density and basic properties.
* `Real.fourier_maternCorrelation`, `Real.integral_cexp_neg_inner_mul_maternCorrelation`,
  `Real.integral_cexp_inner_mul_maternSpectralDensity`, `Real.integral_maternSpectralDensity`,
  `Real.isPositiveDefiniteSub_maternCorrelation`: Fourier transform, inversion, unit spectral
  mass, and positive definiteness, with `EuclideanSpace ℝ (Fin d)` specializations
  `Real.integral_cexp_neg_inner_mul_maternCorrelation_euclideanSpace`,
  `Real.integral_cexp_inner_mul_maternSpectralDensity_euclideanSpace`, and
  `Real.integral_maternSpectralDensity_euclideanSpace`.
* `Real.bivariateMaternSquaredCoherence`, `Real.bivariateMaternSquaredCoherence_def`,
  `Real.bivariateMaternSquaredCoherence_nonneg`, `Real.bivariateMaternSquaredCoherence_neg`,
  `Real.bivariateMaternSquaredCoherence_eq_ratio`,
  `Real.bivariateMaternSquaredCoherence_eq_sq_of_eq`, `Real.bivariateMaternSpectralMatrix`,
  `Real.bivariateMaternSpectralMatrix_def`,
  `Real.bivariateMaternSpectralMatrix_apply_zero_zero`,
  `Real.bivariateMaternSpectralMatrix_apply_zero_one`,
  `Real.bivariateMaternSpectralMatrix_apply_one_zero`,
  `Real.bivariateMaternSpectralMatrix_apply_one_one`,
  `Real.bivariateMaternSpectralMatrix_isHermitian`,
  `Real.posSemidef_bivariateMaternSpectralMatrix_iff`,
  `Real.le_of_bivariateMaternSquaredCoherence_le_one`,
  `Real.le_of_posSemidef_bivariateMaternSpectralMatrix`,
  `Real.le_of_bivariateMaternSquaredCoherence_le_one_euclideanSpace`,
  `Real.posSemidef_bivariateMaternSpectralMatrix_witness`,
  `Real.exists_not_posSemidef_bivariateMaternSpectralMatrix_witness`: bivariate Matérn spectral
  matrix, squared coherence identity, pointwise PSD criterion, Gneiting–Kleiber–Schlather
  necessity, and valid/invalid witnesses on `EuclideanSpace ℝ (Fin 1)`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set
open scoped ComplexOrder FourierTransform InnerProductSpace Matrix Real Topology

namespace Real

/-! ### Matérn correlation function and half-integer closed forms -/

section MaternCorrelationBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- The isotropic **Matérn correlation function** of smoothness `ν` and inverse scale `a` on a
normed additive commutative group `E`:
`M_{ν, a}(h) = 1` for `h = 0` and `(2^(1 - ν) / Γ(ν)) * (a * ‖h‖)^ν * K_ν(a * ‖h‖)` for `h ≠ 0`. -/
def maternCorrelation (ν a : ℝ) (h : E) : ℝ :=
  if ‖h‖ = 0 then 1 else (2 ^ (1 - ν) / Gamma ν) * (a * ‖h‖) ^ ν * besselK ν (a * ‖h‖)

/-- Definitional formula for `Real.maternCorrelation`. -/
theorem maternCorrelation_def (ν a : ℝ) (h : E) :
    maternCorrelation ν a h =
      if ‖h‖ = 0 then 1 else (2 ^ (1 - ν) / Gamma ν) * (a * ‖h‖) ^ ν * besselK ν (a * ‖h‖) := by
  rfl

/-- At the origin, the Matérn correlation function equals `1`. -/
@[simp, grind =]
theorem maternCorrelation_zero (ν a : ℝ) : maternCorrelation ν a (0 : E) = 1 := by
  simp [maternCorrelation_def]

/-- The Matérn correlation function is even. -/
@[simp, grind =]
theorem maternCorrelation_neg (ν a : ℝ) (h : E) :
    maternCorrelation ν a (-h) = maternCorrelation ν a h := by
  rw [maternCorrelation_def, maternCorrelation_def, norm_neg]

/-- Formula for `Real.maternCorrelation` at a nonzero lag `h ≠ 0`. -/
theorem maternCorrelation_of_ne_zero (ν a : ℝ) {h : E} (hh : h ≠ 0) :
    maternCorrelation ν a h =
      (2 ^ (1 - ν) / Gamma ν) * (a * ‖h‖) ^ ν * besselK ν (a * ‖h‖) := by
  simp [maternCorrelation_def, norm_ne_zero_iff.mpr hh]

/-- Radiality (isotropy) of `Real.maternCorrelation`: equal norms give equal values. -/
theorem maternCorrelation_eq_of_norm_eq (ν a : ℝ) {h₁ h₂ : E} (hnorm : ‖h₁‖ = ‖h₂‖) :
    maternCorrelation ν a h₁ = maternCorrelation ν a h₂ := by
  rw [maternCorrelation_def, maternCorrelation_def, hnorm]

/-- For `0 < ν` and `0 < a`, the Matérn correlation function is strictly positive everywhere. -/
theorem maternCorrelation_pos {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (h : E) :
    0 < maternCorrelation ν a h := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [maternCorrelation_of_ne_zero ν a hh]
    have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hγ : 0 < Gamma ν := Gamma_pos_of_pos hν
    have hK : 0 < besselK ν (a * ‖h‖) := besselK_pos ν (mul_pos ha hnorm)
    positivity

/-- Half-integer Matérn closed form at smoothness `ν = 1 / 2`: for `0 < a`,
`M_{1/2, a}(h) = exp (-a * ‖h‖)`. -/
theorem maternCorrelation_one_half {a : ℝ} (ha : 0 < a) (h : E) :
    maternCorrelation (1 / 2) a h = exp (-a * ‖h‖) := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [maternCorrelation_of_ne_zero _ _ hh]
    set x : ℝ := a * ‖h‖
    have hx : 0 < x := mul_pos ha (norm_pos_iff.mpr hh)
    rw [besselK_one_half hx, Gamma_one_half_eq,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
    have hsq : (sqrt 2 / sqrt π * sqrt x * sqrt (π / (2 * x))) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, div_pow, sq_sqrt zero_le_two, sq_sqrt pi_pos.le, sq_sqrt hx.le,
        sq_sqrt (by positivity)]
      field_simp [pi_ne_zero, hx.ne']
    have hpos : 0 < sqrt 2 / sqrt π * sqrt x * sqrt (π / (2 * x)) := by positivity
    have hprod := (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
    calc sqrt 2 / sqrt π * sqrt x * (sqrt (π / (2 * x)) * exp (-x))
        = (sqrt 2 / sqrt π * sqrt x * sqrt (π / (2 * x))) * exp (-x) := by ring
      _ = exp (-a * ‖h‖) := by rw [hprod, one_mul]; simp [x, neg_mul]

/-- Half-integer Matérn closed form at smoothness `ν = 3 / 2`: for `0 < a`,
`M_{3/2, a}(h) = (1 + a * ‖h‖) * exp (-a * ‖h‖)`. -/
theorem maternCorrelation_three_halves {a : ℝ} (ha : 0 < a) (h : E) :
    maternCorrelation (3 / 2) a h = (1 + a * ‖h‖) * exp (-a * ‖h‖) := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [maternCorrelation_of_ne_zero _ _ hh]
    set x : ℝ := a * ‖h‖
    have hx : 0 < x := mul_pos ha (norm_pos_iff.mpr hh)
    have hγ : Gamma (3 / 2 : ℝ) = sqrt π / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Gamma_add_one (by norm_num), Gamma_one_half_eq]
      ring
    have h2 : (2 : ℝ) ^ (1 - (3 / 2 : ℝ)) = (sqrt 2)⁻¹ := by
      rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by ring, rpow_neg zero_le_two, ← sqrt_eq_rpow]
    have hx32 : x ^ (3 / 2 : ℝ) = x * sqrt x := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, rpow_add hx, rpow_one, ← sqrt_eq_rpow]
    rw [besselK_three_halves hx, hγ, h2, hx32]
    have hsq : ((sqrt 2)⁻¹ / (sqrt π / 2) * sqrt x * sqrt (π / (2 * x))) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, div_pow, inv_pow, div_pow, sq_sqrt zero_le_two, sq_sqrt pi_pos.le,
        sq_sqrt hx.le, sq_sqrt (by positivity)]
      field_simp [pi_ne_zero, hx.ne']
    have hpos : 0 < (sqrt 2)⁻¹ / (sqrt π / 2) * sqrt x * sqrt (π / (2 * x)) := by positivity
    have hprod := (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
    have hxmul : x * (1 + 1 / x) = 1 + x := by field_simp [hx.ne']; ring
    calc (sqrt 2)⁻¹ / (sqrt π / 2) * (x * sqrt x) *
          (sqrt (π / (2 * x)) * exp (-x) * (1 + 1 / x))
        = ((sqrt 2)⁻¹ / (sqrt π / 2) * sqrt x * sqrt (π / (2 * x))) *
            (x * (1 + 1 / x)) * exp (-x) := by ring
      _ = (1 + a * ‖h‖) * exp (-a * ‖h‖) := by rw [hprod, one_mul, hxmul]; simp [x, neg_mul]

/-- For `0 < ν` and `0 < a`, the Matérn correlation function `h ↦ M_{ν, a}(h)` is continuous on
every normed additive commutative group `E`. -/
theorem continuous_maternCorrelation {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Continuous (maternCorrelation ν a : E → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro h₀
  by_cases hh₀ : h₀ = 0
  · subst hh₀
    rw [continuousAt_iff_punctured_nhds, maternCorrelation_zero]
    have hnorm_tend : Tendsto (fun h : E ↦ a * ‖h‖) (𝓝[≠] (0 : E)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun h : E ↦ a * ‖h‖) := continuous_const.mul continuous_norm
        simpa using (hcont.tendsto (0 : E)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact mul_pos ha (norm_pos_iff.mpr hh)
    have hlim := ((tendsto_rpow_mul_besselK_nhdsGT_zero hν).comp hnorm_tend).const_mul
      (2 ^ (1 - ν) / Gamma ν)
    have hval : (2 ^ (1 - ν) / Gamma ν) * ((2 : ℝ) ^ (ν - 1) * Gamma ν) = 1 := by
      have h2 : (2 : ℝ) ^ (1 - ν) * (2 : ℝ) ^ (ν - 1) = 1 := by
        rw [← rpow_add two_pos, show (1 - ν) + (ν - 1) = 0 by ring, rpow_zero]
      rw [show (2 ^ (1 - ν) / Gamma ν) * ((2 : ℝ) ^ (ν - 1) * Gamma ν) =
            (2 ^ (1 - ν) * 2 ^ (ν - 1)) * (Gamma ν / Gamma ν) by ring,
        h2, div_self (Gamma_pos_of_pos hν).ne', mul_one]
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    dsimp only [Function.comp_apply]
    rw [maternCorrelation_of_ne_zero ν a hh, mul_assoc]
  · have hpos : 0 < a * ‖h₀‖ := mul_pos ha (norm_pos_iff.mpr hh₀)
    have hcont_arg : ContinuousAt (fun h : E ↦ a * ‖h‖) h₀ :=
      (continuous_const.mul continuous_norm).continuousAt
    have hcont_K : ContinuousAt (fun h : E ↦ besselK ν (a * ‖h‖)) h₀ :=
      ContinuousAt.comp (g := besselK ν) (f := fun h : E ↦ a * ‖h‖)
        ((contDiffOn_besselK_Ioi ν).continuousOn.continuousAt (Ioi_mem_nhds hpos)) hcont_arg
    have hcont_rhs : ContinuousAt
        (fun h : E ↦ (2 ^ (1 - ν) / Gamma ν) * (a * ‖h‖) ^ ν * besselK ν (a * ‖h‖)) h₀ :=
      (continuousAt_const.mul (hcont_arg.rpow_const (Or.inl hpos.ne'))).mul hcont_K
    refine hcont_rhs.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hh₀] with h hh
    exact (maternCorrelation_of_ne_zero ν a hh).symm

end MaternCorrelationBasic

/-! ### Exact subordination bridge to `TauCeti.besselKernel` and `L¹` integrability -/

section BesselKernelBridge

private lemma integral_subordination_besselK (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-u - r ^ 2 / (4 * u)) =
      (2 : ℝ) ^ (1 - ν) * r ^ ν * besselK ν r := by
  have hr2 : 0 < r / 2 := half_pos hr
  let F : ℝ → ℝ := fun w ↦ w ^ (ν - 1) * exp (-w - r ^ 2 / (4 * w))
  have hsub := integral_comp_mul_left_Ioi F 0 hr2
  rw [mul_zero, smul_eq_mul] at hsub
  have hcongr : ∫ v in Ioi (0 : ℝ), F (r / 2 * v) =
      (r / 2) ^ (ν - 1) * ∫ v in Ioi (0 : ℝ), v ^ (ν - 1) * exp (-(r / 2) * (v + v⁻¹)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    dsimp only [F]
    rw [mul_rpow hr2.le hv.le, mul_assoc]
    congr 2; congr 1; field_simp [hr.ne', hv.ne']; ring
  have hpow : (r / 2) * (r / 2) ^ (ν - 1) * 2 = (2 : ℝ) ^ (1 - ν) * r ^ ν := by
    have h1 : (r / 2) * (r / 2) ^ (ν - 1) = (r / 2) ^ ν := by
      conv_rhs => rw [show ν = 1 + (ν - 1) by ring, rpow_add hr2, rpow_one]
    rw [h1, div_rpow hr.le zero_le_two, show (1 - ν : ℝ) = 1 + (-ν) by ring,
      rpow_add two_pos, rpow_one, rpow_neg zero_le_two]
    ring
  have hint : ∫ w in Ioi (0 : ℝ), F w =
      (r / 2) * ((r / 2) ^ (ν - 1) *
        ∫ v in Ioi (0 : ℝ), v ^ (ν - 1) * exp (-(r / 2) * (v + v⁻¹))) := by
    rw [← hcongr, hsub, mul_inv_cancel_left₀ hr2.ne']
  rw [show (∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-u - r ^ 2 / (4 * u))) =
        ∫ w in Ioi (0 : ℝ), F w from rfl,
    hint, besselK_eq_basset_integral ν hr]
  linear_combination (1 / 2) *
    (∫ v in Ioi (0 : ℝ), v ^ (ν - 1) * exp (-(r / 2) * (v + v⁻¹))) * hpow

/-- **Exact subordination bridge between `TauCeti.besselKernel` and `Real.maternCorrelation`**:
for `0 < ν`, `0 < a`, and every `h : E` (including `h = 0`), with `d = Module.finrank ℝ E`,
`TauCeti.besselKernel (2 * ν + d) ((a / (2 * π)) • h)` equals
`(π^(d / 2) * Γ(ν) / Γ(ν + d / 2)) * M_{ν, a}(h)`. -/
theorem besselKernel_eq_mul_maternCorrelation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (h : E) :
    TauCeti.besselKernel (2 * ν + (Module.finrank ℝ E : ℝ)) ((a / (2 * π)) • h) =
      (π ^ ((Module.finrank ℝ E : ℝ) / 2) * Gamma ν /
        Gamma (ν + (Module.finrank ℝ E : ℝ) / 2)) * maternCorrelation ν a h := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  rw [TauCeti.besselKernel_def, show (2 * ν + d) / 2 = ν + d / 2 by ring]
  have hint_eq :
      (∫ u in Ioi (0 : ℝ), u ^ (ν + d / 2 - 1) * exp (-u) *
          TauCeti.heatKernel (u / (2 * π) ^ 2) ((a / (2 * π)) • h)) =
      π ^ (d / 2) *
        ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-u - (a * ‖h‖) ^ 2 / (4 * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [TauCeti.heatKernel_apply,
      show 4 * π * (u / (2 * π) ^ 2) = u / π by field_simp [pi_ne_zero]; ring,
      show (u / π) ^ (-d / 2) = π ^ (d / 2) * u ^ (-d / 2) by
        rw [div_rpow hu.le pi_pos.le, show -d / 2 = -(d / 2) by ring, rpow_neg pi_pos.le,
          div_inv_eq_mul, mul_comm]]
    have hupow : u ^ (ν + d / 2 - 1) * u ^ (-d / 2) = u ^ (ν - 1) := by
      rw [← rpow_add hu]; congr 1; ring
    have hexp : -‖(a / (2 * π)) • h‖ ^ 2 / (4 * (u / (2 * π) ^ 2)) = -(a * ‖h‖) ^ 2 / (4 * u) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < a / (2 * π)),
        mul_pow, div_pow, mul_pow]
      field_simp [pi_ne_zero, hu.ne']
    rw [hexp, show -u - (a * ‖h‖) ^ 2 / (4 * u) = -u + -(a * ‖h‖) ^ 2 / (4 * u) by ring, exp_add]
    linear_combination π ^ (d / 2) * exp (-u) * exp (-(a * ‖h‖) ^ 2 / (4 * u)) * hupow
  rw [hint_eq]
  by_cases hh : h = 0
  · subst hh
    simp only [norm_zero, mul_zero, zero_pow two_ne_zero, zero_div, sub_zero,
      maternCorrelation_zero, mul_one]
    have hγ : ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-u) = Gamma ν := by
      rw [Gamma_eq_integral hν]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
    rw [hγ]; ring
  · rw [integral_subordination_besselK ν (mul_pos ha (norm_pos_iff.mpr hh)),
      maternCorrelation_of_ne_zero ν a hh]
    field_simp [(Gamma_pos_of_pos hν).ne']

/-- For `0 < ν` and `0 < a`, the Matérn correlation function is integrable on every
finite-dimensional real inner product space `E`. -/
theorem integrable_maternCorrelation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Integrable (maternCorrelation ν a : E → ℝ) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set C : ℝ := π ^ (d / 2) * Gamma ν / Gamma (ν + d / 2)
  have hC : 0 < C := by
    have := Gamma_pos_of_pos hν; have := Gamma_pos_of_pos (by positivity : 0 < ν + d / 2)
    positivity
  have hcomp : Integrable (fun h : E ↦ TauCeti.besselKernel (2 * ν + d) ((a / (2 * π)) • h)) :=
    (TauCeti.integrable_besselKernel (E := E) (by positivity)).comp_smul (by positivity)
  have heq : (maternCorrelation ν a : E → ℝ) =
      fun h : E ↦ C⁻¹ * TauCeti.besselKernel (2 * ν + d) ((a / (2 * π)) • h) :=
    funext fun h ↦ by
      rw [besselKernel_eq_mul_maternCorrelation hν ha h, inv_mul_cancel_left₀ hC.ne']
  exact heq ▸ hcomp.const_mul C⁻¹

end BesselKernelBridge

/-! ### Matérn spectral density, Fourier transform, inversion, and positive definiteness -/

section MaternSpectralDensity

variable {E : Type*} [NormedAddCommGroup E]

/-- The isotropic Euclidean **Matérn spectral density** in dimension `d` with smoothness `ν` and
inverse scale `a`:
`f_{d, ν, a}(ω) = (Γ(ν + d / 2) / (π^(d / 2) * Γ(ν))) * (a^(2 * ν) / (a² + ‖ω‖²)^(ν + d / 2))`. -/
def maternSpectralDensity (d : ℕ) (ν a : ℝ) (ω : E) : ℝ :=
  (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
    (a ^ (2 * ν) / (a ^ 2 + ‖ω‖ ^ 2) ^ (ν + (d : ℝ) / 2))

/-- Definitional formula for `Real.maternSpectralDensity`. -/
theorem maternSpectralDensity_def (d : ℕ) (ν a : ℝ) (ω : E) :
    maternSpectralDensity d ν a ω =
      (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
        (a ^ (2 * ν) / (a ^ 2 + ‖ω‖ ^ 2) ^ (ν + (d : ℝ) / 2)) := by rfl

/-- For `0 < ν` and `0 < a`, the Matérn spectral density is strictly positive at every frequency. -/
theorem maternSpectralDensity_pos (d : ℕ) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (ω : E) :
    0 < maternSpectralDensity d ν a ω := by
  rw [maternSpectralDensity_def]
  have := Gamma_pos_of_pos hν; have := Gamma_pos_of_pos (by positivity : 0 < ν + (d : ℝ) / 2)
  have : 0 < a ^ 2 + ‖ω‖ ^ 2 := by positivity
  positivity

/-- The Matérn spectral density is even. -/
@[simp, grind =]
theorem maternSpectralDensity_neg (d : ℕ) (ν a : ℝ) (ω : E) :
    maternSpectralDensity d ν a (-ω) = maternSpectralDensity d ν a ω := by
  simp [maternSpectralDensity_def]

/-- Radiality (isotropy) of `Real.maternSpectralDensity`: equal norms give equal values. -/
theorem maternSpectralDensity_eq_of_norm_eq (d : ℕ) (ν a : ℝ) {ω₁ ω₂ : E} (hnorm : ‖ω₁‖ = ‖ω₂‖) :
    maternSpectralDensity d ν a ω₁ = maternSpectralDensity d ν a ω₂ := by
  simp [maternSpectralDensity_def, hnorm]

/-- For `0 < a`, the Matérn spectral density is continuous on `E`. -/
theorem continuous_maternSpectralDensity (d : ℕ) (ν : ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous (maternSpectralDensity d ν a : E → ℝ) := by
  have hden : Continuous (fun ω : E ↦ (a ^ 2 + ‖ω‖ ^ 2) ^ (ν + (d : ℝ) / 2)) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ω ↦
      Or.inl (by positivity : 0 < a ^ 2 + ‖ω‖ ^ 2).ne'
  exact continuous_const.mul (continuous_const.div hden fun ω ↦
    (rpow_pos_of_pos (by positivity : 0 < a ^ 2 + ‖ω‖ ^ 2) _).ne')

end MaternSpectralDensity

section MaternFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma one_add_norm_inv_smul_sq_rpow (d : ℕ) (ν : ℝ) {a : ℝ} (ha : 0 < a) (ω : E) :
    (1 + ‖a⁻¹ • ω‖ ^ 2) ^ (-(2 * ν + (d : ℝ)) / 2) =
      a ^ (2 * ν) * a ^ (d : ℝ) / (a ^ 2 + ‖ω‖ ^ 2) ^ (ν + (d : ℝ) / 2) := by
  have hinner : 1 + ‖a⁻¹ • ω‖ ^ 2 = (a ^ 2 + ‖ω‖ ^ 2) / a ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_pow, inv_pow]
    field_simp [ha.ne']
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hden_pos : 0 < a ^ 2 + ‖ω‖ ^ 2 := by positivity
  have ha2_pow : (a ^ 2) ^ (ν + (d : ℝ) / 2) = a ^ (2 * ν) * a ^ (d : ℝ) := by
    rw [← rpow_natCast a 2, ← rpow_mul ha.le,
      show ((2 : ℕ) : ℝ) * (ν + (d : ℝ) / 2) = 2 * ν + (d : ℝ) by push_cast; ring, rpow_add ha]
  rw [hinner, show -(2 * ν + (d : ℝ)) / 2 = -(ν + (d : ℝ) / 2) by ring,
    rpow_neg (by positivity), div_rpow hden_pos.le ha2.le, inv_div, ha2_pow]

/-- For `0 < ν` and `0 < a`, the Matérn spectral density of dimension `Module.finrank ℝ E` is
integrable on `E`. -/
theorem integrable_maternSpectralDensity {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Integrable (maternSpectralDensity (Module.finrank ℝ E) ν a : E → ℝ) := by
  set d : ℕ := Module.finrank ℝ E
  have hscaled : Integrable (fun ω : E ↦ (1 + ‖a⁻¹ • ω‖ ^ 2) ^ (-(2 * ν + (d : ℝ)) / 2)) :=
    (integrable_rpow_neg_one_add_norm_sq (by dsimp [d]; linarith)).comp_smul (inv_ne_zero ha.ne')
  set K : ℝ := (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) * a ^ (-(d : ℝ))
  have heq : (maternSpectralDensity d ν a : E → ℝ) =
      fun ω : E ↦ K * (1 + ‖a⁻¹ • ω‖ ^ 2) ^ (-(2 * ν + (d : ℝ)) / 2) := by
    ext ω
    rw [maternSpectralDensity_def, one_add_norm_inv_smul_sq_rpow d ν ha ω]
    have hcancel : a ^ (-(d : ℝ)) * a ^ (d : ℝ) = 1 := by
      rw [← rpow_add ha, neg_add_cancel, rpow_zero]
    dsimp [K]
    linear_combination Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν) *
      (a ^ (2 * ν) / (a ^ 2 + ‖ω‖ ^ 2) ^ (ν + (d : ℝ) / 2)) * (-hcancel)
  rw [heq]
  exact hscaled.const_mul K

/-- Exact Mathlib Fourier transform of the Matérn correlation function: for `0 < ν`, `0 < a`, and
`ξ : E`, `𝓕 M_{ν, a}(ξ) = (2 * π)^d • f_{d, ν, a}((2 * π) • ξ)` with `d = Module.finrank ℝ E`. -/
theorem fourier_maternCorrelation {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (ξ : E) :
    𝓕 (fun h : E ↦ (maternCorrelation ν a h : ℂ)) ξ =
      ((2 * π) ^ (Module.finrank ℝ E : ℝ) : ℝ) •
        (maternSpectralDensity (Module.finrank ℝ E) ν a ((2 * π) • ξ) : ℂ) := by
  set d : ℕ := Module.finrank ℝ E
  set s : ℝ := 2 * ν + (d : ℝ)
  have hs : 0 < s := by positivity
  set c : ℝ := a / (2 * π)
  have hc : 0 < c := by positivity
  set C : ℝ := π ^ ((d : ℝ) / 2) * Gamma ν / Gamma (ν + (d : ℝ) / 2)
  have hC : 0 < C := by
    have hγ1 : 0 < Gamma ν := Gamma_pos_of_pos hν
    have hγ2 : 0 < Gamma (ν + (d : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
    positivity
  have hbridge : (fun h : E ↦ (maternCorrelation ν a h : ℂ)) =
      fun h : E ↦ ((C⁻¹ : ℝ) : ℂ) * (TauCeti.besselKernel s (c • h) : ℂ) := by
    ext h
    have hb := besselKernel_eq_mul_maternCorrelation hν ha h
    rw [show maternCorrelation ν a h = C⁻¹ * TauCeti.besselKernel s (c • h) by
      rw [hb, inv_mul_cancel_left₀ hC.ne'], Complex.ofReal_mul]
  have hft : 𝓕 (fun h : E ↦ (maternCorrelation ν a h : ℂ)) ξ =
      C⁻¹ • 𝓕 (fun h : E ↦ (TauCeti.besselKernel s (c • h) : ℂ)) ξ := by
    rw [hbridge, Real.fourier_eq, Real.fourier_eq]
    simp_rw [← Complex.real_smul, smul_comm (Real.fourierChar _) C⁻¹, integral_smul]
  rw [hft, TauCeti.fourier_comp_smul (fun x : E ↦ (TauCeti.besselKernel s x : ℂ)) c ξ,
    TauCeti.fourier_besselKernel hs, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hc_inv : c⁻¹ • ξ = a⁻¹ • ((2 * π) • ξ) := by
    rw [smul_smul]; congr 1; dsimp [c]; field_simp [ha.ne', pi_ne_zero]
  rw [maternSpectralDensity_def, abs_of_pos (pow_pos hc d), ← rpow_natCast c d, ← rpow_neg hc.le,
    hc_inv, one_add_norm_inv_smul_sq_rpow d ν ha ((2 * π) • ξ),
    show c ^ (-(d : ℝ)) = (2 * π) ^ (d : ℝ) * a ^ (-(d : ℝ)) by
      dsimp [c]
      rw [div_rpow ha.le (by positivity), rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π),
        div_inv_eq_mul, mul_comm],
    show C⁻¹ = Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν) by dsimp [C]; rw [inv_div]]
  have hcancel : a ^ (-(d : ℝ)) * a ^ (d : ℝ) = 1 := by
    rw [← rpow_add ha, neg_add_cancel, rpow_zero]
  linear_combination (2 * π) ^ (d : ℝ) *
    (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
    (a ^ (2 * ν) / (a ^ 2 + ‖(2 * π) • ξ‖ ^ 2) ^ (ν + (d : ℝ) / 2)) * hcancel

/-- **Angular-frequency Fourier transform of the Matérn correlation function**: for `0 < ν`,
`0 < a`, and `ω : E`, with `d = Module.finrank ℝ E`,
`(2 * π)^(-d) • ∫ h, exp (-i ⟪ω, h⟫) * M_{ν, a}(h) = f_{d, ν, a}(ω)`. -/
theorem integral_cexp_neg_inner_mul_maternCorrelation {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (ω : E) :
    ((2 * π) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
        ∫ h : E, Complex.exp (-(⟪ω, h⟫_ℝ : ℂ) * Complex.I) * (maternCorrelation ν a h : ℂ) =
      (maternSpectralDensity (Module.finrank ℝ E) ν a ω : ℂ) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hexp : ∀ h : E,
      Complex.exp (-(⟪ω, h⟫_ℝ : ℂ) * Complex.I) * (maternCorrelation ν a h : ℂ) =
        Real.fourierChar (-⟪h, (2 * π)⁻¹ • ω⟫_ℝ) • (maternCorrelation ν a h : ℂ) := by
    intro h
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_smul_right, real_inner_comm]
    congr 2; push_cast; field_simp [pi_ne_zero]
  simp_rw [hexp]
  rw [← Real.fourier_eq, fourier_maternCorrelation hν ha, smul_smul,
    smul_inv_smul₀ h2pi.ne', ← rpow_add h2pi, neg_add_cancel, rpow_zero, one_smul]

/-- **Angular-frequency Fourier inversion for the Matérn correlation function**: for `0 < ν`,
`0 < a`, and `h : E`, with `d = Module.finrank ℝ E`,
`∫ ω, exp (i ⟪ω, h⟫) * f_{d, ν, a}(ω) = M_{ν, a}(h)`. -/
theorem integral_cexp_inner_mul_maternSpectralDensity {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (h : E) :
    ∫ ω : E, Complex.exp ((⟪ω, h⟫_ℝ : ℂ) * Complex.I) *
        (maternSpectralDensity (Module.finrank ℝ E) ν a ω : ℂ) =
      (maternCorrelation ν a h : ℂ) := by
  set d : ℕ := Module.finrank ℝ E
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let f : E → ℂ := fun x ↦ (maternCorrelation ν a x : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (continuous_maternCorrelation hν ha)
  have hf_int : Integrable f := (integrable_maternCorrelation hν ha).ofReal
  have hFf_eq : 𝓕 f = fun ξ : E ↦
      ((2 * π) ^ (d : ℝ) : ℝ) • (maternSpectralDensity d ν a ((2 * π) • ξ) : ℂ) :=
    funext fun ξ ↦ fourier_maternCorrelation hν ha ξ
  have hFf_int : Integrable (𝓕 f) := by
    rw [hFf_eq]
    have hbase : Integrable (fun ξ : E ↦ (maternSpectralDensity d ν a ((2 * π) • ξ) : ℂ)) :=
      ((integrable_maternSpectralDensity (E := E) hν ha).comp_smul h2pi.ne').ofReal
    exact hbase.smul ((2 * π) ^ (d : ℝ))
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) h
  rw [Real.fourierInv_eq, hFf_eq] at hinv
  have hrewrite :
      (∫ ξ : E, Real.fourierChar ⟪ξ, h⟫_ℝ •
          (((2 * π) ^ (d : ℝ) : ℝ) • (maternSpectralDensity d ν a ((2 * π) • ξ) : ℂ))) =
      ((2 * π) ^ (d : ℝ) : ℝ) •
        ∫ ξ : E, Complex.exp ((⟪(2 * π) • ξ, h⟫_ℝ : ℂ) * Complex.I) *
          (maternSpectralDensity d ν a ((2 * π) • ξ) : ℂ) := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_comm, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_smul_left]
    congr 2
  rw [hrewrite, Measure.integral_comp_smul volume
      (fun ω : E ↦ Complex.exp ((⟪ω, h⟫_ℝ : ℂ) * Complex.I) *
        (maternSpectralDensity d ν a ω : ℂ)) (2 * π),
    abs_of_pos (inv_pos.mpr (pow_pos h2pi d)), smul_smul, ← rpow_natCast (2 * π) d,
    mul_inv_cancel₀ (rpow_pos_of_pos h2pi _).ne', one_smul] at hinv
  exact hinv

/-- For `0 < ν` and `0 < a`, the Matérn spectral density integrates to `1` over `E`. -/
@[simp]
theorem integral_maternSpectralDensity {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    ∫ ω : E, maternSpectralDensity (Module.finrank ℝ E) ν a ω = 1 := by
  have h0 := integral_cexp_inner_mul_maternSpectralDensity (E := E) hν ha 0
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    maternCorrelation_zero, Complex.ofReal_one, integral_complex_ofReal] at h0
  exact Complex.ofReal_injective h0

/-- **Univariate positive definiteness of the Matérn correlation function**: for `0 < ν` and
`0 < a`, `h ↦ (M_{ν, a}(h) : ℂ)` is positive definite in the subtraction form
`TauCeti.IsPositiveDefiniteSub` on every finite-dimensional real inner product space `E`. -/
theorem isPositiveDefiniteSub_maternCorrelation {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (maternCorrelation ν a h : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  set f : E → ℝ := maternSpectralDensity (Module.finrank ℝ E) ν a
  have hf_int : Integrable f := integrable_maternSpectralDensity hν ha
  have hterm_int : ∀ i j : Fin n, Integrable (fun ω : E ↦
      c i * conj (c j) * (Complex.exp ((⟪ω, v i - v j⟫_ℝ : ℂ) * Complex.I) * (f ω : ℂ))) := by
    intro i j
    refine (hf_int.norm.mono' ?_ (.of_forall fun ω ↦ ?_)).const_mul _
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hsum_eq :
      (∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * (maternCorrelation ν a (v i - v j) : ℂ)) =
      ((∫ ω : E, ‖∑ i : Fin n, c i * Complex.exp ((⟪ω, v i⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 *
        f ω : ℝ) : ℂ) := by
    calc ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * (maternCorrelation ν a (v i - v j) : ℂ)
        = ∑ i : Fin n, ∑ j : Fin n,
            ∫ ω : E, c i * conj (c j) *
              (Complex.exp ((⟪ω, v i - v j⟫_ℝ : ℂ) * Complex.I) * (f ω : ℂ)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [← integral_cexp_inner_mul_maternSpectralDensity hν ha (v i - v j),
              integral_const_mul]
      _ = ∫ ω : E, ∑ i : Fin n, ∑ j : Fin n,
            c i * conj (c j) *
              (Complex.exp ((⟪ω, v i - v j⟫_ℝ : ℂ) * Complex.I) * (f ω : ℂ)) := by
          simp_rw [← integral_finsetSum _ fun j _ ↦ hterm_int _ j]
          rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
      _ = ∫ ω : E, ((‖∑ i : Fin n,
            c i * Complex.exp ((⟪ω, v i⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 * f ω : ℝ) : ℂ) := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only
          set z : ℂ := ∑ i : Fin n, c i * Complex.exp ((⟪ω, v i⟫_ℝ : ℂ) * Complex.I)
          rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          have hconj_exp : ∀ j : Fin n, conj (Complex.exp ((⟪ω, v j⟫_ℝ : ℂ) * Complex.I)) =
              Complex.exp (-(⟪ω, v j⟫_ℝ : ℂ) * Complex.I) := fun j ↦ by
            rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; ring
          have hmul : z * conj z = ∑ i : Fin n, ∑ j : Fin n,
              c i * conj (c j) * Complex.exp ((⟪ω, v i - v j⟫_ℝ : ℂ) * Complex.I) := by
            dsimp only [z]; rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, hconj_exp j, inner_sub_right, Complex.ofReal_sub, sub_mul,
              Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, neg_mul]; ring
          rw [hmul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((∫ ω : E, ‖∑ i : Fin n, c i * Complex.exp ((⟪ω, v i⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 *
            f ω : ℝ) : ℂ) := integral_complex_ofReal
  rw [hsum_eq]
  have hnonneg : 0 ≤ ∫ ω : E,
      ‖∑ i : Fin n, c i * Complex.exp ((⟪ω, v i⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 * f ω :=
    integral_nonneg fun ω ↦ by
      have hf_pos : 0 < f ω := maternSpectralDensity_pos _ hν ha ω; positivity
  positivity

end MaternFourier

/-! ### Bivariate Matérn spectral matrix, squared coherence, and Gneiting–Kleiber–Schlather -/

section BivariateMatern

variable {E : Type*} [NormedAddCommGroup E]

/-- Closed-form **bivariate Matérn squared coherence** at angular frequency `ω` in dimension `d`:
the ratio `f₁₂(ω)² / (f₁(ω) f₂(ω))` for a bivariate Matérn spectral density matrix with smoothness
parameters `ν₁, ν₂, ν₁₂`, inverse scale parameters `a₁, a₂, a₁₂`, and colocated correlation `ρ`. -/
def bivariateMaternSquaredCoherence (d : ℕ) (ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ : ℝ) (ω : E) : ℝ :=
  ρ ^ 2 *
    (Gamma (ν₁₂ + (d : ℝ) / 2) ^ 2 * Gamma ν₁ * Gamma ν₂ /
      (Gamma (ν₁ + (d : ℝ) / 2) * Gamma (ν₂ + (d : ℝ) / 2) * Gamma ν₁₂ ^ 2)) *
    (a₁₂ ^ (4 * ν₁₂) / (a₁ ^ (2 * ν₁) * a₂ ^ (2 * ν₂))) *
    ((a₁ ^ 2 + ‖ω‖ ^ 2) ^ (ν₁ + (d : ℝ) / 2) * (a₂ ^ 2 + ‖ω‖ ^ 2) ^ (ν₂ + (d : ℝ) / 2) /
      (a₁₂ ^ 2 + ‖ω‖ ^ 2) ^ (2 * ν₁₂ + (d : ℝ)))

/-- Definitional formula for `Real.bivariateMaternSquaredCoherence`. -/
theorem bivariateMaternSquaredCoherence_def (d : ℕ) (ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ : ℝ) (ω : E) :
    bivariateMaternSquaredCoherence d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ ω =
      ρ ^ 2 *
        (Gamma (ν₁₂ + (d : ℝ) / 2) ^ 2 * Gamma ν₁ * Gamma ν₂ /
          (Gamma (ν₁ + (d : ℝ) / 2) * Gamma (ν₂ + (d : ℝ) / 2) * Gamma ν₁₂ ^ 2)) *
        (a₁₂ ^ (4 * ν₁₂) / (a₁ ^ (2 * ν₁) * a₂ ^ (2 * ν₂))) *
        ((a₁ ^ 2 + ‖ω‖ ^ 2) ^ (ν₁ + (d : ℝ) / 2) * (a₂ ^ 2 + ‖ω‖ ^ 2) ^ (ν₂ + (d : ℝ) / 2) /
          (a₁₂ ^ 2 + ‖ω‖ ^ 2) ^ (2 * ν₁₂ + (d : ℝ))) := by
  rfl

/-- The bivariate Matérn squared coherence is even in the frequency `ω`. -/
@[simp, grind =]
theorem bivariateMaternSquaredCoherence_neg (d : ℕ) (ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ : ℝ) (ω : E) :
    bivariateMaternSquaredCoherence d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ (-ω) =
      bivariateMaternSquaredCoherence d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ ω := by
  simp [bivariateMaternSquaredCoherence_def]

/-- For positive smoothness and scale parameters, the bivariate Matérn squared coherence is
nonnegative. -/
theorem bivariateMaternSquaredCoherence_nonneg (d : ℕ) {ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₁₂ : 0 < ν₁₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₁₂ : 0 < a₁₂) (ρ : ℝ) (ω : E) :
    0 ≤ bivariateMaternSquaredCoherence d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ ω := by
  rw [bivariateMaternSquaredCoherence_def]
  have := Gamma_pos_of_pos hν₁; have := Gamma_pos_of_pos hν₂; have := Gamma_pos_of_pos hν₁₂
  have := Gamma_pos_of_pos (by positivity : 0 < ν₁ + (d : ℝ) / 2)
  have := Gamma_pos_of_pos (by positivity : 0 < ν₂ + (d : ℝ) / 2)
  have := Gamma_pos_of_pos (by positivity : 0 < ν₁₂ + (d : ℝ) / 2)
  have : 0 < a₁ ^ 2 + ‖ω‖ ^ 2 := by positivity
  have : 0 < a₂ ^ 2 + ‖ω‖ ^ 2 := by positivity
  have : 0 < a₁₂ ^ 2 + ‖ω‖ ^ 2 := by positivity
  positivity

/-- The closed-form bivariate Matérn squared coherence equals the ratio
`(ρ * σ₁ * σ₂ * f₁₂(ω))² / ((σ₁² * f₁(ω)) * (σ₂² * f₂(ω)))`, independently of nonzero `σ₁, σ₂`. -/
theorem bivariateMaternSquaredCoherence_eq_ratio (d : ℕ)
    {ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₁₂ : 0 < ν₁₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₁₂ : 0 < a₁₂)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (ρ : ℝ) (ω : E) :
    bivariateMaternSquaredCoherence d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ ω =
      (ρ * σ₁ * σ₂ * maternSpectralDensity d ν₁₂ a₁₂ ω) ^ 2 /
        ((σ₁ ^ 2 * maternSpectralDensity d ν₁ a₁ ω) *
          (σ₂ ^ 2 * maternSpectralDensity d ν₂ a₂ ω)) := by
  rw [bivariateMaternSquaredCoherence_def, maternSpectralDensity_def, maternSpectralDensity_def,
    maternSpectralDensity_def]
  have hγ₁ := (Gamma_pos_of_pos hν₁).ne'; have hγ₂ := (Gamma_pos_of_pos hν₂).ne'
  have hγ₁₂ := (Gamma_pos_of_pos hν₁₂).ne'
  have hγd₁ := (Gamma_pos_of_pos (by positivity : 0 < ν₁ + (d : ℝ) / 2)).ne'
  have hγd₂ := (Gamma_pos_of_pos (by positivity : 0 < ν₂ + (d : ℝ) / 2)).ne'
  have hpi := (rpow_pos_of_pos pi_pos ((d : ℝ) / 2)).ne'
  have ha₁_pow := (rpow_pos_of_pos ha₁ (2 * ν₁)).ne'
  have ha₂_pow := (rpow_pos_of_pos ha₂ (2 * ν₂)).ne'
  have hb₁ := (rpow_pos_of_pos (by positivity : 0 < a₁ ^ 2 + ‖ω‖ ^ 2) (ν₁ + (d : ℝ) / 2)).ne'
  have hb₂ := (rpow_pos_of_pos (by positivity : 0 < a₂ ^ 2 + ‖ω‖ ^ 2) (ν₂ + (d : ℝ) / 2)).ne'
  have hb₁₂_pos : 0 < a₁₂ ^ 2 + ‖ω‖ ^ 2 := by positivity
  have ha₁₂_sq : (a₁₂ ^ (2 * ν₁₂)) ^ 2 = a₁₂ ^ (4 * ν₁₂) := by
    rw [← rpow_natCast, ← rpow_mul ha₁₂.le]; congr 1; norm_num; ring
  have hb₁₂_sq : ((a₁₂ ^ 2 + ‖ω‖ ^ 2) ^ (ν₁₂ + (d : ℝ) / 2)) ^ 2 =
      (a₁₂ ^ 2 + ‖ω‖ ^ 2) ^ (2 * ν₁₂ + (d : ℝ)) := by
    rw [← rpow_natCast, ← rpow_mul hb₁₂_pos.le]; congr 1; norm_num; ring
  have hb₁₂ := (rpow_pos_of_pos hb₁₂_pos (2 * ν₁₂ + (d : ℝ))).ne'
  rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow, div_pow, mul_pow, ha₁₂_sq, hb₁₂_sq]
  field_simp [hγ₁, hγ₂, hγ₁₂, hγd₁, hγd₂, hpi, ha₁_pow, ha₂_pow, hb₁, hb₂, hb₁₂, hσ₁, hσ₂]

/-- When `ν₁ = ν₂ = ν₁₂ = ν > 0` and `a₁ = a₂ = a₁₂ = a > 0`, the bivariate Matérn squared
coherence reduces to `ρ²` at every frequency `ω`. -/
theorem bivariateMaternSquaredCoherence_eq_sq_of_eq (d : ℕ) {ν a : ℝ}
    (hν : 0 < ν) (ha : 0 < a) (ρ : ℝ) (ω : E) :
    bivariateMaternSquaredCoherence d ν ν ν a a a ρ ω = ρ ^ 2 := by
  have hf : maternSpectralDensity d ν a ω ≠ 0 := (maternSpectralDensity_pos d hν ha ω).ne'
  rw [bivariateMaternSquaredCoherence_eq_ratio d hν hν hν ha ha ha one_ne_zero one_ne_zero ρ ω]
  field_simp [hf]

/-- The `2 × 2` real **bivariate Matérn spectral density matrix** at angular frequency `ω` in
dimension `d`, with smoothness parameters `ν₁, ν₂, ν₁₂`, inverse scale parameters `a₁, a₂, a₁₂`,
marginal standard deviations `σ₁, σ₂`, and colocated correlation `ρ`. -/
def bivariateMaternSpectralMatrix (d : ℕ) (ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ : ℝ) (ω : E) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => σ₁ ^ 2 * maternSpectralDensity d ν₁ a₁ ω
    | 0, 1 => ρ * σ₁ * σ₂ * maternSpectralDensity d ν₁₂ a₁₂ ω
    | 1, 0 => ρ * σ₁ * σ₂ * maternSpectralDensity d ν₁₂ a₁₂ ω
    | 1, 1 => σ₂ ^ 2 * maternSpectralDensity d ν₂ a₂ ω

/-- Definitional formula for `Real.bivariateMaternSpectralMatrix`. -/
theorem bivariateMaternSpectralMatrix_def (d : ℕ) (ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ : ℝ) (ω : E) :
    bivariateMaternSpectralMatrix d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ ω =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => σ₁ ^ 2 * maternSpectralDensity d ν₁ a₁ ω
        | 0, 1 => ρ * σ₁ * σ₂ * maternSpectralDensity d ν₁₂ a₁₂ ω
        | 1, 0 => ρ * σ₁ * σ₂ * maternSpectralDensity d ν₁₂ a₁₂ ω
        | 1, 1 => σ₂ ^ 2 * maternSpectralDensity d ν₂ a₂ ω := by
  rfl

/-- Top-left entry `(0, 0)` of `Real.bivariateMaternSpectralMatrix`. -/
@[simp, grind =]
theorem bivariateMaternSpectralMatrix_apply_zero_zero
    (d : ℕ) (ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ : ℝ) (ω : E) :
    bivariateMaternSpectralMatrix d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ ω 0 0 =
      σ₁ ^ 2 * maternSpectralDensity d ν₁ a₁ ω := by rfl

/-- Top-right entry `(0, 1)` of `Real.bivariateMaternSpectralMatrix`. -/
@[simp, grind =]
theorem bivariateMaternSpectralMatrix_apply_zero_one
    (d : ℕ) (ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ : ℝ) (ω : E) :
    bivariateMaternSpectralMatrix d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ ω 0 1 =
      ρ * σ₁ * σ₂ * maternSpectralDensity d ν₁₂ a₁₂ ω := by rfl

/-- Bottom-left entry `(1, 0)` of `Real.bivariateMaternSpectralMatrix`. -/
@[simp, grind =]
theorem bivariateMaternSpectralMatrix_apply_one_zero
    (d : ℕ) (ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ : ℝ) (ω : E) :
    bivariateMaternSpectralMatrix d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ ω 1 0 =
      ρ * σ₁ * σ₂ * maternSpectralDensity d ν₁₂ a₁₂ ω := by rfl

/-- Bottom-right entry `(1, 1)` of `Real.bivariateMaternSpectralMatrix`. -/
@[simp, grind =]
theorem bivariateMaternSpectralMatrix_apply_one_one
    (d : ℕ) (ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ : ℝ) (ω : E) :
    bivariateMaternSpectralMatrix d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ ω 1 1 =
      σ₂ ^ 2 * maternSpectralDensity d ν₂ a₂ ω := by rfl

/-- The `2 × 2` bivariate Matérn spectral density matrix is symmetric (Hermitian over `ℝ`). -/
theorem bivariateMaternSpectralMatrix_isHermitian
    (d : ℕ) (ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ : ℝ) (ω : E) :
    (bivariateMaternSpectralMatrix d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ ω).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bivariateMaternSpectralMatrix_def]

private lemma posSemidef_symm_finTwo_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 1 0 = M 0 1) (hA : 0 < M 0 0) (hC : 0 < M 1 1) :
    M.PosSemidef ↔ (M 0 1) ^ 2 / (M 0 0 * M 1 1) ≤ 1 := by
  set A := M 0 0; set B := M 0 1; set C := M 1 1
  have hquad : ∀ x : Fin 2 → ℝ,
      star x ⬝ᵥ M.mulVec x = A * (x 0) ^ 2 + 2 * B * x 0 * x 1 + C * (x 1) ^ 2 := fun x ↦ by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym, A, B, C]; ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, div_le_one (mul_pos hA hC)]
  constructor
  · rintro ⟨_, hpos⟩
    have htest := hpos ![B, -A]
    rw [hquad] at htest
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htest
    have hfac : A * (A * C - B ^ 2) = A * B ^ 2 + 2 * B * B * (-A) + C * (-A) ^ 2 := by ring
    linarith [nonneg_of_mul_nonneg_right (hfac.symm ▸ htest) hA]
  · intro hdet
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [hsym, B], fun x ↦ ?_⟩
    rw [hquad]
    have hsq : A * (A * (x 0) ^ 2 + 2 * B * x 0 * x 1 + C * (x 1) ^ 2) =
        (A * x 0 + B * x 1) ^ 2 + (A * C - B ^ 2) * (x 1) ^ 2 := by ring
    have hnonneg : 0 ≤ A * (A * (x 0) ^ 2 + 2 * B * x 0 * x 1 + C * (x 1) ^ 2) := by
      rw [hsq]; have : 0 ≤ A * C - B ^ 2 := sub_nonneg.mpr hdet; positivity
    exact nonneg_of_mul_nonneg_right hnonneg hA

/-- **Pointwise `2 × 2` positive-semidefiniteness characterization**: for positive smoothness and
scale parameters and nonzero marginal standard deviations `σ₁, σ₂`, the bivariate Matérn spectral
density matrix at frequency `ω` is positive semidefinite if and only if the bivariate Matérn
squared coherence at `ω` is at most `1`. -/
theorem posSemidef_bivariateMaternSpectralMatrix_iff (d : ℕ)
    {ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₁₂ : 0 < ν₁₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₁₂ : 0 < a₁₂)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (ρ : ℝ) (ω : E) :
    (bivariateMaternSpectralMatrix d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ ω).PosSemidef ↔
      bivariateMaternSquaredCoherence d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ ω ≤ 1 := by
  have hA : 0 < bivariateMaternSpectralMatrix d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ ω 0 0 :=
    mul_pos (sq_pos_of_ne_zero hσ₁) (maternSpectralDensity_pos d hν₁ ha₁ ω)
  have hC : 0 < bivariateMaternSpectralMatrix d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ ω 1 1 :=
    mul_pos (sq_pos_of_ne_zero hσ₂) (maternSpectralDensity_pos d hν₂ ha₂ ω)
  rw [posSemidef_symm_finTwo_iff rfl hA hC,
    bivariateMaternSpectralMatrix_apply_zero_zero, bivariateMaternSpectralMatrix_apply_zero_one,
    bivariateMaternSpectralMatrix_apply_one_one,
    bivariateMaternSquaredCoherence_eq_ratio d hν₁ hν₂ hν₁₂ ha₁ ha₂ ha₁₂ hσ₁ hσ₂ ρ ω]

private lemma rpow_le_add_sq_rpow (d : ℕ) {ν a t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    t ^ (2 * ν + (d : ℝ)) ≤ (a ^ 2 + t ^ 2) ^ (ν + (d : ℝ) / 2) := by
  calc t ^ (2 * ν + (d : ℝ))
      = (t ^ 2) ^ (ν + (d : ℝ) / 2) := by rw [← rpow_two, ← rpow_mul ht.le]; congr 1; ring
    _ ≤ (a ^ 2 + t ^ 2) ^ (ν + (d : ℝ) / 2) :=
        rpow_le_rpow (sq_nonneg t) (by linarith [sq_nonneg a]) (by positivity)

/-- **Gneiting–Kleiber–Schlather (2010) cross-smoothness necessity**: on any real inner product
space `E` of positive finite dimension `d = Module.finrank ℝ E > 0`, if `ρ ≠ 0`,
`0 < ν₁, ν₂, ν₁₂, a₁, a₂, a₁₂`, and the bivariate Matérn squared coherence is bounded by `1` at
every angular frequency `ω : E`, then `(ν₁ + ν₂) / 2 ≤ ν₁₂`. -/
theorem le_of_bivariateMaternSquaredCoherence_le_one
    [InnerProductSpace ℝ E]
    {ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ : ℝ}
    (hd : 0 < Module.finrank ℝ E) (hρ : ρ ≠ 0)
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₁₂ : 0 < ν₁₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₁₂ : 0 < a₁₂)
    (hbound : ∀ ω : E,
      bivariateMaternSquaredCoherence (Module.finrank ℝ E) ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ ω ≤ 1) :
    (ν₁ + ν₂) / 2 ≤ ν₁₂ := by
  by_contra hlt; push Not at hlt
  set d : ℕ := Module.finrank ℝ E
  set δ : ℝ := ν₁ + ν₂ - 2 * ν₁₂
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  set u : E := ‖e‖⁻¹ • e
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr he)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  set K : ℝ := ρ ^ 2 *
    (Gamma (ν₁₂ + (d : ℝ) / 2) ^ 2 * Gamma ν₁ * Gamma ν₂ /
      (Gamma (ν₁ + (d : ℝ) / 2) * Gamma (ν₂ + (d : ℝ) / 2) * Gamma ν₁₂ ^ 2)) *
    (a₁₂ ^ (4 * ν₁₂) / (a₁ ^ (2 * ν₁) * a₂ ^ (2 * ν₂)))
  have hK : 0 < K := by
    have := sq_pos_of_ne_zero hρ; have := Gamma_pos_of_pos hν₁; have := Gamma_pos_of_pos hν₂
    have := Gamma_pos_of_pos hν₁₂; have := Gamma_pos_of_pos (by positivity : 0 < ν₁ + (d : ℝ) / 2)
    have := Gamma_pos_of_pos (by positivity : 0 < ν₂ + (d : ℝ) / 2)
    have := Gamma_pos_of_pos (by positivity : 0 < ν₁₂ + (d : ℝ) / 2); positivity
  set C : ℝ := K * (2 : ℝ) ^ (-(2 * ν₁₂ + (d : ℝ)))
  have hC : 0 < C := by positivity
  set t : ℝ := max (max a₁₂ 1) ((2 / C) ^ ((2 * δ)⁻¹))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right a₁₂ 1).trans (le_max_left _ _))
  have ht_ge_a₁₂ : a₁₂ ≤ t := (le_max_left a₁₂ 1).trans (le_max_left _ _)
  have hle1 := hbound (t • u)
  rw [bivariateMaternSquaredCoherence_def,
    show ‖t • u‖ = t by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu, mul_one]] at hle1
  have hden : (a₁₂ ^ 2 + t ^ 2) ^ (2 * ν₁₂ + (d : ℝ)) ≤
      (2 : ℝ) ^ (2 * ν₁₂ + (d : ℝ)) * t ^ (4 * ν₁₂ + 2 * (d : ℝ)) := by
    have ha12_sq : a₁₂ ^ 2 ≤ t ^ 2 := by nlinarith
    calc (a₁₂ ^ 2 + t ^ 2) ^ (2 * ν₁₂ + (d : ℝ))
        ≤ (2 * t ^ 2) ^ (2 * ν₁₂ + (d : ℝ)) :=
          rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = (2 : ℝ) ^ (2 * ν₁₂ + (d : ℝ)) * t ^ (4 * ν₁₂ + 2 * (d : ℝ)) := by
          rw [mul_rpow zero_le_two (sq_nonneg t), ← rpow_two, ← rpow_mul ht_pos.le]; congr 2; ring
  have hquot : (2 : ℝ) ^ (-(2 * ν₁₂ + (d : ℝ))) * t ^ (2 * δ) ≤
      (a₁ ^ 2 + t ^ 2) ^ (ν₁ + (d : ℝ) / 2) * (a₂ ^ 2 + t ^ 2) ^ (ν₂ + (d : ℝ) / 2) /
        (a₁₂ ^ 2 + t ^ 2) ^ (2 * ν₁₂ + (d : ℝ)) := by
    have hdiv := div_le_div₀ (by positivity)
      (mul_le_mul (rpow_le_add_sq_rpow d hν₁ ht_pos (a := a₁))
        (rpow_le_add_sq_rpow d hν₂ ht_pos (a := a₂)) (by positivity) (by positivity))
      (by positivity : 0 < (a₁₂ ^ 2 + t ^ 2) ^ (2 * ν₁₂ + (d : ℝ))) hden
    have hsimp :
        t ^ (2 * ν₁ + (d : ℝ)) * t ^ (2 * ν₂ + (d : ℝ)) /
          ((2 : ℝ) ^ (2 * ν₁₂ + (d : ℝ)) * t ^ (4 * ν₁₂ + 2 * (d : ℝ))) =
        (2 : ℝ) ^ (-(2 * ν₁₂ + (d : ℝ))) * t ^ (2 * δ) := by
      rw [← rpow_add ht_pos, div_eq_mul_inv, mul_inv, ← rpow_neg zero_le_two, ← rpow_neg ht_pos.le]
      calc t ^ (2 * ν₁ + (d : ℝ) + (2 * ν₂ + (d : ℝ))) *
            ((2 : ℝ) ^ (-(2 * ν₁₂ + (d : ℝ))) * t ^ (-(4 * ν₁₂ + 2 * (d : ℝ))))
          = (2 : ℝ) ^ (-(2 * ν₁₂ + (d : ℝ))) *
              (t ^ (2 * ν₁ + (d : ℝ) + (2 * ν₂ + (d : ℝ))) *
                t ^ (-(4 * ν₁₂ + 2 * (d : ℝ)))) := by ring
        _ = (2 : ℝ) ^ (-(2 * ν₁₂ + (d : ℝ))) * t ^ (2 * δ) := by
            rw [← rpow_add ht_pos]; congr 2; dsimp [δ]; ring
    exact hsimp ▸ hdiv
  have ht_pow : 2 / C ≤ t ^ (2 * δ) := by
    calc 2 / C = ((2 / C) ^ ((2 * δ)⁻¹)) ^ (2 * δ) := by
          rw [← rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), rpow_one]
      _ ≤ t ^ (2 * δ) := rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
  have htwo : 2 ≤ K * ((a₁ ^ 2 + t ^ 2) ^ (ν₁ + (d : ℝ) / 2) *
      (a₂ ^ 2 + t ^ 2) ^ (ν₂ + (d : ℝ) / 2) / (a₁₂ ^ 2 + t ^ 2) ^ (2 * ν₁₂ + (d : ℝ))) := by
    calc (2 : ℝ) = C * (2 / C) := by field_simp [hC.ne']
      _ ≤ C * t ^ (2 * δ) := mul_le_mul_of_nonneg_left ht_pow hC.le
      _ = K * ((2 : ℝ) ^ (-(2 * ν₁₂ + (d : ℝ))) * t ^ (2 * δ)) := by dsimp [C]; ring
      _ ≤ K * ((a₁ ^ 2 + t ^ 2) ^ (ν₁ + (d : ℝ) / 2) *
            (a₂ ^ 2 + t ^ 2) ^ (ν₂ + (d : ℝ) / 2) /
              (a₁₂ ^ 2 + t ^ 2) ^ (2 * ν₁₂ + (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hquot hK.le
  linarith

/-- **Gneiting–Kleiber–Schlather (2010) cross-smoothness necessity** in spectral-matrix form:
if `0 < Module.finrank ℝ E`, `ρ ≠ 0`, `σ₁ ≠ 0`, `σ₂ ≠ 0`, `0 < ν₁, ν₂, ν₁₂, a₁, a₂, a₁₂`, and the
`2 × 2` bivariate Matérn spectral matrix is positive semidefinite at every frequency `ω : E`, then
`(ν₁ + ν₂) / 2 ≤ ν₁₂`. -/
theorem le_of_posSemidef_bivariateMaternSpectralMatrix
    [InnerProductSpace ℝ E]
    {ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ : ℝ}
    (hd : 0 < Module.finrank ℝ E) (hρ : ρ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₁₂ : 0 < ν₁₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₁₂ : 0 < a₁₂)
    (hpsd : ∀ ω : E,
      (bivariateMaternSpectralMatrix (Module.finrank ℝ E)
        ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ σ₁ σ₂ ρ ω).PosSemidef) :
    (ν₁ + ν₂) / 2 ≤ ν₁₂ :=
  le_of_bivariateMaternSquaredCoherence_le_one hd hρ hν₁ hν₂ hν₁₂ ha₁ ha₂ ha₁₂ fun ω ↦
    (posSemidef_bivariateMaternSpectralMatrix_iff _ hν₁ hν₂ hν₁₂ ha₁ ha₂ ha₁₂ hσ₁ hσ₂ ρ ω).mp
      (hpsd ω)

end BivariateMatern

/-! ### `EuclideanSpace ℝ (Fin d)` specializations and non-vacuity witnesses -/

section EuclideanSpaceSpecializations

/-- Angular-frequency Fourier transform of `Real.maternCorrelation` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integral_cexp_neg_inner_mul_maternCorrelation_euclideanSpace (d : ℕ) {ν a : ℝ}
    (hν : 0 < ν) (ha : 0 < a) (ω : EuclideanSpace ℝ (Fin d)) :
    ((2 * π) ^ (-(d : ℝ)) : ℝ) •
        ∫ h : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(⟪ω, h⟫_ℝ : ℂ) * Complex.I) * (maternCorrelation ν a h : ℂ) =
      (maternSpectralDensity d ν a ω : ℂ) := by
  simpa [finrank_euclideanSpace_fin] using
    integral_cexp_neg_inner_mul_maternCorrelation (E := EuclideanSpace ℝ (Fin d)) hν ha ω

/-- Angular-frequency Fourier inversion of `Real.maternSpectralDensity` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integral_cexp_inner_mul_maternSpectralDensity_euclideanSpace (d : ℕ) {ν a : ℝ}
    (hν : 0 < ν) (ha : 0 < a) (h : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : EuclideanSpace ℝ (Fin d),
        Complex.exp ((⟪ω, h⟫_ℝ : ℂ) * Complex.I) * (maternSpectralDensity d ν a ω : ℂ) =
      (maternCorrelation ν a h : ℂ) := by
  simpa [finrank_euclideanSpace_fin] using
    integral_cexp_inner_mul_maternSpectralDensity (E := EuclideanSpace ℝ (Fin d)) hν ha h

/-- Unit total mass of `Real.maternSpectralDensity` on `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_maternSpectralDensity_euclideanSpace (d : ℕ) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    ∫ ω : EuclideanSpace ℝ (Fin d), maternSpectralDensity d ν a ω = 1 := by
  simpa [finrank_euclideanSpace_fin] using
    integral_maternSpectralDensity (E := EuclideanSpace ℝ (Fin d)) hν ha

/-- Gneiting–Kleiber–Schlather cross-smoothness necessity on `EuclideanSpace ℝ (Fin d)` for
`0 < d`. -/
theorem le_of_bivariateMaternSquaredCoherence_le_one_euclideanSpace {d : ℕ} (hd : 0 < d)
    {ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ : ℝ} (hρ : ρ ≠ 0) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₁₂ : 0 < ν₁₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₁₂ : 0 < a₁₂)
    (hbound : ∀ ω : EuclideanSpace ℝ (Fin d),
      bivariateMaternSquaredCoherence d ν₁ ν₂ ν₁₂ a₁ a₂ a₁₂ ρ ω ≤ 1) :
    (ν₁ + ν₂) / 2 ≤ ν₁₂ := by
  apply le_of_bivariateMaternSquaredCoherence_le_one (E := EuclideanSpace ℝ (Fin d))
    (by simpa [finrank_euclideanSpace_fin] using hd) hρ hν₁ hν₂ hν₁₂ ha₁ ha₂ ha₁₂
  simpa [finrank_euclideanSpace_fin] using hbound

/-- Positive witness on `EuclideanSpace ℝ (Fin 1)`: for `ν₁ = ν₂ = ν₁₂ = 1 / 2`,
`a₁ = a₂ = a₁₂ = 1`, `σ₁ = σ₂ = 1`, and `ρ = 1 / 2`, the bivariate Matérn spectral matrix is
positive semidefinite at every frequency `ω`. -/
theorem posSemidef_bivariateMaternSpectralMatrix_witness (ω : EuclideanSpace ℝ (Fin 1)) :
    (bivariateMaternSpectralMatrix 1 (1 / 2) (1 / 2) (1 / 2) 1 1 1 1 1 (1 / 2) ω).PosSemidef := by
  rw [posSemidef_bivariateMaternSpectralMatrix_iff 1 (by norm_num) (by norm_num) (by norm_num)
    one_pos one_pos one_pos one_ne_zero one_ne_zero (1 / 2) ω,
    bivariateMaternSquaredCoherence_eq_sq_of_eq 1 (by norm_num) one_pos (1 / 2) ω]
  norm_num

/-- Negative (sharpness) witness on `EuclideanSpace ℝ (Fin 1)`: when `ν₁ = ν₂ = 1` and
`ν₁₂ = 1 / 2 < (ν₁ + ν₂) / 2` with `a₁ = a₂ = a₁₂ = 1`, `σ₁ = σ₂ = 1`, and `ρ = 1 / 2`, there
exists a frequency `ω` at which the bivariate Matérn spectral matrix fails to be positive
semidefinite. -/
theorem exists_not_posSemidef_bivariateMaternSpectralMatrix_witness :
    ∃ ω : EuclideanSpace ℝ (Fin 1),
      ¬ (bivariateMaternSpectralMatrix 1 1 1 (1 / 2) 1 1 1 1 1 (1 / 2) ω).PosSemidef := by
  by_contra hall; push Not at hall
  have hle := le_of_posSemidef_bivariateMaternSpectralMatrix (E := EuclideanSpace ℝ (Fin 1))
    (by simp) (by norm_num : (1 / 2 : ℝ) ≠ 0) one_ne_zero one_ne_zero one_pos one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) one_pos one_pos one_pos
    (by simpa [finrank_euclideanSpace_fin] using hall)
  norm_num at hle

end EuclideanSpaceSpecializations

end Real

end
