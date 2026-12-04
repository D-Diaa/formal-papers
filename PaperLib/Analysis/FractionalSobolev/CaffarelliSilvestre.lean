module

public import PaperLib.Analysis.FractionalSobolev.RealSpace

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Caffarelli--Silvestre `s`-Harmonic Extension Isometry

For fractional order `0 < s < 1` and a finite-dimensional real inner product space `E`, the
Caffarelli--Silvestre extension of `u ∈ H^s(E)` to the upper half-space `E × (0, ∞)` solves the
degenerate elliptic equation `-div(y^{1 - 2s} ∇w) = 0` with boundary trace `w(·, 0) = u`. In the
tangential Fourier variable `ξ ∈ E`, each frequency fiber evolves via the explicit one-dimensional
Bessel profile
`φ_s(t) = Γ(s)⁻¹ ∫_{(0, ∞)} v^{s - 1} exp(-v - t² / (4v)) dv`,
so that `(𝓕_x w)(ξ, y) = φ_s(2π ‖ξ‖ y) (𝓕 u)(ξ)`.

This module develops the complete one-dimensional profile calculus and the Fourier-slice
Caffarelli--Silvestre extension energy isometry on `PaperLib.RealFracSobolev E s`:

1. **Caffarelli--Silvestre constant** `caffarelliSilvestreConst s = 2^{1 - 2s} Γ(1 - s) / Γ(s)`:
   strict positivity for `0 < s < 1` and exact normalization `caffarelliSilvestreConst (1 / 2) = 1`.
2. **One-dimensional Bessel profile `csProfile s t`** (`0 < s < 1`):
   * normalization `csProfile s 0 = 1`, evenness, strict positivity, and bound `csProfile s t ≤ 1`;
   * continuity on `ℝ`, decay `csProfile s t → 0` as `t → +∞`, and exact Poisson specialization
     `csProfile (1 / 2) t = exp(-|t|)`;
   * differentiation under the integral sign on `(0, ∞)` combined with the involution
     `v = t² / (4u)` gives the weighted flux formula
     `t^{1 - 2s} φ_s'(t) = -(2^{1 - 2s} / Γ(s)) ∫_{(0, ∞)} u^{-s} exp(-u - t² / (4u)) du`;
   * the Dirichlet-to-Neumann boundary limit
     `-t^{1 - 2s} φ_s'(t) → caffarelliSilvestreConst s` as `t → 0⁺`;
   * the degenerate elliptic ODE `(t^{1 - 2s} φ_s'(t))' = t^{1 - 2s} φ_s(t)` for all `t > 0`;
   * integration by parts on `(0, ∞)` yields the exact one-dimensional energy identity
     `∫_{t ∈ (0, ∞)} t^{1 - 2s} (φ_s(t)² + φ_s'(t)²) dt = caffarelliSilvestreConst s`.
3. **Half-space extension energy and bilinear form on `RealFracSobolev E s`**:
   scaling the one-dimensional energy identity by `ω = 2π ‖ξ‖` and applying Fubini--Tonelli yields
   the exact Caffarelli--Silvestre isometry
   `csExtensionEnergy s u = caffarelliSilvestreConst s * u.fracSeminormSq`
   and its polarized bilinear counterpart
   `csExtensionForm s u v = caffarelliSilvestreConst s * u.fracDirichletForm v`.

## Main declarations

* `TauCeti.RealFracSobolev.caffarelliSilvestreConst`,
  `TauCeti.RealFracSobolev.caffarelliSilvestreConst_def`,
  `TauCeti.RealFracSobolev.caffarelliSilvestreConst_pos`,
  `TauCeti.RealFracSobolev.caffarelliSilvestreConst_one_half`:
  the Caffarelli--Silvestre normalization constant `k_s`.
* `TauCeti.RealFracSobolev.csProfile`, `TauCeti.RealFracSobolev.csProfile_def`,
  `TauCeti.RealFracSobolev.csProfile_zero`, `TauCeti.RealFracSobolev.csProfile_neg`,
  `TauCeti.RealFracSobolev.csProfile_pos`, `TauCeti.RealFracSobolev.csProfile_le_one`,
  `TauCeti.RealFracSobolev.continuous_csProfile`,
  `TauCeti.RealFracSobolev.tendsto_csProfile_atTop`,
  `TauCeti.RealFracSobolev.csProfile_one_half`:
  the one-dimensional Bessel profile `φ_s` and its basic properties.
* `TauCeti.RealFracSobolev.hasDerivAt_csProfile`,
  `TauCeti.RealFracSobolev.weighted_deriv_csProfile_eq`,
  `TauCeti.RealFracSobolev.tendsto_weighted_deriv_csProfile_zero`,
  `TauCeti.RealFracSobolev.tendsto_weighted_deriv_csProfile_atTop`,
  `TauCeti.RealFracSobolev.hasDerivAt_weighted_deriv_csProfile`,
  `TauCeti.RealFracSobolev.integrableOn_csProfile_energy`,
  `TauCeti.RealFracSobolev.integral_csProfile_energy`:
  weighted flux formula, Dirichlet-to-Neumann limit at `0⁺`, degenerate elliptic ODE, and exact
  1D energy identity.
* `TauCeti.RealFracSobolev.csExtensionFourierSlice`,
  `TauCeti.RealFracSobolev.csExtensionFourierSlice_ae`,
  `TauCeti.RealFracSobolev.csExtensionFourierSlice_zero`,
  `TauCeti.RealFracSobolev.csExtensionSlice`,
  `TauCeti.RealFracSobolev.csExtensionSlice_def`,
  `TauCeti.RealFracSobolev.csExtensionSlice_zero`,
  `TauCeti.RealFracSobolev.norm_csExtensionSlice_le`,
  `TauCeti.RealFracSobolev.tendsto_csExtensionSlice_zero`,
  `TauCeti.RealFracSobolev.csExtensionForm`, `TauCeti.RealFracSobolev.csExtensionForm_def`,
  `TauCeti.RealFracSobolev.csExtensionEnergy`, `TauCeti.RealFracSobolev.csExtensionEnergy_def`,
  `TauCeti.RealFracSobolev.csExtensionEnergy_eq_csExtensionForm`,
  `TauCeti.RealFracSobolev.csExtensionForm_eq_mul_fracDirichletForm`,
  `TauCeti.RealFracSobolev.csExtensionEnergy_eq_mul_fracSeminormSq`,
  `TauCeti.RealFracSobolev.csExtensionEnergy_one_half`,
  `TauCeti.RealFracSobolev.csExtensionForm_symm`,
  `TauCeti.RealFracSobolev.abs_csExtensionForm_le`,
  `TauCeti.RealFracSobolev.csExtensionEnergy_nonneg`:
  `L²` extension slices, boundary trace limit as `y → 0`, half-space Caffarelli--Silvestre
  bilinear form and energy, and exact isometry with `fracDirichletForm` and `fracSeminormSq`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Real Topology

section Constant

/-- The Caffarelli--Silvestre normalization constant
`k_s = 2^{1 - 2s} Γ(1 - s) / Γ(s)` relating the Dirichlet-to-Neumann operator
`-lim_{y → 0⁺} y^{1 - 2s} ∂_y w(x, y)` and the weighted half-space Dirichlet energy to `(-Δ)^s`. -/
def caffarelliSilvestreConst (s : ℝ) : ℝ :=
  2 ^ (1 - 2 * s) * Real.Gamma (1 - s) / Real.Gamma s

/-- Definitional formula for `caffarelliSilvestreConst`. -/
theorem caffarelliSilvestreConst_def (s : ℝ) :
    caffarelliSilvestreConst s = 2 ^ (1 - 2 * s) * Real.Gamma (1 - s) / Real.Gamma s := by rfl

/-- For `0 < s < 1`, the Caffarelli--Silvestre constant is strictly positive. -/
theorem caffarelliSilvestreConst_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < caffarelliSilvestreConst s := by
  rw [caffarelliSilvestreConst_def]
  have h1 : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
  have h2 : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs₀
  positivity

/-- At `s = 1 / 2` (the harmonic Poisson extension),
`caffarelliSilvestreConst (1 / 2) = 1`. -/
theorem caffarelliSilvestreConst_one_half : caffarelliSilvestreConst (1 / 2) = 1 := by
  rw [caffarelliSilvestreConst_def]
  have hne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  norm_num [hne]

end Constant

section BesselIntegralHelpers

/-- Auxiliary Macdonald/subordination integral
`besselSubInt α t = ∫ v in (0, ∞), v^{α - 1} exp(-v - t² / (4v)) dv`. -/
private def besselSubInt (α t : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (α - 1) * Real.exp (-v - t ^ 2 / (4 * v))

/-- Scaling an `IntegrableOn` function on `(0, ∞)` by a positive factor `ω > 0`. -/
private theorem integrableOn_comp_mul_left_Ioi {f : ℝ → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun y : ℝ ↦ f (ω * y)) (Ioi 0) := by
  have hphi : (fun y : ℝ ↦ ω * y) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext x; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ mul_pos hω hy,
      fun hx ↦ ⟨x / ω, div_pos hx hω, mul_div_cancel₀ x hω.ne'⟩⟩
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun τ : ℝ ↦ ω * τ) ω (Ioi 0) y :=
    fun y _ ↦ by simpa using ((hasDerivAt_id y).const_mul ω).hasDerivWithinAt (s := Ioi 0)
  have hinj : InjOn (fun y : ℝ ↦ ω * y) (Ioi 0) := fun _ _ _ _ h ↦ mul_left_cancel₀ hω.ne' h
  rw [← hphi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj] at hf
  have hmul : IntegrableOn (fun y : ℝ ↦ ω⁻¹ * (|ω| • f (ω * y))) (Ioi 0) := hf.const_mul ω⁻¹
  refine hmul.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos hω, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hω.ne', one_mul]

private theorem continuousOn_besselSubIntegrand (α t : ℝ) :
    ContinuousOn (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v - t ^ 2 / (4 * v))) (Ioi 0) := by
  refine (ContinuousOn.rpow_const continuousOn_id fun v hv ↦ Or.inl (mem_Ioi.mp hv).ne').mul ?_
  refine Real.continuous_exp.comp_continuousOn ?_
  refine continuousOn_neg.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_)
  intro v hv
  exact mul_ne_zero (by norm_num) (mem_Ioi.mp hv).ne'

/-- Elementary bound `v^r * exp(-c / v) ≤ C` on `(0, 1]` for any `r : ℝ` and `c > 0`, obtained
by writing `u = c / v ≥ c` and applying `u^n ≤ n! * exp u`. -/
private theorem rpow_mul_exp_neg_div_le {r c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 → v ^ r * Real.exp (-c / v) ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-r)
  have hnr : 0 ≤ (n : ℝ) + r := by linarith
  refine ⟨(n.factorial : ℝ) / c ^ n, by positivity, fun v hv hv1 ↦ ?_⟩
  have hcv : 0 < c / v := div_pos hc hv
  have hexp_ge : (c / v) ^ n / (n.factorial : ℝ) ≤ Real.exp (c / v) :=
    Real.pow_div_factorial_le_exp (c / v) hcv.le n
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp_inv : Real.exp (-c / v) ≤ (n.factorial : ℝ) / (c / v) ^ n := by
    rw [neg_div, Real.exp_neg, le_div_iff₀ (pow_pos hcv n), inv_mul_le_iff₀ (Real.exp_pos _)]
    have hmul := (div_le_iff₀ hfac).mp hexp_ge
    linarith
  have hv_le : v ^ ((n : ℝ) + r) ≤ 1 := Real.rpow_le_one hv.le hv1 hnr
  have hvr_mul : v ^ r * v ^ n = v ^ ((n : ℝ) + r) := by
    rw [← Real.rpow_natCast v n, ← Real.rpow_add hv, add_comm]
  calc v ^ r * Real.exp (-c / v)
      ≤ v ^ r * ((n.factorial : ℝ) / (c / v) ^ n) :=
        mul_le_mul_of_nonneg_left hexp_inv (Real.rpow_nonneg hv.le r)
    _ = ((n.factorial : ℝ) / c ^ n) * (v ^ r * v ^ n) := by
        rw [div_pow]; field_simp [hv.ne', hc.ne']
    _ = ((n.factorial : ℝ) / c ^ n) * v ^ ((n : ℝ) + r) := by rw [hvr_mul]
    _ ≤ ((n.factorial : ℝ) / c ^ n) * 1 :=
        mul_le_mul_of_nonneg_left hv_le (by positivity)
    _ = (n.factorial : ℝ) / c ^ n := mul_one _

/-- For `α > 0`, `v ↦ v^{α - 1} exp(-v)` is integrable on `(0, ∞)`. -/
private theorem integrableOn_gammaIntegrand {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v)) (Ioi 0) :=
  (Real.GammaIntegral_convergent hα).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi

/-- For every `α : ℝ` and `c > 0`, `v ↦ v^{α - 1} exp(-v - c / v)` is integrable on `(0, ∞)`. -/
private theorem integrableOn_besselSubIntegrand_of_pos (α : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v - c / v)) (Ioi 0) := by
  have hcont : ContinuousOn (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v - c / v)) (Ioi 0) :=
    (continuousOn_besselSubIntegrand α (2 * Real.sqrt c)).congr fun v hv ↦ by
      have hv0 : 0 < v := hv
      congr 2; rw [mul_pow, Real.sq_sqrt hc.le]; field_simp [hv0.ne']; ring
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨C, _, hC⟩ := rpow_mul_exp_neg_div_le (r := α - 1) hc
    have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v - c / v))
        (volume.restrict (Ioc 0 1)) :=
      (hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0 : 0 < v := hv.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.exp_nonneg _))]
    have hexp : Real.exp (-v - c / v) = Real.exp (-v) * Real.exp (-c / v) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    calc v ^ (α - 1) * (Real.exp (-v) * Real.exp (-c / v))
        = Real.exp (-v) * (v ^ (α - 1) * Real.exp (-c / v)) := by ring
      _ ≤ 1 * C := by
          gcongr
          · exact Real.exp_le_one_iff.mpr (by linarith)
          · exact hC v hv0 hv.2
      _ = C := one_mul C
  · set β : ℝ := max α 1
    have hβ : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_right α 1)
    have hαβ : α - 1 ≤ β - 1 := sub_le_sub_right (le_max_left α 1) 1
    have hdom : IntegrableOn (fun v : ℝ ↦ v ^ (β - 1) * Real.exp (-v)) (Ioi 1) :=
      (integrableOn_gammaIntegrand hβ).mono_set (Ioi_subset_Ioi zero_le_one)
    have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v - c / v))
        (volume.restrict (Ioi 1)) :=
      (hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv1 : 1 ≤ v := le_of_lt hv
    have hv0 : 0 < v := lt_trans zero_lt_one hv
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.exp_nonneg _))]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hv1 hαβ)
      (Real.exp_le_exp.mpr (by linarith [div_pos hc hv0])) (Real.exp_nonneg _) (by positivity)

/-- For `α > 0` and any `t : ℝ`, the subordination integrand is integrable on `(0, ∞)`. -/
private theorem integrableOn_besselSubIntegrand {α : ℝ} (hα : 0 < α) (t : ℝ) :
    IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v - t ^ 2 / (4 * v))) (Ioi 0) := by
  refine (integrableOn_gammaIntegrand hα).mono'
    ((continuousOn_besselSubIntegrand α t).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : 0 < v := hv
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.exp_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [div_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 4 * v)]))
    (by positivity)

/-- For any `α : ℝ` and `t ≠ 0`, the subordination integrand is integrable on `(0, ∞)`. -/
private theorem integrableOn_besselSubIntegrand_ne_zero (α : ℝ) {t : ℝ} (ht : t ≠ 0) :
    IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v - t ^ 2 / (4 * v))) (Ioi 0) := by
  have hc : 0 < t ^ 2 / 4 := by positivity
  refine (integrableOn_besselSubIntegrand_of_pos α hc).congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  have hv0 : 0 < v := hv
  field_simp [hv0.ne']

/-- Involution identity: for every `α : ℝ` and `t > 0`,
`besselSubInt α t = (t² / 4)^α * besselSubInt (-α) t`, proved by substituting `v = t² / (4u)`. -/
private theorem besselSubInt_involution (α : ℝ) {t : ℝ} (ht : 0 < t) :
    besselSubInt α t = (t ^ 2 / 4) ^ α * besselSubInt (-α) t := by
  set a : ℝ := t ^ 2 / 4
  have ha : 0 < a := by positivity
  let φ : ℝ → ℝ := fun u ↦ a / u
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ div_pos ha hu,
      fun hv ↦ ⟨a / v, div_pos ha hv, div_div_cancel₀ ha.ne'⟩⟩
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-a / u ^ 2) (Ioi 0) u := fun u hu ↦ by
    have h := ((hasDerivAt_inv (mem_Ioi.mp hu).ne').const_mul a).hasDerivWithinAt (s := Ioi 0)
    have hfun : (fun y : ℝ ↦ a * y⁻¹) = φ := by ext y; simp only [φ, div_eq_mul_inv]
    rwa [show a * -(u ^ 2)⁻¹ = -a / u ^ 2 by ring, hfun] at h
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    have hmul : a * u₂ = a * u₁ := by
      have := (div_eq_div_iff (mem_Ioi.mp hu₁).ne' (mem_Ioi.mp hu₂).ne').mp h; linarith
    exact (mul_left_cancel₀ ha.ne' hmul).symm
  rw [besselSubInt, ← hφ_img,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj,
    besselSubInt, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := hu
  rw [neg_div, abs_neg, abs_of_pos (div_pos ha (sq_pos_of_pos hu0)), smul_eq_mul]
  have hexp : -φ u - t ^ 2 / (4 * φ u) = -u - t ^ 2 / (4 * u) := by
    simp only [φ, a]; field_simp [ht.ne', hu0.ne']; ring
  have hpa : a * a ^ (α - 1) = a ^ α := by
    calc a * a ^ (α - 1) = a ^ (1 : ℝ) * a ^ (α - 1) := by rw [Real.rpow_one]
      _ = a ^ (1 + (α - 1)) := (Real.rpow_add ha 1 (α - 1)).symm
      _ = a ^ α := by ring_nf
  have hpu : (u ^ 2)⁻¹ * (u ^ (α - 1))⁻¹ = u ^ (-α - 1) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le, ← Real.rpow_neg hu0.le,
      ← Real.rpow_add hu0]; congr 1; push_cast; ring
  rw [hexp]
  simp only [φ]
  rw [Real.div_rpow ha.le hu0.le]
  calc a / u ^ 2 * (a ^ (α - 1) / u ^ (α - 1) * Real.exp (-u - t ^ 2 / (4 * u)))
      = (a * a ^ (α - 1)) * ((u ^ 2)⁻¹ * (u ^ (α - 1))⁻¹ * Real.exp (-u - t ^ 2 / (4 * u))) := by
        ring
    _ = a ^ α * (u ^ (-α - 1) * Real.exp (-u - t ^ 2 / (4 * u))) := by rw [hpa, hpu]

/-- Differentiation under the integral sign for `besselSubInt α`: for every `α : ℝ` and `t > 0`,
`HasDerivAt (besselSubInt α) (-(t / 2) * besselSubInt (α - 1) t) t`. -/
private theorem hasDerivAt_besselSubInt (α : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (besselSubInt α) (-(t₀ / 2) * besselSubInt (α - 1) t₀) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t v ↦ v ^ (α - 1) * Real.exp (-v - t ^ 2 / (4 * v))
  let F' : ℝ → ℝ → ℝ := fun t v ↦ -(t / 2) * (v ^ (α - 2) * Real.exp (-v - t ^ 2 / (4 * v)))
  let s : Set ℝ := Ioo (t₀ / 2) (3 * t₀ / 2)
  have hs : s ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hc : 0 < (t₀ / 2) ^ 2 / 4 := by positivity
  let bound : ℝ → ℝ := fun v ↦
    (3 * t₀ / 4) * (v ^ (α - 2) * Real.exp (-v - (t₀ / 2) ^ 2 / 4 / v))
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have h0 : IntegrableOn (fun v : ℝ ↦
        (3 * t₀ / 4) * (v ^ ((α - 1) - 1) * Real.exp (-v - (t₀ / 2) ^ 2 / 4 / v))) (Ioi 0) :=
      (integrableOn_besselSubIntegrand_of_pos (α - 1) hc).const_mul (3 * t₀ / 4)
    refine h0.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
    simp only [bound]; congr 3; ring
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) :=
    Filter.Eventually.of_forall fun t ↦
      (continuousOn_besselSubIntegrand α t).aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F t₀) (volume.restrict (Ioi 0)) :=
    integrableOn_besselSubIntegrand_ne_zero α ht₀.ne'
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Ioi 0)) :=
    ((continuousOn_besselSubIntegrand (α - 1) t₀).const_mul (-(t₀ / 2))
      |>.congr fun v _ ↦ by simp only [F']; congr 3; ring).aestronglyMeasurable measurableSet_Ioi
  have h_diff : ∀ᵐ v ∂(volume.restrict (Ioi 0)), ∀ t ∈ s, HasDerivAt (F · v) (F' t v) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv t _
    have hv0 : 0 < v := hv
    have harg : HasDerivAt (fun τ : ℝ ↦ -v - τ ^ 2 / (4 * v)) (-(t / (2 * v))) t := by
      have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hdiv := hsq.div_const (4 * v)
      have hsub := (hasDerivAt_const t (-v)).sub hdiv
      convert hsub using 1
      field_simp [hv0.ne']; ring
    have hexp := harg.exp
    have hmul := hexp.const_mul (v ^ (α - 1))
    convert hmul using 1
    have hvpow : v ^ (α - 1) * v⁻¹ = v ^ (α - 2) := by
      rw [← Real.rpow_neg_one v, ← Real.rpow_add hv0]; congr 1; ring
    simp only [F']
    calc -(t / 2) * (v ^ (α - 2) * Real.exp (-v - t ^ 2 / (4 * v)))
        = -(t / 2) * ((v ^ (α - 1) * v⁻¹) * Real.exp (-v - t ^ 2 / (4 * v))) := by rw [hvpow]
      _ = v ^ (α - 1) * (Real.exp (-v - t ^ 2 / (4 * v)) * -(t / (2 * v))) := by ring
  have h_bound : ∀ᵐ v ∂(volume.restrict (Ioi 0)), ∀ t ∈ s, ‖F' t v‖ ≤ bound v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv t ht
    have hv0 : 0 < v := hv
    have ht_lo : t₀ / 2 < t := ht.1
    have ht_hi : t < 3 * t₀ / 2 := ht.2
    have ht_pos : 0 < t := lt_trans (half_pos ht₀) ht_lo
    rw [Real.norm_eq_abs, show F' t v = -(t / 2 * (v ^ (α - 2) *
        Real.exp (-v - t ^ 2 / (4 * v)))) by simp only [F']; ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.exp_nonneg _)))]
    have ht2 : (t₀ / 2) ^ 2 ≤ t ^ 2 := by nlinarith
    have hexp_le : Real.exp (-v - t ^ 2 / (4 * v)) ≤
        Real.exp (-v - (t₀ / 2) ^ 2 / 4 / v) := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_div]
      exact sub_le_sub_left (div_le_div_of_nonneg_right ht2 (by positivity)) (-v)
    simp only [bound]
    have hcoeff : t / 2 ≤ 3 * t₀ / 4 := by linarith
    exact mul_le_mul hcoeff
      (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hv0.le _))
      (mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.exp_nonneg _)) (by positivity)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  refine hres.congr_deriv ?_
  rw [besselSubInt, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  simp only [F']; congr 3; ring

/-- Continuity of `besselSubInt α` on `ℝ` for `α > 0`. -/
private theorem continuous_besselSubInt {α : ℝ} (hα : 0 < α) : Continuous (besselSubInt α) := by
  refine continuous_of_dominated (bound := fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v))
    (fun t ↦ (continuousOn_besselSubIntegrand α t).aestronglyMeasurable measurableSet_Ioi)
    (fun t ↦ ?_) (integrableOn_gammaIntegrand hα) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [div_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 4 * v)]))
      (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    fun_prop

/-- Value at `t = 0`: for `α > 0`, `besselSubInt α 0 = Real.Gamma α`. -/
private theorem besselSubInt_zero {α : ℝ} (hα : 0 < α) : besselSubInt α 0 = Real.Gamma α := by
  rw [besselSubInt, Real.Gamma_eq_integral hα]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  simp [mul_comm]

/-- Limit at `+∞`: for `α > 0`, `besselSubInt α t → 0` as `t → +∞` by dominated convergence. -/
private theorem tendsto_besselSubInt_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (besselSubInt α) atTop (𝓝 0) := by
  unfold besselSubInt
  simpa using tendsto_integral_filter_of_dominated_convergence
    (F := fun t v ↦ v ^ (α - 1) * Real.exp (-v - t ^ 2 / (4 * v)))
    (f := fun _ : ℝ ↦ (0 : ℝ))
    (bound := fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v))
    (Filter.Eventually.of_forall fun t ↦
      (continuousOn_besselSubIntegrand α t).aestronglyMeasurable measurableSet_Ioi)
    (Filter.Eventually.of_forall fun t ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [div_nonneg (sq_nonneg t) (by linarith : 0 ≤ 4 * v)]))
        (by positivity))
    (integrableOn_gammaIntegrand hα)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      have hdiv : Tendsto (fun t : ℝ ↦ t ^ 2 / (4 * v)) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
      have harg : Tendsto (fun t : ℝ ↦ -v - t ^ 2 / (4 * v)) atTop atBot :=
        (tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hdiv)).congr
          fun t ↦ (sub_eq_add_neg _ _).symm
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (v ^ (α - 1)))

end BesselIntegralHelpers

section Profile

/-- The one-dimensional Caffarelli--Silvestre Bessel fiber profile
`φ_s(t) = Γ(s)⁻¹ ∫_{(0, ∞)} v^{s - 1} exp(-v - t² / (4v)) dv`.
For `0 < s < 1`, this is the unique bounded solution on `[0, ∞)` of the degenerate elliptic ODE
`(t^{1 - 2s} φ_s'(t))' = t^{1 - 2s} φ_s(t)` with `φ_s(0) = 1` and `lim_{t → ∞} φ_s(t) = 0`. -/
def csProfile (s t : ℝ) : ℝ :=
  (Real.Gamma s)⁻¹ * ∫ v in Ioi (0 : ℝ), v ^ (s - 1) * Real.exp (-v - t ^ 2 / (4 * v))

/-- Definitional formula for `csProfile`. -/
theorem csProfile_def (s t : ℝ) :
    csProfile s t =
      (Real.Gamma s)⁻¹ * ∫ v in Ioi (0 : ℝ), v ^ (s - 1) * Real.exp (-v - t ^ 2 / (4 * v)) := by
  rfl

private theorem csProfile_eq_inv_gamma_mul_besselSubInt (s t : ℝ) :
    csProfile s t = (Real.Gamma s)⁻¹ * besselSubInt s t := by rfl

/-- Evenness of the Caffarelli--Silvestre profile: `csProfile s (-t) = csProfile s t`. -/
@[simp]
theorem csProfile_neg (s t : ℝ) : csProfile s (-t) = csProfile s t := by
  simp only [csProfile_def, neg_sq]

/-- Boundary normalization at `t = 0`: for `0 < s`, `csProfile s 0 = 1`. -/
@[simp]
theorem csProfile_zero {s : ℝ} (hs₀ : 0 < s) : csProfile s 0 = 1 := by
  rw [csProfile_eq_inv_gamma_mul_besselSubInt, besselSubInt_zero hs₀,
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos hs₀).ne']

/-- Strict positivity of `csProfile s t` for `0 < s` and every `t : ℝ`. -/
theorem csProfile_pos {s : ℝ} (hs₀ : 0 < s) (t : ℝ) : 0 < csProfile s t := by
  rw [csProfile_eq_inv_gamma_mul_besselSubInt]
  refine mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hs₀)) ?_
  have hint := integrableOn_besselSubIntegrand hs₀ t
  have hle : ∫ v in Icc (1 : ℝ) 2, v ^ (s - 1) * Real.exp (-v - t ^ 2 / (4 * v)) ≤
      besselSubInt s t :=
    setIntegral_mono_set hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun v hv ↦ by
        have hv0 : 0 < v := hv; positivity))
      (Filter.Eventually.of_forall fun v hv ↦ lt_of_lt_of_le zero_lt_one hv.1)
  have hpos_sub : 0 < ∫ v in Icc (1 : ℝ) 2, v ^ (s - 1) * Real.exp (-v - t ^ 2 / (4 * v)) := by
    have hcont : ContinuousOn (fun v : ℝ ↦ v ^ (s - 1) * Real.exp (-v - t ^ 2 / (4 * v)))
        (Icc 1 2) :=
      (continuousOn_besselSubIntegrand s t).mono fun v hv ↦ lt_of_lt_of_le zero_lt_one hv.1
    have hmin_pos : 0 < min (1 : ℝ) (2 ^ (s - 1)) * Real.exp (-2 - t ^ 2 / 4) := by positivity
    have hconst : (min (1 : ℝ) (2 ^ (s - 1)) * Real.exp (-2 - t ^ 2 / 4)) * (2 - 1) ≤
        ∫ v in Icc (1 : ℝ) 2, v ^ (s - 1) * Real.exp (-v - t ^ 2 / (4 * v)) := by
      have h1 : ∫ _ in Icc (1 : ℝ) 2,
          (min (1 : ℝ) (2 ^ (s - 1)) * Real.exp (-2 - t ^ 2 / 4)) =
          (min (1 : ℝ) (2 ^ (s - 1)) * Real.exp (-2 - t ^ 2 / 4)) * (2 - 1) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
          smul_eq_mul, mul_comm]
      rw [← h1]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hcont.integrableOn_Icc measurableSet_Icc fun v hv ↦ ?_
      have hv1 : 1 ≤ v := hv.1
      have hv2 : v ≤ 2 := hv.2
      have hpow : min (1 : ℝ) (2 ^ (s - 1)) ≤ v ^ (s - 1) := by
        by_cases hs1 : 0 ≤ s - 1
        · exact (min_le_left _ _).trans (Real.one_le_rpow hv1 hs1)
        · push Not at hs1
          exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (by linarith) hv2 hs1.le)
      have hexp : Real.exp (-2 - t ^ 2 / 4) ≤ Real.exp (-v - t ^ 2 / (4 * v)) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv : t ^ 2 / (4 * v) ≤ t ^ 2 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [sq_nonneg t]
        linarith
      exact mul_le_mul hpow hexp (Real.exp_nonneg _) (by positivity)
    linarith
  exact lt_of_lt_of_le hpos_sub hle

/-- Upper bound `csProfile s t ≤ 1` for `0 < s` and every `t : ℝ`. -/
theorem csProfile_le_one {s : ℝ} (hs₀ : 0 < s) (t : ℝ) : csProfile s t ≤ 1 := by
  rw [← csProfile_zero hs₀, csProfile_eq_inv_gamma_mul_besselSubInt,
    csProfile_eq_inv_gamma_mul_besselSubInt]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.Gamma_pos_of_pos hs₀).le)
  refine setIntegral_mono_on (integrableOn_besselSubIntegrand hs₀ t)
    (integrableOn_besselSubIntegrand hs₀ 0) measurableSet_Ioi fun v hv ↦ ?_
  have hv0 : 0 < v := hv
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  simp only [zero_pow two_ne_zero, zero_div, sub_zero]
  linarith [div_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 4 * v)]

/-- Continuity of `csProfile s` on `ℝ` for `0 < s`. -/
theorem continuous_csProfile {s : ℝ} (hs₀ : 0 < s) : Continuous (csProfile s) :=
  (continuous_besselSubInt hs₀).const_mul (Real.Gamma s)⁻¹

/-- Decay at infinity: for `0 < s`, `csProfile s t → 0` as `t → +∞`. -/
theorem tendsto_csProfile_atTop {s : ℝ} (hs₀ : 0 < s) :
    Tendsto (csProfile s) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ (Real.Gamma s)⁻¹ * besselSubInt s t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_besselSubInt_atTop hs₀).const_mul (Real.Gamma s)⁻¹
  exact h.congr fun t ↦ (csProfile_eq_inv_gamma_mul_besselSubInt s t).symm

/-- Exact derivative of `csProfile s` on `(0, ∞)`:
`φ_s'(t) = -(2^{1 - 2s} / Γ(s)) * t^{2s - 1} * ∫_{(0, ∞)} u^{-s} exp(-u - t² / (4u)) du`. -/
theorem hasDerivAt_csProfile {s t : ℝ} (ht : 0 < t) :
    HasDerivAt (csProfile s)
      (-(2 ^ (1 - 2 * s) / Real.Gamma s) * t ^ (2 * s - 1) *
        ∫ u in Ioi (0 : ℝ), u ^ ((1 - s) - 1) * Real.exp (-u - t ^ 2 / (4 * u))) t := by
  have h1 : HasDerivAt (csProfile s)
      ((Real.Gamma s)⁻¹ * (-(t / 2) * besselSubInt (s - 1) t)) t :=
    (hasDerivAt_besselSubInt s ht).const_mul (Real.Gamma s)⁻¹
  refine h1.congr_deriv ?_
  rw [besselSubInt_involution (s - 1) ht]
  have hsub : -(s - 1) = 1 - s := by ring
  rw [hsub]
  have hpow : (t ^ 2 / 4) ^ (s - 1) = 4 ^ (1 - s) * t ^ (2 * s - 2) := by
    rw [Real.div_rpow (sq_nonneg t) (by norm_num),
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), mul_comm]
    have h1 : -(s - 1) = 1 - s := by ring
    have h2 : (2 : ℝ) * (s - 1) = 2 * s - 2 := by ring
    rw [Nat.cast_ofNat, h1, h2]
  have h4 : (4 : ℝ) ^ (1 - s) = 2 ^ (2 - 2 * s) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have h2 : (2 : ℝ)⁻¹ * 2 ^ (2 - 2 * s) = 2 ^ (1 - 2 * s) := by
    rw [← Real.rpow_neg_one 2, ← Real.rpow_add two_pos]; congr 1; ring
  have htpow : t * t ^ (2 * s - 2) = t ^ (2 * s - 1) := by
    calc t * t ^ (2 * s - 2) = t ^ (1 : ℝ) * t ^ (2 * s - 2) := by rw [Real.rpow_one]
      _ = t ^ (1 + (2 * s - 2)) := (Real.rpow_add ht 1 (2 * s - 2)).symm
      _ = t ^ (2 * s - 1) := by ring_nf
  rw [hpow, h4, ← besselSubInt]
  calc (Real.Gamma s)⁻¹ * (-(t / 2) * (2 ^ (2 - 2 * s) * t ^ (2 * s - 2) *
          besselSubInt (1 - s) t))
      = -((Real.Gamma s)⁻¹ * ((2 : ℝ)⁻¹ * 2 ^ (2 - 2 * s)) * (t * t ^ (2 * s - 2)) *
          besselSubInt (1 - s) t) := by ring
    _ = -(2 ^ (1 - 2 * s) / Real.Gamma s) * t ^ (2 * s - 1) * besselSubInt (1 - s) t := by
      rw [h2, htpow]; ring

/-- Weighted flux formula on `(0, ∞)`:
`t^{1 - 2s} * deriv (csProfile s) t` equals
`-(2^{1 - 2s} / Γ(s)) * ∫ u ∈ (0, ∞), u^{-s} exp(-u - t² / (4u)) du`. -/
theorem weighted_deriv_csProfile_eq {s t : ℝ} (ht : 0 < t) :
    t ^ (1 - 2 * s) * deriv (csProfile s) t =
      -(2 ^ (1 - 2 * s) / Real.Gamma s) *
        ∫ u in Ioi (0 : ℝ), u ^ ((1 - s) - 1) * Real.exp (-u - t ^ 2 / (4 * u)) := by
  rw [(hasDerivAt_csProfile ht).deriv]
  have htp : t ^ (1 - 2 * s) * t ^ (2 * s - 1) = 1 := by
    rw [← Real.rpow_add ht, show (1 - 2 * s) + (2 * s - 1) = 0 by ring, Real.rpow_zero]
  calc t ^ (1 - 2 * s) * (-(2 ^ (1 - 2 * s) / Real.Gamma s) * t ^ (2 * s - 1) *
        ∫ u in Ioi (0 : ℝ), u ^ ((1 - s) - 1) * Real.exp (-u - t ^ 2 / (4 * u)))
      = -(2 ^ (1 - 2 * s) / Real.Gamma s) * (t ^ (1 - 2 * s) * t ^ (2 * s - 1)) *
        ∫ u in Ioi (0 : ℝ), u ^ ((1 - s) - 1) * Real.exp (-u - t ^ 2 / (4 * u)) := by ring
    _ = -(2 ^ (1 - 2 * s) / Real.Gamma s) *
        ∫ u in Ioi (0 : ℝ), u ^ ((1 - s) - 1) * Real.exp (-u - t ^ 2 / (4 * u)) := by
      rw [htp, mul_one]

/-- **Dirichlet-to-Neumann boundary limit**: for `s < 1`,
`-t^{1 - 2s} * deriv (csProfile s) t → caffarelliSilvestreConst s` as `t → 0⁺`. -/
theorem tendsto_weighted_deriv_csProfile_zero {s : ℝ} (hs₁ : s < 1) :
    Tendsto (fun t : ℝ ↦ -t ^ (1 - 2 * s) * deriv (csProfile s) t)
      (𝓝[>] 0) (𝓝 (caffarelliSilvestreConst s)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hcont : Tendsto (fun t : ℝ ↦ (2 ^ (1 - 2 * s) / Real.Gamma s) * besselSubInt (1 - s) t)
      (𝓝[>] 0) (𝓝 (caffarelliSilvestreConst s)) := by
    have h0 : Tendsto (besselSubInt (1 - s)) (𝓝[>] 0) (𝓝 (besselSubInt (1 - s) 0)) :=
      ((continuous_besselSubInt h1s).tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul := h0.const_mul (2 ^ (1 - 2 * s) / Real.Gamma s)
    rw [besselSubInt_zero h1s, show 2 ^ (1 - 2 * s) / Real.Gamma s * Real.Gamma (1 - s) =
      caffarelliSilvestreConst s by rw [caffarelliSilvestreConst_def]; ring] at hmul
    exact hmul
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := weighted_deriv_csProfile_eq (s := s) ht
  change (2 ^ (1 - 2 * s) / Real.Gamma s) * besselSubInt (1 - s) t =
    -t ^ (1 - 2 * s) * deriv (csProfile s) t
  rw [neg_mul, h, besselSubInt, neg_mul, neg_neg]

/-- Weighted flux vanishes at infinity: for `s < 1`,
`t^{1 - 2s} * deriv (csProfile s) t → 0` as `t → +∞`. -/
theorem tendsto_weighted_deriv_csProfile_atTop {s : ℝ} (hs₁ : s < 1) :
    Tendsto (fun t : ℝ ↦ t ^ (1 - 2 * s) * deriv (csProfile s) t) atTop (𝓝 0) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have h0 : Tendsto (fun t : ℝ ↦ -(2 ^ (1 - 2 * s) / Real.Gamma s) * besselSubInt (1 - s) t)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_besselSubInt_atTop h1s).const_mul (-(2 ^ (1 - 2 * s) / Real.Gamma s))
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (weighted_deriv_csProfile_eq ht).symm

/-- **Caffarelli--Silvestre degenerate elliptic ODE**: for every `s : ℝ` and `t > 0`,
`(t^{1 - 2s} * φ_s'(t))' = t^{1 - 2s} * φ_s(t)`. -/
theorem hasDerivAt_weighted_deriv_csProfile {s t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ τ ^ (1 - 2 * s) * deriv (csProfile s) τ)
      (t ^ (1 - 2 * s) * csProfile s t) t := by
  have h1 := (hasDerivAt_besselSubInt (1 - s) ht).const_mul (-(2 ^ (1 - 2 * s) / Real.Gamma s))
  have heq : (fun τ : ℝ ↦ τ ^ (1 - 2 * s) * deriv (csProfile s) τ) =ᶠ[𝓝 t]
      fun τ : ℝ ↦ -(2 ^ (1 - 2 * s) / Real.Gamma s) * besselSubInt (1 - s) τ := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact weighted_deriv_csProfile_eq hτ
  refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [csProfile_eq_inv_gamma_mul_besselSubInt, besselSubInt_involution s ht]
  have hsub : (1 - s) - 1 = -s := by ring
  rw [hsub]
  have hpow : (t ^ 2 / 4) ^ s = 2 ^ (-2 * s) * t ^ (2 * s) := by
    rw [Real.div_rpow (sq_nonneg t) (by norm_num),
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, div_eq_mul_inv,
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_neg zero_le_two, mul_comm]
    congr 2; ring
  have h2 : 2 ^ (1 - 2 * s) * (2 : ℝ)⁻¹ = 2 ^ (-2 * s) := by
    rw [← Real.rpow_neg_one 2, ← Real.rpow_add two_pos]; congr 1; ring
  have htp : t ^ (1 - 2 * s) * t ^ (2 * s) = t := by
    rw [← Real.rpow_add ht, show (1 - 2 * s) + 2 * s = 1 by ring, Real.rpow_one]
  rw [hpow]
  calc -(2 ^ (1 - 2 * s) / Real.Gamma s) * (-(t / 2) * besselSubInt (-s) t)
      = (Real.Gamma s)⁻¹ * (2 ^ (1 - 2 * s) * (2 : ℝ)⁻¹) * t * besselSubInt (-s) t := by ring
    _ = (Real.Gamma s)⁻¹ * 2 ^ (-2 * s) * (t ^ (1 - 2 * s) * t ^ (2 * s)) *
          besselSubInt (-s) t := by rw [h2, htp]
    _ = t ^ (1 - 2 * s) * ((Real.Gamma s)⁻¹ * (2 ^ (-2 * s) * t ^ (2 * s) *
          besselSubInt (-s) t)) := by ring

/-- Exact harmonic Poisson specialization at `s = 1 / 2`:
`csProfile (1 / 2) t = Real.exp (-|t|)`. -/
theorem csProfile_one_half (t : ℝ) : csProfile (1 / 2) t = Real.exp (-|t|) := by
  suffices hpos : ∀ τ : ℝ, 0 ≤ τ → csProfile (1 / 2) τ = Real.exp (-τ) by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; exact hpos t ht
    · rw [abs_of_nonpos ht, ← csProfile_neg]; exact hpos (-t) (neg_nonneg.mpr ht)
  intro τ hτ
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp
  have hode : ∀ x : ℝ, 0 < x → HasDerivAt (csProfile (1 / 2)) (-csProfile (1 / 2) x) x :=
    fun x hx ↦ by
      have h1 := hasDerivAt_csProfile (s := 1 / 2) hx
      have h2 : -(2 ^ (1 - 2 * (1 / 2 : ℝ)) / Real.Gamma (1 / 2)) * x ^ (2 * (1 / 2 : ℝ) - 1) *
          ∫ u in Ioi (0 : ℝ), u ^ ((1 - (1 / 2 : ℝ)) - 1) * Real.exp (-u - x ^ 2 / (4 * u)) =
          -csProfile (1 / 2) x := by
        rw [csProfile_def]
        norm_num [Real.rpow_zero]
      rwa [h2] at h1
  let g : ℝ → ℝ := fun x ↦ Real.exp x * csProfile (1 / 2) x
  have hg_cont : ContinuousOn g (Icc 0 τ) :=
    (Real.continuous_exp.mul (continuous_csProfile (by norm_num))).continuousOn
  have hg_deriv : ∀ x ∈ Ioo 0 τ, HasDerivAt g 0 x := fun x hx ↦ by
    have hmul := (Real.hasDerivAt_exp x).mul (hode x hx.1)
    convert hmul using 1; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hτ_pos hg_cont hg_deriv
  have hgeq : g τ = g 0 := by
    have h0 : g τ - g 0 = 0 := by
      have hdiv := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hτ_pos.ne')
      exact hdiv
    linarith
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hgeq
  calc csProfile (1 / 2) τ = Real.exp (-τ) * (Real.exp τ * csProfile (1 / 2) τ) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-τ) * 1 := by rw [show Real.exp τ * csProfile (1 / 2) τ = g τ from rfl, hgeq]
    _ = Real.exp (-τ) := mul_one _

/-- Shared boundary-flux primitive `g(t) = t^{1 - 2s} φ_s(t) φ_s'(t)` (extended continuously to
`-caffarelliSilvestreConst s` at `0`) satisfying the hypotheses of the improper FTC on `(0, ∞)`. -/
private theorem csProfile_energy_primitive {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    let g : ℝ → ℝ := fun t ↦
      if t = 0 then -caffarelliSilvestreConst s
      else t ^ (1 - 2 * s) * csProfile s t * deriv (csProfile s) t
    ContinuousWithinAt g (Ici 0) 0 ∧
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt g
        (t ^ (1 - 2 * s) * (csProfile s t ^ 2 + deriv (csProfile s) t ^ 2)) t) ∧
      (∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ (1 - 2 * s) * (csProfile s t ^ 2 + deriv (csProfile s) t ^ 2)) ∧
      Tendsto g atTop (𝓝 0) := by
  intro g
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hgt : Tendsto g (𝓝[>] 0) (𝓝 (-caffarelliSilvestreConst s)) := by
      have hprod : Tendsto (fun t : ℝ ↦
          csProfile s t * (t ^ (1 - 2 * s) * deriv (csProfile s) t))
          (𝓝[>] 0) (𝓝 (1 * (-caffarelliSilvestreConst s))) := by
        have h1 : Tendsto (csProfile s) (𝓝[>] 0) (𝓝 1) := by
          rw [← csProfile_zero hs₀]
          exact ((continuous_csProfile hs₀).tendsto 0).mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun t : ℝ ↦ t ^ (1 - 2 * s) * deriv (csProfile s) t)
            (𝓝[>] 0) (𝓝 (-caffarelliSilvestreConst s)) := by
          simpa only [neg_mul, neg_neg] using (tendsto_weighted_deriv_csProfile_zero hs₁).neg
        exact h1.mul h2
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
      simp only [g, ht0, ↓reduceIte]; ring
    have hgt' : ContinuousWithinAt g (Ioi 0) 0 := by
      have hg0 : g 0 = -caffarelliSilvestreConst s := by simp [g]
      rw [ContinuousWithinAt, hg0]
      exact hgt
    exact continuousWithinAt_Ioi_iff_Ici.mp hgt'
  · intro t ht
    have h1 := hasDerivAt_csProfile (s := s) ht
    have h2 := hasDerivAt_weighted_deriv_csProfile (s := s) ht
    have hmul := h1.mul h2
    have heq : g =ᶠ[𝓝 t] fun τ : ℝ ↦
        csProfile s τ * (τ ^ (1 - 2 * s) * deriv (csProfile s) τ) := by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ
      have hτ0 : τ ≠ 0 := (mem_Ioi.mp hτ).ne'
      simp only [g, hτ0, ↓reduceIte]; ring
    refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [h1.deriv]; ring
  · intro t ht
    have ht0 : 0 < t := ht; positivity
  · have hprod : Tendsto (fun t : ℝ ↦
        csProfile s t * (t ^ (1 - 2 * s) * deriv (csProfile s) t)) atTop (𝓝 (0 * 0)) :=
      (tendsto_csProfile_atTop hs₀).mul (tendsto_weighted_deriv_csProfile_atTop hs₁)
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ht.ne'
    simp only [g, ht0, ↓reduceIte]; ring

/-- Integrability of the 1D Caffarelli--Silvestre energy density on `(0, ∞)` for `0 < s < 1`. -/
theorem integrableOn_csProfile_energy {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IntegrableOn (fun t : ℝ ↦
      t ^ (1 - 2 * s) * (csProfile s t ^ 2 + deriv (csProfile s) t ^ 2)) (Ioi 0) := by
  obtain ⟨hc, hd, hnn, htop⟩ := csProfile_energy_primitive hs₀ hs₁
  exact integrableOn_Ioi_deriv_of_nonneg hc hd hnn htop

/-- **One-dimensional Caffarelli--Silvestre energy identity**: for `0 < s < 1`,
`∫ t ∈ (0, ∞), t^{1 - 2s} (φ_s(t)² + φ_s'(t)²) dt = caffarelliSilvestreConst s`. -/
theorem integral_csProfile_energy {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∫ t in Ioi (0 : ℝ),
      t ^ (1 - 2 * s) * (csProfile s t ^ 2 + deriv (csProfile s) t ^ 2) =
      caffarelliSilvestreConst s := by
  obtain ⟨hc, hd, hnn, htop⟩ := csProfile_energy_primitive hs₀ hs₁
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg hc hd hnn htop
  simpa only [↓reduceIte, zero_sub, neg_neg] using hftc

end Profile

section ExtensionIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem memLp_csProfile_smul_fourier {s : ℝ} (hs₀ : 0 < s)
    (u : RealFracSobolev E s) (y : ℝ) :
    MemLp (fun ξ : E ↦ (csProfile s (2 * π * ‖ξ‖ * y) : ℝ) • u.fourierLp ξ) 2 volume := by
  have hcont : Continuous (fun ξ : E ↦ csProfile s (2 * π * ‖ξ‖ * y)) :=
    (continuous_csProfile hs₀).comp ((continuous_const.mul continuous_norm).mul continuous_const)
  refine (Lp.memLp u.fourierLp).mono
    (hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u.fourierLp))
    (.of_forall fun ξ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (csProfile_pos hs₀ _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (csProfile_le_one hs₀ _)

/-- The Fourier-space `y`-slice `ξ ↦ φ_s(2π ‖ξ‖ y) • 𝓕 u(ξ)` in `Lp ℂ 2 volume` of the
Caffarelli--Silvestre `s`-harmonic extension (`0 < s`). -/
def csExtensionFourierSlice {s : ℝ} (hs₀ : 0 < s) (u : RealFracSobolev E s) (y : ℝ) :
    Lp ℂ 2 (volume : Measure E) :=
  (memLp_csProfile_smul_fourier hs₀ u y).toLp _

/-- Almost-everywhere evaluation of `csExtensionFourierSlice hs₀ u y`. -/
theorem csExtensionFourierSlice_ae {s : ℝ} (hs₀ : 0 < s) (u : RealFracSobolev E s) (y : ℝ) :
    csExtensionFourierSlice hs₀ u y =ᵐ[volume]
      fun ξ : E ↦ (csProfile s (2 * π * ‖ξ‖ * y) : ℝ) • u.fourierLp ξ :=
  (memLp_csProfile_smul_fourier hs₀ u y).coeFn_toLp

/-- At `y = 0`, `csExtensionFourierSlice hs₀ u 0 = u.fourierLp`. -/
@[simp]
theorem csExtensionFourierSlice_zero {s : ℝ} (hs₀ : 0 < s) (u : RealFracSobolev E s) :
    csExtensionFourierSlice hs₀ u 0 = u.fourierLp := by
  refine Lp.ext ?_
  filter_upwards [csExtensionFourierSlice_ae hs₀ u 0] with ξ hξ
  rw [hξ, mul_zero, csProfile_zero hs₀, one_smul]

/-- The spatial `y`-slice `x ↦ E_s(u)(x, y)` of the Caffarelli--Silvestre `s`-harmonic extension
of `u : RealFracSobolev E s` (`0 < s`), realized in `Lp ℝ 2 volume` via inverse Plancherel
transform of `csExtensionFourierSlice hs₀ u y`. -/
def csExtensionSlice {s : ℝ} (hs₀ : 0 < s) (u : RealFracSobolev E s) (y : ℝ) :
    Lp ℝ 2 (volume : Measure E) :=
  (Complex.reCLM.compLpL 2 (volume : Measure E)) (𝓕⁻ (csExtensionFourierSlice hs₀ u y))

/-- Definitional formula for `csExtensionSlice`. -/
theorem csExtensionSlice_def {s : ℝ} (hs₀ : 0 < s) (u : RealFracSobolev E s) (y : ℝ) :
    csExtensionSlice hs₀ u y =
      (Complex.reCLM.compLpL 2 (volume : Measure E)) (𝓕⁻ (csExtensionFourierSlice hs₀ u y)) := by
  rfl

/-- At `y = 0`, `csExtensionSlice hs₀ u 0 = u.toLp`. -/
@[simp]
theorem csExtensionSlice_zero {s : ℝ} (hs₀ : 0 < s) (u : RealFracSobolev E s) :
    csExtensionSlice hs₀ u 0 = u.toLp := by
  rw [csExtensionSlice_def, csExtensionFourierSlice_zero hs₀ u, fourierLp_def,
    FourierTransform.fourierInv_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp u.toLp),
    Complex.ofRealCLM.coeFn_compLp u.toLp] with x h1 h2
  change ((Complex.reCLM.compLp (Complex.ofRealCLM.compLp u.toLp)) x) = u.toLp x
  rw [h1, h2]
  simp

/-- `L²` contraction of the Caffarelli--Silvestre extension slices:
`‖csExtensionSlice hs₀ u y‖ ≤ ‖u.toLp‖` for every `y : ℝ`. -/
theorem norm_csExtensionSlice_le {s : ℝ} (hs₀ : 0 < s) (u : RealFracSobolev E s) (y : ℝ) :
    ‖csExtensionSlice hs₀ u y‖ ≤ ‖u.toLp‖ := by
  set g : Lp ℂ 2 (volume : Measure E) := csExtensionFourierSlice hs₀ u y
  set h : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ g
  have hre : ‖(Complex.reCLM.compLpL 2 (volume : Measure E)) h‖ ≤ ‖h‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [Complex.reCLM.coeFn_compLp h] with x hx
    change ‖(Complex.reCLM.compLp h) x‖ ≤ ‖h x‖
    rw [hx, Complex.reCLM_apply, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hg : ‖g‖ ≤ ‖u.fourierLp‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [csExtensionFourierSlice_ae hs₀ u y] with ξ hξ
    rw [hξ, norm_smul, Real.norm_of_nonneg (csProfile_pos hs₀ _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (csProfile_le_one hs₀ _)
  have hinv : ‖h‖ = ‖g‖ := (Lp.fourierTransformₗᵢ E ℂ).symm.norm_map g
  calc ‖csExtensionSlice hs₀ u y‖ = ‖(Complex.reCLM.compLpL 2 (volume : Measure E)) h‖ := rfl
    _ ≤ ‖h‖ := hre
    _ = ‖g‖ := hinv
    _ ≤ ‖u.fourierLp‖ := hg
    _ = ‖u.toLp‖ := norm_fourierLp u

/-- **Boundary trace recovery in `L²(E)`**: as `y → 0`, `csExtensionSlice hs₀ u y → u.toLp`
strongly in `Lp ℝ 2 volume`. -/
theorem tendsto_csExtensionSlice_zero {s : ℝ} (hs₀ : 0 < s) (u : RealFracSobolev E s) :
    Tendsto (csExtensionSlice hs₀ u) (𝓝 0) (𝓝 u.toLp) := by
  suffices hfour : Tendsto (csExtensionFourierSlice hs₀ u) (𝓝 0) (𝓝 u.fourierLp) by
    have hcont : Continuous (fun g : Lp ℂ 2 (volume : Measure E) ↦
        (Complex.reCLM.compLpL 2 (volume : Measure E)) (𝓕⁻ g)) :=
      (Complex.reCLM.compLpL 2 (volume : Measure E)).continuous.comp
        (Lp.fourierTransformₗᵢ E ℂ).symm.continuous
    have hlim := (hcont.tendsto u.fourierLp).comp hfour
    have h0 : (Complex.reCLM.compLpL 2 (volume : Measure E)) (𝓕⁻ u.fourierLp) = u.toLp := by
      rw [← csExtensionSlice_zero hs₀ u, csExtensionSlice_def, csExtensionFourierSlice_zero hs₀ u]
    rwa [h0] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tendsto : Tendsto (fun y : ℝ ↦
      ∫ ξ : E, (1 - csProfile s (2 * π * ‖ξ‖ * y)) ^ 2 * ‖u.fourierLp ξ‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have hdom : Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hcont_int : Continuous (fun y : ℝ ↦
        ∫ ξ : E, (1 - csProfile s (2 * π * ‖ξ‖ * y)) ^ 2 * ‖u.fourierLp ξ‖ ^ 2) :=
      continuous_of_dominated (bound := fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2)
        (fun y ↦ by
          have hc : Continuous (fun ξ : E ↦ (1 - csProfile s (2 * π * ‖ξ‖ * y)) ^ 2) := by
            have hc1 : Continuous (fun ξ : E ↦ 2 * π * ‖ξ‖ * y) :=
              ((continuous_const.mul (continuous_norm (E := E))).mul continuous_const)
            exact (continuous_const.sub ((continuous_csProfile hs₀).comp hc1)).pow 2
          exact hc.aestronglyMeasurable.mul hdom.aestronglyMeasurable)
        (fun y ↦ .of_forall fun ξ ↦ by
          have hpos := (csProfile_pos hs₀ (2 * π * ‖ξ‖ * y)).le
          have hle1 := csProfile_le_one hs₀ (2 * π * ‖ξ‖ * y)
          have hsub0 : 0 ≤ 1 - csProfile s (2 * π * ‖ξ‖ * y) := sub_nonneg.mpr hle1
          have hsub1 : 1 - csProfile s (2 * π * ‖ξ‖ * y) ≤ 1 := by linarith
          have hsq1 : (1 - csProfile s (2 * π * ‖ξ‖ * y)) ^ 2 ≤ 1 := by nlinarith
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) hsq1)
        hdom
        (.of_forall fun ξ ↦ by
          have hc1 : Continuous (fun x : ℝ ↦ 2 * π * ‖ξ‖ * x) :=
            continuous_const.mul continuous_id
          have hc2 : Continuous (fun x : ℝ ↦ (1 - csProfile s (2 * π * ‖ξ‖ * x)) ^ 2) :=
            (continuous_const.sub ((continuous_csProfile hs₀).comp hc1)).pow 2
          exact hc2.mul continuous_const)
    simpa [csProfile_zero hs₀] using hcont_int.tendsto 0
  have hnorm_eq : ∀ y : ℝ,
      ‖csExtensionFourierSlice hs₀ u y - u.fourierLp‖ =
        Real.sqrt (∫ ξ : E, (1 - csProfile s (2 * π * ‖ξ‖ * y)) ^ 2 * ‖u.fourierLp ξ‖ ^ 2) := by
    intro y
    set d : Lp ℂ 2 (volume : Measure E) := csExtensionFourierSlice hs₀ u y - u.fourierLp
    have hdsq : ‖d‖ ^ 2 =
        ∫ ξ : E, (1 - csProfile s (2 * π * ‖ξ‖ * y)) ^ 2 * ‖u.fourierLp ξ‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
      change Complex.reCLM (∫ ξ : E, ⟪d ξ, d ξ⟫_ℂ) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner d d)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (csExtensionFourierSlice hs₀ u y) u.fourierLp,
        csExtensionFourierSlice_ae hs₀ u y] with ξ h1 h2
      have h3 : d ξ = ((csProfile s (2 * π * ‖ξ‖ * y) - 1 : ℝ) : ℂ) * u.fourierLp ξ := by
        rw [h1, Pi.sub_apply, h2, Complex.real_smul]
        push_cast; ring
      simp only [Complex.reCLM_apply, RCLike.inner_apply, h3, map_mul, Complex.conj_ofReal]
      have hmul : ((csProfile s (2 * π * ‖ξ‖ * y) - 1 : ℝ) : ℂ) * u.fourierLp ξ *
          (((csProfile s (2 * π * ‖ξ‖ * y) - 1 : ℝ) : ℂ) * starRingEnd ℂ (u.fourierLp ξ)) =
          (((1 - csProfile s (2 * π * ‖ξ‖ * y)) ^ 2 : ℝ) : ℂ) *
            (u.fourierLp ξ * starRingEnd ℂ (u.fourierLp ξ)) := by
        push_cast; ring
      rw [hmul, Complex.re_ofReal_mul, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    calc ‖d‖ = Real.sqrt (‖d‖ ^ 2) := (Real.sqrt_sq (norm_nonneg d)).symm
      _ = Real.sqrt (∫ ξ : E, (1 - csProfile s (2 * π * ‖ξ‖ * y)) ^ 2 * ‖u.fourierLp ξ‖ ^ 2) := by
          rw [hdsq]
  have hsqrt_lim : Tendsto (fun y : ℝ ↦
      Real.sqrt (∫ ξ : E, (1 - csProfile s (2 * π * ‖ξ‖ * y)) ^ 2 * ‖u.fourierLp ξ‖ ^ 2))
      (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hsq_tendsto.sqrt
  exact hsqrt_lim.congr fun y ↦ (hnorm_eq y).symm

/-- The Fourier-slice Caffarelli--Silvestre half-space Dirichlet bilinear form on
`RealFracSobolev E s`: for `u, v ∈ H^s(E)`,
`∫_{y > 0} y^{1 - 2s} ∫_{ξ ∈ E} ω(ξ)² (φ_s(ω(ξ)y)² + φ_s'(ω(ξ)y)²) Re(𝓕 u(ξ) conj(𝓕 v(ξ))) dξ dy`,
where `ω(ξ) = 2π ‖ξ‖`. By Plancherel in `x ∈ E`, this equals
`∫_{E × (0, ∞)} y^{1 - 2s} ⟨∇_{x,y} E_s(u), ∇_{x,y} E_s(v)⟩ dx dy`. -/
def csExtensionForm (s : ℝ) (u v : RealFracSobolev E s) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ (1 - 2 * s) *
    ∫ ξ : E, ((2 * π * ‖ξ‖) ^ 2 * csProfile s (2 * π * ‖ξ‖ * y) ^ 2 +
        (2 * π * ‖ξ‖ * deriv (csProfile s) (2 * π * ‖ξ‖ * y)) ^ 2) *
      (u.fourierLp ξ * star (v.fourierLp ξ)).re

/-- Definitional formula for `csExtensionForm`. -/
theorem csExtensionForm_def (s : ℝ) (u v : RealFracSobolev E s) :
    csExtensionForm s u v =
      ∫ y in Ioi (0 : ℝ), y ^ (1 - 2 * s) *
        ∫ ξ : E, ((2 * π * ‖ξ‖) ^ 2 * csProfile s (2 * π * ‖ξ‖ * y) ^ 2 +
            (2 * π * ‖ξ‖ * deriv (csProfile s) (2 * π * ‖ξ‖ * y)) ^ 2) *
          (u.fourierLp ξ * star (v.fourierLp ξ)).re := by rfl

/-- The Fourier-slice Caffarelli--Silvestre half-space Dirichlet energy on `RealFracSobolev E s`:
`∫_{y > 0} y^{1 - 2s} ∫_{ξ ∈ E} ω(ξ)² (φ_s(ω(ξ)y)² + φ_s'(ω(ξ)y)²) ‖𝓕 u(ξ)‖² dξ dy`,
representing `∫_{E × (0, ∞)} y^{1 - 2s} |∇_{x,y} E_s(u)|² dx dy`. -/
def csExtensionEnergy (s : ℝ) (u : RealFracSobolev E s) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ (1 - 2 * s) *
    ∫ ξ : E, ((2 * π * ‖ξ‖) ^ 2 * csProfile s (2 * π * ‖ξ‖ * y) ^ 2 +
        (2 * π * ‖ξ‖ * deriv (csProfile s) (2 * π * ‖ξ‖ * y)) ^ 2) *
      ‖u.fourierLp ξ‖ ^ 2

/-- Definitional formula for `csExtensionEnergy`. -/
theorem csExtensionEnergy_def (s : ℝ) (u : RealFracSobolev E s) :
    csExtensionEnergy s u =
      ∫ y in Ioi (0 : ℝ), y ^ (1 - 2 * s) *
        ∫ ξ : E, ((2 * π * ‖ξ‖) ^ 2 * csProfile s (2 * π * ‖ξ‖ * y) ^ 2 +
            (2 * π * ‖ξ‖ * deriv (csProfile s) (2 * π * ‖ξ‖ * y)) ^ 2) *
          ‖u.fourierLp ξ‖ ^ 2 := by rfl

/-- Diagonal specialization: `csExtensionEnergy s u = csExtensionForm s u u`. -/
theorem csExtensionEnergy_eq_csExtensionForm (s : ℝ) (u : RealFracSobolev E s) :
    csExtensionEnergy s u = csExtensionForm s u u := by
  rw [csExtensionEnergy_def, csExtensionForm_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; congr 1
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Scaling the 1D Caffarelli--Silvestre energy integral by a frequency `ω ≥ 0`:
`∫ y ∈ (0, ∞), y^{1 - 2s} ω² (φ_s(ω y)² + φ_s'(ω y)²) dy = caffarelliSilvestreConst s * ω^{2s}`. -/
private theorem integral_scaled_csProfile_energy {s ω : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hω : 0 ≤ ω) :
    ∫ y in Ioi (0 : ℝ),
      y ^ (1 - 2 * s) * ((ω ^ 2 * csProfile s (ω * y) ^ 2 +
        (ω * deriv (csProfile s) (ω * y)) ^ 2)) =
      caffarelliSilvestreConst s * ω ^ (2 * s) := by
  rcases hω.eq_or_lt with rfl | hω_pos
  · simp [Real.zero_rpow (by linarith : 2 * s ≠ 0)]
  · have hcomp := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ t ^ (1 - 2 * s) * (csProfile s t ^ 2 + deriv (csProfile s) t ^ 2)) 0 hω_pos
    rw [mul_zero, smul_eq_mul, integral_csProfile_energy hs₀ hs₁] at hcomp
    have hpt : ∀ y ∈ Ioi (0 : ℝ),
        y ^ (1 - 2 * s) * (ω ^ 2 * csProfile s (ω * y) ^ 2 +
            (ω * deriv (csProfile s) (ω * y)) ^ 2) =
          ω ^ (2 * s + 1) * ((ω * y) ^ (1 - 2 * s) *
            (csProfile s (ω * y) ^ 2 + deriv (csProfile s) (ω * y) ^ 2)) := fun y hy ↦ by
      have hy0 : 0 < y := hy
      rw [Real.mul_rpow hω_pos.le hy0.le]
      have hω2 : ω ^ (2 * s + 1) * ω ^ (1 - 2 * s) = ω ^ 2 := by
        rw [← Real.rpow_add hω_pos, show (2 * s + 1) + (1 - 2 * s) = 2 by ring, Real.rpow_two]
      calc y ^ (1 - 2 * s) * (ω ^ 2 * csProfile s (ω * y) ^ 2 +
              (ω * deriv (csProfile s) (ω * y)) ^ 2)
          = ω ^ 2 * (y ^ (1 - 2 * s) * (csProfile s (ω * y) ^ 2 +
              deriv (csProfile s) (ω * y) ^ 2)) := by ring
        _ = (ω ^ (2 * s + 1) * ω ^ (1 - 2 * s)) * (y ^ (1 - 2 * s) *
              (csProfile s (ω * y) ^ 2 + deriv (csProfile s) (ω * y) ^ 2)) := by rw [hω2]
        _ = ω ^ (2 * s + 1) * (ω ^ (1 - 2 * s) * y ^ (1 - 2 * s) *
              (csProfile s (ω * y) ^ 2 + deriv (csProfile s) (ω * y) ^ 2)) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hcomp]
    have hω_cancel : ω ^ (2 * s + 1) * ω⁻¹ = ω ^ (2 * s) := by
      rw [← Real.rpow_neg_one ω, ← Real.rpow_add hω_pos]; congr 1; ring
    calc ω ^ (2 * s + 1) * (ω⁻¹ * caffarelliSilvestreConst s)
        = caffarelliSilvestreConst s * (ω ^ (2 * s + 1) * ω⁻¹) := by ring
      _ = caffarelliSilvestreConst s * ω ^ (2 * s) := by rw [hω_cancel]

/-- Integrability of the scaled 1D energy density on `(0, ∞)`. -/
private theorem integrableOn_scaled_csProfile_energy {s ω : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hω : 0 ≤ ω) :
    IntegrableOn (fun y : ℝ ↦
      y ^ (1 - 2 * s) * (ω ^ 2 * csProfile s (ω * y) ^ 2 +
        (ω * deriv (csProfile s) (ω * y)) ^ 2)) (Ioi 0) := by
  rcases hω.eq_or_lt with rfl | hω_pos
  · simp
  · have hsc := integrableOn_comp_mul_left_Ioi hω_pos (integrableOn_csProfile_energy hs₀ hs₁)
    have hmul : IntegrableOn (fun y : ℝ ↦
        ω ^ (2 * s + 1) * ((ω * y) ^ (1 - 2 * s) *
          (csProfile s (ω * y) ^ 2 + deriv (csProfile s) (ω * y) ^ 2))) (Ioi 0) :=
      hsc.const_mul (ω ^ (2 * s + 1))
    refine hmul.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0 : 0 < y := hy
    dsimp only
    rw [Real.mul_rpow hω_pos.le hy0.le]
    have hω2 : ω ^ (2 * s + 1) * ω ^ (1 - 2 * s) = ω ^ 2 := by
      rw [← Real.rpow_add hω_pos, show (2 * s + 1) + (1 - 2 * s) = 2 by ring, Real.rpow_two]
    calc ω ^ (2 * s + 1) * (ω ^ (1 - 2 * s) * y ^ (1 - 2 * s) *
            (csProfile s (ω * y) ^ 2 + deriv (csProfile s) (ω * y) ^ 2))
        = (ω ^ (2 * s + 1) * ω ^ (1 - 2 * s)) * (y ^ (1 - 2 * s) *
            (csProfile s (ω * y) ^ 2 + deriv (csProfile s) (ω * y) ^ 2)) := by ring
      _ = y ^ (1 - 2 * s) * (ω ^ 2 * csProfile s (ω * y) ^ 2 +
            (ω * deriv (csProfile s) (ω * y)) ^ 2) := by rw [hω2]; ring

/-- **Caffarelli--Silvestre bilinear extension isometry**: for `0 < s < 1` and
`u, v : RealFracSobolev E s`,
`csExtensionForm s u v = caffarelliSilvestreConst s * u.fracDirichletForm v`. -/
theorem csExtensionForm_eq_mul_fracDirichletForm {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u v : RealFracSobolev E s) :
    csExtensionForm s u v = caffarelliSilvestreConst s * u.fracDirichletForm v := by
  let K : ℝ → E → ℝ := fun y ξ ↦
    y ^ (1 - 2 * s) * ((2 * π * ‖ξ‖) ^ 2 * csProfile s (2 * π * ‖ξ‖ * y) ^ 2 +
      (2 * π * ‖ξ‖ * deriv (csProfile s) (2 * π * ‖ξ‖ * y)) ^ 2)
  let F : ℝ → E → ℝ := fun y ξ ↦ K y ξ * (u.fourierLp ξ * star (v.fourierLp ξ)).re
  -- Joint measurability of `F` on `(Ioi 0) × E`.
  have hmeas_F : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    have hm_y : Measurable (fun p : ℝ × E ↦ p.1 ^ (1 - 2 * s)) :=
      measurable_fst.pow_const _
    have hm_ω : Measurable (fun p : ℝ × E ↦ 2 * π * ‖p.2‖) :=
      measurable_const.mul measurable_snd.norm
    have hm_arg : Measurable (fun p : ℝ × E ↦ 2 * π * ‖p.2‖ * p.1) :=
      hm_ω.mul measurable_fst
    have hm_φ : Measurable (fun p : ℝ × E ↦ csProfile s (2 * π * ‖p.2‖ * p.1)) :=
      (continuous_csProfile hs₀).measurable.comp hm_arg
    have hm_dφ : Measurable (fun p : ℝ × E ↦ deriv (csProfile s) (2 * π * ‖p.2‖ * p.1)) :=
      (measurable_deriv (csProfile s)).comp hm_arg
    have hm_K : Measurable (Function.uncurry K) :=
      hm_y.mul (((hm_ω.pow_const 2).mul (hm_φ.pow_const 2)).add ((hm_ω.mul hm_dφ).pow_const 2))
    have hm_uv : AEStronglyMeasurable (fun ξ : E ↦ (u.fourierLp ξ * star (v.fourierLp ξ)).re)
        (volume : Measure E) :=
      Complex.continuous_re.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u.fourierLp).mul
          (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v.fourierLp)))
    exact hm_K.aestronglyMeasurable.mul hm_uv.comp_snd
  -- Integrability of `ξ ↦ (2π‖ξ‖)^{2s} |(𝓕 u(ξ) conj(𝓕 v(ξ))).re|` in `L¹(E)`.
  have hint_uv : Integrable
      (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u.fourierLp ξ * star (v.fourierLp ξ)).re‖)
      (volume : Measure E) := by
    have hinner := L2.integrable_inner (𝕜 := ℂ) u.weightedFourier v.weightedFourier
    refine hinner.norm.mono' ?_ ?_
    · have hm_w : Measurable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s)) :=
        (measurable_const.mul measurable_norm).pow_const _
      have hm_re : AEStronglyMeasurable
          (fun ξ : E ↦ ‖(u.fourierLp ξ * star (v.fourierLp ξ)).re‖) (volume : Measure E) :=
        (Complex.continuous_re.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable u.fourierLp).mul
            (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v.fourierLp)))).norm
      exact hm_w.aestronglyMeasurable.mul hm_re
    · filter_upwards [weightedFourier_ae hs₀.le u, weightedFourier_ae hs₀.le v] with ξ hu hv
      have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
      have hpow : (2 * π * ‖ξ‖) ^ s * (2 * π * ‖ξ‖) ^ s = (2 * π * ‖ξ‖) ^ (2 * s) := by
        rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hnn, Nat.cast_ofNat, mul_comm s 2]
      rw [hu, hv, Real.norm_of_nonneg (by positivity), RCLike.inner_apply, Complex.real_smul,
        Complex.real_smul, norm_mul, map_mul, norm_mul, norm_mul, Complex.norm_conj,
        Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnn s)]
      have hre_le : ‖(u.fourierLp ξ * star (v.fourierLp ξ)).re‖ ≤
          ‖u.fourierLp ξ‖ * ‖v.fourierLp ξ‖ := by
        rw [Real.norm_eq_abs]
        calc |(u.fourierLp ξ * star (v.fourierLp ξ)).re|
            ≤ ‖u.fourierLp ξ * star (v.fourierLp ξ)‖ := Complex.abs_re_le_norm _
          _ = ‖u.fourierLp ξ‖ * ‖v.fourierLp ξ‖ := by rw [norm_mul, norm_star]
      calc (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u.fourierLp ξ * star (v.fourierLp ξ)).re‖
          ≤ (2 * π * ‖ξ‖) ^ (2 * s) * (‖u.fourierLp ξ‖ * ‖v.fourierLp ξ‖) := by gcongr
        _ = ((2 * π * ‖ξ‖) ^ s * ‖v.fourierLp ξ‖) * ((2 * π * ‖ξ‖) ^ s * ‖u.fourierLp ξ‖) := by
            rw [← hpow]; ring
  -- Product integrability of `F` via `integrable_prod_iff'`.
  have hF_prod : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    rw [integrable_prod_iff' hmeas_F]
    refine ⟨.of_forall fun ξ ↦ ?_, ?_⟩
    · have hω_nn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
      exact (integrableOn_scaled_csProfile_energy hs₀ hs₁ hω_nn).mul_const
        (u.fourierLp ξ * star (v.fourierLp ξ)).re
    · have hnorm_eq : ∀ ξ : E,
          (∫ y in Ioi (0 : ℝ), ‖F y ξ‖) =
            caffarelliSilvestreConst s * ((2 * π * ‖ξ‖) ^ (2 * s) *
              ‖(u.fourierLp ξ * star (v.fourierLp ξ)).re‖) := fun ξ ↦ by
        have hK_nn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ K y ξ := fun y hy ↦ by
          have hy0 : 0 < y := hy; dsimp only [K]; positivity
        have hcongr : (∫ y in Ioi (0 : ℝ), ‖F y ξ‖) =
            ∫ y in Ioi (0 : ℝ), K y ξ * ‖(u.fourierLp ξ * star (v.fourierLp ξ)).re‖ :=
          setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
            dsimp only [F]; rw [norm_mul, Real.norm_of_nonneg (hK_nn y hy)]
        rw [hcongr, integral_mul_const, integral_scaled_csProfile_energy hs₀ hs₁ (by positivity)]
        ring
      exact (hint_uv.const_mul (caffarelliSilvestreConst s)).congr
        (.of_forall fun ξ ↦ (hnorm_eq ξ).symm)
  -- Rewrite `csExtensionForm` into a double integral and apply Fubini (`integral_integral_swap`).
  have hrew : csExtensionForm s u v = ∫ y in Ioi (0 : ℝ), ∫ ξ : E, F y ξ := by
    rw [csExtensionForm_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [F, K]; ring
  rw [hrew, integral_integral_swap hF_prod]
  have hinner_eval : ∀ ξ : E,
      (∫ y in Ioi (0 : ℝ), F y ξ) =
        caffarelliSilvestreConst s *
          ((2 * π * ‖ξ‖) ^ (2 * s) * (u.fourierLp ξ * star (v.fourierLp ξ)).re) := fun ξ ↦ by
    simp only [F]
    rw [integral_mul_const, integral_scaled_csProfile_energy hs₀ hs₁ (by positivity)]
    ring
  simp_rw [hinner_eval]
  rw [integral_const_mul, fracDirichletForm_eq_integral hs₀.le u v]

/-- **Caffarelli--Silvestre extension energy isometry**: for `0 < s < 1` and
`u : RealFracSobolev E s`,
`csExtensionEnergy s u = caffarelliSilvestreConst s * u.fracSeminormSq`. -/
theorem csExtensionEnergy_eq_mul_fracSeminormSq {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : RealFracSobolev E s) :
    csExtensionEnergy s u = caffarelliSilvestreConst s * u.fracSeminormSq := by
  rw [csExtensionEnergy_eq_csExtensionForm, csExtensionForm_eq_mul_fracDirichletForm hs₀ hs₁ u u,
    fracSeminormSq_def]

/-- At `s = 1 / 2` (the harmonic Poisson extension), the Caffarelli--Silvestre half-space energy
equals `u.fracSeminormSq` with constant `1`. -/
theorem csExtensionEnergy_one_half (u : RealFracSobolev E (1 / 2)) :
    csExtensionEnergy (1 / 2) u = u.fracSeminormSq := by
  rw [csExtensionEnergy_eq_mul_fracSeminormSq (by norm_num) (by norm_num) u,
    caffarelliSilvestreConst_one_half, one_mul]

@[simp]
theorem csExtensionForm_zero_left (s : ℝ) (v : RealFracSobolev E s) :
    csExtensionForm s 0 v = 0 := by
  rw [csExtensionForm_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
  have h0 : ∫ ξ : E, (((2 * π * ‖ξ‖) ^ 2 * csProfile s (2 * π * ‖ξ‖ * y) ^ 2 +
        (2 * π * ‖ξ‖ * deriv (csProfile s) (2 * π * ‖ξ‖ * y)) ^ 2) *
      ((0 : RealFracSobolev E s).fourierLp ξ * star (v.fourierLp ξ)).re) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ
    rw [fourierLp_zero, hξ, Pi.zero_apply, zero_mul, Complex.zero_re, mul_zero]; rfl
  rw [h0, mul_zero]

@[simp]
theorem csExtensionForm_zero_right (s : ℝ) (u : RealFracSobolev E s) :
    csExtensionForm s u 0 = 0 := by
  rw [csExtensionForm_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
  have h0 : ∫ ξ : E, (((2 * π * ‖ξ‖) ^ 2 * csProfile s (2 * π * ‖ξ‖ * y) ^ 2 +
        (2 * π * ‖ξ‖ * deriv (csProfile s) (2 * π * ‖ξ‖ * y)) ^ 2) *
      (u.fourierLp ξ * star ((0 : RealFracSobolev E s).fourierLp ξ)).re) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ
    rw [fourierLp_zero, hξ, Pi.zero_apply, star_zero, mul_zero, Complex.zero_re, mul_zero]; rfl
  rw [h0, mul_zero]

@[simp]
theorem csExtensionEnergy_zero (s : ℝ) :
    csExtensionEnergy s (0 : RealFracSobolev E s) = 0 := by
  rw [csExtensionEnergy_eq_csExtensionForm, csExtensionForm_zero_left]

/-- Symmetry of the Caffarelli--Silvestre half-space Dirichlet form. -/
theorem csExtensionForm_symm (s : ℝ) (u v : RealFracSobolev E s) :
    csExtensionForm s u v = csExtensionForm s v u := by
  rw [csExtensionForm_def, csExtensionForm_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; congr 1
  have hst : (v.fourierLp ξ * star (u.fourierLp ξ)).re =
      (star (u.fourierLp ξ * star (v.fourierLp ξ))).re := by
    rw [star_mul, star_star, mul_comm]
  rw [hst, Complex.star_def, Complex.conj_re]

/-- Nonnegativity of `csExtensionEnergy s u` for all `s : ℝ` and `u : RealFracSobolev E s`. -/
theorem csExtensionEnergy_nonneg (s : ℝ) (u : RealFracSobolev E s) :
    0 ≤ csExtensionEnergy s u := by
  rw [csExtensionEnergy_def]
  refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 < y := hy
  exact mul_nonneg (Real.rpow_nonneg hy0.le _)
    (integral_nonneg fun ξ ↦ mul_nonneg (by positivity) (sq_nonneg _))

/-- Cauchy--Schwarz inequality for the Caffarelli--Silvestre half-space Dirichlet form
(`0 < s < 1`). -/
theorem abs_csExtensionForm_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u v : RealFracSobolev E s) :
    |csExtensionForm s u v| ≤
      Real.sqrt (csExtensionEnergy s u) * Real.sqrt (csExtensionEnergy s v) := by
  have hk : 0 ≤ caffarelliSilvestreConst s := (caffarelliSilvestreConst_pos hs₀ hs₁).le
  rw [csExtensionForm_eq_mul_fracDirichletForm hs₀ hs₁ u v,
    csExtensionEnergy_eq_mul_fracSeminormSq hs₀ hs₁ u,
    csExtensionEnergy_eq_mul_fracSeminormSq hs₀ hs₁ v,
    abs_mul, abs_of_nonneg hk, Real.sqrt_mul hk, Real.sqrt_mul hk]
  calc caffarelliSilvestreConst s * |u.fracDirichletForm v|
      ≤ caffarelliSilvestreConst s *
          (Real.sqrt u.fracSeminormSq * Real.sqrt v.fracSeminormSq) :=
        mul_le_mul_of_nonneg_left (abs_fracDirichletForm_le u v) hk
    _ = Real.sqrt (caffarelliSilvestreConst s) * Real.sqrt u.fracSeminormSq *
          (Real.sqrt (caffarelliSilvestreConst s) * Real.sqrt v.fracSeminormSq) := by
        have hsq : Real.sqrt (caffarelliSilvestreConst s) *
            Real.sqrt (caffarelliSilvestreConst s) = caffarelliSilvestreConst s :=
          Real.mul_self_sqrt hk
        calc caffarelliSilvestreConst s *
                (Real.sqrt u.fracSeminormSq * Real.sqrt v.fracSeminormSq)
            = (Real.sqrt (caffarelliSilvestreConst s) *
                Real.sqrt (caffarelliSilvestreConst s)) *
                (Real.sqrt u.fracSeminormSq * Real.sqrt v.fracSeminormSq) := by rw [hsq]
          _ = Real.sqrt (caffarelliSilvestreConst s) * Real.sqrt u.fracSeminormSq *
                (Real.sqrt (caffarelliSilvestreConst s) * Real.sqrt v.fracSeminormSq) := by ring

end ExtensionIsometry

end TauCeti.RealFracSobolev
