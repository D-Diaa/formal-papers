module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Modulus Derivatives of the Jacobi Amplitude and Elliptic Functions

This module develops the joint two-variable differential calculus and modulus derivatives (DLMF
§22.16) of Legendre's incomplete elliptic integral of the first kind `TauCeti.Real.legendreF`,
Jacobi's amplitude `TauCeti.Real.jacobiAm`, and the classical Jacobi elliptic functions
`TauCeti.Real.jacobiSn`, `TauCeti.Real.jacobiCn`, and `TauCeti.Real.jacobiDn` across the
nonsingular modulus strip `k ^ 2 < 1`.

The key analytic bridge is the integral representation of the modulus partial derivative
`TauCeti.Real.legendreFModulusDeriv φ k = ∫ θ in (0 : ℝ)..φ, k * sin² θ * (1 - k² sin² θ)^(-3/2)`:
1. It agrees everywhere on `k ^ 2 < 1` (including `k = 0`) with the closed DLMF §19.4 formula from
   `TauCeti.Real.hasDerivAt_legendreF_modulus`, while avoiding any `0 / 0` removable singularity.
2. It is jointly continuous in `(φ, k)` on `{p : ℝ × ℝ | p.2 ^ 2 < 1}`, which combined with
   Lagrange's mean value theorem in `k` and continuity of the integrand yields strict Fréchet
   differentiability of `(φ, k) ↦ legendreF φ k` on the nonsingular strip.
3. Applying the strict inverse function theorem (`HasStrictFDerivAt.to_local_left_inverse`) to
   `(φ, k) ↦ (legendreF φ k, k)` and its explicit inverse `(u, k) ↦ (jacobiAm k u, k)` yields
   strict Fréchet differentiability and joint continuity of `jacobiAm`, `jacobiSn`, `jacobiCn`,
   and `jacobiDn`, the explicit DLMF §22.16 modulus derivatives, and general parameterized
   chain-rule derivatives along differentiable curves `t ↦ (u t, k t)`.

## Main declarations

* `TauCeti.Real.legendreFModulusDeriv`, `TauCeti.Real.legendreFModulusDeriv_def`,
  `TauCeti.Real.legendreFModulusDeriv_apply`, `TauCeti.Real.legendreFModulusDeriv_eq_dlmf`,
  `TauCeti.Real.hasDerivAt_legendreF_modulus_integral`,
  `TauCeti.Real.continuousOn_legendreFModulusDeriv`: integral form of `∂F/∂k`, agreement with the
  DLMF §19.4 formula for `k ^ 2 < 1` (including `k = 0`), and joint continuity in `(φ, k)`.
* `TauCeti.Real.hasStrictFDerivAt_legendreF_prod`: strict Fréchet differentiability of
  `fun p : ℝ × ℝ ↦ legendreF p.1 p.2` on `{p | p.2 ^ 2 < 1}`.
* `TauCeti.Real.hasStrictFDerivAt_jacobiAm_prod`, `TauCeti.Real.hasFDerivAt_jacobiAm_prod`,
  `TauCeti.Real.continuousOn_jacobiAm_prod`, `TauCeti.Real.continuousOn_jacobiSn_prod`,
  `TauCeti.Real.continuousOn_jacobiCn_prod`, `TauCeti.Real.continuousOn_jacobiDn_prod`:
  strict Fréchet differentiability of `jacobiAm` and joint continuity of `(am, sn, cn, dn)` on
  `{p : ℝ × ℝ | p.2 ^ 2 < 1}`.
* `TauCeti.Real.hasDerivAt_jacobiAm_modulus`, `TauCeti.Real.hasDerivAt_jacobiSn_modulus`,
  `TauCeti.Real.hasDerivAt_jacobiCn_modulus`, `TauCeti.Real.hasDerivAt_jacobiDn_modulus`:
  explicit DLMF §22.16 partial derivatives in the modulus `k` at fixed `u`.
* `TauCeti.Real.hasDerivAt_jacobiAm_comp`, `TauCeti.Real.hasDerivAt_jacobiSn_comp`,
  `TauCeti.Real.hasDerivAt_jacobiCn_comp`, `TauCeti.Real.hasDerivAt_jacobiDn_comp`:
  parameterized chain-rule derivatives along differentiable `(u t, k t)` with `k ξ ^ 2 < 1`.
* `TauCeti.Real.hasDerivAt_jacobiAm_modulus_zero`,
  `TauCeti.Real.hasDerivAt_jacobiSn_modulus_zero`,
  `TauCeti.Real.hasDerivAt_jacobiCn_modulus_zero`,
  `TauCeti.Real.hasDerivAt_jacobiDn_modulus_zero`,
  `TauCeti.Real.hasDerivAt_jacobiAm_modulus_legendreK`,
  `TauCeti.Real.hasDerivAt_jacobiAm_legendreK_comp`,
  `TauCeti.Real.deriv_jacobiAm_modulus_legendreK_neg`: zero-modulus and quarter-period
  witnesses.

## References

* NIST *Digital Library of Mathematical Functions*, §22.16, <https://dlmf.nist.gov/22.16>.
-/

@[expose] public section

namespace TauCeti.Real

open _root_.Real Filter intervalIntegral MeasureTheory Set
open scoped Topology

/-! ### Modulus-derivative integral of `legendreF` -/

/-- The partial derivative `∂F/∂k(φ, k)` of Legendre's incomplete elliptic integral of the first
kind with respect to the modulus `k`, given by differentiating under the integral sign:
`∫ θ in (0 : ℝ)..φ, k * sin θ ^ 2 * (1 - k ^ 2 * sin θ ^ 2) ^ (-3 / 2 : ℝ)`.
For `k ^ 2 < 1`, this agrees with `hasDerivAt_legendreF_modulus` everywhere (including `k = 0`)
and is jointly continuous in `(φ, k)` without any removable singularity. -/
noncomputable def legendreFModulusDeriv (φ k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, k * sin θ ^ 2 * (1 - k ^ 2 * sin θ ^ 2) ^ (-3 / 2 : ℝ)

/-- Unfolding identity for `TauCeti.Real.legendreFModulusDeriv`. -/
theorem legendreFModulusDeriv_def (φ k : ℝ) :
    legendreFModulusDeriv φ k =
      ∫ θ in (0 : ℝ)..φ, k * sin θ ^ 2 * (1 - k ^ 2 * sin θ ^ 2) ^ (-3 / 2 : ℝ) :=
  rfl

/-- Evaluation formula for `TauCeti.Real.legendreFModulusDeriv`. -/
theorem legendreFModulusDeriv_apply (φ k : ℝ) :
    legendreFModulusDeriv φ k =
      ∫ θ in (0 : ℝ)..φ, k * sin θ ^ 2 * (1 - k ^ 2 * sin θ ^ 2) ^ (-3 / 2 : ℝ) :=
  rfl

@[simp]
theorem legendreFModulusDeriv_zero (k : ℝ) : legendreFModulusDeriv 0 k = 0 := by
  simp [legendreFModulusDeriv_def]

@[simp]
theorem legendreFModulusDeriv_zero_modulus (φ : ℝ) : legendreFModulusDeriv φ 0 = 0 := by
  simp [legendreFModulusDeriv_def]

@[simp]
theorem legendreFModulusDeriv_neg_modulus (φ k : ℝ) :
    legendreFModulusDeriv φ (-k) = -legendreFModulusDeriv φ k := by
  simp only [legendreFModulusDeriv_def, neg_sq, neg_mul, intervalIntegral.integral_neg]

/-- For `k ^ 2 < 1`, the partial derivative of `legendreF φ` in the modulus `k` equals
`legendreFModulusDeriv φ k`. -/
theorem hasDerivAt_legendreF_modulus_integral (φ : ℝ) {k : ℝ} (hk : k ^ 2 < 1) :
    HasDerivAt (legendreF φ) (legendreFModulusDeriv φ k) k := by
  have h := hasDerivAt_integral_one_sub_sq_mul_sin_sq_rpow hk (-1 / 2) 0 φ
  rw [← funext (legendreF_def φ)] at h
  refine h.congr_deriv ?_
  rw [legendreFModulusDeriv_def]
  refine integral_congr fun θ _ ↦ ?_
  rw [show (-1 / 2 - 1 : ℝ) = -3 / 2 by norm_num]
  ring

/-- For `k ^ 2 < 1` (including `k = 0`), `legendreFModulusDeriv φ k` equals the closed DLMF §19.4
expression from `hasDerivAt_legendreF_modulus`. -/
theorem legendreFModulusDeriv_eq_dlmf (φ : ℝ) {k : ℝ} (hk : k ^ 2 < 1) :
    legendreFModulusDeriv φ k =
      (legendreE φ k - (1 - k ^ 2) * legendreF φ k) / (k * (1 - k ^ 2)) -
        k * sin φ * cos φ / ((1 - k ^ 2) * √(1 - k ^ 2 * sin φ ^ 2)) :=
  (hasDerivAt_legendreF_modulus_integral φ hk).unique (hasDerivAt_legendreF_modulus φ hk)

/-- Joint continuity of `(φ, k) ↦ legendreFModulusDeriv φ k` on the open nonsingular strip
`{p : ℝ × ℝ | p.2 ^ 2 < 1}`. -/
theorem continuousOn_legendreFModulusDeriv :
    ContinuousOn (fun p : ℝ × ℝ ↦ legendreFModulusDeriv p.1 p.2)
      {p : ℝ × ℝ | p.2 ^ 2 < 1} := by
  rintro ⟨φ₀, k₀⟩ hk₀
  change k₀ ^ 2 < 1 at hk₀
  have hk₀_abs : |k₀| < 1 := (sq_lt_one_iff_abs_lt_one k₀).mp hk₀
  let r : ℝ := (1 + |k₀|) / 2
  have hkr : |k₀| < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 < r := (abs_nonneg k₀).trans_lt hkr
  let c : ℝ → ℝ := fun k ↦ max (-r) (min r k)
  have hc_cont : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hc_sq : ∀ k : ℝ, c k ^ 2 < 1 := fun k ↦ by
    refine (sq_lt_one_iff_abs_lt_one (c k)).mpr ((abs_le.mpr ⟨?_, ?_⟩).trans_lt hr1)
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  let g : ℝ → ℝ → ℝ := fun k θ ↦
    c k * sin θ ^ 2 * (1 - c k ^ 2 * sin θ ^ 2) ^ (-3 / 2 : ℝ)
  have hg_cont : Continuous g.uncurry := by
    have hbase : Continuous fun q : ℝ × ℝ ↦ 1 - c q.1 ^ 2 * sin q.2 ^ 2 :=
      continuous_const.sub (((hc_cont.comp continuous_fst).pow 2).mul
        ((continuous_sin.comp continuous_snd).pow 2))
    have hrpow : Continuous fun q : ℝ × ℝ ↦
        (1 - c q.1 ^ 2 * sin q.2 ^ 2) ^ (-3 / 2 : ℝ) :=
      hbase.rpow_const fun q ↦ Or.inl (one_sub_mul_sin_sq_pos (hc_sq q.1) q.2).ne'
    exact ((hc_cont.comp continuous_fst).mul
      ((continuous_sin.comp continuous_snd).pow 2)).mul hrpow
  have hprim : Continuous fun p : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..p.1, g p.2 θ :=
    (continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0) hg_cont).comp
      continuous_swap
  have hU : {p : ℝ × ℝ | |p.2| < r} ∈ 𝓝 (φ₀, k₀) :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hkr
  have heq : (fun p : ℝ × ℝ ↦ legendreFModulusDeriv p.1 p.2) =ᶠ[𝓝 (φ₀, k₀)]
      (fun p : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..p.1, g p.2 θ) := by
    refine Filter.mem_of_superset hU fun ⟨φ, k⟩ hk_mem ↦ ?_
    change |k| < r at hk_mem
    have hk_bounds := abs_lt.mp hk_mem
    have hck : c k = k := by
      dsimp [c]
      rw [min_eq_right hk_bounds.2.le, max_eq_right hk_bounds.1.le]
    simp [legendreFModulusDeriv_def, g, hck]
  exact (hprim.continuousAt.congr heq.symm).continuousWithinAt

/-! ### Strict Fréchet differentiability of `legendreF` -/

private lemma exists_legendreFModulusDeriv_eq_slope {φ k₁ k₂ : ℝ}
    (hk₁ : k₁ ^ 2 < 1) (hk₂ : k₂ ^ 2 < 1) (hne : k₁ ≠ k₂) :
    ∃ m ∈ uIoo k₁ k₂,
      legendreF φ k₁ - legendreF φ k₂ = legendreFModulusDeriv φ m * (k₁ - k₂) := by
  have hm_sq : ∀ {a b m : ℝ}, a ^ 2 < 1 → b ^ 2 < 1 → m ∈ Icc a b → m ^ 2 < 1 := by
    intro a b m ha hb hm
    rw [sq_lt_one_iff_abs_lt_one] at ha hb ⊢
    rw [abs_lt] at ha hb ⊢
    exact ⟨ha.1.trans_le hm.1, hm.2.trans_lt hb.2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn (legendreF φ) (Icc k₁ k₂) := fun m hm ↦
      (hasDerivAt_legendreF_modulus_integral φ (hm_sq hk₁ hk₂ hm)).continuousAt.continuousWithinAt
    have hderiv : ∀ m ∈ Ioo k₁ k₂, HasDerivAt (legendreF φ) (legendreFModulusDeriv φ m) m :=
      fun m hm ↦ hasDerivAt_legendreF_modulus_integral φ (hm_sq hk₁ hk₂ (Ioo_subset_Icc_self hm))
    obtain ⟨m, hm, hslope⟩ :=
      exists_hasDerivAt_eq_slope (legendreF φ) (legendreFModulusDeriv φ) hlt hcont hderiv
    refine ⟨m, by rwa [uIoo_of_lt hlt], ?_⟩
    have hne' : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [hslope]
    field_simp [hne']
    ring
  · have hcont : ContinuousOn (legendreF φ) (Icc k₂ k₁) := fun m hm ↦
      (hasDerivAt_legendreF_modulus_integral φ (hm_sq hk₂ hk₁ hm)).continuousAt.continuousWithinAt
    have hderiv : ∀ m ∈ Ioo k₂ k₁, HasDerivAt (legendreF φ) (legendreFModulusDeriv φ m) m :=
      fun m hm ↦ hasDerivAt_legendreF_modulus_integral φ (hm_sq hk₂ hk₁ (Ioo_subset_Icc_self hm))
    obtain ⟨m, hm, hslope⟩ :=
      exists_hasDerivAt_eq_slope (legendreF φ) (legendreFModulusDeriv φ) hgt hcont hderiv
    refine ⟨m, by rw [uIoo_comm, uIoo_of_lt hgt]; exact hm, ?_⟩
    have hne' : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hgt.ne'
    rw [hslope]
    field_simp [hne']

/-- For every `(φ₀, k₀)` with `k₀ ^ 2 < 1`, the map `fun p : ℝ × ℝ ↦ legendreF p.1 p.2` is
strictly Fréchet differentiable at `(φ₀, k₀)` with derivative
`((1 - k₀ ^ 2 * sin φ₀ ^ 2) ^ (-1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (legendreFModulusDeriv φ₀ k₀) • ContinuousLinearMap.snd ℝ ℝ ℝ`. -/
theorem hasStrictFDerivAt_legendreF_prod (φ₀ : ℝ) {k₀ : ℝ} (hk₀ : k₀ ^ 2 < 1) :
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ legendreF p.1 p.2)
      (((1 - k₀ ^ 2 * sin φ₀ ^ 2) ^ (-1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (legendreFModulusDeriv φ₀ k₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (φ₀, k₀) := by
  let A : ℝ := (1 - k₀ ^ 2 * sin φ₀ ^ 2) ^ (-1 / 2 : ℝ)
  let B : ℝ := legendreFModulusDeriv φ₀ k₀
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont_int : ContinuousAt (fun p : ℝ × ℝ ↦ (1 - p.2 ^ 2 * sin p.1 ^ 2) ^ (-1 / 2 : ℝ))
      (φ₀, k₀) :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (one_sub_mul_sin_sq_pos hk₀ φ₀).ne')
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.continuousAt_iff.mp hcont_int (c / 2) (half_pos hc)
  have hcont_mod : ContinuousAt (fun p : ℝ × ℝ ↦ legendreFModulusDeriv p.1 p.2) (φ₀, k₀) :=
    continuousOn_legendreFModulusDeriv.continuousAt
      ((isOpen_lt (continuous_snd.pow 2) continuous_const).mem_nhds hk₀)
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.continuousAt_iff.mp hcont_mod (c / 2) (half_pos hc)
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_pow 2) continuous_const) k₀ hk₀
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (φ₀, k₀) hδ)
    (Metric.ball_mem_nhds (φ₀, k₀) hδ)]
  rintro ⟨⟨φ₁, k₁⟩, ⟨φ₂, k₂⟩⟩ ⟨hq₁, hq₂⟩
  dsimp only at hq₁ hq₂ ⊢
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq₁ hq₂
  obtain ⟨hφ₁, hk₁d⟩ := hq₁
  obtain ⟨hφ₂, hk₂d⟩ := hq₂
  have hk₁ : k₁ ^ 2 < 1 := hball₃ (hk₁d.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hk₂ : k₂ ^ 2 < 1 := hball₃ (hk₂d.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hmem_uIcc : ∀ {x a b x₀ r : ℝ}, dist a x₀ < r → dist b x₀ < r → x ∈ uIcc a b →
      dist x x₀ < r := by
    intro x a b x₀ r ha hb hx
    rw [Set.mem_uIcc] at hx
    rw [Real.dist_eq, abs_lt] at ha hb ⊢
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have hpart₁ : ‖legendreF φ₁ k₁ - legendreF φ₂ k₁ - A * (φ₁ - φ₂)‖ ≤
      (c / 2) * ‖(φ₁, k₁) - (φ₂, k₂)‖ := by
    have hsplit : legendreF φ₁ k₁ - legendreF φ₂ k₁ - A * (φ₁ - φ₂) =
        ∫ θ in φ₂..φ₁, ((1 - k₁ ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) - A) := by
      have hint₁ := intervalIntegrable_legendreF_integrand hk₁ 0 φ₁
      have hint₂ := intervalIntegrable_legendreF_integrand hk₁ 0 φ₂
      have hint_sub := intervalIntegrable_legendreF_integrand hk₁ φ₂ φ₁
      have hconst : A * (φ₁ - φ₂) = ∫ _ in φ₂..φ₁, A := by simp [smul_eq_mul, mul_comm]
      rw [legendreF_def, legendreF_def, integral_interval_sub_left hint₁ hint₂, hconst,
        ← integral_sub hint_sub intervalIntegrable_const]
    rw [hsplit]
    have hbound : ∀ θ ∈ uIoc φ₂ φ₁,
        ‖(1 - k₁ ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) - A‖ ≤ c / 2 := by
      intro θ hθ
      have hθd : dist θ φ₀ < δ := hmem_uIcc hφ₂ hφ₁ (uIoc_subset_uIcc hθ)
      have hdist : dist (θ, k₁) (φ₀, k₀) < δ₁ :=
        max_lt (hθd.trans_le (min_le_left _ _)) (hk₁d.trans_le (min_le_left _ _))
      exact (hball₁ hdist).le
    calc ‖∫ θ in φ₂..φ₁, ((1 - k₁ ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) - A)‖
        ≤ (c / 2) * |φ₁ - φ₂| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ ≤ (c / 2) * ‖(φ₁, k₁) - (φ₂, k₂)‖ := by
          gcongr
          simp [Real.norm_eq_abs]
  have hpart₂ : ‖legendreF φ₂ k₁ - legendreF φ₂ k₂ - B * (k₁ - k₂)‖ ≤
      (c / 2) * ‖(φ₁, k₁) - (φ₂, k₂)‖ := by
    by_cases hkeq : k₁ = k₂
    · subst hkeq
      simp only [sub_self, mul_zero, norm_zero]
      positivity
    · obtain ⟨m, hm, hm_eq⟩ := exists_legendreFModulusDeriv_eq_slope hk₁ hk₂ hkeq
      have hmd : dist m k₀ < δ := hmem_uIcc hk₁d hk₂d ⟨hm.1.le, hm.2.le⟩
      have hdist : dist (φ₂, m) (φ₀, k₀) < δ₂ :=
        max_lt (hφ₂.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          (hmd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hm_bound : |legendreFModulusDeriv φ₂ m - B| ≤ c / 2 := (hball₂ hdist).le
      have hdiff : legendreFModulusDeriv φ₂ m * (k₁ - k₂) - B * (k₁ - k₂) =
          (legendreFModulusDeriv φ₂ m - B) * (k₁ - k₂) := by ring
      rw [hm_eq, hdiff, norm_mul, Real.norm_eq_abs]
      refine mul_le_mul hm_bound ?_ (norm_nonneg _) (half_pos hc).le
      simp
  have hL : L ((φ₁, k₁) - (φ₂, k₂)) = A * (φ₁ - φ₂) + B * (k₁ - k₂) := by
    simp [L, smul_eq_mul]
  have hdecomp : legendreF φ₁ k₁ - legendreF φ₂ k₂ - (A * (φ₁ - φ₂) + B * (k₁ - k₂)) =
      (legendreF φ₁ k₁ - legendreF φ₂ k₁ - A * (φ₁ - φ₂)) +
        (legendreF φ₂ k₁ - legendreF φ₂ k₂ - B * (k₁ - k₂)) := by ring
  rw [hL, hdecomp]
  calc ‖(legendreF φ₁ k₁ - legendreF φ₂ k₁ - A * (φ₁ - φ₂)) +
        (legendreF φ₂ k₁ - legendreF φ₂ k₂ - B * (k₁ - k₂))‖
      ≤ ‖legendreF φ₁ k₁ - legendreF φ₂ k₁ - A * (φ₁ - φ₂)‖ +
          ‖legendreF φ₂ k₁ - legendreF φ₂ k₂ - B * (k₁ - k₂)‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖(φ₁, k₁) - (φ₂, k₂)‖ + (c / 2) * ‖(φ₁, k₁) - (φ₂, k₂)‖ :=
        add_le_add hpart₁ hpart₂
    _ = c * ‖(φ₁, k₁) - (φ₂, k₂)‖ := by ring

/-! ### Strict Fréchet differentiability and joint continuity of `jacobiAm`, `sn`, `cn`, `dn` -/

/-- For every `(u, k)` with `k ^ 2 < 1`, `fun p : ℝ × ℝ ↦ jacobiAm p.2 p.1` is strictly Fréchet
differentiable at `(u, k)` with derivative
`jacobiDn k u • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (-jacobiDn k u * legendreFModulusDeriv (jacobiAm k u) k) • ContinuousLinearMap.snd ℝ ℝ ℝ`. -/
theorem hasStrictFDerivAt_jacobiAm_prod {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ jacobiAm p.2 p.1)
      ((jacobiDn k u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-jacobiDn k u * legendreFModulusDeriv (jacobiAm k u) k) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (u, k) := by
  let φ : ℝ := jacobiAm k u
  let d : ℝ := jacobiDn k u
  let b : ℝ := legendreFModulusDeriv φ k
  have hd : 0 < d := jacobiDn_pos hk u
  let E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (d⁻¹ * v.1 + b * v.2, v.2)
      invFun := fun w ↦ (d * w.1 - d * b * w.2, w.2)
      map_add' := fun v₁ v₂ ↦ by
        ext
        · simp only [Prod.fst_add, Prod.snd_add]
          ring
        · rfl
      map_smul' := fun r v ↦ by
        ext
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring
        · rfl
      left_inv := fun v ↦ by
        ext
        · dsimp only
          field_simp [hd.ne']
          ring
        · rfl
      right_inv := fun w ↦ by
        ext
        · dsimp only
          field_simp [hd.ne']
          ring
        · rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (legendreF p.1 p.2, p.2)
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (jacobiAm p.2 p.1, p.2)
  have hΦ_raw := (hasStrictFDerivAt_legendreF_prod φ hk).prodMk hasStrictFDerivAt_snd
  have hE_eq : (((1 - k ^ 2 * sin φ ^ 2) ^ (-1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    ext
    · simp [E, φ, d, ← jacobiSn_def, ← inv_sqrt_eq_rpow, ← jacobiDn_def, smul_eq_mul]
    · simp [E]
  have hΦ : HasStrictFDerivAt Φ (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (φ, k) :=
    hΦ_raw.congr_fderiv hE_eq
  have hleft : ∀ᶠ p in 𝓝 (φ, k), Ψ (Φ p) = p := by
    have hU : {p : ℝ × ℝ | p.2 ^ 2 < 1} ∈ 𝓝 (φ, k) :=
      (isOpen_lt (continuous_snd.pow 2) continuous_const).mem_nhds hk
    refine Filter.mem_of_superset hU fun p hp ↦ ?_
    simp [Ψ, Φ, jacobiAm_legendreF hp]
  have hΨ := hΦ.to_local_left_inverse hleft
  have hΦ_val : Φ (φ, k) = (u, k) := by
    simp [Φ, φ, legendreF_jacobiAm hk u]
  rw [hΦ_val] at hΨ
  refine hΨ.fst.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change (E.symm v).1 = d * v.1 + (-d * b) * v.2
  change d * v.1 - d * b * v.2 = d * v.1 + (-d * b) * v.2
  ring

/-- Fréchet differentiability of `fun p : ℝ × ℝ ↦ jacobiAm p.2 p.1` at `(u, k)` for `k ^ 2 < 1`. -/
theorem hasFDerivAt_jacobiAm_prod {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ jacobiAm p.2 p.1)
      ((jacobiDn k u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-jacobiDn k u * legendreFModulusDeriv (jacobiAm k u) k) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (u, k) :=
  (hasStrictFDerivAt_jacobiAm_prod hk u).hasFDerivAt

/-- Joint continuity of `fun p : ℝ × ℝ ↦ jacobiAm p.2 p.1` on `{p : ℝ × ℝ | p.2 ^ 2 < 1}`. -/
theorem continuousOn_jacobiAm_prod :
    ContinuousOn (fun p : ℝ × ℝ ↦ jacobiAm p.2 p.1) {p : ℝ × ℝ | p.2 ^ 2 < 1} := by
  rintro ⟨u, k⟩ hk
  exact (hasStrictFDerivAt_jacobiAm_prod hk u).continuousAt.continuousWithinAt

/-- Joint continuity of `fun p : ℝ × ℝ ↦ jacobiSn p.2 p.1` on `{p : ℝ × ℝ | p.2 ^ 2 < 1}`. -/
theorem continuousOn_jacobiSn_prod :
    ContinuousOn (fun p : ℝ × ℝ ↦ jacobiSn p.2 p.1) {p : ℝ × ℝ | p.2 ^ 2 < 1} := by
  have hfun : (fun p : ℝ × ℝ ↦ jacobiSn p.2 p.1) = fun p ↦ sin (jacobiAm p.2 p.1) :=
    funext fun p ↦ jacobiSn_def p.2 p.1
  rw [hfun]
  exact continuous_sin.comp_continuousOn continuousOn_jacobiAm_prod

/-- Joint continuity of `fun p : ℝ × ℝ ↦ jacobiCn p.2 p.1` on `{p : ℝ × ℝ | p.2 ^ 2 < 1}`. -/
theorem continuousOn_jacobiCn_prod :
    ContinuousOn (fun p : ℝ × ℝ ↦ jacobiCn p.2 p.1) {p : ℝ × ℝ | p.2 ^ 2 < 1} := by
  have hfun : (fun p : ℝ × ℝ ↦ jacobiCn p.2 p.1) = fun p ↦ cos (jacobiAm p.2 p.1) :=
    funext fun p ↦ jacobiCn_def p.2 p.1
  rw [hfun]
  exact continuous_cos.comp_continuousOn continuousOn_jacobiAm_prod

/-- Joint continuity of `fun p : ℝ × ℝ ↦ jacobiDn p.2 p.1` on `{p : ℝ × ℝ | p.2 ^ 2 < 1}`. -/
theorem continuousOn_jacobiDn_prod :
    ContinuousOn (fun p : ℝ × ℝ ↦ jacobiDn p.2 p.1) {p : ℝ × ℝ | p.2 ^ 2 < 1} := by
  have hfun : (fun p : ℝ × ℝ ↦ jacobiDn p.2 p.1) =
      fun p ↦ √(1 - p.2 ^ 2 * jacobiSn p.2 p.1 ^ 2) :=
    funext fun p ↦ jacobiDn_def p.2 p.1
  rw [hfun]
  exact (continuousOn_const.sub ((continuous_snd.continuousOn.pow 2).mul
    (continuousOn_jacobiSn_prod.pow 2))).sqrt

/-! ### Modulus derivatives and parameterized chain-rule derivatives -/

private lemma neg_jacobiDn_mul_legendreFModulusDeriv_eq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    -jacobiDn k u * legendreFModulusDeriv (jacobiAm k u) k =
      -jacobiDn k u * (legendreE (jacobiAm k u) k - (1 - k ^ 2) * u) / (k * (1 - k ^ 2)) +
        k * jacobiSn k u * jacobiCn k u / (1 - k ^ 2) := by
  rw [legendreFModulusDeriv_eq_dlmf (jacobiAm k u) hk, legendreF_jacobiAm hk u,
    ← jacobiSn_def, ← jacobiCn_def, ← jacobiDn_def]
  rcases eq_or_ne k 0 with rfl | hk₀
  · simp
  · have h1k : 1 - k ^ 2 ≠ 0 := (sub_pos.mpr hk).ne'
    have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
    field_simp [hk₀, h1k, hd]
    ring

/-- Integral form of the modulus derivative of `jacobiAm` at fixed argument `u` for `k ^ 2 < 1`. -/
theorem hasDerivAt_jacobiAm_modulus_integral {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (fun m ↦ jacobiAm m u)
      (-jacobiDn k u * legendreFModulusDeriv (jacobiAm k u) k) k := by
  have hp : HasDerivAt (fun m : ℝ ↦ (u, m)) (0, 1) k :=
    (hasDerivAt_const k u).prodMk (hasDerivAt_id k)
  refine ((hasFDerivAt_jacobiAm_prod hk u).comp_hasDerivAt k hp).congr_deriv ?_
  simp [smul_eq_mul]

/-- **Modulus derivative of the Jacobi amplitude** (DLMF §22.16): for `k ^ 2 < 1` and fixed `u`,
`∂am(u, k)/∂k = -dn (E(am(u, k), k) - (1 - k²) u) / (k (1 - k²)) + k sn cn / (1 - k²)`.
At `k = 0` both sides vanish under `x / 0 = 0`. -/
theorem hasDerivAt_jacobiAm_modulus {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (fun m ↦ jacobiAm m u)
      (-jacobiDn k u * (legendreE (jacobiAm k u) k - (1 - k ^ 2) * u) / (k * (1 - k ^ 2)) +
        k * jacobiSn k u * jacobiCn k u / (1 - k ^ 2)) k :=
  (hasDerivAt_jacobiAm_modulus_integral hk u).congr_deriv
    (neg_jacobiDn_mul_legendreFModulusDeriv_eq hk u)

/-- Parameterized chain-rule derivative of `t ↦ jacobiAm (k t) (u t)` along differentiable curves
`u, k : ℝ → ℝ` with `k ξ ^ 2 < 1`. -/
theorem hasDerivAt_jacobiAm_comp {u k : ℝ → ℝ} {u' k' ξ : ℝ}
    (hu : HasDerivAt u u' ξ) (hk : HasDerivAt k k' ξ) (hkξ : k ξ ^ 2 < 1) :
    HasDerivAt (fun t ↦ jacobiAm (k t) (u t))
      (jacobiDn (k ξ) (u ξ) * u' +
        (-jacobiDn (k ξ) (u ξ) *
            (legendreE (jacobiAm (k ξ) (u ξ)) (k ξ) - (1 - k ξ ^ 2) * u ξ) /
            (k ξ * (1 - k ξ ^ 2)) +
          k ξ * jacobiSn (k ξ) (u ξ) * jacobiCn (k ξ) (u ξ) / (1 - k ξ ^ 2)) * k')
      ξ := by
  refine ((hasFDerivAt_jacobiAm_prod hkξ (u ξ)).comp_hasDerivAt ξ
    (HasDerivAt.prodMk hu hk)).congr_deriv ?_
  simp [smul_eq_mul, neg_jacobiDn_mul_legendreFModulusDeriv_eq hkξ (u ξ)]

/-- Parameterized chain-rule derivative of `t ↦ jacobiSn (k t) (u t)` along differentiable curves
`u, k : ℝ → ℝ` with `k ξ ^ 2 < 1`. -/
theorem hasDerivAt_jacobiSn_comp {u k : ℝ → ℝ} {u' k' ξ : ℝ}
    (hu : HasDerivAt u u' ξ) (hk : HasDerivAt k k' ξ) (hkξ : k ξ ^ 2 < 1) :
    HasDerivAt (fun t ↦ jacobiSn (k t) (u t))
      (jacobiCn (k ξ) (u ξ) * jacobiDn (k ξ) (u ξ) * u' +
        (-jacobiCn (k ξ) (u ξ) * jacobiDn (k ξ) (u ξ) *
            (legendreE (jacobiAm (k ξ) (u ξ)) (k ξ) - (1 - k ξ ^ 2) * u ξ) /
            (k ξ * (1 - k ξ ^ 2)) +
          k ξ * jacobiSn (k ξ) (u ξ) * jacobiCn (k ξ) (u ξ) ^ 2 / (1 - k ξ ^ 2)) * k')
      ξ := by
  have hfun : (fun t ↦ jacobiSn (k t) (u t)) = fun t ↦ sin (jacobiAm (k t) (u t)) :=
    funext fun t ↦ jacobiSn_def (k t) (u t)
  rw [hfun]
  refine ((hasDerivAt_jacobiAm_comp hu hk hkξ).sin).congr_deriv ?_
  simp only [← jacobiCn_def]
  ring

/-- Parameterized chain-rule derivative of `t ↦ jacobiCn (k t) (u t)` along differentiable curves
`u, k : ℝ → ℝ` with `k ξ ^ 2 < 1`. -/
theorem hasDerivAt_jacobiCn_comp {u k : ℝ → ℝ} {u' k' ξ : ℝ}
    (hu : HasDerivAt u u' ξ) (hk : HasDerivAt k k' ξ) (hkξ : k ξ ^ 2 < 1) :
    HasDerivAt (fun t ↦ jacobiCn (k t) (u t))
      (-jacobiSn (k ξ) (u ξ) * jacobiDn (k ξ) (u ξ) * u' +
        (jacobiSn (k ξ) (u ξ) * jacobiDn (k ξ) (u ξ) *
            (legendreE (jacobiAm (k ξ) (u ξ)) (k ξ) - (1 - k ξ ^ 2) * u ξ) /
            (k ξ * (1 - k ξ ^ 2)) -
          k ξ * jacobiSn (k ξ) (u ξ) ^ 2 * jacobiCn (k ξ) (u ξ) / (1 - k ξ ^ 2)) * k')
      ξ := by
  have hfun : (fun t ↦ jacobiCn (k t) (u t)) = fun t ↦ cos (jacobiAm (k t) (u t)) :=
    funext fun t ↦ jacobiCn_def (k t) (u t)
  rw [hfun]
  refine ((hasDerivAt_jacobiAm_comp hu hk hkξ).cos).congr_deriv ?_
  simp only [← jacobiSn_def]
  ring

/-- Parameterized chain-rule derivative of `t ↦ jacobiDn (k t) (u t)` along differentiable curves
`u, k : ℝ → ℝ` with `k ξ ^ 2 < 1`. -/
theorem hasDerivAt_jacobiDn_comp {u k : ℝ → ℝ} {u' k' ξ : ℝ}
    (hu : HasDerivAt u u' ξ) (hk : HasDerivAt k k' ξ) (hkξ : k ξ ^ 2 < 1) :
    HasDerivAt (fun t ↦ jacobiDn (k t) (u t))
      (-k ξ ^ 2 * jacobiSn (k ξ) (u ξ) * jacobiCn (k ξ) (u ξ) * u' +
        (k ξ * jacobiSn (k ξ) (u ξ) *
            (jacobiCn (k ξ) (u ξ) *
                (legendreE (jacobiAm (k ξ) (u ξ)) (k ξ) - (1 - k ξ ^ 2) * u ξ) -
              jacobiSn (k ξ) (u ξ) * jacobiDn (k ξ) (u ξ)) /
            (1 - k ξ ^ 2)) * k')
      ξ := by
  have hfun : (fun t ↦ jacobiDn (k t) (u t)) =
      fun t ↦ √(1 - k t ^ 2 * jacobiSn (k t) (u t) ^ 2) :=
    funext fun t ↦ jacobiDn_def (k t) (u t)
  rw [hfun]
  have hsn := hasDerivAt_jacobiSn_comp hu hk hkξ
  have hrad := (((hk.fun_pow 2).fun_mul (hsn.fun_pow 2)).const_sub 1).sqrt
    (one_sub_sq_mul_jacobiSn_sq_pos hkξ (u ξ)).ne'
  refine hrad.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, ← jacobiDn_def]
  by_cases hk0 : k ξ = 0
  · simp [hk0]
  · have h1k : 1 - k ξ ^ 2 ≠ 0 := (sub_pos.mpr hkξ).ne'
    have hd : jacobiDn (k ξ) (u ξ) ≠ 0 := (jacobiDn_pos hkξ (u ξ)).ne'
    have hc2 : jacobiCn (k ξ) (u ξ) ^ 2 = 1 - jacobiSn (k ξ) (u ξ) ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq (k ξ) (u ξ)]
    have hdn2 : jacobiDn (k ξ) (u ξ) ^ 2 = 1 - k ξ ^ 2 * jacobiSn (k ξ) (u ξ) ^ 2 :=
      jacobiDn_sq hkξ.le (u ξ)
    field_simp [hk0, h1k, hd]
    ring_nf
    rw [hc2, hdn2]
    ring

/-- **Modulus derivative of `sn`** (DLMF §22.16): for `k ^ 2 < 1` and fixed `u`,
`∂sn(u, k)/∂k = -cn dn (E(am(u, k), k) - (1 - k²) u) / (k (1 - k²)) + k sn cn² / (1 - k²)`. -/
theorem hasDerivAt_jacobiSn_modulus {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (fun m ↦ jacobiSn m u)
      (-jacobiCn k u * jacobiDn k u *
          (legendreE (jacobiAm k u) k - (1 - k ^ 2) * u) / (k * (1 - k ^ 2)) +
        k * jacobiSn k u * jacobiCn k u ^ 2 / (1 - k ^ 2)) k := by
  simpa using hasDerivAt_jacobiSn_comp (hasDerivAt_const k u) (hasDerivAt_id k) hk

/-- **Modulus derivative of `cn`** (DLMF §22.16): for `k ^ 2 < 1` and fixed `u`,
`∂cn(u, k)/∂k = sn dn (E(am(u, k), k) - (1 - k²) u) / (k (1 - k²)) - k sn² cn / (1 - k²)`. -/
theorem hasDerivAt_jacobiCn_modulus {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (fun m ↦ jacobiCn m u)
      (jacobiSn k u * jacobiDn k u *
          (legendreE (jacobiAm k u) k - (1 - k ^ 2) * u) / (k * (1 - k ^ 2)) -
        k * jacobiSn k u ^ 2 * jacobiCn k u / (1 - k ^ 2)) k := by
  simpa using hasDerivAt_jacobiCn_comp (hasDerivAt_const k u) (hasDerivAt_id k) hk

/-- **Modulus derivative of `dn`** (DLMF §22.16): for `k ^ 2 < 1` and fixed `u`,
`∂dn(u, k)/∂k = k sn (cn (E(am(u, k), k) - (1 - k²) u) - sn dn) / (1 - k²)`. -/
theorem hasDerivAt_jacobiDn_modulus {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (fun m ↦ jacobiDn m u)
      (k * jacobiSn k u *
        (jacobiCn k u * (legendreE (jacobiAm k u) k - (1 - k ^ 2) * u) -
          jacobiSn k u * jacobiDn k u) / (1 - k ^ 2)) k := by
  simpa using hasDerivAt_jacobiDn_comp (hasDerivAt_const k u) (hasDerivAt_id k) hk

/-! ### Nontrivial witnesses at zero and positive moduli -/

/-- At `k = 0`, the modulus derivative of `jacobiAm` vanishes for every `u : ℝ`. -/
theorem hasDerivAt_jacobiAm_modulus_zero (u : ℝ) :
    HasDerivAt (fun m ↦ jacobiAm m u) 0 0 := by
  simpa using hasDerivAt_jacobiAm_modulus (k := 0) (by norm_num) u

/-- At `k = 0`, the modulus derivative of `jacobiSn` vanishes for every `u : ℝ`. -/
theorem hasDerivAt_jacobiSn_modulus_zero (u : ℝ) :
    HasDerivAt (fun m ↦ jacobiSn m u) 0 0 := by
  simpa using hasDerivAt_jacobiSn_modulus (k := 0) (by norm_num) u

/-- At `k = 0`, the modulus derivative of `jacobiCn` vanishes for every `u : ℝ`. -/
theorem hasDerivAt_jacobiCn_modulus_zero (u : ℝ) :
    HasDerivAt (fun m ↦ jacobiCn m u) 0 0 := by
  simpa using hasDerivAt_jacobiCn_modulus (k := 0) (by norm_num) u

/-- At `k = 0`, the modulus derivative of `jacobiDn` vanishes for every `u : ℝ`. -/
theorem hasDerivAt_jacobiDn_modulus_zero (u : ℝ) :
    HasDerivAt (fun m ↦ jacobiDn m u) 0 0 := by
  simpa using hasDerivAt_jacobiDn_modulus (k := 0) (by norm_num) u

/-- Quarter-period modulus-derivative calculation: for `k ^ 2 < 1`, differentiating
`m ↦ jacobiAm m (legendreK k)` at `m = k` gives
`-(legendreEc k - (1 - k ^ 2) * legendreK k) / (k * √(1 - k ^ 2))`. -/
theorem hasDerivAt_jacobiAm_modulus_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    HasDerivAt (fun m ↦ jacobiAm m (legendreK k))
      (-(legendreEc k - (1 - k ^ 2) * legendreK k) / (k * √(1 - k ^ 2))) k := by
  have h := hasDerivAt_jacobiAm_modulus hk (legendreK k)
  rw [jacobiAm_legendreK hk, ← legendreEc_def, jacobiSn_legendreK hk,
    jacobiCn_legendreK hk, jacobiDn_legendreK hk] at h
  refine h.congr_deriv ?_
  rcases eq_or_ne k 0 with rfl | hk₀
  · simp
  · have hpos : 0 < 1 - k ^ 2 := sub_pos.mpr hk
    have hmul : √(1 - k ^ 2) * √(1 - k ^ 2) = 1 - k ^ 2 := mul_self_sqrt hpos.le
    have hsqrt_ne : √(1 - k ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
    have h1k : 1 - k ^ 2 ≠ 0 := hpos.ne'
    field_simp [hk₀, h1k, hsqrt_ne]
    linear_combination -(legendreEc k - (1 - k ^ 2) * legendreK k) * hmul

/-- Quarter-period consistency check via `hasDerivAt_jacobiAm_comp`: differentiating
`m ↦ jacobiAm m (legendreK m)` along the moving quarter period `legendreK m` cancels `K'(k)`
against `∂am/∂k(K(k), k)` to give derivative `0` for all `k ^ 2 < 1`. -/
theorem hasDerivAt_jacobiAm_legendreK_comp {k : ℝ} (hk : k ^ 2 < 1) :
    HasDerivAt (fun m ↦ jacobiAm m (legendreK m)) 0 k := by
  have h := hasDerivAt_jacobiAm_comp (hasDerivAt_legendreK hk) (hasDerivAt_id k) hk
  simp only [id_eq] at h
  rw [jacobiAm_legendreK hk, ← legendreEc_def, jacobiSn_legendreK hk,
    jacobiCn_legendreK hk, jacobiDn_legendreK hk] at h
  refine h.congr_deriv ?_
  rcases eq_or_ne k 0 with rfl | hk₀
  · simp
  · have hpos : 0 < 1 - k ^ 2 := sub_pos.mpr hk
    have h1k : 1 - k ^ 2 ≠ 0 := hpos.ne'
    field_simp [hk₀, h1k]
    ring

/-- Strict negativity witness at positive modulus: for `0 < k < 1`, the partial derivative
`deriv (fun m ↦ jacobiAm m (legendreK k)) k` is strictly negative. -/
theorem deriv_jacobiAm_modulus_legendreK_neg {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    deriv (fun m ↦ jacobiAm m (legendreK k)) k < 0 := by
  have hk : k ^ 2 < 1 := by nlinarith
  rw [(hasDerivAt_jacobiAm_modulus_legendreK hk).deriv]
  have hpos : 0 < legendreEc k - (1 - k ^ 2) * legendreK k := by
    have hlt : (1 - k ^ 2) * legendreK k < legendreEc k := by
      have hsub : legendreEc k - (1 - k ^ 2) * legendreK k =
          k ^ 2 * ∫ θ in (0 : ℝ)..π / 2, cos θ ^ 2 * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
        rw [legendreEc_def, legendreK_def, legendreE_def, legendreF_def,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (intervalIntegrable_legendreE_integrand k _ _)
            ((intervalIntegrable_legendreF_integrand hk _ _).const_mul _)]
        refine integral_congr fun θ _ ↦ ?_
        have hΔ := one_sub_mul_sin_sq_pos hk θ
        have hhalf : (1 - k ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ) =
            (1 - k ^ 2 * sin θ ^ 2) * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
          rw [← rpow_one_add' hΔ.le (by norm_num)]
          norm_num
        rw [hhalf]
        have hsc := sin_sq_add_cos_sq θ
        linear_combination -k ^ 2 * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) * hsc
      have hint_pos :
          0 < ∫ θ in (0 : ℝ)..π / 2, cos θ ^ 2 * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
        have hcont : ContinuousOn
            (fun θ ↦ cos θ ^ 2 * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ))
            (Set.Icc 0 (π / 2)) :=
          ((continuous_cos.pow 2).mul (continuous_legendreF_integrand hk)).continuousOn
        refine intervalIntegral.integral_pos pi_div_two_pos hcont ?_ ⟨0, left_mem_Icc.mpr
          pi_div_two_pos.le, by simp⟩
        intro θ _
        exact mul_nonneg (sq_nonneg _) (rpow_nonneg (one_sub_mul_sin_sq_pos hk θ).le _)
      have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk₀
      linarith [mul_pos hk2_pos hint_pos]
    linarith
  have hden : 0 < k * √(1 - k ^ 2) := mul_pos hk₀ (sqrt_pos.mpr (sub_pos.mpr hk))
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) hden

end TauCeti.Real
