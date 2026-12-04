module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.BlaschkeGeometry
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.WeightedSpaces

import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.DirectionalCalculus
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ExactBarriers
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.MetricCompleteness
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.PogorelovEstimates
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SimplexNormalization
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Global `C⁰` and Blaschke Metric `C²` A Priori Estimates for the Continuity Path

This file proves the uniform `C⁰` bound and two-sided Blaschke metric `C²` equivalence for smooth
strictly convex solutions along the Cheng–Yau continuity path `t ∈ [0, 1]` on a smooth strictly
convex bounded domain `D : SmoothStrictlyConvexDomain n` (`1 ≤ n`), solving
`(-u x) ^ (n + 2) * (fderiv ℝ (∇ u) x).det = (D.F₀ x) ^ (1 - t)` with `u = 0` on
`frontier D.domain`.

## Main declarations

- `TauCeti.continuousOn_u₀_mul_exp_of_weightedC2Alpha`: any potential `u = D.u₀ * exp ψ` with
  `ψ : WeightedC2Alpha D r₀` is continuous on `closure D.domain` and vanishes on
  `frontier D.domain`.
- `TauCeti.uniform_C0_bound_of_continuityPDE`: uniform `C⁰` ratio bound
  `exp (-C₀) * (-D.u₀) ≤ -u ≤ exp C₀ * (-D.u₀)` along the continuity path.
- `TauCeti.uniform_blaschkeMetric_bounds_of_continuityPDE`: uniform two-sided Blaschke metric
  equivalence `lam₂ * g₀ ≤ (-u)⁻¹ D²u ≤ Lam₂ * g₀` along the continuity path.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace TauCeti

section Helpers

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma u₀_eq {D : SmoothStrictlyConvexDomain n} (x : E) :
    D.u₀ x = -Real.sqrt (-D.ρ x) := rfl

private lemma chartMap_eq {D : SmoothStrictlyConvexDomain n} (x₀ y : E) :
    D.chartMap x₀ y = x₀ + D.chartInvSqrt x₀ y := rfl

/-- Any potential `u(x) = D.u₀(x) * exp(ψ(x))` induced by `ψ : WeightedC2Alpha D r₀` is
continuous on `closure D.domain` and vanishes on `frontier D.domain`. -/
theorem continuousOn_u₀_mul_exp_of_weightedC2Alpha
    {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius} (ψ : WeightedC2Alpha D r₀) :
    ContinuousOn (fun x ↦ D.u₀ x * Real.exp (ψ x)) (closure D.domain) ∧
    ∀ z ∈ frontier D.domain, D.u₀ z * Real.exp (ψ z) = 0 := by
  have hfr : ∀ z ∈ frontier D.domain, D.u₀ z * Real.exp (ψ z) = 0 := fun z hz ↦ by
    have hρ : D.ρ z = 0 := by rwa [D.frontier_domain_eq] at hz
    rw [u₀_eq, hρ, neg_zero, Real.sqrt_zero, neg_zero, zero_mul]
  refine ⟨fun x hx ↦ ?_, hfr⟩
  by_cases hxD : x ∈ D.domain
  · have hu₀_at : ContinuousAt D.u₀ x :=
      D.contDiffOn_u₀.continuousOn.continuousAt (D.isOpen_domain.mem_nhds hxD)
    have hψ_at : ContinuousAt (fun y ↦ Real.exp (ψ y)) x :=
      Real.continuous_exp.continuousAt.comp
        (ψ.contDiffOn.continuousOn.continuousAt (D.isOpen_domain.mem_nhds hxD))
    exact (hu₀_at.mul hψ_at).continuousWithinAt
  · have hx_fr : x ∈ frontier D.domain := ⟨hx, by rwa [D.isOpen_domain.interior_eq]⟩
    have hx_val : D.u₀ x * Real.exp (ψ x) = 0 := hfr x hx_fr
    have hu₀_cont : Continuous D.u₀ :=
      (Real.continuous_sqrt.comp D.smooth.continuous.neg).neg
    have hρx : D.ρ x = 0 := by rwa [D.frontier_domain_eq] at hx_fr
    have hu₀x : D.u₀ x = 0 := by rw [u₀_eq, hρx, neg_zero, Real.sqrt_zero, neg_zero]
    have hlim_up : Tendsto (fun y ↦ (-D.u₀ y) * Real.exp ‖ψ‖) (𝓝 x) (𝓝 0) := by
      have h1 : Tendsto (fun y ↦ (-D.u₀ y) * Real.exp ‖ψ‖) (𝓝 x)
          (𝓝 ((-D.u₀ x) * Real.exp ‖ψ‖)) :=
        (hu₀_cont.neg.continuousAt.mul continuousAt_const).tendsto
      simpa [hu₀x] using h1
    have hsq : Tendsto (fun y ↦ ‖D.u₀ y * Real.exp (ψ y)‖) (𝓝 x) (𝓝 0) := by
      refine squeeze_zero (fun y ↦ norm_nonneg _) (fun y ↦ ?_) hlim_up
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hu₀_nonpos : D.u₀ y ≤ 0 := by
        rw [u₀_eq]; linarith [Real.sqrt_nonneg (-D.ρ y)]
      rw [abs_of_nonpos hu₀_nonpos]
      have hψ_le : ψ y ≤ ‖ψ‖ := (le_abs_self (ψ y)).trans (ψ.abs_apply_le_norm y)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hψ_le) (neg_nonneg.mpr hu₀_nonpos)
    have hcont_at : ContinuousAt (fun y ↦ D.u₀ y * Real.exp (ψ y)) x := by
      rw [ContinuousAt, hx_val]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hsq
    exact hcont_at.continuousWithinAt

/-- Polarization operator-norm bound for a symmetric continuous bilinear form on `ℝⁿ`. -/
private lemma norm_le_of_isSymmetric_bilinear
    {B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ}
    (hSym : ∀ u w : E, B ![u, w] = B ![w, u])
    {M : ℝ} (hM : 0 ≤ M) (hDiag : ∀ v : E, |B ![v, v]| ≤ M * ‖v‖ ^ 2) :
    ‖B‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound hM fun m ↦ ?_
  have hm_eq : m = ![m 0, m 1] := by
    ext i; fin_cases i <;> rfl
  rw [hm_eq, Fin.prod_univ_two, Real.norm_eq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set u := m 0
  set w := m 1
  by_cases hu : u = 0
  · rw [hu]
    have h0 : B ![0, w] = 0 := B.map_coord_zero (0 : Fin 2) rfl
    rw [h0, abs_zero, norm_zero, zero_mul, mul_zero]
  by_cases hw : w = 0
  · rw [hw]
    have h0 : B ![u, 0] = 0 := B.map_coord_zero (1 : Fin 2) rfl
    rw [h0, abs_zero, norm_zero, mul_zero, mul_zero]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u' : E := ‖u‖⁻¹ • u
  let w' : E := ‖w‖⁻¹ • w
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have hw'_norm : ‖w'‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
  have hbilin_add : ∀ a b c : E, B ![a + b, c] = B ![a, c] + B ![b, c] := fun a b c ↦ by
    have h := B.map_update_add ![a, c] 0 a b
    have h1 : Function.update (![a, c] : Fin 2 → E) 0 (a + b) = ![a + b, c] := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update (![a, c] : Fin 2 → E) 0 a = ![a, c] := by
      ext i; fin_cases i <;> rfl
    have h3 : Function.update (![a, c] : Fin 2 → E) 0 b = ![b, c] := by
      ext i; fin_cases i <;> rfl
    rwa [h1, h2, h3] at h
  have hbilin_add_r : ∀ a b c : E, B ![a, b + c] = B ![a, b] + B ![a, c] := fun a b c ↦ by
    rw [hSym a (b + c), hbilin_add, hSym b a, hSym c a]
  have hbilin_smul : ∀ (r : ℝ) (a b : E), B ![r • a, b] = r * B ![a, b] := fun r a b ↦ by
    have h := B.map_update_smul ![a, b] 0 r a
    have h1 : Function.update (![a, b] : Fin 2 → E) 0 (r • a) = ![r • a, b] := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update (![a, b] : Fin 2 → E) 0 a = ![a, b] := by
      ext i; fin_cases i <;> rfl
    simpa [h1, h2] using h
  have hbilin_smul_r : ∀ (r : ℝ) (a b : E), B ![a, r • b] = r * B ![a, b] := fun r a b ↦ by
    rw [hSym a (r • b), hbilin_smul, hSym b a]
  have hpol : ∀ a b : E, B ![a + b, a + b] - B ![a - b, a - b] = 4 * B ![a, b] := fun a b ↦ by
    have hsub : a - b = a + (-1 : ℝ) • b := by rw [neg_one_smul, sub_eq_add_neg]
    have h1 : B ![a + b, a + b] = B ![a, a] + 2 * B ![a, b] + B ![b, b] := by
      rw [hbilin_add, hbilin_add_r, hbilin_add_r, hSym b a]; ring
    have h2 : B ![a - b, a - b] = B ![a, a] - 2 * B ![a, b] + B ![b, b] := by
      rw [hsub, hbilin_add, hbilin_add_r, hbilin_add_r, hbilin_smul_r, hbilin_smul,
        hbilin_smul_r, hbilin_smul, hSym b a]; ring
    linarith
  have hpar : ‖u' + w'‖ ^ 2 + ‖u' - w'‖ ^ 2 = 4 := by
    have h := parallelogram_law_with_norm ℝ u' w'
    rw [hu'_norm, hw'_norm] at h
    linarith
  have hunit : |B ![u', w']| ≤ M := by
    have h4 : 4 * |B ![u', w']| ≤ 4 * M := by
      calc 4 * |B ![u', w']| = |4 * B ![u', w']| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = |B ![u' + w', u' + w'] - B ![u' - w', u' - w']| := by rw [hpol u' w']
        _ ≤ |B ![u' + w', u' + w']| + |B ![u' - w', u' - w']| := abs_sub _ _
        _ ≤ M * ‖u' + w'‖ ^ 2 + M * ‖u' - w'‖ ^ 2 := add_le_add (hDiag _) (hDiag _)
        _ = M * (‖u' + w'‖ ^ 2 + ‖u' - w'‖ ^ 2) := by ring
        _ = 4 * M := by rw [hpar]; ring
    linarith
  have hscale : B ![u, w] = ‖u‖ * ‖w‖ * B ![u', w'] := by
    have hu_eq : u = ‖u‖ • u' := by simp [u', smul_smul, mul_inv_cancel₀ hu_pos.ne']
    have hw_eq : w = ‖w‖ • w' := by simp [w', smul_smul, mul_inv_cancel₀ hw_pos.ne']
    conv_lhs => rw [hu_eq, hw_eq]
    rw [hbilin_smul, hbilin_smul_r]
    ring
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hu_pos.le hw_pos.le)]
  have hmul := mul_le_mul_of_nonneg_left hunit (mul_nonneg hu_pos.le hw_pos.le)
  linarith

/-- First and second directional derivatives of a linear-fractionally reparametrized smooth
function `τ ↦ f (y + (τ / (1 + τ * q)) • w_dir)` at `τ = 0`. -/
private lemma directional_derivs_of_linearFractional {f : E → ℝ} {y w_dir : E} {q : ℝ}
    (hf : ContDiffAt ℝ 2 f y) :
    HasDerivAt (fun τ : ℝ ↦ f (y + (τ / (1 + τ * q)) • w_dir)) (fderiv ℝ f y w_dir) 0 ∧
    HasDerivAt (deriv fun τ : ℝ ↦ f (y + (τ / (1 + τ * q)) • w_dir))
      ((iteratedFDeriv ℝ 2 f y) ![w_dir, w_dir] - 2 * q * fderiv ℝ f y w_dir) 0 := by
  let σ : ℝ → ℝ := fun τ ↦ τ / (1 + τ * q)
  have hden_ne : ∀ᶠ τ in 𝓝 (0 : ℝ), 1 + τ * q ≠ 0 :=
    ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (isOpen_ne.mem_nhds (by norm_num : (1 : ℝ) + 0 * q ≠ 0)))
  have hσ_deriv : ∀ τ : ℝ, 1 + τ * q ≠ 0 →
      HasDerivAt σ ((1 + τ * q) ^ 2)⁻¹ τ := fun τ hne ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ s) 1 τ := hasDerivAt_id τ
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + s * q) q τ := by
      simpa using ((hasDerivAt_id τ).mul_const q).const_add (1 : ℝ)
    refine (hnum.div hden hne).congr_deriv ?_
    field_simp [hne]; ring
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ_cont : ContinuousAt σ 0 := (hσ_deriv 0 (by norm_num)).continuousAt
  have hγ_cont : ContinuousAt (fun τ : ℝ ↦ y + σ τ • w_dir) 0 :=
    continuousAt_const.add (hσ_cont.smul continuousAt_const)
  have hγ_deriv : ∀ τ : ℝ, 1 + τ * q ≠ 0 →
      HasDerivAt (fun s : ℝ ↦ y + σ s • w_dir) (((1 + τ * q) ^ 2)⁻¹ • w_dir) τ :=
    fun τ hne ↦ by simpa using ((hσ_deriv τ hne).smul_const w_dir).const_add y
  have hd0 : HasDerivAt (fun τ : ℝ ↦ f (y + σ τ • w_dir)) (fderiv ℝ f y w_dir) 0 := by
    have h1 := (hf.differentiableAt (by norm_num)).hasFDerivAt
    have h1' : HasFDerivAt f (fderiv ℝ f y) (y + σ 0 • w_dir) := by simpa [hσ0] using h1
    have hc : HasDerivAt (fun s : ℝ ↦ f (y + σ s • w_dir))
        ((fderiv ℝ f y) (((1 + 0 * q) ^ 2)⁻¹ • w_dir)) 0 :=
      h1'.comp_hasDerivAt 0 (hγ_deriv 0 (by norm_num))
    simpa only [zero_mul, add_zero, one_pow, inv_one, one_smul] using hc
  refine ⟨hd0, ?_⟩
  have hev_deriv : deriv (fun τ : ℝ ↦ f (y + σ τ • w_dir)) =ᶠ[𝓝 (0 : ℝ)]
      fun τ ↦ ((1 + τ * q) ^ 2)⁻¹ * fderiv ℝ f (y + σ τ • w_dir) w_dir := by
    have hcd_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 f z := hf.eventually (by simp)
    have hγ_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (y + σ τ • w_dir) :=
      hγ_cont.eventually (by simpa [hσ0] using hcd_ev)
    filter_upwards [hden_ne, hγ_ev] with τ hne hfτ
    have hc : HasDerivAt (fun s : ℝ ↦ f (y + σ s • w_dir))
        ((fderiv ℝ f (y + σ τ • w_dir)) (((1 + τ * q) ^ 2)⁻¹ • w_dir)) τ :=
      (hfτ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ hne)
    rw [hc.deriv, map_smul, smul_eq_mul]
  have hd_fac : HasDerivAt (fun τ : ℝ ↦ ((1 + τ * q) ^ 2)⁻¹) (-2 * q) 0 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + τ * q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add (1 : ℝ)
    have hsq : HasDerivAt (fun τ : ℝ ↦ (1 + τ * q) ^ 2) (2 * q) 0 := by
      simpa using hlin.fun_pow 2
    have hinv := hsq.inv (by norm_num : ((1 : ℝ) + 0 * q) ^ 2 ≠ 0)
    refine hinv.congr_deriv ?_; ring
  have hd_fd : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ f (y + σ τ • w_dir) w_dir)
      ((iteratedFDeriv ℝ 2 f y) ![w_dir, w_dir]) 0 := by
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let ψ : E → ℝ := fun z ↦ fderiv ℝ f z w_dir
    have hfd_eval : HasFDerivAt ψ
        ((ContinuousLinearMap.apply ℝ ℝ w_dir).comp (fderiv ℝ (fderiv ℝ f) y))
        (y + σ 0 • w_dir) := by
      rw [hσ0, zero_smul, add_zero]
      exact (ContinuousLinearMap.apply ℝ ℝ w_dir).hasFDerivAt.comp y hfd_diff.hasFDerivAt
    have hc := hfd_eval.comp_hasDerivAt 0 (hγ_deriv 0 (by norm_num))
    change HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (y + σ s • w_dir) w_dir) _ 0 at hc
    refine hc.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      zero_mul, add_zero, one_pow, inv_one, one_smul]
    rw [iteratedFDeriv_two_apply]
    rfl
  have hprod : HasDerivAt
      (fun τ : ℝ ↦ ((1 + τ * q) ^ 2)⁻¹ * fderiv ℝ f (y + σ τ • w_dir) w_dir)
      ((iteratedFDeriv ℝ 2 f y) ![w_dir, w_dir] - 2 * q * fderiv ℝ f y w_dir) 0 := by
    refine (hd_fac.fun_mul hd_fd).congr_deriv ?_
    simp only [hσ0, zero_smul, add_zero, zero_mul, one_pow, inv_one]
    ring
  exact hprod.congr_of_eventuallyEq hev_deriv

/-- Elementary `rpow` sandwich for `a ^ (-t)` with `0 < c ≤ a ≤ C` and `t ∈ [0, 1]`. -/
private lemma rpow_neg_mem_Icc_bounds {c C a t : ℝ} (hc : 0 < c)
    (hca : c ≤ a) (haC : a ≤ C) (ht : t ∈ Icc (0 : ℝ) 1) :
    min 1 C⁻¹ ≤ a ^ (-t) ∧ a ^ (-t) ≤ max 1 c⁻¹ := by
  have ha : 0 < a := lt_of_lt_of_le hc hca
  have hC : 0 < C := lt_of_lt_of_le ha haC
  constructor
  · by_cases h1 : 1 ≤ a
    · have hle : a ^ (-1 : ℝ) ≤ a ^ (-t) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith [ht.2])
      rw [Real.rpow_neg_one] at hle
      exact (min_le_right 1 C⁻¹).trans ((inv_anti₀ ha haC).trans hle)
    · push Not at h1
      have hle : a ^ (0 : ℝ) ≤ a ^ (-t) :=
        Real.rpow_le_rpow_of_exponent_ge ha h1.le (by linarith [ht.1])
      rw [Real.rpow_zero] at hle
      exact (min_le_left 1 C⁻¹).trans hle
  · by_cases h1 : 1 ≤ a
    · have hle : a ^ (-t) ≤ a ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith [ht.1])
      rw [Real.rpow_zero] at hle
      exact hle.trans (le_max_left 1 c⁻¹)
    · push Not at h1
      have hle : a ^ (-t) ≤ a ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ha h1.le (by linarith [ht.2])
      rw [Real.rpow_neg_one] at hle
      exact hle.trans ((inv_anti₀ hc hca).trans (le_max_right 1 c⁻¹))

/-- Positive scalar rescaling of the background potential `D.u₀`: smoothness, strict convexity,
boundary vanishing, and exact Monge–Ampère scaling `c^(2n+2) * D.F₀`. -/
private lemma scaled_u₀_properties (D : SmoothStrictlyConvexDomain n) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun x ↦ c * D.u₀ x) (closure D.domain) ∧
    ContDiffOn ℝ 2 (fun x ↦ c * D.u₀ x) D.domain ∧
    (∀ x ∈ D.domain, c * D.u₀ x < 0) ∧
    (∀ z ∈ frontier D.domain, c * D.u₀ z = 0) ∧
    (∀ x ∈ D.domain, ∀ v : E, v ≠ 0 →
      0 < ⟪fderiv ℝ (∇ fun y ↦ c * D.u₀ y) x v, v⟫_ℝ) ∧
    (∀ x ∈ D.domain,
      (-(c * D.u₀ x)) ^ (n + 2) * (fderiv ℝ (∇ fun y ↦ c * D.u₀ y) x).det =
        c ^ (2 * n + 2) * D.F₀ x) := by
  have hu₀_cont : Continuous D.u₀ :=
    (Real.continuous_sqrt.comp D.smooth.continuous.neg).neg
  have hhess_eq : ∀ x ∈ D.domain,
      fderiv ℝ (∇ fun y ↦ c * D.u₀ y) x = c • fderiv ℝ (∇ D.u₀) x := fun x hx ↦ by
    have hgrad_ev : ∇ (fun y ↦ c * D.u₀ y) =ᶠ[𝓝 x] fun y ↦ c • ∇ D.u₀ y := by
      filter_upwards [D.isOpen_domain.mem_nhds hx] with y hy
      have hd : DifferentiableAt ℝ D.u₀ y :=
        (D.contDiffAt_u₀ hy).differentiableAt (by simp)
      change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (c • D.u₀) y) = _
      rw [fderiv_const_smul hd c, map_smul]; rfl
    have hgd : DifferentiableAt ℝ (∇ D.u₀) x := by
      have hcd : ContDiffAt ℝ ∞ (∇ D.u₀) x :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
          ((D.contDiffAt_u₀ hx).fderiv_right (m := ∞) (by simp))
      exact hcd.differentiableAt (by simp)
    rw [hgrad_ev.fderiv_eq]
    change fderiv ℝ (c • ∇ D.u₀) x = c • fderiv ℝ (∇ D.u₀) x
    exact fderiv_const_smul hgd c
  refine ⟨(continuous_const.mul hu₀_cont).continuousOn,
    (contDiffOn_const.mul D.contDiffOn_u₀).of_le (by simp),
    fun x hx ↦ mul_neg_of_pos_of_neg hc (D.u₀_neg_of_mem hx),
    fun z hz ↦ by
      have hρ : D.ρ z = 0 := by rwa [D.frontier_domain_eq] at hz
      rw [u₀_eq, hρ, neg_zero, Real.sqrt_zero, neg_zero, mul_zero],
    fun x hx v hv ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [hhess_eq x hx, smul_apply, real_inner_smul_left]
    have hpos_bm := D.posDef_blaschkeMetric hx v hv
    have hnu : 0 < -D.u₀ x := D.neg_u₀_pos_of_mem hx
    change 0 < ⟪(-D.u₀ x)⁻¹ • fderiv ℝ (∇ D.u₀) x v, v⟫_ℝ at hpos_bm
    rw [real_inner_smul_left] at hpos_bm
    have hpos_h : 0 < ⟪fderiv ℝ (∇ D.u₀) x v, v⟫_ℝ :=
      pos_of_mul_pos_right hpos_bm (inv_pos.mpr hnu).le
    exact mul_pos hc hpos_h
  · rw [hhess_eq x hx]
    have hdet :
        (c • fderiv ℝ (∇ D.u₀) x).det = c ^ n * (fderiv ℝ (∇ D.u₀) x).det := by
      change (c • fderiv ℝ (∇ D.u₀) x).toLinearMap.det = _
      rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
    rw [hdet, show -(c * D.u₀ x) = c * (-D.u₀ x) by ring, mul_pow]
    have hpow : c ^ (n + 2) * c ^ n = c ^ (2 * n + 2) := by rw [← pow_add]; congr 1; omega
    change c ^ (n + 2) * (-D.u₀ x) ^ (n + 2) * (c ^ n * (fderiv ℝ (∇ D.u₀) x).det) =
      c ^ (2 * n + 2) * ((-D.u₀ x) ^ (n + 2) * (fderiv ℝ (∇ D.u₀) x).det)
    calc c ^ (n + 2) * (-D.u₀ x) ^ (n + 2) * (c ^ n * (fderiv ℝ (∇ D.u₀) x).det)
        = (c ^ (n + 2) * c ^ n) *
            ((-D.u₀ x) ^ (n + 2) * (fderiv ℝ (∇ D.u₀) x).det) := by ring
      _ = c ^ (2 * n + 2) *
            ((-D.u₀ x) ^ (n + 2) * (fderiv ℝ (∇ D.u₀) x).det) := by rw [hpow]

/-- Abstract barrier and sublevel margin package on a simplex-normalized convex domain
`ball 0 1 ⊆ Ωhat ⊆ ball 0 K` for `(-uhat)^(n+2) det(D² uhat) = exp ghat` (`|ghat| ≤ M_g0`),
`∇ uhat b = 0`, and `uhat b = -α`. -/
private lemma normalized_barrier_and_sublevel (hn : 1 ≤ n)
    {Ωhat : Set E} (hΩhat_open : IsOpen Ωhat) (hΩhat_conv : Convex ℝ Ωhat)
    {K M_g0 α : ℝ} (hK_pos : 0 < K) (_hMg0 : 0 ≤ M_g0)
    (hball_sub : ball (0 : E) 1 ⊆ Ωhat) (hsub_ball : Ωhat ⊆ ball (0 : E) K)
    {uhat ghat : E → ℝ} {b : E} (hb_mem : b ∈ Ωhat)
    (huhat_cont : ContinuousOn uhat (closure Ωhat)) (huhat_cd : ContDiffOn ℝ ∞ uhat Ωhat)
    (huhat_neg : ∀ zh ∈ Ωhat, uhat zh < 0) (huhat_fr : ∀ zh ∈ frontier Ωhat, uhat zh = 0)
    (huhat_pd :
      ∀ zh ∈ Ωhat, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ uhat) zh v, v⟫_ℝ)
    (huhat_pde : ∀ zh ∈ Ωhat,
      (-uhat zh) ^ (n + 2) * (fderiv ℝ (∇ uhat) zh).det = Real.exp (ghat zh))
    (hghat_bnd : ∀ zh ∈ Ωhat, |ghat zh| ≤ M_g0)
    (huhat_b : uhat b = -α) (hgrad_b : ∇ uhat b = 0) :
    let c_min := Real.exp (-M_g0 / (2 * (n : ℝ) + 2))
    let M_max := Real.exp (M_g0 / (2 * (n : ℝ) + 2)) * K ^ ((n : ℝ) / ((n : ℝ) + 1))
    let r₁ := sublevelMargin n K (c_min * c_min / 2)
    c_min ≤ α ∧
    (∀ zh ∈ Ωhat, -M_max ≤ uhat zh) ∧
    (∀ zh ∈ Ωhat, uhat zh < -(c_min / 2) → ball zh r₁ ⊆ Ωhat) ∧
    (∀ zh ∈ Ωhat, uhat zh < -(c_min / 2) → ‖∇ uhat zh‖ ≤ M_max / r₁) := by
  intro c_min M_max r₁
  have hΩhat_bdd : Bornology.IsBounded Ωhat := isBounded_ball.subset hsub_ball
  have hc_min_pos : 0 < c_min := Real.exp_pos _
  let c_sup : ℝ := Real.exp (M_g0 / (2 * (n : ℝ) + 2))
  have hc_sup_pos : 0 < c_sup := Real.exp_pos _
  have hM_max_pos : 0 < M_max := mul_pos hc_sup_pos (Real.rpow_pos_of_pos hK_pos _)
  have hr₁_pos : 0 < r₁ := sublevelMargin_pos hK_pos (by positivity)
  have hc_sup_pow : c_sup ^ (2 * n + 2) = Real.exp M_g0 := by
    simp only [c_sup, ← Real.exp_nat_mul]
    congr 1; push_cast; field_simp [(by positivity : 2 * (n : ℝ) + 2 ≠ 0)]
  have hc_min_pow : c_min ^ (2 * n + 2) = Real.exp (-M_g0) := by
    simp only [c_min, ← Real.exp_nat_mul]
    congr 1; push_cast; field_simp [(by positivity : 2 * (n : ℝ) + 2 ≠ 0)]
  have huhat_ge_b : ∀ zh ∈ Ωhat, -α ≤ uhat zh := fun zh hzh ↦ by
    have htan := le_add_inner_gradient_of_convex_hessian hΩhat_open hΩhat_conv
      (huhat_cd.of_le (by simp))
      (fun y hy v ↦ by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact (huhat_pd y hy v hv).le)
      hb_mem hzh
    rw [huhat_b, hgrad_b, inner_zero_left, add_zero] at htan
    exact htan
  have hscale : ∀ (c : ℝ) (hc : 0 < c),
      (∀ zh ∈ Ωhat, ∀ v : E, v ≠ 0 →
        0 < ⟪fderiv ℝ (∇ fun y ↦ c * uhat y) zh v, v⟫_ℝ) ∧
      (∀ zh ∈ Ωhat,
        (-(c * uhat zh)) ^ (n + 2) * (fderiv ℝ (∇ fun y ↦ c * uhat y) zh).det =
          c ^ (2 * n + 2) * Real.exp (ghat zh)) := fun c hc ↦ by
    have hsc := chengYauPDE_comp_affineEquiv hΩhat_open (huhat_cd.of_le (by simp))
      (ContinuousLinearEquiv.refl ℝ E) 0 hc
    refine ⟨fun zh hzh v hv ↦ ?_, fun zh hzh ↦ ?_⟩
    · have h1 := (hsc zh (by simpa using hzh)).2.2.1 v
      have heq : (fun y ↦ c * uhat ((ContinuousLinearEquiv.refl ℝ E).symm (y - 0))) =
          fun y ↦ c * uhat y := funext fun y ↦ by simp
      rw [heq] at h1
      simp only [ContinuousLinearEquiv.refl_apply, sub_zero,
        ContinuousLinearEquiv.refl_symm] at h1
      rw [h1]
      exact mul_pos hc (huhat_pd zh hzh v hv)
    · have h1 := (hsc zh (by simpa using hzh)).2.2.2
      have heq : (fun y ↦ c * uhat ((ContinuousLinearEquiv.refl ℝ E).symm (y - 0))) =
          fun y ↦ c * uhat y := funext fun y ↦ by simp
      rw [heq] at h1
      have hdet1 : (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap.det = 1 :=
        LinearMap.det_id
      simp only [hdet1, one_pow, inv_one, mul_one, sub_zero, ContinuousLinearEquiv.refl_symm,
        ContinuousLinearEquiv.refl_apply] at h1
      rw [h1, huhat_pde zh hzh]
  -- Lower bound `c_min ≤ α`.
  have hα_ge_cmin : c_min ≤ α := by
    let u_hi : E → ℝ := fun zh ↦ c_sup * uhat zh
    have hu_hi_cont : ContinuousOn u_hi (closure (ball (0 : E) 1)) :=
      (continuousOn_const.mul huhat_cont).mono (closure_mono hball_sub)
    have hu_hi_cd : ContDiffOn ℝ 2 u_hi (ball (0 : E) 1) :=
      (contDiffOn_const.mul (huhat_cd.of_le (by simp))).mono hball_sub
    have hcmp := le_of_chengYau_ge_of_le_frontier isOpen_ball isBounded_ball
      hu_hi_cont
      (by simpa [closure_ball (0 : E) one_ne_zero] using continuousOn_ballBarrier (0 : E) 1)
      hu_hi_cd ((contDiffOn_ballBarrier (0 : E) one_pos).of_le (by simp))
      (fun zh hzh ↦ mul_neg_of_pos_of_neg hc_sup_pos (huhat_neg zh (hball_sub hzh)))
      (fun zh hzh ↦ ballBarrier_neg one_pos hzh)
      (fun zh hzh v hv ↦ (hscale c_sup hc_sup_pos).1 zh (hball_sub hzh) v hv)
      (fun zh hzh ↦ by
        have hsp : zh ∈ sphere (0 : E) 1 := frontier_ball_subset_sphere hzh
        rw [ballBarrier_eq_zero_of_mem_sphere hsp]
        have hcl : zh ∈ closure Ωhat :=
          closure_mono hball_sub
            (by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hsp)
        by_cases hzhΩ : zh ∈ Ωhat
        · exact (mul_neg_of_pos_of_neg hc_sup_pos (huhat_neg zh hzhΩ)).le
        · have hfr : zh ∈ frontier Ωhat := ⟨hcl, by rwa [hΩhat_open.interior_eq]⟩
          change c_sup * uhat zh ≤ 0; rw [huhat_fr zh hfr, mul_zero])
      (fun zh hzh ↦ by
        rw [chengYauPDE_ballBarrier one_pos hzh]
        change 1 ≤ (-(c_sup * uhat zh)) ^ (n + 2) *
          (fderiv ℝ (∇ fun y ↦ c_sup * uhat y) zh).det
        rw [(hscale c_sup hc_sup_pos).2 zh (hball_sub hzh), hc_sup_pow, ← Real.exp_add]
        exact Real.one_le_exp (by linarith [(abs_le.mp (hghat_bnd zh (hball_sub hzh))).1]))
    have h0_cmp : c_sup * uhat 0 ≤ -1 := by
      have h1 := hcmp 0 (subset_closure (mem_ball_self one_pos))
      have hbb0 : ballBarrier (0 : E) 1 0 = -1 := by
        simpa using ballBarrier_center (0 : E) one_pos
      rwa [hbb0] at h1
    have h0_hat : (0 : E) ∈ Ωhat := hball_sub (mem_ball_self one_pos)
    have hmul_ge : 1 ≤ c_sup * α := by
      have h1 : c_sup * (-α) ≤ c_sup * uhat 0 :=
        mul_le_mul_of_nonneg_left (huhat_ge_b 0 h0_hat) hc_sup_pos.le
      linarith
    have hprod_one : c_min * c_sup = 1 := by
      dsimp only [c_min, c_sup]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [mul_le_mul_of_nonneg_left hmul_ge hc_min_pos.le,
      show c_min * (c_sup * α) = (c_min * c_sup) * α by ring]
  -- Lower bound `-M_max ≤ uhat` and sublevel ball margin `r₁`.
  let u_lo : E → ℝ := fun zh ↦ c_min * uhat zh
  have hu_lo_cont : ContinuousOn u_lo (closure Ωhat) := continuousOn_const.mul huhat_cont
  have hu_lo_cd : ContDiffOn ℝ 2 u_lo Ωhat := contDiffOn_const.mul (huhat_cd.of_le (by simp))
  have hu_lo_pde : ∀ zh ∈ Ωhat,
      (-u_lo zh) ^ (n + 2) * (fderiv ℝ (∇ u_lo) zh).det ≤ 1 := fun zh hzh ↦ by
    change (-(c_min * uhat zh)) ^ (n + 2) * (fderiv ℝ (∇ fun y ↦ c_min * uhat y) zh).det ≤ 1
    rw [(hscale c_min hc_min_pos).2 zh hzh, hc_min_pow, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith [(abs_le.mp (hghat_bnd zh hzh)).2])
  have huhat_low : ∀ zh ∈ Ωhat, -M_max ≤ uhat zh := by
    have hcl_sub : closure Ωhat ⊆ closedBall (0 : E) K := by
      rw [← closure_ball (0 : E) hK_pos.ne']; exact closure_mono hsub_ball
    have hcmp := le_of_chengYau_ge_of_le_frontier hΩhat_open hΩhat_bdd
      ((continuousOn_ballBarrier (0 : E) K).mono hcl_sub) hu_lo_cont
      (((contDiffOn_ballBarrier (0 : E) hK_pos).of_le (by simp)).mono hsub_ball) hu_lo_cd
      (fun zh hzh ↦ ballBarrier_neg hK_pos (hsub_ball hzh))
      (fun zh hzh ↦ mul_neg_of_pos_of_neg hc_min_pos (huhat_neg zh hzh))
      (fun zh hzh v hv ↦ inner_fderiv_gradient_ballBarrier_pos hK_pos (hsub_ball hzh) hv)
      (fun zh hzh ↦ by
        change ballBarrier (0 : E) K zh ≤ c_min * uhat zh
        rw [huhat_fr zh hzh, mul_zero, ballBarrier_apply]
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Real.rpow_pos_of_pos hK_pos _).le) (Real.sqrt_nonneg _))
      (fun zh hzh ↦ by
        rw [chengYauPDE_ballBarrier hK_pos (hsub_ball hzh)]; exact hu_lo_pde zh hzh)
    intro zh hzh
    have h1 : ballBarrier (0 : E) K zh ≤ c_min * uhat zh := hcmp zh (subset_closure hzh)
    have hbb_ge : -(K ^ ((n : ℝ) / ((n : ℝ) + 1))) ≤ ballBarrier (0 : E) K zh := by
      rw [← ballBarrier_center (0 : E) hK_pos, ballBarrier_apply, ballBarrier_apply]
      have hsq : Real.sqrt (K ^ 2 - ‖zh - 0‖ ^ 2) ≤
          Real.sqrt (K ^ 2 - ‖(0 : E) - 0‖ ^ 2) := Real.sqrt_le_sqrt (by simp)
      have hc_nn : 0 ≤ K ^ (-(1 / ((n : ℝ) + 1))) := (Real.rpow_pos_of_pos hK_pos _).le
      nlinarith
    have hlo_ge : -(K ^ ((n : ℝ) / ((n : ℝ) + 1))) ≤ c_min * uhat zh := hbb_ge.trans h1
    have hprod_one : c_sup * c_min = 1 := by
      dsimp only [c_sup, c_min]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hmul := mul_le_mul_of_nonneg_left hlo_ge hc_sup_pos.le
    dsimp only [M_max]
    nlinarith [show c_sup * (c_min * uhat zh) = (c_sup * c_min) * uhat zh by ring]
  have hball_sublevel : ∀ zh ∈ Ωhat, uhat zh < -(c_min / 2) → ball zh r₁ ⊆ Ωhat :=
    fun zh hzh hlt ↦ by
      have hlt' : u_lo zh < -(c_min * c_min / 2) := by
        have := mul_lt_mul_of_pos_left hlt hc_min_pos
        dsimp only [u_lo]; linarith
      exact ball_subset_of_chengYau_le_one_lt hn hΩhat_open hΩhat_conv hK_pos hsub_ball
        hu_lo_cont hu_lo_cd
        (fun y hy ↦ mul_neg_of_pos_of_neg hc_min_pos (huhat_neg y hy))
        (fun y hy ↦ by dsimp only [u_lo]; rw [huhat_fr y hy, mul_zero])
        hu_lo_pde (by positivity) hzh hlt'
  have hgrad_sublevel :
      ∀ zh ∈ Ωhat, uhat zh < -(c_min / 2) → ‖∇ uhat zh‖ ≤ M_max / r₁ :=
    fun zh hzh hlt ↦
      norm_gradient_le_of_convex_ball hΩhat_open hΩhat_conv (huhat_cd.of_le (by simp))
        (fun y hy v ↦ by
          rcases eq_or_ne v 0 with rfl | hv
          · simp
          · exact (huhat_pd y hy v hv).le)
        hM_max_pos.le hr₁_pos huhat_neg huhat_low (hball_sublevel zh hzh hlt)
  exact ⟨hα_ge_cmin, huhat_low, hball_sublevel, hgrad_sublevel⟩

/-- Uniform `C¹` and `C²` bounds on `ghat zh = (1 - t) * log (F_ext (Q (L⁻¹ (zh - b))))` at a
point `zh ∈ Ωhat` with `ball zh r₁ ⊆ Ωhat`. -/
private lemma ghat_C1_C2_bounds_at_point
    {Ω' Ωhat D_dom U_F : Set E} (hΩhat_open : IsOpen Ωhat) (hU_open : IsOpen U_F)
    (hU_sub : closure D_dom ⊆ U_F) {L : E ≃L[ℝ] E} {b x₀ p₀ : E}
    {s₀ r₁ c_F M_F1 M_F2 R_D t : ℝ}
    (hr₁_pos : 0 < r₁) (hc_F : 0 < c_F) (hMF1 : 0 ≤ M_F1) (hMF2 : 0 ≤ M_F2) (hRD : 0 < R_D)
    (ht : t ∈ Icc (0 : ℝ) 1) (hD_ball : D_dom ⊆ ball (0 : E) R_D)
    {F_ext : E → ℝ} (hF_cd : ContDiffOn ℝ ∞ F_ext U_F)
    (hF_low : ∀ x ∈ closure D_dom, c_F ≤ F_ext x)
    (hlog1 : ∀ x ∈ closure D_dom, ‖fderiv ℝ (fun y ↦ Real.log (F_ext y)) x‖ ≤ M_F1)
    (hlog2 : ∀ x ∈ closure D_dom,
      ‖iteratedFDeriv ℝ 2 (fun y ↦ Real.log (F_ext y)) x‖ ≤ M_F2)
    (hmem_inv : ∀ zh ∈ Ωhat, L.symm (zh - b) ∈ Ω')
    (hlam_pos : ∀ z ∈ closure Ω', 0 < 1 + ⟪p₀, z⟫_ℝ)
    (hQ_maps : ∀ z ∈ Ω', x₀ + (s₀ / (1 + ⟪p₀, z⟫_ℝ)) • z ∈ D_dom) :
    let Q : E → E := fun z ↦ x₀ + (s₀ / (1 + ⟪p₀, z⟫_ℝ)) • z
    let ghat : E → ℝ := fun zh ↦ (1 - t) * Real.log (F_ext (Q (L.symm (zh - b))))
    let M_g1 := M_F1 * (6 * R_D / r₁)
    let M_g2 := M_F2 * (6 * R_D / r₁) ^ 2 + (2 / r₁) * M_F1 * (6 * R_D / r₁)
    ContDiffOn ℝ ∞ ghat Ωhat ∧
    ∀ zh ∈ Ωhat, ball zh r₁ ⊆ Ωhat →
      ‖fderiv ℝ ghat zh‖ ≤ M_g1 ∧ ‖iteratedFDeriv ℝ 2 ghat zh‖ ≤ M_g2 := by
  intro Q ghat M_g1 M_g2
  let Φ : E → E := fun zh ↦ Q (L.symm (zh - b))
  let logF : E → ℝ := fun x ↦ Real.log (F_ext x)
  have hΦ_maps : ∀ zh ∈ Ωhat, Φ zh ∈ D_dom := fun zh hzh ↦ hQ_maps _ (hmem_inv zh hzh)
  have hghat_cd : ContDiffOn ℝ ∞ ghat Ωhat := by
    have hQ_cd : ContDiffOn ℝ ∞ Q Ω' := fun z hz ↦ by
      have hlam_cd : ContDiffAt ℝ ∞ (fun y : E ↦ 1 + ⟪p₀, y⟫_ℝ) z :=
        contDiffAt_const.add (contDiffAt_const.inner ℝ contDiffAt_id)
      have hquot : ContDiffAt ℝ ∞ (fun y : E ↦ s₀ / (1 + ⟪p₀, y⟫_ℝ)) z :=
        contDiffAt_const.div hlam_cd (hlam_pos z (subset_closure hz)).ne'
      exact (contDiffAt_const.add (hquot.smul contDiffAt_id)).contDiffWithinAt
    have hΦ_cd : ContDiffOn ℝ ∞ Φ Ωhat :=
      hQ_cd.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn hmem_inv
    have hlogF_cd : ContDiffOn ℝ ∞ logF D_dom := fun x hx ↦ by
      have h1 := hF_cd.contDiffAt (hU_open.mem_nhds (hU_sub (subset_closure hx)))
      exact (h1.log (lt_of_lt_of_le hc_F (hF_low x (subset_closure hx))).ne').contDiffWithinAt
    exact contDiffOn_const.mul (hlogF_cd.comp hΦ_cd hΦ_maps)
  refine ⟨hghat_cd, fun zh hzh hball ↦ ?_⟩
  have hMg1_nn : 0 ≤ M_g1 := by dsimp only [M_g1]; positivity
  have hMg2_nn : 0 ≤ M_g2 := by dsimp only [M_g2]; positivity
  have hdir : ∀ v : E, ‖v‖ = 1 →
      |fderiv ℝ ghat zh v| ≤ M_g1 ∧ |(iteratedFDeriv ℝ 2 ghat zh) ![v, v]| ≤ M_g2 := by
    intro v hv_norm
    let z : E := L.symm (zh - b)
    have hzΩ' : z ∈ Ω' := hmem_inv zh hzh
    have hlz : 0 < 1 + ⟪p₀, z⟫_ℝ := hlam_pos z (subset_closure hzΩ')
    let lv : E := L.symm v
    let q : ℝ := ⟪p₀, lv⟫_ℝ / (1 + ⟪p₀, z⟫_ℝ)
    let w_dir : E := (s₀ / (1 + ⟪p₀, z⟫_ℝ)) • lv -
      (s₀ / (1 + ⟪p₀, z⟫_ℝ) ^ 2 * ⟪p₀, lv⟫_ℝ) • z
    have hτ_mem : ∀ τ : ℝ, |τ| < r₁ → zh + τ • v ∈ Ωhat := fun τ hτ ↦
      hball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hv_norm,
          mul_one]; exact hτ)
    have hτ_inv : ∀ τ : ℝ, |τ| < r₁ →
        L.symm ((zh + τ • v) - b) = z + τ • lv := fun τ _ ↦ by
      rw [show (zh + τ • v) - b = (zh - b) + τ • v by abel, map_add, map_smul]
    have hlam_τ : ∀ τ : ℝ, |τ| < r₁ →
        0 < 1 + ⟪p₀, z + τ • lv⟫_ℝ := fun τ hτ ↦ by
      have hmem := hmem_inv _ (hτ_mem τ hτ)
      rw [hτ_inv τ hτ] at hmem
      exact hlam_pos _ (subset_closure hmem)
    have hq_le : |q| ≤ r₁⁻¹ := by
      by_contra hgt
      push Not at hgt
      have hq_ne : q ≠ 0 := abs_pos.mp ((inv_pos.mpr hr₁_pos).trans hgt)
      have hinv_lt : |-q⁻¹| < r₁ := by
        rw [abs_neg, abs_inv]
        exact (inv_lt_comm₀ hr₁_pos (abs_pos.mpr hq_ne)).mp hgt
      have hpos := hlam_τ (-q⁻¹) hinv_lt
      have hzero : 1 + ⟪p₀, z + (-q⁻¹) • lv⟫_ℝ = 0 := by
        dsimp only [q]
        rw [inner_add_right, real_inner_smul_right]
        have hplv_ne : ⟪p₀, lv⟫_ℝ ≠ 0 := fun h0 ↦ hq_ne (by simp [q, h0])
        field_simp [hlz.ne', hplv_ne]; ring
      linarith
    have hΦ_line : ∀ τ : ℝ, |τ| < r₁ →
        Φ (zh + τ • v) = Φ zh + (τ / (1 + τ * q)) • w_dir := fun τ hτ ↦ by
      have hsub := projective_Q_sub_eq (x₀ := x₀) (s₀ := s₀) hlz (hlam_τ τ hτ)
      have h1 : Φ (zh + τ • v) = Q (z + τ • lv) := by dsimp only [Φ]; rw [hτ_inv τ hτ]
      rw [h1]
      exact eq_add_of_sub_eq' hsub
    have hw_dir_le : ‖w_dir‖ ≤ 6 * R_D / r₁ := by
      have hhalf : |r₁ / 2| < r₁ := by rw [abs_of_pos (half_pos hr₁_pos)]; linarith
      have h1q_pos : 0 < 1 + (r₁ / 2) * q := by
        have h1 : -(1 / 2 : ℝ) ≤ (r₁ / 2) * q := by
          have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hq_le).1 (half_pos hr₁_pos).le
          have hr : (r₁ / 2) * -r₁⁻¹ = -(1 / 2) := by field_simp [hr₁_pos.ne']
          linarith
        linarith
      have h1q_le : 1 + (r₁ / 2) * q ≤ 3 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hq_le).2 (half_pos hr₁_pos).le
        have hr : (r₁ / 2) * r₁⁻¹ = 1 / 2 := by field_simp [hr₁_pos.ne']
        linarith
      have hfac_ge : r₁ / 3 ≤ (r₁ / 2) / (1 + (r₁ / 2) * q) := by
        rw [div_le_div_iff₀ (by norm_num) h1q_pos]; nlinarith
      have hdiff_le : ‖Φ (zh + (r₁ / 2) • v) - Φ zh‖ ≤ 2 * R_D := by
        have h1 : ‖Φ (zh + (r₁ / 2) • v)‖ < R_D := by
          simpa [mem_ball, dist_zero_right] using hD_ball (hΦ_maps _ (hτ_mem (r₁ / 2) hhalf))
        have h2 : ‖Φ zh‖ < R_D := by
          simpa [mem_ball, dist_zero_right] using hD_ball (hΦ_maps zh hzh)
        linarith [norm_sub_le (Φ (zh + (r₁ / 2) • v)) (Φ zh)]
      have hnorm_eq : ‖Φ (zh + (r₁ / 2) • v) - Φ zh‖ =
          ((r₁ / 2) / (1 + (r₁ / 2) * q)) * ‖w_dir‖ := by
        rw [hΦ_line (r₁ / 2) hhalf, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg (half_pos hr₁_pos).le h1q_pos.le)]
      have hprod : (r₁ / 3) * ‖w_dir‖ ≤ 2 * R_D := by
        calc (r₁ / 3) * ‖w_dir‖ ≤ ((r₁ / 2) / (1 + (r₁ / 2) * q)) * ‖w_dir‖ :=
              mul_le_mul_of_nonneg_right hfac_ge (norm_nonneg _)
          _ = ‖Φ (zh + (r₁ / 2) • v) - Φ zh‖ := hnorm_eq.symm
          _ ≤ 2 * R_D := hdiff_le
      rw [le_div_iff₀ hr₁_pos]; linarith
    have hghat_at : ContDiffAt ℝ 2 ghat zh :=
      (hghat_cd.contDiffAt (hΩhat_open.mem_nhds hzh)).of_le (by simp)
    have hlogF_at : ContDiffAt ℝ 2 logF (Φ zh) := by
      have hF_at : ContDiffAt ℝ 2 F_ext (Φ zh) :=
        (hF_cd.contDiffAt (hU_open.mem_nhds (hU_sub (subset_closure (hΦ_maps zh hzh))))).of_le
          (by simp)
      exact hF_at.log (lt_of_lt_of_le hc_F (hF_low _ (subset_closure (hΦ_maps zh hzh)))).ne'
    have h1d_rhs := directional_derivs_of_linearFractional (w_dir := w_dir) (q := q) hlogF_at
    have h1d_lhs := directional_derivs_of_linearFractional (f := ghat) (y := zh) (w_dir := v)
      (q := 0) hghat_at
    have hline_lhs : (fun τ : ℝ ↦ ghat (zh + (τ / (1 + τ * 0)) • v)) =
        fun τ ↦ ghat (zh + τ • v) := funext fun τ ↦ by simp
    rw [hline_lhs] at h1d_lhs
    have hev_eq : (fun τ : ℝ ↦ ghat (zh + τ • v)) =ᶠ[𝓝 (0 : ℝ)]
        fun τ ↦ (1 - t) * logF (Φ zh + (τ / (1 + τ * q)) • w_dir) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₁_pos] with τ hτ
      have hτ' : |τ| < r₁ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
      change (1 - t) * logF (Φ (zh + τ • v)) = _
      rw [hΦ_line τ hτ']
    have hd1_eq : fderiv ℝ ghat zh v = (1 - t) * fderiv ℝ logF (Φ zh) w_dir :=
      (h1d_lhs.1.congr_of_eventuallyEq hev_eq.symm).unique (h1d_rhs.1.const_mul (1 - t))
    have hd2_eq : (iteratedFDeriv ℝ 2 ghat zh) ![v, v] =
        (1 - t) * ((iteratedFDeriv ℝ 2 logF (Φ zh)) ![w_dir, w_dir] -
          2 * q * fderiv ℝ logF (Φ zh) w_dir) := by
      have hev_d : deriv (fun τ : ℝ ↦ ghat (zh + τ • v)) =ᶠ[𝓝 (0 : ℝ)]
          fun τ ↦
            (1 - t) * deriv (fun s : ℝ ↦ logF (Φ zh + (s / (1 + s * q)) • w_dir)) τ := by
        filter_upwards [hev_eq.eventually_nhds] with τ hτ
        rw [Filter.EventuallyEq.deriv_eq hτ, deriv_const_mul_field]
      have huniq :=
        (h1d_lhs.2.congr_of_eventuallyEq hev_d.symm).unique (h1d_rhs.2.const_mul (1 - t))
      simpa only [mul_zero, zero_mul, sub_zero] using huniq
    have h1t_abs : |1 - t| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have hf1_le : |fderiv ℝ logF (Φ zh) w_dir| ≤ M_F1 * (6 * R_D / r₁) := by
      calc |fderiv ℝ logF (Φ zh) w_dir|
          = ‖fderiv ℝ logF (Φ zh) w_dir‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ logF (Φ zh)‖ * ‖w_dir‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_F1 * (6 * R_D / r₁) :=
            mul_le_mul (hlog1 _ (subset_closure (hΦ_maps zh hzh))) hw_dir_le
              (norm_nonneg _) hMF1
    have hf2_le : |(iteratedFDeriv ℝ 2 logF (Φ zh)) ![w_dir, w_dir]| ≤
        M_F2 * (6 * R_D / r₁) ^ 2 := by
      calc |(iteratedFDeriv ℝ 2 logF (Φ zh)) ![w_dir, w_dir]|
          = ‖(iteratedFDeriv ℝ 2 logF (Φ zh)) ![w_dir, w_dir]‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖iteratedFDeriv ℝ 2 logF (Φ zh)‖ *
              ∏ i : Fin 2, ‖(![w_dir, w_dir] : Fin 2 → E) i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 logF (Φ zh)‖ * ‖w_dir‖ ^ 2 := by
            rw [Fin.prod_univ_two]; simp [sq]
        _ ≤ M_F2 * (6 * R_D / r₁) ^ 2 :=
            mul_le_mul (hlog2 _ (subset_closure (hΦ_maps zh hzh)))
              (pow_le_pow_left₀ (norm_nonneg _) hw_dir_le 2) (sq_nonneg _) hMF2
    refine ⟨?_, ?_⟩
    · rw [hd1_eq, abs_mul]
      calc |1 - t| * |fderiv ℝ logF (Φ zh) w_dir| ≤ 1 * M_g1 :=
            mul_le_mul h1t_abs hf1_le (abs_nonneg _) zero_le_one
        _ = M_g1 := one_mul _
    · rw [hd2_eq, abs_mul]
      have hterm2 :
          |2 * q * fderiv ℝ logF (Φ zh) w_dir| ≤ (2 / r₁) * M_F1 * (6 * R_D / r₁) := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        have h2q : 2 * |q| ≤ 2 / r₁ := by
          have := mul_le_mul_of_nonneg_left hq_le zero_le_two
          rwa [← div_eq_mul_inv] at this
        calc 2 * |q| * |fderiv ℝ logF (Φ zh) w_dir|
            ≤ (2 / r₁) * (M_F1 * (6 * R_D / r₁)) :=
              mul_le_mul h2q hf1_le (abs_nonneg _) (by positivity)
          _ = (2 / r₁) * M_F1 * (6 * R_D / r₁) := by ring
      have hsum : |(iteratedFDeriv ℝ 2 logF (Φ zh)) ![w_dir, w_dir] -
          2 * q * fderiv ℝ logF (Φ zh) w_dir| ≤ M_g2 :=
        (abs_sub _ _).trans (add_le_add hf2_le hterm2)
      calc |1 - t| * _ ≤ 1 * M_g2 := mul_le_mul h1t_abs hsum (abs_nonneg _) zero_le_one
        _ = M_g2 := one_mul _
  refine ⟨?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hMg1_nn fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e : E := ‖v‖⁻¹ • v
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    conv_lhs => rw [hv_eq]
    rw [map_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos hv_pos]
    nlinarith [mul_le_mul_of_nonneg_left (hdir e he_norm).1 hv_pos.le]
  · have hghat_at : ContDiffAt ℝ 2 ghat zh :=
      (hghat_cd.contDiffAt (hΩhat_open.mem_nhds hzh)).of_le (by simp)
    refine norm_le_of_isSymmetric_bilinear (fun v₁ v₂ ↦ ?_) hMg2_nn fun v ↦ ?_
    · rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      exact hghat_at.isSymmSndFDerivAt (by norm_num) v₁ v₂
    · by_cases hv : v = 0
      · subst hv
        have h0 : (iteratedFDeriv ℝ 2 ghat zh) ![0, 0] = 0 :=
          (iteratedFDeriv ℝ 2 ghat zh).map_coord_zero (0 : Fin 2) rfl
        rw [h0, abs_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let e : E := ‖v‖⁻¹ • v
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
      have hsc : (iteratedFDeriv ℝ 2 ghat zh) ![v, v] =
          ‖v‖ ^ 2 * (iteratedFDeriv ℝ 2 ghat zh) ![e, e] := by
        rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
        have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hv_pos.ne']
        conv_lhs => rw [hv_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          map_smul, smul_apply, smul_eq_mul]
        ring
      rw [hsc, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
      nlinarith [mul_le_mul_of_nonneg_left (hdir e he_norm).2 (sq_nonneg ‖v‖)]

end Helpers

section MainC0C2Estimates

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Uniform `C⁰` bound along the Cheng–Yau continuity path.**
There exists `C₀ > 0` (depending only on `D`) such that every smooth strictly convex solution `u`
of `(-u)^(n+2) det(D²u) = F₀^(1-t)` (`t ∈ [0, 1]`) vanishing on `frontier D.domain` satisfies
`exp (-C₀) * (-D.u₀ x) ≤ -u x ≤ exp C₀ * (-D.u₀ x)` on `D.domain`. -/
theorem uniform_C0_bound_of_continuityPDE (D : SmoothStrictlyConvexDomain n) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ∀ (u : E → ℝ),
        ContinuousOn u (closure D.domain) →
        ContDiffOn ℝ ∞ u D.domain →
        (∀ x ∈ D.domain, u x < 0) →
        (∀ x ∈ frontier D.domain, u x = 0) →
        (∀ x ∈ D.domain, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ) →
        (∀ x ∈ D.domain,
          (-u x) ^ (n + 2) * (fderiv ℝ (∇ u) x).det = (D.F₀ x) ^ (1 - t)) →
        ∀ x ∈ D.domain,
          Real.exp (-C₀) * (-D.u₀ x) ≤ -u x ∧ -u x ≤ Real.exp C₀ * (-D.u₀ x) := by
  obtain ⟨_, F_ext, c_F, C_F, _, _, _, hc_F, hF_eq, hF_bnd⟩ := D.exists_F₀_smooth_and_bounds
  obtain ⟨x_ne, hx_ne⟩ := D.nonempty
  have hC_F : 0 < C_F := lt_of_lt_of_le hc_F ((hF_bnd x_ne (subset_closure hx_ne)).1.trans
    (hF_bnd x_ne (subset_closure hx_ne)).2)
  let c_lo : ℝ := (min 1 C_F⁻¹) ^ (1 / (2 * (n : ℝ) + 2))
  let c_hi : ℝ := (max 1 c_F⁻¹) ^ (1 / (2 * (n : ℝ) + 2))
  have hmin_pos : 0 < min (1 : ℝ) C_F⁻¹ := lt_min zero_lt_one (inv_pos.mpr hC_F)
  have hmax_pos : 0 < max (1 : ℝ) c_F⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_lo_pos : 0 < c_lo := Real.rpow_pos_of_pos hmin_pos _
  have hc_hi_pos : 0 < c_hi := Real.rpow_pos_of_pos hmax_pos _
  have hc_lo_pow : c_lo ^ (2 * n + 2) = min 1 C_F⁻¹ := by
    simp only [c_lo]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmin_pos.le]
    have hexp : 1 / (2 * (n : ℝ) + 2) * ((2 * n + 2 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [(by positivity : 2 * (n : ℝ) + 2 ≠ 0)]
    rw [hexp, Real.rpow_one]
  have hc_hi_pow : c_hi ^ (2 * n + 2) = max 1 c_F⁻¹ := by
    simp only [c_hi]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmax_pos.le]
    have hexp : 1 / (2 * (n : ℝ) + 2) * ((2 * n + 2 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [(by positivity : 2 * (n : ℝ) + 2 ≠ 0)]
    rw [hexp, Real.rpow_one]
  let C₀ : ℝ := max (max (Real.log c_hi) (-Real.log c_lo)) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hexp_lo : Real.exp (-C₀) ≤ c_lo := by
    rw [← Real.exp_log hc_lo_pos]
    apply Real.exp_le_exp.mpr
    have h1 : -Real.log c_lo ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hexp_hi : c_hi ≤ Real.exp C₀ := by
    rw [← Real.exp_log hc_hi_pos]
    apply Real.exp_le_exp.mpr
    exact (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun t ht u hu_cont hu_cd hu_neg hu_fr hu_pd hu_pde ↦ ?_⟩
  have hF_ratio : ∀ x ∈ D.domain,
      min 1 C_F⁻¹ * D.F₀ x ≤ (D.F₀ x) ^ (1 - t) ∧
      (D.F₀ x) ^ (1 - t) ≤ max 1 c_F⁻¹ * D.F₀ x := fun x hx ↦ by
    have hF_x := hF_bnd x (subset_closure hx)
    rw [hF_eq x hx] at hF_x
    have hF_pos : 0 < D.F₀ x := lt_of_lt_of_le hc_F hF_x.1
    have hpow := rpow_neg_mem_Icc_bounds hc_F hF_x.1 hF_x.2 ht
    have hsplit : (D.F₀ x) ^ (1 - t) = (D.F₀ x) ^ (-t) * D.F₀ x := by
      calc (D.F₀ x) ^ (1 - t) = (D.F₀ x) ^ (-t + 1) := by ring_nf
        _ = (D.F₀ x) ^ (-t) * (D.F₀ x) ^ (1 : ℝ) := Real.rpow_add hF_pos _ _
        _ = (D.F₀ x) ^ (-t) * D.F₀ x := by rw [Real.rpow_one]
    rw [hsplit]
    exact ⟨mul_le_mul_of_nonneg_right hpow.1 hF_pos.le,
      mul_le_mul_of_nonneg_right hpow.2 hF_pos.le⟩
  obtain ⟨hhi_cont, hhi_cd, hhi_neg, hhi_fr, hhi_pd, hhi_pde⟩ :=
    scaled_u₀_properties D hc_hi_pos
  obtain ⟨hlo_cont, hlo_cd, hlo_neg, hlo_fr, _, hlo_pde⟩ :=
    scaled_u₀_properties D hc_lo_pos
  have hcmp_hi := le_of_chengYau_ge_of_le_frontier D.isOpen_domain D.bounded
    hhi_cont hu_cont hhi_cd (hu_cd.of_le (by simp)) hhi_neg hu_neg hhi_pd
    (fun z hz ↦ by rw [hhi_fr z hz, hu_fr z hz])
    (fun x hx ↦ by
      rw [hu_pde x hx, hhi_pde x hx, hc_hi_pow]
      exact (hF_ratio x hx).2)
  have hcmp_lo := le_of_chengYau_ge_of_le_frontier D.isOpen_domain D.bounded
    hu_cont hlo_cont (hu_cd.of_le (by simp)) hlo_cd hu_neg hlo_neg hu_pd
    (fun z hz ↦ by rw [hu_fr z hz, hlo_fr z hz])
    (fun x hx ↦ by
      rw [hlo_pde x hx, hc_lo_pow, hu_pde x hx]
      exact (hF_ratio x hx).1)
  intro x hx
  have hnu₀ : 0 < -D.u₀ x := D.neg_u₀_pos_of_mem hx
  have h1 : c_lo * (-D.u₀ x) ≤ -u x := by linarith [hcmp_lo x (subset_closure hx)]
  have h2 : -u x ≤ c_hi * (-D.u₀ x) := by linarith [hcmp_hi x (subset_closure hx)]
  exact ⟨(mul_le_mul_of_nonneg_right hexp_lo hnu₀.le).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right hexp_hi hnu₀.le)⟩

/-- Helper: uniform upper Blaschke metric bound at a single interior point `x₀ ∈ D.domain`. -/
private lemma blaschkeMetric_upper_at_point (hn : 1 ≤ n)
    (D : SmoothStrictlyConvexDomain n) (r₀ : D.ChartRadius)
    {U_F : Set E} {F_ext : E → ℝ} {c_F M_g0 M_F1 M_F2 R_D : ℝ}
    (hU_open : IsOpen U_F) (hU_sub : closure D.domain ⊆ U_F)
    (hF_cd : ContDiffOn ℝ ∞ F_ext U_F) (hc_F : 0 < c_F)
    (hF_eq : ∀ x ∈ D.domain, F_ext x = D.F₀ x)
    (hF_low : ∀ x ∈ closure D.domain, c_F ≤ F_ext x)
    (hMg0 : 0 ≤ M_g0) (hMF1 : 0 ≤ M_F1) (hMF2 : 0 ≤ M_F2) (hRD : 0 < R_D)
    (hD_ball : D.domain ⊆ ball (0 : E) R_D)
    (hlog0 : ∀ x ∈ closure D.domain, |Real.log (F_ext x)| ≤ M_g0)
    (hlog1 : ∀ x ∈ closure D.domain, ‖fderiv ℝ (fun y ↦ Real.log (F_ext y)) x‖ ≤ M_F1)
    (hlog2 : ∀ x ∈ closure D.domain,
      ‖iteratedFDeriv ℝ 2 (fun y ↦ Real.log (F_ext y)) x‖ ≤ M_F2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {u : E → ℝ} (hu_cont : ContinuousOn u (closure D.domain))
    (hu_cd : ContDiffOn ℝ ∞ u D.domain)
    (hu_neg : ∀ x ∈ D.domain, u x < 0) (hu_fr : ∀ x ∈ frontier D.domain, u x = 0)
    (hu_pd : ∀ x ∈ D.domain, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ)
    (hu_pde : ∀ x ∈ D.domain,
      (-u x) ^ (n + 2) * (fderiv ℝ (∇ u) x).det = (D.F₀ x) ^ (1 - t))
    {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    let K := simplexOuterRadius n
    let c_min := Real.exp (-M_g0 / (2 * (n : ℝ) + 2))
    let M_max := Real.exp (M_g0 / (2 * (n : ℝ) + 2)) * K ^ ((n : ℝ) / ((n : ℝ) + 1))
    let r₁ := sublevelMargin n K (c_min * c_min / 2)
    let M₁ := M_max / r₁
    let M_g1 := M_F1 * (6 * R_D / r₁)
    let M_g2 := M_F2 * (6 * R_D / r₁) ^ 2 + (2 / r₁) * M_F1 * (6 * R_D / r₁)
    let Λ_hat := pogorelovConst n M_max M₁ M_g1 M_g2 / (c_min / 2) ^ 2
    let Lam₂ := (Λ_hat / c_min) * (4 * K / r₀.val) ^ 2
    ∀ e : E,
      (-u x₀)⁻¹ *
        ⟪fderiv ℝ (∇ u) x₀ (D.chartInvSqrt x₀ e), D.chartInvSqrt x₀ e⟫_ℝ ≤
        Lam₂ * ‖e‖ ^ 2 := by
  intro K c_min M_max r₁ M₁ M_g1 M_g2 Λ_hat Lam₂
  have hK_pos : 0 < K := simplexOuterRadius_pos n
  have hc_min_pos : 0 < c_min := Real.exp_pos _
  have hM_max_pos : 0 < M_max := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hK_pos _)
  have hr₁_pos : 0 < r₁ := sublevelMargin_pos hK_pos (by positivity)
  have hM₁_nn : 0 ≤ M₁ := div_nonneg hM_max_pos.le hr₁_pos.le
  have hMg1_nn : 0 ≤ M_g1 := by dsimp only [M_g1]; positivity
  have hMg2_nn : 0 ≤ M_g2 := by dsimp only [M_g2]; positivity
  have hΛ_hat_pos : 0 < Λ_hat := by
    dsimp only [Λ_hat]
    have hp : 0 < pogorelovConst n M_max M₁ M_g1 M_g2 := by rw [pogorelovConst_def]; positivity
    positivity
  -- Projective transform at `x₀` and affine simplex normalization of `Ω'`.
  set s₀ : ℝ := -u x₀
  set p₀ : E := ∇ u x₀
  set w : E → ℝ := fun y ↦ s₀ - ⟪p₀, y - x₀⟫_ℝ
  set P : E → E := fun y ↦ (w y)⁻¹ • (y - x₀)
  set lam : E → ℝ := fun z ↦ 1 + ⟪p₀, z⟫_ℝ
  set Q : E → E := fun z ↦ x₀ + (s₀ / lam z) • z
  set Ω' : Set E := P '' D.domain
  set u' : E → ℝ := fun z ↦ s₀⁻¹ * lam z * u (Q z)
  have hproj := projective_transform_mongeAmpere hn D.isOpen_domain D.convex_domain D.bounded
    hu_cont hu_cd hu_neg hu_fr hu_pd hx₀
  change IsOpen Ω' ∧ Convex ℝ Ω' ∧ Bornology.IsBounded Ω' ∧ (0 : E) ∈ Ω' ∧
    (∀ y ∈ closure D.domain, 0 < w y) ∧ (∀ z ∈ closure Ω', 0 < lam z) ∧
    (∀ z ∈ Ω', Q z ∈ D.domain) ∧ ContinuousOn u' (closure Ω') ∧
    ContDiffOn ℝ ∞ u' Ω' ∧ (∀ z ∈ Ω', u' z < 0) ∧
    (∀ z ∈ frontier Ω', u' z = 0) ∧ u' 0 = -1 ∧ ∇ u' 0 = 0 ∧
    (∀ z ∈ Ω', ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u') z v, v⟫_ℝ) ∧
    (∀ v : E,
      ⟪fderiv ℝ (∇ u') 0 v, v⟫_ℝ = s₀ * ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ) ∧
    (∀ z ∈ Ω', (-u' z) ^ (n + 2) * (fderiv ℝ (∇ u') z).det =
      s₀⁻¹ ^ 2 * ((-u (Q z)) ^ (n + 2) * (fderiv ℝ (∇ u) (Q z)).det)) at hproj
  obtain ⟨hΩ'_open, hΩ'_conv, hΩ'_bdd, h0_mem, hw_pos, hlam_pos, hQ_maps, hu'_cont, hu'_cd,
    hu'_neg, hu'_fr, hu'_0, hgrad'_0, hu'_pd, hhess'_0, hu'_pde⟩ := hproj
  have hs₀_pos : 0 < s₀ := neg_pos.mpr (hu_neg x₀ hx₀)
  obtain ⟨L, b, hball_sub, hsub_ball⟩ := exists_affine_normalization_of_bounded_open_convex
    hn hΩ'_open ⟨0, h0_mem⟩ hΩ'_conv hΩ'_bdd
  let Ψ : E ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addRight b)
  have hΨ_apply : ∀ z : E, Ψ z = L z + b := fun _ ↦ rfl
  let Ωhat : Set E := (fun z ↦ L z + b) '' Ω'
  have hΩhat_open : IsOpen Ωhat := Ψ.isOpenMap Ω' hΩ'_open
  have hΩhat_bdd : Bornology.IsBounded Ωhat := isBounded_ball.subset hsub_ball
  have hΩhat_conv : Convex ℝ Ωhat := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a₁ a₂ ha₁ ha₂ hsum
    refine ⟨a₁ • z₁ + a₂ • z₂, hΩ'_conv hz₁ hz₂ ha₁ ha₂ hsum, ?_⟩
    dsimp only; rw [map_add, map_smul, map_smul]
    calc a₁ • L z₁ + a₂ • L z₂ + b
        = a₁ • L z₁ + a₂ • L z₂ + (a₁ + a₂) • b := by rw [hsum, one_smul]
      _ = a₁ • (L z₁ + b) + a₂ • (L z₂ + b) := by
          rw [add_smul, smul_add, smul_add]; abel
  have hmem_inv : ∀ zh ∈ Ωhat, L.symm (zh - b) ∈ Ω' := by
    rintro _ ⟨z, hz, rfl⟩; rwa [add_sub_cancel_right, L.symm_apply_apply]
  have hcl_inv : ∀ zh ∈ closure Ωhat, L.symm (zh - b) ∈ closure Ω' := fun zh hzh ↦ by
    change zh ∈ closure (Ψ '' Ω') at hzh
    rw [← Ψ.image_closure] at hzh
    obtain ⟨z, hz, rfl⟩ := hzh
    simpa [hΨ_apply] using hz
  have hfr_inv : ∀ zh ∈ frontier Ωhat, L.symm (zh - b) ∈ frontier Ω' := fun zh hzh ↦ by
    change zh ∈ frontier (Ψ '' Ω') at hzh
    rw [← Ψ.image_frontier] at hzh
    obtain ⟨z, hz, rfl⟩ := hzh
    simpa [hΨ_apply] using hz
  -- Rescaled potential `uhat` and log-density `ghat`.
  let J : ℝ := |L.toContinuousLinearMap.det|
  have hdetL_ne : L.toContinuousLinearMap.det ≠ 0 := by
    have hprod : L.toContinuousLinearMap.toLinearMap.det *
        L.symm.toContinuousLinearMap.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      have hid : L.toContinuousLinearMap.toLinearMap.comp
          L.symm.toContinuousLinearMap.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v ↦ L.apply_symm_apply v
      rw [hid, LinearMap.det_id]
    intro h0; change L.toContinuousLinearMap.toLinearMap.det = 0 at h0
    rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
  have hJ_pos : 0 < J := abs_pos.mpr hdetL_ne
  let α : ℝ := (J * s₀) ^ (1 / ((n : ℝ) + 1))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (mul_pos hJ_pos hs₀_pos) _
  let uhat : E → ℝ := fun zh ↦ α * u' (L.symm (zh - b))
  let ghat : E → ℝ := fun zh ↦ (1 - t) * Real.log (F_ext (Q (L.symm (zh - b))))
  have htrans := chengYauPDE_comp_affineEquiv hΩ'_open (hu'_cd.of_le (by simp)) L b hα_pos
  have huhat_cont : ContinuousOn uhat (closure Ωhat) :=
    continuousOn_const.mul (hu'_cont.comp
      (L.symm.continuous.comp (continuous_id.sub continuous_const)).continuousOn hcl_inv)
  have huhat_cd : ContDiffOn ℝ ∞ uhat Ωhat :=
    contDiffOn_const.mul (hu'_cd.comp
      (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn hmem_inv)
  have huhat_neg : ∀ zh ∈ Ωhat, uhat zh < 0 := fun zh hzh ↦
    mul_neg_of_pos_of_neg hα_pos (hu'_neg _ (hmem_inv zh hzh))
  have huhat_fr : ∀ zh ∈ frontier Ωhat, uhat zh = 0 := fun zh hzh ↦ by
    dsimp only [uhat]; rw [hu'_fr _ (hfr_inv zh hzh), mul_zero]
  have huhat_pd :
      ∀ zh ∈ Ωhat, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ uhat) zh v, v⟫_ℝ :=
    fun zh hzh v hv ↦ by
      have h1 := (htrans zh (hmem_inv zh hzh)).2.2.1 (L.symm v)
      rw [L.apply_symm_apply] at h1
      change 0 < ⟪fderiv ℝ (∇ uhat) zh v, v⟫_ℝ
      rw [h1]
      exact mul_pos hα_pos (hu'_pd _ (hmem_inv zh hzh) (L.symm v) fun h0 ↦
        hv (by simpa using congrArg L h0))
  have huhat_pde : ∀ zh ∈ Ωhat,
      (-uhat zh) ^ (n + 2) * (fderiv ℝ (∇ uhat) zh).det = Real.exp (ghat zh) :=
    fun zh hzh ↦ by
      have hz := hmem_inv zh hzh
      have hpde1 := (htrans zh hz).2.2.2
      change (-uhat zh) ^ (n + 2) * (fderiv ℝ (∇ uhat) zh).det = Real.exp (ghat zh)
      rw [hpde1, hu'_pde _ hz, hu_pde _ (hQ_maps _ hz)]
      have hα_pow : α ^ (2 * n + 2) = J ^ 2 * s₀ ^ 2 := by
        simp only [α]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hJ_pos hs₀_pos).le]
        have hexp : 1 / ((n : ℝ) + 1) * ((2 * n + 2 : ℕ) : ℝ) = 2 := by
          push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
        rw [hexp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
      have hJ_sq : L.toContinuousLinearMap.det ^ 2 = J ^ 2 := (sq_abs _).symm
      have hcoef :
          α ^ (2 * n + 2) * (L.toContinuousLinearMap.det ^ 2)⁻¹ * s₀⁻¹ ^ 2 = 1 := by
        rw [hα_pow, hJ_sq]; field_simp [hJ_pos.ne', hs₀_pos.ne']
      have hF_pos : 0 < D.F₀ (Q (L.symm (zh - b))) := by
        have h1 := hF_low _ (subset_closure (hQ_maps _ hz))
        rw [hF_eq _ (hQ_maps _ hz)] at h1
        exact lt_of_lt_of_le hc_F h1
      have hexp_eq : Real.exp (ghat zh) = (D.F₀ (Q (L.symm (zh - b)))) ^ (1 - t) := by
        dsimp only [ghat]
        rw [hF_eq _ (hQ_maps _ hz), Real.rpow_def_of_pos hF_pos, mul_comm]
      rw [hexp_eq]
      calc α ^ (2 * n + 2) * (L.toContinuousLinearMap.det ^ 2)⁻¹ *
            (s₀⁻¹ ^ 2 * (D.F₀ (Q (L.symm (zh - b)))) ^ (1 - t))
          = (α ^ (2 * n + 2) * (L.toContinuousLinearMap.det ^ 2)⁻¹ * s₀⁻¹ ^ 2) *
              (D.F₀ (Q (L.symm (zh - b)))) ^ (1 - t) := by ring
        _ = (D.F₀ (Q (L.symm (zh - b)))) ^ (1 - t) := by rw [hcoef, one_mul]
  have hghat_bnd : ∀ zh ∈ Ωhat, |ghat zh| ≤ M_g0 := fun zh hzh ↦ by
    dsimp only [ghat]
    rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
    have h1 := hlog0 _ (subset_closure (hQ_maps _ (hmem_inv zh hzh)))
    calc (1 - t) * |Real.log (F_ext (Q (L.symm (zh - b))))| ≤ 1 * M_g0 :=
          mul_le_mul (by linarith [ht.1]) h1 (abs_nonneg _) zero_le_one
      _ = M_g0 := one_mul _
  have hb_mem : b ∈ Ωhat := ⟨0, h0_mem, by simp⟩
  have huhat_b : uhat b = -α := by
    dsimp only [uhat]; rw [sub_self, map_zero, hu'_0]; ring
  have hgrad_hat_b : ∇ uhat b = 0 := by
    have h1 := (htrans b (by rw [sub_self, map_zero]; exact h0_mem)).1
    change ∇ uhat b = _ at h1
    rw [sub_self, map_zero, hgrad'_0, map_zero, smul_zero] at h1
    exact h1
  have hhess_hat_b : ∀ v : E,
      ⟪fderiv ℝ (∇ uhat) b (L v), L v⟫_ℝ =
        α * s₀ * ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ := fun v ↦ by
    have h1 := (htrans b (by rw [sub_self, map_zero]; exact h0_mem)).2.2.1 v
    change ⟪fderiv ℝ (∇ uhat) b (L v), L v⟫_ℝ = _ at h1
    rw [sub_self, map_zero, hhess'_0 v] at h1
    linarith
  -- Apply barrier/sublevel package, `ghat` `C¹`/`C²` bounds, and Pogorelov estimate at `b`.
  obtain ⟨hα_ge_cmin, huhat_low, hball_sublevel, hgrad_sublevel⟩ :=
    normalized_barrier_and_sublevel hn hΩhat_open hΩhat_conv hK_pos hMg0 hball_sub hsub_ball
      hb_mem huhat_cont huhat_cd huhat_neg huhat_fr huhat_pd huhat_pde hghat_bnd huhat_b
      hgrad_hat_b
  obtain ⟨hghat_cd, hghat_C12⟩ := ghat_C1_C2_bounds_at_point hΩhat_open hU_open hU_sub
    hr₁_pos hc_F hMF1 hMF2 hRD ht hD_ball hF_cd hF_low hlog1 hlog2 hmem_inv hlam_pos hQ_maps
  let U : Set E := {zh ∈ Ωhat | uhat zh < -(c_min / 2)}
  have hU_open' : IsOpen U :=
    huhat_cd.continuousOn.isOpen_inter_preimage hΩhat_open isOpen_Iio
  have hU_bdd : Bornology.IsBounded U := hΩhat_bdd.subset fun _ h ↦ h.1
  have hcl_U_le : ∀ zh ∈ closure U, uhat zh ≤ -(c_min / 2) := fun zh hzh ↦ by
    have hsub : U ⊆ closure Ωhat ∩ uhat ⁻¹' Iic (-(c_min / 2)) :=
      fun y hy ↦ ⟨subset_closure hy.1, hy.2.le⟩
    have hclosed : IsClosed (closure Ωhat ∩ uhat ⁻¹' Iic (-(c_min / 2))) :=
      huhat_cont.preimage_isClosed_of_isClosed isClosed_closure
        (isClosed_Iic (a := -(c_min / 2)))
    exact (hclosed.closure_eq ▸ closure_mono hsub hzh).2
  have hU_cl : closure U ⊆ Ωhat := fun zh hzh ↦ by
    by_contra hzh_not
    have hfr : zh ∈ frontier Ωhat :=
      ⟨closure_mono (fun _ (hy : _ ∈ U) ↦ hy.1) hzh, by rwa [hΩhat_open.interior_eq]⟩
    linarith [huhat_fr zh hfr, hcl_U_le zh hzh]
  have huhat_fr_U : ∀ zh ∈ frontier U, uhat zh = -(c_min / 2) := fun zh hzh ↦ by
    have hle := hcl_U_le zh hzh.1
    have hnot : zh ∉ U := by simpa [hU_open'.interior_eq] using hzh.2
    have hge : -(c_min / 2) ≤ uhat zh := by
      by_contra hlt; push Not at hlt; exact hnot ⟨hU_cl hzh.1, hlt⟩
    linarith
  have hb_U : b ∈ U := ⟨hb_mem, by linarith [huhat_b, hα_ge_cmin]⟩
  have hhess_b_up :
      ∀ v : E, ⟪fderiv ℝ (∇ uhat) b v, v⟫_ℝ ≤ Λ_hat * ‖v‖ ^ 2 := fun v ↦ by
    have hpog := pogorelov_hessian_bound_of_chengYauPDE hn hΩhat_open hU_open' hU_bdd hU_cl
      huhat_cd hghat_cd (half_pos hc_min_pos).le hM_max_pos.le hM₁_nn hMg1_nn hMg2_nn
      (fun _ hy ↦ hy.2) huhat_fr_U (fun y hy ↦ huhat_pd y hy.1) (fun y hy ↦ huhat_pde y hy.1)
      (fun y hy ↦ by linarith [huhat_low y hy.1])
      (fun y hy ↦ hgrad_sublevel y hy.1 hy.2)
      (fun y hy ↦ (hghat_C12 y hy.1 (hball_sublevel y hy.1 hy.2)).1)
      (fun y hy ↦ (hghat_C12 y hy.1 (hball_sublevel y hy.1 hy.2)).2)
      b hb_U v
    have hcoeff : (c_min / 2) ^ 2 ≤ (-uhat b - c_min / 2) ^ 2 := by
      have h1 : c_min / 2 ≤ -uhat b - c_min / 2 := by linarith [huhat_b, hα_ge_cmin]
      nlinarith
    have hnn : 0 ≤ ⟪fderiv ℝ (∇ uhat) b v, v⟫_ℝ := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (huhat_pd b hb_mem v hv).le
    have hmul := (mul_le_mul_of_nonneg_right hcoeff hnn).trans hpog
    have hdiv := (le_div_iff₀' (sq_pos_of_pos (half_pos hc_min_pos))).mpr hmul
    simpa only [Λ_hat, mul_div_right_comm] using hdiv
  -- Chart-radius estimate on `‖L (S e)‖` and cancellation of `s₀²`.
  intro e
  by_cases he : e = 0
  · subst he; simp
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  let e₁ : E := ‖e‖⁻¹ • e
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ he_pos.ne']
  let v₁ : E := D.chartInvSqrt x₀ e₁
  let y_pos : E := D.chartMap x₀ (r₀.val • e₁)
  let y_neg : E := D.chartMap x₀ (-(r₀.val • e₁))
  have hy_pos_mem : y_pos ∈ D.domain := r₀.mapsTo x₀ hx₀ (by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg r₀.pos.le, he₁_norm,
      mul_one]; linarith [r₀.pos])
  have hy_neg_mem : y_neg ∈ D.domain := r₀.mapsTo x₀ hx₀ (by
    rw [mem_closedBall, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg r₀.pos.le,
      he₁_norm, mul_one]; linarith [r₀.pos])
  have hw_p : 0 < w y_pos := hw_pos y_pos (subset_closure hy_pos_mem)
  have hw_n : 0 < w y_neg := hw_pos y_neg (subset_closure hy_neg_mem)
  have hw_sum : w y_pos + w y_neg = 2 * s₀ := by
    simp only [w, y_pos, y_neg, chartMap_eq, map_neg, map_smul, add_sub_cancel_left,
      inner_neg_right]
    ring
  have hw_p_lt : w y_pos < 2 * s₀ := by linarith
  have hLv₁_le : ‖L v₁‖ ≤ (4 * K / r₀.val) * s₀ := by
    have hP_mem : L (P y_pos) + b ∈ Ωhat := ⟨P y_pos, ⟨y_pos, hy_pos_mem, rfl⟩, rfl⟩
    have hLP_le : ‖L (P y_pos)‖ ≤ 2 * K := by
      have h1 : ‖L (P y_pos) + b‖ < K := by
        simpa only [mem_ball, dist_zero_right] using hsub_ball hP_mem
      have h2 : ‖b‖ < K := by simpa only [mem_ball, dist_zero_right] using hsub_ball hb_mem
      have h3 : L (P y_pos) = (L (P y_pos) + b) - b := by abel
      rw [h3]; linarith [norm_sub_le (L (P y_pos) + b) b]
    have hP_eq : P y_pos = (r₀.val / w y_pos) • v₁ := by
      simp only [P, y_pos, chartMap_eq, map_smul, add_sub_cancel_left, smul_smul, v₁,
        div_eq_inv_mul]
    rw [hP_eq, map_smul, norm_smul, Real.norm_of_nonneg (div_pos r₀.pos hw_p).le] at hLP_le
    have hmul : r₀.val * ‖L v₁‖ ≤ 2 * K * w y_pos := by
      have h1 := mul_le_mul_of_nonneg_right hLP_le hw_p.le
      rw [mul_assoc, mul_comm ‖L v₁‖, ← mul_assoc, div_mul_cancel₀ _ hw_p.ne'] at h1
      linarith
    have hmul2 : r₀.val * ‖L v₁‖ ≤ 4 * K * s₀ := by nlinarith [hK_pos]
    have hdiv := (le_div_iff₀' r₀.pos).mpr hmul2
    linarith [show 4 * K * s₀ / r₀.val = (4 * K / r₀.val) * s₀ by ring]
  have hunit_bound : (-u x₀)⁻¹ * ⟪fderiv ℝ (∇ u) x₀ v₁, v₁⟫_ℝ ≤ Lam₂ := by
    have h1 := hhess_b_up (L v₁)
    rw [hhess_hat_b v₁] at h1
    have h2 : ‖L v₁‖ ^ 2 ≤ ((4 * K / r₀.val) * s₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hLv₁_le 2
    have h3 : α * s₀ * ⟪fderiv ℝ (∇ u) x₀ v₁, v₁⟫_ℝ ≤
        Λ_hat * ((4 * K / r₀.val) ^ 2 * s₀ ^ 2) := by
      calc α * s₀ * ⟪fderiv ℝ (∇ u) x₀ v₁, v₁⟫_ℝ
          ≤ Λ_hat * ‖L v₁‖ ^ 2 := h1
        _ ≤ Λ_hat * ((4 * K / r₀.val) * s₀) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 hΛ_hat_pos.le
        _ = Λ_hat * ((4 * K / r₀.val) ^ 2 * s₀ ^ 2) := by ring
    have h4 : c_min * s₀ ^ 2 * ((-u x₀)⁻¹ * ⟪fderiv ℝ (∇ u) x₀ v₁, v₁⟫_ℝ) ≤
        Λ_hat * (4 * K / r₀.val) ^ 2 * s₀ ^ 2 := by
      have hnn : 0 ≤ (-u x₀)⁻¹ * ⟪fderiv ℝ (∇ u) x₀ v₁, v₁⟫_ℝ := by
        by_cases hv : v₁ = 0
        · simp [hv]
        · exact mul_nonneg (inv_pos.mpr hs₀_pos).le (hu_pd x₀ hx₀ v₁ hv).le
      have hlhs : α * s₀ * ⟪fderiv ℝ (∇ u) x₀ v₁, v₁⟫_ℝ =
          α * s₀ ^ 2 * ((-u x₀)⁻¹ * ⟪fderiv ℝ (∇ u) x₀ v₁, v₁⟫_ℝ) := by
        change α * s₀ * ⟪fderiv ℝ (∇ u) x₀ v₁, v₁⟫_ℝ =
          α * s₀ ^ 2 * (s₀⁻¹ * ⟪fderiv ℝ (∇ u) x₀ v₁, v₁⟫_ℝ)
        field_simp [hs₀_pos.ne']
      rw [hlhs] at h3
      have hcm : c_min * s₀ ^ 2 ≤ α * s₀ ^ 2 :=
        mul_le_mul_of_nonneg_right hα_ge_cmin (sq_nonneg s₀)
      exact (mul_le_mul_of_nonneg_right hcm hnn).trans (by linarith)
    have hcs2 : 0 < c_min * s₀ ^ 2 := mul_pos hc_min_pos (sq_pos_of_pos hs₀_pos)
    have hdiv := (le_div_iff₀' hcs2).mpr h4
    have hrhs : Λ_hat * (4 * K / r₀.val) ^ 2 * s₀ ^ 2 / (c_min * s₀ ^ 2) = Lam₂ := by
      dsimp only [Lam₂]; field_simp [hc_min_pos.ne', hs₀_pos.ne']
    linarith
  have he_eq : e = ‖e‖ • e₁ := by simp [e₁, smul_smul, mul_inv_cancel₀ he_pos.ne']
  rw [he_eq, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_norm, he₁_norm, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left hunit_bound (sq_nonneg ‖e‖)]

/-- **Uniform two-sided Blaschke metric `C²` equivalence along the continuity path.**
Assuming `1 ≤ n` and `hr₀ : D.IsUniformChartRadius r₀`, there exist `0 < lam₂ ≤ Lam₂`
depending only on `(D, r₀)` such that every smooth strictly convex solution `u` of
`(-u)^(n+2) det(D²u) = F₀^(1-t)` (`t ∈ [0, 1]`) vanishing on `frontier D.domain` satisfies
`lam₂ * g₀(x)(w, w) ≤ (-u x)⁻¹ * ⟪D²u(x) w, w⟫ ≤ Lam₂ * g₀(x)(w, w)`. -/
theorem uniform_blaschkeMetric_bounds_of_continuityPDE (hn : 1 ≤ n)
    (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (_hr₀ : D.IsUniformChartRadius r₀) :
    ∃ lam₂ Lam₂ : ℝ, 0 < lam₂ ∧ lam₂ ≤ Lam₂ ∧
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ∀ (u : E → ℝ),
        ContinuousOn u (closure D.domain) →
        ContDiffOn ℝ ∞ u D.domain →
        (∀ x ∈ D.domain, u x < 0) →
        (∀ x ∈ frontier D.domain, u x = 0) →
        (∀ x ∈ D.domain, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ) →
        (∀ x ∈ D.domain,
          (-u x) ^ (n + 2) * (fderiv ℝ (∇ u) x).det = (D.F₀ x) ^ (1 - t)) →
        ∀ x ∈ D.domain, ∀ w : E,
          lam₂ * ⟪D.blaschkeMetric x w, w⟫_ℝ ≤
            (-u x)⁻¹ * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ∧
          (-u x)⁻¹ * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ≤
            Lam₂ * ⟪D.blaschkeMetric x w, w⟫_ℝ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := uniform_C0_bound_of_continuityPDE D
  obtain ⟨U_F, F_ext, c_F, C_F, hU_open, hU_sub, hF_cd, hc_F, hF_eq, hF_bnd⟩ :=
    D.exists_F₀_smooth_and_bounds
  obtain ⟨x_ne, hx_ne⟩ := D.nonempty
  have hC_F : 0 < C_F := lt_of_lt_of_le hc_F ((hF_bnd x_ne (subset_closure hx_ne)).1.trans
    (hF_bnd x_ne (subset_closure hx_ne)).2)
  obtain ⟨R₀, hR₀⟩ := D.bounded.subset_ball (0 : E)
  let R_D : ℝ := max R₀ 1
  have hRD : 0 < R_D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD_ball : D.domain ⊆ ball (0 : E) R_D := hR₀.trans (ball_subset_ball (le_max_left _ _))
  let U_pos : Set E := U_F ∩ {x : E | 0 < F_ext x}
  have hU_pos_open : IsOpen U_pos := hF_cd.continuousOn.isOpen_inter_preimage hU_open isOpen_Ioi
  have hU_pos_sub : closure D.domain ⊆ U_pos := fun x hx ↦
    ⟨hU_sub hx, lt_of_lt_of_le hc_F (hF_bnd x hx).1⟩
  let logF : E → ℝ := fun x ↦ Real.log (F_ext x)
  have hlogF_cd : ContDiffOn ℝ ∞ logF U_pos := fun x hx ↦
    ((hF_cd.contDiffAt (hU_open.mem_nhds hx.1)).log hx.2.ne').contDiffWithinAt
  have hlogF_cont0 : ContinuousOn logF (closure D.domain) :=
    hlogF_cd.continuousOn.mono hU_pos_sub
  have hlogF_cont1 : ContinuousOn (fderiv ℝ logF) (closure D.domain) :=
    (hlogF_cd.continuousOn_fderiv_of_isOpen hU_pos_open (by simp)).mono hU_pos_sub
  have hlogF_cont2 : ContinuousOn (iteratedFDeriv ℝ 2 logF) (closure D.domain) := by
    have h1 := hlogF_cd.continuousOn_iteratedFDerivWithin (m := 2) (by simp)
      hU_pos_open.uniqueDiffOn
    refine (h1.mono hU_pos_sub).congr fun x hx ↦ ?_
    exact (iteratedFDerivWithin_of_isOpen 2 hU_pos_open (hU_pos_sub hx)).symm
  obtain ⟨M₀', hM₀'⟩ := D.isCompact_closure_domain.exists_bound_of_continuousOn hlogF_cont0
  obtain ⟨M₁', hM₁'⟩ := D.isCompact_closure_domain.exists_bound_of_continuousOn hlogF_cont1
  obtain ⟨M₂', hM₂'⟩ := D.isCompact_closure_domain.exists_bound_of_continuousOn hlogF_cont2
  let M_g0 : ℝ := max M₀' 0
  let M_F1 : ℝ := max M₁' 0
  let M_F2 : ℝ := max M₂' 0
  have hMg0 : 0 ≤ M_g0 := le_max_right _ _
  have hMF1 : 0 ≤ M_F1 := le_max_right _ _
  have hMF2 : 0 ≤ M_F2 := le_max_right _ _
  have hlog0 : ∀ x ∈ closure D.domain, |logF x| ≤ M_g0 := fun x hx ↦
    ((Real.norm_eq_abs (logF x)).symm.trans_le (hM₀' x hx)).trans (le_max_left _ _)
  have hlog1 : ∀ x ∈ closure D.domain, ‖fderiv ℝ logF x‖ ≤ M_F1 := fun x hx ↦
    (hM₁' x hx).trans (le_max_left _ _)
  have hlog2 :
      ∀ x ∈ closure D.domain, ‖iteratedFDeriv ℝ 2 logF x‖ ≤ M_F2 := fun x hx ↦
    (hM₂' x hx).trans (le_max_left _ _)
  let K := simplexOuterRadius n
  let c_min := Real.exp (-M_g0 / (2 * (n : ℝ) + 2))
  let M_max := Real.exp (M_g0 / (2 * (n : ℝ) + 2)) * K ^ ((n : ℝ) / ((n : ℝ) + 1))
  let r₁ := sublevelMargin n K (c_min * c_min / 2)
  let M₁ := M_max / r₁
  let M_g1 := M_F1 * (6 * R_D / r₁)
  let M_g2 := M_F2 * (6 * R_D / r₁) ^ 2 + (2 / r₁) * M_F1 * (6 * R_D / r₁)
  let Λ_hat := pogorelovConst n M_max M₁ M_g1 M_g2 / (c_min / 2) ^ 2
  let Lam₂ := (Λ_hat / c_min) * (4 * K / r₀.val) ^ 2
  have hK_pos : 0 < K := simplexOuterRadius_pos n
  have hc_min_pos : 0 < c_min := Real.exp_pos _
  have hr₁_pos : 0 < r₁ := sublevelMargin_pos hK_pos (by positivity)
  have hΛ_hat_pos : 0 < Λ_hat := by
    dsimp only [Λ_hat]
    have hp : 0 < pogorelovConst n M_max M₁ M_g1 M_g2 := by rw [pogorelovConst_def]; positivity
    positivity
  have hLam₂_pos : 0 < Lam₂ := by
    have := r₀.pos; dsimp only [Lam₂]; positivity
  let d_min : ℝ := Real.exp (-C₀ * (2 * (n : ℝ) + 2)) * min 1 C_F⁻¹
  have hd_min_pos : 0 < d_min :=
    mul_pos (Real.exp_pos _) (lt_min zero_lt_one (inv_pos.mpr hC_F))
  let lam₂ : ℝ := min (d_min / Lam₂ ^ (n - 1)) Lam₂
  have hlam₂_pos : 0 < lam₂ := lt_min (div_pos hd_min_pos (pow_pos hLam₂_pos _)) hLam₂_pos
  have hlam₂_le : lam₂ ≤ Lam₂ := min_le_right _ _
  refine ⟨lam₂, Lam₂, hlam₂_pos, hlam₂_le,
    fun t ht u hu_cont hu_cd hu_neg hu_fr hu_pd hu_pde x hx ↦ ?_⟩
  have hup_chart := blaschkeMetric_upper_at_point hn D r₀ hU_open hU_sub hF_cd hc_F hF_eq
    (fun y hy ↦ (hF_bnd y hy).1) hMg0 hMF1 hMF2 hRD hD_ball hlog0 hlog1 hlog2
    ht hu_cont hu_cd hu_neg hu_fr hu_pd hu_pde hx
  let S : E →L[ℝ] E := D.chartInvSqrt x
  have hS_sym : S.toLinearMap.IsSymmetric :=
    isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx) (D.posDef_blaschkeMetric hx)
  have hS_pd : ∀ v : E, v ≠ 0 → 0 < ⟪S v, v⟫_ℝ :=
    posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx) (D.posDef_blaschkeMetric hx)
  have hS_unit : IsUnit S := isUnit_of_forall_inner_pos hS_pd
  have hS_inj : Function.Injective S := fun v₁ v₂ h12 ↦ by
    let Sinv : E →L[ℝ] E := Ring.inverse S
    have h1 : Sinv (S v₁) = Sinv (S v₂) := congrArg Sinv h12
    have hinv : Sinv * S = 1 := Ring.inverse_mul_cancel S hS_unit
    have h2 : ∀ v : E, Sinv (S v) = v := fun v ↦ by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hinv v
    rwa [h2 v₁, h2 v₂] at h1
  let H_u : E →L[ℝ] E := (-u x)⁻¹ • fderiv ℝ (∇ u) x
  let A : E →L[ℝ] E := S ∘L H_u ∘L S
  have hA_inner : ∀ e : E,
      ⟪A e, e⟫_ℝ = (-u x)⁻¹ * ⟪fderiv ℝ (∇ u) x (S e), S e⟫_ℝ := fun e ↦ by
    change ⟪S (H_u (S e)), e⟫_ℝ = _
    have hs := hS_sym (H_u (S e)) e
    change ⟪S (H_u (S e)), e⟫_ℝ = ⟪H_u (S e), S e⟫_ℝ at hs
    rw [hs]; simp [H_u, real_inner_smul_left]
  have hA_sym : A.toLinearMap.IsSymmetric := fun v₁ v₂ ↦ by
    change ⟪S (H_u (S v₁)), v₂⟫_ℝ = ⟪v₁, S (H_u (S v₂))⟫_ℝ
    have hs1 := hS_sym (H_u (S v₁)) v₂
    have hs2 := hS_sym v₁ (H_u (S v₂))
    change ⟪S (H_u (S v₁)), v₂⟫_ℝ = ⟪H_u (S v₁), S v₂⟫_ℝ at hs1
    change ⟪S v₁, H_u (S v₂)⟫_ℝ = ⟪v₁, S (H_u (S v₂))⟫_ℝ at hs2
    rw [hs1, ← hs2]
    have hHu_sym : H_u.toLinearMap.IsSymmetric := fun a b ↦ by
      have hsym_u := isSymmetric_fderiv_gradient_of_contDiffOn D.isOpen_domain
        (hu_cd.of_le (by simp)) hx a b
      change ⟪fderiv ℝ (∇ u) x a, b⟫_ℝ = ⟪a, fderiv ℝ (∇ u) x b⟫_ℝ at hsym_u
      change ⟪(-u x)⁻¹ • fderiv ℝ (∇ u) x a, b⟫_ℝ =
        ⟪a, (-u x)⁻¹ • fderiv ℝ (∇ u) x b⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right, hsym_u]
    exact hHu_sym (S v₁) (S v₂)
  have hA_pd : ∀ e : E, e ≠ 0 → 0 < ⟪A e, e⟫_ℝ := fun e he ↦ by
    rw [hA_inner e]
    exact mul_pos (inv_pos.mpr (neg_pos.mpr (hu_neg x hx)))
      (hu_pd x hx (S e) fun h0 ↦ he (hS_inj (h0.trans (map_zero S).symm)))
  have hA_up : ∀ e : E, ⟪A e, e⟫_ℝ ≤ Lam₂ * ‖e‖ ^ 2 := fun e ↦ by
    rw [hA_inner e]; exact hup_chart e
  -- Determinant lower bound `d_min ≤ A.det`.
  have hA_det : d_min ≤ A.det := by
    have hS_det_sq : S.det ^ 2 * (D.blaschkeMetric x).det = 1 := by
      have hcomp := posDefInvSqrt_comp_self_comp_posDefInvSqrt
        (D.isSymmetric_blaschkeMetric hx) (D.posDef_blaschkeMetric hx)
      have hdet1 : (S ∘L D.blaschkeMetric x ∘L S).det = 1 := by
        change (posDefInvSqrt (D.blaschkeMetric x) ∘L D.blaschkeMetric x ∘L
          posDefInvSqrt (D.blaschkeMetric x)).det = 1
        rw [hcomp]; exact LinearMap.det_id
      have hdet2 :
          (S.toLinearMap.comp ((D.blaschkeMetric x).toLinearMap.comp S.toLinearMap)).det = 1 :=
        hdet1
      rw [LinearMap.det_comp, LinearMap.det_comp] at hdet2
      change S.det * ((D.blaschkeMetric x).det * S.det) = 1 at hdet2
      linarith [show S.det ^ 2 * (D.blaschkeMetric x).det =
        S.det * ((D.blaschkeMetric x).det * S.det) by ring]
    have hdet_A : A.det = S.det ^ 2 * H_u.det := by
      change (S.toLinearMap.comp (H_u.toLinearMap.comp S.toLinearMap)).det = _
      rw [LinearMap.det_comp, LinearMap.det_comp]
      change S.det * (H_u.det * S.det) = S.det ^ 2 * H_u.det; ring
    have hdet_Hu : H_u.det = ((-u x)⁻¹) ^ (2 * n + 2) * (D.F₀ x) ^ (1 - t) := by
      have h1 : H_u.det = ((-u x)⁻¹) ^ n * (fderiv ℝ (∇ u) x).det := by
        change ((-u x)⁻¹ • fderiv ℝ (∇ u) x).toLinearMap.det = _
        rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
      have hnu_pos : 0 < -u x := neg_pos.mpr (hu_neg x hx)
      have hpde := hu_pde x hx
      rw [h1]
      have hdet_u :
          (fderiv ℝ (∇ u) x).det = ((-u x)⁻¹) ^ (n + 2) * (D.F₀ x) ^ (1 - t) := by
        rw [inv_pow]
        have hne : (-u x) ^ (n + 2) ≠ 0 := pow_ne_zero _ hnu_pos.ne'
        field_simp [hne]; linarith
      rw [hdet_u, ← mul_assoc, ← pow_add]
      congr 2; omega
    have hdet_bm : (D.blaschkeMetric x).det = ((-D.u₀ x)⁻¹) ^ (2 * n + 2) * D.F₀ x := by
      have h1 :
          (D.blaschkeMetric x).det = ((-D.u₀ x)⁻¹) ^ n * (fderiv ℝ (∇ D.u₀) x).det := by
        change ((-D.u₀ x)⁻¹ • fderiv ℝ (∇ D.u₀) x).toLinearMap.det = _
        rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
      have hnu₀_pos : 0 < -D.u₀ x := D.neg_u₀_pos_of_mem hx
      have hpde₀ : (-D.u₀ x) ^ (n + 2) * (fderiv ℝ (∇ D.u₀) x).det = D.F₀ x := rfl
      rw [h1]
      have hdet_u₀ :
          (fderiv ℝ (∇ D.u₀) x).det = ((-D.u₀ x)⁻¹) ^ (n + 2) * D.F₀ x := by
        rw [inv_pow]
        have hne : (-D.u₀ x) ^ (n + 2) ≠ 0 := pow_ne_zero _ hnu₀_pos.ne'
        field_simp [hne]; linarith
      rw [hdet_u₀, ← mul_assoc, ← pow_add]
      congr 2; omega
    have hF_x := hF_bnd x (subset_closure hx)
    rw [hF_eq x hx] at hF_x
    have hF_pos : 0 < D.F₀ x := lt_of_lt_of_le hc_F hF_x.1
    have hnu_pos : 0 < -u x := neg_pos.mpr (hu_neg x hx)
    have hnu₀_pos : 0 < -D.u₀ x := D.neg_u₀_pos_of_mem hx
    have hA_formula : A.det = ((-D.u₀ x) / (-u x)) ^ (2 * n + 2) * (D.F₀ x) ^ (-t) := by
      have hS2 : S.det ^ 2 = (D.blaschkeMetric x).det⁻¹ := eq_inv_of_mul_eq_one_left hS_det_sq
      rw [hdet_A, hS2, hdet_bm, hdet_Hu]
      have hsplit : (D.F₀ x) ^ (1 - t) = (D.F₀ x) ^ (-t) * D.F₀ x := by
        calc (D.F₀ x) ^ (1 - t) = (D.F₀ x) ^ (-t + 1) := by ring_nf
          _ = (D.F₀ x) ^ (-t) * (D.F₀ x) ^ (1 : ℝ) := Real.rpow_add hF_pos _ _
          _ = (D.F₀ x) ^ (-t) * D.F₀ x := by rw [Real.rpow_one]
      rw [hsplit, div_pow, inv_pow, inv_pow]
      field_simp [hF_pos.ne', hnu_pos.ne', hnu₀_pos.ne']
    rw [hA_formula]
    have hratio_ge : Real.exp (-C₀) ≤ (-D.u₀ x) / (-u x) := by
      have hhi := (hC₀ t ht u hu_cont hu_cd hu_neg hu_fr hu_pd hu_pde x hx).2
      rw [le_div_iff₀ hnu_pos, Real.exp_neg]
      have h1 := mul_le_mul_of_nonneg_left hhi (inv_pos.mpr (Real.exp_pos C₀)).le
      rwa [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos C₀).ne', one_mul] at h1
    have hratio_pow :
        Real.exp (-C₀ * (2 * (n : ℝ) + 2)) ≤ ((-D.u₀ x) / (-u x)) ^ (2 * n + 2) := by
      have hexp_pow : Real.exp (-C₀) ^ (2 * n + 2) = Real.exp (-C₀ * (2 * (n : ℝ) + 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [← hexp_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hratio_ge _
    have hFt_ge : min 1 C_F⁻¹ ≤ (D.F₀ x) ^ (-t) :=
      (rpow_neg_mem_Icc_bounds hc_F hF_x.1 hF_x.2 ht).1
    exact mul_le_mul hratio_pow hFt_ge (lt_min zero_lt_one (inv_pos.mpr hC_F)).le
      (pow_nonneg (div_nonneg hnu₀_pos.le hnu_pos.le) _)
  have hA_low : ∀ e : E, lam₂ * ‖e‖ ^ 2 ≤ ⟪A e, e⟫_ℝ := fun e ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ‖e‖)).trans
      (hessian_lower_bound_of_upper_and_det hn hA_sym hA_pd hLam₂_pos hA_up hd_min_pos hA_det e)
  intro w
  let e : E := (Ring.inverse S : E →L[ℝ] E) w
  have hSe : S e = w := by
    have hinv : S * Ring.inverse S = 1 := Ring.mul_inverse_cancel S hS_unit
    simpa [e, ContinuousLinearMap.mul_def] using DFunLike.congr_fun hinv w
  have he_sq : ‖e‖ ^ 2 = ⟪D.blaschkeMetric x w, w⟫_ℝ := by
    rw [← hSe]
    exact (inner_self_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx)
      (D.posDef_blaschkeMetric hx) e).symm
  have h1 := hA_low e
  have h2 := hA_up e
  rw [hA_inner e, hSe, he_sq] at h1 h2
  exact ⟨h1, h2⟩

end MainC0C2Estimates

end TauCeti
