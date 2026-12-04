/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PLaplaceDiv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic

import PaperLib.Analysis.Real.PosPartTaylor
import PaperLib.Geometry.Riemannian.SaloffCoste.DistanceCutoff
import PaperLib.Geometry.Riemannian.SaloffCoste.LocalPoincare
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Excess Comparison and Global Excess-Vanishing for the Linearized `p`-Laplacian

Formalization under standard Lean axioms of the pointwise second-order chain rule
(`linearizedPLaplaceDiv_comp`), shifted-power excess comparison
(`linearizedPLaplaceDiv_sub_rpow_ge`), global excess-vanishing theorem
(`norm_sq_mgradient_le_of_linearizedPLaplaceDiv_excess_ge`), and Euclidean witnesses for the
divergence-form linearized `p`-Laplacian `ℒ_w`.

## Main declarations
* `Manifold.linearizedPLaplaceDiv_comp`
* `Manifold.linearizedPLaplaceDiv_sub_rpow_ge`
* `Manifold.norm_sq_mgradient_le_of_linearizedPLaplaceDiv_excess_ge`
* `Manifold.linearizedPLaplaceDiv_sub_rpow_ge_euclideanSpace_witness`
* `Manifold.norm_sq_mgradient_le_euclideanSpace_witness`
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Manifold

open TauCeti TauCeti.Manifold

/-! ### 1. Pointwise chain rule and excess comparison for `linearizedPLaplaceDiv` -/

section PointwiseExcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Second-order chain rule for the divergence-form linearized `p`-Laplacian:
at a `C²` point `x` of `w` and `u` with `∇w(x) ≠ 0`, if `φ` is differentiable with derivative `φ'`
near `u(x)` and `φ'` has derivative `φ''` at `u(x)`, then
`ℒ_w(φ ∘ u)(x) = φ'' * ‖∇w(x)‖ ^ (p - 2) * ⟪𝒜_w(∇u(x)), ∇u(x)⟫ + φ'(u(x)) * ℒ_w(u)(x)`. -/
theorem linearizedPLaplaceDiv_comp (p : ℝ) {w u : M → ℝ} {φ φ' : ℝ → ℝ} {φ'' : ℝ} {x : M}
    (hw : ContMDiffAt I 𝓘(ℝ) 2 w x) (hg : mgradient I w x ≠ 0) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hφ₁ : ∀ᶠ t in 𝓝 (u x), HasDerivAt φ (φ' t) t) (hφ₂ : HasDerivAt φ' φ'' (u x)) :
    linearizedPLaplaceDiv I p w (fun z ↦ φ (u z)) x =
      φ'' * (‖mgradient I w x‖ ^ 2) ^ (p / 2 - 1) *
        inner ℝ (linearizedPLaplaceTensor I p w x (mgradient I u x)) (mgradient I u x) +
      φ' (u x) * linearizedPLaplaceDiv I p w u x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  set X : (z : M) → TangentSpace I z := linearizedPLaplaceFlux I p w u
  set h : M → ℝ := fun z ↦ φ' (u z)
  have hX_md : MDiffAt (T% X) x :=
    (contMDiffAt_linearizedPLaplaceFlux I (n := 1) p hw hu hg).mdifferentiableAt one_ne_zero
  have hu_md : MDifferentiableAt I 𝓘(ℝ) u x := hu.mdifferentiableAt (by norm_num)
  have hh_md : MDifferentiableAt I 𝓘(ℝ) h x := hφ₂.differentiableAt.comp_mdifferentiableAt hu_md
  have hflux_ev : linearizedPLaplaceFlux I p w (fun z ↦ φ (u z)) =ᶠ[𝓝 x] h • X := by
    filter_upwards [hu.continuousAt.eventually hφ₁,
      hu.eventually_mdifferentiableAt (by norm_num)] with z hzφ hzu
    have hgc : mgradient I (fun y ↦ φ (u y)) z = h z • mgradient I u z :=
      mgradient_comp_hasDerivAt hzφ hzu
    change linearizedPLaplaceFlux I p w (fun y ↦ φ (u y)) z = h z • X z
    rw [linearizedPLaplaceFlux_def, hgc, linearizedPLaplaceTensor_smul, smul_comm,
      ← linearizedPLaplaceFlux_def]
  have hfl_md : MDiffAt (T% (linearizedPLaplaceFlux I p w (fun z ↦ φ (u z)))) x :=
    (hh_md.smul_section hX_md).congr_of_eventuallyEq (hflux_ev.mono fun z hz ↦ by
      change (⟨z, _⟩ : TangentBundle I M) = ⟨z, (h • X) z⟩; rw [hz])
  have hdiv : divergence I (linearizedPLaplaceFlux I p w (fun z ↦ φ (u z))) x =
      divergence I (h • X) x := by rw [divergence_def, divergence_def, (leviCivitaConnection I
    M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hfl_md (hh_md.smul_section hX_md)
    Filter.univ_mem hflux_ev]
  have hmv_h : mvfderiv I h x (X x) = φ'' * inner ℝ (mgradient I u x) (X x) := by
    have hcomp := mvfderiv_comp_apply_of_differentiableAt hφ₂.differentiableAt hu_md (X x)
    rw [hφ₂.hasFDerivAt.fderiv] at hcomp; simp only [Function.comp_def,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hcomp
    rw [hcomp, ← inner_mgradient, mul_comm]
  rw [linearizedPLaplaceDiv_def, hdiv, divergence_smul_function I h X x hh_md hX_md, hmv_h,
    ← linearizedPLaplaceDiv_def]
  have hcomm : inner ℝ (mgradient I u x) (X x) = inner ℝ (X x) (mgradient I u x) :=
    real_inner_comm _ _
  change h x * linearizedPLaplaceDiv I p w u x + φ'' * inner ℝ (mgradient I u x) (X x) = _
  rw [hcomm]; dsimp only [X, h]; rw [linearizedPLaplaceFlux_def, real_inner_smul_left]; ring

/-- **Pointwise excess comparison lemma.**
For `1 < p`, `1 ≤ α`, `0 ≤ y`, at any point `x` where `w` and `f(z) = ‖∇w(z)‖²` are `C²` with
`y < f(x)` (so `0 < f(x)` and `∇w(x) ≠ 0`),
`((f(x) - y) / f(x)) ^ (α - 1) * ℒ_w(f ^ α)(x) ≤ ℒ_w((f - y) ^ α)(x)`. -/
theorem linearizedPLaplaceDiv_sub_rpow_ge {p α y : ℝ} (hp : 1 < p) (hα : 1 ≤ α) (hy : 0 ≤ y)
    {w : M → ℝ} {x : M} (hw : ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 (fun z ↦ ‖mgradient I w z‖ ^ 2) x)
    (hfy : y < ‖mgradient I w x‖ ^ 2) :
    let f : M → ℝ := fun z ↦ ‖mgradient I w z‖ ^ 2
    ((f x - y) / f x) ^ (α - 1) * linearizedPLaplaceDiv I p w (fun z ↦ f z ^ α) x ≤
      linearizedPLaplaceDiv I p w (fun z ↦ (f z - y) ^ α) x := by
  intro f; have hfx_pos : 0 < f x := hy.trans_lt hfy; have hgx_pos : 0 < f x - y := sub_pos.mpr hfy
  have hgrad : mgradient I w x ≠ 0 := fun h0 ↦ by have : f x = 0 := (by simp [f, h0]); linarith
  set C : ℝ := f x ^ (p / 2 - 1) *
    inner ℝ (linearizedPLaplaceTensor I p w x (mgradient I f x)) (mgradient I f x)
  have hL1 : linearizedPLaplaceDiv I p w (fun z ↦ f z ^ α) x =
      α * (α - 1) * f x ^ (α - 2) * C + α * f x ^ (α - 1) * linearizedPLaplaceDiv I p w f x := by
    have h := linearizedPLaplaceDiv_comp p hw hgrad hf
      (by filter_upwards [isOpen_Ioi.mem_nhds hfx_pos] with t ht
          exact Real.hasDerivAt_rpow_const (p := α) (Or.inl (show (0 : ℝ) < t from ht).ne'))
      (by simpa only [mul_assoc, show α - 1 - 1 = α - 2 by ring] using
          (Real.hasDerivAt_rpow_const (p := α - 1) (x := f x) (Or.inl hfx_pos.ne')).const_mul α)
    dsimp only [C, f] at h ⊢; linarith
  have hL2 : linearizedPLaplaceDiv I p w (fun z ↦ (f z - y) ^ α) x =
      α * (α - 1) * (f x - y) ^ (α - 2) * C +
        α * (f x - y) ^ (α - 1) * linearizedPLaplaceDiv I p w f x := by
    have h := linearizedPLaplaceDiv_comp p hw hgrad hf
      (by filter_upwards [isOpen_Ioi.mem_nhds hfy] with t ht
          simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_rpow_const (p := α)
            (x := t - y) (Or.inl (sub_pos.mpr (show y < t from ht)).ne')).comp t
            ((hasDerivAt_id' t).sub_const y))
      (by simpa only [Function.comp_def, mul_one, mul_assoc, show α - 1 - 1 = α - 2 by ring] using
          ((Real.hasDerivAt_rpow_const (p := α - 1) (x := f x - y) (Or.inl hgx_pos.ne')).comp
            (f x) ((hasDerivAt_id' (f x)).sub_const y)).const_mul α)
    dsimp only [C, f] at h ⊢; linarith
  have hC_nn : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hfx_pos.le _) ((mul_nonneg (le_min zero_le_one
    (sub_pos.mpr hp).le) (sq_nonneg _)).trans (inner_linearizedPLaplaceTensor_self_ge I p w x _))
  have hf_pow : f x ^ (α - 2) / f x ^ (α - 1) = (f x)⁻¹ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hfx_pos.le, ← Real.rpow_add hfx_pos,
      show α - 2 + -(α - 1) = -1 by ring, Real.rpow_neg_one]
  have hg_pow : (f x - y) ^ (α - 1) = (f x - y) ^ (α - 2) * (f x - y) := by
    rw [← Real.rpow_add_one hgx_pos.ne']; congr 1; ring
  have hcoeff_nn : 0 ≤ α * (α - 1) * ((f x - y) ^ (α - 2) * (y / f x)) * C := mul_nonneg
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (Real.rpow_nonneg
      hgx_pos.le _) (div_nonneg hy hfx_pos.le))) hC_nn
  have hLHS : ((f x - y) / f x) ^ (α - 1) * linearizedPLaplaceDiv I p w (fun z ↦ f z ^ α) x =
      α * (α - 1) * ((f x - y) ^ (α - 1) / f x) * C +
        α * (f x - y) ^ (α - 1) * linearizedPLaplaceDiv I p w f x := by
    rw [hL1, Real.div_rpow hgx_pos.le hfx_pos.le]
    calc (f x - y) ^ (α - 1) / f x ^ (α - 1) * (α * (α - 1) * f x ^ (α - 2) * C + α * f x ^
            (α - 1) * linearizedPLaplaceDiv I p w f x) = α * (α - 1) * ((f x - y) ^ (α - 1) *
            (f x ^ (α - 2) / f x ^ (α - 1))) * C + α * ((f x - y) ^ (α - 1) * (f x ^ (α - 1) /
            f x ^ (α - 1))) * linearizedPLaplaceDiv I p w f x := by ring
      _ = _ := by rw [hf_pow, div_self (Real.rpow_pos_of_pos hfx_pos _).ne', mul_one,
          ← div_eq_mul_inv]
  have hgap : α * (α - 1) * (f x - y) ^ (α - 2) * C - α * (α - 1) * ((f x - y) ^ (α - 1) /
      f x) * C = α * (α - 1) * ((f x - y) ^ (α - 2) * (y / f x)) * C := by
    rw [hg_pow]; field_simp [hfx_pos.ne']; ring
  linarith

end PointwiseExcess

/-! ### 2. Global excess-vanishing theorem -/

section GlobalExcessVanishing

section RealHelpers

private lemma posPartRpow_mul_posPartRpow {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.posPartRpow a t * Real.posPartRpow b t = Real.posPartRpow (a + b) t := by
  by_cases ht : 0 ≤ t
  · rw [Real.posPartRpow_of_nonneg ht, Real.posPartRpow_of_nonneg ht, Real.posPartRpow_of_nonneg ht]
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [Real.zero_rpow ha.ne', Real.zero_rpow hb.ne', Real.zero_rpow (add_pos ha hb).ne']
    · exact (Real.rpow_add ht_pos a b).symm
  · push Not at ht; rw [Real.posPartRpow_of_neg ht ha, Real.posPartRpow_of_neg ht hb,
      Real.posPartRpow_of_neg ht (add_pos ha hb), zero_mul]

private lemma rpow_sub_rpow_bounds {p y Mf xval : ℝ} (hy : 0 < y) (hfx : y ≤ xval)
    (hMf : xval ≤ Mf) : min (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1)) ≤ xval ^ (p / 2 - 1) ∧
      xval ^ (p / 2 - 1) ≤ max (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1)) := by
  rcases le_total 0 (p / 2 - 1) with hp0 | hp0
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hy.le hfx hp0),
      (Real.rpow_le_rpow (hy.le.trans hfx) hMf hp0).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hy.trans_le hfx) hMf hp0),
      (Real.rpow_le_rpow_of_nonpos hy hfx hp0).trans (le_max_left _ _)⟩

private lemma young_mul_le {D : ℝ} (hD : 0 < D) (A B : ℝ) :
    A * B ≤ D * A ^ 2 + B ^ 2 / (4 * D) := by
  have hsq : 0 ≤ (2 * D * A - B) ^ 2 / (4 * D) := div_nonneg (sq_nonneg _) (by positivity)
  linarith [show D * A ^ 2 + B ^ 2 / (4 * D) - A * B = (2 * D * A - B) ^ 2 / (4 * D) by
    field_simp [hD.ne']; ring]

private lemma young_rpow_cancel_term {u g γ D s k t : ℝ} (hu : 0 < u) (hu_le : u ≤ g)
    (hD : 0 < D) : k * u ^ γ * s * t ≤ D * (u ^ (γ - 1) * s ^ 2) +
      (k ^ 2 / (4 * D)) * (g * u ^ γ * t ^ 2) := by
  have hy := young_mul_le hD (u ^ ((γ - 1) / 2) * s) (k * u ^ ((γ + 1) / 2) * t)
  have hpg : u ^ ((γ - 1) / 2) * u ^ ((γ + 1) / 2) = u ^ γ := by
    rw [← Real.rpow_add hu]; congr 1; ring
  have hpgm1 : u ^ ((γ - 1) / 2) * u ^ ((γ - 1) / 2) = u ^ (γ - 1) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  have hpgp1 : u ^ ((γ + 1) / 2) * u ^ ((γ + 1) / 2) = u ^ γ * u := by
    rw [← Real.rpow_add hu, show (γ + 1) / 2 + (γ + 1) / 2 = γ + 1 by ring,
      Real.rpow_add_one hu.ne']
  rw [show (u ^ ((γ - 1) / 2) * s) ^ 2 = u ^ (γ - 1) * s ^ 2 by
      rw [sq]; linear_combination s ^ 2 * hpgm1,
    show u ^ ((γ - 1) / 2) * s * (k * u ^ ((γ + 1) / 2) * t) = k * u ^ γ * s * t by
      linear_combination k * s * t * hpg,
    show (k * u ^ ((γ + 1) / 2) * t) ^ 2 / (4 * D) =
      (k ^ 2 / (4 * D)) * (u ^ ((γ + 1) / 2) * u ^ ((γ + 1) / 2) * t ^ 2) by ring, hpgp1] at hy
  have h2 : u ^ γ * u * t ^ 2 ≤ g * u ^ γ * t ^ 2 := mul_le_mul_of_nonneg_right
    (mul_comm g _ ▸ mul_le_mul_of_nonneg_left hu_le (Real.rpow_nonneg hu.le _) :
      u ^ γ * u ≤ g * u ^ γ) (sq_nonneg t)
  exact hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ k ^ 2 / (4 * D))))

private lemma young_cancel_real_le {α γ C₂ m_p M_p p b₂ g ε d₁ d₂ η : ℝ}
    (hα : 0 < α) (hγ : 2 < γ) (hC₂ : 0 < C₂) (hm : 0 < m_p) (hg : 0 < g) (hε : 0 < ε) :
    b₂ * g ^ (α - 1) * Real.posPartRpow γ (g - ε) * d₁ * η ^ 2 +
        2 * α * (p + 1) * M_p * g ^ (α - 1) * Real.posPartRpow γ (g - ε) * d₁ * d₂ * η ≤
      α * γ * C₂ * m_p * g ^ (α - 1) * Real.posPartRpow (γ - 1) (g - ε) * d₁ ^ 2 * η ^ 2 +
        (b₂ ^ 2 / (2 * α * γ * C₂ * m_p)) * g ^ α * Real.posPartRpow γ (g - ε) * η ^ 2 +
        (2 * α * (p + 1) ^ 2 * M_p ^ 2 / (γ * C₂ * m_p)) * g ^ α *
          Real.posPartRpow γ (g - ε) * d₂ ^ 2 := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  set u := g - ε
  by_cases hu : 0 < u
  · have hgp : g ^ (α - 1) * g = g ^ α := by rw [← Real.rpow_add_one hg.ne']; congr 1; ring
    set D : ℝ := α * γ * C₂ * m_p / 2
    have hD : 0 < D := by positivity
    have hu_le : u ≤ g := by dsimp only [u]; linarith
    have hy1 := young_rpow_cancel_term (γ := γ) (s := d₁ * η) (k := b₂) (t := η) hu hu_le hD
    have hy2 := young_rpow_cancel_term (γ := γ) (s := d₁ * η) (k := 2 * α * (p + 1) * M_p)
      (t := d₂) hu hu_le hD
    have hc1 : b₂ ^ 2 / (4 * D) = b₂ ^ 2 / (2 * α * γ * C₂ * m_p) := by
      dsimp only [D]; field_simp [hα.ne', hγ0.ne', hC₂.ne', hm.ne']; ring
    have hc2 : (2 * α * (p + 1) * M_p) ^ 2 / (4 * D) =
        2 * α * (p + 1) ^ 2 * M_p ^ 2 / (γ * C₂ * m_p) := by
      dsimp only [D]; field_simp [hα.ne', hγ0.ne', hC₂.ne', hm.ne']; ring
    rw [hc1, show b₂ * u ^ γ * (d₁ * η) * η = b₂ * u ^ γ * d₁ * η ^ 2 by ring,
      show D * (u ^ (γ - 1) * (d₁ * η) ^ 2) = D * (u ^ (γ - 1) * d₁ ^ 2 * η ^ 2) by ring] at hy1
    rw [hc2, show 2 * α * (p + 1) * M_p * u ^ γ * (d₁ * η) * d₂ =
        2 * α * (p + 1) * M_p * u ^ γ * d₁ * d₂ * η by ring,
      show D * (u ^ (γ - 1) * (d₁ * η) ^ 2) = D * (u ^ (γ - 1) * d₁ ^ 2 * η ^ 2) by ring] at hy2
    have hD2 : (D + D) * (u ^ (γ - 1) * d₁ ^ 2 * η ^ 2) =
        α * γ * C₂ * m_p * u ^ (γ - 1) * d₁ ^ 2 * η ^ 2 := by dsimp only [D]; ring
    have hscaled := mul_le_mul_of_nonneg_left (by linarith [hy1, hy2, hD2] :
        b₂ * u ^ γ * d₁ * η ^ 2 + 2 * α * (p + 1) * M_p * u ^ γ * d₁ * d₂ * η ≤ α * γ * C₂ * m_p *
        u ^ (γ - 1) * d₁ ^ 2 * η ^ 2 + (b₂ ^ 2 / (2 * α * γ * C₂ * m_p)) * (g * u ^ γ * η ^ 2) +
        (2 * α * (p + 1) ^ 2 * M_p ^ 2 / (γ * C₂ * m_p)) * (g * u ^ γ * d₂ ^ 2))
      (Real.rpow_nonneg hg.le (α - 1))
    rw [Real.posPartRpow_of_nonneg hu.le γ, Real.posPartRpow_of_nonneg hu.le (γ - 1)]
    calc b₂ * g ^ (α - 1) * u ^ γ * d₁ * η ^ 2 + 2 * α * (p + 1) * M_p * g ^ (α - 1) * u ^ γ *
          d₁ * d₂ * η = g ^ (α - 1) * (b₂ * u ^ γ * d₁ * η ^ 2 + 2 * α * (p + 1) * M_p * u ^ γ *
            d₁ * d₂ * η) := by ring
      _ ≤ _ := hscaled
      _ = _ := by linear_combination (b₂ ^ 2 / (2 * α * γ * C₂ * m_p)) * u ^ γ * η ^ 2 * hgp +
          (2 * α * (p + 1) ^ 2 * M_p ^ 2 / (γ * C₂ * m_p)) * u ^ γ * d₂ ^ 2 * hgp
  · push Not at hu
    have hz : ∀ {r : ℝ}, 0 < r → Real.posPartRpow r u = 0 := fun {r} hr ↦ hu.eq_or_lt.elim
      (fun h0 ↦ h0 ▸ Real.posPartRpow_zero hr) (fun hlt ↦ Real.posPartRpow_of_neg hlt hr)
    rw [hz hγ0, hz hγ1]; simp

end RealHelpers

section CutoffHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma mgradient_sub_const {f : M → ℝ} {c : ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) : mgradient I (fun z ↦ f z - c) x = mgradient I f x := by
  apply ext_inner_right ℝ; intro v
  rw [inner_mgradient, inner_mgradient, show (fun z ↦ f z - c) = f - fun _ ↦ c from rfl,
    mvfderiv_sub hf (mdifferentiableAt_const (c := c)), sub_apply, mvfderiv_const, zero_apply,
    sub_zero]

private lemma mgradient_posPartRpow_sub_mul_sq {f η : M → ℝ} {c γ : ℝ} {x : M}
    (hγ : 1 < γ) (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hη : MDifferentiableAt I 𝓘(ℝ) η x) :
    mgradient I (fun z ↦ Real.posPartRpow γ (f z - c) * η z ^ 2) x =
      (γ * Real.posPartRpow (γ - 1) (f x - c) * η x ^ 2) • mgradient I f x +
      (2 * Real.posPartRpow γ (f x - c) * η x) • mgradient I η x := by
  have hsub_md := hf.sub (mdifferentiableAt_const (c := c))
  have hd1 := Real.hasDerivAt_posPartRpow hγ (f x - c)
  have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * η x) (η x) := by simpa using hasDerivAt_pow 2 (η x)
  have h1 := mgradient_comp_hasDerivAt (I := I) (f := fun z ↦ f z - c)
    (g := Real.posPartRpow γ) hd1 hsub_md
  change mgradient I (fun z ↦ Real.posPartRpow γ (f z - c)) x = _ at h1
  rw [mgradient_sub_const hf] at h1
  have h1_md : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ Real.posPartRpow γ (f z - c)) x :=
    DifferentiableAt.comp_mdifferentiableAt (g := Real.posPartRpow γ) (f := fun z ↦ f z - c)
      hd1.differentiableAt hsub_md
  have h2_md : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ η z ^ 2) x :=
    DifferentiableAt.comp_mdifferentiableAt (g := fun s : ℝ ↦ s ^ 2) (f := η)
      hd2.differentiableAt hη
  have hmul : mgradient I (fun z ↦ Real.posPartRpow γ (f z - c) * η z ^ 2) x =
      Real.posPartRpow γ (f x - c) • mgradient I (fun z ↦ η z ^ 2) x +
      (η x ^ 2) • mgradient I (fun z ↦ Real.posPartRpow γ (f z - c)) x := by
    apply ext_inner_right ℝ; intro v; rw [inner_mgradient, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_mgradient, inner_mgradient, mvfderiv_fun_mul h1_md h2_md]
    simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hmul, h1, show mgradient I (fun z ↦ η z ^ 2) x = (2 * η x) • mgradient I η x from
    mgradient_comp_hasDerivAt hd2 hη, smul_smul, smul_smul, add_comm]
  congr 2 <;> ring

private lemma hasCompactSupport_mul_sq_of_tsupport {a b η : M → ℝ} (hη_cs : HasCompactSupport η)
    (hvan : ∀ x ∉ tsupport η, b x = 0) : HasCompactSupport (fun x ↦ a x * b x ^ 2) :=
  hη_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by
    by_contra h0; exact Function.mem_support.mp hx (by simp [hvan x h0]))
    (isClosed_tsupport (f := η)))

private lemma testFun_posPartRpow_mul_sq_props
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {y ε γ : ℝ} (hε : 0 < ε) (hγ : 2 < γ) {w η : M → ℝ} (hw₁ : ContMDiff I 𝓘(ℝ) 1 w)
    (hf_reg : ∀ x ∈ {z : M | y < ‖mgradient I w z‖ ^ 2},
      ContMDiffAt I 𝓘(ℝ) 2 (fun z ↦ ‖mgradient I w z‖ ^ 2) x)
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_cs : HasCompactSupport η) :
    let f : M → ℝ := fun z ↦ ‖mgradient I w z‖ ^ 2
    let φ : M → ℝ := fun z ↦ Real.posPartRpow γ (f z - (y + ε)) * η z ^ 2
    ContMDiff I 𝓘(ℝ) 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ {z : M | y < f z} := by
  intro f φ
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hf_cont : Continuous f := continuous_norm_sq_mgradient hw₁
  have hγ_gt1 : 1 < γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  have htrunc_cd : ContDiff ℝ 1 (Real.posPartRpow γ) := by
    rw [contDiff_one_iff_deriv, show deriv (Real.posPartRpow γ) = fun s ↦ γ *
      Real.posPartRpow (γ - 1) s from funext fun s ↦ (Real.hasDerivAt_posPartRpow hγ_gt1 s).deriv]
    exact ⟨fun x ↦ (Real.hasDerivAt_posPartRpow hγ_gt1 x).differentiableAt,
      continuous_const.mul (Real.continuous_posPartRpow (by linarith))⟩
  have hcd : ContMDiff I 𝓘(ℝ) 1 φ := fun x ↦ by
    by_cases hx : x ∈ tsupport η
    · rcases lt_or_ge (y + ε / 2) (f x) with hfx | hfx
      · exact (htrunc_cd.contMDiff.contMDiffAt.comp x (((hf_reg x (show y < f x by linarith)).of_le
          one_le_two).sub contMDiffAt_const)).mul ((hη x).pow 2)
      · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_Iio.preimage hf_cont).mem_nhds
            (show f x < y + 3 * ε / 4 by linarith)] with z hz
          simp only [φ, Real.posPartRpow_of_neg (by linarith [show f z < y + 3 * ε / 4 from hz] :
            f z - (y + ε) < 0) hγ_pos, zero_mul])
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz; simp [φ, hz])
  set K : Set M := tsupport η ∩ f ⁻¹' Ici (y + ε)
  have hK_closed : IsClosed K := (isClosed_tsupport (f := η)).inter (isClosed_Ici.preimage hf_cont)
  have htsupp_sub : tsupport φ ⊆ K := closure_minimal (fun x hx ↦ by
    have hφ_ne : φ x ≠ 0 := Function.mem_support.mp hx
    refine ⟨subset_tsupport η (Function.mem_support.mpr fun h0 ↦ hφ_ne (by simp [φ, h0])), ?_⟩
    by_contra hlt; rw [mem_preimage, mem_Ici, not_le] at hlt
    exact hφ_ne (by simp [φ, Real.posPartRpow_of_neg (sub_neg.mpr hlt) hγ_pos])) hK_closed
  exact ⟨hcd, (hη_cs.of_isClosed_subset hK_closed inter_subset_left).of_isClosed_subset
    isClosed_closure htsupp_sub, htsupp_sub.trans fun x hx ↦ by
      have h1 : y + ε ≤ f x := hx.2; change y < f x; linarith⟩

private lemma integrableOn_linearizedPLaplace_testFun
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : ℝ) {U : Set M} (hU : IsOpen U) {w ψ φ : M → ℝ} (hw_U : ContMDiffOn I 𝓘(ℝ) 2 w U)
    (hgw_U : ∀ x ∈ U, mgradient I w x ≠ 0) (hψ_U : ContMDiffOn I 𝓘(ℝ) 2 ψ U)
    (hφ_cd : ContMDiff I 𝓘(ℝ) 1 φ) (hφ_cs : HasCompactSupport φ) (hφ_U : tsupport φ ⊆ U) :
    let μ := TauCeti.riemannianVolume I M
    IntegrableOn (fun x ↦ φ x * linearizedPLaplaceDiv I p w ψ x) U μ ∧
      IntegrableOn (fun x ↦ inner ℝ (linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x)) U μ := by
  intro μ; let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨σ, hσ, hσ1, -, hσU, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset I hφ_cs hU hφ_U
  have hfluxU : ContMDiffOn I I.tangent 1 (T% (linearizedPLaplaceFlux I p w ψ)) U :=
    contMDiffOn_linearizedPLaplaceFlux I (n := 1) p hU (by simpa only [one_add_one_eq_two] using
      hw_U) (by simpa only [one_add_one_eq_two] using hψ_U) hgw_U
  set X : (x : M) → TangentSpace I x := σ • linearizedPLaplaceFlux I p w ψ
  have hX : ContMDiff I I.tangent 1 (T% X) :=
    ((hσ.of_le (by simp)).contMDiffOn (s := U)).smul_section_of_tsupport hU hσU hfluxU
  have hX_div_full : Integrable (fun x ↦ φ x * divergence I X x) μ := (hφ_cd.continuous.mul
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hX)).continuous).integrable_of_hasCompactSupport hφ_cs.mul_right
  refine ⟨hX_div_full.integrableOn.congr_fun (fun x hx ↦ ?_) hU.measurableSet, ?_⟩
  · dsimp only; by_cases hx_supp : x ∈ tsupport φ
    · have hX_ev : X =ᶠ[𝓝 x] linearizedPLaplaceFlux I p w ψ := by
        filter_upwards [Filter.mem_of_superset (mem_nhdsSet_iff_forall.mp hσ1 x hx_supp)
          fun _ hy ↦ hy] with z hz
        change σ z • linearizedPLaplaceFlux I p w ψ z = _; rw [hz, one_smul]
      rw [linearizedPLaplaceDiv_def, divergence_def, divergence_def, (leviCivitaConnection I
        M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq ((hX x).mdifferentiableAt one_ne_zero)
        ((hfluxU.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero) Filter.univ_mem
        hX_ev]
    · simp [image_eq_zero_of_notMem_tsupport hx_supp]
  · have hφX : ContMDiff I I.tangent 1 (T% (fun x ↦ φ x • X x)) := hφ_cd.smul_section hX
    have hdiv_prod : ∀ x, divergence I (fun z ↦ φ z • X z) x =
        φ x * divergence I X x + mvfderiv I φ x (X x) := fun x ↦
      divergence_smul_function I φ X x ((hφ_cd x).mdifferentiableAt one_ne_zero)
        ((hX x).mdifferentiableAt one_ne_zero)
    have hmv_int : Integrable (fun x ↦ mvfderiv I φ x (X x)) μ :=
      ((integrable_divergence hφX (hφ_cs.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_left _ _))).sub hX_div_full).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, hdiv_prod]; ring)
    refine (hmv_int.integrableOn.congr_fun (fun x _ ↦ (inner_mgradient_right _).symm)
      hU.measurableSet).congr_fun (fun x _ ↦ ?_) hU.measurableSet
    dsimp only; by_cases hx_supp : x ∈ tsupport φ
    · have hσx : σ x = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hσ1 x hx_supp)
      change inner ℝ (σ x • linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x) = _
      rw [hσx, one_smul]
    · rw [mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx_supp).mvfderiv_eq.trans
        mvfderiv_zero), inner_zero_right, inner_zero_right]

private lemma excess_pointwise_eps_le
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p y α b₁ b₂ Mf γ ε : ℝ} (hp : 1 < p) (hy : 0 < y) (hα : 1 < α) (hγ : 2 < γ) (hε : 0 < ε)
    (hMf_gt : y < Mf) {w η : M → ℝ} (hf_le : ∀ x : M, ‖mgradient I w x‖ ^ 2 ≤ Mf)
    (hw_reg : ∀ x ∈ {z : M | y < ‖mgradient I w z‖ ^ 2},
      ContMDiffAt I 𝓘(ℝ) 2 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun z ↦ ‖mgradient I w z‖ ^ 2) x)
    (hexcess : ∀ x ∈ {z : M | y < ‖mgradient I w z‖ ^ 2},
      (‖mgradient I w x‖ ^ 2 - y) ^ (α - 1) * (b₁ * (‖mgradient I w x‖ ^ 2 - y) -
          b₂ * ‖mgradient I (fun z ↦ ‖mgradient I w z‖ ^ 2) x‖) ≤
        linearizedPLaplaceDiv I p w (fun z ↦ (‖mgradient I w z‖ ^ 2 - y) ^ α) x)
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_nn : ∀ x, 0 ≤ η x) :
    let f : M → ℝ := fun z ↦ ‖mgradient I w z‖ ^ 2
    let C₂ := min 1 (p - 1); let m_p := min (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1))
    let M_p := max (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1))
    ∀ x ∈ {z : M | y < f z},
      (b₁ - b₂ ^ 2 / (2 * α * γ * C₂ * m_p)) *
          (Real.posPartRpow α (f x - y) * Real.posPartRpow γ (f x - (y + ε)) * η x ^ 2) -
        (2 * α * (p + 1) ^ 2 * M_p ^ 2 / (γ * C₂ * m_p)) *
          (Real.posPartRpow α (f x - y) * Real.posPartRpow γ (f x - (y + ε)) *
            ‖mgradient I η x‖ ^ 2) ≤
        (Real.posPartRpow γ (f x - (y + ε)) * η x ^ 2) *
            linearizedPLaplaceDiv I p w (fun z ↦ (f z - y) ^ α) x +
          inner ℝ (linearizedPLaplaceFlux I p w (fun z ↦ (f z - y) ^ α) x)
            (mgradient I (fun z ↦ Real.posPartRpow γ (f z - (y + ε)) * η z ^ 2) x) := by
  intro f C₂ m_p M_p x hx; let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  set φ : M → ℝ := fun z ↦ Real.posPartRpow γ (f z - (y + ε)) * η z ^ 2
  set ψ : M → ℝ := fun z ↦ (f z - y) ^ α
  set Pγ := Real.posPartRpow γ (f x - (y + ε))
  set Pγ1 := Real.posPartRpow (γ - 1) (f x - (y + ε))
  have hPγ_nn : 0 ≤ Pγ := Real.posPartRpow_nonneg _ _
  have hPγ1_nn : 0 ≤ Pγ1 := Real.posPartRpow_nonneg _ _
  have hC₂_pos : 0 < C₂ := lt_min zero_lt_one (sub_pos.mpr hp)
  have hm_pos : 0 < m_p := lt_min (Real.rpow_pos_of_pos hy _)
    (Real.rpow_pos_of_pos (hy.trans hMf_gt) _)
  have hα_pos : 0 < α := by linarith
  have hsub_pos : 0 < f x - y := sub_pos.mpr hx
  obtain ⟨hmp_lo, hMp_hi⟩ := rpow_sub_rpow_bounds (p := p) hy (le_of_lt hx) (hf_le x)
  have hmp_lo' : m_p ≤ f x ^ (p / 2 - 1) := hmp_lo
  have hMp_hi' : f x ^ (p / 2 - 1) ≤ M_p := hMp_hi
  have hsub_pow : (f x - y) ^ (α - 1) * (f x - y) = (f x - y) ^ α := by
    rw [← Real.rpow_add_one hsub_pos.ne']; congr 1; ring
  have h1_lhs : b₁ * (f x - y) ^ α * Pγ * η x ^ 2 -
      b₂ * (f x - y) ^ (α - 1) * Pγ * ‖mgradient I f x‖ * η x ^ 2 ≤
      φ x * linearizedPLaplaceDiv I p w ψ x := by
    have hmul := mul_le_mul_of_nonneg_left (hexcess x hx)
      (mul_nonneg hPγ_nn (sq_nonneg _) : 0 ≤ φ x)
    have hid : φ x * ((f x - y) ^ (α - 1) * (b₁ * (f x - y) - b₂ * ‖mgradient I f x‖)) =
        b₁ * (f x - y) ^ α * Pγ * η x ^ 2 -
          b₂ * (f x - y) ^ (α - 1) * Pγ * ‖mgradient I f x‖ * η x ^ 2 := by
      dsimp only [φ, Pγ]; linear_combination b₁ * Pγ * η x ^ 2 * hsub_pow
    linarith
  have hf_md : MDifferentiableAt I 𝓘(ℝ) f x :=
    ((hw_reg x hx).2.of_le one_le_two).mdifferentiableAt one_ne_zero
  have hflux_eq : linearizedPLaplaceFlux I p w ψ x = (α * (f x - y) ^ (α - 1) *
      f x ^ (p / 2 - 1)) • linearizedPLaplaceTensor I p w x (mgradient I f x) := by
    have hcomp := mgradient_comp_hasDerivAt (I := I) (f := fun z ↦ f z - y)
      (g := fun t : ℝ ↦ t ^ α) (Real.hasDerivAt_rpow_const (p := α) (Or.inl hsub_pos.ne'))
      (hf_md.sub (mdifferentiableAt_const (c := y)))
    change mgradient I ψ x = _ at hcomp; rw [mgradient_sub_const hf_md] at hcomp
    rw [linearizedPLaplaceFlux_def, hcomp, linearizedPLaplaceTensor_smul, smul_smul]; congr 1; ring
  have hgrad_φ := mgradient_posPartRpow_sub_mul_sq (c := y + ε) (by linarith : 1 < γ) hf_md
    ((hη x).mdifferentiableAt one_ne_zero)
  have hsub_rpow_nn : 0 ≤ (f x - y) ^ (α - 1) := Real.rpow_nonneg hsub_pos.le _
  have hcoer : α * γ * C₂ * m_p * (f x - y) ^ (α - 1) * Pγ1 * ‖mgradient I f x‖ ^ 2 * η x ^ 2 ≤
      α * (f x - y) ^ (α - 1) * f x ^ (p / 2 - 1) * (γ * Pγ1 * η x ^ 2) *
        inner ℝ (linearizedPLaplaceTensor I p w x (mgradient I f x)) (mgradient I f x) := by
    have hc1_nn : 0 ≤ α * (f x - y) ^ (α - 1) * f x ^ (p / 2 - 1) * (γ * Pγ1 * η x ^ 2) := by
      have := hy.trans hx; positivity
    have h2 : α * γ * C₂ * m_p * (f x - y) ^ (α - 1) * Pγ1 * ‖mgradient I f x‖ ^ 2 * η x ^ 2 ≤
        α * γ * C₂ * f x ^ (p / 2 - 1) * (f x - y) ^ (α - 1) * Pγ1 * ‖mgradient I f x‖ ^ 2 *
          η x ^ 2 := by gcongr
    dsimp only [C₂] at h2 ⊢; exact (h2.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (inner_linearizedPLaplaceTensor_self_ge I p w x (mgradient I f x)) hc1_nn)
  have hbdd : α * (f x - y) ^ (α - 1) * f x ^ (p / 2 - 1) * (2 * Pγ * η x) * (-inner ℝ
        (linearizedPLaplaceTensor I p w x (mgradient I f x)) (mgradient I η x)) ≤
      2 * α * (p + 1) * M_p * (f x - y) ^ (α - 1) * Pγ * ‖mgradient I f x‖ * ‖mgradient I η x‖ *
        η x := by
    have hc2_nn : 0 ≤ α * (f x - y) ^ (α - 1) * f x ^ (p / 2 - 1) * (2 * Pγ * η x) := by
      have := hη_nn x; have := hy.trans hx; positivity
    have h1 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
      (abs_inner_linearizedPLaplaceTensor_le_add_one I hp w x (mgradient I f x)
        (mgradient I η x))) hc2_nn
    have h2 : 2 * α * (p + 1) * f x ^ (p / 2 - 1) * (f x - y) ^ (α - 1) * Pγ * ‖mgradient I f x‖ *
          ‖mgradient I η x‖ * η x ≤ 2 * α * (p + 1) * M_p * (f x - y) ^ (α - 1) * Pγ *
          ‖mgradient I f x‖ * ‖mgradient I η x‖ * η x := by
      have := hη_nn x; have : 0 ≤ 2 * α * (p + 1) := by positivity
      gcongr
    exact (h1.trans_eq (by ring)).trans h2
  have h_inner_lo : α * γ * C₂ * m_p * (f x - y) ^ (α - 1) * Pγ1 * ‖mgradient I f x‖ ^ 2 *
        η x ^ 2 - 2 * α * (p + 1) * M_p * (f x - y) ^ (α - 1) * Pγ * ‖mgradient I f x‖ *
        ‖mgradient I η x‖ * η x ≤ inner ℝ (linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x) := by
    rw [hflux_eq, hgrad_φ, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    dsimp only [Pγ, Pγ1]; linarith [hcoer, hbdd]
  have hyoung := young_cancel_real_le (M_p := M_p) (p := p) (b₂ := b₂) (d₁ := ‖mgradient I f x‖)
    (d₂ := ‖mgradient I η x‖) (η := η x) hα_pos hγ hC₂_pos hm_pos hsub_pos hε
  rw [show f x - y - ε = f x - (y + ε) by ring] at hyoung; rw [Real.posPartRpow_of_nonneg
    hsub_pos.le α]; change _ ≤ φ x * linearizedPLaplaceDiv I p w ψ x + inner ℝ
    (linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x); dsimp only [Pγ, Pγ1] at h1_lhs h_inner_lo
  linarith

end CutoffHelpers

section IntegralStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma setIntegral_posPartRpow_pos_of_gt {f : M → ℝ} (hf_cont : Continuous f) {x₀ : M}
    {y r : ℝ} (hx₀ : y < f x₀) (hr : 0 < r) :
    0 < ∫ x in Metric.ball x₀ 1, Real.posPartRpow r (f x - y) ∂TauCeti.riemannianVolume I M := by
  have : ProperSpace M := properSpace_of_completeSpace I
  set μ := TauCeti.riemannianVolume I M; set w_ex : M → ℝ := fun z ↦ Real.posPartRpow r (f z - y)
  have hw_cont : Continuous w_ex := (Real.continuous_posPartRpow hr.le).comp
    (hf_cont.sub continuous_const)
  set V₀ : Set M := {x ∈ Metric.ball x₀ 1 | (f x₀ - y) / 2 < f x - y}
  have hV₀_open : IsOpen V₀ := Metric.isOpen_ball.inter
    (isOpen_Ioi.preimage (hf_cont.sub continuous_const))
  have hV₀_sub : V₀ ⊆ Metric.ball x₀ 1 := fun _ hx ↦ hx.1
  have hμV₀_lt : μ V₀ < ⊤ := (measure_mono hV₀_sub).trans_lt measure_ball_lt_top
  have hvolV₀ : 0 < μ.real V₀ := ENNReal.toReal_pos (hV₀_open.measure_pos μ
    ⟨x₀, mem_ball_self zero_lt_one, show (f x₀ - y) / 2 < f x₀ - y by linarith⟩).ne' hμV₀_lt.ne
  set c₀ : ℝ := ((f x₀ - y) / 2) ^ r
  have hlow1 : c₀ * μ.real V₀ ≤ ∫ x in V₀, w_ex x ∂μ := by
    rw [← show ∫ _ in V₀, c₀ ∂μ = c₀ * μ.real V₀ by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (integrableOn_const hμV₀_lt.ne)
      ((hw_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ 1)).mono_set
        (hV₀_sub.trans ball_subset_closedBall)) hV₀_open.measurableSet fun x hx ↦ ?_
    rw [show w_ex x = (f x - y) ^ r from Real.posPartRpow_of_nonneg (by linarith [hx.2]) _]
    exact Real.rpow_le_rpow (by linarith) hx.2.le hr.le
  exact (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hvolV₀).trans_le (hlow1.trans
    (setIntegral_mono_set ((hw_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀
      1)).mono_set ball_subset_closedBall) (Filter.Eventually.of_forall fun _ ↦
      Real.posPartRpow_nonneg _ _) hV₀_sub.eventuallySubset))

private lemma setIntegral_ball_le_doubling (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (V : TangentSpace I x), -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor x V V)
    {f : M → ℝ} (hf_cont : Continuous f) {y Mf r : ℝ} (hy : 0 < y) (hMf_gt : y < Mf) (hr : 0 < r)
    (hMf : ∀ x : M, f x ≤ Mf) (x₀ : M) (m : ℕ) :
    let μ := TauCeti.riemannianVolume I M
    let Eκ := (Module.finrank ℝ E : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ
    ∫ x in Metric.ball x₀ ((m + 1 : ℕ) : ℝ), Real.posPartRpow r (f x - y) ∂μ ≤
      (Mf ^ r * Real.exp Eκ * μ.real (Metric.ball x₀ 1)) * (Real.exp Eκ) ^ m := by
  intro μ Eκ; have : ProperSpace M := properSpace_of_completeSpace I
  set n : ℕ := Module.finrank ℝ E; set R : ℝ := ((m + 1 : ℕ) : ℝ)
  have hMf_pos : 0 < Mf := hy.trans hMf_gt
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; exact_mod_cast (by omega : 1 ≤ m + 1)
  have hint_le : ∫ x in Metric.ball x₀ R, Real.posPartRpow r (f x - y) ∂μ ≤
      Mf ^ r * μ.real (Metric.ball x₀ R) := by
    rw [← show ∫ _ in Metric.ball x₀ R, Mf ^ r ∂μ = Mf ^ r * μ.real (Metric.ball x₀ R) by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on ((((Real.continuous_posPartRpow hr.le).comp (hf_cont.sub
        continuous_const)).continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
        ball_subset_closedBall) (integrableOn_const (measure_ball_lt_top (x := x₀) (r := R)).ne)
      Metric.isOpen_ball.measurableSet fun x _ ↦ by
        rw [Real.posPartRpow_def]
        exact Real.rpow_le_rpow (le_max_right _ _) (max_le (by linarith [hMf x]) hMf_pos.le) hr.le
  have hR_exp : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  have hRn : (R / 1) ^ n ≤ Real.exp ((n : ℝ) * R) := by
    rw [div_one]; exact (pow_le_pow_left₀ (zero_le_one.trans hR_ge1) hR_exp n).trans_eq
      (by rw [← Real.exp_nat_mul])
  have hmul_exp : Real.exp ((n : ℝ) * R) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) =
      Real.exp Eκ * (Real.exp Eκ) ^ m := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp only [Eκ, R]
    push_cast; ring
  have hdub2 := (riemannianVolume_ball_doubling_neg (I := I) (M := M) hdim hκ hRic x₀ zero_lt_one
    hR_ge1).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRn (Real.exp_pos _).le)
    measureReal_nonneg).trans_eq (by rw [hmul_exp]))
  linarith [mul_le_mul_of_nonneg_left hdub2 (Real.rpow_nonneg hMf_pos.le r)]

section ExcessCore

variable {p y α b₁ b₂ Mf : ℝ} (hp : 1 < p) (hy : 0 < y) (hα : 1 < α)
  (hMf_gt : y < Mf) {w : M → ℝ} (hw₁ : ContMDiff I 𝓘(ℝ) 1 w)
  (hf_le : ∀ x : M, ‖mgradient I w x‖ ^ 2 ≤ Mf)
  (hw_reg : ∀ x ∈ {z : M | y < ‖mgradient I w z‖ ^ 2},
    ContMDiffAt I 𝓘(ℝ) 2 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun z ↦ ‖mgradient I w z‖ ^ 2) x)
  (hexcess : ∀ x ∈ {z : M | y < ‖mgradient I w z‖ ^ 2}, (‖mgradient I w x‖ ^ 2 - y) ^ (α - 1) *
      (b₁ * (‖mgradient I w x‖ ^ 2 - y) - b₂ * ‖mgradient I (fun z ↦ ‖mgradient I w z‖ ^ 2) x‖) ≤
    linearizedPLaplaceDiv I p w (fun z ↦ (‖mgradient I w z‖ ^ 2 - y) ^ α) x)

include hp hy hα hMf_gt hw₁ hf_le hw_reg hexcess

private lemma excess_integral_le {γ : ℝ} (hγ : 2 < γ) {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_cs : HasCompactSupport η) :
    let μ := TauCeti.riemannianVolume I M; let f : M → ℝ := fun z ↦ ‖mgradient I w z‖ ^ 2
    let C₂ := min 1 (p - 1); let m_p := min (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1))
    let M_p := max (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1))
    (b₁ - b₂ ^ 2 / (2 * α * γ * C₂ * m_p)) *
        ∫ x, Real.posPartRpow (α + γ) (f x - y) * η x ^ 2 ∂μ ≤
      (2 * α * (p + 1) ^ 2 * M_p ^ 2 / (γ * C₂ * m_p)) *
        ∫ x, Real.posPartRpow (α + γ) (f x - y) * ‖mgradient I η x‖ ^ 2 ∂μ := by
  intro μ f C₂ m_p M_p; have : ProperSpace M := properSpace_of_completeSpace I
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hf_cont : Continuous f := continuous_norm_sq_mgradient hw₁
  have hα_pos : 0 < α := by linarith
  have hγ_pos : 0 < γ := by linarith
  set U : Set M := {z : M | y < f z}
  have hU_open : IsOpen U := isOpen_Ioi.preimage hf_cont
  have hw_U : ContMDiffOn I 𝓘(ℝ) 2 w U := fun x hx ↦ (hw_reg x hx).1.contMDiffWithinAt
  have hgw_U : ∀ x ∈ U, mgradient I w x ≠ 0 := fun x hx h0 ↦ by
    have : f x = 0 := by simp [f, h0]
    linarith [show y < f x from hx]
  have hψ_U : ContMDiffOn I 𝓘(ℝ) 2 (fun z ↦ (f z - y) ^ α) U := fun x hx ↦
    (((Real.contDiffAt_rpow_const (n := 2) (x := f x - y) (p := α) (Or.inl
      (sub_pos.mpr hx).ne')).contMDiffAt).comp x ((hw_reg x hx).2.sub
      contMDiffAt_const)).contMDiffWithinAt
  have hvan_η : ∀ x ∉ tsupport η, η x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hvan_gη : ∀ x ∉ tsupport η, ‖mgradient I η x‖ = 0 := fun x hx ↦ by
    rw [mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans
      mvfderiv_zero), norm_zero]
  set P := fun ε x ↦ Real.posPartRpow α (f x - y) * Real.posPartRpow γ (f x - (y + ε))
  have h_eps : ∀ ε > 0, (b₁ - b₂ ^ 2 / (2 * α * γ * C₂ * m_p)) * ∫ x, P ε x * η x ^ 2 ∂μ ≤
      (2 * α * (p + 1) ^ 2 * M_p ^ 2 / (γ * C₂ * m_p)) *
        ∫ x, P ε x * ‖mgradient I η x‖ ^ 2 ∂μ := fun ε hε ↦ by
    set φ : M → ℝ := fun z ↦ Real.posPartRpow γ (f z - (y + ε)) * η z ^ 2
    set ψ : M → ℝ := fun z ↦ (f z - y) ^ α
    obtain ⟨hφ_cd, hφ_cs, hφ_U⟩ :=
      testFun_posPartRpow_mul_sq_props hε hγ hw₁ (fun x hx ↦ (hw_reg x hx).2) hη hη_cs
    have hibp := integral_mul_linearizedPLaplaceDiv p hU_open hw_U hgw_U hψ_U hφ_cd hφ_cs hφ_U
    obtain ⟨hdiv_int, hflux_int⟩ :=
      integrableOn_linearizedPLaplace_testFun p hU_open hw_U hgw_U hψ_U hφ_cd hφ_cs hφ_U
    set c_l := b₁ - b₂ ^ 2 / (2 * α * γ * C₂ * m_p)
    set c_r := 2 * α * (p + 1) ^ 2 * M_p ^ 2 / (γ * C₂ * m_p)
    have hint_prod : ∀ {g : M → ℝ}, Continuous g → (∀ x ∉ tsupport η, g x = 0) →
        Integrable (fun x ↦ P ε x * g x ^ 2) μ := fun hg_c hg_v ↦
      ((((Real.continuous_posPartRpow hα_pos.le).comp (hf_cont.sub continuous_const)).mul
        ((Real.continuous_posPartRpow hγ_pos.le).comp (hf_cont.sub continuous_const))).mul
        (hg_c.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_mul_sq_of_tsupport hη_cs hg_v)
    have hTl := hint_prod hη.continuous hvan_η
    have hTr := hint_prod (continuous_norm_mgradient hη) hvan_gη
    have hint_U : ∫ x in U, (c_l * (P ε x * η x ^ 2) - c_r * (P ε x * ‖mgradient I η x‖ ^ 2))
        ∂μ ≤ 0 := by
      rw [← show ∫ x in U, (φ x * linearizedPLaplaceDiv I p w ψ x + inner ℝ
          (linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x)) ∂μ = 0 by
        rw [integral_add hdiv_int hflux_int, hibp, neg_add_cancel]]
      exact setIntegral_mono_on ((hTl.const_mul c_l).sub (hTr.const_mul c_r)).integrableOn
        (hdiv_int.add hflux_int) hU_open.measurableSet
        (excess_pointwise_eps_le hp hy hα hγ hε hMf_gt hf_le hw_reg hexcess hη hη_nn)
    have hvan_compl : ∀ x ∈ Uᶜ,
        c_l * (P ε x * η x ^ 2) - c_r * (P ε x * ‖mgradient I η x‖ ^ 2) = 0 := fun x hx ↦ by
      simp [P, Real.posPartRpow_of_neg (by linarith [not_lt.mp (show ¬ y < f x from hx)] :
        f x - (y + ε) < 0) hγ_pos]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan_compl, integral_sub
      (hTl.const_mul c_l) (hTr.const_mul c_r), integral_const_mul, integral_const_mul] at hint_U
    linarith
  set ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ inv_pos.mpr (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := by simpa only [ε, one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) atTop (𝓝 0))
  have htend : ∀ {g : M → ℝ}, Continuous g → (∀ x ∉ tsupport η, g x = 0) →
      Tendsto (fun m ↦ ∫ x, P (ε m) x * g x ^ 2 ∂μ)
        atTop (𝓝 (∫ x, Real.posPartRpow (α + γ) (f x - y) * g x ^ 2 ∂μ)) := by
    intro g hg_c hg_v
    have hdom : Integrable (fun x ↦ Real.posPartRpow (α + γ) (f x - y) * g x ^ 2) μ :=
      (((Real.continuous_posPartRpow (add_pos hα_pos hγ_pos).le).comp (hf_cont.sub
        continuous_const)).mul (hg_c.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_mul_sq_of_tsupport hη_cs hg_v)
    have haes : ∀ m, AEStronglyMeasurable (fun x ↦ P (ε m) x * g x ^ 2) μ := fun m ↦
      ((((Real.continuous_posPartRpow hα_pos.le).comp (hf_cont.sub continuous_const)).mul
        ((Real.continuous_posPartRpow hγ_pos.le).comp (hf_cont.sub continuous_const))).mul
        (hg_c.pow 2)).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence _ haes hdom
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.posPartRpow_nonneg _ _)
        (Real.posPartRpow_nonneg _ _)) (sq_nonneg _)), ← posPartRpow_mul_posPartRpow hα_pos hγ_pos]
      have hεm : f x - (y + ε m) ≤ f x - y := by linarith [hε_pos m]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
        rw [Real.posPartRpow_def, Real.posPartRpow_def]
        exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max hεm le_rfl) hγ_pos.le)
        (Real.posPartRpow_nonneg _ _)) (sq_nonneg _)
    · have hsub_lim : Tendsto (fun m ↦ f x - (y + ε m)) atTop (𝓝 (f x - y)) := by
        simpa using (tendsto_const_nhds (x := f x)).sub ((tendsto_const_nhds (x := y)).add hε_lim)
      have hmul_lim := (((Real.continuous_posPartRpow hγ_pos.le).continuousAt.tendsto.comp
        hsub_lim).const_mul (Real.posPartRpow α (f x - y))).mul_const (g x ^ 2)
      rwa [posPartRpow_mul_posPartRpow hα_pos hγ_pos] at hmul_lim
  exact le_of_tendsto_of_tendsto' ((htend hη.continuous hvan_η).const_mul (b₁ - b₂ ^ 2 /
    (2 * α * γ * C₂ * m_p))) ((htend (continuous_norm_mgradient hη) hvan_gη).const_mul
    (2 * α * (p + 1) ^ 2 * M_p ^ 2 / (γ * C₂ * m_p))) fun m ↦ h_eps (ε m) (hε_pos m)

private lemma excess_ball_step_le (hb₁ : 0 < b₁) {γ : ℝ} (hγ : 2 < γ)
    (hA_ge : b₁ / 2 ≤ b₁ - b₂ ^ 2 / (2 * α * γ * min 1 (p - 1) *
      min (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1)))) (x₀ : M) (k : ℕ) :
    let μ := TauCeti.riemannianVolume I M
    let w_ex : M → ℝ := fun z ↦ Real.posPartRpow (α + γ) (‖mgradient I w z‖ ^ 2 - y)
    let B_γ := 2 * α * (p + 1) ^ 2 * max (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1)) ^ 2 /
      (γ * min 1 (p - 1) * min (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1)))
    ((b₁ / 2) / (4 * B_γ)) * ∫ x in Metric.ball x₀ (k : ℝ), w_ex x ∂μ ≤
      ∫ x in Metric.ball x₀ ((k + 1 : ℕ) : ℝ), w_ex x ∂μ := by
  intro μ w_ex B_γ; have : ProperSpace M := properSpace_of_completeSpace I
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hB_pos : 0 < B_γ := by
    have := lt_min zero_lt_one (sub_pos.mpr hp); have := lt_min (Real.rpow_pos_of_pos hy (p / 2 -
      1)) (Real.rpow_pos_of_pos (hy.trans hMf_gt) (p / 2 - 1)); dsimp only [B_γ]; positivity
  obtain ⟨η, hη_smooth, hη_cs, hη_01, hη_one, hη_supp, hη_grad⟩ :=
    exists_smooth_radial_bump_ball (I := I) x₀ (r₁ := (k : ℝ)) (r₂ := (k : ℝ) + 1) (by linarith)
  have hη_cd1 : ContMDiff I 𝓘(ℝ) 1 η := hη_smooth.of_le (by simp)
  have hexc := excess_integral_le hp hy hα hMf_gt hw₁ hf_le hw_reg hexcess hγ hη_cd1
    (fun x ↦ (hη_01 x).1) hη_cs
  dsimp only at hexc
  have hw_cont : Continuous w_ex := (Real.continuous_posPartRpow (by linarith : 0 ≤ α + γ)).comp
    ((continuous_norm_sq_mgradient hw₁).sub continuous_const)
  have hw_nn : ∀ z, 0 ≤ w_ex z := fun z ↦ Real.posPartRpow_nonneg _ _
  have hLHS_le : ∫ x in Metric.ball x₀ (k : ℝ), w_ex x ∂μ ≤ ∫ x, w_ex x * η x ^ 2 ∂μ := by
    have h_eq : ∫ x in Metric.ball x₀ (k : ℝ), w_ex x ∂μ = ∫ x in Metric.ball x₀ (k : ℝ), w_ex x *
        η x ^ 2 ∂μ := setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ by
      rw [hη_one x (ball_subset_closedBall hx), one_pow, mul_one]
    rw [h_eq]; exact setIntegral_le_integral ((hw_cont.mul (hη_cd1.continuous.pow
      2)).integrable_of_hasCompactSupport (hasCompactSupport_mul_sq_of_tsupport hη_cs fun x hx ↦
      image_eq_zero_of_notMem_tsupport hx)) (Filter.Eventually.of_forall fun x ↦ mul_nonneg
      (hw_nn x) (sq_nonneg _))
  have hRHS_le : ∫ x, w_ex x * ‖mgradient I η x‖ ^ 2 ∂μ ≤ 4 * ∫ x in Metric.ball x₀
      ((k + 1 : ℕ) : ℝ), w_ex x ∂μ := by
    have hsub_supp : ∀ x ∈ (Metric.ball x₀ ((k + 1 : ℕ) : ℝ))ᶜ,
        w_ex x * ‖mgradient I η x‖ ^ 2 = 0 := fun x hx ↦ by
      have hx_not : x ∉ tsupport η := fun hmem ↦ hx (by
        simpa [Nat.cast_add, Nat.cast_one] using hη_supp hmem)
      rw [mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx_not).mvfderiv_eq.trans
        mvfderiv_zero), norm_zero, sq, mul_zero, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsub_supp, ← integral_const_mul]
    refine setIntegral_mono_on (((hw_cont.mul ((continuous_norm_mgradient hη_cd1).pow
      2)).continuousOn.integrableOn_compact (isCompact_closedBall x₀ ((k + 1 : ℕ) : ℝ))).mono_set
      ball_subset_closedBall) (((hw_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀
      ((k + 1 : ℕ) : ℝ))).mono_set ball_subset_closedBall).const_mul 4)
      Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
    have hg_sq : ‖mgradient I η x‖ ^ 2 ≤ 4 := by
      have hg_le : ‖mgradient I η x‖ ≤ 2 := by
        simpa [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring] using hη_grad x
      nlinarith [norm_nonneg (mgradient I η x)]
    exact (mul_le_mul_of_nonneg_left hg_sq (hw_nn x)).trans_eq (mul_comm _ _)
  have h1 := mul_le_mul hA_ge hLHS_le (setIntegral_nonneg Metric.isOpen_ball.measurableSet
    fun x _ ↦ hw_nn x) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hRHS_le hB_pos.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

end ExcessCore

end IntegralStep

/-- **Global excess-vanishing theorem.**
Let `(M, g)` be a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) satisfying
`Ric ≥ -(n - 1) κ g` (`κ ≥ 0`), let `p > 1`, `y > 0`, `α > 1`, `b₁ > 0`, `b₂ : ℝ`, and let
`w : M → ℝ` be globally `C¹` with uniformly bounded squared gradient `f(z) = ‖∇w(z)‖² ≤ M_f`.
If on the open set `U = {x : M | y < f(x)}` both `w` and `f` are `C²` and satisfy
`(f(x) - y) ^ (α - 1) * (b₁ * (f(x) - y) - b₂ * ‖∇f(x)‖) ≤ ℒ_w((f - y) ^ α)(x)`,
then `f(x) ≤ y` for all `x : M`. -/
theorem norm_sq_mgradient_le_of_linearizedPLaplaceDiv_excess_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (V : TangentSpace I x), -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor x V V)
    {p y α b₁ b₂ : ℝ} (hp : 1 < p) (hy : 0 < y) (hα : 1 < α) (hb₁ : 0 < b₁)
    {w : M → ℝ} (hw₁ : ContMDiff I 𝓘(ℝ) 1 w)
    (hf_bdd : ∃ Mf : ℝ, ∀ x : M, ‖mgradient I w x‖ ^ 2 ≤ Mf)
    (hw_reg : ∀ x ∈ {z : M | y < ‖mgradient I w z‖ ^ 2},
      ContMDiffAt I 𝓘(ℝ) 2 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun z ↦ ‖mgradient I w z‖ ^ 2) x)
    (hexcess : ∀ x ∈ {z : M | y < ‖mgradient I w z‖ ^ 2},
      (‖mgradient I w x‖ ^ 2 - y) ^ (α - 1) * (b₁ * (‖mgradient I w x‖ ^ 2 - y) -
          b₂ * ‖mgradient I (fun z ↦ ‖mgradient I w z‖ ^ 2) x‖) ≤
        linearizedPLaplaceDiv I p w (fun z ↦ (‖mgradient I w z‖ ^ 2 - y) ^ α) x) :
    ∀ x : M, ‖mgradient I w x‖ ^ 2 ≤ y := by
  by_contra hnot; push Not at hnot
  obtain ⟨x₀, hx₀⟩ := hnot; obtain ⟨Mf, hMf⟩ := hf_bdd
  have hMf_gt : y < Mf := hx₀.trans_le (hMf x₀); have hMf_pos : 0 < Mf := hy.trans hMf_gt
  have : ProperSpace M := properSpace_of_completeSpace I; borelize M
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  set μ := TauCeti.riemannianVolume I M; set n : ℕ := Module.finrank ℝ E
  set f : M → ℝ := fun z ↦ ‖mgradient I w z‖ ^ 2
  set C₂ : ℝ := min 1 (p - 1); set m_p := min (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1))
  set M_p := max (y ^ (p / 2 - 1)) (Mf ^ (p / 2 - 1))
  have hC₂_pos : 0 < C₂ := lt_min zero_lt_one (sub_pos.mpr hp)
  have hm_pos : 0 < m_p := lt_min (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hMf_pos _)
  have hMp_pos : 0 < M_p := hm_pos.trans_le (le_trans (min_le_left _ _) (le_max_left _ _))
  have hα_pos : 0 < α := by linarith
  set Eκ : ℝ := (n : ℝ) + ((n : ℝ) - 1) * Real.sqrt κ
  set γ : ℝ := max 3 (max (b₂ ^ 2 / (b₁ * α * C₂ * m_p))
    (32 * α * (p + 1) ^ 2 * M_p ^ 2 * Real.exp Eκ / (b₁ * C₂ * m_p)))
  have hγ_gt2 : 2 < γ := by linarith [le_max_left 3 (max (b₂ ^ 2 / (b₁ * α * C₂ * m_p))
    (32 * α * (p + 1) ^ 2 * M_p ^ 2 * Real.exp Eκ / (b₁ * C₂ * m_p)))]
  have hγ_pos : 0 < γ := by linarith
  have hA_ge : b₁ / 2 ≤ b₁ - b₂ ^ 2 / (2 * α * γ * C₂ * m_p) := by
    have hle : b₂ ^ 2 / (2 * α * γ * C₂ * m_p) ≤ b₁ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _) :
        b₂ ^ 2 / (b₁ * α * C₂ * m_p) ≤ γ) (by positivity : 0 ≤ b₁ * α * C₂ * m_p)
      rw [div_mul_cancel₀ _ (by positivity)] at h1; linarith
    linarith
  set B_γ := 2 * α * (p + 1) ^ 2 * M_p ^ 2 / (γ * C₂ * m_p); set C_step := (b₁ / 2) / (4 * B_γ)
  have hC_step_ge : 2 * Real.exp Eκ ≤ C_step := by
    rw [show C_step = b₁ * γ * C₂ * m_p / (16 * α * (p + 1) ^ 2 * M_p ^ 2) by
      dsimp only [C_step, B_γ]; field_simp [hγ_pos.ne', hC₂_pos.ne', hm_pos.ne', hMp_pos.ne']; ring,
      le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _) : 32 * α *
      (p + 1) ^ 2 * M_p ^ 2 * Real.exp Eκ / (b₁ * C₂ * m_p) ≤ γ) (by positivity : 0 ≤ b₁ * C₂ * m_p)
    rw [div_mul_cancel₀ _ (by positivity)] at h1; linarith
  set w_ex : M → ℝ := fun z ↦ Real.posPartRpow (α + γ) (f z - y)
  have hiter : ∀ m : ℕ, C_step ^ m * ∫ x in Metric.ball x₀ 1, w_ex x ∂μ ≤
      ∫ x in Metric.ball x₀ ((m + 1 : ℕ) : ℝ), w_ex x ∂μ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => calc C_step ^ (m + 1) * ∫ x in Metric.ball x₀ 1, w_ex x ∂μ
        = C_step * (C_step ^ m * ∫ x in Metric.ball x₀ 1, w_ex x ∂μ) := by rw [pow_succ']; ring
      _ ≤ C_step * ∫ x in Metric.ball x₀ ((m + 1 : ℕ) : ℝ), w_ex x ∂μ :=
          mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ C_step)
      _ ≤ _ := excess_ball_step_le hp hy hα hMf_gt hw₁ hMf hw_reg hexcess hb₁ hγ_gt2
          hA_ge x₀ (m + 1)
  have hf_cont : Continuous f := continuous_norm_sq_mgradient hw₁
  set I₁ : ℝ := ∫ x in Metric.ball x₀ 1, w_ex x ∂μ
  have hI₁_pos : 0 < I₁ := setIntegral_posPartRpow_pos_of_gt hf_cont hx₀ (add_pos hα_pos hγ_pos)
  set C_vol : ℝ := Mf ^ (α + γ) * Real.exp Eκ * μ.real (Metric.ball x₀ 1)
  obtain ⟨m, hm_gt⟩ := pow_unbounded_of_one_lt (C_vol / I₁) one_lt_two
  have h1 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC_step_ge m)
    hI₁_pos.le).trans ((hiter m).trans (setIntegral_ball_le_doubling hdim hκ hRic hf_cont hy hMf_gt
    (add_pos hα_pos hγ_pos) hMf x₀ m))
  have h2 : (2 : ℝ) ^ m * I₁ * (Real.exp Eκ) ^ m ≤ C_vol * (Real.exp Eκ) ^ m := by
    rwa [mul_pow, show (2 : ℝ) ^ m * (Real.exp Eκ) ^ m * I₁ =
      (2 : ℝ) ^ m * I₁ * (Real.exp Eκ) ^ m by ring] at h1
  linarith [le_of_mul_le_mul_right h2 (pow_pos (Real.exp_pos Eκ) m),
    (div_lt_iff₀ hI₁_pos).mp hm_gt]

end GlobalExcessVanishing

/-! ### 3. Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness for `linearizedPLaplaceDiv_sub_rpow_ge` on
`EuclideanSpace ℝ (Fin 2)` with `w(z) = ‖z‖²`, `x = e₀`, `p = 2`, `α = 2`, and `y = 1 < 4`. -/
theorem linearizedPLaplaceDiv_sub_rpow_ge_euclideanSpace_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2); let I := 𝓘(ℝ, E₂)
    let w : E₂ → ℝ := fun z ↦ ‖z‖ ^ 2; let f : E₂ → ℝ := fun z ↦ ‖mgradient I w z‖ ^ 2
    let x₀ : E₂ := EuclideanSpace.single 0 (1 : ℝ)
    1 < f x₀ ∧ ((f x₀ - 1) / f x₀) ^ ((2 : ℝ) - 1) *
        linearizedPLaplaceDiv I 2 w (fun z ↦ f z ^ (2 : ℝ)) x₀ ≤
      linearizedPLaplaceDiv I 2 w (fun z ↦ (f z - 1) ^ (2 : ℝ)) x₀ := by
  intro E₂ I w f x₀
  have hmgrad_norm : ∀ z : E₂, ‖mgradient I w z‖ = ‖(2 : ℝ) • z‖ := fun z ↦ by
    rw [norm_mgradient_eq_norm_gradient_of_eq rfl w z, show gradient w z = (2 : ℝ) • z by
      apply ext_inner_right ℝ; intro v; rw [← InnerProductSpace.toDual_apply_apply,
        toDual_gradient, fderiv_norm_sq_apply]; simp only [smul_apply, innerSL_apply_apply]
      rw [real_inner_smul_left, two_smul, ← two_mul]]
  have hf_eq : f = fun z : E₂ ↦ 4 * ‖z‖ ^ 2 := by
    funext z; dsimp only [f]
    rw [hmgrad_norm z, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have hfx₀ : f x₀ = 4 := by
    dsimp only [f]; rw [hmgrad_norm x₀, norm_smul, Real.norm_of_nonneg (by norm_num),
      EuclideanSpace.orthonormal_single.1 0]; norm_num
  have hw_cd : ContMDiffAt I 𝓘(ℝ) 2 w x₀ :=
    ((contDiff_norm_sq ℝ (E := E₂) (n := 2)).contDiffAt).contMDiffAt
  have hf_cd : ContMDiffAt I 𝓘(ℝ) 2 f x₀ := by
    rw [hf_eq]; exact (((contDiff_norm_sq ℝ (E := E₂) (n := 2)).const_smul
      (4 : ℝ)).contDiffAt).contMDiffAt
  exact ⟨by linarith, linearizedPLaplaceDiv_sub_rpow_ge (I := I) (p := 2) (α := 2) (y := 1)
    one_lt_two (by norm_num) zero_le_one hw_cd hf_cd (by linarith)⟩

/-- Concrete `[Nontrivial]` non-vacuity witness for
`norm_sq_mgradient_le_of_linearizedPLaplaceDiv_excess_ge` on `EuclideanSpace ℝ (Fin 2)` applied to
the coordinate linear function `w(z) = z 0` (`‖∇w‖² = 1`). -/
theorem norm_sq_mgradient_le_euclideanSpace_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2); let I := 𝓘(ℝ, E₂)
    let w : E₂ → ℝ := fun z ↦ z 0
    ‖mgradient I w 0‖ ^ 2 = 1 ∧ ∀ x : E₂, ‖mgradient I w x‖ ^ 2 ≤ 1 := by
  intro E₂ I w; set e₀ : E₂ := EuclideanSpace.single 0 (1 : ℝ)
  have hf_val : ∀ z : E₂, ‖mgradient I w z‖ ^ 2 = 1 := fun z ↦ by
    rw [norm_mgradient_eq_norm_gradient_of_eq rfl w z, show gradient w z = e₀ by
      apply ext_inner_right ℝ; intro v; have hw_clm : w = EuclideanSpace.proj (0 : Fin 2) := rfl
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hw_clm,
        ContinuousLinearMap.fderiv]; change v 0 = inner ℝ e₀ v
      rw [EuclideanSpace.inner_single_left, map_one, one_mul], EuclideanSpace.orthonormal_single.1
      0, one_pow]
  have hw₁ : ContMDiff I 𝓘(ℝ) 1 w := by
    have hw_clm : w = EuclideanSpace.proj (0 : Fin 2) := rfl
    rw [hw_clm]; exact (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff.contMDiff
  have hRic : ∀ (x : E₂) (V : TangentSpace I x), -(((Module.finrank ℝ E₂ : ℝ) - 1) * (0 : ℝ)) *
      ‖V‖ ^ 2 ≤ (leviCivitaConnection I E₂).ricciTensor x V V := fun x V ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space x]; simp
  have hnot : ∀ z : E₂, ¬ 1 < ‖mgradient I w z‖ ^ 2 := fun z hz ↦ by have := hf_val z; linarith
  have hle := norm_sq_mgradient_le_of_linearizedPLaplaceDiv_excess_ge (I := I) (M := E₂)
    (by dsimp only [E₂]; rw [finrank_euclideanSpace_fin]) le_rfl hRic (p := 2) (y := 1) (α := 2)
    (b₁ := 1) (b₂ := 0) one_lt_two zero_lt_one one_lt_two zero_lt_one hw₁
    ⟨1, fun z ↦ (hf_val z).le⟩ (fun z hz ↦ False.elim (hnot z hz))
    (fun z hz ↦ False.elim (hnot z hz))
  exact ⟨hf_val 0, hle⟩

end Witness

end Manifold
