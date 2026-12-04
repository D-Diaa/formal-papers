/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.SphereHolderBootstrap

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Elliptic Regularity, Smooth Bootstrap, and Strong Minimum Principle on `Sⁿ`

Let `E` be a real inner product space of dimension `n + 1` with `n > 2`, and let
`Sⁿ = sphere (0 : E) 1` carry its canonical analytic round Riemannian metric
(`TauCeti.sphereRoundMetric`). Write `pₙ = 2 n / (n - 2)` (`TauCeti.Yamabe.criticalExponent n`) and
`aₙ = 4 (n - 1) / (n - 2)` (`TauCeti.Yamabe.conformalCoefficient n`).

Building on the conformal stereographic pullback and local De Giorgi–Schauder `C²` bootstrap on
coordinate balls in `PaperLib.Analysis.Sobolev.SharpSobolev.SphereHolderBootstrap`, this module
establishes:

1. **Hopf's strong minimum principle (`u > 0` everywhere or `u = 0`)**:
   `eq_zero_or_forall_pos_of_conformal_laplacian_sphere` applies Hopf's strong minimum principle
   (`TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn`) to the conformal pullback
   `w_rep = U · (u_rep ∘ Φ)` on preconnected `ℝⁿ` across two poles to prove that any nonnegative
   `C²` conformal solution either vanishes identically or is strictly positive everywhere on `Sⁿ`.
2. **Global `C²` gluing and classical Laplace–Beltrami PDE**:
   `exists_contMDiff_two_and_pos_or_zero_of_weak_pde_sphere` (and its `C¹`-potential specialization
   `exists_contMDiff_two_and_pos_or_zero_of_weak_yamabe_sphere`) glues the local `C²` conformal
   representatives into a global `C²` representative `u_rep : Sⁿ → ℝ` solving
   `c₀ * u_rep - aₙ * Δ_{Sⁿ} u_rep = V * u_rep ^ (pₙ - 1)` pointwise everywhere on `Sⁿ` and
   satisfying the dichotomy `(u = 0 ∧ ∀ x, u_rep x = 0) ∨ (u ≠ 0 ∧ ∀ x, 0 < u_rep x)`.
3. **`C^∞` Poisson/Schauder bootstrap for smooth potentials `V ∈ C^∞(Sⁿ)`**:
   First, `contDiffOn_add_two_of_neg_laplacian_eq` proves linear interior higher-regularity
   induction for classical Euclidean Poisson solutions: if `w ∈ C²(Ω)` satisfies `-Δw = f` on an
   open set `Ω ⊆ ℝⁿ` with `f ∈ C^{k + 1}(Ω)`, then `w ∈ C^{k + 2}(Ω)` (and `w ∈ C^∞(Ω)` when
   `f ∈ C^∞(Ω)` via `contDiffOn_top_of_neg_laplacian_eq`), by differentiating the weak Poisson
   equation along coordinate directions and applying interior `C²` regularity inductively. When
   `V ∈ C^∞(Sⁿ)` and `u ≠ 0`, strict positivity `u_rep > 0` makes `t ↦ t ^ (pₙ - 1)` smooth along
   `w_v > 0`, bootstrapping `w_v` to `C^∞` on `ℝⁿ` and upgrading `u_rep` to
   `ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u_rep` (`exists_contMDiff_top_and_pos_or_zero_of_weak_pde_sphere`).

## Main declarations

* `TauCeti.Manifold.SobolevH1.eq_zero_or_forall_pos_of_conformal_laplacian_sphere`:
  Hopf strong minimum principle on `Sⁿ` via conformal Euclidean pullback.
* `TauCeti.Manifold.SobolevH1.exists_contMDiff_two_and_pos_or_zero_of_weak_pde_sphere`:
  global `C²` regularity, classical Laplace–Beltrami PDE, and strict positivity dichotomy for
  locally Hölder potentials `V`.
* `TauCeti.Manifold.SobolevH1.exists_contMDiff_two_and_pos_or_zero_of_weak_yamabe_sphere`:
  specialization of `C²` regularity to `C¹` potentials `V`.
* `TauCeti.Manifold.SobolevH1.contDiffOn_add_two_of_neg_laplacian_eq`,
  `TauCeti.Manifold.SobolevH1.contDiffOn_top_of_neg_laplacian_eq`:
  interior `C^{k + 2}` and `C^∞` bootstrap for classical Poisson solutions `-Δw = f`.
* `TauCeti.Manifold.SobolevH1.contMDiff_top_of_contMDiff_two_pos_sphere`:
  upgrade of a strictly positive `C²` classical conformal Laplace–Beltrami solution on `Sⁿ` to
  `C^∞` when `ContMDiff (𝓡 n) 𝓘(ℝ) ∞ V`.
* `TauCeti.Manifold.SobolevH1.exists_contMDiff_top_and_pos_or_zero_of_weak_pde_sphere`:
  full `C^∞` regularity, classical PDE, and strict positivity dichotomy for smooth potentials
  `ContMDiff (𝓡 n) 𝓘(ℝ) ∞ V`.
-/

public section

noncomputable section

open Bundle Filter Function InnerProductSpace Laplacian LineDeriv MeasureTheory Metric Module Set
open TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Topology

namespace TauCeti.Manifold.SobolevH1

/-! ### Global `C²` Gluing, Classical Laplace–Beltrami PDE, and Strong Minimum Principle -/

section GlobalRegularity

private instance instIsManifoldOneSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)] :
    IsManifold (𝓡 n) 1 (sphere (0 : E) 1) :=
  IsManifold.of_le (n := ω) (by simp)

private instance instIsManifoldTopSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)] :
    IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) :=
  IsManifold.of_le (n := ω) (by simp)

/-- **Strong minimum principle on the round sphere `Sⁿ` (`n > 2`) via conformal Euclidean
pullback.**
Let `u_rep : Sⁿ → ℝ` be `C²` and nonnegative (`∀ x, 0 ≤ u_rep x`). Suppose that for every pole
`v ∈ Sⁿ`, the conformal pullback `w_v(y) = U(y) · u_rep(Φ_v(y))` satisfies
`-Δ w_v = conformalForcing c₀ V v w_v` on `ℝⁿ`. Then either `u_rep = 0` everywhere on `Sⁿ` or
`∀ x : Sⁿ, 0 < u_rep x`. -/
theorem eq_zero_or_forall_pos_of_conformal_laplacian_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (hn : 2 < n) {u_rep : sphere (0 : E) 1 → ℝ} (hu_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u_rep)
    (hu_nonneg : ∀ x, 0 ≤ u_rep x) {c₀ : ℝ} {V : sphere (0 : E) 1 → ℝ} (hV : Continuous V)
    (hΔ_chart : ∀ (v : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)),
      -Δ (fun z ↦ Yamabe.bubble 1 0 z * u_rep (equatorialStereoInv v z)) y =
        conformalForcing c₀ V v
          (fun z ↦ Yamabe.bubble 1 0 z * u_rep (equatorialStereoInv v z)) y) :
    (∀ x, u_rep x = 0) ∨ (∀ x, 0 < u_rep x) := by
  by_cases hpos : ∀ x, 0 < u_rep x
  · exact Or.inr hpos
  · left
    push Not at hpos
    obtain ⟨x₀, hx₀_le⟩ := hpos
    have hx₀_eq : u_rep x₀ = 0 := le_antisymm hx₀_le (hu_nonneg x₀)
    have hzero_compl : ∀ (v x₁ : sphere (0 : E) 1), x₁ ≠ v → u_rep x₁ = 0 →
        ∀ x : sphere (0 : E) 1, x ≠ v → u_rep x = 0 := by
      intro v x₁ hx₁v hx₁0
      set w : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun z ↦ Yamabe.bubble 1 0 z * u_rep (equatorialStereoInv v z)
      have hw_c2 : ContDiff ℝ 2 w :=
        ((Yamabe.contDiff_bubble (E := EuclideanSpace ℝ (Fin n)) (m := 2) 1 0)).mul
          (hu_c2.comp (contMDiff_equatorialStereoInv v)).contDiff
      have hw_nonneg : ∀ z, 0 ≤ w z := fun z ↦
        mul_nonneg (Yamabe.bubble_pos one_pos 0 z).le (hu_nonneg _)
      set y₁ : EuclideanSpace ℝ (Fin n) := (2⁻¹ : ℝ) • stereographic' n v x₁
      have hΦy₁ : equatorialStereoInv v y₁ = x₁ := equatorialStereoInv_half_smul_stereographic' hx₁v
      have hwy₁ : w y₁ = 0 := by dsimp only [w]; rw [hΦy₁, hx₁0, mul_zero]
      set p := Yamabe.criticalExponent n
      have hp2 : 0 < p - 2 := by linarith [Yamabe.two_lt_criticalExponent hn]
      set c_pos : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
        |(Yamabe.conformalCoefficient n)⁻¹| * |V (equatorialStereoInv v z)| *
            (w z) ^ (p - 2) +
          |(((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀)| *
            (2 / (1 + ‖z‖ ^ 2)) ^ 2
      have hc_cont : Continuous c_pos := by
        have hcV : Continuous (fun z ↦ |V (equatorialStereoInv v z)|) :=
          (hV.comp (contMDiff_equatorialStereoInv (n := n) (m := 0) v).continuous).abs
        have hcw_pow : Continuous (fun z ↦ (w z) ^ (p - 2)) :=
          Continuous.rpow_const hw_c2.continuous fun z ↦ Or.inr hp2.le
        have hcden : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ (2 / (1 + ‖z‖ ^ 2)) ^ 2) :=
          (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
            fun z ↦ ne_of_gt (by positivity : 0 < 1 + ‖z‖ ^ 2)).pow 2
        exact ((continuous_const.mul hcV).mul hcw_pow).add (continuous_const.mul hcden)
      have hc_nonneg : ∀ z, 0 ≤ c_pos z := fun z ↦ by
        dsimp only [c_pos]
        exact add_nonneg
          (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Real.rpow_nonneg (hw_nonneg z) _))
          (mul_nonneg (abs_nonneg _) (by positivity))
      have hsuper : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
          Δ w z + fderiv ℝ w z 0 ≤ c_pos z * w z := by
        intro z _
        rw [ContinuousLinearMap.map_zero, add_zero]
        have hΔz := hΔ_chart v z
        have hfor : -conformalForcing c₀ V v w z ≤ c_pos z * w z := by
          rw [conformalForcing_apply, max_eq_left (hw_nonneg z)]
          have hw_pow : (w z) ^ (p - 1) = (w z) ^ (p - 2) * w z := by
            rcases eq_or_lt_of_le (hw_nonneg z) with hz0 | hz_pos
            · rw [← hz0, Real.zero_rpow (by linarith), mul_zero]
            · rw [← Real.rpow_add_one hz_pos.ne' (p - 2)]; congr 1; ring
          change -((Yamabe.conformalCoefficient n)⁻¹ * V (equatorialStereoInv v z) *
                (w z) ^ (p - 1) +
              (((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀) *
                (2 / (1 + ‖z‖ ^ 2)) ^ 2 * w z) ≤ _
          rw [hw_pow]
          have h1 : -((Yamabe.conformalCoefficient n)⁻¹ * V (equatorialStereoInv v z) *
                ((w z) ^ (p - 2) * w z)) ≤
              |(Yamabe.conformalCoefficient n)⁻¹| * |V (equatorialStereoInv v z)| *
                (w z) ^ (p - 2) * w z := by
            have habs := neg_le_abs ((Yamabe.conformalCoefficient n)⁻¹ *
              V (equatorialStereoInv v z))
            have hmul := mul_le_mul_of_nonneg_right habs
              (mul_nonneg (Real.rpow_nonneg (hw_nonneg z) (p - 2)) (hw_nonneg z))
            rw [abs_mul] at hmul
            linarith
          have h2 : -((((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀) *
                (2 / (1 + ‖z‖ ^ 2)) ^ 2 * w z) ≤
              |(((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀)| *
                (2 / (1 + ‖z‖ ^ 2)) ^ 2 * w z := by
            have habs := neg_le_abs
              (((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀)
            have hmul := mul_le_mul_of_nonneg_right habs
              (mul_nonneg (by positivity : 0 ≤ (2 / (1 + ‖z‖ ^ 2)) ^ 2) (hw_nonneg z))
            linarith
          dsimp only [c_pos]; linarith
        linarith
      have hcbdd : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
          (𝓝 z).IsBoundedUnder (· ≤ ·) c_pos := fun z _ ↦
        (hc_cont.continuousAt).tendsto.isBoundedUnder_le
      have hbbdd : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
          (𝓝 z).IsBoundedUnder (· ≤ ·)
            (fun _ : EuclideanSpace ℝ (Fin n) ↦ ‖(0 : EuclideanSpace ℝ (Fin n))‖) :=
        fun _ _ ↦ isBoundedUnder_const
      have hmin : IsMinOn w univ y₁ := fun z _ ↦ hwy₁.symm ▸ hw_nonneg z
      have heq_const := TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
        isOpen_univ (mem_univ y₁) isPreconnected_univ
        (fun z _ ↦ hw_c2.contDiffAt) (fun z _ ↦ hc_nonneg z) hcbdd hbbdd hsuper
        hwy₁.le hmin
      intro x hxv
      set y := (2⁻¹ : ℝ) • stereographic' n v x
      have hwy : w y = 0 := by
        have h := heq_const (mem_univ y)
        simpa only [const_apply, hwy₁] using h
      dsimp only [w] at hwy
      rw [equatorialStereoInv_half_smul_stereographic' hxv] at hwy
      exact (mul_eq_zero.1 hwy).resolve_left (Yamabe.bubble_pos one_pos 0 y).ne'
    have hx₀_neg : x₀ ≠ -x₀ := ne_neg_of_mem_unit_sphere ℝ x₀
    have hzero_not_neg := hzero_compl (-x₀) x₀ hx₀_neg hx₀_eq
    intro x
    by_cases hx : x ≠ -x₀
    · exact hzero_not_neg x hx
    · push Not at hx; subst hx
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
      let z := equatorialStereoInv (-x₀) e₀
      have hz_ne_neg : z ≠ -x₀ := equatorialStereoInv_ne (-x₀) e₀
      have hz0 : u_rep z = 0 := hzero_not_neg z hz_ne_neg
      have hz_ne_x₀ : z ≠ x₀ := by
        intro hzx₀
        have heq_Φ : equatorialStereoInv (n := n) (-x₀) e₀ =
            equatorialStereoInv (n := n) (-x₀) 0 := by
          change z = _
          rw [hzx₀, equatorialStereoInv_apply, smul_zero]
          have hst : stereographic' n (-x₀) x₀ = 0 := by
            simpa only [neg_neg] using stereographic'_apply_neg (n := n) (-x₀)
          rw [← hst, (stereographic' n (-x₀)).left_inv (by simpa using hx₀_neg)]
        have hinj : e₀ = 0 := equatorialStereoInv_injective (-x₀) heq_Φ
        have hnorm1 : ‖e₀‖ = 1 := by simp [e₀]
        rw [hinj, norm_zero] at hnorm1; norm_num at hnorm1
      exact hzero_compl x₀ z hz_ne_x₀ hz0 (-x₀) hx₀_neg.symm

/-- For any `C²` nonnegative function `u_rep : Sⁿ → ℝ` solving the classical conformal
Laplace–Beltrami equation `c₀ * u_rep - aₙ * Δ_{Sⁿ} u_rep = V * u_rep ^ (pₙ - 1)` everywhere on
`Sⁿ`, its conformal stereographic pullback `w_v(z) = U(z) * u_rep(Φ_v(z))` satisfies the classical
Euclidean Poisson equation `-Δ w_v = conformalForcing c₀ V v w_v` everywhere on `ℝⁿ`. -/
private theorem neg_laplacian_bubble_mul_comp_eq_conformalForcing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 2 < n)
    {c₀ : ℝ} {V : sphere (0 : E) 1 → ℝ} (hV : Continuous V)
    {u_rep : sphere (0 : E) 1 → ℝ} (hu_rep_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u_rep)
    (hu_rep_nonneg : ∀ x, 0 ≤ u_rep x)
    (hu_rep_pde : ∀ x : sphere (0 : E) 1,
      c₀ * u_rep x - Yamabe.conformalCoefficient n * Manifold.laplaceBeltrami (𝓡 n) u_rep x =
        V x * (u_rep x) ^ (Yamabe.criticalExponent n - 1))
    (v : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    -Δ (fun z ↦ Yamabe.bubble 1 0 z * u_rep (equatorialStereoInv v z)) y =
      conformalForcing c₀ V v
        (fun z ↦ Yamabe.bubble 1 0 z * u_rep (equatorialStereoInv v z)) y := by
  let _ : IsManifold (𝓡 n) 1 (sphere (0 : E) 1) := instIsManifoldOneSphere
  let _ : IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) := instIsManifoldTopSphere
  let U : EuclideanSpace ℝ (Fin n) → ℝ := Yamabe.bubble 1 0
  have hU_smooth : ContDiff ℝ ∞ U := Yamabe.contDiff_bubble 1 0
  let w_v : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ U z * u_rep (equatorialStereoInv v z)
  have hw_v_c2 : ContDiff ℝ 2 w_v :=
    (hU_smooth.of_le (by simp)).mul (hu_rep_c2.comp (contMDiff_equatorialStereoInv v)).contDiff
  let D_err : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ -Δ w_v z - conformalForcing c₀ V v w_v z
  have hfor_c : Continuous (conformalForcing c₀ V v w_v) := by
    rw [conformalForcing_def]
    have hp1_0 : 0 ≤ Yamabe.criticalExponent n - 1 := by
      linarith [Yamabe.two_lt_criticalExponent hn]
    have hcV : Continuous (fun z ↦ V (equatorialStereoInv v z)) :=
      hV.comp (contMDiff_equatorialStereoInv (n := n) (m := 0) v).continuous
    have hcm : Continuous (fun z ↦ (max (w_v z) 0) ^ (Yamabe.criticalExponent n - 1)) :=
      Continuous.rpow_const (hw_v_c2.continuous.max continuous_const) fun _ ↦ Or.inr hp1_0
    have hcd : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ (2 / (1 + ‖z‖ ^ 2)) ^ 2) :=
      (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun z ↦ ne_of_gt (by positivity : 0 < 1 + ‖z‖ ^ 2)).pow 2
    exact ((continuous_const.mul hcV).mul hcm).add
      ((continuous_const.mul hcd).mul hw_v_c2.continuous)
  have hD_cont : Continuous D_err := hw_v_c2.continuous_laplacian.neg.sub hfor_c
  have hD_int_zero : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ z, ψ z • D_err z = 0 := by
    intro ψ hψ_sm hψ_supp
    have hibp : ∫ z, ψ z * (-Δ w_v z) = ∫ z, ⟪∇ w_v z, ∇ ψ z⟫_ℝ := by
      have h1 := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
        hw_v_c2 (hψ_sm.of_le (by simp)) hψ_supp
      rw [h1, ← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    let φ_S : sphere (0 : E) 1 → ℝ := stereoPullbackDivBubble v ψ
    have hφ_S_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ_S :=
      contMDiff_stereoPullbackDivBubble v hψ_sm hψ_supp
    have hconf := integral_inner_gradient_bubble_mul_eq hn v (hu_rep_c2.of_le (by simp))
      (hψ_sm.of_le (by simp)) hψ_supp
    have hgreen_S : ∫ x, ⟪Manifold.mgradient (𝓡 n) u_rep x, Manifold.mgradient (𝓡 n) φ_S x⟫_ℝ
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
        ∫ x, -Manifold.laplaceBeltrami (𝓡 n) u_rep x * φ_S x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
      have hg1 := Manifold.integral_mul_laplaceBeltrami
        (hφ_S_sm.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hu_rep_c2
      have hsymm : ∫ x, ⟪Manifold.mgradient (𝓡 n) u_rep x, Manifold.mgradient (𝓡 n) φ_S x⟫_ℝ
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
          ∫ x, ⟪Manifold.mgradient (𝓡 n) φ_S x, Manifold.mgradient (𝓡 n) u_rep x⟫_ℝ
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
      rw [hsymm, ← neg_neg (∫ x, ⟪Manifold.mgradient (𝓡 n) φ_S x, _⟫_ℝ ∂_), ← hg1,
        ← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hi_g1 : Integrable
        (fun x ↦ ⟪Manifold.mgradient (𝓡 n) u_rep x, Manifold.mgradient (𝓡 n) φ_S x⟫_ℝ)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      (Manifold.continuous_inner_mgradient (hu_rep_c2.of_le (by simp))
        (hφ_S_sm.of_le (by simp))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_g2 : Integrable (fun x ↦ ((n : ℝ) * (n - 2) / 4) * u_rep x * φ_S x)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ((continuous_const.mul hu_rep_c2.continuous).mul
        hφ_S_sm.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_lap : Integrable (fun x ↦ -Manifold.laplaceBeltrami (𝓡 n) u_rep x * φ_S x)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ((Manifold.continuous_laplaceBeltrami hu_rep_c2).neg.mul
        hφ_S_sm.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have han_pos : 0 < Yamabe.conformalCoefficient n := Yamabe.conformalCoefficient_pos hn
    have hlhs_eq_for : ∫ z, ψ z * (-Δ w_v z) =
        ∫ z, ψ z * conformalForcing c₀ V v w_v z := by
      rw [hibp]
      change (∫ z, ⟪∇ (fun y ↦ Yamabe.bubble 1 0 y * u_rep (equatorialStereoInv v y)) z,
        ∇ ψ z⟫_ℝ) = _
      rw [hconf, integral_add hi_g1 hi_g2, hgreen_S, ← integral_add hi_lap hi_g2]
      have hpde_sub : ∀ x, -Manifold.laplaceBeltrami (𝓡 n) u_rep x * φ_S x +
            ((n : ℝ) * (n - 2) / 4) * u_rep x * φ_S x =
          ((Yamabe.conformalCoefficient n)⁻¹ *
            (V x * (u_rep x) ^ (Yamabe.criticalExponent n - 1) - c₀ * u_rep x) +
            ((n : ℝ) * (n - 2) / 4) * u_rep x) * φ_S x := fun x ↦ by
        have hx := hu_rep_pde x
        have hlap_x : -Manifold.laplaceBeltrami (𝓡 n) u_rep x =
            (Yamabe.conformalCoefficient n)⁻¹ *
              (V x * (u_rep x) ^ (Yamabe.criticalExponent n - 1) - c₀ * u_rep x) := by
          rw [inv_mul_eq_div, eq_div_iff han_pos.ne']; linarith
        rw [hlap_x]; ring
      simp_rw [hpde_sub]
      rw [integral_comp_equatorialStereoInv (by omega) v]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      have hφ_z : φ_S (equatorialStereoInv v z) = ψ z / U z :=
        stereoPullbackDivBubble_equatorialStereoInv v ψ z
      have hfor_z := conformalForcing_mul_div_bubble_eq hn c₀ V v
        (hu_rep_nonneg (equatorialStereoInv v z)) z (ψ z)
      have hw_z : conformalForcing c₀ V v w_v z =
          conformalForcing c₀ V v (fun _ ↦ U z * u_rep (equatorialStereoInv v z)) z := by
        simp only [conformalForcing_apply, w_v]
      rw [hw_z, mul_comm (ψ z), hfor_z, hφ_z]
      ring
    have hi_z1 : Integrable (fun z ↦ ψ z * (-Δ w_v z)) :=
      (hψ_sm.continuous.mul hw_v_c2.continuous_laplacian.neg).integrable_of_hasCompactSupport
        hψ_supp.mul_right
    have hi_z2 : Integrable (fun z ↦ ψ z * conformalForcing c₀ V v w_v z) :=
      (hψ_sm.continuous.mul hfor_c).integrable_of_hasCompactSupport hψ_supp.mul_right
    have hdiff : ∫ z, (ψ z * (-Δ w_v z) - ψ z * conformalForcing c₀ V v w_v z) = 0 := by
      rw [integral_sub hi_z1 hi_z2, hlhs_eq_for, sub_self]
    rw [← hdiff]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [D_err, smul_eq_mul]; ring)
  have hD_ae0 : D_err =ᵐ[volume] 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hD_cont.locallyIntegrable hD_int_zero
  have hD_eq0 : D_err = 0 := Measure.eq_of_ae_eq hD_ae0 hD_cont continuous_const
  have hy := congrFun hD_eq0 y
  dsimp only [D_err, Pi.zero_apply] at hy
  linarith

/-- Any `C²` representative `u_rep : Sⁿ → ℝ` of `toLp u` for a weak solution `u ∈ H¹(Sⁿ)` of
`∫ c₀ u φ dV + aₙ D(u, φ) = ∫ V u^(pₙ - 1) φ dV` satisfies the classical Laplace–Beltrami PDE
`c₀ * u_rep x - aₙ * Δ_{Sⁿ} u_rep x = V x * (u_rep x) ^ (pₙ - 1)` at every `x : Sⁿ`. -/
private theorem classical_pde_of_weak_pde_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 2 < n)
    {c₀ : ℝ} {V : sphere (0 : E) 1 → ℝ} (hV : Continuous V)
    {u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)}
    (hPDE : ∀ φ : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      ∫ x, c₀ * toLp u x * toLp φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
        Yamabe.conformalCoefficient n * dirichletForm u φ =
        ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
    {u_rep : sphere (0 : E) 1 → ℝ} (hu_rep_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u_rep)
    (hu_rep_ae : toLp u =ᵐ[riemannianVolume (𝓡 n) (sphere (0 : E) 1)] u_rep)
    (x : sphere (0 : E) 1) :
    c₀ * u_rep x - Yamabe.conformalCoefficient n * Manifold.laplaceBeltrami (𝓡 n) u_rep x =
      V x * (u_rep x) ^ (Yamabe.criticalExponent n - 1) := by
  let _ : IsManifold (𝓡 n) 1 (sphere (0 : E) 1) := instIsManifoldOneSphere
  let _ : IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) := instIsManifoldTopSphere
  let R_err : sphere (0 : E) 1 → ℝ := fun z ↦
    c₀ * u_rep z - Yamabe.conformalCoefficient n * Manifold.laplaceBeltrami (𝓡 n) u_rep z -
      V z * (u_rep z) ^ (Yamabe.criticalExponent n - 1)
  have hp1_pos : 0 ≤ Yamabe.criticalExponent n - 1 := by
    linarith [Yamabe.two_lt_criticalExponent hn]
  have hpow_c : Continuous (fun z ↦ (u_rep z) ^ (Yamabe.criticalExponent n - 1)) :=
    Continuous.rpow_const hu_rep_c2.continuous fun _ ↦ Or.inr hp1_pos
  have hR_cont : Continuous R_err :=
    ((continuous_const.mul hu_rep_c2.continuous).sub
      (continuous_const.mul (Manifold.continuous_laplaceBeltrami hu_rep_c2))).sub
      (hV.mul hpow_c)
  have hR_int_zero : ∀ g_test : sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g_test → HasCompactSupport g_test →
      ∫ z, g_test z • R_err z ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0 := by
    intro g_test hg_smooth _
    let φ_sm : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯ := ⟨g_test, hg_smooth⟩
    have hpde_φ := hPDE (ofSmooth φ_sm)
    have hφ_ae := toLp_ofSmooth_ae_eq φ_sm
    rw [dirichletForm_ofSmooth_right] at hpde_φ
    have h_lap : ∫ z, toLp u z * -Manifold.laplaceBeltrami (𝓡 n) φ_sm z
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
        ∫ z, -Manifold.laplaceBeltrami (𝓡 n) u_rep z * g_test z
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
      have h1 : ∫ z, toLp u z * -Manifold.laplaceBeltrami (𝓡 n) φ_sm z
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
          ∫ z, u_rep z * -Manifold.laplaceBeltrami (𝓡 n) g_test z
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
        integral_congr_ae (hu_rep_ae.mono fun z hz ↦ by dsimp only [φ_sm]; rw [hz]; rfl)
      have hgreen := Manifold.integral_mul_laplaceBeltrami_right_eq_left
        hu_rep_c2 (HasCompactSupport.of_compactSpace _) (hg_smooth.of_le (by simp))
      have h2 : ∫ z, u_rep z * -Manifold.laplaceBeltrami (𝓡 n) g_test z
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
          -(∫ z, u_rep z * Manifold.laplaceBeltrami (𝓡 n) g_test z
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
        rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      have h3 : -(∫ z, Manifold.laplaceBeltrami (𝓡 n) u_rep z * g_test z
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) =
          ∫ z, -Manifold.laplaceBeltrami (𝓡 n) u_rep z * g_test z
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
        rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      rw [h1, h2, hgreen, h3]
    have hc0_eq : ∫ z, c₀ * toLp u z * toLp (ofSmooth φ_sm) z
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
        ∫ z, c₀ * u_rep z * g_test z ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_rep_ae, hφ_ae] with z huz hφz
      dsimp only [φ_sm] at hφz ⊢; rw [huz, hφz]; rfl
    have hV_eq : ∫ z, V z * (toLp u z) ^ (Yamabe.criticalExponent n - 1) * toLp (ofSmooth φ_sm) z
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
        ∫ z, V z * (u_rep z) ^ (Yamabe.criticalExponent n - 1) * g_test z
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_rep_ae, hφ_ae] with z huz hφz
      dsimp only [φ_sm] at hφz ⊢; rw [huz, hφz]; rfl
    rw [hc0_eq, h_lap, hV_eq, ← integral_const_mul (Yamabe.conformalCoefficient n)] at hpde_φ
    have hi1 : Integrable (fun z ↦ c₀ * u_rep z * g_test z)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ((continuous_const.mul hu_rep_c2.continuous).mul
        hg_smooth.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable
        (fun z ↦ Yamabe.conformalCoefficient n *
          (-Manifold.laplaceBeltrami (𝓡 n) u_rep z * g_test z))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      (continuous_const.mul ((Manifold.continuous_laplaceBeltrami hu_rep_c2).neg.mul
        hg_smooth.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable
        (fun z ↦ V z * (u_rep z) ^ (Yamabe.criticalExponent n - 1) * g_test z)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ((hV.mul hpow_c).mul hg_smooth.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub_zero : ∫ z, ((fun z ↦ c₀ * u_rep z * g_test z) z +
          (fun z ↦ Yamabe.conformalCoefficient n *
            (-Manifold.laplaceBeltrami (𝓡 n) u_rep z * g_test z)) z -
          (fun z ↦ V z * (u_rep z) ^ (Yamabe.criticalExponent n - 1) * g_test z) z)
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0 := by
      have h12 : Integrable (fun z ↦ c₀ * u_rep z * g_test z +
          Yamabe.conformalCoefficient n * (-Manifold.laplaceBeltrami (𝓡 n) u_rep z * g_test z))
          (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := hi1.add hi2
      rw [integral_sub h12 hi3, integral_add hi1 hi2]
      linarith
    rw [← hsub_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [R_err, smul_eq_mul]; ring)
  have hR_ae0 : R_err =ᵐ[riemannianVolume (𝓡 n) (sphere (0 : E) 1)] 0 :=
    ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 n)
      (hR_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).locallyIntegrable
      hR_int_zero
  have hR_eq0 : R_err = 0 := Measure.eq_of_ae_eq hR_ae0 hR_cont continuous_const
  have hx := congrFun hR_eq0 x
  dsimp only [R_err, Pi.zero_apply] at hx
  linarith

/-- **Full Elliptic Regularity (`L^q → C^{0, α} → C²`), Classical PDE, and Strong Minimum Principle
on the Round Sphere `Sⁿ` (`n > 2`).**

Let `u ∈ SobolevH1 (𝓡 n) (sphere (0 : E) 1)` be a.e. nonnegative (`0 ≤ᵐ toLp u`) and satisfy the
weak critical-exponent equation
`∫ x, c₀ * toLp u x * toLp φ x dV + aₙ * dirichletForm u φ =
  ∫ x, V x * (toLp u x) ^ (pₙ - 1) * toLp φ x dV`
for all `φ ∈ H¹(Sⁿ)`, where `V : Sⁿ → ℝ` is continuous and locally Hölder continuous in equatorial
stereographic charts, assuming the Sobolev embedding bound `H¹(Sⁿ) ↪ L^{pₙ}(Sⁿ)`.

Then there exists a global `C²` representative `u_rep : Sⁿ → ℝ` such that:
1. `ContMDiff (𝓡 n) 𝓘(ℝ) 2 u_rep`;
2. `toLp u =ᵐ[dV] u_rep`;
3. `0 ≤ u_rep x` for all `x : Sⁿ`;
4. `c₀ * u_rep x - aₙ * Manifold.laplaceBeltrami (𝓡 n) u_rep x = V x * (u_rep x) ^ (pₙ - 1)`
   classically at every `x : Sⁿ`;
5. Either `u = 0` (and `u_rep = 0` everywhere), or `∀ x : Sⁿ, 0 < u_rep x`. -/
theorem exists_contMDiff_two_and_pos_or_zero_of_weak_pde_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 2 < n)
    {c₀ : ℝ} {V : sphere (0 : E) 1 → ℝ} (hV : Continuous V)
    (hV_hold : ∀ v : sphere (0 : E) 1, ∃ α_V K_V : ℝ≥0, 0 < α_V ∧ α_V ≤ 1 ∧
      HolderOnWith K_V α_V (fun y ↦ V (equatorialStereoInv (n := n) v y)) (ball 0 1))
    (hSob : ∃ C > 0, ∀ v : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      MemLp (toLp v) (ENNReal.ofReal (Yamabe.criticalExponent n))
          (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
        (∫ x, |toLp v x| ^ Yamabe.criticalExponent n
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ (2 / Yamabe.criticalExponent n) ≤
          C * (∫ x, (toLp v x) ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
            dirichletForm v v))
    {u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1), 0 ≤ toLp u x)
    (hPDE : ∀ φ : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      ∫ x, c₀ * toLp u x * toLp φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
        Yamabe.conformalCoefficient n * dirichletForm u φ =
        ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :
    ∃ u_rep : sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) 2 u_rep ∧
      (toLp u =ᵐ[riemannianVolume (𝓡 n) (sphere (0 : E) 1)] u_rep) ∧
      (∀ x : sphere (0 : E) 1, 0 ≤ u_rep x) ∧
      (∀ x : sphere (0 : E) 1,
        c₀ * u_rep x - Yamabe.conformalCoefficient n * Manifold.laplaceBeltrami (𝓡 n) u_rep x =
          V x * (u_rep x) ^ (Yamabe.criticalExponent n - 1)) ∧
      ((u = 0 ∧ ∀ x, u_rep x = 0) ∨ (u ≠ 0 ∧ ∀ x, 0 < u_rep x)) := by
  let _ : IsManifold (𝓡 n) 1 (sphere (0 : E) 1) := instIsManifoldOneSphere
  let _ : IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) := instIsManifoldTopSphere
  have hu_lp := memLp_forall_of_weak_pde_const hn hV hSob hu0 hPDE
  choose g hg_c2 hg_nonneg hg_ae _ using
    fun v : sphere (0 : E) 1 ↦
      exists_contDiffOn_two_conformal_ball hn c₀ hV hV_hold v hu0 hu_lp hPDE
  let U : EuclideanSpace ℝ (Fin n) → ℝ := Yamabe.bubble 1 0
  have hU_smooth : ContDiff ℝ ∞ U := Yamabe.contDiff_bubble 1 0
  let ψ_inv (v x : sphere (0 : E) 1) : EuclideanSpace ℝ (Fin n) :=
    (2⁻¹ : ℝ) • stereographic' n v x
  let O_cap (v : sphere (0 : E) 1) : Set (sphere (0 : E) 1) :=
    {x : sphere (0 : E) 1 | x ≠ v ∧ ψ_inv v x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1}
  have hO_open (v : sphere (0 : E) 1) : IsOpen (O_cap v) := by
    have h1 : IsOpen ({v}ᶜ : Set (sphere (0 : E) 1)) := isOpen_compl_singleton
    have hcont : ContinuousOn (ψ_inv v) {v}ᶜ :=
      ((stereographic' n v).continuousOn.const_smul (2⁻¹ : ℝ)).mono
        (by simp [stereographic'_source])
    exact hcont.isOpen_inter_preimage h1 isOpen_ball
  have hneg_mem_O (p : sphere (0 : E) 1) : p ∈ O_cap (-p) := by
    refine ⟨ne_neg_of_mem_unit_sphere ℝ p, ?_⟩
    have hst : stereographic' n (-p) p = 0 := by
      simpa only [neg_neg] using stereographic'_apply_neg (n := n) (-p)
    dsimp only [ψ_inv]
    rw [hst, smul_zero]
    exact mem_ball_self one_pos
  let loc_u (v x : sphere (0 : E) 1) : ℝ :=
    g v (ψ_inv v x) / U (ψ_inv v x)
  have hloc_c2 (v : sphere (0 : E) 1) : ContMDiffOn (𝓡 n) 𝓘(ℝ) 2 (loc_u v) (O_cap v) := by
    have hst_c2 : ContMDiffOn (𝓡 n) (𝓡 n) 2 (stereographic' n v) {v}ᶜ := by
      have hm := contMDiffOn_chart (I := 𝓡 n) (n := ∞) (x := -v)
      rw [TauCeti.chartAt_sphere, neg_neg] at hm
      exact (hm.of_le (by simp)).mono (by simp)
    have hψ_c2 : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 (ψ_inv v) (O_cap v) := by
      have hlin : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2
          (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) • y) :=
        (ContinuousLinearMap.lsmul ℝ ℝ (2⁻¹ : ℝ)).contDiff.contMDiff
      exact hlin.comp_contMDiffOn (hst_c2.mono fun _ hx ↦ hx.1)
    have hg_comp : ContMDiffOn (𝓡 n) 𝓘(ℝ) 2 (fun x ↦ g v (ψ_inv v x)) (O_cap v) :=
      (hg_c2 v).contMDiffOn.comp hψ_c2 fun _ hx ↦ hx.2
    have hU_comp : ContMDiffOn (𝓡 n) 𝓘(ℝ) 2 (fun x ↦ U (ψ_inv v x)) (O_cap v) :=
      ((hU_smooth.of_le (by simp)).contMDiff).comp_contMDiffOn hψ_c2
    exact hg_comp.div₀ hU_comp fun x _ ↦ (Yamabe.bubble_pos one_pos 0 _).ne'
  have hloc_ae (v : sphere (0 : E) 1) :
      toLp u =ᵐ[(riemannianVolume (𝓡 n) (sphere (0 : E) 1)).restrict (O_cap v)] loc_u v := by
    have hmp : MeasurePreserving (equatorialStereoInv (n := n) v)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
          (fun y ↦ ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n)))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ⟨(contMDiff_equatorialStereoInv (n := n) (m := 0) v).continuous.measurable,
        map_withDensity_equatorialStereoInv (by omega) v⟩
    rw [EventuallyEq, ae_restrict_iff' (hO_open v).measurableSet, ae_iff]
    set S_bad := {x : sphere (0 : E) 1 | ¬(x ∈ O_cap v → toLp u x = loc_u v x)}
    set E_bad := {y : EuclideanSpace ℝ (Fin n) |
        y ∈ ball 0 1 ∧ g v y ≠ U y * toLp u (equatorialStereoInv v y)}
    have hE_null : volume E_bad = 0 := by
      have h1 := hg_ae v
      rw [EventuallyEq, ae_restrict_iff' isOpen_ball.measurableSet, ae_iff] at h1
      exact measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ fun himp ↦ hy2 (himp hy1)) h1
    have hS_sub_img : S_bad ⊆ equatorialStereoInv v '' toMeasurable volume E_bad := by
      intro x hx
      simp only [S_bad, mem_ofPred_eq, Classical.not_imp] at hx
      obtain ⟨hxO, hne⟩ := hx
      refine ⟨ψ_inv v x, subset_toMeasurable volume E_bad ⟨hxO.2, ?_⟩,
        equatorialStereoInv_half_smul_stereographic' hxO.1⟩
      intro hgy; apply hne
      dsimp only [loc_u]
      rw [equatorialStereoInv_half_smul_stereographic' hxO.1] at hgy
      rw [hgy, mul_div_cancel_left₀ _ (Yamabe.bubble_pos one_pos 0 _).ne']
    refine measure_mono_null hS_sub_img ?_
    have hmeas_img := (measurableEmbedding_equatorialStereoInv v).measurableSet_image.2
      (measurableSet_toMeasurable volume E_bad)
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable hmeas_img,
      (measurableEmbedding_equatorialStereoInv v).injective.preimage_image,
      withDensity_apply _ (measurableSet_toMeasurable volume E_bad)]
    have htm_null : volume (toMeasurable volume E_bad) = 0 := by
      rw [measure_toMeasurable, hE_null]
    simp [Measure.restrict_eq_zero.2 htm_null]
  let u_rep (p : sphere (0 : E) 1) : ℝ := loc_u (-p) p
  have hu_rep_eq_loc (v : sphere (0 : E) 1) : EqOn u_rep (loc_u v) (O_cap v) := by
    intro p hp
    dsimp only [u_rep]
    have h_inter_open : IsOpen (O_cap (-p) ∩ O_cap v) := (hO_open (-p)).inter (hO_open v)
    have hae_left : toLp u =ᵐ[(riemannianVolume (𝓡 n) (sphere (0 : E) 1)).restrict
        (O_cap (-p) ∩ O_cap v)] loc_u (-p) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hloc_ae (-p))
    have hae_right : toLp u =ᵐ[(riemannianVolume (𝓡 n) (sphere (0 : E) 1)).restrict
        (O_cap (-p) ∩ O_cap v)] loc_u v :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hloc_ae v)
    exact Measure.eqOn_open_of_ae_eq (hae_left.symm.trans hae_right) h_inter_open
      ((hloc_c2 (-p)).continuousOn.mono inter_subset_left)
      ((hloc_c2 v).continuousOn.mono inter_subset_right) ⟨hneg_mem_O p, hp⟩
  have hu_rep_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u_rep := fun p ↦
    ((hloc_c2 (-p)).congr (hu_rep_eq_loc (-p))).contMDiffAt
      ((hO_open (-p)).mem_nhds (hneg_mem_O p))
  have hu_rep_ae : toLp u =ᵐ[riemannianVolume (𝓡 n) (sphere (0 : E) 1)] u_rep := by
    rw [EventuallyEq, ae_iff]
    refine measure_null_of_locally_null _ fun p _ ↦ ?_
    refine ⟨{x | ¬toLp u x = u_rep x} ∩ O_cap (-p),
      inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((hO_open (-p)).mem_nhds (hneg_mem_O p))), ?_⟩
    have h1 := hloc_ae (-p)
    rw [EventuallyEq, ae_restrict_iff' (hO_open (-p)).measurableSet, ae_iff] at h1
    refine measure_mono_null (fun x hx_inter ↦ ?_) h1
    intro h_imp
    exact hx_inter.1 ((h_imp hx_inter.2).trans (hu_rep_eq_loc (-p) hx_inter.2).symm)
  have hu_rep_nonneg (p : sphere (0 : E) 1) : 0 ≤ u_rep p := by
    dsimp only [u_rep, loc_u]
    exact div_nonneg (hg_nonneg (-p) _ (hneg_mem_O p).2) (Yamabe.bubble_pos one_pos 0 _).le
  have hu_rep_pde : ∀ x : sphere (0 : E) 1,
      c₀ * u_rep x - Yamabe.conformalCoefficient n * Manifold.laplaceBeltrami (𝓡 n) u_rep x =
        V x * (u_rep x) ^ (Yamabe.criticalExponent n - 1) :=
    classical_pde_of_weak_pde_sphere hn hV hPDE hu_rep_c2 hu_rep_ae
  have hΔ_chart_everywhere : ∀ (v : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)),
      -Δ (fun z ↦ U z * u_rep (equatorialStereoInv v z)) y =
        conformalForcing c₀ V v
          (fun z ↦ U z * u_rep (equatorialStereoInv v z)) y :=
    neg_laplacian_bubble_mul_comp_eq_conformalForcing hn hV hu_rep_c2 hu_rep_nonneg hu_rep_pde
  have hdichot := eq_zero_or_forall_pos_of_conformal_laplacian_sphere hn hu_rep_c2
    hu_rep_nonneg hV hΔ_chart_everywhere
  refine ⟨u_rep, hu_rep_c2, hu_rep_ae, hu_rep_nonneg, hu_rep_pde, ?_⟩
  rcases hdichot with hzero | hpos
  · left
    refine ⟨toLp_injective ?_, hzero⟩
    rw [map_zero]
    apply Lp.ext
    filter_upwards [hu_rep_ae, Lp.coeFn_zero ℝ 2 (riemannianVolume (𝓡 n) (sphere (0 : E) 1))]
      with x hx1 hx2
    rw [hx1, hzero x, hx2, Pi.zero_apply]
  · right
    refine ⟨?_, hpos⟩
    intro hu_eq0
    rw [hu_eq0, map_zero] at hu_rep_ae
    have hE_nontriv : Nontrivial E := by
      have h := Fact.out (p := finrank ℝ E = n + 1)
      exact Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, ‖v₀‖ = 1 := exists_norm_eq E zero_le_one
    let p₀ : sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.2 hv₀⟩
    have hae0 : (fun _ : sphere (0 : E) 1 ↦ (0 : ℝ)) =ᵐ[riemannianVolume (𝓡 n) (sphere (0 : E) 1)]
        u_rep :=
      (Lp.coeFn_zero ℝ 2 (riemannianVolume (𝓡 n) (sphere (0 : E) 1))).symm.trans hu_rep_ae
    have heq0 := congrFun (Measure.eq_of_ae_eq hae0 continuous_const hu_rep_c2.continuous) p₀
    exact (hpos p₀).ne heq0

/-- **Specialization of `C²` elliptic regularity and strong minimum principle to `C¹` potentials
`V : Sⁿ → ℝ` (including constant `V`).** -/
theorem exists_contMDiff_two_and_pos_or_zero_of_weak_yamabe_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 2 < n)
    {c₀ : ℝ} {V : sphere (0 : E) 1 → ℝ} (hV : ContMDiff (𝓡 n) 𝓘(ℝ) 1 V)
    (hSob : ∃ C > 0, ∀ v : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      MemLp (toLp v) (ENNReal.ofReal (Yamabe.criticalExponent n))
          (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
        (∫ x, |toLp v x| ^ Yamabe.criticalExponent n
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ (2 / Yamabe.criticalExponent n) ≤
          C * (∫ x, (toLp v x) ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
            dirichletForm v v))
    {u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1), 0 ≤ toLp u x)
    (hPDE : ∀ φ : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      ∫ x, c₀ * toLp u x * toLp φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
        Yamabe.conformalCoefficient n * dirichletForm u φ =
        ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :
    ∃ u_rep : sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) 2 u_rep ∧
      (toLp u =ᵐ[riemannianVolume (𝓡 n) (sphere (0 : E) 1)] u_rep) ∧
      (∀ x : sphere (0 : E) 1, 0 ≤ u_rep x) ∧
      (∀ x : sphere (0 : E) 1,
        c₀ * u_rep x - Yamabe.conformalCoefficient n * Manifold.laplaceBeltrami (𝓡 n) u_rep x =
          V x * (u_rep x) ^ (Yamabe.criticalExponent n - 1)) ∧
      ((u = 0 ∧ ∀ x, u_rep x = 0) ∨ (u ≠ 0 ∧ ∀ x, 0 < u_rep x)) :=
  exists_contMDiff_two_and_pos_or_zero_of_weak_pde_sphere hn hV.continuous
    (contMDiff_one_localHolder_sphere hV) hSob hu0 hPDE

end GlobalRegularity

/-! ### Higher `C^{k + 2}` and `C^∞` Bootstrap for Classical Poisson and Yamabe Equations -/

section SmoothBootstrap

/-- Any `C¹` function on an open set `U ⊆ ℝⁿ` is `(1 / 2)`-Hölder on every closed ball
`closedBall x₀ r ⊆ U`. -/
private theorem exists_holderOnWith_half_closedBall_of_contDiffOn_one {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hrU : closedBall x₀ r ⊆ U) :
    ∃ K : ℝ≥0, HolderOnWith K (1 / 2) f (closedBall x₀ r) := by
  have hK : IsCompact (closedBall x₀ r) := isCompact_closedBall x₀ r
  have hf_c : ContinuousOn f (closedBall x₀ r) := hf.continuousOn.mono hrU
  have hdf_c : ContinuousOn (fun x ↦ ‖fderiv ℝ f x‖) (closedBall x₀ r) :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).norm.mono hrU
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hf_c
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn hdf_c
  set M_nn : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
  set L_nn : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  have hdiff : ∀ x ∈ closedBall x₀ r, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.contDiffAt (hU.mem_nhds (hrU hx))).differentiableAt one_ne_zero
  have hbound_df : ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ f x‖₊ ≤ L_nn := fun x hx ↦ by
    change ‖fderiv ℝ f x‖ ≤ max L₀ 0
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hL₀ x hx).trans (le_max_left L₀ 0))
  have hlip : LipschitzOnWith L_nn f (closedBall x₀ r) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le hdiff hbound_df (convex_closedBall x₀ r)
  have hbound_f : ∀ x ∈ closedBall x₀ r, ‖f x‖ ≤ M_nn := fun x hx ↦
    (hM₀ x hx).trans (le_max_left M₀ 0)
  exact ⟨L_nn + 2 * M_nn, hlip.holderOnWith_of_norm_le hbound_f (by norm_num)⟩

/-- **Interior `C^{k + 2}` regularity for classical Euclidean Poisson equations `-Δw = f`.**
Let `Ω ⊆ ℝ^{m + 1}` be open, `w : ℝ^{m + 1} → ℝ` be `C²` on `Ω`, and `f : ℝ^{m + 1} → ℝ` be
`C^{k + 1}` on `Ω` such that `-Δ w x = f x` for every `x ∈ Ω`. Then `ContDiffOn ℝ (k + 2) w Ω`. -/
theorem contDiffOn_add_two_of_neg_laplacian_eq {m : ℕ} (k : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {w f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hw : ContDiffOn ℝ 2 w Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f Ω) (hΔ : ∀ x ∈ Ω, -Δ w x = f x) :
    ContDiffOn ℝ (k + 2 : ℕ) w Ω := by
  induction k generalizing Ω w f with
  | zero => exact hw
  | succ k ih =>
    refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ ↦ ?_
    obtain ⟨r, hr_pos, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
    set ρ : ℝ := r / 2
    have hρ_pos : 0 < ρ := half_pos hr_pos
    have hcl_sub : closedBall x₀ ρ ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hr_pos)).trans hrΩ
    let B : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball x₀ ρ, isOpen_ball⟩
    have hB_cl : (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ closedBall x₀ ρ :=
      ball_subset_closedBall
    have hB_Ω : (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Ω := hB_cl.trans hcl_sub
    have hK : IsCompact (closedBall x₀ ρ) := isCompact_closedBall x₀ ρ
    obtain ⟨u_B, hu_val, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := B) (p := 2) hΩ (hw.of_le one_le_two) hK hB_cl hcl_sub
    have hΔw_mem : MemLp (Δ w) 2 (volume.restrict B) :=
      ((hw.continuousOn_laplacian hΩ).mono hcl_sub).memLp_restrict_of_subset_isCompact
        hK isOpen_ball.measurableSet hB_cl 2
    have hf_mem : MemLp f 2 (volume.restrict B) :=
      (hf.continuousOn.mono hcl_sub).memLp_restrict_of_subset_isCompact
        hK isOpen_ball.measurableSet hB_cl 2
    have hu_weak : ∀ v : W1p0 volume B 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0 0
          u_B (v : W1p volume B 2) =
          ∫ x in B, hf_mem.toLp f x * W1p.value (v : W1p volume B 2) x := by
      intro v
      rw [energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul (hw.mono hB_Ω) hu_val hΔw_mem]
      refine integral_congr_ae ?_
      filter_upwards [hf_mem.coeFn_toLp, ae_restrict_mem isOpen_ball.measurableSet] with x hfx hxB
      rw [hfx, hΔ x (hB_Ω hxB)]
    let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
    have hdir : ∀ i : Fin (m + 1),
        ContDiffOn ℝ (k + 2 : ℕ) (fun x ↦ fderiv ℝ w x (b i)) (ball x₀ ρ) := by
      intro i
      let w_i : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ fderiv ℝ w x (b i)
      let f_i : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ fderiv ℝ f x (b i)
      have hw_i_c1 : ContDiffOn ℝ 1 w_i Ω :=
        (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp_contDiffOn
          (hw.fderiv_of_isOpen hΩ (by norm_num))
      have hf_i_ck1 : ContDiffOn ℝ (k + 1 : ℕ) f_i Ω :=
        (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp_contDiffOn
          (hf.fderiv_of_isOpen hΩ (by exact_mod_cast Nat.le_refl (k + 2)))
      obtain ⟨d_i, hd_val, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
        (mu := volume) (Omega := B) (p := 2) hΩ hw_i_c1 hK hB_cl hcl_sub
      have hf_i_mem : MemLp f_i 2 (volume.restrict B) :=
        (hf_i_ck1.continuousOn.mono hcl_sub).memLp_restrict_of_subset_isCompact
          hK isOpen_ball.measurableSet hB_cl 2
      have hd_weak_w : HasWeakLineDerivOn volume B w w_i (b i) :=
        hasWeakLineDerivOn_of_hasLineDerivAt
          (hw.continuousOn.locallyIntegrableOn hΩ.measurableSet |>.mono_set hB_Ω)
          (hw_i_c1.continuousOn.locallyIntegrableOn hΩ.measurableSet |>.mono_set hB_Ω)
          fun x hxB ↦ ((hw.contDiffAt (hΩ.mem_nhds (hB_Ω hxB))).differentiableAt
            (by norm_num)).hasFDerivAt.hasLineDerivAt (b i)
      have hd_weak : HasWeakLineDerivOn volume B (W1p.value u_B) (W1p.value d_i) (b i) :=
        (hd_weak_w.congr_ae hu_val.symm).congr_ae_deriv hd_val.symm
      have hf_weak_f : HasWeakLineDerivOn volume B f f_i (b i) :=
        hasWeakLineDerivOn_of_hasLineDerivAt
          (hf.continuousOn.locallyIntegrableOn hΩ.measurableSet |>.mono_set hB_Ω)
          (hf_i_ck1.continuousOn.locallyIntegrableOn hΩ.measurableSet |>.mono_set hB_Ω)
          fun x hxB ↦ ((hf.contDiffAt (hΩ.mem_nhds (hB_Ω hxB))).differentiableAt
            (by simp)).hasFDerivAt.hasLineDerivAt (b i)
      have hf_weak : HasWeakLineDerivOn volume B (hf_mem.toLp f) (hf_i_mem.toLp f_i) (b i) :=
        (hf_weak_f.congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv hf_i_mem.coeFn_toLp.symm
      have hd_pde : ∀ v : W1p0 volume B 2,
          energyFormH1 (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0 0
            d_i (v : W1p volume B 2) =
            ∫ x in B, f_i x * W1p.value (v : W1p volume B 2) x := by
        intro v
        rw [energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn hu_weak hd_weak hf_weak v]
        refine integral_congr_ae ?_
        filter_upwards [hf_i_mem.coeFn_toLp] with x hx
        rw [hx]
      obtain ⟨K_fi, hfi_hold⟩ := exists_holderOnWith_half_closedBall_of_contDiffOn_one
        hΩ (hf_i_ck1.of_le (by exact_mod_cast Nat.le_add_left 1 k)) hcl_sub
      obtain ⟨g_i, hg_i_c2, hg_i_ae, hΔg_i⟩ :=
        exists_contDiffOn_two_ae_eq_and_neg_laplacian_eq_of_locally_holderOnWith
          (n := m) (Omega := B) (α := 1 / 2) (by norm_num) (by norm_num) hf_i_mem
          (fun x hxB ↦ ⟨ball x₀ ρ, isOpen_ball.mem_nhds hxB, K_fi, hfi_hold.mono hB_cl⟩)
          hd_pde
      have hw_eq_g : EqOn w_i g_i (ball x₀ ρ) :=
        Measure.eqOn_open_of_ae_eq (hd_val.symm.trans hg_i_ae) isOpen_ball
          (hw_i_c1.continuousOn.mono hB_Ω) hg_i_c2.continuousOn
      have hw_i_c2 : ContDiffOn ℝ 2 w_i (ball x₀ ρ) := hg_i_c2.congr hw_eq_g
      have hΔw_i : ∀ x ∈ ball x₀ ρ, -Δ w_i x = f_i x := fun x hx ↦ by
        rw [(laplacian_congr_nhds (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx)
          fun y hy ↦ hw_eq_g hy)).self_of_nhds, hΔg_i x hx]
      exact ih isOpen_ball hw_i_c2 (hf_i_ck1.mono hB_Ω) hΔw_i
    have hfderiv_ck2 : ContDiffOn ℝ (k + 2 : ℕ) (fderiv ℝ w) (ball x₀ ρ) := by
      have hsum_ck2 : ContDiffOn ℝ (k + 2 : ℕ)
          (fun x ↦ ∑ i : Fin (m + 1), (fderiv ℝ w x (b i)) • (innerSL ℝ (b i))) (ball x₀ ρ) :=
        ContDiffOn.sum fun i _ ↦ (hdir i).smul contDiffOn_const
      refine hsum_ck2.congr fun x _ ↦ ?_
      ext v
      rw [FunLike.coe_sum, Finset.sum_apply]
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, ContinuousLinearMap.map_smul, innerSL_apply_apply, b.repr_apply_apply,
        smul_eq_mul, smul_eq_mul, mul_comm]
    have hw_ck3 : ContDiffOn ℝ ((k + 2 : ℕ) + 1) w (ball x₀ ρ) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2
        ⟨(hw.differentiableOn (by norm_num)).mono hB_Ω,
          ⟨fun hω ↦ absurd hω (by simp), hfderiv_ck2⟩⟩
    refine ⟨ball x₀ ρ, isOpen_ball, mem_ball_self hρ_pos, ?_⟩
    exact (show ContDiffOn ℝ (k + 1 + 2 : ℕ) w (ball x₀ ρ) by exact_mod_cast hw_ck3).mono
      inter_subset_right

/-- **Interior `C^∞` regularity for classical Euclidean Poisson equations `-Δw = f`.**
If `w ∈ C²(Ω)` satisfies `-Δ w x = f x` on an open set `Ω ⊆ ℝ^{m + 1}` with `f ∈ C^∞(Ω)`, then
`w ∈ C^∞(Ω)`. -/
theorem contDiffOn_top_of_neg_laplacian_eq {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {w f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hw : ContDiffOn ℝ 2 w Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hΔ : ∀ x ∈ Ω, -Δ w x = f x) :
    ContDiffOn ℝ ∞ w Ω := by
  refine contDiffOn_infty.2 fun k ↦ ?_
  have hk2 := contDiffOn_add_two_of_neg_laplacian_eq k hΩ hw (hf.of_le (by simp)) hΔ
  exact hk2.of_le (by exact_mod_cast Nat.le_add_right k 2)

/-- **Nonlinear `C^∞` Yamabe bootstrap for strictly positive `C²` solutions on `Sⁿ` (`n > 2`).**
If `V : Sⁿ → ℝ` is smooth (`C^∞`) and `u_rep : Sⁿ → ℝ` is a strictly positive `C²` classical
solution of `c₀ * u_rep - aₙ * Δ_{Sⁿ} u_rep = V * u_rep ^ (pₙ - 1)`, then `u_rep` is smooth
(`ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u_rep`). -/
theorem contMDiff_top_of_contMDiff_two_pos_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 2 < n)
    {c₀ : ℝ} {V : sphere (0 : E) 1 → ℝ} (hV : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ V)
    {u_rep : sphere (0 : E) 1 → ℝ} (hu_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u_rep)
    (hu_pos : ∀ x : sphere (0 : E) 1, 0 < u_rep x)
    (hu_pde : ∀ x : sphere (0 : E) 1,
      c₀ * u_rep x - Yamabe.conformalCoefficient n * Manifold.laplaceBeltrami (𝓡 n) u_rep x =
        V x * (u_rep x) ^ (Yamabe.criticalExponent n - 1)) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u_rep := by
  let _ : IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) := instIsManifoldTopSphere
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let U : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := Yamabe.bubble 1 0
  have hU_smooth : ContDiff ℝ ∞ U := Yamabe.contDiff_bubble 1 0
  have hw_smooth : ∀ v : sphere (0 : E) 1,
      ContDiff ℝ ∞ (fun z ↦ U z * u_rep (equatorialStereoInv v z)) := by
    intro v
    let w_v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun z ↦ U z * u_rep (equatorialStereoInv v z)
    have hw_pos : ∀ z, 0 < w_v z := fun z ↦
      mul_pos (Yamabe.bubble_pos one_pos 0 z) (hu_pos _)
    have hΔ_v : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        -Δ w_v z = conformalForcing c₀ V v w_v z := fun z _ ↦
      neg_laplacian_bubble_mul_comp_eq_conformalForcing hn hV.continuous hu_c2
        (fun x ↦ (hu_pos x).le) hu_pde v z
    have hV_chart : ContDiff ℝ ∞ (fun z ↦ V (equatorialStereoInv (n := m + 1) v z)) :=
      (hV.comp (contMDiff_equatorialStereoInv v)).contDiff
    have hden_smooth : ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ (2 / (1 + ‖z‖ ^ 2)) ^ 2) :=
      ((contDiff_const (c := (2 : ℝ))).div (contDiff_const.add (contDiff_norm_sq ℝ))
        fun z ↦ ne_of_gt (by positivity : 0 < 1 + ‖z‖ ^ 2)).pow 2
    have hw_k : ∀ k : ℕ, ContDiff ℝ (k + 2 : ℕ) w_v := by
      intro k
      induction k with
      | zero =>
        exact (hU_smooth.of_le (by simp)).mul
          (hu_c2.comp (contMDiff_equatorialStereoInv v)).contDiff
      | succ k ih =>
        have hrpow_sm : ContDiff ℝ (k + 2 : ℕ)
            (fun z ↦ (max (w_v z) 0) ^ (Yamabe.criticalExponent (m + 1) - 1)) := by
          have h1 : ContDiff ℝ (k + 2 : ℕ)
              (fun z ↦ (w_v z) ^ (Yamabe.criticalExponent (m + 1) - 1)) :=
            ih.rpow_const_of_ne fun z ↦ (hw_pos z).ne'
          have heq_fn : (fun z ↦ (max (w_v z) 0) ^ (Yamabe.criticalExponent (m + 1) - 1)) =
              fun z ↦ (w_v z) ^ (Yamabe.criticalExponent (m + 1) - 1) :=
            funext fun z ↦ by rw [max_eq_left (hw_pos z).le]
          rwa [heq_fn]
        have hfor_sm : ContDiff ℝ (k + 2 : ℕ) (conformalForcing c₀ V v w_v) := by
          rw [conformalForcing_def]
          exact ((contDiff_const.mul (hV_chart.of_le (by simp))).mul hrpow_sm).add
            ((contDiff_const.mul (hden_smooth.of_le (by simp))).mul ih)
        rw [← contDiffOn_univ]
        exact contDiffOn_add_two_of_neg_laplacian_eq (k + 1) isOpen_univ
          (ih.of_le (by exact_mod_cast Nat.le_add_left 2 k)).contDiffOn
          hfor_sm.contDiffOn hΔ_v
    exact contDiff_infty.2 fun k ↦ (hw_k k).of_le (by exact_mod_cast Nat.le_add_right k 2)
  intro p
  have hp_neg : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  let ψ_inv (x : sphere (0 : E) 1) : EuclideanSpace ℝ (Fin (m + 1)) :=
    (2⁻¹ : ℝ) • stereographic' (m + 1) (-p) x
  have hO_open : IsOpen ({-p}ᶜ : Set (sphere (0 : E) 1)) := isOpen_compl_singleton
  have hst_sm : ContMDiffOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      (stereographic' (m + 1) (-p)) {-p}ᶜ := by
    have hm := contMDiffOn_chart (I := 𝓡 (m + 1)) (n := ∞) (x := -(-p))
    rw [TauCeti.chartAt_sphere, neg_neg] at hm
    exact hm.mono (by simp)
  have hψ_sm : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ ψ_inv {-p}ᶜ :=
    ((ContinuousLinearMap.lsmul ℝ ℝ (2⁻¹ : ℝ)).contDiff.contMDiff).comp_contMDiffOn hst_sm
  have hquot_sm : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ) ∞
      (fun x ↦ (U (ψ_inv x) * u_rep (equatorialStereoInv (-p) (ψ_inv x))) / U (ψ_inv x))
      {-p}ᶜ :=
    ((hw_smooth (-p)).contMDiff.comp_contMDiffOn hψ_sm).div₀
      (hU_smooth.contMDiff.comp_contMDiffOn hψ_sm)
      fun x _ ↦ (Yamabe.bubble_pos one_pos 0 _).ne'
  have heq : EqOn u_rep
      (fun x ↦ (U (ψ_inv x) * u_rep (equatorialStereoInv (-p) (ψ_inv x))) / U (ψ_inv x))
      {-p}ᶜ := by
    intro x hx
    dsimp only [ψ_inv]
    rw [equatorialStereoInv_half_smul_stereographic' hx,
      mul_div_cancel_left₀ _ (Yamabe.bubble_pos one_pos 0 _).ne']
  exact (hquot_sm.congr heq).contMDiffAt (hO_open.mem_nhds hp_neg)

/-- **Full `C^∞` Elliptic Regularity, Classical PDE, and Strong Minimum Principle on `Sⁿ` (`n > 2`)
for Smooth Potentials `V ∈ C^∞(Sⁿ)`.**

Let `V : Sⁿ → ℝ` satisfy `ContMDiff (𝓡 n) 𝓘(ℝ) ∞ V`, and let
`u ∈ SobolevH1 (𝓡 n) (sphere (0 : E) 1)` be a.e. nonnegative (`0 ≤ᵐ toLp u`) and satisfy the weak
critical-exponent equation
`∫ x, c₀ * toLp u x * toLp φ x dV + aₙ * dirichletForm u φ =
  ∫ x, V x * (toLp u x) ^ (pₙ - 1) * toLp φ x dV`
for all `φ ∈ H¹(Sⁿ)`, assuming the Sobolev embedding bound `H¹(Sⁿ) ↪ L^{pₙ}(Sⁿ)`.

Then there exists a global smooth (`C^∞`) representative `u_rep : Sⁿ → ℝ` such that:
1. `ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u_rep`;
2. `toLp u =ᵐ[dV] u_rep`;
3. `0 ≤ u_rep x` for all `x : Sⁿ`;
4. `c₀ * u_rep x - aₙ * Manifold.laplaceBeltrami (𝓡 n) u_rep x = V x * (u_rep x) ^ (pₙ - 1)`
   classically at every `x : Sⁿ`;
5. Either `u = 0` (and `u_rep = 0` everywhere), or `∀ x : Sⁿ, 0 < u_rep x`. -/
theorem exists_contMDiff_top_and_pos_or_zero_of_weak_pde_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 2 < n)
    {c₀ : ℝ} {V : sphere (0 : E) 1 → ℝ} (hV : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ V)
    (hSob : ∃ C > 0, ∀ v : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      MemLp (toLp v) (ENNReal.ofReal (Yamabe.criticalExponent n))
          (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
        (∫ x, |toLp v x| ^ Yamabe.criticalExponent n
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ (2 / Yamabe.criticalExponent n) ≤
          C * (∫ x, (toLp v x) ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
            dirichletForm v v))
    {u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1), 0 ≤ toLp u x)
    (hPDE : ∀ φ : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      ∫ x, c₀ * toLp u x * toLp φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
        Yamabe.conformalCoefficient n * dirichletForm u φ =
        ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :
    ∃ u_rep : sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u_rep ∧
      (toLp u =ᵐ[riemannianVolume (𝓡 n) (sphere (0 : E) 1)] u_rep) ∧
      (∀ x : sphere (0 : E) 1, 0 ≤ u_rep x) ∧
      (∀ x : sphere (0 : E) 1,
        c₀ * u_rep x - Yamabe.conformalCoefficient n * Manifold.laplaceBeltrami (𝓡 n) u_rep x =
          V x * (u_rep x) ^ (Yamabe.criticalExponent n - 1)) ∧
      ((u = 0 ∧ ∀ x, u_rep x = 0) ∨ (u ≠ 0 ∧ ∀ x, 0 < u_rep x)) := by
  obtain ⟨u_rep, hu_c2, hu_ae, hu_nonneg, hu_pde, hdichot⟩ :=
    exists_contMDiff_two_and_pos_or_zero_of_weak_yamabe_sphere hn (hV.of_le (by simp))
      hSob hu0 hPDE
  have hu_top : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u_rep := by
    rcases hdichot with ⟨_, hzero⟩ | ⟨_, hpos⟩
    · have heq0 : u_rep = fun _ ↦ (0 : ℝ) := funext hzero
      rw [heq0]
      exact contMDiff_const
    · exact contMDiff_top_of_contMDiff_two_pos_sphere hn hV hu_c2 hpos hu_pde
  exact ⟨u_rep, hu_top, hu_ae, hu_nonneg, hu_pde, hdichot⟩

end SmoothBootstrap

end TauCeti.Manifold.SobolevH1

end
