/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Analysis.PDE.MongeAmpere.DomainGeometry
public import PaperLib.Analysis.PDE.MongeAmpere.GlobalBounds
public import PaperLib.Analysis.PDE.MongeAmpere.StrictConvexity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Boundary Supporting Planes and Savin Quadratic Barriers

Pure-proof under standard Lean axioms of Savin's pointwise boundary `C^{1, 1/(n+1)}` growth
estimate and boundary
gradient Hölder bounds for convex `C²(Ω) ∩ C(closure Ω)` solutions of `lam ≤ det D²u ≤ Lam` on a
bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) with `C³` boundary datum `φ`.

Main results:
* `exists_maximal_boundary_support_plane`: maximal boundary supporting slope `p₀ = p₀' + a₀ • ν`
  at `x₀ ∈ frontier Ω`, with uniform norm bound and tilting maximality.
* `boundary_cubic_expansion_of_tilted`: cubic boundary Taylor expansion of the tilted function
  `ũ(x) = u(x) - φ(x₀) - ⟪p₀, x - x₀⟫` near `x₀` and positive semidefiniteness of its tangential
  Hessian `A_op`.
* `exists_min_tangential_eigenvalue`: minimal tangential eigenvalue `μ ≥ 0` and unit eigenvector
  `e₁ ⊥ ν` for `n ≥ 2`.
* `normal_ray_power_bound`: `ũ(x₀ + t • ν) ≤ C_ray * t ^ (1 + 1 / (n + 1))` along the inner normal
  ray via the Savin quadratic barrier dichotomy (`ε ≤ μ / 4` vs. `μ < 4 ε`).
* `boundary_pointwise_holder_growth`: global pointwise bound `ũ(x) ≤ C_b * ‖x - x₀‖ ^ (1 + 1/(n+1))`
  on `closure Ω`.
* `boundary_c1alpha_estimates`: uniform boundary slope bounds, interior-to-boundary gradient Hölder
  estimates, and boundary-to-boundary slope Hölder estimates.
-/

public section

open Filter Set Metric Topology
open scoped Gradient InnerProductSpace NNReal ENNReal

namespace TauCeti.PDE

/-! ### Orthogonal projection helpers -/

/-- Squared norm of the orthogonal complement along a unit vector `ν`. -/
private lemma norm_sub_proj_sq_bh {n : ℕ} {ν v : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ‖v - ⟪v, ν⟫_ℝ • ν‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, ν⟫_ℝ ^ 2 := by
  have h1 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    h1, real_inner_self_eq_norm_sq, real_inner_comm ν v]
  ring

/-- The orthogonal complement `v - ⟪v, ν⟫ • ν` is orthogonal to the unit vector `ν`. -/
private lemma inner_sub_proj_eq_zero {n : ℕ} {ν v : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ⟪v - ⟪v, ν⟫_ℝ • ν, ν⟫_ℝ = 0 := by
  have h1 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  rw [inner_sub_left, real_inner_smul_left, h1, mul_one, sub_self]

/-- Norm bound `‖v - ⟪v, ν⟫ • ν‖ ≤ ‖v‖` for a unit vector `ν`. -/
private lemma norm_sub_proj_le {n : ℕ} {ν v : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ‖v - ⟪v, ν⟫_ℝ • ν‖ ≤ ‖v‖ := by
  have hsq : ‖v - ⟪v, ν⟫_ℝ • ν‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sub_proj_sq_bh hν]; linarith [sq_nonneg ⟪v, ν⟫_ℝ]
  nlinarith [norm_nonneg (v - ⟪v, ν⟫_ℝ • ν), norm_nonneg v]

/-- Quadratic-form difference when perturbing `x'` by `t • ν` for a continuous linear map `T`. -/
private lemma abs_inner_clm_add_smul_sub {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {ν x' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hν : ‖ν‖ = 1) :
    |⟪T (x' + t • ν), x' + t • ν⟫_ℝ - ⟪T x', x'⟫_ℝ| ≤
      2 * ‖T‖ * |t| * ‖x'‖ + ‖T‖ * t ^ 2 := by
  have hexp : ⟪T (x' + t • ν), x' + t • ν⟫_ℝ - ⟪T x', x'⟫_ℝ =
      t * ⟪T x', ν⟫_ℝ + t * ⟪T ν, x'⟫_ℝ + t ^ 2 * ⟪T ν, ν⟫_ℝ := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hexp]
  have h1 : |t * ⟪T x', ν⟫_ℝ| ≤ ‖T‖ * |t| * ‖x'‖ := by
    rw [abs_mul]
    have ha : |⟪T x', ν⟫_ℝ| ≤ ‖T x'‖ * ‖ν‖ := abs_real_inner_le_norm (T x') ν
    have hb : ‖T x'‖ ≤ ‖T‖ * ‖x'‖ := T.le_opNorm x'
    have hc : |⟪T x', ν⟫_ℝ| ≤ ‖T‖ * ‖x'‖ := by rw [hν, mul_one] at ha; exact ha.trans hb
    calc |t| * |⟪T x', ν⟫_ℝ| ≤ |t| * (‖T‖ * ‖x'‖) :=
          mul_le_mul_of_nonneg_left hc (abs_nonneg t)
      _ = ‖T‖ * |t| * ‖x'‖ := by ring
  have h2 : |t * ⟪T ν, x'⟫_ℝ| ≤ ‖T‖ * |t| * ‖x'‖ := by
    rw [abs_mul]
    have ha : |⟪T ν, x'⟫_ℝ| ≤ ‖T ν‖ * ‖x'‖ := abs_real_inner_le_norm (T ν) x'
    have hb : ‖T ν‖ ≤ ‖T‖ := by simpa [hν] using T.le_opNorm ν
    have hc : |⟪T ν, x'⟫_ℝ| ≤ ‖T‖ * ‖x'‖ :=
      ha.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg x'))
    calc |t| * |⟪T ν, x'⟫_ℝ| ≤ |t| * (‖T‖ * ‖x'‖) :=
          mul_le_mul_of_nonneg_left hc (abs_nonneg t)
      _ = ‖T‖ * |t| * ‖x'‖ := by ring
  have h3 : |t ^ 2 * ⟪T ν, ν⟫_ℝ| ≤ ‖T‖ * t ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    have ha : |⟪T ν, ν⟫_ℝ| ≤ ‖T ν‖ * ‖ν‖ := abs_real_inner_le_norm (T ν) ν
    have hb : ‖T ν‖ ≤ ‖T‖ := by simpa [hν] using T.le_opNorm ν
    have hc : |⟪T ν, ν⟫_ℝ| ≤ ‖T‖ := by rw [hν, mul_one] at ha; exact ha.trans hb
    calc t ^ 2 * |⟪T ν, ν⟫_ℝ| ≤ t ^ 2 * ‖T‖ := mul_le_mul_of_nonneg_left hc (sq_nonneg t)
      _ = ‖T‖ * t ^ 2 := mul_comm _ _
  calc |t * ⟪T x', ν⟫_ℝ + t * ⟪T ν, x'⟫_ℝ + t ^ 2 * ⟪T ν, ν⟫_ℝ|
      ≤ |t * ⟪T x', ν⟫_ℝ + t * ⟪T ν, x'⟫_ℝ| + |t ^ 2 * ⟪T ν, ν⟫_ℝ| := abs_add_le _ _
    _ ≤ |t * ⟪T x', ν⟫_ℝ| + |t * ⟪T ν, x'⟫_ℝ| + |t ^ 2 * ⟪T ν, ν⟫_ℝ| := by
        linarith [abs_add_le (t * ⟪T x', ν⟫_ℝ) (t * ⟪T ν, x'⟫_ℝ)]
    _ ≤ 2 * ‖T‖ * |t| * ‖x'‖ + ‖T‖ * t ^ 2 := by linarith

/-! ### Step 1: Maximal boundary supporting plane -/

/-- Canonical maximal normal slope at `x₀ ∈ frontier Ω` for `u` with boundary Taylor gradient `G`:
`a₀ = sSup {a | ∀ x ∈ closure Ω, φ x₀ + ⟪p₀' + a • ν, x - x₀⟫ ≤ u x}`, together with uniform
bounds on `|a₀|`, `‖p₀‖`, tangential agreement `⟪p₀, w⟫ = ⟪G x₀, w⟫`, global support inequality,
and tilting maximality. -/
theorem exists_maximal_boundary_support_plane {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c δ_W m_ρ M₁ M₂ Mφ A L₀ : ℝ}
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hMφ : 0 ≤ Mφ) (hA : 0 < A)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁)
    (hhess_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W, ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂)
    (hG_bd : ∀ x ∈ closure Ω, ‖G x‖ ≤ Mφ)
    (hφ_tay2 : ∀ x ∈ closure Ω, ∀ x₀ ∈ closure Ω,
      |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ| ≤ (Mφ / 2) * ‖x - x₀‖ ^ 2)
    (hlow : ∀ x ∈ closure Ω, φ x + A * ρ x ≤ u x)
    (hu_lip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u x - u y| ≤ L₀ * ‖x - y‖)
    (hbdry : Set.EqOn u φ (frontier Ω))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    let ν := innerNormal ρ x₀
    let p₀' := G x₀ - ⟪G x₀, ν⟫_ℝ • ν
    let a₀ := sSup {a : ℝ | ∀ x ∈ closure Ω, φ x₀ + ⟪p₀' + a • ν, x - x₀⟫_ℝ ≤ u x}
    let p₀ := p₀' + a₀ • ν
    let κ_Ω := c / (2 * M₁)
    let A_sup := max (Mφ + (Mφ / 2) * κ_Ω⁻¹ + A * M₁) L₀
    |a₀| ≤ A_sup ∧
      ‖p₀‖ ≤ Mφ + A_sup ∧
      (∀ w, ⟪w, ν⟫_ℝ = 0 → ⟪p₀, w⟫_ℝ = ⟪G x₀, w⟫_ℝ) ∧
      (∀ x ∈ closure Ω, φ x₀ + ⟪p₀, x - x₀⟫_ℝ ≤ u x) ∧
      (∀ δ > 0, ∃ x ∈ closure Ω, u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ < δ * ⟪x - x₀, ν⟫_ℝ) := by
  intro ν p₀' a₀ p₀ κ_Ω A_sup
  have hgrad0 : ∇ ρ x₀ ≠ 0 := (hfr x₀ hx₀).2
  have hν_norm : ‖ν‖ = 1 := norm_innerNormal hgrad0
  have hν_sq : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm]; norm_num
  have hp₀'_orth : ⟪p₀', ν⟫_ℝ = 0 := inner_sub_proj_eq_zero hν_norm
  have hκ_pos : 0 < κ_Ω := by positivity
  let S : Set ℝ := {a : ℝ | ∀ x ∈ closure Ω, φ x₀ + ⟪p₀' + a • ν, x - x₀⟫_ℝ ≤ u x}
  let a_lo : ℝ := -(Mφ + (Mφ / 2) * κ_Ω⁻¹ + A * M₁)
  have ha_lo_mem : a_lo ∈ S := by
    intro x hx
    have hqc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le hx₀ hx
    have ht_ge : κ_Ω * ‖x - x₀‖ ^ 2 ≤ ⟪x - x₀, ν⟫_ℝ := hqc.1
    have ht_nonneg : 0 ≤ ⟪x - x₀, ν⟫_ℝ := le_trans (mul_nonneg hκ_pos.le (sq_nonneg _)) ht_ge
    have hnorm_sq : ‖x - x₀‖ ^ 2 ≤ κ_Ω⁻¹ * ⟪x - x₀, ν⟫_ℝ := by
      have h1 : κ_Ω⁻¹ * (κ_Ω * ‖x - x₀‖ ^ 2) ≤ κ_Ω⁻¹ * ⟪x - x₀, ν⟫_ℝ :=
        mul_le_mul_of_nonneg_left ht_ge (inv_nonneg.mpr hκ_pos.le)
      rwa [inv_mul_cancel_left₀ hκ_pos.ne'] at h1
    have hρ_ge : -M₁ * ⟪x - x₀, ν⟫_ℝ ≤ ρ x := hqc.2
    have hG_norm : ‖G x₀‖ ≤ Mφ := hG_bd x₀ (frontier_subset_closure hx₀)
    have hG_inner : -Mφ ≤ ⟪G x₀, ν⟫_ℝ := by
      have h1 := abs_real_inner_le_norm (G x₀) ν
      rw [hν_norm, mul_one] at h1
      linarith [(abs_le.mp (h1.trans hG_norm)).1]
    have hφ_ge : φ x₀ + ⟪G x₀, x - x₀⟫_ℝ - (Mφ / 2) * ‖x - x₀‖ ^ 2 ≤ φ x := by
      have h1 := hφ_tay2 x hx x₀ (frontier_subset_closure hx₀)
      linarith [(abs_le.mp h1).1]
    have hinner_eq : ⟪p₀' + a_lo • ν, x - x₀⟫_ℝ =
        ⟪G x₀, x - x₀⟫_ℝ + (a_lo - ⟪G x₀, ν⟫_ℝ) * ⟪x - x₀, ν⟫_ℝ := by
      simp only [p₀', inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_comm ν]
      ring
    have hcoeff : a_lo - ⟪G x₀, ν⟫_ℝ ≤ -((Mφ / 2) * κ_Ω⁻¹ + A * M₁) := by
      dsimp only [a_lo]; linarith
    have hmul1 : (a_lo - ⟪G x₀, ν⟫_ℝ) * ⟪x - x₀, ν⟫_ℝ ≤
        -((Mφ / 2) * κ_Ω⁻¹ + A * M₁) * ⟪x - x₀, ν⟫_ℝ :=
      mul_le_mul_of_nonneg_right hcoeff ht_nonneg
    have hmul2 : (Mφ / 2) * ‖x - x₀‖ ^ 2 ≤ (Mφ / 2) * κ_Ω⁻¹ * ⟪x - x₀, ν⟫_ℝ := by
      calc (Mφ / 2) * ‖x - x₀‖ ^ 2 ≤ (Mφ / 2) * (κ_Ω⁻¹ * ⟪x - x₀, ν⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hnorm_sq (by linarith)
        _ = (Mφ / 2) * κ_Ω⁻¹ * ⟪x - x₀, ν⟫_ℝ := by ring
    have hmul3 : A * (-M₁ * ⟪x - x₀, ν⟫_ℝ) ≤ A * ρ x :=
      mul_le_mul_of_nonneg_left hρ_ge hA.le
    have hlow_x := hlow x hx
    linarith
  have hS_ne : S.Nonempty := ⟨a_lo, ha_lo_mem⟩
  have hS_ub : ∀ a ∈ S, a ≤ L₀ := by
    intro a ha
    let r_in : ℝ := min (δ_W / 2) (m_ρ / (2 * M₂))
    have hr_in : 0 < r_in := by positivity
    have hball : ball (x₀ + r_in • ν) r_in ⊆ Ω :=
      domain_inner_ball hW hρ2 hsign hfr hballW hm_ρ hM₂ hgrad_ge hhess_le hx₀ hr_in
        (min_le_left _ _) (min_le_right _ _)
    let y := x₀ + r_in • ν
    have hy_cl : y ∈ closure Ω := subset_closure (hball (mem_ball_self hr_in))
    have hsupp_y := ha y hy_cl
    have hsub : y - x₀ = r_in • ν := add_sub_cancel_left x₀ (r_in • ν)
    have hinner : ⟪p₀' + a • ν, y - x₀⟫_ℝ = a * r_in := by
      rw [hsub, inner_add_left, real_inner_smul_right, hp₀'_orth, mul_zero, zero_add,
        real_inner_smul_left, real_inner_smul_right, hν_sq, mul_one, mul_comm]
    have hlip_y := hu_lip y hy_cl x₀ (frontier_subset_closure hx₀)
    have hux₀ : u x₀ = φ x₀ := hbdry hx₀
    have hnorm_y : ‖y - x₀‖ = r_in := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hr_in.le, hν_norm, mul_one]
    rw [hnorm_y, hux₀] at hlip_y
    have hle : a * r_in ≤ L₀ * r_in := by linarith [(abs_le.mp hlip_y).2]
    exact le_of_mul_le_mul_right hle hr_in
  have hS_bdd : BddAbove S := ⟨L₀, hS_ub⟩
  have ha₀_ge : a_lo ≤ a₀ := le_csSup hS_bdd ha_lo_mem
  have ha₀_le : a₀ ≤ L₀ := csSup_le hS_ne hS_ub
  have ha₀_abs : |a₀| ≤ A_sup := by
    rw [abs_le]
    refine ⟨?_, ha₀_le.trans (le_max_right _ _)⟩
    have h1 : -A_sup ≤ a_lo := by
      have := le_max_left (Mφ + (Mφ / 2) * κ_Ω⁻¹ + A * M₁) L₀
      dsimp only [a_lo, A_sup] at *; linarith
    linarith
  have hp₀_norm : ‖p₀‖ ≤ Mφ + A_sup := by
    have h1 : ‖p₀'‖ ≤ ‖G x₀‖ := norm_sub_proj_le hν_norm
    have h2 : ‖G x₀‖ ≤ Mφ := hG_bd x₀ (frontier_subset_closure hx₀)
    have h3 : ‖a₀ • ν‖ = |a₀| := by rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
    calc ‖p₀‖ ≤ ‖p₀'‖ + ‖a₀ • ν‖ := norm_add_le _ _
      _ ≤ Mφ + A_sup := by linarith
  have hp₀_tang : ∀ w, ⟪w, ν⟫_ℝ = 0 → ⟪p₀, w⟫_ℝ = ⟪G x₀, w⟫_ℝ := fun w hw ↦ by
    have hw' : ⟪ν, w⟫_ℝ = 0 := by rwa [real_inner_comm]
    simp only [p₀, p₀', inner_add_left, inner_sub_left, real_inner_smul_left, hw', mul_zero,
      sub_zero, add_zero]
  have ha₀_mem : a₀ ∈ S := by
    intro x hx
    have hqc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le hx₀ hx
    by_cases ht0 : ⟪x - x₀, ν⟫_ℝ = 0
    · have hnorm0 : ‖x - x₀‖ = 0 := by
        have h1 : κ_Ω * ‖x - x₀‖ ^ 2 ≤ 0 := by linarith [hqc.1]
        have h2 : ‖x - x₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hκ_pos
        have h3 : ‖x - x₀‖ ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
        exact sq_eq_zero_iff.mp h3
      have hxx₀ : x = x₀ := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      subst hxx₀
      rw [sub_self, inner_zero_right, add_zero, hbdry hx₀]
    · have ht_pos : 0 < ⟪x - x₀, ν⟫_ℝ :=
        lt_of_le_of_ne (le_trans (mul_nonneg hκ_pos.le (sq_nonneg _)) hqc.1) (Ne.symm ht0)
      have hub : ∀ a ∈ S, a ≤ (u x - φ x₀ - ⟪p₀', x - x₀⟫_ℝ) / ⟪x - x₀, ν⟫_ℝ := by
        intro a ha
        have h1 := ha x hx
        rw [inner_add_left, real_inner_smul_left, real_inner_comm (x - x₀) ν] at h1
        rw [le_div_iff₀ ht_pos]; linarith
      have ha₀_div : a₀ ≤ (u x - φ x₀ - ⟪p₀', x - x₀⟫_ℝ) / ⟪x - x₀, ν⟫_ℝ :=
        csSup_le hS_ne hub
      rw [le_div_iff₀ ht_pos] at ha₀_div
      rw [inner_add_left, real_inner_smul_left, real_inner_comm (x - x₀) ν]
      linarith
  have hmax : ∀ δ > 0, ∃ x ∈ closure Ω, u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ < δ * ⟪x - x₀, ν⟫_ℝ := by
    intro δ hδ
    have hnot : a₀ + δ ∉ S := fun hmem ↦ by
      have := le_csSup hS_bdd hmem
      linarith
    simp only [S, mem_ofPred_eq, not_forall, not_le] at hnot
    obtain ⟨x, hx, hlt⟩ := hnot
    refine ⟨x, hx, ?_⟩
    have h1 : ⟪p₀' + (a₀ + δ) • ν, x - x₀⟫_ℝ = ⟪p₀, x - x₀⟫_ℝ + δ * ⟪x - x₀, ν⟫_ℝ := by
      simp only [p₀, add_smul, inner_add_left, real_inner_smul_left, real_inner_comm ν]
      ring
    linarith
  exact ⟨ha₀_abs, hp₀_norm, hp₀_tang, ha₀_mem, hmax⟩

/-! ### Step 2: Boundary cubic expansion of the tilted solution -/

/-- Near `x₀ ∈ frontier Ω` (`‖x - x₀‖ ≤ r_loc`), the boundary `frontier Ω` satisfies
`t ≤ C_Ω ‖x'‖²`, `‖x - x₀‖ ≤ (1 + C_Ω) ‖x'‖`, and the tilted solution
`ũ x = u x - φ x₀ - ⟪p₀, x - x₀⟫` has a uniform cubic Taylor expansion
`|ũ x - (1/2) ⟪A_op x', x'⟫| ≤ C_3 ‖x'‖³`, with `A_op` uniformly bounded and positive semidefinite
on the tangent hyperplane `ν⊥`. -/
theorem boundary_cubic_expansion_of_tilted {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {c δ_W m_ρ M₁ M₂ M₃ Mφ A_sup a₀ : ℝ}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W)
    (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hMφ : 0 ≤ Mφ) (hA_sup : 0 < A_sup)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hG_bd : ∀ x ∈ closure Ω, ‖G x‖ ≤ Mφ)
    (hH_bd : ∀ x ∈ closure Ω, ‖H x‖ ≤ Mφ)
    (hφ_tay3 : ∀ x ∈ closure Ω, ∀ x₀ ∈ closure Ω,
      |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪H x₀ (x - x₀), x - x₀⟫_ℝ| ≤
        (Mφ / 6) * ‖x - x₀‖ ^ 3)
    (hbdry : Set.EqOn u φ (frontier Ω))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    (ha₀_bd : |a₀| ≤ A_sup)
    (hsupp : ∀ x ∈ closure Ω,
      φ x₀ + ⟪G x₀ - ⟪G x₀, innerNormal ρ x₀⟫_ℝ • innerNormal ρ x₀ + a₀ • innerNormal ρ x₀,
        x - x₀⟫_ℝ ≤ u x) :
    let ν := innerNormal ρ x₀
    let p₀ := G x₀ - ⟪G x₀, ν⟫_ℝ • ν + a₀ • ν
    let s₀ := ⟪G x₀, ν⟫_ℝ - a₀
    let A_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      H x₀ + (s₀ / ‖∇ ρ x₀‖) • fderiv ℝ (∇ ρ) x₀
    let C_Ω := M₂ / m_ρ
    let r_loc := min 1 (min δ_W (m_ρ / M₂))
    let M_Q := Mφ + ((Mφ + A_sup) / m_ρ) * M₂
    let C_3 := (Mφ / 6) * (1 + C_Ω) ^ 3 + (1 / 2) * (2 * C_Ω + C_Ω ^ 2) * Mφ +
      ((Mφ + A_sup) / (2 * m_ρ)) * (2 * C_Ω + C_Ω ^ 2) * M₂ +
      ((Mφ + A_sup) / (6 * m_ρ)) * M₃ * (1 + C_Ω) ^ 3
    ‖A_op‖ ≤ M_Q ∧
      (∀ w, ⟪w, ν⟫_ℝ = 0 → 0 ≤ ⟪A_op w, w⟫_ℝ) ∧
      (∀ x ∈ frontier Ω, ‖x - x₀‖ ≤ r_loc →
        let t := ⟪x - x₀, ν⟫_ℝ
        let x' := (x - x₀) - t • ν
        t ≤ C_Ω * ‖x'‖ ^ 2 ∧
        ‖x - x₀‖ ≤ (1 + C_Ω) * ‖x'‖ ∧
        |(u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ) - (1 / 2) * ⟪A_op x', x'⟫_ℝ| ≤ C_3 * ‖x'‖ ^ 3) := by
  intro ν p₀ s₀ A_op C_Ω r_loc M_Q C_3
  have hgrad0 : ∇ ρ x₀ ≠ 0 := (hfr x₀ hx₀).2
  have hρx₀ : ρ x₀ = 0 := (hfr x₀ hx₀).1
  have hν_norm : ‖ν‖ = 1 := norm_innerNormal hgrad0
  have hgn_ge : m_ρ ≤ ‖∇ ρ x₀‖ := hgrad_ge x₀ hx₀
  have hgn_pos : 0 < ‖∇ ρ x₀‖ := lt_of_lt_of_le hm_ρ hgn_ge
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hC_Ω_pos : 0 < C_Ω := div_pos hM₂ hm_ρ
  have hr_loc_pos : 0 < r_loc := by positivity
  have hs₀_bd : |s₀| ≤ Mφ + A_sup := by
    have h1 : |⟪G x₀, ν⟫_ℝ| ≤ Mφ := by
      calc |⟪G x₀, ν⟫_ℝ| ≤ ‖G x₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ = ‖G x₀‖ := by rw [hν_norm, mul_one]
        _ ≤ Mφ := hG_bd x₀ (frontier_subset_closure hx₀)
    calc |s₀| = |⟪G x₀, ν⟫_ℝ - a₀| := rfl
      _ ≤ |⟪G x₀, ν⟫_ℝ| + |a₀| := abs_sub _ _
      _ ≤ Mφ + A_sup := add_le_add h1 ha₀_bd
  have hH_norm : ‖H x₀‖ ≤ Mφ := hH_bd x₀ (frontier_subset_closure hx₀)
  have hhess_norm : ‖fderiv ℝ (∇ ρ) x₀‖ ≤ M₂ :=
    (hderiv_le x₀ (frontier_subset_closure hx₀) x₀ (mem_closedBall_self hδ_W.le)).2.1
  have hA_op_norm : ‖A_op‖ ≤ M_Q := by
    have h1 : ‖(s₀ / ‖∇ ρ x₀‖) • fderiv ℝ (∇ ρ) x₀‖ ≤ ((Mφ + A_sup) / m_ρ) * M₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hgn_pos]
      have hdiv : |s₀| / ‖∇ ρ x₀‖ ≤ (Mφ + A_sup) / m_ρ :=
        div_le_div₀ (by linarith) hs₀_bd hm_ρ hgn_ge
      exact mul_le_mul hdiv hhess_norm (norm_nonneg _) (by positivity)
    calc ‖A_op‖ ≤ ‖H x₀‖ + ‖(s₀ / ‖∇ ρ x₀‖) • fderiv ℝ (∇ ρ) x₀‖ := norm_add_le _ _
      _ ≤ Mφ + ((Mφ + A_sup) / m_ρ) * M₂ := add_le_add hH_norm h1
  have h_exp : ∀ x ∈ frontier Ω, ‖x - x₀‖ ≤ r_loc →
      let t := ⟪x - x₀, ν⟫_ℝ
      let x' := (x - x₀) - t • ν
      t ≤ C_Ω * ‖x'‖ ^ 2 ∧
      ‖x - x₀‖ ≤ (1 + C_Ω) * ‖x'‖ ∧
      |(u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ) - (1 / 2) * ⟪A_op x', x'⟫_ℝ| ≤ C_3 * ‖x'‖ ^ 3 := by
    intro x hx hdist t x'
    have hx_cl : x ∈ closure Ω := frontier_subset_closure hx
    have hx₀_cl : x₀ ∈ closure Ω := frontier_subset_closure hx₀
    have hdist_1 : ‖x - x₀‖ ≤ 1 := hdist.trans (min_le_left _ _)
    have hdist_δ : ‖x - x₀‖ ≤ δ_W := hdist.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdist_m : ‖x - x₀‖ ≤ m_ρ / M₂ := hdist.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hqc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le hx₀
      hx_cl
    have ht_nonneg : 0 ≤ t := le_trans (mul_nonneg (by positivity) (sq_nonneg _)) hqc.1
    have ht_le_norm : t ≤ ‖x - x₀‖ := by
      have h1 := abs_real_inner_le_norm (x - x₀) ν
      rw [hν_norm, mul_one] at h1
      exact (le_abs_self t).trans h1
    have hpyth : ‖x - x₀‖ ^ 2 = ‖x'‖ ^ 2 + t ^ 2 := by
      have h1 := norm_sub_proj_sq_bh (v := x - x₀) hν_norm
      dsimp only [x', t] at *; linarith
    have hquad_t : t ≤ (M₂ / (2 * m_ρ)) * ‖x - x₀‖ ^ 2 :=
      boundary_inner_le_quad hW hρ2 hballW hfr hm_ρ hgrad_ge
        (fun a ha b hb ↦ (hderiv_le a ha b hb).2.1) hx₀ hx hdist_δ
    have ht_sq_half : (M₂ / (2 * m_ρ)) * t ^ 2 ≤ t / 2 := by
      have ht_m : t ≤ m_ρ / M₂ := ht_le_norm.trans hdist_m
      have h1 : (M₂ / (2 * m_ρ)) * t ≤ 1 / 2 := by
        calc (M₂ / (2 * m_ρ)) * t ≤ (M₂ / (2 * m_ρ)) * (m_ρ / M₂) :=
              mul_le_mul_of_nonneg_left ht_m (by positivity)
          _ = 1 / 2 := by field_simp
      calc (M₂ / (2 * m_ρ)) * t ^ 2 = ((M₂ / (2 * m_ρ)) * t) * t := by ring
        _ ≤ (1 / 2) * t := mul_le_mul_of_nonneg_right h1 ht_nonneg
        _ = t / 2 := by ring
    have ht_le_quad : t ≤ C_Ω * ‖x'‖ ^ 2 := by
      rw [hpyth] at hquad_t
      have h1 : t / 2 ≤ (M₂ / (2 * m_ρ)) * ‖x'‖ ^ 2 := by linarith
      have h2 : M₂ / (2 * m_ρ) = C_Ω / 2 := by dsimp only [C_Ω]; ring
      rw [h2] at h1; linarith
    have hx'_le_1 : ‖x'‖ ≤ 1 := (norm_sub_proj_le hν_norm).trans hdist_1
    have hnorm_le : ‖x - x₀‖ ≤ (1 + C_Ω) * ‖x'‖ := by
      have hsplit : x - x₀ = x' + t • ν := by dsimp only [x']; abel
      have htri : ‖x - x₀‖ ≤ ‖x'‖ + t := by
        calc ‖x - x₀‖ = ‖x' + t • ν‖ := by rw [hsplit]
          _ ≤ ‖x'‖ + ‖t • ν‖ := norm_add_le _ _
          _ = ‖x'‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht_nonneg, hν_norm, mul_one]
      have ht_lin : t ≤ C_Ω * ‖x'‖ := by
        calc t ≤ C_Ω * ‖x'‖ ^ 2 := ht_le_quad
          _ = C_Ω * (‖x'‖ * ‖x'‖) := by ring
          _ ≤ C_Ω * (1 * ‖x'‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx'_le_1 (norm_nonneg _))
                hC_Ω_pos.le
          _ = C_Ω * ‖x'‖ := by ring
      linarith
    have hseg_ball : segment ℝ x₀ x ⊆ closedBall x₀ δ_W :=
      (convex_closedBall x₀ δ_W).segment_subset (mem_closedBall_self hδ_W.le)
        (by rwa [mem_closedBall, dist_eq_norm])
    have hseg : segment ℝ x₀ x ⊆ W := hseg_ball.trans (hballW x₀ hx₀_cl)
    obtain ⟨ξ, hξ, hρ_tay3⟩ := segment_taylor_three hW hρ3 hseg
    have hρx : ρ x = 0 := (hfr x hx).1
    have hlin_ρ : ⟪∇ ρ x₀, x - x₀⟫_ℝ = -(‖∇ ρ x₀‖ * t) :=
      inner_gradient_eq_neg_norm_mul_innerNormal hgrad0
    have hM₃_ξ : ‖iteratedFDeriv ℝ 3 ρ ξ‖ ≤ M₃ := (hderiv_le x₀ hx₀_cl ξ (hseg_ball hξ)).2.2
    have hρ_rem : |t - (1 / (2 * ‖∇ ρ x₀‖)) * ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ| ≤
        (M₃ / (6 * ‖∇ ρ x₀‖)) * ‖x - x₀‖ ^ 3 := by
      have h1 : ‖∇ ρ x₀‖ * |t - (1 / (2 * ‖∇ ρ x₀‖)) * ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ| =
          |ρ x - ρ x₀ - ⟪∇ ρ x₀, x - x₀⟫_ℝ -
            (1 / 2) * ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ| := by
        have habs : ‖∇ ρ x₀‖ *
            |t - (1 / (2 * ‖∇ ρ x₀‖)) * ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ| =
            |‖∇ ρ x₀‖ * (t - (1 / (2 * ‖∇ ρ x₀‖)) *
              ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ)| := by
          rw [abs_mul, abs_of_pos hgn_pos]
        rw [habs, hρx, hρx₀, hlin_ρ]
        congr 1; field_simp; ring
      have h2 : |ρ x - ρ x₀ - ⟪∇ ρ x₀, x - x₀⟫_ℝ -
            (1 / 2) * ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ| ≤
          (1 / 6) * M₃ * ‖x - x₀‖ ^ 3 :=
        hρ_tay3.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM₃_ξ (by positivity)) (pow_nonneg (norm_nonneg _) 3))
      rw [← h1] at h2
      have h3 : |t - (1 / (2 * ‖∇ ρ x₀‖)) * ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ| ≤
          ((1 / 6) * M₃ * ‖x - x₀‖ ^ 3) / ‖∇ ρ x₀‖ :=
        (le_div_iff₀' hgn_pos).mpr h2
      calc _ ≤ ((1 / 6) * M₃ * ‖x - x₀‖ ^ 3) / ‖∇ ρ x₀‖ := h3
        _ = (M₃ / (6 * ‖∇ ρ x₀‖)) * ‖x - x₀‖ ^ 3 := by ring
    have ht_cub : t * ‖x'‖ ≤ C_Ω * ‖x'‖ ^ 3 := by
      calc t * ‖x'‖ ≤ (C_Ω * ‖x'‖ ^ 2) * ‖x'‖ :=
            mul_le_mul_of_nonneg_right ht_le_quad (norm_nonneg _)
        _ = C_Ω * ‖x'‖ ^ 3 := by ring
    have ht_sq_cub : t ^ 2 ≤ C_Ω ^ 2 * ‖x'‖ ^ 3 := by
      have h1 : t ^ 2 ≤ (C_Ω * ‖x'‖ ^ 2) ^ 2 := by nlinarith
      have h2 : ‖x'‖ ^ 4 ≤ ‖x'‖ ^ 3 := by
        calc ‖x'‖ ^ 4 = ‖x'‖ * ‖x'‖ ^ 3 := by ring
          _ ≤ 1 * ‖x'‖ ^ 3 := mul_le_mul_of_nonneg_right hx'_le_1 (pow_nonneg (norm_nonneg _) 3)
          _ = ‖x'‖ ^ 3 := one_mul _
      calc t ^ 2 ≤ C_Ω ^ 2 * ‖x'‖ ^ 4 := by linarith
        _ ≤ C_Ω ^ 2 * ‖x'‖ ^ 3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg C_Ω)
    have hnorm_cub : ‖x - x₀‖ ^ 3 ≤ (1 + C_Ω) ^ 3 * ‖x'‖ ^ 3 := by
      calc ‖x - x₀‖ ^ 3 ≤ ((1 + C_Ω) * ‖x'‖) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 3
        _ = (1 + C_Ω) ^ 3 * ‖x'‖ ^ 3 := by ring
    have hpert : ∀ T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        |⟪T (x - x₀), x - x₀⟫_ℝ - ⟪T x', x'⟫_ℝ| ≤ (2 * C_Ω + C_Ω ^ 2) * ‖T‖ * ‖x'‖ ^ 3 := by
      intro T
      have hsplit : x - x₀ = x' + t • ν := by dsimp only [x']; abel
      rw [hsplit]
      have h1 := abs_inner_clm_add_smul_sub T (x' := x') (t := t) hν_norm
      rw [abs_of_nonneg ht_nonneg] at h1
      have h2 : 2 * ‖T‖ * t * ‖x'‖ ≤ 2 * ‖T‖ * (C_Ω * ‖x'‖ ^ 3) := by
        calc 2 * ‖T‖ * t * ‖x'‖ = (2 * ‖T‖) * (t * ‖x'‖) := by ring
          _ ≤ (2 * ‖T‖) * (C_Ω * ‖x'‖ ^ 3) :=
              mul_le_mul_of_nonneg_left ht_cub (by positivity)
      have h3 : ‖T‖ * t ^ 2 ≤ ‖T‖ * (C_Ω ^ 2 * ‖x'‖ ^ 3) :=
        mul_le_mul_of_nonneg_left ht_sq_cub (norm_nonneg T)
      linarith
    have hsplit_u : (u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ) - (1 / 2) * ⟪A_op x', x'⟫_ℝ =
        (φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪H x₀ (x - x₀), x - x₀⟫_ℝ) +
        (1 / 2) * (⟪H x₀ (x - x₀), x - x₀⟫_ℝ - ⟪H x₀ x', x'⟫_ℝ) +
        (s₀ / (2 * ‖∇ ρ x₀‖)) *
          (⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ - ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ) +
        s₀ * (t - (1 / (2 * ‖∇ ρ x₀‖)) * ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ) := by
      rw [hbdry hx]
      have hp₀_eq : ⟪p₀, x - x₀⟫_ℝ = ⟪G x₀, x - x₀⟫_ℝ - s₀ * t := by
        simp only [p₀, s₀, t, inner_add_left, inner_sub_left, real_inner_smul_left,
          real_inner_comm ν]
        ring
      have hA_eq : ⟪A_op x', x'⟫_ℝ =
          ⟪H x₀ x', x'⟫_ℝ + (s₀ / ‖∇ ρ x₀‖) * ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ := by
        simp only [A_op, add_apply, smul_apply,
          inner_add_left, real_inner_smul_left]
      rw [hp₀_eq, hA_eq]; ring
    have hterm1 : |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪H x₀ (x - x₀), x - x₀⟫_ℝ| ≤
        (Mφ / 6) * (1 + C_Ω) ^ 3 * ‖x'‖ ^ 3 := by
      calc _ ≤ (Mφ / 6) * ‖x - x₀‖ ^ 3 := hφ_tay3 x hx_cl x₀ hx₀_cl
        _ ≤ (Mφ / 6) * ((1 + C_Ω) ^ 3 * ‖x'‖ ^ 3) :=
            mul_le_mul_of_nonneg_left hnorm_cub (by linarith)
        _ = (Mφ / 6) * (1 + C_Ω) ^ 3 * ‖x'‖ ^ 3 := by ring
    have hterm2 : |(1 / 2) * (⟪H x₀ (x - x₀), x - x₀⟫_ℝ - ⟪H x₀ x', x'⟫_ℝ)| ≤
        (1 / 2) * (2 * C_Ω + C_Ω ^ 2) * Mφ * ‖x'‖ ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := hpert (H x₀)
      have h2 : (2 * C_Ω + C_Ω ^ 2) * ‖H x₀‖ * ‖x'‖ ^ 3 ≤
          (2 * C_Ω + C_Ω ^ 2) * Mφ * ‖x'‖ ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hH_norm (by positivity)) (pow_nonneg (norm_nonneg _) 3)
      linarith
    have hterm3 : |(s₀ / (2 * ‖∇ ρ x₀‖)) *
          (⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ - ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ)| ≤
        ((Mφ + A_sup) / (2 * m_ρ)) * (2 * C_Ω + C_Ω ^ 2) * M₂ * ‖x'‖ ^ 3 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * ‖∇ ρ x₀‖)]
      have hdiv : |s₀| / (2 * ‖∇ ρ x₀‖) ≤ (Mφ + A_sup) / (2 * m_ρ) :=
        div_le_div₀ (by linarith) hs₀_bd (by positivity) (by linarith)
      have h1 := (hpert (fderiv ℝ (∇ ρ) x₀)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhess_norm (by positivity)) (pow_nonneg (norm_nonneg _) 3))
      calc |s₀| / (2 * ‖∇ ρ x₀‖) *
            |⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ - ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ|
          ≤ ((Mφ + A_sup) / (2 * m_ρ)) * ((2 * C_Ω + C_Ω ^ 2) * M₂ * ‖x'‖ ^ 3) :=
            mul_le_mul hdiv h1 (abs_nonneg _) (by positivity)
        _ = ((Mφ + A_sup) / (2 * m_ρ)) * (2 * C_Ω + C_Ω ^ 2) * M₂ * ‖x'‖ ^ 3 := by ring
    have hterm4 : |s₀ * (t - (1 / (2 * ‖∇ ρ x₀‖)) * ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ)| ≤
        ((Mφ + A_sup) / (6 * m_ρ)) * M₃ * (1 + C_Ω) ^ 3 * ‖x'‖ ^ 3 := by
      rw [abs_mul]
      have h1 : (M₃ / (6 * ‖∇ ρ x₀‖)) * ‖x - x₀‖ ^ 3 ≤
          (M₃ / (6 * m_ρ)) * ((1 + C_Ω) ^ 3 * ‖x'‖ ^ 3) :=
        mul_le_mul (div_le_div_of_nonneg_left hM₃.le (by positivity) (by linarith)) hnorm_cub
          (pow_nonneg (norm_nonneg _) 3) (by positivity)
      calc |s₀| * |t - (1 / (2 * ‖∇ ρ x₀‖)) * ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ|
          ≤ (Mφ + A_sup) * ((M₃ / (6 * m_ρ)) * ((1 + C_Ω) ^ 3 * ‖x'‖ ^ 3)) :=
            mul_le_mul hs₀_bd (hρ_rem.trans h1) (abs_nonneg _) (by linarith)
        _ = ((Mφ + A_sup) / (6 * m_ρ)) * M₃ * (1 + C_Ω) ^ 3 * ‖x'‖ ^ 3 := by ring
    refine ⟨ht_le_quad, hnorm_le, ?_⟩
    rw [hsplit_u]
    have htri := abs_add_le
      ((φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪H x₀ (x - x₀), x - x₀⟫_ℝ) +
        (1 / 2) * (⟪H x₀ (x - x₀), x - x₀⟫_ℝ - ⟪H x₀ x', x'⟫_ℝ) +
        (s₀ / (2 * ‖∇ ρ x₀‖)) *
          (⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ - ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ))
      (s₀ * (t - (1 / (2 * ‖∇ ρ x₀‖)) * ⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ))
    have htri2 := abs_add_le
      ((φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪H x₀ (x - x₀), x - x₀⟫_ℝ) +
        (1 / 2) * (⟪H x₀ (x - x₀), x - x₀⟫_ℝ - ⟪H x₀ x', x'⟫_ℝ))
      ((s₀ / (2 * ‖∇ ρ x₀‖)) *
        (⟪fderiv ℝ (∇ ρ) x₀ (x - x₀), x - x₀⟫_ℝ - ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ))
    have htri3 := abs_add_le
      (φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪H x₀ (x - x₀), x - x₀⟫_ℝ)
      ((1 / 2) * (⟪H x₀ (x - x₀), x - x₀⟫_ℝ - ⟪H x₀ x', x'⟫_ℝ))
    dsimp only [C_3]; linarith
  -- Positive semidefiniteness of `A_op` on `ν⊥` via `domain_boundary_graph`.
  have hpsd : ∀ w, ⟪w, ν⟫_ℝ = 0 → 0 ≤ ⟪A_op w, w⟫_ℝ := by
    obtain ⟨r_Ω, C_Ω_g, _, hr_Ω, hC_Ω_g, _, hgraph⟩ :=
      domain_boundary_graph hopen hconv hW hclW hρ3 hsign hfr hhess hballW
        hc hδ_W hm_ρ hM₁ hM₂ hM₃ hgrad_ge hgrad_le hderiv_le
    let r_g : ℝ := min 1 (min r_Ω (r_loc / (1 + C_Ω_g)))
    have hr_g : 0 < r_g := by positivity
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let w_hat := ‖w‖⁻¹ • w
    have hwh_norm : ‖w_hat‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hwh_orth : ⟪w_hat, ν⟫_ℝ = 0 := by
      rw [real_inner_smul_left, hw, mul_zero]
    have hwh_nonneg : 0 ≤ ⟪A_op w_hat, w_hat⟫_ℝ := by
      by_contra hlt
      push Not at hlt
      have hC_3_pos : 0 < C_3 := by positivity
      let τ : ℝ := min r_g ((-⟪A_op w_hat, w_hat⟫_ℝ) / (4 * C_3))
      have hτ_pos : 0 < τ := lt_min hr_g (div_pos (by linarith) (by positivity))
      have hτ_le_1 : τ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have hτ_le_rΩ : τ ≤ r_Ω :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hτ_le_rloc : τ ≤ r_loc / (1 + C_Ω_g) :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hnorm_τ : ‖τ • w_hat‖ = τ := by
        rw [norm_smul, Real.norm_of_nonneg hτ_pos.le, hwh_norm, mul_one]
      have horth_τ : ⟪τ • w_hat, ν⟫_ℝ = 0 := by rw [real_inner_smul_left, hwh_orth, mul_zero]
      obtain ⟨tstar, hq_fr, htstar_lo, htstar_hi, _⟩ :=
        hgraph hx₀ horth_τ (by rwa [hnorm_τ])
      let q := x₀ + τ • w_hat + tstar • ν
      have htstar_nn : 0 ≤ tstar := le_trans (mul_nonneg (by positivity) (sq_nonneg _)) htstar_lo
      have hq_dist : ‖q - x₀‖ ≤ r_loc := by
        have hsub : q - x₀ = τ • w_hat + tstar • ν := by dsimp only [q]; abel
        have htri : ‖q - x₀‖ ≤ τ + tstar := by
          calc ‖q - x₀‖ = ‖τ • w_hat + tstar • ν‖ := by rw [hsub]
            _ ≤ ‖τ • w_hat‖ + ‖tstar • ν‖ := norm_add_le _ _
            _ = τ + tstar := by
                rw [hnorm_τ, norm_smul, Real.norm_of_nonneg htstar_nn, hν_norm, mul_one]
        have hts : tstar ≤ C_Ω_g * τ := by
          calc tstar ≤ C_Ω_g * ‖τ • w_hat‖ ^ 2 := htstar_hi
            _ = C_Ω_g * (τ * τ) := by rw [hnorm_τ, sq]
            _ ≤ C_Ω_g * (1 * τ) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ_le_1 hτ_pos.le) hC_Ω_g.le
            _ = C_Ω_g * τ := by ring
        have hsum : (1 + C_Ω_g) * τ ≤ r_loc := by
          have := (le_div_iff₀ (by positivity : 0 < 1 + C_Ω_g)).mp hτ_le_rloc
          linarith
        linarith
      have hq_exp := (h_exp q hq_fr hq_dist).2.2
      have hq_t : ⟪q - x₀, ν⟫_ℝ = tstar := by
        have hsub : q - x₀ = τ • w_hat + tstar • ν := by dsimp only [q]; abel
        rw [hsub, inner_add_left, horth_τ, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hν_norm]
        ring
      have hq_x' : (q - x₀) - ⟪q - x₀, ν⟫_ℝ • ν = τ • w_hat := by
        rw [hq_t]; dsimp only [q]; abel
      rw [hq_x', hnorm_τ, map_smul, real_inner_smul_left, real_inner_smul_right] at hq_exp
      have hsupp_q : 0 ≤ u q - φ x₀ - ⟪p₀, q - x₀⟫_ℝ := by
        have := hsupp q (frontier_subset_closure hq_fr); linarith
      have hup : u q - φ x₀ - ⟪p₀, q - x₀⟫_ℝ ≤
          (1 / 2) * (τ * (τ * ⟪A_op w_hat, w_hat⟫_ℝ)) + C_3 * τ ^ 3 := by
        linarith [(abs_le.mp hq_exp).2]
      have hdiv : 0 ≤ (1 / 2) * ⟪A_op w_hat, w_hat⟫_ℝ + C_3 * τ := by
        have h1 : 0 ≤ τ ^ 2 * ((1 / 2) * ⟪A_op w_hat, w_hat⟫_ℝ + C_3 * τ) := by linarith
        exact nonneg_of_mul_nonneg_right h1 (pow_pos hτ_pos 2)
      have hτ_le2 : C_3 * τ ≤ (-⟪A_op w_hat, w_hat⟫_ℝ) / 4 := by
        have h1 : τ ≤ (-⟪A_op w_hat, w_hat⟫_ℝ) / (4 * C_3) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 hC_3_pos.le
        have h3 : C_3 * ((-⟪A_op w_hat, w_hat⟫_ℝ) / (4 * C_3)) = (-⟪A_op w_hat, w_hat⟫_ℝ) / 4 := by
          field_simp
        linarith
      linarith
    have hw_eq : w = ‖w‖ • w_hat := by
      dsimp only [w_hat]; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    rw [hw_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
    exact mul_nonneg hw_pos.le (mul_nonneg hw_pos.le hwh_nonneg)
  exact ⟨hA_op_norm, hpsd, h_exp⟩

/-! ### Step 3: Minimal tangential eigenvalue (`n ≥ 2`) -/

/-- For `n ≥ 2`, a unit vector `ν`, and a continuous linear map `A_op` that is positive semidefinite
on `ν⊥`, there exist a unit vector `e₁ ⊥ ν` and `μ = ⟪A_op e₁, e₁⟫ ≥ 0` minimizing the quadratic
form on the unit tangential sphere `S_⊥`. -/
theorem exists_min_tangential_eigenvalue {n : ℕ} (hn2 : 2 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (A_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hpsd : ∀ w, ⟪w, ν⟫_ℝ = 0 → 0 ≤ ⟪A_op w, w⟫_ℝ) :
    ∃ (e₁ : EuclideanSpace ℝ (Fin n)) (μ : ℝ),
      ‖e₁‖ = 1 ∧ ⟪e₁, ν⟫_ℝ = 0 ∧ 0 ≤ μ ∧ ⟪A_op e₁, e₁⟫_ℝ = μ ∧
      ∀ w, ⟪w, ν⟫_ℝ = 0 → μ * ‖w‖ ^ 2 ≤ ⟪A_op w, w⟫_ℝ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let s : Set (Fin n) := {i0}
  let v0 : Fin n → EuclideanSpace ℝ (Fin n) := fun _ ↦ ν
  have horth : Orthonormal ℝ (s.domRestrict v0) := by
    refine ⟨fun ⟨i, _⟩ ↦ by simpa [v0] using hν, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
    exact absurd (Subtype.ext ((Set.mem_singleton_iff.mp hi).trans
      (Set.mem_singleton_iff.mp hj).symm)) hij
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hB0 : B i0 = ν := hB i0 (Set.mem_singleton i0)
  have hi10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let S_perp : Set (EuclideanSpace ℝ (Fin n)) := {w | ‖w‖ = 1 ∧ ⟪w, ν⟫_ℝ = 0}
  have hS_ne : S_perp.Nonempty := by
    refine ⟨B i1, B.orthonormal.1 i1, ?_⟩
    rw [← hB0]
    exact B.orthonormal.2 hi10
  have hS_comp : IsCompact S_perp := by
    have hEq : S_perp = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        (fun w ↦ ⟪w, ν⟫_ℝ) ⁻¹' {0} := by
      ext w; simp [S_perp]
    rw [hEq]
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ν⟫_ℝ) := by fun_prop
    exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_right
      (isClosed_singleton.preimage hcont)
  have hf_cont : ContinuousOn (fun w ↦ ⟪A_op w, w⟫_ℝ) S_perp :=
    (A_op.continuous.inner continuous_id).continuousOn
  obtain ⟨e₁, he₁_mem, he₁_min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont
  let μ : ℝ := ⟪A_op e₁, e₁⟫_ℝ
  refine ⟨e₁, μ, he₁_mem.1, he₁_mem.2, hpsd e₁ he₁_mem.2, rfl, fun w hw ↦ ?_⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let w_hat := ‖w‖⁻¹ • w
  have hwh_mem : w_hat ∈ S_perp := by
    refine ⟨?_, by rw [real_inner_smul_left, hw, mul_zero]⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hle : μ ≤ ⟪A_op w_hat, w_hat⟫_ℝ := he₁_min hwh_mem
  have heq : ⟪A_op w_hat, w_hat⟫_ℝ = (‖w‖ ^ 2)⁻¹ * ⟪A_op w, w⟫_ℝ := by
    simp only [w_hat, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  rw [heq] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖w‖)
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hw_pos.ne'), mul_comm] at hmul
  exact hmul

/-! ### Step 4: Savin quadratic barrier and normal ray power bound -/

/-- Boundary lower bound for the Savin quadratic barrier `wLow(x) = ε ‖x'‖² + B_ε t²` on
`frontier Ω ∩ {t ≤ r}` when `ε ≤ μ / 4`. -/
private lemma slice_barrier_frontier_bound {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ Lam C_3 μ ε r c₁ : ℝ}
    {x₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hn2 : 2 ≤ n) (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W)
    (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hLam : 0 < Lam) (hC_3 : 0 < C_3)
    (hgrad_le : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁)
    (hx₀ : x₀ ∈ frontier Ω)
    (hfr_lb : ∀ x ∈ frontier Ω, ‖x - x₀‖ ≤ min 1 (min δ_W (m_ρ / M₂)) →
      let t := ⟪x - x₀, innerNormal ρ x₀⟫_ℝ
      let x' := (x - x₀) - t • innerNormal ρ x₀
      t ≤ (M₂ / m_ρ) * ‖x'‖ ^ 2 ∧
      (μ / 2) * ‖x'‖ ^ 2 - C_3 * ‖x'‖ ^ 3 ≤ u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hε_μ : ε ≤ μ / 4)
    (hc₁_pos : 0 < c₁) (hr_eq : r = c₁ * ε ^ n)
    (hc₁_loc : c₁ ≤ (c / (2 * M₁)) * (min 1 (min δ_W (m_ρ / M₂))) ^ 2)
    (hc₁_C3 : c₁ ≤ (c / (2 * M₁)) / (16 * C_3 ^ 2))
    (hc₁_Lam : c₁ ≤ (2 : ℝ) ^ (n - 2) / (Lam * (M₂ / m_ρ))) :
    let ν := innerNormal ρ x₀
    let C_Ω := M₂ / m_ρ
    let B_ε := Lam / (2 * (2 * ε) ^ (n - 1))
    B_ε * r * C_Ω ≤ ε / 4 ∧
      ∀ x ∈ frontier Ω, ⟪x - x₀, ν⟫_ℝ ≤ r →
        (ε / (2 * C_Ω)) * ⟪x - x₀, ν⟫_ℝ ≤
          (u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ) -
            (ε * ‖(x - x₀) - ⟪x - x₀, ν⟫_ℝ • ν‖ ^ 2 + B_ε * ⟪x - x₀, ν⟫_ℝ ^ 2) := by
  intro ν C_Ω B_ε
  let κ_Ω : ℝ := c / (2 * M₁)
  have hκ_pos : 0 < κ_Ω := by positivity
  have hC_Ω_pos : 0 < C_Ω := div_pos hM₂ hm_ρ
  have hν_norm : ‖ν‖ = 1 := norm_innerNormal (hfr x₀ hx₀).2
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_le_c₁ : r ≤ c₁ := by
    rw [hr_eq]
    calc c₁ * ε ^ n ≤ c₁ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε_pos.le hε_le1) hc₁_pos.le
      _ = c₁ := mul_one _
  have hB_ε_pos : 0 < B_ε := by positivity
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (4 : ℝ) * (2 : ℝ) ^ (n - 2) := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    rw [h1, pow_succ]; ring
  have hB_r : B_ε * r * C_Ω ≤ ε / 4 := by
    have hpow : (2 * ε) ^ (n - 1) = (2 : ℝ) ^ (n - 1) * ε ^ (n - 1) := mul_pow 2 ε (n - 1)
    have hen : ε ^ n = ε ^ (n - 1) * ε := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
    have hcalc : B_ε * r * C_Ω = (Lam * C_Ω * c₁ / (4 * (2 : ℝ) ^ (n - 2))) * ε := by
      dsimp only [B_ε]
      rw [hr_eq, hpow, hen, ← h2pow]
      have hne1 : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hne2 : ε ^ (n - 1) ≠ 0 := pow_ne_zero _ hε_pos.ne'
      field_simp
    rw [hcalc]
    have hle : Lam * C_Ω * c₁ / (4 * (2 : ℝ) ^ (n - 2)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : Lam * C_Ω * c₁ ≤ (2 : ℝ) ^ (n - 2) := by
        have h2 := (le_div_iff₀' (mul_pos hLam hC_Ω_pos)).mp hc₁_Lam
        linarith
      linarith
    calc (Lam * C_Ω * c₁ / (4 * (2 : ℝ) ^ (n - 2))) * ε ≤ (1 / 4) * ε :=
          mul_le_mul_of_nonneg_right hle hε_pos.le
      _ = ε / 4 := by ring
  refine ⟨hB_r, fun x hx htr ↦ ?_⟩
  have hqc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le hx₀
    (frontier_subset_closure hx)
  have hnorm_sq : ‖x - x₀‖ ^ 2 ≤ r / κ_Ω := by
    rw [le_div_iff₀ hκ_pos]; linarith [hqc.1]
  have hdist_loc : ‖x - x₀‖ ≤ min 1 (min δ_W (m_ρ / M₂)) := by
    have hsq : ‖x - x₀‖ ^ 2 ≤ (min 1 (min δ_W (m_ρ / M₂))) ^ 2 := by
      calc ‖x - x₀‖ ^ 2 ≤ r / κ_Ω := hnorm_sq
        _ ≤ c₁ / κ_Ω := div_le_div_of_nonneg_right hr_le_c₁ hκ_pos.le
        _ ≤ (min 1 (min δ_W (m_ρ / M₂))) ^ 2 := (div_le_iff₀' hκ_pos).mpr hc₁_loc
    have hrl_nn : 0 ≤ min 1 (min δ_W (m_ρ / M₂)) := by positivity
    nlinarith [norm_nonneg (x - x₀)]
  have hlb := hfr_lb x hx hdist_loc
  let t : ℝ := ⟪x - x₀, ν⟫_ℝ
  let x' : EuclideanSpace ℝ (Fin n) := (x - x₀) - t • ν
  have hx'_sq : ‖x'‖ ^ 2 ≤ (c₁ / κ_Ω) * ε ^ 2 := by
    have h1 : ‖x'‖ ^ 2 ≤ ‖x - x₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_proj_le hν_norm) 2
    have h2 : ε ^ n ≤ ε ^ 2 := pow_le_pow_of_le_one hε_pos.le hε_le1 hn2
    calc ‖x'‖ ^ 2 ≤ r / κ_Ω := h1.trans hnorm_sq
      _ = (c₁ / κ_Ω) * ε ^ n := by rw [hr_eq]; ring
      _ ≤ (c₁ / κ_Ω) * ε ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hC3_x' : C_3 * ‖x'‖ ≤ ε / 4 := by
    have hsq : (C_3 * ‖x'‖) ^ 2 ≤ (ε / 4) ^ 2 := by
      have h1 : C_3 ^ 2 * (c₁ / κ_Ω) ≤ 1 / 16 := by
        have h2 := (le_div_iff₀ (by positivity : 0 < 16 * C_3 ^ 2)).mp hc₁_C3
        rw [← mul_div_assoc, div_le_div_iff₀ hκ_pos (by norm_num)]
        linarith
      calc (C_3 * ‖x'‖) ^ 2 = C_3 ^ 2 * ‖x'‖ ^ 2 := by ring
        _ ≤ C_3 ^ 2 * ((c₁ / κ_Ω) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hx'_sq (sq_nonneg C_3)
        _ = (C_3 ^ 2 * (c₁ / κ_Ω)) * ε ^ 2 := by ring
        _ ≤ (1 / 16) * ε ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
        _ = (ε / 4) ^ 2 := by ring
    nlinarith [norm_nonneg x']
  have hcub : C_3 * ‖x'‖ ^ 3 ≤ (ε / 4) * ‖x'‖ ^ 2 := by
    calc C_3 * ‖x'‖ ^ 3 = (C_3 * ‖x'‖) * ‖x'‖ ^ 2 := by ring
      _ ≤ (ε / 4) * ‖x'‖ ^ 2 := mul_le_mul_of_nonneg_right hC3_x' (sq_nonneg _)
  have ht_nn : 0 ≤ t := le_trans (mul_nonneg hκ_pos.le (sq_nonneg _)) hqc.1
  have hB_term : B_ε * t ^ 2 ≤ (ε / 4) * ‖x'‖ ^ 2 := by
    calc B_ε * t ^ 2 = B_ε * (t * t) := by ring
      _ ≤ B_ε * (r * (C_Ω * ‖x'‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul htr hlb.1 ht_nn hr_pos.le) hB_ε_pos.le
      _ = (B_ε * r * C_Ω) * ‖x'‖ ^ 2 := by ring
      _ ≤ (ε / 4) * ‖x'‖ ^ 2 := mul_le_mul_of_nonneg_right hB_r (sq_nonneg _)
  have hμ_ge : 2 * ε * ‖x'‖ ^ 2 ≤ (μ / 2) * ‖x'‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hhalf : (ε / 2) * ‖x'‖ ^ 2 ≤
      (u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ) - (ε * ‖x'‖ ^ 2 + B_ε * t ^ 2) := by
    linarith [hlb.2]
  have hfinal : (ε / (2 * C_Ω)) * t ≤ (ε / 2) * ‖x'‖ ^ 2 := by
    have h1 : (ε / (2 * C_Ω)) * t ≤ (ε / (2 * C_Ω)) * (C_Ω * ‖x'‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlb.1 (by positivity)
    have h2 : (ε / (2 * C_Ω)) * (C_Ω * ‖x'‖ ^ 2) = (ε / 2) * ‖x'‖ ^ 2 := by field_simp
    linarith
  exact hfinal.trans hhalf

/-- Subcase 1 (`ε ≤ μ / 4`): comparison with the Savin quadratic barrier
`wLow(x) = ε ‖x'‖² + B_ε t²` on `{x ∈ Ω | t(x) < r}` together with `strict_convexity_at_boundary`
and tilting maximality produces a slice point `x_r ∈ closure Ω` at height `t(x_r) = r` where
`ũ(x_r) ≤ K₁ ε r`. -/
theorem exists_slice_contact_below_barrier {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ D_Ω lam Lam Mφ C_3 μ ε r c₁ : ℝ}
    {x₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hn2 : 2 ≤ n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hD_Ω : 0 < D_Ω) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) (hC_3 : 0 < C_3)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω)
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 3 φ Ω)
    (hφ_b : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hbdry : Set.EqOn u φ (frontier Ω))
    (hx₀ : x₀ ∈ frontier Ω)
    (hsupp : ∀ x ∈ closure Ω, φ x₀ + ⟪p₀, x - x₀⟫_ℝ ≤ u x)
    (hmax : ∀ δ > 0, ∃ x ∈ closure Ω,
      u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ < δ * ⟪x - x₀, innerNormal ρ x₀⟫_ℝ)
    (hfr_lb : ∀ x ∈ frontier Ω, ‖x - x₀‖ ≤ min 1 (min δ_W (m_ρ / M₂)) →
      let t := ⟪x - x₀, innerNormal ρ x₀⟫_ℝ
      let x' := (x - x₀) - t • innerNormal ρ x₀
      t ≤ (M₂ / m_ρ) * ‖x'‖ ^ 2 ∧
      (μ / 2) * ‖x'‖ ^ 2 - C_3 * ‖x'‖ ^ 3 ≤ u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hε_μ : ε ≤ μ / 4)
    (hc₁_pos : 0 < c₁) (hr_eq : r = c₁ * ε ^ n)
    (hc₁_loc : c₁ ≤ (c / (2 * M₁)) * (min 1 (min δ_W (m_ρ / M₂))) ^ 2)
    (hc₁_C3 : c₁ ≤ (c / (2 * M₁)) / (16 * C_3 ^ 2))
    (hc₁_Lam : c₁ ≤ (2 : ℝ) ^ (n - 2) / (Lam * (M₂ / m_ρ))) :
    let ν := innerNormal ρ x₀
    let κ_Ω := c / (2 * M₁)
    let C_Ω := M₂ / m_ρ
    ∃ x_r ∈ closure Ω,
      ⟪x_r - x₀, ν⟫_ℝ = r ∧
      u x_r - φ x₀ - ⟪p₀, x_r - x₀⟫_ℝ ≤ (κ_Ω⁻¹ + 1 / (4 * C_Ω)) * ε * r := by
  intro ν κ_Ω C_Ω
  have hn : 0 < n := by omega
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  have hκ_pos : 0 < κ_Ω := by positivity
  have hC_Ω_pos : 0 < C_Ω := div_pos hM₂ hm_ρ
  have hν_norm : ‖ν‖ = 1 := norm_innerNormal (hfr x₀ hx₀).2
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  let B_ε : ℝ := Lam / (2 * (2 * ε) ^ (n - 1))
  let tFun : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪x - x₀, ν⟫_ℝ
  let util : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ
  let wLow : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ε * ‖(x - x₀) - tFun x • ν‖ ^ 2 + B_ε * tFun x ^ 2
  have hwLow_quad := det_hessian_quadratic_decomp hn (m := x₀) hν_norm ε B_ε 0
  have hwLow_eq : wLow = fun x ↦
      ε * ‖(x - x₀) - ⟪x - x₀, ν⟫_ℝ • ν‖ ^ 2 + B_ε * ⟪x - x₀, ν⟫_ℝ ^ 2 - 0 := by
    funext x; simp [wLow, tFun]
  have hwLow_cd : ContDiff ℝ 2 wLow := by rw [hwLow_eq]; exact hwLow_quad.1
  have hfr_bd := slice_barrier_frontier_bound hn2 hconv hW hclW hρ2 hsign hfr hhess
    hc hδ_W hm_ρ hM₁ hM₂ hLam hC_3 hgrad_le hx₀ hfr_lb hε_pos hε_le1 hε_μ hc₁_pos hr_eq
    hc₁_loc hc₁_C3 hc₁_Lam
  have hB_r : B_ε * r * C_Ω ≤ ε / 4 := hfr_bd.1
  have hfr_diff : ∀ x ∈ frontier Ω, tFun x ≤ r →
      (ε / (2 * C_Ω)) * tFun x ≤ util x - wLow x := hfr_bd.2
  have hcont_slice : ∃ x_r ∈ closure Ω, tFun x_r = r ∧ util x_r ≤ wLow x_r := by
    by_contra hno
    push Not at hno
    have hcl_comp : IsCompact (closure Ω) :=
      isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    have ht_cont : Continuous tFun := by dsimp only [tFun]; fun_prop
    have hutil_cont : ContinuousOn util (closure Ω) :=
      (hu_c.sub continuousOn_const).sub (by fun_prop)
    have hwLow_cont : Continuous wLow := hwLow_cd.continuous
    let K_eq : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure Ω | tFun x = r}
    have hK_eq_comp : IsCompact K_eq :=
      hcl_comp.of_isClosed_subset
        (isClosed_closure.inter (isClosed_singleton.preimage ht_cont)) (fun _ hx ↦ hx.1)
    have hη₁ : ∃ η₁ > 0, ∀ x ∈ K_eq, η₁ ≤ util x - wLow x := by
      by_cases hne_eq : K_eq.Nonempty
      · obtain ⟨y, hy, hy_min⟩ :=
          hK_eq_comp.exists_isMinOn hne_eq ((hutil_cont.sub hwLow_cont.continuousOn).mono
            (fun _ hx ↦ hx.1))
        exact ⟨util y - wLow y, sub_pos.mpr (hno y hy.1 hy.2), fun x hx ↦ hy_min hx⟩
      · exact ⟨1, one_pos, fun x hx ↦ absurd ⟨x, hx⟩ hne_eq⟩
    obtain ⟨η₁, hη₁_pos, hη₁_le⟩ := hη₁
    let K_ge : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure Ω | r ≤ tFun x}
    have hK_ge_comp : IsCompact K_ge :=
      hcl_comp.of_isClosed_subset
        (isClosed_closure.inter (isClosed_Ici.preimage ht_cont)) (fun _ hx ↦ hx.1)
    have hη₂ : ∃ η₂ > 0, ∀ x ∈ K_ge, η₂ ≤ util x := by
      by_cases hne_ge : K_ge.Nonempty
      · obtain ⟨y, hy, hy_min⟩ :=
          hK_ge_comp.exists_isMinOn hne_ge (hutil_cont.mono (fun _ hx ↦ hx.1))
        have hy_ne : y ≠ x₀ := fun heq ↦ by
          have : tFun y = 0 := by simp [tFun, heq]
          linarith only [this, hy.2, hr_pos]
        have hy_pos : 0 < util y := by
          have hst := strict_convexity_at_boundary hn hopen hbdd hne hconv hW hclW hρ3
            hsign hfr hhess hballW hc hδ_W hm_ρ hM₁ hM₂ hM₃ hlam hlamLam hMφ
            hgrad_ge hgrad_le hderiv_le hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry hx₀ hsupp
            y hy.1 hy_ne
          dsimp only [util]; linarith only [hst]
        exact ⟨util y, hy_pos, fun x hx ↦ hy_min hx⟩
      · exact ⟨1, one_pos, fun x hx ↦ absurd ⟨x, hx⟩ hne_ge⟩
    obtain ⟨η₂, hη₂_pos, hη₂_le⟩ := hη₂
    let δ : ℝ := min (ε / (2 * C_Ω)) (η₁ / r)
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hη₁_pos hr_pos)
    let Ω_r : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | tFun x < r}
    have hΩr_open : IsOpen Ω_r := hopen.inter (isOpen_lt ht_cont continuous_const)
    have hΩr_sub : Ω_r ⊆ Ω := fun _ hx ↦ hx.1
    have hΩr_bdd : Bornology.IsBounded Ω_r := hbdd.subset hΩr_sub
    have hΩr_conv : Convex ℝ Ω_r := by
      change Convex ℝ (Ω ∩ {x | tFun x < r})
      refine hconv.inter ?_
      intro x hx y hy a b ha hb hab
      change tFun (a • x + b • y) < r
      have hlin : tFun (a • x + b • y) = a * tFun x + b * tFun y := by
        have h1 : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
          have hsum : (a + b) • x₀ = x₀ := by rw [hab, one_smul]
          calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hsum]
            _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
        simp only [tFun, h1, inner_add_left, real_inner_smul_left]
      rw [hlin]
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith only [ha0, hab]
        subst ha0; subst hb1; simpa using hy
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * tFun x < a * r := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * tFun y ≤ b * r := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
        have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
    let wδ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ wLow x + δ * tFun x
    have hwδ_sub : wδ = fun x ↦ wLow x - (δ * ⟪x₀, ν⟫_ℝ + ⟪(-δ) • ν, x⟫_ℝ) := by
      funext x
      simp only [wδ, tFun, inner_sub_left, real_inner_smul_left, real_inner_comm ν x]
      ring
    have hwδ_cd : ContDiff ℝ 2 wδ := by
      rw [hwδ_sub]
      exact hwLow_cd.sub (contDiff_const.add (contDiff_const.inner ℝ contDiff_id))
    have hwδ_hess : ∀ x, fderiv ℝ (∇ wδ) x = fderiv ℝ (∇ wLow) x := fun x ↦ by
      rw [hwδ_sub]
      exact fderiv_gradient_sub_affine isOpen_univ hwLow_cd.contDiffOn
        (δ * ⟪x₀, ν⟫_ℝ) ((-δ) • ν) (mem_univ x)
    have hwδ_conv : ConvexOn ℝ Ω_r wδ := by
      refine convexOn_of_contDiffOn_two_inner_nonneg hΩr_open hΩr_conv hwδ_cd.contDiffOn
        (fun x _ v ↦ ?_)
      rw [hwδ_hess x, hwLow_eq, hwLow_quad.2.1 x v]
      have hB_nn : 0 ≤ B_ε := by dsimp only [B_ε]; positivity
      positivity
    have hwδ_det : ∀ x ∈ Ω_r, (fderiv ℝ (∇ wδ) x).det = Lam := fun x _ ↦ by
      rw [hwδ_hess x, hwLow_eq, hwLow_quad.2.2 x]
      dsimp only [B_ε]
      have hne1 : (2 * ε) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by positivity)
      field_simp
    have hutil_sub : util = fun x ↦ u x - ((φ x₀ - ⟪p₀, x₀⟫_ℝ) + ⟪p₀, x⟫_ℝ) := by
      funext x; simp only [util, inner_sub_right]; ring
    have hutil_cd : ContDiffOn ℝ 2 util Ω_r := by
      rw [hutil_sub]
      exact (hu_cd.mono hΩr_sub).sub
        (contDiffOn_const.add (contDiff_const.inner ℝ contDiff_id).contDiffOn)
    have hutil_conv : ConvexOn ℝ Ω_r util := by
      refine ⟨hΩr_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have h1 := hu_conv.2 (hΩr_sub hx) (hΩr_sub hy) ha hb hab
      simp only [smul_eq_mul] at h1
      have hlin : ⟪p₀, (a • x + b • y) - x₀⟫_ℝ =
          a * ⟪p₀, x - x₀⟫_ℝ + b * ⟪p₀, y - x₀⟫_ℝ := by
        have hsub : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
          have hsum : (a + b) • x₀ = x₀ := by rw [hab, one_smul]
          calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hsum]
            _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      simp only [util, smul_eq_mul, hlin]
      have hφ_eq : a * φ x₀ + b * φ x₀ = φ x₀ := by rw [← add_mul, hab, one_mul]
      linarith only [h1, hφ_eq]
    have hutil_det : ∀ x ∈ Ω_r, (fderiv ℝ (∇ util) x).det ≤ (fderiv ℝ (∇ wδ) x).det := fun x hx ↦ by
      rw [hwδ_det x hx, hutil_sub,
        fderiv_gradient_sub_affine hopen hu_cd (φ x₀ - ⟪p₀, x₀⟫_ℝ) p₀ (hΩr_sub hx)]
      exact (hdet x (hΩr_sub hx)).2
    have hfr_cmp : ∀ x ∈ frontier Ω_r, wδ x ≤ util x := by
      intro x hx
      have hx_clΩ : x ∈ closure Ω := closure_mono hΩr_sub hx.1
      have hx_le_r : tFun x ≤ r := by
        have hsub_cl : closure Ω_r ⊆ {y | tFun y ≤ r} :=
          closure_minimal (fun y hy ↦ le_of_lt hy.2) (isClosed_Iic.preimage ht_cont)
        exact hsub_cl hx.1
      have hx_not_Ωr : x ∉ Ω_r := by
        have := hx.2; rwa [hΩr_open.interior_eq] at this
      by_cases hxΩ : x ∈ Ω
      · have htr_eq : tFun x = r := le_antisymm hx_le_r (not_lt.mp fun hlt ↦ hx_not_Ωr ⟨hxΩ, hlt⟩)
        have h1 := hη₁_le x ⟨hx_clΩ, htr_eq⟩
        have h2 : δ * tFun x ≤ η₁ := by
          rw [htr_eq]
          calc δ * r ≤ (η₁ / r) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr_pos.le
            _ = η₁ := div_mul_cancel₀ η₁ hr_pos.ne'
        dsimp only [wδ]; linarith only [h1, h2]
      · have hx_fr : x ∈ frontier Ω := by rw [frontier, hopen.interior_eq]; exact ⟨hx_clΩ, hxΩ⟩
        have h1 := hfr_diff x hx_fr hx_le_r
        have hqc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le
          hx₀ hx_clΩ
        have ht_nn : 0 ≤ tFun x := le_trans (mul_nonneg hκ_pos.le (sq_nonneg _)) hqc.1
        have h2 : δ * tFun x ≤ (ε / (2 * C_Ω)) * tFun x :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) ht_nn
        dsimp only [wδ]; linarith only [h1, h2]
    have hcmp := le_of_det_le_of_le_frontier hn hΩr_open hΩr_bdd hutil_conv hwδ_conv
      (hutil_cont.mono (closure_mono hΩr_sub)) hwδ_cd.continuous.continuousOn
      hutil_cd hwδ_cd.contDiffOn hutil_det hfr_cmp
    let δ_fin : ℝ := min δ (η₂ / D_Ω)
    have hδ_fin_pos : 0 < δ_fin := lt_min hδ_pos (div_pos hη₂_pos hD_Ω)
    obtain ⟨x, hx_cl, hx_lt⟩ := hmax δ_fin hδ_fin_pos
    have hqc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le hx₀
      hx_cl
    have ht_nn : 0 ≤ tFun x := le_trans (mul_nonneg hκ_pos.le (sq_nonneg _)) hqc.1
    by_cases htr : r ≤ tFun x
    · have h1 := hη₂_le x ⟨hx_cl, htr⟩
      have ht_le_D : tFun x ≤ D_Ω := by
        have h2 := abs_real_inner_le_norm (x - x₀) ν
        rw [hν_norm, mul_one] at h2
        exact ((le_abs_self _).trans h2).trans (hdiam x hx_cl x₀ (frontier_subset_closure hx₀))
      have h3 : δ_fin * tFun x ≤ η₂ := by
        calc δ_fin * tFun x ≤ (η₂ / D_Ω) * D_Ω :=
              mul_le_mul (min_le_right _ _) ht_le_D ht_nn (div_nonneg hη₂_pos.le hD_Ω.le)
          _ = η₂ := div_mul_cancel₀ η₂ hD_Ω.ne'
      dsimp only [util, tFun] at h1 h3; linarith only [hx_lt, h1, h3]
    · push Not at htr
      have hx_clΩr : x ∈ closure Ω_r := by
        obtain ⟨seq, hseqΩ, hlim⟩ := mem_closure_iff_seq_limit.mp hx_cl
        rw [mem_closure_iff_seq_limit]
        have hev : ∀ᶠ k in atTop, tFun (seq k) < r :=
          (ht_cont.tendsto x |>.comp hlim).eventually (Iio_mem_nhds htr)
        obtain ⟨N, hN⟩ := eventually_atTop.mp hev
        refine ⟨fun k ↦ seq (k + N), fun k ↦ ⟨hseqΩ (k + N), hN (k + N) (Nat.le_add_left N k)⟩,
          hlim.comp (tendsto_add_atTop_nat N)⟩
      have h1 := hcmp x hx_clΩr
      have hw_nn : 0 ≤ wLow x := by
        have hB_nn : 0 ≤ B_ε := by dsimp only [B_ε]; positivity
        dsimp only [wLow]; positivity
      have h2 : δ_fin * tFun x ≤ δ * tFun x := mul_le_mul_of_nonneg_right (min_le_left _ _) ht_nn
      dsimp only [wδ, util, tFun] at h1 h2; linarith only [hx_lt, h1, hw_nn, h2]
  obtain ⟨x_r, hx_r_cl, hx_r_t, hx_r_w⟩ := hcont_slice
  refine ⟨x_r, hx_r_cl, hx_r_t, ?_⟩
  have hqc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le hx₀
    hx_r_cl
  have hx_r'_sq : ‖(x_r - x₀) - tFun x_r • ν‖ ^ 2 ≤ κ_Ω⁻¹ * r := by
    have h1 : ‖(x_r - x₀) - tFun x_r • ν‖ ^ 2 ≤ ‖x_r - x₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_proj_le hν_norm) 2
    have h2 : κ_Ω * ‖x_r - x₀‖ ^ 2 ≤ r := by
      have hqc1 : κ_Ω * ‖x_r - x₀‖ ^ 2 ≤ tFun x_r := hqc.1
      rw [hx_r_t] at hqc1; exact hqc1
    have h3 : ‖x_r - x₀‖ ^ 2 ≤ κ_Ω⁻¹ * r := by
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hκ_pos.le)
      rwa [inv_mul_cancel_left₀ hκ_pos.ne'] at this
    exact h1.trans h3
  have hB_r2 : B_ε * r ^ 2 ≤ (1 / (4 * C_Ω)) * ε * r := by
    have h1 : B_ε * r ≤ ε / (4 * C_Ω) := by
      rw [le_div_iff₀ (by positivity : 0 < 4 * C_Ω)]
      linarith only [hB_r]
    calc B_ε * r ^ 2 = (B_ε * r) * r := by ring
      _ ≤ (ε / (4 * C_Ω)) * r := mul_le_mul_of_nonneg_right h1 hr_pos.le
      _ = (1 / (4 * C_Ω)) * ε * r := by ring
  calc u x_r - φ x₀ - ⟪p₀, x_r - x₀⟫_ℝ ≤ wLow x_r := hx_r_w
    _ = ε * ‖(x_r - x₀) - tFun x_r • ν‖ ^ 2 + B_ε * r ^ 2 := by
        dsimp only [wLow]; rw [hx_r_t]
    _ ≤ ε * (κ_Ω⁻¹ * r) + (1 / (4 * C_Ω)) * ε * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx_r'_sq hε_pos.le) hB_r2
    _ = (κ_Ω⁻¹ + 1 / (4 * C_Ω)) * ε * r := by ring

end TauCeti.PDE

end
