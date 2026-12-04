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
public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryBarrier
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Boundary `C^{1, 1/(n+1)}` Regularity for Monge–Ampère Solutions

Pure-proof under standard Lean axioms of Savin's pointwise boundary `C^{1, 1/(n+1)}` growth
estimate and boundary
gradient Hölder bounds for convex `C²(Ω) ∩ C(closure Ω)` solutions of `lam ≤ det D²u ≤ Lam` on a
bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) with `C³` boundary datum `φ`.

Main results:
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

/-- Squared norm of the orthogonal complement along a unit vector `ν`. -/
private lemma norm_sub_proj_le_bh {n : ℕ} {ν v : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ‖v - ⟪v, ν⟫_ℝ • ν‖ ≤ ‖v‖ := by
  have h1 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have hsq : ‖v - ⟪v, ν⟫_ℝ • ν‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, ν⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      h1, real_inner_self_eq_norm_sq, real_inner_comm ν v]
    ring
  have hle : ‖v - ⟪v, ν⟫_ℝ • ν‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [hsq]; linarith [sq_nonneg ⟪v, ν⟫_ℝ]
  nlinarith [norm_nonneg (v - ⟪v, ν⟫_ℝ • ν), norm_nonneg v]

/-- The orthogonal complement `v - ⟪v, ν⟫ • ν` is orthogonal to the unit vector `ν`. -/
private lemma inner_sub_proj_zero_bh {n : ℕ} {ν v : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ⟪v - ⟪v, ν⟫_ℝ • ν, ν⟫_ℝ = 0 := by
  have h1 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  rw [inner_sub_left, real_inner_smul_left, h1, mul_one, sub_self]

/-- Normal-ray `C^{1, 1/(n+1)}` growth estimate at every boundary point `x₀ ∈ frontier Ω` (`n ≥ 2`):
for all `t ∈ (0, t_max]`, `u(x₀ + t • ν) - φ x₀ - ⟪p₀, t • ν⟫ ≤ C_ray * t ^ (1 + 1/(n+1))`. -/
theorem normal_ray_power_bound {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ D_Ω lam Lam Mφ : ℝ}
    (hn2 : 2 ≤ n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hD_Ω : 0 < D_Ω) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) :
    ∃ t_max C_ray : ℝ, 0 < t_max ∧ t_max ≤ 1 ∧ t_max ≤ min (δ_W / 2) (m_ρ / (2 * M₂)) / 2 ∧
      t_max ≤ (c / (2 * M₁)) * (min 1 (min δ_W (m_ρ / M₂))) ^ 2 / 2 ∧
      0 < C_ray ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
        {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {H : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ closure Ω, ‖G x‖ ≤ Mφ ∧ ‖H x‖ ≤ Mφ) →
        (∀ x ∈ closure Ω, ∀ x₀ ∈ closure Ω,
          |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ| ≤ (Mφ / 2) * ‖x - x₀‖ ^ 2) →
        (∀ x ∈ closure Ω, ∀ x₀ ∈ closure Ω,
          |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪H x₀ (x - x₀), x - x₀⟫_ℝ| ≤
            (Mφ / 6) * ‖x - x₀‖ ^ 3) →
        ∀ x₀ ∈ frontier Ω,
          let ν := innerNormal ρ x₀
          let p₀' := G x₀ - ⟪G x₀, ν⟫_ℝ • ν
          let a₀ := sSup {a : ℝ | ∀ x ∈ closure Ω, φ x₀ + ⟪p₀' + a • ν, x - x₀⟫_ℝ ≤ u x}
          let p₀ := p₀' + a₀ • ν
          ∀ t ∈ Ioc (0 : ℝ) t_max,
            u (x₀ + t • ν) - φ x₀ - ⟪p₀, t • ν⟫_ℝ ≤ C_ray * t ^ (1 + 1 / (n + 1 : ℝ)) := by
  have hn : 0 < n := by omega
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hgrad_le_fr : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁ := fun x hx ↦
    hgrad_le x (frontier_subset_closure hx)
  obtain ⟨A, B, C₀, L₀, hA, _, _, hL₀, hgb⟩ :=
    global_barriers_and_gradient_bound hn hopen hbdd hne hconv hW hclW hρ2
      hc hD_Ω hM₁ hLam hMφ hfr hhess hdiam hgrad_le
  obtain ⟨r_Ω, C_Ω_g, _, hr_Ω, hC_Ω_g, _, hgraph⟩ :=
    domain_boundary_graph hopen hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hgrad_ge hgrad_le_fr hderiv_le
  let κ_Ω : ℝ := c / (2 * M₁)
  have hκ_pos : 0 < κ_Ω := by positivity
  let C_Ω : ℝ := M₂ / m_ρ
  have hC_Ω_pos : 0 < C_Ω := div_pos hM₂ hm_ρ
  let r_in : ℝ := min (δ_W / 2) (m_ρ / (2 * M₂))
  have hr_in_pos : 0 < r_in := by positivity
  let r_loc : ℝ := min 1 (min δ_W (m_ρ / M₂))
  have hr_loc_pos : 0 < r_loc := by positivity
  let r_g : ℝ := min 1 (min r_Ω (r_loc / (1 + C_Ω_g)))
  have hr_g_pos : 0 < r_g := by positivity
  let A_sup : ℝ := max (Mφ + (Mφ / 2) * κ_Ω⁻¹ + A * M₁) L₀
  have hA_sup : 0 < A_sup := lt_of_lt_of_le hL₀ (le_max_right _ _)
  let M_Q : ℝ := Mφ + ((Mφ + A_sup) / m_ρ) * M₂
  have hM_Q_pos : 0 < M_Q := by positivity
  let C_3 : ℝ := (Mφ / 6) * (1 + C_Ω) ^ 3 + (1 / 2) * (2 * C_Ω + C_Ω ^ 2) * Mφ +
    ((Mφ + A_sup) / (2 * m_ρ)) * (2 * C_Ω + C_Ω ^ 2) * M₂ +
    ((Mφ + A_sup) / (6 * m_ρ)) * M₃ * (1 + C_Ω) ^ 3
  have hC_3_pos : 0 < C_3 := by positivity
  let c₁ : ℝ := min 2 (min r_in (min (κ_Ω * r_loc ^ 2)
    (min (κ_Ω * r_g ^ 2) (min (κ_Ω / (16 * C_3 ^ 2)) ((2 : ℝ) ^ (n - 2) / (Lam * C_Ω))))))
  have hc₁_pos : 0 < c₁ := by positivity
  let t_max : ℝ := c₁ / 2
  have ht_max_pos : 0 < t_max := by positivity
  have hc₁_2 : c₁ ≤ 2 := min_le_left _ _
  have hc₁_rin : c₁ ≤ r_in := (min_le_right _ _).trans (min_le_left _ _)
  have hc₁_rloc : c₁ ≤ κ_Ω * r_loc ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₁_rg : c₁ ≤ κ_Ω * r_g ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc₁_C3 : c₁ ≤ κ_Ω / (16 * C_3 ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hc₁_Lam : c₁ ≤ (2 : ℝ) ^ (n - 2) / (Lam * C_Ω) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  let K₁ : ℝ := κ_Ω⁻¹ + 1 / (4 * C_Ω)
  let K₂ : ℝ := ((1 / 2) * M_Q + C_3) / κ_Ω
  let α_b : ℝ := 1 / (n + 1 : ℝ)
  let C_ray : ℝ := max ((K₁ + K₂) * (2 / c₁) ^ α_b)
    ((2 / κ_Ω) * (2 / c₁) ^ α_b + C_3 / (κ_Ω * Real.sqrt κ_Ω))
  have hC_ray_pos : 0 < C_ray := by
    have h1 : 0 < (K₁ + K₂) * (2 / c₁) ^ α_b := by positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  refine ⟨t_max, C_ray, ht_max_pos, by dsimp only [t_max]; linarith only [hc₁_2],
    by dsimp only [t_max, r_in] at hc₁_rin ⊢; linarith only [hc₁_rin],
    by dsimp only [t_max, κ_Ω, r_loc] at hc₁_rloc ⊢; linarith only [hc₁_rloc], hC_ray_pos, ?_⟩
  intro u φ G H hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry hGH_bd hφ_tay2 hφ_tay3
    x₀ hx₀ ν p₀' a₀ p₀ t ht
  have hgb_u := hgb hu_c hu_cd hu_conv (fun x hx ↦ (hdet x hx).2) hφ_c hφ_cd hφ_b hbdry
  have hplane := exists_maximal_boundary_support_plane hconv hW hclW hρ2 hsign hfr hhess hballW
    hc hδ_W hm_ρ hM₁ hM₂ hMφ hA hgrad_ge hgrad_le_fr
    (fun a ha b hb ↦ (hderiv_le a ha b hb).2.1)
    (fun x hx ↦ (hGH_bd x hx).1) hφ_tay2
    (fun x hx ↦ (hgb_u.1 x hx).1) hgb_u.2.2.2 hbdry hx₀
  have hexp := boundary_cubic_expansion_of_tilted hopen hconv hW hclW hρ3 hsign hfr hhess hballW
    hc hδ_W hm_ρ hM₁ hM₂ hM₃ hMφ hA_sup hgrad_ge hgrad_le_fr hderiv_le
    (fun x hx ↦ (hGH_bd x hx).1) (fun x hx ↦ (hGH_bd x hx).2) hφ_tay3 hbdry hx₀
    hplane.1 hplane.2.2.2.1
  have hgrad0 : ∇ ρ x₀ ≠ 0 := (hfr x₀ hx₀).2
  have hν_norm : ‖ν‖ = 1 := norm_innerNormal hgrad0
  let s₀ : ℝ := ⟪G x₀, ν⟫_ℝ - a₀
  let A_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    H x₀ + (s₀ / ‖∇ ρ x₀‖) • fderiv ℝ (∇ ρ) x₀
  obtain ⟨e₁, μ, he₁_norm, he₁_orth, hμ_nn, he₁_val, hμ_min⟩ :=
    exists_min_tangential_eigenvalue hn2 hν_norm A_op hexp.2.1
  let util : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ
  have hutil_x₀ : util x₀ = 0 := by simp [util, hbdry hx₀]
  have hutil_conv : ConvexOn ℝ (closure Ω) util := by
    have hu_cl_conv : ConvexOn ℝ (closure Ω) u :=
      convexOn_closure_of_convexOn_continuousOn hconv hu_conv hu_c
    refine ⟨hconv.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := hu_cl_conv.2 hx hy ha hb hab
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
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ t_max := ht.2
  let ε : ℝ := (2 * t / c₁) ^ α_b
  have h2tc₁_pos : 0 < 2 * t / c₁ := by positivity
  have h2tc₁_le1 : 2 * t / c₁ ≤ 1 :=
    (div_le_one hc₁_pos).mpr (by dsimp only [t_max] at ht_le; linarith)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos h2tc₁_pos α_b
  have hε_le1 : ε ≤ 1 := Real.rpow_le_one h2tc₁_pos.le h2tc₁_le1 (by positivity)
  have hε_pow : ε ^ (n + 1) = 2 * t / c₁ := by
    rw [← Real.rpow_natCast ε (n + 1)]
    dsimp only [ε, α_b]
    rw [← Real.rpow_mul h2tc₁_pos.le]
    have hne0 : (n + 1 : ℝ) ≠ 0 := by positivity
    have h1 : (1 / (n + 1 : ℝ)) * ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [h1, Real.rpow_one]
  have hε_t : ε * t = (2 / c₁) ^ α_b * t ^ (1 + α_b) := by
    have h1 : 2 * t / c₁ = (2 / c₁) * t := by ring
    dsimp only [ε]
    rw [h1, Real.mul_rpow (by positivity) ht_pos.le, Real.rpow_add ht_pos, Real.rpow_one]
    ring
  have hgoal_eq : u (x₀ + t • ν) - φ x₀ - ⟪p₀, t • ν⟫_ℝ = util (x₀ + t • ν) := by
    simp [util]
  rw [hgoal_eq]
  -- Dichotomy: `ε ≤ μ / 4` (Subcase 1) vs. `μ < 4 * ε` (Subcase 2).
  by_cases hcase : ε ≤ μ / 4
  · -- Subcase 1: Savin quadratic barrier on `{t < r}` + boundary balancing point `p_ε`.
    let r : ℝ := c₁ * ε ^ n
    have hr_pos : 0 < r := by positivity
    have hεr : ε * r = 2 * t := by
      have h1 : ε * (c₁ * ε ^ n) = c₁ * ε ^ (n + 1) := by rw [pow_succ]; ring
      dsimp only [r]; rw [h1, hε_pow]; field_simp
    have hfr_lb : ∀ x ∈ frontier Ω, ‖x - x₀‖ ≤ r_loc →
        let tx := ⟪x - x₀, ν⟫_ℝ
        let x' := (x - x₀) - tx • ν
        tx ≤ C_Ω * ‖x'‖ ^ 2 ∧ (μ / 2) * ‖x'‖ ^ 2 - C_3 * ‖x'‖ ^ 3 ≤ util x := by
      intro x hx hdist
      have h1 : ⟪x - x₀, ν⟫_ℝ ≤ C_Ω * ‖(x - x₀) - ⟪x - x₀, ν⟫_ℝ • ν‖ ^ 2 ∧
          ‖x - x₀‖ ≤ (1 + C_Ω) * ‖(x - x₀) - ⟪x - x₀, ν⟫_ℝ • ν‖ ∧
          |util x - (1 / 2) * ⟪A_op ((x - x₀) - ⟪x - x₀, ν⟫_ℝ • ν),
            (x - x₀) - ⟪x - x₀, ν⟫_ℝ • ν⟫_ℝ| ≤
            C_3 * ‖(x - x₀) - ⟪x - x₀, ν⟫_ℝ • ν‖ ^ 3 := hexp.2.2 x hx hdist
      refine ⟨h1.1, ?_⟩
      have h2 := hμ_min ((x - x₀) - ⟪x - x₀, ν⟫_ℝ • ν) (inner_sub_proj_zero_bh hν_norm)
      have h3 := (abs_le.mp h1.2.2).1
      linarith only [h2, h3]
    obtain ⟨x_r, hx_r_cl, hx_r_t, hx_r_bd⟩ :=
      exists_slice_contact_below_barrier hn2 hopen hbdd hne hconv hW hclW hρ3
        hsign hfr hhess hballW hc hδ_W hm_ρ hM₁ hM₂ hM₃ hD_Ω hlam hlamLam hMφ hC_3_pos
        hgrad_ge hgrad_le_fr hderiv_le hdiam hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry
        hx₀ hplane.2.2.2.1 hplane.2.2.2.2 hfr_lb hε_pos hε_le1 hcase hc₁_pos rfl
        hc₁_rloc hc₁_C3 hc₁_Lam
    have hx_r_t' : ⟪x_r - x₀, ν⟫_ℝ = r := hx_r_t
    let xr' : EuclideanSpace ℝ (Fin n) := (x_r - x₀) - r • ν
    have hxr'_orth : ⟪xr', ν⟫_ℝ = 0 := by
      dsimp only [xr']; rw [← hx_r_t']; exact inner_sub_proj_zero_bh hν_norm
    have hxr'_sq : ‖xr'‖ ^ 2 ≤ r / κ_Ω := by
      have hqc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess
        hgrad_le_fr hx₀ hx_r_cl
      have h1 : ‖xr'‖ ^ 2 ≤ ‖x_r - x₀‖ ^ 2 := by
        have hle := norm_sub_proj_le_bh (v := x_r - x₀) hν_norm
        rw [hx_r_t'] at hle
        nlinarith only [hle, norm_nonneg xr', norm_nonneg (x_r - x₀)]
      have h2 : ‖x_r - x₀‖ ^ 2 ≤ r / κ_Ω := by
        rw [le_div_iff₀ hκ_pos]
        have hqc1 : κ_Ω * ‖x_r - x₀‖ ^ 2 ≤ ⟪x_r - x₀, ν⟫_ℝ := hqc.1
        rw [hx_r_t'] at hqc1; linarith only [hqc1]
      exact h1.trans h2
    let w_p : EuclideanSpace ℝ (Fin n) := -(ε • xr')
    have hwp_orth : ⟪w_p, ν⟫_ℝ = 0 := by
      simp only [w_p, inner_neg_left, real_inner_smul_left, hxr'_orth, mul_zero, neg_zero]
    have hwp_norm : ‖w_p‖ = ε * ‖xr'‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hwp_le_rg : ‖w_p‖ ≤ r_g := by
      have hr_le_c₁ : r ≤ c₁ := by
        dsimp only [r]
        calc c₁ * ε ^ n ≤ c₁ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε_pos.le hε_le1)
              hc₁_pos.le
          _ = c₁ := mul_one _
      have hε_sq : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_le1]
      have hsq : ‖w_p‖ ^ 2 ≤ r_g ^ 2 := by
        calc ‖w_p‖ ^ 2 = ε ^ 2 * ‖xr'‖ ^ 2 := by rw [hwp_norm]; ring
          _ ≤ 1 * (r / κ_Ω) := mul_le_mul hε_sq hxr'_sq (sq_nonneg _) zero_le_one
          _ ≤ c₁ / κ_Ω := by rw [one_mul]; exact div_le_div_of_nonneg_right hr_le_c₁ hκ_pos.le
          _ ≤ r_g ^ 2 := (div_le_iff₀' hκ_pos).mpr hc₁_rg
      nlinarith only [hsq, norm_nonneg w_p, hr_g_pos]
    have hwp_le_1 : ‖w_p‖ ≤ 1 := hwp_le_rg.trans (min_le_left _ _)
    have hwp_le_rΩ : ‖w_p‖ ≤ r_Ω := hwp_le_rg.trans ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨t_p, hp_fr, htp_lo, htp_hi, _⟩ := hgraph hx₀ hwp_orth hwp_le_rΩ
    let p_ε : EuclideanSpace ℝ (Fin n) := x₀ + w_p + t_p • ν
    have htp_nn : 0 ≤ t_p := le_trans (mul_nonneg hκ_pos.le (sq_nonneg _)) htp_lo
    have hp_dist : ‖p_ε - x₀‖ ≤ r_loc := by
      have hsub : p_ε - x₀ = w_p + t_p • ν := by dsimp only [p_ε]; abel
      have htri : ‖p_ε - x₀‖ ≤ ‖w_p‖ + t_p := by
        calc ‖p_ε - x₀‖ = ‖w_p + t_p • ν‖ := by rw [hsub]
          _ ≤ ‖w_p‖ + ‖t_p • ν‖ := norm_add_le _ _
          _ = ‖w_p‖ + t_p := by rw [norm_smul, Real.norm_of_nonneg htp_nn, hν_norm, mul_one]
      have htp_lin : t_p ≤ C_Ω_g * ‖w_p‖ := by
        calc t_p ≤ C_Ω_g * ‖w_p‖ ^ 2 := htp_hi
          _ = C_Ω_g * (‖w_p‖ * ‖w_p‖) := by ring
          _ ≤ C_Ω_g * (1 * ‖w_p‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwp_le_1 (norm_nonneg _))
                hC_Ω_g.le
          _ = C_Ω_g * ‖w_p‖ := by ring
      have hrg_rloc : (1 + C_Ω_g) * r_g ≤ r_loc := by
        have h1 : r_g ≤ r_loc / (1 + C_Ω_g) := (min_le_right _ _).trans (min_le_right _ _)
        have h2 := (le_div_iff₀ (by positivity : 0 < 1 + C_Ω_g)).mp h1
        linarith only [h2]
      nlinarith only [htri, htp_lin, hwp_le_rg, hrg_rloc, hC_Ω_g]
    have hp_exp : |util p_ε - (1 / 2) * ⟪A_op ((p_ε - x₀) - ⟪p_ε - x₀, ν⟫_ℝ • ν),
        (p_ε - x₀) - ⟪p_ε - x₀, ν⟫_ℝ • ν⟫_ℝ| ≤
        C_3 * ‖(p_ε - x₀) - ⟪p_ε - x₀, ν⟫_ℝ • ν‖ ^ 3 := (hexp.2.2 p_ε hp_fr hp_dist).2.2
    have hp_t : ⟪p_ε - x₀, ν⟫_ℝ = t_p := by
      have hsub : p_ε - x₀ = w_p + t_p • ν := by dsimp only [p_ε]; abel
      rw [hsub, inner_add_left, hwp_orth, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν_norm]
      ring
    have hp_x' : (p_ε - x₀) - ⟪p_ε - x₀, ν⟫_ℝ • ν = w_p := by
      rw [hp_t]; dsimp only [p_ε]; abel
    rw [hp_x'] at hp_exp
    have hp_bd : util p_ε ≤ K₂ * ε ^ 2 * r := by
      have h1 : util p_ε - (1 / 2) * ⟪A_op w_p, w_p⟫_ℝ ≤ C_3 * ‖w_p‖ ^ 3 :=
        (abs_le.mp hp_exp).2
      have h2 : ⟪A_op w_p, w_p⟫_ℝ ≤ M_Q * ‖w_p‖ ^ 2 := by
        have ha := (le_abs_self _).trans (abs_real_inner_le_norm (A_op w_p) w_p)
        have hb := (A_op.le_opNorm w_p).trans (mul_le_mul_of_nonneg_right hexp.1 (norm_nonneg _))
        have hc := ha.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        nlinarith only [hc]
      have h3 : ‖w_p‖ ^ 3 ≤ ‖w_p‖ ^ 2 := by
        calc ‖w_p‖ ^ 3 = ‖w_p‖ * ‖w_p‖ ^ 2 := by ring
          _ ≤ 1 * ‖w_p‖ ^ 2 := mul_le_mul_of_nonneg_right hwp_le_1 (sq_nonneg _)
          _ = ‖w_p‖ ^ 2 := one_mul _
      have h4 : ‖w_p‖ ^ 2 ≤ ε ^ 2 * (r / κ_Ω) := by
        rw [hwp_norm, mul_pow]
        exact mul_le_mul_of_nonneg_left hxr'_sq (sq_nonneg ε)
      calc util p_ε ≤ ((1 / 2) * M_Q + C_3) * ‖w_p‖ ^ 2 := by
            nlinarith only [h1, h2, h3, hC_3_pos]
        _ ≤ ((1 / 2) * M_Q + C_3) * (ε ^ 2 * (r / κ_Ω)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = K₂ * ε ^ 2 * r := by dsimp only [K₂]; ring
    -- Convex combination `y_s = (ε/(1+ε)) x_r + (1/(1+ε)) p_ε` hits the normal ray (`t_s ≥ t`).
    let θ : ℝ := ε / (1 + ε)
    have hθ_pos : 0 < θ := div_pos hε_pos (by linarith only [hε_pos])
    have h1mθ : 1 - θ = 1 / (1 + ε) := by dsimp only [θ]; field_simp; ring
    have h1mθ_pos : 0 < 1 - θ := by rw [h1mθ]; positivity
    let t_s : ℝ := (ε * r + t_p) / (1 + ε)
    have ht_s_ge : t ≤ t_s := by
      have h1 : ε * r / (1 + ε) ≤ t_s :=
        div_le_div_of_nonneg_right (by linarith only [htp_nn]) (by linarith only [hε_pos])
      have h2 : t ≤ ε * r / (1 + ε) := by
        rw [hεr, le_div_iff₀ (by linarith only [hε_pos] : 0 < 1 + ε)]
        nlinarith only [hε_le1, ht_pos]
      exact h2.trans h1
    have ht_s_pos : 0 < t_s := lt_of_lt_of_le ht_pos ht_s_ge
    let y_s : EuclideanSpace ℝ (Fin n) := θ • x_r + (1 - θ) • p_ε
    have hy_s_eq : y_s = x₀ + t_s • ν := by
      have hx_r_eq : x_r = x₀ + xr' + r • ν := by dsimp only [xr']; abel
      have hcancel : θ - (1 - θ) * ε = 0 := by rw [h1mθ]; dsimp only [θ]; field_simp; ring
      have hcoeff : θ * r + (1 - θ) * t_p = t_s := by
        rw [h1mθ]; dsimp only [θ, t_s]; field_simp
      calc y_s = θ • (x₀ + xr' + r • ν) + (1 - θ) • (x₀ + -(ε • xr') + t_p • ν) := by
            dsimp only [y_s, p_ε, w_p]; rw [← hx_r_eq]
        _ = (θ + (1 - θ)) • x₀ + (θ - (1 - θ) * ε) • xr' + (θ * r + (1 - θ) * t_p) • ν := by
            module
        _ = x₀ + t_s • ν := by rw [add_sub_cancel, one_smul, hcancel, zero_smul, add_zero, hcoeff]
    have hy_s_cl : y_s ∈ closure Ω :=
      hconv.closure hx_r_cl (frontier_subset_closure hp_fr) hθ_pos.le h1mθ_pos.le
        (add_sub_cancel _ _)
    have hy_s_bd : util y_s ≤ (K₁ + K₂) * ε * t_s := by
      have h1 := hutil_conv.2 hx_r_cl (frontier_subset_closure hp_fr) hθ_pos.le h1mθ_pos.le
        (add_sub_cancel _ _)
      have h2 : θ * (K₁ * ε * r) + (1 - θ) * (K₂ * ε ^ 2 * r) =
          (K₁ + K₂) * ε * ((ε * r) / (1 + ε)) := by
        rw [h1mθ]; dsimp only [θ]; field_simp
      have h3 : (ε * r) / (1 + ε) ≤ t_s :=
        div_le_div_of_nonneg_right (by linarith only [htp_nn]) (by linarith only [hε_pos])
      have hK_nn : 0 ≤ (K₁ + K₂) * ε := mul_nonneg (by positivity) hε_pos.le
      calc util y_s ≤ θ * util x_r + (1 - θ) * util p_ε := by
            simp only [smul_eq_mul] at h1; exact h1
        _ ≤ θ * (K₁ * ε * r) + (1 - θ) * (K₂ * ε ^ 2 * r) :=
            add_le_add (mul_le_mul_of_nonneg_left hx_r_bd hθ_pos.le)
              (mul_le_mul_of_nonneg_left hp_bd h1mθ_pos.le)
        _ = (K₁ + K₂) * ε * ((ε * r) / (1 + ε)) := h2
        _ ≤ (K₁ + K₂) * ε * t_s := mul_le_mul_of_nonneg_left h3 hK_nn
    -- Ray convexity from `x₀` to `y_s`.
    let lam_t : ℝ := t / t_s
    have hlam_pos : 0 < lam_t := div_pos ht_pos ht_s_pos
    have hlam_le1 : lam_t ≤ 1 := (div_le_one ht_s_pos).mpr ht_s_ge
    have hray_eq : x₀ + t • ν = (1 - lam_t) • x₀ + lam_t • y_s := by
      rw [hy_s_eq]
      have h1 : lam_t * t_s = t := div_mul_cancel₀ t ht_s_pos.ne'
      calc x₀ + t • ν = (1 - lam_t + lam_t) • x₀ + (lam_t * t_s) • ν := by
            rw [sub_add_cancel, one_smul, h1]
        _ = (1 - lam_t) • x₀ + lam_t • (x₀ + t_s • ν) := by module
    have hray_bd : util (x₀ + t • ν) ≤ (K₁ + K₂) * ε * t := by
      rw [hray_eq]
      have h1 := hutil_conv.2 (frontier_subset_closure hx₀) hy_s_cl (sub_nonneg.mpr hlam_le1)
        hlam_pos.le (sub_add_cancel 1 lam_t)
      rw [smul_eq_mul, smul_eq_mul, hutil_x₀, mul_zero, zero_add] at h1
      calc util ((1 - lam_t) • x₀ + lam_t • y_s) ≤ lam_t * util y_s := h1
        _ ≤ lam_t * ((K₁ + K₂) * ε * t_s) := mul_le_mul_of_nonneg_left hy_s_bd hlam_pos.le
        _ = (K₁ + K₂) * ε * t := by dsimp only [lam_t]; field_simp
    calc util (x₀ + t • ν) ≤ (K₁ + K₂) * ε * t := hray_bd
      _ = ((K₁ + K₂) * (2 / c₁) ^ α_b) * t ^ (1 + α_b) := by rw [mul_assoc, hε_t]; ring
      _ ≤ C_ray * t ^ (1 + α_b) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _)
  · -- Subcase 2: `μ < 4 * ε` — test the boundary graph along `± √(t / κ_Ω) • e₁`.
    push Not at hcase
    let s : ℝ := Real.sqrt (t / κ_Ω)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos ht_pos hκ_pos)
    have hs_sq : s ^ 2 = t / κ_Ω := Real.sq_sqrt (div_pos ht_pos hκ_pos).le
    have hs_le_rg : s ≤ r_g := by
      have h1 : t / κ_Ω ≤ r_g ^ 2 := by
        rw [div_le_iff₀' hκ_pos]
        have : t ≤ c₁ := by dsimp only [t_max] at ht_le; linarith
        exact this.trans hc₁_rg
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hr_g_pos.le)
    have hs_le_1 : s ≤ 1 := hs_le_rg.trans (min_le_left _ _)
    have hs_le_rΩ : s ≤ r_Ω := hs_le_rg.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hnorm_p : ‖s • e₁‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, he₁_norm, mul_one]
    have hnorm_m : ‖-(s • e₁)‖ = s := by rw [norm_neg, hnorm_p]
    have horth_p : ⟪s • e₁, ν⟫_ℝ = 0 := by rw [real_inner_smul_left, he₁_orth, mul_zero]
    have horth_m : ⟪-(s • e₁), ν⟫_ℝ = 0 := by rw [inner_neg_left, horth_p, neg_zero]
    obtain ⟨t_p, hqp_fr, htp_lo, htp_hi, _⟩ := hgraph hx₀ horth_p (by rwa [hnorm_p])
    obtain ⟨t_m, hqm_fr, htm_lo, htm_hi, _⟩ := hgraph hx₀ horth_m (by rwa [hnorm_m])
    let q_p : EuclideanSpace ℝ (Fin n) := x₀ + s • e₁ + t_p • ν
    let q_m : EuclideanSpace ℝ (Fin n) := x₀ + -(s • e₁) + t_m • ν
    have htp_ge_t : t ≤ t_p := by
      calc t = κ_Ω * (t / κ_Ω) := by field_simp
        _ = κ_Ω * ‖s • e₁‖ ^ 2 := by rw [hnorm_p, hs_sq]
        _ ≤ t_p := htp_lo
    have htm_ge_t : t ≤ t_m := by
      calc t = κ_Ω * (t / κ_Ω) := by field_simp
        _ = κ_Ω * ‖-(s • e₁)‖ ^ 2 := by rw [hnorm_m, hs_sq]
        _ ≤ t_m := htm_lo
    have hdist_q : ∀ (w : EuclideanSpace ℝ (Fin n)) (tw : ℝ),
        ‖w‖ = s → 0 ≤ tw → tw ≤ C_Ω_g * ‖w‖ ^ 2 → ‖(x₀ + w + tw • ν) - x₀‖ ≤ r_loc := by
      intro w tw hwn htw_nn htw_hi
      have hsub : x₀ + w + tw • ν - x₀ = w + tw • ν := by abel
      have htri : ‖x₀ + w + tw • ν - x₀‖ ≤ s + tw := by
        calc ‖x₀ + w + tw • ν - x₀‖ = ‖w + tw • ν‖ := by rw [hsub]
          _ ≤ ‖w‖ + ‖tw • ν‖ := norm_add_le _ _
          _ = s + tw := by rw [hwn, norm_smul, Real.norm_of_nonneg htw_nn, hν_norm, mul_one]
      have htw_lin : tw ≤ C_Ω_g * s := by
        calc tw ≤ C_Ω_g * ‖w‖ ^ 2 := htw_hi
          _ = C_Ω_g * (s * s) := by rw [hwn, sq]
          _ ≤ C_Ω_g * (1 * s) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_le_1 hs_pos.le) hC_Ω_g.le
          _ = C_Ω_g * s := by ring
      have hrg_rloc : (1 + C_Ω_g) * r_g ≤ r_loc := by
        have h1 : r_g ≤ r_loc / (1 + C_Ω_g) := (min_le_right _ _).trans (min_le_right _ _)
        have h2 := (le_div_iff₀ (by positivity : 0 < 1 + C_Ω_g)).mp h1
        linarith only [h2]
      nlinarith only [htri, htw_lin, hs_le_rg, hrg_rloc, hC_Ω_g]
    have hqp_dist : ‖q_p - x₀‖ ≤ r_loc :=
      hdist_q (s • e₁) t_p hnorm_p (ht_pos.le.trans htp_ge_t) htp_hi
    have hqm_dist : ‖q_m - x₀‖ ≤ r_loc :=
      hdist_q (-(s • e₁)) t_m hnorm_m (ht_pos.le.trans htm_ge_t) htm_hi
    have hqp_bd : util q_p ≤ (μ / 2) * s ^ 2 + C_3 * s ^ 3 := by
      have h1 : |util q_p - (1 / 2) * ⟪A_op ((q_p - x₀) - ⟪q_p - x₀, ν⟫_ℝ • ν),
          (q_p - x₀) - ⟪q_p - x₀, ν⟫_ℝ • ν⟫_ℝ| ≤
          C_3 * ‖(q_p - x₀) - ⟪q_p - x₀, ν⟫_ℝ • ν‖ ^ 3 := (hexp.2.2 q_p hqp_fr hqp_dist).2.2
      have h2 : ⟪q_p - x₀, ν⟫_ℝ = t_p := by
        have hsub : q_p - x₀ = s • e₁ + t_p • ν := by dsimp only [q_p]; abel
        rw [hsub, inner_add_left, horth_p, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hν_norm]
        ring
      have h3 : (q_p - x₀) - ⟪q_p - x₀, ν⟫_ℝ • ν = s • e₁ := by rw [h2]; dsimp only [q_p]; abel
      rw [h3, hnorm_p, map_smul, real_inner_smul_left, real_inner_smul_right, he₁_val] at h1
      have h4 := (abs_le.mp h1).2
      linarith only [h4]
    have hqm_bd : util q_m ≤ (μ / 2) * s ^ 2 + C_3 * s ^ 3 := by
      have h1 : |util q_m - (1 / 2) * ⟪A_op ((q_m - x₀) - ⟪q_m - x₀, ν⟫_ℝ • ν),
          (q_m - x₀) - ⟪q_m - x₀, ν⟫_ℝ • ν⟫_ℝ| ≤
          C_3 * ‖(q_m - x₀) - ⟪q_m - x₀, ν⟫_ℝ • ν‖ ^ 3 := (hexp.2.2 q_m hqm_fr hqm_dist).2.2
      have h2 : ⟪q_m - x₀, ν⟫_ℝ = t_m := by
        have hsub : q_m - x₀ = -(s • e₁) + t_m • ν := by dsimp only [q_m]; abel
        rw [hsub, inner_add_left, horth_m, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hν_norm]
        ring
      have h3 : (q_m - x₀) - ⟪q_m - x₀, ν⟫_ℝ • ν = -(s • e₁) := by rw [h2]; dsimp only [q_m]; abel
      rw [h3, hnorm_m, map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_smul_left, real_inner_smul_right, he₁_val] at h1
      have h4 := (abs_le.mp h1).2
      linarith only [h4]
    let t_mid : ℝ := (t_p + t_m) / 2
    have ht_mid_ge : t ≤ t_mid := by dsimp only [t_mid]; linarith only [htp_ge_t, htm_ge_t]
    have ht_mid_pos : 0 < t_mid := lt_of_lt_of_le ht_pos ht_mid_ge
    have hmid_eq : (1 / 2 : ℝ) • q_p + (1 / 2 : ℝ) • q_m = x₀ + t_mid • ν := by
      dsimp only [q_p, q_m, t_mid]; module
    have hmid_cl : x₀ + t_mid • ν ∈ closure Ω := by
      rw [← hmid_eq]
      exact hconv.closure (frontier_subset_closure hqp_fr) (frontier_subset_closure hqm_fr)
        (by norm_num) (by norm_num) (by norm_num)
    have hmid_bd : util (x₀ + t_mid • ν) ≤ (μ / 2) * s ^ 2 + C_3 * s ^ 3 := by
      rw [← hmid_eq]
      have h1 := hutil_conv.2 (frontier_subset_closure hqp_fr) (frontier_subset_closure hqm_fr)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h1
      linarith only [h1, hqp_bd, hqm_bd]
    -- Ray convexity from `x₀` to `x₀ + t_mid • ν`.
    let lam_m : ℝ := t / t_mid
    have hlam_pos : 0 < lam_m := div_pos ht_pos ht_mid_pos
    have hlam_le1 : lam_m ≤ 1 := (div_le_one ht_mid_pos).mpr ht_mid_ge
    have hray_eq : x₀ + t • ν = (1 - lam_m) • x₀ + lam_m • (x₀ + t_mid • ν) := by
      have h1 : lam_m * t_mid = t := div_mul_cancel₀ t ht_mid_pos.ne'
      calc x₀ + t • ν = (1 - lam_m + lam_m) • x₀ + (lam_m * t_mid) • ν := by
            rw [sub_add_cancel, one_smul, h1]
        _ = (1 - lam_m) • x₀ + lam_m • (x₀ + t_mid • ν) := by module
    have hray_bd : util (x₀ + t • ν) ≤ (μ / 2) * s ^ 2 + C_3 * s ^ 3 := by
      rw [hray_eq]
      have h1 := hutil_conv.2 (frontier_subset_closure hx₀) hmid_cl (sub_nonneg.mpr hlam_le1)
        hlam_pos.le (sub_add_cancel 1 lam_m)
      rw [smul_eq_mul, smul_eq_mul, hutil_x₀, mul_zero, zero_add] at h1
      have hmid_nn : 0 ≤ util (x₀ + t_mid • ν) := by
        have h0 := hplane.2.2.2.1 (x₀ + t_mid • ν) hmid_cl
        dsimp only [util]; linarith only [h0]
      calc util ((1 - lam_m) • x₀ + lam_m • (x₀ + t_mid • ν)) ≤ lam_m * util (x₀ + t_mid • ν) := h1
        _ ≤ 1 * ((μ / 2) * s ^ 2 + C_3 * s ^ 3) := mul_le_mul hlam_le1 hmid_bd hmid_nn zero_le_one
        _ = (μ / 2) * s ^ 2 + C_3 * s ^ 3 := one_mul _
    have hterm1 : (μ / 2) * s ^ 2 ≤ ((2 / κ_Ω) * (2 / c₁) ^ α_b) * t ^ (1 + α_b) := by
      rw [hs_sq]
      calc (μ / 2) * (t / κ_Ω) ≤ (2 * ε) * (t / κ_Ω) :=
            mul_le_mul_of_nonneg_right (by linarith only [hcase]) (div_nonneg ht_pos.le hκ_pos.le)
        _ = (2 / κ_Ω) * (ε * t) := by ring
        _ = ((2 / κ_Ω) * (2 / c₁) ^ α_b) * t ^ (1 + α_b) := by rw [hε_t]; ring
    have hterm2 : C_3 * s ^ 3 ≤ (C_3 / (κ_Ω * Real.sqrt κ_Ω)) * t ^ (1 + α_b) := by
      have hs3 : s ^ 3 = (t / (κ_Ω * Real.sqrt κ_Ω)) * Real.sqrt t := by
        have h1 : s ^ 3 = s ^ 2 * s := by ring
        rw [h1, hs_sq]; dsimp only [s]; rw [Real.sqrt_div ht_pos.le]; ring
      have hsqrt_le : Real.sqrt t ≤ t ^ α_b := by
        rw [Real.sqrt_eq_rpow]
        have ht_le1 : t ≤ 1 := ht_le.trans (by dsimp only [t_max]; linarith only [hc₁_2])
        have hexp_le : α_b ≤ 1 / 2 := by
          dsimp only [α_b]
          have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          rw [div_le_div_iff₀ (by linarith only [h2n]) (by norm_num)]
          linarith only [h2n]
        exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 hexp_le
      have hcoef_nn : 0 ≤ C_3 / (κ_Ω * Real.sqrt κ_Ω) :=
        div_nonneg hC_3_pos.le (mul_nonneg hκ_pos.le (Real.sqrt_nonneg _))
      calc C_3 * s ^ 3 = (C_3 / (κ_Ω * Real.sqrt κ_Ω)) * (t * Real.sqrt t) := by rw [hs3]; ring
        _ ≤ (C_3 / (κ_Ω * Real.sqrt κ_Ω)) * (t * t ^ α_b) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le ht_pos.le) hcoef_nn
        _ = (C_3 / (κ_Ω * Real.sqrt κ_Ω)) * t ^ (1 + α_b) := by
            rw [Real.rpow_add ht_pos, Real.rpow_one]
    calc util (x₀ + t • ν) ≤ (μ / 2) * s ^ 2 + C_3 * s ^ 3 := hray_bd
      _ ≤ ((2 / κ_Ω) * (2 / c₁) ^ α_b + C_3 / (κ_Ω * Real.sqrt κ_Ω)) * t ^ (1 + α_b) := by
          linarith only [hterm1, hterm2]
      _ ≤ C_ray * t ^ (1 + α_b) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)

/-! ### Step 5: Global pointwise boundary `C^{1, 1/(n+1)}` growth -/

/-- Pointwise `C^{1, 1/(n+1)}` boundary growth on all of `closure Ω` (`n ≥ 2`): shooting a
tangential ray from `y_t = x₀ + t • ν ∈ Ω` through `x ∈ Ω` to `frontier Ω` extends the normal-ray
power bound to all directions near `x₀`, and global Lipschitz control covers the far field. -/
theorem boundary_pointwise_holder_growth {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ D_Ω lam Lam Mφ : ℝ}
    (hn2 : 2 ≤ n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hD_Ω : 0 < D_Ω) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) :
    ∃ M_p C_b : ℝ, 0 < M_p ∧ 0 < C_b ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
        {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {H : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ closure Ω, ‖G x‖ ≤ Mφ ∧ ‖H x‖ ≤ Mφ) →
        (∀ x ∈ closure Ω, ∀ x₀ ∈ closure Ω,
          |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ| ≤ (Mφ / 2) * ‖x - x₀‖ ^ 2) →
        (∀ x ∈ closure Ω, ∀ x₀ ∈ closure Ω,
          |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪H x₀ (x - x₀), x - x₀⟫_ℝ| ≤
            (Mφ / 6) * ‖x - x₀‖ ^ 3) →
        ∀ x₀ ∈ frontier Ω,
          let ν := innerNormal ρ x₀
          let p₀' := G x₀ - ⟪G x₀, ν⟫_ℝ • ν
          let a₀ := sSup {a : ℝ | ∀ x ∈ closure Ω, φ x₀ + ⟪p₀' + a • ν, x - x₀⟫_ℝ ≤ u x}
          let p₀ := p₀' + a₀ • ν
          ‖p₀‖ ≤ M_p ∧
          (∀ w, ⟪w, ν⟫_ℝ = 0 → ⟪p₀, w⟫_ℝ = ⟪G x₀, w⟫_ℝ) ∧
          ∀ x ∈ closure Ω,
            0 ≤ u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ ∧
            u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ ≤ C_b * ‖x - x₀‖ ^ (1 + 1 / (n + 1 : ℝ)) := by
  have hn : 0 < n := by omega
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hgrad_le_fr : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁ := fun x hx ↦
    hgrad_le x (frontier_subset_closure hx)
  obtain ⟨A, _, _, L₀, hA, _, _, hL₀, hgb⟩ :=
    global_barriers_and_gradient_bound hn hopen hbdd hne hconv hW hclW hρ2
      hc hD_Ω hM₁ hLam hMφ hfr hhess hdiam hgrad_le
  obtain ⟨t_max, C_ray, ht_max_pos, ht_max_1, ht_max_rin, ht_max_loc, hC_ray_pos, hray⟩ :=
    normal_ray_power_bound hn2 hopen hbdd hne hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hD_Ω hlam hlamLam hMφ hgrad_ge hgrad_le hderiv_le hdiam
  let κ_Ω : ℝ := c / (2 * M₁)
  have hκ_pos : 0 < κ_Ω := by positivity
  let C_Ω : ℝ := M₂ / m_ρ
  have hC_Ω_pos : 0 < C_Ω := div_pos hM₂ hm_ρ
  let r_in : ℝ := min (δ_W / 2) (m_ρ / (2 * M₂))
  have hr_in_pos : 0 < r_in := by positivity
  let r_loc : ℝ := min 1 (min δ_W (m_ρ / M₂))
  have hr_loc_pos : 0 < r_loc := by positivity
  let A_sup : ℝ := max (Mφ + (Mφ / 2) * κ_Ω⁻¹ + A * M₁) L₀
  have hA_sup : 0 < A_sup := lt_of_lt_of_le hL₀ (le_max_right _ _)
  let M_p : ℝ := Mφ + A_sup
  have hM_p_pos : 0 < M_p := by positivity
  let M_Q : ℝ := Mφ + ((Mφ + A_sup) / m_ρ) * M₂
  let C_3 : ℝ := (Mφ / 6) * (1 + C_Ω) ^ 3 + (1 / 2) * (2 * C_Ω + C_Ω ^ 2) * Mφ +
    ((Mφ + A_sup) / (2 * m_ρ)) * (2 * C_Ω + C_Ω ^ 2) * M₂ +
    ((Mφ + A_sup) / (6 * m_ρ)) * M₃ * (1 + C_Ω) ^ 3
  let C_bd : ℝ := ((1 / 2) * M_Q + C_3) / κ_Ω
  have hC_bd_pos : 0 < C_bd := by positivity
  let α_b : ℝ := 1 / (n + 1 : ℝ)
  have hα_pos : 0 < α_b := by positivity
  let C_near : ℝ := C_ray + Real.sqrt C_Ω * C_bd
  let C_b : ℝ := max C_near ((L₀ + M_p) * t_max ^ (-α_b))
  have hC_b_pos : 0 < C_b := lt_of_lt_of_le (by positivity : 0 < C_near) (le_max_left _ _)
  refine ⟨M_p, C_b, hM_p_pos, hC_b_pos, ?_⟩
  intro u φ G H hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry hGH_bd hφ_tay2 hφ_tay3
    x₀ hx₀ ν p₀' a₀ p₀
  have hgb_u := hgb hu_c hu_cd hu_conv (fun x hx ↦ (hdet x hx).2) hφ_c hφ_cd hφ_b hbdry
  have hplane := exists_maximal_boundary_support_plane hconv hW hclW hρ2 hsign hfr hhess hballW
    hc hδ_W hm_ρ hM₁ hM₂ hMφ hA hgrad_ge hgrad_le_fr
    (fun a ha b hb ↦ (hderiv_le a ha b hb).2.1)
    (fun x hx ↦ (hGH_bd x hx).1) hφ_tay2
    (fun x hx ↦ (hgb_u.1 x hx).1) hgb_u.2.2.2 hbdry hx₀
  have hexp := boundary_cubic_expansion_of_tilted hopen hconv hW hclW hρ3 hsign hfr hhess hballW
    hc hδ_W hm_ρ hM₁ hM₂ hM₃ hMφ hA_sup hgrad_ge hgrad_le_fr hderiv_le
    (fun x hx ↦ (hGH_bd x hx).1) (fun x hx ↦ (hGH_bd x hx).2) hφ_tay3 hbdry hx₀
    hplane.1 hplane.2.2.2.1
  have hray_x₀ := hray hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry hGH_bd hφ_tay2 hφ_tay3 x₀ hx₀
  have hgrad0 : ∇ ρ x₀ ≠ 0 := (hfr x₀ hx₀).2
  have hν_norm : ‖ν‖ = 1 := norm_innerNormal hgrad0
  let util : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - φ x₀ - ⟪p₀, x - x₀⟫_ℝ
  have hutil_nn : ∀ x ∈ closure Ω, 0 ≤ util x := fun x hx ↦ by
    have := hplane.2.2.2.1 x hx; dsimp only [util]; linarith
  have hutil_conv : ConvexOn ℝ (closure Ω) util := by
    have hu_cl_conv : ConvexOn ℝ (closure Ω) u :=
      convexOn_closure_of_convexOn_continuousOn hconv hu_conv hu_c
    refine ⟨hconv.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := hu_cl_conv.2 hx hy ha hb hab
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
  -- Near-field estimate on `Ω ∩ closedBall x₀ t_max`.
  have hnear_Ω : ∀ x ∈ Ω, ‖x - x₀‖ ≤ t_max → util x ≤ C_near * ‖x - x₀‖ ^ (1 + α_b) := by
    intro x hx hdist
    have hx_ne : x ≠ x₀ := fun heq ↦ by
      subst heq; exact hx₀.2 (by rwa [hopen.interior_eq])
    have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
    let t : ℝ := ⟪x - x₀, ν⟫_ℝ
    let x' : EuclideanSpace ℝ (Fin n) := (x - x₀) - t • ν
    have hqc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le_fr
      hx₀ (subset_closure hx)
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) hqc.1
    have ht_le_norm : t ≤ ‖x - x₀‖ := by
      have h1 := abs_real_inner_le_norm (x - x₀) ν
      rw [hν_norm, mul_one] at h1
      exact (le_abs_self t).trans h1
    have ht_le_max : t ≤ t_max := ht_le_norm.trans hdist
    have hyt_mem : x₀ + t • ν ∈ Ω := by
      have hball := domain_inner_ball hW hρ2 hsign hfr hballW hm_ρ hM₂ hgrad_ge
        (fun a ha b hb ↦ (hderiv_le a ha b hb).2.1) hx₀ hr_in_pos (min_le_left _ _)
        (min_le_right _ _)
      refine hball ?_
      rw [mem_ball, dist_eq_norm]
      have ht_lt_rin : t < r_in := by linarith only [ht_le_max, ht_max_rin, hr_in_pos]
      have hsub : x₀ + t • ν - (x₀ + r_in • ν) = (t - r_in) • ν := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, hν_norm, mul_one,
        abs_of_neg (by linarith only [ht_lt_rin])]
      linarith only [ht_pos, ht_lt_rin]
    have hyt_bd : util (x₀ + t • ν) ≤ C_ray * ‖x - x₀‖ ^ (1 + α_b) := by
      have h1 : util (x₀ + t • ν) ≤ C_ray * t ^ (1 + α_b) := by
        have h0 := hray_x₀ t ⟨ht_pos, ht_le_max⟩
        dsimp only [util]; rwa [add_sub_cancel_left]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht_pos.le ht_le_norm (by positivity)) hC_ray_pos.le)
    by_cases hx'0 : x' = 0
    · have hxeq : x = x₀ + t • ν := by
        have : (x - x₀) - t • ν = 0 := hx'0
        rw [sub_eq_zero] at this
        calc x = x₀ + (x - x₀) := by abel
          _ = x₀ + t • ν := by rw [this]
      calc util x = util (x₀ + t • ν) := by rw [hxeq]
        _ ≤ C_ray * ‖x - x₀‖ ^ (1 + α_b) := hyt_bd
        _ ≤ C_near * ‖x - x₀‖ ^ (1 + α_b) := by
            have hle : C_ray ≤ C_near := by
              dsimp only [C_near]
              linarith only [mul_nonneg (Real.sqrt_nonneg C_Ω) hC_bd_pos.le]
            exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _)
    · obtain ⟨s_ex, hs_ex_pos, _, hq_fr⟩ := ma_ray_exit_frontier hopen hbdd hyt_mem hx'0
      let q : EuclideanSpace ℝ (Fin n) := (x₀ + t • ν) + s_ex • x'
      have hs_ex_gt1 : 1 < s_ex := by
        by_contra hle1
        push Not at hle1
        have hq_eq : q = (1 - s_ex) • (x₀ + t • ν) + s_ex • x := by
          have hx_eq : x = (x₀ + t • ν) + x' := by dsimp only [x']; abel
          calc q = (x₀ + t • ν) + s_ex • x' := rfl
            _ = (1 - s_ex) • (x₀ + t • ν) + s_ex • ((x₀ + t • ν) + x') := by module
            _ = (1 - s_ex) • (x₀ + t • ν) + s_ex • x := by rw [← hx_eq]
        have hq_Ω : q ∈ Ω := by
          rw [hq_eq]
          exact hconv hyt_mem hx (sub_nonneg.mpr hle1) hs_ex_pos.le (sub_add_cancel 1 s_ex)
        exact hq_fr.2 (by rwa [hopen.interior_eq])
      let θ : ℝ := 1 / s_ex
      have hθ_pos : 0 < θ := div_pos one_pos hs_ex_pos
      have hθ_lt1 : θ < 1 := (div_lt_one hs_ex_pos).mpr hs_ex_gt1
      have hx_combo : x = (1 - θ) • (x₀ + t • ν) + θ • q := by
        have h1 : θ * s_ex = 1 := div_mul_cancel₀ 1 hs_ex_pos.ne'
        have hx_eq : x = (x₀ + t • ν) + x' := by dsimp only [x']; abel
        calc x = (x₀ + t • ν) + (θ * s_ex) • x' := by rw [h1, one_smul]; exact hx_eq
          _ = (1 - θ) • (x₀ + t • ν) + θ • ((x₀ + t • ν) + s_ex • x') := by module
      have hq_t : ⟪q - x₀, ν⟫_ℝ = t := by
        have hsub : q - x₀ = t • ν + s_ex • x' := by dsimp only [q]; abel
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm,
          real_inner_smul_left, inner_sub_proj_zero_bh hν_norm]
        ring
      have hq_x' : (q - x₀) - ⟪q - x₀, ν⟫_ℝ • ν = s_ex • x' := by
        rw [hq_t]; dsimp only [q]; abel
      have hq_qc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess
        hgrad_le_fr hx₀ (frontier_subset_closure hq_fr)
      have hq_norm_sq : ‖q - x₀‖ ^ 2 ≤ t / κ_Ω := by
        rw [le_div_iff₀ hκ_pos]
        have hqc1 : κ_Ω * ‖q - x₀‖ ^ 2 ≤ ⟪q - x₀, ν⟫_ℝ := hq_qc.1
        rw [hq_t] at hqc1; linarith only [hqc1]
      have hq_dist : ‖q - x₀‖ ≤ r_loc := by
        have hsq : ‖q - x₀‖ ^ 2 ≤ r_loc ^ 2 := by
          calc ‖q - x₀‖ ^ 2 ≤ t / κ_Ω := hq_norm_sq
            _ ≤ t_max / κ_Ω := div_le_div_of_nonneg_right ht_le_max hκ_pos.le
            _ ≤ r_loc ^ 2 := by
                rw [div_le_iff₀' hκ_pos]
                have hnn : 0 ≤ κ_Ω * r_loc ^ 2 := mul_nonneg hκ_pos.le (sq_nonneg _)
                have ht_loc : t_max ≤ κ_Ω * r_loc ^ 2 / 2 := ht_max_loc
                linarith only [ht_loc, hnn]
        nlinarith only [hsq, norm_nonneg (q - x₀), hr_loc_pos]
      let q' : EuclideanSpace ℝ (Fin n) := (q - x₀) - ⟪q - x₀, ν⟫_ℝ • ν
      let A_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        H x₀ + ((⟪G x₀, ν⟫_ℝ - a₀) / ‖∇ ρ x₀‖) • fderiv ℝ (∇ ρ) x₀
      have hq_exp : ⟪q - x₀, ν⟫_ℝ ≤ C_Ω * ‖q'‖ ^ 2 ∧ ‖q - x₀‖ ≤ (1 + C_Ω) * ‖q'‖ ∧
          |util q - (1 / 2) * ⟪A_op q', q'⟫_ℝ| ≤ C_3 * ‖q'‖ ^ 3 := hexp.2.2 q hq_fr hq_dist
      have ht_le_q' : t ≤ C_Ω * (s_ex ^ 2 * ‖x'‖ ^ 2) := by
        have h1 : ⟪q - x₀, ν⟫_ℝ ≤ C_Ω * ‖q'‖ ^ 2 := hq_exp.1
        have hq'_eq : q' = s_ex • x' := hq_x'
        rw [hq_t, hq'_eq, norm_smul, Real.norm_of_nonneg hs_ex_pos.le, mul_pow] at h1
        exact h1
      have hθ_bd : θ ≤ Real.sqrt C_Ω * ‖x'‖ / Real.sqrt t := by
        have hsq : θ ^ 2 ≤ (Real.sqrt C_Ω * ‖x'‖ / Real.sqrt t) ^ 2 := by
          calc θ ^ 2 = 1 / s_ex ^ 2 := by dsimp only [θ]; rw [div_pow, one_pow]
            _ ≤ C_Ω * ‖x'‖ ^ 2 / t := by
                rw [div_le_div_iff₀ (pow_pos hs_ex_pos 2) ht_pos]; nlinarith only [ht_le_q']
            _ = (Real.sqrt C_Ω * ‖x'‖ / Real.sqrt t) ^ 2 := by
                rw [div_pow, mul_pow, Real.sq_sqrt hC_Ω_pos.le, Real.sq_sqrt ht_pos.le]
        nlinarith only [hsq, hθ_pos,
          div_nonneg (mul_nonneg (Real.sqrt_nonneg C_Ω) (norm_nonneg x')) (Real.sqrt_nonneg t)]
      have hq_bd : util q ≤ C_bd * t := by
        have h1 : util q - (1 / 2) * ⟪A_op q', q'⟫_ℝ ≤ C_3 * ‖q'‖ ^ 3 :=
          (abs_le.mp hq_exp.2.2).2
        have hq'_le_1 : ‖q'‖ ≤ 1 :=
          (norm_sub_proj_le_bh hν_norm).trans (hq_dist.trans (min_le_left _ _))
        have hq'_sq : ‖q'‖ ^ 2 ≤ t / κ_Ω := by
          have ha : ‖q'‖ ^ 2 ≤ ‖q - x₀‖ ^ 2 := by
            have hle := norm_sub_proj_le_bh (v := q - x₀) hν_norm
            nlinarith only [hle, norm_nonneg q', norm_nonneg (q - x₀)]
          exact ha.trans hq_norm_sq
        have h2 : ⟪A_op q', q'⟫_ℝ ≤ M_Q * ‖q'‖ ^ 2 := by
          have ha := (le_abs_self _).trans (abs_real_inner_le_norm (A_op q') q')
          have hb := (A_op.le_opNorm q').trans (mul_le_mul_of_nonneg_right hexp.1 (norm_nonneg _))
          have hc := ha.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
          nlinarith only [hc]
        have h3 : ‖q'‖ ^ 3 ≤ ‖q'‖ ^ 2 := by
          calc ‖q'‖ ^ 3 = ‖q'‖ * ‖q'‖ ^ 2 := by ring
            _ ≤ 1 * ‖q'‖ ^ 2 := mul_le_mul_of_nonneg_right hq'_le_1 (sq_nonneg _)
            _ = ‖q'‖ ^ 2 := one_mul _
        have hC_3_pos : 0 ≤ C_3 := by positivity
        calc util q ≤ ((1 / 2) * M_Q + C_3) * ‖q'‖ ^ 2 := by
              nlinarith only [h1, h2, h3, hC_3_pos]
          _ ≤ ((1 / 2) * M_Q + C_3) * (t / κ_Ω) := mul_le_mul_of_nonneg_left hq'_sq (by positivity)
          _ = C_bd * t := by dsimp only [C_bd]; ring
      have hθq_bd : θ * util q ≤ Real.sqrt C_Ω * C_bd * ‖x - x₀‖ ^ (1 + α_b) := by
        have hprod : θ * util q ≤ (Real.sqrt C_Ω * C_bd) * (‖x'‖ * Real.sqrt t) := by
          calc θ * util q ≤ (Real.sqrt C_Ω * ‖x'‖ / Real.sqrt t) * (C_bd * t) :=
                mul_le_mul hθ_bd hq_bd (hutil_nn q (frontier_subset_closure hq_fr)) (by positivity)
            _ = (Real.sqrt C_Ω * C_bd) * (‖x'‖ * (t / Real.sqrt t)) := by ring
            _ = (Real.sqrt C_Ω * C_bd) * (‖x'‖ * Real.sqrt t) := by
                rw [Real.div_sqrt]
        have hx'_le : ‖x'‖ ≤ ‖x - x₀‖ := norm_sub_proj_le_bh hν_norm
        have hsqrt_le : Real.sqrt t ≤ ‖x - x₀‖ ^ α_b := by
          have h1 : Real.sqrt t ≤ ‖x - x₀‖ ^ (1 / 2 : ℝ) :=
            (Real.sqrt_le_sqrt ht_le_norm).trans_eq (Real.sqrt_eq_rpow _)
          have hexp_le : α_b ≤ 1 / 2 := by
            dsimp only [α_b]
            have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            rw [div_le_div_iff₀ (by linarith only [h2n]) (by norm_num)]
            linarith only [h2n]
          exact h1.trans (Real.rpow_le_rpow_of_exponent_ge hnorm_pos (hdist.trans ht_max_1) hexp_le)
        calc θ * util q ≤ (Real.sqrt C_Ω * C_bd) * (‖x'‖ * Real.sqrt t) := hprod
          _ ≤ (Real.sqrt C_Ω * C_bd) * (‖x - x₀‖ * ‖x - x₀‖ ^ α_b) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hx'_le hsqrt_le (Real.sqrt_nonneg t) (norm_nonneg _)) (by positivity)
          _ = Real.sqrt C_Ω * C_bd * ‖x - x₀‖ ^ (1 + α_b) := by
              rw [Real.rpow_add hnorm_pos, Real.rpow_one]
      have hconv_x : util x ≤ util (x₀ + t • ν) + θ * util q := by
        rw [hx_combo]
        have h1 := hutil_conv.2 (subset_closure hyt_mem) (frontier_subset_closure hq_fr)
          (sub_nonneg.mpr hθ_lt1.le) hθ_pos.le (sub_add_cancel 1 θ)
        simp only [smul_eq_mul] at h1
        have h2 : (1 - θ) * util (x₀ + t • ν) ≤ util (x₀ + t • ν) := by
          nlinarith only [hutil_nn (x₀ + t • ν) (subset_closure hyt_mem), hθ_pos]
        linarith only [h1, h2]
      dsimp only [C_near]; linarith only [hconv_x, hyt_bd, hθq_bd]
  -- Assemble the final result on all of `closure Ω`.
  refine ⟨hplane.2.1, hplane.2.2.1, fun x hx ↦ ⟨hutil_nn x hx, ?_⟩⟩
  by_cases hdist : ‖x - x₀‖ < t_max
  · obtain ⟨seq, hseqΩ, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    have hlim_sub : Tendsto (fun k ↦ ‖seq k - x₀‖) atTop (𝓝 ‖x - x₀‖) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).tendsto x |>.comp hlim
    have hev : ∀ᶠ k in atTop, ‖seq k - x₀‖ < t_max :=
      hlim_sub.eventually (Iio_mem_nhds hdist)
    have hutil_cont : ContinuousOn util (closure Ω) :=
      (hu_c.sub continuousOn_const).sub (by fun_prop)
    have hlim_u : Tendsto (fun k ↦ util (seq k)) atTop (𝓝 (util x)) :=
      (hutil_cont x hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall fun k ↦ subset_closure (hseqΩ k)))
    have hlim_rhs : Tendsto (fun k ↦ C_near * ‖seq k - x₀‖ ^ (1 + α_b)) atTop
        (𝓝 (C_near * ‖x - x₀‖ ^ (1 + α_b))) :=
      tendsto_const_nhds.mul
        ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 + α_b)).tendsto _ |>.comp
          hlim_sub)
    have hle_near : util x ≤ C_near * ‖x - x₀‖ ^ (1 + α_b) :=
      le_of_tendsto_of_tendsto hlim_u hlim_rhs
        (hev.mono fun k hk ↦ hnear_Ω (seq k) (hseqΩ k) hk.le)
    exact hle_near.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · push Not at hdist
    have hnorm_pos : 0 < ‖x - x₀‖ := lt_of_lt_of_le ht_max_pos hdist
    have hlip_x : util x ≤ (L₀ + M_p) * ‖x - x₀‖ := by
      have h1 := (abs_le.mp (hgb_u.2.2.2 x hx x₀ (frontier_subset_closure hx₀))).2
      rw [hbdry hx₀] at h1
      have h2 := (abs_le.mp (abs_real_inner_le_norm p₀ (x - x₀))).1
      have h3 : ‖p₀‖ * ‖x - x₀‖ ≤ M_p * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right hplane.2.1 (norm_nonneg _)
      dsimp only [util]; linarith
    have hpow_ge : 1 ≤ (‖x - x₀‖ / t_max) ^ α_b :=
      Real.one_le_rpow ((one_le_div ht_max_pos).mpr hdist) hα_pos.le
    have hfar : (L₀ + M_p) * ‖x - x₀‖ ≤ ((L₀ + M_p) * t_max ^ (-α_b)) * ‖x - x₀‖ ^ (1 + α_b) := by
      have h1 : ‖x - x₀‖ ≤ t_max ^ (-α_b) * ‖x - x₀‖ ^ (1 + α_b) := by
        calc ‖x - x₀‖ = ‖x - x₀‖ * 1 := (mul_one _).symm
          _ ≤ ‖x - x₀‖ * (‖x - x₀‖ / t_max) ^ α_b :=
              mul_le_mul_of_nonneg_left hpow_ge hnorm_pos.le
          _ = ‖x - x₀‖ * (‖x - x₀‖ ^ α_b / t_max ^ α_b) := by
              rw [Real.div_rpow hnorm_pos.le ht_max_pos.le]
          _ = t_max ^ (-α_b) * (‖x - x₀‖ * ‖x - x₀‖ ^ α_b) := by
              rw [Real.rpow_neg ht_max_pos.le]; ring
          _ = t_max ^ (-α_b) * ‖x - x₀‖ ^ (1 + α_b) := by
              rw [Real.rpow_add hnorm_pos, Real.rpow_one]
      calc (L₀ + M_p) * ‖x - x₀‖ ≤ (L₀ + M_p) * (t_max ^ (-α_b) * ‖x - x₀‖ ^ (1 + α_b)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((L₀ + M_p) * t_max ^ (-α_b)) * ‖x - x₀‖ ^ (1 + α_b) := by ring
    exact (hlip_x.trans hfar).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))

/-! ### Step 6: Boundary `C^{1, 1/(n+1)}` gradient and slope Hölder estimates -/

/-- Master boundary `C^{1, 1/(n+1)}` regularity package (`n ≥ 2`): for every convex `C²(Ω) ∩
C(closure Ω)` solution of `lam ≤ det D²u ≤ Lam` with `C³` boundary datum `φ`, there exist boundary
Taylor gradient `G` and canonical maximal boundary support slopes `p` on `frontier Ω` satisfying
uniform norm bounds, tangential agreement `⟪p x₀, w⟫ = ⟪G x₀, w⟫`, pointwise `C^{1, 1/(n+1)}`
separation growth on `closure Ω`, interior-to-boundary gradient Hölder bounds, and
boundary-to-boundary slope Hölder bounds. -/
theorem boundary_c1alpha_estimates {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ D_Ω lam Lam Mφ : ℝ}
    (hn2 : 2 ≤ n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hD_Ω : 0 < D_Ω) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) :
    ∃ M_p C_b C_g1 C_g2 : ℝ, 0 < M_p ∧ 0 < C_b ∧ 0 < C_g1 ∧ 0 < C_g2 ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ∃ (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
          (∀ x ∈ Ω, G x = ∇ φ x) ∧
          (∀ x ∈ closure Ω, ‖G x‖ ≤ Mφ) ∧
          (∀ x ∈ closure Ω, ∀ x₀ ∈ closure Ω,
            |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ| ≤ (Mφ / 2) * ‖x - x₀‖ ^ 2) ∧
          (∀ x₀ ∈ frontier Ω, ‖p x₀‖ ≤ M_p ∧
            (∀ w, ⟪w, innerNormal ρ x₀⟫_ℝ = 0 → ⟪p x₀, w⟫_ℝ = ⟪G x₀, w⟫_ℝ) ∧
            ∀ x ∈ closure Ω,
              0 ≤ u x - φ x₀ - ⟪p x₀, x - x₀⟫_ℝ ∧
              u x - φ x₀ - ⟪p x₀, x - x₀⟫_ℝ ≤ C_b * ‖x - x₀‖ ^ (1 + 1 / (n + 1 : ℝ))) ∧
          (∀ y ∈ Ω, ∀ x₀ ∈ frontier Ω, ball y ‖y - x₀‖ ⊆ Ω →
            ‖∇ u y - p x₀‖ ≤ C_g1 * ‖y - x₀‖ ^ (1 / (n + 1 : ℝ))) ∧
          (∀ x₁ ∈ frontier Ω, ∀ x₂ ∈ frontier Ω,
            ‖p x₁ - p x₂‖ ≤ C_g2 * ‖x₁ - x₂‖ ^ (1 / (n + 1 : ℝ))) := by
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  obtain ⟨M_p, C_b, hM_p_pos, hC_b_pos, hgrowth⟩ :=
    boundary_pointwise_holder_growth hn2 hopen hbdd hne hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hD_Ω hlam hlamLam hMφ hgrad_ge hgrad_le hderiv_le hdiam
  let α_b : ℝ := 1 / (n + 1 : ℝ)
  let r_in : ℝ := min (δ_W / 2) (m_ρ / (2 * M₂))
  have hr_in_pos : 0 < r_in := by positivity
  let C_g1 : ℝ := 2 * (3 / 2 : ℝ) ^ (1 + α_b) * C_b
  let C_g2 : ℝ := max (C_b * ((3 / 2 : ℝ) ^ (1 + α_b) + (5 / 2 : ℝ) ^ (1 + α_b)))
    (2 * M_p / (r_in / 2) ^ α_b)
  have hC_g1_pos : 0 < C_g1 := by positivity
  have hC_g2_pos : 0 < C_g2 :=
    lt_of_lt_of_le (by positivity : 0 < C_b * ((3 / 2 : ℝ) ^ (1 + α_b) + (5 / 2 : ℝ) ^ (1 + α_b)))
      (le_max_left _ _)
  refine ⟨M_p, C_b, C_g1, C_g2, hM_p_pos, hC_b_pos, hC_g1_pos, hC_g2_pos,
    fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  obtain ⟨_, G, H, hGH_Ω, hGH_bd, _, hφ_tay2, hφ_tay3⟩ :=
    exists_boundary_taylor_data_of_contDiffOn_three hopen hne hconv hMφ hφ_c hφ_cd hφ_b
  let p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x₀ ↦
    let ν := innerNormal ρ x₀
    let p₀' := G x₀ - ⟪G x₀, ν⟫_ℝ • ν
    let a₀ := sSup {a : ℝ | ∀ x ∈ closure Ω, φ x₀ + ⟪p₀' + a • ν, x - x₀⟫_ℝ ≤ u x}
    p₀' + a₀ • ν
  have hp_props := hgrowth hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry hGH_bd hφ_tay2 hφ_tay3
  refine ⟨G, p, fun x hx ↦ (hGH_Ω x hx).1, fun x hx ↦ (hGH_bd x hx).1, hφ_tay2,
    fun x₀ hx₀ ↦ hp_props x₀ hx₀, ?_, ?_⟩
  · -- Interior-to-boundary gradient Hölder estimate.
    intro y hy x₀ hx₀ hball
    have hy_ne : y ≠ x₀ := fun heq ↦ by
      subst heq; exact hx₀.2 (by rwa [hopen.interior_eq])
    let d : ℝ := ‖y - x₀‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
    let v : EuclideanSpace ℝ (Fin n) := ∇ u y - p x₀
    by_cases hv0 : v = 0
    · rw [show ∇ u y - p x₀ = 0 from hv0, norm_zero]; positivity
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let z : EuclideanSpace ℝ (Fin n) := y + (d / 2) • (‖v‖⁻¹ • v)
    have hz_dist_y : ‖z - y‖ = d / 2 := by
      have hsub : z - y = (d / 2) • (‖v‖⁻¹ • v) := add_sub_cancel_left y _
      rw [hsub, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne', mul_one]
    have hz_mem : z ∈ Ω := hball (by rw [mem_ball, dist_eq_norm, hz_dist_y]; linarith)
    have hz_dist_x₀ : ‖z - x₀‖ ≤ (3 / 2) * d := by
      have hsplit : z - x₀ = (z - y) + (y - x₀) := by abel
      calc ‖z - x₀‖ = ‖(z - y) + (y - x₀)‖ := by rw [hsplit]
        _ ≤ ‖z - y‖ + ‖y - x₀‖ := norm_add_le _ _
        _ = (3 / 2) * d := by rw [hz_dist_y]; dsimp only [d]; ring
    have hgrad_le := le_of_convexOn_continuousOn_gradient hu_conv hu_c hy
      ((hu_cd.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num))
      (subset_closure hz_mem)
    have hp_x₀ := hp_props x₀ hx₀
    have hy_supp := (hp_x₀.2.2 y (subset_closure hy)).1
    have hz_ub := (hp_x₀.2.2 z (subset_closure hz_mem)).2
    have hinner : ⟪v, z - y⟫_ℝ = (d / 2) * ‖v‖ := by
      have hsub : z - y = (d / 2) • (‖v‖⁻¹ • v) := add_sub_cancel_left y _
      rw [hsub, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hkey : (d / 2) * ‖v‖ ≤ C_b * ((3 / 2) * d) ^ (1 + α_b) := by
      have h1 : ⟪v, z - y⟫_ℝ ≤ (u z - φ x₀ - ⟪p x₀, z - x₀⟫_ℝ) -
          (u y - φ x₀ - ⟪p x₀, y - x₀⟫_ℝ) := by
        have hsplit : ⟪p x₀, z - x₀⟫_ℝ - ⟪p x₀, y - x₀⟫_ℝ = ⟪p x₀, z - y⟫_ℝ := by
          rw [← inner_sub_right]; congr 1; abel
        have h2 : ⟪v, z - y⟫_ℝ = ⟪∇ u y, z - y⟫_ℝ - ⟪p x₀, z - y⟫_ℝ := inner_sub_left _ _ _
        linarith
      have h2 : C_b * ‖z - x₀‖ ^ (1 + α_b) ≤ C_b * ((3 / 2) * d) ^ (1 + α_b) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz_dist_x₀ (by positivity))
          hC_b_pos.le
      linarith
    have hpow : ((3 / 2) * d) ^ (1 + α_b) = (3 / 2 : ℝ) ^ (1 + α_b) * (d * d ^ α_b) := by
      rw [Real.mul_rpow (by norm_num) hd_pos.le, Real.rpow_add hd_pos, Real.rpow_one]
    rw [hpow] at hkey
    have hmul : (d / 2) * ‖v‖ ≤ (d / 2) * (C_g1 * d ^ α_b) := by
      calc (d / 2) * ‖v‖ ≤ C_b * ((3 / 2 : ℝ) ^ (1 + α_b) * (d * d ^ α_b)) := hkey
        _ = (d / 2) * (C_g1 * d ^ α_b) := by dsimp only [C_g1]; ring
    exact le_of_mul_le_mul_left hmul (by positivity)
  · -- Boundary-to-boundary slope Hölder estimate.
    intro x₁ hx₁ x₂ hx₂
    let s : ℝ := ‖x₁ - x₂‖
    by_cases hs0 : s = 0
    · have heq : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp hs0)
      subst heq; simp only [sub_self, norm_zero]; positivity
    have hs_pos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
    by_cases hs_ge : r_in / 2 ≤ s
    · have hnorm : ‖p x₁ - p x₂‖ ≤ 2 * M_p := by
        calc ‖p x₁ - p x₂‖ ≤ ‖p x₁‖ + ‖p x₂‖ := norm_sub_le _ _
          _ ≤ M_p + M_p := add_le_add (hp_props x₁ hx₁).1 (hp_props x₂ hx₂).1
          _ = 2 * M_p := by ring
      have hrpow : (r_in / 2) ^ α_b ≤ s ^ α_b :=
        Real.rpow_le_rpow (by positivity) hs_ge (by positivity)
      calc ‖p x₁ - p x₂‖ ≤ 2 * M_p := hnorm
        _ = (2 * M_p / (r_in / 2) ^ α_b) * (r_in / 2) ^ α_b := by
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) α_b).ne']
        _ ≤ (2 * M_p / (r_in / 2) ^ α_b) * s ^ α_b :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ C_g2 * s ^ α_b :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs_pos.le _)
    · push Not at hs_ge
      let v : EuclideanSpace ℝ (Fin n) := p x₁ - p x₂
      by_cases hv0 : v = 0
      · rw [show p x₁ - p x₂ = 0 from hv0, norm_zero]; positivity
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let ν₁ := innerNormal ρ x₁
      have hν₁_norm : ‖ν₁‖ = 1 := norm_innerNormal (hfr x₁ hx₁).2
      let y : EuclideanSpace ℝ (Fin n) := x₁ + s • ν₁
      have hball : ball y s ⊆ Ω :=
        domain_inner_ball hW hρ2 hsign hfr hballW hm_ρ hM₂ hgrad_ge
          (fun a ha b hb ↦ (hderiv_le a ha b hb).2.1) hx₁ hs_pos
          (by linarith [min_le_left (δ_W / 2) (m_ρ / (2 * M₂))])
          (by linarith [min_le_right (δ_W / 2) (m_ρ / (2 * M₂))])
      let z₁ : EuclideanSpace ℝ (Fin n) := y - (s / 2) • (‖v‖⁻¹ • v)
      let z₂ : EuclideanSpace ℝ (Fin n) := y + (s / 2) • (‖v‖⁻¹ • v)
      have hz_rad : ‖(s / 2) • (‖v‖⁻¹ • v)‖ = s / 2 := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne', mul_one]
      have hz₁_mem : z₁ ∈ Ω := hball (by
        rw [mem_ball, dist_eq_norm, show z₁ - y = -((s / 2) • (‖v‖⁻¹ • v)) by dsimp only [z₁]; abel,
          norm_neg, hz_rad]
        linarith)
      have hz₂_mem : z₂ ∈ Ω := hball (by
        rw [mem_ball, dist_eq_norm, show z₂ - y = (s / 2) • (‖v‖⁻¹ • v) by dsimp only [z₂]; abel,
          hz_rad]
        linarith)
      have hy_dist : ‖y - x₁‖ = s := by
        rw [show y - x₁ = s • ν₁ by dsimp only [y]; abel, norm_smul,
          Real.norm_of_nonneg hs_pos.le, hν₁_norm, mul_one]
      have hz₁_x₁ : ‖z₁ - x₁‖ ≤ (3 / 2) * s := by
        have h1 : z₁ - x₁ = (z₁ - y) + (y - x₁) := by abel
        calc ‖z₁ - x₁‖ ≤ ‖z₁ - y‖ + ‖y - x₁‖ := by rw [h1]; exact norm_add_le _ _
          _ = s / 2 + s := by
              rw [show z₁ - y = -((s / 2) • (‖v‖⁻¹ • v)) by dsimp only [z₁]; abel,
                norm_neg, hz_rad, hy_dist]
          _ = (3 / 2) * s := by ring
      have hz₂_x₂ : ‖z₂ - x₂‖ ≤ (5 / 2) * s := by
        have h1 : z₂ - x₂ = (z₂ - y) + ((y - x₁) + (x₁ - x₂)) := by abel
        calc ‖z₂ - x₂‖ ≤ ‖z₂ - y‖ + ‖(y - x₁) + (x₁ - x₂)‖ := by rw [h1]; exact norm_add_le _ _
          _ ≤ ‖z₂ - y‖ + (‖y - x₁‖ + ‖x₁ - x₂‖) := by linarith [norm_add_le (y - x₁) (x₁ - x₂)]
          _ = s / 2 + (s + s) := by
              rw [show z₂ - y = (s / 2) • (‖v‖⁻¹ • v) by dsimp only [z₂]; abel,
                hz_rad, hy_dist]
          _ = (5 / 2) * s := by ring
      have hdiff_z : z₂ - z₁ = s • (‖v‖⁻¹ • v) := by dsimp only [z₁, z₂]; module
      have hinner : ⟪v, z₂ - z₁⟫_ℝ = s * ‖v‖ := by
        rw [hdiff_z, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - φ x₁ - ⟪p x₁, x - x₁⟫_ℝ
      let u₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - φ x₂ - ⟪p x₂, x - x₂⟫_ℝ
      have h4term : s * ‖v‖ = (u₁ z₁ - u₁ z₂) + (u₂ z₂ - u₂ z₁) := by
        rw [← hinner]
        have h1 : ⟪p x₁, z₂ - x₁⟫_ℝ - ⟪p x₁, z₁ - x₁⟫_ℝ = ⟪p x₁, z₂ - z₁⟫_ℝ := by
          rw [← inner_sub_right]; congr 1; abel
        have h2 : ⟪p x₂, z₁ - x₂⟫_ℝ - ⟪p x₂, z₂ - x₂⟫_ℝ = -⟪p x₂, z₂ - z₁⟫_ℝ := by
          rw [← inner_sub_right, ← inner_neg_right]; congr 1; abel
        have h3 : ⟪v, z₂ - z₁⟫_ℝ = ⟪p x₁, z₂ - z₁⟫_ℝ - ⟪p x₂, z₂ - z₁⟫_ℝ := inner_sub_left _ _ _
        dsimp only [u₁, u₂]; linarith
      have hu₁_z₁ := (hp_props x₁ hx₁).2.2 z₁ (subset_closure hz₁_mem)
      have hu₁_z₂ := (hp_props x₁ hx₁).2.2 z₂ (subset_closure hz₂_mem)
      have hu₂_z₁ := (hp_props x₂ hx₂).2.2 z₁ (subset_closure hz₁_mem)
      have hu₂_z₂ := (hp_props x₂ hx₂).2.2 z₂ (subset_closure hz₂_mem)
      have hle1 : u₁ z₁ ≤ C_b * ((3 / 2 : ℝ) * s) ^ (1 + α_b) :=
        hu₁_z₁.2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hz₁_x₁ (by positivity)) hC_b_pos.le)
      have hle2 : u₂ z₂ ≤ C_b * ((5 / 2 : ℝ) * s) ^ (1 + α_b) :=
        hu₂_z₂.2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hz₂_x₂ (by positivity)) hC_b_pos.le)
      have hsum_le : s * ‖v‖ ≤
          s * (C_b * ((3 / 2 : ℝ) ^ (1 + α_b) + (5 / 2 : ℝ) ^ (1 + α_b)) * s ^ α_b) := by
        have hp1 : ((3 / 2 : ℝ) * s) ^ (1 + α_b) = (3 / 2 : ℝ) ^ (1 + α_b) * (s * s ^ α_b) := by
          rw [Real.mul_rpow (by norm_num) hs_pos.le, Real.rpow_add hs_pos, Real.rpow_one]
        have hp2 : ((5 / 2 : ℝ) * s) ^ (1 + α_b) = (5 / 2 : ℝ) ^ (1 + α_b) * (s * s ^ α_b) := by
          rw [Real.mul_rpow (by norm_num) hs_pos.le, Real.rpow_add hs_pos, Real.rpow_one]
        rw [hp1] at hle1; rw [hp2] at hle2
        have hnn1 : 0 ≤ u₁ z₂ := hu₁_z₂.1
        have hnn2 : 0 ≤ u₂ z₁ := hu₂_z₁.1
        linarith
      have hdiv := le_of_mul_le_mul_left hsum_le hs_pos
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs_pos.le _))

end TauCeti.PDE

end
