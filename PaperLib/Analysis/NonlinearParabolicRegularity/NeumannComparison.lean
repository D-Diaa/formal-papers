/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Classical Parabolic Neumann Comparison Principles for Quasilinear Reaction-Diffusion Equations

Under standard Lean axioms, classical maximum, minimum, barrier, and comparison principles on
smooth bounded domains `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) with homogeneous or one-sided
Neumann boundary conditions on compact time intervals `[t₀, T]`:

1. **Variable-diffusivity parabolic Neumann maximum and minimum principles**
   (`PaperLib.parabolic_neumann_max_principle_nonpos`,
   `PaperLib.parabolic_neumann_min_principle_nonneg`): using the global smooth defining function
   `ρ` from `TauCeti.PDE.exists_globalSmoothDefiningFunction`, a perturbation
   `e^{-λ (t - t₀)} w(x, t) - ε (M (t - t₀) + (R - ρ(x)))` rules out positive interior and
   boundary maxima for `∂_t w - α Δ w ≤ L w` with bounded diffusivity `0 ≤ α ≤ A` and
   nonnegative inward normal derivative `0 ≤ ⟪∇ w, ν⟫` on `{w > 0}`.
2. **Active-locus constant upper and lower barriers for quasilinear capacity equations**
   (`PaperLib.parabolic_neumann_constant_upper_bound`,
   `PaperLib.parabolic_neumann_constant_lower_bound`): uniform a priori bounds `u ≤ M` when
   `κ(u) ∂_t u ≤ D Δ u` on `{u > M}` and `m ≤ u` when `D Δ u ≤ κ(u) ∂_t u` on `{u < m}` under a
   positive lower bound on the state-dependent capacity `κ`.
3. **Quasilinear Neumann comparison and uniqueness** (`PaperLib.parabolic_neumann_comparison_le`,
   `PaperLib.parabolic_neumann_quasilinear_comparison_Icc`,
   `PaperLib.parabolic_neumann_quasilinear_comparison`,
   `PaperLib.parabolic_neumann_quasilinear_unique`): rewriting `κ(u) ∂_t u ≤ D Δ u + g(x, t, u)`
   and `κ(v) ∂_t v ≥ D Δ v + g(x, t, v)` in non-divergence form absorbs the diffusivity difference
   `D (κ(u)⁻¹ - κ(v)⁻¹) Δ v` into a linear growth term whenever `Δ v` is bounded and
   `κ⁻¹`, `g / κ` are (one-sided) Lipschitz on the solution range, with interval-localized
   Lipschitz and global locally Lipschitz comparison and uniqueness corollaries for autonomous
   reactions `g : ℝ → ℝ`.
4. **Sharpness counterexample**
   (`PaperLib.parabolic_neumann_max_principle_without_bc_counterexample`): the quadratic heat
   solution `‖x‖² + 4 t - 1` on the 2D unit disk demonstrating that the Neumann boundary condition
   cannot be dropped.

## Main declarations

* `PaperLib.parabolic_neumann_max_principle_nonpos`: active-locus variable-diffusivity
  parabolic Neumann maximum principle on `closure Ω × [t₀, T]`.
* `PaperLib.parabolic_neumann_min_principle_nonneg`: dual variable-diffusivity parabolic
  Neumann minimum principle on `closure Ω × [t₀, T]`.
* `PaperLib.parabolic_neumann_constant_upper_bound`: active-locus constant upper barrier for
  `κ(u) ∂_t u ≤ D Δ u` on `{u > M}`.
* `PaperLib.parabolic_neumann_constant_lower_bound`: active-locus constant lower barrier for
  `D Δ u ≤ κ(u) ∂_t u` on `{u < m}`.
* `PaperLib.parabolic_neumann_comparison_le`: general quasilinear parabolic Neumann comparison
  for `κ(u) ∂_t u ≤ D Δ u + g(x, t, u)` versus `κ(v) ∂_t v ≥ D Δ v + g(x, t, v)`.
* `PaperLib.parabolic_neumann_quasilinear_comparison_Icc`: interval-localized Lipschitz comparison
  on a prescribed closed value interval `[m, M]` for `κ(u) ∂_t u ≤ D Δ u + g(u)` versus
  `D Δ v + g(v) ≤ κ(v) ∂_t v`.
* `PaperLib.parabolic_neumann_quasilinear_comparison`: global locally Lipschitz positive-capacity
  comparison for `κ(u) ∂_t u ≤ D Δ u + g(u)` versus `D Δ v + g(v) ≤ κ(v) ∂_t v` under one-sided
  Neumann boundary conditions.
* `PaperLib.parabolic_neumann_quasilinear_unique`: classical uniqueness corollary for the
  quasilinear parabolic Neumann initial-boundary value problem with locally Lipschitz capacity and
  reaction.
* `PaperLib.parabolic_neumann_max_principle_without_bc_counterexample`: 2D unit-disk sharpness
  counterexample showing failure of the maximum principle when the Neumann BC is dropped.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  doi:10.1142/3302.
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural′ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs 23, AMS, 1968,
  doi:10.1090/mmono/023.
* P. C. Fife and J. B. McLeod, *The approach of solutions of nonlinear diffusion equations to
  travelling front solutions*, Arch. Rational Mech. Anal. 65 (1977), 335–361,
  doi:10.1007/bf00250432.
* W.-M. Ni, P. E. Sacks, and J. Tavantzis, *On the asymptotic behavior of solutions of certain
  quasilinear parabolic equations*, J. Differential Equations 54 (1984), 97–120,
  doi:10.1016/0022-0396(84)90145-1.
* G. M. Lieberman, *Mixed boundary value problems for elliptic and parabolic differential
  equations of second order*, J. Math. Anal. Appl. 113 (1986), 422–440,
  doi:10.1016/0022-247x(86)90314-8.
-/

public section

noncomputable section

namespace PaperLib

open Filter Metric Set TauCeti.PDE Topology
open scoped ContDiff InnerProductSpace NNReal

/-! ### Private Calculus and Geometry Helpers -/

section Helpers

variable {n : ℕ}

private lemma mem_closure_cases {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) : x ∈ Ω ∨ x ∈ frontier Ω := by
  by_cases hxΩ : x ∈ Ω
  · exact Or.inl hxΩ
  · exact Or.inr ⟨hx, by rwa [hΩ.interior_eq]⟩

private lemma deriv_nonneg_of_left_max {g : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hg : DifferentiableAt ℝ g t) (hmax : ∀ s ∈ Icc a t, g s ≤ g t) :
    0 ≤ deriv g t := by
  have hloc : IsLocalMaxOn g (Iic t) t :=
    Filter.mem_of_superset (Icc_mem_nhdsLE hat) fun s hs ↦ hmax s hs
  exact hloc.hasDerivWithinAt_Iic_nonneg hg.hasDerivAt.hasDerivWithinAt

private lemma hasDerivAt_comp_ray {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ν : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • ν)) (inner ℝ (gradient f x) ν) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • ν) ν 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
  have hf_at : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f x))
      (x + (0 : ℝ) • ν) := by
    rw [zero_smul, add_zero]
    exact hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hf_at.comp_hasDerivAt 0 hline

private lemma inner_gradient_nonpos_of_ray_max {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ν : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hray : ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, f (x + s • ν) ≤ f x) :
    inner ℝ (gradient f x) ν ≤ 0 := by
  obtain ⟨δ, hδ, hle⟩ := hray
  have hloc : IsLocalMaxOn (fun s : ℝ ↦ f (x + s • ν)) (Ici 0) 0 := by
    filter_upwards [Icc_mem_nhdsGE (half_pos hδ)] with s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · exact le_rfl
    · have hs_lt : s < δ := lt_of_le_of_lt hs.2 (half_lt_self hδ)
      simpa only [zero_smul, add_zero] using hle s ⟨hs_pos, hs_lt⟩
  exact hloc.hasDerivWithinAt_Ici_nonpos (hasDerivAt_comp_ray hf).hasDerivWithinAt

private lemma laplacian_linear_comb {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (c₁ c₂ c₃ : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian (fun y ↦ c₁ * f y + c₂ * g y + c₃) x =
      c₁ * Laplacian.laplacian f x + c₂ * Laplacian.laplacian g x := by
  have hc1 : ContDiffAt ℝ 2 (c₁ • f) x := hf.const_smul c₁
  have hc2 : ContDiffAt ℝ 2 (c₂ • g) x := hg.const_smul c₂
  have hrew : (fun y ↦ c₁ * f y + c₂ * g y + c₃) =
      (fun y ↦ (c₁ • f) y + (c₂ • g) y) + fun _ ↦ c₃ := by
    funext y; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hrew12 : (fun y ↦ (c₁ • f) y + (c₂ • g) y) = (c₁ • f) + (c₂ • g) := rfl
  rw [hrew, (hc1.add hc2).laplacian_add contDiffAt_const, InnerProductSpace.laplacian_const,
    Pi.zero_apply, add_zero, hrew12, hc1.laplacian_add hc2,
    InnerProductSpace.laplacian_smul c₁ hf, InnerProductSpace.laplacian_smul c₂ hg]
  simp only [smul_eq_mul]

private lemma laplacian_sub_const {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (c : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian (fun y ↦ f y - c) x = Laplacian.laplacian f x := by
  have hrew : (fun y ↦ f y - c) = f - fun _ ↦ c := rfl
  rw [hrew, hf.laplacian_sub contDiffAt_const, InnerProductSpace.laplacian_const,
    Pi.zero_apply, sub_zero]

private lemma gradient_sub_const {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ f y - c) x = gradient f x := by
  have hrew : (fun y ↦ f y - c) = f - fun _ ↦ c := rfl
  rw [hrew, TauCeti.gradient_sub hf (differentiableAt_const c)]
  simp [gradient]

private lemma max_perturbation_interior_false
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_c2 : ContDiff ℝ 2 ρ)
    {t₀ T L M R ε α_val : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin n)} {t₁ : ℝ}
    (hε : 0 < ε) (hα_nn : 0 ≤ α_val) (hM_dom : 0 < M + α_val * Laplacian.laplacian ρ x₁)
    (hx₁Ω : x₁ ∈ Ω) (ht₁_gt : t₀ < t₁) (ht₁ : t₁ ∈ Icc t₀ T)
    (hw₁_pos : 0 < w x₁ t₁)
    (hw_diff_t : DifferentiableAt ℝ (w x₁) t₁)
    (hw_cd_x : ContDiffAt ℝ 2 (fun y ↦ w y t₁) x₁)
    (hw_pde : deriv (w x₁) t₁ - α_val * Laplacian.laplacian (fun y ↦ w y t₁) x₁ ≤
      L * w x₁ t₁)
    (hmax : IsMaxOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.exp (-(L + 1) * (p.2 - t₀)) * w p.1 p.2 - ε * (M * (p.2 - t₀) + (R - ρ p.1)))
      (closure Ω ×ˢ Icc t₀ T) (x₁, t₁)) : False := by
  set lam : ℝ := L + 1
  let φ : ℝ → ℝ := fun s ↦
    Real.exp (-lam * (s - t₀)) * w x₁ s - ε * (M * (s - t₀) + (R - ρ x₁))
  have hφ_deriv : HasDerivAt φ
      (Real.exp (-lam * (t₁ - t₀)) * (deriv (w x₁) t₁ - lam * w x₁ t₁) - ε * M)
      t₁ := by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * (s - t₀)))
        (Real.exp (-lam * (t₁ - t₀)) * (-lam)) t₁ := by
      have hin : HasDerivAt (fun s : ℝ ↦ -lam * (s - t₀)) (-lam) t₁ := by
        simpa using ((hasDerivAt_id t₁).sub_const t₀).const_mul (-lam)
      exact hin.exp
    have hp : HasDerivAt (fun s : ℝ ↦ ε * (M * (s - t₀) + (R - ρ x₁))) (ε * M) t₁ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ M * (s - t₀)) M t₁ := by
        simpa using ((hasDerivAt_id t₁).sub_const t₀).const_mul M
      simpa using (h1.add_const (R - ρ x₁)).const_mul ε
    exact ((he.mul hw_diff_t.hasDerivAt).sub hp).congr_deriv (by ring)
  have hdt_nn : 0 ≤ Real.exp (-lam * (t₁ - t₀)) *
      (deriv (w x₁) t₁ - lam * w x₁ t₁) - ε * M := by
    rw [← hφ_deriv.deriv]
    exact deriv_nonneg_of_left_max ht₁_gt hφ_deriv.differentiableAt fun s hs ↦
      hmax (a := (x₁, s)) ⟨subset_closure hx₁Ω, hs.1, hs.2.trans ht₁.2⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    Real.exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (M * (t₁ - t₀) + (R - ρ y))
  have hg_eq : g = fun y ↦ Real.exp (-lam * (t₁ - t₀)) * w y t₁ + ε * ρ y +
      (-ε * (M * (t₁ - t₀) + R)) := by
    funext y; dsimp only [g]; ring
  have hg_loc : IsLocalMax g x₁ := by
    filter_upwards [hΩ_open.mem_nhds hx₁Ω] with y hy
    exact hmax (a := (y, t₁)) ⟨subset_closure hy, ht₁⟩
  have hg_cd : ContDiffAt ℝ 2 g x₁ := by
    rw [hg_eq]
    exact ((contDiffAt_const.mul hw_cd_x).add
      (contDiffAt_const.mul hρ_c2.contDiffAt)).add contDiffAt_const
  have hlap_np : Laplacian.laplacian g x₁ ≤ 0 :=
    TauCeti.laplacian_nonpos_of_isLocalMax hg_cd hg_loc
  rw [hg_eq, laplacian_linear_comb _ _ _ hw_cd_x hρ_c2.contDiffAt] at hlap_np
  have hα_lap : α_val * (Real.exp (-lam * (t₁ - t₀)) *
      Laplacian.laplacian (fun y ↦ w y t₁) x₁ + ε * Laplacian.laplacian ρ x₁) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hα_nn hlap_np
  have hlhs_neg : Real.exp (-lam * (t₁ - t₀)) *
      (deriv (w x₁) t₁ - α_val * Laplacian.laplacian (fun y ↦ w y t₁) x₁ -
        lam * w x₁ t₁) < 0 := by
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
    dsimp only [lam]
    linarith
  nlinarith

private lemma max_perturbation_boundary_false
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {t₀ T lam M R ε : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin n)} {t₁ : ℝ}
    (hε : 0 < ε) (hρ_diff : DifferentiableAt ℝ ρ x₁)
    (hν_norm : ‖gradient ρ x₁‖ = 1)
    (hν_inw : HasInwardUnitNormalAt Ω (gradient ρ x₁) x₁)
    (ht₁ : t₁ ∈ Icc t₀ T) (hw_diff_bd : DifferentiableAt ℝ (fun y ↦ w y t₁) x₁)
    (hw_bc : 0 ≤ inner ℝ (gradient (fun y ↦ w y t₁) x₁) (gradient ρ x₁))
    (hmax : IsMaxOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.exp (-lam * (p.2 - t₀)) * w p.1 p.2 - ε * (M * (p.2 - t₀) + (R - ρ p.1)))
      (closure Ω ×ˢ Icc t₀ T) (x₁, t₁)) : False := by
  set ν := gradient ρ x₁
  obtain ⟨-, -, ⟨δ, hδ, hray⟩, -⟩ := hasInwardUnitNormalAt_iff.mp hν_inw
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    Real.exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (M * (t₁ - t₀) + (R - ρ y))
  have hg_diff : DifferentiableAt ℝ g x₁ :=
    (hw_diff_bd.const_mul (Real.exp (-lam * (t₁ - t₀)))).fun_sub
      (((hρ_diff.const_sub R).const_add (M * (t₁ - t₀))).const_mul ε)
  have hdir_np : inner ℝ (gradient g x₁) ν ≤ 0 :=
    inner_gradient_nonpos_of_ray_max hg_diff ⟨δ, hδ, fun s hs ↦
      hmax (a := (x₁ + s • ν, t₁)) ⟨subset_closure (hray s hs), ht₁⟩⟩
  have hcomp_g : HasDerivAt (fun s : ℝ ↦ g (x₁ + s • ν))
      (Real.exp (-lam * (t₁ - t₀)) * inner ℝ (gradient (fun y ↦ w y t₁) x₁) ν + ε)
      0 := by
    have hdw := hasDerivAt_comp_ray (ν := ν) hw_diff_bd
    have hdρ := hasDerivAt_comp_ray (ν := ν) hρ_diff
    have hdρ1 : inner ℝ (gradient ρ x₁) ν = 1 := by
      change inner ℝ ν ν = 1
      rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
    rw [hdρ1] at hdρ
    have h1 := (hdw.const_mul (Real.exp (-lam * (t₁ - t₀)))).sub
      (((hasDerivAt_const (0 : ℝ) (M * (t₁ - t₀))).add
        ((hasDerivAt_const (0 : ℝ) R).sub hdρ)).const_mul ε)
    exact h1.congr_deriv (by ring)
  have hinner_eq : inner ℝ (gradient g x₁) ν =
      Real.exp (-lam * (t₁ - t₀)) * inner ℝ (gradient (fun y ↦ w y t₁) x₁) ν + ε :=
    (hasDerivAt_comp_ray (ν := ν) hg_diff).unique hcomp_g
  rw [hinner_eq] at hdir_np
  have hmul_nn : 0 ≤ Real.exp (-lam * (t₁ - t₀)) *
      inner ℝ (gradient (fun y ↦ w y t₁) x₁) ν :=
    mul_nonneg (Real.exp_pos _).le hw_bc
  linarith

end Helpers

/-! ### Section 1: Linearized Parabolic Neumann Maximum and Minimum Principles -/

section LinearizedMaximumPrinciple

variable {n : ℕ}

/-- **Active-locus parabolic Neumann maximum principle with variable diffusivity.**
On a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), let `w` be continuous on
`closure Ω × [t₀, T]`, differentiable in time and `C²` in space on `Ω × (t₀, T]`, and
spatially differentiable on `frontier Ω × (t₀, T]`. Suppose `0 ≤ α x t ≤ A` on
`Ω × (t₀, T]`, `∂_t w - α Δ w ≤ L w` wherever `w > 0` in `Ω × (t₀, T]`,
`0 ≤ ⟪∇ w, ν⟫` wherever `w > 0` on `frontier Ω × (t₀, T]` for every inward unit
normal `ν`, and `w(·, t₀) ≤ 0` on `closure Ω`. Then `w ≤ 0` on
`closure Ω × [t₀, T]`. -/
theorem parabolic_neumann_max_principle_nonpos (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {t₀ T A L : ℝ} {α w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hα_nn : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, 0 ≤ α x t)
    (hα_le : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, α x t ≤ A)
    (hw_cont : ContinuousOn (Function.uncurry w) (closure Ω ×ˢ Icc t₀ T))
    (hw_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (w x) t)
    (hw_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hw_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, 0 < w x t →
      deriv (w x) t - α x t * Laplacian.laplacian (fun y ↦ w y t) x ≤ L * w x t)
    (hw_bc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc t₀ T, 0 < w x t →
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
        0 ≤ inner ℝ (gradient (fun y ↦ w y t) x) ν)
    (hw_init : ∀ x ∈ closure Ω, w x t₀ ≤ 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T, w x t ≤ 0 := by
  obtain ⟨ρ, hρ_cd, -, -, -, hρ_fr⟩ := exists_globalSmoothDefiningFunction hn hΩ
  have hρ_c2 : ContDiff ℝ 2 ρ := hρ_cd.of_le (by simp)
  obtain ⟨B₀, hB₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hρ_c2.continuous_laplacian.continuousOn
  obtain ⟨R₀, hR₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hρ_cd.continuous.continuousOn
  set A' : ℝ := max 0 A
  set B' : ℝ := max 0 B₀
  set M : ℝ := A' * B' + 1
  set R : ℝ := max 0 R₀
  set lam : ℝ := L + 1
  have hM_pos : 0 < M := by positivity
  have hR_ge : ∀ x ∈ closure Ω, 0 ≤ R - ρ x := fun x hx ↦ by
    have hle : |ρ x| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ x hx
    linarith [(abs_le.mp hle).2, le_max_right 0 R₀]
  have hM_dom : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, 0 < M + α x t * Laplacian.laplacian ρ x :=
    fun x hx t ht ↦ by
      have hα0 : 0 ≤ α x t := hα_nn x hx t ht
      have hαA : α x t ≤ A' := (hα_le x hx t ht).trans (le_max_right 0 A)
      have hlap0 : |Laplacian.laplacian ρ x| ≤ B₀ := by
        simpa [Real.norm_eq_abs] using hB₀ x (subset_closure hx)
      have hlap : |Laplacian.laplacian ρ x| ≤ B' := hlap0.trans (le_max_right 0 B₀)
      have hprod : α x t * |Laplacian.laplacian ρ x| ≤ A' * B' :=
        mul_le_mul hαA hlap (abs_nonneg _) (le_max_left 0 A)
      have hlow : -(α x t * |Laplacian.laplacian ρ x|) ≤ α x t * Laplacian.laplacian ρ x := by
        nlinarith [neg_abs_le (Laplacian.laplacian ρ x)]
      dsimp only [M]
      linarith
  have h_eps : ∀ ε : ℝ, 0 < ε → ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T,
      Real.exp (-lam * (t - t₀)) * w x t - ε * (M * (t - t₀) + (R - ρ x)) ≤ 0 := by
    intro ε hε x hx t ht
    let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closure Ω ×ˢ Icc t₀ T
    let z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
      Real.exp (-lam * (p.2 - t₀)) * w p.1 p.2 - ε * (M * (p.2 - t₀) + (R - ρ p.1))
    have hz_cont : ContinuousOn z K := by
      have he : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          Real.exp (-lam * (p.2 - t₀))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_const))
      have hp : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ε * (M * (p.2 - t₀) + (R - ρ p.1))) :=
        continuous_const.mul ((continuous_const.mul (continuous_snd.sub continuous_const)).add
          (continuous_const.sub (hρ_cd.continuous.comp continuous_fst)))
      exact (he.continuousOn.mul hw_cont).sub hp.continuousOn
    obtain ⟨⟨x₁, t₁⟩, ⟨hx₁, ht₁⟩, hmax⟩ :=
      (hΩ.isCompact_closure.prod isCompact_Icc).exists_isMaxOn ⟨(x, t), hx, ht⟩ hz_cont
    suffices hz₁ : z (x₁, t₁) ≤ 0 from (hmax (a := (x, t)) ⟨hx, ht⟩).trans hz₁
    by_contra hz_pos
    push Not at hz_pos
    have hpert_nn : 0 ≤ ε * (M * (t₁ - t₀) + (R - ρ x₁)) := mul_nonneg hε.le
      (add_nonneg (mul_nonneg hM_pos.le (sub_nonneg.mpr ht₁.1)) (hR_ge x₁ hx₁))
    have hw₁_pos : 0 < w x₁ t₁ := by
      have hmul : 0 < Real.exp (-lam * (t₁ - t₀)) * w x₁ t₁ := by
        dsimp only [z] at hz_pos; linarith
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hmul
    have ht₁_gt : t₀ < t₁ := by
      refine lt_of_le_of_ne ht₁.1 ?_
      rintro rfl
      linarith [hw_init x₁ hx₁]
    have ht₁_Ioc : t₁ ∈ Ioc t₀ T := ⟨ht₁_gt, ht₁.2⟩
    rcases mem_closure_cases hΩ.isOpen hx₁ with hx₁Ω | hx₁fr
    · exact max_perturbation_interior_false hΩ.isOpen hρ_c2 hε
        (hα_nn x₁ hx₁Ω t₁ ht₁_Ioc) (hM_dom x₁ hx₁Ω t₁ ht₁_Ioc) hx₁Ω ht₁_gt
        ht₁ hw₁_pos
        (hw_diff_t x₁ hx₁Ω t₁ ht₁_Ioc) (hw_cd_x t₁ ht₁_Ioc x₁ hx₁Ω)
        (hw_pde x₁ hx₁Ω t₁ ht₁_Ioc hw₁_pos) hmax
    · exact max_perturbation_boundary_false hε (hρ_cd.differentiable (by simp) x₁)
        (hρ_fr x₁ hx₁fr).1 (((hρ_fr x₁ hx₁fr).2 _).mpr rfl) ht₁
        (hw_diff_bd t₁ ht₁_Ioc x₁ hx₁fr)
        (hw_bc x₁ hx₁fr t₁ ht₁_Ioc hw₁_pos _ (((hρ_fr x₁ hx₁fr).2 _).mpr rfl)) hmax
  intro x hx t ht
  have hew_np : Real.exp (-lam * (t - t₀)) * w x t ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set C : ℝ := M * (t - t₀) + (R - ρ x)
    have hC_nn : 0 ≤ C := add_nonneg (mul_nonneg hM_pos.le (sub_nonneg.mpr ht.1)) (hR_ge x hx)
    set ε : ℝ := (Real.exp (-lam * (t - t₀)) * w x t) / (2 * (C + 1))
    have hε : 0 < ε := div_pos hpos (by linarith)
    have hbd := h_eps ε hε x hx t ht
    have hmul : ε * C < Real.exp (-lam * (t - t₀)) * w x t := by
      have h1 : ε * C < ε * (C + 1) := by nlinarith
      have h2 : ε * (C + 1) = (Real.exp (-lam * (t - t₀)) * w x t) / 2 := by
        dsimp only [ε]; field_simp [show C + 1 ≠ 0 by linarith]
      linarith
    dsimp only [C] at hmul
    linarith
  exact nonpos_of_mul_nonpos_right hew_np (Real.exp_pos _)

/-- **Active-locus parabolic Neumann minimum principle with variable diffusivity.**
Dual form of `parabolic_neumann_max_principle_nonpos`: if `0 ≤ α ≤ A`,
`L v ≤ ∂_t v - α Δ v` wherever `v < 0` in `Ω × (t₀, T]`, `⟪∇ v, ν⟫ ≤ 0`
wherever `v < 0` on `frontier Ω × (t₀, T]` for every inward unit normal `ν`, and
`0 ≤ v(·, t₀)` on
`closure Ω`,
then `0 ≤ v` on `closure Ω × [t₀, T]`. -/
theorem parabolic_neumann_min_principle_nonneg (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {t₀ T A L : ℝ} {α v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hα_nn : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, 0 ≤ α x t)
    (hα_le : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, α x t ≤ A)
    (hv_cont : ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Icc t₀ T))
    (hv_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (v x) t)
    (hv_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hv_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hv_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, v x t < 0 →
      L * v x t ≤ deriv (v x) t - α x t * Laplacian.laplacian (fun y ↦ v y t) x)
    (hv_bc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc t₀ T, v x t < 0 →
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun y ↦ v y t) x) ν ≤ 0)
    (hv_init : ∀ x ∈ closure Ω, 0 ≤ v x t₀) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T, 0 ≤ v x t := by
  have hmax := parabolic_neumann_max_principle_nonpos hn hΩ (α := α) (w := fun x t ↦ -v x t)
    (A := A) (L := L) hα_nn hα_le hv_cont.neg
    (fun x hx t ht ↦ (hv_diff_t x hx t ht).neg)
    (fun t ht x hx ↦ (hv_cd_x t ht x hx).neg)
    (fun t ht x hx ↦ (hv_diff_bd t ht x hx).neg)
    (fun x hx t ht hpos ↦ by
      have hv_neg : v x t < 0 := neg_pos.mp hpos
      have hdt : deriv (fun s ↦ -v x s) t = -deriv (v x) t := deriv.fun_neg
      have hlap : Laplacian.laplacian (fun y ↦ -v y t) x =
          -Laplacian.laplacian (fun y ↦ v y t) x := congrFun InnerProductSpace.laplacian_neg x
      rw [hdt, hlap]
      linarith [hv_pde x hx t ht hv_neg])
    (fun x hx t ht hpos ν hν ↦ by
      have hv_neg : v x t < 0 := neg_pos.mp hpos
      have hgrad : gradient (fun y ↦ -v y t) x = -gradient (fun y ↦ v y t) x :=
        TauCeti.gradient_neg
      rw [hgrad, inner_neg_left]
      linarith [hv_bc x hx t ht hv_neg ν hν])
    (fun x hx ↦ neg_nonpos.mpr (hv_init x hx))
  intro x hx t ht
  exact neg_nonpos.mp (hmax x hx t ht)

end LinearizedMaximumPrinciple

/-! ### Section 2: Constant Barriers for Quasilinear Parabolic Neumann Equations -/

section ConstantBarriers

variable {n : ℕ}

/-- **Active-locus constant upper barrier for `κ(u) ∂_t u ≤ D Δ u` on `{u > M}`.**
If `D ≥ 0`, `κ(u) ≥ κ_min > 0` on `Ω × (t₀, T]`, `κ(u) ∂_t u ≤ D Δ u` wherever `M < u` in
`Ω × (t₀, T]` (in particular whenever `κ(u) ∂_t u ≤ D Δ u + f(x, t, u)` with `f ≤ 0` on
`{u > M}`), `0 ≤ ⟪∇ u, ν⟫` on `frontier Ω × (t₀, T]`, and `u(·, t₀) ≤ M` on `closure Ω`, then
`u ≤ M` on `closure Ω × [t₀, T]`. -/
theorem parabolic_neumann_constant_upper_bound (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {D t₀ T κ_min M : ℝ} (hD : 0 ≤ D) (hκ_min : 0 < κ_min)
    {κ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hκ_ge : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, κ_min ≤ κ (u x t))
    (hu_cont : ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Icc t₀ T))
    (hu_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (u x) t)
    (hu_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, M < u x t →
      κ (u x t) * deriv (u x) t ≤ D * Laplacian.laplacian (fun y ↦ u y t) x)
    (hu_bc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc t₀ T,
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
        0 ≤ inner ℝ (gradient (fun y ↦ u y t) x) ν)
    (hu_init : ∀ x ∈ closure Ω, u x t₀ ≤ M) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T, u x t ≤ M := by
  have hmax := parabolic_neumann_max_principle_nonpos hn hΩ
    (α := fun x t ↦ D / κ (u x t)) (w := fun x t ↦ u x t - M) (A := D / κ_min) (L := 0)
    (fun x hx t ht ↦ div_nonneg hD (hκ_min.le.trans (hκ_ge x hx t ht)))
    (fun x hx t ht ↦ div_le_div_of_nonneg_left hD hκ_min (hκ_ge x hx t ht))
    (hu_cont.sub continuousOn_const)
    (fun x hx t ht ↦ (hu_diff_t x hx t ht).sub_const M)
    (fun t ht x hx ↦ (hu_cd_x t ht x hx).sub contDiffAt_const)
    (fun t ht x hx ↦ (hu_diff_bd t ht x hx).sub_const M)
    (fun x hx t ht hpos ↦ by
      have hκ_pos : 0 < κ (u x t) := hκ_min.trans_le (hκ_ge x hx t ht)
      rw [deriv_sub_const M, laplacian_sub_const M (hu_cd_x t ht x hx), zero_mul]
      have hdiv := div_le_div_of_nonneg_right (hu_pde x hx t ht (sub_pos.mp hpos)) hκ_pos.le
      rw [mul_div_cancel_left₀ _ hκ_pos.ne', mul_div_right_comm] at hdiv
      linarith)
    (fun x hx t ht _ ν hν ↦ by
      rw [gradient_sub_const M (hu_diff_bd t ht x hx)]
      exact hu_bc x hx t ht ν hν)
    (fun x hx ↦ sub_nonpos.mpr (hu_init x hx))
  intro x hx t ht
  exact sub_nonpos.mp (hmax x hx t ht)

/-- **Active-locus constant lower barrier for `D Δ u ≤ κ(u) ∂_t u` on `{u < m}`.**
If `D ≥ 0`, `κ(u) ≥ κ_min > 0` on `Ω × (t₀, T]`, `D Δ u ≤ κ(u) ∂_t u` wherever `u < m` in
`Ω × (t₀, T]` (in particular whenever `D Δ u + f(x, t, u) ≤ κ(u) ∂_t u` with `f ≥ 0` on
`{u < m}`), `⟪∇ u, ν⟫ ≤ 0` on `frontier Ω × (t₀, T]`, and `m ≤ u(·, t₀)` on `closure Ω`, then
`m ≤ u` on `closure Ω × [t₀, T]`. -/
theorem parabolic_neumann_constant_lower_bound (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {D t₀ T κ_min m : ℝ} (hD : 0 ≤ D) (hκ_min : 0 < κ_min)
    {κ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hκ_ge : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, κ_min ≤ κ (u x t))
    (hu_cont : ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Icc t₀ T))
    (hu_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (u x) t)
    (hu_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, u x t < m →
      D * Laplacian.laplacian (fun y ↦ u y t) x ≤ κ (u x t) * deriv (u x) t)
    (hu_bc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc t₀ T,
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun y ↦ u y t) x) ν ≤ 0)
    (hu_init : ∀ x ∈ closure Ω, m ≤ u x t₀) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T, m ≤ u x t := by
  have hmin := parabolic_neumann_min_principle_nonneg hn hΩ
    (α := fun x t ↦ D / κ (u x t)) (v := fun x t ↦ u x t - m) (A := D / κ_min) (L := 0)
    (fun x hx t ht ↦ div_nonneg hD (hκ_min.le.trans (hκ_ge x hx t ht)))
    (fun x hx t ht ↦ div_le_div_of_nonneg_left hD hκ_min (hκ_ge x hx t ht))
    (hu_cont.sub continuousOn_const)
    (fun x hx t ht ↦ (hu_diff_t x hx t ht).sub_const m)
    (fun t ht x hx ↦ (hu_cd_x t ht x hx).sub contDiffAt_const)
    (fun t ht x hx ↦ (hu_diff_bd t ht x hx).sub_const m)
    (fun x hx t ht hneg ↦ by
      have hκ_pos : 0 < κ (u x t) := hκ_min.trans_le (hκ_ge x hx t ht)
      rw [deriv_sub_const m, laplacian_sub_const m (hu_cd_x t ht x hx), zero_mul]
      have hdiv := div_le_div_of_nonneg_right (hu_pde x hx t ht (sub_neg.mp hneg)) hκ_pos.le
      rw [mul_div_cancel_left₀ _ hκ_pos.ne', mul_div_right_comm] at hdiv
      linarith)
    (fun x hx t ht _ ν hν ↦ by
      rw [gradient_sub_const m (hu_diff_bd t ht x hx)]
      exact hu_bc x hx t ht ν hν)
    (fun x hx ↦ sub_nonneg.mpr (hu_init x hx))
  intro x hx t ht
  exact sub_nonneg.mp (hmin x hx t ht)

end ConstantBarriers

/-! ### Section 3: Quasilinear Parabolic Neumann Comparison and Uniqueness -/

section QuasilinearComparison

variable {n : ℕ}

/-- **General quasilinear parabolic Neumann comparison principle.**
On a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), let `u` and `v` take values in `S ⊆ ℝ`
on `Ω × (t₀, T]`, where the state-dependent capacity `κ` satisfies `0 < κ_min ≤ κ` on `S`,
`κ⁻¹` is `L_inv`-Lipschitz on `S`, and `r ↦ g x t r / κ r` has upper one-sided Lipschitz
constant `L_g` on `S`. If `|Δ v| ≤ M_Δ` on `Ω × (t₀, T]`,
`κ(u) ∂_t u ≤ D Δ u + g(x, t, u)`, `D Δ v + g(x, t, v) ≤ κ(v) ∂_t v`,
`⟪∇ v, ν⟫ ≤ ⟪∇ u, ν⟫` on `frontier Ω × (t₀, T]`,
and `u(·, t₀) ≤ v(·, t₀)` on `closure Ω`, then `u ≤ v` on `closure Ω × [t₀, T]`. -/
theorem parabolic_neumann_comparison_le (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {S : Set ℝ} {D t₀ T κ_min L_inv L_g M_Δ : ℝ} (hD : 0 ≤ D) (hκ_min : 0 < κ_min)
    {κ : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_mem : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, u x t ∈ S)
    (hv_mem : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, v x t ∈ S)
    (hκ_ge : ∀ r ∈ S, κ_min ≤ κ r)
    (hκ_inv_lip : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≤ r₂ →
      |(κ r₂)⁻¹ - (κ r₁)⁻¹| ≤ L_inv * (r₂ - r₁))
    (hg_lip : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≤ r₂ →
      g x t r₂ / κ r₂ - g x t r₁ / κ r₁ ≤ L_g * (r₂ - r₁))
    (hv_lap_bd : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      |Laplacian.laplacian (fun y ↦ v y t) x| ≤ M_Δ)
    (hu_cont : ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Icc t₀ T))
    (hv_cont : ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Icc t₀ T))
    (hu_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (u x) t)
    (hv_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (v x) t)
    (hu_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hv_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hv_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hu_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      κ (u x t) * deriv (u x) t ≤ D * Laplacian.laplacian (fun y ↦ u y t) x + g x t (u x t))
    (hv_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      D * Laplacian.laplacian (fun y ↦ v y t) x + g x t (v x t) ≤ κ (v x t) * deriv (v x) t)
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc t₀ T,
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun y ↦ v y t) x) ν ≤ inner ℝ (gradient (fun y ↦ u y t) x) ν)
    (hinit : ∀ x ∈ closure Ω, u x t₀ ≤ v x t₀) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T, u x t ≤ v x t := by
  have hmax := parabolic_neumann_max_principle_nonpos hn hΩ
    (α := fun x t ↦ D / κ (u x t)) (w := fun x t ↦ u x t - v x t)
    (A := D / κ_min) (L := D * L_inv * M_Δ + L_g)
    (fun x hx t ht ↦ div_nonneg hD (hκ_min.le.trans (hκ_ge _ (hu_mem x hx t ht))))
    (fun x hx t ht ↦ div_le_div_of_nonneg_left hD hκ_min (hκ_ge _ (hu_mem x hx t ht)))
    (hu_cont.sub hv_cont)
    (fun x hx t ht ↦ (hu_diff_t x hx t ht).sub (hv_diff_t x hx t ht))
    (fun t ht x hx ↦ (hu_cd_x t ht x hx).sub (hv_cd_x t ht x hx))
    (fun t ht x hx ↦ (hu_diff_bd t ht x hx).sub (hv_diff_bd t ht x hx))
    (fun x hx t ht hpos ↦ by
      have huS : u x t ∈ S := hu_mem x hx t ht
      have hvS : v x t ∈ S := hv_mem x hx t ht
      have hκu_pos : 0 < κ (u x t) := hκ_min.trans_le (hκ_ge _ huS)
      have hκv_pos : 0 < κ (v x t) := hκ_min.trans_le (hκ_ge _ hvS)
      have huv_le : v x t ≤ u x t := sub_nonneg.mp hpos.le
      set Δu : ℝ := Laplacian.laplacian (fun y ↦ u y t) x
      set Δv : ℝ := Laplacian.laplacian (fun y ↦ v y t) x
      have hdt : deriv (fun s ↦ u x s - v x s) t = deriv (u x) t - deriv (v x) t :=
        deriv_sub (hu_diff_t x hx t ht) (hv_diff_t x hx t ht)
      have hlap : Laplacian.laplacian (fun y ↦ u y t - v y t) x = Δu - Δv :=
        (hu_cd_x t ht x hx).laplacian_sub (hv_cd_x t ht x hx)
      have hu_div : deriv (u x) t - (D / κ (u x t)) * Δu ≤ g x t (u x t) / κ (u x t) := by
        have h1 := div_le_div_of_nonneg_right (hu_pde x hx t ht) hκu_pos.le
        rw [mul_div_cancel_left₀ _ hκu_pos.ne', add_div, mul_div_right_comm] at h1
        linarith
      have hv_div : g x t (v x t) / κ (v x t) ≤ deriv (v x) t - (D / κ (v x t)) * Δv := by
        have h1 := div_le_div_of_nonneg_right (hv_pde x hx t ht) hκv_pos.le
        rw [mul_div_cancel_left₀ _ hκv_pos.ne', add_div, mul_div_right_comm] at h1
        linarith
      have hlip_inv := hκ_inv_lip _ hvS _ huS huv_le
      have hlip_g := hg_lip x hx t ht _ hvS _ huS huv_le
      have hlap_v : |Δv| ≤ M_Δ := hv_lap_bd x hx t ht
      have hdiff_term : D * ((κ (u x t))⁻¹ - (κ (v x t))⁻¹) * Δv ≤
          (D * L_inv * M_Δ) * (u x t - v x t) := by
        have hprod : |(κ (u x t))⁻¹ - (κ (v x t))⁻¹| * |Δv| ≤
            (L_inv * (u x t - v x t)) * M_Δ :=
          mul_le_mul hlip_inv hlap_v (abs_nonneg _) ((abs_nonneg _).trans hlip_inv)
        have habs_le : ((κ (u x t))⁻¹ - (κ (v x t))⁻¹) * Δv ≤
            (L_inv * (u x t - v x t)) * M_Δ := by
          calc ((κ (u x t))⁻¹ - (κ (v x t))⁻¹) * Δv
              ≤ |((κ (u x t))⁻¹ - (κ (v x t))⁻¹) * Δv| := le_abs_self _
            _ = |(κ (u x t))⁻¹ - (κ (v x t))⁻¹| * |Δv| := abs_mul _ _
            _ ≤ (L_inv * (u x t - v x t)) * M_Δ := hprod
        have hmul := mul_le_mul_of_nonneg_left habs_le hD
        linarith
      rw [hdt, hlap]
      have hsplit : deriv (u x) t - deriv (v x) t - D / κ (u x t) * (Δu - Δv) =
          (deriv (u x) t - D / κ (u x t) * Δu) - (deriv (v x) t - D / κ (v x t) * Δv) +
          D * ((κ (u x t))⁻¹ - (κ (v x t))⁻¹) * Δv := by
        simp only [div_eq_mul_inv]; ring
      rw [hsplit]
      linarith)
    (fun x hx t ht _ ν hν ↦ by
      have hgrad : gradient (fun y ↦ u y t - v y t) x =
          gradient (fun y ↦ u y t) x - gradient (fun y ↦ v y t) x :=
        TauCeti.gradient_sub (hu_diff_bd t ht x hx) (hv_diff_bd t ht x hx)
      rw [hgrad, inner_sub_left]
      linarith [hbc x hx t ht ν hν])
    (fun x hx ↦ sub_nonpos.mpr (hinit x hx))
  intro x hx t ht
  exact sub_nonpos.mp (hmax x hx t ht)

/-- **Interval-localized Lipschitz quasilinear parabolic Neumann comparison principle.**
If `u` and `v` take values in `[m, M]` on `Ω × (t₀, T]`, the capacity `κ : ℝ → ℝ` is strictly
positive and Lipschitz on `[m, M]`, the reaction `g : ℝ → ℝ` is Lipschitz on `[m, M]`, `|Δ v|`
is bounded on `Ω × (t₀, T]`, `κ(u) ∂_t u ≤ D Δ u + g(u)`, `D Δ v + g(v) ≤ κ(v) ∂_t v`,
`⟪∇ v, ν⟫ ≤ ⟪∇ u, ν⟫` on `frontier Ω × (t₀, T]`, and `u(·, t₀) ≤ v(·, t₀)` on `closure Ω`, then
`u ≤ v` on `closure Ω × [t₀, T]`. -/
theorem parabolic_neumann_quasilinear_comparison_Icc (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {D t₀ T m M : ℝ} (hD : 0 ≤ D) {K_κ K_g : ℝ≥0}
    {κ g : ℝ → ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_mem : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, u x t ∈ Icc m M)
    (hv_mem : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, v x t ∈ Icc m M)
    (hκ_pos : ∀ r ∈ Icc m M, 0 < κ r)
    (hκ_lip : LipschitzOnWith K_κ κ (Icc m M))
    (hg_lip : LipschitzOnWith K_g g (Icc m M))
    (hv_lap_bd : ∃ M_Δ, ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      |Laplacian.laplacian (fun y ↦ v y t) x| ≤ M_Δ)
    (hu_cont : ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Icc t₀ T))
    (hv_cont : ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Icc t₀ T))
    (hu_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (u x) t)
    (hv_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (v x) t)
    (hu_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hv_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hv_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hu_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      κ (u x t) * deriv (u x) t ≤ D * Laplacian.laplacian (fun y ↦ u y t) x + g (u x t))
    (hv_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      D * Laplacian.laplacian (fun y ↦ v y t) x + g (v x t) ≤ κ (v x t) * deriv (v x) t)
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc t₀ T,
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun y ↦ v y t) x) ν ≤ inner ℝ (gradient (fun y ↦ u y t) x) ν)
    (hinit : ∀ x ∈ closure Ω, u x t₀ ≤ v x t₀) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T, u x t ≤ v x t := by
  obtain ⟨M_Δ, hM_Δ⟩ := hv_lap_bd
  have hκ_cont : ContinuousOn κ (Icc m M) := hκ_lip.continuousOn
  have hg_cont : ContinuousOn g (Icc m M) := hg_lip.continuousOn
  have hκ_min_ex : ∃ κ_min > 0, ∀ r ∈ Icc m M, κ_min ≤ κ r := by
    by_cases hmM : m ≤ M
    · obtain ⟨r₀, hr₀, hmin⟩ :=
        isCompact_Icc.exists_isMinOn ⟨m, left_mem_Icc.mpr hmM⟩ hκ_cont
      exact ⟨κ r₀, hκ_pos r₀ hr₀, fun r hr ↦ hmin hr⟩
    · refine ⟨1, zero_lt_one, fun r hr ↦ (hmM (hr.1.trans hr.2)).elim⟩
  obtain ⟨κ_min, hκ_min, hκ_ge⟩ := hκ_min_ex
  obtain ⟨B_g0, hB_g0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  set B_g : ℝ := max 0 B_g0
  have hB_g_nn : 0 ≤ B_g := le_max_left 0 B_g0
  have hB_g : ∀ r ∈ Icc m M, |g r| ≤ B_g := fun r hr ↦ by
    have h0 : |g r| ≤ B_g0 := by simpa [Real.norm_eq_abs] using hB_g0 r hr
    exact h0.trans (le_max_right 0 B_g0)
  set L_inv : ℝ := (K_κ : ℝ) / κ_min ^ 2
  set L_g : ℝ := (K_g : ℝ) / κ_min + B_g * L_inv
  have hL_inv : ∀ r₁ ∈ Icc m M, ∀ r₂ ∈ Icc m M, r₁ ≤ r₂ →
      |(κ r₂)⁻¹ - (κ r₁)⁻¹| ≤ L_inv * (r₂ - r₁) := by
    intro r₁ hr₁ r₂ hr₂ hle
    have hκ1 : κ_min ≤ κ r₁ := hκ_ge r₁ hr₁
    have hκ2 : κ_min ≤ κ r₂ := hκ_ge r₂ hr₂
    have hκ1_pos : 0 < κ r₁ := hκ_min.trans_le hκ1
    have hκ2_pos : 0 < κ r₂ := hκ_min.trans_le hκ2
    have hκ_dist : |κ r₂ - κ r₁| ≤ (K_κ : ℝ) * (r₂ - r₁) := by
      simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] using
        hκ_lip.dist_le_mul r₂ hr₂ r₁ hr₁
    have hinv_eq : (κ r₂)⁻¹ - (κ r₁)⁻¹ = (κ r₁ - κ r₂) / (κ r₂ * κ r₁) := by
      field_simp [hκ1_pos.ne', hκ2_pos.ne']
    rw [hinv_eq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hκ2_pos hκ1_pos)]
    have hden : κ_min ^ 2 ≤ κ r₂ * κ r₁ := by
      rw [sq]
      exact mul_le_mul hκ2 hκ1 hκ_min.le hκ2_pos.le
    have h1 : |κ r₂ - κ r₁| / (κ r₂ * κ r₁) ≤ |κ r₂ - κ r₁| / κ_min ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hκ_min 2) hden
    have h2 : |κ r₂ - κ r₁| / κ_min ^ 2 ≤ ((K_κ : ℝ) * (r₂ - r₁)) / κ_min ^ 2 :=
      div_le_div_of_nonneg_right hκ_dist (pow_nonneg hκ_min.le 2)
    simpa only [L_inv, div_mul_eq_mul_div] using h1.trans h2
  have hL_g : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, ∀ r₁ ∈ Icc m M, ∀ r₂ ∈ Icc m M, r₁ ≤ r₂ →
      g r₂ / κ r₂ - g r₁ / κ r₁ ≤ L_g * (r₂ - r₁) := by
    intro _ _ _ _ r₁ hr₁ r₂ hr₂ hle
    have hκ2 : κ_min ≤ κ r₂ := hκ_ge r₂ hr₂
    have hκ2_pos : 0 < κ r₂ := hκ_min.trans_le hκ2
    have hg_dist : |g r₂ - g r₁| ≤ (K_g : ℝ) * (r₂ - r₁) := by
      simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] using
        hg_lip.dist_le_mul r₂ hr₂ r₁ hr₁
    have hsplit : g r₂ / κ r₂ - g r₁ / κ r₁ =
        (g r₂ - g r₁) / κ r₂ + g r₁ * ((κ r₂)⁻¹ - (κ r₁)⁻¹) := by
      simp only [div_eq_mul_inv]; ring
    have hterm1 : (g r₂ - g r₁) / κ r₂ ≤ ((K_g : ℝ) / κ_min) * (r₂ - r₁) := by
      calc (g r₂ - g r₁) / κ r₂
          ≤ |g r₂ - g r₁| / κ r₂ := div_le_div_of_nonneg_right (le_abs_self _) hκ2_pos.le
        _ ≤ |g r₂ - g r₁| / κ_min := div_le_div_of_nonneg_left (abs_nonneg _) hκ_min hκ2
        _ ≤ ((K_g : ℝ) * (r₂ - r₁)) / κ_min := div_le_div_of_nonneg_right hg_dist hκ_min.le
        _ = ((K_g : ℝ) / κ_min) * (r₂ - r₁) := by rw [div_mul_eq_mul_div]
    have hterm2 : g r₁ * ((κ r₂)⁻¹ - (κ r₁)⁻¹) ≤ (B_g * L_inv) * (r₂ - r₁) := by
      calc g r₁ * ((κ r₂)⁻¹ - (κ r₁)⁻¹)
          ≤ |g r₁ * ((κ r₂)⁻¹ - (κ r₁)⁻¹)| := le_abs_self _
        _ = |g r₁| * |(κ r₂)⁻¹ - (κ r₁)⁻¹| := abs_mul _ _
        _ ≤ B_g * (L_inv * (r₂ - r₁)) :=
            mul_le_mul (hB_g r₁ hr₁) (hL_inv r₁ hr₁ r₂ hr₂ hle) (abs_nonneg _) hB_g_nn
        _ = (B_g * L_inv) * (r₂ - r₁) := (mul_assoc _ _ _).symm
    rw [hsplit]
    dsimp only [L_g]
    linarith
  exact parabolic_neumann_comparison_le hn hΩ (S := Icc m M) (g := fun _ _ r ↦ g r)
    hD hκ_min hu_mem hv_mem hκ_ge hL_inv hL_g
    hM_Δ hu_cont hv_cont hu_diff_t hv_diff_t hu_cd_x hv_cd_x hu_diff_bd hv_diff_bd
    hu_pde hv_pde hbc hinit

/-- **Global locally Lipschitz quasilinear parabolic Neumann comparison principle.**
For a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), `D ≥ 0`, a globally positive locally Lipschitz
capacity `κ : ℝ → ℝ`, and a locally Lipschitz reaction `g : ℝ → ℝ`, let `u` and `v` be classical
sub- and supersolutions on `closure Ω × [t₀, T]` with `κ(u) ∂_t u ≤ D Δ u + g(u)`,
`D Δ v + g(v) ≤ κ(v) ∂_t v`, uniformly bounded `Δ v` on `Ω × (t₀, T]`, one-sided Neumann
boundary comparison `⟪∇ v, ν⟫ ≤ ⟪∇ u, ν⟫` on `frontier Ω × (t₀, T]` (in particular for
homogeneous Neumann boundary conditions), and `u(·, t₀) ≤ v(·, t₀)` on `closure Ω`. Then
`u ≤ v` on `closure Ω × [t₀, T]`. -/
theorem parabolic_neumann_quasilinear_comparison (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {D t₀ T : ℝ} (hD : 0 ≤ D)
    {κ g : ℝ → ℝ} (hκ_lip : LocallyLipschitz κ) (hκ_pos : ∀ r, 0 < κ r)
    (hg_lip : LocallyLipschitz g)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv_lap_bd : ∃ M_Δ, ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      |Laplacian.laplacian (fun y ↦ v y t) x| ≤ M_Δ)
    (hu_cont : ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Icc t₀ T))
    (hv_cont : ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Icc t₀ T))
    (hu_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (u x) t)
    (hv_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (v x) t)
    (hu_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hv_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hv_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hu_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      κ (u x t) * deriv (u x) t ≤ D * Laplacian.laplacian (fun y ↦ u y t) x + g (u x t))
    (hv_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      D * Laplacian.laplacian (fun y ↦ v y t) x + g (v x t) ≤ κ (v x t) * deriv (v x) t)
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc t₀ T,
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun y ↦ v y t) x) ν ≤ inner ℝ (gradient (fun y ↦ u y t) x) ν)
    (hinit : ∀ x ∈ closure Ω, u x t₀ ≤ v x t₀) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T, u x t ≤ v x t := by
  have hK_cpt : IsCompact (closure Ω ×ˢ Icc t₀ T) := hΩ.isCompact_closure.prod isCompact_Icc
  obtain ⟨B_u, hB_u⟩ := hK_cpt.exists_bound_of_continuousOn hu_cont
  obtain ⟨B_v, hB_v⟩ := hK_cpt.exists_bound_of_continuousOn hv_cont
  set B : ℝ := max B_u B_v
  have hu_mem : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, u x t ∈ Icc (-B) B := fun x hx t ht ↦ by
    have h0 : |u x t| ≤ B_u := by
      simpa [Real.norm_eq_abs] using hB_u (x, t) ⟨subset_closure hx, ht.1.le, ht.2⟩
    exact abs_le.mp (h0.trans (le_max_left B_u B_v))
  have hv_mem : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, v x t ∈ Icc (-B) B := fun x hx t ht ↦ by
    have h0 : |v x t| ≤ B_v := by
      simpa [Real.norm_eq_abs] using hB_v (x, t) ⟨subset_closure hx, ht.1.le, ht.2⟩
    exact abs_le.mp (h0.trans (le_max_right B_u B_v))
  obtain ⟨K_κ, hK_κ⟩ :=
    hκ_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc (a := -B) (b := B))
  obtain ⟨K_g, hK_g⟩ :=
    hg_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc (a := -B) (b := B))
  exact parabolic_neumann_quasilinear_comparison_Icc hn hΩ hD hu_mem hv_mem
    (fun r _ ↦ hκ_pos r) hK_κ hK_g
    hv_lap_bd hu_cont hv_cont hu_diff_t hv_diff_t hu_cd_x hv_cd_x hu_diff_bd hv_diff_bd
    hu_pde hv_pde hbc hinit

/-- **Uniqueness for the quasilinear parabolic Neumann initial-boundary value problem.**
Two classical solutions `u` and `v` of `κ(u) ∂_t u = D Δ u + g(u)` on `closure Ω × [t₀, T]` with
locally Lipschitz positive capacity `κ`, locally Lipschitz reaction `g`, bounded Laplacians,
matching Neumann boundary derivatives, and identical initial data coincide on
`closure Ω × [t₀, T]`. -/
theorem parabolic_neumann_quasilinear_unique (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {D t₀ T : ℝ} (hD : 0 ≤ D)
    {κ g : ℝ → ℝ} (hκ_lip : LocallyLipschitz κ) (hκ_pos : ∀ r, 0 < κ r)
    (hg_lip : LocallyLipschitz g)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_lap_bd : ∃ M_u, ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      |Laplacian.laplacian (fun y ↦ u y t) x| ≤ M_u)
    (hv_lap_bd : ∃ M_v, ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      |Laplacian.laplacian (fun y ↦ v y t) x| ≤ M_v)
    (hu_cont : ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Icc t₀ T))
    (hv_cont : ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Icc t₀ T))
    (hu_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (u x) t)
    (hv_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (v x) t)
    (hu_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hv_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hv_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hu_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      κ (u x t) * deriv (u x) t = D * Laplacian.laplacian (fun y ↦ u y t) x + g (u x t))
    (hv_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T,
      κ (v x t) * deriv (v x) t = D * Laplacian.laplacian (fun y ↦ v y t) x + g (v x t))
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc t₀ T,
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun y ↦ u y t) x) ν = inner ℝ (gradient (fun y ↦ v y t) x) ν)
    (hinit : ∀ x ∈ closure Ω, u x t₀ = v x t₀) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T, u x t = v x t := by
  have huv := parabolic_neumann_quasilinear_comparison hn hΩ hD hκ_lip hκ_pos hg_lip hv_lap_bd
    hu_cont hv_cont hu_diff_t hv_diff_t hu_cd_x hv_cd_x hu_diff_bd hv_diff_bd
    (fun x hx t ht ↦ (hu_pde x hx t ht).le) (fun x hx t ht ↦ (hv_pde x hx t ht).ge)
    (fun x hx t ht ν hν ↦ (hbc x hx t ht ν hν).ge) (fun x hx ↦ (hinit x hx).le)
  have hvu := parabolic_neumann_quasilinear_comparison hn hΩ hD hκ_lip hκ_pos hg_lip hu_lap_bd
    hv_cont hu_cont hv_diff_t hu_diff_t hv_cd_x hu_cd_x hv_diff_bd hu_diff_bd
    (fun x hx t ht ↦ (hv_pde x hx t ht).le) (fun x hx t ht ↦ (hu_pde x hx t ht).ge)
    (fun x hx t ht ν hν ↦ (hbc x hx t ht ν hν).le) (fun x hx ↦ (hinit x hx).ge)
  intro x hx t ht
  exact le_antisymm (huv x hx t ht) (hvu x hx t ht)

end QuasilinearComparison

/-! ### Section 4: Sharpness Counterexample on the 2D Unit Disk -/

section Sharpness

/-- **Sharpness counterexample: the Neumann boundary condition cannot be dropped.**
On the 2D unit disk `Ω = Metric.ball 0 1 ⊆ ℝ²` and `[0, 1]`, the smooth heat solution
`w(x, t) = ‖x‖² + 4 t - 1` satisfies `∂_t w - Δ w = 0` in `Ω × (0, 1]` and
`w(·, 0) ≤ 0` on `closure Ω`, yet `w(0, 1) = 3 > 0` because its inward normal derivative equals
`-2 < 0` on `frontier Ω`. -/
theorem parabolic_neumann_max_principle_without_bc_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ ‖x‖ ^ 2 + 4 * t - 1
    IsSmoothBoundedDomain Ω ∧
      ContinuousOn (Function.uncurry w) (closure Ω ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) 1,
        deriv (w x) t - Laplacian.laplacian (fun y ↦ w y t) x = 0) ∧
      (∀ x ∈ closure Ω, w x 0 ≤ 0) ∧
      (∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1,
        ∀ ν : EuclideanSpace ℝ (Fin 2), HasInwardUnitNormalAt Ω ν x →
          inner ℝ (gradient (fun y ↦ w y t) x) ν = -2) ∧
      0 < w 0 1 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ ‖x‖ ^ 2 + 4 * t - 1
  have hΩ : IsSmoothBoundedDomain Ω := isSmoothBoundedDomain_ball 0 zero_lt_one
  have hsq_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ inner ℝ y y :=
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  refine ⟨hΩ, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_fst.norm.pow 2).add (continuous_const.mul continuous_snd)).sub
      continuous_const |>.continuousOn
  · intro x _ t _
    have hdt : HasDerivAt (w x) 4 t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
        simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
      exact (h1.const_add (‖x‖ ^ 2)).sub_const 1
    have hlap : Laplacian.laplacian (fun y ↦ w y t) x = 4 := by
      have hrew : (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y t) =
          (fun y ↦ (1 : ℝ) * ‖y‖ ^ 2 + (0 : ℝ) * ‖y‖ ^ 2 + (4 * t - 1)) := by
        funext y; dsimp only [w]; ring
      rw [hrew, laplacian_linear_comb 1 0 (4 * t - 1)
        (hsq_cd.contDiffAt.of_le (by simp)) (hsq_cd.contDiffAt.of_le (by simp)),
        TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
      norm_num
    rw [hdt.deriv, hlap, sub_self]
  · intro x hx
    have hcl : ‖x‖ ≤ 1 := by
      have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        Metric.closure_ball_subset_closedBall hx
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    dsimp only [w]
    nlinarith [norm_nonneg x]
  · intro x hxfr t _ ν hν
    have hnorm : ‖x‖ = 1 := by
      have hle : ‖x‖ ≤ 1 := by
        have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
          Metric.closure_ball_subset_closedBall hxfr.1
        simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      have hge : 1 ≤ ‖x‖ := by
        by_contra hlt
        push Not at hlt
        have hxΩ : x ∈ Ω := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hlt
        exact hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ hxΩ)
      exact le_antisymm hle hge
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 - 1
    have hφ_grad : ∀ y : EuclideanSpace ℝ (Fin 2), gradient φ y = (2 : ℝ) • y := by
      intro y
      have hrew : φ = fun z ↦ (2 : ℝ) / 2 * ‖z‖ ^ 2 + (-1) := by
        funext z; dsimp only [φ]; ring
      rw [hrew]
      exact TauCeti.gradient_mul_norm_sq_add 2 (-1) y
    have hgrad_ne : gradient φ x ≠ 0 := by
      rw [hφ_grad x]
      exact smul_ne_zero two_ne_zero fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hchart : Set.univ ∩ Ω = Set.univ ∩ {y | φ y < 0} := by
      ext y
      simp only [mem_inter_iff, mem_univ, true_and, Ω, Metric.mem_ball, dist_zero_right,
        mem_ofPred_eq, φ, sub_lt_zero]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg y], fun h ↦ by nlinarith [norm_nonneg y]⟩
    have hν_eq : ν = -x := by
      rw [hasInwardUnitNormalAt_iff_of_definingFunction (n := 2) le_rfl hΩ.isOpen
        isOpen_univ (mem_univ x) hxfr (hsq_cd.sub contDiff_const) hgrad_ne hchart ν] at hν
      rw [hν, hφ_grad x, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hnorm, mul_one,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hgrad_w : gradient (fun y ↦ w y t) x = (2 : ℝ) • x := by
      have hrew : (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y t) =
          fun y ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + (4 * t - 1) := by funext y; dsimp only [w]; ring
      rw [hrew]
      exact TauCeti.gradient_mul_norm_sq_add 2 (4 * t - 1) x
    rw [hgrad_w, hν_eq, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · norm_num [w]

end Sharpness

end PaperLib

end
