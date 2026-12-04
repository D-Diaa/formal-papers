/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Geometric Uniformly Convex Domains, Smooth Exhaustion, and Compact `C²` Mollification

Geometric domain and convolution approximation infrastructure in `PaperLib.PDE` (under standard
Lean axioms) for the classical Dirichlet problem for the Lagrangian phase equation:

1. **Geometric uniformly convex bounded domains (`IsUniformlyConvexDomain`)**: an open, bounded,
   nonempty domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is uniformly convex (without boundary smoothness assumptions)
   if there exists an enclosing-ball radius `R > 0` such that at every boundary point
   `x₀ ∈ frontier Ω`, `Ω` is contained in an open ball `ball y₀ R` with `‖x₀ - y₀‖ = R`. Every
   `IsUniformlyConvexDomain` is convex (`IsUniformlyConvexDomain.convex`), admits uniform quadratic
   supporting hyperplanes (`IsUniformlyConvexDomain.exists_supporting_unit_vector`), includes all
   `C^k` uniformly convex domains (`IsUniformlyConvexDomainOfClass.isUniformlyConvexDomain`) as well
   as non-smooth intersections such as Euclidean lenses (`IsUniformlyConvexDomain.inter`,
   `isUniformlyConvexDomain_lens_fin_two`), excludes non-convex punctured balls
   (`not_isUniformlyConvexDomain_puncturedBall_fin_two`), and admits an interior exhaustion by
   smooth (`C^∞`) uniformly convex domains (`IsUniformlyConvexDomain.exists_smooth_exhaustion`).
2. **Compact `C²` mollification (`exists_contDiff_c2_approx_on_compact`)**: any `ψ ∈ C²(Ω)` on an
   open set `Ω ⊆ ℝⁿ` can be approximated uniformly within `ε > 0` on a compact subset `C ⊆ Ω` by a
   globally smooth `g ∈ C^∞(ℝⁿ)` while preserving every local `closedBall x r` upper bound on
   `‖∇ ψ‖` and `‖iteratedFDeriv ℝ 2 ψ‖` at each `x ∈ C`.

## Main declarations

- `PaperLib.PDE.IsUniformlyConvexDomain`, `PaperLib.PDE.isUniformlyConvexDomain_def`,
  `PaperLib.PDE.isUniformlyConvexDomain_iff`, `PaperLib.PDE.IsUniformlyConvexDomain.dim_pos`,
  `PaperLib.PDE.IsUniformlyConvexDomain.isOpen`, `PaperLib.PDE.IsUniformlyConvexDomain.isBounded`,
  `PaperLib.PDE.IsUniformlyConvexDomain.nonempty`,
  `PaperLib.PDE.IsUniformlyConvexDomain.isCompact_closure`
- `PaperLib.PDE.IsUniformlyConvexDomain.convex`,
  `PaperLib.PDE.IsUniformlyConvexDomain.exists_supporting_unit_vector`,
  `PaperLib.PDE.IsUniformlyConvexDomainOfClass.isUniformlyConvexDomain`
- `PaperLib.PDE.isUniformlyConvexDomain_ball`, `PaperLib.PDE.IsUniformlyConvexDomain.inter`,
  `PaperLib.PDE.isUniformlyConvexDomain_lens_fin_two`,
  `PaperLib.PDE.not_isUniformlyConvexDomain_puncturedBall_fin_two`
- `PaperLib.PDE.IsUniformlyConvexDomain.exists_smooth_exhaustion`,
  `PaperLib.PDE.exists_contDiff_c2_approx_on_compact`

## References

- L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second order
  elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301, `doi:10.1007/bf02392544`.
- A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2017, `doi:10.4171/170`, `ISBN 978-3-03719-170-5`.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Gradient NNReal RealInnerProductSpace Topology

namespace PaperLib.PDE

/-! ### 1. Geometric Uniformly Convex Bounded Domains and Smooth Inner Exhaustion -/

section GeometricUniformlyConvexDomains

/-- A bounded nonempty open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is **uniformly convex** (with no boundary
smoothness assumption) if there exists an enclosing radius `R > 0` such that at every boundary
point `x₀ ∈ frontier Ω`, `Ω` is contained in an open ball `ball y₀ R` whose sphere passes through
`x₀` (`‖x₀ - y₀‖ = R`). -/
@[expose] def IsUniformlyConvexDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < n ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∃ R : ℝ, 0 < R ∧ ∀ x₀ ∈ frontier Ω, ∃ y₀ : EuclideanSpace ℝ (Fin n),
      ‖x₀ - y₀‖ = R ∧ Ω ⊆ ball y₀ R

/-- Definitional equality for `IsUniformlyConvexDomain`. -/
theorem isUniformlyConvexDomain_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyConvexDomain Ω =
      (0 < n ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∃ R : ℝ, 0 < R ∧ ∀ x₀ ∈ frontier Ω, ∃ y₀ : EuclideanSpace ℝ (Fin n),
          ‖x₀ - y₀‖ = R ∧ Ω ⊆ ball y₀ R) := rfl

/-- Logical equivalence characterization of `IsUniformlyConvexDomain`. -/
@[grind =]
theorem isUniformlyConvexDomain_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyConvexDomain Ω ↔
      0 < n ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∃ R : ℝ, 0 < R ∧ ∀ x₀ ∈ frontier Ω, ∃ y₀ : EuclideanSpace ℝ (Fin n),
          ‖x₀ - y₀‖ = R ∧ Ω ⊆ ball y₀ R := Iff.rfl

/-- A uniformly convex domain lies in positive dimension `n ≥ 1`. -/
theorem IsUniformlyConvexDomain.dim_pos {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomain Ω) : 0 < n := hΩ.1

/-- A uniformly convex domain is open. -/
theorem IsUniformlyConvexDomain.isOpen {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomain Ω) : IsOpen Ω := hΩ.2.1

/-- A uniformly convex domain is bounded. -/
theorem IsUniformlyConvexDomain.isBounded {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomain Ω) : Bornology.IsBounded Ω := hΩ.2.2.1

/-- A uniformly convex domain is nonempty. -/
theorem IsUniformlyConvexDomain.nonempty {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomain Ω) : Ω.Nonempty := hΩ.2.2.2.1

/-- The closure of a uniformly convex domain is compact. -/
theorem IsUniformlyConvexDomain.isCompact_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomain Ω) : IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

private lemma exists_frontier_point_on_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {x₀ x₁ : E} (hx₀ : x₀ ∈ Ω) (hx₁ : x₁ ∉ Ω) :
    ∃ t ∈ Ioc (0 : ℝ) 1, (1 - t) • x₀ + t • x₁ ∈ frontier Ω := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x₀ + t • x₁
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Icc (0 : ℝ) t, γ s ∈ Ω}
  have h0A : (0 : ℝ) ∈ A := ⟨left_mem_Icc.mpr zero_le_one, fun s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simpa [γ, hs0] using hx₀⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  set t_star : ℝ := sSup A
  have ht_ge0 : 0 ≤ t_star := le_csSup hA_bdd h0A
  have ht_le1 : t_star ≤ 1 := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have hγ_open : IsOpen (γ ⁻¹' Ω) := hΩ.preimage hγ_cont
  obtain ⟨δ₀, hδ₀, hball0⟩ := Metric.isOpen_iff.mp hγ_open 0 (by simpa [γ] using hx₀)
  have ht_pos : 0 < t_star := by
    set δ₁ : ℝ := min (δ₀ / 2) (1 / 2)
    have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (by norm_num)
    have hδ₁_A : δ₁ ∈ A := ⟨⟨hδ₁_pos.le, (min_le_right _ _).trans (by norm_num)⟩, fun s hs ↦
      hball0 (by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀)))⟩
    exact hδ₁_pos.trans_le (le_csSup hA_bdd hδ₁_A)
  have hmem_lt : ∀ s ∈ Ico (0 : ℝ) t_star, γ s ∈ Ω := fun s hs ↦ by
    obtain ⟨t, htA, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hs.2
    exact htA.2 s ⟨hs.1, hst.le⟩
  have hnot_Ω : γ t_star ∉ Ω := by
    intro hmem
    have ht_lt1 : t_star < 1 := lt_of_le_of_ne ht_le1 fun h1 ↦ hx₁ (by simpa [γ, h1] using hmem)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hγ_open t_star hmem
    set t' : ℝ := min (t_star + δ / 2) 1
    have ht'_gt : t_star < t' := lt_min (by linarith) ht_lt1
    have ht'_A : t' ∈ A := ⟨⟨ht_ge0.trans ht'_gt.le, min_le_right _ _⟩, fun s hs ↦ by
      by_cases hst : s < t_star
      · exact hmem_lt s ⟨hs.1, hst⟩
      · exact hball (by
          rw [mem_ball, Real.dist_eq, abs_lt]
          have hs_le : s ≤ t_star + δ / 2 := hs.2.trans (min_le_left _ _)
          exact ⟨by linarith [not_lt.mp hst], by linarith⟩)⟩
    exact absurd (le_csSup hA_bdd ht'_A) (not_le.mpr ht'_gt)
  have hcl : γ t_star ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨η, hη, hγ_η⟩ := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := t_star)) ε hε
    set s : ℝ := max 0 (t_star - η / 2)
    have hs_mem : s ∈ Ico (0 : ℝ) t_star := ⟨le_max_left _ _, max_lt ht_pos (by linarith)⟩
    refine ⟨γ s, hmem_lt s hs_mem, ?_⟩
    rw [dist_comm]
    refine hγ_η ?_
    rw [Real.dist_eq, abs_lt]
    have h1 : t_star - η / 2 ≤ s := le_max_right _ _
    exact ⟨by linarith, by linarith [hs_mem.2]⟩
  exact ⟨t_star, ⟨ht_pos, ht_le1⟩, by rw [frontier, hΩ.interior_eq]; exact ⟨hcl, hnot_Ω⟩⟩

/-- Every geometrically uniformly convex domain `Ω` is convex. -/
theorem IsUniformlyConvexDomain.convex {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomain Ω) : Convex ℝ Ω := by
  rcases hΩ with ⟨_, hΩ_open, _, _, R, _, hfr⟩
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  by_contra hnot
  obtain ⟨t, ht, hx_fr⟩ := exists_frontier_point_on_segment hΩ_open hx₁ hnot
  obtain ⟨y₀, hy₀_eq, hΩ_sub⟩ := hfr _ hx_fr
  have hz_ball : a • x₁ + b • x₂ ∈ ball y₀ R :=
    convex_ball y₀ R (hΩ_sub hx₁) (hΩ_sub hx₂) ha hb hab
  have hpt_ball : (1 - t) • x₁ + t • (a • x₁ + b • x₂) ∈ ball y₀ R :=
    convex_ball y₀ R (hΩ_sub hx₁) hz_ball (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  rw [mem_ball, dist_eq_norm, hy₀_eq] at hpt_ball
  exact lt_irrefl R hpt_ball

/-- Uniform quadratic supporting hyperplane estimate on `closure Ω` for any
`IsUniformlyConvexDomain Ω`: at every `x₀ ∈ frontier Ω`, there exists a unit outward vector `g₀`
such that `(c / 2) * ‖x - x₀‖ ^ 2 ≤ -⟪g₀, x - x₀⟫_ℝ` for all `x ∈ closure Ω`. -/
theorem IsUniformlyConvexDomain.exists_supporting_unit_vector {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomain Ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ x₀ ∈ frontier Ω, ∃ g₀ : EuclideanSpace ℝ (Fin n),
      ‖g₀‖ = 1 ∧ ∀ x ∈ closure Ω, (c / 2) * ‖x - x₀‖ ^ 2 ≤ -⟪g₀, x - x₀⟫_ℝ := by
  obtain ⟨R, hR, hfr⟩ := hΩ.2.2.2.2
  refine ⟨R⁻¹, inv_pos.mpr hR, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨y₀, hy₀_eq, hΩ_sub⟩ := hfr x₀ hx₀
  let g₀ : EuclideanSpace ℝ (Fin n) := R⁻¹ • (x₀ - y₀)
  have hg₀_norm : ‖g₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hy₀_eq, inv_mul_cancel₀ hR.ne']
  refine ⟨g₀, hg₀_norm, fun x hx ↦ ?_⟩
  have hx_cl : x ∈ closedBall y₀ R :=
    closure_minimal (hΩ_sub.trans ball_subset_closedBall) isClosed_closedBall hx
  rw [mem_closedBall, dist_eq_norm] at hx_cl
  have hsq : ‖x - y₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - y₀)]
  have hexp : ‖x - y₀‖ ^ 2 = ‖x - x₀‖ ^ 2 + 2 * ⟪x₀ - y₀, x - x₀⟫_ℝ + R ^ 2 := by
    rw [show x - y₀ = (x - x₀) + (x₀ - y₀) by abel, norm_add_sq_real, hy₀_eq, real_inner_comm]
  have hinner : ⟪g₀, x - x₀⟫_ℝ = R⁻¹ * ⟪x₀ - y₀, x - x₀⟫_ℝ := by
    simp [g₀, real_inner_smul_left]
  have hle : ‖x - x₀‖ ^ 2 + 2 * ⟪x₀ - y₀, x - x₀⟫_ℝ ≤ 0 := by linarith
  have hmul := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * R)) hle
  have hrew : (2 * R)⁻¹ * (‖x - x₀‖ ^ 2 + 2 * ⟪x₀ - y₀, x - x₀⟫_ℝ) =
      (R⁻¹ / 2) * ‖x - x₀‖ ^ 2 + ⟪g₀, x - x₀⟫_ℝ := by
    rw [hinner]; field_simp [hR.ne']
  linarith

/-- Every `C^k` uniformly convex bounded domain (`IsUniformlyConvexDomainOfClass k Ω`) is a
geometrically uniformly convex bounded domain (`IsUniformlyConvexDomain Ω`). -/
theorem IsUniformlyConvexDomainOfClass.isUniformlyConvexDomain {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) :
    IsUniformlyConvexDomain Ω := by
  rw [isUniformlyConvexDomainOfClass_iff] at hΩ
  rcases hΩ with ⟨hn, hΩ_open, hΩ_bdd, hΩ_ne, hΩ_conv, W, ρ, c, hW_open, hcl_W, hρ_c2, _,
    hc_pos, hΩ_iff, hfr_eq, hhess_ρ⟩
  have hρ_nonpos : ∀ y ∈ closure Ω, ρ y ≤ 0 := fun y hy ↦ by
    by_cases hyΩ : y ∈ Ω
    · exact ((hΩ_iff y (hcl_W hy)).mp hyΩ).le
    · exact (hfr_eq y ⟨hy, by rwa [hΩ_open.interior_eq]⟩).1.le
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ ρ) W := by
    have heq : ∇ ρ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ ρ := by
      ext y i; simp [gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      (hρ_c2.fderiv_of_isOpen hW_open (m := 1) (by norm_num))
  have hquad : ∀ x₀ ∈ frontier Ω, ∀ x ∈ closure Ω,
      (c / 2) * ‖x - x₀‖ ^ 2 ≤ -⟪∇ ρ x₀, x - x₀⟫_ℝ := fun x₀ hx₀ x hx ↦ by
    let v : EuclideanSpace ℝ (Fin n) := x - x₀
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • v
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure Ω := fun t ht ↦ by
      rw [show γ t = (1 - t) • x₀ + t • x by dsimp [γ, v]; rw [sub_smul, one_smul, smul_sub]; abel]
      exact hΩ_conv.closure (frontier_subset_closure hx₀) hx (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦
      (((hasDerivAt_id t).smul_const v).const_add x₀).congr_deriv (one_smul ℝ v)
    let h : ℝ → ℝ := fun t ↦ ρ (γ t) - ρ x₀ - t * ⟪∇ ρ x₀, v⟫_ℝ - (c / 2) * ‖v‖ ^ 2 * t ^ 2
    let h' : ℝ → ℝ := fun t ↦ ⟪∇ ρ (γ t), v⟫_ℝ - ⟪∇ ρ x₀, v⟫_ℝ - c * ‖v‖ ^ 2 * t
    have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
      have hρ_at : DifferentiableAt ℝ ρ (γ t) :=
        (hρ_c2.contDiffAt (hW_open.mem_nhds (hcl_W (hγ_mem t ht)))).differentiableAt (by norm_num)
      have hρ_grad : HasDerivAt (fun s ↦ ρ (γ s)) (⟪∇ ρ (γ t), v⟫_ℝ) t := by
        have hcomp := hρ_at.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        rwa [← toDual_gradient, toDual_apply_apply] at hcomp
      have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ ρ x₀, v⟫_ℝ) (⟪∇ ρ x₀, v⟫_ℝ) t := by
        simpa using (hasDerivAt_id t).mul_const (⟪∇ ρ x₀, v⟫_ℝ)
      have hq : HasDerivAt (fun s : ℝ ↦ (c / 2) * ‖v‖ ^ 2 * s ^ 2) (c * ‖v‖ ^ 2 * t) t :=
        ((hasDerivAt_pow 2 t).const_mul ((c / 2) * ‖v‖ ^ 2)).congr_deriv (by ring)
      exact ((hρ_grad.sub_const (ρ x₀)).sub hlin).sub hq
    have hh'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt h' (⟪fderiv ℝ (∇ ρ) (γ t) v, v⟫_ℝ - c * ‖v‖ ^ 2) t := fun t ht ↦ by
      have hg_at : DifferentiableAt ℝ (∇ ρ) (γ t) :=
        (hgrad_c1.contDiffAt (hW_open.mem_nhds (hcl_W (hγ_mem t ht)))).differentiableAt one_ne_zero
      have hg_comp : HasDerivAt (fun s ↦ ∇ ρ (γ s)) (fderiv ℝ (∇ ρ) (γ t) v) t :=
        hg_at.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have hinner : HasDerivAt (fun s ↦ ⟪∇ ρ (γ s), v⟫_ℝ) (⟪fderiv ℝ (∇ ρ) (γ t) v, v⟫_ℝ) t := by
        simpa using hg_comp.inner ℝ (hasDerivAt_const t v)
      have hlin : HasDerivAt (fun s : ℝ ↦ c * ‖v‖ ^ 2 * s) (c * ‖v‖ ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (c * ‖v‖ ^ 2)
      exact (hinner.sub_const _).sub hlin
    have hh'_mono : MonotoneOn h' (Icc (0 : ℝ) 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hh'_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hh'_deriv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht ↦ sub_nonneg.mpr (hhess_ρ (γ t) (hcl_W (hγ_mem t (interior_subset ht))) v))
    have hh_mono : MonotoneOn h (Icc (0 : ℝ) 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hh_deriv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht ↦ by
          have h0 : h' 0 = 0 := by simp [h', γ]
          rw [← h0]; exact hh'_mono (left_mem_Icc.mpr zero_le_one) (interior_subset ht)
            (interior_subset ht).1)
    have hh01 := hh_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    have hρx₀ : ρ x₀ = 0 := (hfr_eq x₀ hx₀).1
    have hρx : ρ x ≤ 0 := hρ_nonpos x hx
    simp only [h, γ, zero_smul, add_zero, one_smul, hρx₀, zero_mul, one_mul, zero_pow two_ne_zero,
      one_pow, mul_zero, mul_one, sub_zero] at hh01
    have hxv : x₀ + v = x := add_sub_cancel x₀ x
    rw [hxv] at hh01
    dsimp only [v] at hh01
    linarith
  obtain ⟨M₀, hM₀⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
    (hgrad_c1.continuousOn.mono hcl_W)
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  set R : ℝ := 4 * M / c
  have hR_pos : 0 < R := by positivity
  refine ⟨hn, hΩ_open, hΩ_bdd, hΩ_ne, R, hR_pos, fun x₀ hx₀ ↦ ?_⟩
  have hg_pos : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.mpr (hfr_eq x₀ hx₀).2
  have hg_le : ‖∇ ρ x₀‖ ≤ M :=
    (hM₀ x₀ (frontier_subset_closure hx₀)).trans (le_max_left M₀ 1)
  let ν₀ : EuclideanSpace ℝ (Fin n) := ‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀
  have hν₀_norm : ‖ν₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
  let y₀ : EuclideanSpace ℝ (Fin n) := x₀ - R • ν₀
  refine ⟨y₀, by
    dsimp only [y₀]
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hR_pos.le, hν₀_norm, mul_one],
    fun x hx ↦ ?_⟩
  have hx_ne : x ≠ x₀ := fun h ↦ by subst h; exact hx₀.2 (by rwa [hΩ_open.interior_eq])
  have hnx_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
  have hinner_le : 2 * R * ⟪ν₀, x - x₀⟫_ℝ ≤ -4 * ‖x - x₀‖ ^ 2 := by
    have h1 : -⟪ν₀, x - x₀⟫_ℝ = ‖∇ ρ x₀‖⁻¹ * (-⟪∇ ρ x₀, x - x₀⟫_ℝ) := by
      dsimp only [ν₀]
      rw [real_inner_smul_left]
      ring
    have h2 : (c / (2 * M)) * ‖x - x₀‖ ^ 2 ≤ -⟪ν₀, x - x₀⟫_ℝ := by
      rw [h1]
      calc (c / (2 * M)) * ‖x - x₀‖ ^ 2
          = M⁻¹ * ((c / 2) * ‖x - x₀‖ ^ 2) := by ring
        _ ≤ ‖∇ ρ x₀‖⁻¹ * ((c / 2) * ‖x - x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hg_pos hg_le) (by positivity)
        _ ≤ ‖∇ ρ x₀‖⁻¹ * (-⟪∇ ρ x₀, x - x₀⟫_ℝ) :=
            mul_le_mul_of_nonneg_left (hquad x₀ hx₀ x (subset_closure hx)) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * R)
    have h4 : 2 * R * ((c / (2 * M)) * ‖x - x₀‖ ^ 2) = 4 * ‖x - x₀‖ ^ 2 := by
      dsimp only [R]; field_simp [hc_pos.ne', hM_pos.ne']
    linarith
  rw [mem_ball, dist_eq_norm]
  have hexp : ‖x - y₀‖ ^ 2 = ‖x - x₀‖ ^ 2 + 2 * R * ⟪ν₀, x - x₀⟫_ℝ + R ^ 2 := by
    rw [show x - y₀ = (x - x₀) + R • ν₀ by dsimp [y₀]; abel, norm_add_sq_real,
      inner_smul_right, real_inner_comm, norm_smul, Real.norm_of_nonneg hR_pos.le, hν₀_norm,
      mul_one]
    ring
  have hlt_sq : ‖x - y₀‖ ^ 2 < R ^ 2 := by nlinarith [sq_pos_of_pos hnx_pos]
  nlinarith [norm_nonneg (x - y₀), hlt_sq]

/-- Every open Euclidean ball `ball x₀ R` (`n ≥ 1`, `R > 0`) satisfies `IsUniformlyConvexDomain`. -/
theorem isUniformlyConvexDomain_ball {n : ℕ} (hn : 0 < n) (x₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) : IsUniformlyConvexDomain (ball x₀ R) :=
  (isUniformlyConvexDomainOfClass_ball hn 2 x₀ hR).isUniformlyConvexDomain

/-- The intersection of two uniformly convex domains with nonempty intersection is uniformly convex
(covering non-`C¹` corner domains such as Euclidean lenses). -/
theorem IsUniformlyConvexDomain.inter {n : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsUniformlyConvexDomain Ω₁) (h₂ : IsUniformlyConvexDomain Ω₂)
    (hne : (Ω₁ ∩ Ω₂).Nonempty) : IsUniformlyConvexDomain (Ω₁ ∩ Ω₂) := by
  obtain ⟨R₁, hR₁, hfr₁⟩ := h₁.2.2.2.2
  obtain ⟨R₂, hR₂, hfr₂⟩ := h₂.2.2.2.2
  set R : ℝ := max R₁ R₂
  have hR : 0 < R := lt_max_of_lt_left hR₁
  have henlarge : ∀ {z x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}, 0 < r → r ≤ R →
      ‖x₀ - z‖ = r → ball z r ⊆ ball (x₀ - R • (r⁻¹ • (x₀ - z))) R ∧
        ‖x₀ - (x₀ - R • (r⁻¹ • (x₀ - z)))‖ = R := by
    intro z x₀ r hr hrR hxz
    let ν : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x₀ - z)
    have hν : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hxz, inv_mul_cancel₀ hr.ne']
    let w : EuclideanSpace ℝ (Fin n) := x₀ - R • ν
    have hrν : r • ν = x₀ - z := by
      dsimp only [ν]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hzw : z - w = (R - r) • ν := by
      rw [sub_smul, hrν]; dsimp only [w]; abel
    have hxw : x₀ - w = R • ν := by dsimp only [w]; abel
    refine ⟨fun x hx ↦ ?_, by
      rw [hxw, norm_smul, Real.norm_of_nonneg hR.le, hν, mul_one]⟩
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - w‖ = ‖(x - z) + (z - w)‖ := by abel_nf
      _ ≤ ‖x - z‖ + ‖z - w‖ := norm_add_le _ _
      _ < r + ‖(R - r) • ν‖ := by rw [hzw]; exact add_lt_add_left hx _
      _ = R := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hrR), hν, mul_one]; ring
  refine ⟨h₁.dim_pos, h₁.isOpen.inter h₂.isOpen, h₁.isBounded.subset inter_subset_left, hne,
    R, hR, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_cl₁ : x₀ ∈ closure Ω₁ := closure_mono inter_subset_left hx₀.1
  have hx₀_cl₂ : x₀ ∈ closure Ω₂ := closure_mono inter_subset_right hx₀.1
  have hnot_both : ¬ (x₀ ∈ Ω₁ ∧ x₀ ∈ Ω₂) := by
    simpa [(h₁.isOpen.inter h₂.isOpen).interior_eq] using hx₀.2
  by_cases hx₁ : x₀ ∈ Ω₁
  · have hx₂_not : x₀ ∉ Ω₂ := fun hx₂ ↦ hnot_both ⟨hx₁, hx₂⟩
    have hx₀_fr₂ : x₀ ∈ frontier Ω₂ := ⟨hx₀_cl₂, by rwa [h₂.isOpen.interior_eq]⟩
    obtain ⟨y₂, hy₂_eq, hsub₂⟩ := hfr₂ x₀ hx₀_fr₂
    obtain ⟨hb, hn_eq⟩ := henlarge hR₂ (le_max_right R₁ R₂) hy₂_eq
    exact ⟨_, hn_eq, inter_subset_right.trans (hsub₂.trans hb)⟩
  · have hx₀_fr₁ : x₀ ∈ frontier Ω₁ := ⟨hx₀_cl₁, by rwa [h₁.isOpen.interior_eq]⟩
    obtain ⟨y₁, hy₁_eq, hsub₁⟩ := hfr₁ x₀ hx₀_fr₁
    obtain ⟨hb, hn_eq⟩ := henlarge hR₁ (le_max_left R₁ R₂) hy₁_eq
    exact ⟨_, hn_eq, inter_subset_left.trans (hsub₁.trans hb)⟩

/-- Non-smooth geometric witness in `ℝ²`: the lens domain
`ball (-½ e₀) 1 ∩ ball (½ e₀) 1` (whose boundary has two non-`C¹` corner points at `(0, ±√3/2)`)
satisfies `IsUniformlyConvexDomain`. -/
theorem isUniformlyConvexDomain_lens_fin_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    IsUniformlyConvexDomain (ball (-(1 / 2 : ℝ) • e₀) 1 ∩ ball ((1 / 2 : ℝ) • e₀) 1) := by
  intro e₀
  refine (isUniformlyConvexDomain_ball (by norm_num) _ zero_lt_one).inter
    (isUniformlyConvexDomain_ball (by norm_num) _ zero_lt_one) ⟨0, ?_, ?_⟩
  · rw [mem_ball, dist_zero_left, neg_smul, norm_neg, norm_smul, PiLp.norm_single, norm_one,
      mul_one]
    norm_num
  · rw [mem_ball, dist_zero_left, norm_smul, PiLp.norm_single, norm_one, mul_one]
    norm_num

/-- Hypothesis-sharpness witness for `IsUniformlyConvexDomain`: the punctured unit disk
`ball 0 1 \ {0} ⊆ ℝ²` is open, bounded, and nonempty, yet fails `IsUniformlyConvexDomain`. -/
theorem not_isUniformlyConvexDomain_puncturedBall_fin_two :
    ¬ IsUniformlyConvexDomain ((ball (0 : EuclideanSpace ℝ (Fin 2)) 1) \ {0}) := by
  intro huc
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hp : (1 / 2 : ℝ) • e₀ ∈ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) \ {0} := by
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one]; norm_num
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [e₀] at hc
  have hm : (-(1 / 2 : ℝ)) • e₀ ∈ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) \ {0} := by
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one]; norm_num
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [e₀] at hc
  have hmid := huc.convex hp hm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h0 : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • e₀) + (1 / 2 : ℝ) • ((-(1 / 2 : ℝ)) • e₀) = 0 := by
    module
  rw [h0] at hmid
  exact hmid.2 rfl

private lemma deriv_le_slope_of_convexOn_univ {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    {t₀ t₁ d : ℝ} (hlt : t₀ < t₁) (hd : HasDerivAt g d t₀) :
    d ≤ (g t₁ - g t₀) / (t₁ - t₀) := by
  have hdt : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have hsec : ∀ θ ∈ Ioo (0 : ℝ) 1,
      (g (t₀ + θ * (t₁ - t₀)) - g t₀) / (θ * (t₁ - t₀)) ≤ (g t₁ - g t₀) / (t₁ - t₀) := by
    intro θ hθ
    have hpt : t₀ + θ * (t₁ - t₀) = (1 - θ) • t₀ + θ • t₁ := by simp [smul_eq_mul]; ring
    have hconv := hg.2 (mem_univ t₀) (mem_univ t₁) (sub_nonneg.mpr hθ.2.le) hθ.1.le
      (sub_add_cancel 1 θ)
    rw [← hpt] at hconv
    simp only [smul_eq_mul] at hconv
    have hle : g (t₀ + θ * (t₁ - t₀)) - g t₀ ≤ θ * (g t₁ - g t₀) := by linarith
    have hpos : 0 < θ * (t₁ - t₀) := mul_pos hθ.1 hdt
    rw [div_le_iff₀ hpos]
    calc g (t₀ + θ * (t₁ - t₀)) - g t₀ ≤ θ * (g t₁ - g t₀) := hle
      _ = (g t₁ - g t₀) / (t₁ - t₀) * (θ * (t₁ - t₀)) := by field_simp [hdt.ne']
  let φ : ℝ → ℝ := fun θ ↦ t₀ + θ * (t₁ - t₀)
  have hφ_deriv : HasDerivAt φ (t₁ - t₀) 0 := by
    simpa [φ] using ((hasDerivAt_id (0 : ℝ)).mul_const (t₁ - t₀)).const_add t₀
  have hφ0 : φ 0 = t₀ := by simp [φ]
  have hgφ : HasDerivAt (g ∘ φ) (d * (t₁ - t₀)) 0 :=
    (hφ0 ▸ hd).comp (0 : ℝ) hφ_deriv
  have hsl : Tendsto (fun θ : ℝ ↦ (g (t₀ + θ * (t₁ - t₀)) - g t₀) / (θ * (t₁ - t₀)))
      (𝓝[>] 0) (𝓝 d) := by
    have hlim := (hgφ.tendsto_slope_zero_right).mul_const (t₁ - t₀)⁻¹
    rw [mul_inv_cancel_right₀ hdt.ne'] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    simp only [Function.comp_apply, φ, zero_add, zero_mul, add_zero, smul_eq_mul, inv_eq_one_div]
    field_simp [hdt.ne', hθ.ne']
  exact le_of_tendsto hsl (eventually_nhdsWithin_iff.mpr
    (Filter.eventually_of_mem (Iio_mem_nhds zero_lt_one) fun θ hθ1 hθ0 ↦ hsec θ ⟨hθ0, hθ1⟩))

private lemma slope_le_deriv_of_convexOn_univ {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    {t₀ t₁ d : ℝ} (hlt : t₀ < t₁) (hd : HasDerivAt g d t₁) :
    (g t₁ - g t₀) / (t₁ - t₀) ≤ d := by
  let g_neg : ℝ → ℝ := fun t ↦ g (-t)
  have hg_neg : ConvexOn ℝ univ g_neg := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := hg.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    simp only [g_neg, smul_eq_mul] at h ⊢
    rwa [show -(a * x + b * y) = a * -x + b * -y by ring]
  have hd_neg : HasDerivAt g_neg (-d) (-t₁) := by
    have h1 : HasDerivAt g d (- -t₁) := by simpa only [neg_neg] using hd
    have h2 : HasDerivAt (fun t : ℝ ↦ -t) (-1) (-t₁) := (hasDerivAt_id (-t₁)).neg
    exact (h1.comp (-t₁) h2).congr_deriv (by ring)
  have hle := deriv_le_slope_of_convexOn_univ hg_neg (neg_lt_neg hlt) hd_neg
  have hrew : (g_neg (-t₀) - g_neg (-t₁)) / (-t₀ - -t₁) = -((g t₁ - g t₀) / (t₁ - t₀)) := by
    dsimp only [g_neg]
    rw [neg_neg, neg_neg, show -t₀ - -t₁ = t₁ - t₀ by ring, ← neg_div, neg_sub]
  linarith

private lemma convexOn_univ_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (x v : E) :
    ConvexOn ℝ univ (fun t : ℝ ↦ f (x + t • v)) :=
  ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
    have hpt : x + (a • t₁ + b • t₂) • v = a • (x + t₁ • v) + b • (x + t₂ • v) := by
      have hab' : x = (a + b) • x := by rw [hab, one_smul]
      nth_rw 1 [hab']; simp [add_smul, smul_add, smul_smul, smul_eq_mul]; abel
    simpa only [hpt] using hf.2 trivial trivial ha hb hab⟩

private lemma inner_fderiv_gradient_nonneg_of_convexOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cd : ContDiff ℝ 2 f) (hf_conv : ConvexOn ℝ univ f)
    (x v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • v)
  let g' : ℝ → ℝ := fun t ↦ ⟪∇ f (x + t • v), v⟫_ℝ
  have hg_conv : ConvexOn ℝ univ g := convexOn_univ_line hf_conv x v
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hf_at : DifferentiableAt ℝ f (x + t • v) :=
      (hf_cd.differentiable (by norm_num)) (x + t • v)
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • v) v t :=
      (((hasDerivAt_id t).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
    have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hf_at.hasGradientAt).comp_hasDerivAt t hlin
    rw [toDual_apply_apply] at hcomp
    exact hcomp
  have hg'_mono : ∀ t > (0 : ℝ), g' 0 ≤ g' t := fun t ht ↦
    (deriv_le_slope_of_convexOn_univ hg_conv ht (hg_deriv 0)).trans
      (slope_le_deriv_of_convexOn_univ hg_conv ht (hg_deriv t))
  have hgrad_c1 : ContDiff ℝ 1 (∇ f) := by
    have heq : ∇ f = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ f := by
      ext y i; simp [gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hf_cd.fderiv_right (m := 1) (by norm_num))
  have hg'_deriv0 : HasDerivAt g' ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ 0 := by
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + s • v
    have hd : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) (γ 0)) (γ 0) :=
      (hgrad_c1.differentiable one_ne_zero (γ 0)).hasFDerivAt
    have hlin : HasDerivAt γ v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
    have hcomp : HasDerivAt (fun s ↦ ∇ f (γ s)) (fderiv ℝ (∇ f) (γ 0) v) 0 :=
      hd.comp_hasDerivAt 0 hlin
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hγ0] at hcomp
    simpa [g', γ] using hcomp.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  refine ge_of_tendsto hg'_deriv0.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hg'_mono t ht))

private lemma exists_convex_defining_envelope {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomain Ω) :
    ∃ (x_in : EuclideanSpace ℝ (Fin n)) (Ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (κ L : ℝ),
      x_in ∈ Ω ∧ 0 < κ ∧ 0 < L ∧ ConvexOn ℝ univ Ψ₀ ∧
      (∀ x z, |Ψ₀ x - Ψ₀ z| ≤ L * ‖x - z‖) ∧
      (∀ x ∈ Ω, Ψ₀ x + κ * ‖x‖ ^ 2 < 0) ∧
      (∀ x ∉ Ω, 0 ≤ Ψ₀ x + κ * ‖x‖ ^ 2) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  rcases hΩ with ⟨hn, hΩ_open, hΩ_bdd, ⟨x_in, hx_in⟩, R, hR, hfr_balls⟩
  obtain ⟨M₀, hM₀⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn continuousOn_id
  set M₁ : ℝ := max M₀ 0 + 1
  have hcl_bound : ∀ y ∈ closure Ω, ‖y‖ ≤ M₁ := fun y hy ↦ by
    have hy0 : ‖y‖ ≤ M₀ := hM₀ y hy
    exact hy0.trans ((le_max_left M₀ 0).trans (by linarith))
  have hfr_ne : (frontier Ω).Nonempty := by
    let x_out : E := (M₁ + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have hx_out_not : x_out ∉ Ω := fun hmem ↦ by
      have hle := hcl_bound x_out (subset_closure hmem)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one,
        mul_one] at hle
      linarith
    obtain ⟨t, _, hy_fr⟩ := exists_frontier_point_on_segment hΩ_open hx_in hx_out_not
    exact ⟨_, hy_fr⟩
  let cOf : E → E := fun y ↦
    if hy : y ∈ frontier Ω then Classical.choose (hfr_balls y hy) else 0
  let νOf : E → E := fun y ↦ R⁻¹ • (y - cOf y)
  have hν_spec : ∀ y ∈ frontier Ω, ‖νOf y‖ = 1 ∧
      ∀ x ∈ closure Ω, ⟪νOf y, x - y⟫_ℝ + (1 / (2 * R)) * ‖x - y‖ ^ 2 ≤ 0 := by
    intro y hy
    have hspec : ‖y - cOf y‖ = R ∧ Ω ⊆ ball (cOf y) R := by
      have hc : cOf y = Classical.choose (hfr_balls y hy) := by simp [cOf, hy]
      rw [hc]
      exact Classical.choose_spec (hfr_balls y hy)
    have hnorm : ‖νOf y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hspec.1, inv_mul_cancel₀ hR.ne']
    refine ⟨hnorm, fun x hx ↦ ?_⟩
    have hx_cl : x ∈ closedBall (cOf y) R :=
      closure_minimal (hspec.2.trans ball_subset_closedBall) isClosed_closedBall hx
    rw [mem_closedBall, dist_eq_norm] at hx_cl
    have hsq : ‖x - cOf y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - cOf y)]
    have hexp : ‖x - cOf y‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪y - cOf y, x - y⟫_ℝ + R ^ 2 := by
      rw [show x - cOf y = (x - y) + (y - cOf y) by abel, norm_add_sq_real, hspec.1,
        real_inner_comm]
    have hle : ‖x - y‖ ^ 2 + 2 * ⟪y - cOf y, x - y⟫_ℝ ≤ 0 := by linarith
    have hmul := mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * R)) hle
    have hrew : (2 * R)⁻¹ * (‖x - y‖ ^ 2 + 2 * ⟪y - cOf y, x - y⟫_ℝ) =
        ⟪νOf y, x - y⟫_ℝ + (1 / (2 * R)) * ‖x - y‖ ^ 2 := by
      simp only [νOf, real_inner_smul_left]; field_simp [hR.ne']; ring
    linarith
  set κ : ℝ := 1 / (4 * R)
  have hκ_pos : 0 < κ := by positivity
  let ℓ : E → E → ℝ := fun y x ↦
    ⟪νOf y - (2 * κ) • y, x⟫_ℝ + (κ * ‖y‖ ^ 2 - ⟪νOf y, y⟫_ℝ)
  have hℓ_quad : ∀ y x : E,
      ℓ y x + κ * ‖x‖ ^ 2 = ⟪νOf y, x - y⟫_ℝ + κ * ‖x - y‖ ^ 2 := fun y x ↦ by
    simp only [ℓ, inner_sub_left, inner_sub_right, real_inner_smul_left, norm_sub_sq_real]
    rw [real_inner_comm y x]
    ring
  set L : ℝ := 1 + 2 * κ * M₁
  have hL_pos : 0 < L := by positivity
  have hslope_le : ∀ y ∈ frontier Ω, ‖νOf y - (2 * κ) • y‖ ≤ L := fun y hy ↦ by
    calc ‖νOf y - (2 * κ) • y‖ ≤ ‖νOf y‖ + ‖(2 * κ) • y‖ := norm_sub_le _ _
      _ = 1 + 2 * κ * ‖y‖ := by
          rw [(hν_spec y hy).1, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ 1 + 2 * κ * M₁ := by
          gcongr; exact hcl_bound y (frontier_subset_closure hy)
  have hℓ_bdd : ∀ x : E, BddAbove ((fun y ↦ ℓ y x) '' frontier Ω) := fun x ↦ by
    refine ⟨L * ‖x‖ + κ * M₁ ^ 2 + M₁, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyM : ‖y‖ ≤ M₁ := hcl_bound y (frontier_subset_closure hy)
    have h1 : ⟪νOf y - (2 * κ) • y, x⟫_ℝ ≤ L * ‖x‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hslope_le y hy) (norm_nonneg x))
    have h2 : |⟪νOf y, y⟫_ℝ| ≤ M₁ := by
      calc |⟪νOf y, y⟫_ℝ| ≤ ‖νOf y‖ * ‖y‖ := abs_real_inner_le_norm _ _
        _ = ‖y‖ := by rw [(hν_spec y hy).1, one_mul]
        _ ≤ M₁ := hyM
    have h3 : ‖y‖ ^ 2 ≤ M₁ ^ 2 := by nlinarith [norm_nonneg y]
    dsimp only [ℓ]
    linarith [(abs_le.mp h2).1, mul_le_mul_of_nonneg_left h3 hκ_pos.le]
  let Ψ₀ : E → ℝ := fun x ↦ sSup ((fun y ↦ ℓ y x) '' frontier Ω)
  have hΨ₀_lip : ∀ x z : E, |Ψ₀ x - Ψ₀ z| ≤ L * ‖x - z‖ := by
    have hle_dir : ∀ x z : E, Ψ₀ x ≤ Ψ₀ z + L * ‖x - z‖ := fun x z ↦ by
      refine csSup_le (hfr_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hdiff : ℓ y x - ℓ y z ≤ L * ‖x - z‖ := by
        have heq : ℓ y x - ℓ y z = ⟪νOf y - (2 * κ) • y, x - z⟫_ℝ := by
          dsimp only [ℓ]; rw [inner_sub_right]; ring
        rw [heq]
        exact (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hslope_le y hy) (norm_nonneg _))
      have hz_le : ℓ y z ≤ Ψ₀ z := le_csSup (hℓ_bdd z) ⟨y, hy, rfl⟩
      linarith
    intro x z
    have hzx : Ψ₀ z ≤ Ψ₀ x + L * ‖x - z‖ := by rw [norm_sub_rev]; exact hle_dir z x
    rw [abs_le]
    exact ⟨by linarith, by linarith [hle_dir x z]⟩
  have hΨ₀_conv : ConvexOn ℝ univ Ψ₀ := ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
    refine csSup_le (hfr_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only [smul_eq_mul]
    have haff : ℓ y (a • x₁ + b • x₂) = a * ℓ y x₁ + b * ℓ y x₂ := by
      dsimp only [ℓ]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination (κ * ‖y‖ ^ 2 - ⟪νOf y, y⟫_ℝ) * hab.symm
    rw [haff]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup (hℓ_bdd x₁) ⟨y, hy, rfl⟩) ha)
      (mul_le_mul_of_nonneg_left (le_csSup (hℓ_bdd x₂) ⟨y, hy, rfl⟩) hb)⟩
  refine ⟨x_in, Ψ₀, κ, L, hx_in, hκ_pos, hL_pos, hΨ₀_conv, hΨ₀_lip, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hΩ_open x hx
    have hΨ_le : Ψ₀ x ≤ -κ * r ^ 2 - κ * ‖x‖ ^ 2 := by
      refine csSup_le (hfr_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hr_le : r ≤ ‖x - y‖ := by
        by_contra hlt
        have hy_mem : y ∈ Ω := hball_sub (by
          rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact not_le.mp hlt)
        exact hy.2 (by rwa [hΩ_open.interior_eq])
      have hsq_ge : r ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith
      have hspec := (hν_spec y hy).2 x (subset_closure hx)
      have h2κ : 1 / (2 * R) = 2 * κ := by dsimp only [κ]; ring
      rw [h2κ] at hspec
      have hquad := hℓ_quad y x
      nlinarith
    nlinarith [sq_pos_of_pos hr]
  · obtain ⟨t, ht, hy_fr⟩ := exists_frontier_point_on_segment hΩ_open hx_in hx
    set y0 : E := (1 - t) • x_in + t • x
    let q : E → ℝ := fun z ↦ ℓ y0 z + κ * ‖z‖ ^ 2
    have hq_conv : ConvexOn ℝ univ q := by
      have haff : ConvexOn ℝ univ (ℓ y0) := ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ hab ↦ by
        dsimp only [ℓ, smul_eq_mul]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        linear_combination (κ * ‖y0‖ ^ 2 - ⟪νOf y0, y0⟫_ℝ) * hab.symm⟩
      have hnsq : ConvexOn ℝ univ (fun z : E ↦ κ * ‖z‖ ^ 2) :=
        (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).smul hκ_pos.le
      exact haff.add hnsq
    have hq_y : q y0 = 0 := by
      dsimp only [q]
      rw [hℓ_quad, sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    have hq_in : q x_in ≤ 0 := by
      dsimp only [q]
      rw [hℓ_quad]
      have hspec := (hν_spec y0 hy_fr).2 x_in (subset_closure hx_in)
      have h2κ : 1 / (2 * R) = 2 * κ := by dsimp only [κ]; ring
      rw [h2κ] at hspec
      nlinarith [sq_nonneg ‖x_in - y0‖]
    have hcomb := hq_conv.2 (mem_univ x_in) (mem_univ x) (sub_nonneg.mpr ht.2) ht.1.le
      (sub_add_cancel 1 t)
    change q y0 ≤ (1 - t) * q x_in + t * q x at hcomb
    rw [hq_y] at hcomb
    have hnonpos : (1 - t) * q x_in ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hq_in
    have hqx_nn : 0 ≤ q x := nonneg_of_mul_nonneg_right (by linarith) ht.1
    have hle_sup : ℓ y0 x ≤ Ψ₀ x := le_csSup (hℓ_bdd x) ⟨y0, hy_fr, rfl⟩
    dsimp only [q] at hqx_nn
    linarith

private lemma convexOn_univ_normed_convolution {n : ℕ}
    {Ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ₀_cont : Continuous Ψ₀)
    (hΨ₀_conv : ConvexOn ℝ univ Ψ₀) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    ConvexOn ℝ univ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] Ψ₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [convolution_lsmul]
  have hint : ∀ z : E, Integrable (fun t : E ↦ φ.normed volume t • Ψ₀ (z - t)) volume :=
    fun z ↦ φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed hΨ₀_cont.locallyIntegrable z
  simp only [smul_eq_mul] at hint ⊢
  have hpt : ∀ t : E,
      φ.normed volume t * Ψ₀ ((a • x₁ + b • x₂) - t) ≤
        a * (φ.normed volume t * Ψ₀ (x₁ - t)) +
          b * (φ.normed volume t * Ψ₀ (x₂ - t)) := fun t ↦ by
    have harg : (a • x₁ + b • x₂) - t = a • (x₁ - t) + b • (x₂ - t) := by
      have ht : t = (a + b) • t := by rw [hab, one_smul]
      nth_rw 1 [ht]
      module
    rw [harg]
    have hconv := hΨ₀_conv.2 trivial trivial ha hb hab (x := x₁ - t) (y := x₂ - t)
    simp only [smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (φ.nonneg_normed (μ := volume) t)
    linarith
  calc ∫ t, φ.normed volume t * Ψ₀ ((a • x₁ + b • x₂) - t)
      ≤ ∫ t, (a * (φ.normed volume t * Ψ₀ (x₁ - t)) +
          b * (φ.normed volume t * Ψ₀ (x₂ - t))) :=
        integral_mono (hint _) (((hint x₁).const_mul a).add ((hint x₂).const_mul b)) hpt
    _ = a * (∫ t, φ.normed volume t * Ψ₀ (x₁ - t)) +
          b * (∫ t, φ.normed volume t * Ψ₀ (x₂ - t)) := by
        rw [integral_add ((hint x₁).const_mul a) ((hint x₂).const_mul b),
          integral_const_mul, integral_const_mul]

private lemma isUniformlyConvexDomainOfClass_sublevel_of_convexOn {n : ℕ} (hn : 0 < n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_conv : ConvexOn ℝ univ ψ)
    {κ c₀ : ℝ} (hκ_pos : 0 < κ) {x_in : EuclideanSpace ℝ (Fin n)}
    (hx_in : ψ x_in + (κ * ‖x_in‖ ^ 2 + c₀) < 0)
    (hbdd : Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin n) | ψ x + (κ * ‖x‖ ^ 2 + c₀) < 0}) :
    IsUniformlyConvexDomainOfClass ∞
      {x : EuclideanSpace ℝ (Fin n) | ψ x + (κ * ‖x‖ ^ 2 + c₀) < 0} := by
  let E := EuclideanSpace ℝ (Fin n)
  let Q : E → ℝ := fun x ↦ κ * ‖x‖ ^ 2 + c₀
  let ρ : E → ℝ := fun x ↦ ψ x + Q x
  let U : Set E := {x : E | ρ x < 0}
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    hψ_cd.add ((contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const)
  have hU_open : IsOpen U := isOpen_lt hρ_cd.continuous continuous_const
  have hρ_conv : ConvexOn ℝ univ ρ := by
    have hnsq : ConvexOn ℝ univ (fun z : E ↦ κ * ‖z‖ ^ 2) :=
      (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).smul hκ_pos.le
    exact hψ_conv.add (hnsq.add_const c₀)
  have hU_conv : Convex ℝ U := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    change ρ (a • z₁ + b • z₂) < 0
    have h1 := hρ_conv.2 trivial trivial ha hb hab (x := z₁) (y := z₂)
    simp only [smul_eq_mul] at h1
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0 hb1
      simpa [U] using hz₂
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hlt1 : a * ρ z₁ < 0 := mul_neg_of_pos_of_neg ha_pos hz₁
      have hle2 : b * ρ z₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hz₂)
      linarith
  have hQ_grad : ∀ x : E, HasGradientAt Q ((2 * κ) • x) x := fun x ↦ by
    have hsq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      have hinner : (fun z : E ↦ ‖z‖ ^ 2) = fun z ↦ ⟪z, z⟫_ℝ :=
        funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
      rw [hinner]
      refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
      ext v; simp [real_inner_comm, two_smul]
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hsq.const_mul κ).add_const c₀).congr_fderiv ?_
    ext v
    simp [toDual_apply_apply]
    ring
  have hgrad_eq : ∇ ρ = fun x ↦ ∇ ψ x + (2 * κ) • x := by
    ext x i
    have hdψ : DifferentiableAt ℝ ψ x :=
      (hψ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero x
    have hsum : HasGradientAt ρ (∇ ψ x + (2 * κ) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (HasFDerivAt.add (hasGradientAt_iff_hasFDerivAt.mp hdψ.hasGradientAt)
        (hasGradientAt_iff_hasFDerivAt.mp (hQ_grad x))).congr_fderiv ?_
      rw [map_add]
    rw [hsum.gradient]
  have hgradψ_cd : ContDiff ℝ ∞ (∇ ψ) := by
    have heq : ∇ ψ = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ ψ := by
      ext y i; simp [gradient]; rfl
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ E).symm.contDiff.of_le le_top).comp
      (hψ_cd.fderiv_right (m := ∞) (by simp))
  rw [isUniformlyConvexDomainOfClass_iff]
  refine ⟨hn, hU_open, hbdd, ⟨x_in, hx_in⟩, hU_conv, univ, ρ, 2 * κ, isOpen_univ,
    subset_univ _, (hρ_cd.of_le (by norm_num)).contDiffOn, hρ_cd.contDiffOn, by positivity,
    fun x _ ↦ Iff.rfl, fun x hx ↦ ?_, fun x _ v ↦ ?_⟩
  · have hsub_le : U ⊆ {z : E | ρ z ≤ 0} := fun _ (hz : ρ _ < 0) ↦ hz.le
    have hle0 : ρ x ≤ 0 :=
      closure_minimal hsub_le (isClosed_le hρ_cd.continuous continuous_const) hx.1
    have hge0 : 0 ≤ ρ x := not_lt.mp (show x ∉ U by
      have hnot := hx.2; rwa [hU_open.interior_eq] at hnot)
    have hρ0 : ρ x = 0 := le_antisymm hle0 hge0
    refine ⟨hρ0, fun hg0 ↦ ?_⟩
    let γ : ℝ → E := fun t ↦ x + t • (x_in - x)
    let g : ℝ → ℝ := fun t ↦ ρ (γ t)
    have hg_conv : ConvexOn ℝ univ g := convexOn_univ_line hρ_conv x (x_in - x)
    have hg_deriv0 : HasDerivAt g 0 0 := by
      have hd : DifferentiableAt ℝ ρ (γ 0) :=
        (hρ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero (γ 0)
      have hlin : HasDerivAt γ (x_in - x) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (x_in - x)).const_add x).congr_deriv (one_smul ℝ _)
      have hcomp := hd.hasFDerivAt.comp_hasDerivAt 0 hlin
      rwa [← toDual_gradient, toDual_apply_apply, show γ 0 = x by simp [γ], hg0,
        inner_zero_left] at hcomp
    have hsec := deriv_le_slope_of_convexOn_univ hg_conv zero_lt_one hg_deriv0
    have hg0_val : g 0 = 0 := by simp [g, γ, hρ0]
    have hg1_val : g 1 = ρ x_in := by simp [g, γ]
    rw [hg0_val, hg1_val, sub_zero, sub_zero, div_one] at hsec
    linarith
  · have hdψ : HasFDerivAt (∇ ψ) (fderiv ℝ (∇ ψ) x) x :=
      ((hgradψ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero
        x).hasFDerivAt
    have hdQ : HasFDerivAt (fun z : E ↦ (2 * κ) • z) ((2 * κ) • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul (2 * κ)
    have hdf : fderiv ℝ (∇ ρ) x =
        fderiv ℝ (∇ ψ) x + (2 * κ) • ContinuousLinearMap.id ℝ E := by
      rw [hgrad_eq]; exact (hdψ.add hdQ).fderiv
    rw [hdf, add_apply, smul_apply, id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hnn := inner_fderiv_gradient_nonneg_of_convexOn
      (hψ_cd.of_le (by norm_num)) hψ_conv x v
    linarith

/-- **Smooth (`C^∞`) interior exhaustion of a geometrically uniformly convex bounded domain**:
every `IsUniformlyConvexDomain Ω` admits a sequence `Ω_seq : ℕ → Set (EuclideanSpace ℝ (Fin n))`
of `C^∞` uniformly convex bounded domains (`IsUniformlyConvexDomainOfClass ∞ (Ω_seq k)`) with
`closure (Ω_seq k) ⊆ Ω` exhausting every compact subset `K ⊆ Ω`. -/
theorem IsUniformlyConvexDomain.exists_smooth_exhaustion {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomain Ω) :
    ∃ Ω_seq : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ k, IsUniformlyConvexDomainOfClass ∞ (Ω_seq k)) ∧
      (∀ k, closure (Ω_seq k) ⊆ Ω) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
        ∃ N : ℕ, ∀ k ≥ N, K ⊆ Ω_seq k) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn : 0 < n := hΩ.dim_pos
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.isBounded
  obtain ⟨x_in, Ψ₀, κ, L, hx_in, hκ_pos, hL_pos, hΨ₀_conv, hΨ₀_lip,
    hΦ_neg_of_mem, hΦ_nonneg_of_not_mem⟩ := exists_convex_defining_envelope hΩ
  have hΨ₀_cont : Continuous Ψ₀ :=
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x z ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL_pos.le]
      exact hΨ₀_lip x z).continuous
  let Φ : E → ℝ := fun x ↦ Ψ₀ x + κ * ‖x‖ ^ 2
  have hΦ_cont : Continuous Φ := hΨ₀_cont.add (continuous_const.mul (continuous_norm.pow 2))
  have hΦ_in_neg : Φ x_in < 0 := hΦ_neg_of_mem x_in hx_in
  set δ₀ : ℝ := (-Φ x_in) / (2 * (2 * L + 1))
  have hδ₀_pos : 0 < δ₀ := div_pos (neg_pos.mpr hΦ_in_neg) (by positivity)
  let δ_seq : ℕ → ℝ := fun k ↦ δ₀ / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ_seq k := fun k ↦ div_pos hδ₀_pos (by positivity)
  have hδ_le : ∀ k, δ_seq k ≤ δ₀ := fun k ↦
    div_le_self hδ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let bumpOf : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨δ_seq k / 2, δ_seq k, half_pos (hδ_pos k), half_lt_self (hδ_pos k)⟩
  let Ψ_moll : ℕ → E → ℝ := fun k ↦ (bumpOf k).normed volume ⋆[lsmul ℝ ℝ, volume] Ψ₀
  let ρ_seq : ℕ → E → ℝ := fun k x ↦ Ψ_moll k x + (κ * ‖x‖ ^ 2 + (L + 1) * δ_seq k)
  let Ω_seq : ℕ → Set E := fun k ↦ {x : E | ρ_seq k x < 0}
  have hΨ_moll_cd : ∀ k, ContDiff ℝ ∞ (Ψ_moll k) := fun k ↦
    (bumpOf k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (bumpOf k).contDiff_normed hΨ₀_cont.locallyIntegrable
  have hΨ_moll_dist : ∀ k (x : E), |Ψ_moll k x - Ψ₀ x| ≤ L * δ_seq k := fun k x ↦ by
    have hd := (bumpOf k).dist_normed_convolution_le (μ := volume) hΨ₀_cont.aestronglyMeasurable
      (x₀ := x) (ε := L * δ_seq k) fun y hy ↦ by
        rw [Real.dist_eq]
        refine (hΨ₀_lip y x).trans ?_
        gcongr
        exact (mem_ball.mp hy).le
    simpa [Ψ_moll, Real.dist_eq] using hd
  have hρ_bounds : ∀ k (x : E),
      Φ x + δ_seq k ≤ ρ_seq k x ∧ ρ_seq k x ≤ Φ x + (2 * L + 1) * δ_seq k := fun k x ↦ by
    have hd := abs_le.mp (hΨ_moll_dist k x)
    dsimp only [ρ_seq, Φ]
    exact ⟨by linarith, by linarith⟩
  have hcl_sub : ∀ k, closure (Ω_seq k) ⊆ Ω := fun k x hx ↦ by
    have hρ_cont : Continuous (ρ_seq k) :=
      (hΨ_moll_cd k).continuous.add
        ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)
    have hsub : Ω_seq k ⊆ {z : E | ρ_seq k z ≤ 0} := fun _ (hz : ρ_seq k _ < 0) ↦ hz.le
    have hle0 : ρ_seq k x ≤ 0 :=
      closure_minimal hsub (isClosed_le hρ_cont continuous_const) hx
    have hΦ_lt : Φ x < 0 := by linarith [(hρ_bounds k x).1, hδ_pos k]
    by_contra hnot
    linarith [hΦ_nonneg_of_not_mem x hnot]
  refine ⟨Ω_seq, fun k ↦ ?_, hcl_sub, fun K hK_comp hK_sub ↦ ?_⟩
  · have hx_in_k : ρ_seq k x_in < 0 := by
      have hle := (hρ_bounds k x_in).2
      have hδ_le0 := hδ_le k
      have hmul : (2 * L + 1) * δ_seq k ≤ (-Φ x_in) / 2 := by
        calc (2 * L + 1) * δ_seq k ≤ (2 * L + 1) * δ₀ :=
              mul_le_mul_of_nonneg_left hδ_le0 (by positivity)
          _ = (-Φ x_in) / 2 := by dsimp only [δ₀]; field_simp [(by positivity : (2 * L + 1) ≠ 0)]
      linarith
    exact isUniformlyConvexDomainOfClass_sublevel_of_convexOn hn (hΨ_moll_cd k)
      (convexOn_univ_normed_convolution hΨ₀_cont hΨ₀_conv (bumpOf k)) hκ_pos hx_in_k
      (hΩ_bdd.subset (subset_closure.trans (hcl_sub k)))
  · rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · exact ⟨0, fun _ _ ↦ empty_subset _⟩
    · obtain ⟨x_max, hx_max, hΦ_le⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_cont.continuousOn
      have hmax_neg : Φ x_max < 0 := hΦ_neg_of_mem x_max (hK_sub hx_max)
      obtain ⟨N, hN⟩ := exists_nat_gt ((2 * L + 1) * δ₀ / (-Φ x_max))
      refine ⟨N, fun k hk x hxK ↦ ?_⟩
      change ρ_seq k x < 0
      have hΦx : Φ x ≤ Φ x_max := hΦ_le hxK
      have hlt_neg : (2 * L + 1) * δ_seq k < -Φ x_max := by
        have hk_gt : (2 * L + 1) * δ₀ / (-Φ x_max) < (k : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
        have hpos_neg : 0 < -Φ x_max := neg_pos.mpr hmax_neg
        have h1 : (2 * L + 1) * δ₀ < ((k : ℝ) + 1) * (-Φ x_max) :=
          (div_lt_iff₀ hpos_neg).mp hk_gt
        dsimp only [δ_seq]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        linarith
      linarith [(hρ_bounds k x).2]

end GeometricUniformlyConvexDomains

/-! ### 2. Compact `C²` Convolution Approximation -/

section CompactC2Approx

/-- **Compact `C²` mollification with local `C¹` and `C²` norm preservation**: given an open set
`Ω ⊆ ℝⁿ`, a compact subset `C ⊆ Ω`, a `C²` function `ψ` on `Ω`, an error tolerance `ε > 0`, and a
ball radius `r > 0`, there exists a globally smooth (`C^∞`) function `g : ℝⁿ → ℝ` that
approximates `ψ` uniformly within `ε` on `C` and preserves every local `closedBall x r` upper bound
on `‖∇ ψ‖` and `‖iteratedFDeriv ℝ 2 ψ‖` at each `x ∈ C`. -/
theorem exists_contDiff_c2_approx_on_compact {n : ℕ}
    {Ω C : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hC : IsCompact C) (hC_sub : C ⊆ Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ g ∧
      (∀ x ∈ C, |g x - ψ x| < ε) ∧
      (∀ x ∈ C, ∀ {B₁ : ℝ}, 0 ≤ B₁ →
        (∀ z ∈ closedBall x r, ‖∇ ψ z‖ ≤ B₁) → ‖∇ g x‖ ≤ B₁) ∧
      (∀ x ∈ C, ∀ {B₂ : ℝ}, 0 ≤ B₂ →
        (∀ z ∈ closedBall x r, ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ B₂) →
          ‖iteratedFDeriv ℝ 2 g x‖ ≤ B₂) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨η, hη, hK_sub⟩ := hC.exists_cthickening_subset_open hΩ hC_sub
  let K : Set E := Metric.cthickening η C
  have hK : IsCompact K := hC.cthickening
  have hψ' : ContDiffOn ℝ ((2 : ℕ∞) : WithTop ℕ∞) ψ Ω := hψ
  obtain ⟨f, hf, hfc, -, -, hf_eq⟩ :=
    hψ'.exists_contDiff_eventuallyEq_on_isCompact hK hΩ hK_sub
  have hf_uc : UniformContinuous f := hfc.uniformContinuous_of_continuous hf.continuous
  obtain ⟨δ, hδ, hf_δ⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε / 2) (half_pos hε)
  set σ : ℝ := min (min η r) δ
  have hσ_pos : 0 < σ := lt_min (lt_min hη hr) hδ
  have hσ_η : σ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hσ_r : σ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hσ_δ : σ ≤ δ := min_le_right _ _
  let φ : ContDiffBump (0 : E) := ⟨σ / 2, σ, half_pos hσ_pos, half_lt_self hσ_pos⟩
  let g : E → ℝ := φ.normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hg_cd : ContDiff ℝ ∞ g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      φ.contDiff_normed hf.continuous.locallyIntegrable
  have hz_mem_K : ∀ {x z : E}, x ∈ C → z ∈ ball x σ → z ∈ K := fun hx hz ↦
    mem_cthickening_of_dist_le _ _ η C hx ((mem_ball.mp hz).le.trans hσ_η)
  refine ⟨g, hg_cd, ?_, ?_, ?_⟩
  · intro x hx
    have hxK : x ∈ K := hz_mem_K hx (mem_ball_self hσ_pos)
    have hfx : f x = ψ x := (hf_eq x hxK).eq_of_nhds
    have hd : dist (g x) (f x) ≤ ε / 2 :=
      φ.dist_normed_convolution_le (μ := volume) hf.continuous.aestronglyMeasurable
        fun z hz ↦ (hf_δ ((mem_ball.mp hz).trans_le hσ_δ)).le
    rw [← hfx, ← Real.dist_eq]
    exact hd.trans_lt (half_lt_self hε)
  · intro x hx B₁ _ hB₁
    have hg_d1 : iteratedFDeriv ℝ 1 g =
        φ.normed volume ⋆[lsmul ℝ ℝ, volume] iteratedFDeriv ℝ 1 f :=
      hfc.iteratedFDeriv_normed_convolution hf φ (by norm_num)
    have hnorm_grad : ∀ (h : E → ℝ) (y : E), ‖∇ h y‖ = ‖iteratedFDeriv ℝ 1 h y‖ := fun h y ↦ by
      rw [gradient, LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one]
    rw [hnorm_grad g x, hg_d1]
    refine MeasureTheory.norm_convolution_lsmul_le_of_forall_norm_le
      (φ.support_normed_eq (μ := volume)).subset φ.nonneg_normed
      (φ.integral_normed (μ := volume)) fun z hz ↦ ?_
    have hz_eq : iteratedFDeriv ℝ 1 f z = iteratedFDeriv ℝ 1 ψ z :=
      ((hf_eq z (hz_mem_K hx hz)).iteratedFDeriv ℝ 1).eq_of_nhds
    rw [hz_eq, ← hnorm_grad ψ z]
    exact hB₁ z (ball_subset_closedBall (ball_subset_ball hσ_r hz))
  · intro x hx B₂ _ hB₂
    have hg_d2 : iteratedFDeriv ℝ 2 g =
        φ.normed volume ⋆[lsmul ℝ ℝ, volume] iteratedFDeriv ℝ 2 f :=
      hfc.iteratedFDeriv_normed_convolution hf φ le_rfl
    rw [hg_d2]
    refine MeasureTheory.norm_convolution_lsmul_le_of_forall_norm_le
      (φ.support_normed_eq (μ := volume)).subset φ.nonneg_normed
      (φ.integral_normed (μ := volume)) fun z hz ↦ ?_
    have hz_eq : iteratedFDeriv ℝ 2 f z = iteratedFDeriv ℝ 2 ψ z :=
      ((hf_eq z (hz_mem_K hx hz)).iteratedFDeriv ℝ 2).eq_of_nhds
    rw [hz_eq]
    exact hB₂ z (ball_subset_closedBall (ball_subset_ball hσ_r hz))

end CompactC2Approx

end PaperLib.PDE
