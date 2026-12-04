/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FreeBoundary.AnnularDomain
public import PaperLib.Analysis.FreeBoundary.AnnularHarmonicProblems
public import PaperLib.Analysis.PDE.HarmonicCauchyUniqueness

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Overdetermined Annular Harmonic Boundary Value Problems

Identifiability and qualitative positivity properties for the overdetermined annular harmonic
problem on `D \ closure ω` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), proved under standard Lean
axioms:

1. **Overdetermined annular solution predicate** (`EllipticPDE.IsOverdeterminedAnnularSol`):
   `u` is harmonic on `D \ closure ω`, admits continuous gradient extension `grad_u` on
   `closure (D \ closure ω)`, vanishes on the inner boundary `frontier ω`, and satisfies both
   `u = f` and outward normal flux `⟪grad_u, ν_D⟫_ℝ = g` on the outer boundary `frontier D`.
2. **Bourgeois–Dardé identifiability theorem** (`EllipticPDE.annular_bourgeois_darde_uniqueness`):
   for `C¹` inclusions `ω₁, ω₂` inside a bounded `C¹` domain `D` (`closure ωᵢ ⊆ D`,
   connected annular regions `D \ closure ωᵢ`) admitting overdetermined solutions `(u₁, grad_u₁)`
   and `(u₂, grad_u₂)` for the same nontrivial Cauchy pair `(f, g) ≠ (0, 0)` on `frontier D`,
   `ω₁ = ω₂` and `(u₁, grad_u₁) = (u₂, grad_u₂)` on `closure (D \ closure ω₁)` (without assuming
   connectivity of `D \ (closure ω₁ ∪ closure ω₂)`).
3. **Hopf boundary-point lemma for continuous-up-to-closure gradients**
   (`EllipticPDE.hopf_grad_pos_of_harmonicOnNhd_of_lt_closedBall`,
   `EllipticPDE.hopf_grad_neg_of_harmonicOnNhd_of_gt_closedBall`) and **positivity from outer
   Neumann data** (`EllipticPDE.annular_nonneg_of_neumann_nonneg`,
   `EllipticPDE.annular_pos_of_neumann_pos`): on a connected `C^{1,1}`/`C¹` annular domain,
   nonnegative (resp. strictly positive) outer normal flux `⟪grad_u, ν_D⟫_ℝ` forces `u ≥ 0`
   (resp. `u > 0`) in `D \ closure ω`.
4. **Positivity and boundary gradient norm identity**
   (`EllipticPDE.overdetermined_annular_pos_grad_norm`,
   `EllipticPDE.overdetermined_annular_pos_grad_norm_strict`):
   when `f ≥ 0` on `frontier D` and `f x₀ > 0` at some outer boundary point, a solution satisfies
   `u > 0` on `D \ closure ω`, `0 ≤ ⟪grad_u, ν_ω⟫_ℝ` on `frontier ω` (and strictly
   `0 < ⟪grad_u, ν_ω⟫_ℝ` when `ω` is `C^{1,1}`), and
   `‖grad_u x‖ = ⟪grad_u x, ν_ω x⟫_ℝ` for every `x ∈ frontier ω`.

## Main declarations

* `EllipticPDE.IsOverdeterminedAnnularSol`, `EllipticPDE.isOverdeterminedAnnularSol_def`,
  `EllipticPDE.isOverdeterminedAnnularSol_iff`
* `EllipticPDE.annular_bourgeois_darde_uniqueness`
* `EllipticPDE.hopf_grad_pos_of_harmonicOnNhd_of_lt_closedBall`
* `EllipticPDE.hopf_grad_neg_of_harmonicOnNhd_of_gt_closedBall`
* `EllipticPDE.harmonicOnNhd_pos_of_frontier_nonneg_of_outer_pos`
* `EllipticPDE.annular_nonneg_of_neumann_nonneg`, `EllipticPDE.annular_pos_of_neumann_pos`
* `EllipticPDE.overdetermined_annular_pos_grad_norm`
* `EllipticPDE.overdetermined_annular_pos_grad_norm_strict`
* `EllipticPDE.exists_overdetermined_annular_concentricBalls2D`
* `EllipticPDE.not_isOverdeterminedAnnularSol_const_one`

## References

* L. Bourgeois and J. Dardé, *A quasi-reversibility approach to solve the inverse obstacle
  problem*, Inverse Problems and Imaging 4 (2010), 351–377.
* V. Isakov, *Inverse Problems for Partial Differential Equations*, 2nd ed., Springer, 2006.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Overdetermined annular boundary value problem -/

section OverdeterminedProblem

/-- Predicate stating that `(u, grad_u)` solves the overdetermined annular harmonic problem on
`D \ closure ω` with homogeneous Dirichlet datum `u = 0` on `frontier ω`, Dirichlet datum `u = f`
on `frontier D`, and outward normal flux `⟪grad_u x, ν_D x⟫_ℝ = g x` on `frontier D`. -/
def IsOverdeterminedAnnularSol {n : ℕ} (hn : 0 < n)
    (D ω : Set (EuclideanSpace ℝ (Fin n)))
    (f g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsAnnularDirichletSol hn D ω f u grad_u ∧
  IsAnnularMixedNeumannSol hn D ω g u grad_u

/-- Unfolding equality for `EllipticPDE.IsOverdeterminedAnnularSol`. -/
theorem isOverdeterminedAnnularSol_def {n : ℕ} (hn : 0 < n)
    (D ω : Set (EuclideanSpace ℝ (Fin n)))
    (f g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsOverdeterminedAnnularSol hn D ω f g u grad_u =
      (IsAnnularDirichletSol hn D ω f u grad_u ∧
      IsAnnularMixedNeumannSol hn D ω g u grad_u) := by
  rw [IsOverdeterminedAnnularSol]

/-- Logical equivalence characterization of `EllipticPDE.IsOverdeterminedAnnularSol`. -/
@[simp]
theorem isOverdeterminedAnnularSol_iff {n : ℕ} (hn : 0 < n)
    (D ω : Set (EuclideanSpace ℝ (Fin n)))
    (f g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsOverdeterminedAnnularSol hn D ω f g u grad_u ↔
      IsAnnularDirichletSol hn D ω f u grad_u ∧
      IsAnnularMixedNeumannSol hn D ω g u grad_u := by
  rw [IsOverdeterminedAnnularSol]

section Projections

variable {n : ℕ} {hn : 0 < n} {D ω : Set (EuclideanSpace ℝ (Fin n))}
  {f g u : EuclideanSpace ℝ (Fin n) → ℝ}
  {grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Harmonicity projection of `IsOverdeterminedAnnularSol`. -/
theorem IsOverdeterminedAnnularSol.harmonicOnNhd
    (h : IsOverdeterminedAnnularSol hn D ω f g u grad_u) :
    HarmonicOnNhd u (D \ closure ω) :=
  ((isOverdeterminedAnnularSol_iff hn D ω f g u grad_u).mp h).1.harmonicOnNhd

/-- Continuous-gradient-on-closure projection of `IsOverdeterminedAnnularSol`. -/
theorem IsOverdeterminedAnnularSol.hasContinuousGradOnClosure
    (h : IsOverdeterminedAnnularSol hn D ω f g u grad_u) :
    HasContinuousGradOnClosure (D \ closure ω) u grad_u :=
  ((isOverdeterminedAnnularSol_iff hn D ω f g u grad_u).mp h).1.hasContinuousGradOnClosure

/-- Inner homogeneous Dirichlet condition `u = 0` on `frontier ω`. -/
theorem IsOverdeterminedAnnularSol.eq_zero_on_frontier_inner
    (h : IsOverdeterminedAnnularSol hn D ω f g u grad_u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier ω) :
    u x = 0 :=
  ((isOverdeterminedAnnularSol_iff hn D ω f g u grad_u).mp h).1.eq_zero_on_frontier_inner hx

/-- Outer Dirichlet condition `u = f` on `frontier D`. -/
theorem IsOverdeterminedAnnularSol.eq_on_frontier_outer
    (h : IsOverdeterminedAnnularSol hn D ω f g u grad_u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier D) :
    u x = f x :=
  ((isOverdeterminedAnnularSol_iff hn D ω f g u grad_u).mp h).1.eq_on_frontier_outer hx

/-- Outer outward Neumann condition `⟪grad_u x, ν_D x⟫_ℝ = g x` on `frontier D`. -/
theorem IsOverdeterminedAnnularSol.normalDeriv_eq_on_frontier_outer
    (h : IsOverdeterminedAnnularSol hn D ω f g u grad_u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier D) :
    ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn D x⟫_ℝ = g x :=
  ((isOverdeterminedAnnularSol_iff hn D ω f g u grad_u).mp h).2.normalDeriv_eq_on_frontier_outer hx

end Projections

end OverdeterminedProblem

/-! ### Section 2: Bourgeois–Dardé identifiability for overdetermined inclusions -/

section BourgeoisDarde

private lemma nontrivial_euclidean {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp at h0⟩⟩

private lemma interior_closure_sdiff_closure_sub {n : ℕ} {hn : 0 < n}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (hD : IsC1Domain hn D) (hω : IsOpen ω) :
    interior (closure (D \ closure ω)) ⊆ D \ closure ω := by
  intro x hx
  have hxD : x ∈ D := by
    rw [← hD.interior_closure_eq]
    exact interior_mono (closure_mono Set.sdiff_subset) hx
  have hsub_compl : closure (D \ closure ω) ⊆ ωᶜ :=
    closure_minimal (fun _ hy hωy ↦ hy.2 (subset_closure hωy)) hω.isClosed_compl
  refine ⟨hxD, fun hcl ↦ ?_⟩
  obtain ⟨y, hy_int, hy_ω⟩ :=
    _root_.mem_closure_iff.mp hcl (interior (closure (D \ closure ω))) isOpen_interior hx
  exact hsub_compl (interior_subset hy_int) hy_ω

private lemma frontier_closure_sdiff_closure_sub {n : ℕ}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) :
    frontier (closure (D \ closure ω)) ⊆ frontier (D \ closure ω) := by
  have hopen : IsOpen (D \ closure ω) := hD.sdiff isClosed_closure
  intro x hx
  rw [frontier, closure_closure] at hx
  rw [frontier, hopen.interior_eq]
  exact ⟨hx.1, fun hxΩ ↦ hx.2 (interior_maximal subset_closure hopen hxΩ)⟩

private lemma frontier_nonempty_of_isC1Domain {n : ℕ} {hn : 0 < n}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsC1Domain hn D) :
    (frontier D).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hcl_eq : closure D = D := by
    rw [closure_eq_interior_union_frontier, hD.isOpen.interior_eq, hempty, union_empty]
  rcases isClopen_iff.mp ⟨by rw [← closure_eq_iff_isClosed]; exact hcl_eq, hD.isOpen⟩ with
    h0 | huniv
  · exact hD.nonempty.ne_empty h0
  · exact TauCeti.PDE.not_isC1Domain_univ hn (huniv ▸ hD)

private lemma frontier_sdiff_closed_subset_frontier_union_frontier {E : Type*} [TopologicalSpace E]
    (A B : Set E) (hA : IsOpen A) (hB : IsClosed B) :
    frontier (A \ B) ⊆ frontier A ∪ frontier B := by
  intro x hx
  have hopen : IsOpen (A \ B) := hA.sdiff hB
  rw [frontier, hopen.interior_eq] at hx
  have hcl_sub_A : closure (A \ B) ⊆ closure A := closure_mono Set.sdiff_subset
  by_cases hxA : x ∈ A
  · right
    refine ⟨?_, ?_⟩
    · rw [hB.closure_eq]
      by_contra hxnotB
      exact hx.2 ⟨hxA, hxnotB⟩
    · intro hxintB
      have hnot_cl : x ∉ closure (A \ B) := by
        intro hcl
        obtain ⟨y, hy1, hy2⟩ := _root_.mem_closure_iff.mp hcl (interior B) isOpen_interior hxintB
        exact hy2.2 (interior_subset hy1)
      exact hnot_cl hx.1
  · left
    exact ⟨hcl_sub_A hx.1, by rwa [hA.interior_eq]⟩

private lemma isPreconnected_ball_inter_posCoord {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hc0 : c ⟨0, hn⟩ = 0) :
    ∃ qz : EuclideanSpace ℝ (Fin n),
      qz ∈ ball c r ∧ 0 < qz ⟨0, hn⟩ ∧
      IsPreconnected (ball c r ∩ {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨0, hn⟩}) := by
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1
  let qz : EuclideanSpace ℝ (Fin n) := c + (r / 2) • e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hqz_ball : qz ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, show qz - c = (r / 2) • e0 from add_sub_cancel_left _ _,
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2), he0_norm, mul_one]
    exact half_lt_self hr
  have hqz_coord : 0 < qz ⟨0, hn⟩ := by
    have hqeq : qz ⟨0, hn⟩ = r / 2 := by
      simp [qz, e0, hc0]
    rw [hqeq]
    exact half_pos hr
  have hseg_sub : ∀ q ∈ ball c r ∩ {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨0, hn⟩},
      ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • qz + t • q ∈
        ball c r ∩ {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨0, hn⟩} := by
    intro q ⟨hq_ball, hq_coord⟩ t ht
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm] at hq_ball hqz_ball ⊢
      have hdiff : ((1 - t) • qz + t • q) - c =
          (1 - t) • (qz - c) + t • (q - c) := by
        have hsum : (1 - t) • c + t • c = c := by
          rw [← add_smul, sub_add_cancel, one_smul]
        rw [smul_sub, smul_sub, ← add_sub_add_comm, hsum]
      have htri : ‖((1 - t) • qz + t • q) - c‖ ≤
          ‖(1 - t) • (qz - c)‖ + ‖t • (q - c)‖ := by
        rw [hdiff]; exact norm_add_le _ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg ht.1] at htri
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · linarith
      · have h1 : (1 - t) * ‖qz - c‖ ≤ (1 - t) * r :=
          mul_le_mul_of_nonneg_left hqz_ball.le (sub_nonneg.mpr ht.2)
        have h2 : t * ‖q - c‖ < t * r := mul_lt_mul_of_pos_left hq_ball ht_pos
        linarith
    · change 0 < ((1 - t) • qz + t • q) ⟨0, hn⟩
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hqz_coord.le)
          (mul_pos ht_pos hq_coord)
  refine ⟨qz, hqz_ball, hqz_coord, ?_⟩
  rw [isPreconnected_closed_iff]
  intro T₁ T₂ hT₁ hT₂ hsub ⟨q₁, hq₁H, hq₁T₁⟩ ⟨q₂, hq₂H, hq₂T₂⟩
  have hseg_conn : ∀ q : EuclideanSpace ℝ (Fin n),
      IsPreconnected ((fun t : ℝ ↦ (1 - t) • qz + t • q) '' Icc 0 1) := fun q ↦
    isPreconnected_Icc.image _
      ((((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn)
  rcases hsub ⟨hqz_ball, hqz_coord⟩ with hqzT₁ | hqzT₂
  · have hS_sub : (fun t : ℝ ↦ (1 - t) • qz + t • q₂) '' Icc 0 1 ⊆ T₁ ∪ T₂ :=
      fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hsub (hseg_sub q₂ hq₂H t ht)
    have hne₁ : ((fun t : ℝ ↦ (1 - t) • qz + t • q₂) '' Icc 0 1 ∩ T₁).Nonempty :=
      ⟨qz, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, hqzT₁⟩
    have hne₂ : ((fun t : ℝ ↦ (1 - t) • qz + t • q₂) '' Icc 0 1 ∩ T₂).Nonempty :=
      ⟨q₂, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, hq₂T₂⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hp₁, hp₂⟩ :=
      (isPreconnected_closed_iff.mp (hseg_conn q₂)) T₁ T₂ hT₁ hT₂ hS_sub hne₁ hne₂
    exact ⟨_, hseg_sub q₂ hq₂H t ht, hp₁, hp₂⟩
  · have hS_sub : (fun t : ℝ ↦ (1 - t) • qz + t • q₁) '' Icc 0 1 ⊆ T₁ ∪ T₂ :=
      fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hsub (hseg_sub q₁ hq₁H t ht)
    have hne₁ : ((fun t : ℝ ↦ (1 - t) • qz + t • q₁) '' Icc 0 1 ∩ T₁).Nonempty :=
      ⟨q₁, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, hq₁T₁⟩
    have hne₂ : ((fun t : ℝ ↦ (1 - t) • qz + t • q₁) '' Icc 0 1 ∩ T₂).Nonempty :=
      ⟨qz, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, hqzT₂⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hp₁, hp₂⟩ :=
      (isPreconnected_closed_iff.mp (hseg_conn q₁)) T₁ T₂ hT₁ hT₂ hS_sub hne₁ hne₂
    exact ⟨_, hseg_sub q₁ hq₁H t ht, hp₁, hp₂⟩

private lemma chart_inter_domain_eq_image {n : ℕ} (hn : 0 < n)
    {D K U₀ V₀ : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨVU₀ : MapsTo Ψ V₀ U₀) (hL₀ : LeftInvOn Ψ Φ U₀) (hR₀ : RightInvOn Ψ Φ V₀)
    (hchart₀ : ∀ x ∈ U₀, x ∈ D ↔ 0 < Φ x ⟨0, hn⟩)
    {z : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hball_sub : ball (Φ z) r ⊆ V₀ ∩ Ψ ⁻¹' Kᶜ) :
    ((U₀ ∩ Kᶜ) ∩ Φ ⁻¹' ball (Φ z) r) ∩ D =
      Ψ '' (ball (Φ z) r ∩ {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨0, hn⟩}) := by
  ext x
  constructor
  · rintro ⟨⟨⟨hxU₀, _⟩, hxball⟩, hxD⟩
    exact ⟨Φ x, ⟨hxball, (hchart₀ x hxU₀).mp hxD⟩, hL₀ hxU₀⟩
  · rintro ⟨q, ⟨hqball, hqcoord⟩, rfl⟩
    have hqV₁ : q ∈ V₀ ∩ Ψ ⁻¹' Kᶜ := hball_sub hqball
    refine ⟨⟨⟨hΨVU₀ hqV₁.1, hqV₁.2⟩, ?_⟩, ?_⟩
    · change Φ (Ψ q) ∈ ball (Φ z) r
      rw [hR₀ hqV₁.1]
      exact hqball
    · exact (hchart₀ (Ψ q) (hΨVU₀ hqV₁.1)).mpr (by rw [hR₀ hqV₁.1]; exact hqcoord)

private lemma chart_shrunk_ball_open {n : ℕ}
    {K U₀ V₀ : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hK_closed : IsClosed K) (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hΦUV₀ : MapsTo Φ U₀ V₀) (hL₀ : LeftInvOn Ψ Φ U₀)
    (hΦcd₀ : ContDiffOn ℝ 1 Φ U₀) (hΨcd₀ : ContDiffOn ℝ 1 Ψ V₀)
    {z : EuclideanSpace ℝ (Fin n)} (hzU₀ : z ∈ U₀) (hzK : z ∈ Kᶜ) :
    ∃ r > 0,
      ball (Φ z) r ⊆ V₀ ∩ Ψ ⁻¹' Kᶜ ∧
      IsOpen ((U₀ ∩ Kᶜ) ∩ Φ ⁻¹' ball (Φ z) r) ∧
      z ∈ (U₀ ∩ Kᶜ) ∩ Φ ⁻¹' ball (Φ z) r := by
  have hV₁ : IsOpen (V₀ ∩ Ψ ⁻¹' Kᶜ) :=
    hΨcd₀.continuousOn.isOpen_inter_preimage hV₀ hK_closed.isOpen_compl
  have hΦzV₁ : Φ z ∈ V₀ ∩ Ψ ⁻¹' Kᶜ :=
    ⟨hΦUV₀ hzU₀, by change Ψ (Φ z) ∈ Kᶜ; rw [hL₀ hzU₀]; exact hzK⟩
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hV₁ (Φ z) hΦzV₁
  have h1 : IsOpen (U₀ ∩ Φ ⁻¹' ball (Φ z) r) :=
    hΦcd₀.continuousOn.isOpen_inter_preimage hU₀ isOpen_ball
  have hWz_open : IsOpen ((U₀ ∩ Kᶜ) ∩ Φ ⁻¹' ball (Φ z) r) := by
    rw [Set.inter_right_comm]
    exact h1.inter hK_closed.isOpen_compl
  refine ⟨r, hr, hball_sub, hWz_open, ⟨hzU₀, hzK⟩, ?_⟩
  change Φ z ∈ ball (Φ z) r
  rw [mem_ball, dist_self]
  exact hr

private lemma chart_shrunk_ball_connected {n : ℕ} (hn : 0 < n)
    {D K U₀ V₀ : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨVU₀ : MapsTo Ψ V₀ U₀) (hL₀ : LeftInvOn Ψ Φ U₀) (hR₀ : RightInvOn Ψ Φ V₀)
    (hΨcd₀ : ContDiffOn ℝ 1 Ψ V₀)
    (hchart₀ : ∀ x ∈ U₀, x ∈ D ↔ 0 < Φ x ⟨0, hn⟩)
    {z : EuclideanSpace ℝ (Fin n)} (hΦz0 : Φ z ⟨0, hn⟩ = 0)
    {r : ℝ} (hr : 0 < r) (hball_sub : ball (Φ z) r ⊆ V₀ ∩ Ψ ⁻¹' Kᶜ) :
    ∃ yz : EuclideanSpace ℝ (Fin n),
      yz ∈ ((U₀ ∩ Kᶜ) ∩ Φ ⁻¹' ball (Φ z) r) ∩ D ∧
      IsConnected (((U₀ ∩ Kᶜ) ∩ Φ ⁻¹' ball (Φ z) r) ∩ D) := by
  obtain ⟨qz, hqz_ball, hqz_coord, hH_pre⟩ := isPreconnected_ball_inter_posCoord hn (Φ z) hr hΦz0
  have hqz_V₁ : qz ∈ V₀ ∩ Ψ ⁻¹' Kᶜ := hball_sub hqz_ball
  have hyz_U₁ : Ψ qz ∈ U₀ ∩ Kᶜ := ⟨hΨVU₀ hqz_V₁.1, hqz_V₁.2⟩
  have hyz_Wz : Ψ qz ∈ (U₀ ∩ Kᶜ) ∩ Φ ⁻¹' ball (Φ z) r := by
    refine ⟨hyz_U₁, ?_⟩
    rw [Set.mem_preimage, hR₀ hqz_V₁.1]
    exact hqz_ball
  have hyz_D : Ψ qz ∈ D :=
    (hchart₀ (Ψ qz) hyz_U₁.1).mpr (by rw [hR₀ hqz_V₁.1]; exact hqz_coord)
  have hWD_eq := chart_inter_domain_eq_image hn hΨVU₀ hL₀ hR₀ hchart₀ hball_sub
  have hH_ne : (ball (Φ z) r ∩ {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨0, hn⟩}).Nonempty :=
    ⟨qz, hqz_ball, hqz_coord⟩
  have hWD_conn : IsConnected (((U₀ ∩ Kᶜ) ∩ Φ ⁻¹' ball (Φ z) r) ∩ D) := by
    rw [hWD_eq]
    exact ⟨hH_ne.image Ψ,
      hH_pre.image Ψ (hΨcd₀.continuousOn.mono fun q hq ↦ (hball_sub hq.1).1)⟩
  exact ⟨Ψ qz, ⟨hyz_Wz, hyz_D⟩, hWD_conn⟩

private lemma chart_open_patch_connected {n : ℕ} (hn : 0 < n)
    {D K U₀ V₀ : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hK_closed : IsClosed K) (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hΦUV₀ : MapsTo Φ U₀ V₀) (hΨVU₀ : MapsTo Ψ V₀ U₀)
    (hL₀ : LeftInvOn Ψ Φ U₀) (hR₀ : RightInvOn Ψ Φ V₀)
    (hΦcd₀ : ContDiffOn ℝ 1 Φ U₀) (hΨcd₀ : ContDiffOn ℝ 1 Ψ V₀)
    (hchart₀ : ∀ x ∈ U₀, x ∈ D ↔ 0 < Φ x ⟨0, hn⟩)
    {z : EuclideanSpace ℝ (Fin n)} (hzU₀ : z ∈ U₀) (hzK : z ∈ Kᶜ)
    (hΦz0 : Φ z ⟨0, hn⟩ = 0) :
    ∃ (Wz : Set (EuclideanSpace ℝ (Fin n))) (yz : EuclideanSpace ℝ (Fin n)),
      IsOpen Wz ∧ z ∈ Wz ∧ Wz ∩ D ⊆ D \ K ∧ yz ∈ Wz ∩ D ∧ IsConnected (Wz ∩ D) := by
  obtain ⟨r, hr, hball_sub, hWz_open, hz_Wz⟩ :=
    chart_shrunk_ball_open hK_closed hU₀ hV₀ hΦUV₀ hL₀ hΦcd₀ hΨcd₀ hzU₀ hzK
  obtain ⟨yz, hyz_WD, hWD_conn⟩ :=
    chart_shrunk_ball_connected hn hΨVU₀ hL₀ hR₀ hΨcd₀ hchart₀ hΦz0 hr hball_sub
  exact ⟨(U₀ ∩ Kᶜ) ∩ Φ ⁻¹' ball (Φ z) r, yz, hWz_open, hz_Wz,
    fun _ hx ↦ ⟨hx.2, hx.1.1.2⟩, hyz_WD, hWD_conn⟩

private lemma exists_boundary_connected_patch {n : ℕ} (hn : 0 < n)
    {D K : Set (EuclideanSpace ℝ (Fin n))} (hD : IsC1Domain hn D) (hK_closed : IsClosed K)
    (hK_sub : K ⊆ D) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier D) :
    ∃ (Wz : Set (EuclideanSpace ℝ (Fin n))) (yz : EuclideanSpace ℝ (Fin n)),
      IsOpen Wz ∧ z ∈ Wz ∧ Wz ∩ D ⊆ D \ K ∧ yz ∈ Wz ∩ D ∧ IsConnected (Wz ∩ D) := by
  have hzK : z ∈ Kᶜ := fun h ↦ by
    have hzD : z ∈ D := hK_sub h
    rw [frontier, hD.isOpen.interior_eq] at hz
    exact hz.2 hzD
  obtain ⟨U₀, V₀, Φ, Ψ, hU₀, hV₀, hzU₀, hΦUV₀, hΨVU₀, hL₀, hR₀, hΦcd₀, hΨcd₀, hchart₀⟩ :=
    (isC1Domain_iff hn D).1 hD |>.2.2.2 z hz
  have ⟨_, hfr₀⟩ :=
    chart_closure_frontier_iff hD.isOpen hU₀ hV₀ hΦUV₀ hL₀ hR₀ hΦcd₀ hΨcd₀ hchart₀
  exact chart_open_patch_connected hn hK_closed hU₀ hV₀ hΦUV₀ hΨVU₀ hL₀ hR₀ hΦcd₀ hΨcd₀
    hchart₀ hzU₀ hzK ((hfr₀ z hzU₀).mp hz)

private lemma exists_boundary_component_eq_zero {n : ℕ} (hn : 0 < n)
    {D ωA ωB : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsC1Domain hn D) (hsubA : closure ωA ⊆ D) (hsubB : closure ωB ⊆ D)
    {f g uA uB : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradA gradB : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsolA : IsOverdeterminedAnnularSol hn D ωA f g uA gradA)
    (hsolB : IsOverdeterminedAnnularSol hn D ωB f g uB gradB)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier D) :
    ∃ (Wz Gz : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen Wz ∧ z ∈ Wz ∧ IsOpen Gz ∧
      Gz ⊆ D \ (closure ωA ∪ closure ωB) ∧
      Wz ∩ D ⊆ Gz ∧
      closure Gz ∩ (D \ (closure ωA ∪ closure ωB)) ⊆ Gz ∧
      (∀ x ∈ closure Gz, uA x = uB x) := by
  have hK_closed : IsClosed (closure ωA ∪ closure ωB) :=
    isClosed_closure.union isClosed_closure
  have hK_sub : closure ωA ∪ closure ωB ⊆ D := Set.union_subset hsubA hsubB
  have hΩ₁₂_open : IsOpen (D \ (closure ωA ∪ closure ωB)) := hD.isOpen.sdiff hK_closed
  have hΩ₁₂_subA : D \ (closure ωA ∪ closure ωB) ⊆ D \ closure ωA :=
    fun _ hx ↦ ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
  have hΩ₁₂_subB : D \ (closure ωA ∪ closure ωB) ⊆ D \ closure ωB :=
    fun _ hx ↦ ⟨hx.1, fun h ↦ hx.2 (Or.inr h)⟩
  obtain ⟨Wz, yz, hWz_open, hz_Wz, hWzD_sub, hyz_WD, hWD_conn⟩ :=
    exists_boundary_connected_patch hn hD hK_closed hK_sub hz
  let Gz : Set (EuclideanSpace ℝ (Fin n)) :=
    connectedComponentIn (D \ (closure ωA ∪ closure ωB)) yz
  have hGz_open : IsOpen Gz := hΩ₁₂_open.connectedComponentIn
  have hGz_sub : Gz ⊆ D \ (closure ωA ∪ closure ωB) := connectedComponentIn_subset _ yz
  have hGz_conn : IsConnected Gz :=
    isConnected_connectedComponentIn_iff.mpr (hWzD_sub hyz_WD)
  have hWD_sub_Gz : Wz ∩ D ⊆ Gz :=
    hWD_conn.isPreconnected.subset_connectedComponentIn hyz_WD hWzD_sub
  have hGz_rel_closed : closure Gz ∩ (D \ (closure ωA ∪ closure ωB)) ⊆ Gz := by
    intro x hx
    have hcomp_open : IsOpen (connectedComponentIn (D \ (closure ωA ∪ closure ωB)) x) :=
      hΩ₁₂_open.connectedComponentIn
    obtain ⟨v, hv_comp, hv_Gz⟩ :=
      _root_.mem_closure_iff.mp hx.1 _ hcomp_open (mem_connectedComponentIn hx.2)
    have heq : connectedComponentIn (D \ (closure ωA ∪ closure ωB)) x = Gz := by
      rw [connectedComponentIn_eq hv_comp]
      exact (connectedComponentIn_eq hv_Gz).symm
    rw [← heq]
    exact mem_connectedComponentIn hx.2
  have hw_harm : HarmonicOnNhd (uA - uB) Gz :=
    (hsolA.harmonicOnNhd.mono (hGz_sub.trans hΩ₁₂_subA)).sub
      (hsolB.harmonicOnNhd.mono (hGz_sub.trans hΩ₁₂_subB))
  have hw_grad : HasContinuousGradOnClosure Gz (uA - uB) (gradA - gradB) :=
    (hsolA.hasContinuousGradOnClosure.mono (hGz_sub.trans hΩ₁₂_subA)).sub
      (hsolB.hasContinuousGradOnClosure.mono (hGz_sub.trans hΩ₁₂_subB))
      (fun x hx ↦ ((hsolA.harmonicOnNhd x (hΩ₁₂_subA (hGz_sub hx))).1.differentiableAt
        two_ne_zero))
      (fun x hx ↦ ((hsolB.harmonicOnNhd x (hΩ₁₂_subB (hGz_sub hx))).1.differentiableAt
        two_ne_zero))
  have hw_zero : ∀ x ∈ Wz ∩ frontier D, (uA - uB) x = 0 := fun x hx ↦ by
    change uA x - uB x = 0
    rw [hsolA.eq_on_frontier_outer hx.2, hsolB.eq_on_frontier_outer hx.2, sub_self]
  have hgw_zero : ∀ x ∈ Wz ∩ frontier D,
      ⟪(gradA - gradB) x, TauCeti.PDE.c1OutwardNormal hn D x⟫_ℝ = 0 := fun x hx ↦ by
    change ⟪gradA x - gradB x, TauCeti.PDE.c1OutwardNormal hn D x⟫_ℝ = 0
    rw [inner_sub_left, hsolA.normalDeriv_eq_on_frontier_outer hx.2,
      hsolB.normalDeriv_eq_on_frontier_outer hx.2, sub_self]
  have ⟨hw_zero_cl, _⟩ := eqOn_zero_closure_of_cauchy_zero hn hD hGz_open hGz_conn
    (hGz_sub.trans Set.sdiff_subset) hw_harm hw_grad hz hWz_open hz_Wz hWD_sub_Gz
    hw_zero hgw_zero
  exact ⟨Wz, Gz, hWz_open, hz_Wz, hGz_open, hGz_sub, hWD_sub_Gz, hGz_rel_closed,
    fun x hx ↦ sub_eq_zero.mp (hw_zero_cl x hx)⟩

private lemma inclusion_sub_closure_of_overdetermined {n : ℕ} (hn : 0 < n)
    {D ωA ωB : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsC1Domain hn D) (hωA : IsC1Domain hn ωA) (hωB : IsC1Domain hn ωB)
    (hsubA : closure ωA ⊆ D) (hsubB : closure ωB ⊆ D)
    (hconnA : IsConnected (D \ closure ωA))
    {f g uA uB : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradA gradB : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsolA : IsOverdeterminedAnnularSol hn D ωA f g uA gradA)
    (hsolB : IsOverdeterminedAnnularSol hn D ωB f g uB gradB)
    (hnontriv : (∃ x ∈ frontier D, f x ≠ 0) ∨ (∃ x ∈ frontier D, g x ≠ 0)) :
    ωB ⊆ closure ωA := by
  classical
  by_contra hnsub
  obtain ⟨y₀, hy₀B, hy₀nA⟩ := Set.not_subset.mp hnsub
  set Ω₁₂ := D \ (closure ωA ∪ closure ωB)
  have hloc : ∀ z : frontier D,
      ∃ (Wz Gz : Set (EuclideanSpace ℝ (Fin n))),
        IsOpen Wz ∧ z.1 ∈ Wz ∧ IsOpen Gz ∧
        Gz ⊆ Ω₁₂ ∧ Wz ∩ D ⊆ Gz ∧ closure Gz ∩ Ω₁₂ ⊆ Gz ∧
        (∀ x ∈ closure Gz, uA x = uB x) := fun z ↦
    exists_boundary_component_eq_zero hn hD hsubA hsubB hsolA hsolB z.2
  let Wz : frontier D → Set (EuclideanSpace ℝ (Fin n)) := fun z ↦ (hloc z).choose
  let Gz : frontier D → Set (EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ (hloc z).choose_spec.choose
  have hWz_open : ∀ z, IsOpen (Wz z) := fun z ↦ (hloc z).choose_spec.choose_spec.1
  have hz_Wz : ∀ z, z.1 ∈ Wz z := fun z ↦ (hloc z).choose_spec.choose_spec.2.1
  have hGz_open : ∀ z, IsOpen (Gz z) := fun z ↦ (hloc z).choose_spec.choose_spec.2.2.1
  have hGz_sub : ∀ z, Gz z ⊆ Ω₁₂ := fun z ↦ (hloc z).choose_spec.choose_spec.2.2.2.1
  have hWD_sub_Gz : ∀ z, Wz z ∩ D ⊆ Gz z :=
    fun z ↦ (hloc z).choose_spec.choose_spec.2.2.2.2.1
  have hGz_rel : ∀ z, closure (Gz z) ∩ Ω₁₂ ⊆ Gz z :=
    fun z ↦ (hloc z).choose_spec.choose_spec.2.2.2.2.2.1
  have hu_eq_Gz : ∀ z, ∀ x ∈ closure (Gz z), uA x = uB x :=
    fun z ↦ (hloc z).choose_spec.choose_spec.2.2.2.2.2.2
  obtain ⟨t, ht_cov⟩ := hD.isCompact_frontier.elim_finite_subcover
    (fun z : frontier D ↦ Wz z) hWz_open
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hz_Wz ⟨x, hx⟩⟩
  let E : Set (EuclideanSpace ℝ (Fin n)) := ⋃ z ∈ t, Gz z
  have hE_open : IsOpen E := isOpen_biUnion fun z _ ↦ hGz_open z
  have hE_sub : E ⊆ Ω₁₂ := iUnion₂_subset fun z _ ↦ hGz_sub z
  have hclE_eq : closure E = ⋃ z ∈ t, closure (Gz z) := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun z hz ↦ closure_mono (subset_biUnion_of_mem hz))
    refine closure_minimal (iUnion₂_subset fun z hz ↦ ?_)
      (t.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)
    exact subset_closure.trans (subset_biUnion_of_mem (u := fun z ↦ closure (Gz z)) hz)
  have hu_eq_E : ∀ x ∈ closure E, uA x = uB x := fun x hx ↦ by
    rw [hclE_eq] at hx
    obtain ⟨z, _, hxz⟩ := mem_iUnion₂.mp hx
    exact hu_eq_Gz z x hxz
  have hclE_rel : closure E ∩ Ω₁₂ ⊆ E := fun x ⟨hxE, hxΩ⟩ ↦ by
    rw [hclE_eq] at hxE
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp hxE
    exact mem_biUnion hzt (hGz_rel z ⟨hxz, hxΩ⟩)
  have hclE_compl_ωB : closure E ⊆ ωBᶜ :=
    closure_minimal (hE_sub.trans fun _ hx hω ↦ hx.2 (Or.inr (subset_closure hω)))
      hωB.isOpen.isClosed_compl
  let V : Set (EuclideanSpace ℝ (Fin n)) := (D \ closure ωA) \ closure E
  have hV_open : IsOpen V := (hD.isOpen.sdiff isClosed_closure).sdiff isClosed_closure
  have hV_subA : V ⊆ D \ closure ωA := Set.sdiff_subset
  have hV_comp : IsCompact (closure V) :=
    (hD.isBounded.subset (hV_subA.trans Set.sdiff_subset)).isCompact_closure
  have hV_int_sub : interior (closure V) ⊆ D \ closure ωA :=
    (interior_mono (closure_mono hV_subA)).trans
      (interior_closure_sdiff_closure_sub hD hωA.isOpen)
  have hclV_disj_E : ∀ x ∈ closure V, x ∉ E := fun x hx hxE ↦ by
    obtain ⟨y, hyE, hyV⟩ := _root_.mem_closure_iff.mp hx E hE_open hxE
    exact hyV.2 (subset_closure hyE)
  have hclV_disj_frD : ∀ x ∈ closure V, x ∉ frontier D := fun x hx hxfr ↦ by
    obtain ⟨z, hzt, hz⟩ := mem_iUnion₂.mp (ht_cov hxfr)
    obtain ⟨y, hyW, hyV⟩ := _root_.mem_closure_iff.mp hx (Wz z) (hWz_open z) hz
    exact hyV.2 (subset_closure (mem_biUnion hzt (hWD_sub_Gz z ⟨hyW, hyV.1.1⟩)))
  have hclV_sub_D : closure V ⊆ D := fun x hx ↦ by
    have hxclD : x ∈ closure D := closure_mono (hV_subA.trans Set.sdiff_subset) hx
    have hxnfr : x ∉ frontier D := hclV_disj_frD x hx
    rw [frontier, hD.isOpen.interior_eq] at hxnfr
    exact not_not.mp fun h ↦ hxnfr ⟨hxclD, h⟩
  have hclV_compl_ωA : closure V ⊆ ωAᶜ :=
    closure_minimal (hV_subA.trans fun _ hx hω ↦ hx.2 (subset_closure hω))
      hωA.isOpen.isClosed_compl
  have hfrV_zero : ∀ x ∈ frontier (closure V), uA x = 0 := by
    intro x hx
    have hx_clV : x ∈ closure V := by simpa [frontier] using hx.1
    have hx_notV : x ∉ V := fun hxV ↦ hx.2 (interior_maximal subset_closure hV_open hxV)
    have hxD : x ∈ D := hclV_sub_D hx_clV
    have hx_notωA : x ∉ ωA := hclV_compl_ωA hx_clV
    have hx_notE : x ∉ E := hclV_disj_E x hx_clV
    by_cases hxclA : x ∈ closure ωA
    · exact hsolA.eq_zero_on_frontier_inner ⟨hxclA, by rwa [hωA.isOpen.interior_eq]⟩
    · have hxclE : x ∈ closure E := by
        by_contra hnotE
        exact hx_notV ⟨⟨hxD, hxclA⟩, hnotE⟩
      have hx_notΩ₁₂ : x ∉ Ω₁₂ := fun hxΩ ↦ hx_notE (hclE_rel ⟨hxclE, hxΩ⟩)
      have hxK : x ∈ closure ωA ∪ closure ωB := by
        by_contra hnotK
        exact hx_notΩ₁₂ ⟨hxD, hnotK⟩
      rcases hxK with hxclA' | hxclB
      · exact absurd hxclA' hxclA
      · have hx_notωB : x ∉ ωB := hclE_compl_ωB hxclE
        rw [hu_eq_E x hxclE]
        exact hsolB.eq_zero_on_frontier_inner ⟨hxclB, by rwa [hωB.isOpen.interior_eq]⟩
  have hV_cl_subA : closure V ⊆ closure (D \ closure ωA) := closure_mono hV_subA
  have huA_cont : ContinuousOn uA (closure V) :=
    hsolA.hasContinuousGradOnClosure.continuousOn_val.mono hV_cl_subA
  have huA_cd : ∀ ⦃x⦄, x ∈ interior (closure V) → ContDiffAt ℝ 2 uA x := fun x hx ↦
    (hsolA.harmonicOnNhd x (hV_int_sub hx)).1
  have huA_lap : ∀ ⦃x⦄, x ∈ interior (closure V) → Δ uA x = 0 := fun x hx ↦
    (hsolA.harmonicOnNhd x (hV_int_sub hx)).2.self_of_nhds
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclidean hn
  have huA_zero_V : ∀ x ∈ closure V, uA x = 0 := fun x hx ↦ by
    have hle : uA x ≤ 0 := TauCeti.le_of_laplacian_nonneg_le_frontier hV_comp huA_cont huA_cd
      (fun _ hy ↦ (huA_lap hy).ge) (fun _ hy ↦ (hfrV_zero _ hy).le) hx
    have hge : 0 ≤ uA x := TauCeti.ge_of_laplacian_nonpos_ge_frontier hV_comp huA_cont huA_cd
      (fun _ hy ↦ (huA_lap hy).le) (fun _ hy ↦ (hfrV_zero _ hy).ge) hx
    exact le_antisymm hle hge
  let U : Set (EuclideanSpace ℝ (Fin n)) := ωB \ closure ωA
  have hU_open : IsOpen U := hωB.isOpen.sdiff isClosed_closure
  have hU_sub_V : U ⊆ V := fun y hy ↦
    ⟨⟨hsubB (subset_closure hy.1), hy.2⟩, fun hclE ↦ hclE_compl_ωB hclE hy.1⟩
  have huA_ev0 : uA =ᶠ[𝓝 y₀] 0 := by
    filter_upwards [hU_open.mem_nhds ⟨hy₀B, hy₀nA⟩] with y hy
    exact huA_zero_V y (subset_closure (hU_sub_V hy))
  have huA_zero_ΩA : EqOn uA 0 (D \ closure ωA) :=
    (InnerProductSpace.HarmonicOnNhd.analyticOnNhd
      hsolA.harmonicOnNhd).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconnA.isPreconnected ⟨hsubB (subset_closure hy₀B), hy₀nA⟩ huA_ev0
  have huA_zero_cl : ∀ x ∈ closure (D \ closure ωA), uA x = 0 := fun x hx ↦
    (Set.EqOn.of_subset_closure huA_zero_ΩA
      hsolA.hasContinuousGradOnClosure.continuousOn_val continuousOn_const
      subset_closure le_rfl) hx
  have hgradA_zero_open : ∀ x ∈ D \ closure ωA, gradA x = 0 := fun x hx ↦ by
    rw [← hsolA.hasContinuousGradOnClosure.gradient_eq hx]
    have hev : uA =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(hD.isOpen.sdiff isClosed_closure).mem_nhds hx] with y hy
      exact huA_zero_ΩA hy
    rw [hev.gradient_eq, gradient_fun_const]
  have hgradA_zero_cl : ∀ x ∈ closure (D \ closure ωA), gradA x = 0 := fun x hx ↦
    (Set.EqOn.of_subset_closure hgradA_zero_open
      hsolA.hasContinuousGradOnClosure.continuousOn_grad continuousOn_const
      subset_closure le_rfl) hx
  have hfrD_sub_cl : frontier D ⊆ closure (D \ closure ωA) := by
    have hsub_fr : frontier D ⊆ frontier (FreeBoundary.annularRegion D ωA) := by
      rw [FreeBoundary.frontier_annularRegion_eq hD.isOpen hωA.isOpen hsubA
        hωA.interior_closure_eq]
      exact subset_union_left
    intro x hx
    have hxfr := hsub_fr hx
    rw [FreeBoundary.annularRegion_def] at hxfr
    exact frontier_subset_closure hxfr
  rcases hnontriv with ⟨x, hxfr, hfx⟩ | ⟨x, hxfr, hgx⟩
  · apply hfx
    rw [← hsolA.eq_on_frontier_outer hxfr]
    exact huA_zero_cl x (hfrD_sub_cl hxfr)
  · apply hgx
    rw [← hsolA.normalDeriv_eq_on_frontier_outer hxfr,
      hgradA_zero_cl x (hfrD_sub_cl hxfr), inner_zero_left]

/-- **Bourgeois–Dardé identifiability theorem for the overdetermined annular problem**:
Let `D, ω₁, ω₂ ⊂ ℝⁿ` (`n ≥ 1`) be bounded `C¹` domains with `closure ωᵢ ⊆ D`, where `D \ closure ωᵢ`
are connected, and suppose `(u₁, grad_u₁)` and `(u₂, grad_u₂)` solve the overdetermined annular
problem on `D \ closure ω₁` and `D \ closure ω₂` with the same nontrivial outer Cauchy data `(f, g)`
on `frontier D` (`f x ≠ 0` or `g x ≠ 0` for some `x ∈ frontier D`).

Then `ω₁ = ω₂`, `u₁ = u₂` on `closure (D \ closure ω₁)`, and `grad_u₁ = grad_u₂` on
`closure (D \ closure ω₁)`. -/
theorem annular_bourgeois_darde_uniqueness {n : ℕ} (hn : 0 < n)
    {D ω₁ ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsC1Domain hn D) (hω₁ : IsC1Domain hn ω₁) (hω₂ : IsC1Domain hn ω₂)
    (hsub₁ : closure ω₁ ⊆ D) (hsub₂ : closure ω₂ ⊆ D)
    (hconn₁ : IsConnected (D \ closure ω₁))
    (hconn₂ : IsConnected (D \ closure ω₂))
    {f g u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_u₁ grad_u₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol₁ : IsOverdeterminedAnnularSol hn D ω₁ f g u₁ grad_u₁)
    (hsol₂ : IsOverdeterminedAnnularSol hn D ω₂ f g u₂ grad_u₂)
    (hnontriv : (∃ x ∈ frontier D, f x ≠ 0) ∨ (∃ x ∈ frontier D, g x ≠ 0)) :
    ω₁ = ω₂ ∧
    (∀ x ∈ closure (D \ closure ω₁), u₁ x = u₂ x) ∧
    (∀ x ∈ closure (D \ closure ω₁), grad_u₁ x = grad_u₂ x) := by
  have hsub₂₁ : ω₂ ⊆ closure ω₁ :=
    inclusion_sub_closure_of_overdetermined hn hD hω₁ hω₂ hsub₁ hsub₂ hconn₁ hsol₁ hsol₂ hnontriv
  have hsub₁₂ : ω₁ ⊆ closure ω₂ :=
    inclusion_sub_closure_of_overdetermined hn hD hω₂ hω₁ hsub₂ hsub₁ hconn₂ hsol₂ hsol₁ hnontriv
  have hω_eq : ω₁ = ω₂ := by
    refine Subset.antisymm ?_ ?_
    · calc ω₁ = interior (closure ω₁) := hω₁.interior_closure_eq.symm
        _ ⊆ interior (closure ω₂) := interior_mono (closure_minimal hsub₁₂ isClosed_closure)
        _ = ω₂ := hω₂.interior_closure_eq
    · calc ω₂ = interior (closure ω₂) := hω₂.interior_closure_eq.symm
        _ ⊆ interior (closure ω₁) := interior_mono (closure_minimal hsub₂₁ isClosed_closure)
        _ = ω₁ := hω₁.interior_closure_eq
  subst hω_eq
  have ⟨hu_eq, hg_eq⟩ := unique_of_isAnnularDirichletSol hD hω₁ hsub₁ hsol₁.1 hsol₂.1
  exact ⟨rfl, hu_eq, hg_eq⟩

end BourgeoisDarde

/-! ### Section 3: Hopf lemma, positivity, and boundary gradient norm identity -/

section PositivityAndNormalDeriv

/-- **Hopf boundary-point lemma for continuous-up-to-closure gradients (interior maximum)**:
if `u` is harmonic on `ball y R` (`R > 0`), admits a continuous gradient extension `g` on
`closedBall y R`, and satisfies `u x < u (y + R • e)` for all `x ∈ closedBall y R \ {y + R • e}`
where `‖e‖ = 1`, then `0 < ⟪g (y + R • e), e⟫_ℝ`. -/
theorem hopf_grad_pos_of_harmonicOnNhd_of_lt_closedBall {n : ℕ} (hn : 0 < n)
    {y e : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_harm : HarmonicOnNhd u (ball y R))
    (hu_grad : HasContinuousGradOnClosure (ball y R) u g)
    (hu_lt : ∀ x ∈ closedBall y R \ {y + R • e}, u x < u (y + R • e)) :
    0 < ⟪g (y + R • e), e⟫_ℝ := by
  set x₀ : EuclideanSpace ℝ (Fin n) := y + R • e
  have hx₀_cl : x₀ ∈ closedBall y R := by
    rw [mem_closedBall, dist_eq_norm, show x₀ - y = R • e by simp [x₀], norm_smul,
      Real.norm_of_nonneg hR.le, he, mul_one]
  have hcl_eq : closure (ball y R) = closedBall y R := closure_ball y hR.ne'
  have hu_cont : ContinuousOn u (closedBall y R) := hcl_eq ▸ hu_grad.continuousOn_val
  have hg_cont : ContinuousOn g (closedBall y R) := hcl_eq ▸ hu_grad.continuousOn_grad
  let S : Set (EuclideanSpace ℝ (Fin n)) := sphere y (R / 2)
  have hR2_pos : 0 < R / 2 := by positivity
  have hS_ne : S.Nonempty := ⟨y + (R / 2) • e, by
    rw [mem_sphere, dist_eq_norm, show y + (R / 2) • e - y = (R / 2) • e by abel, norm_smul,
      Real.norm_of_nonneg hR2_pos.le, he, mul_one]⟩
  have hS_sub : S ⊆ closedBall y R \ {x₀} := by
    intro x hx
    rw [mem_sphere] at hx
    refine ⟨by rw [mem_closedBall]; linarith, fun hx0 ↦ ?_⟩
    rw [mem_singleton_iff] at hx0
    subst hx0
    rw [dist_eq_norm, show y + R • e - y = R • e by abel, norm_smul, Real.norm_of_nonneg hR.le,
      he, mul_one] at hx
    linarith
  obtain ⟨z_max, hz_max_S, hz_max⟩ := (isCompact_sphere y (R / 2)).exists_isMaxOn hS_ne
    (hu_cont.mono (hS_sub.trans Set.sdiff_subset))
  set δ : ℝ := u x₀ - u z_max
  have hδ : 0 < δ := sub_pos.mpr (hu_lt z_max (hS_sub hz_max_S))
  let p : ℝ := -(n : ℝ)
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x - y‖ ^ p - R ^ p
  have hpow_lt : (R / 2) ^ n < R ^ n := pow_lt_pow_left₀ (half_lt_self hR) hR2_pos.le hn.ne'
  have hC_pos : 0 < (R / 2) ^ p - R ^ p := by
    dsimp [p]
    rw [Real.rpow_neg hR2_pos.le, Real.rpow_neg hR.le, Real.rpow_natCast, Real.rpow_natCast,
      sub_pos, inv_lt_inv₀ (pow_pos hR _) (pow_pos hR2_pos _)]
    exact hpow_lt
  set ε : ℝ := δ / ((R / 2) ^ p - R ^ p)
  have hε : 0 < ε := div_pos hδ hC_pos
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x + ε * w x
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall y R \ ball y (R / 2)
  have hK_comp : IsCompact K := (isCompact_closedBall y R).diff isOpen_ball
  have hK_ne_y : ∀ x ∈ K, x ≠ y := fun x hx hxy ↦ by
    simp only [K, Set.mem_sdiff, mem_ball, hxy, dist_self] at hx
    linarith [hx.2, hR2_pos]
  have hw_cont : ContinuousOn w K := by
    have hnorm_sub : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖) :=
      continuous_norm.comp (continuous_id.sub continuous_const)
    exact (hnorm_sub.continuousOn.rpow_const fun x hx ↦
      Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hK_ne_y x hx)))).sub continuousOn_const
  have hv_cont : ContinuousOn v K :=
    (hu_cont.mono Set.sdiff_subset).add (continuousOn_const.mul hw_cont)
  have hv_cd_lap : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 v x ∧ 0 ≤ Δ v x := by
    intro x hx
    have hxK : x ∈ K := interior_subset hx
    have hxy : x ≠ y := hK_ne_y x hxK
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hx_ball : x ∈ ball y R := by
      rw [← interior_closedBall y hR.ne']
      exact interior_mono Set.sdiff_subset hx
    have hu_cd : ContDiffAt ℝ 2 u x := (hu_harm x hx_ball).1
    have hu_lap : Δ u x = 0 := (hu_harm x hx_ball).2.self_of_nhds
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (‖z - y‖ ^ 2) ^ (p / 2)
    have hev : (fun z ↦ ‖z - y‖ ^ p) =ᶠ[𝓝 x] q := by
      filter_upwards [isOpen_ne.mem_nhds hxy] with z _
      dsimp only [q]
      rw [← Real.rpow_natCast ‖z - y‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
      congr 1
      ring
    have hnsq : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2) :=
      (contDiff_norm_sq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).comp
        (contDiff_id.sub contDiff_const)
    have hq_cd : ContDiffAt ℝ 2 q x :=
      hnsq.contDiffAt.rpow_const_of_ne (sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)).ne'
    have hw0_cd : ContDiffAt ℝ 2 (fun z ↦ ‖z - y‖ ^ p) x := hq_cd.congr_of_eventuallyEq hev
    have hconst_rp : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) ↦ R ^ p) x :=
      contDiffAt_const
    have hw_cd : ContDiffAt ℝ 2 w x := hw0_cd.sub hconst_rp
    have hεw_cd : ContDiffAt ℝ 2 (fun z ↦ ε * w z) x :=
      (contDiffAt_const (c := ε)).mul hw_cd
    have hw_lap : Δ w x = 2 * (n : ℝ) * ‖x - y‖ ^ (p - 2) := by
      have h1 : Δ w x =
          Δ (fun z ↦ ‖z - y‖ ^ p) x - Δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ R ^ p) x :=
        hw0_cd.laplacian_sub hconst_rp
      rw [h1, InnerProductSpace.laplacian_const (E := EuclideanSpace ℝ (Fin n)),
        Pi.zero_apply, sub_zero]
      have h2 : (fun z ↦ ‖z - y‖ ^ p) =
          fun z ↦ (fun t : EuclideanSpace ℝ (Fin n) ↦ ‖t‖ ^ p) (z + (-y)) := by
        ext z; simp [sub_eq_add_neg]
      have hlap_eq := congrFun
        (TauCeti.laplacian_comp_add_right (fun t : EuclideanSpace ℝ (Fin n) ↦ ‖t‖ ^ p) (-y)) x
      rw [h2, hlap_eq, ← sub_eq_add_neg,
        TauCeti.laplacian_norm_rpow_of_ne p hsub_ne, finrank_euclideanSpace_fin,
        show p = -(n : ℝ) from rfl]
      ring
    refine ⟨hu_cd.add hεw_cd, ?_⟩
    change 0 ≤ Δ (u + fun z ↦ ε * w z) x
    rw [hu_cd.laplacian_add hεw_cd, hu_lap, zero_add,
      (contDiffAt_const (c := ε)).laplacian_fun_mul hw_cd,
      InnerProductSpace.laplacian_const (E := EuclideanSpace ℝ (Fin n)),
      Pi.zero_apply, gradient_fun_const, inner_zero_left, mul_zero, add_zero, mul_zero, add_zero,
      hw_lap]
    exact mul_nonneg hε.le (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n))
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hv_bdry : ∀ ⦃x⦄, x ∈ frontier K → v x ≤ u x₀ := by
    intro x hx
    have hxK : x ∈ K := isClosed_closedBall.sdiff isOpen_ball |>.frontier_subset hx
    have hnot_open : x ∉ ball y R \ closedBall y (R / 2) := fun hmem ↦
      hx.2 (interior_maximal (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
        (isOpen_ball.sdiff isClosed_closedBall) hmem)
    simp only [K, Set.mem_sdiff, mem_closedBall, mem_ball, not_lt] at hxK
    simp only [Set.mem_sdiff, mem_ball, mem_closedBall, not_and, not_le] at hnot_open
    rcases hxK.1.eq_or_lt with hR_eq | hlt_R
    · have hw0 : w x = 0 := by
        dsimp [w]
        rw [← dist_eq_norm, hR_eq, sub_self]
      have hux : u x ≤ u x₀ := by
        by_cases hxx0 : x = x₀
        · subst hxx0; exact le_rfl
        · exact (hu_lt x ⟨mem_closedBall.mpr hR_eq.le, hxx0⟩).le
      dsimp [v]
      rw [hw0, mul_zero, add_zero]
      exact hux
    · have hR2_eq : dist x y = R / 2 := le_antisymm (not_lt.mp (hnot_open hlt_R)) hxK.2
      have hux : u x ≤ u x₀ - δ := by
        have hle : u x ≤ u z_max := hz_max (mem_sphere.mpr hR2_eq)
        dsimp [δ]
        linarith
      have hwx : w x = (R / 2) ^ p - R ^ p := by
        dsimp [w]
        rw [← dist_eq_norm, hR2_eq]
      have hεw : ε * w x = δ := by
        rw [hwx]
        dsimp [ε]
        exact div_mul_cancel₀ δ hC_pos.ne'
      dsimp [v]
      linarith
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclidean hn
  have hv_le : ∀ x ∈ K, v x ≤ u x₀ := fun x hx ↦
    TauCeti.le_of_laplacian_nonneg_le_frontier hK_comp hv_cont (fun _ hy ↦ (hv_cd_lap hy).1)
      (fun _ hy ↦ (hv_cd_lap hy).2) hv_bdry hx
  let L : ℝ := (-p) * R ^ (p - 1)
  have hL_pos : 0 < L := by
    have hp_neg : 0 < -p := by
      rw [show p = -(n : ℝ) from rfl, neg_neg]
      exact Nat.cast_pos.mpr hn
    exact mul_pos hp_neg (Real.rpow_pos_of_pos hR _)
  let m : ℝ := ε * L / 2
  have hm_pos : 0 < m := by positivity
  obtain ⟨δ₁, hδ₁, hg_ball⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont x₀ hx₀_cl) (m / 2) (by positivity)
  let φ : ℝ → ℝ := fun s ↦ (R - s) ^ p
  have hφ_d : HasDerivAt φ L 0 := by
    have hsub_d : HasDerivAt (fun s : ℝ ↦ R - s) (-1) 0 := by
      convert (hasDerivAt_const (0 : ℝ) R).sub (hasDerivAt_id 0) using 1
      · ext s; simp
      · norm_num
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * (R - 0) ^ (p - 1)) (R - 0) := by
      convert (Real.hasStrictDerivAt_rpow_const_of_ne hR.ne' p).hasDerivAt using 1 <;>
        rw [sub_zero]
    have hcomp := hrpow.comp 0 hsub_d
    refine hcomp.congr_deriv ?_
    dsimp [L]
    rw [sub_zero]
    ring
  have hφ_lim := (hasDerivAt_iff_tendsto_slope_left_right.mp hφ_d).2
  obtain ⟨δ₂, hδ₂, hslope_ball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hφ_lim (L / 2) (by positivity)
  let h : ℝ := min (R / 2) (min δ₁ δ₂) / 2
  have hh_pos : 0 < h := by positivity
  have hh_R2 : h < R / 2 := lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_left _ _)
  have hh_δ₁ : h < δ₁ :=
    lt_of_lt_of_le (half_lt_self (by positivity)) ((min_le_right _ _).trans (min_le_left _ _))
  have hh_δ₂ : h < δ₂ :=
    lt_of_lt_of_le (half_lt_self (by positivity)) ((min_le_right _ _).trans (min_le_right _ _))
  have hslope_lt : L / 2 < ((R - h) ^ p - R ^ p) / h := by
    have hs := hslope_ball hh_pos (by rwa [Real.dist_eq, sub_zero, abs_of_pos hh_pos])
    rw [slope_def_field, Real.dist_eq] at hs
    have hφ0 : φ 0 = R ^ p := by simp [φ]
    rw [hφ0, sub_zero] at hs
    dsimp [φ] at hs
    linarith [(abs_lt.mp hs).1]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x₀ - s • e
  have hγ_dist : ∀ s ∈ Icc 0 (R / 2), dist (γ s) y = R - s := fun s hs ↦ by
    rw [dist_eq_norm, show γ s - y = (R - s) • e by simp [γ, x₀]; module, norm_smul,
      Real.norm_of_nonneg (by linarith [hs.2]), he, mul_one]
  have hγ_cl : ∀ s ∈ Icc 0 h, γ s ∈ closedBall y R := fun s hs ↦ by
    rw [mem_closedBall, hγ_dist s ⟨hs.1, hs.2.trans hh_R2.le⟩]
    linarith [hs.1]
  have hγ_ball : ∀ s ∈ Ioo 0 h, γ s ∈ ball y R := fun s hs ↦ by
    rw [mem_ball, hγ_dist s ⟨hs.1.le, hs.2.le.trans hh_R2.le⟩]
    linarith [hs.1]
  have hγ_K : γ h ∈ K := by
    refine ⟨hγ_cl h ⟨hh_pos.le, le_rfl⟩, ?_⟩
    rw [mem_ball, hγ_dist h ⟨hh_pos.le, hh_R2.le⟩, not_lt]
    linarith
  have hψ_cont : ContinuousOn (fun s ↦ u (γ s)) (Icc 0 h) :=
    hu_cont.comp (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn hγ_cl
  have hψ_deriv : ∀ s ∈ Ioo 0 h, HasDerivAt (fun t ↦ u (γ t)) (-⟪g (γ s), e⟫_ℝ) s := by
    intro s hs
    have hs_ball := hγ_ball s hs
    have hu_diff : DifferentiableAt ℝ u (γ s) :=
      (hu_harm _ hs_ball).1.differentiableAt two_ne_zero
    have hγd : HasDerivAt γ (-e) s := by
      convert (hasDerivAt_const s x₀).sub ((hasDerivAt_id s).smul_const e) using 1
      · ext t; simp [γ]
      · simp
    refine (hu_diff.hasFDerivAt.comp_hasDerivAt s hγd).congr_deriv ?_
    rw [← inner_gradient_left, hu_grad.gradient_eq hs_ball, inner_neg_right]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ u (γ s))
    (fun s ↦ -⟪g (γ s), e⟫_ℝ) hh_pos hψ_cont hψ_deriv
  have hv_h : u (γ h) + ε * ((R - h) ^ p - R ^ p) ≤ u x₀ := by
    have hle := hv_le (γ h) hγ_K
    have hw_h : w (γ h) = (R - h) ^ p - R ^ p := by
      dsimp [w]
      rw [← dist_eq_norm, hγ_dist h ⟨hh_pos.le, hh_R2.le⟩]
    simpa [v, hw_h] using hle
  have hinner_c : m < ⟪g (γ c), e⟫_ℝ := by
    have hc_pos : ⟪g (γ c), e⟫_ℝ = (u x₀ - u (γ h)) / h := by
      have h0 : γ 0 = x₀ := by simp [γ]
      rw [h0, sub_zero] at hc_eq
      rw [show ⟪g (γ c), e⟫_ℝ = -(-⟪g (γ c), e⟫_ℝ) from (neg_neg _).symm, hc_eq]
      ring
    have hdiv_le : ε * (((R - h) ^ p - R ^ p) / h) ≤ (u x₀ - u (γ h)) / h := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hh_pos]
      linarith
    have hmul_lt : m < ε * (((R - h) ^ p - R ^ p) / h) := by
      dsimp [m]
      nlinarith
    linarith
  have hγc_cl : γ c ∈ closedBall y R := hγ_cl c ⟨hc_mem.1.le, hc_mem.2.le⟩
  have hγc_dist : dist (γ c) x₀ < δ₁ := by
    rw [dist_eq_norm, show γ c - x₀ = -(c • e) by simp [γ], norm_neg, norm_smul,
      Real.norm_of_nonneg hc_mem.1.le, he, mul_one]
    exact hc_mem.2.trans hh_δ₁
  have hg_close : ⟪g (γ c), e⟫_ℝ - ⟪g x₀, e⟫_ℝ < m / 2 := by
    have hsub : ⟪g (γ c), e⟫_ℝ - ⟪g x₀, e⟫_ℝ = ⟪g (γ c) - g x₀, e⟫_ℝ := by
      rw [inner_sub_left]
    rw [hsub]
    calc ⟪g (γ c) - g x₀, e⟫_ℝ ≤ |⟪g (γ c) - g x₀, e⟫_ℝ| := le_abs_self _
      _ ≤ ‖g (γ c) - g x₀‖ * ‖e‖ := abs_real_inner_le_norm _ _
      _ = dist (g (γ c)) (g x₀) := by rw [he, mul_one, dist_eq_norm]
      _ < m / 2 := hg_ball hγc_cl hγc_dist
  linarith

/-- **Hopf boundary-point lemma for continuous-up-to-closure gradients (interior minimum)**:
if `u` is harmonic on `ball y R` (`R > 0`), admits a continuous gradient extension `g` on
`closedBall y R`, and satisfies `u (y + R • e) < u x` for all `x ∈ closedBall y R \ {y + R • e}`
where `‖e‖ = 1`, then `⟪g (y + R • e), e⟫_ℝ < 0`. -/
theorem hopf_grad_neg_of_harmonicOnNhd_of_gt_closedBall {n : ℕ} (hn : 0 < n)
    {y e : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_harm : HarmonicOnNhd u (ball y R))
    (hu_grad : HasContinuousGradOnClosure (ball y R) u g)
    (hu_gt : ∀ x ∈ closedBall y R \ {y + R • e}, u (y + R • e) < u x) :
    ⟪g (y + R • e), e⟫_ℝ < 0 := by
  have hpos := hopf_grad_pos_of_harmonicOnNhd_of_lt_closedBall hn hR he
    hu_harm.neg hu_grad.neg fun x hx ↦ neg_lt_neg (hu_gt x hx)
  simpa using hpos

/-- **Strong maximum principle for harmonic functions on connected bounded open domains**: if `u`
is harmonic on a connected bounded `C¹` annular domain `Ω := D \ closure ω`, continuous on
`closure Ω`, non-negative on `frontier Ω`, and strictly positive at some point of `frontier Ω`,
then `u > 0` everywhere on `Ω`. -/
theorem harmonicOnNhd_pos_of_frontier_nonneg_of_outer_pos {n : ℕ} (hn : 0 < n)
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsC1Domain hn D) (hω : IsC1Domain hn ω)
    (hconn : IsConnected (D \ closure ω))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_harm : HarmonicOnNhd u (D \ closure ω))
    (hu_cont : ContinuousOn u (closure (D \ closure ω)))
    (hu_nonneg_fr : ∀ x ∈ frontier (D \ closure ω), 0 ≤ u x)
    (hpos_fr : ∃ x₀ ∈ frontier (D \ closure ω), 0 < u x₀) :
    ∀ x ∈ D \ closure ω, 0 < u x := by
  set Ω := D \ closure ω
  have hΩ_open : IsOpen Ω := hD.isOpen.sdiff isClosed_closure
  have hΩ_comp : IsCompact (closure Ω) :=
    (hD.isBounded.subset Set.sdiff_subset).isCompact_closure
  have hu_cd : ∀ ⦃x⦄, x ∈ interior (closure Ω) → ContDiffAt ℝ 2 u x := fun x hx ↦
    (hu_harm x (interior_closure_sdiff_closure_sub hD hω.isOpen hx)).1
  have hu_lap : ∀ ⦃x⦄, x ∈ interior (closure Ω) → Δ u x ≤ 0 := fun x hx ↦
    (hu_harm x (interior_closure_sdiff_closure_sub hD hω.isOpen hx)).2.self_of_nhds.le
  have hfr_sub : ∀ ⦃x⦄, x ∈ frontier (closure Ω) → 0 ≤ u x := fun x hx ↦
    hu_nonneg_fr x (frontier_closure_sdiff_closure_sub hD.isOpen hx)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclidean hn
  have hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x := fun x hx ↦
    TauCeti.ge_of_laplacian_nonpos_ge_frontier hΩ_comp hu_cont hu_cd hu_lap hfr_sub
      (subset_closure hx)
  rcases TauCeti.eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg hΩ_open hconn.isPreconnected
      hu_harm hu_nonneg with hzero | hpos
  · exfalso
    obtain ⟨x₀, hx₀_fr, hx₀_pos⟩ := hpos_fr
    have hu_zero_cl : EqOn u 0 (closure Ω) :=
      Set.EqOn.of_subset_closure hzero hu_cont continuousOn_const subset_closure le_rfl
    have hx₀_cl : x₀ ∈ closure Ω := frontier_subset_closure hx₀_fr
    have h0 : u x₀ = 0 := hu_zero_cl hx₀_cl
    linarith
  · exact hpos

/-- **Interior non-negativity from non-negative outer normal flux**:
if `D` is a bounded `C^{1,1}` domain, `ω` is a bounded `C¹` domain with `closure ω ⊆ D` and
connected `Ω := D \ closure ω`, and `u` is harmonic on `Ω` with continuous gradient `grad_u` on
`closure Ω`, `u = 0` on `frontier ω`, and `0 ≤ ⟪grad_u x, ν_D x⟫_ℝ` on `frontier D`, then
`0 ≤ u x` for all `x ∈ Ω`. -/
theorem annular_nonneg_of_neumann_nonneg {n : ℕ} (hn : 0 < n)
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsC11Domain hn D) (hω : IsC1Domain hn ω) (hsub : closure ω ⊆ D)
    (hconn : IsConnected (D \ closure ω))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_harm : HarmonicOnNhd u (D \ closure ω))
    (hu_grad : HasContinuousGradOnClosure (D \ closure ω) u grad_u)
    (hu_inner : ∀ x ∈ frontier ω, u x = 0)
    (hgn_nonneg : ∀ x ∈ frontier D, 0 ≤ ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn D x⟫_ℝ) :
    ∀ x ∈ D \ closure ω, 0 ≤ u x := by
  set Ω := D \ closure ω
  have hD1 := hD.isC1Domain
  have hΩ_open : IsOpen Ω := hD1.isOpen.sdiff isClosed_closure
  have hΩ_comp : IsCompact (closure Ω) :=
    (hD1.isBounded.subset Set.sdiff_subset).isCompact_closure
  have hfr_eq : frontier Ω = frontier D ∪ frontier ω := by
    dsimp only [Ω]
    rw [← FreeBoundary.annularRegion_def D ω]
    exact FreeBoundary.frontier_annularRegion_eq hD1.isOpen hω.isOpen hsub hω.interior_closure_eq
  by_contra hneg
  push Not at hneg
  obtain ⟨x₁, hx₁Ω, hx₁_neg⟩ := hneg
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ := hΩ_comp.exists_isMinOn ⟨x₁, subset_closure hx₁Ω⟩
    hu_grad.continuousOn_val
  have hx₀_neg : u x₀ < 0 := (hx₀_min (subset_closure hx₁Ω)).trans_lt hx₁_neg
  have hnot_Ω_eq : ∀ z ∈ Ω, u x₀ < u z := by
    intro z hz
    refine lt_of_le_of_ne (hx₀_min (subset_closure hz)) fun heq ↦ ?_
    have hz_min : IsMinOn u Ω z := fun y hy ↦ by
      rw [← heq]
      exact hx₀_min (subset_closure hy)
    have hconst : EqOn u (Function.const _ (u z)) Ω :=
      TauCeti.eqOn_const_of_harmonicOnNhd_of_isMinOn_of_isOpen hΩ_open hz hconn.isPreconnected
        hu_harm hz_min
    have hconst_cl : EqOn u (Function.const _ (u z)) (closure Ω) :=
      Set.EqOn.of_subset_closure hconst hu_grad.continuousOn_val continuousOn_const
        subset_closure le_rfl
    obtain ⟨w, hw_fr⟩ := frontier_nonempty_of_isC1Domain hω
    have hw_cl : w ∈ closure Ω := frontier_subset_closure (hfr_eq ▸ Or.inr hw_fr)
    have hw0 : u w = u z := hconst_cl hw_cl
    rw [hu_inner w hw_fr, ← heq] at hw0
    linarith
  have hx₀_notΩ : x₀ ∉ Ω := fun h ↦ lt_irrefl _ (hnot_Ω_eq x₀ h)
  have hx₀_frΩ : x₀ ∈ frontier Ω := by
    rw [frontier, hΩ_open.interior_eq]
    exact ⟨hx₀_cl, hx₀_notΩ⟩
  rw [hfr_eq] at hx₀_frΩ
  have hx₀_frD : x₀ ∈ frontier D := hx₀_frΩ.resolve_right fun h ↦ by
    have := hu_inner x₀ h
    linarith
  obtain ⟨R₁, hR₁, hball₁, _⟩ := exists_interior_ball_of_isC11Domain hD hx₀_frD
  have hx₀_nclω : x₀ ∉ closure ω := fun h ↦ by
    have hx₀D : x₀ ∈ D := hsub h
    rw [frontier, hD1.isOpen.interior_eq] at hx₀_frD
    exact hx₀_frD.2 hx₀D
  obtain ⟨δ, hδ, hball_compl⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x₀ hx₀_nclω
  let R : ℝ := min R₁ (δ / 3)
  have hR_pos : 0 < R := lt_min hR₁ (by positivity)
  have hR_le : R ≤ R₁ := min_le_left _ _
  have h2R_lt : 2 * R < δ := by linarith [min_le_right R₁ (δ / 3)]
  set ν := TauCeti.PDE.c1OutwardNormal hn D x₀
  have hν : ‖ν‖ = 1 := TauCeti.PDE.norm_c1OutwardNormal hD1 hx₀_frD
  let y : EuclideanSpace ℝ (Fin n) := x₀ - R • ν
  have hy_add : y + R • ν = x₀ := by simp [y]
  have hball_sub_Ω : closedBall y R \ {x₀} ⊆ Ω := by
    intro z ⟨hz_cl, hzx₀⟩
    rw [mem_closedBall, dist_eq_norm] at hz_cl
    have hz_ball₁ : z ∈ closedBall (x₀ - R₁ • ν) R₁ \ {x₀} := by
      refine ⟨?_, hzx₀⟩
      rw [mem_closedBall, dist_eq_norm]
      have hdiff : z - (x₀ - R₁ • ν) = (z - y) + (R₁ - R) • ν := by
        simp only [y]; module
      have htri : ‖z - (x₀ - R₁ • ν)‖ ≤ ‖z - y‖ + ‖(R₁ - R) • ν‖ := by
        rw [hdiff]; exact norm_add_le _ _
      have hnorm1 : ‖(R₁ - R) • ν‖ = R₁ - R := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hR_le), hν, mul_one]
      linarith
    have hz_compl : z ∉ closure ω := by
      refine hball_compl ?_
      rw [mem_ball, dist_eq_norm]
      have hdiff : z - x₀ = (z - y) + (-(R • ν)) := by simp [y]; module
      have htri : ‖z - x₀‖ ≤ ‖z - y‖ + ‖-(R • ν)‖ := by
        rw [hdiff]; exact norm_add_le _ _
      have hnorm1 : ‖-(R • ν)‖ = R := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hR_pos.le, hν, mul_one]
      linarith
    exact ⟨hball₁ hz_ball₁, hz_compl⟩
  have hball_open_sub : ball y R ⊆ Ω := fun z hz ↦
    hball_sub_Ω ⟨ball_subset_closedBall hz, fun hzx ↦ by
      rw [hzx, mem_ball, dist_eq_norm, show x₀ - y = R • ν by simp [y], norm_smul,
        Real.norm_of_nonneg hR_pos.le, hν, mul_one] at hz
      exact lt_irrefl R hz⟩
  have hhopf := hopf_grad_neg_of_harmonicOnNhd_of_gt_closedBall hn hR_pos hν
    (hu_harm.mono hball_open_sub) (hu_grad.mono hball_open_sub)
    fun z hz ↦ by
      rw [hy_add] at hz ⊢
      exact hnot_Ω_eq z (hball_sub_Ω hz)
  rw [hy_add] at hhopf
  linarith [hgn_nonneg x₀ hx₀_frD]

/-- **Strict interior positivity from strictly positive outer normal flux**:
under the hypotheses of `annular_nonneg_of_neumann_nonneg`, if `0 < ⟪grad_u x, ν_D x⟫_ℝ` for
every `x ∈ frontier D`, then `0 < u x` for all `x ∈ D \ closure ω`. -/
theorem annular_pos_of_neumann_pos {n : ℕ} (hn : 0 < n)
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsC11Domain hn D) (hω : IsC1Domain hn ω) (hsub : closure ω ⊆ D)
    (hconn : IsConnected (D \ closure ω))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_harm : HarmonicOnNhd u (D \ closure ω))
    (hu_grad : HasContinuousGradOnClosure (D \ closure ω) u grad_u)
    (hu_inner : ∀ x ∈ frontier ω, u x = 0)
    (hgn_pos : ∀ x ∈ frontier D, 0 < ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn D x⟫_ℝ) :
    ∀ x ∈ D \ closure ω, 0 < u x := by
  set Ω := D \ closure ω
  have hD1 := hD.isC1Domain
  have hΩ_open : IsOpen Ω := hD1.isOpen.sdiff isClosed_closure
  have hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x :=
    annular_nonneg_of_neumann_nonneg hn hD hω hsub hconn hu_harm hu_grad hu_inner
      fun x hx ↦ (hgn_pos x hx).le
  rcases TauCeti.eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg hΩ_open hconn.isPreconnected
      hu_harm hu_nonneg with hzero | hpos
  · exfalso
    have hg0 : ∀ x ∈ Ω, grad_u x = 0 := fun x hx ↦ by
      rw [← hu_grad.gradient_eq hx]
      have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hΩ_open.mem_nhds hx] with y hy
        exact hzero hy
      rw [hev.gradient_eq, gradient_fun_const]
    have hg0_cl : ∀ x ∈ closure Ω, grad_u x = 0 := fun x hx ↦
      (Set.EqOn.of_subset_closure hg0 hu_grad.continuousOn_grad continuousOn_const
        subset_closure le_rfl) hx
    obtain ⟨x₀, hx₀_frD⟩ := frontier_nonempty_of_isC1Domain hD1
    have hfr_eq : frontier Ω = frontier D ∪ frontier ω := by
      dsimp only [Ω]
      rw [← FreeBoundary.annularRegion_def D ω]
      exact FreeBoundary.frontier_annularRegion_eq hD1.isOpen hω.isOpen hsub
        hω.interior_closure_eq
    have hx₀_cl : x₀ ∈ closure Ω := frontier_subset_closure (hfr_eq ▸ Or.inl hx₀_frD)
    have h0 : ⟪grad_u x₀, TauCeti.PDE.c1OutwardNormal hn D x₀⟫_ℝ = 0 := by
      rw [hg0_cl x₀ hx₀_cl, inner_zero_left]
    linarith [hgn_pos x₀ hx₀_frD]
  · exact hpos

/-- **Positivity and boundary gradient norm identity on the inner boundary**
(`eq:overdetermined_problem` and Section 1.2):
Let `(D, ω)` be nested `C¹` domains (`closure ω ⊆ D`) with connected annular region
`Ω := D \ closure ω`. Suppose `u` is harmonic on `Ω`, admits continuous gradient extension `grad_u`
on `closure Ω`, vanishes on `frontier ω`, and is non-negative on `frontier D` with `0 < u x₀` at
some `x₀ ∈ frontier D`.
Then:
1. `0 < u x` for every `x ∈ D \ closure ω`;
2. `0 ≤ ⟪grad_u x, c1OutwardNormal hn ω x⟫_ℝ` for every `x ∈ frontier ω`;
3. `‖grad_u x‖ = ⟪grad_u x, c1OutwardNormal hn ω x⟫_ℝ` for every `x ∈ frontier ω`; and
4. `‖grad_u x‖ = -⟪grad_u x, c1OutwardNormal hn (D \ closure ω) x⟫_ℝ` for every `x ∈ frontier ω`. -/
theorem overdetermined_annular_pos_grad_norm {n : ℕ} (hn : 0 < n)
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsC1Domain hn D) (hω : IsC1Domain hn ω) (hsub : closure ω ⊆ D)
    (hconn : IsConnected (D \ closure ω))
    {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsAnnularDirichletSol hn D ω f u grad_u)
    (hf_nonneg : ∀ x ∈ frontier D, 0 ≤ f x)
    (hf_pos : ∃ x₀ ∈ frontier D, 0 < f x₀) :
    (∀ x ∈ D \ closure ω, 0 < u x) ∧
    (∀ x ∈ frontier ω, 0 ≤ ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn ω x⟫_ℝ) ∧
    (∀ x ∈ frontier ω, ‖grad_u x‖ = ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn ω x⟫_ℝ) ∧
    (∀ x ∈ frontier ω,
      ‖grad_u x‖ = -⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn (D \ closure ω) x⟫_ℝ) := by
  set Ω := D \ closure ω
  have hfr_eq : frontier Ω = frontier D ∪ frontier ω := by
    dsimp only [Ω]
    rw [← FreeBoundary.annularRegion_def D ω]
    exact FreeBoundary.frontier_annularRegion_eq hD.isOpen hω.isOpen hsub hω.interior_closure_eq
  have hfr_nonneg : ∀ x ∈ frontier Ω, 0 ≤ u x := fun x hx ↦ by
    rw [hfr_eq] at hx
    rcases hx with hxD | hxω
    · rw [hsol.eq_on_frontier_outer hxD]; exact hf_nonneg x hxD
    · rw [hsol.eq_zero_on_frontier_inner hxω]
  obtain ⟨x₀, hx₀D, hx₀_pos⟩ := hf_pos
  have hu_pos : ∀ x ∈ Ω, 0 < u x :=
    harmonicOnNhd_pos_of_frontier_nonneg_of_outer_pos hn hD hω hconn hsol.harmonicOnNhd
      hsol.hasContinuousGradOnClosure.continuousOn_val hfr_nonneg
      ⟨x₀, hfr_eq ▸ Or.inl hx₀D, by rwa [hsol.eq_on_frontier_outer hx₀D]⟩
  have hu_diff : ∀ y ∈ Ω, DifferentiableAt ℝ u y := fun y hy ↦
    (hsol.harmonicOnNhd y hy).1.differentiableAt (by norm_num)
  have hgn_nonneg : ∀ x ∈ frontier ω,
      0 ≤ ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn ω x⟫_ℝ := fun x hx ↦
    inner_grad_c1OutwardNormal_nonneg_of_nonneg_ext hD.isOpen hω hsub
      hsol.hasContinuousGradOnClosure hu_diff (fun y hy ↦ (hu_pos y hy).le) hx
      (hsol.eq_zero_on_frontier_inner hx)
  let W : Set (EuclideanSpace ℝ (Fin n)) := D
  have hW_open : IsOpen W := hD.isOpen
  have hside : ∀ y ∈ W, ((-1 : ℝ) = 1 → y ∈ ω → y ∈ Ω) ∧
      ((-1 : ℝ) = -1 → y ∉ closure ω → y ∈ Ω) := fun y hy ↦
    ⟨fun h ↦ by norm_num at h, fun _ hnotcl ↦ ⟨hy, hnotcl⟩⟩
  have hgrad_norm : ∀ x ∈ frontier ω,
      ‖grad_u x‖ = ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn ω x⟫_ℝ := by
    intro x hx
    have hxD : x ∈ W := hsub (frontier_subset_closure hx)
    have hpar := grad_eq_inner_c1OutwardNormal_smul hω hW_open hsol.hasContinuousGradOnClosure
      hu_diff (σ := -1) (Or.inr rfl) hside (fun y hy ↦ hsol.eq_zero_on_frontier_inner hy.2)
      hxD hx
    have hν : ‖TauCeti.PDE.c1OutwardNormal hn ω x‖ = 1 := TauCeti.PDE.norm_c1OutwardNormal hω hx
    conv_lhs => rw [hpar, norm_smul, hν, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hgn_nonneg x hx)]
  refine ⟨hu_pos, hgn_nonneg, hgrad_norm, fun x hx ↦ ?_⟩
  rw [hgrad_norm x hx]
  dsimp only [Ω]
  rw [← FreeBoundary.annularRegion_def D ω,
    FreeBoundary.c1OutwardNormal_annularRegion_inner hD.isOpen hω hsub hx,
    inner_neg_right, neg_neg]

/-- **Strict positivity and boundary gradient norm identity on a `C^{1,1}` inner boundary**:
under the hypotheses of `overdetermined_annular_pos_grad_norm` with `ω` a bounded `C^{1,1}`
domain, Hopf's lemma upgrades `0 ≤ ⟪grad_u x, c1OutwardNormal hn ω x⟫_ℝ` to the strict
inequality `0 < ⟪grad_u x, c1OutwardNormal hn ω x⟫_ℝ` for every `x ∈ frontier ω`. -/
theorem overdetermined_annular_pos_grad_norm_strict {n : ℕ} (hn : 0 < n)
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsC1Domain hn D) (hω : IsC11Domain hn ω) (hsub : closure ω ⊆ D)
    (hconn : IsConnected (D \ closure ω))
    {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsAnnularDirichletSol hn D ω f u grad_u)
    (hf_nonneg : ∀ x ∈ frontier D, 0 ≤ f x)
    (hf_pos : ∃ x₀ ∈ frontier D, 0 < f x₀) :
    (∀ x ∈ D \ closure ω, 0 < u x) ∧
    (∀ x ∈ frontier ω, 0 < ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn ω x⟫_ℝ) ∧
    (∀ x ∈ frontier ω, ‖grad_u x‖ = ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn ω x⟫_ℝ) ∧
    (∀ x ∈ frontier ω,
      ‖grad_u x‖ = -⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn (D \ closure ω) x⟫_ℝ) := by
  have ⟨hu_pos, _, hgrad_norm, hgrad_neg⟩ := overdetermined_annular_pos_grad_norm hn hD
    hω.isC1Domain hsub hconn hsol hf_nonneg hf_pos
  refine ⟨hu_pos, fun x hx ↦ ?_, hgrad_norm, hgrad_neg⟩
  obtain ⟨R₁, hR₁, hball₁, _⟩ := exists_exterior_ball_of_isC11Domain hω hx
  have hxD : x ∈ D := hsub (frontier_subset_closure hx)
  obtain ⟨δ, hδ, hballD⟩ := Metric.isOpen_iff.mp hD.isOpen x hxD
  let R : ℝ := min R₁ (δ / 3)
  have hR_pos : 0 < R := lt_min hR₁ (by positivity)
  have hR_le : R ≤ R₁ := min_le_left _ _
  have h2R_lt : 2 * R < δ := by linarith [min_le_right R₁ (δ / 3)]
  set ν := TauCeti.PDE.c1OutwardNormal hn ω x
  have hν : ‖ν‖ = 1 := TauCeti.PDE.norm_c1OutwardNormal hω.isC1Domain hx
  let y : EuclideanSpace ℝ (Fin n) := x + R • ν
  let e : EuclideanSpace ℝ (Fin n) := -ν
  have he : ‖e‖ = 1 := by rw [norm_neg, hν]
  have hy_add : y + R • e = x := by simp [y, e]
  have hball_sub : closedBall y R \ {x} ⊆ D \ closure ω := by
    intro z ⟨hz_cl, hzx⟩
    rw [mem_closedBall, dist_eq_norm] at hz_cl
    have hzD : z ∈ D := by
      refine hballD ?_
      rw [mem_ball, dist_eq_norm]
      have hdiff : z - x = (z - y) + R • ν := by simp [y]; module
      have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖R • ν‖ := by rw [hdiff]; exact norm_add_le _ _
      have hnorm1 : ‖R • ν‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hν, mul_one]
      linarith
    have hz_compl : z ∈ (closure ω)ᶜ := by
      refine hball₁ ⟨?_, hzx⟩
      rw [mem_closedBall, dist_eq_norm]
      have hdiff : z - (x + R₁ • ν) = (z - y) + (-(R₁ - R)) • ν := by
        simp only [y]; module
      have htri : ‖z - (x + R₁ • ν)‖ ≤ ‖z - y‖ + ‖(-(R₁ - R)) • ν‖ := by
        rw [hdiff]; exact norm_add_le _ _
      have hnorm1 : ‖(-(R₁ - R)) • ν‖ = R₁ - R := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hR_le), hν, mul_one]
      linarith
    exact ⟨hzD, hz_compl⟩
  have hball_open_sub : ball y R ⊆ D \ closure ω := fun z hz ↦
    hball_sub ⟨ball_subset_closedBall hz, fun hzx ↦ by
      rw [hzx, mem_ball, dist_eq_norm, show x - y = -(R • ν) by simp [y], norm_neg, norm_smul,
        Real.norm_of_nonneg hR_pos.le, hν, mul_one] at hz
      exact lt_irrefl R hz⟩
  have hhopf := hopf_grad_neg_of_harmonicOnNhd_of_gt_closedBall hn hR_pos he
    (hsol.harmonicOnNhd.mono hball_open_sub)
    (hsol.hasContinuousGradOnClosure.mono hball_open_sub)
    fun z hz ↦ by
      rw [hy_add] at hz ⊢
      rw [hsol.eq_zero_on_frontier_inner hx]
      exact hu_pos z (hball_sub hz)
  rw [hy_add] at hhopf
  simpa [e, inner_neg_right] using hhopf

end PositivityAndNormalDeriv

/-! ### Section 4: Non-degenerate 2D witness and counterexample -/

section Witnesses

/-- Non-degenerate 2D concentric-ball overdetermined witness: for `0 < r < R` and `f₀ > 0`, the
radial logarithmic potential solves the overdetermined annular problem on
`ball 0 R \ closedBall 0 r` with positive normal gradient `f₀ / (r * log (R / r))` matching
`‖grad_u x‖` along `sphere 0 r`. -/
theorem exists_overdetermined_annular_concentricBalls2D {r R f₀ : ℝ}
    (hr : 0 < r) (hR : r < R) (hf₀ : 0 < f₀) :
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsOverdeterminedAnnularSol (by omega : 0 < 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
        (fun _ ↦ f₀) (fun _ ↦ f₀ / (R * Real.log (R / r))) u grad_u ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, 0 < u x) ∧
      (∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r),
        ‖grad_u x‖ =
          ⟪grad_u x, TauCeti.PDE.c1OutwardNormal (by omega : 0 < 2)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) x⟫_ℝ) := by
  obtain ⟨u, grad_u, hD_sol, hN_sol, _⟩ :=
    exists_annular_dirichlet_and_mixedNeumann_2D hr hR hf₀
  have hsol : IsOverdeterminedAnnularSol (by omega : 0 < 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
      (fun _ ↦ f₀) (fun _ ↦ f₀ / (R * Real.log (R / r))) u grad_u :=
    (isOverdeterminedAnnularSol_iff _ _ _ _ _ _ _).mpr ⟨hD_sol, hN_sol⟩
  have hD : IsC1Domain (by omega : 0 < 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    isC1Domain_ball (by omega) 0 (hr.trans hR)
  have hω : IsC1Domain (by omega : 0 < 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    isC1Domain_ball (by omega) 0 hr
  have hsub : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R :=
    closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hR)
  have hconn : IsConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \
      closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
    rw [← FreeBoundary.annularRegion_def]
    exact FreeBoundary.isConnected_annularRegion_balls (by omega) 0 hr hR
  have hz₀ : EuclideanSpace.single (⟨0, by omega⟩ : Fin 2) R ∈
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) (hr.trans hR).ne',
      mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_of_nonneg (hr.trans hR).le]
  have ⟨hpos, _, hnorm, _⟩ := overdetermined_annular_pos_grad_norm (by omega : 0 < 2)
    hD hω hsub hconn hD_sol (fun _ _ ↦ hf₀.le) ⟨_, hz₀, hf₀⟩
  refine ⟨u, grad_u, hsol, ?_, hnorm⟩
  intro x hx
  apply hpos x
  rwa [closure_ball 0 hr.ne']

/-- Sharpness counterexample: constant `1` with zero gradient cannot solve the overdetermined
annular problem when `frontier ω` is nonempty. -/
theorem not_isOverdeterminedAnnularSol_const_one {n : ℕ} (hn : 0 < n)
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (hfr : (frontier ω).Nonempty)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ¬ IsOverdeterminedAnnularSol hn D ω f g
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n))) := by
  intro h
  exact not_isAnnularDirichletSol_one hn hfr f
    ((isOverdeterminedAnnularSol_iff _ _ _ _ _ _ _).mp h).1

end Witnesses

end EllipticPDE

end
