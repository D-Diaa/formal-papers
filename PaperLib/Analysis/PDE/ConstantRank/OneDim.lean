/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.ConstantRank.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Basener's Theorem, One-Dimensional Constant-Rank Strong Convexity, and Witnesses

Formalization under standard Lean axioms of Basener's positive-definite Hessian criterion near a
compact global minimum set, the one-dimensional constant-rank strong-convexity theorem on
intervals and `EuclideanSpace ℝ (Fin 1)`, and explicit witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.PDE.exists_posDef_hessian_near_argmin`: Basener's positive-definite Hessian theorem
  near a nonempty compact global minimum set.
* `PaperLib.PDE.isLocallyStronglyConvexOn_oneDim_of_second_deriv_eq`,
  `PaperLib.PDE.isLocallyStronglyConvexOn_finOne_of_laplacian_eq`: one-dimensional
  constant-rank strong convexity on open intervals and `EuclideanSpace ℝ (Fin 1)`.
* `PaperLib.PDE.isStronglyConvexOn_norm_sq_finTwo`,
  `PaperLib.PDE.isLocallyStronglyConvexOn_norm_sq_finTwo`,
  `PaperLib.PDE.isStronglyConcaveOn_neg_norm_sq_finTwo`,
  `PaperLib.PDE.isLocallyStronglyConcaveOn_neg_norm_sq_finTwo`: strong convexity and concavity
  witnesses for `±‖·‖²` on `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.PDE.not_isLocallyStronglyConvexOn_zero_finTwo`,
  `PaperLib.PDE.not_isLocallyStronglyConcaveOn_zero_finTwo`,
  `PaperLib.PDE.not_isStronglyConvexOn_zero_finTwo`,
  `PaperLib.PDE.not_isStronglyConcaveOn_zero_finTwo`: non-degeneracy witnesses for the zero
  function on `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.PDE.levelSetSecondFundForm_norm_sq_finTwo_pos`,
  `PaperLib.PDE.levelSetMeanCurvature_norm_sq_finTwo_pos`: positivity of the level-set second
  fundamental form and mean curvature of `‖·‖²` on `EuclideanSpace ℝ (Fin 2)`.

## References

* N. J. Korevaar and J. L. Lewis, *Convex solutions of certain elliptic equations have constant
  rank hessians*, Archive for Rational Mechanics and Analysis (1987),
  doi:10.1007/bf00279844.
* L. A. Caffarelli and A. Friedman, *Convexity of solutions of semilinear elliptic equations*,
  Duke Mathematical Journal (1985), doi:10.1215/s0012-7094-85-05221-4.
* L. A. Caffarelli, P. Guan, and X.-N. Ma, *A constant rank theorem for solutions of fully
  nonlinear elliptic equations*, Communications on Pure and Applied Mathematics (2007),
  doi:10.1002/cpa.20197.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin (2001), doi:10.1007/978-3-642-61798-0.
* L. C. Evans, *Partial Differential Equations*, American Mathematical Society, Providence, RI
  (2010), doi:10.1090/gsm/019.

## Tags

constant rank, Basener theorem, strong convexity, elliptic PDE, Hopf lemma
-/

public section

noncomputable section

namespace PaperLib.PDE

open TauCeti TauCeti.PDE

open Filter Function InnerProductSpace Laplacian Metric RealInnerProductSpace Set Topology

/-! ### Shared private helpers -/

private theorem fderiv_norm_sq_sub {n : ℕ} (p x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - p‖ ^ 2) x =
      (2 : ℝ) • innerSL ℝ (x - p) := by
  have h := (hasStrictFDerivAt_norm_sq (x - p)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const p)
  change fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ∘ fun y ↦ id y - p) x = _
  rw [h.fderiv]; ext w; simp [smul_apply, innerSL_apply_apply]

private theorem fderiv_fderiv_norm_sq_sub_apply {n : ℕ} (p x z w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - p‖ ^ 2) x z w =
      2 * ⟪z, w⟫_ℝ := by
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - p‖ ^ 2) =
      ((2 : ℝ) • (innerSL ℝ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∘
        (fun y ↦ id y - p) :=
    funext fun y ↦ by simpa [smul_apply] using fderiv_norm_sq_sub p y
  have h2 := ((2 : ℝ) • (innerSL ℝ :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const p)
  rw [h1, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    smul_apply, smul_eq_mul]
  rfl

private theorem frontier_nonempty_of_isBounded_nonempty {n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U)
    (hU_ne : U.Nonempty) : (frontier U).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr h) with hU_empty | hU_univ
  · exact hU_ne.ne_empty hU_empty
  · obtain ⟨C, hC⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let p : EuclideanSpace ℝ (Fin n) := (max C 0 + 1) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hle : ‖p‖ ≤ C := by simpa [mem_closedBall, dist_zero_right] using hC (hU_univ ▸ mem_univ p)
    have hnorm : ‖p‖ = max C 0 + 1 := by
      simp [p, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < max C 0 + 1)]
    linarith [le_max_left C 0]

/-! ### 1. Basener's theorem (`\label{prop:pde-cr-onedim-basener}`) -/

section Basener

variable {n : ℕ}

/-- **Basener's positive-definite Hessian theorem** (`\label{prop:pde-cr-onedim-basener}`).
Let `n ≥ 1`, `Ω ⊆ ℝⁿ` open, `u ∈ C²(Ω)`, and suppose the global minimum set
`S = {x ∈ Ω | IsMinOn u Ω x}` is nonempty and compact. Then every open neighbourhood `U` of `S`
contains a point `x_bar ∈ U ∩ Ω` where the Hessian `D²u(x_bar)` is strictly positive definite. -/
theorem exists_posDef_hessian_near_argmin (hn : 1 ≤ n)
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hS_ne : {x ∈ Ω | IsMinOn u Ω x}.Nonempty)
    (hS_comp : IsCompact {x ∈ Ω | IsMinOn u Ω x})
    (hSU : {x ∈ Ω | IsMinOn u Ω x} ⊆ U) :
    ∃ x_bar ∈ U ∩ Ω,
      ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ u) x_bar z z := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | IsMinOn u Ω x}
  have hcover : ∀ s ∈ S, ∃ r > 0, closedBall s r ⊆ U ∩ Ω := fun s hs ↦ by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hU.inter hΩ) s ⟨hSU hs, hs.1⟩
    exact ⟨ρ / 2, half_pos hρ, (closedBall_subset_ball (half_lt_self hρ)).trans hball⟩
  choose r hr_pos hr_sub using hcover
  obtain ⟨F, hF⟩ := hS_comp.elim_finite_subcover
    (fun s : S ↦ ball (s : EuclideanSpace ℝ (Fin n)) (r s s.2)) (fun _ ↦ isOpen_ball)
    (fun s hs ↦ mem_iUnion.mpr ⟨⟨s, hs⟩, mem_ball_self (hr_pos s hs)⟩)
  let V : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ s ∈ F, ball (s : EuclideanSpace ℝ (Fin n)) (r s s.2)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hV_bdd : Bornology.IsBounded V :=
    (Bornology.isBounded_biUnion_finset F).mpr fun _ _ ↦ isBounded_ball
  have hV_cl_sub : closure V ⊆ U ∩ Ω := by
    rw [Finset.closure_biUnion]
    exact iUnion₂_subset fun s _ ↦ closure_ball_subset_closedBall.trans (hr_sub s s.2)
  have hV_cl_comp : IsCompact (closure V) := hV_bdd.isCompact_closure
  have hV_fr_ne : (frontier V).Nonempty :=
    frontier_nonempty_of_isBounded_nonempty hn hV_bdd (hS_ne.mono hF)
  obtain ⟨x_min, hx_min⟩ := hS_ne
  set m := u x_min
  have hu_cont_cl : ContinuousOn u (closure V) := fun x hx ↦
    (hu.contDiffAt (hΩ.mem_nhds (hV_cl_sub hx).2)).continuousAt.continuousWithinAt
  obtain ⟨y_fr, hy_fr, hy_fr_min⟩ :=
    (hV_cl_comp.of_isClosed_subset isClosed_frontier frontier_subset_closure).exists_isMinOn
      hV_fr_ne (hu_cont_cl.mono frontier_subset_closure)
  set M := u y_fr
  have hmM : m < M := by
    have hy_Ω : y_fr ∈ Ω := (hV_cl_sub (frontier_subset_closure hy_fr)).2
    refine lt_of_le_of_ne (hx_min.2 hy_Ω) fun heq ↦ ?_
    have hy_not_V : y_fr ∉ V := by have h := hy_fr.2; rwa [hV_open.interior_eq] at h
    have hy_min : IsMinOn u Ω y_fr := fun x hx ↦ by
      have h1 : m ≤ u x := hx_min.2 hx
      change u x_min = u y_fr at heq
      change u y_fr ≤ u x
      linarith
    exact hy_not_V (hF ⟨hy_Ω, hy_min⟩)
  obtain ⟨R₀, hR₀⟩ := hV_cl_comp.isBounded.subset_closedBall x_min
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hdist_le : ∀ x ∈ closure V, ‖x - x_min‖ ^ 2 ≤ R ^ 2 := fun x hx ↦ by
    have h1 : ‖x - x_min‖ ≤ R :=
      (by simpa [mem_closedBall, dist_eq_norm] using hR₀ hx : ‖x - x_min‖ ≤ R₀).trans
        (le_max_left R₀ 1)
    exact sq_le_sq' (by linarith [norm_nonneg (x - x_min)]) h1
  set δ : ℝ := (M - m) / (2 * R ^ 2)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hmM) (by positivity)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - δ * ‖x - x_min‖ ^ 2
  have hg_cont : ContinuousOn g (closure V) :=
    hu_cont_cl.sub (continuousOn_const.mul
      ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
  obtain ⟨x_bar, hx_cl, hx_min_g⟩ := hV_cl_comp.exists_isMinOn
    ⟨x_min, subset_closure (hF hx_min)⟩ hg_cont
  have hx_V : x_bar ∈ V := by
    by_contra hnot
    have hx_fr : x_bar ∈ frontier V := by rw [frontier, hV_open.interior_eq]; exact ⟨hx_cl, hnot⟩
    have hδR : δ * R ^ 2 = (M - m) / 2 := by simp only [δ]; field_simp [hR_pos.ne']
    have h1 : M ≤ u x_bar := hy_fr_min hx_fr
    have h2 : ‖x_bar - x_min‖ ^ 2 ≤ R ^ 2 := hdist_le x_bar hx_cl
    have h3 : g x_bar ≤ m := by
      have hg := hx_min_g (subset_closure (hF hx_min))
      simpa [g, m] using hg
    have h4 : δ * ‖x_bar - x_min‖ ^ 2 ≤ (M - m) / 2 := by
      calc δ * ‖x_bar - x_min‖ ^ 2 ≤ δ * R ^ 2 :=
            mul_le_mul_of_nonneg_left h2 hδ_pos.le
        _ = (M - m) / 2 := hδR
    dsimp only [g] at h3
    linarith
  have hx_UΩ : x_bar ∈ U ∩ Ω := hV_cl_sub (subset_closure hx_V)
  have hloc : IsLocalMin g x_bar :=
    Filter.mem_of_superset (hV_open.mem_nhds hx_V) fun x hx ↦ hx_min_g (subset_closure hx)
  have huAt : ContDiffAt ℝ 2 u x_bar := hu.contDiffAt (hΩ.mem_nhds hx_UΩ.2)
  have hqAt : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ δ * ‖x - x_min‖ ^ 2) x_bar :=
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  refine ⟨x_bar, hx_UΩ, fun z hz ↦ ?_⟩
  have hnonneg : 0 ≤ fderiv ℝ (fderiv ℝ g) x_bar z z :=
    fderiv_fderiv_self_nonneg_of_isLocalMin
      (((huAt.sub hqAt).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
      hloc z
  have hq_d2 : fderiv ℝ (fderiv ℝ fun x : EuclideanSpace ℝ (Fin n) ↦ δ * ‖x - x_min‖ ^ 2)
      x_bar z z = 2 * δ * ‖z‖ ^ 2 := by
    have hsmul : (fun x : EuclideanSpace ℝ (Fin n) ↦ δ * ‖x - x_min‖ ^ 2) =
        δ • (fun x ↦ ‖x - x_min‖ ^ 2) := rfl
    rw [hsmul, fderiv_fderiv_const_smul]
    simp only [smul_apply, smul_eq_mul, fderiv_fderiv_norm_sq_sub_apply, real_inner_self_eq_norm_sq]
    ring
  have hg_d2 : fderiv ℝ (fderiv ℝ g) x_bar z z =
      fderiv ℝ (fderiv ℝ u) x_bar z z - 2 * δ * ‖z‖ ^ 2 := by
    have hfd_sub : fderiv ℝ g =ᶠ[𝓝 x_bar]
        fun x ↦ fderiv ℝ u x - fderiv ℝ (fun y ↦ δ * ‖y - x_min‖ ^ 2) x := by
      filter_upwards [(huAt.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)]
        with y hy
      have hqd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ δ * ‖y - x_min‖ ^ 2) y :=
        ((contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ) :
          ContDiffAt ℝ 2 _ y).differentiableAt (by norm_num))
      exact fderiv_fun_sub hy hqd
    rw [hfd_sub.fderiv_eq, fderiv_fun_sub (huAt.hasFDerivAt_fderiv le_rfl).differentiableAt
      (hqAt.hasFDerivAt_fderiv le_rfl).differentiableAt]
    simp [hq_d2]
  rw [hg_d2] at hnonneg
  have hz_pos : 0 < 2 * δ * ‖z‖ ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  linarith

end Basener

/-! ### 2. One-dimensional constant-rank strong convexity
(`\label{thm:pde-cr-onedim-strong-convexity}`) -/

section OneDimStrongConvexity

private theorem deriv_deriv_pos_of_second_deriv_eq {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {w : ℝ → ℝ} {B : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 4 w I)
    (hconv : ∀ x ∈ I, 0 ≤ deriv (deriv w) x)
    (hmin : ∃ x_min ∈ I, IsMinOn w I x_min)
    (hnonconst : ∃ x₁ ∈ I, ∃ x₂ ∈ I, w x₁ ≠ w x₂)
    (hode : ∀ x ∈ I, deriv (deriv w) x = B (w x, deriv w x))
    (hB_cd : ∀ x ∈ I, ContDiffAt ℝ 2 B (w x, deriv w x))
    (hB1_ne : ∀ x ∈ I, fderiv ℝ B (w x, deriv w x) (1, 0) ≠ 0) :
    ∀ x ∈ I, 0 < deriv (deriv w) x := by
  set v : ℝ → ℝ := deriv (deriv w)
  have hI_conv : Convex ℝ I := hI_conn.convex
  have hw'_cd : ContDiffOn ℝ 3 (deriv w) I := hw.deriv_of_isOpen hI_open (by norm_num)
  have hv_cd : ContDiffOn ℝ 2 v I := hw'_cd.deriv_of_isOpen hI_open (by norm_num)
  let γ : ℝ → ℝ × ℝ := fun x ↦ (w x, deriv w x)
  let b1 : ℝ → ℝ := fun x ↦ fderiv ℝ B (γ x) (1, 0)
  let b2 : ℝ → ℝ := fun x ↦ fderiv ℝ B (γ x) (0, 1)
  let b11 : ℝ → ℝ := fun x ↦ fderiv ℝ (fderiv ℝ B) (γ x) (1, 0) (1, 0)
  let b12 : ℝ → ℝ := fun x ↦ fderiv ℝ (fderiv ℝ B) (γ x) (1, 0) (0, 1)
  let b21 : ℝ → ℝ := fun x ↦ fderiv ℝ (fderiv ℝ B) (γ x) (0, 1) (1, 0)
  let b22 : ℝ → ℝ := fun x ↦ fderiv ℝ (fderiv ℝ B) (γ x) (0, 1) (0, 1)
  let β0 : ℝ → ℝ := fun x ↦ -(b2 x + b11 x * deriv w x / b1 x)
  let γ0 : ℝ → ℝ := fun x ↦
    -((b12 x + b21 x) * deriv w x + b22 x * v x + b1 x - b11 x * deriv w x * b2 x / b1 x)
  have hγ_cd : ∀ x ∈ I, ContDiffAt ℝ 2 γ x := fun x hx ↦
    ((hw.contDiffAt (hI_open.mem_nhds hx)).of_le (by norm_num)).prodMk
      ((hw'_cd.contDiffAt (hI_open.mem_nhds hx)).of_le (by norm_num))
  have hlin_ode : ∀ x ∈ I, deriv (deriv v) x + β0 x * deriv v x + γ0 x * v x = 0 := by
    intro x hx
    have hBx : ContDiffAt ℝ 2 B (γ x) := hB_cd x hx
    have hγx : ContDiffAt ℝ 2 γ x := hγ_cd x hx
    have hv_eq_nhds : v =ᶠ[𝓝 x] B ∘ γ :=
      Filter.mem_of_superset (hI_open.mem_nhds hx) fun y hy ↦ hode y hy
    have hγ'_at : ∀ y ∈ I, deriv γ y = (deriv w y, v y) := fun y hy ↦ by
      have h1 : HasDerivAt w (deriv w y) y :=
        ((hw.contDiffAt (hI_open.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (deriv w) (v y) y :=
        ((hw'_cd.contDiffAt (hI_open.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
      exact (h1.prodMk h2).deriv
    have hγ'' : iteratedDeriv 2 γ x = (v x, deriv v x) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨I, hI_open.mem_nhds hx, fun y hy ↦ hγ'_at y hy⟩).deriv_eq]
      have h1 : HasDerivAt (deriv w) (v x) x :=
        ((hw'_cd.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt v (deriv v x) x :=
        ((hv_cd.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
      exact (h1.prodMk h2).deriv
    have hsplit : ∀ a c : ℝ, (a, c) = a • ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) :=
      fun _ _ ↦ by ext <;> simp
    have hlin1 : ∀ a c : ℝ, fderiv ℝ B (γ x) (a, c) = a * b1 x + c * b2 x := fun a c ↦ by
      rw [hsplit a c, map_add, map_smul, map_smul]; simp [b1, b2]
    have hv' : deriv v x = b1 x * deriv w x + b2 x * v x := by
      rw [hv_eq_nhds.deriv_eq,
        ((hBx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
          (hγx.differentiableAt (by simp)).hasDerivAt).deriv, hγ'_at x hx, hlin1]
      ring
    have hv'' : deriv (deriv v) x =
        b11 x * deriv w x ^ 2 +
          ((b12 x + b21 x) * deriv w x + b22 x * v x + b1 x) * v x + b2 x * deriv v x := by
      have hcomp2 := iteratedDeriv_two_comp (f := B) (γ := γ) (t := x) hBx hγx
      rw [← hv_eq_nhds.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_one, hγ'_at x hx,
        hγ''] at hcomp2
      rw [hcomp2, hsplit (deriv w x) (v x), hlin1]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, b11, b12, b21, b22]
      ring
    have hb1 : b1 x ≠ 0 := hB1_ne x hx
    have hv'_sub : b1 x * deriv w x = deriv v x - b2 x * v x := by linarith
    rw [hv'']; simp only [β0, γ0]
    have hkill : (b11 x * deriv w x / b1 x) * deriv v x -
        (b11 x * deriv w x * b2 x / b1 x) * v x = b11 x * deriv w x ^ 2 := by
      calc (b11 x * deriv w x / b1 x) * deriv v x -
            (b11 x * deriv w x * b2 x / b1 x) * v x
          = (b11 x * deriv w x / b1 x) * (deriv v x - b2 x * v x) := by ring
        _ = (b11 x * deriv w x / b1 x) * (b1 x * deriv w x) := by rw [hv'_sub]
        _ = b11 x * deriv w x ^ 2 := by field_simp [hb1]
    linarith
  have hcoef_cont : ∀ x ∈ I, ContinuousAt β0 x ∧ ContinuousAt γ0 x := fun x hx ↦ by
    have hBx : ContDiffAt ℝ 2 B (γ x) := hB_cd x hx
    have hγc : ContinuousAt γ x := (hγ_cd x hx).continuousAt
    have hB1_c : ContinuousAt (fderiv ℝ B) (γ x) :=
      (hBx.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hB2_c : ContinuousAt (fderiv ℝ (fderiv ℝ B)) (γ x) :=
      ((hBx.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuousAt
    have h1_c : ∀ p : ℝ × ℝ, ContinuousAt (fun y ↦ fderiv ℝ B (γ y) p) x := fun p ↦
      ((ContinuousLinearMap.apply ℝ ℝ p).continuous.continuousAt.comp hB1_c).comp hγc
    have h2_c : ∀ p q : ℝ × ℝ, ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ B) (γ y) p q) x :=
      fun p q ↦ ((ContinuousLinearMap.apply ℝ ℝ q).continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) p).continuous.continuousAt.comp
          hB2_c)).comp hγc
    have hw'_c : ContinuousAt (deriv w) x := (hw'_cd.contDiffAt (hI_open.mem_nhds hx)).continuousAt
    have hv_c : ContinuousAt v x := (hv_cd.contDiffAt (hI_open.mem_nhds hx)).continuousAt
    exact ⟨((h1_c (0, 1)).add (((h2_c (1, 0) (1, 0)).mul hw'_c).div (h1_c (1, 0))
        (hB1_ne x hx))).neg,
      (((((h2_c (1, 0) (0, 1)).add (h2_c (0, 1) (1, 0))).mul hw'_c).add
        ((h2_c (0, 1) (0, 1)).mul hv_c)).add (h1_c (1, 0)) |>.sub
        ((((h2_c (1, 0) (1, 0)).mul hw'_c).mul (h1_c (0, 1))).div (h1_c (1, 0))
          (hB1_ne x hx))).neg⟩
  intro x₀ hx₀
  refine lt_of_le_of_ne (hconv x₀ hx₀) fun hv0_eq ↦ ?_
  have hv0 : v x₀ = 0 := hv0_eq.symm
  let e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let U : Set (EuclideanSpace ℝ (Fin 1)) := e ⁻¹' I
  let y₀ : EuclideanSpace ℝ (Fin 1) := x₀ • EuclideanSpace.single 0 1
  have hy₀_eval : e y₀ = x₀ := by simp [e, y₀]
  let u0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -v (e y)
  have hu0_eq : EqOn u0 (const _ (u0 y₀)) U := by
    refine eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn
      (a := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (b := fun y ↦ β0 (e y) • EuclideanSpace.single 0 1)
      (c := fun y ↦ max (-γ0 (e y)) 0)
      (hI_open.preimage e.continuous) (by simpa [U, hy₀_eval] using hx₀)
      (hI_conv.linear_preimage e.toLinearMap).isPreconnected
      (fun y hy ↦ ((hv_cd.contDiffAt (hI_open.mem_nhds hy)).comp y e.contDiff.contDiffAt).neg)
      (fun _ _ ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ ξ ↦ by
        rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, dotProduct,
          EuclideanSpace.norm_sq_eq]
        simp [sq, Real.norm_eq_abs]⟩)
      (fun _ _ ↦ isBoundedUnder_const)
      (fun y hy ↦ (((hcoef_cont (e y) hy).1.comp e.continuous.continuousAt).smul
        continuousAt_const).norm.isBoundedUnder_le)
      (fun _ _ ↦ le_max_right _ _)
      (fun y hy ↦ (((hcoef_cont (e y) hy).2.comp e.continuous.continuousAt).neg.max
        continuousAt_const).isBoundedUnder_le) ?_
      (by simp [u0, hy₀_eval, hv0])
      (fun y hy ↦ by simp only [u0, hy₀_eval, hv0, neg_zero, neg_nonpos]; exact hconv (e y) hy)
    intro y hy
    have hvAt : ContDiffAt ℝ 2 v (e y) := hv_cd.contDiffAt (hI_open.mem_nhds hy)
    have hcomp_d1 : fderiv ℝ u0 y (EuclideanSpace.single 0 1) = -deriv v (e y) := by
      have hcomp :
          HasFDerivAt u0 ((-deriv v (e y)) • (e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) y :=
        ((hvAt.differentiableAt (by simp)).hasDerivAt.neg).comp_hasFDerivAt y e.hasFDerivAt
      rw [hcomp.fderiv]
      simp [e]
    have hcomp_d2 : fderiv ℝ (fderiv ℝ u0) y (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) = -deriv (deriv v) (e y) := by
      have h := fderiv_fderiv_scalar_comp_apply (φ := fun t ↦ -v t) (f := fun z ↦ e z)
        hvAt.neg e.contDiff.contDiffAt (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
      have he1 : fderiv ℝ (fun z ↦ e z) y (EuclideanSpace.single 0 1) = 1 := by
        rw [e.fderiv]; simp [e]
      have he2 : fderiv ℝ (fderiv ℝ fun z ↦ e z) y = 0 := by
        have hf : fderiv ℝ (fun z ↦ e z) = fun _ ↦ e := funext fun _ ↦ e.fderiv
        rw [hf]; exact fderiv_const_apply e
      change fderiv ℝ (fderiv ℝ ((fun t ↦ -v t) ∘ fun z ↦ e z)) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = -deriv (deriv v) (e y)
      rw [h, he1, he2]; simp [iteratedDeriv_succ]
    simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, map_smul, smul_eq_mul,
      hcomp_d2, hcomp_d1]
    have hode_y := hlin_ode (e y) hy
    have hrhs : (-γ0 (e y)) * u0 y = -deriv (deriv v) (e y) + β0 (e y) * -deriv v (e y) := by
      change (-γ0 (e y)) * (-v (e y)) = -deriv (deriv v) (e y) + β0 (e y) * -deriv v (e y)
      linarith
    exact (mul_le_mul_of_nonpos_right (le_max_left (-γ0 (e y)) 0)
      (neg_nonpos.mpr (hconv (e y) hy))).trans hrhs.le
  have hv_zero : ∀ x ∈ I, deriv (deriv w) x = 0 := fun x hx ↦ by
    have h := hu0_eq (show x • EuclideanSpace.single 0 1 ∈ U by simp [U, e, hx])
    have he_val : e (x • EuclideanSpace.single 0 1) = x := by simp [e]
    change -v (e (x • EuclideanSpace.single 0 1)) = -v (e y₀) at h
    rw [he_val, hy₀_eval, hv0, neg_zero, neg_eq_zero] at h
    exact h
  obtain ⟨x_min, hx_min, hmin_on⟩ := hmin
  have hw'_const : ∀ x ∈ I, deriv w x = deriv w x_min := fun x hx ↦
    hI_open.is_const_of_deriv_eq_zero hI_conn (hw'_cd.differentiableOn (by simp))
      (fun y hy ↦ hv_zero y hy) hx hx_min
  have hw'_min : deriv w x_min = 0 :=
    (hmin_on.isLocalMin (hI_open.mem_nhds hx_min)).deriv_eq_zero
  have hw_const : ∀ x ∈ I, w x = w x_min := fun x hx ↦
    hI_open.is_const_of_deriv_eq_zero hI_conn (hw.differentiableOn (by simp))
      (fun y hy ↦ show deriv w y = 0 by rw [hw'_const y hy, hw'_min]) hx hx_min
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnonconst
  exact hne ((hw_const x₁ hx₁).trans (hw_const x₂ hx₂).symm)

/-- **One-dimensional strong convexity** (`\label{thm:pde-cr-onedim-strong-convexity}`, 1D case on
`Ioo a b`). Let `w ∈ C⁴(Ioo a b)` be convex (`0 ≤ w''`), non-constant with an interior minimum,
and satisfy `w''(x) = B (w x, w' x)` where `B` is `C²` along `(w, w')` with
`∂₁ B (w x, w' x) ≠ 0` on `Ioo a b`. Then `0 < w''(x)` for all `x ∈ Ioo a b`. -/
theorem isLocallyStronglyConvexOn_oneDim_of_second_deriv_eq {a b : ℝ}
    {w : ℝ → ℝ} {B : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 4 w (Set.Ioo a b))
    (hconv : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv (deriv w) x)
    (hmin : ∃ x_min ∈ Set.Ioo a b, IsMinOn w (Set.Ioo a b) x_min)
    (hnonconst : ∃ x₁ ∈ Set.Ioo a b, ∃ x₂ ∈ Set.Ioo a b, w x₁ ≠ w x₂)
    (hode : ∀ x ∈ Set.Ioo a b, deriv (deriv w) x = B (w x, deriv w x))
    (hB_cd : ∀ x ∈ Set.Ioo a b, ContDiffAt ℝ 2 B (w x, deriv w x))
    (hB1_ne : ∀ x ∈ Set.Ioo a b, fderiv ℝ B (w x, deriv w x) (1, 0) ≠ 0) :
    ∀ x ∈ Set.Ioo a b, 0 < deriv (deriv w) x :=
  deriv_deriv_pos_of_second_deriv_eq isOpen_Ioo isPreconnected_Ioo hw hconv hmin hnonconst
    hode hB_cd hB1_ne

/-- **One-dimensional strong convexity on `EuclideanSpace ℝ (Fin 1)`**
(`\label{thm:pde-cr-onedim-strong-convexity}`, `N = 1`). On an open preconnected set
`Ω ⊆ EuclideanSpace ℝ (Fin 1)`, a convex `C⁴` solution of `Δ w = B (w, ∇w)` with `C²`
right-hand side and `∂₁ B ≠ 0` that is non-constant with an interior minimum is locally strongly
convex on `Ω`. -/
theorem isLocallyStronglyConvexOn_finOne_of_laplacian_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {w : EuclideanSpace ℝ (Fin 1) → ℝ} {B : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ}
    (hw : ContDiffOn ℝ 4 w Ω)
    (hconv : ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin 1), 0 ≤ fderiv ℝ (fderiv ℝ w) x z z)
    (hmin : ∃ x_min ∈ Ω, IsMinOn w Ω x_min)
    (hnonconst : ∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, w x₁ ≠ w x₂)
    (hpde : ∀ x ∈ Ω, Δ w x = B (w x, gradient w x))
    (hB_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 B (w x, gradient w x))
    (hB1_ne : ∀ x ∈ Ω, fderiv ℝ B (w x, gradient w x) (1, 0) ≠ 0) :
    IsLocallyStronglyConvexOn w Ω := by
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  let e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hιe : ∀ x : EuclideanSpace ℝ (Fin 1), ι (e x) = x := fun x ↦ by
    ext i; fin_cases i; simp [ι, e]
  have heι : ∀ t : ℝ, e (ι t) = t := fun t ↦ by simp [ι, e]
  have hι_deriv : ∀ t : ℝ, HasDerivAt ι (EuclideanSpace.single 0 1) t := fun t ↦ by
    simpa [ι] using ι.hasFDerivAt.hasDerivAt (x := t)
  let I : Set ℝ := ι ⁻¹' Ω
  have hI_conn : IsPreconnected I := by
    have heq : I = e '' Ω := by
      ext t
      exact ⟨fun ht ↦ ⟨ι t, ht, heι t⟩, by rintro ⟨x, hx, rfl⟩; simpa [I, hιe x] using hx⟩
    rw [heq]; exact hΩ_conn.image e e.continuous.continuousOn
  let w₁ : ℝ → ℝ := w ∘ ι
  let B₁ : ℝ × ℝ → ℝ := fun p ↦ B (p.1, ι p.2)
  have hw₁_grad : ∀ t ∈ I, ι (deriv w₁ t) = gradient w (ι t) := fun t ht ↦ by
    have h := ((hw.contDiffAt (hΩ_open.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt t (hι_deriv t)
    have hd : deriv w₁ t = (gradient w (ι t)) 0 := by
      rw [show deriv w₁ t = fderiv ℝ w (ι t) (EuclideanSpace.single 0 1) from h.deriv,
        ← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp
    rw [hd]; exact hιe (gradient w (ι t))
  have hw₁_d2 : ∀ t ∈ I, deriv (deriv w₁) t = Δ w (ι t) := fun t ht ↦ by
    have h := iteratedDeriv_two_comp (f := w) (γ := ι) (t := t)
      ((hw.contDiffAt (hΩ_open.mem_nhds ht)).of_le (by norm_num)) ι.contDiff.contDiffAt
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    have hι'' : iteratedDeriv 2 ι t = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv ι = fun _ ↦ EuclideanSpace.single 0 1 from funext fun s ↦ (hι_deriv s).deriv,
        deriv_const]
    rw [h, (hι_deriv t).deriv, hι'', map_zero, add_zero,
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis w
        (EuclideanSpace.basisFun (Fin 1) ℝ)) (ι t)]
    simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  have hw₁_pos : ∀ t ∈ I, 0 < deriv (deriv w₁) t := by
    refine deriv_deriv_pos_of_second_deriv_eq (B := B₁) (hΩ_open.preimage ι.continuous) hI_conn
      (hw.comp ι.contDiff.contDiffOn fun _ ht ↦ ht)
      (fun t ht ↦ by
        rw [hw₁_d2 t ht, congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis w
          (EuclideanSpace.basisFun (Fin 1) ℝ)) (ι t)]
        simpa [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply] using
          hconv (ι t) ht (EuclideanSpace.single 0 1))
      ?_ ?_
      (fun t ht ↦ by rw [hw₁_d2 t ht, hpde (ι t) ht]; simp [B₁, w₁, hw₁_grad t ht])
      (fun t ht ↦ by
        have hpair : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, ι p.2)) (w₁ t, deriv w₁ t) :=
          contDiffAt_fst.prodMk (ι.contDiff.contDiffAt.comp _ contDiffAt_snd)
        exact (by simpa [w₁, hw₁_grad t ht] using hB_cd (ι t) ht :
          ContDiffAt ℝ 2 B (w₁ t, ι (deriv w₁ t))).comp (w₁ t, deriv w₁ t) hpair)
      (fun t ht ↦ by
        let L : ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 1) :=
          (ContinuousLinearMap.id ℝ ℝ).prodMap ι
        have hBd :
            HasFDerivAt B (fderiv ℝ B (w (ι t), gradient w (ι t))) (L (w₁ t, deriv w₁ t)) := by
          simpa [L, w₁, hw₁_grad t ht] using
            ((hB_cd (ι t) ht).differentiableAt (by simp)).hasFDerivAt
        rw [show B₁ = B ∘ L from rfl, (hBd.comp _ L.hasFDerivAt).fderiv]
        simpa [L] using hB1_ne (ι t) ht)
    · obtain ⟨x_min, hx_min, hmin_on⟩ := hmin
      exact ⟨e x_min, by simpa [I, hιe x_min] using hx_min,
        fun t ht ↦ by simpa [w₁, hιe x_min] using hmin_on ht⟩
    · obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnonconst
      exact ⟨e x₁, by simpa [I, hιe x₁] using hx₁, e x₂, by simpa [I, hιe x₂] using hx₂,
        by simpa [w₁, hιe x₁, hιe x₂] using hne⟩
  refine isLocallyStronglyConvexOn_def.mpr ⟨hw.of_le (by norm_num), fun x hx z hz ↦ ?_⟩
  have hz_eq : z = (z 0) • EuclideanSpace.single 0 1 := (hιe z).symm
  have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (by rw [hz_eq, h0, zero_smul])
  have hpos_e0 : 0 < fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) := by
    have h := hw₁_pos (e x) (by simpa [I, hιe x] using hx)
    rw [hw₁_d2 (e x) (by simpa [I, hιe x] using hx), hιe x,
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis w
        (EuclideanSpace.basisFun (Fin 1) ℝ)) x] at h
    simpa [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply] using h
  rw [hz_eq]; simp only [map_smul, smul_apply, smul_eq_mul]; nlinarith [mul_self_pos.mpr hz0]

end OneDimStrongConvexity

/-! ### 3. Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`
(`\label{ex:pde-cr-onedim-witnesses}`) -/

section Witnesses

private theorem gradient_norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  apply ext_inner_right ℝ; intro y
  rw [inner_gradient_left, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv, inner_smul_left]; simp

/-- The squared norm `‖·‖²` on `EuclideanSpace ℝ (Fin 2)` is strongly convex on `Set.univ`. -/
theorem isStronglyConvexOn_norm_sq_finTwo :
    IsStronglyConvexOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) Set.univ := by
  refine isStronglyConvexOn_def.mpr
    ⟨(contDiff_id.norm_sq ℝ).contDiffOn, 2, by norm_num, fun x _ z ↦ ?_⟩
  have h := fderiv_fderiv_norm_sq_sub_apply (0 : EuclideanSpace ℝ (Fin 2)) x z z
  simp only [sub_zero, real_inner_self_eq_norm_sq] at h; rw [h]

/-- `‖·‖²` on `EuclideanSpace ℝ (Fin 2)` is locally strongly convex on `Set.univ`. -/
theorem isLocallyStronglyConvexOn_norm_sq_finTwo :
    IsLocallyStronglyConvexOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) Set.univ :=
  isStronglyConvexOn_norm_sq_finTwo.isLocallyStronglyConvexOn

/-- `-‖·‖²` on `EuclideanSpace ℝ (Fin 2)` is strongly concave on `Set.univ`. -/
theorem isStronglyConcaveOn_neg_norm_sq_finTwo :
    IsStronglyConcaveOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2)) Set.univ :=
  isStronglyConcaveOn_iff_neg.mpr (by simpa [Pi.neg_def] using isStronglyConvexOn_norm_sq_finTwo)

/-- `-‖·‖²` on `EuclideanSpace ℝ (Fin 2)` is locally strongly concave on `Set.univ`. -/
theorem isLocallyStronglyConcaveOn_neg_norm_sq_finTwo :
    IsLocallyStronglyConcaveOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2)) Set.univ :=
  isStronglyConcaveOn_neg_norm_sq_finTwo.isLocallyStronglyConcaveOn

/-- The zero function on `EuclideanSpace ℝ (Fin 2)` is not locally strongly convex. -/
theorem not_isLocallyStronglyConvexOn_zero_finTwo :
    ¬ IsLocallyStronglyConvexOn (0 : EuclideanSpace ℝ (Fin 2) → ℝ) Set.univ := fun h ↦ by
  have hpos := (isLocallyStronglyConvexOn_def.mp h).2 0 (Set.mem_univ _)
    (EuclideanSpace.single 0 1) (by simp)
  simp at hpos

/-- The zero function on `EuclideanSpace ℝ (Fin 2)` is not locally strongly concave. -/
theorem not_isLocallyStronglyConcaveOn_zero_finTwo :
    ¬ IsLocallyStronglyConcaveOn (0 : EuclideanSpace ℝ (Fin 2) → ℝ) Set.univ := fun h ↦ by
  have hneg := (isLocallyStronglyConcaveOn_def.mp h).2 0 (Set.mem_univ _)
    (EuclideanSpace.single 0 1) (by simp)
  simp at hneg

/-- The zero function on `EuclideanSpace ℝ (Fin 2)` is not strongly convex. -/
theorem not_isStronglyConvexOn_zero_finTwo :
    ¬ IsStronglyConvexOn (0 : EuclideanSpace ℝ (Fin 2) → ℝ) Set.univ := fun h ↦
  not_isLocallyStronglyConvexOn_zero_finTwo h.isLocallyStronglyConvexOn

/-- The zero function on `EuclideanSpace ℝ (Fin 2)` is not strongly concave. -/
theorem not_isStronglyConcaveOn_zero_finTwo :
    ¬ IsStronglyConcaveOn (0 : EuclideanSpace ℝ (Fin 2) → ℝ) Set.univ := fun h ↦
  not_isLocallyStronglyConcaveOn_zero_finTwo h.isLocallyStronglyConcaveOn

/-- At any nonzero point `x` in `EuclideanSpace ℝ (Fin 2)`, the level set of `‖·‖²` has positive
definite second fundamental form. -/
theorem levelSetSecondFundForm_norm_sq_finTwo_pos {x z : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (hz : z ≠ 0) :
    0 < levelSetSecondFundForm (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x z := by
  have h := fderiv_fderiv_norm_sq_sub_apply (0 : EuclideanSpace ℝ (Fin 2)) x z z
  simp only [sub_zero, real_inner_self_eq_norm_sq] at h
  rw [levelSetSecondFundForm_def, h, gradient_norm_sq_finTwo, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_pos (mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hz)))
    (mul_pos zero_lt_two (norm_pos_iff.mpr hx))

/-- The unit circle level set of `‖·‖²` at `e₀ ∈ EuclideanSpace ℝ (Fin 2)` has positive mean
curvature. -/
theorem levelSetMeanCurvature_norm_sq_finTwo_pos :
    0 < levelSetMeanCurvature (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (EuclideanSpace.single 0 1) := by
  have he0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simp
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (EuclideanSpace.single 0 1) ≠ 0 := by
    rw [gradient_norm_sq_finTwo]; exact smul_ne_zero two_ne_zero he0
  exact levelSetMeanCurvature_pos_of_posDef_secondFundForm le_rfl hgrad fun z _ hz ↦
    levelSetSecondFundForm_norm_sq_finTwo_pos he0 hz

end Witnesses

end PaperLib.PDE
