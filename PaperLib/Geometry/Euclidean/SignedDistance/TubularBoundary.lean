/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces
public import PaperLib.Geometry.Euclidean.SignedDistance.Weingarten

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# `C^k` Bounded Domains, Boundary Normal Cones, and Positive Federer Reach

Foundational theory (Lean with standard axioms) for `C^k` and `C^{k,α}` bounded Euclidean domains
`Ω ⊆ EuclideanSpace ℝ (Fin d)`, global `C^k` defining functions, contingent tangent cones and
Federer normal cones along `∂Ω`, and strictly positive Federer reach of `∂Ω`.

## Main declarations

* `EuclideanGeometry.IsCkBoundedDomain`, `EuclideanGeometry.IsCkHolderBoundedDomain`: `C^k` and
  `C^{k,α}` bounded domain predicates on `EuclideanSpace ℝ (Fin d)` together with monotonicity,
  Euclidean ball witnesses, and unbounded non-examples.
* `EuclideanGeometry.frontier_nonempty_of_isCkBoundedDomain`: nonemptiness of `frontier Ω` for a
  nonempty bounded open subset of `EuclideanSpace ℝ (Fin d)` when `0 < d`.
* `EuclideanGeometry.localDefiningFunction_gradient_pos_collinear`: positive collinearity of
  gradients of two `C^1` local defining functions at any boundary point.
* `EuclideanGeometry.exists_globalCkDefiningFunction`: existence of a global `C^k` defining
  function `ρ` (`1 ≤ k`) positive on `Ω`, zero on `frontier Ω` with `∇ρ ≠ 0`, and negative on
  `(closure Ω)ᶜ`.
* `EuclideanGeometry.posTangentConeAt_frontier_eq_orthogonal`,
  `EuclideanGeometry.federerNormalCone_frontier_eq`: identification of the contingent tangent cone
  and Federer normal cone at `x ∈ frontier Ω`.
* `EuclideanGeometry.federerReachEdist_frontier_pos_of_isCkBoundedDomain`: strictly positive
  Federer reach of `frontier Ω` for nonempty `C^k` bounded domains (`2 ≤ k`, `0 < d`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### `C^k` and `C^{k,α}` Bounded Domains -/

section DomainPredicates

variable {d : ℕ}

/-- A subset `Ω ⊆ EuclideanSpace ℝ (Fin d)` is a `C^k` bounded domain if it is open, bounded, and
every boundary point `x₀ ∈ frontier Ω` admits an open neighborhood `V` and a global `C^k` function
`φ` with `φ x₀ = 0`, `gradient φ x₀ ≠ 0`, and `V ∩ Ω = V ∩ {x | φ x < 0}`. -/
def IsCkBoundedDomain (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ (k : WithTop ℕ∞) φ ∧ φ x₀ = 0 ∧
          gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}

/-- Definitional unfolding of `EuclideanGeometry.IsCkBoundedDomain`. -/
theorem isCkBoundedDomain_def (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsCkBoundedDomain k Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ (k : WithTop ℕ∞) φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}) := by
  rw [IsCkBoundedDomain]

/-- Equivalence characterization of `EuclideanGeometry.IsCkBoundedDomain`. -/
@[grind =]
theorem isCkBoundedDomain_iff {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsCkBoundedDomain k Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ (k : WithTop ℕ∞) φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0} := by
  rw [isCkBoundedDomain_def]

/-- A subset `Ω ⊆ EuclideanSpace ℝ (Fin d)` is a `C^{k,α}` bounded domain if it is open, bounded,
and every boundary point `x₀ ∈ frontier Ω` admits a bounded open neighborhood `V` and a defining
function `φ ∈ PaperLib.PDE.DomainCkHolderSpace k α V ℝ` with `φ.toAmbientFun x₀ = 0`,
`gradient φ.toAmbientFun x₀ ≠ 0`, and `V ∩ Ω = V ∩ {x | φ.toAmbientFun x < 0}`. -/
def IsCkHolderBoundedDomain (k : ℕ) (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (φ : PaperLib.PDE.DomainCkHolderSpace k α V ℝ),
        x₀ ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧ φ.toAmbientFun x₀ = 0 ∧
          gradient φ.toAmbientFun x₀ ≠ 0 ∧
          (V : Set (EuclideanSpace ℝ (Fin d))) ∩ Ω =
            (V : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | φ.toAmbientFun x < 0}

/-- Definitional unfolding of `EuclideanGeometry.IsCkHolderBoundedDomain`. -/
theorem isCkHolderBoundedDomain_def (k : ℕ) (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsCkHolderBoundedDomain k α Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
            (φ : PaperLib.PDE.DomainCkHolderSpace k α V ℝ),
            x₀ ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧ φ.toAmbientFun x₀ = 0 ∧
              gradient φ.toAmbientFun x₀ ≠ 0 ∧
              (V : Set (EuclideanSpace ℝ (Fin d))) ∩ Ω =
                (V : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | φ.toAmbientFun x < 0}) := by
  rw [IsCkHolderBoundedDomain]

/-- Equivalence characterization of `EuclideanGeometry.IsCkHolderBoundedDomain`. -/
@[grind =]
theorem isCkHolderBoundedDomain_iff {k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsCkHolderBoundedDomain k α Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
            (φ : PaperLib.PDE.DomainCkHolderSpace k α V ℝ),
            x₀ ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧ φ.toAmbientFun x₀ = 0 ∧
              gradient φ.toAmbientFun x₀ ≠ 0 ∧
              (V : Set (EuclideanSpace ℝ (Fin d))) ∩ Ω =
                (V : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | φ.toAmbientFun x < 0} := by
  rw [isCkHolderBoundedDomain_def]

section BasicProps

variable {k : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- A `C^k` bounded domain is open. -/
theorem IsCkBoundedDomain.isOpen (hΩ : IsCkBoundedDomain k Ω) : IsOpen Ω := hΩ.1

/-- A `C^k` bounded domain is bounded. -/
theorem IsCkBoundedDomain.isBounded (hΩ : IsCkBoundedDomain k Ω) : Bornology.IsBounded Ω := hΩ.2.1

/-- The closure of a `C^k` bounded domain is compact. -/
theorem IsCkBoundedDomain.isCompact_closure (hΩ : IsCkBoundedDomain k Ω) :
    IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

/-- The topological frontier of a `C^k` bounded domain is compact. -/
theorem IsCkBoundedDomain.isCompact_frontier (hΩ : IsCkBoundedDomain k Ω) :
    IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- A `C^k` bounded domain is also a `C^m` bounded domain for every `m ≤ k`. -/
theorem IsCkBoundedDomain.mono {m : ℕ} (hΩ : IsCkBoundedDomain k Ω) (hm : m ≤ k) :
    IsCkBoundedDomain m Ω := by
  refine ⟨hΩ.1, hΩ.2.1, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V, φ, hV, hxV, hφ, h0, hgrad, hset⟩ := hΩ.2.2 x₀ hx₀
  exact ⟨V, φ, hV, hxV, hφ.of_le (by exact_mod_cast hm), h0, hgrad, hset⟩

/-- Every `TauCeti.PDE.IsSmoothBoundedDomain` is a `C^k` bounded domain for every `k : ℕ`. -/
theorem isCkBoundedDomain_of_isSmoothBoundedDomain
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (k : ℕ) : IsCkBoundedDomain k Ω := by
  refine ⟨hΩ.isOpen, hΩ.isBounded, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V, φ, hV, hxV, hφ, h0, hgrad, hset⟩ :=
    (TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
  exact ⟨V, φ, hV, hxV, hφ.of_le (WithTop.coe_le_coe.mpr le_top), h0, hgrad, hset⟩

/-- A `C^{k,α}` bounded domain is open. -/
theorem IsCkHolderBoundedDomain.isOpen (hΩ : IsCkHolderBoundedDomain k α Ω) : IsOpen Ω := hΩ.1

/-- A `C^{k,α}` bounded domain is bounded. -/
theorem IsCkHolderBoundedDomain.isBounded (hΩ : IsCkHolderBoundedDomain k α Ω) :
    Bornology.IsBounded Ω := hΩ.2.1

private lemma contDiff_bump_mul_ambient {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hV : IsOpen V) (hxV : x₀ ∈ V) (hg : ContDiffOn ℝ (k : WithTop ℕ∞) g V) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin d))) (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ V ∧ ContDiff ℝ (k : WithTop ℕ∞) ψ ∧
        ∀ x ∈ W, ψ x = g x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x₀ hxV
  let χ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ x * g x
  refine ⟨Metric.ball x₀ (r / 4), ψ, Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    hball.trans' (Metric.ball_subset_ball (by linarith)), ?_, fun x hx ↦ ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx_cb : x ∈ Metric.closedBall x₀ (r / 2)
    · have hxV' : x ∈ V := hball (Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp hx_cb).trans_lt (by linarith)))
      have hg_at : ContDiffAt ℝ (k : WithTop ℕ∞) g x := (hg x hxV').contDiffAt (hV.mem_nhds hxV')
      have hχ_at : ContDiffAt ℝ (k : WithTop ℕ∞) χ x :=
        (χ.contDiff (n := (k : ℕ∞))).contDiffAt
      exact hχ_at.mul hg_at
    · rw [Metric.mem_closedBall, not_le] at hx_cb
      have hU : IsOpen {y : EuclideanSpace ℝ (Fin d) | r / 2 < dist y x₀} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hev : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU.mem_nhds hx_cb] with y hy
        simp [ψ, χ.zero_of_le_dist hy.le]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · simp [ψ, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]

/-- Every `C^{k,α}` bounded domain is a `C^k` bounded domain. -/
theorem IsCkHolderBoundedDomain.isCkBoundedDomain (hΩ : IsCkHolderBoundedDomain k α Ω) :
    IsCkBoundedDomain k Ω := by
  refine ⟨hΩ.1, hΩ.2.1, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V, φ, hxV, h0, hgrad, hset⟩ := hΩ.2.2 x₀ hx₀
  obtain ⟨W, ψ, hW, hxW, hWV, hψ_cd, hψ_eq⟩ :=
    contDiff_bump_mul_ambient V.isOpen hxV φ.contDiffOn
  have hev : ψ =ᶠ[𝓝 x₀] φ.toAmbientFun :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hW.mem_nhds hxW, hψ_eq⟩
  have hgrad_eq : gradient ψ x₀ = gradient φ.toAmbientFun x₀ := by
    simp [gradient, hev.fderiv_eq]
  refine ⟨W, ψ, hW, hxW, hψ_cd, by rw [hψ_eq x₀ hxW, h0], by rwa [hgrad_eq], ?_⟩
  ext x
  refine ⟨fun ⟨hxW, hxΩ⟩ ↦ ⟨hxW, ?_⟩, fun ⟨hxW, hxlt⟩ ↦ ⟨hxW, ?_⟩⟩
  · have hmem : x ∈ (V : Set _) ∩ {y | φ.toAmbientFun y < 0} := hset ▸ ⟨hWV hxW, hxΩ⟩
    simpa [Set.mem_ofPred_eq, hψ_eq x hxW] using hmem.2
  · have hlt : φ.toAmbientFun x < 0 := by
      simpa [Set.mem_ofPred_eq, hψ_eq x hxW] using hxlt
    have hmem : x ∈ (V : Set _) ∩ Ω := hset.symm ▸ ⟨hWV hxW, hlt⟩
    exact hmem.2

/-- Every open Euclidean ball of positive radius is a `C^k` bounded domain. -/
theorem isCkBoundedDomain_ball (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    IsCkBoundedDomain k (Metric.ball x₀ R) :=
  isCkBoundedDomain_of_isSmoothBoundedDomain (TauCeti.PDE.isSmoothBoundedDomain_ball x₀ hR) k

/-- Every open Euclidean ball of positive radius is a `C^{k,α}` bounded domain for `0 < α ≤ 1`. -/
theorem isCkHolderBoundedDomain_ball (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (k : ℕ) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsCkHolderBoundedDomain k α (Metric.ball x₀ R) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, fun y hy ↦ ?_⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Metric.ball x₀ (R + 1), Metric.isOpen_ball⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - x₀‖ ^ 2 - R ^ 2
  have hg_cd_top : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hfn : g = fun x ↦ inner ℝ (x - x₀) (x - x₀) - R ^ 2 := by
      ext x; simp [g]
    rw [hfn]
    exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).sub
      contDiff_const
  have hg_cd : ContDiffOn ℝ k g V :=
    (hg_cd_top.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hg_bdd : ∀ i ≤ k, ∃ C, ∀ x ∈ (V : Set _), ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C := by
    intro i _
    have hcont : Continuous (fun x ↦ ‖_root_.iteratedFDeriv ℝ i g x‖) :=
      (hg_cd_top.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (R + 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨C, fun x hx ↦ ?_⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hC x (Metric.ball_subset_closedBall hx)
  have hk1_bdd : ∃ C, ∀ x ∈ (V : Set _), ‖_root_.iteratedFDeriv ℝ (k + 1) g x‖ ≤ C := by
    have hcont : Continuous (fun x ↦ ‖_root_.iteratedFDeriv ℝ (k + 1) g x‖) :=
      (hg_cd_top.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (R + 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨C, fun x hx ↦ ?_⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hC x (Metric.ball_subset_closedBall hx)
  obtain ⟨C, hC⟩ := hk1_bdd
  let curryL : (EuclideanSpace ℝ (Fin d) [×k + 1]→L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) [×k]→L[ℝ] ℝ) :=
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ).toContinuousLinearEquiv
  have hlip1 : HolderOnWith (max C 0).toNNReal 1 (_root_.iteratedFDeriv ℝ k g) (V : Set _) := by
    have hl : LipschitzOnWith (max C 0).toNNReal (_root_.iteratedFDeriv ℝ k g) (V : Set _) :=
      (convex_ball x₀ (R + 1)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (f' := fun x ↦ curryL (_root_.iteratedFDeriv ℝ (k + 1) g x))
        (fun x hx ↦ by
          have hdiff := (hg_cd_top.contDiffAt (x := x)).differentiableAt_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
          have hf := hdiff.hasFDerivAt
          rw [fderiv_iteratedFDeriv, Function.comp_apply] at hf
          exact hf.hasFDerivWithinAt)
        (fun x hx ↦ by
          have hnorm : ‖curryL (_root_.iteratedFDeriv ℝ (k + 1) g x)‖ =
              ‖_root_.iteratedFDeriv ℝ (k + 1) g x‖ :=
            (continuousMultilinearCurryLeftEquiv ℝ
              (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ).norm_map _
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
          exact hnorm.trans_le ((hC x hx).trans (le_max_left C 0)))
    exact hl.holderOnWith
  have hV_bdd : Bornology.IsBounded (V : Set (EuclideanSpace ℝ (Fin d))) := Metric.isBounded_ball
  let K : ℝ≥0 := (max C 0).toNNReal *
    (Metric.diam (V : Set (EuclideanSpace ℝ (Fin d)))).toNNReal ^ ((1 : ℝ) - (α : ℝ))
  have hg_holder : HolderOnWith K α (_root_.iteratedFDeriv ℝ k g) (V : Set _) := by
    intro x hx y hy
    have h1 := hlip1 x hx y hy
    have hdiam : edist x y ≤
        ((Metric.diam (V : Set (EuclideanSpace ℝ (Fin d)))).toNNReal : ℝ≥0∞) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem hV_bdd hx hy)
    rcases eq_or_ne (edist x y) 0 with h0 | hne
    · simp only [h0, ENNReal.zero_rpow_of_pos (NNReal.coe_pos.2 hα0), mul_zero] at h1 ⊢
      simpa only [NNReal.coe_one, ENNReal.rpow_one, mul_zero] using h1
    · have htop : edist x y ≠ ⊤ := edist_ne_top x y
      have hpow : edist x y ^ ((1 : ℝ≥0) : ℝ) =
          edist x y ^ ((1 : ℝ) - (α : ℝ)) * edist x y ^ (α : ℝ) := by
        rw [← ENNReal.rpow_add _ _ hne htop]; simp
      have hsub_nn : (0 : ℝ) ≤ (1 : ℝ) - (α : ℝ) := sub_nonneg.2 (by exact_mod_cast hα1)
      calc edist (_root_.iteratedFDeriv ℝ k g x) (_root_.iteratedFDeriv ℝ k g y)
          ≤ ((max C 0).toNNReal : ℝ≥0∞) * edist x y ^ ((1 : ℝ≥0) : ℝ) := h1
        _ = ((max C 0).toNNReal : ℝ≥0∞) *
            (edist x y ^ ((1 : ℝ) - (α : ℝ)) * edist x y ^ (α : ℝ)) := by rw [hpow]
        _ ≤ ((max C 0).toNNReal : ℝ≥0∞) *
            (((Metric.diam (V : Set (EuclideanSpace ℝ (Fin d)))).toNNReal : ℝ≥0∞) ^
                ((1 : ℝ) - (α : ℝ)) * edist x y ^ (α : ℝ)) := by gcongr
        _ = (K : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
            dsimp only [K]; push_cast; rw [← ENNReal.coe_rpow_of_nonneg _ hsub_nn]; ring
  let φ : PaperLib.PDE.DomainCkHolderSpace k α V ℝ :=
    PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn (convex_ball x₀ (R + 1)) g hg_cd hg_bdd hα0
      hg_holder
  have hV_eq : ∀ z ∈ (V : Set _), φ.toAmbientFun z = g z := fun z hz ↦ by
    rw [PaperLib.PDE.DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hz)]
    exact PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn_apply_of_mem (convex_ball x₀ (R + 1))
      g hg_cd hg_bdd hα0 hg_holder hz
  have hy_cl : y ∈ Metric.closedBall x₀ R := by
    have : frontier (Metric.ball x₀ R) = Metric.sphere x₀ R := frontier_ball x₀ hR.ne'
    rw [this] at hy
    exact Metric.sphere_subset_closedBall hy
  have hy_sph : y ∈ Metric.sphere x₀ R := by rwa [frontier_ball x₀ hR.ne'] at hy
  have hyV : y ∈ (V : Set _) := Metric.closedBall_subset_ball (by linarith) hy_cl
  have hev : φ.toAmbientFun =ᶠ[𝓝 y] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(V : Set _), V.isOpen.mem_nhds hyV, fun _ hz ↦ hV_eq _ hz⟩
  have hg_sub : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - x₀‖ ^ 2 - R ^ 2) =
      (fun x ↦ ‖x - x₀‖ ^ 2) - (fun _ ↦ R ^ 2) := rfl
  have hgrad_g : gradient g y ≠ 0 := by
    have hdiff : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - x₀‖ ^ 2) y := by
      have : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - x₀‖ ^ 2) =
          fun x ↦ inner ℝ (x - x₀) (x - x₀) := funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
      rw [this]
      exact ((contDiff_id.sub contDiff_const).inner ℝ
        (contDiff_id.sub contDiff_const)).differentiable (n := ∞) (by simp) y
    have hgs : gradient g y = gradient (fun x ↦ ‖x - x₀‖ ^ 2) y := by
      change gradient ((fun x ↦ ‖x - x₀‖ ^ 2) - (fun _ ↦ R ^ 2)) y = _
      rw [TauCeti.gradient_sub hdiff (differentiableAt_const (R ^ 2))]
      simp [gradient]
    rw [hgs, TauCeti.gradient_norm_sq_sub]
    refine smul_ne_zero two_ne_zero fun h0 ↦ ?_
    have hnorm : ‖y - x₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hy_sph
    rw [h0, norm_zero] at hnorm; linarith
  have hgrad_φ : gradient φ.toAmbientFun y = gradient g y := by
    simp [gradient, hev.fderiv_eq]
  refine ⟨V, φ, hyV, ?_, by rwa [hgrad_φ], ?_⟩
  · rw [hev.eq_of_nhds]; dsimp only [g]
    have : ‖y - x₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hy_sph
    rw [this, sub_self]
  · ext z
    refine ⟨fun ⟨hzV, hzB⟩ ↦ ⟨hzV, ?_⟩, fun ⟨hzV, hzlt⟩ ↦ ⟨hzV, ?_⟩⟩
    · change φ.toAmbientFun z < 0
      rw [hV_eq z hzV]
      have hdist : ‖z - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
      change ‖z - x₀‖ ^ 2 - R ^ 2 < 0
      nlinarith [norm_nonneg (z - x₀)]
    · change φ.toAmbientFun z < 0 at hzlt
      rw [hV_eq z hzV] at hzlt
      change ‖z - x₀‖ ^ 2 - R ^ 2 < 0 at hzlt
      rw [Metric.mem_ball, dist_eq_norm]
      nlinarith [norm_nonneg (z - x₀)]

/-- When `0 < d`, `Set.univ` is not a `C^k` bounded domain. -/
theorem not_isCkBoundedDomain_univ (hd : 0 < d) (k : ℕ) :
    ¬ IsCkBoundedDomain k (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    let v : EuclideanSpace ℝ (Fin d) := stdBasisVec ⟨0, hd⟩
    exact ⟨⟨v, 0, fun h ↦ by simpa [v] using congrArg norm h⟩⟩
  exact fun h ↦ NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin d)) h.isBounded

/-- A nonempty bounded open subset of `EuclideanSpace ℝ (Fin d)` (`0 < d`) has nonempty frontier. -/
theorem frontier_nonempty_of_isCkBoundedDomain (hd : 0 < d) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty) :
    (frontier Ω).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at hempty
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    let v : EuclideanSpace ℝ (Fin d) := stdBasisVec ⟨0, hd⟩
    exact ⟨⟨v, 0, fun h ↦ by simpa [v] using congrArg norm h⟩⟩
  have hcl : Ω = Set.univ := hempty.eq_univ hΩne
  exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin d)) (hcl ▸ hΩ.isBounded)

end BasicProps

end DomainPredicates

/-! ### Global `C^k` Defining Functions and Positive Collinearity -/

section GlobalDefiningFunction

variable {d : ℕ}

private lemma hasDerivAt_comp_add_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) ⟪gradient φ x, v⟫ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (x + (0 : ℝ) • v) := by
    simpa [zero_smul, add_zero] using hφ.hasGradientAt.hasFDerivAt
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hfd.comp_hasDerivAt 0 hline

private lemma exists_neg_pos_along_gradient {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hV : IsOpen V) (hxV : x ∈ V) (hφ : DifferentiableAt ℝ φ x) (h0 : φ x = 0)
    (hgrad : gradient φ x ≠ 0) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • gradient φ x ∈ V ∧ 0 < φ (x + t • gradient φ x)) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • gradient φ x ∈ V ∧ φ (x - t • gradient φ x) < 0) := by
  set g := gradient φ x
  have hgnorm : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hderiv : HasDerivAt (fun t : ℝ ↦ φ (x + t • g)) (‖g‖ ^ 2) 0 := by
    simpa [g, real_inner_self_eq_norm_sq] using hasDerivAt_comp_add_smul hφ (v := g)
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * φ (x + t • g)) (𝓝[≠] 0) (𝓝 (‖g‖ ^ 2)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine hs.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope_def_field, h0, inv_mul_eq_div]
  have hpos_slope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * φ (x + t • g) :=
    htend.eventually (lt_mem_nhds hgnorm)
  have hcont_pos : Continuous (fun t : ℝ ↦ x + t • g) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_neg : Continuous (fun t : ℝ ↦ x - t • g) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hV_pos : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • g ∈ V :=
    hcont_pos.continuousAt.tendsto.eventually (by simpa using hV.mem_nhds hxV)
  have hV_neg : ∀ᶠ t in 𝓝 (0 : ℝ), x - t • g ∈ V :=
    hcont_neg.continuousAt.tendsto.eventually (by simpa using hV.mem_nhds hxV)
  have hgt_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≠ 0 ∧ 0 < t :=
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t (ht : 0 < t) ↦ ⟨ht.ne', ht⟩)
  constructor
  · have hp := (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)) hpos_slope
    filter_upwards [nhdsWithin_le_nhds hV_pos, hgt_nhds, hp] with t htV ⟨_, ht⟩ hsl
    exact ⟨htV, (pos_iff_pos_of_mul_pos hsl).mp (inv_pos.mpr ht)⟩
  · have hneg_tend : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          |>.trans_eq (by simp))
        (eventually_nhdsWithin_iff.mpr
          (Eventually.of_forall fun t (ht : 0 < t) ↦ neg_ne_zero.mpr ht.ne'))
    have hp := hneg_tend.eventually hpos_slope
    filter_upwards [nhdsWithin_le_nhds hV_neg, hgt_nhds, hp] with t htV ⟨_, ht⟩ hsl
    refine ⟨htV, ?_⟩
    have hsl' : 0 < (-t)⁻¹ * φ (x - t • g) := by
      simpa only [neg_smul, ← sub_eq_add_neg] using hsl
    have htinv : (-t)⁻¹ < 0 := inv_lt_zero.mpr (neg_lt_zero.mpr ht)
    nlinarith

private lemma chart_trichotomy {Ω V : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hφ : ContDiff ℝ 1 φ) (hgrad : ∀ z ∈ V, gradient φ z ≠ 0)
    (hset : V ∩ Ω = V ∩ {z | φ z < 0}) {z : EuclideanSpace ℝ (Fin d)} (hzV : z ∈ V) :
    (z ∈ Ω ↔ φ z < 0) ∧ (z ∈ frontier Ω ↔ φ z = 0) ∧ (z ∈ (closure Ω)ᶜ ↔ 0 < φ z) := by
  have h1 : z ∈ Ω ↔ φ z < 0 := by
    have := Set.ext_iff.mp hset z
    simpa [hzV] using this
  have h2_imp : φ z = 0 → z ∈ frontier Ω := fun h0 ↦ by
    have hdiff := (hφ.differentiable one_ne_zero) z
    obtain ⟨hpos, hneg⟩ := exists_neg_pos_along_gradient hV hzV hdiff h0 (hgrad z hzV)
    rw [frontier_eq_closure_inter_closure]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
    · have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖gradient φ z‖ < ε := by
        have hcont : Continuous (fun t : ℝ ↦ t * ‖gradient φ z‖) :=
          continuous_id.mul continuous_const
        have ht : Tendsto (fun t : ℝ ↦ t * ‖gradient φ z‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        exact ht.eventually (gt_mem_nhds hε)
      have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht0, htlt, htdist⟩ := (hgt.and (hneg.and hsmall)).exists
      have htzΩ : z - t • gradient φ z ∈ Ω :=
        (Set.ext_iff.mp hset (z - t • gradient φ z)).mpr ⟨htlt.1, htlt.2⟩ |>.2
      refine ⟨z - t • gradient φ z, htzΩ, ?_⟩
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht0.le]
      exact htdist
    · have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖gradient φ z‖ < ε := by
        have hcont : Continuous (fun t : ℝ ↦ t * ‖gradient φ z‖) :=
          continuous_id.mul continuous_const
        have ht : Tendsto (fun t : ℝ ↦ t * ‖gradient φ z‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        exact ht.eventually (gt_mem_nhds hε)
      have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht0, htgt, htdist⟩ := (hgt.and (hpos.and hsmall)).exists
      have htzΩ : z + t • gradient φ z ∉ Ω := fun hmem ↦ by
        have hlt : φ (z + t • gradient φ z) < 0 :=
          ((Set.ext_iff.mp hset (z + t • gradient φ z)).mp ⟨htgt.1, hmem⟩).2
        exact htgt.2.asymm hlt
      refine ⟨z + t • gradient φ z, htzΩ, ?_⟩
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
      exact htdist
  have h3_imp : 0 < φ z → z ∈ (closure Ω)ᶜ := fun hgt ↦ by
    have hU : IsOpen (V ∩ {y | 0 < φ y}) :=
      hV.inter (isOpen_lt continuous_const hφ.continuous)
    intro hcl
    obtain ⟨y, ⟨hyV, hygt⟩, hyΩ⟩ := mem_closure_iff_nhds.mp hcl _ (hU.mem_nhds ⟨hzV, hgt⟩)
    have hlt : φ y < 0 := ((Set.ext_iff.mp hset y).mp ⟨hyV, hyΩ⟩).2
    exact hygt.asymm hlt
  have h1_not_fr : z ∈ Ω → z ∉ frontier Ω := fun hzΩ hfr ↦ by
    rw [frontier, hΩ.interior_eq] at hfr; exact hfr.2 hzΩ
  have h3_not_fr : 0 < φ z → z ∉ frontier Ω := fun hgt hfr ↦
    h3_imp hgt hfr.1
  refine ⟨h1, ⟨fun hfr ↦ ?_, h2_imp⟩, ⟨fun hnotcl ↦ ?_, h3_imp⟩⟩
  · rcases lt_trichotomy (φ z) 0 with hlt | h0 | hgt
    · exact absurd hfr (h1_not_fr (h1.mpr hlt))
    · exact h0
    · exact absurd hfr (h3_not_fr hgt)
  · rcases lt_trichotomy (φ z) 0 with hlt | h0 | hgt
    · exact absurd (subset_closure (h1.mpr hlt)) hnotcl
    · exact absurd (h2_imp h0).1 hnotcl
    · exact hgt

/-- At any point `x`, any two `C^1` local defining functions `(V₁, φ₁)` and `(V₂, φ₂)` around `x`
with `φᵢ x = 0`, `∇φᵢ x ≠ 0`, and `Vᵢ ∩ Ω = Vᵢ ∩ {φᵢ < 0}` have positively collinear gradients:
`∃ c > 0, gradient φ₂ x = c • gradient φ₁ x`. -/
theorem localDefiningFunction_gradient_pos_collinear
    {Ω V₁ V₂ : Set (EuclideanSpace ℝ (Fin d))} {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hV₁ : IsOpen V₁) (hxV₁ : x ∈ V₁) (hφ₁ : ContDiff ℝ 1 φ₁) (h0₁ : φ₁ x = 0)
    (hg₁ : gradient φ₁ x ≠ 0) (hset₁ : V₁ ∩ Ω = V₁ ∩ {z | φ₁ z < 0})
    (hV₂ : IsOpen V₂) (hxV₂ : x ∈ V₂) (hφ₂ : ContDiff ℝ 1 φ₂) (h0₂ : φ₂ x = 0)
    (hg₂ : gradient φ₂ x ≠ 0) (hset₂ : V₂ ∩ Ω = V₂ ∩ {z | φ₂ z < 0}) :
    ∃ c : ℝ, 0 < c ∧ gradient φ₂ x = c • gradient φ₁ x := by
  set n₁ := gradient φ₁ x
  set n₂ := gradient φ₂ x
  have hneg : ∀ w : EuclideanSpace ℝ (Fin d), ⟪n₁, w⟫ < 0 → ⟪n₂, w⟫ ≤ 0 := fun w hw ↦ by
    have hd₁ : HasDerivAt (fun t : ℝ ↦ φ₁ (x + t • w)) ⟪n₁, w⟫ 0 :=
      hasDerivAt_comp_add_smul ((hφ₁.differentiable one_ne_zero) x)
    have hd₂ : HasDerivAt (fun t : ℝ ↦ φ₂ (x + t • w)) ⟪n₂, w⟫ 0 :=
      hasDerivAt_comp_add_smul ((hφ₂.differentiable one_ne_zero) x)
    have hV₁₂ : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • w ∈ V₁ ∩ V₂ :=
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto.eventually
        (by simpa using (hV₁.inter hV₂).mem_nhds ⟨hxV₁, hxV₂⟩))
    have htend₁ : Tendsto (fun t : ℝ ↦ t⁻¹ * φ₁ (x + t • w)) (𝓝[≠] 0) (𝓝 ⟪n₁, w⟫) :=
      (hasDerivAt_iff_tendsto_slope.mp hd₁).congr' (Eventually.of_forall fun t ↦ by
        simp [slope_def_field, h0₁, inv_mul_eq_div])
    have hsl₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * φ₁ (x + t • w) < 0 :=
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht))
        (htend₁.eventually (gt_mem_nhds hw))
    have hphi₂_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ₂ (x + t • w) < 0 := by
      filter_upwards [nhdsWithin_le_nhds hV₁₂, self_mem_nhdsWithin, hsl₁] with
          t htV (ht : 0 < t) hsl
      have htinv : 0 < t⁻¹ := inv_pos.mpr ht
      have hφ₁_lt : φ₁ (x + t • w) < 0 := by nlinarith
      have hxΩ : x + t • w ∈ Ω :=
        ((Set.ext_iff.mp hset₁ (x + t • w)).mpr ⟨htV.1, hφ₁_lt⟩).2
      exact ((Set.ext_iff.mp hset₂ (x + t • w)).mp ⟨htV.2, hxΩ⟩).2
    have hsl₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * φ₂ (x + t • w) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, hphi₂_neg] with t (ht : 0 < t) hφ₂_lt
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le hφ₂_lt.le
    have htend₂ : Tendsto (fun t : ℝ ↦ t⁻¹ * φ₂ (x + t • w)) (𝓝[>] 0) (𝓝 ⟪n₂, w⟫) :=
      ((hasDerivAt_iff_tendsto_slope.mp hd₂).mono_left
        (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht))).congr'
          (Eventually.of_forall fun t ↦ by simp [slope_def_field, h0₂, inv_mul_eq_div])
    exact le_of_tendsto htend₂ hsl₂
  have horth : ∀ v : EuclideanSpace ℝ (Fin d), ⟪n₁, v⟫ = 0 → ⟪n₂, v⟫ = 0 := fun v hv ↦ by
    have hn1_sq : 0 < ‖n₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg₁)
    have hle : ∀ ε : ℝ, 0 < ε → ⟪n₂, v⟫ ≤ ε * ⟪n₂, n₁⟫ := fun ε hε ↦ by
      have h1 : ⟪n₁, v - ε • n₁⟫ < 0 := by
        rw [inner_sub_right, hv, zero_sub, real_inner_smul_right, real_inner_self_eq_norm_sq]
        nlinarith
      have h2 := hneg (v - ε • n₁) h1
      rw [inner_sub_right, real_inner_smul_right] at h2
      linarith
    have hge : ∀ ε : ℝ, 0 < ε → -⟪n₂, v⟫ ≤ ε * ⟪n₂, n₁⟫ := fun ε hε ↦ by
      have h1 : ⟪n₁, -v - ε • n₁⟫ < 0 := by
        rw [inner_sub_right, inner_neg_right, hv, neg_zero, zero_sub,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        nlinarith
      have h2 := hneg (-v - ε • n₁) h1
      rw [inner_sub_right, inner_neg_right, real_inner_smul_right] at h2
      linarith
    have h1 : ⟪n₂, v⟫ ≤ 0 := by
      by_cases hk : ⟪n₂, n₁⟫ ≤ 0
      · exact (hle 1 zero_lt_one).trans (by nlinarith)
      · push Not at hk
        exact le_of_forall_pos_le_add fun δ hδ ↦ by
          have h := hle (δ / ⟪n₂, n₁⟫) (div_pos hδ hk)
          rw [div_mul_cancel₀ _ hk.ne'] at h
          linarith
    have h2 : -⟪n₂, v⟫ ≤ 0 := by
      by_cases hk : ⟪n₂, n₁⟫ ≤ 0
      · exact (hge 1 zero_lt_one).trans (by nlinarith)
      · push Not at hk
        exact le_of_forall_pos_le_add fun δ hδ ↦ by
          have h := hge (δ / ⟪n₂, n₁⟫) (div_pos hδ hk)
          rw [div_mul_cancel₀ _ hk.ne'] at h
          linarith
    linarith
  let c : ℝ := ⟪n₂, n₁⟫ / ‖n₁‖ ^ 2
  let v : EuclideanSpace ℝ (Fin d) := n₂ - c • n₁
  have hv₁ : ⟪n₁, v⟫ = 0 := by
    have hne : ‖n₁‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hg₁)).ne'
    dsimp only [v, c]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm n₁ n₂,
      div_mul_cancel₀ _ hne, sub_self]
  have hv₂ : ⟪n₂, v⟫ = 0 := horth v hv₁
  have hv0 : v = 0 := inner_self_eq_zero.mp (by
    rw [show ⟪v, v⟫ = ⟪n₂ - c • n₁, v⟫ from rfl, inner_sub_left, hv₂, real_inner_smul_left, hv₁,
      mul_zero, sub_zero])
  have hcol : n₂ = c • n₁ := sub_eq_zero.mp hv0
  have hc_nn : 0 ≤ c := by
    have h1 : ⟪n₁, -n₁⟫ < 0 := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq]
      exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg₁))
    have h2 := hneg (-n₁) h1
    rw [hcol, real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq] at h2
    have hn1_sq : 0 < ‖n₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg₁)
    nlinarith
  have hc_ne : c ≠ 0 := fun h0 ↦ hg₂ (by rw [hcol, h0, zero_smul])
  exact ⟨c, lt_of_le_of_ne hc_nn (Ne.symm hc_ne), hcol⟩

/-- Existence of a global `C^k` defining function `ρ` (`1 ≤ k`) for any `C^k` bounded domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)`: `ρ` is globally `C^k`, positive on `Ω`, zero on `frontier Ω` with
nonvanishing gradient positively collinear with the inward normal `-gradient φ`, and negative on
`(closure Ω)ᶜ`. -/
theorem exists_globalCkDefiningFunction {k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCkBoundedDomain k Ω) :
    ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (k : WithTop ℕ∞) ρ ∧
      (∀ x, x ∈ Ω ↔ 0 < ρ x) ∧
      (∀ x, x ∈ frontier Ω ↔ ρ x = 0) ∧
      (∀ x, x ∈ (closure Ω)ᶜ ↔ ρ x < 0) ∧
      (∀ x ∈ frontier Ω, gradient ρ x ≠ 0) ∧
      (∀ x ∈ frontier Ω, ∀ (V : Set (EuclideanSpace ℝ (Fin d)))
          (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen V → x ∈ V → ContDiff ℝ 1 φ → φ x = 0 → gradient φ x ≠ 0 →
          V ∩ Ω = V ∩ {z | φ z < 0} →
            ∃ c : ℝ, 0 < c ∧ gradient ρ x = c • (-gradient φ x)) := by
  classical
  have hk_top : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have hchart_raw : ∀ x ∈ frontier Ω,
      ∃ (r : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        0 < r ∧ ContDiff ℝ (k : WithTop ℕ∞) φ ∧ φ x = 0 ∧
        (∀ z ∈ Metric.ball x (3 * r), gradient φ z ≠ 0) ∧
        Metric.ball x (3 * r) ∩ Ω = Metric.ball x (3 * r) ∩ {z | φ z < 0} := by
    intro x hx
    obtain ⟨V, φ, hV, hxV, hφ, h0, hgrad, hset⟩ := hΩ.2.2 x hx
    have hcont_g : Continuous (gradient φ) := by
      have hcd1 : ContDiff ℝ 1 φ := hφ.of_le hk_top
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hcd1.continuous_fderiv one_ne_zero)
    have hg_open : IsOpen {z | gradient φ z ≠ 0} := isClosed_singleton.isOpen_compl.preimage hcont_g
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp (hV.inter hg_open) x ⟨hxV, hgrad⟩
    refine ⟨R / 4, φ, by positivity, hφ, h0, fun z hz ↦ ?_, ?_⟩
    · exact (hRsub (Metric.ball_subset_ball (by linarith) hz)).2
    · ext z
      refine ⟨fun ⟨hzb, hzΩ⟩ ↦ ⟨hzb, ?_⟩, fun ⟨hzb, hzlt⟩ ↦ ⟨hzb, ?_⟩⟩
      · exact ((Set.ext_iff.mp hset z).mp
          ⟨(hRsub (Metric.ball_subset_ball (by linarith) hzb)).1, hzΩ⟩).2
      · exact ((Set.ext_iff.mp hset z).mpr
          ⟨(hRsub (Metric.ball_subset_ball (by linarith) hzb)).1, hzlt⟩).2
  -- Build finite boundary cover with explicit data indexed by t_fr
  choose r_fn φ_fn hr_pos hφ_cd hφ_0 hφ_grad hφ_set using hchart_raw
  obtain ⟨t_fr, ht_fr⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun x : frontier Ω ↦ Metric.ball x.1 (r_fn x.1 x.2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩)
  let W : Set (EuclideanSpace ℝ (Fin d)) := ⋃ x ∈ t_fr, Metric.ball x.1 (r_fn x.1 x.2)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hfr_sub_W : frontier Ω ⊆ W := ht_fr
  let bump_fr (x : frontier Ω) : ContDiffBump x.1 :=
    ⟨r_fn x.1 x.2, 2 * r_fn x.1 x.2, hr_pos x.1 x.2, by linarith [hr_pos x.1 x.2]⟩
  let ρ_fr : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ∑ x ∈ t_fr, (bump_fr x) z * (-(φ_fn x.1 x.2 z))
  -- Interior compact set K_in = closure Ω \ W ⊆ Ω
  let K_in : Set (EuclideanSpace ℝ (Fin d)) := closure Ω \ W
  have hK_in_compact : IsCompact K_in := hΩ.isCompact_closure.diff hW_open
  have hK_in_sub_Ω : K_in ⊆ Ω := fun z ⟨hz_cl, hz_notW⟩ ↦ by
    by_contra hzΩ
    have hz_fr : z ∈ frontier Ω := ⟨hz_cl, by rwa [hΩ.isOpen.interior_eq]⟩
    exact hz_notW (hfr_sub_W hz_fr)
  have h_in_ball : ∀ x ∈ K_in, ∃ r > 0, Metric.closedBall x (2 * r) ⊆ Ω := fun x hx ↦ by
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hΩ.isOpen x (hK_in_sub_Ω hx)
    exact ⟨R / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hRsub⟩
  choose r_in hr_in_pos hr_in_sub using h_in_ball
  obtain ⟨t_in, ht_in⟩ := hK_in_compact.elim_finite_subcover
    (fun x : K_in ↦ Metric.ball x.1 (r_in x.1 x.2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_in_pos x hx)⟩)
  let bump_in (x : K_in) : ContDiffBump x.1 :=
    ⟨r_in x.1 x.2, 2 * r_in x.1 x.2, hr_in_pos x.1 x.2, by linarith [hr_in_pos x.1 x.2]⟩
  let η_in : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ x ∈ t_in, (bump_in x) z
  -- Exterior far-field ball and compact shell K_out
  obtain ⟨R_big, hR_big⟩ := hΩ.isBounded.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R₀ : ℝ := max R_big 0 + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hcl_sub_ball : closure Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
    hR_big.trans (Metric.closedBall_subset_ball (by linarith [le_max_left R_big 0]))
  let bump_big : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨R₀, R₀ + 1, hR₀_pos, by linarith⟩
  let K_out : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R₀ + 1) \ (Ω ∪ W)
  have hK_out_compact : IsCompact K_out :=
    (isCompact_closedBall 0 (R₀ + 1)).diff (hΩ.isOpen.union hW_open)
  have hK_out_sub : K_out ⊆ (closure Ω)ᶜ := fun z ⟨_, hz_not⟩ hz_cl ↦ by
    by_cases hzΩ : z ∈ Ω
    · exact hz_not (Or.inl hzΩ)
    · exact hz_not (Or.inr (hfr_sub_W ⟨hz_cl, by rwa [hΩ.isOpen.interior_eq]⟩))
  have h_out_ball : ∀ x ∈ K_out, ∃ r > 0, Metric.closedBall x (2 * r) ⊆ (closure Ω)ᶜ := by
    intro x hx
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x (hK_out_sub hx)
    exact ⟨R / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hRsub⟩
  choose r_out hr_out_pos hr_out_sub using h_out_ball
  obtain ⟨t_out, ht_out⟩ := hK_out_compact.elim_finite_subcover
    (fun x : K_out ↦ Metric.ball x.1 (r_out x.1 x.2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_out_pos x hx)⟩)
  let bump_out (x : K_out) : ContDiffBump x.1 :=
    ⟨r_out x.1 x.2, 2 * r_out x.1 x.2, hr_out_pos x.1 x.2, by linarith [hr_out_pos x.1 x.2]⟩
  let η_out : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ (1 - bump_big z) + ∑ x ∈ t_out, (bump_out x) z
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ρ_fr z + η_in z - η_out z
  -- Smoothness and sign/gradient checks
  have hρ_cd : ContDiff ℝ (k : WithTop ℕ∞) ρ := by
    have h1 : ContDiff ℝ (k : WithTop ℕ∞) ρ_fr :=
      ContDiff.sum fun x _ ↦ ((bump_fr x).contDiff (n := (⊤ : ℕ∞))).of_le
        (mod_cast le_top) |>.mul ((hφ_cd x.1 x.2).neg)
    have h2 : ContDiff ℝ (k : WithTop ℕ∞) η_in :=
      ContDiff.sum fun x _ ↦ ((bump_in x).contDiff (n := (⊤ : ℕ∞))).of_le (mod_cast le_top)
    have h3 : ContDiff ℝ (k : WithTop ℕ∞) η_out :=
      (contDiff_const.sub (((bump_big).contDiff (n := (⊤ : ℕ∞))).of_le (mod_cast le_top))).add
        (ContDiff.sum fun x _ ↦ ((bump_out x).contDiff (n := (⊤ : ℕ∞))).of_le (mod_cast le_top))
    exact (h1.add h2).sub h3
  have hη_in_nhds_compl : ∀ z ∈ Ωᶜ, η_in =ᶠ[𝓝 z] 0 := fun z hz ↦ by
    have hU : IsOpen (⋂ x ∈ t_in, (Metric.closedBall x.1 (2 * r_in x.1 x.2))ᶜ) :=
      isOpen_biInter_finset fun x _ ↦ isClosed_closedBall.isOpen_compl
    have hzU : z ∈ ⋂ x ∈ t_in, (Metric.closedBall x.1 (2 * r_in x.1 x.2))ᶜ :=
      Set.mem_iInter₂.mpr fun x _ hzcb ↦ hz (hr_in_sub x.1 x.2 hzcb)
    filter_upwards [hU.mem_nhds hzU] with y hy
    simp only [η_in, Pi.zero_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hy_not : ¬ dist y x.1 < (bump_in x).rOut := by
      intro hlt; exact (Set.mem_iInter₂.mp hy x hx) (Metric.ball_subset_closedBall hlt)
    exact (bump_in x).zero_of_le_dist (not_lt.mp hy_not)
  have hη_out_nhds_cl : ∀ z ∈ closure Ω, η_out =ᶠ[𝓝 z] 0 := fun z hz ↦ by
    have hU : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ ∩
        ⋂ x ∈ t_out, (Metric.closedBall x.1 (2 * r_out x.1 x.2))ᶜ) :=
      Metric.isOpen_ball.inter
        (isOpen_biInter_finset fun x _ ↦ isClosed_closedBall.isOpen_compl)
    have hzU : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ ∩
        ⋂ x ∈ t_out, (Metric.closedBall x.1 (2 * r_out x.1 x.2))ᶜ :=
      ⟨hcl_sub_ball hz, Set.mem_iInter₂.mpr fun x _ hzcb ↦ hr_out_sub x.1 x.2 hzcb hz⟩
    filter_upwards [hU.mem_nhds hzU] with y ⟨hyB, hy_out⟩
    simp only [η_out, Pi.zero_apply]
    have hbig : bump_big y = 1 := bump_big.one_of_mem_closedBall (Metric.ball_subset_closedBall hyB)
    have hsum : ∑ x ∈ t_out, (bump_out x) y = 0 := Finset.sum_eq_zero fun x hx ↦ by
      have hy_not : ¬ dist y x.1 < (bump_out x).rOut := fun hlt ↦
        (Set.mem_iInter₂.mp hy_out x hx) (Metric.ball_subset_closedBall hlt)
      exact (bump_out x).zero_of_le_dist (not_lt.mp hy_not)
    rw [hbig, hsum]; norm_num
  have hη_in_nn : ∀ z, 0 ≤ η_in z := fun z ↦ Finset.sum_nonneg fun x _ ↦ (bump_in x).nonneg
  have hη_out_nn : ∀ z, 0 ≤ η_out z := fun z ↦
    add_nonneg (sub_nonneg.mpr bump_big.le_one) (Finset.sum_nonneg fun x _ ↦ (bump_out x).nonneg)
  have hterm_Ω : ∀ (x : frontier Ω) (z : EuclideanSpace ℝ (Fin d)), z ∈ Ω →
      0 ≤ (bump_fr x) z * (-(φ_fn x.1 x.2 z)) := fun x z hzΩ ↦ by
    by_cases hdz : dist z x.1 < (bump_fr x).rOut
    · have hzm : z ∈ Metric.ball x.1 (3 * r_fn x.1 x.2) :=
        Metric.ball_subset_ball (by linarith [hr_pos x.1 x.2]) hdz
      have htri := (chart_trichotomy hΩ.isOpen isOpen_ball ((hφ_cd x.1 x.2).of_le hk_top)
        (hφ_grad x.1 x.2) (hφ_set x.1 x.2) hzm).1
      exact mul_nonneg (bump_fr x).nonneg (neg_nonneg.mpr (htri.mp hzΩ).le)
    · rw [(bump_fr x).zero_of_le_dist (not_lt.mp hdz), zero_mul]
  have hterm_out : ∀ (x : frontier Ω) (z : EuclideanSpace ℝ (Fin d)), z ∈ (closure Ω)ᶜ →
      (bump_fr x) z * (-(φ_fn x.1 x.2 z)) ≤ 0 := fun x z hzcl ↦ by
    by_cases hdz : dist z x.1 < (bump_fr x).rOut
    · have hzm : z ∈ Metric.ball x.1 (3 * r_fn x.1 x.2) :=
        Metric.ball_subset_ball (by linarith [hr_pos x.1 x.2]) hdz
      have htri := (chart_trichotomy hΩ.isOpen isOpen_ball ((hφ_cd x.1 x.2).of_le hk_top)
        (hφ_grad x.1 x.2) (hφ_set x.1 x.2) hzm).2.2
      exact mul_nonpos_of_nonneg_of_nonpos (bump_fr x).nonneg (neg_nonpos.mpr (htri.mp hzcl).le)
    · rw [(bump_fr x).zero_of_le_dist (not_lt.mp hdz), zero_mul]
  have hρ_Ω : ∀ z ∈ Ω, 0 < ρ z := fun z hzΩ ↦ by
    have hη_out0 : η_out z = 0 := (hη_out_nhds_cl z (subset_closure hzΩ)).eq_of_nhds
    have hfr_nn : 0 ≤ ρ_fr z := Finset.sum_nonneg fun x _ ↦ hterm_Ω x z hzΩ
    have hpos : 0 < ρ_fr z + η_in z := by
      by_cases hzW : z ∈ W
      · obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hzW
        have hpos_x : 0 < (bump_fr x) z * (-(φ_fn x.1 x.2 z)) := by
          have htri := (chart_trichotomy hΩ.isOpen isOpen_ball ((hφ_cd x.1 x.2).of_le hk_top)
            (hφ_grad x.1 x.2) (hφ_set x.1 x.2)
            (Metric.ball_subset_ball (by linarith [hr_pos x.1 x.2]) hzx)).1
          have h1 : (bump_fr x) z = 1 :=
            (bump_fr x).one_of_mem_closedBall (Metric.ball_subset_closedBall hzx)
          rw [h1, one_mul]; exact neg_pos.mpr (htri.mp hzΩ)
        have hsum_pos : 0 < ρ_fr z :=
          (Finset.single_le_sum (fun y _ ↦ hterm_Ω y z hzΩ) hx).trans_lt' hpos_x
        linarith [hη_in_nn z]
      · have hzKin : z ∈ K_in := ⟨subset_closure hzΩ, hzW⟩
        obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht_in hzKin)
        have h1 : (bump_in x) z = 1 :=
          (bump_in x).one_of_mem_closedBall (Metric.ball_subset_closedBall hzx)
        have hη_pos : 0 < η_in z :=
          (Finset.single_le_sum (fun y _ ↦ (bump_in y).nonneg) hx).trans_lt' (by linarith)
        linarith
    dsimp only [ρ]; rw [hη_out0, sub_zero]; exact hpos
  have hρ_fr_zero : ∀ z ∈ frontier Ω, ρ z = 0 := fun z hz ↦ by
    have hz_notΩ : z ∉ Ω := by rw [frontier, hΩ.isOpen.interior_eq] at hz; exact hz.2
    have h1 : η_in z = 0 := (hη_in_nhds_compl z hz_notΩ).eq_of_nhds
    have h2 : η_out z = 0 := (hη_out_nhds_cl z hz.1).eq_of_nhds
    have hfr0 : ρ_fr z = 0 := Finset.sum_eq_zero fun x _ ↦ by
      by_cases hdz : dist z x.1 < (bump_fr x).rOut
      · have hzm : z ∈ Metric.ball x.1 (3 * r_fn x.1 x.2) :=
          Metric.ball_subset_ball (by linarith [hr_pos x.1 x.2]) hdz
        have htri := (chart_trichotomy hΩ.isOpen isOpen_ball ((hφ_cd x.1 x.2).of_le hk_top)
          (hφ_grad x.1 x.2) (hφ_set x.1 x.2) hzm).2.1
        rw [htri.mp hz, neg_zero, mul_zero]
      · rw [(bump_fr x).zero_of_le_dist (not_lt.mp hdz), zero_mul]
    dsimp only [ρ]; rw [hfr0, h1, h2]; ring
  have hρ_out : ∀ z ∈ (closure Ω)ᶜ, ρ z < 0 := fun z hzcl ↦ by
    have hz_notΩ : z ∉ Ω := fun hz ↦ hzcl (subset_closure hz)
    have hη_in0 : η_in z = 0 := (hη_in_nhds_compl z hz_notΩ).eq_of_nhds
    have hfr_np : ρ_fr z ≤ 0 := Finset.sum_nonpos fun x _ ↦ hterm_out x z hzcl
    have hneg : ρ_fr z - η_out z < 0 := by
      by_cases hzW : z ∈ W
      · obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hzW
        have htri := (chart_trichotomy hΩ.isOpen isOpen_ball ((hφ_cd x.1 x.2).of_le hk_top)
          (hφ_grad x.1 x.2) (hφ_set x.1 x.2)
          (Metric.ball_subset_ball (by linarith [hr_pos x.1 x.2]) hzx)).2.2
        have h1 : (bump_fr x) z = 1 :=
          (bump_fr x).one_of_mem_closedBall (Metric.ball_subset_closedBall hzx)
        have hterm : (bump_fr x) z * (-(φ_fn x.1 x.2 z)) < 0 := by
          rw [h1, one_mul]; exact neg_lt_zero.mpr (htri.mp hzcl)
        have hle_sum : (bump_fr x) z * (-(φ_fn x.1 x.2 z)) ≥ ρ_fr z := by
          have hpos_sum := Finset.single_le_sum
            (f := fun y ↦ -((bump_fr y) z * (-(φ_fn y.1 y.2 z))))
            (fun y _ ↦ neg_nonneg.mpr (hterm_out y z hzcl)) hx
          simpa [ρ_fr, Finset.sum_neg_distrib] using neg_le_neg hpos_sum
        have hsum_neg : ρ_fr z < 0 := hle_sum.trans_lt hterm
        linarith [hη_out_nn z]
      · have hη_pos : 0 < η_out z := by
          by_cases hzball : z ∈ Metric.closedBall 0 (R₀ + 1)
          · have hzKout : z ∈ K_out := ⟨hzball, fun h ↦ h.elim hz_notΩ hzW⟩
            obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht_out hzKout)
            have h1 : (bump_out x) z = 1 :=
              (bump_out x).one_of_mem_closedBall (Metric.ball_subset_closedBall hzx)
            have hsum_pos : 0 < ∑ y ∈ t_out, (bump_out y) z :=
              (Finset.single_le_sum (fun y _ ↦ (bump_out y).nonneg) hx).trans_lt' (by linarith)
            linarith [sub_nonneg.mpr (bump_big.le_one (x := z))]
          · have hbig0 : bump_big z = 0 := by
              rw [Metric.mem_closedBall, not_le] at hzball
              exact bump_big.zero_of_le_dist hzball.le
            have hsum_nn : 0 ≤ ∑ y ∈ t_out, (bump_out y) z :=
              Finset.sum_nonneg fun y _ ↦ (bump_out y).nonneg
            dsimp only [η_out]; rw [hbig0]; linarith
        linarith
    dsimp only [ρ]; rw [hη_in0, add_zero]; exact hneg
  have htrich : (∀ x, x ∈ Ω ↔ 0 < ρ x) ∧ (∀ x, x ∈ frontier Ω ↔ ρ x = 0) ∧
      (∀ x, x ∈ (closure Ω)ᶜ ↔ ρ x < 0) := by
    have hsplit : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ Ω ∨ x ∈ frontier Ω ∨ x ∈ (closure Ω)ᶜ := by
      intro x
      by_cases h1 : x ∈ Ω
      · exact Or.inl h1
      · by_cases h2 : x ∈ closure Ω
        · exact Or.inr (Or.inl ⟨h2, by rwa [hΩ.isOpen.interior_eq]⟩)
        · exact Or.inr (Or.inr h2)
    refine ⟨fun x ↦ ⟨hρ_Ω x, fun hx ↦ ?_⟩, fun x ↦ ⟨hρ_fr_zero x, fun hx ↦ ?_⟩,
        fun x ↦ ⟨hρ_out x, fun hx ↦ ?_⟩⟩ <;>
      rcases hsplit x with h | h | h
    · exact h
    · linarith [hρ_fr_zero x h]
    · linarith [hρ_out x h]
    · linarith [hρ_Ω x h]
    · exact h
    · linarith [hρ_out x h]
    · linarith [hρ_Ω x h]
    · linarith [hρ_fr_zero x h]
    · exact h
  have hgrad_col : ∀ x ∈ frontier Ω, ∀ (V : Set (EuclideanSpace ℝ (Fin d)))
      (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen V → x ∈ V → ContDiff ℝ 1 φ → φ x = 0 → gradient φ x ≠ 0 →
        V ∩ Ω = V ∩ {z | φ z < 0} →
          ∃ c : ℝ, 0 < c ∧ gradient ρ x = c • (-gradient φ x) := by
    intro x hxfr V φ hV hxV hφ h0 hgrad hset
    have hx_notΩ : x ∉ Ω := by rw [frontier, hΩ.isOpen.interior_eq] at hxfr; exact hxfr.2
    have hρ_ev : ρ =ᶠ[𝓝 x] ρ_fr := by
      filter_upwards [hη_in_nhds_compl x hx_notΩ, hη_out_nhds_cl x hxfr.1] with y hy1 hy2
      dsimp only [ρ]; rw [hy1, hy2]; ring
    have hgrad_ρ : gradient ρ x = gradient ρ_fr x := by simp [gradient, hρ_ev.fderiv_eq]
    have hterm_grad : ∀ y : frontier Ω,
        gradient (fun z ↦ (bump_fr y) z * (-(φ_fn y.1 y.2 z))) x =
          (bump_fr y) x • (-gradient (φ_fn y.1 y.2) x) := fun y ↦ by
      by_cases hdx : x ∈ Metric.ball y.1 (3 * r_fn y.1 y.2)
      · have htri := (chart_trichotomy hΩ.isOpen isOpen_ball ((hφ_cd y.1 y.2).of_le hk_top)
          (hφ_grad y.1 y.2) (hφ_set y.1 y.2) hdx).2.1
        have hy0 : -(φ_fn y.1 y.2 x) = 0 := neg_eq_zero.mpr (htri.mp hxfr)
        have hdb : DifferentiableAt ℝ (bump_fr y) x :=
          ((bump_fr y).contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) x
        have hdφ : DifferentiableAt ℝ (fun z ↦ -(φ_fn y.1 y.2 z)) x :=
          ((hφ_cd y.1 y.2).of_le hk_top).neg.differentiable one_ne_zero x
        have hfd := hdb.hasFDerivAt.mul hdφ.hasFDerivAt
        rw [hy0, zero_smul, add_zero] at hfd
        have hgr : gradient (fun z ↦ (bump_fr y) z * (-(φ_fn y.1 y.2 z))) x =
            (bump_fr y) x • gradient (fun z ↦ -(φ_fn y.1 y.2 z)) x := by
          rw [gradient, show (fun z ↦ (bump_fr y) z * -(φ_fn y.1 y.2 z)) =
            (bump_fr y) * (fun z ↦ -(φ_fn y.1 y.2 z)) from rfl, hfd.fderiv, map_smul]; rfl
        have hneg_g : gradient (fun z ↦ -(φ_fn y.1 y.2 z)) x = -gradient (φ_fn y.1 y.2) x := by
          rw [gradient, show (fun z ↦ -(φ_fn y.1 y.2 z)) = -(φ_fn y.1 y.2) from rfl, fderiv_neg,
            map_neg]; rfl
        rwa [hneg_g] at hgr
      · have hU : IsOpen (Metric.closedBall y.1 (2 * r_fn y.1 y.2))ᶜ :=
          isClosed_closedBall.isOpen_compl
        have hxU : x ∈ (Metric.closedBall y.1 (2 * r_fn y.1 y.2))ᶜ := fun hxcb ↦
          hdx (Metric.closedBall_subset_ball (by linarith [hr_pos y.1 y.2]) hxcb)
        have hev0 : (fun z ↦ (bump_fr y) z * (-(φ_fn y.1 y.2 z))) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [hU.mem_nhds hxU] with z hz
          have hnot : ¬ dist z y.1 < (bump_fr y).rOut := fun hlt ↦
            hz (Metric.ball_subset_closedBall hlt)
          rw [(bump_fr y).zero_of_le_dist (not_lt.mp hnot), zero_mul]
        have hbx0 : (bump_fr y) x = 0 := by
          have hnot : ¬ dist x y.1 < (bump_fr y).rOut := fun hlt ↦
            hxU (Metric.ball_subset_closedBall hlt)
          exact (bump_fr y).zero_of_le_dist (not_lt.mp hnot)
        rw [gradient, hev0.fderiv_eq, fderiv_const_apply, map_zero, hbx0, zero_smul]
    have hρ_fr_fd : HasFDerivAt ρ_fr
        (∑ y ∈ t_fr, fderiv ℝ (fun z ↦ (bump_fr y) z * (-(φ_fn y.1 y.2 z))) x) x := by
      have hd : ∀ y ∈ t_fr,
          HasFDerivAt (fun z ↦ (bump_fr y) z * (-(φ_fn y.1 y.2 z)))
            (fderiv ℝ (fun z ↦ (bump_fr y) z * (-(φ_fn y.1 y.2 z))) x) x := fun y _ ↦
        (((bump_fr y).contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) x |>.mul
          (((hφ_cd y.1 y.2).of_le hk_top).neg.differentiable one_ne_zero x)).hasFDerivAt
      convert HasFDerivAt.sum hd using 1; ext z; simp [ρ_fr]
    have hsum_grad : gradient ρ_fr x =
        ∑ y ∈ t_fr, (bump_fr y) x • (-gradient (φ_fn y.1 y.2) x) := by
      calc gradient ρ_fr x
          = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ ρ_fr x) := rfl
        _ = ∑ y ∈ t_fr, gradient (fun z ↦ (bump_fr y) z * (-(φ_fn y.1 y.2 z))) x := by
            rw [hρ_fr_fd.fderiv, map_sum]; rfl
        _ = ∑ y ∈ t_fr, (bump_fr y) x • (-gradient (φ_fn y.1 y.2) x) :=
            Finset.sum_congr rfl fun y _ ↦ hterm_grad y
    have hcoeff_each : ∀ y ∈ t_fr, ∃ cy : ℝ, 0 ≤ cy ∧
        (bump_fr y) x • (-gradient (φ_fn y.1 y.2) x) = cy • (-gradient φ x) := by
      intro y _
      by_cases hdz : x ∈ Metric.ball y.1 (2 * r_fn y.1 y.2)
      · have hxm : x ∈ Metric.ball y.1 (3 * r_fn y.1 y.2) :=
          Metric.ball_subset_ball (by linarith [hr_pos y.1 y.2]) hdz
        have htri := (chart_trichotomy hΩ.isOpen isOpen_ball ((hφ_cd y.1 y.2).of_le hk_top)
          (hφ_grad y.1 y.2) (hφ_set y.1 y.2) hxm).2.1
        obtain ⟨cy, hcy_pos, hcy_eq⟩ := localDefiningFunction_gradient_pos_collinear
          hV hxV hφ h0 hgrad hset isOpen_ball hxm ((hφ_cd y.1 y.2).of_le hk_top) (htri.mp hxfr)
          (hφ_grad y.1 y.2 x hxm) (hφ_set y.1 y.2)
        refine ⟨(bump_fr y) x * cy, mul_nonneg (bump_fr y).nonneg hcy_pos.le, ?_⟩
        rw [hcy_eq, ← smul_neg, smul_smul]
      · have hbx0 : (bump_fr y) x = 0 :=
          (bump_fr y).zero_of_le_dist (not_lt.mp (by simpa [bump_fr] using hdz))
        exact ⟨0, le_rfl, by simp [hbx0]⟩
    choose cy_fn hcy_nn hcy_eq using hcoeff_each
    obtain ⟨y₀, hy₀, hxy₀⟩ := Set.mem_iUnion₂.mp (hfr_sub_W hxfr)
    have hby₀ : (bump_fr y₀) x = 1 :=
      (bump_fr y₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hxy₀)
    have hxm₀ : x ∈ Metric.ball y₀.1 (3 * r_fn y₀.1 y₀.2) :=
      Metric.ball_subset_ball (by linarith [hr_pos y₀.1 y₀.2]) hxy₀
    have htri₀ := (chart_trichotomy hΩ.isOpen isOpen_ball ((hφ_cd y₀.1 y₀.2).of_le hk_top)
      (hφ_grad y₀.1 y₀.2) (hφ_set y₀.1 y₀.2) hxm₀).2.1
    obtain ⟨c₀, hc₀_pos, hc₀_eq⟩ := localDefiningFunction_gradient_pos_collinear
      hV hxV hφ h0 hgrad hset isOpen_ball hxm₀ ((hφ_cd y₀.1 y₀.2).of_le hk_top) (htri₀.mp hxfr)
      (hφ_grad y₀.1 y₀.2 x hxm₀) (hφ_set y₀.1 y₀.2)
    have hcy₀_pos : 0 < cy_fn y₀ hy₀ := by
      have heq1 := hcy_eq y₀ hy₀
      rw [hby₀, one_smul, hc₀_eq, smul_neg, ← smul_neg] at heq1
      by_contra hle
      have hcy0 : cy_fn y₀ hy₀ = 0 := le_antisymm (not_lt.mp hle) (hcy_nn y₀ hy₀)
      rw [hcy0, zero_smul, neg_zero] at heq1
      exact (smul_ne_zero hc₀_pos.ne' (neg_ne_zero.mpr hgrad)) heq1
    have hsum_pos : 0 < ∑ y ∈ t_fr.attach, cy_fn y.1 y.2 :=
      (Finset.single_le_sum (fun y _ ↦ hcy_nn y.1 y.2) (Finset.mem_attach t_fr ⟨y₀, hy₀⟩)).trans_lt'
        hcy₀_pos
    refine ⟨∑ y ∈ t_fr.attach, cy_fn y.1 y.2, hsum_pos, ?_⟩
    rw [hgrad_ρ, hsum_grad, ← Finset.sum_attach t_fr, Finset.sum_smul]
    exact Finset.sum_congr rfl fun y _ ↦ hcy_eq y.1 y.2
  refine ⟨ρ, hρ_cd, htrich.1, htrich.2.1, htrich.2.2, ?_, hgrad_col⟩
  intro x hxfr
  obtain ⟨V, φ, hV, hxV, hφ, h0, hgrad, hset⟩ := hΩ.2.2 x hxfr
  obtain ⟨c, hc, hce⟩ := hgrad_col x hxfr V φ hV hxV (hφ.of_le hk_top) h0 hgrad hset
  rw [hce]; exact smul_ne_zero hc.ne' (neg_ne_zero.mpr hgrad)

end GlobalDefiningFunction

/-! ### Contingent Tangent Cone, Federer Normal Cone, and Positive Reach -/

section TangentAndNormalCone

variable {d : ℕ}

private lemma mem_orthogonal_span_gradient_of_mem_tangentConeAt
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ {z | ρ z = 0}) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S)
    (hρ : DifferentiableAt ℝ ρ x) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ tangentConeAt ℝ≥0 S x) : w ∈ (ℝ ∙ gradient ρ x)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  rcases exists_fun_of_mem_tangentConeAt hw with ⟨α, l, hl, c, u, hu₀, hus, hcu⟩
  have hc_real : Tendsto (fun n ↦ (c n : ℝ) • u n) l (𝓝 w) := by
    simpa only [NNReal.smul_def] using hcu
  have hinner_lim : Tendsto (fun n ↦ ⟪gradient ρ x, (c n : ℝ) • u n⟫) l
      (𝓝 ⟪gradient ρ x, w⟫) :=
    (continuous_const.inner continuous_id).tendsto w |>.comp hc_real
  have hlhs : Tendsto (fun n ↦ (c n : ℝ) * (ρ (x + u n) - ρ x - ⟪gradient ρ x, u n⟫)) l (𝓝 0) := by
    have ho := (hρ.hasGradientAt.hasFDerivAt).isLittleO
    rw [Asymptotics.isLittleO_iff] at ho
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hM_ev : ∀ᶠ n in l, ‖(c n : ℝ) • u n‖ ≤ ‖w‖ + 1 :=
      (hc_real.norm).eventually (ge_mem_nhds (by linarith))
    have hη_pos : 0 < ε / (2 * (‖w‖ + 1)) := by positivity
    have h_diff_ev : ∀ᶠ n in l, ‖ρ (x + u n) - ρ x - ⟪gradient ρ x, u n⟫‖ ≤
        (ε / (2 * (‖w‖ + 1))) * ‖u n‖ := by
      have hx_u : Tendsto (fun n ↦ x + u n) l (𝓝 x) := by
        simpa using tendsto_const_nhds.add hu₀
      have hh := hx_u.eventually (ho hη_pos)
      filter_upwards [hh] with n hn
      simpa only [add_sub_cancel_left, InnerProductSpace.toDual_apply_apply] using hn
    filter_upwards [hM_ev, h_diff_ev] with n hMn hn
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg (c n)),
      ← Real.norm_eq_abs]
    calc (c n : ℝ) * ‖ρ (x + u n) - ρ x - ⟪gradient ρ x, u n⟫‖
        ≤ (c n : ℝ) * ((ε / (2 * (‖w‖ + 1))) * ‖u n‖) :=
          mul_le_mul_of_nonneg_left hn (NNReal.coe_nonneg (c n))
      _ = (ε / (2 * (‖w‖ + 1))) * ‖(c n : ℝ) • u n‖ := by
          rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg (c n))]; ring
      _ ≤ (ε / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
          mul_le_mul_of_nonneg_left hMn (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have heq : (fun n ↦ (c n : ℝ) * (ρ (x + u n) - ρ x - ⟪gradient ρ x, u n⟫)) =ᶠ[l]
      fun n ↦ -⟪gradient ρ x, (c n : ℝ) • u n⟫ := by
    filter_upwards [hus] with n hn
    have h0 : ρ (x + u n) = 0 := hS hn
    have hx0 : ρ x = 0 := hS hx
    rw [h0, hx0, sub_zero, zero_sub, mul_neg, real_inner_smul_right]
  have hzero : Tendsto (fun n ↦ -⟪gradient ρ x, (c n : ℝ) • u n⟫) l (𝓝 0) :=
    hlhs.congr' heq
  have hneg_lim := hinner_lim.neg
  rw [real_inner_comm]
  linarith [tendsto_nhds_unique hneg_lim hzero]

/-- At any boundary point `x ∈ frontier Ω` where `frontier Ω = {z | ρ z = 0}` with `ρ` of class
`C^1` and `gradient ρ x ≠ 0`, the contingent tangent cone `tangentConeAt ℝ≥0 (frontier Ω) x`
equals the orthogonal complement `(ℝ ∙ gradient ρ x)ᗮ`. -/
theorem posTangentConeAt_frontier_eq_orthogonal
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ 1 ρ) (hρ_fr : ∀ z, z ∈ frontier Ω ↔ ρ z = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) (hgrad : gradient ρ x ≠ 0) :
    tangentConeAt ℝ≥0 (frontier Ω) x = ((ℝ ∙ gradient ρ x)ᗮ : Set (EuclideanSpace ℝ (Fin d))) := by
  have hdiff : DifferentiableAt ℝ ρ x := hρ_cd.differentiable one_ne_zero x
  refine Subset.antisymm
    (fun w hw ↦ mem_orthogonal_span_gradient_of_mem_tangentConeAt
      (fun z hz ↦ (hρ_fr z).mp hz) hx hdiff hw) ?_
  intro w hw
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left] at hw
  set g := gradient ρ x
  set c₀ : ℝ := ‖g‖
  have hc₀ : 0 < c₀ := norm_pos_iff.mpr hgrad
  set ν : EuclideanSpace ℝ (Fin d) := c₀⁻¹ • g
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc₀.le)]
    exact inv_mul_cancel₀ hc₀.ne'
  have hν_inn : ⟪g, ν⟫ = c₀ := by
    simp only [ν, real_inner_smul_right, real_inner_self_eq_norm_sq, c₀]
    field_simp [hc₀.ne']
  have ho : ∀ m : ℕ, ∃ δ > 0, ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ →
      |ρ (x + h) - ⟪g, h⟫| ≤ ((min 1 (((m : ℝ) + 1)⁻¹) * c₀) / (4 * (‖w‖ + 1))) * ‖h‖ := by
    intro m
    have hη : 0 < (min 1 (((m : ℝ) + 1)⁻¹) * c₀) / (4 * (‖w‖ + 1)) := by positivity
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hdiff.hasGradientAt.hasFDerivAt.isLittleO).bound hη)
    refine ⟨r, hr, fun h hh ↦ ?_⟩
    have h1 := @hball (x + h) (by simpa [dist_eq_norm] using hh)
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, InnerProductSpace.toDual_apply_apply,
      (hρ_fr x).mp hx, sub_zero] using h1
  choose δ_fn hδ_pos hδ_bd using ho
  let eps (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹
  let t (m : ℕ) : ℝ := min (eps m) (δ_fn m / (2 * (‖w‖ + 1)))
  let s (m : ℕ) : ℝ := t m * (min 1 (eps m) / 2)
  have heps_pos : ∀ m, 0 < eps m := fun m ↦ by dsimp only [eps]; positivity
  have ht_pos : ∀ m, 0 < t m := fun m ↦ lt_min (heps_pos m) (div_pos (hδ_pos m) (by positivity))
  have hs_pos : ∀ m, 0 < s m := fun m ↦ mul_pos (ht_pos m) (by have := heps_pos m; positivity)
  have hroot : ∀ m : ℕ, ∃ τ ∈ Icc (-s m) (s m),
      ρ (x + t m • w + τ • ν) = 0 := fun m ↦ by
    have hbound (σ : ℝ) (hσ : |σ| ≤ s m) :
        ‖t m • w + σ • ν‖ ≤ t m * (‖w‖ + 1) := by
      have h1 : |σ| ≤ t m := by
        have hle1 : min 1 (eps m) / 2 ≤ 1 := by linarith [min_le_left 1 (eps m)]
        dsimp only [s] at hσ
        exact hσ.trans (mul_le_of_le_one_right (ht_pos m).le hle1)
      calc ‖t m • w + σ • ν‖
          ≤ ‖t m • w‖ + ‖σ • ν‖ := norm_add_le _ _
        _ = t m * ‖w‖ + |σ| * 1 := by
            rw [norm_smul, Real.norm_of_nonneg (ht_pos m).le, norm_smul, Real.norm_eq_abs, hν_norm]
        _ ≤ t m * (‖w‖ + 1) := by nlinarith
    have hlt_δ (σ : ℝ) (hσ : |σ| ≤ s m) : ‖t m • w + σ • ν‖ < δ_fn m := by
      have ht_le : t m ≤ δ_fn m / (2 * (‖w‖ + 1)) := min_le_right _ _
      have hwpos : 0 < ‖w‖ + 1 := by positivity
      calc ‖t m • w + σ • ν‖
          ≤ t m * (‖w‖ + 1) := hbound σ hσ
        _ ≤ (δ_fn m / (2 * (‖w‖ + 1))) * (‖w‖ + 1) := mul_le_mul_of_nonneg_right ht_le hwpos.le
        _ = δ_fn m / 2 := by field_simp [hwpos.ne']
        _ < δ_fn m := half_lt_self (hδ_pos m)
    have herr (σ : ℝ) (hσ : |σ| ≤ s m) :
        |ρ (x + (t m • w + σ • ν)) - σ * c₀| ≤ c₀ * t m * min 1 (eps m) / 4 := by
      have hgw : ⟪g, w⟫ = 0 := by rwa [real_inner_comm]
      have hinn : ⟪g, t m • w + σ • ν⟫ = σ * c₀ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hgw, mul_zero,
          zero_add, hν_inn]
      rw [← hinn]
      refine (hδ_bd m _ (hlt_δ σ hσ)).trans ?_
      have hbd := hbound σ hσ
      have hcoef : 0 ≤ (min 1 (eps m) * c₀) / (4 * (‖w‖ + 1)) := by
        have := heps_pos m; positivity
      calc ((min 1 (eps m) * c₀) / (4 * (‖w‖ + 1))) * ‖t m • w + σ • ν‖
          ≤ ((min 1 (eps m) * c₀) / (4 * (‖w‖ + 1))) * (t m * (‖w‖ + 1)) :=
            mul_le_mul_of_nonneg_left hbd hcoef
        _ = c₀ * t m * min 1 (eps m) / 4 := by
            have hw0 : ‖w‖ + 1 ≠ 0 := by positivity
            field_simp [hw0]
    have hcont_line : Continuous (fun τ : ℝ ↦ ρ (x + t m • w + τ • ν)) :=
      hρ_cd.continuous.comp
        (continuous_const.add ((continuous_id : Continuous fun τ : ℝ ↦ τ).smul continuous_const))
    have hhi : 0 < ρ (x + t m • w + s m • ν) := by
      have he := (abs_le.mp (herr (s m) (by rw [abs_of_pos (hs_pos m)]))).1
      rw [add_assoc]
      have hs_eq : s m * c₀ = c₀ * t m * min 1 (eps m) / 2 := by dsimp only [s]; ring
      have hpos_q : 0 < c₀ * t m * min 1 (eps m) := by
        have := heps_pos m; exact mul_pos (mul_pos hc₀ (ht_pos m)) (lt_min one_pos this)
      linarith
    have hlo : ρ (x + t m • w + (-s m) • ν) < 0 := by
      have he := (abs_le.mp (herr (-s m) (by rw [abs_neg, abs_of_pos (hs_pos m)]))).2
      rw [add_assoc]
      have hs_eq : (-s m) * c₀ = -(c₀ * t m * min 1 (eps m) / 2) := by dsimp only [s]; ring
      have hpos_q : 0 < c₀ * t m * min 1 (eps m) := by
        have := heps_pos m; exact mul_pos (mul_pos hc₀ (ht_pos m)) (lt_min one_pos this)
      linarith
    exact intermediate_value_Icc (by linarith [hs_pos m]) hcont_line.continuousOn ⟨hlo.le, hhi.le⟩
  choose τ_fn hτ_mem hτ_zero using hroot
  let c_seq : ℕ → ℝ≥0 := fun m ↦ ⟨(t m)⁻¹, (inv_pos.mpr (ht_pos m)).le⟩
  let d_seq : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦ t m • w + τ_fn m • ν
  have hd_tend : Tendsto d_seq atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ m, ‖d_seq m‖ ≤ eps m * (‖w‖ + 1) := fun m ↦ by
      have hτ_le : |τ_fn m| ≤ s m := abs_le.mpr (hτ_mem m)
      have hs_le : s m ≤ t m := by
        have : min 1 (eps m) / 2 ≤ 1 := by linarith [min_le_left 1 (eps m)]
        dsimp only [s]; nlinarith [ht_pos m]
      calc ‖d_seq m‖
          ≤ ‖t m • w‖ + ‖τ_fn m • ν‖ := norm_add_le _ _
        _ = t m * ‖w‖ + |τ_fn m| * 1 := by
            rw [norm_smul, Real.norm_of_nonneg (ht_pos m).le, norm_smul, Real.norm_eq_abs, hν_norm]
        _ ≤ t m * (‖w‖ + 1) := by nlinarith
        _ ≤ eps m * (‖w‖ + 1) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have heps : Tendsto (fun m : ℕ ↦ eps m * (‖w‖ + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto eps atTop (𝓝 0) := by
        simpa only [eps, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using h0.mul tendsto_const_nhds
    exact squeeze_zero (fun m ↦ norm_nonneg _) hle heps
  have hcd_tend : Tendsto (fun m ↦ (c_seq m : ℝ) • d_seq m) atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ m, ‖(c_seq m : ℝ) • d_seq m - w‖ ≤ eps m := fun m ↦ by
      have hmul : (c_seq m : ℝ) • d_seq m - w = ((τ_fn m / t m)) • ν := by
        have htne : t m ≠ 0 := (ht_pos m).ne'
        have hc_coe : (c_seq m : ℝ) = (t m)⁻¹ := rfl
        rw [hc_coe]
        dsimp only [d_seq]
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ htne, one_smul, add_sub_cancel_left]
        congr 1; ring
      rw [hmul, norm_smul, hν_norm, mul_one, Real.norm_eq_abs, abs_div,
        abs_of_pos (ht_pos m), div_le_iff₀ (ht_pos m)]
      have hτ_le : |τ_fn m| ≤ s m := abs_le.mpr (hτ_mem m)
      calc |τ_fn m| ≤ s m := hτ_le
        _ = t m * (min 1 (eps m) / 2) := rfl
        _ ≤ t m * eps m := mul_le_mul_of_nonneg_left
            (by linarith [min_le_right 1 (eps m), show 0 ≤ eps m by positivity]) (ht_pos m).le
        _ = eps m * t m := by ring
    have heps : Tendsto eps atTop (𝓝 0) := by
      simpa only [eps, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact squeeze_zero (fun m ↦ norm_nonneg _) hle heps
  exact mem_tangentConeAt_of_seq atTop c_seq d_seq hd_tend
    (Eventually.of_forall fun m ↦ (hρ_fr _).mpr (by simpa [d_seq, add_assoc] using hτ_zero m))
    (by simpa only [NNReal.smul_def] using hcd_tend)

/-- At any boundary point `x ∈ frontier Ω` where `frontier Ω = {z | ρ z = 0}` with `ρ` of class
`C^1` and `gradient ρ x ≠ 0`, Federer's normal cone equals the line `ℝ ∙ gradient ρ x`. -/
theorem federerNormalCone_frontier_eq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ 1 ρ) (hρ_fr : ∀ z, z ∈ frontier Ω ↔ ρ z = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) (hgrad : gradient ρ x ≠ 0) :
    Metric.federerNormalCone (frontier Ω) x =
      ((ℝ ∙ gradient ρ x : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  rw [Metric.federerNormalCone_def,
    posTangentConeAt_frontier_eq_orthogonal hρ_cd hρ_fr hx hgrad,
    Metric.polarCone_submodule, Submodule.orthogonal_orthogonal]

end TangentAndNormalCone

/-! ### Positive Federer Reach of `C^k` Bounded Domain Boundaries -/

section PositiveReach

variable {d : ℕ}

private lemma abs_sub_inner_gradient_le_of_fderiv_bound
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S)
    {M : ℝ} (hM : ∀ z ∈ S, ‖fderiv ℝ (gradient ρ) z‖ ≤ M)
    {y x : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S) (hx : x ∈ S) :
    |ρ x - ρ y - ⟪gradient ρ y, x - y⟫| ≤ (M / 2) * ‖x - y‖ ^ 2 := by
  let v := x - y
  let f : ℝ → ℝ := fun t ↦ ρ (y + t • v) - ρ y - t * ⟪gradient ρ y, v⟫
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt f ⟪gradient ρ (y + t • v) - gradient ρ y, v⟫ t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ ρ (y + s • v)) ⟪gradient ρ (y + t • v), v⟫ t := by
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
        simpa [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        ((hρ.differentiable (by norm_num) _).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient ρ y, v⟫) ⟪gradient ρ y, v⟫ t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const ⟪gradient ρ y, v⟫
    have hd12 := (hd1.sub_const (ρ y)).sub hd2
    rw [← inner_sub_left] at hd12
    convert hd12 using 1
  have hg_lip : ∀ t ∈ Icc (0 : ℝ) 1, ‖gradient ρ (y + t • v) - gradient ρ y‖ ≤ M * (t * ‖v‖) := by
    intro t ht
    let z := y + t • v
    have hgrad_cd : ContDiff ℝ 1 (gradient ρ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
        (hρ.fderiv_right (m := 1) le_rfl)
    have hseg_conv : Convex ℝ (segment ℝ y z) := convex_segment y z
    have hhl : ‖gradient ρ z - gradient ρ y‖ ≤ M * ‖z - y‖ :=
      hseg_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun u _ ↦ (hgrad_cd.differentiable one_ne_zero u).hasFDerivAt.hasFDerivWithinAt)
        (fun u hu ↦ by
          obtain ⟨θ, hθ, rfl⟩ := (segment_eq_image' ℝ y z).symm ▸ hu
          have hmem : (1 - θ * t) • y + (θ * t) • x ∈ S :=
            hS hy hx (by nlinarith [hθ.1, hθ.2, ht.1, ht.2])
              (by nlinarith [hθ.1, hθ.2, ht.1, ht.2]) (by ring)
          have heq : y + θ • (z - y) = (1 - θ * t) • y + (θ * t) • x := by
            simp only [z, add_sub_cancel_left, v]; module
          dsimp only; rw [heq]; exact hM _ hmem)
        (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    have hzy : ‖z - y‖ = t * ‖v‖ := by
      simp [z, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    rwa [hzy] at hhl
  have hf_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv f t‖ ≤ M * ‖v‖ ^ 2 * t := fun t ht ↦ by
    rw [(hf_deriv t ht).deriv, Real.norm_eq_abs]
    calc |⟪gradient ρ (y + t • v) - gradient ρ y, v⟫|
        ≤ ‖gradient ρ (y + t • v) - gradient ρ y‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (M * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right (hg_lip t ht) (norm_nonneg v)
      _ = M * ‖v‖ ^ 2 * t := by ring
  let qPos : ℝ → ℝ := fun t ↦ (M / 2) * ‖v‖ ^ 2 * t ^ 2 - f t
  let qNeg : ℝ → ℝ := fun t ↦ (M / 2) * ‖v‖ ^ 2 * t ^ 2 + f t
  have hqPos_mono : MonotoneOn qPos (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ fun t ht ↦ ?_
    · exact (((continuous_const.mul (continuous_pow 2))).sub
        (hρ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)) |>.sub
          continuous_const |>.sub (continuous_id.mul continuous_const))).continuousOn
    · exact fun t ht ↦ (((hasDerivAt_pow 2 t).const_mul ((M / 2) * ‖v‖ ^ 2)).sub
        (hf_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · have ht' := interior_subset ht
      have hfd := ((hasDerivAt_pow 2 t).const_mul ((M / 2) * ‖v‖ ^ 2)).sub (hf_deriv t ht')
      rw [show qPos = (fun s : ℝ ↦ (M / 2) * ‖v‖ ^ 2 * s ^ 2) - f from rfl, hfd.deriv]
      have hbd : |deriv f t| ≤ M * ‖v‖ ^ 2 * t := by
        simpa only [Real.norm_eq_abs] using hf_bound t ht'
      have hb := (abs_le.mp hbd).2
      rw [(hf_deriv t ht').deriv] at hb
      nlinarith
  have hqNeg_mono : MonotoneOn qNeg (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ fun t ht ↦ ?_
    · exact (((continuous_const.mul (continuous_pow 2))).add
        (hρ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)) |>.sub
          continuous_const |>.sub (continuous_id.mul continuous_const))).continuousOn
    · exact fun t ht ↦ (((hasDerivAt_pow 2 t).const_mul ((M / 2) * ‖v‖ ^ 2)).add
        (hf_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · have ht' := interior_subset ht
      have hfd := ((hasDerivAt_pow 2 t).const_mul ((M / 2) * ‖v‖ ^ 2)).add (hf_deriv t ht')
      rw [show qNeg = (fun s : ℝ ↦ (M / 2) * ‖v‖ ^ 2 * s ^ 2) + f from rfl, hfd.deriv]
      have hbd : |deriv f t| ≤ M * ‖v‖ ^ 2 * t := by
        simpa only [Real.norm_eq_abs] using hf_bound t ht'
      have hb := (abs_le.mp hbd).1
      rw [(hf_deriv t ht').deriv] at hb
      nlinarith
  have hqPos1 :=
    hqPos_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hqNeg1 :=
    hqNeg_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hf0 : f 0 = 0 := by simp [f]
  have hqPos0 : qPos 0 = 0 := by simp [qPos, hf0]
  have hqNeg0 : qNeg 0 = 0 := by simp [qNeg, hf0]
  have hf1 : f 1 = ρ x - ρ y - ⟪gradient ρ y, x - y⟫ := by simp [f, v]
  rw [hqPos0] at hqPos1; rw [hqNeg0] at hqNeg1
  simp only [qPos, qNeg, one_pow, mul_one, hf1] at hqPos1 hqNeg1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every nonempty `C^k` bounded domain (`2 ≤ k`, `0 < d`) has strictly positive Federer reach
for `frontier Ω`: `∃ R > 0, ENNReal.ofReal R ≤ Metric.federerReachEdist (frontier Ω)`. -/
theorem federerReachEdist_frontier_pos_of_isCkBoundedDomain (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty) :
    ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal R ≤ Metric.federerReachEdist (frontier Ω) := by
  obtain ⟨ρ, hρ_cd, _, hρ_fr, _, hρ_grad, _⟩ :=
    exists_globalCkDefiningFunction (by omega : 1 ≤ k) hΩ
  have hρ2 : ContDiff ℝ 2 ρ := hρ_cd.of_le (by exact_mod_cast hk)
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isCkBoundedDomain hd hΩ hΩne
  have hfr_cp : IsCompact (frontier Ω) := hΩ.isCompact_frontier
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R_big : ℝ := max R₀ 0 + 1
  have hfr_ball : frontier Ω ⊆ Metric.closedBall 0 R_big :=
    frontier_subset_closure.trans (hR₀.trans (Metric.closedBall_subset_closedBall
      (by linarith [le_max_left R₀ 0])))
  have hcont_grad : Continuous (fun y ↦ ‖gradient ρ y‖) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hρ2.continuous_fderiv (by norm_num))).norm
  obtain ⟨y₀, hy₀, hy₀_min⟩ := hfr_cp.exists_isMinOn hfr_ne hcont_grad.continuousOn
  set c₀ : ℝ := ‖gradient ρ y₀‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr (hρ_grad y₀ hy₀)
  have hgrad_lb : ∀ y ∈ frontier Ω, c₀ ≤ ‖gradient ρ y‖ := fun y hy ↦ hy₀_min hy
  have hgrad_cd : ContDiff ℝ 1 (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hρ2.fderiv_right (m := 1) le_rfl)
  have hcont_hess : Continuous (fun z ↦ ‖fderiv ℝ (gradient ρ) z‖) :=
    (hgrad_cd.continuous_fderiv one_ne_zero).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin d)) (R_big + 1)).exists_bound_of_continuousOn
    hcont_hess.continuousOn
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R_big + 1),
      ‖fderiv ℝ (gradient ρ) z‖ ≤ M := fun z hz ↦ by
    have hle := hM₀ z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left M₀ 1)
  set R : ℝ := min (1 / 2) (c₀ / (2 * M))
  have hR_pos : 0 < R := lt_min (by norm_num) (by positivity)
  refine ⟨R, hR_pos, (Metric.ofReal_le_federerReachEdist_iff_disjoint_ball hR_pos).mpr ?_⟩
  intro y hy u hu hunorm
  rw [federerNormalCone_frontier_eq (hρ2.of_le one_le_two) hρ_fr hy (hρ_grad y hy)] at hu
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hu
  obtain ⟨t, htu⟩ := hu
  rw [Set.disjoint_left]
  intro x hx_ball hx_fr
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball
  have hxy_lt : ‖x - y‖ < 2 * R := by
    have h1 : ‖x - y‖ ≤ ‖x - (y + R • u)‖ + ‖R • u‖ := by
      calc ‖x - y‖ = ‖(x - (y + R • u)) + R • u‖ := by congr 1; abel
        _ ≤ ‖x - (y + R • u)‖ + ‖R • u‖ := norm_add_le _ _
    rw [norm_smul, hunorm, mul_one, Real.norm_of_nonneg hR_pos.le] at h1
    linarith
  have hx_cb : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R_big + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy_cb : ‖y‖ ≤ R_big := by simpa [Metric.mem_closedBall, dist_zero_right] using hfr_ball hy
    have h2R : 2 * R ≤ 1 := by linarith [min_le_left (1 / 2) (c₀ / (2 * M))]
    calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 1 + R_big := by linarith
      _ = R_big + 1 := by ring
  have hy_cb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R_big + 1) :=
    Metric.closedBall_subset_closedBall (by linarith) (hfr_ball hy)
  have hmvt := abs_sub_inner_gradient_le_of_fderiv_bound hρ2
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R_big + 1)) hM_bound hy_cb hx_cb
  rw [(hρ_fr x).mp hx_fr, (hρ_fr y).mp hy, sub_zero, zero_sub, abs_neg] at hmvt
  have hball_sq : ‖x - y‖ ^ 2 < 2 * R * ⟪u, x - y⟫ := by
    have hsq : ‖x - (y + R • u)‖ ^ 2 < R ^ 2 := by gcongr
    have hexp : ‖x - (y + R • u)‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * R * ⟪u, x - y⟫ + R ^ 2 := by
      rw [show x - (y + R • u) = (x - y) - R • u by abel, norm_sub_sq_real,
        real_inner_smul_right, real_inner_comm (x - y) u, norm_smul, hunorm, mul_one,
        Real.norm_of_nonneg hR_pos.le]; ring
    linarith
  have hxy_pos : 0 < ‖x - y‖ := by
    by_contra hle
    have hx_eq_y : x = y :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _)))
    rw [hx_eq_y, sub_self, norm_zero, inner_zero_right, mul_zero] at hball_sq
    norm_num at hball_sq
  have htabs : |t| * ‖gradient ρ y‖ = 1 := by
    have := congrArg norm htu
    rwa [hunorm, norm_smul, Real.norm_eq_abs] at this
  have h2RM : 2 * R * M ≤ c₀ := by
    have hle : R ≤ c₀ / (2 * M) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * M)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have habs_inn : |⟪gradient ρ y, x - y⟫| = ‖gradient ρ y‖ * |⟪u, x - y⟫| := by
    have h1 : |t| * |⟪gradient ρ y, x - y⟫| = |⟪u, x - y⟫| := by
      rw [← htu, real_inner_smul_left, abs_mul]
    calc |⟪gradient ρ y, x - y⟫|
        = (|t| * ‖gradient ρ y‖) * |⟪gradient ρ y, x - y⟫| := by rw [htabs, one_mul]
      _ = ‖gradient ρ y‖ * (|t| * |⟪gradient ρ y, x - y⟫|) := by ring
      _ = ‖gradient ρ y‖ * |⟪u, x - y⟫| := by rw [h1]
  have hu_pos : 0 < ⟪u, x - y⟫ := by nlinarith [sq_pos_of_pos hxy_pos, hball_sq, hR_pos]
  rw [abs_of_pos hu_pos] at habs_inn
  have hstrict : (M / 2) * ‖x - y‖ ^ 2 < |⟪gradient ρ y, x - y⟫| := by
    rw [habs_inn]
    have hc_le : c₀ ≤ ‖gradient ρ y‖ := hgrad_lb y hy
    calc (M / 2) * ‖x - y‖ ^ 2
        < (M / 2) * (2 * R * ⟪u, x - y⟫) := mul_lt_mul_of_pos_left hball_sq (by positivity)
      _ = (R * M) * ⟪u, x - y⟫ := by ring
      _ ≤ (c₀ / 2) * ⟪u, x - y⟫ := mul_le_mul_of_nonneg_right (by linarith) hu_pos.le
      _ < c₀ * ⟪u, x - y⟫ := by nlinarith
      _ ≤ ‖gradient ρ y‖ * ⟪u, x - y⟫ := mul_le_mul_of_nonneg_right hc_le hu_pos.le
  linarith [hmvt]

end PositiveReach

end EuclideanGeometry
