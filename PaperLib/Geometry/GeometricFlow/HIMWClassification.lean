/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlow.BowlSolitonExistence
public import PaperLib.Geometry.TranslatingSoliton.Defs
public import PaperLib.Geometry.TranslatingSoliton.Examples
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hoffman–Ilmanen–Martín–White Classification of Complete 2D Vertical Graphical Translators

This module formalizes the complete classification theorem of Hoffman, Ilmanen, Martín, and White
(2019, Theorem 1.1) for intrinsically complete smooth vertical graphical translating solitons in
`ℝ³`, together with standard-Lean-axioms convexity, Hessian positivity, slab-domain geometry,
base-case witnesses, and hypothesis-sharpness counterexamples.

## Main definitions

* `PaperLib.TranslatingSoliton.IsRigidRadialBowlGraph2D`: a vertical graph `u : ℝ² → ℝ` obtained
  from the canonical radial 2D bowl soliton `PaperLib.GeometricFlow.radialBowlGraph` by horizontal
  and vertical translation.
* `PaperLib.TranslatingSoliton.IsRigidTiltedGrimReaper2D`: a vertical graph `(Ω, u)` obtained from
  `TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ` (`θ ∈ (-π/2, π/2)`) by a horizontal rigid
  motion and vertical translation (covering the grim reaper cylinder at `θ = 0` and all tilted
  grim reapers of width `π / cos θ ≥ π`).
* `PaperLib.TranslatingSoliton.IsDeltaWingGraph2D`: a strictly convex graph `(Ω, u)` over an open
  2D slab of width strictly exceeding `π`.

## Main results

* `PaperLib.TranslatingSoliton.posSemidef_graphHessianMatrix_of_convexOn`: every `C²` convex
  function on an open set `Ω ⊆ ℝⁿ` has positive semidefinite coordinate Hessian at every `x ∈ Ω`
  (standard Lean axioms).
* `PaperLib.TranslatingSoliton.convexOn_of_isRigidRadialBowlGraph2D`,
  `PaperLib.TranslatingSoliton.convexOn_tiltedGrimReaperFun`,
  `PaperLib.TranslatingSoliton.convexOn_of_isRigidTiltedGrimReaper2D`,
  `PaperLib.TranslatingSoliton.convexOn_of_isDeltaWingGraph2D`: convexity of all three canonical
  HIMW families (standard Lean axioms).
* `PaperLib.TranslatingSoliton.exists_slab_of_isRigidTiltedGrimReaper2D`,
  `PaperLib.TranslatingSoliton.exists_slab_of_isDeltaWingGraph2D`: open slab domain geometry for
  tilted grim reapers and Δ-wings (standard Lean axioms).
* `PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d`:
  **published megatheorem** — Hoffman–Ilmanen–Martín–White (2019), *Calc. Var. Partial Differential
  Equations* 58(4), Paper No. 117, Theorem 1.1.
* `PaperLib.TranslatingSoliton.isRigidRadialBowlGraph2D_radialBowlGraph`,
  `PaperLib.TranslatingSoliton.isRigidTiltedGrimReaper2D_grimReaperFun`: unconditional base-case
  witnesses (standard Lean axioms).
* `PaperLib.TranslatingSoliton.exists_incomplete_vertical_translator_not_himw`,
  `PaperLib.TranslatingSoliton.exists_nonVertical_entire_translator_not_himw`: unconditional
  hypothesis-sharpness counterexamples showing that neither intrinsic completeness nor vertical
  velocity can be omitted (standard Lean axioms).

## References

* D. Hoffman, T. Ilmanen, F. Martín, and B. White, *Graphical translators for mean curvature flow*,
  Calc. Var. Partial Differential Equations **58** (2019), no. 4, Paper No. 117, 29 pp.,
  Theorem 1.1. DOI: `10.1007/s00526-019-1560-x`, MR3985051, Zbl 1425.53081.

*:
  - `\label{sec:himw-classification}`: module overview.
  - `\label{def:himw-families}`: `PaperLib.TranslatingSoliton.IsRigidRadialBowlGraph2D`,
    `PaperLib.TranslatingSoliton.IsRigidTiltedGrimReaper2D`,
    `PaperLib.TranslatingSoliton.IsDeltaWingGraph2D`.
  - `\label{prop:himw-convexity-hessian}`:
    `PaperLib.TranslatingSoliton.posSemidef_graphHessianMatrix_of_convexOn`,
    `PaperLib.TranslatingSoliton.convexOn_of_isRigidRadialBowlGraph2D`,
    `PaperLib.TranslatingSoliton.convexOn_tiltedGrimReaperFun`,
    `PaperLib.TranslatingSoliton.convexOn_of_isRigidTiltedGrimReaper2D`,
    `PaperLib.TranslatingSoliton.convexOn_of_isDeltaWingGraph2D`,
    `PaperLib.TranslatingSoliton.exists_slab_of_isRigidTiltedGrimReaper2D`,
    `PaperLib.TranslatingSoliton.exists_slab_of_isDeltaWingGraph2D`.
  - `\label{thm:himw-complete-vertical-translator-2d}`:
    `PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d`.
  - `\label{rem:himw-sharpness}`:
    `PaperLib.TranslatingSoliton.isRigidRadialBowlGraph2D_radialBowlGraph`,
    `PaperLib.TranslatingSoliton.isRigidTiltedGrimReaper2D_grimReaperFun`,
    `PaperLib.TranslatingSoliton.exists_incomplete_vertical_translator_not_himw`,
    `PaperLib.TranslatingSoliton.exists_nonVertical_entire_translator_not_himw`.
-/

public section

namespace PaperLib.TranslatingSoliton

open Filter InnerProductSpace Set TauCeti TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Canonical HIMW vertical graphical translator families in `ℝ³` -/

/-- A vertical graph `u : ℝ² → ℝ` is a **rigid radial 2D bowl graph** if it is obtained from the
canonical rotationally symmetric bowl soliton `PaperLib.GeometricFlow.radialBowlGraph` by a
horizontal translation `x₀ ∈ ℝ²` and a vertical shift `c ∈ ℝ`. -/
def IsRigidRadialBowlGraph2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    ∀ x : EuclideanSpace ℝ (Fin 2), u x = PaperLib.GeometricFlow.radialBowlGraph (x - x₀) + c

@[grind =]
theorem isRigidRadialBowlGraph2D_iff {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsRigidRadialBowlGraph2D u ↔
      ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
        ∀ x : EuclideanSpace ℝ (Fin 2),
          u x = PaperLib.GeometricFlow.radialBowlGraph (x - x₀) + c :=
  Iff.rfl

/-- A vertical graph `(Ω, u)` is a **rigid tilted grim reaper graph** if it is obtained from
`TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ` (`θ ∈ (-π/2, π/2)`) by a horizontal rigid
motion `x ↦ Q x + x₀` (`Q ∈ O(2)`) and a vertical shift `c ∈ ℝ`. At `θ = 0`, this recovers the
vertical grim reaper cylinder over a slab of width `π`. -/
def IsRigidTiltedGrimReaper2D (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (θ : ℝ) (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      Ω = (fun x ↦ Q x + x₀) ⁻¹' _root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ ∧
      ∀ x ∈ Ω,
        u x = _root_.TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ (Q x + x₀) + c

@[grind =]
theorem isRigidTiltedGrimReaper2D_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsRigidTiltedGrimReaper2D Ω u ↔
      ∃ (θ : ℝ) (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
        (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
        θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
          Ω = (fun x ↦ Q x + x₀) ⁻¹' _root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ ∧
          ∀ x ∈ Ω,
            u x = _root_.TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ (Q x + x₀) + c :=
  Iff.rfl

/-- A vertical graph `(Ω, u)` is a **Δ-wing graph** if its domain `Ω` is an open 2D slab of width
strictly greater than `π` and `u` is strictly convex on `Ω`. -/
def IsDeltaWingGraph2D (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
    ‖e‖ = 1 ∧ Real.pi < b - a ∧
      Ω = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} ∧
      StrictConvexOn ℝ Ω u

@[grind =]
theorem isDeltaWingGraph2D_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsDeltaWingGraph2D Ω u ↔
      ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
        ‖e‖ = 1 ∧ Real.pi < b - a ∧
          Ω = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} ∧
          StrictConvexOn ℝ Ω u :=
  Iff.rfl

/-! ### 2. Convexity, Hessian positivity, and open slab geometry (standard Lean axioms) -/

private lemma deriv_deriv_nonneg_of_convexOn_Ioo {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hconv : ConvexOn ℝ (Set.Ioo (-δ) δ) g)
    (hg1 : ∀ t ∈ Set.Ioo (-δ) δ, DifferentiableAt ℝ g t)
    (hg2 : DifferentiableAt ℝ (deriv g) 0) :
    0 ≤ deriv (deriv g) 0 := by
  have hmono : ∀ t ∈ Set.Ioo (0 : ℝ) δ, deriv g 0 ≤ deriv g t := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
    have ht_mem : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], ht.2⟩
    have hleft : deriv g 0 ≤ (g t - g 0) / t := by
      have hlim : Tendsto (fun s ↦ (g s - g 0) / s) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
        have h := (hg1 0 h0_mem).hasDerivAt.tendsto_slope_zero_right
        simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using h
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hcomb := hconv.2 h0_mem ht_mem (show 0 ≤ 1 - s / t by
        rw [sub_nonneg, div_le_one ht.1]; exact hs.2.le) (div_nonneg hs.1.le ht.1.le) (by ring)
      have harg : (1 - s / t) • (0 : ℝ) + (s / t) • t = s := by
        simp [smul_eq_mul]; field_simp [ht.1.ne']
      rw [harg] at hcomb
      simp only [smul_eq_mul] at hcomb
      have hmul : (g s - g 0) * t ≤ (g t - g 0) * s := by
        have h1 := mul_le_mul_of_nonneg_right hcomb ht.1.le
        have h2 : ((1 - s / t) * g 0 + s / t * g t) * t = (t - s) * g 0 + s * g t := by
          field_simp [ht.1.ne']
        linarith
      rwa [div_le_div_iff₀ hs.1 ht.1]
    have hright : (g t - g 0) / t ≤ deriv g t := by
      have hlim : Tendsto (fun s ↦ (g t - g (t - s)) / s) (𝓝[>] 0) (𝓝 (deriv g t)) := by
        have h := (hg1 t ht_mem).hasDerivAt.tendsto_slope_zero_left
        have hcomp : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] 0) (𝓝[<] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
            (eventually_mem_nhdsWithin.mono fun s hs ↦ neg_lt_zero.mpr hs)
        have h1 := h.comp hcomp
        refine h1.congr fun s ↦ ?_
        simp only [Function.comp_apply, smul_eq_mul, ← sub_eq_add_neg]
        by_cases hs0 : s = 0
        · simp [hs0]
        · field_simp [hs0]; ring
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hcomb := hconv.2 h0_mem ht_mem (div_nonneg hs.1.le ht.1.le)
        (show 0 ≤ 1 - s / t by rw [sub_nonneg, div_le_one ht.1]; exact hs.2.le) (by ring)
      have harg : (s / t) • (0 : ℝ) + (1 - s / t) • t = t - s := by
        simp [smul_eq_mul]; field_simp [ht.1.ne']
      rw [harg] at hcomb
      simp only [smul_eq_mul] at hcomb
      have hmul : (g t - g 0) * s ≤ (g t - g (t - s)) * t := by
        have h1 := mul_le_mul_of_nonneg_right hcomb ht.1.le
        have h2 : (s / t * g 0 + (1 - s / t) * g t) * t = s * g 0 + (t - s) * g t := by
          field_simp [ht.1.ne']
        linarith
      rwa [div_le_div_iff₀ ht.1 hs.1]
    exact hleft.trans hright
  have hlim2 : Tendsto (fun t ↦ (deriv g t - deriv g 0) / t) (𝓝[>] 0) (𝓝 (deriv (deriv g) 0)) := by
    have h := hg2.hasDerivAt.tendsto_slope_zero_right
    simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using h
  refine ge_of_tendsto hlim2 ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  exact div_nonneg (sub_nonneg.mpr (hmono t ht)) ht.1.le

private lemma fderiv_fderiv_eq_quad_graphHessianMatrix {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ u) x v v =
      star v.ofLp ⬝ᵥ (graphHessianMatrix u x).mulVec v.ofLp := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have h1 : fderiv ℝ (fderiv ℝ u) x v v =
      ∑ i : Fin n, ∑ j : Fin n, v i * graphHessianMatrix u x i j * v j := by
    conv_lhs => arg 1; rw [hv, map_sum]
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => arg 2; rw [hv]
    rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, graphHessianMatrix_apply]
    ring
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every `C²` convex function on an open set `Ω ⊆ ℝⁿ` has positive semidefinite coordinate Hessian
matrix `graphHessianMatrix u x` at every point `x ∈ Ω` (standard Lean axioms). -/
theorem posSemidef_graphHessianMatrix_of_convexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hconv : ConvexOn ℝ Ω u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (graphHessianMatrix u x).PosSemidef := by
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ_open.mem_nhds hx)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [(graphHessianMatrix_isSymm hu_at).apply i j], fun v ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • w
  let g : ℝ → ℝ := u ∘ γ
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_open : IsOpen (γ ⁻¹' Ω) := hΩ_open.preimage hγ_cont
  have h0_mem : (0 : ℝ) ∈ γ ⁻¹' Ω := by simpa [γ] using hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hγ_open 0 h0_mem
  have hIoo_sub : Set.Ioo (-δ) δ ⊆ γ ⁻¹' Ω := fun t ht ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
  have hγ_hasDeriv : ∀ t : ℝ, HasDerivAt γ w t := fun t ↦ by
    simpa only [γ, one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x
  have hg_hasDeriv : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt g (fderiv ℝ u (γ t) w) t := fun t ht ↦ by
    have hmem : γ t ∈ Ω := hIoo_sub ht
    have hu_t : ContDiffAt ℝ 2 u (γ t) := hu.contDiffAt (hΩ_open.mem_nhds hmem)
    exact (hu_t.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_hasDeriv t)
  have hg_hasDeriv2 : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ u) x w w) 0 := by
    have hγ0 : γ 0 = x := by simp [γ]
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) (γ 0) := by
      rw [hγ0]
      exact (hu_at.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
    have h2 : HasDerivAt (fun s ↦ fderiv ℝ u (γ s) w) (fderiv ℝ (fderiv ℝ u) x w w) 0 := by
      have h := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0
        (hfd_at.hasFDerivAt.comp_hasDerivAt 0 (hγ_hasDeriv 0))
      simpa [Function.comp_def, hγ0] using h
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hδ⟩ : (0 : ℝ) ∈ Set.Ioo (-δ) δ)] with t ht
    exact (hg_hasDeriv t ht).deriv
  have hg_conv : ConvexOn ℝ (Set.Ioo (-δ) δ) g := by
    refine ⟨convex_Ioo (-δ) δ, fun s hs t ht a b ha hb hab ↦ ?_⟩
    have harg : γ (a • s + b • t) = a • γ s + b • γ t := by
      calc γ (a • s + b • t)
          = (a + b) • x + (a * s + b * t) • w := by simp [γ, hab, smul_eq_mul]
        _ = a • γ s + b • γ t := by simp only [γ, add_smul, smul_add, mul_smul]; abel
    simpa only [g, Function.comp_apply, harg] using
      hconv.2 (hIoo_sub hs) (hIoo_sub ht) ha hb hab
  have hnonneg : 0 ≤ fderiv ℝ (fderiv ℝ u) x w w := by
    rw [← hg_hasDeriv2.deriv]
    exact deriv_deriv_nonneg_of_convexOn_Ioo hδ hg_conv
      (fun t ht ↦ (hg_hasDeriv t ht).differentiableAt) hg_hasDeriv2.differentiableAt
  rw [fderiv_fderiv_eq_quad_graphHessianMatrix] at hnonneg
  simpa [w, star_trivial] using hnonneg

/-- Every rigid radial 2D bowl graph is convex on `ℝ²`. -/
theorem convexOn_of_isRigidRadialBowlGraph2D {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsRigidRadialBowlGraph2D u) : ConvexOn ℝ Set.univ u := by
  rcases hu with ⟨x₀, c, hEq⟩
  have hbowl : ConvexOn ℝ Set.univ PaperLib.GeometricFlow.radialBowlGraph :=
    PaperLib.GeometricFlow.strictConvexOn_radialBowlGraph.convexOn
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [hEq, hEq, hEq]
  have harg : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc a • x + b • y - x₀
        = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by simp only [add_smul, smul_sub]; abel
  have hc := hbowl.2 (Set.mem_univ (x - x₀)) (Set.mem_univ (y - x₀)) ha hb hab
  rw [harg]
  simp only [smul_eq_mul] at hc ⊢
  have hc1 : (a + b) * c = c := by rw [hab, one_mul]
  linarith

/-- For every `θ ∈ (-π/2, π/2)`, the 2D vertical tilted grim reaper function is convex on its open
slab domain `tiltedGrimReaperSlab 0 θ`. -/
theorem convexOn_tiltedGrimReaperFun {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ConvexOn ℝ (_root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ)
      (_root_.TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ) := by
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  let R : ℝ := Real.pi / (2 * Real.cos θ)
  have hR_pos : 0 < R := div_pos Real.pi_pos (by positivity)
  have hslab_conv : Convex ℝ (_root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ) := by
    intro x hx y hy a b ha hb hab
    rw [_root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff] at hx hy ⊢
    change |a * x 0 + b * y 0| < R
    calc |a * x 0 + b * y 0|
        ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * R + b * R := by
          rcases ha.eq_or_lt with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · nlinarith
      _ = R := by nlinarith
  let φ : ℝ → ℝ := fun s ↦ -Real.log (Real.cos (s * Real.cos θ)) / (Real.cos θ) ^ 2
  have hφ_d1 : ∀ s ∈ Set.Ioo (-R) R,
      HasDerivAt φ (Real.tan (s * Real.cos θ) / Real.cos θ) s := by
    intro s hs
    have habs : |s * Real.cos θ| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hcosθ]
      have h1 : |s| < R := abs_lt.mpr hs
      have h2 := mul_lt_mul_of_pos_right h1 hcosθ
      have h3 : R * Real.cos θ = Real.pi / 2 := by dsimp [R]; field_simp [hcosθ.ne']
      linarith
    have hcos_s : 0 < Real.cos (s * Real.cos θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩
    have h1 : HasDerivAt (fun r ↦ r * Real.cos θ) (Real.cos θ) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.cos θ)
    have hcos_d : HasDerivAt (fun r ↦ Real.cos (r * Real.cos θ))
        (-Real.sin (s * Real.cos θ) * Real.cos θ) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (s * Real.cos θ)).comp s h1
    have h2 : HasDerivAt (fun r ↦ -Real.log (Real.cos (r * Real.cos θ)) / (Real.cos θ) ^ 2)
        (-(-(Real.sin (s * Real.cos θ)) * Real.cos θ / Real.cos (s * Real.cos θ)) /
          (Real.cos θ) ^ 2) s :=
      ((hcos_d.log hcos_s.ne').neg).div_const ((Real.cos θ) ^ 2)
    have hval : -(-(Real.sin (s * Real.cos θ)) * Real.cos θ / Real.cos (s * Real.cos θ)) /
        (Real.cos θ) ^ 2 = Real.tan (s * Real.cos θ) / Real.cos θ := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcosθ.ne', hcos_s.ne']
    rw [hval] at h2
    exact h2
  have hφ_d2 : ∀ s ∈ Set.Ioo (-R) R,
      HasDerivAt (deriv φ) (1 / (Real.cos (s * Real.cos θ)) ^ 2) s := by
    intro s hs
    have habs : |s * Real.cos θ| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hcosθ]
      have h1 : |s| < R := abs_lt.mpr hs
      have h2 := mul_lt_mul_of_pos_right h1 hcosθ
      have h3 : R * Real.cos θ = Real.pi / 2 := by dsimp [R]; field_simp [hcosθ.ne']
      linarith
    have hcos_s : 0 < Real.cos (s * Real.cos θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩
    have h1 : HasDerivAt (fun r ↦ r * Real.cos θ) (Real.cos θ) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.cos θ)
    have hsin_d : HasDerivAt (fun r ↦ Real.sin (r * Real.cos θ))
        (Real.cos (s * Real.cos θ) * Real.cos θ) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (s * Real.cos θ)).comp s h1
    have hcos_d : HasDerivAt (fun r ↦ Real.cos (r * Real.cos θ))
        (-Real.sin (s * Real.cos θ) * Real.cos θ) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (s * Real.cos θ)).comp s h1
    have htan : HasDerivAt (fun r ↦ Real.tan (r * Real.cos θ))
        (Real.cos θ / (Real.cos (s * Real.cos θ)) ^ 2) s := by
      have heq : (fun r ↦ Real.tan (r * Real.cos θ)) =
          fun r ↦ Real.sin (r * Real.cos θ) / Real.cos (r * Real.cos θ) :=
        funext fun r ↦ Real.tan_eq_sin_div_cos _
      rw [heq]
      have hdiv := hsin_d.div hcos_d hcos_s.ne'
      have hval : (Real.cos (s * Real.cos θ) * Real.cos θ * Real.cos (s * Real.cos θ) -
          Real.sin (s * Real.cos θ) * (-Real.sin (s * Real.cos θ) * Real.cos θ)) /
          Real.cos (s * Real.cos θ) ^ 2 = Real.cos θ / Real.cos (s * Real.cos θ) ^ 2 := by
        have hsc : Real.sin (s * Real.cos θ) ^ 2 + Real.cos (s * Real.cos θ) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq _
        congr 1; nlinarith
      rwa [hval] at hdiv
    have h2 : HasDerivAt (fun r ↦ Real.tan (r * Real.cos θ) / Real.cos θ)
        (1 / (Real.cos (s * Real.cos θ)) ^ 2) s := by
      have h := htan.div_const (Real.cos θ)
      convert h using 1
      field_simp [hcosθ.ne', hcos_s.ne']
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact (hφ_d1 r hr).deriv
  have hφ_conv : ConvexOn ℝ (Set.Ioo (-R) R) φ := by
    refine convexOn_of_deriv2_nonneg' (convex_Ioo (-R) R)
      (fun s hs ↦ (hφ_d1 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hφ_d2 s hs).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    change 0 ≤ deriv (deriv φ) s
    rw [(hφ_d2 s hs).deriv]
    positivity
  refine ⟨hslab_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : x 0 ∈ Set.Ioo (-R) R :=
    abs_lt.mp (_root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff.mp hx)
  have hy0 : y 0 ∈ Set.Ioo (-R) R :=
    abs_lt.mp (_root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff.mp hy)
  have hcomb := hφ_conv.2 hx0 hy0 ha hb hab
  simp only [_root_.TranslatingSoliton.tiltedGrimReaperFun_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hcomb ⊢
  change φ (a * x 0 + b * y 0) - (a * x 1 + b * y 1) * Real.tan θ ≤
    a * (φ (x 0) - x 1 * Real.tan θ) + b * (φ (y 0) - y 1 * Real.tan θ)
  linarith

/-- Every rigid tilted grim reaper graph is convex on its domain. -/
theorem convexOn_of_isRigidTiltedGrimReaper2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsRigidTiltedGrimReaper2D Ω u) :
    ConvexOn ℝ Ω u := by
  rcases hu with ⟨θ, Q, x₀, c, hθ, rfl, hEq⟩
  have hbase := convexOn_tiltedGrimReaperFun hθ
  have hconv_dom : Convex ℝ
      ((fun x ↦ Q x + x₀) ⁻¹' _root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ) := by
    intro x hx y hy a b ha hb hab
    have harg : Q (a • x + b • y) + x₀ = a • (Q x + x₀) + b • (Q y + x₀) := by
      calc Q (a • x + b • y) + x₀
          = a • Q x + b • Q y + (a + b) • x₀ := by
            rw [map_add, map_smul, map_smul, hab, one_smul]
        _ = a • (Q x + x₀) + b • (Q y + x₀) := by simp only [add_smul, smul_add]; abel
    rw [Set.mem_preimage, harg]
    exact hbase.1 hx hy ha hb hab
  refine ⟨hconv_dom, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈
      (fun x ↦ Q x + x₀) ⁻¹' _root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ :=
    hconv_dom hx hy ha hb hab
  rw [hEq _ hmem, hEq _ hx, hEq _ hy]
  have harg : Q (a • x + b • y) + x₀ = a • (Q x + x₀) + b • (Q y + x₀) := by
    calc Q (a • x + b • y) + x₀
        = a • Q x + b • Q y + (a + b) • x₀ := by
          rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (Q x + x₀) + b • (Q y + x₀) := by simp only [add_smul, smul_add]; abel
  have hc := hbase.2 hx hy ha hb hab
  rw [harg]
  simp only [smul_eq_mul] at hc ⊢
  have hc1 : (a + b) * c = c := by rw [hab, one_mul]
  linarith

/-- Every Δ-wing graph is convex on its domain. -/
theorem convexOn_of_isDeltaWingGraph2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDeltaWingGraph2D Ω u) :
    ConvexOn ℝ Ω u := by
  rcases hu with ⟨_, _, _, _, _, _, hsc⟩
  exact hsc.convexOn

/-- The domain of every rigid tilted grim reaper graph is an open 2D slab. -/
theorem exists_slab_of_isRigidTiltedGrimReaper2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsRigidTiltedGrimReaper2D Ω u) :
    ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      ‖e‖ = 1 ∧ a < b ∧ Ω = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} := by
  rcases hu with ⟨θ, Q, x₀, _, hθ, rfl, _⟩
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  let R : ℝ := Real.pi / (2 * Real.cos θ)
  have hR_pos : 0 < R := div_pos Real.pi_pos (by positivity)
  let e : EuclideanSpace ℝ (Fin 2) := Q.symm (EuclideanSpace.single 0 (1 : ℝ))
  refine ⟨e, -R - x₀ 0, R - x₀ 0, ?_, by linarith, ?_⟩
  · simp [e]
  · ext x
    simp only [Set.mem_preimage, _root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff,
      Set.mem_ofPred_eq, PiLp.add_apply]
    have hinner : ⟪x, e⟫_ℝ = (Q x) 0 := by
      have h1 : ⟪x, e⟫_ℝ = ⟪Q x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
        simpa [e] using (Q.inner_map_map x e).symm
      rw [h1, EuclideanSpace.inner_single_right]
      simp
    rw [hinner, abs_lt]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The domain of every Δ-wing graph is an open 2D slab. -/
theorem exists_slab_of_isDeltaWingGraph2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDeltaWingGraph2D Ω u) :
    ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      ‖e‖ = 1 ∧ a < b ∧ Ω = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} := by
  rcases hu with ⟨e, a, b, he, hwidth, hΩ, _⟩
  exact ⟨e, a, b, he, by linarith [Real.pi_pos], hΩ⟩

/-! ### 3. Published Classification Theorem (Hoffman–Ilmanen–Martín–White 2019, Theorem 1.1) -/

/-- **Complete Classification of Two-Dimensional Vertical Graphical Translating Solitons**
(Hoffman, Ilmanen, Martín, and White 2019, *Graphical translators for mean curvature flow*,
*Calc. Var. Partial Differential Equations* **58**(4), Paper No. 117, 29 pp., Theorem 1.1,
DOI: `10.1007/s00526-019-1560-x`, MR3985051, Zbl 1425.53081):
every intrinsically complete smooth vertical graphical translating soliton `u` over a nonempty open
connected domain `Ω ⊆ ℝ²` moving upward with velocity `e₃` belongs to one of three canonical
families:
1. the entire rotationally symmetric 2D bowl soliton (`Ω = ℝ²`, up to translation);
2. a tilted grim reaper cylinder (over an open slab of width `π / cos θ ≥ π`, up to horizontal
   rigid motion and vertical translation); or
3. a Δ-wing (a strictly convex graph over an open slab of width strictly exceeding `π`). -/
megatheorem hoffman_ilmanen_martin_white_complete_vertical_translator_2d
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ_ne : Ω.1.Nonempty) (hΩ_conn : IsConnected Ω.1)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : _root_.TranslatingSoliton.IsGraphicalTranslatorOn Ω.1
      (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) u)
    (hcomp : _root_.TranslatingSoliton.IsIntrinsicCompleteGraphOn Ω u
      (_root_.TranslatingSoliton.isGraphicalTranslatorOn_iff.mp hu).2.2.2.1) :
    (Ω.1 = Set.univ ∧ IsRigidRadialBowlGraph2D u) ∨
      IsRigidTiltedGrimReaper2D Ω.1 u ∨
      IsDeltaWingGraph2D Ω.1 u

/-! ### 4. Base-case witnesses and hypothesis-sharpness counterexamples (standard Lean axioms) -/

/-- Base-case witness (standard Lean axioms): the canonical 2D radial bowl soliton realizes the
first alternative of `hoffman_ilmanen_martin_white_complete_vertical_translator_2d`. -/
theorem isRigidRadialBowlGraph2D_radialBowlGraph :
    IsRigidRadialBowlGraph2D PaperLib.GeometricFlow.radialBowlGraph :=
  ⟨0, 0, fun x ↦ by simp⟩

/-- Base-case witness (standard Lean axioms): the 2D grim reaper cylinder realizes the second
alternative of `hoffman_ilmanen_martin_white_complete_vertical_translator_2d` at `θ = 0`. -/
theorem isRigidTiltedGrimReaper2D_grimReaperFun :
    IsRigidTiltedGrimReaper2D (_root_.TranslatingSoliton.grimReaperSlab 1)
      (_root_.TranslatingSoliton.grimReaperFun (n := 1)) := by
  refine ⟨0, LinearIsometryEquiv.refl ℝ _, 0, 0,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_, ?_⟩
  · ext x
    simp [_root_.TranslatingSoliton.mem_grimReaperSlab_iff,
      _root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff, abs_lt, neg_div]
  · intro x _
    simp [_root_.TranslatingSoliton.grimReaperFun_apply,
      _root_.TranslatingSoliton.tiltedGrimReaperFun_apply]

private lemma not_slab_of_ball {r : ℝ} (hr : 0 < r) :
    ¬ ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      ‖e‖ = 1 ∧ a < b ∧
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} := by
  rintro ⟨e, a, b, he, hab, hEq⟩
  let v : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(-e 1), e 0]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have he_sq : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at he_sq
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    nlinarith [norm_nonneg v]
  have hv_orth : ⟪v, e⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [v, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  rw [hEq] at h0_mem
  simp only [Set.mem_ofPred_eq, inner_zero_left] at h0_mem
  have hv_mem : (r • v) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [hEq]
    simp only [Set.mem_ofPred_eq, real_inner_smul_left, hv_orth, mul_zero]
    exact h0_mem
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv_norm,
    mul_one] at hv_mem
  exact lt_irrefl r hv_mem

/-- Sharpness counterexample (standard Lean axioms): restricting the grim reaper cylinder to
`Metric.ball 0 (1 / 2)` yields a nonempty open connected smooth vertical graphical translating
soliton that fails all three HIMW alternatives, showing that intrinsic completeness cannot be
omitted from `hoffman_ilmanen_martin_white_complete_vertical_translator_2d`. -/
theorem exists_incomplete_vertical_translator_not_himw :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      Ω.1.Nonempty ∧ IsConnected Ω.1 ∧
        _root_.TranslatingSoliton.IsGraphicalTranslatorOn Ω.1
          (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) u ∧
        ¬ ((Ω.1 = Set.univ ∧ IsRigidRadialBowlGraph2D u) ∨
            IsRigidTiltedGrimReaper2D Ω.1 u ∨
            IsDeltaWingGraph2D Ω.1 u) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), Metric.isOpen_ball⟩
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hne : Ω.1.Nonempty := ⟨0, Metric.mem_ball_self hr⟩
  have hconn : IsConnected Ω.1 :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).isConnected hne
  have hsub : Ω.1 ⊆ _root_.TranslatingSoliton.grimReaperSlab 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hcoord : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    have hpi : (1 : ℝ) / 2 < Real.pi / 2 := by linarith [Real.two_le_pi]
    rw [_root_.TranslatingSoliton.mem_grimReaperSlab_iff]
    rcases abs_lt.mp (lt_of_le_of_lt hcoord (lt_trans hx hpi)) with ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  have htr := (_root_.TranslatingSoliton.isGraphicalTranslatorOn_grimReaperFun 1).mono
    hsub hne Ω.2
  refine ⟨Ω, _root_.TranslatingSoliton.grimReaperFun (n := 1), hne, hconn, htr, ?_⟩
  rintro (⟨huniv, _⟩ | hgr | hdw)
  · have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Ω.1 := by rw [huniv]; trivial
    rw [Metric.mem_ball, dist_zero_right] at hmem
    simp at hmem
    norm_num at hmem
  · exact not_slab_of_ball hr (exists_slab_of_isRigidTiltedGrimReaper2D hgr)
  · exact not_slab_of_ball hr (exists_slab_of_isDeltaWingGraph2D hdw)

/-- Sharpness counterexample (standard Lean axioms): the zero function `u ≡ 0` on `ℝ²` is an entire
(hence intrinsically complete) graphical translating soliton moving horizontally along `e₁`, yet is
neither a rigid radial bowl graph nor defined over an open slab, showing that the vertical velocity
hypothesis `T = e₃` cannot be omitted from
`hoffman_ilmanen_martin_white_complete_vertical_translator_2d`. -/
theorem exists_nonVertical_entire_translator_not_himw :
    ∃ (T : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      ‖T‖ = 1 ∧ T ≠ EuclideanSpace.single (Fin.last 2) (1 : ℝ) ∧
        _root_.TranslatingSoliton.IsEntireGraphicalTranslator T u ∧
        ¬ (IsRigidRadialBowlGraph2D u ∨
            IsRigidTiltedGrimReaper2D Set.univ u ∨
            IsDeltaWingGraph2D Set.univ u) := by
  let T : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  have hT_norm : ‖T‖ = 1 := by simp [T]
  have hT_ne : T ≠ EuclideanSpace.single (Fin.last 2) (1 : ℝ) := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) (0 : Fin 3)
    simp [T] at h0
  have hu_tr : _root_.TranslatingSoliton.IsEntireGraphicalTranslator T u := by
    rw [_root_.TranslatingSoliton.isEntireGraphicalTranslator_iff]
    refine ⟨hT_norm, contDiff_const, fun x ↦ ?_⟩
    have hgrad0 : ∇ u x = 0 := by ext i; simp [u]
    have hH0 : graphMeanCurvature u x = 0 := by
      rw [graphMeanCurvature_eq_sum (contDiff_const.contDiffAt)]
      simp
    rw [hH0]
    have hN0 : graphUpwardNormal u x = EuclideanSpace.single (Fin.last 2) (1 : ℝ) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [graphUpwardNormal_last]
        simp [graphAreaElement_apply, hgrad0]
      · rw [graphUpwardNormal_castSucc]
        simp only [hgrad0, PiLp.zero_apply, mul_zero, PiLp.single_apply,
          ite_eq_right (Fin.castSucc_ne_last i)]
    rw [hN0]
    simp [T, EuclideanSpace.inner_single_right]
  refine ⟨T, u, hT_norm, hT_ne, hu_tr, ?_⟩
  rintro (hbowl | hgr | hdw)
  · rcases hbowl with ⟨x₀, c, hEq⟩
    have h0 : (0 : ℝ) = PaperLib.GeometricFlow.radialBowlGraph 0 + c := by
      simpa [u] using hEq x₀
    have hc0 : c = 0 := by
      rw [PaperLib.GeometricFlow.radialBowlGraph_zero, zero_add] at h0; linarith
    let p : EuclideanSpace ℝ (Fin 2) := x₀ + EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
    have hp : (0 : ℝ) = PaperLib.GeometricFlow.radialBowlGraph
        (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) := by
      have h1 := hEq p
      simp only [u, p, add_sub_cancel_left, hc0, add_zero] at h1
      exact h1
    have hquad := PaperLib.GeometricFlow.radialBowlGraph_lower_quad
      (EuclideanSpace.single (0 : Fin 2) (2 : ℝ))
    have hnorm2 : ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ = 2 := by simp
    rw [hnorm2, ← hp] at hquad
    norm_num at hquad
  · rcases exists_slab_of_isRigidTiltedGrimReaper2D hgr with ⟨e, a, b, he, _, hEq⟩
    have hmem : (b • e) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := Set.mem_univ _
    rw [hEq] at hmem
    have hinner : ⟪b • e, e⟫_ℝ = b := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith [hmem.2]
  · rcases exists_slab_of_isDeltaWingGraph2D hdw with ⟨e, a, b, he, _, hEq⟩
    have hmem : (b • e) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := Set.mem_univ _
    rw [hEq] at hmem
    have hinner : ⟪b • e, e⟫_ℝ = b := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith [hmem.2]

end PaperLib.TranslatingSoliton
