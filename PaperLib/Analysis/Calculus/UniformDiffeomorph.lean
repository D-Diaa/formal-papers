/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Topology.Covering.ProperHomeomorph
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Uniform Metric on Homeomorphisms and Smooth Cube Approximation

This module develops two foundational geometric and analytic tools on compact metric spaces and
finite-dimensional Euclidean spaces:

1. **Uniform metric on homeomorphisms and completeness**:
   On any compact metric space `X`, the uniform metric
   `Homeomorph.unifDist Φ Ψ = dist (Φ : C(X, X)) Ψ + dist (Φ.symm : C(X, X)) Ψ.symm`
   is complete (`Homeomorph.exists_homeomorph_tendsto_unifDist`) and preserves pointwise boundary
   conditions (`Homeomorph.exists_homeomorph_tendsto_unifDist_eqOn`).
2. **Smooth diffeomorphism approximation on the unit cube**:
   Any `C¹` homeomorphism/diffeomorphism `Φ` of `EuclideanSpace ℝ (Fin n)` preserving the closed
   unit cube `{x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}` and
   equal to the identity outside a compact subset of its interior can be approximated arbitrarily
   closely in `Homeomorph.unifDist` on the cube by `C^∞` diffeomorphisms fixing a neighborhood of
   boundary (`EuclideanSpace.exists_diffeomorph_unifDist_lt`,
   `EuclideanSpace.exists_diffeomorph_unifDist_lt_of_det_pos`).

## Main declarations

* `Homeomorph.unifDist`, `Homeomorph.unifDist_def`, `Homeomorph.unifDist_nonneg`,
  `Homeomorph.unifDist_self`, `Homeomorph.unifDist_comm`, `Homeomorph.unifDist_triangle`,
  `Homeomorph.unifDist_symm`, `Homeomorph.unifDist_eq_zero_iff`,
  `Homeomorph.dist_coe_le_unifDist`, `Homeomorph.dist_symm_coe_le_unifDist`,
  `Homeomorph.dist_apply_le_unifDist`, `Homeomorph.dist_symm_apply_le_unifDist`,
  `Homeomorph.unifDist_le_of_forall_dist_le`, `Homeomorph.unifDist_lt_of_forall_dist_lt`,
  `Homeomorph.tendsto_unifDist_zero_iff`, `Homeomorph.tendsto_unifDist_zero_iff_tendstoUniformly`,
  `Homeomorph.exists_homeomorph_tendsto_unifDist`, `Homeomorph.eqOn_of_tendsto_unifDist`,
  `Homeomorph.exists_homeomorph_tendsto_unifDist_eqOn`, `Homeomorph.restrictSelf`,
  `Homeomorph.unifDist_refl_flip_Icc`.
* `EuclideanSpace.exists_diffeomorph_unifDist_lt`,
  `EuclideanSpace.exists_diffeomorph_unifDist_lt_of_det_pos`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

/-! ### 1. Uniform Metric on Homeomorphisms and Completeness -/

namespace Homeomorph

section UnifDist

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Uniform metric on homeomorphisms of a compact metric space `X`:
`d(Φ, Ψ) = dist (Φ : C(X, X)) (Ψ : C(X, X)) + dist (Φ.symm : C(X, X)) (Ψ.symm : C(X, X))`. -/
def unifDist (Φ Ψ : X ≃ₜ X) : ℝ :=
  dist (Φ : C(X, X)) (Ψ : C(X, X)) + dist (Φ.symm : C(X, X)) (Ψ.symm : C(X, X))

/-- Definitional formula for `Homeomorph.unifDist`. -/
theorem unifDist_def (Φ Ψ : X ≃ₜ X) :
    Φ.unifDist Ψ =
      dist (Φ : C(X, X)) (Ψ : C(X, X)) + dist (Φ.symm : C(X, X)) (Ψ.symm : C(X, X)) :=
  rfl

theorem unifDist_nonneg (Φ Ψ : X ≃ₜ X) : 0 ≤ Φ.unifDist Ψ :=
  add_nonneg dist_nonneg dist_nonneg

@[simp]
theorem unifDist_self (Φ : X ≃ₜ X) : Φ.unifDist Φ = 0 := by
  simp [unifDist_def]

theorem unifDist_comm (Φ Ψ : X ≃ₜ X) : Φ.unifDist Ψ = Ψ.unifDist Φ := by
  simp only [unifDist_def, dist_comm]

theorem unifDist_triangle (Φ Ψ Χ : X ≃ₜ X) :
    Φ.unifDist Χ ≤ Φ.unifDist Ψ + Ψ.unifDist Χ := by
  simp only [unifDist_def]
  linarith [dist_triangle (Φ : C(X, X)) (Ψ : C(X, X)) (Χ : C(X, X)),
    dist_triangle (Φ.symm : C(X, X)) (Ψ.symm : C(X, X)) (Χ.symm : C(X, X))]

@[simp]
theorem unifDist_symm (Φ Ψ : X ≃ₜ X) : Φ.symm.unifDist Ψ.symm = Φ.unifDist Ψ := by
  simp [unifDist_def, add_comm]

@[simp]
theorem unifDist_eq_zero_iff (Φ Ψ : X ≃ₜ X) : Φ.unifDist Ψ = 0 ↔ Φ = Ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ unifDist_self Φ⟩
  have h1 : dist (Φ : C(X, X)) (Ψ : C(X, X)) = 0 := by
    have ha : 0 ≤ dist (Φ : C(X, X)) (Ψ : C(X, X)) := dist_nonneg
    have hb : 0 ≤ dist (Φ.symm : C(X, X)) (Ψ.symm : C(X, X)) := dist_nonneg
    linarith [unifDist_def Φ Ψ]
  have h2 : (Φ : C(X, X)) = (Ψ : C(X, X)) := dist_eq_zero.mp h1
  exact Homeomorph.ext (ContinuousMap.congr_fun h2)

theorem dist_coe_le_unifDist (Φ Ψ : X ≃ₜ X) :
    dist (Φ : C(X, X)) (Ψ : C(X, X)) ≤ Φ.unifDist Ψ :=
  le_add_of_nonneg_right dist_nonneg

theorem dist_symm_coe_le_unifDist (Φ Ψ : X ≃ₜ X) :
    dist (Φ.symm : C(X, X)) (Ψ.symm : C(X, X)) ≤ Φ.unifDist Ψ :=
  le_add_of_nonneg_left dist_nonneg

theorem dist_apply_le_unifDist (Φ Ψ : X ≃ₜ X) (x : X) :
    dist (Φ x) (Ψ x) ≤ Φ.unifDist Ψ :=
  (ContinuousMap.dist_apply_le_dist (f := (Φ : C(X, X))) (g := (Ψ : C(X, X))) x).trans
    (dist_coe_le_unifDist Φ Ψ)

theorem dist_symm_apply_le_unifDist (Φ Ψ : X ≃ₜ X) (x : X) :
    dist (Φ.symm x) (Ψ.symm x) ≤ Φ.unifDist Ψ :=
  (ContinuousMap.dist_apply_le_dist (f := (Φ.symm : C(X, X)))
    (g := (Ψ.symm : C(X, X))) x).trans (dist_symm_coe_le_unifDist Φ Ψ)

theorem unifDist_le_of_forall_dist_le {Φ Ψ : X ≃ₜ X} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (h1 : ∀ x : X, dist (Φ x) (Ψ x) ≤ r₁)
    (h2 : ∀ x : X, dist (Φ.symm x) (Ψ.symm x) ≤ r₂) :
    Φ.unifDist Ψ ≤ r₁ + r₂ :=
  add_le_add ((ContinuousMap.dist_le hr₁).mpr h1) ((ContinuousMap.dist_le hr₂).mpr h2)

theorem unifDist_lt_of_forall_dist_lt {Φ Ψ : X ≃ₜ X} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (h1 : ∀ x : X, dist (Φ x) (Ψ x) < r₁)
    (h2 : ∀ x : X, dist (Φ.symm x) (Ψ.symm x) < r₂) :
    Φ.unifDist Ψ < r₁ + r₂ :=
  add_lt_add ((ContinuousMap.dist_lt_iff hr₁).mpr h1) ((ContinuousMap.dist_lt_iff hr₂).mpr h2)

theorem tendsto_unifDist_zero_iff {ι : Type*} {l : Filter ι} {Φ : ι → X ≃ₜ X}
    {Φlim : X ≃ₜ X} :
    Tendsto (fun k ↦ (Φ k).unifDist Φlim) l (𝓝 0) ↔
      Tendsto (fun k ↦ (Φ k : C(X, X))) l (𝓝 (Φlim : C(X, X))) ∧
        Tendsto (fun k ↦ ((Φ k).symm : C(X, X))) l (𝓝 (Φlim.symm : C(X, X))) := by
  rw [tendsto_iff_dist_tendsto_zero (f := fun k ↦ (Φ k : C(X, X))),
    tendsto_iff_dist_tendsto_zero (f := fun k ↦ ((Φ k).symm : C(X, X)))]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ dist_coe_le_unifDist (Φ k) Φlim) h
  · exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ dist_symm_coe_le_unifDist (Φ k) Φlim) h
  · simpa [unifDist_def] using h1.add h2

theorem tendsto_unifDist_zero_iff_tendstoUniformly {ι : Type*} {l : Filter ι}
    {Φ : ι → X ≃ₜ X} {Φlim : X ≃ₜ X} :
    Tendsto (fun k ↦ (Φ k).unifDist Φlim) l (𝓝 0) ↔
      TendstoUniformly (fun k ↦ (Φ k : X → X)) Φlim l ∧
        TendstoUniformly (fun k ↦ ((Φ k).symm : X → X)) Φlim.symm l := by
  rw [tendsto_unifDist_zero_iff]
  have hemb := (ContinuousMap.isUniformInducing_equivBoundedOfCompact X X).isInducing
  rw [hemb.tendsto_nhds_iff, hemb.tendsto_nhds_iff]
  simp_rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
  rfl

/-- **Completeness of the uniform metric on homeomorphisms**: every sequence of self-homeomorphisms
of a compact metric space `X` that is Cauchy with respect to `Homeomorph.unifDist` converges in
`Homeomorph.unifDist` (hence both forward maps and inverses converge uniformly) to a
self-homeomorphism `Φlim : X ≃ₜ X`. -/
theorem exists_homeomorph_tendsto_unifDist (Φ : ℕ → X ≃ₜ X)
    (hΦ : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (Φ m).unifDist (Φ n) < ε) :
    ∃ Φlim : X ≃ₜ X, Tendsto (fun k ↦ (Φ k).unifDist Φlim) atTop (𝓝 0) := by
  have : CompleteSpace X := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have hcauchy_fwd : CauchySeq (fun k ↦ (Φ k : C(X, X))) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hΦ ε hε
      exact ⟨N, fun m hm n hn ↦ (dist_coe_le_unifDist (Φ m) (Φ n)).trans_lt (hN m hm n hn)⟩
  have hcauchy_inv : CauchySeq (fun k ↦ ((Φ k).symm : C(X, X))) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hΦ ε hε
      exact ⟨N, fun m hm n hn ↦
        (dist_symm_coe_le_unifDist (Φ m) (Φ n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchy_fwd
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy_inv
  have hfg : ∀ x : X, f (g x) = x := by
    intro x
    have hgx : Tendsto (fun k ↦ (Φ k).symm x) atTop (𝓝 (g x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ ContinuousMap.dist_apply_le_dist (f := ((Φ k).symm : C(X, X))) (g := g) x)
        (tendsto_iff_dist_tendsto_zero.mp hg)
    have h1 : Tendsto (fun k ↦ dist (f (g x)) (f ((Φ k).symm x))) atTop (𝓝 0) := by
      simpa [dist_self] using
        ((tendsto_const_nhds (x := f (g x))).dist (f.continuous.continuousAt.tendsto.comp hgx))
    have h2 :
        Tendsto (fun k ↦ dist (f ((Φ k).symm x)) ((Φ k) ((Φ k).symm x))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
        (tendsto_iff_dist_tendsto_zero.mp hf)
      rw [dist_comm]
      exact ContinuousMap.dist_apply_le_dist (f := (Φ k : C(X, X))) (g := f) ((Φ k).symm x)
    have hsum : Tendsto (fun _ : ℕ ↦ dist (f (g x)) x) atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) (by simpa using h1.add h2)
      simpa using dist_triangle (f (g x)) (f ((Φ k).symm x)) ((Φ k) ((Φ k).symm x))
    exact dist_eq_zero.mp (tendsto_const_nhds_iff.mp hsum)
  have hgf : ∀ x : X, g (f x) = x := by
    intro x
    have hfx : Tendsto (fun k ↦ Φ k x) atTop (𝓝 (f x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ ContinuousMap.dist_apply_le_dist (f := (Φ k : C(X, X))) (g := f) x)
        (tendsto_iff_dist_tendsto_zero.mp hf)
    have h1 : Tendsto (fun k ↦ dist (g (f x)) (g (Φ k x))) atTop (𝓝 0) := by
      simpa [dist_self] using
        ((tendsto_const_nhds (x := g (f x))).dist (g.continuous.continuousAt.tendsto.comp hfx))
    have h2 : Tendsto (fun k ↦ dist (g (Φ k x)) ((Φ k).symm (Φ k x))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
        (tendsto_iff_dist_tendsto_zero.mp hg)
      rw [dist_comm]
      exact ContinuousMap.dist_apply_le_dist (f := ((Φ k).symm : C(X, X))) (g := g) (Φ k x)
    have hsum : Tendsto (fun _ : ℕ ↦ dist (g (f x)) x) atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) (by simpa using h1.add h2)
      simpa using dist_triangle (g (f x)) (g (Φ k x)) ((Φ k).symm (Φ k x))
    exact dist_eq_zero.mp (tendsto_const_nhds_iff.mp hsum)
  let Φlim : X ≃ₜ X :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }
  exact ⟨Φlim, tendsto_unifDist_zero_iff.mpr ⟨hf, hg⟩⟩

theorem eqOn_of_tendsto_unifDist {Φ : ℕ → X ≃ₜ X} {Φlim : X ≃ₜ X}
    (hlim : Tendsto (fun k ↦ (Φ k).unifDist Φlim) atTop (𝓝 0))
    {ψ : X → X} {A : Set X} (hA : ∀ k : ℕ, EqOn (Φ k) ψ A) :
    EqOn Φlim ψ A := by
  intro x hx
  have h1 : Tendsto (fun k ↦ Φ k x) atTop (𝓝 (Φlim x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ dist_apply_le_unifDist (Φ k) Φlim x) hlim
  have h2 : Tendsto (fun k ↦ Φ k x) atTop (𝓝 (ψ x)) :=
    tendsto_const_nhds.congr fun k ↦ (hA k hx).symm
  exact tendsto_nhds_unique h1 h2

/-- Completeness of `Homeomorph.unifDist` preserving pointwise boundary agreement `EqOn (Φ k) ψ A`
(and in particular fixing `A` when `ψ = id`). -/
theorem exists_homeomorph_tendsto_unifDist_eqOn (Φ : ℕ → X ≃ₜ X)
    (hΦ : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (Φ m).unifDist (Φ n) < ε)
    {ψ : X → X} {A : Set X} (hA : ∀ k : ℕ, EqOn (Φ k) ψ A) :
    ∃ Φlim : X ≃ₜ X,
      Tendsto (fun k ↦ (Φ k).unifDist Φlim) atTop (𝓝 0) ∧ EqOn Φlim ψ A := by
  obtain ⟨Φlim, hlim⟩ := exists_homeomorph_tendsto_unifDist Φ hΦ
  exact ⟨Φlim, hlim, eqOn_of_tendsto_unifDist hlim hA⟩

/-- Nontrivial separation witness for `Homeomorph.unifDist` on `Set.Icc (0 : ℝ) 1`: the
reflection `x ↦ 1 - x` has uniform distance `2` from the identity. -/
theorem unifDist_refl_flip_Icc :
    (Homeomorph.refl (Icc (0 : ℝ) 1)).unifDist
      ({ toFun := fun x ↦ ⟨1 - x.1, by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩
         invFun := fun x ↦ ⟨1 - x.1, by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩
         left_inv := fun x ↦ Subtype.ext (by ring)
         right_inv := fun x ↦ Subtype.ext (by ring)
         continuous_toFun := by fun_prop
         continuous_invFun := by fun_prop } : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1) = 2 := by
  let idMap : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 := Homeomorph.refl _
  let flip : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 :=
    { toFun := fun x ↦ ⟨1 - x.1, by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩
      invFun := fun x ↦ ⟨1 - x.1, by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩
      left_inv := fun x ↦ Subtype.ext (by ring)
      right_inv := fun x ↦ Subtype.ext (by ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hle : idMap.unifDist flip ≤ 1 + 1 := by
    refine unifDist_le_of_forall_dist_le zero_le_one zero_le_one (fun x ↦ ?_) (fun x ↦ ?_)
    · change |x.1 - (1 - x.1)| ≤ 1
      rw [abs_le]
      constructor <;> linarith [x.2.1, x.2.2]
    · change |x.1 - (1 - x.1)| ≤ 1
      rw [abs_le]
      constructor <;> linarith [x.2.1, x.2.2]
  have hge : (2 : ℝ) ≤ idMap.unifDist flip := by
    let x₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    have h0 : (1 : ℝ) ≤ dist (idMap x₀) (flip x₀) := by
      change (1 : ℝ) ≤ |(0 : ℝ) - (1 - 0)|
      norm_num
    have h1 : (1 : ℝ) ≤ dist (idMap.symm x₀) (flip.symm x₀) := by
      change (1 : ℝ) ≤ |(0 : ℝ) - (1 - 0)|
      norm_num
    have hd0 : (1 : ℝ) ≤ dist (idMap : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1))
        (flip : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)) :=
      h0.trans (ContinuousMap.dist_apply_le_dist
        (f := (idMap : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)))
        (g := (flip : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1))) x₀)
    have hd1 : (1 : ℝ) ≤ dist (idMap.symm : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1))
        (flip.symm : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)) :=
      h1.trans (ContinuousMap.dist_apply_le_dist
        (f := (idMap.symm : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)))
        (g := (flip.symm : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1))) x₀)
    rw [unifDist_def]
    linarith
  linarith

end UnifDist

/-- Restriction of a self-homeomorphism `Φ : X ≃ₜ X` to an invariant subset `s : Set X`
(`Φ '' s = s`). -/
def restrictSelf {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) {s : Set X}
    (hs : Φ '' s = s) : s ≃ₜ s :=
  (Φ.image s).trans (Homeomorph.setCongr hs)

@[simp]
theorem restrictSelf_coe_apply {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) {s : Set X}
    (hs : Φ '' s = s) (x : s) : (Φ.restrictSelf hs x : X) = Φ x :=
  rfl

@[simp]
theorem restrictSelf_symm_coe_apply {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) {s : Set X}
    (hs : Φ '' s = s) (x : s) : ((Φ.restrictSelf hs).symm x : X) = Φ.symm x :=
  rfl

end Homeomorph

/-! ### 2. Unit Cube and Smooth Diffeomorphism Approximation -/

namespace EuclideanSpace

private abbrev unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1}

private lemma unitCube_def (n : ℕ) :
    unitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} :=
  rfl

private lemma mem_unitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

private lemma isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
  have hpre : unitCube n = e ⁻¹' (Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
    ext x
    exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
  rw [hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma interior_unitCube (n : ℕ) :
    interior (unitCube n) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1} := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
  have hpre : unitCube n = e ⁻¹' (Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
    ext x
    exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
  rw [hpre, ← e.preimage_interior, interior_pi_set finite_univ]
  ext x
  simp only [mem_preimage, mem_univ_pi, interior_Icc, mem_Ioo, mem_ofPred_eq]
  rfl

private lemma mem_interior_unitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (unitCube n) ↔ ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1 := by
  rw [interior_unitCube]
  rfl

private lemma convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

private lemma zero_mem_unitCube (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitCube n :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

private lemma continuousLinearMap_isInvertible_of_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : E →L[ℝ] E} (hdet : L.det ≠ 0) :
    L.IsInvertible := by
  have hker : LinearMap.ker (L : E →ₗ[ℝ] E) = ⊥ := by
    rw [ContinuousLinearMap.det] at hdet
    exact not_not.mp (LinearMap.det_eq_zero_iff_ker_ne_bot.not.mp hdet)
  have hinj : Injective (L : E →ₗ[ℝ] E) := LinearMap.ker_eq_bot.mp hker
  have hbij : Bijective (L : E →ₗ[ℝ] E) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (L : E →ₗ[ℝ] E) hbij).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

private lemma exists_pos_isInvertible_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsCompact K)
    {A : E → E →L[ℝ] E} (hAc : Continuous A) (hA : ∀ x ∈ K, (A x).IsInvertible) :
    ∃ δ > 0, ∀ x ∈ K, ∀ B : E →L[ℝ] E, ‖B - A x‖ < δ → B.IsInvertible := by
  by_cases hE : Subsingleton E
  · refine ⟨1, zero_lt_one, fun x _ B _ ↦ ?_⟩
    exact ⟨ContinuousLinearEquiv.refl ℝ E, Subsingleton.elim _ _⟩
  · rw [not_subsingleton_iff_nontrivial] at hE
    by_cases hKe : K = ∅
    · subst hKe
      exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
    have hcov : ∀ x : K, ∃ r > 0, ∀ y ∈ ball (x : E) r, ∀ B : E →L[ℝ] E,
        ‖B - A y‖ < r → B.IsInvertible := by
      rintro ⟨x, hx⟩
      obtain ⟨e, he⟩ := hA x hx
      have he_symm_pos : 0 < ‖(e.symm : E →L[ℝ] E)‖ :=
        norm_pos_iff.mpr (by
          intro h0
          obtain ⟨u, v, huv⟩ := exists_pair_ne E
          have hu : (e.symm : E →L[ℝ] E) (e u) = (e.symm : E →L[ℝ] E) (e v) := by
            rw [h0]
            simp
          exact huv (by simpa using hu))
      set ρ : ℝ := ‖(e.symm : E →L[ℝ] E)‖⁻¹ / 2
      have hρ : 0 < ρ := by positivity
      obtain ⟨s, hs, hAs⟩ := Metric.continuousAt_iff.mp hAc.continuousAt ρ hρ
      refine ⟨min s ρ, lt_min hs hρ, fun y hy B hB ↦ ?_⟩
      have hys : dist y x < s := (mem_ball.mp hy).trans_le (min_le_left s ρ)
      have hAy : ‖A y - A x‖ < ρ := by
        simpa [dist_eq_norm] using hAs hys
      have hB_lt : ‖B - (e : E →L[ℝ] E)‖ < ‖(e.symm : E →L[ℝ] E)‖⁻¹ := by
        rw [he]
        have h1 : ‖B - A x‖ ≤ ‖B - A y‖ + ‖A y - A x‖ :=
          norm_sub_le_norm_sub_add_norm_sub B (A y) (A x)
        have h2 : min s ρ ≤ ρ := min_le_right s ρ
        have h3 : ρ + ρ = ‖(e.symm : E →L[ℝ] E)‖⁻¹ := by simp [ρ]
        linarith
      refine ContinuousLinearMap.isInvertible_of_norm_sub_lt e ?_
      rw [← NNReal.coe_lt_coe, coe_nnNorm]
      simpa using hB_lt
    choose r hr_pos hr_inv using hcov
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ ball (x : E) (r x))
      (fun _ ↦ isOpen_ball)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
    have hKne : K.Nonempty := nonempty_iff_ne_empty.mpr hKe
    have ht_ne : t.Nonempty := by
      obtain ⟨x, hx⟩ := hKne
      obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
      exact ⟨i, hi⟩
    refine ⟨t.inf' ht_ne r, (Finset.lt_inf'_iff ht_ne).mpr fun i _ ↦ hr_pos i, ?_⟩
    intro x hx B hB
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact hr_inv i x hxi B (hB.trans_le (Finset.inf'_le r hi))

private lemma contDiff_of_contDiffOn_interior_unitCube_eqOn_id {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ_cd : ContDiffOn ℝ 1 Φ (interior (unitCube n)))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hK_sub : K ⊆ interior (unitCube n)) (hΦ_eq : ∀ x ∉ K, Φ x = x) :
    ContDiff ℝ 1 Φ := by
  rw [← contDiffOn_univ]
  have hcov : (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ interior (unitCube n) ∪ Kᶜ := by
    intro x _
    by_cases hx : x ∈ K
    · exact Or.inl (hK_sub hx)
    · exact Or.inr hx
  have hKc_cd : ContDiffOn ℝ 1 Φ Kᶜ :=
    (contDiff_id.contDiffOn (s := Kᶜ)).congr fun x hx ↦ hΦ_eq x hx
  exact (hΦ_cd.union_of_isOpen hKc_cd isOpen_interior hKc.isClosed.isOpen_compl).mono hcov

private lemma bijective_of_injOn_unitCube_image_eq_eq_id {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ_inj : InjOn Φ (unitCube n)) (hΦ_img : Φ '' unitCube n = unitCube n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ unitCube n)
    (hΦ_eq : ∀ x ∉ K, Φ x = x) :
    Bijective Φ := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · by_cases hx : x ∈ unitCube n <;> by_cases hy : y ∈ unitCube n
    · exact hΦ_inj hx hy hxy
    · have hFx : Φ x ∈ unitCube n := hΦ_img ▸ ⟨x, hx, rfl⟩
      have hFy : Φ y = y := hΦ_eq y fun hyK ↦ hy (hK_sub hyK)
      rw [hxy, hFy] at hFx
      exact (hy hFx).elim
    · have hFy : Φ y ∈ unitCube n := hΦ_img ▸ ⟨y, hy, rfl⟩
      have hFx : Φ x = x := hΦ_eq x fun hxK ↦ hx (hK_sub hxK)
      rw [← hxy, hFx] at hFy
      exact (hx hFy).elim
    · rw [hΦ_eq x fun hxK ↦ hx (hK_sub hxK), hΦ_eq y fun hyK ↦ hy (hK_sub hyK)] at hxy
      exact hxy
  · by_cases hy : y ∈ unitCube n
    · obtain ⟨x, _, hx⟩ := hΦ_img ▸ hy
      exact ⟨x, hx⟩
    · exact ⟨y, hΦ_eq y fun hyK ↦ hy (hK_sub hyK)⟩

private lemma image_unitCube_eq_of_bijective_eq_id {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ_bij : Bijective Ψ) {K : Set (EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ unitCube n)
    (hΨ_eq : ∀ x ∉ K, Ψ x = x) :
    Ψ '' unitCube n = unitCube n := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hy
    have hΨy : Ψ (Ψ x) = Ψ x := hΨ_eq (Ψ x) fun hK ↦ hy (hK_sub hK)
    rw [hΨ_bij.1 hΨy] at hy
    exact hy hx
  · intro hy
    obtain ⟨x, rfl⟩ := hΨ_bij.2 y
    by_cases hx : x ∈ unitCube n
    · exact ⟨x, hx, rfl⟩
    · have hΨx : Ψ x = x := hΨ_eq x fun hK ↦ hx (hK_sub hK)
      rw [hΨx] at hy
      exact (hx hy).elim

private lemma isProperMap_of_eqOn_id_compl_isCompact {E : Type*} [MetricSpace E]
    {f : E → E} (hf : Continuous f) {K : Set E} (hK : IsCompact K) (hf_eq : ∀ x ∉ K, f x = x) :
    IsProperMap f := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf, fun C hC ↦ ?_⟩
  have hsub : f ⁻¹' C ⊆ C ∪ K := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact Or.inr hxK
    · exact Or.inl (by simpa [hf_eq x hxK] using hx)
  exact (hC.union hK).of_isClosed_subset (hC.isClosed.preimage hf) hsub

private lemma isLocalHomeomorph_of_contDiff_isInvertible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : E, (fderiv ℝ f x).IsInvertible) :
    IsLocalHomeomorph f := by
  intro x
  obtain ⟨e, he⟩ := hinv x
  obtain ⟨Θ, hΘ, hxΘ, -, -⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    hf.contDiffOn isOpen_univ (mem_univ x) le_rfl he
  exact ⟨Θ, hxΘ, hΘ.symm⟩

/-- **Smooth approximation of `C¹` cube diffeomorphisms in the uniform metric**: if `Φ` is a
self-homeomorphism of `EuclideanSpace ℝ (Fin n)` that is `C¹` on the interior of the unit cube
`Q := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}`, satisfies `Φ '' Q = Q`, equals the identity outside a
compact subset `K ⊆ interior Q`, and has invertible Fréchet derivative on `interior Q`, then for
every `ε > 0` there exists a `C^∞` global diffeomorphism `Ψ` fixing the complement of a compact
subset `K' ⊆ interior Q` (hence preserving `Q`) whose restriction to `Q` is within `ε` of `Φ` in
`Homeomorph.unifDist`. -/
theorem exists_diffeomorph_unifDist_lt {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiffOn ℝ 1 Φ
      (interior {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1}))
    (hΦ_img : Φ '' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1})
    (hΦ_supp :
      ∃ K ⊆ interior {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1},
        IsCompact K ∧ ∀ x ∉ K, Φ x = x)
    (hΦ_inv :
      ∀ x ∈ interior {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1},
        (fderiv ℝ Φ x).IsInvertible)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
      (∃ K' ⊆
          interior {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1},
        IsCompact K' ∧ ∀ x ∉ K', Ψ x = x) ∧
      ∃ hΨ_img :
          Ψ '' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} =
            {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1},
        let : CompactSpace
            {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} :=
          isCompact_iff_compactSpace.mp (by
            let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
              PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
            have hpre :
                {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} =
                  e ⁻¹' (Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
              ext x
              exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
            rw [hpre]
            exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc))
        (Φ.restrictSelf hΦ_img).unifDist (Ψ.toHomeomorph.restrictSelf hΨ_img) < ε := by
  have : CompactSpace (unitCube n) := isCompact_iff_compactSpace.mp (isCompact_unitCube n)
  by_cases hn : n = 0
  · subst hn
    refine ⟨Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        (EuclideanSpace ℝ (Fin 0)) ∞,
      ⟨∅, empty_subset _, isCompact_empty, fun x _ ↦ Subsingleton.elim _ _⟩,
      by simp, ?_⟩
    have hunif : (Φ.restrictSelf hΦ_img).unifDist
        ((Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
          (EuclideanSpace ℝ (Fin 0)) ∞).toHomeomorph.restrictSelf (by simp)) = 0 := by
      have : Φ.restrictSelf hΦ_img =
          (Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
            (EuclideanSpace ℝ (Fin 0)) ∞).toHomeomorph.restrictSelf (by simp) :=
        Homeomorph.ext fun x ↦ Subsingleton.elim _ _
      rw [this, Homeomorph.unifDist_self]
    linarith
  obtain ⟨K, hK_sub, hKc, hΦ_eq⟩ := hΦ_supp
  have hΦ_glob : ContDiff ℝ 1 Φ :=
    contDiff_of_contDiffOn_interior_unitCube_eqOn_id hΦ_cd hKc hK_sub hΦ_eq
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ Φ x - x
  have hf_cd : ContDiff ℝ 1 f := hΦ_glob.sub contDiff_id
  have hf_tsupp : tsupport f ⊆ interior (unitCube n) := by
    refine (closure_minimal (fun x hx ↦ ?_) hKc.isClosed).trans hK_sub
    by_contra hxK
    simp [f, hΦ_eq x hxK] at hx
  have hf_csupp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ by
      by_contra hxK
      simp [f, hΦ_eq x hxK] at hx
  obtain ⟨g, K', hK'c, hK'sub, hg_prop, hlim⟩ :=
    hf_cd.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hf_csupp
      isOpen_interior hf_tsupp
  have hΦ_inv_all : ∀ x : EuclideanSpace ℝ (Fin n), (fderiv ℝ Φ x).IsInvertible := by
    intro x
    by_cases hx : x ∈ interior (unitCube n)
    · exact hΦ_inv x hx
    · have hnhd : Φ =ᶠ[𝓝 x] id :=
        eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds fun hxK ↦ hx (hK_sub hxK))
          fun y hy ↦ hΦ_eq y hy
      rw [hnhd.fderiv_eq, fderiv_id]
      exact ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), rfl⟩
  obtain ⟨δ, hδ_pos, hδ_inv⟩ :=
    exists_pos_isInvertible_of_isCompact hK'c (hΦ_glob.continuous_fderiv one_ne_zero)
      fun x _ ↦ hΦ_inv_all x
  have hunif_val : TendstoUniformly (fun m x ↦ x + g m x) Φ atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformly_iff.mp (hlim 0 (by simp)) η hη] with m hm x
    have h0 := hm x
    rw [dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
      Function.comp_apply, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map] at h0
    rw [dist_eq_norm, show Φ x - (x + g m x) = (Φ x - x) - g m x by abel]
    exact h0
  have hunif_deriv : TendstoUniformly (fun m x ↦ fderiv ℝ (fun y ↦ y + g m y) x)
      (fderiv ℝ Φ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformly_iff.mp (hlim 1 le_rfl) η hη] with m hm x
    have h1 := hm x
    have hd_sub : fderiv ℝ Φ x - fderiv ℝ (fun y ↦ y + g m y) x =
        fderiv ℝ f x - fderiv ℝ (g m) x := by
      have hg_diff : DifferentiableAt ℝ (g m) x :=
        ((hg_prop m).1.differentiable (by simp)).differentiableAt
      have hid_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y) x :=
        differentiableAt_id
      have hΦ_diff : DifferentiableAt ℝ Φ x :=
        (hΦ_glob.differentiable one_ne_zero).differentiableAt
      rw [fderiv_fun_add hid_diff hg_diff, fderiv_fun_id]
      have hf_eq : fderiv ℝ f x = fderiv ℝ Φ x - ContinuousLinearMap.id ℝ _ := by
        simpa [f] using fderiv_fun_sub hΦ_diff hid_diff
      rw [hf_eq]
      abel
    have hle : ‖fderiv ℝ f x - fderiv ℝ (g m) x‖ ≤
        ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 (g m) x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have hv : (fderiv ℝ f x - fderiv ℝ (g m) x) v =
          (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 (g m) x) (fun _ ↦ v) := by
        simp [iteratedFDeriv_one_apply]
      rw [hv]
      calc
        ‖(iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 (g m) x) (fun _ ↦ v)‖
          ≤ ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 (g m) x‖ *
              ∏ _ : Fin 1, ‖v‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 (g m) x‖ * ‖v‖ := by simp
    rw [dist_eq_norm, hd_sub]
    exact hle.trans_lt (by simpa [dist_eq_norm] using h1)
  have hΦ_symm_uc : UniformContinuousOn Φ.symm (unitCube n) :=
    (isCompact_unitCube n).uniformContinuousOn_of_continuous Φ.symm.continuous.continuousOn
  obtain ⟨η₀, hη₀_pos, hη₀_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hΦ_symm_uc (ε / 2) (half_pos hε)
  set η : ℝ := min (ε / 2) η₀
  have hη_pos : 0 < η := lt_min (half_pos hε) hη₀_pos
  have hev_val := (Metric.tendstoUniformly_iff.mp hunif_val η hη_pos).and
    (Metric.tendstoUniformly_iff.mp hunif_deriv δ hδ_pos)
  obtain ⟨m, hm_val, hm_deriv⟩ := hev_val.exists
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x + g m x
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_id.add (hg_prop m).1
  have hψ_eq : ∀ x ∉ K', ψ x = x := fun x hx ↦ by
    have hgx : g m x = 0 := by
      by_contra hne
      exact hx ((hg_prop m).2 (subset_closure hne))
    simp [ψ, hgx]
  have hψ_inv : ∀ x, (fderiv ℝ ψ x).IsInvertible := by
    intro x
    by_cases hx : x ∈ K'
    · refine hδ_inv x hx (fderiv ℝ ψ x) ?_
      simpa [ψ, dist_eq_norm, norm_sub_rev] using hm_deriv x
    · have hnhd : ψ =ᶠ[𝓝 x] id :=
        eventually_of_mem (hK'c.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ hψ_eq y hy
      rw [hnhd.fderiv_eq, fderiv_id]
      exact ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), rfl⟩
  have hψ_loc : IsLocalHomeomorph ψ :=
    isLocalHomeomorph_of_contDiff_isInvertible (hψ_cd.of_le (by simp)) hψ_inv
  have hψ_proper : IsProperMap ψ :=
    isProperMap_of_eqOn_id_compl_isCompact hψ_cd.continuous hK'c hψ_eq
  let ψHomeo : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.isLocalHomeomorphToHomeomorphOfIsProperMap hψ_loc hψ_proper
  have hψ_coe : (ψHomeo : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ψ := rfl
  have hψ_symm_cd : ContDiff ℝ ∞ ψHomeo.symm := by
    have h_on := ψHomeo.toOpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv
      (n := ∞) (by simpa [hψ_coe] using hψ_cd.contDiffOn)
      (fun x _ ↦ by simpa [hψ_coe] using hψ_inv x)
    exact contDiffOn_univ.mp (by simpa using h_on)
  let Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n) :=
    { toEquiv := ψHomeo.toEquiv
      contMDiff_toFun := hψ_cd.contMDiff
      contMDiff_invFun := hψ_symm_cd.contMDiff }
  have hΨ_coe : (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ψ := rfl
  have hΨ_img : Ψ '' unitCube n = unitCube n :=
    image_unitCube_eq_of_bijective_eq_id Ψ.toEquiv.bijective
      (hK'sub.trans interior_subset) (fun x hx ↦ by simpa [hΨ_coe] using hψ_eq x hx)
  refine ⟨Ψ, ⟨K', hK'sub, hK'c, fun x hx ↦ by simpa [hΨ_coe] using hψ_eq x hx⟩,
    hΨ_img, ?_⟩
  have hΨ_homeo : Ψ.toHomeomorph = ψHomeo := Homeomorph.ext fun _ ↦ rfl
  refine Homeomorph.unifDist_lt_of_forall_dist_lt (half_pos hε) (half_pos hε) (fun x ↦ ?_)
    (fun y ↦ ?_) |>.trans_eq (add_halves ε)
  · change dist (Φ x.1) (Ψ x.1) < ε / 2
    rw [hΨ_coe]
    exact (hm_val x.1).trans_le (min_le_left _ _)
  · change dist (Φ.symm y.1) (Ψ.toHomeomorph.symm y.1) < ε / 2
    rw [hΨ_homeo]
    let x := ψHomeo.symm y.1
    have hx_mem : x ∈ unitCube n := by
      have hy_img : y.1 ∈ Ψ '' unitCube n := hΨ_img.symm ▸ y.2
      obtain ⟨z, hz, hzy⟩ := hy_img
      have hz_eq : z = x := by
        calc
          z = ψHomeo.symm (ψHomeo z) := (ψHomeo.symm_apply_apply z).symm
          _ = ψHomeo.symm y.1 := by rw [← hzy]; rfl
      exact hz_eq ▸ hz
    have hΦx_mem : Φ x ∈ unitCube n := by
      rw [unitCube_def, ← hΦ_img]
      exact ⟨x, hx_mem, rfl⟩
    have hy_eq : y.1 = ψ x := (ψHomeo.apply_symm_apply y.1).symm
    have hdist_lt : dist (Φ x) y.1 < η₀ := by
      rw [hy_eq]
      exact (hm_val x).trans_le (min_le_right _ _)
    calc
      dist (Φ.symm y.1) x = dist (Φ.symm (Φ x)) (Φ.symm y.1) := by
        rw [Φ.symm_apply_apply, dist_comm]
      _ < ε / 2 := hη₀_uc (Φ x) hΦx_mem y.1 y.2 hdist_lt

/-- Variant of `EuclideanSpace.exists_diffeomorph_unifDist_lt` for a `C¹` map `Φ : E → E` on
an open neighborhood `U` of the unit cube `Q := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}` with
`InjOn Φ U`, `Φ '' Q = Q`, `Φ = id` outside a compact subset `K ⊆ interior Q`, and positive
Jacobian determinant on `Q`. -/
theorem exists_diffeomorph_unifDist_lt_of_det_pos {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hQU : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} ⊆ U)
    (hΦ_cd : ContDiffOn ℝ 1 Φ U) (hΦ_inj : InjOn Φ U)
    (hΦ_img : Φ '' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1})
    (hΦ_supp :
      ∃ K ⊆ interior {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1},
        IsCompact K ∧ ∀ x ∉ K, Φ x = x)
    (hΦ_det : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1},
      0 < (fderiv ℝ Φ x).det)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φe : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n)),
      (∀ x, Φe x = Φ x) ∧
      (∃ K' ⊆
          interior {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1},
        IsCompact K' ∧ ∀ x ∉ K', Ψ x = x) ∧
      ∃ (hΦe_img :
          Φe '' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} =
            {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1})
        (hΨ_img :
          Ψ '' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} =
            {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1}),
        let : CompactSpace
            {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} :=
          isCompact_iff_compactSpace.mp (by
            let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
              PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
            have hpre :
                {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} =
                  e ⁻¹' (Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
              ext x
              exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
            rw [hpre]
            exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc))
        (Φe.restrictSelf hΦe_img).unifDist (Ψ.toHomeomorph.restrictSelf hΨ_img) < ε := by
  have : CompactSpace (unitCube n) := isCompact_iff_compactSpace.mp (isCompact_unitCube n)
  obtain ⟨K, hK_sub, hKc, hΦ_eq⟩ := hΦ_supp
  have hΦ_bij : Bijective Φ :=
    bijective_of_injOn_unitCube_image_eq_eq_id (hΦ_inj.mono hQU) hΦ_img
      (hK_sub.trans interior_subset) hΦ_eq
  have hΦ_glob : ContDiff ℝ 1 Φ :=
    contDiff_of_contDiffOn_interior_unitCube_eqOn_id
      (hΦ_cd.mono (interior_subset.trans hQU)) hKc hK_sub hΦ_eq
  have hΦ_inv : ∀ x ∈ interior (unitCube n), (fderiv ℝ Φ x).IsInvertible := fun x hx ↦
    continuousLinearMap_isInvertible_of_det_ne_zero (hΦ_det x (interior_subset hx)).ne'
  have hΦ_inv_all : ∀ x, (fderiv ℝ Φ x).IsInvertible := fun x ↦ by
    by_cases hx : x ∈ interior (unitCube n)
    · exact hΦ_inv x hx
    · have hnhd : Φ =ᶠ[𝓝 x] id :=
        eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds fun hxK ↦ hx (hK_sub hxK))
          fun y hy ↦ hΦ_eq y hy
      rw [hnhd.fderiv_eq, fderiv_id]
      exact ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), rfl⟩
  let Φe : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (isLocalHomeomorph_of_contDiff_isInvertible hΦ_glob hΦ_inv_all).toHomeomorphOfBijective
      hΦ_bij
  have hΦe_coe : (Φe : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = Φ := rfl
  have hΦe_img : Φe '' unitCube n = unitCube n := hΦ_img
  obtain ⟨Ψ, hΨ_supp, hΨ_img, hdist⟩ := exists_diffeomorph_unifDist_lt Φe
    (hΦ_cd.mono (interior_subset.trans hQU)) hΦe_img ⟨K, hK_sub, hKc, hΦ_eq⟩ hΦ_inv hε
  exact ⟨Φe, Ψ, fun _ ↦ rfl, hΨ_supp, hΦe_img, hΨ_img, hdist⟩

end EuclideanSpace

end
