/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import PaperLib.Geometry.Manifold.TriangularShear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.ODE.Straightening
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Flow.Straightening
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Simultaneous Straightening of Commuting Vector Fields

This file develops the simultaneous straightening theorem (Frobenius normal form for commuting
families of linearly independent smooth vector fields) on finite-dimensional real normed spaces and
smooth boundaryless manifolds:

1. `VectorField.exists_openPartialHomeomorph_fderiv_eq_const_family`: given `r` smooth vector
   fields `Y 0, ..., Y (r - 1)` on an open neighborhood `U₀` of `x₀` in a finite-dimensional real
   normed space `E` that are linearly independent at `x₀` and pairwise commute on `U₀`, there
   exists a smooth local diffeomorphism `φ : OpenPartialHomeomorph E E` around `x₀` satisfying
   `fderiv ℝ φ y (Y i y) = Y i x₀` for all `y ∈ φ.source` and `i : Fin r`.
2. `VectorField.exists_openPartialHomeomorph_fderiv_eq_basis_box`: coordinate-box variant mapping
   an open neighborhood of `x₀` inside `U₀` diffeomorphically onto a sup-norm open box
   `Metric.ball 0 ε` in `(Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ)` centered at `0` such
   that `fderiv ℝ φ y (Y i y) = (Pi.single i 1, 0)` for all `y ∈ φ.source` and `i : Fin r`.
3. `VectorField.exists_chart_mfderiv_eq_const_family`: smooth boundaryless manifold counterpart
   producing a chart `e` of `IsManifold.maximalAtlas I ∞ M` around `x₀` and linearly independent
   vectors `u : Fin r → E` with `mfderiv I 𝓘(ℝ, E) (I ∘ e) y (Y i y) = u i` on `e.source`.
4. `VectorField.exists_openPartialHomeomorph_manifold_basis_box`: coordinate-box chart on a smooth
   boundaryless manifold `M` mapping an open neighborhood of `x₀` inside `U` onto
   `Metric.ball 0 ε` in `(Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ)` and sending each
   `Y i y` to `(Pi.single i 1, 0)`.

The proof proceeds by induction on `r`, using single-field flow-box straightening
(`TauCeti.exists_openPartialHomeomorph_fderiv_eq_const`) to normalize the transverse component of
the `(r + 1)`-st field and triangular shear elimination
(`PaperLib.Geometry.Manifold.TriangularShear`) to eliminate its tangential component along the
straightened coordinates.

## Main declarations

* `VectorField.exists_openPartialHomeomorph_fderiv_eq_const_family`
* `VectorField.exists_openPartialHomeomorph_fderiv_eq_basis_box`
* `VectorField.exists_chart_mfderiv_eq_const_family`
* `VectorField.exists_openPartialHomeomorph_manifold_basis_box`
-/

public section

noncomputable section

open Filter Set Topology VectorField
open scoped ContDiff Manifold

namespace VectorField

/-! ### Simultaneous straightening on finite-dimensional real normed spaces -/

section NormedSpaceStraightening

/-- Auxiliary inductive form of simultaneous straightening on a finite-dimensional real normed
space `E`, recording `φ.source ⊆ U₀` in addition to the straightening properties. -/
private lemma exists_openPartialHomeomorph_fderiv_eq_const_family_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r : ℕ) :
    ∀ {Y : Fin r → E → E} {U₀ : Set E} {x₀ : E},
      IsOpen U₀ → x₀ ∈ U₀ → (∀ i, ContDiffOn ℝ ∞ (Y i) U₀) →
      LinearIndependent ℝ (fun i ↦ Y i x₀) →
      (∀ i j, ∀ x ∈ U₀, VectorField.lieBracket ℝ (Y i) (Y j) x = 0) →
      ∃ φ : OpenPartialHomeomorph E E, x₀ ∈ φ.source ∧ φ.source ⊆ U₀ ∧
        (∀ y ∈ φ.source, ContDiffAt ℝ ∞ φ y) ∧ (∀ z ∈ φ.target, ContDiffAt ℝ ∞ φ.symm z) ∧
        ∀ y ∈ φ.source, ∀ i : Fin r, fderiv ℝ φ y (Y i y) = Y i x₀ := by
  induction r with
  | zero =>
    intro Y U₀ x₀ hU₀ hx₀ _ _ _
    refine ⟨OpenPartialHomeomorph.ofSet U₀ hU₀, hx₀, Subset.rfl,
      fun y hy ↦ contDiffAt_id, fun z hz ↦ contDiffAt_id, fun _ _ i ↦ Fin.elim0 i⟩
  | succ r ih =>
    intro Y U₀ x₀ hU₀ hx₀ hY_smooth hY_indep hY_comm
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    -- Step 1: Straighten the first `r` vector fields via the induction hypothesis.
    obtain ⟨φ₁, hx₀₁, hφ₁U, hφ₁, hφ₁s, hφ₁Y⟩ :=
      ih (Y := fun i : Fin r ↦ Y i.castSucc) hU₀ hx₀ (fun i ↦ hY_smooth i.castSucc)
        (hY_indep.comp Fin.castSucc (Fin.castSucc_injective r))
        (fun i j ↦ hY_comm i.castSucc j.castSucc)
    -- Step 2: Push forward `Y` by `φ₁` onto `W₁ := φ₁.target`.
    let W₁ : Set E := φ₁.target
    have hW₁ : IsOpen W₁ := φ₁.open_target
    let w₀ : E := φ₁ x₀
    have hw₀ : w₀ ∈ W₁ := φ₁.map_source hx₀₁
    let Z : Fin (r + 1) → E → E := fun i w ↦ fderiv ℝ φ₁ (φ₁.symm w) (Y i (φ₁.symm w))
    have hZ_eq_pullback : ∀ i, EqOn (Z i) (VectorField.pullback ℝ φ₁.symm (Y i)) W₁ := by
      intro i w hw
      have hy : φ₁.symm w ∈ φ₁.source := φ₁.map_target hw
      have hd1 : DifferentiableAt ℝ φ₁ (φ₁.symm w) := (hφ₁ _ hy).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ φ₁.symm w := (hφ₁s w hw).differentiableAt (by simp)
      have hev1 : φ₁ ∘ φ₁.symm =ᶠ[𝓝 w] id :=
        Filter.eventuallyEq_of_mem (hW₁.mem_nhds hw) fun z hz ↦ φ₁.right_inv hz
      have hev2 : φ₁.symm ∘ φ₁ =ᶠ[𝓝 (φ₁.symm w)] id :=
        Filter.eventuallyEq_of_mem (φ₁.open_source.mem_nhds hy) fun z hz ↦ φ₁.left_inv hz
      have hL : (fderiv ℝ φ₁ (φ₁.symm w)).comp (fderiv ℝ φ₁.symm w) =
          ContinuousLinearMap.id ℝ E :=
        (hd1.hasFDerivAt.comp w hd2.hasFDerivAt).congr_of_eventuallyEq hev1.symm |>.unique
          (hasFDerivAt_id w)
      have hR : (fderiv ℝ φ₁.symm w).comp (fderiv ℝ φ₁ (φ₁.symm w)) =
          ContinuousLinearMap.id ℝ E := by
        have hd2' : HasFDerivAt φ₁.symm (fderiv ℝ φ₁.symm w) (φ₁ (φ₁.symm w)) := by
          rw [φ₁.right_inv hw]
          exact hd2.hasFDerivAt
        have h := (hd2'.comp (φ₁.symm w) hd1.hasFDerivAt).congr_of_eventuallyEq hev2.symm
        exact h.unique (hasFDerivAt_id (φ₁.symm w))
      have hinv : (fderiv ℝ φ₁.symm w).inverse = fderiv ℝ φ₁ (φ₁.symm w) :=
        ContinuousLinearMap.inverse_eq hR hL
      rw [VectorField.pullback, hinv]
    have hZ_smooth : ∀ i, ContDiffOn ℝ ∞ (Z i) W₁ := by
      have hφ₁_on : ContDiffOn ℝ ∞ φ₁ φ₁.source :=
        fun y hy' ↦ (hφ₁ y hy').contDiffWithinAt
      have hfderiv_within : ContDiffOn ℝ ∞ (fderivWithin ℝ φ₁ φ₁.source) φ₁.source :=
        ((contDiffOn_succ_iff_fderivWithin (n := ∞) φ₁.open_source.uniqueDiffOn).1
          (by simpa using hφ₁_on)).2.2
      intro i w hw
      have hy : φ₁.symm w ∈ φ₁.source := φ₁.map_target hw
      have hev_fd : fderivWithin ℝ φ₁ φ₁.source =ᶠ[𝓝 (φ₁.symm w)] fderiv ℝ φ₁ :=
        Filter.eventuallyEq_of_mem (φ₁.open_source.mem_nhds hy) fun z hz ↦
          fderivWithin_of_isOpen φ₁.open_source hz
      have hfderiv_at : ContDiffAt ℝ ∞ (fderiv ℝ φ₁) (φ₁.symm w) :=
        (hfderiv_within.contDiffAt (φ₁.open_source.mem_nhds hy)).congr_of_eventuallyEq
          hev_fd.symm
      have hcomp1 : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ φ₁ (φ₁.symm z)) w :=
        hfderiv_at.comp w (hφ₁s w hw)
      have hY_at : ContDiffAt ℝ ∞ (Y i) (φ₁.symm w) :=
        (hY_smooth i).contDiffAt (hU₀.mem_nhds (hφ₁U hy))
      have hcomp2 : ContDiffAt ℝ ∞ (fun z ↦ Y i (φ₁.symm z)) w :=
        hY_at.comp w (hφ₁s w hw)
      exact (hcomp1.clm_apply hcomp2).contDiffWithinAt
    have hZ_const : ∀ i : Fin r, ∀ w ∈ W₁, Z i.castSucc w = Y i.castSucc x₀ :=
      fun i w hw ↦ hφ₁Y (φ₁.symm w) (φ₁.map_target hw) i
    let v : Fin (r + 1) → E := fun i ↦ Z i w₀
    have hv_eq : ∀ i, v i = fderiv ℝ φ₁ x₀ (Y i x₀) := by
      intro i
      simp [v, Z, w₀, φ₁.left_inv hx₀₁]
    have hv_indep : LinearIndependent ℝ v := by
      obtain ⟨D₀, hD₀⟩ := isInvertible_fderiv_of_contDiffAt φ₁ hx₀₁ (hφ₁ x₀ hx₀₁)
        (hφ₁s w₀ hw₀)
      have hv_map : v = fun i ↦ D₀ (Y i x₀) := by
        ext i
        rw [hv_eq i, ← hD₀]
        rfl
      rw [hv_map]
      exact (LinearMap.linearIndependent_iff D₀.toLinearMap
        (LinearEquiv.ker D₀.toLinearEquiv)).2 hY_indep
    have hZ_comm : ∀ i : Fin r, ∀ w ∈ W₁, fderiv ℝ (Z (Fin.last r)) w (v i.castSucc) = 0 := by
      intro i w hw
      have hvi : v i.castSucc = Y i.castSucc x₀ := hZ_const i w₀ hw₀
      have hev_const : Z i.castSucc =ᶠ[𝓝 w] fun _ ↦ v i.castSucc :=
        Filter.eventuallyEq_of_mem (hW₁.mem_nhds hw) fun z hz ↦
          (hZ_const i z hz).trans hvi.symm
      have hbr_const : VectorField.lieBracket ℝ (Z i.castSucc) (Z (Fin.last r)) w =
          fderiv ℝ (Z (Fin.last r)) w (v i.castSucc) := by
        rw [hev_const.lieBracket_vectorField_eq EventuallyEq.rfl]
        have hml : mlieBracket 𝓘(ℝ, E) (fun _ ↦ v i.castSucc) (Z (Fin.last r)) w =
            lieBracket ℝ (fun _ ↦ v i.castSucc) (Z (Fin.last r)) w :=
          congrFun (mlieBracket_eq_lieBracket (V := fun _ ↦ v i.castSucc) (W := Z (Fin.last r)))
            w
        rw [← hml]
        exact mlieBracket_const_left_model_space (v i.castSucc) (Z (Fin.last r)) w
      have hev_pb1 : Z i.castSucc =ᶠ[𝓝 w] VectorField.pullback ℝ φ₁.symm (Y i.castSucc) :=
        Filter.eventuallyEq_of_mem (hW₁.mem_nhds hw) (hZ_eq_pullback i.castSucc)
      have hev_pb2 : Z (Fin.last r) =ᶠ[𝓝 w] VectorField.pullback ℝ φ₁.symm (Y (Fin.last r)) :=
        Filter.eventuallyEq_of_mem (hW₁.mem_nhds hw) (hZ_eq_pullback (Fin.last r))
      have hy : φ₁.symm w ∈ φ₁.source := φ₁.map_target hw
      have hYi_diff : DifferentiableAt ℝ (Y i.castSucc) (φ₁.symm w) :=
        ((hY_smooth i.castSucc).differentiableOn (by simp)).differentiableAt
          (hU₀.mem_nhds (hφ₁U hy))
      have hYr_diff : DifferentiableAt ℝ (Y (Fin.last r)) (φ₁.symm w) :=
        ((hY_smooth (Fin.last r)).differentiableOn (by simp)).differentiableAt
          (hU₀.mem_nhds (hφ₁U hy))
      have hpb : VectorField.lieBracket ℝ (Z i.castSucc) (Z (Fin.last r)) w =
          VectorField.pullback ℝ φ₁.symm
            (VectorField.lieBracket ℝ (Y i.castSucc) (Y (Fin.last r))) w := by
        rw [hev_pb1.lieBracket_vectorField_eq hev_pb2]
        exact (VectorField.pullback_lieBracket (by norm_num : minSmoothness ℝ 2 ≤ ∞)
          (hφ₁s w hw) hYi_diff hYr_diff).symm
      have hzero : VectorField.lieBracket ℝ (Y i.castSucc) (Y (Fin.last r)) (φ₁.symm w) = 0 :=
        hY_comm i.castSucc (Fin.last r) (φ₁.symm w) (hφ₁U hy)
      rw [← hbr_const, hpb, VectorField.pullback, hzero, map_zero]
    -- Step 3: Split `E ≃L[ℝ] (Fin r → ℝ) × (ℝ × K)` adapted to `v`.
    obtain ⟨K, L, hL_cast, hL_last⟩ := exists_continuousLinearEquiv_split_last v hv_indep
    let P := (Fin r → ℝ) × (ℝ × K)
    let Q := ℝ × K
    let φ₂ : OpenPartialHomeomorph E P := φ₁.transHomeomorph L.toHomeomorph
    have hx₀₂ : x₀ ∈ φ₂.source := hx₀₁
    have hφ₂_smooth : ∀ y ∈ φ₂.source, ContDiffAt ℝ ∞ φ₂ y :=
      fun y hy ↦ L.contDiff.contDiffAt.comp y (hφ₁ y hy)
    have hφ₂_symm : ∀ p ∈ φ₂.target, ContDiffAt ℝ ∞ φ₂.symm p :=
      fun p hp ↦ (hφ₁s (L.symm p) hp).comp p L.symm.contDiff.contDiffAt
    have hφ₂_cast : ∀ y ∈ φ₂.source, ∀ i : Fin r, fderiv ℝ φ₂ y (Y i.castSucc y) =
        (Pi.single i 1, (0, 0)) := by
      intro y hy i
      have hcomp : fderiv ℝ φ₂ y = (L : E →L[ℝ] P).comp (fderiv ℝ φ₁ y) := by
        have hd : DifferentiableAt ℝ φ₁ y := (hφ₁ y hy).differentiableAt (by simp)
        exact L.hasFDerivAt.comp y hd.hasFDerivAt |>.fderiv
      rw [hcomp, ContinuousLinearMap.comp_apply, hφ₁Y y hy i, ← hZ_const i w₀ hw₀]
      exact hL_cast i
    let W₂ : Set P := φ₂.target
    have hW₂ : IsOpen W₂ := φ₂.open_target
    let W : P → P := fun p ↦ L (Z (Fin.last r) (L.symm p))
    have hW_smooth : ContDiffOn ℝ ∞ W W₂ := by
      intro p hp
      have hZ_at : ContDiffAt ℝ ∞ (Z (Fin.last r)) (L.symm p) :=
        (hZ_smooth (Fin.last r) (L.symm p) hp).contDiffAt (hW₁.mem_nhds hp)
      exact (L.contDiff.contDiffAt.comp p
        (hZ_at.comp p L.symm.contDiff.contDiffAt)).contDiffWithinAt
    have hW_deriv : ∀ p ∈ W₂, ∀ χ' : Fin r → ℝ, fderiv ℝ W p (χ', (0, 0)) = 0 := by
      intro p hp χ'
      have hZ_at : DifferentiableAt ℝ (Z (Fin.last r)) (L.symm p) :=
        ((hZ_smooth (Fin.last r) (L.symm p) hp).contDiffAt (hW₁.mem_nhds hp)).differentiableAt
          (by simp)
      have hd : fderiv ℝ W p =
          (L : E →L[ℝ] P).comp ((fderiv ℝ (Z (Fin.last r)) (L.symm p)).comp
            (L.symm : P →L[ℝ] E)) :=
        (L.hasFDerivAt.comp p (hZ_at.hasFDerivAt.comp p L.symm.hasFDerivAt)).fderiv
      have hvec : (χ', ((0 : ℝ), (0 : K))) =
          ∑ i : Fin r, χ' i • (Pi.single i (1 : ℝ), ((0 : ℝ), (0 : K))) := by
        ext j
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
        · simp [Prod.snd_sum]
      have hLsymm : ∀ i : Fin r,
          (L.symm : P →L[ℝ] E) (Pi.single i (1 : ℝ), ((0 : ℝ), (0 : K))) = v i.castSucc :=
        fun i ↦ L.symm_apply_eq.mpr (hL_cast i).symm
      rw [hvec, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hLsymm i,
        hZ_comm i (L.symm p) hp, map_zero, smul_zero]
    -- Step 4: Shrink `W₂` around `p₀ = φ₂ x₀` to an open product box `B_χ ×ˢ (I_t ×ˢ B_ζ)`.
    let p₀ : P := φ₂ x₀
    have hp₀ : p₀ ∈ W₂ := φ₂.map_source hx₀₂
    let χ₀ : Fin r → ℝ := (φ₂ x₀).1
    let t₀ : ℝ := (φ₂ x₀).2.1
    let ζ₀ : K := (φ₂ x₀).2.2
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.1 hW₂ (χ₀, (t₀, ζ₀)) hp₀
    let B_χ : Set (Fin r → ℝ) := Metric.ball χ₀ δ
    let U_Q : Set Q := Metric.ball t₀ δ ×ˢ Metric.ball ζ₀ δ
    have hBχ_open : IsOpen B_χ := Metric.isOpen_ball
    have hBχ_conv : Convex ℝ B_χ := convex_ball χ₀ δ
    have hχ₀ : χ₀ ∈ B_χ := Metric.mem_ball_self hδ
    have hUQ_open : IsOpen U_Q := Metric.isOpen_ball.prod Metric.isOpen_ball
    have hq₀ : (t₀, ζ₀) ∈ U_Q := ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩
    have hbox_sub : B_χ ×ˢ U_Q ⊆ W₂ := by
      have hball_eq : B_χ ×ˢ U_Q = Metric.ball (χ₀, (t₀, ζ₀)) δ := by
        dsimp only [B_χ, U_Q]
        rw [ball_prod_same, ball_prod_same]
      rwa [hball_eq]
    have hW_indep : ∀ χ ∈ B_χ, ∀ q ∈ U_Q, W (χ, q) = W (χ₀, q) := by
      intro χ hχ q hq
      let g : (Fin r → ℝ) → P := fun χ' ↦ W (χ', q)
      have hg_diff : DifferentiableOn ℝ g B_χ := by
        intro χ' hχ'
        have hW_at : DifferentiableAt ℝ W (χ', q) :=
          ((hW_smooth _ (hbox_sub ⟨hχ', hq⟩)).contDiffAt
            (hW₂.mem_nhds (hbox_sub ⟨hχ', hq⟩))).differentiableAt (by simp)
        have hinl : DifferentiableAt ℝ (fun χ'' : Fin r → ℝ ↦ (χ'', q)) χ' :=
          (differentiableAt_id (𝕜 := ℝ) (E := Fin r → ℝ)).prodMk (differentiableAt_const q)
        exact (hW_at.comp χ' hinl).differentiableWithinAt
      have hg_deriv : ∀ χ' ∈ B_χ, fderivWithin ℝ g B_χ χ' = 0 := by
        intro χ' hχ'
        rw [fderivWithin_of_isOpen hBχ_open hχ']
        apply ContinuousLinearMap.ext
        intro χ''
        have hW_at : DifferentiableAt ℝ W (χ', q) :=
          ((hW_smooth _ (hbox_sub ⟨hχ', hq⟩)).contDiffAt
            (hW₂.mem_nhds (hbox_sub ⟨hχ', hq⟩))).differentiableAt (by simp)
        have hinl : HasFDerivAt (fun x : Fin r → ℝ ↦ ((x, q) : P))
            (ContinuousLinearMap.inl ℝ (Fin r → ℝ) Q) χ' :=
          (hasFDerivAt_id (𝕜 := ℝ) (E := Fin r → ℝ) χ').prodMk (hasFDerivAt_const q χ')
        have hd : HasFDerivAt g
            ((fderiv ℝ W (χ', q)).comp (ContinuousLinearMap.inl ℝ (Fin r → ℝ) Q)) χ' :=
          hW_at.hasFDerivAt.comp (g := W) χ' hinl
        rw [hd.fderiv]
        exact hW_deriv (χ', q) (hbox_sub ⟨hχ', hq⟩) χ''
      exact (hBχ_conv.is_const_of_fderivWithin_eq_zero hg_diff hg_deriv hχ₀ hχ).symm
    -- Step 5: Straighten the transverse component `b : Q → Q` near `(t₀, ζ₀)`.
    let a : Q → (Fin r → ℝ) := fun q ↦ (W (χ₀, q)).1
    let b : Q → Q := fun q ↦ (W (χ₀, q)).2
    have hpair_smooth : ContDiffOn ℝ ∞ (fun q : Q ↦ ((χ₀, q) : P)) U_Q :=
      contDiffOn_const.prodMk contDiffOn_id
    have hab_smooth : ContDiffOn ℝ ∞ (fun q : Q ↦ W (χ₀, q)) U_Q :=
      hW_smooth.comp (g := W) hpair_smooth fun q hq ↦ hbox_sub ⟨hχ₀, hq⟩
    have ha_smooth : ContDiffOn ℝ ∞ a U_Q := hab_smooth.fst
    have hb_smooth : ContDiffOn ℝ ∞ b U_Q := hab_smooth.snd
    have hW_p₀ : W (χ₀, (t₀, ζ₀)) = (0, (1, 0)) := by
      have hp₀_eq : (χ₀, (t₀, ζ₀)) = L w₀ := rfl
      rw [hp₀_eq]
      dsimp only [W]
      rw [L.symm_apply_apply]
      exact hL_last
    have hb_ne : b (t₀, ζ₀) ≠ 0 := by
      have hb0 : b (t₀, ζ₀) = (1, 0) := congrArg Prod.snd hW_p₀
      rw [hb0]
      exact fun h ↦ one_ne_zero (congrArg Prod.fst h)
    obtain ⟨θ, hq₀θ, hθ_smooth, hθ_symm, hθ_deriv⟩ :=
      TauCeti.exists_openPartialHomeomorph_fderiv_eq_const (n := (⊤ : ℕ∞)) (by norm_num) hb_smooth
        (hUQ_open.mem_nhds hq₀) hb_ne
    let θ₁ : OpenPartialHomeomorph Q Q := θ.restrOpen U_Q hUQ_open
    have hq₀θ₁ : (t₀, ζ₀) ∈ θ₁.source := ⟨hq₀θ, hq₀⟩
    obtain ⟨ε, hε, hballQ_sub⟩ :=
      Metric.isOpen_iff.1 θ₁.open_target (θ₁ (t₀, ζ₀)) (θ₁.map_source hq₀θ₁)
    let t₁ : ℝ := (θ₁ (t₀, ζ₀)).1
    let ζ₁ : K := (θ₁ (t₀, ζ₀)).2
    let I_t : Set ℝ := Metric.ball t₁ ε
    let B_ζ : Set K := Metric.ball ζ₁ ε
    have hIt_open : IsOpen I_t := Metric.isOpen_ball
    have hIt_conv : Convex ℝ I_t := convex_ball t₁ ε
    have ht₁ : t₁ ∈ I_t := Metric.mem_ball_self hε
    have hBζ_open : IsOpen B_ζ := Metric.isOpen_ball
    have hboxQ_sub : I_t ×ˢ B_ζ ⊆ θ₁.target := by
      have hball_eq : Metric.ball (θ₁ (t₀, ζ₀)) ε = I_t ×ˢ B_ζ := by
        simpa [t₁, ζ₁] using (ball_prod_same (θ₁ (t₀, ζ₀)).1 (θ₁ (t₀, ζ₀)).2 ε).symm
      rwa [← hball_eq]
    let θ₂ : OpenPartialHomeomorph Q Q :=
      (θ₁.symm.restrOpen (I_t ×ˢ B_ζ) (hIt_open.prod hBζ_open)).symm
    have hθ₂_target : θ₂.target = I_t ×ˢ B_ζ := by
      ext q
      simp [θ₂, hboxQ_sub]
    have hq₀θ₂ : (t₀, ζ₀) ∈ θ₂.source := ⟨hq₀θ₁, ht₁, Metric.mem_ball_self hε⟩
    have hθ₂_sub : θ₂.source ⊆ U_Q := fun q hq ↦ hq.1.2
    have hθ₂_smooth : ∀ q ∈ θ₂.source, ContDiffAt ℝ ∞ θ₂ q := fun q hq ↦
      (hθ_smooth q hq.1.1).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (θ₁.open_source.mem_nhds hq.1) fun _ _ ↦ rfl)
    have hθ₂_symm : ∀ q ∈ θ₂.target, ContDiffAt ℝ ∞ θ₂.symm q := by
      intro q hq
      rw [hθ₂_target] at hq
      have hq₁ : q ∈ θ₁.target := hboxQ_sub hq
      exact (hθ_symm q hq₁.1).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (θ₁.open_target.mem_nhds hq₁) fun _ _ ↦ rfl)
    have hθ₂_deriv : ∀ q ∈ θ₂.source, fderiv ℝ θ₂ q (b q) = (1, 0) := by
      intro q hq
      have hev : (θ₂ : Q → Q) =ᶠ[𝓝 q] θ :=
        Filter.eventuallyEq_of_mem (θ₁.open_source.mem_nhds hq.1) fun _ _ ↦ rfl
      rw [hev.fderiv_eq, hθ_deriv q hq.1.1]
      exact congrArg Prod.snd hW_p₀
    -- Step 6: Compose with `(ofSet B_χ) ×ˢ θ₂` and the triangular shear `shearOph`.
    let φ₃ : OpenPartialHomeomorph E P :=
      φ₂.trans ((OpenPartialHomeomorph.ofSet B_χ hBχ_open).prod θ₂)
    have hx₀₃ : x₀ ∈ φ₃.source := ⟨hx₀₂, hχ₀, hq₀θ₂⟩
    have hφ₃U : φ₃.source ⊆ U₀ := fun y hy ↦ hφ₁U hy.1
    have hφ₃_target : φ₃.target = B_χ ×ˢ (I_t ×ˢ B_ζ) := by
      ext p
      rcases p with ⟨χ, q⟩
      simp only [φ₃, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.prod_target,
        OpenPartialHomeomorph.ofSet_target, mem_inter_iff, mem_preimage, hθ₂_target]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hbox_sub ⟨h.1, hθ₂_sub (θ₂.map_target (hθ₂_target ▸ h.2))⟩⟩⟩
    have hφ₃_smooth : ∀ y ∈ φ₃.source, ContDiffAt ℝ ∞ φ₃ y := by
      intro y hy
      have hev : (φ₃ : E → P) =ᶠ[𝓝 y] fun z ↦ ((φ₂ z).1, θ₂ (φ₂ z).2) :=
        Filter.eventuallyEq_of_mem (φ₂.open_source.mem_nhds hy.1) fun _ _ ↦ rfl
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact (contDiffAt_fst.comp y (hφ₂_smooth y hy.1)).prodMk
        ((hθ₂_smooth (φ₂ y).2 hy.2.2).comp y (contDiffAt_snd.comp y (hφ₂_smooth y hy.1)))
    have hφ₃_symm : ∀ p ∈ φ₃.target, ContDiffAt ℝ ∞ φ₃.symm p := by
      intro p hp
      have hp' := hφ₃_target ▸ hp
      have hev : (φ₃.symm : P → E) =ᶠ[𝓝 p] fun q ↦ φ₂.symm (q.1, θ₂.symm q.2) :=
        Filter.eventuallyEq_of_mem ((hBχ_open.prod (hIt_open.prod hBζ_open)).mem_nhds hp')
          fun _ _ ↦ rfl
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hsymm_in : (p.1, θ₂.symm p.2) ∈ φ₂.target :=
        hbox_sub ⟨hp'.1, hθ₂_sub (θ₂.map_target (hθ₂_target ▸ hp'.2))⟩
      exact (hφ₂_symm _ hsymm_in).comp p
        (contDiffAt_fst.prodMk ((hθ₂_symm p.2 (hθ₂_target ▸ hp'.2)).comp p contDiffAt_snd))
    let aTilde : Q → (Fin r → ℝ) := fun q ↦ a (θ₂.symm q)
    have haTilde_smooth : ContDiffOn ℝ ∞ aTilde (I_t ×ˢ B_ζ) := by
      intro q hq
      have hq' : q ∈ θ₂.target := hθ₂_target ▸ hq
      have ha_at : ContDiffAt ℝ ∞ a (θ₂.symm q) :=
        (ha_smooth _ (hθ₂_sub (θ₂.map_target hq'))).contDiffAt
          (hUQ_open.mem_nhds (hθ₂_sub (θ₂.map_target hq')))
      exact (ha_at.comp q (hθ₂_symm q hq')).contDiffWithinAt
    obtain ⟨shearOph, hShear_src, hShear_tgt, hShear_smooth, hShear_symm, hShear_cast,
        hShear_last⟩ :=
      exists_triangularShear_openPartialHomeomorph hIt_open hIt_conv ht₁ hBζ_open haTilde_smooth
    let φ₄ : OpenPartialHomeomorph E P := φ₃.trans shearOph
    have hφ₄_src : φ₄.source = φ₃.source := by
      ext y
      simp only [φ₄, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, hShear_src]
      refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, trivial, ?_⟩⟩
      have hmem := hφ₃_target ▸ φ₃.map_source hy
      exact hmem.2
    have hx₀₄ : x₀ ∈ φ₄.source := hφ₄_src ▸ hx₀₃
    have hφ₄U : φ₄.source ⊆ U₀ := hφ₄_src ▸ hφ₃U
    have hφ₄_smooth : ∀ y ∈ φ₄.source, ContDiffAt ℝ ∞ φ₄ y := by
      intro y hy
      have hy₃ : y ∈ φ₃.source := hφ₄_src ▸ hy
      have hyShear : φ₃ y ∈ shearOph.source := by
        rw [hShear_src]
        exact ⟨trivial, (hφ₃_target ▸ φ₃.map_source hy₃).2⟩
      have hev : (φ₄ : E → P) =ᶠ[𝓝 y] shearOph ∘ φ₃ :=
        Filter.eventuallyEq_of_mem (φ₃.open_source.mem_nhds hy₃) fun _ _ ↦ rfl
      exact ((hShear_smooth (φ₃ y) hyShear).comp y (hφ₃_smooth y hy₃)).congr_of_eventuallyEq hev
    have hφ₄_symm : ∀ p ∈ φ₄.target, ContDiffAt ℝ ∞ φ₄.symm p := by
      intro p hp
      have hev : (φ₄.symm : P → E) =ᶠ[𝓝 p] φ₃.symm ∘ shearOph.symm :=
        Filter.eventuallyEq_of_mem (shearOph.open_target.mem_nhds hp.1) fun _ _ ↦ rfl
      exact ((hφ₃_symm (shearOph.symm p) hp.2).comp p
        (hShear_symm p hp.1)).congr_of_eventuallyEq hev
    have hφ₄_cast : ∀ y ∈ φ₄.source, ∀ i : Fin r, fderiv ℝ φ₄ y (Y i.castSucc y) =
        (Pi.single i 1, (0, 0)) := by
      intro y hy i
      have hy₃ : y ∈ φ₃.source := hφ₄_src ▸ hy
      have hd_prod : DifferentiableAt ℝ
          ((OpenPartialHomeomorph.ofSet B_χ hBχ_open).prod θ₂) (φ₂ y) := by
        have hθ_at : DifferentiableAt ℝ θ₂ (φ₂ y).2 :=
          (hθ₂_smooth (φ₂ y).2 hy₃.2.2).differentiableAt (by simp)
        exact (differentiableAt_fst.prodMk (hθ_at.comp (φ₂ y) differentiableAt_snd))
      have hd_φ₂ : DifferentiableAt ℝ φ₂ y := (hφ₂_smooth y hy₃.1).differentiableAt (by simp)
      have hd_φ₃ : DifferentiableAt ℝ φ₃ y := (hφ₃_smooth y hy₃).differentiableAt (by simp)
      have hd_Shear : DifferentiableAt ℝ shearOph (φ₃ y) :=
        (hShear_smooth (φ₃ y)
          (hShear_src ▸ ⟨trivial, (hφ₃_target ▸ φ₃.map_source hy₃).2⟩)).differentiableAt
          (by simp)
      rw [fderiv_openPartialHomeomorph_trans φ₃ shearOph hy hd_φ₃ hd_Shear,
        ContinuousLinearMap.comp_apply,
        fderiv_openPartialHomeomorph_trans φ₂ ((OpenPartialHomeomorph.ofSet B_χ hBχ_open).prod θ₂)
          hy₃ hd_φ₂ hd_prod, ContinuousLinearMap.comp_apply, hφ₂_cast y hy₃.1 i]
      have hprod_apply : fderiv ℝ ((OpenPartialHomeomorph.ofSet B_χ hBχ_open).prod θ₂) (φ₂ y)
          (Pi.single i 1, (0, 0)) = (Pi.single i 1, (0, 0)) := by
        have hθ_at : DifferentiableAt ℝ θ₂ (φ₂ y).2 :=
          (hθ₂_smooth (φ₂ y).2 hy₃.2.2).differentiableAt (by simp)
        have hd1 : HasFDerivAt
            ((OpenPartialHomeomorph.ofSet B_χ hBχ_open).prod θ₂ : P → P)
            ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) Q).prod
              ((fderiv ℝ θ₂ (φ₂ y).2).comp (ContinuousLinearMap.snd ℝ (Fin r → ℝ) Q))) (φ₂ y) :=
          (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin r → ℝ) (F := Q) (p := φ₂ y)).prodMk
            (hθ_at.hasFDerivAt.comp (φ₂ y)
              (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin r → ℝ) (F := Q) (p := φ₂ y)))
        rw [hd1.fderiv]
        simp [← Prod.zero_eq_mk]
      rw [hprod_apply]
      exact hShear_cast (φ₃ y)
        (hShear_src ▸ ⟨trivial, (hφ₃_target ▸ φ₃.map_source hy₃).2⟩) (Pi.single i 1)
    have hφ₄_last : ∀ y ∈ φ₄.source, fderiv ℝ φ₄ y (Y (Fin.last r) y) = (0, (1, 0)) := by
      intro y hy
      have hy₃ : y ∈ φ₃.source := hφ₄_src ▸ hy
      have hd_prod : DifferentiableAt ℝ
          ((OpenPartialHomeomorph.ofSet B_χ hBχ_open).prod θ₂) (φ₂ y) := by
        have hθ_at : DifferentiableAt ℝ θ₂ (φ₂ y).2 :=
          (hθ₂_smooth (φ₂ y).2 hy₃.2.2).differentiableAt (by simp)
        exact (differentiableAt_fst.prodMk (hθ_at.comp (φ₂ y) differentiableAt_snd))
      have hd_φ₂ : DifferentiableAt ℝ φ₂ y := (hφ₂_smooth y hy₃.1).differentiableAt (by simp)
      have hd_φ₃ : DifferentiableAt ℝ φ₃ y := (hφ₃_smooth y hy₃).differentiableAt (by simp)
      have hd_Shear : DifferentiableAt ℝ shearOph (φ₃ y) :=
        (hShear_smooth (φ₃ y)
          (hShear_src ▸ ⟨trivial, (hφ₃_target ▸ φ₃.map_source hy₃).2⟩)).differentiableAt
          (by simp)
      have hφ₂_yr : fderiv ℝ φ₂ y (Y (Fin.last r) y) = W (φ₂ y) := by
        have hd1 : DifferentiableAt ℝ φ₁ y := (hφ₁ y hy₃.1).differentiableAt (by simp)
        have hcomp : fderiv ℝ φ₂ y = (L : E →L[ℝ] P).comp (fderiv ℝ φ₁ y) :=
          (L.hasFDerivAt.comp y hd1.hasFDerivAt).fderiv
        rw [hcomp, ContinuousLinearMap.comp_apply]
        simp [W, Z, φ₂, φ₁.left_inv hy₃.1]
      have hW_eq : W (φ₂ y) = (a (φ₂ y).2, b (φ₂ y).2) := by
        have hmem2 : φ₂ y ∈ B_χ ×ˢ U_Q := ⟨hy₃.2.1, hθ₂_sub hy₃.2.2⟩
        have hind : W (φ₂ y) = W (χ₀, (φ₂ y).2) :=
          hW_indep (φ₂ y).1 hmem2.1 (φ₂ y).2 hmem2.2
        exact Prod.ext (congrArg Prod.fst hind) (congrArg Prod.snd hind)
      have hprod_apply : fderiv ℝ ((OpenPartialHomeomorph.ofSet B_χ hBχ_open).prod θ₂) (φ₂ y)
          (a (φ₂ y).2, b (φ₂ y).2) = (aTilde (φ₃ y).2, (1, 0)) := by
        have hθ_at : DifferentiableAt ℝ θ₂ (φ₂ y).2 :=
          (hθ₂_smooth (φ₂ y).2 hy₃.2.2).differentiableAt (by simp)
        have hd1 : HasFDerivAt
            ((OpenPartialHomeomorph.ofSet B_χ hBχ_open).prod θ₂ : P → P)
            ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) Q).prod
              ((fderiv ℝ θ₂ (φ₂ y).2).comp (ContinuousLinearMap.snd ℝ (Fin r → ℝ) Q))) (φ₂ y) :=
          (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin r → ℝ) (F := Q) (p := φ₂ y)).prodMk
            (hθ_at.hasFDerivAt.comp (φ₂ y)
              (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin r → ℝ) (F := Q) (p := φ₂ y)))
        rw [hd1.fderiv]
        have hφ₃_snd : (φ₃ y).2 = θ₂ (φ₂ y).2 := rfl
        have hmem : (φ₂ y).2 ∈ θ₂.source := hy₃.2.2
        have ha_eq : a (φ₂ y).2 = aTilde (φ₃ y).2 := by
          dsimp only [aTilde]
          rw [hφ₃_snd, θ₂.left_inv hmem]
        simp [ha_eq, hθ₂_deriv (φ₂ y).2 hy₃.2.2]
      rw [fderiv_openPartialHomeomorph_trans φ₃ shearOph hy hd_φ₃ hd_Shear,
        ContinuousLinearMap.comp_apply,
        fderiv_openPartialHomeomorph_trans φ₂ ((OpenPartialHomeomorph.ofSet B_χ hBχ_open).prod θ₂)
          hy₃ hd_φ₂ hd_prod, ContinuousLinearMap.comp_apply, hφ₂_yr, hW_eq, hprod_apply]
      exact hShear_last (φ₃ y) (hShear_src ▸ ⟨trivial, (hφ₃_target ▸ φ₃.map_source hy₃).2⟩)
    -- Step 7: Transport back to `E` via `L.symm` and align `v` with `fun i ↦ Y i x₀`.
    obtain ⟨M, hM⟩ := exists_continuousLinearEquiv_eq_of_linearIndependent v
      (fun i ↦ Y i x₀) hv_indep hY_indep
    let N : P ≃L[ℝ] E := L.symm.trans M
    let φ : OpenPartialHomeomorph E E := φ₄.transHomeomorph N.toHomeomorph
    refine ⟨φ, hx₀₄, hφ₄U, fun y hy ↦ N.contDiff.contDiffAt.comp y (hφ₄_smooth y hy),
      fun z hz ↦ (hφ₄_symm (N.symm z) hz).comp z N.symm.contDiff.contDiffAt, fun y hy i ↦ ?_⟩
    have hcomp : fderiv ℝ φ y = (N : P →L[ℝ] E).comp (fderiv ℝ φ₄ y) := by
      have hd : DifferentiableAt ℝ φ₄ y := (hφ₄_smooth y hy).differentiableAt (by simp)
      exact (N.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply]
    induction i using Fin.lastCases with
    | last =>
      rw [hφ₄_last y hy]
      have hL0 : L.symm (0, (1, 0)) = v (Fin.last r) := L.symm_apply_eq.mpr hL_last.symm
      simp [N, hL0, hM (Fin.last r)]
    | cast j =>
      rw [hφ₄_cast y hy j]
      have hLj : L.symm (Pi.single j 1, (0, 0)) = v j.castSucc :=
        L.symm_apply_eq.mpr (hL_cast j).symm
      simp [N, hLj, hM j.castSucc]

/-- **Simultaneous straightening theorem** on a finite-dimensional real normed space `E`. Let
`Y 0, ..., Y (r - 1)` be `C^∞` vector fields on an open set `U₀ ⊆ E` containing `x₀`, such that
`Y 0 x₀, ..., Y (r - 1) x₀` are linearly independent over `ℝ` and `[Y i, Y j] = 0` on `U₀` for all
`i, j : Fin r`. Then there exists an `OpenPartialHomeomorph E E` around `x₀`, `C^∞` on its source
with `C^∞` inverse on its target, whose derivative sends `Y i y` to `Y i x₀` for every
`y ∈ φ.source` and `i : Fin r`. -/
theorem exists_openPartialHomeomorph_fderiv_eq_const_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ} {Y : Fin r → E → E} {U₀ : Set E} {x₀ : E}
    (hU₀ : IsOpen U₀) (hx₀ : x₀ ∈ U₀) (hY_smooth : ∀ i, ContDiffOn ℝ ∞ (Y i) U₀)
    (hY_indep : LinearIndependent ℝ (fun i ↦ Y i x₀))
    (hY_comm : ∀ i j, ∀ x ∈ U₀, VectorField.lieBracket ℝ (Y i) (Y j) x = 0) :
    ∃ φ : OpenPartialHomeomorph E E, x₀ ∈ φ.source ∧ (∀ y ∈ φ.source, ContDiffAt ℝ ∞ φ y) ∧
      (∀ z ∈ φ.target, ContDiffAt ℝ ∞ φ.symm z) ∧
      ∀ y ∈ φ.source, ∀ i : Fin r, fderiv ℝ φ y (Y i y) = Y i x₀ := by
  obtain ⟨φ, hx₀φ, _, hφ, hφs, hφY⟩ :=
    exists_openPartialHomeomorph_fderiv_eq_const_family_aux r hU₀ hx₀ hY_smooth hY_indep hY_comm
  exact ⟨φ, hx₀φ, hφ, hφs, hφY⟩

/-- **Simultaneous straightening in a sup-norm coordinate box** on a finite-dimensional real normed
space `E`. Under the hypotheses of `exists_openPartialHomeomorph_fderiv_eq_const_family`, there
exist `ε > 0` and a `C^∞` local diffeomorphism `φ` from an open neighborhood `φ.source ⊆ U₀` of
`x₀` onto `Metric.ball 0 ε` in `(Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ)` such that
`φ x₀ = 0` and `fderiv ℝ φ y (Y i y) = (Pi.single i 1, 0)` for all `y ∈ φ.source` and
`i : Fin r`. -/
theorem exists_openPartialHomeomorph_fderiv_eq_basis_box
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ} {Y : Fin r → E → E} {U₀ : Set E} {x₀ : E}
    (hU₀ : IsOpen U₀) (hx₀ : x₀ ∈ U₀) (hY_smooth : ∀ i, ContDiffOn ℝ ∞ (Y i) U₀)
    (hY_indep : LinearIndependent ℝ (fun i ↦ Y i x₀))
    (hY_comm : ∀ i j, ∀ x ∈ U₀, VectorField.lieBracket ℝ (Y i) (Y j) x = 0) :
    ∃ (ε : ℝ)
      (φ : OpenPartialHomeomorph E ((Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ))),
      0 < ε ∧ x₀ ∈ φ.source ∧ φ x₀ = 0 ∧ φ.source ⊆ U₀ ∧ φ.target = Metric.ball 0 ε ∧
        (∀ y ∈ φ.source, ContDiffAt ℝ ∞ φ y) ∧ (∀ z ∈ φ.target, ContDiffAt ℝ ∞ φ.symm z) ∧
        ∀ y ∈ φ.source, ∀ i : Fin r, fderiv ℝ φ y (Y i y) = (Pi.single i 1, 0) := by
  obtain ⟨φ₁, hx₀₁, hφ₁U, hφ₁, hφ₁s, hφ₁Y⟩ :=
    exists_openPartialHomeomorph_fderiv_eq_const_family_aux r hU₀ hx₀ hY_smooth hY_indep hY_comm
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_basis_prod (fun i ↦ Y i x₀) hY_indep
  let P := (Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ)
  let Ψ : E ≃ₜ P := L.toHomeomorph.trans (Homeomorph.addRight (-L (φ₁ x₀)))
  let φ₂ : OpenPartialHomeomorph E P := φ₁.transHomeomorph Ψ
  have hx₀₂ : x₀ ∈ φ₂.source := hx₀₁
  have hφ₂_zero : φ₂ x₀ = 0 := by simp [φ₂, Ψ]
  obtain ⟨ε, hε, hball_sub⟩ :=
    Metric.isOpen_iff.1 φ₂.open_target 0 (hφ₂_zero ▸ φ₂.map_source hx₀₂)
  let φ : OpenPartialHomeomorph E P :=
    (φ₂.symm.restrOpen (Metric.ball 0 ε) Metric.isOpen_ball).symm
  have hφ_target : φ.target = Metric.ball 0 ε := by
    ext z
    simp [φ, hball_sub]
  have hx₀φ : x₀ ∈ φ.source := ⟨hx₀₂, hφ₂_zero ▸ Metric.mem_ball_self hε⟩
  have hφ_zero : φ x₀ = 0 := hφ₂_zero
  have hφU : φ.source ⊆ U₀ := fun y hy ↦ hφ₁U hy.1
  refine ⟨ε, φ, hε, hx₀φ, hφ_zero, hφU, hφ_target, fun y hy ↦ ?_, fun z hz ↦ ?_, fun y hy i ↦ ?_⟩
  · have hΨ_smooth : ContDiffAt ℝ ∞ Ψ (φ₁ y) :=
      (contDiffAt_id.add contDiffAt_const).comp (φ₁ y) L.contDiff.contDiffAt
    have hev : (φ : E → P) =ᶠ[𝓝 y] Ψ ∘ φ₁ :=
      Filter.eventuallyEq_of_mem (φ₁.open_source.mem_nhds hy.1) fun _ _ ↦ rfl
    exact (hΨ_smooth.comp y (hφ₁ y hy.1)).congr_of_eventuallyEq hev
  · rw [hφ_target] at hz
    have hz₂ : z ∈ φ₂.target := hball_sub hz
    have hΨs_smooth : ContDiffAt ℝ ∞ Ψ.symm z :=
      L.symm.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)
    have hev : (φ.symm : P → E) =ᶠ[𝓝 z] φ₁.symm ∘ Ψ.symm :=
      Filter.eventuallyEq_of_mem (φ₂.open_target.mem_nhds hz₂) fun _ _ ↦ rfl
    exact ((hφ₁s (Ψ.symm z) hz₂).comp z hΨs_smooth).congr_of_eventuallyEq hev
  · have hd_φ₁ : DifferentiableAt ℝ φ₁ y := (hφ₁ y hy.1).differentiableAt (by simp)
    have hΨ_deriv : HasFDerivAt Ψ (L : E →L[ℝ] P) (φ₁ y) := by
      have hadd : HasFDerivAt (fun x : P ↦ x + -L (φ₁ x₀))
          (ContinuousLinearMap.id ℝ P) (L (φ₁ y)) :=
        (hasFDerivAt_id (L (φ₁ y))).add_const (-L (φ₁ x₀))
      exact hadd.comp (φ₁ y) L.hasFDerivAt
    have hev : (φ : E → P) =ᶠ[𝓝 y] Ψ ∘ φ₁ :=
      Filter.eventuallyEq_of_mem (φ₁.open_source.mem_nhds hy.1) fun _ _ ↦ rfl
    rw [hev.fderiv_eq, (hΨ_deriv.comp y hd_φ₁.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
      hφ₁Y y hy.1 i]
    exact hL i

end NormedSpaceStraightening

/-! ### Simultaneous straightening on smooth boundaryless manifolds -/

section ManifoldStraightening

/-- Pull back a smooth commuting linearly independent family of vector fields on an open set `U`
of a smooth boundaryless manifold `M` along `(extChartAt I x₀).symm` to an open subset of `E`. -/
private lemma pullback_family_to_extChartAt
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {r : ℕ} (Y : Fin r → (y : M) → TangentSpace I y) {U : Set M}
    (hU : IsOpen U) {x₀ : M} (hx₀ : x₀ ∈ U)
    (hY_smooth : ∀ i, ContMDiffOn I I.tangent ∞ (fun y ↦ (⟨y, Y i y⟩ : TangentBundle I M)) U)
    (hY_indep : LinearIndependent ℝ (fun i ↦ Y i x₀))
    (hY_comm : ∀ i j, ∀ x ∈ U, VectorField.mlieBracket I (Y i) (Y j) x = 0) :
    let e₀ := extChartAt I x₀
    let w : Fin r → E → E := fun i z ↦ mpullback 𝓘(ℝ, E) I e₀.symm (Y i) z
    let S : Set E := e₀.target ∩ e₀.symm ⁻¹' U
    IsOpen S ∧ e₀ x₀ ∈ S ∧ (∀ i, ContDiffOn ℝ ∞ (w i) S) ∧
      (∀ i (y : M), y ∈ e₀.source → w i (e₀ y) = mfderiv I 𝓘(ℝ, E) e₀ y (Y i y)) ∧
      LinearIndependent ℝ (fun i ↦ w i (e₀ x₀)) ∧
      ∀ i j, ∀ z ∈ S, VectorField.lieBracket ℝ (w i) (w j) z = 0 := by
  intro e₀ w S
  have hSo : IsOpen S :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hU
  have hxS : e₀ x₀ ∈ S := by
    refine ⟨mem_extChartAt_target x₀, ?_⟩
    rw [mem_preimage, extChartAt_to_inv]
    exact hx₀
  have hwS : ∀ i, ContDiffOn ℝ ∞ (w i) S := fun i ↦ by
    simpa only [S, e₀, (isOpen_extChartAt_target x₀).interior_eq] using
      (hY_smooth i).contDiffOn_mpullback_extChartAt_symm (x := x₀) (n := ∞) (by simp)
  have hwe : ∀ i (y : M), y ∈ e₀.source → w i (e₀ y) = mfderiv I 𝓘(ℝ, E) e₀ y (Y i y) :=
    fun i y hy ↦ mpullback_extChartAt_symm_apply_eq_mfderiv (Y i) hy
      (by rw [I.range_eq_univ]; exact Filter.univ_mem)
  have hwx_indep : LinearIndependent ℝ (fun i ↦ w i (e₀ x₀)) := by
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x₀)
    have hw_eq : (fun i ↦ w i (e₀ x₀)) = fun i ↦ L (Y i x₀) := by
      ext i
      rw [hwe i x₀ (mem_extChartAt_source x₀), ← hL]
      rfl
    rw [hw_eq]
    exact (LinearMap.linearIndependent_iff L.toLinearMap
      (LinearEquiv.ker L.toLinearEquiv)).2 hY_indep
  have hw_comm : ∀ i j, ∀ z ∈ S, VectorField.lieBracket ℝ (w i) (w j) z = 0 := by
    intro i j z hz
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by norm_num)
    have he₀_symm : ContMDiffAt 𝓘(ℝ, E) I ∞ e₀.symm z :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz.1)
    have hYi : MDiffAt (T% (Y i)) (e₀.symm z) :=
      ((hY_smooth i _ hz.2).contMDiffAt (hU.mem_nhds hz.2)).mdifferentiableAt (by simp)
    have hYj : MDiffAt (T% (Y j)) (e₀.symm z) :=
      ((hY_smooth j _ hz.2).contMDiffAt (hU.mem_nhds hz.2)).mdifferentiableAt (by simp)
    have hzero : VectorField.mlieBracket I (Y i) (Y j) (e₀.symm z) = 0 :=
      hY_comm i j (e₀.symm z) hz.2
    rw [← mlieBracket_eq_lieBracket, ← mpullback_mlieBracket hYi hYj he₀_symm (n := ∞) (by simp)]
    simp only [mpullback_apply, hzero, map_zero]
    rfl
  exact ⟨hSo, hxS, hwS, hwe, hwx_indep, hw_comm⟩

/-- **Simultaneous straightening theorem** on a smooth boundaryless manifold `M`. Let
`Y 0, ..., Y (r - 1)` be smooth vector fields on an open set `U ⊆ M` containing `x₀`, linearly
independent at `x₀`, and pairwise commuting on `U`. Then there exist a chart `e` of
`IsManifold.maximalAtlas I ∞ M` with `x₀ ∈ e.source` and linearly independent vectors
`u : Fin r → E` such that `mfderiv I 𝓘(ℝ, E) (I ∘ e) y (Y i y) = u i` for all `y ∈ e.source` and
`i : Fin r`. -/
theorem exists_chart_mfderiv_eq_const_family
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {r : ℕ} {Y : Fin r → (y : M) → TangentSpace I y} {U : Set M} {x₀ : M}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hY_smooth : ∀ i, ContMDiffOn I I.tangent ∞ (fun y ↦ (⟨y, Y i y⟩ : TangentBundle I M)) U)
    (hY_indep : LinearIndependent ℝ (fun i ↦ Y i x₀))
    (hY_comm : ∀ i j, ∀ x ∈ U, VectorField.mlieBracket I (Y i) (Y j) x = 0) :
    ∃ (e : OpenPartialHomeomorph M H) (u : Fin r → E),
      e ∈ IsManifold.maximalAtlas I ∞ M ∧ x₀ ∈ e.source ∧ LinearIndependent ℝ u ∧
        ∀ y ∈ e.source, ∀ i : Fin r, mfderiv I 𝓘(ℝ, E) (I ∘ e) y (Y i y) = u i := by
  let e₀ := extChartAt I x₀
  let w : Fin r → E → E := fun i z ↦ mpullback 𝓘(ℝ, E) I e₀.symm (Y i) z
  let S : Set E := e₀.target ∩ e₀.symm ⁻¹' U
  obtain ⟨hSo, hxS, hwS, hwe, hwx_indep, hw_comm⟩ :=
    pullback_family_to_extChartAt Y hU hx₀ hY_smooth hY_indep hY_comm
  obtain ⟨φ, hxφ, hφ, hφs, hφw⟩ :=
    exists_openPartialHomeomorph_fderiv_eq_const_family hSo hxS hwS hwx_indep hw_comm
  have hφA : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E := by
    have h := TauCeti.trans_mem_maximalAtlas_of_contDiffAt
      ((contDiffGroupoid ∞ 𝓘(ℝ, E)).id_mem_maximalAtlas) hφ hφs
    rwa [OpenPartialHomeomorph.refl_trans] at h
  let e : OpenPartialHomeomorph M H :=
    (((chartAt H x₀).transHomeomorph I.toHomeomorph).trans φ).transHomeomorph
      I.toHomeomorph.symm
  have hes : ∀ y : M, y ∈ e.source ↔ y ∈ e₀.source ∧ e₀ y ∈ φ.source := by
    intro y
    rw [TauCeti.conj_chartAt_source, mem_inter_iff, mem_preimage]
  have heq : I ∘ e = φ ∘ e₀ := TauCeti.comp_conj_chartAt x₀ φ
  refine ⟨e, fun i ↦ w i (e₀ x₀), TauCeti.conj_chartAt_mem_maximalAtlas x₀ hφA,
    (hes x₀).2 ⟨mem_extChartAt_source x₀, hxφ⟩, hwx_indep, fun y hy i ↦ ?_⟩
  obtain ⟨hy₀, hyφ⟩ := (hes y).1 hy
  have hφd : DifferentiableAt ℝ φ (e₀ y) := (hφ _ hyφ).differentiableAt (by simp)
  have hd : mfderiv I 𝓘(ℝ, E) (I ∘ e) y = (fderiv ℝ φ (e₀ y)).comp (mfderiv I 𝓘(ℝ, E) e₀ y) := by
    rw [heq, mfderiv_comp y hφd.mdifferentiableAt
      (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := I)])), mfderiv_eq_fderiv]
    rfl
  rw [hd]
  exact (congrArg (fderiv ℝ φ (e₀ y)) (hwe i y hy₀).symm).trans (hφw _ hyφ i)

/-- **Simultaneous straightening in a sup-norm coordinate box on a smooth boundaryless manifold**.
Under the hypotheses of `exists_chart_mfderiv_eq_const_family`, there exist `ε > 0` and an
`OpenPartialHomeomorph M ((Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ))` with `x₀ ∈ ψ.source`,
`ψ x₀ = 0`, `ψ.source ⊆ U`, `ψ.target = Metric.ball 0 ε`, `C^∞` on `ψ.source` with `C^∞` inverse
on `ψ.target`, sending `Y i y` to `(Pi.single i 1, 0)` for all `y ∈ ψ.source` and `i : Fin r`. -/
theorem exists_openPartialHomeomorph_manifold_basis_box
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {r : ℕ} {Y : Fin r → (y : M) → TangentSpace I y} {U : Set M} {x₀ : M}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hY_smooth : ∀ i, ContMDiffOn I I.tangent ∞ (fun y ↦ (⟨y, Y i y⟩ : TangentBundle I M)) U)
    (hY_indep : LinearIndependent ℝ (fun i ↦ Y i x₀))
    (hY_comm : ∀ i j, ∀ x ∈ U, VectorField.mlieBracket I (Y i) (Y j) x = 0) :
    ∃ (ε : ℝ)
      (ψ : OpenPartialHomeomorph M ((Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ))),
      0 < ε ∧ x₀ ∈ ψ.source ∧ ψ x₀ = 0 ∧ ψ.source ⊆ U ∧ ψ.target = Metric.ball 0 ε ∧
        ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ)) ∞ ψ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ)) I ∞ ψ.symm
          ψ.target ∧
        ∀ y ∈ ψ.source, ∀ i : Fin r,
          mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ)) ψ y (Y i y) =
            (Pi.single i 1, 0) := by
  let e₀ := extChartAt I x₀
  let w : Fin r → E → E := fun i z ↦ mpullback 𝓘(ℝ, E) I e₀.symm (Y i) z
  let S : Set E := e₀.target ∩ e₀.symm ⁻¹' U
  obtain ⟨hSo, hxS, hwS, hwe, hwx_indep, hw_comm⟩ :=
    pullback_family_to_extChartAt Y hU hx₀ hY_smooth hY_indep hY_comm
  obtain ⟨ε, φ, hε, hxφ, hφ0, hφS, hφ_tgt, hφ, hφs, hφw⟩ :=
    exists_openPartialHomeomorph_fderiv_eq_basis_box hSo hxS hwS hwx_indep hw_comm
  let P := (Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ)
  let e₀_oph : OpenPartialHomeomorph M E := (chartAt H x₀).transHomeomorph I.toHomeomorph
  have he₀_src : e₀_oph.source = e₀.source := (extChartAt_source I x₀).symm
  have he₀_tgt : e₀_oph.target = e₀.target := by
    ext z
    rw [OpenPartialHomeomorph.transHomeomorph_target, extChartAt_target,
      ModelWithCorners.range_eq_univ, inter_univ]
    rfl
  let ψ : OpenPartialHomeomorph M P := e₀_oph.trans φ
  have hx₀ψ : x₀ ∈ ψ.source := ⟨mem_chart_source H x₀, hxφ⟩
  have hψ0 : ψ x₀ = 0 := hφ0
  have hψU : ψ.source ⊆ U := by
    intro y hy
    have hy₀ : y ∈ e₀.source := he₀_src ▸ hy.1
    have hyS : e₀ y ∈ S := hφS hy.2
    have hinv : e₀.symm (e₀ y) ∈ U := hyS.2
    rwa [e₀.left_inv hy₀] at hinv
  have hψ_tgt : ψ.target = Metric.ball 0 ε := by
    rw [← hφ_tgt]
    ext z
    simp only [ψ, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage, he₀_tgt]
    exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, (hφS (φ.map_target hz)).1⟩⟩
  have hψ_smooth : ContMDiffOn I 𝓘(ℝ, P) ∞ ψ ψ.source := by
    intro y hy
    have hy₀ : y ∈ e₀.source := he₀_src ▸ hy.1
    have hφ_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, P) ∞ φ (e₀ y) :=
      contMDiffAt_iff_contDiffAt.2 (hφ (e₀ y) hy.2)
    have he₀_at : ContMDiffAt I 𝓘(ℝ, E) ∞ e₀ y :=
      contMDiffAt_extChartAt' (I := I) (x := x₀) (by rwa [← extChartAt_source I x₀])
    have hev : (ψ : M → P) =ᶠ[𝓝 y] φ ∘ e₀ :=
      Filter.eventuallyEq_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hy₀) fun _ _ ↦ rfl
    exact ((hφ_at.comp y he₀_at).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hψ_symm : ContMDiffOn 𝓘(ℝ, P) I ∞ ψ.symm ψ.target := by
    intro z hz
    have hzφ : z ∈ φ.target := hφ_tgt ▸ (hψ_tgt ▸ hz)
    have hφs_at : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ φ.symm z :=
      contMDiffAt_iff_contDiffAt.2 (hφs z hzφ)
    have he₀s_at : ContMDiffAt 𝓘(ℝ, E) I ∞ e₀.symm (φ.symm z) :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hφS (φ.map_target hzφ)).1)
    have hev : (ψ.symm : P → M) =ᶠ[𝓝 z] e₀.symm ∘ φ.symm :=
      Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds hzφ) fun _ _ ↦ rfl
    exact ((he₀s_at.comp z hφs_at).congr_of_eventuallyEq hev).contMDiffWithinAt
  refine ⟨ε, ψ, hε, hx₀ψ, hψ0, hψU, hψ_tgt, hψ_smooth, hψ_symm, fun y hy i ↦ ?_⟩
  have hy₀ : y ∈ e₀.source := he₀_src ▸ hy.1
  have hφd : DifferentiableAt ℝ φ (e₀ y) := (hφ (e₀ y) hy.2).differentiableAt (by simp)
  have hev : (ψ : M → P) =ᶠ[𝓝 y] φ ∘ e₀ :=
    Filter.eventuallyEq_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hy₀) fun _ _ ↦ rfl
  have hd : mfderiv I 𝓘(ℝ, P) ψ y = (fderiv ℝ φ (e₀ y)).comp (mfderiv I 𝓘(ℝ, E) e₀ y) := by
    rw [hev.mfderiv_eq, mfderiv_comp y hφd.mdifferentiableAt
      (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := I)])), mfderiv_eq_fderiv]
    rfl
  rw [hd]
  exact (congrArg (fderiv ℝ φ (e₀ y)) (hwe i y hy₀).symm).trans (hφw (e₀ y) hy.2 i)

end ManifoldStraightening

end VectorField

end
