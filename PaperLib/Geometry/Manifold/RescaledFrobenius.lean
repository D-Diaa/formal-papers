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
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.Geometry.Manifold.CharacteristicTransport
import PaperLib.Geometry.Manifold.CommutingStraightening
import PaperLib.Geometry.Manifold.TriangularShear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Local Rescaled Frobenius Theorem and Global Punctured-Plane Counterexample

This module establishes the local modified Frobenius theorem by positive smooth rescaling on
finite-dimensional real normed spaces and smooth boundaryless manifolds, together with a global
counterexample on the punctured plane `ℝ × ℝ \ {0}` demonstrating that local rescaled
commutativity cannot in general be globalized around closed orbits.

1. `VectorField.exists_pos_smul_lieBracket_eq_zero`: given `r` smooth vector fields `X 0, ...,
   X (r - 1)` on an open neighborhood `U₀` of `x₀` in a finite-dimensional real normed space `E`
   that are linearly independent at `x₀` and satisfy the smooth involutivity condition
   `[X i, X j] = a_{ij} • X i + b_{ij} • X j` on `U₀`, there exist an open neighborhood
   `V ⊆ U₀` of `x₀` and strictly positive `C^∞` functions `f i : E → ℝ` on `V` such that the
   rescaled fields `y ↦ f i y • X i y` pairwise commute on `V`.
2. `VectorField.exists_pos_smul_mlieBracket_eq_zero`: smooth boundaryless manifold counterpart.
3. `VectorField.puncturedPlaneField₁`, `VectorField.puncturedPlaneField₂`,
   `VectorField.puncturedPlane_lieBracket_eq`,
   `VectorField.puncturedPlane_not_exists_global_rescaled_commuting`: explicit smooth polynomial
   pair on `ℝ × ℝ` that is linearly independent and smoothly involutive everywhere on
   `{p : ℝ × ℝ | p ≠ 0}`, yet admits no global nowhere-vanishing differentiable rescaling into
   commuting fields due to the nontrivial holonomy factor `exp (4 * π)` around the unit circle.

## Main declarations

* `VectorField.exists_pos_smul_lieBracket_eq_zero`
* `VectorField.exists_pos_smul_mlieBracket_eq_zero`
* `VectorField.puncturedPlaneField₁`, `VectorField.puncturedPlaneField₂`
* `VectorField.puncturedPlaneField₁_def`, `VectorField.puncturedPlaneField₁_apply`
* `VectorField.puncturedPlaneField₂_def`, `VectorField.puncturedPlaneField₂_apply`
* `VectorField.contDiff_puncturedPlaneField₁`, `VectorField.contDiff_puncturedPlaneField₂`
* `VectorField.linearIndependent_puncturedPlane`
* `VectorField.puncturedPlane_lieBracket_eq`
* `VectorField.puncturedPlane_not_exists_global_rescaled_commuting`
-/

public section

noncomputable section

open Filter Set Topology VectorField
open scoped ContDiff Manifold

namespace VectorField

/-! ### Auxiliary neighborhood, calculus, and Jacobi helpers -/

section Helpers

private lemma exists_open_nhds_linearIndependent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {X : Fin m → E → E} {U₀ : Set E} {x₀ : E}
    (hU₀ : IsOpen U₀) (hx₀ : x₀ ∈ U₀) (hX_cont : ∀ i, ContinuousOn (X i) U₀)
    (hX_indep : LinearIndependent ℝ (fun i ↦ X i x₀)) :
    ∃ U₁ : Set E, IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U₀ ∧
      ∀ y ∈ U₁, LinearIndependent ℝ (fun i ↦ X i y) := by
  classical
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_basis_prod (fun i ↦ X i x₀) hX_indep
  let P := (Fin m → ℝ) × (Fin (Module.finrank ℝ E - m) → ℝ)
  let A : E → Matrix (Fin m) (Fin m) ℝ := fun y i j ↦ (L (X i y)).1 j
  have hA_mat : ContinuousOn A U₀ :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (((continuous_apply j).comp continuous_fst).comp L.continuous).comp_continuousOn
        (hX_cont i)
  have hA_cont : ContinuousOn (fun y ↦ (A y).det) U₀ :=
    (Continuous.matrix_det continuous_id).comp_continuousOn hA_mat
  have hAx₀ : (A x₀).det = 1 := by
    have hA1 : A x₀ = 1 := by
      ext i j
      simp [A, hL i, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hA1, Matrix.det_one]
  let U₁ : Set E := U₀ ∩ (fun y ↦ (A y).det) ⁻¹' {0}ᶜ
  have hU₁_open : IsOpen U₁ := hA_cont.isOpen_inter_preimage hU₀ isOpen_compl_singleton
  have hx₀₁ : x₀ ∈ U₁ := ⟨hx₀, by simp [hAx₀]⟩
  refine ⟨U₁, hU₁_open, hx₀₁, inter_subset_left, fun y hy ↦ ?_⟩
  have hrows : LinearIndependent ℝ (fun i : Fin m ↦ A y i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hy.2
  let π : E →ₗ[ℝ] (Fin m → ℝ) :=
    ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) _).comp (L : E →L[ℝ] P)).toLinearMap
  have hcomp : (π ∘ fun i : Fin m ↦ X i y) = fun i ↦ A y i := rfl
  exact LinearIndependent.of_comp π (hcomp ▸ hrows)

private lemma lieBracket_const_left_eq_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (W : E → E) (x : E) :
    VectorField.lieBracket ℝ (fun _ : E ↦ v) W x = fderiv ℝ W x v := by
  have hml := mlieBracket_const_left_model_space (𝕜 := ℝ) v W x
  have heq := congrFun
    (VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := E) (V := fun _ ↦ v) (W := W)) x
  exact heq.symm.trans hml

private lemma contDiffOn_fderiv_of_isOpen
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {g : E → F}
    (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fderiv ℝ g) U := by
  have hwithin : ContDiffOn ℝ ∞ (fderivWithin ℝ g U) U :=
    ((contDiffOn_succ_iff_fderivWithin (n := ∞) hU.uniqueDiffOn).1 (by simpa using hg)).2.2
  intro x hx
  have hev : fderivWithin ℝ g U =ᶠ[𝓝 x] fderiv ℝ g :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz ↦ fderivWithin_of_isOpen hU hz
  exact ((hwithin.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq hev.symm).contDiffWithinAt

private lemma lieBracket_smul_linear_combo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V₁ V₂ : E → E} {g a b : E → ℝ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U)
    (hV₁ : ContDiffOn ℝ ∞ V₁ U)
    (hg : ContDiffOn ℝ ∞ g U) (hg_pos : ∀ y ∈ U, 0 < g y)
    (hbr : VectorField.lieBracket ℝ V₁ V₂ x = a x • V₁ x + b x • V₂ x) :
    VectorField.lieBracket ℝ (fun y ↦ g y • V₁ y) V₂ x =
      (a x - fderiv ℝ g x (V₂ x) / g x) • (g x • V₁ x) + (g x * b x) • V₂ x := by
  have hgd : DifferentiableAt ℝ g x :=
    (hg.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  have hV₁d : DifferentiableAt ℝ V₁ x :=
    (hV₁.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  rw [lieBracket_smul_left hgd hV₁d, hbr, smul_add]
  have hgx_ne : g x ≠ 0 := (hg_pos x hx).ne'
  rw [sub_smul, smul_smul (a x) (g x), mul_comm (a x) (g x), ← smul_smul (g x) (a x),
    smul_smul (fderiv ℝ g x (V₂ x) / g x) (g x), div_mul_cancel₀ _ hgx_ne, smul_smul (g x) (b x)]
  module

private lemma closedness_of_jacobi_on_box
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {r : ℕ}
    {U_box : Set ((Fin r → ℝ) × F₀)} (hU_open : IsOpen U_box)
    {W : ((Fin r → ℝ) × F₀) → ((Fin r → ℝ) × F₀)}
    (hW_smooth : ContDiffOn ℝ ∞ W U_box)
    {α β : Fin r → ((Fin r → ℝ) × F₀) → ℝ}
    (hα_smooth : ∀ i, ContDiffOn ℝ ∞ (α i) U_box)
    (hβ_smooth : ∀ i, ContDiffOn ℝ ∞ (β i) U_box)
    (hW_deriv : ∀ p ∈ U_box, ∀ i : Fin r,
      fderiv ℝ W p (Pi.single i 1, 0) = α i p • (Pi.single i 1, 0) + β i p • W p)
    (h_indep : ∀ p ∈ U_box,
      LinearIndependent ℝ (Fin.snoc (fun i : Fin r ↦ (Pi.single i (1 : ℝ), (0 : F₀))) (W p))) :
    ∀ i j : Fin r, ∀ p ∈ U_box,
      fderiv ℝ (β j) p (Pi.single i 1, 0) = fderiv ℝ (β i) p (Pi.single j 1, 0) := by
  intro i j p hp
  by_cases hij : i = j
  · subst hij; rfl
  let P := (Fin r → ℝ) × F₀
  let e : Fin r → P := fun k ↦ (Pi.single k (1 : ℝ), (0 : F₀))
  let E_f : Fin r → P → P := fun k _ ↦ e k
  have hW_at : ContDiffAt ℝ ∞ W p := hW_smooth.contDiffAt (hU_open.mem_nhds hp)
  have hJac := VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (n := ∞) (by norm_num)
    (contDiffAt_const : ContDiffAt ℝ ∞ (E_f i) p)
    (contDiffAt_const : ContDiffAt ℝ ∞ (E_f j) p) hW_at
  have hee : VectorField.lieBracket ℝ (E_f i) (E_f j) = 0 := by
    funext q
    simp [E_f, lieBracket_const_left_eq_fderiv]
  rw [hee, lieBracket_zero_left] at hJac
  simp only [Pi.zero_apply, zero_add] at hJac
  have hexpand : ∀ k m : Fin r,
      VectorField.lieBracket ℝ (E_f k) (VectorField.lieBracket ℝ (E_f m) W) p =
        fderiv ℝ (α m) p (e k) • e m + fderiv ℝ (β m) p (e k) • W p +
          (β m p * α k p) • e k + (β m p * β k p) • W p := by
    intro k m
    have hev : VectorField.lieBracket ℝ (E_f m) W =ᶠ[𝓝 p]
        fun q ↦ α m q • e m + β m q • W q := by
      filter_upwards [hU_open.mem_nhds hp] with q hq
      rw [lieBracket_const_left_eq_fderiv]
      exact hW_deriv q hq m
    rw [EventuallyEq.rfl.lieBracket_vectorField_eq hev, lieBracket_const_left_eq_fderiv]
    have hα_at : DifferentiableAt ℝ (α m) p :=
      ((hα_smooth m).differentiableOn (by simp) p hp).differentiableAt (hU_open.mem_nhds hp)
    have hβ_at : DifferentiableAt ℝ (β m) p :=
      ((hβ_smooth m).differentiableOn (by simp) p hp).differentiableAt (hU_open.mem_nhds hp)
    have hW_diff : DifferentiableAt ℝ W p := hW_at.differentiableAt (by simp)
    have h1 : HasFDerivAt (fun q ↦ α m q • e m)
        ((fderiv ℝ (α m) p).smulRight (e m)) p := by
      simpa using hα_at.hasFDerivAt.smul_const (e m)
    have h2 : HasFDerivAt (fun q ↦ β m q • W q)
        (β m p • fderiv ℝ W p + (fderiv ℝ (β m) p).smulRight (W p)) p :=
      hβ_at.hasFDerivAt.smul hW_diff.hasFDerivAt
    have hsum_d : HasFDerivAt (fun q ↦ α m q • e m + β m q • W q)
        ((fderiv ℝ (α m) p).smulRight (e m) +
          (β m p • fderiv ℝ W p + (fderiv ℝ (β m) p).smulRight (W p))) p :=
      h1.add h2
    rw [hsum_d.fderiv]
    dsimp only [e]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hW_deriv p hp k,
      smul_add, smul_smul]
    module
  rw [hexpand i j, hexpand j i] at hJac
  let v : Fin (r + 1) → P := Fin.snoc e (W p)
  let c : Fin (r + 1) → ℝ := fun k ↦
    if k = Fin.last r then fderiv ℝ (β j) p (e i) - fderiv ℝ (β i) p (e j)
    else if k = i.castSucc then β j p * α i p - fderiv ℝ (α i) p (e j)
    else if k = j.castSucc then fderiv ℝ (α j) p (e i) - β i p * α j p
    else 0
  have hsum_zero : ∑ k : Fin (r + 1), c k • v k = 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlt_last : ∀ k : Fin r, k.castSucc ≠ Fin.last r := fun k ↦ Fin.castSucc_ne_last k
    have hcast : ∑ k : Fin r, c k.castSucc • v k.castSucc =
        (β j p * α i p - fderiv ℝ (α i) p (e j)) • e i +
          (fderiv ℝ (α j) p (e i) - β i p * α j p) • e j := by
      have hterm : ∀ k : Fin r, c k.castSucc • v k.castSucc =
          (if k = i then (β j p * α i p - fderiv ℝ (α i) p (e j)) • e i else 0) +
          (if k = j then (fderiv ℝ (α j) p (e i) - β i p * α j p) • e j else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp [c, v, hlt_last, hij]
        · by_cases hkj : k = j
          · subst hkj
            simp [c, v, hlt_last, Ne.symm hij]
          · have h1 : k.castSucc ≠ i.castSucc := fun h ↦ hki (Fin.castSucc_injective r h)
            have h2 : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_injective r h)
            simp [c, hlt_last, h1, h2, hki, hkj]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hlast : c (Fin.last r) • v (Fin.last r) =
        (fderiv ℝ (β j) p (e i) - fderiv ℝ (β i) p (e j)) • W p := by
      simp [c, v]
    rw [hcast, hlast]
    have hsub := sub_eq_zero.mpr hJac
    rw [← hsub]
    module
  have hc_last : c (Fin.last r) = 0 :=
    (Fintype.linearIndependent_iff.1 (h_indep p hp)) c hsum_zero (Fin.last r)
  simp only [c, ↓reduceIte] at hc_last
  exact sub_eq_zero.mp hc_last

private lemma coord_decoupling_of_fderiv_zero
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {r : ℕ}
    {ε : ℝ} (hε : 0 < ε) {B_η : Set F₀} (hBη_open : IsOpen B_η)
    {Wtilde : ((Fin r → ℝ) × F₀) → ((Fin r → ℝ) × F₀)}
    (hWt_smooth : ContDiffOn ℝ ∞ Wtilde (Metric.ball (0 : Fin r → ℝ) ε ×ˢ B_η))
    {γ : Fin r → ((Fin r → ℝ) × F₀) → ℝ}
    (hWt_deriv : ∀ p ∈ Metric.ball (0 : Fin r → ℝ) ε ×ˢ B_η, ∀ i : Fin r,
      fderiv ℝ Wtilde p (Pi.single i 1, 0) = γ i p • (Pi.single i 1, 0)) :
    (∀ χ ∈ Metric.ball (0 : Fin r → ℝ) ε, ∀ η ∈ B_η,
      (Wtilde (χ, η)).2 = (Wtilde (0, η)).2) ∧
    (∀ χ ∈ Metric.ball (0 : Fin r → ℝ) ε, ∀ η ∈ B_η, ∀ j : Fin r,
      (Wtilde (χ, η)).1 j = (Wtilde (χ j • Pi.single j (1 : ℝ), η)).1 j) := by
  let B_χ : Set (Fin r → ℝ) := Metric.ball (0 : Fin r → ℝ) ε
  have hBχ_open : IsOpen B_χ := Metric.isOpen_ball
  have hBχ_conv : Convex ℝ B_χ := convex_ball 0 ε
  have h0_mem : (0 : Fin r → ℝ) ∈ B_χ := Metric.mem_ball_self hε
  refine ⟨fun χ hχ η hη ↦ ?_, fun χ hχ η hη j ↦ ?_⟩
  · let g : (Fin r → ℝ) → F₀ := fun χ' ↦ (Wtilde (χ', η)).2
    have hg_diff : DifferentiableOn ℝ g B_χ := by
      intro χ' hχ'
      have hW_at : DifferentiableAt ℝ Wtilde (χ', η) :=
        (hWt_smooth.differentiableOn (by simp) (χ', η) ⟨hχ', hη⟩).differentiableAt
          ((hBχ_open.prod hBη_open).mem_nhds ⟨hχ', hη⟩)
      have hinl : DifferentiableAt ℝ (fun x : Fin r → ℝ ↦ ((x, η) : (Fin r → ℝ) × F₀)) χ' :=
        (differentiableAt_id).prodMk (differentiableAt_const η)
      exact (differentiableAt_snd.comp (χ', η) hW_at |>.comp χ' hinl).differentiableWithinAt
    have hg_deriv : ∀ χ' ∈ B_χ, fderivWithin ℝ g B_χ χ' = 0 := by
      intro χ' hχ'
      rw [fderivWithin_of_isOpen hBχ_open hχ']
      have hW_at : DifferentiableAt ℝ Wtilde (χ', η) :=
        (hWt_smooth.differentiableOn (by simp) (χ', η) ⟨hχ', hη⟩).differentiableAt
          ((hBχ_open.prod hBη_open).mem_nhds ⟨hχ', hη⟩)
      have hinl : HasFDerivAt (fun x : Fin r → ℝ ↦ ((x, η) : (Fin r → ℝ) × F₀))
          (ContinuousLinearMap.inl ℝ (Fin r → ℝ) F₀) χ' :=
        (hasFDerivAt_id χ').prodMk (hasFDerivAt_const η χ')
      have hd : HasFDerivAt g
          (((ContinuousLinearMap.snd ℝ (Fin r → ℝ) F₀).comp (fderiv ℝ Wtilde (χ', η))).comp
            (ContinuousLinearMap.inl ℝ (Fin r → ℝ) F₀)) χ' :=
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) F₀).hasFDerivAt.comp χ'
          (hW_at.hasFDerivAt.comp χ' hinl)
      rw [hd.fderiv]
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_snd']
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hWt_deriv (χ', η) ⟨hχ', hη⟩ i]
      simp
    exact (hBχ_conv.is_const_of_fderivWithin_eq_zero hg_diff hg_deriv h0_mem hχ).symm
  · let χ' : Fin r → ℝ := χ j • Pi.single j (1 : ℝ)
    have hχ'_mem : χ' ∈ B_χ := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε] at hχ ⊢
      intro k
      by_cases hkj : k = j
      · subst hkj; simpa [χ'] using hχ k
      · simp [χ', hkj, hε]
    let seg : ℝ → Fin r → ℝ := fun t ↦ (1 - t) • χ' + t • χ
    have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ B_χ := fun t ht ↦
      hBχ_conv hχ'_mem hχ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    let φ : ℝ → ℝ := fun t ↦ (Wtilde (seg t, η)).1 j
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ 0 t := by
      intro t ht
      have hseg_t : HasDerivAt seg (χ - χ') t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • χ') ((-1 : ℝ) • χ') t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const χ'
        have h2 : HasDerivAt (fun s : ℝ ↦ s • χ) ((1 : ℝ) • χ) t := by
          simpa using (hasDerivAt_id t).smul_const χ
        have h12 := h1.add h2
        simpa only [Pi.add_def, seg, neg_smul, one_smul, add_comm, sub_eq_add_neg] using h12
      have hW_at : DifferentiableAt ℝ Wtilde (seg t, η) :=
        (hWt_smooth.differentiableOn (by simp) (seg t, η) ⟨hseg_mem t ht, hη⟩).differentiableAt
          ((hBχ_open.prod hBη_open).mem_nhds ⟨hseg_mem t ht, hη⟩)
      let πj : (Fin r → ℝ) × F₀ →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).comp
          (ContinuousLinearMap.fst ℝ (Fin r → ℝ) F₀)
      have hprod_t : HasDerivAt (fun s : ℝ ↦ (seg s, η)) (χ - χ', (0 : F₀)) t :=
        hseg_t.prodMk (hasDerivAt_const t η)
      have hcomp := (πj.hasFDerivAt.comp (seg t, η) hW_at.hasFDerivAt).comp_hasDerivAt t hprod_t
      have hzero : πj (fderiv ℝ Wtilde (seg t, η) (χ - χ', 0)) = 0 := by
        have hv : (χ - χ', (0 : F₀)) =
            ∑ i ∈ Finset.univ.erase j, χ i • (Pi.single i (1 : ℝ), (0 : F₀)) := by
          ext k
          · have hsum :
                (∑ i ∈ Finset.univ.erase j, χ i • (Pi.single i (1 : ℝ), (0 : F₀))).1 k =
                  if k = j then 0 else χ k := by
              rw [Prod.fst_sum, Finset.sum_apply]
              simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
                mul_one, mul_zero]
              by_cases hkj : k = j
              · subst hkj
                have hite : (if k = k then (0 : ℝ) else χ k) = 0 := by simp
                rw [hite]
                refine Finset.sum_eq_zero fun i hi ↦ ?_
                have hik : i ≠ k := (Finset.mem_erase.1 hi).1
                simp [hik.symm]
              · have hite : (if k = j then (0 : ℝ) else χ k) = χ k := by simp [hkj]
                rw [hite, Finset.sum_eq_single k]
                · simp
                · intro i _ hik
                  simp [hik.symm]
                · intro hk_not
                  exact absurd (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩) hk_not
            rw [hsum]
            by_cases hkj : k = j
            · subst hkj; simp [χ']
            · simp [χ', hkj]
          · simp [Prod.snd_sum]
        rw [hv, map_sum, map_sum]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.1 hi).1
        rw [map_smul, map_smul, hWt_deriv (seg t, η) ⟨hseg_mem t ht, hη⟩ i]
        simp [πj, hij]
      simpa only [φ, Function.comp_def, πj, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, hzero] using hcomp
    have hφ_diff : DifferentiableOn ℝ φ (Icc (0 : ℝ) 1) :=
      fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt
    have hφ_zero : ∀ t ∈ Icc (0 : ℝ) 1, fderivWithin ℝ φ (Icc (0 : ℝ) 1) t = 0 := by
      intro t ht
      rw [(hφ_deriv t ht).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)]
      simp
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hφ_diff hφ_zero
      (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    simpa [φ, seg, χ'] using hconst

private lemma step_rescaled_commutators_on_box
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {r : ℕ}
    {U_box : Set ((Fin r → ℝ) × F₀)} (hU_open : IsOpen U_box)
    {Wtilde : ((Fin r → ℝ) × F₀) → ((Fin r → ℝ) × F₀)}
    (hWt_smooth : ContDiffOn ℝ ∞ Wtilde U_box)
    {γ : Fin r → ((Fin r → ℝ) × F₀) → ℝ}
    (hWt_deriv : ∀ p ∈ U_box, ∀ i : Fin r,
      fderiv ℝ Wtilde p (Pi.single i 1, 0) = γ i p • (Pi.single i 1, 0))
    {V_box : Set ((Fin r → ℝ) × F₀)} (hV_sub : V_box ⊆ U_box) (hV_open : IsOpen V_box)
    {h_sol : Fin r → (ℝ × F₀) → ℝ}
    {W_dom : Fin r → Set (ℝ × F₀)}
    (hW_open : ∀ j, IsOpen (W_dom j))
    (hW_mem : ∀ j, ∀ p ∈ V_box, (p.1 j, p.2) ∈ W_dom j)
    (hW_box : ∀ j, ∀ q ∈ W_dom j, (q.1 • Pi.single j (1 : ℝ), q.2) ∈ U_box)
    (hh_smooth : ∀ j, ContDiffOn ℝ ∞ (h_sol j) (W_dom j))
    (h_decouple_b : ∀ p ∈ U_box, (Wtilde p).2 = (Wtilde (0, p.2)).2)
    (h_decouple_a : ∀ p ∈ U_box, ∀ j : Fin r,
      (Wtilde p).1 j = (Wtilde (p.1 j • Pi.single j (1 : ℝ), p.2)).1 j)
    (h_pde : ∀ j, ∀ q ∈ W_dom j,
      fderiv ℝ (h_sol j) q ((Wtilde (q.1 • Pi.single j (1 : ℝ), q.2)).1 j, (Wtilde (0, q.2)).2) =
        fderiv ℝ (fun x : ℝ × F₀ ↦ (Wtilde (x.1 • Pi.single j (1 : ℝ), x.2)).1 j) q (1, 0) *
          h_sol j q) :
    (∀ i j : Fin r, ∀ p ∈ V_box,
      VectorField.lieBracket ℝ
        (fun q ↦ h_sol i (q.1 i, q.2) • (Pi.single i (1 : ℝ), (0 : F₀)))
        (fun q ↦ h_sol j (q.1 j, q.2) • (Pi.single j (1 : ℝ), (0 : F₀))) p = 0) ∧
    (∀ j : Fin r, ∀ p ∈ V_box,
      VectorField.lieBracket ℝ
        (fun q ↦ h_sol j (q.1 j, q.2) • (Pi.single j (1 : ℝ), (0 : F₀)))
        Wtilde p = 0) := by
  let P := (Fin r → ℝ) × F₀
  let e : Fin r → P := fun k ↦ (Pi.single k (1 : ℝ), (0 : F₀))
  let π : Fin r → P →L[ℝ] ℝ × F₀ := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) F₀)).prod
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) F₀)
  have hf_diff : ∀ j, ∀ p ∈ V_box, DifferentiableAt ℝ (fun q : P ↦ h_sol j (q.1 j, q.2)) p := by
    intro j p hp
    have hh_at : DifferentiableAt ℝ (h_sol j) (π j p) :=
      ((hh_smooth j).differentiableOn (by simp) (π j p) (hW_mem j p hp)).differentiableAt
        ((hW_open j).mem_nhds (hW_mem j p hp))
    exact hh_at.comp p (π j).differentiableAt
  have hf_deriv : ∀ j, ∀ p ∈ V_box, ∀ v : P,
      fderiv ℝ (fun q : P ↦ h_sol j (q.1 j, q.2)) p v =
        fderiv ℝ (h_sol j) (p.1 j, p.2) (v.1 j, v.2) := by
    intro j p hp v
    have hh_at : DifferentiableAt ℝ (h_sol j) (π j p) :=
      ((hh_smooth j).differentiableOn (by simp) (π j p) (hW_mem j p hp)).differentiableAt
        ((hW_open j).mem_nhds (hW_mem j p hp))
    have hfun : (fun q : P ↦ h_sol j (q.1 j, q.2)) = h_sol j ∘ π j := rfl
    rw [hfun, (hh_at.hasFDerivAt.comp p (π j).hasFDerivAt).fderiv]
    rfl
  refine ⟨fun i j p hp ↦ ?_, fun j p hp ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simp
    · have hid := hf_diff i p hp
      have hjd := hf_diff j p hp
      rw [lieBracket_smul_left hid (differentiableAt_const (c := e i)),
        lieBracket_smul_right hjd (differentiableAt_const (c := e j)),
        lieBracket_const_left_eq_fderiv, fderiv_const_apply, zero_apply,
        smul_zero, add_zero]
      have h1 :
          fderiv ℝ (fun q : P ↦ h_sol i (q.1 i, q.2)) p (h_sol j (p.1 j, p.2) • e j) = 0 := by
        rw [map_smul, hf_deriv i p hp (e j)]
        have hij' : (Pi.single j (1 : ℝ) : Fin r → ℝ) i = 0 := Pi.single_eq_of_ne hij _
        change h_sol j (p.1 j, p.2) * fderiv ℝ (h_sol i) (p.1 i, p.2)
          ((Pi.single j (1 : ℝ) : Fin r → ℝ) i, (0 : F₀)) = 0
        rw [hij', show ((0 : ℝ), (0 : F₀)) = 0 from rfl, map_zero, mul_zero]
      have h2 : fderiv ℝ (fun q : P ↦ h_sol j (q.1 j, q.2)) p (e i) = 0 := by
        rw [hf_deriv j p hp (e i)]
        have hij' : (Pi.single i (1 : ℝ) : Fin r → ℝ) j = 0 :=
          Pi.single_eq_of_ne (Ne.symm hij) _
        change fderiv ℝ (h_sol j) (p.1 j, p.2)
          ((Pi.single i (1 : ℝ) : Fin r → ℝ) j, (0 : F₀)) = 0
        rw [hij', show ((0 : ℝ), (0 : F₀)) = 0 from rfl, map_zero]
      rw [h1, h2]
      simp
  · have hjd := hf_diff j p hp
    have hWt_at : DifferentiableAt ℝ Wtilde p :=
      (hWt_smooth.differentiableOn (by simp) p (hV_sub hp)).differentiableAt
        (hU_open.mem_nhds (hV_sub hp))
    rw [lieBracket_smul_left hjd (differentiableAt_const (c := e j)),
      lieBracket_const_left_eq_fderiv, hWt_deriv p (hV_sub hp) j]
    have hc_eq : γ j p =
        fderiv ℝ (fun x : ℝ × F₀ ↦ (Wtilde (x.1 • Pi.single j (1 : ℝ), x.2)).1 j)
          (p.1 j, p.2) (1, 0) := by
      have hpU : p ∈ U_box := hV_sub hp
      have hline1 : HasDerivAt (fun s : ℝ ↦ (Wtilde (p.1 + s • Pi.single j 1, p.2)).1 j)
          (γ j p) 0 := by
        let π₁ : P →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).comp
            (ContinuousLinearMap.fst ℝ (Fin r → ℝ) F₀)
        have hseg : HasDerivAt (fun s : ℝ ↦ p + s • e j) (e j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add p
        have hpt : p + (0 : ℝ) • e j = p := by simp
        have hWt_at' : DifferentiableAt ℝ Wtilde (p + (0 : ℝ) • e j) := by
          simpa [hpt] using hWt_at
        have hcomp :=
          (π₁.hasFDerivAt.comp (p + (0 : ℝ) • e j) hWt_at'.hasFDerivAt).comp_hasDerivAt 0 hseg
        have hrhs : π₁ (fderiv ℝ Wtilde p (e j)) = γ j p := by
          rw [hWt_deriv p hpU j]
          dsimp only [π₁, e]
          change (γ j p • (Pi.single j (1 : ℝ) : Fin r → ℝ)) j = γ j p
          simp
        have hfun : (fun s : ℝ ↦ (Wtilde (p.1 + s • Pi.single j 1, p.2)).1 j) =
            fun s : ℝ ↦ π₁ (Wtilde (p + s • e j)) := by
          funext s
          dsimp only [π₁, e]
          exact congrArg (fun q : P ↦ (Wtilde q).1 j)
            (Prod.ext rfl (show p.2 = p.2 + s • (0 : F₀) by rw [smul_zero, add_zero]))
        have hcomp' : HasDerivAt (fun s : ℝ ↦ π₁ (Wtilde (p + s • e j)))
            (π₁ (fderiv ℝ Wtilde (p + (0 : ℝ) • e j) (e j))) 0 := hcomp
        rw [hpt, hrhs] at hcomp'
        exact hfun.symm ▸ hcomp'
      have hdiff_s : DifferentiableAt ℝ
          (fun x : ℝ × F₀ ↦ (Wtilde (x.1 • Pi.single j (1 : ℝ), x.2)).1 j) (p.1 j, p.2) := by
        let Φ : ℝ × F₀ → P := fun x ↦ (x.1 • Pi.single j (1 : ℝ), x.2)
        have hΦ_smooth : ContDiff ℝ ∞ Φ :=
          (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
        have hWΦ : ContDiffOn ℝ ∞ (Wtilde ∘ Φ) (W_dom j) :=
          hWt_smooth.comp hΦ_smooth.contDiffOn fun x hx ↦ hW_box j x hx
        have hproj_smooth : ContDiff ℝ ∞ (fun y : P ↦ y.1 j) :=
          (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) j).comp contDiff_fst
        have hg_smooth : ContDiffOn ℝ ∞
            (fun x : ℝ × F₀ ↦ (Wtilde (x.1 • Pi.single j (1 : ℝ), x.2)).1 j) (W_dom j) :=
          hproj_smooth.contDiffOn.comp hWΦ (mapsTo_univ _ _)
        exact (hg_smooth.differentiableOn (by simp) _ (hW_mem j p hp)).differentiableAt
          ((hW_open j).mem_nhds (hW_mem j p hp))
      have hline2 : HasDerivAt
          (fun s : ℝ ↦ (Wtilde ((p.1 j + s) • Pi.single j (1 : ℝ), p.2)).1 j)
          (fderiv ℝ (fun x : ℝ × F₀ ↦ (Wtilde (x.1 • Pi.single j (1 : ℝ), x.2)).1 j)
            (p.1 j, p.2) (1, 0)) 0 := by
        have hseg : HasDerivAt (fun s : ℝ ↦ (p.1 j + s, p.2)) (1, 0) 0 := by
          have hfst : HasDerivAt (fun s : ℝ ↦ p.1 j + s) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (p.1 j)
          exact hfst.prodMk (hasDerivAt_const (0 : ℝ) p.2)
        have hpt : (p.1 j + (0 : ℝ), p.2) = (p.1 j, p.2) := by simp
        have hdiff_s' : DifferentiableAt ℝ
            (fun x : ℝ × F₀ ↦ (Wtilde (x.1 • Pi.single j (1 : ℝ), x.2)).1 j)
            (p.1 j + (0 : ℝ), p.2) := by
          simpa [hpt] using hdiff_s
        simpa [Function.comp_def, hpt] using hdiff_s'.hasFDerivAt.comp_hasDerivAt 0 hseg
      have hev_eq : (fun s : ℝ ↦ (Wtilde (p.1 + s • Pi.single j 1, p.2)).1 j) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ ↦ (Wtilde ((p.1 j + s) • Pi.single j (1 : ℝ), p.2)).1 j := by
        have hpNH : ∀ᶠ s in 𝓝 (0 : ℝ), (p.1 + s • Pi.single j (1 : ℝ), p.2) ∈ V_box := by
          have hcont : Continuous fun s : ℝ ↦ (p.1 + s • Pi.single j (1 : ℝ), p.2) :=
            (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
          exact hcont.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (by simpa using hp))
        filter_upwards [hpNH] with s hs
        have hdec := h_decouple_a (p.1 + s • Pi.single j (1 : ℝ), p.2) (hV_sub hs) j
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] using hdec
      exact (hline1.congr_of_eventuallyEq hev_eq.symm).unique hline2
    have hV : fderiv ℝ (fun q : P ↦ h_sol j (q.1 j, q.2)) p (Wtilde p) =
        fderiv ℝ (h_sol j) (p.1 j, p.2)
          ((Wtilde (p.1 j • Pi.single j (1 : ℝ), p.2)).1 j, (Wtilde (0, p.2)).2) := by
      rw [hf_deriv j p hp (Wtilde p), h_decouple_a p (hV_sub hp) j, h_decouple_b p (hV_sub hp)]
    rw [hV, h_pde j (p.1 j, p.2) (hW_mem j p hp), ← hc_eq]
    dsimp only [e]
    rw [neg_smul, mul_comm (γ j p)]
    module

end Helpers

/-! ### Local rescaled Frobenius theorem on normed spaces and manifolds -/

section RescaledFrobenius

private lemma step_exists_pos_smul_lieBracket_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℕ}
    (ih : ∀ {X : Fin r → E → E} {U₀ : Set E} {x₀ : E},
      IsOpen U₀ → x₀ ∈ U₀ → (∀ i, ContDiffOn ℝ ∞ (X i) U₀) →
      LinearIndependent ℝ (fun i ↦ X i x₀) →
      (∀ i j : Fin r, ∃ a b : E → ℝ, ContDiffOn ℝ ∞ a U₀ ∧ ContDiffOn ℝ ∞ b U₀ ∧
        ∀ x ∈ U₀, VectorField.lieBracket ℝ (X i) (X j) x = a x • X i x + b x • X j x) →
      ∃ (V : Set E) (f : Fin r → E → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U₀ ∧ (∀ i, ContDiffOn ℝ ∞ (f i) V) ∧
        (∀ i, ∀ x ∈ V, 0 < f i x) ∧
        ∀ i j : Fin r, ∀ x ∈ V,
          VectorField.lieBracket ℝ (fun y ↦ f i y • X i y) (fun y ↦ f j y • X j y) x = 0)
    {X : Fin (r + 1) → E → E} {U₀ : Set E} {x₀ : E}
    (hU₀ : IsOpen U₀) (hx₀ : x₀ ∈ U₀) (hX_smooth : ∀ i, ContDiffOn ℝ ∞ (X i) U₀)
    (hX_indep : LinearIndependent ℝ (fun i ↦ X i x₀))
    (hX_invol : ∀ i j : Fin (r + 1), ∃ a b : E → ℝ,
      ContDiffOn ℝ ∞ a U₀ ∧ ContDiffOn ℝ ∞ b U₀ ∧
      ∀ x ∈ U₀, VectorField.lieBracket ℝ (X i) (X j) x = a x • X i x + b x • X j x) :
    ∃ (V : Set E) (f : Fin (r + 1) → E → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U₀ ∧ (∀ i, ContDiffOn ℝ ∞ (f i) V) ∧
      (∀ i, ∀ x ∈ V, 0 < f i x) ∧
      ∀ i j : Fin (r + 1), ∀ x ∈ V,
        VectorField.lieBracket ℝ (fun y ↦ f i y • X i y) (fun y ↦ f j y • X j y) x = 0 := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨U₁, hU₁_open, hx₀₁, hU₁U₀, hU₁_indep⟩ :=
    exists_open_nhds_linearIndependent hU₀ hx₀ (fun i ↦ (hX_smooth i).continuousOn) hX_indep
  obtain ⟨V₁, g, hV₁_open, hx₀V₁, hV₁U₁, hg_smooth, hg_pos, hg_comm⟩ :=
    ih (X := fun i : Fin r ↦ X i.castSucc) hU₁_open hx₀₁
      (fun i ↦ (hX_smooth i.castSucc).mono hU₁U₀)
      (hX_indep.comp Fin.castSucc (Fin.castSucc_injective r))
      (fun i j ↦ by
        obtain ⟨a, b, ha, hb, hbr⟩ := hX_invol i.castSucc j.castSucc
        exact ⟨a, b, ha.mono hU₁U₀, hb.mono hU₁U₀, fun x hx ↦ hbr x (hU₁U₀ hx)⟩)
  let Y : Fin r → E → E := fun i y ↦ g i y • X i.castSucc y
  have hY_smooth : ∀ i, ContDiffOn ℝ ∞ (Y i) V₁ :=
    fun i ↦ (hg_smooth i).smul ((hX_smooth i.castSucc).mono (hV₁U₁.trans hU₁U₀))
  have hY_indep : LinearIndependent ℝ (fun i ↦ Y i x₀) := by
    let u : Fin r → ℝˣ := fun i ↦ Units.mk0 (g i x₀) (hg_pos i x₀ hx₀V₁).ne'
    have hX_cast : LinearIndependent ℝ (fun i : Fin r ↦ X i.castSucc x₀) :=
      hX_indep.comp Fin.castSucc (Fin.castSucc_injective r)
    change LinearIndependent ℝ (fun i ↦ u i • X i.castSucc x₀)
    exact hX_cast.units_smul u
  obtain ⟨ε, ψ, hε, hx₀ψ, hx₀_eq, hψV₁, hψ_tgt, hψ_smooth, hψ_symm, hψ_deriv⟩ :=
    exists_openPartialHomeomorph_fderiv_eq_basis_box hV₁_open hx₀V₁ hY_smooth hY_indep hg_comm
  let F₀ := Fin (Module.finrank ℝ E - r) → ℝ
  let P := (Fin r → ℝ) × F₀
  let B_χ : Set (Fin r → ℝ) := Metric.ball 0 ε
  let B_η : Set F₀ := Metric.ball 0 ε
  let U_box : Set P := B_χ ×ˢ B_η
  have hBχ_open : IsOpen B_χ := Metric.isOpen_ball
  have hBχ_conv : Convex ℝ B_χ := convex_ball 0 ε
  have hBη_open : IsOpen B_η := Metric.isOpen_ball
  have hU_box_eq : U_box = ψ.target := by
    rw [hψ_tgt]
    exact ball_prod_same 0 0 ε
  have hU_open : IsOpen U_box := hBχ_open.prod hBη_open
  have h0_box : (0 : P) ∈ U_box := ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩
  have hψ_on : ContDiffOn ℝ ∞ ψ ψ.source := fun y hy ↦ (hψ_smooth y hy).contDiffWithinAt
  have hψs_on : ContDiffOn ℝ ∞ ψ.symm U_box :=
    fun p hp ↦ (hψ_symm p (hU_box_eq ▸ hp)).contDiffWithinAt
  have hψ_fderiv_on : ContDiffOn ℝ ∞ (fderiv ℝ ψ) ψ.source :=
    contDiffOn_fderiv_of_isOpen ψ.open_source hψ_on
  have hψ_maps : MapsTo ψ.symm U_box ψ.source :=
    fun p hp ↦ ψ.map_target (hU_box_eq ▸ hp)
  have hψ_symm_V₁ : MapsTo ψ.symm U_box V₁ := fun p hp ↦ hψV₁ (hψ_maps hp)
  have hψ_symm_U₀ : MapsTo ψ.symm U_box U₀ := fun p hp ↦ hU₁U₀ (hV₁U₁ (hψ_symm_V₁ hp))
  let W : P → P := fun p ↦ fderiv ℝ ψ (ψ.symm p) (X (Fin.last r) (ψ.symm p))
  have hW_smooth : ContDiffOn ℝ ∞ W U_box :=
    (hψ_fderiv_on.comp hψs_on hψ_maps).clm_apply
      ((hX_smooth (Fin.last r)).comp hψs_on hψ_symm_U₀)
  have hψ_inv_eq : ∀ p ∈ U_box, (fderiv ℝ ψ.symm p).inverse = fderiv ℝ ψ (ψ.symm p) := by
    intro p hp
    have hy : ψ.symm p ∈ ψ.source := hψ_maps hp
    have hd1 : DifferentiableAt ℝ ψ (ψ.symm p) := (hψ_smooth _ hy).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ ψ.symm p :=
      (hψ_symm p (hU_box_eq ▸ hp)).differentiableAt (by simp)
    have hev1 : ψ ∘ ψ.symm =ᶠ[𝓝 p] id :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp) fun q hq ↦ ψ.right_inv (hU_box_eq ▸ hq)
    have hev2 : ψ.symm ∘ ψ =ᶠ[𝓝 (ψ.symm p)] id :=
      Filter.eventuallyEq_of_mem (ψ.open_source.mem_nhds hy) fun z hz ↦ ψ.left_inv hz
    have hL : (fderiv ℝ ψ (ψ.symm p)).comp (fderiv ℝ ψ.symm p) = ContinuousLinearMap.id ℝ P :=
      ((hd1.hasFDerivAt.comp p hd2.hasFDerivAt).congr_of_eventuallyEq hev1.symm).unique
        (hasFDerivAt_id p)
    have hR : (fderiv ℝ ψ.symm p).comp (fderiv ℝ ψ (ψ.symm p)) = ContinuousLinearMap.id ℝ E := by
      have hd2' : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm p) (ψ (ψ.symm p)) := by
        rw [ψ.right_inv (hU_box_eq ▸ hp)]
        exact hd2.hasFDerivAt
      exact ((hd2'.comp (ψ.symm p) hd1.hasFDerivAt).congr_of_eventuallyEq hev2.symm).unique
        (hasFDerivAt_id (ψ.symm p))
    exact ContinuousLinearMap.inverse_eq hR hL
  let a₀ : Fin r → E → ℝ := fun i ↦ (hX_invol i.castSucc (Fin.last r)).choose
  let b₀ : Fin r → E → ℝ := fun i ↦ (hX_invol i.castSucc (Fin.last r)).choose_spec.choose
  have ha₀_smooth : ∀ i, ContDiffOn ℝ ∞ (a₀ i) U₀ :=
    fun i ↦ (hX_invol i.castSucc (Fin.last r)).choose_spec.choose_spec.1
  have hb₀_smooth : ∀ i, ContDiffOn ℝ ∞ (b₀ i) U₀ :=
    fun i ↦ (hX_invol i.castSucc (Fin.last r)).choose_spec.choose_spec.2.1
  have hX_invol_eq : ∀ i : Fin r, ∀ x ∈ U₀,
      VectorField.lieBracket ℝ (X i.castSucc) (X (Fin.last r)) x =
        a₀ i x • X i.castSucc x + b₀ i x • X (Fin.last r) x :=
    fun i ↦ (hX_invol i.castSucc (Fin.last r)).choose_spec.choose_spec.2.2
  let α : Fin r → P → ℝ := fun i p ↦
    a₀ i (ψ.symm p) -
      fderiv ℝ (g i) (ψ.symm p) (X (Fin.last r) (ψ.symm p)) / g i (ψ.symm p)
  let β : Fin r → P → ℝ := fun i p ↦ g i (ψ.symm p) * b₀ i (ψ.symm p)
  have hα_smooth : ∀ i, ContDiffOn ℝ ∞ (α i) U_box := by
    intro i
    have hg_fd : ContDiffOn ℝ ∞ (fderiv ℝ (g i)) V₁ :=
      contDiffOn_fderiv_of_isOpen hV₁_open (hg_smooth i)
    have hnum : ContDiffOn ℝ ∞
        (fun p ↦ fderiv ℝ (g i) (ψ.symm p) (X (Fin.last r) (ψ.symm p))) U_box :=
      (hg_fd.comp hψs_on hψ_symm_V₁).clm_apply
        ((hX_smooth (Fin.last r)).comp hψs_on hψ_symm_U₀)
    have hden : ContDiffOn ℝ ∞ (fun p ↦ g i (ψ.symm p)) U_box :=
      (hg_smooth i).comp hψs_on hψ_symm_V₁
    have hne : ∀ p ∈ U_box, g i (ψ.symm p) ≠ 0 :=
      fun p hp ↦ (hg_pos i _ (hψ_symm_V₁ hp)).ne'
    exact ((ha₀_smooth i).comp hψs_on hψ_symm_U₀).sub (hnum.div hden hne)
  have hβ_smooth : ∀ i, ContDiffOn ℝ ∞ (β i) U_box := fun i ↦
    ((hg_smooth i).comp hψs_on hψ_symm_V₁).mul ((hb₀_smooth i).comp hψs_on hψ_symm_U₀)
  have hW_deriv : ∀ p ∈ U_box, ∀ i : Fin r,
      fderiv ℝ W p (Pi.single i 1, 0) = α i p • (Pi.single i 1, 0) + β i p • W p := by
    intro p hp i
    let eᵢ : P → P := fun _ ↦ (Pi.single i (1 : ℝ), (0 : F₀))
    have hev_E : eᵢ =ᶠ[𝓝 p] VectorField.pullback ℝ ψ.symm (Y i) := by
      filter_upwards [hU_open.mem_nhds hp] with q hq
      rw [VectorField.pullback, hψ_inv_eq q hq, hψ_deriv (ψ.symm q) (hψ_maps hq) i]
    have hev_W : W =ᶠ[𝓝 p] VectorField.pullback ℝ ψ.symm (X (Fin.last r)) := by
      filter_upwards [hU_open.mem_nhds hp] with q hq
      rw [VectorField.pullback, hψ_inv_eq q hq]
    have hy : ψ.symm p ∈ ψ.source := hψ_maps hp
    have hYi_at : DifferentiableAt ℝ (Y i) (ψ.symm p) :=
      ((hY_smooth i).differentiableOn (by simp) _ (hψV₁ hy)).differentiableAt
        (hV₁_open.mem_nhds (hψV₁ hy))
    have hXl_at : DifferentiableAt ℝ (X (Fin.last r)) (ψ.symm p) :=
      ((hX_smooth (Fin.last r)).differentiableOn (by simp) _ (hψ_symm_U₀ hp)).differentiableAt
        (hU₀.mem_nhds (hψ_symm_U₀ hp))
    have hpb := VectorField.pullback_lieBracket (by norm_num : minSmoothness ℝ 2 ≤ ∞)
      (hψ_symm p (hU_box_eq ▸ hp)) hYi_at hXl_at
    have hcombo := lieBracket_smul_linear_combo hV₁_open (hψV₁ hy)
      ((hX_smooth i.castSucc).mono (hV₁U₁.trans hU₁U₀)) (hg_smooth i) (hg_pos i)
      (hX_invol_eq i (ψ.symm p) (hψ_symm_U₀ hp))
    have hY_at_p :
        fderiv ℝ ψ (ψ.symm p) (g i (ψ.symm p) • X i.castSucc (ψ.symm p)) = (Pi.single i 1, 0) :=
      hψ_deriv (ψ.symm p) hy i
    rw [← lieBracket_const_left_eq_fderiv, hev_E.lieBracket_vectorField_eq hev_W, ← hpb,
      VectorField.pullback, hψ_inv_eq p hp, hcombo, map_add, map_smul, hY_at_p, map_smul]
  have h_indep : ∀ p ∈ U_box,
      LinearIndependent ℝ (Fin.snoc (fun i : Fin r ↦ (Pi.single i (1 : ℝ), (0 : F₀))) (W p)) := by
    intro p hp
    have hy : ψ.symm p ∈ ψ.source := hψ_maps hp
    have hψ_symm_at : ContDiffAt ℝ ∞ ψ.symm (ψ (ψ.symm p)) := by
      simpa only [ψ.right_inv (hU_box_eq ▸ hp)] using hψ_symm p (hU_box_eq ▸ hp)
    have hinv := isInvertible_fderiv_of_contDiffAt ψ hy (hψ_smooth _ hy) hψ_symm_at
    obtain ⟨D, hD⟩ := hinv
    have hX_ind : LinearIndependent ℝ (fun k : Fin (r + 1) ↦ X k (ψ.symm p)) :=
      hU₁_indep (ψ.symm p) (hV₁U₁ (hψV₁ hy))
    let u : Fin (r + 1) → ℝˣ := Fin.snoc (fun i ↦ Units.mk0 (g i (ψ.symm p))
      (hg_pos i _ (hψV₁ hy)).ne') 1
    let vYX : Fin (r + 1) → E :=
      Fin.snoc (fun i : Fin r ↦ Y i (ψ.symm p)) (X (Fin.last r) (ψ.symm p))
    have hYX_ind : LinearIndependent ℝ vYX := by
      have h1 := hX_ind.units_smul u
      have heq : (fun k : Fin (r + 1) ↦ u k • X k (ψ.symm p)) = vYX := by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [u, vYX]
        · simp [u, vYX, Y, Units.smul_def]
      rwa [← heq]
    have hD_ind : LinearIndependent ℝ (fun k : Fin (r + 1) ↦ D (vYX k)) :=
      (LinearMap.linearIndependent_iff D.toLinearMap (LinearEquiv.ker D.toLinearEquiv)).2 hYX_ind
    have heq2 : (fun k : Fin (r + 1) ↦ D (vYX k)) =
        Fin.snoc (fun i : Fin r ↦ (Pi.single i (1 : ℝ), (0 : F₀))) (W p) := by
      funext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · dsimp only [vYX, W]
        simp only [Fin.snoc_last]
        rw [← hD]
        rfl
      · dsimp only [vYX]
        simp only [Fin.snoc_castSucc]
        exact (congrArg (fun f : E →L[ℝ] P ↦ f (Y i (ψ.symm p))) hD).trans
          (hψ_deriv (ψ.symm p) hy i)
    rwa [← heq2]
  have hβ_closed := closedness_of_jacobi_on_box hU_open hW_smooth hα_smooth hβ_smooth
    hW_deriv h_indep
  obtain ⟨φ, hφ_smooth, hφ_deriv⟩ :=
    exists_contDiffOn_partial_eq_neg_of_closed hBχ_open hBχ_conv (Metric.mem_ball_self hε)
      hBη_open hβ_smooth hβ_closed
  let fLast_box : P → ℝ := fun p ↦ Real.exp (φ p)
  have hfLast_smooth : ContDiffOn ℝ ∞ fLast_box U_box := hφ_smooth.exp
  have hfLast_pos : ∀ p, 0 < fLast_box p := fun p ↦ Real.exp_pos (φ p)
  let Wtilde : P → P := fun p ↦ fLast_box p • W p
  have hWt_smooth : ContDiffOn ℝ ∞ Wtilde U_box := hfLast_smooth.smul hW_smooth
  let γ : Fin r → P → ℝ := fun i p ↦ fLast_box p * α i p
  have hWt_deriv : ∀ p ∈ U_box, ∀ i : Fin r,
      fderiv ℝ Wtilde p (Pi.single i 1, 0) = γ i p • (Pi.single i 1, 0) := by
    intro p hp i
    have hφ_at : DifferentiableAt ℝ φ p :=
      (hφ_smooth.differentiableOn (by simp) p hp).differentiableAt (hU_open.mem_nhds hp)
    have hfL_at : HasFDerivAt fLast_box (Real.exp (φ p) • fderiv ℝ φ p) p :=
      hφ_at.hasFDerivAt.exp
    have hW_at : DifferentiableAt ℝ W p :=
      (hW_smooth.differentiableOn (by simp) p hp).differentiableAt (hU_open.mem_nhds hp)
    have hWt_at := hfL_at.smul hW_at.hasFDerivAt
    have hWt_eq : Wtilde = fLast_box • W := rfl
    rw [hWt_eq, hWt_at.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      hW_deriv p hp i, hφ_deriv p hp i]
    change fLast_box p • (α i p • (Pi.single i (1 : ℝ), (0 : F₀)) + β i p • W p) +
        (fLast_box p * -β i p) • W p = γ i p • (Pi.single i (1 : ℝ), (0 : F₀))
    simp only [γ]
    module
  obtain ⟨h_decouple_b, h_decouple_a⟩ :=
    coord_decoupling_of_fderiv_zero hε hBη_open hWt_smooth hWt_deriv
  have hb0_ne : (Wtilde (0, 0)).2 ≠ 0 := by
    intro h0
    have hW0_ind : LinearIndependent ℝ
        (Fin.snoc (fun i : Fin r ↦ (Pi.single i (1 : ℝ), (0 : F₀))) (Wtilde 0)) := by
      have h0ind := h_indep 0 h0_box
      let u : Fin (r + 1) → ℝˣ :=
        Fin.snoc (fun _ ↦ 1) (Units.mk0 (fLast_box 0) (hfLast_pos 0).ne')
      have h1 := h0ind.units_smul u
      have heq : (fun k : Fin (r + 1) ↦ u k •
            Fin.snoc (fun i : Fin r ↦ (Pi.single i (1 : ℝ), (0 : F₀))) (W 0) k) =
          Fin.snoc (fun i : Fin r ↦ (Pi.single i (1 : ℝ), (0 : F₀))) (Wtilde 0) := by
        funext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [u, Wtilde, Units.smul_def]
        · simp [u]
      rwa [← heq]
    have hW0_span : Wtilde 0 = ∑ i : Fin r, (Wtilde 0).1 i • (Pi.single i (1 : ℝ), (0 : F₀)) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · have h0' : (Wtilde 0).2 = 0 := h0
        simp [Prod.snd_sum, h0']
    let c : Fin (r + 1) → ℝ := Fin.snoc (fun i ↦ (Wtilde 0).1 i) (-1)
    let v : Fin (r + 1) → P :=
      Fin.snoc (fun i : Fin r ↦ (Pi.single i (1 : ℝ), (0 : F₀))) (Wtilde 0)
    have hsum : ∑ k : Fin (r + 1), c k • v k = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp [c, v, ← hW0_span]
    have hlast := (Fintype.linearIndependent_iff.1 hW0_ind) c hsum (Fin.last r)
    simp [c] at hlast
  let I_ε : Set ℝ := Metric.ball 0 ε
  let U_T : Set (ℝ × F₀) := I_ε ×ˢ B_η
  have hUT_open : IsOpen U_T := Metric.isOpen_ball.prod hBη_open
  have h0T : ((0 : ℝ), (0 : F₀)) ∈ U_T := ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩
  have hUT_box : ∀ j : Fin r, ∀ q ∈ U_T, (q.1 • Pi.single j (1 : ℝ), q.2) ∈ U_box := by
    intro j q hq
    refine ⟨?_, hq.2⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    intro k
    by_cases hkj : k = j
    · subst hkj; simpa [I_ε] using hq.1
    · simpa [hkj] using hε
  let V_j : Fin r → (ℝ × F₀) → (ℝ × F₀) :=
    fun j q ↦ ((Wtilde (q.1 • Pi.single j (1 : ℝ), q.2)).1 j, (Wtilde (0, q.2)).2)
  let c_j : Fin r → (ℝ × F₀) → ℝ :=
    fun j q ↦ fderiv ℝ (fun x : ℝ × F₀ ↦ (Wtilde (x.1 • Pi.single j (1 : ℝ), x.2)).1 j) q (1, 0)
  have hV_smooth : ∀ j, ContDiffOn ℝ ∞ (V_j j) U_T := by
    intro j
    let Φ : (ℝ × F₀) → P := fun x ↦ (x.1 • Pi.single j (1 : ℝ), x.2)
    have hΦ_smooth : ContDiff ℝ ∞ Φ := (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
    have hWΦ : ContDiffOn ℝ ∞ (Wtilde ∘ Φ) U_T := hWt_smooth.comp hΦ_smooth.contDiffOn (hUT_box j)
    have hproj1 : ContDiff ℝ ∞ (fun p : P ↦ p.1 j) :=
      (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) j).comp contDiff_fst
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × F₀ ↦ (Wtilde (Φ q)).1 j) U_T :=
      hproj1.contDiffOn.comp hWΦ (mapsTo_univ _ _)
    let Ψ : (ℝ × F₀) → P := fun x ↦ (0, x.2)
    have hΨ_smooth : ContDiff ℝ ∞ Ψ := contDiff_const.prodMk contDiff_snd
    have hΨ_maps : MapsTo Ψ U_T U_box := fun q hq ↦ ⟨Metric.mem_ball_self hε, hq.2⟩
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × F₀ ↦ (Wtilde (0, q.2)).2) U_T :=
      contDiff_snd.contDiffOn.comp (hWt_smooth.comp hΨ_smooth.contDiffOn hΨ_maps)
        (mapsTo_univ _ _)
    exact h1.prodMk h2
  have hc_smooth : ∀ j, ContDiffOn ℝ ∞ (c_j j) U_T := by
    intro j
    let Φ : (ℝ × F₀) → P := fun x ↦ (x.1 • Pi.single j (1 : ℝ), x.2)
    have hΦ_smooth : ContDiff ℝ ∞ Φ := (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
    have hWΦ : ContDiffOn ℝ ∞ (Wtilde ∘ Φ) U_T := hWt_smooth.comp hΦ_smooth.contDiffOn (hUT_box j)
    have hproj1 : ContDiff ℝ ∞ (fun p : P ↦ p.1 j) :=
      (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) j).comp contDiff_fst
    have hg1 : ContDiffOn ℝ ∞
        (fun x : ℝ × F₀ ↦ (Wtilde (x.1 • Pi.single j (1 : ℝ), x.2)).1 j) U_T :=
      hproj1.contDiffOn.comp hWΦ (mapsTo_univ _ _)
    exact (contDiffOn_fderiv_of_isOpen hUT_open hg1).clm_apply contDiffOn_const
  have hV_ne : ∀ j, V_j j (0, 0) ≠ 0 := fun j h ↦ hb0_ne (congrArg Prod.snd h)
  have hsol : ∀ j : Fin r, ∃ (W_j : Set (ℝ × F₀)) (h_j : (ℝ × F₀) → ℝ),
      IsOpen W_j ∧ ((0 : ℝ), (0 : F₀)) ∈ W_j ∧ W_j ⊆ U_T ∧ ContDiffOn ℝ ∞ h_j W_j ∧
      (∀ q ∈ W_j, 0 < h_j q) ∧ ∀ q ∈ W_j, fderiv ℝ h_j q (V_j j q) = c_j j q * h_j q :=
    fun j ↦ exists_contDiffOn_transport_solution hUT_open h0T (hV_smooth j)
      (hV_ne j) (hc_smooth j)
  choose W_dom h_sol hW_open hW_0 hW_sub hh_smooth hh_pos h_pde using hsol
  let V_box : Set P := U_box ∩ ⋂ j : Fin r, (fun p : P ↦ (p.1 j, p.2)) ⁻¹' W_dom j
  have hVbox_open : IsOpen V_box := by
    refine hU_open.inter (isOpen_iInter_of_finite fun j ↦ ?_)
    have hcont : Continuous fun p : P ↦ (p.1 j, p.2) :=
      ((continuous_apply j).comp continuous_fst).prodMk continuous_snd
    exact (hW_open j).preimage hcont
  have hVbox_sub : V_box ⊆ U_box := inter_subset_left
  have h0_Vbox : (0 : P) ∈ V_box := ⟨h0_box, mem_iInter.2 fun j ↦ hW_0 j⟩
  have hW_mem : ∀ j, ∀ p ∈ V_box, (p.1 j, p.2) ∈ W_dom j :=
    fun j _ hp ↦ mem_iInter.1 hp.2 j
  have hW_box : ∀ j, ∀ q ∈ W_dom j, (q.1 • Pi.single j (1 : ℝ), q.2) ∈ U_box :=
    fun j q hq ↦ hUT_box j q (hW_sub j hq)
  obtain ⟨hcomm_ee, hcomm_eW⟩ := step_rescaled_commutators_on_box hU_open hWt_smooth hWt_deriv
    hVbox_sub hVbox_open hW_open hW_mem hW_box hh_smooth
    (fun p hp ↦ h_decouple_b p.1 hp.1 p.2 hp.2)
    (fun p hp j ↦ h_decouple_a p.1 hp.1 p.2 hp.2 j) h_pde
  let V : Set E := ψ.source ∩ ψ ⁻¹' V_box
  have hV_open : IsOpen V := ψ.continuousOn_toFun.isOpen_inter_preimage ψ.open_source hVbox_open
  have hx₀V : x₀ ∈ V := ⟨hx₀ψ, by simp [h0_Vbox, hx₀_eq]⟩
  have hVU₀ : V ⊆ U₀ := fun y hy ↦ hU₁U₀ (hV₁U₁ (hψV₁ hy.1))
  let f : Fin (r + 1) → E → ℝ :=
    Fin.snoc (fun j y ↦ g j y * h_sol j ((ψ y).1 j, (ψ y).2)) (fun y ↦ fLast_box (ψ y))
  have hf_smooth : ∀ k : Fin (r + 1), ContDiffOn ℝ ∞ (f k) V := by
    intro k
    have hψ_V : ContDiffOn ℝ ∞ ψ V := hψ_on.mono inter_subset_left
    have hψ_mapsV : MapsTo ψ V V_box := fun _ hy ↦ hy.2
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · have heq : f (Fin.last r) = fLast_box ∘ ψ := by
        dsimp only [f]
        rw [Fin.snoc_last]
        rfl
      rw [heq]
      exact hfLast_smooth.comp hψ_V (fun y hy ↦ hVbox_sub (hψ_mapsV hy))
    · have hg_V : ContDiffOn ℝ ∞ (g j) V := (hg_smooth j).mono (fun y hy ↦ hψV₁ hy.1)
      have hπ : ContDiff ℝ ∞ (fun p : P ↦ (p.1 j, p.2)) :=
        ((contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) j).comp contDiff_fst).prodMk contDiff_snd
      have hh_V : ContDiffOn ℝ ∞ (fun y ↦ h_sol j ((ψ y).1 j, (ψ y).2)) V :=
        (hh_smooth j).comp (hπ.contDiffOn.comp hψ_V (mapsTo_univ _ _))
          fun y hy ↦ hW_mem j (ψ y) hy.2
      simpa [f] using hg_V.mul hh_V
  have hf_pos : ∀ k : Fin (r + 1), ∀ y ∈ V, 0 < f k y := by
    intro k y hy
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simpa [f] using hfLast_pos (ψ y)
    · simpa [f] using mul_pos (hg_pos j y (hψV₁ hy.1)) (hh_pos j _ (hW_mem j (ψ y) hy.2))
  refine ⟨V, f, hV_open, hx₀V, hVU₀, hf_smooth, hf_pos, fun k₁ k₂ y hy ↦ ?_⟩
  have hy_src : y ∈ ψ.source := hy.1
  have hψy_box : ψ y ∈ V_box := hy.2
  have hpb_cast : ∀ j : Fin r,
      (fun z ↦ f j.castSucc z • X j.castSucc z) =ᶠ[𝓝 y]
        VectorField.pullback ℝ ψ
          (fun q ↦ h_sol j (q.1 j, q.2) • ((Pi.single j (1 : ℝ) : Fin r → ℝ), (0 : F₀))) := by
    intro j
    filter_upwards [ψ.open_source.mem_nhds hy_src] with z hz
    have hψ_symm_at : ContDiffAt ℝ ∞ ψ.symm (ψ z) := hψ_symm (ψ z) (ψ.map_source hz)
    have hinv := isInvertible_fderiv_of_contDiffAt ψ hz (hψ_smooth z hz) hψ_symm_at
    obtain ⟨D, hD⟩ := hinv
    have hD_inv : (fderiv ℝ ψ z).inverse = D.symm := by
      rw [← hD]
      exact ContinuousLinearMap.inverse_equiv D
    rw [VectorField.pullback, hD_inv]
    have hY_eq : fderiv ℝ ψ z (Y j z) = (Pi.single j (1 : ℝ), (0 : F₀)) := hψ_deriv z hz j
    have hD_Y : (D.symm : P →L[ℝ] E) (Pi.single j (1 : ℝ), (0 : F₀)) = Y j z := by
      rw [← hY_eq, ← hD]
      simp
    simp only [f, Fin.snoc_castSucc, map_smul]
    rw [hD_Y]
    dsimp only [Y]
    rw [mul_smul, smul_comm]
  have hpb_last :
      (fun z ↦ f (Fin.last r) z • X (Fin.last r) z) =ᶠ[𝓝 y] VectorField.pullback ℝ ψ Wtilde := by
    filter_upwards [ψ.open_source.mem_nhds hy_src] with z hz
    have hinv := isInvertible_fderiv_of_contDiffAt ψ hz (hψ_smooth z hz)
      (hψ_symm (ψ z) (ψ.map_source hz))
    obtain ⟨D, hD⟩ := hinv
    have hD_inv : (fderiv ℝ ψ z).inverse = D.symm := by
      rw [← hD]
      exact ContinuousLinearMap.inverse_equiv D
    rw [VectorField.pullback, hD_inv]
    have hW_eq : W (ψ z) = D (X (Fin.last r) z) := by
      dsimp only [W]
      rw [ψ.left_inv hz, ← hD]
      rfl
    simp only [f, Fin.snoc_last, Wtilde, map_smul]
    rw [hW_eq]
    change fLast_box (ψ z) • X (Fin.last r) z =
      fLast_box (ψ z) • (D.symm : P →L[ℝ] E) (D (X (Fin.last r) z))
    simp
  have hf_box_diff : ∀ j : Fin r, DifferentiableAt ℝ
      (fun q : P ↦ h_sol j (q.1 j, q.2) • ((Pi.single j (1 : ℝ) : Fin r → ℝ), (0 : F₀)))
      (ψ y) := by
    intro j
    have hπ : ContDiff ℝ ∞ (fun q : P ↦ (q.1 j, q.2)) :=
      ((contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) j).comp contDiff_fst).prodMk contDiff_snd
    have hs : ContDiffAt ℝ ∞ (fun q : P ↦ h_sol j (q.1 j, q.2)) (ψ y) :=
      ((hh_smooth j).contDiffAt ((hW_open j).mem_nhds (hW_mem j (ψ y) hψy_box))).comp
        (ψ y) hπ.contDiffAt
    exact (hs.differentiableAt (by simp)).smul_const _
  have hWt_diff : DifferentiableAt ℝ Wtilde (ψ y) :=
    (hWt_smooth.differentiableOn (by simp) (ψ y) (hVbox_sub hψy_box)).differentiableAt
      (hU_open.mem_nhds (hVbox_sub hψy_box))
  induction k₁ using Fin.lastCases with
  | last =>
    induction k₂ using Fin.lastCases with
    | last => simp
    | cast j₂ =>
      rw [lieBracket_swap, (hpb_cast j₂).lieBracket_vectorField_eq hpb_last,
        ← VectorField.pullback_lieBracket (by norm_num : minSmoothness ℝ 2 ≤ ∞)
          (hψ_smooth y hy_src) (hf_box_diff j₂) hWt_diff,
        VectorField.pullback, hcomm_eW j₂ (ψ y) hψy_box, map_zero, neg_zero]
  | cast j₁ =>
    induction k₂ using Fin.lastCases with
    | last =>
      rw [(hpb_cast j₁).lieBracket_vectorField_eq hpb_last,
        ← VectorField.pullback_lieBracket (by norm_num : minSmoothness ℝ 2 ≤ ∞)
          (hψ_smooth y hy_src) (hf_box_diff j₁) hWt_diff,
        VectorField.pullback, hcomm_eW j₁ (ψ y) hψy_box, map_zero]
    | cast j₂ =>
      rw [(hpb_cast j₁).lieBracket_vectorField_eq (hpb_cast j₂),
        ← VectorField.pullback_lieBracket (by norm_num : minSmoothness ℝ 2 ≤ ∞)
          (hψ_smooth y hy_src) (hf_box_diff j₁) (hf_box_diff j₂),
        VectorField.pullback, hcomm_ee j₁ j₂ (ψ y) hψy_box, map_zero]

/-- **Local rescaled Frobenius theorem** on a finite-dimensional real normed space `E`. Let
`X 0, ..., X (r - 1)` be `C^∞` vector fields on an open neighborhood `U₀` of `x₀` in `E`,
linearly independent at `x₀`, and satisfying the smooth involutivity relation
`[X i, X j] = a_{ij} • X i + b_{ij} • X j` on `U₀` for smooth functions `a_{ij}, b_{ij}`.
Then there exist an open neighborhood `V ⊆ U₀` of `x₀` and strictly positive `C^∞` functions
`f i : E → ℝ` on `V` such that the rescaled fields `y ↦ f i y • X i y` pairwise commute on `V`. -/
theorem exists_pos_smul_lieBracket_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ} {X : Fin r → E → E} {U₀ : Set E} {x₀ : E}
    (hU₀ : IsOpen U₀) (hx₀ : x₀ ∈ U₀) (hX_smooth : ∀ i, ContDiffOn ℝ ∞ (X i) U₀)
    (hX_indep : LinearIndependent ℝ (fun i ↦ X i x₀))
    (hX_invol : ∀ i j : Fin r, ∃ a b : E → ℝ,
      ContDiffOn ℝ ∞ a U₀ ∧ ContDiffOn ℝ ∞ b U₀ ∧
      ∀ x ∈ U₀, VectorField.lieBracket ℝ (X i) (X j) x = a x • X i x + b x • X j x) :
    ∃ (V : Set E) (f : Fin r → E → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U₀ ∧ (∀ i, ContDiffOn ℝ ∞ (f i) V) ∧
      (∀ i, ∀ x ∈ V, 0 < f i x) ∧
      ∀ i j : Fin r, ∀ x ∈ V,
        VectorField.lieBracket ℝ (fun y ↦ f i y • X i y) (fun y ↦ f j y • X j y) x = 0 := by
  induction r generalizing U₀ x₀ with
  | zero =>
    exact ⟨U₀, Fin.elim0, hU₀, hx₀, Subset.rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    exact step_exists_pos_smul_lieBracket_eq_zero ih hU₀ hx₀ hX_smooth hX_indep hX_invol

/-- **Local rescaled Frobenius theorem** on a smooth boundaryless manifold `M`. Given `r` smooth
vector fields `X 0, ..., X (r - 1)` on an open neighborhood `U` of `x₀` that are linearly
independent at `x₀` and satisfy `[X i, X j] = a_{ij} • X i + b_{ij} • X j` on `U` for smooth
functions `a_{ij}, b_{ij}`, there exist an open neighborhood `V ⊆ U` of `x₀` and strictly
positive `C^∞` functions `f i : M → ℝ` on `V` such that the rescaled fields `y ↦ f i y • X i y`
pairwise commute on `V`. -/
theorem exists_pos_smul_mlieBracket_eq_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {r : ℕ} {X : Fin r → (y : M) → TangentSpace I y} {U : Set M} {x₀ : M}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hX_smooth : ∀ i, ContMDiffOn I I.tangent ∞ (fun y ↦ (⟨y, X i y⟩ : TangentBundle I M)) U)
    (hX_indep : LinearIndependent ℝ (fun i ↦ X i x₀))
    (hX_invol : ∀ i j : Fin r, ∃ a b : M → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ a U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U ∧
      ∀ x ∈ U, VectorField.mlieBracket I (X i) (X j) x = a x • X i x + b x • X j x) :
    ∃ (V : Set M) (f : Fin r → M → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      (∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) V) ∧
      (∀ i, ∀ x ∈ V, 0 < f i x) ∧
      ∀ i j : Fin r, ∀ x ∈ V,
        VectorField.mlieBracket I (fun y ↦ f i y • X i y) (fun y ↦ f j y • X j y) x = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e₀ := extChartAt I x₀
  let w : Fin r → E → E := fun i z ↦ mpullback 𝓘(ℝ, E) I e₀.symm (X i) z
  let S : Set E := e₀.target ∩ e₀.symm ⁻¹' U
  have hSo : IsOpen S :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hU
  have hxS : e₀ x₀ ∈ S := ⟨mem_extChartAt_target x₀, by simp [e₀, hx₀]⟩
  have hwS : ∀ i, ContDiffOn ℝ ∞ (w i) S := fun i ↦ by
    simpa only [S, e₀, (isOpen_extChartAt_target x₀).interior_eq] using
      (hX_smooth i).contDiffOn_mpullback_extChartAt_symm (x := x₀) (n := ∞) (by simp)
  have hwx_indep : LinearIndependent ℝ (fun i ↦ w i (e₀ x₀)) := by
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x₀)
    have hw_eq : (fun i ↦ w i (e₀ x₀)) = fun i ↦ L (X i x₀) := by
      ext i
      dsimp only [w, e₀]
      rw [mpullback_extChartAt_symm_apply_eq_mfderiv (X i) (mem_extChartAt_source x₀)
        (I.range_eq_univ.symm ▸ Filter.univ_mem), ← hL]
      rfl
    rw [hw_eq]
    exact (LinearMap.linearIndependent_iff L.toLinearMap
      (LinearEquiv.ker L.toLinearEquiv)).2 hX_indep
  have hw_invol : ∀ i j : Fin r, ∃ a b : E → ℝ, ContDiffOn ℝ ∞ a S ∧ ContDiffOn ℝ ∞ b S ∧
      ∀ z ∈ S, VectorField.lieBracket ℝ (w i) (w j) z = a z • w i z + b z • w j z := by
    intro i j
    obtain ⟨a, b, ha, hb, hbr⟩ := hX_invol i j
    have ha' : ContDiffOn ℝ ∞ (a ∘ e₀.symm) S :=
      contMDiffOn_iff_contDiffOn.1
        (ha.comp ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) fun _ hz ↦ hz.2)
    have hb' : ContDiffOn ℝ ∞ (b ∘ e₀.symm) S :=
      contMDiffOn_iff_contDiffOn.1
        (hb.comp ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) fun _ hz ↦ hz.2)
    refine ⟨a ∘ e₀.symm, b ∘ e₀.symm, ha', hb', fun z hz ↦ ?_⟩
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by norm_num)
    have he₀_symm : ContMDiffAt 𝓘(ℝ, E) I ∞ e₀.symm z :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz.1)
    have hXi : MDiffAt (T% (X i)) (e₀.symm z) :=
      ((hX_smooth i _ hz.2).contMDiffAt (hU.mem_nhds hz.2)).mdifferentiableAt (by simp)
    have hXj : MDiffAt (T% (X j)) (e₀.symm z) :=
      ((hX_smooth j _ hz.2).contMDiffAt (hU.mem_nhds hz.2)).mdifferentiableAt (by simp)
    rw [← mlieBracket_eq_lieBracket, ← mpullback_mlieBracket hXi hXj he₀_symm (n := ∞) (by simp)]
    simp only [mpullback_apply, hbr (e₀.symm z) hz.2, map_add, map_smul]
    rfl
  obtain ⟨W, g, hW_open, hxW, hWS, hg_smooth, hg_pos, hg_comm⟩ :=
    exists_pos_smul_lieBracket_eq_zero hSo hxS hwS hwx_indep hw_invol
  let V : Set M := e₀.source ∩ e₀ ⁻¹' W
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hW_open
  have hx₀V : x₀ ∈ V := ⟨mem_extChartAt_source x₀, hxW⟩
  have hVU : V ⊆ U := by
    intro y hy
    have hyS : e₀ y ∈ S := hWS hy.2
    have hinv : e₀.symm (e₀ y) ∈ U := hyS.2
    rwa [e₀.left_inv hy.1] at hinv
  let f : Fin r → M → ℝ := fun i y ↦ g i (e₀ y)
  have hf_smooth : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) V := by
    intro i
    have he₀_on : ContMDiffOn I 𝓘(ℝ, E) ∞ e₀ e₀.source := by
      simpa only [e₀, extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := x₀)
    exact (contMDiffOn_iff_contDiffOn.2 (hg_smooth i)).comp
      (he₀_on.mono inter_subset_left) fun _ hy ↦ hy.2
  have hf_pos : ∀ i, ∀ x ∈ V, 0 < f i x := fun i x hx ↦ hg_pos i (e₀ x) hx.2
  refine ⟨V, f, hV_open, hx₀V, hVU, hf_smooth, hf_pos, fun i j x hx ↦ ?_⟩
  have he₀x_W : e₀ x ∈ W := hx.2
  have hev_pb : ∀ k : Fin r,
      mpullback 𝓘(ℝ, E) I e₀.symm (fun y ↦ f k y • X k y) =ᶠ[𝓝 (e₀ x)]
        fun z ↦ g k z • w k z := by
    intro k
    filter_upwards [hW_open.mem_nhds he₀x_W] with z hz
    have hzt : z ∈ e₀.target := (hWS hz).1
    simp only [mpullback_apply, f, map_smul, e₀.right_inv hzt]
    rfl
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by norm_num)
  have he₀_symm : ContMDiffAt 𝓘(ℝ, E) I ∞ e₀.symm (e₀ x) :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (hWS he₀x_W).1)
  have hX'_diff : ∀ k : Fin r, MDiffAt (T% (fun y ↦ f k y • X k y)) x := by
    intro k
    have hf_at : MDiffAt (f k) x :=
      ((hf_smooth k).contMDiffAt (hV_open.mem_nhds hx)).mdifferentiableAt (by simp)
    have hX_at : MDiffAt (T% (X k)) x :=
      ((hX_smooth k).contMDiffAt (hU.mem_nhds (hVU hx))).mdifferentiableAt (by simp)
    exact hf_at.smul_section hX_at
  have hpb_zero : mpullback 𝓘(ℝ, E) I e₀.symm
      (VectorField.mlieBracket I (fun y ↦ f i y • X i y) (fun y ↦ f j y • X j y)) (e₀ x) = 0 := by
    have hX'i := hX'_diff i
    have hX'j := hX'_diff j
    rw [← e₀.left_inv hx.1] at hX'i hX'j
    rw [mpullback_mlieBracket hX'i hX'j he₀_symm (n := ∞) (by simp), mlieBracket_eq_lieBracket,
      (hev_pb i).lieBracket_vectorField_eq (hev_pb j), hg_comm i j (e₀ x) he₀x_W]
    rfl
  rw [mpullback_apply, e₀.left_inv hx.1] at hpb_zero
  have hinv_symm : (mfderiv 𝓘(ℝ, E) I e₀.symm (e₀ x)).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := x₀) (hWS he₀x_W).1
    rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  rw [e₀.left_inv hx.1] at hinv_symm
  obtain ⟨L, hL⟩ := hinv_symm
  have hL0 : L.symm (VectorField.mlieBracket I (fun y ↦ f i y • X i y)
      (fun y ↦ f j y • X j y) x) = 0 := by
    rwa [← hL, ContinuousLinearMap.inverse_equiv] at hpb_zero
  exact L.symm.injective (hL0.trans (map_zero L.symm).symm)

end RescaledFrobenius

/-! ### Global punctured-plane counterexample -/

section PuncturedPlaneCounterexample

/-- First polynomial vector field on `ℝ × ℝ` for the punctured-plane counterexample:
`X₁(x, y) = (-y + (1 - x^2 - y^2) x, x + (1 - x^2 - y^2) y)`. -/
def puncturedPlaneField₁ (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2 + (1 - p.1 ^ 2 - p.2 ^ 2) * p.1, p.1 + (1 - p.1 ^ 2 - p.2 ^ 2) * p.2)

/-- Definitional unfolding of `VectorField.puncturedPlaneField₁`. -/
theorem puncturedPlaneField₁_def :
    puncturedPlaneField₁ = fun p : ℝ × ℝ ↦
      (-p.2 + (1 - p.1 ^ 2 - p.2 ^ 2) * p.1, p.1 + (1 - p.1 ^ 2 - p.2 ^ 2) * p.2) := by
  rfl

/-- Evaluation formula for `VectorField.puncturedPlaneField₁`. -/
@[simp, grind =]
theorem puncturedPlaneField₁_apply (p : ℝ × ℝ) :
    puncturedPlaneField₁ p =
      (-p.2 + (1 - p.1 ^ 2 - p.2 ^ 2) * p.1, p.1 + (1 - p.1 ^ 2 - p.2 ^ 2) * p.2) := by
  rfl

/-- Second polynomial vector field on `ℝ × ℝ` for the punctured-plane counterexample:
the radial Euler field `X₂(x, y) = (x, y)`. -/
def puncturedPlaneField₂ (p : ℝ × ℝ) : ℝ × ℝ := p

/-- Definitional unfolding of `VectorField.puncturedPlaneField₂`. -/
theorem puncturedPlaneField₂_def :
    puncturedPlaneField₂ = fun p : ℝ × ℝ ↦ p := by
  rfl

/-- Evaluation formula for `VectorField.puncturedPlaneField₂`. -/
@[simp, grind =]
theorem puncturedPlaneField₂_apply (p : ℝ × ℝ) :
    puncturedPlaneField₂ p = p := by
  rfl

/-- Smoothness (`C^∞`) of `VectorField.puncturedPlaneField₁` on `ℝ × ℝ`. -/
theorem contDiff_puncturedPlaneField₁ : ContDiff ℝ ∞ puncturedPlaneField₁ := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 1 - p.1 ^ 2 - p.2 ^ 2) :=
    (contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2)
  exact (contDiff_snd.neg.add (h1.mul contDiff_fst)).prodMk
    (contDiff_fst.add (h1.mul contDiff_snd))

/-- Smoothness (`C^∞`) of `VectorField.puncturedPlaneField₂` on `ℝ × ℝ`. -/
theorem contDiff_puncturedPlaneField₂ : ContDiff ℝ ∞ puncturedPlaneField₂ :=
  contDiff_id

/-- At every point `p ≠ 0` of the punctured plane, `puncturedPlaneField₁ p` and
`puncturedPlaneField₂ p` are linearly independent over `ℝ`. -/
theorem linearIndependent_puncturedPlane {p : ℝ × ℝ} (hp : p ≠ 0) :
    LinearIndependent ℝ ![puncturedPlaneField₁ p, puncturedPlaneField₂ p] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (puncturedPlaneField₁ p).1 else (puncturedPlaneField₁ p).2)
      else (if j = 0 then (puncturedPlaneField₂ p).1 else (puncturedPlaneField₂ p).2)
  have hp_sq : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
    intro h0
    apply hp
    have h1 : p.1 ^ 2 ≤ 0 := by linarith [sq_nonneg p.2]
    have h2 : p.2 ^ 2 ≤ 0 := by linarith [sq_nonneg p.1]
    exact Prod.ext (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg p.1)))
      (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg p.2)))
  have hdet : A.det ≠ 0 := by
    have hval : A.det = -(p.1 ^ 2 + p.2 ^ 2) := by
      rw [Matrix.det_fin_two]
      simp only [A, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        puncturedPlaneField₁_apply, puncturedPlaneField₂_apply]
      ring
    rw [hval]
    exact neg_ne_zero.mpr hp_sq
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v.1, v.2]
      invFun := fun f ↦ (f 0, f 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }
  have hcomp : (e.toLinearMap ∘ ![puncturedPlaneField₁ p, puncturedPlaneField₂ p]) =
      fun i : Fin 2 ↦ A i := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  exact LinearIndependent.of_comp e.toLinearMap (hcomp ▸ hrows)

/-- Explicit Lie bracket identity on `ℝ × ℝ`:
`[puncturedPlaneField₁, puncturedPlaneField₂](p) =`
`(2 * (p.1 ^ 2 + p.2 ^ 2)) • puncturedPlaneField₂ p`. -/
theorem puncturedPlane_lieBracket_eq (p : ℝ × ℝ) :
    VectorField.lieBracket ℝ puncturedPlaneField₁ puncturedPlaneField₂ p =
      (2 * (p.1 ^ 2 + p.2 ^ 2)) • puncturedPlaneField₂ p := by
  have h₂ : HasFDerivAt puncturedPlaneField₂ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_id p
  let f₁ : (ℝ × ℝ) → ℝ := fun q ↦ -q.2 + (1 - q.1 ^ 2 - q.2 ^ 2) * q.1
  let f₂ : (ℝ × ℝ) → ℝ := fun q ↦ q.1 + (1 - q.1 ^ 2 - q.2 ^ 2) * q.2
  have hφ : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1 ^ 2 - q.2 ^ 2)
      ((-2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) p).sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2)).sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2)
    convert h1 using 1
    ext <;> simp
  have hf₁ : HasFDerivAt f₁
      ((-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        ((1 - p.1 ^ 2 - p.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          p.1 • ((-2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
    have hmul := hφ.mul (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    have hneg := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).neg
    convert hneg.add hmul using 1
    ext <;> simp
  have hf₂ : HasFDerivAt f₂
      (ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 - p.1 ^ 2 - p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          p.2 • ((-2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
    have hmul := hφ.mul (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
    convert hfst.add hmul using 1
  have h₁ : HasFDerivAt puncturedPlaneField₁ _ p := hf₁.prodMk hf₂
  rw [VectorField.lieBracket, h₂.fderiv, h₁.fderiv]
  ext <;> simp [puncturedPlaneField₁_apply, puncturedPlaneField₂_apply] <;> ring

/-- **Global obstruction to rescaled commutativity on the punctured plane.** There exist no
nowhere-vanishing differentiable functions `f₁, f₂` on `ℝ × ℝ \ {0}` such that
`[f₁ • puncturedPlaneField₁, f₂ • puncturedPlaneField₂] = 0` everywhere on `ℝ × ℝ \ {0}`. -/
theorem puncturedPlane_not_exists_global_rescaled_commuting :
    ¬ ∃ f₁ f₂ : (ℝ × ℝ) → ℝ,
      DifferentiableOn ℝ f₁ {p : ℝ × ℝ | p ≠ 0} ∧
      DifferentiableOn ℝ f₂ {p : ℝ × ℝ | p ≠ 0} ∧
      (∀ p ≠ (0 : ℝ × ℝ), f₁ p ≠ 0) ∧
      (∀ p ≠ (0 : ℝ × ℝ), f₂ p ≠ 0) ∧
      ∀ p ≠ (0 : ℝ × ℝ),
        VectorField.lieBracket ℝ
          (fun q ↦ f₁ q • puncturedPlaneField₁ q)
          (fun q ↦ f₂ q • puncturedPlaneField₂ q) p = 0 := by
  rintro ⟨f₁, f₂, hf₁_diff, hf₂_diff, hf₁_ne, hf₂_ne, hcomm⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ≠ 0}
  have hS_open : IsOpen S := isOpen_ne
  let γ : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t)
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := by
    intro t h
    have hc : Real.cos t = 0 := congrArg Prod.fst h
    have hs : Real.sin t = 0 := congrArg Prod.snd h
    have h1 := Real.cos_sq_add_sin_sq t
    rw [hc, hs] at h1
    norm_num at h1
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (puncturedPlaneField₁ (γ t)) t := by
    intro t
    have h1 := (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
    have hval : puncturedPlaneField₁ (γ t) = (-Real.sin t, Real.cos t) := by
      have hid : 1 - Real.cos t ^ 2 - Real.sin t ^ 2 = 0 := by
        linarith [Real.cos_sq_add_sin_sq t]
      simp [puncturedPlaneField₁_apply, γ, hid]
    rwa [hval]
  have h_ode : ∀ t : ℝ,
      fderiv ℝ f₂ (γ t) (puncturedPlaneField₁ (γ t)) + 2 * f₂ (γ t) = 0 := by
    intro t
    let p := γ t
    have hp : p ≠ 0 := hγ_ne t
    have hf₁_at : DifferentiableAt ℝ f₁ p :=
      (hf₁_diff p hp).differentiableAt (hS_open.mem_nhds hp)
    have hf₂_at : DifferentiableAt ℝ f₂ p :=
      (hf₂_diff p hp).differentiableAt (hS_open.mem_nhds hp)
    have hX₁_at : DifferentiableAt ℝ puncturedPlaneField₁ p :=
      (contDiff_puncturedPlaneField₁.differentiable (by simp)) p
    have hX₂_at : DifferentiableAt ℝ puncturedPlaneField₂ p :=
      (contDiff_puncturedPlaneField₂.differentiable (by simp)) p
    have hbr := hcomm p hp
    rw [lieBracket_smul_left hf₁_at hX₁_at,
      lieBracket_smul_right hf₂_at hX₂_at,
      puncturedPlane_lieBracket_eq p] at hbr
    have hcomb : (-fderiv ℝ f₁ p (f₂ p • puncturedPlaneField₂ p)) • puncturedPlaneField₁ p +
        (f₁ p * (fderiv ℝ f₂ p (puncturedPlaneField₁ p) +
          2 * (p.1 ^ 2 + p.2 ^ 2) * f₂ p)) • puncturedPlaneField₂ p = 0 := by
      rw [← hbr]
      simp only [smul_add, smul_smul]
      module
    have h_ind := Fintype.linearIndependent_iff.1 (linearIndependent_puncturedPlane hp)
      ![-fderiv ℝ f₁ p (f₂ p • puncturedPlaneField₂ p),
        f₁ p * (fderiv ℝ f₂ p (puncturedPlaneField₁ p) + 2 * (p.1 ^ 2 + p.2 ^ 2) * f₂ p)]
    have hsum : (∑ i : Fin 2,
        ![-fderiv ℝ f₁ p (f₂ p • puncturedPlaneField₂ p),
          f₁ p * (fderiv ℝ f₂ p (puncturedPlaneField₁ p) +
            2 * (p.1 ^ 2 + p.2 ^ 2) * f₂ p)] i •
          ![puncturedPlaneField₁ p, puncturedPlaneField₂ p] i) = 0 := by
      simpa [Fin.sum_univ_two] using hcomb
    have hcoeff := h_ind hsum 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_eq_zero] at hcoeff
    have hzero := hcoeff.resolve_left (hf₁_ne p hp)
    have hsq : p.1 ^ 2 + p.2 ^ 2 = 1 := by
      simp [p, γ]
    simpa [hsq] using hzero
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (2 * t) * f₂ (γ t)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      simpa [mul_comm] using h2s.exp
    have hf₂_at : DifferentiableAt ℝ f₂ (γ t) :=
      (hf₂_diff (γ t) (hγ_ne t)).differentiableAt (hS_open.mem_nhds (hγ_ne t))
    have hf₂γ : HasDerivAt (fun s : ℝ ↦ f₂ (γ s))
        (fderiv ℝ f₂ (γ t) (puncturedPlaneField₁ (γ t))) t :=
      hf₂_at.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hmul := hexp.mul hf₂γ
    have h0 : (2 * Real.exp (2 * t)) * f₂ (γ t) +
        Real.exp (2 * t) * fderiv ℝ f₂ (γ t) (puncturedPlaneField₁ (γ t)) = 0 := by
      have heq := h_ode t
      linarith [mul_eq_zero_of_right (Real.exp (2 * t)) heq]
    convert hmul using 1
    exact h0.symm
  have hψ_diff : Differentiable ℝ ψ := fun t ↦ (hψ_deriv t).differentiableAt
  have hψ_const := is_const_of_deriv_eq_zero hψ_diff (fun t ↦ (hψ_deriv t).deriv)
  have h2pi := hψ_const (2 * Real.pi) 0
  have hγ2pi : γ (2 * Real.pi) = (1, 0) := by
    simp [γ, Real.cos_two_pi, Real.sin_two_pi]
  have hγ0 : γ 0 = (1, 0) := by
    simp [γ]
  have h10 : ((1 : ℝ), (0 : ℝ)) ≠ 0 := by simp
  simp only [ψ, hγ2pi, hγ0, mul_zero, Real.exp_zero, one_mul] at h2pi
  have hexp_eq : Real.exp (2 * (2 * Real.pi)) = 1 :=
    mul_right_cancel₀ (hf₂_ne (1, 0) h10) (h2pi.trans (one_mul _).symm)
  have hexp_gt : 1 < Real.exp (2 * (2 * Real.pi)) := by
    rw [Real.one_lt_exp_iff]
    positivity
  linarith

end PuncturedPlaneCounterexample

end VectorField

end
