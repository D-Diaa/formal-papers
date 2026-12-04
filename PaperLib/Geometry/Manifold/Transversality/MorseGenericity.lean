/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Calculus.Morse.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Generic Nondegeneracy for Parametric Families of Smooth Functions

This module establishes the parametric Morse genericity theorem (Morse and Cairns, *Critical Point
Theory in Global Analysis and Differential Topology*, Theorem 6.3): for a `C²` function
`U : E × P → ℝ` on an open subset `W ⊆ E × P` of finite-dimensional real normed spaces, if the
total Fréchet derivative of the fiber differential `(x, a) ↦ fderiv ℝ (fun y ↦ U (y, a)) x` is
surjective onto `E →L[ℝ] ℝ` at every parameter-dependent critical point `(x, a) ∈ W`, then for
additive-Haar-almost every parameter `a : P`, every critical point `x` of `y ↦ U (y, a)` with
`(x, a) ∈ W` is nondegenerate. All results in this module are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Manifold.ae_hasNondegenerateCriticalPointsOn_parametric`: for `ν`-almost every parameter `a : P`,
  `y ↦ U (y, a)` has only nondegenerate critical points on `{x | (x, a) ∈ W}` whenever the total
  differential of `(x, a) ↦ fderiv ℝ (fun y ↦ U (y, a)) x` is surjective at every critical point in
  `W`.
- `Manifold.ae_forall_isInvertible_fderiv_fderiv_parametric`: explicit second-derivative
  invertibility corollary of `Manifold.ae_hasNondegenerateCriticalPointsOn_parametric`.
- `Manifold.surjective_fderiv_param_of_basis_matrixRank` and
  `Manifold.surjective_fderiv_param_of_matrixRank`: bridge full row rank `d` of the `d × (d + δ)`
  mixed Hessian block matrix relative to finite bases (and on
  `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ)`) to surjectivity of the total differential
  of `(x, a) ↦ fderiv ℝ (fun y ↦ U (y, a)) x`.
- `Manifold.ae_hasNondegenerateCriticalPointsOn_parametric_of_matrixRank` and
  `Manifold.ae_hasNondegenerateCriticalPointsOn_parametric_pi_of_matrixRank`: coordinate
  matrix-rank corollaries on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ)` and
  `(Fin d → ℝ) × (Fin δ → ℝ)`.
- `Manifold.surjective_fderiv_param_half_norm_sq`,
  `Manifold.hasNondegenerateCriticalPointsOn_half_norm_sq`, and
  `Manifold.ae_hasNondegenerateCriticalPointsOn_half_norm_sq`: non-vacuity verification on the
  quadratic family `U (x, a) = (1 / 2) * ‖x - a‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`.

## References

- M. Morse and S. S. Cairns, *Critical Point Theory in Global Analysis and Differential
  Topology*, Academic Press, New York–London, 1969, Theorem 6.3, ISBN 978-0-12-507650-0.
- J. Milnor, *Morse Theory*, Princeton University Press, 1963, `doi:10.1515/9781400881802`.
- V. Guillemin and A. Pollack, *Differential Topology*, American Mathematical Society, 2010,
  `doi:10.1090/chel/370`.
- A. Sard, *The measure of the critical values of differentiable maps*, Bull. Amer. Math. Soc.
  **48** (1942), 883–890, `doi:10.1090/s0002-9904-1942-07811-6`.

## Tags

Morse theory, generic nondegeneracy, parametric transversality, Sard theorem
-/

public section

namespace Manifold

open Filter Function MeasureTheory MeasureTheory.Measure Module Set Topology
open scoped ContDiff InnerProductSpace Topology

/-! ### Local implicit-function parameterization and parametric Morse genericity -/

section Parametric

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- For `U : E × P → ℝ` of class `C²` on an open set `W`, the fiber Fréchet derivative
`z ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1` is `C¹` at every point of `W`. -/
private theorem contDiffAt_fiberFDeriv {W : Set (E × P)} (hW : IsOpen W)
    {U : E × P → ℝ} (hU : ContDiffOn ℝ 2 U W) {z₀ : E × P} (hz₀ : z₀ ∈ W) :
    ContDiffAt ℝ 1 (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) z₀ := by
  have hU_at : ContDiffAt ℝ 2 U z₀ := hU.contDiffAt (hW.mem_nhds hz₀)
  have hcomp :
      ContDiffAt ℝ 2 (Function.uncurry fun (z : E × P) (y : E) ↦ U (y, z.2)) (z₀, z₀.1) := by
    have hmap : ContDiff ℝ 2 (fun p : (E × P) × E ↦ (p.2, p.1.2)) :=
      contDiff_snd.prodMk contDiff_fst.snd
    exact hU_at.comp (z₀, z₀.1) hmap.contDiffAt
  exact ContDiffAt.fderiv (f := fun z : E × P ↦ fun y : E ↦ U (y, z.2)) (g := Prod.fst)
    hcomp contDiffAt_fst (by norm_num)

/-- Restricting the total derivative of `z ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1` at `(x, a)` to
the first factor `E × {0}` recovers the fiber second derivative
`fderiv ℝ (fderiv ℝ fun y ↦ U (y, a)) x`. -/
private theorem fderiv_fderiv_fiber_eq_comp_inl {U : E × P → ℝ} {x : E} {a : P}
    (hΦ : DifferentiableAt ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a)) :
    fderiv ℝ (fderiv ℝ fun y ↦ U (y, a)) x =
      (fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a)).comp
        (ContinuousLinearMap.inl ℝ E P) := by
  have hcomp : (fderiv ℝ fun y ↦ U (y, a)) =
      (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) ∘ fun y ↦ (y, a) := rfl
  rw [hcomp, fderiv_comp x hΦ (hasFDerivAt_prodMk_left x a).differentiableAt,
    (hasFDerivAt_prodMk_left x a).fderiv]

/-- For a surjective continuous linear map `L : E × P →L[ℝ] E →L[ℝ] ℝ`, its kernel has
dimension `finrank ℝ P`. -/
private theorem finrank_ker_eq_of_surjective_dual
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    {L : E × P →L[ℝ] (E →L[ℝ] ℝ)} (hsurj : Surjective L) :
    finrank ℝ (LinearMap.ker L.toLinearMap) = finrank ℝ P := by
  have hrk := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  have hrange : finrank ℝ (LinearMap.range L.toLinearMap) = finrank ℝ E := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, ContinuousLinearMap.dual_finrank_eq]
  rw [hrange, Module.finrank_prod] at hrk
  omega

/-- Along any complementary subspace `V` to `ker L` for a surjective continuous linear map
`L : E →L[ℝ] F` on finite-dimensional `E`, the induced map on `0 × V` is invertible. -/
private theorem isInvertible_comp_inr_of_isCompl {G F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : G →L[ℝ] F} (hsurj : Surjective L)
    {V : Submodule ℝ G} (hcompl : IsCompl (LinearMap.ker L.toLinearMap) V) :
    ((L.comp ((LinearMap.ker L.toLinearMap).prodEquivOfIsCompl V
      hcompl).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        ContinuousLinearMap.inr ℝ (LinearMap.ker L.toLinearMap) V).IsInvertible := by
  let K := LinearMap.ker L.toLinearMap
  let e := (K.prodEquivOfIsCompl V hcompl).toContinuousLinearEquiv
  have hcomp_eq :
      (L.comp e.toContinuousLinearMap) ∘L ContinuousLinearMap.inr ℝ K V = L.comp V.subtypeL := by
    ext v
    change L (((0 : K) : G) + (v : G)) = L (v : G)
    simp
  rw [hcomp_eq]
  have hbij : Bijective (L.comp V.subtypeL).toLinearMap := by
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun y ↦ ?_⟩
    · have hsub : (v₁ : G) - (v₂ : G) ∈ K := by
        simpa [K, sub_eq_zero] using hv
      have hzero : (v₁ : G) - (v₂ : G) = 0 :=
        (Submodule.disjoint_def.1 hcompl.disjoint) _ hsub (V.sub_mem v₁.2 v₂.2)
      exact Subtype.ext (sub_eq_zero.1 hzero)
    · obtain ⟨w, rfl⟩ := hsurj y
      obtain ⟨k, v, hk, hv, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hcompl.codisjoint w
      have hk0 : L k = 0 := hk
      exact ⟨⟨v, hv⟩, by simp [map_add, hk0]⟩
  exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩

/-- Linear-algebra bridge for parametric nondegeneracy: if `L : E × P →L[ℝ] E →L[ℝ] ℝ` is
surjective and `Dγ : H →L[ℝ] E × P` satisfies `L ∘ Dγ = 0` with `snd ∘ Dγ` surjective onto `P`,
then the partial map `L ∘ inl : E →L[ℝ] E →L[ℝ] ℝ` is invertible. -/
private theorem isInvertible_comp_inl_of_surjective_snd {H : Type*}
    [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : E × P →L[ℝ] (E →L[ℝ] ℝ)} {Dγ : H →L[ℝ] E × P}
    (hL : Surjective L) (hcomp : L.comp Dγ = 0)
    (hsnd : Surjective ((ContinuousLinearMap.snd ℝ E P).comp Dγ)) :
    (L.comp (ContinuousLinearMap.inl ℝ E P)).IsInvertible := by
  refine ContinuousLinearMap.isInvertible_of_surjective fun φ ↦ ?_
  obtain ⟨⟨δx₁, δa⟩, hδ₁⟩ := hL φ
  obtain ⟨w, hw⟩ := hsnd δa
  refine ⟨δx₁ - (Dγ w).1, ?_⟩
  have hdiff : (δx₁ - (Dγ w).1, (0 : P)) = (δx₁, δa) - Dγ w := by
    ext <;> simp [← hw]
  have hker : L (Dγ w) = 0 := DFunLike.congr_fun hcomp w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    hdiff, map_sub, hδ₁, hker, sub_zero]

/-- Local implicit-function and Sard step: around any critical point `z₀ ∈ W` where the total
derivative of `Φ (x, a) = fderiv ℝ (fun y ↦ U (y, a)) x` is surjective, there exist an open
neighborhood `O ⊆ W` of `z₀` and a `ν`-null set `N ⊆ P` capturing all parameters `a` for which
some `(x, a) ∈ O` is a degenerate critical point of `y ↦ U (y, a)`. -/
private theorem exists_local_null_bad_params [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure]
    {W : Set (E × P)} (hW : IsOpen W) {U : E × P → ℝ} (hU : ContDiffOn ℝ 2 U W)
    (hsurj : ∀ ⦃x : E⦄ ⦃a : P⦄, (x, a) ∈ W → fderiv ℝ (fun y ↦ U (y, a)) x = 0 →
      Surjective (fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a)))
    {z₀ : E × P} (hz₀ : z₀ ∈ W)
    (hΦz₀ : fderiv ℝ (fun y ↦ U (y, z₀.2)) z₀.1 = 0) :
    ∃ (O : Set (E × P)) (N : Set P), IsOpen O ∧ z₀ ∈ O ∧ O ⊆ W ∧ ν N = 0 ∧
      ∀ (x : E) (a : P), (x, a) ∈ O → fderiv ℝ (fun y ↦ U (y, a)) x = 0 →
        ¬ (fderiv ℝ (fderiv ℝ fun y ↦ U (y, a)) x).IsInvertible → a ∈ N := by
  borelize (E × P)
  let Φ : E × P → (E →L[ℝ] ℝ) := fun z ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1
  let L : E × P →L[ℝ] (E →L[ℝ] ℝ) := fderiv ℝ Φ z₀
  have hsurj₀ : Surjective L := hsurj hz₀ hΦz₀
  -- Step 1: Split `E × P = K ⊕ V` along `K = ker L` and verify invertibility along `V`.
  let K : Submodule ℝ (E × P) := LinearMap.ker L.toLinearMap
  obtain ⟨V, hcompl⟩ := Submodule.exists_isCompl K
  have hK_finrank : finrank ℝ K = finrank ℝ P := finrank_ker_eq_of_surjective_dual hsurj₀
  let e : (↥K × ↥V) ≃L[ℝ] E × P := (K.prodEquivOfIsCompl V hcompl).toContinuousLinearEquiv
  let u₀ : ↥K × ↥V := e.symm z₀
  have heu₀ : e u₀ = z₀ := e.apply_symm_apply z₀
  have hΦ_diff : ∀ z ∈ W, DifferentiableAt ℝ Φ z := fun z hz ↦
    (contDiffAt_fiberFDeriv hW hU hz).differentiableAt one_ne_zero
  have hΦe_cd : ContDiffOn ℝ 1 (Φ ∘ e) (e ⁻¹' W) := fun q hq ↦
    ((contDiffAt_fiberFDeriv hW hU hq).comp q e.contDiff.contDiffAt).contDiffWithinAt
  have heW_open : IsOpen (e ⁻¹' W) := hW.preimage e.continuous
  have hu₀_mem : u₀ ∈ e ⁻¹' W := by
    change e u₀ ∈ W
    rwa [heu₀]
  have hLV_inv :
      ((fderiv ℝ (Φ ∘ e) u₀) ∘L ContinuousLinearMap.inr ℝ K V).IsInvertible := by
    have hfderiv_comp : fderiv ℝ (Φ ∘ e) u₀ = L.comp (e : (↥K × ↥V) →L[ℝ] E × P) := by
      rw [fderiv_comp u₀ (hΦ_diff (e u₀) hu₀_mem) e.differentiableAt, e.fderiv, heu₀]
    rw [hfderiv_comp]
    exact isInvertible_comp_inr_of_isCompl hsurj₀ hcompl
  -- Step 2: Apply the `C¹` implicit function theorem and extract an open product box `B_H ×ˢ B_V`.
  obtain ⟨U_H, hUH_open, hu₀1_mem, hψ_cd⟩ :=
    hΦe_cd.exists_isOpen_contDiffOn_implicitFunction heW_open hu₀_mem one_ne_zero hLV_inv
  set ψ : ↥K → ↥V :=
    (hΦe_cd.contDiffAt (heW_open.mem_nhds hu₀_mem)).implicitFunction one_ne_zero hLV_inv
  have hψ_self : ψ u₀.1 = u₀.2 :=
    (hΦe_cd.contDiffAt (heW_open.mem_nhds hu₀_mem)).implicitFunction_apply_self one_ne_zero hLV_inv
  have hΦz₀' : Φ z₀ = 0 := hΦz₀
  have hev_iff : ∀ᶠ q in 𝓝 u₀, Φ (e q) = 0 ↔ ψ q.1 = q.2 := by
    have h :=
      (hΦe_cd.contDiffAt (heW_open.mem_nhds hu₀_mem)).eventually_apply_eq_iff_implicitFunction
        one_ne_zero hLV_inv
    simpa only [Function.comp_apply, heu₀, hΦz₀'] using h
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_iff
  obtain ⟨pH, hpH, pV, hpV, hpHV⟩ := hev_iff
  obtain ⟨W_H, hWH_sub, hWH_open, hu₀1_WH⟩ := eventually_nhds_iff.1 hpH
  obtain ⟨W_V, hWV_sub, hWV_open, hu₀2_WV⟩ := eventually_nhds_iff.1 hpV
  obtain ⟨C_H, C_V, hCH_open, hCV_open, hu₀1_CH, hu₀2_CV, hCHCV_sub⟩ :=
    isOpen_prod_iff.1 heW_open u₀.1 u₀.2 hu₀_mem
  let B_V : Set ↥V := W_V ∩ C_V
  have hBV_open : IsOpen B_V := hWV_open.inter hCV_open
  have hu₀2_BV : u₀.2 ∈ B_V := ⟨hu₀2_WV, hu₀2_CV⟩
  have hψ_cont : ContinuousAt ψ u₀.1 :=
    (hψ_cd.contDiffAt (hUH_open.mem_nhds hu₀1_mem)).continuousAt
  obtain ⟨A_H, hAH_sub, hAH_open, hu₀1_AH⟩ :=
    eventually_nhds_iff.1 (hψ_cont.preimage_mem_nhds (hBV_open.mem_nhds (by rwa [hψ_self])))
  let B_H : Set ↥K := U_H ∩ W_H ∩ C_H ∩ A_H
  have hBH_open : IsOpen B_H := ((hUH_open.inter hWH_open).inter hCH_open).inter hAH_open
  have hu₀1_BH : u₀.1 ∈ B_H := ⟨⟨⟨hu₀1_mem, hu₀1_WH⟩, hu₀1_CH⟩, hu₀1_AH⟩
  have hbox_sub : B_H ×ˢ B_V ⊆ e ⁻¹' W := fun _ hq ↦ hCHCV_sub ⟨hq.1.1.2, hq.2.2⟩
  have hbox_iff : ∀ h ∈ B_H, ∀ v ∈ B_V, Φ (e (h, v)) = 0 ↔ ψ h = v := fun h hh v hv ↦
    hpHV (hWH_sub h hh.1.1.2) (hWV_sub v hv.1)
  have hψ_maps : ∀ h ∈ B_H, ψ h ∈ B_V := fun h hh ↦ hAH_sub h hh.2
  -- Step 3: Apply equal-dimensional Sard to the `C¹` parameter projection `π : K → P`.
  let γ : ↥K → E × P := fun h ↦ e (h, ψ h)
  let π : ↥K → P := fun h ↦ (γ h).2
  have hψ_diff : ∀ h ∈ B_H, DifferentiableAt ℝ ψ h := fun h hh ↦
    (hψ_cd.contDiffAt (hUH_open.mem_nhds hh.1.1.1)).differentiableAt one_ne_zero
  have hγ_diff : ∀ h ∈ B_H, DifferentiableAt ℝ γ h := fun h hh ↦
    e.differentiableAt.comp h (differentiableAt_id.prodMk (hψ_diff h hh))
  have hπ_diff : ∀ h ∈ B_H, DifferentiableAt ℝ π h := fun h hh ↦
    (ContinuousLinearMap.snd ℝ E P).differentiableAt.comp h (hγ_diff h hh)
  borelize ↥K
  let N : Set P := π '' {h ∈ B_H | ¬ Surjective (fderiv ℝ π h)}
  have hN_null : ν N = 0 :=
    TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin ν hK_finrank
      (fun h hh ↦ (hπ_diff h hh.1).hasFDerivAt.hasFDerivWithinAt) (fun _ hh ↦ hh.2)
  let O : Set (E × P) := e.symm ⁻¹' (B_H ×ˢ B_V)
  have hO_open : IsOpen O := (hBH_open.prod hBV_open).preimage e.symm.continuous
  have hO_sub : O ⊆ W := fun z hz ↦ by
    have hzW : e (e.symm z) ∈ W := hbox_sub hz
    rwa [e.apply_symm_apply] at hzW
  refine ⟨O, N, hO_open, ⟨hu₀1_BH, hu₀2_BV⟩, hO_sub, hN_null, ?_⟩
  -- Step 4: Degenerate critical points in `O` must project to critical values of `π`.
  intro x a hxaO hΦxa hnotinv
  set h : ↥K := (e.symm (x, a)).1
  set v : ↥V := (e.symm (x, a)).2
  have hh_BH : h ∈ B_H := hxaO.1
  have hehv : e (h, v) = (x, a) := e.apply_symm_apply (x, a)
  have hψh_eq_v : ψ h = v := (hbox_iff h hh_BH v hxaO.2).1 (by rwa [hehv])
  have hγh : γ h = (x, a) := by simp only [γ, hψh_eq_v, hehv]
  have hπh : π h = a := by simp only [π, hγh]
  refine ⟨h, ⟨hh_BH, fun hπ_surj ↦ hnotinv ?_⟩, hπh⟩
  have hΦγ_ev : (Φ ∘ γ) =ᶠ[𝓝 h] fun _ : ↥K ↦ (0 : E →L[ℝ] ℝ) := by
    filter_upwards [hBH_open.mem_nhds hh_BH] with k hk
    exact (hbox_iff k hk (ψ k) (hψ_maps k hk)).2 rfl
  have hxa_W : (x, a) ∈ W := hO_sub hxaO
  have hΦ_diff_xa : DifferentiableAt ℝ Φ (x, a) := hΦ_diff (x, a) hxa_W
  have hcomp_zero : (fderiv ℝ Φ (x, a)).comp (fderiv ℝ γ h) = 0 := by
    have h1 : fderiv ℝ (Φ ∘ γ) h = fderiv ℝ (fun _ : ↥K ↦ (0 : E →L[ℝ] ℝ)) h := hΦγ_ev.fderiv_eq
    rw [fderiv_comp h (by simpa only [hγh] using hΦ_diff_xa) (hγ_diff h hh_BH), hγh,
      fderiv_const_apply] at h1
    exact h1
  have hDπ_eq : fderiv ℝ π h = (ContinuousLinearMap.snd ℝ E P).comp (fderiv ℝ γ h) := by
    have hπ_comp : π = (ContinuousLinearMap.snd ℝ E P) ∘ γ := rfl
    rw [hπ_comp, fderiv_comp h (ContinuousLinearMap.snd ℝ E P).differentiableAt (hγ_diff h hh_BH),
      ContinuousLinearMap.fderiv]
  rw [fderiv_fderiv_fiber_eq_comp_inl hΦ_diff_xa]
  exact isInvertible_comp_inl_of_surjective_snd (hsurj hxa_W hΦxa) hcomp_zero (hDπ_eq ▸ hπ_surj)

/-- **Parametric Morse Genericity Theorem.** Let `E` and `P` be finite-dimensional real normed
spaces, `ν` an additive Haar measure on `P`, `W ⊆ E × P` an open set, and `U : E × P → ℝ` a `C²`
function on `W`. Suppose that at every parameter-dependent critical point `(x, a) ∈ W` (meaning
`fderiv ℝ (fun y ↦ U (y, a)) x = 0`), the total Fréchet derivative of the fiber differential
`(x, a) ↦ fderiv ℝ (fun y ↦ U (y, a)) x` is surjective onto `E →L[ℝ] ℝ`. Then for `ν`-almost
every parameter `a : P`, every critical point `x` of `y ↦ U (y, a)` with `(x, a) ∈ W` is
nondegenerate. -/
theorem ae_hasNondegenerateCriticalPointsOn_parametric
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure]
    {W : Set (E × P)} (hW : IsOpen W) {U : E × P → ℝ} (hU : ContDiffOn ℝ 2 U W)
    (hsurj : ∀ ⦃x : E⦄ ⦃a : P⦄, (x, a) ∈ W → fderiv ℝ (fun y ↦ U (y, a)) x = 0 →
      Surjective (fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a))) :
    ∀ᵐ a ∂ν, TauCeti.HasNondegenerateCriticalPointsOn (fun y ↦ U (y, a)) {x | (x, a) ∈ W} := by
  -- Step 1: Cover the critical locus `S ⊆ W` by countably many local Sard neighborhoods `O z`.
  let S : Set (E × P) := {z ∈ W | fderiv ℝ (fun y ↦ U (y, z.2)) z.1 = 0}
  choose O N hO_open hzO _ hN_null hbad using
    fun z : S ↦ exists_local_null_bad_params ν hW hU hsurj z.2.1 z.2.2
  obtain ⟨T, hT_count, hT_union⟩ := TopologicalSpace.isOpen_iUnion_countable O hO_open
  have hS_cover : S ⊆ ⋃ z ∈ T, O z := by
    rw [hT_union]
    exact fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hzO ⟨z, hz⟩⟩
  -- Step 2: Every bad parameter falls into the countable `ν`-null union `⋃ z ∈ T, N z`.
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ z ∈ T, N z) (fun a ha ↦ ?_)
    ((measure_biUnion_null_iff hT_count).2 fun z _ ↦ hN_null z)
  have hnot : ¬ ∀ ⦃x : E⦄, (x, a) ∈ W → fderiv ℝ (fun y ↦ U (y, a)) x = 0 →
      TauCeti.IsNondegenerateCriticalPoint (fun y ↦ U (y, a)) x :=
    fun h ↦ ha (TauCeti.hasNondegenerateCriticalPointsOn_iff.2 h)
  push Not at hnot
  obtain ⟨x, hxaW, hcrit, hnot_nd⟩ := hnot
  have hcd_x : ContDiffAt ℝ 2 (fun y : E ↦ U (y, a)) x :=
    (hU.contDiffAt (hW.mem_nhds hxaW)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hnot_inv : ¬ (fderiv ℝ (fderiv ℝ fun y ↦ U (y, a)) x).IsInvertible := fun hinv ↦
    hnot_nd ⟨hcd_x, hcrit, hinv⟩
  obtain ⟨z, hzT, hxa_Oz⟩ := mem_iUnion₂.1 (hS_cover ⟨hxaW, hcrit⟩)
  exact mem_iUnion₂.2 ⟨z, hzT, hbad z x a hxa_Oz hcrit hnot_inv⟩

/-- Explicit second-derivative invertibility formulation of
`Manifold.ae_hasNondegenerateCriticalPointsOn_parametric`: for `ν`-almost every `a : P`, at every
critical point `x` with `(x, a) ∈ W`, the second derivative `fderiv ℝ (fderiv ℝ fun y ↦ U (y, a)) x`
is invertible. -/
theorem ae_forall_isInvertible_fderiv_fderiv_parametric
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure]
    {W : Set (E × P)} (hW : IsOpen W) {U : E × P → ℝ} (hU : ContDiffOn ℝ 2 U W)
    (hsurj : ∀ ⦃x : E⦄ ⦃a : P⦄, (x, a) ∈ W → fderiv ℝ (fun y ↦ U (y, a)) x = 0 →
      Surjective (fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a))) :
    ∀ᵐ a ∂ν, ∀ x : E, (x, a) ∈ W → fderiv ℝ (fun y ↦ U (y, a)) x = 0 →
      (fderiv ℝ (fderiv ℝ fun y ↦ U (y, a)) x).IsInvertible := by
  filter_upwards [ae_hasNondegenerateCriticalPointsOn_parametric ν hW hU hsurj] with
    a ha x hxa hcrit
  exact (TauCeti.hasNondegenerateCriticalPointsOn_iff.1 ha hxa hcrit).isInvertible

end Parametric

/-! ### Coordinate matrix-rank criteria on `EuclideanSpace` and `Fin d → ℝ` -/

section MatrixRank

/-- Unified basis matrix-rank surjectivity bridge: if the `d × (d + δ)` mixed Hessian block matrix
of `U` at `(x, a)` relative to finite bases `bE` and `bP` has row rank `d`, then the total Fréchet
derivative of `(x, a) ↦ fderiv ℝ (fun y ↦ U (y, a)) x` at `(x, a)` is surjective. -/
theorem surjective_fderiv_param_of_basis_matrixRank {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {d δ : ℕ} (bE : Module.Basis (Fin d) ℝ E) (bP : Module.Basis (Fin δ) ℝ P)
    {U : E × P → ℝ} {x : E} {a : P}
    (hΦ : DifferentiableAt ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a))
    (hrank : (Matrix.of fun (i : Fin d) (j : Fin d ⊕ Fin δ) ↦
      fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (bE i)) (x, a)
        (Sum.elim (fun i' ↦ (bE i', 0)) (fun k ↦ (0, bP k)) j)).rank = d) :
    Surjective (fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a)) := by
  let dir : Fin d ⊕ Fin δ → E × P :=
    Sum.elim (fun i' ↦ (bE i', 0)) (fun k ↦ (0, bP k))
  let M : Matrix (Fin d) (Fin d ⊕ Fin δ) ℝ := Matrix.of fun i j ↦
    fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (bE i)) (x, a) (dir j)
  have hM_surj : Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.2 (by simpa using hrank)
  have hentry : ∀ (i : Fin d) (v : E × P),
      fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (bE i)) (x, a) v =
        (fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a) v) (bE i) := by
    intro i v
    have hcomp : (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (bE i)) =
        (ContinuousLinearMap.apply ℝ ℝ (bE i)) ∘
          fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1 := rfl
    rw [hcomp, fderiv_comp (x, a)
      (ContinuousLinearMap.apply ℝ ℝ (bE i)).differentiableAt hΦ, ContinuousLinearMap.fderiv]
    rfl
  intro φ
  obtain ⟨c, hc⟩ := hM_surj (fun i ↦ φ (bE i))
  refine ⟨∑ j : Fin d ⊕ Fin δ, c j • dir j, ?_⟩
  ext w
  rw [← bE.sum_repr w,
    _root_.map_sum (fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a) _),
    _root_.map_sum φ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  have hmul : (M.mulVec c) i = φ (bE i) := congrFun hc i
  rw [← hmul, Matrix.mulVec, dotProduct,
    _root_.map_sum (fderiv ℝ (fun z : E × P ↦ fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a))]
  simp only [sum_apply, map_smul, smul_apply, smul_eq_mul, M, Matrix.of_apply, hentry,
    mul_comm (c _)]

/-- On `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ)`, if the `d × (d + δ)` mixed Hessian
block matrix of `U` at `(x, a)` has row rank `d`, then the total Fréchet derivative of
`(x, a) ↦ fderiv ℝ (fun y ↦ U (y, a)) x` at `(x, a)` is surjective. -/
theorem surjective_fderiv_param_of_matrixRank {d δ : ℕ}
    {U : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {a : EuclideanSpace ℝ (Fin δ)}
    (hΦ : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ) ↦
        fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a))
    (hrank : (Matrix.of fun (i : Fin d) (j : Fin d ⊕ Fin δ) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ) ↦
        fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (EuclideanSpace.single i 1)) (x, a)
        (Sum.elim (fun i' ↦ (EuclideanSpace.single i' 1, 0))
          (fun k ↦ (0, EuclideanSpace.single k 1)) j)).rank = d) :
    Surjective (fderiv ℝ
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ) ↦
        fderiv ℝ (fun y ↦ U (y, z.2)) z.1) (x, a)) :=
  surjective_fderiv_param_of_basis_matrixRank
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin δ) ℝ).toBasis
    hΦ (by simpa [EuclideanSpace.basisFun_apply] using hrank)

/-- **Coordinate Matrix-Rank Corollary (`EuclideanSpace`).** If `U` is `C²` on an open set
`W ⊆ EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ)` and the `d × (d + δ)` mixed Hessian
block matrix has row rank `d` at every critical point `(x, a) ∈ W`, then for `ν`-almost every
parameter `a`, every critical point `x` of `y ↦ U (y, a)` with `(x, a) ∈ W` is nondegenerate. -/
theorem ae_hasNondegenerateCriticalPointsOn_parametric_of_matrixRank {d δ : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin δ))] [BorelSpace (EuclideanSpace ℝ (Fin δ))]
    (ν : Measure (EuclideanSpace ℝ (Fin δ))) [ν.IsAddHaarMeasure]
    {W : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ))} (hW : IsOpen W)
    {U : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ) → ℝ} (hU : ContDiffOn ℝ 2 U W)
    (hrank : ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄ ⦃a : EuclideanSpace ℝ (Fin δ)⦄,
      (x, a) ∈ W → fderiv ℝ (fun y ↦ U (y, a)) x = 0 →
      (Matrix.of fun (i : Fin d) (j : Fin d ⊕ Fin δ) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin δ) ↦
          fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (EuclideanSpace.single i 1)) (x, a)
          (Sum.elim (fun i' ↦ (EuclideanSpace.single i' 1, 0))
            (fun k ↦ (0, EuclideanSpace.single k 1)) j)).rank = d) :
    ∀ᵐ a ∂ν, TauCeti.HasNondegenerateCriticalPointsOn (fun y ↦ U (y, a)) {x | (x, a) ∈ W} :=
  ae_hasNondegenerateCriticalPointsOn_parametric ν hW hU fun _ _ hxa hcrit ↦
    surjective_fderiv_param_of_matrixRank
      ((contDiffAt_fiberFDeriv hW hU hxa).differentiableAt one_ne_zero) (hrank hxa hcrit)

/-- **Coordinate Matrix-Rank Corollary (`Fin d → ℝ`).** Coordinate formulation of
`Manifold.ae_hasNondegenerateCriticalPointsOn_parametric_of_matrixRank` on
`(Fin d → ℝ) × (Fin δ → ℝ)` using standard basis vectors `Pi.single`. -/
theorem ae_hasNondegenerateCriticalPointsOn_parametric_pi_of_matrixRank {d δ : ℕ}
    (ν : Measure (Fin δ → ℝ)) [ν.IsAddHaarMeasure]
    {W : Set ((Fin d → ℝ) × (Fin δ → ℝ))} (hW : IsOpen W)
    {U : (Fin d → ℝ) × (Fin δ → ℝ) → ℝ} (hU : ContDiffOn ℝ 2 U W)
    (hrank : ∀ ⦃x : Fin d → ℝ⦄ ⦃a : Fin δ → ℝ⦄,
      (x, a) ∈ W → fderiv ℝ (fun y ↦ U (y, a)) x = 0 →
      (Matrix.of fun (i : Fin d) (j : Fin d ⊕ Fin δ) ↦
        fderiv ℝ (fun z : (Fin d → ℝ) × (Fin δ → ℝ) ↦
          fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (Pi.single i 1)) (x, a)
          (Sum.elim (fun i' ↦ (Pi.single i' 1, 0))
            (fun k ↦ (0, Pi.single k 1)) j)).rank = d) :
    ∀ᵐ a ∂ν, TauCeti.HasNondegenerateCriticalPointsOn (fun y ↦ U (y, a)) {x | (x, a) ∈ W} :=
  ae_hasNondegenerateCriticalPointsOn_parametric ν hW hU fun _ _ hxa hcrit ↦
    surjective_fderiv_param_of_basis_matrixRank (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin δ))
      ((contDiffAt_fiberFDeriv hW hU hxa).differentiableAt one_ne_zero)
      (by simpa using hrank hxa hcrit)

end MatrixRank

/-! ### Non-vacuity benchmark: shifted Euclidean quadratic family -/

section QuadraticBenchmark

/-- On `EuclideanSpace ℝ (Fin d)`, the shifted quadratic family
`U (x, a) = (1 / 2) * ‖x - a‖ ^ 2` has fiber differential `toDual ℝ _ (x - a)`. -/
private theorem fderiv_half_norm_sq_sub (d : ℕ) (x a : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2) x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x - a)) := by
  ext v
  have hinner : (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * ⟪y - a, y - a⟫_ℝ := by
    funext y
    rw [real_inner_self_eq_norm_sq]
  have hd_sub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - a) x :=
    differentiableAt_id.sub_const a
  rw [hinner, fderiv_const_mul (hd_sub.inner ℝ hd_sub), smul_apply,
    fderiv_inner_apply ℝ hd_sub hd_sub]
  have hsub : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - a) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa using (hasFDerivAt_id x).sub_const a |>.fderiv
  rw [hsub, ContinuousLinearMap.id_apply, real_inner_comm (x - a) v, ← two_mul, smul_eq_mul,
    ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
  rfl

/-- **Non-vacuity surjectivity check.** The quadratic family
`U (x, a) = (1 / 2) * ‖x - a‖ ^ 2` on `EuclideanSpace ℝ (Fin d)` has surjective total fiber
differential at every point `(x, a)`. -/
theorem surjective_fderiv_param_half_norm_sq (d : ℕ)
    (x a : EuclideanSpace ℝ (Fin d)) :
    Surjective (fderiv ℝ
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * ‖y - z.2‖ ^ 2) z.1) (x, a)) := by
  let H := EuclideanSpace ℝ (Fin d)
  let T : H × H →L[ℝ] (H →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ H H - ContinuousLinearMap.snd ℝ H H)
  have hfun : (fun z : H × H ↦ fderiv ℝ (fun y : H ↦ (1 / 2 : ℝ) * ‖y - z.2‖ ^ 2) z.1) = T := by
    ext z v
    rw [fderiv_half_norm_sq_sub d z.1 z.2]
    rfl
  rw [hfun, T.fderiv]
  intro φ
  refine ⟨((InnerProductSpace.toDual ℝ H).symm φ, 0), ?_⟩
  simp [T]

/-- For every parameter `a : EuclideanSpace ℝ (Fin d)`, the quadratic function
`y ↦ (1 / 2) * ‖y - a‖ ^ 2` has only nondegenerate critical points on `univ` (namely `y = a`). -/
theorem hasNondegenerateCriticalPointsOn_half_norm_sq (d : ℕ)
    (a : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasNondegenerateCriticalPointsOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2) univ := by
  let H := EuclideanSpace ℝ (Fin d)
  let D : H →L[ℝ] (H →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  refine TauCeti.hasNondegenerateCriticalPointsOn_iff.2 fun x _ hcrit ↦ ?_
  have hcd : ContDiff ℝ 2 (fun y : H ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hfun : (fderiv ℝ (fun y : H ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2)) =
      D ∘ fun y : H ↦ y - a := by
    ext y v
    rw [fderiv_half_norm_sq_sub d y a]
    rfl
  have hd_sub : DifferentiableAt ℝ (fun y : H ↦ y - a) x :=
    differentiableAt_id.sub_const a
  have h2 : fderiv ℝ (fderiv ℝ fun y : H ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2) x = D := by
    rw [hfun, fderiv_comp x D.differentiableAt hd_sub, D.fderiv]
    have hsub : fderiv ℝ (fun y : H ↦ y - a) x = ContinuousLinearMap.id ℝ H := by
      simpa using (hasFDerivAt_id x).sub_const a |>.fderiv
    rw [hsub, ContinuousLinearMap.comp_id]
  refine ⟨hcd.contDiffAt, hcrit, ?_⟩
  rw [h2]
  exact ⟨(InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv, rfl⟩

/-- Almost-everywhere corollary on the quadratic family `U (x, a) = (1 / 2) * ‖x - a‖ ^ 2` via
`Manifold.ae_hasNondegenerateCriticalPointsOn_parametric`. -/
theorem ae_hasNondegenerateCriticalPointsOn_half_norm_sq (d : ℕ)
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [ν.IsAddHaarMeasure] :
    ∀ᵐ a ∂ν, TauCeti.HasNondegenerateCriticalPointsOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2) univ := by
  have hU : ContDiffOn ℝ 2
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2) univ :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_snd))).contDiffOn
  exact ae_hasNondegenerateCriticalPointsOn_parametric ν isOpen_univ hU
    fun x a _ _ ↦ surjective_fderiv_param_half_norm_sq d x a

end QuadraticBenchmark

end Manifold
