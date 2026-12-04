/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Flatness
public import PaperLib.Analysis.Calculus.MalgrangeDivision.FourierCutoffs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Analysis.Calculus.MalgrangeDivision.BorelFlat
import PaperLib.Analysis.Calculus.MalgrangeDivision.FiniteRegDivision
import PaperLib.Analysis.Calculus.MalgrangeDivision.FlatDivision
import PaperLib.Analysis.Calculus.MalgrangeDivision.HadamardFactor
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# General Weierstrass–Malgrange Division and Preparation Theorems

This module unites the finite-regularity Fourier division theorem
(`MalgrangeDivision.exists_finiteReg_fourier_division`), coordinate-free Borel jet realization
(`ContDiffAt.exists_contDiff_hasCompactSupport_iteratedFDeriv_eq`), and flat Weierstrass division
(`MalgrangeDivision.exists_flat_weierstrass_division`) to prove the general $C^\infty$
Weierstrass–Malgrange division and preparation theorems on finite-dimensional real normed spaces,
together with uniform compact-parameter division theorems allowing flat perturbations:

1. **Flatness closure rules** (`isFlatAt_comp_clm`, `isFlatAt_add`, `isFlatAt_sub`,
   `isFlatAt_mul_left`, `isFlatAt_mul_right`, `isFlatAt_fderiv_apply`).
2. **Smooth Weierstrass division** (`malgrange_weierstrass_division_compact`,
   `malgrange_weierstrass_division`): exact division by `weierstrassPolyReal k t a` for smooth
   families near compact parameter sets or single points.
3. **Malgrange preparation and division** (`malgrange_preparation`, `malgrange_division`):
   implicit-function solution for the remainder coefficients `a(x)` using triangular invertibility
   of `D_a R(x_0, 0)`, yielding $F = u \cdot P_k$ and $f = F q + r$.
4. **Compact-parameter Malgrange division with flat perturbations**
   (`malgrange_division_compact_add_flat`, `malgrange_division_compact`): patching unique local
   implicit solutions across compact parameter sets `K` for smooth families perturbed by finite sums
   of flat terms.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MalgrangeDivision.isFlatAt_comp_clm`, `MalgrangeDivision.isFlatAt_add`,
  `MalgrangeDivision.isFlatAt_sub`, `MalgrangeDivision.isFlatAt_mul_left`,
  `MalgrangeDivision.isFlatAt_mul_right`, `MalgrangeDivision.isFlatAt_fderiv_apply`
* `MalgrangeDivision.malgrange_weierstrass_division_compact`,
  `MalgrangeDivision.malgrange_weierstrass_division`
* `MalgrangeDivision.malgrange_preparation`, `MalgrangeDivision.malgrange_division`
* `MalgrangeDivision.malgrange_division_compact_add_flat`,
  `MalgrangeDivision.malgrange_division_compact`
* `MalgrangeDivision.malgrange_preparation_witness`,
  `MalgrangeDivision.malgrange_division_witness`
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology
open scoped ContDiff Real

namespace MalgrangeDivision

/-! ### 1. Flatness Closure Helpers -/

/-- Composition with a continuous linear map preserves `ContDiff.IsFlatAt`. -/
theorem isFlatAt_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} {x₀ : E}
    (L : E →L[ℝ] F) (hf : ContDiff.IsFlatAt f (L x₀)) :
    ContDiff.IsFlatAt (fun x ↦ f (L x)) x₀ := by
  have hf_cd : ContDiffAt ℝ ∞ f (L x₀) := hf.contDiffAt
  have hcomp_cd : ContDiffAt ℝ ∞ (fun x ↦ f (L x)) x₀ :=
    hf_cd.comp x₀ L.contDiff.contDiffAt
  have htf := (ContDiff.isFlatAt_iff_isTaylorFlatAt hf_cd).mp hf
  refine (ContDiff.isFlatAt_iff_isTaylorFlatAt hcomp_cd).mpr
    ((ContDiff.isTaylorFlatAt_iff (fun x ↦ f (L x)) x₀).mpr fun k ↦ ?_)
  have htfk : (fun x ↦ f (L x)) =o[𝓝 x₀] fun x ↦ ‖L x - L x₀‖ ^ k :=
    ((ContDiff.isTaylorFlatAt_iff f (L x₀)).mp htf k).comp_tendsto
      L.continuous.continuousAt.tendsto
  have hpow : (fun x : E ↦ ‖L x - L x₀‖ ^ k) =O[𝓝 x₀] fun x : E ↦ ‖x - x₀‖ ^ k := by
    refine IsBigO.of_bound (‖L‖ ^ k) (Eventually.of_forall fun x ↦ ?_)
    have hnorm : 0 ≤ ‖L x - L x₀‖ ^ k := pow_nonneg (norm_nonneg _) k
    rw [Real.norm_of_nonneg hnorm, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k), ← mul_pow,
      ← map_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) k
  exact htfk.trans_isBigO hpow

/-- Sum of two flat germs at `x₀` is flat at `x₀`. -/
theorem isFlatAt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x₀ : E} (hf : ContDiff.IsFlatAt f x₀) (hg : ContDiff.IsFlatAt g x₀) :
    ContDiff.IsFlatAt (fun x ↦ f x + g x) x₀ := by
  have hcd : ContDiffAt ℝ ∞ (fun x ↦ f x + g x) x₀ := hf.contDiffAt.add hg.contDiffAt
  have htf := (ContDiff.isFlatAt_iff_isTaylorFlatAt hf.contDiffAt).mp hf
  have htg := (ContDiff.isFlatAt_iff_isTaylorFlatAt hg.contDiffAt).mp hg
  refine (ContDiff.isFlatAt_iff_isTaylorFlatAt hcd).mpr
    ((ContDiff.isTaylorFlatAt_iff (fun x ↦ f x + g x) x₀).mpr fun k ↦ ?_)
  exact ((ContDiff.isTaylorFlatAt_iff f x₀).mp htf k).add
    ((ContDiff.isTaylorFlatAt_iff g x₀).mp htg k)

/-- Difference of two flat germs at `x₀` is flat at `x₀`. -/
theorem isFlatAt_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x₀ : E} (hf : ContDiff.IsFlatAt f x₀) (hg : ContDiff.IsFlatAt g x₀) :
    ContDiff.IsFlatAt (fun x ↦ f x - g x) x₀ := by
  have hcd : ContDiffAt ℝ ∞ (fun x ↦ f x - g x) x₀ := hf.contDiffAt.sub hg.contDiffAt
  have htf := (ContDiff.isFlatAt_iff_isTaylorFlatAt hf.contDiffAt).mp hf
  have htg := (ContDiff.isFlatAt_iff_isTaylorFlatAt hg.contDiffAt).mp hg
  refine (ContDiff.isFlatAt_iff_isTaylorFlatAt hcd).mpr
    ((ContDiff.isTaylorFlatAt_iff (fun x ↦ f x - g x) x₀).mpr fun k ↦ ?_)
  exact ((ContDiff.isTaylorFlatAt_iff f x₀).mp htf k).sub
    ((ContDiff.isTaylorFlatAt_iff g x₀).mp htg k)

/-- Product of a `C^∞` germ with a flat germ is flat at `x₀`. -/
theorem isFlatAt_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀) (hg : ContDiff.IsFlatAt g x₀) :
    ContDiff.IsFlatAt (fun x ↦ f x * g x) x₀ := by
  have hcd : ContDiffAt ℝ ∞ (fun x ↦ f x * g x) x₀ := hf.mul hg.contDiffAt
  have hf_bd : f =O[𝓝 x₀] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound (‖f x₀‖ + 1) ?_
    filter_upwards [Metric.tendsto_nhds.mp hf.continuousAt.tendsto 1 zero_lt_one] with x hx
    rw [Real.dist_eq] at hx
    have hle : ‖f x‖ ≤ ‖f x₀‖ + 1 := by
      have htri : |f x| ≤ |f x₀| + |f x - f x₀| := by
        simpa [sub_eq_add_neg] using abs_add_le (f x₀) (f x - f x₀)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    simpa [norm_one, mul_one] using hle
  have htg := (ContDiff.isFlatAt_iff_isTaylorFlatAt hg.contDiffAt).mp hg
  refine (ContDiff.isFlatAt_iff_isTaylorFlatAt hcd).mpr
    ((ContDiff.isTaylorFlatAt_iff (fun x ↦ f x * g x) x₀).mpr fun k ↦ ?_)
  exact (hf_bd.mul_isLittleO ((ContDiff.isTaylorFlatAt_iff g x₀).mp htg k)).congr_right
    fun _ ↦ one_mul _

/-- Product of a flat germ with a `C^∞` germ is flat at `x₀`. -/
theorem isFlatAt_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x₀ : E} (hf : ContDiff.IsFlatAt f x₀) (hg : ContDiffAt ℝ ∞ g x₀) :
    ContDiff.IsFlatAt (fun x ↦ f x * g x) x₀ := by
  simpa only [mul_comm] using isFlatAt_mul_left hg hf

/-- A directional Fr\'echet derivative `x ↦ fderiv ℝ f x v` of a flat germ is flat at `x₀`. -/
theorem isFlatAt_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E} (v : E)
    (hf : ContDiff.IsFlatAt f x₀) :
    ContDiff.IsFlatAt (fun x ↦ fderiv ℝ f x v) x₀ := by
  have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ f) x₀ := by
    rw [contDiffAt_infty]
    intro n
    obtain ⟨U, hU_nhds, hU_cd⟩ :=
      (hf.contDiffAt.of_le (by simp : ((n + 1 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
    have hx₀ : x₀ ∈ interior U := mem_interior_iff_mem_nhds.mpr hU_nhds
    have hfd_on : ContDiffOn ℝ ((n : ℕ) : ℕ∞ω) (fderiv ℝ f) (interior U) :=
      (hU_cd.mono interior_subset).fderiv_of_isOpen isOpen_interior (by norm_cast)
    exact hfd_on.contDiffAt (isOpen_interior.mem_nhds hx₀)
  refine (ContDiff.isFlatAt_iff _ _).mpr ⟨hfd_cd.clm_apply contDiffAt_const, fun k ↦ ?_⟩
  let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hcomp : (fun x ↦ fderiv ℝ f x v) = ev ∘ fderiv ℝ f := rfl
  rw [hcomp, ev.iteratedFDeriv_comp_left (hfd_cd.of_le (by simp)) le_rfl]
  have hnorm0 : ‖iteratedFDeriv ℝ k (fderiv ℝ f) x₀‖ = 0 := by
    rw [norm_iteratedFDeriv_fderiv, hf.iteratedFDeriv_eq_zero (k + 1), norm_zero]
  rw [norm_eq_zero.mp hnorm0]
  ext m
  simp

/-! ### 2. Compact-Parameter and Local Weierstrass Division -/

/-- **Compact-parameter Weierstrass division (`C^∞` on an open neighborhood of `{0} × K`)**:
if `K : Set E` is compact inside a finite-dimensional real normed space `E` and `f : ℝ × E → ℝ`
is `C^∞` on an open set `U` containing `{0} ×ˢ K`, then there exist globally `C^∞` quotient and
remainder germs `Q, R_rem` dividing `f` by `weierstrassPolyReal k t a` on `ball 0 δ ×ˢ V` for
an open `V ⊇ K` and `δ > 0`. -/
theorem malgrange_weierstrass_division_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) {f : ℝ × E → ℝ} {U : Set (ℝ × E)} {K : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : ({(0 : ℝ)} ×ˢ K) ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (Q : ℝ × E × (Fin k → ℝ) → ℝ) (R_rem : Fin k → E × (Fin k → ℝ) → ℝ)
      (V : Set E) (δ : ℝ),
      ContDiff ℝ ∞ Q ∧ (∀ j : Fin k, ContDiff ℝ ∞ (R_rem j)) ∧
      IsOpen V ∧ K ⊆ V ∧ 0 < δ ∧
      ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ V, ∀ a ∈ Metric.ball (0 : Fin k → ℝ) δ,
        f (t, x) = weierstrassPolyReal k t a * Q (t, x, a) +
          ∑ j : Fin k, R_rem j (x, a) * t ^ (j : ℕ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ ↦ 0, ∅, 1, contDiff_const, fun _ ↦ contDiff_const, isOpen_empty,
      Subset.rfl, zero_lt_one, fun _ _ _ hx ↦ False.elim hx⟩
  · have hloc : ∀ p : K, ∃ r : ℝ,
        0 < r ∧ Metric.ball (0 : ℝ) r ×ˢ Metric.ball p.1 r ⊆ U := by
      intro p
      have hpU : ((0 : ℝ), p.1) ∈ U := hKU ⟨rfl, p.2⟩
      obtain ⟨r, hr0, hrsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
      refine ⟨r, hr0, fun q hq ↦ hrsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact hq
    choose r hr0 hrsub using hloc
    obtain ⟨t, hKt⟩ := hK.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (r p / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr0 ⟨x, hx⟩))⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      obtain ⟨p₀, hp₀, _⟩ := Set.mem_iUnion₂.mp (hKt hx₀)
      exact ⟨p₀, hp₀⟩
    let r₀ : ℝ := min (1 : ℝ) (t.inf' ht_ne fun p ↦ r p / 2)
    have hr₀_pos : 0 < r₀ :=
      lt_min zero_lt_one ((Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ half_pos (hr0 p))
    have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
    let K₀ : Set E := ⋃ p ∈ t, Metric.closedBall p.1 (r p / 2)
    have hK₀ : IsCompact K₀ :=
      t.isCompact_biUnion fun p _ ↦ isCompact_closedBall p.1 (r p / 2)
    let V : Set E := ⋃ p ∈ t, Metric.ball p.1 (r p / 2)
    have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hKV : K ⊆ V := hKt
    have hVK₀ : V ⊆ K₀ := fun x hx ↦ by
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨p, hp, Metric.ball_subset_closedBall hxp⟩
    let K₁ : Set (ℝ × E) := Metric.closedBall (0 : ℝ) r₀ ×ˢ K₀
    have hK₁ : IsCompact K₁ := (isCompact_closedBall (0 : ℝ) r₀).prod hK₀
    have hK₁U : K₁ ⊆ U := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
      have hr₀_le : r₀ ≤ r p / 2 := (min_le_right _ _).trans (Finset.inf'_le (fun p ↦ r p / 2) hp)
      have hs_ball : s ∈ Metric.ball (0 : ℝ) (r p) := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        linarith [hr₀_le, hr0 p]
      have hx_ball : x ∈ Metric.ball p.1 (r p) := by
        rw [Metric.mem_closedBall] at hxp
        exact Metric.mem_ball.mpr (lt_of_le_of_lt hxp (half_lt_self (hr0 p)))
      exact hrsub p ⟨hs_ball, hx_ball⟩
    obtain ⟨f_ext, hf_ext_cd, hf_ext_cs, _, V_ext, _, hK₁V_ext, _, hf_eq⟩ :=
      hf.exists_contDiff_eqOn_of_isCompact hK₁ hU hK₁U
    let ψ : ℝ → ℝ := fun τ ↦ Real.smoothTransition ((9 / 4 : ℝ) - 4 * τ ^ 2)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
    let f_scaled : ℝ × E → ℝ := fun q ↦ ψ q.1 * f_ext (r₀ * q.1, q.2)
    have hf_scaled_cd : ContDiff ℝ ∞ f_scaled :=
      (hψ_cd.comp contDiff_fst).mul
        (hf_ext_cd.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
    have hψ_zero : ∀ τ : ℝ, 3 / 4 < |τ| → ψ τ = 0 := fun τ hτ ↦ by
      refine Real.smoothTransition.zero_of_nonpos ?_
      have hsq : (3 / 4 : ℝ) ^ 2 < |τ| ^ 2 := by gcongr
      rw [sq_abs] at hsq
      linarith
    have hψ_one : ∀ τ : ℝ, |τ| ≤ 1 / 2 → ψ τ = 1 := fun τ hτ ↦ by
      refine Real.smoothTransition.one_of_one_le ?_
      have hsq : τ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        gcongr
      linarith
    have hf_scaled_cs : HasCompactSupport f_scaled := by
      let S : Set E := Prod.snd '' tsupport f_ext
      have hS_comp : IsCompact S := hf_ext_cs.isCompact.image continuous_snd
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (0 : ℝ) (3 / 4)).prod hS_comp) ?_
      rintro ⟨τ, x⟩ hne
      rw [Function.mem_support] at hne
      have hτ_le : |τ| ≤ 3 / 4 := by
        by_contra hgt
        exact hne (by simp [f_scaled, hψ_zero τ (not_le.mp hgt)])
      have hfx : f_ext (r₀ * τ, x) ≠ 0 := by
        intro h0
        exact hne (by simp [f_scaled, h0])
      refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hτ_le, ?_⟩
      exact ⟨(r₀ * τ, x), subset_closure (Function.mem_support.mpr hfx), rfl⟩
    have hf_scaled_supp : ∀ (τ : ℝ) (x : E), 3 / 4 < |τ| → f_scaled (τ, x) = 0 :=
      fun τ x hτ ↦ by simp [f_scaled, hψ_zero τ hτ]
    have hf_scaled_bd : ∀ N : ℕ, ∃ A_N : ℝ,
        ∀ i ≤ N, ∀ y : ℝ × E, ‖iteratedFDeriv ℝ i f_scaled y‖ ≤ A_N := fun N ↦ by
      obtain ⟨C, _, hC⟩ := hf_scaled_cs.exists_bound_iteratedFDeriv_of_contDiff
        (hf_scaled_cd.of_le (by simp : (N : ℕ∞ω) ≤ ∞))
      exact ⟨C, hC⟩
    obtain ⟨M, _, _, hdiv_gen⟩ := exists_finiteReg_fourier_division (E := E) k 0 1
    obtain ⟨A_M, hA_M⟩ := hf_scaled_bd M
    obtain ⟨Q₀, R₀, _, _, _, _, hdiv_eq, _, hinfty⟩ :=
      hdiv_gen f_scaled A_M (hf_scaled_cd.of_le (by simp : (M : ℕ∞ω) ≤ ∞)) hf_scaled_supp hA_M
    obtain ⟨hQ₀_cd, hR₀_cd⟩ := hinfty hf_scaled_cd hf_scaled_bd
    let a_rescale : (Fin k → ℝ) → (Fin k → ℝ) := fun a j ↦ a j / r₀ ^ (k - (j : ℕ))
    have ha_rescale_cd : ContDiff ℝ ∞ a_rescale :=
      contDiff_pi.mpr fun j ↦ ((contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j).div_const _)
    let Q : ℝ × E × (Fin k → ℝ) → ℝ :=
      fun y ↦ r₀ ^ (-(k : ℤ)) * Q₀ (y.1 / r₀, y.2.1, a_rescale y.2.2)
    let R_rem : Fin k → E × (Fin k → ℝ) → ℝ :=
      fun j z ↦ r₀ ^ (-(j : ℤ)) * R₀ j (z.1, a_rescale z.2)
    have hQ_cd : ContDiff ℝ ∞ Q := contDiff_const.mul (hQ₀_cd.comp
      ((contDiff_fst.div_const r₀).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk
          (ha_rescale_cd.comp (contDiff_snd.comp contDiff_snd)))))
    have hR_cd : ∀ j : Fin k, ContDiff ℝ ∞ (R_rem j) := fun j ↦ contDiff_const.mul
      ((hR₀_cd j).comp (contDiff_fst.prodMk (ha_rescale_cd.comp contDiff_snd)))
    let δ : ℝ := r₀ ^ (k + 1) / 2
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_half : δ ≤ r₀ / 2 := by
      have hpow : r₀ ^ (k + 1) ≤ r₀ ^ 1 := pow_le_pow_of_le_one hr₀_pos.le hr₀_le1 (by omega)
      dsimp [δ]
      linarith
    have hδ_le_pow : δ ≤ r₀ ^ k := by
      have hpow : r₀ ^ (k + 1) ≤ r₀ ^ k := pow_le_pow_of_le_one hr₀_pos.le hr₀_le1 (by omega)
      dsimp [δ]
      have : 0 < r₀ ^ k := by positivity
      linarith
    refine ⟨Q, R_rem, V, δ, hQ_cd, hR_cd, hV_open, hKV, hδ_pos, fun t ht x hx a ha ↦ ?_⟩
    have ht_lt : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hτ_le : |t / r₀| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hr₀_pos, div_le_iff₀ hr₀_pos]
      linarith
    have hτ_Icc : t / r₀ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hτ_le.trans (by norm_num))
    have ha_norm : ‖a_rescale a‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have haj : |a j| ≤ ‖a‖ := norm_le_pi_norm a j
      have ha_lt : ‖a‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using ha
      have hpow_le : r₀ ^ k ≤ r₀ ^ (k - (j : ℕ)) :=
        pow_le_pow_of_le_one hr₀_pos.le hr₀_le1 (Nat.sub_le k (j : ℕ))
      have hpow_pos : 0 < r₀ ^ (k - (j : ℕ)) := by positivity
      rw [Real.norm_eq_abs]
      dsimp [a_rescale]
      rw [abs_div, abs_of_pos hpow_pos, div_le_one hpow_pos]
      exact (haj.trans ha_lt.le).trans (hδ_le_pow.trans hpow_le)
    have htx_mem : (t, x) ∈ K₁ := by
      refine ⟨?_, hVK₀ hx⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      linarith [hδ_le_half, hr₀_pos]
    have hf_eq_scaled : f (t, x) = f_scaled (t / r₀, x) := by
      have hm : r₀ * (t / r₀) = t := mul_div_cancel₀ t hr₀_pos.ne'
      simp only [f_scaled, hψ_one (t / r₀) hτ_le, one_mul, hm]
      exact (hf_eq (hK₁V_ext htx_mem)).symm
    have hdiv_inst := hdiv_eq (t / r₀) x (a_rescale a) hτ_Icc ha_norm
    rw [hf_eq_scaled, hdiv_inst]
    have hpoly : weierstrassPolyReal k (t / r₀) (a_rescale a) =
        r₀ ^ (-(k : ℤ)) * weierstrassPolyReal k t a := by
      simp only [weierstrassPolyReal_apply, div_pow, a_rescale]
      have hsum : ∑ j : Fin k, a j / r₀ ^ (k - (j : ℕ)) * (t ^ (j : ℕ) / r₀ ^ (j : ℕ)) =
          r₀ ^ (-(k : ℤ)) * ∑ j : Fin k, a j * t ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpow_mul : r₀ ^ (k - (j : ℕ)) * r₀ ^ (j : ℕ) = r₀ ^ k := by
          rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
        rw [zpow_neg, zpow_natCast]
        calc a j / r₀ ^ (k - (j : ℕ)) * (t ^ (j : ℕ) / r₀ ^ (j : ℕ))
            = (a j * t ^ (j : ℕ)) / (r₀ ^ (k - (j : ℕ)) * r₀ ^ (j : ℕ)) := by ring
          _ = (r₀ ^ k)⁻¹ * (a j * t ^ (j : ℕ)) := by rw [hpow_mul, div_eq_inv_mul]
      rw [hsum, zpow_neg, zpow_natCast]
      ring
    have hQ_eq : Q₀ (t / r₀, x, a_rescale a) = r₀ ^ (k : ℤ) * Q (t, x, a) := by
      dsimp [Q]
      rw [← mul_assoc, ← zpow_add₀ hr₀_pos.ne', add_neg_cancel, zpow_zero, one_mul]
    have hR_eq : ∀ j : Fin k, R₀ j (x, a_rescale a) * (t / r₀) ^ (j : ℕ) =
        R_rem j (x, a) * t ^ (j : ℕ) := fun j ↦ by
      dsimp [R_rem]
      rw [div_pow, zpow_neg, zpow_natCast]
      have hjp : r₀ ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hr₀_pos.ne'
      field_simp [hjp]
    rw [hpoly, hQ_eq, Finset.sum_congr rfl fun j _ ↦ hR_eq j]
    congr 1
    calc (r₀ ^ (-(k : ℤ)) * weierstrassPolyReal k t a) * (r₀ ^ (k : ℤ) * Q (t, x, a))
        = (r₀ ^ (-(k : ℤ)) * r₀ ^ (k : ℤ)) * (weierstrassPolyReal k t a * Q (t, x, a)) := by ring
      _ = weierstrassPolyReal k t a * Q (t, x, a) := by
          rw [← zpow_add₀ hr₀_pos.ne', neg_add_cancel, zpow_zero, one_mul]

/-- **Local smooth Weierstrass division**: every `f : ℝ × E → ℝ` of class `C^∞` at `(0, x₀)`
(`E` finite-dimensional) admits `C^∞` quotient and remainder germs dividing `f` by
`weierstrassPolyReal k t a` on a neighborhood of `(0, x₀, 0)`. -/
theorem malgrange_weierstrass_division
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) {f : ℝ × E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ ∞ f (0, x₀)) :
    ∃ (Q : ℝ × E × (Fin k → ℝ) → ℝ) (R_rem : Fin k → E × (Fin k → ℝ) → ℝ),
      ContDiffAt ℝ ∞ Q (0, x₀, 0) ∧
      (∀ j : Fin k, ContDiffAt ℝ ∞ (R_rem j) (x₀, 0)) ∧
      ∀ᶠ y : ℝ × E × (Fin k → ℝ) in 𝓝 (0, x₀, 0),
        f (y.1, y.2.1) = weierstrassPolyReal k y.1 y.2.2 * Q y +
          ∑ j : Fin k, R_rem j (y.2.1, y.2.2) * y.1 ^ (j : ℕ) := by
  let f_shift : ℝ × E → ℝ := fun p ↦ f (p.1, x₀ + p.2)
  have hf_shift : ContDiffAt ℝ ∞ f_shift (0, 0) := by
    have harg : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ (p.1, x₀ + p.2)) (0, 0) :=
      contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd)
    have hf0 : ContDiffAt ℝ ∞ f (0, x₀ + 0) := by simpa only [add_zero] using hf
    exact hf0.comp (0, 0) harg
  obtain ⟨f₀, hf₀_cd, _, hf₀_jet⟩ :=
    hf_shift.exists_contDiff_hasCompactSupport_iteratedFDeriv_eq
  let f_flat : ℝ × E → ℝ := fun p ↦ f_shift p - f₀ p
  have hf_flat : ContDiff.IsFlatAt f_flat (0, 0) := by
    refine (ContDiff.isFlatAt_iff f_flat (0, 0)).mpr ⟨hf_shift.sub hf₀_cd.contDiffAt, fun n ↦ ?_⟩
    have hf_eq : f_flat = f_shift + (-f₀) := by ext p; simp [f_flat, sub_eq_add_neg]
    have hneg_cd : ContDiffAt ℝ n (-f₀) (0, 0) := hf₀_cd.neg.contDiffAt.of_le (by simp)
    rw [hf_eq, iteratedFDeriv_add_apply (hf_shift.of_le (by simp)) hneg_cd,
      iteratedFDeriv_neg_apply, hf₀_jet n, add_neg_cancel]
  obtain ⟨Q₀, R₀, V₀, δ₀, hQ₀_cd, hR₀_cd, hV₀_open, h0V₀, hδ₀, hdiv₀⟩ :=
    malgrange_weierstrass_division_compact (E := E) k isCompact_singleton isOpen_univ
      (Set.subset_univ _) hf₀_cd.contDiffOn
  obtain ⟨Q₁, R₁, hQ₁_flat, hR₁_flat, r₁, hr₁, hdiv₁⟩ :=
    exists_flat_weierstrass_division (E := E) k hf_flat
  let Q : ℝ × E × (Fin k → ℝ) → ℝ :=
    fun y ↦ Q₀ (y.1, y.2.1 - x₀, y.2.2) + Q₁ (y.1, y.2.1 - x₀, y.2.2)
  let R_rem : Fin k → E × (Fin k → ℝ) → ℝ := fun j z ↦ R₀ j (z.1 - x₀, z.2) + R₁ j (z.1 - x₀, z.2)
  have hmapQ : ContDiffAt ℝ ∞ (fun y : ℝ × E × (Fin k → ℝ) ↦ (y.1, y.2.1 - x₀, y.2.2)) (0, x₀, 0) :=
    (contDiff_fst.prodMk
      (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk
        (contDiff_snd.comp contDiff_snd))).contDiffAt
  have hmapR : ContDiffAt ℝ ∞ (fun z : E × (Fin k → ℝ) ↦ (z.1 - x₀, z.2)) (x₀, 0) :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd
  refine ⟨Q, R_rem, ?_, ?_, ?_⟩
  · have hQ₁_at : ContDiffAt ℝ ∞ Q₁ (0, x₀ - x₀, 0) := by
      simpa only [sub_self] using hQ₁_flat.contDiffAt
    exact (hQ₀_cd.contDiffAt.comp (0, x₀, 0) hmapQ).add (hQ₁_at.comp (0, x₀, 0) hmapQ)
  · intro j
    have hR₁_at : ContDiffAt ℝ ∞ (R₁ j) (x₀ - x₀, 0) := by
      simpa only [sub_self] using (hR₁_flat j).contDiffAt
    exact ((hR₀_cd j).contDiffAt.comp _ hmapR).add (hR₁_at.comp (x₀, 0) hmapR)
  · have ht_ev : ∀ᶠ y : ℝ × E × (Fin k → ℝ) in 𝓝 (0, x₀, 0), |y.1| < min δ₀ r₁ :=
      (continuous_abs.comp continuous_fst).continuousAt.tendsto.eventually
        (Iio_mem_nhds (by simpa using lt_min hδ₀ hr₁))
    have hxV₀_ev : ∀ᶠ y : ℝ × E × (Fin k → ℝ) in 𝓝 (0, x₀, 0), y.2.1 - x₀ ∈ V₀ :=
      ((continuous_fst.comp continuous_snd).sub continuous_const).continuousAt.tendsto.eventually
        (hV₀_open.mem_nhds (by simpa using h0V₀ (Set.mem_singleton (0 : E))))
    have hx_ev : ∀ᶠ y : ℝ × E × (Fin k → ℝ) in 𝓝 (0, x₀, 0), ‖y.2.1 - x₀‖ ≤ r₁ := by
      have hc : ContinuousAt (fun y : ℝ × E × (Fin k → ℝ) ↦ ‖y.2.1 - x₀‖) (0, x₀, 0) :=
        ((continuous_fst.comp continuous_snd).sub continuous_const).norm.continuousAt
      exact hc.tendsto.eventually (ge_mem_nhds (by simpa using hr₁))
    have ha_ev : ∀ᶠ y : ℝ × E × (Fin k → ℝ) in 𝓝 (0, x₀, 0), ‖y.2.2‖ < min δ₀ 1 :=
      (continuous_norm.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.eventually
        (Iio_mem_nhds (by simpa using lt_min hδ₀ zero_lt_one))
    filter_upwards [ht_ev, hxV₀_ev, hx_ev, ha_ev] with y ht hxV₀ hx ha
    have ht₀ : y.1 ∈ Metric.ball (0 : ℝ) δ₀ := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht.trans_le (min_le_left _ _)
    have ht₁ : |y.1| ≤ r₁ := ht.le.trans (min_le_right _ _)
    have ha₀ : y.2.2 ∈ Metric.ball (0 : Fin k → ℝ) δ₀ := by
      simpa [Metric.mem_ball, dist_zero_right] using ha.trans_le (min_le_left _ _)
    have ha₁ : ‖y.2.2‖ ≤ 1 := ha.le.trans (min_le_right _ _)
    have h0 := hdiv₀ y.1 ht₀ (y.2.1 - x₀) hxV₀ y.2.2 ha₀
    have h1 := hdiv₁ y.1 (y.2.1 - x₀) y.2.2 ht₁ hx ha₁
    have hcomb : f_shift (y.1, y.2.1 - x₀) = f (y.1, y.2.1) := by
      simp [f_shift, add_sub_cancel]
    rw [← hcomb]
    have hsum_eq : f_shift (y.1, y.2.1 - x₀) = f₀ (y.1, y.2.1 - x₀) + f_flat (y.1, y.2.1 - x₀) := by
      simp [f_flat]
    rw [hsum_eq, h0, h1]
    simp only [Q, R_rem, Finset.sum_add_distrib, add_mul, mul_add]
    ring

/-! ### 3. Malgrange Preparation and Division Theorems -/

private lemma remainder_fderiv_inr_isInvertible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {F : ℝ × E → ℝ} {x₀ : E}
    (hF_van : ∀ i < k, iteratedDeriv i (fun t ↦ F (t, x₀)) 0 = 0)
    (hF_nz : iteratedDeriv k (fun t ↦ F (t, x₀)) 0 ≠ 0)
    {Q : ℝ × E × (Fin k → ℝ) → ℝ} {R_rem : Fin k → E × (Fin k → ℝ) → ℝ}
    (hQ_cd : ContDiffAt ℝ ∞ Q (0, x₀, 0))
    (hR_cd : ∀ l : Fin k, ContDiffAt ℝ ∞ (R_rem l) (x₀, 0))
    (hdiv : ∀ᶠ y : ℝ × E × (Fin k → ℝ) in 𝓝 (0, x₀, 0),
      F (y.1, y.2.1) = weierstrassPolyReal k y.1 y.2.2 * Q y +
        ∑ l : Fin k, R_rem l (y.2.1, y.2.2) * y.1 ^ (l : ℕ)) :
    (∀ l : Fin k, R_rem l (x₀, 0) = 0) ∧
    (fderiv ℝ (fun (z : E × (Fin k → ℝ)) l ↦ R_rem l z) (x₀, 0) ∘L
      ContinuousLinearMap.inr ℝ E (Fin k → ℝ)).IsInvertible := by
  let Q₀ : ℝ → ℝ := fun t ↦ Q (t, x₀, 0)
  have hQ₀_cd : ContDiffAt ℝ ∞ Q₀ 0 :=
    hQ_cd.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hdiv_t : ∀ᶠ t : ℝ in 𝓝 0,
      F (t, x₀) = t ^ k * Q₀ t + ∑ l : Fin k, R_rem l (x₀, 0) * t ^ (l : ℕ) := by
    have ht_ten : Tendsto (fun t : ℝ ↦ (t, x₀, (0 : Fin k → ℝ))) (𝓝 0) (𝓝 (0, x₀, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    filter_upwards [ht_ten.eventually hdiv] with t ht
    simpa [Q₀, weierstrassPolyReal_apply] using ht
  have hPk_van : ∀ i < k, iteratedDeriv i (fun t : ℝ ↦ t ^ k) 0 = 0 := fun i hi ↦ by
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi.ne]
  have htk_cd : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ k) 0 :=
    ((contDiff_id.pow k : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ k)).contDiffAt).of_le (by simp)
  have hR_zero : ∀ l : Fin k, R_rem l (x₀, 0) = 0 := fun l ↦ by
    have ht := malgrange_remainder_eq_taylor htk_cd (hQ₀_cd.of_le (by simp)) hPk_van hdiv_t l
    rw [hF_van l.1 l.2, mul_zero] at ht
    exact ht
  have hQ₀_ne : Q₀ 0 ≠ 0 := by
    have hqv := malgrange_quotient_value_eq htk_cd (hQ₀_cd.of_le (by simp)) hPk_van hdiv_t
    simp only [iteratedDeriv_fun_pow_zero, ↓reduceIte] at hqv
    intro h0
    rw [h0, mul_zero] at hqv
    exact hF_nz hqv
  let R_vec : E × (Fin k → ℝ) → (Fin k → ℝ) := fun z l ↦ R_rem l z
  let L : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
    fderiv ℝ R_vec (x₀, 0) ∘L ContinuousLinearMap.inr ℝ E (Fin k → ℝ)
  have hR_vec_diff : DifferentiableAt ℝ R_vec (x₀, 0) :=
    (contDiffAt_pi.mpr hR_cd).differentiableAt (by simp)
  have hker : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro b hb
    have hLb : ∀ l : Fin k, fderiv ℝ (fun a : Fin k → ℝ ↦ R_rem l (x₀, a)) 0 b = 0 := by
      intro l
      have hcomp_R : (fun a : Fin k → ℝ ↦ R_vec (x₀, a)) = R_vec ∘ fun a ↦ (x₀, a) := rfl
      have hfd_inr : HasFDerivAt (fun a : Fin k → ℝ ↦ (x₀, a))
          (ContinuousLinearMap.inr ℝ E (Fin k → ℝ)) 0 :=
        hasFDerivAt_prodMk_right x₀ 0
      have hL_eq : L = fderiv ℝ (fun a : Fin k → ℝ ↦ R_vec (x₀, a)) 0 := by
        dsimp [L]
        rw [hcomp_R, (hR_vec_diff.hasFDerivAt.comp 0 hfd_inr).fderiv]
      have hdiff_l : ∀ j : Fin k, DifferentiableAt ℝ (fun a : Fin k → ℝ ↦ R_rem j (x₀, a)) 0 :=
        fun j ↦ ((hR_cd j).differentiableAt (by simp)).comp 0 hfd_inr.differentiableAt
      have hpi := fderiv_pi hdiff_l
      have hb' : L b = 0 := hb
      have h0l : (L b) l = 0 := by rw [hb']; rfl
      rw [hL_eq] at h0l
      change (fderiv ℝ (fun a : Fin k → ℝ ↦ R_vec (x₀, a)) 0 b) l = 0 at h0l
      simpa [R_vec, hpi] using h0l
    have hfdQ_at : ContDiffAt ℝ ∞ (fderiv ℝ Q) (0, x₀, 0) := by
      rw [contDiffAt_infty]
      intro m
      obtain ⟨U, hU_nhds, hU_cd⟩ :=
        (hQ_cd.of_le (by simp : ((m + 1 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
      have h0U : (0, x₀, (0 : Fin k → ℝ)) ∈ interior U := mem_interior_iff_mem_nhds.mpr hU_nhds
      have hfd_on : ContDiffOn ℝ ((m : ℕ) : ℕ∞ω) (fderiv ℝ Q) (interior U) :=
        (hU_cd.mono interior_subset).fderiv_of_isOpen isOpen_interior (by norm_cast)
      exact hfd_on.contDiffAt (isOpen_interior.mem_nhds h0U)
    obtain ⟨UQ, hUQ_nhds, hUQ_cd⟩ :=
      (hQ_cd.of_le (by simp : ((1 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
    let OQ : Set (ℝ × E × (Fin k → ℝ)) := interior UQ
    have hOQ_open : IsOpen OQ := isOpen_interior
    have h0OQ : (0, x₀, (0 : Fin k → ℝ)) ∈ OQ := mem_interior_iff_mem_nhds.mpr hUQ_nhds
    have hOQ_cd : ContDiffOn ℝ ((1 : ℕ) : ℕ∞ω) Q OQ := hUQ_cd.mono interior_subset
    let Q_b : ℝ → ℝ := fun t ↦ fderiv ℝ Q (t, x₀, 0) (0, 0, b)
    have h_t_mem : ∀ᶠ t : ℝ in 𝓝 0, (t, x₀, (0 : Fin k → ℝ)) ∈ OQ :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually
        (hOQ_open.mem_nhds h0OQ)
    have hQ_b_cd : ContDiffAt ℝ ∞ Q_b 0 :=
      (hfdQ_at.comp 0 (contDiff_id.prodMk contDiff_const).contDiffAt).clm_apply contDiffAt_const
    have h_div_param : ∀ᶠ p : ℝ × (Fin k → ℝ) in 𝓝 (0, 0),
        (fun _ : ℝ × (Fin k → ℝ) ↦ F (p.1, x₀)) p =
          weierstrassPolyReal k p.1 p.2 * Q (p.1, x₀, p.2) +
            ∑ l : Fin k, R_rem l (x₀, p.2) * p.1 ^ (l : ℕ) := by
      have hten : Tendsto (fun p : ℝ × (Fin k → ℝ) ↦ (p.1, x₀, p.2)) (𝓝 (0, 0)) (𝓝 (0, x₀, 0)) :=
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousAt.tendsto
      exact hten.eventually hdiv
    have hq_diff : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ (fun a : Fin k → ℝ ↦ Q (t, x₀, a)) 0 := by
      filter_upwards [h_t_mem] with t ht
      have hQt : DifferentiableAt ℝ Q (t, x₀, 0) :=
        ((hOQ_cd.differentiableOn (by simp) _ ht).differentiableAt (hOQ_open.mem_nhds ht))
      exact hQt.comp 0 ((differentiableAt_const t).prodMk
        ((differentiableAt_const x₀).prodMk (differentiableAt_id (𝕜 := ℝ))))
    have hr_diff : ∀ l : Fin k, DifferentiableAt ℝ (fun a : Fin k → ℝ ↦ R_rem l (x₀, a)) 0 :=
      fun l ↦ ((hR_cd l).differentiableAt (by simp)).comp 0
        (hasFDerivAt_prodMk_right x₀ (0 : Fin k → ℝ)).differentiableAt
    have hWP_da : ∀ t : ℝ, DifferentiableAt ℝ (fun a : Fin k → ℝ ↦ weierstrassPolyReal k t a) 0 :=
      fun t ↦ by
        rw [show (fun a : Fin k → ℝ ↦ weierstrassPolyReal k t a) =
            fun a ↦ t ^ k + ∑ j : Fin k, a j * t ^ (j : ℕ) from
          funext fun a ↦ weierstrassPolyReal_apply k t a]
        exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun j _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k)
            (φ := fun _ ↦ ℝ) j).differentiableAt).mul_const _)
    have hparam := malgrange_remainder_fderiv_param (E := Fin k → ℝ)
      (f := fun p : ℝ × (Fin k → ℝ) ↦ F (p.1, x₀))
      (F := fun p : ℝ × (Fin k → ℝ) ↦ weierstrassPolyReal k p.1 p.2)
      (q := fun p : ℝ × (Fin k → ℝ) ↦ Q (p.1, x₀, p.2))
      (r := fun l a ↦ R_rem l (x₀, a)) (x₀ := (0 : Fin k → ℝ))
      (Eventually.of_forall hWP_da) hq_diff hr_diff h_div_param b
    have h_zero_lhs : ∀ t : ℝ, fderiv ℝ (fun _ : Fin k → ℝ ↦ F (t, x₀)) 0 b = 0 := fun t ↦ by
      simp
    have h_WP_fd : ∀ t : ℝ, fderiv ℝ (fun a : Fin k → ℝ ↦ weierstrassPolyReal k t a) 0 b =
        ∑ j : Fin k, b j * t ^ (j : ℕ) := fun t ↦ by
      have hfda : HasFDerivAt (fun a : Fin k → ℝ ↦ t ^ k + ∑ j : Fin k, a j * t ^ (j : ℕ))
          (0 + ∑ j : Fin k, t ^ (j : ℕ) •
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) j) 0 := by
        refine (hasFDerivAt_const _ _).add (HasFDerivAt.fun_sum fun j _ ↦ ?_)
        have hpj := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) j).hasFDerivAt
          (x := (0 : Fin k → ℝ))
        simpa [mul_comm] using hpj.const_mul (t ^ (j : ℕ))
      rw [show (fun a : Fin k → ℝ ↦ weierstrassPolyReal k t a) =
          fun a ↦ t ^ k + ∑ j : Fin k, a j * t ^ (j : ℕ) from
        funext fun a ↦ weierstrassPolyReal_apply k t a, hfda.fderiv]
      simp [mul_comm]
    have h_Q_fd : ∀ᶠ t : ℝ in 𝓝 0, fderiv ℝ (fun a : Fin k → ℝ ↦ Q (t, x₀, a)) 0 b = Q_b t := by
      filter_upwards [h_t_mem] with t ht
      have hQt : HasFDerivAt Q (fderiv ℝ Q (t, x₀, 0)) (t, x₀, 0) :=
        ((hOQ_cd.differentiableOn (by simp) _ ht).differentiableAt
          (hOQ_open.mem_nhds ht)).hasFDerivAt
      have hinj : HasFDerivAt (fun a : Fin k → ℝ ↦ (t, x₀, a))
          ((0 : (Fin k → ℝ) →L[ℝ] ℝ).prod
            ((0 : (Fin k → ℝ) →L[ℝ] E).prod (ContinuousLinearMap.id ℝ (Fin k → ℝ)))) 0 :=
        (hasFDerivAt_const t (0 : Fin k → ℝ)).prodMk
          ((hasFDerivAt_const x₀ (0 : Fin k → ℝ)).prodMk (hasFDerivAt_id 0))
      change (fderiv ℝ (Q ∘ fun a : Fin k → ℝ ↦ (t, x₀, a)) 0) b = Q_b t
      rw [(hQt.comp 0 hinj).fderiv]
      rfl
    have hQ₀_ne_ev : ∀ᶠ t : ℝ in 𝓝 0, Q₀ t ≠ 0 :=
      hQ₀_cd.continuousAt.eventually_ne hQ₀_ne
    have h_poly_eq : ∀ᶠ t : ℝ in 𝓝 0,
        (0 : ℝ) = t ^ k * (Q_b t / Q₀ t) + ∑ j : Fin k, b j * t ^ (j : ℕ) := by
      filter_upwards [hparam, h_Q_fd, hQ₀_ne_ev] with t ht hQbt hQ0t
      rw [h_zero_lhs, h_WP_fd, hQbt] at ht
      simp only [hLb, zero_mul, Finset.sum_const_zero, add_zero, weierstrassPolyReal_apply,
        Pi.zero_apply, Finset.sum_const_zero, add_zero] at ht
      change (0 : ℝ) = (∑ j : Fin k, b j * t ^ (j : ℕ)) * Q₀ t + t ^ k * Q_b t at ht
      have hdiv_Q := congrArg (· / Q₀ t) ht
      rw [zero_div] at hdiv_Q
      rw [hdiv_Q]
      field_simp [hQ0t]
      ring
    have h_quot_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Q_b t / Q₀ t) 0 := hQ_b_cd.div hQ₀_cd hQ₀_ne
    ext j
    have hrem := malgrange_remainder_eq_taylor (k := k) (f₁ := 0) (P₁ := fun t : ℝ ↦ t ^ k)
      (q₁ := fun t : ℝ ↦ Q_b t / Q₀ t) (c := b)
      htk_cd (h_quot_cd.of_le (by simp)) hPk_van h_poly_eq j
    simpa using hrem
  have hrange : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker))
  exact ⟨hR_zero, ⟨ContinuousLinearEquiv.ofBijective L hker hrange, rfl⟩⟩

/-- **Weierstrass–Malgrange preparation theorem**: if `F : ℝ × E → ℝ` (`E` finite-dimensional)
is `C^∞` at `(0, x₀)`, vanishes to order `k` in the first variable along `x = x₀` with nonzero
`k`-th derivative at `0`, then near `(0, x₀)` there exist a smooth unit `u` (`u (0, x₀) ≠ 0`)
and smooth coefficient functions `a : Fin k → E → ℝ` (`a j x₀ = 0`) such that
`F (t, x) = u (t, x) * (t ^ k + ∑ j : Fin k, a j x * t ^ j)`. -/
theorem malgrange_preparation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) {F : ℝ × E → ℝ} {x₀ : E} (hF : ContDiffAt ℝ ∞ F (0, x₀))
    (hF_van : ∀ i < k, iteratedDeriv i (fun t ↦ F (t, x₀)) 0 = 0)
    (hF_nz : iteratedDeriv k (fun t ↦ F (t, x₀)) 0 ≠ 0) :
    ∃ (u : ℝ × E → ℝ) (a : Fin k → E → ℝ),
      ContDiffAt ℝ ∞ u (0, x₀) ∧ u (0, x₀) ≠ 0 ∧
      (∀ j : Fin k, ContDiffAt ℝ ∞ (a j) x₀ ∧ a j x₀ = 0) ∧
      ∀ᶠ p : ℝ × E in 𝓝 (0, x₀),
        F p = u p * (p.1 ^ k + ∑ j : Fin k, a j p.2 * p.1 ^ (j : ℕ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨F, Fin.elim0, hF, ?_, fun j ↦ Fin.elim0 j, Eventually.of_forall fun p ↦ ?_⟩
    · simpa [iteratedDeriv_zero] using hF_nz
    · simp
  · obtain ⟨Q, R_rem, hQ_cd, hR_cd, hdiv⟩ := malgrange_weierstrass_division k hF
    obtain ⟨hR0, hinv⟩ := remainder_fderiv_inr_isInvertible hF_van hF_nz hQ_cd hR_cd hdiv
    let R_vec : E × (Fin k → ℝ) → (Fin k → ℝ) := fun z l ↦ R_rem l z
    have hR_vec_cd : ContDiffAt ℝ ∞ R_vec (x₀, 0) := contDiffAt_pi.mpr hR_cd
    let a_fn : E → (Fin k → ℝ) := hR_vec_cd.implicitFunction (by simp) hinv
    have ha_cd : ContDiffAt ℝ ∞ a_fn x₀ := hR_vec_cd.contDiffAt_implicitFunction (by simp) hinv
    have ha0 : a_fn x₀ = 0 := hR_vec_cd.implicitFunction_apply_self (by simp) hinv
    have ha_eq : ∀ᶠ x in 𝓝 x₀, R_vec (x, a_fn x) = R_vec (x₀, 0) :=
      hR_vec_cd.eventually_apply_implicitFunction (by simp) hinv
    let u : ℝ × E → ℝ := fun p ↦ Q (p.1, p.2, a_fn p.2)
    have harg_cd : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ (p.1, p.2, a_fn p.2)) (0, x₀) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (ha_cd.comp (0, x₀) contDiffAt_snd))
    have hQ0_cd : ContDiffAt ℝ ∞ Q (0, x₀, a_fn x₀) := by simpa only [ha0] using hQ_cd
    have hu_cd : ContDiffAt ℝ ∞ u (0, x₀) := hQ0_cd.comp (0, x₀) harg_cd
    have hu0 : u (0, x₀) ≠ 0 := by
      have hQ₀_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Q (t, x₀, 0)) 0 :=
        hQ_cd.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
      have hdiv_t : ∀ᶠ t : ℝ in 𝓝 0,
          F (t, x₀) = t ^ k * Q (t, x₀, 0) + ∑ l : Fin k, R_rem l (x₀, 0) * t ^ (l : ℕ) := by
        have hten : Tendsto (fun t : ℝ ↦ (t, x₀, (0 : Fin k → ℝ))) (𝓝 0) (𝓝 (0, x₀, 0)) :=
          (continuous_id.prodMk continuous_const).continuousAt.tendsto
        filter_upwards [hten.eventually hdiv] with t ht
        simpa [weierstrassPolyReal_apply] using ht
      have htk_cd : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ k) 0 :=
        ((contDiff_id.pow k : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ k)).contDiffAt).of_le (by simp)
      have hqv := malgrange_quotient_value_eq htk_cd (hQ₀_cd.of_le (by simp))
        (fun i hi ↦ by rw [iteratedDeriv_fun_pow_zero]; simp [hi.ne]) hdiv_t
      simp only [iteratedDeriv_fun_pow_zero, ↓reduceIte] at hqv
      intro hu_eq
      have hQ00 : Q (0, x₀, 0) = 0 := by simpa [u, ha0] using hu_eq
      rw [hQ00, mul_zero] at hqv
      exact hF_nz hqv
    refine ⟨u, fun j x ↦ a_fn x j, hu_cd, hu0, fun j ↦ ⟨(contDiffAt_pi.mp ha_cd) j, ?_⟩, ?_⟩
    · exact congrFun ha0 j
    · have hten : Tendsto (fun p : ℝ × E ↦ (p.1, p.2, a_fn p.2)) (𝓝 (0, x₀)) (𝓝 (0, x₀, 0)) := by
        simpa only [ha0] using harg_cd.continuousAt.tendsto
      have ha_ev_p : ∀ᶠ p : ℝ × E in 𝓝 (0, x₀), R_vec (p.2, a_fn p.2) = R_vec (x₀, 0) :=
        (continuousAt_snd (p := ((0 : ℝ), x₀))).tendsto.eventually ha_eq
      filter_upwards [hten.eventually hdiv, ha_ev_p] with p hp hRp
      have hRl : ∀ l : Fin k, R_rem l (p.2, a_fn p.2) = 0 := fun l ↦ by
        have h1 := congrFun hRp l
        dsimp [R_vec] at h1
        rw [h1, hR0 l]
      simpa [u, hRl, weierstrassPolyReal_apply, mul_comm] using hp

/-- **General $C^\infty$ Malgrange division theorem**: if `f, F : ℝ × E → ℝ` (`E`
finite-dimensional) are `C^∞` at `(0, x₀)` and `t ↦ F (t, x₀)` vanishes to order `k` at `0` with
nonzero `k`-th derivative at `0`, then near `(0, x₀)` there exist `C^∞` quotient `q` and remainder
`r : Fin k → E → ℝ` such that `f (t, x) = F (t, x) * q (t, x) + ∑ j, r j x * t ^ j`. -/
theorem malgrange_division
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) {f F : ℝ × E → ℝ} {x₀ : E}
    (hf : ContDiffAt ℝ ∞ f (0, x₀)) (hF : ContDiffAt ℝ ∞ F (0, x₀))
    (hF_van : ∀ i < k, iteratedDeriv i (fun t ↦ F (t, x₀)) 0 = 0)
    (hF_nz : iteratedDeriv k (fun t ↦ F (t, x₀)) 0 ≠ 0) :
    ∃ (q : ℝ × E → ℝ) (r : Fin k → E → ℝ),
      ContDiffAt ℝ ∞ q (0, x₀) ∧ (∀ j : Fin k, ContDiffAt ℝ ∞ (r j) x₀) ∧
      ∀ᶠ p : ℝ × E in 𝓝 (0, x₀),
        f p = F p * q p + ∑ j : Fin k, r j p.2 * p.1 ^ (j : ℕ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hF0 : F (0, x₀) ≠ 0 := by simpa [iteratedDeriv_zero] using hF_nz
    refine ⟨fun p ↦ f p / F p, Fin.elim0, hf.div hF hF0, fun j ↦ Fin.elim0 j, ?_⟩
    filter_upwards [hF.continuousAt.eventually_ne hF0] with p hp
    simp [mul_div_cancel₀ _ hp]
  · obtain ⟨u, a, hu_cd, hu0, ha_cd, hF_eq⟩ := malgrange_preparation k hF hF_van hF_nz
    obtain ⟨Q_f, R_f, hQf_cd, hRf_cd, hf_eq⟩ := malgrange_weierstrass_division k hf
    let a_vec : E → (Fin k → ℝ) := fun x j ↦ a j x
    have ha_vec_cd : ContDiffAt ℝ ∞ a_vec x₀ := contDiffAt_pi.mpr fun j ↦ (ha_cd j).1
    have ha_vec0 : a_vec x₀ = 0 := funext fun j ↦ (ha_cd j).2
    let q : ℝ × E → ℝ := fun p ↦ Q_f (p.1, p.2, a_vec p.2) / u p
    let r : Fin k → E → ℝ := fun j x ↦ R_f j (x, a_vec x)
    have hargQ : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ (p.1, p.2, a_vec p.2)) (0, x₀) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (ha_vec_cd.comp (0, x₀) contDiffAt_snd))
    have hargR : ContDiffAt ℝ ∞ (fun x : E ↦ (x, a_vec x)) x₀ :=
      contDiffAt_id.prodMk ha_vec_cd
    have hQf0_cd : ContDiffAt ℝ ∞ Q_f (0, x₀, a_vec x₀) := by simpa only [ha_vec0] using hQf_cd
    have hRf0_cd : ∀ j : Fin k, ContDiffAt ℝ ∞ (R_f j) (x₀, a_vec x₀) := fun j ↦ by
      simpa only [ha_vec0] using hRf_cd j
    refine ⟨q, r, (hQf0_cd.comp (0, x₀) hargQ).div hu_cd hu0,
      fun j ↦ (hRf0_cd j).comp x₀ hargR, ?_⟩
    have hten : Tendsto (fun p : ℝ × E ↦ (p.1, p.2, a_vec p.2)) (𝓝 (0, x₀)) (𝓝 (0, x₀, 0)) := by
      simpa only [ha_vec0] using hargQ.continuousAt.tendsto
    filter_upwards [hF_eq, hten.eventually hf_eq, hu_cd.continuousAt.eventually_ne hu0]
      with p hFp hfp hup
    rw [hfp, hFp]
    have hmul : u p * (p.1 ^ k + ∑ j : Fin k, a j p.2 * p.1 ^ (j : ℕ)) * q p =
        weierstrassPolyReal k p.1 (a_vec p.2) * Q_f (p.1, p.2, a_vec p.2) := by
      dsimp [q, a_vec]
      rw [weierstrassPolyReal_apply]
      field_simp [hup]
    rw [hmul]

/-! ### 4. Compact-Parameter Malgrange Division with Flat Perturbations -/

/-- **Compact-parameter $C^\infty$ Malgrange division with flat perturbations**: divides
`f₀(t, p, x) + ∑ i, α i p * g i (t, x)` by `F₀(t, p, x) + ∑ j, β j p * s j (t, x)` on a
uniform open neighborhood `ball 0 δ ×ˢ V ×ˢ ball 0 δ` of `{0} × K × {0}`, where `K ⊆ P` is
compact, `f₀, F₀` are `C^∞` near `{0} × K × {0}`, `α i, β j` are `C^∞` near `K`, and
`g i, s j` are flat at `(0, 0)`. -/
theorem malgrange_division_compact_add_flat
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k M_f N_F : ℕ) {K : Set P} {U_P : Set P} {U : Set (ℝ × (P × E))}
    {f₀ F₀ : ℝ × (P × E) → ℝ}
    {α : Fin M_f → P → ℝ} {g : Fin M_f → ℝ × E → ℝ}
    {β : Fin N_F → P → ℝ} {s : Fin N_F → ℝ × E → ℝ}
    (hK : IsCompact K) (hUP : IsOpen U_P) (hKUP : K ⊆ U_P)
    (hU : IsOpen U) (hKU : ({(0 : ℝ)} ×ˢ (K ×ˢ {(0 : E)})) ⊆ U)
    (hf₀ : ContDiffOn ℝ ∞ f₀ U) (hF₀ : ContDiffOn ℝ ∞ F₀ U)
    (hα : ∀ i : Fin M_f, ContDiffOn ℝ ∞ (α i) U_P)
    (hg : ∀ i : Fin M_f, ContDiff.IsFlatAt (g i) (0, 0))
    (hβ : ∀ j : Fin N_F, ContDiffOn ℝ ∞ (β j) U_P)
    (hs : ∀ j : Fin N_F, ContDiff.IsFlatAt (s j) (0, 0))
    (hF_van : ∀ p ∈ K, ∀ i < k, iteratedDeriv i (fun t ↦ F₀ (t, (p, 0))) 0 = 0)
    (hF_nz : ∀ p ∈ K, iteratedDeriv k (fun t ↦ F₀ (t, (p, 0))) 0 ≠ 0) :
    ∃ (q : ℝ × (P × E) → ℝ) (r : Fin k → P × E → ℝ) (V : Set P) (δ : ℝ),
      IsOpen V ∧ K ⊆ V ∧ 0 < δ ∧
      (∀ p ∈ K, ContDiffAt ℝ ∞ q (0, (p, 0))) ∧
      (∀ j : Fin k, ∀ p ∈ K, ContDiffAt ℝ ∞ (r j) (p, 0)) ∧
      ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ p ∈ V, ∀ x ∈ Metric.ball (0 : E) δ,
        f₀ (t, (p, x)) + ∑ i : Fin M_f, α i p * g i (t, x) =
          (F₀ (t, (p, x)) + ∑ j : Fin N_F, β j p * s j (t, x)) * q (t, (p, x)) +
            ∑ l : Fin k, r l (p, x) * t ^ (l : ℕ) := by
  let f : ℝ × (P × E) → ℝ := fun z ↦ f₀ z + ∑ i : Fin M_f, α i z.2.1 * g i (z.1, z.2.2)
  let F : ℝ × (P × E) → ℝ := fun z ↦ F₀ z + ∑ j : Fin N_F, β j z.2.1 * s j (z.1, z.2.2)
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ ↦ 0, ∅, 1, isOpen_empty, Subset.rfl, zero_lt_one, fun _ h ↦ False.elim h,
      fun _ _ h ↦ False.elim h, fun _ _ _ hp ↦ False.elim hp⟩
  have hf_at : ∀ p ∈ K, ContDiffAt ℝ ∞ f (0, (p, 0)) := fun p hp ↦ by
    have hf₀_at : ContDiffAt ℝ ∞ f₀ (0, (p, 0)) :=
      hf₀.contDiffAt (hU.mem_nhds (hKU ⟨rfl, hp, rfl⟩))
    have hα_at : ∀ i, ContDiffAt ℝ ∞ (α i) p := fun i ↦
      (hα i).contDiffAt (hUP.mem_nhds (hKUP hp))
    refine hf₀_at.add (ContDiffAt.sum fun i _ ↦ ?_)
    have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × (P × E) ↦ α i z.2.1) (0, (p, 0)) :=
      (hα_at i).comp (0, (p, 0)) (contDiff_fst.comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × (P × E) ↦ g i (z.1, z.2.2)) (0, (p, 0)) :=
      (hg i).contDiffAt.comp (0, (p, 0))
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt
    exact h1.mul h2
  have hF_at : ∀ p ∈ K, ContDiffAt ℝ ∞ F (0, (p, 0)) := fun p hp ↦ by
    have hF₀_at : ContDiffAt ℝ ∞ F₀ (0, (p, 0)) :=
      hF₀.contDiffAt (hU.mem_nhds (hKU ⟨rfl, hp, rfl⟩))
    have hβ_at : ∀ j, ContDiffAt ℝ ∞ (β j) p := fun j ↦
      (hβ j).contDiffAt (hUP.mem_nhds (hKUP hp))
    refine hF₀_at.add (ContDiffAt.sum fun j _ ↦ ?_)
    have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × (P × E) ↦ β j z.2.1) (0, (p, 0)) :=
      (hβ_at j).comp (0, (p, 0)) (contDiff_fst.comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × (P × E) ↦ s j (z.1, z.2.2)) (0, (p, 0)) :=
      (hs j).contDiffAt.comp (0, (p, 0))
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt
    exact h1.mul h2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let q : ℝ × (P × E) → ℝ := fun z ↦ f z / F z
    have hF_nz' : ∀ p ∈ K, F (0, (p, 0)) ≠ 0 := fun p hp ↦ by
      have hs0 : ∀ j, s j (0, 0) = 0 := fun j ↦ (hs j).apply_eq_zero
      simpa [F, hs0, iteratedDeriv_zero] using hF_nz p hp
    have hloc : ∀ p : K, ∃ r_p : ℝ, 0 < r_p ∧
        ∀ t ∈ Metric.ball (0 : ℝ) r_p, ∀ p' ∈ Metric.ball p.1 r_p, ∀ x ∈ Metric.ball (0 : E) r_p,
          f (t, (p', x)) = F (t, (p', x)) * q (t, (p', x)) := by
      intro p
      have hev : ∀ᶠ z : ℝ × (P × E) in 𝓝 (0, (p.1, 0)), F z ≠ 0 :=
        (hF_at p.1 p.2).continuousAt.eventually_ne (hF_nz' p.1 p.2)
      obtain ⟨rp, hrp0, hrp_sub⟩ := Metric.mem_nhds_iff.mp hev
      refine ⟨rp, hrp0, fun t ht p' hp' x hx ↦ ?_⟩
      have hmem : (t, (p', x)) ∈ Metric.ball ((0 : ℝ), (p.1, (0 : E))) rp := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
        exact ⟨ht, hp', hx⟩
      have hFz := hrp_sub hmem
      dsimp [q]
      rw [mul_div_cancel₀ _ hFz]
    choose rp hrp0 hloc_eq using hloc
    obtain ⟨t, hKt⟩ := hK.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (rp p))
      (fun _ ↦ Metric.isOpen_ball)
      (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrp0 ⟨p, hp⟩)⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hKne
      obtain ⟨p₁, hp₁, _⟩ := Set.mem_iUnion₂.mp (hKt hp₀)
      exact ⟨p₁, hp₁⟩
    let V : Set P := ⋃ p ∈ t, Metric.ball p.1 (rp p)
    let δ : ℝ := t.inf' ht_ne rp
    have hδ0 : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ hrp0 p
    refine ⟨q, Fin.elim0, V, δ, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, hKt, hδ0,
      fun p hp ↦ (hf_at p hp).div (hF_at p hp) (hF_nz' p hp), fun j ↦ Fin.elim0 j, ?_⟩
    intro t' ht' p' hp' x' hx'
    obtain ⟨p₀, hp₀t, hp₀⟩ := Set.mem_iUnion₂.mp hp'
    have hδ_le : δ ≤ rp p₀ := Finset.inf'_le rp hp₀t
    have heq := hloc_eq p₀ t' (Metric.ball_subset_ball hδ_le ht') p' hp₀ x'
      (Metric.ball_subset_ball hδ_le hx')
    simpa [f, F] using heq
  · let K' : Set (P × E) := K ×ˢ {(0 : E)}
    have hK' : IsCompact K' := hK.prod isCompact_singleton
    obtain ⟨Q_F0, R_F0, V_F0, δ_F0, hQF0_cd, hRF0_cd, hVF0_open, hK'VF0, hδF0, hdiv_F0⟩ :=
      malgrange_weierstrass_division_compact (E := P × E) k hK' hU hKU hF₀
    obtain ⟨Q_f0, R_f0, V_f0, δ_f0, hQf0_cd, hRf0_cd, hVf0_open, hK'Vf0, hδf0, hdiv_f0⟩ :=
      malgrange_weierstrass_division_compact (E := P × E) k hK' hU hKU hf₀
    have hs_div : ∀ j : Fin N_F,
        ∃ (Q_s : ℝ × E × (Fin k → ℝ) → ℝ) (R_s : Fin k → E × (Fin k → ℝ) → ℝ),
          ContDiff.IsFlatAt Q_s (0, 0, 0) ∧ (∀ l : Fin k, ContDiff.IsFlatAt (R_s l) (0, 0)) ∧
          ∃ r > (0 : ℝ), ∀ (t : ℝ) (x : E) (a : Fin k → ℝ),
            |t| ≤ r → ‖x‖ ≤ r → ‖a‖ ≤ 1 →
              s j (t, x) = weierstrassPolyReal k t a * Q_s (t, x, a) +
                ∑ l : Fin k, R_s l (x, a) * t ^ (l : ℕ) :=
      fun j ↦ exists_flat_weierstrass_division (E := E) k (hs j)
    choose Q_s R_s hQs_flat hRs_flat rs_ex using hs_div
    choose r_s hr_s0 hr_s_div using rs_ex
    have hg_div : ∀ i : Fin M_f,
        ∃ (Q_g : ℝ × E × (Fin k → ℝ) → ℝ) (R_g : Fin k → E × (Fin k → ℝ) → ℝ),
          ContDiff.IsFlatAt Q_g (0, 0, 0) ∧ (∀ l : Fin k, ContDiff.IsFlatAt (R_g l) (0, 0)) ∧
          ∃ r > (0 : ℝ), ∀ (t : ℝ) (x : E) (a : Fin k → ℝ),
            |t| ≤ r → ‖x‖ ≤ r → ‖a‖ ≤ 1 →
              g i (t, x) = weierstrassPolyReal k t a * Q_g (t, x, a) +
                ∑ l : Fin k, R_g l (x, a) * t ^ (l : ℕ) :=
      fun i ↦ exists_flat_weierstrass_division (E := E) k (hg i)
    choose Q_g R_g hQg_flat hRg_flat rg_ex using hg_div
    choose r_g hr_g0 hr_g_div using rg_ex
    let Q_F : ℝ × (P × E) × (Fin k → ℝ) → ℝ :=
      fun y ↦ Q_F0 y + ∑ j : Fin N_F, β j y.2.1.1 * Q_s j (y.1, y.2.1.2, y.2.2)
    let R_F : Fin k → (P × E) × (Fin k → ℝ) → ℝ :=
      fun l z ↦ R_F0 l z + ∑ j : Fin N_F, β j z.1.1 * R_s j l (z.1.2, z.2)
    let Q_f : ℝ × (P × E) × (Fin k → ℝ) → ℝ :=
      fun y ↦ Q_f0 y + ∑ i : Fin M_f, α i y.2.1.1 * Q_g i (y.1, y.2.1.2, y.2.2)
    let R_f : Fin k → (P × E) × (Fin k → ℝ) → ℝ :=
      fun l z ↦ R_f0 l z + ∑ i : Fin M_f, α i z.1.1 * R_g i l (z.1.2, z.2)
    have hQF_at : ∀ p ∈ K, ContDiffAt ℝ ∞ Q_F (0, (p, 0), 0) := fun p hp ↦ by
      have hβ_at : ∀ j, ContDiffAt ℝ ∞ (β j) p := fun j ↦
        (hβ j).contDiffAt (hUP.mem_nhds (hKUP hp))
      refine hQF0_cd.contDiffAt.add (ContDiffAt.sum fun j _ ↦ ?_)
      have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × (P × E) × (Fin k → ℝ) ↦ β j y.2.1.1)
          (0, (p, 0), 0) :=
        (hβ_at j).comp (0, (p, 0), 0)
          (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
      have h2 : ContDiffAt ℝ ∞
          (fun y : ℝ × (P × E) × (Fin k → ℝ) ↦ Q_s j (y.1, y.2.1.2, y.2.2)) (0, (p, 0), 0) :=
        (hQs_flat j).contDiffAt.comp (0, (p, 0), 0) (contDiff_fst.prodMk
          ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk
            (contDiff_snd.comp contDiff_snd))).contDiffAt
      exact h1.mul h2
    have hRF_at : ∀ p ∈ K, ∀ l : Fin k, ContDiffAt ℝ ∞ (R_F l) ((p, 0), 0) := fun p hp l ↦ by
      have hβ_at : ∀ j, ContDiffAt ℝ ∞ (β j) p := fun j ↦
        (hβ j).contDiffAt (hUP.mem_nhds (hKUP hp))
      refine (hRF0_cd l).contDiffAt.add (ContDiffAt.sum fun j _ ↦ ?_)
      have h1 : ContDiffAt ℝ ∞ (fun z : (P × E) × (Fin k → ℝ) ↦ β j z.1.1) ((p, 0), 0) :=
        (hβ_at j).comp ((p, 0), 0) (contDiff_fst.comp contDiff_fst).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun z : (P × E) × (Fin k → ℝ) ↦ R_s j l (z.1.2, z.2))
          ((p, 0), 0) :=
        (hRs_flat j l).contDiffAt.comp ((p, 0), 0)
          ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
      exact h1.mul h2
    have hQf_at : ∀ p ∈ K, ContDiffAt ℝ ∞ Q_f (0, (p, 0), 0) := fun p hp ↦ by
      have hα_at : ∀ i, ContDiffAt ℝ ∞ (α i) p := fun i ↦
        (hα i).contDiffAt (hUP.mem_nhds (hKUP hp))
      refine hQf0_cd.contDiffAt.add (ContDiffAt.sum fun i _ ↦ ?_)
      have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × (P × E) × (Fin k → ℝ) ↦ α i y.2.1.1)
          (0, (p, 0), 0) :=
        (hα_at i).comp (0, (p, 0), 0)
          (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
      have h2 : ContDiffAt ℝ ∞
          (fun y : ℝ × (P × E) × (Fin k → ℝ) ↦ Q_g i (y.1, y.2.1.2, y.2.2)) (0, (p, 0), 0) :=
        (hQg_flat i).contDiffAt.comp (0, (p, 0), 0) (contDiff_fst.prodMk
          ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk
            (contDiff_snd.comp contDiff_snd))).contDiffAt
      exact h1.mul h2
    have hRf_at : ∀ p ∈ K, ∀ l : Fin k, ContDiffAt ℝ ∞ (R_f l) ((p, 0), 0) := fun p hp l ↦ by
      have hα_at : ∀ i, ContDiffAt ℝ ∞ (α i) p := fun i ↦
        (hα i).contDiffAt (hUP.mem_nhds (hKUP hp))
      refine (hRf0_cd l).contDiffAt.add (ContDiffAt.sum fun i _ ↦ ?_)
      have h1 : ContDiffAt ℝ ∞ (fun z : (P × E) × (Fin k → ℝ) ↦ α i z.1.1) ((p, 0), 0) :=
        (hα_at i).comp ((p, 0), 0) (contDiff_fst.comp contDiff_fst).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun z : (P × E) × (Fin k → ℝ) ↦ R_g i l (z.1.2, z.2))
          ((p, 0), 0) :=
        (hRg_flat i l).contDiffAt.comp ((p, 0), 0)
          ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
      exact h1.mul h2
    have hF_deriv_eq : ∀ p ∈ K, ∀ m : ℕ,
        iteratedDeriv m (fun t ↦ F (t, (p, 0))) 0 = iteratedDeriv m (fun t ↦ F₀ (t, (p, 0))) 0 := by
      intro p hp m
      have hF₀_cd : ContDiffAt ℝ ∞ (fun t ↦ F₀ (t, (p, 0))) 0 :=
        (hF₀.contDiffAt (x := (0, (p, 0))) (hU.mem_nhds (hKU ⟨rfl, hp, rfl⟩))).comp 0
          (contDiff_id.prodMk contDiff_const).contDiffAt
      have hs_flat_t : ∀ j, ContDiff.IsFlatAt (fun t : ℝ ↦ s j (t, 0)) 0 := fun j ↦
        isFlatAt_comp_clm (ContinuousLinearMap.inl ℝ ℝ E) (hs j)
      have hsum_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ ∑ j : Fin N_F, β j p * s j (t, 0)) 0 :=
        ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hs_flat_t j).contDiffAt
      have hF_slice : (fun t ↦ F (t, (p, 0))) =
          fun t ↦ F₀ (t, (p, 0)) + ∑ j : Fin N_F, β j p * s j (t, 0) := rfl
      rw [hF_slice, iteratedDeriv_fun_add (hF₀_cd.of_le (by simp)) (hsum_cd.of_le (by simp))]
      have hsum_zero : iteratedDeriv m (fun t : ℝ ↦ ∑ j : Fin N_F, β j p * s j (t, 0)) 0 = 0 := by
        rw [iteratedDeriv_fun_sum fun j _ ↦
          contDiffAt_const.mul ((hs_flat_t j).contDiffAt.of_le (by simp))]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hflat_mul : ContDiff.IsFlatAt (fun t : ℝ ↦ β j p * s j (t, 0)) 0 :=
          isFlatAt_mul_left contDiffAt_const (hs_flat_t j)
        rw [iteratedDeriv_eq_iteratedFDeriv, hflat_mul.iteratedFDeriv_eq_zero m]
        simp
      rw [hsum_zero, add_zero]
    have hF_div_loc : ∀ p ∈ K, ∀ᶠ y : ℝ × (P × E) × (Fin k → ℝ) in 𝓝 (0, (p, 0), 0),
        F (y.1, y.2.1) = weierstrassPolyReal k y.1 y.2.2 * Q_F y +
          ∑ l : Fin k, R_F l (y.2.1, y.2.2) * y.1 ^ (l : ℕ) := by
      intro p hp
      have ht_F0 : ∀ᶠ y : ℝ × (P × E) × (Fin k → ℝ) in 𝓝 (0, (p, 0), 0),
          y.1 ∈ Metric.ball (0 : ℝ) δ_F0 :=
        continuousAt_fst.tendsto.eventually (Metric.ball_mem_nhds 0 hδF0)
      have hq_F0 : ∀ᶠ y : ℝ × (P × E) × (Fin k → ℝ) in 𝓝 (0, (p, 0), 0), y.2.1 ∈ V_F0 :=
        (continuous_fst.comp continuous_snd).continuousAt.tendsto.eventually
          (hVF0_open.mem_nhds (hK'VF0 ⟨hp, rfl⟩))
      have ha_F0 : ∀ᶠ y : ℝ × (P × E) × (Fin k → ℝ) in 𝓝 (0, (p, 0), 0),
          y.2.2 ∈ Metric.ball (0 : Fin k → ℝ) δ_F0 :=
        (continuous_snd.comp continuous_snd).continuousAt.tendsto.eventually
          (Metric.ball_mem_nhds 0 hδF0)
      have hs_all : ∀ᶠ y : ℝ × (P × E) × (Fin k → ℝ) in 𝓝 (0, (p, 0), 0),
          ∀ j : Fin N_F, |y.1| ≤ r_s j ∧ ‖y.2.1.2‖ ≤ r_s j ∧ ‖y.2.2‖ ≤ 1 := by
        refine Filter.eventually_all.mpr fun j ↦ ?_
        have h1 : ∀ᶠ y : ℝ × (P × E) × (Fin k → ℝ) in 𝓝 (0, (p, 0), 0), |y.1| ≤ r_s j :=
          (continuous_abs.comp continuous_fst).continuousAt.tendsto.eventually
            (ge_mem_nhds (by simpa using hr_s0 j))
        have h2 : ∀ᶠ y : ℝ × (P × E) × (Fin k → ℝ) in 𝓝 (0, (p, 0), 0),
            ‖y.2.1.2‖ ≤ r_s j := by
          have hc : ContinuousAt (fun y : ℝ × (P × E) × (Fin k → ℝ) ↦ ‖y.2.1.2‖)
              (0, (p, 0), 0) :=
            (continuous_snd.comp (continuous_fst.comp continuous_snd)).norm.continuousAt
          exact hc.tendsto.eventually (ge_mem_nhds (by simpa using hr_s0 j))
        have h3 : ∀ᶠ y : ℝ × (P × E) × (Fin k → ℝ) in 𝓝 (0, (p, 0), 0), ‖y.2.2‖ ≤ 1 := by
          have hc : ContinuousAt (fun y : ℝ × (P × E) × (Fin k → ℝ) ↦ ‖y.2.2‖)
              (0, (p, 0), 0) :=
            (continuous_norm.comp (continuous_snd.comp continuous_snd)).continuousAt
          exact hc.tendsto.eventually (ge_mem_nhds (by simp))
        exact h1.and (h2.and h3)
      filter_upwards [ht_F0, hq_F0, ha_F0, hs_all] with y htF0 hqF0 haF0 hsj
      have h0 := hdiv_F0 y.1 htF0 y.2.1 hqF0 y.2.2 haF0
      have hjs : ∀ j : Fin N_F, s j (y.1, y.2.1.2) =
          weierstrassPolyReal k y.1 y.2.2 * Q_s j (y.1, y.2.1.2, y.2.2) +
            ∑ l : Fin k, R_s j l (y.2.1.2, y.2.2) * y.1 ^ (l : ℕ) := fun j ↦
        hr_s_div j y.1 y.2.1.2 y.2.2 (hsj j).1 (hsj j).2.1 (hsj j).2.2
      dsimp [F, Q_F, R_F]
      rw [h0]
      have hs_sum : ∑ j : Fin N_F, β j y.2.1.1 * s j (y.1, y.2.1.2) =
          weierstrassPolyReal k y.1 y.2.2 *
            (∑ j : Fin N_F, β j y.2.1.1 * Q_s j (y.1, y.2.1.2, y.2.2)) +
          ∑ l : Fin k,
            (∑ j : Fin N_F, β j y.2.1.1 * R_s j l (y.2.1.2, y.2.2)) * y.1 ^ (l : ℕ) := by
        simp_rw [hjs, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs_sum]
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      abel
    let R_F_vec : (P × E) × (Fin k → ℝ) → (Fin k → ℝ) := fun z l ↦ R_F l z
    have h_ift_data : ∀ p : K, ∃ (a_p : P × E → (Fin k → ℝ)) (ρ_p : ℝ),
        0 < ρ_p ∧ ContDiffAt ℝ ∞ a_p (p.1, 0) ∧ a_p (p.1, 0) = 0 ∧
        (∀ q ∈ Metric.ball (p.1, (0 : E)) ρ_p, ∀ v ∈ Metric.ball (0 : Fin k → ℝ) ρ_p,
          R_F_vec (q, v) = 0 ↔ a_p q = v) ∧
        (∀ᶠ q in 𝓝 (p.1, (0 : E)), R_F_vec (q, a_p q) = 0) := by
      intro p
      have hRF_vec_cd : ContDiffAt ℝ ∞ R_F_vec ((p.1, 0), 0) :=
        contDiffAt_pi.mpr (hRF_at p.1 p.2)
      obtain ⟨hR0, hinv⟩ := remainder_fderiv_inr_isInvertible
        (fun i hi ↦ (hF_deriv_eq p.1 p.2 i).trans (hF_van p.1 p.2 i hi))
        (by rw [hF_deriv_eq p.1 p.2 k]; exact hF_nz p.1 p.2)
        (hQF_at p.1 p.2) (hRF_at p.1 p.2) (hF_div_loc p.1 p.2)
      let a_p : P × E → (Fin k → ℝ) := hRF_vec_cd.implicitFunction (by simp) hinv
      have ha_cd : ContDiffAt ℝ ∞ a_p (p.1, 0) :=
        hRF_vec_cd.contDiffAt_implicitFunction (by simp) hinv
      have ha0 : a_p (p.1, 0) = 0 := hRF_vec_cd.implicitFunction_apply_self (by simp) hinv
      have hev_iff := hRF_vec_cd.eventually_apply_eq_iff_implicitFunction (by simp) hinv
      have hev_app := hRF_vec_cd.eventually_apply_implicitFunction (by simp) hinv
      have hRF0_vec : R_F_vec ((p.1, 0), 0) = 0 := funext hR0
      simp only [hRF0_vec] at hev_iff hev_app
      obtain ⟨ρ_p, hρ0, hρ_sub⟩ := Metric.mem_nhds_iff.mp hev_iff
      refine ⟨a_p, ρ_p, hρ0, ha_cd, ha0, fun q hq v hv ↦ hρ_sub ?_, hev_app⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hq, hv⟩
    choose a_loc ρ_loc hρ_loc0 ha_loc_cd ha_loc0 hiff_loc hev_loc using h_ift_data
    obtain ⟨t, hKt⟩ := hK.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (ρ_loc p))
      (fun _ ↦ Metric.isOpen_ball)
      (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ_loc0 ⟨p, hp⟩)⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hKne
      obtain ⟨p₁, hp₁, _⟩ := Set.mem_iUnion₂.mp (hKt hp₀)
      exact ⟨p₁, hp₁⟩
    let ε : ℝ := min (1 : ℝ) (t.inf' ht_ne ρ_loc)
    have hε0 : 0 < ε := lt_min zero_lt_one ((Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ hρ_loc0 p)
    have hε1 : ε ≤ 1 := min_le_left _ _
    classical
    let a_sol : P × E → (Fin k → ℝ) := fun q ↦
      if h : ∃ v : Fin k → ℝ, ‖v‖ < ε ∧ R_F_vec (q, v) = 0 then Classical.choose h else 0
    have ha_sol_prop : ∀ p (hp : p ∈ K),
        (a_sol =ᶠ[𝓝 (p, (0 : E))] a_loc ⟨p, hp⟩) ∧
        ContDiffAt ℝ ∞ a_sol (p, 0) ∧ a_sol (p, 0) = 0 ∧
        (∀ᶠ q in 𝓝 (p, (0 : E)), ‖a_sol q‖ < ε ∧ R_F_vec (q, a_sol q) = 0) := by
      intro p hp
      obtain ⟨pᵢ, hpᵢt, hpᵢ_ball⟩ := Set.mem_iUnion₂.mp (hKt hp)
      have hε_le : ε ≤ ρ_loc pᵢ := (min_le_right _ _).trans (Finset.inf'_le ρ_loc hpᵢt)
      have hp_mem : (p, (0 : E)) ∈ Metric.ball (pᵢ.1, (0 : E)) (ρ_loc pᵢ) := by
        simpa [Metric.mem_ball, Prod.dist_eq] using hpᵢ_ball
      have hball_nhds : ∀ᶠ q in 𝓝 (p, (0 : E)), q ∈ Metric.ball (pᵢ.1, (0 : E)) (ρ_loc pᵢ) :=
        Metric.isOpen_ball.mem_nhds hp_mem
      have ha_small : ∀ᶠ q in 𝓝 (p, (0 : E)), ‖a_loc ⟨p, hp⟩ q‖ < ε := by
        have htend : Tendsto (fun q ↦ ‖a_loc ⟨p, hp⟩ q‖) (𝓝 (p, (0 : E))) (𝓝 0) := by
          have hcont := (ha_loc_cd ⟨p, hp⟩).continuousAt.norm.tendsto
          simpa [ha_loc0 ⟨p, hp⟩] using hcont
        exact htend.eventually (Iio_mem_nhds hε0)
      have hev_sol : a_sol =ᶠ[𝓝 (p, (0 : E))] a_loc ⟨p, hp⟩ := by
        filter_upwards [hball_nhds, ha_small, hev_loc ⟨p, hp⟩] with q hq hnorm hRz
        have hex : ∃ v : Fin k → ℝ, ‖v‖ < ε ∧ R_F_vec (q, v) = 0 := ⟨a_loc ⟨p, hp⟩ q, hnorm, hRz⟩
        have hch := Classical.choose_spec hex
        have ha_q_ball : a_loc ⟨p, hp⟩ q ∈ Metric.ball (0 : Fin k → ℝ) (ρ_loc pᵢ) := by
          rw [Metric.mem_ball, dist_zero_right]; exact hnorm.trans_le hε_le
        have hch_ball : Classical.choose hex ∈ Metric.ball (0 : Fin k → ℝ) (ρ_loc pᵢ) := by
          rw [Metric.mem_ball, dist_zero_right]; exact hch.1.trans_le hε_le
        have heq1 := (hiff_loc pᵢ q hq _ ha_q_ball).mp hRz
        have heq2 := (hiff_loc pᵢ q hq _ hch_ball).mp hch.2
        simp only [a_sol, hex, ↓reduceDIte]
        exact heq2.symm.trans heq1
      refine ⟨hev_sol, (ha_loc_cd ⟨p, hp⟩).congr_of_eventuallyEq hev_sol,
        hev_sol.self_of_nhds.trans (ha_loc0 ⟨p, hp⟩), ?_⟩
      filter_upwards [hev_sol, ha_small, hev_loc ⟨p, hp⟩] with q hq hn hRz
      rw [hq]
      exact ⟨hn, hRz⟩
    let u : ℝ × (P × E) → ℝ := fun z ↦ Q_F (z.1, z.2, a_sol z.2)
    let q : ℝ × (P × E) → ℝ := fun z ↦ Q_f (z.1, z.2, a_sol z.2) / u z
    let r : Fin k → P × E → ℝ := fun l z ↦ R_f l (z, a_sol z)
    have hdiv_all : ∀ p ∈ K,
        ContDiffAt ℝ ∞ q (0, (p, 0)) ∧ (∀ l : Fin k, ContDiffAt ℝ ∞ (r l) (p, 0)) ∧
        ∀ᶠ z : ℝ × (P × E) in 𝓝 (0, (p, 0)),
          f z = F z * q z + ∑ l : Fin k, r l z.2 * z.1 ^ (l : ℕ) := by
      intro p hp
      obtain ⟨_, ha_sol_cd, ha_sol0, ha_sol_ev⟩ := ha_sol_prop p hp
      have harg_q : ContDiffAt ℝ ∞
          (fun z : ℝ × (P × E) ↦ (z.1, z.2, a_sol z.2)) (0, (p, 0)) :=
        contDiffAt_fst.prodMk
          (contDiffAt_snd.prodMk (ha_sol_cd.comp (0, (p, 0)) contDiff_snd.contDiffAt))
      have harg_r : ContDiffAt ℝ ∞ (fun z : P × E ↦ (z, a_sol z)) (p, 0) :=
        contDiffAt_id.prodMk ha_sol_cd
      have hQF0' : ContDiffAt ℝ ∞ Q_F (0, (p, 0), a_sol (p, 0)) := by
        simpa only [ha_sol0] using hQF_at p hp
      have hQf0' : ContDiffAt ℝ ∞ Q_f (0, (p, 0), a_sol (p, 0)) := by
        simpa only [ha_sol0] using hQf_at p hp
      have hRf0' : ∀ l : Fin k, ContDiffAt ℝ ∞ (R_f l) ((p, 0), a_sol (p, 0)) := fun l ↦ by
        simpa only [ha_sol0] using hRf_at p hp l
      have hu_cd : ContDiffAt ℝ ∞ u (0, (p, 0)) :=
        ContDiffAt.comp (g := Q_F) (f := fun z : ℝ × (P × E) ↦ (z.1, z.2, a_sol z.2))
          (0, (p, 0)) hQF0' harg_q
      have hu0 : u (0, (p, 0)) ≠ 0 := by
        have hQF_slice_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Q_F (t, (p, 0), 0)) 0 :=
          ContDiffAt.comp (g := Q_F)
            (f := fun t : ℝ ↦ (t, (p, (0 : E)), (0 : Fin k → ℝ))) 0 (hQF_at p hp)
            (contDiffAt_id.prodMk contDiffAt_const)
        have hten : Tendsto
            (fun t : ℝ ↦ ((t, (p, (0 : E)), (0 : Fin k → ℝ)) : ℝ × (P × E) × (Fin k → ℝ)))
            (𝓝 0) (𝓝 ((0 : ℝ), (p, (0 : E)), (0 : Fin k → ℝ))) :=
          (continuous_id.prodMk continuous_const).continuousAt.tendsto
        have hdiv_t : ∀ᶠ t : ℝ in 𝓝 0,
            F (t, (p, 0)) = t ^ k * Q_F (t, (p, 0), 0) +
              ∑ l : Fin k, R_F l ((p, 0), 0) * t ^ (l : ℕ) := by
          filter_upwards [hten.eventually (hF_div_loc p hp)] with t ht
          simpa [weierstrassPolyReal_apply] using ht
        have htk_cd : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ k) 0 :=
          ((contDiff_id.pow k : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ k)).contDiffAt).of_le (by simp)
        have hqv := malgrange_quotient_value_eq htk_cd (hQF_slice_cd.of_le (by simp))
          (fun i hi ↦ by rw [iteratedDeriv_fun_pow_zero]; simp [hi.ne]) hdiv_t
        simp only [iteratedDeriv_fun_pow_zero, ↓reduceIte] at hqv
        intro hu_zero
        have hQ00 : Q_F (0, (p, 0), 0) = 0 := by simpa [u, ha_sol0] using hu_zero
        rw [hQ00, mul_zero, hF_deriv_eq p hp k] at hqv
        exact hF_nz p hp hqv
      refine ⟨(ContDiffAt.comp (g := Q_f) (f := fun z : ℝ × (P × E) ↦ (z.1, z.2, a_sol z.2))
          (0, (p, 0)) hQf0' harg_q).div hu_cd hu0,
        fun l ↦ ContDiffAt.comp (g := R_f l) (f := fun z : P × E ↦ (z, a_sol z))
          (p, 0) (hRf0' l) harg_r, ?_⟩
      have hten_q : Tendsto (fun z : ℝ × (P × E) ↦ (z.1, z.2, a_sol z.2))
          (𝓝 (0, (p, 0))) (𝓝 (0, (p, 0), 0)) := by
        simpa only [ha_sol0] using harg_q.continuousAt.tendsto
      have ht_f0 : ∀ᶠ z : ℝ × (P × E) in 𝓝 (0, (p, 0)), z.1 ∈ Metric.ball (0 : ℝ) δ_f0 :=
        continuousAt_fst.tendsto.eventually (Metric.ball_mem_nhds 0 hδf0)
      have hq_f0 : ∀ᶠ z : ℝ × (P × E) in 𝓝 (0, (p, 0)), z.2 ∈ V_f0 :=
        continuousAt_snd.tendsto.eventually (hVf0_open.mem_nhds (hK'Vf0 ⟨hp, rfl⟩))
      have ha_f0 : ∀ᶠ z : ℝ × (P × E) in 𝓝 (0, (p, 0)),
          a_sol z.2 ∈ Metric.ball (0 : Fin k → ℝ) δ_f0 := by
        have hcont : ContinuousAt (fun z : ℝ × (P × E) ↦ a_sol z.2) (0, (p, 0)) :=
          ContinuousAt.comp (g := a_sol) (f := Prod.snd) ha_sol_cd.continuousAt
            (continuousAt_snd (p := ((0 : ℝ), (p, (0 : E)))))
        have hmem : Metric.ball (0 : Fin k → ℝ) δ_f0 ∈ 𝓝 (a_sol (p, 0)) := by
          rw [ha_sol0]
          exact Metric.ball_mem_nhds 0 hδf0
        exact hcont.tendsto.eventually hmem
      have hg_all : ∀ᶠ z : ℝ × (P × E) in 𝓝 (0, (p, 0)),
          ∀ i : Fin M_f, |z.1| ≤ r_g i ∧ ‖z.2.2‖ ≤ r_g i := by
        refine Filter.eventually_all.mpr fun i ↦ ?_
        have h1 : ∀ᶠ z : ℝ × (P × E) in 𝓝 (0, (p, 0)), |z.1| ≤ r_g i :=
          (continuous_abs.comp continuous_fst).continuousAt.tendsto.eventually
            (ge_mem_nhds (by simpa using hr_g0 i))
        have h2 : ∀ᶠ z : ℝ × (P × E) in 𝓝 (0, (p, 0)), ‖z.2.2‖ ≤ r_g i :=
          ((continuous_snd.comp continuous_snd).norm).continuousAt.tendsto.eventually
            (ge_mem_nhds (by simpa using hr_g0 i))
        exact h1.and h2
      have ha_sol_z : ∀ᶠ z : ℝ × (P × E) in 𝓝 (0, (p, 0)),
          ‖a_sol z.2‖ < ε ∧ R_F_vec (z.2, a_sol z.2) = 0 :=
        (continuousAt_snd (p := ((0 : ℝ), (p, (0 : E))))).tendsto.eventually ha_sol_ev
      filter_upwards [hten_q.eventually (hF_div_loc p hp), ht_f0, hq_f0, ha_f0, hg_all, ha_sol_z,
        hu_cd.continuousAt.eventually_ne hu0] with z hFz htf0 hqf0 haf0 hgi ha_z huz
      have hFz' : F z = weierstrassPolyReal k z.1 (a_sol z.2) * u z := by
        have hRz : ∀ l : Fin k, R_F l (z.2, a_sol z.2) = 0 := fun l ↦ congrFun ha_z.2 l
        simpa [u, hRz] using hFz
      have hf0z := hdiv_f0 z.1 htf0 z.2 hqf0 (a_sol z.2) haf0
      have ha1 : ‖a_sol z.2‖ ≤ 1 := ha_z.1.le.trans hε1
      have hgi_z : ∀ i : Fin M_f, g i (z.1, z.2.2) =
          weierstrassPolyReal k z.1 (a_sol z.2) * Q_g i (z.1, z.2.2, a_sol z.2) +
            ∑ l : Fin k, R_g i l (z.2.2, a_sol z.2) * z.1 ^ (l : ℕ) := fun i ↦
        hr_g_div i z.1 z.2.2 (a_sol z.2) (hgi i).1 (hgi i).2 ha1
      have hf_eq_wp : f z = weierstrassPolyReal k z.1 (a_sol z.2) * Q_f (z.1, z.2, a_sol z.2) +
          ∑ l : Fin k, r l z.2 * z.1 ^ (l : ℕ) := by
        dsimp [f, Q_f, r, R_f]
        rw [hf0z]
        have hg_sum : ∑ i : Fin M_f, α i z.2.1 * g i (z.1, z.2.2) =
            weierstrassPolyReal k z.1 (a_sol z.2) *
              (∑ i : Fin M_f, α i z.2.1 * Q_g i (z.1, z.2.2, a_sol z.2)) +
            ∑ l : Fin k,
              (∑ i : Fin M_f, α i z.2.1 * R_g i l (z.2.2, a_sol z.2)) * z.1 ^ (l : ℕ) := by
          simp_rw [hgi_z, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hg_sum]
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
        abel
      rw [hf_eq_wp, hFz']
      have hmul : weierstrassPolyReal k z.1 (a_sol z.2) * u z * q z =
          weierstrassPolyReal k z.1 (a_sol z.2) * Q_f (z.1, z.2, a_sol z.2) := by
        dsimp [q]
        field_simp [huz]
      rw [hmul]
    have hloc_cube : ∀ p : K, ∃ ρ_p > (0 : ℝ),
        ∀ t ∈ Metric.ball (0 : ℝ) ρ_p, ∀ p' ∈ Metric.ball p.1 ρ_p, ∀ x ∈ Metric.ball (0 : E) ρ_p,
          f (t, (p', x)) = F (t, (p', x)) * q (t, (p', x)) +
            ∑ l : Fin k, r l (p', x) * t ^ (l : ℕ) := by
      intro p
      obtain ⟨ρ_p, hρ0, hρ_sub⟩ := Metric.mem_nhds_iff.mp (hdiv_all p.1 p.2).2.2
      refine ⟨ρ_p, hρ0, fun t ht p' hp' x hx ↦ hρ_sub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      exact ⟨ht, hp', hx⟩
    choose ρ_cube hρ_cube0 hcube_eq using hloc_cube
    obtain ⟨s, hKs⟩ := hK.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (ρ_cube p))
      (fun _ ↦ Metric.isOpen_ball)
      (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ_cube0 ⟨p, hp⟩)⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hKne
      obtain ⟨p₁, hp₁, _⟩ := Set.mem_iUnion₂.mp (hKs hp₀)
      exact ⟨p₁, hp₁⟩
    let V : Set P := ⋃ p ∈ s, Metric.ball p.1 (ρ_cube p)
    let δ : ℝ := s.inf' hs_ne ρ_cube
    have hδ0 : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ hρ_cube0 p
    refine ⟨q, r, V, δ, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, hKs, hδ0,
      fun p hp ↦ (hdiv_all p hp).1, fun l p hp ↦ (hdiv_all p hp).2.1 l, ?_⟩
    intro t ht p' hp' x' hx'
    obtain ⟨p₀, hp₀s, hp₀⟩ := Set.mem_iUnion₂.mp hp'
    have hδ_le : δ ≤ ρ_cube p₀ := Finset.inf'_le ρ_cube hp₀s
    exact hcube_eq p₀ t (Metric.ball_subset_ball hδ_le ht) p' hp₀ x'
      (Metric.ball_subset_ball hδ_le hx')

/-- **Compact-parameter $C^\infty$ Malgrange division**: specializes
`malgrange_division_compact_add_flat` to the unperturbed case (`M_f = 0`, `N_F = 0`), dividing
`f(t, p, x)` by `F(t, p, x)` on an open neighborhood `ball 0 δ ×ˢ V ×ˢ ball 0 δ` of
`{0} × K × {0}`. -/
theorem malgrange_division_compact
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) {K : Set P} {U : Set (ℝ × (P × E))} {f F : ℝ × (P × E) → ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : ({(0 : ℝ)} ×ˢ (K ×ˢ {(0 : E)})) ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hF : ContDiffOn ℝ ∞ F U)
    (hF_van : ∀ p ∈ K, ∀ i < k, iteratedDeriv i (fun t ↦ F (t, (p, 0))) 0 = 0)
    (hF_nz : ∀ p ∈ K, iteratedDeriv k (fun t ↦ F (t, (p, 0))) 0 ≠ 0) :
    ∃ (q : ℝ × (P × E) → ℝ) (r : Fin k → P × E → ℝ) (V : Set P) (δ : ℝ),
      IsOpen V ∧ K ⊆ V ∧ 0 < δ ∧
      (∀ p ∈ K, ContDiffAt ℝ ∞ q (0, (p, 0))) ∧
      (∀ j : Fin k, ∀ p ∈ K, ContDiffAt ℝ ∞ (r j) (p, 0)) ∧
      ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ p ∈ V, ∀ x ∈ Metric.ball (0 : E) δ,
        f (t, (p, x)) = F (t, (p, x)) * q (t, (p, x)) +
          ∑ l : Fin k, r l (p, x) * t ^ (l : ℕ) := by
  obtain ⟨q, r, V, δ, hV, hKV, hδ, hq, hr, hdiv⟩ :=
    malgrange_division_compact_add_flat (α := fun (_ : Fin 0) (_ : P) ↦ (0 : ℝ))
      (g := fun (_ : Fin 0) (_ : ℝ × E) ↦ (0 : ℝ))
      (β := fun (_ : Fin 0) (_ : P) ↦ (0 : ℝ))
      (s := fun (_ : Fin 0) (_ : ℝ × E) ↦ (0 : ℝ))
      k 0 0 hK isOpen_univ (Set.subset_univ K) hU hKU hf hF
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
      hF_van hF_nz
  refine ⟨q, r, V, δ, hV, hKV, hδ, hq, hr, fun t ht p hp x hx ↦ ?_⟩
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hdiv t ht p hp x hx

/-! ### 5. Non-Vacuity Witnesses -/

/-- **Non-vacuity preparation witness**: applying `malgrange_preparation` at order `2` to the
non-polynomial divisor `F (t, x) = (t ^ 2 + x) * (1 + t ^ 2 + x ^ 2)` at `(0, 0)` yields a
non-vanishing unit `u` with `u (0, 0) = 1` and remainder coefficients `a` with `a j 0 = 0` and
`deriv (a 0) 0 = 1`. -/
theorem malgrange_preparation_witness :
    ∃ (u : ℝ × ℝ → ℝ) (a : Fin 2 → ℝ → ℝ),
      ContDiffAt ℝ ∞ u (0, 0) ∧ u (0, 0) = 1 ∧
      (∀ j : Fin 2, ContDiffAt ℝ ∞ (a j) 0 ∧ a j 0 = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        (p.1 ^ 2 + p.2) * (1 + p.1 ^ 2 + p.2 ^ 2) =
          u p * (p.1 ^ 2 + ∑ j : Fin 2, a j p.2 * p.1 ^ (j : ℕ))) ∧
      deriv (a 0) 0 = 1 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2) * (1 + p.1 ^ 2 + p.2 ^ 2)
  have hF_cd : ContDiffAt ℝ ∞ F (0, 0) :=
    (((contDiff_fst.pow 2).add contDiff_snd).mul
      ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2))).contDiffAt
  have hF_slice : (fun t : ℝ ↦ F (t, 0)) = fun t : ℝ ↦ t ^ 2 + t ^ 4 := by
    ext t; dsimp [F]; ring
  have hF_van : ∀ i < 2, iteratedDeriv i (fun t ↦ F (t, 0)) 0 = 0 := fun i hi ↦ by
    rw [hF_slice, iteratedDeriv_fun_add ((contDiff_id.pow 2).contDiffAt)
      ((contDiff_id.pow 4).contDiffAt), iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    interval_cases i <;> simp
  have hF_nz : iteratedDeriv 2 (fun t ↦ F (t, 0)) 0 ≠ 0 := by
    rw [hF_slice, iteratedDeriv_fun_add ((contDiff_id.pow 2).contDiffAt)
      ((contDiff_id.pow 4).contDiffAt), iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    norm_num
  obtain ⟨u, a, hu_cd, _, ha_cd, hF_eq⟩ := malgrange_preparation 2 hF_cd hF_van hF_nz
  have hten_t : Tendsto (fun t : ℝ ↦ (t, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hdiv_t : ∀ᶠ t : ℝ in 𝓝 0,
      (t ^ 2 + t ^ 4 : ℝ) = t ^ 2 * u (t, 0) + ∑ j : Fin 2, (0 : ℝ) * t ^ (j : ℕ) := by
    filter_upwards [hten_t.eventually hF_eq] with t ht
    have ht' : F (t, 0) = u (t, 0) * (t ^ 2 + ∑ j : Fin 2, a j 0 * t ^ (j : ℕ)) := ht
    rw [show F (t, 0) = t ^ 2 + t ^ 4 from congrFun hF_slice t] at ht'
    simp only [(ha_cd 0).2, (ha_cd 1).2, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_mul,
      add_zero, pow_zero, pow_one, mul_one] at ht' ⊢
    linarith
  have h_arg : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t, (0 : ℝ))) 0 :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hu_slice_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ u (t, 0)) 0 :=
    ContDiffAt.comp (g := u) (f := fun t : ℝ ↦ (t, (0 : ℝ))) 0 hu_cd h_arg
  have hu00 : u (0, 0) = 1 := by
    have ht2_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 2) 0 :=
      ((contDiff_id.pow 2 : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 2)).contDiffAt).of_le (by simp)
    have ht4_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 4) 0 :=
      ((contDiff_id.pow 4 : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 4)).contDiffAt).of_le (by simp)
    have hqv := malgrange_quotient_value_eq (k := 2) ht2_cd (hu_slice_cd.of_le (by simp))
      (fun i hi ↦ by
        rw [show (fun t : ℝ ↦ t ^ 2) = fun t ↦ t ^ 2 from rfl, iteratedDeriv_fun_pow_zero]
        simp [hi.ne])
      hdiv_t
    rw [iteratedDeriv_fun_add ht2_cd ht4_cd, iteratedDeriv_fun_pow_zero,
      iteratedDeriv_fun_pow_zero] at hqv
    norm_num at hqv
    linarith
  refine ⟨u, a, hu_cd, hu00, ha_cd, hF_eq, ?_⟩
  have hten_x : Tendsto (fun x : ℝ ↦ ((0 : ℝ), x)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have heq_x : (fun x : ℝ ↦ x * (1 + x ^ 2)) =ᶠ[𝓝 0] fun x : ℝ ↦ u (0, x) * a 0 x := by
    filter_upwards [hten_x.eventually hF_eq] with x hx
    have hx' : F (0, x) = u (0, x) * ((0 : ℝ) ^ 2 + ∑ j : Fin 2, a j x * (0 : ℝ) ^ (j : ℕ)) := hx
    simpa [F, Fin.sum_univ_two] using hx'
  have hdu : DifferentiableAt ℝ (fun x : ℝ ↦ u (0, x)) 0 :=
    (hu_cd.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hda : DifferentiableAt ℝ (a 0) 0 := (ha_cd 0).1.differentiableAt (by simp)
  have hd_eq : deriv (fun x : ℝ ↦ x * (1 + x ^ 2)) 0 =
      deriv (fun x : ℝ ↦ u (0, x) * a 0 x) 0 := heq_x.deriv_eq
  have h1x2 : DifferentiableAt ℝ (fun x : ℝ ↦ (1 : ℝ) + x ^ 2) 0 :=
    (differentiableAt_const (1 : ℝ)).add (differentiableAt_fun_id.pow 2)
  rw [deriv_fun_mul differentiableAt_fun_id h1x2, deriv_id'', deriv_fun_mul hdu hda,
    (ha_cd 0).2, hu00] at hd_eq
  norm_num at hd_eq
  linarith

/-- **Non-vacuity division witness**: applying `malgrange_division` at order `2` to
`f (t, x) = t ^ 2 + 3 * x + 2` and `F (t, x) = (t ^ 2 + x) * (1 + t ^ 2 + x ^ 2)` at `(0, 0)`
produces smooth quotient and remainder germs with `q (0, 0) = 1`, `r 0 0 = 2`, `r 1 0 = 0`, and
`deriv (r 0) 0 = 2`. -/
theorem malgrange_division_witness :
    ∃ (q : ℝ × ℝ → ℝ) (r : Fin 2 → ℝ → ℝ),
      ContDiffAt ℝ ∞ q (0, 0) ∧ (∀ j : Fin 2, ContDiffAt ℝ ∞ (r j) 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        p.1 ^ 2 + 3 * p.2 + 2 =
          (p.1 ^ 2 + p.2) * (1 + p.1 ^ 2 + p.2 ^ 2) * q p +
            ∑ j : Fin 2, r j p.2 * p.1 ^ (j : ℕ)) ∧
      q (0, 0) = 1 ∧ r 0 0 = 2 ∧ r 1 0 = 0 ∧ deriv (r 0) 0 = 2 := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + 3 * p.2 + 2
  let F : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2) * (1 + p.1 ^ 2 + p.2 ^ 2)
  have hf_cd : ContDiffAt ℝ ∞ f (0, 0) :=
    (((contDiff_fst.pow 2).add (contDiff_const.mul contDiff_snd)).add contDiff_const).contDiffAt
  have hF_cd : ContDiffAt ℝ ∞ F (0, 0) :=
    (((contDiff_fst.pow 2).add contDiff_snd).mul
      ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2))).contDiffAt
  have hF_slice : (fun t : ℝ ↦ F (t, 0)) = fun t : ℝ ↦ t ^ 2 + t ^ 4 := by
    ext t; dsimp [F]; ring
  have hF_van : ∀ i < 2, iteratedDeriv i (fun t ↦ F (t, 0)) 0 = 0 := fun i hi ↦ by
    rw [hF_slice, iteratedDeriv_fun_add ((contDiff_id.pow 2).contDiffAt)
      ((contDiff_id.pow 4).contDiffAt), iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    interval_cases i <;> simp
  have hF_nz : iteratedDeriv 2 (fun t ↦ F (t, 0)) 0 ≠ 0 := by
    rw [hF_slice, iteratedDeriv_fun_add ((contDiff_id.pow 2).contDiffAt)
      ((contDiff_id.pow 4).contDiffAt), iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    norm_num
  obtain ⟨q, r, hq_cd, hr_cd, hdiv⟩ := malgrange_division 2 hf_cd hF_cd hF_van hF_nz
  have hten_t : Tendsto (fun t : ℝ ↦ (t, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hdiv_t : ∀ᶠ t : ℝ in 𝓝 0,
      f (t, 0) = F (t, 0) * q (t, 0) + ∑ j : Fin 2, r j 0 * t ^ (j : ℕ) :=
    hten_t.eventually hdiv
  have h_arg : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t, (0 : ℝ))) 0 :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hF_slice_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ F (t, 0)) 0 :=
    ContDiffAt.comp (g := F) (f := fun t : ℝ ↦ (t, (0 : ℝ))) 0 hF_cd h_arg
  have hq_slice_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ q (t, 0)) 0 :=
    ContDiffAt.comp (g := q) (f := fun t : ℝ ↦ (t, (0 : ℝ))) 0 hq_cd h_arg
  have hrem0 := malgrange_remainder_eq_taylor (k := 2) (hF_slice_cd.of_le (by simp))
    (hq_slice_cd.of_le (by simp)) hF_van hdiv_t 0
  have hrem1 := malgrange_remainder_eq_taylor (k := 2) (hF_slice_cd.of_le (by simp))
    (hq_slice_cd.of_le (by simp)) hF_van hdiv_t 1
  have hf_slice : (fun t : ℝ ↦ f (t, 0)) = fun t : ℝ ↦ t ^ 2 + 2 := by
    ext t; simp [f]
  have hr00 : r 0 0 = 2 := by
    rw [hrem0, hf_slice]
    simp
  have hr10 : r 1 0 = 0 := by
    rw [hrem1, hf_slice, Fin.val_one, iteratedDeriv_one, deriv_add_const, deriv_pow_field]
    norm_num
  have hq00 : q (0, 0) = 1 := by
    have hqv := malgrange_quotient_value_eq (k := 2) (hF_slice_cd.of_le (by simp))
      (hq_slice_cd.of_le (by simp)) hF_van hdiv_t
    rw [hf_slice, hF_slice] at hqv
    rw [iteratedDeriv_fun_add (contDiff_id.pow 2).contDiffAt contDiffAt_const,
      iteratedDeriv_fun_add (contDiff_id.pow 2).contDiffAt (contDiff_id.pow 4).contDiffAt] at hqv
    simp only [iteratedDeriv_fun_pow_zero, iteratedDeriv_const, ↓reduceIte] at hqv
    norm_num at hqv
    linarith
  refine ⟨q, r, hq_cd, hr_cd, hdiv, hq00, hr00, hr10, ?_⟩
  have hten_x : Tendsto (fun x : ℝ ↦ ((0 : ℝ), x)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have heq_x : (fun x : ℝ ↦ 3 * x + 2) =ᶠ[𝓝 0] fun x : ℝ ↦ x * (1 + x ^ 2) * q (0, x) + r 0 x := by
    filter_upwards [hten_x.eventually hdiv] with x hx
    simpa [f, F, Fin.sum_univ_two] using hx
  have hd_eq : deriv (fun x : ℝ ↦ 3 * x + 2) 0 =
      deriv (fun x : ℝ ↦ x * (1 + x ^ 2) * q (0, x) + r 0 x) 0 := heq_x.deriv_eq
  have hq_diff : DifferentiableAt ℝ (fun x : ℝ ↦ q (0, x)) 0 :=
    (hq_cd.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hr_diff : DifferentiableAt ℝ (r 0) 0 := (hr_cd 0).differentiableAt (by simp)
  have h1x2 : DifferentiableAt ℝ (fun x : ℝ ↦ (1 : ℝ) + x ^ 2) 0 :=
    (differentiableAt_const (1 : ℝ)).add (differentiableAt_fun_id.pow 2)
  have hFx_da : DifferentiableAt ℝ (fun x : ℝ ↦ x * (1 + x ^ 2)) 0 :=
    differentiableAt_fun_id.mul h1x2
  rw [deriv_add_const, deriv_const_mul_id, deriv_fun_add (hFx_da.fun_mul hq_diff) hr_diff,
    deriv_fun_mul hFx_da hq_diff, deriv_fun_mul differentiableAt_fun_id h1x2,
    deriv_id'', hq00] at hd_eq
  norm_num at hd_eq
  linarith

end MalgrangeDivision
