/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorTheory.LeibnizOperator.ExpLinear

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The König–Milman Representation Theorem for Non-Additive Leibniz Operators

This file proves **König–Milman's Theorem** (H. König and V. Milman, *Operator Relations
Characterizing Derivatives*, Birkhäuser, 2018, Theorem 3.1) under standard Lean axioms: for every
open subset `I ⊆ ℝ`, every regularity order `k : ℕ`, and every operator `T : C^k(I, ℝ) → C(I, ℝ)`
with **no** a priori linearity, additivity, locality, or operator-continuity assumptions, `T`
satisfies the Leibniz product rule
`T (f * g) = T f * g + f * T g`
if and only if there exist continuous coefficient functions `c d : C(I, ℝ)` such that
* for `1 ≤ k`,
  `T f = c * PaperLib.ContinuousMap.mulLogNorm f + d * PaperLib.ContMDiffMap.openDeriv hk f`, and
* for `k = 0`, `T f = c * PaperLib.ContinuousMap.mulLogNorm f`.

Furthermore, `c` (for all `k : ℕ`) and `(c, d)` (for `1 ≤ k`) are uniquely determined by `T`. We
complement the representation theorem with two sharpness and separation witnesses:
1. on any nonempty open set `I ⊆ ℝ`, `f ↦ PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ))`
   satisfies the Leibniz rule on `C^k(I, ℝ)` yet is non-additive (`T (1 + 1) ≠ T 1 + T 1`);
2. if continuity of the target functions in `C(I, ℝ)` is relaxed to arbitrary functions `I → ℝ`,
   a discontinuous `ℚ`-linear functional `α : ℝ →+ ℝ` vanishing at `1` induces a twisted entropy
   Leibniz operator `f ↦ (x ↦ PaperLib.Real.twistedMulLog α (f x))` whose image on the coordinate
   function `f(x) = x` fails to be continuous at `0`.

## Main definitions

* `PaperLib.Real.twistedMulLog`: twisted entropy map `x ↦ x * α (log |x|)` (`0` at `0`)
  associated to an additive map `α : ℝ →+ ℝ`.

## Main results

* `PaperLib.ContMDiffMap.isLeibniz_iff_exists_mulLogNorm_add_openDeriv`,
  `PaperLib.ContMDiffMap.isLeibnizMap_iff_exists_mulLogNorm_add_openDeriv`: **König–Milman's
  Theorem** for all `k : ℕ` on `I : TopologicalSpace.Opens ℝ`.
* `PaperLib.ContMDiffMap.isLeibniz_iff_exists_mulLogNorm_add_openDeriv_of_one_le`,
  `PaperLib.ContMDiffMap.mulLogNorm_add_openDeriv_unique`,
  `PaperLib.ContMDiffMap.existsUnique_mulLogNorm_add_openDeriv_of_isLeibniz`: the `1 ≤ k`
  representation and uniqueness of `(c, d)`.
* `PaperLib.ContMDiffMap.isLeibniz_iff_exists_mulLogNorm_of_zero`,
  `PaperLib.ContinuousMap.isLeibnizMap_iff_exists_mulLogNorm`,
  `PaperLib.ContinuousMap.existsUnique_mulLogNorm_of_isLeibnizMap`: the `k = 0` representation and
  uniqueness on `C^0(I, ℝ)` and `C(I, ℝ)`.
* `PaperLib.ContMDiffMap.isLeibniz_iff_exists_mulLogNorm_add_openDeriv_set`,
  `PaperLib.ContMDiffMap.isLeibniz_iff_exists_mulLogNorm_add_deriv_real`: unbundled `{I : Set ℝ}`
  (`IsOpen I`) and global `ℝ` formulations of König–Milman's Theorem.
* `PaperLib.ContMDiffMap.isLeibniz_and_not_additive_mulLogNorm`: non-additivity separation witness
  in `C(I, ℝ)`.
* `PaperLib.ContMDiffMap.exists_isLeibniz_into_pi_not_continuousAt_zero`: discontinuous Leibniz
  operator into `I → ℝ` when codomain continuity is dropped.

## References

* H. König and V. Milman, *Operator Relations Characterizing Derivatives*, Springer, 2018.
  DOI: `10.1007/978-3-030-00241-1`.
* H. König and V. Milman, *Characterizing the derivative and the entropy function by the Leibniz
  rule*, Journal of Functional Analysis **261** (2011), no. 5, 1325–1344.
  DOI: `10.1016/j.jfa.2011.05.003`.
* J. Aczél and J. Dhombres, *Functional Equations in Several Variables*, Cambridge University
  Press, 1989. DOI: `10.1017/cbo9781139086578`.
* J. Peetre, *Une caractérisation abstraite des opérateurs différentiels*, Mathematica Scandinavica
  **7** (1959), 211–218. DOI: `10.7146/math.scand.a-10574`.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology PaperLib.ContMDiffMap

namespace PaperLib.ContMDiffMap

open _root_.ContMDiffMap

/-! ### 1. Sign & zero extension and the full König–Milman Representation Theorem -/

private theorem eq_of_isLeibniz_pos {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T)
    (c d : C(↥I, ℝ))
    (hS : ∀ u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯,
      expConjugate hT u = if hk : 1 ≤ k then
        c * (u : C(↥I, ℝ)) + d * openDeriv hk u
      else
        c * (u : C(↥I, ℝ)))
    (g : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x : ↥I) (hgx : 0 < g x) :
    T g x = (if hk : 1 ≤ k then
        c * PaperLib.ContinuousMap.mulLogNorm (g : C(↥I, ℝ)) + d * openDeriv hk g
      else
        c * PaperLib.ContinuousMap.mulLogNorm (g : C(↥I, ℝ))) x := by
  have hopen_pos : {z : ℝ | ∃ hz : z ∈ I, 0 < g ⟨z, hz⟩} ∈ 𝓝 (x : ℝ) := by
    have hsub_open : IsOpen {y : ↥I | 0 < g y} := isOpen_lt continuous_const (map_continuous g)
    obtain ⟨U, hUopen, hUV⟩ := isOpen_induced_iff.mp hsub_open
    have hxU : (x : ℝ) ∈ U ∩ (I : Set ℝ) := ⟨by
      have : x ∈ Subtype.val ⁻¹' U := by rw [hUV]; exact hgx
      exact this, x.2⟩
    filter_upwards [(hUopen.inter I.isOpen).mem_nhds hxU] with z ⟨hzU, hzI⟩
    refine ⟨hzI, ?_⟩
    have hmem : (⟨z, hzI⟩ : ↥I) ∈ Subtype.val ⁻¹' U := hzU
    rwa [hUV] at hmem
  obtain ⟨R₀, _, hR₀_pos⟩ := Metric.eventually_nhds_iff_ball.mp hopen_pos
  set r : ℝ := R₀ / 3
  have hr : 0 < r := by positivity
  let η : ContDiffBump (x : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  let G := extend (Subtype.val : ↥I → ℝ) g 0
  let U : ℝ → ℝ := fun z ↦ η z * Real.log (G z)
  have hU : ContDiff ℝ (k : ℕ∞) U :=
    contDiff_bump_mul_zero_outside hr η rfl (fun z ↦ Real.log (G z)) fun z hz ↦ by
      have hdz : dist z (x : ℝ) < 3 * r := mem_ball.mp hz
      have hzR : dist z (x : ℝ) < R₀ := hdz.trans_le (by dsimp [r]; linarith)
      obtain ⟨hzI, hgz_pos⟩ := hR₀_pos z hzR
      have hGz : G z ≠ 0 := by
        have hval : G z = g ⟨z, hzI⟩ := Subtype.val_injective.extend_apply g 0 ⟨z, hzI⟩
        rw [hval]
        exact hgz_pos.ne'
      exact (Real.contDiffAt_log.mpr hGz).comp z (contDiffAt_extend g ⟨z, hzI⟩)
  let u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ := restrictOfContDiff I U hU
  have hu_loc : (fun y : ↥I ↦ Real.log (g y)) =ᶠ[𝓝 x] u := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (x : ℝ) hr)] with y hy
    simp only [u, restrictOfContDiff_apply, U, G, Subtype.val_injective.extend_apply]
    rw [η.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  have hg_loc : (g : ↥I → ℝ) =ᶠ[𝓝 x] expContMDiff u := by
    filter_upwards [hu_loc, (isOpen_lt continuous_const (map_continuous g)).mem_nhds hgx]
      with y hy1 hy2
    simp only [expContMDiff_apply, ← hy1, Real.exp_log hy2]
  have hux : u x = Real.log (g x) := hu_loc.eq_of_nhds.symm
  have hTg : T g x = g x * expConjugate hT u x := by
    rw [isLeibniz_eq_of_eventuallyEq hT hg_loc, expConjugate_apply, hux]
    have hcancel : g x * (Real.exp (-Real.log (g x)) * T (expContMDiff u) x) =
        (g x * Real.exp (-Real.log (g x))) * T (expContMDiff u) x := by ring
    have hexp_inv : g x * Real.exp (-Real.log (g x)) = 1 := by
      rw [Real.exp_neg, Real.exp_log hgx, mul_inv_cancel₀ hgx.ne']
    rw [hcancel, hexp_inv, one_mul]
  rw [hTg, hS u]
  have hmlog : PaperLib.RCLike.mulLogNorm (g x) = g x * Real.log (g x) := by
    rw [PaperLib.RCLike.mulLogNorm_real, ite_eq_right hgx.ne', abs_of_pos hgx]
  by_cases hk : 1 ≤ k
  · simp only [dite_eq_left hk, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      PaperLib.ContinuousMap.mulLogNorm_apply, ContinuousMap.coe_ofClass, hux, hmlog]
    have hdu : openDeriv hk u x = (g x)⁻¹ * openDeriv hk g x := by
      have hlogG : (fun y : ↥I ↦ (Real.log ∘ G) (y : ℝ)) =ᶠ[𝓝 x] u := by
        filter_upwards [hu_loc] with y hy
        simpa [G, Function.comp_apply] using hy
      rw [openDeriv_eq_deriv_of_eventuallyEq hk hlogG, openDeriv_apply]
      have hG_diff : DifferentiableAt ℝ G (x : ℝ) :=
        (contDiffAt_extend g x).differentiableAt (by norm_cast; omega)
      have hGx : G (x : ℝ) = g x := Subtype.val_injective.extend_apply g 0 x
      have hderiv := (hG_diff.hasDerivAt.log (hGx ▸ hgx.ne')).deriv
      rw [Function.comp_def, hderiv, hGx, div_eq_inv_mul]
    rw [hdu]
    have hgx0 : g x ≠ 0 := hgx.ne'
    field_simp
  · simp only [dite_eq_right hk, ContinuousMap.mul_apply,
      PaperLib.ContinuousMap.mulLogNorm_apply, ContinuousMap.coe_ofClass, hux, hmlog]
    ring

/-- **König–Milman's Theorem** (`PaperLib.Algebra.IsLeibnizMap` form): an operator
`T : C^k(I, ℝ) → C(I, ℝ)` on an open set `I : TopologicalSpace.Opens ℝ` satisfies the Leibniz rule
if and only if it is a `C(I, ℝ)`-linear combination of the continuous entropy operator
`f ↦ PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ))` and (when `1 ≤ k`) the differentiation
operator `PaperLib.ContMDiffMap.openDeriv`. -/
theorem isLeibnizMap_iff_exists_mulLogNorm_add_openDeriv {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)} :
    PaperLib.Algebra.IsLeibnizMap T ↔
      ∃ c d : C(↥I, ℝ), ∀ f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯,
        T f = if hk : 1 ≤ k then
          c * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) + d * openDeriv hk f
        else
          c * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · obtain ⟨c, d, hS⟩ := exists_expConjugate_eq_firstOrder hT
    refine ⟨c, d, fun f ↦ ?_⟩
    let R : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ) := fun g ↦
      if hk : 1 ≤ k then
        c * PaperLib.ContinuousMap.mulLogNorm (g : C(↥I, ℝ)) + d * openDeriv hk g
      else
        c * PaperLib.ContinuousMap.mulLogNorm (g : C(↥I, ℝ))
    change T f = R f
    have hR_neg : R (-f) = -R f := by
      ext y
      have hneg_coe : ((-f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C(↥I, ℝ)) =
          -(f : C(↥I, ℝ)) := by ext; rfl
      by_cases hk : 1 ≤ k
      · simp only [R, dite_eq_left hk, hneg_coe, PaperLib.ContinuousMap.mulLogNorm_neg,
          openDeriv_neg, ContinuousMap.neg_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
          mul_neg]
        ring
      · simp only [R, dite_eq_right hk, hneg_coe,
          PaperLib.ContinuousMap.mulLogNorm_neg, ContinuousMap.neg_apply, ContinuousMap.mul_apply,
          mul_neg]
    have hne_eq : ∀ y : ↥I, f y ≠ 0 → T f y = R f y := fun y hy ↦ by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have key := eq_of_isLeibniz_pos hT c d hS (-f) y (neg_pos.mpr hlt)
        have hm1_val : ∀ z : ↥I, ((-1 : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C(↥I, ℝ)) z =
            (-1 : ℝ) := fun _ ↦ rfl
        have hTm1 : T (-1) = 0 := by
          ext z
          have hsq := congrArg (fun h : C(↥I, ℝ) ↦ h z) (hT.map_mul (-1) (-1))
          have hm1 : (-1 : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) * (-1) = 1 := by ring
          rw [hm1, hT.map_one, ContinuousMap.zero_apply, ContinuousMap.add_apply,
            smul_continuousMap_def, ContinuousMap.mul_apply, hm1_val z] at hsq
          change T (-1) z = 0
          linarith
        have hTneg : T (-f) = -T f := by
          ext z
          have h1 := congrArg (fun h : C(↥I, ℝ) ↦ h z) (hT.map_mul (-1) f)
          rw [neg_one_mul] at h1
          rw [h1, ContinuousMap.add_apply, smul_continuousMap_def, smul_continuousMap_def,
            ContinuousMap.mul_apply, ContinuousMap.mul_apply, hTm1, ContinuousMap.zero_apply,
            mul_zero, add_zero, hm1_val z, neg_one_mul, ContinuousMap.neg_apply]
        have hR_eq : (if hk : 1 ≤ k then
              c * PaperLib.ContinuousMap.mulLogNorm
                  ((-f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C(↥I, ℝ)) +
                d * openDeriv hk (-f)
            else
              c * PaperLib.ContinuousMap.mulLogNorm
                  ((-f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C(↥I, ℝ))) y =
            R (-f) y := rfl
        rw [hR_eq, hTneg, hR_neg, ContinuousMap.neg_apply, ContinuousMap.neg_apply, neg_inj] at key
        exact key
      · exact eq_of_isLeibniz_pos hT c d hS f y hgt
    ext x
    by_cases hfx : f x ≠ 0
    · exact hne_eq x hfx
    · push Not at hfx
      by_cases hxcl : x ∈ closure {y : ↥I | f y ≠ 0}
      · exact closure_minimal (fun y hy ↦ hne_eq y hy)
          (isClosed_eq (T f).continuous (R f).continuous) hxcl
      · have hev0 : (f : ↥I → ℝ) =ᶠ[𝓝 x] (0 : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
          by_contra hne
          exact hy (subset_closure hne)
        rw [isLeibniz_eq_of_eventuallyEq hT hev0, hT.map_zero, ContinuousMap.zero_apply]
        by_cases hk : 1 ≤ k
        · have hd0 : openDeriv hk f x = 0 := by
            have hF0 : (fun _ : ↥I ↦ (0 : ℝ)) =ᶠ[𝓝 x] f := hev0.symm
            rw [openDeriv_eq_deriv_of_eventuallyEq hk (F := fun _ ↦ (0 : ℝ)) hF0, deriv_const]
          simp [R, dite_eq_left hk, hfx, hd0]
        · simp [R, dite_eq_right hk, hfx]
  · rintro ⟨c, d, hcd⟩
    have hlogL : PaperLib.Algebra.IsLeibnizMap
        (fun f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ ↦
          PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ))) := by
      rw [isLeibnizMap_iff_mul_continuousMap]
      intro f g
      have hcast : ((f * g : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C(↥I, ℝ)) =
          (f : C(↥I, ℝ)) * (g : C(↥I, ℝ)) := by ext; rfl
      rw [hcast, PaperLib.ContinuousMap.mulLogNorm_mul]
    by_cases hk : 1 ≤ k
    · have heq : T = c • (fun f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ ↦
          PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ))) + d • openDeriv hk := by
        ext f x
        simp only [hcd f, dite_eq_left hk, ContinuousMap.add_apply, ContinuousMap.mul_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      exact (hlogL.smul c).add ((isLeibnizMap_openDeriv hk).smul d)
    · have heq : T = c • (fun f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ ↦
          PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ))) := by
        ext f x
        simp only [hcd f, dite_eq_right hk, ContinuousMap.mul_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      exact hlogL.smul c

/-- **König–Milman's Theorem** on an open subset `I : TopologicalSpace.Opens ℝ` for all `k : ℕ`:
an operator `T : C^k(I, ℝ) → C(I, ℝ)` satisfies the Leibniz product rule
`T (f * g) = T f * g + f * T g` if and only if there exist `c d : C(↥I, ℝ)` representing `T` via
`PaperLib.ContinuousMap.mulLogNorm` and (when `1 ≤ k`) `PaperLib.ContMDiffMap.openDeriv`. -/
theorem isLeibniz_iff_exists_mulLogNorm_add_openDeriv {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)} :
    (∀ f g, T (f * g) = T f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * T g) ↔
      ∃ c d : C(↥I, ℝ), ∀ f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯,
        T f = if hk : 1 ≤ k then
          c * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) + d * openDeriv hk f
        else
          c * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) :=
  isLeibnizMap_iff_mul_continuousMap.symm.trans isLeibnizMap_iff_exists_mulLogNorm_add_openDeriv

/-! ### 2. Regimes `1 ≤ k`, `k = 0`, uniqueness, and `Set ℝ` / `ℝ` specializations -/

/-- **König–Milman's Theorem for `1 ≤ k`**: `T : C^k(I, ℝ) → C(I, ℝ)` satisfies the Leibniz rule
if and only if
`T f = c * PaperLib.ContinuousMap.mulLogNorm f + d * PaperLib.ContMDiffMap.openDeriv hk f` for
some `c d : C(↥I, ℝ)`. -/
theorem isLeibniz_iff_exists_mulLogNorm_add_openDeriv_of_one_le {I : Opens ℝ} {k : ℕ}
    (hk : 1 ≤ k) {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)} :
    (∀ f g, T (f * g) = T f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * T g) ↔
      ∃ c d : C(↥I, ℝ), ∀ f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯,
        T f = c * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) + d * openDeriv hk f := by
  rw [isLeibniz_iff_exists_mulLogNorm_add_openDeriv]
  simp only [dite_eq_left hk]

/-- Uniqueness of the König–Milman coefficients `(c, d)` for `1 ≤ k`. -/
theorem mulLogNorm_add_openDeriv_unique {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    {c₁ d₁ c₂ d₂ : C(↥I, ℝ)}
    (heq : ∀ f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯,
      c₁ * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) + d₁ * openDeriv hk f =
        c₂ * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) + d₂ * openDeriv hk f) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hc : c₁ = c₂ := by
    ext x
    have h1 := congrArg (fun g : C(↥I, ℝ) ↦ g x) (heq (_root_.ContMDiffMap.const (Real.exp 1)))
    have hlog_e : PaperLib.RCLike.mulLogNorm (Real.exp 1) = Real.exp 1 := by
      rw [PaperLib.RCLike.mulLogNorm_real, ite_eq_right (Real.exp_ne_zero 1),
        abs_of_pos (Real.exp_pos 1), Real.log_exp, mul_one]
    have hconst_d : openDeriv hk (_root_.ContMDiffMap.const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
        (M := ↥I) (n := (k : ℕ∞ω)) (Real.exp 1)) = 0 := openDeriv_const hk (Real.exp 1)
    have hconst_val : (_root_.ContMDiffMap.const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
        (M := ↥I) (n := (k : ℕ∞ω)) (Real.exp 1) : C(↥I, ℝ)) x = Real.exp 1 := rfl
    simp only [hconst_d, mul_zero, add_zero, ContinuousMap.mul_apply,
      PaperLib.ContinuousMap.mulLogNorm_apply, hconst_val, hlog_e] at h1
    exact mul_right_cancel₀ (Real.exp_ne_zero 1) h1
  refine ⟨hc, ?_⟩
  subst hc
  ext x
  let fexp : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ := expContMDiff (subtypeVal I (k : ℕ∞ω))
  have h2 := congrArg (fun g : C(↥I, ℝ) ↦ g x) (heq fexp)
  have hdfexp : openDeriv hk fexp x = Real.exp (x : ℝ) := by
    have heq_exp : (fun y : ↥I ↦ Real.exp (y : ℝ)) =ᶠ[𝓝 x] fexp :=
      Eventually.of_forall fun y ↦ by simp [fexp]
    rw [openDeriv_eq_deriv_of_eventuallyEq hk (F := Real.exp) heq_exp, Real.deriv_exp]
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, hdfexp] at h2
  exact mul_right_cancel₀ (Real.exp_ne_zero (x : ℝ)) (add_left_cancel h2)

/-- Existence and uniqueness of the König–Milman coefficient pair `(c, d) : C(↥I, ℝ) × C(↥I, ℝ)`
for any Leibniz operator `T : C^k(I, ℝ) → C(I, ℝ)` when `1 ≤ k`. -/
theorem existsUnique_mulLogNorm_add_openDeriv_of_isLeibniz {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : ∀ f g, T (f * g) = T f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * T g) :
    ∃! p : C(↥I, ℝ) × C(↥I, ℝ), ∀ f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯,
      T f = p.1 * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) + p.2 * openDeriv hk f := by
  obtain ⟨c, d, hcd⟩ := (isLeibniz_iff_exists_mulLogNorm_add_openDeriv_of_one_le hk).mp hT
  refine ⟨(c, d), hcd, fun ⟨c', d'⟩ hcd' ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := mulLogNorm_add_openDeriv_unique hk fun f ↦ (hcd' f).symm.trans (hcd f)
  rfl

/-- **König–Milman's Theorem for `k = 0`** on `C^0(I, ℝ)`: no differentiation term survives, so
every Leibniz operator `T : C^0(I, ℝ) → C(I, ℝ)` has the form `T f = c * mulLogNorm f`. -/
theorem isLeibniz_iff_exists_mulLogNorm_of_zero {I : Opens ℝ}
    {T : C^(0 : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)} :
    (∀ f g, T (f * g) = T f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * T g) ↔
      ∃ c : C(↥I, ℝ), ∀ f : C^(0 : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯,
        T f = c * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) := by
  have h := isLeibniz_iff_exists_mulLogNorm_add_openDeriv (I := I) (k := 0) (T := T)
  have hnot : ¬ (1 ≤ (0 : ℕ)) := by decide
  change (∀ f g, T (f * g) = T f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * T g) ↔ _ at h
  rw [h]
  simp only [dite_eq_right hnot]
  exact ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, 0, hc⟩⟩

/-- Unbundled `{I : Set ℝ} (hI : IsOpen I)` formulation of **König–Milman's Theorem**. -/
theorem isLeibniz_iff_exists_mulLogNorm_add_openDeriv_set {I : Set ℝ} (hI : IsOpen I) {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥(⟨I, hI⟩ : Opens ℝ); 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)} :
    (∀ f g, T (f * g) = T f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * T g) ↔
      ∃ c d : C(↥I, ℝ), ∀ f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥(⟨I, hI⟩ : Opens ℝ); 𝓘(ℝ, ℝ), ℝ⟯,
        T f = if hk : 1 ≤ k then
          c * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) +
            d * openDeriv (I := ⟨I, hI⟩) hk f
        else
          c * PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ)) :=
  isLeibniz_iff_exists_mulLogNorm_add_openDeriv (I := ⟨I, hI⟩)

/-- Global `ℝ` formulation of **König–Milman's Theorem** for `1 ≤ k`: an operator
`T : C^k(ℝ, ℝ) → C(ℝ, ℝ)` satisfies the Leibniz rule if and only if
`T f x = c x * PaperLib.RCLike.mulLogNorm (f x) + d x * deriv f x` for continuous functions
`c d : C(ℝ, ℝ)`. -/
theorem isLeibniz_iff_exists_mulLogNorm_add_deriv_real {k : ℕ} (hk : 1 ≤ k)
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ → C(ℝ, ℝ)} :
    (∀ f g, T (f * g) = T f * (g : C(ℝ, ℝ)) + (f : C(ℝ, ℝ)) * T g) ↔
      ∃ c d : C(ℝ, ℝ), ∀ (f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ),
        T f x = c x * PaperLib.RCLike.mulLogNorm (f x) + d x * deriv f x := by
  let U : Opens ℝ := ⊤
  let toTop : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥U; 𝓘(ℝ, ℝ), ℝ⟯ → C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    fun f ↦ ⟨fun z ↦ f ⟨z, trivial⟩, contMDiff_iff_contDiff.mpr <|
      contDiff_iff_contDiffAt.mpr fun z ↦ by
        have h := contDiffAt_extend f ⟨z, trivial⟩
        have heq : extend (Subtype.val : ↥U → ℝ) f 0 = fun w ↦ f ⟨w, trivial⟩ := by
          ext w
          exact Subtype.val_injective.extend_apply f 0 ⟨w, trivial⟩
        rwa [heq] at h⟩
  let fromTop : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ → C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥U; 𝓘(ℝ, ℝ), ℝ⟯ :=
    fun F ↦ ⟨fun y ↦ F (y : ℝ), F.contMDiff.comp contMDiff_subtype_val⟩
  refine ⟨fun hT ↦ ?_, fun ⟨c, d, hcd⟩ f g ↦ ?_⟩
  · let T' : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥U; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥U, ℝ) :=
      fun f ↦ ⟨fun y ↦ T (toTop f) (y : ℝ), (T (toTop f)).continuous.comp continuous_subtype_val⟩
    have hT' : ∀ f g, T' (f * g) = T' f * (g : C(↥U, ℝ)) + (f : C(↥U, ℝ)) * T' g := by
      intro f g
      ext y
      have hmul : toTop (f * g) = toTop f * toTop g := by ext z; rfl
      have hfg := congrArg (fun h : C(ℝ, ℝ) ↦ h (y : ℝ)) (hT (toTop f) (toTop g))
      change (T (toTop (f * g))) (y : ℝ) =
        (T (toTop f)) (y : ℝ) * g y + f y * (T (toTop g)) (y : ℝ)
      rw [hmul]
      exact hfg
    obtain ⟨c', d', hc'd'⟩ := (isLeibniz_iff_exists_mulLogNorm_add_openDeriv_of_one_le hk).mp hT'
    refine ⟨⟨fun x ↦ c' ⟨x, trivial⟩,
        c'.continuous.comp (continuous_id.subtype_mk fun _ ↦ trivial)⟩,
      ⟨fun x ↦ d' ⟨x, trivial⟩, d'.continuous.comp (continuous_id.subtype_mk fun _ ↦ trivial)⟩,
      fun F x ↦ ?_⟩
    have h1 := congrArg (fun h : C(↥U, ℝ) ↦ h ⟨x, trivial⟩) (hc'd' (fromTop F))
    have hto_from : toTop (fromTop F) = F := by ext z; rfl
    have hderiv : openDeriv hk (fromTop F) ⟨x, trivial⟩ = deriv F x :=
      openDeriv_restrict_apply hk F ⟨x, trivial⟩
    simpa [T', hto_from, hderiv, fromTop] using h1
  · ext x
    have hf' : DifferentiableAt ℝ f x :=
      f.contMDiff.contDiff.contDiffAt.differentiableAt (by norm_cast; omega)
    have hg' : DifferentiableAt ℝ g x :=
      g.contMDiff.contDiff.contDiffAt.differentiableAt (by norm_cast; omega)
    have hmul_deriv : deriv (⇑f * ⇑g) x = deriv f x * g x + f x * deriv g x := deriv_mul hf' hg'
    simp only [hcd (f * g) x, hcd f x, hcd g x, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.coe_ofClass, coe_mul, Pi.mul_apply, PaperLib.RCLike.mulLogNorm_mul, hmul_deriv]
    ring

end PaperLib.ContMDiffMap

namespace PaperLib.ContinuousMap

open _root_.ContinuousMap

/-- **König–Milman's Theorem on `C(I, ℝ)`** (`k = 0`): an operator `T : C(↥I, ℝ) → C(↥I, ℝ)` on an
open subset `I : TopologicalSpace.Opens ℝ` satisfies `PaperLib.Algebra.IsLeibnizMap T` if and only
if `T f = c * PaperLib.ContinuousMap.mulLogNorm f` for some continuous function `c : C(↥I, ℝ)`. -/
theorem isLeibnizMap_iff_exists_mulLogNorm {I : Opens ℝ} {T : C(↥I, ℝ) → C(↥I, ℝ)} :
    PaperLib.Algebra.IsLeibnizMap T ↔
      ∃ c : C(↥I, ℝ), ∀ f : C(↥I, ℝ), T f = c * mulLogNorm f := by
  refine ⟨fun hT ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · let toC0 : C(↥I, ℝ) → C^(0 : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ := fun f ↦
      ⟨f, contMDiffOn_univ.mp (by
        intro x _
        rw [contMDiffWithinAt_univ]
        have hf_ext : ContDiffAt ℝ (0 : ℕ∞ω) (extend (Subtype.val : ↥I → ℝ) f 0) (x : ℝ) := by
          rw [contDiffAt_zero]
          refine ⟨(I : Set ℝ), I.isOpen.mem_nhds x.2, ?_⟩
          have hcont_on : ContinuousOn (extend (Subtype.val : ↥I → ℝ) f 0) (I : Set ℝ) := by
            rw [continuousOn_iff_continuous_domRestrict]
            have heq_sub : ((I : Set ℝ).domRestrict (extend (Subtype.val : ↥I → ℝ) f 0)) = f := by
              ext y
              exact Subtype.val_injective.extend_apply f 0 y
            rw [heq_sub]
            exact f.continuous
          exact hcont_on
        have hmd := (contMDiffAt_subtype_iff (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (n := (0 : ℕ∞ω))
          (U := I) (f := extend (Subtype.val : ↥I → ℝ) f 0) (x := x)).mpr
          (contMDiffAt_iff_contDiffAt.mpr hf_ext)
        have hcomp : (fun y : ↥I ↦ extend (Subtype.val : ↥I → ℝ) f 0 (y : ℝ)) = f := by
          ext y
          exact Subtype.val_injective.extend_apply f 0 y
        rwa [hcomp] at hmd)⟩
    let T0 : C^(0 : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ) := fun g ↦ T (g : C(↥I, ℝ))
    have hT0 : ∀ f g, T0 (f * g) = T0 f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * T0 g := by
      intro f g
      have hmul : ((f * g : C^(0 : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C(↥I, ℝ)) =
          (f : C(↥I, ℝ)) * (g : C(↥I, ℝ)) := by ext; rfl
      simpa [T0, hmul] using
        PaperLib.Algebra.isLeibnizMap_iff_mul.mp hT (f : C(↥I, ℝ)) (g : C(↥I, ℝ))
    obtain ⟨c, hc⟩ := PaperLib.ContMDiffMap.isLeibniz_iff_exists_mulLogNorm_of_zero.mp hT0
    refine ⟨c, fun f ↦ ?_⟩
    have hcoe : ((toC0 f : C^(0 : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C(↥I, ℝ)) = f := by ext; rfl
    simpa [T0, hcoe] using hc (toC0 f)
  · have heq : T = c • (mulLogNorm (X := ↥I) (𝕂 := ℝ)) := by
      ext f x
      simp [hc f]
    rw [heq]
    exact isLeibnizMap_mulLogNorm.smul c

/-- Unique representation `∃! c : C(↥I, ℝ), ∀ f, T f = c * PaperLib.ContinuousMap.mulLogNorm f`
for Leibniz maps on `C(↥I, ℝ)`. -/
theorem existsUnique_mulLogNorm_of_isLeibnizMap {I : Opens ℝ} {T : C(↥I, ℝ) → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T) :
    ∃! c : C(↥I, ℝ), ∀ f : C(↥I, ℝ), T f = c * mulLogNorm f := by
  obtain ⟨c, hc⟩ := isLeibnizMap_iff_exists_mulLogNorm.mp hT
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  ext x
  have h1 := congrArg (fun g : C(↥I, ℝ) ↦ g x)
    ((hc' (_root_.ContinuousMap.const ↥I (Real.exp 1))).symm.trans
      (hc (_root_.ContinuousMap.const ↥I (Real.exp 1))))
  have hlog_e : PaperLib.RCLike.mulLogNorm (Real.exp 1) = Real.exp 1 := by
    rw [PaperLib.RCLike.mulLogNorm_real, ite_eq_right (Real.exp_ne_zero 1),
      abs_of_pos (Real.exp_pos 1), Real.log_exp, mul_one]
  simp only [_root_.ContinuousMap.mul_apply, mulLogNorm_apply, _root_.ContinuousMap.const_apply,
    hlog_e] at h1
  exact mul_right_cancel₀ (Real.exp_ne_zero 1) h1

end PaperLib.ContinuousMap

/-! ### 3. Separation witnesses: non-additivity and necessity of codomain continuity -/

namespace PaperLib.Real

/-- Twisted entropy function `x ↦ x * α (log |x|)` (`0` at `x = 0`) associated to an additive map
`α : ℝ →+ ℝ`. -/
noncomputable def twistedMulLog (α : ℝ →+ ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * α (Real.log |x|)

theorem twistedMulLog_def (α : ℝ →+ ℝ) (x : ℝ) :
    twistedMulLog α x = if x = 0 then 0 else x * α (Real.log |x|) :=
  (rfl)

@[simp]
theorem twistedMulLog_zero (α : ℝ →+ ℝ) : twistedMulLog α 0 = 0 := by
  simp [twistedMulLog_def]

@[simp]
theorem twistedMulLog_one (α : ℝ →+ ℝ) : twistedMulLog α 1 = 0 := by
  simp [twistedMulLog_def]

/-- For every additive map `α : ℝ →+ ℝ`, `twistedMulLog α` satisfies the Leibniz rule on `ℝ`. -/
theorem twistedMulLog_mul (α : ℝ →+ ℝ) (x y : ℝ) :
    twistedMulLog α (x * y) = twistedMulLog α x * y + x * twistedMulLog α y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [twistedMulLog_def, hx, hy, hxy, ↓reduceIte, abs_mul,
    _root_.Real.log_mul (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy), map_add]
  ring

/-- For every additive map `α : ℝ →+ ℝ`, `PaperLib.Real.twistedMulLog α` satisfies
`PaperLib.Algebra.IsLeibnizMap`. -/
theorem isLeibnizMap_twistedMulLog (α : ℝ →+ ℝ) :
    PaperLib.Algebra.IsLeibnizMap (twistedMulLog α) :=
  PaperLib.Algebra.isLeibnizMap_iff_mul.mpr (twistedMulLog_mul α)

end PaperLib.Real

namespace PaperLib.ContMDiffMap

open _root_.ContMDiffMap

/-- **Separation witness 1 (non-additivity)**: on any nonempty open subset `I ⊆ ℝ` and for any
`k : ℕ`, the continuous operator `f ↦ PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ))` satisfies
the Leibniz rule on `C^k(I, ℝ)` yet is **not** additive (`T (1 + 1) ≠ T 1 + T 1`). -/
theorem isLeibniz_and_not_additive_mulLogNorm {I : Opens ℝ} [Nonempty ↥I] (k : ℕ) :
    let T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ) :=
      fun f ↦ PaperLib.ContinuousMap.mulLogNorm (f : C(↥I, ℝ))
    (∀ f g, T (f * g) = T f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * T g) ∧
      T (1 + 1) ≠ T 1 + T 1 ∧ ¬ ∀ f g, T (f + g) = T f + T g := by
  intro T
  have hL : ∀ f g, T (f * g) = T f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * T g := by
    intro f g
    have hmul : ((f * g : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C(↥I, ℝ)) =
        (f : C(↥I, ℝ)) * (g : C(↥I, ℝ)) := by ext; rfl
    simpa [T, hmul] using PaperLib.ContinuousMap.mulLogNorm_mul (f : C(↥I, ℝ)) (g : C(↥I, ℝ))
  have hne : T (1 + 1) ≠ T 1 + T 1 := by
    obtain ⟨x₀⟩ := ‹Nonempty ↥I›
    intro heq
    have hx := congrArg (fun g : C(↥I, ℝ) ↦ g x₀) heq
    have hval1 : T 1 x₀ = 0 := by simp [T]
    have hval2 : T (1 + 1) x₀ = 2 * Real.log 2 := by
      have htwo : ((1 + 1 : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C(↥I, ℝ)) x₀ = 2 := by
        change (1 + 1 : ℝ) = 2
        norm_num
      simp only [T, PaperLib.ContinuousMap.mulLogNorm_apply, htwo, PaperLib.RCLike.mulLogNorm_real]
      norm_num
    rw [hval2, ContinuousMap.add_apply, hval1, add_zero] at hx
    have hpos : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
    linarith
  exact ⟨hL, hne, fun hadd ↦ hne (hadd 1 1)⟩

/-- **Separation witness 2 (necessity of codomain continuity)**: using a `ℚ`-basis of
`ℝ ⧸ (ℚ ∙ 1)` (inhabited by uncountability of `ℝ`), there exists a discontinuous additive map
`α : ℝ →+ ℝ` with `α 1 = 0` such that on `I = ⊤ : Opens ℝ`, the pointwise twisted entropy operator
`T f x := PaperLib.Real.twistedMulLog α (f x)` satisfies the Leibniz rule into
`↥(⊤ : Opens ℝ) → ℝ` yet `T (subtypeVal ⊤ k)` is **not** continuous at `0`. -/
theorem exists_isLeibniz_into_pi_not_continuousAt_zero (k : ℕ) :
    ∃ α : ℝ →+ ℝ, α 1 = 0 ∧
      (let T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥(⊤ : Opens ℝ); 𝓘(ℝ, ℝ), ℝ⟯ → (↥(⊤ : Opens ℝ) → ℝ) :=
        fun f x ↦ PaperLib.Real.twistedMulLog α (f x)
      (∀ f g x, T (f * g) x = T f x * g x + f x * T g x) ∧
        ¬ ContinuousAt (T (subtypeVal ⊤ (k : ℕ∞ω))) ⟨0, trivial⟩) := by
  let spanOne : Submodule ℚ ℝ := ℚ ∙ (1 : ℝ)
  let Q := ℝ ⧸ spanOne
  have hQ_nontriv : Nontrivial Q := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have huniv : (univ : Set ℝ) ⊆ range (fun q : ℚ ↦ (q : ℝ)) := by
      intro x _
      have h0 : Submodule.Quotient.mk (p := spanOne) x = 0 := Subsingleton.elim _ _
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
      obtain ⟨q, hq⟩ := h0
      exact ⟨q, by simpa [Rat.smul_def] using hq⟩
    exact not_countable_univ (α := ℝ) ((countable_range _).mono huniv)
  let B := Module.Basis.ofVectorSpace ℚ Q
  have hidx : Nonempty (Module.Basis.ofVectorSpaceIndex ℚ Q) := B.index_nonempty
  obtain ⟨i₀⟩ := hidx
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective spanOne (B i₀)
  let αL : ℝ →ₗ[ℚ] ℝ :=
    ((_root_.Algebra.linearMap ℚ ℝ).comp (B.coord i₀)).comp (Submodule.mkQ spanOne)
  let α : ℝ →+ ℝ := αL.toAddMonoidHom
  have hα1 : α 1 = 0 := by
    have hmem : (1 : ℝ) ∈ spanOne := Submodule.mem_span_singleton_self 1
    have hmk0 : Submodule.mkQ spanOne 1 = 0 := (Submodule.Quotient.mk_eq_zero spanOne).mpr hmem
    change αL 1 = 0
    simp [αL, hmk0]
  have hαv : α v = 1 := by
    change ((B.coord i₀ (Submodule.mkQ spanOne v) : ℚ) : ℝ) = 1
    have hq : Submodule.mkQ spanOne v = B i₀ := hv
    rw [hq, B.coord_apply, B.repr_self, Finsupp.single_eq_same, Rat.cast_one]
  have hα_rat : ∀ (q : ℚ) (x : ℝ), α ((q : ℝ) * x) = (q : ℝ) * α x := fun q x ↦ by
    have := αL.map_smul q x
    simpa [α, Rat.smul_def] using this
  refine ⟨α, hα1, fun f g x ↦ PaperLib.Real.twistedMulLog_mul α (f x) (g x), ?_⟩
  intro hcont
  let Qn : ℕ → ℕ := fun n ↦ Nat.floor (Real.exp ((n : ℝ) + 2)) + 1
  let Zn : ℕ → ℤ := fun n ↦ Int.floor ((Qn n : ℝ) * v) + (n + 1 : ℤ)
  let un : ℕ → ℝ := fun n ↦ (Qn n : ℝ) * v - (Zn n : ℝ)
  have hun_bounds : ∀ n : ℕ, -(n : ℝ) - 1 ≤ un n ∧ un n < -(n : ℝ) := fun n ↦ by
    have hfl1 : (Int.floor ((Qn n : ℝ) * v) : ℝ) ≤ (Qn n : ℝ) * v := Int.floor_le _
    have hfl2 : (Qn n : ℝ) * v < (Int.floor ((Qn n : ℝ) * v) : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp [un, Zn]
    push_cast
    constructor <;> linarith
  let xn : ℕ → ↥(⊤ : Opens ℝ) := fun n ↦ ⟨Real.exp (un n), trivial⟩
  have hxn_lim : Tendsto xn atTop (𝓝 ⟨0, trivial⟩) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hexp_lim
    simp only [xn, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hun_bounds n).2.le
  have hval_lim : Tendsto (fun n ↦ PaperLib.Real.twistedMulLog α (subtypeVal ⊤ (k : ℕ∞ω) (xn n)))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ PaperLib.Real.twistedMulLog α (subtypeVal ⊤ (k : ℕ∞ω) (xn n)))
        atTop (𝓝 (PaperLib.Real.twistedMulLog α (subtypeVal ⊤ (k : ℕ∞ω) ⟨0, trivial⟩))) :=
      hcont.tendsto.comp hxn_lim
    simpa [subtypeVal_apply] using ht
  have hval_ge : ∀ n : ℕ, 1 ≤ PaperLib.Real.twistedMulLog α (subtypeVal ⊤ (k : ℕ∞ω) (xn n)) := by
    intro n
    have hexp_pos : 0 < Real.exp (un n) := Real.exp_pos _
    simp only [xn, subtypeVal_apply, PaperLib.Real.twistedMulLog_def, hexp_pos.ne', ↓reduceIte,
      abs_of_pos hexp_pos, Real.log_exp]
    have hα_un : α (un n) = (Qn n : ℝ) := by
      have h1 : un n = ((Qn n : ℚ) : ℝ) * v + ((-Zn n : ℚ) : ℝ) * 1 := by
        dsimp [un]
        push_cast
        ring
      rw [h1, map_add, hα_rat (Qn n) v, hα_rat (-Zn n) 1, hαv, hα1]
      simp
    rw [hα_un]
    have hQn_gt : Real.exp ((n : ℝ) + 2) < (Qn n : ℝ) := by
      dsimp [Qn]
      push_cast
      exact Nat.lt_floor_add_one _
    have hexp_ge : Real.exp (-(n : ℝ) - 1) ≤ Real.exp (un n) :=
      Real.exp_le_exp.mpr (hun_bounds n).1
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ = Real.exp (-(n : ℝ) - 1) * Real.exp ((n : ℝ) + 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (un n) * (Qn n : ℝ) :=
          mul_le_mul hexp_ge hQn_gt.le (Real.exp_pos _).le (Real.exp_pos _).le
  obtain ⟨n, hn⟩ := (hval_lim.eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [hval_ge n]

end PaperLib.ContMDiffMap
