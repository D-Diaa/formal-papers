/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.Domain
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Geometry, Reflection Symmetry, and 1D Comparison Bounds for Relaxation Oscillators

Geometric and analytical infrastructure for domain-localized planar slow-fast relaxation
oscillation setups `ODE.IsRelaxationOscillatorOn`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Reflection symmetry**: `PaperLib.ODE.IsRelaxationOscillatorOn.reflect`,
   `PaperLib.ODE.slowFastField_reflect`, and `PaperLib.ODE.singularCycleClosure_reflect`.
2. **Domain-localized sign and compactness**: strict extremality of `φ`, compactness of
   `singularCycleClosure`, fold partial-derivative vanishing, left-branch midpoint existence, and
   vertical sign characterization of `f`.
3. **1D ODE barrier and comparison lemmas**: `PaperLib.ODE.stay_above_barrier_of_strict_inward`,
   `PaperLib.ODE.stay_pos_of_strict_inward`, `PaperLib.ODE.fold_exit_time_upper`,
   `PaperLib.ODE.fold_drop_lower`, and `PaperLib.ODE.approach_time_log_bound`.
4. **Uniform compact geometric bounds**: `PaperLib.ODE.RelaxationBounds`,
   `PaperLib.ODE.exists_relaxationBounds`, and vertical mean-value estimates on the attracting
   branches and landing boxes.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

open ODE

namespace PaperLib.ODE

/-! ## 1. Reflection Involution Symmetry -/

section Reflection

private lemma deriv_neg_comp_neg (ψ : ℝ → ℝ) (x : ℝ) :
    deriv (fun u ↦ -ψ (-u)) x = deriv ψ (-x) := by
  have h1 : deriv (fun u ↦ -ψ (-u)) x = -deriv (fun u ↦ ψ (-u)) x := deriv.neg
  rw [h1, deriv_comp_neg, neg_neg]

private lemma partialX_reflect (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX (fun u v ↦ -f (-u) (-v)) x y = partialX f (-x) (-y) := by
  simp only [partialX_def]; exact deriv_neg_comp_neg (fun u ↦ f u (-y)) x

private lemma partialY_reflect (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY (fun u v ↦ -f (-u) (-v)) x y = partialY f (-x) (-y) := by
  simp only [partialY_def]; exact deriv_neg_comp_neg (fun v ↦ f (-x) v) y

private lemma partialXX_reflect (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXX (fun u v ↦ -f (-u) (-v)) x y = -partialXX f (-x) (-y) := by
  simp only [partialXX_def]
  have hfun : (fun u ↦ partialX (fun a b ↦ -f (-a) (-b)) u y) =
      fun u ↦ partialX f (-u) (-y) := funext fun u ↦ partialX_reflect f u y
  rw [hfun]
  exact deriv_comp_neg (f := fun u ↦ partialX f u (-y)) x

/-- Reflection involution `(x, y) ↦ (-x, -y)` preserves `IsRelaxationOscillatorOn`, reversing
the branch order and exchanging the lower fold `xm` with the upper fold `xM`. -/
theorem IsRelaxationOscillatorOn.reflect
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) :
    IsRelaxationOscillatorOn (Neg.neg ⁻¹' I) (Neg.neg ⁻¹' J)
      (fun x y ↦ -f (-x) (-y)) (fun x y ↦ -g (-x) (-y)) (fun x ↦ -φ (-x))
      (-xC) (-xM) (-xm) (-xA) := by
  have hderiv_phi : ∀ x : ℝ, deriv (fun u ↦ -φ (-u)) x = deriv φ (-x) :=
    deriv_neg_comp_neg φ
  have hderiv2_phi : ∀ x : ℝ,
      deriv (deriv (fun u ↦ -φ (-u))) x = -deriv (deriv φ) (-x) := fun x ↦ by
    rw [show deriv (fun u ↦ -φ (-u)) = fun u ↦ deriv φ (-u) from funext hderiv_phi,
      deriv_comp_neg]
  have hneg_prod : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ -p)
      ((Neg.neg ⁻¹' I) ×ˢ (Neg.neg ⁻¹' J)) := contDiff_neg.contDiffOn
  refine
    { open_I := h.open_I.preimage continuous_neg
      convex_I := fun x hx y hy a b ha hb hab ↦ by
        change -(a • x + b • y) ∈ I
        rw [neg_add, ← smul_neg, ← smul_neg]; exact h.convex_I hx hy ha hb hab
      open_J := h.open_J.preimage continuous_neg
      xA_lt_xm := neg_lt_neg h.xM_lt_xC, xm_lt_xM := neg_lt_neg h.xm_lt_xM
      xM_lt_xC := neg_lt_neg h.xA_lt_xm
      Icc_sub_I := fun x hx ↦ h.Icc_sub_I ⟨by linarith [hx.2], by linarith [hx.1]⟩
      phi_mem_J := fun x hx ↦ by change -(-φ (-x)) ∈ J; rw [neg_neg]; exact h.phi_mem_J (-x) hx
      smooth_f := (h.smooth_f.comp hneg_prod fun p hp ↦ ⟨hp.1, hp.2⟩).neg
      smooth_g := (h.smooth_g.comp hneg_prod fun p hp ↦ ⟨hp.1, hp.2⟩).neg
      smooth_phi := (h.smooth_phi.comp contDiff_neg.contDiffOn (fun _ hx ↦ hx)).neg
      critical_manifold_iff := fun x hx y hy ↦ by
        rw [neg_eq_zero, h.critical_manifold_iff (-x) hx (-y) hy]
        exact ⟨fun e ↦ by linarith, fun e ↦ by linarith⟩
      deriv_phi_eq_zero_iff := fun x hx ↦ by
        rw [hderiv_phi x, h.deriv_phi_eq_zero_iff (-x) hx]
        exact ⟨fun h1 ↦ h1.elim (fun e ↦ Or.inr (by linarith)) (fun e ↦ Or.inl (by linarith)),
          fun h1 ↦ h1.elim (fun e ↦ Or.inr (by linarith)) (fun e ↦ Or.inl (by linarith))⟩
      min_nondegen := by rw [hderiv2_phi (-xM), neg_neg]; exact neg_pos.mpr h.max_nondegen
      max_nondegen := by rw [hderiv2_phi (-xm), neg_neg]; exact neg_neg_of_pos h.min_nondegen
      anchor_left := by simp [h.anchor_right], anchor_right := by simp [h.anchor_left]
      attracting_left := fun x hx hlt ↦ by
        rw [partialX_reflect, neg_neg]; exact h.attracting_right (-x) hx (by linarith)
      repelling_mid := fun x h1 h2 ↦ by
        rw [partialX_reflect, neg_neg]; exact h.repelling_mid (-x) (by linarith) (by linarith)
      attracting_right := fun x hx hlt ↦ by
        rw [partialX_reflect, neg_neg]; exact h.attracting_left (-x) hx (by linarith)
      fold_fxx_xm := by
        rw [partialXX_reflect, neg_neg, neg_neg]; exact neg_ne_zero.mpr h.fold_fxx_xM
      fold_fy_xm := by rw [partialY_reflect, neg_neg, neg_neg]; exact h.fold_fy_xM
      fold_g_xm := by simp only [neg_neg]; exact neg_ne_zero.mpr h.fold_g_xM
      fold_fxx_xM := by
        rw [partialXX_reflect, neg_neg, neg_neg]; exact neg_ne_zero.mpr h.fold_fxx_xm
      fold_fy_xM := by rw [partialY_reflect, neg_neg, neg_neg]; exact h.fold_fy_xm
      fold_g_xM := by simp only [neg_neg]; exact neg_ne_zero.mpr h.fold_g_xm
      slow_flow_left := fun x hx hlt ↦ by
        rw [hderiv_phi x, neg_neg, neg_div]
        exact neg_pos.mpr (h.slow_flow_right (-x) hx (by linarith))
      slow_flow_right := fun x hx hlt ↦ by
        rw [hderiv_phi x, neg_neg, neg_div]
        exact neg_neg_of_pos (h.slow_flow_left (-x) hx (by linarith)) }

/-- The reflected slow-fast vector field satisfies equivariance under negation `p ↦ -p`. -/
lemma slowFastField_reflect (ε : ℝ) (f g : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    slowFastField ε (fun x y ↦ -f (-x) (-y)) (fun x y ↦ -g (-x) (-y)) (-p) =
      -slowFastField ε f g p := by
  ext <;> simp [slowFastField_apply, neg_div]

/-- The singular cycle closure of the reflected oscillator is the preimage under negation. -/
lemma singularCycleClosure_reflect (φ : ℝ → ℝ) (xA xm xM xC : ℝ) :
    singularCycleClosure (fun x ↦ -φ (-x)) (-xC) (-xM) (-xm) (-xA) =
      Neg.neg ⁻¹' singularCycleClosure φ xA xm xM xC := by
  ext ⟨x, y⟩
  constructor
  · rintro (((⟨⟨h1, h2⟩, hy⟩ | ⟨⟨h1, h2⟩, hy⟩) | ⟨⟨h1, h2⟩, hy⟩) | ⟨⟨h1, h2⟩, hy⟩)
    · exact Or.inl (Or.inr ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith⟩)
    · exact Or.inr ⟨⟨by simp; linarith, by simp; linarith⟩, by simp at hy ⊢; linarith⟩
    · exact Or.inl (Or.inl (Or.inl ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨by simp; linarith, by simp; linarith⟩,
        by simp at hy ⊢; linarith⟩))
  · rintro (((⟨⟨h1, h2⟩, hy⟩ | ⟨⟨h1, h2⟩, hy⟩) | ⟨⟨h1, h2⟩, hy⟩) | ⟨⟨h1, h2⟩, hy⟩) <;>
      simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2 hy
    · exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, by simp; linarith⟩)
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, by simp; linarith⟩
    · exact Or.inl (Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, by simp; linarith⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, by simp; linarith⟩))

end Reflection

/-! ## 2. Domain-Localized Sign and Compactness Lemmas -/

section DomainGeometry

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)

include h

/-- On `(xA, xM)`, the critical manifold lies strictly below `φ xM`. -/
lemma IsRelaxationOscillatorOn.phi_lt_phi_xM_of_Ioo {x : ℝ} (hx1 : xA < x) (hx2 : x < xM) :
    φ x < φ xM := by
  rcases le_or_gt x xm with hle | hgt
  · have hsub : Icc xA xm ⊆ I := fun t ht ↦ h.mem_I_of_Icc_left ht.1 ht.2
    have hanti : StrictAntiOn φ (Icc xA xm) :=
      strictAntiOn_of_deriv_neg (convex_Icc xA xm) (h.continuousOn_phi.mono hsub) fun t ht ↦ by
        rw [interior_Icc] at ht; exact h.deriv_neg_left (hsub (Ioo_subset_Icc_self ht)) ht.2
    simpa [h.anchor_left] using hanti ⟨le_rfl, h.xA_lt_xm.le⟩ ⟨hx1.le, hle⟩ hx1
  · have hsub : Icc xm xM ⊆ I := fun t ht ↦
      h.Icc_sub_I ⟨h.xA_lt_xm.le.trans ht.1, ht.2.trans h.xM_lt_xC.le⟩
    have hmono : StrictMonoOn φ (Icc xm xM) :=
      strictMonoOn_of_deriv_pos (convex_Icc xm xM) (h.continuousOn_phi.mono hsub) fun t ht ↦ by
        rw [interior_Icc] at ht; exact h.deriv_pos_mid ht.1 ht.2
    exact hmono ⟨hgt.le, hx2.le⟩ ⟨h.xm_lt_xM.le, le_rfl⟩ hx2

/-- On `(xm, xC)`, the critical manifold lies strictly above `φ xm`. -/
lemma IsRelaxationOscillatorOn.phi_xm_lt_of_Ioo {x : ℝ} (hx1 : xm < x) (hx2 : x < xC) :
    φ xm < φ x := by
  have hlt := IsRelaxationOscillatorOn.phi_lt_phi_xM_of_Ioo (IsRelaxationOscillatorOn.reflect h)
    (x := -x) (by linarith) (by linarith)
  simp only [neg_neg] at hlt; linarith

/-- The lower fold height `φ xm` is strictly smaller than the upper fold height `φ xM`. -/
lemma IsRelaxationOscillatorOn.phi_xm_lt_phi_xM : φ xm < φ xM :=
  (IsRelaxationOscillatorOn.phi_lt_phi_xM_of_Ioo h) h.xA_lt_xm h.xm_lt_xM

/-- The closed singular relaxation cycle is compact under `IsRelaxationOscillatorOn`. -/
lemma IsRelaxationOscillatorOn.isCompact_singularCycleClosure :
    IsCompact (singularCycleClosure φ xA xm xM xC) := by
  have hc : ∀ (ψ : ℝ → ℝ) (a b : ℝ), ContinuousOn ψ (Icc a b) →
      IsCompact {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 = ψ p.1} := fun ψ a b hψ ↦ by
    have heq : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 = ψ p.1} = (fun x ↦ (x, ψ x)) '' Icc a b := by
      ext ⟨x, y⟩; exact ⟨fun ⟨hx, hy⟩ ↦ ⟨x, hx, Prod.ext rfl hy.symm⟩,
        fun ⟨t, ht, hEq⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨ht, rfl⟩⟩
    rw [heq]; exact isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hψ)
  exact (((hc φ xA xm (h.continuousOn_phi.mono fun t ht ↦ h.mem_I_of_Icc_left ht.1 ht.2)).union
    (hc (fun _ ↦ φ xm) xm xC continuousOn_const)).union
    (hc φ xM xC (h.continuousOn_phi.mono fun t ht ↦ h.mem_I_of_Icc_right ht.1 ht.2))).union
    (hc (fun _ ↦ φ xM) xA xM continuousOn_const)

/-- At the lower fold `(xm, φ xm)`, the fast partial derivative `∂_x f` vanishes. -/
lemma IsRelaxationOscillatorOn.partialX_xm_eq_zero : partialX f xm (φ xm) = 0 := by
  have hid := h.partialX_add_partialY_mul_deriv h.xm_mem
  rw [h.deriv_phi_xm, mul_zero, add_zero] at hid; exact hid

/-- At the upper fold `(xM, φ xM)`, the fast partial derivative `∂_x f` vanishes. -/
lemma IsRelaxationOscillatorOn.partialX_xM_eq_zero : partialX f xM (φ xM) = 0 := by
  have hid := h.partialX_add_partialY_mul_deriv h.xM_mem
  rw [h.deriv_phi_xM, mul_zero, add_zero] at hid; exact hid

/-- There exists an interior midpoint `x₀ ∈ (xA, xm)` on the left branch at mid-height
`(φ xm + φ xM) / 2`. -/
lemma IsRelaxationOscillatorOn.exists_mid_point :
    ∃ x₀ ∈ Set.Ioo xA xm, φ x₀ = (φ xm + φ xM) / 2 := by
  have hsub : Icc xA xm ⊆ I := fun t ht ↦ h.mem_I_of_Icc_left ht.1 ht.2
  have hlt := (IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h)
  refine intermediate_value_Ioo' h.xA_lt_xm.le (h.continuousOn_phi.mono hsub) ?_
  rw [h.anchor_left]; exact ⟨by linarith, by linarith⟩

/-- Above the critical manifold along a vertical segment contained in `J`, `f x y < 0`. -/
lemma IsRelaxationOscillatorOn.f_lt_zero_of_gt_on_Icc
    {x y : ℝ} (hx : x ∈ I) (hy : φ x < y) (hseg : Set.Icc (φ x) y ⊆ J) : f x y < 0 := by
  have hd_y : HasDerivAt (fun v ↦ f x v) (partialY f x (φ x)) (φ x) := by
    simpa [Function.comp_def, smul_eq_mul] using
      (h.hasFDerivAt_f hx (h.phi_mem_J x hx)).comp_hasDerivAt (φ x)
        ((hasDerivAt_const (φ x) x).prodMk (hasDerivAt_id' (φ x)))
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f x (φ x + t) - f x (φ x)) < 0 :=
    hd_y.tendsto_slope_zero_right (Iio_mem_nhds (h.partialY_neg_on_manifold hx))
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < y - φ x := nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hy))
  obtain ⟨t, ht1, ht2, ht0⟩ := (hneg.and (hlt.and self_mem_nhdsWithin)).exists
  rw [h.f_phi_eq_zero hx, sub_zero] at ht1
  have ht_pos : 0 < t := ht0
  have hfv₁ : f x (φ x + t) < 0 := by
    have hmul := mul_neg_of_neg_of_pos ht1 ht_pos
    have heq : t⁻¹ * f x (φ x + t) * t = f x (φ x + t) := by field_simp [ht_pos.ne']
    linarith
  have hv₁ : φ x + t ∈ Ioo (φ x) y := ⟨by linarith, by linarith⟩
  have hfne : ∀ v ∈ Icc (φ x + t) y, f x v ≠ 0 := fun v hv hfz ↦ by
    have := (h.critical_manifold_iff x hx v (hseg ⟨hv₁.1.le.trans hv.1, hv.2⟩)).mp hfz
    linarith [hv₁.1, hv.1]
  by_contra! hge
  obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hv₁.2.le
    (h.smooth_f.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun v hv ↦ ⟨hx, hseg ⟨hv₁.1.le.trans hv.1, hv.2⟩⟩) ⟨hfv₁.le, hge⟩
  exact hfne c hc hcz

/-- Below the critical manifold along a vertical segment contained in `J`, `0 < f x y`. -/
lemma IsRelaxationOscillatorOn.f_gt_zero_of_lt_on_Icc
    {x y : ℝ} (hx : x ∈ I) (hy : y < φ x) (hseg : Set.Icc y (φ x) ⊆ J) : 0 < f x y := by
  have hseg' : Set.Icc (-φ (-(-x))) (-y) ⊆ Neg.neg ⁻¹' J := fun v hv ↦ by
    simp only [neg_neg] at hv; exact hseg ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hlt := IsRelaxationOscillatorOn.f_lt_zero_of_gt_on_Icc (IsRelaxationOscillatorOn.reflect h)
    (x := -x) (y := -y)
    (by change -(-x) ∈ I; rwa [neg_neg]) (by simp only [neg_neg]; linarith) hseg'
  simp only [neg_neg] at hlt; linarith

end DomainGeometry

/-! ## 3. Elementary 1D ODE Barrier and Comparison Lemmas -/

section ComparisonLemmas

private lemma eventually_ball_of_nhdsWithin {x : ℝ} {s : Set ℝ} {p : ℝ → Prop}
    (hp : ∀ᶠ y in 𝓝[s] x, p y) : ∃ ε > 0, ∀ y ∈ s, dist y x < ε → p y := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hp
  exact ⟨ε, hε, fun y hy hd ↦ hsub ⟨hd, hy⟩⟩

private lemma exists_left_close {a t₀ ε : ℝ} (hlt : a < t₀) (hε : 0 < ε) :
    ∃ s ∈ Ioo a t₀, dist s t₀ < ε := by
  set s := t₀ - min (ε / 2) ((t₀ - a) / 2)
  have hm : 0 < min (ε / 2) ((t₀ - a) / 2) := lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt))
  refine ⟨s, ⟨by linarith [min_le_right (ε / 2) ((t₀ - a) / 2)], by linarith⟩, ?_⟩
  rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_left (ε / 2) ((t₀ - a) / 2)]

/-- Strict inward barrier theorem on `[a, b]`: if `h` is continuous on `[a, b]`, non-negative at
`a`, immediately positive to the right of `a` whenever `h a = 0`, and satisfies `h'(t) > 0`
whenever `h(t) = 0` on `(a, b]`, then `h > 0` on `(a, b]`. -/
theorem stay_above_barrier_of_strict_inward {a b : ℝ} {h h' : ℝ → ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn h (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioc a b, HasDerivWithinAt h (h' t) (Set.Icc a b) t)
    (h0 : 0 ≤ h a) (h0_strict : h a = 0 → ∀ᶠ t in 𝓝[>] a, 0 < h t)
    (hinward : ∀ t ∈ Set.Ioc a b, h t = 0 → 0 < h' t) :
    ∀ t ∈ Set.Ioc a b, 0 < h t := by
  intro t ht; by_contra! hle
  set B : Set ℝ := {s ∈ Set.Ioc a b | h s ≤ 0}
  have hB_ne : B.Nonempty := ⟨t, ht, hle⟩
  have hB_bdd : BddBelow B := ⟨a, fun s hs ↦ hs.1.1.le⟩
  set t₀ : ℝ := sInf B
  have ha_lt_b : a < b := ht.1.trans_le ht.2
  have ha_lt_t₀ : a < t₀ := by
    have hpos_right : ∀ᶠ s in 𝓝[>] a, 0 < h s := h0.lt_or_eq.elim (fun hpos ↦ by
      have hnhds : ∀ᶠ s in 𝓝[Icc a b] a, 0 < h s :=
        hcont a (left_mem_Icc.mpr hab) (Ioi_mem_nhds hpos)
      rw [eventually_nhdsWithin_iff] at hnhds ⊢
      filter_upwards [hnhds, Iio_mem_nhds ha_lt_b] with s hs hsb hsa
      exact hs ⟨le_of_lt hsa, le_of_lt hsb⟩) fun heq ↦ h0_strict heq.symm
    obtain ⟨δ, hδ_pos, hδ⟩ := eventually_ball_of_nhdsWithin hpos_right
    have hlb : a + min (δ / 2) (b - a) ≤ t₀ := le_csInf hB_ne fun s hs ↦ by
      by_contra! hlt
      exact absurd (hδ s hs.1.1 (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1.1)]
        linarith [min_le_left (δ / 2) (b - a)])) (not_lt.mpr hs.2)
    linarith [lt_min (half_pos hδ_pos) (sub_pos.mpr ha_lt_b)]
  have ht₀_le_b : t₀ ≤ b := (csInf_le hB_bdd ⟨ht, hle⟩).trans ht.2
  have ht₀_Ioc : t₀ ∈ Ioc a b := ⟨ha_lt_t₀, ht₀_le_b⟩
  have ht₀_Icc : t₀ ∈ Icc a b := Ioc_subset_Icc_self ht₀_Ioc
  have hpos_before : ∀ s ∈ Ioo a t₀, 0 < h s := fun s hs ↦ by
    by_contra! hs_le
    exact absurd (csInf_le hB_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_le_b⟩, hs_le⟩) (not_le.mpr hs.2)
  have ht₀_zero : h t₀ = 0 := le_antisymm
    (by by_contra! hpos
        obtain ⟨ε, hε_pos, hε⟩ :=
          eventually_ball_of_nhdsWithin (hcont t₀ ht₀_Icc (Ioi_mem_nhds hpos))
        obtain ⟨s, hsB, hs_lt⟩ := exists_lt_of_csInf_lt hB_ne (lt_add_of_pos_right t₀ hε_pos)
        exact absurd (hε s (Ioc_subset_Icc_self hsB.1) (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hB_bdd hsB))]; linarith))
          (not_lt.mpr hsB.2))
    (by by_contra! hneg
        obtain ⟨ε, hε_pos, hε⟩ :=
          eventually_ball_of_nhdsWithin (hcont t₀ ht₀_Icc (Iio_mem_nhds hneg))
        obtain ⟨s, hs_Ioo, hs_dist⟩ := exists_left_close ha_lt_t₀ hε_pos
        exact absurd (hε s ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans ht₀_le_b⟩ hs_dist)
          (not_lt.mpr (hpos_before s hs_Ioo).le))
  obtain ⟨ε, hε_pos, hε⟩ := eventually_ball_of_nhdsWithin
    ((hasDerivWithinAt_iff_tendsto_slope.mp (hderiv t₀ ht₀_Ioc))
      (Ioi_mem_nhds (hinward t₀ ht₀_Ioc ht₀_zero)))
  obtain ⟨s, hs_Ioo, hs_dist⟩ := exists_left_close ha_lt_t₀ hε_pos
  have hsl : 0 < (s - t₀)⁻¹ * h s := by
    simpa [slope_def_field, div_eq_inv_mul, ht₀_zero] using
      hε s ⟨⟨hs_Ioo.1.le, hs_Ioo.2.le.trans ht₀_le_b⟩, ne_of_lt hs_Ioo.2⟩ hs_dist
  have hneg_st : s - t₀ < 0 := sub_neg.mpr hs_Ioo.2
  have hmul := mul_neg_of_pos_of_neg hsl hneg_st
  have heq : (s - t₀)⁻¹ * h s * (s - t₀) = h s := by field_simp [hneg_st.ne]
  linarith [hpos_before s hs_Ioo]

/-- Strict inward barrier theorem starting from a strictly positive initial value `0 < h a`. -/
theorem stay_pos_of_strict_inward {a b : ℝ} {h h' : ℝ → ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn h (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioc a b, HasDerivWithinAt h (h' t) (Set.Icc a b) t)
    (h0 : 0 < h a) (hinward : ∀ t ∈ Set.Ioc a b, h t = 0 → 0 < h' t) :
    ∀ t ∈ Set.Icc a b, 0 < h t := fun t ht ↦
  ht.1.eq_or_lt.elim (fun e ↦ e ▸ h0) fun hlt ↦
    stay_above_barrier_of_strict_inward hab hcont hderiv h0.le
      (fun heq ↦ absurd heq h0.ne') hinward t ⟨hlt, ht.2⟩

private lemma mono_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn g (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hnn : ∀ s ∈ Ioo a b, 0 ≤ g' s) : MonotoneOn g (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (fun s hs ↦ by rw [interior_Icc] at hs; exact (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hd s hs).deriv]; exact hnn s hs)

private lemma anti_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn g (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hnp : ∀ s ∈ Ioo a b, g' s ≤ 0) : AntitoneOn g (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    (fun s hs ↦ by rw [interior_Icc] at hs; exact (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hd s hs).deriv]; exact hnp s hs)

/-- Riccati fold-exit upper bound: any continuous solution of `u'(s) ≥ α u(s)^2 + β s` on `[0, T]`
with `u(0) ≥ 0` satisfies `T ≤ 3 * (α * β) ^ (-(1 : ℝ) / 3)`. -/
theorem fold_exit_time_upper {T α β : ℝ} {u u' : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt u (u' s) s)
    (hu0 : 0 ≤ u 0) (hineq : ∀ s ∈ Set.Ioo 0 T, α * u s ^ 2 + β * s ≤ u' s) :
    T ≤ 3 * (α * β) ^ (-(1 : ℝ) / 3) := by
  set s₁ : ℝ := (α * β) ^ (-(1 : ℝ) / 3)
  have hαβ : 0 < α * β := mul_pos hα hβ
  have hs₁_pos : 0 < s₁ := Real.rpow_pos_of_pos hαβ _
  rcases le_or_gt T s₁ with hle | hgt
  · linarith
  · have hsub1 : Icc 0 s₁ ⊆ Icc 0 T := Icc_subset_Icc_right hgt.le
    have hsub2 : Icc s₁ T ⊆ Icc 0 T := Icc_subset_Icc_left hs₁_pos.le
    have hdp : ∀ s : ℝ, HasDerivAt (fun t ↦ (β / 2) * t ^ 2) (β * s) s := fun s ↦ by
      convert (hasDerivAt_pow 2 s).const_mul (β / 2) using 1; ring
    have hmono1 := mono_Icc_of_hasDerivAt (g := fun s ↦ u s - (β / 2) * s ^ 2)
      ((hu_cont.mono hsub1).sub (continuousOn_const.mul (continuousOn_pow 2)))
      (fun s hs ↦ (hu_deriv s ⟨hs.1, hs.2.trans hgt⟩).fun_sub (hdp s))
      (fun s hs ↦ by nlinarith [hineq s ⟨hs.1, hs.2.trans hgt⟩, sq_nonneg (u s)])
    have hu_s₁_ge : (β / 2) * s₁ ^ 2 ≤ u s₁ := by
      have h01 := hmono1 ⟨le_rfl, hs₁_pos.le⟩ ⟨hs₁_pos.le, le_rfl⟩ hs₁_pos.le
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h01
      linarith
    have hu_s₁_pos : 0 < u s₁ :=
      lt_of_lt_of_le (mul_pos (half_pos hβ) (sq_pos_of_pos hs₁_pos)) hu_s₁_ge
    have hmono_u := mono_Icc_of_hasDerivAt (hu_cont.mono hsub2)
      (fun s hs ↦ hu_deriv s ⟨hs₁_pos.trans hs.1, hs.2⟩)
      (fun s hs ↦ by
        nlinarith [hineq s ⟨hs₁_pos.trans hs.1, hs.2⟩, sq_nonneg (u s),
          mul_pos hβ (hs₁_pos.trans hs.1)])
    have hu_pos_on : ∀ s ∈ Icc s₁ T, 0 < u s := fun s hs ↦
      lt_of_lt_of_le hu_s₁_pos (hmono_u ⟨le_rfl, hgt.le⟩ hs hs.1)
    have hmono_g := mono_Icc_of_hasDerivAt (g := fun s ↦ -(u s)⁻¹ - α * s)
      (((hu_cont.mono hsub2).inv₀ fun s hs ↦ (hu_pos_on s hs).ne').neg.sub
        (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ ((hu_deriv s ⟨hs₁_pos.trans hs.1, hs.2⟩).fun_inv
        (hu_pos_on s (Ioo_subset_Icc_self hs)).ne').fun_neg.fun_sub
        ((hasDerivAt_id' s).const_mul α))
      (fun s hs ↦ by
        have hpos := hu_pos_on s (Ioo_subset_Icc_self hs)
        have hdiv : α ≤ u' s / u s ^ 2 := (le_div_iff₀ (sq_pos_of_pos hpos)).mpr (by
          nlinarith [hineq s ⟨hs₁_pos.trans hs.1, hs.2⟩, mul_pos hβ (hs₁_pos.trans hs.1)])
        have heq : -(-u' s / u s ^ 2) - α * 1 = u' s / u s ^ 2 - α := by ring
        linarith)
    have hg_le := hmono_g ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
    have hinv_T : -(u T)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr (hu_pos_on T ⟨hgt.le, le_rfl⟩))
    have hinv_s₁ : (u s₁)⁻¹ ≤ 2 / (β * s₁ ^ 2) := by
      have h1 := inv_anti₀ (mul_pos (half_pos hβ) (sq_pos_of_pos hs₁_pos)) hu_s₁_ge
      have h2 : ((β / 2) * s₁ ^ 2)⁻¹ = 2 / (β * s₁ ^ 2) := by field_simp [hβ.ne', hs₁_pos.ne']
      linarith
    have hs₁_cube : α * β * s₁ ^ 3 = 1 := by
      have hpow : s₁ ^ (3 : ℝ) = (α * β)⁻¹ := by
        dsimp only [s₁]
        rw [← Real.rpow_mul hαβ.le, show -(1 : ℝ) / 3 * 3 = -1 by norm_num, Real.rpow_neg_one]
      have hnat : s₁ ^ (3 : ℕ) = (α * β)⁻¹ := by simpa [Real.rpow_natCast] using hpow
      rw [hnat]; field_simp [hα.ne', hβ.ne']
    have h2s₁ : 2 / (α * (β * s₁ ^ 2)) = 2 * s₁ := by
      rw [div_eq_iff (by positivity : α * (β * s₁ ^ 2) ≠ 0)]; nlinarith [hs₁_cube]
    have h1 : T - s₁ < 2 / (β * s₁ ^ 2) / α := (lt_div_iff₀' hα).mpr (by linarith)
    have h2 : 2 / (β * s₁ ^ 2) / α = 2 / (α * (β * s₁ ^ 2)) := by ring
    linarith

/-- Riccati lower time bound: a non-negative solution of `u'(s) ≤ A u(s)^2 + B` growing from
`u(0) = 0` to `u(T) = δ ≥ √(B / A)` takes time at least `1 / (2 √(A B))`. -/
theorem fold_drop_lower {T A B δ : ℝ} {u u' : ℝ → ℝ}
    (hT : 0 ≤ T) (hA : 0 < A) (hB : 0 < B) (hδ : Real.sqrt (B / A) ≤ δ)
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt u (u' s) s)
    (hu0 : u 0 = 0) (huT : u T = δ) (hu_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ u s)
    (hineq : ∀ s ∈ Set.Ioo 0 T, u' s ≤ A * u s ^ 2 + B) :
    1 / (2 * Real.sqrt (A * B)) ≤ T := by
  set r : ℝ := Real.sqrt (B / A)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hB hA)
  set S : Set ℝ := {s ∈ Icc 0 T | r ≤ u s}
  have hS_ne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, huT ▸ hδ⟩
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  set sStar : ℝ := sInf S
  have hsStar_ge : 0 ≤ sStar := le_csInf hS_ne fun s hs ↦ hs.1.1
  have hsStar_le : sStar ≤ T := csInf_le hS_bdd ⟨⟨hT, le_rfl⟩, huT ▸ hδ⟩
  have hu_sStar_ge : r ≤ u sStar := by
    by_contra! hlt
    obtain ⟨ε, hε_pos, hε⟩ :=
      eventually_ball_of_nhdsWithin (hu_cont sStar ⟨hsStar_ge, hsStar_le⟩ (Iio_mem_nhds hlt))
    obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right sStar hε_pos)
    exact absurd (hε s hsS.1 (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hsS))]; linarith))
      (not_lt.mpr hsS.2)
  have hsStar_pos : 0 < sStar := hsStar_ge.eq_or_lt.elim
    (fun heq ↦ by rw [← heq, hu0] at hu_sStar_ge; linarith) id
  have hu_lt_before : ∀ s ∈ Ioo 0 sStar, u s < r := fun s hs ↦ by
    by_contra! hge
    exact absurd (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans hsStar_le⟩, hge⟩) (not_le.mpr hs.2)
  have hanti := anti_Icc_of_hasDerivAt (g := fun s ↦ u s - 2 * B * s)
    ((hu_cont.mono (Icc_subset_Icc_right hsStar_le)).sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (hu_deriv s ⟨hs.1, hs.2.trans_le hsStar_le⟩).fun_sub
      ((hasDerivAt_id' s).const_mul (2 * B)))
    (fun s hs ↦ by
      have hsq : u s ^ 2 ≤ r ^ 2 :=
        sq_le_sq' (by linarith [hu_nonneg s ⟨hs.1.le, hs.2.le.trans hsStar_le⟩])
          (hu_lt_before s hs).le
      have hAr2 : A * r ^ 2 = B := by
        rw [Real.sq_sqrt (div_nonneg hB.le hA.le)]; field_simp [hA.ne']
      nlinarith [hineq s ⟨hs.1, hs.2.trans_le hsStar_le⟩])
  have hstep := hanti ⟨le_rfl, hsStar_pos.le⟩ ⟨hsStar_pos.le, le_rfl⟩ hsStar_pos.le
  simp only [hu0, mul_zero, sub_zero] at hstep
  have heq : r / (2 * B) = 1 / (2 * Real.sqrt (A * B)) := by
    rw [show r = Real.sqrt (B / A) from rfl, Real.sqrt_div hB.le A, Real.sqrt_mul hA.le B]
    field_simp [(Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr hB).ne', hB.ne']
    linarith [Real.mul_self_sqrt hB.le]
  rw [← heq]; exact (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * B)).mpr (by nlinarith)

/-- Exponential-decay logarithmic upper time bound: if `u ≥ 0` on `[0, T]` starts at `u(0) ≤ δ`
and satisfies `u'(s) ≤ -(a u(s) + b)` with `a, b > 0`, then `T ≤ (1 / a) * log (1 + a δ / b)`. -/
theorem approach_time_log_bound {T a b δ : ℝ} {u u' : ℝ → ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 < b) (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt u (u' s) s) (hu0 : u 0 ≤ δ)
    (hu_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ u s)
    (hineq : ∀ s ∈ Set.Ioo 0 T, u' s ≤ -(a * u s + b)) :
    T ≤ (1 / a) * Real.log (1 + a * δ / b) := by
  have hpos_on : ∀ s ∈ Icc 0 T, 0 < a * u s + b := fun s hs ↦ by nlinarith [hu_nonneg s hs]
  have hanti := anti_Icc_of_hasDerivAt (g := fun s ↦ Real.log (a * u s + b) + a * s)
    ((((continuousOn_const.mul hu_cont).add continuousOn_const).log
      fun s hs ↦ (hpos_on s hs).ne').add (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ ((((hu_deriv s hs).const_mul a).add_const b).log
      (hpos_on s (Ioo_subset_Icc_self hs)).ne').fun_add ((hasDerivAt_id' s).const_mul a))
    (fun s hs ↦ by
      have hpos := hpos_on s (Ioo_subset_Icc_self hs)
      have h1 : a * u' s / (a * u s + b) + a * 1 =
          (a * u' s + a * (a * u s + b)) / (a * u s + b) := by field_simp [hpos.ne']
      rw [h1]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hineq s hs]) hpos.le)
  have hle := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT; simp only [mul_zero, add_zero] at hle
  have hlog_b := Real.log_le_log hb (by nlinarith [hu_nonneg T ⟨hT, le_rfl⟩] : b ≤ a * u T + b)
  have hlog_0 := Real.log_le_log (hpos_on 0 ⟨le_rfl, hT⟩) (by nlinarith : a * u 0 + b ≤ a * δ + b)
  have hδ_pos : 0 < a * δ + b := lt_of_lt_of_le (hpos_on 0 ⟨le_rfl, hT⟩) (by nlinarith)
  have hratio : Real.log (a * δ + b) - Real.log b = Real.log (1 + a * δ / b) := by
    rw [← Real.log_div hδ_pos.ne' hb.ne']; congr 1; field_simp [hb.ne']; ring
  rw [one_div, inv_mul_eq_div]; exact (le_div_iff₀' ha).mpr (by linarith)

end ComparisonLemmas

/-! ## 4. Uniform Compact Geometric Bounds (`RelaxationBounds`) -/

section BoundsBundle

/-- Bundle of uniform compact geometric, derivative, fold, landing, fast-jump, and Lipschitz
constants for a domain-localized relaxation oscillator `IsRelaxationOscillatorOn` inside an open
neighborhood `W ⊆ I ×ˢ J` of `singularCycleClosure φ xA xm xM xC`. -/
structure RelaxationBounds {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) (W : Set (ℝ × ℝ)) where
  /-- Left-branch midpoint abscissa. -/ x₀ : ℝ
  /-- Common mid-height `(φ xm + φ xM) / 2`. -/ y₀ : ℝ
  hx₀ : x₀ ∈ Set.Ioo xA xm
  hy₀ : y₀ = (φ xm + φ xM) / 2
  hφx₀ : φ x₀ = y₀
  /-- Singular-cycle neighborhood thickening scale. -/ δW : ℝ
  hδW_pos : 0 < δW
  hK_sub_W : Metric.cthickening (4 * δW) (singularCycleClosure φ xA xm xM xC) ⊆ W
  hI_pad : Set.Icc (xA - 4 * δW) (xC + 4 * δW) ⊆ I
  hJ_pad : Set.Icc (φ xm - 4 * δW) (φ xM + 4 * δW) ⊆ J
  /-- Slow-branch tubular radius. -/ δ₀ : ℝ
  /-- Fold-neighborhood quadratic-approximation radius. -/ δ₁ : ℝ
  /-- Fast-jump landing-box radius. -/ δ₂ : ℝ
  hδ₀_pos : 0 < δ₀
  hδ₁_pos : 0 < δ₁
  hδ₂_pos : 0 < δ₂
  hδ₀_lt : δ₀ < min δW (min ((xm - x₀) / 4) (min ((x₀ - xA) / 4)
    (min ((xC - xM) / 4) ((xM - xm) / 4))))
  hδ₁_le : δ₁ ≤ δ₀
  hδ₂_le : δ₂ ≤ δ₀
  /-- Positive lower bound on `-∂_y f` along attracting branches. -/ mY : ℝ
  /-- Positive upper bound on `-∂_y f` along attracting branches. -/ MY : ℝ
  /-- Positive lower bound on `|g|` along attracting branches. -/ mG : ℝ
  /-- Positive upper bound on `|g|` along attracting branches. -/ MG : ℝ
  hm_y : 0 < mY
  hMy : mY ≤ MY
  hm_g : 0 < mG
  hMg : mG ≤ MG
  /-- Positive lower linear fold-slope coefficient for `-φ'`. -/ c₁ : ℝ
  /-- Positive upper linear fold-slope coefficient for `-φ'`. -/ C₁ : ℝ
  /-- Positive lower quadratic fold-curvature constant for `φ`. -/ cφ : ℝ
  /-- Positive upper quadratic fold-curvature constant for `φ`. -/ Cφ : ℝ
  /-- Positive lower slope bound for `-φ'` near landing points. -/ c₃ : ℝ
  /-- Positive upper slope bound for `-φ'` near landing points. -/ C₃ : ℝ
  hc₁ : 0 < c₁
  hC₁ : c₁ ≤ C₁
  hc_φ : 0 < cφ
  hC_φ : cφ ≤ Cφ
  hc₃ : 0 < c₃
  hC₃ : c₃ ≤ C₃
  hδ₂_scale : (2 * C₃ + 2) * δ₂ ≤ δ₀
  hleft_box_K : ∀ x ∈ Set.Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hleft_fy : ∀ x ∈ Set.Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY
  hleft_g : ∀ x ∈ Set.Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    -MG ≤ g x y ∧ g x y ≤ -mG
  hleft_dphi : ∀ x ∈ Set.Icc (xA - δ₀) xm,
    c₁ * (xm - x) ≤ -deriv φ x ∧ -deriv φ x ≤ C₁ * (xm - x)
  hfold_m_phi : ∀ x ∈ Set.Icc (xm - δ₁) (xm + δ₁),
    cφ * (x - xm) ^ 2 ≤ φ x - φ xm ∧ φ x - φ xm ≤ Cφ * (x - xm) ^ 2
  hland_C_box_K : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂),
    ∀ y ∈ Set.Icc (φ xC - (C₃ + 2) * δ₂) (φ xC + (C₃ + 2) * δ₂),
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hland_C_fy : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂),
    ∀ y ∈ Set.Icc (φ xC - (C₃ + 2) * δ₂) (φ xC + (C₃ + 2) * δ₂),
    -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY
  hland_C_g : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂),
    ∀ y ∈ Set.Icc (φ xC - (C₃ + 2) * δ₂) (φ xC + (C₃ + 2) * δ₂),
    mG ≤ g x y ∧ g x y ≤ MG
  hland_C_dphi : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂), c₃ ≤ -deriv φ x ∧ -deriv φ x ≤ C₃
  hland_C_phi_near : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂), |φ x - φ xC| ≤ C₃ * δ₂
  /-- Vertical half-width of the fast-jump strip. -/ δJump : ℝ
  /-- Positive lower bound on `|f|` across the fast-jump strip. -/ cJump : ℝ
  hδ_jump_pos : 0 < δJump
  hδ_jump_le : δJump ≤ min δ₁ δ₂
  hc_jump : 0 < cJump
  hjump_b_K : ∀ x ∈ Set.Icc (xm + δ₁) (xC - δ₂), ∀ y, |y - φ xm| ≤ δJump →
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hjump_b_f : ∀ x ∈ Set.Icc (xm + δ₁) (xC - δ₂), ∀ y, |y - φ xm| ≤ δJump → cJump ≤ f x y
  hright_box_K : ∀ x ∈ Set.Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hright_fy : ∀ x ∈ Set.Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY
  hright_g : ∀ x ∈ Set.Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    mG ≤ g x y ∧ g x y ≤ MG
  hright_dphi : ∀ x ∈ Set.Icc xM (xC + δ₀),
    c₁ * (x - xM) ≤ -deriv φ x ∧ -deriv φ x ≤ C₁ * (x - xM)
  hfold_M_phi : ∀ x ∈ Set.Icc (xM - δ₁) (xM + δ₁),
    cφ * (xM - x) ^ 2 ≤ φ xM - φ x ∧ φ xM - φ x ≤ Cφ * (xM - x) ^ 2
  hland_A_box_K : ∀ x ∈ Set.Icc (xA - δ₂) (xA + δ₂),
    ∀ y ∈ Set.Icc (φ xA - (C₃ + 2) * δ₂) (φ xA + (C₃ + 2) * δ₂),
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hland_A_fy : ∀ x ∈ Set.Icc (xA - δ₂) (xA + δ₂),
    ∀ y ∈ Set.Icc (φ xA - (C₃ + 2) * δ₂) (φ xA + (C₃ + 2) * δ₂),
    -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY
  hland_A_g : ∀ x ∈ Set.Icc (xA - δ₂) (xA + δ₂),
    ∀ y ∈ Set.Icc (φ xA - (C₃ + 2) * δ₂) (φ xA + (C₃ + 2) * δ₂),
    -MG ≤ g x y ∧ g x y ≤ -mG
  hland_A_dphi : ∀ x ∈ Set.Icc (xA - δ₂) (xA + δ₂), c₃ ≤ -deriv φ x ∧ -deriv φ x ≤ C₃
  hland_A_phi_near : ∀ x ∈ Set.Icc (xA - δ₂) (xA + δ₂), |φ x - φ xA| ≤ C₃ * δ₂
  hjump_t_K : ∀ x ∈ Set.Icc (xA + δ₂) (xM - δ₁), ∀ y, |y - φ xM| ≤ δJump →
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hjump_t_f : ∀ x ∈ Set.Icc (xA + δ₂) (xM - δ₁), ∀ y, |y - φ xM| ≤ δJump → f x y ≤ -cJump
  /-- Uniform bound on `|∂_x f|` on the `3 * δW` thickening. -/ MFx : ℝ
  /-- Uniform bound on `|∂_y g|` on the `3 * δW` thickening. -/ MGy : ℝ
  /-- Uniform bound on `|g|` on the `3 * δW` thickening. -/ MGAll : ℝ
  /-- Vertical Lipschitz constant for `∂_x f` along attracting branches. -/ LFx : ℝ
  /-- Positive lower bound on `-∂_x f` away from the folds. -/ cFx : ℝ
  hM_fx : 0 < MFx
  hM_gy : 0 < MGy
  hM_g_all : 0 < MGAll
  hL_fx : 0 < LFx
  hc_fx : 0 < cFx
  hK3_fx : ∀ p ∈ Metric.cthickening (3 * δW) (singularCycleClosure φ xA xm xM xC),
    |partialX f p.1 p.2| ≤ MFx
  hK3_gy : ∀ p ∈ Metric.cthickening (3 * δW) (singularCycleClosure φ xA xm xM xC),
    |partialY g p.1 p.2| ≤ MGy
  hK3_g : ∀ p ∈ Metric.cthickening (3 * δW) (singularCycleClosure φ xA xm xM xC),
    |g p.1 p.2| ≤ MGAll
  hleft_fx_lip : ∀ x ∈ Set.Icc (xA - δ₀) xm, ∀ y, |y - φ x| ≤ δ₀ →
    partialX f x y ≤ LFx * |y - φ x|
  hright_fx_lip : ∀ x ∈ Set.Icc xM (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    partialX f x y ≤ LFx * |y - φ x|
  hcore_fx : ∀ x ∈ Set.Icc (x₀ + (xm - x₀) / 4) (xm - (xm - x₀) / 4), ∀ y, |y - φ x| ≤ δ₀ →
    partialX f x y ≤ -cFx

/-! ### Private Helpers for Constructing `RelaxationBounds` -/

private lemma mvt_bounds_of_deriv_Icc {ψ : ℝ → ℝ} {a b m M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ψ (deriv ψ t) t)
    (hlo : ∀ t ∈ Ioo a b, m ≤ deriv ψ t) (hhi : ∀ t ∈ Ioo a b, deriv ψ t ≤ M) :
    m * (b - a) ≤ ψ b - ψ a ∧ ψ b - ψ a ≤ M * (b - a) := by
  have h1 : MonotoneOn (fun t ↦ ψ t - m * t) (Icc a b) :=
    mono_Icc_of_hasDerivAt (hcont.sub (continuousOn_const.mul continuousOn_id))
      (fun t ht ↦ (hderiv t ht).fun_sub ((hasDerivAt_id' t).const_mul m))
      (fun t ht ↦ by linarith [hlo t ht])
  have h2 : AntitoneOn (fun t ↦ ψ t - M * t) (Icc a b) :=
    anti_Icc_of_hasDerivAt (hcont.sub (continuousOn_const.mul continuousOn_id))
      (fun t ht ↦ (hderiv t ht).fun_sub ((hasDerivAt_id' t).const_mul M))
      (fun t ht ↦ by linarith [hhi t ht])
  exact ⟨by linarith [h1 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab],
    by linarith [h2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]⟩

private lemma lipschitz_on_Icc_of_deriv_le {ψ : ℝ → ℝ} {A B L : ℝ}
    (hcont : ContinuousOn ψ (Icc A B))
    (hderiv : ∀ t ∈ Icc A B, HasDerivAt ψ (deriv ψ t) t)
    (hbd : ∀ t ∈ Icc A B, |deriv ψ t| ≤ L)
    {a b : ℝ} (ha : a ∈ Icc A B) (hb : b ∈ Icc A B) : |ψ a - ψ b| ≤ L * |a - b| := by
  have haux : ∀ u v : ℝ, u ≤ v → u ∈ Icc A B → v ∈ Icc A B → |ψ v - ψ u| ≤ L * (v - u) :=
    fun u v huv hu hv ↦ by
      have hsub : Icc u v ⊆ Icc A B := fun t ht ↦ ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
      have hmvt := mvt_bounds_of_deriv_Icc (m := -L) (M := L) huv (hcont.mono hsub)
        (fun t ht ↦ hderiv t (hsub (Ioo_subset_Icc_self ht)))
        (fun t ht ↦ (abs_le.mp (hbd t (hsub (Ioo_subset_Icc_self ht)))).1)
        (fun t ht ↦ (abs_le.mp (hbd t (hsub (Ioo_subset_Icc_self ht)))).2)
      exact abs_le.mpr ⟨by linarith [hmvt.1], hmvt.2⟩
  rcases le_total a b with hle | hle
  · rw [abs_sub_comm (ψ a), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact haux a b hle ha hb
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact haux b a hle hb ha

private lemma nonneg_of_deriv2_nonneg {ψ ψ' : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (h0 : ψ c = 0) (hd0 : ψ' c = 0)
    (hd1 : ∀ t ∈ Icc (c - δ) (c + δ), HasDerivAt ψ (ψ' t) t)
    (hd2 : ∀ t ∈ Icc (c - δ) (c + δ), HasDerivAt ψ' (deriv ψ' t) t)
    (hnn : ∀ t ∈ Ioo (c - δ) (c + δ), 0 ≤ deriv ψ' t) :
    ∀ x ∈ Icc (c - δ) (c + δ), 0 ≤ ψ x := by
  have hd_mono := mono_Icc_of_hasDerivAt (fun t ht ↦ (hd2 t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd2 t (Ioo_subset_Icc_self ht)) hnn
  have hc_mem : c ∈ Icc (c - δ) (c + δ) := ⟨by linarith, by linarith⟩
  intro x hx
  rcases le_total c x with hle | hle
  · have hsub : Icc c x ⊆ Icc (c - δ) (c + δ) := fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans hx.2⟩
    have hmono := mono_Icc_of_hasDerivAt
      (fun t ht ↦ (hd1 t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd1 t (hsub (Ioo_subset_Icc_self ht)))
      (fun t ht ↦ by linarith [hd_mono hc_mem (hsub (Ioo_subset_Icc_self ht)) ht.1.le])
    linarith [hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle]
  · have hsub : Icc x c ⊆ Icc (c - δ) (c + δ) := fun t ht ↦ ⟨hx.1.trans ht.1, by linarith [ht.2]⟩
    have hanti := anti_Icc_of_hasDerivAt
      (fun t ht ↦ (hd1 t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd1 t (hsub (Ioo_subset_Icc_self ht)))
      (fun t ht ↦ by linarith [hd_mono (hsub (Ioo_subset_Icc_self ht)) hc_mem ht.2.le])
    linarith [hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle]

private lemma abs_sub_le_of_mem_uIcc {a b v r : ℝ} (h : |a - b| ≤ r) (hv : v ∈ uIcc a b) :
    |v - b| ≤ r := by
  rcases le_total a b with hle | hle
  · rw [uIcc_of_le hle] at hv; rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h; linarith [hv.1]
  · rw [uIcc_of_ge hle] at hv; rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h; linarith [hv.2]

private lemma dist_proj_Icc_le {a b x r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r)
    (hx : x ∈ Icc (a - r) (b + r)) : |x - max a (min x b)| ≤ r := by
  rw [abs_le]
  rcases le_total x a with h1 | h1
  · rw [max_eq_left ((min_le_left x b).trans h1)]; exact ⟨by linarith [hx.1], by linarith⟩
  · rcases le_total x b with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right h2, max_eq_right hab]; exact ⟨by linarith, by linarith [hx.2]⟩

private lemma exists_cthickening_subset_open {α : Type*} [PseudoMetricSpace α]
    {K W : Set α} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ r > 0, Metric.cthickening r K ⊆ W := by
  rcases hK.exists_thickening_subset_open hW hKW with ⟨ε, hε, hsub⟩
  exact ⟨ε / 2, half_pos hε,
    (Metric.cthickening_subset_thickening' hε (half_lt_self hε) K).trans hsub⟩

private lemma exists_Icc_pad_subset_open {a b : ℝ} {U : Set ℝ} (hab : a ≤ b) (hU : IsOpen U)
    (hsub : Icc a b ⊆ U) : ∃ r > 0, Icc (a - r) (b + r) ⊆ U := by
  obtain ⟨r, hr, hth⟩ := exists_cthickening_subset_open isCompact_Icc hU hsub
  refine ⟨r, hr, fun x hx ↦ hth (Metric.mem_cthickening_of_dist_le x (max a (min x b)) r (Icc a b)
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ ?_)⟩
  rw [Real.dist_eq]; exact dist_proj_Icc_le hab hr.le hx

private lemma cthickening_preimage_neg {K : Set (ℝ × ℝ)} (r : ℝ) :
    Metric.cthickening r (Neg.neg ⁻¹' K) = Neg.neg ⁻¹' Metric.cthickening r K := by
  ext p; simp only [Metric.mem_cthickening_iff, mem_preimage]
  have hinf : Metric.infEDist p (Neg.neg ⁻¹' K) = Metric.infEDist (-p) K := by
    simp only [Metric.infEDist]
    exact le_antisymm
      (le_iInf fun (q : ℝ × ℝ) ↦ le_iInf fun (hq : q ∈ K) ↦
        iInf_le_of_le (-q) (iInf_le_of_le (by simpa using hq) (by rw [← edist_neg_neg, neg_neg])))
      (le_iInf fun (q : ℝ × ℝ) ↦ le_iInf fun (hq : -q ∈ K) ↦
        iInf_le_of_le (-q) (iInf_le_of_le hq (by rw [← edist_neg_neg, neg_neg, neg_neg])))
  rw [hinf]

private lemma exists_pos_bound_on_compact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {ψ : α → ℝ} (hcont : ContinuousOn ψ K) :
    ∃ M > 0, ∀ p ∈ K, |ψ p| ≤ M := K.eq_empty_or_nonempty.elim
  (fun hE ↦ ⟨1, one_pos, fun _ hp ↦ by rw [hE] at hp; exact False.elim hp⟩) fun hne ↦ by
    obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hne hcont.abs
    exact ⟨max (|ψ p₀|) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun p hp ↦ (hp₀ hp).trans (le_max_left _ _)⟩

private lemma exists_pos_bounds_on_compact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (hKne : K.Nonempty)
    {ψ : α → ℝ} (hcont : ContinuousOn ψ K) (hpos : ∀ p ∈ K, 0 < ψ p) :
    ∃ m M, 0 < m ∧ m ≤ M ∧ ∀ p ∈ K, m ≤ ψ p ∧ ψ p ≤ M := by
  obtain ⟨p₁, hp₁, hmin⟩ := hK.exists_isMinOn hKne hcont
  obtain ⟨p₂, hp₂, hmax⟩ := hK.exists_isMaxOn hKne hcont
  exact ⟨ψ p₁, ψ p₂, hpos p₁ hp₁, hmin hp₂, fun p hp ↦ ⟨hmin hp, hmax hp⟩⟩

private lemma continuousOn_fderiv_apply_open {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ⊤ F U) (v : ℝ × ℝ) :
    ContinuousOn (fun p ↦ fderiv ℝ F p v) U :=
  ContinuousOn.clm_apply (fun p hp ↦ ((hF.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 0)
    (by simp)).continuousAt.continuousWithinAt) continuousOn_const

private lemma continuousOn_partialX_f_rect {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) :
    ContinuousOn (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) (I ×ˢ J) :=
  (continuousOn_fderiv_apply_open (h.open_I.prod h.open_J) h.smooth_f (1, 0)).congr
    fun p hp ↦ by simp [(h.hasFDerivAt_f hp.1 hp.2).fderiv]

private lemma continuousOn_partialY_f_rect {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) :
    ContinuousOn (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) (I ×ˢ J) :=
  (continuousOn_fderiv_apply_open (h.open_I.prod h.open_J) h.smooth_f (0, 1)).congr
    fun p hp ↦ by simp [(h.hasFDerivAt_f hp.1 hp.2).fderiv]

private lemma continuousOn_partialY_g_rect {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) :
    ContinuousOn (fun p : ℝ × ℝ ↦ partialY g p.1 p.2) (I ×ˢ J) :=
  (continuousOn_fderiv_apply_open (h.open_I.prod h.open_J) h.smooth_g (0, 1)).congr
    fun p hp ↦ by simp [(h.hasFDerivAt_g hp.1 hp.2).fderiv]

private lemma exists_lipschitz_partialX_on_compact {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK_sub : K ⊆ I ×ˢ J) :
    ∃ L > 0, ∀ x y₁ y₂ : ℝ, (∀ v ∈ uIcc y₁ y₂, (x, v) ∈ K) →
      |partialX f x y₁ - partialX f x y₂| ≤ L * |y₁ - y₂| := by
  have hcd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) (I ×ˢ J) := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2)) (I ×ˢ J) := fun p hp ↦
      ((h.smooth_f.contDiffAt ((h.open_I.prod h.open_J).mem_nhds hp)).fderiv_right (m := 1)
        (by simp)).contDiffWithinAt
    exact (hfd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ by
      simp [(h.hasFDerivAt_f hp.1 hp.2).fderiv]
  have hcont_on : ContinuousOn (fderiv ℝ (fun q : ℝ × ℝ ↦ partialX f q.1 q.2)) (I ×ˢ J) :=
    fun p hp ↦ ((hcd.contDiffAt ((h.open_I.prod h.open_J).mem_nhds hp)).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨L, hL_pos, hL⟩ := exists_pos_bound_on_compact hK (hcont_on.mono hK_sub).norm
  refine ⟨L, hL_pos, fun x y₁ y₂ hseg ↦ ?_⟩
  have hderiv_v : ∀ v ∈ Icc (min y₁ y₂) (max y₁ y₂),
      HasDerivAt (fun t ↦ partialX f x t)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ partialX f q.1 q.2) (x, v) (0, 1)) v := fun v hv ↦ by
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ partialX f q.1 q.2) (x, v) :=
      (hcd.contDiffAt ((h.open_I.prod h.open_J).mem_nhds (hK_sub (hseg v hv)))).differentiableAt
        (by simp)
    exact hdiff.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v x).prodMk (hasDerivAt_id' v))
  refine lipschitz_on_Icc_of_deriv_le (A := min y₁ y₂) (B := max y₁ y₂)
    (fun v hv ↦ (hderiv_v v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ by have hd := hderiv_v v hv; rwa [hd.deriv]) (fun v hv ↦ ?_)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [(hderiv_v v hv).deriv]
  have h1 := ContinuousLinearMap.le_opNorm
    (fderiv ℝ (fun q : ℝ × ℝ ↦ partialX f q.1 q.2) (x, v)) ((0 : ℝ), (1 : ℝ))
  have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [hnorm01, mul_one, Real.norm_eq_abs] at h1
  have h2 := hL (x, v) (hseg v hv); rw [abs_of_nonneg (norm_nonneg _)] at h2
  exact h1.trans h2

private lemma exists_left_branch_bounds {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {δW : ℝ} (hδW_pos : 0 < δW)
    (hK_sub : Metric.cthickening (4 * δW) (singularCycleClosure φ xA xm xM xC) ⊆ I ×ˢ J)
    (hI_pad : Set.Icc (xA - 4 * δW) (xC + 4 * δW) ⊆ I) :
    ∃ δ₀ mY MY mG MG c₁ C₁ : ℝ,
      0 < δ₀ ∧ δ₀ < δW ∧ 0 < mY ∧ mY ≤ MY ∧ 0 < mG ∧ mG ≤ MG ∧ 0 < c₁ ∧ c₁ ≤ C₁ ∧
      (∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
        (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)) ∧
      (∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
        -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY) ∧
      (∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
        -MG ≤ g x y ∧ g x y ≤ -mG) ∧
      (∀ x ∈ Icc (xA - δ₀) xm, c₁ * (xm - x) ≤ -deriv φ x ∧ -deriv φ x ≤ C₁ * (xm - x)) := by
  set K := singularCycleClosure φ xA xm xM xC
  set K₃ := Metric.cthickening (3 * δW) K
  have hK₃_cpt : IsCompact K₃ :=
    (IsRelaxationOscillatorOn.isCompact_singularCycleClosure h).cthickening
  have hK₃_sub : K₃ ⊆ I ×ˢ J := (Metric.cthickening_mono (by linarith) K).trans hK_sub
  obtain ⟨L_φ, hL_φ_pos, hL_φ⟩ := exists_pos_bound_on_compact isCompact_Icc
    (h.continuousOn_deriv_phi.mono hI_pad)
  have hphi_lip : ∀ {a b : ℝ}, a ∈ Icc (xA - 4 * δW) (xC + 4 * δW) →
      b ∈ Icc (xA - 4 * δW) (xC + 4 * δW) → |φ a - φ b| ≤ L_φ * |a - b| :=
    fun ha hb ↦ lipschitz_on_Icc_of_deriv_le (h.continuousOn_phi.mono hI_pad)
      (fun t ht ↦ (h.differentiableAt_phi (hI_pad ht)).hasDerivAt) hL_φ ha hb
  have hsub_l : Icc xA xm ⊆ I := fun t ht ↦ h.mem_I_of_Icc_left ht.1 ht.2
  have hl_ne : (Icc xA xm).Nonempty := ⟨xA, left_mem_Icc.mpr h.xA_lt_xm.le⟩
  obtain ⟨my0, _, hmy0_pos, _, hmy0⟩ := exists_pos_bounds_on_compact isCompact_Icc hl_ne
    (h.continuousOn_partialY_f.mono hsub_l).neg
    (fun x hx ↦ neg_pos.mpr (h.partialY_neg_on_manifold (hsub_l hx)))
  obtain ⟨mg0, _, hmg0_pos, _, hmg0⟩ := exists_pos_bounds_on_compact isCompact_Icc hl_ne
    ((h.smooth_g.continuousOn.comp (continuousOn_id.prodMk h.continuousOn_phi)
      fun x hx ↦ ⟨hx, h.phi_mem_J x hx⟩).mono hsub_l).neg
    (fun x hx ↦ neg_pos.mpr (h.g_neg_le_xm (hsub_l hx) hx.2))
  have hcont_fy_K₃ := (continuousOn_partialY_f_rect h).mono hK₃_sub
  have hcont_g_K₃ := h.smooth_g.continuousOn.mono hK₃_sub
  obtain ⟨My_raw, _, hMy_raw⟩ := exists_pos_bound_on_compact hK₃_cpt hcont_fy_K₃
  obtain ⟨Mg_raw, _, hMg_raw⟩ := exists_pos_bound_on_compact hK₃_cpt hcont_g_K₃
  obtain ⟨η_y, hη_y_pos, hη_y⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₃_cpt.uniformContinuousOn_of_continuous hcont_fy_K₃) (my0 / 2) (half_pos hmy0_pos)
  obtain ⟨η_g, hη_g_pos, hη_g⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₃_cpt.uniformContinuousOn_of_continuous hcont_g_K₃) (mg0 / 2) (half_pos hmg0_pos)
  set δ₀ : ℝ := min (δW / 2) (min (min η_y η_g / (2 * (L_φ + 1))) (δW / (L_φ + 1)))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt : δ₀ < δW := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδW_pos)
  have hδ₀_lip_δW : (L_φ + 1) * δ₀ ≤ δW :=
    (le_div_iff₀' (by positivity : (0 : ℝ) < L_φ + 1)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  have hδ₀_lip_η : (L_φ + 1) * δ₀ < min η_y η_g := by
    have h2 : 2 * (L_φ + 1) * δ₀ ≤ min η_y η_g :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (L_φ + 1))).mp
        ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith [lt_min hη_y_pos hη_g_pos]
  have hleft_proj : ∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      ∃ x' ∈ Icc xA xm, (x', φ x') ∈ K ∧ dist (x, y) (x', φ x') ≤ (L_φ + 1) * δ₀ := by
    intro x hx y hy
    set x' := max xA (min x xm)
    have hx'_Icc : x' ∈ Icc xA xm := ⟨le_max_left _ _, max_le h.xA_lt_xm.le (min_le_right _ _)⟩
    have hxx' : |x - x'| ≤ δ₀ := dist_proj_Icc_le h.xA_lt_xm.le hδ₀_pos.le hx
    have hφ_diff : |φ x - φ x'| ≤ L_φ * δ₀ :=
      (hphi_lip ⟨by linarith [hx.1], by linarith [hx.2, h.xm_lt_xM, h.xM_lt_xC]⟩
        ⟨by linarith [hx'_Icc.1], by linarith [hx'_Icc.2, h.xm_lt_xM, h.xM_lt_xC]⟩).trans
        (mul_le_mul_of_nonneg_left hxx' hL_φ_pos.le)
    have htri : |y - φ x'| ≤ |y - φ x| + |φ x - φ x'| := by
      simpa [sub_add_sub_cancel] using abs_add_le (y - φ x) (φ x - φ x')
    refine ⟨x', hx'_Icc, Or.inl (Or.inl (Or.inl ⟨hx'_Icc, rfl⟩)), ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le (by nlinarith) (by nlinarith)
  have hleft_box_K : ∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      (x, y) ∈ Metric.cthickening (2 * δW) K := fun x hx y hy ↦ by
    obtain ⟨x', _, hx'_K, hdist⟩ := hleft_proj x hx y hy
    exact Metric.mem_cthickening_of_dist_le (x, y) (x', φ x') (2 * δW) K hx'_K
      (hdist.trans (by linarith))
  set q : ℝ → ℝ := fun x ↦ if x = xm then deriv (deriv φ) xm else -deriv φ x / (xm - x)
  have hsub_l0 : Icc (xA - δ₀) xm ⊆ I := fun t ht ↦
    hI_pad ⟨by linarith [ht.1], by linarith [ht.2, h.xm_lt_xM, h.xM_lt_xC]⟩
  have hq_cont : ContinuousOn q (Icc (xA - δ₀) xm) := fun x hx ↦ by
    by_cases hxm : x = xm
    · subst hxm
      have hslope := Metric.tendsto_nhdsWithin_nhds.mp
        (hasDerivAt_iff_tendsto_slope.mp (h.differentiableAt_deriv_phi h.xm_mem).hasDerivAt)
      rw [ContinuousWithinAt, show q x = deriv (deriv φ) x by simp [q],
        Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; obtain ⟨r, hr_pos, hr⟩ := hslope ε hε
      refine ⟨r, hr_pos, fun t _ hdist ↦ ?_⟩
      by_cases ht : t = x
      · subst ht; simp [q, hε]
      · have hq_eq : q t = slope (deriv φ) x t := by
          simp only [q, ht, ↓reduceIte, slope_def_field, h.deriv_phi_xm, sub_zero]
          field_simp [sub_ne_zero.mpr ht, sub_ne_zero.mpr (Ne.symm ht)]; ring
        rw [hq_eq]; exact hr ht hdist
    · have hc : ContinuousAt (fun t ↦ -deriv φ t / (xm - t)) x :=
        ((h.continuousOn_deriv_phi.continuousAt (h.open_I.mem_nhds (hsub_l0 hx))).neg).div
          (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr (Ne.symm hxm))
      exact (hc.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds hxm) fun t ht ↦ by
        dsimp only [q]; exact (ite_eq_right_iff.mpr fun h' ↦ absurd h' ht).symm)).continuousWithinAt
  obtain ⟨c₁, C₁, hc₁, hC₁, hq_bds⟩ := exists_pos_bounds_on_compact isCompact_Icc
    ⟨xm, ⟨by linarith [h.xA_lt_xm], le_rfl⟩⟩ hq_cont fun x hx ↦ by
      by_cases hxm : x = xm
      · simp only [q, hxm, ↓reduceIte]; exact h.min_nondegen
      · simp only [q, hxm, ↓reduceIte]
        exact div_pos (neg_pos.mpr (h.deriv_neg_left (hsub_l0 hx) (lt_of_le_of_ne hx.2 hxm)))
          (sub_pos.mpr (lt_of_le_of_ne hx.2 hxm))
  have huc_neg : ∀ {F : ℝ × ℝ → ℝ} {m0 M0 η : ℝ}, (L_φ + 1) * δ₀ < η →
      (∀ x' ∈ Icc xA xm, m0 ≤ -F (x', φ x')) → (∀ p ∈ K₃, |F p| ≤ M0) →
      (∀ p ∈ K₃, ∀ q ∈ K₃, dist p q < η → dist (F p) (F q) < m0 / 2) →
      ∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
        -max M0 (m0 / 2) ≤ F (x, y) ∧ F (x, y) ≤ -(m0 / 2) := by
    intro F m0 M0 η hη_lt hm0 hM0 huc x hx y hy
    obtain ⟨x', hx'_Icc, hx'_K, hdist⟩ := hleft_proj x hx y hy
    have hxy_K₃ : (x, y) ∈ K₃ := Metric.cthickening_mono (by linarith) K (hleft_box_K x hx y hy)
    have hdiff := huc (x, y) hxy_K₃ (x', φ x') (Metric.self_subset_cthickening K hx'_K)
      (hdist.trans_lt hη_lt)
    rw [Real.dist_eq] at hdiff
    exact ⟨by linarith [(abs_le.mp (hM0 (x, y) hxy_K₃)).1, le_max_left M0 (m0 / 2)],
      by linarith [(abs_lt.mp hdiff).2, hm0 x' hx'_Icc]⟩
  refine ⟨δ₀, my0 / 2, max My_raw (my0 / 2), mg0 / 2, max Mg_raw (mg0 / 2), c₁, C₁,
    hδ₀_pos, hδ₀_lt, half_pos hmy0_pos, le_max_right _ _, half_pos hmg0_pos, le_max_right _ _,
    hc₁, hC₁, hleft_box_K,
    huc_neg (hδ₀_lip_η.trans_le (min_le_left _ _)) (fun x hx ↦ (hmy0 x hx).1) hMy_raw hη_y,
    huc_neg (hδ₀_lip_η.trans_le (min_le_right _ _)) (fun x hx ↦ (hmg0 x hx).1) hMg_raw hη_g,
    fun x hx ↦ ?_⟩
  by_cases hxm : x = xm
  · subst hxm; simp [h.deriv_phi_xm]
  · have hpos : 0 < xm - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hxm)
    have hb := hq_bds x hx; simp only [q, hxm, ↓reduceIte] at hb
    exact ⟨(le_div_iff₀ hpos).mp hb.1, (div_le_iff₀ hpos).mp hb.2⟩

private lemma exists_fold_and_land_bounds {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {δW : ℝ} (hδW_pos : 0 < δW)
    (hI_pad : Set.Icc (xA - 4 * δW) (xC + 4 * δW) ⊆ I) :
    ∃ δ₁ cφ Cφ δ₂ c₃ C₃ : ℝ,
      0 < δ₁ ∧ 0 < cφ ∧ cφ ≤ Cφ ∧ 0 < δ₂ ∧ 0 < c₃ ∧ c₃ ≤ C₃ ∧
      (∀ x ∈ Icc (xm - δ₁) (xm + δ₁),
        cφ * (x - xm) ^ 2 ≤ φ x - φ xm ∧ φ x - φ xm ≤ Cφ * (x - xm) ^ 2) ∧
      (∀ x ∈ Icc (xC - δ₂) (xC + δ₂), c₃ ≤ -deriv φ x ∧ -deriv φ x ≤ C₃) := by
  have hcont_d2 : ContinuousOn (deriv (deriv φ)) I :=
    (((contDiffOn_infty_iff_deriv_of_isOpen h.open_I).mp h.contDiffOn_deriv_phi).2).continuousOn
  have hd2_ca := hcont_d2.continuousAt (h.open_I.mem_nhds h.xm_mem)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and (p := fun t ↦ deriv (deriv φ) xm / 2 < deriv (deriv φ) t)
      (q := fun t ↦ deriv (deriv φ) t < 2 * deriv (deriv φ) xm)
      (hd2_ca (Ioi_mem_nhds (by linarith [h.min_nondegen])))
      (hd2_ca (Iio_mem_nhds (by linarith [h.min_nondegen]))))
  set δ₁ : ℝ := min δW (r₁ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδW_pos (half_pos hr₁_pos)
  have hd2_on : ∀ t ∈ Icc (xm - δ₁) (xm + δ₁),
      deriv (deriv φ) xm / 2 ≤ deriv (deriv φ) t ∧
      deriv (deriv φ) t ≤ 2 * deriv (deriv φ) xm := fun t ht ↦ by
    have hm := hr₁ (y := t) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_right δW (r₁ / 2)])
    exact ⟨hm.1.le, hm.2.le⟩
  have hsub_δ₁ : Icc (xm - δ₁) (xm + δ₁) ⊆ I := fun t ht ↦
    hI_pad ⟨by linarith [ht.1, h.xA_lt_xm, min_le_left δW (r₁ / 2)],
      by linarith [ht.2, h.xm_lt_xM, h.xM_lt_xC, min_le_left δW (r₁ / 2)]⟩
  have hsq_d : ∀ (k t : ℝ), HasDerivAt (fun s ↦ k * (s - xm) ^ 2) (2 * k * (t - xm)) t :=
    fun k t ↦ by convert (((hasDerivAt_id' t).sub_const xm).pow 2).const_mul k using 1; ring
  set cφ : ℝ := deriv (deriv φ) xm / 4; set Cφ : ℝ := deriv (deriv φ) xm
  have hlo := nonneg_of_deriv2_nonneg (ψ := fun x ↦ φ x - φ xm - cφ * (x - xm) ^ 2)
    (ψ' := fun t ↦ deriv φ t - 2 * cφ * (t - xm)) hδ₁_pos (by simp) (by simp [h.deriv_phi_xm])
    (fun t ht ↦ ((h.differentiableAt_phi (hsub_δ₁ ht)).hasDerivAt.sub_const _).fun_sub
      (hsq_d cφ t))
    (fun t ht ↦ by
      have hd := (h.differentiableAt_deriv_phi (hsub_δ₁ ht)).hasDerivAt.fun_sub
        (((hasDerivAt_id' t).sub_const xm).const_mul (2 * cφ))
      rwa [hd.deriv])
    (fun t ht ↦ by
      have hd := (h.differentiableAt_deriv_phi
        (hsub_δ₁ (Ioo_subset_Icc_self ht))).hasDerivAt.fun_sub
        (((hasDerivAt_id' t).sub_const xm).const_mul (2 * cφ))
      rw [hd.deriv]; dsimp only [cφ, Cφ]; linarith [(hd2_on t (Ioo_subset_Icc_self ht)).1])
  have hhi := nonneg_of_deriv2_nonneg (ψ := fun x ↦ Cφ * (x - xm) ^ 2 - (φ x - φ xm))
    (ψ' := fun t ↦ 2 * Cφ * (t - xm) - deriv φ t) hδ₁_pos (by simp) (by simp [h.deriv_phi_xm])
    (fun t ht ↦ (hsq_d Cφ t).fun_sub
      ((h.differentiableAt_phi (hsub_δ₁ ht)).hasDerivAt.sub_const _))
    (fun t ht ↦ by
      have hd := (((hasDerivAt_id' t).sub_const xm).const_mul (2 * Cφ)).fun_sub
        (h.differentiableAt_deriv_phi (hsub_δ₁ ht)).hasDerivAt
      rwa [hd.deriv])
    (fun t ht ↦ by
      have hd := (((hasDerivAt_id' t).sub_const xm).const_mul (2 * Cφ)).fun_sub
        (h.differentiableAt_deriv_phi (hsub_δ₁ (Ioo_subset_Icc_self ht))).hasDerivAt
      rw [hd.deriv]; linarith [(hd2_on t (Ioo_subset_Icc_self ht)).2])
  have hd_xC_pos : 0 < -deriv φ xC := neg_pos.mpr (h.deriv_neg_right h.xC_mem h.xM_lt_xC)
  have hd_ca : ContinuousAt (fun t ↦ -deriv φ t) xC :=
    (h.continuousOn_deriv_phi.continuousAt (h.open_I.mem_nhds h.xC_mem)).neg
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and (p := fun t ↦ -deriv φ xC / 2 < -deriv φ t)
      (q := fun t ↦ -deriv φ t < 2 * (-deriv φ xC))
      (hd_ca (Ioi_mem_nhds (by linarith))) (hd_ca (Iio_mem_nhds (by linarith))))
  refine ⟨δ₁, cφ, Cφ, min δW (r₂ / 2), -deriv φ xC / 2, 2 * (-deriv φ xC), hδ₁_pos,
    by dsimp [cφ]; linarith [h.min_nondegen], by dsimp [cφ, Cφ]; linarith [h.min_nondegen],
    lt_min hδW_pos (half_pos hr₂_pos), by positivity, by linarith,
    fun x hx ↦ ⟨by linarith [hlo x hx], by linarith [hhi x hx]⟩, fun x hx ↦ ?_⟩
  have hm := hr₂ (y := x) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, min_le_right δW (r₂ / 2)])
  exact ⟨hm.1.le, hm.2.le⟩

private lemma exists_bottom_jump_bounds {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {δW δ₁ δ₂ : ℝ} (hδW_pos : 0 < δW) (hδ₁_pos : 0 < δ₁) (hδ₂_pos : 0 < δ₂)
    (hδ₁_lt : δ₁ < (xM - xm) / 4) (hδ₂_lt : δ₂ < (xC - xM) / 4) (hδ₁_le_W : δ₁ ≤ δW)
    (hK_sub : Metric.cthickening (4 * δW) (singularCycleClosure φ xA xm xM xC) ⊆ I ×ˢ J)
    (hJ_sub : Icc (φ xm) (φ xM) ⊆ J) :
    ∃ δJump cJump : ℝ, 0 < δJump ∧ δJump ≤ min δ₁ δ₂ ∧ 0 < cJump ∧
      (∀ x ∈ Icc (xm + δ₁) (xC - δ₂), ∀ y, |y - φ xm| ≤ δJump →
        (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)) ∧
      (∀ x ∈ Icc (xm + δ₁) (xC - δ₂), ∀ y, |y - φ xm| ≤ δJump → cJump ≤ f x y) := by
  set K := singularCycleClosure φ xA xm xM xC; set K₃ := Metric.cthickening (3 * δW) K
  have hK₃_cpt : IsCompact K₃ :=
    (IsRelaxationOscillatorOn.isCompact_singularCycleClosure h).cthickening
  have hK₃_sub : K₃ ⊆ I ×ˢ J := (Metric.cthickening_mono (by linarith) K).trans hK_sub
  have hsub_I : Icc (xm + δ₁) (xC - δ₂) ⊆ I := fun x hx ↦
    h.Icc_sub_I ⟨by linarith [h.xA_lt_xm, hx.1], by linarith [hx.2]⟩
  have hphi_le_xM : ∀ x ∈ Ioo xm xC, φ x ≤ φ xM := fun x hx ↦ by
    rcases le_or_gt x xM with hle | hgt
    · exact hle.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦
        ((IsRelaxationOscillatorOn.phi_lt_phi_xM_of_Ioo h) (h.xA_lt_xm.trans hx.1) hlt).le
    · have hsub_r : Icc xM xC ⊆ I := fun t ht ↦ h.mem_I_of_Icc_right ht.1 ht.2
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc xM xC) (h.continuousOn_phi.mono hsub_r)
        fun t ht ↦ by
          rw [interior_Icc] at ht; exact h.deriv_neg_right (hsub_r (Ioo_subset_Icc_self ht)) ht.1
      exact (hanti ⟨le_rfl, h.xM_lt_xC.le⟩ ⟨hgt.le, hx.2.le⟩ hgt).le
  obtain ⟨c0, _, hc0_pos, _, hc0⟩ := exists_pos_bounds_on_compact (ψ := fun x ↦ f x (φ xm))
    isCompact_Icc ⟨xm + δ₁, left_mem_Icc.mpr (by linarith [h.xm_lt_xM, h.xM_lt_xC])⟩
    (h.smooth_f.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hsub_I hx, h.phi_mem_J xm h.xm_mem⟩)
    fun x hx ↦ (IsRelaxationOscillatorOn.f_gt_zero_of_lt_on_Icc h) (hsub_I hx)
      ((IsRelaxationOscillatorOn.phi_xm_lt_of_Ioo h) (by linarith [hx.1]) (by linarith [hx.2]))
      ((Icc_subset_Icc_right (hphi_le_xM x ⟨by linarith [hx.1], by linarith [hx.2]⟩)).trans hJ_sub)
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₃_cpt.uniformContinuousOn_of_continuous (h.smooth_f.continuousOn.mono hK₃_sub))
    (c0 / 2) (half_pos hc0_pos)
  set δJump : ℝ := min (min δ₁ δ₂) (η / 2)
  have hbox_K : ∀ x ∈ Icc (xm + δ₁) (xC - δ₂), ∀ y, |y - φ xm| ≤ δJump →
      (x, y) ∈ Metric.cthickening (2 * δW) K := fun x hx y hy ↦ by
    refine Metric.mem_cthickening_of_dist_le (x, y) (x, φ xm) (2 * δW) K
      (Or.inl (Or.inl (Or.inr ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩))) ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_le (by linarith) (hy.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
      (by linarith))))
  refine ⟨δJump, c0 / 2, lt_min (lt_min hδ₁_pos hδ₂_pos) (half_pos hη_pos), min_le_left _ _,
    half_pos hc0_pos, hbox_K, fun x hx y hy ↦ ?_⟩
  have hx_K : (x, φ xm) ∈ K :=
    Or.inl (Or.inl (Or.inr ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩))
  have hdist : dist (x, y) (x, φ xm) < η := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hη_pos (lt_of_le_of_lt hy
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)))
  have hdiff := hη (x, y) (Metric.cthickening_mono (by linarith) K (hbox_K x hx y hy))
    (x, φ xm) (Metric.self_subset_cthickening K hx_K) hdist
  rw [Real.dist_eq] at hdiff; linarith [(abs_lt.mp hdiff).1, (hc0 x hx).1]

private lemma land_phi_near_of_dphi {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {x₀' δ₂ c₃ C₃ : ℝ} (hδ₂ : 0 ≤ δ₂) (hc₃ : 0 < c₃) (hC₃ : c₃ ≤ C₃)
    (hsub : Icc (x₀' - δ₂) (x₀' + δ₂) ⊆ I)
    (hd : ∀ x ∈ Icc (x₀' - δ₂) (x₀' + δ₂), c₃ ≤ -deriv φ x ∧ -deriv φ x ≤ C₃) :
    ∀ x ∈ Icc (x₀' - δ₂) (x₀' + δ₂), |φ x - φ x₀'| ≤ C₃ * δ₂ := fun x hx ↦
  (lipschitz_on_Icc_of_deriv_le (h.continuousOn_phi.mono hsub)
    (fun t ht ↦ (h.differentiableAt_phi (hsub ht)).hasDerivAt)
    (fun t ht ↦ abs_le.mpr ⟨by linarith [(hd t ht).2], by linarith [(hd t ht).1]⟩)
    hx ⟨by linarith, by linarith⟩).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (lt_of_lt_of_le hc₃ hC₃).le)

private lemma exists_padding_and_global {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC x₀ : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    (hx₀ : x₀ ∈ Set.Ioo xA xm)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ I ×ˢ J)
    (hΓ_sub : singularCycleClosure φ xA xm xM xC ⊆ W) :
    ∃ δW MFx MGy MGAll LFx cFx : ℝ,
      0 < δW ∧ 0 < MFx ∧ 0 < MGy ∧ 0 < MGAll ∧ 0 < LFx ∧ 0 < cFx ∧
      Metric.cthickening (4 * δW) (singularCycleClosure φ xA xm xM xC) ⊆ W ∧
      Icc (xA - 4 * δW) (xC + 4 * δW) ⊆ I ∧ Icc (φ xm - 4 * δW) (φ xM + 4 * δW) ⊆ J ∧
      Icc (φ xm) (φ xM) ⊆ J ∧
      (∀ p ∈ Metric.cthickening (3 * δW) (singularCycleClosure φ xA xm xM xC),
        |partialX f p.1 p.2| ≤ MFx) ∧
      (∀ p ∈ Metric.cthickening (3 * δW) (singularCycleClosure φ xA xm xM xC),
        |partialY g p.1 p.2| ≤ MGy) ∧
      (∀ p ∈ Metric.cthickening (3 * δW) (singularCycleClosure φ xA xm xM xC),
        |g p.1 p.2| ≤ MGAll) ∧
      (∀ x y₁ y₂ : ℝ, (∀ v ∈ uIcc y₁ y₂,
        (x, v) ∈ Metric.cthickening (3 * δW) (singularCycleClosure φ xA xm xM xC)) →
        |partialX f x y₁ - partialX f x y₂| ≤ LFx * |y₁ - y₂|) ∧
      (∀ x ∈ Icc (x₀ + (xm - x₀) / 4) (xm - (xm - x₀) / 4), partialX f x (φ x) ≤ -2 * cFx) := by
  set K := singularCycleClosure φ xA xm xM xC
  obtain ⟨rW, hrW_pos, hrW⟩ := exists_cthickening_subset_open
    (IsRelaxationOscillatorOn.isCompact_singularCycleClosure h) hW_open hΓ_sub
  obtain ⟨rI, hrI_pos, hrI⟩ := exists_Icc_pad_subset_open
    (h.xA_lt_xm.trans (h.xm_lt_xM.trans h.xM_lt_xC)).le h.open_I h.Icc_sub_I
  have hJ_Icc : Icc (φ xm) (φ xM) ⊆ J := fun y hy ↦ by
    have hsub_l : Icc xA xm ⊆ I := fun t ht ↦ h.mem_I_of_Icc_left ht.1 ht.2
    rw [← h.anchor_left] at hy
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' h.xA_lt_xm.le (h.continuousOn_phi.mono hsub_l) hy
    exact h.phi_mem_J x (hsub_l hx)
  obtain ⟨rJ, hrJ_pos, hrJ⟩ :=
    exists_Icc_pad_subset_open (IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h).le h.open_J hJ_Icc
  set δW : ℝ := min (rW / 5) (min (rI / 5) (rJ / 5))
  have hδW_pos : 0 < δW := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδW_W : δW ≤ rW / 5 := min_le_left _ _
  have hδW_I : δW ≤ rI / 5 := (min_le_right _ _).trans (min_le_left _ _)
  have hδW_J : δW ≤ rJ / 5 := (min_le_right _ _).trans (min_le_right _ _)
  have hK_sub_W := (Metric.cthickening_mono (by linarith : 4 * δW ≤ rW) K).trans hrW
  set K₃ := Metric.cthickening (3 * δW) K
  have hK₃_cpt : IsCompact K₃ :=
    (IsRelaxationOscillatorOn.isCompact_singularCycleClosure h).cthickening
  have hK₃_sub : K₃ ⊆ I ×ˢ J :=
    ((Metric.cthickening_mono (by linarith) K).trans hK_sub_W).trans hW_sub
  obtain ⟨MFx, hM_fx, hK3_fx⟩ := exists_pos_bound_on_compact hK₃_cpt
    ((continuousOn_partialX_f_rect h).mono hK₃_sub)
  obtain ⟨MGy, hM_gy, hK3_gy⟩ := exists_pos_bound_on_compact hK₃_cpt
    ((continuousOn_partialY_g_rect h).mono hK₃_sub)
  obtain ⟨MGAll, hM_g_all, hK3_g⟩ := exists_pos_bound_on_compact hK₃_cpt
    (h.smooth_g.continuousOn.mono hK₃_sub)
  obtain ⟨LFx, hL_fx, hfx_lip⟩ := exists_lipschitz_partialX_on_compact h hK₃_cpt hK₃_sub
  have hcore_sub_I : Icc (x₀ + (xm - x₀) / 4) (xm - (xm - x₀) / 4) ⊆ I := fun x hx ↦
    h.mem_I_of_Icc_left (by linarith [hx₀.1, hx₀.2, hx.1]) (by linarith [hx₀.2, hx.2])
  obtain ⟨cfx0, _, hcfx0_pos, _, hcfx0⟩ := exists_pos_bounds_on_compact
    (ψ := fun x ↦ -partialX f x (φ x)) isCompact_Icc
    ⟨x₀ + (xm - x₀) / 4, left_mem_Icc.mpr (by linarith [hx₀.2])⟩
    (((continuousOn_partialX_f_rect h).comp (continuousOn_id.prodMk h.continuousOn_phi)
      fun x hx ↦ ⟨hx, h.phi_mem_J x hx⟩).mono hcore_sub_I).neg
    (fun x hx ↦ neg_pos.mpr (h.attracting_left x (hcore_sub_I hx) (by linarith [hx.2, hx₀.2])))
  exact ⟨δW, MFx, MGy, MGAll, LFx, cfx0 / 2, hδW_pos, hM_fx, hM_gy, hM_g_all, hL_fx,
    half_pos hcfx0_pos, hK_sub_W,
    fun x hx ↦ hrI ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun y hy ↦ hrJ ⟨by linarith [hy.1], by linarith [hy.2]⟩, hJ_Icc,
    hK3_fx, hK3_gy, hK3_g, hfx_lip, fun x hx ↦ by linarith [(hcfx0 x hx).1]⟩

private lemma exists_symm_jump_bounds {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC δW δ₁ δ₂ : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    (hδW : 0 < δW) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₁_W : δ₁ ≤ δW)
    (hδ₁_mid : δ₁ < (xM - xm) / 4) (hδ₂_r : δ₂ < (xC - xM) / 4) (hδ₂_l : δ₂ < (xm - xA) / 4)
    (hK_sub : Metric.cthickening (4 * δW) (singularCycleClosure φ xA xm xM xC) ⊆ I ×ˢ J)
    (hJ_Icc : Icc (φ xm) (φ xM) ⊆ J) :
    ∃ δJump cJump : ℝ, 0 < δJump ∧ δJump ≤ min δ₁ δ₂ ∧ 0 < cJump ∧
      (∀ x ∈ Icc (xm + δ₁) (xC - δ₂), ∀ y, |y - φ xm| ≤ δJump →
        (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)) ∧
      (∀ x ∈ Icc (xm + δ₁) (xC - δ₂), ∀ y, |y - φ xm| ≤ δJump → cJump ≤ f x y) ∧
      (∀ x ∈ Icc (xA + δ₂) (xM - δ₁), ∀ y, |y - φ xM| ≤ δJump →
        (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)) ∧
      (∀ x ∈ Icc (xA + δ₂) (xM - δ₁), ∀ y, |y - φ xM| ≤ δJump → f x y ≤ -cJump) := by
  have hK_ref : Metric.cthickening (4 * δW)
      (singularCycleClosure (fun x ↦ -φ (-x)) (-xC) (-xM) (-xm) (-xA)) ⊆
      (Neg.neg ⁻¹' I) ×ˢ (Neg.neg ⁻¹' J) := by
    rw [singularCycleClosure_reflect, cthickening_preimage_neg]
    exact fun p hp ↦ ⟨(hK_sub hp).1, (hK_sub hp).2⟩
  obtain ⟨δjb, cjb, hδjb, hδjb_le, hcjb, hjb_K, hjb_f⟩ :=
    exists_bottom_jump_bounds h hδW hδ₁ hδ₂ hδ₁_mid hδ₂_r hδ₁_W hK_sub hJ_Icc
  obtain ⟨δjt, cjt, hδjt, _, hcjt, hjt_K, hjt_f⟩ :=
    exists_bottom_jump_bounds (IsRelaxationOscillatorOn.reflect h) hδW hδ₁ hδ₂ (by linarith)
      (by linarith) hδ₁_W hK_ref
      (fun y hy ↦ by simp only [neg_neg] at hy; exact hJ_Icc ⟨by linarith [hy.2],
        by linarith [hy.1]⟩)
  refine ⟨min δjb δjt, min cjb cjt, lt_min hδjb hδjt, (min_le_left _ _).trans hδjb_le,
    lt_min hcjb hcjt,
    fun x hx y hy ↦ hjb_K x hx y (hy.trans (min_le_left _ _)),
    fun x hx y hy ↦ (min_le_left _ _).trans (hjb_f x hx y (hy.trans (min_le_left _ _))),
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hb := hjt_K (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
      (by rw [neg_neg, neg_sub_neg, abs_sub_comm]; exact hy.trans (min_le_right _ _))
    rw [singularCycleClosure_reflect, cthickening_preimage_neg] at hb
    simpa only [mem_preimage, Prod.neg_mk, neg_neg] using hb
  · have hb := hjt_f (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
      (by rw [neg_neg, neg_sub_neg, abs_sub_comm]; exact hy.trans (min_le_right _ _))
    simp only [neg_neg] at hb; linarith [min_le_right cjb cjt]

/-- Every domain-localized relaxation oscillator `h` admits a uniform compact geometric bounds
bundle `RelaxationBounds h W` inside any open neighborhood `W ⊆ I ×ˢ J` of the singular cycle
closure. -/
theorem exists_relaxationBounds {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ I ×ˢ J)
    (hΓ_sub : singularCycleClosure φ xA xm xM xC ⊆ W) :
    Nonempty (RelaxationBounds h W) := by
  set K := singularCycleClosure φ xA xm xM xC
  obtain ⟨x₀, hx₀, hφx₀⟩ := (IsRelaxationOscillatorOn.exists_mid_point h)
  obtain ⟨δW, MFx, MGy, MGAll, LFx, cFx, hδW_pos, hM_fx, hM_gy, hM_g_all, hL_fx, hc_fx,
      hK_sub_W, hI_pad, hJ_pad, hJ_Icc, hK3_fx, hK3_gy, hK3_g, hfx_lip, hcore_on⟩ :=
    exists_padding_and_global h hx₀ hW_open hW_sub hΓ_sub
  have hK_sub_IJ : Metric.cthickening (4 * δW) K ⊆ I ×ˢ J := hK_sub_W.trans hW_sub
  have hK_ref : Metric.cthickening (4 * δW)
      (singularCycleClosure (fun x ↦ -φ (-x)) (-xC) (-xM) (-xm) (-xA)) ⊆
      (Neg.neg ⁻¹' I) ×ˢ (Neg.neg ⁻¹' J) := by
    rw [singularCycleClosure_reflect, cthickening_preimage_neg]
    exact fun p hp ↦ ⟨(hK_sub_IJ hp).1, (hK_sub_IJ hp).2⟩
  have hI_ref : Icc (-xC - 4 * δW) (-xA + 4 * δW) ⊆ Neg.neg ⁻¹' I := fun x hx ↦
    hI_pad ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨δ₀L, myL, MyL, mgL, MgL, c₁L, C₁L, hδ₀L, _, hmyL, hMyL, hmgL, hMgL, hc₁L, hC₁L,
      hboxL, hfyL, hgL, hdphiL⟩ := exists_left_branch_bounds h hδW_pos hK_sub_IJ hI_pad
  obtain ⟨δ₀R, myR, MyR, mgR, MgR, c₁R, C₁R, hδ₀R, _, hmyR, _, hmgR, _, hc₁R, _,
      hboxR, hfyR, hgR, hdphiR⟩ :=
        exists_left_branch_bounds (IsRelaxationOscillatorOn.reflect h) hδW_pos hK_ref hI_ref
  obtain ⟨δ₁L, cφL, CφL, δ₂L, c₃L, C₃L, hδ₁L, hcφL, hCφL, hδ₂L, hc₃L, hC₃L, hfoldL, hlandL⟩ :=
    exists_fold_and_land_bounds h hδW_pos hI_pad
  obtain ⟨δ₁R, cφR, CφR, δ₂R, c₃R, C₃R, hδ₁R, hcφR, _, hδ₂R, hc₃R, _, hfoldR, hlandR⟩ :=
    exists_fold_and_land_bounds (IsRelaxationOscillatorOn.reflect h) hδW_pos hI_ref
  set mY := min myL myR; set MY := max MyL MyR; set mG := min mgL mgR; set MG := max MgL MgR
  set c₁ := min c₁L c₁R; set C₁ := max C₁L C₁R; set cφ := min cφL cφR; set Cφ := max CφL CφR
  set c₃ := min c₃L c₃R; set C₃ := max C₃L C₃R
  have hc₃ : 0 < c₃ := lt_min hc₃L hc₃R
  have hC₃ : c₃ ≤ C₃ := (min_le_left _ _).trans (hC₃L.trans (le_max_left _ _))
  set δ₀_geom := min δW (min ((xm - x₀) / 4) (min ((x₀ - xA) / 4)
    (min ((xC - xM) / 4) ((xM - xm) / 4))))
  have hδ₀_geom : 0 < δ₀_geom := lt_min hδW_pos (lt_min (by linarith [hx₀.2])
    (lt_min (by linarith [hx₀.1]) (lt_min (by linarith [h.xM_lt_xC]) (by linarith [h.xm_lt_xM]))))
  set δ₀ := min (min δ₀L δ₀R) (min (δ₀_geom / 2) (cFx / LFx))
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ₀L hδ₀R)
    (lt_min (half_pos hδ₀_geom) (div_pos hc_fx hL_fx))
  have hδ₀_L : δ₀ ≤ δ₀L := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀_R : δ₀ ≤ δ₀R := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀_lt : δ₀ < δ₀_geom :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₀_geom)
  set δ₁ := min δ₀ (min δ₁L δ₁R)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (lt_min hδ₁L hδ₁R)
  have hδ₁_le : δ₁ ≤ δ₀ := min_le_left _ _
  have hδ₁_L : δ₁ ≤ δ₁L := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_R : δ₁ ≤ δ₁R := (min_le_right _ _).trans (min_le_right _ _)
  set δ₂ := min (min δ₂L δ₂R) (δ₀ / (2 * C₃ + 2))
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le hc₃ hC₃
  have hδ₂_pos : 0 < δ₂ := lt_min (lt_min hδ₂L hδ₂R) (by positivity)
  have hδ₂_scale : (2 * C₃ + 2) * δ₂ ≤ δ₀ :=
    (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * C₃ + 2)).mp (min_le_right _ _)
  have hδ₂_le : δ₂ ≤ δ₀ := by nlinarith
  have hδ₂_L : δ₂ ≤ δ₂L := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂_R : δ₂ ≤ δ₂R := (min_le_left _ _).trans (min_le_right _ _)
  have hleft_box_K : ∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      (x, y) ∈ Metric.cthickening (2 * δW) K := fun x hx y hy ↦
    hboxL x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y (hy.trans hδ₀_L)
  have hright_box_K : ∀ x ∈ Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      (x, y) ∈ Metric.cthickening (2 * δW) K := fun x hx y hy ↦ by
    have hb := hboxR (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
      (by rw [neg_neg, neg_sub_neg, abs_sub_comm]; exact hy.trans hδ₀_R)
    rw [singularCycleClosure_reflect, cthickening_preimage_neg] at hb
    simpa only [mem_preimage, Prod.neg_mk, neg_neg] using hb
  have hleft_fy : ∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY := fun x hx y hy ↦ by
    have hb := hfyL x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y (hy.trans hδ₀_L)
    exact ⟨by linarith [le_max_left MyL MyR], by linarith [min_le_left myL myR]⟩
  have hleft_g : ∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      -MG ≤ g x y ∧ g x y ≤ -mG := fun x hx y hy ↦ by
    have hb := hgL x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y (hy.trans hδ₀_L)
    exact ⟨by linarith [le_max_left MgL MgR], by linarith [min_le_left mgL mgR]⟩
  have hright_fy : ∀ x ∈ Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY := fun x hx y hy ↦ by
    have hb := hfyR (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
      (by rw [neg_neg, neg_sub_neg, abs_sub_comm]; exact hy.trans hδ₀_R)
    rw [partialY_reflect, neg_neg, neg_neg] at hb
    exact ⟨by linarith [le_max_right MyL MyR], by linarith [min_le_right myL myR]⟩
  have hright_g : ∀ x ∈ Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      mG ≤ g x y ∧ g x y ≤ MG := fun x hx y hy ↦ by
    have hb := hgR (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
      (by rw [neg_neg, neg_sub_neg, abs_sub_comm]; exact hy.trans hδ₀_R)
    simp only [neg_neg] at hb
    exact ⟨by linarith [min_le_right mgL mgR], by linarith [le_max_right MgL MgR]⟩
  have hland_C_dphi : ∀ x ∈ Icc (xC - δ₂) (xC + δ₂), c₃ ≤ -deriv φ x ∧ -deriv φ x ≤ C₃ :=
    fun x hx ↦ by
      have hb := hlandL x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨(min_le_left _ _).trans hb.1, hb.2.trans (le_max_left _ _)⟩
  have hland_A_dphi : ∀ x ∈ Icc (xA - δ₂) (xA + δ₂), c₃ ≤ -deriv φ x ∧ -deriv φ x ≤ C₃ :=
    fun x hx ↦ by
      have hb := hlandR (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [deriv_neg_comp_neg, neg_neg] at hb
      exact ⟨(min_le_right _ _).trans hb.1, hb.2.trans (le_max_right _ _)⟩
  have hδ₀_W : δ₀ ≤ δW := (hδ₀_lt.trans_le (min_le_left _ _)).le
  have hland_C_near := land_phi_near_of_dphi h hδ₂_pos.le hc₃ hC₃
    (fun x hx ↦ hI_pad ⟨by linarith [hx.1, h.xA_lt_xm, h.xm_lt_xM, h.xM_lt_xC], by linarith [hx.2]⟩)
    hland_C_dphi
  have hland_A_near := land_phi_near_of_dphi h hδ₂_pos.le hc₃ hC₃
    (fun x hx ↦ hI_pad ⟨by linarith [hx.1], by linarith [hx.2, h.xA_lt_xm, h.xm_lt_xM, h.xM_lt_xC]⟩)
    hland_A_dphi
  have hland_dist : ∀ {x₀' x y : ℝ}, |φ x - φ x₀'| ≤ C₃ * δ₂ →
      y ∈ Icc (φ x₀' - (C₃ + 2) * δ₂) (φ x₀' + (C₃ + 2) * δ₂) → |y - φ x| ≤ δ₀ :=
    fun {x₀' x y} hn hy ↦ by
      have htri : |y - φ x| ≤ |y - φ x₀'| + |φ x - φ x₀'| := by
        rw [abs_sub_comm (φ x)]
        simpa [sub_add_sub_cancel] using abs_add_le (y - φ x₀') (φ x₀' - φ x)
      have hyb : |y - φ x₀'| ≤ (C₃ + 2) * δ₂ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      linarith [hδ₂_scale]
  obtain ⟨δJump, cJump, hδ_jump, hδ_jump_le, hc_jump, hjb_K, hjb_f, hjt_K, hjt_f⟩ :=
    exists_symm_jump_bounds h hδW_pos hδ₁_pos hδ₂_pos (hδ₁_le.trans hδ₀_W)
      (by linarith [hδ₁_le, hδ₀_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))])
      (by linarith [hδ₂_le, hδ₀_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))])
      (by linarith [hδ₀_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)), hx₀.1])
      hK_sub_IJ hJ_Icc
  exact ⟨{
    x₀ := x₀, y₀ := (φ xm + φ xM) / 2, hx₀ := hx₀, hy₀ := rfl, hφx₀ := hφx₀
    δW := δW, hδW_pos := hδW_pos, hK_sub_W := hK_sub_W, hI_pad := hI_pad, hJ_pad := hJ_pad
    δ₀ := δ₀, δ₁ := δ₁, δ₂ := δ₂, hδ₀_pos := hδ₀_pos, hδ₁_pos := hδ₁_pos, hδ₂_pos := hδ₂_pos
    hδ₀_lt := hδ₀_lt, hδ₁_le := hδ₁_le, hδ₂_le := hδ₂_le
    mY := mY, MY := MY, mG := mG, MG := MG
    hm_y := lt_min hmyL hmyR, hMy := (min_le_left _ _).trans (hMyL.trans (le_max_left _ _))
    hm_g := lt_min hmgL hmgR, hMg := (min_le_left _ _).trans (hMgL.trans (le_max_left _ _))
    c₁ := c₁, C₁ := C₁, cφ := cφ, Cφ := Cφ, c₃ := c₃, C₃ := C₃
    hc₁ := lt_min hc₁L hc₁R, hC₁ := (min_le_left _ _).trans (hC₁L.trans (le_max_left _ _))
    hc_φ := lt_min hcφL hcφR, hC_φ := (min_le_left _ _).trans (hCφL.trans (le_max_left _ _))
    hc₃ := hc₃, hC₃ := hC₃, hδ₂_scale := hδ₂_scale
    hleft_box_K := hleft_box_K, hleft_fy := hleft_fy, hleft_g := hleft_g
    hleft_dphi := fun x hx ↦ by
      have hb := hdphiL x ⟨by linarith [hx.1], hx.2⟩
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hx.2)).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hx.2))⟩
    hfold_m_phi := fun x hx ↦ by
      have hb := hfoldL x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
    hland_C_box_K := fun x hx y hy ↦ hright_box_K x
      ⟨by linarith [hx.1, h.xM_lt_xC], by linarith [hx.2]⟩ y (hland_dist (hland_C_near x hx) hy)
    hland_C_fy := fun x hx y hy ↦ hright_fy x
      ⟨by linarith [hx.1, h.xM_lt_xC], by linarith [hx.2]⟩ y (hland_dist (hland_C_near x hx) hy)
    hland_C_g := fun x hx y hy ↦ hright_g x
      ⟨by linarith [hx.1, h.xM_lt_xC], by linarith [hx.2]⟩ y (hland_dist (hland_C_near x hx) hy)
    hland_C_dphi := hland_C_dphi, hland_C_phi_near := hland_C_near
    δJump := δJump, cJump := cJump, hδ_jump_pos := hδ_jump, hδ_jump_le := hδ_jump_le
    hc_jump := hc_jump, hjump_b_K := hjb_K, hjump_b_f := hjb_f
    hright_box_K := hright_box_K, hright_fy := hright_fy, hright_g := hright_g
    hright_dphi := fun x hx ↦ by
      have hb := hdphiR (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [deriv_neg_comp_neg, neg_neg, show -xM - -x = x - xM by ring] at hb
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hx.1)).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hx.1))⟩
    hfold_M_phi := fun x hx ↦ by
      have hb := hfoldR (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [neg_neg] at hb
      rw [show (-x - -xM) ^ 2 = (xM - x) ^ 2 by ring, show -φ x - -φ xM = φ xM - φ x by ring] at hb
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
    hland_A_box_K := fun x hx y hy ↦ hleft_box_K x
      ⟨by linarith [hx.1], by linarith [hx.2, h.xA_lt_xm]⟩ y (hland_dist (hland_A_near x hx) hy)
    hland_A_fy := fun x hx y hy ↦ hleft_fy x
      ⟨by linarith [hx.1], by linarith [hx.2, h.xA_lt_xm]⟩ y (hland_dist (hland_A_near x hx) hy)
    hland_A_g := fun x hx y hy ↦ hleft_g x
      ⟨by linarith [hx.1], by linarith [hx.2, h.xA_lt_xm]⟩ y (hland_dist (hland_A_near x hx) hy)
    hland_A_dphi := hland_A_dphi, hland_A_phi_near := hland_A_near
    hjump_t_K := hjt_K, hjump_t_f := hjt_f
    MFx := MFx, MGy := MGy, MGAll := MGAll, LFx := LFx, cFx := cFx
    hM_fx := hM_fx, hM_gy := hM_gy, hM_g_all := hM_g_all, hL_fx := hL_fx, hc_fx := hc_fx
    hK3_fx := hK3_fx, hK3_gy := hK3_gy, hK3_g := hK3_g
    hleft_fx_lip := fun x hx y hy ↦ by
      have hlip := hfx_lip x y (φ x) fun v hv ↦ Metric.cthickening_mono (by linarith) K
        (hleft_box_K x ⟨hx.1, by linarith [hx.2]⟩ v (abs_sub_le_of_mem_uIcc hy hv))
      have hxI : x ∈ I := hI_pad ⟨by linarith [hx.1], by linarith [hx.2, h.xm_lt_xM, h.xM_lt_xC]⟩
      have hfx_le := hx.2.eq_or_lt.elim
        (fun e ↦ e ▸ (IsRelaxationOscillatorOn.partialX_xm_eq_zero h).le)
        fun hlt ↦ (h.attracting_left x hxI hlt).le
      linarith [(abs_le.mp hlip).2]
    hright_fx_lip := fun x hx y hy ↦ by
      have hlip := hfx_lip x y (φ x) fun v hv ↦ Metric.cthickening_mono (by linarith) K
        (hright_box_K x ⟨by linarith [hx.1], hx.2⟩ v (abs_sub_le_of_mem_uIcc hy hv))
      have hxI : x ∈ I := hI_pad ⟨by linarith [hx.1, h.xA_lt_xm, h.xm_lt_xM], by linarith [hx.2]⟩
      have hfx_le := hx.1.eq_or_lt.elim
        (fun e ↦ e ▸ (IsRelaxationOscillatorOn.partialX_xM_eq_zero h).le)
        fun hlt ↦ (h.attracting_right x hxI hlt).le
      linarith [(abs_le.mp hlip).2]
    hcore_fx := fun x hx y hy ↦ by
      have hlip := hfx_lip x y (φ x) fun v hv ↦ Metric.cthickening_mono (by linarith) K
        (hleft_box_K x ⟨by linarith [hx.1, hx₀.1, hx₀.2, hδ₀_pos],
          by linarith [hx.2, hx₀.2, hδ₀_pos]⟩ v (abs_sub_le_of_mem_uIcc hy hv))
      have h2 : LFx * |y - φ x| ≤ cFx :=
        (mul_le_mul_of_nonneg_left (hy.trans ((min_le_right _ _).trans (min_le_right _ _)))
          hL_fx.le).trans (by rw [mul_div_cancel₀ _ hL_fx.ne'])
      linarith [(abs_le.mp hlip).2, hcore_on x hx] }⟩

/-! ### Vertical Mean-Value Corollaries on `RelaxationBounds` -/

namespace RelaxationBounds

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}
  (B : RelaxationBounds h W)

private lemma f_vertical_mvt {x a b : ℝ} (hxI : x ∈ I) (hab : a ≤ b)
    (hseg : ∀ v ∈ Icc a b, v ∈ J ∧ -B.MY ≤ partialY f x v ∧ partialY f x v ≤ -B.mY) :
    -B.MY * (b - a) ≤ f x b - f x a ∧ f x b - f x a ≤ -B.mY * (b - a) := by
  have hderiv : ∀ v ∈ Ioo a b, HasDerivAt (fun t ↦ f x t) (partialY f x v) v := fun v hv ↦ by
    simpa [Function.comp_def, smul_eq_mul] using
      (h.hasFDerivAt_f hxI (hseg v (Ioo_subset_Icc_self hv)).1).comp_hasDerivAt v
        ((hasDerivAt_const v x).prodMk (hasDerivAt_id' v))
  have hcont : ContinuousOn (fun t ↦ f x t) (Icc a b) :=
    h.smooth_f.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun v hv ↦ ⟨hxI, (hseg v hv).1⟩
  exact mvt_bounds_of_deriv_Icc hab hcont
    (fun v hv ↦ by have hd := hderiv v hv; rwa [hd.deriv])
    (fun v hv ↦ by rw [(hderiv v hv).deriv]; exact (hseg v (Ioo_subset_Icc_self hv)).2.1)
    (fun v hv ↦ by rw [(hderiv v hv).deriv]; exact (hseg v (Ioo_subset_Icc_self hv)).2.2)

private lemma f_below_of_box (hW_sub : W ⊆ I ×ˢ J) {x y : ℝ} (hxI : x ∈ I) (hy1 : y ≤ φ x)
    (hy2 : φ x - y ≤ B.δ₀)
    (hbox : ∀ v, |v - φ x| ≤ B.δ₀ →
      (x, v) ∈ Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC) ∧
      -B.MY ≤ partialY f x v ∧ partialY f x v ≤ -B.mY) :
    B.mY * (φ x - y) ≤ f x y ∧ f x y ≤ B.MY * (φ x - y) := by
  have hmvt := B.f_vertical_mvt hxI hy1 fun v hv ↦ by
    have hb := hbox v (by rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]; linarith [hv.1])
    exact ⟨(hW_sub (B.hK_sub_W (Metric.cthickening_mono (by linarith [B.hδW_pos]) _ hb.1))).2, hb.2⟩
  rw [h.f_phi_eq_zero hxI, zero_sub] at hmvt; exact ⟨by linarith [hmvt.2], by linarith [hmvt.1]⟩

private lemma f_above_of_box (hW_sub : W ⊆ I ×ˢ J) {x y : ℝ} (hxI : x ∈ I) (hy1 : φ x ≤ y)
    (hy2 : y - φ x ≤ B.δ₀)
    (hbox : ∀ v, |v - φ x| ≤ B.δ₀ →
      (x, v) ∈ Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC) ∧
      -B.MY ≤ partialY f x v ∧ partialY f x v ≤ -B.mY) :
    -B.MY * (y - φ x) ≤ f x y ∧ f x y ≤ -B.mY * (y - φ x) := by
  have hmvt := B.f_vertical_mvt hxI hy1 fun v hv ↦ by
    have hb := hbox v (by rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]; linarith [hv.2])
    exact ⟨(hW_sub (B.hK_sub_W (Metric.cthickening_mono (by linarith [B.hδW_pos]) _ hb.1))).2, hb.2⟩
  rwa [h.f_phi_eq_zero hxI, sub_zero] at hmvt

private lemma mem_I_left {x : ℝ} (hx : x ∈ Set.Icc (xA - B.δ₀) (xm + B.δ₀)) : x ∈ I :=
  B.hI_pad ⟨by linarith [hx.1, B.hδW_pos, B.hδ₀_lt.trans_le (min_le_left _ _)],
    by linarith [hx.2, B.hδW_pos, h.xm_lt_xM, h.xM_lt_xC, B.hδ₀_lt.trans_le (min_le_left _ _)]⟩

private lemma mem_I_right {x : ℝ} (hx : x ∈ Set.Icc (xM - B.δ₀) (xC + B.δ₀)) : x ∈ I :=
  B.hI_pad ⟨by linarith [hx.1, B.hδW_pos, h.xA_lt_xm, h.xm_lt_xM,
      B.hδ₀_lt.trans_le (min_le_left _ _)],
    by linarith [hx.2, B.hδW_pos, B.hδ₀_lt.trans_le (min_le_left _ _)]⟩

/-- Below the left branch (`0 ≤ φ x - y ≤ δ₀`), `mY (φ x - y) ≤ f x y ≤ MY (φ x - y)`. -/
lemma f_ge_of_left_below (hW_sub : W ⊆ I ×ˢ J) {x y : ℝ}
    (hx : x ∈ Set.Icc (xA - B.δ₀) (xm + B.δ₀)) (hy1 : y ≤ φ x) (hy2 : φ x - y ≤ B.δ₀) :
    B.mY * (φ x - y) ≤ f x y ∧ f x y ≤ B.MY * (φ x - y) :=
  B.f_below_of_box hW_sub (B.mem_I_left hx) hy1 hy2
    fun v hv ↦ ⟨B.hleft_box_K x hx v hv, B.hleft_fy x hx v hv⟩

/-- Above the left branch (`0 ≤ y - φ x ≤ δ₀`), `-MY (y - φ x) ≤ f x y ≤ -mY (y - φ x)`. -/
lemma f_le_of_left_above (hW_sub : W ⊆ I ×ˢ J) {x y : ℝ}
    (hx : x ∈ Set.Icc (xA - B.δ₀) (xm + B.δ₀)) (hy1 : φ x ≤ y) (hy2 : y - φ x ≤ B.δ₀) :
    -B.MY * (y - φ x) ≤ f x y ∧ f x y ≤ -B.mY * (y - φ x) :=
  B.f_above_of_box hW_sub (B.mem_I_left hx) hy1 hy2
    fun v hv ↦ ⟨B.hleft_box_K x hx v hv, B.hleft_fy x hx v hv⟩

/-- Above the right branch (`0 ≤ y - φ x ≤ δ₀`), `-MY (y - φ x) ≤ f x y ≤ -mY (y - φ x)`. -/
lemma f_le_of_right_above (hW_sub : W ⊆ I ×ˢ J) {x y : ℝ}
    (hx : x ∈ Set.Icc (xM - B.δ₀) (xC + B.δ₀)) (hy1 : φ x ≤ y) (hy2 : y - φ x ≤ B.δ₀) :
    -B.MY * (y - φ x) ≤ f x y ∧ f x y ≤ -B.mY * (y - φ x) :=
  B.f_above_of_box hW_sub (B.mem_I_right hx) hy1 hy2
    fun v hv ↦ ⟨B.hright_box_K x hx v hv, B.hright_fy x hx v hv⟩

/-- Below the right branch (`0 ≤ φ x - y ≤ δ₀`), `mY (φ x - y) ≤ f x y ≤ MY (φ x - y)`. -/
lemma f_ge_of_right_below (hW_sub : W ⊆ I ×ˢ J) {x y : ℝ}
    (hx : x ∈ Set.Icc (xM - B.δ₀) (xC + B.δ₀)) (hy1 : y ≤ φ x) (hy2 : φ x - y ≤ B.δ₀) :
    B.mY * (φ x - y) ≤ f x y ∧ f x y ≤ B.MY * (φ x - y) :=
  B.f_below_of_box hW_sub (B.mem_I_right hx) hy1 hy2
    fun v hv ↦ ⟨B.hright_box_K x hx v hv, B.hright_fy x hx v hv⟩

/-- Below the manifold in the landing box near `xC`, `mY (φ x - y) ≤ f x y ≤ MY (φ x - y)`. -/
lemma f_ge_of_land_C_below (hW_sub : W ⊆ I ×ˢ J) {x y : ℝ}
    (hx : x ∈ Set.Icc (xC - B.δ₂) (xC + B.δ₂))
    (hy : y ∈ Set.Icc (φ xC - (B.C₃ + 2) * B.δ₂) (φ xC + (B.C₃ + 2) * B.δ₂))
    (hyle : y ≤ φ x) :
    B.mY * (φ x - y) ≤ f x y ∧ f x y ≤ B.MY * (φ x - y) :=
  B.f_ge_of_right_below hW_sub
    ⟨by linarith [hx.1, h.xM_lt_xC, B.hδ₂_le], by linarith [hx.2, B.hδ₂_le]⟩ hyle
    (by linarith [(abs_le.mp (B.hland_C_phi_near x hx)).2, hy.1, B.hδ₂_scale])

/-- Above the manifold in the landing box near `xA`, `-MY (y - φ x) ≤ f x y ≤ -mY (y - φ x)`. -/
lemma f_le_of_land_A_above (hW_sub : W ⊆ I ×ˢ J) {x y : ℝ}
    (hx : x ∈ Set.Icc (xA - B.δ₂) (xA + B.δ₂))
    (hy : y ∈ Set.Icc (φ xA - (B.C₃ + 2) * B.δ₂) (φ xA + (B.C₃ + 2) * B.δ₂))
    (hyle : φ x ≤ y) :
    -B.MY * (y - φ x) ≤ f x y ∧ f x y ≤ -B.mY * (y - φ x) :=
  B.f_le_of_left_above hW_sub
    ⟨by linarith [hx.1, B.hδ₂_le], by linarith [hx.2, h.xA_lt_xm, B.hδ₂_le]⟩ hyle
    (by linarith [(abs_le.mp (B.hland_A_phi_near x hx)).1, hy.2, B.hδ₂_scale])

end RelaxationBounds

end BoundsBundle

end PaperLib.ODE
