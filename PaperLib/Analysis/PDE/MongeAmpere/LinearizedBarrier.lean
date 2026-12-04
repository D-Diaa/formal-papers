/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import PaperLib.Analysis.PDE.MongeAmpere.AleksandrovDirichlet
import PaperLib.Analysis.PDE.MongeAmpere.DiscreteMongeAmpere
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.ContactSet

/-!
# Exact Aleksandrov Barrier Comparison for Linearized Monge–Ampère Supersolutions

This module establishes the measure-to-pointwise lower barrier theorem for classical driftless
linearized Monge–Ampère supersolutions on a strictly interior section `S₁ ⊂⊂ Ω` of a convex
`C²` potential `u` with `lam ≤ det D²u ≤ Lam`.

Given `v ∈ C(closure S₁) ∩ C²(S₁)` with `v ≥ 0` on `frontier S₁`, `L_{u, 0} v ≤ 0` on `S₁`, and
`v ≥ 1` on an open subset `V ⊆ S₁`, we compare `v + u - 1` directly against the exact Aleksandrov
barrier `h` from `exists_section_annulus_exact_barrier` satisfying `MA(h) = MA(u).restrict (S₁ \ V)`
and `h = 0` on `frontier S₁`. The comparison proof uses only `C²` regularity of `u` (no `C³`
regularity is needed): perturbing by `-η (u - 1) + ε ‖x - x₀‖²` yields a strictly smaller
Hessian determinant on the upper contact set than `det D²u`, contradicting the exact measure
identity `MA(h) = MA(u)` on the contact domain `G ⊆ S₁ \ V`. Combining the resulting inequality
`v ≥ (1 - u) + h` with the affine-invariant Aleksandrov depth bound for `h` gives
`(1 - u x) - C * (Lam * |S₁| * |S₁ \ V|)^(1/n) ≤ v x`.

## Main declarations

* `TauCeti.PDE.linearizedMongeAmpereDriftOp_self`: `L_{u, 0} u x = n * det D²u(x)`.
* `TauCeti.PDE.linearizedMongeAmpereDriftOp_paraboloid`:
  `L_{u, 0} (mongeAmpereParaboloid 2 x₀ 0 0) x = 2 * tr(cof D²u(x))`.
* `TauCeti.PDE.linearizedMongeAmpere_ge_exact_barrier`: exact comparison `h ≤ v + u - 1` against
  the annulus Aleksandrov barrier `h`.
* `TauCeti.PDE.linearizedMongeAmpere_small_complement_lower_bound`: universal quantitative lower
  bound `(1 - u x) - C * (Lam * |S₁| * |S₁ \ V|)^(1/n) ≤ v x`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereCofactor det_mongeAmpereHessian mongeAmpereCofactor
  mongeAmpereCofactor_apply mongeAmpereCofactor_mul_hessian mongeAmpereCofactor_posDef
  mongeAmpereDet mongeAmpereDet_apply mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_mongeAmpereParaboloid mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-- Applying `L_{u, 0}` to `u` itself gives `n * det D²u(x)` at every `C²` point. -/
theorem linearizedMongeAmpereDriftOp_self {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    linearizedMongeAmpereDriftOp u 0 u x = (n : ℝ) * mongeAmpereDet u x := by
  rw [linearizedMongeAmpereDriftOp_eq_trace_add_inner u 0 hu, Pi.zero_apply, inner_zero_left,
    add_zero, mongeAmpereCofactor_mul_hessian, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Applying `L_{u, 0}` to `mongeAmpereParaboloid 2 x₀ 0 0` (`x ↦ ‖x - x₀‖²`) yields
`2 * tr(cof D²u(x))`. -/
theorem linearizedMongeAmpereDriftOp_paraboloid {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    linearizedMongeAmpereDriftOp u 0 (TauCeti.mongeAmpereParaboloid 2 x₀ 0 0) x =
      2 * Matrix.trace (mongeAmpereCofactor u x) := by
  have hcd : ContDiffAt ℝ 2 (TauCeti.mongeAmpereParaboloid 2 x₀ 0 0) x :=
    (TauCeti.contDiff_mongeAmpereParaboloid 2 x₀ 0 0).contDiffAt.of_le le_top
  rw [linearizedMongeAmpereDriftOp_eq_trace_add_inner u 0 hcd, Pi.zero_apply, inner_zero_left,
    add_zero, mongeAmpereHessian_mongeAmpereParaboloid, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]

/-- Continuity of the trace of `mongeAmpereCofactor u` on an open set where `u` is `C²`. -/
private lemma continuousOn_trace_mongeAmpereCofactor {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c2 : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (fun x ↦ Matrix.trace (mongeAmpereCofactor u x)) Ω := by
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu_c2.fderiv_of_isOpen hΩo (by norm_num)
    exact (h1.fderiv_of_isOpen (m := 0) hΩo le_rfl).continuousOn
  have hH_entry : ∀ i j : Fin n, ContinuousOn (fun x ↦ mongeAmpereHessian u x i j) Ω := by
    intro i j
    have h_ev1 : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)) Ω :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.comp_continuousOn h2
    have h_ev2 := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j 1)).continuous.comp_continuousOn h_ev1
    have heq : (fun x ↦ mongeAmpereHessian u x i j) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘
          fun x ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) := by
      ext x; simp [mongeAmpereHessian_apply]
    rwa [heq]
  have hcof_entry : ∀ i j : Fin n, ContinuousOn (fun x ↦ mongeAmpereCofactor u x i j) Ω := by
    intro i j
    have hsub : ContinuousOn (fun x ↦ (mongeAmpereHessian u x).updateRow j (Pi.single i 1)) Ω := by
      refine continuousOn_pi.2 fun r ↦ continuousOn_pi.2 fun c ↦ ?_
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact continuousOn_const
      · simp only [Matrix.updateRow_ne hr]; exact hH_entry r c
    have heq : (fun x ↦ mongeAmpereCofactor u x i j) =
        fun x ↦ ((mongeAmpereHessian u x).updateRow j (Pi.single i 1)).det := by
      ext x; rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply]
    rw [heq]
    exact Continuous.comp_continuousOn continuous_id.matrix_det hsub
  rw [show (fun x ↦ Matrix.trace (mongeAmpereCofactor u x)) =
      fun x ↦ ∑ i : Fin n, mongeAmpereCofactor u x i i by ext x; rfl]
  have hsum : ∀ s : Finset (Fin n),
      ContinuousOn (fun x ↦ ∑ i ∈ s, mongeAmpereCofactor u x i i) Ω := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simpa using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) Ω)
    · intro a s ha hs
      exact ((hcof_entry a a).add hs).congr fun x _ ↦ by simp [Finset.sum_insert ha]
  exact hsum Finset.univ

/-- **Exact Aleksandrov barrier comparison for linearized Monge–Ampère supersolutions.**
Let `S₁ ⊂⊂ Ω` be a bounded open convex section of a `C²` convex function `u` with `det D²u ≥ lam`
on `Ω` and `u = 1` on `frontier S₁`. Let `h` be the exact Aleksandrov barrier on `closure S₁`
satisfying `u - 1 ≤ h ≤ 0`, `h = 0` on `frontier S₁`, and `MA(h) = MA(u).restrict (S₁ \ V)` for an
open `V ⊆ S₁`. If `v ∈ C(closure S₁) ∩ C²(S₁)` satisfies `v ≥ 0` on `frontier S₁`,
`L_{u, 0} v ≤ 0` on `S₁`, and `0 ≤ v + u - 1` on `V`, then `h ≤ v + u - 1` on `closure S₁`. -/
theorem linearizedMongeAmpere_ge_exact_barrier {n : ℕ} (hn : 1 ≤ n)
    {Ω S₁ V : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S₁)]
    (hΩo : IsOpen Ω)
    (hS₁o : IsOpen S₁) (hS₁c : Convex ℝ S₁) (hS₁b : Bornology.IsBounded S₁)
    (hS₁cl : closure S₁ ⊆ Ω) (hV_sub : V ⊆ S₁)
    {u v h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hu_fr : ∀ z ∈ frontier S₁, u z = 1)
    {lam : ℝ} (hlam : 0 < lam) (hdet_lo : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x)
    (hv_cont : ContinuousOn v (closure S₁)) (hv_c2 : ContDiffOn ℝ 2 v S₁)
    (hv_nonneg : ∀ z ∈ frontier S₁, 0 ≤ v z)
    (hv_super : ∀ x ∈ S₁, linearizedMongeAmpereDriftOp u 0 v x ≤ 0)
    (hv_V : ∀ x ∈ V, 0 ≤ v x + u x - 1)
    (hh_conv : ConvexOn ℝ (closure S₁) h) (hh_cont : ContinuousOn h (closure S₁))
    (hh_bnd : ∀ x ∈ closure S₁, u x - 1 ≤ h x ∧ h x ≤ 0)
    (hh_fr : ∀ z ∈ frontier S₁, h z = 0)
    (hh_MA : TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ S₁ then (h x : EReal) else ⊤) =
      (TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ S₁ then (u x : EReal) else ⊤)).restrict (S₁ \ V)) :
    ∀ x ∈ closure S₁, h x ≤ v x + u x - 1 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁_cl, hx₁_lt⟩ := hnot
  have hu_le1 : ∀ x ∈ closure S₁, u x ≤ 1 := fun x hx ↦ by
    have := hh_bnd x hx; linarith
  have hu_cont_cl : ContinuousOn u (closure S₁) := hu_c2.continuousOn.mono hS₁cl
  have hS₁_sub_Ω : S₁ ⊆ Ω := subset_closure.trans hS₁cl
  -- Choose `η ∈ (0, 1)` small enough so that the perturbed function still dips below `h` at `x₁`.
  set gap : ℝ := h x₁ - (v x₁ + u x₁ - 1)
  have hgap : 0 < gap := sub_pos.mpr hx₁_lt
  set η : ℝ := min (1 / 2) (gap / (2 * (1 + |u x₁ - 1|)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hgap (by positivity))
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v x + (1 - η) * (u x - 1)
  have hw_x₁ : w x₁ < h x₁ := by
    have hη_le : η ≤ gap / (2 * (1 + |u x₁ - 1|)) := min_le_right _ _
    have h1 : η * (1 - u x₁) ≤ gap / 2 := by
      have hnonneg : 0 ≤ 1 - u x₁ := sub_nonneg.mpr (hu_le1 x₁ hx₁_cl)
      have habs : 1 - u x₁ ≤ 1 + |u x₁ - 1| := by
        have := neg_le_abs (u x₁ - 1); linarith
      calc η * (1 - u x₁)
          ≤ (gap / (2 * (1 + |u x₁ - 1|))) * (1 + |u x₁ - 1|) :=
            mul_le_mul hη_le habs hnonneg (div_nonneg hgap.le (by positivity))
        _ = gap / 2 := by
            have hpos : (0 : ℝ) < 1 + |u x₁ - 1| := by positivity
            field_simp [hpos.ne']
    have heq : w x₁ = (v x₁ + u x₁ - 1) + η * (1 - u x₁) := by simp only [w]; ring
    linarith
  have hw_cont : ContinuousOn w (closure S₁) :=
    hv_cont.add (continuousOn_const.mul (hu_cont_cl.sub continuousOn_const))
  have hw_c2 : ContDiffOn ℝ 2 w S₁ :=
    hv_c2.add (contDiffOn_const.mul ((hu_c2.mono hS₁_sub_Ω).sub contDiffOn_const))
  have hw_fr : ∀ z ∈ frontier S₁, h z ≤ w z := fun z hz ↦ by
    simp only [w, hu_fr z hz, sub_self, mul_zero, add_zero, hh_fr z hz]
    exact hv_nonneg z hz
  have hw_V : ∀ x ∈ V, h x ≤ w x := fun x hx ↦ by
    have hx_cl : x ∈ closure S₁ := subset_closure (hV_sub hx)
    have h1 : 0 ≤ 1 - u x := sub_nonneg.mpr (hu_le1 x hx_cl)
    have h2 : h x ≤ 0 := (hh_bnd x hx_cl).2
    have h3 : 0 ≤ v x + u x - 1 := hv_V x hx
    have heq : w x = (v x + u x - 1) + η * (1 - u x) := by simp only [w]; ring
    nlinarith
  -- Minimize `w - h` on compact `closure S₁`.
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ := hS₁b.isCompact_closure.exists_isMinOn
    ⟨x₁, hx₁_cl⟩ (hw_cont.sub hh_cont)
  set m : ℝ := w x₀ - h x₀
  have hm_neg : m < 0 := lt_of_le_of_lt (hx₀_min hx₁_cl) (sub_neg.mpr hw_x₁)
  have hx₀_S₁ : x₀ ∈ S₁ := by
    by_contra hx₀_not
    have hx₀_fr : x₀ ∈ frontier S₁ := hS₁o.frontier_eq.symm ▸ ⟨hx₀_cl, hx₀_not⟩
    linarith [hw_fr x₀ hx₀_fr]
  -- Pick `r > 0` with `closedBall x₀ r ⊆ S₁`.
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hS₁o x₀ hx₀_S₁
  set r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb_sub : closedBall x₀ r ⊆ S₁ :=
    (closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  -- Bound `tr(cof D²u)` on compact `closedBall x₀ r ⊆ Ω`.
  have htr_cont : ContinuousOn (fun x ↦ Matrix.trace (mongeAmpereCofactor u x))
      (closedBall x₀ r) :=
    (continuousOn_trace_mongeAmpereCofactor hΩo hu_c2).mono (hcb_sub.trans hS₁_sub_Ω)
  obtain ⟨M_tr, hM_tr⟩ := ((isCompact_closedBall x₀ r).image_of_continuousOn
    htr_cont.norm).isBounded.subset_closedBall (0 : ℝ)
  set M₀ : ℝ := max M_tr 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have htr_le : ∀ x ∈ closedBall x₀ r, Matrix.trace (mongeAmpereCofactor u x) ≤ M₀ := fun x hx ↦ by
    have hm := hM_tr ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs] at hm
    exact (le_abs_self _).trans (hm.trans (le_max_left _ _))
  -- Choose quadratic perturbation `ε > 0` beating `tr(cof D²u)` against `(η / 2) n lam`.
  set ε : ℝ := (η / 4) * (n : ℝ) * lam / (M₀ + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < ε := by positivity
  let q : EuclideanSpace ℝ (Fin n) → ℝ := TauCeti.mongeAmpereParaboloid 2 x₀ 0 0
  have hq_val : ∀ x, q x = ‖x - x₀‖ ^ 2 := fun x ↦ by
    simp only [q, TauCeti.mongeAmpereParaboloid_apply, zero_apply, add_zero]
    ring
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ w x - m + ε * q x
  set δ : ℝ := (1 / 2) * min (ε * r ^ 2) (-m)
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (lt_min (by positivity) (neg_pos.mpr hm_neg))
  -- Define the open contact domain `G = {x ∈ S₁ | g x - δ < h x}`.
  let G : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ S₁ | g x - δ < h x}
  have hg_cont : ContinuousOn g (closure S₁) :=
    (hw_cont.sub continuousOn_const).add
      (continuousOn_const.mul
        (TauCeti.contDiff_mongeAmpereParaboloid 2 x₀ 0 0).continuous.continuousOn)
  have hg_c2 : ContDiffOn ℝ 2 g S₁ :=
    (hw_c2.sub contDiffOn_const).add
      (contDiffOn_const.mul
        ((TauCeti.contDiff_mongeAmpereParaboloid 2 x₀ 0 0).contDiffOn.of_le le_top))
  have hGo : IsOpen G := by
    have hcont_sub : ContinuousOn (fun x ↦ g x - δ - h x) S₁ :=
      ((hg_cont.sub continuousOn_const).sub hh_cont).mono subset_closure
    have heq : G = S₁ ∩ (fun x ↦ g x - δ - h x) ⁻¹' Iio 0 := by
      ext x; simp [G]
    rw [heq]
    exact hcont_sub.isOpen_inter_preimage hS₁o isOpen_Iio
  have hx₀_G : x₀ ∈ G := by
    refine ⟨hx₀_S₁, ?_⟩
    have hq0 : q x₀ = 0 := by rw [hq_val, sub_self, norm_zero, zero_pow two_ne_zero]
    simp only [g, m, hq0, mul_zero, add_zero]
    linarith
  have hG_ball : G ⊆ ball x₀ r := fun x hx ↦ by
    have hx_min : m ≤ w x - h x := hx₀_min (subset_closure hx.1)
    have hq_lt : ε * ‖x - x₀‖ ^ 2 < δ := by
      have h1 : g x - δ < h x := hx.2
      simp only [g, hq_val] at h1
      linarith
    have hδ_le : δ ≤ (1 / 2) * (ε * r ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have hsq : ‖x - x₀‖ ^ 2 < r ^ 2 := by nlinarith
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (x - x₀)]
  have hG_cl_cb : closure G ⊆ closedBall x₀ r :=
    closure_minimal (hG_ball.trans ball_subset_closedBall) isClosed_closedBall
  have hG_cl_S₁ : closure G ⊆ S₁ := hG_cl_cb.trans hcb_sub
  have hG_sub_S₁ : G ⊆ S₁ := fun _ hx ↦ hx.1
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hG_ball
  have hG_sdiff : G ⊆ S₁ \ V := fun x hx ↦ by
    refine ⟨hx.1, fun hxV ↦ ?_⟩
    have hwx : h x ≤ w x := hw_V x hxV
    have hq_nn : 0 ≤ ε * q x := by rw [hq_val]; positivity
    have h1 : g x - δ < h x := hx.2
    have hδ_le : δ ≤ (1 / 2) * (-m) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    simp only [g] at h1
    linarith
  have hfr_le : ∀ z ∈ frontier G, h z ≤ g z - δ := fun z hz ↦ by
    have hz_cl : z ∈ closure G := frontier_subset_closure hz
    have hz_S₁ : z ∈ S₁ := hG_cl_S₁ hz_cl
    have hz_notG : z ∉ G := (hGo.frontier_eq ▸ hz).2
    by_contra hlt
    push Not at hlt
    exact hz_notG ⟨hz_S₁, hlt⟩
  -- Compare `MA_h(G)` against `∇ ψ '' upperContactSet ψ G` where `ψ x = -(g x - δ)`.
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -(g x - δ)
  have hψ_c2 : ContDiffOn ℝ 2 ψ G := (hg_c2.sub contDiffOn_const).neg.mono hG_sub_S₁
  have hψ_diff : DifferentiableOn ℝ ψ G := hψ_c2.differentiableOn two_ne_zero
  set Sh : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ y ∈ G ∩ S₁, {p | ∀ x' ∈ S₁, h y + ⟪x' - y, p⟫_ℝ ≤ h x'}
  have hMAh_eq : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ S₁ then (h x : EReal) else ⊤) G = volume Sh :=
    TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o (hh_conv.subset subset_closure hS₁c)
      Measure.AbsolutelyContinuous.rfl hGo.measurableSet
  have hSh_sub : Sh ⊆ (fun p ↦ -p) '' (∇ ψ '' upperContactSet ψ G) := by
    intro p hp
    rw [mem_iUnion₂] at hp
    obtain ⟨y, ⟨hyG, _⟩, hp_sub⟩ := hp
    have hgd_cont : ContinuousOn (fun x ↦ g x - δ) (closure G) :=
      (hg_cont.sub continuousOn_const).mono (hG_cl_S₁.trans subset_closure)
    have hh_cont_G : ContinuousOn h (closure G) :=
      hh_cont.mono (hG_cl_S₁.trans subset_closure)
    have hy_gap : 0 ≤ h y - (g y - δ) := sub_nonneg.mpr hyG.2.le
    obtain ⟨z, hzG, hz_sub⟩ :=
      TauCeti.exists_forall_add_inner_add_le_of_forall_frontier_le (q := 0)
        hGb.isCompact_closure hgd_cont hh_cont_G hfr_le hyG
        (fun x hx ↦ hp_sub x (hG_sub_S₁ hx)) (by simpa using hy_gap)
    have hsupp : ∀ x ∈ G, ψ x ≤ ψ z + ⟪-p, x - z⟫_ℝ := fun x hx ↦ by
      have hz' := hz_sub x hx
      rw [add_zero, real_inner_comm] at hz'
      simp only [ψ, inner_neg_left]
      linarith
    have hz_uc : z ∈ upperContactSet ψ G := mem_upperContactSet.2 ⟨hzG, -p, hsupp⟩
    have hgrad : ∇ ψ z = -p :=
      (TauCeti.eq_gradient_of_forall_le (hGo.mem_nhds hzG)
        (hψ_diff.differentiableAt (hGo.mem_nhds hzG)) hsupp).symm
    exact ⟨-p, ⟨z, hz_uc, hgrad⟩, neg_neg p⟩
  -- Pointwise determinant bound on `upperContactSet ψ G`: `|det D²ψ(y)| ≤ (1 - η/2)^n det D²u(y)`.
  have hdet_uc : ∀ y ∈ upperContactSet ψ G,
      |(hessianOperator ψ y).det| ≤ (1 - η / 2) ^ n * mongeAmpereDet u y := by
    intro y hy
    have hyG : y ∈ G := upperContactSet_subset hy
    have hyS₁ : y ∈ S₁ := hG_sub_S₁ hyG
    have hyΩ : y ∈ Ω := hS₁_sub_Ω hyS₁
    have hy_cb : y ∈ closedBall x₀ r := ball_subset_closedBall (hG_ball hyG)
    have hu_at : ContDiffAt ℝ 2 u y := hu_c2.contDiffAt (hΩo.mem_nhds hyΩ)
    have hv_at : ContDiffAt ℝ 2 v y := hv_c2.contDiffAt (hS₁o.mem_nhds hyS₁)
    have hq_at : ContDiffAt ℝ 2 q y :=
      (TauCeti.contDiff_mongeAmpereParaboloid 2 x₀ 0 0).contDiffAt.of_le le_top
    have hcof_pd : (mongeAmpereCofactor u y).PosDef :=
      mongeAmpereCofactor_posDef ((mongeAmpereHessian_posSemidef_of_convexOn hΩo hu_conv hu_c2 hyΩ
        ).posDef_iff_det_ne_zero.mpr (by
          rw [det_mongeAmpereHessian]; exact (hlam.trans_le (hdet_lo y hyΩ)).ne'))
    have hnonpos := sum_mul_fderiv_fderiv_nonpos_of_mem_upperContactSet hGo hψ_c2 hy fun ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply]
      simpa [star_trivial] using hcof_pd.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp ξ)
    have hdet_bd := abs_det_hessianOperator_mul_det_le_of_mem_upperContactSet hGo hψ_c2 hy
      hcof_pd.posSemidef
    rw [Fintype.card_fin, det_mongeAmpereCofactor] at hdet_bd
    -- Compute `-∑ cof(D²u) D²ψ(y) = L_{u, 0} g(y)`.
    have hLg : -∑ i, ∑ j, mongeAmpereCofactor u y i j *
        fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        linearizedMongeAmpereDriftOp u 0 g y := by
      have hψ_eq : ψ = -(g - fun _ ↦ δ) := rfl
      have hLψ : linearizedMongeAmpereDriftOp u 0 ψ y =
          ∑ i, ∑ j, mongeAmpereCofactor u y i j *
            fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left, add_zero]
      rw [← hLψ, hψ_eq, linearizedMongeAmpereDriftOp_neg, neg_neg,
        linearizedMongeAmpereDriftOp_sub u 0 (hg_c2.contDiffAt (hS₁o.mem_nhds hyS₁))
          contDiffAt_const,
        (linearizedMongeAmpereDriftOp_const u 0 δ S₁ 0).1 y, sub_zero]
    -- Bound `L_{u, 0} g(y) ≤ (1 - η / 2) * n * det D²u(y)`.
    have hLg_le : linearizedMongeAmpereDriftOp u 0 g y ≤
        (1 - η / 2) * (n : ℝ) * mongeAmpereDet u y := by
      have hw_at : ContDiffAt ℝ 2 w y := hw_c2.contDiffAt (hS₁o.mem_nhds hyS₁)
      have hLw : linearizedMongeAmpereDriftOp u 0 w y =
          linearizedMongeAmpereDriftOp u 0 v y +
            (1 - η) * ((n : ℝ) * mongeAmpereDet u y) := by
        have hw_def : w = v + (1 - η) • (u - fun _ ↦ (1 : ℝ)) := by
          ext x; simp [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hu1_at : ContDiffAt ℝ 2 (u - fun _ ↦ (1 : ℝ)) y := hu_at.sub contDiffAt_const
        have hsc_at : ContDiffAt ℝ 2 ((1 - η) • (u - fun _ ↦ (1 : ℝ))) y :=
          hu1_at.const_smul (1 - η)
        rw [hw_def, linearizedMongeAmpereDriftOp_add u 0 hv_at hsc_at,
          linearizedMongeAmpereDriftOp_smul u 0 (1 - η) (u - fun _ ↦ (1 : ℝ)) y,
          linearizedMongeAmpereDriftOp_sub u 0 hu_at contDiffAt_const,
          (linearizedMongeAmpereDriftOp_const u 0 1 S₁ 0).1 y, sub_zero,
          linearizedMongeAmpereDriftOp_self hu_at]
      have hg_def : g = (w - fun _ ↦ m) + ε • q := by
        ext x; simp [g, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hwm_at : ContDiffAt ℝ 2 (w - fun _ ↦ m) y := hw_at.sub contDiffAt_const
      have hεq_at : ContDiffAt ℝ 2 (ε • q) y := hq_at.const_smul ε
      rw [hg_def, linearizedMongeAmpereDriftOp_add u 0 hwm_at hεq_at,
        linearizedMongeAmpereDriftOp_sub u 0 hw_at contDiffAt_const,
        (linearizedMongeAmpereDriftOp_const u 0 m S₁ 0).1 y, sub_zero, hLw,
        linearizedMongeAmpereDriftOp_smul u 0 ε q y,
        linearizedMongeAmpereDriftOp_paraboloid]
      have htr_bd : ε * (2 * Matrix.trace (mongeAmpereCofactor u y)) ≤
          (η / 2) * (n : ℝ) * mongeAmpereDet u y := by
        have htr_y := htr_le y hy_cb
        have hM1 : (0 : ℝ) < M₀ + 1 := by linarith
        have htr_div : M₀ / (M₀ + 1) ≤ 1 := (div_le_one hM1).mpr (by linarith)
        have hdet_y : lam ≤ mongeAmpereDet u y := hdet_lo y hyΩ
        have hηn_nn : 0 ≤ (η / 2) * (n : ℝ) := by positivity
        have hηnlam_nn : 0 ≤ (η / 2) * (n : ℝ) * lam := by positivity
        calc ε * (2 * Matrix.trace (mongeAmpereCofactor u y))
            ≤ ε * (2 * M₀) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
          _ = ((η / 2) * (n : ℝ) * lam) * (M₀ / (M₀ + 1)) := by simp only [ε]; ring
          _ ≤ ((η / 2) * (n : ℝ) * lam) * 1 := mul_le_mul_of_nonneg_left htr_div hηnlam_nn
          _ ≤ (η / 2) * (n : ℝ) * mongeAmpereDet u y := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hdet_y hηn_nn
      linarith [hv_super y hyS₁]
    rw [hLg] at hdet_bd
    have hLg_nn : 0 ≤ linearizedMongeAmpereDriftOp u 0 g y := by linarith
    have hdet_pos : 0 < mongeAmpereDet u y := hlam.trans_le (hdet_lo y hyΩ)
    have hdiv_le : linearizedMongeAmpereDriftOp u 0 g y / (n : ℝ) ≤
        (1 - η / 2) * mongeAmpereDet u y := by
      rw [div_le_iff₀ hn_pos]; linarith
    have hpow := hdet_bd.trans (pow_le_pow_left₀ (div_nonneg hLg_nn hn_pos.le) hdiv_le n)
    rw [mul_pow] at hpow
    have hpow_split : mongeAmpereDet u y ^ n =
        mongeAmpereDet u y * mongeAmpereDet u y ^ (n - 1) :=
      (mul_pow_sub_one (by omega : n ≠ 0) (mongeAmpereDet u y)).symm
    rw [hpow_split, ← mul_assoc] at hpow
    exact le_of_mul_le_mul_right hpow (pow_pos hdet_pos (n - 1))
  -- Compute `MA_h(G) = ∫⁻_G det D²u` via the exact measure identity on `G ⊆ S₁ \ V`.
  have hgrad_cd : ContDiffOn ℝ 1 (∇ u) Ω := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu_c2.fderiv_of_isOpen hΩo le_rfl
    have heq : ∇ u = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ u := by
      ext x; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn hfd
  have hμu_dens : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ S₁ then (u x : EReal) else ⊤) =
      (volume.restrict S₁).withDensity (fun x ↦ ENNReal.ofReal (mongeAmpereDet u x)) := by
    have hd := TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hS₁o
      (hu_conv.subset hS₁_sub_Ω hS₁c)
      ((hu_c2.differentiableOn two_ne_zero).mono hS₁_sub_Ω)
      ((hgrad_cd.differentiableOn one_ne_zero).mono hS₁_sub_Ω)
    simpa [mongeAmpereDet_apply] using hd
  set I : ℝ≥0∞ := ∫⁻ y in G, ENNReal.ofReal (mongeAmpereDet u y)
  have hMAh_eq_I : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ S₁ then (h x : EReal) else ⊤) G = I := by
    rw [hh_MA, Measure.restrict_apply hGo.measurableSet, inter_eq_left.mpr hG_sdiff,
      hμu_dens, withDensity_apply _ hGo.measurableSet,
      Measure.restrict_restrict_of_subset hG_sub_S₁]
  -- Chain the measure inequalities: `I ≤ (1 - η/2)^n * I`.
  have huc_meas : MeasurableSet (upperContactSet ψ G) :=
    measurableSet_upperContactSet hGo (hψ_c2.of_le (by norm_num))
  have hI_le : I ≤ ENNReal.ofReal ((1 - η / 2) ^ n) * I := by
    calc I = volume Sh := hMAh_eq_I.symm.trans hMAh_eq
      _ ≤ volume ((fun p : EuclideanSpace ℝ (Fin n) ↦ -p) '' (∇ ψ '' upperContactSet ψ G)) :=
          measure_mono hSh_sub
      _ = volume (∇ ψ '' upperContactSet ψ G) := by
          rw [Set.image_neg_eq_neg, Measure.measure_neg]
      _ ≤ ∫⁻ y in upperContactSet ψ G, ENNReal.ofReal |(hessianOperator ψ y).det| :=
          addHaar_image_gradient_le_lintegral_abs_det_hessianOperator volume hGo hψ_c2 huc_meas
            upperContactSet_subset
      _ ≤ ∫⁻ y in upperContactSet ψ G,
            ENNReal.ofReal ((1 - η / 2) ^ n) * ENNReal.ofReal (mongeAmpereDet u y) := by
          refine setLIntegral_mono' huc_meas fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul (pow_nonneg (by linarith) n)]
          exact ENNReal.ofReal_le_ofReal (hdet_uc y hy)
      _ = ENNReal.ofReal ((1 - η / 2) ^ n) *
            ∫⁻ y in upperContactSet ψ G, ENNReal.ofReal (mongeAmpereDet u y) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((1 - η / 2) ^ n) * I :=
          mul_le_mul_right (lintegral_mono_set upperContactSet_subset) _
  -- Show `0 < I < ⊤` to derive a contradiction with `(1 - η/2)^n < 1`.
  have hI_pos : 0 < I := by
    have hvol_pos : 0 < volume G := hGo.measure_pos volume ⟨x₀, hx₀_G⟩
    have hlow : ENNReal.ofReal lam * volume G ≤ I := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' hGo.measurableSet fun y hy ↦
        ENNReal.ofReal_le_ofReal (hdet_lo y (hS₁_sub_Ω (hG_sub_S₁ hy)))
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hlam).ne' hvol_pos.ne') hlow
  have hI_ne_top : I ≠ ⊤ := by
    have hdet_cont : ContinuousOn (mongeAmpereDet u) (closedBall x₀ r) := by
      have h1 : ContinuousOn (fderiv ℝ (∇ u)) (closedBall x₀ r) :=
        (hgrad_cd.fderiv_of_isOpen (m := 0) hΩo le_rfl).continuousOn.mono (hcb_sub.trans hS₁_sub_Ω)
      have heq : mongeAmpereDet u = (fun f ↦ ContinuousLinearMap.det f) ∘ fderiv ℝ (∇ u) := by
        ext y; exact mongeAmpereDet_apply u y
      rw [heq]
      exact ContinuousLinearMap.continuous_det.comp_continuousOn h1
    obtain ⟨M_d, hM_d⟩ := ((isCompact_closedBall x₀ r).image_of_continuousOn
      hdet_cont.norm).isBounded.subset_closedBall (0 : ℝ)
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (max M_d 0) * volume G)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hGb.measure_lt_top (μ := volume)).ne) ?_
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hGo.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    have hm := hM_d ⟨y, ball_subset_closedBall (hG_ball hy), rfl⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs] at hm
    exact (le_abs_self _).trans (hm.trans (le_max_left _ _))
  have hfac_lt : ENNReal.ofReal ((1 - η / 2) ^ n) < 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr ?_
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hlt := ENNReal.mul_lt_mul_right hI_pos.ne' hI_ne_top hfac_lt
  rw [mul_one, mul_comm] at hlt
  exact (hlt.trans_le hI_le).false

/-- Exact Aleksandrov barrier on a strictly interior section `S₁ ⊂⊂ Ω` with prescribed measure
`(MA(u)).restrict (S₁ \ V)` and zero boundary data, obtained by specializing
`PaperLib.PDE.exists_aleksandrov_dirichlet_zero`. -/
private lemma exists_section_annulus_exact_barrier {n : ℕ} (hn : 1 ≤ n)
    {Ω S₁ V : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S₁)]
    (hΩo : IsOpen Ω)
    (hS₁o : IsOpen S₁) (hS₁c : Convex ℝ S₁) (hS₁b : Bornology.IsBounded S₁)
    (hS₁cl : closure S₁ ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hu_fr : ∀ z ∈ frontier S₁, u z = 1)
    {lam : ℝ} (hlam : 0 < lam) (hdet_lo : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (closure S₁) h ∧
      ContinuousOn h (closure S₁) ∧
      (∀ x ∈ closure S₁, u x - 1 ≤ h x ∧ h x ≤ 0) ∧
      (∀ z ∈ frontier S₁, h z = 0) ∧
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S₁ then (h x : EReal) else ⊤) =
        (TauCeti.mongeAmpereMeasure volume
          (fun x ↦ if x ∈ S₁ then (u x : EReal) else ⊤)).restrict (S₁ \ V) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨c_u, G_u, hc_u, hG_u, hν_fr, _⟩ :=
    exists_strict_convex_boundary_barrier hn hΩo hS₁o hS₁c hS₁b hS₁cl hu_c2 hu_conv hu_fr
      hlam hdet_lo
  have hu_cont_cl : ContinuousOn u (closure S₁) := hu_c2.continuousOn.mono hS₁cl
  have hu_conv_S₁ : ConvexOn ℝ S₁ u := hu_conv.subset (subset_closure.trans hS₁cl) hS₁c
  set μ_u := TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S₁ then (u x : EReal) else ⊤)
  set ν := μ_u.restrict (S₁ \ V)
  have hgrad_cd : ContDiffOn ℝ 1 (∇ u) Ω := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu_c2.fderiv_of_isOpen hΩo le_rfl
    have heq : ∇ u = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ u := by
      ext x; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn hfd
  have hμ_u_dens : μ_u = (volume.restrict S₁).withDensity
      fun x ↦ ENNReal.ofReal (fderiv ℝ (∇ u) x).det :=
    TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hS₁o hu_conv_S₁
      (hu_c2.differentiableOn two_ne_zero |>.mono (subset_closure.trans hS₁cl))
      (hgrad_cd.differentiableOn one_ne_zero |>.mono (subset_closure.trans hS₁cl))
  have hdet_cont : ContinuousOn (fun x ↦ (fderiv ℝ (∇ u) x).det) (closure S₁) := by
    have h1 : ContinuousOn (fderiv ℝ (∇ u)) (closure S₁) :=
      (hgrad_cd.fderiv_of_isOpen (m := 0) hΩo le_rfl).continuousOn.mono hS₁cl
    exact ContinuousLinearMap.continuous_det.comp_continuousOn h1
  obtain ⟨M_det, hM_det⟩ := (hS₁b.isCompact_closure.image_of_continuousOn
    hdet_cont.norm).isBounded.subset_closedBall (0 : ℝ)
  have hμ_u_fin : μ_u S₁ ≠ ⊤ := by
    rw [hμ_u_dens, withDensity_apply _ hS₁o.measurableSet, Measure.restrict_restrict_of_subset
      Subset.rfl]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (max M_det 0) * volume S₁)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hS₁b.measure_lt_top (μ := volume)).ne) ?_
    calc ∫⁻ x in S₁, ENNReal.ofReal (fderiv ℝ (∇ u) x).det
        ≤ ∫⁻ _ in S₁, ENNReal.ofReal (max M_det 0) := by
          refine setLIntegral_mono' hS₁o.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have hm : ‖(fderiv ℝ (∇ u) x).det‖ ∈ closedBall (0 : ℝ) M_det :=
            hM_det ⟨x, subset_closure hx, rfl⟩
          rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _),
            Real.norm_eq_abs] at hm
          exact (le_abs_self _).trans (hm.trans (le_max_left _ _))
      _ = ENNReal.ofReal (max M_det 0) * volume S₁ := by
          rw [setLIntegral_const]
  have hν_top : ν univ ≠ ⊤ := by
    have hle : ν univ ≤ μ_u S₁ := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measure_mono sdiff_subset
    exact ne_top_of_le_ne_top hμ_u_fin hle
  have hν_compl : ν S₁ᶜ = 0 := by
    rw [Measure.restrict_apply hS₁o.isClosed_compl.measurableSet]
    have hempty : S₁ᶜ ∩ (S₁ \ V) = ∅ := by ext x; simp; tauto
    rw [hempty, measure_empty]
  obtain ⟨h, hh_conv, hh_cont, hh_fr, hh_np, hh_MA⟩ :=
    PaperLib.PDE.exists_aleksandrov_dirichlet_zero hn hS₁o hS₁c hS₁b hc_u hG_u hν_fr
      hν_compl hν_top
  have hu_sub1_conv : ConvexOn ℝ S₁ (fun x ↦ u x - 1) := by
    have hadd := hu_conv_S₁.add (convexOn_const (-1 : ℝ) hS₁c)
    have heq : (u + fun _ ↦ (-1 : ℝ)) = fun x ↦ u x - 1 := by ext x; simp [sub_eq_add_neg]
    rwa [heq] at hadd
  have hu_sub1_cont : ContinuousOn (fun x ↦ u x - 1) (closure S₁) :=
    hu_cont_cl.sub continuousOn_const
  have hMA_u_shift : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ S₁ then ((u x - 1 : ℝ) : EReal) else ⊤) = μ_u := by
    refine Measure.ext fun s hs ↦ ?_
    rw [TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o hu_sub1_conv
        Measure.AbsolutelyContinuous.rfl hs,
      TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o hu_conv_S₁
        Measure.AbsolutelyContinuous.rfl hs]
    congr 1; ext y
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦
      forall₂_congr fun x' _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hh_ge_u : ∀ x ∈ closure S₁, u x - 1 ≤ h x := fun x hx ↦ by
    by_cases hxS : x ∈ S₁
    · refine TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier volume hS₁o hS₁b
        (hh_conv.subset subset_closure hS₁c) hu_sub1_conv hh_cont hu_sub1_cont ?_ ?_ hxS
      · rw [hh_MA, hMA_u_shift]; exact Measure.restrict_le_self
      · intro z hz; rw [hu_fr z hz, hh_fr z hz, sub_self]
    · have hx_fr : x ∈ frontier S₁ := hS₁o.frontier_eq.symm ▸ ⟨hx, hxS⟩
      rw [hu_fr x hx_fr, hh_fr x hx_fr, sub_self]
  exact ⟨h, hh_conv, hh_cont, fun x hx ↦ ⟨hh_ge_u x hx, hh_np x hx⟩, hh_fr, hh_MA⟩

/-- **Measure-to-pointwise lower bound for linearized Monge–Ampère supersolutions.**
There exists a universal dimensional constant `C > 0` (depending only on `n ≥ 1`) such that on
every strictly interior section `S₁ ⊂⊂ Ω` of a `C²` convex function `u` with `lam ≤ det D²u` on
`Ω`, `det D²u ≤ Lam` on `S₁`, `u = 1` on `frontier S₁`, and `0 ≤ u` on an open subset `V ⊆ S₁`,
every `v ∈ C(closure S₁) ∩ C²(S₁)` satisfying `v ≥ 0` on `frontier S₁`, `L_{u, 0} v ≤ 0` on `S₁`,
and `v ≥ 1` on `V` obeys
`(1 - u x) - C * (Lam * |S₁| * |S₁ \ V|) ^ (1 / n) ≤ v x` for all `x ∈ S₁`. -/
theorem linearizedMongeAmpere_small_complement_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω S₁ V : Set (EuclideanSpace ℝ (Fin n))}
        (_hΩo : IsOpen Ω)
        (_hS₁o : IsOpen S₁) (_hS₁c : Convex ℝ S₁) (_hS₁b : Bornology.IsBounded S₁)
        (_hS₁cl : closure S₁ ⊆ Ω)
        (_hVo : IsOpen V) (_hV_sub : V ⊆ S₁)
        {u v : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu_c2 : ContDiffOn ℝ 2 u Ω) (_hu_conv : ConvexOn ℝ Ω u)
        (_hu_nonneg : ∀ x ∈ V, 0 ≤ u x)
        (_hu_fr : ∀ z ∈ frontier S₁, u z = 1)
        {lam Lam : ℝ} (_hlam : 0 < lam) (_hLam : 0 ≤ Lam)
        (_hdet_lo : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x)
        (_hdet_hi : ∀ x ∈ S₁, mongeAmpereDet u x ≤ Lam)
        (_hv_cont : ContinuousOn v (closure S₁)) (_hv_c2 : ContDiffOn ℝ 2 v S₁)
        (_hv_nonneg : ∀ z ∈ frontier S₁, 0 ≤ v z)
        (_hv_super : ∀ x ∈ S₁, linearizedMongeAmpereDriftOp u 0 v x ≤ 0)
        (_hv_V : ∀ x ∈ V, 1 ≤ v x),
        ∀ x ∈ S₁,
          (1 - u x) - C * (Lam * (volume S₁).toReal * (volume (S₁ \ V)).toReal) ^ ((n : ℝ)⁻¹) ≤
            v x := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C_A, hC_A⟩ := TauCeti.exists_ofReal_neg_pow_le_mul_measure_mul_mongeAmpereMeasure
    (E := EuclideanSpace ℝ (Fin n)) volume
  refine ⟨max ((C_A : ℝ) ^ ((n : ℝ)⁻¹)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro Ω S₁ V hΩo hS₁o hS₁c hS₁b hS₁cl hVo hV_sub u v hu_c2 hu_conv hu_nonneg hu_fr lam Lam
    hlam hLam hdet_lo hdet_hi hv_cont hv_c2 hv_nonneg hv_super hv_V x hx
  classical
  obtain ⟨h, hh_conv, hh_cont, hh_bnd, hh_fr, hh_MA⟩ :=
    exists_section_annulus_exact_barrier (V := V) hn hΩo hS₁o hS₁c hS₁b hS₁cl hu_c2 hu_conv
      hu_fr hlam hdet_lo
  have hcomp : h x ≤ v x + u x - 1 :=
    linearizedMongeAmpere_ge_exact_barrier hn hΩo hS₁o hS₁c hS₁b hS₁cl hV_sub hu_c2 hu_conv
      hu_fr hlam hdet_lo hv_cont hv_c2 hv_nonneg hv_super
      (fun y hy ↦ by linarith [hv_V y hy, hu_nonneg y hy])
      hh_conv hh_cont hh_bnd hh_fr hh_MA x (subset_closure hx)
  -- Bound `MA_h(S₁) ≤ ENNReal.ofReal Lam * volume (S₁ \ V)`.
  have hS₁_sub_Ω : S₁ ⊆ Ω := subset_closure.trans hS₁cl
  have hgrad_cd : ContDiffOn ℝ 1 (∇ u) Ω := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu_c2.fderiv_of_isOpen hΩo le_rfl
    have heq : ∇ u = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ u := by
      ext y; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn hfd
  have hμu_dens : TauCeti.mongeAmpereMeasure volume
      (fun y ↦ if y ∈ S₁ then (u y : EReal) else ⊤) =
      (volume.restrict S₁).withDensity (fun y ↦ ENNReal.ofReal (mongeAmpereDet u y)) := by
    have hd := TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hS₁o
      (hu_conv.subset hS₁_sub_Ω hS₁c)
      ((hu_c2.differentiableOn two_ne_zero).mono hS₁_sub_Ω)
      ((hgrad_cd.differentiableOn one_ne_zero).mono hS₁_sub_Ω)
    simpa [mongeAmpereDet_apply] using hd
  have hMAh_le : TauCeti.mongeAmpereMeasure volume
      (fun y ↦ if y ∈ S₁ then (h y : EReal) else ⊤) S₁ ≤
      ENNReal.ofReal Lam * volume (S₁ \ V) := by
    rw [hh_MA, Measure.restrict_apply hS₁o.measurableSet, inter_eq_right.mpr sdiff_subset,
      hμu_dens, withDensity_apply _ (hS₁o.measurableSet.diff hVo.measurableSet),
      Measure.restrict_restrict_of_subset sdiff_subset, ← setLIntegral_const]
    exact setLIntegral_mono' (hS₁o.measurableSet.diff hVo.measurableSet) fun y hy ↦
      ENNReal.ofReal_le_ofReal (hdet_hi y hy.1)
  -- Apply the affine-invariant Aleksandrov depth bound to `h` on `S₁`.
  have hdepth := hC_A S₁ h hS₁o hS₁b (hh_conv.subset subset_closure hS₁c) hh_cont
    (fun z hz ↦ (hh_fr z hz).ge) x hx
  rw [finrank_euclideanSpace_fin] at hdepth
  have hpow_le : ENNReal.ofReal (-h x) ^ n ≤
      ENNReal.ofReal ((C_A : ℝ) * (Lam * (volume S₁).toReal * (volume (S₁ \ V)).toReal)) := by
    have hS₁_fin : volume S₁ ≠ ⊤ := (hS₁b.measure_lt_top (μ := volume)).ne
    have hdiff_fin : volume (S₁ \ V) ≠ ⊤ :=
      ne_top_of_le_ne_top hS₁_fin (measure_mono sdiff_subset)
    calc ENNReal.ofReal (-h x) ^ n
        ≤ (C_A : ℝ≥0∞) * volume S₁ * (ENNReal.ofReal Lam * volume (S₁ \ V)) :=
          hdepth.trans (mul_le_mul_right hMAh_le _)
      _ = ENNReal.ofReal (C_A : ℝ) * ENNReal.ofReal (volume S₁).toReal *
            (ENNReal.ofReal Lam * ENNReal.ofReal (volume (S₁ \ V)).toReal) := by
          rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hS₁_fin,
            ENNReal.ofReal_toReal hdiff_fin]
      _ = ENNReal.ofReal ((C_A : ℝ) * (Lam * (volume S₁).toReal * (volume (S₁ \ V)).toReal)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hLam,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hneg_nn : 0 ≤ -h x := neg_nonneg.mpr (hh_bnd x (subset_closure hx)).2
  have hreal_pow : (-h x) ^ n ≤
      (C_A : ℝ) * (Lam * (volume S₁).toReal * (volume (S₁ \ V)).toReal) := by
    rw [← ENNReal.ofReal_pow hneg_nn] at hpow_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow_le
  have hneg_le : -h x ≤ max ((C_A : ℝ) ^ ((n : ℝ)⁻¹)) 1 *
      (Lam * (volume S₁).toReal * (volume (S₁ \ V)).toReal) ^ ((n : ℝ)⁻¹) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 := Real.rpow_le_rpow (pow_nonneg hneg_nn n) hreal_pow (inv_nonneg.mpr hn_pos.le)
    rw [← Real.rpow_natCast (-h x) n, ← Real.rpow_mul hneg_nn, mul_inv_cancel₀ hn_pos.ne',
      Real.rpow_one, Real.mul_rpow C_A.coe_nonneg (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  linarith

end TauCeti.PDE
