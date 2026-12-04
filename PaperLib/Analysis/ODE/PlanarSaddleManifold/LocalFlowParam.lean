/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PlanarSaddleManifold.MaximalCurveDomain

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Geometry.Manifold.IntegralCurve.Flow

/-!
# Local Flow Reparameterization & Branch Gluing

One-dimensional `C¹` branch-gluing and implicit-function reparameterization lemmas used to join
the two semi-infinite flow branches of a planar hyperbolic saddle across its equilibrium via the
local stable graph.

## Main declarations

* `ODE.PlanarSaddleManifold.exists_glued_right_branch_param`: extends a local `C¹` decreasing
  reparameterization across `s = 1` onto `(1 - η', ∞)` with image `J ∩ (-∞, 0]`.
* `ODE.PlanarSaddleManifold.exists_glued_left_branch_param`: symmetric extension across `s = -1`
  onto `(-∞, -1 + η')` with image `J ∩ (-∞, 0]`.
* `ODE.PlanarSaddleManifold.exists_coordFunctional_eq_one`: constructs a continuous linear
  functional normalizing a nonzero planar vector.
* `ODE.PlanarSaddleManifold.exists_time_eq_psi0_of_clm_ivt`: intermediate-value hitting lemma along
  the local stable manifold graph via a coordinate functional.
* `ODE.PlanarSaddleManifold.exists_right_local_flow_reparam`: local `C¹` time-reparameterization
  near `s = 1` and forward-hitting lemma on `(0, uPos)` via the inverse function theorem.
* `ODE.PlanarSaddleManifold.exists_left_local_flow_reparam`: reflected left-branch
  reparameterization near `s = -1` and forward-hitting lemma on `(-uPos, 0)`.
-/

@[expose] public section

open Filter Manifold Metric Set Topology
open scoped ContDiff NNReal Topology

noncomputable section

namespace ODE.PlanarSaddleManifold

section Gluing1D

private lemma continuousAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (deriv f) x :=
  (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

private lemma contDiffOn_one_of_open_hasDerivAt_continuousOn {f f' : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hc : ContinuousOn f' s) :
    ContDiffOn ℝ 1 f s := by
  have hdiff : DifferentiableOn ℝ f s := fun x hx ↦
    (hd x hx).differentiableAt.differentiableWithinAt
  apply contDiffOn_of_continuousOn_differentiableOn_deriv
  · intro m hm
    have hm1 : m ≤ 1 := Nat.cast_le.mp hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · simpa only [iteratedDerivWithin_zero] using hdiff.continuousOn
    · intro x hx
      have heq : iteratedDerivWithin 1 f s =ᶠ[𝓝 x] f' :=
        Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ by
          rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (hs.mem_nhds hy), (hd y hy).deriv]
      exact (((hc x hx).continuousAt (hs.mem_nhds hx)).congr_of_eventuallyEq
        heq).continuousWithinAt
  · intro m hm
    have hm0 : m < 1 := Nat.cast_lt.mp hm
    rcases Nat.lt_one_iff.mp hm0 with rfl
    simpa only [iteratedDerivWithin_zero] using hdiff

/-- Glues a local `C¹` strictly decreasing reparameterization across `s = 1` onto `(1 - η', ∞)`
with image `J ∩ Set.Iic 0`. -/
lemma exists_glued_right_branch_param {f : ℝ → ℝ} {η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (hf_cd : ContDiffOn ℝ 1 f (Ioo (1 - η) (1 + η)))
    (hf1 : f 1 = 0) (hf'1 : deriv f 1 < 0)
    {J : Set ℝ} (hJ : (BddBelow J ∧ J = Ioi (sInf J) ∧ sInf J < 0) ∨ (¬ BddBelow J ∧ J = univ)) :
    ∃ θ : ℝ → ℝ, ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧
      ContDiffOn ℝ 1 θ (Ioi (1 - η')) ∧
      (∀ s ∈ Ioi (1 - η'), deriv θ s < 0) ∧
      EqOn θ f (Ioo (1 - η') 1) ∧
      θ 1 = 0 ∧
      StrictAntiOn θ (Ici 1) ∧
      θ '' Ici 1 = J ∩ Iic 0 := by
  classical
  have h1_mem : (1 : ℝ) ∈ Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  have hf_at1 : ContDiffAt ℝ 1 f 1 := hf_cd.contDiffAt (Ioo_mem_nhds h1_mem.1 h1_mem.2)
  have hf'_cont1 : ContinuousAt (deriv f) 1 := continuousAt_deriv_of_contDiffAt hf_at1
  obtain ⟨δ₁, hδ₁, hδ₁_neg⟩ := Metric.isOpen_iff.mp isOpen_Iio (deriv f 1) hf'1
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp
    (hf'_cont1.preimage_mem_nhds (Metric.ball_mem_nhds (deriv f 1) hδ₁))
  let η' : ℝ := min η (min (δ₁ / 2) (δ₂ / 2))
  have hη'_pos : 0 < η' := lt_min hη_pos (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have hη'_le : η' ≤ η := min_le_left _ _
  have hf_neg : ∀ s ∈ Ioo (1 - η') (1 + η'), deriv f s < 0 := fun s hs ↦ by
    have hle2 : η' ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact hδ₁_neg (hδ₂_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  let m : ℝ := -deriv f 1
  have hm : 0 < m := neg_pos.mpr hf'1
  rcases hJ with ⟨_, hJ_eq, hL_lt⟩ | ⟨_, hJ_eq⟩
  · let L : ℝ := sInf J
    let H : ℝ := -L
    have hH : 0 < H := neg_pos.mpr hL_lt
    let c : ℝ := m / H
    have hc : 0 < c := div_pos hm hH
    let g : ℝ → ℝ := fun s ↦ L + H / (1 + c * (s - 1))
    let g' : ℝ → ℝ := fun s ↦ -(H * c) / (1 + c * (s - 1)) ^ 2
    have hg_deriv : ∀ s : ℝ, 1 ≤ s → HasDerivAt g (g' s) s := by
      intro s hs
      have hden_pos : 0 < 1 + c * (s - 1) := by nlinarith
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + c * (x - 1)) c s := by
        simpa using (((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul c).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ H / (1 + c * (x - 1)))
          (-(H * c) / (1 + c * (s - 1)) ^ 2) s := by
        convert (h1.inv hden_pos.ne').const_mul H using 1
        · ext x; simp [div_eq_mul_inv]
        · ring
      simpa [g, g'] using h2.const_add L
    have hg1 : g 1 = 0 := by
      dsimp [g, H]; rw [sub_self, mul_zero, add_zero, div_one, add_neg_cancel]
    have hg'1 : g' 1 = deriv f 1 := by
      dsimp [g', c, m]
      rw [sub_self, mul_zero, add_zero, one_pow, div_one, mul_div_cancel₀ _ hH.ne', neg_neg]
    let θ : ℝ → ℝ := fun s ↦ if s ≤ 1 then f s else g s
    let d : ℝ → ℝ := fun s ↦ if s ≤ 1 then deriv f s else g' s
    have hθ_deriv : ∀ s ∈ Ioi (1 - η'), HasDerivAt θ (d s) s := by
      intro s hs
      rcases lt_trichotomy s 1 with hlt | rfl | hgt
      · have heq : θ =ᶠ[𝓝 s] f := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by
          dsimp [θ]; rw [ite_eq_left (le_of_lt hx)]
        rw [show d s = deriv f s by dsimp [d]; rw [ite_eq_left hlt.le]]
        have hf_at : ContDiffAt ℝ 1 f s :=
          hf_cd.contDiffAt (Ioo_mem_nhds (by linarith [show 1 - η' < s from hs]) (by linarith))
        exact ((hf_at.differentiableAt one_ne_zero).hasDerivAt).congr_of_eventuallyEq heq
      · rw [show d 1 = deriv f 1 by dsimp [d]; rw [ite_eq_left le_rfl]]
        have hleft : HasDerivWithinAt θ (deriv f 1) (Iic 1) 1 :=
          (((hf_at1.differentiableAt one_ne_zero).hasDerivAt).hasDerivWithinAt).congr
            (fun x hx ↦ by dsimp [θ]; rw [ite_eq_left (show x ≤ 1 from hx)])
            (by dsimp [θ]; rw [ite_eq_left le_rfl])
        have hright : HasDerivWithinAt θ (deriv f 1) (Ici 1) 1 := by
          have h1 : HasDerivWithinAt g (deriv f 1) (Ici 1) 1 := by
            rw [← hg'1]; exact (hg_deriv 1 le_rfl).hasDerivWithinAt
          refine h1.congr (fun x hx ↦ ?_) (by dsimp [θ]; rw [ite_eq_left le_rfl, hg1, hf1])
          rcases eq_or_lt_of_le (show 1 ≤ x from hx) with h1' | hgt'
          · rw [← h1']; dsimp [θ]; rw [ite_eq_left le_rfl, hg1, hf1]
          · dsimp [θ]; rw [ite_eq_right (not_le.mpr hgt')]
        have hunion := hleft.union hright
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · have heq : θ =ᶠ[𝓝 s] g := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ by
          dsimp [θ]; rw [ite_eq_right (not_le.mpr hx)]
        rw [show d s = g' s by dsimp [d]; rw [ite_eq_right (not_le.mpr hgt)]]
        exact (hg_deriv s hgt.le).congr_of_eventuallyEq heq
    have hd_cont : ContinuousOn d (Ioi (1 - η')) := by
      intro s hs
      rcases lt_trichotomy s 1 with hlt | rfl | hgt
      · have heq : d =ᶠ[𝓝 s] deriv f := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by
          dsimp [d]; rw [ite_eq_left (le_of_lt hx)]
        have hf_at : ContDiffAt ℝ 1 f s :=
          hf_cd.contDiffAt (Ioo_mem_nhds (by linarith [show 1 - η' < s from hs]) (by linarith))
        exact ((continuousAt_deriv_of_contDiffAt hf_at).congr_of_eventuallyEq
          heq).continuousWithinAt
      · have hleft : ContinuousWithinAt d (Iic 1) 1 :=
          hf'_cont1.continuousWithinAt.congr
            (fun x hx ↦ by dsimp [d]; rw [ite_eq_left (show x ≤ 1 from hx)])
            (by dsimp [d]; rw [ite_eq_left le_rfl])
        have hg'_cont : ContinuousWithinAt g' (Ici 1) 1 := by
          refine ContinuousAt.continuousWithinAt ?_
          dsimp [g']; fun_prop (disch := norm_num)
        have hright : ContinuousWithinAt d (Ici 1) 1 := by
          refine hg'_cont.congr (fun x hx ↦ ?_)
            (by dsimp [d]; rw [ite_eq_left le_rfl, hg'1])
          rcases eq_or_lt_of_le (show 1 ≤ x from hx) with h1' | hgt'
          · rw [← h1']; dsimp [d]; rw [ite_eq_left le_rfl, hg'1]
          · dsimp [d]; rw [ite_eq_right (not_le.mpr hgt')]
        have hunion := hleft.union hright
        rw [Iic_union_Ici, continuousWithinAt_univ] at hunion
        exact hunion.continuousWithinAt
      · have heq : d =ᶠ[𝓝 s] g' := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ by
          dsimp [d]; rw [ite_eq_right (not_le.mpr hx)]
        have hg'_cont : ContinuousAt g' s := by
          have hden : 1 + c * (s - 1) ≠ 0 := by nlinarith [show 1 < s from hgt]
          dsimp [g']; fun_prop (disch := positivity)
        exact (hg'_cont.congr_of_eventuallyEq heq).continuousWithinAt
    have hθ_cd : ContDiffOn ℝ 1 θ (Ioi (1 - η')) :=
      contDiffOn_one_of_open_hasDerivAt_continuousOn isOpen_Ioi hθ_deriv hd_cont
    have hθ_neg : ∀ s ∈ Ioi (1 - η'), deriv θ s < 0 := by
      intro s hs
      rw [(hθ_deriv s hs).deriv]
      dsimp [d]
      split_ifs with hle
      · exact hf_neg s ⟨hs, by linarith⟩
      · have hden_pos : 0 < 1 + c * (s - 1) := by nlinarith [show 1 < s from not_le.mp hle]
        dsimp [g']
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hH hc)) (sq_pos_of_pos hden_pos)
    refine ⟨θ, η', hη'_pos, hη'_le, hθ_cd, hθ_neg,
      fun s hs ↦ by dsimp [θ]; rw [ite_eq_left hs.2.le],
      by dsimp [θ]; rw [ite_eq_left le_rfl, hf1], ?_, ?_⟩
    · exact strictAntiOn_of_deriv_neg (convex_Ici 1)
        (hθ_cd.continuousOn.mono fun s hs ↦ by simp only [mem_Ioi, mem_Ici] at hs ⊢; linarith)
        (fun s hs ↦ hθ_neg s (by simp only [interior_Ici, mem_Ioi] at hs ⊢; linarith))
    · rw [hJ_eq]
      ext y
      simp only [mem_image, mem_Ici, mem_inter_iff, mem_Ioi, mem_Iic]
      constructor
      · rintro ⟨s, hs1, rfl⟩
        rcases eq_or_lt_of_le hs1 with rfl | hgt
        · dsimp [θ]; rw [ite_eq_left le_rfl, hf1]; exact ⟨hL_lt, le_rfl⟩
        · dsimp [θ]; rw [ite_eq_right (not_le.mpr hgt)]
          have hden_gt : 1 < 1 + c * (s - 1) := by nlinarith
          have hdiv_pos : 0 < H / (1 + c * (s - 1)) := div_pos hH (by linarith)
          have hdiv_lt : H / (1 + c * (s - 1)) < H := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
          dsimp [g, H, L] at hdiv_pos hdiv_lt ⊢
          exact ⟨by linarith, by linarith⟩
      · rintro ⟨hyL, hy0⟩
        rcases eq_or_lt_of_le hy0 with rfl | hy_lt
        · exact ⟨1, le_rfl, by dsimp [θ]; rw [ite_eq_left le_rfl, hf1]⟩
        · have hyL_pos : 0 < y - L := sub_pos.mpr hyL
          have hratio_gt : 1 < H / (y - L) := (one_lt_div hyL_pos).mpr (by dsimp [H]; linarith)
          let s : ℝ := 1 + (H / (y - L) - 1) / c
          have hs_gt : 1 < s := by dsimp [s]; have := div_pos (sub_pos.mpr hratio_gt) hc; linarith
          refine ⟨s, hs_gt.le, ?_⟩
          dsimp [θ]; rw [ite_eq_right (not_le.mpr hs_gt)]
          dsimp [g, s]
          have hc_eq : 1 + c * (1 + (H / (y - L) - 1) / c - 1) = H / (y - L) := by
            rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne', add_sub_cancel]
          rw [hc_eq, div_div_cancel₀ hH.ne']
          ring
  · let g : ℝ → ℝ := fun s ↦ -m * (s - 1)
    let θ : ℝ → ℝ := fun s ↦ if s ≤ 1 then f s else g s
    let d : ℝ → ℝ := fun s ↦ if s ≤ 1 then deriv f s else -m
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (-m) s := fun s ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ -m * (y - 1)) (-m * 1) s :=
        ((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul (-m)
      simpa [g] using h1
    have hg1 : g 1 = 0 := by simp [g]
    have hθ_deriv : ∀ s ∈ Ioi (1 - η'), HasDerivAt θ (d s) s := by
      intro s hs
      rcases lt_trichotomy s 1 with hlt | rfl | hgt
      · have heq : θ =ᶠ[𝓝 s] f := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by
          dsimp [θ]; rw [ite_eq_left (le_of_lt hx)]
        rw [show d s = deriv f s by dsimp [d]; rw [ite_eq_left hlt.le]]
        have hf_at : ContDiffAt ℝ 1 f s :=
          hf_cd.contDiffAt (Ioo_mem_nhds (by linarith [show 1 - η' < s from hs]) (by linarith))
        exact ((hf_at.differentiableAt one_ne_zero).hasDerivAt).congr_of_eventuallyEq heq
      · rw [show d 1 = deriv f 1 by dsimp [d]; rw [ite_eq_left le_rfl]]
        have hleft : HasDerivWithinAt θ (deriv f 1) (Iic 1) 1 :=
          (((hf_at1.differentiableAt one_ne_zero).hasDerivAt).hasDerivWithinAt).congr
            (fun x hx ↦ by dsimp [θ]; rw [ite_eq_left (show x ≤ 1 from hx)])
            (by dsimp [θ]; rw [ite_eq_left le_rfl])
        have hright : HasDerivWithinAt θ (deriv f 1) (Ici 1) 1 := by
          have h1 : HasDerivWithinAt g (deriv f 1) (Ici 1) 1 := by
            have hm' : -m = deriv f 1 := neg_neg _
            rw [← hm']; exact (hg_deriv 1).hasDerivWithinAt
          refine h1.congr (fun x hx ↦ ?_) (by dsimp [θ]; rw [ite_eq_left le_rfl, hg1, hf1])
          rcases eq_or_lt_of_le (show 1 ≤ x from hx) with h1' | hgt'
          · rw [← h1']; dsimp [θ]; rw [ite_eq_left le_rfl, hg1, hf1]
          · dsimp [θ]; rw [ite_eq_right (not_le.mpr hgt')]
        have hunion := hleft.union hright
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · have heq : θ =ᶠ[𝓝 s] g := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ by
          dsimp [θ]; rw [ite_eq_right (not_le.mpr hx)]
        rw [show d s = -m by dsimp [d]; rw [ite_eq_right (not_le.mpr hgt)]]
        exact (hg_deriv s).congr_of_eventuallyEq heq
    have hd_cont : ContinuousOn d (Ioi (1 - η')) := by
      intro s hs
      rcases lt_trichotomy s 1 with hlt | rfl | hgt
      · have heq : d =ᶠ[𝓝 s] deriv f := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by
          dsimp [d]; rw [ite_eq_left (le_of_lt hx)]
        have hf_at : ContDiffAt ℝ 1 f s :=
          hf_cd.contDiffAt (Ioo_mem_nhds (by linarith [show 1 - η' < s from hs]) (by linarith))
        exact ((continuousAt_deriv_of_contDiffAt hf_at).congr_of_eventuallyEq
          heq).continuousWithinAt
      · have hleft : ContinuousWithinAt d (Iic 1) 1 :=
          hf'_cont1.continuousWithinAt.congr
            (fun x hx ↦ by dsimp [d]; rw [ite_eq_left (show x ≤ 1 from hx)])
            (by dsimp [d]; rw [ite_eq_left le_rfl])
        have hright : ContinuousWithinAt d (Ici 1) 1 := by
          refine (continuousWithinAt_const (b := -m)).congr (fun x hx ↦ ?_)
            (by dsimp [d]; rw [ite_eq_left le_rfl]; exact (neg_neg (deriv f 1)).symm)
          rcases eq_or_lt_of_le (show 1 ≤ x from hx) with h1' | hgt'
          · rw [← h1']; dsimp [d]; rw [ite_eq_left le_rfl]; exact (neg_neg (deriv f 1)).symm
          · dsimp [d]; rw [ite_eq_right (not_le.mpr hgt')]
        have hunion := hleft.union hright
        rw [Iic_union_Ici, continuousWithinAt_univ] at hunion
        exact hunion.continuousWithinAt
      · have heq : d =ᶠ[𝓝 s] fun _ ↦ -m := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ by
          dsimp [d]; rw [ite_eq_right (not_le.mpr hx)]
        exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
    have hθ_cd : ContDiffOn ℝ 1 θ (Ioi (1 - η')) :=
      contDiffOn_one_of_open_hasDerivAt_continuousOn isOpen_Ioi hθ_deriv hd_cont
    have hθ_neg : ∀ s ∈ Ioi (1 - η'), deriv θ s < 0 := by
      intro s hs
      rw [(hθ_deriv s hs).deriv]
      dsimp [d]
      split_ifs with hle
      · exact hf_neg s ⟨hs, by linarith⟩
      · exact neg_lt_zero.mpr hm
    refine ⟨θ, η', hη'_pos, hη'_le, hθ_cd, hθ_neg,
      fun s hs ↦ by dsimp [θ]; rw [ite_eq_left hs.2.le],
      by dsimp [θ]; rw [ite_eq_left le_rfl, hf1], ?_, ?_⟩
    · exact strictAntiOn_of_deriv_neg (convex_Ici 1)
        (hθ_cd.continuousOn.mono fun s hs ↦ by simp only [mem_Ioi, mem_Ici] at hs ⊢; linarith)
        (fun s hs ↦ hθ_neg s (by simp only [interior_Ici, mem_Ioi] at hs ⊢; linarith))
    · rw [hJ_eq]
      ext y
      simp only [mem_image, mem_Ici, univ_inter, mem_Iic]
      constructor
      · rintro ⟨s, hs1, rfl⟩
        rcases eq_or_lt_of_le hs1 with rfl | hgt
        · dsimp [θ]; rw [ite_eq_left le_rfl, hf1]
        · dsimp [θ]; rw [ite_eq_right (not_le.mpr hgt)]; dsimp [g]; nlinarith
      · intro hy0
        rcases eq_or_lt_of_le hy0 with rfl | hy_lt
        · exact ⟨1, le_rfl, by dsimp [θ]; rw [ite_eq_left le_rfl, hf1]⟩
        · let s : ℝ := 1 - y / m
          have hs_gt : 1 < s := by dsimp [s]; have := div_neg_of_neg_of_pos hy_lt hm; linarith
          refine ⟨s, hs_gt.le, ?_⟩
          dsimp [θ]; rw [ite_eq_right (not_le.mpr hs_gt)]
          dsimp [g, s]
          rw [sub_sub_cancel_left, mul_neg, neg_mul, neg_neg, mul_div_cancel₀ _ hm.ne']

/-- Glues a local `C¹` strictly increasing reparameterization across `s = -1` onto
`(-∞, -1 + η')` with image `J ∩ Set.Iic 0`. -/
lemma exists_glued_left_branch_param {f : ℝ → ℝ} {η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (hf_cd : ContDiffOn ℝ 1 f (Ioo (-1 - η) (-1 + η)))
    (hf1 : f (-1) = 0) (hf'1 : 0 < deriv f (-1))
    {J : Set ℝ} (hJ : (BddBelow J ∧ J = Ioi (sInf J) ∧ sInf J < 0) ∨ (¬ BddBelow J ∧ J = univ)) :
    ∃ θ : ℝ → ℝ, ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧
      ContDiffOn ℝ 1 θ (Iio (-1 + η')) ∧
      (∀ s ∈ Iio (-1 + η'), 0 < deriv θ s) ∧
      EqOn θ f (Ioo (-1) (-1 + η')) ∧
      θ (-1) = 0 ∧
      StrictMonoOn θ (Iic (-1)) ∧
      θ '' Iic (-1) = J ∩ Iic 0 := by
  let f_ref : ℝ → ℝ := fun s ↦ f (-s)
  have hf_ref_cd : ContDiffOn ℝ 1 f_ref (Ioo (1 - η) (1 + η)) :=
    hf_cd.comp contDiff_neg.contDiffOn fun s hs ↦
      ⟨by simp only [mem_Ioo] at hs ⊢; linarith, by simp only [mem_Ioo] at hs ⊢; linarith⟩
  have hf_ref1 : f_ref 1 = 0 := by simp [f_ref, hf1]
  have hf_at : ContDiffAt ℝ 1 f (-1) :=
    hf_cd.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hderiv_ref1 : HasDerivAt f_ref (-deriv f (-1)) 1 := by
    have hd : HasDerivAt (f ∘ Neg.neg) (-deriv f (-1)) 1 := by
      simpa using ((hf_at.differentiableAt one_ne_zero).hasDerivAt).comp (1 : ℝ) (hasDerivAt_neg 1)
    exact hd
  have hf_ref'1 : deriv f_ref 1 < 0 := by rw [hderiv_ref1.deriv]; linarith
  obtain ⟨θ_ref, η', hη'_pos, hη'_le, hθ_cd, hθ_neg, heq_on, hθ1, hanti, himg⟩ :=
    exists_glued_right_branch_param hη_pos hη_lt hf_ref_cd hf_ref1 hf_ref'1 hJ
  let θ : ℝ → ℝ := fun s ↦ θ_ref (-s)
  refine ⟨θ, η', hη'_pos, hη'_le,
    hθ_cd.comp contDiff_neg.contDiffOn fun s hs ↦ by simp only [mem_Iio, mem_Ioi] at hs ⊢; linarith,
    fun s hs ↦ ?_,
    fun s hs ↦ ?_,
    by simp [θ, hθ1],
    fun s₁ hs₁ s₂ hs₂ hlt ↦ hanti (by simp at hs₂ ⊢; linarith) (by simp at hs₁ ⊢; linarith)
      (neg_lt_neg hlt), ?_⟩
  · have hs_mem : -s ∈ Ioi (1 - η') := by simp only [mem_Iio, mem_Ioi] at hs ⊢; linarith
    have hat : ContDiffAt ℝ 1 θ_ref (-s) := hθ_cd.contDiffAt (Ioi_mem_nhds hs_mem)
    have hd := ((hat.differentiableAt one_ne_zero).hasDerivAt).comp s (hasDerivAt_neg s)
    rw [show deriv θ s = deriv (θ_ref ∘ Neg.neg) s from rfl, hd.deriv]
    simp only [mul_neg, mul_one, neg_pos]; exact hθ_neg (-s) hs_mem
  · have hs_mem : -s ∈ Ioo (1 - η') 1 :=
      ⟨by simp at hs; linarith [hs.2], by simp at hs; linarith [hs.1]⟩
    simpa [θ, f_ref] using heq_on hs_mem
  · ext y
    rw [← himg]
    simp only [mem_image, mem_Iic, mem_Ici, θ]
    exact ⟨fun ⟨s, hs, hsy⟩ ↦ ⟨-s, by linarith, hsy⟩,
      fun ⟨s, hs, hsy⟩ ↦ ⟨-s, by linarith, by simpa using hsy⟩⟩

/-- Constructs a continuous linear functional `ℓ : (ℝ × ℝ) →L[ℝ] ℝ` normalizing a nonzero
vector `e₁` (`ℓ e₁ = 1`). -/
lemma exists_coordFunctional_eq_one {e₁ : ℝ × ℝ} (he₁ : e₁ ≠ 0) :
    ∃ ℓ : (ℝ × ℝ) →L[ℝ] ℝ, ℓ e₁ = 1 := by
  let α : (ℝ × ℝ) →L[ℝ] ℝ :=
    e₁.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + e₁.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hαe₁ : α e₁ = e₁.1 ^ 2 + e₁.2 ^ 2 := by
    simp [α, sq]
  have hpos : 0 < α e₁ := by
    rw [hαe₁]
    by_contra hle; push Not at hle
    have h1 : e₁.1 = 0 := by nlinarith [sq_nonneg e₁.1, sq_nonneg e₁.2]
    have h2 : e₁.2 = 0 := by nlinarith [sq_nonneg e₁.1, sq_nonneg e₁.2]
    exact he₁ (Prod.ext h1 h2)
  refine ⟨(α e₁)⁻¹ • α, ?_⟩
  simp [inv_mul_cancel₀ hpos.ne']

/-- Intermediate-value hitting lemma along the local stable manifold graph `ψ₀` via the
coordinate functional `ℓ ∘ P`. -/
lemma exists_time_eq_psi0_of_clm_ivt
    {v : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    {P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {r ρ : ℝ} {g : (ℝ × ℝ) → (ℝ × ℝ)} {e₁ : ℝ × ℝ}
    {ℓ : (ℝ × ℝ) →L[ℝ] ℝ} (hℓe₁ : ℓ e₁ = 1)
    (he₁_norm : ‖e₁‖ = 1) (hPe₁ : P e₁ = e₁) (hrange_P : ∀ z ∈ Set.range P, ∃ c : ℝ, z = c • e₁)
    (hPg : ∀ z, P (g z) = 0)
    (hset : {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
      y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
      (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ))
    {c : ℝ → ℝ × ℝ} {a b u_target : ℝ} (hab : a ≤ b)
    (hc_cont : ContinuousOn c (Icc a b))
    (hc_mem : ∀ t ∈ Icc a b,
      ∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
        y 0 = c t - p ∧ MapsTo y (Ici 0) (closedBall 0 r))
    (hu_abs : |u_target| ≤ ρ)
    (hbetween : (ℓ (P (c a - p)) ≤ u_target ∧ u_target ≤ ℓ (P (c b - p))) ∨
      (ℓ (P (c b - p)) ≤ u_target ∧ u_target ≤ ℓ (P (c a - p)))) :
    ∃ t₀ ∈ Icc a b, c t₀ = p + u_target • e₁ + g (u_target • e₁) := by
  let φ : ℝ → ℝ := fun t ↦ ℓ (P (c t - p))
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    (ℓ.comp P).continuous.comp_continuousOn (hc_cont.sub continuousOn_const)
  have hex : ∃ t₀ ∈ Icc a b, φ t₀ = u_target := by
    rcases hbetween with h1 | h2
    · exact intermediate_value_Icc hab hφ_cont h1
    · exact intermediate_value_Icc' hab hφ_cont h2
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hex
  obtain ⟨c₀, hc₀⟩ := hrange_P (P (c t₀ - p)) ⟨c t₀ - p, rfl⟩
  have hc₀_eq : c₀ = u_target := by
    have h1 := ht₀_eq; dsimp [φ] at h1
    rw [hc₀, map_smul, hℓe₁, smul_eq_mul, mul_one] at h1
    exact h1
  have hPt₀ : P (c t₀ - p) = u_target • e₁ := by rw [hc₀, hc₀_eq]
  have ht₀_sub : c t₀ - p ∈
      {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
        y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} := by
    refine ⟨hc_mem t₀ ht₀_mem, ?_⟩
    rw [hPt₀, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
    exact hu_abs
  rw [hset] at ht₀_sub
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := ht₀_sub
  have hz₀_u : z₀ = u_target • e₁ := by
    have h1 : P (c t₀ - p) = P (z₀ + g z₀) := congrArg P hz₀_eq.symm
    rw [hPt₀, map_add, hPg, add_zero] at h1
    obtain ⟨c', rfl⟩ := hrange_P z₀ hz₀_mem.1
    rw [map_smul, hPe₁] at h1
    exact h1.symm
  refine ⟨t₀, ht₀_mem, ?_⟩
  have h1 : c t₀ - p = u_target • e₁ + g (u_target • e₁) := by rw [← hz₀_eq, hz₀_u]
  calc c t₀ = p + (c t₀ - p) := by abel
    _ = p + u_target • e₁ + g (u_target • e₁) := by rw [h1]; abel

/-- Local `C¹` inverse-function reparameterization near `s = 1` and forward-hitting property
on `(0, uPos)` along the right branch of the local stable manifold. -/
lemma exists_right_local_flow_reparam
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v Ω)
    {p : ℝ × ℝ} (hpΩ : p ∈ Ω) (hp0 : v p = 0)
    {P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {r ρ ρ₁ : ℝ} {g : (ℝ × ℝ) → (ℝ × ℝ)} {e₁ : ℝ × ℝ}
    {ℓ : (ℝ × ℝ) →L[ℝ] ℝ} (hℓe₁ : ℓ e₁ = 1)
    (hball_Ω : closedBall p r ⊆ Ω)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ₁_pos : 0 < ρ₁) (hρ₁_le : ρ₁ ≤ ρ)
    (he₁_norm : ‖e₁‖ = 1) (hPe₁ : P e₁ = e₁) (hrange_P : ∀ z ∈ Set.range P, ∃ c : ℝ, z = c • e₁)
    (hPg : ∀ z, P (g z) = 0)
    (hset : {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
      y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
      (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ))
    (htend : ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) →
      MapsTo y (Ici 0) (closedBall 0 r) → Tendsto y atTop (𝓝 0))
    {ψ₀ : ℝ → ℝ × ℝ} (hψ₀_def : ψ₀ = fun u ↦ p + u • e₁ + g (u • e₁))
    (hψ₀_cd : ContDiffOn ℝ 1 ψ₀ (Ioo (-ρ₁) ρ₁))
    (hψ₀_inj : Function.Injective ψ₀)
    (hψ₀_deriv : ∀ u ∈ Ioo (-ρ₁) ρ₁, deriv ψ₀ u ≠ 0)
    (hψ₀_ball : ∀ u ∈ Icc (-ρ₁) ρ₁, ψ₀ u ∈ Metric.ball p (r / 2))
    (hqPosΩ : ψ₀ (ρ₁ / 2) ∈ Ω) :
    let uPos : ℝ := ρ₁ / 2
    let qPos : ℝ × ℝ := ψ₀ uPos
    let M : TopologicalSpace.Opens (ℝ × ℝ) := ⟨Ω, hΩ⟩
    let vM : (z : M) → TangentSpace 𝓘(ℝ, ℝ × ℝ) z := fun z ↦ v z.1
    let JPos : Set ℝ := maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩
    let γPos : ℝ → ℝ × ℝ := fun t ↦
      ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩ t : M) : ℝ × ℝ)
    ∃ τPos : ℝ → ℝ, ∃ ηPos : ℝ, 0 < ηPos ∧ ηPos < 1 / 2 ∧
      ContDiffOn ℝ 1 τPos (Ioo (1 - ηPos) (1 + ηPos)) ∧
      τPos 1 = 0 ∧
      deriv τPos 1 < 0 ∧
      (∀ s ∈ Ioo (1 - ηPos) (1 + ηPos), τPos s ∈ JPos ∧ ψ₀ (uPos * s) = γPos (τPos s)) ∧
      (∀ u ∈ Ioo 0 uPos, ∃ t ∈ Ioi (0 : ℝ), γPos t = ψ₀ u) := by
  intro uPos qPos M vM JPos γPos
  have huPos_pos : 0 < uPos := half_pos hρ₁_pos
  have he₁_ne : e₁ ≠ 0 := ne_of_apply_ne norm (by simp [he₁_norm])
  have hPψ₀ : ∀ u : ℝ, P (ψ₀ u - p) = u • e₁ := fun u ↦ by
    rw [hψ₀_def]
    have hsub : p + u • e₁ + g (u • e₁) - p = u • e₁ + g (u • e₁) := by abel
    rw [hsub, map_add, map_smul, hPe₁, hPg, add_zero]
  have hℓ_ψ₀ : ∀ u : ℝ, ℓ (P (ψ₀ u - p)) = u := fun u ↦ by
    rw [hPψ₀, map_smul, hℓe₁, smul_eq_mul, mul_one]
  have hqPos_ne : qPos ≠ p := fun hqp ↦ by
    have h0 : P (qPos - p) = 0 := by rw [hqp, sub_self, map_zero]
    rw [hPψ₀ uPos] at h0
    exact huPos_pos.ne' ((smul_eq_zero.mp h0).resolve_right he₁_ne)
  have hex_sol : ∀ u : ℝ, |u| ≤ ρ →
      ∃ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol v Ω (ψ₀ u) x ∧
        MapsTo (fun t ↦ x t - p) (Ici 0) (closedBall 0 r) ∧
        Tendsto x atTop (𝓝 p) := by
    intro u hu
    have hu_mem : u • e₁ + g (u • e₁) ∈
        (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ) := by
      refine ⟨u • e₁, ⟨⟨u • e₁, by rw [map_smul, hPe₁]⟩, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]; exact hu
    rw [← hset] at hu_mem
    obtain ⟨⟨y, hy_ic, hy0, hy_maps⟩, _⟩ := hu_mem
    refine ⟨fun t ↦ p + y t, ⟨by dsimp; rw [hy0, hψ₀_def]; abel_nf, fun t ht ↦ hball_Ω ?_,
      fun t ht ↦ ?_⟩, by simpa using hy_maps,
      by simpa using tendsto_const_nhds.add (htend y hy_ic hy_maps)⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp (hy_maps ht)
    · have hd := (hy_ic t ht).const_add p; simpa only [add_sub_cancel_left] using hd
  obtain ⟨xPos, hxPos_sol, hxPos_ball, hxPos_lim⟩ :=
    hex_sol uPos (by rw [abs_of_pos huPos_pos]; dsimp [uPos]; linarith)
  have hxPos_sol' : IsGlobalForwardODESol v Ω (xPos 0) xPos := hxPos_sol.apply_zero ▸ hxPos_sol
  obtain ⟨hIciPos, hEqPos⟩ := maximalCurve_open_eqOn_Ici_sm hΩ hv hxPos_sol'
  have hqPosM_eq : (⟨xPos 0, hxPos_sol'.mem_domain le_rfl⟩ : M) = ⟨qPos, hqPosΩ⟩ :=
    Subtype.ext hxPos_sol.apply_zero
  rw [hqPosM_eq] at hIciPos hEqPos
  have hγPos_lim : Tendsto γPos atTop (𝓝 p) :=
    hxPos_lim.congr'
      (Filter.eventually_of_mem (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ (hEqPos ht).symm)
  obtain ⟨hγPos_cd, hγPos_deriv⟩ := maximalCurve_open_contDiffOn_and_hasDerivAt hΩ hv hqPosΩ
  obtain ⟨hγPos_nep, hγPos_inj⟩ :=
    maximalCurve_open_ne_eq_and_injOn hΩ hv hqPosΩ hpΩ hp0 hqPos_ne hIciPos hγPos_lim
  have hJPos_open : IsOpen JPos := isOpen_maximalIntegralCurveInterval
  have h0JPos : (0 : ℝ) ∈ JPos := hIciPos le_rfl
  have hγPos0 : γPos 0 = qPos := congrArg Subtype.val maximalIntegralCurve_zero
  have hγPos_fwd_mem : ∀ t ≥ 0,
      ∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
        y 0 = γPos t - p ∧ MapsTo y (Ici 0) (closedBall 0 r) := fun t ht ↦ by
    refine ⟨fun s ↦ γPos (t + s) - p, ?_, by simp, fun s hs ↦ ?_⟩
    · intro s hs
      have hd :=
        (hγPos_deriv (t + s) (hIciPos (show 0 ≤ t + s by linarith [show 0 ≤ s from hs]))).scomp
          s ((hasDerivAt_id s).const_add t)
      change HasDerivWithinAt (fun s ↦ γPos (t + s) - p) (v (p + (γPos (t + s) - p))) (Ici 0) s
      dsimp [γPos, vM]
      simpa only [Function.comp_def, id_eq, mul_one, one_smul, add_sub_cancel] using
        (hd.sub_const p).hasDerivWithinAt (s := Ici 0)
    · have h1 : γPos (t + s) = xPos (t + s) :=
        hEqPos (show 0 ≤ t + s by linarith [show 0 ≤ s from hs])
      dsimp only; rw [h1]; exact hxPos_ball (show 0 ≤ t + s by linarith [show 0 ≤ s from hs])
  have hℓ_γPos_lim : Tendsto (fun t : ℝ ↦ ℓ (P (γPos t - p))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ ℓ (P (γPos t - p))) atTop (𝓝 (ℓ (P (p - p)))) :=
      (ℓ.comp P).continuous.continuousAt.tendsto.comp (hγPos_lim.sub tendsto_const_nhds)
    simpa using h0
  have hivt := @exists_time_eq_psi0_of_clm_ivt v p P r ρ g e₁ ℓ
    hℓe₁ he₁_norm hPe₁ hrange_P hPg hset
  have hhit_le : ∀ u ∈ Ioo 0 uPos, ∃ t ∈ Ioi (0 : ℝ), γPos t = ψ₀ u := by
    intro u hu
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hℓ_γPos_lim u hu.1
    let T : ℝ := max T₁ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hT_lt : ℓ (P (γPos T - p)) < u := by
      have hd := hT₁ T (le_max_left _ _); rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := hivt (c := γPos) (u_target := u) hT_pos.le
      (hγPos_cd.continuousOn.mono fun t ht ↦ hIciPos ht.1)
      (fun t ht ↦ hγPos_fwd_mem t ht.1)
      (by rw [abs_of_pos hu.1]; exact hu.2.le.trans ((half_le_self hρ₁_pos.le).trans hρ₁_le))
      (Or.inr ⟨hT_lt.le, by rw [hγPos0, hℓ_ψ₀]; exact hu.2.le⟩)
    refine ⟨t₁, lt_of_le_of_ne ht₁_mem.1 fun h0 ↦ ?_, ht₁_eq.trans (congrFun hψ₀_def u).symm⟩
    rw [← h0, hγPos0] at ht₁_eq
    exact hu.2.ne' (hψ₀_inj (ht₁_eq.trans (congrFun hψ₀_def u).symm))
  have hhit_ge : ∀ u ∈ Ioo uPos ρ₁, ∃ s ∈ Ioi (0 : ℝ), γPos (-s) = ψ₀ u := by
    intro u hu
    have hu_pos : 0 < u := huPos_pos.trans hu.1
    obtain ⟨x_u, hxu_sol, hxu_ball, hxu_lim⟩ :=
      hex_sol u (by rw [abs_of_pos hu_pos]; linarith [hu.2])
    have hlim : Tendsto (fun t : ℝ ↦ ℓ (P (x_u t - p))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t ↦ ℓ (P (x_u t - p))) atTop (𝓝 (ℓ (P (p - p)))) :=
        (ℓ.comp P).continuous.continuousAt.tendsto.comp (hxu_lim.sub tendsto_const_nhds)
      simpa using h0
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim uPos huPos_pos
    let T : ℝ := max T₁ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hT_lt : ℓ (P (x_u T - p)) < uPos := by
      have hd := hT₁ T (le_max_left _ _); rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := hivt (c := x_u) (u_target := uPos) hT_pos.le
      (hxu_sol.continuousOn.mono Icc_subset_Ici_self)
      (fun t ht ↦ ⟨fun s ↦ x_u (t + s) - p, fun s hs ↦ by
        have hd := ((hxu_sol.hasDerivWithinAt (add_nonneg ht.1 hs)).scomp s
          ((hasDerivAt_id s).const_add t).hasDerivWithinAt
          (fun (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) ↦ add_nonneg ht.1 hx))
        simpa only [Function.comp_def, id_eq, one_smul, add_sub_cancel] using hd.sub_const p,
        by simp, fun s hs ↦ hxu_ball (add_nonneg ht.1 hs)⟩)
      (by rw [abs_of_pos huPos_pos]; exact (half_le_self hρ₁_pos.le).trans hρ₁_le)
      (Or.inr ⟨hT_lt.le, by rw [hxu_sol.apply_zero, hℓ_ψ₀]; exact hu.1.le⟩)
    have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_mem.1 fun h0 ↦ by
      rw [← h0, hxu_sol.apply_zero] at hs₁_eq
      exact hu.1.ne (hψ₀_inj (hs₁_eq.trans (congrFun hψ₀_def uPos).symm).symm)
    have hxu_sol' : IsGlobalForwardODESol v Ω (x_u 0) x_u := hxu_sol.apply_zero ▸ hxu_sol
    obtain ⟨hIciu, hEqu⟩ := maximalCurve_open_eqOn_Ici_sm hΩ hv hxu_sol'
    have hψuΩ : ψ₀ u ∈ Ω := by rw [← hxu_sol.apply_zero]; exact hxu_sol'.mem_domain le_rfl
    have hψuM_eq : (⟨x_u 0, hxu_sol'.mem_domain le_rfl⟩ : M) = ⟨ψ₀ u, hψuΩ⟩ :=
      Subtype.ext hxu_sol.apply_zero
    rw [hψuM_eq] at hIciu hEqu
    have hvM : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
        (fun z : M ↦ (⟨z, vM z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) :=
      contMDiff_openSubmanifold_field_sm hΩ hv
    have hcurve_s₁ : maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨ψ₀ u, hψuΩ⟩ s₁ =
        ⟨qPos, hqPosΩ⟩ :=
      Subtype.ext ((hEqu hs₁_pos.le).trans (hs₁_eq.trans (congrFun hψ₀_def uPos).symm))
    have hback := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨ψ₀ u, hψuΩ⟩)
      (t := s₁) (s := -s₁) hvM (hIciu hs₁_pos.le)
      (by simpa only [add_neg_cancel] using hIciu le_rfl)
    rw [add_neg_cancel, maximalIntegralCurve_zero, hcurve_s₁] at hback
    exact ⟨s₁, hs₁_pos, congrArg Subtype.val hback.symm⟩
  have hvqPos_ne : v qPos ≠ 0 := fun hvq0 ↦ by
    have hq_sol : IsGlobalForwardODESol v Ω ((fun _ : ℝ ↦ qPos) 0) (fun _ : ℝ ↦ qPos) :=
      ⟨rfl, fun _ _ ↦ hqPosΩ, fun t _ ↦ by
        simpa [hvq0] using hasDerivWithinAt_const t (Ici (0 : ℝ)) qPos⟩
    obtain ⟨_, hq_eq⟩ := maximalCurve_open_eqOn_Ici_sm (x := fun _ : ℝ ↦ qPos) hΩ hv hq_sol
    have hconst_lim : Tendsto (fun _ : ℝ ↦ qPos) atTop (𝓝 p) :=
      hγPos_lim.congr' (Filter.eventually_of_mem (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ hq_eq ht)
    exact hqPos_ne (tendsto_nhds_unique tendsto_const_nhds hconst_lim)
  have hd0 : HasDerivAt γPos (deriv γPos 0) 0 := by
    have h := hγPos_deriv 0 h0JPos
    change HasDerivAt γPos _ 0 at h
    exact h.deriv ▸ h
  have hw₀_ne : deriv γPos 0 ≠ 0 := by
    have h := hγPos_deriv 0 h0JPos
    change HasDerivAt γPos (v (γPos 0)) 0 at h
    rw [h.deriv, hγPos0]; exact hvqPos_ne
  let w₀ : ℝ × ℝ := deriv γPos 0
  obtain ⟨π, hπ_w₀⟩ := exists_coordFunctional_eq_one hw₀_ne
  have hπγ_at0 : ContDiffAt ℝ 1 (π ∘ γPos) 0 :=
    (π.contDiff.comp_contDiffOn hγPos_cd).contDiffAt (hJPos_open.mem_nhds h0JPos)
  have hπγ_deriv0 : HasDerivAt (π ∘ γPos) 1 0 := by
    simpa [w₀, hπ_w₀] using π.hasFDerivAt.comp_hasDerivAt 0 hd0
  let e_lin : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  have hπγ_fderiv0 : HasFDerivAt (π ∘ γPos) (e_lin : ℝ →L[ℝ] ℝ) 0 := by
    convert hasDerivAt_iff_hasFDerivAt.mp hπγ_deriv0 using 1
    ext; simp [e_lin]
  let φ : OpenPartialHomeomorph ℝ ℝ :=
    hπγ_at0.toOpenPartialHomeomorph (π ∘ γPos) hπγ_fderiv0 one_ne_zero
  have h0_src : (0 : ℝ) ∈ φ.source :=
    hπγ_at0.mem_toOpenPartialHomeomorph_source hπγ_fderiv0 one_ne_zero
  have hφ0_tgt : φ 0 ∈ φ.target :=
    hπγ_at0.image_mem_toOpenPartialHomeomorph_target hπγ_fderiv0 one_ne_zero
  have hφ_symm_nhds : ∀ᶠ y in 𝓝 (φ 0), ContDiffAt ℝ 1 φ.symm y :=
    (hπγ_at0.to_localInverse hπγ_fderiv0 one_ne_zero).eventually (by simp)
  have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ),
      t ∈ φ.source ∧ t ∈ JPos ∧ ‖γPos t - p‖ < r ∧ ‖P (γPos t - p)‖ < ρ₁ :=
    Filter.inter_mem (φ.open_source.mem_nhds h0_src)
      (Filter.inter_mem (hJPos_open.mem_nhds h0JPos)
        (Filter.inter_mem
          ((((hγPos_cd.continuousOn.continuousAt (hJPos_open.mem_nhds h0JPos)).sub
            continuousAt_const).norm).eventually (gt_mem_nhds (by
              change ‖γPos 0 - p‖ < r
              rw [hγPos0, ← dist_eq_norm]
              exact (hψ₀_ball uPos ⟨by dsimp [uPos]; linarith, by dsimp [uPos]; linarith⟩).trans_le
                (half_le_self hr.le))))
          (((P.continuous.continuousAt.comp ((hγPos_cd.continuousOn.continuousAt
            (hJPos_open.mem_nhds h0JPos)).sub continuousAt_const)).norm).eventually
            (gt_mem_nhds (by
              change ‖P (γPos 0 - p)‖ < ρ₁
              rw [hγPos0, hPψ₀ uPos, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one,
                abs_of_pos huPos_pos]; dsimp [uPos]; linarith)))))
  obtain ⟨δ_t, hδ_t_pos, hδ_t_ball⟩ := Metric.mem_nhds_iff.mp hev_t
  let dt : ℝ := δ_t / 2
  have hdt_pos : 0 < dt := half_pos hδ_t_pos
  have hdt_prop : ∀ t ∈ Icc (-dt) dt,
      t ∈ φ.source ∧ t ∈ JPos ∧ ‖γPos t - p‖ < r ∧ ‖P (γPos t - p)‖ < ρ₁ := fun t ht ↦
    hδ_t_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by dsimp [dt] at ht; linarith [ht.1], by dsimp [dt] at ht; linarith [ht.2]⟩)
  have hγPos_dt_mem : ∀ t ∈ Icc (-dt) dt,
      ∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
        y 0 = γPos t - p ∧ MapsTo y (Ici 0) (closedBall 0 r) := fun t ht ↦ by
    refine ⟨fun s ↦ γPos (t + s) - p, ?_, by simp, fun s hs ↦ ?_⟩
    · intro s hs
      have hts_mem : t + s ∈ JPos :=
        ordConnected_maximalIntegralCurveInterval.out (hdt_prop t ht).2.1
          (hIciPos (le_max_left 0 (t + s)))
          ⟨by linarith [show 0 ≤ s from hs], le_max_right 0 (t + s)⟩
      have hd := (hγPos_deriv (t + s) hts_mem).scomp s ((hasDerivAt_id s).const_add t)
      change HasDerivAt (fun x ↦ γPos (t + x)) (1 • v (γPos (t + s))) s at hd
      simpa only [id_eq, one_smul, add_sub_cancel] using
        (hd.sub_const p).hasDerivWithinAt (s := Ici 0)
    · rcases le_or_gt (t + s) 0 with hle0 | hgt0
      · dsimp only; rw [Metric.mem_closedBall, dist_zero_right]
        exact (hdt_prop (t + s)
          ⟨by linarith [ht.1, show 0 ≤ s from hs], hle0.trans hdt_pos.le⟩).2.2.1.le
      · have hEq_ts : γPos (t + s) = xPos (t + s) := hEqPos hgt0.le
        dsimp only; rw [hEq_ts]; exact hxPos_ball hgt0.le
  have hγPos_dt_psi : ∀ t ∈ Icc (-dt) dt, ∃ u : ℝ, |u| < ρ₁ ∧ γPos t = ψ₀ u := fun t ht ↦ by
    obtain ⟨c, hc⟩ := hrange_P (P (γPos t - p)) ⟨γPos t - p, rfl⟩
    have hc_lt : |c| < ρ₁ := by
      have h1 := (hdt_prop t ht).2.2.2
      rwa [hc, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one] at h1
    have hmem : γPos t - p ∈
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} :=
      ⟨hγPos_dt_mem t ht, (hdt_prop t ht).2.2.2.le.trans hρ₁_le⟩
    rw [hset] at hmem
    obtain ⟨z, hz_mem, hz_eq⟩ := hmem
    have hzc : z = c • e₁ := by
      have h1 : P (γPos t - p) = P (z + g z) := congrArg P hz_eq.symm
      rw [hc, map_add, hPg, add_zero] at h1
      obtain ⟨c', rfl⟩ := hrange_P z hz_mem.1
      rw [map_smul, hPe₁] at h1; exact h1.symm
    refine ⟨c, hc_lt, ?_⟩
    rw [hψ₀_def]; calc γPos t = p + (γPos t - p) := by abel
      _ = p + c • e₁ + g (c • e₁) := by rw [← hz_eq, hzc]; abel_nf
  obtain ⟨c_hi, hchi_lt_ρ₁, hγdt_eq⟩ := hγPos_dt_psi dt ⟨by linarith, le_rfl⟩
  obtain ⟨c_lo, hclo_lt_ρ₁, hγndt_eq⟩ := hγPos_dt_psi (-dt) ⟨le_rfl, by linarith⟩
  have hg0 : g 0 = 0 := by
    have h0mem : (0 : ℝ × ℝ) ∈ {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
        IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
        y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} :=
      ⟨⟨fun _ ↦ 0, fun t _ ↦ by simpa [hp0] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ × ℝ),
        rfl, fun _ _ ↦ Metric.mem_closedBall_self hr.le⟩, by simp [hρ.le]⟩
    rw [hset] at h0mem
    obtain ⟨_, ⟨⟨c, rfl⟩, _⟩, hzg⟩ := h0mem
    obtain ⟨k, hk⟩ := hrange_P (P c) ⟨c, rfl⟩
    have hPc0 : P c = 0 := by
      have hP0 : P (P c + g (P c)) = 0 := by simpa only [map_zero] using congrArg P hzg
      rw [map_add, hPg, add_zero, hk, map_smul, hPe₁] at hP0
      rwa [hk]
    simpa [hPc0] using hzg
  have hchi_pos : 0 < c_hi := by
    by_contra hle; push Not at hle
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hivt (c := γPos) (u_target := 0) hdt_pos.le
      (hγPos_cd.continuousOn.mono fun t ht ↦ (hdt_prop t ⟨by linarith [ht.1], ht.2⟩).2.1)
      (fun t ht ↦ hγPos_dt_mem t ⟨by linarith [ht.1], ht.2⟩) (by rw [abs_zero]; exact hρ.le)
      (Or.inr ⟨by rw [hγdt_eq, hℓ_ψ₀]; exact hle, by rw [hγPos0, hℓ_ψ₀]; exact huPos_pos.le⟩)
    exact hγPos_nep t₀ (hIciPos ht₀_mem.1) (ht₀_eq.trans (by simp [hg0]))
  have hchi_lt : c_hi < uPos := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith [hγPos_inj h0JPos (hdt_prop dt ⟨by linarith, le_rfl⟩).2.1
        (hγPos0.trans hγdt_eq.symm)]
    · obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hℓ_γPos_lim uPos huPos_pos
      let T : ℝ := max T₁ (dt + 1)
      have hT_lt : ℓ (P (γPos T - p)) < uPos := by
        have hd := hT₁ T (le_max_left _ _); rw [Real.dist_eq, sub_zero] at hd
        exact (le_abs_self _).trans_lt hd
      obtain ⟨t', ht'_mem, ht'_eq⟩ := hivt (c := γPos) (u_target := uPos)
        (by linarith [le_max_right T₁ (dt + 1)] : dt ≤ T)
        (hγPos_cd.continuousOn.mono fun t ht ↦ hIciPos (le_trans hdt_pos.le ht.1))
        (fun t ht ↦ hγPos_fwd_mem t (le_trans hdt_pos.le ht.1))
        (by rw [abs_of_pos huPos_pos]; exact (half_le_self hρ₁_pos.le).trans hρ₁_le)
        (Or.inr ⟨hT_lt.le, by rw [hγdt_eq, hℓ_ψ₀]; exact hgt.le⟩)
      have ht'0 := hγPos_inj (hIciPos (le_trans hdt_pos.le ht'_mem.1)) h0JPos
        ((ht'_eq.trans (congrFun hψ₀_def uPos).symm).trans hγPos0.symm)
      rw [ht'0] at ht'_mem; linarith [ht'_mem.1, hdt_pos]
  have hclo_gt : uPos < c_lo := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [hγPos_inj h0JPos (hdt_prop (-dt) ⟨le_rfl, by linarith⟩).2.1
        (hγPos0.trans hγndt_eq.symm)]
    · rcases le_or_gt c_lo 0 with hle0 | hgt0
      · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hivt (c := γPos) (u_target := 0) (by linarith : -dt ≤ 0)
          (hγPos_cd.continuousOn.mono fun t ht ↦ (hdt_prop t ⟨ht.1, ht.2.trans hdt_pos.le⟩).2.1)
          (fun t ht ↦ hγPos_dt_mem t ⟨ht.1, ht.2.trans hdt_pos.le⟩) (by rw [abs_zero]; exact hρ.le)
          (Or.inl ⟨by rw [hγndt_eq, hℓ_ψ₀]; exact hle0, by rw [hγPos0, hℓ_ψ₀]; exact huPos_pos.le⟩)
        exact hγPos_nep t₀ (hdt_prop t₀ ⟨ht₀_mem.1, ht₀_mem.2.trans hdt_pos.le⟩).2.1
          (ht₀_eq.trans (by simp [hg0]))
      · obtain ⟨t₁, ht₁_pos, ht₁_eq⟩ := hhit_le c_lo ⟨hgt0, hlt⟩
        have ht₁_eq_ndt := hγPos_inj (hIciPos ht₁_pos.le) (hdt_prop (-dt) ⟨le_rfl, by linarith⟩).2.1
          (ht₁_eq.trans hγndt_eq.symm)
        linarith [ht₁_pos.out]
  let W : Set ℝ := φ.target ∩ {y : ℝ | ContDiffAt ℝ 1 φ.symm y} ∩ φ.symm ⁻¹' Ioo (-dt) dt
  have hW_nhds : W ∈ 𝓝 (φ 0) :=
    Filter.inter_mem (Filter.inter_mem (φ.open_target.mem_nhds hφ0_tgt) hφ_symm_nhds)
      ((φ.symm.continuousAt hφ0_tgt).preimage_mem_nhds
        (by rw [φ.left_inv h0_src]; exact Ioo_mem_nhds (by linarith) hdt_pos))
  have hπψ1 : π (ψ₀ (uPos * 1)) = φ 0 := by
    rw [mul_one, hπγ_at0.toOpenPartialHomeomorph_coe, Function.comp_apply, hγPos0]
  have hπψ_cont : ContinuousAt (fun s : ℝ ↦ π (ψ₀ (uPos * s))) 1 :=
    π.continuous.continuousAt.comp ((hψ₀_cd.continuousOn.continuousAt (by
      rw [mul_one]
      exact Ioo_mem_nhds (by dsimp [uPos]; linarith) (by dsimp [uPos]; linarith))).comp
      (continuousAt_const.mul continuousAt_id))
  obtain ⟨δ_s, hδ_s_pos, hδ_s_sub⟩ :=
    Metric.mem_nhds_iff.mp (hπψ_cont.preimage_mem_nhds (hπψ1 ▸ hW_nhds))
  let ηPos : ℝ :=
    min (1 / 4) (min (δ_s / 2) (min ((uPos - c_hi) / (2 * uPos)) ((c_lo - uPos) / (2 * uPos))))
  have hηPos_pos : 0 < ηPos := lt_min (by norm_num) (lt_min (half_pos hδ_s_pos)
    (lt_min (div_pos (sub_pos.mpr hchi_lt) (by positivity))
      (div_pos (sub_pos.mpr hclo_gt) (by positivity))))
  let τPos : ℝ → ℝ := fun s ↦ φ.symm (π (ψ₀ (uPos * s)))
  have hτPos_mem_W : ∀ s ∈ Ioo (1 - ηPos) (1 + ηPos), π (ψ₀ (uPos * s)) ∈ W := fun s hs ↦ by
    apply hδ_s_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : ηPos ≤ δ_s / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hτPos_u_range : ∀ s ∈ Ioo (1 - ηPos) (1 + ηPos), uPos * s ∈ Ioo c_hi c_lo := fun s hs ↦ by
    have hη_le1 : ηPos ≤ (uPos - c_hi) / (2 * uPos) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hη_le2 : ηPos ≤ (c_lo - uPos) / (2 * uPos) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : uPos * ηPos ≤ (uPos - c_hi) / 2 :=
      (mul_le_mul_of_nonneg_left hη_le1 huPos_pos.le).trans_eq (by field_simp [huPos_pos.ne'])
    have h2 : uPos * ηPos ≤ (c_lo - uPos) / 2 :=
      (mul_le_mul_of_nonneg_left hη_le2 huPos_pos.le).trans_eq (by field_simp [huPos_pos.ne'])
    exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hτPos_cd : ContDiffOn ℝ 1 τPos (Ioo (1 - ηPos) (1 + ηPos)) := fun s hs ↦ by
    have hu_rng := hτPos_u_range s hs
    have hu_mem : uPos * s ∈ Ioo (-ρ₁) ρ₁ :=
      ⟨by linarith [hu_rng.1, hchi_pos], by linarith [hu_rng.2, (abs_lt.mp hclo_lt_ρ₁).2]⟩
    exact ((hτPos_mem_W s hs).1.2.comp s (π.contDiff.contDiffAt.comp s
      ((hψ₀_cd.contDiffAt (Ioo_mem_nhds hu_mem.1 hu_mem.2)).comp s
        (contDiff_const.mul contDiff_id).contDiffAt))).contDiffWithinAt
  have hτPos1 : τPos 1 = 0 := by dsimp [τPos]; rw [hπψ1, φ.left_inv h0_src]
  have hτPos_eq : ∀ s ∈ Ioo (1 - ηPos) (1 + ηPos), τPos s ∈ JPos ∧ ψ₀ (uPos * s) = γPos (τPos s) :=
    fun s hs ↦ by
    have hW := hτPos_mem_W s hs
    refine ⟨(hdt_prop (τPos s) ⟨hW.2.1.le, hW.2.2.le⟩).2.1, ?_⟩
    let u : ℝ := uPos * s
    have hu_rng : u ∈ Ioo c_hi c_lo := hτPos_u_range s hs
    have hex_tu : ∃ t_u ∈ Ioo (-dt) dt, γPos t_u = ψ₀ u := by
      rcases lt_trichotomy u uPos with hlt | heq | hgt
      · obtain ⟨t', ht'_mem, ht'_eq⟩ := hivt (c := γPos) hdt_pos.le
          (hγPos_cd.continuousOn.mono fun t ht ↦ (hdt_prop t ⟨by linarith [ht.1], ht.2⟩).2.1)
          (fun t ht ↦ hγPos_dt_mem t ⟨by linarith [ht.1], ht.2⟩)
          (by
            rw [abs_of_pos (hchi_pos.trans hu_rng.1)]
            linarith [hu_rng.2, (abs_lt.mp hclo_lt_ρ₁).2])
          (Or.inr ⟨by rw [hγdt_eq, hℓ_ψ₀]; exact hu_rng.1.le,
            by rw [hγPos0, hℓ_ψ₀]; exact hlt.le⟩)
        have ht'_eq' : γPos t' = ψ₀ u := ht'_eq.trans (congrFun hψ₀_def u).symm
        have hdt_ne : t' ≠ dt := fun h ↦ by
          rw [h, hγdt_eq] at ht'_eq'
          exact hu_rng.1.ne' (hψ₀_inj ht'_eq'.symm)
        have h0_ne : t' ≠ 0 := fun h ↦ by
          rw [h, hγPos0] at ht'_eq'
          exact hlt.ne (hψ₀_inj ht'_eq'.symm)
        exact ⟨t', ⟨by linarith [ht'_mem.1, hdt_pos],
          lt_of_le_of_ne ht'_mem.2 hdt_ne⟩, ht'_eq'⟩
      · exact ⟨0, ⟨by linarith, hdt_pos⟩, heq ▸ hγPos0⟩
      · obtain ⟨t', ht'_mem, ht'_eq⟩ := hivt (c := γPos) (by linarith : -dt ≤ 0)
          (hγPos_cd.continuousOn.mono fun t ht ↦ (hdt_prop t ⟨ht.1, ht.2.trans hdt_pos.le⟩).2.1)
          (fun t ht ↦ hγPos_dt_mem t ⟨ht.1, ht.2.trans hdt_pos.le⟩)
          (by rw [abs_of_pos (huPos_pos.trans hgt)]; linarith [hu_rng.2, (abs_lt.mp hclo_lt_ρ₁).2])
          (Or.inr ⟨by rw [hγPos0, hℓ_ψ₀]; exact hgt.le,
            by rw [hγndt_eq, hℓ_ψ₀]; exact hu_rng.2.le⟩)
        have ht'_eq' : γPos t' = ψ₀ u := ht'_eq.trans (congrFun hψ₀_def u).symm
        have hndt_ne : t' ≠ -dt := fun h ↦ by
          rw [h, hγndt_eq] at ht'_eq'
          exact hu_rng.2.ne (hψ₀_inj ht'_eq'.symm)
        have h0_ne : t' ≠ 0 := fun h ↦ by
          rw [h, hγPos0] at ht'_eq'
          exact hgt.ne' (hψ₀_inj ht'_eq'.symm)
        exact ⟨t', ⟨lt_of_le_of_ne ht'_mem.1 hndt_ne.symm,
          (lt_of_le_of_ne ht'_mem.2 h0_ne).trans hdt_pos⟩, ht'_eq'⟩
    obtain ⟨t_u, ht_u_dt, ht_u_eq⟩ := hex_tu
    have hφ_tu : φ t_u = π (ψ₀ u) := by
      rw [hπγ_at0.toOpenPartialHomeomorph_coe, Function.comp_apply, ht_u_eq]
    have hτ_eq : τPos s = t_u := by
      dsimp [τPos, u]; rw [← hφ_tu, φ.left_inv (hdt_prop t_u ⟨ht_u_dt.1.le, ht_u_dt.2.le⟩).1]
    rw [hτ_eq]; exact ht_u_eq.symm
  have h1_mem : (1 : ℝ) ∈ Ioo (1 - ηPos) (1 + ηPos) := ⟨by linarith, by linarith⟩
  have hτPos_diff1 : HasDerivAt τPos (deriv τPos 1) 1 :=
    ((hτPos_cd.contDiffAt (Ioo_mem_nhds h1_mem.1 h1_mem.2)).differentiableAt one_ne_zero).hasDerivAt
  have hτPos_ne1 : deriv τPos 1 ≠ 0 := fun hd0 ↦ by
    have hcomp_eq : (fun s ↦ γPos (τPos s)) =ᶠ[𝓝 (1 : ℝ)] (fun s ↦ ψ₀ (uPos * s)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds h1_mem.1 h1_mem.2) fun s hs ↦ (hτPos_eq s hs).2.symm
    have hγ_at_τ1 : HasDerivAt γPos (deriv γPos (τPos 1)) (τPos 1) := by
      rw [hτPos1]
      exact ((hγPos_cd.contDiffAt (hJPos_open.mem_nhds h0JPos)).differentiableAt
        one_ne_zero).hasDerivAt
    have hlhs : HasDerivAt (fun s ↦ γPos (τPos s)) (deriv τPos 1 • deriv γPos 0) 1 := by
      have h1 := hγ_at_τ1.scomp (1 : ℝ) hτPos_diff1
      rw [hτPos1] at h1
      simpa only [Function.comp_def] using h1
    have huPos_mem : uPos ∈ Ioo (-ρ₁) ρ₁ := ⟨by dsimp [uPos]; linarith, by dsimp [uPos]; linarith⟩
    have hrhs : HasDerivAt (fun s ↦ ψ₀ (uPos * s)) (uPos • deriv ψ₀ uPos) 1 := by
      have hψ_at : HasDerivAt ψ₀ (deriv ψ₀ (uPos * (1 : ℝ))) (uPos * (1 : ℝ)) := by
        rw [mul_one]
        exact ((hψ₀_cd.contDiffAt (Ioo_mem_nhds huPos_mem.1 huPos_mem.2)).differentiableAt
          one_ne_zero).hasDerivAt
      have h := hψ_at.scomp (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).const_mul uPos)
      rw [mul_one] at h
      simpa only [Function.comp_def, smul_eq_mul] using h
    have heq_d := (hlhs.congr_of_eventuallyEq hcomp_eq.symm).unique hrhs
    rw [hd0, zero_smul] at heq_d
    exact (smul_ne_zero huPos_pos.ne' (hψ₀_deriv uPos huPos_mem)) heq_d.symm
  have hτPos_nonpos : deriv τPos 1 ≤ 0 := by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hτPos_diff1).mono_left
      (nhdsWithin_mono (1 : ℝ) fun x (hx : x ∈ Ioi (1 : ℝ)) ↦ ne_of_gt hx)) ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 1 + ηPos)] with s hs
    rw [slope_def_field, hτPos1, sub_zero]
    have hγτ := (hτPos_eq s ⟨by linarith [hs.1], hs.2⟩).2
    have hτ_le0 : τPos s ≤ 0 := by
      by_contra hgt0; push Not at hgt0
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hℓ_γPos_lim uPos huPos_pos
      let T : ℝ := max T₁ (τPos s + 1)
      have hT_lt : ℓ (P (γPos T - p)) < uPos := by
        have hd := hT₁ T (le_max_left _ _); rw [Real.dist_eq, sub_zero] at hd
        exact (le_abs_self _).trans_lt hd
      dsimp only [γPos, vM] at hγτ hγPos_fwd_mem
      obtain ⟨t', ht'_mem, ht'_eq⟩ := hivt (by linarith [le_max_right T₁ (τPos s + 1)] : τPos s ≤ T)
        (hγPos_cd.continuousOn.mono fun t ht ↦ hIciPos (show 0 ≤ t by linarith [ht.1, hgt0]))
        (fun t ht ↦ hγPos_fwd_mem t (by linarith [ht.1, hgt0]))
        (by rw [abs_of_pos huPos_pos]; dsimp [uPos]; linarith)
        (Or.inr ⟨hT_lt.le, by rw [← hγτ, hℓ_ψ₀]; nlinarith [hs.1]⟩)
      dsimp only [γPos, vM, qPos, uPos] at hγPos0
      have ht'0 := hγPos_inj (hIciPos (show 0 ≤ t' by linarith [ht'_mem.1, hgt0])) h0JPos
        ((ht'_eq.trans (congrFun hψ₀_def.symm uPos)).trans hγPos0.symm)
      linarith [ht'_mem.1]
    exact div_nonpos_of_nonpos_of_nonneg hτ_le0 (sub_nonneg.mpr hs.1.le)
  exact ⟨τPos, ηPos, hηPos_pos, (min_le_left _ _).trans_lt (by norm_num), hτPos_cd, hτPos1,
    lt_of_le_of_ne hτPos_nonpos hτPos_ne1, hτPos_eq, hhit_le⟩

/-- Reflected local `C¹` inverse-function reparameterization near `s = -1` and forward-hitting
property on `(-uPos, 0)` along the left branch of the local stable manifold. -/
lemma exists_left_local_flow_reparam
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v Ω)
    {p : ℝ × ℝ} (hpΩ : p ∈ Ω) (hp0 : v p = 0)
    {P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {r ρ ρ₁ : ℝ} {g : (ℝ × ℝ) → (ℝ × ℝ)} {e₁ : ℝ × ℝ}
    {ℓ : (ℝ × ℝ) →L[ℝ] ℝ} (hℓe₁ : ℓ e₁ = 1)
    (hball_Ω : closedBall p r ⊆ Ω)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ₁_pos : 0 < ρ₁) (hρ₁_le : ρ₁ ≤ ρ)
    (he₁_norm : ‖e₁‖ = 1) (hPe₁ : P e₁ = e₁) (hrange_P : ∀ z ∈ Set.range P, ∃ c : ℝ, z = c • e₁)
    (hPg : ∀ z, P (g z) = 0)
    (hset : {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
      y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
      (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ))
    (htend : ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) →
      MapsTo y (Ici 0) (closedBall 0 r) → Tendsto y atTop (𝓝 0))
    {ψ₀ : ℝ → ℝ × ℝ} (hψ₀_def : ψ₀ = fun u ↦ p + u • e₁ + g (u • e₁))
    (hψ₀_cd : ContDiffOn ℝ 1 ψ₀ (Ioo (-ρ₁) ρ₁))
    (hψ₀_inj : Function.Injective ψ₀)
    (hψ₀_deriv : ∀ u ∈ Ioo (-ρ₁) ρ₁, deriv ψ₀ u ≠ 0)
    (hψ₀_ball : ∀ u ∈ Icc (-ρ₁) ρ₁, ψ₀ u ∈ Metric.ball p (r / 2))
    (hqNegΩ : ψ₀ (-ρ₁ / 2) ∈ Ω) :
    let uPos : ℝ := ρ₁ / 2
    let qNeg : ℝ × ℝ := ψ₀ (-ρ₁ / 2)
    let M : TopologicalSpace.Opens (ℝ × ℝ) := ⟨Ω, hΩ⟩
    let vM : (z : M) → TangentSpace 𝓘(ℝ, ℝ × ℝ) z := fun z ↦ v z.1
    let JNeg : Set ℝ := maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩
    let γNeg : ℝ → ℝ × ℝ := fun t ↦
      ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩ t : M) : ℝ × ℝ)
    ∃ τNeg : ℝ → ℝ, ∃ ηNeg : ℝ, 0 < ηNeg ∧ ηNeg < 1 / 2 ∧
      ContDiffOn ℝ 1 τNeg (Ioo (-1 - ηNeg) (-1 + ηNeg)) ∧
      τNeg (-1) = 0 ∧
      0 < deriv τNeg (-1) ∧
      (∀ s ∈ Ioo (-1 - ηNeg) (-1 + ηNeg), τNeg s ∈ JNeg ∧ ψ₀ (uPos * s) = γNeg (τNeg s)) ∧
      (∀ u ∈ Ioo (-uPos) 0, ∃ t ∈ Ioi (0 : ℝ), γNeg t = ψ₀ u) := by
  intro uPos qNeg M vM JNeg γNeg
  let ψ_neg : ℝ → ℝ × ℝ := fun u ↦ ψ₀ (-u)
  have hψ_neg_def : ψ_neg = fun u ↦ p + u • (-e₁) + g (u • (-e₁)) := by
    funext u; simp [ψ_neg, hψ₀_def, neg_smul]
  have hψ_neg_cd : ContDiffOn ℝ 1 ψ_neg (Ioo (-ρ₁) ρ₁) :=
    hψ₀_cd.comp contDiff_neg.contDiffOn fun u hu ↦
      ⟨by simp at hu ⊢; linarith, by simp at hu ⊢; linarith⟩
  have hψ_neg_deriv : ∀ u ∈ Ioo (-ρ₁) ρ₁, deriv ψ_neg u ≠ 0 := fun u hu ↦ by
    have hu' : -u ∈ Ioo (-ρ₁) ρ₁ := ⟨by simp at hu ⊢; linarith, by simp at hu ⊢; linarith⟩
    have hat :=
      ((hψ₀_cd.contDiffAt (Ioo_mem_nhds hu'.1 hu'.2)).differentiableAt one_ne_zero).hasDerivAt
    have hcomp : HasDerivAt (ψ₀ ∘ Neg.neg) ((-1 : ℝ) • deriv ψ₀ (-u)) u :=
      hat.scomp u (hasDerivAt_neg u)
    rw [show deriv ψ_neg u = deriv (ψ₀ ∘ Neg.neg) u from rfl, hcomp.deriv]
    simp [hψ₀_deriv (-u) hu']
  have hq_neg_eq : ψ_neg (ρ₁ / 2) = qNeg := by dsimp [ψ_neg, qNeg]; congr 1; ring
  have hq_neg_Ω : ψ_neg (ρ₁ / 2) ∈ Ω := hq_neg_eq ▸ hqNegΩ
  obtain ⟨τ_neg, ηNeg, hηNeg_pos, hηNeg_lt, hτ_cd, hτ1, hτ'1, hτ_eq, hhit⟩ :=
    exists_right_local_flow_reparam hΩ hv hpΩ hp0 (by simp [hℓe₁] : (-ℓ) (-e₁) = 1)
      hball_Ω hr hρ hρ₁_pos hρ₁_le
      (by simp [he₁_norm]) (by simp [hPe₁])
      (fun z hz ↦ let ⟨c, hc⟩ := hrange_P z hz; ⟨-c, by simp [hc]⟩)
      hPg hset htend hψ_neg_def hψ_neg_cd (hψ₀_inj.comp neg_injective) hψ_neg_deriv
      (fun u hu ↦ hψ₀_ball (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      hq_neg_Ω
  have hM_eq : (⟨ψ_neg (ρ₁ / 2), hq_neg_Ω⟩ : M) = ⟨qNeg, hqNegΩ⟩ := Subtype.ext hq_neg_eq
  let τNeg : ℝ → ℝ := fun s ↦ τ_neg (-s)
  have hd_neg1 : HasDerivAt τNeg (-deriv τ_neg 1) (-1) := by
    have hτNeg_at : ContDiffAt ℝ 1 τ_neg (-(-1)) :=
      hτ_cd.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))
    have h1 := ((hτNeg_at.differentiableAt one_ne_zero).hasDerivAt).comp (-1 : ℝ)
      (hasDerivAt_neg (-1))
    have hd : HasDerivAt (τ_neg ∘ Neg.neg) (-deriv τ_neg 1) (-1) := by simpa using h1
    exact hd
  refine ⟨τNeg, ηNeg, hηNeg_pos, hηNeg_lt,
    hτ_cd.comp contDiff_neg.contDiffOn fun s hs ↦
      ⟨by simp at hs ⊢; linarith, by simp at hs ⊢; linarith⟩,
    by simp [τNeg, hτ1], by rw [hd_neg1.deriv]; linarith,
    fun s hs ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨hmem, heq⟩ := hτ_eq (-s) ⟨by simp at hs ⊢; linarith, by simp at hs ⊢; linarith⟩
    rw [hM_eq] at hmem heq
    refine ⟨hmem, ?_⟩
    rw [show uPos * s = -((ρ₁ / 2) * (-s)) by dsimp [uPos]; ring]
    simpa [ψ_neg, τNeg] using heq
  · obtain ⟨t, ht_pos, hteq⟩ := hhit (-u)
      ⟨by linarith [hu.2], by dsimp [uPos] at hu; linarith [hu.1]⟩
    rw [hM_eq] at hteq
    exact ⟨t, ht_pos, by simpa [ψ_neg] using hteq⟩

end Gluing1D

end ODE.PlanarSaddleManifold
